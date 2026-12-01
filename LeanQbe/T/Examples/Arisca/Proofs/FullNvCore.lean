/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Proofs.Full
public import LeanQbe.T.Examples.Arisca.Proofs.CertBridge
public import LeanQbe.T.Examples.Arisca.Proofs.FullNvMem
public import LeanQbe.T.Examples.Arisca.Build.Flat
import LeanQbe.T.FlatInterp
import LeanQbe.T.FlatLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import Kraken.Separation

/-!
# Verified Checkpointed Unboxed Slab Interpreter for ARiSCA (`Arisca.Proofs.FullNvCore`)

Provides a fast kernel-reducible unboxed-`Nat` interpreter (`interpNH`) over `FullNvMem.SlabMem`
with compositional call-checkpoint hints (`CallHint`), together with forward completeness into
`Func.wp` (`ariscaSlabEnv_moduleOk : ModuleOk ariscaSlabEnv ariscaModule`,
`ariscaSlabEnv_inlNoExit`) and the `stepCheck` / `SlabRuns.of_stepCheck` helper.

Strictly arch-free (`0` `public section`, `0` `Arisca.Proof.*` imports, `<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Arisca.Proofs.FullNvCore

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.BenchmarkCertKit LeanQbe.T.ProofUtil Kraken
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Src.Module
open LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.CertCommon
open LeanQbe.T.Examples.Arisca.Build.ariscaFlatMod.flat
open LeanQbe.T.Examples.Arisca.Proofs.Full
open LeanQbe.T.Examples.Arisca.Proofs.CertBridge
open LeanQbe.T.Examples.Arisca.Proofs.FullNvMem

/-! ## 3. Unboxed `Nat` Evaluator, Static Type Checker & Checkpointed `interpNH` -/

@[expose] public def lookupN : List Nat → Nat → Option Nat
  | [], _ => none
  | v :: _, 0 => some v
  | _ :: vs, i + 1 => lookupN vs i

@[expose] public def evalArgN (vs : List Nat) {t : Ty} : Arg K t → Option Nat
  | .var i => lookupN vs i
  | .imm c => natOfVal c

@[expose] public def evalArgsN (vs : List Nat) : {ts : List Ty} → Tup (Arg K) ts → Option (List Nat)
  | [], () => some []
  | _ :: _, (a, as) =>
    match evalArgN vs a, evalArgsN vs as with
    | some v, some vs' => some (v :: vs')
    | _, _ => none

@[expose] public def pushRevN : List Nat → List Nat → List Nat
  | [], acc => acc
  | v :: vs, acc => pushRevN vs (v :: acc)

@[expose] public def natListBeq : List Nat → List Nat → Bool
  | [], [] => true
  | a :: as, b :: bs => Nat.beq a b && natListBeq as bs
  | _, _ => false

public theorem natListBeq_eq : ∀ {xs ys : List Nat}, natListBeq xs ys = true → xs = ys
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [natListBeq, Bool.and_eq_true, Nat.beq_eq] at h
    rw [h.1, natListBeq_eq h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [natListBeq] at h

@[expose] public def evalCmpN (n : Nat) (o : CmpOp) (a b : Nat) : Option Nat :=
  let sgn (x : Nat) : Nat :=
    let h := pow2Fast (n - 1)
    if Nat.ble h x then x - h else x + h
  match o with
  | .eq => some (if Nat.beq a b then 1 else 0)
  | .ne => some (if Nat.beq a b then 0 else 1)
  | .ult => some (if Nat.blt a b then 1 else 0)
  | .ule => some (if Nat.ble a b then 1 else 0)
  | .ugt => some (if Nat.blt b a then 1 else 0)
  | .uge => some (if Nat.ble b a then 1 else 0)
  | .slt => if Nat.blt 0 n then some (if Nat.blt (sgn a) (sgn b) then 1 else 0) else none
  | .sle => if Nat.blt 0 n then some (if Nat.ble (sgn a) (sgn b) then 1 else 0) else none
  | .sgt => if Nat.blt 0 n then some (if Nat.blt (sgn b) (sgn a) then 1 else 0) else none
  | .sge => if Nat.blt 0 n then some (if Nat.ble (sgn b) (sgn a) then 1 else 0) else none

@[expose] public def evalCodeN : {sig rs : List Ty} → OpCode sig rs → List Nat → Option (List Nat)
  | _, _, .copy _, [a] => some [a]
  | _, _, .add (.bits n), [a, b] => some [(a + b) % pow2Fast n]
  | _, _, .sub (.bits n), [a, b] =>
    let m := pow2Fast n
    some [if Nat.ble b a then a - b else (a + m) - b]
  | _, _, .mul (.bits n), [a, b] => some [(a * b) % pow2Fast n]
  | _, _, .neg (.bits n), [a] =>
    if Nat.beq a 0 then some [0] else some [pow2Fast n - a]
  | _, _, .and (.bits n), [a, b] => if Nat.ble n 64 then some [natBitAnd a b] else none
  | _, _, .or (.bits n), [a, b] => if Nat.ble n 64 then some [orFuel 16 a b] else none
  | _, _, .xor (.bits n), [a, b] => if Nat.ble n 64 then some [xorFuel 16 a b] else none
  | _, _, .not (.bits n), [a] => some [(pow2Fast n - 1) - a]
  | _, _, .and .bool, [a, b] => some [if Nat.beq a 1 && Nat.beq b 1 then 1 else 0]
  | _, _, .or .bool, [a, b] => some [if Nat.beq a 1 || Nat.beq b 1 then 1 else 0]
  | _, _, .xor .bool, [a, b] => some [if Nat.beq a b then 0 else 1]
  | _, _, .not .bool, [a] => some [if Nat.beq a 0 then 1 else 0]
  | _, _, .shl (.bits n), [a, b] =>
    if Nat.blt 0 n then some [(a * pow2Fast (b % n)) % pow2Fast n] else none
  | _, _, .lshr (.bits n), [a, b] =>
    if Nat.blt 0 n then some [a / pow2Fast (b % n)] else none
  | _, _, .cmp o (.bits n) .bool _, [a, b] => (evalCmpN n o a b).map fun r => [r]
  | _, _, .cmp o .bool .bool _, [a, b] => (evalCmpN 1 o a b).map fun r => [r]
  | _, _, .zext m n, [a] => if Nat.ble m n then some [a] else none
  | _, _, .trunc m n, [a] => if Nat.ble n m then some [a % pow2Fast n] else none
  | _, _, .sext m n, [a] =>
    if Nat.ble m n && Nat.blt 0 m then
      let hm := pow2Fast (m - 1)
      if Nat.ble hm a then some [a + pow2Fast n - pow2Fast m] else some [a]
    else none
  | _, _, .select _, [c, a, b] => some [if Nat.beq c 0 then b else a]
  | _, _, .ofBool n, [c] => some [c % pow2Fast n]
  | _, _, .udiv _, [a, b] => if Nat.beq b 0 then none else some [a / b]
  | _, _, .urem _, [a, b] => if Nat.beq b 0 then none else some [a % b]
  | _, _, .umulw n, [a, b] =>
    let m := pow2Fast n
    let p := a * b
    some [p % m, p / m]
  | _, _, .addc n, [a, b, c] =>
    let m := pow2Fast n
    let s := a + b + c
    some [s % m, if Nat.ble m s then 1 else 0]
  | _, _, .subb n, [a, b, c] =>
    let m := pow2Fast n
    let d := b + c
    some [if Nat.ble d a then a - d else (a + m) - d, if Nat.blt a d then 1 else 0]
  | _, _, _, _ => none

/-- Static type-checker for `TFlat` ensuring every `.var` and `.jump` slot matches types,
so the unboxed `Nat` interpreter needs zero runtime type checks. -/
private def checkArgTy (vsTys : List Ty) {t : Ty} : Arg K t → Bool
  | .var i => match listGet? vsTys i with | some t' => t' == t | none => false
  | .imm _ => true

private def checkArgsTy (vsTys : List Ty) : {ts : List Ty} → Tup (Arg K) ts → Bool
  | [], () => true
  | _ :: _, (a, as) => checkArgTy vsTys a && checkArgsTy vsTys as

private def pushBlocksTy {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig →
    List (List Ty) → List (List Ty)
  | [], .nil, acc => acc
  | _ :: _, .cons (ts := ts) _ bs, acc => pushBlocksTy bs (ts :: acc)

private def checkTFlat {rs : List Ty} (vsTys : List Ty) (lsTys : List (List Ty)) :
    TFlat rs → Bool
  | .let_ (ts := rts) op k =>
    checkArgsTy vsTys op.args && checkTFlat (rts.reverse ++ vsTys) lsTys k
  | .load t a k => checkArgTy vsTys a && checkTFlat (t :: vsTys) lsTys k
  | .store v a k => checkArgTy vsTys v && checkArgTy vsTys a && checkTFlat vsTys lsTys k
  | .call _ bs args k => checkArgsTy vsTys args && checkTFlat (bs.reverse ++ vsTys) lsTys k
  | .jnz c t e => checkArgTy vsTys c && checkTFlat vsTys lsTys t && checkTFlat vsTys lsTys e
  | .jump (ts := ts) j args =>
    checkArgsTy vsTys args &&
      match listGet? lsTys j with
      | some ts' => Ty.listBeq ts' ts
      | none => false
  | .ret vs' => checkArgsTy vsTys vs'
  | .exit _ args => checkArgsTy vsTys args
  | .hlt => true
  | .group bodies k =>
    let ls' := pushBlocksTy bodies [] ++ lsTys
    checkTBlocks vsTys ls' bodies && checkTFlat vsTys ls' k
where
  checkTBlocks {rs : List Ty} (vsTys : List Ty) (lsTys : List (List Ty)) :
      {sig : List (List Ty)} → TBlocks rs sig → Bool
    | [], .nil => true
    | ts :: _, .cons b bs =>
      checkTFlat (ts.reverse ++ vsTys) lsTys b && checkTBlocks vsTys lsTys bs

/-- O(1) dispatch table onto `Build.ariscaFlatMod.flat.f0..f44`. -/
@[expose] public noncomputable def lookupAriscaFn (f : Sym) : Option TFlatFn :=
  match f with
  | "ar_mcmp" => some f15 | "ar_rd32" => some f0 | "ar_next_word" => some f1
  | "ar_aalloc" => some f2 | "ar_sigbit" => some f17 | "ar_dzero" => some ariscaFlatMod.flat.f32
  | "ar_mvanish" => some f19 | "ar_mask6" => some f38 | "ar_cadd" => some f5
  | "ar_pvarint" => some f12 | "ar_gallop" => some f23
  | "ar_mhas_from" => some ariscaFlatMod.flat.f16
  | "ar_cfrom_small" => some f8 | "ar_dlit" => some f33 | "ar_cmul" => some f4
  | "u64_mul128" => some f3 | "ar_munion" => some f20 | "ar_pnum" => some f10
  | "ar_pch" => some f11 | "ar_cpow2" => some f9 | "ar_msig" => some f18
  | "ar_add_q" => some f26 | "ar_ttsim" => some f31 | "ar_dcanon" => some f36
  | "ar_install_rule" => some f37 | "ar_sort_combine" => some f22 | "ar_merge_products" => some f24
  | "ar_do_gate" => some f39 | "ar_dmul" => some f34 | "ar_apply" => some f25
  | "ar_build_R" => some f30 | "ar_daxpy" => some f35 | "ar_cneg" => some f7
  | "ar_csub" => some f6 | "ar_compact" => some f21 | "ar_build_sp0" => some f27
  | "ar_load_rule" => some f28 | "ar_store_rule" => some f29 | "ar_do_cone" => some f40
  | "ar_setup_dynamic" => some f41 | "ar_parse_aig" => some f13
  | "ar_parse_art_header_and_tables" => some f14 | "arisca_check_aig" => some f42
  | "ar_check_main" => some f43 | "arisca_check_bytes" => some f44
  | _ => none

/-- Static verification that all `45` functions in `ariscaFlatFns` are `checkTFlat`-clean. -/
private theorem ariscaFlatFns_typed :
    Build.ariscaFlatFns.all (fun fn => checkTFlat fn.as.reverse [] fn.body) = true := by
  t_kernel_rfl

private theorem lookupAriscaFn_mem {f : Sym} {fn : TFlatFn} (h : lookupAriscaFn f = some fn) :
    fn ∈ Build.ariscaFlatFns ∧ fn.name = f := by
  unfold lookupAriscaFn at h
  split at h <;> cases h <;> exact ⟨by simp [Build.ariscaFlatFns], rfl⟩

private theorem lookupAriscaFn_typed {f : Sym} {fn : TFlatFn} (h : lookupAriscaFn f = some fn) :
    checkTFlat fn.as.reverse [] fn.body = true :=
  List.all_eq_true.mp ariscaFlatFns_typed fn (lookupAriscaFn_mem h).1

public structure NFrame (rs : List Ty) where
  entries : List (TFlat rs)
  vs : List Nat

@[expose] public def pushBlocksN {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig →
    List (TFlat rs) → List (TFlat rs)
  | [], .nil, acc => acc
  | _ :: _, .cons b bs, acc => pushBlocksN bs (b :: acc)

@[expose] public def lookupLabelN {rs : List Ty} : List (NFrame rs) → Nat →
    Option (TFlat rs × List Nat × List (NFrame rs))
  | [], _ => none
  | frame :: rest, j =>
    match listGet? frame.entries j with
    | some b => some (b, frame.vs, frame :: rest)
    | none => lookupLabelN rest (j - frame.entries.length)

/-- Call checkpoint hint for compositional `t_kernel_rfl` execution across top-level callees. -/
public structure CallHint where
  fn : Sym
  as : List Ty
  rs : List Ty
  args : List Nat
  pre : SlabMem
  rets : List Nat
  post : SlabMem

/-- Checkpointed unboxed-`Nat` interpreter for `ariscaFlatFns`. -/
@[expose] public noncomputable def interpNH : List CallHint → (fuel : Nat) → {rs : List Ty} →
    List (NFrame rs) → List Nat → TFlat rs → SlabMem → Option (List Nat × SlabMem)
  | _, 0, _, _, _, _, _ => none
  | hs, fuel + 1, _, ls, vs, .let_ op k, s =>
    match evalArgsN vs op.args with
    | some args => match evalCodeN op.code args with
      | some r => interpNH hs fuel ls (pushRevN r vs) k s
      | none => none
    | none => none
  | hs, fuel + 1, _, ls, vs, .load t a k, s =>
    match evalArgN vs a with
    | some av => match s.loadN t av with
      | some v => interpNH hs fuel ls (v :: vs) k s
      | none => none
    | none => none
  | hs, fuel + 1, _, ls, vs, .store (t := t) v a k, s =>
    match evalArgN vs v, evalArgN vs a with
    | some vv, some av => match s.storeN t av vv with
      | some s' => interpNH hs fuel ls vs k s'
      | none => none
    | _, _ => none
  | hs, fuel + 1, _, ls, vs, .call f (as := as) bs args k, s =>
    match evalArgsN vs args with
    | some vargs =>
      match hs with
      | h :: rest =>
        if h.fn == f && Ty.listBeq h.as as && Ty.listBeq h.rs bs &&
            natListBeq vargs h.args && s.beq h.pre then
          interpNH rest fuel ls (pushRevN h.rets vs) k h.post
        else
          match lookupAriscaFn f with
          | some fn =>
            if Ty.listBeq fn.as as && Ty.listBeq fn.rs bs then
              match interpNH [] fuel [] (pushRevN vargs []) fn.body s with
              | some (rets, s') => interpNH hs fuel ls (pushRevN rets vs) k s'
              | none => none
            else none
          | none => none
      | [] =>
        match lookupAriscaFn f with
        | some fn =>
          if Ty.listBeq fn.as as && Ty.listBeq fn.rs bs then
            match interpNH [] fuel [] (pushRevN vargs []) fn.body s with
            | some (rets, s') => interpNH [] fuel ls (pushRevN rets vs) k s'
            | none => none
          else none
        | none => none
    | none => none
  | hs, fuel + 1, _, ls, vs, .jnz c t e, s =>
    match evalArgN vs c with
    | some cv =>
      if Nat.beq cv 0 then interpNH hs fuel ls vs e s else interpNH hs fuel ls vs t s
    | none => none
  | hs, fuel + 1, _, ls, vs, .jump j args, s =>
    match evalArgsN vs args with
    | some vargs => match lookupLabelN ls j with
      | some (b, vs_t, ls_t) => interpNH hs fuel ls_t (pushRevN vargs vs_t) b s
      | none => none
    | none => none
  | _, _ + 1, _, _, vs, .ret vs', s =>
    match evalArgsN vs vs' with
    | some rets => some (rets, s)
    | none => none
  | hs, fuel + 1, _, ls, vs, .group bodies k, s =>
    interpNH hs fuel (⟨pushBlocksN bodies [], vs⟩ :: ls) vs k s
  | _, _ + 1, _, _, _, _, _ => none

/-! ## 4. Forward Completeness (`interpNH` → `Func.wp ariscaSlabEnv`) & `ModuleOk` -/

/-- Compositional checkpointed execution relation for `ariscaFlatFns`. -/
public inductive SlabRuns : Sym → List Ty → List Ty → List Nat → SlabMem →
    List Nat → SlabMem → Prop where
  | mk (f : Sym) (as bs : List Ty) (fn : TFlatFn) (hs : List CallHint) (fuel : Nat)
      (args rets : List Nat) (s s' : SlabMem)
      (hfn : lookupAriscaFn f = some fn)
      (has : fn.as = as) (hrs : fn.rs = bs)
      (hhints : ∀ h ∈ hs, SlabRuns h.fn h.as h.rs h.args h.pre h.rets h.post)
      (hrun : interpNH hs fuel [] (pushRevN args []) fn.body s = some (rets, s')) :
      SlabRuns f as bs args s rets s'

/-- Tuple-to-`List Nat` value correspondence. -/
public inductive TupNatRel : {ts : List Ty} → Tup Val ts → List Nat → Prop where
  | nil : TupNatRel (ts := []) () []
  | cons {t : Ty} {ts : List Ty} {x : Val t} {xs : Tup Val ts} {n : Nat} {ns : List Nat} :
      natOfVal x = some n → TupNatRel (ts := ts) xs ns → TupNatRel (ts := t :: ts) (x, xs) (n :: ns)

private theorem TupNatRel.mk1 {t : Ty} {x : Val t} {n : Nat} (h : natOfVal (t := t) x = some n) :
    TupNatRel (ts := [t]) (x, ()) [n] := .cons h .nil

private theorem TupNatRel.mk2 {t1 t2 : Ty} {x1 : Val t1} {x2 : Val t2} {n1 n2 : Nat}
    (h1 : natOfVal (t := t1) x1 = some n1) (h2 : natOfVal (t := t2) x2 = some n2) :
    TupNatRel (ts := [t1, t2]) (x1, x2, ()) [n1, n2] := .cons h1 (.cons h2 .nil)

/-- Closed execution environment for `ariscaModule` backed by `SlabRuns` (`noExit`). -/
@[expose] public def ariscaSlabEnv : T.Env :=
  fun f as bs xs m Q _ =>
    ∃ (args rets : List Nat) (s s' : SlabMem),
      TupNatRel xs args ∧
      s.Rel m ∧
      SlabRuns f as bs args s rets s' ∧
      ∀ (r : Tup Val bs) (m' : Mem 64), TupNatRel r rets → s'.Rel m' → Q r m'

public theorem ariscaSlabEnv_inlNoExit : ∀ g ∈ ariscaModule.fns, InlNoExit ariscaSlabEnv g :=
  fun _ _ _ _ _ _ _ h => h

private inductive VsRel : List Ty → List ((t : Ty) × Val t) → List Nat → Prop where
  | nil : VsRel [] [] []
  | cons {t : Ty} {ts : List Ty} {x : Val t} {vs : List ((t : Ty) × Val t)}
      {n : Nat} {ns : List Nat} :
      natOfVal x = some n → VsRel ts vs ns → VsRel (t :: ts) (⟨t, x⟩ :: vs) (n :: ns)

private theorem vsRel_pushTup {ts : List Ty} {xs : Tup Val ts} {ns : List Nat}
    (ht : TupNatRel xs ns) {vsTys : List Ty} {vs : List ((t : Ty) × Val t)} {vns : List Nat}
    (hv : VsRel vsTys vs vns) :
    VsRel (ts.reverse ++ vsTys) (pushTup xs vs) (pushRevN ns vns) := by
  induction ht generalizing vsTys vs vns with
  | nil => simpa [pushTup, pushRevN] using hv
  | cons hx _ ih =>
    simpa [pushTup, pushRevN, List.reverse_cons, List.append_assoc] using ih (.cons hx hv)

private theorem castTy_self_eq {f : Ty → Type} : ∀ (t : Ty) (v : f t), castTy t t v = some v
  | .bool, _ => rfl
  | .bits _, _ => by simp [castTy]
  | .float _, _ => by simp [castTy]
  | .pair a b, _ => by
    dsimp only [castTy]
    cases h1 : tyDecEq a a with
    | isFalse h => exact absurd rfl h
    | isTrue _ =>
      cases h2 : tyDecEq b b with
      | isFalse h => exact absurd rfl h
      | isTrue _ => rfl

private theorem evalArgN_sound {vsTys : List Ty} {vs : List ((t : Ty) × Val t)} {ns : List Nat}
    (hv : VsRel vsTys vs ns) {t : Ty} {a : Arg K t} {n : Nat}
    (hchk : checkArgTy vsTys a = true) (hev : evalArgN ns a = some n) :
    ∃ a' : Arg Val t, denoteArg vs a = some a' ∧ natOfVal a'.val = some n := by
  cases a with
  | imm c =>
    exact ⟨.imm c, rfl, hev⟩
  | var i =>
    induction hv generalizing i with
    | nil => cases i <;> simp [evalArgN, lookupN] at hev
    | @cons t' _ x _ m _ hx _ ih =>
      cases i with
      | zero =>
        simp only [checkArgTy, listGet?, beq_iff_eq] at hchk; subst hchk
        simp only [evalArgN, lookupN, Option.some.injEq] at hev; subst hev
        refine ⟨.var x, ?_, hx⟩
        dsimp only [denoteArg, lookupV, listGet?]
        rw [castTy_self_eq t' x]
      | succ i' =>
        change checkArgTy _ (.var i') = true at hchk
        change evalArgN _ (t := t) (.var i') = some n at hev
        exact ih i' hchk hev

private theorem evalArgsN_sound {vsTys : List Ty} {vs : List ((t : Ty) × Val t)} {ns : List Nat}
    (hv : VsRel vsTys vs ns) :
    {ts : List Ty} → {args : Tup (Arg K) ts} → {rns : List Nat} →
    checkArgsTy vsTys args = true → evalArgsN ns args = some rns →
    ∃ args' : Tup (Arg Val) ts, denoteArgs vs args = some args' ∧ TupNatRel (vals args') rns
  | [], (), _, _, hev => by cases hev; exact ⟨(), rfl, .nil⟩
  | _ :: _, (a, as), _, hchk, hev => by
    simp only [checkArgsTy, Bool.and_eq_true] at hchk
    dsimp only [evalArgsN] at hev
    cases h1 : evalArgN ns a with
    | none => rw [h1] at hev; cases hev
    | some v =>
      cases h2 : evalArgsN ns as with
      | none => rw [h1, h2] at hev; cases hev
      | some vs' =>
        rw [h1, h2] at hev; cases hev
        obtain ⟨da, hda, hnv⟩ := evalArgN_sound hv hchk.1 h1
        obtain ⟨das, hdas, hnvs⟩ := evalArgsN_sound hv hchk.2 h2
        refine ⟨(da, das), ?_, .cons hnv hnvs⟩
        dsimp only [denoteArgs]; rw [hda, hdas]

private theorem evalCmpN_sound {n : Nat} (o : CmpOp) (a b : BitVec n) {r : Nat}
    (h : evalCmpN n o a.toNat b.toNat = some r) :
    natOfVal (t := .bool) (o.evalBits a b) = some r := by
  have ha := a.isLt; have hb := b.isLt
  have hsgn : ∀ (hn : 0 < n) (x y : BitVec n),
      let h := pow2Fast (n - 1)
      let sgn := fun z => if Nat.ble h z then z - h else z + h
      (x.toInt < y.toInt ↔ sgn x.toNat < sgn y.toNat) ∧
      (x.toInt ≤ y.toInt ↔ sgn x.toNat ≤ sgn y.toNat) := by
    intro hn x y
    have hx := x.isLt; have hy := y.isLt
    have hp : pow2Fast (n - 1) = 2 ^ (n - 1) := pow2Fast_eq (n - 1)
    have hp2 : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← Nat.pow_succ']; congr 1; omega
    dsimp only; rw [hp, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
    by_cases h1 : 2 ^ (n - 1) ≤ x.toNat
    · rw [Nat.ble_eq.mpr h1]
      by_cases h2 : 2 ^ (n - 1) ≤ y.toNat
      · rw [Nat.ble_eq.mpr h2]; simp only [↓reduceIte]; split <;> split <;> constructor <;> omega
      · rw [natBle_false h2]; simp only [Bool.false_eq_true, ↓reduceIte]
        split <;> split <;> constructor <;> omega
    · rw [natBle_false h1]
      by_cases h2 : 2 ^ (n - 1) ≤ y.toNat
      · rw [Nat.ble_eq.mpr h2]; simp only [Bool.false_eq_true, ↓reduceIte]
        split <;> split <;> constructor <;> omega
      · rw [natBle_false h2]; simp only [Bool.false_eq_true, ↓reduceIte]
        split <;> split <;> constructor <;> omega
  cases o <;> dsimp only [evalCmpN, CmpOp.evalBits] at h ⊢
  · cases h; by_cases heq : a = b
    · subst heq; simp [natOfVal]
    · have hne : a.toNat ≠ b.toNat := fun h' => heq (BitVec.eq_of_toNat_eq h')
      simp [natOfVal, heq, hne]
  · cases h; by_cases heq : a = b
    · subst heq; simp [natOfVal]
    · have hne : a.toNat ≠ b.toNat := fun h' => heq (BitVec.eq_of_toNat_eq h')
      simp [natOfVal, heq, hne]
  · cases h; simp [BitVec.ult, natOfVal, Nat.blt_eq]
  · cases h; simp [BitVec.ule, natOfVal, Nat.ble_eq]
  · cases h; simp [BitVec.ult, natOfVal, Nat.blt_eq]
  · cases h; simp [BitVec.ule, natOfVal, Nat.ble_eq]
  · split at h
    · rename_i hn; cases h
      have h1 := (hsgn (Nat.blt_eq.mp hn) a b).1
      simp only [BitVec.slt, natOfVal, Nat.blt_eq, h1]; split <;> simp
    · cases h
  · split at h
    · rename_i hn; cases h
      have h1 := (hsgn (Nat.blt_eq.mp hn) a b).2
      simp only [BitVec.sle, natOfVal, Nat.ble_eq, h1]; split <;> simp
    · cases h
  · split at h
    · rename_i hn; cases h
      have h1 := (hsgn (Nat.blt_eq.mp hn) b a).1
      simp only [BitVec.slt, natOfVal, Nat.blt_eq, h1]; split <;> simp
    · cases h
  · split at h
    · rename_i hn; cases h
      have h1 := (hsgn (Nat.blt_eq.mp hn) b a).2
      simp only [BitVec.sle, natOfVal, Nat.ble_eq, h1]; split <;> simp
    · cases h

private theorem evalCmpBool_sound (o : CmpOp) (a b : Bool) {na nb r : Nat}
    (ha : natOfVal (t := .bool) a = some na) (hb : natOfVal (t := .bool) b = some nb)
    (h : evalCmpN 1 o na nb = some r) :
    natOfVal (t := .bool) (o.evalBool a b) = some r := by
  cases a <;> cases b <;> cases o <;> simp [natOfVal] at ha hb <;> subst ha <;> subst hb <;>
    simp [evalCmpN, pow2Fast, CmpOp.evalBool, natOfVal] at h ⊢ <;> cases h <;> rfl

private theorem evalCodeN_wp :
    {sig rs : List Ty} → (c : OpCode sig rs) → {args : Tup Val sig} → {ans rns : List Nat} →
    TupNatRel args ans → evalCodeN c ans = some rns →
    ∀ (post : Tup Val rs → Prop),
      (∀ res, TupNatRel res rns → post res) → c.wp args post := by
  intro sig rs c args ans rns hrel hev post hpost
  cases c with
  | copy t =>
    rcases hrel with _ | ⟨ha, hnil⟩; cases hnil; cases hev
    exact hpost _ (.cons ha .nil)
  | add t =>
    cases t with
    | bits n =>
      rcases hrel with _ | ⟨ha, hrel1⟩; rcases hrel1 with _ | ⟨hb, hnil⟩; cases hnil
      simp only [natOfVal, Option.some.injEq] at ha hb; subst ha hb
      cases hev
      refine hpost _ (.cons ?_ .nil)
      simp [lift2, natOfVal, BitVec.toNat_add, pow2Fast_eq]
    | _ => cases hev
  | sub t =>
    cases t with
    | bits n =>
      rcases args with ⟨a, b, ⟨⟩⟩
      rcases hrel with _ | ⟨ha, hrel1⟩; rcases hrel1 with _ | ⟨hb, hnil⟩; cases hnil
      simp only [natOfVal, Option.some.injEq] at ha hb; subst ha hb
      cases hev
      refine hpost _ (.cons ?_ .nil)
      have ha' := a.isLt; have hb' := b.isLt
      simp only [lift2, natOfVal, Option.some.injEq, BitVec.toNat_sub, pow2Fast_eq]
      by_cases hle : b.toNat ≤ a.toNat
      · rw [Nat.ble_eq.mpr hle]; simp only [↓reduceIte]
        rw [show 2 ^ n - b.toNat + a.toNat = (a.toNat - b.toNat) + 2 ^ n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · rw [natBle_false hle]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
    | _ => cases hev
  | mul t =>
    cases t with
    | bits n =>
      rcases hrel with _ | ⟨ha, hrel1⟩; rcases hrel1 with _ | ⟨hb, hnil⟩; cases hnil
      simp only [natOfVal, Option.some.injEq] at ha hb; subst ha hb
      cases hev
      refine hpost _ (.cons ?_ .nil)
      simp [lift2, natOfVal, BitVec.toNat_mul, pow2Fast_eq]
    | _ => cases hev
  | neg t =>
    cases t with
    | bits n =>
      rcases args with ⟨a, ⟨⟩⟩
      rcases hrel with _ | ⟨ha, hnil⟩; cases hnil
      simp only [natOfVal, Option.some.injEq] at ha; subst ha
      dsimp only [evalCodeN] at hev
      split at hev
      · rename_i h0; cases hev
        refine hpost _ (.cons ?_ .nil)
        have h0' := Nat.beq_eq.mp h0
        simp [lift1, natOfVal, BitVec.toNat_neg, h0']
      · rename_i hne; cases hev
        refine hpost _ (.cons ?_ .nil)
        have hne' : a.toNat ≠ 0 := fun h => hne (Nat.beq_eq.mpr h)
        have ha' := a.isLt
        simp only [lift1, natOfVal, Option.some.injEq, BitVec.toNat_neg, pow2Fast_eq]
        rw [Nat.mod_eq_of_lt (by omega)]
    | _ => cases hev
  | and t =>
    cases t with
    | bits n =>
      rcases hrel with _ | ⟨ha, hrel1⟩; rcases hrel1 with _ | ⟨hb, hnil⟩; cases hnil
      simp only [natOfVal, Option.some.injEq] at ha hb; subst ha hb
      dsimp only [evalCodeN] at hev
      split at hev
      · rename_i hle; cases hev
        have hle' : n ≤ 64 := Nat.ble_eq.mp hle
        refine hpost _ (.cons ?_ .nil)
        rename_i a b
        have hpow : 2 ^ n ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hle'
        simp only [lift2, natOfVal, Option.some.injEq, BitVec.toNat_and]
        exact (natBitAnd_eq a.toNat b.toNat (by have := a.isLt; omega)
          (by have := b.isLt; omega)).symm
      · cases hev
    | bool =>
      rcases args with ⟨a, b, ⟨⟩⟩
      rcases hrel with _ | ⟨ha, hrel1⟩; rcases hrel1 with _ | ⟨hb, hnil⟩; cases hnil
      cases a <;> cases b <;> simp [natOfVal] at ha hb <;> subst ha <;> subst hb <;>
        cases hev <;> exact hpost _ (.cons rfl .nil)
    | _ => cases hev
  | or t =>
    cases t with
    | bits n =>
      rcases hrel with _ | ⟨ha, hrel1⟩; rcases hrel1 with _ | ⟨hb, hnil⟩; cases hnil
      simp only [natOfVal, Option.some.injEq] at ha hb; subst ha hb
      dsimp only [evalCodeN] at hev
      split at hev
      · rename_i hle; cases hev
        have hle' : n ≤ 64 := Nat.ble_eq.mp hle
        refine hpost _ (.cons ?_ .nil)
        rename_i a b
        have hpow : 2 ^ n ≤ 16 ^ 16 := by
          have : 2 ^ n ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hle'; omega
        simp only [lift2, natOfVal, Option.some.injEq, BitVec.toNat_or]
        exact (orFuel_eq 16 a.toNat b.toNat (by have := a.isLt; omega)
          (by have := b.isLt; omega)).symm
      · cases hev
    | bool =>
      rcases args with ⟨a, b, ⟨⟩⟩
      rcases hrel with _ | ⟨ha, hrel1⟩; rcases hrel1 with _ | ⟨hb, hnil⟩; cases hnil
      cases a <;> cases b <;> simp [natOfVal] at ha hb <;> subst ha <;> subst hb <;>
        cases hev <;> exact hpost _ (.cons rfl .nil)
    | _ => cases hev
  | xor t =>
    cases t with
    | bits n =>
      rcases hrel with _ | ⟨ha, hrel1⟩; rcases hrel1 with _ | ⟨hb, hnil⟩; cases hnil
      simp only [natOfVal, Option.some.injEq] at ha hb; subst ha hb
      dsimp only [evalCodeN] at hev
      split at hev
      · rename_i hle; cases hev
        have hle' : n ≤ 64 := Nat.ble_eq.mp hle
        refine hpost _ (.cons ?_ .nil)
        rename_i a b
        have hpow : 2 ^ n ≤ 16 ^ 16 := by
          have : 2 ^ n ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hle'; omega
        simp only [lift2, natOfVal, Option.some.injEq, BitVec.toNat_xor]
        exact (xorFuel_eq 16 a.toNat b.toNat (by have := a.isLt; omega)
          (by have := b.isLt; omega)).symm
      · cases hev
    | bool =>
      rcases args with ⟨a, b, ⟨⟩⟩
      rcases hrel with _ | ⟨ha, hrel1⟩; rcases hrel1 with _ | ⟨hb, hnil⟩; cases hnil
      cases a <;> cases b <;> simp [natOfVal] at ha hb <;> subst ha <;> subst hb <;>
        cases hev <;> exact hpost _ (.cons rfl .nil)
    | _ => cases hev
  | not t =>
    cases t with
    | bits n =>
      rcases hrel with _ | ⟨ha, hnil⟩; cases hnil
      simp only [natOfVal, Option.some.injEq] at ha; subst ha
      cases hev
      refine hpost _ (.cons ?_ .nil)
      simp [lift1, natOfVal, BitVec.toNat_not, pow2Fast_eq]
    | bool =>
      rcases args with ⟨a, ⟨⟩⟩
      rcases hrel with _ | ⟨ha, hnil⟩; cases hnil
      cases a <;> simp [natOfVal] at ha <;> subst ha <;> cases hev <;>
        exact hpost _ (.cons rfl .nil)
    | _ => cases hev
  | shl t =>
    cases t with
    | bits n =>
      rcases hrel with _ | ⟨ha, hrel1⟩; rcases hrel1 with _ | ⟨hb, hnil⟩; cases hnil
      simp only [natOfVal, Option.some.injEq] at ha hb; subst ha hb
      dsimp only [evalCodeN] at hev
      split at hev
      · cases hev
        refine hpost _ (.cons ?_ .nil)
        simp [lift2, natOfVal, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, pow2Fast_eq]
      · cases hev
    | _ => cases hev
  | lshr t =>
    cases t with
    | bits n =>
      rcases hrel with _ | ⟨ha, hrel1⟩; rcases hrel1 with _ | ⟨hb, hnil⟩; cases hnil
      simp only [natOfVal, Option.some.injEq] at ha hb; subst ha hb
      dsimp only [evalCodeN] at hev
      split at hev
      · cases hev
        refine hpost _ (.cons ?_ .nil)
        simp [lift2, natOfVal, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, pow2Fast_eq]
      · cases hev
    | _ => cases hev
  | cmp o t u htu =>
    cases t with
    | bits n =>
      dsimp only [Ty.mask] at htu; subst htu
      rcases hrel with _ | ⟨ha, hrel1⟩; rcases hrel1 with _ | ⟨hb, hnil⟩; cases hnil
      simp only [natOfVal, Option.some.injEq] at ha hb; subst ha hb
      dsimp only [evalCodeN] at hev
      cases hc : evalCmpN n o _ _ with
      | none => rw [hc] at hev; cases hev
      | some r =>
        rw [hc] at hev; cases hev
        dsimp only [OpCode.wp, Ty.hasFloat, liftCmp]
        exact hpost _ (.cons (evalCmpN_sound o _ _ hc) .nil)
    | bool =>
      dsimp only [Ty.mask] at htu; subst htu
      rcases hrel with _ | ⟨ha, hrel1⟩; rcases hrel1 with _ | ⟨hb, hnil⟩; cases hnil
      dsimp only [evalCodeN] at hev
      cases hc : evalCmpN 1 o _ _ with
      | none => rw [hc] at hev; cases hev
      | some r =>
        rw [hc] at hev; cases hev
        dsimp only [OpCode.wp, Ty.hasFloat, liftCmp]
        exact hpost _ (.cons (evalCmpBool_sound o _ _ ha hb hc) .nil)
    | float _ => dsimp only [Ty.mask] at htu; subst htu; cases hev
    | pair _ _ =>
      dsimp only [Ty.mask] at htu; subst htu; cases hev
  | zext m n =>
    rcases args with ⟨a, ⟨⟩⟩
    rcases hrel with _ | ⟨ha, hnil⟩; cases hnil
    simp only [natOfVal, Option.some.injEq] at ha; subst ha
    dsimp only [evalCodeN] at hev
    split at hev
    · rename_i hle; cases hev
      have hle' : m ≤ n := Nat.ble_eq.mp hle
      dsimp only [OpCode.wp]
      refine ⟨hle', hpost _ (TupNatRel.mk1 (t := .bits n) ?_)⟩
      have hpow : 2 ^ m ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hle'
      simp only [natOfVal, Option.some.injEq, BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (by have := a.isLt; omega)
    · cases hev
  | trunc m n =>
    rcases args with ⟨a, ⟨⟩⟩
    rcases hrel with _ | ⟨ha, hnil⟩; cases hnil
    simp only [natOfVal, Option.some.injEq] at ha; subst ha
    dsimp only [evalCodeN] at hev
    split at hev
    · rename_i hle; cases hev
      dsimp only [OpCode.wp]
      refine ⟨Nat.ble_eq.mp hle, hpost _ (TupNatRel.mk1 (t := .bits n) ?_)⟩
      simp [natOfVal, BitVec.toNat_setWidth, pow2Fast_eq]
    · cases hev
  | sext m n =>
    rcases args with ⟨a, ⟨⟩⟩
    rcases hrel with _ | ⟨ha, hnil⟩; cases hnil
    simp only [natOfVal, Option.some.injEq] at ha; subst ha
    dsimp only [evalCodeN] at hev
    split at hev
    · rename_i hcond
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hcond
      rcases hcond with ⟨hle, hpos⟩
      dsimp only [OpCode.wp]
      have ha' := a.isLt
      have hpm : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← Nat.pow_succ']; congr 1; omega
      have hpmn : 2 ^ m ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hle
      split at hev
      · rename_i hge; cases hev
        refine ⟨hle, hpost _ (TupNatRel.mk1 (t := .bits n) ?_)⟩
        have hge' : 2 ^ (m - 1) ≤ a.toNat := by
          rw [pow2Fast_eq] at hge; exact Nat.ble_eq.mp hge
        have hneg : a.toInt = (a.toNat : Int) - (2 ^ m : Int) := by
          rw [BitVec.toInt_eq_toNat_cond]; simp [show ¬ 2 * a.toNat < 2 ^ m by omega]
        simp only [natOfVal, Option.some.injEq, BitVec.signExtend, BitVec.toNat_ofInt, hneg,
          pow2Fast_eq]
        have hpn : ((2 ^ n : Nat) : Int) = (2 : Int) ^ n := Int.natCast_pow 2 n
        have hpm' : ((2 ^ m : Nat) : Int) = (2 : Int) ^ m := Int.natCast_pow 2 m
        have hrew : (a.toNat : Int) - ((2 ^ m : Nat) : Int) =
            ((a.toNat + 2 ^ n - 2 ^ m : Nat) : Int) - ((2 ^ n : Nat) : Int) := by omega
        rw [← hpm', hrew, hpn, Int.sub_emod_right,
          Int.emod_eq_of_lt (by omega) (by rw [← hpn]; omega)]
        omega
      · rename_i hlt; cases hev
        refine ⟨hle, hpost _ (TupNatRel.mk1 (t := .bits n) ?_)⟩
        have hlt' : a.toNat < 2 ^ (m - 1) := by
          rw [pow2Fast_eq, Nat.ble_eq] at hlt; omega
        have hpos_i : a.toInt = (a.toNat : Int) := by
          rw [BitVec.toInt_eq_toNat_cond]; simp [show 2 * a.toNat < 2 ^ m by omega]
        simp only [natOfVal, Option.some.injEq, BitVec.signExtend, BitVec.toNat_ofInt, hpos_i]
        rw [Int.emod_eq_of_lt (by omega) (by omega)]
        omega
    · cases hev
  | select t =>
    rcases args with ⟨c, a, b, ⟨⟩⟩
    rcases hrel with _ | ⟨hc, hrel1⟩; rcases hrel1 with _ | ⟨ha, hrel2⟩
    rcases hrel2 with _ | ⟨hb, hnil⟩; cases hnil
    cases c <;> simp [natOfVal] at hc <;> subst hc <;> cases hev
    · exact hpost _ (.cons hb .nil)
    · exact hpost _ (.cons ha .nil)
  | ofBool n =>
    rcases args with ⟨c, ⟨⟩⟩
    rcases hrel with _ | ⟨hc, hnil⟩; cases hnil
    cases c <;> simp [natOfVal] at hc <;> subst hc <;> cases hev
    · exact hpost _ (TupNatRel.mk1 (t := .bits n) (by simp [natOfVal]))
    · exact hpost _ (TupNatRel.mk1 (t := .bits n) (by simp [natOfVal, pow2Fast_eq]))
  | udiv n =>
    rcases args with ⟨a, b, ⟨⟩⟩
    rcases hrel with _ | ⟨ha, hrel1⟩; rcases hrel1 with _ | ⟨hb, hnil⟩; cases hnil
    simp only [natOfVal, Option.some.injEq] at ha hb; subst ha hb
    dsimp only [evalCodeN] at hev
    split at hev
    · cases hev
    · rename_i hne; cases hev
      have hne' : b.toNat ≠ 0 := by simp [Nat.beq_eq] at hne; exact hne
      have hbv : b ≠ 0#n := fun h => hne' (congrArg BitVec.toNat h)
      dsimp only [OpCode.wp]
      refine ⟨hbv, hpost _ (TupNatRel.mk1 (t := .bits n) ?_)⟩
      simp [natOfVal, BitVec.toNat_udiv]
  | urem n =>
    rcases args with ⟨a, b, ⟨⟩⟩
    rcases hrel with _ | ⟨ha, hrel1⟩; rcases hrel1 with _ | ⟨hb, hnil⟩; cases hnil
    simp only [natOfVal, Option.some.injEq] at ha hb; subst ha hb
    dsimp only [evalCodeN] at hev
    split at hev
    · cases hev
    · rename_i hne; cases hev
      have hne' : b.toNat ≠ 0 := by simp [Nat.beq_eq] at hne; exact hne
      have hbv : b ≠ 0#n := fun h => hne' (congrArg BitVec.toNat h)
      dsimp only [OpCode.wp]
      refine ⟨hbv, hpost _ (TupNatRel.mk1 (t := .bits n) ?_)⟩
      simp [natOfVal, BitVec.toNat_umod]
  | umulw n =>
    rcases args with ⟨a, b, ⟨⟩⟩
    rcases hrel with _ | ⟨ha, hrel1⟩; rcases hrel1 with _ | ⟨hb, hnil⟩; cases hnil
    simp only [natOfVal, Option.some.injEq] at ha hb; subst ha hb
    cases hev
    have hlt : a.toNat * b.toNat / 2 ^ n < 2 ^ n := by
      have ha' := a.isLt; have hb' := b.isLt
      exact Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_lt_of_lt ha' hb')
    dsimp only [OpCode.wp]
    refine hpost _ (TupNatRel.mk2 (t1 := .bits n) (t2 := .bits n) ?_ ?_)
    · simp [natOfVal, BitVec.toNat_mul, pow2Fast_eq]
    · simp [natOfVal, pow2Fast_eq, Nat.mod_eq_of_lt hlt]
  | addc n =>
    rcases args with ⟨a, b, c, ⟨⟩⟩
    rcases hrel with _ | ⟨ha, hrel1⟩; rcases hrel1 with _ | ⟨hb, hrel2⟩
    rcases hrel2 with _ | ⟨hc, hnil⟩; cases hnil
    simp only [natOfVal, Option.some.injEq] at ha hb; subst ha hb
    cases c <;> simp [natOfVal] at hc <;> subst hc <;> cases hev
    · dsimp only [OpCode.wp]
      refine hpost _ (TupNatRel.mk2 (t1 := .bits n) (t2 := .bool) ?_ ?_)
      · simp [natOfVal, BitVec.toNat_add, pow2Fast_eq]
      · simp [natOfVal, pow2Fast_eq, Nat.ble_eq]
    · dsimp only [OpCode.wp]
      refine hpost _ (TupNatRel.mk2 (t1 := .bits n) (t2 := .bool) ?_ ?_)
      · have : (a + b + BitVec.ofNat n 1).toNat = (a.toNat + b.toNat + 1) % 2 ^ n := by
          simp [BitVec.toNat_add]
        simp [natOfVal, this, pow2Fast_eq]
      · simp [natOfVal, pow2Fast_eq, Nat.ble_eq]
  | subb n =>
    rcases args with ⟨a, b, c, ⟨⟩⟩
    rcases hrel with _ | ⟨ha, hrel1⟩; rcases hrel1 with _ | ⟨hb, hrel2⟩
    rcases hrel2 with _ | ⟨hc, hnil⟩; cases hnil
    simp only [natOfVal, Option.some.injEq] at ha hb; subst ha hb
    have ha' := a.isLt; have hb' := b.isLt
    cases c <;> simp [natOfVal] at hc <;> subst hc <;> cases hev
    · dsimp only [OpCode.wp]
      refine hpost _ (TupNatRel.mk2 (t1 := .bits n) (t2 := .bool) ?_ ?_)
      · simp only [natOfVal, Option.some.injEq, pow2Fast_eq, Bool.toNat_false,
          BitVec.sub_zero, Nat.add_zero, BitVec.toNat_sub]
        by_cases hle : b.toNat ≤ a.toNat
        · rw [Nat.ble_eq.mpr hle]; simp only [↓reduceIte]
          rw [show 2 ^ n - b.toNat + a.toNat = (a.toNat - b.toNat) + 2 ^ n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · rw [natBle_false hle]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [Nat.mod_eq_of_lt (by omega)]; omega
      · simp [natOfVal, Nat.blt_eq]
    · dsimp only [OpCode.wp]
      refine hpost _ (TupNatRel.mk2 (t1 := .bits n) (t2 := .bool) ?_ ?_)
      · simp only [natOfVal, Option.some.injEq, pow2Fast_eq, Bool.toNat_true]
        by_cases hle : b.toNat + 1 ≤ a.toNat
        · rw [Nat.ble_eq.mpr hle]; simp only [↓reduceIte]
          have h1lt : 1 < 2 ^ n := by omega
          have hab : (a - b).toNat = a.toNat - b.toNat := by
            rw [BitVec.toNat_sub,
              show 2 ^ n - b.toNat + a.toNat = (a.toNat - b.toNat) + 2 ^ n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [BitVec.toNat_sub, hab, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1lt,
            show 2 ^ n - 1 + (a.toNat - b.toNat) = (a.toNat - (b.toNat + 1)) + 2 ^ n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · rw [natBle_false hle]; simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hn0 : n = 0
          · subst hn0; omega
          · have h1lt : 1 < 2 ^ n := by
              have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega); omega
            by_cases hba : b.toNat ≤ a.toNat
            · have heq : b.toNat = a.toNat := by omega
              have hab : (a - b).toNat = 0 := by
                rw [BitVec.toNat_sub, heq,
                  show 2 ^ n - a.toNat + a.toNat = 0 + 2 ^ n by omega, Nat.add_mod_right,
                  Nat.zero_mod]
              rw [BitVec.toNat_sub, hab, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1lt,
                Nat.add_zero, Nat.mod_eq_of_lt (by omega)]; omega
            · have hab : (a - b).toNat = 2 ^ n - b.toNat + a.toNat := by
                rw [BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega)]
              rw [BitVec.toNat_sub, hab, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1lt,
                show 2 ^ n - 1 + (2 ^ n - b.toNat + a.toNat) =
                  (a.toNat + 2 ^ n - (b.toNat + 1)) + 2 ^ n by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · simp [natOfVal, Nat.blt_eq]
  | _ => cases hev


private inductive FwdEntriesRel (fuel : Nat) {rs : List Ty}
    (Q : Post rs) (ls_tgt : List (NFrame rs)) (vs_saved : List Nat) :
    List (List Ty) → List (TFlat rs) → List ((ts : List Ty) × Cont ts) → Prop
  | nil : FwdEntriesRel fuel Q ls_tgt vs_saved [] [] []
  | cons {ts : List Ty} (b : TFlat rs) (J : Cont ts)
      {tyRest : List (List Ty)} {entries : List (TFlat rs)}
      {seg : List ((ts : List Ty) × Cont ts)} :
      (∀ f ≤ fuel, ∀ (hs' : List CallHint) (xs : Tup Val ts) (xns : List Nat) (m' : Mem 64)
          (s s' : SlabMem) (rets : List Nat),
        (∀ h ∈ hs', SlabRuns h.fn h.as h.rs h.args h.pre h.rets h.post) →
        TupNatRel xs xns → s.Rel m' →
        interpNH hs' f ls_tgt (pushRevN xns vs_saved) b s = some (rets, s') →
        (∀ r m'', TupNatRel r rets → s'.Rel m'' → Q r m'') →
        J xs m') →
      FwdEntriesRel fuel Q ls_tgt vs_saved tyRest entries seg →
      FwdEntriesRel fuel Q ls_tgt vs_saved (ts :: tyRest) (b :: entries) (⟨ts, J⟩ :: seg)

private theorem fwdEntriesRel_mono {fuel fuel' : Nat} (hle : fuel ≤ fuel')
    {rs : List Ty} {Q : Post rs} {ls_tgt : List (NFrame rs)} {vs_saved : List Nat}
    {tys : List (List Ty)} {entries : List (TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)}
    (h : FwdEntriesRel fuel' Q ls_tgt vs_saved tys entries seg) :
    FwdEntriesRel fuel Q ls_tgt vs_saved tys entries seg := by
  induction h with
  | nil => exact .nil
  | cons b J hJ _ ih => exact .cons b J (fun f hf => hJ f (Nat.le_trans hf hle)) ih

private theorem fwdEntriesRel_append {fuel : Nat} {rs : List Ty}
    {Q : Post rs} {ls_tgt : List (NFrame rs)} {vs_saved : List Nat}
    {t1 t2 : List (List Ty)} {e1 e2 : List (TFlat rs)} {s1 s2 : List ((ts : List Ty) × Cont ts)}
    (h1 : FwdEntriesRel fuel Q ls_tgt vs_saved t1 e1 s1)
    (h2 : FwdEntriesRel fuel Q ls_tgt vs_saved t2 e2 s2) :
    FwdEntriesRel fuel Q ls_tgt vs_saved (t1 ++ t2) (e1 ++ e2) (s1 ++ s2) := by
  induction h1 generalizing t2 e2 s2 with
  | nil => exact h2
  | cons b J hJ _ ih =>
    simp only [List.cons_append]; exact .cons b J hJ (ih h2)

private theorem fwdEntriesRel_length {fuel : Nat} {rs : List Ty}
    {Q : Post rs} {ls_tgt : List (NFrame rs)} {vs_saved : List Nat}
    {tys : List (List Ty)} {entries : List (TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)}
    (h : FwdEntriesRel fuel Q ls_tgt vs_saved tys entries seg) :
    entries.length = seg.length ∧ tys.length = seg.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ _ _ ih => simp [ih.1, ih.2]

private theorem fwdEntriesRel_listGet? {fuel : Nat} {rs : List Ty}
    {Q : Post rs} {ls_tgt : List (NFrame rs)} {vs_saved : List Nat}
    {tys : List (List Ty)} {entries : List (TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)}
    (hrel : FwdEntriesRel fuel Q ls_tgt vs_saved tys entries seg) :
    ∀ idx, match listGet? tys idx, listGet? entries idx, listGet? seg idx with
      | some ts, some b, some ⟨ts', J⟩ =>
        ∃ h : ts = ts',
          ∀ f ≤ fuel, ∀ (hs' : List CallHint) (xs : Tup Val ts) (xns : List Nat) (m' : Mem 64)
              (s s' : SlabMem) (rets : List Nat),
            (∀ h ∈ hs', SlabRuns h.fn h.as h.rs h.args h.pre h.rets h.post) →
            TupNatRel xs xns → s.Rel m' →
            interpNH hs' f ls_tgt (pushRevN xns vs_saved) b s = some (rets, s') →
            (∀ r m'', TupNatRel r rets → s'.Rel m'' → Q r m'') →
            (h ▸ J) xs m'
      | none, none, none => True
      | _, _, _ => False
  | 0 => by
    cases hrel with
    | nil => trivial
    | cons _ _ hJ _ => exact ⟨rfl, hJ⟩
  | idx + 1 => by
    cases hrel with
    | nil => trivial
    | cons _ _ _ hrest => exact fwdEntriesRel_listGet? hrest idx

private inductive FwdFramesRel (fuel : Nat) {rs : List Ty} (Q : Post rs) :
    List (List Ty) → List (NFrame rs) → List ((ts : List Ty) × Cont ts) → Prop
  | nil : FwdFramesRel fuel Q [] [] []
  | cons (tys : List (List Ty)) (frame : NFrame rs) (rest : List (NFrame rs))
      (seg ls_d' : List ((ts : List Ty) × Cont ts)) (tyRest : List (List Ty)) :
      FwdEntriesRel fuel Q (frame :: rest) frame.vs tys frame.entries seg →
      FwdFramesRel fuel Q tyRest rest ls_d' →
      FwdFramesRel fuel Q (tys ++ tyRest) (frame :: rest) (seg ++ ls_d')

private theorem fwdFramesRel_mono {fuel fuel' : Nat} (hle : fuel ≤ fuel')
    {rs : List Ty} {Q : Post rs} {lsTys : List (List Ty)}
    {ls_i : List (NFrame rs)} {ls_d : List ((ts : List Ty) × Cont ts)}
    (h : FwdFramesRel fuel' Q lsTys ls_i ls_d) :
    FwdFramesRel fuel Q lsTys ls_i ls_d := by
  induction h with
  | nil => exact .nil
  | cons tys frame rest seg ls_d' tyRest hE _ ih =>
    exact .cons tys frame rest seg ls_d' tyRest (fwdEntriesRel_mono hle hE) ih

private theorem fwdFramesRel_lookup {fuel : Nat} {rs : List Ty}
    {Q : Post rs} {lsTys : List (List Ty)}
    {ls_i : List (NFrame rs)} {ls_d : List ((ts : List Ty) × Cont ts)}
    (hrel : FwdFramesRel fuel Q lsTys ls_i ls_d) :
    ∀ (ts : List Ty) (j : Nat) (b : TFlat rs) (vs_tgt : List Nat) (ls_tgt : List (NFrame rs)),
      listGet? lsTys j = some ts →
      lookupLabelN ls_i j = some (b, vs_tgt, ls_tgt) →
      ∃ j' : Cont ts, lookupL ls_d ts j = some j' ∧
        ∀ f ≤ fuel, ∀ (hs' : List CallHint) (xs : Tup Val ts) (xns : List Nat) (m' : Mem 64)
            (s s' : SlabMem) (rets : List Nat),
          (∀ h ∈ hs', SlabRuns h.fn h.as h.rs h.args h.pre h.rets h.post) →
          TupNatRel xs xns → s.Rel m' →
          interpNH hs' f ls_tgt (pushRevN xns vs_tgt) b s = some (rets, s') →
          (∀ r m'', TupNatRel r rets → s'.Rel m'' → Q r m'') →
          j' xs m' := by
  induction hrel with
  | nil => intro _ _ _ _ _ hty _; simp [listGet?] at hty
  | cons tys frame rest seg ls_d' tyRest hEntries _ ih =>
    intro ts j b vs_tgt ls_tgt hty hlook
    obtain ⟨hlenE, hlenT⟩ := fwdEntriesRel_length hEntries
    dsimp only [lookupLabelN] at hlook
    cases hgE : listGet? frame.entries j with
    | some b' =>
      rw [hgE] at hlook; cases hlook
      have hlt : j < frame.entries.length :=
        match Nat.lt_or_ge j frame.entries.length with
        | Or.inl h => h
        | Or.inr h => by rw [listGet?_eq_none h] at hgE; cases hgE
      rw [listGet?_append_left tys tyRest j (by omega)] at hty
      have hget := fwdEntriesRel_listGet? hEntries j
      rw [hty, hgE] at hget
      cases hgS : listGet? seg j with
      | none => rw [hgS] at hget; exact hget.elim
      | some entry =>
        rcases entry with ⟨ts', J⟩; rw [hgS] at hget
        rcases hget with ⟨rfl, hJ⟩
        refine ⟨J, ?_, hJ⟩
        dsimp only [lookupL]
        rw [listGet?_append_left seg ls_d' j (by omega), hgS]
        exact castListTy_self_eq ts J
    | none =>
      rw [hgE] at hlook
      have hge : frame.entries.length ≤ j :=
        match Nat.lt_or_ge j frame.entries.length with
        | Or.inr h => h
        | Or.inl h => by
          obtain ⟨x, hx⟩ := listGet?_isSome_of_lt h
          rw [hx] at hgE; cases hgE
      rw [listGet?_append_right tys tyRest j (by omega)] at hty
      rw [hlenT, ← hlenE] at hty
      obtain ⟨j', hj', hcont⟩ := ih ts (j - frame.entries.length) b vs_tgt ls_tgt hty hlook
      refine ⟨j', ?_, hcont⟩
      dsimp only [lookupL]
      rw [listGet?_append_right seg ls_d' j (by omega), ← hlenE]
      exact hj'
where
  castListTy_self_eq {f : List Ty → Type} (ts : List Ty) (v : f ts) :
      castListTy ts ts v = some v := by
    dsimp only [castListTy]
    cases h : listTyDecEq ts ts with
    | isFalse hn => exact absurd rfl hn
    | isTrue _ => rfl
  listGet?_eq_none {α : Type _} {l : List α} {i : Nat} (h : l.length ≤ i) :
      listGet? l i = none := by
    induction l generalizing i with
    | nil => rfl
    | cons _ l ih =>
      cases i with
      | zero => simp at h
      | succ i => exact ih (by simp only [List.length_cons] at h; omega)
  listGet?_isSome_of_lt {α : Type _} {l : List α} {i : Nat} (h : i < l.length) :
      ∃ x, listGet? l i = some x := by
    induction l generalizing i with
    | nil => simp at h
    | cons x l ih =>
      cases i with
      | zero => exact ⟨x, rfl⟩
      | succ i => exact ih (by simp only [List.length_cons] at h; omega)

private theorem pushBlocksN_append {rs : List Ty} :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) → (acc : List (TFlat rs)) →
    pushBlocksN bodies acc = pushBlocksN bodies [] ++ acc
  | [], .nil, _ => rfl
  | _ :: _, .cons b bs, acc => by
    change pushBlocksN bs (b :: acc) = pushBlocksN bs [b] ++ acc
    rw [pushBlocksN_append bs (b :: acc), pushBlocksN_append bs [b]]
    simp only [List.append_assoc, List.singleton_append]

private theorem pushBlocksTy_append {rs : List Ty} :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) → (acc : List (List Ty)) →
    pushBlocksTy bodies acc = pushBlocksTy bodies [] ++ acc
  | [], .nil, _ => rfl
  | _ :: _, .cons (ts := ts) _ bs, acc => by
    change pushBlocksTy bs (ts :: acc) = pushBlocksTy bs [ts] ++ acc
    rw [pushBlocksTy_append bs (ts :: acc), pushBlocksTy_append bs [ts]]
    simp only [List.append_assoc, List.singleton_append]

private theorem fwdEntriesRel_of_closed {fuel : Nat} {rs : List Ty}
    {Q : Post rs} {X : XPost} {vsTys : List Ty} {lsTys : List (List Ty)}
    {vs : List ((t : Ty) × Val t)} {ns : List Nat}
    {ls_tgt : List (NFrame rs)} {ls_d' : List ((ts : List Ty) × Cont ts)}
    (hstep : ∀ {ts : List Ty} (b : TFlat rs) (xs : Tup Val ts) (xns : List Nat) (m' : Mem 64)
        (f : Nat) (hs' : List CallHint) (s s' : SlabMem) (rets : List Nat),
      f ≤ fuel →
      checkTFlat (ts.reverse ++ vsTys) lsTys b = true →
      (∀ h ∈ hs', SlabRuns h.fn h.as h.rs h.args h.pre h.rets h.post) →
      TupNatRel xs xns → s.Rel m' →
      interpNH hs' f ls_tgt (pushRevN xns ns) b s = some (rets, s') →
      (∀ r m'', TupNatRel r rets → s'.Rel m'' → Q r m'') →
      wp ariscaSlabEnv Q X (denote Val Cont b (pushTup xs vs) ls_d') m') :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) → (Js : Tup Cont sig) →
    checkTFlat.checkTBlocks vsTys lsTys bodies = true →
    Closed ariscaSlabEnv Q X (denoteB Val Cont bodies vs ls_d') Js →
    FwdEntriesRel fuel Q ls_tgt ns
      (pushBlocksTy bodies []) (pushBlocksN bodies []) (pushTup Js [])
  | [], .nil, (), _, _ => .nil
  | ts :: _, .cons b bs, (J, Js'), hchk, hcl => by
    dsimp only [Closed, denoteB] at hcl
    rcases hcl with ⟨hJb, hJbs⟩
    simp only [checkTFlat.checkTBlocks, Bool.and_eq_true] at hchk
    change FwdEntriesRel fuel Q ls_tgt ns
      (pushBlocksTy bs [ts]) (pushBlocksN bs [b]) (pushTup Js' [⟨ts, J⟩])
    rw [pushBlocksTy_append bs [ts], pushBlocksN_append bs [b],
      pushTup_append Js' [⟨ts, J⟩]]
    refine fwdEntriesRel_append
      (fwdEntriesRel_of_closed hstep bs Js' hchk.2 hJbs)
      (.cons b J (fun f hf hs' xs xns m' s s' rets hhs' htx hSrel hrun hQ =>
        hJb xs m' (hstep b xs xns m' f hs' s s' rets hf hchk.1 hhs' htx hSrel hrun hQ)) .nil)

private theorem interpNH_wp_complete :
    (fuel : Nat) → ∀ {rs : List Ty} (Q : Post rs) (X : XPost)
      (hs : List CallHint) (vsTys : List Ty) (lsTys : List (List Ty))
      (ls_i : List (NFrame rs)) (ls_d : List ((ts : List Ty) × Cont ts))
      (vs : List ((t : Ty) × Val t)) (ns : List Nat) (tf : TFlat rs)
      (s s' : SlabMem) (rets : List Nat) (m : Mem 64),
      checkTFlat vsTys lsTys tf = true →
      (∀ h ∈ hs, SlabRuns h.fn h.as h.rs h.args h.pre h.rets h.post) →
      VsRel vsTys vs ns →
      FwdFramesRel (fuel - 1) Q lsTys ls_i ls_d →
      s.Rel m →
      interpNH hs fuel ls_i ns tf s = some (rets, s') →
      (∀ r m', TupNatRel r rets → s'.Rel m' → Q r m') →
      wp ariscaSlabEnv Q X (denote Val Cont tf vs ls_d) m := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro rs Q X hs vsTys lsTys ls_i ls_d vs ns tf s s' rets m
      hchk hhs hVs hFrel hSrel hrun hQ
    cases fuel with
    | zero => cases hrun
    | succ fuel =>
      have hlt : fuel < fuel + 1 := Nat.lt_succ_self fuel
      have hFrel' : FwdFramesRel (fuel - 1) Q lsTys ls_i ls_d :=
        fwdFramesRel_mono (Nat.sub_le fuel 1) hFrel
      cases tf with
      | let_ op k =>
        simp only [checkTFlat, Bool.and_eq_true] at hchk
        dsimp only [interpNH] at hrun
        cases ha : evalArgsN ns op.args with
        | none => rw [ha] at hrun; cases hrun
        | some ans =>
          rw [ha] at hrun; dsimp only at hrun
          cases hev : evalCodeN op.code ans with
          | none => rw [hev] at hrun; cases hrun
          | some rns =>
            rw [hev] at hrun; dsimp only at hrun
            obtain ⟨dargs, hdargs, hrelArgs⟩ := evalArgsN_sound hVs hchk.1 ha
            dsimp only [denote]; rw [hdargs]; dsimp only [wp]
            exact evalCodeN_wp op.code hrelArgs hev _ fun res hres =>
              ih fuel hlt Q X hs _ lsTys ls_i ls_d (pushTup res vs) (pushRevN rns ns) k
                s s' rets m hchk.2 hhs (vsRel_pushTup hres hVs) hFrel' hSrel hrun hQ
      | load t a k =>
        simp only [checkTFlat, Bool.and_eq_true] at hchk
        dsimp only [interpNH] at hrun
        cases ha : evalArgN ns a with
        | none => rw [ha] at hrun; cases hrun
        | some av =>
          rw [ha] at hrun; dsimp only at hrun
          cases hl : s.loadN t av with
          | none => rw [hl] at hrun; cases hrun
          | some v =>
            rw [hl] at hrun; dsimp only at hrun
            obtain ⟨da, hda, hna⟩ := evalArgN_sound hVs hchk.1 ha
            simp only [natOfVal, Option.some.injEq] at hna; subst hna
            obtain ⟨val, hval, hload⟩ := SlabMem.loadN_sound hSrel da.val.isLt hl
            rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hload
            dsimp only [denote]; rw [hda]; dsimp only [wp]
            exact ⟨val, hload,
              ih fuel hlt Q X hs (t :: vsTys) lsTys ls_i ls_d (⟨t, val⟩ :: vs) (v :: ns) k
                s s' rets m hchk.2 hhs (.cons hval hVs) hFrel' hSrel hrun hQ⟩
      | store v a k =>
        simp only [checkTFlat, Bool.and_eq_true] at hchk
        dsimp only [interpNH] at hrun
        cases hv : evalArgN ns v with
        | none => rw [hv] at hrun; cases hrun
        | some vv =>
          cases ha : evalArgN ns a with
          | none => rw [hv, ha] at hrun; cases hrun
          | some av =>
            rw [hv, ha] at hrun; dsimp only at hrun
            cases hst : s.storeN _ av vv with
            | none => rw [hst] at hrun; cases hrun
            | some s1 =>
              rw [hst] at hrun; dsimp only at hrun
              obtain ⟨dv, hdv, hnv⟩ := evalArgN_sound hVs hchk.1.1 hv
              obtain ⟨da, hda, hna⟩ := evalArgN_sound hVs hchk.1.2 ha
              simp only [natOfVal, Option.some.injEq] at hna; subst hna
              obtain ⟨hld, hrel1⟩ := SlabMem.storeN_sound hSrel da.val.isLt hnv hst
              rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hld hrel1
              dsimp only [denote]; rw [hdv, hda]; dsimp only [wp]
              exact ⟨hld,
                ih fuel hlt Q X hs vsTys lsTys ls_i ls_d vs ns k s1 s' rets
                  (LeanQbe.T.storeMem m _ da.val dv.val) hchk.2 hhs hVs hFrel' hrel1 hrun hQ⟩
      | @call f as bs args k =>
        simp only [checkTFlat, Bool.and_eq_true] at hchk
        dsimp only [interpNH] at hrun
        cases ha : evalArgsN ns args with
        | none => rw [ha] at hrun; cases hrun
        | some vargs =>
          rw [ha] at hrun; dsimp only at hrun
          obtain ⟨dargs, hdargs, hrelArgs⟩ := evalArgsN_sound hVs hchk.1 ha
          dsimp only [denote]; rw [hdargs]; dsimp only [wp]
          have hCallStep : ∀ (hs' : List CallHint) (crefs : List Nat) (s1 : SlabMem),
              (∀ h ∈ hs', SlabRuns h.fn h.as h.rs h.args h.pre h.rets h.post) →
              SlabRuns f as bs vargs s crefs s1 →
              interpNH hs' fuel ls_i (pushRevN crefs ns) k s1 = some (rets, s') →
              ∃ P E, ariscaSlabEnv f as bs (vals dargs) m P E ∧
                (∀ r m1, P r m1 →
                  wp ariscaSlabEnv Q X (denote Val Cont k (pushTup r vs) ls_d) m1) ∧
                (∀ g cs xs' m1, E g cs xs' m1 → X g cs xs' m1) := by
            intro hs' crefs s1 hhs' hsr hrunK
            refine ⟨fun r m1 => TupNatRel r crefs ∧ s1.Rel m1, fun _ _ _ _ => False,
              ⟨vargs, crefs, s, s1, hrelArgs, hSrel, hsr, fun _ _ hr hm1 => ⟨hr, hm1⟩⟩,
              fun r m1 ⟨hr, hm1⟩ =>
                ih fuel hlt Q X hs' _ lsTys ls_i ls_d (pushTup r vs) (pushRevN crefs ns) k
                  s1 s' rets m1 hchk.2 hhs' (vsRel_pushTup hr hVs) hFrel' hm1 hrunK hQ,
              fun _ _ _ _ h => h.elim⟩
          cases hs with
          | nil =>
            dsimp only at hrun
            cases hfn : lookupAriscaFn f with
            | none => rw [hfn] at hrun; cases hrun
            | some fn =>
              rw [hfn] at hrun; dsimp only at hrun
              split at hrun
              · rename_i hty
                simp only [Bool.and_eq_true, Ty.listBeq_iff_eq] at hty
                cases hc : interpNH [] fuel [] (pushRevN vargs []) fn.body s with
                | none => rw [hc] at hrun; cases hrun
                | some p =>
                  rcases p with ⟨crefs, s1⟩; rw [hc] at hrun; dsimp only at hrun
                  exact hCallStep [] crefs s1 (fun _ h => nomatch h)
                    (.mk f as bs fn [] fuel vargs crefs s s1 hfn hty.1 hty.2
                      (fun _ h => nomatch h) hc) hrun
              · cases hrun
          | cons h rest =>
            dsimp only at hrun
            split at hrun
            · rename_i hmatch
              simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at hmatch
              rcases hmatch with ⟨⟨⟨⟨hfnEq, hasEq⟩, hrsEq⟩, hargEq⟩, hsEq⟩
              have harg' := natListBeq_eq hargEq
              have hs' := SlabMem.eq_of_beq hsEq
              have hsr : SlabRuns f as bs vargs s h.rets h.post := by
                rw [← hfnEq, ← hasEq, ← hrsEq, harg', hs']
                exact hhs h (by simp)
              exact hCallStep rest h.rets h.post (fun h' hh' => hhs h' (by simp [hh'])) hsr hrun
            · cases hfn : lookupAriscaFn f with
              | none => rw [hfn] at hrun; cases hrun
              | some fn =>
                rw [hfn] at hrun; dsimp only at hrun
                split at hrun
                · rename_i hty
                  simp only [Bool.and_eq_true, Ty.listBeq_iff_eq] at hty
                  cases hc : interpNH [] fuel [] (pushRevN vargs []) fn.body s with
                  | none => rw [hc] at hrun; cases hrun
                  | some p =>
                    rcases p with ⟨crefs, s1⟩; rw [hc] at hrun; dsimp only at hrun
                    exact hCallStep (h :: rest) crefs s1 hhs
                      (.mk f as bs fn [] fuel vargs crefs s s1 hfn hty.1 hty.2
                        (fun _ h => nomatch h) hc) hrun
                · cases hrun
      | jnz c t e =>
        simp only [checkTFlat, Bool.and_eq_true] at hchk
        dsimp only [interpNH] at hrun
        cases hc : evalArgN ns c with
        | none => rw [hc] at hrun; cases hrun
        | some cv =>
          rw [hc] at hrun; dsimp only at hrun
          obtain ⟨dc, hdc, hnc⟩ := evalArgN_sound hVs hchk.1.1 hc
          dsimp only [denote]; rw [hdc]; dsimp only [wp]
          cases hcv : dc.val with
          | false =>
            rw [hcv] at hnc
            simp only [natOfVal, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hnc
            subst hnc
            simp only [show Nat.beq 0 0 = true from rfl, ↓reduceIte] at hrun
            exact ⟨fun h => (nomatch h), fun _ =>
              ih fuel hlt Q X hs vsTys lsTys ls_i ls_d vs ns e s s' rets m
                hchk.2 hhs hVs hFrel' hSrel hrun hQ⟩
          | true =>
            rw [hcv] at hnc
            simp only [natOfVal, ↓reduceIte, Option.some.injEq] at hnc
            subst hnc
            simp only [show Nat.beq 1 0 = false from rfl, Bool.false_eq_true, ↓reduceIte] at hrun
            exact ⟨fun _ =>
              ih fuel hlt Q X hs vsTys lsTys ls_i ls_d vs ns t s s' rets m
                hchk.1.2 hhs hVs hFrel' hSrel hrun hQ,
              fun h => (nomatch h)⟩
      | @jump ts j args =>
        simp only [checkTFlat, Bool.and_eq_true] at hchk
        dsimp only [interpNH] at hrun
        cases ha : evalArgsN ns args with
        | none => rw [ha] at hrun; cases hrun
        | some vargs =>
          rw [ha] at hrun; dsimp only at hrun
          cases hl : lookupLabelN ls_i j with
          | none => rw [hl] at hrun; cases hrun
          | some p =>
            rcases p with ⟨b, vs_t, ls_t⟩; rw [hl] at hrun; dsimp only at hrun
            have hty : listGet? lsTys j = some ts := by
              cases hg : listGet? lsTys j with
              | none => rw [hg] at hchk; simp at hchk
              | some ts' =>
                rw [hg] at hchk
                have heq := Ty.listBeq_iff_eq.mp hchk.2
                rw [heq]
            obtain ⟨dargs, hdargs, hrelArgs⟩ := evalArgsN_sound hVs hchk.1 ha
            obtain ⟨j', hj', hcont⟩ := fwdFramesRel_lookup hFrel ts j b vs_t ls_t hty hl
            dsimp only [denote]; rw [hj', hdargs]; dsimp only [wp]
            exact hcont fuel (Nat.le_refl fuel) hs (vals dargs) vargs m s s' rets hhs hrelArgs
              hSrel hrun hQ
      | ret vs' =>
        dsimp only [checkTFlat] at hchk
        dsimp only [interpNH] at hrun
        cases ha : evalArgsN ns vs' with
        | none => rw [ha] at hrun; cases hrun
        | some rns =>
          rw [ha] at hrun; cases hrun
          obtain ⟨dargs, hdargs, hrelArgs⟩ := evalArgsN_sound hVs hchk ha
          dsimp only [denote]; rw [hdargs]; dsimp only [wp]
          exact hQ (vals dargs) m hrelArgs hSrel
      | exit _ _ | hlt => cases hrun
      | group bodies k =>
        simp only [checkTFlat, Bool.and_eq_true] at hchk
        dsimp only [interpNH] at hrun
        dsimp only [denote, wp]
        intro Js hclosed
        let frame : NFrame rs := ⟨pushBlocksN bodies [], ns⟩
        let lsTys' := pushBlocksTy bodies [] ++ lsTys
        have hFrelNew : ∀ kk ≤ fuel,
            FwdFramesRel kk Q lsTys' (frame :: ls_i) (pushTup Js ls_d) := by
          intro kk
          induction kk with
          | zero =>
            intro _
            rw [pushTup_append Js ls_d]
            refine .cons (pushBlocksTy bodies []) frame ls_i (pushTup Js []) ls_d lsTys ?_
              (fwdFramesRel_mono (Nat.zero_le _) hFrel)
            exact fwdEntriesRel_of_closed
              (fun _ _ _ _ f _ _ _ _ hf _ _ _ _ hr _ => by
                have : f = 0 := by omega
                subst this; cases hr)
              bodies Js hchk.1 hclosed
          | succ kk ihk =>
            intro hkle
            rw [pushTup_append Js ls_d]
            refine .cons (pushBlocksTy bodies []) frame ls_i (pushTup Js []) ls_d lsTys ?_
              (fwdFramesRel_mono hkle hFrel)
            refine fwdEntriesRel_of_closed ?_ bodies Js hchk.1 hclosed
            intro ts b xs xns m' f hs' s0 s0' rets0 hf hcb hhs' htx hS0 hr0 hQ0
            cases f with
            | zero => cases hr0
            | succ f0 =>
              have hF0 := fwdFramesRel_mono (by omega : f0 ≤ kk) (ihk (by omega))
              exact ih (f0 + 1) (by omega) Q X hs' (ts.reverse ++ vsTys) lsTys'
                (frame :: ls_i) (pushTup Js ls_d) (pushTup xs vs) (pushRevN xns ns) b
                s0 s0' rets0 m' hcb hhs' (vsRel_pushTup htx hVs) hF0 hS0 hr0 hQ0
        exact ih fuel hlt Q X hs vsTys lsTys' (frame :: ls_i) (pushTup Js ls_d) vs ns k
          s s' rets m hchk.2 hhs hVs (hFrelNew (fuel - 1) (Nat.sub_le fuel 1)) hSrel hrun hQ

private theorem eq_of_nodup_map {α β : Type _} {f : α → β} :
    ∀ {l : List α} {a b : α}, (l.map f).Nodup → a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => nomatch ha
  | x :: xs, a, b, hnd, ha, hb, hfeq => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · exact absurd (hfeq ▸ List.mem_map_of_mem hb) hnd.1
    · exact absurd (hfeq.symm ▸ List.mem_map_of_mem ha) hnd.1
    · exact eq_of_nodup_map hnd.2 ha hb hfeq

/-- Closed `ModuleOk` for `ariscaModule` against `ariscaSlabEnv` (`<= std3`). -/
public theorem ariscaSlabEnv_moduleOk : ModuleOk ariscaSlabEnv ariscaModule := by
  have hModEq : ariscaModule.fns = Build.ariscaFlatFns.map TFlatFn.toFn :=
    Build.ariscaFlatMod_fns_eq.symm.trans Build.ariscaFlatMod_fns_flat_eq
  have hFlatNodup : (Build.ariscaFlatFns.map TFlatFn.name).Nodup := by
    have hnd := Module.fns_namesNodup_of_checkAcyclic ariscaModule_checkAcyclic
    rw [hModEq, List.map_map] at hnd
    exact hnd
  refine Module.moduleOk_of_checkAcyclic ariscaModule_checkAcyclic ariscaModule_wf ?_
  intro fn hfn
  rw [hModEq, List.mem_map] at hfn
  obtain ⟨tfn, htfnMem, rfl⟩ := hfn
  intro xs m Q X hspec
  rcases hspec with ⟨args, rets, s, s', hargs, hsRel, hrun, hQ⟩
  rcases hrun with ⟨_, _, _, fn', hs, fuel, _, _, _, _, hlk, has, hrs, hhints, hinterp⟩
  have ⟨hfn'Mem, hfn'Name⟩ := lookupAriscaFn_mem hlk
  have hEq : fn' = tfn := eq_of_nodup_map hFlatNodup hfn'Mem htfnMem hfn'Name
  subst hEq
  exact interpNH_wp_complete fuel Q X hs fn'.as.reverse [] [] []
    (pushTup (as := fn'.as) xs []) (pushRevN args []) fn'.body s s' rets m
    (lookupAriscaFn_typed hlk) hhints
    (by
      have h := vsRel_pushTup (ts := fn'.as) hargs .nil
      simpa only [List.append_nil] using h)
    .nil hsRel hinterp hQ

/-! ## 5. Checkpointed Proof Helper (`stepCheck` / `SlabRuns.of_stepCheck`) -/

/-- Kernel-reducible single-checkpoint predicate for `t_kernel_rfl` proofs. -/
@[expose] public noncomputable def stepCheck (fn : TFlatFn) (hs : List CallHint) (fuel : Nat)
    (args : List Nat) (pre : SlabMem) (rets : List Nat) (post : SlabMem) : Bool :=
  match interpNH hs fuel [] (pushRevN args []) fn.body pre with
  | some (r, s') => natListBeq r rets && s'.beq post
  | none => false

/-- Lift a `t_kernel_rfl` `stepCheck` proof and verified `CallHint`s into `SlabRuns`. -/
public theorem SlabRuns.of_stepCheck {f : Sym} {as bs : List Ty} {fn : TFlatFn}
    {hs : List CallHint} {fuel : Nat} {args rets : List Nat} {pre post : SlabMem}
    (hfn : lookupAriscaFn f = some fn) (has : fn.as = as) (hrs : fn.rs = bs)
    (hhints : ∀ h ∈ hs, SlabRuns h.fn h.as h.rs h.args h.pre h.rets h.post)
    (hchk : stepCheck fn hs fuel args pre rets post = true) :
    SlabRuns f as bs args pre rets post := by
  unfold stepCheck at hchk
  cases hi : interpNH hs fuel [] (pushRevN args []) fn.body pre with
  | none => rw [hi] at hchk; cases hchk
  | some p =>
    rcases p with ⟨r, s'⟩
    rw [hi] at hchk
    simp only [Bool.and_eq_true] at hchk
    rw [natListBeq_eq hchk.1, SlabMem.eq_of_beq hchk.2] at hi
    exact .mk f as bs fn hs fuel args rets pre post hfn has hrs hhints hi

end LeanQbe.T.Examples.Arisca.Proofs.FullNvCore
