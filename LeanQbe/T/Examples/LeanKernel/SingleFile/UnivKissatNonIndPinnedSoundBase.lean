/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpTop
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# SingleFile Kissat10 Non-Inductive Pinned Soundness Base — Universal Postcondition Intersection
(`SingleFile/UnivKissatNonIndPinnedSoundBase`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `0` `maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` new open hypothesis structures) QBE/IR universal postcondition intersection core
powering the Pin 3 (`CodeSpecAll`) discharge in `UnivKissatNonIndPinnedSoundModeV`:

- `EnvAll`, `CodeSpecXMono`: universal non-empty postcondition conjunction and exit monotonicity.
- `opCode_wp_all`, `func_wpRoInd_all`: full QBE opcode & `Func.wpRoInd` intersection theorems.
- `foldFnEnv_postMono`, `foldFnEnv_all`, `extendSemEnv_postMono`, `extendSemEnv_all`: environment
  combinator preservation lemmas.
- `nativeBinRcSpec_all`, `lkSfNativeBinsCodeSpec_single_all`: unconditional `CodeSpecAll` for
  singleton verified native binary specs.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatNonIndPinnedSoundBase

open Std.ExtHashMap
open LeanQbe.T hiding VEnv
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.Rep
open LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs (SpecMono)
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb (VerifiedNativeBin)
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpBase (EnvPostMono)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpTop (CodeSpecAll)
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKissatNonIndPinnedSoundBase leaked arch imports: {arch.toList}"

public section

/-! ## 1. Pin 3: `EnvAll`, `Func.wpRoInd_all`, `RoCallbackCodeAddrInj`, & `CodeSpecAll` -/

/-- Universal non-empty postcondition conjunction for an `Env`. -/
@[expose] def EnvAll (Γ : Env) : Prop :=
  ∀ {ι : Type} [Nonempty ι] {f : Sym} {as bs : List Ty} {xs : Tup Val as}
    {m : Mem 64} {Qs : ι → Post bs} {X : XPost},
    (∀ i, Γ f as bs xs m (Qs i) X) →
    Γ f as bs xs m (fun r m' => ∀ i, Qs i r m') X

/-- Exit-postcondition monotonicity for a `CodeSpecEnv`. -/
@[expose] def CodeSpecXMono (Ψ : CodeSpecEnv) : Prop :=
  ∀ p as bs xs m Q (X X' : XPost),
    (∀ g cs ys m', X g cs ys m' → X' g cs ys m') →
    Ψ p as bs xs m Q X → Ψ p as bs xs m Q X'


private theorem floatResultWp_all {ι : Type} [Nonempty ι] (f : Fmt)
    (res : Float.Model.UnpackedFloat) {Ps : ι → BitVec f.width → Prop}
    (h : ∀ i, floatResultWp f res (Ps i)) :
    floatResultWp f res (fun r => ∀ i, Ps i r) := by
  dsimp only [floatResultWp] at h ⊢
  cases hnan : res.isNaN
  · intro i; have hi := h i; rw [hnan] at hi; exact hi
  · intro r hr i; have hi := h i; rw [hnan] at hi; exact hi r hr

private theorem liftFloatRel1_all_clean {ι : Type} [Nonempty ι]
    (op : Float.Model.Format → Float.Model.UnpackedFloat → Float.Model.UnpackedFloat) :
    ∀ (t : Ty) (a : Val t) (Ps : ι → Val t → Prop),
      (∀ i, liftFloatRel1 op t a (Ps i)) → liftFloatRel1 op t a (fun r => ∀ i, Ps i r) := by
  intro t
  induction t with
  | bool => intro a Ps h i; exact h i
  | bits _ => intro a Ps h i; exact h i
  | float f => intro a Ps h; exact floatResultWp_all f _ h
  | pair s u ihs ihu =>
    intro a Ps h
    have h1 : liftFloatRel1 op s a.1
        (fun x => ∀ i, liftFloatRel1 op u a.2 (fun y => Ps i (x, y))) :=
      ihs a.1 _ h
    exact liftFloatRel1_mono op s a.1 _ _ (fun x hx => ihu a.2 _ hx) h1

private theorem liftFloatRel2_all {ι : Type} [Nonempty ι]
    (op : Float.Model.Format → Float.Model.UnpackedFloat → Float.Model.UnpackedFloat →
      Float.Model.UnpackedFloat) :
    ∀ (t : Ty) (a b : Val t) (Ps : ι → Val t → Prop),
      (∀ i, liftFloatRel2 op t a b (Ps i)) → liftFloatRel2 op t a b (fun r => ∀ i, Ps i r) := by
  intro t
  induction t with
  | bool => intro a b Ps h i; exact h i
  | bits _ => intro a b Ps h i; exact h i
  | float f => intro a b Ps h; exact floatResultWp_all f _ h
  | pair s u ihs ihu =>
    intro a b Ps h
    have h1 := ihs a.1 b.1 _ h
    exact liftFloatRel2_mono op s a.1 b.1 _ _ (fun x hx => ihu a.2 b.2 _ hx) h1

private theorem liftFloatRel3_all {ι : Type} [Nonempty ι]
    (op : Float.Model.Format → Float.Model.UnpackedFloat → Float.Model.UnpackedFloat →
      Float.Model.UnpackedFloat → Float.Model.UnpackedFloat) :
    ∀ (t : Ty) (a b c : Val t) (Ps : ι → Val t → Prop),
      (∀ i, liftFloatRel3 op t a b c (Ps i)) → liftFloatRel3 op t a b c (fun r => ∀ i, Ps i r) := by
  intro t
  induction t with
  | bool => intro a b c Ps h i; exact h i
  | bits _ => intro a b c Ps h i; exact h i
  | float f => intro a b c Ps h; exact floatResultWp_all f _ h
  | pair s u ihs ihu =>
    intro a b c Ps h
    have h1 := ihs a.1 b.1 c.1 _ h
    exact liftFloatRel3_mono op s a.1 b.1 c.1 _ _ (fun x hx => ihu a.2 b.2 c.2 _ hx) h1

private theorem convertFloat_all {ι : Type} [Nonempty ι] (f g : Fmt) (a : BitVec f.width)
    {Ps : ι → BitVec g.width → Prop} (h : ∀ i, convertFloat f g a (Ps i)) :
    convertFloat f g a (fun r => ∀ i, Ps i r) := by
  dsimp only [convertFloat] at h ⊢
  cases hu : unpackFloat f a with
  | notANumber => intro r hr i; have hi := h i; rw [hu] at hi; exact hi r hr
  | finite _ _ _ _ => intro i; have hi := h i; rw [hu] at hi; exact hi
  | zero _ => intro i; have hi := h i; rw [hu] at hi; exact hi
  | infinity _ => intro i; have hi := h i; rw [hu] at hi; exact hi

private theorem convertFloatTree_all {ι : Type} [Nonempty ι] :
    ∀ (s d : Ty) (a : Val s) (Ps : ι → Val d → Prop),
      (∀ i, convertFloatTree s d a (Ps i)) → convertFloatTree s d a (fun r => ∀ i, Ps i r) := by
  intro s
  induction s with
  | float sf =>
    intro d a Ps h
    cases d with
    | float df => exact convertFloat_all sf df a h
    | bool | bits _ | pair _ _ => intro i; exact h i
  | pair s1 s2 ih1 ih2 =>
    intro d a Ps h
    cases d with
    | pair d1 d2 =>
      have h1 := ih1 d1 a.1 _ h
      exact convertFloatTree_mono s1 d1 a.1 (fun x hx => ih2 d2 a.2 _ hx) h1
    | bool | bits _ | float _ => intro i; exact h i
  | bool => intro d a Ps h i; exact h i
  | bits _ => intro d a Ps h i; exact h i

/-- Universal non-empty postcondition conjunction for every QBE `OpCode` (including NaN-payload
floating-point ops and out-of-range float-to-int conversions). -/
theorem opCode_wp_all {ι : Type} [Nonempty ι] {as rs : List Ty} (c : OpCode as rs)
    (xs : Tup Val as) (Ps : ι → Tup Val rs → Prop)
    (h : ∀ i, c.wp xs (Ps i)) :
    c.wp xs (fun r => ∀ i, Ps i r) := by
  obtain ⟨i0⟩ := ‹Nonempty ι›
  cases c with
  | udiv _ | sdiv _ | urem _ | srem _ =>
    exact ⟨(h i0).1, fun i => (h i).2⟩
  | fadd t =>
    exact liftFloatRel2_all Float.Model.UnpackedFloat.add t xs.1 xs.2.1
      (fun i r => Ps i (r, ())) h
  | fsub t =>
    exact liftFloatRel2_all Float.Model.UnpackedFloat.sub t xs.1 xs.2.1
      (fun i r => Ps i (r, ())) h
  | fmul t =>
    exact liftFloatRel2_all Float.Model.UnpackedFloat.mul t xs.1 xs.2.1
      (fun i r => Ps i (r, ())) h
  | fdiv t =>
    exact liftFloatRel2_all Float.Model.UnpackedFloat.div t xs.1 xs.2.1
      (fun i r => Ps i (r, ())) h
  | ffma t =>
    exact liftFloatRel3_all Float.Model.UnpackedFloat.fma t xs.1 xs.2.1 xs.2.2.1
      (fun i r => Ps i (r, ())) h
  | fsqrt t =>
    exact liftFloatRel1_all_clean Float.Model.UnpackedFloat.sqrt t xs.1
      (fun i r => Ps i (r, ())) h
  | fptoui f n =>
    dsimp only [OpCode.wp] at h ⊢
    cases ht : truncToInt (unpackFloat f xs.1) with
    | none => intro v i; have hi := h i; rw [ht] at hi; exact hi v
    | some z =>
      dsimp only
      by_cases hrg : 0 ≤ z ∧ z < (2 ^ n : Int)
      · rw [ite_eq_left hrg]; intro i
        have hi := h i; rw [ht] at hi; dsimp only at hi; rw [ite_eq_left hrg] at hi; exact hi
      · rw [ite_eq_right hrg]; intro v i
        have hi := h i; rw [ht] at hi; dsimp only at hi; rw [ite_eq_right hrg] at hi; exact hi v
  | fptosi f n =>
    dsimp only [OpCode.wp] at h ⊢
    by_cases hn0 : n = 0
    · rw [ite_eq_left hn0]; intro v i; have hi := h i; rw [ite_eq_left hn0] at hi; exact hi v
    · rw [ite_eq_right hn0]
      cases ht : truncToInt (unpackFloat f xs.1) with
      | none =>
        intro v i; have hi := h i; rw [ite_eq_right hn0, ht] at hi; exact hi v
      | some z =>
        dsimp only
        by_cases hrg : -(2 ^ (n - 1) : Int) ≤ z ∧ z < (2 ^ (n - 1) : Int)
        · rw [ite_eq_left hrg]; intro i
          have hi := h i; rw [ite_eq_right hn0, ht] at hi; dsimp only at hi
          rw [ite_eq_left hrg] at hi; exact hi
        · rw [ite_eq_right hrg]; intro v i
          have hi := h i; rw [ite_eq_right hn0, ht] at hi; dsimp only at hi
          rw [ite_eq_right hrg] at hi; exact hi v
  | fcvt f g =>
    exact convertFloat_all f g xs.1 (Ps := fun i r => Ps i (r, ())) h
  | vfcvt s d =>
    exact convertFloatTree_all s d xs.1 (fun i r => Ps i (r, ())) h
  | cmp _ _ _ hEq | fcmp _ _ _ hEq =>
    subst hEq; rcases xs with ⟨a, b, ⟨⟩⟩; intro i; exact h i
  | blend _ _ hEq =>
    subst hEq; rcases xs with ⟨c, a, b, ⟨⟩⟩; intro i; exact h i
  | _ => intro i; exact h i

private def LabelEnvLe (ls₁ ls₂ : List ((ts : List Ty) × Cont ts)) : Prop :=
  ∀ (ts : List Ty) (idx : Nat) (j₁ : Cont ts),
    lookupL ls₁ ts idx = some j₁ →
    ∃ j₂, lookupL ls₂ ts idx = some j₂ ∧ ∀ xs m, j₁ xs m → j₂ xs m

private def TupContLe : {sig : List (List Ty)} → Tup Cont sig → Tup Cont sig → Prop
  | [], (), () => True
  | _ :: _, (j₁, Js₁), (j₂, Js₂) =>
      (∀ xs m, j₁ xs m → j₂ xs m) ∧ TupContLe Js₁ Js₂

private theorem labelEnvLe_cons {ts0 : List Ty} {d₁ d₂ : Cont ts0}
    (hd : ∀ xs m, d₁ xs m → d₂ xs m)
    {ls₁ ls₂ : List ((ts : List Ty) × Cont ts)} (hls : LabelEnvLe ls₁ ls₂) :
    LabelEnvLe (⟨ts0, d₁⟩ :: ls₁) (⟨ts0, d₂⟩ :: ls₂) := by
  intro ts idx j₁ h
  cases idx with
  | zero =>
    dsimp only [lookupL, listGet?, castListTy] at h ⊢
    cases hdec : listTyDecEq ts0 ts with
    | isTrue heq =>
      subst heq; rw [hdec] at h; dsimp only at h ⊢; injection h with hEq; subst hEq
      exact ⟨d₂, rfl, hd⟩
    | isFalse _ => rw [hdec] at h; cases h
  | succ k => exact hls ts k j₁ h

private theorem labelEnvLe_pushTup :
    ∀ {sig : List (List Ty)} {Js₁ Js₂ : Tup Cont sig}
      {ls₁ ls₂ : List ((ts : List Ty) × Cont ts)},
      TupContLe Js₁ Js₂ → LabelEnvLe ls₁ ls₂ →
      LabelEnvLe (pushTup Js₁ ls₁) (pushTup Js₂ ls₂)
  | [], (), (), _, _, _, hls => hls
  | _ :: _, (_, _), (_, _), _, _, ⟨h1, h2⟩, hls => by
    dsimp only [pushTup]
    exact labelEnvLe_pushTup h2 (labelEnvLe_cons h1 hls)

private theorem closedRoInd_of_le_tup {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} :
    ∀ {sig : List (List Ty)} {bs : Blocks Val Cont rs sig} {Js₁ Js₂ : Tup Cont sig},
      ClosedRoInd ro Γ Ψ Q X bs Js₁ → TupContLe Js₁ Js₂ →
      ClosedRoInd ro Γ Ψ Q X bs Js₂
  | [], .nil, (), (), _, _ => trivial
  | _ :: _, .cons _ _, (_, _), (_, _), hc, ⟨hl1, hl2⟩ => by
    exact ⟨fun xs m hb => hl1 xs m (hc.1 xs m hb), closedRoInd_of_le_tup hc.2 hl2⟩

private theorem denoteB_closed_mono_ls {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} :
    ∀ {sig : List (List Ty)} (tb : TBlocks rs sig) (vs : List ((t : Ty) × Val t))
      {ls₁ ls₂ : List ((ts : List Ty) × Cont ts)} (Js : Tup Cont sig),
      (∀ (b : TFlat rs) (vs' : List ((t : Ty) × Val t))
        {l₁ l₂ : List ((ts : List Ty) × Cont ts)},
        sizeOf b < sizeOf tb →
        LabelEnvLe l₁ l₂ → ∀ m,
          wpRoInd ro Γ Ψ Q X (denote Val Cont b vs' l₁) m →
          wpRoInd ro Γ Ψ Q X (denote Val Cont b vs' l₂) m) →
      LabelEnvLe ls₁ ls₂ →
      ClosedRoInd ro Γ Ψ Q X (denoteB Val Cont tb vs ls₂) Js →
      ClosedRoInd ro Γ Ψ Q X (denoteB Val Cont tb vs ls₁) Js
  | [], .nil, _, _, _, (), _, _, _ => trivial
  | ts0 :: _, .cons b bs, vs, _, _, (_, Js), hmono, hls, hc => by
    have hltB : sizeOf b < sizeOf (TBlocks.cons (ts := ts0) b bs) := by
      simp only [TBlocks.cons.sizeOf_spec]; omega
    have hltBs : sizeOf bs < sizeOf (TBlocks.cons (ts := ts0) b bs) := by
      simp only [TBlocks.cons.sizeOf_spec]; omega
    exact ⟨fun xs m hb => hc.1 xs m (hmono b (pushTup xs vs) hltB hls m hb),
     denoteB_closed_mono_ls bs vs Js
       (fun b' vs' _ _ hlt' hl' m' hb' => hmono b' vs' (Nat.lt_trans hlt' hltBs) hl' m' hb')
       hls hc.2⟩

private theorem denote_wpRoInd_mono_ls {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    (tf : TFlat rs) :
    ∀ (vs : List ((t : Ty) × Val t)) {ls₁ ls₂ : List ((ts : List Ty) × Cont ts)}
      {Q : Post rs} {X : XPost},
      LabelEnvLe ls₁ ls₂ → ∀ m,
      wpRoInd ro Γ Ψ Q X (denote Val Cont tf vs ls₁) m →
      wpRoInd ro Γ Ψ Q X (denote Val Cont tf vs ls₂) m := by
  match tf with
  | .let_ op k =>
    intro vs ls₁ ls₂ Q X hls m h
    dsimp only [denote] at h ⊢
    cases hda : denoteArgs vs op.args with
    | none => rw [hda] at h; exact False.elim h
    | some args' =>
      rw [hda] at h; dsimp only at h ⊢
      exact Op.wp_mono (fun r hr => denote_wpRoInd_mono_ls k (pushTup r vs) hls m hr) h
  | .roAddr sym k =>
    intro vs ls₁ ls₂ Q X hls m ⟨p, hp, hk⟩
    exact ⟨p, hp, denote_wpRoInd_mono_ls k (⟨i64, p⟩ :: vs) hls m hk⟩
  | .fnAddr sym k =>
    intro vs ls₁ ls₂ Q X hls m ⟨p, hp, hk⟩
    exact ⟨p, hp, denote_wpRoInd_mono_ls k (⟨i64, p⟩ :: vs) hls m hk⟩
  | .load t a k =>
    intro vs ls₁ ls₂ Q X hls m h
    dsimp only [denote] at h ⊢
    cases hda : denoteArg vs a with
    | none => rw [hda] at h; exact False.elim h
    | some a' =>
      rw [hda] at h; dsimp only at h ⊢
      rcases h with ⟨v, hv, hk⟩
      exact ⟨v, hv, denote_wpRoInd_mono_ls k (⟨t, v⟩ :: vs) hls m hk⟩
  | .store v a k =>
    intro vs ls₁ ls₂ Q X hls m h
    dsimp only [denote] at h ⊢
    cases hdv : denoteArg vs v with
    | none => rw [hdv] at h; exact False.elim h
    | some v' =>
      cases hda : denoteArg vs a with
      | none => rw [hdv, hda] at h; exact False.elim h
      | some a' =>
        rw [hdv, hda] at h; dsimp only at h ⊢
        exact ⟨h.1, denote_wpRoInd_mono_ls k vs hls _ h.2⟩
  | .call f bs args k _ =>
    intro vs ls₁ ls₂ Q X hls m h
    dsimp only [denote] at h ⊢
    cases hda : denoteArgs vs args with
    | none => rw [hda] at h; exact False.elim h
    | some args' =>
      rw [hda] at h; dsimp only at h ⊢
      rcases h with ⟨P, E, hG, hP, hE⟩
      exact ⟨P, E, hG, fun r m' hr => denote_wpRoInd_mono_ls k (pushTup r vs) hls m' (hP r m' hr),
        hE⟩
  | .callTable tbl bs idx args k =>
    intro vs ls₁ ls₂ Q X hls m h
    dsimp only [denote] at h ⊢
    cases hdi : denoteArg vs idx with
    | none => rw [hdi] at h; exact False.elim h
    | some idx' =>
      cases hda : denoteArgs vs args with
      | none => rw [hdi, hda] at h; exact False.elim h
      | some args' =>
        rw [hdi, hda] at h; dsimp only at h ⊢
        rcases h with ⟨f, hf, P, E, hG, hP, hE⟩
        exact ⟨f, hf, P, E, hG,
          fun r m' hr => denote_wpRoInd_mono_ls k (pushTup r vs) hls m' (hP r m' hr), hE⟩
  | .callInd fn bs args k =>
    intro vs ls₁ ls₂ Q X hls m h
    dsimp only [denote] at h ⊢
    cases hdf : denoteArg vs fn with
    | none => rw [hdf] at h; exact False.elim h
    | some fn' =>
      cases hda : denoteArgs vs args with
      | none => rw [hdf, hda] at h; exact False.elim h
      | some args' =>
        rw [hdf, hda] at h; dsimp only at h ⊢
        rcases h with ⟨P, E, hG, hP, hE⟩
        exact ⟨P, E, hG, fun r m' hr => denote_wpRoInd_mono_ls k (pushTup r vs) hls m' (hP r m' hr),
          hE⟩
  | .stackalloc size align ts body k =>
    intro vs ls₁ ls₂ Q X hls m ⟨hok, h⟩
    refine ⟨hok, fun p bs hal hlen hdisj m_all hm done hdone => ?_⟩
    exact h p bs hal hlen hdisj m_all hm done fun res m_out ⟨m', hm', hk⟩ =>
      hdone res m_out ⟨m', hm', denote_wpRoInd_mono_ls k (pushTup res vs) hls m' hk⟩
  | .jnz c t e =>
    intro vs ls₁ ls₂ Q X hls m h
    dsimp only [denote] at h ⊢
    cases hdc : denoteArg vs c with
    | none => rw [hdc] at h; exact False.elim h
    | some c' =>
      rw [hdc] at h; dsimp only at h ⊢
      exact ⟨fun hc => denote_wpRoInd_mono_ls t vs hls m (h.1 hc),
             fun hc => denote_wpRoInd_mono_ls e vs hls m (h.2 hc)⟩
  | .jump (ts := ts) j args =>
    intro vs ls₁ ls₂ Q X hls m h
    dsimp only [denote] at h ⊢
    cases hl1 : lookupL ls₁ ts j with
    | none => rw [hl1] at h; exact False.elim h
    | some j₁ =>
      cases hda : denoteArgs vs args with
      | none => rw [hl1, hda] at h; exact False.elim h
      | some args' =>
        rw [hl1, hda] at h; dsimp only at h
        obtain ⟨j₂, hl2, hj⟩ := hls ts j j₁ hl1
        rw [hl2]; dsimp only; exact hj _ m h
  | .ret vs' => intro _ _ _ _ _ _ _ h; exact h
  | .exit _ _ => intro _ _ _ _ _ _ _ h; exact h
  | .hlt => intro _ _ _ _ _ _ _ h; exact h
  | .group bodies k =>
    intro vs ls₁ ls₂ Q X hls m h Js hc
    refine denote_wpRoInd_mono_ls k vs (labelEnvLe_pushTup (tupContLe_refl Js) hls) m (h Js ?_)
    exact denoteB_closed_mono_ls bodies vs Js
      (fun b vs' _ _ hlt hl' m' hb => denote_wpRoInd_mono_ls b vs' hl' m' hb)
      (labelEnvLe_pushTup (tupContLe_refl Js) hls) hc
termination_by sizeOf tf
decreasing_by
  all_goals simp_wf; omega
where
  tupContLe_refl : ∀ {sig : List (List Ty)} (Js : Tup Cont sig), TupContLe Js Js
    | [], () => trivial
    | _ :: _, (_, Js) => ⟨fun _ _ h => h, tupContLe_refl Js⟩

private theorem region_complement_unique {p : BitVec 64} {n : Nat} {m₁ m₂ m_out : Mem 64}
    (h1 : (Eq m₁ ⋆ region p n) m_out) (h2 : (Eq m₂ ⋆ region p n) m_out) : m₁ = m₂ := by
  obtain ⟨_, mr1, hu1, hd1, rfl, bs1, hl1, rfl⟩ := sep_iff.mp h1
  obtain ⟨_, mr2, hu2, hd2, rfl, bs2, hl2, rfl⟩ := sep_iff.mp h2
  apply Std.ExtHashMap.ext_getElem?; intro k
  by_cases hkr : k ∈ bs1.At p
  · have hkr2 : k ∈ bs2.At p := by
      rw [mem_At_iff] at hkr ⊢; rw [hl2, ← hl1]; exact hkr
    have hnin1 : k ∉ m₁ := fun hm => by
      have hbad : k ∈ m₁.inter (bs1.At p) := by rw [inter_eq, mem_inter_iff]; exact ⟨hm, hkr⟩
      rw [hd1] at hbad; exact absurd hbad (by simp)
    have hnin2 : k ∉ m₂ := fun hm => by
      have hbad : k ∈ m₂.inter (bs2.At p) := by rw [inter_eq, mem_inter_iff]; exact ⟨hm, hkr2⟩
      rw [hd2] at hbad; exact absurd hbad (by simp)
    rw [Std.ExtHashMap.getElem?_eq_none hnin1, Std.ExtHashMap.getElem?_eq_none hnin2]
  · have hkr2 : k ∉ bs2.At p := fun h => hkr (by
      rw [mem_At_iff] at h ⊢; rw [hl1, ← hl2]; exact h)
    have heq := congrArg (fun mp : Mem 64 => mp[k]?) (hu1.trans hu2.symm)
    simp only [union_eq, getElem?_union, Std.ExtHashMap.getElem?_eq_none hkr,
      Std.ExtHashMap.getElem?_eq_none hkr2] at heq
    exact heq

private def LabelEnvAll {ι : Type} (ls₀ : List ((ts : List Ty) × Cont ts))
    (lsF : ι → List ((ts : List Ty) × Cont ts))
    (lsO : List ((ts : List Ty) × Cont ts)) : Prop :=
  ∀ (ts : List Ty) (idx : Nat) (j₀ : Cont ts),
    lookupL ls₀ ts idx = some j₀ →
    (∀ i, ∃ jf, lookupL (lsF i) ts idx = some jf) →
    ∃ jo, lookupL lsO ts idx = some jo ∧
      ∀ xs m, j₀ xs m →
        (∀ i jf, lookupL (lsF i) ts idx = some jf → jf xs m) →
        jo xs m

private def TupContAll {ι : Type} :
    {sig : List (List Ty)} → Tup Cont sig → (ι → Tup Cont sig) → Tup Cont sig → Prop
  | [], (), _, () => True
  | _ :: _, (j₀, Js₀), JsF, (jo, JsO) =>
      (∀ xs m, j₀ xs m → (∀ i, (JsF i).1 xs m) → jo xs m) ∧
      TupContAll Js₀ (fun i => (JsF i).2) JsO

private theorem labelEnvAll_cons {ι : Type} {ts0 : List Ty}
    {d₀ : Cont ts0} {dF : ι → Cont ts0} {dO : Cont ts0}
    (hd : ∀ xs m, d₀ xs m → (∀ i, dF i xs m) → dO xs m)
    {ls₀ : List ((ts : List Ty) × Cont ts)} {lsF : ι → List ((ts : List Ty) × Cont ts)}
    {lsO : List ((ts : List Ty) × Cont ts)} (hls : LabelEnvAll ls₀ lsF lsO) :
    LabelEnvAll (⟨ts0, d₀⟩ :: ls₀) (fun i => ⟨ts0, dF i⟩ :: lsF i) (⟨ts0, dO⟩ :: lsO) := by
  intro ts idx j₀ h0 hF
  cases idx with
  | zero =>
    dsimp only [lookupL, listGet?, castListTy] at h0 ⊢
    cases hdec : listTyDecEq ts0 ts with
    | isTrue heq =>
      subst heq; rw [hdec] at h0; dsimp only at h0 ⊢; injection h0 with hEq; subst hEq
      refine ⟨dO, rfl, fun xs m hj0 hjF => hd xs m hj0 fun i => ?_⟩
      exact hjF i (dF i) rfl
    | isFalse _ => rw [hdec] at h0; cases h0
  | succ k => exact hls ts k j₀ h0 hF

private theorem labelEnvAll_pushTup {ι : Type} :
    ∀ {sig : List (List Ty)} {Js₀ : Tup Cont sig} {JsF : ι → Tup Cont sig} {JsO : Tup Cont sig}
      {ls₀ : List ((ts : List Ty) × Cont ts)} {lsF : ι → List ((ts : List Ty) × Cont ts)}
      {lsO : List ((ts : List Ty) × Cont ts)},
      TupContAll Js₀ JsF JsO → LabelEnvAll ls₀ lsF lsO →
      LabelEnvAll (pushTup Js₀ ls₀) (fun i => pushTup (JsF i) (lsF i)) (pushTup JsO lsO)
  | [], (), _, (), _, _, _, _, hls => hls
  | _ :: _, (_, _), _, (_, _), _, _, _, ⟨h1, h2⟩, hls => by
    dsimp only [pushTup]
    exact labelEnvAll_pushTup h2 (labelEnvAll_cons h1 hls)

private def tupContLfp {sig : List (List Ty)} (P : Tup Cont sig → Prop) : Tup Cont sig :=
  match sig with
  | [] => ()
  | _ :: _ =>
    (fun xs m => ∀ Js, P Js → Js.1 xs m,
     tupContLfp (fun JsTail => ∃ j, P (j, JsTail)))

private theorem tupContLfp_le_aux :
    ∀ {sig : List (List Ty)} (P : Tup Cont sig → Prop) (Js : Tup Cont sig),
      P Js → TupContLe (tupContLfp P) Js
  | [], _, (), _ => trivial
  | _ :: _, P, (j, Js), hP =>
    ⟨fun _ _ h => h (j, Js) hP,
     tupContLfp_le_aux (fun JsTail => ∃ j', P (j', JsTail)) Js ⟨j, hP⟩⟩

private theorem closedRoInd_lfp_aux {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} (vs : List ((t : Ty) × Val t))
    (ls : List ((ts : List Ty) × Cont ts)) :
    ∀ {s : List (List Ty)} (tb : TBlocks rs s) (Q' : Tup Cont s → Prop),
      (∀ Js, Q' Js → ClosedRoInd ro Γ Ψ Q X (denoteB Val Cont tb vs ls) Js) →
      ClosedRoInd ro Γ Ψ Q X (denoteB Val Cont tb vs ls) (tupContLfp Q')
  | [], .nil, _, _ => trivial
  | _ :: _, .cons _ bs, Q', hQ' =>
    ⟨fun xs m hb Js hJs => (hQ' Js hJs).1 xs m hb,
     closedRoInd_lfp_aux vs ls bs (fun JsTail => ∃ j, Q' (j, JsTail))
       fun JsTail ⟨j, hj⟩ => (hQ' (j, JsTail) hj).2⟩

private theorem closedRoInd_lfp_le_step {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {sig : List (List Ty)}
    (bodies : TBlocks rs sig) (vs : List ((t : Ty) × Val t))
    (ls : List ((ts : List Ty) × Cont ts)) :
    let P : Tup Cont sig → Prop :=
      fun Js => ClosedRoInd ro Γ Ψ Q X (denoteB Val Cont bodies vs (pushTup Js ls)) Js
    let L := tupContLfp P
    ClosedRoInd ro Γ Ψ Q X (denoteB Val Cont bodies vs (pushTup L ls)) L := by
  intro P L
  refine closedRoInd_lfp_aux vs (pushTup L ls) bodies P fun Js hJs => ?_
  have hle : TupContLe L Js := tupContLfp_le_aux P Js hJs
  exact denoteB_closed_mono_ls bodies vs Js
    (fun b vs' _ _ _ hl' m' hb => denote_wpRoInd_mono_ls b vs' hl' m' hb)
    (labelEnvLe_pushTup hle (fun _ _ j hj => ⟨j, hj, fun _ _ h => h⟩)) hJs

private def tupContStep (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) {rs : List Ty}
    (Q : Post rs) (X : XPost) :
    ∀ {sig : List (List Ty)}, TBlocks rs sig → List ((t : Ty) × Val t) →
      List ((ts : List Ty) × Cont ts) → Tup Cont sig
  | [], .nil, _, _ => ()
  | _ :: _, .cons b bs, vs, ls =>
    (fun xs m => wpRoInd ro Γ Ψ Q X (denote Val Cont b (pushTup xs vs) ls) m,
     tupContStep ro Γ Ψ Q X bs vs ls)

private theorem tupContStep_le_of_closed {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} :
    ∀ {sig : List (List Ty)} (tb : TBlocks rs sig) (vs : List ((t : Ty) × Val t))
      (ls : List ((ts : List Ty) × Cont ts)) (Js : Tup Cont sig),
      ClosedRoInd ro Γ Ψ Q X (denoteB Val Cont tb vs ls) Js →
      TupContLe (tupContStep ro Γ Ψ Q X tb vs ls) Js
  | [], .nil, _, _, (), _ => trivial
  | _ :: _, .cons _ bs, vs, ls, (_, JsTail), hc => by
    exact ⟨hc.1, tupContStep_le_of_closed bs vs ls JsTail hc.2⟩

private theorem tupContStep_closed {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} :
    ∀ {sig : List (List Ty)} (tb : TBlocks rs sig) (vs : List ((t : Ty) × Val t))
      {ls₁ ls₂ : List ((ts : List Ty) × Cont ts)},
      LabelEnvLe ls₁ ls₂ →
      ClosedRoInd ro Γ Ψ Q X (denoteB Val Cont tb vs ls₁) (tupContStep ro Γ Ψ Q X tb vs ls₂)
  | [], .nil, _, _, _, _ => trivial
  | _ :: _, .cons b bs, vs, _, _, hls =>
    ⟨fun xs m hb => denote_wpRoInd_mono_ls b (pushTup xs vs) hls m hb,
     tupContStep_closed bs vs hls⟩

private def tupContGood {ι : Type} :
    {sig : List (List Ty)} → (ι → Tup Cont sig) → Tup Cont sig → Tup Cont sig
  | [], _, () => ()
  | _ :: _, JsF, (jo, JsO) =>
    (fun xs m => (∀ i, (JsF i).1 xs m) → jo xs m,
     tupContGood (fun i => (JsF i).2) JsO)

private theorem tupContGood_all {ι : Type} :
    ∀ {sig : List (List Ty)} (JsF : ι → Tup Cont sig) (JsO : Tup Cont sig),
      TupContAll (tupContGood JsF JsO) JsF JsO
  | [], _, () => trivial
  | _ :: _, JsF, (_, JsO) =>
    ⟨fun _ _ hg hf => hg hf, tupContGood_all (fun i => (JsF i).2) JsO⟩

private theorem denote_wpRoInd_all_aux {ι : Type} [Nonempty ι]
    {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    (hΓM : EnvPostMono Γ) (hΓX : EnvXMono Γ) (hΓA : EnvAll Γ)
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs)) (hΨA : CodeSpecAll Ψ)
    (tf : TFlat rs) :
    ∀ (vs : List ((t : Ty) × Val t))
      (ls₀ : List ((ts : List Ty) × Cont ts))
      (lsF : ι → List ((ts : List Ty) × Cont ts))
      (lsO : List ((ts : List Ty) × Cont ts))
      (Q₀ : Post rs) (Qs : ι → Post rs) (X : XPost),
      LabelEnvAll ls₀ lsF lsO → ∀ m,
      wpRoInd ro Γ Ψ Q₀ X (denote Val Cont tf vs ls₀) m →
      (∀ i, wpRoInd ro Γ Ψ (Qs i) X (denote Val Cont tf vs (lsF i)) m) →
      wpRoInd ro Γ Ψ (fun r m' => Q₀ r m' ∧ ∀ i, Qs i r m') X (denote Val Cont tf vs lsO) m := by
  obtain ⟨i0⟩ := ‹Nonempty ι›
  match tf with
  | .let_ op k =>
    intro vs ls₀ lsF lsO Q₀ Qs X hls m h0 hF
    dsimp only [denote] at h0 hF ⊢
    cases hda : denoteArgs vs op.args with
    | none => rw [hda] at h0; exact False.elim h0
    | some args' =>
      rw [hda] at h0; dsimp only at h0 ⊢
      have hBoth : ∀ s : Option ι,
          Op.wp ⟨op.code, args'⟩ (fun r =>
            match s with
            | none => wpRoInd ro Γ Ψ Q₀ X (denote Val Cont k (pushTup r vs) ls₀) m
            | some i => wpRoInd ro Γ Ψ (Qs i) X (denote Val Cont k (pushTup r vs) (lsF i)) m) :=
        fun s => match s with
          | none => h0
          | some i => by have hi := hF i; rw [hda] at hi; exact hi
      have hAll := opCode_wp_all op.code (vals args') _ hBoth
      exact Op.wp_mono (fun r hr =>
        denote_wpRoInd_all_aux hΓM hΓX hΓA hΨM hΨA k (pushTup r vs) ls₀ lsF lsO Q₀ Qs X hls m
          (hr none) (fun i => hr (some i))) hAll
  | .roAddr sym k =>
    intro vs ls₀ lsF lsO Q₀ Qs X hls m ⟨p0, hp0, h0⟩ hF
    refine ⟨p0, hp0, denote_wpRoInd_all_aux hΓM hΓX hΓA hΨM hΨA k (⟨i64, p0⟩ :: vs)
      ls₀ lsF lsO Q₀ Qs X hls m h0 fun i => ?_⟩
    obtain ⟨pi, hpi, hi⟩ := hF i
    rw [hp0] at hpi; injection hpi with heq; subst heq; exact hi
  | .fnAddr sym k =>
    intro vs ls₀ lsF lsO Q₀ Qs X hls m ⟨p0, hp0, h0⟩ hF
    refine ⟨p0, hp0, denote_wpRoInd_all_aux hΓM hΓX hΓA hΨM hΨA k (⟨i64, p0⟩ :: vs)
      ls₀ lsF lsO Q₀ Qs X hls m h0 fun i => ?_⟩
    obtain ⟨pi, hpi, hi⟩ := hF i
    rw [hp0] at hpi; injection hpi with heq; subst heq; exact hi
  | .load t a k =>
    intro vs ls₀ lsF lsO Q₀ Qs X hls m h0 hF
    dsimp only [denote] at h0 hF ⊢
    cases hda : denoteArg vs a with
    | none => rw [hda] at h0; exact False.elim h0
    | some a' =>
      rw [hda] at h0; dsimp only at h0 ⊢
      obtain ⟨v0, hv0, hk0⟩ := h0
      refine ⟨v0, hv0, denote_wpRoInd_all_aux hΓM hΓX hΓA hΨM hΨA k (⟨t, v0⟩ :: vs)
        ls₀ lsF lsO Q₀ Qs X hls m hk0 fun i => ?_⟩
      have hi := hF i; rw [hda] at hi; dsimp only at hi
      obtain ⟨vi, hvi, hki⟩ := hi
      rw [hv0] at hvi; injection hvi with heq; subst heq; exact hki
  | .store v a k =>
    intro vs ls₀ lsF lsO Q₀ Qs X hls m h0 hF
    dsimp only [denote] at h0 hF ⊢
    cases hdv : denoteArg vs v with
    | none => rw [hdv] at h0; exact False.elim h0
    | some v' =>
      cases hda : denoteArg vs a with
      | none => rw [hdv, hda] at h0; exact False.elim h0
      | some a' =>
        rw [hdv, hda] at h0; dsimp only at h0 ⊢
        refine ⟨h0.1, denote_wpRoInd_all_aux hΓM hΓX hΓA hΨM hΨA k vs ls₀ lsF lsO Q₀ Qs X
          hls _ h0.2 fun i => ?_⟩
        have hi := hF i; rw [hdv, hda] at hi; exact hi.2
  | .call f bs args k _ =>
    intro vs ls₀ lsF lsO Q₀ Qs X hls m h0 hF
    dsimp only [denote] at h0 hF ⊢
    cases hda : denoteArgs vs args with
    | none => rw [hda] at h0; exact False.elim h0
    | some args' =>
      rw [hda] at h0; dsimp only at h0 ⊢
      obtain ⟨P0, E0, hG0, hP0, hE0⟩ := h0
      have hBoth : ∀ s : Option ι,
          Γ f _ bs (vals args') m
            (fun r m' => match s with
              | none => wpRoInd ro Γ Ψ Q₀ X (denote Val Cont k (pushTup r vs) ls₀) m'
              | some i => wpRoInd ro Γ Ψ (Qs i) X (denote Val Cont k (pushTup r vs) (lsF i)) m')
            X := fun s => match s with
        | none => hΓX _ _ _ _ _ _ _ _ hE0 (hΓM _ _ _ _ _ _ _ _ hP0 hG0)
        | some i => by
          have hi := hF i; rw [hda] at hi; dsimp only at hi
          obtain ⟨Pi, Ei, hGi, hPi, hEi⟩ := hi
          exact hΓX _ _ _ _ _ _ _ _ hEi (hΓM _ _ _ _ _ _ _ _ hPi hGi)
      refine ⟨_, X, hΓA hBoth, fun r m' hr =>
        denote_wpRoInd_all_aux hΓM hΓX hΓA hΨM hΨA k (pushTup r vs) ls₀ lsF lsO Q₀ Qs X hls m'
          (hr none) (fun i => hr (some i)), fun _ _ _ _ hx => hx⟩
  | .callTable tbl bs idx args k =>
    intro vs ls₀ lsF lsO Q₀ Qs X hls m h0 hF
    dsimp only [denote] at h0 hF ⊢
    cases hdi : denoteArg vs idx with
    | none => rw [hdi] at h0; exact False.elim h0
    | some idx' =>
      cases hda : denoteArgs vs args with
      | none => rw [hdi, hda] at h0; exact False.elim h0
      | some args' =>
        rw [hdi, hda] at h0; dsimp only at h0 ⊢
        obtain ⟨f0, hf0, P0, E0, hG0, hP0, hE0⟩ := h0
        have hBoth : ∀ s : Option ι,
            Γ f0 _ bs (vals args') m
              (fun r m' => match s with
                | none => wpRoInd ro Γ Ψ Q₀ X (denote Val Cont k (pushTup r vs) ls₀) m'
                | some i => wpRoInd ro Γ Ψ (Qs i) X (denote Val Cont k (pushTup r vs) (lsF i)) m')
              X := fun s => match s with
          | none => hΓX _ _ _ _ _ _ _ _ hE0 (hΓM _ _ _ _ _ _ _ _ hP0 hG0)
          | some i => by
            have hi := hF i; rw [hdi, hda] at hi; dsimp only at hi
            obtain ⟨fi, hfi, Pi, Ei, hGi, hPi, hEi⟩ := hi
            rw [hf0] at hfi; injection hfi with heq; subst heq
            exact hΓX _ _ _ _ _ _ _ _ hEi (hΓM _ _ _ _ _ _ _ _ hPi hGi)
        refine ⟨f0, hf0, _, X, hΓA hBoth, fun r m' hr =>
          denote_wpRoInd_all_aux hΓM hΓX hΓA hΨM hΨA k (pushTup r vs) ls₀ lsF lsO Q₀ Qs X hls m'
            (hr none) (fun i => hr (some i)), fun _ _ _ _ hx => hx⟩
  | .callInd fn bs args k =>
    intro vs ls₀ lsF lsO Q₀ Qs X hls m h0 hF
    dsimp only [denote] at h0 hF ⊢
    cases hdf : denoteArg vs fn with
    | none => rw [hdf] at h0; exact False.elim h0
    | some fn' =>
      cases hda : denoteArgs vs args with
      | none => rw [hdf, hda] at h0; exact False.elim h0
      | some args' =>
        rw [hdf, hda] at h0; dsimp only at h0 ⊢
        obtain ⟨P0, E0, hG0, hP0, hE0⟩ := h0
        have hBoth : ∀ s : Option ι,
            Ψ fn'.val _ bs (vals args') m
              (fun r m' => match s with
                | none => wpRoInd ro Γ Ψ Q₀ X (denote Val Cont k (pushTup r vs) ls₀) m'
                | some i => wpRoInd ro Γ Ψ (Qs i) X (denote Val Cont k (pushTup r vs) (lsF i)) m')
              X := fun s => match s with
          | none => hΨM _ _ _ _ _ _ _ _ _ hG0 hP0
          | some i => by
            have hi := hF i; rw [hdf, hda] at hi; dsimp only at hi
            obtain ⟨Pi, Ei, hGi, hPi, _⟩ := hi
            exact hΨM _ _ _ _ _ _ _ _ _ hGi hPi
        refine ⟨_, X, hΨA hBoth, fun r m' hr =>
          denote_wpRoInd_all_aux hΓM hΓX hΓA hΨM hΨA k (pushTup r vs) ls₀ lsF lsO Q₀ Qs X hls m'
            (hr none) (fun i => hr (some i)), fun _ _ _ _ hx => hx⟩
  | .stackalloc size align ts body k =>
    intro vs ls₀ lsF lsO Q₀ Qs X hls m ⟨hok, h0⟩ hF
    refine ⟨hok, fun p bs hal hlen hdisj m_all hm done hdone => ?_⟩
    let d0 : Cont ts := fun res m_out =>
      ∃ m', (Eq m' ⋆ region p size) m_out ∧
        wpRoInd ro Γ Ψ Q₀ X (denote Val Cont k (pushTup res vs) ls₀) m'
    let dF : ι → Cont ts := fun i res m_out =>
      ∃ m', (Eq m' ⋆ region p size) m_out ∧
        wpRoInd ro Γ Ψ (Qs i) X (denote Val Cont k (pushTup res vs) (lsF i)) m'
    have hDall : ∀ res m_out, d0 res m_out → (∀ i, dF i res m_out) → done res m_out := by
      intro res m_out ⟨m0, hm0, hk0⟩ hFi
      refine hdone res m_out ⟨m0, hm0,
        denote_wpRoInd_all_aux hΓM hΓX hΓA hΨM hΨA k (pushTup res vs) ls₀ lsF lsO Q₀ Qs X
          hls m0 hk0 fun i => ?_⟩
      obtain ⟨mi, hmi, hki⟩ := hFi i
      have heq : mi = m0 := region_complement_unique hmi hm0
      exact heq ▸ hki
    have hb0 := h0 p bs hal hlen hdisj m_all hm d0 (fun _ _ h => h)
    have hbF : ∀ i, wpRoInd ro Γ Ψ
        (fun r m_out => ∃ m', (Eq m' ⋆ region p size) m_out ∧ Qs i r m')
        (fun g cs xs m_out => (X g cs xs ⋆ region p size) m_out)
        (denote Val Cont body (⟨i64, p⟩ :: vs) [⟨ts, dF i⟩]) m_all :=
      fun i => (hF i).2 p bs hal hlen hdisj m_all hm (dF i) (fun _ _ h => h)
    have hRes := denote_wpRoInd_all_aux hΓM hΓX hΓA hΨM hΨA body (⟨i64, p⟩ :: vs)
      [⟨ts, d0⟩] (fun i => [⟨ts, dF i⟩]) [⟨ts, done⟩]
      (fun r m_out => ∃ m', (Eq m' ⋆ region p size) m_out ∧ Q₀ r m')
      (fun i r m_out => ∃ m', (Eq m' ⋆ region p size) m_out ∧ Qs i r m')
      (fun g cs xs m_out => (X g cs xs ⋆ region p size) m_out)
      (labelEnvAll_cons hDall (fun _ _ _ h => nomatch h)) m_all hb0 hbF
    refine wpRoInd_mono ?_ (fun _ _ _ _ hx => hx) _ m_all hRes
    rintro r m_out ⟨⟨m0, hm0, hq0⟩, hqF⟩
    refine ⟨m0, hm0, hq0, fun i => ?_⟩
    obtain ⟨mi, hmi, hqi⟩ := hqF i
    exact (region_complement_unique hmi hm0) ▸ hqi
  | .jnz c t e =>
    intro vs ls₀ lsF lsO Q₀ Qs X hls m h0 hF
    dsimp only [denote] at h0 hF ⊢
    cases hdc : denoteArg vs c with
    | none => rw [hdc] at h0; exact False.elim h0
    | some c' =>
      rw [hdc] at h0; dsimp only at h0 ⊢
      refine ⟨fun hc => denote_wpRoInd_all_aux hΓM hΓX hΓA hΨM hΨA t vs ls₀ lsF lsO Q₀ Qs X
          hls m (h0.1 hc) (fun i => by have hi := hF i; rw [hdc] at hi; exact hi.1 hc),
        fun hc => denote_wpRoInd_all_aux hΓM hΓX hΓA hΨM hΨA e vs ls₀ lsF lsO Q₀ Qs X
          hls m (h0.2 hc) (fun i => by have hi := hF i; rw [hdc] at hi; exact hi.2 hc)⟩
  | .jump (ts := ts) j args =>
    intro vs ls₀ lsF lsO Q₀ Qs X hls m h0 hF
    dsimp only [denote] at h0 hF ⊢
    cases hl0 : lookupL ls₀ ts j with
    | none => rw [hl0] at h0; exact False.elim h0
    | some j0 =>
      cases hda : denoteArgs vs args with
      | none => rw [hl0, hda] at h0; exact False.elim h0
      | some args' =>
        rw [hl0, hda] at h0; dsimp only at h0
        have hExF : ∀ i, ∃ jf, lookupL (lsF i) ts j = some jf := fun i => by
          have hi := hF i; rw [hda] at hi
          cases hli : lookupL (lsF i) ts j with
          | none => rw [hli] at hi; exact False.elim hi
          | some jf => exact ⟨jf, rfl⟩
        obtain ⟨jo, hlo, hjo⟩ := hls ts j j0 hl0 hExF
        rw [hlo]; dsimp only
        refine hjo _ m h0 fun i jf hli => ?_
        have hi := hF i; rw [hli, hda] at hi; exact hi
  | .ret vs' =>
    intro vs ls₀ lsF lsO Q₀ Qs X _ m h0 hF
    dsimp only [denote] at h0 hF ⊢
    cases hda : denoteArgs vs vs' with
    | none => rw [hda] at h0; exact False.elim h0
    | some vs'' =>
      rw [hda] at h0; dsimp only at h0 ⊢
      exact ⟨h0, fun i => by have hi := hF i; rw [hda] at hi; exact hi⟩
  | .exit f args =>
    intro vs ls₀ lsF lsO Q₀ Qs X _ m h0 _
    dsimp only [denote] at h0 ⊢
    cases hda : denoteArgs vs args with
    | none => rw [hda] at h0; exact False.elim h0
    | some args' => rw [hda] at h0; exact h0
  | .hlt => intro _ _ _ _ _ _ _ _ _ h0 _; exact False.elim h0
  | .group bodies k =>
    intro vs ls₀ lsF lsO Q₀ Qs X hls m h0 hF Js hc
    let P_i : ι → Tup Cont _ → Prop := fun i Js' =>
      ClosedRoInd ro Γ Ψ (Qs i) X (denoteB Val Cont bodies vs (pushTup Js' (lsF i))) Js'
    let JsF : ι → Tup Cont _ := fun i => tupContLfp (P_i i)
    have hClosedF : ∀ i, P_i i (JsF i) := fun i =>
      closedRoInd_lfp_le_step bodies vs (lsF i)
    have hUnfoldF : ∀ i, TupContLe (JsF i)
        (tupContStep ro Γ Ψ (Qs i) X bodies vs (pushTup (JsF i) (lsF i))) := fun i => by
      have hStepLe := tupContStep_le_of_closed bodies vs (pushTup (JsF i) (lsF i)) (JsF i)
        (hClosedF i)
      have hStepClosed : P_i i
          (tupContStep ro Γ Ψ (Qs i) X bodies vs (pushTup (JsF i) (lsF i))) :=
        tupContStep_closed bodies vs
          (labelEnvLe_pushTup hStepLe (fun _ _ j hj => ⟨j, hj, fun _ _ h => h⟩))
      exact tupContLfp_le_aux (P_i i) _ hStepClosed
    let JsGood := tupContGood JsF Js
    have hlsAll := labelEnvAll_pushTup (tupContGood_all JsF Js) hls
    have hClosedGood : ClosedRoInd ro Γ Ψ Q₀ X
        (denoteB Val Cont bodies vs (pushTup JsGood ls₀)) JsGood := by
      have hWalk : ∀ {s : List (List Ty)} (tb : TBlocks rs s),
          (∀ (b : TFlat rs), sizeOf b < sizeOf tb →
            ∀ (vs' : List ((t : Ty) × Val t)) (m' : Mem 64),
              wpRoInd ro Γ Ψ Q₀ X (denote Val Cont b vs' (pushTup JsGood ls₀)) m' →
              (∀ i, wpRoInd ro Γ Ψ (Qs i) X (denote Val Cont b vs' (pushTup (JsF i) (lsF i))) m') →
              wpRoInd ro Γ Ψ (fun r m'' => Q₀ r m'' ∧ ∀ i, Qs i r m'') X
                (denote Val Cont b vs' (pushTup Js lsO)) m') →
          ∀ (JF : ι → Tup Cont s) (JO : Tup Cont s),
          (∀ i, TupContLe (JF i)
            (tupContStep ro Γ Ψ (Qs i) X tb vs (pushTup (JsF i) (lsF i)))) →
          ClosedRoInd ro Γ Ψ (fun r m' => Q₀ r m' ∧ ∀ i, Qs i r m') X
            (denoteB Val Cont tb vs (pushTup Js lsO)) JO →
          ClosedRoInd ro Γ Ψ Q₀ X (denoteB Val Cont tb vs (pushTup JsGood ls₀))
            (tupContGood JF JO) := by
        let rec go : ∀ {s : List (List Ty)} (tb : TBlocks rs s),
            (∀ (b : TFlat rs), sizeOf b < sizeOf tb →
              ∀ (vs' : List ((t : Ty) × Val t)) (m' : Mem 64),
                wpRoInd ro Γ Ψ Q₀ X (denote Val Cont b vs' (pushTup JsGood ls₀)) m' →
                (∀ i, wpRoInd ro Γ Ψ (Qs i) X
                  (denote Val Cont b vs' (pushTup (JsF i) (lsF i))) m') →
                wpRoInd ro Γ Ψ (fun r m'' => Q₀ r m'' ∧ ∀ i, Qs i r m'') X
                  (denote Val Cont b vs' (pushTup Js lsO)) m') →
            ∀ (JF : ι → Tup Cont s) (JO : Tup Cont s),
            (∀ i, TupContLe (JF i)
              (tupContStep ro Γ Ψ (Qs i) X tb vs (pushTup (JsF i) (lsF i)))) →
            ClosedRoInd ro Γ Ψ (fun r m' => Q₀ r m' ∧ ∀ i, Qs i r m') X
              (denoteB Val Cont tb vs (pushTup Js lsO)) JO →
            ClosedRoInd ro Γ Ψ Q₀ X (denoteB Val Cont tb vs (pushTup JsGood ls₀))
              (tupContGood JF JO)
          | [], .nil, _, _, _, _, _ => trivial
          | ts0 :: _, .cons b bs, hRec, JF, JO, hUnf, hc => by
            have hltB : sizeOf b < sizeOf (TBlocks.cons (ts := ts0) b bs) := by
              simp only [TBlocks.cons.sizeOf_spec]; omega
            have hltBs : sizeOf bs < sizeOf (TBlocks.cons (ts := ts0) b bs) := by
              simp only [TBlocks.cons.sizeOf_spec]; omega
            exact ⟨fun xs m hb0 hJF =>
              hc.1 xs m (hRec b hltB (pushTup xs vs) m hb0 fun i => (hUnf i).1 xs m (hJF i)),
              go bs (fun b' hb' => hRec b' (Nat.lt_trans hb' hltBs))
                (fun i => (JF i).2) JO.2 (fun i => (hUnf i).2) hc.2⟩
        exact @go
      exact hWalk bodies (fun b hb vs' m' hb0 hbF =>
        denote_wpRoInd_all_aux hΓM hΓX hΓA hΨM hΨA b vs'
          (pushTup JsGood ls₀) (fun i => pushTup (JsF i) (lsF i)) (pushTup Js lsO)
          Q₀ Qs X hlsAll m' hb0 hbF) JsF Js hUnfoldF hc
    exact denote_wpRoInd_all_aux hΓM hΓX hΓA hΨM hΨA k vs
      (pushTup JsGood ls₀) (fun i => pushTup (JsF i) (lsF i)) (pushTup Js lsO)
      Q₀ Qs X hlsAll m (h0 JsGood hClosedGood) (fun i => hF i (JsF i) (hClosedF i))
termination_by sizeOf tf
decreasing_by
  all_goals simp_wf; omega

/-- **Universal Postcondition Intersection for Any Well-Formed `Func.wpRoInd`
(`func_wpRoInd_all`):**
whenever `f : Func as rs` satisfies `f.Wf`, `Γ` satisfies `EnvPostMono ∧ EnvXMono ∧ EnvAll`, and
`Ψ` satisfies `(∀ p as bs, SpecMono (Ψ p as bs)) ∧ CodeSpecAll`, `Func.wpRoInd ro Γ Ψ f` commutes
with arbitrary non-empty universal postcondition conjunctions `∀ i : ι, Qs i`! -/
theorem func_wpRoInd_all {ι : Type} [Nonempty ι] {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as rs : List Ty} {f : Func as rs} (hwf : f.Wf)
    (hΓM : EnvPostMono Γ) (hΓX : EnvXMono Γ) (hΓA : EnvAll Γ)
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs)) (hΨA : CodeSpecAll Ψ)
    {xs : Tup Val as} {m : Mem 64} {Qs : ι → Post rs} {X : XPost}
    (hAll : ∀ i, Func.wpRoInd ro Γ Ψ f xs m (Qs i) X) :
    Func.wpRoInd ro Γ Ψ f xs m (fun r m' => ∀ i, Qs i r m') X := by
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have hRen : ∀ i, Func.wpRoInd ro Γ Ψ (Func.renorm f) xs m (Qs i) X :=
    fun i => (Func.renorm_wpRoInd_iff hwf xs m (Qs i) X).mpr (hAll i)
  have hComb := denote_wpRoInd_all_aux hΓM hΓX hΓA hΨM hΨA (reifyFunc f) (pushTup xs [])
    [] (fun _ => []) [] (Qs i0) Qs X (fun _ _ _ h => nomatch h) m (hRen i0) hRen
  have hWeak := wpRoInd_mono (fun r m' h => h.2) (fun _ _ _ _ hx => hx) _ m hComb
  exact (Func.renorm_wpRoInd_iff hwf xs m _ X).mp hWeak

private theorem extendFnEnv_postMono {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env}
    (hΓM : EnvPostMono Γ) (f : Fn) :
    EnvPostMono (extendFnEnv ro Ψ Γ f) := by
  intro g as bs xs m Q₁ Q₂ X himp h
  dsimp only [extendFnEnv] at h ⊢
  by_cases hg : g = f.name
  · simp only [hg, ↓reduceIte] at h ⊢
    obtain ⟨ha, hr, hwp⟩ := h
    subst ha; subst hr
    exact ⟨rfl, rfl, wpRoInd_mono himp (fun _ _ _ _ hx => hx) _ m hwp⟩
  · simp only [hg, ↓reduceIte] at h ⊢
    exact hΓM g as bs xs m Q₁ Q₂ _ himp h

/-- `foldFnEnv` preserves `EnvPostMono` unconditionally across any `fns : List Fn`. -/
theorem foldFnEnv_postMono {ro : RoState} {Ψ : CodeSpecEnv} {Γ₀ : Env}
    (hΓM : EnvPostMono Γ₀) : ∀ fns : List Fn, EnvPostMono (foldFnEnv ro Ψ Γ₀ fns)
  | [] => fun g as bs xs m Q₁ Q₂ _ himp h => hΓM g as bs xs m Q₁ Q₂ _ himp h
  | f :: fs => foldFnEnv_postMono (extendFnEnv_postMono hΓM f) fs

private theorem extendFnEnv_all {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env}
    (hΓM : EnvPostMono Γ) (hΓX : EnvXMono Γ) (hΓA : EnvAll Γ)
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs)) (hΨA : CodeSpecAll Ψ)
    {f : Fn} (hwf : f.Wf) :
    EnvAll (extendFnEnv ro Ψ Γ f) := by
  intro ι hne g as bs xs m Qs X hAll
  haveI : Nonempty ι := hne
  obtain ⟨i0⟩ := hne
  dsimp only [extendFnEnv] at hAll ⊢
  by_cases hg : g = f.name
  · simp only [hg, ↓reduceIte] at hAll ⊢
    obtain ⟨ha, hr, _⟩ := hAll i0
    subst ha; subst hr
    refine ⟨rfl, rfl, func_wpRoInd_all hwf hΓM hΓX hΓA hΨM hΨA fun i => ?_⟩
    obtain ⟨_, _, hi⟩ := hAll i; exact hi
  · simp only [hg, ↓reduceIte] at hAll ⊢
    exact hΓA hAll

/-- `foldFnEnv` preserves `EnvAll` across any list of well-formed functions `fns`. -/
theorem foldFnEnv_all {ro : RoState} {Ψ : CodeSpecEnv}
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs)) (hΨA : CodeSpecAll Ψ) :
    ∀ {Γ₀ : Env}, EnvPostMono Γ₀ → EnvXMono Γ₀ → EnvAll Γ₀ →
      ∀ fns : List Fn, (∀ f ∈ fns, f.Wf) → EnvAll (foldFnEnv ro Ψ Γ₀ fns)
  | _, _, _, hΓA, [], _ => fun hAll => hΓA hAll
  | _, hΓM, hΓX, hΓA, f :: fs, hwf =>
    foldFnEnv_all hΨM hΨA (extendFnEnv_postMono hΓM f)
      (envXFree_to_xMono (extendFnEnv_xFree ro Ψ _ f))
      (extendFnEnv_all hΓM hΓX hΓA hΨM hΨA (hwf f List.mem_cons_self))
      fs (fun g hg => hwf g (List.mem_cons_of_mem _ hg))

/-- `extendSemEnv` preserves `EnvPostMono` when `sem` preserves `EnvPostMono`. -/
theorem extendSemEnv_postMono {names : List Sym} {sem : Env → Env} {Γ : Env}
    (hSemM : EnvPostMono Γ → EnvPostMono (sem Γ)) (hΓM : EnvPostMono Γ) :
    EnvPostMono (extendSemEnv names sem Γ) := by
  intro g as bs xs m Q₁ Q₂ _ himp h
  dsimp only [extendSemEnv] at h ⊢
  by_cases hg : g ∈ names
  · simp only [hg, ↓reduceIte] at h ⊢; exact hSemM hΓM g as bs xs m Q₁ Q₂ _ himp h
  · simp only [hg, ↓reduceIte] at h ⊢; exact hΓM g as bs xs m Q₁ Q₂ _ himp h

/-- `extendSemEnv` preserves `EnvAll` when `sem` preserves `EnvAll`. -/
theorem extendSemEnv_all {names : List Sym} {sem : Env → Env} {Γ : Env}
    (hSemA : EnvAll Γ → EnvAll (sem Γ)) (hΓA : EnvAll Γ) :
    EnvAll (extendSemEnv names sem Γ) := by
  intro ι hne g as bs xs m Qs _ hAll
  haveI : Nonempty ι := hne
  dsimp only [extendSemEnv] at hAll ⊢
  by_cases hg : g ∈ names
  · simp only [hg, ↓reduceIte] at hAll ⊢; exact hSemA hΓA hAll
  · simp only [hg, ↓reduceIte] at hAll ⊢; exact hΓA hAll

private theorem bytes_eq_of_submap {p : BitVec 64} {bs₁ bs₂ : List UInt8}
    {R₁ R₂ : Mem 64 → Prop} {m : Mem 64}
    (hlen : bs₁.length = bs₂.length) (hfit : bs₁.length < 2 ^ 64)
    (h1 : (bytes p bs₁ ⋆ R₁) m) (h2 : (bytes p bs₂ ⋆ R₂) m) : bs₁ = bs₂ := by
  obtain ⟨_, mR1, hu1, hd1, rfl, _⟩ := sep_iff.mp h1
  obtain ⟨_, mR2, hu2, hd2, rfl, _⟩ := sep_iff.mp h2
  apply List.ext_getElem hlen; intro k hk1 hk2
  have hk_lt : k < 2 ^ 64 := Nat.lt_trans hk1 hfit
  have heq := congrArg (fun mp : Mem 64 => mp[p + BitVec.ofNat 64 k]?) (hu1.trans hu2.symm)
  have hsub : (p + BitVec.ofNat 64 k - p).toNat = k := by
    have hbv : p + BitVec.ofNat 64 k - p = BitVec.ofNat 64 k := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [hbv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk_lt]
  have hb1 : (bs₁.At p)[p + BitVec.ofNat 64 k]? = some (bs₁[k]'hk1) := by
    rw [get?_At bs₁ p (p + BitVec.ofNat 64 k) (by omega), hsub, List.getElem?_eq_getElem hk1]
  have hb2 : (bs₂.At p)[p + BitVec.ofNat 64 k]? = some (bs₂[k]'hk2) := by
    rw [get?_At bs₂ p (p + BitVec.ofNat 64 k) (by omega), hsub, List.getElem?_eq_getElem hk2]
  have hin1 : p + BitVec.ofNat 64 k ∈ bs₁.At p :=
    Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hb1]; rfl)
  have hin2 : p + BitVec.ofNat 64 k ∈ bs₂.At p :=
    Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hb2]; rfl)
  have hnin1 : p + BitVec.ofNat 64 k ∉ mR1 := fun hm => by
    have hb : p + BitVec.ofNat 64 k ∈ (bs₁.At p).inter mR1 := by
      rw [inter_eq, mem_inter_iff]; exact ⟨hin1, hm⟩
    rw [hd1] at hb; exact absurd hb (by simp)
  have hnin2 : p + BitVec.ofNat 64 k ∉ mR2 := fun hm => by
    have hb : p + BitVec.ofNat 64 k ∈ (bs₂.At p).inter mR2 := by
      rw [inter_eq, mem_inter_iff]; exact ⟨hin2, hm⟩
    rw [hd2] at hb; exact absurd hb (by simp)
  simp only [union_eq, getElem?_union, hb1, hb2, Std.ExtHashMap.getElem?_eq_none hnin1,
    Std.ExtHashMap.getElem?_eq_none hnin2, Option.none_or] at heq
  exact Option.some.inj heq

private theorem byteArray_eq_of_data_toList {a b : ByteArray}
    (h : a.data.toList = b.data.toList) : a = b := by
  cases a; cases b
  congr 1; exact Array.ext' h

private theorem sep_complement_det {P : Mem 64} {m mR1 mR2 : Mem 64}
    (h1 : P.union mR1 = m) (hd1 : P.inter mR1 = ∅)
    (h2 : P.union mR2 = m) (hd2 : P.inter mR2 = ∅) : mR1 = mR2 := by
  apply Std.ExtHashMap.ext_getElem?; intro k
  by_cases hkp : k ∈ P
  · have hn1 : k ∉ mR1 := fun hm => by
      have hb : k ∈ P.inter mR1 := by rw [inter_eq, mem_inter_iff]; exact ⟨hkp, hm⟩
      rw [hd1] at hb; exact absurd hb (by simp)
    have hn2 : k ∉ mR2 := fun hm => by
      have hb : k ∈ P.inter mR2 := by rw [inter_eq, mem_inter_iff]; exact ⟨hkp, hm⟩
      rw [hd2] at hb; exact absurd hb (by simp)
    rw [Std.ExtHashMap.getElem?_eq_none hn1, Std.ExtHashMap.getElem?_eq_none hn2]
  · have heq := congrArg (fun mp : Mem 64 => mp[k]?) (h1.trans h2.symm)
    simp only [union_eq, getElem?_union, Std.ExtHashMap.getElem?_eq_none hkp,
      Option.or_none] at heq
    exact heq

/-- Unconditional `SpecAll` for `nativeBinRcSpec bin` (`0` hypotheses!): the 3-buffer payload
`(b0, b1, workCap)` and frame remainder `mR0` are uniquely determined by `(xs, m)`! -/
theorem nativeBinRcSpec_all (bin : VerifiedNativeBin) {ι : Type} [Nonempty ι]
    {xs : Tup Val qbe3Sig} {m : Mem 64} {Qs : ι → Post [i64]} {X : XPost}
    (hAll : ∀ i, nativeBinRcSpec bin xs m (Qs i) X) :
    nativeBinRcSpec bin xs m (fun r m' => ∀ i, Qs i r m') X := by
  obtain ⟨i0⟩ := ‹Nonempty ι›
  rcases xs with ⟨p0, l0, p1, l1, p2, l2, ⟨⟩⟩
  obtain ⟨b0, b1, workCap, hwp0, R0, hl0, hl1, hl2, hp0, hp1, hp2, hal2, hfit, hwLe, hnw,
    hm0, _⟩ := hAll i0
  have hm0S : ((bytes p0 b0.data.toList ⋆ bytes p1 b1.data.toList ⋆
      bytes p2 (zeroByteArray workCap).data.toList) ⋆ R0) m := by fperm hm0
  obtain ⟨mA0, mR0, hu0, hd0, hmA0, _⟩ := sep_iff.mp hm0S
  have hmA0_eq :
      mA0 = ((b0.data.toList.At p0).union (b1.data.toList.At p1)).union
        ((zeroByteArray workCap).data.toList.At p2) := by
    obtain ⟨m01, m2, rfl, _, hm01, hm2⟩ := sep_iff.mp (by fperm hmA0 :
      ((bytes p0 b0.data.toList ⋆ bytes p1 b1.data.toList) ⋆
       bytes p2 (zeroByteArray workCap).data.toList) mA0)
    obtain ⟨m0, m1, rfl, _, h0, h1⟩ := sep_iff.mp hm01
    change b0.data.toList.At p0 = m0 at h0
    change b1.data.toList.At p1 = m1 at h1
    change (zeroByteArray workCap).data.toList.At p2 = m2 at hm2
    subst h0; subst h1; subst hm2; rfl
  refine ⟨b0, b1, workCap, hwp0, Eq mR0, hl0, hl1, hl2, hp0, hp1, hp2, hal2, hfit, hwLe, hnw,
    by have h := sep_iff.mpr ⟨mA0, mR0, hu0, hd0, hmA0, rfl⟩; fperm h, fun m' hm' i => ?_⟩
  obtain ⟨b0i, b1i, wCi, hwpi, Ri, hl0i, hl1i, hl2i, _, _, _, _, hfiti, _, _, hmi, hQi⟩ := hAll i
  have hqbe : qbe3MaxBytes < 2 ^ 64 := by decide
  have hsz0 : b0i.size = b0.size := by
    have h := congrArg BitVec.toNat (hl0i.symm.trans hl0)
    simp only [BitVec.toNat_ofNat] at h
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  have hsz1 : b1i.size = b1.size := by
    have h := congrArg BitVec.toNat (hl1i.symm.trans hl1)
    simp only [BitVec.toNat_ofNat] at h
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  have hsz2 : wCi = workCap := by
    have h := congrArg BitVec.toNat (hl2i.symm.trans hl2)
    simp only [BitVec.toNat_ofNat] at h
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  have hb0Eq : b0i = b0 := byteArray_eq_of_data_toList (bytes_eq_of_submap
    (by simp only [ByteArray.size] at hsz0 ⊢; exact hsz0)
    (by change b0i.size < 2 ^ 64; omega)
    (by fperm hmi : (bytes p0 b0i.data.toList ⋆ _) m)
    (by fperm hm0 : (bytes p0 b0.data.toList ⋆ _) m))
  have hb1Eq : b1i = b1 := byteArray_eq_of_data_toList (bytes_eq_of_submap
    (by simp only [ByteArray.size] at hsz1 ⊢; exact hsz1)
    (by change b1i.size < 2 ^ 64; omega)
    (by fperm hmi : (bytes p1 b1i.data.toList ⋆ _) m)
    (by fperm hm0 : (bytes p1 b1.data.toList ⋆ _) m))
  subst b0i; subst b1i; subst wCi
  have hmiS : ((bytes p0 b0.data.toList ⋆ bytes p1 b1.data.toList ⋆
      bytes p2 (zeroByteArray workCap).data.toList) ⋆ Ri) m := by fperm hmi
  obtain ⟨mAi, mRi, hui, hdi, hmAi, hRi⟩ := sep_iff.mp hmiS
  have hmAi_eq : mAi = mA0 := by
    obtain ⟨m01, m2, rfl, _, hm01, hm2⟩ := sep_iff.mp (by fperm hmAi :
      ((bytes p0 b0.data.toList ⋆ bytes p1 b1.data.toList) ⋆
       bytes p2 (zeroByteArray workCap).data.toList) mAi)
    obtain ⟨m0, m1, rfl, _, h0, h1⟩ := sep_iff.mp hm01
    change b0.data.toList.At p0 = m0 at h0
    change b1.data.toList.At p1 = m1 at h1
    change (zeroByteArray workCap).data.toList.At p2 = m2 at hm2
    subst h0; subst h1; subst hm2; exact hmA0_eq.symm
  subst mAi
  have hmReq : mRi = mR0 := sep_complement_det hui hdi hu0 hd0
  subst mRi
  exact hQi m' (sep_mono_r (fun _ hx => by rw [← hx]; exact hRi) (by fperm hm' :
    ((region p0 b0.size ⋆ region p1 b1.size ⋆ region p2 workCap) ⋆ Eq mR0) m'))

/-- Unconditional `CodeSpecAll` for singleton `lkSfNativeBinsCodeSpec ro [bin]` (`0` hyps!). -/
theorem lkSfNativeBinsCodeSpec_single_all (ro : RoState) (bin : VerifiedNativeBin) :
    CodeSpecAll (lkSfNativeBinsCodeSpec ro [bin]) := by
  intro ι hne p as bs xs m Qs X hAll
  haveI : Nonempty ι := hne
  obtain ⟨i0⟩ := hne
  obtain ⟨b0, hb0, ha, hb, haddr, _⟩ := hAll i0
  simp only [List.mem_singleton] at hb0; subst b0; subst ha; subst hb
  refine ⟨bin, List.mem_cons_self, rfl, rfl, haddr, nativeBinRcSpec_all bin fun i => ?_⟩
  obtain ⟨bi, hbi, _, _, _, hsp⟩ := hAll i
  simp only [List.mem_singleton] at hbi; subst bi; exact hsp


end

/-! ## Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 EnvAll
#assert_std3 CodeSpecXMono
#assert_std3 opCode_wp_all
#assert_std3 func_wpRoInd_all
#assert_std3 foldFnEnv_postMono
#assert_std3 foldFnEnv_all
#assert_std3 extendSemEnv_postMono
#assert_std3 extendSemEnv_all
#assert_std3 nativeBinRcSpec_all
#assert_std3 lkSfNativeBinsCodeSpec_single_all

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatNonIndPinnedSoundBase
