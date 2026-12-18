/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Std.Alloc.Spec.Base
public import LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsData
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
public import LeanQbe.T.Examples.LeanKernel.Env.WhnfLit
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Generalized Two-Zone Unconditional OOM-Safe `lk_dec` & Stealing Core Ctor WPs
(`SingleFile/UnivTcCicEnvWpZoneEx`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `<= std3`, `0` `sorry`,
`0` `maxHeartbeats`, `#assert_std3` on 100% of public declarations) foundation unifying `SF-2a1`
and `SF-2a2` over `Runtime.ProofsTwoZoneExt.LkTwoZoneExtInv`:

1. **Unconditional OOM-Safe `lk_dec` over `LkTwoZoneExtInv` (`[P0-5]`)**:
   - `lkDropChildrenExtUncondSpec` & `lk_drop_children_ext_uncond_wp` (all 11 upstream tags,
     arbitrary framed `ext : AllocMap`, zero `minCap` requirement).
   - `lkDecExtUncondSpec`, `lkDecExtCoreSpec` (`lkDecCoreSpec ∨ lkDecExtUncondSpec`),
     `lk_dec_ext_uncond_wp`, and `lk_dec_ext_core_wp` for real compiled `lk_dec.body`!
2. **`LkTwoZoneExtInv` Operational Primitives & `LkDecOomSafeOnExt`**:
   - Direct projections to `LkLiveHeapInv`, `lkHeapObjsMem`, `LkHeapWf`, `MultiHeapInv`.
   - `lkTwoZoneExt_inc_step`, `lkTwoZoneExt_dec_nonfree_step`, `lkTwoZoneExt_dec_free_step`,
     `lkTwoZoneExt_alloc_ctor_step`, `lkTwoZoneExt_dec_oom_step`, and `LkDecOomSafeOnExt`
     (`_of_nonfree`, `_fresh_1child`, `_fresh_2child`).
3. **All `10` Stealing `Core`/`Env` Constructors over `lkDecExtCoreSpec` (`[P0-1]`, `[P0-6]`)**:
   - Real compiled FrameCalc WPs for `lk_lit_mk_nat`, `lk_expr_mk_lit`, `lk_name_mk_str`,
     `lk_expr_mk_const`, `lk_expr_mk_app`, `lk_list_cons`, `lk_level_mk_succ`,
     `lk_expr_mk_sort`, `lk_mk_const_str1`, and `lk_mk_const_str2` using `lkDecExtCoreSpec`
     on OOM paths (supporting freeing `rc = 1` temporaries even with live cache buffers `ext`!).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.Env.WhnfLit
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcCicEnvWpZoneEx leaked arch imports: {arch.toList}"

public section

/-! ## 1. Unconditional OOM-Safe `lk_drop_children` & `lk_dec` over `LkTwoZoneExtInv` -/

/-- Unconditional OOM-safe specification of `lk_drop_children(rt, cur)` over arbitrary framed
`ext : AllocMap` (`LkExtFramed ext R`), with ZERO `minCap` precondition. -/
@[expose] def lkDropChildrenExtUncondSpec : Spec [i64, i64] [i64] :=
  fun (rt, cur, ()) m Qpost _ =>
    ∃ (o_cur : LkHeapObj) (H_heap H_queued : LkHeapMap)
      (H_persist : LkPersistMap) (Q : List (BitVec 64)) (ext : AllocMap) (R : Mem 64 → Prop)
      (P : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop),
      (∀ p, H_heap p = none ∨ H_persist p = none) ∧
      LkExtFramed ext R ∧
      o_cur.pay.Wf o_cur.hdr o_cur.cap ∧
      (∀ mpD lcap, o_cur.pay.mpzBuf? = some (mpD, lcap) → mpD ≠ 0#64 ∧ mpD ≠ cur) ∧
      LkDecChildrenOomPost H_persist H_heap Q H_queued o_cur.pay.children P ∧
      (LkZoneCoreInv rt H_heap Q H_queued 1 (lkExtraLiveUnion ext cur o_cur) 0 ⋆
       o_cur.atPtr cur ⋆ LkPersistMem H_persist ⋆ R) m ∧
      ∀ H_heap' Q' H_queued' m',
        P H_heap' Q' H_queued' →
        (LkZoneCoreInv rt H_heap' Q' H_queued' 1 (lkExtSingle ext cur o_cur.cap) 0 ⋆
         LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆
         region (cur + 8#64) (o_cur.cap - 8) ⋆ LkPersistMem H_persist ⋆ R) m' →
        Qpost (1#64, ()) m'

/-- Combined `lk_drop_children` spec supporting `lkDropChildrenFullSpec` OR `ext`-framed
unconditional OOM-safe drops (`lkDropChildrenExtUncondSpec`). -/
@[expose] def lkDropChildrenExtCoreSpec : Spec [i64, i64] [i64] :=
  fun xs m Qpost X =>
    lkDropChildrenFullSpec xs m Qpost X ∨ lkDropChildrenExtUncondSpec xs m Qpost X

/-- Unconditional OOM-safe `lk_dec(rt, p)` specification over `LkTwoZoneExtInv rt H_heap
H_persist ext` with `LkExtFramed ext F` and ZERO `LkHasDelCap` precondition. -/
@[expose] def lkDecExtUncondSpec : Spec [i64, i64] [i32] :=
  fun (rt, p, ()) m Qpost _ =>
    ∃ (H_heap : LkHeapMap) (H_persist : LkPersistMap) (ext : AllocMap) (F : Mem 64 → Prop),
      LkExtFramed ext F ∧
      (LkTwoZoneExtInv rt H_heap H_persist ext ⋆ F) m ∧
      ((∃ po, H_persist p = some po ∧ Qpost (0#32, ()) m) ∨
       ((p = 0#64 ∨ isTaggedScalar p = true ∨
         ∃ eo, H_heap p = some eo ∧ lkRcIsLastRef eo.hdr.rc = false) ∧
        ∀ m', (LkTwoZoneExtInv rt (H_heap.decSharedAt p) H_persist ext ⋆ F) m' →
          Qpost (0#32, ()) m') ∨
       (∃ (eo : LkHeapObj) (steps : Nat) (PostH : LkHeapMap → Prop),
          H_heap p = some eo ∧ lkRcIsLastRef eo.hdr.rc = true ∧
          LkWorklistDropOomSafe H_persist PostH steps p eo (H_heap.erase p) [] LkHeapMap.empty ∧
          ∀ H_heap' m', PostH H_heap' →
            (LkTwoZoneExtInv rt H_heap' H_persist ext ⋆ F) m' → Qpost (1#32, ()) m'))

/-- Unified `lk_dec` contract extending `lkDecCoreSpec` with `lkDecExtUncondSpec` so both
existing `Core`/`Runtime` proofs and `ext`-framed cache-bearing `SingleFile` proofs share ONE
real compiled `lk_dec.body` WP. -/
@[expose] def lkDecExtCoreSpec : Spec [i64, i64] [i32] :=
  fun xs m Qpost X => lkDecCoreSpec xs m Qpost X ∨ lkDecExtUncondSpec xs m Qpost X

theorem lkDecExtUncondSpec_mono {rt o : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Post [i32]} {X1 X2 : XPost}
    (h : lkDecExtUncondSpec (rt, o, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkDecExtUncondSpec (rt, o, ()) m Q2 X2 := by
  rcases h with ⟨Hh, Hp, ext, F, hFr, hm, hbr⟩
  refine ⟨Hh, Hp, ext, F, hFr, hm, ?_⟩
  rcases hbr with ⟨po, hpo, hq⟩ | ⟨hcond, hk⟩ | ⟨eo, st, postH, hH, hlr, hwd, hk⟩
  · exact Or.inl ⟨po, hpo, himp _ _ hq⟩
  · exact Or.inr (Or.inl ⟨hcond, fun m' hm' => himp _ _ (hk m' hm')⟩)
  · exact Or.inr (Or.inr
      ⟨eo, st, postH, hH, hlr, hwd, fun H' m' hp hm' => himp _ _ (hk H' m' hp hm')⟩)

theorem lkDecExtCoreSpec_mono {rt o : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Post [i32]} {X1 X2 : XPost}
    (h : lkDecExtCoreSpec (rt, o, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkDecExtCoreSpec (rt, o, ()) m Q2 X2 :=
  h.elim (fun h1 => Or.inl (lkDecCoreSpec_mono h1 himp))
    (fun h2 => Or.inr (lkDecExtUncondSpec_mono h2 himp))

end

private theorem lkExtraLiveUnion_iff' (ext : AllocMap) (p : BitVec 64) (o : LkHeapObj)
    (q : BitVec 64) :
    (∃ c, lkExtraLiveUnion ext p o q = some c) ↔
      (∃ c, ext q = some c) ∨ q = p ∨ ∃ lc, o.pay.mpzBuf? = some (q, lc) := by
  unfold lkExtraLiveUnion
  cases hmb : o.pay.mpzBuf? with
  | none =>
    dsimp only; by_cases hqp : q = p
    · subst hqp; simp [AllocMap.insert_self]
    · rw [AllocMap.insert_ne _ hqp]; simp [hqp]
  | some pr =>
    rcases pr with ⟨mpD, lcap⟩; dsimp only
    by_cases hqm : q = mpD
    · subst hqm; simp [AllocMap.insert_self]
    · rw [AllocMap.insert_ne _ hqm]
      by_cases hqp : q = p
      · subst hqp; simp [AllocMap.insert_self]
      · rw [AllocMap.insert_ne _ hqp]; simp [hqp, Ne.symm hqm]

private theorem lkExtraLiveUnion_live' {ext live : AllocMap} {p : BitVec 64} {o : LkHeapObj}
    (hExt : ∀ q c, ext q = some c → live q = some c)
    (hp : live p = some o.cap)
    (hmpz : ∀ mpD lc, o.pay.mpzBuf? = some (mpD, lc) → live mpD = some lc) :
    ∀ q c, lkExtraLiveUnion ext p o q = some c → live q = some c := by
  intro q c hqc; unfold lkExtraLiveUnion at hqc
  cases hmb : o.pay.mpzBuf? with
  | none =>
    rw [hmb] at hqc; dsimp only at hqc
    by_cases hqp : q = p
    · subst hqp; rw [AllocMap.insert_self] at hqc; cases hqc; exact hp
    · rw [AllocMap.insert_ne _ hqp] at hqc; exact hExt q c hqc
  | some pr =>
    rcases pr with ⟨mpD, lcap⟩; rw [hmb] at hqc; dsimp only at hqc
    by_cases hqm : q = mpD
    · subst hqm; rw [AllocMap.insert_self] at hqc; cases hqc; exact hmpz q c hmb
    · rw [AllocMap.insert_ne _ hqm] at hqc
      by_cases hqp : q = p
      · subst hqp; rw [AllocMap.insert_self] at hqc; cases hqc; exact hp
      · rw [AllocMap.insert_ne _ hqp] at hqc; exact hExt q c hqc

private theorem lk_drop_finish_pay_ext' {rt cur : BitVec 64} {hdr : LeanObjHdr} {cap : Nat}
    {pay : LkObjPayload} {H_heap' H_queued' : LkHeapMap} {H_persist : LkPersistMap}
    {Q' : List (BitVec 64)} {ext : AllocMap} {R : Mem 64 → Prop} {m' : Mem 64}
    (hwf : pay.Wf hdr cap) (hno : pay.mpzBuf? = none)
    (hm' : (LkZoneCoreInv rt H_heap' Q' H_queued' 1 ext 0 ⋆
            LeanObjHdr.bytesRep.atPtr cur hdr ⋆ pay.atPtr cur cap ⋆
            LkPersistMem H_persist ⋆ R) m') :
    (LkZoneCoreInv rt H_heap' Q' H_queued' 1 ext 0 ⋆
     LeanObjHdr.bytesRep.atPtr cur hdr ⋆ region (cur + 8#64) (cap - 8) ⋆
     LkPersistMem H_persist ⋆ R) m' := by
  have hreg := sep_mono (P' := region (cur + 8#64) (cap - 8))
    (fun _ h => lkObjPayload_to_region (p := cur) (cap := cap) hwf hno h)
    (by fperm hm' : (pay.atPtr cur cap ⋆
      (LkZoneCoreInv rt H_heap' Q' H_queued' 1 ext 0 ⋆
       LeanObjHdr.bytesRep.atPtr cur hdr ⋆ LkPersistMem H_persist ⋆ R)) m')
  fperm hreg

private theorem lk_drop_children_ext_oom_loop_aux {Γ : Env}
    (hDecChild : Γ.Has "lk_dec_child" lkDecChildUncondSpec)
    {rt base : BitVec 64} {objs : List (BitVec 64)} {nBv : BitVec 64}
    {H_heap H_queued : LkHeapMap} {H_persist : LkPersistMap}
    {Q : List (BitVec 64)} {extraLive : AllocMap}
    {F : Mem 64 → Prop} {P : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop}
    {Qpost : Post [i64]} {X : XPost} {m : Mem 64}
    (hn : nBv.toNat = objs.length) (hfit : objs.length * 8 < 2 ^ 64)
    (hdisjHP : ∀ p, H_heap p = none ∨ H_persist p = none)
    (hExMem : LkExtFramed extraLive F)
    (hP : LkDecChildrenOomPost H_persist H_heap Q H_queued objs P)
    (hm : (LkZoneCoreInv rt H_heap Q H_queued 1 extraLive 0 ⋆
           LkPersistMem H_persist ⋆ array64 base objs ⋆ F) m)
    (hDone : ∀ H_heap' Q' H_queued' xs' m', P H_heap' Q' H_queued' → xs'.length = objs.length →
      (LkZoneCoreInv rt H_heap' Q' H_queued' 1 extraLive 0 ⋆
       LkPersistMem H_persist ⋆ array64 base xs' ⋆ F) m' → Qpost (1#64, ()) m') :
    wp Γ Qpost X
      (Expr.group (sig := [[i64]])
        (fun Js => Blocks.cons (fun p =>
          Expr.let_ (Op.mk (.cmp .ult i64 .bool rfl) (Arg.var p.fst, Arg.var nBv, ())) fun p1 =>
          Expr.jnz (Arg.var p1.fst)
            (Expr.let_ (Op.mk (.mul i64) (Arg.var p.fst, Arg.imm 8, ())) fun p2 =>
             Expr.let_ (Op.mk (.add i64) (Arg.var base, Arg.var p2.fst, ())) fun p3 =>
             Expr.load i64 (Arg.var p3.fst) fun ld =>
             Expr.call (as := [i64, i64]) (bs := [i64]) "lk_dec_child"
               (Arg.var rt, Arg.var ld, ()) fun p4 =>
             Expr.let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var p4.fst, Arg.imm 0, ())) fun p5 =>
             Expr.jnz (Arg.var p5.fst)
               (Expr.ret (Arg.imm 0, ()))
               (Expr.let_ (Op.mk (.mul i64) (Arg.var p.fst, Arg.imm 8, ())) fun p6 =>
                Expr.let_ (Op.mk (.add i64) (Arg.var base, Arg.var p6.fst, ())) fun p7 =>
                Expr.store (t := i64) (Arg.imm 1) (Arg.var p7.fst)
                  (Expr.let_ (Op.mk (.add i64) (Arg.var p.fst, Arg.imm 1, ())) fun p8 =>
                   Expr.jump Js.fst (Arg.var p8.fst, ()))))
            (Expr.ret (Arg.imm 1, ()))) Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.imm 0, ())) m := by
  refine wp_while_record (ts := [i64])
    (α := BitVec 64 × List (BitVec 64) × LkHeapMap × List (BitVec 64) × LkHeapMap)
    (fun s => (s.1, ())) (fun s => objs.length - s.1.toNat)
    (fun s => s.1.toNat ≤ objs.length ∧ s.2.1.length = objs.length ∧
      s.2.1.drop s.1.toNat = objs.drop s.1.toNat ∧
      (∀ p, s.2.2.1 p = none ∨ H_persist p = none) ∧
      LkDecChildrenOomPost H_persist s.2.2.1 s.2.2.2.1 s.2.2.2.2 (objs.drop s.1.toNat) P)
    (fun s => LkZoneCoreInv rt s.2.2.1 s.2.2.2.1 s.2.2.2.2 1 extraLive 0 ⋆
      array64 base s.2.1)
    (LkPersistMem H_persist ⋆ F)
    (fun _L hL => hL (0#64, objs, H_heap, Q, H_queued) m
      ⟨Nat.zero_le _, rfl, rfl, hdisjHP, by simpa using hP⟩ (by fperm hm))
    fun _L ⟨i, xs, Hc, Qc, Hqc⟩ m1 ⟨hi_le, hxs_len, hxs_drop, hdisj_c, hP_c⟩ hm1 ih => ?_
  dsimp only [Blocks.get] at hi_le hxs_len hxs_drop hdisj_c hP_c hm1 ⊢
  by_cases hilt : i.toNat < objs.length
  · have hult : i.ult nBv = true := by unfold BitVec.ult; rw [hn]; simp [hilt]
    have hxsi_eq : xs[i.toNat]'(by omega) = objs[i.toNat]'hilt := by
      have h0 := congrArg (fun l => l[0]?) hxs_drop
      rw [List.getElem?_eq_getElem (by simp [hxs_len]; omega), List.getElem_drop,
        List.getElem?_eq_getElem (by simp; omega), List.getElem_drop, Option.some.injEq] at h0
      simpa using h0
    rw [List.drop_eq_getElem_cons hilt, LkDecChildrenOomPost] at hP_c
    have hP_d := lkDecChildOomPost_disj hdisj_c hP_c
    have hi_mul : base + i * 8#64 = base + BitVec.ofNat 64 (8 * i.toNat) := by
      congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
    have hld : loadVal m1 i64 (base + i * 8#64) = some objs[i.toNat] := by
      rw [hi_mul, ← hxsi_eq]; exact loadVal_array64 (by omega) (by fperm hm1 :
        (array64 base xs ⋆ (LkZoneCoreInv rt Hc Qc Hqc 1 extraLive 0 ⋆
          LkPersistMem H_persist ⋆ F)) m1)
    have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    refine FC.Head.head_wp_cmp_ult rfl rfl
      ⟨fun _ => ?_, fun hf => absurd (hult.symm.trans hf) (by decide)⟩
    refine FC.Head.head_wp_mul rfl rfl (FC.Head.head_wp_add rfl rfl ⟨objs[i.toNat], hld, ?_⟩)
    apply wp_call_of_spec; apply hDecChild; dsimp only [vals, Arg.val, lkDecChildUncondSpec]
    refine ⟨Hc, Hqc, H_persist, Qc, 1, extraLive, array64 base xs ⋆ F,
      fun H1 Q1 Hq1 => (∀ p, H1 p = none ∨ H_persist p = none) ∧
        LkDecChildrenOomPost H_persist H1 Q1 Hq1 (objs.drop (i.toNat + 1)) P,
      hdisj_c, fun q d hqd mR hmR => sep_mem_of_left (by fperm hmR) (hExMem q d hqd),
      hP_d, (by fperm hm1), fun H1 Q1 Hq1 m2 ⟨hdisj1, hP1⟩ hm2 =>
        FC.Head.head_wp_cmp_eq rfl rfl ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩⟩
    refine FC.Head.head_wp_mul rfl rfl (FC.Head.head_wp_add rfl rfl ?_)
    have hst := store_array64 (a := base) (xs := xs) (i := i.toNat) 1#64 (by omega)
      (by fperm hm2 : (array64 base xs ⋆
        (LkZoneCoreInv rt H1 Q1 Hq1 1 extraLive 0 ⋆ LkPersistMem H_persist ⋆ F)) m2)
    refine ⟨by change storeOk m2 i64 (base + i * 8#64); rw [hi_mul]; exact hst.1,
      FC.Head.head_wp_add rfl rfl ?_⟩
    have hdrop1 : (xs.set i.toNat 1#64).drop (i.toNat + 1) = objs.drop (i.toNat + 1) := by
      rw [list_drop_set_eq, show i.toNat + 1 = i.toNat + 1 from rfl,
        ← List.drop_drop, hxs_drop, List.drop_drop]
    refine ih (i + 1#64, xs.set i.toNat 1#64, H1, Q1, Hq1) _ (by dsimp only; rw [hi1]; omega)
      ⟨by dsimp only; rw [hi1]; omega, by simp [hxs_len], by dsimp only; rw [hi1]; exact hdrop1,
       hdisj1, by dsimp only; rw [hi1]; exact hP1⟩ ?_
    change (LkZoneCoreInv rt H1 Q1 Hq1 1 extraLive 0 ⋆ array64 base (xs.set i.toNat 1#64) ⋆
      (LkPersistMem H_persist ⋆ F)) (storeMem m2 i64 (base + i * 8#64) 1#64)
    rw [hi_mul]; fperm hst.2
  · have hult : i.ult nBv = false := by unfold BitVec.ult; rw [hn]; simp [hilt]
    rw [show i.toNat = objs.length by omega, List.drop_length, LkDecChildrenOomPost] at hP_c
    exact FC.Head.head_wp_cmp_ult rfl rfl ⟨fun ht => absurd (ht.symm.trans hult) (by decide),
      fun _ => hDone Hc Qc Hqc xs m1 hP_c hxs_len (by fperm hm1)⟩

private theorem lkExtFramed_of_hdr {ext : AllocMap} {cur : BitVec 64} {hdr : LeanObjHdr}
    {cap : Nat} {P R : Mem 64 → Prop} (hExtFr : LkExtFramed ext R) :
    LkExtFramed (lkExtSingle ext cur cap) (LeanObjHdr.bytesRep.atPtr cur hdr ⋆ P ⋆ R) :=
  lkExtFramed_insert (fun _ h => sep_mem_of_left h (fun _ => cell64_mem_base)) hExtFr

private theorem lkZoneCore_raise_minCap_q {rt : BitVec 64} {H Hq : LkHeapMap}
    {Q : List (BitVec 64)} {extraObjs : Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkZoneCoreInv rt H Q Hq extraObjs ext 0 ⋆ F) m) :
    (LkZoneCoreInv rt H Q Hq extraObjs ext Q.length ⋆ F) m := by
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack hm
  exact lkZoneCore_pack { w with hMinCap := w.delLen ▸ w.delLe } hmW

private theorem lkZoneCore_lower_minCap {rt : BitVec 64} {H Hq : LkHeapMap}
    {Q : List (BitVec 64)} {extraObjs minCap : Nat} {ext : AllocMap} {F : Mem 64 → Prop}
    {m : Mem 64} (hm : (LkZoneCoreInv rt H Q Hq extraObjs ext minCap ⋆ F) m) :
    (LkZoneCoreInv rt H Q Hq extraObjs ext 0 ⋆ F) m := by
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack hm
  exact lkZoneCore_pack { w with hMinCap := Nat.zero_le _ } hmW

public section

/-- Unconditional OOM-safe WP proof for compiled `lk_drop_children.body` across all 11 upstream
payload tags and arbitrary framed `ext : AllocMap` (`LkExtFramed ext R`), zero `minCap`! -/
theorem lk_drop_children_ext_uncond_wp (Γ : Env)
    (hDecChild : Γ.Has "lk_dec_child" lkDecChildFullSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Qpost X, lkDropChildrenExtUncondSpec xs m Qpost X →
      Func.wp Γ lk_drop_children.body xs m Qpost X := by
  have hDecU : Γ.Has "lk_dec_child" lkDecChildUncondSpec :=
    fun xs m Q X h => hDecChild xs m Q X (Or.inr h)
  have hDecE : Γ.Has "lk_dec_child" lkDecChildSpec :=
    fun xs m Q X h => hDecChild xs m Q X (Or.inl h)
  dsimp [lk_drop_children]; rintro ⟨rt, cur, ⟨⟩⟩ m Qpost X
    ⟨o_cur, H_heap, H_queued, H_persist, Q, ext, R, P, hdisjHP, hExtFr, hwf, hmpzNe, hP, hm, hPost⟩
  have hLeaf : o_cur.pay.children = [] →
      Func.wp Γ lk_drop_children.body (rt, cur, ()) m Qpost X := fun hnil => by
    rw [hnil, LkDecChildrenOomPost] at hP
    apply lk_drop_children_ext_wp Γ hDecE hFree
    refine ⟨o_cur, H_heap, H_queued, H_heap, H_queued, H_persist, Q, Q, Q.length, ext, R,
      hdisjHP, hExtFr, hwf, hmpzNe, by rw [hnil]; rfl, Nat.le_refl _,
      (by
        have h1 := lkZoneCore_raise_minCap_q (by fperm hm :
          (LkZoneCoreInv rt H_heap Q H_queued 1 (lkExtraLiveUnion ext cur o_cur) 0 ⋆
            (o_cur.atPtr cur ⋆ LkPersistMem H_persist ⋆ R)) m)
        fperm h1),
      fun m' hm' => hPost H_heap Q H_queued m' hP (by
        have h2 := lkZoneCore_lower_minCap (by fperm hm' :
          (LkZoneCoreInv rt H_heap Q H_queued 1 (lkExtSingle ext cur o_cur.cap) Q.length ⋆
            (LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆
             region (cur + 8#64) (o_cur.cap - 8) ⋆ LkPersistMem H_persist ⋆ R)) m')
        fperm h2)⟩
  unfold Func.wp lk_drop_children_body
  have htag_eq :
      (o_cur.hdr.toWord >>> (56 : BitVec 64)) &&& 255#64 = o_cur.hdr.tag.setWidth 64 := by
    change (o_cur.hdr.toWord >>> (56 : Nat)) &&& 255#64 = _; exact leanObjHdr_toWord_tag o_cur.hdr
  have htag_tn :
      ((o_cur.hdr.toWord >>> (56 : BitVec 64)) &&& 255#64).toNat = o_cur.hdr.tag.toNat := by
    rw [htag_eq, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := o_cur.hdr.tag.isLt; omega)]
  have htag_bv : (o_cur.hdr.toWord >>> (56 : BitVec 64)) &&& 255#64 =
      BitVec.ofNat 64 o_cur.hdr.tag.toNat := by
    apply BitVec.eq_of_toNat_eq; rw [htag_tn, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := o_cur.hdr.tag.isLt; omega)]
  have hm_hdr : (cell64 cur o_cur.hdr.toWord ⋆ (o_cur.pay.atPtr cur o_cur.cap ⋆
      LkZoneCoreInv rt H_heap Q H_queued 1 (lkExtraLiveUnion ext cur o_cur) 0 ⋆
      LkPersistMem H_persist ⋆ R)) m := by
    change (LkZoneCoreInv rt H_heap Q H_queued 1 _ 0 ⋆
      (cell64 cur o_cur.hdr.toWord ⋆ o_cur.pay.atPtr cur o_cur.cap) ⋆
      LkPersistMem H_persist ⋆ R) m at hm; fperm hm
  unfold LkHeapObj.atPtr at hm
  cases hpay : o_cur.pay with
  | ctor objs scalars =>
      rw [hpay] at hwf hP hm hm_hdr
      rw [show lkExtraLiveUnion ext cur o_cur = lkExtSingle ext cur o_cur.cap by
        simp [lkExtraLiveUnion, lkExtSingle, hpay, LkObjPayload.mpzBuf?]] at hm hm_hdr
      have hwf0 := hwf; rcases hwf with ⟨htag_le, hoth_eq, hobj_le, hcap_le, hcap_fit⟩
      unfold lkMaxCtorTag at htag_le
      have hoth_tn : ((o_cur.hdr.toWord >>> (48 : BitVec 64)) &&& 255#64).toNat = objs.length := by
        have h1 :
            (o_cur.hdr.toWord >>> (48 : BitVec 64)) &&& 255#64 = o_cur.hdr.other.setWidth 64 := by
          change (o_cur.hdr.toWord >>> (48 : Nat)) &&& 255#64 = _
          exact leanObjHdr_toWord_other o_cur.hdr
        rw [h1, BitVec.toNat_setWidth,
          Nat.mod_eq_of_lt (by have := o_cur.hdr.other.isLt; omega), hoth_eq]
      sym => fsteps_nogrp; ftactic =>
        refine lk_drop_children_ext_oom_loop_aux
          (F := LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆
            (bytes (cur + BitVec.ofNat 64 (8 + objs.length * 8)) scalars ⋆
             region (cur + BitVec.ofNat 64 (8 + objs.length * 8 + scalars.length))
               (o_cur.cap - (8 + objs.length * 8 + scalars.length))) ⋆ R)
          hDecU hoth_tn (by omega) hdisjHP (lkExtFramed_of_hdr hExtFr) hP
          (by unfold LkObjPayload.atPtr at hm; dsimp only at hm; fperm hm)
          fun H' Q' Hq' xs' m' hP' hxl hm' =>
          hPost H' Q' Hq' m' hP' (lk_drop_finish_pay_ext' (pay := .ctor xs' scalars)
            (by simpa [LkObjPayload.Wf, hxl] using hwf0) rfl
            (by unfold LkObjPayload.atPtr; dsimp only; rw [hxl]; fperm hm'))
  | array arrCap elems =>
      rw [hpay] at hwf hP hm hm_hdr
      rw [show lkExtraLiveUnion ext cur o_cur = lkExtSingle ext cur o_cur.cap by
        simp [lkExtraLiveUnion, lkExtSingle, hpay, LkObjPayload.mpzBuf?]] at hm hm_hdr
      have hwf0 := hwf; rcases hwf with ⟨htag_eq2, helems_le, hcap_le, hcap_fit⟩
      unfold lkTagArray at htag_eq2
      have hlen_tn : (BitVec.ofNat 64 elems.length).toNat = elems.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      unfold LkObjPayload.atPtr at hm_hdr hm; dsimp only at hm_hdr hm
      sym => fsteps_nogrp; ftactic =>
        refine ⟨BitVec.ofNat 64 elems.length, loadVal_cell64 (by fperm hm :
          (cell64 (cur + 8#64) (BitVec.ofNat 64 elems.length) ⋆
            (LkZoneCoreInv rt H_heap Q H_queued 1 (lkExtSingle ext cur o_cur.cap) 0 ⋆
             LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆
             cell64 (cur + 16#64) (BitVec.ofNat 64 arrCap) ⋆
             array64 (cur + 24#64) elems ⋆ region (cur + BitVec.ofNat 64 (24 + elems.length * 8))
               (o_cur.cap - (24 + elems.length * 8)) ⋆ LkPersistMem H_persist ⋆ R)) m),
          FC.Head.head_wp_add rfl rfl ?_⟩
        dsimp only [Arg.val]
        refine lk_drop_children_ext_oom_loop_aux
          (F := LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆
            (cell64 (cur + 8#64) (BitVec.ofNat 64 elems.length) ⋆
             cell64 (cur + 16#64) (BitVec.ofNat 64 arrCap) ⋆
             region (cur + BitVec.ofNat 64 (24 + elems.length * 8))
               (o_cur.cap - (24 + elems.length * 8))) ⋆ R)
          hDecU hlen_tn (by omega) hdisjHP (lkExtFramed_of_hdr hExtFr) hP
          (by fperm hm) fun H' Q' Hq' xs' m' hP' hxl hm' =>
          hPost H' Q' Hq' m' hP' (lk_drop_finish_pay_ext' (pay := .array arrCap xs')
            (by simpa [LkObjPayload.Wf, hxl] using hwf0) rfl
            (by unfold LkObjPayload.atPtr; dsimp only; rw [hxl]; fperm hm'))
  | closure funPtr arity numFixed pad objs =>
      rw [hpay] at hwf hP hm hm_hdr
      rw [show lkExtraLiveUnion ext cur o_cur = lkExtSingle ext cur o_cur.cap by
        simp [lkExtraLiveUnion, lkExtSingle, hpay, LkObjPayload.mpzBuf?]] at hm hm_hdr
      have hwf0 := hwf; rcases hwf with ⟨htag_eq2, hnf_eq, hnf_lt, hcap_le, hcap_fit⟩
      unfold lkTagClosure at htag_eq2
      have hnf_tn : (numFixed.setWidth 64).toNat = objs.length := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := numFixed.isLt; omega), hnf_eq]
      unfold LkObjPayload.atPtr at hm_hdr hm; dsimp only at hm_hdr hm
      sym => fsteps_nogrp; ftactic =>
        refine ⟨numFixed, loadVal_cell (t := i16) (by decide) (by fperm hm :
          (cell (t := i16) (cur + 18#64) numFixed ⋆
            (LkZoneCoreInv rt H_heap Q H_queued 1 (lkExtSingle ext cur o_cur.cap) 0 ⋆
             LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆ cell64 (cur + 8#64) funPtr ⋆
             cell (t := i16) (cur + 16#64) arity ⋆ cell (t := i32) (cur + 20#64) pad ⋆
             array64 (cur + 24#64) objs ⋆ region (cur + BitVec.ofNat 64 (24 + objs.length * 8))
               (o_cur.cap - (24 + objs.length * 8)) ⋆ LkPersistMem H_persist ⋆ R)) m), ?_⟩
        sym => fsteps_nogrp; ftactic =>
          refine lk_drop_children_ext_oom_loop_aux
            (F := LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆
              (cell64 (cur + 8#64) funPtr ⋆ cell (t := i16) (cur + 16#64) arity ⋆
               cell (t := i16) (cur + 18#64) numFixed ⋆ cell (t := i32) (cur + 20#64) pad ⋆
               region (cur + BitVec.ofNat 64 (24 + objs.length * 8))
                 (o_cur.cap - (24 + objs.length * 8))) ⋆ R)
            hDecU hnf_tn (by have := numFixed.isLt; omega) hdisjHP (lkExtFramed_of_hdr hExtFr)
            hP (by fperm hm) fun H' Q' Hq' xs' m' hP' hxl hm' =>
            hPost H' Q' Hq' m' hP'
              (lk_drop_finish_pay_ext' (pay := .closure funPtr arity numFixed pad xs')
              (by simpa [LkObjPayload.Wf, hxl] using hwf0) rfl
              (by unfold LkObjPayload.atPtr; dsimp only; rw [hxl]; fperm hm'))
  | thunk val cls =>
      rw [hpay] at hwf hP hm hm_hdr
      rw [show lkExtraLiveUnion ext cur o_cur = lkExtSingle ext cur o_cur.cap by
        simp [lkExtraLiveUnion, lkExtSingle, hpay, LkObjPayload.mpzBuf?]] at hm hm_hdr
      have hwf0 := hwf; rcases hwf with ⟨htag_eq2, hcap_le, hcap_fit⟩; unfold lkTagThunk at htag_eq2
      simp only [LkObjPayload.children, LkDecChildrenOomPost] at hP
      have hP1 := lkDecChildOomPost_disj hdisjHP hP
      unfold LkObjPayload.atPtr at hm_hdr hm; dsimp only at hm_hdr hm
      sym => fsteps; ftactic =>
        refine ⟨val, loadVal_cell64 (by fperm hm_hdr :
          (cell64 (cur + 8#64) val ⋆
          (cell64 cur o_cur.hdr.toWord ⋆ cell64 (cur + 16#64) cls ⋆
           region (cur + 24#64) (o_cur.cap - 24) ⋆ LkZoneCoreInv rt H_heap Q H_queued 1
             (lkExtSingle ext cur o_cur.cap) 0 ⋆ LkPersistMem H_persist ⋆ R)) m), ?_⟩
        apply wp_call_of_spec; apply hDecU; dsimp only [vals, Arg.val, lkDecChildUncondSpec]
        refine ⟨H_heap, H_queued, H_persist, Q, 1, lkExtSingle ext cur o_cur.cap,
          LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆
          (cell64 (cur + 8#64) val ⋆ cell64 (cur + 16#64) cls ⋆
           region (cur + 24#64) (o_cur.cap - 24)) ⋆ R,
          fun H1 Q1 Hq1 => (∀ p, H1 p = none ∨ H_persist p = none) ∧
            LkDecChildOomPost H1 Hq1 H_persist Q1 cls P,
          hdisjHP, lkExtFramed_of_hdr hExtFr, hP1, by fperm hm,
          fun H1 Q1 Hq1 m1 ⟨hdisj1, hP2⟩ hm1 => ?_⟩
        sym => fsteps; ftactic =>
          rename_i m1' hm1'
          apply wp_call_of_spec; apply hDecU; dsimp only [vals, Arg.val, lkDecChildUncondSpec]
          refine ⟨H1, Hq1, H_persist, Q1, 1, lkExtSingle ext cur o_cur.cap,
            LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆
            (cell64 (cur + 8#64) 1#64 ⋆ cell64 (cur + 16#64) cls ⋆
             region (cur + 24#64) (o_cur.cap - 24)) ⋆ R,
            P, hdisj1, lkExtFramed_of_hdr hExtFr, hP2, by fperm hm1',
            fun H2 Q2 Hq2 m2 hP3 hm2 => ?_⟩
          sym => fsteps; tactic =>
            rename_i m2' hm2'
            exact hPost H2 Q2 Hq2 m2' hP3 (lk_drop_finish_pay_ext' (pay := .thunk 1#64 1#64) hwf0
              rfl (by unfold LkObjPayload.atPtr; dsimp only; fperm hm2'))
  | task val imp =>
      rw [hpay] at hwf hP hm hm_hdr
      rw [show lkExtraLiveUnion ext cur o_cur = lkExtSingle ext cur o_cur.cap by
        simp [lkExtraLiveUnion, lkExtSingle, hpay, LkObjPayload.mpzBuf?]] at hm hm_hdr
      have hwf0 := hwf; rcases hwf with ⟨htag_eq2, hcap_le, hcap_fit⟩; unfold lkTagTask at htag_eq2
      simp only [LkObjPayload.children, LkDecChildrenOomPost] at hP
      unfold LkObjPayload.atPtr at hm_hdr hm; dsimp only at hm_hdr hm
      sym => fsteps; ftactic =>
        refine ⟨val, loadVal_cell64 (by fperm hm_hdr : (cell64 (cur + 8#64) val ⋆
          (cell64 cur o_cur.hdr.toWord ⋆ cell64 (cur + 16#64) imp ⋆
           region (cur + 24#64) (o_cur.cap - 24) ⋆
           LkZoneCoreInv rt H_heap Q H_queued 1 (lkExtSingle ext cur o_cur.cap) 0 ⋆
           LkPersistMem H_persist ⋆ R)) m), ?_⟩
        apply wp_call_of_spec; apply hDecU; dsimp only [vals, Arg.val, lkDecChildUncondSpec]
        refine ⟨H_heap, H_queued, H_persist, Q, 1, lkExtSingle ext cur o_cur.cap,
          LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆
          (cell64 (cur + 8#64) val ⋆ cell64 (cur + 16#64) imp ⋆
           region (cur + 24#64) (o_cur.cap - 24)) ⋆ R,
          P, hdisjHP, lkExtFramed_of_hdr hExtFr, hP, by fperm hm,
          fun H1 Q1 Hq1 m1 hP1 hm1 => ?_⟩
        sym => fsteps; tactic =>
          rename_i m1' hm1'
          exact hPost H1 Q1 Hq1 m1' hP1 (lk_drop_finish_pay_ext' (pay := .task 1#64 imp) hwf0 rfl
            (by unfold LkObjPayload.atPtr; dsimp only; fperm hm1'))
  | ref val | promise val =>
      rw [hpay] at hwf hP hm hm_hdr
      rw [show lkExtraLiveUnion ext cur o_cur = lkExtSingle ext cur o_cur.cap by
        simp [lkExtraLiveUnion, lkExtSingle, hpay, LkObjPayload.mpzBuf?]] at hm hm_hdr
      have hwf0 := hwf; rcases hwf with ⟨htag_eq2, hcap_le, hcap_fit⟩
      try unfold lkTagRef at htag_eq2
      try unfold lkTagPromise at htag_eq2
      simp only [LkObjPayload.children, LkDecChildrenOomPost] at hP
      unfold LkObjPayload.atPtr at hm_hdr hm; dsimp only at hm_hdr hm
      sym => fsteps; ftactic =>
        refine ⟨val, loadVal_cell64 (by fperm hm_hdr : (cell64 (cur + 8#64) val ⋆
          (cell64 cur o_cur.hdr.toWord ⋆ region (cur + 16#64) (o_cur.cap - 16) ⋆
           LkZoneCoreInv rt H_heap Q H_queued 1 (lkExtSingle ext cur o_cur.cap) 0 ⋆
           LkPersistMem H_persist ⋆ R)) m), ?_⟩
        apply wp_call_of_spec; apply hDecU; dsimp only [vals, Arg.val, lkDecChildUncondSpec]
        refine ⟨H_heap, H_queued, H_persist, Q, 1, lkExtSingle ext cur o_cur.cap,
          LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆
          (cell64 (cur + 8#64) val ⋆ region (cur + 16#64) (o_cur.cap - 16)) ⋆ R,
          P, hdisjHP, lkExtFramed_of_hdr hExtFr, hP, by fperm hm,
          fun H1 Q1 Hq1 m1 hP1 hm1 => ?_⟩
        sym => fsteps; tactic =>
          rename_i m1' hm1'
          first
          | exact hPost H1 Q1 Hq1 m1' hP1 (lk_drop_finish_pay_ext' (pay := .ref 1#64) hwf0 rfl
              (by unfold LkObjPayload.atPtr; dsimp only; fperm hm1'))
          | exact hPost H1 Q1 Hq1 m1' hP1 (lk_drop_finish_pay_ext' (pay := .promise 1#64) hwf0 rfl
              (by unfold LkObjPayload.atPtr; dsimp only; fperm hm1'))
  | mpz _ _ _ _ _ | sarray _ _ _ | string _ _ _ _ | external _ _ =>
      exact hLeaf (by simp [hpay, LkObjPayload.children])

/-- Combined `lk_drop_children` WP proof for `lkDropChildrenExtCoreSpec`. -/
theorem lk_drop_children_ext_core_wp (Γ : Env)
    (hDecChild : Γ.Has "lk_dec_child" lkDecChildFullSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Qpost X, lkDropChildrenExtCoreSpec xs m Qpost X →
      Func.wp Γ lk_drop_children.body xs m Qpost X := fun xs m Q X h =>
  h.elim (lk_drop_children_full_wp Γ hDecChild hFree xs m Q X)
    (lk_drop_children_ext_uncond_wp Γ hDecChild hFree xs m Q X)

end

private theorem lk_dec_ext_uncond_drop_wp (Γ : Env)
    (hDropChildren : Γ.Has "lk_drop_children" lkDropChildrenExtUncondSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (rt p : BitVec 64) (eo : LkHeapObj) (H_heap : LkHeapMap) (H_persist : LkPersistMap)
    (steps0 : Nat) (PostH : LkHeapMap → Prop) (ext : AllocMap) (F : Mem 64 → Prop)
    (m : Mem 64) (Qpost : Post [i32]) (X : XPost)
    (hExtFr : LkExtFramed ext F)
    (hHp : H_heap p = some eo) (hlast : lkRcIsLastRef eo.hdr.rc = true)
    (hdrop : LkWorklistDropOomSafe H_persist PostH steps0 p eo (H_heap.erase p) [] LkHeapMap.empty)
    (hm : (LkTwoZoneExtInv rt H_heap H_persist ext ⋆ F) m)
    (hQ : ∀ H_heap' m', PostH H_heap' → (LkTwoZoneExtInv rt H_heap' H_persist ext ⋆ F) m' →
      Qpost (1#32, ()) m') :
    Func.wp Γ lk_dec.body (rt, p, ()) m Qpost X := by
  rcases sep_pure_l.mp hm with ⟨hdisjHP, hm1⟩
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack (by fperm hm1 :
    (LkZoneCoreInv rt H_heap [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem H_persist ⋆ F)) m)
  have hp_mem := (w.domH p).mp ⟨eo, hHp⟩; have hwf_p := w.objWf p eo (Or.inl hHp)
  have hand0 := (isTaggedScalar_false_iff_and1_eq p).mp hwf_p.2.1; have hp_ne0 := hwf_p.1
  have hlow := leanObjHdr_toWord_low32 eo.hdr
  have hrc_tn : (eo.hdr.toWord &&& 0xFFFFFFFF#64).toNat = eo.hdr.rc.toNat := by
    rw [hlow, FC.bv32_setWidth64_toNat]
  have hrc_ne0 : eo.hdr.toWord &&& 0xFFFFFFFF#64 ≠ 0#64 := fun hz => by
    rw [hlow] at hz; exact hwf_p.2.2.2.1 ((bv32_setWidth64_eq_zero_iff eo.hdr.rc).mp hz)
  have hlen_er : (w.addrs.erase p).length + 1 = w.addrs.length := by
    rw [List.length_erase_of_mem hp_mem]; have := List.length_pos_of_mem hp_mem; omega
  have hcongr0 := lkHeapObjsMem_congr (w.addrs.erase p) fun q hq =>
    (lkHeapMap_erase_ne H_heap (ne_of_mem_erase_nodup w.nd hq)).symm
  let w0 : LkZoneCoreData rt (H_heap.erase p) [] LkHeapMap.empty 1
      (lkExtraLiveUnion ext p eo) 0 :=
    { w with
      addrs := w.addrs.erase p, nd := List.Nodup.erase p w.nd, disjHQ := fun _ => Or.inr rfl,
      hMinCap := Nat.zero_le _,
      domH := fun q => by
        by_cases hqp : q = p
        · subst hqp
          exact ⟨fun ⟨_, h⟩ => by simp [LkHeapMap.erase] at h,
            fun h => absurd h (List.Nodup.not_mem_erase w.nd)⟩
        · simp only [lkHeapMap_erase_ne _ hqp, List.mem_erase_of_ne hqp]; exact w.domH q,
      liveObjs := by have := w.liveObjs; simp at this ⊢; omega,
      extra := lkExtraLiveUnion_live' w.extra hwf_p.2.2.2.2.1
        (fun d l h => (hwf_p.2.2.2.2.2.2 d l h).2.2),
      objWf := fun q o hqo => by
        rcases hqo with h1 | h2
        · by_cases hqp : q = p; · subst hqp; simp [LkHeapMap.erase] at h1
          · rw [lkHeapMap_erase_ne _ hqp] at h1; exact w.objWf q o (Or.inl h1)
        · exact w.objWf q o (Or.inr h2),
      liveDom := fun q => by
        rw [w.liveDom q, lkExtraLiveUnion_iff']
        have hpop := lkZone_pop_live_iff (A := w.addrs) (A' := w.addrs.erase p) (B := [])
          (HA := H_heap) (HB := LkHeapMap.empty) (x := p) (q := q) (ox := eo)
          (P_ds := (0 < w.rm.delCap ∧ q = w.rm.delStack) ∨ (∃ c, ext q = some c))
          (fun r => by
            by_cases hrp : r = p; · subst hrp; simp [hp_mem]
            · simp [List.mem_erase_of_ne hrp, hrp]) hHp
        rw [lkExtraLiveOfObj_iff] at hpop
        simp only [List.not_mem_nil, false_or] at hpop ⊢
        constructor
        · intro h
          have h1 : q ∈ w.addrs ∨
              ((0 < w.rm.delCap ∧ q = w.rm.delStack) ∨ (∃ c, ext q = some c)) ∨
              ∃ r o lc, (H_heap r = some o ∨ LkHeapMap.empty r = some o) ∧
                o.pay.mpzBuf? = some (q, lc) := by
            rcases h with a | b | c | d
            · exact Or.inl a
            · exact Or.inr (Or.inl (Or.inl b))
            · exact Or.inr (Or.inl (Or.inr c))
            · exact Or.inr (Or.inr d)
          rcases hpop.mp h1 with a | (b | c) | (d | e) | f
          · exact Or.inl a
          · exact Or.inr (Or.inl b)
          · exact Or.inr (Or.inr (Or.inl (Or.inl c)))
          · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl d))))
          · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr e))))
          · exact Or.inr (Or.inr (Or.inr f))
        · intro h
          have h1 : q ∈ w.addrs.erase p ∨
              ((0 < w.rm.delCap ∧ q = w.rm.delStack) ∨ (∃ c, ext q = some c)) ∨
              (q = p ∨ ∃ lc, eo.pay.mpzBuf? = some (q, lc)) ∨
              ∃ r o lc, (LkHeapMap.erase H_heap p r = some o ∨ LkHeapMap.empty r = some o) ∧
                o.pay.mpzBuf? = some (q, lc) := by
            rcases h with a | b | (c | d | e) | f
            · exact Or.inl a
            · exact Or.inr (Or.inl (Or.inl b))
            · exact Or.inr (Or.inl (Or.inr c))
            · exact Or.inr (Or.inr (Or.inl (Or.inl d)))
            · exact Or.inr (Or.inr (Or.inl (Or.inr e)))
            · exact Or.inr (Or.inr (Or.inr f))
          rcases hpop.mpr h1 with a | (b | c) | d
          · exact Or.inl a
          · exact Or.inr (Or.inl b)
          · exact Or.inr (Or.inr (Or.inl c))
          · exact Or.inr (Or.inr (Or.inr d)) }
  have hm_loop0 : ((LkZoneCoreInv rt (H_heap.erase p) [] LkHeapMap.empty 1
      (lkExtraLiveUnion ext p eo) 0 ⋆ eo.atPtr p) ⋆ (LkPersistMem H_persist ⋆ F)) m := by
    have h0 := lkZoneCore_pack w0 (F := eo.atPtr p ⋆ LkPersistMem H_persist ⋆ F) (m := m) (by
      dsimp only [LkZoneCoreData.mem, w0] at hmW ⊢
      rw [lkHeapObjsMem_split_mem H_heap w.nd hp_mem hHp, hcongr0] at hmW; fperm hmW)
    fperm h0
  have hm_c0 : (cell64 p eo.hdr.toWord ⋆ (eo.pay.atPtr p eo.cap ⋆
      LkZoneCoreInv rt (H_heap.erase p) [] LkHeapMap.empty 1 (lkExtraLiveUnion ext p eo) 0 ⋆
      LkPersistMem H_persist ⋆ F)) m := by
    change ((LkZoneCoreInv rt _ [] _ 1 _ 0 ⋆
      (cell64 p eo.hdr.toWord ⋆ eo.pay.atPtr p eo.cap)) ⋆
      (LkPersistMem H_persist ⋆ F)) m at hm_loop0
    fperm hm_loop0
  clear hmW w0; dsimp [lk_dec]; unfold Func.wp lk_dec_body
  have hrc_cases : eo.hdr.toWord &&& 0xFFFFFFFF#64 = 1#64 ∨
      (eo.hdr.toWord &&& 0xFFFFFFFF#64 ≠ 1#64 ∧
       eo.hdr.toWord &&& 0xFFFFFFFF#64 = 0xFFFFFFFF#64) := by
    unfold lkRcIsLastRef lkRcLastMt at hlast
    simp only [Bool.or_eq_true, beq_iff_eq] at hlast
    rcases hlast with h1 | hM1
    · left; rw [hlow, h1]; rfl
    · right; refine ⟨fun h => by
        have htn := congrArg BitVec.toNat h; rw [hrc_tn, hM1] at htn
        exact absurd htn (by decide),
        by rw [hlow, hM1]; rfl⟩
  sym => fsteps_nogrp; ftactic =>
    refine wp_join_group (fun _ m' => m' = m) ?_ ?_
    · intro _J _ m' rfl
      refine wp_while_record (ts := [i64])
        (α := Nat × BitVec 64 × LkHeapObj × LkHeapMap × List (BitVec 64) × LkHeapMap)
        (fun s => (s.2.1, ())) (fun s => s.1)
        (fun s => s.2.1 ≠ 0#64 ∧ isTaggedScalar s.2.1 = false ∧
          s.2.2.1.pay.Wf s.2.2.1.hdr s.2.2.1.cap ∧
          (∀ mpD lc, s.2.2.1.pay.mpzBuf? = some (mpD, lc) → mpD ≠ 0#64 ∧ mpD ≠ s.2.1) ∧
          (∀ q, s.2.2.2.1 q = none ∨ H_persist q = none) ∧
          LkWorklistDropOomSafe H_persist PostH s.1 s.2.1 s.2.2.1
            s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2)
        (fun s => LkZoneCoreInv rt s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2 1
          (lkExtraLiveUnion ext s.2.1 s.2.2.1) 0 ⋆ s.2.2.1.atPtr s.2.1)
        (LkPersistMem H_persist ⋆ F)
        (fun _L hL => hL (steps0, p, eo, LkHeapMap.erase H_heap p, [], LkHeapMap.empty) m'
          ⟨hp_ne0, hwf_p.2.1, hwf_p.2.2.2.2.2.1,
           fun d l hdl => ⟨(hwf_p.2.2.2.2.2.2 d l hdl).1, (hwf_p.2.2.2.2.2.2 d l hdl).2.1⟩,
           fun q => by dsimp only; by_cases hqp : q = p
                       · subst hqp; exact Or.inl (lkHeapMap_erase_self _ _)
                       · rw [lkHeapMap_erase_ne _ hqp]; exact hdisjHP q,
           hdrop⟩ hm_loop0)
        fun _L ⟨steps, cur, o_cur, Hc, Qc, Hqc⟩ m1
          ⟨hcur_ne, hcur_sc, hcur_wf, hcur_mpz, hdisj_c, hdrop_c⟩ hm1 ih => ?_
      dsimp only [Blocks.get] at hcur_ne hcur_sc hcur_wf hcur_mpz hdisj_c hdrop_c hm1 ⊢
      have hcur_cap_ge : 8 ≤ o_cur.cap ∧ o_cur.cap ≤ 2 ^ 64 := by
        cases hp : o_cur.pay <;> rw [hp] at hcur_wf <;> unfold LkObjPayload.Wf at hcur_wf <;> omega
      let Pnext : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop := fun H1 Q1 Hq1 =>
        (∀ q, H1 q = none ∨ H_persist q = none) ∧
        ((Q1 = [] ∧ Hq1 = LkHeapMap.empty ∧ PostH H1) ∨
         (∃ k Q1' nxt o_nxt, steps = k + 1 ∧ Q1 = Q1' ++ [nxt] ∧ Hq1 nxt = some o_nxt ∧
           LkWorklistDropOomSafe H_persist PostH k nxt o_nxt H1 Q1' (Hq1.erase nxt)))
      have hPnext : LkDecChildrenOomPost H_persist Hc Qc Hqc o_cur.pay.children Pnext := by
        cases steps with
        | zero =>
            exact lkDecChildrenOomPost_mono (lkDecChildrenOomPost_disj hdisj_c hdrop_c)
              fun _ _ _ ⟨hd, hdone⟩ => ⟨hd, Or.inl hdone⟩
        | succ k =>
            exact lkDecChildrenOomPost_mono (lkDecChildrenOomPost_disj hdisj_c hdrop_c)
              fun _ _ _ ⟨hd, hbr⟩ => ⟨hd, hbr.elim Or.inl
                (fun ⟨Q1', nxt, o_nxt, hq, hnq, hn⟩ =>
                  Or.inr ⟨k, Q1', nxt, o_nxt, rfl, hq, hnq, hn⟩)⟩
      refine FC.Head.head_wp_cmp_ne rfl rfl ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
      apply wp_call_of_spec; apply hDropChildren
      dsimp only [vals, Arg.val, lkDropChildrenExtUncondSpec]
      refine ⟨o_cur, Hc, Hqc, H_persist, Qc, ext, F, Pnext, hdisj_c, hExtFr, hcur_wf, hcur_mpz,
        hPnext, (by fperm hm1), fun H1 Q1 Hq1 m2 ⟨hdisj1, hbranch⟩ hm2 => ?_⟩
      unfold lkExtSingle at hm2
      obtain ⟨w2, hmW2⟩ := lkZoneCore_unpack (by fperm hm2 :
        (LkZoneCoreInv rt H1 Q1 Hq1 1 (AllocMap.insert ext cur o_cur.cap) 0 ⋆
         (LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆ region (cur + 8#64) (o_cur.cap - 8) ⋆
          LkPersistMem H_persist ⋆ F)) m2)
      have hlive_cur : w2.live cur = some o_cur.cap :=
        w2.extra cur o_cur.cap (AllocMap.insert_self _ _ _)
      have hm2_c : (cell64 cur o_cur.hdr.toWord ⋆ (region (cur + 8#64) (o_cur.cap - 8) ⋆
          w2.mem ⋆ LkPersistMem H_persist ⋆ F)) m2 := by
        change (w2.mem ⋆ (cell64 cur o_cur.hdr.toWord ⋆ region (cur + 8#64) (o_cur.cap - 8) ⋆
          LkPersistMem H_persist ⋆ F)) m2 at hmW2
        fperm hmW2
      have ⟨hok_st, hm3⟩ := store_cell64 0#64 hm2_c; refine ⟨hok_st, ?_⟩
      have hm3_reg : (region cur o_cur.cap ⋆ w2.mem ⋆ LkPersistMem H_persist ⋆ F)
          (storeMem m2 i64 cur 0#64) := by
        have h2 : ((region cur 8 ⋆ region (cur + 8#64) (o_cur.cap - 8)) ⋆
            (w2.mem ⋆ LkPersistMem H_persist ⋆ F)) (storeMem m2 i64 cur 0#64) := by
          have h1 := sep_mono (P' := region cur 8) (fun _ => cell64_to_region8) hm3; fperm h1
        rw [region_merge_off (n := o_cur.cap) rfl
          (by have := hcur_cap_ge.1; omega) hcur_cap_ge.2] at h2
        fperm h2
      have hext_cur_none : ext cur = none :=
        lkExtFramed_disj_region (by have := hcur_cap_ge.1; omega) hExtFr
          (by fperm hm3_reg : (region cur o_cur.cap ⋆
            (w2.mem ⋆ LkPersistMem H_persist) ⋆ F) _)
      have hdisj_cur := lkZoneCore_disjoint_of_region (p := cur) (cap := o_cur.cap)
        (F := LkPersistMem H_persist ⋆ F) w2 (by have := hcur_cap_ge.1; omega)
        (by fperm hm3_reg)
      apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val, c0MheapFreeSpec]
      refine ⟨w2.regs, w2.live,
        lkRtMetaMem rt w2.rm ⋆ lkDelStackMem w2.rm Q1 w2.dsRest w2.dsCapBytes ⋆
        lkHeapObjsMem H1 w2.addrs ⋆ lkHeapObjsMem Hq1 Q1 ⋆ LkPersistMem H_persist ⋆ F, ?_⟩
      rw [ite_eq_right hcur_ne]
      refine ⟨o_cur.cap, hlive_cur, by dsimp only [LkZoneCoreData.mem] at hm3_reg; fperm hm3_reg,
        fun regs3 m4 _ hm4 => ?_⟩
      rcases hbranch with ⟨rfl, rfl, hPostH1⟩ | ⟨k, Q1', nxt, o_nxt, rfl, rfl, hHq1_nxt, hnext⟩
      · unfold lkRtMetaMem at hm4
        have hdel0 : BitVec.ofNat 64 w2.rm.delLen = 0#64 := by rw [w2.delLen]; rfl
        rw [hdel0] at hm4
        have hlo_sub :
            BitVec.ofNat 64 w2.rm.liveObjs - 1#64 = BitVec.ofNat 64 (w2.addrs.length + 0) := by
          rw [w2.liveObjs, List.length_nil, BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ 1#64
        sym => fsteps; tactic =>
          rename_i m5 hm5; let rm3 := { w2.rm with liveObjs := w2.addrs.length + 0 }
          have hcore5 := lkZoneCore_erase_extra (rm' := rm3) (extraLive' := ext)
            w2 w2.delLen w2.delLe w2.hMinCap rfl ⟨rfl, rfl⟩
            (fun q c hqc => by
              have hne : q ≠ cur := fun h => by subst h; rw [hext_cur_none] at hqc; cases hqc
              exact ⟨hne, w2.extra q c (by rw [AllocMap.insert_ne _ hne]; exact hqc)⟩)
            hdisj_cur (by
              unfold lkRtMetaMem lkDelStackMem; unfold lkDelStackMem at hm5
              dsimp only [rm3]; rw [← hlo_sub, hdel0]
              fperm hm5 :
              ((MultiHeapInv rt regs3 (AllocMap.erase w2.live cur) ⋆ lkRtMetaMem rt rm3 ⋆
                lkDelStackMem rm3 [] w2.dsRest w2.dsCapBytes ⋆ lkHeapObjsMem H1 w2.addrs ⋆
                lkHeapObjsMem LkHeapMap.empty []) ⋆ (LkPersistMem H_persist ⋆ F)) m5)
          exact hQ H1 m5 hPostH1
            (sep_pure_l.mpr ⟨hdisj1, (by fperm hcore5)⟩)
      · have hcap_pos : 0 < w2.rm.delCap := by
          have := w2.delLen; have := w2.delLe; simp at *; omega
        have ⟨hds_ne, hds_live, hds_le, hds_fit, hds_sum⟩ := w2.capPos hcap_pos
        have hrem_ne0 : BitVec.ofNat 64 w2.rm.delLen ≠ 0#64 := fun hz => by
          have h1 := congrArg BitVec.toNat hz
          rw [w2.delLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp at hds_sum ⊢; omega)] at h1
          simp at h1
        have hrem_sub : BitVec.ofNat 64 w2.rm.delLen - 1#64 = BitVec.ofNat 64 Q1'.length := by
          rw [w2.delLen, List.length_append, List.length_singleton, BitVec.ofNat_add]
          exact BitVec.add_sub_cancel _ 1#64
        have hq1_idx : Q1'.length < ((Q1' ++ [nxt]) ++ w2.dsRest).length := by simp
        have hq1_get : ((Q1' ++ [nxt]) ++ w2.dsRest)[Q1'.length]'hq1_idx = nxt := by
          rw [List.getElem_append_left (by simp : Q1'.length < (Q1' ++ [nxt]).length),
            List.getElem_append_right (Nat.le_refl _)]; simp
        have hmul_q1 : (BitVec.ofNat 64 Q1'.length * 8#64).toNat / 8 = Q1'.length := by
          rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8#64 : BitVec 64).toNat = 8 from rfl,
            Nat.mod_eq_of_lt (by simp at hds_sum; omega),
            Nat.mod_eq_of_lt (by simp at hds_sum; omega),
            Nat.mul_div_cancel _ (by decide)]
        have hlo_sub : BitVec.ofNat 64 w2.rm.liveObjs - 1#64 =
            BitVec.ofNat 64 (w2.addrs.length + Q1'.length + 1) := by
          rw [w2.liveObjs, List.length_append, List.length_singleton,
            show w2.addrs.length + (Q1'.length + 1) + 1 =
              (w2.addrs.length + Q1'.length + 1) + 1 by omega,
            BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ 1#64
        unfold lkRtMetaMem lkDelStackMem at hm4
        rw [ite_eq_right (by omega : w2.rm.delCap ≠ 0)] at hm4
        sym => fsteps_nogrp; tactic =>
          rename_i m5 hm5; rcases hdisj_cur with ⟨hcur_notA, hcur_notQ, hcur_neDS, hcur_notMpz⟩
          have hwf_nxt := w2.objWf nxt o_nxt (Or.inr hHq1_nxt)
          have hnxt_ne_cur : nxt ≠ cur :=
            fun heq => hcur_notQ (heq ▸ List.mem_append_right Q1' List.mem_cons_self)
          have hq1_nd : Q1'.Nodup ∧ nxt ∉ Q1' := by
            have hqnd := w2.qnd; rw [List.nodup_append] at hqnd
            exact ⟨hqnd.1, fun hm => hqnd.2.2 nxt hm nxt List.mem_cons_self rfl⟩
          have hcongrQ := lkHeapObjsMem_congr Q1' fun q hq =>
            (lkHeapMap_erase_ne Hq1 (p := nxt) (q := q)
              (fun heq => by subst heq; exact hq1_nd.2 hq)).symm
          let rm3 :=
            { w2.rm with delLen := Q1'.length, liveObjs := w2.addrs.length + Q1'.length + 1 }
          let w3 : LkZoneCoreData rt H1 Q1' (LkHeapMap.erase Hq1 nxt) 1
              (lkExtraLiveUnion ext nxt o_nxt) 0 :=
            { w2 with
              regs := regs3, live := AllocMap.erase w2.live cur,
              rm := rm3, dsRest := nxt :: w2.dsRest, qnd := hq1_nd.1,
              disjHQ := fun q => by
                by_cases hqn : q = nxt
                · subst hqn; exact Or.inr (lkHeapMap_erase_self _ _)
                · rw [lkHeapMap_erase_ne _ hqn]; exact w2.disjHQ q,
              domQ := fun q => by
                by_cases hqn : q = nxt
                · subst hqn
                  exact ⟨fun ⟨_, h⟩ => by simp [LkHeapMap.erase] at h, fun h => absurd h hq1_nd.2⟩
                · have h0 := w2.domQ q
                  simp only [lkHeapMap_erase_ne _ hqn, List.mem_append,
                    List.mem_singleton, hqn, or_false] at h0 ⊢; exact h0,
              delLen := rfl,
              delLe := by
                have := w2.delLen; have := w2.delLe; dsimp only [rm3]; simp at *; omega,
              liveObjs := rfl, cap0 := fun h0 => by dsimp only [rm3] at h0; omega,
              capPos := fun hpos => ⟨hds_ne,
                (by rw [AllocMap.erase_ne _ (Ne.symm (hcur_neDS hpos))]; exact hds_live),
                hds_le, hds_fit, (by dsimp only [rm3]; simp at hds_sum ⊢; omega)⟩,
              extra := lkExtraLiveUnion_live'
                (fun q c hqc => by
                  have hne : q ≠ cur := fun h => by subst h; rw [hext_cur_none] at hqc; cases hqc
                  rw [AllocMap.erase_ne _ hne]
                  exact w2.extra q c (by rw [AllocMap.insert_ne _ hne]; exact hqc))
                (by rw [AllocMap.erase_ne _ hnxt_ne_cur]; exact hwf_nxt.2.2.2.2.1)
                (fun d l hmb => by
                  have hd_ne : d ≠ cur := fun heq =>
                    hcur_notMpz nxt o_nxt l (Or.inr hHq1_nxt) (heq ▸ hmb)
                  rw [AllocMap.erase_ne _ hd_ne]; exact (hwf_nxt.2.2.2.2.2.2 d l hmb).2.2),
              objWf := fun q o hqo => by
                have hqo' : H1 q = some o ∨ Hq1 q = some o := by
                  rcases hqo with h1 | h2; exact Or.inl h1
                  by_cases hqn : q = nxt; · subst hqn; simp [LkHeapMap.erase] at h2
                  · rw [lkHeapMap_erase_ne _ hqn] at h2; exact Or.inr h2
                have hwf_q := w2.objWf q o hqo'
                have hq_ne : q ≠ cur := fun heq => by
                  subst heq; rcases hqo' with h1 | h2
                  · exact hcur_notA ((w2.domH q).mp ⟨o, h1⟩)
                  · exact hcur_notQ ((w2.domQ q).mp ⟨o, h2⟩)
                refine ⟨hwf_q.1, hwf_q.2.1, hwf_q.2.2.1, hwf_q.2.2.2.1,
                  by rw [AllocMap.erase_ne _ hq_ne]; exact hwf_q.2.2.2.2.1, hwf_q.2.2.2.2.2.1,
                  fun d l hdl => ?_⟩
                have hd_ne : d ≠ cur := fun heq => hcur_notMpz q o l hqo' (heq ▸ hdl)
                have ⟨a, b, hl⟩ := hwf_q.2.2.2.2.2.2 d l hdl
                exact ⟨a, b, by rw [AllocMap.erase_ne _ hd_ne]; exact hl⟩,
              liveDom := fun q => by
                by_cases hqc : q = cur
                · subst hqc; refine ⟨fun ⟨_, h⟩ => by simp [AllocMap.erase] at h, ?_⟩
                  rintro (h1 | h2 | ⟨hpos, h3⟩ | h4 | ⟨r, o, lc, hro, hmb⟩)
                  · exact absurd h1 hcur_notA
                  · exact absurd (List.mem_append_left [nxt] h2) hcur_notQ
                  · exact absurd h3 (hcur_neDS hpos)
                  · rcases (lkExtraLiveUnion_iff' _ _ _ _).mp h4 with ⟨_, he⟩ | rfl | ⟨lc, hmb⟩
                    · rw [hext_cur_none] at he; cases he
                    · exact False.elim (hnxt_ne_cur rfl)
                    · exact False.elim (hcur_notMpz nxt o_nxt lc (Or.inr hHq1_nxt) hmb)
                  · rcases hro with h1 | h2
                    · exact False.elim (hcur_notMpz r o lc (Or.inl h1) hmb)
                    · by_cases hrn : r = nxt; · subst hrn; simp [LkHeapMap.erase] at h2
                      · rw [lkHeapMap_erase_ne _ hrn] at h2
                        exact False.elim (hcur_notMpz r o lc (Or.inr h2) hmb)
                · rw [AllocMap.erase_ne _ hqc, w2.liveDom q, lkExtraLiveUnion_iff']
                  rw [AllocMap.insert_ne _ hqc]
                  dsimp only [rm3]
                  have hpop := lkZone_pop_live_iff (A := Q1' ++ [nxt]) (A' := Q1') (B := w2.addrs)
                    (HA := Hq1) (HB := H1) (x := nxt) (q := q) (ox := o_nxt)
                    (P_ds := (0 < w2.rm.delCap ∧ q = w2.rm.delStack) ∨ (∃ c, ext q = some c))
                    (fun r => by simp [or_comm]) hHq1_nxt
                  rw [lkExtraLiveOfObj_iff] at hpop
                  simp only [false_or] at hpop
                  constructor
                  · intro h
                    have h1 : q ∈ Q1' ++ [nxt] ∨ q ∈ w2.addrs ∨
                        ((0 < w2.rm.delCap ∧ q = w2.rm.delStack) ∨ (∃ c, ext q = some c)) ∨
                        ∃ r o lc, (Hq1 r = some o ∨ H1 r = some o) ∧
                          o.pay.mpzBuf? = some (q, lc) := by
                      rcases h with a | b | c | d | ⟨r, o, lc, hro, hm⟩
                      · exact Or.inr (Or.inl a)
                      · exact Or.inl b
                      · exact Or.inr (Or.inr (Or.inl (Or.inl c)))
                      · exact Or.inr (Or.inr (Or.inl (Or.inr d)))
                      · exact Or.inr (Or.inr (Or.inr ⟨r, o, lc, hro.symm, hm⟩))
                    rcases hpop.mp h1 with a | b | (c | d) | (e | f) | ⟨r, o, lc, hro, hm⟩
                    · exact Or.inr (Or.inl a)
                    · exact Or.inl b
                    · exact Or.inr (Or.inr (Or.inl c))
                    · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl d))))
                    · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl e)))))
                    · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr f)))))
                    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨r, o, lc, hro.symm, hm⟩)))
                  · intro h
                    have h1 : q ∈ Q1' ∨ q ∈ w2.addrs ∨
                        ((0 < w2.rm.delCap ∧ q = w2.rm.delStack) ∨ (∃ c, ext q = some c)) ∨
                        (q = nxt ∨ ∃ lc, o_nxt.pay.mpzBuf? = some (q, lc)) ∨
                        ∃ r o lc, (LkHeapMap.erase Hq1 nxt r = some o ∨ H1 r = some o) ∧
                          o.pay.mpzBuf? = some (q, lc) := by
                      rcases h with a | b | c | (d | e | f) | ⟨r, o, lc, hro, hm⟩
                      · exact Or.inr (Or.inl a)
                      · exact Or.inl b
                      · exact Or.inr (Or.inr (Or.inl (Or.inl c)))
                      · exact Or.inr (Or.inr (Or.inl (Or.inr d)))
                      · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl e))))
                      · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr f))))
                      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨r, o, lc, hro.symm, hm⟩)))
                    rcases hpop.mpr h1 with a | b | (c | d) | ⟨r, o, lc, hro, hm⟩
                    · exact Or.inr (Or.inl a)
                    · exact Or.inl b
                    · exact Or.inr (Or.inr (Or.inl c))
                    · exact Or.inr (Or.inr (Or.inr (Or.inl d)))
                    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨r, o, lc, hro.symm, hm⟩))) }
          have hm_next : ((LkZoneCoreInv rt H1 Q1' (LkHeapMap.erase Hq1 nxt) 1
              (lkExtraLiveUnion ext nxt o_nxt) 0 ⋆ o_nxt.atPtr nxt) ⋆
              (LkPersistMem H_persist ⋆ F)) m5 := by
            have h0 := lkZoneCore_pack w3
              (F := o_nxt.atPtr nxt ⋆ LkPersistMem H_persist ⋆ F) (m := m5) (by
                dsimp only [LkZoneCoreData.mem, w3]; unfold lkRtMetaMem lkDelStackMem
                dsimp only [rm3]
                rw [ite_eq_right (by omega : w2.rm.delCap ≠ 0), ← hlo_sub, ← hrem_sub,
                  show Q1' ++ nxt :: w2.dsRest = (Q1' ++ [nxt]) ++ w2.dsRest by simp]
                rw [lkHeapObjsMem_append_singleton Hq1 Q1' nxt hHq1_nxt, hcongrQ] at hm5
                fperm hm5)
            fperm h0
          have hih := ih (k, nxt, o_nxt, H1, Q1', LkHeapMap.erase Hq1 nxt) m5 (by dsimp only; omega)
            ⟨hwf_nxt.1, hwf_nxt.2.1, hwf_nxt.2.2.2.2.2.1,
             fun d l hdl => ⟨(hwf_nxt.2.2.2.2.2.2 d l hdl).1, (hwf_nxt.2.2.2.2.2.2 d l hdl).2.1⟩,
             hdisj1, hnext⟩ hm_next
          have hidx_eq : ((BitVec.ofNat 64 w2.rm.delLen - 1#64) * 8#64).toNat / 8 = Q1'.length := by
            rw [hrem_sub, hmul_q1]
          have hget' : ((Q1' ++ [nxt]) ++ w2.dsRest)[
              ((BitVec.ofNat 64 w2.rm.delLen - 1#64) * 8#64).toNat / 8]'(by
              rw [hidx_eq]; exact hq1_idx) = nxt := by simp only [hidx_eq]; exact hq1_get
          rw [hget']; exact hih
    · intro J hJ; rcases hrc_cases with hrc1 | ⟨hrc_ne1, hrcM1⟩
      · have hne1 : (eo.hdr.toWord &&& 0xFFFFFFFF#64 != 1#64) = false := by simp [hrc1]
        exact FC.Head.head_wp_cmp_ne rfl rfl
          ⟨fun ht => absurd (ht.symm.trans hne1) (by decide), fun _ => hJ () m rfl⟩
      · have hne1 : (eo.hdr.toWord &&& 0xFFFFFFFF#64 != 1#64) = true := by simp [hrc_ne1]
        have hneM1 : (eo.hdr.toWord &&& 0xFFFFFFFF#64 != 0xFFFFFFFF#64) = false := by simp [hrcM1]
        exact FC.Head.head_wp_cmp_ne rfl rfl
          ⟨fun _ => FC.Head.head_wp_cmp_ne rfl rfl
            ⟨fun ht => absurd (ht.symm.trans hneM1) (by decide), fun _ => hJ () m rfl⟩,
           fun hf => absurd (hne1.symm.trans hf) (by decide)⟩

public section

/-- Unconditional OOM-safe WP proof for compiled `lk_dec.body` over `LkTwoZoneExtInv` with
arbitrary framed `ext : AllocMap` (`LkExtFramed ext F`), ZERO `LkHasDelCap` precondition! -/
theorem lk_dec_ext_uncond_wp (Γ : Env)
    (hDropChildren : Γ.Has "lk_drop_children" lkDropChildrenExtUncondSpec)
    (hDropExt : Γ.Has "lk_drop_children" lkDropChildrenExtSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Qpost X, lkDecExtUncondSpec xs m Qpost X → Func.wp Γ lk_dec.body xs m Qpost X := by
  dsimp [lk_dec]; rintro ⟨rt, p, ⟨⟩⟩ m Qpost X ⟨H_heap, H_persist, ext, F, hExtFr, hm, hcases⟩
  rcases hcases with ⟨po, hPp, hQ⟩ | ⟨hnonfree, hQ⟩ |
    ⟨eo, steps, PostH, hHp, hlast, hdrop, hQ⟩
  · exact lk_dec_ext_wp Γ hDropExt hFree (rt, p, ()) m Qpost X
      ⟨H_heap, H_persist, ext, F, hExtFr, hm, Or.inl ⟨po, hPp, hQ⟩⟩
  · exact lk_dec_ext_wp Γ hDropExt hFree (rt, p, ()) m Qpost X
      ⟨H_heap, H_persist, ext, F, hExtFr, hm,
        Or.inr (Or.inl ⟨hnonfree, fun m' _ hm' => hQ m' hm'⟩)⟩
  · exact lk_dec_ext_uncond_drop_wp Γ hDropChildren hFree rt p eo H_heap H_persist steps PostH
      ext F m Qpost X hExtFr hHp hlast hdrop hm hQ

/-- **Master Unified `lk_dec.body` WP Proof (`lk_dec_ext_core_wp`, `[P0-5]`):**
Discharges BOTH `lkDecCoreSpec` (all existing `Runtime`/`Core`/`SF-2a1` callers) AND
`lkDecExtUncondSpec` (arbitrary `ext : AllocMap` cache buffers with unconditional OOM safety)
on the SINGLE real compiled `lk_dec.body`! -/
theorem lk_dec_ext_core_wp (Γ : Env)
    (hDropCore : Γ.Has "lk_drop_children" lkDropChildrenExtCoreSpec)
    (hDropExt : Γ.Has "lk_drop_children" lkDropChildrenExtSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Qpost X, lkDecExtCoreSpec xs m Qpost X → Func.wp Γ lk_dec.body xs m Qpost X :=
  fun xs m Q X h =>
    h.elim
      (lk_dec_core_wp Γ (fun xs m Q X h' => hDropCore xs m Q X (Or.inl h')) hFree xs m Q X)
      (lk_dec_ext_uncond_wp Γ (fun xs m Q X h' => hDropCore xs m Q X (Or.inr h')) hDropExt hFree
        xs m Q X)

/-! ## 2. `LkTwoZoneExtInv` Operational Primitives & `LkDecOomSafeOnExt` -/

theorem lkTwoZoneExt_to_liveHeapInv {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hcs : ∀ p o, H p = some o → LkObjCsSzWf o) : LkLiveHeapInv rt H m := by
  rcases sep_pure_l.mp hm with ⟨_, hm1⟩
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack (by fperm hm1 :
    (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem LkPersistMap.empty ⋆ F)) m)
  have hCore : ((MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆ lkHeapObjsMem H w.addrs) ⋆
      (lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
       lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆ F)) m := by
    dsimp only [LkZoneCoreData.mem] at hmW; fperm hmW
  refine ⟨lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆ F,
    sep_mono (P' := LkLiveHeapInvCore rt H)
      (fun _ h => ⟨w.regs, w.live, w.rm, w.addrs, w.nd, w.domH,
        fun p o hp =>
          let hw := w.objWf p o (Or.inl hp)
          ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
            hcs p o hp, hw.2.2.2.2.2.2⟩, h⟩) hCore⟩

theorem lkTwoZoneExt_objs_mem {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) :
    ∃ (addrs : List (BitVec 64)) (F0 : Mem 64 → Prop),
      addrs.Nodup ∧ (∀ p, (∃ o, H p = some o) ↔ p ∈ addrs) ∧
      (∀ p o, H p = some o → o.pay.Wf o.hdr o.cap) ∧ (lkHeapObjsMem H addrs ⋆ F0) m := by
  rcases sep_pure_l.mp hm with ⟨_, hm1⟩
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack (by fperm hm1 :
    (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem LkPersistMap.empty ⋆ F)) m)
  exact ⟨w.addrs, MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
    lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
    LkPersistMem LkPersistMap.empty ⋆ F, w.nd, w.domH,
    fun p o hp => (w.objWf p o (Or.inl hp)).2.2.2.2.2.1,
    by dsimp only [LkZoneCoreData.mem] at hmW; fperm hmW⟩

theorem lkTwoZoneExt_heapWf {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) : LkHeapWf H := by
  rcases sep_pure_l.mp hm with ⟨_, hm1⟩
  obtain ⟨w, _⟩ := lkZoneCore_unpack (by fperm hm1 :
    (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem LkPersistMap.empty ⋆ F)) m)
  exact fun p o hp => ⟨(w.objWf p o (Or.inl hp)).1, (w.objWf p o (Or.inl hp)).2.1⟩

theorem lkTwoZoneExt_rc_ne0 {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) :
    ∀ p o, H p = some o → o.hdr.rc ≠ 0#32 := by
  rcases sep_pure_l.mp hm with ⟨_, hm1⟩
  obtain ⟨w, _⟩ := lkZoneCore_unpack (by fperm hm1 :
    (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem LkPersistMap.empty ⋆ F)) m)
  exact fun p o hp => (w.objWf p o (Or.inl hp)).2.2.2.1

theorem lkTwoZoneExt_inc_step {rt o : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []} {X : XPost}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) (hobj : LkLiveObjAt H o)
    (hQ : ∀ m', (LkTwoZoneExtInv rt (H.incAtN o 1) LkPersistMap.empty ext ⋆ F) m' → Q () m') :
    lkIncSpec (o, ()) m Q X := by
  dsimp only [lkIncSpec]
  by_cases hskip : o = 0#64 ∨ isTaggedScalar o = true
  · rw [ite_eq_left hskip]
    have hEq : H.incAtN o 1 = H := by
      unfold LkHeapMap.incAtN; cases ho : H o with
      | none => rfl
      | some eo =>
        have hwf := lkTwoZoneExt_heapWf hm o eo ho
        rcases hskip with rfl | hsc
        · exact absurd rfl hwf.1
        · rw [hwf.2] at hsc; cases hsc
    rw [hEq] at hQ; exact hQ m hm
  · rw [ite_eq_right hskip]
    rcases hobj with h0 | hsc | ⟨eo, ho⟩
    · exact absurd (Or.inl h0) hskip
    · exact absurd (Or.inr hsc) hskip
    · rcases sep_pure_l.mp hm with ⟨hdisj, hm1⟩
      have hrc0 := lkTwoZoneExt_rc_ne0 hm o eo ho
      have hrc1 : (lkIncRcN eo.hdr 1).rc ≠ 0#32 := by
        unfold lkIncRcN; split
        · exact hrc0
        · split
          · split
            · intro hz; have ht := congrArg BitVec.toNat hz
              simp only [BitVec.toNat_ofNat] at ht; omega
            · exact (by decide : lkRcStuckSt ≠ 0#32)
          · split
            · exact hrc0
            · split
              · intro hz; have ht := congrArg BitVec.toNat hz
                simp only [BitVec.toNat_ofNat] at ht; omega
              · exact (by decide : lkRcSticky ≠ 0#32)
      have hf : (lkIncRcN eo.hdr 1).tag = eo.hdr.tag ∧
          (lkIncRcN eo.hdr 1).other = eo.hdr.other := by
        unfold lkIncRcN; split
        · exact ⟨rfl, rfl⟩
        · split
          · split <;> exact ⟨rfl, rfl⟩
          · split
            · exact ⟨rfl, rfl⟩
            · split <;> exact ⟨rfl, rfl⟩
      obtain ⟨G, hmG, hRe⟩ := lkZoneCore_update_hdr (hdr' := lkIncRcN eo.hdr 1) ho hrc1
        hf.1 hf.2
        (by fperm hm1 :
          (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆
            (LkPersistMem LkPersistMap.empty ⋆ F)) m)
      refine ⟨eo.hdr, G, hmG, fun m' hm' => hQ m' ?_⟩
      have hIncEq : H.incAtN o 1 = H.insert o { eo with hdr := lkIncRcN eo.hdr 1 } := by
        simp [LkHeapMap.incAtN, ho]
      rw [hIncEq]
      exact sep_pure_l.mpr ⟨fun q => Or.inr rfl, by have h0 := hRe m' hm'; fperm h0⟩

theorem lkTwoZoneExt_dec_nonfree_step {rt o : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hExtFr : LkExtFramed ext F)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) (hnf : LkDecNonFreeAt H o)
    (hQ : ∀ m', (LkTwoZoneExtInv rt (H.decSharedAt o) LkPersistMap.empty ext ⋆ F) m' →
      Q (0#32, ()) m') :
    lkDecExtCoreSpec (rt, o, ()) m Q X :=
  Or.inr ⟨H, LkPersistMap.empty, ext, F, hExtFr, hm, Or.inr (Or.inl ⟨hnf, hQ⟩)⟩

theorem lkTwoZoneExt_dec_free_step {rt o : BitVec 64} {eo : LkHeapObj} {H : LkHeapMap}
    {steps : Nat} {PostH : LkHeapMap → Prop} {ext : AllocMap} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hExtFr : LkExtFramed ext F)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (ho : H o = some eo) (hlast : lkRcIsLastRef eo.hdr.rc = true)
    (hdrop : LkWorklistDropOomSafe LkPersistMap.empty PostH steps o eo (H.erase o) []
      LkHeapMap.empty)
    (hQ : ∀ H' m', PostH H' → (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      Q (1#32, ()) m') :
    lkDecExtCoreSpec (rt, o, ()) m Q X :=
  Or.inr ⟨H, LkPersistMap.empty, ext, F, hExtFr, hm,
    Or.inr (Or.inr ⟨eo, steps, PostH, ho, hlast, hdrop, hQ⟩)⟩

/-- **Generalized OOM-Safe Decrement Witness over `LkTwoZoneExtInv` (`[P0-1]`, `[P0-5]`):**
Exact `ext`-aware counterpart of `SF-2a1`'s `LkDecOomSafeOn` — covers BOTH non-freeing
(`LkDecNonFreeAt H o`) AND genuinely freeing (`rc = 1`, `LkWorklistDropOomSafe`) pointers while
preserving `LkHeapLeOn S H H'`, `LkHeapTcWf M H'`, and `LkObjCsSzWf`! -/
@[expose] def LkDecOomSafeOnExt (M : Nat) (H : LkHeapMap) (S : BitVec 64 → Prop)
    (o : BitVec 64) : Prop :=
  LkDecNonFreeAt H o ∨
  ∃ (eo : LkHeapObj) (steps : Nat),
    H o = some eo ∧ lkRcIsLastRef eo.hdr.rc = true ∧
    LkWorklistDropOomSafe LkPersistMap.empty
      (fun H' => LkHeapLeOn S H H' ∧ LkHeapTcWf M H' ∧ ∀ p obj, H' p = some obj → LkObjCsSzWf obj)
      steps o eo (H.erase o) [] LkHeapMap.empty

theorem lkDecOomSafeOnExt_of_nonfree {M : Nat} {H : LkHeapMap} {S : BitVec 64 → Prop}
    {o : BitVec 64} (hnf : LkDecNonFreeAt H o) : LkDecOomSafeOnExt M H S o :=
  Or.inl hnf

theorem lkDecOomSafeOnExt_mono_S {M : Nat} {H : LkHeapMap} {S1 S2 : BitVec 64 → Prop}
    {o : BitVec 64} (hsub : ∀ q, S2 q → S1 q) (h : LkDecOomSafeOnExt M H S1 o) :
    LkDecOomSafeOnExt M H S2 o := by
  rcases h with hnf | ⟨eo, steps, ho, hlast, hdrop⟩
  · exact Or.inl hnf
  · refine Or.inr ⟨eo, steps, ho, hlast, ?_⟩
    have monoDrop : ∀ {n p o0 H0 Q0 Hq0} {P1 P2 : LkHeapMap → Prop},
        (∀ H', P1 H' → P2 H') →
        LkWorklistDropOomSafe LkPersistMap.empty P1 n p o0 H0 Q0 Hq0 →
        LkWorklistDropOomSafe LkPersistMap.empty P2 n p o0 H0 Q0 Hq0 := by
      intro n; induction n with
      | zero =>
        intro p o0 H0 Q0 Hq0 P1 P2 himp hd
        exact lkDecChildrenOomPost_mono hd fun H1 Q1 Hq1 ⟨hq, hhq, hp⟩ => ⟨hq, hhq, himp H1 hp⟩
      | succ k ih =>
        intro p o0 H0 Q0 Hq0 P1 P2 himp hd
        exact lkDecChildrenOomPost_mono hd fun H1 Q1 Hq1 hbr =>
          hbr.elim (fun ⟨hq, hhq, hp⟩ => Or.inl ⟨hq, hhq, himp H1 hp⟩)
            (fun ⟨Q1', nxt, on, hq, hnq, hn⟩ => Or.inr ⟨Q1', nxt, on, hq, hnq, ih himp hn⟩)
    exact monoDrop (fun H' ⟨hle, hwf, hcs⟩ => ⟨hle.anti hsub, hwf, hcs⟩) hdrop

private theorem lkHeapLeOn_erase_ne {H : LkHeapMap} {S : BitVec 64 → Prop} {p : BitVec 64}
    (hpNotS : ¬ S p) : LkHeapLeOn S H (H.erase p) := fun q o hSq hq => by
  have hqp : q ≠ p := fun h => hpNotS (h ▸ hSq)
  exact ⟨o, by rw [lkHeapMap_erase_ne _ hqp]; exact hq, rfl, rfl, rfl, rfl⟩

private theorem lkHeapTcWf_erase_unref {M : Nat} {H : LkHeapMap} {p : BitVec 64}
    (hwf : LkHeapTcWf M H) (hunref : ∀ q o, q ≠ p → H q = some o → p ∉ o.pay.children) :
    LkHeapTcWf M (H.erase p) := by
  have hrev : LkHeapMono (H.erase p) H := fun q o hq => by
    by_cases hqp : q = p
    · subst hqp; simp [LkHeapMap.erase] at hq
    · rw [lkHeapMap_erase_ne _ hqp] at hq; exact ⟨o, hq, rfl, rfl, rfl⟩
  refine ⟨fun q o mpA mpS mpD ls lc hq hp => ?_, fun q o hq c hc => ?_,
    fun q e he => hwf.2.2 q e (lkExpr_realizes_mono hrev he)⟩
  · by_cases hqp : q = p
    · subst hqp; simp [LkHeapMap.erase] at hq
    · rw [lkHeapMap_erase_ne _ hqp] at hq; exact hwf.1 q o mpA mpS mpD ls lc hq hp
  · by_cases hqp : q = p
    · subst hqp; simp [LkHeapMap.erase] at hq
    · rw [lkHeapMap_erase_ne _ hqp] at hq
      have hcp : c ≠ p := fun h => hunref q o hqp hq (h ▸ hc)
      rcases hwf.2.1 q o hq c hc with rfl | hsc | ⟨oc, hoc⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hsc)
      · exact Or.inr (Or.inr ⟨oc, by rw [lkHeapMap_erase_ne _ hcp]; exact hoc⟩)

private theorem lkObjCsSzWf_erase {H : LkHeapMap} {p : BitVec 64}
    (hcs : ∀ q o, H q = some o → LkObjCsSzWf o) :
    ∀ q o, (H.erase p) q = some o → LkObjCsSzWf o := fun q o hq => by
  by_cases hqp : q = p
  · subst hqp; simp [LkHeapMap.erase] at hq
  · rw [lkHeapMap_erase_ne _ hqp] at hq; exact hcs q o hq

private theorem lkObjCsSzWf_decSharedAt {H : LkHeapMap}
    (hcs : ∀ q o, H q = some o → LkObjCsSzWf o) (c : BitVec 64) :
    ∀ q o, (H.decSharedAt c) q = some o → LkObjCsSzWf o := fun q o hq => by
  unfold LkHeapMap.decSharedAt at hq
  cases hc : H c with
  | none => rw [hc] at hq; exact hcs q o hq
  | some oc =>
    rw [hc] at hq
    by_cases hqc : q = c
    · subst hqc; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
      have hcsEq : (lkDecRc1 oc.hdr).csSz = oc.hdr.csSz := by
        unfold lkDecRc1; split; · rfl
        · split <;> rfl
      intro objs sc hp; simpa [hcsEq] using hcs q oc hc objs sc hp
    · simp only [LkHeapMap.insert, hqc, ↓reduceIte] at hq; exact hcs q o hq

private theorem lkDecChildOomPost_nonfree {M : Nat} {H : LkHeapMap} {S : BitVec 64 → Prop}
    {c : BitVec 64} (hwf : LkHeapTcWf M H) (hcs : ∀ q o, H q = some o → LkObjCsSzWf o)
    (hnf : LkDecNonFreeAt H c) :
    LkDecChildOomPost H LkHeapMap.empty LkPersistMap.empty [] c
      (fun H' Q' Hq' => Q' = [] ∧ Hq' = LkHeapMap.empty ∧ LkHeapLeOn S H H' ∧
        LkHeapTcWf M H' ∧ ∀ q o, H' q = some o → LkObjCsSzWf o) := by
  unfold LkDecChildOomPost
  by_cases hskip : c = 0#64 ∨ isTaggedScalar c = true
  · rw [ite_eq_left hskip]; exact ⟨rfl, rfl, LkHeapLeOn.refl S H, hwf, hcs⟩
  · rw [ite_eq_right hskip]; dsimp only [LkPersistMap.empty]
    rcases hnf with h0 | hsc | ⟨oc, hoc, hnl⟩
    · exact absurd (Or.inl h0) hskip
    · exact absurd (Or.inr hsc) hskip
    · rw [hoc]; dsimp only; rw [ite_eq_right (by rw [hnl]; decide)]
      refine ⟨rfl, rfl, ?_, lkHeapTcWf_decSharedAt hwf c, lkObjCsSzWf_decSharedAt hcs c⟩
      exact (lkHeapLe_of_decSharedAt H c).to_on

/-- Fresh `rc = 1` 0-child object (e.g. `LkString`) is `LkDecOomSafeOnExt` for any `S` omitting `o`.
-/
theorem lkDecOomSafeOnExt_fresh_0child {M : Nat} {H : LkHeapMap} {S : BitVec 64 → Prop}
    {o : BitVec 64} {eo : LkHeapObj}
    (hwf : LkHeapTcWf M H) (hcs : ∀ p obj, H p = some obj → LkObjCsSzWf obj)
    (ho : H o = some eo) (hlast : lkRcIsLastRef eo.hdr.rc = true)
    (hch : eo.pay.children = []) (hoNotS : ¬ S o)
    (hunref : ∀ q obj, q ≠ o → H q = some obj → o ∉ obj.pay.children) :
    LkDecOomSafeOnExt M H S o := by
  refine Or.inr ⟨eo, 0, ho, hlast, ?_⟩
  simp only [LkWorklistDropOomSafe, hch, LkDecChildrenOomPost]
  exact ⟨trivial, trivial, lkHeapLeOn_erase_ne hoNotS, lkHeapTcWf_erase_unref hwf hunref,
    lkObjCsSzWf_erase hcs⟩

/-- Fresh `rc = 1` 1-child ctor (`c ≠ o`, `LkDecNonFreeAt H c`) is `LkDecOomSafeOnExt`. -/
theorem lkDecOomSafeOnExt_fresh_1child {M : Nat} {H : LkHeapMap} {S : BitVec 64 → Prop}
    {o c : BitVec 64} {eo : LkHeapObj} {sc : List UInt8}
    (hwf : LkHeapTcWf M H) (hcs : ∀ p obj, H p = some obj → LkObjCsSzWf obj)
    (ho : H o = some eo) (hlast : lkRcIsLastRef eo.hdr.rc = true)
    (hpay : eo.pay = .ctor [c] sc) (hcNe : c ≠ o) (hnf : LkDecNonFreeAt H c) (hoNotS : ¬ S o)
    (hunref : ∀ q obj, q ≠ o → H q = some obj → o ∉ obj.pay.children) :
    LkDecOomSafeOnExt M H S o := by
  refine Or.inr ⟨eo, 0, ho, hlast, ?_⟩
  simp only [LkWorklistDropOomSafe, hpay, LkObjPayload.children, LkDecChildrenOomPost]
  have hnf1 : LkDecNonFreeAt (H.erase o) c := by
    rcases hnf with rfl | hsc | ⟨oc, hoc, hnl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hsc)
    · exact Or.inr (Or.inr ⟨oc, by rw [lkHeapMap_erase_ne _ hcNe]; exact hoc, hnl⟩)
  exact lkDecChildOomPost_mono
    (lkDecChildOomPost_nonfree (S := S) (lkHeapTcWf_erase_unref hwf hunref) (lkObjCsSzWf_erase hcs)
      hnf1)
    fun H1 Q1 Hq1 ⟨hq, hhq, hle1, hwf1, hcs1⟩ =>
      ⟨hq, hhq, (lkHeapLeOn_erase_ne hoNotS).trans hle1, hwf1, hcs1⟩

/-- Fresh `rc = 1` 2-child ctor (`c1 ≠ o`, `c2 ≠ o`, both non-freeing in `H` — note `c1 ≠ c2`
or `c1 = c2` if `c1` stays non-freeing after 1 dec!) is `LkDecOomSafeOnExt`. -/
theorem lkDecOomSafeOnExt_fresh_2child {M : Nat} {H : LkHeapMap} {S : BitVec 64 → Prop}
    {o c1 c2 : BitVec 64} {eo : LkHeapObj} {sc : List UInt8}
    (hwfH : LkHeapWf H) (hwf : LkHeapTcWf M H)
    (hcs : ∀ p obj, H p = some obj → LkObjCsSzWf obj)
    (ho : H o = some eo) (hlast : lkRcIsLastRef eo.hdr.rc = true)
    (hpay : eo.pay = .ctor [c1, c2] sc) (hc1Ne : c1 ≠ o) (hc2Ne : c2 ≠ o)
    (hnf1 : LkDecNonFreeAt H c1) (hnf2 : LkDecNonFreeAt (H.decSharedAt c1) c2) (hoNotS : ¬ S o)
    (hunref : ∀ q obj, q ≠ o → H q = some obj → o ∉ obj.pay.children) :
    LkDecOomSafeOnExt M H S o := by
  refine Or.inr ⟨eo, 0, ho, hlast, ?_⟩
  simp only [LkWorklistDropOomSafe, hpay, LkObjPayload.children, LkDecChildrenOomPost]
  have hnf1' : LkDecNonFreeAt (H.erase o) c1 := by
    rcases hnf1 with rfl | hsc | ⟨oc, hoc, hnl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hsc)
    · exact Or.inr (Or.inr ⟨oc, by rw [lkHeapMap_erase_ne _ hc1Ne]; exact hoc, hnl⟩)
  have hdecComm : (H.erase o).decSharedAt c1 = (H.decSharedAt c1).erase o := by
    funext q; unfold LkHeapMap.decSharedAt
    rw [lkHeapMap_erase_ne _ hc1Ne]
    cases hc : H c1 with
    | none => rfl
    | some oc =>
      dsimp only
      by_cases hqo : q = o
      · subst hqo; rw [lkHeapMap_insert_ne _ (Ne.symm hc1Ne), lkHeapMap_erase_self,
          lkHeapMap_erase_self]
      · by_cases hqc : q = c1
        · subst hqc; simp [LkHeapMap.insert, lkHeapMap_erase_ne _ hqo]
        · simp [LkHeapMap.insert, hqc, lkHeapMap_erase_ne _ hqo]
  have hnf2' : LkDecNonFreeAt ((H.erase o).decSharedAt c1) c2 := by
    rw [hdecComm]
    rcases hnf2 with rfl | hsc | ⟨oc, hoc, hnl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hsc)
    · exact Or.inr (Or.inr ⟨oc, by rw [lkHeapMap_erase_ne _ hc2Ne]; exact hoc, hnl⟩)
  have hErDec : ∀ H1 Q1 Hq1,
      Q1 = [] → Hq1 = LkHeapMap.empty → H1 = (H.erase o).decSharedAt c1 →
      LkHeapLeOn S (H.erase o) H1 → LkHeapTcWf M H1 →
      (∀ q obj, H1 q = some obj → LkObjCsSzWf obj) →
      LkDecChildOomPost H1 Hq1 LkPersistMap.empty Q1 c2
        (fun H2 Q2 Hq2 => Q2 = [] ∧ Hq2 = LkHeapMap.empty ∧ LkHeapLeOn S H H2 ∧
          LkHeapTcWf M H2 ∧ ∀ q obj, H2 q = some obj → LkObjCsSzWf obj) := by
    rintro _ _ _ rfl rfl rfl hle1 hwf1 hcs1
    exact lkDecChildOomPost_mono (lkDecChildOomPost_nonfree (S := S) hwf1 hcs1 hnf2')
      fun H2 Q2 Hq2 ⟨hq2, hhq2, hle2, hwf2, hcs2⟩ =>
        ⟨hq2, hhq2, ((lkHeapLeOn_erase_ne hoNotS).trans hle1).trans hle2, hwf2, hcs2⟩
  unfold LkDecChildOomPost
  by_cases hskip : c1 = 0#64 ∨ isTaggedScalar c1 = true
  · rw [ite_eq_left hskip]
    have hEq : (H.erase o).decSharedAt c1 = H.erase o := by
      unfold LkHeapMap.decSharedAt; cases hc : (H.erase o) c1 with
      | none => rfl
      | some oc =>
        rw [lkHeapMap_erase_ne _ hc1Ne] at hc
        rcases hskip with rfl | hsc
        · exact absurd rfl (hwfH 0#64 oc hc).1
        · rw [(hwfH c1 oc hc).2] at hsc; cases hsc
    exact hErDec (H.erase o) [] LkHeapMap.empty rfl rfl hEq.symm (LkHeapLeOn.refl S _)
      (lkHeapTcWf_erase_unref hwf hunref) (lkObjCsSzWf_erase hcs)
  · rw [ite_eq_right hskip]; dsimp only [LkPersistMap.empty]
    rcases hnf1' with h0 | hsc | ⟨oc, hoc, hnl⟩
    · exact absurd (Or.inl h0) hskip
    · exact absurd (Or.inr hsc) hskip
    · rw [hoc]; dsimp only; rw [ite_eq_right (by rw [hnl]; decide)]
      exact hErDec ((H.erase o).decSharedAt c1) [] LkHeapMap.empty rfl rfl rfl
        (lkHeapLe_of_decSharedAt _ c1).to_on
        (lkHeapTcWf_decSharedAt (lkHeapTcWf_erase_unref hwf hunref) c1)
        (lkObjCsSzWf_decSharedAt (lkObjCsSzWf_erase hcs) c1)

/-- Unified `lk_dec` OOM step over `LkTwoZoneExtInv`: discharges `lkDecExtCoreSpec` from
`LkDecOomSafeOnExt M H S o`, preserving `LkHeapLeOn S H H'`, `LkHeapTcWf M H'`, `LkObjCsSzWf`,
and `LkTwoZoneExtInv rt H' LkPersistMap.empty ext`! -/
theorem lkTwoZoneExt_dec_oom_step {M : Nat} {rt o : BitVec 64} {H : LkHeapMap}
    {S : BitVec 64 → Prop} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost}
    (hExtFr : LkExtFramed ext F)
    (hwf : LkHeapTcWf M H) (hcs : ∀ p obj, H p = some obj → LkObjCsSzWf obj)
    (hOom : LkDecOomSafeOnExt M H S o)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapLeOn S H H' → LkHeapTcWf M H' →
      (∀ p obj, H' p = some obj → LkObjCsSzWf obj) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m') :
    lkDecExtCoreSpec (rt, o, ()) m Q X := by
  rcases hOom with hnf | ⟨eo, steps, ho, hlast, hdrop⟩
  · exact lkTwoZoneExt_dec_nonfree_step hExtFr hm hnf fun m' hm' =>
      hQ 0#32 (H.decSharedAt o) m' (lkHeapLe_of_decSharedAt H o).to_on
        (lkHeapTcWf_decSharedAt hwf o) (lkObjCsSzWf_decSharedAt hcs o) hm'
  · exact lkTwoZoneExt_dec_free_step hExtFr hm ho hlast hdrop fun H' m' ⟨hle', hwf', hcs'⟩ hm' =>
      hQ 1#32 H' m' hle' hwf' hcs' hm'

/-- Unpack `MultiHeapInv` and `lkRtMetaMem` out of `LkTwoZoneExtInv` for `c0_mheap_*` or
allocating `Core` specs, with exact repack continuation! -/
theorem lkTwoZoneExt_unpack_mh {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) :
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
      (∀ q c, ext q = some c → live q = some c) ∧
      (∀ regs' m', SameRegionsGeom regs regs' →
        (MultiHeapInv rt regs' live ⋆ lkRtMetaMem rt rm ⋆ R) m' →
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m') ∧
      (∀ p cap regs' m' (hdr : LeanObjHdr) (pay : LkObjPayload),
        SameRegionsGeom regs regs' →
        p ≠ 0#64 → p.toNat % 16 = 0 → isTaggedScalar p = false →
        hdr.rc ≠ 0#32 → live p = none → pay.Wf hdr cap → pay.mpzBuf? = none →
        (MultiHeapInv rt regs' (live.insert p cap) ⋆
         lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
         LeanObjHdr.bytesRep.atPtr p hdr ⋆ pay.atPtr p cap ⋆ R) m' →
        H p = none ∧
        (LkTwoZoneExtInv rt (H.insert p { hdr := hdr, cap := cap, pay := pay })
          LkPersistMap.empty ext ⋆ F) m') := by
  rcases sep_pure_l.mp hm with ⟨_, hm1⟩
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack (by fperm hm1 :
    (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem LkPersistMap.empty ⋆ F)) m)
  let R : Mem 64 → Prop :=
    lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H w.addrs ⋆
    lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆ F
  refine ⟨w.regs, w.live, w.rm, R,
    by dsimp only [LkZoneCoreData.mem] at hmW; dsimp only [R]; fperm hmW,
    w.extra, ?_, ?_⟩
  · intro regs' m' hgeom hm'
    let w' : LkZoneCoreData rt H [] LkHeapMap.empty 0 ext 0 := { w with regs := regs' }
    have hcore := lkZoneCore_pack w' (F := LkPersistMem LkPersistMap.empty ⋆ F)
      (by dsimp only [LkZoneCoreData.mem, w', R] at hm' ⊢; fperm hm')
    exact sep_pure_l.mpr ⟨fun _ => Or.inr rfl, (by fperm hcore)⟩
  · intro p cap regs' m' hdr pay hgeom hp0 hpAl hpNs hrc0 hnone hwfP hnoMpz hm'
    have hHpNone : H p = none := by
      cases h : H p with
      | none => rfl
      | some o => rw [(w.objWf p o (Or.inl h)).2.2.2.2.1] at hnone; cases hnone
    have hpNotA : p ∉ w.addrs := fun h => by
      obtain ⟨_, ho⟩ := (w.domH p).mpr h; rw [hHpNone] at ho; cases ho
    have hlt64 : w.addrs.length + 1 < 2 ^ 64 := by
      have hmap_nd : (w.addrs.map BitVec.toNat).Nodup := by
        have aux : ∀ l : List (BitVec 64), l.Nodup → (l.map BitVec.toNat).Nodup := fun l => by
          induction l with
          | nil => intro _; exact List.nodup_nil
          | cons x xs ih =>
            intro hnd; rcases List.nodup_cons.mp hnd with ⟨hx, hnd'⟩
            refine List.nodup_cons.mpr ⟨fun h => ?_, ih hnd'⟩
            obtain ⟨y, hy, hxy⟩ := List.mem_map.mp h
            exact hx (BitVec.eq_of_toNat_eq hxy.symm ▸ hy)
        exact aux w.addrs w.nd
      have h0_not : 0 ∉ w.addrs.map BitVec.toNat := by
        intro h; obtain ⟨q, hq, hq0⟩ := List.mem_map.mp h
        obtain ⟨oq, hoq⟩ := (w.domH q).mpr hq
        exact (w.objWf q oq (Or.inl hoq)).1 (BitVec.eq_of_toNat_eq hq0)
      have h1_not : 1 ∉ w.addrs.map BitVec.toNat := by
        intro h; obtain ⟨q, hq, hq1⟩ := List.mem_map.mp h
        obtain ⟨oq, hoq⟩ := (w.domH q).mpr hq
        have hqEq : q = 1#64 := BitVec.eq_of_toNat_eq hq1
        have hsc := (w.objWf q oq (Or.inl hoq)).2.1
        rw [hqEq] at hsc; exact absurd hsc (by decide)
      have hnd2 : (0 :: 1 :: w.addrs.map BitVec.toNat).Nodup :=
        List.nodup_cons.mpr ⟨by simp [h0_not], List.nodup_cons.mpr ⟨h1_not, hmap_nd⟩⟩
      have hle2 := nodup_lt_len (2 ^ 64) (0 :: 1 :: w.addrs.map BitVec.toNat) hnd2 (fun x hx => by
        simp only [List.mem_cons, List.mem_map] at hx
        rcases hx with rfl | rfl | ⟨q, _, rfl⟩
        · decide
        · decide
        · exact q.isLt)
      simp at hle2; omega
    have hrmEq : (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat = (p :: w.addrs).length + 0 := by
      rw [w.liveObjs]; simp only [List.length_nil, Nat.add_zero, List.length_cons]
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    let eo : LkHeapObj := { hdr := hdr, cap := cap, pay := pay }
    let rm' : LkRtMeta := { w.rm with liveObjs := (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat }
    let w' : LkZoneCoreData rt (H.insert p eo) [] LkHeapMap.empty 0 ext 0 :=
      { w with
        regs := regs', live := w.live.insert p cap, rm := rm', addrs := p :: w.addrs,
        nd := List.nodup_cons.mpr ⟨hpNotA, w.nd⟩, disjHQ := fun _ => Or.inr rfl,
        domH := fun q => by
          by_cases hqp : q = p
          · subst hqp; simp [LkHeapMap.insert]
          · simp [LkHeapMap.insert, hqp, w.domH q],
        liveObjs := by dsimp only [rm']; rw [hrmEq]; simp,
        cap0 := w.cap0,
        capPos := fun hpos =>
          let ⟨h1, h2, h3, h4, h5⟩ := w.capPos hpos
          ⟨h1, by
            have hne : w.rm.delStack ≠ p := fun h => by rw [h, hnone] at h2; cases h2
            rw [AllocMap.insert_ne _ hne]; exact h2, h3, h4, h5⟩,
        extra := fun q c hqc => by
          have hql := w.extra q c hqc
          have hne : q ≠ p := fun h => by rw [h, hnone] at hql; cases hql
          rw [AllocMap.insert_ne _ hne]; exact hql,
        objWf := fun q o hqo => by
          rcases hqo with h1 | h2
          · by_cases hqp : q = p
            · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at h1
              subst h1
              exact ⟨hp0, hpNs, hpAl, hrc0, AllocMap.insert_self _ _ _, hwfP,
                fun _ _ hm => by rw [hnoMpz] at hm; cases hm⟩
            · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at h1
              have hw := w.objWf q o (Or.inl h1)
              refine ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1,
                by rw [AllocMap.insert_ne _ hqp]; exact hw.2.2.2.2.1, hw.2.2.2.2.2.1,
                fun d l hdl => ?_⟩
              have ⟨a, b, hl⟩ := hw.2.2.2.2.2.2 d l hdl
              have hdne : d ≠ p := fun h => by rw [h, hnone] at hl; cases hl
              exact ⟨a, b, by rw [AllocMap.insert_ne _ hdne]; exact hl⟩
          · exact False.elim (by cases h2)
        liveDom := fun q => by
          by_cases hqp : q = p
          · subst hqp; simp [AllocMap.insert_self]
          · rw [AllocMap.insert_ne _ hqp, w.liveDom q]
            simp only [List.mem_cons, hqp, false_or, List.not_mem_nil]
            constructor
            · rintro (h1 | h3 | h4 | ⟨r, o, lc, hro, hmb⟩)
              · exact Or.inl h1
              · exact Or.inr (Or.inl h3)
              · exact Or.inr (Or.inr (Or.inl h4))
              · rcases hro with h1 | h2
                · have hrne : r ≠ p := fun h => by rw [h, hHpNone] at h1; cases h1
                  exact Or.inr (Or.inr (Or.inr
                    ⟨r, o, lc, Or.inl (by rw [lkHeapMap_insert_ne _ hrne]; exact h1), hmb⟩))
                · cases h2
            · rintro (h1 | h3 | h4 | ⟨r, o, lc, hro, hmb⟩)
              · exact Or.inl h1
              · exact Or.inr (Or.inl h3)
              · exact Or.inr (Or.inr (Or.inl h4))
              · rcases hro with h1 | h2
                · by_cases hrp : r = p
                  · subst hrp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at h1
                    subst h1; dsimp only [eo] at hmb; rw [hnoMpz] at hmb; cases hmb
                  · rw [lkHeapMap_insert_ne _ hrp] at h1
                    exact Or.inr (Or.inr (Or.inr ⟨r, o, lc, Or.inl h1, hmb⟩))
                · cases h2 }
    have hcongr := lkHeapObjsMem_congr w.addrs fun q hq => by
      have hne : q ≠ p := fun h => hpNotA (h ▸ hq)
      exact (lkHeapMap_insert_ne H hne eo).symm
    have hcore := lkZoneCore_pack (m := m') w' (F := LkPersistMem LkPersistMap.empty ⋆ F) (by
      dsimp only [LkZoneCoreData.mem, w']
      have hdsEq : lkDelStackMem rm' [] w.dsRest w.dsCapBytes =
          lkDelStackMem w.rm [] w.dsRest w.dsCapBytes := rfl
      have hcons : lkHeapObjsMem (H.insert p eo) (p :: w.addrs) =
          (eo.atPtr p ⋆ lkHeapObjsMem H w.addrs) := by
        simp only [lkHeapObjsMem, lkHeapMap_insert_self, ← hcongr]
      rw [hdsEq, hcons]; dsimp only [LkHeapObj.atPtr, eo, rm', R] at hm' ⊢; fperm hm')
    exact ⟨hHpNone, sep_pure_l.mpr ⟨fun _ => Or.inr rfl, (by fperm hcore)⟩⟩

/-- Extend `ext` inside `LkTwoZoneExtInv` with a freshly `c0_mheap_malloc`'d buffer, or shrink `ext`
on `c0_mheap_free`! -/
theorem lkTwoZoneExt_malloc_buf {rt sz : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ p m',
      ((p = 0#64 ∧ (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m') ∨
       (∃ cap, p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ sz.toNat ≤ cap ∧ cap = allocCap sz.toNat ∧
         16 ≤ cap ∧ cap % 16 = 0 ∧ p.toNat + cap < 2 ^ 64 ∧ ext p = none ∧ H p = none ∧
         (LkTwoZoneExtInv rt H LkPersistMap.empty (ext.insert p cap) ⋆ region p cap ⋆ F) m')) →
      Q (p, ()) m') :
    c0MheapMallocSpec (rt, sz, ()) m Q X := by
  rcases sep_pure_l.mp hm with ⟨_, hm1⟩
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack (by fperm hm1 :
    (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem LkPersistMap.empty ⋆ F)) m)
  dsimp only [c0MheapMallocSpec]
  refine ⟨w.regs, w.live, lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
    LkPersistMem LkPersistMap.empty ⋆ F,
    by dsimp only [LkZoneCoreData.mem] at hmW; fperm hmW, fun p m' hres => ?_⟩
  rcases hres with ⟨rfl, _, hm'⟩ |
    ⟨regs', cap, hgeom, hp0, hpAl, hszLe, hcapAc, h16, hcapAl, hfit, hnone, hm'⟩
  · exact hQ 0#64 m' (Or.inl ⟨rfl, sep_pure_l.mpr ⟨fun _ => Or.inr rfl, by
      have h0 := lkZoneCore_pack w (F := LkPersistMem LkPersistMap.empty ⋆ F)
        (by dsimp only [LkZoneCoreData.mem]; fperm hm')
      fperm h0⟩⟩)
  · have hExtNone : ext p = none := by
      cases h : ext p with
      | none => rfl
      | some c => rw [w.extra p c h] at hnone; cases hnone
    have hHNone : H p = none := by
      cases h : H p with
      | none => rfl
      | some o => rw [(w.objWf p o (Or.inl h)).2.2.2.2.1] at hnone; cases hnone
    let w' : LkZoneCoreData rt H [] LkHeapMap.empty 0 (ext.insert p cap) 0 :=
      { w with
        regs := regs', live := w.live.insert p cap,
        capPos := fun hpos =>
          let ⟨h1, h2, h3, h4, h5⟩ := w.capPos hpos
          ⟨h1, by
            have hne : w.rm.delStack ≠ p := fun h => by rw [h, hnone] at h2; cases h2
            rw [AllocMap.insert_ne _ hne]; exact h2, h3, h4, h5⟩,
        extra := fun q c hqc => by
          by_cases hqp : q = p
          · subst hqp; rw [AllocMap.insert_self] at hqc; cases hqc; exact AllocMap.insert_self _ _ _
          · rw [AllocMap.insert_ne _ hqp] at hqc ⊢; exact w.extra q c hqc,
        objWf := fun q o hqo => by
          have hw := w.objWf q o hqo
          have hqp : q ≠ p := fun h => by rw [h, hnone] at hw; cases hw.2.2.2.2.1
          refine ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1,
            by rw [AllocMap.insert_ne _ hqp]; exact hw.2.2.2.2.1, hw.2.2.2.2.2.1,
            fun d l hdl => ?_⟩
          have ⟨a, b, hl⟩ := hw.2.2.2.2.2.2 d l hdl
          have hdne : d ≠ p := fun h => by rw [h, hnone] at hl; cases hl
          exact ⟨a, b, by rw [AllocMap.insert_ne _ hdne]; exact hl⟩,
        liveDom := fun q => by
          by_cases hqp : q = p
          · subst hqp; simp [AllocMap.insert_self]
          · rw [AllocMap.insert_ne _ hqp, AllocMap.insert_ne _ hqp]; exact w.liveDom q }
    have hcore := lkZoneCore_pack w' (F := region p cap ⋆ LkPersistMem LkPersistMap.empty ⋆ F)
      (by dsimp only [LkZoneCoreData.mem, w']; fperm hm')
    exact hQ p m' (Or.inr ⟨cap, hp0, hpAl, hszLe, hcapAc, h16, hcapAl, hfit, hExtNone, hHNone,
      by
        have h0 : ((LkZoneCoreInv rt H [] LkHeapMap.empty 0 (ext.insert p cap) 0 ⋆
            LkPersistMem LkPersistMap.empty) ⋆ (region p cap ⋆ F)) m' := by fperm hcore
        have h1 : (LkTwoZoneExtInv rt H LkPersistMap.empty (ext.insert p cap) ⋆
            (region p cap ⋆ F)) m' := sep_pure_l.mpr ⟨fun _ => Or.inr rfl, h0⟩
        fperm h1⟩)

/-- Free a non-null buffer `p` tracked in `ext` (`ext p = some cap`) out of `LkTwoZoneExtInv`. -/
theorem lkTwoZoneExt_free_buf {rt p : BitVec 64} {cap : Nat} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []} {X : XPost}
    (hp0 : p ≠ 0#64) (hcapPos : 0 < cap) (hext : ext p = some cap)
    (hExtFr : LkExtFramed (ext.erase p) F)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ region p cap ⋆ F) m)
    (hQ : ∀ m', (LkTwoZoneExtInv rt H LkPersistMap.empty (ext.erase p) ⋆ F) m' → Q () m') :
    c0MheapFreeSpec (rt, p, ()) m Q X := by
  rcases sep_pure_l.mp (by fperm hm :
    (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ (region p cap ⋆ F)) m) with ⟨_, hm1⟩
  have hextEq : ext = (ext.erase p).insert p cap := by
    funext q; by_cases hqp : q = p
    · subst hqp; simp [AllocMap.insert, hext]
    · simp [AllocMap.insert, AllocMap.erase, hqp]
  rw [hextEq] at hm1
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack (by fperm hm1 :
    (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ((ext.erase p).insert p cap) 0 ⋆
      (LkPersistMem LkPersistMap.empty ⋆ region p cap ⋆ F)) m)
  have hlive_p : w.live p = some cap := w.extra p cap (AllocMap.insert_self _ _ _)
  have hdisj := lkZoneCore_disjoint_of_region (p := p) (cap := cap)
    (F := LkPersistMem LkPersistMap.empty ⋆ F) w hcapPos (by fperm hmW)
  dsimp only [c0MheapFreeSpec]
  refine ⟨w.regs, w.live, lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
    LkPersistMem LkPersistMap.empty ⋆ F, ?_⟩
  rw [ite_eq_right hp0]
  refine ⟨cap, hlive_p, by dsimp only [LkZoneCoreData.mem] at hmW; fperm hmW,
    fun regs' m' _ hm' => hQ m' ?_⟩
  have hcore := lkZoneCore_erase_extra (rm' := w.rm) (extraLive' := ext.erase p)
    w w.delLen w.delLe w.hMinCap w.liveObjs ⟨rfl, rfl⟩
    (fun q c hqc => by
      by_cases hqp : q = p
      · subst hqp; simp [AllocMap.erase] at hqc
      · exact ⟨hqp, w.extra q c (by rw [AllocMap.insert_ne _ hqp]; exact hqc)⟩)
    hdisj (by fperm hm')
  exact sep_pure_l.mpr ⟨fun _ => Or.inr rfl, (by fperm hcore)⟩

end

/-! ## 3. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 lkDropChildrenExtUncondSpec
#assert_std3 lkDropChildrenExtCoreSpec
#assert_std3 lkDecExtUncondSpec
#assert_std3 lkDecExtCoreSpec
#assert_std3 lkDecExtUncondSpec_mono
#assert_std3 lkDecExtCoreSpec_mono
#assert_std3 lk_drop_children_ext_uncond_wp
#assert_std3 lk_drop_children_ext_core_wp
#assert_std3 lk_dec_ext_uncond_wp
#assert_std3 lk_dec_ext_core_wp
#assert_std3 lkTwoZoneExt_to_liveHeapInv
#assert_std3 lkTwoZoneExt_objs_mem
#assert_std3 lkTwoZoneExt_heapWf
#assert_std3 lkTwoZoneExt_rc_ne0
#assert_std3 lkTwoZoneExt_inc_step
#assert_std3 lkTwoZoneExt_dec_nonfree_step
#assert_std3 lkTwoZoneExt_dec_free_step
#assert_std3 LkDecOomSafeOnExt
#assert_std3 lkDecOomSafeOnExt_of_nonfree
#assert_std3 lkDecOomSafeOnExt_mono_S
#assert_std3 lkDecOomSafeOnExt_fresh_0child
#assert_std3 lkDecOomSafeOnExt_fresh_1child
#assert_std3 lkDecOomSafeOnExt_fresh_2child
#assert_std3 lkTwoZoneExt_dec_oom_step
#assert_std3 lkTwoZoneExt_unpack_mh
#assert_std3 lkTwoZoneExt_malloc_buf
#assert_std3 lkTwoZoneExt_free_buf

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
