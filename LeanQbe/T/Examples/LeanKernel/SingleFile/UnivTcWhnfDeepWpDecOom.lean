/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2Base
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Unconditional OOM-Safe `LkTwoZoneExtInv` `lk_dec` & Sharp `LkExprMemDet`
(`SingleFile/UnivTcWhnfDeepWpDecOom`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, `#assert_std3` on 100% of public declarations) companion shard providing:

1. **Unconditional OOM-Safe `lk_drop_children` & `lk_dec` over `LkTwoZoneExtInv` (`[R2-P0-3]`):**
   - `lkDropChildrenExtUncondSpec` & `lk_drop_children_ext_uncond_wp` (all 11 upstream `lean.h`
     payload tags, arbitrary framed `ext : AllocMap`, ZERO `minCap` requirement).
   - `lkDecExtUncondSpec` & `lk_dec_ext_uncond_wp` (persistent no-op, non-free decrement, and
     iterative `LkWorklistDropOomSafe` recursive drop handling dynamic `del_stack` growth and
     `LK_RC_STUCK_ST` sticky-freeze OOM fallback with **ZERO `LkHasDelCap` precondition**!).
2. **Sharp `LkNoNonMissingSyntaxMData → Core.LkExprMemDet` (`[R2-P1-1]`):**
   - `LkNoNonMissingSyntaxMData` and `lkExprMemDet_of_no_nonmissing_syntax` covering all 12 `LkExpr`
     constructors (matching `SF-2a1` `UnivTcCicRuntimeWpBase.lean`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpDecOom

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2Base
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcWhnfDeepWpDecOom leaked arch imports: {arch.toList}"

public section

/-! ## 1. Unconditional OOM-Safe `LkTwoZoneExtInv` Specs (`0` `LkHasDelCap` Precondition) -/

/-- Unconditional OOM-safe `lk_drop_children` spec over `LkTwoZoneExtInv` with framed external
allocations `ext` and ZERO `minCap` requirement across all 11 upstream `lean.h` payload tags. -/
@[expose] def lkDropChildrenExtUncondSpec : Spec [i64, i64] [i64] :=
  fun (rt, cur, ()) m Qpost _ =>
    ∃ (o_cur : LkHeapObj) (H_heap H_queued : LkHeapMap)
      (H_persist : LkPersistMap) (Q : List (BitVec 64)) (ext : AllocMap)
      (R : Mem 64 → Prop) (P : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop),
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

/-- Unconditional OOM-safe `lk_dec` spec over `LkTwoZoneExtInv rt H_heap H_persist ext` with
`LkExtFramed ext F` and ZERO `LkHasDelCap` precondition (drains `del_stack` via growth or
`LK_RC_STUCK_ST` sticky-freeze even at `del_cap = 0`). -/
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

end

/-! ## 2. Private `LkTwoZoneExtInv` OOM-Safe Helpers & WP Proofs -/

private theorem lkExtraLiveUnion_iff_local (ext : AllocMap) (p : BitVec 64) (o : LkHeapObj)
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

private theorem lkExtraLiveUnion_live_local {ext live : AllocMap} {p : BitVec 64} {o : LkHeapObj}
    (hExt : ∀ q c, ext q = some c → live q = some c)
    (hp : live p = some o.cap)
    (hmpz : ∀ mpD lc, o.pay.mpzBuf? = some (mpD, lc) → live mpD = some lc) :
    ∀ q c, lkExtraLiveUnion ext p o q = some c → live q = some c := by
  intro q c hqc; unfold lkExtraLiveUnion at hqc
  cases hmb : o.pay.mpzBuf? with
  | none =>
    rw [hmb] at hqc; dsimp only at hqc; by_cases hqp : q = p
    · subst hqp; rw [AllocMap.insert_self, Option.some.injEq] at hqc; subst hqc; exact hp
    · rw [AllocMap.insert_ne _ hqp] at hqc; exact hExt q c hqc
  | some pr =>
    rcases pr with ⟨mpD, lcap⟩; rw [hmb] at hqc; dsimp only at hqc
    by_cases hqm : q = mpD
    · subst hqm; rw [AllocMap.insert_self, Option.some.injEq] at hqc; subst hqc
      exact hmpz q lcap hmb
    · rw [AllocMap.insert_ne _ hqm] at hqc
      by_cases hqp : q = p
      · subst hqp; rw [AllocMap.insert_self, Option.some.injEq] at hqc; subst hqc; exact hp
      · rw [AllocMap.insert_ne _ hqp] at hqc; exact hExt q c hqc

private theorem lkExtSingle_framed_of_pred {ext : AllocMap} {cur : BitVec 64} {cap : Nat}
    {P : Mem 64 → Prop} (hExt : LkExtFramed ext P) (hcur : ∀ mR, P mR → cur ∈ mR) :
    ∀ q d, lkExtSingle ext cur cap q = some d → ∀ mR, P mR → q ∈ mR := by
  intro q d hqd mR hmR; unfold lkExtSingle at hqd
  by_cases hqc : q = cur
  · subst hqc; exact hcur mR hmR
  · rw [AllocMap.insert_ne _ hqc] at hqd; exact hExt q d hqd mR hmR

private theorem sep_mem_of_right {P Q : Mem 64 → Prop} {q : BitVec 64} {m : Mem 64}
    (hm : (P ⋆ Q) m) (hQ : ∀ mQ, Q mQ → q ∈ mQ) : q ∈ m :=
  sep_mem_of_left (by fperm hm : (Q ⋆ P) m) hQ

private theorem lk_drop_finish_pay_oom {rt cur : BitVec 64} {hdr : LeanObjHdr} {cap : Nat}
    {pay : LkObjPayload} {H_heap' H_queued' : LkHeapMap} {H_persist : LkPersistMap}
    {Q' : List (BitVec 64)} {ext : AllocMap} {R : Mem 64 → Prop} {m' : Mem 64}
    (hwf : pay.Wf hdr cap) (hno : pay.mpzBuf? = none)
    (hm' : (LkZoneCoreInv rt H_heap' Q' H_queued' 1 ext 0 ⋆
            LeanObjHdr.bytesRep.atPtr cur hdr ⋆ pay.atPtr cur cap ⋆
            LkPersistMem H_persist ⋆ R) m') :
    (LkZoneCoreInv rt H_heap' Q' H_queued' 1 ext 0 ⋆
     LeanObjHdr.bytesRep.atPtr cur hdr ⋆ region (cur + 8#64) (cap - 8) ⋆
     LkPersistMem H_persist ⋆ R) m' := by
  have hm_reg := sep_mono (P' := region (cur + 8#64) (cap - 8))
    (fun _ hx => lkObjPayload_to_region hwf hno hx) (by fperm hm' :
      (pay.atPtr cur cap ⋆ (LkZoneCoreInv rt H_heap' Q' H_queued' 1 ext 0 ⋆
        LeanObjHdr.bytesRep.atPtr cur hdr ⋆ LkPersistMem H_persist ⋆ R)) m')
  fperm hm_reg

private theorem lk_drop_children_ext_oom_loop {Γ : Env}
    (hDecChild : Γ.Has "lk_dec_child" lkDecChildUncondSpec)
    {rt base : BitVec 64} {objs : List (BitVec 64)} {nBv : BitVec 64}
    {H_heap H_queued : LkHeapMap} {H_persist : LkPersistMap}
    {Q : List (BitVec 64)} {extraLive : AllocMap}
    {F : Mem 64 → Prop} {P : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop}
    {Qpost : Post [i64]} {X : XPost} {m : Mem 64}
    (hn : nBv.toNat = objs.length) (hfit : objs.length * 8 < 2 ^ 64)
    (hdisjHP : ∀ p, H_heap p = none ∨ H_persist p = none)
    (hExMem : ∀ q d, extraLive q = some d → ∀ mR, F mR → q ∈ mR)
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
      hdisj_c, fun q d hqd mR hmR => sep_mem_of_right hmR (hExMem q d hqd),
      hP_d, by fperm hm1, fun H1 Q1 Hq1 m2 ⟨hdisj1, hP1⟩ hm2 =>
        FC.Head.head_wp_cmp_eq rfl rfl ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩⟩
    refine FC.Head.head_wp_mul rfl rfl (FC.Head.head_wp_add rfl rfl ?_)
    have hst := store_array64 (a := base) (xs := xs) (i := i.toNat) 1#64 (by omega) (by fperm hm2 :
      (array64 base xs ⋆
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

private theorem lk_drop_children_mpz_ext_oom {Γ : Env}
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    {rt cur : BitVec 64} {o_cur : LkHeapObj} {mpAlloc mpSize : BitVec 32} {mpD : BitVec 64}
    {limbs : List (BitVec 64)} {limbCap : Nat} {H_heap H_queued : LkHeapMap}
    {H_persist : LkPersistMap} {Q : List (BitVec 64)} {ext : AllocMap}
    {R : Mem 64 → Prop} {m : Mem 64} {Qpost : Post [i64]} {X : XPost}
    (hExtFr : LkExtFramed ext R)
    (hpay : o_cur.pay = .mpz mpAlloc mpSize mpD limbs limbCap)
    (htag_eq2 : o_cur.hdr.tag.toNat = 250) (hcap_le : 24 ≤ o_cur.cap)
    (hcap_fit : o_cur.cap ≤ 2 ^ 64)
    (hmpNe : mpD ≠ 0#64 → mpSize.toInt.natAbs = limbs.length ∧ limbs.length ≤ mpAlloc.toNat ∧
      limbs.length * 8 ≤ limbCap ∧ limbCap ≤ 2 ^ 64)
    (hmpzNe : ∀ d l, o_cur.pay.mpzBuf? = some (d, l) → d ≠ 0#64 ∧ d ≠ cur)
    (htag_tn : ((o_cur.hdr.toWord >>> (56 : BitVec 64)) &&& 255#64).toNat = o_cur.hdr.tag.toNat)
    (htag_bv : (o_cur.hdr.toWord >>> (56 : BitVec 64)) &&& 255#64 =
      BitVec.ofNat 64 o_cur.hdr.tag.toNat)
    (hm : (LkZoneCoreInv rt H_heap Q H_queued 1 (lkExtraLiveUnion ext cur o_cur) 0 ⋆
      (LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆
       (LkObjPayload.mpz mpAlloc mpSize mpD limbs limbCap).atPtr cur o_cur.cap) ⋆
      LkPersistMem H_persist ⋆ R) m)
    (hPost : ∀ m', (LkZoneCoreInv rt H_heap Q H_queued 1 (lkExtSingle ext cur o_cur.cap) 0 ⋆
      LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆ region (cur + 8#64) (o_cur.cap - 8) ⋆
      LkPersistMem H_persist ⋆ R) m' → Qpost (1#64, ()) m') :
    wp Γ Qpost X (lk_drop_children_body Val Cont (rt, cur, ())) m := by
  unfold lk_drop_children_body
  by_cases hmpD0 : mpD = 0#64
  · rw [show lkExtraLiveUnion ext cur o_cur = lkExtSingle ext cur o_cur.cap by
      simp [lkExtraLiveUnion, lkExtSingle, hpay, LkObjPayload.mpzBuf?, hmpD0]] at hm
    unfold LkObjPayload.atPtr at hm; dsimp only at hm
    rw [ite_eq_left hmpD0, sep_emp] at hm; subst hmpD0
    have hm_mpz0 : (cell64 cur o_cur.hdr.toWord ⋆ cell64 (cur + 16#64) 0#64 ⋆
        cell (t := i32) (cur + 8#64) mpAlloc ⋆ cell (t := i32) (cur + 12#64) mpSize ⋆
        region (cur + 24#64) (o_cur.cap - 24) ⋆ LkZoneCoreInv rt H_heap Q H_queued 1
          (lkExtSingle ext cur o_cur.cap) 0 ⋆ LkPersistMem H_persist ⋆ R) m := by
      change (LkZoneCoreInv rt H_heap Q H_queued 1 (lkExtSingle ext cur o_cur.cap) 0 ⋆
        (cell64 cur o_cur.hdr.toWord ⋆
          (cell (t := i32) (cur + 8#64) mpAlloc ⋆ cell (t := i32) (cur + 12#64) mpSize ⋆
            cell64 (cur + 16#64) 0#64 ⋆ region (cur + 24#64) (o_cur.cap - 24))) ⋆
        LkPersistMem H_persist ⋆ R) m at hm
      fperm hm
    sym => fsteps; ftactic =>
      refine ⟨0#64, loadVal_cell64 (by fperm hm_mpz0 : (cell64 (cur + 16#64) 0#64 ⋆
        (cell64 cur o_cur.hdr.toWord ⋆ cell (t := i32) (cur + 8#64) mpAlloc ⋆
         cell (t := i32) (cur + 12#64) mpSize ⋆ region (cur + 24#64) (o_cur.cap - 24) ⋆
         LkZoneCoreInv rt H_heap Q H_queued 1 (lkExtSingle ext cur o_cur.cap) 0 ⋆
         LkPersistMem H_persist ⋆ R)) m), ?_⟩
      sym => fsteps; tactic =>
        have h1 : (LkObjPayload.mpz mpAlloc mpSize 0#64 [] 0).Wf o_cur.hdr o_cur.cap :=
          ⟨htag_eq2, hcap_le, hcap_fit, fun _ => ⟨rfl, rfl⟩, fun h => absurd rfl h⟩
        have hm_reg := lk_drop_finish_pay_oom (cur := cur) (R := R) h1
          (by simp [LkObjPayload.mpzBuf?])
          (by unfold LkObjPayload.atPtr; dsimp only; simp only [↓reduceIte, sep_emp]; fperm hm)
        fperm hm_reg
  · rw [show lkExtraLiveUnion ext cur o_cur =
        AllocMap.insert (lkExtSingle ext cur o_cur.cap) mpD limbCap by
      simp [lkExtraLiveUnion, lkExtSingle, hpay, LkObjPayload.mpzBuf?, hmpD0]] at hm
    have ⟨_, hmpD_ne_cur⟩ := hmpzNe mpD limbCap (by simp [hpay, LkObjPayload.mpzBuf?, hmpD0])
    have ⟨_, _, hlim_le, hlim_fit⟩ := hmpNe hmpD0
    obtain ⟨w, hmW⟩ := lkZoneCore_unpack (by fperm hm :
      (LkZoneCoreInv rt H_heap Q H_queued 1
        (AllocMap.insert (lkExtSingle ext cur o_cur.cap) mpD limbCap) 0 ⋆
       ((LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆
         (LkObjPayload.mpz mpAlloc mpSize mpD limbs limbCap).atPtr cur o_cur.cap) ⋆
        LkPersistMem H_persist ⋆ R)) m)
    have hlive_mpD : w.live mpD = some limbCap := w.extra mpD limbCap (AllocMap.insert_self _ _ _)
    let bodyF := cell64 cur o_cur.hdr.toWord ⋆ cell (t := i32) (cur + 8#64) mpAlloc ⋆
      cell (t := i32) (cur + 12#64) mpSize ⋆ cell64 (cur + 16#64) mpD ⋆
      region (cur + 24#64) (o_cur.cap - 24) ⋆ LkPersistMem H_persist ⋆ R
    have hlim_reg_m : (region mpD limbCap ⋆ w.mem ⋆ bodyF) m := by
      unfold LkObjPayload.atPtr at hmW; dsimp only at hmW
      rw [ite_eq_right hmpD0] at hmW
      have hmW' : ((array64 mpD limbs ⋆
          region (mpD + BitVec.ofNat 64 (limbs.length * 8)) (limbCap - limbs.length * 8)) ⋆
          (w.mem ⋆ bodyF)) m := by
        dsimp only [bodyF]
        change (w.mem ⋆
          ((cell64 cur o_cur.hdr.toWord ⋆
            (cell (t := i32) (cur + 8#64) mpAlloc ⋆ cell (t := i32) (cur + 12#64) mpSize ⋆
              cell64 (cur + 16#64) mpD ⋆ region (cur + 24#64) (o_cur.cap - 24) ⋆
              (array64 mpD limbs ⋆
                region (mpD + BitVec.ofNat 64 (limbs.length * 8))
                  (limbCap - limbs.length * 8)))) ⋆
           LkPersistMem H_persist ⋆ R)) m at hmW
        fperm hmW
      have h2 := sep_mono (P' := region mpD limbCap) (fun _ hx => by
        have h3 := sep_mono (P' := region mpD (8 * limbs.length))
          (fun _ ha => array64_to_region (by omega) ha) hx
        rw [region_merge_off (n := limbCap) (by congr 2; omega) (by omega) hlim_fit] at h3
        exact h3) hmW'
      fperm h2
    have hmpD_ge16 : 16 ≤ limbCap := by
      have hlim_u := hlim_reg_m; dsimp only [LkZoneCoreData.mem] at hlim_u
      obtain ⟨_, _, _, _, hmh, _⟩ := sep_iff.mp (by fperm hlim_u :
        (MultiHeapInv rt w.regs w.live ⋆ (region mpD limbCap ⋆ lkRtMetaMem rt w.rm ⋆
         lkDelStackMem w.rm Q w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H_heap w.addrs ⋆
         lkHeapObjsMem H_queued Q ⋆ bodyF)) m)
      exact multiHeapInv_live_ge16 hmh hlive_mpD
    have hExt_mpD_none : ext mpD = none :=
      lkExtFramed_disj_region (show 0 < limbCap by omega) hExtFr
        (show (region mpD limbCap ⋆ (w.mem ⋆ cell64 cur o_cur.hdr.toWord ⋆
          cell (t := i32) (cur + 8#64) mpAlloc ⋆ cell (t := i32) (cur + 12#64) mpSize ⋆
          cell64 (cur + 16#64) mpD ⋆ region (cur + 24#64) (o_cur.cap - 24) ⋆
          LkPersistMem H_persist) ⋆ R) m by dsimp only [bodyF] at hlim_reg_m; fperm hlim_reg_m)
    have hdisj_mpD := lkZoneCore_disjoint_of_region w (by omega) hlim_reg_m
    dsimp only [bodyF, LkZoneCoreData.mem] at hlim_reg_m; clear hm hmW
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val, c0MheapFreeSpec]
      refine ⟨w.regs, w.live, lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm Q w.dsRest w.dsCapBytes ⋆
        lkHeapObjsMem H_heap w.addrs ⋆ lkHeapObjsMem H_queued Q ⋆ bodyF, ?_⟩
      rw [ite_eq_right hmpD0]
      refine ⟨limbCap, hlive_mpD, by dsimp only [bodyF]; fperm hlim_reg_m,
        fun regs' m1 _ hm1 => ?_⟩
      dsimp only [bodyF] at hm1; unfold lkRtMetaMem at hm1
      sym => fsteps; tactic =>
        rename_i m2 hm2
        let rm' := { w.rm with liveMpzLimbs := (BitVec.ofNat 64 w.rm.liveMpzLimbs - 1#64).toNat }
        have hres := lkZoneCore_erase_extra (rm' := rm') (regs' := regs')
          (extraLive' := lkExtSingle ext cur o_cur.cap)
          (F := LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆
                (LkObjPayload.mpz mpAlloc mpSize 0#64 [] 0).atPtr cur o_cur.cap ⋆
                LkPersistMem H_persist ⋆ R)
          w w.delLen w.delLe w.hMinCap w.liveObjs ⟨rfl, rfl⟩
          (fun q c hqc => by
            unfold lkExtSingle at hqc
            by_cases hqm : q = mpD
            · subst hqm
              rw [AllocMap.insert_ne _ hmpD_ne_cur, hExt_mpD_none] at hqc; nomatch hqc
            · exact ⟨hqm, w.extra q c (by rw [AllocMap.insert_ne _ hqm]; exact hqc)⟩)
          hdisj_mpD (by
            unfold LkObjPayload.atPtr lkRtMetaMem; dsimp only [rm']
            rw [BitVec.ofNat_toNat 64 _, BitVec.setWidth_eq, ite_eq_left rfl, sep_emp]
            have hdelEq : lkDelStackMem rm' Q w.dsRest w.dsCapBytes =
                lkDelStackMem w.rm Q w.dsRest w.dsCapBytes := rfl
            have hhdr : LeanObjHdr.bytesRep.atPtr cur o_cur.hdr = cell64 cur o_cur.hdr.toWord := rfl
            rw [hdelEq, hhdr]; fperm hm2)
        have h1 : (LkObjPayload.mpz mpAlloc mpSize 0#64 [] 0).Wf o_cur.hdr o_cur.cap :=
          ⟨htag_eq2, hcap_le, hcap_fit, fun _ => ⟨rfl, rfl⟩, fun h => absurd rfl h⟩
        exact lk_drop_finish_pay_oom (cur := cur) (R := R) h1 (by simp [LkObjPayload.mpzBuf?])
          (by fperm hres)

public section

/-- Unconditional OOM-safe WP proof for `lk_drop_children` over `LkTwoZoneExtInv` (all 11 upstream
`lean.h` payload tags, arbitrary framed `ext : AllocMap`, ZERO `minCap` requirement). -/
theorem lk_drop_children_ext_uncond_wp (Γ : Env)
    (hDecChild : Γ.Has "lk_dec_child" lkDecChildUncondSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Qpost X, lkDropChildrenExtUncondSpec xs m Qpost X →
      Func.wp Γ lk_drop_children.body xs m Qpost X := by
  dsimp [lk_drop_children]; rintro ⟨rt, cur, ⟨⟩⟩ m Qpost X
    ⟨o_cur, H_heap, H_queued, H_persist, Q, ext, R, P, hdisjHP, hExtFr, hwf, hmpzNe, hP, hm, hPost⟩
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
        refine lk_drop_children_ext_oom_loop
          (F := LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆
            bytes (cur + BitVec.ofNat 64 (8 + objs.length * 8)) scalars ⋆
            region (cur + BitVec.ofNat 64 (8 + objs.length * 8 + scalars.length))
              (o_cur.cap - (8 + objs.length * 8 + scalars.length)) ⋆ R)
          hDecChild hoth_tn (by omega) hdisjHP
          (lkExtSingle_framed_of_pred (lkExtFramed_sep_right hExtFr) fun _ h =>
            sep_mem_of_left h (fun _ h => sep_mem_of_left h (fun _ h =>
              sep_mem_of_left h (fun _ => cell64_mem_base)))) hP
          (by unfold LkObjPayload.atPtr at hm; dsimp only at hm; fperm hm)
          fun H' Q' Hq' xs' m' hP' hxl hm' =>
          hPost H' Q' Hq' m' hP' (lk_drop_finish_pay_oom (pay := .ctor xs' scalars)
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
        refine lk_drop_children_ext_oom_loop
          (F := LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆
            cell64 (cur + 8#64) (BitVec.ofNat 64 elems.length) ⋆
            cell64 (cur + 16#64) (BitVec.ofNat 64 arrCap) ⋆
            region (cur + BitVec.ofNat 64 (24 + elems.length * 8))
              (o_cur.cap - (24 + elems.length * 8)) ⋆ R)
          hDecChild hlen_tn (by omega) hdisjHP
          (lkExtSingle_framed_of_pred (lkExtFramed_sep_right hExtFr) fun _ h =>
            sep_mem_of_left h (fun _ h => sep_mem_of_left h (fun _ h =>
              sep_mem_of_left h (fun _ h => sep_mem_of_left h (fun _ => cell64_mem_base))))) hP
          (by fperm hm) fun H' Q' Hq' xs' m' hP' hxl hm' =>
          hPost H' Q' Hq' m' hP' (lk_drop_finish_pay_oom (pay := .array arrCap xs')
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
          refine lk_drop_children_ext_oom_loop
            (F := LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆ cell64 (cur + 8#64) funPtr ⋆
              cell (t := i16) (cur + 16#64) arity ⋆ cell (t := i16) (cur + 18#64) numFixed ⋆
              cell (t := i32) (cur + 20#64) pad ⋆
              region (cur + BitVec.ofNat 64 (24 + objs.length * 8))
                (o_cur.cap - (24 + objs.length * 8)) ⋆ R)
            hDecChild hnf_tn (by have := numFixed.isLt; omega) hdisjHP
            (lkExtSingle_framed_of_pred (lkExtFramed_sep_right hExtFr) fun _ h =>
              sep_mem_of_left h (fun _ h => sep_mem_of_left h (fun _ h =>
                sep_mem_of_left h (fun _ h => sep_mem_of_left h (fun _ h =>
                  sep_mem_of_left h (fun _ h => sep_mem_of_left h (fun _ => cell64_mem_base)))))))
            hP (by fperm hm) fun H' Q' Hq' xs' m' hP' hxl hm' =>
            hPost H' Q' Hq' m' hP'
              (lk_drop_finish_pay_oom (pay := .closure funPtr arity numFixed pad xs')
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
        apply wp_call_of_spec; apply hDecChild; dsimp only [vals, Arg.val, lkDecChildUncondSpec]
        refine ⟨H_heap, H_queued, H_persist, Q, 1, lkExtSingle ext cur o_cur.cap,
          LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆ cell64 (cur + 8#64) val ⋆
          cell64 (cur + 16#64) cls ⋆ region (cur + 24#64) (o_cur.cap - 24) ⋆ R,
          fun H1 Q1 Hq1 => (∀ p, H1 p = none ∨ H_persist p = none) ∧
            LkDecChildOomPost H1 Hq1 H_persist Q1 cls P,
          hdisjHP,
          lkExtSingle_framed_of_pred (lkExtFramed_sep_right hExtFr) (fun _ h =>
            sep_mem_of_left h (fun _ h => sep_mem_of_left h (fun _ h =>
              sep_mem_of_left h (fun _ h => sep_mem_of_left h (fun _ => cell64_mem_base))))),
          hP1, by fperm hm, fun H1 Q1 Hq1 m1 ⟨hdisj1, hP2⟩ hm1 => ?_⟩
        sym => fsteps; ftactic =>
          rename_i m1' hm1'
          apply wp_call_of_spec; apply hDecChild; dsimp only [vals, Arg.val, lkDecChildUncondSpec]
          refine ⟨H1, Hq1, H_persist, Q1, 1, lkExtSingle ext cur o_cur.cap,
            LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆ cell64 (cur + 8#64) 1#64 ⋆
            cell64 (cur + 16#64) cls ⋆ region (cur + 24#64) (o_cur.cap - 24) ⋆ R,
            P, hdisj1,
            lkExtSingle_framed_of_pred (lkExtFramed_sep_right hExtFr) (fun _ h =>
              sep_mem_of_left h (fun _ h => sep_mem_of_left h (fun _ h =>
                sep_mem_of_left h (fun _ h => sep_mem_of_left h (fun _ => cell64_mem_base))))),
            hP2, by fperm hm1', fun H2 Q2 Hq2 m2 hP3 hm2 => ?_⟩
          sym => fsteps; tactic =>
            rename_i m2' hm2'
            exact hPost H2 Q2 Hq2 m2' hP3 (lk_drop_finish_pay_oom (pay := .thunk 1#64 1#64) hwf0 rfl
              (by unfold LkObjPayload.atPtr; dsimp only; fperm hm2'))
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
        apply wp_call_of_spec; apply hDecChild; dsimp only [vals, Arg.val, lkDecChildUncondSpec]
        refine ⟨H_heap, H_queued, H_persist, Q, 1, lkExtSingle ext cur o_cur.cap,
          LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆ cell64 (cur + 8#64) val ⋆
          cell64 (cur + 16#64) imp ⋆ region (cur + 24#64) (o_cur.cap - 24) ⋆ R,
          P, hdisjHP,
          lkExtSingle_framed_of_pred (lkExtFramed_sep_right hExtFr) (fun _ h =>
            sep_mem_of_left h (fun _ h => sep_mem_of_left h (fun _ h =>
              sep_mem_of_left h (fun _ h => sep_mem_of_left h (fun _ => cell64_mem_base))))),
          hP, by fperm hm, fun H1 Q1 Hq1 m1 hP1 hm1 => ?_⟩
        sym => fsteps; tactic =>
          rename_i m1' hm1'
          exact hPost H1 Q1 Hq1 m1' hP1 (lk_drop_finish_pay_oom (pay := .task 1#64 imp) hwf0 rfl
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
        apply wp_call_of_spec; apply hDecChild; dsimp only [vals, Arg.val, lkDecChildUncondSpec]
        refine ⟨H_heap, H_queued, H_persist, Q, 1, lkExtSingle ext cur o_cur.cap,
          LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆ cell64 (cur + 8#64) val ⋆
          region (cur + 16#64) (o_cur.cap - 16) ⋆ R,
          P, hdisjHP,
          lkExtSingle_framed_of_pred (lkExtFramed_sep_right hExtFr) (fun _ h =>
            sep_mem_of_left h (fun _ h => sep_mem_of_left h (fun _ h =>
              sep_mem_of_left h (fun _ => cell64_mem_base)))),
          hP, by fperm hm, fun H1 Q1 Hq1 m1 hP1 hm1 => ?_⟩
        sym => fsteps; tactic =>
          rename_i m1' hm1'
          first
          | exact hPost H1 Q1 Hq1 m1' hP1 (lk_drop_finish_pay_oom (pay := .ref 1#64) hwf0 rfl
              (by unfold LkObjPayload.atPtr; dsimp only; fperm hm1'))
          | exact hPost H1 Q1 Hq1 m1' hP1 (lk_drop_finish_pay_oom (pay := .promise 1#64) hwf0 rfl
              (by unfold LkObjPayload.atPtr; dsimp only; fperm hm1'))
  | mpz mpAlloc mpSize mpD limbs limbCap =>
      rw [hpay] at hwf hP hm
      rcases hwf with ⟨htag_eq2, hcap_le, hcap_fit, _, hmpNe⟩; unfold lkTagMpz at htag_eq2
      simp only [LkObjPayload.children, LkDecChildrenOomPost] at hP
      exact lk_drop_children_mpz_ext_oom hFree hExtFr hpay htag_eq2 hcap_le hcap_fit hmpNe hmpzNe
        htag_tn htag_bv hm (fun m' hm' => hPost H_heap Q H_queued m' hP hm')
  | sarray _ _ _ | string _ _ _ _ | external _ _ =>
      have hno : o_cur.pay.mpzBuf? = none := by simp [hpay, LkObjPayload.mpzBuf?]
      rw [show lkExtraLiveUnion ext cur o_cur = lkExtSingle ext cur o_cur.cap by
        simp [lkExtraLiveUnion, lkExtSingle, hno]] at hm hm_hdr
      have htag_leaf : 247 < o_cur.hdr.tag.toNat ∧ o_cur.hdr.tag.toNat ≠ 250 ∧
          o_cur.hdr.tag.toNat ≠ 251 ∧ o_cur.hdr.tag.toNat ≠ 252 ∧ o_cur.hdr.tag.toNat ≠ 253 := by
        have ht := hwf; rw [hpay] at ht; have h1 := ht.1
        first
        | (unfold lkTagSArray at h1; omega)
        | (unfold lkTagString at h1; omega)
        | (unfold lkTagExternal at h1; omega)
      rw [hpay] at hP; simp only [LkObjPayload.children, LkDecChildrenOomPost] at hP
      sym => fsteps; tactic =>
        exact hPost H_heap Q H_queued m hP (lk_drop_finish_pay_oom hwf hno (by fperm hm))

end

private theorem lk_dec_ext_uncond_nonfree_wp (Γ : Env) (rt p : BitVec 64)
    (H_heap : LkHeapMap) (H_persist : LkPersistMap) (ext : AllocMap) (F : Mem 64 → Prop)
    (m : Mem 64) (Qpost : Post [i32]) (X : XPost)
    (hm : (LkTwoZoneExtInv rt H_heap H_persist ext ⋆ F) m)
    (hnonfree : p = 0#64 ∨ isTaggedScalar p = true ∨
      ∃ eo, H_heap p = some eo ∧ lkRcIsLastRef eo.hdr.rc = false)
    (hQ : ∀ m', (LkTwoZoneExtInv rt (H_heap.decSharedAt p) H_persist ext ⋆ F) m' →
      Qpost (0#32, ()) m') :
    Func.wp Γ lk_dec.body (rt, p, ()) m Qpost X := by
  dsimp [lk_dec]; unfold Func.wp lk_dec_body
  rcases hnonfree with rfl | hsc | ⟨eo, hHp, hnl⟩
  · have hEq : H_heap.decSharedAt 0#64 = H_heap := by
      unfold LkHeapMap.decSharedAt
      cases h0 : H_heap 0#64 with
      | none => rfl
      | some o =>
        rcases sep_pure_l.mp hm with ⟨_, hm1⟩
        obtain ⟨w, _⟩ := lkZoneCore_unpack (by fperm hm1 :
          (LkZoneCoreInv rt H_heap [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem H_persist ⋆ F)) m)
        exact False.elim ((w.objWf 0#64 o (Or.inl h0)).1 rfl)
    rw [hEq] at hQ; sym => fsteps; tactic => exact hm
  · have hand := (isTaggedScalar_iff_and1_ne p).mp hsc
    have hEq : H_heap.decSharedAt p = H_heap := by
      unfold LkHeapMap.decSharedAt
      cases hp : H_heap p with
      | none => rfl
      | some o =>
        rcases sep_pure_l.mp hm with ⟨_, hm1⟩
        obtain ⟨w, _⟩ := lkZoneCore_unpack (by fperm hm1 :
          (LkZoneCoreInv rt H_heap [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem H_persist ⋆ F)) m)
        have h1 := (w.objWf p o (Or.inl hp)).2.1; rw [hsc] at h1; exact Bool.noConfusion h1
    rw [hEq] at hQ
    by_cases hp0 : p = 0#64
    · subst hp0; exact absurd rfl hand
    · sym => fsteps; tactic => exact hm
  · rcases sep_pure_l.mp hm with ⟨hdisjHP, hm1⟩
    obtain ⟨w, hmW⟩ := lkZoneCore_unpack (by fperm hm1 :
      (LkZoneCoreInv rt H_heap [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem H_persist ⋆ F)) m)
    have hcore : (LkZoneCoreInv rt H_heap [] LkHeapMap.empty 0 ext 0 ⋆
        (LkPersistMem H_persist ⋆ F)) m := lkZoneCore_pack w hmW
    have hwf_p := w.objWf p eo (Or.inl hHp)
    have hp_ne0 := hwf_p.1; have hand0 := (isTaggedScalar_false_iff_and1_eq p).mp hwf_p.2.1
    have hrc_ne0 := hwf_p.2.2.2.1; have hlow := leanObjHdr_toWord_low32 eo.hdr
    have hrc_tn : (eo.hdr.toWord &&& 0xFFFFFFFF#64).toNat = eo.hdr.rc.toNat := by
      rw [hlow, FC.bv32_setWidth64_toNat]
    have hrc64_ne0 : eo.hdr.toWord &&& 0xFFFFFFFF#64 ≠ 0#64 := fun hz => by
      rw [hlow] at hz; exact hrc_ne0 ((bv32_setWidth64_eq_zero_iff eo.hdr.rc).mp hz)
    have ⟨hne1, hneM1⟩ : eo.hdr.rc ≠ 1#32 ∧ eo.hdr.rc ≠ 0xFFFFFFFF#32 := by
      unfold lkRcIsLastRef lkRcLastMt at hnl
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnl; exact hnl
    have hne1_64 : eo.hdr.toWord &&& 0xFFFFFFFF#64 ≠ 1#64 := fun h =>
      hne1 (BitVec.eq_of_toNat_eq (by have := congrArg BitVec.toNat h; rwa [hrc_tn] at this))
    have hneM1_64 : eo.hdr.toWord &&& 0xFFFFFFFF#64 ≠ 0xFFFFFFFF#64 := fun h =>
      hneM1 (BitVec.eq_of_toNat_eq (by have := congrArg BitVec.toNat h; rwa [hrc_tn] at this))
    by_cases hst : eo.hdr.rc.toNat < 2 ^ 31
    · have hgt1 : 1 < eo.hdr.rc.toNat := by
        have h0 : eo.hdr.rc.toNat ≠ 0 := fun h => hrc_ne0 (BitVec.eq_of_toNat_eq h)
        have h1 : eo.hdr.rc.toNat ≠ 1 := fun h => hne1 (BitVec.eq_of_toNat_eq h)
        omega
      have hst' : (eo.hdr.toWord &&& 0xFFFFFFFF#64).toNat ≤
          (0x7FFFFFFF#64 : BitVec 64).toNat := by rw [hrc_tn]; change _ ≤ 0x7FFFFFFF; omega
      have ⟨hstep_hdr, hrc'_ne0, hsub⟩ := lkDecRc1_shared_eq eo.hdr hgt1 hst
      obtain ⟨G, hmG, hRe⟩ := lkZoneCore_update_hdr hHp hrc'_ne0
        (by rw [hstep_hdr]) (by rw [hstep_hdr]) hcore
      change (cell64 p eo.hdr.toWord ⋆ G) m at hmG
      sym => fsteps; tactic =>
        rename_i m' hm'
        have hm1' : (LeanObjHdr.bytesRep.atPtr p (lkDecRc1 eo.hdr) ⋆ G) m' := by
          change (cell64 p (lkDecRc1 eo.hdr).toWord ⋆ G) m'
          rw [hstep_hdr, ← leanObjHdr_withRc_toWord, ← hsub]; framecalc using hm'
        rw [show LkHeapMap.decSharedAt H_heap p =
          LkHeapMap.insert H_heap p { eo with hdr := lkDecRc1 eo.hdr } by
            simp [LkHeapMap.decSharedAt, hHp]]
        refine sep_pure_l.mpr ⟨fun q => by
          by_cases hqp : q = p
          · subst hqp; exact Or.inr ((hdisjHP q).resolve_left (by simp [hHp]))
          · rw [lkHeapMap_insert_ne _ hqp]; exact hdisjHP q, by fperm (hRe m' hm1')⟩
    · have hnotst' : ¬ (eo.hdr.toWord &&& 0xFFFFFFFF#64).toNat ≤
          (0x7FFFFFFF#64 : BitVec 64).toNat := by rw [hrc_tn]; change ¬ _ ≤ 0x7FFFFFFF; omega
      have hsd : lkRcStickyDrop.toNat = 0xA0000000 := rfl
      by_cases hmt : lkRcStickyDrop.toNat < eo.hdr.rc.toNat
      · have hltM1 : eo.hdr.rc.toNat < 0xFFFFFFFF := by
          have := eo.hdr.rc.isLt
          have hne : eo.hdr.rc.toNat ≠ 0xFFFFFFFF := fun h => hneM1 (BitVec.eq_of_toNat_eq h)
          omega
        have hmt' : (0xA0000000#64 : BitVec 64).toNat <
            (eo.hdr.toWord &&& 0xFFFFFFFF#64).toNat := by rw [hrc_tn]; exact hmt
        have ⟨hstep_hdr, hrc'_ne0, hadd⟩ := lkDecRc1_activeMt_eq eo.hdr hmt hltM1
        obtain ⟨G, hmG, hRe⟩ := lkZoneCore_update_hdr hHp hrc'_ne0
          (by rw [hstep_hdr]) (by rw [hstep_hdr]) hcore
        change (cell64 p eo.hdr.toWord ⋆ G) m at hmG
        sym => fsteps; tactic =>
          rename_i m' hm'
          have hm1' : (LeanObjHdr.bytesRep.atPtr p (lkDecRc1 eo.hdr) ⋆ G) m' := by
            change (cell64 p (lkDecRc1 eo.hdr).toWord ⋆ G) m'
            rw [hstep_hdr, ← leanObjHdr_withRc_toWord, ← hadd]; framecalc using hm'
          rw [show LkHeapMap.decSharedAt H_heap p =
            LkHeapMap.insert H_heap p { eo with hdr := lkDecRc1 eo.hdr } by
              simp [LkHeapMap.decSharedAt, hHp]]
          refine sep_pure_l.mpr ⟨fun q => by
            by_cases hqp : q = p
            · subst hqp; exact Or.inr ((hdisjHP q).resolve_left (by simp [hHp]))
            · rw [lkHeapMap_insert_ne _ hqp]; exact hdisjHP q, by fperm (hRe m' hm1')⟩
      · have hnmt' : ¬ (0xA0000000#64 : BitVec 64).toNat <
            (eo.hdr.toWord &&& 0xFFFFFFFF#64).toNat := by rw [hrc_tn]; exact hmt
        have hnoop : lkDecRc1 eo.hdr = eo.hdr := by
          unfold lkDecRc1; simp [show ¬ (1 < eo.hdr.rc.toNat ∧ eo.hdr.rc.toNat < 2 ^ 31) by omega,
            show ¬ (lkRcStickyDrop.toNat < eo.hdr.rc.toNat ∧ eo.hdr.rc.toNat < 0xFFFFFFFF) by
              omega]
        obtain ⟨G, hmG, _⟩ := lkZoneCore_update_hdr hHp hrc_ne0 rfl rfl hcore
        change (cell64 p eo.hdr.toWord ⋆ G) m at hmG
        have hEq : H_heap.decSharedAt p = H_heap := by
          funext q; by_cases hqp : q = p
          · subst hqp; simp [LkHeapMap.decSharedAt, hHp, hnoop, LkHeapMap.insert]
          · simp [LkHeapMap.decSharedAt, hHp, LkHeapMap.insert, hqp]
        rw [hEq] at hQ; sym => fsteps; tactic => exact hm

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
  dsimp [lk_dec]; unfold Func.wp lk_dec_body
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
      extra := lkExtraLiveUnion_live_local w.extra hwf_p.2.2.2.2.1
        (fun d l h => (hwf_p.2.2.2.2.2.2 d l h).2.2),
      objWf := fun q o hqo => by
        rcases hqo with h1 | h2
        · by_cases hqp : q = p; · subst hqp; simp [LkHeapMap.erase] at h1
          · rw [lkHeapMap_erase_ne _ hqp] at h1; exact w.objWf q o (Or.inl h1)
        · exact w.objWf q o (Or.inr h2),
      liveDom := fun q => by
        rw [w.liveDom q, lkExtraLiveUnion_iff_local]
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
          rcases hpop.mp h1 with a | (b | c) | d | e
          · exact Or.inl a
          · exact Or.inr (Or.inl b)
          · exact Or.inr (Or.inr (Or.inl (Or.inl c)))
          · exact Or.inr (Or.inr (Or.inl (Or.inr d)))
          · exact Or.inr (Or.inr (Or.inr e))
        · intro h
          have h1 : q ∈ w.addrs.erase p ∨
              ((0 < w.rm.delCap ∧ q = w.rm.delStack) ∨ (∃ c, ext q = some c)) ∨
              (q = p ∨ ∃ lc, eo.pay.mpzBuf? = some (q, lc)) ∨
              ∃ r o lc, (H_heap.erase p r = some o ∨ LkHeapMap.empty r = some o) ∧
                o.pay.mpzBuf? = some (q, lc) := by
            rcases h with a | b | (c | d) | e
            · exact Or.inl a
            · exact Or.inr (Or.inl (Or.inl b))
            · exact Or.inr (Or.inl (Or.inr c))
            · exact Or.inr (Or.inr (Or.inl d))
            · exact Or.inr (Or.inr (Or.inr e))
          rcases hpop.mpr h1 with a | (b | c) | d
          · exact Or.inl a
          · exact Or.inr (Or.inl b)
          · exact Or.inr (Or.inr (Or.inl c))
          · exact Or.inr (Or.inr (Or.inr d)) }
  have hm_loop0 : ((LkZoneCoreInv rt (H_heap.erase p) [] LkHeapMap.empty 1
      (lkExtraLiveUnion ext p eo) 0 ⋆ eo.atPtr p) ⋆ (LkPersistMem H_persist ⋆ F)) m := by
    have hp0 := lkZoneCore_pack w0 (F := eo.atPtr p ⋆ LkPersistMem H_persist ⋆ F) (m := m) (by
      dsimp only [LkZoneCoreData.mem, w0] at hmW ⊢
      rw [lkHeapObjsMem_split_mem H_heap w.nd hp_mem hHp, hcongr0] at hmW; fperm hmW)
    fperm hp0
  have hm_c0 : (cell64 p eo.hdr.toWord ⋆ (eo.pay.atPtr p eo.cap ⋆
      LkZoneCoreInv rt (H_heap.erase p) [] LkHeapMap.empty 1 (lkExtraLiveUnion ext p eo) 0 ⋆
      LkPersistMem H_persist ⋆ F)) m := by
    change ((LkZoneCoreInv rt _ [] _ 1 _ 0 ⋆
      (cell64 p eo.hdr.toWord ⋆ eo.pay.atPtr p eo.cap)) ⋆
      (LkPersistMem H_persist ⋆ F)) m at hm_loop0
    fperm hm_loop0
  clear hmW w0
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
        hPnext, by fperm hm1, fun H1 Q1 Hq1 m2 ⟨hdisj1, hbranch⟩ hm2 => ?_⟩
      obtain ⟨w2, hmW2⟩ := lkZoneCore_unpack (by fperm hm2 :
        (LkZoneCoreInv rt H1 Q1 Hq1 1 (lkExtSingle ext cur o_cur.cap) 0 ⋆
         (LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆ region (cur + 8#64) (o_cur.cap - 8) ⋆
          LkPersistMem H_persist ⋆ F)) m2)
      have hlive_cur : w2.live cur = some o_cur.cap :=
        w2.extra cur o_cur.cap (AllocMap.insert_self _ _ _)
      have hm2_c : (cell64 cur o_cur.hdr.toWord ⋆ (region (cur + 8#64) (o_cur.cap - 8) ⋆
          w2.mem ⋆ LkPersistMem H_persist ⋆ F)) m2 := by
        change (w2.mem ⋆ (cell64 cur o_cur.hdr.toWord ⋆ region (cur + 8#64) (o_cur.cap - 8) ⋆
          LkPersistMem H_persist ⋆ F)) m2 at hmW2
        fperm hmW2
      have hExt_cur_none : ext cur = none :=
        lkExtFramed_disj_cell64 hExtFr
          (show (cell64 cur o_cur.hdr.toWord ⋆
            (region (cur + 8#64) (o_cur.cap - 8) ⋆ w2.mem ⋆ LkPersistMem H_persist) ⋆ F) m2 by
            fperm hm2_c)
      have ⟨hok_st, hm3⟩ := store_cell64 0#64 hm2_c; refine ⟨hok_st, ?_⟩
      have hm3_reg : (region cur o_cur.cap ⋆ w2.mem ⋆ LkPersistMem H_persist ⋆ F)
          (storeMem m2 i64 cur 0#64) := by
        have h2 : ((region cur 8 ⋆ region (cur + 8#64) (o_cur.cap - 8)) ⋆
            (w2.mem ⋆ LkPersistMem H_persist ⋆ F)) (storeMem m2 i64 cur 0#64) := by
          have h0 := sep_mono (P' := region cur 8) (fun _ => cell64_to_region8) hm3; fperm h0
        rw [region_merge_off (n := o_cur.cap) rfl
          (by have := hcur_cap_ge.1; omega) hcur_cap_ge.2] at h2
        fperm h2
      have hdisj_cur := lkZoneCore_disjoint_of_region (p := cur) (cap := o_cur.cap)
        (F := LkPersistMem H_persist ⋆ F) w2 (by have := hcur_cap_ge.1; omega) (by fperm hm3_reg)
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
              have hqne : q ≠ cur := fun heq => by rw [heq, hExt_cur_none] at hqc; nomatch hqc
              exact ⟨hqne, w2.extra q c
                (by unfold lkExtSingle; rw [AllocMap.insert_ne _ hqne]; exact hqc)⟩)
            hdisj_cur (by
              unfold lkRtMetaMem; dsimp only [rm3]; rw [← hlo_sub, hdel0]
              fperm [lkDelStackMem] hm5 :
              ((MultiHeapInv rt regs3 (AllocMap.erase w2.live cur) ⋆ lkRtMetaMem rt rm3 ⋆
                lkDelStackMem rm3 [] w2.dsRest w2.dsCapBytes ⋆ lkHeapObjsMem H1 w2.addrs ⋆
                lkHeapObjsMem LkHeapMap.empty []) ⋆ (LkPersistMem H_persist ⋆ F)) m5)
          exact hQ H1 m5 hPostH1 (sep_pure_l.mpr ⟨hdisj1, by fperm hcore5⟩)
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
              extra := lkExtraLiveUnion_live_local
                (fun q c hqc => by
                  have hqne : q ≠ cur := fun heq => by rw [heq, hExt_cur_none] at hqc; nomatch hqc
                  rw [AllocMap.erase_ne _ hqne]
                  exact w2.extra q c
                    (by unfold lkExtSingle; rw [AllocMap.insert_ne _ hqne]; exact hqc))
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
                  · rcases (lkExtraLiveUnion_iff_local _ _ _ _).mp h4 with
                      ⟨_, he⟩ | rfl | ⟨lc, hmb⟩
                    · rw [hExt_cur_none] at he; nomatch he
                    · exact False.elim (hnxt_ne_cur rfl)
                    · exact False.elim (hcur_notMpz nxt o_nxt lc (Or.inr hHq1_nxt) hmb)
                  · rcases hro with h1 | h2
                    · exact False.elim (hcur_notMpz r o lc (Or.inl h1) hmb)
                    · by_cases hrn : r = nxt; · subst hrn; simp [LkHeapMap.erase] at h2
                      · rw [lkHeapMap_erase_ne _ hrn] at h2
                        exact False.elim (hcur_notMpz r o lc (Or.inr h2) hmb)
                · rw [AllocMap.erase_ne _ hqc, w2.liveDom q, lkExtraLiveUnion_iff_local]
                  unfold lkExtSingle; rw [AllocMap.insert_ne _ hqc]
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
                      rcases h with a | b | c | d | ⟨r, o, lc, h1 | h2, hmb⟩
                      · exact Or.inr (Or.inl a)
                      · exact Or.inl b
                      · exact Or.inr (Or.inr (Or.inl (Or.inl c)))
                      · exact Or.inr (Or.inr (Or.inl (Or.inr d)))
                      · exact Or.inr (Or.inr (Or.inr ⟨r, o, lc, Or.inr h1, hmb⟩))
                      · exact Or.inr (Or.inr (Or.inr ⟨r, o, lc, Or.inl h2, hmb⟩))
                    rcases hpop.mp h1 with a | b | (c | d) | e | ⟨r, o, lc, h1 | h2, hmb⟩
                    · exact Or.inr (Or.inl a)
                    · exact Or.inl b
                    · exact Or.inr (Or.inr (Or.inl c))
                    · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl d))))
                    · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr e))))
                    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨r, o, lc, Or.inr h1, hmb⟩)))
                    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨r, o, lc, Or.inl h2, hmb⟩)))
                  · intro h
                    have h1 : q ∈ Q1' ∨ q ∈ w2.addrs ∨
                        ((0 < w2.rm.delCap ∧ q = w2.rm.delStack) ∨ (∃ c, ext q = some c)) ∨
                        (q = nxt ∨ ∃ lc, o_nxt.pay.mpzBuf? = some (q, lc)) ∨
                        ∃ r o lc, (LkHeapMap.erase Hq1 nxt r = some o ∨ H1 r = some o) ∧
                          o.pay.mpzBuf? = some (q, lc) := by
                      rcases h with a | b | c | (d | e) | ⟨r, o, lc, h1 | h2, hmb⟩
                      · exact Or.inr (Or.inl a)
                      · exact Or.inl b
                      · exact Or.inr (Or.inr (Or.inl (Or.inl c)))
                      · exact Or.inr (Or.inr (Or.inl (Or.inr d)))
                      · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
                      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨r, o, lc, Or.inr h1, hmb⟩)))
                      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨r, o, lc, Or.inl h2, hmb⟩)))
                    rcases hpop.mpr h1 with a | b | (c | d) | ⟨r, o, lc, h1 | h2, hmb⟩
                    · exact Or.inr (Or.inl a)
                    · exact Or.inl b
                    · exact Or.inr (Or.inr (Or.inl c))
                    · exact Or.inr (Or.inr (Or.inr (Or.inl d)))
                    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨r, o, lc, Or.inr h1, hmb⟩)))
                    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨r, o, lc, Or.inl h2, hmb⟩))) }
          have hm_next : ((LkZoneCoreInv rt H1 Q1' (LkHeapMap.erase Hq1 nxt) 1
              (lkExtraLiveUnion ext nxt o_nxt) 0 ⋆ o_nxt.atPtr nxt) ⋆
              (LkPersistMem H_persist ⋆ F)) m5 := by
            have hp3 := lkZoneCore_pack w3 (F := o_nxt.atPtr nxt ⋆ LkPersistMem H_persist ⋆ F)
              (m := m5) (by
              dsimp only [LkZoneCoreData.mem, w3]; unfold lkRtMetaMem lkDelStackMem
              dsimp only [rm3]
              rw [ite_eq_right (by omega : w2.rm.delCap ≠ 0), ← hlo_sub, ← hrem_sub,
                show Q1' ++ nxt :: w2.dsRest = (Q1' ++ [nxt]) ++ w2.dsRest by simp]
              rw [lkHeapObjsMem_append_singleton Hq1 Q1' nxt hHq1_nxt, hcongrQ] at hm5; fperm hm5)
            fperm hp3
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

/-- Unconditional OOM-safe WP proof for `lk_dec` over `LkTwoZoneExtInv` with ZERO `LkHasDelCap`
precondition: handles persistent no-ops, non-free decrements, AND iterative worklist drops with
dynamic `del_stack` growth and `LK_RC_STUCK_ST` sticky-freeze OOM fallback! -/
theorem lk_dec_ext_uncond_wp (Γ : Env)
    (hDropChildren : Γ.Has "lk_drop_children" lkDropChildrenExtUncondSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Qpost X, lkDecExtUncondSpec xs m Qpost X → Func.wp Γ lk_dec.body xs m Qpost X := by
  dsimp [lk_dec]; rintro ⟨rt, p, ⟨⟩⟩ m Qpost X ⟨H_heap, H_persist, ext, F, hExtFr, hm, hcases⟩
  rcases hcases with ⟨po, hPp, hQ⟩ | ⟨hnonfree, hQ⟩ |
    ⟨eo, steps, PostH, hHp, hlast, hdrop, hQ⟩
  · unfold Func.wp lk_dec_body
    rcases sep_pure_l.mp hm with ⟨_, hm1⟩
    obtain ⟨hp_ne0, hp_ns, hrc0, G, hmG, _⟩ := lkPersistMem_open hPp (by fperm hm1 :
      (LkPersistMem H_persist ⋆
        (LkZoneCoreInv rt H_heap [] LkHeapMap.empty 0 ext 0 ⋆ F)) m)
    have hand0 := (isTaggedScalar_false_iff_and1_eq p).mp hp_ns
    have hrc64 : po.hdr.toWord &&& 0xFFFFFFFF#64 = 0#64 := by
      rw [leanObjHdr_toWord_low32, hrc0]; rfl
    change (cell64 p po.hdr.toWord ⋆ G) m at hmG
    sym => fsteps
  · exact lk_dec_ext_uncond_nonfree_wp Γ rt p H_heap H_persist ext F m Qpost X hm hnonfree hQ
  · exact lk_dec_ext_uncond_drop_wp Γ hDropChildren hFree rt p eo H_heap H_persist steps PostH
      ext F m Qpost X hExtFr hHp hlast hdrop hm hQ

/-! ## 3. Sharp `LkNoNonMissingSyntaxMData → Core.LkExprMemDet` (`[R2-P1-1]`) -/

/-- Exact necessary-and-sufficient condition for `Core.LkExprMemDet NatAt (fun _ _ => False) m`:
no `.mdata` expression view in `m` contains a non-missing `LkSyntax` (whose `LkSourceInfo` is
erased by `Core.lkSyntaxMemAt`). Matches `SF-2a1`'s `LkNoNonMissingSyntaxMData`. -/
@[expose] def LkNoNonMissingSyntaxMData (NatAt : BitVec 64 → Nat → Prop) (m : Mem 64) : Prop :=
  ∀ p md e' k s,
    lkExprMemAt NatAt (fun _ _ => False) m (.mdata md e') p →
    (k, .ofSyntax s) ∈ md → s = .missing

end

private theorem c64_det {p v1 v2 : BitVec 64} {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (cell64 p v1 ⋆ R1) m) (h2 : (cell64 p v2 ⋆ R2) m) : v1 = v2 :=
  Option.some.inj ((loadVal_cell64 h1).symm.trans (loadVal_cell64 h2))

private theorem c8_det {p : BitVec 64} {v1 v2 : BitVec 8} {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (cell (t := i8) p v1 ⋆ R1) m) (h2 : (cell (t := i8) p v2 ⋆ R2) m) : v1 = v2 :=
  Option.some.inj ((loadVal_cell (by decide) h1).symm.trans (loadVal_cell (by decide) h2))

private theorem hdr_tag_det {p : BitVec 64} {h1 h2 : LeanObjHdr} {R1 R2 : Mem 64 → Prop}
    {m : Mem 64}
    (hm1 : (LeanObjHdr.bytesRep.atPtr p h1 ⋆ R1) m)
    (hm2 : (LeanObjHdr.bytesRep.atPtr p h2 ⋆ R2) m) : h1.tag = h2.tag := by
  have hw : h1.toWord = h2.toWord := c64_det hm1 hm2
  have ht1 := leanObjHdr_toWord_tag h1; have ht2 := leanObjHdr_toWord_tag h2
  rw [hw] at ht1
  have hsw : h1.tag.setWidth 64 = h2.tag.setWidth 64 := ht1.symm.trans ht2
  apply BitVec.eq_of_toNat_eq
  have hn := congrArg BitVec.toNat hsw
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by have := h1.tag.isLt; omega),
    Nat.mod_eq_of_lt (by have := h2.tag.isLt; omega)] at hn
  exact hn

private theorem str_mem_det {p : BitVec 64} {sa sb : List UInt8} {m : Mem 64}
    (hsa : lkStringMemAt p sa m) (hsb : lkStringMemAt p sb m) : sa = sb := by
  rcases hsa with ⟨hla, F1, hm1⟩; rcases hsb with ⟨hlb, F2, hm2⟩
  have hszEq : BitVec.ofNat 64 (sa.length + 1) = BitVec.ofNat 64 (sb.length + 1) :=
    c64_det (by fperm hm1 : (cell64 (p + 8#64) _ ⋆ (bytes (p + 32#64) sa ⋆ F1)) m)
      (by fperm hm2 : (cell64 (p + 8#64) _ ⋆ (bytes (p + 32#64) sb ⋆ F2)) m)
  have hlen : sa.length = sb.length := by
    have ht := congrArg BitVec.toNat hszEq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hla, Nat.mod_eq_of_lt hlb] at ht; omega
  exact List.ext_getElem hlen fun k hk1 hk2 => by
    obtain ⟨R1, hc1⟩ := bytes_get_cell hk1 (by omega)
      (F := cell64 (p + 8#64) (BitVec.ofNat 64 (sa.length + 1)) ⋆ F1) (by fperm hm1)
    obtain ⟨R2, hc2⟩ := bytes_get_cell hk2 (by omega)
      (F := cell64 (p + 8#64) (BitVec.ofNat 64 (sb.length + 1)) ⋆ F2) (by fperm hm2)
    exact UInt8.eq_of_toBitVec_eq (c8_det hc1 hc2)

private theorem bi_toU8_inj {a b : LkBinderInfo} (h : a.toU8 = b.toU8) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

private theorem expr_mem_hdr_tag {NatAt : BitVec 64 → Nat → Prop} {IntAt : BitVec 64 → Int → Prop}
    {m : Mem 64} {p : BitVec 64} {e : LkExpr} (he : lkExprMemAt NatAt IntAt m e p) :
    ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
      hdr.tag.setWidth 32 = lkExprTag e ∧ (LeanObjHdr.bytesRep.atPtr p hdr ⋆ R) m := by
  cases e with
  | bvar _ =>
    rcases he with ⟨_, _, hdr, _, _, ht, _, hm, _⟩; exact ⟨hdr, _, by rw [ht]; rfl, by fperm hm⟩
  | fvar _ | mvar _ | sort _ | lit _ =>
    rcases he with ⟨_, hdr, _, _, ht, _, hm, _⟩; exact ⟨hdr, _, by rw [ht]; rfl, by fperm hm⟩
  | const _ _ | app _ _ | mdata _ _ =>
    rcases he with ⟨_, hdr, _, _, _, ht, _, hm, _⟩; exact ⟨hdr, _, by rw [ht]; rfl, by fperm hm⟩
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
    rcases he with ⟨_, hdr, _, _, _, _, ht, _, hm, _⟩; exact ⟨hdr, _, by rw [ht]; rfl, by fperm hm⟩
  | letE _ _ _ _ _ =>
    rcases he with ⟨_, hdr, _, _, _, _, _, ht, _, hm, _⟩
    exact ⟨hdr, _, by rw [ht]; rfl, by fperm hm⟩

private theorem dv_mem_tag {NatAt : BitVec 64 → Nat → Prop} {m : Mem 64}
    {p : BitVec 64} {v : LkDataValue} (hv : lkDataValueMemAt NatAt (fun _ _ => False) m v p) :
    ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ R) m ∧
      match v with
      | .ofString _ => hdr.tag = 0#8
      | .ofBool _ => hdr.tag = 1#8
      | .ofName _ => hdr.tag = 2#8
      | .ofNat _ => hdr.tag = 3#8
      | .ofInt _ => False
      | .ofSyntax _ => hdr.tag = 5#8 := by
  cases v with
  | ofString _ => rcases hv with ⟨_, hdr, _, _, ht, hm, _⟩; exact ⟨hdr, _, by fperm hm, ht⟩
  | ofBool _ => rcases hv with ⟨_, hdr, _, ht, hm⟩; exact ⟨hdr, _, by fperm hm, ht⟩
  | ofName _ => rcases hv with ⟨_, hdr, _, _, ht, hm, _⟩; exact ⟨hdr, _, by fperm hm, ht⟩
  | ofNat _ => rcases hv with ⟨_, hdr, _, _, ht, hm, _⟩; exact ⟨hdr, _, by fperm hm, ht⟩
  | ofInt _ => rcases hv with ⟨_, _, _, _, _, _, hf⟩; exact False.elim hf
  | ofSyntax _ => rcases hv with ⟨_, hdr, _, _, ht, hm, _⟩; exact ⟨hdr, _, by fperm hm, ht⟩

private theorem dv_mem_det_no_syntax {NatAt : BitVec 64 → Nat → Prop} {m : Mem 64}
    (hNatDet : ∀ p k1 k2, NatAt p k1 → NatAt p k2 → k1 = k2)
    {p : BitVec 64} {v1 v2 : LkDataValue}
    (h1 : lkDataValueMemAt NatAt (fun _ _ => False) m v1 p)
    (h2 : lkDataValueMemAt NatAt (fun _ _ => False) m v2 p)
    (hns1 : ∀ s, v1 = .ofSyntax s → s = .missing)
    (hns2 : ∀ s, v2 = .ofSyntax s → s = .missing) : v1 = v2 := by
  have hNmDet := lkNameMemDet_of_nat_det (m := m) hNatDet
  obtain ⟨hdr1, _, hm1, ht1⟩ := dv_mem_tag h1
  obtain ⟨hdr2, _, hm2, ht2⟩ := dv_mem_tag h2
  have hteq : hdr1.tag = hdr2.tag := hdr_tag_det hm1 hm2
  cases v1 <;> cases v2
  all_goals try (rw [ht1, ht2] at hteq; cases hteq)
  all_goals try exact False.elim ht1
  all_goals try exact False.elim ht2
  · rcases h1 with ⟨_, _, sp1, _, _, hm1', hs1⟩
    rcases h2 with ⟨_, _, sp2, _, _, hm2', hs2⟩
    have hsp : sp1 = sp2 := c64_det (by fperm hm1') (by fperm hm2')
    subst hsp; rw [str_mem_det hs1 hs2]
  · rename_i b1 b2
    rcases h1 with ⟨_, _, _, _, hm1'⟩; rcases h2 with ⟨_, _, _, _, hm2'⟩
    have hb : (if b1 then (1#8 : BitVec 8) else 0#8) = if b2 then 1#8 else 0#8 :=
      c8_det (by fperm hm1') (by fperm hm2')
    cases b1 <;> cases b2 <;> simp at hb <;> rfl
  · rcases h1 with ⟨_, _, np1, _, _, hm1', hn1⟩
    rcases h2 with ⟨_, _, np2, _, _, hm2', hn2⟩
    have hnp : np1 = np2 := c64_det (by fperm hm1') (by fperm hm2')
    subst hnp; rw [hNmDet _ _ _ hn1 hn2]
  · rcases h1 with ⟨_, _, np1, _, _, hm1', hn1⟩
    rcases h2 with ⟨_, _, np2, _, _, hm2', hn2⟩
    have hnp : np1 = np2 := c64_det (by fperm hm1') (by fperm hm2')
    subst hnp; rw [hNatDet _ _ _ hn1 hn2]
  · rename_i s1 s2; rw [hns1 s1 rfl, hns2 s2 rfl]

private theorem mdata_mem_det_no_syntax {NatAt : BitVec 64 → Nat → Prop} {m : Mem 64}
    (hNatDet : ∀ p k1 k2, NatAt p k1 → NatAt p k2 → k1 = k2) :
    ∀ {md1 md2 : LkMData} {mp : BitVec 64},
      lkMDataMemAt NatAt (fun _ _ => False) m md1 mp →
      lkMDataMemAt NatAt (fun _ _ => False) m md2 mp →
      (∀ k s, (k, .ofSyntax s) ∈ md1 → s = .missing) →
      (∀ k s, (k, .ofSyntax s) ∈ md2 → s = .missing) →
      md1 = md2
  | [], [], _, _, _, _, _ => rfl
  | [], _ :: _, _, h1, h2, _, _ => by subst h1; exact absurd h2.1 (by decide)
  | _ :: _, [], _, h1, h2, _, _ => by subst h2; exact absurd h1.1 (by decide)
  | (k1, v1) :: xs, (k2, v2) :: ys, mp, h1, h2, hns1, hns2 => by
    have hNmDet := lkNameMemDet_of_nat_det (m := m) hNatDet
    rcases h1 with ⟨_, _, hp1, tp1, _, _, hm1, ⟨_, _, kp1, vp1, _, hme1, hk1, hv1⟩, htl1⟩
    rcases h2 with ⟨_, _, hp2, tp2, _, _, hm2, ⟨_, _, kp2, vp2, _, hme2, hk2, hv2⟩, htl2⟩
    have hhp : hp1 = hp2 := c64_det (by fperm hm1) (by fperm hm2)
    have htp : tp1 = tp2 := c64_det (by fperm hm1) (by fperm hm2)
    subst hhp; subst htp
    have hkp : kp1 = kp2 := c64_det (by fperm hme1) (by fperm hme2)
    have hvp : vp1 = vp2 := c64_det (by fperm hme1) (by fperm hme2)
    subst hkp; subst hvp
    have hkEq : k1 = k2 := hNmDet _ _ _ hk1 hk2
    have hvEq : v1 = v2 := dv_mem_det_no_syntax hNatDet hv1 hv2
      (fun s hs => hns1 k1 s (hs ▸ List.mem_cons_self))
      (fun s hs => hns2 k2 s (hs ▸ List.mem_cons_self))
    have htlEq := mdata_mem_det_no_syntax hNatDet htl1 htl2
      (fun k s hm => hns1 k s (List.mem_cons_of_mem _ hm))
      (fun k s hm => hns2 k s (List.mem_cons_of_mem _ hm))
    rw [hkEq, hvEq, htlEq]

private theorem list_mem_det {α : Type} {Elem : BitVec 64 → α → Prop} {m : Mem 64} :
    ∀ {p : BitVec 64} {xs ys : List α},
      lkListMemAt Elem m xs p → lkListMemAt Elem m ys p →
      (∀ q a b, Elem q a → Elem q b → a = b) → xs = ys
  | _, [], [], _, _, _ => rfl
  | _, [], _ :: _, h1, h2, _ => by subst h1; exact absurd h2.1 (by decide)
  | _, _ :: _, [], h1, h2, _ => by subst h2; exact absurd h1.1 (by decide)
  | _, x :: xs, y :: ys, h1, h2, hdet => by
    rcases h1 with ⟨_, _, hp1, tp1, _, _, hm1, hx, hxs⟩
    rcases h2 with ⟨_, _, hp2, tp2, _, _, hm2, hy, hys⟩
    have hhp : hp1 = hp2 := c64_det (by fperm hm1) (by fperm hm2)
    have htp : tp1 = tp2 := c64_det (by fperm hm1) (by fperm hm2)
    subst hhp; subst htp
    rw [hdet hp1 x y hx hy, list_mem_det hxs hys hdet]

public section

/-- Full `Core.LkExprMemDet NatAt (fun _ _ => False) m` across all 12 `LkExpr` constructors from
functional `NatAt` and sharp `LkNoNonMissingSyntaxMData NatAt m`. -/
theorem lkExprMemDet_of_no_nonmissing_syntax {NatAt : BitVec 64 → Nat → Prop} {m : Mem 64}
    (hNatDet : ∀ p k1 k2, NatAt p k1 → NatAt p k2 → k1 = k2)
    (hNoSyn : LkNoNonMissingSyntaxMData NatAt m) :
    LkExprMemDet NatAt (fun _ _ => False) m := by
  have hNmDet := lkNameMemDet_of_nat_det (m := m) hNatDet
  have hLvDet := lkLevelMemDet_of_nat_det (m := m) hNatDet
  have hTagEq : ∀ {p : BitVec 64} {e1 e2 : LkExpr},
      lkExprMemAt NatAt (fun _ _ => False) m e1 p →
      lkExprMemAt NatAt (fun _ _ => False) m e2 p → lkExprTag e1 = lkExprTag e2 := by
    intro p e1 e2 h1 h2
    obtain ⟨hdr1, _, ht1, hm1⟩ := expr_mem_hdr_tag h1
    obtain ⟨hdr2, _, ht2, hm2⟩ := expr_mem_hdr_tag h2
    rw [← ht1, ← ht2, hdr_tag_det hm1 hm2]
  intro p e1 e2 h1 h2
  induction e1 generalizing e2 p with
  | bvar i1 =>
    have htag := hTagEq h1 h2; cases e2 <;> try (simp [lkExprTag] at htag)
    rcases h1 with ⟨_, _, _, ip1, _, _, _, hm1, hn1, _⟩
    rcases h2 with ⟨_, _, _, ip2, _, _, _, hm2, hn2, _⟩
    have hip : ip1 = ip2 := c64_det (by fperm hm1) (by fperm hm2)
    subst hip; rw [hNatDet _ _ _ hn1 hn2]
  | fvar n1 =>
    have htag := hTagEq h1 h2; cases e2 <;> try (simp [lkExprTag] at htag)
    rcases h1 with ⟨_, _, np1, _, _, _, hm1, hn1⟩
    rcases h2 with ⟨_, _, np2, _, _, _, hm2, hn2⟩
    have hnp : np1 = np2 := c64_det (by fperm hm1) (by fperm hm2)
    subst hnp; rw [hNmDet _ _ _ hn1 hn2]
  | mvar n1 =>
    have htag := hTagEq h1 h2; cases e2 <;> try (simp [lkExprTag] at htag)
    rcases h1 with ⟨_, _, np1, _, _, _, hm1, hn1⟩
    rcases h2 with ⟨_, _, np2, _, _, _, hm2, hn2⟩
    have hnp : np1 = np2 := c64_det (by fperm hm1) (by fperm hm2)
    subst hnp; rw [hNmDet _ _ _ hn1 hn2]
  | sort u1 =>
    have htag := hTagEq h1 h2; cases e2 <;> try (simp [lkExprTag] at htag)
    rcases h1 with ⟨_, _, up1, _, _, _, hm1, hu1⟩
    rcases h2 with ⟨_, _, up2, _, _, _, hm2, hu2⟩
    have hup : up1 = up2 := c64_det (by fperm hm1) (by fperm hm2)
    subst hup; rw [hLvDet _ _ _ hu1 hu2]
  | const n1 us1 =>
    have htag := hTagEq h1 h2; cases e2 <;> try (simp [lkExprTag] at htag)
    rcases h1 with ⟨_, _, np1, usp1, _, _, _, hm1, hn1, hus1⟩
    rcases h2 with ⟨_, _, np2, usp2, _, _, _, hm2, hn2, hus2⟩
    have hnp : np1 = np2 := c64_det (by fperm hm1) (by fperm hm2)
    have husp : usp1 = usp2 := c64_det (by fperm hm1) (by fperm hm2)
    subst hnp; subst husp
    have husEq := list_mem_det (Elem := fun q u => lkLevelMemAt NatAt m u q)
      hus1 hus2 (fun q u1 u2 ha hb => hLvDet q u1 u2 ha hb)
    rw [hNmDet _ _ _ hn1 hn2, husEq]
  | app f1 a1 ihf iha =>
    have htag := hTagEq h1 h2; cases e2 <;> try (simp [lkExprTag] at htag)
    rcases h1 with ⟨_, _, fp1, ap1, _, _, _, hm1, hf1, ha1⟩
    rcases h2 with ⟨_, _, fp2, ap2, _, _, _, hm2, hf2, ha2⟩
    have hfp : fp1 = fp2 := c64_det (by fperm hm1) (by fperm hm2)
    have hap : ap1 = ap2 := c64_det (by fperm hm1) (by fperm hm2)
    subst hfp; subst hap; rw [ihf fp1 _ hf1 hf2, iha ap1 _ ha1 ha2]
  | lam n1 t1 b1 bi1 iht ihb =>
    have htag := hTagEq h1 h2; cases e2 <;> try (simp [lkExprTag] at htag)
    rcases h1 with ⟨_, _, np1, tp1, bp1, _, _, _, hm1, hn1, ht1, hb1⟩
    rcases h2 with ⟨_, _, np2, tp2, bp2, _, _, _, hm2, hn2, ht2, hb2⟩
    have hnp : np1 = np2 := c64_det (by fperm hm1) (by fperm hm2)
    have htp : tp1 = tp2 := c64_det (by fperm hm1) (by fperm hm2)
    have hbp : bp1 = bp2 := c64_det (by fperm hm1) (by fperm hm2)
    have hbi := bi_toU8_inj (c8_det (by fperm hm1) (by fperm hm2))
    subst hnp; subst htp; subst hbp
    rw [hNmDet _ _ _ hn1 hn2, iht tp1 _ ht1 ht2, ihb bp1 _ hb1 hb2, hbi]
  | forallE n1 t1 b1 bi1 iht ihb =>
    have htag := hTagEq h1 h2; cases e2 <;> try (simp [lkExprTag] at htag)
    rcases h1 with ⟨_, _, np1, tp1, bp1, _, _, _, hm1, hn1, ht1, hb1⟩
    rcases h2 with ⟨_, _, np2, tp2, bp2, _, _, _, hm2, hn2, ht2, hb2⟩
    have hnp : np1 = np2 := c64_det (by fperm hm1) (by fperm hm2)
    have htp : tp1 = tp2 := c64_det (by fperm hm1) (by fperm hm2)
    have hbp : bp1 = bp2 := c64_det (by fperm hm1) (by fperm hm2)
    have hbi := bi_toU8_inj (c8_det (by fperm hm1) (by fperm hm2))
    subst hnp; subst htp; subst hbp
    rw [hNmDet _ _ _ hn1 hn2, iht tp1 _ ht1 ht2, ihb bp1 _ hb1 hb2, hbi]
  | letE n1 t1 v1 b1 nd1 iht ihv ihb =>
    have htag := hTagEq h1 h2; cases e2 <;> try (simp [lkExprTag] at htag)
    rename_i n2 t2 v2 b2 nd2
    rcases h1 with ⟨_, _, np1, tp1, vp1, bp1, _, _, _, hm1, hn1, ht1, hv1, hb1⟩
    rcases h2 with ⟨_, _, np2, tp2, vp2, bp2, _, _, _, hm2, hn2, ht2, hv2, hb2⟩
    have hnp : np1 = np2 := c64_det (by fperm hm1) (by fperm hm2)
    have htp : tp1 = tp2 := c64_det (by fperm hm1) (by fperm hm2)
    have hvp : vp1 = vp2 := c64_det (by fperm hm1) (by fperm hm2)
    have hbp : bp1 = bp2 := c64_det (by fperm hm1) (by fperm hm2)
    have hndB : (if nd1 then (1#8 : BitVec 8) else 0#8) = if nd2 then 1#8 else 0#8 :=
      c8_det (by fperm hm1) (by fperm hm2)
    have hnd : nd1 = nd2 := by cases nd1 <;> cases nd2 <;> simp at hndB <;> rfl
    subst hnp; subst htp; subst hvp; subst hbp; subst hnd
    rw [hNmDet _ _ _ hn1 hn2, iht tp1 _ ht1 ht2, ihv vp1 _ hv1 hv2, ihb bp1 _ hb1 hb2]
  | lit l1 =>
    have htag := hTagEq h1 h2; cases e2 <;> try (simp [lkExprTag] at htag)
    rcases h1 with ⟨_, _, lp1, _, _, _, hm1, hl1⟩
    rcases h2 with ⟨_, _, lp2, _, _, _, hm2, hl2⟩
    have hlp : lp1 = lp2 := c64_det (by fperm hm1) (by fperm hm2)
    subst hlp; rw [lkLiteralMemAt_det hNatDet hl1 hl2]
  | mdata md1 ch1 ih =>
    have htag := hTagEq h1 h2; cases e2 <;> try (simp [lkExprTag] at htag)
    rename_i md2 ch2
    have hns1 : ∀ k s, (k, .ofSyntax s) ∈ md1 → s = .missing :=
      fun k s hm => hNoSyn p md1 ch1 k s h1 hm
    have hns2 : ∀ k s, (k, .ofSyntax s) ∈ md2 → s = .missing :=
      fun k s hm => hNoSyn p md2 ch2 k s h2 hm
    rcases h1 with ⟨_, _, mp1, ep1, _, _, _, hm1, hmd1, hch1⟩
    rcases h2 with ⟨_, _, mp2, ep2, _, _, _, hm2, hmd2, hch2⟩
    have hmp : mp1 = mp2 := c64_det (by fperm hm1) (by fperm hm2)
    have hep : ep1 = ep2 := c64_det (by fperm hm1) (by fperm hm2)
    subst hmp; subst hep
    rw [mdata_mem_det_no_syntax hNatDet hmd1 hmd2 hns1 hns2, ih ep1 _ hch1 hch2]
  | proj sn1 i1 ch1 ih =>
    have htag := hTagEq h1 h2; cases e2 <;> try (simp [lkExprTag] at htag)
    rcases h1 with ⟨_, _, sp1, ip1, ep1, _, _, _, hm1, hsn1, hi1, hch1⟩
    rcases h2 with ⟨_, _, sp2, ip2, ep2, _, _, _, hm2, hsn2, hi2, hch2⟩
    have hsp : sp1 = sp2 := c64_det (by fperm hm1) (by fperm hm2)
    have hip : ip1 = ip2 := c64_det (by fperm hm1) (by fperm hm2)
    have hep : ep1 = ep2 := c64_det (by fperm hm1) (by fperm hm2)
    subst hsp; subst hip; subst hep
    rw [hNmDet _ _ _ hsn1 hsn2, hNatDet _ _ _ hi1 hi2, ih ep1 _ hch1 hch2]

end

#assert_std3 lkDropChildrenExtUncondSpec
#assert_std3 lkDecExtUncondSpec
#assert_std3 lk_drop_children_ext_uncond_wp
#assert_std3 lk_dec_ext_uncond_wp
#assert_std3 LkNoNonMissingSyntaxMData
#assert_std3 lkExprMemDet_of_no_nonmissing_syntax

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpDecOom
