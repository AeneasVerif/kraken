/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Examples.LeanKernel.Core.Instantiate
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermAlgExt2b
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCache
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Total-Safety Exact-RC Real-C0 Upgrades — Part 3 (`lk_expr_instantiate_lparams`)

Pure memory-safety exact-RC real-C0 WP upgrade for `lk_expr_instantiate_lparams` over
`LkTwoZoneExtInv` + `LkAlgRcState`, using `lkLevelInstantiateMsSpec` (`AlgExt2`) and
`lkLevelListInstantiateMsSpec` (`AlgExt2b`), with ZERO `f` / CIC typing preconditions and
exact `LkRcInv` + `LkHeapLeOn (HeapReach H (rcSupp R)) H H'` preservation (including OOM!).

Architecture-free (`0` ISA imports), `0` mocks, `0` `sorry`, `100%` `#assert_std3`.
-/

set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermAlgExt3

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Instantiate
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
  (bytes64_append region_sep_unpack bytes_to_region_sep bytes_u64_realloc_eq
   bytes_u64_push_split bytes_u64_push_merge)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState (SpecMono)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic (lkMDataDepth)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
  (lkDecExtCoreSpec lkTwoZoneExt_malloc_buf lkTwoZoneExt_free_buf lkTwoZoneExt_to_liveHeapInv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk (lkTwoZoneExt_realloc_buf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase (rcUnit)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  (rcAdd1 rcSupp rc_le_add1 heapReach_mono_root heapReach_of_heapLeOn LiveFootprint
   liveFootprint_reach)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
  (LkLiveObjAtH LiveLevelsIn liveLevelsIn_mono_on liveExprIn_liveObjAtH)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCache
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInstCore
  (tz_expr_tag_ok tz_expr_unsh_ok tz_ctor_get_ok cacheBaseExtD allocMap_er_ins_d)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermAlgExt2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermAlgExt2b
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcTotalTermAlgExt3 leaked arch imports: {arch.toList}"

/-! ## 1. Pure Memory-Safety `LkRepCacheBuf` & `lk_expr_update_*` Helpers -/

local fc_simp_set! wpU3 := [
  op1_eq_mk, op2_eq_mk, op3_eq_mk,
  wp_let_copy_eq, wp_let_add_eq, wp_let_sub_eq, wp_let_mul_eq, wp_let_and_eq, wp_let_or_eq,
  wp_let_shl_eq, wp_let_lshr_eq, wp_let_cmp_eq, wp_let_zext_eq, wp_let_trunc_eq,
  wp_load, wp_store, wp_jnz, wp_jump, wp_ret,
  OpCode.eq, OpCode.ne, OpCode.ult, OpCode.ule, OpCode.ugt, OpCode.uge,
  vals_nil, vals_cons, Arg.val_var, Arg.val_imm, Blocks.get_here, Blocks.get_there,
  evalBits_eq_beq, evalBits_ne_bne, evalBits_ult_eq, evalBits_ule_eq, evalBits_ugt_eq,
  evalBits_uge_eq, evalBool_eq_beq, evalBool_ne_bne, evalBool_ult_eq, evalBool_ule_eq,
  evalBool_ugt_eq, evalBool_uge_eq, lift1, lift2, liftCmp, shl_three, cast_eq,
  Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
  true_and, and_true, false_implies, true_implies, Option.some.injEq, exists_eq_left',
  decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, bne_iff_ne, ne_eq,
  Bool.not_eq_true, beq_eq_false_iff_ne, bne_eq_false_iff_eq, beq_self_eq_true,
  BitVec.reduceToNat, Nat.reduceMod, Nat.reduceLeDiff
]

private theorem jnz_t3 {b : Bool} {P Q : Prop} (hb : b = true) (hp : P) :
    (b = true → P) ∧ (b = false → Q) := ⟨fun _ => hp, fun h => (by rw [hb] at h; cases h)⟩
private theorem jnz_f3 {b : Bool} {P Q : Prop} (hb : b = false) (hq : Q) :
    (b = true → P) ∧ (b = false → Q) := ⟨fun h => (by rw [hb] at h; cases h), fun _ => hq⟩
private theorem jnz_p3 {P A B : Prop} (hp : P) (ha : A) : (P → A) ∧ (¬P → B) :=
  ⟨fun _ => ha, fun h => absurd hp h⟩
private theorem jnz_np3 {P A B : Prop} (hp : ¬P) (hb : B) : (P → A) ∧ (¬P → B) :=
  ⟨fun h => absurd h hp, fun _ => hb⟩

private theorem wp_fwd_join3 {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {b : Tup Val ts → Expr Val Cont rs} {entry : Tup Cont [ts] → Expr Val Cont rs}
    (h : ∀ J : Cont ts, (∀ xs ml, wp Γ Q X (b xs) ml → J xs ml) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [ts]) (fun _ => .cons b .nil) entry) m :=
  wp_join_group (fun xs ml => wp Γ Q X (b xs) ml) (fun _ _ _ hb => hb) h

public theorem step_trans3 {M : Nat} {H0 H1 H2 : LkHeapMap} {R0 R1 : BitVec 64 → Nat}
    (hSt0 : LkAlgRcState M H0 R0) (hRle : ∀ p, R0 p ≤ R1 p)
    (h01 : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1)
    (h12 : LkHeapLeOn (HeapReach H1 (rcSupp R1)) H1 H2) :
    LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H2 := by
  have hfp : LiveFootprint H0 (HeapReach H0 (rcSupp R0)) :=
    liveFootprint_reach hSt0.2.1 hSt0.2.2.2.2.2.2.2
  have h12' : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H1 H2 :=
    h12.anti fun q hq =>
      heapReach_mono_root (fun x hx => by unfold rcSupp at *; have := hRle x; omega) q
        (heapReach_of_heapLeOn hfp h01 (fun _ h => TwoZoneReach.root h) q hq)
  exact h01.trans h12'

public theorem reach_step3 {M : Nat} {H0 H1 : LkHeapMap} {R0 R1 : BitVec 64 → Nat}
    {p : BitVec 64} (hSt0 : LkAlgRcState M H0 R0) (hRle : ∀ q, R0 q ≤ R1 q)
    (h01 : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1)
    (hp : HeapReach H0 (rcSupp R0) p) : HeapReach H1 (rcSupp R1) p :=
  heapReach_mono_root (fun x hx => by unfold rcSupp at *; have := hRle x; omega) p
    (heapReach_of_heapLeOn (liveFootprint_reach hSt0.2.1 hSt0.2.2.2.2.2.2.2) h01
      (fun _ h => TwoZoneReach.root h) p hp)

public theorem reach_child_back3 {M : Nat} {H0 H : LkHeapMap} {R0 : BitVec 64 → Nat}
    {p c : BitVec 64} {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (hSt0 : LkAlgRcState M H0 R0) (h01 : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H)
    (hpR : HeapReach H0 (rcSupp R0) p)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) (hmem : c ∈ objs) :
    HeapReach H0 (rcSupp R0) c := by
  have hlive0 := (liveFootprint_reach hSt0.2.1 hSt0.2.2.2.2.2.2.2).1 p hpR
  rcases hlive0 with h0 | hsc | ⟨o0, ho0⟩
  · exact absurd h0 hc.1
  · rw [hc.2.1] at hsc; cases hsc
  · rcases hc with ⟨hp0, hns, ⟨o1, ho1, ht1, hot1, hp1⟩ | ⟨_, hp, _⟩⟩
    · obtain ⟨o0', ho0', hpe', ht', hot', _⟩ := h01 p o0 hpR ho0
      have := Option.some.inj (ho0'.symm.trans ho1); subst this
      exact TwoZoneReach.step hpR (Or.inl ⟨tag, objs, sc,
        ⟨hp0, hns, Or.inl ⟨o0, ho0, by rw [← ht']; exact ht1,
          by rw [← hot']; exact hot1, hpe'.symm.trans hp1⟩⟩, hmem⟩)
    · cases hp

public theorem tz_expr_has_lp_ok {M : Nat} {rt p : BitVec 64} {e : LkExpr}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost} (hSt : LkAlgRcState M H R) (he : LiveExprIn H p e)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : Q (if e.structHasLevelParam then 1#32 else 0#32, ()) m) :
    lkExprHasLevelParamSpec (p, ()) m Q X := by
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1
  obtain ⟨hdr, R0, hmem⟩ := lkLiveHeapInv_extract_expr_data hinv he
  have hlp := (lkExpr_data_invariant e (liveExprIn_bvarBounded he)).2.2.2.2.1
  exact ⟨hdr, e.data, R0, hmem, by dsimp only; rw [hlp]; exact hQ⟩

public theorem liveNameIn_liveObjAt3 {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : LkLiveObjAtH H p := by
  cases nm with
  | anonymous => rw [h]; exact Or.inr (Or.inl (by decide))
  | str _ _ | num _ _ =>
    rcases h with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp

private theorem liveNatIn_liveObjAt3 {H : LkHeapMap} {p : BitVec 64} {n : Nat}
    (h : LiveNatIn H p n) : LkLiveObjAtH H p := by
  rcases h with h1 | h2
  · rcases h1 with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, ho, _⟩
    · exact Or.inr (Or.inl (by unfold lkBox isTaggedScalar; simp [BitVec.and_or_distrib_right]))
    · exact Or.inr (Or.inr ⟨_, ho⟩)
  · rcases h2 with ⟨_, _, _, _, hpo, _⟩; cases hpo

private theorem cell_to_reg8_3 {p v : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 p v ⋆ F) m) : (region p 8 ⋆ F) m :=
  sep_mono (fun _ hc => bytes_to_region hc) h

private theorem cell_to_reg4_3 {p : BitVec 64} {v : BitVec 32} {F : Mem 64 → Prop} {m : Mem 64}
    (h : (cell (t := i32) p v ⋆ F) m) : (region p 4 ⋆ F) m :=
  sep_mono (fun _ hc => bytes_to_region hc) h

private theorem craw_reg408_3 {craw a b c : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    (h : (region craw 384 ⋆ cell64 (craw + 384#64) a ⋆ cell64 (craw + 392#64) b ⋆
      cell64 (craw + 400#64) c ⋆ P) m) : (region craw 408 ⋆ P) m := by
  have h1 := cell_to_reg8_3 (by fperm h : (cell64 (craw + 384#64) a ⋆ _) m)
  have h2 := cell_to_reg8_3 (by fperm h1 : (cell64 (craw + 392#64) b ⋆ _) m)
  have h3 := cell_to_reg8_3 (by fperm h2 : (cell64 (craw + 400#64) c ⋆ _) m)
  have m1 : (region craw 392 ⋆ region (craw + 392#64) 8 ⋆ region (craw + 400#64) 8 ⋆ P) m := by
    have t : ((region craw 384 ⋆ region (craw + 384#64) 8) ⋆
        (region (craw + 392#64) 8 ⋆ region (craw + 400#64) 8 ⋆ P)) m := by fperm h3
    rw [region_merge_eq (by decide : 384 + 8 = 392) (by decide)] at t; fperm t
  have m2 : (region craw 400 ⋆ region (craw + 400#64) 8 ⋆ P) m := by
    have t : ((region craw 392 ⋆ region (craw + 392#64) 8) ⋆
        (region (craw + 400#64) 8 ⋆ P)) m := by fperm m1
    rw [region_merge_eq (by decide : 392 + 8 = 400) (by decide)] at t; fperm t
  have m3 : ((region craw 400 ⋆ region (craw + 400#64) 8) ⋆ P) m := by fperm m2
  rw [region_merge_eq (by decide : 400 + 8 = 408) (by decide)] at m3; exact m3

private theorem lkRepEntry_to_reg24_3 {p : BitVec 64} {e : LkRepEntryVal} {F : Mem 64 → Prop}
    {m : Mem 64} (h : (e.atPtr p ⋆ F) m) : (region p 24 ⋆ F) m := by
  unfold LkRepEntryVal.atPtr at h
  have h1 := cell_to_reg8_3 (by fperm h : (cell64 p e.key ⋆ _) m)
  have h2 := cell_to_reg4_3 (by fperm h1 : (cell (t := i32) (p + 8#64) e.offset ⋆ _) m)
  have h3 := cell_to_reg4_3 (by fperm h2 : (cell (t := i32) (p + 12#64) e.pad ⋆ _) m)
  have h4 := cell_to_reg8_3 (by fperm h3 : (cell64 (p + 16#64) e.val ⋆ _) m)
  have m1 : (region p 12 ⋆ region (p + 12#64) 4 ⋆ region (p + 16#64) 8 ⋆ F) m := by
    have t : ((region p 8 ⋆ region (p + 8#64) 4) ⋆
        (region (p + 12#64) 4 ⋆ region (p + 16#64) 8 ⋆ F)) m := by fperm h4
    rw [region_merge_eq (by decide : 8 + 4 = 12) (by decide)] at t; fperm t
  have m2 : (region p 16 ⋆ region (p + 16#64) 8 ⋆ F) m := by
    have t : ((region p 12 ⋆ region (p + 12#64) 4) ⋆ (region (p + 16#64) 8 ⋆ F)) m := by fperm m1
    rw [region_merge_eq (by decide : 12 + 4 = 16) (by decide)] at t; fperm t
  have m3 : ((region p 16 ⋆ region (p + 16#64) 8) ⋆ F) m := by fperm m2
  rw [region_merge_eq (by decide : 16 + 8 = 24) (by decide)] at m3; exact m3

private theorem lkRepEntriesMem_to_reg_3 : ∀ {p : BitVec 64} {xs : List LkRepEntryVal}
    {F : Mem 64 → Prop} {m : Mem 64}, xs.length * 24 ≤ 2 ^ 64 →
    (lkRepEntriesMem p xs ⋆ F) m → (region p (xs.length * 24) ⋆ F) m
  | p, [], F, m, _, hm => by
    unfold lkRepEntriesMem at hm; rw [emp_sep] at hm; simp only [List.length_nil, Nat.zero_mul]
    rw [region_zero, emp_sep]; exact hm
  | p, x :: xs, F, m, hle, hm => by
    unfold lkRepEntriesMem at hm
    have h1 := lkRepEntry_to_reg24_3 (by fperm hm : (x.atPtr p ⋆ _) m)
    have h2 := lkRepEntriesMem_to_reg_3 (p := p + 24#64) (xs := xs) (by simp at hle; omega)
      (by fperm h1 : (lkRepEntriesMem (p + 24#64) xs ⋆ (region p 24 ⋆ F)) m)
    have h3 : ((region p 24 ⋆ region (p + 24#64) (xs.length * 24)) ⋆ F) m := by fperm h2
    rw [region_merge_eq (n := (x :: xs).length * 24) (by simp; omega) hle] at h3; exact h3

private theorem lkRepSlotRc_rep_zero3 : ∀ (n : Nat) (q : BitVec 64),
    lkRepSlotRc (List.replicate n ⟨0#64, 0#32, 0#32, 1#64⟩) q = 0
  | 0, _ => rfl
  | k + 1, q => by simp [List.replicate_succ, lkRepSlotRc, lkRepSlotRc_rep_zero3 k q]

private theorem lkRepSlotRc_set_zero3 : ∀ {xs : List LkRepEntryVal} {idx : Nat}
    {ent : LkRepEntryVal}, (h : idx < xs.length) → (xs[idx]'h).key = 0#64 → ∀ q,
    lkRepSlotRc (xs.set idx ent) q =
      lkRepSlotRc xs q + (if ent.key = 0#64 then 0 else rcUnit ent.val q)
  | [], _, _, h, _, _ => by cases h
  | x :: xs, 0, ent, _, hk0, q => by
    dsimp only [List.getElem_cons_zero] at hk0
    simp only [List.set_cons_zero, lkRepSlotRc, hk0, ↓reduceIte]; omega
  | x :: xs, k + 1, ent, h, hk0, q => by
    simp only [List.set_cons_succ, lkRepSlotRc]
    rw [lkRepSlotRc_set_zero3 (Nat.lt_of_succ_lt_succ h) hk0 q]; omega

private theorem list_mem_set3 {α : Type} : ∀ {xs : List α} {idx : Nat} {v x : α},
    x ∈ xs.set idx v → x ∈ xs ∨ x = v
  | [], _, _, _, h => by simp at h
  | a :: as, 0, v, x, h => by
    simp only [List.set_cons_zero, List.mem_cons] at h
    rcases h with rfl | htl; exact Or.inr rfl; exact Or.inl (List.mem_cons_of_mem a htl)
  | a :: as, k + 1, v, x, h => by
    simp only [List.set_cons_succ, List.mem_cons] at h
    rcases h with rfl | htl
    · exact Or.inl List.mem_cons_self
    · exact (list_mem_set3 htl).imp (List.mem_cons_of_mem a) id

private theorem lkRepProbeInsert_some_none3 {slots : List LkRepEntryVal} {mask : Nat}
    {key : BitVec 64} {off : BitVec 32} :
    ∀ {idx fuel j : Nat}, lkRepProbeInsert slots mask key off idx fuel = some (j, none) →
      ∃ hlt : j < slots.length, (slots[j]'hlt).key = 0#64 := by
  intro idx fuel; induction fuel generalizing idx with
  | zero => intro j h; simp [lkRepProbeInsert] at h
  | succ fl ih =>
    intro j h; unfold lkRepProbeInsert at h
    cases hg : slots[idx]? with
    | none => rw [hg] at h; cases h
    | some ent =>
      rw [hg] at h; dsimp only at h
      have hlt : idx < slots.length := by
        cases Nat.lt_or_ge idx slots.length with
        | inl h1 => exact h1
        | inr h2 => rw [List.getElem?_eq_none h2] at hg; cases hg
      have hent : slots[idx]'hlt = ent :=
        Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hg)
      by_cases hk0 : ent.key = 0#64
      · rw [ite_eq_left hk0] at h
        have hj : idx = j := congrArg Prod.fst (Option.some.inj h)
        subst hj; exact ⟨hlt, hent.symm ▸ hk0⟩
      · rw [ite_eq_right hk0] at h
        by_cases hm : ent.key = key ∧ ent.offset = off
        · rw [ite_eq_left hm] at h; cases h
        · rw [ite_eq_right hm] at h; exact ih h

/-- Pure memory-safety well-formedness of `LkRepCacheBuf craw` (`0` `f`!): every non-empty
cache slot `(key, val)` maps a `HeapReach H0 (rcSupp R0)` expression `key` to a live expression
`val` whose `lkMDataDepth` does not exceed `key`'s! -/
@[expose] public def MsRepCacheWf {craw : BitVec 64} (cb : LkRepCacheBuf craw) (ext : AllocMap)
    (H0 H : LkHeapMap) (R0 : BitVec 64 → Nat) : Prop :=
  cb.mask.toNat + 1 = cb.slots.length ∧
  (∃ k, cb.slots.length = 2 ^ k) ∧ 16 ≤ cb.slots.length ∧ cb.slots.length ≤ 0x04000000 ∧
  cb.es ≠ 0#64 ∧
  (cb.es = craw → cb.slots.length = 16) ∧
  (cb.es ≠ craw → cb.slots.length * 24 ≤ cb.spilledCap ∧ cb.spilledCap < 2 ^ 64 ∧
    ext cb.es = some cb.spilledCap) ∧
  (∀ ent ∈ cb.slots, ent.key ≠ 0#64 →
    ∃ kE rE, LiveExprIn H0 ent.key kE ∧ HeapReach H0 (rcSupp R0) ent.key ∧
      LiveExprIn H ent.val rE ∧ lkMDataDepth rE ≤ lkMDataDepth kE)

public theorem msRepCacheWf_step {craw : BitVec 64} {cb : LkRepCacheBuf craw}
    {ext : AllocMap} {H0 H1 H2 : LkHeapMap} {R0 Rcur : BitVec 64 → Nat}
    (hRle : ∀ q, lkRepSlotRc cb.slots q ≤ Rcur q)
    (h12 : LkHeapLeOn (HeapReach H1 (rcSupp Rcur)) H1 H2)
    (hwf : MsRepCacheWf cb ext H0 H1 R0) : MsRepCacheWf cb ext H0 H2 R0 := by
  have hrcGe : ∀ (xs : List LkRepEntryVal) (ent : LkRepEntryVal),
      ent ∈ xs → ent.key ≠ 0#64 → 0 < lkRepSlotRc xs ent.val := fun xs ent => by
    induction xs with
    | nil => intro h; cases h
    | cons x xs ih =>
      intro hmem hk; simp only [List.mem_cons] at hmem; unfold lkRepSlotRc
      rcases hmem with rfl | htl
      · rw [ite_eq_right hk]; unfold rcUnit; rw [ite_eq_left rfl]; omega
      · have := ih htl hk; omega
  rcases hwf with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, fun ent hmem hk => ?_⟩
  obtain ⟨kE, rE, hk0, hRk, hv1, hmd⟩ := h8 ent hmem hk
  have hRv : HeapReach H1 (rcSupp Rcur) ent.val := TwoZoneReach.root (by
    unfold rcSupp; have := hrcGe cb.slots ent hmem hk; have := hRle ent.val; omega)
  exact ⟨kE, rE, hk0, hRk, liveExprIn_mono_on h12 (heapClosed_reach H1 _) hRv hv1, hmd⟩

public theorem msRepCache_init {craw : BitVec 64} {H0 H : LkHeapMap} {R0 : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []} {X : XPost}
    (hcraw0 : craw ≠ 0#64) (hm : (region craw 408 ⋆ F) m)
    (hQ : ∀ cb0 : LkRepCacheBuf craw, cb0.es = craw →
      (∀ q, lkRepSlotRc cb0.slots q = 0) →
      MsRepCacheWf cb0 ext H0 H R0 → ∀ m', (cb0.mem ⋆ F) m' → Q () m') :
    lkRepCacheInitSpec (craw, ()) m Q X := by
  dsimp only [lkRepCacheInitSpec]; refine ⟨F, hm, fun m' hm' => ?_⟩
  let cb0 : LkRepCacheBuf craw := ⟨craw, 15#64, 0#64, List.replicate 16 ⟨0#64, 0#32, 0#32, 1#64⟩, 0⟩
  have hmem : (cb0.mem ⋆ F) m' := by
    unfold LkRepCacheBuf.mem; unfold lkRepCacheInlineMem at hm'
    rcases sep_pure_l.mp hm' with ⟨_, hm''⟩; dsimp only [cb0]; rw [ite_eq_left rfl]; fperm hm''
  exact hQ cb0 rfl (lkRepSlotRc_rep_zero3 16)
    ⟨by dsimp only [cb0]; decide, ⟨4, by dsimp only [cb0]; decide⟩,
      by dsimp only [cb0]; decide, by dsimp only [cb0]; decide, hcraw0, fun _ => rfl,
      fun h => absurd rfl h,
      fun ent he hk => by rw [List.mem_replicate] at he; rw [he.2] at hk; exact absurd rfl hk⟩
    m' hmem

public theorem msRepCache_lookup {craw key : BitVec 64} {off : BitVec 32}
    {H0 H : LkHeapMap} {R0 : BitVec 64 → Nat} {ext : AllocMap} {cb : LkRepCacheBuf craw}
    {e : LkExpr} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwfH : LkHeapWf H) (h01 : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H)
    (hcb : MsRepCacheWf cb ext H0 H R0) (he : LiveExprIn H key e)
    (hm : (cb.mem ⋆ F) m)
    (hQ : ∀ r, (r = 0#64 ∨ (r ≠ 0#64 ∧
        ∃ rE, LiveExprIn H r rE ∧ lkMDataDepth rE ≤ lkMDataDepth e)) →
      Q (r, ()) m) :
    lkRepCacheLookupSpec (craw, key, off, ()) m Q X := by
  have hk0 : key ≠ 0#64 := (liveExprIn_heap_some he).1
  dsimp only [lkRepCacheLookupSpec]; rw [ite_eq_right hk0]
  have hmem : ∃ R, (cell64 (craw + 384#64) cb.es ⋆ cell64 (craw + 392#64) cb.mask ⋆
      cell64 (craw + 400#64) cb.len ⋆ lkRepEntriesMem cb.es cb.slots ⋆ R) m := by
    unfold LkRepCacheBuf.mem at hm; by_cases hc : cb.es = craw
    · rw [ite_eq_left hc] at hm
      have h1 : lkRepEntriesMem craw cb.slots = lkRepEntriesMem cb.es cb.slots :=
        congrArg (fun x => lkRepEntriesMem x cb.slots) hc.symm
      rw [h1] at hm; exact ⟨F, by fperm hm⟩
    · rw [ite_eq_right hc] at hm; exact ⟨_, by fperm hm⟩
  obtain ⟨R, hR⟩ := hmem
  refine ⟨cb.es, cb.mask, cb.len, cb.slots, R, hcb.1, by have := hcb.2.2.2.1; omega, hR, ?_⟩
  have hprobe : ∀ (idx fuel : Nat),
      let r := lkRepProbeLookup cb.slots cb.mask.toNat key off idx fuel
      r = 0#64 ∨ (r ≠ 0#64 ∧ ∃ rE, LiveExprIn H r rE ∧ lkMDataDepth rE ≤ lkMDataDepth e) := by
    intro idx fuel; induction fuel generalizing idx with
    | zero => exact Or.inl rfl
    | succ fl ih =>
      dsimp only [lkRepProbeLookup]
      cases hg : cb.slots[idx]? with
      | none => exact Or.inl rfl
      | some ent =>
        dsimp only; by_cases h0 : ent.key = 0#64
        · rw [ite_eq_left h0]; exact Or.inl rfl
        · rw [ite_eq_right h0]; by_cases hm : ent.key = key ∧ ent.offset = off
          · rw [ite_eq_left hm]
            have hmemE : ent ∈ cb.slots := List.mem_of_getElem? hg
            obtain ⟨kE, rE, hk0', hRk, hv, hmd⟩ := hcb.2.2.2.2.2.2.2 ent hmemE h0
            have hkH : LiveExprIn H key kE :=
              hm.1 ▸ liveExprIn_mono_on h01 (heapClosed_reach H0 _) hRk hk0'
            have heq := liveExprIn_func hwfH hkH he; subst heq
            exact Or.inr ⟨(liveExprIn_heap_some hv).1, rE, hv, hmd⟩
          · rw [ite_eq_right hm]; exact ih _
  exact hQ _ (hprobe _ _)

public theorem msRepCache_insert {M : Nat} {rt craw key val : BitVec 64} {off : BitVec 32}
    {H0 H : LkHeapMap} {R0 R : BitVec 64 → Nat} {ext : AllocMap} {cb : LkRepCacheBuf craw}
    {e rE : LkExpr} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hcExt : ext craw ≠ none)
    (hFrSpill : cb.es ≠ craw → LkExtFramed (ext.erase cb.es)
      (region craw 384 ⋆ cell64 (craw + 384#64) cb.es ⋆ cell64 (craw + 392#64) cb.mask ⋆
       cell64 (craw + 400#64) cb.len ⋆ F))
    (hSt : LkAlgRcState M H (fun q => R q + lkRepSlotRc cb.slots q))
    (hcb : MsRepCacheWf cb ext H0 H R0)
    (he0 : LiveExprIn H0 key e) (hRkey : HeapReach H0 (rcSupp R0) key)
    (hv : LiveExprIn H val rE) (hmd : lkMDataDepth rE ≤ lkMDataDepth e)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cb.mem ⋆ F) m)
    (hQ : ∀ r H' ext' (cb' : LkRepCacheBuf craw) m',
      H ⊆_heap H' →
      ((cb'.es = cb.es ∧ ext' = ext) ∨
        (cb'.es ≠ craw ∧ ext cb'.es = none ∧
         ext' = (if cb.es = craw then ext else ext.erase cb.es).insert cb'.es cb'.spilledCap)) →
      MsRepCacheWf cb' ext' H0 H' R0 →
      LkAlgRcState M H' (fun q => R q + lkRepSlotRc cb'.slots q) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ cb'.mem ⋆ F) m' → Q (r, ()) m') :
    lkRepCacheInsertRcSpec (rt, craw, key, off, val, ()) m Q X := by
  have hk0 : key ≠ 0#64 := (liveExprIn_heap_some he0).1
  dsimp only [lkRepCacheInsertRcSpec]; rw [ite_eq_right hk0]
  have hAfter : ∀ (ext1 : AllocMap) (cb1 : LkRepCacheBuf craw) (m1 : Mem 64),
      ((cb1.es = cb.es ∧ ext1 = ext) ∨
        (cb1.es ≠ craw ∧ ext cb1.es = none ∧
         ext1 = (if cb.es = craw then ext else ext.erase cb.es).insert cb1.es cb1.spilledCap)) →
      MsRepCacheWf cb1 ext1 H0 H R0 →
      (∀ q, lkRepSlotRc cb1.slots q = lkRepSlotRc cb.slots q) →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext1 ⋆ cb1.mem ⋆ F) m1 →
      lkRepInsertAfterGrowRcSpec rt craw key off val m1 Q :=
    fun ext1 cb1 m1 hExt1 hcb1 hRc1 hm1 => by
    let R1 : Mem 64 → Prop :=
      if cb1.es = craw then F
      else region craw 384 ⋆
        region (cb1.es + BitVec.ofNat 64 (cb1.slots.length * 24))
          (cb1.spilledCap - cb1.slots.length * 24) ⋆ F
    have hsp1 : ∀ {H' : LkHeapMap} {slots' : List LkRepEntryVal} {len' : BitVec 64} {m'},
        slots'.length = cb1.slots.length →
        ((LkTwoZoneExtInv rt H' LkPersistMap.empty ext1 ⋆
          ({ cb1 with slots := slots', len := len' } : LkRepCacheBuf craw).mem ⋆ F) m' ↔
         (cell64 (craw + 384#64) cb1.es ⋆ cell64 (craw + 392#64) cb1.mask ⋆
          cell64 (craw + 400#64) len' ⋆ lkRepEntriesMem cb1.es slots' ⋆
          (LkTwoZoneExtInv rt H' LkPersistMap.empty ext1 ⋆ R1)) m') :=
      fun {H' slots' len' m'} hsl => by
      unfold LkRepCacheBuf.mem; dsimp only [R1]; by_cases hc : cb1.es = craw
      · rw [ite_eq_left hc, ite_eq_left hc, hc]; exact ⟨fun h => by fperm h, fun h => by fperm h⟩
      · rw [ite_eq_right hc, ite_eq_right hc, hsl]; exact ⟨fun h => by fperm h, fun h => by fperm h⟩
    have hSt1 : LkAlgRcState M H (fun q => R q + lkRepSlotRc cb1.slots q) := by
      have hEq : (fun q => R q + lkRepSlotRc cb1.slots q) =
          (fun q => R q + lkRepSlotRc cb.slots q) := by funext q; rw [hRc1 q]
      exact hEq ▸ hSt
    refine ⟨cb1.es, cb1.mask, cb1.len, cb1.slots,
      LkTwoZoneExtInv rt H LkPersistMap.empty ext1 ⋆ R1,
      hcb1.1, by have := hcb1.2.2.2.1; omega, (hsp1 rfl).mp hm1, ?_⟩
    cases hp : lkRepProbeInsert cb1.slots cb1.mask.toNat key off
        ((lkRepHash key off &&& cb1.mask).toNat) cb1.slots.length with
    | none => exact hQ 0#64 H ext1 cb1 m1 (LkHeapLe.refl H) hExt1 hcb1 hSt1 hm1
    | some p =>
      rcases p with ⟨idx, mv⟩; cases mv with
      | some _ => exact hQ 1#64 H ext1 cb1 m1 (LkHeapLe.refl H) hExt1 hcb1 hSt1 hm1
      | none =>
        obtain ⟨hidxLt, hkey0⟩ := lkRepProbeInsert_some_none3 hp
        refine lkAlgRc_inc hSt1 (liveExprIn_liveObjAtH hv) (by fperm hm1) fun m2 hle2 hSt2 hm2 => ?_
        refine ⟨LkTwoZoneExtInv rt _ LkPersistMap.empty ext1 ⋆ R1,
          (hsp1 rfl).mp (by fperm hm2), fun m3 hm3 => ?_⟩
        let cb2 : LkRepCacheBuf craw :=
          { cb1 with len := cb1.len + 1#64, slots := cb1.slots.set idx ⟨key, off, 0#32, val⟩ }
        have hRc2 : rcAdd1 (fun q => R q + lkRepSlotRc cb1.slots q) val =
            (fun q => R q + lkRepSlotRc cb2.slots q) := by
          funext q; dsimp only [cb2]; rw [lkRepSlotRc_set_zero3 hidxLt hkey0 q, ite_eq_right hk0]
          simp only [rcAdd1, rcUnit]; omega
        have hcb2 : MsRepCacheWf cb2 ext1 H0 (H.incAtN val 1) R0 := by
          rcases hcb1 with ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
          refine ⟨by simpa [cb2] using a1, by simpa [cb2] using a2, by simpa [cb2] using a3,
            by simpa [cb2] using a4, a5, by simpa [cb2] using a6, by simpa [cb2] using a7,
            fun ent hE hk => (list_mem_set3 hE).elim (fun h0 =>
              let ⟨kE', rE', hk0', hRk', hv', hmd'⟩ := a8 ent h0 hk
              ⟨kE', rE', hk0', hRk', liveExprIn_mono hle2 hv', hmd'⟩)
              fun he' => he' ▸ ⟨e, rE, he0, hRkey, liveExprIn_mono hle2 hv, hmd⟩⟩
        exact hQ 1#64 _ ext1 cb2 m3 hle2 hExt1 hcb2 (hRc2 ▸ hSt2) ((hsp1 (by simp)).mpr hm3)
  have hHdr0 : ∃ R0', (cell64 (craw + 392#64) cb.mask ⋆ cell64 (craw + 400#64) cb.len ⋆ R0') m := by
    unfold LkRepCacheBuf.mem at hm; by_cases hc : cb.es = craw
    · rw [ite_eq_left hc] at hm; exact ⟨_, by fperm hm⟩
    · rw [ite_eq_right hc] at hm; exact ⟨_, by fperm hm⟩
  obtain ⟨R0', hR0'⟩ := hHdr0; refine ⟨cb.mask, cb.len, R0', hR0', ?_⟩
  by_cases hneed : (cb.mask + 1#64).ult ((cb.len + 1#64) * 2#64) = true
  · rw [ite_eq_left hneed]
    refine ⟨H, ext, cb, F, hcb.1, hcb.2.1, hcb.2.2.1, hcb.2.2.2.1, hcb.2.2.2.2.1, hcExt,
      hcb.2.2.2.2.2.1, fun hne => let ⟨a, b, c⟩ := hcb.2.2.2.2.2.2.1 hne; ⟨a, b, c, hFrSpill hne⟩,
      hm, fun gr ext1 cb1 m1 hgr0 hgr1 hm1 => ?_⟩
    dsimp only; by_cases hg0 : gr = 0#64
    · rw [ite_eq_left hg0]; obtain ⟨rfl, rfl⟩ := hgr0 hg0
      exact hQ 0#64 H ext1 cb1 m1 (LkHeapLe.refl H) (Or.inl ⟨rfl, rfl⟩) hcb hSt hm1
    · rw [ite_eq_right hg0]
      obtain ⟨_, hes1, hneC1, hExtNone1, hm1', hpow1, hlen1, hmax1, _, hspLe1, hspLt1, hExtEq1,
        hsub1, hrc1⟩ := hgr1 hg0
      have hcb1 : MsRepCacheWf cb1 ext1 H0 H R0 :=
        ⟨hm1', hpow1, by have := hcb.2.2.1; omega, hmax1, hes1, fun h => absurd h hneC1,
          fun _ => ⟨hspLe1, hspLt1, by rw [hExtEq1, AllocMap.insert_self]⟩,
          fun ent hE hk => let ⟨e', he'M, hkE, _, hvE⟩ := hsub1 ent hE hk
            let ⟨kE, rE', h1, h2, h3, h4⟩ := hcb.2.2.2.2.2.2.2 e' he'M (by rw [hkE]; exact hk)
            ⟨kE, rE', hkE ▸ h1, hkE ▸ h2, hvE ▸ h3, h4⟩⟩
      exact hAfter ext1 cb1 m1 (Or.inr ⟨hneC1, hExtNone1, hExtEq1⟩) hcb1 hrc1 hm1
  · rw [ite_eq_right hneed]
    exact hAfter ext cb m (Or.inl ⟨rfl, rfl⟩) hcb (fun _ => rfl) hm

public theorem msRepCache_destroy {M : Nat} {rt craw : BitVec 64}
    {H0 H : LkHeapMap} {R0 R : BitVec 64 → Nat} {ext : AllocMap} {cb : LkRepCacheBuf craw}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []} {X : XPost}
    (hFr : LkExtFramed (if cb.es = craw then ext else ext.erase cb.es)
      (region craw 408 ⋆ F))
    (hSt : LkAlgRcState M H (fun q => R q + lkRepSlotRc cb.slots q))
    (hcb : MsRepCacheWf cb ext H0 H R0)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cb.mem ⋆ F) m)
    (hQ : ∀ H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgRcState M H' R →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty (if cb.es = craw then ext else ext.erase cb.es) ⋆
        region craw 408 ⋆ F) m' → Q () m') :
    lkRepCacheDestroyExtSpec (rt, craw, ()) m Q X := by
  let Fc := cell64 (craw + 384#64) cb.es ⋆ cell64 (craw + 392#64) cb.mask ⋆
    cell64 (craw + 400#64) cb.len
  let Rrest : Mem 64 → Prop :=
    if cb.es = craw then F
    else region craw 384 ⋆
      region (cb.es + BitVec.ofNat 64 (cb.slots.length * 24))
        (cb.spilledCap - cb.slots.length * 24) ⋆ F
  have hcbSp : ∀ {H1 : LkHeapMap} {m1}, (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
      cb.mem ⋆ F) m1 → (lkRepEntriesMem cb.es cb.slots ⋆ Fc ⋆
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ Rrest)) m1 := fun {H1 m1} hm1 => by
    unfold LkRepCacheBuf.mem at hm1; dsimp only [Fc, Rrest]
    by_cases hc : cb.es = craw
    · rw [ite_eq_left hc] at hm1 ⊢
      have h1 : lkRepEntriesMem craw cb.slots = lkRepEntriesMem cb.es cb.slots :=
        congrArg (fun x => lkRepEntriesMem x cb.slots) hc.symm
      rw [h1] at hm1; fperm hm1
    · rw [ite_eq_right hc] at hm1 ⊢; fperm hm1
  have hFrLoop : ∀ (xs : List LkRepEntryVal), xs.length = cb.slots.length →
      LkExtFramed ext (lkRepEntriesMem cb.es xs ⋆ Fc ⋆ Rrest) := fun xs hlen => by
    by_cases hc : cb.es = craw
    · rw [ite_eq_left hc] at hFr; dsimp only [Rrest]; rw [ite_eq_left hc]
      intro p c hp m1 hm1
      have h16 := hcb.2.2.2.2.2.1 hc
      have hreg := lkRepEntriesMem_to_reg_3 (p := cb.es) (xs := xs) (by omega)
        (by fperm hm1 : (lkRepEntriesMem cb.es xs ⋆ (Fc ⋆ F)) m1)
      rw [hc, hlen, h16] at hreg
      exact hFr p c hp m1 (craw_reg408_3 (by dsimp only [Fc] at hreg; fperm hreg))
    · rw [ite_eq_right hc] at hFr; dsimp only [Rrest]; rw [ite_eq_right hc]
      obtain ⟨hspLe, hspLt, hspExt⟩ := hcb.2.2.2.2.2.2.1 hc
      have hExtEq : ext = (ext.erase cb.es).insert cb.es cb.spilledCap := by
        funext q; by_cases hq : q = cb.es
        · subst hq; simp [AllocMap.insert, hspExt]
        · simp [AllocMap.insert, AllocMap.erase, hq]
      rw [hExtEq]; intro p c hp m1 hm1
      by_cases hpe : p = cb.es
      · subst hpe
        have hr1 := lkRepEntriesMem_to_reg_3 (p := cb.es) (xs := xs)
          (by have := hcb.2.2.2.1; omega) (by fperm hm1 : (lkRepEntriesMem cb.es xs ⋆ _) m1)
        rw [hlen] at hr1
        have hr2 : (region cb.es cb.spilledCap ⋆ (region craw 384 ⋆ Fc ⋆ F)) m1 := by
          rw [region_split_at (p := cb.es) (a := cb.slots.length * 24) (b := cb.spilledCap)
            hspLe (by omega)]; fperm hr1
        exact sep_mem_of_left hr2 (fun _ => region_mem_base (by have := hcb.2.2.1; omega))
      · rw [AllocMap.insert_ne _ hpe] at hp
        have hr408 := craw_reg408_3 (P := F ⋆ lkRepEntriesMem cb.es xs ⋆
          region (cb.es + BitVec.ofNat 64 (cb.slots.length * 24))
            (cb.spilledCap - cb.slots.length * 24)) (by dsimp only [Fc] at hm1; fperm hm1)
        exact sep_mem_of_left (by fperm hr408 : ((region craw 408 ⋆ F) ⋆ _) m1) (hFr p c hp)
  dsimp only [lkRepCacheDestroyExtSpec]
  refine ⟨cb.es, cb.mask, cb.len, LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ Rrest, ?_⟩
  rw [ite_eq_right hcb.2.2.2.2.1]
  refine ⟨cb.slots, hcb.1, by have := hcb.2.2.2.1; omega, hcbSp hm, ?_⟩
  have hfpR : LiveFootprint H (HeapReach H (rcSupp R)) := liveFootprint_reach hSt.2.1 fun q hq =>
    hSt.2.2.2.2.2.2.2 q (by unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega)
  have hloop : ∀ (pref rest : List LkRepEntryVal) (Hk : LkHeapMap) (mk : Mem 64),
      pref.length + rest.length = cb.slots.length →
      LkHeapLeOn (HeapReach H (rcSupp R)) H Hk →
      LkAlgRcState M Hk (fun q => R q + lkRepSlotRc rest q) →
      (lkRepEntriesMem cb.es (pref ++ rest) ⋆ Fc ⋆
        (LkTwoZoneExtInv rt Hk LkPersistMap.empty ext ⋆ Rrest)) mk →
      lkRepDestroySlotsExtSpec rt cb.es Fc pref rest mk fun m1 =>
        if cb.es = craw then ∃ R1 : Mem 64 → Prop, (Fc ⋆ R1) m1 ∧ ∀ m',
          (cell64 (craw + 384#64) craw ⋆ cell64 (craw + 392#64) 15#64 ⋆
           cell64 (craw + 400#64) 0#64 ⋆ R1) m' → Q () m'
        else c0MheapFreeSpec (rt, cb.es, ()) m1 (fun _ m2 => ∃ R2 : Mem 64 → Prop, (Fc ⋆ R2) m2 ∧
          ∀ m', (cell64 (craw + 384#64) craw ⋆ cell64 (craw + 392#64) 15#64 ⋆
            cell64 (craw + 400#64) 0#64 ⋆ R2) m' → Q () m') (fun _ _ _ _ => False) := by
    intro pref rest; induction rest generalizing pref with
    | nil =>
      intro Hk mk hlen hlek hStk hmk
      have hR0 : (fun q => R q + lkRepSlotRc [] q) = R := by funext q; simp [lkRepSlotRc]
      rw [hR0] at hStk; rw [List.append_nil] at hmk
      unfold lkRepDestroySlotsExtSpec; dsimp only; by_cases hc : cb.es = craw
      · rw [ite_eq_left hc]
        have h16 := hcb.2.2.2.2.2.1 hc; dsimp only [Rrest] at hmk; rw [ite_eq_left hc] at hmk
        have hreg := lkRepEntriesMem_to_reg_3 (p := cb.es) (xs := pref) (by omega)
          (by fperm hmk : (lkRepEntriesMem cb.es pref ⋆ _) mk)
        rw [hc, show pref.length = 16 by simp at hlen; omega] at hreg
        refine ⟨LkTwoZoneExtInv rt Hk LkPersistMap.empty ext ⋆ region craw 384 ⋆ F,
          by fperm hreg, fun m' hm' => ?_⟩
        exact hQ Hk m' hlek hStk
          (by rw [ite_eq_left hc]; have := craw_reg408_3 (by fperm hm'); fperm this)
      · rw [ite_eq_right hc]; obtain ⟨hspLe, hspLt, hspExt⟩ := hcb.2.2.2.2.2.2.1 hc
        dsimp only [Rrest] at hmk; rw [ite_eq_right hc] at hmk
        have hreg := lkRepEntriesMem_to_reg_3 (p := cb.es) (xs := pref)
          (by have := hcb.2.2.2.1; simp at hlen; omega)
          (by fperm hmk : (lkRepEntriesMem cb.es pref ⋆ _) mk)
        rw [show pref.length = cb.slots.length by simp at hlen; omega] at hreg
        have hregSp : (LkTwoZoneExtInv rt Hk LkPersistMap.empty ext ⋆ region cb.es cb.spilledCap ⋆
            (Fc ⋆ region craw 384 ⋆ F)) mk := by
          rw [region_split_at (p := cb.es) (a := cb.slots.length * 24) (b := cb.spilledCap)
            hspLe (by omega)]; fperm hreg
        have hFrF : LkExtFramed (ext.erase cb.es) (Fc ⋆ region craw 384 ⋆ F) := by
          rw [ite_eq_right hc] at hFr; intro p c hp m1 hm1
          exact hFr p c hp m1 (craw_reg408_3 (by dsimp only [Fc] at hm1; fperm hm1))
        refine lkTwoZoneExt_free_buf hcb.2.2.2.2.1 (by have := hcb.2.2.1; omega) hspExt hFrF
          hregSp fun m2 hm2 => ⟨LkTwoZoneExtInv rt Hk LkPersistMap.empty (ext.erase cb.es) ⋆
            region craw 384 ⋆ F, by fperm hm2, fun m' hm' =>
            hQ Hk m' hlek hStk
              (by rw [ite_eq_right hc]; have := craw_reg408_3 (by fperm hm'); fperm this)⟩
    | cons ent rest ih =>
      intro Hk mk hlen hlek hStk hmk; unfold lkRepDestroySlotsExtSpec
      by_cases hk0 : ent.key = 0#64
      · rw [ite_eq_left hk0]
        have hEqRc : (fun q => R q + lkRepSlotRc (ent :: rest) q) =
            (fun q => R q + lkRepSlotRc rest q) := by funext q; simp [lkRepSlotRc, hk0]
        rw [hEqRc] at hStk
        exact ih (pref ++ [ent]) Hk mk (by simp at hlen ⊢; omega) hlek hStk
          (by simpa [List.append_assoc] using hmk)
      · rw [ite_eq_right hk0]
        have hEqRc : (fun q => R q + lkRepSlotRc (ent :: rest) q) =
            rcAdd1 (fun q => R q + lkRepSlotRc rest q) ent.val := by
          funext q; simp only [lkRepSlotRc, ite_eq_right hk0, rcAdd1, rcUnit]; omega
        refine lkAlgRc_dec (hFrLoop (pref ++ ent :: rest) (by simp at hlen ⊢; omega))
          (hEqRc ▸ hStk) (by fperm hmk) fun _ H1 m1 hle1 hSt1 hm1 => ?_
        have hle1' : LkHeapLeOn (HeapReach H (rcSupp R)) Hk H1 :=
          hle1.anti fun q hq => heapReach_mono_root
            (fun _ h => by unfold rcSupp at h ⊢; dsimp only at h ⊢; omega) q
            (heapReach_of_heapLeOn hfpR hlek (fun _ h => TwoZoneReach.root h) q hq)
        exact ⟨LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ Rrest, by fperm hm1, fun m2 hm2 =>
          ih (pref ++ [⟨0#64, ent.offset, ent.pad, 1#64⟩]) H1 m2 (by simp at hlen ⊢; omega)
            (hlek.trans hle1') hSt1 (by simpa [List.append_assoc] using hm2)⟩
  exact hloop [] cb.slots H m (by simp) (LkHeapLeOn.refl _ H) hSt (hcbSp hm)

/-! ### Pin-Free Exact-RC `lk_expr_update_*` Helpers -/

private theorem msUpd_dec1_share {M : Nat} {rt orig x : BitVec 64} {origE : LkExpr}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F) (hSt : LkAlgRcState M H (rcAdd1 R x))
    (horig : LiveExprIn H orig origE) (hRorig : HeapReach H (rcSupp R) orig)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → LiveExprIn H' r origE) → Q (r, ()) m') :
    lkDecExtCoreSpec (rt, x, ()) m
      (fun _ m1 => lkIncSpec (orig, ()) m1 (fun _ m2 => Q (orig, ()) m2) (fun _ _ _ _ => False))
      X := by
  refine lkAlgRc_dec hFr hSt hm fun _ H1 m1 hle1 hSt1 hm1 => ?_
  have horig1 := liveExprIn_mono_on hle1 (heapClosed_reach H _) hRorig horig
  have horig0 : orig ≠ 0#64 := (liveExprIn_heap_some horig1).1
  refine lkAlgRc_inc hSt1 (liveExprIn_liveObjAtH horig1) hm1 fun m2 hle2 hSt2 hm2 =>
    hQ orig _ m2 (hle1.trans hle2.to_on) (by rw [ite_eq_right horig0]; exact hSt2) hm2
      fun _ => liveExprIn_mono hle2 horig1

private theorem msUpd_dec2_share {M : Nat} {rt orig x y : BitVec 64} {origE : LkExpr}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F) (hSt : LkAlgRcState M H (rcAdd1 (rcAdd1 R x) y))
    (horig : LiveExprIn H orig origE) (hRorig : HeapReach H (rcSupp R) orig)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → LiveExprIn H' r origE) → Q (r, ()) m') :
    lkDecExtCoreSpec (rt, x, ()) m (fun _ m1 =>
      lkDecExtCoreSpec (rt, y, ()) m1 (fun _ m2 =>
        lkIncSpec (orig, ()) m2 (fun _ m3 => Q (orig, ()) m3) (fun _ _ _ _ => False))
        (fun _ _ _ _ => False)) X := by
  have hSwap : rcAdd1 (rcAdd1 R x) y = rcAdd1 (rcAdd1 R y) x := by
    funext q; simp only [rcAdd1]; omega
  refine lkAlgRc_dec hFr (hSwap ▸ hSt) hm fun _ H1 m1 hle1 hSt1 hm1 => ?_
  have hle1' : LkHeapLeOn (HeapReach H (rcSupp R)) H H1 :=
    hle1.anti (heapReach_mono_root fun q hq => by unfold rcSupp rcAdd1 at *; omega)
  have hRorig1 : HeapReach H1 (rcSupp R) orig :=
    heapReach_of_heapLeOn (liveFootprint_reach hSt.2.1 fun q hq =>
      hSt.2.2.2.2.2.2.2 q (by unfold rcSupp rcAdd1 at *; omega))
      hle1' (fun _ h => TwoZoneReach.root h) orig hRorig
  have horig1 := liveExprIn_mono_on hle1' (heapClosed_reach H _) hRorig horig
  refine msUpd_dec1_share hFr hSt1 horig1 hRorig1 hm1 fun r H2 m2 hle2 hSt2 hm2 hr =>
    hQ r H2 m2 (hle1'.trans (hle2.anti fun q hq =>
      heapReach_of_heapLeOn (liveFootprint_reach hSt.2.1 fun q' hq' =>
        hSt.2.2.2.2.2.2.2 q' (by unfold rcSupp rcAdd1 at *; omega))
        hle1' (fun _ h => TwoZoneReach.root h) q hq)) hSt2 hm2 hr

private theorem msUpd_trans_inc {M : Nat} {H H1 H2 : LkHeapMap} {R R1 : BitVec 64 → Nat}
    (hSt : LkAlgRcState M H R1) (hRle : ∀ q, R q ≤ R1 q)
    (h01 : H ⊆_heap H1) (h12 : LkHeapLeOn (HeapReach H1 (rcSupp R)) H1 H2) :
    LkHeapLeOn (HeapReach H (rcSupp R)) H H2 := by
  have hfpR : LiveFootprint H (HeapReach H (rcSupp R)) := liveFootprint_reach hSt.2.1 fun q hq =>
    hSt.2.2.2.2.2.2.2 q (by unfold rcSupp at hq ⊢; have := hRle q; omega)
  exact h01.to_on.trans (h12.anti fun q hq =>
    heapReach_of_heapLeOn hfpR h01.to_on (fun _ h => TwoZoneReach.root h) q hq)

private theorem msUpd_ctor_cells2 {rt p c0 c1 : BitVec 64} {tag : Nat} {sc : List UInt8}
    {H : LkHeapMap} {m : Mem 64} (hinv : LkLiveHeapInv rt H m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag [c0, c1] sc) :
    ∃ R, (cell64 (p + 8#64) c0 ⋆ cell64 (p + 16#64) c1 ⋆ R) m := by
  rcases hc with ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩⟩
  · obtain ⟨R0, hobj⟩ := lkLiveHeapInv_obj_sep hinv ho
    dsimp only [LkHeapObj.atPtr] at hobj; rw [hpay] at hobj
    dsimp only [LkObjPayload.atPtr, array64_cons, array64_nil] at hobj
    have h16 : p + 8#64 + (8 : BitVec 64) = p + 16#64 := by rw [BitVec.add_assoc]; rfl
    rw [h16] at hobj; exact ⟨_, by fperm hobj⟩
  · cases hp

private theorem msUpd_ctor_cells3 {rt p c0 c1 c2 : BitVec 64} {tag : Nat} {sc : List UInt8}
    {H : LkHeapMap} {m : Mem 64} (hinv : LkLiveHeapInv rt H m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag [c0, c1, c2] sc) :
    ∃ R, (cell64 (p + 8#64) c0 ⋆ cell64 (p + 16#64) c1 ⋆ cell64 (p + 24#64) c2 ⋆ R) m := by
  rcases hc with ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩⟩
  · obtain ⟨R0, hobj⟩ := lkLiveHeapInv_obj_sep hinv ho
    dsimp only [LkHeapObj.atPtr] at hobj; rw [hpay] at hobj
    dsimp only [LkObjPayload.atPtr, array64_cons, array64_nil] at hobj
    have h16 : p + 8#64 + (8 : BitVec 64) = p + 16#64 := by rw [BitVec.add_assoc]; rfl
    have h24 : p + 16#64 + (8 : BitVec 64) = p + 24#64 := by rw [BitVec.add_assoc]; rfl
    rw [h16, h24] at hobj; exact ⟨_, by fperm hobj⟩
  · cases hp

private theorem msUpd_ctor_cells4 {rt p c0 c1 c2 c3 : BitVec 64} {tag : Nat} {sc : List UInt8}
    {H : LkHeapMap} {m : Mem 64} (hinv : LkLiveHeapInv rt H m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag [c0, c1, c2, c3] sc) :
    ∃ R, (cell64 (p + 8#64) c0 ⋆ cell64 (p + 16#64) c1 ⋆ cell64 (p + 24#64) c2 ⋆
      cell64 (p + 32#64) c3 ⋆ R) m := by
  rcases hc with ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩⟩
  · obtain ⟨R0, hobj⟩ := lkLiveHeapInv_obj_sep hinv ho
    dsimp only [LkHeapObj.atPtr] at hobj; rw [hpay] at hobj
    dsimp only [LkObjPayload.atPtr, array64_cons, array64_nil] at hobj
    have h16 : p + 8#64 + (8 : BitVec 64) = p + 16#64 := by rw [BitVec.add_assoc]; rfl
    have h24 : p + 16#64 + (8 : BitVec 64) = p + 24#64 := by rw [BitVec.add_assoc]; rfl
    have h32 : p + 24#64 + (8 : BitVec 64) = p + 32#64 := by rw [BitVec.add_assoc]; rfl
    rw [h16, h24, h32] at hobj; exact ⟨_, by fperm hobj⟩
  · cases hp

private theorem msUpd_sc8_sep {p dw : BitVec 64} {b : BitVec 8}
    {o : LkHeapObj} {objs : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64}
    (h1 : p + BitVec.ofNat 64 (8 + 8 * objs.length) + BitVec.ofNat 64 i64.bytes =
      p + BitVec.ofNat 64 (16 + 8 * objs.length))
    (hm : (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆
      (array64 (p + 8#64) objs ⋆
       bytes (p + BitVec.ofNat 64 (8 + 8 * objs.length))
         (scalarToBytes i64 dw ++ [b.toNat.toUInt8]) ⋆
       region (p + BitVec.ofNat 64 (17 + 8 * objs.length))
         (o.cap - (17 + 8 * objs.length))) ⋆ F) m) :
    ∃ R : Mem 64 → Prop, (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆
      cell (t := i8) (p + BitVec.ofNat 64 (16 + 8 * objs.length)) b ⋆ R) m := by
  have hl := scalarToBytes_length i64 dw
  have happ := eq_append_At (p + BitVec.ofNat 64 (8 + 8 * objs.length)) (scalarToBytes i64 dw)
    [b.toNat.toUInt8] (by rw [hl, List.length_singleton]; decide)
  have hsc8 : bytes (p + BitVec.ofNat 64 (16 + 8 * objs.length)) [b.toNat.toUInt8] =
      cell (t := i8) (p + BitVec.ofNat 64 (16 + 8 * objs.length)) b := by
    funext m1; have hb := b.isLt
    have hx : Int.toBytes 1 b.toInt = [b.toNat.toUInt8] := by
      change [UInt8.ofNat (b.toInt % 256).toNat] = [UInt8.ofNat b.toNat]
      congr 2; rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
    change bytes _ _ m1 = Eq ((Int.toBytes 1 b.toInt).At _) m1; rw [hx]; rfl
  rw [show bytes (p + BitVec.ofNat 64 (8 + 8 * objs.length))
      (scalarToBytes i64 dw ++ [b.toNat.toUInt8]) =
    (bytes (p + BitVec.ofNat 64 (8 + 8 * objs.length)) (scalarToBytes i64 dw) ⋆
     bytes (p + BitVec.ofNat 64 (8 + 8 * objs.length) +
       BitVec.ofNat 64 (scalarToBytes i64 dw).length) [b.toNat.toUInt8]) from happ,
    hl, h1, hsc8] at hm
  exact ⟨_, by fperm hm⟩

public theorem msUpd_expr_app {M : Nat} {rt orig nfn narg : BitVec 64}
    {ofnE oargE nfnE nargE : LkExpr} {H : LkHeapMap} {R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F) (hSt : LkAlgRcState M H (rcAdd1 (rcAdd1 R nfn) narg))
    (horig : LiveExprIn H orig (.app ofnE oargE)) (hRorig : HeapReach H (rcSupp R) orig)
    (hnfn : LiveExprIn H nfn nfnE) (hnarg : LiveExprIn H narg nargE)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → LiveExprIn H' r (.app nfnE nargE)) → Q (r, ()) m') :
    lkExprUpdateAppExtSpec (rt, orig, nfn, narg, ()) m Q X := by
  have horigF := horig
  rcases horig with ⟨ofn, oarg, hc, hofn, hoarg⟩
  obtain ⟨_, hcells⟩ := msUpd_ctor_cells2 (lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1) hc
  refine ⟨ofn, oarg, _, hcells, ?_⟩
  by_cases hsame : nfn = ofn ∧ narg = oarg
  · rw [ite_eq_left hsame]; rcases hsame with ⟨rfl, rfl⟩
    have := liveExprIn_func hSt.1 hnfn hofn; subst this
    have := liveExprIn_func hSt.1 hnarg hoarg; subst this
    exact msUpd_dec2_share hFr hSt horigF hRorig hm hQ
  · rw [ite_eq_right hsame]
    exact lkAlgRc_expr_mk_app hFr lkPinBase_empty (lkHeapPin_empty H) (fun _ => Nat.zero_le _)
      hSt hnfn hnarg hm fun r H' m' _ hle hSt' hm' hr =>
        hQ r H' m' hle hSt' hm' fun hr0 => (hr hr0).2

public theorem msUpd_expr_binder (isFor : Bool) {M : Nat} {rt orig nty nbody : BitVec 64}
    {nmN : LkName} {otyE obdE ntyE nbdE : LkExpr} {bi : LkBinderInfo}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F) (hSt : LkAlgRcState M H (rcAdd1 (rcAdd1 R nty) nbody))
    (horig : LiveExprIn H orig
      (if isFor then .forallE nmN otyE obdE bi else .lam nmN otyE obdE bi))
    (hRorig : HeapReach H (rcSupp R) orig)
    (hnty : LiveExprIn H nty ntyE) (hnbd : LiveExprIn H nbody nbdE)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → LiveExprIn H' r
        (if isFor then .forallE nmN ntyE nbdE bi else .lam nmN ntyE nbdE bi)) → Q (r, ()) m') :
    lkExprUpdateBinderExtSpec (if isFor then 7 else 6) (if isFor then 31#32 else 29#32)
      (rt, orig, nty, nbody, ()) m Q X := by
  have h1 : ∃ nm oty obd sc, LkTwoZoneCtor H LkPersistMap.empty orig (if isFor then 7 else 6)
      [nm, oty, obd] sc ∧ LiveNameIn H nm nmN ∧ LiveExprIn H oty otyE ∧ LiveExprIn H obd obdE ∧
      sc = scalarToBytes i64 (if isFor then (LkExpr.forallE nmN otyE obdE bi).data
            else (LkExpr.lam nmN otyE obdE bi).data) ++ [bi.toU8.toNat.toUInt8] := by
    cases isFor <;> (rcases horig with ⟨nm, oty, obd, hc, hnm, hoty, hobd⟩
                     exact ⟨nm, oty, obd, _, hc, hnm, hoty, hobd, rfl⟩)
  obtain ⟨nm, oty, obd, sc, hc, hnm, hoty, hobd, hscEq⟩ := h1
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1
  obtain ⟨_, hcells⟩ := msUpd_ctor_cells3 hinv hc
  refine ⟨nm, oty, obd, _, by fperm hcells, ?_⟩
  by_cases hsame : nty = oty ∧ nbody = obd
  · rw [ite_eq_left hsame]; rcases hsame with ⟨rfl, rfl⟩
    have := liveExprIn_func hSt.1 hnty hoty; subst this
    have := liveExprIn_func hSt.1 hnbd hobd; subst this
    exact msUpd_dec2_share hFr hSt horig hRorig hm hQ
  · rw [ite_eq_right hsame]
    refine lkAlgRc_inc hSt (liveNameIn_liveObjAt3 hnm) hm fun m1 hle1 hSt1 hm1 => ?_
    have horig1 := liveExprIn_mono hle1 horig
    have hinv1 := lkTwoZoneExt_to_liveHeapInv hm1 hSt1.2.2.2.2.2.1
    have hbi1 : ∃ np tp bp, LkTwoZoneCtor (H.incAtN nm 1) LkPersistMap.empty orig
        (if isFor then 7 else 6) [np, tp, bp]
        (scalarToBytes i64 (if isFor then LkExpr.forallE nmN otyE obdE bi
          else LkExpr.lam nmN otyE obdE bi).data ++ [bi.toU8.toNat.toUInt8]) := by
      cases isFor <;> (rcases horig1 with ⟨np, tp, bp, hc1, _⟩; exact ⟨np, tp, bp, hc1⟩)
    obtain ⟨np, tp, bp, _, hns, ⟨o, ho, ht, _, hpay⟩ | ⟨_, hp, _⟩⟩ := hbi1
    · obtain ⟨F0, hmObj⟩ := lkLiveHeapInv_obj_sep hinv1 ho
      dsimp only [LkHeapObj.atPtr] at hmObj; rw [hpay] at hmObj
      have htag67 : o.hdr.tag = 6#8 ∨ o.hdr.tag = 7#8 := by
        cases isFor
        · exact Or.inl (BitVec.eq_of_toNat_eq (by simpa using ht))
        · exact Or.inr (BitVec.eq_of_toNat_eq (by simpa using ht))
      simp only [LkObjPayload.atPtr, List.length_cons, List.length_nil, List.length_append] at hmObj
      obtain ⟨R0, hmSc⟩ := msUpd_sc8_sep (p := orig) (b := bi.toU8) (objs := [np, tp, bp])
        (by rw [BitVec.add_assoc]; rfl)
        (by simpa [scalarToBytes_length, show i64.bytes = 8 from rfl] using hmObj)
      dsimp only [lkExprBinderInfoSpec]; refine ⟨hns, o.hdr, R0, ?_⟩
      rw [ite_eq_left htag67]; refine ⟨bi.toU8, hmSc, ?_⟩
      have hSw : rcAdd1 (rcAdd1 (rcAdd1 R nty) nbody) nm =
          rcAdd1 (rcAdd1 (rcAdd1 R nm) nty) nbody := by funext q; simp only [rcAdd1]; omega
      exact lkAlgRc_expr_mk_binder isFor hFr lkPinBase_empty (lkHeapPin_empty _)
        (fun _ => Nat.zero_le _) (hSw ▸ hSt1) (liveNameIn_mono hle1 hnm)
        (liveExprIn_mono hle1 hnty) (liveExprIn_mono hle1 hnbd) hm1
        fun r H2 m2 _ hle2 hSt2 hm2 hr =>
          hQ r H2 m2 (msUpd_trans_inc hSt (fun q => by simp only [rcAdd1]; omega) hle1 hle2)
            hSt2 hm2 fun hr0 => (hr hr0).2
    · cases hp

public theorem msUpd_expr_let {M : Nat} {rt orig nty nval nbody : BitVec 64}
    {nmN : LkName} {otyE ovE obdE ntyE nvE nbdE : LkExpr} {nd : Bool}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F) (hSt : LkAlgRcState M H (rcAdd1 (rcAdd1 (rcAdd1 R nty) nval) nbody))
    (horig : LiveExprIn H orig (.letE nmN otyE ovE obdE nd))
    (hRorig : HeapReach H (rcSupp R) orig)
    (hnty : LiveExprIn H nty ntyE) (hnval : LiveExprIn H nval nvE)
    (hnbd : LiveExprIn H nbody nbdE)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → LiveExprIn H' r (.letE nmN ntyE nvE nbdE nd)) → Q (r, ()) m') :
    lkExprUpdateLetExtSpec (rt, orig, nty, nval, nbody, ()) m Q X := by
  have horigF := horig
  rcases horig with ⟨nm, oty, oval, obd, hc, hnm, hoty, hoval, hobd⟩
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1
  obtain ⟨_, hcells⟩ := msUpd_ctor_cells4 hinv hc
  refine ⟨nm, oty, oval, obd, _, by fperm hcells, ?_⟩
  by_cases hsame : nty = oty ∧ nval = oval ∧ nbody = obd
  · rw [ite_eq_left hsame]; rcases hsame with ⟨rfl, rfl, rfl⟩
    have := liveExprIn_func hSt.1 hnty hoty; subst this
    have := liveExprIn_func hSt.1 hnval hoval; subst this
    have := liveExprIn_func hSt.1 hnbd hobd; subst this
    have hSw : rcAdd1 (rcAdd1 (rcAdd1 R nty) nval) nbody =
        rcAdd1 (rcAdd1 (rcAdd1 R nval) nbody) nty := by funext q; simp only [rcAdd1]; omega
    refine lkAlgRc_dec hFr (hSw ▸ hSt) hm fun _ H1 m1 hle1 hSt1 hm1 => ?_
    have hle1' : LkHeapLeOn (HeapReach H (rcSupp R)) H H1 :=
      hle1.anti (heapReach_mono_root fun q hq => by unfold rcSupp rcAdd1 at *; omega)
    have hfpR : LiveFootprint H (HeapReach H (rcSupp R)) := liveFootprint_reach hSt.2.1 fun q hq =>
      hSt.2.2.2.2.2.2.2 q (by unfold rcSupp rcAdd1 at *; omega)
    have hRorig1 : HeapReach H1 (rcSupp R) orig :=
      heapReach_of_heapLeOn hfpR hle1' (fun _ h => TwoZoneReach.root h) orig hRorig
    have horig1 := liveExprIn_mono_on hle1' (heapClosed_reach H _) hRorig horigF
    exact msUpd_dec2_share hFr hSt1 horig1 hRorig1 hm1 fun r H2 m2 hle2 hSt2 hm2 hr =>
      hQ r H2 m2 (hle1'.trans (hle2.anti fun q hq =>
        heapReach_of_heapLeOn hfpR hle1' (fun _ h => TwoZoneReach.root h) q hq)) hSt2 hm2 hr
  · rw [ite_eq_right hsame]
    refine lkAlgRc_inc hSt (liveNameIn_liveObjAt3 hnm) hm fun m1 hle1 hSt1 hm1 => ?_
    have horig1 := liveExprIn_mono hle1 horigF
    have hinv1 := lkTwoZoneExt_to_liveHeapInv hm1 hSt1.2.2.2.2.2.1
    rcases horig1 with ⟨np, tp, vp, bp, ⟨_, hns, ⟨o, ho, ht, _, hpay⟩ | ⟨_, hp, _⟩⟩, _⟩
    · obtain ⟨F0, hmObj⟩ := lkLiveHeapInv_obj_sep hinv1 ho
      dsimp only [LkHeapObj.atPtr] at hmObj; rw [hpay] at hmObj
      have htag8 : o.hdr.tag = 8#8 := BitVec.eq_of_toNat_eq (by simpa using ht)
      let ndB : BitVec 8 := if nd then 1#8 else 0#8
      have hnb : ndB.toNat.toUInt8 = (if nd then (1 : UInt8) else 0) := by cases nd <;> rfl
      simp only [LkObjPayload.atPtr, List.length_cons, List.length_nil, List.length_append] at hmObj
      obtain ⟨R0, hmSc⟩ := msUpd_sc8_sep (p := orig) (dw := (LkExpr.letE nmN otyE ovE obdE nd).data)
        (b := ndB) (objs := [np, tp, vp, bp]) (by rw [BitVec.add_assoc]; rfl)
        (by simpa [scalarToBytes_length, hnb, show i64.bytes = 8 from rfl] using hmObj)
      dsimp only [lkExprLetNondepSpec]; refine ⟨hns, o.hdr, R0, ?_⟩
      rw [ite_eq_left htag8]; refine ⟨ndB, hmSc, ?_⟩
      have hSw : rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R nty) nval) nbody) nm =
          rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R nm) nty) nval) nbody := by
        funext q; simp only [rcAdd1]; omega
      have hndEq : BitVec.setWidth 32 ndB = (if nd then 1#32 else 0#32) := by
        cases nd <;> decide
      rw [hndEq]
      exact lkAlgRc_expr_mk_let hFr lkPinBase_empty (lkHeapPin_empty _) (fun _ => Nat.zero_le _)
        (hSw ▸ hSt1) (liveNameIn_mono hle1 hnm) (liveExprIn_mono hle1 hnty)
        (liveExprIn_mono hle1 hnval) (liveExprIn_mono hle1 hnbd) hm1
        fun r H2 m2 _ hle2 hSt2 hm2 hr =>
          hQ r H2 m2 (msUpd_trans_inc hSt (fun q => by simp only [rcAdd1]; omega) hle1 hle2)
            hSt2 hm2 fun hr0 => (hr hr0).2
    · cases hp

public theorem msUpd_expr_mdata {M : Nat} {rt orig ne : BitVec 64}
    {mdV : LkMData} {oeE neE : LkExpr} {H : LkHeapMap} {R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F) (hSt : LkAlgRcState M H (rcAdd1 R ne))
    (horig : LiveExprIn H orig (.mdata mdV oeE)) (hRorig : HeapReach H (rcSupp R) orig)
    (hne : LiveExprIn H ne neE) (hDepth : lkMDataDepth neE + 1 ≤ M)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → LiveExprIn H' r (.mdata mdV neE)) → Q (r, ()) m') :
    lkExprUpdateMDataExtSpec (rt, orig, ne, ()) m Q X := by
  have horigF := horig
  have hmdEmpty : mdV = [] := (hSt.2.2.1.2.2 orig (.mdata mdV oeE) horig).2.1
  rcases horig with ⟨md, oe, hc, hmd, hoe⟩
  obtain ⟨_, hcells⟩ := msUpd_ctor_cells2 (lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1) hc
  refine ⟨md, oe, _, hcells, ?_⟩
  by_cases hsame : ne = oe
  · rw [ite_eq_left hsame]; subst hsame
    have := liveExprIn_func hSt.1 hne hoe; subst this
    exact msUpd_dec1_share hFr hSt horigF hRorig hm hQ
  · rw [ite_eq_right hsame]
    have hmd1 : md = 1#64 := by subst hmdEmpty; exact hmd
    have hmdLive : LkLiveObjAtH H md := by rw [hmd1]; exact Or.inr (Or.inl (by decide))
    refine lkAlgRc_inc hSt hmdLive hm fun m1 hle1 hSt1 hm1 => ?_
    have hSwap : rcAdd1 (rcAdd1 R ne) md = rcAdd1 (rcAdd1 R md) ne := by
      funext q; simp only [rcAdd1]; omega
    have hmdMono : LkListRealizes (H.incAtN md 1) LkPersistMap.empty
        (LkMDataEntryRealizes (H.incAtN md 1) LkPersistMap.empty) mdV md := by
      subst hmdEmpty; exact hmd1
    exact lkAlgRc_expr_mk_mdata hFr lkPinBase_empty (lkHeapPin_empty _) (fun _ => Nat.zero_le _)
      (hSwap ▸ hSt1) hmdMono (liveExprIn_mono hle1 hne) hmdEmpty hDepth hm1
      fun r H2 m2 _ hle2 hSt2 hm2 hr =>
        hQ r H2 m2 (msUpd_trans_inc hSt (fun q => by simp only [rcAdd1]; omega) hle1 hle2)
          hSt2 hm2 fun hr0 => (hr hr0).2

public theorem msUpd_expr_proj {M : Nat} {rt orig ne : BitVec 64}
    {snN : LkName} {idxN : Nat} {oeE neE : LkExpr} {H : LkHeapMap} {R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F) (hSt : LkAlgRcState M H (rcAdd1 R ne))
    (horig : LiveExprIn H orig (.proj snN idxN oeE)) (hRorig : HeapReach H (rcSupp R) orig)
    (hne : LiveExprIn H ne neE) (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → LiveExprIn H' r (.proj snN idxN neE)) → Q (r, ()) m') :
    lkExprUpdateProjExtSpec (rt, orig, ne, ()) m Q X := by
  have horigF := horig
  rcases horig with ⟨sn, ix, oe, hc, hsn, hix, hoe⟩
  obtain ⟨_, hcells⟩ := msUpd_ctor_cells3 (lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1) hc
  refine ⟨sn, ix, oe, _, hcells, ?_⟩
  by_cases hsame : ne = oe
  · rw [ite_eq_left hsame]; subst hsame
    have := liveExprIn_func hSt.1 hne hoe; subst this
    exact msUpd_dec1_share hFr hSt horigF hRorig hm hQ
  · rw [ite_eq_right hsame]
    refine lkAlgRc_inc hSt (liveNameIn_liveObjAt3 hsn) hm fun m1 hle1 hSt1 hm1 => ?_
    refine lkAlgRc_inc hSt1 (liveNatIn_liveObjAt3 (liveNatIn_mono hle1 hix)) hm1
      fun m2 hle2 hSt2 hm2 => ?_
    have hSw : rcAdd1 (rcAdd1 (rcAdd1 R ne) sn) ix = rcAdd1 (rcAdd1 (rcAdd1 R sn) ix) ne := by
      funext q; simp only [rcAdd1]; omega
    exact lkAlgRc_expr_mk_proj hFr lkPinBase_empty (lkHeapPin_empty _) (fun _ => Nat.zero_le _)
      (hSw ▸ hSt2) (liveNameIn_mono (hle1.trans hle2) hsn) (liveNatIn_mono (hle1.trans hle2) hix)
      (liveExprIn_mono (hle1.trans hle2) hne) hm2
      fun r H3 m3 _ hle3 hSt3 hm3 hr =>
        hQ r H3 m3 (msUpd_trans_inc hSt (fun q => by simp only [rcAdd1]; omega)
          (hle1.trans hle2) hle3) hSt3 hm3 fun hr0 => (hr hr0).2

/-! ## 2. Exact-RC 4-Word DFS State & Helpers for `lk_expr_instantiate_lparams` -/

public structure MsLpFrame where
  orig  : LkExpr
  origp : BitVec 64
  st    : Nat
  s2    : BitVec 64
  s2E   : LkExpr
  s3    : BitVec 64
  s3E   : LkExpr

@[expose] public def MsLpFrame.words (fr : MsLpFrame) : List (BitVec 64) :=
  [fr.origp, BitVec.ofNat 64 fr.st, fr.s2, fr.s3]

@[expose] public def MsLpFrame.owned (fr : MsLpFrame) : List (BitVec 64) :=
  (if 1 ≤ fr.st then [fr.s2] else []) ++ (if 2 ≤ fr.st then [fr.s3] else [])

@[expose] public def msLpFramesWords (frs : List MsLpFrame) : List (BitVec 64) :=
  frs.flatMap MsLpFrame.words

@[expose] public def msLpFramesOwned (frs : List MsLpFrame) : List (BitVec 64) :=
  frs.flatMap MsLpFrame.owned

public theorem msLpFramesWords_len (frs : List MsLpFrame) :
    (msLpFramesWords frs).length = 4 * frs.length := by
  induction frs with
  | nil => rfl
  | cons f fs ih =>
    change (f.words ++ msLpFramesWords fs).length = 4 * (fs.length + 1)
    rw [List.length_append, ih]; simp [MsLpFrame.words]; omega

public theorem msLpFramesWords_rev_cons (fr : MsLpFrame) (rest : List MsLpFrame) :
    msLpFramesWords (fr :: rest).reverse = msLpFramesWords rest.reverse ++ fr.words := by
  simp [msLpFramesWords, List.flatMap_append]

public theorem bytes64_msLp_pop (fr : MsLpFrame) (rest : List MsLpFrame) (tl : List UInt8) :
    bytes64 (msLpFramesWords (fr :: rest).reverse) ++ tl =
      bytes64 (msLpFramesWords rest.reverse) ++ (bytes64 fr.words ++ tl) := by
  rw [msLpFramesWords_rev_cons, bytes64_append, List.append_assoc]

@[expose] public def msLpDfsWork : LkExpr → Nat
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ | .lit _ => 2
  | .app f a => 5 + msLpDfsWork f + msLpDfsWork a
  | .lam _ t b _ | .forallE _ t b _ => 5 + msLpDfsWork t + msLpDfsWork b
  | .letE _ t v b _ => 7 + msLpDfsWork t + msLpDfsWork v + msLpDfsWork b
  | .mdata _ e | .proj _ _ e => 3 + msLpDfsWork e

@[expose] public def msLpFrameWork (e : LkExpr) (st : Nat) : Nat :=
  match e with
  | .app _ a => if st = 0 then 4 + msLpDfsWork a else 2
  | .lam _ _ b _ | .forallE _ _ b _ => if st = 0 then 4 + msLpDfsWork b else 2
  | .letE _ _ v b _ =>
    if st = 0 then 6 + msLpDfsWork v + msLpDfsWork b
    else if st = 1 then 4 + msLpDfsWork b else 2
  | .mdata _ _ | .proj _ _ _ => 2
  | _ => 0

@[expose] public def msLpStackWork : List MsLpFrame → Nat
  | [] => 0
  | fr :: rest => msLpFrameWork fr.orig fr.st + msLpStackWork rest

@[expose] public def msLpCurRc {craw : BitVec 64} (R0 : BitVec 64 → Nat) (cb : LkRepCacheBuf craw)
    (frs : List MsLpFrame) (oom hasRes : BitVec 32) (res : BitVec 64) : BitVec 64 → Nat :=
  let Rbase := fun q => rcAddList R0 (msLpFramesOwned frs) q + lkRepSlotRc cb.slots q
  if oom = 0#32 ∧ hasRes = 1#32 then rcAdd1 Rbase res else Rbase

@[expose] public def MsLpFrame.Wf (H0 H : LkHeapMap) (R0 : BitVec 64 → Nat)
    (fr : MsLpFrame) : Prop :=
  LiveExprIn H0 fr.origp fr.orig ∧ HeapReach H0 (rcSupp R0) fr.origp ∧
  match fr.orig with
  | .app fn _ =>
    fr.st = 0 ∨ (fr.st = 1 ∧ LiveExprIn H fr.s2 fr.s2E ∧ lkMDataDepth fr.s2E ≤ lkMDataDepth fn)
  | .lam _ ty _ _ | .forallE _ ty _ _ =>
    fr.st = 0 ∨ (fr.st = 1 ∧ LiveExprIn H fr.s2 fr.s2E ∧ lkMDataDepth fr.s2E ≤ lkMDataDepth ty)
  | .letE _ ty val _ _ =>
    fr.st = 0 ∨
    (fr.st = 1 ∧ LiveExprIn H fr.s2 fr.s2E ∧ lkMDataDepth fr.s2E ≤ lkMDataDepth ty) ∨
    (fr.st = 2 ∧ LiveExprIn H fr.s2 fr.s2E ∧ lkMDataDepth fr.s2E ≤ lkMDataDepth ty ∧
      LiveExprIn H fr.s3 fr.s3E ∧ lkMDataDepth fr.s3E ≤ lkMDataDepth val)
  | .mdata _ _ | .proj _ _ _ => fr.st = 0
  | _ => False

@[expose] public def MsLpFrame.expectChild (fr : MsLpFrame) : LkExpr :=
  match fr.orig with
  | .app fn arg => if fr.st = 0 then fn else arg
  | .lam _ ty b _ | .forallE _ ty b _ => if fr.st = 0 then ty else b
  | .letE _ ty val b _ => if fr.st = 0 then ty else if fr.st = 1 then val else b
  | .mdata _ e | .proj _ _ e => e
  | e => e

@[expose] public def MsLpFramesOk (H0 H : LkHeapMap) (R0 : BitVec 64 → Nat) :
    List MsLpFrame → LkExpr → Prop
  | [], _ => True
  | fr :: rest, topE =>
    fr.Wf H0 H R0 ∧ fr.expectChild = topE ∧ MsLpFramesOk H0 H R0 rest fr.orig

public theorem msLpFramesOk_step {H0 H1 H2 : LkHeapMap}
    {R0 Rcur : BitVec 64 → Nat} {frs : List MsLpFrame} {topE : LkExpr}
    (hRle : ∀ p, rcAddList R0 (msLpFramesOwned frs) p ≤ Rcur p)
    (h12 : LkHeapLeOn (HeapReach H1 (rcSupp Rcur)) H1 H2)
    (hOk : MsLpFramesOk H0 H1 R0 frs topE) : MsLpFramesOk H0 H2 R0 frs topE := by
  induction frs generalizing topE with
  | nil => trivial
  | cons fr rest ih =>
    rcases hOk with ⟨⟨horig0, hRorig, hst⟩, hexp, hrest⟩
    have hrestLe : ∀ p, rcAddList R0 (msLpFramesOwned rest) p ≤ Rcur p := fun p => by
      have h1 : rcAddList R0 (msLpFramesOwned rest) p ≤
          rcAddList R0 (msLpFramesOwned (fr :: rest)) p := by
        simp only [msLpFramesOwned, List.flatMap_cons, rcAddList_eval, List.count_append]; omega
      exact Nat.le_trans h1 (hRle p)
    have hRs2 : 1 ≤ fr.st → HeapReach H1 (rcSupp Rcur) fr.s2 := fun h1 => TwoZoneReach.root (by
      have hle := hRle fr.s2
      simp only [msLpFramesOwned, List.flatMap_cons, MsLpFrame.owned, h1, ↓reduceIte,
        rcAddList_eval, List.count_append, List.count_singleton, beq_self_eq_true] at hle
      unfold rcSupp; omega)
    have hRs3 : 2 ≤ fr.st → HeapReach H1 (rcSupp Rcur) fr.s3 := fun h2 => TwoZoneReach.root (by
      have hle := hRle fr.s3
      simp only [msLpFramesOwned, List.flatMap_cons, MsLpFrame.owned, h2, ↓reduceIte,
        rcAddList_eval, List.count_append, List.count_singleton, beq_self_eq_true] at hle
      unfold rcSupp; omega)
    refine ⟨⟨horig0, hRorig, ?_⟩, hexp, ih hrestLe hrest⟩
    cases ho : fr.orig with
    | app _ _ | lam _ _ _ _ | forallE _ _ _ _ =>
      rw [ho] at hst; rcases hst with h0 | ⟨h1, hs2, hmd2⟩
      · exact Or.inl h0
      · exact Or.inr ⟨h1,
          liveExprIn_mono_on h12 (heapClosed_reach H1 _) (hRs2 (by omega)) hs2, hmd2⟩
    | letE _ _ _ _ _ =>
      rw [ho] at hst; rcases hst with h0 | ⟨h1, hs2, hmd2⟩ | ⟨h2, hs2, hmd2, hs3, hmd3⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl ⟨h1,
          liveExprIn_mono_on h12 (heapClosed_reach H1 _) (hRs2 (by omega)) hs2, hmd2⟩)
      · exact Or.inr (Or.inr ⟨h2,
          liveExprIn_mono_on h12 (heapClosed_reach H1 _) (hRs2 (by omega)) hs2, hmd2,
          liveExprIn_mono_on h12 (heapClosed_reach H1 _) (hRs3 (by omega)) hs3, hmd3⟩)
    | mdata _ _ | proj _ _ _ => rw [ho] at hst; exact hst
    | _ => rw [ho] at hst; exact False.elim hst

public structure MsLpLoopSt (craw : BitVec 64) where
  cap    : BitVec 64
  stk    : BitVec 64
  top    : BitVec 64
  cur    : BitVec 64
  hasRes : BitVec 32
  res    : BitVec 64
  oom    : BitVec 32
  H      : LkHeapMap
  ext    : AllocMap
  cb     : LkRepCacheBuf craw
  stkCap : Nat
  frames : List MsLpFrame
  tail   : List UInt8
  topE   : LkExpr
  resE   : LkExpr

public abbrev MsLpLoopTs : List Ty := [i64, i64, i64, i64, i32, i64, i32]
public abbrev MsLpAscTs : List Ty := [i64, i64, i32, i64, i32]

@[expose] public def MsLpLoopSt.proj {craw : BitVec 64}
    (s : MsLpLoopSt craw) : Tup Val MsLpLoopTs :=
  (s.cap, s.stk, s.top, s.cur, s.hasRes, s.res, s.oom, ())

@[expose] public def MsLpLoopSt.meas {craw : BitVec 64} (s : MsLpLoopSt craw) : Nat :=
  if s.oom ≠ 0#32 then 0
  else 1 + msLpStackWork s.frames + (if s.hasRes = 0#32 then msLpDfsWork s.topE else 1)

@[expose] public def MsLpLoopInv {craw : BitVec 64} (M : Nat) (H0 : LkHeapMap)
    (R0 : BitVec 64 → Nat)
    (ext0 : AllocMap) (crawCap : Nat) (s : MsLpLoopSt craw) : Prop :=
  LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 s.H ∧
  LkAlgRcState M s.H (msLpCurRc R0 s.cb s.frames s.oom s.hasRes s.res) ∧
  s.stk ≠ 0#64 ∧ s.stk ≠ craw ∧ ext0 s.stk = none ∧
  cacheBaseExtD craw s.cb s.ext = (ext0.insert craw crawCap).insert s.stk s.stkCap ∧
  MsRepCacheWf s.cb s.ext H0 s.H R0 ∧
  s.frames.length = s.top.toNat ∧ s.top.toNat ≤ s.cap.toNat ∧
  0 < s.cap.toNat ∧ s.cap.toNat ≤ 0x01000000 ∧
  32 * s.cap.toNat ≤ s.stkCap ∧ s.stkCap < 2 ^ 64 ∧ s.stk.toNat + s.stkCap < 2 ^ 64 ∧
  32 * s.frames.length + s.tail.length = s.stkCap ∧
  (∀ f ∈ s.frames, f.st ≤ 2) ∧
  (s.oom = 0#32 ∨ s.oom = 1#32) ∧
  (s.oom = 0#32 →
    (s.hasRes = 0#32 ∨ s.hasRes = 1#32) ∧
    MsLpFramesOk H0 s.H R0 s.frames s.topE ∧
    (s.hasRes = 0#32 →
      LiveExprIn H0 s.cur s.topE ∧ HeapReach H0 (rcSupp R0) s.cur) ∧
    (s.hasRes = 1#32 → LiveExprIn s.H s.res s.resE ∧ lkMDataDepth s.resE ≤ lkMDataDepth s.topE))

@[expose] public def MsLpLoopMem {craw : BitVec 64} (rt : BitVec 64) (F1 : Mem 64 → Prop)
    (s : MsLpLoopSt craw) : Mem 64 → Prop :=
  LkTwoZoneExtInv rt s.H LkPersistMap.empty s.ext ⋆ s.cb.mem ⋆
    bytes s.stk (bytes64 (msLpFramesWords s.frames.reverse) ++ s.tail) ⋆ F1

public theorem cacheBaseExtD_ins_pres3 {craw : BitVec 64} {cb cb' : LkRepCacheBuf craw}
    {ext ext' : AllocMap}
    (h : (cb'.es = cb.es ∧ ext' = ext) ∨ (cb'.es ≠ craw ∧ ext cb'.es = none ∧
      ext' = (if cb.es = craw then ext else ext.erase cb.es).insert cb'.es cb'.spilledCap)) :
    cacheBaseExtD craw cb' ext' = cacheBaseExtD craw cb ext := by
  rcases h with ⟨h1, h2⟩ | ⟨hne, hnone, hext⟩
  · unfold cacheBaseExtD; rw [h1, h2]
  · unfold cacheBaseExtD; rw [ite_eq_right hne, hext]; refine allocMap_er_ins_d ?_
    by_cases hc : cb.es = craw
    · rw [ite_eq_left hc]; exact hnone
    · rw [ite_eq_right hc]; unfold AllocMap.erase; by_cases he : cb'.es = cb.es <;> simp [he, hnone]

public theorem cacheBaseExtD_stk_some3 {craw stk : BitVec 64} {cb : LkRepCacheBuf craw}
    {ext ext0 : AllocMap} {crawCap stkCap : Nat} (hne : stk ≠ craw)
    (hbase : cacheBaseExtD craw cb ext = (ext0.insert craw crawCap).insert stk stkCap) :
    ext stk = some stkCap ∧ cb.es ≠ stk := by
  have hB : (cacheBaseExtD craw cb ext) stk = some stkCap := by rw [hbase]; simp [AllocMap.insert]
  unfold cacheBaseExtD at hB; by_cases hc : cb.es = craw
  · rw [ite_eq_left hc] at hB; exact ⟨hB, by rw [hc]; exact hne.symm⟩
  · rw [ite_eq_right hc] at hB; unfold AllocMap.erase at hB
    by_cases he : stk = cb.es <;> simp [he] at hB; exact ⟨hB, Ne.symm he⟩

public theorem cacheBaseExtD_craw_ne_none3 {craw stk : BitVec 64} {cb : LkRepCacheBuf craw}
    {ext ext0 : AllocMap} {crawCap stkCap : Nat} (hne : stk ≠ craw)
    (hbase : cacheBaseExtD craw cb ext = (ext0.insert craw crawCap).insert stk stkCap) :
    ext craw ≠ none := by
  have hB : (cacheBaseExtD craw cb ext) craw = some crawCap := by
    rw [hbase, AllocMap.insert_ne _ hne.symm, AllocMap.insert_self]
  unfold cacheBaseExtD at hB; by_cases hc : cb.es = craw
  · rw [ite_eq_left hc] at hB; rw [hB]; simp
  · rw [ite_eq_right hc] at hB; unfold AllocMap.erase at hB
    rw [ite_eq_right (Ne.symm hc)] at hB; rw [hB]; simp

public theorem msLp_extFramed_full {craw stk : BitVec 64} {cb : LkRepCacheBuf craw}
    {ext ext0 : AllocMap} {crawCap stkCap : Nat} {bs : List UInt8}
    {H0 H : LkHeapMap} {R0 : BitVec 64 → Nat} {F : Mem 64 → Prop}
    (hFr0 : LkExtFramed ext0 F) (hstkPos : 0 < bs.length)
    (hbase : cacheBaseExtD craw cb ext = (ext0.insert craw crawCap).insert stk stkCap)
    (hcb : MsRepCacheWf cb ext H0 H R0) :
    LkExtFramed ext (cb.mem ⋆ bytes stk bs ⋆ region (craw + 408#64) (crawCap - 408) ⋆ F) := by
  intro q c hq mA hmA
  have hmB : (cb.mem ⋆ (bytes stk bs ⋆ (region (craw + 408#64) (crawCap - 408) ⋆ F))) mA := by
    fperm hmA
  by_cases hqc : q = craw
  · rw [hqc]
    unfold LkRepCacheBuf.mem at hmA
    by_cases hc : cb.es = craw
    · rw [ite_eq_left hc] at hmA
      have h16 := hcb.2.2.2.2.2.1 hc
      have hreg := lkRepEntriesMem_to_reg_3 (p := craw) (xs := cb.slots) (by omega)
        (by fperm hmA : (lkRepEntriesMem craw cb.slots ⋆ _) mA)
      rw [h16] at hreg
      exact sep_mem_of_left (craw_reg408_3 (by fperm hreg))
        (fun _ => region_mem_base (by decide : 0 < 408))
    · rw [ite_eq_right hc] at hmA
      exact sep_mem_of_left (craw_reg408_3 (by fperm hmA))
        (fun _ => region_mem_base (by decide : 0 < 408))
  · by_cases hqs : q = stk
    · rw [hqs]
      exact sep_mem_of_left (by fperm hmA : (bytes stk bs ⋆ _) mA)
        (fun _ hm => region_mem_base hstkPos (bytes_to_region hm))
    · by_cases hqe : q = cb.es
      · rw [hqe]
        have hneC : cb.es ≠ craw := fun h => hqc (hqe.trans h)
        obtain ⟨hspLe, hspLt, _⟩ := hcb.2.2.2.2.2.2.1 hneC
        unfold LkRepCacheBuf.mem at hmA; rw [ite_eq_right hneC] at hmA
        have hr1 := lkRepEntriesMem_to_reg_3 (p := cb.es) (xs := cb.slots)
          (by have := hcb.2.2.2.1; omega) (by fperm hmA : (lkRepEntriesMem cb.es cb.slots ⋆ _) mA)
        exact sep_mem_of_left hr1 (fun _ => region_mem_base (by have := hcb.2.2.1; omega))
      · have hB : (cacheBaseExtD craw cb ext) q = some c := by
          unfold cacheBaseExtD; by_cases hc : cb.es = craw
          · rw [ite_eq_left hc]; exact hq
          · rw [ite_eq_right hc]; unfold AllocMap.erase; rw [ite_eq_right hqe]; exact hq
        rw [hbase, AllocMap.insert_ne _ hqs, AllocMap.insert_ne _ hqc] at hB
        exact sep_mem_of_left (by fperm hmA : (F ⋆ _) mA) (hFr0 q c hB)

public theorem msLp_extFramed_spill {craw stk : BitVec 64} {cb : LkRepCacheBuf craw}
    {ext ext0 : AllocMap} {crawCap stkCap : Nat} {bs : List UInt8}
    {F : Mem 64 → Prop}
    (hFr0 : LkExtFramed ext0 F) (hstkPos : 0 < bs.length)
    (hbase : cacheBaseExtD craw cb ext = (ext0.insert craw crawCap).insert stk stkCap)
    (hneC : cb.es ≠ craw) :
    LkExtFramed (ext.erase cb.es)
      (region craw 384 ⋆ cell64 (craw + 384#64) cb.es ⋆ cell64 (craw + 392#64) cb.mask ⋆
        cell64 (craw + 400#64) cb.len ⋆
        (bytes stk bs ⋆ region (craw + 408#64) (crawCap - 408) ⋆ F)) := by
  intro q c hq mA hmA
  have hB : (cacheBaseExtD craw cb ext) q = some c := by
    unfold cacheBaseExtD; rw [ite_eq_right hneC]; exact hq
  rw [hbase] at hB
  by_cases hqs : q = stk
  · rw [hqs]
    exact sep_mem_of_left (by fperm hmA : (bytes stk bs ⋆ _) mA)
      (fun _ hm => region_mem_base hstkPos (bytes_to_region hm))
  · rw [AllocMap.insert_ne _ hqs] at hB
    by_cases hqc : q = craw
    · rw [hqc]
      have h408 := craw_reg408_3 (by fperm hmA)
      exact sep_mem_of_left h408 (fun _ => region_mem_base (by decide : 0 < 408))
    · rw [AllocMap.insert_ne _ hqc] at hB
      exact sep_mem_of_left (by fperm hmA : (F ⋆ _) mA) (hFr0 q c hB)

public theorem bv64_w4_off {stk top : BitVec 64} (j : Nat) (htop : top.toNat ≤ 0x01000000)
    (hj : j < 4) :
    stk + ((top <<< (2 : Nat)) + BitVec.ofNat 64 j) * (8 : BitVec 64) =
      stk + BitVec.ofNat 64 (8 * (4 * top.toNat + j)) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  have hsh : (top <<< (2 : Nat)).toNat = 4 * top.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_mul, BitVec.toNat_add, hsh, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show (8 : BitVec 64).toNat = 8 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

public theorem bv64_w4_off0 {stk top : BitVec 64} (htop : top.toNat ≤ 0x01000000) :
    stk + (top <<< (2 : Nat)) * (8 : BitVec 64) =
      stk + BitVec.ofNat 64 (8 * (4 * top.toNat)) := by
  have h := bv64_w4_off (stk := stk) (top := top) 0 htop (by decide)
  simpa using h

public theorem msLp_stk4_load {stk : BitVec 64} {fr : MsLpFrame} {rest : List MsLpFrame}
    {tl : List UInt8} {G : Mem 64 → Prop} {m : Mem 64} (j : Nat) (v : BitVec 64) (hj : j < 4)
    (hv : fr.words[j]'(by simp [MsLpFrame.words]; omega) = v)
    (hfit : 32 * (rest.length + 1) + tl.length < 2 ^ 64)
    (hm : (bytes stk (bytes64 (msLpFramesWords (fr :: rest).reverse) ++ tl) ⋆ G) m)
    {p : BitVec 64} (hp : p = stk + BitVec.ofNat 64 (8 * (4 * rest.length + j)))
    {Q : BitVec 64 → Prop} (hk : Q v) :
    ∃ x, loadVal m i64 p = some x ∧ Q x := by
  have hws := msLpFramesWords_len rest.reverse; rw [List.length_reverse] at hws
  have hlenAll : (msLpFramesWords (fr :: rest).reverse).length = 4 * rest.length + 4 := by
    rw [msLpFramesWords_len, List.length_reverse, List.length_cons]; omega
  have hidx : 4 * rest.length + j < (msLpFramesWords (fr :: rest).reverse).length := by omega
  have hget : (msLpFramesWords (fr :: rest).reverse)[4 * rest.length + j]'hidx = v := by
    simp only [msLpFramesWords_rev_cons]
    rw [List.getElem_append_right (by omega)]
    have : 4 * rest.length + j - (msLpFramesWords rest.reverse).length = j := by omega
    simpa [this] using hv
  have hsp := bytes64_split_word (tail := tl) (k := 4 * rest.length + j) hidx (by omega) hm
  rw [hget] at hsp
  exact ⟨v, hp ▸ loadVal_cell64 (by fperm hsp : (cell64 _ v ⋆ _) m), hk⟩

public theorem msLp_stk4_store_top {stk : BitVec 64} {fr fr' : MsLpFrame}
    {rest : List MsLpFrame} {tl : List UInt8} {G : Mem 64 → Prop} {m : Mem 64}
    (j : Nat) (v : BitVec 64) (hj : j < 4)
    (hset : fr.words.set j v = fr'.words)
    (hfit : 32 * (rest.length + 1) + tl.length < 2 ^ 64)
    (hm : (bytes stk (bytes64 (msLpFramesWords (fr :: rest).reverse) ++ tl) ⋆ G) m)
    {p : BitVec 64} (hp : p = stk + BitVec.ofNat 64 (8 * (4 * rest.length + j))) :
    storeOk m i64 p ∧
    (bytes stk (bytes64 (msLpFramesWords (fr' :: rest).reverse) ++ tl) ⋆ G)
      (storeMem m i64 p v) := by
  have hws := msLpFramesWords_len rest.reverse; rw [List.length_reverse] at hws
  have hlenAll : (msLpFramesWords (fr :: rest).reverse).length = 4 * rest.length + 4 := by
    rw [msLpFramesWords_len, List.length_reverse, List.length_cons]; omega
  have hidx : 4 * rest.length + j < (msLpFramesWords (fr :: rest).reverse).length := by omega
  have hsp := bytes64_split_word (tail := tl) (k := 4 * rest.length + j) hidx (by omega) hm
  rw [hp]
  obtain ⟨hok, hm1⟩ := store_cell64 v (by fperm hsp : (cell64 _ _ ⋆ _) m)
  refine ⟨hok, ?_⟩
  have hmg := bytes64_merge_word (base := stk) (ws := msLpFramesWords (fr :: rest).reverse)
    (tail := tl) (k := 4 * rest.length + j) (v := v) hidx (by omega) (by fperm hm1)
  have hsetAll : (msLpFramesWords (fr :: rest).reverse).set (4 * rest.length + j) v =
      msLpFramesWords (fr' :: rest).reverse := by
    rw [msLpFramesWords_rev_cons, msLpFramesWords_rev_cons, List.set_append,
      ite_eq_right (by omega),
      show 4 * rest.length + j - (msLpFramesWords rest.reverse).length = j by omega, hset]
  rwa [hsetAll] at hmg

public theorem msLp_push1 {stk p v : BitVec 64} {ws : List (BitVec 64)} {tl : List UInt8}
    {G : Mem 64 → Prop} {m : Mem 64} (htl : 8 ≤ tl.length)
    (hfit : 8 * ws.length + tl.length < 2 ^ 64)
    (hm : (bytes stk (bytes64 ws ++ tl) ⋆ G) m)
    (hp : p = stk + BitVec.ofNat 64 (8 * ws.length)) :
    storeOk m i64 p ∧
    (bytes stk (bytes64 (ws ++ [v]) ++ tl.drop 8) ⋆ G) (storeMem m i64 p v) := by
  obtain ⟨_, hsp⟩ := bytes_u64_push_split (stk := stk) (xs := ws) (tail := tl) (F := G)
    htl (Nat.le_of_lt hfit) hm
  rw [hp]; obtain ⟨hok, hm1⟩ := store_cell64 v (by fperm hsp : (cell64 _ _ ⋆ _) m)
  refine ⟨hok, bytes_u64_push_merge (by rw [List.length_drop]; omega) (by fperm hm1)⟩

public theorem msLp_pop_arith {fr : MsLpFrame} {rest : List MsLpFrame} {top : BitVec 64}
    {tl : List UInt8} {stkCap : Nat}
    (hfl : rest.length + 1 = top.toNat) (htot : 32 * (rest.length + 1) + tl.length = stkCap) :
    (top - 1#64).toNat = rest.length ∧
    32 * rest.length + (bytes64 fr.words ++ tl).length = stkCap := by
  refine ⟨by rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
              show (1#64 : BitVec 64).toNat = 1 from rfl]; omega,
          by rw [List.length_append, bytes64_length]; simp [MsLpFrame.words]; omega⟩

public theorem msLp_owned_st0 (R0 : BitVec 64 → Nat) (fr : MsLpFrame) (rest : List MsLpFrame)
    (h : fr.st = 0) :
    rcAddList R0 (msLpFramesOwned (fr :: rest)) = rcAddList R0 (msLpFramesOwned rest) := by
  simp [msLpFramesOwned, MsLpFrame.owned, h]

public theorem msLp_owned_st1 (R0 : BitVec 64 → Nat) (fr : MsLpFrame) (rest : List MsLpFrame)
    (h : fr.st = 1) :
    rcAddList R0 (msLpFramesOwned (fr :: rest)) =
      rcAdd1 (rcAddList R0 (msLpFramesOwned rest)) fr.s2 := by
  funext q; simp only [msLpFramesOwned, List.flatMap_cons, MsLpFrame.owned, h,
    show 1 ≤ 1 by decide, show ¬(2 ≤ 1) by decide, ↓reduceIte, List.append_nil,
    rcAddList_eval, rcAdd1, List.count_append]
  by_cases hq : q = fr.s2
  · subst hq; simp only [List.count_singleton, beq_self_eq_true, ↓reduceIte]; omega
  · have hc0 : List.count q [fr.s2] = 0 := List.count_eq_zero.mpr (by simp [hq])
    rw [hc0, ite_eq_right hq]; omega

public theorem msLp_owned_st2 (R0 : BitVec 64 → Nat) (fr : MsLpFrame) (rest : List MsLpFrame)
    (h : fr.st = 2) :
    rcAddList R0 (msLpFramesOwned (fr :: rest)) =
      rcAdd1 (rcAdd1 (rcAddList R0 (msLpFramesOwned rest)) fr.s2) fr.s3 := by
  funext q; simp only [msLpFramesOwned, List.flatMap_cons, MsLpFrame.owned, h,
    show 1 ≤ 2 by decide, show 2 ≤ 2 by decide, ↓reduceIte,
    rcAddList_eval, rcAdd1, List.count_append]
  have hcnt : ∀ a : BitVec 64, List.count q [a] = if q = a then 1 else 0 := fun a => by
    by_cases hq : q = a
    · subst hq; simp
    · rw [List.count_eq_zero.mpr (by simp [hq]), ite_eq_right hq]
  rw [hcnt fr.s2, hcnt fr.s3]; omega

/-! ### AST Extractors for Modular `lk_expr_instantiate_lparams` Proofs -/

@[expose] public def kLet3 {ts : List Ty} (v : Tup Val ts) :
    Expr Val Cont [i64] → Expr Val Cont [i64]
  | .let_ (ts := s) _ k => if h : s = ts then k (h ▸ v) else .ret (.imm 0, ())
  | _ => .ret (.imm 0, ())
@[expose] public def kLoad3 (v : BitVec 64) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .load (t := .bits 64) _ k => k v | _ => .ret (.imm 0, ())
@[expose] public def kCall3 {bs : List Ty} (v : Tup Val bs) :
    Expr Val Cont [i64] → Expr Val Cont [i64]
  | .call (bs := s) _ _ k => if h : s = bs then k (h ▸ v) else .ret (.imm 0, ())
  | _ => .ret (.imm 0, ())
@[expose] public def kJnzT3 : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .jnz _ t _ => t | _ => .ret (.imm 0, ())
@[expose] public def kJnzE3 : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .jnz _ _ e => e | _ => .ret (.imm 0, ())
@[expose] public def kGrpB03 {ts : List Ty} (J : Cont ts) (x : Tup Val ts) :
    Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := s) b _ =>
    if h : s = [ts] then Blocks.get (h ▸ b (h ▸ (J, ()))) .here x else .ret (.imm 0, ())
  | _ => .ret (.imm 0, ())
@[expose] public def kGrpE3 {ts : List Ty} (J : Cont ts) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := s) _ e => if h : s = [ts] then e (h ▸ (J, ())) else .ret (.imm 0, ())
  | _ => .ret (.imm 0, ())
public abbrev kF3 (e : Expr Val Cont [i64]) := e |> kLet3 (ts := [Ty.bool]) (false, ()) |> kJnzE3
public abbrev kL03 (e : Expr Val Cont [i64]) := e |> kLet3 (ts := [i64]) (0#64, ())

@[expose] public def msLpLoopRoot (rt pool e0p psp vsp craw sraw : BitVec 64) :
    Expr Val Cont [i64] :=
  lk_expr_instantiate_lparams_body Val Cont (rt, pool, e0p, psp, vsp, ())
  |> kGrpE3 (ts := []) (fun _ _ => True)
  |> kL03 |> kF3 |> kL03 |> kF3 |> kCall3 (bs := [i32]) (1#32, ()) |> kF3
  |> kCall3 (bs := [i64]) (craw, ()) |> kF3
  |> kCall3 (bs := []) () |> kL03 |> kCall3 (bs := [i64]) (sraw, ()) |> kF3

@[expose] public def msLpAfterExpr (rt pool e0p psp vsp craw sraw : BitVec 64)
    (B : Cont MsLpLoopTs) (st : Tup Val MsLpLoopTs) :=
  msLpLoopRoot rt pool e0p psp vsp craw sraw |> kGrpB03 B st

@[expose] public def msLpIterExpr (rt pool e0p psp vsp craw sraw : BitVec 64)
    (B L : Cont MsLpLoopTs) (st : Tup Val MsLpLoopTs) :=
  msLpLoopRoot rt pool e0p psp vsp craw sraw |> kGrpE3 B |> kGrpB03 L st

@[expose] public def msLpDescentExpr (rt pool e0p psp vsp craw sraw : BitVec 64)
    (B L Jc : Cont MsLpLoopTs) (st : Tup Val MsLpLoopTs) :=
  msLpIterExpr rt pool e0p psp vsp craw sraw B L st
  |> kLet3 (ts := [Ty.bool]) (true, ()) |> kJnzT3 |> kGrpE3 Jc
  |> kLet3 (ts := [Ty.bool]) (true, ()) |> kJnzT3

@[expose] public def msLpDescentTagExpr (rt pool e0p psp vsp craw sraw : BitVec 64)
    (B L Jc Jd3 : Cont MsLpLoopTs) (tag : BitVec 32) (st : Tup Val MsLpLoopTs) :=
  msLpDescentExpr rt pool e0p psp vsp craw sraw B L Jc st
  |> kGrpE3 (ts := MsLpLoopTs) (fun _ _ => True) |> kCall3 (bs := [i32]) (1#32, ()) |> kF3
  |> kGrpB03 (ts := [i64]) (fun _ _ => True) (0#64, ())
  |> kGrpE3 (ts := MsLpLoopTs) (fun _ _ => True) |> kF3
  |> kCall3 (bs := [i32]) (tag, ()) |> kGrpE3 Jd3 |> kLet3 (ts := [Ty.bool]) (true, ())

@[expose] public def msLpAscentExpr (rt pool e0p psp vsp craw sraw : BitVec 64)
    (B L Jc : Cont MsLpLoopTs) (st : Tup Val MsLpLoopTs) :=
  msLpIterExpr rt pool e0p psp vsp craw sraw B L st
  |> kLet3 (ts := [Ty.bool]) (true, ()) |> kJnzT3 |> kGrpE3 Jc
  |> kLet3 (ts := [Ty.bool]) (true, ()) |> kJnzE3

@[expose] public def msLpAscentTailExpr (rt pool e0p psp vsp craw sraw : BitVec 64)
    (B L Jc : Cont MsLpLoopTs) (Ja1 : Cont MsLpAscTs)
    (origp fst : BitVec 64) (tag : BitVec 32) (st : Tup Val MsLpLoopTs) :=
  let tm1 := st.2.2.1 - (1 : BitVec 64)
  msLpAscentExpr rt pool e0p psp vsp craw sraw B L Jc st |> kF3
  |> kLet3 (ts := [i64]) (tm1, ()) |> kLet3 (ts := [i64]) (tm1 <<< (2 : BitVec 64), ())
  |> kL03 |> kL03 |> kLoad3 origp |> kL03 |> kL03 |> kL03 |> kLoad3 fst
  |> kCall3 (bs := [i32]) (tag, ()) |> kGrpE3 (ts := MsLpAscTs) (fun _ _ => True)
  |> kF3 |> kGrpE3 Ja1 |> kGrpE3 (ts := []) (fun _ _ => True) |> kF3 |> kF3

public structure MsLpEnv (Γ : Env) : Prop where
  hRealloc  : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec
  hFree     : Γ.Has "c0_mheap_free" c0MheapFreeSpec
  hTag      : Γ.Has "lk_obj_tag" lkObjTagSpec
  hGet      : Γ.Has "lk_ctor_get" lkCtorGetSpec
  hInc      : Γ.Has "lk_inc" lkIncSpec
  hDec      : Γ.Has "lk_dec" lkDecExtCoreSpec
  hHasLP    : Γ.Has "lk_expr_has_level_param" lkExprHasLevelParamSpec
  hUnsh     : Γ.Has "lk_is_likely_unshared" lkIsLikelyUnsharedSpec
  hRepLk    : Γ.Has "lk_rep_cache_lookup" lkRepCacheLookupSpec
  hRepIns   : Γ.Has "lk_rep_cache_insert" lkRepCacheInsertRcSpec
  hRepDes   : Γ.Has "lk_rep_cache_destroy" lkRepCacheDestroyExtSpec
  hLvlInst  : Γ.Has "lk_level_instantiate" lkLevelInstantiateMsSpec
  hLLInst   : Γ.Has "lk_level_list_instantiate" lkLevelListInstantiateMsSpec
  hMkSort   : Γ.Has "lk_expr_mk_sort" lkExprMkSortExtSpec
  hMkConst  : Γ.Has "lk_expr_mk_const" lkExprMkConstExtSpec
  hUpdApp   : Γ.Has "lk_expr_update_app" lkExprUpdateAppExtSpec
  hUpdLam   : Γ.Has "lk_expr_update_lam" (lkExprUpdateBinderExtSpec 6 29#32)
  hUpdFor   : Γ.Has "lk_expr_update_forall" (lkExprUpdateBinderExtSpec 7 31#32)
  hUpdLet   : Γ.Has "lk_expr_update_let" lkExprUpdateLetExtSpec
  hUpdMData : Γ.Has "lk_expr_update_mdata" lkExprUpdateMDataExtSpec
  hUpdProj  : Γ.Has "lk_expr_update_proj" lkExprUpdateProjExtSpec

#assert_std3 step_trans3
#assert_std3 reach_step3
#assert_std3 reach_child_back3
#assert_std3 tz_expr_has_lp_ok
#assert_std3 liveNameIn_liveObjAt3
#assert_std3 MsRepCacheWf
#assert_std3 msRepCacheWf_step
#assert_std3 msRepCache_init
#assert_std3 msRepCache_lookup
#assert_std3 msRepCache_insert
#assert_std3 msRepCache_destroy
#assert_std3 msUpd_expr_app
#assert_std3 msUpd_expr_binder
#assert_std3 msUpd_expr_let
#assert_std3 msUpd_expr_mdata
#assert_std3 msUpd_expr_proj
#assert_std3 MsLpFrame
#assert_std3 MsLpFrame.words
#assert_std3 MsLpFrame.owned
#assert_std3 msLpFramesWords
#assert_std3 msLpFramesOwned
#assert_std3 msLpFramesWords_len
#assert_std3 msLpFramesWords_rev_cons
#assert_std3 bytes64_msLp_pop
#assert_std3 msLpDfsWork
#assert_std3 msLpFrameWork
#assert_std3 msLpStackWork
#assert_std3 msLpCurRc
#assert_std3 MsLpFrame.Wf
#assert_std3 MsLpFrame.expectChild
#assert_std3 MsLpFramesOk
#assert_std3 msLpFramesOk_step
#assert_std3 MsLpLoopSt
#assert_std3 MsLpLoopTs
#assert_std3 MsLpAscTs
#assert_std3 MsLpLoopSt.proj
#assert_std3 MsLpLoopSt.meas
#assert_std3 MsLpLoopInv
#assert_std3 MsLpLoopMem
#assert_std3 cacheBaseExtD_ins_pres3
#assert_std3 cacheBaseExtD_stk_some3
#assert_std3 cacheBaseExtD_craw_ne_none3
#assert_std3 msLp_extFramed_full
#assert_std3 msLp_extFramed_spill
#assert_std3 bv64_w4_off
#assert_std3 bv64_w4_off0
#assert_std3 msLp_stk4_load
#assert_std3 msLp_stk4_store_top
#assert_std3 msLp_push1
#assert_std3 msLp_pop_arith
#assert_std3 msLp_owned_st0
#assert_std3 msLp_owned_st1
#assert_std3 msLp_owned_st2
#assert_std3 kLet3
#assert_std3 kLoad3
#assert_std3 kCall3
#assert_std3 kJnzT3
#assert_std3 kJnzE3
#assert_std3 kGrpB03
#assert_std3 kGrpE3
#assert_std3 kF3
#assert_std3 kL03
#assert_std3 msLpLoopRoot
#assert_std3 msLpAfterExpr
#assert_std3 msLpIterExpr
#assert_std3 msLpDescentExpr
#assert_std3 msLpDescentTagExpr
#assert_std3 msLpAscentExpr
#assert_std3 msLpAscentTailExpr
#assert_std3 MsLpEnv

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermAlgExt3
