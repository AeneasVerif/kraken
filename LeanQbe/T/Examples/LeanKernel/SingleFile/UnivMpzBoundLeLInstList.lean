/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLInstLvl2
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
# Wave-E6 Inclusive-MPZ `lk_level_list_instantiate` WP (`SingleFile/UnivMpzBoundLeLInstList`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) real compiled C0 WP for
`lk_level_list_instantiate` over `LkAlgHeapInvLe` + `LkLvlOk`!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option Elab.async false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLInstList

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
  (bytes64_append region_sep_unpack bytes_to_region_sep bytes_u64_push_split bytes_u64_push_merge)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState (SpecMono)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors (lkListConsExtSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
  (lkDecExtCoreSpec lkTwoZoneExt_malloc_buf lkTwoZoneExt_free_buf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  (rcAdd1 rcSupp rc_le_add1 heapReach_mono_root heapReach_of_heapLeOn LiveFootprint
   liveFootprint_reach)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
  (LkLiveObjAtH LiveLevelsIn liveLevelsIn_mono_on)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInstCore
  (tz_ctor_get_ok allocMap_er_ins_d)
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
  (LkHeapMpzBoundLe LkAlgHeapInvLe)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCoreOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePin
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCache
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeNats
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlMk
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeInstCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLInstLvl1
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLInstLvl2
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMpzBoundLeLInstList leaked arch imports: {arch.toList}"

local fc_simp_set! wpU2b := [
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

private theorem jnz_t2b {b : Bool} {P Q : Prop} (hb : b = true) (hp : P) :
    (b = true → P) ∧ (b = false → Q) := ⟨fun _ => hp, fun h => (by rw [hb] at h; cases h)⟩
private theorem jnz_f2b {b : Bool} {P Q : Prop} (hb : b = false) (hq : Q) :
    (b = true → P) ∧ (b = false → Q) := ⟨fun h => (by rw [hb] at h; cases h), fun _ => hq⟩
private theorem jnz_p2b {P A B : Prop} (hp : P) (ha : A) : (P → A) ∧ (¬P → B) :=
  ⟨fun _ => ha, fun h => absurd hp h⟩
private theorem jnz_np2b {P A B : Prop} (hp : ¬P) (hb : B) : (P → A) ∧ (¬P → B) :=
  ⟨fun h => absurd h hp, fun _ => hb⟩

private theorem step_trans2b {M : Nat} {H0 H1 H2 : LkHeapMap} {R0 R1 : BitVec 64 → Nat}
    (hSt0 : LkAlgHeapInvLe M H0 R0) (hRle : ∀ p, R0 p ≤ R1 p)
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

private theorem reach_step2b {M : Nat} {H0 H1 : LkHeapMap} {R0 R1 : BitVec 64 → Nat}
    {p : BitVec 64} (hSt0 : LkAlgHeapInvLe M H0 R0) (hRle : ∀ q, R0 q ≤ R1 q)
    (h01 : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1)
    (hp : HeapReach H0 (rcSupp R0) p) : HeapReach H1 (rcSupp R1) p :=
  heapReach_mono_root (fun x hx => by unfold rcSupp at *; have := hRle x; omega) p
    (heapReach_of_heapLeOn (liveFootprint_reach hSt0.2.1 hSt0.2.2.2.2.2.2.2) h01
      (fun _ h => TwoZoneReach.root h) p hp)

private theorem reach_child_back2b {M : Nat} {H0 H : LkHeapMap} {R0 : BitVec 64 → Nat}
    {p c : BitVec 64} {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (hSt0 : LkAlgHeapInvLe M H0 R0) (h01 : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H)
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

private theorem extFramed_ins_bytes2b {ext0 : AllocMap} {p : BitVec 64} {cap : Nat}
    {bs : List UInt8} {F : Mem 64 → Prop} (hFr : LkExtFramed ext0 F) (hpos : 0 < bs.length) :
    LkExtFramed (ext0.insert p cap) (bytes p bs ⋆ F) :=
  lkExtFramed_insert (fun _ hm => region_mem_base (by omega) (bytes_to_region hm)) hFr

private theorem liveLevelsIn_liveObjAt2b {H : LkHeapMap} {p : BitVec 64} {us : List LkLevel}
    (h : LiveLevelsIn H p us) : LkLiveObjAtH H p := by
  cases us with
  | nil => rw [h]; exact Or.inr (Or.inl (by decide))
  | cons _ _ =>
    rcases h with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp

private theorem liveLevelsIn_ne0 {H : LkHeapMap} {p : BitVec 64} {us : List LkLevel}
    (h : LiveLevelsIn H p us) : p ≠ 0#64 := by
  cases us with
  | nil => rw [h]; decide
  | cons _ _ => rcases h with ⟨_, _, hc, _, _⟩; exact hc.1

private theorem list_snoc2b {α : Type} : ∀ {xs : List α}, xs ≠ [] → ∃ init x, xs = init ++ [x]
  | [], h => absurd rfl h
  | [a], _ => ⟨[], a, rfl⟩
  | a :: b :: rest, _ =>
    let ⟨init, x, heq⟩ := list_snoc2b (xs := b :: rest) (by simp)
    ⟨a :: init, x, by simp [heq]⟩

private theorem bv64_mul8_2b (j : BitVec 64) (hj : j.toNat < 2 ^ 61) :
    j * (8 : BitVec 64) = BitVec.ofNat 64 (8 * j.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (8 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm]

private theorem rcAddList_drop_cons (R0 : BitVec 64 → Nat) (ws : List (BitVec 64)) (j : Nat)
    (hj : j < ws.length) :
    rcAddList R0 (ws.drop j) = rcAdd1 (rcAddList R0 (ws.drop (j + 1))) (ws[j]'hj) := by
  rw [List.drop_eq_getElem_cons hj]
  funext q; simp only [rcAddList, rcAdd1]

private theorem rcAddList_snoc (R0 : BitVec 64 → Nat) (xs : List (BitVec 64)) (x : BitVec 64) :
    rcAddList R0 (xs ++ [x]) = rcAdd1 (rcAddList R0 xs) x := by
  funext q; simp only [rcAddList_eval, rcAdd1, List.count_append]
  by_cases hq : q = x
  · subst hq; simp only [List.count_singleton, beq_self_eq_true, ↓reduceIte]; omega
  · have hc0 : List.count q [x] = 0 := List.count_eq_zero.mpr (by simp [hq])
    rw [hc0, ite_eq_right hq]; omega

private theorem msLList_dec_up_wp {Γ : Env}
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    {M : Nat} {rt raw bound : BitVec 64} {H0 H : LkHeapMap} {R0 : BitVec 64 → Nat}
    {ext0 : AllocMap} {ws : List (BitVec 64)} {tail : List UInt8} {cap : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost} {after : Expr Val Cont [i64]}
    (hSt0 : LkAlgHeapInvLe M H0 R0) (hFr0 : LkExtFramed ext0 F)
    (h01 : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H)
    (hSt : LkAlgHeapInvLe M H (rcAddList R0 ws))
    (hlen : bound.toNat = ws.length) (_hboundLt : ws.length ≤ 0x0FFFFFFF)
    (htot : 8 * ws.length + tail.length = cap) (hcapPos : 0 < cap) (hcapLt : cap < 2 ^ 64)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty (ext0.insert raw cap) ⋆
      bytes raw (bytes64 ws ++ tail) ⋆ F) m)
    (hAfter : ∀ H' m', LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H' →
      LkAlgHeapInvLe M H' R0 →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty (ext0.insert raw cap) ⋆
        bytes raw (bytes64 ws ++ tail) ⋆ F) m' → wp Γ Q X after m') :
    wp Γ Q X (.group (sig := [[i64]]) (fun Js => .cons (fun p =>
      .let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (.var p.1, .var bound, ())) fun p1 =>
        .jnz (.var p1.1)
          (.let_ (Op.mk (.mul i64) (.var p.1, .imm 8, ())) fun p2 =>
            .let_ (Op.mk (.add i64) (.var raw, .var p2.1, ())) fun p3 =>
              .load i64 (.var p3.1) fun ld =>
                .call "lk_dec" (as := [i64, i64]) (bs := [i32]) (.var rt, .var ld, ()) fun _ =>
                  .let_ (Op.mk (.add i64) (.var p.1, .imm 1, ())) fun p4 =>
                    .jump Js.1 (.var p4.1, ()))
          after) .nil) fun Js => .jump Js.1 (.imm 0, ())) m := by
  have hFrB : LkExtFramed (ext0.insert raw cap) (bytes raw (bytes64 ws ++ tail) ⋆ F) :=
    extFramed_ins_bytes2b hFr0 (by rw [List.length_append, bytes64_length]; omega)
  refine wp_while_record (ts := [i64]) (α := BitVec 64 × LkHeapMap) (fun a => (a.1, ()))
    (fun a => bound.toNat - a.1.toNat)
    (fun ⟨j, Hw⟩ => j.toNat ≤ bound.toNat ∧
      LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 Hw ∧
      LkAlgHeapInvLe M Hw (rcAddList R0 (ws.drop j.toNat)))
    (fun ⟨_, Hw⟩ => LkTwoZoneExtInv rt Hw LkPersistMap.empty (ext0.insert raw cap) ⋆
      bytes raw (bytes64 ws ++ tail) ⋆ F) emp
    (fun _L hL => hL (0#64, H) m ⟨Nat.zero_le _, h01, by simpa using hSt⟩
      (by rw [sep_emp]; exact hm))
    fun _L ⟨j, Hw⟩ m1 ⟨hjle, h01w, hStw⟩ hm1 ih => ?_
  rw [sep_emp] at hm1; dsimp only [Blocks.get]
  by_cases hlt : j.toNat < bound.toNat
  · have hult : j.ult bound = true := by unfold BitVec.ult; exact decide_eq_true hlt
    have hjWs : j.toNat < ws.length := by omega
    have hsp := bytes64_split_word (k := j.toNat) hjWs (by omega)
      (by fperm hm1 : (bytes raw (bytes64 ws ++ tail) ⋆ _) m1)
    fsimp [wpU2b]; refine jnz_t2b hult ?_
    have hld : loadVal m1 i64 (raw + j * (8 : BitVec 64)) = some (ws[j.toNat]'hjWs) := by
      rw [bv64_mul8_2b j (by omega)]; exact loadVal_cell64 (by fperm hsp)
    refine ⟨ws[j.toNat]'hjWs, hld, ?_⟩
    have hStDec : LkAlgHeapInvLe M Hw (rcAdd1 (rcAddList R0 (ws.drop (j.toNat + 1)))
        (ws[j.toNat]'hjWs)) := rcAddList_drop_cons R0 ws j.toNat hjWs ▸ hStw
    apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
    refine lkAlgLe_dec hFrB hStDec (by fperm hm1) fun _ Hw' m2 hle' _ hSt' hm2 => ?_
    have hj1 : (j + 1#64).toNat = j.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    fsimp [wpU2b]
    exact ih (j + 1#64, Hw') m2 (by dsimp only; rw [hj1]; omega)
      ⟨by rw [hj1]; omega,
       step_trans2b hSt0 (rcAddList_ge_base R0 _) h01w hle',
       by rw [hj1]; exact hSt'⟩ (by rw [sep_emp]; fperm hm2)
  · have hult : j.ult bound = false := by unfold BitVec.ult; exact decide_eq_false hlt
    have hdropNil : ws.drop j.toNat = [] := List.drop_eq_nil_of_le (by omega)
    rw [hdropNil] at hStw
    have hStR0 : LkAlgHeapInvLe M Hw R0 := by simpa [rcAddList] using hStw
    clear ih; fsimp [wpU2b]; exact jnz_f2b hult (hAfter Hw m1 h01w hStR0 hm1)

private theorem msLList_dec_down_wp {Γ : Env}
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    {M : Nat} {rt raw bound : BitVec 64} {H0 H : LkHeapMap} {R0 : BitVec 64 → Nat}
    {ext0 : AllocMap} {ws : List (BitVec 64)} {tail : List UInt8} {cap : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hSt0 : LkAlgHeapInvLe M H0 R0) (hFr0 : LkExtFramed ext0 F)
    (h01 : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H)
    (hSt : LkAlgHeapInvLe M H (rcAddList R0 ws))
    (hraw0 : raw ≠ 0#64) (hnone : ext0 raw = none)
    (hlen : bound.toNat = ws.length) (_hboundLt : ws.length ≤ 0x0FFFFFFF)
    (htot : 8 * ws.length + tail.length = cap) (hcapPos : 0 < cap) (hcapLt : cap < 2 ^ 64)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty (ext0.insert raw cap) ⋆
      bytes raw (bytes64 ws ++ tail) ⋆ F) m)
    (hQ : ∀ H' m', LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H' → LkAlgHeapInvLe M H' R0 →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext0 ⋆ F) m' → Q (0#64, ()) m') :
    wp Γ Q X (.group (sig := [[i64]]) (fun Js => .cons (fun p =>
      .let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (.var p.1, .imm 0, ())) fun p1 =>
        .jnz (.var p1.1)
          (.let_ (Op.mk (.sub i64) (.var p.1, .imm 1, ())) fun p2 =>
            .let_ (Op.mk (.mul i64) (.var p2.1, .imm 8, ())) fun p3 =>
              .let_ (Op.mk (.add i64) (.var raw, .var p3.1, ())) fun p4 =>
                .load i64 (.var p4.1) fun ld =>
                  .call "lk_dec" (as := [i64, i64]) (bs := [i32]) (.var rt, .var ld, ()) fun _ =>
                    .jump Js.1 (.var p2.1, ()))
          (.call "c0_mheap_free" (as := [i64, i64]) (bs := []) (.var rt, .var raw, ()) fun _ =>
            .ret (.imm 0, ()))) .nil) fun Js => .jump Js.1 (.var bound, ())) m := by
  have hFrB : LkExtFramed (ext0.insert raw cap) (bytes raw (bytes64 ws ++ tail) ⋆ F) :=
    extFramed_ins_bytes2b hFr0 (by rw [List.length_append, bytes64_length]; omega)
  refine wp_while_record (ts := [i64]) (α := BitVec 64 × LkHeapMap) (fun a => (a.1, ()))
    (fun a => a.1.toNat)
    (fun ⟨k, Hw⟩ => k.toNat ≤ ws.length ∧
      LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 Hw ∧
      LkAlgHeapInvLe M Hw (rcAddList R0 (ws.take k.toNat)))
    (fun ⟨_, Hw⟩ => LkTwoZoneExtInv rt Hw LkPersistMap.empty (ext0.insert raw cap) ⋆
      bytes raw (bytes64 ws ++ tail) ⋆ F) emp
    (fun _L hL => hL (bound, H) m ⟨by omega, h01, by rw [hlen, List.take_length]; exact hSt⟩
      (by rw [sep_emp]; exact hm))
    fun _L ⟨k, Hw⟩ m1 ⟨hkle, h01w, hStw⟩ hm1 ih => ?_
  rw [sep_emp] at hm1; dsimp only [Blocks.get]
  by_cases hk0 : k = 0#64
  · subst hk0; clear ih; fsimp [wpU2b]; refine jnz_f2b (by decide) ?_
    have hbsLen : (bytes64 ws ++ tail).length = cap := by
      rw [List.length_append, bytes64_length]; exact htot
    have hreg : (LkTwoZoneExtInv rt Hw LkPersistMap.empty (ext0.insert raw cap) ⋆
        region raw cap ⋆ F) m1 := by
      have h1 := bytes_to_region_sep (A := LkTwoZoneExtInv rt Hw LkPersistMap.empty
        (ext0.insert raw cap)) (B := F) hbsLen (by fperm hm1)
      fperm h1
    apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
    refine lkTwoZoneExt_free_buf hraw0 hcapPos (AllocMap.insert_self ext0 raw cap)
      (by rwa [allocMap_er_ins_d hnone]) hreg fun m2 hm2 => ?_
    rw [allocMap_er_ins_d hnone] at hm2
    exact hQ Hw m2 h01w (by simpa [rcAddList] using hStw) hm2
  · have hpos : 0 < k.toNat := Nat.pos_of_ne_zero fun h => hk0 (BitVec.eq_of_toNat_eq h)
    have hugt : (0#64 : BitVec 64).ult k = true := by unfold BitVec.ult; exact decide_eq_true hpos
    have hsub : (k - 1#64).toNat = k.toNat - 1 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
        show (1#64 : BitVec 64).toNat = 1 from rfl]
    have hkm1 : (k - 1#64).toNat < ws.length := by omega
    have hsp := bytes64_split_word (k := (k - 1#64).toNat) hkm1 (by omega)
      (by fperm hm1 : (bytes raw (bytes64 ws ++ tail) ⋆ _) m1)
    fsimp [wpU2b]; refine jnz_t2b hugt ?_
    have hld : loadVal m1 i64 (raw + (k - 1#64) * (8 : BitVec 64)) =
        some (ws[(k - 1#64).toNat]'hkm1) := by
      rw [bv64_mul8_2b (k - 1#64) (by omega)]; exact loadVal_cell64 (by fperm hsp)
    refine ⟨ws[(k - 1#64).toNat]'hkm1, hld, ?_⟩
    have htkEq : ws.take k.toNat = ws.take (k - 1#64).toNat ++ [ws[(k - 1#64).toNat]'hkm1] := by
      rw [show k.toNat = (k - 1#64).toNat + 1 by omega, List.take_add_one,
        List.getElem?_eq_getElem hkm1]; rfl
    have hStDec : LkAlgHeapInvLe M Hw (rcAdd1 (rcAddList R0 (ws.take (k - 1#64).toNat))
        (ws[(k - 1#64).toNat]'hkm1)) := by
      rwa [htkEq, rcAddList_snoc] at hStw
    apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
    refine lkAlgLe_dec hFrB hStDec (by fperm hm1) fun _ Hw' m2 hle' _ hSt' hm2 => ?_
    exact ih (k - 1#64, Hw') m2 (by dsimp only; omega)
      ⟨by omega, step_trans2b hSt0 (rcAddList_ge_base R0 _) h01w hle', hSt'⟩
      (by rw [sep_emp]; fperm hm2)

public section

/-- Pure memory-safety exact-RC spec of `lk_level_list_instantiate` over `LkTwoZoneExtInv` +
`LkAlgHeapInvLe`: preserves `LkHeapLeOn (HeapReach H (rcSupp R)) H H'` and exact `LkRcInv`
unconditionally (including OOM and length-guard failure!), returning `0#64` or a fresh
`DepthBounded` `LiveLevelsIn H' r us'` owned in `rcAdd1 R r`! -/
@[expose] def lkLevelListInstantiateLeSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, us0p, psp, vsp, ()) m Q _ =>
    ∃ (M : Nat) (H : LkHeapMap) (R : BitVec 64 → Nat) (ext : AllocMap) (F : Mem 64 → Prop)
      (lus0 : List LkLevel) (lps : List LkName) (lvs : List LkLevel),
      LkExtFramed ext F ∧ LkAlgHeapInvLe M H R ∧
      LiveLevelsIn H us0p lus0 ∧ (∀ u ∈ lus0, LkLvlOk u) ∧ HeapReach H (rcSupp R) us0p ∧
      LiveLpsIn H psp lps ∧ HeapReach H (rcSupp R) psp ∧
      LiveLevelsIn H vsp lvs ∧ (∀ v ∈ lvs, LkLvlOk v) ∧ HeapReach H (rcSupp R) vsp ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
        (r ≠ 0#64 → ∃ us', LiveLevelsIn H' r us' ∧ ∀ u ∈ us', LkLvlOk u) → Q (r, ()) m'

theorem lkLevelListInstantiateLeSpec_mono : SpecMono lkLevelListInstantiateLeSpec := by
  rintro ⟨rt, pool, us0p, psp, vsp, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨M, H, R, ext, F, lus0, lps, lvs, hFr, hSt, hus0, huDb, hRus0, hps, hRps, hvs, hvDb, hRvs,
      hm, hQ⟩ himp
  exact ⟨M, H, R, ext, F, lus0, lps, lvs, hFr, hSt, hus0, huDb, hRus0, hps, hRps, hvs, hvDb, hRvs,
    hm, fun r H' m' hle hSt' hm' hr => himp _ _ (hQ r H' m' hle hSt' hm' hr)⟩

theorem lkLevelListInstantiateLeSpec_xfree : lkLevelListInstantiateLeSpec.XFree := by xfree

theorem lk_level_list_instantiate_le_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hCons : Γ.Has "lk_list_cons" lkListConsExtSpec)
    (hInst : Γ.Has "lk_level_instantiate" lkLevelInstantiateLeSpec) :
    ∀ xs m Q X, lkLevelListInstantiateLeSpec xs m Q X →
      Func.wp Γ lk_level_list_instantiate.body xs m Q X := by
  dsimp [lk_level_list_instantiate]
  rintro ⟨rt, pool, us0p, psp, vsp, ⟨⟩⟩ m0 Q X
    ⟨M, H0, R0, ext0, F, lus0, lps, lvs, hFr0, hSt0, hus0, huDb, hRus0, hps0, hRps0,
      hvs0, hvDb, hRvs0, hm0, hQ0⟩
  unfold Func.wp lk_level_list_instantiate_body
  have husNe0 : us0p ≠ 0#64 := liveLevelsIn_ne0 hus0
  refine wp_join_state0 (α := Unit) (fun _ m' => m' = m0)
    (fun _ _ _ hm' => by
      subst hm'; dsimp only [Blocks.get]
      apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
      refine lkAlgLe_inc hSt0 (liveLevelsIn_liveObjAt2b hus0) hm0 fun m1 hle1 hSt1 hm1 => ?_
      exact hQ0 us0p (H0.incAtN us0p 1) m1 hle1.to_on (by rw [ite_eq_right husNe0]; exact hSt1) hm1
        fun _ => ⟨lus0,
          liveLevelsIn_mono_on hle1.to_on (fun _ _ _ _ => trivial) trivial hus0, huDb⟩)
    fun Jsc hJsc => ?_
  fsimp [wpU2b]
  cases lus0 with
  | nil =>
    have h1 : us0p = 1#64 := hus0; subst h1
    exact ⟨fun _ => hJsc () m0 rfl, fun h => absurd h (by decide)⟩
  | cons u0 uRest =>
    have handU : (us0p &&& 1#64) = 0#64 := by
      rcases hus0 with ⟨_, _, hc, _, _⟩; exact (isTaggedScalar_false_iff_and1_eq us0p).mp hc.2.1
    refine ⟨fun h => absurd handU h, fun _ => ?_⟩
    cases lps with
    | nil =>
      have h1 : psp = 1#64 := hps0; subst h1
      exact ⟨fun _ => hJsc () m0 rfl, fun h => absurd h (by decide)⟩
    | cons p0 pRest =>
      have handP : (psp &&& 1#64) = 0#64 := by
        rcases hps0 with ⟨_, _, hc, _, _⟩; exact (isTaggedScalar_false_iff_and1_eq psp).mp hc.2.1
      refine ⟨fun h => absurd handP h, fun _ => ?_⟩
      cases lvs with
      | nil =>
        have h1 : vsp = 1#64 := hvs0; subst h1
        exact ⟨fun _ => hJsc () m0 rfl, fun h => absurd h (by decide)⟩
      | cons v0 vRest =>
        have handV : (vsp &&& 1#64) = 0#64 := by
          rcases hvs0 with ⟨_, _, hc, _, _⟩; exact (isTaggedScalar_false_iff_and1_eq vsp).mp hc.2.1
        refine ⟨fun h => absurd handV h, fun _ => ?_⟩
        let lusA := u0 :: uRest
        let lpsA := p0 :: pRest
        let lvsA := v0 :: vRest
        refine wp_while_record (ts := [i64, i64])
          (α := BitVec 64 × BitVec 64 × List LkLevel)
          (fun st => (st.1, st.2.1, ())) (fun st => st.2.2.length)
          (fun st => LiveLevelsIn H0 st.2.1 st.2.2 ∧
            st.1.toNat + st.2.2.length = lusA.length ∧ st.1.toNat ≤ 0x0FFFFFFF)
          (fun _ => Eq m0) emp
          (fun _L hL => hL (0#64, us0p, lusA) m0 ⟨hus0, by dsimp; simp, by dsimp; decide⟩
            (by rw [sep_emp]))
          fun _L ⟨len, cur, rem⟩ m1 ⟨hrem, hsum, hle⟩ hm1 ih1 => ?_
        rw [sep_emp] at hm1; subst hm1; dsimp only [Blocks.get] at hrem hsum hle ⊢
        cases rem with
        | cons hd tl =>
          rcases hrem with ⟨hp, tp, hcC, _, htl⟩
          have handC : (cur &&& 1#64) = 0#64 := (isTaggedScalar_false_iff_and1_eq cur).mp hcC.2.1
          fsimp [wpU2b]; refine jnz_p2b handC ?_
          by_cases hbig : 0x0FFFFFFF ≤ len.toNat
          · have huge : (0x0FFFFFFF#64 : BitVec 64).ule len = true := by
              unfold BitVec.ule; exact decide_eq_true hbig
            clear ih1; exact jnz_t2b huge (hQ0 0#64 H0 m0 (LkHeapLeOn.refl _ H0)
              (by rw [ite_eq_left rfl]; exact hSt0) hm0 fun h => absurd rfl h)
          · have huge : (0x0FFFFFFF#64 : BitVec 64).ule len = false := by
              unfold BitVec.ule; exact decide_eq_false hbig
            refine jnz_f2b huge ?_
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
            refine tz_ctor_get_ok_le hSt0 hcC (idx := 1#32) (by simp) hm0 ?_
            dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
            have hl1 : (len + 1#64).toNat = len.toNat + 1 := by
              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            exact ih1 (len + 1#64, tp, tl) m0 (by simp)
              ⟨htl, by dsimp only; simp at hsum; rw [hl1]; omega, by dsimp only; rw [hl1]; omega⟩
              (by rw [sep_emp])
        | nil =>
          have h1 : cur = 1#64 := hrem; subst h1
          have hlenEq : len.toNat = lusA.length := by simp at hsum; exact hsum
          clear ih1; fsimp [wpU2b]; refine jnz_np2b (by decide) ?_
          apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val]
          refine lkTwoZoneExt_malloc_buf hm0 fun raw m1 hresM => ?_
          rcases hresM with ⟨rfl, hm1⟩ |
              ⟨cap, hraw0, _, hszLe, _, hcap16, _, hrawFit, hrawNone, _, hm1⟩
          · fsimp [wpU2b]
            exact jnz_p2b rfl (hQ0 0#64 H0 m1 (LkHeapLeOn.refl _ H0)
              (by rw [ite_eq_left rfl]; exact hSt0) hm1 fun h => absurd rfl h)
          · have hcapGe : 8 * lusA.length ≤ cap := by
              rw [← hlenEq]
              have hsh : (BitVec.ofNat 64 (8 * len.toNat)).toNat = 8 * len.toNat := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              simpa [hsh] using hszLe
            have hcapPos : 0 < cap := by omega
            have hcapLt : cap < 2 ^ 64 := by omega
            obtain ⟨bs1, hbs1Len, hm1r⟩ := region_sep_unpack (by fperm hm1 :
              (region raw cap ⋆ _) m1)
            fsimp [wpU2b]; refine jnz_np2b hraw0 ?_
            refine wp_while_record (ts := [i64, i64, i32])
              (α := BitVec 64 × BitVec 64 × BitVec 32 × List (BitVec 64 × LkLevel) ×
                List LkLevel × LkHeapMap × List UInt8)
              (fun st => (st.1, st.2.1, st.2.2.1, ())) (fun st => st.2.2.2.2.1.length)
              (fun ⟨cur2, i, ch, filled, rem2, Hw, tail2⟩ =>
                LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 Hw ∧
                LkAlgHeapInvLe M Hw (rcAddList R0 (filled.map Prod.fst)) ∧
                filled.length = i.toNat ∧ i.toNat ≤ lusA.length ∧
                filled.length + rem2.length = lusA.length ∧
                LiveLevelsIn Hw cur2 rem2 ∧ (∀ u ∈ rem2, LkLvlOk u) ∧
                HeapReach H0 (rcSupp R0) cur2 ∧
                (∀ e ∈ filled, LiveLevelIn Hw e.1 e.2 ∧ LkLvlOk e.2) ∧
                8 * filled.length + tail2.length = cap)
              (fun ⟨_, _, _, filled, _, Hw, tail2⟩ =>
                LkTwoZoneExtInv rt Hw LkPersistMap.empty (ext0.insert raw cap) ⋆
                  bytes raw (bytes64 (filled.map Prod.fst) ++ tail2) ⋆ F) emp
              (fun _L2 hL2 => hL2 (us0p, 0#64, 0#32, [], lusA, H0, bs1) m1
                ⟨LkHeapLeOn.refl _ H0, by simpa [rcAddList] using hSt0, rfl, Nat.zero_le _,
                 by simp, hus0, huDb, hRus0, (fun _ h => by cases h), by simp [hbs1Len]⟩
                (by rw [sep_emp]; dsimp only [List.map_nil, bytes64, List.nil_append]; fperm hm1r))
              fun _L2 ⟨cur2, i, ch, filled, rem2, Hw, tail2⟩ m2
                ⟨h01w, hStw, hflen, hile, hsum2, hrem2, hremDb, hRcur2, hfReal, htot2⟩ hm2 ih2 => ?_
            rw [sep_emp] at hm2; dsimp only [Blocks.get]
            cases rem2 with
            | cons hd tl =>
              have hiLt : i.toNat < len.toNat := by simp at hsum2; omega
              have hult : i.ult len = true := by unfold BitVec.ult; exact decide_eq_true hiLt
              rcases hrem2 with ⟨orig, tp2, hcC2, horigR, htl2⟩
              have hRorig : HeapReach H0 (rcSupp R0) orig :=
                reach_child_back2b hSt0 h01w hRcur2 hcC2 List.mem_cons_self
              have hRtp2 : HeapReach H0 (rcSupp R0) tp2 :=
                reach_child_back2b hSt0 h01w hRcur2 hcC2
                  (List.mem_cons_of_mem orig List.mem_cons_self)
              fsimp [wpU2b]; refine jnz_t2b hult ?_
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
              refine tz_ctor_get_ok_le hStw hcC2 (idx := 0#32) (by simp) (by fperm hm2) ?_
              dsimp only [List.getElem_cons_zero]
              have hFrB : LkExtFramed (ext0.insert raw cap)
                  (bytes raw (bytes64 (filled.map Prod.fst) ++ tail2) ⋆ F) :=
                extFramed_ins_bytes2b hFr0 (by
                  rw [List.length_append, bytes64_length, List.length_map]; omega)
              have hRgeW := rcAddList_ge_base R0 (filled.map Prod.fst)
              apply wp_call_of_spec; apply hInst
              dsimp only [vals, Arg.val, lkLevelInstantiateLeSpec]
              refine ⟨M, Hw, rcAddList R0 (filled.map Prod.fst), ext0.insert raw cap,
                bytes raw (bytes64 (filled.map Prod.fst) ++ tail2) ⋆ F, hd, lpsA, lvsA,
                hFrB, hStw, horigR, hremDb hd List.mem_cons_self,
                reach_step2b hSt0 hRgeW h01w hRorig,
                liveLpsIn_mono_on h01w (heapClosed_reach H0 _) hRps0 hps0,
                reach_step2b hSt0 hRgeW h01w hRps0,
                liveLevelsIn_mono_on h01w (heapClosed_reach H0 _) hRvs0 hvs0, hvDb,
                reach_step2b hSt0 hRgeW h01w hRvs0, by fperm hm2,
                fun nu H1 m3 hle1 hSt1 hm3 hnu => ?_⟩
              have h01_1 := step_trans2b hSt0 hRgeW h01w hle1
              fsimp [wpU2b]; by_cases hnu0 : nu = 0#64
              · clear ih2; rw [hnu0, ite_eq_left rfl] at hSt1
                refine jnz_p2b hnu0 (msLList_dec_up_wp (ws := filled.map Prod.fst) (tail := tail2)
                  hDec hSt0 hFr0 h01_1 hSt1 (by rw [List.length_map, hflen])
                  (by rw [List.length_map]; omega)
                  (by rw [List.length_map]; exact htot2) hcapPos hcapLt (by fperm hm3)
                  fun H2 m4 h01_2 hSt2 hm4 => by
                    have hbsLen : (bytes64 (filled.map Prod.fst) ++ tail2).length = cap := by
                      rw [List.length_append, bytes64_length, List.length_map]; exact htot2
                    have hreg : (LkTwoZoneExtInv rt H2 LkPersistMap.empty (ext0.insert raw cap) ⋆
                        region raw cap ⋆ F) m4 := by
                      have h1 := bytes_to_region_sep (A := LkTwoZoneExtInv rt H2 LkPersistMap.empty
                        (ext0.insert raw cap)) (B := F) hbsLen (by fperm hm4)
                      fperm h1
                    apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
                    refine lkTwoZoneExt_free_buf hraw0 hcapPos (AllocMap.insert_self ext0 raw cap)
                      (by rwa [allocMap_er_ins_d hrawNone]) hreg fun m5 hm5 => ?_
                    rw [allocMap_er_ins_d hrawNone] at hm5
                    exact hQ0 0#64 H2 m5 h01_2 (by rw [ite_eq_left rfl]; exact hSt2) hm5
                      fun h => absurd rfl h)
              · rw [ite_eq_right hnu0] at hSt1
                obtain ⟨nuL, hnuR, hnuDb⟩ := hnu hnu0
                refine jnz_np2b hnu0 ?_
                refine wp_join_state1 (t := i32) (α := BitVec 32) id (fun _ m' => m' = m3)
                  (fun _ ch' m3' hmEq => by
                    subst hmEq
                    obtain ⟨_, hsp⟩ := bytes_u64_push_split (stk := raw)
                      (xs := filled.map Prod.fst) (tail := tail2)
                      (F := LkTwoZoneExtInv rt H1 LkPersistMap.empty (ext0.insert raw cap) ⋆ F)
                      (by omega) (by rw [List.length_map]; omega) (by fperm hm3)
                    fsimp [wpU2b]
                    rw [bv64_mul8_2b i (by omega), ← hflen, ← List.length_map Prod.fst]
                    obtain ⟨hok, hm4⟩ := store_cell64 nu (by fperm hsp : (cell64 _ _ ⋆ _) m3')
                    refine ⟨hok, ?_⟩
                    let m4v := storeMem m3' i64
                      (raw + BitVec.ofNat 64 (8 * (filled.map Prod.fst).length)) nu
                    have hm4' : (LkTwoZoneExtInv rt H1 LkPersistMap.empty (ext0.insert raw cap) ⋆
                        bytes raw (bytes64 ((filled ++ [(nu, nuL)]).map Prod.fst) ++ tail2.drop 8) ⋆
                        F) m4v := by
                      have h := bytes_u64_push_merge (stk := raw) (x := nu)
                        (xs := filled.map Prod.fst) (tail' := tail2.drop 8)
                        (F := LkTwoZoneExtInv rt H1 LkPersistMap.empty (ext0.insert raw cap) ⋆ F)
                        (by rw [List.length_map, List.length_drop]; omega) (by fperm hm4)
                      simpa [List.map_append] using (by fperm h :
                        (LkTwoZoneExtInv rt H1 LkPersistMap.empty (ext0.insert raw cap) ⋆
                          bytes raw (bytes64 (filled.map Prod.fst ++ [nu]) ++ tail2.drop 8) ⋆
                            F) m4v)
                    have hStN : LkAlgHeapInvLe M H1
                        (rcAddList R0 ((filled ++ [(nu, nuL)]).map Prod.fst)) := by
                      rwa [List.map_append, List.map_singleton, rcAddList_snoc]
                    have hcC2' : LkTwoZoneCtor H1 LkPersistMap.empty cur2 1 [orig, tp2] [] := by
                      rcases hcC2 with ⟨h0, hns, ⟨o, ho, ht, hot, hp⟩ | ⟨_, hp, _⟩⟩
                      · obtain ⟨o', ho', hpe', ht', hot', _⟩ := hle1 cur2 o
                          (reach_step2b hSt0 hRgeW h01w hRcur2) ho
                        exact ⟨h0, hns, Or.inl ⟨o', ho', by rw [ht']; exact ht,
                          by rw [hot']; exact hot, hpe'.trans hp⟩⟩
                      · cases hp
                    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                    refine tz_ctor_get_ok_le hStN hcC2' (idx := 1#32) (by simp) (by fperm hm4') ?_
                    dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
                    have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    exact ih2 (tp2, i + 1#64, ch', filled ++ [(nu, nuL)], tl, H1, tail2.drop 8) _
                      (by simp)
                      ⟨h01_1, hStN, by simp [hflen, hi1], by rw [hi1]; omega,
                       by simp at hsum2 ⊢; omega,
                       liveLevelsIn_mono_on hle1 (heapClosed_reach Hw _)
                         (reach_step2b hSt0 hRgeW h01w hRtp2) htl2,
                       fun u hu => hremDb u (List.mem_cons_of_mem hd hu), hRtp2,
                       fun e he => by
                         rcases List.mem_append.mp he with h1 | h2
                         · obtain ⟨heR, heDb⟩ := hfReal e h1
                           have hRe : HeapReach Hw (rcSupp (rcAddList R0 (filled.map Prod.fst)))
                               e.1 := TwoZoneReach.root (by
                             unfold rcSupp; rw [rcAddList_eval]
                             have hmem : e.1 ∈ filled.map Prod.fst := List.mem_map_of_mem h1
                             have := List.count_pos_iff.mpr hmem; omega)
                           exact ⟨liveLevelIn_mono_on hle1 (heapClosed_reach Hw _) hRe heR, heDb⟩
                         · simp at h2; subst h2; exact ⟨hnuR, hnuDb⟩,
                       by simp [List.length_drop]; omega⟩
                      (by rw [sep_emp]; exact hm4'))
                  fun Jch hJch => by
                    fsimp [wpU2b]; by_cases hne : nu = orig
                    · exact ⟨fun h => absurd hne h, fun _ => hJch ch m3 rfl⟩
                    · exact ⟨fun _ => hJch 1#32 m3 rfl, fun h => absurd h hne⟩
            | nil =>
              have hfi : filled.length = lusA.length := by simp at hsum2; exact hsum2
              have hult : i.ult len = false := by
                unfold BitVec.ult; exact decide_eq_false (by omega)
              clear ih2; fsimp [wpU2b]; refine jnz_f2b hult ?_
              by_cases hchZ : ch = 0#32
              · refine jnz_p2b hchZ (msLList_dec_up_wp (ws := filled.map Prod.fst) (tail := tail2)
                  hDec hSt0 hFr0 h01w hStw (by rw [List.length_map, hfi, hlenEq])
                  (by rw [List.length_map]; omega) (by rw [List.length_map]; exact htot2)
                  hcapPos hcapLt hm2 fun H1 m3 h01_1 hSt1 hm3 => by
                    have hbsLen : (bytes64 (filled.map Prod.fst) ++ tail2).length = cap := by
                      rw [List.length_append, bytes64_length, List.length_map]; exact htot2
                    have hreg : (LkTwoZoneExtInv rt H1 LkPersistMap.empty (ext0.insert raw cap) ⋆
                        region raw cap ⋆ F) m3 := by
                      have h1 := bytes_to_region_sep (A := LkTwoZoneExtInv rt H1 LkPersistMap.empty
                        (ext0.insert raw cap)) (B := F) hbsLen (by fperm hm3)
                      fperm h1
                    apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
                    refine lkTwoZoneExt_free_buf hraw0 hcapPos (AllocMap.insert_self ext0 raw cap)
                      (by rwa [allocMap_er_ins_d hrawNone]) hreg fun m4 hm4 => ?_
                    rw [allocMap_er_ins_d hrawNone] at hm4
                    have hus1 : LiveLevelsIn H1 us0p lusA :=
                      liveLevelsIn_mono_on h01_1 (heapClosed_reach H0 _) hRus0 hus0
                    apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
                    refine lkAlgLe_inc hSt1 (liveLevelsIn_liveObjAt2b hus1) hm4
                      fun m5 hle2 hSt2 hm5 =>
                      hQ0 us0p (H1.incAtN us0p 1) m5 (h01_1.trans hle2.to_on)
                        (by rw [ite_eq_right husNe0]; exact hSt2) hm5
                        fun _ => ⟨lusA,
                          liveLevelsIn_mono_on hle2.to_on (fun _ _ _ _ => trivial) trivial hus1,
                          huDb⟩)
              · refine jnz_np2b hchZ ?_
                have hStInit3 : LkAlgHeapInvLe M Hw (rcAdd1 (rcAddList R0 (filled.map Prod.fst))
                    1#64) := lkAlgLe_add_scalar (Or.inr (by decide)) hStw
                refine wp_while_record (ts := [i64, i64])
                  (α := BitVec 64 × BitVec 64 × List (BitVec 64 × LkLevel) × List LkLevel ×
                    LkHeapMap × List UInt8)
                  (fun st => (st.1, st.2.1, ())) (fun st => st.2.2.1.length)
                  (fun ⟨remLen, acc, pref, built, H3, tail3⟩ =>
                    LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H3 ∧
                    LkAlgHeapInvLe M H3 (rcAdd1 (rcAddList R0 (pref.map Prod.fst)) acc) ∧
                    pref.length = remLen.toNat ∧ pref.length ≤ 0x0FFFFFFF ∧
                    (∀ e ∈ pref, LiveLevelIn H3 e.1 e.2 ∧ LkLvlOk e.2) ∧
                    LiveLevelsIn H3 acc built ∧ (∀ u ∈ built, LkLvlOk u) ∧
                    8 * pref.length + tail3.length = cap)
                  (fun ⟨_, _, pref, _, H3, tail3⟩ =>
                    LkTwoZoneExtInv rt H3 LkPersistMap.empty (ext0.insert raw cap) ⋆
                      bytes raw (bytes64 (pref.map Prod.fst) ++ tail3) ⋆ F) emp
                  (fun _L3 hL3 => hL3 (len, 1#64, filled, [], Hw, tail2) m2
                    ⟨h01w, hStInit3, by omega, by omega, hfReal, rfl, (fun _ h => by cases h),
                     htot2⟩ (by rw [sep_emp]; exact hm2))
                  fun _L3 ⟨remLen, acc, pref, built, H3, tail3⟩ m3
                    ⟨h01_3, hSt3, hplen, hple, hpReal, hacc, haccDb, htot3⟩ hm3 ih3 => ?_
                rw [sep_emp] at hm3; dsimp only [Blocks.get]
                by_cases hremZ : remLen = 0#64
                · subst hremZ; have hpNil := List.eq_nil_of_length_eq_zero hplen; subst hpNil
                  clear ih3; fsimp [wpU2b]; refine jnz_f2b (by decide) ?_
                  have hbsLen : (bytes64 ([] : List (BitVec 64)) ++ tail3).length = cap := by
                    simpa [bytes64] using htot3
                  have hreg : (LkTwoZoneExtInv rt H3 LkPersistMap.empty (ext0.insert raw cap) ⋆
                      region raw cap ⋆ F) m3 := by
                    have hm3' : (LkTwoZoneExtInv rt H3 LkPersistMap.empty (ext0.insert raw cap) ⋆
                        bytes raw (bytes64 ([] : List (BitVec 64)) ++ tail3) ⋆ F) m3 := by
                      dsimp only [List.map_nil] at hm3; fperm hm3
                    have h1 := bytes_to_region_sep (A := LkTwoZoneExtInv rt H3 LkPersistMap.empty
                      (ext0.insert raw cap)) (B := F) hbsLen (by fperm hm3')
                    fperm h1
                  apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
                  refine lkTwoZoneExt_free_buf hraw0 hcapPos (AllocMap.insert_self ext0 raw cap)
                    (by rwa [allocMap_er_ins_d hrawNone]) hreg fun m4 hm4 => ?_
                  rw [allocMap_er_ins_d hrawNone] at hm4
                  have haccNe0 : acc ≠ 0#64 := liveLevelsIn_ne0 hacc
                  exact hQ0 acc H3 m4 h01_3
                    (by rw [ite_eq_right haccNe0]; simpa [rcAddList] using hSt3) hm4
                    fun _ => ⟨built, hacc, haccDb⟩
                · have hpos : 0 < remLen.toNat :=
                    Nat.pos_of_ne_zero fun h => hremZ (BitVec.eq_of_toNat_eq h)
                  have hugt : (0#64 : BitVec 64).ult remLen = true := by
                    unfold BitVec.ult; exact decide_eq_true hpos
                  obtain ⟨pInit, ⟨nup, uLast⟩, rfl⟩ :=
                    list_snoc2b (xs := pref) (fun h => by simp [h] at hplen; omega)
                  have hsub : (remLen - 1#64).toNat = pInit.length := by
                    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
                      show (1#64 : BitVec 64).toNat = 1 from rfl]; simp at hplen; omega
                  have hidx : (remLen - 1#64).toNat <
                      ((pInit ++ [(nup, uLast)]).map Prod.fst).length :=
                    by simp [hsub]
                  have hsp := bytes64_split_word (tail := tail3) (k := (remLen - 1#64).toNat) hidx
                    (by simp at htot3 ⊢; omega)
                    (by fperm hm3 : (bytes raw _ ⋆ _) m3)
                  have hget : ((pInit ++ [(nup, uLast)]).map Prod.fst)[(remLen - 1#64).toNat]'hidx =
                      nup := by simp [List.map_append, hsub]
                  rw [hget] at hsp
                  fsimp [wpU2b]; refine jnz_t2b hugt ?_
                  have hld : loadVal m3 i64 (raw + (remLen - 1#64) * (8 : BitVec 64)) =
                      some nup := by
                    rw [bv64_mul8_2b (remLen - 1#64) (by rw [hsub]; simp at hple; omega)]
                    exact loadVal_cell64 (by fperm hsp)
                  refine ⟨nup, hld, ?_⟩
                  have hFrB3 : LkExtFramed (ext0.insert raw cap)
                      (bytes raw (bytes64 ((pInit ++ [(nup, uLast)]).map Prod.fst) ++ tail3) ⋆ F) :=
                    extFramed_ins_bytes2b hFr0 (by
                      rw [List.length_append, bytes64_length, List.length_map]
                      exact htot3 ▸ hcapPos)
                  have hStCons : LkAlgHeapInvLe M H3
                      (rcAdd1 (rcAdd1 (rcAddList R0 (pInit.map Prod.fst)) nup) acc) := by
                    have hEq : rcAdd1 (rcAddList R0 ((pInit ++ [(nup, uLast)]).map Prod.fst)) acc =
                        rcAdd1 (rcAdd1 (rcAddList R0 (pInit.map Prod.fst)) nup) acc := by
                      rw [List.map_append, List.map_singleton, rcAddList_snoc]
                    rwa [hEq] at hSt3
                  obtain ⟨hnuR, hnuDb⟩ :=
                    hpReal (nup, uLast) (List.mem_append_right _ List.mem_cons_self)
                  apply wp_call_of_spec; apply hCons; dsimp only [vals, Arg.val]
                  refine lkAlgLe_list_cons_lvls hFrB3 hStCons hnuR hacc (by fperm hm3)
                    fun node H4 m4 hle4 hSt4 hm4 hnode => ?_
                  have h01_4 := step_trans2b hSt0 (rcAddList_ge_base R0 _) h01_3 hle4
                  have hBytesPop : bytes64 ((pInit ++ [(nup, uLast)]).map Prod.fst) ++ tail3 =
                      bytes64 (pInit.map Prod.fst) ++ (bytes64 [nup] ++ tail3) := by
                    rw [List.map_append, List.map_singleton, bytes64_append, List.append_assoc]
                  have htot4 : 8 * pInit.length + (bytes64 [nup] ++ tail3).length = cap := by
                    rw [List.length_append, bytes64_length]; simp at htot3 ⊢; omega
                  fsimp [wpU2b]; by_cases hn0 : node = 0#64
                  · clear ih3; rw [hn0, ite_eq_left rfl] at hSt4; rw [hBytesPop] at hm4
                    refine jnz_p2b hn0 (msLList_dec_down_wp (ws := pInit.map Prod.fst)
                      (tail := bytes64 [nup] ++ tail3) hDec hFree hSt0 hFr0 h01_4 hSt4 hraw0
                      hrawNone (by rw [List.length_map]; exact hsub)
                      (by rw [List.length_map]; simp at hple; omega)
                      (by rw [List.length_map]; exact htot4) hcapPos hcapLt (by fperm hm4)
                      fun H5 m5 h01_5 hSt5 hm5 =>
                        hQ0 0#64 H5 m5 h01_5 (by rw [ite_eq_left rfl]; exact hSt5) hm5
                          fun h => absurd rfl h)
                  · rw [ite_eq_right hn0] at hSt4; obtain ⟨hle4', hnodeR⟩ := hnode hn0
                    rw [hBytesPop] at hm4
                    refine jnz_np2b hn0 (ih3 (remLen - 1#64, node, pInit, uLast :: built, H4,
                      bytes64 [nup] ++ tail3) m4 (by simp)
                      ⟨h01_4, hSt4, hsub.symm, by simp at hple; omega,
                       fun e he => by
                         obtain ⟨heR, heDb⟩ := hpReal e (List.mem_append_left _ he)
                         exact ⟨liveLevelIn_mono hle4' heR, heDb⟩,
                       hnodeR,
                       fun u hu => by
                         rcases List.mem_cons.mp hu with rfl | h
                         · exact hnuDb
                         · exact haccDb u h,
                       htot4⟩ (by rw [sep_emp]; fperm hm4))

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 lkLevelListInstantiateLeSpec
#assert_std3 lkLevelListInstantiateLeSpec_mono
#assert_std3 lkLevelListInstantiateLeSpec_xfree
#assert_std3 lk_level_list_instantiate_le_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLInstList
