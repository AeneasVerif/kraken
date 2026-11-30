/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
public import LeanQbe.T.Examples.Vibesat.Proof.XorGaussSpec
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.C0StepTactics
import LeanQbe.T.Logic.C0HeadStepTactics
import LeanQbe.T.Logic.ProofKitTactics
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Examples.Kissat.Proof.Arena.Spec
import LeanQbe.T.Examples.Kissat.Proof.Clause.Spec
import LeanQbe.T.Examples.Kissat.Proof.Watch.Spec
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics1
import LeanQbe.T.Examples.Kissat.Proof.Spec.Arena
import LeanQbe.T.Examples.Kissat.Proof.Spec.Arena1
import LeanQbe.T.Examples.Kissat.Proof.Spec.WitnessInv
import LeanQbe.T.Examples.Kissat.Proof.Spec.Contracts
import LeanQbe.T.Examples.Vibesat.Proof.XorF2
import LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp0
import LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp1
import LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp3

/-!
# Canonical WP Proof for `vg_check_deriv_steps` (`XorGaussWp4`)

Completes Phase-3 strictly read-only host `VXG1` derivation-step verification
(`vg_check_deriv_steps_wp` matching `vgCheckDerivStepsSpec`), decomposing the
check-zero loop, output-var clear loop, source-toggling loop, and outer step loop.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp4

open Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Vibesat.Ref
open LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
open LeanQbe.T.Examples.Vibesat.Proof.XorGaussSpec
open LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp0
open LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp3

local macro "mkOp" c:term:arg args:term:arg : term =>
  `({ sig := _, code := $c, args := $args })

private theorem xorMrkSum_fold_shift (mrk : List (BitVec 8)) (α : Nat → Bool)
    (xs : List Nat) (b : Bool) :
    xs.foldl (fun acc v => if mrk[v]?.getD 0#8 = 1#8 then acc != α v else acc) b =
      (b != xs.foldl (fun acc v => if mrk[v]?.getD 0#8 = 1#8 then acc != α v else acc) false) := by
  induction xs generalizing b with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    by_cases h1 : mrk[x]?.getD 0#8 = 1#8
    · simp only [h1, ↓reduceIte, Bool.false_bne]
      rw [ih (b != α x), ih (α x), Bool.bne_assoc]
    · simp only [h1, ↓reduceIte]
      exact ih b

private theorem xorMrkSum_fold_congr {mrk1 mrk2 : List (BitVec 8)} {α : Nat → Bool}
    {xs : List Nat} {b : Bool} (heq : ∀ u ∈ xs, mrk1[u]? = mrk2[u]?) :
    xs.foldl (fun acc u => if mrk1[u]?.getD 0#8 = 1#8 then acc != α u else acc) b =
      xs.foldl (fun acc u => if mrk2[u]?.getD 0#8 = 1#8 then acc != α u else acc) b := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, heq x (by simp)]
    exact ih fun u hu => heq u (by simp [hu])

private theorem xorMrkSum_clear1 (mrk : List (BitVec 8)) (α : Nat → Bool) {mv v : Nat}
    (hv : v < mv) (h1 : mrk[v]?.getD 0#8 = 1#8) :
    xorMrkSum (mrk.set v 0#8) α mv = (xorMrkSum mrk α mv != α v) := by
  have hvlen : v < mrk.length := Classical.byContradiction fun hge => by
    rw [List.getElem?_eq_none_iff.mpr (by omega)] at h1
    cases h1
  have aux : ∀ (xs : List Nat) (b : Bool), xs.Nodup → v ∈ xs →
      xs.foldl (fun acc u => if (mrk.set v 0#8)[u]?.getD 0#8 = 1#8 then acc != α u else acc) b =
        (xs.foldl (fun acc u => if mrk[u]?.getD 0#8 = 1#8 then acc != α u else acc) b != α v) := by
    intro xs b hnd hmem
    induction xs generalizing b with
    | nil => simp at hmem
    | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · simp only [List.foldl_cons, List.getElem?_set_self hvlen, Option.getD_some,
          h1, ↓reduceIte]
        have hcon : ∀ u ∈ xs, (mrk.set v 0#8)[u]? = mrk[u]? := fun u hu =>
          List.getElem?_set_ne fun he => by subst he; exact hnd.1 hu
        have hz_ne1 : ((0#8 : BitVec 8) = 1#8) ↔ False := by decide
        simp only [hz_ne1, ↓reduceIte]
        rw [xorMrkSum_fold_congr hcon, xorMrkSum_fold_shift mrk α xs (b != α v),
          xorMrkSum_fold_shift mrk α xs b]
        cases b <;> cases α v <;>
          cases xs.foldl (fun acc u => if mrk[u]?.getD 0#8 = 1#8 then acc != α u else acc) false <;>
          rfl
      · have hne : x ≠ v := fun he => hnd.1 (he ▸ hmem')
        simp only [List.foldl_cons, List.getElem?_set_ne hne.symm]
        exact ih _ hnd.2 hmem'
  exact aux (List.range mv) false List.nodup_range (List.mem_range.mpr hv)

private theorem toBytes4_rdU32At {wmem : List UInt8} {off : Nat} (h : off + 4 ≤ wmem.length) :
    Int.toBytes 4 ((rdU32At wmem off).toNat : Int) = (wmem.drop off).take 4 := by
  have hdrop : (wmem.drop off).take 4 =
      [wmem[off]'(by omega), wmem[off + 1]'(by omega),
       wmem[off + 2]'(by omega), wmem[off + 3]'(by omega)] := by
    rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_zero]
  rw [hdrop]
  have hb (k : Nat) (hk : off + k < wmem.length) :
      rdU8 wmem (off + k) = wmem[off + k]'hk := by
    unfold rdU8; rw [List.getElem?_eq_getElem hk]; rfl
  have hrd : (rdU32At wmem off).toNat =
      (wmem[off]'(by omega)).toNat + 256 * (wmem[off + 1]'(by omega)).toNat +
        65536 * (wmem[off + 2]'(by omega)).toNat +
        16777216 * (wmem[off + 3]'(by omega)).toNat := by
    unfold rdU32At
    have h0 := hb 0 (by omega)
    have h1 := hb 1 (by omega)
    have h2 := hb 2 (by omega)
    have h3 := hb 3 (by omega)
    simp only [Nat.add_zero] at h0
    rw [h0, h1, h2, h3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    have _ := (wmem[off]'(by omega)).toNat_lt
    have _ := (wmem[off + 1]'(by omega)).toNat_lt
    have _ := (wmem[off + 2]'(by omega)).toNat_lt
    have _ := (wmem[off + 3]'(by omega)).toNat_lt
    omega
  rw [hrd]
  simp only [Int.toBytes, Int.take]
  have hb0 : UInt8.ofNat (((wmem[off]'(by omega)).toNat + 256 * (wmem[off + 1]'(by omega)).toNat +
      65536 * (wmem[off + 2]'(by omega)).toNat +
      16777216 * (wmem[off + 3]'(by omega)).toNat : Nat) % 256) = wmem[off] := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
    dsimp only [UInt8.ofNat, UInt8.toNat]; simp only [BitVec.toNat_ofNat]
    have _ := (wmem[off]'(by omega)).toNat_lt; omega
  have hb1 : UInt8.ofNat ((((wmem[off]'(by omega)).toNat + 256 * (wmem[off + 1]'(by omega)).toNat +
      65536 * (wmem[off + 2]'(by omega)).toNat +
      16777216 * (wmem[off + 3]'(by omega)).toNat : Nat) / 256) % 256) = wmem[off + 1] := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
    dsimp only [UInt8.ofNat, UInt8.toNat]; simp only [BitVec.toNat_ofNat]
    have _ := (wmem[off]'(by omega)).toNat_lt
    have _ := (wmem[off + 1]'(by omega)).toNat_lt; omega
  have hb2 : UInt8.ofNat (((((wmem[off]'(by omega)).toNat + 256 * (wmem[off + 1]'(by omega)).toNat +
      65536 * (wmem[off + 2]'(by omega)).toNat +
      16777216 * (wmem[off + 3]'(by omega)).toNat : Nat) / 256) / 256) % 256) = wmem[off + 2] := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
    dsimp only [UInt8.ofNat, UInt8.toNat]; simp only [BitVec.toNat_ofNat]
    have _ := (wmem[off]'(by omega)).toNat_lt
    have _ := (wmem[off + 1]'(by omega)).toNat_lt
    have _ := (wmem[off + 2]'(by omega)).toNat_lt; omega
  have hb3 : UInt8.ofNat ((((((wmem[off]'(by omega)).toNat +
      256 * (wmem[off + 1]'(by omega)).toNat +
      65536 * (wmem[off + 2]'(by omega)).toNat +
      16777216 * (wmem[off + 3]'(by omega)).toNat : Nat) / 256) / 256) / 256) % 256) =
      wmem[off + 3] := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
    dsimp only [UInt8.ofNat, UInt8.toNat]; simp only [BitVec.toNat_ofNat]
    have _ := (wmem[off]'(by omega)).toNat_lt
    have _ := (wmem[off + 1]'(by omega)).toNat_lt
    have _ := (wmem[off + 2]'(by omega)).toNat_lt
    have _ := (wmem[off + 3]'(by omega)).toNat_lt; omega
  refine List.cons.injEq _ _ _ _ |>.mpr ⟨?_, List.cons.injEq _ _ _ _ |>.mpr
    ⟨?_, List.cons.injEq _ _ _ _ |>.mpr ⟨?_, List.cons.injEq _ _ _ _ |>.mpr ⟨?_, rfl⟩⟩⟩⟩
  all_goals simpa [Int.ofNat_eq_natCast] using by assumption

public theorem load_bytes_u32_deriv {base : BitVec 64} {wmem : List UInt8} {off : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hoff : off + 4 ≤ wmem.length) (hcap : wmem.length ≤ 2 ^ 64)
    (hm : (wasmMemBytes base wmem ⋆ R) m) :
    loadVal m i32 (base + BitVec.ofNat 64 off) = some (rdU32At wmem off) := by
  have hs := bytes_split3_deriv (base := base) (bs := wmem) (off := off) (len := 4) hcap hoff
  rw [show wasmMemBytes base wmem = bytes base wmem from rfl, hs] at hm
  have hmid : bytes (base + BitVec.ofNat 64 off) ((wmem.drop off).take 4) =
      Eq ((Int.toBytes 4 ((rdU32At wmem off).toNat : Int)).At (base + BitVec.ofNat 64 off)) := by
    rw [toBytes4_rdU32At hoff]; rfl
  have hm' : (Eq ((Int.toBytes (32 / 8) ((rdU32At wmem off).toNat : Int)).At
      (base + BitVec.ofNat 64 off)) ⋆
      (bytes base (wmem.take off) ⋆
        bytes (base + BitVec.ofNat 64 (off + 4)) (wmem.drop (off + 4)) ⋆ R)) m := by
    rw [← hmid]; exact sep_cast hm (by ac_rfl)
  simpa using loadVal_toBytes_bits (n := 32) (by decide) hm'

private theorem toBytes2_rdU16At {wmem : List UInt8} {off : Nat} (h : off + 2 ≤ wmem.length) :
    Int.toBytes 2 ((rdU16At wmem off).toNat : Int) = (wmem.drop off).take 2 := by
  have hdrop : (wmem.drop off).take 2 = [wmem[off]'(by omega), wmem[off + 1]'(by omega)] := by
    rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_zero]
  rw [hdrop]
  have h0 : rdU8 wmem off = wmem[off]'(by omega) := by
    unfold rdU8; rw [List.getElem?_eq_getElem (by omega)]; rfl
  have h1 : rdU8 wmem (off + 1) = wmem[off + 1]'(by omega) := by
    unfold rdU8; rw [List.getElem?_eq_getElem (by omega)]; rfl
  have hrd : (rdU16At wmem off).toNat =
      (wmem[off]'(by omega)).toNat + 256 * (wmem[off + 1]'(by omega)).toNat := by
    unfold rdU16At; rw [h0, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    have _ := (wmem[off]'(by omega)).toNat_lt
    have _ := (wmem[off + 1]'(by omega)).toNat_lt; omega
  rw [hrd]
  simp only [Int.toBytes, Int.take]
  have hb0 : UInt8.ofNat (((wmem[off]'(by omega)).toNat +
      256 * (wmem[off + 1]'(by omega)).toNat : Nat) % 256) = wmem[off] := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
    dsimp only [UInt8.ofNat, UInt8.toNat]; simp only [BitVec.toNat_ofNat]
    have _ := (wmem[off]'(by omega)).toNat_lt; omega
  have hb1 : UInt8.ofNat ((((wmem[off]'(by omega)).toNat +
      256 * (wmem[off + 1]'(by omega)).toNat : Nat) / 256) % 256) = wmem[off + 1] := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
    dsimp only [UInt8.ofNat, UInt8.toNat]; simp only [BitVec.toNat_ofNat]
    have _ := (wmem[off]'(by omega)).toNat_lt
    have _ := (wmem[off + 1]'(by omega)).toNat_lt; omega
  exact List.cons.injEq _ _ _ _ |>.mpr ⟨hb0, List.cons.injEq _ _ _ _ |>.mpr ⟨hb1, rfl⟩⟩

public theorem load_bytes_u16_deriv {base : BitVec 64} {wmem : List UInt8} {off : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hoff : off + 2 ≤ wmem.length) (hcap : wmem.length ≤ 2 ^ 64)
    (hm : (wasmMemBytes base wmem ⋆ R) m) :
    loadVal m i16 (base + BitVec.ofNat 64 off) = some (BitVec.truncate 16 (rdU16At wmem off)) := by
  have hs := bytes_split3_deriv (base := base) (bs := wmem) (off := off) (len := 2) hcap hoff
  rw [show wasmMemBytes base wmem = bytes base wmem from rfl, hs] at hm
  have hmid : bytes (base + BitVec.ofNat 64 off) ((wmem.drop off).take 2) =
      Eq ((Int.toBytes 2 ((rdU16At wmem off).toNat : Int)).At (base + BitVec.ofNat 64 off)) := by
    rw [toBytes2_rdU16At hoff]; rfl
  have hm' : (Eq ((Int.toBytes (16 / 8) ((rdU16At wmem off).toNat : Int)).At
      (base + BitVec.ofNat 64 off)) ⋆
      (bytes base (wmem.take off) ⋆
        bytes (base + BitVec.ofNat 64 (off + 2)) (wmem.drop (off + 2)) ⋆ R)) m := by
    rw [← hmid]; exact sep_cast hm (by ac_rfl)
  have hld := loadVal_toBytes_bits (n := 16) (by decide) hm'
  simpa using hld

@[expose] public def vgDerivCheckZeroLoopExpr (tqAddr mrkPtr tcnt : Val i64)
    (afterLoop : Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  .group (fun Js_3 =>
    .cons (fun (p : Tup Val [i64]) =>
      .let_ (mkOp (.cmp .ult i64 .bool rfl) (.var p.fst, .var tcnt, ())) fun p_81 =>
      .jnz (.var p_81.fst)
        (.let_ (mkOp (.mul i64) (.var p.fst, .imm 4#64, ())) fun p_82 =>
         .let_ (mkOp (.add i64) (.var tqAddr, .var p_82.fst, ())) fun p_83 =>
         .load i32 (.var p_83.fst) fun ld =>
         .let_ (mkOp (.zext 32 64) (.var ld, ())) fun p_84 =>
         .let_ (mkOp (.add i64) (.var mrkPtr, .var p_84.fst, ())) fun p_85 =>
         .load i8 (.var p_85.fst) fun ld =>
         .let_ (mkOp (.trunc 32 8) (.imm 0#32, ())) fun p_86 =>
         .let_ (mkOp (.zext 8 32) (.var ld, ())) fun p_87 =>
         .let_ (mkOp (.zext 8 32) (.var p_86.fst, ())) fun p_88 =>
         .let_ (mkOp (.cmp .ne i32 .bool rfl) (.var p_87.fst, .var p_88.fst, ())) fun p_89 =>
         .jnz (.var p_89.fst)
           (.call (as := [i64, i64, i64]) (bs := []) "vg_clear_marks"
             (.var mrkPtr, .var tqAddr, .var tcnt, ()) fun (_ : Tup Val []) =>
             .ret (.imm 0#32, ()))
           (.let_ (mkOp (.add i64) (.var p.fst, .imm 1#64, ())) fun p =>
            .jump Js_3.fst (.var p.fst, ())))
        afterLoop) .nil) fun Js => .jump Js.fst (.imm 0#64, ())

public theorem vg_deriv_check_zero_loop_wp {Γ : Env}
    (hSpecs : Γ.Sat xorGaussSpecs)
    {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)} {ext : List (BitVec 64)}
    {s : FullState} {wmem0 wmem : List UInt8}
    {memBase : BitVec 64} {roOff nb tqOff tcnt : Nat}
    {mrkCur : List (BitVec 8)} {R : Mem 64 → Prop} {m : Mem 64}
    {afterLoop : Expr Val Cont [i32]} {Q : Post [i32]} {X : XPost}
    (hInv : FullM6HdrInvW c F0 F_cur ext s)
    (hwlen : wmem.length = wmem0.length)
    (hwlt : wmem0.length < 2 ^ 32)
    (hpres : ∀ i < roOff + nb, wmem[i]? = wmem0[i]?)
    (htqEnd : tqOff + 4 * tcnt ≤ wmem0.length)
    (htqLt : ∀ j < tcnt, (rdU32At wmem (tqOff + 4 * j)).toNat < s.core.cur_vars)
    (hmrkLen : mrkCur.length = c.max_vars)
    (hmrkZeroOut : ∀ v < s.core.cur_vars,
      (∀ j < tcnt, (rdU32At wmem (tqOff + 4 * j)).toNat ≠ v) → mrkCur[v]?.getD 0#8 = 0#8)
    (hmrkTail : ∀ v, s.core.cur_vars ≤ v → v < c.max_vars → mrkCur[v]? = s.core.mrk[v]?)
    (hm : (FullM6HdrMem c ext { s with core := { s.core with mrk := mrkCur } } ⋆
      wasmMemBytes memBase wmem ⋆ R) m)
    (hFail : ∀ wmem' m', wmem'.length = wmem0.length →
      (∀ i < roOff + nb, wmem'[i]? = wmem0[i]?) →
      (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem' ⋆ R) m' →
      Q (0#32, ()) m')
    (hAfter : ∀ (mAfter : Mem 64),
      mrkCur = s.core.mrk →
      (∀ v < s.core.cur_vars, mrkCur[v]?.getD 0#8 = 0#8) →
      (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem ⋆ R) mAfter →
      wp Γ Q X afterLoop mAfter) :
    wp Γ Q X
      (vgDerivCheckZeroLoopExpr (memBase + BitVec.ofNat 64 tqOff) c.pMark
        (BitVec.ofNat 64 tcnt) afterLoop) m := by
  have hcm := hInv.sparseW.1.core_ok.cur_vars_le
  have hmrk0 := hInv.sparseW.1.core_ok.mrk_len
  let St : Type := { ti : Nat // ti ≤ tcnt ∧
    ∀ j < ti, mrkCur[(rdU32At wmem (tqOff + 4 * j)).toNat]?.getD 0#8 = 0#8 }
  unfold vgDerivCheckZeroLoopExpr
  refine wp_while_state1 (α := St) (fun st => BitVec.ofNat 64 st.1)
    (fun st => tcnt - st.1) (fun _ m' => m' = m) ?_ ?_
  · intro J hJ
    t_wp_unfold
    exact hJ ⟨0, Nat.zero_le _, fun _ hj => by omega⟩ m rfl
  · rintro J ⟨ti, htiLe, htiZero⟩ m' hmEq ih
    subst m'
    have htcnt_lt64 : tcnt < 2 ^ 64 := by omega
    have hti_lt64 : ti < 2 ^ 64 := by omega
    t_wp_unfold
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · have hlt : ti < tcnt := by
        simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hti_lt64, Nat.mod_eq_of_lt htcnt_lt64] at hc
        exact hc
      have haddr : (memBase + BitVec.ofNat 64 tqOff) + BitVec.ofNat 64 ti * 4#64 =
          memBase + BitVec.ofNat 64 (tqOff + 4 * ti) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
        omega
      have hld32 : loadVal m i32 ((memBase + BitVec.ofNat 64 tqOff) + BitVec.ofNat 64 ti * 4#64) =
          some (rdU32At wmem (tqOff + 4 * ti)) := by
        rw [haddr]
        exact load_bytes_u32_deriv (R := FullM6HdrMem c ext
          { s with core := { s.core with mrk := mrkCur } } ⋆ R)
          (by omega) (by omega) (sep_cast hm (by ac_rfl))
      let v32 := rdU32At wmem (tqOff + 4 * ti)
      have hv_lt_cv : v32.toNat < s.core.cur_vars := htqLt ti hlt
      have hv_lt_mv : v32.toNat < c.max_vars := Nat.lt_of_lt_of_le hv_lt_cv hcm
      have hld8 : loadVal m i8 (c.pMark + v32.setWidth 64) =
          some (mrkCur[v32.toNat]'(by omega)) := by
        have hv64 : v32.setWidth 64 = BitVec.ofNat 64 v32.toNat := by
          apply BitVec.eq_of_toNat_eq; simp
        rw [hv64]
        exact fullM6Hdr_load_mrk (c := c)
          (s := { s with core := { s.core with mrk := mrkCur } })
          (R := wasmMemBytes memBase wmem ⋆ R) (v := v32.toNat)
          (by simpa [hmrkLen] using hv_lt_mv) (sep_cast hm (by ac_rfl))
      refine ⟨v32, hld32, mrkCur[v32.toNat]'(by omega), by simpa [v32] using hld8, ?_, ?_⟩
      · intro hne
        exact vg_clear_marks_deriv_step hSpecs hInv hwlen hpres (by omega) (by omega)
          hmrkLen hmrkZeroOut hmrkTail htqLt hm hFail
      · intro heq
        have hz_bv : (mrkCur[v32.toNat]'(by omega)).setWidth 32 = 0#32 := by
          simpa [v32] using heq
        have hz8 : mrkCur[v32.toNat]'(by omega) = 0#8 := by
          apply BitVec.eq_of_toNat_eq
          have h := congrArg BitVec.toNat hz_bv
          simp [BitVec.toNat_setWidth] at h
          exact h
        have htiZero' : ∀ j < ti + 1,
            mrkCur[(rdU32At wmem (tqOff + 4 * j)).toNat]?.getD 0#8 = 0#8 := by
          intro j hj
          by_cases hjeq : j = ti
          · subst j
            rw [List.getElem?_eq_getElem (by simpa [v32, hmrkLen] using hv_lt_mv),
              Option.getD_some]
            exact hz8
          · exact htiZero j (by omega)
        have hti_succ : BitVec.ofNat 64 ti + 1#64 = BitVec.ofNat 64 (ti + 1) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [hti_succ]
        exact ih ⟨ti + 1, hlt, htiZero'⟩ m (by dsimp; omega) rfl
    · have hge : tcnt ≤ ti := by
        simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hti_lt64, Nat.mod_eq_of_lt htcnt_lt64] at hc
        omega
      have hti_eq : ti = tcnt := Nat.le_antisymm htiLe hge
      subst ti
      have hzero_all : ∀ v < s.core.cur_vars, mrkCur[v]?.getD 0#8 = 0#8 := by
        intro v hv
        by_cases hex : ∃ j < tcnt, (rdU32At wmem (tqOff + 4 * j)).toNat = v
        · obtain ⟨j, hj, rfl⟩ := hex
          exact htiZero j hj
        · exact hmrkZeroOut v hv fun j hj heq => hex ⟨j, hj, heq⟩
      have hmrk_eq : mrkCur = s.core.mrk := by
        apply List.ext_getElem (by omega)
        intro v hv _
        have hlt_mv : v < c.max_vars := by omega
        have hs0 : s.core.mrk[v]?.getD 0#8 = 0#8 := hInv.sparseW.2.2.1.1 v hlt_mv
        by_cases hcv : v < s.core.cur_vars
        · have hc0 := hzero_all v hcv
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at hc0
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at hs0
          exact hc0.trans hs0.symm
        · have htl := hmrkTail v (by omega) hlt_mv
          rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at htl
          exact Option.some.inj htl
      have hm_eq : (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem ⋆ R) m := by
        have hrec : ({ s with core := { s.core with mrk := mrkCur } } : FullState) = s := by
          cases s with | mk core scratch => cases core; simp [hmrk_eq]
        simpa [hrec] using hm
      exact hAfter m hmrk_eq hzero_all hm_eq

@[expose] public def vgDerivOutLoopExpr (memBase tqAddr mrkPtr tcnt ovBase : Val i64)
    (outK : Val i32) (pVals curVars : Val i64) (afterLoop : Expr Val Cont [i32]) :
    Expr Val Cont [i32] :=
  .group (fun Js_2 =>
    .cons (fun (p_79 : Tup Val [i32, i32]) =>
      .let_ (mkOp (.cmp .ult i32 .bool rfl) (.var p_79.snd.fst, .var outK, ())) fun p_80 =>
      .jnz (.var p_80.fst)
        (.let_ (mkOp (.zext 32 64) (.var p_79.snd.fst, ())) fun p_81 =>
         .let_ (mkOp (.mul i64) (.var p_81.fst, .imm 4#64, ())) fun p_82 =>
         .let_ (mkOp (.add i64) (.var ovBase, .var p_82.fst, ())) fun p_83 =>
         .call (as := [i64, i64]) (bs := [i32]) "vg_rd32"
           (.var memBase, .var p_83.fst, ()) fun p =>
         .group (fun _Js =>
           .cons (fun (_ : Tup Val []) =>
             .call (as := [i64, i64, i64]) (bs := []) "vg_clear_marks"
               (.var mrkPtr, .var tqAddr, .var tcnt, ()) fun (_ : Tup Val []) =>
               .ret (.imm 0#32, ())) .nil) fun Js =>
         .let_ (mkOp (.zext 32 64) (.var p.fst, ())) fun p_84 =>
         .let_ (mkOp (.cmp .uge i64 .bool rfl) (.var p_84.fst, .var curVars, ())) fun p_85 =>
         .jnz (.var p_85.fst) (.jump Js.fst ())
           (.group (fun _Js_3 =>
              .cons (fun (_ : Tup Val []) =>
                .let_ (mkOp (.zext 32 64) (.var p.fst, ())) fun p_86 =>
                .let_ (mkOp (.sext 32 64) (.imm 1#32, ())) fun p_87 =>
                .let_ (mkOp (.shl i64) (.var p_86.fst, .var p_87.fst, ())) fun p_88 =>
                .let_ (mkOp (.add i64) (.var pVals, .var p_88.fst, ())) fun p_89 =>
                .load i8 (.var p_89.fst) fun ld =>
                .let_ (mkOp (.trunc 32 8) (.imm 0#32, ())) fun p_90 =>
                .let_ (mkOp (.sext 8 32) (.var ld, ())) fun p_91 =>
                .let_ (mkOp (.sext 8 32) (.var p_90.fst, ())) fun p_92 =>
                .let_ (mkOp (.cmp .ne i32 .bool rfl) (.var p_91.fst, .var p_92.fst, ())) fun p_93 =>
                .jnz (.var p_93.fst) (.jump Js.fst ())
                  (.let_ (mkOp (.zext 32 64) (.var p.fst, ())) fun p_94 =>
                   .let_ (mkOp (.add i64) (.var mrkPtr, .var p_94.fst, ())) fun p_95 =>
                   .load i8 (.var p_95.fst) fun ld =>
                   .let_ (mkOp (.trunc 32 8) (.imm 1#32, ())) fun p_96 =>
                   .let_ (mkOp (.zext 8 32) (.var ld, ())) fun p_97 =>
                   .let_ (mkOp (.zext 8 32) (.var p_96.fst, ())) fun p_98 =>
                   .let_ (mkOp (.cmp .ne i32 .bool rfl) (.var p_97.fst, .var p_98.fst, ()))
                     fun p_99 =>
                   .jnz (.var p_99.fst) (.jump Js.fst ())
                     (.let_ (mkOp (.zext 32 64) (.var p.fst, ())) fun p_100 =>
                      .let_ (mkOp (.add i64) (.var mrkPtr, .var p_100.fst, ())) fun p_101 =>
                      .let_ (mkOp (.trunc 32 8) (.imm 0#32, ())) fun p_102 =>
                      .store (t := i8) (.var p_102.fst) (.var p_101.fst)
                        (.let_ (mkOp (.add i32) (.var p_79.snd.fst, .imm 1#32, ())) fun p_103 =>
                         .jump Js_2.fst (.var p.fst, .var p_103.fst, ()))))) .nil)
            fun Js_3 =>
            .let_ (mkOp (.cmp .ugt i32 .bool rfl) (.var p_79.snd.fst, .imm 0#32, ())) fun p_86 =>
            .jnz (.var p_86.fst)
              (.let_ (mkOp (.cmp .ule i32 .bool rfl) (.var p.fst, .var p_79.fst, ())) fun p =>
               .jnz (.var p.fst) (.jump Js.fst ()) (.jump Js_3.fst ()))
              (.jump Js_3.fst ())))
        afterLoop) .nil) fun Js_2 => .jump Js_2.fst (.imm 0#32, .imm 0#32, ())

public theorem vg_deriv_out_loop_wp {Γ : Env}
    (hSpecs : Γ.Sat xorGaussSpecs)
    {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)} {ext : List (BitVec 64)}
    {s : FullState} {wmem0 wmem : List UInt8}
    {memBase : BitVec 64} {roOff nb tqOff tcnt ovOff : Nat}
    {outK : BitVec 32} {rhs : BitVec 8}
    {mrkInit : List (BitVec 8)} {R : Mem 64 → Prop} {m : Mem 64}
    {afterLoop : Expr Val Cont [i32]} {Q : Post [i32]} {X : XPost}
    (hInv : FullM6HdrInvW c F0 F_cur ext s)
    (hwlen : wmem.length = wmem0.length)
    (hwlt : wmem0.length < 2 ^ 32)
    (hpres : ∀ i < roOff + nb, wmem[i]? = wmem0[i]?)
    (htqEnd : tqOff + 4 * tcnt ≤ wmem0.length)
    (htqLt : ∀ j < tcnt, (rdU32At wmem (tqOff + 4 * j)).toNat < s.core.cur_vars)
    (hovEnd : ovOff + 4 * outK.toNat ≤ wmem0.length)
    (_hrhs : rhs.toNat ≤ 1)
    (hmrkLen : mrkInit.length = c.max_vars)
    (hmrkZeroOut : ∀ v < s.core.cur_vars,
      (∀ j < tcnt, (rdU32At wmem (tqOff + 4 * j)).toNat ≠ v) → mrkInit[v]?.getD 0#8 = 0#8)
    (hmrkTail : ∀ v, s.core.cur_vars ≤ v → v < c.max_vars → mrkInit[v]? = s.core.mrk[v]?)
    (hxorInit : ∀ α, CNF.Sat α (cnfOfClauses F_cur) →
      xorMrkSum mrkInit α s.core.cur_vars = (rhs == 1#8))
    (hm : (FullM6HdrMem c ext { s with core := { s.core with mrk := mrkInit } } ⋆
      wasmMemBytes memBase wmem ⋆ R) m)
    (hFail : ∀ wmem' m', wmem'.length = wmem0.length →
      (∀ i < roOff + nb, wmem'[i]? = wmem0[i]?) →
      (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem' ⋆ R) m' →
      Q (0#32, ()) m')
    (hAfter : ∀ (mrkEnd : List (BitVec 8)) (mAfter : Mem 64),
      let ovs := (List.range outK.toNat).map fun oi => (rdU32At wmem (ovOff + 4 * oi)).toNat
      List.Pairwise (fun a b => a < b) ovs →
      (∀ v ∈ ovs, v < s.core.cur_vars) →
      mrkEnd.length = c.max_vars →
      (∀ v < s.core.cur_vars,
        (∀ j < tcnt, (rdU32At wmem (tqOff + 4 * j)).toNat ≠ v) → mrkEnd[v]?.getD 0#8 = 0#8) →
      (∀ v, s.core.cur_vars ≤ v → v < c.max_vars → mrkEnd[v]? = s.core.mrk[v]?) →
      (∀ α, CNF.Sat α (cnfOfClauses F_cur) →
        (xorMrkSum mrkEnd α s.core.cur_vars != xorEvalVars α ovs) = (rhs == 1#8)) →
      (FullM6HdrMem c ext { s with core := { s.core with mrk := mrkEnd } } ⋆
        wasmMemBytes memBase wmem ⋆ R) mAfter →
      wp Γ Q X afterLoop mAfter) :
    wp Γ Q X
      (vgDerivOutLoopExpr memBase (memBase + BitVec.ofNat 64 tqOff) c.pMark
        (BitVec.ofNat 64 tcnt) (BitVec.ofNat 64 ovOff) outK
        c.pVals (BitVec.ofNat 64 s.core.cur_vars) afterLoop) m := by
  have hRd32 : Γ.Has "vg_rd32" vgRd32Spec := XorGaussWp0.has_vg_rd32 hSpecs
  have hcm := hInv.sparseW.1.core_ok.cur_vars_le
  have hcv_lt64 : s.core.cur_vars < 2 ^ 64 := by
    have := fullInv_max_vars_lt32 c
    omega
  have hvals_len := hInv.sparseW.1.core_ok.vals_len
  let ovs : List Nat := (List.range outK.toNat).map fun oi => (rdU32At wmem (ovOff + 4 * oi)).toNat
  let St : Type := { p : Nat × BitVec 32 × List (BitVec 8) //
    p.1 ≤ outK.toNat ∧
    (0 < p.1 → p.2.1.toNat = (rdU32At wmem (ovOff + 4 * (p.1 - 1))).toNat) ∧
    List.Pairwise (fun a b => a < b) (ovs.take p.1) ∧
    (∀ v ∈ ovs.take p.1, v < s.core.cur_vars) ∧
    p.2.2.length = c.max_vars ∧
    (∀ v < s.core.cur_vars,
      (∀ j < tcnt, (rdU32At wmem (tqOff + 4 * j)).toNat ≠ v) → p.2.2[v]?.getD 0#8 = 0#8) ∧
    (∀ v, s.core.cur_vars ≤ v → v < c.max_vars → p.2.2[v]? = s.core.mrk[v]?) ∧
    ∀ α, CNF.Sat α (cnfOfClauses F_cur) →
      (xorMrkSum p.2.2 α s.core.cur_vars != xorEvalVars α (ovs.take p.1)) = (rhs == 1#8) }
  unfold vgDerivOutLoopExpr
  refine wp_while_state (α := St)
    (fun st => (st.1.2.1, BitVec.ofNat 32 st.1.1, ()))
    (fun st => outK.toNat - st.1.1)
    (fun st m' => (FullM6HdrMem c ext { s with core := { s.core with mrk := st.1.2.2 } } ⋆
      wasmMemBytes memBase wmem ⋆ R) m')
    ?_ ?_
  · intro J hJ
    t_wp_unfold
    exact hJ ⟨(0, 0#32, mrkInit), Nat.zero_le _, fun h => by omega, by simp,
      fun _ h => by simp at h,
      hmrkLen, hmrkZeroOut, hmrkTail, fun α hα => by simp [hxorInit α hα]⟩ m hm
  · rintro J ⟨⟨oi, prev, mrkCur⟩, hoiLe, hprevEq, hpairC, hovLtC, hmrkLenC, hmrkZeroC, hmrkTailC,
      hxorC⟩ m' hm' ih
    dsimp only at hoiLe hprevEq hpairC hovLtC hmrkLenC hmrkZeroC hmrkTailC hxorC hm'
    have hoi_lt32 : oi < 2 ^ 32 := Nat.lt_of_le_of_lt hoiLe outK.isLt
    t_wp_unfold
    refine ⟨fun hoi_bv => ?_, fun hoi_bv => ?_⟩
    · have hoi_lt : oi < outK.toNat := by
        simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hoi_lt32] at hoi_bv
        exact hoi_bv
      have haddr_ov : BitVec.ofNat 64 ovOff + (BitVec.ofNat 32 oi).setWidth 64 * 4#64 =
          BitVec.ofNat 64 (ovOff + 4 * oi) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        omega
      refine wp_call_of_spec _ _ (hRd32 _ _ _ _ ?_)
      refine ⟨wmem, FullM6HdrMem c ext { s with core := { s.core with mrk := mrkCur } } ⋆ R,
        by dsimp only [Arg.val]; rw [haddr_ov, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
           omega,
        by omega, sep_cast hm' (by ac_rfl), ?_⟩
      let v32 := rdU32At wmem
        ((BitVec.ofNat 64 ovOff + (BitVec.ofNat 32 oi).setWidth 64 * 4#64).toNat)
      have hv32_eq : v32 = rdU32At wmem (ovOff + 4 * oi) := by
        dsimp only [v32]
        rw [haddr_ov, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      refine wp_join_group
        (fun _ mFail => (FullM6HdrMem c ext { s with core := { s.core with mrk := mrkCur } } ⋆
          wasmMemBytes memBase wmem ⋆ R) mFail)
        (fun _ _ mFail hmFail => vg_clear_marks_deriv_step hSpecs hInv hwlen hpres (by omega)
          (by omega) hmrkLenC hmrkZeroC hmrkTailC htqLt hmFail hFail)
        (fun Js hJs => ?_)
      t_wp_unfold
      refine ⟨fun hge_bv => hJs () m' hm', fun hge_bv => ?_⟩
      have hv_lt_cv : v32.toNat < s.core.cur_vars := by
        dsimp only [v32] at hge_bv ⊢
        simp only [BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_ofNat,
          BitVec.toNat_setWidth, Nat.mod_eq_of_lt hcv_lt64,
          Nat.mod_eq_of_lt (Nat.lt_trans (rdU32At _ _).isLt
            (by decide : 2 ^ 32 < 2 ^ 64))] at hge_bv
        omega
      have hv_lt_mv : v32.toNat < c.max_vars := Nat.lt_of_lt_of_le hv_lt_cv hcm
      refine wp_join_group
        (fun _ mOk => (0 < oi → prev < v32) ∧ mOk = m')
        (fun _ _ mOk ⟨hinc, hmEq⟩ => ?_)
        (fun Js_3 hJs_3 => ?_)
      · subst mOk
        t_wp_unfold
        have hidx_vals : 2 * v32.toNat < s.core.vals.length := by omega
        have haddr_vals : c.pVals + (v32.setWidth 64 <<< (1#32 : BitVec 32).signExtend 64) =
            c.pVals + BitVec.ofNat 64 (2 * v32.toNat) := by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          omega
        have hld_vals : loadVal m' i8
            (c.pVals + (v32.setWidth 64 <<< (1#32 : BitVec 32).signExtend 64)) =
            some (s.core.vals[2 * v32.toNat]'hidx_vals) := by
          rw [haddr_vals]
          exact fullM6Hdr_load_vals (c := c)
            (s := { s with core := { s.core with mrk := mrkCur } })
            (R := wasmMemBytes memBase wmem ⋆ R) hidx_vals (sep_cast hm' (by ac_rfl))
        have hv64 : v32.setWidth 64 = BitVec.ofNat 64 v32.toNat := by
          apply BitVec.eq_of_toNat_eq; simp
        have hld_mrk : loadVal m' i8 (c.pMark + v32.setWidth 64) =
            some (mrkCur[v32.toNat]'(by omega)) := by
          rw [hv64]
          exact fullM6Hdr_load_mrk (c := c)
            (s := { s with core := { s.core with mrk := mrkCur } })
            (R := wasmMemBytes memBase wmem ⋆ R) (v := v32.toNat)
            (by simpa [hmrkLenC] using hv_lt_mv) (sep_cast hm' (by ac_rfl))
        refine ⟨s.core.vals[2 * v32.toNat]'hidx_vals, by simpa [v32] using hld_vals,
          fun _ => hJs () m' hm', fun _ => ?_⟩
        refine ⟨mrkCur[v32.toNat]'(by omega), by simpa [v32] using hld_mrk,
          fun _ => hJs () m' hm', fun heq1 => ?_⟩
        have hmrk1 : mrkCur[v32.toNat]'(by omega) = 1#8 := by
          have h1 : (mrkCur[v32.toNat]'(by omega)).setWidth 32 = 1#32 := by
            simpa [v32] using heq1
          apply BitVec.eq_of_toNat_eq
          have ht := congrArg BitVec.toNat h1
          simp [BitVec.toNat_setWidth] at ht
          exact ht
        obtain ⟨hst_ok, hmStore⟩ := fullM6Hdr_store_mrk (c := c)
          (s := { s with core := { s.core with mrk := mrkCur } })
          (R := wasmMemBytes memBase wmem ⋆ R) (v := v32.toNat) 0#8
          (by simpa [hmrkLenC] using hv_lt_mv) (sep_cast hm' (by ac_rfl))
        rw [← hv64] at hst_ok hmStore
        refine ⟨by simpa [v32] using hst_ok, ?_⟩
        let mrkNext := mrkCur.set v32.toNat 0#8
        let mNext := storeMem m' i8 (c.pMark + v32.setWidth 64) 0#8
        have hmNext : (FullM6HdrMem c ext { s with core := { s.core with mrk := mrkNext } } ⋆
            wasmMemBytes memBase wmem ⋆ R) mNext := by
          dsimp only [mrkNext, mNext]
          exact sep_cast hmStore (by ac_rfl)
        have hinc_nat : ∀ k (hk : k < oi), ovs[k]'(by simp [ovs]; omega) < v32.toNat := by
          intro k hk
          have hprev_lt : prev.toNat < v32.toNat := by
            have := BitVec.lt_def.mp (hinc (by omega))
            exact this
          have hpk : ovs[k]'(by simp [ovs]; omega) ≤ prev.toNat := by
            have hpl := hprevEq (by omega)
            rw [hpl]
            by_cases hkeq : k = oi - 1
            · subst hkeq; simp [ovs]
            · have hk1 : k < oi - 1 := by omega
              have hrel := List.pairwise_iff_getElem.mp hpairC
              have hlt' := hrel k (oi - 1) (by simp [List.length_take, ovs]; omega)
                (by simp [List.length_take, ovs]; omega) hk1
              dsimp only [ovs] at hlt' ⊢
              simp only [List.getElem_take, List.getElem_map, List.getElem_range] at hlt' ⊢
              exact Nat.le_of_lt hlt'
          omega
        have hovs_succ : ovs.take (oi + 1) = ovs.take oi ++ [v32.toNat] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by simp [ovs]; omega),
            Option.toList_some]
          simp [ovs, hv32_eq]
        have hpair' : List.Pairwise (fun a b => a < b) (ovs.take (oi + 1)) := by
          rw [hovs_succ, List.pairwise_append]
          refine ⟨hpairC, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
          simp only [List.mem_singleton] at hb; subst hb
          rcases List.mem_iff_getElem.mp ha with ⟨k, hk, rfl⟩
          simp only [List.length_take, ovs, List.length_map, List.length_range] at hk
          simp only [List.getElem_take]
          exact hinc_nat k (by omega)
        have hovLt' : ∀ v ∈ ovs.take (oi + 1), v < s.core.cur_vars := by
          rw [hovs_succ]; intro v hv
          rcases List.mem_append.mp hv with h1 | h2
          · exact hovLtC v h1
          · simp only [List.mem_singleton] at h2; subst h2; exact hv_lt_cv
        have hmrkLen' : mrkNext.length = c.max_vars := by simp [mrkNext, hmrkLenC]
        have hmrkZero' : ∀ v < s.core.cur_vars,
            (∀ j < tcnt, (rdU32At wmem (tqOff + 4 * j)).toNat ≠ v) →
            mrkNext[v]?.getD 0#8 = 0#8 := by
          intro v hv hnot
          by_cases hveq : v = v32.toNat
          · subst hveq
            simp [mrkNext, List.getElem?_set_self (by omega : v32.toNat < mrkCur.length)]
          · rw [show mrkNext[v]? = mrkCur[v]? from List.getElem?_set_ne (Ne.symm hveq)]
            exact hmrkZeroC v hv hnot
        have hmrkTail' : ∀ v, s.core.cur_vars ≤ v → v < c.max_vars →
            mrkNext[v]? = s.core.mrk[v]? := by
          intro v hv1 hv2
          have hne : v ≠ v32.toNat := by omega
          rw [show mrkNext[v]? = mrkCur[v]? from List.getElem?_set_ne (Ne.symm hne)]
          exact hmrkTailC v hv1 hv2
        have hxor' : ∀ α, CNF.Sat α (cnfOfClauses F_cur) →
            (xorMrkSum mrkNext α s.core.cur_vars != xorEvalVars α (ovs.take (oi + 1))) =
              (rhs == 1#8) := by
          intro α hα
          have hclear := xorMrkSum_clear1 mrkCur α hv_lt_cv
            (by rw [List.getElem?_eq_getElem (by omega), Option.getD_some]; exact hmrk1)
          rw [hovs_succ, xorEvalVars_append, xorEvalVars_singleton,
            show mrkNext = mrkCur.set v32.toNat 0#8 from rfl, hclear]
          have hbase := hxorC α hα
          cases hx1 : xorMrkSum mrkCur α s.core.cur_vars <;>
            cases hx2 : xorEvalVars α (ovs.take oi) <;> cases hαv : α v32.toNat <;>
            cases hrhs1 : (rhs == 1#8) <;> simp_all
        let st' : St := ⟨(oi + 1, v32, mrkNext), hoi_lt,
          fun _ => by simp [hv32_eq], hpair', hovLt', hmrkLen', hmrkZero', hmrkTail', hxor'⟩
        have hoi_succ : BitVec.ofNat 32 oi + 1#32 = BitVec.ofNat 32 (oi + 1) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [hoi_succ]
        exact ih st' mNext (by dsimp [st']; omega) hmNext
      · t_wp_unfold
        refine ⟨fun hgt => ?_, fun hle => ?_⟩
        · have hoi_pos : 0 < oi := by
            simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt hoi_lt32] at hgt
            exact hgt
          refine ⟨fun hle => hJs () m' hm', fun hnle => ?_⟩
          have hinc : prev < v32 := by
            simp only [BitVec.ule, decide_eq_false_iff_not] at hnle
            exact BitVec.lt_def.mpr (by dsimp only [v32] at hnle ⊢; omega)
          exact hJs_3 () m' ⟨fun _ => hinc, rfl⟩
        · have hoi_z : ¬ 0 < oi := by
            intro hpos
            have hpos' : (0#32).ult (BitVec.ofNat 32 oi) = true := by
              simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt hoi_lt32]
              exact hpos
            rw [hpos'] at hle
            cases hle
          exact hJs_3 () m' ⟨fun h => absurd h hoi_z, rfl⟩
    · have hge : outK.toNat ≤ oi := by
        simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hoi_lt32] at hoi_bv
        omega
      have hoi_eq : oi = outK.toNat := Nat.le_antisymm hoiLe hge
      subst hoi_eq
      have htake : ovs.take outK.toNat = ovs :=
        List.take_of_length_le (by simp [ovs])
      rw [htake] at hpairC hovLtC hxorC
      exact hAfter mrkCur m' hpairC hovLtC hmrkLenC hmrkZeroC hmrkTailC hxorC hm'

@[expose] public def vgDerivBaseToggleLoopExpr
    (memBase touchedAddr mrkPtr touchedCap rowOff : Val i64)
    (srcK : Val i32) (afterLoop : Val i64 → Expr Val Cont [i32])
    (tcntInit : Val i64) : Expr Val Cont [i32] :=
  .group (fun Js_3 =>
    .cons (fun (p_97 : Tup Val [i64, i32]) =>
      .let_ (mkOp (.cmp .ult i32 .bool rfl) (.var p_97.snd.fst, .var srcK, ())) fun p_98 =>
      .jnz (.var p_98.fst)
        (.let_ (mkOp (.add i64) (.var rowOff, .imm 12#64, ())) fun p_99 =>
         .let_ (mkOp (.zext 32 64) (.var p_97.snd.fst, ())) fun p_100 =>
         .let_ (mkOp (.mul i64) (.var p_100.fst, .imm 4#64, ())) fun p_101 =>
         .let_ (mkOp (.add i64) (.var p_99.fst, .var p_101.fst, ())) fun p_102 =>
         .call (as := [i64, i64]) (bs := [i32]) "vg_rd32"
             (.var memBase, .var p_102.fst, ()) fun p =>
         .group (fun _Js =>
           .cons (fun (_ : Tup Val []) =>
             .call (as := [i64, i64, i64]) (bs := []) "vg_clear_marks"
               (.var mrkPtr, .var touchedAddr, .var p_97.fst, ())
               fun (_ : Tup Val []) => .ret (.imm 0#32, ())) .nil) fun Js =>
         .let_ (mkOp (.cmp .uge i64 .bool rfl)
             (.var p_97.fst, .var touchedCap, ())) fun p_103 =>
         .jnz (.var p_103.fst) (.jump Js.fst ())
           (.let_ (mkOp (.zext 32 64) (.var p.fst, ())) fun p_104 =>
            .let_ (mkOp (.add i64) (.var mrkPtr, .var p_104.fst, ())) fun p_105 =>
            .load i8 (.var p_105.fst) fun ld =>
            .let_ (mkOp (.trunc 32 8) (.imm 1#32, ())) fun p_106 =>
            .let_ (mkOp (.zext 8 32) (.var ld, ())) fun p_107 =>
            .let_ (mkOp (.zext 8 32) (.var p_106.fst, ())) fun p_108 =>
            .let_ (mkOp (.cmp .sgt i32 .bool rfl)
                (.var p_107.fst, .var p_108.fst, ())) fun p_109 =>
            .jnz (.var p_109.fst) (.jump Js.fst ())
              (.let_ (mkOp (.zext 32 64) (.var p.fst, ())) fun p_110 =>
               .let_ (mkOp (.add i64) (.var mrkPtr, .var p_110.fst, ())) fun p_111 =>
               .let_ (mkOp (.zext 32 64) (.var p.fst, ())) fun p_112 =>
               .let_ (mkOp (.add i64) (.var mrkPtr, .var p_112.fst, ())) fun p_113 =>
               .load i8 (.var p_113.fst) fun ld2 =>
               .let_ (mkOp (.zext 8 32) (.var ld2, ())) fun p_114 =>
               .let_ (mkOp (.xor i32) (.var p_114.fst, .imm 1#32, ())) fun p_115 =>
               .let_ (mkOp (.trunc 32 8) (.var p_115.fst, ())) fun p_116 =>
               .store (t := i8) (.var p_116.fst) (.var p_111.fst)
                 (.let_ (mkOp (.mul i64) (.var p_97.fst, .imm 4#64, ())) fun p_117 =>
                  .let_ (mkOp (.add i64) (.var touchedAddr, .var p_117.fst, ())) fun p_118 =>
                  .store (t := i32) (.var p.fst) (.var p_118.fst)
                    (.let_ (mkOp (.add i64) (.var p_97.fst, .imm 1#64, ())) fun p_tcnt' =>
                     .let_ (mkOp (.zext 32 64) (.var p_97.snd.fst, ())) fun p_119 =>
                     .let_ (mkOp (.add i64) (.var p_119.fst, .imm 1#64, ())) fun p_120 =>
                     .let_ (mkOp (.trunc 64 32) (.var p_120.fst, ())) fun p_121 =>
                     .jump Js_3.fst (.var p_tcnt'.fst, .var p_121.fst, ()))))))
        (afterLoop p_97.fst)) .nil)
    fun Js_3 => .jump Js_3.fst (.var tcntInit, .imm 0#32, ())

public theorem vg_deriv_base_toggle_loop_wp {Γ : Env}
    (hSpecs : Γ.Sat xorGaussSpecs)
    {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)} {ext : List (BitVec 64)}
    {s : FullState} {wmem0 wmemInit : List UInt8}
    {memBase : BitVec 64} {roOff nb tqOff tqCap rowOff : Nat}
    {srcK : BitVec 32} {tcntInit : Nat}
    {mrkInit : List (BitVec 8)} {R : Mem 64 → Prop} {m : Mem 64}
    {afterLoop : Val i64 → Expr Val Cont [i32]} {Q : Post [i32]} {X : XPost}
    (hInv : FullM6HdrInvW c F0 F_cur ext s)
    (hwlen0 : wmemInit.length = wmem0.length)
    (hwlt0 : wmem0.length < 2 ^ 32)
    (hpres0 : ∀ i < roOff + nb, wmemInit[i]? = wmem0[i]?)
    (hroDisj : roOff + nb ≤ tqOff)
    (htqFit : tqOff + 4 * tqCap ≤ wmem0.length)
    (htcnt0 : tcntInit ≤ tqCap)
    (hsrcOff : rowOff + 12 + 4 * srcK.toNat ≤ wmem0.length)
    (hsrcDisj : rowOff + 12 + 4 * srcK.toNat ≤ tqOff)
    (hsrcVarsLt : ∀ t < srcK.toNat,
      (rdU32At wmemInit (rowOff + 12 + 4 * t)).toNat < s.core.cur_vars)
    (hmrkLen : mrkInit.length = c.max_vars)
    (hmrkDom : ∀ v < s.core.cur_vars,
      mrkInit[v]?.getD 0#8 = 0#8 ∨ mrkInit[v]?.getD 0#8 = 1#8)
    (hmrkZeroOut : ∀ v < s.core.cur_vars,
      (∀ j < tcntInit, (rdU32At wmemInit (tqOff + 4 * j)).toNat ≠ v) → mrkInit[v]?.getD 0#8 = 0#8)
    (hmrkTail : ∀ v, s.core.cur_vars ≤ v → v < c.max_vars → mrkInit[v]? = s.core.mrk[v]?)
    (htqLt0 : ∀ j < tcntInit, (rdU32At wmemInit (tqOff + 4 * j)).toNat < s.core.cur_vars)
    (hm : (FullM6HdrMem c ext { s with core := { s.core with mrk := mrkInit } } ⋆
      wasmMemBytes memBase wmemInit ⋆ R) m)
    (hFail : ∀ wmem' m', wmem'.length = wmem0.length →
      (∀ i < roOff + nb, wmem'[i]? = wmem0[i]?) →
      (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem' ⋆ R) m' →
      Q (0#32, ()) m')
    (hAfter : ∀ (wmemEnd : List UInt8) (mEnd : Mem 64),
      let srcVars := (List.range srcK.toNat).map fun t =>
        (rdU32At wmemInit (rowOff + 12 + 4 * t)).toNat
      let mrkEnd := List.foldl
        (fun mrk v => if h : v < mrk.length then mrk.set v (mrk[v] ^^^ 1#8) else mrk)
        mrkInit srcVars
      let tcntEnd := tcntInit + srcK.toNat
      wmemEnd.length = wmem0.length →
      tcntEnd ≤ tqCap →
      (∀ i < tqOff + 4 * tcntInit, wmemEnd[i]? = wmemInit[i]?) →
      (∀ i < roOff + nb, wmemEnd[i]? = wmem0[i]?) →
      (∀ j < tcntEnd, (rdU32At wmemEnd (tqOff + 4 * j)).toNat < s.core.cur_vars) →
      mrkEnd.length = c.max_vars →
      (∀ v < s.core.cur_vars,
        (∀ j < tcntEnd, (rdU32At wmemEnd (tqOff + 4 * j)).toNat ≠ v) → mrkEnd[v]?.getD 0#8 = 0#8) →
      (∀ v, s.core.cur_vars ≤ v → v < c.max_vars → mrkEnd[v]? = s.core.mrk[v]?) →
      (FullM6HdrMem c ext { s with core := { s.core with mrk := mrkEnd } } ⋆
        wasmMemBytes memBase wmemEnd ⋆ R) mEnd →
      wp Γ Q X (afterLoop (BitVec.ofNat 64 tcntEnd)) mEnd) :
    wp Γ Q X
      (vgDerivBaseToggleLoopExpr memBase (memBase + BitVec.ofNat 64 tqOff) c.pMark
        (BitVec.ofNat 64 tqCap) (BitVec.ofNat 64 rowOff)
        srcK afterLoop (BitVec.ofNat 64 tcntInit)) m := by
  have h12 : BitVec.ofNat 64 rowOff + 12#64 = BitVec.ofNat 64 (rowOff + 12) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hbase := vg_deriv_toggle_loop_wp hSpecs true (srcVarsOff := rowOff + 12)
    hInv hwlen0 hwlt0 hpres0 hroDisj htqFit htcnt0 hsrcOff hsrcDisj hsrcVarsLt
    hmrkLen hmrkDom hmrkZeroOut hmrkTail htqLt0 hm hFail hAfter
  unfold vgDerivBaseToggleLoopExpr
  unfold vgDerivToggleLoopExpr at hbase
  simp only [wp] at hbase ⊢
  intro Js hClosed
  refine hbase Js ?_
  refine ⟨fun xs m' hwp => hClosed.1 xs m' ?_, trivial⟩
  dsimp only [Blocks.get] at hwp ⊢
  simp only [wp, Op.wp, OpCode.wp, vals, Arg.val, lift2, Ty.hasFloat,
    Bool.false_eq_true, ite_false, ite_true, h12] at hwp ⊢
  exact hwp

end LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp4
