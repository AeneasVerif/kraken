/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.PropSls.Proofs3
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.ModuleLink
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
meta import LeanQbe.T.Logic.C0Step

/-!
# `Bitblast.PropSls.Proofs4`: Verified `bvp1_eval_model_bytes`, Paradigm-C `bvprop_solve_bytes`,
`bvpropHostModule_ok`, & Closed Linked `bvpropLinked_moduleOk`

Proves (`set_option framecalc.check true`, `<= std3`, `0` `sorry`):
1. `bvp1_eval_model_bytes_wp`: returning `10#64` certifies
   `∃ prog env, BVProg.parse progBs = some prog ∧ prog.eval env = true`.
2. `bvprop_solve_bytes_wp`: Paradigm-C Wasm-SFI soundness assuming ONLY
   `HostGuestLink.wasmI32x3GuestSpec` for `bvprop_wasm_solve` (`0` solver WP LOC! Works
   identically for BOTH valid & hostile Wasm guests!).
3. `bvpropHostModule_ok`: full `ModuleOk bvpropHostEnv bvpropHostModule` (`<= std3`).
4. `bvprop_wasm_guest_moduleOk`, `bvpropLinked_moduleOk`, `validBvpropLinked_moduleOk`, &
   `hostileBvpropLinked_moduleOk`: closed guest+host `ModuleOk` linking lowered Wasm guests onto
   `(topoGuestMod qm.fns).link bvpropHostModule` (`Host.linkGuestWithHost`) for both valid and
   hostile guests.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Bitblast.PropSls

open Std Std.ExtHashMap
open Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.LinkScc
open LeanQbe.T.Wasm
open LeanQbe.T.Wasm.HostGuestLink
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Validate
open LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Proofs.Validate
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Rewrite
open LeanQbe.T.Examples.Bitblast.PropSls.Host

private theorem align8_bv64_toNat {x : BitVec 64} (hx : x.toNat + 7 < 2 ^ 64) :
    ((x + 7) &&& ~~~(7 : BitVec 64)).toNat = ((x.toNat + 7) / 8) * 8 := by
  have hadd : (x + 7).toNat = x.toNat + 7 := by
    rw [BitVec.toNat_add]; change (x.toNat + 7) % 2 ^ 64 = _; omega
  have hm : (~~~(7 : BitVec 64)).toNat = 2 ^ 64 - 8 := by decide
  apply Nat.eq_of_testBit_eq; intro i
  rw [BitVec.toNat_and, Nat.testBit_and, hadd, hm]
  by_cases hi3 : i < 3
  · have h0 : (2 ^ 64 - 8).testBit i = false := by
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    have h1 : (((x.toNat + 7) / 8) * 8).testBit i = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hpow : 8 = 2 ^ i * 2 ^ (3 - i) := by
        have : 2 ^ i * 2 ^ (3 - i) = 2 ^ 3 := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
        omega
      rw [hpow, ← Nat.mul_assoc, Nat.mul_comm _ (2 ^ i), Nat.mul_assoc,
        Nat.mul_div_right _ (Nat.two_pow_pos i)]
      have hsub : 3 - i = (3 - i - 1) + 1 := by omega
      rw [hsub, Nat.pow_succ, ← Nat.mul_assoc, Nat.and_comm 1, Nat.and_one_is_mod,
        Nat.mul_mod_left]; rfl
    rw [h0, Bool.and_false, h1]
  · by_cases hi64 : i < 64
    · have h1 : (2 ^ 64 - 8).testBit i = true := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ 64 = 2 ^ i * 2 ^ (64 - i) := by
          rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
        have hlt8 : 8 ≤ 2 ^ i := by
          have : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hle64 : 2 ^ i ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
        have hpos : 0 < 2 ^ (64 - i) := Nat.two_pow_pos _
        have hdiv : (2 ^ 64 - 8) / 2 ^ i = 2 ^ (64 - i) - 1 := by
          have h1' : (2 ^ (64 - i) - 1) * 2 ^ i + (2 ^ i - 8) = 2 ^ 64 - 8 := by
            have := Nat.mul_sub_right_distrib (2 ^ (64 - i)) 1 (2 ^ i)
            rw [Nat.one_mul, Nat.mul_comm (2 ^ (64 - i)), ← hpow] at this
            omega
          rw [← h1', Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i),
            Nat.div_eq_of_lt (by omega : 2 ^ i - 8 < 2 ^ i), Nat.zero_add]
        rw [hdiv, Nat.and_comm 1, Nat.and_one_is_mod]
        have hsub : 64 - i = (64 - i - 1) + 1 := by omega
        rw [hsub, Nat.pow_succ]
        have hp := Nat.two_pow_pos (64 - i - 1)
        have hmod : (2 ^ (64 - i - 1) * 2 - 1) % 2 = 1 := by omega
        rw [hmod]; rfl
      rw [h1, Bool.and_true]
      rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ i = 8 * 2 ^ (i - 3) := by
        have : 2 ^ 3 * 2 ^ (i - 3) = 2 ^ i := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
        omega
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_comm _ 8,
        Nat.mul_div_mul_left _ _ (by omega : 0 < 8)]
    · have hlt1 : x.toNat + 7 < 2 ^ i :=
        Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))
      have hlt2 : ((x.toNat + 7) / 8) * 8 < 2 ^ i := by omega
      have hlt3 : 2 ^ 64 - 8 < 2 ^ i :=
        Nat.lt_of_lt_of_le (by omega : 2 ^ 64 - 8 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit, Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt hlt1, Nat.div_eq_of_lt hlt2, Nat.div_eq_of_lt hlt3]; rfl

private theorem region_split3 {a : BitVec 64} {n1 n2 n3 : Nat}
    (h : n1 + n2 + n3 ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a (n1 + n2 + n3) ⋆ R) m) :
    (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2 ⋆
      region (a + BitVec.ofNat 64 (n1 + n2)) n3 ⋆ R) m := by
  have h1 := region_split (a := a) (n1 := n1) (n2 := n2 + n3) (by omega)
  have h2 := region_split (a := a + BitVec.ofNat 64 n1) (n1 := n2) (n2 := n3) (by omega)
  rw [show n1 + n2 + n3 = n1 + (n2 + n3) by omega, h1, h2] at hm
  have hadd : a + BitVec.ofNat 64 n1 + BitVec.ofNat 64 n2 = a + BitVec.ofNat 64 (n1 + n2) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rw [hadd] at hm
  framecalc

private theorem region_merge3 {a : BitVec 64} {n1 n2 n3 tot : Nat}
    (htot : n1 + n2 + n3 = tot) (h : tot ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2 ⋆
      region (a + BitVec.ofNat 64 (n1 + n2)) n3 ⋆ R) m) :
    (region a tot ⋆ R) m := by
  have hadd : a + BitVec.ofNat 64 (n1 + n2) = a + BitVec.ofNat 64 n1 + BitVec.ofNat 64 n2 := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rw [hadd] at hm
  have h2 := region_split (a := a + BitVec.ofNat 64 n1) (n1 := n2) (n2 := n3) (by omega)
  have h1 := region_split (a := a) (n1 := n1) (n2 := n2 + n3) (by omega)
  have hm1 : (region a n1 ⋆ (region (a + BitVec.ofNat 64 n1) n2 ⋆
      region (a + BitVec.ofNat 64 n1 + BitVec.ofNat 64 n2) n3) ⋆ R) m := by framecalc
  rw [← h2] at hm1
  have hm2 : ((region a n1 ⋆ region (a + BitVec.ofNat 64 n1) (n2 + n3)) ⋆ R) m := by
    framecalc using hm1
  rw [← h1, show n1 + (n2 + n3) = tot by omega] at hm2
  exact hm2

private theorem region_split4 {a : BitVec 64} {n1 n2 n3 n4 : Nat}
    (h : n1 + n2 + n3 + n4 ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a (n1 + n2 + n3 + n4) ⋆ R) m) :
    (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2 ⋆
      region (a + BitVec.ofNat 64 (n1 + n2)) n3 ⋆
      region (a + BitVec.ofNat 64 (n1 + n2 + n3)) n4 ⋆ R) m := by
  have hm3 := region_split3 (a := a) (n1 := n1) (n2 := n2) (n3 := n3 + n4) (by omega)
    (by simpa [Nat.add_assoc] using hm)
  have h3 := region_split (a := a + BitVec.ofNat 64 (n1 + n2)) (n1 := n3) (n2 := n4) (by omega)
  rw [h3] at hm3
  have hadd : a + BitVec.ofNat 64 (n1 + n2) + BitVec.ofNat 64 n3 =
      a + BitVec.ofNat 64 (n1 + n2 + n3) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rw [hadd] at hm3
  framecalc using hm3

private theorem region_merge4 {a : BitVec 64} {n1 n2 n3 n4 tot : Nat}
    (htot : n1 + n2 + n3 + n4 = tot) (h : tot ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2 ⋆
      region (a + BitVec.ofNat 64 (n1 + n2)) n3 ⋆
      region (a + BitVec.ofNat 64 (n1 + n2 + n3)) n4 ⋆ R) m) :
    (region a tot ⋆ R) m := by
  have hadd : a + BitVec.ofNat 64 (n1 + n2 + n3) =
      a + BitVec.ofNat 64 (n1 + n2) + BitVec.ofNat 64 n3 := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rw [hadd] at hm
  have h3 := region_split (a := a + BitVec.ofNat 64 (n1 + n2)) (n1 := n3) (n2 := n4) (by omega)
  have hm1 : (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2 ⋆
      (region (a + BitVec.ofNat 64 (n1 + n2)) n3 ⋆
        region (a + BitVec.ofNat 64 (n1 + n2) + BitVec.ofNat 64 n3) n4) ⋆ R) m := by framecalc
  rw [← h3] at hm1
  exact region_merge3 (a := a) (n1 := n1) (n2 := n2) (n3 := n3 + n4) (tot := tot)
    (by omega) h hm1

private theorem region_sep_to_array64 {a : BitVec 64} (k : Nat) (hk : 8 * k ≤ 2 ^ 64)
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (region a (8 * k) ⋆ F) m) :
    ∃ xs : List (BitVec 64), xs.length = k ∧ (array (t := i64) a xs ⋆ F) m := by
  rw [sep_iff] at hm
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := hm
  obtain ⟨xs, hlen, hxs⟩ := region_to_array64 k hk h1
  rw [array64_eq_array] at hxs
  exact ⟨xs, hlen, sep_iff.mpr ⟨m1, m2, hu, hd, hxs, h2⟩⟩

/-! ## 1. WP Proof for `bvp1_eval_model_bytes` -/

private theorem eval_need_le {nv nn workLen : Nat} {workCap padBv : BitVec 64}
    (hnv_n : (BitVec.ofNat 32 nv).toNat = nv) (hnn_n : (BitVec.ofNat 32 nn).toNat = nn)
    (hnvnn_fit : (nv + nn) * 8 < 2 ^ 64)
    (hwcap : workCap.toNat = workLen) (hpad_le : padBv.toNat ≤ workLen)
    (hc : ¬ (workCap - padBv).toNat <
      ((BitVec.setWidth 64 (BitVec.ofNat 32 nv) +
        BitVec.setWidth 64 (BitVec.ofNat 32 nn)) <<< OfNat.ofNat 3 : BitVec 64).toNat) :
    8 * nv + 8 * nn ≤ workLen - padBv.toNat := by
  have hneed_eq : ((BitVec.setWidth 64 (BitVec.ofNat 32 nv) +
      BitVec.setWidth 64 (BitVec.ofNat 32 nn)) <<< (3 : Nat) : BitVec 64).toNat =
      8 * nv + 8 * nn := by
    have hsum : (BitVec.setWidth 64 (BitVec.ofNat 32 nv) +
        BitVec.setWidth 64 (BitVec.ofNat 32 nn)).toNat = nv + nn := by
      rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
        hnv_n, hnn_n, Nat.mod_eq_of_lt (by omega : nv < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : nn < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_shiftLeft, hsum, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hnvnn_fit]; omega
  have havail_eq : (workCap - padBv).toNat = workLen - padBv.toNat := by bv_omega
  have h1 : ((BitVec.setWidth 64 (BitVec.ofNat 32 nv) +
      BitVec.setWidth 64 (BitVec.ofNat 32 nn)) <<< OfNat.ofNat 3 : BitVec 64).toNat ≤
      (workCap - padBv).toNat := by omega
  change ((BitVec.setWidth 64 (BitVec.ofNat 32 nv) +
      BitVec.setWidth 64 (BitVec.ofNat 32 nn)) <<< (3 : Nat) : BitVec 64).toNat ≤ _ at h1
  rw [hneed_eq, havail_eq] at h1; exact h1

private theorem eval_valsPtr_eq (workPtr padBv : BitVec 64) {nv : Nat}
    (hnv_n : (BitVec.ofNat 32 nv).toNat = nv)
    (hfit : padBv.toNat + 8 * nv < 2 ^ 64) :
    workPtr + padBv = workPtr + BitVec.ofNat 64 padBv.toNat ∧
    workPtr + padBv + (BitVec.setWidth 64 (BitVec.ofNat 32 nv) <<< (3 : Nat)) =
      workPtr + BitVec.ofNat 64 (padBv.toNat + 8 * nv) := by
  have hwb : workPtr + padBv = workPtr + BitVec.ofNat 64 padBv.toNat := by
    congr 1; apply BitVec.eq_of_toNat_eq; simp
  refine ⟨hwb, ?_⟩
  rw [hwb, BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  have hsh : (BitVec.setWidth 64 (BitVec.ofNat 32 nv) <<< (3 : Nat)).toNat = 8 * nv := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, hnv_n,
      Nat.mod_eq_of_lt (by omega : nv < 2 ^ 64), Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : nv * 8 < 2 ^ 64)]; omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hsh,
    Nat.mod_eq_of_lt (by omega : padBv.toNat < 2 ^ 64), Nat.mod_eq_of_lt hfit]

private theorem eval_work_split {progPtr modelPtr workPtr padBv : BitVec 64}
    {progBs modelBs workBs : List UInt8} {nv nn : Nat} {R : Mem 64 → Prop} {mem : Mem 64}
    (hwfit : workBs.length < 2 ^ 40) (hpad_le : padBv.toNat ≤ workBs.length)
    (hneed_le : 8 * nv + 8 * nn ≤ workBs.length - padBv.toNat)
    (hnv_n : (BitVec.ofNat 32 nv).toNat = nv)
    (hm : (bytes progPtr progBs ⋆ bytes modelPtr modelBs ⋆ bytes workPtr workBs ⋆ R) mem) :
    ∃ (vs0 vals0 : List (BitVec 64)),
      vs0.length = nv ∧ vals0.length = nn ∧
      (bytes progPtr progBs ⋆ bytes modelPtr modelBs ⋆
        array (t := i64) (workPtr + padBv) vs0 ⋆
        (array (t := i64)
            (workPtr + padBv + (BitVec.setWidth 64 (BitVec.ofNat 32 nv) <<< (3 : Nat))) vals0 ⋆
          region workPtr padBv.toNat ⋆
          region (workPtr + BitVec.ofNat 64 (padBv.toNat + 8 * nv + 8 * nn))
            (workBs.length - padBv.toNat - 8 * nv - 8 * nn) ⋆ R)) mem := by
  let tailLen := workBs.length - padBv.toNat - 8 * nv - 8 * nn
  have htotW : padBv.toNat + 8 * nv + 8 * nn + tailLen = workBs.length := by omega
  have hmReg : (region workPtr (padBv.toNat + 8 * nv + 8 * nn + tailLen) ⋆
      (bytes progPtr progBs ⋆ bytes modelPtr modelBs ⋆ R)) mem := by
    rw [htotW]
    exact sep_mono (P := bytes workPtr workBs) (fun _ hx => bytes_to_region hx) (by framecalc)
  have hmS := region_split4 (a := workPtr) (n1 := padBv.toNat) (n2 := 8 * nv)
    (n3 := 8 * nn) (n4 := tailLen) (by omega) hmReg
  obtain ⟨vs0, hvs0Len, hmS1⟩ :=
    region_sep_to_array64 nv (by omega) (m := mem)
      (a := workPtr + BitVec.ofNat 64 padBv.toNat)
      (F := region workPtr padBv.toNat ⋆
        region (workPtr + BitVec.ofNat 64 (padBv.toNat + 8 * nv)) (8 * nn) ⋆
        region (workPtr + BitVec.ofNat 64 (padBv.toNat + 8 * nv + 8 * nn)) tailLen ⋆
        (bytes progPtr progBs ⋆ bytes modelPtr modelBs ⋆ R))
      (by framecalc using hmS)
  obtain ⟨vals0, hvals0Len, hmS2⟩ :=
    region_sep_to_array64 nn (by omega) (m := mem)
      (a := workPtr + BitVec.ofNat 64 (padBv.toNat + 8 * nv))
      (F := array (t := i64) (workPtr + BitVec.ofNat 64 padBv.toNat) vs0 ⋆
        region workPtr padBv.toNat ⋆
        region (workPtr + BitVec.ofNat 64 (padBv.toNat + 8 * nv + 8 * nn)) tailLen ⋆
        (bytes progPtr progBs ⋆ bytes modelPtr modelBs ⋆ R))
      (by framecalc using hmS1)
  have ⟨hwb_eq, hvalsPtr_eq⟩ := eval_valsPtr_eq workPtr padBv hnv_n (by omega)
  refine ⟨vs0, vals0, hvs0Len, hvals0Len, ?_⟩
  rw [hvalsPtr_eq, hwb_eq]; framecalc using hmS2

private theorem eval_work_repack (progPtr modelPtr workPtr padBv : BitVec 64)
    (progBs modelBs : List UInt8) {workLen nv nn : Nat}
    (vs' vals' : List (BitVec 64)) (R : Mem 64 → Prop) {m' : Mem 64}
    (hwfit : workLen < 2 ^ 40) (hpad_le : padBv.toNat ≤ workLen)
    (hneed_le : 8 * nv + 8 * nn ≤ workLen - padBv.toNat)
    (hnv_n : (BitVec.ofNat 32 nv).toNat = nv)
    (hvl1 : vs'.length = nv) (hvl2 : vals'.length = nn)
    (hm' : (bytes progPtr progBs ⋆ bytes modelPtr modelBs ⋆
      array (t := i64) (workPtr + padBv) vs' ⋆
      array (t := i64)
        (workPtr + padBv + (BitVec.setWidth 64 (BitVec.ofNat 32 nv) <<< (3 : Nat))) vals' ⋆
      region workPtr padBv.toNat ⋆
      region (workPtr + BitVec.ofNat 64 (padBv.toNat + 8 * nv + 8 * nn))
        (workLen - padBv.toNat - 8 * nv - 8 * nn) ⋆ R) m') :
    ∃ wb' : List UInt8, wb'.length = workLen ∧
      (bytes progPtr progBs ⋆ bytes modelPtr modelBs ⋆ bytes workPtr wb' ⋆ R) m' := by
  let tailLen := workLen - padBv.toNat - 8 * nv - 8 * nn
  have htotW : padBv.toNat + 8 * nv + 8 * nn + tailLen = workLen := by omega
  have ⟨hwb_eq, hvalsPtr_eq⟩ := eval_valsPtr_eq workPtr padBv hnv_n (by omega)
  rw [hvalsPtr_eq, hwb_eq] at hm'
  have hr1 : (region (workPtr + BitVec.ofNat 64 padBv.toNat) (8 * nv) ⋆
      (array (t := i64) (workPtr + BitVec.ofNat 64 (padBv.toNat + 8 * nv)) vals' ⋆
        region workPtr padBv.toNat ⋆
        region (workPtr + BitVec.ofNat 64 (padBv.toNat + 8 * nv + 8 * nn)) tailLen ⋆
        (bytes progPtr progBs ⋆ bytes modelPtr modelBs ⋆ R))) m' := by
    refine sep_mono (P := array (t := i64) (workPtr + BitVec.ofNat 64 padBv.toNat) vs')
      (fun _ hx => ?_) (by framecalc using hm')
    have hb8 : i64.bytes = 8 := rfl
    simpa [hb8, hvl1] using array_to_region (t := i64)
      (by change 8 * vs'.length ≤ 2 ^ 64; omega) hx
  have hr2 : (region (workPtr + BitVec.ofNat 64 (padBv.toNat + 8 * nv)) (8 * nn) ⋆
      (region (workPtr + BitVec.ofNat 64 padBv.toNat) (8 * nv) ⋆
        region workPtr padBv.toNat ⋆
        region (workPtr + BitVec.ofNat 64 (padBv.toNat + 8 * nv + 8 * nn)) tailLen ⋆
        (bytes progPtr progBs ⋆ bytes modelPtr modelBs ⋆ R))) m' := by
    refine sep_mono
      (P := array (t := i64) (workPtr + BitVec.ofNat 64 (padBv.toNat + 8 * nv)) vals')
      (fun _ hx => ?_) (by framecalc using hr1)
    have hb8 : i64.bytes = 8 := rfl
    simpa [hb8, hvl2] using array_to_region (t := i64)
      (by change 8 * vals'.length ≤ 2 ^ 64; omega) hx
  have hmrg := region_merge4 htotW (by omega) (m := m') (by framecalc using hr2)
  obtain ⟨wb', hwbLen, hwbM⟩ := region_sep_elim hmrg
  exact ⟨wb', hwbLen, by framecalc using hwbM⟩

private theorem eval_offs_toNat {nv nc : Nat}
    (hnv_n : (BitVec.ofNat 32 nv).toNat = nv) (hnc_n : (BitVec.ofNat 32 nc).toNat = nc)
    (hfit : 8 + 2 * nv + nc < 2 ^ 40) :
    (8 + (BitVec.setWidth 64 (BitVec.ofNat 32 nv) <<< (1 : Nat)) : BitVec 64).toNat =
      cwordsOff nv ∧
    (8 + (BitVec.setWidth 64 (BitVec.ofNat 32 nv) <<< (1 : Nat)) +
      BitVec.setWidth 64 (BitVec.ofNat 32 nc) : BitVec 64).toNat = nodesOff nv nc := by
  have hcw : (8 + (BitVec.setWidth 64 (BitVec.ofNat 32 nv) <<< (1 : Nat)) : BitVec 64).toNat =
      cwordsOff nv := by
    unfold cwordsOff
    have hsh1 : (BitVec.setWidth 64 (BitVec.ofNat 32 nv) <<< (1 : Nat)).toNat = 2 * nv := by
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, hnv_n,
        Nat.mod_eq_of_lt (by omega : nv < 2 ^ 64), Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by omega : nv * 2 < 2 ^ 64)]; omega
    rw [BitVec.toNat_add, hsh1]; change (8 + 2 * nv) % 2 ^ 64 = _; omega
  refine ⟨hcw, ?_⟩
  unfold nodesOff
  rw [BitVec.toNat_add, hcw, BitVec.toNat_setWidth, hnc_n,
    Nat.mod_eq_of_lt (by omega : nc < 2 ^ 64)]
  unfold cwordsOff; exact Nat.mod_eq_of_lt (by omega)

private theorem nodeValOk_set_step {nodes : BinTree ProgNode} {env : BVExpr.Assignment}
    {vals' : List (BitVec 64)} {idx i : Nat} {res : BitVec 64}
    (hidx : idx = i) (hilt : i < vals'.length)
    (hokPrev : ∀ j < i, NodeValOk nodes env vals' j)
    (hres : match nodes.get? i with
      | some (.bv _ e) => res = BitVec.ofNat 64 (e.eval env).toNat
      | some (.bool e) => res = if e.eval env then 1#64 else 0#64
      | none => True) :
    ∀ j < i + 1, NodeValOk nodes env (vals'.set idx res) j := by
  subst hidx
  intro j hj
  by_cases hji : j = idx
  · subst hji; unfold NodeValOk
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self hilt, Option.getD_some]
    exact hres
  · have hjlt : j < idx := by omega
    have hprev_j := hokPrev j hjlt
    unfold NodeValOk at hprev_j ⊢
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega : idx ≠ j)] at hprev_j ⊢
    exact hprev_j

public theorem bvp1_eval_model_bytes_wp (Γ : Env)
    (hVal : Γ.Has "ev_validate_bvp1" evValidateBvp1Spec)
    (hRd : Γ.Has "ev_rd32" evRd32Spec)
    (hLoad : Γ.Has "ev_load_bvm1" evLoadBvm1Spec)
    (hNode : Γ.Has "ev_node_val" evNodeValSpec) :
    ∀ xs m Q X, evalModelBytesSpec xs m Q X → Func.wp Γ bvp1_eval_model_bytes_body xs m Q X := by
  rintro ⟨progPtr, progLen, modelPtr, modelLen, workPtr, workCap, ⟨⟩⟩ mem Q X
    ⟨progBs, modelBs, workBs, R, hm, hplen, hmlen, hwcap, hpfit, hmfit, hwfit, hQ⟩
  unfold Func.wp bvp1_eval_model_bytes_body
  have hret0 : ∀ workBs' m', workBs'.length = workBs.length →
      (bytes progPtr progBs ⋆ bytes modelPtr modelBs ⋆ bytes workPtr workBs' ⋆ R) m' →
      Q (0#64, ()) m' := fun wb' m' hl hm' =>
    hQ 0#64 wb' m' hl hm' (.inl rfl) (fun h => absurd h (by decide))
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ (hVal (progPtr, progLen, ()) mem _ X
        ⟨progBs, bytes modelPtr modelBs ⋆ bytes workPtr workBs ⋆ R,
          by framecalc, hplen, hpfit, fun ok hok => ?_⟩)
      sym =>
        fsteps_nogrp
        · ftactic => exact hret0 workBs mem rfl hm
        · ftactic => exact hret0 workBs mem rfl hm
        · ftactic => exact hret0 workBs mem rfl hm
        · ftactic =>
            have hvalid64 : ValidBvp1W64 progBs := hok (by assumption)
            obtain ⟨vars, cwords, nodes, prog, hparsed⟩ := validBVP1_parse hvalid64.valid
            have htot := hvalid64.valid.total_len
            have hge32 := hvalid64.valid.len_ge
            refine wp_call_of_spec _ _ (hRd (progPtr, 2, ()) mem _ X
              ⟨progBs, bytes modelPtr modelBs ⋆ bytes workPtr workBs ⋆ R,
                by framecalc, by change 4 * 2 + 4 ≤ _; omega, by omega, ?_⟩)
            c0_hstraight
            refine wp_call_of_spec _ _ (hRd (progPtr, 3, ()) mem _ X
              ⟨progBs, bytes modelPtr modelBs ⋆ bytes workPtr workBs ⋆ R,
                by framecalc, by change 4 * 3 + 4 ≤ _; omega, by omega, ?_⟩)
            c0_hstraight
            refine wp_call_of_spec _ _ (hRd (progPtr, 4, ()) mem _ X
              ⟨progBs, bytes modelPtr modelBs ⋆ bytes workPtr workBs ⋆ R,
                by framecalc, by change 4 * 4 + 4 ≤ _; omega, by omega, ?_⟩)
            c0_hstraight
            refine wp_call_of_spec _ _ (hRd (progPtr, 5, ()) mem _ X
              ⟨progBs, bytes modelPtr modelBs ⋆ bytes workPtr workBs ⋆ R,
                by framecalc, by change 4 * 5 + 4 ≤ _; omega, by omega, ?_⟩)
            have h2m : (2 : BitVec 64).toNat = 2 := rfl
            have h3m : (3 : BitVec 64).toNat = 3 := rfl
            have h4m : (4 : BitVec 64).toNat = 4 := rfl
            have h5m : (5 : BitVec 64).toNat = 5 := rfl
            simp only [h2m, h3m, h4m, h5m]
            let nv := u32At progBs 2
            let nn := u32At progBs 3
            let nc := u32At progBs 4
            let rt := u32At progBs 5
            have hnv_n := bv32_u32At_toNat progBs 2
            have hnn_n := bv32_u32At_toNat progBs 3
            have hnc_n := bv32_u32At_toNat progBs 4
            have hrt_n := bv32_u32At_toNat progBs 5
            let padBv : BitVec 64 := (8 - (workPtr &&& 7)) &&& 7
            have hpad_le : padBv.toNat ≤ 7 := by
              dsimp only [padBv]; rw [BitVec.toNat_and]; exact Nat.and_le_right
            have hpad_le_cap : padBv.toNat ≤ workBs.length := by
              have hnotlt : ¬ workCap.toNat < padBv.toNat := by dsimp only [padBv]; exact hc
              omega
            sym =>
              fsteps_nogrp
              · ftactic => exact hret0 workBs mem rfl hm
              · ftactic =>
                  have hneed_le : 8 * nv + 8 * nn ≤ workBs.length - padBv.toNat :=
                    eval_need_le hnv_n hnn_n (by omega) hwcap hpad_le_cap
                      (by dsimp only [padBv]; exact hc)
                  let tailLen := workBs.length - padBv.toNat - 8 * nv - 8 * nn
                  obtain ⟨vs0, vals0, hvs0Len, hvals0Len, hmLoad⟩ :=
                    eval_work_split hwfit hpad_le_cap hneed_le hnv_n hm
                  refine wp_call_of_spec _ _
                    (hLoad (progPtr, BitVec.ofNat 32 nv, modelPtr, modelLen,
                      workPtr + padBv, ()) mem _ X
                    ⟨progBs, modelBs, vs0, _, hmLoad, hvalid64, hnv_n, hmlen, hmfit, hpfit,
                      by rw [hvs0Len, hnv_n], fun ok vs' m1 hvs'Len hm1 hcons_of_ok => ?_⟩)
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hcons : VarValsConsistent progBs vs' := hcons_of_ok (by assumption)
                        have ⟨hcwOff_eq, hndOff_eq⟩ := eval_offs_toNat hnv_n hnc_n (by omega)
                        -- Main bottom-up evaluation loop: i = 0 .. n_nodes - 1
                        refine wp_loop_inv (ts := [i32])
                          (fun (i, ()) ml => ∃ vals' : List (BitVec 64),
                            vals'.length = nn ∧
                            i.toNat ≤ nn ∧
                            (∀ j < i.toNat, NodeValOk nodes (mkAssignment progBs vs') vals' j) ∧
                            (bytes progPtr progBs ⋆ bytes modelPtr modelBs ⋆
                              array (t := i64) (workPtr + padBv) vs' ⋆
                              array (t := i64)
                                (workPtr + padBv +
                                  (BitVec.setWidth 64 (BitVec.ofNat 32 nv) <<< (3 : Nat))) vals' ⋆
                              region workPtr padBv.toNat ⋆
                              region (workPtr + BitVec.ofNat 64 (padBv.toNat + 8 * nv + 8 * nn))
                                tailLen ⋆ R) ml)
                          (fun (i, ()) _ => nn - i.toNat)
                          (fun J hJ => ?_) (fun J (i, ()) ml hi ih => ?_)
                        · sym =>
                            fsteps
                            tactic =>
                              exact ⟨vals0, hvals0Len, Nat.zero_le _,
                                fun _ h => by simp at h, by framecalc⟩
                        · rcases hi with ⟨vals', hvl, hile, hokPrev, hml⟩
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hnn_lt32 : nn < 2 ^ 32 := by
                                  simpa [u32Bound] using u32At_lt progBs 3
                                have hilt : i.toNat < nn := by
                                  rw [Nat.mod_eq_of_lt hnn_lt32] at hc; omega
                                refine wp_call_of_spec _ _ (hNode (progPtr, _, _, workPtr + padBv,
                                    workPtr + padBv +
                                      (BitVec.setWidth 64 (BitVec.ofNat 32 nv) <<< (3 : Nat)),
                                    i, ()) ml _ X
                                  ⟨progBs, vars, cwords, nodes, prog, vs', vals',
                                    bytes modelPtr modelBs ⋆ region workPtr padBv.toNat ⋆
                                      region
                                        (workPtr + BitVec.ofNat 64 (padBv.toNat + 8 * nv + 8 * nn))
                                        tailLen ⋆ R,
                                    by framecalc, hvalid64, hparsed, hcons, hpfit,
                                    hcwOff_eq, hndOff_eq, hvl, hilt, hokPrev, fun res hres => ?_⟩)
                                have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
                                sym =>
                                  fsteps
                                  · tactic => rw [hi1]; omega
                                  · tactic =>
                                      rename_i mm pk hpkeq hpk hmem
                                      refine ⟨pk, by omega, by rw [hi1]; omega, ?_, by framecalc⟩
                                      rw [hi1, hpkeq]
                                      refine nodeValOk_set_step ?_ (by omega) hokPrev hres
                                      change (padBv.toNat + 8 * i.toNat - padBv.toNat) / 8 =
                                        i.toNat
                                      omega
                            · ftactic =>
                                have hnn_lt32 : nn < 2 ^ 32 := by
                                  simpa [u32Bound] using u32At_lt progBs 3
                                have hrt_lt32 : rt < 2 ^ 32 := by
                                  simpa [u32Bound] using u32At_lt progBs 5
                                have hieq : i.toNat = nn := by
                                  rw [Nat.mod_eq_of_lt hnn_lt32] at hc; omega
                                have hrt_lt : rt < nn := hvalid64.valid.root_lt
                                have hrt_bv : (BitVec.ofNat 32 rt).toNat < vals'.length := by
                                  rw [hrt_n]; omega
                                have hrt_ok := hokPrev rt (by omega)
                                unfold NodeValOk at hrt_ok
                                rw [hparsed.root_get] at hrt_ok; dsimp only at hrt_ok
                                have hsh3 :
                                    (BitVec.setWidth 64 (BitVec.ofNat 32 (u32At progBs 2)) <<<
                                      (3 : Nat)) =
                                    (BitVec.setWidth 64 (BitVec.ofNat 32 (u32At progBs 2)) <<<
                                      OfNat.ofNat 3) := rfl
                                dsimp only [padBv, nv] at hml; rw [hsh3] at hml
                                dsimp only [rt] at hrt_bv
                                sym =>
                                  fsteps
                                  · tactic =>
                                      obtain ⟨wb', hwbLen, hwbM⟩ :=
                                        eval_work_repack progPtr modelPtr workPtr padBv
                                          progBs modelBs vs' vals' R hwfit hpad_le_cap hneed_le
                                          hnv_n (by omega) hvl (m' := ml)
                                          (by rw [← hsh3] at hml; exact hml)
                                      apply hQ 10#64 wb' ml hwbLen hwbM (.inr rfl)
                                      intro _
                                      refine ⟨prog, mkAssignment progBs vs', hparsed.parse_eq, ?_⟩
                                      have hidx_rt : ((8#64 - (workPtr &&& 7#64) &&& 7#64).toNat +
                                          8 * (u32At progBs 5 % 2 ^ 32) -
                                          (8 - (workPtr &&& 7) &&& 7).toNat) / 8 = rt := by
                                        change (padBv.toNat + 8 * (rt % 2 ^ 32) - padBv.toNat) /
                                          8 = rt
                                        rw [Nat.mod_eq_of_lt hrt_lt32]; omega
                                      have hval_rt : vals'.getD rt 0#64 = 1#64 := by
                                        have hge : vals'.getD
                                            (((8#64 - (workPtr &&& 7#64) &&& 7#64).toNat +
                                              8 * (u32At progBs 5 % 2 ^ 32) -
                                              (8 - (workPtr &&& 7) &&& 7).toNat) / 8)
                                            0#64 = 1#64 := by
                                          rw [List.getD_eq_getElem?_getD,
                                            List.getElem?_eq_getElem (by omega), Option.getD_some]
                                          exact hc
                                        rw [hidx_rt] at hge; exact hge
                                      rw [hval_rt] at hrt_ok
                                      rcases Bool.eq_false_or_eq_true
                                          (prog.eval (mkAssignment progBs vs'))
                                        with hev | hev
                                      · exact hev
                                      · rw [hev] at hrt_ok; exact absurd hrt_ok (by decide)
                                  · tactic =>
                                      obtain ⟨wb', hwbLen, hwbM⟩ :=
                                        eval_work_repack progPtr modelPtr workPtr padBv
                                          progBs modelBs vs' vals' R hwfit hpad_le_cap hneed_le
                                          hnv_n (by omega) hvl (m' := ml)
                                          (by rw [← hsh3] at hml; exact hml)
                                      exact hret0 wb' ml hwbLen hwbM
                    · ftactic =>
                        obtain ⟨wb', hwbLen, hwbM⟩ :=
                          eval_work_repack progPtr modelPtr workPtr padBv
                            progBs modelBs vs' vals0 R hwfit hpad_le_cap hneed_le
                            hnv_n (by omega) hvals0Len (m' := m1) (by framecalc)
                        exact hret0 wb' m1 hwbLen hwbM
        · ftactic => exact hret0 workBs mem rfl hm

/-! ## 2. Paradigm-C Wasm-SFI Soundness Proof for `bvprop_solve_bytes` (`0` Solver WP LOC!) -/

private theorem wasm_region_slice_bytes {memBase : BitVec 64} (off len cap : Nat)
    (hfit : off + len ≤ cap) (hcap : cap ≤ 2 ^ 64)
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (region memBase cap ⋆ F) m) :
    ∃ bs : List UInt8, bs.length = len ∧
      (bytes (memBase + BitVec.ofNat 64 off) bs ⋆
        (region memBase off ⋆
          region (memBase + BitVec.ofNat 64 (off + len)) (cap - off - len) ⋆ F)) m := by
  have htot : off + len + (cap - off - len) = cap := by omega
  have hmS := region_split3 (a := memBase) (n1 := off) (n2 := len) (n3 := cap - off - len)
    (by omega) (by rw [htot]; exact hm)
  obtain ⟨bs, hlen, hmB⟩ := region_sep_elim (M := m)
    (a := memBase + BitVec.ofNat 64 off) (n := len)
    (F := region memBase off ⋆
      region (memBase + BitVec.ofNat 64 (off + len)) (cap - off - len) ⋆ F)
    (by framecalc using hmS)
  exact ⟨bs, hlen, hmB⟩

private theorem wasm_region_unslice_bytes {memBase : BitVec 64} (off cap : Nat)
    (bs : List UInt8) (hfit : off + bs.length ≤ cap) (hcap : cap ≤ 2 ^ 64)
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes (memBase + BitVec.ofNat 64 off) bs ⋆
      (region memBase off ⋆
        region (memBase + BitVec.ofNat 64 (off + bs.length))
          (cap - off - bs.length) ⋆ F)) m) :
    (region memBase cap ⋆ F) m := by
  have htot : off + bs.length + (cap - off - bs.length) = cap := by omega
  have hmR : (region (memBase + BitVec.ofNat 64 off) bs.length ⋆
      (region memBase off ⋆
        region (memBase + BitVec.ofNat 64 (off + bs.length)) (cap - off - bs.length) ⋆ F)) m :=
    sep_mono (P := bytes (memBase + BitVec.ofNat 64 off) bs)
      (fun _ hx => bytes_to_region hx) hm
  exact region_merge3 htot hcap (by framecalc using hmR)

private theorem wasm_mem_copy_prep {vmCtx memBase memLen memCap progPtr workPtr : BitVec 64}
    {progBs workBs : List UInt8} {R : Mem 64 → Prop} {mem : Mem 64}
    (hLenLeCap : memLen.toNat ≤ memCap.toNat)
    (hFrame : (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
      cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆
      (bytes progPtr progBs ⋆ bytes workPtr workBs ⋆ R)) mem)
    (hfit : 16384 + progBs.length ≤ memCap.toNat) :
    ∃ (dstBs : List UInt8) (Fc : Mem 64 → Prop),
      dstBs.length = progBs.length ∧
      (bytes (memBase + 16384) dstBs ⋆ bytes progPtr progBs ⋆ Fc) mem ∧
      ∀ m1, (bytes (memBase + 16384) progBs ⋆ bytes progPtr progBs ⋆ Fc) m1 →
        WasmMemInv true vmCtx memBase memLen memCap
          (bytes progPtr progBs ⋆ bytes workPtr workBs ⋆ R) m1 := by
  have hmPre : (region memBase memCap.toNat ⋆
      (bytes progPtr progBs ⋆
        (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
          cell64 (vmCtx + 16#64) memCap ⋆ bytes workPtr workBs ⋆ R))) mem := by
    framecalc using hFrame
  obtain ⟨dstBs, hdstLen, hmC1⟩ :=
    wasm_region_slice_bytes 16384 progBs.length memCap.toNat hfit (Nat.le_of_lt memCap.isLt) hmPre
  have h16384 : memBase + BitVec.ofNat 64 16384 = memBase + (16384 : BitVec 64) := rfl
  refine ⟨dstBs,
    region memBase 16384 ⋆
      region (memBase + BitVec.ofNat 64 (16384 + progBs.length))
        (memCap.toNat - 16384 - progBs.length) ⋆
      (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
        cell64 (vmCtx + 16#64) memCap ⋆ bytes workPtr workBs ⋆ R),
    hdstLen, by rw [← h16384]; framecalc using hmC1, fun m1 hm1 => ?_⟩
  have hm1Reg := wasm_region_unslice_bytes 16384 memCap.toNat progBs hfit
    (Nat.le_of_lt memCap.isLt) (m := m1) (by rw [h16384]; framecalc using hm1)
  unfold WasmMemInv; simp only [ite_true]
  exact ⟨hLenLeCap, by framecalc using hm1Reg⟩

private theorem wp_load_cell64_eq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ptr addr v : BitVec 64} {F : Mem 64 → Prop} {mem : Mem 64}
    (haddr : addr = ptr) (hm : (cell64 ptr v ⋆ F) mem)
    {k : BitVec 64 → Expr Val Cont rs}
    (hk : wp Γ Q X (k v) mem) :
    wp Γ Q X (.load i64 (.var addr) k) mem := by
  subst haddr; sym => fsteps; tactic => exact hk

private theorem wasm_mem_eval_prep
    {vmCtx memBase memLen' memCap progPtr progLen workPtr : BitVec 64}
    (wLen : BitVec 32) {progBs workBs : List UInt8} {R : Mem 64 → Prop} {m2 : Mem 64}
    (hWmem2 : WasmMemInv true vmCtx memBase memLen' memCap
      (bytes progPtr progBs ⋆ bytes workPtr workBs ⋆ R) m2)
    (hout_eq : (16384 + ((progLen + 7) &&& ~~~7)).toNat =
      16384 + ((progLen + 7) &&& ~~~7).toNat)
    (hfit : (16384 + ((progLen + 7) &&& ~~~7).toNat) + wLen.toNat ≤ memCap.toNat) :
    ∃ (modelBs : List UInt8) (Fe : Mem 64 → Prop),
      modelBs.length = wLen.toNat ∧
      (bytes progPtr progBs ⋆
        bytes (memBase + (16384 + ((progLen + 7) &&& ~~~7))) modelBs ⋆
        bytes workPtr workBs ⋆ Fe) m2 ∧
      ∀ (wb' : List UInt8) (m3 : Mem 64),
        (bytes progPtr progBs ⋆
          bytes (memBase + (16384 + ((progLen + 7) &&& ~~~7))) modelBs ⋆
          bytes workPtr wb' ⋆ Fe) m3 →
        WasmMemInv true vmCtx memBase memLen' memCap
          (bytes progPtr progBs ⋆ bytes workPtr wb' ⋆ R) m3 := by
  unfold WasmMemInv at hWmem2
  simp only [ite_true] at hWmem2
  rcases hWmem2 with ⟨hLen2Cap, hFrame2⟩
  let off := 16384 + ((progLen + 7) &&& ~~~7).toNat
  have hm2Pre : (region memBase memCap.toNat ⋆
      (bytes progPtr progBs ⋆ bytes workPtr workBs ⋆
        (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen' ⋆
          cell64 (vmCtx + 16#64) memCap ⋆ R))) m2 := by
    framecalc using hFrame2
  obtain ⟨modelBs, hmodLen, hmE1⟩ :=
    wasm_region_slice_bytes off wLen.toNat memCap.toNat hfit (Nat.le_of_lt memCap.isLt) hm2Pre
  have houtPtr_eq : memBase + (16384 + ((progLen + 7) &&& ~~~7)) =
      memBase + BitVec.ofNat 64 off := by
    have h1 : (16384 + ((progLen + 7) &&& ~~~7) : BitVec 64) = BitVec.ofNat 64 off := by
      apply BitVec.eq_of_toNat_eq
      rw [hout_eq, BitVec.toNat_ofNat]
      dsimp only [off]
      rw [Nat.mod_eq_of_lt (by have := memCap.isLt; omega)]
    rw [h1]
  refine ⟨modelBs,
    region memBase off ⋆
      region (memBase + BitVec.ofNat 64 (off + wLen.toNat)) (memCap.toNat - off - wLen.toNat) ⋆
      (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen' ⋆
        cell64 (vmCtx + 16#64) memCap ⋆ R),
    hmodLen, by rw [houtPtr_eq]; framecalc using hmE1, fun wb' m3 hm3 => ?_⟩
  rw [houtPtr_eq, ← hmodLen] at hm3
  have hm3Reg := wasm_region_unslice_bytes off memCap.toNat modelBs
    (by rw [hmodLen]; exact hfit) (Nat.le_of_lt memCap.isLt) (m := m3) (by framecalc using hm3)
  unfold WasmMemInv; simp only [ite_true]
  exact ⟨hLen2Cap, by framecalc using hm3Reg⟩

public theorem bvprop_solve_bytes_wp (Γ : Env)
    (hCopy : Γ.Has "ev_copy_bytes" evCopyBytesSpec)
    (hWasm : Γ.Has "bvprop_wasm_solve" wasmI32x3GuestSpec)
    (hEval : Γ.Has "bvp1_eval_model_bytes" evalModelBytesSpec) :
    ∀ xs m Q X, bvpropSolveBytesSpec xs m Q X → Func.wp Γ bvprop_solve_bytes_body xs m Q X := by
  rintro ⟨progPtr, progLen, vmCtx, workPtr, workCap, wasmFuel, ⟨⟩⟩ mem Q X
    ⟨progBs, workBs, memBase, memLen, memCap, R, hWmem, hplen, hwcap, hpfit, hwfit, hQ⟩
  have hWmem0 := hWmem
  unfold WasmMemInv at hWmem
  simp only [ite_true] at hWmem
  rcases hWmem with ⟨hLenLeCap, hFrame⟩
  change (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
    cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆
    (bytes progPtr progBs ⋆ bytes workPtr workBs ⋆ R)) mem at hFrame
  have hret0_init : Q (0#64, ()) mem :=
    hQ 0#64 workBs mem rfl ⟨memLen, hWmem0⟩ (.inl rfl) (fun h => absurd h (by decide))
  unfold Func.wp bvprop_solve_bytes_body
  c0_hstraight; refine wp_jnz_of (fun _ => hret0_init) (fun _ => ?_)
  c0_hstraight; refine wp_jnz_of (fun _ => hret0_init) (fun _ => ?_)
  c0_hstraight; refine wp_jnz_of (fun _ => hret0_init) (fun _ => ?_)
  c0_hstraight; refine wp_jnz_of (fun _ => hret0_init) (fun _ => ?_)
  c0_hstraight; refine wp_jnz_of (fun _ => hret0_init) (fun hpHi => ?_)
  c0_hstraight
  refine wp_load_cell64_eq (BitVec.add_zero vmCtx)
    (F := cell64 (vmCtx + 8#64) memLen ⋆ cell64 (vmCtx + 16#64) memCap ⋆
      region memBase memCap.toNat ⋆ (bytes progPtr progBs ⋆ bytes workPtr workBs ⋆ R))
    (by framecalc using hFrame) ?_
  c0_hstraight
  refine wp_load_cell64_eq rfl
    (F := cell64 vmCtx memBase ⋆ cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆
      (bytes progPtr progBs ⋆ bytes workPtr workBs ⋆ R))
    (by framecalc using hFrame) ?_
  c0_hstraight
  refine wp_load_cell64_eq rfl
    (F := cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆ region memBase memCap.toNat ⋆
      (bytes progPtr progBs ⋆ bytes workPtr workBs ⋆ R))
    (by framecalc using hFrame) ?_
  c0_hstraight; refine wp_jnz_of (fun _ => hret0_init) (fun _ => ?_)
  c0_hstraight; refine wp_jnz_of (fun _ => hret0_init) (fun _ => ?_)
  c0_hstraight; refine wp_jnz_of (fun _ => hret0_init) (fun _ => ?_)
  c0_hstraight; refine wp_jnz_of (fun _ => hret0_init) (fun hfit => ?_)
  have hp_le : progBs.length ≤ 16777216 := by
    change BitVec.ult 16777216#64 progLen = false at hpHi
    rw [BitVec.ult_eq_decide_lt, decide_eq_false_iff_not] at hpHi
    change ¬ ((16777216#64).toNat < progLen.toNat) at hpHi
    have h16m : (16777216#64).toNat = 16777216 := rfl
    omega
  have hal_eq :
      ((progLen + 7) &&& ~~~(7 : BitVec 64)).toNat = ((progBs.length + 7) / 8) * 8 := by
    rw [align8_bv64_toNat (by omega), hplen]
  have hal_ge : progBs.length ≤ ((progLen + 7) &&& ~~~7).toNat := by rw [hal_eq]; omega
  have hal_le : ((progLen + 7) &&& ~~~7).toNat ≤ progBs.length + 7 := by rw [hal_eq]; omega
  let progAl := ((progLen + 7) &&& ~~~7).toNat
  have hmem_fit : 16384 + progAl + 16384 ≤ memLen.toNat := by
    change BitVec.ult memLen (16384 + ((progLen + 7) &&& ~~~7) + 16384) = false at hfit
    rw [BitVec.ult_eq_decide_lt, decide_eq_false_iff_not] at hfit
    change ¬ (memLen.toNat < (16384 + ((progLen + 7) &&& ~~~7) + 16384).toNat) at hfit
    have h1 : (16384 + ((progLen + 7) &&& ~~~7) + 16384).toNat = 16384 + progAl + 16384 := by
      dsimp only [progAl]; bv_omega
    omega
  obtain ⟨dstBs, Fc, hdstLen, hmC, hRepackC⟩ :=
    wasm_mem_copy_prep hLenLeCap hFrame (by omega)
  c0_hstraight
  refine wp_call_of_spec _ _ (hCopy (memBase + 16384, progPtr, progLen, ()) mem _ X
    ⟨dstBs, progBs, Fc, hmC, by omega, hplen, by omega, fun m1 hm1 => ?_⟩)
  c0_hstraight
  refine wp_call_of_spec _ _ (hWasm (vmCtx, wasmFuel, 16384#32, _, 16384#32, ()) m1 _ X
    ⟨memBase, memLen, memCap, (bytes progPtr progBs ⋆ bytes workPtr workBs ⋆ R),
      hRepackC m1 hm1, fun ys m2 hWpost => ?_⟩)
  rcases ys with ⟨wSt, wRem, wLen, ⟨⟩⟩
  unfold WasmPost at hWpost
  rcases hWpost with ⟨_, _, memLen', _hLenGrow, hWmem2⟩
  have hret0_m2 : Q (0#64, ()) m2 :=
    hQ 0#64 workBs m2 rfl ⟨memLen', hWmem2⟩ (.inl rfl) (fun h => absurd h (by decide))
  c0_hstraight; refine wp_jnz_of (fun _ => hret0_m2) (fun _ => ?_)
  c0_hstraight; refine wp_jnz_of (fun _ => hret0_m2) (fun _ => ?_)
  c0_hstraight; refine wp_jnz_of (fun _ => hret0_m2) (fun hwHi => ?_)
  have hwLen_le : wLen.toNat ≤ 16384 := by
    change BitVec.ult 16384#64 (BitVec.setWidth 64 wLen) = false at hwHi
    rw [BitVec.ult_eq_decide_lt, decide_eq_false_iff_not] at hwHi
    bv_omega
  have hout_eq : (16384 + ((progLen + 7) &&& ~~~7)).toNat = 16384 + progAl := by
    dsimp only [progAl]; bv_omega
  have hLen2Cap : memLen'.toNat ≤ memCap.toNat := by
    unfold WasmMemInv at hWmem2; simp only [ite_true] at hWmem2; exact hWmem2.1
  obtain ⟨modelBs, Fe, hmodLen, hmE, hRepackE⟩ :=
    wasm_mem_eval_prep wLen hWmem2 hout_eq (by omega)
  c0_hstraight
  refine wp_call_of_spec _ _ (hEval (progPtr, progLen,
      memBase + (16384 + ((progLen + 7) &&& ~~~7)), BitVec.setWidth 64 wLen,
      workPtr, workCap, ()) m2 _ X
    ⟨progBs, modelBs, workBs, Fe, hmE, hplen,
      by
        rw [BitVec.toNat_setWidth,
          Nat.mod_eq_of_lt (by have := wLen.isLt; omega), hmodLen],
      hwcap, hpfit, by omega, hwfit, fun ret wb' m3 hwbLen hm3 hret01 hsat => ?_⟩)
  c0_hstraight
  exact hQ ret wb' m3 hwbLen ⟨memLen', hRepackE wb' m3 hm3⟩ hret01 hsat

/-! ## 3. Canonical `ModuleOk bvpropHostEnv bvpropHostModule` (`<= std3`) -/

public section

/-- Specification table for the `18` host C0 functions in `PropSls.Host.fns`. -/
@[expose] def bvpropHostOnlySpecs : List SpecEntry :=
  [ ⟨"ev_rd32", [i64, i64], [i32], evRd32Spec, true⟩
  , ⟨"ev_mask64", [i32], [i64], evMask64Spec, true⟩
  , ⟨"ev_rotl64", [i64, i32, i32], [i64], evRotl64Spec, true⟩
  , ⟨"ev_rotr64", [i64, i32, i32], [i64], evRotr64Spec, true⟩
  , ⟨"ev_ashr64", [i64, i32, i64], [i64], evAshr64Spec, true⟩
  , ⟨"ev_rev64", [i64, i32], [i64], evRev64Spec, true⟩
  , ⟨"ev_clz64", [i64, i32], [i64], evClz64Spec, true⟩
  , ⟨"ev_cpop64", [i64, i32], [i64], evCpop64Spec, true⟩
  , ⟨"ev_validate_bvp1", [i64, i64], [Ty.bool], evValidateBvp1Spec, true⟩
  , ⟨"ev_load_bvm1", [i64, i32, i64, i64, i64], [Ty.bool], evLoadBvm1Spec, true⟩
  , ⟨"ev_bv_bin", [i32, i32, i64, i64], [i64], evBvBinSpec, true⟩
  , ⟨"ev_bv_un", [i32, i32, i64, i32], [i64], evBvUnSpec, true⟩
  , ⟨"ev_node_bv", [i64, i64, i64, i64, i64, i32], [i64], evNodeBvSpec, true⟩
  , ⟨"ev_node_bool", [i64, i64, i64, i32], [i64], evNodeBoolSpec, true⟩
  , ⟨"ev_node_val", [i64, i64, i64, i64, i64, i32], [i64], evNodeValSpec, true⟩
  , ⟨"bvp1_eval_model_bytes", [i64, i64, i64, i64, i64, i64], [i64], evalModelBytesSpec, true⟩
  , ⟨"ev_copy_bytes", [i64, i64, i64], [], evCopyBytesSpec, true⟩
  , ⟨"bvprop_solve_bytes", [i64, i64, i64, i64, i64, i64], [i64], bvpropSolveBytesSpec, true⟩
  ]

/-- Wasm SFI guest extern row (`0` solver WP LOC). -/
@[expose] def bvpropGuestRow : SpecEntry :=
  ⟨"bvprop_wasm_solve", [i64, i64, i32, i32, i32], [i32, i64, i32], wasmI32x3GuestSpec, true⟩

/-- Full specification table for `bvpropHostModule` (`Validate` + `PropSls.Host` + Wasm extern). -/
@[expose] def bvpropFullSpecs : List SpecEntry :=
  Spec.Validate.specs ++ bvpropHostOnlySpecs ++ [bvpropGuestRow]

/-- Canonical verified environment for `bvpropHostModule`. -/
@[expose] def bvpropHostEnv : Env :=
  Env.ofTable bvpropFullSpecs

end

private theorem bvpropFullSpecs_nodup : (bvpropFullSpecs.map SpecEntry.name).Nodup := by
  show ([ "bv_read_u32", "bv_count_atoms", "bv_validate_node", "bv_validate",
    "ev_rd32", "ev_mask64", "ev_rotl64", "ev_rotr64", "ev_ashr64", "ev_rev64",
    "ev_clz64", "ev_cpop64", "ev_validate_bvp1", "ev_load_bvm1", "ev_bv_bin",
    "ev_bv_un", "ev_node_bv", "ev_node_bool", "ev_node_val",
    "bvp1_eval_model_bytes", "ev_copy_bytes", "bvprop_solve_bytes",
    "bvprop_wasm_solve" ] : List String).Nodup
  decide

private theorem bvpropHostModule_checkAcyclic : bvpropHostModule.checkAcyclic = true := by
  decide

private theorem bvpropHostEnv_row (i : Nat) (e : SpecEntry)
    (hi : bvpropFullSpecs[i]? = some e := by rfl)
    (hX : Spec.XFree e.spec := by xfree) :
    bvpropHostEnv.Has e.name e.spec :=
  fun xs m Q X h =>
    Env.ofTable_of_mem (List.mem_of_getElem? hi) bvpropFullSpecs_nodup (by
      unfold SpecEntry.eff; split
      · exact hX _ _ _ _ _ h
      · exact h)

private theorem allFns_of_forall4 {P : Fn → Prop} :
    ∀ fs : List Fn, (∀ f ∈ fs, P f) → AllFns P fs
  | [], _ => trivial
  | f :: fs, h => ⟨h f List.mem_cons_self, allFns_of_forall4 fs fun g hg => h g (.tail _ hg)⟩

private theorem tableImpl_append_trailing4 {Γ : Env} :
    ∀ {fs : List Fn} {rs extra : List SpecEntry},
      rs.map SpecEntry.sig = fs.map Fn.sig →
      TableImpl Γ fs rs → TableImpl Γ fs (rs ++ extra)
  | [], [], _, _, _ => trivial
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | _ :: _, _ :: _, _, h, ⟨h0, hrest⟩ =>
      ⟨h0, tableImpl_append_trailing4 (List.cons.inj h).2 hrest⟩

/-- Top-level `ModuleOk` theorem for the Paradigm-C `bvpropHostModule`
(`<= std3`, `0` solver WP LOC). -/
public theorem bvpropHostModule_ok :
    ModuleOk bvpropHostEnv bvpropHostModule := by
  have hValSat : bvpropHostEnv.Sat Spec.Validate.specs :=
    Env.Sat.ofTable bvpropFullSpecs_nodup fun e he =>
      List.mem_append_left _ (List.mem_append_left _ he)
  have hVal : TableImpl bvpropHostEnv Src.Validate.fns Spec.Validate.specs :=
    Bitblast.Proofs.Validate.cert bvpropHostEnv (Env.Sat.nil _) hValSat
  have hBvVal : bvpropHostEnv.Has "bv_validate" bvValidateSpec :=
    Spec.Validate.has_bv_validate hValSat
  have hRd : bvpropHostEnv.Has "ev_rd32" evRd32Spec := bvpropHostEnv_row 4 _
  have hMask : bvpropHostEnv.Has "ev_mask64" evMask64Spec := bvpropHostEnv_row 5 _
  have hRotl : bvpropHostEnv.Has "ev_rotl64" evRotl64Spec := bvpropHostEnv_row 6 _
  have hRotr : bvpropHostEnv.Has "ev_rotr64" evRotr64Spec := bvpropHostEnv_row 7 _
  have hAshr : bvpropHostEnv.Has "ev_ashr64" evAshr64Spec := bvpropHostEnv_row 8 _
  have hRev : bvpropHostEnv.Has "ev_rev64" evRev64Spec := bvpropHostEnv_row 9 _
  have hClz : bvpropHostEnv.Has "ev_clz64" evClz64Spec := bvpropHostEnv_row 10 _
  have hCpop : bvpropHostEnv.Has "ev_cpop64" evCpop64Spec := bvpropHostEnv_row 11 _
  have hEvVal : bvpropHostEnv.Has "ev_validate_bvp1" evValidateBvp1Spec := bvpropHostEnv_row 12 _
  have hLoad : bvpropHostEnv.Has "ev_load_bvm1" evLoadBvm1Spec := bvpropHostEnv_row 13 _
  have hBin : bvpropHostEnv.Has "ev_bv_bin" evBvBinSpec := bvpropHostEnv_row 14 _
  have hUn : bvpropHostEnv.Has "ev_bv_un" evBvUnSpec := bvpropHostEnv_row 15 _
  have hNodeBv : bvpropHostEnv.Has "ev_node_bv" evNodeBvSpec := bvpropHostEnv_row 16 _
  have hNodeBool : bvpropHostEnv.Has "ev_node_bool" evNodeBoolSpec := bvpropHostEnv_row 17 _
  have hNode : bvpropHostEnv.Has "ev_node_val" evNodeValSpec := bvpropHostEnv_row 18 _
  have hEval : bvpropHostEnv.Has "bvp1_eval_model_bytes" evalModelBytesSpec :=
    bvpropHostEnv_row 19 _
  have hCopy : bvpropHostEnv.Has "ev_copy_bytes" evCopyBytesSpec := bvpropHostEnv_row 20 _
  have hWasm : bvpropHostEnv.Has "bvprop_wasm_solve" wasmI32x3GuestSpec :=
    bvpropHostEnv_row 22 _
  have hHostOnly : TableImpl bvpropHostEnv Host.fns bvpropHostOnlySpecs := by
    simp only [Host.fns, Host.bvprop_fns, bvpropHostOnlySpecs]
    refine ⟨⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => ev_rd32_wp bvpropHostEnv xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => ev_mask64_wp bvpropHostEnv xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => ev_rotl64_wp bvpropHostEnv hMask xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => ev_rotr64_wp bvpropHostEnv hMask xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => ev_ashr64_wp bvpropHostEnv hMask xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => ev_rev64_wp bvpropHostEnv hMask xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => ev_clz64_wp bvpropHostEnv hMask xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => ev_cpop64_wp bvpropHostEnv hMask xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => ev_validate_bvp1_wp bvpropHostEnv hBvVal hRd xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => ev_load_bvm1_wp bvpropHostEnv hRd hMask xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => ev_bv_bin_wp bvpropHostEnv hMask xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h =>
        ev_bv_un_wp bvpropHostEnv hMask hRotl hRotr hAshr hRev hClz hCpop xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h =>
        ev_node_bv_wp bvpropHostEnv hRd hMask hBin hUn hAshr xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => ev_node_bool_wp bvpropHostEnv hRd xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h =>
        ev_node_val_wp bvpropHostEnv hRd hNodeBv hNodeBool xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h =>
        bvp1_eval_model_bytes_wp bvpropHostEnv hEvVal hRd hLoad hNode xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h => ev_copy_bytes_wp bvpropHostEnv xs m Q X h⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun xs m Q X h =>
        bvprop_solve_bytes_wp bvpropHostEnv hCopy hWasm hEval xs m Q X h⟩,
      trivial⟩
  have hDefined : TableImpl bvpropHostEnv bvpropHostModule.fns
      (Spec.Validate.specs ++ bvpropHostOnlySpecs) :=
    TableImpl.append_sigs hVal Bitblast.Proofs.Validate.specs_sigs hHostOnly
  have hSigsDef : (Spec.Validate.specs ++ bvpropHostOnlySpecs).map SpecEntry.sig =
      bvpropHostModule.fns.map Fn.sig := by
    simp only [bvpropHostModule, List.map_append, Bitblast.Proofs.Validate.specs_sigs]
    congr 1
  exact Env.ofTable_moduleOk bvpropHostModule_checkAcyclic
    (allFns_of_forall4 bvpropHostModule.fns bvpropHostModule_wf)
    (tableImpl_append_trailing4 hSigsDef hDefined)

/-! ## 4. Closed Linked Wasm+C0 `ModuleOk` (`bvpropLinked_moduleOk`) -/

private theorem sccOp_mono_calls_bvprop {M : Module} {fn : Fn} {extSigs : List SigEntry}
    (hcalls : fn.callsOk (M.fns.map Fn.sig ++ extSigs) M.exits) (hwf : fn.Wf)
    {Γ₁ Γ₂ : Env} (hle : ∀ sig ∈ M.fns.map Fn.sig ++ extSigs, ∀ xs m Q X,
      Γ₁ sig.1 sig.2.1 sig.2.2 xs m Q X → Γ₂ sig.1 sig.2.1 sig.2.2 xs m Q X)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hwp : Func.wp Γ₁ fn.body xs m Q X) : Func.wp Γ₂ fn.body xs m Q X :=
  wp_env_agree_of_callsOk (hwf Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units fn.as))
    hcalls (fun f as bs hsig => hle (f, as, bs) hsig) m hwp

/-- Acyclic Wasm guest `ModuleOk` & `WasmSandboxEnv` embedding for any validated lowered Wasm
guest module (`<= std3`). -/
public theorem bvprop_wasm_guest_moduleOk {wm : WModule} (hv : validateModule wm = true)
    (haux : wm.auxBytes = 0) (topoMod : Module)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacyc : topoMod.checkAcyclic = true)
    (hext : topoMod.externs = []) (hexits : topoMod.exits = []) :
    let bot : Env := fun _ _ _ _ _ _ _ => False
    let Γg := Env.sccStep topoMod (Env.semScc topoMod bot) bot
    ModuleOk Γg topoMod ∧
      ∀ i, ((WasmSandboxEnv wm i).restrict (topoMod.fns.map Fn.sig)).le
        (Env.ofModule topoMod Γg) := by
  let bot : Env := fun _ _ _ _ _ _ _ => False
  have hnd : topoMod.namesNodup :=
    Module.namesNodup_of_checkNamesNodup (Bool.and_eq_true_iff.mp hacyc).1
  have hcalls : ∀ fn ∈ topoMod.fns,
      fn.callsOk (topoMod.fns.map Fn.sig ++ topoMod.externs.map Extern.sig) [] := by
    intro fn hfn
    obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hfn
    have hc := Module.checkFnsCallsOk_ok topoMod.exits (topoMod.externs.map Extern.sig) []
      topoMod.fns pre fn post (Bool.and_eq_true_iff.mp hacyc).2 hsplit
    rw [hexits] at hc
    refine Fn.callsOk_mono (fun s hg => ?_) hc
    rcases List.mem_append.mp hg with h1 | h2
    · exact List.mem_append_left _
        (by rw [hsplit, List.map_append]; exact List.mem_append_left _ h1)
    · exact List.mem_append_right _ h2
  have hSccOk := lowerModule_moduleSccOk hv haux bot
  have hLex : ∀ k : Nat × Nat,
      ((WasmSandboxEnv wm k.2).restrict (topoMod.fns.map Fn.sig)).le
        (Env.semScc topoMod bot) := by
    intro k
    induction k using wasmLexRecIdx.wf.induction with
    | h k ih =>
      intro f as bs xs m Q X ⟨hsig, hspec⟩
      obtain ⟨fn, hfn, hfnSig⟩ := List.mem_map.mp hsig
      cases hfnSig
      have hfnLower := hSccOk.fnsOk fn (hsub fn hfn)
      have hwpRec := hfnLower.2.2 k xs m Q X hspec
      have hstep : ∀ sig ∈ topoMod.fns.map Fn.sig ++ topoMod.externs.map Extern.sig,
          ∀ xs' m' Q' X',
            LinkScc.Env.stepIdx wasmLexRecIdx ((lowerModule wm).fns.map Fn.sig)
              ((lowerModule wm).externs.map Extern.sig)
              (WasmSandboxLexEnv wm) bot false k sig.1 sig.2.1 sig.2.2 xs' m' Q' X' →
            Env.sccStep topoMod (Env.semScc topoMod bot) bot
              sig.1 sig.2.1 sig.2.2 xs' m' Q' X' := by
        intro sig hmem xs' m' Q' X' hrec
        rcases hrec with ⟨_, j, hj, _, hws⟩ | ⟨_, hbot⟩
        · rcases List.mem_append.mp hmem with hM | hE
          · exact Or.inl ⟨hM, ih j hj sig.1 sig.2.1 sig.2.2 xs' m' Q' X' ⟨hM, hws⟩⟩
          · simp [hext] at hE
        · exact hbot.elim
      have hwpM := sccOp_mono_calls_bvprop (hexits ▸ hcalls fn hfn) hfnLower.1 hstep hwpRec
      exact Env.lfp_pre (sccOp_mono topoMod bot) fn.name fn.as fn.rs xs m Q X
        ⟨hsig, fn, hfn, rfl, rfl, rfl, hwpM⟩
  let Γg := Env.sccStep topoMod (Env.semScc topoMod bot) bot
  have hModOk : ModuleOk Γg topoMod := by
    refine Module.moduleOk_of_checkAcyclic hacyc
      (fun fn hfn => lowerModule_wf wm fn (hsub fn hfn)) ?_
    intro fn hfn xs m Q X hΓ
    rcases hΓ with ⟨_, hsem⟩ | ⟨hmemE, _⟩
    · rcases Env.lfp_post (sccOp_mono topoMod bot) fn.name fn.as fn.rs xs m Q X hsem with
        ⟨_, fn', hfn', hnm, _, _, hwp⟩
      have heq := fn_eq_of_mem_nodup (List.nodup_append.mp hnd).1 hfn hfn' hnm.symm
      subst heq; exact hwp
    · simp [hext] at hmemE
  refine ⟨hModOk, fun i f as bs xs m Q X ⟨hsig, hws⟩ => ?_⟩
  exact ⟨List.mem_append_left _ hsig, Or.inl ⟨hsig, hLex (0, i) f as bs xs m Q X ⟨hsig, hws⟩⟩⟩

private theorem ofTable_elim_of_mem :
    ∀ {tbl : List SpecEntry} {e : SpecEntry},
      e ∈ tbl → (tbl.map SpecEntry.name).Nodup →
      ∀ xs m Q X, Env.ofTable tbl e.name e.as e.rs xs m Q X → e.eff xs m Q X
  | _ :: _, _, .head _, _, xs, m, Q, X, h => (Env.ofTable_cons_self _ _ xs m Q X).mp h
  | x :: rest, e, .tail _ hmem, hnd, xs, m, Q, X, h => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hne : x.name ≠ e.name := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem hmem)
    exact ofTable_elim_of_mem hmem hnd.2 xs m Q X ((Env.ofTable_cons_ne hne xs m Q X).mp h)

private theorem bvpropHostEnv_guest_elim
    {xs : Tup Val [i64, i64, i32, i32, i32]} {m : Mem 64}
    {Q : Post [i32, i64, i32]} {X : XPost}
    (h : bvpropHostEnv "bvprop_wasm_solve" [i64, i64, i32, i32, i32] [i32, i64, i32] xs m Q X) :
    wasmI32x3GuestSpec xs m Q X := by
  have hmem : bvpropGuestRow ∈ bvpropFullSpecs :=
    List.mem_append_right _ List.mem_cons_self
  have heff := ofTable_elim_of_mem hmem bvpropFullSpecs_nodup xs m Q X h
  rcases heff with ⟨memBase, memLen, memCap, R, hinv, hpost⟩
  exact ⟨memBase, memLen, memCap, R, hinv, hpost⟩

private theorem wasmFnSpec_bvprop {hasMem : Bool} {ft : WFuncTy}
    (hm : hasMem = true)
    (ht : ft = { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (ha : [i64, i64, i32, i32, i32] = wasmAbiParams ft)
    (hb : [i32, i64, i32] = wasmAbiResults ft)
    (vmCtx fuel : BitVec 64) (a b c : BitVec 32) {m : Mem 64}
    {Q : Post [i32, i64, i32]} {X : XPost}
    (hspec : wasmI32x3GuestSpec (vmCtx, fuel, a, b, c, ()) m Q X) :
    WasmFnSpec hasMem ft fuel.toNat
      (ha ▸ ((vmCtx, fuel, a, b, c, ()) : Tup Val [i64, i64, i32, i32, i32]))
      m (hb ▸ Q) X := by
  subst hm ht
  have ha' : ha = rfl := rfl
  have hb' : hb = rfl := rfl
  subst ha' hb'
  rcases hspec with ⟨memBase, memLen, memCap, R, hinv, hpost⟩
  exact ⟨Nat.le_refl _, memBase, memLen, memCap, R, hinv, hpost⟩

public theorem bvprop_wasmSandboxEnv_satisfies_extern (wm : WModule) {wf : WFunc}
    (hwf : wf ∈ wm.funcs) (hnm : wf.name = "bvprop_wasm_solve")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    {xs : Tup Val [i64, i64, i32, i32, i32]} {m : Mem 64}
    {Q : Post [i32, i64, i32]} {X : XPost}
    (hspec : wasmI32x3GuestSpec xs m Q X) :
    WasmSandboxEnv wm xs.2.1.toNat "bvprop_wasm_solve"
      [i64, i64, i32, i32, i32] [i32, i64, i32] xs m Q X := by
  rcases xs with ⟨vmCtx, fuel, a, b, c, ⟨⟩⟩
  have ha : [i64, i64, i32, i32, i32] = wasmAbiParams (wm.types[wf.typeIdx]?.getD {}) := by
    simp [wasmAbiParams, hty]
  have hb : [i32, i64, i32] = wasmAbiResults (wm.types[wf.typeIdx]?.getD {}) := by
    simp [wasmAbiResults, wasmRetSig, hty]
  exact ⟨wf, hwf, ha, hb, hnm.symm, wasmFnSpec_bvprop hmem hty ha hb vmCtx fuel a b c hspec⟩

public section

/-- Computable guest-linkability predicate for `bvprop` Wasm guests. -/
@[expose] def checkBvpropGuestLinkable (wm : WModule) (guestFns : List Fn) : Bool :=
  let topo := topoGuestMod guestFns
  wm.memory.isSome &&
  topo.checkAcyclic &&
  (bvpropHostModule.fns.map Fn.name).all (fun s => !(topo.names.contains s)) &&
  decide (bvprop_wasm_extern.sig ∈ topo.sigs) &&
  wm.funcs.any (fun wf =>
    wf.name == "bvprop_wasm_solve" &&
    decide ((wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] }))

/-- Linked semantic environment for `(topoGuestMod guestFns).link bvpropHostModule`. -/
@[expose] def bvpropLinkedEnv (guestFns : List Fn) : Env :=
  let topo := topoGuestMod guestFns
  let bot : Env := fun _ _ _ _ _ _ _ => False
  let Γg := Env.sccStep topo (Env.semScc topo bot) bot
  Env.linkUnion topo Γg bvpropHostModule bvpropHostEnv

end

private theorem bvpropLinked_moduleOk_of_validated {wm : WModule} {qm : Module}
    (hv : validateModule wm = true) (hqmEq : qm = lowerModule wm) (haux : wm.auxBytes = 0)
    (hchk : checkBvpropGuestLinkable wm qm.fns = true) :
    ModuleOk (bvpropLinkedEnv qm.fns) ((topoGuestMod qm.fns).link bvpropHostModule) := by
  unfold checkBvpropGuestLinkable at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨hmem, hacyc⟩, hdisjB⟩, hextsig⟩, wf, hwf, hnm, hty⟩
  have hsub : ∀ f ∈ (topoGuestMod qm.fns).fns, f ∈ (lowerModule wm).fns := by
    intro f hf; rw [← hqmEq]; exact topoSortFns_mem hf
  obtain ⟨hGuestOk, hGuestLe⟩ :=
    bvprop_wasm_guest_moduleOk hv haux (topoGuestMod qm.fns) hsub hacyc rfl rfl
  refine ModuleOk.link hGuestOk bvpropHostModule_ok rfl rfl ?_ ?_ ?_
  · intro s hs hmemT
    have hfalse := hdisjB s hs
    simp [hmemT] at hfalse
  · intro s hs
    simp only [bvpropHostModule, List.map_cons, List.map_nil, List.mem_singleton] at hs
    subst hs; exact hextsig
  · intro e he xs m Q X hHost
    simp only [bvpropHostModule, List.mem_singleton] at he
    subst he
    have hspec := bvpropHostEnv_guest_elim hHost
    have hfnSig : bvprop_wasm_extern.sig ∈ (topoGuestMod qm.fns).fns.map Fn.sig := by
      simpa [Module.sigs, topoGuestMod] using hextsig
    have hws := bvprop_wasmSandboxEnv_satisfies_extern wm hwf hnm hmem hty (X := X) hspec
    exact (hGuestLe xs.2.1.toNat _ _ _ xs m Q X ⟨hfnSig, hws⟩).2

/-- Closed linked Wasm+C0 `ModuleOk` theorem on `(topoGuestMod qm.fns).link bvpropHostModule`
(definitionally equal to `Host.linkGuestWithHost qm.fns`), discharging `bvprop_wasm_extern` for
ANY `decodeNormalizeAndLowerWasm`-validated Wasm guest (`<= std3`, `0` solver WP LOC). -/
public theorem bvpropLinked_moduleOk {bs : ByteArray} {wm : WModule} {qm : Module}
    (hlow : decodeNormalizeAndLowerWasm GuestBytes.bvpropWNormCfg bs = .ok (wm, qm))
    (hchk : checkBvpropGuestLinkable wm qm.fns = true) :
    ModuleOk (bvpropLinkedEnv qm.fns) ((topoGuestMod qm.fns).link bvpropHostModule) := by
  obtain ⟨hv, hqmEq⟩ := decodeNormalizeAndLowerWasm_ok hlow
  exact bvpropLinked_moduleOk_of_validated hv hqmEq
    (decodeNormalizeAndLowerWasm_auxBytes_of_false rfl hlow) hchk

private theorem linkGuestWithHost_eq_link (guestFns : List Fn) :
    linkGuestWithHost guestFns = (topoGuestMod guestFns).link bvpropHostModule := by
  dsimp only [linkGuestWithHost, Module.link, topoGuestMod, bvpropHostModule]
  rw [List.append_assoc]

/-- Concrete closed `ModuleOk` instantiation for `Host.linkGuestWithHost` on
`GuestBytes.validLoweredRes` (`validBvPropWasmBytes`, `<= std3`). -/
public theorem validBvpropLinked_moduleOk {wm : WModule} {qm : Module}
    (hlow : GuestBytes.validLoweredRes = .ok (wm, qm))
    (hchk : checkBvpropGuestLinkable wm qm.fns = true) :
    ModuleOk (bvpropLinkedEnv qm.fns) (linkGuestWithHost qm.fns) := by
  obtain ⟨hv, hqmEq⟩ := GuestBytes.valid_decodeNormalizeAndLowerWasm_ok hlow
  have haux := GuestBytes.valid_decodeNormalizeAndLowerWasm_auxBytes hlow
  rw [linkGuestWithHost_eq_link]
  exact bvpropLinked_moduleOk_of_validated hv hqmEq haux hchk

/-- Concrete closed `ModuleOk` instantiation for `Host.linkGuestWithHost` on
`GuestBytes.hostileLoweredRes` (`hostileBvPropWasmBytes`, `<= std3`). -/
public theorem hostileBvpropLinked_moduleOk {wm : WModule} {qm : Module}
    (hlow : GuestBytes.hostileLoweredRes = .ok (wm, qm))
    (hchk : checkBvpropGuestLinkable wm qm.fns = true) :
    ModuleOk (bvpropLinkedEnv qm.fns) (linkGuestWithHost qm.fns) := by
  obtain ⟨hv, hqmEq⟩ := GuestBytes.hostile_decodeNormalizeAndLowerWasm_ok hlow
  have haux := GuestBytes.hostile_decodeNormalizeAndLowerWasm_auxBytes hlow
  rw [linkGuestWithHost_eq_link]
  exact bvpropLinked_moduleOk_of_validated hv hqmEq haux hchk

end LeanQbe.T.Examples.Bitblast.PropSls
