/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Kitten.Spec
public import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.C0Step
import Kraken.SeparationTactics

/-!
# Scoped Pointer Tactics & Pure Array/BitVector Helpers (`Kissat.Proof.Kitten.Tactics`)

Provides `K6PtrTactics` (`bv_c0` pointer-base normalization for `K6Layout` & compact `K6Sub`,
`c0_load`/`c0_store` dynamic-array rules, `k6_call`, `k6_maxV_call_step`, `k6Focus_hdr`,
`k6Unfocus_hdr`) and pure bitvector/list/nodup/swap helpers shared across Kitten proofs.

Zero legacy `Full*` imports; zero `@[expose]` on theorems/lemmas.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Proof.Kitten

open Std Std.Sat Std.ExtHashMap Kraken.Bedrock2.Test
open LeanQbe.T LeanQbe.T.C0HeadStep LeanQbe.T.ProofUtil
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.Kitten.Spec

open K6MemATactics
open scoped K6MemATactics

/-! ## 1. Scoped Pointer Normalization & C0 Call Tactics (`K6PtrTactics`) -/

namespace K6PtrTactics

attribute [scoped bv_c0] k6_bv32_zero k6_bv32_one k6_bv32_two k6_bv8_zero k6_bv8_one k6_bv8_two
  k6_mv32_toNat k6_sub_mv32_toNat k6_sub_mc32_toNat

@[scoped bv_c0] theorem k6_shl1_toNat (x : BitVec 32) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat % 2 ^ 32 := by
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]

@[scoped bv_c0] theorem k6_shl1_bv (x : BitVec 32) : x <<< 1#32 = x <<< (1 : Nat) := rfl
@[scoped bv_c0] theorem k6_shl2_bv (x : BitVec 32) : x <<< 2#32 = x <<< (2 : Nat) := rfl
@[scoped bv_c0] theorem k6_shr1_bv (x : BitVec 32) : x >>> 1#32 = x >>> (1 : Nat) := rfl

private theorem k6_ptr_sw_mul (E : K6Sub) (kPtr : BitVec 64) (c off : Nat)
    (hc : c ≤ 12) (hoff : off = 32 + c * E.effV) :
    kPtr + ((32 : BitVec 32) + BitVec.ofNat 32 c * E.mv32).setWidth 64 * 4 =
      kPtr + BitVec.ofNat 64 (4 * off) := by
  subst hoff
  have hm := E.effV_bounds
  have hmul : c * E.effV ≤ 12 * 8192 := Nat.mul_le_mul hc hm.2.1
  have hc32 : c % 2 ^ 32 = c := Nat.mod_eq_of_lt (by omega)
  have hv32 : E.effV % 2 ^ 32 = E.effV := Nat.mod_eq_of_lt (by omega)
  have hcm : (BitVec.ofNat 32 c * E.mv32).toNat = c * E.effV := by
    unfold K6Sub.mv32
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hc32, hv32,
      Nat.mod_eq_of_lt (by omega)]
  have hadd : ((32 : BitVec 32) + BitVec.ofNat 32 c * E.mv32).toNat = 32 + c * E.effV := by
    rw [BitVec.toNat_add, hcm, show (32 : BitVec 32).toNat = 32 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  congr 1; bv_omega

@[scoped bv_c0] theorem k6_ptr_base (L : K6Layout) (pScr : BitVec 64) :
    pScr + ((1280 : BitVec 32) + (L.mv32 <<< (1 : Nat))).setWidth 64 * 4 = L.kPtr pScr := by
  have hm := L.hmaxV
  unfold K6Layout.kPtr K6Layout.k6Base K6Layout.mv32
  congr 1; bv_omega

@[scoped bv_c0] theorem k6_ptr_base_bv (L : K6Layout) (pScr : BitVec 64) :
    pScr + ((1280 : BitVec 32) + (L.mv32 <<< 1#32)).setWidth 64 * 4 = L.kPtr pScr := by
  rw [show L.mv32 <<< 1#32 = L.mv32 <<< (1 : Nat) from rfl]
  exact k6_ptr_base L pScr

@[scoped bv_c0] theorem k6_ptr_lvl_sw (E : K6Sub) (kPtr : BitVec 64) :
    kPtr + (32 : BitVec 32).setWidth 64 * 4 = kPtr + BitVec.ofNat 64 (4 * E.oLvl) :=
  k6_ptr_lvl E kPtr

@[scoped bv_c0] theorem k6_ptr_lvl_64 (E : K6Sub) (kPtr : BitVec 64) :
    kPtr + 32#64 * 4 = kPtr + BitVec.ofNat 64 (4 * E.oLvl) :=
  k6_ptr_lvl E kPtr

private theorem k6_ptr_chain (kPtr : BitVec 64) {o1 o2 : Nat} {d : BitVec 32}
    (ho1 : o1 < 2 ^ 28) (hd : d.toNat + o1 = o2) :
    (kPtr + BitVec.ofNat 64 (4 * o1)) + d.setWidth 64 * 4 = kPtr + BitVec.ofNat 64 (4 * o2) := by
  have hdlt := d.isLt
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [show (4 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega : 4 * o1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : d.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : d.toNat * 4 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 4 * o1 + d.toNat * 4 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 4 * o2 < 2 ^ 64)]
  omega

private theorem k6_ptr_direct (kPtr : BitVec 64) {o : Nat} {d : BitVec 32}
    (hd : d.toNat = o) :
    kPtr + d.setWidth 64 * 4 = kPtr + BitVec.ofNat 64 (4 * o) := by
  have hdlt := d.isLt
  congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hd]
  rw [show (4 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega : o < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : o * 4 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 4 * o < 2 ^ 64)]
  omega

@[scoped bv_c0] theorem k6_ptr_rsn (E : K6Sub) (kPtr : BitVec 64) :
    kPtr + ((32 : BitVec 32) + E.mv32).setWidth 64 * 4 = kPtr + BitVec.ofNat 64 (4 * E.oRsn) := by
  have hm := E.effV_bounds; have hmv := k6_sub_mv32_toNat E
  exact k6_ptr_direct kPtr (by unfold K6Sub.oRsn; bv_omega)

@[scoped bv_c0] theorem k6_ptr_rsn_from_lvl (E : K6Sub) (kPtr : BitVec 64) :
    (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) + E.mv32.setWidth 64 * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oRsn) := by
  have hm := E.effV_bounds; have hmv := k6_sub_mv32_toNat E
  exact k6_ptr_chain kPtr (by unfold K6Sub.oLvl; omega) (by unfold K6Sub.oLvl K6Sub.oRsn; omega)

@[scoped bv_c0] theorem k6_ptr_qprev (E : K6Sub) (kPtr : BitVec 64) :
    kPtr + ((32 : BitVec 32) + (2 : BitVec 32) * E.mv32).setWidth 64 * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oQPrev) :=
  k6_ptr_sw_mul E kPtr 2 E.oQPrev (by decide) (by unfold K6Sub.oQPrev; omega)

@[scoped bv_c0] theorem k6_ptr_qnext (E : K6Sub) (kPtr : BitVec 64) :
    kPtr + ((32 : BitVec 32) + (3 : BitVec 32) * E.mv32).setWidth 64 * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oQNext) :=
  k6_ptr_sw_mul E kPtr 3 E.oQNext (by decide) (by unfold K6Sub.oQNext; omega)

@[scoped bv_c0] theorem k6_ptr_qstampArr (E : K6Sub) (kPtr : BitVec 64) :
    kPtr + ((32 : BitVec 32) + (4 : BitVec 32) * E.mv32).setWidth 64 * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oQStamp) :=
  k6_ptr_sw_mul E kPtr 4 E.oQStamp (by decide) (by unfold K6Sub.oQStamp; omega)

@[scoped bv_c0] theorem k6_ptr_trl (E : K6Sub) (kPtr : BitVec 64) :
    kPtr + ((32 : BitVec 32) + (5 : BitVec 32) * E.mv32).setWidth 64 * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oTrl) :=
  k6_ptr_sw_mul E kPtr 5 E.oTrl (by decide) (by unfold K6Sub.oTrl; omega)

@[scoped bv_c0] theorem k6_ptr_trl_from_lvl (E : K6Sub) (kPtr : BitVec 64) :
    (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) + ((5 : BitVec 32) * E.mv32).setWidth 64 * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oTrl) := by
  have hm := E.effV_bounds; have hmv := k6_sub_mv32_toNat E
  exact k6_ptr_chain kPtr (by unfold K6Sub.oLvl; omega) (by unfold K6Sub.oLvl K6Sub.oTrl; bv_omega)

@[scoped bv_c0] theorem k6_ptr_flags (E : K6Sub) (kPtr : BitVec 64) :
    kPtr + ((32 : BitVec 32) + (6 : BitVec 32) * E.mv32).setWidth 64 * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oFlags) :=
  k6_ptr_sw_mul E kPtr 6 E.oFlags (by decide) (by unfold K6Sub.oFlags; omega)

@[scoped bv_c0] theorem k6_ptr_flags_from_trl (E : K6Sub) (kPtr : BitVec 64) :
    (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) + E.mv32.setWidth 64 * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oFlags) := by
  have hm := E.effV_bounds; have hmv := k6_sub_mv32_toNat E
  exact k6_ptr_chain kPtr (by unfold K6Sub.oTrl; omega) (by unfold K6Sub.oTrl K6Sub.oFlags; omega)

@[scoped bv_c0] theorem k6_ptr_ana (E : K6Sub) (kPtr : BitVec 64) :
    kPtr + ((32 : BitVec 32) + (7 : BitVec 32) * E.mv32).setWidth 64 * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oAna) :=
  k6_ptr_sw_mul E kPtr 7 E.oAna (by decide) (by unfold K6Sub.oAna; omega)

@[scoped bv_c0] theorem k6_ptr_kl (E : K6Sub) (kPtr : BitVec 64) :
    kPtr + ((32 : BitVec 32) + (8 : BitVec 32) * E.mv32).setWidth 64 * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oKl) :=
  k6_ptr_sw_mul E kPtr 8 E.oKl (by decide) (by unfold K6Sub.oKl; omega)

@[scoped bv_c0] theorem k6_ptr_assump (E : K6Sub) (kPtr : BitVec 64) :
    kPtr + ((32 : BitVec 32) + (9 : BitVec 32) * E.mv32).setWidth 64 * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oAssump) :=
  k6_ptr_sw_mul E kPtr 9 E.oAssump (by decide) (by unfold K6Sub.oAssump; omega)

@[scoped bv_c0] theorem k6_ptr_vals (E : K6Sub) (kPtr : BitVec 64) :
    kPtr + ((32 : BitVec 32) + (10 : BitVec 32) * E.mv32).setWidth 64 * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oVals) :=
  k6_ptr_sw_mul E kPtr 10 E.oVals (by decide) (by unfold K6Sub.oVals; omega)

@[scoped bv_c0] theorem k6_ptr_vals_from_flags (E : K6Sub) (kPtr : BitVec 64) :
    (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) + (E.mv32 <<< (2 : Nat)).setWidth 64 * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oVals) := by
  have hm := E.effV_bounds; have hmv := k6_sub_mv32_toNat E
  exact k6_ptr_chain kPtr (by unfold K6Sub.oFlags; omega)
    (by unfold K6Sub.oFlags K6Sub.oVals; bv_omega)

@[scoped bv_c0] theorem k6_ptr_whead (E : K6Sub) (kPtr : BitVec 64) :
    kPtr + (((32 : BitVec 32) + (10 : BitVec 32) * E.mv32) + (E.mv32 >>> (1 : Nat))).setWidth 64 *
        4 =
      kPtr + BitVec.ofNat 64 (4 * E.oWHead) := by
  have hm := E.effV_bounds; have hmv := k6_sub_mv32_toNat E
  have hshr : (E.mv32 >>> (1 : Nat)).toNat = E.effV / 2 := by rw [bv32_lshr_1, hmv]
  exact k6_ptr_direct kPtr (by unfold K6Sub.oWHead; bv_omega)

@[scoped bv_c0] theorem k6_ptr_whead_from_vals (E : K6Sub) (kPtr : BitVec 64) :
    (kPtr + BitVec.ofNat 64 (4 * E.oVals)) + (E.mv32 >>> (1 : Nat)).setWidth 64 * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oWHead) := by
  have hm := E.effV_bounds; have hmv := k6_sub_mv32_toNat E
  have hshr : (E.mv32 >>> (1 : Nat)).toNat = E.effV / 2 := by rw [bv32_lshr_1, hmv]
  exact k6_ptr_chain kPtr (by unfold K6Sub.oVals; omega)
    (by unfold K6Sub.oVals K6Sub.oWHead; omega)

@[scoped bv_c0] theorem k6_ptr_wlink_from_whead (E : K6Sub) (kPtr : BitVec 64) :
    (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) + (E.mv32 <<< (1 : Nat)).setWidth 64 * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oWLink) := by
  have hm := E.effV_bounds; have hmv := k6_sub_mv32_toNat E
  exact k6_ptr_chain kPtr (by unfold K6Sub.oWHead; omega)
    (by unfold K6Sub.oWHead K6Sub.oWLink; bv_omega)

@[scoped bv_c0] theorem k6_ptr_clOff_from_wlink (E : K6Sub) (kPtr : BitVec 64) :
    (kPtr + BitVec.ofNat 64 (4 * E.oWLink)) + (E.mc32 <<< (2 : Nat)).setWidth 64 * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oClOff) := by
  have hm := E.effV_bounds; have hmc := E.maxCl_bounds; have hmct := k6_sub_mc32_toNat E
  exact k6_ptr_chain kPtr (by unfold K6Sub.oWLink; omega)
    (by unfold K6Sub.oClOff K6Sub.oWLink; bv_omega)

@[scoped bv_c0] theorem k6_ptr_clOff (E : K6Sub) (kPtr : BitVec 64) :
    kPtr + ((((32 : BitVec 32) + (12 : BitVec 32) * E.mv32) + (E.mv32 >>> (1 : Nat))) +
        (E.mc32 <<< (2 : Nat))).setWidth 64 * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oClOff) := by
  have hm := E.effV_bounds; have hmc := E.maxCl_bounds
  have hmv := k6_sub_mv32_toNat E; have hmct := k6_sub_mc32_toNat E
  have hshr : (E.mv32 >>> (1 : Nat)).toNat = E.effV / 2 := by rw [bv32_lshr_1, hmv]
  have hshl : (E.mc32 <<< (2 : Nat)).toNat = 4 * E.maxCl := by bv_omega
  exact k6_ptr_direct kPtr (by unfold K6Sub.oClOff K6Sub.oWLink; bv_omega)

@[scoped bv_c0] theorem k6_ptr_clSz_from_clOff (E : K6Sub) (kPtr : BitVec 64) :
    (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) + E.mc32.setWidth 64 * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oClSz) := by
  have hm := E.effV_bounds; have hmc := E.maxCl_bounds; have hmct := k6_sub_mc32_toNat E
  exact k6_ptr_chain kPtr (by unfold K6Sub.oClOff K6Sub.oWLink; omega)
    (by unfold K6Sub.oClSz K6Sub.oClOff; omega)

@[scoped bv_c0] theorem k6_ptr_arena_from_clSz (E : K6Sub) (kPtr : BitVec 64) :
    (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) + E.mc32.setWidth 64 * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oArena) := by
  have hm := E.effV_bounds; have hmc := E.maxCl_bounds; have hmct := k6_sub_mc32_toNat E
  exact k6_ptr_chain kPtr (by unfold K6Sub.oClSz K6Sub.oClOff K6Sub.oWLink; omega)
    (by unfold K6Sub.oArena K6Sub.oClSz; omega)

section DynArrMem
variable {E : K6Sub} {kPtr : BitVec 64} {ks : K6State} {R : Mem 64 → Prop} {m : Mem 64}

@[scoped c0_load] theorem load_k6_lvlArr_dyn {i : BitVec 32} (hi : i.toNat < szV E)
    (hm : (K6MemA E kPtr ks ⋆ R) m) :
    loadVal m i32 ((kPtr + 32#64 * 4) + i.setWidth 64 * 4) =
      some (ks.lvlArr[i.toNat]?.getD 0#32) := by
  rw [k6_ptr_lvl_64 E kPtr]; exact load_k6_lvlArr hi hm

@[scoped c0_store] theorem store_k6_lvlArr_dyn (v : BitVec 32) {i : BitVec 32}
    (hi : i.toNat < szV E) (hm : (K6MemA E kPtr ks ⋆ R) m) :
    storeOk m i32 ((kPtr + 32#64 * 4) + i.setWidth 64 * 4) ∧
      (K6MemA E kPtr (ks.putArr .lvlArr i.toNat v) ⋆ R)
        (storeMem m i32 ((kPtr + 32#64 * 4) + i.setWidth 64 * 4) v) := by
  rw [k6_ptr_lvl_64 E kPtr]; exact store_k6_lvlArr v hi hm

@[scoped c0_load] theorem load_k6_lvlArr_sw {i : BitVec 32} (hi : i.toNat < szV E)
    (hm : (K6MemA E kPtr ks ⋆ R) m) :
    loadVal m i32 ((kPtr + (32 : BitVec 32).setWidth 64 * 4) + i.setWidth 64 * 4) =
      some (ks.lvlArr[i.toNat]?.getD 0#32) := by
  rw [k6_ptr_lvl_sw E kPtr]; exact load_k6_lvlArr hi hm

@[scoped c0_store] theorem store_k6_lvlArr_sw (v : BitVec 32) {i : BitVec 32}
    (hi : i.toNat < szV E) (hm : (K6MemA E kPtr ks ⋆ R) m) :
    storeOk m i32 ((kPtr + (32 : BitVec 32).setWidth 64 * 4) + i.setWidth 64 * 4) ∧
      (K6MemA E kPtr (ks.putArr .lvlArr i.toNat v) ⋆ R)
        (storeMem m i32 ((kPtr + (32 : BitVec 32).setWidth 64 * 4) + i.setWidth 64 * 4) v) := by
  rw [k6_ptr_lvl_sw E kPtr]; exact store_k6_lvlArr v hi hm

@[scoped c0_load] theorem load_k6_rsn_dyn {i : BitVec 32} (hi : i.toNat < szV E)
    (hm : (K6MemA E kPtr ks ⋆ R) m) :
    loadVal m i32 ((kPtr + ((32 : BitVec 32) + E.mv32).setWidth 64 * 4) + i.setWidth 64 * 4) =
      some (ks.rsn[i.toNat]?.getD 0#32) := by
  rw [k6_ptr_rsn E kPtr]; exact load_k6_rsn hi hm

@[scoped c0_store] theorem store_k6_rsn_dyn (v : BitVec 32) {i : BitVec 32}
    (hi : i.toNat < szV E) (hm : (K6MemA E kPtr ks ⋆ R) m) :
    storeOk m i32 ((kPtr + ((32 : BitVec 32) + E.mv32).setWidth 64 * 4) + i.setWidth 64 * 4) ∧
      (K6MemA E kPtr (ks.putArr .rsn i.toNat v) ⋆ R)
        (storeMem m i32
          ((kPtr + ((32 : BitVec 32) + E.mv32).setWidth 64 * 4) + i.setWidth 64 * 4) v) := by
  rw [k6_ptr_rsn E kPtr]; exact store_k6_rsn v hi hm

@[scoped c0_load] theorem load_k6_vals_dyn {i : BitVec 32} (hi : i.toNat < sz2V E)
    (hm : (K6MemA E kPtr ks ⋆ R) m) :
    loadVal m i8 ((kPtr + ((32 : BitVec 32) + (10 : BitVec 32) * E.mv32).setWidth 64 * 4) +
        i.setWidth 64) =
      some (ks.vals[i.toNat]?.getD 0#8) := by
  rw [k6_ptr_vals E kPtr]; exact load_k6_vals hi hm

@[scoped c0_store] theorem store_k6_vals_dyn (v : BitVec 8) {i : BitVec 32} (hi : i.toNat < sz2V E)
    (hm : (K6MemA E kPtr ks ⋆ R) m) :
    storeOk m i8 ((kPtr + ((32 : BitVec 32) + (10 : BitVec 32) * E.mv32).setWidth 64 * 4) +
        i.setWidth 64) ∧
      (K6MemA E kPtr (ks.putVal i.toNat v) ⋆ R)
        (storeMem m i8 ((kPtr + ((32 : BitVec 32) + (10 : BitVec 32) * E.mv32).setWidth 64 * 4) +
          i.setWidth 64) v) := by
  rw [k6_ptr_vals E kPtr]; exact store_k6_vals v hi hm

@[scoped c0_load] theorem load_k6_whead_dyn {i : BitVec 32} (hi : i.toNat < sz2V E)
    (hm : (K6MemA E kPtr ks ⋆ R) m) :
    loadVal m i32 ((kPtr + (((32 : BitVec 32) + (10 : BitVec 32) * E.mv32) +
        (E.mv32 >>> (1 : Nat))).setWidth 64 * 4) + i.setWidth 64 * 4) =
      some (ks.whead[i.toNat]?.getD 0#32) := by
  rw [k6_ptr_whead E kPtr]; exact load_k6_whead hi hm

@[scoped c0_store] theorem store_k6_whead_dyn (v : BitVec 32) {i : BitVec 32}
    (hi : i.toNat < sz2V E) (hm : (K6MemA E kPtr ks ⋆ R) m) :
    storeOk m i32 ((kPtr + (((32 : BitVec 32) + (10 : BitVec 32) * E.mv32) +
        (E.mv32 >>> (1 : Nat))).setWidth 64 * 4) + i.setWidth 64 * 4) ∧
      (K6MemA E kPtr (ks.putArr .whead i.toNat v) ⋆ R)
        (storeMem m i32 ((kPtr + (((32 : BitVec 32) + (10 : BitVec 32) * E.mv32) +
          (E.mv32 >>> (1 : Nat))).setWidth 64 * 4) + i.setWidth 64 * 4) v) := by
  rw [k6_ptr_whead E kPtr]; exact store_k6_whead v hi hm

@[scoped c0_load] theorem load_k6_wlink_even_bv {w : BitVec 32} (hw : w.toNat < sz2Cl E)
    (hm : (K6MemA E kPtr ks ⋆ R) m) :
    loadVal m i32 ((kPtr + BitVec.ofNat 64 (4 * E.oWLink)) + (w <<< 1#32).setWidth 64 * 4) =
      some (ks.wnext[w.toNat]?.getD 0#32) :=
  load_k6_wlink_even hw hm

@[scoped c0_load] theorem load_k6_wlink_odd_bv {w : BitVec 32} (hw : w.toNat < sz2Cl E)
    (hm : (K6MemA E kPtr ks ⋆ R) m) :
    loadVal m i32
        ((kPtr + BitVec.ofNat 64 (4 * E.oWLink)) +
          ((w <<< (1 : Nat)) + (1 : BitVec 32)).setWidth 64 * 4) =
      some (ks.wblit[w.toNat]?.getD 0#32) :=
  load_k6_wlink_odd hw hm

@[scoped c0_store] theorem store_k6_wlink_even_bv (v : BitVec 32) {w : BitVec 32}
    (hw : w.toNat < sz2Cl E) (hm : (K6MemA E kPtr ks ⋆ R) m) :
    storeOk m i32 ((kPtr + BitVec.ofNat 64 (4 * E.oWLink)) + (w <<< 1#32).setWidth 64 * 4) ∧
      (K6MemA E kPtr (ks.putArr .wnext w.toNat v) ⋆ R)
        (storeMem m i32
          ((kPtr + BitVec.ofNat 64 (4 * E.oWLink)) + (w <<< 1#32).setWidth 64 * 4) v) :=
  store_k6_wlink_even v hw hm

@[scoped c0_store] theorem store_k6_wlink_odd_bv (v : BitVec 32) {w : BitVec 32}
    (hw : w.toNat < sz2Cl E) (hm : (K6MemA E kPtr ks ⋆ R) m) :
    storeOk m i32
        ((kPtr + BitVec.ofNat 64 (4 * E.oWLink)) +
          ((w <<< (1 : Nat)) + (1 : BitVec 32)).setWidth 64 * 4) ∧
      (K6MemA E kPtr (ks.putArr .wblit w.toNat v) ⋆ R)
        (storeMem m i32
          ((kPtr + BitVec.ofNat 64 (4 * E.oWLink)) +
            ((w <<< (1 : Nat)) + (1 : BitVec 32)).setWidth 64 * 4) v) :=
  store_k6_wlink_odd v hw hm

scoped macro "k6_ptrs" : tactic => `(tactic|
  try simp only [k6_ptr_lvl_sw, k6_ptr_lvl_64, k6_ptr_rsn, k6_ptr_rsn_from_lvl,
    k6_ptr_qprev, k6_ptr_qnext, k6_ptr_qstampArr, k6_ptr_trl, k6_ptr_trl_from_lvl,
    k6_ptr_flags, k6_ptr_flags_from_trl, k6_ptr_ana, k6_ptr_kl, k6_ptr_assump,
    k6_ptr_vals, k6_ptr_vals_from_flags, k6_ptr_whead, k6_ptr_whead_from_vals,
    k6_ptr_wlink_from_whead, k6_ptr_clOff, k6_ptr_clOff_from_wlink,
    k6_ptr_clSz_from_clOff, k6_ptr_arena_from_clSz])

end DynArrMem

local syntax "def_k6_dyn_arr " ident num ident ident : command
local macro_rules
  | `(def_k6_dyn_arr $fld $c $szfn $plem) => do
    let dlnm := Lean.mkIdent (Lean.Name.mkSimple s!"load_k6_{fld.getId}_dyn")
    let dsnm := Lean.mkIdent (Lean.Name.mkSimple s!"store_k6_{fld.getId}_dyn")
    let lbase := Lean.mkIdent (Lean.Name.mkSimple s!"load_k6_{fld.getId}")
    let sbase := Lean.mkIdent (Lean.Name.mkSimple s!"store_k6_{fld.getId}")
    let tag := Lean.mkIdent (`K6ArrField ++ fld.getId)
    let ii := Lean.mkIdent (Lean.Name.mkSimple "i")
    `(
      @[scoped c0_load] theorem $dlnm {E : K6Sub} {kPtr : BitVec 64} {ks : K6State}
          {R : Mem 64 → Prop} {m : Mem 64} {$ii : BitVec 32} (hi : ($ii).toNat < ($szfn E))
          (hm : (K6MemA E kPtr ks ⋆ R) m) :
          loadVal m i32
            ((kPtr + ((32 : BitVec 32) + ($c : BitVec 32) * E.mv32).setWidth 64 * 4) +
              ($ii).setWidth 64 * 4) =
            some ((ks.$fld)[($ii).toNat]?.getD 0#32) := by
        rw [$plem E kPtr]; exact $lbase hi hm
      @[scoped c0_store] theorem $dsnm {E : K6Sub} {kPtr : BitVec 64} {ks : K6State}
          {R : Mem 64 → Prop} {m : Mem 64} (v : BitVec 32) {$ii : BitVec 32}
          (hi : ($ii).toNat < ($szfn E)) (hm : (K6MemA E kPtr ks ⋆ R) m) :
          storeOk m i32
            ((kPtr + ((32 : BitVec 32) + ($c : BitVec 32) * E.mv32).setWidth 64 * 4) +
              ($ii).setWidth 64 * 4) ∧
            (K6MemA E kPtr (ks.putArr $tag ($ii).toNat v) ⋆ R)
              (storeMem m i32
                ((kPtr + ((32 : BitVec 32) + ($c : BitVec 32) * E.mv32).setWidth 64 * 4) +
                  ($ii).setWidth 64 * 4) v) := by
        rw [$plem E kPtr]; exact $sbase v hi hm
    )

def_k6_dyn_arr qprev 2 szV k6_ptr_qprev
def_k6_dyn_arr qnext 3 szV k6_ptr_qnext
def_k6_dyn_arr qstampArr 4 szV k6_ptr_qstampArr
def_k6_dyn_arr trl 5 szV k6_ptr_trl
def_k6_dyn_arr flags 6 szV k6_ptr_flags
def_k6_dyn_arr ana 7 szV k6_ptr_ana
def_k6_dyn_arr kl 8 szV k6_ptr_kl
def_k6_dyn_arr assump 9 szV k6_ptr_assump

@[scoped bv_c0] theorem k6_sext_1 :
    BitVec.signExtend 64 1#32 = BitVec.ofNat 64 1 := rfl

section DynKlMem
variable {E : K6Sub} {kPtr : BitVec 64} {ks : K6State} {R : Mem 64 → Prop} {m : Mem 64}

@[scoped c0_load] theorem load_k6_kl_dyn_z0 (hm : (K6MemA E kPtr ks ⋆ R) m) :
    loadVal m i32
      ((kPtr + ((32 : BitVec 32) + (8 : BitVec 32) * E.mv32).setWidth 64 * 4) +
        BitVec.ofNat 64 0 * 4) = some (ks.kl[0]?.getD 0#32) := by
  rw [k6_ptr_kl E kPtr]; exact load_k6_kl0 hm

@[scoped c0_store] theorem store_k6_kl_dyn_z0 (v : BitVec 32) (hm : (K6MemA E kPtr ks ⋆ R) m) :
    storeOk m i32
      ((kPtr + ((32 : BitVec 32) + (8 : BitVec 32) * E.mv32).setWidth 64 * 4) +
        BitVec.ofNat 64 0 * 4) ∧
      (K6MemA E kPtr (ks.putArr .kl 0 v) ⋆ R)
        (storeMem m i32
          ((kPtr + ((32 : BitVec 32) + (8 : BitVec 32) * E.mv32).setWidth 64 * 4) +
            BitVec.ofNat 64 0 * 4) v) := by
  rw [k6_ptr_kl E kPtr]; exact store_k6_kl0 v hm

@[scoped c0_load] theorem load_k6_kl_dyn_z1 (hm : (K6MemA E kPtr ks ⋆ R) m) :
    loadVal m i32
      ((kPtr + ((32 : BitVec 32) + (8 : BitVec 32) * E.mv32).setWidth 64 * 4) +
        BitVec.ofNat 64 1 * 4) = some (ks.kl[1]?.getD 0#32) := by
  rw [k6_ptr_kl E kPtr]; exact load_k6_kl1 hm

@[scoped c0_store] theorem store_k6_kl_dyn_z1 (v : BitVec 32) (hm : (K6MemA E kPtr ks ⋆ R) m) :
    storeOk m i32
      ((kPtr + ((32 : BitVec 32) + (8 : BitVec 32) * E.mv32).setWidth 64 * 4) +
        BitVec.ofNat 64 1 * 4) ∧
      (K6MemA E kPtr (ks.putArr .kl 1 v) ⋆ R)
        (storeMem m i32
          ((kPtr + ((32 : BitVec 32) + (8 : BitVec 32) * E.mv32).setWidth 64 * 4) +
            BitVec.ofNat 64 1 * 4) v) := by
  rw [k6_ptr_kl E kPtr]; exact store_k6_kl1 v hm

end DynKlMem

theorem k6_arena_addr_eq (E : K6Sub) (kPtr : BitVec 64) {off j : BitVec 32}
    (hsum : off.toNat + j.toNat < 2 ^ 32) :
    kPtr + BitVec.ofNat 64 (4 * E.oArena) +
        BitVec.setWidth 64 off * 4 + BitVec.setWidth 64 j * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oArena) + BitVec.setWidth 64 (off + j) * 4 := by
  rw [BitVec.add_assoc (kPtr + BitVec.ofNat 64 (4 * E.oArena))]; congr 1
  c0_grind

@[scoped c0_load] theorem load_k6_arena_split {E : K6Sub} {kPtr : BitVec 64}
    {ks : K6State} {R : Mem 64 → Prop} {m : Mem 64} {off j : BitVec 32}
    (hsum : off.toNat + j.toNat < 2 ^ 32) (hcap : off.toNat + j.toNat < E.acap)
    (hm : (K6MemA E kPtr ks ⋆ R) m) :
    loadVal m i32 (kPtr + BitVec.ofNat 64 (4 * E.oArena) +
        BitVec.setWidth 64 off * 4 + BitVec.setWidth 64 j * 4) =
      some (ks.arena[(off + j).toNat]?.getD 0#32) := by
  rw [k6_arena_addr_eq E kPtr hsum, BitVec.toNat_add, Nat.mod_eq_of_lt hsum]
  exact load_k6_arena_off hsum hcap hm

@[scoped c0_store] theorem store_k6_arena_split {E : K6Sub} {kPtr : BitVec 64}
    {ks : K6State} {R : Mem 64 → Prop} {m : Mem 64} (v : BitVec 32) {off j : BitVec 32}
    (hsum : off.toNat + j.toNat < 2 ^ 32) (hcap : off.toNat + j.toNat < E.acap)
    (hm : (K6MemA E kPtr ks ⋆ R) m) :
    storeOk m i32 (kPtr + BitVec.ofNat 64 (4 * E.oArena) +
        BitVec.setWidth 64 off * 4 + BitVec.setWidth 64 j * 4) ∧
      (K6MemA E kPtr (ks.putArr .arena (off + j).toNat v) ⋆ R)
        (storeMem m i32 (kPtr + BitVec.ofNat 64 (4 * E.oArena) +
          BitVec.setWidth 64 off * 4 + BitVec.setWidth 64 j * 4) v) := by
  rw [k6_arena_addr_eq E kPtr hsum, BitVec.toNat_add, Nat.mod_eq_of_lt hsum]
  exact store_k6_arena_off v hsum hcap hm

end K6PtrTactics

theorem k6_vals_cons {t : Ty} {ts : List Ty} (a : Arg Val t) (as : Tup (Arg Val) ts) :
    @vals (t :: ts) (a, as) = (a.val, vals as) := rfl
theorem k6_vals_nil : vals (ts := []) () = () := rfl
theorem k6_val_var {t : Ty} (v : Val t) : (@Arg.var Val t v).val = v := rfl
theorem k6_val_imm {t : Ty} (v : Val t) : (@Arg.imm Val t v).val = v := rfl
theorem k6_fst {α β : Sort _} (a : α) (b : β) : (a, b).1 = a := rfl
theorem k6_snd {α β : Sort _} (a : α) (b : β) : (a, b).2 = b := rfl

scoped macro "k6_call " h:ident : tactic =>
  `(tactic| (refine LeanQbe.T.wp_call_of_spec _ _ ($h _ _ _ _ ?_); dsimp only [vals, Arg.val]))

theorem k6_maxV_call_step {Γ : Env} {rs : List Ty}
    (hMaxV : Γ.Has "kitten_max_vars" m6MaxVSpec)
    {n : Nat} (hn : n < 2 ^ 64) {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64}
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (k6MaxV n), ())) m) :
    wp Γ Q X (@Expr.call Val Cont rs "kitten_max_vars" [i64] [i64]
      (@Arg.var Val i64 (BitVec.ofNat 64 n), ()) k) m := by
  refine LeanQbe.T.wp_call_of_spec _ _ (hMaxV _ _ _ _ ?_)
  have h1 : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  change wp Γ Q X (k (BitVec.ofNat 64 (k6MaxV (BitVec.ofNat 64 n).toNat), ())) m
  rw [h1]; exact hk

theorem k6Focus_hdr {E : K6Sub} {kPtr : BitVec 64} {ks : K6State}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (K6Mem E kPtr ks ⋆ R) m) :
    (array (t := i32) kPtr (k6HdrWords ks) ⋆ ((K6Tree E kPtr ks).rest (k6Path 0) ⋆ R)) m :=
  SepTree.focus (t := K6Tree E kPtr ks) (k6Path 0) hm

theorem k6Unfocus_hdr {E : K6Sub} {kPtr : BitVec 64} {ks ks' : K6State}
    {hdr' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (heq : ((K6Tree E kPtr ks).set (k6Path 0) (array (t := i32) kPtr hdr')).eval =
      K6Mem E kPtr ks')
    (hm : (array (t := i32) kPtr hdr' ⋆ ((K6Tree E kPtr ks).rest (k6Path 0) ⋆ R)) m) :
    (K6Mem E kPtr ks' ⋆ R) m :=
  SepTree.unfocus_eq (t := K6Tree E kPtr ks) (k6Path 0) heq hm

/-! ## 2. Pure BitVector, List, Nodup, & Slab Helpers -/

theorem k6_nat_xor1_cases (l : Nat) :
    (l = 2 * (l / 2) ∧ (l ^^^ 1) = 2 * (l / 2) + 1) ∨
    (l = 2 * (l / 2) + 1 ∧ (l ^^^ 1) = 2 * (l / 2)) := by
  have h := litNeg_eq l
  unfold litNeg at h
  rcases Nat.mod_two_eq_zero_or_one l with hm | hm
  · left; simp [hm] at h; omega
  · right; simp [hm] at h; omega

theorem k6_nat_xor1_xor1 (l : Nat) : (l ^^^ 1) ^^^ 1 = l := by
  rcases k6_nat_xor1_cases l with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases k6_nat_xor1_cases (l ^^^ 1) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

theorem k6_slab_drop_exact {α : Type _} (p s : List α) {k : Nat} (hk : p.length = k) :
    (p ++ s).drop k = s := by
  rw [List.drop_append_of_le_length (by omega), ← hk, List.drop_length, List.nil_append]

theorem k6_fullState_lengthsOk_scratch {c : FullCfg} {s : FullState} {scr' : List (BitVec 32)}
    (hlen : s.LengthsOk c) (hscr : scr'.length = c.scratch_cap) :
    ({ s with scratch := { s.scratch with scratch_buf := scr' } } : FullState).LengthsOk c :=
  ⟨hlen.core_ok, { hlen.scratch_ok with scratch_buf_len := hscr }⟩

theorem k6_bv32_lt31_and_mask {x : BitVec 32} (hx : x.toNat < 2 ^ 31) :
    x &&& 0x7FFFFFFF#32 = x ∧ x &&& 0x80000000#32 = 0#32 :=
  ⟨by c0_bv_bit_grind, by c0_bv_bit_grind⟩

theorem k6_bv32_or_bin_mask {x : BitVec 32} (hx : x.toNat < 2 ^ 31) :
    (x ||| 0x80000000#32) &&& 0x7FFFFFFF#32 = x ∧
      (x ||| 0x80000000#32) &&& 0x80000000#32 = 0x80000000#32 :=
  ⟨by c0_bv_bit_grind, by c0_bv_bit_grind⟩

theorem k6_bv32_shl1_or_bit {pick ph : BitVec 32} {nv mv : Nat}
    (hp : pick.toNat < nv) (hnv : nv ≤ mv) (hmv : mv ≤ 8192) (hph : ph.toNat < 2) :
    ((pick <<< (1 : Nat)) ||| ph).toNat = 2 * pick.toNat + ph.toNat ∧
    ((pick <<< (1 : Nat)) ||| ph).toNat < 2 * nv := by
  have h1 : (pick <<< (1 : Nat)).toNat = 2 * pick.toNat := by
    rw [BitVec.toNat_shiftLeft]; simp; omega
  have h2 : ((pick <<< (1 : Nat)) ||| ph).toNat = 2 * pick.toNat + ph.toNat := by
    rcases (by omega : ph.toNat = 0 ∨ ph.toNat = 1) with hz | ho
    · have : ph = 0#32 := BitVec.eq_of_toNat_eq hz; subst this; simp [h1]
    · have : ph = 1#32 := BitVec.eq_of_toNat_eq ho; subst this
      rw [BitVec.toNat_or, h1, show (1#32 : BitVec 32).toNat = 1 from rfl,
        show 2 * pick.toNat = 2 ^ 1 * pick.toNat by omega]
      exact (Nat.two_pow_add_eq_or_of_lt (by decide : 1 < 2 ^ 1) pick.toNat).symm
  exact ⟨h2, by omega⟩

theorem k6_vals_some {E : K6Sub} {ks : K6State} (hsh : ks.ShapesOk E)
    {l : Nat} {v : BitVec 8} (hl : l < sz2V E) (hv : ks.vals[l]?.getD 0#8 = v) :
    ks.vals[l]? = some v := by
  have hvl : l < ks.vals.length := by rw [hsh.vals_len]; exact hl
  rw [List.getElem?_eq_getElem hvl, Option.getD_some] at hv
  rw [List.getElem?_eq_getElem hvl, hv]

theorem k6TailEq_putArr_nonTail {L : K6Layout} {ks : K6State} {f : K6ArrField}
    (hf : f ≠ .lvlArr ∧ f ≠ .rsn ∧ f ≠ .flags ∧ f ≠ .whead)
    (i : Nat) (val : BitVec 32) : K6TailEq L ks (ks.putArr f i val) := by
  refine ⟨by cases f <;> rfl, by cases f <;> rfl, fun v _ _ => ?_⟩
  cases f <;> simp only [ne_eq, not_true_eq_false, false_and, and_false] at hf <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem k6TailEq_putArr_var {L : K6Layout} {ks : K6State} {f : K6ArrField}
    (hf : f = .lvlArr ∨ f = .rsn ∨ f = .flags) {i : Nat} (hi : i < ks.nv.toNat)
    (val : BitVec 32) : K6TailEq L ks (ks.putArr f i val) := by
  refine ⟨by cases f <;> rfl, by cases f <;> rfl, fun v hv _ => ?_⟩
  have hne : i ≠ v := by omega
  rcases hf with rfl | rfl | rfl <;> dsimp only [K6State.putArr]
  · exact ⟨List.getElem?_set_ne hne, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, List.getElem?_set_ne hne, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, List.getElem?_set_ne hne, rfl, rfl, rfl, rfl⟩

theorem k6TailEq_putVal {L : K6Layout} {ks : K6State} {i : Nat} (hi : i < 2 * ks.nv.toNat)
    (val : BitVec 8) : K6TailEq L ks (ks.putVal i val) := by
  refine ⟨rfl, rfl, fun v hv _ => ?_⟩
  have hne0 : i ≠ 2 * v := by omega
  have hne1 : i ≠ 2 * v + 1 := by omega
  exact ⟨rfl, rfl, rfl, List.getElem?_set_ne hne0, List.getElem?_set_ne hne1, rfl, rfl⟩

theorem k6TailEq_putArr_whead {L : K6Layout} {ks : K6State} {i : Nat} (hi : i < 2 * ks.nv.toNat)
    (val : BitVec 32) : K6TailEq L ks (ks.putArr .whead i val) := by
  refine ⟨rfl, rfl, fun v hv _ => ?_⟩
  have hne0 : i ≠ 2 * v := by omega
  have hne1 : i ≠ 2 * v + 1 := by omega
  exact ⟨rfl, rfl, rfl, rfl, rfl, List.getElem?_set_ne hne0, List.getElem?_set_ne hne1⟩

theorem k6_list_nodup_getElem_inj {α : Type} {xs : List α} (hnd : xs.Nodup)
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) (hij : xs[i] = xs[j]) : i = j := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons x tl ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnot, hnd_tl⟩
    cases i <;> cases j
    · rfl
    · exfalso; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hij
      exact hnot (hij ▸ List.getElem_mem (by simp at hj; omega))
    · exfalso; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hij
      exact hnot (hij ▸ List.getElem_mem (by simp at hi; omega))
    · simp only [List.getElem_cons_succ] at hij
      exact congrArg Nat.succ (ih hnd_tl (by simp at hi; omega) (by simp at hj; omega) hij)

theorem k6_nodup_subset_length {n : Nat} :
    ∀ {xs : List Nat}, xs.Nodup → (∀ x ∈ xs, x < n) → xs.length ≤ n := by
  induction n with
  | zero =>
    intro xs _ hlt; cases xs with
    | nil => simp
    | cons x _ => exact absurd (hlt x List.mem_cons_self) (by omega)
  | succ k ih =>
    intro xs hnd hlt
    by_cases hmem : k ∈ xs
    · have hnd' := hnd.erase k
      have hlt' : ∀ x ∈ xs.erase k, x < k := fun x hx => by
        have hne : x ≠ k := fun h => by subst h; exact List.Nodup.not_mem_erase hnd hx
        have := hlt x (List.mem_of_mem_erase hx); omega
      have hle := ih hnd' hlt'
      have hlen := List.length_erase_of_mem hmem
      omega
    · have hle := ih hnd (fun x hx => by
        have := hlt x hx; have : x ≠ k := fun h => hmem (h ▸ hx); omega)
      omega

theorem k6_nodup_mem_of_length_ge {n : Nat} {xs : List Nat} (hnd : xs.Nodup)
    (hlt : ∀ x ∈ xs, x < n) (hlen : n ≤ xs.length) {v : Nat} (hv : v < n) : v ∈ xs := by
  by_cases hmem : v ∈ xs
  · exact hmem
  · exfalso
    have hle := k6_nodup_subset_length (List.nodup_cons.mpr ⟨hmem, hnd⟩) fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hv
      · exact hlt x hx'
    simp at hle; omega

private theorem k6_count_set_eq {α : Type} [BEq α] [LawfulBEq α] (xs : List α) {i : Nat}
    (hi : i < xs.length) (v a : α) :
    (xs.set i v).count a + (if xs[i] == a then 1 else 0) =
      xs.count a + (if v == a then 1 else 0) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x tl ih =>
    cases i with
    | zero => simp [List.count_cons]; omega
    | succ i' =>
      simp only [List.set_cons_succ, List.count_cons, List.getElem_cons_succ]
      have := ih (i := i') (by simp at hi; omega); omega

theorem k6_list_swap_perm {α : Type} [BEq α] [LawfulBEq α] (xs : List α) {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) :
    ((xs.set i xs[j]).set j xs[i]).Perm xs := by
  rw [List.perm_iff_count]; intro a
  have h1 := k6_count_set_eq xs hi xs[j] a
  have h2 := k6_count_set_eq (xs.set i xs[j]) (i := j) (by simp [hj]) xs[i] a
  by_cases hij : i = j
  · subst hij; simp only [List.getElem_set_self] at h2; omega
  · simp only [List.getElem_set_ne hij] at h2; omega

theorem k6_drop_take_set_swap {α : Type} [BEq α] [LawfulBEq α] (xs : List α) {off sz p q : Nat}
    (hp : p < sz) (hq : q < sz) (hbd : off + sz ≤ xs.length) :
    (((xs.set (off + p) (xs[off + q]'(by omega))).set (off + q)
        (xs[off + p]'(by omega))).drop off |>.take sz).Perm ((xs.drop off).take sz) := by
  have hlen : ((xs.drop off).take sz).length = sz := by simp; omega
  have h1 : (((xs.set (off + p) (xs[off + q]'(by omega))).set (off + q)
      (xs[off + p]'(by omega))).drop off).take sz =
      (((xs.drop off).take sz).set p (((xs.drop off).take sz)[q]'(by omega))).set q
        (((xs.drop off).take sz)[p]'(by omega)) := by
    apply List.ext_getElem?; intro k
    by_cases hk : k < sz
    · have hk1 : k < (((xs.set (off + p) xs[off + q]).set (off + q) xs[off + p]).drop off
          |>.take sz).length := by simp; omega
      have hk2 : k < ((((xs.drop off).take sz).set p ((xs.drop off).take sz)[q]).set q
          ((xs.drop off).take sz)[p]).length := by simp [hlen]; exact hk
      rw [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2]
      simp only [List.getElem_take, List.getElem_drop, Option.some.injEq]
      by_cases hkq : k = q
      · subst hkq
        rw [List.getElem_set_self (by simp; omega), List.getElem_set_self (by simp [hlen, hq])]
      · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (Ne.symm hkq)]
        by_cases hkp : k = p
        · subst hkp
          rw [List.getElem_set_self (by simp; omega), List.getElem_set_self (by simp [hlen, hp])]
        · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (Ne.symm hkp)]
          simp [List.getElem_take, List.getElem_drop]
    · have hk1 : (((xs.set (off + p) xs[off + q]).set (off + q) xs[off + p]).drop off
          |>.take sz).length ≤ k := by simp; omega
      have hk2 : ((((xs.drop off).take sz).set p ((xs.drop off).take sz)[q]).set q
          ((xs.drop off).take sz)[p]).length ≤ k := by simp [hlen]; omega
      rw [List.getElem?_eq_none hk1, List.getElem?_eq_none hk2]
  rw [h1]; exact k6_list_swap_perm ((xs.drop off).take sz) (by omega) (by omega)

theorem k6_drop_take_set_out {α : Type} (xs : List α) {off sz idx : Nat} (v : α)
    (hout : idx < off ∨ off + sz ≤ idx) :
    ((xs.set idx v).drop off).take sz = (xs.drop off).take sz := by
  apply List.ext_getElem
  · simp [List.length_take, List.length_drop, List.length_set]
  · intro k hk1 _
    have : k < sz ∧ off + k < xs.length := by simp at hk1; omega
    simp only [List.getElem_take, List.getElem_drop]
    rw [List.getElem_set_ne (by omega)]

theorem k6_list_flatten_set_perm {α : Type} (xs : List (List α)) {i : Nat} (hi : i < xs.length)
    (a : α) : (xs.set i (a :: xs[i])).flatten.Perm (a :: xs.flatten) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x tl ih =>
    cases i with
    | zero => simp
    | succ i' =>
      simp only [List.set_cons_succ, List.flatten_cons, List.getElem_cons_succ]
      exact (List.Perm.append_left x (ih (by simp at hi; omega))).trans List.perm_middle

theorem k6_arena_take2 {ar : List (BitVec 32)} {off acap : Nat} {a b : BitVec 32}
    (hlen : ar.length = acap) (h1 : off + 1 < acap) :
    ((((ar.set off a).set (off + 1) b).drop off).take 2).map BitVec.toNat =
      [a.toNat, b.toNat] := by
  have hlen0 : (ar.set off a).length = acap := by rw [List.length_set, hlen]
  have hlen1 : ((ar.set off a).set (off + 1) b).length = acap := by rw [List.length_set, hlen0]
  apply List.ext_getElem
  · simp only [List.length_map, List.length_take, List.length_drop, hlen1,
      List.length_cons, List.length_nil]
    omega
  · intro k hk1 _
    have hk2 : k < 2 := by simp at hk1; omega
    simp only [List.getElem_map, List.getElem_take, List.getElem_drop]
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · simp only [Nat.add_zero, List.getElem_cons_zero]
      rw [List.getElem_set_ne (by omega : off + 1 ≠ off), List.getElem_set_self]
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      rw [List.getElem_set_self]

end LeanQbe.T.Examples.Kissat.Proof.Kitten

end
