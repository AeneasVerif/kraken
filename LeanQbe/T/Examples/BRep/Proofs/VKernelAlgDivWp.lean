/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgCoreWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.WnfAttr
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 Exact Multi-Limb Division WP Proofs (`BRep/Proofs/VKernelAlgDivWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100% #assert_std3`) WP proofs for:
- `brep_vkalg_divrem_shl1_wp` (fn 10a)
- `brep_vkalg_divrem_sub_trim_wp` (fn 10b)
- `brep_vkalg_bi_divrem_mag_wp` (fn 10)
- `brep_vkalg_bi_div_exact_wp` (fn 11)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelAlg
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Reusable `Prefix4` Framing & Bit-Shift Arithmetic Helpers -/

public theorem vkAlg_prefix4_open {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 4 ⋆ R) m) :
    (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆
     VkAlgNumSlot tmpPtr ⋆ VkAlgNumSlot (tmpPtr + 32#64) ⋆
     VkAlgWordSlots (tmpPtr + 64#64) 8 ⋆ R) m := by
  unfold VkAlgArenaPrefixAt at hm
  have h1 := vkAlgWordSlots_split_sep (n := 16) 4 (by omega)
    (fperm% hm : (VkAlgWordSlots tmpPtr 16 ⋆ _) m)
  have h2 := vkAlgWordSlots_split_sep (n := 12) 4 (by omega)
    (fperm% h1 : (VkAlgWordSlots (tmpPtr + BitVec.ofNat 64 (8 * 4)) 12 ⋆ _) m)
  rw [vkAlg_bv64_add_ofNat] at h2
  change (VkAlgNumSlot (tmpPtr + 32#64) ⋆ VkAlgWordSlots (tmpPtr + 64#64) 8 ⋆
    (VkAlgNumSlot tmpPtr ⋆ (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ R))) m at h2
  exact fperm% h2

public theorem vkAlg_prefix4_close {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆
           VkAlgNumSlot tmpPtr ⋆ VkAlgNumSlot (tmpPtr + 32#64) ⋆
           VkAlgWordSlots (tmpPtr + 64#64) 8 ⋆ R) m) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 4 ⋆ R) m := by
  have h0 : (VkAlgWordSlots (tmpPtr + BitVec.ofNat 64 (8 * 4)) 4 ⋆
      VkAlgWordSlots (tmpPtr + BitVec.ofNat 64 (8 * 4) + BitVec.ofNat 64 (8 * 4)) (12 - 4) ⋆
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgNumSlot tmpPtr ⋆ R)) m := by
    rw [vkAlg_bv64_add_ofNat]
    change (VkAlgNumSlot (tmpPtr + 32#64) ⋆ VkAlgWordSlots (tmpPtr + 64#64) 8 ⋆
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgNumSlot tmpPtr ⋆ R)) m
    exact fperm% hm
  have h1 := vkAlgWordSlots_join_sep (n := 12) 4 (by omega) h0
  have h2 : (VkAlgWordSlots tmpPtr 4 ⋆
      VkAlgWordSlots (tmpPtr + BitVec.ofNat 64 (8 * 4)) (16 - 4) ⋆
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ R)) m := by
    change (VkAlgNumSlot tmpPtr ⋆ VkAlgWordSlots (tmpPtr + BitVec.ofNat 64 (8 * 4)) 12 ⋆
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ R)) m
    exact fperm% h1
  have h3 := vkAlgWordSlots_join_sep (n := 16) 4 (by omega) h2
  unfold VkAlgArenaPrefixAt; exact fperm% h3

public theorem vkAlg_wordSlots8_split {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots p 8 ⋆ R) m) :
    (VkAlgNumSlot p ⋆ VkAlgNumSlot (p + 32#64) ⋆ R) m :=
  vkAlgWordSlots_split_sep (n := 8) 4 (by omega) hm

public theorem vkAlg_wordSlots8_join {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgNumSlot p ⋆ VkAlgNumSlot (p + 32#64) ⋆ R) m) :
    (VkAlgWordSlots p 8 ⋆ R) m :=
  vkAlgWordSlots_join_sep (n := 8) 4 (by omega) hm

public theorem vkAlg_nat_or_eq_add_mod {k a b : Nat} (ha : a % 2 ^ k = 0) (hb : b < 2 ^ k) :
    a ||| b = a + b :=
  LeanQbe.T.FC.Wnf.nat_or_eq_add_of_mod_lt ha hb

public theorem vkAlg_nat_or_eq_add_lt {k a b : Nat} (ha : a < 2 ^ k) (hb : b % 2 ^ k = 0) :
    a ||| b = a + b :=
  LeanQbe.T.FC.Wnf.nat_or_eq_add_of_lt_mod ha hb

public theorem vkAlgNumWf_mk {limbs : List Nat} {off len neg : Nat}
    (h1 : off ≤ limbs.length) (h2 : len ≤ limbs.length - off) (h3 : neg ≤ 1)
    (h4 : len = 0 → neg = 0)
    (h5 : ∀ k, k < len → limbs.getD (off + k) 0 < vkAlgLimbBase)
    (h6 : 0 < len → 0 < limbs.getD (off + len - 1) 0) :
    VkAlgNumWf limbs ⟨off, len, neg, 0⟩ :=
  ⟨h1, h2, h3, h4, h5, h6⟩

public theorem vkAlg_limb_load_bv {limbsPtr offBv k : BitVec 64} {curL : List Nat}
    {R : Mem 64 → Prop} {ml : Mem 64}
    (hIdx : offBv.toNat + k.toNat < curL.length) (hLt64 : offBv.toNat + k.toNat < 2 ^ 64)
    (hm : (VkAlgU64ArrayAt limbsPtr curL ⋆ R) ml) :
    loadVal ml i64 (limbsPtr + (offBv + k) * (8 : BitVec 64)) =
      some (BitVec.ofNat 64 (curL[offBv.toNat + k.toNat]'hIdx)) := by
  have hAdd : (offBv + k).toNat = offBv.toNat + k.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hLt64]
  rw [vkAlg_bv64_mul8, hAdd]; exact vkAlgU64ArrayAt_load hIdx hm

public theorem vkAlg_limb_store_bv {limbsPtr offBv k : BitVec 64} {curL : List Nat} (v : Nat)
    {R : Mem 64 → Prop} {ml : Mem 64} (hv : v < 2 ^ 64)
    (hIdx : offBv.toNat + k.toNat < curL.length) (hLt64 : offBv.toNat + k.toNat < 2 ^ 64)
    (hm : (VkAlgU64ArrayAt limbsPtr curL ⋆ R) ml) :
    storeOk ml i64 (limbsPtr + (offBv + k) * (8 : BitVec 64)) ∧
    (VkAlgU64ArrayAt limbsPtr (curL.set (offBv.toNat + k.toNat) v) ⋆ R)
      (storeMem ml i64 (limbsPtr + (offBv + k) * (8 : BitVec 64)) (BitVec.ofNat 64 v)) := by
  have hAdd : (offBv + k).toNat = offBv.toNat + k.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hLt64]
  obtain ⟨ok, hm'⟩ := vkAlgU64ArrayAt_store v hv hIdx hm
  have hA : limbsPtr + BitVec.ofNat 64 (8 * (offBv.toNat + k.toNat)) =
      limbsPtr + (offBv + k) * (8 : BitVec 64) := by rw [vkAlg_bv64_mul8, hAdd]
  rw [← hA]; exact ⟨ok, hm'⟩

public theorem vkAlg_pow_base_eq (n : Nat) : vkAlgLimbBase ^ n = 2 ^ (32 * n) := by
  have h1 : vkAlgLimbBase = 2 ^ 32 := by unfold vkAlgLimbBase; decide
  rw [h1, ← Nat.pow_mul]

private theorem vk_limbsVal_bit {xs : List Nat} (hb : ∀ w ∈ xs, w < vkAlgLimbBase)
    {pos : Nat} (hli : pos / 32 < xs.length) :
    (vkAlgLimbsVal xs / 2 ^ pos) % 2 = (xs[pos / 32]'hli / 2 ^ (pos % 32)) % 2 := by
  let li := pos / 32; let bi := pos % 32
  have hpos : pos = 32 * li + bi := by dsimp [li, bi]; omega
  have hbi : bi < 32 := Nat.mod_lt pos (by decide)
  have hsp : xs = xs.take li ++ [xs[li]'hli] ++ xs.drop (li + 1) := by
    apply List.ext_getElem (by simp)
    intro k hk1 hk2
    have htl : (xs.take li).length = li := by rw [List.length_take, Nat.min_eq_left (by omega)]
    by_cases h1 : k < li
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by omega)]; simp
    · by_cases h2 : k = li
      · subst h2
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
        simp [htl]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_append, List.length_singleton, htl, List.getElem_drop]
        congr 1; omega
  have hval : vkAlgLimbsVal xs =
      vkAlgLimbsVal (xs.take li) +
      2 ^ (32 * li) * (xs[li]'hli + 2 ^ 32 * vkAlgLimbsVal (xs.drop (li + 1))) := by
    conv => lhs; rw [hsp]
    rw [vkAlgLimbsVal_append, vkAlgLimbsVal_snoc, List.length_append, List.length_singleton,
      List.length_take_of_le (Nat.le_of_lt hli), vkAlg_pow_base_eq, vkAlg_pow_base_eq]
    have hpow : 2 ^ (32 * (li + 1)) = 2 ^ (32 * li) * 2 ^ 32 := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
    rw [hpow, Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add]
  have htkLt : vkAlgLimbsVal (xs.take li) < 2 ^ (32 * li) := by
    have h := vkAlgLimbsVal_lt_pow (xs.take li) fun w hw => hb w (List.mem_of_mem_take hw)
    rwa [List.length_take_of_le (Nat.le_of_lt hli), vkAlg_pow_base_eq] at h
  have hdiv1 : vkAlgLimbsVal xs / 2 ^ (32 * li) =
      xs[li]'hli + 2 ^ 32 * vkAlgLimbsVal (xs.drop (li + 1)) := by
    rw [hval, Nat.add_comm, Nat.mul_add_div (Nat.pow_pos (by omega)),
      Nat.div_eq_of_lt htkLt, Nat.add_zero]
  have hsplit32 : 2 ^ 32 = 2 ^ bi * (2 * 2 ^ (31 - bi)) := by
    have h2 : 2 * 2 ^ (31 - bi) = 2 ^ (32 - bi) := by
      rw [show 32 - bi = (31 - bi) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    rw [h2, ← Nat.pow_add, show bi + (32 - bi) = 32 by omega]
  have hL : (vkAlgLimbsVal xs / 2 ^ pos) % 2 = (xs[li]'hli / 2 ^ bi) % 2 := by
    rw [hpos, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdiv1, hsplit32, Nat.mul_assoc,
      Nat.add_comm, Nat.mul_add_div (Nat.pow_pos (by omega)), Nat.mul_assoc, Nat.mul_add_mod]
  exact hL

private theorem vk_limbsVal_slice_bit_zero {xs : List Nat} {qOff alen pos : Nat}
    (hfit : qOff + alen ≤ xs.length) (hli : pos / 32 < alen)
    (hbd : ∀ j, j < alen → xs.getD (qOff + j) 0 < vkAlgLimbBase)
    (hmod : vkAlgLimbsVal ((xs.drop qOff).take alen) % 2 ^ (pos + 1) = 0) :
    (xs[qOff + pos / 32]'(by omega) / 2 ^ (pos % 32)) % 2 = 0 := by
  let sl := (xs.drop qOff).take alen
  have hslLen : sl.length = alen := by dsimp [sl]; simp; omega
  have hsb : ∀ w ∈ sl, w < vkAlgLimbBase := by
    intro w hw; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
    have hj' : j < alen := by rwa [hslLen] at hj
    have h1 := hbd j hj'
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at h1
    simpa [sl] using h1
  have hbit := vk_limbsVal_bit hsb (by rw [hslLen]; exact hli)
  have hget : sl[pos / 32]'(by rw [hslLen]; exact hli) = xs[qOff + pos / 32]'(by omega) := by
    simp [sl]
  rw [hget] at hbit; rw [← hbit]
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hmod
  rw [hk, Nat.pow_succ, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.pow_pos (by omega))]
  exact Nat.mul_mod_right 2 k

private theorem vk_bit_or_add {w bi : Nat} (hw : w < 2 ^ 32) (hbi : bi < 32)
    (hzero : (w / 2 ^ bi) % 2 = 0) :
    (BitVec.ofNat 64 w ||| (1#64 <<< BitVec.ofNat 64 bi)) = BitVec.ofNat 64 (w + 2 ^ bi) ∧
    w + 2 ^ bi < vkAlgLimbBase := by
  have hpowLt : 2 ^ bi < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) hbi
  have hsh : (1#64 <<< BitVec.ofNat 64 bi).toNat = 2 ^ bi := by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, vkAlg_bv64_ofNat_toNat (by omega)]
    simp only [BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.one_mul]
    rw [Nat.mod_eq_of_lt (by omega : bi < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 2 ^ bi < 2 ^ 64)]
  let lo := w % 2 ^ bi
  let hi := 2 ^ (bi + 1) * ((w / 2 ^ bi) / 2)
  have hloLt : lo < 2 ^ bi := Nat.mod_lt _ (Nat.pow_pos (by omega))
  have hwDecomp : w = lo + hi := by
    have h1 : w = lo + 2 ^ bi * (w / 2 ^ bi) := (Nat.mod_add_div w (2 ^ bi)).symm
    have h2 : w / 2 ^ bi = 2 * ((w / 2 ^ bi) / 2) := by omega
    rw [h1, h2, ← Nat.mul_assoc, show 2 ^ bi * 2 = 2 ^ (bi + 1) by rw [Nat.pow_succ]]
  have hhiMod1 : hi % 2 ^ bi = 0 := by
    dsimp [hi]; rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_mod_right]
  have hhiMod2 : hi % 2 ^ (bi + 1) = 0 := Nat.mul_mod_right _ _
  have haddLt : w + 2 ^ bi < 2 ^ 32 := by
    have hdivLe : (w / 2 ^ bi) / 2 + 1 ≤ 2 ^ (32 - (bi + 1)) := by
      have hmul : 2 ^ (bi + 1) * ((w / 2 ^ bi) / 2) < 2 ^ (bi + 1) * 2 ^ (32 - (bi + 1)) := by
        rw [← Nat.pow_add, show bi + 1 + (32 - (bi + 1)) = 32 by omega]
        dsimp [hi] at hwDecomp; omega
      have := Nat.lt_of_mul_lt_mul_left hmul; omega
    have hmulLe : 2 ^ (bi + 1) * ((w / 2 ^ bi) / 2 + 1) ≤ 2 ^ 32 := by
      have := Nat.mul_le_mul_left (2 ^ (bi + 1)) hdivLe
      rwa [← Nat.pow_add, show bi + 1 + (32 - (bi + 1)) = 32 by omega] at this
    have hstep : 2 ^ (bi + 1) * ((w / 2 ^ bi) / 2 + 1) = hi + 2 ^ bi + 2 ^ bi := by
      dsimp [hi]; rw [Nat.mul_add, Nat.mul_one, Nat.pow_succ]; omega
    omega
  have h1Or : (hi + 2 ^ bi) % 2 ^ bi = 0 := by
    rw [Nat.add_mod, hhiMod1, Nat.mod_self]; simp
  have horEq : w ||| 2 ^ bi = w + 2 ^ bi := by
    have h2pow : 2 ^ bi < 2 ^ (bi + 1) := by
      rw [Nat.pow_succ]; have := Nat.pow_pos (a := 2) (n := bi) (by omega); omega
    have hloOr : lo ||| hi = lo + hi := vkAlg_nat_or_eq_add_lt hloLt hhiMod1
    rw [hwDecomp, ← hloOr, Nat.or_assoc, vkAlg_nat_or_eq_add_mod hhiMod2 h2pow,
      vkAlg_nat_or_eq_add_lt hloLt h1Or]; omega
  refine ⟨BitVec.eq_of_toNat_eq ?_, by unfold vkAlgLimbBase; exact haddLt⟩
  rw [BitVec.toNat_or, vkAlg_bv64_ofNat_toNat (by omega), hsh,
    vkAlg_bv64_ofNat_toNat (by omega), horEq]

private theorem vk_bv64_shl1_or_bit {w bit : Nat} (hw : w < vkAlgLimbBase) (hbit : bit ≤ 1) :
    let v := 2 * w + bit
    ((BitVec.ofNat 64 w <<< 1#64) ||| BitVec.ofNat 64 bit) = BitVec.ofNat 64 v ∧
    (((BitVec.ofNat 64 w <<< 1#64) ||| BitVec.ofNat 64 bit) &&& 0xFFFFFFFF#64) =
      BitVec.ofNat 64 (v % vkAlgLimbBase) ∧
    (((BitVec.ofNat 64 w <<< 1#64) ||| BitVec.ofNat 64 bit) >>> 32#64).toNat =
      v / vkAlgLimbBase ∧ v / vkAlgLimbBase ≤ 1 := by
  have hw64 : w < 2 ^ 64 := by unfold vkAlgLimbBase at hw; omega
  have hsh : (BitVec.ofNat 64 w <<< 1#64).toNat = 2 * w := by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, vkAlg_bv64_ofNat_toNat hw64,
      show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
      Nat.mod_eq_of_lt (by unfold vkAlgLimbBase at hw; omega)]
  have hor : (2 * w) ||| bit = 2 * w + bit :=
    vkAlg_nat_or_eq_add_mod (k := 1) (by omega) (by omega)
  have hEq : ((BitVec.ofNat 64 w <<< 1#64) ||| BitVec.ofNat 64 bit) =
      BitVec.ofNat 64 (2 * w + bit) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_or, hsh, vkAlg_bv64_ofNat_toNat (by omega),
      vkAlg_bv64_ofNat_toNat (by unfold vkAlgLimbBase at hw; omega), hor]
  refine ⟨hEq, ?_, ?_, by unfold vkAlgLimbBase at hw ⊢; omega⟩
  · rw [hEq]; apply BitVec.eq_of_toNat_eq
    rw [vkAlg_bv64_mask32_toNat, vkAlg_bv64_ofNat_toNat (by unfold vkAlgLimbBase at hw; omega),
      vkAlg_bv64_ofNat_toNat (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
  · rw [hEq, vkAlg_bv64_shr32_toNat, vkAlg_bv64_ofNat_toNat (by unfold vkAlgLimbBase at hw; omega)]

private theorem vk_divrem_arena_ro2 {arenaPtr limbsPtr tmpPtr aPtr bPtr outQPtr outRPtr : BitVec 64}
    {st : VkAlgArenaState} {a b : VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hm0 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆
            VkAlgNumSlot outQPtr ⋆ VkAlgNumSlot outRPtr ⋆ R) m)
    (hRoR : ∀ mR, R mR → VkAlgNumRoAt aPtr a mR ∧ VkAlgNumRoAt bPtr b mR) :
    ∃ mR : Mem 64, R mR ∧ VkAlgNumRoAt aPtr a mR ∧ VkAlgNumRoAt bPtr b mR ∧
      VkAlgNumRoAt aPtr a m ∧ VkAlgNumRoAt bPtr b m ∧ st.Wf ∧
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆
        (VkAlgNumSlot outQPtr ⋆ VkAlgNumSlot outRPtr ⋆ Eq mR)) m ∧
      (array64 arenaPtr [limbsPtr, BitVec.ofNat 64 st.len, BitVec.ofNat 64 st.cap, tmpPtr] ⋆
       VkAlgU64ArrayAt limbsPtr st.limbs ⋆
        (VkAlgNumSlot outQPtr ⋆ VkAlgNumSlot outRPtr ⋆ Eq mR)) m := by
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
    (fperm% hm0 : ((VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆
      VkAlgNumSlot outQPtr ⋆ VkAlgNumSlot outRPtr) ⋆ R) m)
  have hmEq0 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆
      (VkAlgNumSlot outQPtr ⋆ VkAlgNumSlot outRPtr ⋆ Eq mR)) m :=
    fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  obtain ⟨hARoR, hBRoR⟩ := hRoR mR hRm
  obtain ⟨hWf, hmAr0⟩ := vkAlgArenaLimbsAt_open hmEq0
  exact ⟨mR, hRm, hARoR, hBRoR, vkAlgNumRoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hARoR,
    vkAlgNumRoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hBRoR, hWf, hmEq0, hmAr0⟩

private theorem vk_divrem_len_le_b {xs : List Nat} {off rl : Nat} {st : VkAlgArenaState}
    {b : VkAlgNumModel} (hInB : VkAlgNumInArena st b)
    (hWf : VkAlgNumWf xs ⟨off, rl, 0, 0⟩)
    (hLt : vkAlgLimbsVal ((xs.drop off).take rl) < vkAlgLimbsVal (vkAlgNumSlice st.limbs b)) :
    rl ≤ b.len := by
  refine Classical.byContradiction fun hgt => ?_
  have hge := vkAlgLimbsVal_ge_pow_of_wf hWf (by dsimp; omega)
  have hvbLt := vkAlgLimbsVal_lt_pow (vkAlgNumSlice st.limbs b) (vkAlg_slice_all_lt_base hInB.2)
  rw [vkAlgNumSlice_length hInB.2.1 hInB.2.2.1] at hvbLt
  have hpowLe : vkAlgLimbBase ^ b.len ≤ vkAlgLimbBase ^ (rl - 1) :=
    Nat.pow_le_pow_right (by unfold vkAlgLimbBase; omega) (by omega)
  change vkAlgLimbBase ^ (rl - 1) ≤ vkAlgLimbsVal ((xs.drop off).take rl) at hge
  omega

private theorem vk_divrem_div_step_nosub {va vb qVal oldR p' bitN : Nat}
    (hMod : qVal % 2 ^ (p' + 1) = 0)
    (hDiv : va / 2 ^ (p' + 1) = (qVal / 2 ^ (p' + 1)) * vb + oldR)
    (hBit : bitN = (va / 2 ^ p') % 2) :
    qVal % 2 ^ p' = 0 ∧ va / 2 ^ p' = (qVal / 2 ^ p') * vb + (2 * oldR + bitN) := by
  obtain ⟨k0, hk0⟩ := Nat.dvd_of_mod_eq_zero hMod
  have hMod' : qVal % 2 ^ p' = 0 := by
    rw [hk0, Nat.pow_succ, Nat.mul_assoc, Nat.mul_mod_right]
  have hQDiv : qVal / 2 ^ p' = 2 * (qVal / 2 ^ (p' + 1)) := by
    have h1 : qVal / 2 ^ p' = 2 * k0 := by
      rw [hk0, Nat.pow_succ, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.pow_pos (by omega))]
    have h2 : qVal / 2 ^ (p' + 1) = k0 := by
      rw [hk0, Nat.mul_div_cancel_left _ (Nat.pow_pos (by omega))]
    rw [h1, h2]
  have hVaStep : va / 2 ^ p' = 2 * (va / 2 ^ (p' + 1)) + bitN := by
    rw [hBit, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    exact (Nat.div_add_mod (va / 2 ^ p') 2).symm
  refine ⟨hMod', ?_⟩
  rw [hQDiv, hVaStep, hDiv, Nat.mul_add, Nat.mul_assoc]; omega

private theorem vk_divrem_div_step_sub {va vb qVal oldR p' bitN : Nat}
    (hMod : qVal % 2 ^ (p' + 1) = 0)
    (hDiv : va / 2 ^ (p' + 1) = (qVal / 2 ^ (p' + 1)) * vb + oldR)
    (hBit : bitN = (va / 2 ^ p') % 2) (hGe : vb ≤ 2 * oldR + bitN) :
    (qVal + 2 ^ p') % 2 ^ p' = 0 ∧
    va / 2 ^ p' = ((qVal + 2 ^ p') / 2 ^ p') * vb + (2 * oldR + bitN - vb) := by
  obtain ⟨k0, hk0⟩ := Nat.dvd_of_mod_eq_zero hMod
  have hMod' : (qVal + 2 ^ p') % 2 ^ p' = 0 := by
    rw [hk0, Nat.pow_succ, Nat.mul_assoc, show 2 ^ p' * (2 * k0) + 2 ^ p' = 2 ^ p' * (2 * k0 + 1)
      by rw [Nat.mul_add, Nat.mul_one], Nat.mul_mod_right]
  have hQDiv : (qVal + 2 ^ p') / 2 ^ p' = 2 * (qVal / 2 ^ (p' + 1)) + 1 := by
    have h1 : (qVal + 2 ^ p') / 2 ^ p' = 2 * k0 + 1 := by
      rw [hk0, Nat.pow_succ, Nat.mul_assoc, show 2 ^ p' * (2 * k0) + 2 ^ p' = 2 ^ p' * (2 * k0 + 1)
        by rw [Nat.mul_add, Nat.mul_one], Nat.mul_div_cancel_left _ (Nat.pow_pos (by omega))]
    have h2 : qVal / 2 ^ (p' + 1) = k0 := by
      rw [hk0, Nat.mul_div_cancel_left _ (Nat.pow_pos (by omega))]
    rw [h1, h2]
  have hVaStep : va / 2 ^ p' = 2 * (va / 2 ^ (p' + 1)) + bitN := by
    rw [hBit, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    exact (Nat.div_add_mod (va / 2 ^ p') 2).symm
  refine ⟨hMod', ?_⟩
  rw [hQDiv, hVaStep, hDiv, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]; omega

private theorem vk_divrem_slice_eq_of_pref {xs ys : List Nat} {off len : Nat}
    (hx : off + len ≤ xs.length) (hy : off + len ≤ ys.length)
    (hpref : ∀ p, p < off + len → xs.getD p 0 = ys.getD p 0) :
    (xs.drop off).take len = (ys.drop off).take len := by
  apply List.ext_getElem (by simp; omega)
  intro j hj1 _
  have hj' : j < len := by simp at hj1; omega
  simp only [List.getElem_take, List.getElem_drop]
  have h1 := hpref (off + j) (by omega)
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at h1

private theorem vk_divrem_shift_zero_top {sL pL : List Nat} {off rl oldR bitN : Nat}
    (hSLen : sL.length = pL.length) (hFit : off + rl ≤ sL.length)
    (hRWfP : VkAlgNumWf pL ⟨off, rl, 0, 0⟩)
    (hBdS : ∀ j, j < rl → sL.getD (off + j) 0 < vkAlgLimbBase)
    (hOld : oldR = vkAlgLimbsVal ((pL.drop off).take rl))
    (hValS : vkAlgLimbsVal ((sL.drop off).take rl) = 2 * oldR + bitN) :
    VkAlgNumWf sL ⟨off, rl, 0, 0⟩ := by
  refine vkAlgNumWf_mk (by omega) (by omega) (by omega) (fun _ => rfl) hBdS fun hRlPos => ?_
  have hGePow : vkAlgLimbBase ^ (rl - 1) ≤ vkAlgLimbsVal ((sL.drop off).take rl) := by
    rw [hValS]; have hge := vkAlgLimbsVal_ge_pow_of_wf hRWfP (by dsimp; exact hRlPos)
    change vkAlgLimbBase ^ (rl - 1) ≤ vkAlgLimbsVal ((pL.drop off).take rl) at hge; omega
  have hSlLen : ((sL.drop off).take rl).length = rl := by simp; omega
  have hp := vkAlgLimbsVal_top_pos_of_ge_pow (xs := (sL.drop off).take rl)
    (by rw [hSlLen]; exact hRlPos)
    (fun w hw => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
      have := hBdS j (by rw [hSlLen] at hj; exact hj)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at this
      simpa [List.getElem_take, List.getElem_drop] using this)
    (by rw [hSlLen]; exact hGePow)
  simp only [hSlLen, List.getElem_take, List.getElem_drop] at hp
  rw [show off + rl - 1 = off + (rl - 1) by omega,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact hp

private theorem vk_divrem_sub_borrow_zero {dL : List Nat} {off rl r1Val vb br : Nat}
    (hFit : off + rl ≤ dL.length) (hBr01 : br ≤ 1)
    (hBdD : ∀ j, j < rl → dL.getD (off + j) 0 < vkAlgLimbBase)
    (hSum : vkAlgLimbsVal ((dL.drop off).take rl) + vb = r1Val + vkAlgLimbBase ^ rl * br)
    (hGe : vb ≤ r1Val) :
    vkAlgLimbsVal ((dL.drop off).take rl) = r1Val - vb := by
  have hLt : vkAlgLimbsVal ((dL.drop off).take rl) < vkAlgLimbBase ^ rl := by
    have h := vkAlgLimbsVal_lt_pow ((dL.drop off).take rl) fun w hw => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
      have hj' : j < rl := by simp at hj; omega
      have := hBdD j hj'
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at this
      simpa [List.getElem_take, List.getElem_drop] using this
    have hl : ((dL.drop off).take rl).length = rl := by simp; omega
    rwa [hl] at h
  have hBr0 : br = 0 := by
    by_cases h1 : br = 1
    · rw [h1, Nat.mul_one] at hSum; omega
    · omega
  rw [hBr0, Nat.mul_zero, Nat.add_zero] at hSum; omega

private theorem vk_divrem_eq1_branch {st : VkAlgArenaState}
    (hWf : st.Wf) (hFit : 1 ≤ st.cap - st.len) :
    let st1 : VkAlgArenaState := ⟨st.limbs.set st.len 1, st.len + 1, st.cap⟩
    let rq : VkAlgNumModel := ⟨st.len, 1, 0, 0⟩
    let rr : VkAlgNumModel := ⟨st.len + 1, 0, 0, 0⟩
    st1.Wf ∧ st.Extends st1 ∧ VkAlgNumInArena st1 rq ∧ VkAlgNumInArena st1 rr ∧
    vkAlgLimbsVal (vkAlgNumSlice st1.limbs rq) = 1 ∧
    vkAlgLimbsVal (vkAlgNumSlice st1.limbs rr) = 0 := by
  have hLen := hWf.1; have hCap := hWf.2.1; have hLLen := hWf.2.2.1; have hBd := hWf.2.2.2
  have hBaseV : vkAlgLimbBase = 0x100000000 := rfl
  let st1 : VkAlgArenaState := ⟨st.limbs.set st.len 1, st.len + 1, st.cap⟩
  let rq : VkAlgNumModel := ⟨st.len, 1, 0, 0⟩
  let rr : VkAlgNumModel := ⟨st.len + 1, 0, 0, 0⟩
  refine ⟨⟨by dsimp [st1]; omega, hCap, by simp [hLLen], fun i hi => ?_⟩,
    ⟨rfl, by dsimp [st1]; omega, fun i hi => ?_⟩,
    ⟨by dsimp [rq, st1]; omega, vkAlgNumWf_mk (by simp [hLLen]; omega)
      (by simp [hLLen]; omega) (by omega) (fun h => by omega) (fun k hk => ?_) (fun _ => ?_)⟩,
    ⟨by dsimp [rr, st1]; omega, vkAlgNumWf_mk (by simp [hLLen]; omega)
      (Nat.zero_le _) (by omega) (fun _ => rfl) (fun _ hk => by omega)
      (fun hk => by omega)⟩,
    ?_, by simp [vkAlgNumSlice, vkAlgLimbsVal]⟩
  · dsimp [st1] at hi ⊢; by_cases hlt : i < st.len
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hLLen]; omega),
        Option.getD_some, List.getElem_set_ne (by omega)]
      have := hBd i hlt
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        at this
    · have hiE : i = st.len := by omega
      subst hiE; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hLLen]; omega),
        Option.getD_some, List.getElem_set_self]; omega
  · dsimp [st1]; rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [hLLen]; omega), Option.getD_some,
      List.getElem_set_ne (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), Option.getD_some]
  · have hk0 : k = 0 := by omega
    subst hk0; dsimp [st1]; rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [hLLen]; omega), Option.getD_some, List.getElem_set_self]
    omega
  · dsimp [st1]; rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [hLLen]; omega), Option.getD_some, List.getElem_set_self]
    omega
  · have h1 : vkAlgNumSlice st1.limbs rq = [1] := by
      apply List.ext_getElem (by simp [vkAlgNumSlice, rq, st1, hLLen]; omega)
      intro k hk1 _; have hk0 : k = 0 := by simp [vkAlgNumSlice, rq, st1, hLLen] at hk1; omega
      subst hk0; simp [vkAlgNumSlice, rq, st1]
    rw [h1]; simp [vkAlgLimbsVal]

private theorem vk_divrem_sub_setbit_inv {st : VkAlgArenaState} {a b : VkAlgNumModel}
    {pL dL : List Nat} {pos rl2 : BitVec 64} {oldR bitN : Nat}
    (hFit : a.len + b.len + 1 ≤ st.cap - st.len) (hInB : VkAlgNumInArena st b)
    (hPLen : pL.length = st.cap) (hDLen : dL.length = st.cap)
    (hPosGt : 0 < pos.toNat) (hPosLe : pos.toNat ≤ 32 * a.len)
    (hPrefP : ∀ p, p < st.len → pL.getD p 0 = st.limbs.getD p 0)
    (hPrefD : ∀ p, p < st.len + a.len → dL.getD p 0 = pL.getD p 0)
    (hQBdP : ∀ j, j < a.len → pL.getD (st.len + j) 0 < vkAlgLimbBase)
    (hQModP : vkAlgLimbsVal ((pL.drop st.len).take a.len) % 2 ^ pos.toNat = 0)
    (hDivP : vkAlgLimbsVal (vkAlgNumSlice st.limbs a) / 2 ^ pos.toNat =
      (vkAlgLimbsVal ((pL.drop st.len).take a.len) / 2 ^ pos.toNat) *
        vkAlgLimbsVal (vkAlgNumSlice st.limbs b) + oldR)
    (hOldLt : oldR < vkAlgLimbsVal (vkAlgNumSlice st.limbs b)) (hBit01 : bitN ≤ 1)
    (hBitVa : bitN = (vkAlgLimbsVal (vkAlgNumSlice st.limbs a) / 2 ^ (pos.toNat - 1)) % 2)
    (hGe : vkAlgLimbsVal (vkAlgNumSlice st.limbs b) ≤ 2 * oldR + bitN)
    (hRl2Val : vkAlgLimbsVal ((dL.drop (st.len + a.len)).take rl2.toNat) =
      2 * oldR + bitN - vkAlgLimbsVal (vkAlgNumSlice st.limbs b))
    (hRl2Wf : VkAlgNumWf dL ⟨st.len + a.len, rl2.toNat, 0, 0⟩) :
    let p' := pos.toNat - 1
    have hQIdx : st.len + p' / 32 < dL.length := by dsimp [p']; omega
    let newQw := dL[st.len + p' / 32]'hQIdx + 2 ^ (p' % 32)
    let dL2 := dL.set (st.len + p' / 32) newQw
    newQw < vkAlgLimbBase ∧
    (BitVec.ofNat 64 (dL[st.len + p' / 32]'hQIdx) ||| (1#64 <<< BitVec.ofNat 64 (p' % 32))) =
      BitVec.ofNat 64 newQw ∧
    rl2.toNat ≤ b.len ∧ dL2.length = st.cap ∧
    (∀ p, p < st.len → dL2.getD p 0 = st.limbs.getD p 0) ∧
    (∀ j, j < a.len → dL2.getD (st.len + j) 0 < vkAlgLimbBase) ∧
    VkAlgNumWf dL2 ⟨st.len + a.len, rl2.toNat, 0, 0⟩ ∧
    vkAlgLimbsVal ((dL2.drop st.len).take a.len) % 2 ^ p' = 0 ∧
    vkAlgLimbsVal (vkAlgNumSlice st.limbs a) / 2 ^ p' =
      (vkAlgLimbsVal ((dL2.drop st.len).take a.len) / 2 ^ p') *
        vkAlgLimbsVal (vkAlgNumSlice st.limbs b) +
      vkAlgLimbsVal ((dL2.drop (st.len + a.len)).take rl2.toNat) ∧
    vkAlgLimbsVal ((dL2.drop (st.len + a.len)).take rl2.toNat) <
      vkAlgLimbsVal (vkAlgNumSlice st.limbs b) := by
  let p' := pos.toNat - 1
  have hLiLt : p' / 32 < a.len := by dsimp [p']; omega
  have hQIdx : st.len + p' / 32 < dL.length := by omega
  have hQSlEq := vk_divrem_slice_eq_of_pref (xs := dL) (ys := pL) (off := st.len) (len := a.len)
    (by omega) (by omega) hPrefD
  have hQBdD : ∀ j, j < a.len → dL.getD (st.len + j) 0 < vkAlgLimbBase := fun j hj => by
    rw [hPrefD (st.len + j) (by omega)]; exact hQBdP j hj
  have hQModD : vkAlgLimbsVal ((dL.drop st.len).take a.len) % 2 ^ (p' + 1) = 0 := by
    rw [hQSlEq, show p' + 1 = pos.toNat by dsimp [p']; omega]; exact hQModP
  have hBit0 := vk_limbsVal_slice_bit_zero (qOff := st.len) (alen := a.len) (pos := p')
    (by omega) hLiLt hQBdD hQModD
  have hQwLt : dL[st.len + p' / 32]'hQIdx < 2 ^ 32 := by
    have h1 := hQBdD (p' / 32) hLiLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hQIdx, Option.getD_some] at h1
    unfold vkAlgLimbBase at h1; exact h1
  obtain ⟨hOrBv, hNewQLtB⟩ := vk_bit_or_add hQwLt (Nat.mod_lt p' (by decide)) hBit0
  let newQw := dL[st.len + p' / 32]'hQIdx + 2 ^ (p' % 32)
  let dL2 := dL.set (st.len + p' / 32) newQw
  have hRl2LeB : rl2.toNat ≤ b.len := vk_divrem_len_le_b hInB hRl2Wf (by rw [hRl2Val]; omega)
  have hQVal2 : vkAlgLimbsVal ((dL2.drop st.len).take a.len) =
      vkAlgLimbsVal ((pL.drop st.len).take a.len) + 2 ^ p' := by
    have h1 := vkAlgLimbsVal_slice_set (xs := dL) (base := st.len) (n := a.len)
      (idx := p' / 32) (v := newQw) (by omega) hLiLt
    rw [hQSlEq] at h1
    have h2 : vkAlgLimbBase ^ (p' / 32) * newQw =
        vkAlgLimbBase ^ (p' / 32) * dL[st.len + p' / 32]'hQIdx + 2 ^ p' := by
      dsimp [newQw]; rw [Nat.mul_add, vkAlg_pow_base_eq, ← Nat.pow_add,
        show 32 * (p' / 32) + p' % 32 = p' by omega]
    dsimp [dL2]; omega
  have hRSlEq2 : (dL2.drop (st.len + a.len)).take rl2.toNat =
      (dL.drop (st.len + a.len)).take rl2.toNat := by
    apply List.ext_getElem (by simp [dL2, hDLen])
    intro j _ _; simp only [List.getElem_take, List.getElem_drop, dL2]
    rw [List.getElem_set_ne (by omega)]
  have hPosEq : pos.toNat = p' + 1 := by dsimp [p']; omega
  rw [hPosEq] at hQModP hDivP
  obtain ⟨hMod2, hDiv2⟩ := vk_divrem_div_step_sub hQModP hDivP hBitVa hGe
  have hRl2Fit : st.len + a.len + rl2.toNat ≤ st.cap := by omega
  refine ⟨hNewQLtB, hOrBv, hRl2LeB, by simp [hDLen],
    fun p hp => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hDLen]; omega),
        Option.getD_some, List.getElem_set_ne (by omega)]
      have h1 := hPrefD p (by omega); rw [hPrefP p hp] at h1
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at h1,
    fun j hj => by
      by_cases hje : j = p' / 32
      · subst hje; rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp [hDLen]; omega),
          Option.getD_some, List.getElem_set_self]; exact hNewQLtB
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hDLen]; omega),
          Option.getD_some, List.getElem_set_ne (by omega)]
        have h1 := hQBdD j hj
        rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          at h1,
    vkAlgNumWf_mk (by simp [hDLen]; omega) (by simp [hDLen]; omega) (by omega)
      (fun _ => rfl)
      (fun j hj => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hDLen]; omega),
          Option.getD_some, List.getElem_set_ne (by omega)]
        have h1 := hRl2Wf.2.2.2.2.1 j (by dsimp; exact hj)
        dsimp only at h1
        rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          at h1)
      (fun hp => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hDLen]; omega),
          Option.getD_some, List.getElem_set_ne (by omega)]
        have h1 := hRl2Wf.2.2.2.2.2 (by dsimp; exact hp)
        dsimp only at h1
        rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          at h1),
    by rw [hQVal2]; exact hMod2,
    by rw [hQVal2, hRSlEq2, hRl2Val]; exact hDiv2,
    by rw [hRSlEq2, hRl2Val]; omega⟩

private def VkHide (P : Prop) : Prop := P
private theorem vk_hide_intro {P : Prop} (h : P) : VkHide P := h
private theorem vk_hide_elim {P : Prop} (h : VkHide P) : P := h

private theorem vk_divrem_pack_outR {arenaPtr limbsPtr tmpPtr outQPtr outRPtr : BitVec 64}
    {st' : VkAlgArenaState} {rq : VkAlgNumModel} {off len : Nat}
    {R : Mem 64 → Prop} {mR m : Mem 64} (hRm : R mR)
    (hoff : off < 2 ^ 64) (hlen : len < 2 ^ 64)
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆
           cell64 outRPtr (BitVec.ofNat 64 off) ⋆
           cell64 (outRPtr + 8#64) (BitVec.ofNat 64 len) ⋆
           cell64 (outRPtr + 16#64) 0#64 ⋆
           cell64 (outRPtr + 24#64) 0#64 ⋆
           VkAlgNumAt outQPtr rq ⋆ Eq mR) m) :
    (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆
     VkAlgNumAt outQPtr rq ⋆ VkAlgNumAt outRPtr ⟨off, len, 0, 0⟩ ⋆ R) m := by
  let rr : VkAlgNumModel := ⟨off, len, 0, 0⟩
  have hmA : (array64 outRPtr (vkAlgNumWords rr) ⋆
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgNumAt outQPtr rq ⋆ Eq mR)) m := by
    unfold vkAlgNumWords; dsimp only [rr]; rw [vkAlg_array64_four_eq]; exact fperm% hm
  obtain ⟨mA, mB, hu4, hdj4, hA4, hB4⟩ := sep_iff.mp hmA
  have h1 : (VkAlgNumAt outRPtr rr ⋆
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgNumAt outQPtr rq ⋆ Eq mR)) m :=
    sep_iff.mpr ⟨mA, mB, hu4, hdj4, ⟨hoff, hlen, by dsimp [rr]; omega, by dsimp [rr]; omega, hA4⟩,
      hB4⟩
  exact fperm% (vkAlg_sep_eq_to_pred hRm (fperm% h1 : (_ ⋆ Eq mR) m))

private theorem vk_divrem_b_in_r1 {st : VkAlgArenaState} {a b : VkAlgNumModel}
    {pL r1L : List Nat} (hInB : VkAlgNumInArena st b) (hFit : a.len + b.len + 1 ≤ st.cap - st.len)
    (_hPLen : pL.length = st.cap) (hR1Len : r1L.length = st.cap)
    (hPrefP : ∀ p, p < st.len → pL.getD p 0 = st.limbs.getD p 0)
    (hPrefR1 : ∀ p, p < st.len + a.len → r1L.getD p 0 = pL.getD p 0) :
    VkAlgNumWf r1L ⟨b.off, b.len, 0, 0⟩ ∧
    vkAlgLimbsVal (vkAlgNumSlice r1L ⟨b.off, b.len, 0, 0⟩) =
      vkAlgLimbsVal (vkAlgNumSlice st.limbs b) := by
  have hBLe := hInB.1
  refine ⟨vkAlgNumWf_mk (by omega) (by omega) (by omega) (fun _ => rfl)
    (fun j hj => by rw [hPrefR1 (b.off + j) (by omega), hPrefP (b.off + j) (by omega)]
                    exact hInB.2.2.2.2.2.1 j hj)
    (fun hp => by rw [hPrefR1 (b.off + b.len - 1) (by omega), hPrefP (b.off + b.len - 1) (by omega)]
                  exact hInB.2.2.2.2.2.2 hp),
    congrArg vkAlgLimbsVal (vk_divrem_slice_eq_of_pref (xs := r1L) (ys := st.limbs)
      (off := b.off) (len := b.len) (by omega) (by have := hInB.2.1; have := hInB.2.2.1; omega)
      fun p hp => by rw [hPrefR1 p (by omega), hPrefP p (by omega)])⟩

private theorem vk_divrem_nosub_inv {st : VkAlgArenaState} {a b : VkAlgNumModel}
    {pL r1L : List Nat} {pos rl1 : BitVec 64} {oldR bitN : Nat}
    (hFit : a.len + b.len + 1 ≤ st.cap - st.len) (hInB : VkAlgNumInArena st b)
    (hPLen : pL.length = st.cap) (hR1Len : r1L.length = st.cap)
    (hPosGt : 0 < pos.toNat)
    (hPrefP : ∀ p, p < st.len → pL.getD p 0 = st.limbs.getD p 0)
    (hPrefR1 : ∀ p, p < st.len + a.len → r1L.getD p 0 = pL.getD p 0)
    (hQBdP : ∀ j, j < a.len → pL.getD (st.len + j) 0 < vkAlgLimbBase)
    (hQModP : vkAlgLimbsVal ((pL.drop st.len).take a.len) % 2 ^ pos.toNat = 0)
    (hDivP : vkAlgLimbsVal (vkAlgNumSlice st.limbs a) / 2 ^ pos.toNat =
      (vkAlgLimbsVal ((pL.drop st.len).take a.len) / 2 ^ pos.toNat) *
        vkAlgLimbsVal (vkAlgNumSlice st.limbs b) + oldR)
    (hBitVa : bitN = (vkAlgLimbsVal (vkAlgNumSlice st.limbs a) / 2 ^ (pos.toNat - 1)) % 2)
    (hWfR1 : VkAlgNumWf r1L ⟨st.len + a.len, rl1.toNat, 0, 0⟩)
    (hValR1 : vkAlgLimbsVal ((r1L.drop (st.len + a.len)).take rl1.toNat) = 2 * oldR + bitN)
    (hLt : 2 * oldR + bitN < vkAlgLimbsVal (vkAlgNumSlice st.limbs b)) :
    let p' := pos.toNat - 1
    rl1.toNat ≤ b.len ∧ r1L.length = st.cap ∧
    (∀ p, p < st.len → r1L.getD p 0 = st.limbs.getD p 0) ∧
    (∀ j, j < a.len → r1L.getD (st.len + j) 0 < vkAlgLimbBase) ∧
    VkAlgNumWf r1L ⟨st.len + a.len, rl1.toNat, 0, 0⟩ ∧
    vkAlgLimbsVal ((r1L.drop st.len).take a.len) % 2 ^ p' = 0 ∧
    vkAlgLimbsVal (vkAlgNumSlice st.limbs a) / 2 ^ p' =
      (vkAlgLimbsVal ((r1L.drop st.len).take a.len) / 2 ^ p') *
        vkAlgLimbsVal (vkAlgNumSlice st.limbs b) +
      vkAlgLimbsVal ((r1L.drop (st.len + a.len)).take rl1.toNat) ∧
    vkAlgLimbsVal ((r1L.drop (st.len + a.len)).take rl1.toNat) <
      vkAlgLimbsVal (vkAlgNumSlice st.limbs b) := by
  let p' := pos.toNat - 1
  have hQSlEq := vk_divrem_slice_eq_of_pref (xs := r1L) (ys := pL) (off := st.len) (len := a.len)
    (by omega) (by omega) hPrefR1
  have hPosEq : pos.toNat = p' + 1 := by dsimp [p']; omega
  rw [hPosEq] at hQModP hDivP
  obtain ⟨hMod2, hDiv2⟩ := vk_divrem_div_step_nosub hQModP hDivP hBitVa
  exact ⟨vk_divrem_len_le_b hInB hWfR1 (by rw [hValR1]; exact hLt), hR1Len,
    fun p hp => by rw [hPrefR1 p (by omega), hPrefP p hp],
    fun j hj => by rw [hPrefR1 (st.len + j) (by omega)]; exact hQBdP j hj,
    hWfR1, by rw [hQSlEq]; exact hMod2, by rw [hQSlEq, hValR1]; exact hDiv2,
    by rw [hValR1]; exact hLt⟩

private theorem vk_divrem_zero_inArena {st : VkAlgArenaState} (hWf : st.Wf) :
    VkAlgNumInArena st ⟨st.len, 0, 0, 0⟩ :=
  ⟨by dsimp; omega, vkAlgNumWf_mk (by have := hWf.1; have := hWf.2.2.1; omega) (by omega)
    (by omega) (fun _ => rfl) (fun _ hk => by omega) (fun hk => by omega)⟩

private theorem vk_divrem_zero_step {curL : List Nat} {base z : Nat}
    (hDstIdx : base + z < curL.length)
    (hZeroZ : ∀ t, t < z → curL.getD (base + t) 0 = 0) :
    ∀ t, t < z + 1 → (curL.set (base + z) 0).getD (base + t) 0 = 0 := by
  intro t ht; by_cases htz : t = z
  · subst htz; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega),
      Option.getD_some, List.getElem_set_self]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
      List.getElem_set_ne (by omega)]
    have := hZeroZ t (by omega)
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at this

private theorem vk_divrem_pos_bit_extract {limbsPtr pos : BitVec 64} {st : VkAlgArenaState}
    {a : VkAlgNumModel} {pL : List Nat} {R : Mem 64 → Prop} {mlP : Mem 64}
    (hWf : st.Wf) (hInA : VkAlgNumInArena st a) (hPLen : pL.length = st.cap)
    (hPosGt : 0 < pos.toNat) (hPosLe : pos.toNat ≤ 32 * a.len)
    (hPrefP : ∀ p, p < st.len → pL.getD p 0 = st.limbs.getD p 0)
    (hPM : (VkAlgU64ArrayAt limbsPtr pL ⋆ R) mlP) :
    let p' := pos.toNat - 1
    have hAIdx : a.off + p' / 32 < pL.length := by
      have := hWf.1; have := hInA.1; dsimp [p']; omega
    let bitN := (pL[a.off + p' / 32]'hAIdx / 2 ^ (p' % 32)) % 2
    ((pos - 1#64) >>> 5#64).toNat = p' / 32 ∧
    ((pos - 1#64) &&& 31#64).toNat = p' % 32 ∧
    loadVal mlP i64 (limbsPtr + (BitVec.ofNat 64 a.off + ((pos - 1#64) >>> 5#64)) *
      (8 : BitVec 64)) = some (BitVec.ofNat 64 (pL[a.off + p' / 32]'hAIdx)) ∧
    ((BitVec.ofNat 64 (pL[a.off + p' / 32]'hAIdx) >>>
      (((pos - 1) &&& 31).toNat % 64)) &&& 1).toNat = bitN ∧
    bitN = (vkAlgLimbsVal (vkAlgNumSlice st.limbs a) / 2 ^ p') % 2 := by
  have hLen := hWf.1; have hCap := hWf.2.1; have hMaxV : vkAlgMaxCount = 0x0FFFFFFF := rfl
  have hPos1 : (pos - 1#64).toNat = pos.toNat - 1 := vkAlg_bv64_sub1_toNat hPosGt
  let p' := pos.toNat - 1
  have hLiBv : ((pos - 1#64) >>> 5#64).toNat = p' / 32 := by
    have h1 : ((pos - 1#64) >>> 5#64).toNat = (pos - 1#64).toNat >>> 5 := by simp
    rw [h1, hPos1, Nat.shiftRight_eq_div_pow]
  have hBiBv : ((pos - 1#64) &&& 31#64).toNat = p' % 32 := by
    rw [BitVec.toNat_and, hPos1]; change p' &&& (2 ^ 5 - 1) = p' % 2 ^ 5
    exact Nat.and_two_pow_sub_one_eq_mod p' 5
  have hLiLt : p' / 32 < a.len := by dsimp [p']; omega
  have hAIdx : a.off + p' / 32 < pL.length := by have := hInA.1; omega
  have hAO64 := vkAlg_bv64_ofNat_toNat (n := a.off) (by have := hInA.1; omega)
  have hAGet : pL[a.off + p' / 32]'hAIdx = st.limbs.getD (a.off + p' / 32) 0 := by
    have h1 := hPrefP (a.off + p' / 32) (by have := hInA.1; omega)
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hAIdx, Option.getD_some] at h1
  have hALtB : pL[a.off + p' / 32]'hAIdx < vkAlgLimbBase := by
    rw [hAGet]; exact hInA.2.2.2.2.2.1 (p' / 32) hLiLt
  refine ⟨hLiBv, hBiBv, ?_, ?_, ?_⟩
  · rw [vkAlg_bv64_mul8, BitVec.toNat_add, hAO64, hLiBv, Nat.mod_eq_of_lt (by omega)]
    exact vkAlgU64ArrayAt_load hAIdx hPM
  · have hBiMod : ((pos - 1) &&& 31).toNat % 64 = p' % 32 := by
      have h1 : ((pos - 1) &&& 31).toNat = p' % 32 := hBiBv
      rw [h1, Nat.mod_eq_of_lt (by omega)]
    change ((BitVec.ofNat 64 (pL[a.off + p' / 32]'hAIdx) >>>
      (((pos - 1) &&& 31).toNat % 64)) &&& 1#64).toNat = _
    rw [vkAlg_bv64_and1_toNat, BitVec.toNat_ushiftRight, hBiMod,
      vkAlg_bv64_ofNat_toNat (by unfold vkAlgLimbBase at hALtB; omega), Nat.shiftRight_eq_div_pow]
  · have h1 := vk_limbsVal_bit (vkAlg_slice_all_lt_base hInA.2) (pos := p')
      (by rw [vkAlgNumSlice_length hInA.2.1 hInA.2.2.1]; exact hLiLt)
    have h2 := vkAlgNumSlice_getD hInA.2.1 hInA.2.2.1 hLiLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
      (by rw [vkAlgNumSlice_length hInA.2.1 hInA.2.2.1]; exact hLiLt), Option.getD_some] at h2
    rw [h2, ← hAGet] at h1; exact h1.symm

private theorem vk_divrem_qtrim_top_load {limbsPtr qlen : BitVec 64} {st : VkAlgArenaState}
    {a : VkAlgNumModel} {pL : List Nat} {R : Mem 64 → Prop} {mlP : Mem 64}
    (hCap : st.cap ≤ vkAlgMaxCount) (hFit : a.len ≤ st.cap - st.len) (hPLen : pL.length = st.cap)
    (hQlPos : 0 < qlen.toNat) (hQlLe : qlen.toNat ≤ a.len)
    (hQBdP : ∀ j, j < a.len → pL.getD (st.len + j) 0 < vkAlgLimbBase)
    (hPM : (VkAlgU64ArrayAt limbsPtr pL ⋆ R) mlP) :
    have hTopIdx : st.len + (qlen.toNat - 1) < pL.length := by omega
    loadVal mlP i64 (limbsPtr + (BitVec.ofNat 64 st.len + qlen - 1#64) * (8 : BitVec 64)) =
      some (BitVec.ofNat 64 (pL[st.len + (qlen.toNat - 1)]'hTopIdx)) ∧
    pL[st.len + (qlen.toNat - 1)]'hTopIdx < 2 ^ 64 := by
  have hMaxV : vkAlgMaxCount = 0x0FFFFFFF := rfl
  have hStLen64 := vkAlg_bv64_ofNat_toNat (n := st.len) (by omega)
  have hTopIdx : st.len + (qlen.toNat - 1) < pL.length := by omega
  have hAddr : (BitVec.ofNat 64 st.len + qlen - 1#64).toNat = st.len + (qlen.toNat - 1) := by
    have h1 : (BitVec.ofNat 64 st.len + qlen).toNat = st.len + qlen.toNat := by
      rw [BitVec.toNat_add, hStLen64, Nat.mod_eq_of_lt (by omega)]
    have h1Bv : (1#64 : BitVec 64).toNat = 1 := rfl
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h1, h1Bv]; omega), h1, h1Bv]; omega
  have hLt64 : pL[st.len + (qlen.toNat - 1)]'hTopIdx < 2 ^ 64 := by
    have := hQBdP (qlen.toNat - 1) (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hTopIdx, Option.getD_some] at this
    unfold vkAlgLimbBase at this; omega
  exact ⟨by rw [vkAlg_bv64_mul8, hAddr]; exact vkAlgU64ArrayAt_load hTopIdx hPM, hLt64⟩

private theorem vk_divrem_setbit_load {limbsPtr pos : BitVec 64} {st : VkAlgArenaState}
    {a : VkAlgNumModel} {dL : List Nat} {R : Mem 64 → Prop} {mlS : Mem 64}
    (hCap : st.cap ≤ vkAlgMaxCount) (hFit : a.len ≤ st.cap - st.len) (hDLen : dL.length = st.cap)
    (hPosGt : 0 < pos.toNat) (hPosLe : pos.toNat ≤ 32 * a.len)
    (hLiBv : ((pos - 1#64) >>> 5#64).toNat = (pos.toNat - 1) / 32)
    (hDM : (VkAlgU64ArrayAt limbsPtr dL ⋆ R) mlS) :
    let p' := pos.toNat - 1
    have hQIdx : st.len + p' / 32 < dL.length := by dsimp [p']; omega
    loadVal mlS i64 (limbsPtr + (BitVec.ofNat 64 st.len + ((pos - 1#64) >>> 5#64)) *
      (8 : BitVec 64)) = some (BitVec.ofNat 64 (dL[st.len + p' / 32]'hQIdx)) ∧
    limbsPtr + BitVec.ofNat 64 (8 * (st.len + p' / 32)) =
      limbsPtr + (BitVec.ofNat 64 st.len + ((pos - 1#64) >>> 5#64)) * (8 : BitVec 64) := by
  have hMaxV : vkAlgMaxCount = 0x0FFFFFFF := rfl
  have hStLen64 := vkAlg_bv64_ofNat_toNat (n := st.len) (by omega)
  let p' := pos.toNat - 1
  have hQIdx : st.len + p' / 32 < dL.length := by dsimp [p']; omega
  have hQAdd : (BitVec.ofNat 64 st.len + ((pos - 1#64) >>> 5#64)).toNat = st.len + p' / 32 := by
    rw [BitVec.toNat_add, hStLen64, hLiBv, Nat.mod_eq_of_lt (by omega)]
  exact ⟨by rw [vkAlg_bv64_mul8, hQAdd]; exact vkAlgU64ArrayAt_load hQIdx hDM,
    by rw [vkAlg_bv64_mul8, hQAdd]⟩

private theorem vk_divrem_blen_le_rl1 {st : VkAlgArenaState} {b : VkAlgNumModel} {r1L : List Nat}
    {off rl1 : Nat} (hInB : VkAlgNumInArena st b) (hbPos : 0 < b.len)
    (hWfR1 : VkAlgNumWf r1L ⟨off, rl1, 0, 0⟩)
    (hGe : vkAlgLimbsVal (vkAlgNumSlice st.limbs b) ≤
      vkAlgLimbsVal (vkAlgNumSlice r1L ⟨off, rl1, 0, 0⟩)) :
    b.len ≤ rl1 := by
  refine Classical.byContradiction fun hlt => ?_
  have hTopB : 0 < (vkAlgNumSlice st.limbs b).getD ((vkAlgNumSlice st.limbs b).length - 1) 0 := by
    rw [vkAlgNumSlice_length hInB.2.1 hInB.2.2.1, vkAlgNumSlice_getD hInB.2.1 hInB.2.2.1 (by omega)]
    have ht := hInB.2.2.2.2.2.2 hbPos; rwa [show b.off + (b.len - 1) = b.off + b.len - 1 by omega]
  have hltV := vkAlgLimbsVal_lt_of_len_lt (vkAlg_slice_all_lt_base hWfR1) hTopB
    (by rw [vkAlgNumSlice_length hWfR1.1 hWfR1.2.1, vkAlgNumSlice_length hInB.2.1 hInB.2.2.1]
        dsimp; omega)
  omega

private theorem vk_divrem_commit_wf_r0 {st : VkAlgArenaState} {a : VkAlgNumModel}
    {pL : List Nat} {qlen : Nat} (hWf : st.Wf) (hQlLe : qlen ≤ a.len)
    (hFit : a.len ≤ st.cap - st.len) (hPLen : pL.length = st.cap)
    (hPrefP : ∀ p, p < st.len → pL.getD p 0 = st.limbs.getD p 0)
    (hQBdP : ∀ j, j < a.len → pL.getD (st.len + j) 0 < vkAlgLimbBase) :
    let st' : VkAlgArenaState := ⟨pL, st.len + qlen, st.cap⟩
    st'.Wf ∧ st.Extends st' ∧ VkAlgNumInArena st' ⟨st.len + qlen, 0, 0, 0⟩ := by
  have hLen := hWf.1; have hCap := hWf.2.1; have hLimbsBd := hWf.2.2.2
  refine ⟨⟨by dsimp; omega, hCap, hPLen, fun i hi => ?_⟩, ⟨rfl, by dsimp; omega, hPrefP⟩,
    ⟨by dsimp; omega, vkAlgNumWf_mk (by dsimp; omega) (by dsimp; omega) (by omega) (fun _ => rfl)
      (fun _ hk => by omega) (fun hk => by omega)⟩⟩
  dsimp at hi; by_cases hlt : i < st.len
  · rw [hPrefP i hlt]; exact hLimbsBd i hlt
  · have := hQBdP (i - st.len) (by omega); rwa [show st.len + (i - st.len) = i by omega] at this

private theorem vk_divrem_commit_wf_rnz {st : VkAlgArenaState} {a b : VkAlgNumModel}
    {pL : List Nat} {rlen : Nat} (hWf : st.Wf) (hRlLe : rlen ≤ b.len)
    (hFit : a.len + b.len + 1 ≤ st.cap - st.len) (hPLen : pL.length = st.cap)
    (hPrefP : ∀ p, p < st.len → pL.getD p 0 = st.limbs.getD p 0)
    (hQBdP : ∀ j, j < a.len → pL.getD (st.len + j) 0 < vkAlgLimbBase)
    (hRWfP : VkAlgNumWf pL ⟨st.len + a.len, rlen, 0, 0⟩) :
    let st' : VkAlgArenaState := ⟨pL, st.len + a.len + rlen, st.cap⟩
    st'.Wf ∧ st.Extends st' ∧ VkAlgNumInArena st' ⟨st.len + a.len, rlen, 0, 0⟩ := by
  have hLen := hWf.1; have hCap := hWf.2.1; have hLimbsBd := hWf.2.2.2
  refine ⟨⟨by dsimp; omega, hCap, hPLen, fun i hi => ?_⟩, ⟨rfl, by dsimp; omega, hPrefP⟩,
    ⟨by dsimp; omega, hRWfP⟩⟩
  dsimp at hi; by_cases hlt1 : i < st.len
  · rw [hPrefP i hlt1]; exact hLimbsBd i hlt1
  · by_cases hlt2 : i < st.len + a.len
    · have := hQBdP (i - st.len) (by omega); rwa [show st.len + (i - st.len) = i by omega] at this
    · have h1 := hRWfP.2.2.2.2.1 (i - (st.len + a.len)) (by dsimp; omega)
      dsimp only at h1; rwa [show st.len + a.len + (i - (st.len + a.len)) = i by omega] at h1

/-! ## 2. `brep_vkalg_divrem_shl1_wp` (fn 10a) & `brep_vkalg_divrem_sub_trim_wp` (fn 10b) -/

public theorem brep_vkalg_divrem_shl1_wp (Γ : Env) :
    ∀ xs m Q X, brepVkAlgDivremShl1Spec xs m Q X →
      Func.wp Γ brep_vkalg_divrem_shl1.body xs m Q X := by
  dsimp [brep_vkalg_divrem_shl1]
  rintro ⟨limbsPtr, rOffBv, rlenBv, bitBv, ⟨⟩⟩ m Q X
    ⟨limbs, R, hFit, hLen60, hBit01, hRWf, hm0, hQ⟩
  have hROff64 : (BitVec.ofNat 64 rOffBv.toNat).toNat = rOffBv.toNat :=
    vkAlg_bv64_ofNat_toNat (by omega)
  have hROffEq : rOffBv = BitVec.ofNat 64 rOffBv.toNat :=
    BitVec.eq_of_toNat_eq hROff64.symm
  unfold Func.wp brep_vkalg_divrem_shl1_body
  floop_inv
    (inv := fun (carry, k, ()) mlK => k.toNat ≤ rlenBv.toNat ∧ carry.toNat ≤ 1 ∧
      ∃ sL : List Nat, sL.length = limbs.length ∧
        (∀ p, p < rOffBv.toNat → sL.getD p 0 = limbs.getD p 0) ∧
        (∀ j, j < k.toNat → sL.getD (rOffBv.toNat + j) 0 < vkAlgLimbBase) ∧
        (∀ j, k.toNat ≤ j → j < rlenBv.toNat →
          sL.getD (rOffBv.toNat + j) 0 = limbs.getD (rOffBv.toNat + j) 0) ∧
        vkAlgLimbsVal ((sL.drop rOffBv.toNat).take k.toNat) +
          vkAlgLimbBase ^ k.toNat * carry.toNat =
          2 * vkAlgLimbsVal ((limbs.drop rOffBv.toNat).take k.toNat) + bitBv.toNat ∧
        (VkAlgU64ArrayAt limbsPtr sL ⋆ R) mlK)
    (μ := fun (_, k, ()) => rlenBv.toNat - k.toNat)
  · fjump; exact ⟨Nat.zero_le _, hBit01, limbs, rfl, fun _ _ => rfl, fun _ hj => by simp at hj,
      fun _ _ _ => rfl, by simp [vkAlgLimbsVal], hm0⟩
  · rename_i mlK ihK hkLe hCr01 sL hSLen hPrefS hBdS hRestS hValS hSM
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hkLt : k.toNat < rlenBv.toNat := by omega
        have hk1Nat := vkAlg_bv64_add1_toNat (x := k) (by omega)
        have hRIdx : rOffBv.toNat + k.toNat < sL.length := by omega
        have hLdR := vkAlg_limb_load_bv (offBv := rOffBv) (k := k) hRIdx (by omega) hSM
        have hRGet : sL[rOffBv.toNat + k.toNat]'hRIdx = limbs.getD (rOffBv.toNat + k.toNat) 0 := by
          have h1 := hRestS k.toNat (Nat.le_refl _) hkLt
          rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hRIdx, Option.getD_some] at h1
        have hRLtB : sL[rOffBv.toNat + k.toNat]'hRIdx < vkAlgLimbBase := by
          rw [hRGet]; exact hRWf.2.2.2.2.1 k.toNat hkLt
        let wN := sL[rOffBv.toNat + k.toNat]'hRIdx
        have hCrEq : carry = BitVec.ofNat 64 carry.toNat :=
          BitVec.eq_of_toNat_eq (by rw [vkAlg_bv64_ofNat_toNat (by omega)])
        obtain ⟨_, hLoBv, hCrBv, hCr01'⟩ := vk_bv64_shl1_or_bit hRLtB hCr01
        let vN := 2 * wN + carry.toNat; let loW := vN % vkAlgLimbBase; let crN := vN / vkAlgLimbBase
        obtain ⟨okSt, hmSt⟩ := vkAlg_limb_store_bv (offBv := rOffBv) (k := k) loW
          (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)) hRIdx (by omega) hSM
        apply vkAlg_wp_load64 hLdR; sym => fsteps_nogrp; ftactic =>
        change wp _ _ _ (Expr.store (t := i64)
          (Arg.var (((BitVec.ofNat 64 wN <<< 1#64) ||| carry) &&& 0xFFFFFFFF#64)) _ _) mlK
        rw [hCrEq, hLoBv]; apply vkAlg_wp_store64 okSt; sym =>
          fsteps_nogrp
          · ftactic => have : (k + 1).toNat = k.toNat + 1 := hk1Nat; omega
          · ftactic =>
            have hk1' : (k + 1).toNat = k.toNat + 1 := hk1Nat; rw [hk1']
            have hCrBv' : (((BitVec.ofNat 64 sL[rOffBv.toNat + k.toNat] <<< 1) |||
                BitVec.ofNat 64 carry.toNat) >>> 32).toNat = crN := hCrBv
            rw [hCrBv']
            refine ⟨by omega, hCr01', sL.set (rOffBv.toNat + k.toNat) loW, by simp [hSLen],
              vkAlg_set_pref_preserve hSLen (by omega) hRIdx hPrefS,
              vkAlg_set_out_bd hRIdx (Nat.mod_lt _ (by decide)) hBdS, ?_, ?_, hmSt⟩
            · intro j hj1 hj2; rw [List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by simp [hSLen]; omega), Option.getD_some,
                List.getElem_set_ne (by omega)]
              have := hRestS j (by omega) hj2
              rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                Option.getD_some] at this
            · rw [vkAlgLimbsVal_drop_take_set_hi hRIdx]
              have hPStep : vkAlgLimbsVal ((limbs.drop rOffBv.toNat).take (k.toNat + 1)) =
                  vkAlgLimbsVal ((limbs.drop rOffBv.toNat).take k.toNat) +
                    vkAlgLimbBase ^ k.toNat * wN := by
                rw [vkAlgLimbsVal_take_succ (by simp; omega)]; congr 2
                simp only [List.getElem_drop]; dsimp [wN]; rw [hRGet,
                  List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
              have hdm : loW + vkAlgLimbBase * crN = vN := by
                dsimp [loW, crN]; rw [Nat.add_comm]; exact Nat.div_add_mod vN vkAlgLimbBase
              have hmul : vkAlgLimbBase ^ k.toNat * loW + vkAlgLimbBase ^ (k.toNat + 1) * crN =
                  vkAlgLimbBase ^ k.toNat * vN := by
                rw [Nat.pow_succ, Nat.mul_assoc, ← Nat.mul_add, hdm]
              have hvEq : vkAlgLimbBase ^ k.toNat * vN =
                  2 * (vkAlgLimbBase ^ k.toNat * wN) + vkAlgLimbBase ^ k.toNat * carry.toNat := by
                dsimp [vN]; rw [Nat.mul_add]; congr 1
                rw [← Nat.mul_assoc, Nat.mul_comm (vkAlgLimbBase ^ k.toNat) 2, Nat.mul_assoc]
              rw [hPStep, Nat.mul_add]; omega
      · ftactic =>
        have hkEq : k.toNat = rlenBv.toNat := by omega
        rw [hkEq] at hValS hBdS
        apply wp_join_group (ts := [i64]) (P := fun (rl', ()) ml' =>
          ∃ sL' : List Nat, sL'.length = limbs.length ∧ rl'.toNat ≤ rlenBv.toNat + 1 ∧
            (∀ p, p < rOffBv.toNat → sL'.getD p 0 = limbs.getD p 0) ∧
            VkAlgNumWf sL' ⟨rOffBv.toNat, rl'.toNat, 0, 0⟩ ∧
            vkAlgLimbsVal ((sL'.drop rOffBv.toNat).take rl'.toNat) =
              2 * vkAlgLimbsVal ((limbs.drop rOffBv.toNat).take rlenBv.toNat) + bitBv.toNat ∧
            (VkAlgU64ArrayAt limbsPtr sL' ⋆ R) ml')
        · rintro _Jr ⟨rl', ⟨⟩⟩ ml' ⟨sL', hL, hR, hP, hW, hV, hM⟩
          exact hQ rl' sL' ml' hL hR hP hW hV hM
        · intro Jr hJr; sym =>
            fsteps_nogrp
            · ftactic =>
              have hCr1 : carry.toNat = 1 := Classical.byContradiction fun h =>
                (by assumption : carry ≠ 0#64)
                  (BitVec.eq_of_toNat_eq (by change carry.toNat = 0; omega))
              have hCrEq : carry = BitVec.ofNat 64 1 := BitVec.eq_of_toNat_eq (by rw [hCr1]; rfl)
              have hTopIdx : rOffBv.toNat + rlenBv.toNat < sL.length := by omega
              have hRl1Nat := vkAlg_bv64_add1_toNat (x := rlenBv) (by omega)
              obtain ⟨okSt, hmSt⟩ := vkAlg_limb_store_bv (offBv := rOffBv) (k := rlenBv) 1
                (by decide) hTopIdx (by omega) hSM
              change wp _ _ _ (Expr.store (t := i64) (Arg.var carry) _ _) mlK
              rw [hCrEq]; apply vkAlg_wp_store64 okSt; sym => fsteps_nogrp; ftactic =>
              have hrl1' : (rlenBv + 1).toNat = rlenBv.toNat + 1 := hRl1Nat; rw [hrl1']
              refine ⟨sL.set (rOffBv.toNat + rlenBv.toNat) 1, by simp [hSLen], by omega,
                vkAlg_set_pref_preserve hSLen (by omega) hTopIdx hPrefS,
                vkAlgNumWf_mk (by simp [hSLen]; omega) (by simp [hSLen]; omega) (by omega)
                  (fun h => by omega)
                  (vkAlg_set_out_bd hTopIdx (by unfold vkAlgLimbBase; omega) hBdS)
                  (fun _ => by
                    rw [show rOffBv.toNat + (rlenBv.toNat + 1) - 1 = rOffBv.toNat + rlenBv.toNat
                      by omega, List.getD_eq_getElem?_getD,
                      List.getElem?_eq_getElem (by simp [hSLen]; omega),
                      Option.getD_some, List.getElem_set_self]; omega),
                by rw [vkAlgLimbsVal_drop_take_set_hi hTopIdx, ← hValS, hCr1, Nat.mul_one], hmSt⟩
            · ftactic =>
              have hCr0 : carry.toNat = 0 := congrArg BitVec.toNat (by assumption : carry = 0#64)
              rw [hCr0, Nat.mul_zero, Nat.add_zero] at hValS
              exact ⟨sL, hSLen, by omega, hPrefS,
                vk_divrem_shift_zero_top hSLen (by omega) hRWf hBdS rfl hValS, hValS, hSM⟩

public theorem brep_vkalg_divrem_sub_trim_wp (Γ : Env) :
    ∀ xs m Q X, brepVkAlgDivremSubTrimSpec xs m Q X →
      Func.wp Γ brep_vkalg_divrem_sub_trim.body xs m Q X := by
  dsimp [brep_vkalg_divrem_sub_trim]
  rintro ⟨limbsPtr, rOffBv, rlenBv, bOffBv, blenBv, ⟨⟩⟩ m Q X
    ⟨limbs, R, hBLeR, hFit, hLen60, hBLenLe, hRWf, hBWf, hGe, hm0, hQ⟩
  have hBaseV : vkAlgLimbBase = 0x100000000 := rfl
  have hROff64 : (BitVec.ofNat 64 rOffBv.toNat).toNat = rOffBv.toNat :=
    vkAlg_bv64_ofNat_toNat (by omega)
  have hBOff64 : (BitVec.ofNat 64 bOffBv.toNat).toNat = bOffBv.toNat :=
    vkAlg_bv64_ofNat_toNat (by omega)
  have hROffEq : rOffBv = BitVec.ofNat 64 rOffBv.toNat := BitVec.eq_of_toNat_eq hROff64.symm
  have hBOffEq : bOffBv = BitVec.ofNat 64 bOffBv.toNat := BitVec.eq_of_toNat_eq hBOff64.symm
  let bNum : VkAlgNumModel := ⟨bOffBv.toNat, blenBv.toNat, 0, 0⟩
  unfold Func.wp brep_vkalg_divrem_sub_trim_body
  floop_inv
    (inv := fun (borrow, s, ()) mlS => s.toNat ≤ rlenBv.toNat ∧ borrow.toNat ≤ 1 ∧
      ∃ dL : List Nat, dL.length = limbs.length ∧
        (∀ p, p < rOffBv.toNat → dL.getD p 0 = limbs.getD p 0) ∧
        (∀ j, j < s.toNat → dL.getD (rOffBv.toNat + j) 0 < vkAlgLimbBase) ∧
        (∀ j, s.toNat ≤ j → j < rlenBv.toNat →
          dL.getD (rOffBv.toNat + j) 0 = limbs.getD (rOffBv.toNat + j) 0) ∧
        vkAlgLimbsVal ((dL.drop rOffBv.toNat).take s.toNat) +
          vkAlgLimbsVal ((vkAlgNumSlice limbs bNum).take s.toNat) =
          vkAlgLimbsVal ((limbs.drop rOffBv.toNat).take s.toNat) +
          vkAlgLimbBase ^ s.toNat * borrow.toNat ∧
        (VkAlgU64ArrayAt limbsPtr dL ⋆ R) mlS)
    (μ := fun (_, s, ()) => rlenBv.toNat - s.toNat)
  · fjump; exact ⟨Nat.zero_le _, by decide, limbs, rfl, fun _ _ => rfl, fun _ hj => by simp at hj,
      fun _ _ _ => rfl, by simp [vkAlgLimbsVal], hm0⟩
  · rename_i mlS ihS hsLe hBr01 dL hDLen hPrefD hBdD hRestD hSumD hDM
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hsLt : s.toNat < rlenBv.toNat := by omega
        have hs1Nat := vkAlg_bv64_add1_toNat (x := s) (by omega)
        have hDIdx : rOffBv.toNat + s.toNat < dL.length := by omega
        have hLdLa := vkAlg_limb_load_bv (offBv := rOffBv) (k := s) hDIdx (by omega) hDM
        have hLaGet : dL[rOffBv.toNat + s.toNat]'hDIdx = limbs.getD (rOffBv.toNat + s.toNat) 0 := by
          have h1 := hRestD s.toNat (Nat.le_refl _) hsLt
          rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hDIdx, Option.getD_some] at h1
        have hLaLtB : dL[rOffBv.toNat + s.toNat]'hDIdx < vkAlgLimbBase := by
          rw [hLaGet]; exact hRWf.2.2.2.2.1 s.toNat hsLt
        apply vkAlg_wp_load64 hLdLa; sym => fsteps_nogrp; ftactic =>
        apply wp_join_group (ts := [i64]) (P := fun (lbBv, ()) ml' => ml' = mlS ∧ lbBv =
          BitVec.ofNat 64 (if s.toNat < blenBv.toNat then limbs.getD (bOffBv.toNat + s.toNat) 0
            else 0))
        · rintro _Jlb ⟨lbBv, ⟨⟩⟩ ml' ⟨hEqMl, rfl⟩; subst hEqMl
          let laN := dL[rOffBv.toNat + s.toNat]'hDIdx
          let lbN := if s.toNat < blenBv.toNat then limbs.getD (bOffBv.toNat + s.toNat) 0 else 0
          have hLbLtB : lbN < vkAlgLimbBase := by
            dsimp [lbN]; split
            · rename_i h; exact hBWf.2.2.2.2.1 s.toNat h
            · unfold vkAlgLimbBase; omega
          have hNeedAdd : (BitVec.ofNat 64 lbN + borrow).toNat = lbN + borrow.toNat := by
            rw [BitVec.toNat_add, vkAlg_bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
          have hLa64 := vkAlg_bv64_ofNat_toNat (n := laN) (by omega)
          have hR1Step : vkAlgLimbsVal ((limbs.drop rOffBv.toNat).take (s.toNat + 1)) =
              vkAlgLimbsVal ((limbs.drop rOffBv.toNat).take s.toNat) +
                vkAlgLimbBase ^ s.toNat * laN := by
            rw [vkAlgLimbsVal_take_succ (by simp; omega)]; congr 2
            simp only [List.getElem_drop]; dsimp [laN]; rw [hLaGet,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          have hBStep : vkAlgLimbsVal ((vkAlgNumSlice limbs bNum).take (s.toNat + 1)) =
              vkAlgLimbsVal ((vkAlgNumSlice limbs bNum).take s.toNat) +
                vkAlgLimbBase ^ s.toNat * lbN := by
            have h1 := vkAlg_slice_take_step (k := s.toNat) hBWf
            simpa only [bNum, lbN] using h1
          sym => fsteps_nogrp; ftactic =>
          apply wp_join_group (ts := [i64]) (P := fun (br', ()) ml2 => br'.toNat ≤ 1 ∧
            ∃ dL' : List Nat, dL'.length = limbs.length ∧
              (∀ p, p < rOffBv.toNat → dL'.getD p 0 = limbs.getD p 0) ∧
              (∀ j, j < s.toNat + 1 → dL'.getD (rOffBv.toNat + j) 0 < vkAlgLimbBase) ∧
              (∀ j, s.toNat + 1 ≤ j → j < rlenBv.toNat →
                dL'.getD (rOffBv.toNat + j) 0 = limbs.getD (rOffBv.toNat + j) 0) ∧
              vkAlgLimbsVal ((dL'.drop rOffBv.toNat).take (s.toNat + 1)) +
                vkAlgLimbsVal ((vkAlgNumSlice limbs bNum).take (s.toNat + 1)) =
                vkAlgLimbsVal ((limbs.drop rOffBv.toNat).take (s.toNat + 1)) +
                vkAlgLimbBase ^ (s.toNat + 1) * br'.toNat ∧
              (VkAlgU64ArrayAt limbsPtr dL' ⋆ R) ml2)
          · rintro _Jbr ⟨br', ⟨⟩⟩ ml2 ⟨hBr01', dL', hDL', hPr', hBd', hRs', hSm', hM'⟩
            sym =>
              fsteps_nogrp
              · ftactic => have : (s + 1).toNat = s.toNat + 1 := hs1Nat; omega
              · ftactic =>
                have hs1' : (s + 1).toNat = s.toNat + 1 := hs1Nat; rw [hs1']
                exact ⟨by omega, hBr01', dL', hDL', hPr', hBd', hRs', hSm', hM'⟩
          · intro Jbr hJbr; sym =>
              fsteps_nogrp
              · ftactic =>
                have hGeS : lbN + borrow.toNat ≤ laN := by
                  have h1 : laN < 2 ^ 64 := by unfold vkAlgLimbBase at hLaLtB; omega
                  have h2 : lbN < 2 ^ 64 := by unfold vkAlgLimbBase at hLbLtB; omega
                  dsimp only [laN, lbN] at h1 h2 hLa64 hNeedAdd ⊢; omega
                let dVal := laN - (lbN + borrow.toNat)
                have hDBv : BitVec.ofNat 64 laN - (BitVec.ofNat 64 lbN + borrow) =
                    BitVec.ofNat 64 dVal := BitVec.eq_of_toNat_eq (by
                  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hLa64, hNeedAdd]; exact hGeS),
                    hLa64, hNeedAdd, vkAlg_bv64_ofNat_toNat (by dsimp [dVal]; omega)])
                obtain ⟨okSt, hmSt⟩ := vkAlg_limb_store_bv (offBv := rOffBv) (k := s) dVal
                  (by dsimp [dVal]; omega) hDIdx (by omega) hDM
                rw [hDBv]; apply vkAlg_wp_store64 okSt
                sym => fsteps_nogrp; ftactic =>
                refine ⟨dL.set (rOffBv.toNat + s.toNat) dVal, by simp [hDLen],
                  vkAlg_set_pref_preserve hDLen (by omega) hDIdx hPrefD,
                  vkAlg_set_out_bd hDIdx (by dsimp [dVal]; omega) hBdD, ?_, ?_, hmSt⟩
                · intro j hj1 hj2; rw [List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem (by simp [hDLen]; omega), Option.getD_some,
                    List.getElem_set_ne (by omega)]
                  have := hRestD j (by omega) hj2
                  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                    Option.getD_some] at this
                · rw [vkAlgLimbsVal_drop_take_set_hi hDIdx, hR1Step, hBStep]
                  have h1 : vkAlgLimbBase ^ s.toNat * dVal + vkAlgLimbBase ^ s.toNat * lbN +
                      vkAlgLimbBase ^ s.toNat * borrow.toNat = vkAlgLimbBase ^ s.toNat * laN := by
                    rw [← Nat.mul_add, ← Nat.mul_add]; congr 1; dsimp [dVal, laN, lbN]; omega
                  have h0Bv : (0 : BitVec 64).toNat = 0 := rfl
                  rw [h0Bv, Nat.mul_zero, Nat.add_zero]; omega
              · ftactic =>
                have hLtS : laN < lbN + borrow.toNat := by
                  have h1 : laN < 2 ^ 64 := by unfold vkAlgLimbBase at hLaLtB; omega
                  have h2 : lbN < 2 ^ 64 := by unfold vkAlgLimbBase at hLbLtB; omega
                  dsimp only [laN, lbN] at h1 h2 hLa64 hNeedAdd ⊢; omega
                let dVal := laN + vkAlgLimbBase - (lbN + borrow.toNat)
                have hDBv : BitVec.ofNat 64 laN + 0x100000000#64 - (BitVec.ofNat 64 lbN + borrow) =
                    BitVec.ofNat 64 dVal := BitVec.eq_of_toNat_eq (by
                  have hA1 : (BitVec.ofNat 64 laN + 0x100000000#64).toNat =
                      laN + vkAlgLimbBase := by
                    rw [BitVec.toNat_add, hLa64, show (0x100000000#64 : BitVec 64).toNat =
                      vkAlgLimbBase from rfl, Nat.mod_eq_of_lt (by omega)]
                  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hA1, hNeedAdd]; omega),
                    hA1, hNeedAdd, vkAlg_bv64_ofNat_toNat (by dsimp [dVal]; omega)])
                obtain ⟨okSt, hmSt⟩ := vkAlg_limb_store_bv (offBv := rOffBv) (k := s) dVal
                  (by dsimp [dVal]; omega) hDIdx (by omega) hDM
                change wp _ _ _ (Expr.store (t := i64)
                  (Arg.var (BitVec.ofNat 64 laN + 0x100000000#64 -
                    (BitVec.ofNat 64 lbN + borrow))) _ _) ml'
                rw [hDBv]; apply vkAlg_wp_store64 okSt; sym => fsteps_nogrp; ftactic =>
                refine ⟨dL.set (rOffBv.toNat + s.toNat) dVal, by simp [hDLen],
                  vkAlg_set_pref_preserve hDLen (by omega) hDIdx hPrefD,
                  vkAlg_set_out_bd hDIdx (by dsimp [dVal]; omega) hBdD, ?_, ?_, hmSt⟩
                · intro j hj1 hj2; rw [List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem (by simp [hDLen]; omega), Option.getD_some,
                    List.getElem_set_ne (by omega)]
                  have := hRestD j (by omega) hj2
                  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                    Option.getD_some] at this
                · rw [vkAlgLimbsVal_drop_take_set_hi hDIdx, hR1Step, hBStep]
                  have h1 : vkAlgLimbBase ^ s.toNat * dVal + vkAlgLimbBase ^ s.toNat * lbN +
                      vkAlgLimbBase ^ s.toNat * borrow.toNat =
                      vkAlgLimbBase ^ s.toNat * laN + vkAlgLimbBase ^ (s.toNat + 1) := by
                    rw [Nat.pow_succ, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]
                    congr 1; dsimp [dVal, laN, lbN]; omega
                  have h1Bv : (1 : BitVec 64).toNat = 1 := rfl
                  rw [h1Bv, Nat.mul_one]; omega
        · intro Jlb hJlb; sym =>
            fsteps_nogrp
            · ftactic =>
              have hsl : s.toNat < blenBv.toNat := by omega
              have hBIdx : bOffBv.toNat + s.toNat < dL.length := by omega
              have hLdB := vkAlg_limb_load_bv (offBv := bOffBv) (k := s) hBIdx (by omega) hDM
              have hBGet : dL[bOffBv.toNat + s.toNat]'hBIdx =
                  limbs.getD (bOffBv.toNat + s.toNat) 0 := by
                have h1 := hPrefD (bOffBv.toNat + s.toNat) (by omega)
                rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hBIdx,
                  Option.getD_some] at h1
              apply vkAlg_wp_load64 hLdB; sym => fsteps_nogrp; ftactic =>
              exact ⟨rfl, by simp [hsl, hBGet]⟩
            · ftactic =>
              have hsl : ¬ s.toNat < blenBv.toNat := by omega
              exact ⟨rfl, by simp [hsl]⟩
      · ftactic =>
        have hsEq : s.toNat = rlenBv.toNat := by omega
        rw [hsEq] at hSumD hBdD
        rw [vkAlgLimbsVal_take_ge (xs := vkAlgNumSlice limbs bNum)
          (by rw [vkAlgNumSlice_length hBWf.1 hBWf.2.1]; exact hBLenLe)] at hSumD
        have hDiff := vk_divrem_sub_borrow_zero (by omega) hBr01 hBdD hSumD hGe
        floop_inv
          (inv := fun (rl2, ()) mlT => mlT = mlS ∧ rl2.toNat ≤ rlenBv.toNat ∧
            vkAlgLimbsVal ((dL.drop rOffBv.toNat).take rl2.toNat) =
              vkAlgLimbsVal ((limbs.drop rOffBv.toNat).take rlenBv.toNat) -
                vkAlgLimbsVal ((limbs.drop bOffBv.toNat).take blenBv.toNat))
          (μ := fun (rl2, ()) => rl2.toNat)
        · fjump; exact ⟨rfl, Nat.le_refl _, hDiff⟩
        · rename_i ihT hRl2Le hRl2Val
          sym =>
            fsteps_nogrp
            · ftactic =>
              have hRl2Pos : 0 < rl2.toNat := by omega
              have hTopIdx : rOffBv.toNat + (rl2.toNat - 1) < dL.length := by omega
              have hAddr : (rOffBv + rl2 - 1#64).toNat = rOffBv.toNat + (rl2.toNat - 1) := by
                have h1 : (rOffBv + rl2).toNat = rOffBv.toNat + rl2.toNat := by
                  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
                have h1Bv : (1#64 : BitVec 64).toNat = 1 := rfl
                rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h1, h1Bv]; omega), h1, h1Bv]
                omega
              have hLdTop : loadVal mlS i64 (limbsPtr + (rOffBv + rl2 - 1#64) * (8 : BitVec 64)) =
                  some (BitVec.ofNat 64 (dL[rOffBv.toNat + (rl2.toNat - 1)]'hTopIdx)) := by
                rw [vkAlg_bv64_mul8, hAddr]; exact vkAlgU64ArrayAt_load hTopIdx hDM
              have hTopLt64 : dL[rOffBv.toNat + (rl2.toNat - 1)]'hTopIdx < 2 ^ 64 := by
                have := hBdD (rl2.toNat - 1) (by omega)
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hTopIdx,
                  Option.getD_some] at this; omega
              apply vkAlg_wp_load64 hLdTop; sym =>
                fsteps_nogrp
                · ftactic =>
                  have hSub : (rl2 - 1).toNat = rl2.toNat - 1 := vkAlg_bv64_sub1_toNat hRl2Pos
                  omega
                · ftactic =>
                  have hSub : (rl2 - 1).toNat = rl2.toNat - 1 := vkAlg_bv64_sub1_toNat hRl2Pos
                  have hTop0 := vkAlg_bv64_eq0_nat hTopLt64 (by assumption)
                  refine ⟨rfl, by omega, ?_⟩; rw [hSub]
                  have htr := vkAlgLimbsVal_trim_zero (xs := dL.drop rOffBv.toNat)
                    (k := rl2.toNat - 1) (by rw [List.length_drop, hDLen]; omega)
                    (by rw [List.getElem_drop]; exact hTop0)
                  rw [show rl2.toNat - 1 + 1 = rl2.toNat by omega] at htr; rwa [← htr]
                · ftactic =>
                  have hTopNz := vkAlg_bv64_ne0_pos (by assumption : BitVec.ofNat 64 _ ≠ 0#64)
                  have hRl2Wf : VkAlgNumWf dL ⟨rOffBv.toNat, rl2.toNat, 0, 0⟩ :=
                    vkAlgNumWf_mk (by rw [hDLen]; omega) (by rw [hDLen]; omega)
                      (by omega) (fun _ => rfl) (fun j hj => hBdD j (by omega)) fun _ => by
                        rw [show rOffBv.toNat + rl2.toNat - 1 = rOffBv.toNat + (rl2.toNat - 1)
                          by omega, List.getD_eq_getElem?_getD,
                          List.getElem?_eq_getElem (by rw [hDLen]; omega)]
                        exact hTopNz
                  exact hQ rl2 dL mlS hDLen hRl2Le hPrefD hRl2Wf hRl2Val hDM
            · ftactic =>
              have h0Bv : (0 : BitVec 64).toNat = 0 := rfl
              have hRl2Z : rl2.toNat = 0 := by omega
              have hRl2Wf : VkAlgNumWf dL ⟨rOffBv.toNat, rl2.toNat, 0, 0⟩ :=
                vkAlgNumWf_mk (by rw [hDLen]; omega) (by rw [hDLen]; omega)
                  (by omega) (fun _ => rfl) (fun j hj => hBdD j (by omega)) (fun hp => by omega)
              exact hQ rl2 dL mlS hDLen hRl2Le hPrefD hRl2Wf hRl2Val hDM

/-! ## 3. `divrem_core_loop_wp` (fn 10c), `bi_divrem_mag_wp` (fn 10), & `bi_div_exact_wp` (fn 11) -/

public theorem brep_vkalg_divrem_core_loop_wp (Γ : Env)
    (hMag : Γ.Has "brep_vkalg_bi_cmp_mag" brepVkAlgBiCmpMagSpec)
    (hShl1 : Γ.Has "brep_vkalg_divrem_shl1" brepVkAlgDivremShl1Spec)
    (hSubTrim : Γ.Has "brep_vkalg_divrem_sub_trim" brepVkAlgDivremSubTrimSpec) :
    ∀ xs m Q X, brepVkAlgDivremCoreLoopSpec xs m Q X →
      Func.wp Γ brep_vkalg_divrem_core_loop.body xs m Q X := by
  dsimp [brep_vkalg_divrem_core_loop]
  rintro ⟨limbsPtr, aPtr, bPtr, qOffBv, rOffBv, ⟨⟩⟩ m Q X
    ⟨st, a, b, R, hWf, hInA, hInB, haPos, hbPos, rfl, rfl, hFit, hm0, hRoR, hQ⟩
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp hm0
  have hmEq0 : (VkAlgU64ArrayAt limbsPtr st.limbs ⋆ Eq mR) m :=
    sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩
  obtain ⟨hARoR, hBRoR⟩ := hRoR mR hRm
  have hARo := vkAlgNumRoAt_lift hmEq0 hARoR; have hBRo := vkAlgNumRoAt_lift hmEq0 hBRoR
  have hLenLeCap := hWf.1; have hCapLeMax := hWf.2.1; have hLimbsLen := hWf.2.2.1
  have hALeSt := hInA.1; have hBLeSt := hInB.1
  have hMaxV : vkAlgMaxCount = 0x0FFFFFFF := rfl; have hBaseV : vkAlgLimbBase = 0x100000000 := rfl
  have hStLen64 := vkAlg_bv64_ofNat_toNat (n := st.len) (by omega)
  have hROff64 := vkAlg_bv64_ofNat_toNat (n := st.len + a.len) (by omega)
  have hAO64 := vkAlg_bv64_ofNat_toNat hARo.1; have hAL64 := vkAlg_bv64_ofNat_toNat hARo.2.1
  have hBO64 := vkAlg_bv64_ofNat_toNat hBRo.1; have hBL64 := vkAlg_bv64_ofNat_toNat hBRo.2.1
  let va := vkAlgLimbsVal (vkAlgNumSlice st.limbs a)
  let vb := vkAlgLimbsVal (vkAlgNumSlice st.limbs b)
  have hvbPos : 0 < vb := vkAlgNumVal_mag_pos hInB.2 hbPos
  have hNeedNat : (BitVec.ofNat 64 a.len + BitVec.ofNat 64 b.len + 1#64).toNat =
      a.len + b.len + 1 := by
    have h1 : (BitVec.ofNat 64 a.len + BitVec.ofNat 64 b.len).toNat = a.len + b.len := by
      rw [BitVec.toNat_add, hAL64, hBL64, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, h1, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  unfold Func.wp brep_vkalg_divrem_core_loop_body
  apply vkAlg_wp_load64 hARo.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hARo.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hBRo.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hBRo.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
  clear hARo hBRo
  floop_inv
    (inv := fun (z, ()) mlZ => z.toNat ≤ a.len + b.len + 1 ∧
      ∃ curL : List Nat, curL.length = st.cap ∧
        (∀ p, p < st.len → curL.getD p 0 = st.limbs.getD p 0) ∧
        (∀ t, t < z.toNat → curL.getD (st.len + t) 0 = 0) ∧
        (VkAlgU64ArrayAt limbsPtr curL ⋆ Eq mR) mlZ)
    (μ := fun (z, ()) => a.len + b.len + 1 - z.toNat)
  · fjump; exact ⟨Nat.zero_le _, st.limbs, hLimbsLen, fun _ _ => rfl,
      fun _ ht => by simp at ht, hmEq0⟩
  · rename_i mlZ ihZ hzLe curL hCLen hPrefZ hZeroZ hCurZM
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hzLt : z.toNat < a.len + b.len + 1 := by c0_grind
        have hz1Nat := vkAlg_bv64_add1_toNat (x := z) (by omega)
        have hDstIdx : st.len + z.toNat < curL.length := by omega
        obtain ⟨okSt, hmSt⟩ := vkAlg_limb_store_at 0 hStLen64 (by decide) hDstIdx (by omega) hCurZM
        apply vkAlg_wp_store64_imm okSt; sym =>
          fsteps_nogrp
          · ftactic => have : (z + 1).toNat = z.toNat + 1 := hz1Nat; omega
          · ftactic =>
            have hz1' : (z + 1).toNat = z.toNat + 1 := hz1Nat; rw [hz1']
            exact ⟨by omega, curL.set (st.len + z.toNat) 0, by simp [hCLen],
              vkAlg_set_pref_preserve (by omega) (by omega) hDstIdx hPrefZ,
              vk_divrem_zero_step hDstIdx hZeroZ, hmSt⟩
      · ftactic =>
        have hzEq : z.toNat = a.len + b.len + 1 := by c0_grind
        rw [hzEq] at hZeroZ
        have hPos0 : (BitVec.ofNat 64 a.len * (32 : BitVec 64)).toNat = 32 * a.len := by
          rw [BitVec.toNat_mul, hAL64, show (32 : BitVec 64).toNat = 32 from rfl,
            Nat.mod_eq_of_lt (by omega)]; omega
        floop_inv
          (inv := fun (rlen, pos, ()) mlP => pos.toNat ≤ 32 * a.len ∧ rlen.toNat ≤ b.len ∧
            ∃ pL : List Nat, pL.length = st.cap ∧
              (∀ p, p < st.len → pL.getD p 0 = st.limbs.getD p 0) ∧
              (∀ j, j < a.len → pL.getD (st.len + j) 0 < vkAlgLimbBase) ∧
              VkAlgNumWf pL ⟨st.len + a.len, rlen.toNat, 0, 0⟩ ∧
              vkAlgLimbsVal ((pL.drop st.len).take a.len) % 2 ^ pos.toNat = 0 ∧
              va / 2 ^ pos.toNat =
                (vkAlgLimbsVal ((pL.drop st.len).take a.len) / 2 ^ pos.toNat) * vb +
                vkAlgLimbsVal ((pL.drop (st.len + a.len)).take rlen.toNat) ∧
              vkAlgLimbsVal ((pL.drop (st.len + a.len)).take rlen.toNat) < vb ∧
              (VkAlgU64ArrayAt limbsPtr pL ⋆ Eq mR) mlP)
          (μ := fun (_, pos, ()) => pos.toNat)
        · fjump
          have hQ0 : vkAlgLimbsVal ((curL.drop st.len).take a.len) = 0 :=
            vkAlgLimbsVal_zeros (by omega) (fun t ht => hZeroZ t (by omega))
          have hVaLt : va < 2 ^ (32 * a.len) := by
            have h := vkAlgLimbsVal_lt_pow (vkAlgNumSlice st.limbs a)
              (vkAlg_slice_all_lt_base hInA.2)
            rwa [vkAlgNumSlice_length hInA.2.1 hInA.2.2.1, vkAlg_pow_base_eq] at h
          have h0Bv : (0 : BitVec 64).toNat = 0 := rfl
          exact ⟨by rw [hPos0]; exact Nat.le_refl _, Nat.zero_le _, curL, hCLen, hPrefZ,
            fun j hj => by rw [hZeroZ j (by omega)]; unfold vkAlgLimbBase; omega,
            vkAlgNumWf_mk (by rw [hCLen]; omega) (by rw [h0Bv, hCLen]; omega) (by omega)
              (fun _ => rfl) (fun _ hk => by rw [h0Bv] at hk; omega)
              (fun hk => by rw [h0Bv] at hk; omega),
            by rw [hQ0, Nat.zero_mod],
            by rw [hPos0, hQ0, Nat.zero_div, Nat.zero_mul, Nat.div_eq_of_lt hVaLt]
               simp [vkAlgLimbsVal],
            by simp [vkAlgLimbsVal]; exact hvbPos, hCurZM⟩
        · rename_i mlP ihP hPosLe hRlLe pL hPLen hPrefP hQBdP hRWfP hQModP hDivP hRLtP hPM
          clear hCurZM ihZ hzLe hzEq hZeroZ hPrefZ hCLen hmEq0 hm0
          sym =>
            fsteps_nogrp
            · ftactic =>
              have hPosGt : 0 < pos.toNat := by omega
              have hPos1 : (pos - 1#64).toNat = pos.toNat - 1 := vkAlg_bv64_sub1_toNat hPosGt
              let p' := pos.toNat - 1
              obtain ⟨hLiBv, hBiBv, hLdA, hBitEq, hBitVa⟩ := vk_divrem_pos_bit_extract
                hWf hInA hPLen hPosGt hPosLe hPrefP hPM
              have hAIdx : a.off + p' / 32 < pL.length := by dsimp [p']; omega
              let bitN := (pL[a.off + p' / 32]'hAIdx / 2 ^ (p' % 32)) % 2
              let oldR := vkAlgLimbsVal ((pL.drop (st.len + a.len)).take rlen.toNat)
              apply vkAlg_wp_load64 hLdA; sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hShl1
              dsimp only [vals, Arg.val, brepVkAlgDivremShl1Spec]
              refine ⟨pL, Eq mR, by rw [hROff64]; omega, by omega,
                by rw [hBitEq]; exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide)),
                by rw [hROff64]; exact hRWfP, hPM, ?_⟩
              intro rl1 r1L mlR1 hR1Len hRl1Le hPrefR1 hWfR1 hValR1 hR1M
              rw [hROff64] at hPrefR1 hWfR1 hValR1; rw [hBitEq] at hValR1
              let r1Val := 2 * oldR + bitN
              have hArrR1 := vkAlgU64ArrayAt_to_ro (by omega) hR1M
              obtain ⟨hBWfR1, hBValR1⟩ :=
                vk_divrem_b_in_r1 hInB hFit hPLen (by omega) hPrefP hPrefR1
              apply wp_call_of_spec; apply hMag; dsimp only [vals, Arg.val, brepVkAlgBiCmpMagSpec]
              refine ⟨r1L, hArrR1, by rw [hROff64]; exact hWfR1,
                by rw [hBO64, hBL64]; exact hBWfR1, ?_⟩
              simp only [hROff64, hBO64, hBL64, hBValR1]; change wp _ _ _ _ _
              have hR1Sl : vkAlgLimbsVal
                  (vkAlgNumSlice r1L ⟨st.len + a.len, rl1.toNat, 0, 0⟩) = r1Val := hValR1
              rw [hR1Sl]
              apply wp_join_group (ts := [i64]) (P := fun (rlN, ()) mlN =>
                rlN.toNat ≤ b.len ∧ ∃ nL : List Nat, nL.length = st.cap ∧
                  (∀ p, p < st.len → nL.getD p 0 = st.limbs.getD p 0) ∧
                  (∀ j, j < a.len → nL.getD (st.len + j) 0 < vkAlgLimbBase) ∧
                  VkAlgNumWf nL ⟨st.len + a.len, rlN.toNat, 0, 0⟩ ∧
                  vkAlgLimbsVal ((nL.drop st.len).take a.len) % 2 ^ p' = 0 ∧
                  va / 2 ^ p' =
                    (vkAlgLimbsVal ((nL.drop st.len).take a.len) / 2 ^ p') * vb +
                    vkAlgLimbsVal ((nL.drop (st.len + a.len)).take rlN.toNat) ∧
                  vkAlgLimbsVal ((nL.drop (st.len + a.len)).take rlN.toNat) < vb ∧
                  (VkAlgU64ArrayAt limbsPtr nL ⋆ Eq mR) mlN)
              · rintro _Jsub ⟨rlN, ⟨⟩⟩ mlN hPost
                sym =>
                  fsteps_nogrp
                  · ftactic => have : (pos - 1).toNat = pos.toNat - 1 := hPos1; omega
                  · ftactic =>
                    have hp1' : (pos - 1).toNat = p' := hPos1; rw [hp1']
                    exact ⟨by dsimp [p']; omega, hPost⟩
              · intro Jsub hJsub; sym =>
                  fsteps_nogrp
                  · ftactic =>
                    have hGe : vb ≤ r1Val := by
                      have h1 : BitVec.sle 0 (BitVec.ofInt 64 (vkAlgIntSign
                          ((r1Val : Int) - (vb : Int)))) = true := by assumption
                      unfold vkAlgIntSign at h1; split at h1
                      · exact absurd h1 (by decide)
                      · omega
                    have hBLenLe :=
                      vk_divrem_blen_le_rl1 hInB hbPos hWfR1 (by rw [hR1Sl]; exact hGe)
                    apply wp_call_of_spec; apply hSubTrim
                    dsimp only [vals, Arg.val, brepVkAlgDivremSubTrimSpec]
                    refine ⟨r1L, Eq mR, by rw [hROff64, hBO64, hBL64]; omega,
                      by rw [hROff64, hR1Len, hPLen]; omega, by rw [hR1Len, hPLen]; omega,
                      by rw [hBL64]; exact hBLenLe,
                      by rw [hROff64]; exact hWfR1, by rw [hBO64, hBL64]; exact hBWfR1,
                      by rw [hROff64, hBO64, hBL64]
                         rw [show vkAlgLimbsVal (List.take b.len (List.drop b.off r1L)) = vb
                           from hBValR1, hValR1]; exact hGe, hR1M, ?_⟩
                    intro rl2 dL mlS hDLen hRl2Le hPrefD1 hRl2Wf hRl2Val hDM
                    rw [hROff64] at hPrefD1 hRl2Wf hRl2Val; rw [hBO64, hBL64] at hRl2Val
                    have hPrefD : ∀ p, p < st.len + a.len → dL.getD p 0 = pL.getD p 0 :=
                      fun p hp => by rw [hPrefD1 p hp, hPrefR1 p hp]
                    rw [show vkAlgLimbsVal (List.take b.len (List.drop b.off r1L)) = vb
                      from hBValR1, hValR1] at hRl2Val
                    obtain ⟨hNewQLtB, hOrBv, hRl2LeB, hDL2Len, hPref2, hQBd2, hWf2, hMod2,
                      hDiv2, hRLt2⟩ := vk_divrem_sub_setbit_inv hFit hInB hPLen (by omega)
                      hPosGt hPosLe hPrefP hPrefD hQBdP hQModP hDivP hRLtP
                      (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))) hBitVa hGe hRl2Val hRl2Wf
                    obtain ⟨hLdQ, hAddrQ⟩ := vk_divrem_setbit_load hCapLeMax (by omega)
                      (by omega) hPosGt hPosLe hLiBv hDM
                    have hQIdx : st.len + p' / 32 < dL.length := by dsimp [p']; omega
                    let newQw := dL[st.len + p' / 32]'hQIdx + 2 ^ (p' % 32)
                    have hOrBv' : (BitVec.ofNat 64 (dL[st.len + p' / 32]'hQIdx) |||
                        ((1 : BitVec 64) <<< (((pos - 1) &&& 31).toNat % 64))) =
                        BitVec.ofNat 64 newQw := by
                      have h1 : ((pos - 1) &&& 31).toNat % 64 =
                          (BitVec.ofNat 64 (p' % 32)).toNat := by
                        rw [vkAlg_bv64_ofNat_toNat (by omega),
                          show ((pos - 1) &&& 31).toNat = p' % 32 from hBiBv,
                          Nat.mod_eq_of_lt (by omega)]
                      rw [h1, show (1 : BitVec 64) = 1#64 from rfl, ← BitVec.shiftLeft_eq']
                      exact hOrBv
                    obtain ⟨okQ, hmQ⟩ := vkAlgU64ArrayAt_store newQw
                      (by have hB : newQw < vkAlgLimbBase := hNewQLtB
                          unfold vkAlgLimbBase at hB; omega) hQIdx hDM
                    rw [hAddrQ] at okQ hmQ
                    sym => fsteps_nogrp; ftactic =>
                    apply vkAlg_wp_load64 hLdQ; sym => fsteps_nogrp; ftactic =>
                    rw [hOrBv']; apply vkAlg_wp_store64 okQ; sym => fsteps_nogrp; ftactic =>
                    exact ⟨hRl2LeB, _, hDL2Len, hPref2, hQBd2, hWf2, hMod2, hDiv2, hRLt2, hmQ⟩
                  · ftactic =>
                    have hLt : r1Val < vb := by
                      have h1 : BitVec.sle 0 (BitVec.ofInt 64 (vkAlgIntSign
                          ((r1Val : Int) - (vb : Int)))) = false := by assumption
                      unfold vkAlgIntSign at h1; split at h1
                      · omega
                      · split at h1 <;> exact absurd h1 (by decide)
                    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := vk_divrem_nosub_inv hFit hInB
                      hPLen (by omega) hPosGt hPrefP hPrefR1 hQBdP hQModP hDivP hBitVa hWfR1
                      hValR1 hLt
                    exact ⟨h1, r1L, h2, h3, h4, h5, h6, h7, h8, hR1M⟩
            · ftactic =>
              have h0Bv : (0 : BitVec 64).toNat = 0 := rfl
              have hPos0' : pos.toNat = 0 := by omega
              rw [hPos0', Nat.pow_zero, Nat.div_one, Nat.div_one] at hDivP
              exact hQ rlen pL mlP hRlLe hPLen hPrefP hQBdP hRWfP hDivP hRLtP
                (vkAlg_sep_eq_to_pred hRm hPM)

public theorem brep_vkalg_bi_divrem_mag_wp (Γ : Env)
    (hMag : Γ.Has "brep_vkalg_bi_cmp_mag" brepVkAlgBiCmpMagSpec)
    (hCore : Γ.Has "brep_vkalg_divrem_core_loop" brepVkAlgDivremCoreLoopSpec) :
    ∀ xs m Q X, brepVkAlgBiDivremMagSpec xs m Q X →
      Func.wp Γ brep_vkalg_bi_divrem_mag.body xs m Q X := by
  dsimp [brep_vkalg_bi_divrem_mag]
  rintro ⟨arenaPtr, aPtr, bPtr, outQPtr, outRPtr, ⟨⟩⟩ m Q X
    ⟨limbsPtr, tmpPtr, st, a, b, R, hInA, hInB, hm0, hRoR, hQ⟩
  obtain ⟨mR, hRm, hARoR, hBRoR, hARo, hBRo, hWf, hmEq0, hmAr0⟩ := vk_divrem_arena_ro2 hm0 hRoR
  have hLenLeCap := hWf.1; have hCapLeMax := hWf.2.1; have hLimbsLen := hWf.2.2.1
  have hMaxV : vkAlgMaxCount = 0x0FFFFFFF := rfl; have hBaseV : vkAlgLimbBase = 0x100000000 := rfl
  have hStLen64 := vkAlg_bv64_ofNat_toNat (n := st.len) (by omega)
  have hStCap64 := vkAlg_bv64_ofNat_toNat (n := st.cap) (by omega)
  have hAO64 := vkAlg_bv64_ofNat_toNat hARo.1; have hAL64 := vkAlg_bv64_ofNat_toNat hARo.2.1
  have hBO64 := vkAlg_bv64_ofNat_toNat hBRo.1; have hBL64 := vkAlg_bv64_ofNat_toNat hBRo.2.1
  have hRet5 : Q (5#64, ()) m := hQ 5#64 st m (Or.inr (Or.inr rfl)) hWf (vkAlgArenaExtends_refl st)
    (fun h => absurd h (by decide)) (fun _ => hm0) (fun h => absurd h (by decide))
  let va := vkAlgLimbsVal (vkAlgNumSlice st.limbs a)
  let vb := vkAlgLimbsVal (vkAlgNumSlice st.limbs b)
  unfold Func.wp brep_vkalg_bi_divrem_mag_body
  apply vkAlg_wp_load64 hARo.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hBRo.2.2.2.2.2.1; sym =>
    fsteps_nogrp
    · ftactic =>
      exact hQ 3#64 st m (Or.inr (Or.inl rfl)) hWf (vkAlgArenaExtends_refl st)
        (fun _ => ⟨vkAlg_bv64_eq0_nat hBRo.2.1 (by assumption), hm0⟩)
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    · ftactic =>
      have hbPos := vkAlg_bv64_ne0_pos (by assumption : BitVec.ofNat 64 b.len ≠ 0#64)
      have ha0 := vkAlg_bv64_eq0_nat hARo.2.1 (by assumption)
      let rz : VkAlgNumModel := ⟨st.len, 0, 0, 0⟩
      obtain ⟨oq0, oq1, oq2, oq3, hmQ⟩ := vkAlgNumSlot_store rz (by dsimp [rz]; omega)
        (by dsimp [rz]; omega) (by dsimp [rz]; omega) (by dsimp [rz]; omega)
        (fperm% hmEq0 : (VkAlgNumSlot outQPtr ⋆ _) m)
      obtain ⟨or0, or1, or2, or3, hmQR⟩ := vkAlgNumSlot_store rz (by dsimp [rz]; omega)
        (by dsimp [rz]; omega) (by dsimp [rz]; omega) (by dsimp [rz]; omega)
        (fperm% hmQ : (VkAlgNumSlot outRPtr ⋆ _) _)
      apply vkAlg_wp_store64 oq0; sym => fsteps_nogrp; ftactic =>
      apply vkAlg_wp_store64_imm oq1; sym => fsteps_nogrp; ftactic =>
      apply vkAlg_wp_store64_imm oq2; sym => fsteps_nogrp; ftactic =>
      apply vkAlg_wp_store64_imm oq3; sym => fsteps_nogrp; ftactic =>
      apply vkAlg_wp_store64 or0; sym => fsteps_nogrp; ftactic =>
      apply vkAlg_wp_store64_imm or1; sym => fsteps_nogrp; ftactic =>
      apply vkAlg_wp_store64_imm or2; sym => fsteps_nogrp; ftactic =>
      apply vkAlg_wp_store64_imm or3
      apply hQ 1#64 st _ (Or.inl rfl) hWf (vkAlgArenaExtends_refl st)
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
      intro _; have hInZ := vk_divrem_zero_inArena hWf
      exact ⟨hbPos, rz, rz, hInZ, hInZ, rfl, rfl, by simp [vkAlgNumSlice, rz, ha0, vkAlgLimbsVal],
        by simp [vkAlgNumSlice, rz, vkAlgLimbsVal]; exact vkAlgNumVal_mag_pos hInB.2 hbPos,
        fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hmQR : (_ ⋆ Eq mR) _))⟩
    ftactic =>
    have hbPos := vkAlg_bv64_ne0_pos (by assumption : BitVec.ofNat 64 b.len ≠ 0#64)
    have haPos := vkAlg_bv64_ne0_pos (by assumption : BitVec.ofNat 64 a.len ≠ 0#64)
    have hvbPos : 0 < vb := vkAlgNumVal_mag_pos hInB.2 hbPos
    apply vkAlg_wp_load64 hARo.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_load64 hBRo.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
    have hArrRo := vkAlgU64ArrayAt_to_ro (by omega)
      (fperm% hmAr0 : (VkAlgU64ArrayAt limbsPtr st.limbs ⋆ _) m)
    apply wp_call_of_spec; apply hMag; dsimp only [vals, Arg.val, brepVkAlgBiCmpMagSpec]
    refine ⟨st.limbs, hArrRo,
      (by rw [hAO64, hAL64]
          exact vkAlgNumWf_mk hInA.2.1 hInA.2.2.1 (by omega) (fun _ => rfl)
            hInA.2.2.2.2.2.1 hInA.2.2.2.2.2.2),
      (by rw [hBO64, hBL64]
          exact vkAlgNumWf_mk hInB.2.1 hInB.2.2.1 (by omega) (fun _ => rfl)
            hInB.2.2.2.2.2.1 hInB.2.2.2.2.2.2), ?_⟩
    simp only [hAO64, hAL64, hBO64, hBL64]
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hLt : va < vb := by
          have h1 : (BitVec.ofInt 64 (vkAlgIntSign ((va : Int) - (vb : Int)))).slt 0#64 = true :=
            by assumption
          unfold vkAlgIntSign at h1; split at h1
          · omega
          · split at h1 <;> exact absurd h1 (by decide)
        let rz : VkAlgNumModel := ⟨st.len, 0, 0, 0⟩; let ra : VkAlgNumModel := ⟨a.off, a.len, 0, 0⟩
        obtain ⟨oq0, oq1, oq2, oq3, hmQ⟩ := vkAlgNumSlot_store rz (by dsimp [rz]; omega)
          (by dsimp [rz]; omega) (by dsimp [rz]; omega) (by dsimp [rz]; omega)
          (fperm% hmEq0 : (VkAlgNumSlot outQPtr ⋆ _) m)
        obtain ⟨or0, or1, or2, or3, hmQR⟩ := vkAlgNumSlot_store ra hARo.1 hARo.2.1
          (by dsimp [ra]; omega) (by dsimp [ra]; omega)
          (fperm% hmQ : (VkAlgNumSlot outRPtr ⋆ _) _)
        apply vkAlg_wp_store64 oq0; sym => fsteps_nogrp; ftactic =>
        apply vkAlg_wp_store64_imm oq1; sym => fsteps_nogrp; ftactic =>
        apply vkAlg_wp_store64_imm oq2; sym => fsteps_nogrp; ftactic =>
        apply vkAlg_wp_store64_imm oq3; sym => fsteps_nogrp; ftactic =>
        apply vkAlg_wp_store64 or0; sym => fsteps_nogrp; ftactic =>
        apply vkAlg_wp_store64 or1; sym => fsteps_nogrp; ftactic =>
        apply vkAlg_wp_store64_imm or2; sym => fsteps_nogrp; ftactic =>
        apply vkAlg_wp_store64_imm or3
        apply hQ 1#64 st _ (Or.inl rfl) hWf (vkAlgArenaExtends_refl st)
          (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        intro _; exact ⟨hbPos, rz, ra, vk_divrem_zero_inArena hWf,
          ⟨hInA.1, vkAlgNumWf_mk hInA.2.1 hInA.2.2.1 (by omega) (fun _ => rfl)
            hInA.2.2.2.2.2.1 hInA.2.2.2.2.2.2⟩, rfl, rfl,
          by simp [vkAlgNumSlice, rz, vkAlgLimbsVal]; rfl, hLt,
          fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hmQR : (_ ⋆ Eq mR) _))⟩
      · ftactic => exact hRet5
      · ftactic =>
        have hEq : va = vb := by
          have hz := vkAlg_intSign_bv_eq0 (by assumption :
            BitVec.ofInt 64 (vkAlgIntSign ((va : Int) - (vb : Int))) = 0#64); omega
        have hCapSub : (BitVec.ofNat 64 st.cap - BitVec.ofNat 64 st.len).toNat =
            st.cap - st.len := by
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hStLen64, hStCap64]; exact hLenLeCap),
            hStCap64, hStLen64]
        have hFit1 : 1 ≤ st.cap - st.len := by
          have h1Bv : (1 : BitVec 64).toNat = 1 := rfl; omega
        obtain ⟨hWf1, hExt1, hInQ1, hInR1, hQV1, hRV1⟩ := vk_divrem_eq1_branch hWf hFit1
        let st1 : VkAlgArenaState := ⟨st.limbs.set st.len 1, st.len + 1, st.cap⟩
        let rq : VkAlgNumModel := ⟨st.len, 1, 0, 0⟩; let rr : VkAlgNumModel := ⟨st.len + 1, 0, 0, 0⟩
        obtain ⟨okL, hmL⟩ := vkAlgU64ArrayAt_store 1 (by decide) (i := st.len) (by omega)
          (fperm% hmAr0 : (VkAlgU64ArrayAt limbsPtr st.limbs ⋆ _) m)
        rw [show limbsPtr + BitVec.ofNat 64 (8 * st.len) =
          limbsPtr + BitVec.ofNat 64 st.len * (8 : BitVec 64) by
            rw [vkAlg_bv64_mul8, hStLen64]] at okL hmL
        obtain ⟨okLen, hmLen⟩ := vkAlgArenaLimbsAt_store_len
          (st := ⟨st.limbs.set st.len 1, st.len, st.cap⟩) (st.len + 1) hWf1 (by fperm hmL)
        have hLen1Bv : BitVec.ofNat 64 st.len + 1#64 = BitVec.ofNat 64 (st.len + 1) :=
          BitVec.eq_of_toNat_eq (by rw [vkAlg_bv64_add1_toNat (by omega), hStLen64,
            vkAlg_bv64_ofNat_toNat (by omega)])
        obtain ⟨oq0, oq1, oq2, oq3, hmQ⟩ := vkAlgNumSlot_store rq (by dsimp [rq]; omega)
          (by dsimp [rq]; omega) (by dsimp [rq]; omega) (by dsimp [rq]; omega)
          (fperm% hmLen : (VkAlgNumSlot outQPtr ⋆ _) _)
        obtain ⟨or0, or1, or2, or3, hmQR⟩ := vkAlgNumSlot_store rr (by dsimp [rr]; omega)
          (by dsimp [rr]; omega) (by dsimp [rr]; omega) (by dsimp [rr]; omega)
          (fperm% hmQ : (VkAlgNumSlot outRPtr ⋆ _) _)
        clear hmL hmLen hmQ
        apply vkAlg_wp_store64_imm okL; sym => fsteps_nogrp; ftactic =>
        change wp _ _ _ (Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 st.len + 1#64)) _ _) _
        rw [hLen1Bv]; apply vkAlg_wp_store64 okLen; sym => fsteps_nogrp; ftactic =>
        apply vkAlg_wp_store64 oq0; sym => fsteps_nogrp; ftactic =>
        apply vkAlg_wp_store64_imm oq1; sym => fsteps_nogrp; ftactic =>
        apply vkAlg_wp_store64_imm oq2; sym => fsteps_nogrp; ftactic =>
        apply vkAlg_wp_store64_imm oq3; sym => fsteps_nogrp; ftactic =>
        change wp _ _ _ (Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 st.len + 1#64)) _ _) _
        rw [hLen1Bv]; apply vkAlg_wp_store64 or0; sym => fsteps_nogrp; ftactic =>
        apply vkAlg_wp_store64_imm or1; sym => fsteps_nogrp; ftactic =>
        apply vkAlg_wp_store64_imm or2; sym => fsteps_nogrp; ftactic =>
        apply vkAlg_wp_store64_imm or3
        apply hQ 1#64 st1 _ (Or.inl rfl) hWf1 hExt1
          (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        intro _; exact ⟨hbPos, rq, rr, hInQ1, hInR1, rfl, rfl,
          by rw [hQV1, hRV1, Nat.one_mul, Nat.add_zero]; exact hEq, by rw [hRV1]; exact hvbPos,
          fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hmQR : (_ ⋆ Eq mR) _))⟩
      · ftactic => exact hRet5
      · ftactic => exact hRet5
      · ftactic => exact hRet5
      ftactic =>
      have hALeSt := hInA.1; have hBLeSt := hInB.1
      have hCapSub : (BitVec.ofNat 64 st.cap - BitVec.ofNat 64 st.len).toNat = st.cap - st.len := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hStLen64, hStCap64]; exact hLenLeCap),
          hStCap64, hStLen64]
      have hNeedNat : (BitVec.ofNat 64 a.len + BitVec.ofNat 64 b.len + 1#64).toNat =
          a.len + b.len + 1 := by
        have h1 : (BitVec.ofNat 64 a.len + BitVec.ofNat 64 b.len).toNat = a.len + b.len := by
          rw [BitVec.toNat_add, hAL64, hBL64, Nat.mod_eq_of_lt (by omega)]
        rw [BitVec.toNat_add, h1, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hFit : a.len + b.len + 1 ≤ st.cap - st.len := by
        have h1Bv : (1 : BitVec 64).toNat = 1 := rfl; omega
      have hROffBv : BitVec.ofNat 64 st.len + BitVec.ofNat 64 a.len =
          BitVec.ofNat 64 (st.len + a.len) := BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_add, hStLen64, hAL64, Nat.mod_eq_of_lt (by omega),
          vkAlg_bv64_ofNat_toNat (by omega)])
      have hROff64 := vkAlg_bv64_ofNat_toNat (n := st.len + a.len) (by omega)
      clear hRet5 hArrRo hARo hBRo
      rw [hROffBv]; apply wp_call_of_spec; apply hCore
      dsimp only [vals, Arg.val, brepVkAlgDivremCoreLoopSpec]
      refine ⟨st, a, b, array64 arenaPtr [limbsPtr, BitVec.ofNat 64 st.len, BitVec.ofNat 64 st.cap,
        tmpPtr] ⋆ VkAlgNumSlot outQPtr ⋆ VkAlgNumSlot outRPtr ⋆ Eq mR,
        hWf, hInA, hInB, haPos, hbPos, rfl, rfl, hFit, by fperm hmAr0,
        fun m' hm' => ⟨vkAlgNumRoAt_lift (fperm% hm' : (_ ⋆ Eq mR) m') hARoR,
          vkAlgNumRoAt_lift (fperm% hm' : (_ ⋆ Eq mR) m') hBRoR⟩, ?_⟩
      intro rlen pL mlP hRlLe hPLen hPrefP hQBdP hRWfP hDivP hRLtP hPM
      clear hmAr0 hmEq0 hm0
      floop_inv
        (inv := fun (qlen, ()) mlQ => mlQ = mlP ∧ qlen.toNat ≤ a.len ∧
          vkAlgLimbsVal ((pL.drop st.len).take qlen.toNat) =
            vkAlgLimbsVal ((pL.drop st.len).take a.len))
        (μ := fun (qlen, ()) => qlen.toNat)
      · fjump; exact ⟨rfl, by rw [hAL64]; exact Nat.le_refl _, by rw [hAL64]⟩
      · rename_i ihQ hQlLe hQlVal
        apply wp_join_group (ts := []) (P := fun () mlE => mlE = mlP ∧
          (qlen.toNat = 0 ∨ 0 < pL.getD (st.len + qlen.toNat - 1) 0))
        · rintro _Jq ⟨⟩ mlE ⟨rfl, hQTopOr0⟩
          have hQWf : VkAlgNumWf pL ⟨st.len, qlen.toNat, 0, 0⟩ :=
            vkAlgNumWf_mk (by omega) (by omega) (by omega) (fun _ => rfl)
              (fun j hj => hQBdP j (by omega)) fun hp => by
                rcases hQTopOr0 with h0 | hp'
                · omega
                · exact hp'
          have hQlBvEq : qlen = BitVec.ofNat 64 qlen.toNat :=
            BitVec.eq_of_toNat_eq (by rw [vkAlg_bv64_ofNat_toNat (by omega)])
          have hRlBvEq : rlen = BitVec.ofNat 64 rlen.toNat :=
            BitVec.eq_of_toNat_eq (by rw [vkAlg_bv64_ofNat_toNat (by omega)])
          let rq : VkAlgNumModel := ⟨st.len, qlen.toNat, 0, 0⟩
          obtain ⟨oq0, oq1, oq2, oq3, hmQ⟩ := vkAlgNumSlot_store rq
            (by dsimp [rq]; omega) (by dsimp [rq]; omega) (by dsimp [rq]; omega)
            (by dsimp [rq]; omega) (fperm% hPM : (VkAlgNumSlot outQPtr ⋆ _) mlE)
          obtain ⟨maR, mbR, huR, hdjR, ⟨wsR, hwsR, harrR⟩, hmbR⟩ := sep_iff.mp
            (fperm% hmQ : (VkAlgNumSlot outRPtr ⋆ _) _)
          match wsR, hwsR, harrR with
          | [w0, w1, w2, w3], _, harrR =>
            rw [vkAlg_array64_four_eq] at harrR
            have hR0 : ((cell64 outRPtr w0 ⋆ cell64 (outRPtr + 8#64) w1 ⋆
                cell64 (outRPtr + 16#64) w2 ⋆ cell64 (outRPtr + 24#64) w3) ⋆ _) _ :=
              sep_iff.mpr ⟨maR, mbR, huR, hdjR, harrR, hmbR⟩
            obtain ⟨or0, hmR1⟩ := store_cell64 (BitVec.ofNat 64 (st.len + a.len))
              (fperm% hR0 : (cell64 outRPtr w0 ⋆ _) _)
            obtain ⟨or1, hmR2⟩ := store_cell64 (BitVec.ofNat 64 rlen.toNat)
              (fperm% hmR1 : (cell64 (outRPtr + 8#64) w1 ⋆ _) _)
            obtain ⟨or2, hmR3⟩ := store_cell64 0#64
              (fperm% hmR2 : (cell64 (outRPtr + 16#64) w2 ⋆ _) _)
            obtain ⟨or3, hmR4⟩ := store_cell64 0#64
              (fperm% hmR3 : (cell64 (outRPtr + 24#64) w3 ⋆ _) _)
            have hmR4Hide := vk_hide_intro hmR4
            clear hR0 hmQ hmR1 hmR2 hmR3 hmR4 hPM
            apply vkAlg_wp_store64 oq0; sym => fsteps_nogrp; ftactic =>
            rw [hQlBvEq]; apply vkAlg_wp_store64 oq1; sym => fsteps_nogrp; ftactic =>
            apply vkAlg_wp_store64_imm oq2; sym => fsteps_nogrp; ftactic =>
            apply vkAlg_wp_store64_imm oq3; sym => fsteps_nogrp; ftactic =>
            apply vkAlg_wp_store64 or0; sym => fsteps_nogrp; ftactic =>
            rw [hRlBvEq]; apply vkAlg_wp_store64 or1; sym => fsteps_nogrp; ftactic =>
            apply vkAlg_wp_store64_imm or2; sym => fsteps_nogrp; ftactic =>
            apply vkAlg_wp_store64_imm or3; sym => fsteps_nogrp; ftactic =>
            apply wp_join_group (ts := []) (P := fun () mlF => Q (1#64, ()) mlF)
            · rintro _Jc ⟨⟩ mlF hFin; exact hFin
            · intro Jc hJc; sym =>
                fsteps_nogrp
                · ftactic =>
                  have hRl0 : rlen.toNat = 0 :=
                    vkAlg_bv64_eq0_nat (n := rlen.toNat) (by omega) (by assumption)
                  obtain ⟨hWf', hExt', hInR'⟩ := vk_divrem_commit_wf_r0 hWf hQlLe
                    (by omega) hPLen hPrefP hQBdP
                  let newLen := st.len + qlen.toNat
                  have hNLBv : BitVec.ofNat 64 st.len + BitVec.ofNat 64 qlen.toNat =
                      BitVec.ofNat 64 newLen := BitVec.eq_of_toNat_eq (by
                    rw [BitVec.toNat_add, hStLen64, vkAlg_bv64_ofNat_toNat (by omega),
                      Nat.mod_eq_of_lt (by omega),
                      vkAlg_bv64_ofNat_toNat (by dsimp [newLen]; omega)])
                  have hmR4 := vk_hide_elim hmR4Hide
                  obtain ⟨okLen, hmLen⟩ := vkAlgArenaLimbsAt_store_len
                    (st := ⟨pL, st.len, st.cap⟩) newLen hWf' (fperm% hmR4)
                  obtain ⟨okR0', hmR0'⟩ := store_cell64 (BitVec.ofNat 64 newLen)
                    (fperm% hmLen : (cell64 outRPtr _ ⋆ _) _)
                  rw [hRl0] at hmR0'
                  have hmFin := vk_divrem_pack_outR hRm (by dsimp [newLen]; omega)
                    (by decide) (fperm% hmR0')
                  clear hmR4 hmLen hmR0' hmR4Hide
                  rw [hNLBv]; apply vkAlg_wp_store64 okLen
                  sym => fsteps_nogrp; ftactic =>
                  rw [hNLBv]; apply vkAlg_wp_store64 okR0'; apply hJc
                  apply hQ 1#64 ⟨pL, newLen, st.cap⟩ _ (Or.inl rfl) hWf' hExt'
                    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
                  intro _; rw [hRl0] at hDivP hRLtP ⊢
                  exact ⟨hbPos, rq, ⟨newLen, 0, 0, 0⟩,
                    ⟨by dsimp [rq, newLen]; omega, hQWf⟩, hInR', rfl, rfl,
                    by rw [← hQlVal] at hDivP; exact hDivP, hRLtP, hmFin⟩
                · ftactic =>
                  obtain ⟨hWf', hExt', hInR'⟩ := vk_divrem_commit_wf_rnz hWf hRlLe hFit
                    hPLen hPrefP hQBdP hRWfP
                  let newLen := st.len + a.len + rlen.toNat
                  have hNLBv : BitVec.ofNat 64 (st.len + a.len) +
                      BitVec.ofNat 64 rlen.toNat = BitVec.ofNat 64 newLen :=
                    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, hROff64,
                      vkAlg_bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega),
                      vkAlg_bv64_ofNat_toNat (by dsimp [newLen]; omega)])
                  have hmR4 := vk_hide_elim hmR4Hide
                  obtain ⟨okLen, hmLen⟩ := vkAlgArenaLimbsAt_store_len
                    (st := ⟨pL, st.len, st.cap⟩) newLen hWf' (fperm% hmR4)
                  have hmFin := vk_divrem_pack_outR hRm (by omega) (by omega) (fperm% hmLen)
                  clear hmR4 hmLen hmR4Hide
                  rw [hNLBv]; apply vkAlg_wp_store64 okLen; apply hJc
                  apply hQ 1#64 ⟨pL, newLen, st.cap⟩ _ (Or.inl rfl) hWf' hExt'
                    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
                  intro _
                  exact ⟨hbPos, rq, ⟨st.len + a.len, rlen.toNat, 0, 0⟩,
                    ⟨by dsimp [rq, newLen]; omega, hQWf⟩, hInR', rfl, rfl,
                    by rw [← hQlVal] at hDivP; exact hDivP, hRLtP, hmFin⟩
        · intro Jq hJq; sym =>
            fsteps_nogrp
            · ftactic =>
              have hQlPos : 0 < qlen.toNat := by omega
              have hTopIdx : st.len + (qlen.toNat - 1) < pL.length := by omega
              obtain ⟨hLdTop, hTopLt64⟩ := vk_divrem_qtrim_top_load hCapLeMax
                (by omega) hPLen hQlPos hQlLe hQBdP hPM
              apply vkAlg_wp_load64 hLdTop; sym =>
                fsteps_nogrp
                · ftactic =>
                  have hSub : (qlen - 1).toNat = qlen.toNat - 1 := vkAlg_bv64_sub1_toNat hQlPos
                  omega
                · ftactic =>
                  have hSub : (qlen - 1).toNat = qlen.toNat - 1 := vkAlg_bv64_sub1_toNat hQlPos
                  have hTop0 := vkAlg_bv64_eq0_nat hTopLt64 (by assumption)
                  refine ⟨rfl, by omega, ?_⟩; rw [hSub]
                  have htr := vkAlgLimbsVal_trim_zero (xs := pL.drop st.len) (k := qlen.toNat - 1)
                    (by rw [List.length_drop, hPLen]; omega)
                    (by rw [List.getElem_drop]; exact hTop0)
                  rw [show qlen.toNat - 1 + 1 = qlen.toNat by omega] at htr; rwa [← htr]
                · ftactic =>
                  have hTopNz := vkAlg_bv64_ne0_pos (by assumption : BitVec.ofNat 64 _ ≠ 0#64)
                  refine ⟨rfl, Or.inr ?_⟩
                  rw [show st.len + qlen.toNat - 1 = st.len + (qlen.toNat - 1) by omega,
                    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hTopIdx]
                  exact hTopNz
            · ftactic =>
              have h0Bv : (0 : BitVec 64).toNat = 0 := rfl; exact ⟨rfl, Or.inl (by omega)⟩

public theorem brep_vkalg_bi_div_exact_wp (Γ : Env)
    (hDivRem : Γ.Has "brep_vkalg_bi_divrem_mag" brepVkAlgBiDivremMagSpec) :
    ∀ xs m Q X, brepVkAlgBiDivExactSpec xs m Q X →
      Func.wp Γ brep_vkalg_bi_div_exact.body xs m Q X := by
  dsimp [brep_vkalg_bi_div_exact]
  rintro ⟨arenaPtr, aPtr, bPtr, outQPtr, ⟨⟩⟩ m Q X
    ⟨limbsPtr, tmpPtr, st, a, b, R, hInA, hInB, hm0, hRoR, hQ⟩
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
    (fperm% hm0 : ((VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 4 ⋆ VkAlgNumSlot outQPtr) ⋆ R) m)
  have hmEq0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 4 ⋆
      VkAlgNumSlot outQPtr ⋆ Eq mR) m := fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  obtain ⟨hARoR, hBRoR⟩ := hRoR mR hRm
  have hARo := vkAlgNumRoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hARoR
  have hBRo := vkAlgNumRoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hBRoR
  have hSp0 := vkAlg_prefix4_open (fperm% hmEq0 : (VkAlgArenaPrefixAt _ _ _ _ 4 ⋆ _) m)
  obtain ⟨hWf, hmAr0⟩ := vkAlgArenaLimbsAt_open
    (fperm% hSp0 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
  have hLdTmp : loadVal m i64 (arenaPtr + 24#64) = some tmpPtr := by
    simpa using loadVal_array64 (i := 3) (by simp) (fperm% hmAr0 : (array64 arenaPtr _ ⋆ _) m)
  unfold Func.wp brep_vkalg_bi_div_exact_body
  apply vkAlg_wp_load64 hBRo.2.2.2.2.2.1; sym =>
    fsteps_nogrp
    · ftactic =>
      exact hQ 3#64 st m (Or.inr (Or.inl rfl)) hWf (vkAlgArenaExtends_refl st)
        (fun h => absurd h (by decide)) (fun _ => hm0)
    ftactic =>
    rw [vkAlg_bv64_idx32_0, vkAlg_bv64_idx32_k _ 1#64 32#64]
    apply wp_call_of_spec; apply hDivRem; dsimp only [vals, Arg.val, brepVkAlgBiDivremMagSpec]
    refine ⟨limbsPtr, tmpPtr, st, a, b,
      VkAlgWordSlots (tmpPtr + 64#64) 8 ⋆ VkAlgNumSlot outQPtr ⋆ Eq mR, hInA, hInB,
      fperm% hSp0, fun m' hm' => ⟨vkAlgNumRoAt_lift (fperm% hm' : (_ ⋆ Eq mR) m') hARoR,
        vkAlgNumRoAt_lift (fperm% hm' : (_ ⋆ Eq mR) m') hBRoR⟩, ?_⟩
    intro rc st1 m1 hRc hWf1 hExt1 h3 h5 h1
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hNe1 : rc ≠ 1#64 := by assumption
        have hmFail : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st1 ⋆
            VkAlgNumSlot tmpPtr ⋆ VkAlgNumSlot (tmpPtr + 32#64) ⋆
            VkAlgWordSlots (tmpPtr + 64#64) 8 ⋆ VkAlgNumSlot outQPtr ⋆ Eq mR) m1 := by
          rcases hRc with rfl | rfl | rfl
          · exact absurd rfl hNe1
          · exact fperm% (h3 rfl).2
          · exact fperm% (h5 rfl)
        have hCl := vkAlg_prefix4_close (R := VkAlgNumSlot outQPtr ⋆ Eq mR) (fperm% hmFail)
        exact hQ rc st1 m1 (by rcases hRc with h | h | h <;> simp [h]) hWf1 hExt1
          (fun h => absurd h hNe1)
          (fun _ => fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hCl : (_ ⋆ Eq mR) m1)))
      ftactic =>
      have hRc1 : rc = 1#64 := by assumption
      subst hRc1
      obtain ⟨_, q, r, hInQ, _, _, _, hDivEq, _, hmOk⟩ := h1 rfl
      have hQRo := vkAlgNumAt_to_ro (fperm% hmOk : (VkAlgNumAt tmpPtr q ⋆ _) m1)
      have hRRo := vkAlgNumAt_to_ro (fperm% hmOk : (VkAlgNumAt (tmpPtr + 32#64) r ⋆ _) m1)
      have hQSl := vkAlgNumAt_to_slot_sep (fperm% hmOk : (VkAlgNumAt tmpPtr q ⋆ _) m1)
      have hQRSl := vkAlgNumAt_to_slot_sep (fperm% hQSl : (VkAlgNumAt (tmpPtr + 32#64) r ⋆ _) m1)
      have hmPref1 := vkAlg_prefix4_close (R := VkAlgNumSlot outQPtr ⋆ Eq mR) (fperm% hQRSl)
      rw [vkAlg_bv64_idx32_k _ 1#64 32#64]
      apply vkAlg_wp_load64 hRRo.2.2.2.2.2.1; sym =>
        fsteps_nogrp
        · ftactic =>
          exact hQ 6#64 st1 m1 (Or.inr (Or.inr (Or.inr rfl))) hWf1 hExt1
            (fun h => absurd h (by decide))
            (fun _ => fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hmPref1 : (_ ⋆ Eq mR) m1)))
        ftactic =>
        have hr0 := vkAlg_bv64_eq0_nat hRRo.2.1 (by assumption)
        have hrVal0 : vkAlgLimbsVal (vkAlgNumSlice st1.limbs r) = 0 := by
          simp [vkAlgNumSlice, hr0, vkAlgLimbsVal]
        rw [hrVal0, Nat.add_zero] at hDivEq
        let rneg : Nat := if q.len = 0 then 0 else if a.neg = b.neg then 0 else 1
        let qf : VkAlgNumModel := ⟨q.off, q.len, rneg, 0⟩
        obtain ⟨ma, mb, hu', hdj', ⟨ws, hws, harr⟩, hmb⟩ := sep_iff.mp
          (fperm% hmPref1 : (VkAlgNumSlot outQPtr ⋆ _) m1)
        match ws, hws, harr with
        | [w0, w1, w2, w3], _, harr =>
          rw [vkAlg_array64_four_eq] at harr
          have h0 : ((cell64 outQPtr w0 ⋆ cell64 (outQPtr + 8#64) w1 ⋆
              cell64 (outQPtr + 16#64) w2 ⋆ cell64 (outQPtr + 24#64) w3) ⋆
              (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st1 4 ⋆ Eq mR)) m1 :=
            sep_iff.mpr ⟨ma, mb, hu', hdj', harr, hmb⟩
          obtain ⟨ok0, hm1⟩ := store_cell64 (BitVec.ofNat 64 q.off)
            (fperm% h0 : (cell64 outQPtr w0 ⋆ _) m1)
          obtain ⟨ok1, hm2⟩ := store_cell64 (BitVec.ofNat 64 q.len)
            (fperm% hm1 : (cell64 (outQPtr + 8#64) w1 ⋆ _) _)
          obtain ⟨ok2, hm3⟩ := store_cell64 (BitVec.ofNat 64 rneg)
            (fperm% hm2 : (cell64 (outQPtr + 16#64) w2 ⋆ _) _)
          obtain ⟨ok3, hm4⟩ := store_cell64 0#64 (fperm% hm3 : (cell64 (outQPtr + 24#64) w3 ⋆ _) _)
          have hQRo1 : VkAlgNumRoAt tmpPtr q (storeMem m1 i64 outQPtr (BitVec.ofNat 64 q.off)) := by
            obtain ⟨ma', mb', hu'', hdj'', ⟨ws', hws', harr'⟩, hmb'⟩ := sep_iff.mp
              (fperm% hmOk : (VkAlgNumSlot outQPtr ⋆ _) m1)
            match ws', hws', harr' with
            | [v0, v1, v2, v3], _, harr' =>
              rw [vkAlg_array64_four_eq] at harr'
              obtain ⟨_, h1'⟩ := store_cell64 (BitVec.ofNat 64 q.off) (fperm% (sep_iff.mpr
                ⟨ma', mb', hu'', hdj'', harr', hmb'⟩) : (cell64 outQPtr v0 ⋆ _) m1)
              exact vkAlgNumAt_to_ro (fperm% h1')
          have hQRo2 : VkAlgNumRoAt tmpPtr q (storeMem (storeMem m1 i64 outQPtr
              (BitVec.ofNat 64 q.off)) i64 (outQPtr + 8#64) (BitVec.ofNat 64 q.len)) := by
            obtain ⟨ma', mb', hu'', hdj'', ⟨ws', hws', harr'⟩, hmb'⟩ := sep_iff.mp
              (fperm% hmOk : (VkAlgNumSlot outQPtr ⋆ _) m1)
            match ws', hws', harr' with
            | [v0, v1, v2, v3], _, harr' =>
              rw [vkAlg_array64_four_eq] at harr'
              obtain ⟨_, h1'⟩ := store_cell64 (BitVec.ofNat 64 q.off) (fperm% (sep_iff.mpr
                ⟨ma', mb', hu'', hdj'', harr', hmb'⟩) : (cell64 outQPtr v0 ⋆ _) m1)
              obtain ⟨_, h2'⟩ := store_cell64 (BitVec.ofNat 64 q.len)
                (fperm% h1' : (cell64 (outQPtr + 8#64) v1 ⋆ _) _)
              exact vkAlgNumAt_to_ro (fperm% h2')
          have hARo2 := vkAlgNumRoAt_lift (fperm% hm2 : (_ ⋆ Eq mR) _) hARoR
          have hBRo2 := vkAlgNumRoAt_lift (fperm% hm2 : (_ ⋆ Eq mR) _) hBRoR
          have hValMul : vkAlgNumVal st1.limbs qf * vkAlgNumVal st.limbs b =
              vkAlgNumVal st.limbs a := by
            unfold vkAlgNumVal; dsimp only [qf, rneg]
            by_cases hq0 : q.len = 0
            · have hqV0 : vkAlgLimbsVal (vkAlgNumSlice st1.limbs q) = 0 := by
                simp [vkAlgNumSlice, hq0, vkAlgLimbsVal]
              rw [hqV0, Nat.zero_mul] at hDivEq
              have haV0 : vkAlgLimbsVal (vkAlgNumSlice st.limbs a) = 0 := hDivEq
              simp only [hq0, ↓reduceIte, show (0 = 1) = False by decide, vkAlgNumSlice,
                List.take_zero, vkAlgLimbsVal, Int.ofNat_zero, Int.zero_mul]
              change 0 = if a.neg = 1 then -(vkAlgLimbsVal (vkAlgNumSlice st.limbs a) : Int)
                else (vkAlgLimbsVal (vkAlgNumSlice st.limbs a) : Int)
              rw [haV0]; split <;> rfl
            · simp only [hq0, ↓reduceIte]
              have hqSl : vkAlgNumSlice st1.limbs ⟨q.off, q.len, if a.neg = b.neg then 0 else 1, 0⟩
                  = vkAlgNumSlice st1.limbs q := rfl
              rw [hqSl]; have haN := hInA.2.2.2.1; have hbN := hInB.2.2.2.1
              rcases (by omega : a.neg = 0 ∨ a.neg = 1) with haE | haE <;>
              rcases (by omega : b.neg = 0 ∨ b.neg = 1) with hbE | hbE <;>
                simp [haE, hbE, hDivEq, Int.natCast_mul, Int.neg_mul, Int.mul_neg]
          have hmOut : (VkAlgNumAt outQPtr qf ⋆
              VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st1 4 ⋆ Eq mR)
              (storeMem (storeMem (storeMem (storeMem m1 i64 outQPtr (BitVec.ofNat 64 q.off))
                i64 (outQPtr + 8#64) (BitVec.ofNat 64 q.len))
                i64 (outQPtr + 16#64) (BitVec.ofNat 64 rneg))
                i64 (outQPtr + 24#64) 0#64) := by
            have hmA : (array64 outQPtr (vkAlgNumWords qf) ⋆
                (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st1 4 ⋆ Eq mR))
                (storeMem (storeMem (storeMem (storeMem m1 i64 outQPtr (BitVec.ofNat 64 q.off))
                  i64 (outQPtr + 8#64) (BitVec.ofNat 64 q.len))
                  i64 (outQPtr + 16#64) (BitVec.ofNat 64 rneg))
                  i64 (outQPtr + 24#64) 0#64) := by
              unfold vkAlgNumWords; dsimp only [qf]; rw [vkAlg_array64_four_eq]; exact fperm% hm4
            obtain ⟨mA, mB, hu4, hdj4, hA4, hB4⟩ := sep_iff.mp hmA
            have hmOut0 : (VkAlgNumAt outQPtr qf ⋆
                (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st1 4 ⋆ Eq mR))
                (storeMem (storeMem (storeMem (storeMem m1 i64 outQPtr (BitVec.ofNat 64 q.off))
                  i64 (outQPtr + 8#64) (BitVec.ofNat 64 q.len))
                  i64 (outQPtr + 16#64) (BitVec.ofNat 64 rneg))
                  i64 (outQPtr + 24#64) 0#64) :=
              sep_iff.mpr ⟨mA, mB, hu4, hdj4, ⟨hQRo.1, hQRo.2.1,
                by dsimp [qf, rneg]; split <;> (try split) <;> omega,
                by dsimp [qf]; omega, hA4⟩, hB4⟩
            exact fperm% hmOut0
          clear h0 hm1 hm2 hm3 hm4
          rw [vkAlg_bv64_idx32_0]; apply vkAlg_wp_load64 hQRo.2.2.2.2.1
          sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_store64 ok0; sym => fsteps_nogrp; ftactic =>
          rw [vkAlg_bv64_idx32_0]; apply vkAlg_wp_load64 hQRo1.2.2.2.2.2.1
          sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_store64 ok1; sym => fsteps_nogrp; ftactic =>
          apply wp_join_group (ts := []) (P := fun () mlF =>
            mlF = storeMem (storeMem (storeMem m1 i64 outQPtr (BitVec.ofNat 64 q.off))
              i64 (outQPtr + 8#64) (BitVec.ofNat 64 q.len))
              i64 (outQPtr + 16#64) (BitVec.ofNat 64 rneg))
          · rintro _Js ⟨⟩ mlF rfl
            sym => fsteps_nogrp; ftactic =>
            apply vkAlg_wp_store64_imm ok3
            apply hQ 1#64 st1 _ (Or.inl rfl) hWf1 hExt1 _ (fun h => absurd h (by decide))
            intro _
            exact ⟨qf, ⟨hInQ.1, ⟨hInQ.2.1, hInQ.2.2.1,
              by dsimp [qf, rneg]; split <;> (try split) <;> omega,
              fun h0 => by dsimp [qf, rneg] at h0 ⊢; simp [h0],
              hInQ.2.2.2.2.2.1, hInQ.2.2.2.2.2.2⟩⟩, hValMul,
              fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hmOut : (_ ⋆ Eq mR) _))⟩
          · intro Js hJs; sym => fsteps_nogrp; ftactic =>
            rw [vkAlg_bv64_idx32_0]; apply vkAlg_wp_load64 hQRo2.2.2.2.2.2.1
            sym =>
              fsteps_nogrp
              · ftactic =>
                have hq0 := vkAlg_bv64_eq0_nat hQRo.2.1 (by assumption)
                have hrn0 : BitVec.ofNat 64 rneg = 0#64 := by dsimp [rneg]; simp [hq0]
                apply vkAlg_wp_store64_imm ok2; apply hJs; rw [hrn0]; rfl
              · ftactic =>
                have hqPos := vkAlg_bv64_ne0_pos (by assumption : BitVec.ofNat 64 q.len ≠ 0#64)
                have hXorEq : (BitVec.ofNat 64 a.neg ^^^ BitVec.ofNat 64 b.neg) =
                    BitVec.ofNat 64 rneg := BitVec.eq_of_toNat_eq (by
                  rw [vkAlg_bv64_xor01_toNat hInA.2.2.2.1 hInB.2.2.2.1]
                  dsimp [rneg]; simp only [Nat.ne_of_gt hqPos, ↓reduceIte, BitVec.toNat_ofNat]
                  rw [Nat.mod_eq_of_lt (by split <;> omega)])
                apply vkAlg_wp_load64 hARo2.2.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
                apply vkAlg_wp_load64 hBRo2.2.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
                rw [hXorEq]; apply vkAlg_wp_store64 ok2; apply hJs; rfl

#assert_std3 vkAlg_prefix4_open
#assert_std3 vkAlg_prefix4_close
#assert_std3 vkAlg_wordSlots8_split
#assert_std3 vkAlg_wordSlots8_join
#assert_std3 vkAlg_nat_or_eq_add_mod
#assert_std3 vkAlg_nat_or_eq_add_lt
#assert_std3 vkAlg_pow_base_eq
#assert_std3 vkAlgNumWf_mk
#assert_std3 vkAlg_limb_load_bv
#assert_std3 vkAlg_limb_store_bv
#assert_std3 brep_vkalg_divrem_shl1_wp
#assert_std3 brep_vkalg_divrem_sub_trim_wp
#assert_std3 brep_vkalg_divrem_core_loop_wp
#assert_std3 brep_vkalg_bi_divrem_mag_wp
#assert_std3 brep_vkalg_bi_div_exact_wp

end LeanQbe.T.Examples.BRep.Proofs
