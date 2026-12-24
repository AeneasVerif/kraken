/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Proofs.PolyBoolTotalCoreWp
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
# FrameCalc V2.10 Total Multi-Limb Division WP Proofs (`BRep/Proofs/PolyBoolTotalDivWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100% #assert_std3`) **TOTAL CORRECTNESS** WP proofs for:
1. `brep_pbt_divrem_shl1_wp` (`8b`)
2. `brep_pbt_divrem_sub_trim_wp` (`8c`)
3. `brep_pbt_divrem_core_loop_wp` (`8d`)
4. `brep_pbt_bi_divrem_mag_wp` (`8e`, total: `0 < b.len → hasRoom → rc = 1#64`)
5. `brep_pbt_bi_divexact_wp` (`8f`, total: `exactDiv → hasRoom → rc = 1#64`)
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
open LeanQbe.T.Examples.BRep.Src.PolyBoolTotal
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Reusable Prefix-2/4 Framing, Limb-Bit, & Arena Helpers -/

public theorem pbt_numSlots_split2 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (PbtNumSlots p 2 ⋆ R) m) :
    (PbtNumSlot p ⋆ PbtNumSlot (p + 32#64) ⋆ R) m := by
  simp only [PbtNumSlots, sep_emp] at hm; exact fperm% hm

public theorem pbt_numSlots_join2 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (PbtNumSlot p ⋆ PbtNumSlot (p + 32#64) ⋆ R) m) :
    (PbtNumSlots p 2 ⋆ R) m := by
  simp only [PbtNumSlots, sep_emp]; exact fperm% hm

public theorem pbt_numSlots_split4 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (PbtNumSlots p 4 ⋆ R) m) :
    (PbtNumSlot p ⋆ PbtNumSlot (p + 32#64) ⋆
     PbtNumSlot (p + 64#64) ⋆ PbtNumSlot (p + 96#64) ⋆ R) m := by
  simp only [PbtNumSlots, sep_emp, BitVec.add_assoc] at hm
  change (PbtNumSlot p ⋆ (PbtNumSlot (p + 32#64) ⋆ (PbtNumSlot (p + 64#64) ⋆
    PbtNumSlot (p + 96#64))) ⋆ R) m at hm
  exact fperm% hm

public theorem pbt_numSlots_join4 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (PbtNumSlot p ⋆ PbtNumSlot (p + 32#64) ⋆
           PbtNumSlot (p + 64#64) ⋆ PbtNumSlot (p + 96#64) ⋆ R) m) :
    (PbtNumSlots p 4 ⋆ R) m := by
  simp only [PbtNumSlots, sep_emp, BitVec.add_assoc]
  change (PbtNumSlot p ⋆ (PbtNumSlot (p + 32#64) ⋆ (PbtNumSlot (p + 64#64) ⋆
    PbtNumSlot (p + 96#64))) ⋆ R) m
  exact fperm% hm

public theorem pbt_arenaPrefix2_open {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : PbtArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (PbtArenaPrefixAt arenaPtr limbsPtr tmpPtr st 2 ⋆ R) m) :
    (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆
     PbtNumSlot tmpPtr ⋆ PbtNumSlot (tmpPtr + 32#64) ⋆ R) m := by
  unfold PbtArenaPrefixAt at hm
  have h1 := pbt_numSlots_split2 (fperm% hm : (PbtNumSlots tmpPtr 2 ⋆ _) m)
  exact fperm% h1

public theorem pbt_arenaPrefix2_close {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : PbtArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆
           PbtNumSlot tmpPtr ⋆ PbtNumSlot (tmpPtr + 32#64) ⋆ R) m) :
    (PbtArenaPrefixAt arenaPtr limbsPtr tmpPtr st 2 ⋆ R) m := by
  have h1 := pbt_numSlots_join2
    (fperm% hm : (PbtNumSlot tmpPtr ⋆ PbtNumSlot (tmpPtr + 32#64) ⋆ _) m)
  unfold PbtArenaPrefixAt; exact fperm% h1

public theorem pbt_arenaPrefix4_open {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : PbtArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (PbtArenaPrefixAt arenaPtr limbsPtr tmpPtr st 4 ⋆ R) m) :
    (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆
     PbtNumSlot tmpPtr ⋆ PbtNumSlot (tmpPtr + 32#64) ⋆
     PbtNumSlot (tmpPtr + 64#64) ⋆ PbtNumSlot (tmpPtr + 96#64) ⋆ R) m := by
  unfold PbtArenaPrefixAt at hm
  have h1 := pbt_numSlots_split4 (fperm% hm : (PbtNumSlots tmpPtr 4 ⋆ _) m)
  exact fperm% h1

public theorem pbt_arenaPrefix4_close {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : PbtArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆
           PbtNumSlot tmpPtr ⋆ PbtNumSlot (tmpPtr + 32#64) ⋆
           PbtNumSlot (tmpPtr + 64#64) ⋆ PbtNumSlot (tmpPtr + 96#64) ⋆ R) m) :
    (PbtArenaPrefixAt arenaPtr limbsPtr tmpPtr st 4 ⋆ R) m := by
  have h1 := pbt_numSlots_join4 (fperm% hm :
    (PbtNumSlot tmpPtr ⋆ PbtNumSlot (tmpPtr + 32#64) ⋆
     PbtNumSlot (tmpPtr + 64#64) ⋆ PbtNumSlot (tmpPtr + 96#64) ⋆ _) m)
  unfold PbtArenaPrefixAt; exact fperm% h1

public theorem pbtNumWf_mk {limbs : List Nat} {off len neg : Nat}
    (h1 : off ≤ limbs.length) (h2 : len ≤ limbs.length - off) (h3 : neg ≤ 1)
    (h4 : len = 0 → neg = 0)
    (h5 : ∀ k, k < len → limbs.getD (off + k) 0 < pbtLimbBase)
    (h6 : 0 < len → 0 < limbs.getD (off + len - 1) 0) :
    PbtNumWf limbs ⟨off, len, neg, 0⟩ :=
  ⟨h1, h2, h3, h4, h5, h6⟩

public theorem pbt_pow_base_eq (n : Nat) : pbtLimbBase ^ n = 2 ^ (32 * n) := by
  have h1 : pbtLimbBase = 2 ^ 32 := by unfold pbtLimbBase; decide
  rw [h1, ← Nat.pow_mul]

public theorem pbt_limb_load_bv {limbsPtr offBv k : BitVec 64} {curL : List Nat}
    {R : Mem 64 → Prop} {ml : Mem 64}
    (hIdx : offBv.toNat + k.toNat < curL.length) (hLt64 : offBv.toNat + k.toNat < 2 ^ 64)
    (hm : (PbtU64ArrayAt limbsPtr curL ⋆ R) ml) :
    loadVal ml i64 (limbsPtr + (offBv + k) * (8 : BitVec 64)) =
      some (BitVec.ofNat 64 (curL[offBv.toNat + k.toNat]'hIdx)) := by
  have hAdd : (offBv + k).toNat = offBv.toNat + k.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hLt64]
  rw [bv64_mul8_pbt, hAdd]; exact pbtU64ArrayAt_load hIdx hm

public theorem pbt_limb_store_bv {limbsPtr offBv k : BitVec 64} {curL : List Nat} (v : Nat)
    {R : Mem 64 → Prop} {ml : Mem 64} (hv : v < 2 ^ 64)
    (hIdx : offBv.toNat + k.toNat < curL.length) (hLt64 : offBv.toNat + k.toNat < 2 ^ 64)
    (hm : (PbtU64ArrayAt limbsPtr curL ⋆ R) ml) :
    storeOk ml i64 (limbsPtr + (offBv + k) * (8 : BitVec 64)) ∧
    (PbtU64ArrayAt limbsPtr (curL.set (offBv.toNat + k.toNat) v) ⋆ R)
      (storeMem ml i64 (limbsPtr + (offBv + k) * (8 : BitVec 64)) (BitVec.ofNat 64 v)) := by
  have hAdd : (offBv + k).toNat = offBv.toNat + k.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hLt64]
  obtain ⟨ok, hm'⟩ := pbtU64ArrayAt_store v hv hIdx hm
  have hA : limbsPtr + BitVec.ofNat 64 (8 * (offBv.toNat + k.toNat)) =
      limbsPtr + (offBv + k) * (8 : BitVec 64) := by rw [bv64_mul8_pbt, hAdd]
  rw [← hA]; exact ⟨ok, hm'⟩

public theorem pbt_arenaLimbsAt_store_len {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : PbtArenaState} (newLen : Nat) {R : Mem 64 → Prop} {m : Mem 64}
    (hWf' : ({ st with len := newLen } : PbtArenaState).Wf)
    (hm : (array64 arenaPtr [limbsPtr, BitVec.ofNat 64 st.len, BitVec.ofNat 64 st.cap, tmpPtr] ⋆
           PbtU64ArrayAt limbsPtr st.limbs ⋆ R) m) :
    storeOk m i64 (arenaPtr + 8#64) ∧
    (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr { st with len := newLen } ⋆ R)
      (storeMem m i64 (arenaPtr + 8#64) (BitVec.ofNat 64 newLen)) := by
  obtain ⟨hok, hm'⟩ := store_array64 (BitVec.ofNat 64 newLen) (i := 1) (by simp)
    (fperm% hm : (array64 arenaPtr _ ⋆ _) m)
  refine ⟨by simpa using hok, ?_⟩
  simp only [List.set] at hm'
  have h1 : ((array64 arenaPtr [limbsPtr, BitVec.ofNat 64 newLen, BitVec.ofNat 64 st.cap, tmpPtr] ⋆
      PbtU64ArrayAt limbsPtr st.limbs) ⋆ R)
      (storeMem m i64 (arenaPtr + 8#64) (BitVec.ofNat 64 newLen)) := fperm% hm'
  obtain ⟨m1, m2, hu, hdj, hA, hR⟩ := sep_iff.mp h1
  exact sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨hWf', hA⟩, hR⟩

public theorem pbt_u64ArrayAt_to_ro {base : BitVec 64} {xs : List Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : xs.length < 2 ^ 60)
    (hm : (PbtU64ArrayAt base xs ⋆ R) m) : PbtU64RoArrayAt base xs m := by
  obtain ⟨_, _, _, _, ⟨hbd, _⟩, _⟩ := sep_iff.mp hm
  exact ⟨hlen, fun i hi => ⟨hbd _ (List.getElem_mem hi), pbtU64ArrayAt_load hi hm⟩⟩

private theorem pbt_limbsVal_bit {xs : List Nat} (hb : ∀ w ∈ xs, w < pbtLimbBase)
    {pos : Nat} (hli : pos / 32 < xs.length) :
    (pbtLimbsVal xs / 2 ^ pos) % 2 = (xs[pos / 32]'hli / 2 ^ (pos % 32)) % 2 := by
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
  have hval : pbtLimbsVal xs =
      pbtLimbsVal (xs.take li) +
      2 ^ (32 * li) * (xs[li]'hli + 2 ^ 32 * pbtLimbsVal (xs.drop (li + 1))) := by
    conv => lhs; rw [hsp]
    rw [pbtLimbsVal_append, pbtLimbsVal_snoc, List.length_append, List.length_singleton,
      List.length_take_of_le (Nat.le_of_lt hli), pbt_pow_base_eq, pbt_pow_base_eq]
    have hpow : 2 ^ (32 * (li + 1)) = 2 ^ (32 * li) * 2 ^ 32 := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
    rw [hpow, Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add]
  have htkLt : pbtLimbsVal (xs.take li) < 2 ^ (32 * li) := by
    have h := pbtLimbsVal_lt_pow (xs.take li) fun w hw => hb w (List.mem_of_mem_take hw)
    rwa [List.length_take_of_le (Nat.le_of_lt hli), pbt_pow_base_eq] at h
  have hdiv1 : pbtLimbsVal xs / 2 ^ (32 * li) =
      xs[li]'hli + 2 ^ 32 * pbtLimbsVal (xs.drop (li + 1)) := by
    rw [hval, Nat.add_comm, Nat.mul_add_div (Nat.pow_pos (by omega)),
      Nat.div_eq_of_lt htkLt, Nat.add_zero]
  have hsplit32 : 2 ^ 32 = 2 ^ bi * (2 * 2 ^ (31 - bi)) := by
    have h2 : 2 * 2 ^ (31 - bi) = 2 ^ (32 - bi) := by
      rw [show 32 - bi = (31 - bi) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    rw [h2, ← Nat.pow_add, show bi + (32 - bi) = 32 by omega]
  have hL : (pbtLimbsVal xs / 2 ^ pos) % 2 = (xs[li]'hli / 2 ^ bi) % 2 := by
    rw [hpos, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdiv1, hsplit32, Nat.mul_assoc,
      Nat.add_comm, Nat.mul_add_div (Nat.pow_pos (by omega)), Nat.mul_assoc, Nat.mul_add_mod]
  exact hL

private theorem pbt_limbsVal_slice_bit_zero {xs : List Nat} {qOff alen pos : Nat}
    (hfit : qOff + alen ≤ xs.length) (hli : pos / 32 < alen)
    (hbd : ∀ j, j < alen → xs.getD (qOff + j) 0 < pbtLimbBase)
    (hmod : pbtLimbsVal ((xs.drop qOff).take alen) % 2 ^ (pos + 1) = 0) :
    (xs[qOff + pos / 32]'(by omega) / 2 ^ (pos % 32)) % 2 = 0 := by
  let sl := (xs.drop qOff).take alen
  have hslLen : sl.length = alen := by dsimp [sl]; simp; omega
  have hsb : ∀ w ∈ sl, w < pbtLimbBase := by
    intro w hw; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
    have hj' : j < alen := by rwa [hslLen] at hj
    have h1 := hbd j hj'
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at h1
    simpa [sl] using h1
  have hbit := pbt_limbsVal_bit hsb (by rw [hslLen]; exact hli)
  have hget : sl[pos / 32]'(by rw [hslLen]; exact hli) = xs[qOff + pos / 32]'(by omega) := by
    simp [sl]
  rw [hget] at hbit; rw [← hbit]
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hmod
  rw [hk, Nat.pow_succ, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.pow_pos (by omega))]
  exact Nat.mul_mod_right 2 k

private theorem pbt_bit_or_add {w bi : Nat} (hw : w < 2 ^ 32) (hbi : bi < 32)
    (hzero : (w / 2 ^ bi) % 2 = 0) :
    (BitVec.ofNat 64 w ||| (1#64 <<< BitVec.ofNat 64 bi)) = BitVec.ofNat 64 (w + 2 ^ bi) ∧
    w + 2 ^ bi < pbtLimbBase := by
  have hpowLt : 2 ^ bi < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) hbi
  have hsh : (1#64 <<< BitVec.ofNat 64 bi).toNat = 2 ^ bi := by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, bv64_ofNat_toNat_pbt (by omega)]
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
    have hloOr : lo ||| hi = lo + hi :=
      LeanQbe.T.FC.Wnf.nat_or_eq_add_of_lt_mod hloLt hhiMod1
    rw [hwDecomp, ← hloOr, Nat.or_assoc,
      LeanQbe.T.FC.Wnf.nat_or_eq_add_of_mod_lt hhiMod2 h2pow,
      LeanQbe.T.FC.Wnf.nat_or_eq_add_of_lt_mod hloLt h1Or]; omega
  refine ⟨BitVec.eq_of_toNat_eq ?_, by unfold pbtLimbBase; exact haddLt⟩
  rw [BitVec.toNat_or, bv64_ofNat_toNat_pbt (by omega), hsh,
    bv64_ofNat_toNat_pbt (by omega), horEq]

private theorem pbt_bv64_shl1_or_bit {w bit : Nat} (hw : w < pbtLimbBase) (hbit : bit ≤ 1) :
    let v := 2 * w + bit
    ((BitVec.ofNat 64 w <<< 1#64) ||| BitVec.ofNat 64 bit) = BitVec.ofNat 64 v ∧
    (((BitVec.ofNat 64 w <<< 1#64) ||| BitVec.ofNat 64 bit) &&& 0xFFFFFFFF#64) =
      BitVec.ofNat 64 (v % pbtLimbBase) ∧
    (((BitVec.ofNat 64 w <<< 1#64) ||| BitVec.ofNat 64 bit) >>> 32#64).toNat =
      v / pbtLimbBase ∧ v / pbtLimbBase ≤ 1 := by
  have hw64 : w < 2 ^ 64 := by unfold pbtLimbBase at hw; omega
  have hsh : (BitVec.ofNat 64 w <<< 1#64).toNat = 2 * w := by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, bv64_ofNat_toNat_pbt hw64,
      show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
      Nat.mod_eq_of_lt (by unfold pbtLimbBase at hw; omega)]
  have hor : (2 * w) ||| bit = 2 * w + bit :=
    LeanQbe.T.FC.Wnf.nat_or_eq_add_of_mod_lt (k := 1) (by omega) (by omega)
  have hEq : ((BitVec.ofNat 64 w <<< 1#64) ||| BitVec.ofNat 64 bit) =
      BitVec.ofNat 64 (2 * w + bit) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_or, hsh, bv64_ofNat_toNat_pbt (by omega),
      bv64_ofNat_toNat_pbt (by unfold pbtLimbBase at hw; omega), hor]
  refine ⟨hEq, ?_, ?_, by unfold pbtLimbBase at hw ⊢; omega⟩
  · rw [hEq]; apply BitVec.eq_of_toNat_eq
    rw [bv64_mask32_toNat, bv64_ofNat_toNat_pbt (by unfold pbtLimbBase at hw; omega),
      bv64_ofNat_toNat_pbt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
  · rw [hEq, bv64_shr32_toNat, bv64_ofNat_toNat_pbt (by unfold pbtLimbBase at hw; omega)]

private theorem pbt_divrem_slice_eq_of_pref {xs ys : List Nat} {off len : Nat}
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

private theorem pbt_divrem_shift_zero_top {sL pL : List Nat} {off rl oldR bitN : Nat}
    (hSLen : sL.length = pL.length) (hFit : off + rl ≤ sL.length)
    (hTopP : 0 < rl → 0 < pL.getD (off + rl - 1) 0)
    (hBdP : ∀ k, k < rl → pL.getD (off + k) 0 < pbtLimbBase)
    (hBdS : ∀ j, j < rl → sL.getD (off + j) 0 < pbtLimbBase)
    (hOld : oldR = pbtLimbsVal ((pL.drop off).take rl))
    (hValS : pbtLimbsVal ((sL.drop off).take rl) = 2 * oldR + bitN) :
    0 < rl → 0 < sL.getD (off + rl - 1) 0 := by
  intro hRlPos
  have hRWfP : PbtNumWf pL ⟨off, rl, 0, 0⟩ :=
    pbtNumWf_mk (by omega) (by omega) (by omega) (fun _ => rfl) hBdP hTopP
  have hGePow : pbtLimbBase ^ (rl - 1) ≤ pbtLimbsVal ((sL.drop off).take rl) := by
    rw [hValS]; have hge := pbtLimbsVal_ge_pow_of_wf hRWfP (by dsimp; exact hRlPos)
    change pbtLimbBase ^ (rl - 1) ≤ pbtLimbsVal ((pL.drop off).take rl) at hge; omega
  have hSlLen : ((sL.drop off).take rl).length = rl := by simp; omega
  have hp := pbtLimbsVal_top_pos_of_ge_pow (xs := (sL.drop off).take rl)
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

private theorem pbt_divrem_sub_borrow_zero {dL : List Nat} {off rl r1Val vb br : Nat}
    (hFit : off + rl ≤ dL.length) (hBr01 : br ≤ 1)
    (hBdD : ∀ j, j < rl → dL.getD (off + j) 0 < pbtLimbBase)
    (hSum : pbtLimbsVal ((dL.drop off).take rl) + vb = r1Val + pbtLimbBase ^ rl * br)
    (hGe : vb ≤ r1Val) :
    pbtLimbsVal ((dL.drop off).take rl) = r1Val - vb := by
  have hLt : pbtLimbsVal ((dL.drop off).take rl) < pbtLimbBase ^ rl := by
    have h := pbtLimbsVal_lt_pow ((dL.drop off).take rl) fun w hw => by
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

private theorem pbt_divrem_len_le_b {xs ys : List Nat} {off rl : Nat} {b : PbtNumModel}
    (hWfB : PbtNumWf ys b) (hWf : PbtNumWf xs ⟨off, rl, 0, 0⟩)
    (hLt : pbtLimbsVal ((xs.drop off).take rl) < pbtLimbsVal (pbtNumSlice ys b)) :
    rl ≤ b.len := by
  refine Classical.byContradiction fun hgt => ?_
  have hge := pbtLimbsVal_ge_pow_of_wf hWf (by dsimp; omega)
  have hvbLt := pbtLimbsVal_lt_pow (pbtNumSlice ys b) (pbt_slice_all_lt_base hWfB)
  rw [pbtNumSlice_length hWfB.1 hWfB.2.1] at hvbLt
  have hpowLe : pbtLimbBase ^ b.len ≤ pbtLimbBase ^ (rl - 1) :=
    Nat.pow_le_pow_right (by unfold pbtLimbBase; omega) (by omega)
  change pbtLimbBase ^ (rl - 1) ≤ pbtLimbsVal ((xs.drop off).take rl) at hge
  omega

private theorem pbt_divrem_blen_le_rl1 {ys r1L : List Nat} {b : PbtNumModel} {off rl1 : Nat}
    (hWfB : PbtNumWf ys b) (hbPos : 0 < b.len) (hWfR1 : PbtNumWf r1L ⟨off, rl1, 0, 0⟩)
    (hGe : pbtLimbsVal (pbtNumSlice ys b) ≤ pbtLimbsVal (pbtNumSlice r1L ⟨off, rl1, 0, 0⟩)) :
    b.len ≤ rl1 := by
  refine Classical.byContradiction fun hlt => ?_
  have hTopB : 0 < (pbtNumSlice ys b).getD ((pbtNumSlice ys b).length - 1) 0 := by
    rw [pbtNumSlice_length hWfB.1 hWfB.2.1, pbtNumSlice_getD hWfB.1 hWfB.2.1 (by omega)]
    have ht := hWfB.2.2.2.2.2 hbPos; rwa [show b.off + (b.len - 1) = b.off + b.len - 1 by omega]
  have hltV := pbtLimbsVal_lt_of_len_lt (pbt_slice_all_lt_base hWfR1) hTopB
    (by rw [pbtNumSlice_length hWfR1.1 hWfR1.2.1, pbtNumSlice_length hWfB.1 hWfB.2.1]; dsimp; omega)
  omega

private theorem pbt_divrem_div_step_nosub {va vb qVal oldR p' bitN : Nat}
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

private theorem pbt_divrem_div_step_sub {va vb qVal oldR p' bitN : Nat}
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

private theorem nat_div_mod_unique {a b q r : Nat} (h : q * b + r = a) (hr : r < b) :
    q = a / b ∧ r = a % b := by
  have hb : 0 < b := by omega
  have h1 : a / b = q := by
    rw [← h, Nat.mul_comm q b, Nat.mul_add_div hb, Nat.div_eq_of_lt hr, Nat.add_zero]
  have h2 : a % b = r := by
    rw [← h, Nat.mul_comm q b, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  exact ⟨h1.symm, h2.symm⟩

private theorem pbt_set_outside_preserve {xs ys : List Nat} {lo hi idx v : Nat}
    (hLen : xs.length = ys.length) (_hIdx : idx < xs.length) (hIn : lo ≤ idx ∧ idx < hi)
    (hPres : ∀ i, i < ys.length → (i < lo ∨ hi ≤ i) → xs.getD i 0 = ys.getD i 0) :
    ∀ i, i < ys.length → (i < lo ∨ hi ≤ i) → (xs.set idx v).getD i 0 = ys.getD i 0 := by
  intro i hiLt hOut
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hLen]; exact hiLt),
    Option.getD_some, List.getElem_set_ne (by omega)]
  have := hPres i hiLt hOut
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at this

private def PbtDivHide (P : Prop) : Prop := P
private theorem pbt_div_hide {P : Prop} (h : P) : PbtDivHide P := h
private theorem pbt_div_unhide {P : Prop} (h : PbtDivHide P) : P := h

/-! ## 2. `brep_pbt_divrem_shl1_wp` (`8b`) & `brep_pbt_divrem_sub_trim_wp` (`8c`) -/

public theorem brep_pbt_divrem_shl1_wp (Γ : Env) :
    ∀ xs m Q X, brepPbtDivremShl1Spec xs m Q X →
      Func.wp Γ brep_pbt_divrem_shl1.body xs m Q X := by
  dsimp [brep_pbt_divrem_shl1]
  rintro ⟨limbsPtr, rOffBv, rlenBv, bitBv, ⟨⟩⟩ m Q X
    ⟨limbs, R, hLenMax, hBit01, hFit, hBd0, hTop0, hm0, hQ⟩
  have hMaxV : pbtMaxCount = 0x0FFFFFFF := rfl
  unfold Func.wp brep_pbt_divrem_shl1_body
  floop_inv
    (inv := fun (carry, k, ()) mlK => k.toNat ≤ rlenBv.toNat ∧ carry.toNat ≤ 1 ∧
      ∃ sL : List Nat, sL.length = limbs.length ∧
        (∀ i, i < limbs.length → (i < rOffBv.toNat ∨ rOffBv.toNat + k.toNat ≤ i) →
          sL.getD i 0 = limbs.getD i 0) ∧
        (∀ j, j < k.toNat → sL.getD (rOffBv.toNat + j) 0 < pbtLimbBase) ∧
        pbtLimbsVal ((sL.drop rOffBv.toNat).take k.toNat) +
          pbtLimbBase ^ k.toNat * carry.toNat =
          2 * pbtLimbsVal ((limbs.drop rOffBv.toNat).take k.toNat) + bitBv.toNat ∧
        (PbtU64ArrayAt limbsPtr sL ⋆ R) mlK)
    (μ := fun (_, k, ()) => rlenBv.toNat - k.toNat)
  · fjump; exact ⟨Nat.zero_le _, hBit01, limbs, rfl, fun _ _ _ => rfl,
      fun _ hj => by simp at hj, by simp [pbtLimbsVal], hm0⟩
  · rename_i mlK ihK hkLe hCr01 sL hSLen hOutS hBdS hValS hSM
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hkLt : k.toNat < rlenBv.toNat := by omega
        have hk1Nat := bv64_add1_toNat_pbt (x := k) (by omega)
        have hRIdx : rOffBv.toNat + k.toNat < sL.length := by omega
        have hLdR := pbt_limb_load_bv (offBv := rOffBv) (k := k) hRIdx (by omega) hSM
        have hRGet : sL[rOffBv.toNat + k.toNat]'hRIdx = limbs.getD (rOffBv.toNat + k.toNat) 0 := by
          have h1 := hOutS (rOffBv.toNat + k.toNat) (by omega) (Or.inr (Nat.le_refl _))
          rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hRIdx, Option.getD_some] at h1
        have hRLtB : sL[rOffBv.toNat + k.toNat]'hRIdx < pbtLimbBase := by
          rw [hRGet]; exact hBd0 k.toNat hkLt
        let wN := sL[rOffBv.toNat + k.toNat]'hRIdx
        have hCrEq : carry = BitVec.ofNat 64 carry.toNat :=
          BitVec.eq_of_toNat_eq (by rw [bv64_ofNat_toNat_pbt (by omega)])
        obtain ⟨_, hLoBv, hCrBv, hCr01'⟩ := pbt_bv64_shl1_or_bit hRLtB hCr01
        let vN := 2 * wN + carry.toNat; let loW := vN % pbtLimbBase; let crN := vN / pbtLimbBase
        obtain ⟨okSt, hmSt⟩ := pbt_limb_store_bv (offBv := rOffBv) (k := k) loW
          (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)) hRIdx (by omega) hSM
        apply wp_load64_pbt hLdR; sym => fsteps_nogrp; ftactic =>
        change wp _ _ _ (Expr.store (t := i64)
          (Arg.var (((BitVec.ofNat 64 wN <<< 1#64) ||| carry) &&& 0xFFFFFFFF#64)) _ _) mlK
        rw [hCrEq, hLoBv]; apply wp_store64_pbt okSt; sym =>
          fsteps_nogrp
          · ftactic => have : (k + 1).toNat = k.toNat + 1 := hk1Nat; omega
          · ftactic =>
            have hk1' : (k + 1).toNat = k.toNat + 1 := hk1Nat; rw [hk1']
            have hCrBv' : (((BitVec.ofNat 64 sL[rOffBv.toNat + k.toNat] <<< 1) |||
                BitVec.ofNat 64 carry.toNat) >>> 32).toNat = crN := hCrBv
            rw [hCrBv']
            refine ⟨by omega, hCr01', sL.set (rOffBv.toNat + k.toNat) loW, by simp [hSLen],
              pbt_set_outside_preserve hSLen hRIdx ⟨by omega, by omega⟩
                (fun i hi hO => hOutS i hi (hO.elim Or.inl (fun h => Or.inr (by omega)))),
              pbt_set_out_bd hRIdx (Nat.mod_lt _ (by decide)) hBdS, ?_, hmSt⟩
            rw [pbtLimbsVal_drop_take_set_hi hRIdx]
            have hPStep : pbtLimbsVal ((limbs.drop rOffBv.toNat).take (k.toNat + 1)) =
                pbtLimbsVal ((limbs.drop rOffBv.toNat).take k.toNat) +
                  pbtLimbBase ^ k.toNat * wN := by
              rw [pbtLimbsVal_take_succ (by simp; omega)]; congr 2
              simp only [List.getElem_drop]; dsimp [wN]; rw [hRGet,
                List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
            have hdm : loW + pbtLimbBase * crN = vN := by
              dsimp [loW, crN]; rw [Nat.add_comm]; exact Nat.div_add_mod vN pbtLimbBase
            have hmul : pbtLimbBase ^ k.toNat * loW + pbtLimbBase ^ (k.toNat + 1) * crN =
                pbtLimbBase ^ k.toNat * vN := by
              rw [Nat.pow_succ, Nat.mul_assoc, ← Nat.mul_add, hdm]
            have hvEq : pbtLimbBase ^ k.toNat * vN =
                2 * (pbtLimbBase ^ k.toNat * wN) + pbtLimbBase ^ k.toNat * carry.toNat := by
              dsimp [vN]; rw [Nat.mul_add]; congr 1
              rw [← Nat.mul_assoc, Nat.mul_comm (pbtLimbBase ^ k.toNat) 2, Nat.mul_assoc]
            rw [hPStep, Nat.mul_add]; omega
      · ftactic =>
        have hkEq : k.toNat = rlenBv.toNat := by omega
        rw [hkEq] at hValS hBdS hOutS
        apply wp_join_group (ts := [i64]) (P := fun (rl', ()) ml' =>
          ∃ (rlN : Nat) (sL' : List Nat), rl' = BitVec.ofNat 64 rlN ∧
            sL'.length = limbs.length ∧ rlN ≤ rlenBv.toNat + 1 ∧
            (∀ i, i < limbs.length → (i < rOffBv.toNat ∨ rOffBv.toNat + rlN ≤ i) →
              sL'.getD i 0 = limbs.getD i 0) ∧
            (∀ j, j < rlN → sL'.getD (rOffBv.toNat + j) 0 < pbtLimbBase) ∧
            (0 < rlN → 0 < sL'.getD (rOffBv.toNat + rlN - 1) 0) ∧
            pbtLimbsVal ((sL'.drop rOffBv.toNat).take rlN) =
              2 * pbtLimbsVal ((limbs.drop rOffBv.toNat).take rlenBv.toNat) + bitBv.toNat ∧
            (PbtU64ArrayAt limbsPtr sL' ⋆ R) ml')
        · rintro _Jr ⟨rl', ⟨⟩⟩ ml' ⟨rlN, sL', rfl, hL, hR, hP, hB, hT, hV, hM⟩
          exact hQ rlN sL' ml' hL hR hP hB hT hV hM
        · intro Jr hJr; sym =>
            fsteps_nogrp
            · ftactic =>
              have hCr1 : carry.toNat = 1 := Classical.byContradiction fun h =>
                (by assumption : carry ≠ 0#64)
                  (BitVec.eq_of_toNat_eq (by change carry.toNat = 0; omega))
              have hCrEq : carry = BitVec.ofNat 64 1 := BitVec.eq_of_toNat_eq (by rw [hCr1]; rfl)
              have hTopIdx : rOffBv.toNat + rlenBv.toNat < sL.length := by omega
              have hRl1Nat := bv64_add1_toNat_pbt (x := rlenBv) (by omega)
              obtain ⟨okSt, hmSt⟩ := pbt_limb_store_bv (offBv := rOffBv) (k := rlenBv) 1
                (by decide) hTopIdx (by omega) hSM
              change wp _ _ _ (Expr.store (t := i64) (Arg.var carry) _ _) mlK
              rw [hCrEq]; apply wp_store64_pbt okSt; sym => fsteps_nogrp; ftactic =>
              refine ⟨rlenBv.toNat + 1, sL.set (rOffBv.toNat + rlenBv.toNat) 1,
                BitVec.eq_of_toNat_eq (by
                  have h1 : (rlenBv + 1).toNat = rlenBv.toNat + 1 := hRl1Nat
                  rw [h1, bv64_ofNat_toNat_pbt (by omega)]),
                by simp [hSLen], by omega,
                pbt_set_outside_preserve hSLen hTopIdx ⟨by omega, by omega⟩
                  (fun i hi hO => hOutS i hi (hO.elim Or.inl (fun h => Or.inr (by omega)))),
                pbt_set_out_bd hTopIdx (by unfold pbtLimbBase; omega) hBdS,
                fun _ => by
                  rw [show rOffBv.toNat + (rlenBv.toNat + 1) - 1 = rOffBv.toNat + rlenBv.toNat
                    by omega, List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem (by simp [hSLen]; omega),
                    Option.getD_some, List.getElem_set_self]; omega,
                by rw [pbtLimbsVal_drop_take_set_hi hTopIdx, ← hValS, hCr1, Nat.mul_one], hmSt⟩
            · ftactic =>
              have hCr0 : carry.toNat = 0 := congrArg BitVec.toNat (by assumption : carry = 0#64)
              rw [hCr0, Nat.mul_zero, Nat.add_zero] at hValS
              exact ⟨rlenBv.toNat, sL, BitVec.eq_of_toNat_eq (bv64_ofNat_toNat_pbt (by omega)).symm,
                hSLen, by omega, hOutS, hBdS,
                pbt_divrem_shift_zero_top hSLen (by omega) hTop0 hBd0 hBdS rfl hValS, hValS, hSM⟩

public theorem brep_pbt_divrem_sub_trim_wp (Γ : Env) :
    ∀ xs m Q X, brepPbtDivremSubTrimSpec xs m Q X →
      Func.wp Γ brep_pbt_divrem_sub_trim.body xs m Q X := by
  dsimp [brep_pbt_divrem_sub_trim]
  rintro ⟨limbsPtr, rOffBv, rlenBv, bOffBv, blenBv, ⟨⟩⟩ m Q X
    ⟨limbs, R, hLenMax, hBLeR, hFit, hBLenLe, hRBd, hBBd, hGe, hm0, hQ⟩
  have hMaxV : pbtMaxCount = 0x0FFFFFFF := rfl
  have hBaseV : pbtLimbBase = 0x100000000 := rfl
  let bNum : PbtNumModel := ⟨bOffBv.toNat, blenBv.toNat, 0, 0⟩
  unfold Func.wp brep_pbt_divrem_sub_trim_body
  floop_inv
    (inv := fun (borrow, s, ()) mlS => s.toNat ≤ rlenBv.toNat ∧ borrow.toNat ≤ 1 ∧
      ∃ dL : List Nat, dL.length = limbs.length ∧
        (∀ i, i < limbs.length → (i < rOffBv.toNat ∨ rOffBv.toNat + s.toNat ≤ i) →
          dL.getD i 0 = limbs.getD i 0) ∧
        (∀ j, j < s.toNat → dL.getD (rOffBv.toNat + j) 0 < pbtLimbBase) ∧
        pbtLimbsVal ((dL.drop rOffBv.toNat).take s.toNat) +
          pbtLimbsVal ((pbtNumSlice limbs bNum).take s.toNat) =
          pbtLimbsVal ((limbs.drop rOffBv.toNat).take s.toNat) +
          pbtLimbBase ^ s.toNat * borrow.toNat ∧
        (PbtU64ArrayAt limbsPtr dL ⋆ R) mlS)
    (μ := fun (_, s, ()) => rlenBv.toNat - s.toNat)
  · fjump; exact ⟨Nat.zero_le _, by decide, limbs, rfl, fun _ _ _ => rfl,
      fun _ hj => by simp at hj, by simp [pbtLimbsVal], hm0⟩
  · rename_i mlS ihS hsLe hBr01 dL hDLen hOutD hBdD hSumD hDM
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hsLt : s.toNat < rlenBv.toNat := by omega
        have hs1Nat := bv64_add1_toNat_pbt (x := s) (by omega)
        have hDIdx : rOffBv.toNat + s.toNat < dL.length := by omega
        have hLdLa := pbt_limb_load_bv (offBv := rOffBv) (k := s) hDIdx (by omega) hDM
        have hLaGet : dL[rOffBv.toNat + s.toNat]'hDIdx = limbs.getD (rOffBv.toNat + s.toNat) 0 := by
          have h1 := hOutD (rOffBv.toNat + s.toNat) (by omega) (Or.inr (Nat.le_refl _))
          rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hDIdx, Option.getD_some] at h1
        have hLaLtB : dL[rOffBv.toNat + s.toNat]'hDIdx < pbtLimbBase := by
          rw [hLaGet]; exact hRBd s.toNat hsLt
        apply wp_load64_pbt hLdLa; sym => fsteps_nogrp; ftactic =>
        apply wp_join_group (ts := [i64]) (P := fun (lbBv, ()) ml' => ml' = mlS ∧ lbBv =
          BitVec.ofNat 64 (if s.toNat < blenBv.toNat then limbs.getD (bOffBv.toNat + s.toNat) 0
            else 0))
        · rintro _Jlb ⟨lbBv, ⟨⟩⟩ ml' ⟨hEqMl, rfl⟩; subst hEqMl
          let laN := dL[rOffBv.toNat + s.toNat]'hDIdx
          let lbN := if s.toNat < blenBv.toNat then limbs.getD (bOffBv.toNat + s.toNat) 0 else 0
          have hLbLtB : lbN < pbtLimbBase := by
            dsimp [lbN]; split
            · rename_i h; exact hBBd s.toNat h
            · unfold pbtLimbBase; omega
          have hNeedAdd : (BitVec.ofNat 64 lbN + borrow).toNat = lbN + borrow.toNat := by
            rw [BitVec.toNat_add, bv64_ofNat_toNat_pbt (by omega), Nat.mod_eq_of_lt (by omega)]
          have hLa64 := bv64_ofNat_toNat_pbt (n := laN) (by omega)
          have hR1Step : pbtLimbsVal ((limbs.drop rOffBv.toNat).take (s.toNat + 1)) =
              pbtLimbsVal ((limbs.drop rOffBv.toNat).take s.toNat) +
                pbtLimbBase ^ s.toNat * laN := by
            rw [pbtLimbsVal_take_succ (by simp; omega)]; congr 2
            simp only [List.getElem_drop]; dsimp [laN]; rw [hLaGet,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          have hBStep : pbtLimbsVal ((pbtNumSlice limbs bNum).take (s.toNat + 1)) =
              pbtLimbsVal ((pbtNumSlice limbs bNum).take s.toNat) +
                pbtLimbBase ^ s.toNat * lbN := by
            have hLenB : (pbtNumSlice limbs bNum).length = blenBv.toNat :=
              pbtNumSlice_length (by dsimp [bNum]; omega) (by dsimp [bNum]; omega)
            by_cases hsb : s.toNat < blenBv.toNat
            · rw [pbtLimbsVal_take_succ (by rw [hLenB]; exact hsb)]
              congr 2; dsimp [lbN]; simp only [hsb, ↓reduceIte]
              have h1 := pbtNumSlice_getD (limbs := limbs) (n := bNum)
                (by dsimp [bNum]; omega) (by dsimp [bNum]; omega) hsb
              rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hLenB]; exact hsb),
                Option.getD_some] at h1
            · rw [pbtLimbsVal_take_ge (by rw [hLenB]; omega),
                pbtLimbsVal_take_ge (by rw [hLenB]; omega)]
              dsimp [lbN]; simp only [hsb, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
          sym => fsteps_nogrp; ftactic =>
          apply wp_join_group (ts := [i64]) (P := fun (br', ()) ml2 => br'.toNat ≤ 1 ∧
            ∃ dL' : List Nat, dL'.length = limbs.length ∧
              (∀ i, i < limbs.length → (i < rOffBv.toNat ∨ rOffBv.toNat + (s.toNat + 1) ≤ i) →
                dL'.getD i 0 = limbs.getD i 0) ∧
              (∀ j, j < s.toNat + 1 → dL'.getD (rOffBv.toNat + j) 0 < pbtLimbBase) ∧
              pbtLimbsVal ((dL'.drop rOffBv.toNat).take (s.toNat + 1)) +
                pbtLimbsVal ((pbtNumSlice limbs bNum).take (s.toNat + 1)) =
                pbtLimbsVal ((limbs.drop rOffBv.toNat).take (s.toNat + 1)) +
                pbtLimbBase ^ (s.toNat + 1) * br'.toNat ∧
              (PbtU64ArrayAt limbsPtr dL' ⋆ R) ml2)
          · rintro _Jbr ⟨br', ⟨⟩⟩ ml2 ⟨hBr01', dL', hDL', hPr', hBd', hSm', hM'⟩
            sym =>
              fsteps_nogrp
              · ftactic => have : (s + 1).toNat = s.toNat + 1 := hs1Nat; omega
              · ftactic =>
                have hs1' : (s + 1).toNat = s.toNat + 1 := hs1Nat; rw [hs1']
                exact ⟨by omega, hBr01', dL', hDL', hPr', hBd', hSm', hM'⟩
          · intro Jbr hJbr; sym =>
              fsteps_nogrp
              · ftactic =>
                have hGeS : lbN + borrow.toNat ≤ laN := by
                  have h1 : laN < 2 ^ 64 := by unfold pbtLimbBase at hLaLtB; omega
                  have h2 : lbN < 2 ^ 64 := by unfold pbtLimbBase at hLbLtB; omega
                  dsimp only [laN, lbN] at h1 h2 hLa64 hNeedAdd ⊢; omega
                let dVal := laN - (lbN + borrow.toNat)
                have hDBv : BitVec.ofNat 64 laN - (BitVec.ofNat 64 lbN + borrow) =
                    BitVec.ofNat 64 dVal := BitVec.eq_of_toNat_eq (by
                  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hLa64, hNeedAdd]; exact hGeS),
                    hLa64, hNeedAdd, bv64_ofNat_toNat_pbt (by dsimp [dVal]; omega)])
                obtain ⟨okSt, hmSt⟩ := pbt_limb_store_bv (offBv := rOffBv) (k := s) dVal
                  (by dsimp [dVal]; omega) hDIdx (by omega) hDM
                rw [hDBv]; apply wp_store64_pbt okSt
                sym => fsteps_nogrp; ftactic =>
                refine ⟨dL.set (rOffBv.toNat + s.toNat) dVal, by simp [hDLen],
                  pbt_set_outside_preserve hDLen hDIdx ⟨by omega, by omega⟩
                    (fun i hi hO => hOutD i hi (hO.elim Or.inl (fun h => Or.inr (by omega)))),
                  pbt_set_out_bd hDIdx (by dsimp [dVal]; omega) hBdD, ?_, hmSt⟩
                rw [pbtLimbsVal_drop_take_set_hi hDIdx, hR1Step, hBStep]
                have h1 : pbtLimbBase ^ s.toNat * dVal + pbtLimbBase ^ s.toNat * lbN +
                    pbtLimbBase ^ s.toNat * borrow.toNat = pbtLimbBase ^ s.toNat * laN := by
                  rw [← Nat.mul_add, ← Nat.mul_add]; congr 1; dsimp [dVal, laN, lbN]; omega
                have h0Bv : (0 : BitVec 64).toNat = 0 := rfl
                rw [h0Bv, Nat.mul_zero, Nat.add_zero]; omega
              · ftactic =>
                have hLtS : laN < lbN + borrow.toNat := by
                  have h1 : laN < 2 ^ 64 := by unfold pbtLimbBase at hLaLtB; omega
                  have h2 : lbN < 2 ^ 64 := by unfold pbtLimbBase at hLbLtB; omega
                  dsimp only [laN, lbN] at h1 h2 hLa64 hNeedAdd ⊢; omega
                let dVal := laN + pbtLimbBase - (lbN + borrow.toNat)
                have hDBv : BitVec.ofNat 64 laN + 0x100000000#64 - (BitVec.ofNat 64 lbN + borrow) =
                    BitVec.ofNat 64 dVal := BitVec.eq_of_toNat_eq (by
                  have hA1 : (BitVec.ofNat 64 laN + 0x100000000#64).toNat =
                      laN + pbtLimbBase := by
                    rw [BitVec.toNat_add, hLa64, show (0x100000000#64 : BitVec 64).toNat =
                      pbtLimbBase from rfl, Nat.mod_eq_of_lt (by omega)]
                  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hA1, hNeedAdd]; omega),
                    hA1, hNeedAdd, bv64_ofNat_toNat_pbt (by dsimp [dVal]; omega)])
                obtain ⟨okSt, hmSt⟩ := pbt_limb_store_bv (offBv := rOffBv) (k := s) dVal
                  (by dsimp [dVal]; omega) hDIdx (by omega) hDM
                change wp _ _ _ (Expr.store (t := i64)
                  (Arg.var (BitVec.ofNat 64 laN + 0x100000000#64 -
                    (BitVec.ofNat 64 lbN + borrow))) _ _) ml'
                rw [hDBv]; apply wp_store64_pbt okSt; sym => fsteps_nogrp; ftactic =>
                refine ⟨dL.set (rOffBv.toNat + s.toNat) dVal, by simp [hDLen],
                  pbt_set_outside_preserve hDLen hDIdx ⟨by omega, by omega⟩
                    (fun i hi hO => hOutD i hi (hO.elim Or.inl (fun h => Or.inr (by omega)))),
                  pbt_set_out_bd hDIdx (by dsimp [dVal]; omega) hBdD, ?_, hmSt⟩
                rw [pbtLimbsVal_drop_take_set_hi hDIdx, hR1Step, hBStep]
                have h1 : pbtLimbBase ^ s.toNat * dVal + pbtLimbBase ^ s.toNat * lbN +
                    pbtLimbBase ^ s.toNat * borrow.toNat =
                    pbtLimbBase ^ s.toNat * laN + pbtLimbBase ^ (s.toNat + 1) := by
                  rw [Nat.pow_succ, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]
                  congr 1; dsimp [dVal, laN, lbN]; omega
                have h1Bv : (1 : BitVec 64).toNat = 1 := rfl
                rw [h1Bv, Nat.mul_one]; omega
        · intro Jlb hJlb; sym =>
            fsteps_nogrp
            · ftactic =>
              have hsl : s.toNat < blenBv.toNat := by omega
              have hBIdx : bOffBv.toNat + s.toNat < dL.length := by omega
              have hLdB := pbt_limb_load_bv (offBv := bOffBv) (k := s) hBIdx (by omega) hDM
              have hBGet : dL[bOffBv.toNat + s.toNat]'hBIdx =
                  limbs.getD (bOffBv.toNat + s.toNat) 0 := by
                have h1 := hOutD (bOffBv.toNat + s.toNat) (by omega) (Or.inl (by omega))
                rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hBIdx,
                  Option.getD_some] at h1
              apply wp_load64_pbt hLdB; sym => fsteps_nogrp; ftactic =>
              exact ⟨rfl, by simp [hsl, hBGet]⟩
            · ftactic =>
              have hsl : ¬ s.toNat < blenBv.toNat := by omega
              exact ⟨rfl, by simp [hsl]⟩
      · ftactic =>
        have hsEq : s.toNat = rlenBv.toNat := by omega
        rw [hsEq] at hSumD hBdD hOutD
        rw [pbtLimbsVal_take_ge (xs := pbtNumSlice limbs bNum)
          (by rw [pbtNumSlice_length (by dsimp [bNum]; omega) (by dsimp [bNum]; omega)]
              exact hBLenLe)] at hSumD
        have hDiff := pbt_divrem_sub_borrow_zero (by omega) hBr01 hBdD hSumD hGe
        floop_inv
          (inv := fun (rl2, ()) mlT => mlT = mlS ∧ rl2.toNat ≤ rlenBv.toNat ∧
            pbtLimbsVal ((dL.drop rOffBv.toNat).take rl2.toNat) =
              pbtLimbsVal ((limbs.drop rOffBv.toNat).take rlenBv.toNat) -
                pbtLimbsVal ((limbs.drop bOffBv.toNat).take blenBv.toNat))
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
                rw [bv64_mul8_pbt, hAddr]; exact pbtU64ArrayAt_load hTopIdx hDM
              have hTopLt64 : dL[rOffBv.toNat + (rl2.toNat - 1)]'hTopIdx < 2 ^ 64 := by
                have := hBdD (rl2.toNat - 1) (by omega)
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hTopIdx,
                  Option.getD_some] at this; omega
              apply wp_load64_pbt hLdTop; sym =>
                fsteps_nogrp
                · ftactic =>
                  have hSub : (rl2 - 1).toNat = rl2.toNat - 1 := bv64_sub1_toNat_pbt hRl2Pos
                  omega
                · ftactic =>
                  have hSub : (rl2 - 1).toNat = rl2.toNat - 1 := bv64_sub1_toNat_pbt hRl2Pos
                  have hTop0 := bv64_eq0_nat hTopLt64 (by assumption)
                  refine ⟨rfl, by omega, ?_⟩; rw [hSub]
                  have htr := pbtLimbsVal_trim_zero (xs := dL.drop rOffBv.toNat)
                    (k := rl2.toNat - 1) (by rw [List.length_drop, hDLen]; omega)
                    (by rw [List.getElem_drop]; exact hTop0)
                  rw [show rl2.toNat - 1 + 1 = rl2.toNat by omega] at htr; rwa [← htr]
                · ftactic =>
                  have hTopNz := bv64_ne0_pos (by assumption : BitVec.ofNat 64 _ ≠ 0#64)
                  have hRl2Bv : rl2 = BitVec.ofNat 64 rl2.toNat :=
                    BitVec.eq_of_toNat_eq (bv64_ofNat_toNat_pbt (by omega)).symm
                  rw [hRl2Bv]
                  exact hQ rl2.toNat dL mlS hDLen hRl2Le hOutD (fun j hj => hBdD j (by omega))
                    (fun _ => by
                      rw [show rOffBv.toNat + rl2.toNat - 1 = rOffBv.toNat + (rl2.toNat - 1)
                        by omega, List.getD_eq_getElem?_getD,
                        List.getElem?_eq_getElem (by rw [hDLen]; omega)]
                      exact hTopNz) hRl2Val hDM
            · ftactic =>
              have h0Bv : (0 : BitVec 64).toNat = 0 := rfl
              have hRl2Z : rl2.toNat = 0 := by omega
              have hRl2Bv : rl2 = BitVec.ofNat 64 rl2.toNat :=
                BitVec.eq_of_toNat_eq (bv64_ofNat_toNat_pbt (by omega)).symm
              rw [hRl2Bv]
              exact hQ rl2.toNat dL mlS hDLen hRl2Le hOutD (fun j hj => hBdD j (by omega))
                (fun hp => by omega) hRl2Val hDM

/-! ## 3. `brep_pbt_divrem_core_loop_wp` (`8d`) -/

private theorem pbt_divrem_zero_step {curL : List Nat} {base z : Nat}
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

public theorem brep_pbt_divrem_core_loop_wp (Γ : Env)
    (hMag : Γ.Has "brep_pbt_bi_cmp_mag" brepPbtBiCmpMagSpec)
    (hShl1 : Γ.Has "brep_pbt_divrem_shl1" brepPbtDivremShl1Spec)
    (hSubTrim : Γ.Has "brep_pbt_divrem_sub_trim" brepPbtDivremSubTrimSpec) :
    ∀ xs m Q X, brepPbtDivremCoreLoopSpec xs m Q X →
      Func.wp Γ brep_pbt_divrem_core_loop.body xs m Q X := by
  dsimp [brep_pbt_divrem_core_loop]
  rintro ⟨limbsPtr, aPtr, bPtr, qOffBv, rOffBv, ⟨⟩⟩ m Q X
    ⟨limbs, a, b, R, hLenMax, haPos, hbPos, hALeQ, hBLeQ, hROffEq, hFit, hWfA, hWfB, hm0, hRoR, hQ⟩
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp hm0
  have hmEq0 : (PbtU64ArrayAt limbsPtr limbs ⋆ Eq mR) m :=
    sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩
  obtain ⟨hARoR, hBRoR⟩ := hRoR mR hRm
  have hARo := pbtNumRoAt_lift hmEq0 hARoR; have hBRo := pbtNumRoAt_lift hmEq0 hBRoR
  have hMaxV : pbtMaxCount = 0x0FFFFFFF := rfl; have hBaseV : pbtLimbBase = 0x100000000 := rfl
  have hAO64 := bv64_ofNat_toNat_pbt hARo.1; have hAL64 := bv64_ofNat_toNat_pbt hARo.2.1
  have hBO64 := bv64_ofNat_toNat_pbt hBRo.1; have hBL64 := bv64_ofNat_toNat_pbt hBRo.2.1
  let va := pbtLimbsVal (pbtNumSlice limbs a)
  let vb := pbtLimbsVal (pbtNumSlice limbs b)
  have hvbPos : 0 < vb := pbtNumVal_mag_pos hWfB hbPos
  have hNeedNat : (BitVec.ofNat 64 a.len + BitVec.ofNat 64 b.len + 1#64).toNat =
      a.len + b.len + 1 := by
    have h1 : (BitVec.ofNat 64 a.len + BitVec.ofNat 64 b.len).toNat = a.len + b.len := by
      rw [BitVec.toNat_add, hAL64, hBL64, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, h1, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  unfold Func.wp brep_pbt_divrem_core_loop_body
  apply wp_load64_pbt hARo.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_pbt hARo.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_pbt hBRo.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_pbt hBRo.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
  clear hARo hBRo
  floop_inv
    (inv := fun (z, ()) mlZ => z.toNat ≤ a.len + b.len + 1 ∧
      ∃ curL : List Nat, curL.length = limbs.length ∧
        (∀ p, p < qOffBv.toNat → curL.getD p 0 = limbs.getD p 0) ∧
        (∀ t, t < z.toNat → curL.getD (qOffBv.toNat + t) 0 = 0) ∧
        (PbtU64ArrayAt limbsPtr curL ⋆ Eq mR) mlZ)
    (μ := fun (z, ()) => a.len + b.len + 1 - z.toNat)
  · fjump; exact ⟨Nat.zero_le _, limbs, rfl, fun _ _ => rfl, fun _ ht => by simp at ht, hmEq0⟩
  · rename_i mlZ ihZ hzLe curL hCLen hPrefZ hZeroZ hCurZM
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hzLt : z.toNat < a.len + b.len + 1 := by c0_grind
        have hz1Nat := bv64_add1_toNat_pbt (x := z) (by omega)
        have hDstIdx : qOffBv.toNat + z.toNat < curL.length := by omega
        obtain ⟨okSt, hmSt⟩ := pbt_limb_store_bv (offBv := qOffBv) (k := z) 0 (by decide)
          hDstIdx (by omega) hCurZM
        apply wp_store64_imm_pbt okSt; sym =>
          fsteps_nogrp
          · ftactic => have : (z + 1).toNat = z.toNat + 1 := hz1Nat; omega
          · ftactic =>
            have hz1' : (z + 1).toNat = z.toNat + 1 := hz1Nat; rw [hz1']
            exact ⟨by omega, curL.set (qOffBv.toNat + z.toNat) 0, by simp [hCLen],
              pbt_set_pref_preserve hCLen (by omega) hDstIdx hPrefZ,
              pbt_divrem_zero_step hDstIdx hZeroZ, hmSt⟩
      · ftactic =>
        have hzEq : z.toNat = a.len + b.len + 1 := by c0_grind
        rw [hzEq] at hZeroZ
        have hPos0 : (BitVec.ofNat 64 a.len * (32 : BitVec 64)).toNat = 32 * a.len := by
          rw [BitVec.toNat_mul, hAL64, show (32 : BitVec 64).toNat = 32 from rfl,
            Nat.mod_eq_of_lt (by omega)]; omega
        floop_inv
          (inv := fun (rlen, pos, ()) mlP => pos.toNat ≤ 32 * a.len ∧ rlen.toNat ≤ b.len ∧
            ∃ pL : List Nat, pL.length = limbs.length ∧
              (∀ p, p < qOffBv.toNat → pL.getD p 0 = limbs.getD p 0) ∧
              (∀ j, j < a.len → pL.getD (qOffBv.toNat + j) 0 < pbtLimbBase) ∧
              PbtNumWf pL ⟨rOffBv.toNat, rlen.toNat, 0, 0⟩ ∧
              pbtLimbsVal ((pL.drop qOffBv.toNat).take a.len) % 2 ^ pos.toNat = 0 ∧
              va / 2 ^ pos.toNat =
                (pbtLimbsVal ((pL.drop qOffBv.toNat).take a.len) / 2 ^ pos.toNat) * vb +
                pbtLimbsVal ((pL.drop rOffBv.toNat).take rlen.toNat) ∧
              pbtLimbsVal ((pL.drop rOffBv.toNat).take rlen.toNat) < vb ∧
              (PbtU64ArrayAt limbsPtr pL ⋆ Eq mR) mlP)
          (μ := fun (_, pos, ()) => pos.toNat)
        · fjump
          have hQ0 : pbtLimbsVal ((curL.drop qOffBv.toNat).take a.len) = 0 :=
            pbtLimbsVal_zeros (by omega) (fun t ht => hZeroZ t (by omega))
          have hVaLt : va < 2 ^ (32 * a.len) := by
            have h := pbtLimbsVal_lt_pow (pbtNumSlice limbs a) (pbt_slice_all_lt_base hWfA)
            rwa [pbtNumSlice_length hWfA.1 hWfA.2.1, pbt_pow_base_eq] at h
          have h0Bv : (0 : BitVec 64).toNat = 0 := rfl
          exact ⟨by rw [hPos0]; exact Nat.le_refl _, Nat.zero_le _, curL, hCLen, hPrefZ,
            fun j hj => by rw [hZeroZ j (by omega)]; unfold pbtLimbBase; omega,
            pbtNumWf_mk (by rw [hCLen]; omega) (by rw [h0Bv, hCLen]; omega) (by omega)
              (fun _ => rfl) (fun _ hk => by rw [h0Bv] at hk; omega)
              (fun hk => by rw [h0Bv] at hk; omega),
            by rw [hQ0, Nat.zero_mod],
            by rw [hPos0, hQ0, Nat.zero_div, Nat.zero_mul, Nat.div_eq_of_lt hVaLt]
               simp [pbtLimbsVal],
            by simp [pbtLimbsVal]; exact hvbPos, hCurZM⟩
        · rename_i mlP ihP hPosLe hRlLe pL hPLen hPrefP hQBdP hRWfP hQModP hDivP hRLtP hPM
          clear hCurZM ihZ hzLe hzEq hZeroZ hPrefZ hCLen hmEq0 hm0
          sym =>
            fsteps_nogrp
            · ftactic =>
              have hPosGt : 0 < pos.toNat := by omega
              have hPos1 : (pos - 1#64).toNat = pos.toNat - 1 := bv64_sub1_toNat_pbt hPosGt
              let p' := pos.toNat - 1
              have hLiBv : ((pos - 1#64) >>> 5#64).toNat = p' / 32 := by
                have h1 : ((pos - 1#64) >>> 5#64).toNat = (pos - 1#64).toNat >>> 5 := by simp
                rw [h1, hPos1, Nat.shiftRight_eq_div_pow]
              have hBiBv : ((pos - 1#64) &&& 31#64).toNat = p' % 32 := by
                rw [BitVec.toNat_and, hPos1]; change p' &&& (2 ^ 5 - 1) = p' % 2 ^ 5
                exact Nat.and_two_pow_sub_one_eq_mod p' 5
              have hLiLt : p' / 32 < a.len := by dsimp [p']; omega
              have hAIdx : a.off + p' / 32 < pL.length := by omega
              have hAGet : pL[a.off + p' / 32]'hAIdx = limbs.getD (a.off + p' / 32) 0 := by
                have h1 := hPrefP (a.off + p' / 32) (by omega)
                rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hAIdx,
                  Option.getD_some] at h1
              have hALtB : pL[a.off + p' / 32]'hAIdx < pbtLimbBase := by
                rw [hAGet]; exact hWfA.2.2.2.2.1 (p' / 32) hLiLt
              let bitN := (pL[a.off + p' / 32]'hAIdx / 2 ^ (p' % 32)) % 2
              have hLdA : loadVal mlP i64 (limbsPtr +
                  (BitVec.ofNat 64 a.off + ((pos - 1#64) >>> 5#64)) * (8 : BitVec 64)) =
                  some (BitVec.ofNat 64 (pL[a.off + p' / 32]'hAIdx)) := by
                rw [bv64_mul8_pbt, BitVec.toNat_add, hAO64, hLiBv, Nat.mod_eq_of_lt (by omega)]
                exact pbtU64ArrayAt_load hAIdx hPM
              have hBitEq : ((BitVec.ofNat 64 (pL[a.off + p' / 32]'hAIdx) >>>
                  (((pos - 1) &&& 31).toNat % 64)) &&& 1).toNat = bitN := by
                have hBiMod : ((pos - 1) &&& 31).toNat % 64 = p' % 32 := by
                  have h1 : ((pos - 1) &&& 31).toNat = p' % 32 := hBiBv
                  rw [h1, Nat.mod_eq_of_lt (by omega)]
                change ((BitVec.ofNat 64 (pL[a.off + p' / 32]'hAIdx) >>>
                  (((pos - 1) &&& 31).toNat % 64)) &&& 1#64).toNat = _
                rw [bv64_and1_toNat, BitVec.toNat_ushiftRight, hBiMod,
                  bv64_ofNat_toNat_pbt (by unfold pbtLimbBase at hALtB; omega),
                  Nat.shiftRight_eq_div_pow]
              have hBitVa : bitN = (va / 2 ^ p') % 2 := by
                have h1 := pbt_limbsVal_bit (pbt_slice_all_lt_base hWfA) (pos := p')
                  (by rw [pbtNumSlice_length hWfA.1 hWfA.2.1]; exact hLiLt)
                have h2 := pbtNumSlice_getD hWfA.1 hWfA.2.1 hLiLt
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
                  (by rw [pbtNumSlice_length hWfA.1 hWfA.2.1]; exact hLiLt),
                  Option.getD_some] at h2
                rw [h2, ← hAGet] at h1; exact h1.symm
              let oldR := pbtLimbsVal ((pL.drop rOffBv.toNat).take rlen.toNat)
              apply wp_load64_pbt hLdA; sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hShl1
              dsimp only [vals, Arg.val, brepPbtDivremShl1Spec]
              refine ⟨pL, Eq mR, by omega,
                by rw [hBitEq]; exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide)),
                by omega, hRWfP.2.2.2.2.1, hRWfP.2.2.2.2.2, hPM, ?_⟩
              intro rl1 r1L mlR1 hR1Len hRl1Le hOutR1 hBdR1 hTopR1 hValR1 hR1M
              rw [hBitEq] at hValR1
              let r1Val := 2 * oldR + bitN
              have hPrefR1 : ∀ p, p < rOffBv.toNat → r1L.getD p 0 = pL.getD p 0 :=
                fun p hp => hOutR1 p (by omega) (Or.inl hp)
              have hWfR1 : PbtNumWf r1L ⟨rOffBv.toNat, rl1, 0, 0⟩ :=
                pbtNumWf_mk (by omega) (by omega) (by omega) (fun _ => rfl) hBdR1 hTopR1
              have hArrR1 := pbt_u64ArrayAt_to_ro (by omega) hR1M
              have hBWfR1 : PbtNumWf r1L ⟨b.off, b.len, 0, 0⟩ :=
                pbtNumWf_mk (by omega) (by omega) (by omega) (fun _ => rfl)
                  (fun j hj => by rw [hPrefR1 (b.off + j) (by omega), hPrefP (b.off + j) (by omega)]
                                  exact hWfB.2.2.2.2.1 j hj)
                  (fun hp => by
                    rw [hPrefR1 (b.off + b.len - 1) (by omega),
                      hPrefP (b.off + b.len - 1) (by omega)]
                    exact hWfB.2.2.2.2.2 hp)
              have hBValR1 : pbtLimbsVal (pbtNumSlice r1L ⟨b.off, b.len, 0, 0⟩) = vb :=
                congrArg pbtLimbsVal (pbt_divrem_slice_eq_of_pref (xs := r1L) (ys := limbs)
                  (off := b.off) (len := b.len) (by omega) (by omega)
                  fun p hp => by rw [hPrefR1 p (by omega), hPrefP p (by omega)])
              have hRl1_64 := bv64_ofNat_toNat_pbt (n := rl1) (by omega)
              apply wp_call_of_spec; apply hMag; dsimp only [vals, Arg.val, brepPbtBiCmpMagSpec]
              refine ⟨r1L, hArrR1, by rw [hRl1_64]; exact hWfR1,
                by rw [hBO64, hBL64]; exact hBWfR1, ?_⟩
              simp only [hRl1_64, hBO64, hBL64, hBValR1]; change wp _ _ _ _ _
              have hR1Sl : pbtLimbsVal (pbtNumSlice r1L ⟨rOffBv.toNat, rl1, 0, 0⟩) = r1Val := hValR1
              rw [hR1Sl]
              apply wp_join_group (ts := [i64]) (P := fun (rlN, ()) mlN =>
                rlN.toNat ≤ b.len ∧ ∃ nL : List Nat, nL.length = limbs.length ∧
                  (∀ p, p < qOffBv.toNat → nL.getD p 0 = limbs.getD p 0) ∧
                  (∀ j, j < a.len → nL.getD (qOffBv.toNat + j) 0 < pbtLimbBase) ∧
                  PbtNumWf nL ⟨rOffBv.toNat, rlN.toNat, 0, 0⟩ ∧
                  pbtLimbsVal ((nL.drop qOffBv.toNat).take a.len) % 2 ^ p' = 0 ∧
                  va / 2 ^ p' =
                    (pbtLimbsVal ((nL.drop qOffBv.toNat).take a.len) / 2 ^ p') * vb +
                    pbtLimbsVal ((nL.drop rOffBv.toNat).take rlN.toNat) ∧
                  pbtLimbsVal ((nL.drop rOffBv.toNat).take rlN.toNat) < vb ∧
                  (PbtU64ArrayAt limbsPtr nL ⋆ Eq mR) mlN)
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
                      have h1 : BitVec.sle 0 (BitVec.ofInt 64 (pbtIntSign
                          ((r1Val : Int) - (vb : Int)))) = true := by assumption
                      unfold pbtIntSign at h1; split at h1
                      · exact absurd h1 (by decide)
                      · omega
                    have hBLenLe :=
                      pbt_divrem_blen_le_rl1 hWfB hbPos hWfR1 (by rw [hR1Sl]; exact hGe)
                    apply wp_call_of_spec; apply hSubTrim
                    dsimp only [vals, Arg.val, brepPbtDivremSubTrimSpec]
                    refine ⟨r1L, Eq mR, by omega, by rw [hBO64, hBL64]; omega,
                      by rw [hRl1_64, hR1Len, hPLen]; omega, by rw [hRl1_64, hBL64]; exact hBLenLe,
                      by rw [hRl1_64]; exact hBdR1,
                      by rw [hBO64, hBL64]; exact hBWfR1.2.2.2.2.1,
                      by rw [hRl1_64, hBO64, hBL64]
                         rw [show pbtLimbsVal (List.take b.len (List.drop b.off r1L)) = vb
                           from hBValR1, hValR1]; exact hGe, hR1M, ?_⟩
                    intro rl2 dL mlS hDLen hRl2Le hOutD1 hBdD2 hTopD2 hRl2Val hDM
                    rw [hRl1_64] at hRl2Le hOutD1 hRl2Val
                    rw [hBO64, hBL64] at hRl2Val
                    have hPrefD : ∀ p, p < rOffBv.toNat → dL.getD p 0 = pL.getD p 0 :=
                      fun p hp => by rw [hOutD1 p (by omega) (Or.inl hp), hPrefR1 p hp]
                    rw [show pbtLimbsVal (List.take b.len (List.drop b.off r1L)) = vb
                      from hBValR1, hValR1] at hRl2Val
                    have hQIdx : qOffBv.toNat + p' / 32 < dL.length := by omega
                    have hQSlEq := pbt_divrem_slice_eq_of_pref (xs := dL) (ys := pL)
                      (off := qOffBv.toNat) (len := a.len) (by omega) (by omega)
                      (fun p hp => hPrefD p (by omega))
                    have hQBdD : ∀ j, j < a.len → dL.getD (qOffBv.toNat + j) 0 < pbtLimbBase :=
                      fun j hj => by rw [hPrefD (qOffBv.toNat + j) (by omega)]; exact hQBdP j hj
                    have hQModD :
                        pbtLimbsVal ((dL.drop qOffBv.toNat).take a.len) % 2 ^ (p' + 1) = 0 := by
                      rw [hQSlEq, show p' + 1 = pos.toNat by dsimp [p']; omega]; exact hQModP
                    have hBit0 := pbt_limbsVal_slice_bit_zero (qOff := qOffBv.toNat) (alen := a.len)
                      (pos := p') (by omega) hLiLt hQBdD hQModD
                    have hQwLt : dL[qOffBv.toNat + p' / 32]'hQIdx < 2 ^ 32 := by
                      have h1 := hQBdD (p' / 32) hLiLt
                      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hQIdx,
                        Option.getD_some] at h1
                      unfold pbtLimbBase at h1; exact h1
                    obtain ⟨hOrBv, hNewQLtB⟩ :=
                      pbt_bit_or_add hQwLt (Nat.mod_lt p' (by decide)) hBit0
                    let newQw := dL[qOffBv.toNat + p' / 32]'hQIdx + 2 ^ (p' % 32)
                    let dL2 := dL.set (qOffBv.toNat + p' / 32) newQw
                    have hRl2Wf : PbtNumWf dL ⟨rOffBv.toNat, rl2, 0, 0⟩ :=
                      pbtNumWf_mk (by omega) (by omega) (by omega) (fun _ => rfl) hBdD2 hTopD2
                    have hRl2LeB : rl2 ≤ b.len :=
                      pbt_divrem_len_le_b hWfB hRl2Wf (by rw [hRl2Val]; omega)
                    have hQVal2 : pbtLimbsVal ((dL2.drop qOffBv.toNat).take a.len) =
                        pbtLimbsVal ((pL.drop qOffBv.toNat).take a.len) + 2 ^ p' := by
                      have h1 := pbtLimbsVal_slice_set (xs := dL) (base := qOffBv.toNat)
                        (n := a.len)
                        (idx := p' / 32) (v := newQw) (by omega) hLiLt
                      rw [hQSlEq] at h1
                      have h2 : pbtLimbBase ^ (p' / 32) * newQw =
                          pbtLimbBase ^ (p' / 32) * dL[qOffBv.toNat + p' / 32]'hQIdx + 2 ^ p' := by
                        dsimp [newQw]; rw [Nat.mul_add, pbt_pow_base_eq, ← Nat.pow_add,
                          show 32 * (p' / 32) + p' % 32 = p' by omega]
                      dsimp [dL2]; omega
                    have hRSlEq2 : (dL2.drop rOffBv.toNat).take rl2 =
                        (dL.drop rOffBv.toNat).take rl2 := by
                      apply List.ext_getElem (by simp [dL2, hDLen])
                      intro j _ _; simp only [List.getElem_take, List.getElem_drop, dL2]
                      rw [List.getElem_set_ne (by omega)]
                    have hPosEq : pos.toNat = p' + 1 := by dsimp [p']; omega
                    rw [hPosEq] at hQModP hDivP
                    obtain ⟨hMod2, hDiv2⟩ := pbt_divrem_div_step_sub hQModP hDivP hBitVa hGe
                    have hQAdd : (qOffBv + ((pos - 1#64) >>> 5#64)).toNat =
                        qOffBv.toNat + p' / 32 := by
                      rw [BitVec.toNat_add, hLiBv, Nat.mod_eq_of_lt (by omega)]
                    have hLdQ : loadVal mlS i64 (limbsPtr +
                        (qOffBv + ((pos - 1#64) >>> 5#64)) * (8 : BitVec 64)) =
                        some (BitVec.ofNat 64 (dL[qOffBv.toNat + p' / 32]'hQIdx)) := by
                      rw [bv64_mul8_pbt, hQAdd]; exact pbtU64ArrayAt_load hQIdx hDM
                    have hOrBv' : (BitVec.ofNat 64 (dL[qOffBv.toNat + p' / 32]'hQIdx) |||
                        ((1 : BitVec 64) <<< (((pos - 1) &&& 31).toNat % 64))) =
                        BitVec.ofNat 64 newQw := by
                      have h1 : ((pos - 1) &&& 31).toNat % 64 =
                          (BitVec.ofNat 64 (p' % 32)).toNat := by
                        rw [bv64_ofNat_toNat_pbt (by omega),
                          show ((pos - 1) &&& 31).toNat = p' % 32 from hBiBv,
                          Nat.mod_eq_of_lt (by omega)]
                      rw [h1, show (1 : BitVec 64) = 1#64 from rfl, ← BitVec.shiftLeft_eq']
                      exact hOrBv
                    obtain ⟨okQ, hmQ⟩ := pbtU64ArrayAt_store newQw
                      (by unfold pbtLimbBase at hNewQLtB; omega) hQIdx hDM
                    rw [show limbsPtr + BitVec.ofNat 64 (8 * (qOffBv.toNat + p' / 32)) =
                      limbsPtr + (qOffBv + ((pos - 1#64) >>> 5#64)) * (8 : BitVec 64) by
                        rw [bv64_mul8_pbt, hQAdd]] at okQ hmQ
                    have hRl2_64 := bv64_ofNat_toNat_pbt (n := rl2) (by omega)
                    sym => fsteps_nogrp; ftactic =>
                    apply wp_load64_pbt hLdQ; sym => fsteps_nogrp; ftactic =>
                    rw [hOrBv']; apply wp_store64_pbt okQ; sym => fsteps_nogrp; ftactic =>
                    refine ⟨by rw [hRl2_64]; exact hRl2LeB, dL2,
                      by simp [dL2, hDLen, hR1Len, hPLen],
                      fun p hp => by
                        rw [List.getD_eq_getElem?_getD,
                          List.getElem?_eq_getElem (by simp [dL2, hDLen, hR1Len, hPLen]; omega),
                          Option.getD_some, List.getElem_set_ne (by omega)]
                        have h1 := hPrefD p (by omega); rw [hPrefP p hp] at h1
                        rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                          Option.getD_some] at h1,
                      fun j hj => by
                        by_cases hje : j = p' / 32
                        · subst hje; rw [List.getD_eq_getElem?_getD,
                            List.getElem?_eq_getElem (by simp [dL2, hDLen, hR1Len, hPLen]; omega),
                            Option.getD_some, List.getElem_set_self]; exact hNewQLtB
                        · rw [List.getD_eq_getElem?_getD,
                            List.getElem?_eq_getElem (by simp [dL2, hDLen, hR1Len, hPLen]; omega),
                            Option.getD_some, List.getElem_set_ne (by omega)]
                          have h1 := hQBdD j hj
                          rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                            Option.getD_some] at h1,
                      pbtNumWf_mk (by simp [dL2, hDLen, hR1Len, hPLen]; omega)
                        (by rw [hRl2_64]; simp [dL2, hDLen, hR1Len, hPLen]; omega)
                        (by omega) (fun _ => rfl)
                        (fun j hj => by
                          rw [hRl2_64] at hj
                          rw [List.getD_eq_getElem?_getD,
                            List.getElem?_eq_getElem (by simp [dL2, hDLen, hR1Len, hPLen]; omega),
                            Option.getD_some, List.getElem_set_ne (by omega)]
                          have h1 := hBdD2 j hj
                          rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                            Option.getD_some] at h1)
                        (fun hp => by
                          rw [hRl2_64] at hp ⊢
                          rw [List.getD_eq_getElem?_getD,
                            List.getElem?_eq_getElem (by simp [dL2, hDLen, hR1Len, hPLen]; omega),
                            Option.getD_some, List.getElem_set_ne (by omega)]
                          have h1 := hTopD2 hp
                          rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                            Option.getD_some] at h1),
                      by rw [hQVal2]; exact hMod2,
                      by rw [hQVal2, hRl2_64, hRSlEq2, hRl2Val]; exact hDiv2,
                      by rw [hRl2_64, hRSlEq2, hRl2Val]; omega, hmQ⟩
                  · ftactic =>
                    have hLt : r1Val < vb := by
                      have h1 : BitVec.sle 0 (BitVec.ofInt 64 (pbtIntSign
                          ((r1Val : Int) - (vb : Int)))) = false := by assumption
                      unfold pbtIntSign at h1; split at h1
                      · omega
                      · split at h1 <;> exact absurd h1 (by decide)
                    have hQSlEq := pbt_divrem_slice_eq_of_pref (xs := r1L) (ys := pL)
                      (off := qOffBv.toNat) (len := a.len) (by omega) (by omega)
                      (fun p hp => hPrefR1 p (by omega))
                    have hPosEq : pos.toNat = p' + 1 := by dsimp [p']; omega
                    rw [hPosEq] at hQModP hDivP
                    obtain ⟨hMod2, hDiv2⟩ := pbt_divrem_div_step_nosub hQModP hDivP hBitVa
                    refine ⟨by rw [hRl1_64]
                               exact pbt_divrem_len_le_b hWfB hWfR1 (by rw [hValR1]; exact hLt),
                      r1L, by omega,
                      fun p hp => by rw [hPrefR1 p (by omega), hPrefP p hp],
                      fun j hj => by rw [hPrefR1 (qOffBv.toNat + j) (by omega)]; exact hQBdP j hj,
                      by rw [hRl1_64]; exact hWfR1,
                      by rw [hQSlEq]; exact hMod2,
                      by rw [hQSlEq, hRl1_64, hValR1]; exact hDiv2,
                      by rw [hRl1_64, hValR1]; exact hLt, hR1M⟩
            · ftactic =>
              have h0Bv : (0 : BitVec 64).toNat = 0 := rfl
              have hPos0' : pos.toNat = 0 := by omega
              rw [hPos0', Nat.pow_zero, Nat.div_one, Nat.div_one] at hDivP
              have hRlBv : rlen = BitVec.ofNat 64 rlen.toNat :=
                BitVec.eq_of_toNat_eq (bv64_ofNat_toNat_pbt (by omega)).symm
              rw [hRlBv]
              exact hQ rlen.toNat pL mlP hPLen hRlLe hPrefP hQBdP hRWfP.2.2.2.2.1
                hRWfP.2.2.2.2.2 hDivP.symm hRLtP (sep_eq_to_pred_pbt hRm hPM)

/-! ## 4. `brep_pbt_bi_divrem_mag_wp` (`8e`) & `brep_pbt_bi_divexact_wp` (`8f`) — TOTAL! -/

private theorem pbt_divrem_zero_inArena {st : PbtArenaState} (hWf : st.Wf) :
    PbtNumInArena st ⟨st.len, 0, 0, 0⟩ :=
  ⟨by dsimp; omega, pbtNumWf_mk (by have := hWf.1; have := hWf.2.2.1; omega) (by omega)
    (by omega) (fun _ => rfl) (fun _ hk => by omega) (fun hk => by omega)⟩

private theorem pbt_divrem_eq1_branch {st : PbtArenaState}
    (hWf : st.Wf) (hFit : 1 ≤ st.cap - st.len) :
    let st1 : PbtArenaState := ⟨st.limbs.set st.len 1, st.len + 1, st.cap⟩
    let rq : PbtNumModel := ⟨st.len, 1, 0, 0⟩
    let rr : PbtNumModel := ⟨st.len + 1, 0, 0, 0⟩
    st1.Wf ∧ st.Extends st1 ∧ PbtNumInArena st1 rq ∧ PbtNumInArena st1 rr ∧
    pbtLimbsVal (pbtNumSlice st1.limbs rq) = 1 ∧
    pbtLimbsVal (pbtNumSlice st1.limbs rr) = 0 := by
  have hLen := hWf.1; have hCap := hWf.2.1; have hLLen := hWf.2.2.1; have hBd := hWf.2.2.2
  have hBaseV : pbtLimbBase = 0x100000000 := rfl
  let st1 : PbtArenaState := ⟨st.limbs.set st.len 1, st.len + 1, st.cap⟩
  let rq : PbtNumModel := ⟨st.len, 1, 0, 0⟩
  let rr : PbtNumModel := ⟨st.len + 1, 0, 0, 0⟩
  refine ⟨⟨by dsimp [st1]; omega, hCap, by simp [hLLen], fun i hi => ?_⟩,
    ⟨rfl, by dsimp [st1]; omega, fun i hi => ?_⟩,
    ⟨by dsimp [rq, st1]; omega, pbtNumWf_mk (by simp [hLLen]; omega)
      (by simp [hLLen]; omega) (by omega) (fun h => by omega) (fun k hk => ?_) (fun _ => ?_)⟩,
    ⟨by dsimp [rr, st1]; omega, pbtNumWf_mk (by simp [hLLen]; omega)
      (Nat.zero_le _) (by omega) (fun _ => rfl) (fun _ hk => by omega) (fun hk => by omega)⟩,
    ?_, by simp [pbtNumSlice, pbtLimbsVal]⟩
  · dsimp [st1] at hi ⊢; by_cases hlt : i < st.len
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hLLen]; omega),
        Option.getD_some, List.getElem_set_ne (by omega)]
      have := hBd i hlt
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
        Option.getD_some] at this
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
  · have h1 : pbtNumSlice st1.limbs rq = [1] := by
      apply List.ext_getElem (by simp [pbtNumSlice, rq, st1, hLLen]; omega)
      intro k hk1 _; have hk0 : k = 0 := by simp [pbtNumSlice, rq, st1, hLLen] at hk1; omega
      subst hk0; simp [pbtNumSlice, rq, st1]
    rw [h1]; simp [pbtLimbsVal]

private theorem pbt_divrem_pack_outR {arenaPtr limbsPtr tmpPtr outQPtr outRPtr : BitVec 64}
    {st' : PbtArenaState} {rq : PbtNumModel} {off len : Nat}
    {R : Mem 64 → Prop} {mR m : Mem 64} (hRm : R mR)
    (hoff : off < 2 ^ 64) (hlen : len < 2 ^ 64)
    (hm : (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆
           cell64 outRPtr (BitVec.ofNat 64 off) ⋆
           cell64 (outRPtr + 8#64) (BitVec.ofNat 64 len) ⋆
           cell64 (outRPtr + 16#64) 0#64 ⋆
           cell64 (outRPtr + 24#64) 0#64 ⋆
           PbtNumAt outQPtr rq ⋆ Eq mR) m) :
    (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆
     PbtNumAt outQPtr rq ⋆ PbtNumAt outRPtr ⟨off, len, 0, 0⟩ ⋆ R) m := by
  let rr : PbtNumModel := ⟨off, len, 0, 0⟩
  have hmA : (array64 outRPtr [BitVec.ofNat 64 off, BitVec.ofNat 64 len, 0#64, 0#64] ⋆
      (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ PbtNumAt outQPtr rq ⋆ Eq mR)) m := by
    rw [array64_four_eq_pbt]; exact fperm% hm
  obtain ⟨mA, mB, hu4, hdj4, hA4, hB4⟩ := sep_iff.mp hmA
  have h1 : (PbtNumAt outRPtr rr ⋆
      (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ PbtNumAt outQPtr rq ⋆ Eq mR)) m :=
    sep_iff.mpr ⟨mA, mB, hu4, hdj4, ⟨hoff, hlen, by dsimp [rr]; omega, by dsimp [rr]; omega, hA4⟩,
      hB4⟩
  exact fperm% (sep_eq_to_pred_pbt hRm (fperm% h1 : (_ ⋆ Eq mR) m))

public theorem brep_pbt_bi_divrem_mag_wp (Γ : Env)
    (hMag : Γ.Has "brep_pbt_bi_cmp_mag" brepPbtBiCmpMagSpec)
    (hCore : Γ.Has "brep_pbt_divrem_core_loop" brepPbtDivremCoreLoopSpec) :
    ∀ xs m Q X, brepPbtBiDivremMagSpec xs m Q X →
      Func.wp Γ brep_pbt_bi_divrem_mag.body xs m Q X := by
  dsimp [brep_pbt_bi_divrem_mag]
  rintro ⟨arenaPtr, aPtr, bPtr, outQPtr, outRPtr, ⟨⟩⟩ m Q X
    ⟨limbsPtr, tmpPtr, st, a, b, R, hInA, hInB, hm0, hRoR, hQ⟩
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
    (fperm% hm0 : ((PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆
      PbtNumSlot outQPtr ⋆ PbtNumSlot outRPtr) ⋆ R) m)
  have hmEq0 : (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆
      (PbtNumSlot outQPtr ⋆ PbtNumSlot outRPtr ⋆ Eq mR)) m :=
    fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  obtain ⟨hARoR, hBRoR⟩ := hRoR mR hRm
  obtain ⟨hWf, hmAr0⟩ := pbtArenaLimbsAt_open hmEq0
  have hARo := pbtNumRoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hARoR
  have hBRo := pbtNumRoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hBRoR
  have hLenLeCap := hWf.1; have hCapLeMax := hWf.2.1; have hLimbsLen := hWf.2.2.1
  have hMaxV : pbtMaxCount = 0x0FFFFFFF := rfl; have hBaseV : pbtLimbBase = 0x100000000 := rfl
  have hStLen64 := bv64_ofNat_toNat_pbt (n := st.len) (by omega)
  have hStCap64 := bv64_ofNat_toNat_pbt (n := st.cap) (by omega)
  have hAO64 := bv64_ofNat_toNat_pbt hARo.1; have hAL64 := bv64_ofNat_toNat_pbt hARo.2.1
  have hBO64 := bv64_ofNat_toNat_pbt hBRo.1; have hBL64 := bv64_ofNat_toNat_pbt hBRo.2.1
  let va := pbtLimbsVal (pbtNumSlice st.limbs a)
  let vb := pbtLimbsVal (pbtNumSlice st.limbs b)
  have hRet5 : (0 < b.len) → ¬ (a.len ≤ pbtMaxCount ∧ b.len ≤ pbtMaxCount ∧
      pbtDivArenaBound a.len b.len ≤ st.cap - st.len) → Q (5#64, ()) m := fun hbPos hNoRoom =>
    hQ 5#64 st m (Or.inr (Or.inl rfl)) hWf (pbtArenaExtends_refl st)
      ⟨fun h => absurd h (by decide), fun h0 => by omega⟩
      (fun h0 => by omega) (fun _ hrm => absurd hrm hNoRoom)
      (fun h => absurd h (by decide)) (fun _ => hm0)
  unfold Func.wp brep_pbt_bi_divrem_mag_body
  apply wp_load64_pbt hARo.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_pbt hBRo.2.2.2.2.2.1; sym =>
    fsteps_nogrp
    · ftactic =>
      have hb0 := bv64_eq0_nat hBRo.2.1 (by assumption)
      exact hQ 6#64 st m (Or.inr (Or.inr rfl)) hWf (pbtArenaExtends_refl st)
        ⟨fun _ => hb0, fun _ => rfl⟩ (fun _ => ⟨rfl, rfl, rfl⟩)
        (fun hp => by omega) (fun h => absurd h (by decide)) (fun _ => hm0)
    · ftactic =>
      have hbPos := bv64_ne0_pos (by assumption : BitVec.ofNat 64 b.len ≠ 0#64)
      have ha0 := bv64_eq0_nat hARo.2.1 (by assumption)
      have hva0 : va = 0 := by simp [va, pbtNumSlice, ha0, pbtLimbsVal]
      let rz : PbtNumModel := ⟨st.len, 0, 0, 0⟩
      obtain ⟨oq0, oq1, oq2, oq3, hmQ⟩ := pbtNumSlot_store rz (by dsimp [rz]; omega)
        (by dsimp [rz]; omega) (by dsimp [rz]; omega) (by dsimp [rz]; omega)
        (fperm% hmEq0 : (PbtNumSlot outQPtr ⋆ _) m)
      obtain ⟨or0, or1, or2, or3, hmQR⟩ := pbtNumSlot_store rz (by dsimp [rz]; omega)
        (by dsimp [rz]; omega) (by dsimp [rz]; omega) (by dsimp [rz]; omega)
        (fperm% hmQ : (PbtNumSlot outRPtr ⋆ _) _)
      apply wp_store64_pbt oq0; sym => fsteps_nogrp; ftactic =>
      apply wp_store64_imm_pbt oq1; sym => fsteps_nogrp; ftactic =>
      apply wp_store64_imm_pbt oq2; sym => fsteps_nogrp; ftactic =>
      apply wp_store64_imm_pbt oq3; sym => fsteps_nogrp; ftactic =>
      apply wp_store64_pbt or0; sym => fsteps_nogrp; ftactic =>
      apply wp_store64_imm_pbt or1; sym => fsteps_nogrp; ftactic =>
      apply wp_store64_imm_pbt or2; sym => fsteps_nogrp; ftactic =>
      apply wp_store64_imm_pbt or3
      apply hQ 1#64 st _ (Or.inl rfl) hWf (pbtArenaExtends_refl st)
        ⟨fun h => absurd h (by decide), fun h0 => by omega⟩ (fun h0 => by omega)
        (fun _ _ => rfl) _ (fun h => absurd rfl h)
      intro _; have hInZ := pbt_divrem_zero_inArena hWf
      exact ⟨hbPos, by unfold pbtDivArenaBound; omega, rz, rz, hInZ, hInZ, rfl, rfl,
        by dsimp [rz]; omega, by dsimp [rz]; omega,
        by change pbtLimbsVal (pbtNumSlice st.limbs rz) = va / vb
           simp [pbtNumSlice, rz, hva0, pbtLimbsVal],
        by change pbtLimbsVal (pbtNumSlice st.limbs rz) = va % vb
           simp [pbtNumSlice, rz, hva0, pbtLimbsVal],
        fperm% (sep_eq_to_pred_pbt hRm (fperm% hmQR : (_ ⋆ Eq mR) _))⟩
    ftactic =>
    have hbPos := bv64_ne0_pos (by assumption : BitVec.ofNat 64 b.len ≠ 0#64)
    have haPos := bv64_ne0_pos (by assumption : BitVec.ofNat 64 a.len ≠ 0#64)
    have hvbPos : 0 < vb := pbtNumVal_mag_pos hInB.2 hbPos
    apply wp_load64_pbt hARo.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
    apply wp_load64_pbt hBRo.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
    have hArrRo := pbt_u64ArrayAt_to_ro (by omega)
      (fperm% hmAr0 : (PbtU64ArrayAt limbsPtr st.limbs ⋆ _) m)
    apply wp_call_of_spec; apply hMag; dsimp only [vals, Arg.val, brepPbtBiCmpMagSpec]
    refine ⟨st.limbs, hArrRo,
      (by rw [hAO64, hAL64]
          exact pbtNumWf_mk hInA.2.1 hInA.2.2.1 (by omega) (fun _ => rfl)
            hInA.2.2.2.2.2.1 hInA.2.2.2.2.2.2),
      (by rw [hBO64, hBL64]
          exact pbtNumWf_mk hInB.2.1 hInB.2.2.1 (by omega) (fun _ => rfl)
            hInB.2.2.2.2.2.1 hInB.2.2.2.2.2.2), ?_⟩
    simp only [hAO64, hAL64, hBO64, hBL64]
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hLt : va < vb := by
          have h1 : (BitVec.ofInt 64 (pbtIntSign ((va : Int) - (vb : Int)))).slt 0#64 = true :=
            by assumption
          unfold pbtIntSign at h1; split at h1
          · omega
          · split at h1 <;> exact absurd h1 (by decide)
        let rz : PbtNumModel := ⟨st.len, 0, 0, 0⟩; let ra : PbtNumModel := ⟨a.off, a.len, 0, 0⟩
        have haLenLeB : a.len ≤ b.len := pbt_divrem_len_le_b hInB.2
          (pbtNumWf_mk hInA.2.1 hInA.2.2.1 (by omega) (fun _ => rfl)
            hInA.2.2.2.2.2.1 hInA.2.2.2.2.2.2)
          hLt
        obtain ⟨oq0, oq1, oq2, oq3, hmQ⟩ := pbtNumSlot_store rz (by dsimp [rz]; omega)
          (by dsimp [rz]; omega) (by dsimp [rz]; omega) (by dsimp [rz]; omega)
          (fperm% hmEq0 : (PbtNumSlot outQPtr ⋆ _) m)
        obtain ⟨or0, or1, or2, or3, hmQR⟩ := pbtNumSlot_store ra hARo.1 hARo.2.1
          (by dsimp [ra]; omega) (by dsimp [ra]; omega)
          (fperm% hmQ : (PbtNumSlot outRPtr ⋆ _) _)
        apply wp_store64_pbt oq0; sym => fsteps_nogrp; ftactic =>
        apply wp_store64_imm_pbt oq1; sym => fsteps_nogrp; ftactic =>
        apply wp_store64_imm_pbt oq2; sym => fsteps_nogrp; ftactic =>
        apply wp_store64_imm_pbt oq3; sym => fsteps_nogrp; ftactic =>
        apply wp_store64_pbt or0; sym => fsteps_nogrp; ftactic =>
        apply wp_store64_pbt or1; sym => fsteps_nogrp; ftactic =>
        apply wp_store64_imm_pbt or2; sym => fsteps_nogrp; ftactic =>
        apply wp_store64_imm_pbt or3
        apply hQ 1#64 st _ (Or.inl rfl) hWf (pbtArenaExtends_refl st)
          ⟨fun h => absurd h (by decide), fun h0 => by omega⟩ (fun h0 => by omega)
          (fun _ _ => rfl) _ (fun h => absurd rfl h)
        intro _; exact ⟨hbPos, by unfold pbtDivArenaBound; omega, rz, ra,
          pbt_divrem_zero_inArena hWf,
          ⟨hInA.1, pbtNumWf_mk hInA.2.1 hInA.2.2.1 (by omega) (fun _ => rfl)
            hInA.2.2.2.2.2.1 hInA.2.2.2.2.2.2⟩, rfl, rfl, by dsimp [rz]; omega, haLenLeB,
          by change pbtLimbsVal (pbtNumSlice st.limbs rz) = va / vb
             simp [pbtNumSlice, rz, pbtLimbsVal, Nat.div_eq_of_lt hLt],
          by change pbtLimbsVal (pbtNumSlice st.limbs ra) = va % vb
             exact (Nat.mod_eq_of_lt hLt).symm,
          fperm% (sep_eq_to_pred_pbt hRm (fperm% hmQR : (_ ⋆ Eq mR) _))⟩
      · ftactic =>
        have hCapSub :
            (BitVec.ofNat 64 st.cap - BitVec.ofNat 64 st.len).toNat = st.cap - st.len := by
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hStLen64, hStCap64]; exact hLenLeCap),
            hStCap64, hStLen64]
        exact hRet5 hbPos fun ⟨_, _, hRm⟩ => by
          unfold pbtDivArenaBound at hRm
          have : (1 : BitVec 64).toNat = 1 := rfl; omega
      · ftactic =>
        have hEq : va = vb := by
          have hz := pbt_intSign_bv_eq0 (by assumption :
            BitVec.ofInt 64 (pbtIntSign ((va : Int) - (vb : Int))) = 0#64); omega
        have hCapSub :
            (BitVec.ofNat 64 st.cap - BitVec.ofNat 64 st.len).toNat = st.cap - st.len := by
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hStLen64, hStCap64]; exact hLenLeCap),
            hStCap64, hStLen64]
        have hFit1 : 1 ≤ st.cap - st.len := by
          have h1Bv : (1 : BitVec 64).toNat = 1 := rfl; omega
        obtain ⟨hWf1, hExt1, hInQ1, hInR1, hQV1, hRV1⟩ := pbt_divrem_eq1_branch hWf hFit1
        let st1 : PbtArenaState := ⟨st.limbs.set st.len 1, st.len + 1, st.cap⟩
        let rq : PbtNumModel := ⟨st.len, 1, 0, 0⟩; let rr : PbtNumModel := ⟨st.len + 1, 0, 0, 0⟩
        obtain ⟨okL, hmL⟩ := pbtU64ArrayAt_store 1 (by decide) (i := st.len) (by omega)
          (fperm% hmAr0 : (PbtU64ArrayAt limbsPtr st.limbs ⋆ _) m)
        rw [show limbsPtr + BitVec.ofNat 64 (8 * st.len) =
          limbsPtr + BitVec.ofNat 64 st.len * (8 : BitVec 64) by
            rw [bv64_mul8_pbt, hStLen64]] at okL hmL
        obtain ⟨okLen, hmLen⟩ := pbt_arenaLimbsAt_store_len
          (st := ⟨st.limbs.set st.len 1, st.len, st.cap⟩) (st.len + 1) hWf1 (by fperm hmL)
        have hLen1Bv : BitVec.ofNat 64 st.len + 1#64 = BitVec.ofNat 64 (st.len + 1) :=
          BitVec.eq_of_toNat_eq (by rw [bv64_add1_toNat_pbt (by omega), hStLen64,
            bv64_ofNat_toNat_pbt (by omega)])
        obtain ⟨oq0, oq1, oq2, oq3, hmQ⟩ := pbtNumSlot_store rq (by dsimp [rq]; omega)
          (by dsimp [rq]; omega) (by dsimp [rq]; omega) (by dsimp [rq]; omega)
          (fperm% hmLen : (PbtNumSlot outQPtr ⋆ _) _)
        obtain ⟨or0, or1, or2, or3, hmQR⟩ := pbtNumSlot_store rr (by dsimp [rr]; omega)
          (by dsimp [rr]; omega) (by dsimp [rr]; omega) (by dsimp [rr]; omega)
          (fperm% hmQ : (PbtNumSlot outRPtr ⋆ _) _)
        clear hmL hmLen hmQ
        apply wp_store64_imm_pbt okL; sym => fsteps_nogrp; ftactic =>
        change wp _ _ _ (Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 st.len + 1#64)) _ _) _
        rw [hLen1Bv]; apply wp_store64_pbt okLen; sym => fsteps_nogrp; ftactic =>
        apply wp_store64_pbt oq0; sym => fsteps_nogrp; ftactic =>
        apply wp_store64_imm_pbt oq1; sym => fsteps_nogrp; ftactic =>
        apply wp_store64_imm_pbt oq2; sym => fsteps_nogrp; ftactic =>
        apply wp_store64_imm_pbt oq3; sym => fsteps_nogrp; ftactic =>
        change wp _ _ _ (Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 st.len + 1#64)) _ _) _
        rw [hLen1Bv]; apply wp_store64_pbt or0; sym => fsteps_nogrp; ftactic =>
        apply wp_store64_imm_pbt or1; sym => fsteps_nogrp; ftactic =>
        apply wp_store64_imm_pbt or2; sym => fsteps_nogrp; ftactic =>
        apply wp_store64_imm_pbt or3
        apply hQ 1#64 st1 _ (Or.inl rfl) hWf1 hExt1
          ⟨fun h => absurd h (by decide), fun h0 => by omega⟩ (fun h0 => by omega)
          (fun _ _ => rfl) _ (fun h => absurd rfl h)
        intro _; exact ⟨hbPos, by dsimp [st1]; unfold pbtDivArenaBound; omega, rq, rr, hInQ1, hInR1,
          rfl, rfl, by dsimp [rq]; omega, by dsimp [rr]; omega,
          by change pbtLimbsVal (pbtNumSlice st1.limbs rq) = va / vb
             rw [hQV1, hEq, Nat.div_self hvbPos],
          by change pbtLimbsVal (pbtNumSlice st1.limbs rr) = va % vb
             rw [hRV1, hEq, Nat.mod_self],
          fperm% (sep_eq_to_pred_pbt hRm (fperm% hmQR : (_ ⋆ Eq mR) _))⟩
      · ftactic =>
        exact hRet5 hbPos fun ⟨hA, _, _⟩ => by
          have : (0x0FFFFFFF : BitVec 64).toNat = pbtMaxCount := rfl; omega
      · ftactic =>
        exact hRet5 hbPos fun ⟨_, hB, _⟩ => by
          have : (0x0FFFFFFF : BitVec 64).toNat = pbtMaxCount := rfl; omega
      · ftactic =>
        have hALeSt := hInA.1; have hBLeSt := hInB.1
        have hCapSub :
            (BitVec.ofNat 64 st.cap - BitVec.ofNat 64 st.len).toNat = st.cap - st.len := by
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hStLen64, hStCap64]; exact hLenLeCap),
            hStCap64, hStLen64]
        have hNeedNat : (BitVec.ofNat 64 a.len + BitVec.ofNat 64 b.len + 1#64).toNat =
            a.len + b.len + 1 := by
          have h1 : (BitVec.ofNat 64 a.len + BitVec.ofNat 64 b.len).toNat = a.len + b.len := by
            rw [BitVec.toNat_add, hAL64, hBL64, Nat.mod_eq_of_lt (by omega)]
          rw [BitVec.toNat_add, h1, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        exact hRet5 hbPos fun ⟨_, _, hRm⟩ => by
          unfold pbtDivArenaBound at hRm
          have h1 : (1 : BitVec 64).toNat = 1 := rfl; c0_grind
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
        have h1 : (1 : BitVec 64).toNat = 1 := rfl; c0_grind
      have hROffBv : BitVec.ofNat 64 st.len + BitVec.ofNat 64 a.len =
          BitVec.ofNat 64 (st.len + a.len) := BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_add, hStLen64, hAL64, Nat.mod_eq_of_lt (by omega),
          bv64_ofNat_toNat_pbt (by omega)])
      have hROff64 := bv64_ofNat_toNat_pbt (n := st.len + a.len) (by omega)
      clear hRet5 hArrRo hARo hBRo
      rw [hROffBv]; apply wp_call_of_spec; apply hCore
      dsimp only [vals, Arg.val, brepPbtDivremCoreLoopSpec]
      refine ⟨st.limbs, a, b, array64 arenaPtr [limbsPtr, BitVec.ofNat 64 st.len,
        BitVec.ofNat 64 st.cap, tmpPtr] ⋆ PbtNumSlot outQPtr ⋆ PbtNumSlot outRPtr ⋆ Eq mR,
        by omega, haPos, hbPos, by rw [hStLen64]; exact hALeSt, by rw [hStLen64]; exact hBLeSt,
        by rw [hROff64, hStLen64], by rw [hStLen64, hLimbsLen]; omega, hInA.2, hInB.2,
        by fperm hmAr0, fun m' hm' => ⟨pbtNumRoAt_lift (fperm% hm' : (_ ⋆ Eq mR) m') hARoR,
          pbtNumRoAt_lift (fperm% hm' : (_ ⋆ Eq mR) m') hBRoR⟩, ?_⟩
      intro rlen pL mlP hPLen hRlLe hPrefP hQBdP hRBdP hRTopP hDivP hRLtP hPM
      rw [hStLen64] at hPrefP hQBdP hDivP
      rw [hROff64] at hRBdP hRTopP hDivP hRLtP
      clear hmAr0 hmEq0 hm0
      floop_inv
        (inv := fun (qlen, ()) mlQ => mlQ = mlP ∧ qlen.toNat ≤ a.len ∧
          pbtLimbsVal ((pL.drop st.len).take qlen.toNat) =
            pbtLimbsVal ((pL.drop st.len).take a.len))
        (μ := fun (qlen, ()) => qlen.toNat)
      · fjump; exact ⟨rfl, by rw [hAL64]; exact Nat.le_refl _, by rw [hAL64]⟩
      · rename_i ihQ hQlLe hQlVal
        apply wp_join_group (ts := []) (P := fun () mlE => mlE = mlP ∧
          (qlen.toNat = 0 ∨ 0 < pL.getD (st.len + qlen.toNat - 1) 0))
        · rintro _Jq ⟨⟩ mlE ⟨rfl, hQTopOr0⟩
          have hQWf : PbtNumWf pL ⟨st.len, qlen.toNat, 0, 0⟩ :=
            pbtNumWf_mk (by omega) (by omega) (by omega) (fun _ => rfl)
              (fun j hj => hQBdP j (by omega)) fun hp => by
                rcases hQTopOr0 with h0 | hp'
                · omega
                · exact hp'
          have hRWf : PbtNumWf pL ⟨st.len + a.len, rlen, 0, 0⟩ :=
            pbtNumWf_mk (by omega) (by omega) (by omega) (fun _ => rfl) hRBdP hRTopP
          have hQlBvEq : qlen = BitVec.ofNat 64 qlen.toNat :=
            BitVec.eq_of_toNat_eq (by rw [bv64_ofNat_toNat_pbt (by omega)])
          have hRl64 := bv64_ofNat_toNat_pbt (n := rlen) (by omega)
          let rq : PbtNumModel := ⟨st.len, qlen.toNat, 0, 0⟩
          obtain ⟨oq0, oq1, oq2, oq3, hmQ⟩ := pbtNumSlot_store rq
            (by dsimp [rq]; omega) (by dsimp [rq]; omega) (by dsimp [rq]; omega)
            (by dsimp [rq]; omega) (fperm% hPM : (PbtNumSlot outQPtr ⋆ _) mlE)
          obtain ⟨maR, mbR, huR, hdjR, ⟨wsR, hwsR, harrR⟩, hmbR⟩ := sep_iff.mp
            (fperm% hmQ : (PbtNumSlot outRPtr ⋆ _) _)
          match wsR, hwsR, harrR with
          | [w0, w1, w2, w3], _, harrR =>
            rw [array64_four_eq_pbt] at harrR
            have hR0 : ((cell64 outRPtr w0 ⋆ cell64 (outRPtr + 8#64) w1 ⋆
                cell64 (outRPtr + 16#64) w2 ⋆ cell64 (outRPtr + 24#64) w3) ⋆ _) _ :=
              sep_iff.mpr ⟨maR, mbR, huR, hdjR, harrR, hmbR⟩
            obtain ⟨or0, hmR1⟩ := store_cell64 (BitVec.ofNat 64 (st.len + a.len))
              (fperm% hR0 : (cell64 outRPtr w0 ⋆ _) _)
            obtain ⟨or1, hmR2⟩ := store_cell64 (BitVec.ofNat 64 rlen)
              (fperm% hmR1 : (cell64 (outRPtr + 8#64) w1 ⋆ _) _)
            obtain ⟨or2, hmR3⟩ := store_cell64 0#64
              (fperm% hmR2 : (cell64 (outRPtr + 16#64) w2 ⋆ _) _)
            obtain ⟨or3, hmR4⟩ := store_cell64 0#64
              (fperm% hmR3 : (cell64 (outRPtr + 24#64) w3 ⋆ _) _)
            have hDivQ : pbtLimbsVal ((pL.drop st.len).take qlen.toNat) * vb +
                pbtLimbsVal ((pL.drop (st.len + a.len)).take rlen) = va := by
              rw [hQlVal]; exact hDivP
            have hDM := nat_div_mod_unique hDivQ hRLtP
            have hmR4Hide := pbt_div_hide hmR4
            clear hR0 hmQ hmR1 hmR2 hmR3 hmR4 hPM
            apply wp_store64_pbt oq0; sym => fsteps_nogrp; ftactic =>
            rw [hQlBvEq]; apply wp_store64_pbt oq1; sym => fsteps_nogrp; ftactic =>
            apply wp_store64_imm_pbt oq2; sym => fsteps_nogrp; ftactic =>
            apply wp_store64_imm_pbt oq3; sym => fsteps_nogrp; ftactic =>
            apply wp_store64_pbt or0; sym => fsteps_nogrp; ftactic =>
            apply wp_store64_pbt or1; sym => fsteps_nogrp; ftactic =>
            apply wp_store64_imm_pbt or2; sym => fsteps_nogrp; ftactic =>
            apply wp_store64_imm_pbt or3; sym => fsteps_nogrp; ftactic =>
            apply wp_join_group (ts := []) (P := fun () mlF => Q (1#64, ()) mlF)
            · rintro _Jc ⟨⟩ mlF hFin; exact hFin
            · intro Jc hJc; sym =>
                fsteps_nogrp
                · ftactic =>
                  have hRl0 : rlen = 0 := bv64_eq0_nat (by omega) (by assumption)
                  let newLen := st.len + qlen.toNat
                  have hWf' : ({ limbs := pL, len := newLen, cap := st.cap } : PbtArenaState).Wf :=
                    ⟨by dsimp [newLen]; omega, hCapLeMax, by rw [hPLen, hLimbsLen], fun i hi => by
                      dsimp [newLen] at hi
                      by_cases hlt : i < st.len
                      · rw [hPrefP i hlt]; exact hWf.2.2.2 i hlt
                      · have := hQBdP (i - st.len) (by omega)
                        rwa [show st.len + (i - st.len) = i by omega] at this⟩
                  have hExt' : st.Extends ⟨pL, newLen, st.cap⟩ :=
                    ⟨rfl, by dsimp [newLen]; omega, hPrefP⟩
                  have hNLBv : BitVec.ofNat 64 st.len + BitVec.ofNat 64 qlen.toNat =
                      BitVec.ofNat 64 newLen := BitVec.eq_of_toNat_eq (by
                    rw [BitVec.toNat_add, hStLen64, bv64_ofNat_toNat_pbt (by omega),
                      Nat.mod_eq_of_lt (by omega), bv64_ofNat_toNat_pbt (by dsimp [newLen]; omega)])
                  have hmR4 := pbt_div_unhide hmR4Hide
                  obtain ⟨okLen, hmLen⟩ := pbt_arenaLimbsAt_store_len
                    (st := ⟨pL, st.len, st.cap⟩) newLen hWf' (fperm% hmR4)
                  obtain ⟨okR0', hmR0'⟩ := store_cell64 (BitVec.ofNat 64 newLen)
                    (fperm% hmLen : (cell64 outRPtr _ ⋆ _) _)
                  rw [hRl0] at hmR0'
                  have hmFin : (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr ⟨pL, newLen, st.cap⟩ ⋆
                      PbtNumAt outQPtr rq ⋆ PbtNumAt outRPtr ⟨newLen, 0, 0, 0⟩ ⋆ R) _ :=
                    pbt_divrem_pack_outR hRm (by dsimp [newLen]; omega) (by decide) (fperm% hmR0')
                  clear hmR4 hmLen hmR0' hmR4Hide
                  rw [hNLBv]; apply wp_store64_pbt okLen; sym => fsteps_nogrp; ftactic =>
                  rw [hNLBv]; apply wp_store64_pbt okR0'; apply hJc
                  apply hQ 1#64 ⟨pL, newLen, st.cap⟩ _ (Or.inl rfl) hWf' hExt'
                    ⟨fun h => absurd h (by decide), fun h0 => by omega⟩ (fun h0 => by omega)
                    (fun _ _ => rfl) _ (fun h => absurd rfl h)
                  intro _
                  have hR0Val : pbtLimbsVal (pbtNumSlice pL ⟨newLen, 0, 0, 0⟩) = va % vb := by
                    rw [hRl0] at hDM
                    simpa [pbtNumSlice, pbtLimbsVal] using hDM.2
                  exact ⟨hbPos, by dsimp [newLen]; unfold pbtDivArenaBound; omega, rq,
                    ⟨newLen, 0, 0, 0⟩, ⟨by dsimp [rq, newLen]; omega, hQWf⟩,
                    pbt_divrem_zero_inArena hWf', rfl, rfl, hQlLe, Nat.zero_le _,
                    hDM.1, hR0Val, by rw [hRl0]; exact hmFin⟩
                · ftactic =>
                  let newLen := st.len + a.len + rlen
                  have hWf' : ({ limbs := pL, len := newLen, cap := st.cap } : PbtArenaState).Wf :=
                    ⟨by dsimp [newLen]; omega, hCapLeMax, by rw [hPLen, hLimbsLen], fun i hi => by
                      dsimp [newLen] at hi
                      by_cases hlt1 : i < st.len
                      · rw [hPrefP i hlt1]; exact hWf.2.2.2 i hlt1
                      · by_cases hlt2 : i < st.len + a.len
                        · have := hQBdP (i - st.len) (by omega)
                          rwa [show st.len + (i - st.len) = i by omega] at this
                        · have := hRBdP (i - (st.len + a.len)) (by omega)
                          rwa [show st.len + a.len + (i - (st.len + a.len)) = i by omega] at this⟩
                  have hExt' : st.Extends ⟨pL, newLen, st.cap⟩ :=
                    ⟨rfl, by dsimp [newLen]; omega, hPrefP⟩
                  have hNLBv : BitVec.ofNat 64 (st.len + a.len) + BitVec.ofNat 64 rlen =
                      BitVec.ofNat 64 newLen := BitVec.eq_of_toNat_eq (by
                    rw [BitVec.toNat_add, hROff64, hRl64, Nat.mod_eq_of_lt (by omega),
                      bv64_ofNat_toNat_pbt (by dsimp [newLen]; omega)])
                  have hmR4 := pbt_div_unhide hmR4Hide
                  obtain ⟨okLen, hmLen⟩ := pbt_arenaLimbsAt_store_len
                    (st := ⟨pL, st.len, st.cap⟩) newLen hWf' (fperm% hmR4)
                  have hmFin : (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr ⟨pL, newLen, st.cap⟩ ⋆
                      PbtNumAt outQPtr rq ⋆ PbtNumAt outRPtr ⟨st.len + a.len, rlen, 0, 0⟩ ⋆ R) _ :=
                    pbt_divrem_pack_outR hRm (by omega) (by omega) (fperm% hmLen)
                  clear hmR4 hmLen hmR4Hide
                  rw [hNLBv]; apply wp_store64_pbt okLen; apply hJc
                  apply hQ 1#64 ⟨pL, newLen, st.cap⟩ _ (Or.inl rfl) hWf' hExt'
                    ⟨fun h => absurd h (by decide), fun h0 => by omega⟩ (fun h0 => by omega)
                    (fun _ _ => rfl) _ (fun h => absurd rfl h)
                  intro _
                  exact ⟨hbPos, by dsimp [newLen]; unfold pbtDivArenaBound; omega, rq,
                    ⟨st.len + a.len, rlen, 0, 0⟩, ⟨by dsimp [rq, newLen]; omega, hQWf⟩,
                    ⟨by dsimp [newLen]; omega, hRWf⟩, rfl, rfl, hQlLe, hRlLe,
                    hDM.1, hDM.2, hmFin⟩
        · intro Jq hJq; sym =>
            fsteps_nogrp
            · ftactic =>
              have hQlPos : 0 < qlen.toNat := by omega
              have hTopIdx : st.len + (qlen.toNat - 1) < pL.length := by omega
              have hAddr : (BitVec.ofNat 64 st.len + qlen - 1#64).toNat =
                  st.len + (qlen.toNat - 1) := by
                have h1 : (BitVec.ofNat 64 st.len + qlen).toNat = st.len + qlen.toNat := by
                  rw [BitVec.toNat_add, hStLen64, Nat.mod_eq_of_lt (by omega)]
                have h1Bv : (1#64 : BitVec 64).toNat = 1 := rfl
                rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h1, h1Bv]; omega), h1, h1Bv]
                omega
              have hLdTop : loadVal mlP i64 (limbsPtr +
                  (BitVec.ofNat 64 st.len + qlen - 1#64) * (8 : BitVec 64)) =
                  some (BitVec.ofNat 64 (pL[st.len + (qlen.toNat - 1)]'hTopIdx)) := by
                rw [bv64_mul8_pbt, hAddr]; exact pbtU64ArrayAt_load hTopIdx hPM
              have hTopLt64 : pL[st.len + (qlen.toNat - 1)]'hTopIdx < 2 ^ 64 := by
                have := hQBdP (qlen.toNat - 1) (by omega)
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hTopIdx,
                  Option.getD_some] at this; omega
              apply wp_load64_pbt hLdTop; sym =>
                fsteps_nogrp
                · ftactic =>
                  have hSub : (qlen - 1).toNat = qlen.toNat - 1 := bv64_sub1_toNat_pbt hQlPos
                  omega
                · ftactic =>
                  have hSub : (qlen - 1).toNat = qlen.toNat - 1 := bv64_sub1_toNat_pbt hQlPos
                  have hTop0 := bv64_eq0_nat hTopLt64 (by assumption)
                  refine ⟨rfl, by omega, ?_⟩; rw [hSub]
                  have htr := pbtLimbsVal_trim_zero (xs := pL.drop st.len) (k := qlen.toNat - 1)
                    (by rw [List.length_drop, hPLen, hLimbsLen]; omega)
                    (by rw [List.getElem_drop]; exact hTop0)
                  rw [show qlen.toNat - 1 + 1 = qlen.toNat by omega] at htr; rwa [← htr]
                · ftactic =>
                  have hTopNz := bv64_ne0_pos (by assumption : BitVec.ofNat 64 _ ≠ 0#64)
                  refine ⟨rfl, Or.inr ?_⟩
                  rw [show st.len + qlen.toNat - 1 = st.len + (qlen.toNat - 1) by omega,
                    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hTopIdx]
                  exact hTopNz
            · ftactic =>
              have h0Bv : (0 : BitVec 64).toNat = 0 := rfl; exact ⟨rfl, Or.inl (by omega)⟩

public theorem brep_pbt_bi_divexact_wp (Γ : Env)
    (hDivRem : Γ.Has "brep_pbt_bi_divrem_mag" brepPbtBiDivremMagSpec) :
    ∀ xs m Q X, brepPbtBiDivexactSpec xs m Q X →
      Func.wp Γ brep_pbt_bi_divexact.body xs m Q X := by
  dsimp [brep_pbt_bi_divexact]
  rintro ⟨arenaPtr, aPtr, bPtr, outQPtr, ⟨⟩⟩ m Q X
    ⟨limbsPtr, tmpPtr, st, a, b, R, hInA, hInB, hm0, hRoR, hQ⟩
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
    (fperm% hm0 : ((PbtArenaPrefixAt arenaPtr limbsPtr tmpPtr st 2 ⋆ PbtNumSlot outQPtr) ⋆ R) m)
  have hmEq0 : (PbtArenaPrefixAt arenaPtr limbsPtr tmpPtr st 2 ⋆
      PbtNumSlot outQPtr ⋆ Eq mR) m := fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  obtain ⟨hARoR, hBRoR⟩ := hRoR mR hRm
  have hARo := pbtNumRoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hARoR
  have hBRo := pbtNumRoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hBRoR
  have hSp0 := pbt_arenaPrefix2_open (fperm% hmEq0 : (PbtArenaPrefixAt _ _ _ _ 2 ⋆ _) m)
  obtain ⟨hWf, hmAr0⟩ := pbtArenaLimbsAt_open
    (fperm% hSp0 : (PbtArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
  have hLdTmp : loadVal m i64 (arenaPtr + 24#64) = some tmpPtr := by
    simpa using loadVal_array64 (i := 3) (by simp) (fperm% hmAr0 : (array64 arenaPtr _ ⋆ _) m)
  unfold Func.wp brep_pbt_bi_divexact_body
  apply wp_load64_pbt hBRo.2.2.2.2.2.1; sym =>
    fsteps_nogrp
    · ftactic =>
      have hb0 := bv64_eq0_nat hBRo.2.1 (by assumption)
      exact hQ 6#64 st m (Or.inr (Or.inr rfl)) hWf (pbtArenaExtends_refl st)
        (fun _ hEx => by omega)
        (fun hEx _ => by omega) (fun h => absurd h (by decide)) (fun _ => hm0)
    ftactic =>
    have hbPos := bv64_ne0_pos (by assumption : BitVec.ofNat 64 b.len ≠ 0#64)
    rw [bv64_idx32_0, bv64_idx32_k _ 1#64 32#64]
    apply wp_call_of_spec; apply hDivRem; dsimp only [vals, Arg.val, brepPbtBiDivremMagSpec]
    refine ⟨limbsPtr, tmpPtr, st, a, b, PbtNumSlot outQPtr ⋆ Eq mR, hInA, hInB,
      fperm% hSp0, fun m' hm' => ⟨pbtNumRoAt_lift (fperm% hm' : (_ ⋆ Eq mR) m') hARoR,
        pbtNumRoAt_lift (fperm% hm' : (_ ⋆ Eq mR) m') hBRoR⟩, ?_⟩
    intro rc st1 m1 hRc hWf1 hExt1 hRc6Iff _hB0 hTot h1 hFail1
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hNe1 : rc ≠ 1#64 := by assumption
        have hCl := pbt_arenaPrefix2_close (R := PbtNumSlot outQPtr ⋆ Eq mR) (fperm% (hFail1 hNe1))
        exact hQ rc st1 m1 hRc hWf1 hExt1
          (fun h6 hEx => by have := hRc6Iff.mp h6; omega)
          (fun _ hRm' => absurd (hTot hbPos hRm') hNe1)
          (fun h => absurd h hNe1)
          (fun _ => fperm% (sep_eq_to_pred_pbt hRm (fperm% hCl : (_ ⋆ Eq mR) m1)))
      ftactic =>
      have hRc1 : rc = 1#64 := by assumption
      subst hRc1
      obtain ⟨_, hSt1Le, q, r, hInQ, hInR, _, _, hQLenLe, _, hQDiv, hRMod, hmOk⟩ := h1 rfl
      have hQRo := pbtNumAt_to_ro (fperm% hmOk : (PbtNumAt tmpPtr q ⋆ _) m1)
      have hRRo := pbtNumAt_to_ro (fperm% hmOk : (PbtNumAt (tmpPtr + 32#64) r ⋆ _) m1)
      have hQSl := pbtNumAt_to_slot_sep (fperm% hmOk : (PbtNumAt tmpPtr q ⋆ _) m1)
      have hQRSl := pbtNumAt_to_slot_sep (fperm% hQSl : (PbtNumAt (tmpPtr + 32#64) r ⋆ _) m1)
      have hmPref1 := pbt_arenaPrefix2_close (R := PbtNumSlot outQPtr ⋆ Eq mR) (fperm% hQRSl)
      rw [bv64_idx32_k _ 1#64 32#64]
      apply wp_load64_pbt hRRo.2.2.2.2.2.1; sym =>
        fsteps_nogrp
        · ftactic =>
          have hrPos := bv64_ne0_pos (by assumption : BitVec.ofNat 64 r.len ≠ 0#64)
          have hrValPos : 0 < pbtLimbsVal (pbtNumSlice st1.limbs r) :=
            pbtNumVal_mag_pos hInR.2 hrPos
          have hNotDvd : ¬ (pbtNumVal st.limbs b ∣ pbtNumVal st.limbs a) := by
            intro hdvd
            have hNatDvd : pbtLimbsVal (pbtNumSlice st.limbs b) ∣
                pbtLimbsVal (pbtNumSlice st.limbs a) := by
              have h1 := Int.natAbs_dvd_natAbs.mpr hdvd
              have haAbs :
                  (pbtNumVal st.limbs a).natAbs = pbtLimbsVal (pbtNumSlice st.limbs a) := by
                unfold pbtNumVal; split <;> simp
              have hbAbs :
                  (pbtNumVal st.limbs b).natAbs = pbtLimbsVal (pbtNumSlice st.limbs b) := by
                unfold pbtNumVal; split <;> simp
              rwa [haAbs, hbAbs] at h1
            have hMod0 := Nat.mod_eq_zero_of_dvd hNatDvd
            omega
          exact hQ 6#64 st1 m1 (Or.inr (Or.inr rfl)) hWf1 hExt1
            (fun _ hEx => absurd hEx.2 hNotDvd)
            (fun hEx _ => absurd hEx.2 hNotDvd)
            (fun h => absurd h (by decide))
            (fun _ => fperm% (sep_eq_to_pred_pbt hRm (fperm% hmPref1 : (_ ⋆ Eq mR) m1)))
        ftactic =>
        have hr0 := bv64_eq0_nat hRRo.2.1 (by assumption)
        have hrVal0 : pbtLimbsVal (pbtNumSlice st1.limbs r) = 0 := by
          simp [pbtNumSlice, hr0, pbtLimbsVal]
        have hDivEq : pbtLimbsVal (pbtNumSlice st1.limbs q) *
            pbtLimbsVal (pbtNumSlice st.limbs b) = pbtLimbsVal (pbtNumSlice st.limbs a) := by
          rw [hQDiv]
          have := Nat.div_add_mod (pbtLimbsVal (pbtNumSlice st.limbs a))
            (pbtLimbsVal (pbtNumSlice st.limbs b))
          rw [← hRMod, hrVal0, Nat.add_zero, Nat.mul_comm] at this; exact this
        let rneg : Nat := if q.len = 0 then 0 else if a.neg = b.neg then 0 else 1
        let qf : PbtNumModel := ⟨q.off, q.len, rneg, 0⟩
        obtain ⟨ma, mb, hu', hdj', ⟨ws, hws, harr⟩, hmb⟩ := sep_iff.mp
          (fperm% hmPref1 : (PbtNumSlot outQPtr ⋆ _) m1)
        match ws, hws, harr with
        | [w0, w1, w2, w3], _, harr =>
          rw [array64_four_eq_pbt] at harr
          have h0 : ((cell64 outQPtr w0 ⋆ cell64 (outQPtr + 8#64) w1 ⋆
              cell64 (outQPtr + 16#64) w2 ⋆ cell64 (outQPtr + 24#64) w3) ⋆
              (PbtArenaPrefixAt arenaPtr limbsPtr tmpPtr st1 2 ⋆ Eq mR)) m1 :=
            sep_iff.mpr ⟨ma, mb, hu', hdj', harr, hmb⟩
          obtain ⟨ok0, hm1⟩ := store_cell64 (BitVec.ofNat 64 q.off)
            (fperm% h0 : (cell64 outQPtr w0 ⋆ _) m1)
          obtain ⟨ok1, hm2⟩ := store_cell64 (BitVec.ofNat 64 q.len)
            (fperm% hm1 : (cell64 (outQPtr + 8#64) w1 ⋆ _) _)
          obtain ⟨ok2, hm3⟩ := store_cell64 (BitVec.ofNat 64 rneg)
            (fperm% hm2 : (cell64 (outQPtr + 16#64) w2 ⋆ _) _)
          obtain ⟨ok3, hm4⟩ := store_cell64 0#64 (fperm% hm3 : (cell64 (outQPtr + 24#64) w3 ⋆ _) _)
          have hQRo1 : PbtNumRoAt tmpPtr q (storeMem m1 i64 outQPtr (BitVec.ofNat 64 q.off)) := by
            obtain ⟨ma', mb', hu'', hdj'', ⟨ws', hws', harr'⟩, hmb'⟩ := sep_iff.mp
              (fperm% hmOk : (PbtNumSlot outQPtr ⋆ _) m1)
            match ws', hws', harr' with
            | [v0, v1, v2, v3], _, harr' =>
              rw [array64_four_eq_pbt] at harr'
              obtain ⟨_, h1'⟩ := store_cell64 (BitVec.ofNat 64 q.off) (fperm% (sep_iff.mpr
                ⟨ma', mb', hu'', hdj'', harr', hmb'⟩) : (cell64 outQPtr v0 ⋆ _) m1)
              exact pbtNumAt_to_ro (fperm% h1')
          have hQRo2 : PbtNumRoAt tmpPtr q (storeMem (storeMem m1 i64 outQPtr
              (BitVec.ofNat 64 q.off)) i64 (outQPtr + 8#64) (BitVec.ofNat 64 q.len)) := by
            obtain ⟨ma', mb', hu'', hdj'', ⟨ws', hws', harr'⟩, hmb'⟩ := sep_iff.mp
              (fperm% hmOk : (PbtNumSlot outQPtr ⋆ _) m1)
            match ws', hws', harr' with
            | [v0, v1, v2, v3], _, harr' =>
              rw [array64_four_eq_pbt] at harr'
              obtain ⟨_, h1'⟩ := store_cell64 (BitVec.ofNat 64 q.off) (fperm% (sep_iff.mpr
                ⟨ma', mb', hu'', hdj'', harr', hmb'⟩) : (cell64 outQPtr v0 ⋆ _) m1)
              obtain ⟨_, h2'⟩ := store_cell64 (BitVec.ofNat 64 q.len)
                (fperm% h1' : (cell64 (outQPtr + 8#64) v1 ⋆ _) _)
              exact pbtNumAt_to_ro (fperm% h2')
          have hARo2 := pbtNumRoAt_lift (fperm% hm2 : (_ ⋆ Eq mR) _) hARoR
          have hBRo2 := pbtNumRoAt_lift (fperm% hm2 : (_ ⋆ Eq mR) _) hBRoR
          have hValMul : pbtNumVal st1.limbs qf * pbtNumVal st.limbs b = pbtNumVal st.limbs a := by
            unfold pbtNumVal; dsimp only [qf, rneg]
            by_cases hq0 : q.len = 0
            · have hqV0 : pbtLimbsVal (pbtNumSlice st1.limbs q) = 0 := by
                simp [pbtNumSlice, hq0, pbtLimbsVal]
              rw [hqV0, Nat.zero_mul] at hDivEq
              have haV0 : pbtLimbsVal (pbtNumSlice st.limbs a) = 0 := hDivEq.symm
              simp only [hq0, ↓reduceIte, show (0 = 1) = False by decide, pbtNumSlice,
                List.take_zero, pbtLimbsVal, Int.ofNat_zero, Int.zero_mul]
              change 0 = if a.neg = 1 then -(pbtLimbsVal (pbtNumSlice st.limbs a) : Int)
                else (pbtLimbsVal (pbtNumSlice st.limbs a) : Int)
              rw [haV0]; split <;> rfl
            · simp only [hq0, ↓reduceIte]
              have hqSl : pbtNumSlice st1.limbs ⟨q.off, q.len, if a.neg = b.neg then 0 else 1, 0⟩
                  = pbtNumSlice st1.limbs q := rfl
              rw [hqSl]; have haN := hInA.2.2.2.1; have hbN := hInB.2.2.2.1
              rcases (by omega : a.neg = 0 ∨ a.neg = 1) with haE | haE <;>
              rcases (by omega : b.neg = 0 ∨ b.neg = 1) with hbE | hbE <;>
                simp [haE, hbE, ← hDivEq, Int.natCast_mul, Int.neg_mul, Int.mul_neg]
          have hZbNe0 : pbtNumVal st.limbs b ≠ 0 := fun h0 => by
            have := (pbtNumVal_eq_zero_iff hInB.2).mp h0; omega
          have hValDiv : pbtNumVal st1.limbs qf = pbtNumVal st.limbs a / pbtNumVal st.limbs b := by
            rw [← hValMul, Int.mul_ediv_cancel _ hZbNe0]
          have hmOut : (PbtNumAt outQPtr qf ⋆
              PbtArenaPrefixAt arenaPtr limbsPtr tmpPtr st1 2 ⋆ Eq mR)
              (storeMem (storeMem (storeMem (storeMem m1 i64 outQPtr (BitVec.ofNat 64 q.off))
                i64 (outQPtr + 8#64) (BitVec.ofNat 64 q.len))
                i64 (outQPtr + 16#64) (BitVec.ofNat 64 rneg))
                i64 (outQPtr + 24#64) 0#64) := by
            have hmA : (array64 outQPtr [BitVec.ofNat 64 q.off, BitVec.ofNat 64 q.len,
                BitVec.ofNat 64 rneg, 0#64] ⋆
                (PbtArenaPrefixAt arenaPtr limbsPtr tmpPtr st1 2 ⋆ Eq mR))
                (storeMem (storeMem (storeMem (storeMem m1 i64 outQPtr (BitVec.ofNat 64 q.off))
                  i64 (outQPtr + 8#64) (BitVec.ofNat 64 q.len))
                  i64 (outQPtr + 16#64) (BitVec.ofNat 64 rneg))
                  i64 (outQPtr + 24#64) 0#64) := by
              rw [array64_four_eq_pbt]; exact fperm% hm4
            obtain ⟨mA, mB, hu4, hdj4, hA4, hB4⟩ := sep_iff.mp hmA
            have hmOut0 : (PbtNumAt outQPtr qf ⋆
                (PbtArenaPrefixAt arenaPtr limbsPtr tmpPtr st1 2 ⋆ Eq mR))
                (storeMem (storeMem (storeMem (storeMem m1 i64 outQPtr (BitVec.ofNat 64 q.off))
                  i64 (outQPtr + 8#64) (BitVec.ofNat 64 q.len))
                  i64 (outQPtr + 16#64) (BitVec.ofNat 64 rneg))
                  i64 (outQPtr + 24#64) 0#64) :=
              sep_iff.mpr ⟨mA, mB, hu4, hdj4, ⟨hQRo.1, hQRo.2.1,
                by dsimp [qf, rneg]; split <;> (try split) <;> omega,
                by dsimp [qf]; omega, hA4⟩, hB4⟩
            exact fperm% hmOut0
          clear h0 hm1 hm2 hm3 hm4
          rw [bv64_idx32_0]; apply wp_load64_pbt hQRo.2.2.2.2.1
          sym => fsteps_nogrp; ftactic =>
          apply wp_store64_pbt ok0; sym => fsteps_nogrp; ftactic =>
          rw [bv64_idx32_0]; apply wp_load64_pbt hQRo1.2.2.2.2.2.1
          sym => fsteps_nogrp; ftactic =>
          apply wp_store64_pbt ok1; sym => fsteps_nogrp; ftactic =>
          apply wp_join_group (ts := []) (P := fun () mlF =>
            mlF = storeMem (storeMem (storeMem m1 i64 outQPtr (BitVec.ofNat 64 q.off))
              i64 (outQPtr + 8#64) (BitVec.ofNat 64 q.len))
              i64 (outQPtr + 16#64) (BitVec.ofNat 64 rneg))
          · rintro _Js ⟨⟩ mlF rfl
            sym => fsteps_nogrp; ftactic =>
            apply wp_store64_imm_pbt ok3
            apply hQ 1#64 st1 _ (Or.inl rfl) hWf1 hExt1 (fun h => absurd h (by decide))
              (fun _ _ => rfl) _ (fun h => absurd rfl h)
            intro _
            exact ⟨⟨hbPos, ⟨pbtNumVal st1.limbs qf, by rw [Int.mul_comm, hValMul]⟩⟩, hSt1Le, qf,
              ⟨hInQ.1, ⟨hInQ.2.1, hInQ.2.2.1,
                by dsimp [qf, rneg]; split <;> (try split) <;> omega,
                fun h0 => by dsimp [qf, rneg] at h0 ⊢; simp [h0],
                hInQ.2.2.2.2.2.1, hInQ.2.2.2.2.2.2⟩⟩, hQLenLe, hValMul, hValDiv,
              fperm% (sep_eq_to_pred_pbt hRm (fperm% hmOut : (_ ⋆ Eq mR) _))⟩
          · intro Js hJs; sym => fsteps_nogrp; ftactic =>
            rw [bv64_idx32_0]; apply wp_load64_pbt hQRo2.2.2.2.2.2.1
            sym =>
              fsteps_nogrp
              · ftactic =>
                have hq0 := bv64_eq0_nat hQRo.2.1 (by assumption)
                have hrn0 : BitVec.ofNat 64 rneg = 0#64 := by dsimp [rneg]; simp [hq0]
                apply wp_store64_imm_pbt ok2; apply hJs; rw [hrn0]; rfl
              · ftactic =>
                have hqPos := bv64_ne0_pos (by assumption : BitVec.ofNat 64 q.len ≠ 0#64)
                have hXorEq : (BitVec.ofNat 64 a.neg ^^^ BitVec.ofNat 64 b.neg) =
                    BitVec.ofNat 64 rneg := BitVec.eq_of_toNat_eq (by
                  rw [bv64_xor01_toNat hInA.2.2.2.1 hInB.2.2.2.1]
                  dsimp [rneg]; simp only [Nat.ne_of_gt hqPos, ↓reduceIte, BitVec.toNat_ofNat]
                  rw [Nat.mod_eq_of_lt (by split <;> omega)])
                apply wp_load64_pbt hARo2.2.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
                apply wp_load64_pbt hBRo2.2.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
                rw [hXorEq]; apply wp_store64_pbt ok2; apply hJs; rfl

/-! ## 5. `#assert_std3` Guards (`100%` of Public Theorems) -/

#assert_std3 pbt_numSlots_split2
#assert_std3 pbt_numSlots_join2
#assert_std3 pbt_numSlots_split4
#assert_std3 pbt_numSlots_join4
#assert_std3 pbt_arenaPrefix2_open
#assert_std3 pbt_arenaPrefix2_close
#assert_std3 pbt_arenaPrefix4_open
#assert_std3 pbt_arenaPrefix4_close
#assert_std3 pbtNumWf_mk
#assert_std3 pbt_pow_base_eq
#assert_std3 pbt_limb_load_bv
#assert_std3 pbt_limb_store_bv
#assert_std3 pbt_arenaLimbsAt_store_len
#assert_std3 pbt_u64ArrayAt_to_ro
#assert_std3 brep_pbt_divrem_shl1_wp
#assert_std3 brep_pbt_divrem_sub_trim_wp
#assert_std3 brep_pbt_divrem_core_loop_wp
#assert_std3 brep_pbt_bi_divrem_mag_wp
#assert_std3 brep_pbt_bi_divexact_wp

end LeanQbe.T.Examples.BRep.Proofs
