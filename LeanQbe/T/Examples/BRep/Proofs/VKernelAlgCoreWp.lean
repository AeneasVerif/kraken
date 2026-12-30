/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgWpBase
import LeanQbe.T.Logic.FrameCalc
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
# FrameCalc V2.10 Core Multi-Limb Arithmetic WP Proofs for Stage V2 `NativeBRepVKernelAlg`
  (`BRep/Proofs/VKernelAlgCoreWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100% #assert_std3`) WP proofs for:
- `brep_vkalg_mag_add_wp` (fn 5)
- `brep_vkalg_mag_sub_wp` (fn 6)
- `brep_vkalg_bi_add_sub_wp` (fn 7)
- `brep_vkalg_bi_mul_wp` (fn 8)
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

/-! ## 1. Multi-Limb Arithmetic & BitVec Helpers -/

public theorem vkAlg_bv64_add1_toNat {x : BitVec 64} (hx : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hx]

public theorem vkAlg_bv64_mask32_toNat (x : BitVec 64) :
    (x &&& 0xFFFFFFFF#64).toNat = x.toNat % vkAlgLimbBase := by
  have h1 : (0xFFFFFFFF#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 32 - 1) := by decide
  rw [h1, BitVec.toNat_and, BitVec.toNat_ofNat]
  change x.toNat &&& (2 ^ 32 - 1) = x.toNat % 2 ^ 32
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 32

public theorem vkAlg_bv64_shr32_toNat (x : BitVec 64) :
    (x >>> 32#64).toNat = x.toNat / vkAlgLimbBase := by
  have h1 : (x >>> 32#64).toNat = x.toNat >>> 32 := by simp
  rw [h1]; exact Nat.shiftRight_eq_div_pow x.toNat 32

public theorem vkAlg_bv64_and1_toNat (x : BitVec 64) :
    (x &&& 1#64).toNat = x.toNat % 2 := by
  rw [BitVec.toNat_and]
  change x.toNat &&& (2 ^ 1 - 1) = x.toNat % 2 ^ 1
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 1

public theorem vkAlg_bv64_xor01_toNat {a b : Nat} (ha : a ≤ 1) (hb : b ≤ 1) :
    (BitVec.ofNat 64 a ^^^ BitVec.ofNat 64 b).toNat = if a = b then 0 else 1 := by
  have ha' : a = 0 ∨ a = 1 := by omega
  have hb' : b = 0 ∨ b = 1 := by omega
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> decide

public theorem vkAlgLimbsVal_take_succ {xs : List Nat} {k : Nat} (hk : k < xs.length) :
    vkAlgLimbsVal (xs.take (k + 1)) =
      vkAlgLimbsVal (xs.take k) + vkAlgLimbBase ^ k * (xs[k]'hk) := by
  rw [List.take_succ_eq_append_getElem hk, vkAlgLimbsVal_snoc,
    List.length_take_of_le (Nat.le_of_lt hk)]

public theorem vkAlgLimbsVal_take_ge {xs : List Nat} {k : Nat} (hk : xs.length ≤ k) :
    vkAlgLimbsVal (xs.take k) = vkAlgLimbsVal xs := by rw [List.take_of_length_le hk]

public theorem vkAlgLimbsVal_drop_take_set_hi {xs : List Nat} {base k v : Nat}
    (hbk : base + k < xs.length) :
    vkAlgLimbsVal (((xs.set (base + k) v).drop base).take (k + 1)) =
      vkAlgLimbsVal ((xs.drop base).take k) + vkAlgLimbBase ^ k * v := by
  have hlen : k < ((xs.set (base + k) v).drop base).length := by simp; omega
  rw [vkAlgLimbsVal_take_succ hlen]
  have htake : ((xs.set (base + k) v).drop base).take k = (xs.drop base).take k := by
    apply List.ext_getElem (by simp)
    intro j hj1 _; simp only [List.getElem_take, List.getElem_drop]
    have : j < k := by simp at hj1; omega
    rw [List.getElem_set_ne (by omega)]
  have hget : ((xs.set (base + k) v).drop base)[k]'hlen = v := by
    simp only [List.getElem_drop, List.getElem_set_self]
  rw [htake, hget]

public theorem vkAlgLimbsVal_slice_set {xs : List Nat} {base n idx v : Nat}
    (hbn : base + n ≤ xs.length) (hidx : idx < n) :
    vkAlgLimbsVal (((xs.set (base + idx) v).drop base).take n) +
      vkAlgLimbBase ^ idx * (xs[base + idx]'(by omega)) =
    vkAlgLimbsVal ((xs.drop base).take n) + vkAlgLimbBase ^ idx * v := by
  let sl := (xs.drop base).take n
  have hslLen : sl.length = n := by dsimp [sl]; simp; omega
  have hEq : ((xs.set (base + idx) v).drop base).take n = sl.set idx v := by
    apply List.ext_getElem (by simp [hslLen]; omega)
    intro j _ _; simp only [List.getElem_take, List.getElem_drop]
    by_cases hji : j = idx
    · subst hji; rw [List.getElem_set_self, List.getElem_set_self]
    · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (Ne.symm hji)]; simp [sl]
  have hsplit : ∀ (l : List Nat) (j : Nat) (hj : j < l.length) (u : Nat),
      vkAlgLimbsVal (l.set j u) + vkAlgLimbBase ^ j * l[j]'hj =
        vkAlgLimbsVal l + vkAlgLimbBase ^ j * u := by
    intro l; induction l with
    | nil => intro j hj; simp at hj
    | cons a rest ih =>
      intro j hj u
      cases j with
      | zero => simp only [List.set_cons_zero, vkAlgLimbsVal, Nat.pow_zero, Nat.one_mul,
          List.getElem_cons_zero]; omega
      | succ k =>
        simp only [List.set_cons_succ, vkAlgLimbsVal, List.getElem_cons_succ]
        have hk : k < rest.length := by simp at hj; omega
        have hmul := congrArg (vkAlgLimbBase * ·) (ih k hk u)
        rw [Nat.mul_add, Nat.mul_add] at hmul
        have hp : vkAlgLimbBase ^ (k + 1) = vkAlgLimbBase * vkAlgLimbBase ^ k := by
          rw [Nat.pow_succ, Nat.mul_comm]
        rw [hp, Nat.mul_assoc, Nat.mul_assoc]; omega
  have hgetSl : sl[idx]'(by rw [hslLen]; exact hidx) = xs[base + idx]'(by omega) := by simp [sl]
  rw [hEq, ← hgetSl]; exact hsplit sl idx (by rw [hslLen]; exact hidx) v

public theorem vkAlgLimbsVal_trim_zero {xs : List Nat} {k : Nat}
    (hk : k < xs.length) (hz : xs[k]'hk = 0) :
    vkAlgLimbsVal (xs.take (k + 1)) = vkAlgLimbsVal (xs.take k) := by
  rw [vkAlgLimbsVal_take_succ hk, hz, Nat.mul_zero, Nat.add_zero]

public theorem vkAlgLimbsVal_top_pos_of_ge_pow {xs : List Nat} (hpos : 0 < xs.length)
    (hb : ∀ w ∈ xs, w < vkAlgLimbBase)
    (hge : vkAlgLimbBase ^ (xs.length - 1) ≤ vkAlgLimbsVal xs) :
    0 < xs[xs.length - 1]'(by omega) := by
  have hsp : xs = xs.take (xs.length - 1) ++ [xs[xs.length - 1]'(by omega)] := by
    have h1 := List.take_append_drop (xs.length - 1) xs
    have h2 : xs.drop (xs.length - 1) = [xs[xs.length - 1]'(by omega)] := by
      rw [List.drop_eq_getElem_cons (by omega),
        show xs.length - 1 + 1 = xs.length by omega, List.drop_length]
    rw [h2] at h1; exact h1.symm
  have hlt : vkAlgLimbsVal (xs.take (xs.length - 1)) < vkAlgLimbBase ^ (xs.length - 1) := by
    have h := vkAlgLimbsVal_lt_pow (xs.take (xs.length - 1))
      (fun w hw => hb w (List.mem_of_mem_take hw))
    have hl : (xs.take (xs.length - 1)).length = xs.length - 1 := by simp
    rwa [hl] at h
  have hval : vkAlgLimbsVal xs = vkAlgLimbsVal (xs.take (xs.length - 1)) +
      vkAlgLimbBase ^ (xs.length - 1) * xs[xs.length - 1]'(by omega) := by
    conv => lhs; rw [hsp]
    rw [vkAlgLimbsVal_snoc, List.length_take_of_le (by omega)]
  rw [hval] at hge
  by_cases hz : xs[xs.length - 1]'(by omega) = 0
  · rw [hz, Nat.mul_zero, Nat.add_zero] at hge; omega
  · omega

public theorem vkAlgLimbsVal_ge_pow_of_wf {limbs : List Nat} {n : VkAlgNumModel}
    (hwf : VkAlgNumWf limbs n) (hpos : 0 < n.len) :
    vkAlgLimbBase ^ (n.len - 1) ≤ vkAlgLimbsVal (vkAlgNumSlice limbs n) := by
  have hlen := vkAlgNumSlice_length hwf.1 hwf.2.1
  have hsp : vkAlgNumSlice limbs n = (vkAlgNumSlice limbs n).take (n.len - 1) ++
      [(vkAlgNumSlice limbs n)[n.len - 1]'(by rw [hlen]; omega)] := by
    have h1 := List.take_append_drop (n.len - 1) (vkAlgNumSlice limbs n)
    have h2 : (vkAlgNumSlice limbs n).drop (n.len - 1) =
        [(vkAlgNumSlice limbs n)[n.len - 1]'(by rw [hlen]; omega)] := by
      rw [List.drop_eq_getElem_cons (by rw [hlen]; omega),
        show n.len - 1 + 1 = (vkAlgNumSlice limbs n).length by omega, List.drop_length]
    rw [h2] at h1; exact h1.symm
  have htop := hwf.2.2.2.2.2 hpos
  have hgt1 : 1 ≤ (vkAlgNumSlice limbs n)[n.len - 1]'(by rw [hlen]; omega) := by
    have h1 := vkAlgNumSlice_getD hwf.1 hwf.2.1 (k := n.len - 1) (by omega)
    rw [show n.off + (n.len - 1) = n.off + n.len - 1 by omega] at h1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; omega),
      Option.getD_some] at h1; omega
  conv => rhs; rw [hsp]
  rw [vkAlgLimbsVal_snoc, List.length_take_of_le (by omega)]
  have := Nat.mul_le_mul_left (vkAlgLimbBase ^ (n.len - 1)) hgt1; omega

public theorem vkAlg_set_pref_preserve {xs orig : List Nat} {len idx v : Nat}
    (hlen : xs.length = orig.length) (hidx : len ≤ idx) (hidxLt : idx < xs.length)
    (hpref : ∀ i, i < len → xs.getD i 0 = orig.getD i 0) :
    ∀ i, i < len → (xs.set idx v).getD i 0 = orig.getD i 0 := by
  intro i hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega),
    Option.getD_some, List.getElem_set_ne (by omega)]
  have := hpref i hi
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at this

public theorem vkAlg_set_out_bd {xs : List Nat} {base k v : Nat}
    (hbk : base + k < xs.length) (hv : v < vkAlgLimbBase)
    (hbd : ∀ j, j < k → xs.getD (base + j) 0 < vkAlgLimbBase) :
    ∀ j, j < k + 1 → (xs.set (base + k) v).getD (base + j) 0 < vkAlgLimbBase := by
  intro j hj; by_cases hjk : j = k
  · subst hjk
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega),
      Option.getD_some, List.getElem_set_self]; exact hv
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega),
      Option.getD_some, List.getElem_set_ne (by omega)]
    have := hbd j (by omega)
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at this

public theorem vkAlg_slice_take_step {limbs : List Nat} {n : VkAlgNumModel} {k : Nat}
    (hwf : VkAlgNumWf limbs n) :
    vkAlgLimbsVal ((vkAlgNumSlice limbs n).take (k + 1)) =
      vkAlgLimbsVal ((vkAlgNumSlice limbs n).take k) +
      vkAlgLimbBase ^ k * (if k < n.len then limbs.getD (n.off + k) 0 else 0) := by
  by_cases hk : k < n.len
  · have hk' : k < (vkAlgNumSlice limbs n).length := by
      rw [vkAlgNumSlice_length hwf.1 hwf.2.1]; exact hk
    rw [vkAlgLimbsVal_take_succ hk']; simp only [hk, ↓reduceIte]; congr 2
    have hget : (vkAlgNumSlice limbs n)[k]'hk' = (vkAlgNumSlice limbs n).getD k 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']
    rw [hget, vkAlgNumSlice_getD hwf.1 hwf.2.1 hk]
  · have hle : (vkAlgNumSlice limbs n).length ≤ k := by
      rw [vkAlgNumSlice_length hwf.1 hwf.2.1]; omega
    rw [vkAlgLimbsVal_take_ge (by omega), vkAlgLimbsVal_take_ge hle]; simp [hk]

public theorem vkAlg_intSign_bv_eq0 {z : Int} (h : BitVec.ofInt 64 (vkAlgIntSign z) = 0#64) :
    z = 0 := by
  unfold vkAlgIntSign at h; split at h
  · exact absurd h (by decide)
  · split at h
    · exact absurd h (by decide)
    · omega

public theorem vkAlg_intSign_bv_sgt0 {z : Int}
    (h : (0#64 : BitVec 64).slt (BitVec.ofInt 64 (vkAlgIntSign z)) = true) : 0 < z := by
  unfold vkAlgIntSign at h; split at h
  · exact absurd h (by decide)
  · split at h
    · assumption
    · exact absurd h (by decide)

public theorem vkAlg_intSign_bv_slt0 {z : Int} (h0 : BitVec.ofInt 64 (vkAlgIntSign z) ≠ 0#64)
    (h1 : (0#64 : BitVec 64).slt (BitVec.ofInt 64 (vkAlgIntSign z)) = false) : z < 0 := by
  unfold vkAlgIntSign at h0 h1
  by_cases hn : z < 0
  · exact hn
  · simp only [hn, ↓reduceIte] at h0 h1
    by_cases hp : 0 < z
    · simp only [hp, ↓reduceIte] at h1; exact absurd h1 (by decide)
    · simp only [hp, ↓reduceIte] at h0; exact absurd rfl h0

public theorem vkAlgLimbsVal_zeros {xs : List Nat} {base n : Nat}
    (hbn : base + n ≤ xs.length) (hz : ∀ t, t < n → xs.getD (base + t) 0 = 0) :
    vkAlgLimbsVal ((xs.drop base).take n) = 0 := by
  induction n with
  | zero => simp [vkAlgLimbsVal]
  | succ k ih =>
    have hk : k < (xs.drop base).length := by simp; omega
    rw [vkAlgLimbsVal_take_succ hk, ih (by omega) (fun t ht => hz t (by omega))]
    have hget : (xs.drop base)[k]'hk = 0 := by
      have h1 := hz k (by omega)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
        Option.getD_some] at h1
      simpa [List.getElem_drop] using h1
    rw [hget]; omega

public theorem vkAlgNumVal_mul_sign {aNeg bNeg magA magB : Nat}
    (ha : aNeg ≤ 1) (hb : bNeg ≤ 1) :
    (if (if aNeg = bNeg then 0 else 1) = 1 then -((magA * magB : Nat) : Int)
     else ((magA * magB : Nat) : Int)) =
    (if aNeg = 1 then -(magA : Int) else (magA : Int)) *
    (if bNeg = 1 then -(magB : Int) else (magB : Int)) := by
  have ha' : aNeg = 0 ∨ aNeg = 1 := by omega
  have hb' : bNeg = 0 ∨ bNeg = 1 := by omega
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;>
    simp [Int.natCast_mul, Int.neg_mul, Int.mul_neg]

public theorem vkAlg_mul_prod_bv {aiN bjN oldW : Nat} {carry : BitVec 64}
    (hAi : aiN < vkAlgLimbBase) (hBj : bjN < vkAlgLimbBase)
    (hOld : oldW < vkAlgLimbBase) (hCr : carry.toNat < vkAlgLimbBase) :
    let prodN := aiN * bjN + oldW + carry.toNat
    prodN / vkAlgLimbBase < vkAlgLimbBase ∧
    ((BitVec.ofNat 64 aiN * BitVec.ofNat 64 bjN + BitVec.ofNat 64 oldW + carry) &&&
      0xFFFFFFFF#64) = BitVec.ofNat 64 (prodN % vkAlgLimbBase) ∧
    ((BitVec.ofNat 64 aiN * BitVec.ofNat 64 bjN + BitVec.ofNat 64 oldW + carry) >>>
      32#64).toNat = prodN / vkAlgLimbBase := by
  have hMulLe : aiN * bjN ≤ (vkAlgLimbBase - 1) * (vkAlgLimbBase - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hProdLt : aiN * bjN + oldW + carry.toNat < 2 ^ 64 := by
    unfold vkAlgLimbBase at hMulLe hAi hBj hOld hCr; omega
  have hProdBv : (BitVec.ofNat 64 aiN * BitVec.ofNat 64 bjN +
      BitVec.ofNat 64 oldW + carry).toNat = aiN * bjN + oldW + carry.toNat := by
    have hm : (BitVec.ofNat 64 aiN * BitVec.ofNat 64 bjN).toNat = aiN * bjN := by
      rw [BitVec.toNat_mul, vkAlg_bv64_ofNat_toNat (by unfold vkAlgLimbBase at hAi; omega),
        vkAlg_bv64_ofNat_toNat (by unfold vkAlgLimbBase at hBj; omega),
        Nat.mod_eq_of_lt (by unfold vkAlgLimbBase at hMulLe; omega)]
    have ha1 : (BitVec.ofNat 64 aiN * BitVec.ofNat 64 bjN + BitVec.ofNat 64 oldW).toNat =
        aiN * bjN + oldW := by
      rw [BitVec.toNat_add, hm, vkAlg_bv64_ofNat_toNat (by unfold vkAlgLimbBase at hOld; omega),
        Nat.mod_eq_of_lt (by unfold vkAlgLimbBase at hMulLe; omega)]
    rw [BitVec.toNat_add, ha1, Nat.mod_eq_of_lt hProdLt]
  refine ⟨Nat.div_lt_of_lt_mul (by unfold vkAlgLimbBase at hMulLe ⊢; omega),
    BitVec.eq_of_toNat_eq (by
      rw [vkAlg_bv64_mask32_toNat, hProdBv,
        vkAlg_bv64_ofNat_toNat (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]),
    by rw [vkAlg_bv64_shr32_toNat, hProdBv]⟩

public theorem vkAlg_mul_inner_alg {innL outL : List Nat} {st : VkAlgArenaState}
    {b : VkAlgNumModel} {i j aiN bjN oldW carry loW crN prodN : Nat}
    (hILen : innL.length = st.cap) (hFit : i + b.len ≤ st.cap - st.len)
    (hjLt : j < b.len) (hWfB : VkAlgNumWf st.limbs b)
    (hBGet : bjN = st.limbs.getD (b.off + j) 0)
    (hOldEq : oldW = innL[st.len + (i + j)]'(by omega))
    (hProdDef : prodN = aiN * bjN + oldW + carry)
    (hLoDef : loW = prodN % vkAlgLimbBase) (hCrDef : crN = prodN / vkAlgLimbBase)
    (hValJ : vkAlgLimbsVal ((innL.drop st.len).take (i + b.len)) +
        vkAlgLimbBase ^ (i + j) * carry =
      vkAlgLimbsVal ((outL.drop st.len).take (i + b.len)) +
      vkAlgLimbBase ^ i * (aiN * vkAlgLimbsVal ((vkAlgNumSlice st.limbs b).take j))) :
    vkAlgLimbsVal (((innL.set (st.len + (i + j)) loW).drop st.len).take (i + b.len)) +
      vkAlgLimbBase ^ (i + (j + 1)) * crN =
    vkAlgLimbsVal ((outL.drop st.len).take (i + b.len)) +
    vkAlgLimbBase ^ i * (aiN * vkAlgLimbsVal ((vkAlgNumSlice st.limbs b).take (j + 1))) := by
  have hSl := vkAlgLimbsVal_slice_set (xs := innL) (base := st.len)
    (n := i + b.len) (idx := i + j) (v := loW) (by omega) (by omega)
  have hBStep := vkAlg_slice_take_step (k := j) hWfB
  simp only [hjLt, ↓reduceIte, ← hBGet] at hBStep
  have hdm : loW + vkAlgLimbBase * crN = prodN := by
    rw [hLoDef, hCrDef, Nat.add_comm]; exact Nat.div_add_mod prodN vkAlgLimbBase
  have hStep1 : vkAlgLimbBase ^ (i + j) * loW + vkAlgLimbBase ^ (i + (j + 1)) * crN =
      vkAlgLimbBase ^ (i + j) * prodN := by
    rw [show i + (j + 1) = i + j + 1 by omega, Nat.pow_succ, Nat.mul_assoc, ← Nat.mul_add, hdm]
  have hStep2 : vkAlgLimbBase ^ (i + j) * prodN =
      vkAlgLimbBase ^ (i + j) * (aiN * bjN) + vkAlgLimbBase ^ (i + j) * oldW +
      vkAlgLimbBase ^ (i + j) * carry := by rw [hProdDef, Nat.mul_add, Nat.mul_add]
  have hStep3 :
      vkAlgLimbBase ^ i * (aiN * vkAlgLimbsVal ((vkAlgNumSlice st.limbs b).take (j + 1))) =
      vkAlgLimbBase ^ i * (aiN * vkAlgLimbsVal ((vkAlgNumSlice st.limbs b).take j)) +
      vkAlgLimbBase ^ (i + j) * (aiN * bjN) := by
    rw [hBStep, Nat.mul_add, Nat.mul_add, Nat.pow_add]
    rw [Nat.mul_left_comm aiN (vkAlgLimbBase ^ j), ← Nat.mul_assoc, ← Nat.mul_assoc]
  rw [hOldEq] at hStep2; omega

public theorem vkAlg_mul_trim_top {outL : List Nat} {st : VkAlgArenaState} {a b : VkAlgNumModel}
    (hOLen : outL.length = st.cap) (hFit : a.len + b.len ≤ st.cap - st.len)
    (hWfA : VkAlgNumWf st.limbs a) (hWfB : VkAlgNumWf st.limbs b)
    (haPos : 0 < a.len) (hbPos : 0 < b.len)
    (hBdI : ∀ t, t < a.len + b.len → outL.getD (st.len + t) 0 < vkAlgLimbBase)
    (hValI : vkAlgLimbsVal ((outL.drop st.len).take (a.len + b.len)) =
      vkAlgLimbsVal (vkAlgNumSlice st.limbs a) * vkAlgLimbsVal (vkAlgNumSlice st.limbs b))
    (hTop0 : outL[st.len + (a.len + b.len - 1)]'(by omega) = 0) :
    0 < outL.getD (st.len + (a.len + b.len - 1) - 1) 0 ∧
    vkAlgLimbsVal ((outL.drop st.len).take (a.len + b.len - 1)) =
      vkAlgLimbsVal (vkAlgNumSlice st.limbs a) * vkAlgLimbsVal (vkAlgNumSlice st.limbs b) := by
  have hGeProd : vkAlgLimbBase ^ (a.len + b.len - 2) ≤
      vkAlgLimbsVal (vkAlgNumSlice st.limbs a) * vkAlgLimbsVal (vkAlgNumSlice st.limbs b) := by
    rw [show a.len + b.len - 2 = (a.len - 1) + (b.len - 1) by omega, Nat.pow_add]
    exact Nat.mul_le_mul (vkAlgLimbsVal_ge_pow_of_wf hWfA haPos)
      (vkAlgLimbsVal_ge_pow_of_wf hWfB hbPos)
  have hkD : a.len + b.len - 1 < (outL.drop st.len).length := by simp [hOLen]; omega
  have hTrVal : vkAlgLimbsVal ((outL.drop st.len).take (a.len + b.len - 1)) =
      vkAlgLimbsVal (vkAlgNumSlice st.limbs a) * vkAlgLimbsVal (vkAlgNumSlice st.limbs b) := by
    have htr := vkAlgLimbsVal_trim_zero hkD (by simp [List.getElem_drop, hTop0])
    rw [show a.len + b.len - 1 + 1 = a.len + b.len by omega] at htr; rw [← htr, hValI]
  have hSlLen : ((outL.drop st.len).take (a.len + b.len - 1)).length = a.len + b.len - 1 := by
    simp [hOLen]; omega
  refine ⟨?_, hTrVal⟩
  have hp := vkAlgLimbsVal_top_pos_of_ge_pow (xs := (outL.drop st.len).take (a.len + b.len - 1))
    (by rw [hSlLen]; omega)
    (fun w hw => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
      have := hBdI j (by rw [hSlLen] at hj; omega)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
        Option.getD_some] at this
      simpa [List.getElem_take, List.getElem_drop] using this)
    (by rw [hSlLen, hTrVal, show a.len + b.len - 1 - 1 = a.len + b.len - 2 by omega]
        exact hGeProd)
  simp only [hSlLen, List.getElem_take, List.getElem_drop] at hp
  rw [show st.len + (a.len + b.len - 1) - 1 = st.len + (a.len + b.len - 1 - 1) by omega,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact hp

/-! ## 2. Private Arena & Limb Load/Store Wrappers -/

private theorem vkAlg_numSlot_after_2stores {p : BitVec 64} {v0 v1 : BitVec 64}
    {P : Mem 64 → Prop} {mR m : Mem 64}
    (hm : (VkAlgNumSlot p ⋆ P ⋆ Eq mR) m) :
    ∃ Q1 : Mem 64 → Prop,
      (Q1 ⋆ Eq mR) (storeMem (storeMem m i64 p v0) i64 (p + 8#64) v1) := by
  obtain ⟨m1, m2, hu, hdj, ⟨ws, hws, harr⟩, h2⟩ :=
    sep_iff.mp (fperm% hm : (VkAlgNumSlot p ⋆ (P ⋆ Eq mR)) m)
  match ws, hws, harr with
  | [w0, w1, w2, w3], _, harr =>
    rw [vkAlg_array64_four_eq] at harr
    have h0 : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆
        cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3) ⋆ (P ⋆ Eq mR)) m :=
      sep_iff.mpr ⟨m1, m2, hu, hdj, harr, h2⟩
    obtain ⟨_, h1⟩ := store_cell64 v0 (fperm% h0 : (cell64 p w0 ⋆ _) m)
    obtain ⟨_, h2'⟩ := store_cell64 v1 (fperm% h1 : (cell64 (p + 8#64) w1 ⋆ _) _)
    exact ⟨_, fperm% h2'⟩

private theorem vkAlg_arena_ro2_open {arenaPtr limbsPtr tmpPtr aPtr bPtr outPtr : BitVec 64}
    {st : VkAlgArenaState} {a b : VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hm0 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgNumSlot outPtr ⋆ R) m)
    (hRoR : ∀ mR, R mR → VkAlgNumRoAt aPtr a mR ∧ VkAlgNumRoAt bPtr b mR) :
    ∃ mR : Mem 64, R mR ∧ VkAlgNumRoAt aPtr a mR ∧ VkAlgNumRoAt bPtr b mR ∧
      VkAlgNumRoAt aPtr a m ∧ VkAlgNumRoAt bPtr b m ∧ st.Wf ∧
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ (VkAlgNumSlot outPtr ⋆ Eq mR)) m ∧
      (array64 arenaPtr [limbsPtr, BitVec.ofNat 64 st.len, BitVec.ofNat 64 st.cap, tmpPtr] ⋆
       VkAlgU64ArrayAt limbsPtr st.limbs ⋆ (VkAlgNumSlot outPtr ⋆ Eq mR)) m := by
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
    (fperm% hm0 : ((VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgNumSlot outPtr) ⋆ R) m)
  have hmEq0 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ (VkAlgNumSlot outPtr ⋆ Eq mR)) m :=
    fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  obtain ⟨hARoR, hBRoR⟩ := hRoR mR hRm
  obtain ⟨hWf, hmAr0⟩ := vkAlgArenaLimbsAt_open hmEq0
  exact ⟨mR, hRm, hARoR, hBRoR, vkAlgNumRoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hARoR,
    vkAlgNumRoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hBRoR, hWf, hmEq0, hmAr0⟩

public theorem vkAlg_limb_load_at {limbsPtr : BitVec 64} {curL : List Nat} {off : Nat}
    {k : BitVec 64} {R : Mem 64 → Prop} {ml : Mem 64}
    (hoff64 : (BitVec.ofNat 64 off).toNat = off)
    (hIdx : off + k.toNat < curL.length) (hLt64 : off + k.toNat < 2 ^ 64)
    (hm : (VkAlgU64ArrayAt limbsPtr curL ⋆ R) ml) :
    loadVal ml i64 (limbsPtr + (BitVec.ofNat 64 off + k) * (8 : BitVec 64)) =
      some (BitVec.ofNat 64 (curL[off + k.toNat]'hIdx)) := by
  have hAdd : (BitVec.ofNat 64 off + k).toNat = off + k.toNat := by
    rw [BitVec.toNat_add, hoff64, Nat.mod_eq_of_lt hLt64]
  rw [vkAlg_bv64_mul8, hAdd]; exact vkAlgU64ArrayAt_load hIdx hm

public theorem vkAlg_limb_store_at {limbsPtr : BitVec 64} {curL : List Nat} {base : Nat}
    (v : Nat) {k : BitVec 64} {R : Mem 64 → Prop} {ml : Mem 64}
    (hBase64 : (BitVec.ofNat 64 base).toNat = base)
    (hv : v < 2 ^ 64) (hIdx : base + k.toNat < curL.length) (hLt64 : base + k.toNat < 2 ^ 64)
    (hm : (VkAlgU64ArrayAt limbsPtr curL ⋆ R) ml) :
    storeOk ml i64 (limbsPtr + (BitVec.ofNat 64 base + k) * (8 : BitVec 64)) ∧
    (VkAlgU64ArrayAt limbsPtr (curL.set (base + k.toNat) v) ⋆ R)
      (storeMem ml i64 (limbsPtr + (BitVec.ofNat 64 base + k) * (8 : BitVec 64))
        (BitVec.ofNat 64 v)) := by
  have hAdd : (BitVec.ofNat 64 base + k).toNat = base + k.toNat := by
    rw [BitVec.toNat_add, hBase64, Nat.mod_eq_of_lt hLt64]
  obtain ⟨ok, hm'⟩ := vkAlgU64ArrayAt_store v hv hIdx hm
  have hA : limbsPtr + BitVec.ofNat 64 (8 * (base + k.toNat)) =
      limbsPtr + (BitVec.ofNat 64 base + k) * (8 : BitVec 64) := by
    rw [vkAlg_bv64_mul8, hAdd]
  rw [← hA]; exact ⟨ok, hm'⟩

private theorem vkAlg_store_zero_wp {Γ : Env} {Q : Cont [i64]}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {arenaPtr limbsPtr tmpPtr outPtr : BitVec 64} {st : VkAlgArenaState} {target : Int}
    {R : Mem 64 → Prop} {mR m : Mem 64} (hWf : st.Wf) (hRm : R mR) (hT0 : target = 0)
    (hmEq : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ (VkAlgNumSlot outPtr ⋆ Eq mR)) m)
    (hQ : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      (rc = 1#64 ∨ rc = 5#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∃ res, VkAlgNumInArena st' res ∧ vkAlgNumVal st'.limbs res = target ∧
        (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgNumAt outPtr res ⋆ R) m') →
      (rc = 5#64 → (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgNumSlot outPtr ⋆ R) m') →
      Q (rc, ()) m') :
    wp Γ Q X
      (Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 st.len)) (Arg.var outPtr)
        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var outPtr, Arg.imm 8#64, ()) } fun p1 =>
         Expr.store (t := i64) (Arg.imm 0#64) (Arg.var p1.1)
           (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var outPtr, Arg.imm 16#64, ()) } fun p2 =>
            Expr.store (t := i64) (Arg.imm 0#64) (Arg.var p2.1)
              (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var outPtr, Arg.imm 24#64, ()) } fun p3 =>
               Expr.store (t := i64) (Arg.imm 0#64) (Arg.var p3.1)
                 (Expr.ret (Arg.imm 1#64, ())))))) m := by
  have hLen := hWf.1; have hCap := hWf.2.1; have hLLen := hWf.2.2.1
  have hM : vkAlgMaxCount = 0x0FFFFFFF := rfl
  let rz : VkAlgNumModel := ⟨st.len, 0, 0, 0⟩
  obtain ⟨ok0, ok1, ok2, ok3, hmOut⟩ := vkAlgNumSlot_store rz (by dsimp [rz]; omega)
    (by dsimp [rz]; omega) (by dsimp [rz]; omega) (by dsimp [rz]; omega)
    (fperm% hmEq : (VkAlgNumSlot outPtr ⋆ _) m)
  apply vkAlg_wp_store64 ok0; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_store64_imm ok1; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_store64_imm ok2; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_store64_imm ok3
  apply hQ 1#64 st _ (Or.inl rfl) hWf (vkAlgArenaExtends_refl st)
  · intro _; refine ⟨rz, ⟨by dsimp [rz]; omega, ⟨by dsimp [rz]; omega, by dsimp [rz]; omega,
      by dsimp [rz]; omega, fun _ => rfl, fun _ hk => by dsimp [rz] at hk; omega,
      fun hk => by dsimp [rz] at hk; omega⟩⟩,
      by rw [hT0]; unfold vkAlgNumVal vkAlgNumSlice; simp [rz, vkAlgLimbsVal],
      fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hmOut : (_ ⋆ Eq mR) _))⟩
  · intro h; exact absurd h (by decide)

private theorem vkAlg_arena_commit_wp {Γ : Env} {Q : Cont [i64]}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {arenaPtr limbsPtr tmpPtr outPtr rnegBv olBv : BitVec 64}
    {st : VkAlgArenaState} {finL : List Nat} {mag : Nat} {R : Mem 64 → Prop} {mR mlF : Mem 64}
    (hWf : st.Wf) (hRm : R mR) (hRn01 : rnegBv.toNat ≤ 1)
    (hOlPos : 0 < olBv.toNat) (hOlFit : olBv.toNat ≤ st.cap - st.len)
    (hFLen : finL.length = st.cap) (hFPref : ∀ i, i < st.len → finL.getD i 0 = st.limbs.getD i 0)
    (hFBd : ∀ j, j < olBv.toNat → finL.getD (st.len + j) 0 < vkAlgLimbBase)
    (hFTop : 0 < finL.getD (st.len + olBv.toNat - 1) 0)
    (hFVal : vkAlgLimbsVal ((finL.drop st.len).take olBv.toNat) = mag)
    (hFM : (array64 arenaPtr [limbsPtr, BitVec.ofNat 64 st.len, BitVec.ofNat 64 st.cap, tmpPtr] ⋆
            VkAlgU64ArrayAt limbsPtr finL ⋆ VkAlgNumSlot outPtr ⋆ Eq mR) mlF)
    (hQ : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      (rc = 1#64 ∨ rc = 5#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∃ res, VkAlgNumInArena st' res ∧
        vkAlgNumVal st'.limbs res = (if rnegBv.toNat = 1 then -(mag : Int) else (mag : Int)) ∧
        (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgNumAt outPtr res ⋆ R) m') →
      (rc = 5#64 → (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgNumSlot outPtr ⋆ R) m') →
      Q (rc, ()) m') :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var (BitVec.ofNat 64 st.len), Arg.var olBv, ()) } fun nl =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var arenaPtr, Arg.imm 8#64, ()) } fun al =>
       Expr.store (t := i64) (Arg.var nl.1) (Arg.var al.1)
         (Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 st.len)) (Arg.var outPtr)
           (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var outPtr, Arg.imm 8#64, ()) } fun olp =>
            Expr.store (t := i64) (Arg.var olBv) (Arg.var olp.1)
              (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var outPtr, Arg.imm 16#64, ()) } fun rnp =>
               Expr.store (t := i64) (Arg.var rnegBv) (Arg.var rnp.1)
                 (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var outPtr, Arg.imm 24#64, ()) } fun opp =>
                  Expr.store (t := i64) (Arg.imm 0#64) (Arg.var opp.1)
                    (Expr.ret (Arg.imm 1#64, ()))))))) mlF := by
  have hLenLeCap := hWf.1; have hCapLeMax := hWf.2.1; have hLimbsBd := hWf.2.2.2
  have hM : vkAlgMaxCount = 0x0FFFFFFF := rfl
  have hStLen64 := vkAlg_bv64_ofNat_toNat (n := st.len) (by omega)
  have hNewLenBv : BitVec.ofNat 64 st.len + olBv = BitVec.ofNat 64 (st.len + olBv.toNat) :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, hStLen64, Nat.mod_eq_of_lt (by omega),
      vkAlg_bv64_ofNat_toNat (by omega)])
  let st' : VkAlgArenaState := ⟨finL, st.len + olBv.toNat, st.cap⟩
  have hWf' : st'.Wf := by
    refine ⟨by dsimp [st']; omega, hCapLeMax, hFLen, fun idx hidx => ?_⟩
    dsimp only [st'] at hidx; by_cases hlt : idx < st.len
    · rw [hFPref idx hlt]; exact hLimbsBd idx hlt
    · have := hFBd (idx - st.len) (by omega)
      rwa [show st.len + (idx - st.len) = idx by omega] at this
  let resN : VkAlgNumModel := ⟨st.len, olBv.toNat, rnegBv.toNat, 0⟩
  have hRnBvEq : rnegBv = BitVec.ofNat 64 rnegBv.toNat :=
    BitVec.eq_of_toNat_eq (by rw [vkAlg_bv64_ofNat_toNat (by omega)])
  have hOlBvEq : olBv = BitVec.ofNat 64 olBv.toNat :=
    BitVec.eq_of_toNat_eq (by rw [vkAlg_bv64_ofNat_toNat (by omega)])
  obtain ⟨okLen, hmLen⟩ := vkAlgArenaLimbsAt_store_len (st := ⟨finL, st.len, st.cap⟩)
    (st.len + olBv.toNat) hWf' (by fperm hFM)
  obtain ⟨ok0, ok1, ok2, ok3, hmOut⟩ := vkAlgNumSlot_store resN (by dsimp [resN]; omega)
    (by dsimp [resN]; omega) (by dsimp [resN]; omega) (by dsimp [resN]; omega)
    (fperm% hmLen : (VkAlgNumSlot outPtr ⋆ _) _)
  clear hFM
  sym => fsteps_nogrp; ftactic =>
  rw [hNewLenBv]; apply vkAlg_wp_store64 okLen; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_store64 ok0; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_store64 ok1; conv => arg 5; arg 4; rw [hOlBvEq]
  sym => fsteps_nogrp; ftactic =>
  rw [hRnBvEq]; apply vkAlg_wp_store64 ok2; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_store64_imm ok3; sym => fsteps_nogrp; ftactic =>
  apply hQ 1#64 st' _ (Or.inl rfl) hWf' ⟨rfl, by dsimp [st']; omega, hFPref⟩
  · intro _
    refine ⟨resN, ⟨by dsimp [resN, st']; omega,
      ⟨by dsimp [resN, st']; omega, by dsimp [resN, st']; omega,
       hRn01, fun h0 => by dsimp [resN] at h0; omega,
       fun j hj => hFBd j (by dsimp [resN] at hj; omega), fun _ => hFTop⟩⟩,
      by unfold vkAlgNumVal; dsimp only [resN, st']
         rw [show vkAlgNumSlice finL ⟨st.len, olBv.toNat, rnegBv.toNat, 0⟩ =
           (finL.drop st.len).take olBv.toNat from rfl, hFVal],
      fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hmOut : (_ ⋆ Eq mR) _))⟩
  · intro h; exact absurd h (by decide)

/-! ## 3. `brep_vkalg_mag_add_wp` (fn 5) & `brep_vkalg_mag_sub_wp` (fn 6) -/

public theorem brep_vkalg_mag_add_wp (Γ : Env) :
    ∀ xs m Q X, brepVkAlgMagAddSpec xs m Q X →
      Func.wp Γ brep_vkalg_mag_add.body xs m Q X := by
  dsimp [brep_vkalg_mag_add]
  rintro ⟨arenaPtr, hiPtr, loPtr, rnegBv, outPtr, ⟨⟩⟩ m Q X
    ⟨limbsPtr, tmpPtr, st, hi, lo, R, hInHi, hInLo, hHiPos, hLoLeHi, hRn01, hm0, hRoR, hQ⟩
  obtain ⟨mR, hRm, _, _, hHiRo, hLoRo, hWf, _, hmAr0⟩ := vkAlg_arena_ro2_open hm0 hRoR
  have hLenLeCap := hWf.1; have hCapLeMax := hWf.2.1
  have hLimbsLen := hWf.2.2.1; have hLimbsBd := hWf.2.2.2
  have hMaxV : vkAlgMaxCount = 0x0FFFFFFF := rfl
  have hMaxBv : (0x0FFFFFFF : BitVec 64).toNat = vkAlgMaxCount := rfl
  have hBaseV : vkAlgLimbBase = 0x100000000 := rfl
  have hStLen64 := vkAlg_bv64_ofNat_toNat (n := st.len) (by omega)
  have hStCap64 := vkAlg_bv64_ofNat_toNat (n := st.cap) (by omega)
  have hHiO64 := vkAlg_bv64_ofNat_toNat hHiRo.1; have hHiL64 := vkAlg_bv64_ofNat_toNat hHiRo.2.1
  have hLoO64 := vkAlg_bv64_ofNat_toNat hLoRo.1; have hLoL64 := vkAlg_bv64_ofNat_toNat hLoRo.2.1
  have hCapSub : (BitVec.ofNat 64 st.cap - BitVec.ofNat 64 st.len).toNat = st.cap - st.len := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hStLen64, hStCap64]; exact hLenLeCap),
      hStCap64, hStLen64]
  unfold Func.wp brep_vkalg_mag_add_body
  apply vkAlg_wp_load64 hHiRo.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hHiRo.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLoRo.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLoRo.2.2.2.2.2.1; sym =>
    fsteps_nogrp
    · ftactic =>
        apply hQ 5#64 st m (Or.inr rfl) hWf (vkAlgArenaExtends_refl st)
          (fun h => absurd h (by decide)) (fun _ => hm0)
    · ftactic =>
        apply hQ 5#64 st m (Or.inr rfl) hWf (vkAlgArenaExtends_refl st)
          (fun h => absurd h (by decide)) (fun _ => hm0)
    ftactic =>
    have hHiLeSt := hInHi.1
    have hHiLtMax : hi.len < vkAlgMaxCount := by omega
    have hHi1Nat : (BitVec.ofNat 64 hi.len + 1).toNat = hi.len + 1 := by
      change (BitVec.ofNat 64 hi.len + 1#64).toNat = hi.len + 1
      rw [BitVec.toNat_add, hHiL64, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hHiFit : hi.len + 1 ≤ st.cap - st.len := by
      have h1Bv : (1 : BitVec 64).toNat = 1 := rfl
      omega
    floop_inv
      (inv := fun (carry, k, ()) ml =>
        k.toNat ≤ hi.len ∧ carry.toNat ≤ 1 ∧
        ∃ curLimbs : List Nat,
          curLimbs.length = st.cap ∧
          (∀ i, i < st.len → curLimbs.getD i 0 = st.limbs.getD i 0) ∧
          (∀ j, j < k.toNat → curLimbs.getD (st.len + j) 0 < vkAlgLimbBase) ∧
          vkAlgLimbsVal ((curLimbs.drop st.len).take k.toNat) +
            vkAlgLimbBase ^ k.toNat * carry.toNat =
            vkAlgLimbsVal ((vkAlgNumSlice st.limbs hi).take k.toNat) +
            vkAlgLimbsVal ((vkAlgNumSlice st.limbs lo).take k.toNat) ∧
          (array64 arenaPtr [limbsPtr, BitVec.ofNat 64 st.len, BitVec.ofNat 64 st.cap, tmpPtr] ⋆
           VkAlgU64ArrayAt limbsPtr curLimbs ⋆ VkAlgNumSlot outPtr ⋆ Eq mR) ml)
      (μ := fun (_, k, ()) => hi.len - k.toNat)
    · fjump
      exact ⟨Nat.zero_le _, by decide, st.limbs, hLimbsLen, fun _ _ => rfl,
        fun _ hj => by simp at hj, by simp [vkAlgLimbsVal], by fperm hmAr0⟩
    · rename_i ml ih hkLe hCr01 curLimbs hCurLen hPrefEq hOutBd hSumInv hCurM
      sym =>
        fsteps_nogrp
        · ftactic =>
          have hkLt : k.toNat < hi.len := by omega
          have hk1Nat := vkAlg_bv64_add1_toNat (x := k) (by omega)
          have hHiIdx : hi.off + k.toNat < curLimbs.length := by have := hInHi.1; omega
          have hLdHi := vkAlg_limb_load_at hHiO64 hHiIdx (by omega)
            (fperm% hCurM : (VkAlgU64ArrayAt limbsPtr curLimbs ⋆ _) ml)
          have hHiGet : curLimbs[hi.off + k.toNat]'hHiIdx =
              st.limbs.getD (hi.off + k.toNat) 0 := by
            have h1 := hPrefEq (hi.off + k.toNat) (by have := hInHi.1; omega)
            rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hHiIdx,
              Option.getD_some] at h1
          have hHiLtB : curLimbs[hi.off + k.toNat]'hHiIdx < vkAlgLimbBase := by
            rw [hHiGet]; exact hInHi.2.2.2.2.2.1 k.toNat hkLt
          apply vkAlg_wp_load64 hLdHi; sym => fsteps_nogrp; ftactic =>
          apply wp_join_group (ts := [i64])
            (P := fun (lbBv, ()) ml' =>
              ml' = ml ∧ lbBv = BitVec.ofNat 64
                (if k.toNat < lo.len then st.limbs.getD (lo.off + k.toNat) 0 else 0))
          · rintro _Jlb ⟨lbBv, ⟨⟩⟩ ml' ⟨hEqMl, rfl⟩
            subst hEqMl
            let laN := curLimbs[hi.off + k.toNat]'hHiIdx
            let lbN := if k.toNat < lo.len then st.limbs.getD (lo.off + k.toNat) 0 else 0
            have hLbLtB : lbN < vkAlgLimbBase := by
              dsimp [lbN]; split
              · rename_i h; exact hInLo.2.2.2.2.2.1 k.toNat h
              · unfold vkAlgLimbBase; omega
            have hSumBv : (BitVec.ofNat 64 laN + BitVec.ofNat 64 lbN + carry).toNat =
                laN + lbN + carry.toNat := by
              have h1 : (BitVec.ofNat 64 laN + BitVec.ofNat 64 lbN).toNat = laN + lbN := by
                rw [BitVec.toNat_add, vkAlg_bv64_ofNat_toNat (by omega),
                  vkAlg_bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [BitVec.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
            let sumN := laN + lbN + carry.toNat
            let loW := sumN % vkAlgLimbBase; let crN := sumN / vkAlgLimbBase
            have hLoLtB : loW < vkAlgLimbBase := Nat.mod_lt _ (by omega)
            have hLoBv : ((BitVec.ofNat 64 laN + BitVec.ofNat 64 lbN + carry) &&&
                0xFFFFFFFF#64) = BitVec.ofNat 64 loW := by
              apply BitVec.eq_of_toNat_eq
              rw [vkAlg_bv64_mask32_toNat, hSumBv, vkAlg_bv64_ofNat_toNat (by omega)]
            have hCrBv : ((BitVec.ofNat 64 laN + BitVec.ofNat 64 lbN + carry) >>> 32#64).toNat =
                crN := by
              rw [vkAlg_bv64_shr32_toNat, hSumBv]
            have hDstIdx : st.len + k.toNat < curLimbs.length := by omega
            obtain ⟨okSt, hmSt⟩ := vkAlg_limb_store_at loW hStLen64 (by omega) hDstIdx (by omega)
              (fperm% hCurM : (VkAlgU64ArrayAt limbsPtr curLimbs ⋆ _) ml')
            have hHiStep := vkAlg_slice_take_step (k := k.toNat) hInHi.2
            have hLoStep := vkAlg_slice_take_step (k := k.toNat) hInLo.2
            simp only [hkLt, ↓reduceIte, ← hHiGet] at hHiStep
            sym => fsteps_nogrp; ftactic =>
            change wp _ _ _ (Expr.store (t := i64)
              (Arg.var ((BitVec.ofNat 64 laN + BitVec.ofNat 64 lbN +
                carry) &&& 0xFFFFFFFF#64)) _ _) ml'
            rw [hLoBv]; apply vkAlg_wp_store64 okSt; sym =>
              fsteps_nogrp
              · ftactic => have hk1' : (k + 1).toNat = k.toNat + 1 := hk1Nat; omega
              · ftactic =>
                have hk1' : (k + 1).toNat = k.toNat + 1 := hk1Nat
                rw [hk1']
                have hCrBv' : ((BitVec.ofNat 64 curLimbs[hi.off + k.toNat] +
                    BitVec.ofNat 64 (if k.toNat < lo.len then st.limbs.getD (lo.off +
                      k.toNat) 0 else 0) +
                    carry) >>> 32).toNat = crN := hCrBv
                rw [hCrBv']
                refine ⟨by omega, by dsimp [crN, sumN, vkAlgLimbBase]; omega,
                  curLimbs.set (st.len + k.toNat) loW,
                  by simp [hCurLen],
                  vkAlg_set_pref_preserve (by omega) (by omega) hDstIdx hPrefEq,
                  vkAlg_set_out_bd hDstIdx hLoLtB hOutBd, ?_, by fperm hmSt⟩
                rw [vkAlgLimbsVal_drop_take_set_hi hDstIdx, hHiStep, hLoStep]
                have hdm : loW + vkAlgLimbBase * crN = sumN := by
                  dsimp [loW, crN]; rw [Nat.add_comm]; exact Nat.div_add_mod sumN vkAlgLimbBase
                have hmul : vkAlgLimbBase ^ k.toNat * loW + vkAlgLimbBase ^ (k.toNat + 1) * crN =
                    vkAlgLimbBase ^ k.toNat * sumN := by
                  rw [Nat.pow_succ, Nat.mul_assoc, ← Nat.mul_add, hdm]
                have hsumEq : vkAlgLimbBase ^ k.toNat * sumN =
                    vkAlgLimbBase ^ k.toNat * curLimbs[hi.off + k.toNat] +
                    vkAlgLimbBase ^ k.toNat *
                      (if k.toNat < lo.len then st.limbs.getD (lo.off + k.toNat) 0 else 0) +
                    vkAlgLimbBase ^ k.toNat * carry.toNat := by
                  dsimp [sumN, laN, lbN]; rw [Nat.mul_add, Nat.mul_add]
                omega
          · intro Jlb hJlb; sym =>
              fsteps_nogrp
              · ftactic =>
                have hkl : k.toNat < lo.len := by omega
                have hLoIdx : lo.off + k.toNat < curLimbs.length := by have := hInLo.1; omega
                have hLdLo := vkAlg_limb_load_at hLoO64 hLoIdx (by omega)
                  (fperm% hCurM : (VkAlgU64ArrayAt limbsPtr curLimbs ⋆ _) ml)
                have hLoGet : curLimbs[lo.off + k.toNat]'hLoIdx =
                    st.limbs.getD (lo.off + k.toNat) 0 := by
                  have h1 := hPrefEq (lo.off + k.toNat) (by have := hInLo.1; omega)
                  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hLoIdx,
                    Option.getD_some] at h1
                apply vkAlg_wp_load64 hLdLo; sym => fsteps_nogrp; ftactic =>
                  exact ⟨rfl, by simp [hkl, hLoGet]⟩
              · ftactic =>
                have hkl : ¬ k.toNat < lo.len := by omega
                exact ⟨rfl, by simp [hkl]⟩
        · ftactic =>
          have hkEq : k.toNat = hi.len := by omega
          rw [hkEq] at hSumInv hOutBd
          rw [vkAlgLimbsVal_take_ge (xs := vkAlgNumSlice st.limbs hi)
                (by rw [vkAlgNumSlice_length hInHi.2.1 hInHi.2.2.1]; exact Nat.le_refl _),
              vkAlgLimbsVal_take_ge (xs := vkAlgNumSlice st.limbs lo)
                (by rw [vkAlgNumSlice_length hInLo.2.1 hInLo.2.2.1]; exact hLoLeHi)] at hSumInv
          apply wp_join_group (ts := [i64])
            (P := fun (olBv, ()) mlF =>
              ∃ (finL : List Nat) (outLen : Nat),
                olBv = BitVec.ofNat 64 outLen ∧ 0 < outLen ∧ outLen ≤ hi.len + 1 ∧
                finL.length = st.cap ∧
                (∀ i, i < st.len → finL.getD i 0 = st.limbs.getD i 0) ∧
                (∀ j, j < outLen → finL.getD (st.len + j) 0 < vkAlgLimbBase) ∧
                0 < finL.getD (st.len + outLen - 1) 0 ∧
                vkAlgLimbsVal ((finL.drop st.len).take outLen) =
                  vkAlgLimbsVal (vkAlgNumSlice st.limbs hi) +
                  vkAlgLimbsVal (vkAlgNumSlice st.limbs lo) ∧
                (array64 arenaPtr [limbsPtr, BitVec.ofNat 64 st.len, BitVec.ofNat 64 st.cap,
                  tmpPtr] ⋆
                 VkAlgU64ArrayAt limbsPtr finL ⋆ VkAlgNumSlot outPtr ⋆ Eq mR) mlF)
          · rintro _Jcr ⟨olBv, ⟨⟩⟩ mlF ⟨finL, outLen, rfl, hOlPos, hOlLe,
              hFLen, hFPref, hFBd, hFTop, hFVal, hFM⟩
            have hOl64 := vkAlg_bv64_ofNat_toNat (n := outLen) (by omega)
            exact vkAlg_arena_commit_wp hWf hRm hRn01 (by rw [hOl64]; exact hOlPos)
              (by rw [hOl64]; omega) hFLen hFPref (by rw [hOl64]; exact hFBd)
              (by rw [hOl64]; exact hFTop) (by rw [hOl64]; exact hFVal) hFM hQ
          · intro Jcr hJcr; sym =>
              fsteps_nogrp
              · ftactic =>
                have hCr1 : carry.toNat = 1 := Classical.byContradiction fun h =>
                  (by assumption : carry ≠ 0#64)
                    (BitVec.eq_of_toNat_eq (by change carry.toNat = 0; omega))
                have hCrEq : carry = BitVec.ofNat 64 1 :=
                  BitVec.eq_of_toNat_eq (by rw [hCr1]; rfl)
                have hTopIdx : st.len + hi.len < curLimbs.length := by omega
                have hTopAdd : (BitVec.ofNat 64 st.len + BitVec.ofNat 64 hi.len).toNat =
                    st.len + hi.len := by
                  rw [BitVec.toNat_add, hStLen64, hHiL64, Nat.mod_eq_of_lt (by omega)]
                obtain ⟨okSt, hmSt⟩ := vkAlgU64ArrayAt_store 1 (by decide) hTopIdx
                  (fperm% hCurM : (VkAlgU64ArrayAt limbsPtr curLimbs ⋆ _) ml)
                have hAddrTop : limbsPtr + BitVec.ofNat 64 (8 * (st.len + hi.len)) =
                    limbsPtr + (BitVec.ofNat 64 st.len + BitVec.ofNat 64 hi.len) *
                      (8 : BitVec 64) := by
                  rw [vkAlg_bv64_mul8, hTopAdd]
                rw [hAddrTop] at okSt hmSt
                change wp _ _ _ (Expr.store (t := i64) (Arg.var carry) _ _) ml
                rw [hCrEq]; apply vkAlg_wp_store64 okSt; sym => fsteps_nogrp; ftactic =>
                refine ⟨curLimbs.set (st.len + hi.len) 1, hi.len + 1,
                  BitVec.eq_of_toNat_eq (by rw [hHi1Nat, vkAlg_bv64_ofNat_toNat (by omega)]),
                  by omega, by omega, by simp [hCurLen],
                  vkAlg_set_pref_preserve (by omega) (by omega) hTopIdx hPrefEq,
                  vkAlg_set_out_bd hTopIdx (by unfold vkAlgLimbBase; omega) hOutBd, ?_, ?_,
                    by fperm hmSt⟩
                · rw [show st.len + (hi.len + 1) - 1 = st.len + hi.len by omega,
                    List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem (by simp [hCurLen]; omega),
                    Option.getD_some, List.getElem_set_self]; omega
                · rw [vkAlgLimbsVal_drop_take_set_hi hTopIdx, ← hSumInv, hCr1, Nat.mul_one]
              · ftactic =>
                have hCr0 : carry.toNat = 0 := congrArg BitVec.toNat (by assumption : carry = 0#64)
                rw [hCr0, Nat.mul_zero, Nat.add_zero] at hSumInv
                have hGePow : vkAlgLimbBase ^ (hi.len - 1) ≤
                    vkAlgLimbsVal ((curLimbs.drop st.len).take hi.len) := by
                  rw [hSumInv]; have := vkAlgLimbsVal_ge_pow_of_wf hInHi.2 hHiPos; omega
                have hSlLen : ((curLimbs.drop st.len).take hi.len).length = hi.len := by
                  simp [hCurLen]; omega
                have hTopPos : 0 < curLimbs.getD (st.len + hi.len - 1) 0 := by
                  have hp := vkAlgLimbsVal_top_pos_of_ge_pow
                    (xs := (curLimbs.drop st.len).take hi.len)
                    (by rw [hSlLen]; exact hHiPos)
                    (fun w hw => by
                      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
                      have := hOutBd j (by rw [hSlLen] at hj; exact hj)
                      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                        Option.getD_some] at this
                      simpa [List.getElem_take, List.getElem_drop] using this)
                    (by rw [hSlLen]; exact hGePow)
                  simp only [hSlLen, List.getElem_take, List.getElem_drop] at hp
                  rw [show st.len + hi.len - 1 = st.len + (hi.len - 1) by omega,
                    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact hp
                exact ⟨curLimbs, hi.len, rfl, hHiPos, by omega, hCurLen, hPrefEq, hOutBd, hTopPos,
                  hSumInv, hCurM⟩

public theorem brep_vkalg_mag_sub_wp (Γ : Env) :
    ∀ xs m Q X, brepVkAlgMagSubSpec xs m Q X →
      Func.wp Γ brep_vkalg_mag_sub.body xs m Q X := by
  dsimp [brep_vkalg_mag_sub]
  rintro ⟨arenaPtr, hiPtr, loPtr, rnegBv, outPtr, ⟨⟩⟩ m Q X
    ⟨limbsPtr, tmpPtr, st, hi, lo, R, hInHi, hInLo, hHiPos, hLoLeHi, hRn01, hLoLtHi, hm0, hRoR, hQ⟩
  obtain ⟨mR, hRm, _, _, hHiRo, hLoRo, hWf, _, hmAr0⟩ := vkAlg_arena_ro2_open hm0 hRoR
  have hLenLeCap := hWf.1; have hCapLeMax := hWf.2.1
  have hLimbsLen := hWf.2.2.1; have hLimbsBd := hWf.2.2.2
  have hMaxV : vkAlgMaxCount = 0x0FFFFFFF := rfl
  have hBaseV : vkAlgLimbBase = 0x100000000 := rfl
  have hStLen64 := vkAlg_bv64_ofNat_toNat (n := st.len) (by omega)
  have hStCap64 := vkAlg_bv64_ofNat_toNat (n := st.cap) (by omega)
  have hHiO64 := vkAlg_bv64_ofNat_toNat hHiRo.1; have hHiL64 := vkAlg_bv64_ofNat_toNat hHiRo.2.1
  have hLoO64 := vkAlg_bv64_ofNat_toNat hLoRo.1; have hLoL64 := vkAlg_bv64_ofNat_toNat hLoRo.2.1
  have hCapSub : (BitVec.ofNat 64 st.cap - BitVec.ofNat 64 st.len).toNat = st.cap - st.len := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hStLen64, hStCap64]; exact hLenLeCap),
      hStCap64, hStLen64]
  unfold Func.wp brep_vkalg_mag_sub_body
  apply vkAlg_wp_load64 hHiRo.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hHiRo.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLoRo.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLoRo.2.2.2.2.2.1; sym =>
    fsteps_nogrp
    · ftactic =>
        apply hQ 5#64 st m (Or.inr rfl) hWf (vkAlgArenaExtends_refl st)
          (fun h => absurd h (by decide)) (fun _ => hm0)
    ftactic =>
    have hHiFit : hi.len ≤ st.cap - st.len := by omega
    floop_inv
      (inv := fun (borrow, k, ()) ml =>
        k.toNat ≤ hi.len ∧ borrow.toNat ≤ 1 ∧
        ∃ curLimbs : List Nat,
          curLimbs.length = st.cap ∧
          (∀ i, i < st.len → curLimbs.getD i 0 = st.limbs.getD i 0) ∧
          (∀ j, j < k.toNat → curLimbs.getD (st.len + j) 0 < vkAlgLimbBase) ∧
          vkAlgLimbsVal ((curLimbs.drop st.len).take k.toNat) +
            vkAlgLimbsVal ((vkAlgNumSlice st.limbs lo).take k.toNat) =
            vkAlgLimbsVal ((vkAlgNumSlice st.limbs hi).take k.toNat) +
            vkAlgLimbBase ^ k.toNat * borrow.toNat ∧
          (array64 arenaPtr [limbsPtr, BitVec.ofNat 64 st.len, BitVec.ofNat 64 st.cap, tmpPtr] ⋆
           VkAlgU64ArrayAt limbsPtr curLimbs ⋆ VkAlgNumSlot outPtr ⋆ Eq mR) ml)
      (μ := fun (_, k, ()) => hi.len - k.toNat)
    · fjump
      exact ⟨Nat.zero_le _, by decide, st.limbs, hLimbsLen, fun _ _ => rfl,
        fun _ hj => by simp at hj, by simp [vkAlgLimbsVal], by fperm hmAr0⟩
    · rename_i ml ih hkLe hBr01 curLimbs hCurLen hPrefEq hOutBd hSumInv hCurM
      sym =>
        fsteps_nogrp
        · ftactic =>
          have hkLt : k.toNat < hi.len := by omega
          have hk1Nat := vkAlg_bv64_add1_toNat (x := k) (by have := hInHi.1; omega)
          have hHiIdx : hi.off + k.toNat < curLimbs.length := by have := hInHi.1; omega
          have hLdHi := vkAlg_limb_load_at hHiO64 hHiIdx (by omega)
            (fperm% hCurM : (VkAlgU64ArrayAt limbsPtr curLimbs ⋆ _) ml)
          have hHiGet : curLimbs[hi.off + k.toNat]'hHiIdx =
              st.limbs.getD (hi.off + k.toNat) 0 := by
            have h1 := hPrefEq (hi.off + k.toNat) (by have := hInHi.1; omega)
            rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hHiIdx,
              Option.getD_some] at h1
          have hHiLtB : curLimbs[hi.off + k.toNat]'hHiIdx < vkAlgLimbBase := by
            rw [hHiGet]; exact hInHi.2.2.2.2.2.1 k.toNat hkLt
          apply vkAlg_wp_load64 hLdHi; sym => fsteps_nogrp; ftactic =>
          apply wp_join_group (ts := [i64])
            (P := fun (lbBv, ()) ml' =>
              ml' = ml ∧ lbBv = BitVec.ofNat 64
                (if k.toNat < lo.len then st.limbs.getD (lo.off + k.toNat) 0 else 0))
          · rintro _Jlb ⟨lbBv, ⟨⟩⟩ ml' ⟨hEqMl, rfl⟩
            subst hEqMl
            let laN := curLimbs[hi.off + k.toNat]'hHiIdx
            let lbN := if k.toNat < lo.len then st.limbs.getD (lo.off + k.toNat) 0 else 0
            have hLbLtB : lbN < vkAlgLimbBase := by
              dsimp [lbN]; split
              · rename_i h; exact hInLo.2.2.2.2.2.1 k.toNat h
              · unfold vkAlgLimbBase; omega
            have hNeedAdd : (BitVec.ofNat 64 lbN + borrow).toNat = lbN + borrow.toNat := by
              rw [BitVec.toNat_add, vkAlg_bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
            have hDstIdx : st.len + k.toNat < curLimbs.length := by omega
            have hLa64 := vkAlg_bv64_ofNat_toNat (n := laN) (by omega)
            have hHiStep := vkAlg_slice_take_step (k := k.toNat) hInHi.2
            have hLoStep := vkAlg_slice_take_step (k := k.toNat) hInLo.2
            simp only [hkLt, ↓reduceIte, ← hHiGet] at hHiStep
            sym => fsteps_nogrp; ftactic =>
            apply wp_join_group (ts := [i64])
              (P := fun (br', ()) ml2 =>
                br'.toNat ≤ 1 ∧ ∃ curL' : List Nat,
                  curL'.length = st.cap ∧
                  (∀ i, i < st.len → curL'.getD i 0 = st.limbs.getD i 0) ∧
                  (∀ j, j < k.toNat + 1 → curL'.getD (st.len + j) 0 < vkAlgLimbBase) ∧
                  vkAlgLimbsVal ((curL'.drop st.len).take (k.toNat + 1)) +
                    vkAlgLimbsVal ((vkAlgNumSlice st.limbs lo).take (k.toNat + 1)) =
                    vkAlgLimbsVal ((vkAlgNumSlice st.limbs hi).take (k.toNat + 1)) +
                    vkAlgLimbBase ^ (k.toNat + 1) * br'.toNat ∧
                  (array64 arenaPtr [limbsPtr, BitVec.ofNat 64 st.len,
                    BitVec.ofNat 64 st.cap, tmpPtr] ⋆
                   VkAlgU64ArrayAt limbsPtr curL' ⋆ VkAlgNumSlot outPtr ⋆ Eq mR) ml2)
            · rintro _Jbr ⟨br', ⟨⟩⟩ ml2 ⟨hBr01', curL', hCL', hPr', hBd', hSum', hM'⟩
              sym =>
                fsteps_nogrp
                · ftactic => have hk1' : (k + 1).toNat = k.toNat + 1 := hk1Nat; omega
                · ftactic =>
                  have hk1' : (k + 1).toNat = k.toNat + 1 := hk1Nat
                  rw [hk1']; exact ⟨by omega, hBr01', curL', hCL', hPr', hBd', hSum', hM'⟩
            · intro Jbr hJbr; sym =>
                fsteps_nogrp
                · ftactic =>
                  have hGe : lbN + borrow.toNat ≤ laN := by omega
                  let dVal := laN - (lbN + borrow.toNat)
                  have hDBv : BitVec.ofNat 64 laN - (BitVec.ofNat 64 lbN + borrow) =
                      BitVec.ofNat 64 dVal := by
                    apply BitVec.eq_of_toNat_eq
                    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hLa64, hNeedAdd]; exact hGe),
                      hLa64, hNeedAdd, vkAlg_bv64_ofNat_toNat (by dsimp [dVal]; omega)]
                  obtain ⟨okSt, hmSt⟩ :=
                    vkAlg_limb_store_at dVal hStLen64 (by dsimp [dVal]; omega) hDstIdx (by omega)
                      (fperm% hCurM : (VkAlgU64ArrayAt limbsPtr curLimbs ⋆ _) ml')
                  rw [hDBv]; apply vkAlg_wp_store64 okSt; sym => fsteps_nogrp; ftactic =>
                  refine ⟨curLimbs.set (st.len + k.toNat) dVal, by simp [hCurLen],
                    vkAlg_set_pref_preserve (by omega) (by omega) hDstIdx hPrefEq,
                    vkAlg_set_out_bd hDstIdx (by dsimp [dVal]; omega) hOutBd, ?_, by fperm hmSt⟩
                  rw [vkAlgLimbsVal_drop_take_set_hi hDstIdx, hHiStep, hLoStep]
                  have h1 : vkAlgLimbBase ^ k.toNat * dVal +
                      vkAlgLimbBase ^ k.toNat *
                        (if k.toNat < lo.len then st.limbs.getD (lo.off + k.toNat) 0 else 0) +
                      vkAlgLimbBase ^ k.toNat * borrow.toNat =
                      vkAlgLimbBase ^ k.toNat * curLimbs[hi.off + k.toNat] := by
                    rw [← Nat.mul_add, ← Nat.mul_add]; congr 1; dsimp [dVal, laN, lbN]; omega
                  have h0Bv : (0 : BitVec 64).toNat = 0 := rfl
                  rw [h0Bv, Nat.mul_zero, Nat.add_zero]; omega
                · ftactic =>
                  have hLtN : laN < lbN + borrow.toNat := by omega
                  let dVal := laN + vkAlgLimbBase - (lbN + borrow.toNat)
                  have hDBv : BitVec.ofNat 64 laN + 0x100000000#64 -
                      (BitVec.ofNat 64 lbN + borrow) = BitVec.ofNat 64 dVal := by
                    apply BitVec.eq_of_toNat_eq
                    have hA1 : (BitVec.ofNat 64 laN + 0x100000000#64).toNat =
                        laN + vkAlgLimbBase := by
                      rw [BitVec.toNat_add, hLa64,
                        show (0x100000000#64 : BitVec 64).toNat = vkAlgLimbBase from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hA1, hNeedAdd]; omega),
                      hA1, hNeedAdd, vkAlg_bv64_ofNat_toNat (by dsimp [dVal]; omega)]
                  obtain ⟨okSt, hmSt⟩ :=
                    vkAlg_limb_store_at dVal hStLen64 (by dsimp [dVal]; omega) hDstIdx (by omega)
                      (fperm% hCurM : (VkAlgU64ArrayAt limbsPtr curLimbs ⋆ _) ml')
                  change wp _ _ _ (Expr.store (t := i64)
                    (Arg.var (BitVec.ofNat 64 laN + 0x100000000#64 - (BitVec.ofNat 64 lbN +
                      borrow))) _ _) ml'
                  rw [hDBv]; apply vkAlg_wp_store64 okSt; sym => fsteps_nogrp; ftactic =>
                  refine ⟨curLimbs.set (st.len + k.toNat) dVal, by simp [hCurLen],
                    vkAlg_set_pref_preserve (by omega) (by omega) hDstIdx hPrefEq,
                    vkAlg_set_out_bd hDstIdx (by dsimp [dVal]; omega) hOutBd, ?_, by fperm hmSt⟩
                  rw [vkAlgLimbsVal_drop_take_set_hi hDstIdx, hHiStep, hLoStep]
                  have h1 : vkAlgLimbBase ^ k.toNat * dVal +
                      vkAlgLimbBase ^ k.toNat *
                        (if k.toNat < lo.len then st.limbs.getD (lo.off + k.toNat) 0 else 0) +
                      vkAlgLimbBase ^ k.toNat * borrow.toNat =
                      vkAlgLimbBase ^ k.toNat * curLimbs[hi.off + k.toNat] +
                      vkAlgLimbBase ^ (k.toNat + 1) := by
                    rw [Nat.pow_succ, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]
                    congr 1; dsimp [dVal, laN, lbN]; omega
                  have h1Bv : (1 : BitVec 64).toNat = 1 := rfl
                  rw [h1Bv, Nat.mul_one]; omega
          · intro Jlb hJlb; sym =>
              fsteps_nogrp
              · ftactic =>
                have hkl : k.toNat < lo.len := by omega
                have hLoIdx : lo.off + k.toNat < curLimbs.length := by have := hInLo.1; omega
                have hLdLo := vkAlg_limb_load_at hLoO64 hLoIdx (by omega)
                  (fperm% hCurM : (VkAlgU64ArrayAt limbsPtr curLimbs ⋆ _) ml)
                have hLoGet : curLimbs[lo.off + k.toNat]'hLoIdx =
                    st.limbs.getD (lo.off + k.toNat) 0 := by
                  have h1 := hPrefEq (lo.off + k.toNat) (by have := hInLo.1; omega)
                  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hLoIdx,
                    Option.getD_some] at h1
                apply vkAlg_wp_load64 hLdLo; sym => fsteps_nogrp; ftactic =>
                  exact ⟨rfl, by simp [hkl, hLoGet]⟩
              · ftactic =>
                have hkl : ¬ k.toNat < lo.len := by omega
                exact ⟨rfl, by simp [hkl]⟩
        · ftactic =>
          have hkEq : k.toNat = hi.len := by omega
          rw [hkEq] at hSumInv hOutBd
          rw [vkAlgLimbsVal_take_ge (xs := vkAlgNumSlice st.limbs lo)
                (by rw [vkAlgNumSlice_length hInLo.2.1 hInLo.2.2.1]; exact hLoLeHi),
              vkAlgLimbsVal_take_ge (xs := vkAlgNumSlice st.limbs hi)
                (by rw [vkAlgNumSlice_length hInHi.2.1 hInHi.2.2.1]; exact Nat.le_refl _)]
            at hSumInv
          have hOutLtPow : vkAlgLimbsVal ((curLimbs.drop st.len).take hi.len) <
              vkAlgLimbBase ^ hi.len := by
            have h := vkAlgLimbsVal_lt_pow ((curLimbs.drop st.len).take hi.len) fun w hw => by
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
              have hj' : j < hi.len := by simp [hCurLen] at hj; omega
              have := hOutBd j hj'
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                Option.getD_some] at this
              simpa [List.getElem_take, List.getElem_drop] using this
            have hl : ((curLimbs.drop st.len).take hi.len).length = hi.len := by
              simp [hCurLen]; omega
            rwa [hl] at h
          have hBr0 : borrow.toNat = 0 := by
            by_cases hb1 : borrow.toNat = 1
            · rw [hb1, Nat.mul_one] at hSumInv; omega
            · omega
          rw [hBr0, Nat.mul_zero, Nat.add_zero] at hSumInv
          have hDiffVal : vkAlgLimbsVal ((curLimbs.drop st.len).take hi.len) =
              vkAlgLimbsVal (vkAlgNumSlice st.limbs hi) -
                vkAlgLimbsVal (vkAlgNumSlice st.limbs lo) := by omega
          floop_inv
            (inv := fun (olBv, ()) mlT =>
              mlT = ml ∧ olBv.toNat ≤ hi.len ∧
              vkAlgLimbsVal ((curLimbs.drop st.len).take olBv.toNat) =
                vkAlgLimbsVal (vkAlgNumSlice st.limbs hi) -
                  vkAlgLimbsVal (vkAlgNumSlice st.limbs lo))
            (μ := fun (olBv, ()) => olBv.toNat)
          · fjump
            exact ⟨rfl, by rw [hHiL64]; exact Nat.le_refl _, by rw [hHiL64]; exact hDiffVal⟩
          · rename_i ihT hOlLe hOlVal
            apply wp_join_group (ts := [])
              (P := fun () mlE => mlE = ml ∧ 0 < olBv.toNat ∧
                0 < curLimbs.getD (st.len + olBv.toNat - 1) 0)
            · rintro _Je ⟨⟩ mlE ⟨rfl, hOlPos, hTopNz⟩
              exact vkAlg_arena_commit_wp (olBv := olBv) hWf hRm hRn01 hOlPos (by omega) hCurLen
                hPrefEq (fun j hj => hOutBd j (by omega)) hTopNz hOlVal hCurM hQ
            · intro Je hJe
              sym =>
                fsteps_nogrp
                · ftactic =>
                  have hOlPos : 0 < olBv.toNat := by omega
                  have hTopIdx : st.len + (olBv.toNat - 1) < curLimbs.length := by omega
                  have hAddr : (BitVec.ofNat 64 st.len + olBv - 1#64).toNat =
                      st.len + (olBv.toNat - 1) := by
                    have h1 : (BitVec.ofNat 64 st.len + olBv).toNat = st.len + olBv.toNat := by
                      rw [BitVec.toNat_add, hStLen64, Nat.mod_eq_of_lt (by omega)]
                    have h1Bv : (1#64 : BitVec 64).toNat = 1 := rfl
                    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h1, h1Bv]; omega), h1, h1Bv]
                    omega
                  have hLdTop : loadVal ml i64
                      (limbsPtr + (BitVec.ofNat 64 st.len + olBv - 1#64) * (8 : BitVec 64)) =
                      some (BitVec.ofNat 64 (curLimbs[st.len + (olBv.toNat - 1)]'hTopIdx)) := by
                    rw [vkAlg_bv64_mul8, hAddr]
                    exact vkAlgU64ArrayAt_load hTopIdx
                      (fperm% hCurM : (VkAlgU64ArrayAt limbsPtr curLimbs ⋆ _) ml)
                  have hTopLt64 : curLimbs[st.len + (olBv.toNat - 1)]'hTopIdx < 2 ^ 64 := by
                    have := hOutBd (olBv.toNat - 1) (by omega)
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hTopIdx,
                      Option.getD_some] at this; omega
                  apply vkAlg_wp_load64 hLdTop; sym =>
                    fsteps_nogrp
                    · ftactic =>
                      have hSub : (olBv - 1).toNat = olBv.toNat - 1 := vkAlg_bv64_sub1_toNat hOlPos
                      omega
                    · ftactic =>
                      have hSub : (olBv - 1).toNat = olBv.toNat - 1 := vkAlg_bv64_sub1_toNat hOlPos
                      have hTop0 := vkAlg_bv64_eq0_nat hTopLt64 (by assumption)
                      refine ⟨rfl, by omega, ?_⟩
                      rw [hSub]
                      have hkD : olBv.toNat - 1 < (curLimbs.drop st.len).length := by
                        simp [hCurLen]; omega
                      have htr := vkAlgLimbsVal_trim_zero hkD (by simp [List.getElem_drop, hTop0])
                      rw [show olBv.toNat - 1 + 1 = olBv.toNat by omega] at htr; rwa [← htr]
                    · ftactic =>
                      have hTopNz := vkAlg_bv64_ne0_pos (by assumption : BitVec.ofNat 64 _ ≠ 0#64)
                      refine ⟨rfl, hOlPos, ?_⟩
                      rw [show st.len + olBv.toNat - 1 = st.len + (olBv.toNat - 1) by omega,
                        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hTopIdx]; exact hTopNz
                · ftactic =>
                  have h0Bv : (0 : BitVec 64).toNat = 0 := rfl
                  have hOl0 : olBv.toNat = 0 := by omega
                  rw [hOl0] at hOlVal; simp [vkAlgLimbsVal] at hOlVal; omega

/-! ## 4. `brep_vkalg_bi_add_sub_wp` (fn 7) -/

public theorem brep_vkalg_bi_add_sub_wp (Γ : Env)
    (hMag : Γ.Has "brep_vkalg_bi_cmp_mag" brepVkAlgBiCmpMagSpec)
    (hAdd : Γ.Has "brep_vkalg_mag_add" brepVkAlgMagAddSpec)
    (hSub : Γ.Has "brep_vkalg_mag_sub" brepVkAlgMagSubSpec) :
    ∀ xs m Q X, brepVkAlgBiAddSubSpec xs m Q X →
      Func.wp Γ brep_vkalg_bi_add_sub.body xs m Q X := by
  dsimp [brep_vkalg_bi_add_sub]
  rintro ⟨arenaPtr, aPtr, bPtr, flipBv, outPtr, ⟨⟩⟩ m Q X
    ⟨limbsPtr, tmpPtr, st, a, b, R, hInA, hInB, hm0, hRoR, hQ⟩
  obtain ⟨mR, hRm, _, _, hARo, hBRo, hWf, hmEq0, hmAr0⟩ := vkAlg_arena_ro2_open hm0 hRoR
  have hLenLeCap := hWf.1; have hCapLeMax := hWf.2.1; have hLimbsLen := hWf.2.2.1
  have hALeSt := hInA.1; have hBLeSt := hInB.1
  have hMaxV : vkAlgMaxCount = 0x0FFFFFFF := rfl
  have hAOff64 := vkAlg_bv64_ofNat_toNat hARo.1; have hALen64 := vkAlg_bv64_ofNat_toNat hARo.2.1
  have hANeg64 := vkAlg_bv64_ofNat_toNat hARo.2.2.1
  have hBOff64 := vkAlg_bv64_ofNat_toNat hBRo.1; have hBLen64 := vkAlg_bv64_ofNat_toNat hBRo.2.1
  have hFlip01 : flipBv.toNat % 2 ≤ 1 := by omega
  have hFlipBv : (flipBv &&& 1#64) = BitVec.ofNat 64 (flipBv.toNat % 2) := by
    apply BitVec.eq_of_toNat_eq; rw [vkAlg_bv64_and1_toNat, vkAlg_bv64_ofNat_toNat (by omega)]
  let bEffNeg : Nat := if b.len = 0 then 0 else if b.neg = flipBv.toNat % 2 then 0 else 1
  have hBEff01 : bEffNeg ≤ 1 := by dsimp [bEffNeg]; split <;> (try split) <;> omega
  let target : Int :=
    if flipBv.toNat % 2 = 1 then vkAlgNumVal st.limbs a - vkAlgNumVal st.limbs b
    else vkAlgNumVal st.limbs a + vkAlgNumVal st.limbs b
  have hTargetVal : target =
      (if a.neg = 1 then -(vkAlgLimbsVal (vkAlgNumSlice st.limbs a) : Int)
       else (vkAlgLimbsVal (vkAlgNumSlice st.limbs a) : Int)) +
      (if bEffNeg = 1 then -(vkAlgLimbsVal (vkAlgNumSlice st.limbs b) : Int)
       else (vkAlgLimbsVal (vkAlgNumSlice st.limbs b) : Int)) := by
    dsimp only [target, bEffNeg]; unfold vkAlgNumVal
    by_cases hbl : b.len = 0
    · have hb0 := hInB.2.2.2.2.1 hbl
      have hvb : vkAlgLimbsVal (vkAlgNumSlice st.limbs b) = 0 := by
        simp [vkAlgNumSlice, hbl, vkAlgLimbsVal]
      simp only [hbl, hb0, hvb, ↓reduceIte, show (0 = 1) = False by decide]; split <;> omega
    · have hbN := hInB.2.2.2.1
      by_cases hfl : flipBv.toNat % 2 = 1
      · simp only [hbl, hfl, ↓reduceIte]
        by_cases hbn : b.neg = 1
        · simp [hbn]
        · have hb0 : b.neg = 0 := by omega
          simp [hb0]; omega
      · have hfl0 : flipBv.toNat % 2 = 0 := by omega
        simp only [hbl, hfl0, show (0 = 1) = False by decide, ↓reduceIte]
        by_cases hbn : b.neg = 1
        · simp [hbn]
        · have hb0 : b.neg = 0 := by omega
          simp [hb0]
  unfold Func.wp brep_vkalg_bi_add_sub_body
  apply vkAlg_wp_load64 hARo.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hBRo.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
  apply wp_join_group (ts := [i64]) (P :=
    fun (anegBv, ()) ml => ml = m ∧ anegBv = BitVec.ofNat 64 a.neg)
  · rintro _Ja ⟨anegBv, ⟨⟩⟩ ml ⟨rfl, rfl⟩
    sym => fsteps_nogrp; ftactic =>
    apply wp_join_group (ts := [i64]) (P :=
      fun (bnegBv, ()) ml1 => ml1 = ml ∧ bnegBv = BitVec.ofNat 64 bEffNeg)
    · rintro _Jb ⟨bnegBv, ⟨⟩⟩ ml1 ⟨rfl, rfl⟩
      sym => fsteps_nogrp; ftactic =>
      apply wp_join_group (ts := []) (P := fun () ml2 => ml2 = ml1 ∧ ¬ (a.len = 0 ∧ b.len = 0))
      · rintro _Jz ⟨⟩ ml2 ⟨rfl, hNotBoth0⟩
        sym =>
          fsteps_nogrp
          · ftactic =>
            have ha0 := vkAlg_bv64_eq0_nat hARo.2.1 (by assumption)
            have hbPos : 0 < b.len := Nat.pos_of_ne_zero fun h => hNotBoth0 ⟨ha0, h⟩
            apply wp_call_of_spec; apply hAdd; dsimp only [vals, Arg.val, brepVkAlgMagAddSpec]
            refine ⟨limbsPtr, tmpPtr, st, b, a, R, hInB, hInA, hbPos, by omega,
              by rw [vkAlg_bv64_ofNat_toNat (by omega)]; exact hBEff01, hm0,
              fun m' hm' => ⟨(hRoR m' hm').2, (hRoR m' hm').1⟩, ?_⟩
            have hTeq : (if (BitVec.ofNat 64 bEffNeg).toNat = 1 then
                -((vkAlgLimbsVal (vkAlgNumSlice st.limbs b) +
                   vkAlgLimbsVal (vkAlgNumSlice st.limbs a) : Nat) : Int)
              else ((vkAlgLimbsVal (vkAlgNumSlice st.limbs b) +
                     vkAlgLimbsVal (vkAlgNumSlice st.limbs a) : Nat) : Int)) = target := by
              rw [vkAlg_bv64_ofNat_toNat (by omega), hTargetVal]
              have hva : vkAlgLimbsVal (vkAlgNumSlice st.limbs a) = 0 := by
                simp [vkAlgNumSlice, ha0, vkAlgLimbsVal]
              rw [hInA.2.2.2.2.1 ha0, hva]; by_cases h1 : bEffNeg = 1 <;> simp [h1]
            rw [hTeq]; exact hQ
          · ftactic =>
            have hb0 := vkAlg_bv64_eq0_nat hBRo.2.1 (by assumption)
            have haPos : 0 < a.len := Nat.pos_of_ne_zero fun h => hNotBoth0 ⟨h, hb0⟩
            apply wp_call_of_spec; apply hAdd; dsimp only [vals, Arg.val, brepVkAlgMagAddSpec]
            refine ⟨limbsPtr, tmpPtr, st, a, b, R, hInA, hInB, haPos, by omega,
              by rw [hANeg64]; exact hInA.2.2.2.1, hm0, hRoR, ?_⟩
            have hTeq : (if (BitVec.ofNat 64 a.neg).toNat = 1 then
                -((vkAlgLimbsVal (vkAlgNumSlice st.limbs a) +
                   vkAlgLimbsVal (vkAlgNumSlice st.limbs b) : Nat) : Int)
              else ((vkAlgLimbsVal (vkAlgNumSlice st.limbs a) +
                     vkAlgLimbsVal (vkAlgNumSlice st.limbs b) : Nat) : Int)) = target := by
              rw [hANeg64, hTargetVal]
              have hvb : vkAlgLimbsVal (vkAlgNumSlice st.limbs b) = 0 := by
                simp [vkAlgNumSlice, hb0, vkAlgLimbsVal]
              have hbn0 : bEffNeg = 0 := by dsimp [bEffNeg]; simp [hb0]
              rw [hbn0, hvb]; by_cases h1 : a.neg = 1 <;> simp [h1]
            rw [hTeq]; exact hQ
          · ftactic =>
            have haPos := vkAlg_bv64_ne0_pos (by assumption : BitVec.ofNat 64 a.len ≠ 0#64)
            have hNegEq : a.neg = bEffNeg := by
              have := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 a.neg =
                BitVec.ofNat 64 bEffNeg)
              rwa [hANeg64, vkAlg_bv64_ofNat_toNat (by omega)] at this
            have hGe : b.len ≤ a.len := by omega
            apply wp_call_of_spec; apply hAdd; dsimp only [vals, Arg.val, brepVkAlgMagAddSpec]
            refine ⟨limbsPtr, tmpPtr, st, a, b, R, hInA, hInB, haPos, hGe,
              by rw [hANeg64]; exact hInA.2.2.2.1, hm0, hRoR, ?_⟩
            have hTeq : (if (BitVec.ofNat 64 a.neg).toNat = 1 then
                -((vkAlgLimbsVal (vkAlgNumSlice st.limbs a) +
                   vkAlgLimbsVal (vkAlgNumSlice st.limbs b) : Nat) : Int)
              else ((vkAlgLimbsVal (vkAlgNumSlice st.limbs a) +
                     vkAlgLimbsVal (vkAlgNumSlice st.limbs b) : Nat) : Int)) = target := by
              rw [hANeg64, hTargetVal, ← hNegEq]
              by_cases h1 : a.neg = 1
              · simp only [h1, ↓reduceIte, Int.natCast_add]; rw [Int.neg_add]
              · simp only [h1, ↓reduceIte, Int.natCast_add]
            rw [hTeq]; exact hQ
          · ftactic =>
            have hbPos := vkAlg_bv64_ne0_pos (by assumption : BitVec.ofNat 64 b.len ≠ 0#64)
            have hNegEq : a.neg = bEffNeg := by
              have := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 a.neg =
                BitVec.ofNat 64 bEffNeg)
              rwa [hANeg64, vkAlg_bv64_ofNat_toNat (by omega)] at this
            have hLe : a.len ≤ b.len := by omega
            apply wp_call_of_spec; apply hAdd; dsimp only [vals, Arg.val, brepVkAlgMagAddSpec]
            refine ⟨limbsPtr, tmpPtr, st, b, a, R, hInB, hInA, hbPos, hLe,
              by rw [hANeg64]; exact hInA.2.2.2.1, hm0,
              fun m' hm' => ⟨(hRoR m' hm').2, (hRoR m' hm').1⟩, ?_⟩
            have hTeq : (if (BitVec.ofNat 64 a.neg).toNat = 1 then
                -((vkAlgLimbsVal (vkAlgNumSlice st.limbs b) +
                   vkAlgLimbsVal (vkAlgNumSlice st.limbs a) : Nat) : Int)
              else ((vkAlgLimbsVal (vkAlgNumSlice st.limbs b) +
                     vkAlgLimbsVal (vkAlgNumSlice st.limbs a) : Nat) : Int)) = target := by
              rw [hANeg64, hTargetVal, ← hNegEq]
              by_cases h1 : a.neg = 1
              · simp only [h1, ↓reduceIte, Int.natCast_add]; rw [Int.neg_add, Int.add_comm]
              · simp only [h1, ↓reduceIte, Int.natCast_add]; rw [Int.add_comm]
            rw [hTeq]; exact hQ
          ftactic =>
          have haPos := vkAlg_bv64_ne0_pos (by assumption : BitVec.ofNat 64 a.len ≠ 0#64)
          have hbPos := vkAlg_bv64_ne0_pos (by assumption : BitVec.ofNat 64 b.len ≠ 0#64)
          have hOppNeg : a.neg ≠ bEffNeg := fun h =>
            (by assumption : BitVec.ofNat 64 a.neg ≠ BitVec.ofNat 64 bEffNeg) (by rw [h])
          have hArrRo : VkAlgU64RoArrayAt limbsPtr st.limbs ml2 :=
            vkAlgU64ArrayAt_to_ro (by omega)
              (fperm% hmAr0 : (VkAlgU64ArrayAt limbsPtr st.limbs ⋆ _) ml2)
          apply vkAlg_wp_load64 hARo.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_load64 hBRo.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hMag; dsimp only [vals, Arg.val, brepVkAlgBiCmpMagSpec]
          refine ⟨st.limbs, hArrRo, ?_, ?_, ?_⟩
          · rw [hAOff64, hALen64]; exact ⟨hInA.2.1, hInA.2.2.1, Nat.zero_le _, fun _ => rfl,
              hInA.2.2.2.2.2.1, hInA.2.2.2.2.2.2⟩
          · rw [hBOff64, hBLen64]; exact ⟨hInB.2.1, hInB.2.2.1, Nat.zero_le _, fun _ => rfl,
              hInB.2.2.2.2.2.1, hInB.2.2.2.2.2.2⟩
          · simp only [hAOff64, hALen64, hBOff64, hBLen64]
            let magA := vkAlgLimbsVal (vkAlgNumSlice st.limbs a)
            let magB := vkAlgLimbsVal (vkAlgNumSlice st.limbs b)
            change wp _ _ _ _ _
            sym =>
              fsteps_nogrp
              · ftactic =>
                have hMagEq : magA = magB := by
                  have hz := vkAlg_intSign_bv_eq0 (by assumption :
                    BitVec.ofInt 64 (vkAlgIntSign ((magA : Int) - (magB : Int))) = 0#64)
                  omega
                have hT0 : target = 0 := by
                  rw [hTargetVal]; have := hInA.2.2.2.1
                  by_cases ha1 : a.neg = 1 <;> by_cases hb1 : bEffNeg = 1 <;>
                    simp [ha1, hb1, show vkAlgLimbsVal (vkAlgNumSlice st.limbs a) =
                      vkAlgLimbsVal (vkAlgNumSlice st.limbs b) from hMagEq] at hOppNeg ⊢ <;> omega
                exact vkAlg_store_zero_wp hWf hRm hT0 hmEq0 hQ
              · ftactic =>
                have hLt : magB < magA := by
                  have hp := vkAlg_intSign_bv_sgt0 (by assumption : (0#64 : BitVec 64).slt
                    (BitVec.ofInt 64 (vkAlgIntSign ((magA : Int) - (magB : Int)))) = true)
                  omega
                have hLeLen : b.len ≤ a.len := Classical.byContradiction fun hgt => by
                  have hTopB : 0 < (vkAlgNumSlice st.limbs b).getD
                      ((vkAlgNumSlice st.limbs b).length - 1) 0 := by
                    rw [vkAlgNumSlice_length hInB.2.1 hInB.2.2.1,
                      vkAlgNumSlice_getD hInB.2.1 hInB.2.2.1 (by omega)]
                    have ht := hInB.2.2.2.2.2.2 hbPos
                    rwa [show b.off + (b.len - 1) = b.off + b.len - 1 by omega]
                  have := vkAlgLimbsVal_lt_of_len_lt (vkAlg_slice_all_lt_base hInA.2) hTopB
                    (by rw [vkAlgNumSlice_length hInA.2.1 hInA.2.2.1,
                      vkAlgNumSlice_length hInB.2.1 hInB.2.2.1]; omega)
                  dsimp [magA, magB] at hLt; omega
                apply wp_call_of_spec; apply hSub; dsimp only [vals, Arg.val, brepVkAlgMagSubSpec]
                refine ⟨limbsPtr, tmpPtr, st, a, b, R, hInA, hInB, haPos, hLeLen,
                  by rw [hANeg64]; exact hInA.2.2.2.1, hLt, hm0, hRoR, ?_⟩
                have hTeq : (if (BitVec.ofNat 64 a.neg).toNat = 1 then
                    -((vkAlgLimbsVal (vkAlgNumSlice st.limbs a) -
                       vkAlgLimbsVal (vkAlgNumSlice st.limbs b) : Nat) : Int)
                  else ((vkAlgLimbsVal (vkAlgNumSlice st.limbs a) -
                         vkAlgLimbsVal (vkAlgNumSlice st.limbs b) : Nat) : Int)) = target := by
                  have hLeBA : vkAlgLimbsVal (vkAlgNumSlice st.limbs b) ≤
                      vkAlgLimbsVal (vkAlgNumSlice st.limbs a) := Nat.le_of_lt hLt
                  rw [hANeg64, hTargetVal, Int.ofNat_sub hLeBA]; have := hInA.2.2.2.1
                  by_cases ha1 : a.neg = 1 <;> by_cases hb1 : bEffNeg = 1
                  · exact absurd (ha1.trans hb1.symm) hOppNeg
                  · simp only [ha1, hb1, ↓reduceIte]
                    rw [Int.neg_sub, Int.sub_eq_add_neg, Int.add_comm]
                  · simp only [ha1, hb1, ↓reduceIte]; exact Int.sub_eq_add_neg
                  · exact absurd (by omega : a.neg = bEffNeg) hOppNeg
                rw [hTeq]; exact hQ
              · ftactic =>
                have hLt : magA < magB := by
                  have hn := vkAlg_intSign_bv_slt0
                    (by assumption : BitVec.ofInt 64 (vkAlgIntSign ((magA : Int) - (magB : Int))) ≠
                      0#64)
                    (by assumption : (0#64 : BitVec 64).slt
                      (BitVec.ofInt 64 (vkAlgIntSign ((magA : Int) - (magB : Int)))) = false)
                  omega
                have hLeLen : a.len ≤ b.len := Classical.byContradiction fun hgt => by
                  have hTopA : 0 < (vkAlgNumSlice st.limbs a).getD
                      ((vkAlgNumSlice st.limbs a).length - 1) 0 := by
                    rw [vkAlgNumSlice_length hInA.2.1 hInA.2.2.1,
                      vkAlgNumSlice_getD hInA.2.1 hInA.2.2.1 (by omega)]
                    have ht := hInA.2.2.2.2.2.2 haPos
                    rwa [show a.off + (a.len - 1) = a.off + a.len - 1 by omega]
                  have := vkAlgLimbsVal_lt_of_len_lt (vkAlg_slice_all_lt_base hInB.2) hTopA
                    (by rw [vkAlgNumSlice_length hInA.2.1 hInA.2.2.1,
                      vkAlgNumSlice_length hInB.2.1 hInB.2.2.1]; omega)
                  dsimp [magA, magB] at hLt; omega
                apply wp_call_of_spec; apply hSub; dsimp only [vals, Arg.val, brepVkAlgMagSubSpec]
                refine ⟨limbsPtr, tmpPtr, st, b, a, R, hInB, hInA, hbPos, hLeLen,
                  by rw [vkAlg_bv64_ofNat_toNat (by omega)]; exact hBEff01, hLt, hm0,
                  fun m' hm' => ⟨(hRoR m' hm').2, (hRoR m' hm').1⟩, ?_⟩
                have hTeq : (if (BitVec.ofNat 64 bEffNeg).toNat = 1 then
                    -((vkAlgLimbsVal (vkAlgNumSlice st.limbs b) -
                       vkAlgLimbsVal (vkAlgNumSlice st.limbs a) : Nat) : Int)
                  else ((vkAlgLimbsVal (vkAlgNumSlice st.limbs b) -
                         vkAlgLimbsVal (vkAlgNumSlice st.limbs a) : Nat) : Int)) = target := by
                  have hLeAB : vkAlgLimbsVal (vkAlgNumSlice st.limbs a) ≤
                      vkAlgLimbsVal (vkAlgNumSlice st.limbs b) := Nat.le_of_lt hLt
                  rw [vkAlg_bv64_ofNat_toNat (by omega), hTargetVal, Int.ofNat_sub hLeAB]
                  have := hInA.2.2.2.1
                  by_cases ha1 : a.neg = 1 <;> by_cases hb1 : bEffNeg = 1
                  · exact absurd (ha1.trans hb1.symm) hOppNeg
                  · simp only [ha1, hb1, ↓reduceIte]
                    rw [Int.sub_eq_add_neg, Int.add_comm]
                  · simp only [ha1, hb1, ↓reduceIte]
                    rw [Int.neg_sub, Int.sub_eq_add_neg]
                  · exact absurd (by omega : a.neg = bEffNeg) hOppNeg
                rw [hTeq]; exact hQ
      · intro Jz hJz; sym =>
          fsteps_nogrp
          · ftactic =>
            have ha0 := vkAlg_bv64_eq0_nat hARo.2.1 (by assumption)
            have hb0 := vkAlg_bv64_eq0_nat hBRo.2.1 (by assumption)
            have hT0 : target = 0 := by
              dsimp [target]; rw [(vkAlgNumVal_eq_zero_iff hInA.2).mpr ha0,
                (vkAlgNumVal_eq_zero_iff hInB.2).mpr hb0]; split <;> rfl
            exact vkAlg_store_zero_wp hWf hRm hT0 hmEq0 hQ
          · ftactic => exact ⟨rfl, fun ⟨_, hb0⟩ =>
              (by assumption : BitVec.ofNat 64 b.len ≠ 0#64) (by rw [hb0])⟩
          · ftactic => exact ⟨rfl, fun ⟨ha0, _⟩ =>
              (by assumption : BitVec.ofNat 64 a.len ≠ 0#64) (by rw [ha0])⟩
    · intro Jb hJb; sym =>
        fsteps_nogrp
        · ftactic =>
          apply vkAlg_wp_load64 hBRo.2.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
          have hbNe0 : b.len ≠ 0 := Nat.ne_of_gt (vkAlg_bv64_ne0_pos (by assumption))
          refine ⟨rfl, BitVec.eq_of_toNat_eq ?_⟩
          change (BitVec.ofNat 64 b.neg ^^^ (flipBv &&& 1#64)).toNat =
            (BitVec.ofNat 64 bEffNeg).toNat
          rw [hFlipBv, vkAlg_bv64_xor01_toNat hInB.2.2.2.1 hFlip01,
            vkAlg_bv64_ofNat_toNat (by omega)]
          dsimp [bEffNeg]; simp [hbNe0]
        · ftactic =>
          have hb0 := vkAlg_bv64_eq0_nat hBRo.2.1 (by assumption)
          exact ⟨rfl, by dsimp [bEffNeg]; simp [hb0]⟩
  · intro Ja hJa; sym =>
      fsteps_nogrp
      · ftactic => apply vkAlg_wp_load64 hARo.2.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
          exact ⟨rfl, rfl⟩
      · ftactic =>
        have ha0 := vkAlg_bv64_eq0_nat hARo.2.1 (by assumption)
        exact ⟨rfl, by rw [hInA.2.2.2.2.1 ha0]; rfl⟩

/-! ## 5. `brep_vkalg_bi_mul_wp` (fn 8) -/

private theorem vkAlg_mul_finish_wp {Γ : Env} {Q : Cont [i64]}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {arenaPtr aPtr bPtr outPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {a b : VkAlgNumModel} {R : Mem 64 → Prop} {mR mlI : Mem 64}
    {outL : List Nat} (hRm : R mR)
    (hARoR : VkAlgNumRoAt aPtr a mR) (hBRoR : VkAlgNumRoAt bPtr b mR)
    (hWf : st.Wf) (hInA : VkAlgNumInArena st a) (hInB : VkAlgNumInArena st b)
    (hFit : a.len + b.len ≤ st.cap - st.len)
    (hOLen : outL.length = st.cap)
    (hPrefI : ∀ p, p < st.len → outL.getD p 0 = st.limbs.getD p 0)
    (hBdI : ∀ t, t < a.len + b.len → outL.getD (st.len + t) 0 < vkAlgLimbBase)
    (hOutM : (array64 arenaPtr
        [limbsPtr, BitVec.ofNat 64 st.len, BitVec.ofNat 64 st.cap, tmpPtr] ⋆
       VkAlgU64ArrayAt limbsPtr outL ⋆ VkAlgNumSlot outPtr ⋆ Eq mR) mlI)
    (hQ : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      (rc = 1#64 ∨ rc = 5#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∃ res, VkAlgNumInArena st' res ∧
        vkAlgNumVal st'.limbs res = vkAlgNumVal st.limbs a * vkAlgNumVal st.limbs b ∧
        (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgNumAt outPtr res ⋆ R) m') →
      (rc = 5#64 → (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgNumSlot outPtr ⋆ R) m') →
      Q (rc, ()) m')
    {outLen : Nat} (hOlPos : 0 < outLen) (hOlLe : outLen ≤ a.len + b.len)
    (hTopNz : 0 < outL.getD (st.len + outLen - 1) 0)
    (hValF : vkAlgLimbsVal ((outL.drop st.len).take outLen) =
      vkAlgLimbsVal (vkAlgNumSlice st.limbs a) * vkAlgLimbsVal (vkAlgNumSlice st.limbs b)) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var (BitVec.ofNat 64 st.len), Arg.var (BitVec.ofNat 64 outLen),
                     ()) } fun nl =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var arenaPtr, Arg.imm 8#64, ()) } fun al =>
       Expr.store (t := i64) (Arg.var nl.1) (Arg.var al.1)
         (Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 st.len)) (Arg.var outPtr)
           (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var outPtr, Arg.imm 8#64, ()) } fun olp =>
            Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 outLen)) (Arg.var olp.1)
              (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var aPtr, Arg.imm 16#64, ()) } fun anp =>
               Expr.load i64 (Arg.var anp.1) fun an =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var bPtr, Arg.imm 16#64, ()) } fun bnp =>
               Expr.load i64 (Arg.var bnp.1) fun bn =>
               Expr.let_ { sig := [i64, i64], code := OpCode.xor i64,
                           args := (Arg.var an, Arg.var bn, ()) } fun xn =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var outPtr, Arg.imm 16#64, ()) } fun onp =>
               Expr.store (t := i64) (Arg.var xn.1) (Arg.var onp.1)
                 (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var outPtr, Arg.imm 24#64, ()) } fun opp =>
                  Expr.store (t := i64) (Arg.imm 0#64) (Arg.var opp.1)
                    (Expr.ret (Arg.imm 1#64, ()))))))) mlI := by
  have hLenLeCap := hWf.1; have hCapLeMax := hWf.2.1; have hLimbsBd := hWf.2.2.2
  have hMaxV : vkAlgMaxCount = 0x0FFFFFFF := rfl
  have hStLen64 := vkAlg_bv64_ofNat_toNat (n := st.len) (by omega)
  let rneg : Nat := if a.neg = b.neg then 0 else 1
  have hNewLenBv : BitVec.ofNat 64 st.len + BitVec.ofNat 64 outLen =
      BitVec.ofNat 64 (st.len + outLen) := BitVec.eq_of_toNat_eq
    (by rw [BitVec.toNat_add, hStLen64, vkAlg_bv64_ofNat_toNat (by omega),
          Nat.mod_eq_of_lt (by omega), vkAlg_bv64_ofNat_toNat (by omega)])
  let st' : VkAlgArenaState := ⟨outL, st.len + outLen, st.cap⟩
  have hWf' : st'.Wf := by
    refine ⟨by dsimp [st']; omega, hCapLeMax, hOLen, fun idx hidx => ?_⟩
    dsimp only [st'] at hidx
    by_cases hlt : idx < st.len
    · rw [hPrefI idx hlt]; exact hLimbsBd idx hlt
    · have := hBdI (idx - st.len) (by omega)
      rwa [show st.len + (idx - st.len) = idx by omega] at this
  let resN : VkAlgNumModel := ⟨st.len, outLen, rneg, 0⟩
  have hXorEq : (BitVec.ofNat 64 a.neg ^^^ BitVec.ofNat 64 b.neg) = BitVec.ofNat 64 rneg :=
    BitVec.eq_of_toNat_eq (by
      rw [vkAlg_bv64_xor01_toNat hInA.2.2.2.1 hInB.2.2.2.1,
        vkAlg_bv64_ofNat_toNat (by dsimp [rneg]; split <;> omega)])
  obtain ⟨okLen, hmLen⟩ := vkAlgArenaLimbsAt_store_len
    (st := ⟨outL, st.len, st.cap⟩) (st.len + outLen) hWf' (by fperm hOutM)
  obtain ⟨ok0, ok1, ok2, ok3, hmOut⟩ := vkAlgNumSlot_store resN
    (by dsimp [resN]; omega) (by dsimp [resN]; omega)
    (by dsimp [resN, rneg]; split <;> omega) (by dsimp [resN]; omega)
    (fperm% hmLen : (VkAlgNumSlot outPtr ⋆ _) _)
  obtain ⟨_, hm2⟩ := vkAlg_numSlot_after_2stores
    (v0 := BitVec.ofNat 64 st.len) (v1 := BitVec.ofNat 64 outLen)
    (fperm% hmLen : (VkAlgNumSlot outPtr ⋆ _ ⋆ Eq mR) _)
  clear hOutM
  sym => fsteps_nogrp; ftactic =>
  rw [hNewLenBv]; apply vkAlg_wp_store64 okLen; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_store64 ok0; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_store64 ok1; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 (vkAlgNumRoAt_lift hm2 hARoR).2.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 (vkAlgNumRoAt_lift hm2 hBRoR).2.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
  rw [hXorEq]; apply vkAlg_wp_store64 ok2; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_store64_imm ok3; sym => fsteps_nogrp; ftactic =>
  apply hQ 1#64 st' _ (Or.inl rfl) hWf' ⟨rfl, by dsimp [st']; omega, hPrefI⟩
  · intro _
    refine ⟨resN, ⟨by dsimp [resN, st']; omega,
      ⟨by dsimp [resN, st']; omega, by dsimp [resN, st']; omega,
       by dsimp [resN, rneg]; split <;> omega, fun h0 => by dsimp [resN] at h0; omega,
       fun j hj => hBdI j (by dsimp [resN] at hj; omega), fun _ => hTopNz⟩⟩,
      ?_, fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hmOut : (_ ⋆ Eq mR) _))⟩
    unfold vkAlgNumVal; dsimp only [resN, st']
    rw [show vkAlgNumSlice outL ⟨st.len, outLen, rneg, 0⟩ = (outL.drop st.len).take outLen from rfl,
      hValF]
    exact vkAlgNumVal_mul_sign hInA.2.2.2.1 hInB.2.2.2.1
  · intro h; exact absurd h (by decide)

public theorem brep_vkalg_bi_mul_wp (Γ : Env) :
    ∀ xs m Q X, brepVkAlgBiMulSpec xs m Q X →
      Func.wp Γ brep_vkalg_bi_mul.body xs m Q X := by
  dsimp [brep_vkalg_bi_mul]
  rintro ⟨arenaPtr, aPtr, bPtr, outPtr, ⟨⟩⟩ m Q X
    ⟨limbsPtr, tmpPtr, st, a, b, R, hInA, hInB, hm0, hRoR, hQ⟩
  obtain ⟨mR, hRm, hARoR, hBRoR, hARo, hBRo, hWf, hmEq0, hmAr0⟩ := vkAlg_arena_ro2_open hm0 hRoR
  have hLenLeCap := hWf.1; have hCapLeMax := hWf.2.1
  have hLimbsLen := hWf.2.2.1; have hLimbsBd := hWf.2.2.2
  have hMaxV : vkAlgMaxCount = 0x0FFFFFFF := rfl; have hBaseV : vkAlgLimbBase = 0x100000000 := rfl
  have hStLen64 := vkAlg_bv64_ofNat_toNat (n := st.len) (by omega)
  have hStCap64 := vkAlg_bv64_ofNat_toNat (n := st.cap) (by omega)
  have hAO64 := vkAlg_bv64_ofNat_toNat hARo.1; have hAL64 := vkAlg_bv64_ofNat_toNat hARo.2.1
  have hBO64 := vkAlg_bv64_ofNat_toNat hBRo.1; have hBL64 := vkAlg_bv64_ofNat_toNat hBRo.2.1
  have hRet5 : Q (5#64, ()) m := hQ 5#64 st m (Or.inr rfl) hWf (vkAlgArenaExtends_refl st)
    (fun h => absurd h (by decide)) (fun _ => hm0)
  unfold Func.wp brep_vkalg_bi_mul_body
  apply vkAlg_wp_load64 hARo.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hARo.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hBRo.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hBRo.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
  apply wp_join_group (ts := []) (P := fun () ml => ml = m ∧ (a.len = 0 ∨ b.len = 0))
  · rintro _Jz ⟨⟩ ml ⟨hEqM, hZero⟩; subst ml
    have hP0 : vkAlgNumVal st.limbs a * vkAlgNumVal st.limbs b = 0 := by
      rcases hZero with ha0 | hb0
      · rw [(vkAlgNumVal_eq_zero_iff hInA.2).mpr ha0, Int.zero_mul]
      · rw [(vkAlgNumVal_eq_zero_iff hInB.2).mpr hb0, Int.mul_zero]
    sym => fsteps_nogrp; ftactic => exact vkAlg_store_zero_wp hWf hRm hP0 hmEq0 hQ
  · intro Jz hJz; sym =>
      fsteps_nogrp
      · ftactic => exact ⟨rfl, Or.inl (vkAlg_bv64_eq0_nat hARo.2.1 (by assumption))⟩
      · ftactic => exact ⟨rfl, Or.inr (vkAlg_bv64_eq0_nat hBRo.2.1 (by assumption))⟩
      · ftactic => exact hRet5
      · ftactic => exact hRet5
      · ftactic => exact hRet5
      ftactic =>
      have haPos := vkAlg_bv64_ne0_pos (by assumption : BitVec.ofNat 64 a.len ≠ 0#64)
      have hbPos := vkAlg_bv64_ne0_pos (by assumption : BitVec.ofNat 64 b.len ≠ 0#64)
      have hALeSt := hInA.1; have hBLeSt := hInB.1
      have hPLNat : (BitVec.ofNat 64 a.len + BitVec.ofNat 64 b.len).toNat = a.len + b.len := by
        rw [BitVec.toNat_add, hAL64, hBL64, Nat.mod_eq_of_lt (by omega)]
      have hFit : a.len + b.len ≤ st.cap - st.len := by omega
      clear hRet5 hARo hBRo
      floop_inv
        (inv := fun (z, ()) mlZ =>
          z.toNat ≤ a.len + b.len ∧
          ∃ curL : List Nat, curL.length = st.cap ∧
            (∀ p, p < st.len → curL.getD p 0 = st.limbs.getD p 0) ∧
            (∀ t, t < z.toNat → curL.getD (st.len + t) 0 = 0) ∧
            (array64 arenaPtr
              [limbsPtr, BitVec.ofNat 64 st.len, BitVec.ofNat 64 st.cap, tmpPtr] ⋆
             VkAlgU64ArrayAt limbsPtr curL ⋆ VkAlgNumSlot outPtr ⋆ Eq mR) mlZ)
        (μ := fun (z, ()) => a.len + b.len - z.toNat)
      · fjump
        exact ⟨Nat.zero_le _, st.limbs, hLimbsLen, fun _ _ => rfl,
          fun _ ht => by simp at ht, by fperm hmAr0⟩
      · rename_i mlZ ihZ hzLe curL hCLen hPrefZ hZeroZ hCurZM
        sym =>
          fsteps_nogrp
          · ftactic =>
            have hzLt : z.toNat < a.len + b.len := by omega
            have hz1Nat := vkAlg_bv64_add1_toNat (x := z) (by omega)
            have hDstIdx : st.len + z.toNat < curL.length := by omega
            obtain ⟨okSt, hmSt⟩ := vkAlg_limb_store_at 0 hStLen64 (by decide) hDstIdx (by omega)
              (fperm% hCurZM : (VkAlgU64ArrayAt limbsPtr curL ⋆ _) mlZ)
            apply vkAlg_wp_store64_imm okSt; sym =>
              fsteps_nogrp
              · ftactic => have : (z + 1).toNat = z.toNat + 1 := hz1Nat; omega
              · ftactic =>
                have hz1' : (z + 1).toNat = z.toNat + 1 := hz1Nat; rw [hz1']
                refine ⟨by omega, curL.set (st.len + z.toNat) 0, by simp [hCLen],
                  vkAlg_set_pref_preserve (by omega) (by omega) hDstIdx hPrefZ, ?_, by fperm hmSt⟩
                intro t ht; by_cases htz : t = z.toNat
                · subst htz; rw [List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem (by simp [hCLen]; omega),
                    Option.getD_some, List.getElem_set_self]
                · rw [List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem (by simp [hCLen]; omega),
                    Option.getD_some, List.getElem_set_ne (by omega)]
                  have := hZeroZ t (by omega)
                  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                    Option.getD_some] at this
          · ftactic =>
            have hzEq : z.toNat = a.len + b.len := by omega
            rw [hzEq] at hZeroZ
            floop_inv
              (inv := fun (i, ()) mlI =>
                i.toNat ≤ a.len ∧
                ∃ outL : List Nat, outL.length = st.cap ∧
                  (∀ p, p < st.len → outL.getD p 0 = st.limbs.getD p 0) ∧
                  (∀ t, t < i.toNat + b.len → outL.getD (st.len + t) 0 < vkAlgLimbBase) ∧
                  (∀ t, i.toNat + b.len ≤ t → t < a.len + b.len →
                    outL.getD (st.len + t) 0 = 0) ∧
                  vkAlgLimbsVal ((outL.drop st.len).take (i.toNat + b.len)) =
                    vkAlgLimbsVal ((vkAlgNumSlice st.limbs a).take i.toNat) *
                    vkAlgLimbsVal (vkAlgNumSlice st.limbs b) ∧
                  (array64 arenaPtr
                    [limbsPtr, BitVec.ofNat 64 st.len, BitVec.ofNat 64 st.cap, tmpPtr] ⋆
                   VkAlgU64ArrayAt limbsPtr outL ⋆ VkAlgNumSlot outPtr ⋆ Eq mR) mlI)
              (μ := fun (i, ()) => a.len - i.toNat)
            · fjump
              have h0Bv : (0 : BitVec 64).toNat = 0 := rfl
              refine ⟨Nat.zero_le _, curL, hCLen, hPrefZ,
                fun t ht => by rw [hZeroZ t (by omega)]; unfold vkAlgLimbBase; omega,
                fun t _ ht => hZeroZ t ht, ?_, hCurZM⟩
              change vkAlgLimbsVal ((curL.drop st.len).take (0 + b.len)) = _
              rw [Nat.zero_add, vkAlgLimbsVal_zeros (by omega) (fun t ht => hZeroZ t (by omega))]
              simp [vkAlgLimbsVal]
            · rename_i mlI ihI hiLe outL hOLen hPrefI hBdI hZeroI hValI hOutM
              clear hCurZM ihZ hzLe hzEq hZeroZ hPrefZ hCLen hmAr0 hmEq0 hm0
              sym =>
                fsteps_nogrp
                · ftactic =>
                  have hiLt : i.toNat < a.len := by omega
                  have hi1Nat := vkAlg_bv64_add1_toNat (x := i) (by omega)
                  have hAIdx : a.off + i.toNat < outL.length := by omega
                  have hLdA := vkAlg_limb_load_at hAO64 hAIdx (by omega)
                    (fperm% hOutM : (VkAlgU64ArrayAt limbsPtr outL ⋆ _) mlI)
                  have hAGet : outL[a.off + i.toNat]'hAIdx =
                      st.limbs.getD (a.off + i.toNat) 0 := by
                    have h1 := hPrefI (a.off + i.toNat) (by omega)
                    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hAIdx,
                      Option.getD_some] at h1
                  let aiN := outL[a.off + i.toNat]'hAIdx
                  have hAiLtB : aiN < vkAlgLimbBase := by
                    dsimp [aiN]; rw [hAGet]; exact hInA.2.2.2.2.2.1 i.toNat hiLt
                  apply vkAlg_wp_load64 hLdA; sym => fsteps_nogrp; ftactic =>
                  floop_inv
                    (inv := fun (carry, j, ()) mlJ =>
                      j.toNat ≤ b.len ∧ carry.toNat < vkAlgLimbBase ∧
                      ∃ innL : List Nat, innL.length = st.cap ∧
                        (∀ p, p < st.len → innL.getD p 0 = st.limbs.getD p 0) ∧
                        (∀ t, t < i.toNat + b.len → innL.getD (st.len + t) 0 < vkAlgLimbBase) ∧
                        (∀ t, i.toNat + b.len ≤ t → t < a.len + b.len →
                          innL.getD (st.len + t) 0 = 0) ∧
                        vkAlgLimbsVal ((innL.drop st.len).take (i.toNat + b.len)) +
                          vkAlgLimbBase ^ (i.toNat + j.toNat) * carry.toNat =
                          vkAlgLimbsVal ((outL.drop st.len).take (i.toNat + b.len)) +
                          vkAlgLimbBase ^ i.toNat *
                            (aiN * vkAlgLimbsVal ((vkAlgNumSlice st.limbs b).take j.toNat)) ∧
                        (array64 arenaPtr
                          [limbsPtr, BitVec.ofNat 64 st.len, BitVec.ofNat 64 st.cap, tmpPtr] ⋆
                         VkAlgU64ArrayAt limbsPtr innL ⋆ VkAlgNumSlot outPtr ⋆ Eq mR) mlJ)
                    (μ := fun (_, j, ()) => b.len - j.toNat)
                  · fjump
                    exact ⟨Nat.zero_le _, by unfold vkAlgLimbBase; decide, outL, hOLen, hPrefI,
                      hBdI, hZeroI, by simp [vkAlgLimbsVal], hOutM⟩
                  · rename_i mlJ ihJ hjLe hCrLtB innL hILen hPrefJ hBdJ hZeroJ hValJ hInnM
                    clear hOutM hLdA
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                        have hjLt : j.toNat < b.len := by omega
                        have hj1Nat := vkAlg_bv64_add1_toNat (x := j) (by omega)
                        have hBIdx : b.off + j.toNat < innL.length := by omega
                        have hLdB := vkAlg_limb_load_at hBO64 hBIdx (by omega)
                          (fperm% hInnM : (VkAlgU64ArrayAt limbsPtr innL ⋆ _) mlJ)
                        have hBGet : innL[b.off + j.toNat]'hBIdx =
                            st.limbs.getD (b.off + j.toNat) 0 := by
                          have h1 := hPrefJ (b.off + j.toNat) (by omega)
                          rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hBIdx,
                            Option.getD_some] at h1
                        let bjN := innL[b.off + j.toNat]'hBIdx
                        have hBjLtB : bjN < vkAlgLimbBase := by
                          dsimp [bjN]; rw [hBGet]; exact hInB.2.2.2.2.2.1 j.toNat hjLt
                        have hDIdx : st.len + (i.toNat + j.toNat) < innL.length := by omega
                        have hDAdd : (BitVec.ofNat 64 st.len + i + j).toNat =
                            st.len + (i.toNat + j.toNat) := by
                          have h1 : (BitVec.ofNat 64 st.len + i).toNat = st.len + i.toNat := by
                            rw [BitVec.toNat_add, hStLen64, Nat.mod_eq_of_lt (by omega)]
                          rw [BitVec.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]; omega
                        have hLdD : loadVal mlJ i64
                            (limbsPtr + (BitVec.ofNat 64 st.len + i + j) * (8 : BitVec 64)) =
                            some (BitVec.ofNat 64
                              (innL[st.len + (i.toNat + j.toNat)]'hDIdx)) := by
                          rw [vkAlg_bv64_mul8, hDAdd]
                          exact vkAlgU64ArrayAt_load hDIdx
                            (fperm% hInnM : (VkAlgU64ArrayAt limbsPtr innL ⋆ _) mlJ)
                        let oldW := innL[st.len + (i.toNat + j.toNat)]'hDIdx
                        have hOldLtB : oldW < vkAlgLimbBase := by
                          have h1 := hBdJ (i.toNat + j.toNat) (by omega)
                          rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hDIdx,
                            Option.getD_some] at h1
                        let prodN := aiN * bjN + oldW + carry.toNat
                        let loW := prodN % vkAlgLimbBase; let crN := prodN / vkAlgLimbBase
                        have hLoLtB : loW < vkAlgLimbBase := Nat.mod_lt _ (by omega)
                        obtain ⟨hCrLtB', hLoBv, hCrBv⟩ :=
                          vkAlg_mul_prod_bv hAiLtB hBjLtB hOldLtB hCrLtB
                        obtain ⟨okSt, hmSt⟩ := vkAlgU64ArrayAt_store loW (by omega) hDIdx
                          (fperm% hInnM : (VkAlgU64ArrayAt limbsPtr innL ⋆ _) mlJ)
                        have hAddrSt : limbsPtr +
                            BitVec.ofNat 64 (8 * (st.len + (i.toNat + j.toNat))) =
                            limbsPtr + (BitVec.ofNat 64 st.len + i + j) * (8 : BitVec 64) := by
                          rw [vkAlg_bv64_mul8, hDAdd]
                        rw [hAddrSt] at okSt hmSt
                        clear hInnM
                        apply vkAlg_wp_load64 hLdB; sym => fsteps_nogrp; ftactic =>
                        apply vkAlg_wp_load64 hLdD; sym => fsteps_nogrp; ftactic =>
                        change wp _ _ _ (Expr.store (t := i64)
                          (Arg.var ((BitVec.ofNat 64 aiN * BitVec.ofNat 64 bjN +
                            BitVec.ofNat 64 oldW + carry) &&& 0xFFFFFFFF#64)) _ _) mlJ
                        rw [hLoBv]; apply vkAlg_wp_store64 okSt; sym =>
                          fsteps_nogrp
                          · ftactic => have : (j + 1).toNat = j.toNat + 1 := hj1Nat; omega
                          · ftactic =>
                            have hj1' : (j + 1).toNat = j.toNat + 1 := hj1Nat; rw [hj1']
                            have hCrBv' : ((BitVec.ofNat 64 aiN * BitVec.ofNat 64 bjN +
                                BitVec.ofNat 64 oldW + carry) >>> 32).toNat = crN := hCrBv
                            rw [hCrBv']
                            refine ⟨by omega, hCrLtB',
                              innL.set (st.len + (i.toNat + j.toNat)) loW, by simp [hILen],
                              vkAlg_set_pref_preserve (by omega) (by omega) hDIdx hPrefJ,
                              ?_, ?_,
                              vkAlg_mul_inner_alg hILen (by omega) hjLt hInB.2 hBGet rfl rfl
                                rfl rfl hValJ, by fperm hmSt⟩
                            · intro t ht; by_cases hteq : t = i.toNat + j.toNat
                              · subst hteq; rw [List.getD_eq_getElem?_getD,
                                  List.getElem?_eq_getElem (by simp [hILen]; omega),
                                  Option.getD_some, List.getElem_set_self]; exact hLoLtB
                              · rw [List.getD_eq_getElem?_getD,
                                  List.getElem?_eq_getElem (by simp [hILen]; omega),
                                  Option.getD_some, List.getElem_set_ne (by omega)]
                                have := hBdJ t ht
                                rwa [List.getD_eq_getElem?_getD,
                                  List.getElem?_eq_getElem (by omega), Option.getD_some] at this
                            · intro t ht1 ht2
                              rw [List.getD_eq_getElem?_getD,
                                List.getElem?_eq_getElem (by simp [hILen]; omega),
                                Option.getD_some, List.getElem_set_ne (by omega)]
                              have := hZeroJ t ht1 ht2
                              rwa [List.getD_eq_getElem?_getD,
                                List.getElem?_eq_getElem (by omega), Option.getD_some] at this
                      · ftactic =>
                        have hjEq : j.toNat = b.len := by omega
                        rw [hjEq, vkAlgLimbsVal_take_ge (xs := vkAlgNumSlice st.limbs b)
                          (by rw [vkAlgNumSlice_length hInB.2.1 hInB.2.2.1]; exact Nat.le_refl _)]
                          at hValJ
                        have hCIdx : st.len + (i.toNat + b.len) < innL.length := by omega
                        have hCAdd : (BitVec.ofNat 64 st.len + i +
                            BitVec.ofNat 64 b.len).toNat = st.len + (i.toNat + b.len) := by
                          have h1 : (BitVec.ofNat 64 st.len + i).toNat = st.len + i.toNat := by
                            rw [BitVec.toNat_add, hStLen64, Nat.mod_eq_of_lt (by omega)]
                          rw [BitVec.toNat_add, h1, hBL64, Nat.mod_eq_of_lt (by omega)]; omega
                        have hCrEq : carry = BitVec.ofNat 64 carry.toNat :=
                          BitVec.eq_of_toNat_eq (by rw [vkAlg_bv64_ofNat_toNat (by omega)])
                        obtain ⟨okSt, hmSt⟩ := vkAlgU64ArrayAt_store carry.toNat (by omega) hCIdx
                          (fperm% hInnM : (VkAlgU64ArrayAt limbsPtr innL ⋆ _) mlJ)
                        have hAddrSt : limbsPtr +
                            BitVec.ofNat 64 (8 * (st.len + (i.toNat + b.len))) =
                            limbsPtr + (BitVec.ofNat 64 st.len + i +
                              BitVec.ofNat 64 b.len) * (8 : BitVec 64) := by
                          rw [vkAlg_bv64_mul8, hCAdd]
                        rw [hAddrSt] at okSt hmSt
                        clear hInnM
                        change wp _ _ _ (Expr.store (t := i64) (Arg.var carry) _ _) mlJ
                        rw [hCrEq]; apply vkAlg_wp_store64 okSt; sym =>
                          fsteps_nogrp
                          · ftactic => have : (i + 1).toNat = i.toNat + 1 := hi1Nat; omega
                          · ftactic =>
                            have hi1' : (i + 1).toNat = i.toNat + 1 := hi1Nat; rw [hi1']
                            refine ⟨by omega, innL.set (st.len + (i.toNat + b.len)) carry.toNat,
                              by simp [hILen],
                              vkAlg_set_pref_preserve (by omega) (by omega) hCIdx hPrefJ,
                              fun t ht => vkAlg_set_out_bd (k := i.toNat + b.len) hCIdx hCrLtB
                                hBdJ t (by omega),
                              ?_, ?_, by fperm hmSt⟩
                            · intro t ht1 ht2
                              rw [List.getD_eq_getElem?_getD,
                                List.getElem?_eq_getElem (by simp [hILen]; omega),
                                Option.getD_some, List.getElem_set_ne (by omega)]
                              have := hZeroJ t (by omega) ht2
                              rwa [List.getD_eq_getElem?_getD,
                                List.getElem?_eq_getElem (by omega), Option.getD_some] at this
                            · rw [show i.toNat + 1 + b.len = i.toNat + b.len + 1 by omega,
                                vkAlgLimbsVal_drop_take_set_hi (k := i.toNat + b.len) hCIdx,
                                hValJ, hValI]
                              have hAStep := vkAlg_slice_take_step (k := i.toNat) hInA.2
                              simp only [hiLt, ↓reduceIte, ← hAGet] at hAStep
                              rw [hAStep, Nat.add_mul, Nat.mul_assoc]
                · ftactic =>
                  have hiEq : i.toNat = a.len := by omega
                  rw [hiEq] at hBdI hValI
                  rw [vkAlgLimbsVal_take_ge (xs := vkAlgNumSlice st.limbs a)
                    (by rw [vkAlgNumSlice_length hInA.2.1 hInA.2.2.1]; exact Nat.le_refl _)]
                    at hValI
                  have hTopIdx : st.len + (a.len + b.len - 1) < outL.length := by omega
                  have hTopAdd : (BitVec.ofNat 64 st.len +
                      (BitVec.ofNat 64 a.len + BitVec.ofNat 64 b.len) - 1#64).toNat =
                      st.len + (a.len + b.len - 1) := by
                    have h1 : (BitVec.ofNat 64 st.len +
                        (BitVec.ofNat 64 a.len + BitVec.ofNat 64 b.len)).toNat =
                        st.len + (a.len + b.len) := by
                      rw [BitVec.toNat_add, hStLen64, hPLNat, Nat.mod_eq_of_lt (by omega)]
                    have h1Bv : (1#64 : BitVec 64).toNat = 1 := rfl
                    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h1, h1Bv]; omega),
                      h1, h1Bv]; omega
                  have hLdTop : loadVal mlI i64 (limbsPtr + (BitVec.ofNat 64 st.len +
                      (BitVec.ofNat 64 a.len + BitVec.ofNat 64 b.len) - 1#64) * (8 : BitVec 64)) =
                      some (BitVec.ofNat 64 (outL[st.len + (a.len + b.len - 1)]'hTopIdx)) := by
                    rw [vkAlg_bv64_mul8, hTopAdd]
                    exact vkAlgU64ArrayAt_load hTopIdx
                      (fperm% hOutM : (VkAlgU64ArrayAt limbsPtr outL ⋆ _) mlI)
                  have hTopLt64 : outL[st.len + (a.len + b.len - 1)]'hTopIdx < 2 ^ 64 := by
                    have := hBdI (a.len + b.len - 1) (by omega)
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hTopIdx,
                      Option.getD_some] at this; omega
                  apply wp_join_group (ts := [i64])
                    (P := fun (olBv, ()) mlF =>
                      ∃ outLen : Nat, olBv = BitVec.ofNat 64 outLen ∧
                        0 < outLen ∧ outLen ≤ a.len + b.len ∧
                        0 < outL.getD (st.len + outLen - 1) 0 ∧
                        vkAlgLimbsVal ((outL.drop st.len).take outLen) =
                          vkAlgLimbsVal (vkAlgNumSlice st.limbs a) *
                          vkAlgLimbsVal (vkAlgNumSlice st.limbs b) ∧ mlF = mlI)
                  · rintro _Jtr ⟨olBv, ⟨⟩⟩ mlF ⟨outLen, rfl, hOlPos, hOlLe, hTopNz, hValF, rfl⟩
                    exact vkAlg_mul_finish_wp hRm hARoR hBRoR hWf hInA hInB hFit hOLen
                      hPrefI hBdI hOutM hQ hOlPos hOlLe hTopNz hValF
                  · intro Jtr hJtr
                    sym => fsteps_nogrp; ftactic =>
                    apply vkAlg_wp_load64 hLdTop; sym =>
                      fsteps_nogrp
                      · ftactic =>
                        have hTop0 := vkAlg_bv64_eq0_nat hTopLt64 (by assumption)
                        obtain ⟨hTopNz, hTrVal⟩ :=
                          vkAlg_mul_trim_top hOLen hFit hInA.2 hInB.2 haPos hbPos hBdI hValI hTop0
                        refine ⟨a.len + b.len - 1, ?_, by omega, by omega, hTopNz, hTrVal, rfl⟩
                        apply BitVec.eq_of_toNat_eq
                        have h1Bv : (1 : BitVec 64).toNat = 1 := rfl
                        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hPLNat, h1Bv]; omega),
                          hPLNat, h1Bv, vkAlg_bv64_ofNat_toNat (by omega)]
                      · ftactic =>
                        have hTopNz := vkAlg_bv64_ne0_pos (by assumption : BitVec.ofNat 64 _ ≠ 0#64)
                        refine ⟨a.len + b.len, BitVec.eq_of_toNat_eq
                          (by rw [hPLNat, vkAlg_bv64_ofNat_toNat (by omega)]),
                          by omega, Nat.le_refl _, ?_, hValI, rfl⟩
                        rw [show st.len + (a.len + b.len) - 1 = st.len + (a.len + b.len - 1)
                          by omega, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hTopIdx]
                        exact hTopNz

#assert_std3 vkAlg_bv64_add1_toNat
#assert_std3 vkAlg_bv64_mask32_toNat
#assert_std3 vkAlg_bv64_shr32_toNat
#assert_std3 vkAlg_bv64_and1_toNat
#assert_std3 vkAlg_bv64_xor01_toNat
#assert_std3 vkAlgLimbsVal_take_succ
#assert_std3 vkAlgLimbsVal_take_ge
#assert_std3 vkAlgLimbsVal_drop_take_set_hi
#assert_std3 vkAlgLimbsVal_slice_set
#assert_std3 vkAlgLimbsVal_trim_zero
#assert_std3 vkAlgLimbsVal_top_pos_of_ge_pow
#assert_std3 vkAlgLimbsVal_ge_pow_of_wf
#assert_std3 vkAlg_set_pref_preserve
#assert_std3 vkAlg_set_out_bd
#assert_std3 vkAlg_slice_take_step
#assert_std3 vkAlg_intSign_bv_eq0
#assert_std3 vkAlg_intSign_bv_sgt0
#assert_std3 vkAlg_intSign_bv_slt0
#assert_std3 vkAlgLimbsVal_zeros
#assert_std3 vkAlgNumVal_mul_sign
#assert_std3 vkAlg_mul_prod_bv
#assert_std3 vkAlg_mul_inner_alg
#assert_std3 vkAlg_mul_trim_top
#assert_std3 vkAlg_limb_load_at
#assert_std3 vkAlg_limb_store_at
#assert_std3 brep_vkalg_mag_add_wp
#assert_std3 brep_vkalg_mag_sub_wp
#assert_std3 brep_vkalg_bi_add_sub_wp
#assert_std3 brep_vkalg_bi_mul_wp

end LeanQbe.T.Examples.BRep.Proofs
