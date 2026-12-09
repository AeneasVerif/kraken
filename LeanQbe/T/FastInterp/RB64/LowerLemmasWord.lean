/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.Isa
public import LeanQbe.T.FastInterp.RB64.Sem
public import LeanQbe.T.FastInterp.RB64.SemLemmas
public import LeanQbe.T.FastInterp.RB64.Lower
public import LeanQbe.T.FastInterp.AVMFrameLemmas
public import LeanQbe.T.FastInterp.ProgClosed

/-!
# Scalar Word, Frame & Step Helpers for `RB64.Lower` (`RB64.LowerLemmasWord`)

Foundational `<= std3` scalar arithmetic/bitvector identities (`sext64`, `evalAshr*`, `evalRot*`,
`ctz64`/`evalCtz`), `FiReachIn` multi-step combinators, and `remapInstr`/`remapFnSlice` properties
used by `RB64.LowerLemmasOp`, `RB64.LowerLemmasWin`, and `RB64.LowerLemmas`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T
open LeanQbe.T.FastInterp

/-! ## 1. `FastInterp.AVM` Multi-Step Reachability & Frame Helpers -/

/-- `s1` reaches `s2` in exactly `k` deterministic `FastInterp.AVM.step` transitions. -/
@[expose] def FiReachIn (P : FastInterp.Prog) (k : Nat) (s1 s2 : AVM.State) : Prop :=
  ∀ n, AVM.run P (k + n) s1 = AVM.run P n s2

theorem fiReachIn_zero (P : FastInterp.Prog) (s : AVM.State) : FiReachIn P 0 s s := by
  intro n; simp

theorem fiReachIn_step {P : FastInterp.Prog} {s1 s2 : AVM.State}
    (h : AVM.step P s1 = .next s2) : FiReachIn P 1 s1 s2 := by
  intro n
  rw [Nat.add_comm, AVM.run, h]

theorem fiReachIn_dstep {P : FastInterp.Prog} {s1 s2 : AVM.State} {ins : FastInterp.Instr}
    (hcode : P.code[s1.pc]? = some ins) (hstep : AVM.dstep P ins.sem s1 = .next s2) :
    FiReachIn P 1 s1 s2 :=
  fiReachIn_step (by dsimp only [AVM.step]; rw [hcode]; exact hstep)

theorem fiReachIn_trans {P : FastInterp.Prog} {k1 k2 : Nat} {s1 s2 s3 : AVM.State}
    (h1 : FiReachIn P k1 s1 s2) (h2 : FiReachIn P k2 s2 s3) :
    FiReachIn P (k1 + k2) s1 s3 := by
  intro n
  rw [Nat.add_assoc, h1 (k2 + n), h2 n]

theorem fiReachIn_of_eq {P : FastInterp.Prog} {k : Nat} {s1 s2 s3 : AVM.State}
    (h1 : FiReachIn P k s1 s2) (h2 : s2 = s3) : FiReachIn P k s1 s3 := by
  subst h2; exact h1

theorem fiReachIn_run {P : FastInterp.Prog} {k n : Nat} {s1 s2 : AVM.State} {r : AVM.RunResult}
    (hr : FiReachIn P k s1 s2) (hrun : AVM.run P n s2 = r) : AVM.run P (k + n) s1 = r :=
  (hr n).trans hrun

theorem rb64_reachIn_run_done_split {R : RB64.Prog} {len fuel : Nat} {s s₁ : AVM.State}
    {res : List UInt64} {m' : Mem 64}
    (hr : RB64.ReachIn R len s s₁)
    (hdone : RB64.run R fuel s = .done res m') :
    len ≤ fuel ∧ RB64.run R (fuel - len) s₁ = .done res m' := by
  by_cases hle : len ≤ fuel
  · refine ⟨hle, ?_⟩
    have heq : len + (fuel - len) = fuel := by omega
    rw [← hr (fuel - len), heq]
    exact hdone
  · exfalso
    have h1 : RB64.run R len s = .done res m' := run_done_mono hdone (by omega)
    have h2 : RB64.run R len s = .outOfFuel := by
      have h0 := hr 0
      simpa [RB64.run] using h0
    rw [h1] at h2
    cases h2

theorem frameSet_frameSet_self (f : List UInt64) (d : Slot) (v1 v2 : UInt64) :
    AVM.frameSet (AVM.frameSet f d v1) d v2 = AVM.frameSet f d v2 := by
  apply List.ext_getElem (by simp [AVM.frameSet])
  intro i hi1 hi2
  rw [← Option.some.injEq, ← List.getElem?_eq_getElem hi1, ← List.getElem?_eq_getElem hi2]
  simp only [AVM.frameSet]
  by_cases hdi : d.toNat = i
  · subst hdi
    have hlt : d.toNat < f.length := by simpa [AVM.frameSet] using hi2
    rw [List.getElem?_set_self (by simpa using hlt), List.getElem?_set_self hlt]
  · rw [List.getElem?_set_ne hdi, List.getElem?_set_ne hdi, List.getElem?_set_ne hdi]

theorem frameSet_frameSet_comm (f : List UInt64) {d1 d2 : Slot} (hne : d1.toNat ≠ d2.toNat)
    (v1 v2 : UInt64) :
    AVM.frameSet (AVM.frameSet f d1 v1) d2 v2 = AVM.frameSet (AVM.frameSet f d2 v2) d1 v1 := by
  apply List.ext_getElem (by simp [AVM.frameSet])
  intro i hi1 hi2
  rw [← Option.some.injEq, ← List.getElem?_eq_getElem hi1, ← List.getElem?_eq_getElem hi2]
  have hlt : i < f.length := by simpa [AVM.frameSet] using hi2
  simp only [AVM.frameSet]
  by_cases h1 : d1.toNat = i
  · subst h1
    rw [List.getElem?_set_ne (Ne.symm hne), List.getElem?_set_self hlt,
      List.getElem?_set_self (by simpa using hlt)]
  · by_cases h2 : d2.toNat = i
    · subst h2
      rw [List.getElem?_set_self (by simpa using hlt), List.getElem?_set_ne h1,
        List.getElem?_set_self hlt]
    · rw [List.getElem?_set_ne h2, List.getElem?_set_ne h1, List.getElem?_set_ne h1,
        List.getElem?_set_ne h2]

theorem frameAgreeBelow_mono {b1 b2 : Nat} {f1 f2 : List UInt64}
    (hle : b1 ≤ b2) (h : FrameAgreeBelow b2 f1 f2) : FrameAgreeBelow b1 f1 f2 :=
  ⟨Nat.le_trans hle h.1, Nat.le_trans hle h.2.1, fun i hi => h.2.2 i (Nat.lt_of_lt_of_le hi hle)⟩

/-! ## 2. Target Remapping Helpers (`remapInstr`, `remapFnSlice`) -/

theorem remapInstr_nonTgt (pm : Array Nat) (entry newEntry : Nat) {ins : FastInterp.Instr}
    (h : FastInterp.instrTgt? ins = none) :
    FastInterp.remapInstr pm entry newEntry ins = ins := by
  cases ins <;> simp only [FastInterp.instrTgt?] at h <;> try cases h
  all_goals rfl

theorem remapInstr_tgt (pm : Array Nat) (entry newEntry : Nat) {ins : FastInterp.Instr}
    {tgt : UInt32} (h : FastInterp.instrTgt? ins = some tgt) :
    FastInterp.remapInstr pm entry newEntry ins =
      FastInterp.jmpSetTgt ins
        (UInt32.ofNat (newEntry + pm.getD (tgt.toNat - entry) 0)) := by
  cases ins <;> simp only [FastInterp.instrTgt?] at h <;> cases h <;> rfl

theorem remapInstr_isTerminator (pm : Array Nat) (entry newEntry : Nat) (ins : FastInterp.Instr) :
    (FastInterp.remapInstr pm entry newEntry ins).isTerminator = ins.isTerminator := by
  cases ins <;> rfl

theorem remapFnSlice_size (slice : Array FastInterp.Instr) (oldEntry newEntry : Nat) :
    (FastInterp.remapFnSlice slice oldEntry newEntry).size = slice.size := by
  unfold FastInterp.remapFnSlice
  split <;> simp

theorem remapFnSlice_getElem (slice : Array FastInterp.Instr) (oldEntry newEntry : Nat)
    {i : Nat} (hi : i < slice.size) :
    (FastInterp.remapFnSlice slice oldEntry newEntry)[i]'(by
      rw [remapFnSlice_size]; exact hi) =
      if oldEntry == newEntry then slice[i]'hi
      else
        match FastInterp.jmpTgtLocal? oldEntry slice.size (slice[i]'hi) with
        | some tOff => FastInterp.jmpSetTgt (slice[i]'hi) (UInt32.ofNat (newEntry + tOff))
        | none => slice[i]'hi := by
  unfold FastInterp.remapFnSlice
  by_cases heq : (oldEntry == newEntry) = true
  · simp only [heq, ↓reduceIte]
  · simp only [heq, Bool.false_eq_true, ↓reduceIte]
    exact Array.getElem_map ..

theorem remapFnSlice_rebase_zero_get {slice : Array FastInterp.Instr} {newEntry i : Nat}
    (hi : i < slice.size)
    (htgt : ∀ tgt, FastInterp.instrTgt? (slice[i]'hi) = some tgt → tgt.toNat < slice.size) :
    (FastInterp.remapFnSlice slice 0 newEntry)[i]'(by rw [remapFnSlice_size]; exact hi) =
      match FastInterp.instrTgt? (slice[i]'hi) with
      | some tgt => FastInterp.jmpSetTgt (slice[i]'hi) (UInt32.ofNat (newEntry + tgt.toNat))
      | none => slice[i]'hi := by
  rw [remapFnSlice_getElem]
  cases h : FastInterp.instrTgt? (slice[i]'hi) with
  | none =>
    split
    · rfl
    · simp [FastInterp.jmpTgtLocal?, h]
  | some tgt =>
    have hlt := htgt tgt h
    split
    · next heq =>
      have h0 : newEntry = 0 := (beq_iff_eq.mp heq).symm
      subst h0
      simp only [Nat.zero_add, UInt32.ofNat_toNat]
      cases h_ins : slice[i]'hi <;> simp only [h_ins, FastInterp.instrTgt?] at h <;>
        cases h <;> rfl
    · simp only [FastInterp.jmpTgtLocal?, h, Nat.sub_zero, ge_iff_le, Nat.zero_le,
        decide_true, Bool.true_and, hlt, ↓reduceIte]

/-! ## 3. Core `UInt64` / `Int64` / `UInt8` Bitwise & Arithmetic Identities -/

theorem lower_u64_and_mask64 (x : UInt64) : x &&& mask64 = x :=
  u64_and_allOnes_eq x

theorem u64_mod_64_eq_and_63 (b : UInt64) : b % (64 : UInt8).toUInt64 = b &&& 63 := by
  apply UInt64.toNat.inj
  rw [UInt64.toNat_mod, UInt64.toNat_and,
    show ((64 : UInt8).toUInt64).toNat = 2 ^ 6 by decide,
    show (63 : UInt64).toNat = 2 ^ 6 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]

theorem u64_mod_32_eq_and_31 (b : UInt64) : b % (32 : UInt8).toUInt64 = b &&& 31 := by
  apply UInt64.toNat.inj
  rw [UInt64.toNat_mod, UInt64.toNat_and,
    show ((32 : UInt8).toUInt64).toNat = 2 ^ 5 by decide,
    show (31 : UInt64).toNat = 2 ^ 5 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]

theorem u8_and_63_of_lt {amt : UInt8} (h : amt.toNat < 64) : amt &&& 63 = amt := by
  apply UInt8.toNat.inj
  rw [UInt8.toNat_and, show (63 : UInt8).toNat = 2 ^ 6 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]

theorem u8_and_31_of_lt {amt : UInt8} (h : amt.toNat < 32) : amt &&& 31 = amt := by
  apply UInt8.toNat.inj
  rw [UInt8.toNat_and, show (31 : UInt8).toNat = 2 ^ 5 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]

theorem u64_add_and_mask32 (a imm : UInt64) :
    (a + (imm &&& mask32)) &&& mask32 = (a + imm) &&& mask32 := by
  apply UInt64.toNat.inj
  have hm : mask32.toNat = 2 ^ 32 - 1 := by decide
  rw [UInt64.toNat_and, UInt64.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod,
    Nat.and_two_pow_sub_one_eq_mod, UInt64.toNat_add, UInt64.toNat_add,
    UInt64.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
  have hdvd : 2 ^ 32 ∣ UInt64.size := ⟨2 ^ 32, by decide⟩
  rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod_mod]

theorem u64_sub_neg_eq_add (a imm : UInt64) : a - (0 - imm) = a + imm := by
  apply UInt64.eq_of_toBitVec_eq
  simp

theorem u64_xor_mask64_eq_not (a : UInt64) : a ^^^ mask64 = ~~~a := by
  apply UInt64.eq_of_toBitVec_eq
  rw [UInt64.toBitVec_xor, UInt64.toBitVec_not,
    show mask64.toBitVec = BitVec.allOnes 64 from rfl]
  exact BitVec.xor_allOnes

theorem u64_lt_one_iff_eq_zero (a : UInt64) : (a < (1 : UInt64)) ↔ (a == 0) = true := by
  rw [UInt64.lt_iff_toNat_lt, beq_iff_eq]
  constructor
  · intro h
    apply UInt64.toNat.inj
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have h0 : (0 : UInt64).toNat = 0 := rfl
    omega
  · intro h; subst h; decide

theorem u64_not_lt_one_iff_ne_zero (a : UInt64) : (¬ a < (1 : UInt64)) ↔ (a != 0) = true := by
  rw [u64_lt_one_iff_eq_zero]
  simp [bne_iff_ne]

theorem u64_xor_lt_one_iff_eq (a imm : UInt64) :
    ((a ^^^ imm) < (1 : UInt64)) ↔ (a == imm) = true := by
  rw [u64_lt_one_iff_eq_zero, beq_iff_eq, beq_iff_eq]
  constructor
  · intro h
    have hbv : a.toBitVec ^^^ imm.toBitVec = 0#64 := by
      simpa [UInt64.toBitVec_xor] using congrArg UInt64.toBitVec h
    apply UInt64.eq_of_toBitVec_eq
    exact BitVec.xor_eq_zero_iff.mp hbv
  · intro h
    subst h
    apply UInt64.eq_of_toBitVec_eq
    simp

theorem u64_add_sub_of_neg_lt_64 {x imm : UInt64} (h : (0 - imm) < 64) :
    x + imm = x - (UInt8.ofNat (0 - imm).toNat).toUInt64 := by
  have hlt : (0 - imm).toNat < 64 := UInt64.lt_iff_toNat_lt.mp h
  have hu : (UInt8.ofNat (0 - imm).toNat).toUInt64 = 0 - imm := by
    apply UInt64.toNat.inj
    rw [UInt8.toNat_toUInt64, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [hu, u64_sub_neg_eq_add]

theorem u64_shr_64_sub_eq (a sh : UInt64) :
    a >>> (64 - sh) = a >>> ((64 - sh) &&& 63) := by
  apply UInt64.toNat.inj
  rw [UInt64.toNat_shiftRight, UInt64.toNat_shiftRight]
  congr 1
  rw [UInt64.toNat_and, show (63 : UInt64).toNat = 2 ^ 6 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, show (2 ^ 6 : Nat) = 64 by decide, Nat.mod_mod]

theorem u64_shl_64_sub_eq (a sh : UInt64) :
    a <<< (64 - sh) = a <<< ((64 - sh) &&& 63) := by
  apply UInt64.toNat.inj
  rw [UInt64.toNat_shiftLeft, UInt64.toNat_shiftLeft]
  congr 2
  rw [UInt64.toNat_and, show (63 : UInt64).toNat = 2 ^ 6 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, show (2 ^ 6 : Nat) = 64 by decide, Nat.mod_mod]

/-! ## 4. Shift, Rotate, Sign-Extension & `umulw` Identities -/

theorem sext64_0 (x : UInt64) : sext64 0 x = x.toInt64 := by
  dsimp only [sext64]
  apply Int64.toBitVec_inj.mp
  simp

theorem sext64_56_eq (x : UInt64) : (sext64 56 x).toUInt64 = sext8U x := rfl
theorem sext64_48_eq (x : UInt64) : (sext64 48 x).toUInt64 = sext16U x := rfl
theorem sext64_32_eq (x : UInt64) : (sext64 32 x).toUInt64 = sext32U x := rfl

theorem evalSext_56_eq (x : UInt64) : evalSext 56 mask64 x = sext8U x := by
  dsimp only [evalSext]; rw [lower_u64_and_mask64]; rfl

theorem evalSext_48_eq (x : UInt64) : evalSext 48 mask64 x = sext16U x := by
  dsimp only [evalSext]; rw [lower_u64_and_mask64]; rfl

theorem evalSext_32_eq (x : UInt64) : evalSext 32 mask64 x = sext32U x := by
  dsimp only [evalSext]; rw [lower_u64_and_mask64]; rfl

theorem evalAshr_64_eq (a b : UInt64) : evalAshr 64 mask64 a b = evalSra64 a b := by
  dsimp only [evalAshr, evalSra64]
  rw [lower_u64_and_mask64, u64_mod_64_eq_and_63]
  have h0 : (64 : UInt64) - (64 : UInt8).toUInt64 = 0 := by decide
  rw [h0, UInt64.zero_add]
  have hsh0 : a <<< (0 : UInt64) = a := by
    apply UInt64.eq_of_toBitVec_eq; simp
  rw [hsh0]

theorem evalAshr_32_eq (a b : UInt64) : evalAshr 32 mask32 a b = evalSrazw a b := by
  dsimp only [evalAshr, evalSrazw]
  rw [u64_mod_32_eq_and_31]
  have h32 : (64 : UInt64) - (32 : UInt8).toUInt64 = 32 := by decide
  rw [h32]

theorem evalAshrI_0_eq {amt : UInt8} (h : amt.toNat < 64) (a : UInt64) :
    evalAshrI amt 0 mask64 a = evalSrai64 amt a := by
  dsimp only [evalAshrI, evalSrai64]
  rw [lower_u64_and_mask64, u8_and_63_of_lt h,
    show (0 : UInt8).toUInt64 = 0 from rfl, UInt64.zero_add]
  have hsh0 : a <<< (0 : UInt64) = a := by
    apply UInt64.eq_of_toBitVec_eq; simp
  rw [hsh0]

theorem evalAshrI_32_trunc_eq {amt : UInt8} (h : amt.toNat < 32) (a : UInt64) :
    evalAshrI amt 32 mask64 a &&& mask32 = evalSraizw amt a := by
  dsimp only [evalAshrI, evalSraizw]
  rw [lower_u64_and_mask64, u8_and_31_of_lt h, show (32 : UInt8).toUInt64 = 32 from rfl]

theorem evalRotl_64_eq (a b : UInt64) : evalRotl 64 mask64 a b = evalRol64 a b := by
  dsimp only [evalRotl, evalRol64]
  rw [lower_u64_and_mask64, u64_mod_64_eq_and_63, show (64 : UInt8).toUInt64 = 64 from rfl]
  rw [u64_shr_64_sub_eq a (b &&& 63)]

theorem evalRotr_64_eq (a b : UInt64) : evalRotr 64 mask64 a b = evalRor64 a b := by
  dsimp only [evalRotr, evalRor64]
  rw [lower_u64_and_mask64, u64_mod_64_eq_and_63, show (64 : UInt8).toUInt64 = 64 from rfl]
  rw [u64_shl_64_sub_eq a (b &&& 63)]

theorem evalRotrI_64_eq {amt : UInt8} (h : amt.toNat < 64) (a : UInt64) :
    evalRotrI amt 64 mask64 a = evalRori64 amt a := by
  dsimp only [evalRotrI, evalRori64]
  rw [lower_u64_and_mask64, u8_and_63_of_lt h]
  have hsub : ((64 : UInt8) - amt).toUInt64 = 64 - amt.toUInt64 := by
    apply UInt64.toNat.inj
    rw [UInt8.toNat_toUInt64, UInt8.toNat_sub,
      UInt64.toNat_sub_of_le _ _ (by
        rw [UInt64.le_iff_toNat_le, UInt8.toNat_toUInt64]; show amt.toNat ≤ 64; omega),
      UInt8.toNat_toUInt64]
    have h64_8 : (64 : UInt8).toNat = 64 := rfl
    have h64_64 : (64 : UInt64).toNat = 64 := rfl
    have hsz : UInt8.size = 256 := rfl
    omega
  rw [hsub, u64_shl_64_sub_eq a amt.toUInt64]

theorem evalUmulw_64_eq (a b : UInt64) : evalUmulw 64 mask64 a b = umul64 a b := by
  simp [evalUmulw]

/-! ## 5. Sub-64 Immediate Sign-Extension Range Lemmas (`W2`) -/

private theorem int64_ashr_shl_self {k : Nat} (hk : 0 < k) (hk64 : k < 64)
    {x : Int64} (hlo : -(2 ^ (63 - k) : Int) ≤ x.toInt) (hhi : x.toInt < (2 ^ (63 - k) : Int)) :
    ((x.toUInt64 <<< UInt64.ofNat k).toInt64 >>> (UInt64.ofNat k).toInt64) = x := by
  have hlo_bv : -(2 ^ (63 - k) : Int) ≤ x.toBitVec.toInt := hlo
  have hhi_bv : x.toBitVec.toInt < (2 ^ (63 - k) : Int) := hhi
  apply Int64.toBitVec_inj.mp
  apply BitVec.eq_of_toInt_eq
  rw [Int64.toBitVec_shiftRight, UInt64.toBitVec_toInt64, UInt64.toBitVec_toInt64,
    UInt64.toBitVec_shiftLeft, Int64.toBitVec_toUInt64]
  have hkbv : (UInt64.ofNat k).toBitVec = BitVec.ofNat 64 k := rfl
  rw [hkbv]
  have hmodu64 : (BitVec.ofNat 64 k) % (64 : BitVec 64) = BitVec.ofNat 64 k := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_umod, BitVec.toNat_ofNat, show (64 : BitVec 64).toNat = 64 by decide,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hmod64 : (BitVec.ofNat 64 k).smod (64 : BitVec 64) = BitVec.ofNat 64 k := by
    apply BitVec.eq_of_toInt_eq
    have h2k : 2 * k < 2 ^ 64 := by omega
    rw [BitVec.toInt_smod, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
    simp only [h2k, ↓reduceIte, show (64 : BitVec 64).toInt = 64 by decide]
    rw [Int.fmod_eq_emod_of_nonneg _ (by omega), Int.emod_eq_of_lt (by omega) (by omega)]
  have hshl : x.toBitVec <<< ((BitVec.ofNat 64 k) % (64 : BitVec 64)) = x.toBitVec <<< k := by
    rw [hmodu64]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
  have hssh : (x.toBitVec <<< k).sshiftRight' ((BitVec.ofNat 64 k).smod (64 : BitVec 64)) =
      (x.toBitVec <<< k).sshiftRight k := by
    rw [hmod64]
    change (x.toBitVec <<< k).sshiftRight (BitVec.ofNat 64 k).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
  rw [hshl, hssh, BitVec.toInt_sshiftRight]
  have hmul : (x.toBitVec <<< k).toInt = x.toBitVec.toInt * (2 ^ k : Int) := by
    have hpow_eq : (2 : Int) ^ (63 - k) * (2 : Int) ^ k = (2 : Int) ^ 63 := by
      rw [← Int.pow_add, Nat.sub_add_cancel (by omega)]
    have hpow_pos : (0 : Int) < (2 : Int) ^ k := Int.pow_pos (by decide)
    have hlo' : -((2 : Int) ^ 63) ≤ x.toBitVec.toInt * (2 : Int) ^ k := by
      rw [← hpow_eq, ← Int.neg_mul]
      exact Int.mul_le_mul_of_nonneg_right hlo_bv (Int.le_of_lt hpow_pos)
    have hhi' : x.toBitVec.toInt * (2 : Int) ^ k < (2 : Int) ^ 63 := by
      rw [← hpow_eq]
      exact Int.mul_lt_mul_of_pos_right hhi_bv hpow_pos
    have h264 : (2 : Int) ^ 64 = 2 * (2 : Int) ^ 63 := by decide
    have hxb_eq : x.toBitVec.toInt =
        if 2 * x.toBitVec.toNat < 2 ^ 64 then (x.toBitVec.toNat : Int)
        else (x.toBitVec.toNat : Int) - (2 : Int) ^ 64 := by
      rw [BitVec.toInt_eq_toNat_cond]; rfl
    have hshift_int : (x.toBitVec <<< k).toInt =
        if 2 * (x.toBitVec.toNat * 2 ^ k % 2 ^ 64) < 2 ^ 64 then
          ((x.toBitVec.toNat * 2 ^ k % 2 ^ 64 : Nat) : Int)
        else
          ((x.toBitVec.toNat * 2 ^ k % 2 ^ 64 : Nat) : Int) - (2 : Int) ^ 64 := by
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; rfl
    rw [hshift_int]
    by_cases hsign : 2 * x.toBitVec.toNat < 2 ^ 64
    · have hxn : x.toBitVec.toInt = (x.toBitVec.toNat : Int) := by rw [hxb_eq]; simp [hsign]
      rw [hxn] at hhi' ⊢
      have hcast : ((x.toBitVec.toNat * 2 ^ k : Nat) : Int) =
          (x.toBitVec.toNat : Int) * (2 : Int) ^ k := by
        rw [Int.natCast_mul, Int.natCast_pow]; rfl
      have hlt63 : x.toBitVec.toNat * 2 ^ k < 2 ^ 63 := by omega
      have hlt64 : x.toBitVec.toNat * 2 ^ k < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hlt64]
      have h2lt : 2 * (x.toBitVec.toNat * 2 ^ k) < 2 ^ 64 := by omega
      simp only [h2lt, ↓reduceIte, hcast]
    · have hxn : x.toBitVec.toInt = (x.toBitVec.toNat : Int) - (2 : Int) ^ 64 := by
        rw [hxb_eq]; simp [hsign]
      rw [hxn] at hlo' hhi' ⊢
      have hxb_lt : x.toBitVec.toNat < 2 ^ 64 := x.toBitVec.isLt
      have hprod_eq : (x.toBitVec.toNat : Int) * (2 : Int) ^ k =
          (2 : Int) ^ 64 * ((2 : Int) ^ k - 1) +
            ((x.toBitVec.toNat : Int) - (2 : Int) ^ 64) * (2 : Int) ^ k + (2 : Int) ^ 64 := by
        have : (2 : Int) ^ 64 * ((2 : Int) ^ k - 1) + (2 : Int) ^ 64 =
            (2 : Int) ^ 64 * (2 : Int) ^ k := by
          rw [Int.mul_sub, Int.mul_one, Int.sub_add_cancel]
        rw [Int.sub_mul]
        omega
      have hrem_hi :
          ((x.toBitVec.toNat : Int) - (2 : Int) ^ 64) * (2 : Int) ^ k + (2 : Int) ^ 64 <
            (2 : Int) ^ 64 := by
        have hneg : ((x.toBitVec.toNat : Int) - (2 : Int) ^ 64) < 0 := by omega
        have hneg2 : ((x.toBitVec.toNat : Int) - (2 : Int) ^ 64) * (2 : Int) ^ k < 0 :=
          Int.mul_neg_of_neg_of_pos hneg hpow_pos
        omega
      have hmod_val : ((x.toBitVec.toNat * 2 ^ k % 2 ^ 64 : Nat) : Int) =
          ((x.toBitVec.toNat : Int) - (2 : Int) ^ 64) * (2 : Int) ^ k + (2 : Int) ^ 64 := by
        have hd : ((x.toBitVec.toNat * 2 ^ k : Nat) : Int) % (2 : Int) ^ 64 =
            ((x.toBitVec.toNat : Int) - (2 : Int) ^ 64) * (2 : Int) ^ k + (2 : Int) ^ 64 := by
          rw [Int.natCast_mul, Int.natCast_pow, show ((2 : Nat) : Int) = 2 from rfl, hprod_eq]
          rw [show (2 : Int) ^ 64 * ((2 : Int) ^ k - 1) +
              ((x.toBitVec.toNat : Int) - (2 : Int) ^ 64) * (2 : Int) ^ k + (2 : Int) ^ 64 =
              ((x.toBitVec.toNat : Int) - (2 : Int) ^ 64) * (2 : Int) ^ k + (2 : Int) ^ 64 +
                (2 : Int) ^ 64 * ((2 : Int) ^ k - 1) by omega]
          rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) hrem_hi]
        simpa [Int.natCast_emod] using hd
      have hnot_lt : ¬ 2 * (x.toBitVec.toNat * 2 ^ k % 2 ^ 64) < 2 ^ 64 := by omega
      simp only [hnot_lt, ↓reduceIte, hmod_val]
      omega
  rw [hmul, Int.shiftRight_eq_div_pow, Int.natCast_pow, show ((2 : Nat) : Int) = 2 from rfl,
    Int.mul_ediv_cancel _ (Int.ne_of_gt (Int.pow_pos (by decide)))]

private theorem sext64_and_mask_eq {sh : UInt8} {mask : UInt64} {imm : UInt64}
    (hsh_pos : 0 < sh.toNat) (hsh_lt : sh.toNat < 64)
    (hmask : mask.toNat = 2 ^ (64 - sh.toNat) - 1)
    (hlo : -(2 ^ (63 - sh.toNat) : Int) ≤ imm.toInt64.toInt)
    (hhi : imm.toInt64.toInt < (2 ^ (63 - sh.toNat) : Int)) :
    sext64 sh (imm &&& mask) = imm.toInt64 := by
  dsimp only [sext64]
  have hshl_eq : (imm &&& mask) <<< sh.toUInt64 = imm <<< sh.toUInt64 := by
    apply UInt64.toNat.inj
    rw [UInt64.toNat_shiftLeft, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64,
      Nat.mod_eq_of_lt hsh_lt, UInt64.toNat_and, hmask, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    have hpow : 2 ^ (64 - sh.toNat) * 2 ^ sh.toNat = 2 ^ 64 := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    rw [← hpow, Nat.mul_mod_mul_right, Nat.mul_mod_mul_right, Nat.mod_mod]
  rw [hshl_eq]
  have hu : sh.toUInt64 = UInt64.ofNat sh.toNat := by
    apply UInt64.toNat.inj
    rw [UInt8.toNat_toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [hu]
  exact int64_ashr_shl_self hsh_pos hsh_lt hlo hhi

theorem sext64_56_and_ff_eq {imm : UInt64}
    (hlo : (-128 : Int64) ≤ imm.toInt64) (hhi : imm.toInt64 ≤ 127) :
    sext64 56 (imm &&& 0xff) = imm.toInt64 := by
  rw [Int64.le_iff_toInt_le] at hlo hhi
  exact sext64_and_mask_eq (sh := 56) (mask := 0xff) (by decide) (by decide) (by decide)
    (by
      have h1 : (-128 : Int64).toInt = -128 := by decide
      rw [h1] at hlo; exact hlo)
    (by
      have h2 : (127 : Int64).toInt = 127 := by decide
      have h3 : ((2 : Int) ^ (63 - (56 : UInt8).toNat)) = 128 := by decide
      rw [h2] at hhi; rw [h3]; omega)

theorem sext64_48_and_ffff_eq {imm : UInt64}
    (hlo : (-32768 : Int64) ≤ imm.toInt64) (hhi : imm.toInt64 ≤ 32767) :
    sext64 48 (imm &&& 0xffff) = imm.toInt64 := by
  rw [Int64.le_iff_toInt_le] at hlo hhi
  exact sext64_and_mask_eq (sh := 48) (mask := 0xffff) (by decide) (by decide) (by decide)
    (by
      have h1 : (-32768 : Int64).toInt = -32768 := by decide
      rw [h1] at hlo; exact hlo)
    (by
      have h2 : (32767 : Int64).toInt = 32767 := by decide
      have h3 : ((2 : Int) ^ (63 - (48 : UInt8).toNat)) = 32768 := by decide
      rw [h2] at hhi; rw [h3]; omega)

theorem sext64_32_and_mask32_eq {imm : UInt64}
    (hlo : (-2147483648 : Int64) ≤ imm.toInt64) (hhi : imm.toInt64 ≤ 2147483647) :
    sext64 32 (imm &&& mask32) = imm.toInt64 := by
  rw [Int64.le_iff_toInt_le] at hlo hhi
  exact sext64_and_mask_eq (sh := 32) (mask := mask32) (by decide) (by decide) (by decide)
    (by
      have h1 : (-2147483648 : Int64).toInt = -2147483648 := by decide
      rw [h1] at hlo; exact hlo)
    (by
      have h2 : (2147483647 : Int64).toInt = 2147483647 := by decide
      have h3 : ((2 : Int) ^ (63 - (32 : UInt8).toNat)) = 2147483648 := by decide
      rw [h2] at hhi; rw [h3]; omega)

/-! ## 6. Bit-Level `ctz64` / `evalCtz` Characterization (`lowerOne` & `W4`) -/

/-- Exact specification of trailing-zero count `k` for a 64-bit word `x`. -/
@[expose] def CtzSpec (x : UInt64) (k : Nat) : Prop :=
  k ≤ 64 ∧ (∀ j, j < k → x.toNat.testBit j = false) ∧ (k < 64 → x.toNat.testBit k = true)

theorem ctzSpec_unique {x : UInt64} {k1 k2 : Nat}
    (h1 : CtzSpec x k1) (h2 : CtzSpec x k2) : k1 = k2 := by
  have hk1 := h1.1
  have hk2 := h2.1
  by_cases hlt : k1 < k2
  · exfalso
    have ht := h1.2.2 (by omega)
    have hf := h2.2.1 k1 hlt
    rw [ht] at hf; cases hf
  · by_cases hgt : k2 < k1
    · exfalso
      have ht := h2.2.2 (by omega)
      have hf := h1.2.1 k2 hgt
      rw [ht] at hf; cases hf
    · omega

private theorem nat_eq_zero_of_testBit_all_false {n w : Nat} (hlt : n < 2 ^ w)
    (h : ∀ j, j < w → n.testBit j = false) : n = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.zero_testBit]
  by_cases hj : j < w
  · exact h j hj
  · exact Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem ctz_bisect_step {k : Nat} (hk : 0 < k) (hk2 : 2 * k ≤ 64)
    {mk : UInt64} (hmk : mk.toNat = 2 ^ k - 1)
    {acc y : UInt64} (hacc : acc.toNat + 2 * k ≤ 64)
    (hynz : ∃ j, j < 2 * k ∧ y.toNat.testBit j = true) :
    let b := y &&& mk == 0
    let acc' := if b then acc + UInt64.ofNat k else acc
    let y' := if b then y >>> UInt64.ofNat k else y
    acc'.toNat + k ≤ 64 ∧
    (∃ j, j < k ∧ y'.toNat.testBit j = true) ∧
    (∀ r, r < k → (∀ j, j < r → y'.toNat.testBit j = false) → y'.toNat.testBit r = true →
      (∀ j, j < (acc'.toNat - acc.toNat) + r → y.toNat.testBit j = false) ∧
      y.toNat.testBit ((acc'.toNat - acc.toNat) + r) = true) := by
  dsimp only
  have hmod : (y &&& mk).toNat = y.toNat % 2 ^ k := by
    rw [UInt64.toNat_and, hmk, Nat.and_two_pow_sub_one_eq_mod]
  have hshr : ∀ j, (y >>> UInt64.ofNat k).toNat.testBit j = y.toNat.testBit (k + j) := by
    intro j
    rw [UInt64.toNat_shiftRight, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega : k < 64),
      Nat.testBit_shiftRight]
  split
  · next hb =>
    have hy0 : y.toNat % 2 ^ k = 0 := by
      rw [← hmod, beq_iff_eq.mp hb]; rfl
    have hlow : ∀ j, j < k → y.toNat.testBit j = false := by
      intro j hj
      have := Nat.testBit_mod_two_pow y.toNat k j
      rw [hy0, Nat.zero_testBit] at this
      simpa [hj] using this.symm
    have hacc' : (acc + UInt64.ofNat k).toNat = acc.toNat + k := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega)]
    refine ⟨by omega, ?_, ?_⟩
    · rcases hynz with ⟨j, hj, hjt⟩
      have hge : k ≤ j := by
        cases Nat.lt_or_ge j k with
        | inl hlt =>
          have hf := hlow j hlt
          rw [hjt] at hf; cases hf
        | inr hge => exact hge
      refine ⟨j - k, by omega, ?_⟩
      rw [hshr, show k + (j - k) = j by omega]
      exact hjt
    · intro r hr hall htr
      rw [show (acc + UInt64.ofNat k).toNat - acc.toNat = k by omega]
      refine ⟨fun j hj => ?_, ?_⟩
      · by_cases hjk : j < k
        · exact hlow j hjk
        · have := hall (j - k) (by omega)
          rw [hshr, show k + (j - k) = j by omega] at this
          exact this
      · rw [hshr] at htr; exact htr
  · next hb =>
    have hyne : y.toNat % 2 ^ k ≠ 0 := by
      intro h0
      apply hb
      apply beq_iff_eq.mpr
      apply UInt64.toNat.inj
      rw [hmod, h0]; rfl
    have hex : ∃ j, j < k ∧ y.toNat.testBit j = true := by
      apply Classical.byContradiction
      intro hno
      apply hyne
      apply nat_eq_zero_of_testBit_all_false (Nat.mod_lt _ (Nat.pow_pos (by decide)))
      intro j hj
      rw [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and]
      cases ht : y.toNat.testBit j with
      | false => rfl
      | true => exact absurd ⟨j, hj, ht⟩ hno
    refine ⟨by omega, hex, fun r _ hall htr => ?_⟩
    simpa [Nat.sub_self] using And.intro hall htr

theorem ctz64_spec (x : UInt64) : CtzSpec x (ctz64 x).toNat := by
  by_cases hx0 : x = 0
  · subst hx0
    refine ⟨by decide, fun j _ => by simp, fun h => by
      have : (ctz64 0).toNat = 64 := by decide
      omega⟩
  · have hxb : (x == 0) = false := beq_false_of_ne hx0
    have hynz : ∃ j, j < 2 * 32 ∧ x.toNat.testBit j = true := by
      apply Classical.byContradiction
      intro hno
      apply hx0
      apply UInt64.toNat.inj
      apply nat_eq_zero_of_testBit_all_false (w := 64) (show x.toNat < 2 ^ 64 from x.toNat_lt_size)
      intro j hj
      cases ht : x.toNat.testBit j with
      | false => rfl
      | true => exact absurd ⟨j, hj, ht⟩ hno
    dsimp only [ctz64]
    simp only [hxb, Bool.false_eq_true, ↓reduceIte]
    let b32 := (x &&& 0x00000000ffffffff == 0)
    let n1 : UInt64 := if b32 then (0 : UInt64) + UInt64.ofNat 32 else 0
    let x1 : UInt64 := if b32 then x >>> UInt64.ofNat 32 else x
    let b16 := (x1 &&& 0x000000000000ffff == 0)
    let n2 : UInt64 := if b16 then n1 + UInt64.ofNat 16 else n1
    let x2 : UInt64 := if b16 then x1 >>> UInt64.ofNat 16 else x1
    let b8 := (x2 &&& 0x00000000000000ff == 0)
    let n3 : UInt64 := if b8 then n2 + UInt64.ofNat 8 else n2
    let x3 : UInt64 := if b8 then x2 >>> UInt64.ofNat 8 else x2
    let b4 := (x3 &&& 0x000000000000000f == 0)
    let n4 : UInt64 := if b4 then n3 + UInt64.ofNat 4 else n3
    let x4 : UInt64 := if b4 then x3 >>> UInt64.ofNat 4 else x3
    let b2 := (x4 &&& 0x0000000000000003 == 0)
    let n5 : UInt64 := if b2 then n4 + UInt64.ofNat 2 else n4
    let x5 : UInt64 := if b2 then x4 >>> UInt64.ofNat 2 else x4
    let b1 := (x5 &&& 1 == 0)
    let n6 : UInt64 := if b1 then n5 + UInt64.ofNat 1 else n5
    have s32 := ctz_bisect_step (k := 32) (by decide) (by decide) (mk := 0x00000000ffffffff)
      (by decide) (acc := 0) (y := x) (by decide) hynz
    have s16 := ctz_bisect_step (k := 16) (by decide) (by decide) (mk := 0x000000000000ffff)
      (by decide) (acc := n1) (y := x1) s32.1 s32.2.1
    have s8 := ctz_bisect_step (k := 8) (by decide) (by decide) (mk := 0x00000000000000ff)
      (by decide) (acc := n2) (y := x2) s16.1 s16.2.1
    have s4 := ctz_bisect_step (k := 4) (by decide) (by decide) (mk := 0x000000000000000f)
      (by decide) (acc := n3) (y := x3) s8.1 s8.2.1
    have s2 := ctz_bisect_step (k := 2) (by decide) (by decide) (mk := 0x0000000000000003)
      (by decide) (acc := n4) (y := x4) s4.1 s4.2.1
    have s1 := ctz_bisect_step (k := 1) (by decide) (by decide) (mk := 1)
      (by decide) (acc := n5) (y := x5) s2.1 s2.2.1
    have hle_step : ∀ (a : UInt64) (b : Bool) (c : Nat), a.toNat + c ≤ 64 →
        a.toNat ≤ (if b then a + UInt64.ofNat c else a).toNat ∧
        (if b then a + UInt64.ofNat c else a).toNat - a.toNat ≤ c := by
      intro a b c hac
      split
      · rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : c < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega)]
        omega
      · omega
    have h1a : n1.toNat + 32 ≤ 64 := s32.1
    have h2a : n2.toNat + 16 ≤ 64 := s16.1
    have h3a : n3.toNat + 8 ≤ 64 := s8.1
    have h4a : n4.toNat + 4 ≤ 64 := s4.1
    have h5a : n5.toNat + 2 ≤ 64 := s2.1
    have h6a : n6.toNat + 1 ≤ 64 := s1.1
    have hn1 := hle_step 0 b32 32 (by decide)
    have hn2 := hle_step n1 b16 16 (by omega)
    have hn3 := hle_step n2 b8 8 (by omega)
    have hn4 := hle_step n3 b4 4 (by omega)
    have hn5 := hle_step n4 b2 2 (by omega)
    have hn6 := hle_step n5 b1 1 (by omega)
    change (0 : UInt64).toNat ≤ n1.toNat ∧ n1.toNat - (0 : UInt64).toNat ≤ 32 at hn1
    change n1.toNat ≤ n2.toNat ∧ n2.toNat - n1.toNat ≤ 16 at hn2
    change n2.toNat ≤ n3.toNat ∧ n3.toNat - n2.toNat ≤ 8 at hn3
    change n3.toNat ≤ n4.toNat ∧ n4.toNat - n3.toNat ≤ 4 at hn4
    change n4.toNat ≤ n5.toNat ∧ n5.toNat - n4.toNat ≤ 2 at hn5
    change n5.toNat ≤ n6.toNat ∧ n6.toNat - n5.toNat ≤ 1 at hn6
    rcases s1.2.1 with ⟨r0, hr0, hr0t⟩
    have hr0_eq : r0 = 0 := by omega
    subst hr0_eq
    have q5 := s1.2.2 0 (by decide) (fun _ h => by omega) hr0t
    change (∀ j, j < (n6.toNat - n5.toNat) + 0 → x5.toNat.testBit j = false) ∧
      x5.toNat.testBit ((n6.toNat - n5.toNat) + 0) = true at q5
    rw [Nat.add_zero] at q5
    have q4 := s2.2.2 (n6.toNat - n5.toNat) (by omega) q5.1 q5.2
    change (∀ j, j < (n5.toNat - n4.toNat) + (n6.toNat - n5.toNat) → x4.toNat.testBit j = false) ∧
      x4.toNat.testBit ((n5.toNat - n4.toNat) + (n6.toNat - n5.toNat)) = true at q4
    rw [show (n5.toNat - n4.toNat) + (n6.toNat - n5.toNat) = n6.toNat - n4.toNat by omega] at q4
    have q3 := s4.2.2 (n6.toNat - n4.toNat) (by omega) q4.1 q4.2
    change (∀ j, j < (n4.toNat - n3.toNat) + (n6.toNat - n4.toNat) → x3.toNat.testBit j = false) ∧
      x3.toNat.testBit ((n4.toNat - n3.toNat) + (n6.toNat - n4.toNat)) = true at q3
    rw [show (n4.toNat - n3.toNat) + (n6.toNat - n4.toNat) = n6.toNat - n3.toNat by omega] at q3
    have q2 := s8.2.2 (n6.toNat - n3.toNat) (by omega) q3.1 q3.2
    change (∀ j, j < (n3.toNat - n2.toNat) + (n6.toNat - n3.toNat) → x2.toNat.testBit j = false) ∧
      x2.toNat.testBit ((n3.toNat - n2.toNat) + (n6.toNat - n3.toNat)) = true at q2
    rw [show (n3.toNat - n2.toNat) + (n6.toNat - n3.toNat) = n6.toNat - n2.toNat by omega] at q2
    have q1 := s16.2.2 (n6.toNat - n2.toNat) (by omega) q2.1 q2.2
    change (∀ j, j < (n2.toNat - n1.toNat) + (n6.toNat - n2.toNat) → x1.toNat.testBit j = false) ∧
      x1.toNat.testBit ((n2.toNat - n1.toNat) + (n6.toNat - n2.toNat)) = true at q1
    rw [show (n2.toNat - n1.toNat) + (n6.toNat - n2.toNat) = n6.toNat - n1.toNat by omega] at q1
    have q0 := s32.2.2 (n6.toNat - n1.toNat) (by omega) q1.1 q1.2
    change (∀ j, j < (n1.toNat - (0 : UInt64).toNat) + (n6.toNat - n1.toNat) →
        x.toNat.testBit j = false) ∧
      x.toNat.testBit ((n1.toNat - (0 : UInt64).toNat) + (n6.toNat - n1.toNat)) = true at q0
    rw [show (n1.toNat - (0 : UInt64).toNat) + (n6.toNat - n1.toNat) = n6.toNat by
      have : (0 : UInt64).toNat = 0 := rfl; omega] at q0
    have h032 : (0 : UInt64) + UInt64.ofNat 32 = 32 := by decide
    have hn6_spec : CtzSpec x n6.toNat := ⟨by omega, q0.1, fun _ => q0.2⟩
    simpa [n6, b1, n5, x5, b2, n4, x4, b4, n3, x3, b8, n2, x2, b16, n1, x1, b32, h032] using
      hn6_spec

theorem ctz64_le_64 (x : UInt64) : (ctz64 x).toNat ≤ 64 :=
  (ctz64_spec x).1

theorem evalCtz_64_eq (a : UInt64) : evalCtz 64 a = ctz64 a := by
  dsimp only [evalCtz]
  have hle : (ctz64 a).toNat ≤ 64 := ctz64_le_64 a
  have h64 : (64 : UInt8).toUInt64 = 64 := rfl
  rw [h64]
  have hngt : ¬ (ctz64 a > 64) := by
    intro hlt
    have h1 := UInt64.lt_iff_toNat_lt.mp hlt
    have h2 : (64 : UInt64).toNat = 64 := rfl
    omega
  simp only [hngt, ↓reduceIte]

theorem ctz64_or_pow2_eq_evalCtz {a imm : UInt64}
    (hhi : ctz64 imm < 64) :
    ctz64 (a ||| imm) = evalCtz (UInt8.ofNat (ctz64 imm).toNat) a := by
  have hka := ctz64_spec a
  have hki := ctz64_spec imm
  have hki_lt : (ctz64 imm).toNat < 64 := UInt64.lt_iff_toNat_lt.mp hhi
  have hspec_or : CtzSpec (a ||| imm) (min (ctz64 a).toNat (ctz64 imm).toNat) := by
    refine ⟨by omega, ?_, ?_⟩
    · intro j hj
      rw [UInt64.toNat_or, Nat.testBit_or, hka.2.1 j (by omega), hki.2.1 j (by omega)]
      rfl
    · intro _
      rw [UInt64.toNat_or, Nat.testBit_or]
      by_cases hle : (ctz64 a).toNat ≤ (ctz64 imm).toNat
      · rw [Nat.min_eq_left hle, hka.2.2 (by omega)]
        rfl
      · rw [Nat.min_eq_right (by omega), hki.2.2 hki_lt]
        simp
  have hctz_or : (ctz64 (a ||| imm)).toNat = min (ctz64 a).toNat (ctz64 imm).toNat :=
    ctzSpec_unique (ctz64_spec (a ||| imm)) hspec_or
  apply UInt64.toNat.inj
  rw [hctz_or]
  dsimp only [evalCtz]
  have hu : (UInt8.ofNat (ctz64 imm).toNat).toUInt64 = ctz64 imm := by
    apply UInt64.toNat.inj
    rw [UInt8.toNat_toUInt64, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [hu]
  split
  · next hgt =>
    have hlt := UInt64.lt_iff_toNat_lt.mp hgt
    omega
  · next hngt =>
    have hle : (ctz64 a).toNat ≤ (ctz64 imm).toNat := by
      cases Nat.lt_or_ge (ctz64 imm).toNat (ctz64 a).toNat with
      | inl h => exact absurd (UInt64.lt_iff_toNat_lt.mpr h) hngt
      | inr h => exact h
    omega

end LeanQbe.T.FastInterp.RB64
