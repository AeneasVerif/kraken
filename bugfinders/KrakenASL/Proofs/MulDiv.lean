module

public import KrakenASL.Proofs.CondSel

/-! # Multiply and divide: the spec's step in closed form, and Kraken's agreement with it

`MADD`, `MSUB` (and so `MUL`, `MNEG`), `SMULH`, `UMULH`, `SMADDL`, `SMSUBL`, `UMADDL`, `UMSUBL` (and
so `SMULL`, `SMNEGL`, `UMULL`, `UMNEGL`), `UDIV` and `SDIV`. Each reads registers (`X_w_run`),
computes an integer, and writes its low bits to `Rd` (`Xw_zr_run`), so all share one agreement proof
(`dp_matches_of`) given the class's closed form. The arithmetic is in the `*_eq` lemmas: the spec
computes on unbounded integers, Kraken on bitvectors. Division by zero gives zero in both; `SDIV`'s
`INT_MIN / -1` wraps to `INT_MIN` in both. -/

@[expose] public section

open Kraken.AArch64

namespace KrakenASL.Proofs.MulDiv

open KrakenASL KrakenASL.Spec KrakenASL.Asl KrakenASL.Proofs KrakenASL.Proofs.Branch
open KrakenASL.Proofs.CondSel

/-! ## Arithmetic -/

theorem ofInt_toNat' {k : Nat} (x : BitVec k) : BitVec.ofInt k (x.toNat : Int) = x := by
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem madd_eq {k : Nat} (a b c : BitVec k) :
    BitVec.ofInt k ((a.toNat : Int) + (b.toNat : Int) * (c.toNat : Int)) = b * c + a := by
  rw [BitVec.ofInt_add, BitVec.ofInt_mul, ofInt_toNat', ofInt_toNat', ofInt_toNat', BitVec.add_comm]

theorem msub_eq {k : Nat} (a b c : BitVec k) :
    BitVec.ofInt k ((a.toNat : Int) - (b.toNat : Int) * (c.toNat : Int)) = a - b * c := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, Int.neg_mul_eq_neg_mul, BitVec.ofInt_mul, BitVec.ofInt_neg,
    ofInt_toNat', ofInt_toNat', ofInt_toNat', BitVec.sub_eq_add_neg, BitVec.neg_mul]

/-- The high half of a 128-bit product. -/
theorem high_eq (x : Int) : BitVec.ofInt 64 (x >>> 64) = (BitVec.ofInt 128 x).extractLsb' 64 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, BitVec.toNat_ofInt, Int.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow]
  simp only [Nat.reducePow]
  omega

/-- The spec's signed division, by magnitudes with the sign fixed up, truncates. -/
theorem sdiv_int (a b : Int) :
    (if (decide (a < 0) == decide (b < 0)) = true then (if a < 0 then -a else a) / (if b < 0 then -b else b)
      else -((if a < 0 then -a else a) / (if b < 0 then -b else b))) = a.tdiv b := by
  by_cases ha : a < 0 <;> by_cases hb' : b < 0 <;> simp only [ha, hb', decide_true, decide_false,
    beq_self_eq_true, ite_true, ite_false, Bool.true_beq, Bool.false_beq, Bool.not_true, Bool.false_eq_true]
  · rw [← Int.neg_tdiv_neg, Int.tdiv_eq_ediv_of_nonneg (by omega)]
  · rw [← Int.tdiv_eq_ediv_of_nonneg (show 0 ≤ -a by omega), Int.neg_tdiv, Int.neg_neg]
  · rw [← Int.tdiv_eq_ediv_of_nonneg (show 0 ≤ a by omega), Int.tdiv_neg, Int.neg_neg]
  · rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]

theorem sdiv_eq {k : Nat} (x y : BitVec k) : BitVec.ofInt k (x.toInt.tdiv y.toInt) = x.sdiv y := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_ofInt, BitVec.toInt_sdiv]

theorem udiv_eq {k : Nat} (x y : BitVec k) :
    BitVec.ofInt k ((x.toNat : Int) / (y.toNat : Int)) = x / y := by
  rw [← Int.natCast_ediv, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_udiv, Nat.mod_eq_of_lt]
  exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt

/-! ## Spec primitives -/

theorem islice0 (x : Int) (n : Nat) : (Asl.Int.slice x 0 (n : Int) : M Bits) = pure ⟨n, BitVec.ofInt n x⟩ := by
  simp [Asl.Int.slice]

theorem sint_w (w : RegWidth) (v : BitVec w.bits) : (Bits.SInt ⟨w.bits, v⟩ : M Int) = pure v.toInt := by
  cases w <;> simp [Bits.SInt]

theorem sint_n (n : Nat) (v : BitVec n) (h : 0 < n) : (Bits.SInt ⟨n, v⟩ : M Int) = pure v.toInt := by
  simp [Bits.SInt, h]

theorem uint_eq {n : Nat} (v : BitVec n) : Bits.UInt ⟨n, v⟩ = (v.toNat : Int) := rfl

/-! ## Encodings -/

theorem fld3 (sf : BitVec 1) (op31 : BitVec 3) (rm : BitVec 5) (o0 : BitVec 1) (ra rn rd : BitVec 5) :
    ((dp3Word sf op31 rm o0 ra rn rd : BitVec 32) >>> 31).setWidth 1 = sf ∧
    ((dp3Word sf op31 rm o0 ra rn rd : BitVec 32) >>> 16).setWidth 5 = rm ∧
    ((dp3Word sf op31 rm o0 ra rn rd : BitVec 32) >>> 10).setWidth 5 = ra ∧
    ((dp3Word sf op31 rm o0 ra rn rd : BitVec 32) >>> 5).setWidth 5 = rn ∧
    ((dp3Word sf op31 rm o0 ra rn rd : BitVec 32) >>> 0).setWidth 5 = rd := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext i hi <;>
    simp only [dp3Word, BitVec.getElem_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append] <;>
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp

theorem fld2 (sf : BitVec 1) (rm : BitVec 5) (opcode : BitVec 6) (rn rd : BitVec 5) :
    ((dp2Word sf rm opcode rn rd : BitVec 32) >>> 31).setWidth 1 = sf ∧
    ((dp2Word sf rm opcode rn rd : BitVec 32) >>> 16).setWidth 5 = rm ∧
    ((dp2Word sf rm opcode rn rd : BitVec 32) >>> 5).setWidth 5 = rn ∧
    ((dp2Word sf rm opcode rn rd : BitVec 32) >>> 0).setWidth 5 = rd := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i hi <;>
    simp only [dp2Word, BitVec.getElem_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append] <;>
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp

/-- Proves `cls.encodings.any (·.matches word) = true` for a concrete word by its bits. -/
macro "matches_bits" w:ident : tactic => `(tactic| (
  simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, Bool.or_false, Bool.or_eq_true,
    beq_iff_eq]
  first
    | (ext i hi; simp only [$w:ident, BitVec.getElem_and, BitVec.getElem_append]
       rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
         (first | omega | simp) <;> done)
    | (left; ext i hi; simp only [$w:ident, BitVec.getElem_and, BitVec.getElem_append]
       rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
         (first | omega | simp) <;> done)
    | (right; ext i hi; simp only [$w:ident, BitVec.getElem_and, BitVec.getElem_append]
       rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
         (first | omega | simp) <;> done)))

theorem matches_dp3 (cls : Cls) (sf : BitVec 1) (op31 : BitVec 3) (o0 : BitVec 1) (m a n d : BitVec 5)
    (hc : cls = .instr_madd ∧ op31 = 0 ∧ o0 = 0 ∨ cls = .instr_msub ∧ op31 = 0 ∧ o0 = 1 ∨
      cls = .instr_smaddl ∧ sf = 1 ∧ op31 = 1 ∧ o0 = 0 ∨ cls = .instr_smsubl ∧ sf = 1 ∧ op31 = 1 ∧ o0 = 1 ∨
      cls = .instr_umaddl ∧ sf = 1 ∧ op31 = 5 ∧ o0 = 0 ∨ cls = .instr_umsubl ∧ sf = 1 ∧ op31 = 5 ∧ o0 = 1 ∨
      cls = .instr_smulh ∧ sf = 1 ∧ op31 = 2 ∧ o0 = 0 ∧ a = 31 ∨
      cls = .instr_umulh ∧ sf = 1 ∧ op31 = 6 ∧ o0 = 0 ∧ a = 31) :
    cls.encodings.any (·.matches (dp3Word sf op31 m o0 a n d)) = true := by
  have hsf : sf = 0 ∨ sf = 1 := by rcases sf with ⟨_|_|_⟩ <;> simp_all <;> omega
  rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rcases hsf with rfl | rfl <;> matches_bits dp3Word
  · rcases hsf with rfl | rfl <;> matches_bits dp3Word
  all_goals matches_bits dp3Word

theorem matches_dp2 (cls : Cls) (sf : BitVec 1) (opcode : BitVec 6) (m n d : BitVec 5)
    (hc : cls = .instr_udiv ∧ opcode = 2 ∨ cls = .instr_sdiv ∧ opcode = 3) :
    cls.encodings.any (·.matches (dp2Word sf m opcode n d)) = true := by
  have hsf : sf = 0 ∨ sf = 1 := by rcases sf with ⟨_|_|_⟩ <;> simp_all <;> omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hsf with rfl | rfl <;> matches_bits dp2Word

/-! ## The shared agreement proof -/

theorem dp_arm (s : MachineData) (pc : Int64) (σ : St) (hrel : Rel ⟨s, pc⟩ σ) {w : RegWidth}
    (d : RegOrZr w) (v : BitVec w.bits) (cls : Cls) (word : BitVec 32)
    (hm : cls.encodings.any (·.matches word) = true)
    (hc : ∀ σ', Rel ⟨s, pc⟩ σ' →
      (cls.run ⟨32, word⟩).run σ' = .ok ((), wrPost σ' (zrField d).toNat (v.setWidth 64))) :
    Arm.run ⟨cls, word⟩ σ = .ok ((), csPost σ (zrField d).toNat (v.setWidth 64)) := by
  rw [arm_run_of ⟨cls, word⟩ σ _ hm (hc _ (rel_kb s pc σ hrel))]
  rw [ite_eq_right_of_eq_false _ _ (by rw [wrPost_kb]; exact eq_false Bool.false_ne_true)]
  rfl

/-- Soundness and completeness of an instruction that writes `val s` to `d`, from the spec's closed
form and Kraken's outcome. -/
theorem dp_matches_of [Kraken.Labels] {w : RegWidth} (d : RegOrZr w) (o : Operation w) (cls : Cls)
    (word : BitVec 32) (p : Std.Rco Int64) (val : MachineData → BitVec w.bits)
    (hm : cls.encodings.any (·.matches word) = true)
    (hc : ∀ s pc σ, Rel ⟨s, pc⟩ σ →
      (cls.run ⟨32, word⟩).run σ = .ok ((), wrPost σ (zrField d).toNat ((val s).setWidth 64)))
    (hk : ∀ s (post : MachineState → Prop), (KrakenASL.Kraken.run ⟨w, o⟩ s p).All post ↔
      post ⟨{ s with regs := s.regs.setRegOrZr d (val s) }, p.upper⟩) :
    SoundForAnyPC ⟨w, o⟩ ⟨cls, word⟩ p ∧ CompleteForAnyPC ⟨w, o⟩ ⟨cls, word⟩ p := by
  refine ⟨fun s σ post hs hkr => ?_, fun s σ post hs ha => ?_⟩
  · rw [hk] at hkr
    rw [dp_arm s _ σ hs.rel d _ cls word hm (hc s _)]
    exact ⟨hs.inv.of_fixed (csPost_fixed ..), csPost_fixed .., _,
      rel_post s _ _ σ hs.rel d _ (lr_eq p hs.len).symm, hkr⟩
  · rw [dp_arm s _ σ hs.rel d _ cls word hm (hc s _)] at ha
    rw [hk]
    exact ha _ (rel_post s _ _ σ hs.rel d _ (lr_eq p hs.len).symm)

/-! ## Closed forms -/

theorem madd_cls (σ : St) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) {w : RegWidth}
    (d n m a : RegOrZr w) :
    (Cls.instr_madd.run ⟨32, dp3Word (sfBit w) 0 (zrField m) 0 (zrField a) (zrField n) (zrField d)⟩).run σ =
      .ok ((), wrPost σ (zrField d).toNat
        ((s.regs.getRegOrZr n * s.regs.getRegOrZr m + s.regs.getRegOrZr a).setWidth 64)) := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := fld3 (sfBit w) 0 (zrField m) 0 (zrField a) (zrField n) (zrField d)
  have hds : ((32 : Int) * 2 ^ (sfBit w).toNat) = (w.bits : Int) := by cases w <;> decide
  have hs : (shl 32 ({ w := 1, v := sfBit w } : Bits).UInt : M Int) = pure (w.bits : Int) := by
    simp [shl, Bits.UInt, hds]
  simp only [Cls.run, instr_madd, bind_run]
  simp only [Int.reduceSub, Int.reduceAdd]
  simp (disch := decide) only [slice_word]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, pure_run, Outcome.ok_bind']
  rw [uint_eq (zrField d), uint_eq (zrField n), uint_eq (zrField m), uint_eq (zrField a), hs]
  simp only [pure_run, Outcome.ok_bind', bind_run, X_w_run σ s pc hrel, uint_eq, islice0, madd_eq]
  exact Xw_zr_run σ d _

theorem msub_cls (σ : St) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) {w : RegWidth}
    (d n m a : RegOrZr w) :
    (Cls.instr_msub.run ⟨32, dp3Word (sfBit w) 0 (zrField m) 1 (zrField a) (zrField n) (zrField d)⟩).run σ =
      .ok ((), wrPost σ (zrField d).toNat
        ((s.regs.getRegOrZr a - s.regs.getRegOrZr n * s.regs.getRegOrZr m).setWidth 64)) := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := fld3 (sfBit w) 0 (zrField m) 1 (zrField a) (zrField n) (zrField d)
  have hds : ((32 : Int) * 2 ^ (sfBit w).toNat) = (w.bits : Int) := by cases w <;> decide
  have hs : (shl 32 ({ w := 1, v := sfBit w } : Bits).UInt : M Int) = pure (w.bits : Int) := by
    simp [shl, Bits.UInt, hds]
  simp only [Cls.run, instr_msub, bind_run]
  simp only [Int.reduceSub, Int.reduceAdd]
  simp (disch := decide) only [slice_word]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, pure_run, Outcome.ok_bind']
  rw [uint_eq (zrField d), uint_eq (zrField n), uint_eq (zrField m), uint_eq (zrField a), hs]
  simp only [pure_run, Outcome.ok_bind', bind_run, X_w_run σ s pc hrel, uint_eq, islice0, msub_eq]
  exact Xw_zr_run σ d _

/-! ### The 64-bit-only classes -/

theorem X64_run (σ : St) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) (r : RegOrZr .W64) :
    (X 64 ((zrField r).toNat : Int)).run σ = .ok (⟨64, s.regs.getRegOrZr r⟩, σ) :=
  X_w_run σ s pc hrel r

theorem X32_run (σ : St) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) (r : RegOrZr .W32) :
    (X 32 ((zrField r).toNat : Int)).run σ = .ok (⟨32, s.regs.getRegOrZr r⟩, σ) :=
  X_w_run σ s pc hrel r

theorem Xw64_run (σ : St) (d : RegOrZr .W64) (v : BitVec 64) :
    («X-3» 64 ⟨64, v⟩ ((zrField d).toNat : Int)).run σ = .ok ((), wrPost σ (zrField d).toNat (v.setWidth 64)) :=
  Xw_zr_run σ d v

theorem sint64 (v : BitVec 64) : (Bits.SInt ⟨64, v⟩ : M Int) = pure v.toInt := sint_n 64 v (by decide)
theorem sint32 (v : BitVec 32) : (Bits.SInt ⟨32, v⟩ : M Int) = pure v.toInt := sint_n 32 v (by decide)

theorem islice_64_0 (x : Int) : (Asl.Int.slice x 0 64 : M Bits) = pure ⟨64, BitVec.ofInt 64 x⟩ := by
  simp [Asl.Int.slice]

theorem islice_64_64 (x : Int) : (Asl.Int.slice x 64 64 : M Bits) = pure ⟨64, BitVec.ofInt 64 (x >>> 64)⟩ := by
  simp [Asl.Int.slice]

/-- The prelude shared by the 64-bit-only classes: decode the fields. -/
macro "dp3_64_prelude" cls:ident fs:term : tactic => `(tactic| (
  obtain ⟨f1, f2, f3, f4, f5⟩ := $fs
  simp only [Cls.run, $cls:ident, bind_run]
  simp only [Int.reduceSub, Int.reduceAdd]
  simp (disch := decide) only [slice_word]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, pure_run, Outcome.ok_bind', uint_eq]))

theorem smulh_cls (σ : St) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) (d n m : RegOrZr .W64) :
    (Cls.instr_smulh.run ⟨32, dp3Word 1 2 (zrField m) 0 31 (zrField n) (zrField d)⟩).run σ =
      .ok ((), wrPost σ (zrField d).toNat
        (((BitVec.ofInt 128 ((s.regs.getRegOrZr n).toInt * (s.regs.getRegOrZr m).toInt)).extractLsb' 64 64
          : BitVec 64).setWidth 64)) := by
  dp3_64_prelude instr_smulh (fld3 1 2 (zrField m) 0 31 (zrField n) (zrField d))
  simp only [bind_run, X64_run σ s pc hrel, Outcome.ok_bind', sint64, pure_run, islice_64_64, high_eq]
  exact Xw64_run σ d _

theorem umulh_cls (σ : St) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) (d n m : RegOrZr .W64) :
    (Cls.instr_umulh.run ⟨32, dp3Word 1 6 (zrField m) 0 31 (zrField n) (zrField d)⟩).run σ =
      .ok ((), wrPost σ (zrField d).toNat
        (((BitVec.ofInt 128 (((s.regs.getRegOrZr n).toNat : Int) * ((s.regs.getRegOrZr m).toNat : Int))).extractLsb'
          64 64 : BitVec 64).setWidth 64)) := by
  dp3_64_prelude instr_umulh (fld3 1 6 (zrField m) 0 31 (zrField n) (zrField d))
  simp only [bind_run, X64_run σ s pc hrel, Outcome.ok_bind', uint_eq, pure_run, islice_64_64, high_eq]
  exact Xw64_run σ d _

theorem smaddl_cls (σ : St) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) (d : RegOrZr .W64)
    (n m : RegOrZr .W32) (a : RegOrZr .W64) :
    (Cls.instr_smaddl.run ⟨32, dp3Word 1 1 (zrField m) 0 (zrField a) (zrField n) (zrField d)⟩).run σ =
      .ok ((), wrPost σ (zrField d).toNat ((BitVec.ofInt 64
        ((s.regs.getRegOrZr n).toInt * (s.regs.getRegOrZr m).toInt + (s.regs.getRegOrZr a).toInt)).setWidth 64)) := by
  dp3_64_prelude instr_smaddl (fld3 1 1 (zrField m) 0 (zrField a) (zrField n) (zrField d))
  simp only [bind_run, X64_run σ s pc hrel, X32_run σ s pc hrel, Outcome.ok_bind', sint64, sint32, pure_run,
    islice_64_0]
  rw [Int.add_comm (BitVec.toInt _)]
  exact Xw64_run σ d _

theorem smsubl_cls (σ : St) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) (d : RegOrZr .W64)
    (n m : RegOrZr .W32) (a : RegOrZr .W64) :
    (Cls.instr_smsubl.run ⟨32, dp3Word 1 1 (zrField m) 1 (zrField a) (zrField n) (zrField d)⟩).run σ =
      .ok ((), wrPost σ (zrField d).toNat ((BitVec.ofInt 64
        ((s.regs.getRegOrZr a).toInt - (s.regs.getRegOrZr n).toInt * (s.regs.getRegOrZr m).toInt)).setWidth 64)) := by
  dp3_64_prelude instr_smsubl (fld3 1 1 (zrField m) 1 (zrField a) (zrField n) (zrField d))
  simp only [bind_run, X64_run σ s pc hrel, X32_run σ s pc hrel, Outcome.ok_bind', sint64, sint32, pure_run,
    islice_64_0]
  exact Xw64_run σ d _

theorem umaddl_cls (σ : St) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) (d : RegOrZr .W64)
    (n m : RegOrZr .W32) (a : RegOrZr .W64) :
    (Cls.instr_umaddl.run ⟨32, dp3Word 1 5 (zrField m) 0 (zrField a) (zrField n) (zrField d)⟩).run σ =
      .ok ((), wrPost σ (zrField d).toNat ((BitVec.ofInt 64
        (((s.regs.getRegOrZr n).toNat : Int) * ((s.regs.getRegOrZr m).toNat : Int) +
          ((s.regs.getRegOrZr a).toNat : Int))).setWidth 64)) := by
  dp3_64_prelude instr_umaddl (fld3 1 5 (zrField m) 0 (zrField a) (zrField n) (zrField d))
  simp only [bind_run, X64_run σ s pc hrel, X32_run σ s pc hrel, Outcome.ok_bind', uint_eq, pure_run,
    islice_64_0]
  rw [Int.add_comm ((BitVec.toNat _ : Nat) : Int)]
  exact Xw64_run σ d _

theorem umsubl_cls (σ : St) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) (d : RegOrZr .W64)
    (n m : RegOrZr .W32) (a : RegOrZr .W64) :
    (Cls.instr_umsubl.run ⟨32, dp3Word 1 5 (zrField m) 1 (zrField a) (zrField n) (zrField d)⟩).run σ =
      .ok ((), wrPost σ (zrField d).toNat ((BitVec.ofInt 64
        (((s.regs.getRegOrZr a).toNat : Int) -
          ((s.regs.getRegOrZr n).toNat : Int) * ((s.regs.getRegOrZr m).toNat : Int))).setWidth 64)) := by
  dp3_64_prelude instr_umsubl (fld3 1 5 (zrField m) 1 (zrField a) (zrField n) (zrField d))
  simp only [bind_run, X64_run σ s pc hrel, X32_run σ s pc hrel, Outcome.ok_bind', uint_eq, pure_run,
    islice_64_0]
  exact Xw64_run σ d _

/-! ### Division -/

theorem udiv_cls (σ : St) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) {w : RegWidth}
    (d n m : RegOrZr w) :
    (Cls.instr_udiv.run ⟨32, dp2Word (sfBit w) (zrField m) 2 (zrField n) (zrField d)⟩).run σ =
      .ok ((), wrPost σ (zrField d).toNat
        ((if s.regs.getRegOrZr m == 0 then (0 : BitVec w.bits)
          else s.regs.getRegOrZr n / s.regs.getRegOrZr m).setWidth 64)) := by
  obtain ⟨f1, f2, f3, f4⟩ := fld2 (sfBit w) (zrField m) 2 (zrField n) (zrField d)
  have hds : ((32 : Int) * 2 ^ (sfBit w).toNat) = (w.bits : Int) := by cases w <;> decide
  have hs : (shl 32 ({ w := 1, v := sfBit w } : Bits).UInt : M Int) = pure (w.bits : Int) := by
    simp [shl, Bits.UInt, hds]
  simp only [Cls.run, instr_udiv, bind_run]
  simp only [Int.reduceSub, Int.reduceAdd]
  simp (disch := decide) only [slice_word]
  simp only [Int.reduceToNat, f1, f2, f3, f4, pure_run, Outcome.ok_bind']
  rw [uint_eq (zrField d), uint_eq (zrField n), uint_eq (zrField m), hs]
  simp only [pure_run, Outcome.ok_bind', bind_run, X_w_run σ s pc hrel, uint_eq]
  by_cases hm : s.regs.getRegOrZr m = 0
  · have h : (((s.regs.getRegOrZr m).toNat : Int) == 0) = true := by simp [hm]
    simp only [hm, beq_self_eq_true, ite_true] at h ⊢
    simp only [islice0, bind_run, pure_run, Outcome.ok_bind', show BitVec.ofInt w.bits 0 = 0 by simp]
    exact Xw_zr_run σ d _
  · have hp : 0 < (s.regs.getRegOrZr m).toNat := by
      have : (s.regs.getRegOrZr m).toNat ≠ 0 := fun h => hm (BitVec.eq_of_toNat_eq (by simpa using h))
      omega
    have h : (((s.regs.getRegOrZr m).toNat : Int) == 0) = false := by simp; omega
    have hm' : (s.regs.getRegOrZr m == 0) = false := by simpa using hm
    simp only [h, hm', Bool.false_eq_true, ite_false]
    simp only [divrm, show (0 : Int) < ((s.regs.getRegOrZr m).toNat : Int) by omega, ite_true, bind_run,
      pure_run, Outcome.ok_bind', islice0]
    rw [show ∀ a b : Int, a.ediv b = a / b from fun _ _ => rfl, udiv_eq]
    exact Xw_zr_run σ d _

theorem sdiv_cls (σ : St) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) {w : RegWidth}
    (d n m : RegOrZr w) :
    (Cls.instr_sdiv.run ⟨32, dp2Word (sfBit w) (zrField m) 3 (zrField n) (zrField d)⟩).run σ =
      .ok ((), wrPost σ (zrField d).toNat
        ((if s.regs.getRegOrZr m == 0 then (0 : BitVec w.bits)
          else (s.regs.getRegOrZr n).sdiv (s.regs.getRegOrZr m)).setWidth 64)) := by
  obtain ⟨f1, f2, f3, f4⟩ := fld2 (sfBit w) (zrField m) 3 (zrField n) (zrField d)
  have hds : ((32 : Int) * 2 ^ (sfBit w).toNat) = (w.bits : Int) := by cases w <;> decide
  have hs : (shl 32 ({ w := 1, v := sfBit w } : Bits).UInt : M Int) = pure (w.bits : Int) := by
    simp [shl, Bits.UInt, hds]
  simp only [Cls.run, instr_sdiv, bind_run]
  simp only [Int.reduceSub, Int.reduceAdd]
  simp (disch := decide) only [slice_word]
  simp only [Int.reduceToNat, f1, f2, f3, f4, pure_run, Outcome.ok_bind']
  rw [uint_eq (zrField d), uint_eq (zrField n), uint_eq (zrField m), hs]
  simp only [pure_run, Outcome.ok_bind', X_w_run σ s pc hrel, sint_w]
  by_cases hm : s.regs.getRegOrZr m = 0
  · have h : ((s.regs.getRegOrZr m).toInt == 0) = true := by simp [hm]
    have h2 : (s.regs.getRegOrZr m == 0) = true := by simp [hm]
    simp only [h, h2, ite_true]
    simp only [islice0, bind_run, pure_run, Outcome.ok_bind', show BitVec.ofInt w.bits 0 = 0 by simp]
    exact Xw_zr_run σ d _
  · have hb : (s.regs.getRegOrZr m).toInt ≠ 0 := fun h' =>
      hm (BitVec.eq_of_toInt_eq (by rw [h']; simp))
    have h : ((s.regs.getRegOrZr m).toInt == 0) = false := by simpa using hb
    have hm' : (s.regs.getRegOrZr m == 0) = false := by simpa using hm
    simp only [h, hm', Bool.false_eq_true, ite_false]
    have hpos : (0 : Int) < (if (s.regs.getRegOrZr m).toInt < 0 then -(s.regs.getRegOrZr m).toInt
        else (s.regs.getRegOrZr m).toInt) := by split <;> omega
    have key := sdiv_int (s.regs.getRegOrZr n).toInt (s.regs.getRegOrZr m).toInt
    rw [← sdiv_eq, ← key]
    by_cases hc : (decide ((s.regs.getRegOrZr n).toInt < 0) == decide ((s.regs.getRegOrZr m).toInt < 0)) = true
    · simp only [hc, ite_true, «Abs-1», bind_run, pure_run, Outcome.ok_bind', decide_eq_true_eq]
      simp only [divrm, hpos, ite_true, pure_run, Outcome.ok_bind', islice0, bind_run]
      exact Xw_zr_run σ d _
    · simp only [hc, Bool.false_eq_true, ite_false, «Abs-1», bind_run, pure_run, Outcome.ok_bind',
        decide_eq_true_eq]
      simp only [divrm, hpos, ite_true, pure_run, Outcome.ok_bind', islice0, bind_run]
      exact Xw_zr_run σ d _

/-! ## Agreement -/

theorem matches_of (i : Instr)
    (h : ∀ [Kraken.Labels] (p : Std.Rco Int64) e, e ∈ encode i (·.interp! p) → SoundForAnyPC i e p ∧ CompleteForAnyPC i e p) :
    MatchesASLAnyPC i :=
  ⟨fun _ p e he => (h p e he).1, fun _ _ p e he => (h p e he).2⟩

theorem madd_matches {w} (d n m a : RegOrZr w) : MatchesASLAnyPC ⟨w, .MADD d n m a⟩ :=
  matches_of _ fun p e he => by
    simp only [encode, List.mem_singleton] at he; subst he
    exact dp_matches_of d _ .instr_madd _ p
      (fun s => s.regs.getRegOrZr n * s.regs.getRegOrZr m + s.regs.getRegOrZr a)
      (matches_dp3 _ _ _ _ _ _ _ _ (.inl ⟨rfl, rfl, rfl⟩)) (fun s pc σ h => madd_cls σ s pc h d n m a)
      (fun _ _ => Iff.rfl)

theorem msub_matches {w} (d n m a : RegOrZr w) : MatchesASLAnyPC ⟨w, .MSUB d n m a⟩ :=
  matches_of _ fun p e he => by
    simp only [encode, List.mem_singleton] at he; subst he
    exact dp_matches_of d _ .instr_msub _ p
      (fun s => s.regs.getRegOrZr a - s.regs.getRegOrZr n * s.regs.getRegOrZr m)
      (matches_dp3 _ _ _ _ _ _ _ _ (.inr (.inl ⟨rfl, rfl, rfl⟩))) (fun s pc σ h => msub_cls σ s pc h d n m a)
      (fun _ _ => Iff.rfl)

theorem smaddl_matches (d : RegOrZr .W64) (n m : RegOrZr .W32) (a : RegOrZr .W64) :
    MatchesASLAnyPC ⟨.W64, .SMADDL d n m a⟩ :=
  matches_of _ fun p e he => by
    simp only [encode, List.mem_singleton] at he; subst he
    exact dp_matches_of d _ .instr_smaddl _ p
      (fun s => BitVec.ofInt 64
        ((s.regs.getRegOrZr n).toInt * (s.regs.getRegOrZr m).toInt + (s.regs.getRegOrZr a).toInt))
      (matches_dp3 _ _ _ _ _ _ _ _ (.inr (.inr (.inl ⟨rfl, rfl, rfl, rfl⟩))))
      (fun s pc σ h => smaddl_cls σ s pc h d n m a) (fun _ _ => Iff.rfl)

theorem smsubl_matches (d : RegOrZr .W64) (n m : RegOrZr .W32) (a : RegOrZr .W64) :
    MatchesASLAnyPC ⟨.W64, .SMSUBL d n m a⟩ :=
  matches_of _ fun p e he => by
    simp only [encode, List.mem_singleton] at he; subst he
    exact dp_matches_of d _ .instr_smsubl _ p
      (fun s => BitVec.ofInt 64
        ((s.regs.getRegOrZr a).toInt - (s.regs.getRegOrZr n).toInt * (s.regs.getRegOrZr m).toInt))
      (matches_dp3 _ _ _ _ _ _ _ _ (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl, rfl⟩)))))
      (fun s pc σ h => smsubl_cls σ s pc h d n m a) (fun _ _ => Iff.rfl)

theorem umaddl_matches (d : RegOrZr .W64) (n m : RegOrZr .W32) (a : RegOrZr .W64) :
    MatchesASLAnyPC ⟨.W64, .UMADDL d n m a⟩ :=
  matches_of _ fun p e he => by
    simp only [encode, List.mem_singleton] at he; subst he
    exact dp_matches_of d _ .instr_umaddl _ p
      (fun s => BitVec.ofInt 64
        (((s.regs.getRegOrZr n).toNat : Int) * ((s.regs.getRegOrZr m).toNat : Int) +
          ((s.regs.getRegOrZr a).toNat : Int)))
      (matches_dp3 _ _ _ _ _ _ _ _ (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl, rfl⟩))))))
      (fun s pc σ h => umaddl_cls σ s pc h d n m a) (fun _ _ => Iff.rfl)

theorem umsubl_matches (d : RegOrZr .W64) (n m : RegOrZr .W32) (a : RegOrZr .W64) :
    MatchesASLAnyPC ⟨.W64, .UMSUBL d n m a⟩ :=
  matches_of _ fun p e he => by
    simp only [encode, List.mem_singleton] at he; subst he
    exact dp_matches_of d _ .instr_umsubl _ p
      (fun s => BitVec.ofInt 64
        (((s.regs.getRegOrZr a).toNat : Int) -
          ((s.regs.getRegOrZr n).toNat : Int) * ((s.regs.getRegOrZr m).toNat : Int)))
      (matches_dp3 _ _ _ _ _ _ _ _ (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl, rfl⟩)))))))
      (fun s pc σ h => umsubl_cls σ s pc h d n m a) (fun _ _ => Iff.rfl)

theorem smulh_matches (d n m : RegOrZr .W64) : MatchesASLAnyPC ⟨.W64, .SMULH d n m⟩ :=
  matches_of _ fun p e he => by
    simp only [encode, List.mem_singleton] at he; subst he
    exact dp_matches_of d _ .instr_smulh _ p
      (fun s => (BitVec.ofInt 128 ((s.regs.getRegOrZr n).toInt * (s.regs.getRegOrZr m).toInt)).extractLsb' 64 64)
      (matches_dp3 _ _ _ _ _ _ _ _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl, rfl, rfl⟩))))))))
      (fun s pc σ h => smulh_cls σ s pc h d n m) (fun _ _ => Iff.rfl)

theorem umulh_matches (d n m : RegOrZr .W64) : MatchesASLAnyPC ⟨.W64, .UMULH d n m⟩ :=
  matches_of _ fun p e he => by
    simp only [encode, List.mem_singleton] at he; subst he
    exact dp_matches_of d _ .instr_umulh _ p
      (fun s => (BitVec.ofInt 128
        (((s.regs.getRegOrZr n).toNat : Int) * ((s.regs.getRegOrZr m).toNat : Int))).extractLsb' 64 64)
      (matches_dp3 _ _ _ _ _ _ _ _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl, rfl, rfl, rfl⟩))))))))
      (fun s pc σ h => umulh_cls σ s pc h d n m) (fun _ _ => Iff.rfl)

theorem udiv_matches {w} (d n m : RegOrZr w) : MatchesASLAnyPC ⟨w, .UDIV d n m⟩ :=
  matches_of _ fun p e he => by
    simp only [encode, List.mem_singleton] at he; subst he
    exact dp_matches_of d _ .instr_udiv _ p
      (fun s => if s.regs.getRegOrZr m == 0 then (0 : BitVec w.bits) else s.regs.getRegOrZr n / s.regs.getRegOrZr m)
      (matches_dp2 _ _ _ _ _ _ (.inl ⟨rfl, rfl⟩)) (fun s pc σ h => udiv_cls σ s pc h d n m)
      (fun _ _ => Iff.rfl)

theorem sdiv_matches {w} (d n m : RegOrZr w) : MatchesASLAnyPC ⟨w, .SDIV d n m⟩ :=
  matches_of _ fun p e he => by
    simp only [encode, List.mem_singleton] at he; subst he
    exact dp_matches_of d _ .instr_sdiv _ p
      (fun s => if s.regs.getRegOrZr m == 0 then (0 : BitVec w.bits)
        else (s.regs.getRegOrZr n).sdiv (s.regs.getRegOrZr m))
      (matches_dp2 _ _ _ _ _ _ (.inr ⟨rfl, rfl⟩)) (fun s pc σ h => sdiv_cls σ s pc h d n m)
      (fun _ _ => Iff.rfl)

end KrakenASL.Proofs.MulDiv
