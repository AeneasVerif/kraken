module

public import LeanQbe.T.Examples.Codecs.Spec
public import LeanQbe.T.Examples.Codecs.Program
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.WP
import LeanQbe.T.Examples.Codecs.ProofKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# Shared Verified RFC 3629 UTF-8 Hoehrmann DFA & SWAR ASCII Validator (`Codecs.ProofsUtf8`)

Single shared `FrameCalc` WP verification (`≤ std3`) of:
1. `utf8_step_body` (`utf8Step_wp`): branch-light 12-class 9-state Hoehrmann UTF-8 DFA transition,
   shared by `jsonModule` (`json_utf8_step`) and `utf8_range_body`.
2. `utf8_range_body` (`utf8Range_wp`): 16-byte + 8-byte SWAR ASCII fast-skip + Hoehrmann DFA
   subslice validator over `sliceRange bs off (off + len)`, shared by `cborModule`
   (`cbor_utf8_range`) and `codecsModule` (`utf8_validate_bytes`).
3. `utf8_validate_bytes_body` (`utf8ValidateBytes_wp`): zero-offset specialization over
   `bs.take len.toNat`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option framecalc.check true

namespace LeanQbe.T.Examples.Codecs

open LeanQbe.T
open scoped LeanQbe.T.FC

@[expose] public section

/-- Functional specification of `utf8_step(state, b)`: advances the 9-state Hoehrmann UTF-8 DFA on
    `state < 9` and byte value `b < 256` without mutating memory. -/
def utf8StepSpec : Spec [i64, i64] [i64] :=
  fun (st, b, ()) m Q _X =>
    st.toNat < 9 ∧ b.toNat < 256 ∧
    Q (BitVec.ofNat 64 (utf8DfaStep st.toNat (utf8ByteClass (UInt8.ofNat b.toNat))), ()) m

/-- Functional specification of `utf8_range(buf, off, len)`: returns `1#64` iff
    `sliceRange bs off.toNat (off.toNat + len.toNat)` is valid RFC 3629 UTF-8 (`validUtf8`),
    else `0#64`, without mutating memory. -/
def utf8RangeSpec : Spec [i64, i64, i64] [i64] :=
  fun (bufPtr, off, len, ()) mem Q _X =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      off.toNat + len.toNat ≤ bs.length ∧
      bs.length ≤ 2 ^ 64 ∧
      (bytes bufPtr bs ⋆ R) mem ∧
      Q (if validUtf8 (sliceRange bs off.toNat (off.toNat + len.toNat)) then 1#64 else 0#64, ()) mem

/-- Functional specification of `utf8_validate_bytes`: returns `1#64` iff `bs.take len.toNat`
    is valid RFC 3629 UTF-8 (`validUtf8`), else `0#64`, without mutating memory. -/
def utf8ValidateBytesSpec : Spec [i64, i64] [i64] :=
  fun (bufPtr, len, ()) mem Q _X =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      len.toNat ≤ bs.length ∧
      bs.length ≤ 2 ^ 64 ∧
      (bytes bufPtr bs ⋆ R) mem ∧
      Q (if validUtf8 (bs.take len.toNat) then 1#64 else 0#64, ()) mem

end

public section

private def swar80 : Nat → Nat
  | 0 => 0
  | n + 1 => 128 + 256 * swar80 n

private theorem nat_testBit_eq_div2_mod (n k : Nat) :
    n.testBit k = decide (n / 2 ^ k % 2 = 1) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]; exact Bool.eq_iff_iff.mpr (by simp)

private theorem nat_testBit_add_mul256_lt8 (b t : Nat) {k : Nat} (hk : k < 8) :
    (b + 256 * t).testBit k = b.testBit k := by
  have h8 : 256 = 2 ^ k * (2 * 2 ^ (7 - k)) := by
    rw [← Nat.pow_succ', ← Nat.pow_add, Nat.add_succ, Nat.add_sub_cancel' (Nat.le_of_lt_succ hk)]
  rw [nat_testBit_eq_div2_mod, nat_testBit_eq_div2_mod, h8, Nat.mul_assoc,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), Nat.mul_assoc, Nat.add_mul_mod_self_left]

private theorem nat_testBit_add_mul256_ge8 (b t : Nat) (hb : b < 256) (k : Nat) :
    (b + 256 * t).testBit (k + 8) = t.testBit k := by
  have hdiv : (b + 256 * t) / 2 ^ 8 = t := by
    rw [show (2 : Nat) ^ 8 = 256 from rfl, Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt hb, Nat.zero_add]
  rw [nat_testBit_eq_div2_mod, nat_testBit_eq_div2_mod, Nat.add_comm k 8, Nat.pow_add,
    ← Nat.div_div_eq_div_mul, hdiv]

private theorem u8_lt_128_of_testBit7_false {b : Nat} (hb : b < 256)
    (h7 : b.testBit 7 = false) : b < 0x80 := by
  rw [nat_testBit_eq_div2_mod, decide_eq_false_iff_not] at h7
  have hq0 : b / 128 = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ
    (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hb))
      (fun h => h7 (by rw [show (2 : Nat) ^ 7 = 128 from rfl, h]))))
  have hdm := Nat.div_add_mod b 128; rw [hq0, Nat.mul_zero, Nat.zero_add] at hdm
  exact hdm ▸ Nat.mod_lt b (by decide)

private theorem int_ofBytes_nonneg_lt (bs : List UInt8) :
    0 ≤ Int.ofBytes bs ∧ Int.ofBytes bs < (2 : Int) ^ (8 * bs.length) := by
  induction bs with
  | nil => simp [Int.ofBytes]
  | cons b tl ih =>
    simp only [Int.ofBytes, List.foldr_cons, List.length_cons] at ih ⊢
    rw [Nat.mul_add, Nat.mul_one, Int.pow_add, show (2 : Int) ^ 8 = 256 by decide]
    refine ⟨Int.add_nonneg (Int.mul_nonneg ih.1 (by decide)) (Int.natCast_nonneg _), ?_⟩
    have h2 : Int.ofBytes tl * 256 + (256 : Nat) = (Int.ofBytes tl + 1) * 256 := by
      rw [Int.add_mul, Int.one_mul]; rfl
    exact Int.lt_of_lt_of_le
      (h2 ▸ Int.add_lt_add_left (Int.ofNat_lt.mpr (UInt8.toNat_lt b)) (Int.ofBytes tl * 256))
      (Int.mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt ih.2) (by decide))

private theorem ofBytes_and_swar80_lt80 :
    ∀ (bs : List UInt8), bs.length ≤ 8 → (Int.ofBytes bs).toNat &&& swar80 bs.length = 0 →
      ∀ b ∈ bs, b.toNat < 0x80 := by
  intro bs; induction bs with
  | nil => simp
  | cons b tl ih =>
    intro hlen hand x hx
    have hnonneg : 0 ≤ Int.ofBytes tl := (int_ofBytes_nonneg_lt tl).1
    have htoNat : (Int.ofBytes (b :: tl)).toNat = b.toNat + 256 * (Int.ofBytes tl).toNat := by
      change (Int.ofBytes tl * 256 + (b.toNat : Int)).toNat = _
      rw [Int.toNat_add (Int.mul_nonneg hnonneg (by decide)) (Int.natCast_nonneg _),
        Int.toNat_mul hnonneg (by decide), Int.toNat_natCast, Nat.add_comm, Nat.mul_comm]; rfl
    rw [htoNat, show swar80 (b :: tl).length = 128 + 256 * swar80 tl.length from rfl] at hand
    have hb256 : b.toNat < 256 := UInt8.toNat_lt b
    have h7 : b.toNat.testBit 7 = false := by
      have ht := congrArg (fun z => z.testBit 7) hand
      rw [Nat.testBit_and, nat_testBit_add_mul256_lt8 _ _ (by decide),
        nat_testBit_add_mul256_lt8 128 (swar80 tl.length) (by decide),
        show (128 : Nat).testBit 7 = true by decide, Bool.and_true] at ht; simpa using ht
    have htlAnd : (Int.ofBytes tl).toNat &&& swar80 tl.length = 0 := by
      apply Nat.eq_of_testBit_eq; intro k
      have ht := congrArg (fun z => z.testBit (k + 8)) hand
      rw [Nat.testBit_and, nat_testBit_add_mul256_ge8 b.toNat (Int.ofBytes tl).toNat hb256 k,
        nat_testBit_add_mul256_ge8 128 (swar80 tl.length) (by decide) k] at ht
      simpa [Nat.testBit_zero] using ht
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact u8_lt_128_of_testBit7_false hb256 h7
    · exact ih (Nat.le_of_succ_le hlen) htlAnd x hmem

private theorem ofBytes_take8_and_swar_lt80 {bs : List UInt8} {pos : Nat}
    (hpos : pos + 8 ≤ bs.length)
    (hand : (BitVec.ofInt 64 (Int.ofBytes ((bs.drop pos).take 8)) &&&
      0x8080808080808080#64) = 0#64) : ∀ b ∈ (bs.drop pos).take 8, b.toNat < 0x80 := by
  have hlen : ((bs.drop pos).take 8).length = 8 :=
    List.length_take_of_le (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hpos)
  have hlhs := int_ofBytes_nonneg_lt ((bs.drop pos).take 8)
  have hbv : (BitVec.ofInt 64 (Int.ofBytes ((bs.drop pos).take 8))).toNat =
      (Int.ofBytes ((bs.drop pos).take 8)).toNat := by
    rw [BitVec.toNat_ofInt, show ((2 ^ 64 : Nat) : Int) = (2 : Int) ^ 64 from rfl,
      Int.emod_eq_of_lt hlhs.1 (by rw [hlen] at hlhs; exact hlhs.2)]
  have htn : (Int.ofBytes ((bs.drop pos).take 8)).toNat &&& swar80 8 = 0 := by
    have ht := congrArg BitVec.toNat hand
    rw [BitVec.toNat_and, hbv,
      show (0x8080808080808080#64 : BitVec 64).toNat = swar80 8 from rfl] at ht; exact ht
  exact ofBytes_and_swar80_lt80 _ (by rw [hlen]; exact Nat.le_refl _) (by rw [hlen]; exact htn)

private theorem bv64_or_and_eq_zero {a b m : BitVec 64} (h : ((a ||| b) &&& m) = 0#64) :
    (a &&& m) = 0#64 ∧ (b &&& m) = 0#64 := by
  have hk : ∀ i (hi : i < 64), ((a[i] || b[i]) && m[i]) = false := fun i hi => by
    have := congrArg (fun x : BitVec 64 => x[i]'hi) h
    rw [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_zero] at this; exact this
  refine ⟨BitVec.eq_of_getElem_eq fun i hi => ?_, BitVec.eq_of_getElem_eq fun i hi => ?_⟩
  · have hki := hk i hi; rw [BitVec.getElem_and, BitVec.getElem_zero]
    cases ha : a[i] <;> cases hm : m[i] <;> simp_all
  · have hki := hk i hi; rw [BitVec.getElem_and, BitVec.getElem_zero]
    cases hb : b[i] <;> cases hm : m[i] <;> simp_all

private theorem utf8DfaRun_range_ascii_extend8 {bs : List UInt8} {off len i : Nat}
    (hlen : off + len ≤ bs.length) (hi : i + 8 ≤ len)
    (hrun0 : utf8DfaRun 0 (sliceRange bs off (off + i)) = 0)
    (hand : (BitVec.ofInt 64 (Int.ofBytes ((bs.drop (off + i)).take 8)) &&&
      0x8080808080808080#64) = 0#64) : utf8DfaRun 0 (sliceRange bs off (off + (i + 8))) = 0 := by
  have hall := ofBytes_take8_and_swar_lt80
    (Nat.add_assoc off i 8 ▸ Nat.le_trans (Nat.add_le_add_left hi off) hlen) hand
  rw [sliceRange_split bs off (off + i) (off + (i + 8)) (Nat.le_add_right _ _)
      (Nat.add_le_add_left (Nat.le_add_right _ _) _), utf8DfaRun_append, hrun0,
    show sliceRange bs (off + i) (off + (i + 8)) = (bs.drop (off + i)).take 8 by
      unfold sliceRange; rw [← Nat.add_assoc, Nat.add_sub_cancel_left]]
  exact utf8DfaRun_ascii _ hall

private theorem utf8DfaRun_range_ascii_extend16 {bs : List UInt8} {off len i : Nat}
    (hlen : off + len ≤ bs.length) (hi : i + 16 ≤ len)
    (hrun0 : utf8DfaRun 0 (sliceRange bs off (off + i)) = 0)
    (hand : ((BitVec.ofInt 64 (Int.ofBytes ((bs.drop (off + i)).take 8)) |||
      BitVec.ofInt 64 (Int.ofBytes ((bs.drop (off + i + 8)).take 8))) &&&
      0x8080808080808080#64) = 0#64) : utf8DfaRun 0 (sliceRange bs off (off + (i + 16))) = 0 := by
  obtain ⟨h0, h1⟩ := bv64_or_and_eq_zero hand
  have hr8 := utf8DfaRun_range_ascii_extend8 hlen
    (Nat.le_trans (Nat.add_le_add_left (by decide : 8 ≤ 16) i) hi) hrun0 h0
  rw [show i + 16 = (i + 8) + 8 from (Nat.add_assoc i 8 8).symm]
  exact utf8DfaRun_range_ascii_extend8 hlen ((Nat.add_assoc i 8 8).symm ▸ hi) hr8
    ((Nat.add_assoc off i 8).symm ▸ h1)

private theorem utf8_range_false_of_state1 {bs : List UInt8} {off len i : Nat}
    (hi : i < len) (hlen : off + len ≤ bs.length) {st : Nat}
    (hinv : st = utf8DfaRun 0 (sliceRange bs off (off + i)))
    (h1 : utf8DfaStep st (utf8ByteClass
      (bs[off + i]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi off) hlen))) = 1) :
    validUtf8 (sliceRange bs off (off + len)) = false := by
  rw [← validUtf8Dfa_eq_validUtf8]
  have hnext : utf8DfaRun 0 (sliceRange bs off (off + (i + 1))) = 1 := by
    rw [sliceRange_succ bs off i (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi off) hlen),
      utf8DfaRun_append, ← hinv]; simp [utf8DfaRun, h1]
  dsimp only [validUtf8Dfa]
  rw [sliceRange_split bs off (off + (i + 1)) (off + len) (Nat.le_add_right _ _)
      (Nat.add_le_add_left hi off), utf8DfaRun_append, hnext, utf8DfaRun_state1]; decide

private theorem utf8_range_run_next {bs : List UInt8} {off len i : Nat}
    (hi : i < len) (hlen : off + len ≤ bs.length) {st : Nat}
    (hinv : st = utf8DfaRun 0 (sliceRange bs off (off + i))) :
    utf8DfaStep st (utf8ByteClass
      (bs[off + i]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi off) hlen))) =
      utf8DfaRun 0 (sliceRange bs off (off + (i + 1))) := by
  rw [sliceRange_succ bs off i (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi off) hlen),
    utf8DfaRun_append, ← hinv]; rfl

private theorem ule_bv_ne0_toNat {a b : BitVec 64}
    (h : BitVec.ofNat 64 (a.ule b).toNat ≠ 0#64) : a.toNat ≤ b.toNat := by
  cases hule : a.ule b with
  | false => simp [hule] at h
  | true => simpa [BitVec.ule, BitVec.le_def] using hule

private theorem swar_ule_bound {len i : BitVec 64} {k : Nat} (hiLe : i.toNat ≤ len.toNat)
    (hk : k < 2 ^ 64) (hne : BitVec.ofNat 64 ((BitVec.ofNat 64 k).ule (len - i)).toNat ≠ 0#64) :
    i.toNat + k ≤ len.toNat := by
  have hle := ule_bv_ne0_toNat hne
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hiLe),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk] at hle
  exact Nat.add_le_of_le_sub' hiLe hle

private theorem swar_step_var {len i : BitVec 64} {k : Nat} {kbv go nextGo : BitVec 64}
    (hkbv : kbv = BitVec.ofNat 64 k)
    (hgoNe : go ≠ 0#64) (hiB : i.toNat + k ≤ len.toNat) (hkPos : 0 < k) :
    len.toNat - (i + kbv).toNat + (if nextGo = 0#64 then 0 else 1) <
      len.toNat - i.toNat + (if go = 0#64 then 0 else 1) := by
  subst hkbv
  have hstep := ProofKit.bv64_stepK_of_le len.isLt hiB hkPos
  rw [ite_eq_right hgoNe]
  have hite : (if nextGo = 0#64 then 0 else 1) ≤ 1 := by split <;> decide
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hite _)
    (Nat.add_lt_add_right hstep.2.2.1 1)

private abbrev c0Utf8ByteClsExpr (ld64 : BitVec 64) : BitVec 64 :=
  (((13133678630146146304 : BitVec 64) >>>
      ((ld64 >>> (4 : BitVec 64) <<< (2 : BitVec 64)).toNat % 64) &&& (15 : BitVec 64)) +
    BitVec.ofNat 64 (ld64 >>> (1 : BitVec 64) == (96 : BitVec 64)).toNat * (7 : BitVec 64) -
    BitVec.ofNat 64 (ld64 == (224 : BitVec 64)).toNat +
    BitVec.ofNat 64 (ld64 == (237 : BitVec 64)).toNat -
    BitVec.ofNat 64 (ld64 == (240 : BitVec 64)).toNat * (3 : BitVec 64) -
    BitVec.ofNat 64 ((ld64 - (241 : BitVec 64)).ult (3 : BitVec 64)).toNat * (2 : BitVec 64) -
    BitVec.ofNat 64 (ld64 == (244 : BitVec 64)).toNat)

private abbrev c0Utf8StepExpr (st cls : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (st == (0 : BitVec 64)).toNat *
      ((26896482046224 : BitVec 64) >>> ((cls <<< (2 : BitVec 64)).toNat % 64) &&&
        (15 : BitVec 64)) +
    ((1 : BitVec 64) - BitVec.ofNat 64 (st == (0 : BitVec 64)).toNat) *
      ((1 : BitVec 64) ^^^
        BitVec.ofNat 64
          (((33148864 : BitVec 64) >>> ((st * (3 : BitVec 64)).toNat % 64) &&&
            ((1 : BitVec 64) <<< ((cls &&& (3 : BitVec 64)).toNat % 64)) >>> (1 : BitVec 64) *
              BitVec.ofNat 64 ((cls - (1 : BitVec 64)).ult (3 : BitVec 64)).toNat) !=
            (0 : BitVec 64)).toNat *
          ((13742776336 : BitVec 64) >>> ((st <<< (2 : BitVec 64)).toNat % 64) &&&
            (3 : BitVec 64) ^^^ (1 : BitVec 64)))

private theorem c0Utf8ByteClsExpr_fin (hi lo : Fin 16) :
    c0Utf8ByteClsExpr (BitVec.ofNat 64 (16 * hi.val + lo.val)) =
      BitVec.ofNat 64 (utf8ByteClass (UInt8.ofNat (16 * hi.val + lo.val))) := by
  decide +revert

private theorem c0Utf8StepExpr_fin (s : Fin 9) (c : Fin 12) :
    c0Utf8StepExpr (BitVec.ofNat 64 s.val) (BitVec.ofNat 64 c.val) =
      BitVec.ofNat 64 (utf8DfaStep s.val c.val) := by
  decide +revert

private theorem c0Utf8Step_u64_eq {st b : BitVec 64} (hstLt : st.toNat < 9) (hbLt : b.toNat < 256) :
    c0Utf8StepExpr st (c0Utf8ByteClsExpr b) =
      BitVec.ofNat 64 (utf8DfaStep st.toNat (utf8ByteClass (UInt8.ofNat b.toNat))) := by
  let hi : Fin 16 := ⟨b.toNat / 16, Nat.div_lt_of_lt_mul hbLt⟩
  let lo : Fin 16 := ⟨b.toNat % 16, Nat.mod_lt _ (by decide)⟩
  have hnat : 16 * hi.val + lo.val = b.toNat := Nat.div_add_mod b.toNat 16
  have hbEq : BitVec.ofNat 64 b.toNat = b :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt b.isLt])
  have hcls : c0Utf8ByteClsExpr b = BitVec.ofNat 64 (utf8ByteClass (UInt8.ofNat b.toNat)) := by
    have h1 := c0Utf8ByteClsExpr_fin hi lo
    rwa [hnat, hbEq] at h1
  have hstEq : st = BitVec.ofNat 64 st.toNat := BitVec.eq_of_toNat_eq (by simp)
  rw [hcls]
  exact (congrArg
      (fun s => c0Utf8StepExpr s (BitVec.ofNat 64 (utf8ByteClass (UInt8.ofNat b.toNat))))
      hstEq).trans
    (c0Utf8StepExpr_fin ⟨st.toNat, hstLt⟩
      ⟨utf8ByteClass (UInt8.ofNat b.toNat), utf8ByteClass_lt _⟩)

private theorem c0Utf8Step_eq_spec {bs : List UInt8} {pos : Nat} {st : BitVec 64} {ld : BitVec 8}
    (hstLt : st.toNat < 9) (hpos : pos < bs.length)
    (hld : ld = BitVec.ofInt 8 (Int.ofBytes ((bs.drop pos).take 1))) :
    c0Utf8StepExpr st (c0Utf8ByteClsExpr (BitVec.setWidth 64 ld)) =
      BitVec.ofNat 64 (utf8DfaStep st.toNat (utf8ByteClass (bs[pos]'hpos))) := by
  have hbo : (bs[pos]'hpos).toNat < 256 := UInt8.toNat_lt _
  have hb8 : (BitVec.setWidth 64 ld).toNat = (bs[pos]'hpos).toNat := by
    rw [hld, FC.ofInt_ofBytes_take1 bs pos hpos, BitVec.toNat_setWidth, UInt8.toNat_toBitVec,
      Nat.mod_eq_of_lt (Nat.lt_trans hbo (by decide))]
  have hu : UInt8.ofNat (BitVec.setWidth 64 ld).toNat = bs[pos]'hpos := by
    rw [hb8]; exact UInt8.ofNat_toNat
  rw [c0Utf8Step_u64_eq hstLt (by rw [hb8]; exact hbo), hu]

private theorem utf8_range_end_valid_decide {bs : List UInt8} {off : Nat} {len i st : BitVec 64}
    (hiEq : i.toNat = len.toNat)
    (hRunEq : st.toNat = utf8DfaRun 0 (sliceRange bs off (off + i.toNat))) :
    validUtf8 (sliceRange bs off (off + len.toNat)) = decide (st.toNat = 0) := by
  rw [hiEq] at hRunEq
  rw [← validUtf8Dfa_eq_validUtf8]
  dsimp only [validUtf8Dfa]
  rw [← hRunEq]
  exact Bool.eq_iff_iff.mpr (by simp)

/-- Shared WP proof for `utf8_step_body` (`≤ std3`). -/
theorem utf8Step_wp (Γ : Env) :
    ∀ xs m Q X, utf8StepSpec xs m Q X →
      Func.wp Γ utf8_step_body xs m Q X := by
  rintro ⟨st, b, ⟨⟩⟩ mem Q X ⟨hstLt, hbLt, hQ⟩
  sym =>
    fsteps
    tactic =>
      change Q (c0Utf8StepExpr st (c0Utf8ByteClsExpr b), ()) mem
      rwa [c0Utf8Step_u64_eq hstLt hbLt]

private theorem utf8_dfa_byte_facts {bs : List UInt8} {off len i2 st : BitVec 64}
    (hlenLe : off.toNat + len.toNat ≤ bs.length) (hbsFit : bs.length ≤ 2 ^ 64)
    (hstLt : st.toNat < 9) (hi2Lt : i2.toNat < len.toNat)
    (hRun2 : st.toNat = utf8DfaRun 0 (sliceRange bs off.toNat (off.toNat + i2.toNat))) :
    let ld := BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes ((bs.drop (off + i2).toNat).take 1)))
    let next := c0Utf8StepExpr st (c0Utf8ByteClsExpr ld)
    (off + i2).toNat < bs.length ∧
    (next = (1 : BitVec 64) →
      validUtf8 (sliceRange bs off.toNat (off.toNat + len.toNat)) = false) ∧
    (next ≠ (1 : BitVec 64) →
      next.toNat < 9 ∧ next.toNat ≠ 1 ∧ (i2 + (1 : BitVec 64)).toNat ≤ len.toNat ∧
      next.toNat =
        utf8DfaRun 0 (sliceRange bs off.toNat (off.toNat + (i2 + (1 : BitVec 64)).toNat)) ∧
      ∀ i : BitVec 64, i.toNat ≤ i2.toNat → i.toNat < (i2 + (1 : BitVec 64)).toNat) := by
  intro ld next
  have hi2Idx : off.toNat + i2.toNat < bs.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi2Lt off.toNat) hlenLe
  have hposEq : (off + i2).toNat = off.toNat + i2.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hi2Idx hbsFit)]
  have hOffLt : (off + i2).toNat < bs.length := hposEq ▸ hi2Idx
  have hstep := c0Utf8Step_eq_spec (bs := bs) (pos := (off + i2).toNat) (st := st) hstLt hOffLt rfl
  have hbe : bs[(off + i2).toNat]'hOffLt = bs[off.toNat + i2.toNat]'hi2Idx := by simp [hposEq]
  rw [hbe] at hstep
  have hstLt' := utf8DfaStep_lt hstLt (utf8ByteClass_lt (bs[off.toNat + i2.toNat]'hi2Idx))
  have hstMod : utf8DfaStep st.toNat (utf8ByteClass (bs[off.toNat + i2.toNat]'hi2Idx)) < 2 ^ 64 :=
    Nat.lt_trans hstLt' (by decide)
  have hstepNat : next.toNat =
      utf8DfaStep st.toNat (utf8ByteClass (bs[off.toNat + i2.toNat]'hi2Idx)) := by
    dsimp only [next, ld]; rw [hstep, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hstMod]
  obtain ⟨hi21, hi21Le, _, _⟩ := ProofKit.bv64_step1_bv hi2Lt
  have h1Eq : (1 : BitVec 64) = 1#64 := rfl
  refine ⟨hOffLt, fun h1 => ?_, fun hne1 => ?_⟩
  · have ht := congrArg BitVec.toNat h1
    rw [hstepNat, show ((1 : BitVec 64)).toNat = 1 from rfl] at ht
    exact utf8_range_false_of_state1 hi2Lt hlenLe hRun2 ht
  · rw [h1Eq]
    refine ⟨hstepNat ▸ hstLt', fun h1 => hne1 ?_, hi21Le, ?_,
      fun i hi => hi21 ▸ Nat.lt_succ_of_le hi⟩
    · rw [hstepNat] at h1; dsimp only [next, ld]; rw [hstep, h1]; rfl
    · rw [hstepNat, hi21, utf8_range_run_next hi2Lt hlenLe hRun2]

private theorem swar_adv_post {bs : List UInt8} {off len i j : BitVec 64} {k : Nat}
    (hkPos : 0 < k) (hkLt : k < 2 ^ 64) (hiLe : i.toNat ≤ j.toNat) (hjB : j.toNat + k ≤ len.toNat)
    (hRun : utf8DfaRun 0 (sliceRange bs off.toNat (off.toNat + (j.toNat + k))) = 0) :
    i.toNat ≤ (j + BitVec.ofNat 64 k).toNat ∧ (j + BitVec.ofNat 64 k).toNat ≤ len.toNat ∧
    (BitVec.ofNat 64 ((BitVec.ofNat 64 k).ule (len - (j + BitVec.ofNat 64 k))).toNat ≠ 0#64 →
      (j + BitVec.ofNat 64 k).toNat + k ≤ len.toNat) ∧
    utf8DfaRun 0 (sliceRange bs off.toNat (off.toNat + (j + BitVec.ofNat 64 k).toNat)) = 0 := by
  obtain ⟨hjk, hjkLe, _, _⟩ := ProofKit.bv64_stepK_of_le (k := k) len.isLt hjB hkPos
  exact ⟨hjk ▸ Nat.le_trans hiLe (Nat.le_add_right _ k), hjkLe,
    fun hne => swar_ule_bound hjkLe hkLt hne, hjk ▸ hRun⟩

private theorem utf8_swar16_facts {bs : List UInt8} {off len i1 : BitVec 64}
    (hlenLe : off.toNat + len.toNat ≤ bs.length) (hbsFit : bs.length ≤ 2 ^ 64)
    (h16B : i1.toNat + 16 ≤ len.toNat)
    (hRun16 : utf8DfaRun 0 (sliceRange bs off.toNat (off.toNat + i1.toNat)) = 0) :
    (off + i1).toNat + 8 ≤ bs.length ∧ (off + i1 + 8#64).toNat + 8 ≤ bs.length ∧
    (((BitVec.ofInt 64 (Int.ofBytes ((bs.drop (off + i1).toNat).take 8)) |||
        BitVec.ofInt 64 (Int.ofBytes ((bs.drop (off + i1 + 8#64).toNat).take 8))) &&&
        (0x8080808080808080 : BitVec 64)) = (0 : BitVec 64) →
      ∀ i : BitVec 64, i.toNat ≤ i1.toNat →
        i.toNat ≤ (i1 + (16 : BitVec 64)).toNat ∧ (i1 + (16 : BitVec 64)).toNat ≤ len.toNat ∧
        (BitVec.ofNat 64 (((16 : BitVec 64)).ule (len - (i1 + (16 : BitVec 64)))).toNat ≠ 0#64 →
          (i1 + (16 : BitVec 64)).toNat + 16 ≤ len.toNat) ∧
        utf8DfaRun 0 (sliceRange bs off.toNat
          (off.toNat + (i1 + (16 : BitVec 64)).toNat)) = 0) := by
  have h16Bs : off.toNat + i1.toNat + 16 ≤ bs.length :=
    Nat.add_assoc off.toNat i1.toNat 16 ▸ Nat.le_trans (Nat.add_le_add_left h16B off.toNat) hlenLe
  have h8Bs : off.toNat + i1.toNat + 8 ≤ bs.length :=
    Nat.le_trans (Nat.add_le_add_left (by decide : 8 ≤ 16) _) h16Bs
  have hOffI1 : (off + i1).toNat = off.toNat + i1.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le
      (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 8)) h8Bs) hbsFit)]
  have hOffI18 : (off + i1 + 8#64).toNat = off.toNat + i1.toNat + 8 := by
    rw [BitVec.toNat_add, hOffI1, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt
      (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 8))
        (Nat.add_assoc _ 8 8 ▸ h16Bs)) hbsFit)]
  refine ⟨hOffI1 ▸ h8Bs, hOffI18 ▸ (Nat.add_assoc _ 8 8 ▸ h16Bs), fun hhc i hi => ?_⟩
  rw [hOffI1, hOffI18] at hhc
  exact swar_adv_post (k := 16) (by decide) (by decide) hi h16B
    (utf8DfaRun_range_ascii_extend16 hlenLe h16B hRun16 hhc)

private theorem utf8_swar8_facts {bs : List UInt8} {off len i2 : BitVec 64}
    (hlenLe : off.toNat + len.toNat ≤ bs.length) (hbsFit : bs.length ≤ 2 ^ 64)
    (h8B : i2.toNat + 8 ≤ len.toNat)
    (hRun8 : utf8DfaRun 0 (sliceRange bs off.toNat (off.toNat + i2.toNat)) = 0) :
    (off + i2).toNat + 8 ≤ bs.length ∧
    ((BitVec.ofInt 64 (Int.ofBytes ((bs.drop (off + i2).toNat).take 8)) &&&
        (0x8080808080808080 : BitVec 64)) = (0 : BitVec 64) →
      ∀ i : BitVec 64, i.toNat ≤ i2.toNat →
        i.toNat ≤ (i2 + (8 : BitVec 64)).toNat ∧ (i2 + (8 : BitVec 64)).toNat ≤ len.toNat ∧
        (BitVec.ofNat 64 (((8 : BitVec 64)).ule (len - (i2 + (8 : BitVec 64)))).toNat ≠ 0#64 →
          (i2 + (8 : BitVec 64)).toNat + 8 ≤ len.toNat) ∧
        utf8DfaRun 0 (sliceRange bs off.toNat (off.toNat + (i2 + (8 : BitVec 64)).toNat)) = 0) := by
  have h8Bs : off.toNat + i2.toNat + 8 ≤ bs.length :=
    Nat.add_assoc off.toNat i2.toNat 8 ▸ Nat.le_trans (Nat.add_le_add_left h8B off.toNat) hlenLe
  have hOffI2 : (off + i2).toNat = off.toNat + i2.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le
      (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 8)) h8Bs) hbsFit)]
  refine ⟨hOffI2 ▸ h8Bs, fun hhc i hi => ?_⟩
  rw [hOffI2] at hhc
  exact swar_adv_post (k := 8) (by decide) (by decide) hi h8B
    (utf8DfaRun_range_ascii_extend8 hlenLe h8B hRun8 hhc)

/-- Shared WP proof for `utf8_range_body` (SWAR 16B/8B ASCII skip + Hoehrmann DFA, `≤ std3`). -/
theorem utf8Range_wp (Γ : Env) :
    ∀ xs m Q X, utf8RangeSpec xs m Q X → Func.wp Γ utf8_range_body xs m Q X := by
  rintro ⟨bufPtr, off, len, ⟨⟩⟩ mem Q X ⟨bs, R, hlenLe, hbsFit, hm, hQ⟩
  sym =>
    fsteps_nogrp
    tactic =>
      refine wp_loop_inv (ts := [i64, i64])
        (fun (st, i, ()) ml => ml = mem ∧ st.toNat < 9 ∧ st.toNat ≠ 1 ∧ i.toNat ≤ len.toNat ∧
          st.toNat = utf8DfaRun 0 (sliceRange bs off.toNat (off.toNat + i.toNat)))
        (fun (_, i, ()) _ => len.toNat - i.toNat) (fun _ _ => ?_) (fun _ (st, i, ()) ml hi ih => ?_)
      · sym => fsteps; tactic =>
          exact ⟨rfl, by decide, by decide, Nat.zero_le _,
            by simp [sliceRange_self_empty, utf8DfaRun]⟩
      · rcases hi with ⟨hmEq, hstLt, hstNe1, hiLe, hRunEq⟩
        subst ml
        sym =>
          fsteps_nogrp
          · tactic =>
              have hiLt : i.toNat < len.toNat := by assumption
              refine wp_join_group (ts := [i64])
                (fun (i2, ()) m2 => m2 = mem ∧ i.toNat ≤ i2.toNat ∧ i2.toNat ≤ len.toNat ∧
                  st.toNat = utf8DfaRun 0 (sliceRange bs off.toNat (off.toNat + i2.toNat)) ∧
                  (i.toNat < i2.toNat ∨ i2.toNat < len.toNat))
                (fun _ (i2, ()) m2 ⟨hm2, hi2Ge, hi2Le, hRun2, hProg⟩ => by
                  subst m2; simp only [Blocks.get]
                  refine wp_join_group (ts := [i64, i64])
                    (fun (st', i', ()) m' => m' = mem ∧ st'.toNat < 9 ∧ st'.toNat ≠ 1 ∧
                      i'.toNat ≤ len.toNat ∧
                      st'.toNat = utf8DfaRun 0 (sliceRange bs off.toNat (off.toNat + i'.toNat)) ∧
                      i.toNat < i'.toNat)
                    (fun _ (st', i', ()) m' ⟨hm', hsL, hsN, hiL', hR', hLt'⟩ => by
                      subst m'; simp only [Blocks.get, wp, vals]
                      exact ih (st', i', ()) mem
                        (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hLt' hiL') hLt')
                        ⟨rfl, hsL, hsN, hiL', hR'⟩)
                    (fun _ _ => by
                      have hdf := fun hlt : i2.toNat < len.toNat =>
                        utf8_dfa_byte_facts hlenLe hbsFit hstLt hlt hRun2
                      have hOffI2Lt : i2.toNat < len.toNat → (off + i2).toNat < bs.length :=
                        fun hlt => (hdf hlt).1
                      sym =>
                        fsteps_nogrp
                        · tactic => rw [(hdf (by assumption)).2.1 hc] at hQ; exact hQ
                        · tactic =>
                            obtain ⟨h1, h2, h3, h4, h5⟩ := (hdf (by assumption)).2.2 hc
                            exact ⟨rfl, h1, h2, h3, h4, h5 i hi2Ge⟩
                        · tactic => exact ⟨rfl, hstLt, hstNe1, hi2Le, hRun2,
                            hProg.resolve_right hc⟩))
                (fun _ _ => by
                  sym =>
                    fsteps_nogrp
                    · tactic =>
                        have hst0 : st = 0#64 := by assumption
                        rw [hst0] at hRunEq
                        refine wp_loop_inv (ts := [i64, i64])
                          (fun (i1, go16, ()) ml1 => ml1 = mem ∧ i.toNat ≤ i1.toNat ∧
                            i1.toNat ≤ len.toNat ∧ (go16 ≠ 0#64 → i1.toNat + 16 ≤ len.toNat) ∧
                            utf8DfaRun 0 (sliceRange bs off.toNat (off.toNat + i1.toNat)) = 0)
                          (fun (i1, go16, ()) _ =>
                            len.toNat - i1.toNat + (if go16 = 0#64 then 0 else 1))
                          (fun _ _ => by
                            sym => fsteps; tactic =>
                              exact ⟨rfl, Nat.le_refl _, hiLe,
                                fun hne => swar_ule_bound (k := 16) hiLe (by decide) hne,
                                hRunEq.symm⟩)
                          (fun _ (i1, go16, ()) ml1 ⟨hm1Eq, hi1Ge, hi1Le, hgo16, hRun16⟩ _ => ?_)
                        subst ml1
                        sym =>
                          fsteps_nogrp
                          · tactic =>
                              have hgoNe : go16 ≠ 0#64 := hc
                              obtain ⟨hl0, hl1, hStep16⟩ :=
                                utf8_swar16_facts hlenLe hbsFit (hgo16 hgoNe) hRun16
                              clear hc
                              sym =>
                                fsteps
                                · tactic =>
                                    exact swar_step_var (k := 16) rfl hgoNe (hgo16 hgoNe)
                                      (by decide)
                                · tactic => exact ⟨rfl, hStep16 hc i hi1Ge⟩
                                · tactic => rw [ite_eq_right hgoNe]; simp
                                · tactic =>
                                    exact ⟨rfl, hi1Ge, hi1Le, fun h => False.elim (h rfl), hRun16⟩
                          · tactic =>
                              refine wp_loop_inv (ts := [i64, i64])
                                (fun (i2, go8, ()) ml2 => ml2 = mem ∧ i.toNat ≤ i2.toNat ∧
                                  i2.toNat ≤ len.toNat ∧ (go8 ≠ 0#64 → i2.toNat + 8 ≤ len.toNat) ∧
                                  utf8DfaRun 0 (sliceRange bs off.toNat (off.toNat + i2.toNat)) = 0)
                                (fun (i2, go8, ()) _ =>
                                  len.toNat - i2.toNat + (if go8 = 0#64 then 0 else 1))
                                (fun _ _ => by
                                  sym => fsteps; tactic =>
                                    exact ⟨rfl, hi1Ge, hi1Le,
                                      fun hne => swar_ule_bound (k := 8) hi1Le (by decide) hne,
                                      hRun16⟩)
                                (fun _ (i2, go8, ()) ml2 ⟨hm2Eq, hi2Ge, hi2Le, hgo8, hRun8⟩ _ => ?_)
                              subst ml2
                              sym =>
                                fsteps_nogrp
                                · tactic =>
                                    have hgo8Ne : go8 ≠ 0#64 := hc
                                    obtain ⟨hl0, hStep8⟩ :=
                                      utf8_swar8_facts hlenLe hbsFit (hgo8 hgo8Ne) hRun8
                                    clear hc
                                    sym =>
                                      fsteps
                                      · tactic =>
                                          exact swar_step_var (k := 8) rfl hgo8Ne (hgo8 hgo8Ne)
                                            (by decide)
                                      · tactic => exact ⟨rfl, hStep8 hc i hi2Ge⟩
                                      · tactic => rw [ite_eq_right hgo8Ne]; simp
                                      · tactic =>
                                          exact ⟨rfl, hi2Ge, hi2Le,
                                            fun h => False.elim (h rfl), hRun8⟩
                                · tactic =>
                                    exact ⟨rfl, hi2Ge, hi2Le,
                                      by rw [hst0, show (0#64 : BitVec 64).toNat = 0 from rfl,
                                        hRun8],
                                      if h : i.toNat < i2.toNat then Or.inl h
                                      else Or.inr (ProofKit.nat_eq_of_le_not_lt hi2Ge h ▸ hiLt)⟩
                    · tactic => exact ⟨rfl, Nat.le_refl _, hiLe, hRunEq, Or.inr hiLt⟩)
          · tactic =>
              have hv := utf8_range_end_valid_decide (len := len)
                (ProofKit.nat_eq_of_le_not_lt hiLe (by assumption)) hRunEq
              have hv1 : validUtf8 (sliceRange bs off.toNat (off.toNat + len.toNat)) = true := by
                rw [hv, (hc : st = 0#64)]; decide
              simpa [hv1, show (1 : BitVec 64) = 1#64 from rfl] using hQ
          · tactic =>
              have hv := utf8_range_end_valid_decide (len := len)
                (ProofKit.nat_eq_of_le_not_lt hiLe (by assumption)) hRunEq
              have hv0 : validUtf8 (sliceRange bs off.toNat (off.toNat + len.toNat)) = false := by
                rw [hv]; exact decide_eq_false fun h0 => hc (BitVec.eq_of_toNat_eq (by simp [h0]))
              simpa [hv0, show (0 : BitVec 64) = 0#64 from rfl] using hQ

/-- WP proof for `utf8_validate_bytes_body` derived directly from `utf8Range_wp` (`≤ std3`). -/
theorem utf8ValidateBytes_wp (Γ : Env) :
    ∀ xs m Q X, utf8ValidateBytesSpec xs m Q X →
      Func.wp Γ utf8_validate_bytes_body xs m Q X := by
  rintro ⟨bufPtr, len, ⟨⟩⟩ mem Q X ⟨bs, R, hlenLe, hbsFit, hm, hQ⟩
  exact utf8Range_wp Γ (bufPtr, 0#64, len, ()) mem Q X
    ⟨bs, R, by simpa using hlenLe, hbsFit, hm, by simpa [sliceRange] using hQ⟩

end

end LeanQbe.T.Examples.Codecs
