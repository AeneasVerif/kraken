module

public import KrakenASL.Statement

/-! # `decode_unique`: the encoder's words decode to the encoder's class -/

@[expose] public section

namespace KrakenASL

open Spec

/-- The bits of an `ADD (immediate)` word that its fields do not set. -/
theorem addImmWord_fixed (sf sh : BitVec 1) (imm12 : BitVec 12) (rn rd : BitVec 5) :
    addImmWord sf sh imm12 rn rd &&& 0x7f800000#32 = 0x11000000#32 := by
  ext i hi
  simp only [addImmWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

/-- An encoding that fixes a bit, among those of `k`, differently from `c` matches no word that
agrees with `c` on `k`. -/
theorem not_matches_of_fixed {w k c : BitVec 32} (hw : w &&& k = c) (enc : Encoding)
    (h : enc.mask &&& k &&& (enc.value ^^^ c) ≠ 0) : enc.matches w = false := by
  unfold Encoding.matches
  apply Bool.eq_false_iff.mpr
  intro hm
  apply h
  have hm : w &&& enc.mask = enc.value := by simpa using hm
  subst hw
  rw [← hm]
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_xor]
  cases w[i] <;> cases enc.mask[i] <;> cases k[i] <;> simp

/-- Every encoding in the XML that can match an `ADD (immediate)` word is one of `ADD (immediate)`'s. -/
theorem addImm_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7f800000#32 &&& (enc.value ^^^ 0x11000000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_add_addsub_imm).map (·.name)) = true := by
  decide +kernel

theorem decode_unique : DecodeUnique := by
  intro i val e he enc henc hm
  unfold encode at he
  split at he
  · simp only at he
    split at he
    · simp only [List.mem_singleton] at he
      subst he
      have h := List.all_eq_true.mp addImm_encodings_ok enc henc
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
      rcases h with h | h
      · rw [not_matches_of_fixed (addImmWord_fixed ..) enc h] at hm
        exact absurd hm (by decide)
      · exact h
    · simp at he
  · simp at he

/-- Every class the encoder emits is listed in `encoderClasses` (and so, by `prepare.py`'s check, in
`roots.txt`). -/
theorem encode_classes : ∀ i val e, e ∈ encode i val → e.cls.name ∈ encoderClasses := by
  intro i val e he
  unfold encode at he
  split at he
  · simp only at he
    split at he
    · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
    · simp at he
  · simp at he

end KrakenASL
