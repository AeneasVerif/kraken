module

public import KrakenASL.Statement

/-! # `decode_covered`: the encoder's words decode to the encoder's classes

`decode_unique_of_ne_nop`: for every instruction but `NOP`, every encoding in the XML whose fixed
bits the word has is one of the encoding's class's (the fixed bits alone, without Arm's exclusions:
those matter only for `NOP`). `decode_covered`, the headline, follows: for those instructions from
the above, as a match has the fixed bits; for `NOP`, by evaluation over `Encoding.all`, where the
generic `HINT` matches too (also an encoding of `NOP`), and the extended hint `HINTE` is ruled out by
its exclusion. -/

@[expose] public section

open Kraken.AArch64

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

/-- A match has the encoding's fixed bits. -/
theorem fixed_of_matches {enc : Encoding} {w : BitVec 32} (h : enc.matches w = true) :
    w &&& enc.mask = enc.value := by
  unfold Encoding.matches at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

/-- An encoding that fixes a bit, among those of `k`, differently from `c` fixes it differently in
every word that agrees with `c` on `k`. -/
theorem not_fixed_of {w k c : BitVec 32} (hw : w &&& k = c) (enc : Encoding)
    (h : enc.mask &&& k &&& (enc.value ^^^ c) ≠ 0) : w &&& enc.mask ≠ enc.value := by
  intro hm
  apply h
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

theorem addsImm_fixed (sf sh : BitVec 1) (imm12 : BitVec 12) (rn rd : BitVec 5) :
    addSubImmWord sf 0 1 sh imm12 rn rd &&& 0x7f800000#32 = 0x31000000#32 := by
  ext i hi
  simp only [addSubImmWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem instr_adds_addsub_imm_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7f800000#32 &&& (enc.value ^^^ 0x31000000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_adds_addsub_imm).map (·.name)) = true := by
  decide +kernel

theorem subImm_fixed (sf sh : BitVec 1) (imm12 : BitVec 12) (rn rd : BitVec 5) :
    addSubImmWord sf 1 0 sh imm12 rn rd &&& 0x7f800000#32 = 0x51000000#32 := by
  ext i hi
  simp only [addSubImmWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem instr_sub_addsub_imm_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7f800000#32 &&& (enc.value ^^^ 0x51000000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_sub_addsub_imm).map (·.name)) = true := by
  decide +kernel

theorem subsImm_fixed (sf sh : BitVec 1) (imm12 : BitVec 12) (rn rd : BitVec 5) :
    addSubImmWord sf 1 1 sh imm12 rn rd &&& 0x7f800000#32 = 0x71000000#32 := by
  ext i hi
  simp only [addSubImmWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem instr_subs_addsub_imm_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7f800000#32 &&& (enc.value ^^^ 0x71000000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_subs_addsub_imm).map (·.name)) = true := by
  decide +kernel

theorem addExt_fixed (sf : BitVec 1) (rm : BitVec 5) (option imm3 : BitVec 3) (rn rd : BitVec 5) :
    addSubExtWord sf 0 0 rm option imm3 rn rd &&& 0x7fe00000#32 = 0x0b200000#32 := by
  ext i hi
  simp only [addSubExtWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem instr_add_addsub_ext_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7fe00000#32 &&& (enc.value ^^^ 0x0b200000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_add_addsub_ext).map (·.name)) = true := by
  decide +kernel

theorem addsExt_fixed (sf : BitVec 1) (rm : BitVec 5) (option imm3 : BitVec 3) (rn rd : BitVec 5) :
    addSubExtWord sf 0 1 rm option imm3 rn rd &&& 0x7fe00000#32 = 0x2b200000#32 := by
  ext i hi
  simp only [addSubExtWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem instr_adds_addsub_ext_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7fe00000#32 &&& (enc.value ^^^ 0x2b200000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_adds_addsub_ext).map (·.name)) = true := by
  decide +kernel

theorem subExt_fixed (sf : BitVec 1) (rm : BitVec 5) (option imm3 : BitVec 3) (rn rd : BitVec 5) :
    addSubExtWord sf 1 0 rm option imm3 rn rd &&& 0x7fe00000#32 = 0x4b200000#32 := by
  ext i hi
  simp only [addSubExtWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem instr_sub_addsub_ext_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7fe00000#32 &&& (enc.value ^^^ 0x4b200000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_sub_addsub_ext).map (·.name)) = true := by
  decide +kernel

theorem subsExt_fixed (sf : BitVec 1) (rm : BitVec 5) (option imm3 : BitVec 3) (rn rd : BitVec 5) :
    addSubExtWord sf 1 1 rm option imm3 rn rd &&& 0x7fe00000#32 = 0x6b200000#32 := by
  ext i hi
  simp only [addSubExtWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem instr_subs_addsub_ext_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7fe00000#32 &&& (enc.value ^^^ 0x6b200000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_subs_addsub_ext).map (·.name)) = true := by
  decide +kernel

theorem addSubExtEnc_mem {w : RegWidth} {cls : Cls} {op s : BitVec 1} {rd rn : BitVec 5} {er : ExtRegExpr}
    {e : Enc} (he : e ∈ addSubExtEnc w cls op s rd rn er) :
    ∃ rm option imm3, e = ⟨cls, addSubExtWord (sfBit w) op s rm option imm3 rn rd⟩ := by
  unfold addSubExtEnc at he
  split at he
  · exact ⟨_, _, _, List.mem_singleton.mp he⟩
  · simp at he

theorem bUncond_fixed (imm26 : BitVec 26) :
    bImmWord 0 imm26 &&& 0xfc000000#32 = 0x14000000#32 := by
  ext i hi
  simp only [bImmWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem bl_fixed (imm26 : BitVec 26) :
    bImmWord 1 imm26 &&& 0xfc000000#32 = 0x94000000#32 := by
  ext i hi
  simp only [bImmWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem bCond_fixed (imm19 : BitVec 19) (cond : BitVec 4) :
    bCondWord imm19 cond &&& 0xff000010#32 = 0x54000000#32 := by
  ext i hi
  simp only [bCondWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem cbz_fixed (sf : BitVec 1) (imm19 : BitVec 19) (rt : BitVec 5) :
    cbWord sf 0 imm19 rt &&& 0x7f000000#32 = 0x34000000#32 := by
  ext i hi
  simp only [cbWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem cbnz_fixed (sf : BitVec 1) (imm19 : BitVec 19) (rt : BitVec 5) :
    cbWord sf 1 imm19 rt &&& 0x7f000000#32 = 0x35000000#32 := by
  ext i hi
  simp only [cbWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem tbz_fixed (b5 : BitVec 1) (b40 : BitVec 5) (imm14 : BitVec 14) (rt : BitVec 5) :
    tbWord b5 0 b40 imm14 rt &&& 0x7f000000#32 = 0x36000000#32 := by
  ext i hi
  simp only [tbWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem tbnz_fixed (b5 : BitVec 1) (b40 : BitVec 5) (imm14 : BitVec 14) (rt : BitVec 5) :
    tbWord b5 1 b40 imm14 rt &&& 0x7f000000#32 = 0x37000000#32 := by
  ext i hi
  simp only [tbWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem br_fixed (rn : BitVec 5) :
    brRegWord 0 rn &&& 0xfffffc1f#32 = 0xd61f0000#32 := by
  ext i hi
  simp only [brRegWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem blr_fixed (rn : BitVec 5) :
    brRegWord 1 rn &&& 0xfffffc1f#32 = 0xd63f0000#32 := by
  ext i hi
  simp only [brRegWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem ret_fixed (rn : BitVec 5) :
    brRegWord 2 rn &&& 0xfffffc1f#32 = 0xd65f0000#32 := by
  ext i hi
  simp only [brRegWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem instr_b_uncond_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0xfc000000#32 &&& (enc.value ^^^ 0x14000000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_b_uncond).map (·.name)) = true := by
  decide +kernel

theorem instr_bl_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0xfc000000#32 &&& (enc.value ^^^ 0x94000000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_bl).map (·.name)) = true := by
  decide +kernel

theorem instr_b_cond_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0xff000010#32 &&& (enc.value ^^^ 0x54000000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_b_cond).map (·.name)) = true := by
  decide +kernel

theorem instr_cbz_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7f000000#32 &&& (enc.value ^^^ 0x34000000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_cbz).map (·.name)) = true := by
  decide +kernel

theorem instr_cbnz_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7f000000#32 &&& (enc.value ^^^ 0x35000000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_cbnz).map (·.name)) = true := by
  decide +kernel

theorem instr_tbz_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7f000000#32 &&& (enc.value ^^^ 0x36000000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_tbz).map (·.name)) = true := by
  decide +kernel

theorem instr_tbnz_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7f000000#32 &&& (enc.value ^^^ 0x37000000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_tbnz).map (·.name)) = true := by
  decide +kernel

theorem instr_br_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0xfffffc1f#32 &&& (enc.value ^^^ 0xd61f0000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_br).map (·.name)) = true := by
  decide +kernel

theorem instr_blr_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0xfffffc1f#32 &&& (enc.value ^^^ 0xd63f0000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_blr).map (·.name)) = true := by
  decide +kernel

theorem instr_ret_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0xfffffc1f#32 &&& (enc.value ^^^ 0xd65f0000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_ret).map (·.name)) = true := by
  decide +kernel

theorem movz_fixed (sf : BitVec 1) (hw : BitVec 2) (imm16 : BitVec 16) (rd : BitVec 5) :
    movWideWord sf 2 hw imm16 rd &&& 0x7f800000#32 = 0x52800000#32 := by
  ext i hi
  simp only [movWideWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem movn_fixed (sf : BitVec 1) (hw : BitVec 2) (imm16 : BitVec 16) (rd : BitVec 5) :
    movWideWord sf 0 hw imm16 rd &&& 0x7f800000#32 = 0x12800000#32 := by
  ext i hi
  simp only [movWideWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem movk_fixed (sf : BitVec 1) (hw : BitVec 2) (imm16 : BitVec 16) (rd : BitVec 5) :
    movWideWord sf 3 hw imm16 rd &&& 0x7f800000#32 = 0x72800000#32 := by
  ext i hi
  simp only [movWideWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem instr_movz_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7f800000#32 &&& (enc.value ^^^ 0x52800000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_movz).map (·.name)) = true := by
  decide +kernel

theorem instr_movn_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7f800000#32 &&& (enc.value ^^^ 0x12800000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_movn).map (·.name)) = true := by
  decide +kernel

theorem instr_movk_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7f800000#32 &&& (enc.value ^^^ 0x72800000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_movk).map (·.name)) = true := by
  decide +kernel

theorem adr_fixed (imm21 : BitVec 21) (rd : BitVec 5) :
    adrWord 0 imm21 rd &&& 0x9f000000#32 = 0x10000000#32 := by
  ext i hi
  simp only [adrWord, BitVec.getElem_and, BitVec.getElem_append, BitVec.getElem_extractLsb']
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem adrp_fixed (imm21 : BitVec 21) (rd : BitVec 5) :
    adrWord 1 imm21 rd &&& 0x9f000000#32 = 0x90000000#32 := by
  ext i hi
  simp only [adrWord, BitVec.getElem_and, BitVec.getElem_append, BitVec.getElem_extractLsb']
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem instr_adr_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x9f000000#32 &&& (enc.value ^^^ 0x10000000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_adr).map (·.name)) = true := by
  decide +kernel

theorem instr_adrp_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x9f000000#32 &&& (enc.value ^^^ 0x90000000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_adrp).map (·.name)) = true := by
  decide +kernel

theorem andImm_fixed (sf n : BitVec 1) (immr imms : BitVec 6) (rn rd : BitVec 5) :
    logImmWord sf 0 n immr imms rn rd &&& 0x7f800000#32 = 0x12000000#32 := by
  ext i hi
  simp only [logImmWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem orrImm_fixed (sf n : BitVec 1) (immr imms : BitVec 6) (rn rd : BitVec 5) :
    logImmWord sf 1 n immr imms rn rd &&& 0x7f800000#32 = 0x32000000#32 := by
  ext i hi
  simp only [logImmWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem eorImm_fixed (sf n : BitVec 1) (immr imms : BitVec 6) (rn rd : BitVec 5) :
    logImmWord sf 2 n immr imms rn rd &&& 0x7f800000#32 = 0x52000000#32 := by
  ext i hi
  simp only [logImmWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem andsImm_fixed (sf n : BitVec 1) (immr imms : BitVec 6) (rn rd : BitVec 5) :
    logImmWord sf 3 n immr imms rn rd &&& 0x7f800000#32 = 0x72000000#32 := by
  ext i hi
  simp only [logImmWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem instr_and_log_imm_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7f800000#32 &&& (enc.value ^^^ 0x12000000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_and_log_imm).map (·.name)) = true := by
  decide +kernel

theorem instr_orr_log_imm_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7f800000#32 &&& (enc.value ^^^ 0x32000000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_orr_log_imm).map (·.name)) = true := by
  decide +kernel

theorem instr_eor_log_imm_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7f800000#32 &&& (enc.value ^^^ 0x52000000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_eor_log_imm).map (·.name)) = true := by
  decide +kernel

theorem instr_ands_log_imm_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7f800000#32 &&& (enc.value ^^^ 0x72000000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_ands_log_imm).map (·.name)) = true := by
  decide +kernel

/-- A logical (immediate) encoding is the class's word for some immediate fields. -/
theorem logImmEnc_mem {w : RegWidth} {cls : Cls} {opc : BitVec 2} {rd rn : BitVec 5} {c : Int64} {e : Enc}
    (he : e ∈ logImmEnc w cls opc rd rn c) :
    ∃ n immr imms, e = ⟨cls, logImmWord (sfBit w) opc n immr imms rn rd⟩ := by
  unfold logImmEnc at he
  split at he
  · exact ⟨_, _, _, List.mem_singleton.mp he⟩
  · simp at he

/-! Logical (shifted register): `opc`, `01010` and `N` are fixed. -/

theorem andShift_fixed (sf : BitVec 1) (sh : BitVec 2) (rm : BitVec 5) (imm6 : BitVec 6) (rn rd : BitVec 5) :
    logShiftWord sf 0 sh 0 rm imm6 rn rd &&& 0x7f200000#32 = 0x0a000000#32 := by
  ext i hi
  simp only [logShiftWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem bicShift_fixed (sf : BitVec 1) (sh : BitVec 2) (rm : BitVec 5) (imm6 : BitVec 6) (rn rd : BitVec 5) :
    logShiftWord sf 0 sh 1 rm imm6 rn rd &&& 0x7f200000#32 = 0x0a200000#32 := by
  ext i hi
  simp only [logShiftWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem orrShift_fixed (sf : BitVec 1) (sh : BitVec 2) (rm : BitVec 5) (imm6 : BitVec 6) (rn rd : BitVec 5) :
    logShiftWord sf 1 sh 0 rm imm6 rn rd &&& 0x7f200000#32 = 0x2a000000#32 := by
  ext i hi
  simp only [logShiftWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem ornShift_fixed (sf : BitVec 1) (sh : BitVec 2) (rm : BitVec 5) (imm6 : BitVec 6) (rn rd : BitVec 5) :
    logShiftWord sf 1 sh 1 rm imm6 rn rd &&& 0x7f200000#32 = 0x2a200000#32 := by
  ext i hi
  simp only [logShiftWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem eorShift_fixed (sf : BitVec 1) (sh : BitVec 2) (rm : BitVec 5) (imm6 : BitVec 6) (rn rd : BitVec 5) :
    logShiftWord sf 2 sh 0 rm imm6 rn rd &&& 0x7f200000#32 = 0x4a000000#32 := by
  ext i hi
  simp only [logShiftWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem eonShift_fixed (sf : BitVec 1) (sh : BitVec 2) (rm : BitVec 5) (imm6 : BitVec 6) (rn rd : BitVec 5) :
    logShiftWord sf 2 sh 1 rm imm6 rn rd &&& 0x7f200000#32 = 0x4a200000#32 := by
  ext i hi
  simp only [logShiftWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem andsShift_fixed (sf : BitVec 1) (sh : BitVec 2) (rm : BitVec 5) (imm6 : BitVec 6) (rn rd : BitVec 5) :
    logShiftWord sf 3 sh 0 rm imm6 rn rd &&& 0x7f200000#32 = 0x6a000000#32 := by
  ext i hi
  simp only [logShiftWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem bicsShift_fixed (sf : BitVec 1) (sh : BitVec 2) (rm : BitVec 5) (imm6 : BitVec 6) (rn rd : BitVec 5) :
    logShiftWord sf 3 sh 1 rm imm6 rn rd &&& 0x7f200000#32 = 0x6a200000#32 := by
  ext i hi
  simp only [logShiftWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem instr_and_log_shift_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7f200000#32 &&& (enc.value ^^^ 0x0a000000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_and_log_shift).map (·.name)) = true := by
  decide +kernel

theorem instr_bic_log_shift_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7f200000#32 &&& (enc.value ^^^ 0x0a200000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_bic_log_shift).map (·.name)) = true := by
  decide +kernel

theorem instr_orr_log_shift_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7f200000#32 &&& (enc.value ^^^ 0x2a000000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_orr_log_shift).map (·.name)) = true := by
  decide +kernel

theorem instr_orn_log_shift_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7f200000#32 &&& (enc.value ^^^ 0x2a200000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_orn_log_shift).map (·.name)) = true := by
  decide +kernel

theorem instr_eor_log_shift_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7f200000#32 &&& (enc.value ^^^ 0x4a000000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_eor_log_shift).map (·.name)) = true := by
  decide +kernel

theorem instr_eon_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7f200000#32 &&& (enc.value ^^^ 0x4a200000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_eon).map (·.name)) = true := by
  decide +kernel

theorem instr_ands_log_shift_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7f200000#32 &&& (enc.value ^^^ 0x6a000000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_ands_log_shift).map (·.name)) = true := by
  decide +kernel

theorem instr_bics_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7f200000#32 &&& (enc.value ^^^ 0x6a200000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_bics).map (·.name)) = true := by
  decide +kernel

/-- A logical (shifted register) encoding is the class's word for some fields. -/
theorem logShiftEnc_mem {w : RegWidth} {cls : Cls} {opc : BitVec 2} {nb : BitVec 1} {d n : RegOrZr w}
    {src2 : ShiftRegExpr w} {e : Enc} (he : e ∈ logShiftEnc cls opc nb d n src2) :
    ∃ sh rm imm6 rn rd, e = ⟨cls, logShiftWord (sfBit w) opc sh nb rm imm6 rn rd⟩ := by
  unfold logShiftEnc at he
  split at he
  · exact ⟨_, _, _, _, _, List.mem_singleton.mp he⟩
  · simp at he

/-- From a class's fixed bits and its table check: every encoding in the XML matching one of its
words is one of the class's. -/
theorem csel_fixed (sf : BitVec 1) (rm : BitVec 5) (cond : BitVec 4) (rn rd : BitVec 5) :
    csWord sf 0 0 rm cond rn rd &&& 0x7fe00c00#32 = 0x1a800000#32 := by
  ext i hi
  simp only [csWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem csinc_fixed (sf : BitVec 1) (rm : BitVec 5) (cond : BitVec 4) (rn rd : BitVec 5) :
    csWord sf 0 1 rm cond rn rd &&& 0x7fe00c00#32 = 0x1a800400#32 := by
  ext i hi
  simp only [csWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem csinv_fixed (sf : BitVec 1) (rm : BitVec 5) (cond : BitVec 4) (rn rd : BitVec 5) :
    csWord sf 1 0 rm cond rn rd &&& 0x7fe00c00#32 = 0x5a800000#32 := by
  ext i hi
  simp only [csWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem csneg_fixed (sf : BitVec 1) (rm : BitVec 5) (cond : BitVec 4) (rn rd : BitVec 5) :
    csWord sf 1 1 rm cond rn rd &&& 0x7fe00c00#32 = 0x5a800400#32 := by
  ext i hi
  simp only [csWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem instr_csel_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7fe00c00#32 &&& (enc.value ^^^ 0x1a800000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_csel).map (·.name)) = true := by
  decide +kernel

theorem instr_csinc_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7fe00c00#32 &&& (enc.value ^^^ 0x1a800400#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_csinc).map (·.name)) = true := by
  decide +kernel

theorem instr_csinv_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7fe00c00#32 &&& (enc.value ^^^ 0x5a800000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_csinv).map (·.name)) = true := by
  decide +kernel

theorem instr_csneg_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7fe00c00#32 &&& (enc.value ^^^ 0x5a800400#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_csneg).map (·.name)) = true := by
  decide +kernel

theorem adc_fixed (sf : BitVec 1) (rm rn rd : BitVec 5) :
    carryWord sf 0 0 rm rn rd &&& 0x7fe0fc00#32 = 0x1a000000#32 := by
  ext i hi
  simp only [carryWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem instr_adc_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7fe0fc00#32 &&& (enc.value ^^^ 0x1a000000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_adc).map (·.name)) = true := by
  decide +kernel

theorem adcs_fixed (sf : BitVec 1) (rm rn rd : BitVec 5) :
    carryWord sf 0 1 rm rn rd &&& 0x7fe0fc00#32 = 0x3a000000#32 := by
  ext i hi
  simp only [carryWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem instr_adcs_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7fe0fc00#32 &&& (enc.value ^^^ 0x3a000000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_adcs).map (·.name)) = true := by
  decide +kernel

theorem sbc_fixed (sf : BitVec 1) (rm rn rd : BitVec 5) :
    carryWord sf 1 0 rm rn rd &&& 0x7fe0fc00#32 = 0x5a000000#32 := by
  ext i hi
  simp only [carryWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem instr_sbc_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7fe0fc00#32 &&& (enc.value ^^^ 0x5a000000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_sbc).map (·.name)) = true := by
  decide +kernel

theorem sbcs_fixed (sf : BitVec 1) (rm rn rd : BitVec 5) :
    carryWord sf 1 1 rm rn rd &&& 0x7fe0fc00#32 = 0x7a000000#32 := by
  ext i hi
  simp only [carryWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem instr_sbcs_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7fe0fc00#32 &&& (enc.value ^^^ 0x7a000000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_sbcs).map (·.name)) = true := by
  decide +kernel

theorem ccmpReg_fixed (sf : BitVec 1) (rm : BitVec 5) (cond : BitVec 4) (rn : BitVec 5) (nzcv : BitVec 4) :
    ccWord sf 1 0 rm cond rn nzcv &&& 0x7fe00c10#32 = 0x7a400000#32 := by
  ext i hi
  simp only [ccWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem instr_ccmp_reg_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7fe00c10#32 &&& (enc.value ^^^ 0x7a400000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_ccmp_reg).map (·.name)) = true := by
  decide +kernel

theorem ccmpImm_fixed (sf : BitVec 1) (rm : BitVec 5) (cond : BitVec 4) (rn : BitVec 5) (nzcv : BitVec 4) :
    ccWord sf 1 1 rm cond rn nzcv &&& 0x7fe00c10#32 = 0x7a400800#32 := by
  ext i hi
  simp only [ccWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem instr_ccmp_imm_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7fe00c10#32 &&& (enc.value ^^^ 0x7a400800#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_ccmp_imm).map (·.name)) = true := by
  decide +kernel

theorem ccmnReg_fixed (sf : BitVec 1) (rm : BitVec 5) (cond : BitVec 4) (rn : BitVec 5) (nzcv : BitVec 4) :
    ccWord sf 0 0 rm cond rn nzcv &&& 0x7fe00c10#32 = 0x3a400000#32 := by
  ext i hi
  simp only [ccWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem instr_ccmn_reg_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7fe00c10#32 &&& (enc.value ^^^ 0x3a400000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_ccmn_reg).map (·.name)) = true := by
  decide +kernel

theorem ccmnImm_fixed (sf : BitVec 1) (rm : BitVec 5) (cond : BitVec 4) (rn : BitVec 5) (nzcv : BitVec 4) :
    ccWord sf 0 1 rm cond rn nzcv &&& 0x7fe00c10#32 = 0x3a400800#32 := by
  ext i hi
  simp only [ccWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem instr_ccmn_imm_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7fe00c10#32 &&& (enc.value ^^^ 0x3a400800#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_ccmn_imm).map (·.name)) = true := by
  decide +kernel

theorem sbfm_fixed (sf : BitVec 1) (immr imms : BitVec 6) (rn rd : BitVec 5) :
    bfmWord sf 0 immr imms rn rd &&& 0x7f800000#32 = 0x13000000#32 := by
  ext i hi
  simp only [bfmWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem bfm_fixed (sf : BitVec 1) (immr imms : BitVec 6) (rn rd : BitVec 5) :
    bfmWord sf 1 immr imms rn rd &&& 0x7f800000#32 = 0x33000000#32 := by
  ext i hi
  simp only [bfmWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem ubfm_fixed (sf : BitVec 1) (immr imms : BitVec 6) (rn rd : BitVec 5) :
    bfmWord sf 2 immr imms rn rd &&& 0x7f800000#32 = 0x53000000#32 := by
  ext i hi
  simp only [bfmWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem extr_fixed (sf : BitVec 1) (rm : BitVec 5) (imms : BitVec 6) (rn rd : BitVec 5) :
    extrWord sf rm imms rn rd &&& 0x7fa00000#32 = 0x13800000#32 := by
  ext i hi
  simp only [extrWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem instr_sbfm_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7f800000#32 &&& (enc.value ^^^ 0x13000000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_sbfm).map (·.name)) = true := by
  decide +kernel

theorem instr_bfm_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7f800000#32 &&& (enc.value ^^^ 0x33000000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_bfm).map (·.name)) = true := by
  decide +kernel

theorem instr_ubfm_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7f800000#32 &&& (enc.value ^^^ 0x53000000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_ubfm).map (·.name)) = true := by
  decide +kernel

theorem instr_extr_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7fa00000#32 &&& (enc.value ^^^ 0x13800000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_extr).map (·.name)) = true := by
  decide +kernel

/-- A bitfield move's encoding is the class's word for some fields. -/
theorem bfmEnc_mem' {w : RegWidth} {cls : Cls} {opc : BitVec 2} {rd rn : BitVec 5} {immr imms : Nat} {e : Enc}
    (he : e ∈ bfmEnc w cls opc rd rn immr imms) :
    e = ⟨cls, bfmWord (sfBit w) opc (BitVec.ofNat 6 immr) (BitVec.ofNat 6 imms) rn rd⟩ := by
  unfold bfmEnc at he
  split at he
  · exact List.mem_singleton.mp he
  · simp at he

theorem lslv_fixed (sf : BitVec 1) (rm rn rd : BitVec 5) :
    dp2Word sf rm 8 rn rd &&& 0x7fe0fc00#32 = 0x1ac02000#32 := by
  ext i hi
  simp only [dp2Word, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem instr_lslv_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7fe0fc00#32 &&& (enc.value ^^^ 0x1ac02000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_lslv).map (·.name)) = true := by
  decide +kernel

theorem lsrv_fixed (sf : BitVec 1) (rm rn rd : BitVec 5) :
    dp2Word sf rm 9 rn rd &&& 0x7fe0fc00#32 = 0x1ac02400#32 := by
  ext i hi
  simp only [dp2Word, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem instr_lsrv_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7fe0fc00#32 &&& (enc.value ^^^ 0x1ac02400#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_lsrv).map (·.name)) = true := by
  decide +kernel

theorem asrv_fixed (sf : BitVec 1) (rm rn rd : BitVec 5) :
    dp2Word sf rm 10 rn rd &&& 0x7fe0fc00#32 = 0x1ac02800#32 := by
  ext i hi
  simp only [dp2Word, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem instr_asrv_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7fe0fc00#32 &&& (enc.value ^^^ 0x1ac02800#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_asrv).map (·.name)) = true := by
  decide +kernel

theorem rorv_fixed (sf : BitVec 1) (rm rn rd : BitVec 5) :
    dp2Word sf rm 11 rn rd &&& 0x7fe0fc00#32 = 0x1ac02c00#32 := by
  ext i hi
  simp only [dp2Word, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem instr_rorv_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7fe0fc00#32 &&& (enc.value ^^^ 0x1ac02c00#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_rorv).map (·.name)) = true := by
  decide +kernel

theorem clz_fixed (sf : BitVec 1) (rn rd : BitVec 5) :
    dp1Word sf 4 rn rd &&& 0x7ffffc00#32 = 0x5ac01000#32 := by
  ext i hi
  simp only [dp1Word, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem instr_clz_int_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7ffffc00#32 &&& (enc.value ^^^ 0x5ac01000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_clz_int).map (·.name)) = true := by
  decide +kernel

theorem cls_fixed (sf : BitVec 1) (rn rd : BitVec 5) :
    dp1Word sf 5 rn rd &&& 0x7ffffc00#32 = 0x5ac01400#32 := by
  ext i hi
  simp only [dp1Word, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem instr_cls_int_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7ffffc00#32 &&& (enc.value ^^^ 0x5ac01400#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_cls_int).map (·.name)) = true := by
  decide +kernel

theorem rbit_fixed (sf : BitVec 1) (rn rd : BitVec 5) :
    dp1Word sf 0 rn rd &&& 0x7ffffc00#32 = 0x5ac00000#32 := by
  ext i hi
  simp only [dp1Word, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem instr_rbit_int_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7ffffc00#32 &&& (enc.value ^^^ 0x5ac00000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_rbit_int).map (·.name)) = true := by
  decide +kernel

theorem rev16_fixed (sf : BitVec 1) (rn rd : BitVec 5) :
    dp1Word sf 1 rn rd &&& 0x7ffffc00#32 = 0x5ac00400#32 := by
  ext i hi
  simp only [dp1Word, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem instr_rev16_int_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7ffffc00#32 &&& (enc.value ^^^ 0x5ac00400#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_rev16_int).map (·.name)) = true := by
  decide +kernel

theorem rev32_fixed (rn rd : BitVec 5) :
    dp1Word 1 2 rn rd &&& 0xfffffc00#32 = 0xdac00800#32 := by
  ext i hi
  simp only [dp1Word, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem instr_rev32_int_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0xfffffc00#32 &&& (enc.value ^^^ 0xdac00800#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_rev32_int).map (·.name)) = true := by
  decide +kernel

/-- The fixed bits of a `REV` word, which differ between the widths in `sf` and the opcode: `REV` at
32 bits shares its opcode with `REV32` (64 bits only), so `sf` is among the bits checked. -/
def revVal : RegWidth → BitVec 32
  | .W32 => 0x5ac00800#32
  | .W64 => 0xdac00c00#32

theorem rev_fixed (w : RegWidth) (rn rd : BitVec 5) :
    dp1Word (sfBit w) (revOpc w) rn rd &&& 0xfffffc00#32 = revVal w := by
  cases w <;>
  · ext i hi
    simp only [dp1Word, sfBit, revOpc, revVal, BitVec.getElem_and, BitVec.getElem_append]
    have : i < 32 := hi
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
      first | omega | simp

theorem instr_rev_encodings_ok (w : RegWidth) : Encoding.all.all (fun enc =>
    enc.mask &&& 0xfffffc00#32 &&& (enc.value ^^^ revVal w) != 0 ||
      enc.name ∈ (Cls.encodings .instr_rev).map (·.name)) = true := by
  cases w <;> decide +kernel

theorem addShift_fixed (sf : BitVec 1) (shift : BitVec 2) (rm : BitVec 5) (imm6 : BitVec 6) (rn rd : BitVec 5) :
    addSubShiftWord sf 0 0 shift rm imm6 rn rd &&& 0x7f200000#32 = 0x0b000000#32 := by
  ext i hi
  simp only [addSubShiftWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem addsShift_fixed (sf : BitVec 1) (shift : BitVec 2) (rm : BitVec 5) (imm6 : BitVec 6) (rn rd : BitVec 5) :
    addSubShiftWord sf 0 1 shift rm imm6 rn rd &&& 0x7f200000#32 = 0x2b000000#32 := by
  ext i hi
  simp only [addSubShiftWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem subShift_fixed (sf : BitVec 1) (shift : BitVec 2) (rm : BitVec 5) (imm6 : BitVec 6) (rn rd : BitVec 5) :
    addSubShiftWord sf 1 0 shift rm imm6 rn rd &&& 0x7f200000#32 = 0x4b000000#32 := by
  ext i hi
  simp only [addSubShiftWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem subsShift_fixed (sf : BitVec 1) (shift : BitVec 2) (rm : BitVec 5) (imm6 : BitVec 6) (rn rd : BitVec 5) :
    addSubShiftWord sf 1 1 shift rm imm6 rn rd &&& 0x7f200000#32 = 0x6b000000#32 := by
  ext i hi
  simp only [addSubShiftWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem instr_add_addsub_shift_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7f200000#32 &&& (enc.value ^^^ 0x0b000000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_add_addsub_shift).map (·.name)) = true := by
  decide +kernel

theorem instr_adds_addsub_shift_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7f200000#32 &&& (enc.value ^^^ 0x2b000000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_adds_addsub_shift).map (·.name)) = true := by
  decide +kernel

theorem instr_sub_addsub_shift_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7f200000#32 &&& (enc.value ^^^ 0x4b000000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_sub_addsub_shift).map (·.name)) = true := by
  decide +kernel

theorem instr_subs_addsub_shift_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7f200000#32 &&& (enc.value ^^^ 0x6b000000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_subs_addsub_shift).map (·.name)) = true := by
  decide +kernel

/-- An add/subtract (shifted register) encoding is the class's word for some shift fields. -/
theorem addSubShiftEnc_mem {w : RegWidth} {cls : Cls} {op s : BitVec 1} {dst src1 : RegOrZr w}
    {src2 : ShiftRegExpr w} {e : Enc} (he : e ∈ addSubShiftEnc cls op s dst src1 src2) :
    ∃ shift rm imm6, e = ⟨cls, addSubShiftWord (sfBit w) op s shift rm imm6 (zrField src1) (zrField dst)⟩ := by
  unfold addSubShiftEnc at he
  split at he
  · exact ⟨_, _, _, List.mem_singleton.mp he⟩
  · simp at he

/-- From a class's fixed bits and its table check: every encoding in the XML matching one of its
words is one of the class's. -/
theorem unique_of {w k c : BitVec 32} {cls : Cls} (hw : w &&& k = c)
    (ht : Encoding.all.all (fun enc => enc.mask &&& k &&& (enc.value ^^^ c) != 0 ||
      enc.name ∈ cls.encodings.map (·.name)) = true) :
    ∀ enc ∈ Encoding.all, w &&& enc.mask = enc.value → enc.name ∈ cls.encodings.map (·.name) := by
  intro enc henc hm
  have h := List.all_eq_true.mp ht enc henc
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  rcases h with h | h
  · exact absurd hm (not_fixed_of hw enc h)
  · exact h

/-! ### Loads and stores -/

/-- A load or store (unsigned offset) encoding is the class's word for some offset field. -/
theorem ldStUoffEnc_mem {mw : MemWidth} {cls : Cls} {opc : BitVec 2} {rt : BitVec 5}
    {base : RegOrSp .W64} {off : Int64} {e : Enc} (he : e ∈ ldStUoffEnc mw cls opc rt base off) :
    ∃ imm12, e = ⟨cls, ldStUoffWord mw.sizeField opc imm12 (regField base) rt⟩ := by
  unfold ldStUoffEnc at he
  split at he
  · exact ⟨_, List.mem_singleton.mp he⟩
  · simp at he

/-- The bits of a 32- or 64-bit load or store (unsigned offset) word its fields do not set: `opc`
and all of `size` but its low bit. -/
theorem ldStUoff_fixed (w : RegWidth) (opc : BitVec 2) (imm12 : BitVec 12) (rn rt : BitVec 5) :
    ldStUoffWord (w : MemWidth).sizeField opc imm12 rn rt &&& 0xbfc00000#32 =
      0xb9000000#32 ||| (opc.setWidth 32 <<< 22) := by
  cases w <;>
  · ext i hi
    simp only [ldStUoffWord, MemWidth.sizeField, BitVec.getElem_and, BitVec.getElem_append,
      BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth]
    have : i < 32 := hi
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
      first | omega | simp

theorem instr_ldr_imm_gen_iclass_unsigned_offset_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0xbfc00000#32 &&& (enc.value ^^^ (0xb9000000#32 ||| ((1 : BitVec 2).setWidth 32 <<< 22))) != 0 ||
      enc.name ∈ (Cls.encodings .instr_ldr_imm_gen_iclass_unsigned_offset).map (·.name)) = true := by
  decide +kernel

theorem instr_str_imm_gen_iclass_unsigned_offset_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0xbfc00000#32 &&& (enc.value ^^^ (0xb9000000#32 ||| ((0 : BitVec 2).setWidth 32 <<< 22))) != 0 ||
      enc.name ∈ (Cls.encodings .instr_str_imm_gen_iclass_unsigned_offset).map (·.name)) = true := by
  decide +kernel

/-- A load or store (pre- or post-indexed) encoding is the class's word for some offset field. -/
theorem ldStIdxEnc_mem {mw : MemWidth} {cls : Cls} {opc : BitVec 2} {rt : BitVec 5}
    {base : RegOrSp .W64} {pre : BitVec 1} {off : Int64} {e : Enc}
    (he : e ∈ ldStIdxEnc mw cls opc rt base pre off) :
    ∃ imm9, e = ⟨cls, ldStIdxWord mw.sizeField opc imm9 pre (regField base) rt⟩ := by
  unfold ldStIdxEnc at he
  split at he
  · exact ⟨_, List.mem_singleton.mp he⟩
  · simp at he

/-- An unscaled load or store encoding is the class's word for some offset field. -/
theorem ldStUrEnc_mem {cls : Cls} {size opc : BitVec 2} {rt : BitVec 5} {base : RegOrSp .W64}
    {off : Int64} {e : Enc} (he : e ∈ ldStUrEnc cls size opc rt base off) :
    ∃ imm9, e = ⟨cls, ldStUrWord size opc imm9 (regField base) rt⟩ := by
  unfold ldStUrEnc at he
  split at he
  · exact ⟨_, List.mem_singleton.mp he⟩
  · simp at he

/-- The bits of a 32- or 64-bit load or store (pre- or post-indexed) word its fields do not set. -/
theorem ldStIdx_fixed (w : RegWidth) (opc : BitVec 2) (imm9 : BitVec 9) (pre : BitVec 1) (rn rt : BitVec 5) :
    ldStIdxWord (w : MemWidth).sizeField opc imm9 pre rn rt &&& 0xbfe00c00#32 =
      0xb8000400#32 ||| (opc.setWidth 32 <<< 22) ||| (pre.setWidth 32 <<< 11) := by
  cases w <;>
  · ext i hi
    simp only [ldStIdxWord, MemWidth.sizeField, BitVec.getElem_and, BitVec.getElem_append,
      BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth]
    have : i < 32 := hi
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
      first | omega | simp

theorem instr_ldr_imm_gen_iclass_pre_index_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0xbfe00c00#32 &&& (enc.value ^^^ (0xb8000400#32 ||| ((1 : BitVec 2).setWidth 32 <<< 22) |||
      ((1 : BitVec 1).setWidth 32 <<< 11))) != 0 ||
      enc.name ∈ (Cls.encodings .instr_ldr_imm_gen_iclass_pre_index).map (·.name)) = true := by
  decide +kernel

theorem instr_ldr_imm_gen_iclass_post_index_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0xbfe00c00#32 &&& (enc.value ^^^ (0xb8000400#32 ||| ((1 : BitVec 2).setWidth 32 <<< 22) |||
      ((0 : BitVec 1).setWidth 32 <<< 11))) != 0 ||
      enc.name ∈ (Cls.encodings .instr_ldr_imm_gen_iclass_post_index).map (·.name)) = true := by
  decide +kernel

theorem instr_str_imm_gen_iclass_pre_index_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0xbfe00c00#32 &&& (enc.value ^^^ (0xb8000400#32 ||| ((0 : BitVec 2).setWidth 32 <<< 22) |||
      ((1 : BitVec 1).setWidth 32 <<< 11))) != 0 ||
      enc.name ∈ (Cls.encodings .instr_str_imm_gen_iclass_pre_index).map (·.name)) = true := by
  decide +kernel

theorem instr_str_imm_gen_iclass_post_index_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0xbfe00c00#32 &&& (enc.value ^^^ (0xb8000400#32 ||| ((0 : BitVec 2).setWidth 32 <<< 22) |||
      ((0 : BitVec 1).setWidth 32 <<< 11))) != 0 ||
      enc.name ∈ (Cls.encodings .instr_str_imm_gen_iclass_post_index).map (·.name)) = true := by
  decide +kernel

/-- The bits of an unscaled load or store word its offset and registers do not set. -/
theorem ldStUr_fixed (size opc : BitVec 2) (imm9 : BitVec 9) (rn rt : BitVec 5) :
    ldStUrWord size opc imm9 rn rt &&& 0xffe00c00#32 =
      0x38000000#32 ||| (size.setWidth 32 <<< 30) ||| (opc.setWidth 32 <<< 22) := by
  ext i hi
  simp only [ldStUrWord, BitVec.getElem_and, BitVec.getElem_append, BitVec.getElem_or,
    BitVec.getElem_shiftLeft, BitVec.getElem_setWidth]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

/-- No encoding outside `cls` matches the fixed bits of an unscaled load or store with these `size`
and `opc` fields. -/
def ldStUrOk (cls : Cls) (size opc : BitVec 2) : Bool :=
  Encoding.all.all (fun enc =>
    enc.mask &&& 0xffe00c00#32 &&&
        (enc.value ^^^ (0x38000000#32 ||| (size.setWidth 32 <<< 30) ||| (opc.setWidth 32 <<< 22))) != 0 ||
      enc.name ∈ (Cls.encodings cls).map (·.name))

theorem ldur_encodings_ok (w : RegWidth) : ldStUrOk .instr_ldur_gen (w : MemWidth).sizeField 1 = true := by
  cases w <;> decide +kernel

theorem stur_encodings_ok (w : RegWidth) : ldStUrOk .instr_stur_gen (w : MemWidth).sizeField 0 = true := by
  cases w <;> decide +kernel

theorem ldurb_encodings_ok : ldStUrOk .instr_ldurb 0 1 = true := by decide +kernel

theorem sturb_encodings_ok : ldStUrOk .instr_sturb 0 0 = true := by decide +kernel

theorem ldurh_encodings_ok : ldStUrOk .instr_ldurh 1 1 = true := by decide +kernel

theorem sturh_encodings_ok : ldStUrOk .instr_sturh 1 0 = true := by decide +kernel

theorem ldursb_encodings_ok (w : RegWidth) : ldStUrOk .instr_ldursb 0 (sxOpc w) = true := by
  cases w <;> decide +kernel

theorem ldursh_encodings_ok (w : RegWidth) : ldStUrOk .instr_ldursh 1 (sxOpc w) = true := by
  cases w <;> decide +kernel

theorem ldursw_encodings_ok : ldStUrOk .instr_ldursw 2 2 = true := by decide +kernel
/-- A load or store (register offset) encoding is the class's word for some index fields. -/
theorem ldStRegEnc_mem {mw : MemWidth} {cls : Cls} {opc : BitVec 2} {rt : BitVec 5}
    {base : RegOrSp .W64} {er : MemExtRegExpr} {e : Enc} (he : e ∈ ldStRegEnc mw cls opc rt base er) :
    ∃ rm sh, e = ⟨cls, ldStRegWord mw.sizeField opc rm er.ext.type.option sh (regField base) rt⟩ := by
  unfold ldStRegEnc at he
  split at he
  · exact ⟨_, _, List.mem_singleton.mp he⟩
  · simp at he

/-- The bits of a 32- or 64-bit load or store (register offset) word its fields do not set, with
bit 14 (`option<1>`, set for every extension Kraken has). -/
theorem ldStReg_fixed (w : RegWidth) (opc : BitVec 2) (rm : BitVec 5) (t : MemExtendType) (sh : BitVec 1)
    (rn rt : BitVec 5) :
    ldStRegWord (w : MemWidth).sizeField opc rm t.option sh rn rt &&& 0xbfe04c00#32 =
      0xb8204800#32 ||| (opc.setWidth 32 <<< 22) := by
  cases w <;> cases t <;>
  · ext i hi
    simp only [ldStRegWord, MemWidth.sizeField, MemExtendType.option, BitVec.getElem_and,
      BitVec.getElem_append, BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth]
    have : i < 32 := hi
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
      first | omega | simp

theorem instr_ldr_reg_gen_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0xbfe04c00#32 &&& (enc.value ^^^ (0xb8204800#32 ||| ((1 : BitVec 2).setWidth 32 <<< 22))) != 0 ||
      enc.name ∈ (Cls.encodings .instr_ldr_reg_gen).map (·.name)) = true := by
  decide +kernel

theorem instr_str_reg_gen_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0xbfe04c00#32 &&& (enc.value ^^^ (0xb8204800#32 ||| ((0 : BitVec 2).setWidth 32 <<< 22))) != 0 ||
      enc.name ∈ (Cls.encodings .instr_str_reg_gen).map (·.name)) = true := by
  decide +kernel

/-- A byte, halfword or sign-extending load or store (immediate) encoding is one of its three
classes' words. -/
theorem ldStImmEnc_mem {mw : MemWidth} {clsU clsPre clsPost : Cls} {opc : BitVec 2} {rt : BitVec 5}
    {base : RegOrSp .W64} {ix : Option Index} {off : Int64} {e : Enc}
    (he : e ∈ ldStImmEnc mw clsU clsPre clsPost opc rt base ix off) :
    (∃ imm12, e = ⟨clsU, ldStUoffWord mw.sizeField opc imm12 (regField base) rt⟩) ∨
    (∃ imm9, e = ⟨clsPre, ldStIdxWord mw.sizeField opc imm9 1 (regField base) rt⟩) ∨
    (∃ imm9, e = ⟨clsPost, ldStIdxWord mw.sizeField opc imm9 0 (regField base) rt⟩) := by
  cases ix with
  | none => exact .inl (ldStUoffEnc_mem he)
  | some ix =>
    cases ix with
    | Pre => exact .inr (.inl (ldStIdxEnc_mem he))
    | Post => exact .inr (.inr (ldStIdxEnc_mem he))

/-- The bits of a load or store (unsigned offset) word its offset and registers do not set. -/
theorem ldStUoff_fixed' (size opc : BitVec 2) (imm12 : BitVec 12) (rn rt : BitVec 5) :
    ldStUoffWord size opc imm12 rn rt &&& 0xffc00000#32 =
      0x39000000#32 ||| (size.setWidth 32 <<< 30) ||| (opc.setWidth 32 <<< 22) := by
  ext i hi
  simp only [ldStUoffWord, BitVec.getElem_and, BitVec.getElem_append, BitVec.getElem_or,
    BitVec.getElem_shiftLeft, BitVec.getElem_setWidth]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

/-- The bits of a load or store (pre- or post-indexed) word its offset and registers do not set. -/
theorem ldStIdx_fixed' (size opc : BitVec 2) (imm9 : BitVec 9) (pre : BitVec 1) (rn rt : BitVec 5) :
    ldStIdxWord size opc imm9 pre rn rt &&& 0xffe00c00#32 =
      0x38000400#32 ||| (size.setWidth 32 <<< 30) ||| (opc.setWidth 32 <<< 22) |||
        (pre.setWidth 32 <<< 11) := by
  ext i hi
  simp only [ldStIdxWord, BitVec.getElem_and, BitVec.getElem_append, BitVec.getElem_or,
    BitVec.getElem_shiftLeft, BitVec.getElem_setWidth]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

/-- No encoding outside `cls` matches the fixed bits of a load or store (unsigned offset). -/
def uoffOk (cls : Cls) (size opc : BitVec 2) : Bool :=
  Encoding.all.all (fun enc =>
    enc.mask &&& 0xffc00000#32 &&&
        (enc.value ^^^ (0x39000000#32 ||| (size.setWidth 32 <<< 30) ||| (opc.setWidth 32 <<< 22))) != 0 ||
      enc.name ∈ (Cls.encodings cls).map (·.name))

/-- No encoding outside `cls` matches the fixed bits of a load or store (pre- or post-indexed). -/
def idxOk (cls : Cls) (size opc : BitVec 2) (pre : BitVec 1) : Bool :=
  Encoding.all.all (fun enc =>
    enc.mask &&& 0xffe00c00#32 &&&
        (enc.value ^^^ (0x38000400#32 ||| (size.setWidth 32 <<< 30) ||| (opc.setWidth 32 <<< 22) |||
          (pre.setWidth 32 <<< 11))) != 0 ||
      enc.name ∈ (Cls.encodings cls).map (·.name))

theorem ldrb_imm_ok : uoffOk .instr_ldrb_imm_iclass_unsigned_offset 0 1 = true ∧
    idxOk .instr_ldrb_imm_iclass_pre_index 0 1 1 = true ∧
    idxOk .instr_ldrb_imm_iclass_post_index 0 1 0 = true := by decide +kernel

theorem strb_imm_ok : uoffOk .instr_strb_imm_iclass_unsigned_offset 0 0 = true ∧
    idxOk .instr_strb_imm_iclass_pre_index 0 0 1 = true ∧
    idxOk .instr_strb_imm_iclass_post_index 0 0 0 = true := by decide +kernel

theorem ldrh_imm_ok : uoffOk .instr_ldrh_imm_iclass_unsigned_offset 1 1 = true ∧
    idxOk .instr_ldrh_imm_iclass_pre_index 1 1 1 = true ∧
    idxOk .instr_ldrh_imm_iclass_post_index 1 1 0 = true := by decide +kernel

theorem strh_imm_ok : uoffOk .instr_strh_imm_iclass_unsigned_offset 1 0 = true ∧
    idxOk .instr_strh_imm_iclass_pre_index 1 0 1 = true ∧
    idxOk .instr_strh_imm_iclass_post_index 1 0 0 = true := by decide +kernel

theorem ldrsb_imm_ok (w : RegWidth) : uoffOk .instr_ldrsb_imm_iclass_unsigned_offset 0 (sxOpc w) = true ∧
    idxOk .instr_ldrsb_imm_iclass_pre_index 0 (sxOpc w) 1 = true ∧
    idxOk .instr_ldrsb_imm_iclass_post_index 0 (sxOpc w) 0 = true := by cases w <;> decide +kernel

theorem ldrsh_imm_ok (w : RegWidth) : uoffOk .instr_ldrsh_imm_iclass_unsigned_offset 1 (sxOpc w) = true ∧
    idxOk .instr_ldrsh_imm_iclass_pre_index 1 (sxOpc w) 1 = true ∧
    idxOk .instr_ldrsh_imm_iclass_post_index 1 (sxOpc w) 0 = true := by cases w <;> decide +kernel

theorem ldrsw_imm_ok : uoffOk .instr_ldrsw_imm_iclass_unsigned_offset 2 2 = true ∧
    idxOk .instr_ldrsw_imm_iclass_pre_index 2 2 1 = true ∧
    idxOk .instr_ldrsw_imm_iclass_post_index 2 2 0 = true := by decide +kernel

/-- A load (literal) encoding is the class's word for some offset field. -/
theorem litEnc_mem {cls : Cls} {opc : BitVec 2} {rt : BitVec 5} {val : ConstExpr → Int64} {l : Label}
    {e : Enc} (he : e ∈ litEnc cls opc rt val l) : ∃ imm19, e = ⟨cls, litWord opc imm19 rt⟩ := by
  unfold litEnc at he
  split at he
  · exact ⟨_, List.mem_singleton.mp he⟩
  · simp at he

/-- The bits of a load (literal) word its offset and register do not set. -/
theorem lit_fixed (opc : BitVec 2) (imm19 : BitVec 19) (rt : BitVec 5) :
    litWord opc imm19 rt &&& 0xff000000#32 = 0x18000000#32 ||| (opc.setWidth 32 <<< 30) := by
  ext i hi
  simp only [litWord, BitVec.getElem_and, BitVec.getElem_append, BitVec.getElem_or,
    BitVec.getElem_shiftLeft, BitVec.getElem_setWidth]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

/-- No encoding outside `cls` matches the fixed bits of a load (literal) with this `opc`. -/
def litOk (cls : Cls) (opc : BitVec 2) : Bool :=
  Encoding.all.all (fun enc =>
    enc.mask &&& 0xff000000#32 &&& (enc.value ^^^ (0x18000000#32 ||| (opc.setWidth 32 <<< 30))) != 0 ||
      enc.name ∈ (Cls.encodings cls).map (·.name))

theorem ldr_lit_ok (w : RegWidth) : litOk .instr_ldr_lit_gen (litOpc w) = true := by
  cases w <;> decide +kernel

theorem ldrsw_lit_ok : litOk .instr_ldrsw_lit 2 = true := by decide +kernel

/-- A byte, halfword or sign-extending load or store (register offset) encoding is the class's word
for some index register and `S` bit. -/
theorem ldStRegNEnc_mem {mw : MemWidth} {cls : Cls} {opc : BitVec 2} {rt : BitVec 5}
    {base : RegOrSp .W64} {er : MemExtRegExpr} {e : Enc} (he : e ∈ ldStRegNEnc mw cls opc rt base er) :
    ∃ rm sh, e = ⟨cls, ldStRegWord mw.sizeField opc rm er.ext.type.option sh (regField base) rt⟩ := by
  unfold ldStRegNEnc at he
  split at he
  · exact ⟨_, _, List.mem_singleton.mp he⟩
  · simp at he

/-- The bits of a load or store (register offset) word its fields do not set, with bit 14
(`option<1>`, set for every extension Kraken has). -/
theorem ldStRegN_fixed (size opc : BitVec 2) (rm : BitVec 5) (t : MemExtendType) (sh : BitVec 1)
    (rn rt : BitVec 5) :
    ldStRegWord size opc rm t.option sh rn rt &&& 0xffe04c00#32 =
      0x38204800#32 ||| (size.setWidth 32 <<< 30) ||| (opc.setWidth 32 <<< 22) := by
  cases t <;>
  · ext i hi
    simp only [ldStRegWord, MemExtendType.option, BitVec.getElem_and, BitVec.getElem_append,
      BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth]
    have : i < 32 := hi
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
      first | omega | simp

/-- No encoding outside `cls` matches the fixed bits of a load or store (register offset) with
these `size` and `opc` fields. -/
def regNOk (cls : Cls) (size opc : BitVec 2) : Bool :=
  Encoding.all.all (fun enc =>
    enc.mask &&& 0xffe04c00#32 &&&
        (enc.value ^^^ (0x38204800#32 ||| (size.setWidth 32 <<< 30) ||| (opc.setWidth 32 <<< 22))) != 0 ||
      enc.name ∈ (Cls.encodings cls).map (·.name))

theorem ldrb_reg_ok : regNOk .instr_ldrb_reg MemWidth.W8.sizeField 1 = true := by decide +kernel
theorem strb_reg_ok : regNOk .instr_strb_reg MemWidth.W8.sizeField 0 = true := by decide +kernel
theorem ldrh_reg_ok : regNOk .instr_ldrh_reg MemWidth.W16.sizeField 1 = true := by decide +kernel
theorem strh_reg_ok : regNOk .instr_strh_reg MemWidth.W16.sizeField 0 = true := by decide +kernel
theorem ldrsb_reg_ok (w : RegWidth) : regNOk .instr_ldrsb_reg MemWidth.W8.sizeField (sxOpc w) = true := by
  cases w <;> decide +kernel
theorem ldrsh_reg_ok (w : RegWidth) : regNOk .instr_ldrsh_reg MemWidth.W16.sizeField (sxOpc w) = true := by
  cases w <;> decide +kernel
theorem ldrsw_reg_ok : regNOk .instr_ldrsw_reg MemWidth.W32.sizeField 2 = true := by decide +kernel

/-! ### Prefetches -/

theorem prfm_imm_ok : uoffOk .instr_prfm_imm MemWidth.W64.sizeField 2 = true := by decide +kernel

/-- A prefetch operation's top two `Rt` bits are never 11 (that space is `RPRFM`'s). -/
theorem prfHi_ne (op : PrefetchOp) : (prfopField op).extractLsb' 3 2 = 0 ∨
    (prfopField op).extractLsb' 3 2 = 1 ∨ (prfopField op).extractLsb' 3 2 = 2 := by
  cases op <;> decide

/-- The bits of a prefetch (register offset) word its fields do not set, with bit 14 and the top two
bits of `Rt`. -/
theorem prfmReg_fixed (rm : BitVec 5) (t : MemExtendType) (sh : BitVec 1) (rn rt : BitVec 5) :
    ldStRegWord MemWidth.W64.sizeField 2 rm t.option sh rn rt &&& 0xffe04c18#32 =
      0xf8a04800#32 ||| ((rt.extractLsb' 3 2).setWidth 32 <<< 3) := by
  cases t <;>
  · ext i hi
    simp only [ldStRegWord, MemWidth.sizeField, MemExtendType.option, BitVec.getElem_and,
      BitVec.getElem_append, BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth,
      BitVec.getElem_extractLsb']
    have : i < 32 := hi
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
      first | omega | simp

/-- No encoding outside `PRFM` (register offset) matches the fixed bits of its words with these top
`Rt` bits. -/
def prfmRegOk (hi : BitVec 2) : Bool :=
  Encoding.all.all (fun enc =>
    enc.mask &&& 0xffe04c18#32 &&& (enc.value ^^^ (0xf8a04800#32 ||| (hi.setWidth 32 <<< 3))) != 0 ||
      enc.name ∈ (Cls.encodings .instr_prfm_reg).map (·.name))

theorem prfm_reg_ok (op : PrefetchOp) : prfmRegOk ((prfopField op).extractLsb' 3 2) = true := by
  rcases prfHi_ne op with h | h | h <;> rw [h] <;> decide +kernel

/-! ### Barriers -/

theorem dmb_fixed (crm : BitVec 4) : barrierWord crm 0b101 &&& 0xfffff0ff#32 = 0xd50330bf#32 := by
  ext i hi
  simp only [barrierWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem isb_fixed : barrierWord 0b1111 0b110 &&& 0xfffff0ff#32 = 0xd50330df#32 := by decide

theorem dsb_fixed (crm : BitVec 4) : barrierWord crm 0b100 &&& 0xfffff0ff#32 = 0xd503309f#32 := by
  ext i hi
  simp only [barrierWord, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

/-- The XML gives `DSB`'s fixed bits (`CRm` free) to `DSB` alone: `SSBB` and `PSSBB` (`CRm` 0000
and 0100, which no option of Kraken's gives) are aliases within the same encoding. -/
theorem instr_dsb_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0xfffff0ff#32 &&& (enc.value ^^^ 0xd503309f#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_dsb_iclass_memory_barrier).map (·.name)) = true := by
  decide +kernel

theorem instr_dmb_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0xfffff0ff#32 &&& (enc.value ^^^ 0xd50330bf#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_dmb).map (·.name)) = true := by
  decide +kernel

theorem instr_isb_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0xfffff0ff#32 &&& (enc.value ^^^ 0xd50330df#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_isb).map (·.name)) = true := by
  decide +kernel

/-- Every encoding in the XML matching a load or store (register offset) word of `cls` is one of
`cls`'s, given its table check. -/
theorem regN_unique {cls : Cls} {size opc : BitVec 2} (ht : regNOk cls size opc = true)
    {rm : BitVec 5} {t : MemExtendType} {sh : BitVec 1} {rn rt : BitVec 5} :
    ∀ enc ∈ Encoding.all, ldStRegWord size opc rm t.option sh rn rt &&& enc.mask = enc.value →
      enc.name ∈ cls.encodings.map (·.name) :=
  unique_of (ldStRegN_fixed size opc rm t sh rn rt) ht

/-! ### Multiply and divide -/

/-- A load or store pair encoding is the class's word for some offset field. -/
theorem ldStPairEnc_mem {bytes : Nat} {cls : Cls} {opc : BitVec 2} {idx : BitVec 3} {l : BitVec 1}
    {rt rt2 : BitVec 5} {base : RegOrSp .W64} {off : Int64} {e : Enc}
    (he : e ∈ ldStPairEnc bytes cls opc idx l rt rt2 base off) :
    ∃ imm7, e = ⟨cls, ldStPairWord opc idx l imm7 rt2 (regField base) rt⟩ := by
  unfold ldStPairEnc at he
  split at he
  · exact ⟨_, List.mem_singleton.mp he⟩
  · simp at he

/-- The bits of a load or store pair word its offset and registers do not set. -/
theorem ldStPair_fixed (opc : BitVec 2) (idx : BitVec 3) (l : BitVec 1) (imm7 : BitVec 7)
    (rt2 rn rt : BitVec 5) :
    ldStPairWord opc idx l imm7 rt2 rn rt &&& 0xffc00000#32 =
      0x28000000#32 ||| (opc.setWidth 32 <<< 30) ||| (idx.setWidth 32 <<< 23) ||| (l.setWidth 32 <<< 22) := by
  ext i hi
  simp only [ldStPairWord, BitVec.getElem_and, BitVec.getElem_append, BitVec.getElem_or,
    BitVec.getElem_shiftLeft, BitVec.getElem_setWidth]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

/-- No encoding outside `cls` matches the fixed bits of a load or store pair with these fields. -/
def ldStPairOk (cls : Cls) (opc : BitVec 2) (idx : BitVec 3) (l : BitVec 1) : Bool :=
  Encoding.all.all (fun enc =>
    enc.mask &&& 0xffc00000#32 &&&
        (enc.value ^^^ (0x28000000#32 ||| (opc.setWidth 32 <<< 30) ||| (idx.setWidth 32 <<< 23) |||
          (l.setWidth 32 <<< 22))) != 0 ||
      enc.name ∈ (Cls.encodings cls).map (·.name))

theorem ldp_signed_offset_encodings_ok (w : RegWidth) :
    ldStPairOk .instr_ldp_gen_iclass_signed_offset (pairOpc w) 2 1 = true := by
  cases w <;> decide +kernel

theorem stp_signed_offset_encodings_ok (w : RegWidth) :
    ldStPairOk .instr_stp_gen_iclass_signed_offset (pairOpc w) 2 0 = true := by
  cases w <;> decide +kernel

theorem ldpsw_signed_offset_encodings_ok : ldStPairOk .instr_ldpsw_iclass_signed_offset 1 2 1 = true := by
  decide +kernel

theorem ldp_pre_index_encodings_ok (w : RegWidth) :
    ldStPairOk .instr_ldp_gen_iclass_pre_index (pairOpc w) 3 1 = true := by
  cases w <;> decide +kernel

theorem stp_pre_index_encodings_ok (w : RegWidth) :
    ldStPairOk .instr_stp_gen_iclass_pre_index (pairOpc w) 3 0 = true := by
  cases w <;> decide +kernel

theorem ldpsw_pre_index_encodings_ok : ldStPairOk .instr_ldpsw_iclass_pre_index 1 3 1 = true := by
  decide +kernel

theorem ldp_post_index_encodings_ok (w : RegWidth) :
    ldStPairOk .instr_ldp_gen_iclass_post_index (pairOpc w) 1 1 = true := by
  cases w <;> decide +kernel

theorem stp_post_index_encodings_ok (w : RegWidth) :
    ldStPairOk .instr_stp_gen_iclass_post_index (pairOpc w) 1 0 = true := by
  cases w <;> decide +kernel

theorem ldpsw_post_index_encodings_ok : ldStPairOk .instr_ldpsw_iclass_post_index 1 1 1 = true := by
  decide +kernel

theorem madd_fixed (sf : BitVec 1) (rm ra rn rd : BitVec 5) :
    dp3Word sf 0 rm 0 ra rn rd &&& 0x7fe08000#32 = 0x1b000000#32 := by
  ext i hi
  simp only [dp3Word, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem instr_madd_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7fe08000#32 &&& (enc.value ^^^ 0x1b000000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_madd).map (·.name)) = true := by
  decide +kernel

theorem msub_fixed (sf : BitVec 1) (rm ra rn rd : BitVec 5) :
    dp3Word sf 0 rm 1 ra rn rd &&& 0x7fe08000#32 = 0x1b008000#32 := by
  ext i hi
  simp only [dp3Word, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem instr_msub_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7fe08000#32 &&& (enc.value ^^^ 0x1b008000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_msub).map (·.name)) = true := by
  decide +kernel

theorem smulh_fixed (rm rn rd : BitVec 5) :
    dp3Word 1 2 rm 0 31 rn rd &&& 0xffe0fc00#32 = 0x9b407c00#32 := by
  ext i hi
  simp only [dp3Word, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem instr_smulh_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0xffe0fc00#32 &&& (enc.value ^^^ 0x9b407c00#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_smulh).map (·.name)) = true := by
  decide +kernel

theorem umulh_fixed (rm rn rd : BitVec 5) :
    dp3Word 1 6 rm 0 31 rn rd &&& 0xffe0fc00#32 = 0x9bc07c00#32 := by
  ext i hi
  simp only [dp3Word, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem instr_umulh_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0xffe0fc00#32 &&& (enc.value ^^^ 0x9bc07c00#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_umulh).map (·.name)) = true := by
  decide +kernel

theorem smaddl_fixed (rm ra rn rd : BitVec 5) :
    dp3Word 1 1 rm 0 ra rn rd &&& 0xffe08000#32 = 0x9b200000#32 := by
  ext i hi
  simp only [dp3Word, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem instr_smaddl_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0xffe08000#32 &&& (enc.value ^^^ 0x9b200000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_smaddl).map (·.name)) = true := by
  decide +kernel

theorem smsubl_fixed (rm ra rn rd : BitVec 5) :
    dp3Word 1 1 rm 1 ra rn rd &&& 0xffe08000#32 = 0x9b208000#32 := by
  ext i hi
  simp only [dp3Word, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem instr_smsubl_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0xffe08000#32 &&& (enc.value ^^^ 0x9b208000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_smsubl).map (·.name)) = true := by
  decide +kernel

theorem umaddl_fixed (rm ra rn rd : BitVec 5) :
    dp3Word 1 5 rm 0 ra rn rd &&& 0xffe08000#32 = 0x9ba00000#32 := by
  ext i hi
  simp only [dp3Word, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem instr_umaddl_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0xffe08000#32 &&& (enc.value ^^^ 0x9ba00000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_umaddl).map (·.name)) = true := by
  decide +kernel

theorem umsubl_fixed (rm ra rn rd : BitVec 5) :
    dp3Word 1 5 rm 1 ra rn rd &&& 0xffe08000#32 = 0x9ba08000#32 := by
  ext i hi
  simp only [dp3Word, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem instr_umsubl_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0xffe08000#32 &&& (enc.value ^^^ 0x9ba08000#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_umsubl).map (·.name)) = true := by
  decide +kernel

theorem udiv_fixed (sf : BitVec 1) (rm rn rd : BitVec 5) :
    dp2Word sf rm 2 rn rd &&& 0x7fe0fc00#32 = 0x1ac00800#32 := by
  ext i hi
  simp only [dp2Word, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem instr_udiv_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7fe0fc00#32 &&& (enc.value ^^^ 0x1ac00800#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_udiv).map (·.name)) = true := by
  decide +kernel

theorem sdiv_fixed (sf : BitVec 1) (rm rn rd : BitVec 5) :
    dp2Word sf rm 3 rn rd &&& 0x7fe0fc00#32 = 0x1ac00c00#32 := by
  ext i hi
  simp only [dp2Word, BitVec.getElem_and, BitVec.getElem_append]
  have : i < 32 := hi
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem instr_sdiv_encodings_ok : Encoding.all.all (fun enc =>
    enc.mask &&& 0x7fe0fc00#32 &&& (enc.value ^^^ 0x1ac00c00#32) != 0 ||
      enc.name ∈ (Cls.encodings .instr_sdiv).map (·.name)) = true := by
  decide +kernel

theorem decode_unique_of_ne_nop : DecodeUniqueExceptNop := by
  intro i val e he hne enc henc hm
  unfold encode at he
  split at he
  · simp only at he
    split at he
    · simp only [List.mem_singleton] at he; subst he
      exact unique_of (addImmWord_fixed ..) addImm_encodings_ok enc henc hm
    · simp at he
  · simp only at he
    split at he
    · simp only [List.mem_singleton] at he; subst he
      exact unique_of (addsImm_fixed ..) instr_adds_addsub_imm_encodings_ok enc henc hm
    · simp at he
  · simp only at he
    split at he
    · simp only [List.mem_singleton] at he; subst he
      exact unique_of (subImm_fixed ..) instr_sub_addsub_imm_encodings_ok enc henc hm
    · simp at he
  · simp only at he
    split at he
    · simp only [List.mem_singleton] at he; subst he
      exact unique_of (subsImm_fixed ..) instr_subs_addsub_imm_encodings_ok enc henc hm
    · simp at he
  · obtain ⟨_, _, _, rfl⟩ := addSubExtEnc_mem he
    exact unique_of (addExt_fixed ..) instr_add_addsub_ext_encodings_ok enc henc hm
  · obtain ⟨_, _, _, rfl⟩ := addSubExtEnc_mem he
    exact unique_of (addsExt_fixed ..) instr_adds_addsub_ext_encodings_ok enc henc hm
  · obtain ⟨_, _, _, rfl⟩ := addSubExtEnc_mem he
    exact unique_of (subExt_fixed ..) instr_sub_addsub_ext_encodings_ok enc henc hm
  · obtain ⟨_, _, _, rfl⟩ := addSubExtEnc_mem he
    exact unique_of (subsExt_fixed ..) instr_subs_addsub_ext_encodings_ok enc henc hm
  · simp only at he
    split at he
    · simp only [List.mem_singleton] at he; subst he
      exact unique_of (bUncond_fixed ..) instr_b_uncond_encodings_ok enc henc hm
    · simp at he
  · simp only at he
    split at he
    · simp only [List.mem_singleton] at he; subst he
      exact unique_of (bl_fixed ..) instr_bl_encodings_ok enc henc hm
    · simp at he
  · simp only at he
    split at he
    · simp only [List.mem_singleton] at he; subst he
      exact unique_of (bCond_fixed ..) instr_b_cond_encodings_ok enc henc hm
    · simp at he
  · simp only at he
    split at he
    · simp only [List.mem_singleton] at he; subst he
      exact unique_of (cbz_fixed ..) instr_cbz_encodings_ok enc henc hm
    · simp at he
  · simp only at he
    split at he
    · simp only [List.mem_singleton] at he; subst he
      exact unique_of (cbnz_fixed ..) instr_cbnz_encodings_ok enc henc hm
    · simp at he
  · simp only at he
    split at he
    · simp only [List.mem_singleton] at he; subst he
      exact unique_of (tbz_fixed ..) instr_tbz_encodings_ok enc henc hm
    · simp at he
  · simp only at he
    split at he
    · simp only [List.mem_singleton] at he; subst he
      exact unique_of (tbnz_fixed ..) instr_tbnz_encodings_ok enc henc hm
    · simp at he
  · simp only [List.mem_singleton] at he; subst he
    exact unique_of (br_fixed ..) instr_br_encodings_ok enc henc hm
  · simp only [List.mem_singleton] at he; subst he
    exact unique_of (blr_fixed ..) instr_blr_encodings_ok enc henc hm
  · simp only [List.mem_singleton] at he; subst he
    exact unique_of (ret_fixed ..) instr_ret_encodings_ok enc henc hm
  · split at he
    · simp only [List.mem_singleton] at he; subst he
      exact unique_of (movz_fixed ..) instr_movz_encodings_ok enc henc hm
    · simp at he
  · split at he
    · simp only [List.mem_singleton] at he; subst he
      exact unique_of (movn_fixed ..) instr_movn_encodings_ok enc henc hm
    · simp at he
  · split at he
    · simp only [List.mem_singleton] at he; subst he
      exact unique_of (movk_fixed ..) instr_movk_encodings_ok enc henc hm
    · simp at he
  · simp only [List.mem_singleton] at he; subst he
    exact unique_of (csel_fixed ..) instr_csel_encodings_ok enc henc hm
  · simp only [List.mem_singleton] at he; subst he
    exact unique_of (csinc_fixed ..) instr_csinc_encodings_ok enc henc hm
  · simp only [List.mem_singleton] at he; subst he
    exact unique_of (csinv_fixed ..) instr_csinv_encodings_ok enc henc hm
  · simp only [List.mem_singleton] at he; subst he
    exact unique_of (csneg_fixed ..) instr_csneg_encodings_ok enc henc hm
  · simp only at he
    split at he
    · simp only [List.mem_singleton] at he; subst he
      exact unique_of (adr_fixed ..) instr_adr_encodings_ok enc henc hm
    · simp at he
  · simp only at he
    split at he
    · simp only [List.mem_singleton] at he; subst he
      exact unique_of (adrp_fixed ..) instr_adrp_encodings_ok enc henc hm
    · simp at he
  · obtain ⟨_, _, _, rfl⟩ := logImmEnc_mem he
    exact unique_of (andImm_fixed ..) instr_and_log_imm_encodings_ok enc henc hm
  · obtain ⟨_, _, _, rfl⟩ := logImmEnc_mem he
    exact unique_of (orrImm_fixed ..) instr_orr_log_imm_encodings_ok enc henc hm
  · obtain ⟨_, _, _, rfl⟩ := logImmEnc_mem he
    exact unique_of (eorImm_fixed ..) instr_eor_log_imm_encodings_ok enc henc hm
  · obtain ⟨_, _, _, rfl⟩ := logImmEnc_mem he
    exact unique_of (andsImm_fixed ..) instr_ands_log_imm_encodings_ok enc henc hm
  · simp only [List.mem_singleton] at he; subst he
    exact unique_of (adc_fixed ..) instr_adc_encodings_ok enc henc hm
  · simp only [List.mem_singleton] at he; subst he
    exact unique_of (adcs_fixed ..) instr_adcs_encodings_ok enc henc hm
  · simp only [List.mem_singleton] at he; subst he
    exact unique_of (sbc_fixed ..) instr_sbc_encodings_ok enc henc hm
  · simp only [List.mem_singleton] at he; subst he
    exact unique_of (sbcs_fixed ..) instr_sbcs_encodings_ok enc henc hm
  · split at he
    · simp only [List.mem_singleton] at he; subst he
      exact unique_of (ccmpReg_fixed ..) instr_ccmp_reg_encodings_ok enc henc hm
    · simp at he
  · split at he
    · simp only [List.mem_singleton] at he; subst he
      exact unique_of (ccmpImm_fixed ..) instr_ccmp_imm_encodings_ok enc henc hm
    · simp at he
  · split at he
    · simp only [List.mem_singleton] at he; subst he
      exact unique_of (ccmnReg_fixed ..) instr_ccmn_reg_encodings_ok enc henc hm
    · simp at he
  · split at he
    · simp only [List.mem_singleton] at he; subst he
      exact unique_of (ccmnImm_fixed ..) instr_ccmn_imm_encodings_ok enc henc hm
    · simp at he
  · simp only [List.mem_singleton] at he; subst he
    exact unique_of (madd_fixed ..) instr_madd_encodings_ok enc henc hm
  · simp only [List.mem_singleton] at he; subst he
    exact unique_of (msub_fixed ..) instr_msub_encodings_ok enc henc hm
  · simp only [List.mem_singleton] at he; subst he
    exact unique_of (smulh_fixed ..) instr_smulh_encodings_ok enc henc hm
  · simp only [List.mem_singleton] at he; subst he
    exact unique_of (umulh_fixed ..) instr_umulh_encodings_ok enc henc hm
  · simp only [List.mem_singleton] at he; subst he
    exact unique_of (smaddl_fixed ..) instr_smaddl_encodings_ok enc henc hm
  · simp only [List.mem_singleton] at he; subst he
    exact unique_of (smsubl_fixed ..) instr_smsubl_encodings_ok enc henc hm
  · simp only [List.mem_singleton] at he; subst he
    exact unique_of (umaddl_fixed ..) instr_umaddl_encodings_ok enc henc hm
  · simp only [List.mem_singleton] at he; subst he
    exact unique_of (umsubl_fixed ..) instr_umsubl_encodings_ok enc henc hm
  · simp only [List.mem_singleton] at he; subst he
    exact unique_of (udiv_fixed ..) instr_udiv_encodings_ok enc henc hm
  · simp only [List.mem_singleton] at he; subst he
    exact unique_of (sdiv_fixed ..) instr_sdiv_encodings_ok enc henc hm
  · obtain ⟨_, _, _, _, _, rfl⟩ := logShiftEnc_mem he
    exact unique_of (andShift_fixed ..) instr_and_log_shift_encodings_ok enc henc hm
  · obtain ⟨_, _, _, _, _, rfl⟩ := logShiftEnc_mem he
    exact unique_of (bicShift_fixed ..) instr_bic_log_shift_encodings_ok enc henc hm
  · obtain ⟨_, _, _, _, _, rfl⟩ := logShiftEnc_mem he
    exact unique_of (orrShift_fixed ..) instr_orr_log_shift_encodings_ok enc henc hm
  · obtain ⟨_, _, _, _, _, rfl⟩ := logShiftEnc_mem he
    exact unique_of (ornShift_fixed ..) instr_orn_log_shift_encodings_ok enc henc hm
  · obtain ⟨_, _, _, _, _, rfl⟩ := logShiftEnc_mem he
    exact unique_of (eorShift_fixed ..) instr_eor_log_shift_encodings_ok enc henc hm
  · obtain ⟨_, _, _, _, _, rfl⟩ := logShiftEnc_mem he
    exact unique_of (eonShift_fixed ..) instr_eon_encodings_ok enc henc hm
  · obtain ⟨_, _, _, _, _, rfl⟩ := logShiftEnc_mem he
    exact unique_of (andsShift_fixed ..) instr_ands_log_shift_encodings_ok enc henc hm
  · obtain ⟨_, _, _, _, _, rfl⟩ := logShiftEnc_mem he
    exact unique_of (bicsShift_fixed ..) instr_bics_encodings_ok enc henc hm
  · obtain rfl := bfmEnc_mem' he
    exact unique_of (sbfm_fixed ..) instr_sbfm_encodings_ok enc henc hm
  · obtain rfl := bfmEnc_mem' he
    exact unique_of (bfm_fixed ..) instr_bfm_encodings_ok enc henc hm
  · obtain rfl := bfmEnc_mem' he
    exact unique_of (ubfm_fixed ..) instr_ubfm_encodings_ok enc henc hm
  · split at he
    · simp only [List.mem_singleton] at he; subst he
      exact unique_of (extr_fixed ..) instr_extr_encodings_ok enc henc hm
    · simp at he
  · simp only [List.mem_singleton] at he; subst he
    exact unique_of (lslv_fixed ..) instr_lslv_encodings_ok enc henc hm
  · simp only [List.mem_singleton] at he; subst he
    exact unique_of (lsrv_fixed ..) instr_lsrv_encodings_ok enc henc hm
  · simp only [List.mem_singleton] at he; subst he
    exact unique_of (asrv_fixed ..) instr_asrv_encodings_ok enc henc hm
  · simp only [List.mem_singleton] at he; subst he
    exact unique_of (rorv_fixed ..) instr_rorv_encodings_ok enc henc hm
  · simp only [List.mem_singleton] at he; subst he
    exact unique_of (clz_fixed ..) instr_clz_int_encodings_ok enc henc hm
  · simp only [List.mem_singleton] at he; subst he
    exact unique_of (cls_fixed ..) instr_cls_int_encodings_ok enc henc hm
  · simp only [List.mem_singleton] at he; subst he
    exact unique_of (rbit_fixed ..) instr_rbit_int_encodings_ok enc henc hm
  · simp only [List.mem_singleton] at he; subst he
    exact unique_of (rev16_fixed ..) instr_rev16_int_encodings_ok enc henc hm
  · simp only [List.mem_singleton] at he; subst he
    exact unique_of (rev32_fixed ..) instr_rev32_int_encodings_ok enc henc hm
  · simp only [List.mem_singleton] at he; subst he
    exact unique_of (rev_fixed ..) (instr_rev_encodings_ok _) enc henc hm
  · obtain ⟨_, _, _, rfl⟩ := addSubShiftEnc_mem he
    exact unique_of (addShift_fixed ..) instr_add_addsub_shift_encodings_ok enc henc hm
  · obtain ⟨_, _, _, rfl⟩ := addSubShiftEnc_mem he
    exact unique_of (addsShift_fixed ..) instr_adds_addsub_shift_encodings_ok enc henc hm
  · obtain ⟨_, _, _, rfl⟩ := addSubShiftEnc_mem he
    exact unique_of (subShift_fixed ..) instr_sub_addsub_shift_encodings_ok enc henc hm
  · obtain ⟨_, _, _, rfl⟩ := addSubShiftEnc_mem he
    exact unique_of (subsShift_fixed ..) instr_subs_addsub_shift_encodings_ok enc henc hm
  · obtain ⟨_, rfl⟩ := ldStUoffEnc_mem he
    exact unique_of (ldStUoff_fixed ..) instr_ldr_imm_gen_iclass_unsigned_offset_encodings_ok enc henc hm
  · obtain ⟨_, rfl⟩ := ldStUoffEnc_mem he
    exact unique_of (ldStUoff_fixed ..) instr_str_imm_gen_iclass_unsigned_offset_encodings_ok enc henc hm
  · obtain ⟨_, rfl⟩ := ldStIdxEnc_mem he
    exact unique_of (ldStIdx_fixed ..) instr_ldr_imm_gen_iclass_pre_index_encodings_ok enc henc hm
  · obtain ⟨_, rfl⟩ := ldStIdxEnc_mem he
    exact unique_of (ldStIdx_fixed ..) instr_ldr_imm_gen_iclass_post_index_encodings_ok enc henc hm
  · obtain ⟨_, rfl⟩ := ldStIdxEnc_mem he
    exact unique_of (ldStIdx_fixed ..) instr_str_imm_gen_iclass_pre_index_encodings_ok enc henc hm
  · obtain ⟨_, rfl⟩ := ldStIdxEnc_mem he
    exact unique_of (ldStIdx_fixed ..) instr_str_imm_gen_iclass_post_index_encodings_ok enc henc hm
  · obtain ⟨_, rfl⟩ := ldStUrEnc_mem he; exact unique_of (ldStUr_fixed ..) (ldur_encodings_ok _) enc henc hm
  · obtain ⟨_, rfl⟩ := ldStUrEnc_mem he; exact unique_of (ldStUr_fixed ..) (stur_encodings_ok _) enc henc hm
  · obtain ⟨_, rfl⟩ := ldStUrEnc_mem he; exact unique_of (ldStUr_fixed ..) ldurb_encodings_ok enc henc hm
  · obtain ⟨_, rfl⟩ := ldStUrEnc_mem he; exact unique_of (ldStUr_fixed ..) sturb_encodings_ok enc henc hm
  · obtain ⟨_, rfl⟩ := ldStUrEnc_mem he; exact unique_of (ldStUr_fixed ..) ldurh_encodings_ok enc henc hm
  · obtain ⟨_, rfl⟩ := ldStUrEnc_mem he; exact unique_of (ldStUr_fixed ..) sturh_encodings_ok enc henc hm
  · obtain ⟨_, rfl⟩ := ldStUrEnc_mem he; exact unique_of (ldStUr_fixed ..) (ldursb_encodings_ok _) enc henc hm
  · obtain ⟨_, rfl⟩ := ldStUrEnc_mem he; exact unique_of (ldStUr_fixed ..) (ldursh_encodings_ok _) enc henc hm
  · obtain ⟨_, rfl⟩ := ldStUrEnc_mem he; exact unique_of (ldStUr_fixed ..) ldursw_encodings_ok enc henc hm
  · obtain ⟨_, _, rfl⟩ := ldStRegEnc_mem he
    exact unique_of (ldStReg_fixed ..) instr_ldr_reg_gen_encodings_ok enc henc hm
  · obtain ⟨_, _, rfl⟩ := ldStRegEnc_mem he
    exact unique_of (ldStReg_fixed ..) instr_str_reg_gen_encodings_ok enc henc hm
  · rcases ldStImmEnc_mem he with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact unique_of (ldStUoff_fixed' ..) ldrb_imm_ok.1 enc henc hm
    · exact unique_of (ldStIdx_fixed' ..) ldrb_imm_ok.2.1 enc henc hm
    · exact unique_of (ldStIdx_fixed' ..) ldrb_imm_ok.2.2 enc henc hm
  · rcases ldStImmEnc_mem he with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact unique_of (ldStUoff_fixed' ..) strb_imm_ok.1 enc henc hm
    · exact unique_of (ldStIdx_fixed' ..) strb_imm_ok.2.1 enc henc hm
    · exact unique_of (ldStIdx_fixed' ..) strb_imm_ok.2.2 enc henc hm
  · rcases ldStImmEnc_mem he with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact unique_of (ldStUoff_fixed' ..) ldrh_imm_ok.1 enc henc hm
    · exact unique_of (ldStIdx_fixed' ..) ldrh_imm_ok.2.1 enc henc hm
    · exact unique_of (ldStIdx_fixed' ..) ldrh_imm_ok.2.2 enc henc hm
  · rcases ldStImmEnc_mem he with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact unique_of (ldStUoff_fixed' ..) strh_imm_ok.1 enc henc hm
    · exact unique_of (ldStIdx_fixed' ..) strh_imm_ok.2.1 enc henc hm
    · exact unique_of (ldStIdx_fixed' ..) strh_imm_ok.2.2 enc henc hm
  · rcases ldStImmEnc_mem he with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact unique_of (ldStUoff_fixed' ..) (ldrsb_imm_ok _).1 enc henc hm
    · exact unique_of (ldStIdx_fixed' ..) (ldrsb_imm_ok _).2.1 enc henc hm
    · exact unique_of (ldStIdx_fixed' ..) (ldrsb_imm_ok _).2.2 enc henc hm
  · rcases ldStImmEnc_mem he with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact unique_of (ldStUoff_fixed' ..) (ldrsh_imm_ok _).1 enc henc hm
    · exact unique_of (ldStIdx_fixed' ..) (ldrsh_imm_ok _).2.1 enc henc hm
    · exact unique_of (ldStIdx_fixed' ..) (ldrsh_imm_ok _).2.2 enc henc hm
  · rcases ldStImmEnc_mem he with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact unique_of (ldStUoff_fixed' ..) ldrsw_imm_ok.1 enc henc hm
    · exact unique_of (ldStIdx_fixed' ..) ldrsw_imm_ok.2.1 enc henc hm
    · exact unique_of (ldStIdx_fixed' ..) ldrsw_imm_ok.2.2 enc henc hm
  · obtain ⟨_, rfl⟩ := litEnc_mem he; exact unique_of (lit_fixed ..) (ldr_lit_ok _) enc henc hm
  · obtain ⟨_, rfl⟩ := litEnc_mem he; exact unique_of (lit_fixed ..) ldrsw_lit_ok enc henc hm
  · unfold encodeRegN at he
    split at he
    · obtain ⟨_, _, rfl⟩ := ldStRegNEnc_mem he; exact regN_unique ldrb_reg_ok enc henc hm
    · obtain ⟨_, _, rfl⟩ := ldStRegNEnc_mem he; exact regN_unique strb_reg_ok enc henc hm
    · obtain ⟨_, _, rfl⟩ := ldStRegNEnc_mem he; exact regN_unique ldrh_reg_ok enc henc hm
    · obtain ⟨_, _, rfl⟩ := ldStRegNEnc_mem he; exact regN_unique strh_reg_ok enc henc hm
    · obtain ⟨_, _, rfl⟩ := ldStRegNEnc_mem he; exact regN_unique (ldrsb_reg_ok _) enc henc hm
    · obtain ⟨_, _, rfl⟩ := ldStRegNEnc_mem he; exact regN_unique (ldrsh_reg_ok _) enc henc hm
    · obtain ⟨_, _, rfl⟩ := ldStRegNEnc_mem he; exact regN_unique ldrsw_reg_ok enc henc hm
    · unfold encodePrfm at he
      split at he
      · obtain ⟨_, rfl⟩ := ldStUoffEnc_mem he
        exact unique_of (ldStUoff_fixed' ..) prfm_imm_ok enc henc hm
      · obtain ⟨_, _, rfl⟩ := ldStRegEnc_mem he
        exact unique_of (prfmReg_fixed ..) (prfm_reg_ok _) enc henc hm
      · unfold encodePair at he
        split at he
        · obtain ⟨_, rfl⟩ := ldStPairEnc_mem he
          exact unique_of (ldStPair_fixed ..) (ldp_signed_offset_encodings_ok _) enc henc hm
        · obtain ⟨_, rfl⟩ := ldStPairEnc_mem he
          exact unique_of (ldStPair_fixed ..) (stp_signed_offset_encodings_ok _) enc henc hm
        · obtain ⟨_, rfl⟩ := ldStPairEnc_mem he
          exact unique_of (ldStPair_fixed ..) ldpsw_signed_offset_encodings_ok enc henc hm
        · obtain ⟨_, rfl⟩ := ldStPairEnc_mem he
          exact unique_of (ldStPair_fixed ..) (ldp_pre_index_encodings_ok _) enc henc hm
        · obtain ⟨_, rfl⟩ := ldStPairEnc_mem he
          exact unique_of (ldStPair_fixed ..) (stp_pre_index_encodings_ok _) enc henc hm
        · obtain ⟨_, rfl⟩ := ldStPairEnc_mem he
          exact unique_of (ldStPair_fixed ..) ldpsw_pre_index_encodings_ok enc henc hm
        · obtain ⟨_, rfl⟩ := ldStPairEnc_mem he
          exact unique_of (ldStPair_fixed ..) (ldp_post_index_encodings_ok _) enc henc hm
        · obtain ⟨_, rfl⟩ := ldStPairEnc_mem he
          exact unique_of (ldStPair_fixed ..) (stp_post_index_encodings_ok _) enc henc hm
        · obtain ⟨_, rfl⟩ := ldStPairEnc_mem he
          exact unique_of (ldStPair_fixed ..) ldpsw_post_index_encodings_ok enc henc hm
        · unfold encodeBarrier at he
          split at he
          · simp only [List.mem_singleton] at he; subst he
            exact unique_of (dmb_fixed ..) instr_dmb_encodings_ok enc henc hm
          · simp only [List.mem_singleton] at he; subst he
            exact unique_of (dsb_fixed ..) instr_dsb_encodings_ok enc henc hm
          · simp only [List.mem_singleton] at he; subst he
            exact unique_of isb_fixed instr_isb_encodings_ok enc henc hm
          · exact absurd rfl (hne _)
          · simp at he

/-- Every encoding in the XML that matches `NOP`'s word is `NOP`'s or the generic hint's: the other
encodings whose fixed bits the word has are ruled out by their exclusions (the extended hints). -/
theorem nop_covered : Encoding.all.all (fun enc => !enc.matches nopWord ||
    enc.name ∈ (Cls.encodings .instr_nop).map (·.name) ||
    enc.name ∈ (Cls.encodings .instr_hint).map (·.name)) = true := by
  decide +kernel

theorem decode_covered : DecodeCovered := by
  intro i val e he enc henc hm
  by_cases hn : ∃ w, i = ⟨w, .NOP⟩
  · obtain ⟨w, rfl⟩ := hn
    have h := List.all_eq_true.mp nop_covered enc henc
    simp only [encode, encodeRegN, encodePrfm, encodePair, encodeBarrier, List.mem_cons,
      List.mem_singleton, List.not_mem_nil, or_false] at he
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at h
    have hw : e.word = nopWord := by rcases he with rfl | rfl <;> rfl
    rw [hw] at hm
    rcases h with (h | h) | h
    · rw [h] at hm; cases hm
    · exact ⟨⟨.instr_nop, nopWord⟩, by simp [encode, encodeRegN, encodePrfm, encodePair,
        encodeBarrier], hw.symm, of_decide_eq_true h⟩
    · exact ⟨⟨.instr_hint, nopWord⟩, by simp [encode, encodeRegN, encodePrfm, encodePair,
        encodeBarrier], hw.symm, of_decide_eq_true h⟩
  · exact ⟨e, he, rfl, decode_unique_of_ne_nop i val e he (fun w h => hn ⟨w, h⟩) enc henc
      (fixed_of_matches hm)⟩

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
  · simp only at he
    split at he
    · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
    · simp at he
  · simp only at he
    split at he
    · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
    · simp at he
  · simp only at he
    split at he
    · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
    · simp at he
  · obtain ⟨_, _, _, rfl⟩ := addSubExtEnc_mem he; simp [encoderClasses, Cls.name]
  · obtain ⟨_, _, _, rfl⟩ := addSubExtEnc_mem he; simp [encoderClasses, Cls.name]
  · obtain ⟨_, _, _, rfl⟩ := addSubExtEnc_mem he; simp [encoderClasses, Cls.name]
  · obtain ⟨_, _, _, rfl⟩ := addSubExtEnc_mem he; simp [encoderClasses, Cls.name]
  · simp only at he
    split at he
    · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
    · simp at he
  · simp only at he
    split at he
    · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
    · simp at he
  · simp only at he
    split at he
    · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
    · simp at he
  · simp only at he
    split at he
    · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
    · simp at he
  · simp only at he
    split at he
    · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
    · simp at he
  · simp only at he
    split at he
    · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
    · simp at he
  · simp only at he
    split at he
    · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
    · simp at he
  · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
  · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
  · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
  · split at he
    · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
    · simp at he
  · split at he
    · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
    · simp at he
  · split at he
    · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
    · simp at he
  · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
  · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
  · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
  · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
  · simp only at he
    split at he
    · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
    · simp at he
  · simp only at he
    split at he
    · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
    · simp at he
  · obtain ⟨_, _, _, rfl⟩ := logImmEnc_mem he; simp [encoderClasses, Cls.name]
  · obtain ⟨_, _, _, rfl⟩ := logImmEnc_mem he; simp [encoderClasses, Cls.name]
  · obtain ⟨_, _, _, rfl⟩ := logImmEnc_mem he; simp [encoderClasses, Cls.name]
  · obtain ⟨_, _, _, rfl⟩ := logImmEnc_mem he; simp [encoderClasses, Cls.name]
  · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
  · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
  · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
  · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
  · split at he
    · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
    · simp at he
  · split at he
    · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
    · simp at he
  · split at he
    · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
    · simp at he
  · split at he
    · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
    · simp at he
  · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
  · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
  · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
  · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
  · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
  · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
  · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
  · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
  · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
  · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
  · obtain ⟨_, _, _, _, _, rfl⟩ := logShiftEnc_mem he; simp [encoderClasses, Cls.name]
  · obtain ⟨_, _, _, _, _, rfl⟩ := logShiftEnc_mem he; simp [encoderClasses, Cls.name]
  · obtain ⟨_, _, _, _, _, rfl⟩ := logShiftEnc_mem he; simp [encoderClasses, Cls.name]
  · obtain ⟨_, _, _, _, _, rfl⟩ := logShiftEnc_mem he; simp [encoderClasses, Cls.name]
  · obtain ⟨_, _, _, _, _, rfl⟩ := logShiftEnc_mem he; simp [encoderClasses, Cls.name]
  · obtain ⟨_, _, _, _, _, rfl⟩ := logShiftEnc_mem he; simp [encoderClasses, Cls.name]
  · obtain ⟨_, _, _, _, _, rfl⟩ := logShiftEnc_mem he; simp [encoderClasses, Cls.name]
  · obtain ⟨_, _, _, _, _, rfl⟩ := logShiftEnc_mem he; simp [encoderClasses, Cls.name]
  · obtain rfl := bfmEnc_mem' he; simp [encoderClasses, Cls.name]
  · obtain rfl := bfmEnc_mem' he; simp [encoderClasses, Cls.name]
  · obtain rfl := bfmEnc_mem' he; simp [encoderClasses, Cls.name]
  · split at he
    · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
    · simp at he
  · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
  · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
  · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
  · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
  · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
  · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
  · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
  · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
  · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
  · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
  · obtain ⟨_, _, _, rfl⟩ := addSubShiftEnc_mem he; simp [encoderClasses, Cls.name]
  · obtain ⟨_, _, _, rfl⟩ := addSubShiftEnc_mem he; simp [encoderClasses, Cls.name]
  · obtain ⟨_, _, _, rfl⟩ := addSubShiftEnc_mem he; simp [encoderClasses, Cls.name]
  · obtain ⟨_, _, _, rfl⟩ := addSubShiftEnc_mem he; simp [encoderClasses, Cls.name]
  · obtain ⟨_, rfl⟩ := ldStUoffEnc_mem he; simp [encoderClasses, Cls.name]
  · obtain ⟨_, rfl⟩ := ldStUoffEnc_mem he; simp [encoderClasses, Cls.name]
  · obtain ⟨_, rfl⟩ := ldStIdxEnc_mem he; simp [encoderClasses, Cls.name]
  · obtain ⟨_, rfl⟩ := ldStIdxEnc_mem he; simp [encoderClasses, Cls.name]
  · obtain ⟨_, rfl⟩ := ldStIdxEnc_mem he; simp [encoderClasses, Cls.name]
  · obtain ⟨_, rfl⟩ := ldStIdxEnc_mem he; simp [encoderClasses, Cls.name]
  · obtain ⟨_, rfl⟩ := ldStUrEnc_mem he; simp [encoderClasses, Cls.name]
  · obtain ⟨_, rfl⟩ := ldStUrEnc_mem he; simp [encoderClasses, Cls.name]
  · obtain ⟨_, rfl⟩ := ldStUrEnc_mem he; simp [encoderClasses, Cls.name]
  · obtain ⟨_, rfl⟩ := ldStUrEnc_mem he; simp [encoderClasses, Cls.name]
  · obtain ⟨_, rfl⟩ := ldStUrEnc_mem he; simp [encoderClasses, Cls.name]
  · obtain ⟨_, rfl⟩ := ldStUrEnc_mem he; simp [encoderClasses, Cls.name]
  · obtain ⟨_, rfl⟩ := ldStUrEnc_mem he; simp [encoderClasses, Cls.name]
  · obtain ⟨_, rfl⟩ := ldStUrEnc_mem he; simp [encoderClasses, Cls.name]
  · obtain ⟨_, rfl⟩ := ldStUrEnc_mem he; simp [encoderClasses, Cls.name]
  · obtain ⟨_, _, rfl⟩ := ldStRegEnc_mem he; simp [encoderClasses, Cls.name]
  · obtain ⟨_, _, rfl⟩ := ldStRegEnc_mem he; simp [encoderClasses, Cls.name]
  all_goals try (rcases ldStImmEnc_mem he with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    simp [encoderClasses, Cls.name] <;> done)
  all_goals try (obtain ⟨_, rfl⟩ := litEnc_mem he; simp [encoderClasses, Cls.name]; done)
  · unfold encodeRegN at he
    split at he
    all_goals try (obtain ⟨_, _, rfl⟩ := ldStRegNEnc_mem he; simp [encoderClasses, Cls.name]; done)
    unfold encodePrfm at he
    split at he
    · obtain ⟨_, rfl⟩ := ldStUoffEnc_mem he; simp [encoderClasses, Cls.name]
    · obtain ⟨_, _, rfl⟩ := ldStRegEnc_mem he; simp [encoderClasses, Cls.name]
    · unfold encodePair at he
      split at he
      all_goals try (obtain ⟨_, rfl⟩ := ldStPairEnc_mem he; simp [encoderClasses, Cls.name]; done)
      unfold encodeBarrier at he
      split at he
      · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
      · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
      · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> simp [encoderClasses, Cls.name]
      · simp at he

/-- `encoderClasses` lists 138 distinct classes: the 137 in scope and the generic hint `HINT`,
under which `NOP`'s word is also proved. With `encode_classes`, the encoder emits no class outside
these 138; `translate/check-encodings.py` checks on every run that it emits each of the 137 it
compares (`NOP`'s word is compared once, under `NOP`). The README and `RATCHET.md` cite the count. -/
theorem encoderClasses_count : encoderClasses.length = 138 ∧ encoderClasses.Nodup := by
  decide +kernel

end KrakenASL
