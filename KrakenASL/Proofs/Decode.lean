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

/-- From a class's fixed bits and its table check: every encoding in the XML matching one of its
words is one of the class's. -/
theorem unique_of {w k c : BitVec 32} {cls : Cls} (hw : w &&& k = c)
    (ht : Encoding.all.all (fun enc => enc.mask &&& k &&& (enc.value ^^^ c) != 0 ||
      enc.name ∈ cls.encodings.map (·.name)) = true) :
    ∀ enc ∈ Encoding.all, enc.matches w → enc.name ∈ cls.encodings.map (·.name) := by
  intro enc henc hm
  have h := List.all_eq_true.mp ht enc henc
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  rcases h with h | h
  · rw [not_matches_of_fixed hw enc h] at hm
    exact absurd hm (by decide)
  · exact h

theorem decode_unique : DecodeUnique := by
  intro i val e he enc henc hm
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
  · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
  · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
  · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
  · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
  · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
  · simp only [List.mem_singleton] at he; subst he; simp [encoderClasses, Cls.name]
  · simp at he

end KrakenASL
