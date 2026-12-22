module

public import KrakenSDM.Proofs.Xmm

open Kraken.X64

/-!
# The spec's decoder on the encoder's VEX encodings

`decodeForm_run_vex`: for bytes laid out as `vexRow` lays them out (a `C5` or `C4` VEX prefix, the
opcode byte and the ModRM byte), `decodeForm` returns `Enc.decodeV`, with the context the VEX prefix
gives (`ctxV`), and leaves the state unchanged. In stages, as `decodeForm_run`: the prefixes
(`Decode_Prefixes_run_vex`, from `Decode_Two_Byte_VEX_Prefix_run` and
`Decode_Three_Byte_VEX_Prefix_run`), then the opcode and ModRM bytes (`decodeOpcode_run_ctx`,
`decodeModrm_run_ctx`). `vexRow_fits` says the encoder's VEX rows are laid out so, and
`Sdm.run_eq_vex` gives the spec's step on the encoder's fields (`Sdm.runAtV`). `matches_of_stepVex`
and `matches_of_faultVex` are `matches_of_stepWith` and `matches_of_faultWith` for VEX instructions.
The VEX instructions need AVX-512 (`AvxOperation.features`); under `Inv.avx512` the VEX exception
conditions are off (`vex_conds`) and `Write_XMM`/`Write_YMM` clear the register up to bit 511
(`Write_XMM_run_vex`, `Write_YMM_run`), as Kraken does.
-/

@[expose] public section

namespace KrakenSDM.Spec

/-- The context the spec's prefix decoder builds from a VEX prefix with fields `R`, `X`, `B`, `W`,
`vvvv`, `L` and `pp`, and no legacy prefix. -/
def ctxV (ds : Segment) (rr xx bb : Nat) (ww : Bool) (vv ll pp : Nat) : Instruction_Context :=
  { ctx0 ds with
    vex_prefix_present := true, rex_w := (Isa.bv 1 ww.toNat), rex_r3 := (Isa.bv 1 rr),
    rex_x3 := (Isa.bv 1 xx), rex_b3 := (Isa.bv 1 bb), vvvv := (Isa.bv 4 vv), vex_LL := (Isa.bv 2 ll),
    vex_pp := (Isa.bv 2 pp), operand_size := (if ww then 64 else if pp = 1 then 16 else 32), address_size := 64 }

/-- `ctxV` after an address-size prefix `67` if `asz` (32-bit addresses), else `ctxV`
(`ctxVA_false`). -/
def ctxVA (ds : Segment) (asz : Bool) (rr xx bb : Nat) (ww : Bool) (vv ll pp : Nat) : Instruction_Context :=
  { ctxV ds rr xx bb ww vv ll pp with asz_prefix_present := asz, address_size := if asz then 32 else 64 }

theorem ctxVA_false (ds : Segment) (rr xx bb : Nat) (ww : Bool) (vv ll pp : Nat) :
    ctxVA ds false rr xx bb ww vv ll pp = ctxV ds rr xx bb ww vv ll pp := rfl

/-- The context after the legacy prefixes the encoder puts before a VEX or EVEX prefix (a `67` if
`asz`, else none) and the address size they give. -/
def ctxA (ds : Segment) (asz : Bool) : Instruction_Context :=
  (ctxP ds false none 0 asz).set_address_size (if asz then 32 else 64)

theorem slice8_bv (x : UInt8) (lo w v : Nat) (h : x.toNat / 2 ^ lo % 2 ^ w = v) :
    Sliceable.slice (⟨8, x.toBitVec⟩ : Bits) (lo : Int) (w : Int) = Isa.bv w v := by
  rw [slice8, h]; rfl

theorem not_bv (n v : Nat) (h : v < 2 ^ n) : Logic.not (Isa.bv n v) = Isa.bv n (2 ^ n - 1 - v) := by
  show (⟨n, ~~~BitVec.ofNat n v⟩ : Bits) = ⟨n, BitVec.ofNat n (2 ^ n - 1 - v)⟩
  congr 1
  apply BitVec.eq_of_toNat_eq
  have hp := Nat.two_pow_pos n
  simp [BitVec.toNat_not, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (show 2 ^ n - 1 - v < 2 ^ n by omega)]

theorem bv_append_1 (l : Nat) (h : l < 2) : Isa.bv 1 0 ++ Isa.bv 1 l = Isa.bv 2 l := by
  rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl <;> decide

theorem Decode_Two_Byte_VEX_Prefix_run (σ : St) (h : Inv σ) (ds : Segment) (asz : Bool) (b1 : UInt8)
    (R V L pp : Nat) (hR : R ≤ 1) (hV : V < 16) (hL : L < 2) (hpp : pp < 4)
    (hb : b1.toNat = 128 * (1 - R) + 8 * (15 - V) + 4 * L + pp) :
    (Decode_Two_Byte_VEX_Prefix (ctxA ds asz) ⟨8, b1.toBitVec⟩).run σ =
      .ok ((ctxVA ds asz R 0 0 false V L pp, .Map_VEX_1), σ) := by
  have s7 : Sliceable.slice (⟨8, b1.toBitVec⟩ : Bits) (7 : Int) (1 : Int) = Isa.bv 1 (1 - R) :=
    slice8_bv b1 7 1 (1 - R) (by rw [hb]; omega)
  have s3 : Sliceable.slice (⟨8, b1.toBitVec⟩ : Bits) (3 : Int) (4 : Int) = Isa.bv 4 (15 - V) :=
    slice8_bv b1 3 4 (15 - V) (by rw [hb]; omega)
  have s2 : Sliceable.slice (⟨8, b1.toBitVec⟩ : Bits) (2 : Int) (1 : Int) = Isa.bv 1 L :=
    slice8_bv b1 2 1 L (by rw [hb]; omega)
  have s0 : Sliceable.slice (⟨8, b1.toBitVec⟩ : Bits) (0 : Int) (2 : Int) = Isa.bv 2 pp :=
    slice8_bv b1 0 2 pp (by rw [hb]; omega)
  have hp1 : (Isa.bv 2 pp = Isa.bv 2 1) ↔ pp = 1 := by
    rcases (by omega : pp = 0 ∨ pp = 1 ∨ pp = 2 ∨ pp = 3) with rfl | rfl | rfl | rfl <;> decide
  have n7 : Logic.not (Isa.bv 1 (1 - R)) = Isa.bv 1 R := by rw [not_bv 1 _ (by omega)]; congr 1; omega
  have n3 : Logic.not (Isa.bv 4 (15 - V)) = Isa.bv 4 V := by rw [not_bv 4 _ (by omega)]; congr 1; omega
  simp only [Decode_Two_Byte_VEX_Prefix, s7, s3, s2, s0, n7, n3, bv_append_1 L hL]
  simp [Check_Extended_Prefix_Conflicts, Operand_Size, In64 σ h.longMode.2 h.cs64, ctxA, ctxP, ctx0, ctxVA, ctxV,
    Logic.or,
    IsaEq.eq, checked, Instruction_Context.set_address_size, Instruction_Context.set_rex_w,
    Instruction_Context.set_rex_x3, Instruction_Context.set_rex_b3, Instruction_Context.set_vex_prefix_present,
    Instruction_Context.set_rex_r3, Instruction_Context.set_vvvv, Instruction_Context.set_vex_LL,
    Instruction_Context.set_vex_pp, Instruction_Context.set_operand_size, hp1]
  done


/-- The VEX map of an `mmmmm` field. -/
def vexMapOf : Nat → Instruction_Map
  | 1 => .Map_VEX_1
  | 2 => .Map_VEX_2
  | 3 => .Map_VEX_3
  | _ => .Map_Invalid

theorem Decode_Three_Byte_VEX_Prefix_run (σ : St) (h : Inv σ) (ds : Segment) (b1 b2 : UInt8) (R X B : Nat) (W : Bool)
    (V L pp mm : Nat) (hR : R ≤ 1) (hX : X ≤ 1) (hB : B ≤ 1) (hV : V < 16) (hL : L < 2) (hpp : pp < 4)
    (hmm : 1 ≤ mm ∧ mm ≤ 3)
    (hb1 : b1.toNat = 128 * (1 - R) + 64 * (1 - X) + 32 * (1 - B) + mm)
    (hb2 : b2.toNat = 128 * W.toNat + 8 * (15 - V) + 4 * L + pp) (asz : Bool) :
    (Decode_Three_Byte_VEX_Prefix (ctxA ds asz) ⟨8, b1.toBitVec⟩ ⟨8, b2.toBitVec⟩).run σ =
      .ok ((ctxVA ds asz R X B W V L pp, vexMapOf mm), σ) := by
  have hw : W.toNat ≤ 1 := Bool.toNat_le W
  have s7 : Sliceable.slice (⟨8, b1.toBitVec⟩ : Bits) (7 : Int) (1 : Int) = Isa.bv 1 (1 - R) :=
    slice8_bv b1 7 1 (1 - R) (by rw [hb1]; omega)
  have s6 : Sliceable.slice (⟨8, b1.toBitVec⟩ : Bits) (6 : Int) (1 : Int) = Isa.bv 1 (1 - X) :=
    slice8_bv b1 6 1 (1 - X) (by rw [hb1]; omega)
  have s5 : Sliceable.slice (⟨8, b1.toBitVec⟩ : Bits) (5 : Int) (1 : Int) = Isa.bv 1 (1 - B) :=
    slice8_bv b1 5 1 (1 - B) (by rw [hb1]; omega)
  have sm : Sliceable.slice (⟨8, b1.toBitVec⟩ : Bits) (0 : Int) (5 : Int) = Isa.bv 5 mm :=
    slice8_bv b1 0 5 mm (by rw [hb1]; omega)
  have t7 : Sliceable.slice (⟨8, b2.toBitVec⟩ : Bits) (7 : Int) (1 : Int) = Isa.bv 1 W.toNat :=
    slice8_bv b2 7 1 W.toNat (by rw [hb2]; omega)
  have t3 : Sliceable.slice (⟨8, b2.toBitVec⟩ : Bits) (3 : Int) (4 : Int) = Isa.bv 4 (15 - V) :=
    slice8_bv b2 3 4 (15 - V) (by rw [hb2]; omega)
  have t2 : Sliceable.slice (⟨8, b2.toBitVec⟩ : Bits) (2 : Int) (1 : Int) = Isa.bv 1 L :=
    slice8_bv b2 2 1 L (by rw [hb2]; omega)
  have t0 : Sliceable.slice (⟨8, b2.toBitVec⟩ : Bits) (0 : Int) (2 : Int) = Isa.bv 2 pp :=
    slice8_bv b2 0 2 pp (by rw [hb2]; omega)
  have hp1 : (Isa.bv 2 pp = Isa.bv 2 1) ↔ pp = 1 := by
    rcases (by omega : pp = 0 ∨ pp = 1 ∨ pp = 2 ∨ pp = 3) with rfl | rfl | rfl | rfl <;> decide
  have hw0 : (Isa.bv 1 W.toNat = Isa.bv 1 0) ↔ W = false := by cases W <;> decide
  have n7 : Logic.not (Isa.bv 1 (1 - R)) = Isa.bv 1 R := by rw [not_bv 1 _ (by omega)]; congr 1; omega
  have n6 : Logic.not (Isa.bv 1 (1 - X)) = Isa.bv 1 X := by rw [not_bv 1 _ (by omega)]; congr 1; omega
  have n5 : Logic.not (Isa.bv 1 (1 - B)) = Isa.bv 1 B := by rw [not_bv 1 _ (by omega)]; congr 1; omega
  have n3 : Logic.not (Isa.bv 4 (15 - V)) = Isa.bv 4 V := by rw [not_bv 4 _ (by omega)]; congr 1; omega
  simp only [Decode_Three_Byte_VEX_Prefix, s7, s6, s5, sm, t7, t3, t2, t0, n7, n6, n5, n3, bv_append_1 L hL]
  rcases (by omega : mm = 1 ∨ mm = 2 ∨ mm = 3) with rfl | rfl | rfl <;>
  simp (config := {decide := true}) [Check_Extended_Prefix_Conflicts, Operand_Size, In64 σ h.longMode.2 h.cs64, ctxA,
    ctxP, ctx0, ctxVA, ctxV, Logic.or,
    IsaEq.eq, checked, Instruction_Context.set_address_size, Instruction_Context.set_rex_w,
    Instruction_Context.set_rex_x3, Instruction_Context.set_rex_b3, Instruction_Context.set_vex_prefix_present,
    Instruction_Context.set_rex_r3, Instruction_Context.set_vvvv, Instruction_Context.set_vex_LL,
    Instruction_Context.set_vex_pp, Instruction_Context.set_operand_size, hp1, hw0, vexMapOf] <;>
  cases W <;> simp


/-- The legacy prefixes the encoder puts before a VEX or EVEX prefix (`Fields.aszBytes`): a `67` if
`asz`, else none. -/
theorem aszBytes_ok (f : Fields) : (∀ b ∈ f.aszBytes, encPrefix b) ∧ f.aszBytes.length ≤ 5 ∧
    f.aszBytes.contains 0x66 = false ∧ f.aszBytes.foldl repStep 0 = 0 ∧ f.aszBytes.contains 0x67 = f.asz := by
  unfold Fields.aszBytes; cases f.asz <;> simp [encPrefix, repStep]

/-- Fetches of bytes `a ++ b` at `ip`: those of `a` and the first byte of `b`, and those of `b` after
`a`. -/
theorem fetch_split (σ : St) (ip : Bits) (a b : List UInt8)
    (hf : ∀ k (hk : k < (a ++ b).length),
      (Mem_Fetch (ip + (k : Int)) 8).run σ = .ok (⟨8, (a ++ b)[k].toBitVec⟩, σ)) :
    (∀ k (hk : k < (a ++ b.take 1).length),
      (Mem_Fetch (ip + (k : Int)) 8).run σ = .ok (⟨8, (a ++ b.take 1)[k].toBitVec⟩, σ)) ∧
    ∀ j (hj : j < b.length),
      (Mem_Fetch (ip + (a.length : Int) + (j : Int)) 8).run σ = .ok (⟨8, b[j].toBitVec⟩, σ) := by
  refine ⟨fun k hk => ?_, fun j hj => ?_⟩
  · have hk' : k < (a ++ b).length := by simp at hk ⊢; omega
    rw [hf k hk']
    congr 3
    have hab : a ++ b = (a ++ b.take 1) ++ b.drop 1 := by rw [List.append_assoc, List.take_append_drop]
    simp only [hab, List.getElem_append_left hk]
  · rw [bits_add_add, show (a.length : Int) + (j : Int) = ((a.length + j : Nat) : Int) by push_cast; rfl,
      hf (a.length + j) (by simp; omega)]
    congr 3
    simp [List.getElem_append_right]

/-- The legacy prefix stage before a VEX or EVEX prefix starting with byte `x`: the encoder's
prefixes there (`Fields.aszBytes`) give `ctxP` with their `67`, and `x` follows them. -/
theorem Decode_Legacy_Prefixes_run_asz (σ : St) (h : Inv σ) (ip : Bits) (f : Fields) (x : UInt8)
    (hx : x.toNat ∉ legacyPrefixes) (hr : x.toNat / 16 ≠ 4)
    (hf : ∀ k (hk : k < (f.aszBytes ++ [x]).length),
      (Mem_Fetch (ip + (k : Int)) 8).run σ = .ok (⟨8, (f.aszBytes ++ [x])[k].toBitVec⟩, σ)) :
    (Decode_Legacy_Prefixes ip).run σ =
      .ok ((ctxP σ.ds false none 0 f.asz, ⟨8, x.toBitVec⟩, (f.aszBytes.length : Int)), σ) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := aszBytes_ok f
  have := Decode_Legacy_Prefixes_run σ h ip f.aszBytes h1 h2 false h3 0 h4 f.asz h5 none x hx hr (by simp)
    (by simpa [prefixBytes] using hf)
  simpa [prefixBytes] using this

theorem ctxA_mode64 (ds : Segment) (asz : Bool) :
    ((ctxP ds false none 0 asz).set_address_size (if asz then 32 else 64)).is_mode64 = true := rfl

theorem Decode_Prefixes_run_vex (σ : St) (h : Inv σ) (ip : Bits) (f : Fields) (v : VexFields)
    (hR : f.rexR ≤ 1) (hX : f.rexX ≤ 1) (hB : f.rexB ≤ 1) (hV : v.vvvv < 16) (hL : v.L < 2) (hpp : v.pp < 4)
    (hmm : 1 ≤ v.mmmmm ∧ v.mmmmm ≤ 3)
    (hf : ∀ k (hk : k < (f.aszBytes ++ f.vexBytes v).length),
      (Mem_Fetch (ip + (k : Int)) 8).run σ = .ok (⟨8, (f.aszBytes ++ f.vexBytes v)[k].toBitVec⟩, σ)) :
    (Decode_Prefixes ip).run σ =
      .ok ((ctxVA σ.ds f.asz f.rexR f.rexX f.rexB f.rexW v.vvvv v.L v.pp, vexMapOf v.mmmmm,
        ip + ((f.aszBytes ++ f.vexBytes v).length : Int)), σ) := by
  have hw : f.rexW.toNat ≤ 1 := Bool.toNat_le _
  obtain ⟨hpre, hpost⟩ := fetch_split σ ip _ _ hf
  unfold Fields.vexBytes at hpre hpost ⊢
  by_cases hc5 : f.rexX = 0 ∧ f.rexB = 0 ∧ f.rexW = false ∧ v.mmmmm = 1
  · simp only [hc5, and_self, ite_true] at hpre hpost ⊢
    obtain ⟨hx0, hb0, hw0, hm1⟩ := hc5
    have h1 := hpost 1 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h1
    rw [show ((1 : Nat) : Int) = 1 from rfl] at h1
    have hl := Decode_Legacy_Prefixes_run_asz σ h ip f 0xC5 (by decide) (by decide) hpre
    have hb1 := Decode_Two_Byte_VEX_Prefix_run σ h σ.ds f.asz
      (UInt8.ofNat (128 * (1 - f.rexR) + (8 * (15 - v.vvvv) + 4 * v.L + v.pp))) f.rexR v.vvvv v.L v.pp hR hV hL hpp
      (by rw [UInt8.toNat_ofNat']; omega)
    simp only [ctxA] at hb1
    simp only [Decode_Prefixes, run_bind, hl, Outcome.bind, Address_Size, ctxP_mode64, ctxP_asz, ite_true,
      run_pure, Fetch_Extended_Prefix_Bytes]
    have e62 : IsaEq.eq (⟨8, UInt8.toBitVec 197⟩ : Bits) (Isa.bv 8 98) = false := by decide
    have eC4 : IsaEq.eq (⟨8, UInt8.toBitVec 197⟩ : Bits) (Isa.bv 8 196) = false := by decide
    have eC5 : IsaEq.eq (⟨8, UInt8.toBitVec 197⟩ : Bits) (Isa.bv 8 197) = true := by decide
    simp only [e62, eC4, eC5, h1, Logic.and, Logic.or, Bool.false_eq_true, ite_false, ite_true,
      Bool.true_and, Bool.true_or, run_bind, run_pure, Outcome.bind, ctxA_mode64, hb1]
    rw [bits_add_add, bits_add_add]
    congr 3 <;> simp [vexMapOf]
  · simp only [hc5, ite_false] at hpre hpost ⊢
    have h1 := hpost 1 (by simp)
    have h2 := hpost 2 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h1 h2
    rw [show ((1 : Nat) : Int) = 1 from rfl] at h1
    rw [show ((2 : Nat) : Int) = 2 from rfl] at h2
    have hl := Decode_Legacy_Prefixes_run_asz σ h ip f 0xC4 (by decide) (by decide) hpre
    have hb := Decode_Three_Byte_VEX_Prefix_run σ h σ.ds
      (UInt8.ofNat (128 * (1 - f.rexR) + 64 * (1 - f.rexX) + 32 * (1 - f.rexB) + v.mmmmm))
      (UInt8.ofNat (128 * f.rexW.toNat + (8 * (15 - v.vvvv) + 4 * v.L + v.pp))) f.rexR f.rexX f.rexB f.rexW
      v.vvvv v.L v.pp v.mmmmm hR hX hB hV hL hpp hmm (by rw [UInt8.toNat_ofNat']; omega)
      (by rw [UInt8.toNat_ofNat']; omega) f.asz
    simp only [ctxA] at hb
    simp only [Decode_Prefixes, run_bind, hl, Outcome.bind, Address_Size, ctxP_mode64, ctxP_asz, ite_true,
      run_pure, Fetch_Extended_Prefix_Bytes]
    have e62 : IsaEq.eq (⟨8, UInt8.toBitVec 196⟩ : Bits) (Isa.bv 8 98) = false := by decide
    have eC4 : IsaEq.eq (⟨8, UInt8.toBitVec 196⟩ : Bits) (Isa.bv 8 196) = true := by decide
    simp only [e62, eC4, h1, h2, Logic.and, Logic.or, Bool.false_eq_true, ite_false, ite_true,
      Bool.true_and, Bool.true_or, run_bind, run_pure, Outcome.bind, ctxA_mode64, hb]
    rw [bits_add_add, bits_add_add]
    congr 3 <;> simp [vexMapOf]


/-- What `decodeForm` returns for a VEX encoding `e` with VEX fields `v` at `pc`
(`decodeForm_run_vex`): `Enc.decode`, with the context the VEX prefix gives. -/
def Enc.decodeV (e : Enc) (v : VexFields) (pc : BitVec 64) (ds : Segment) : Decode :=
  { e.decode pc ds with
    context := ctxV ds e.fields.rexR e.fields.rexX e.fields.rexB e.fields.rexW v.vvvv v.L v.pp }

/-- An encoder's fields with a VEX prefix agree with VEX form `form`'s encoding string and operand
size `os`. -/
structure FitsV (form : FormName) (f : Fields) (v : VexFields) (os : Int) : Prop where
  vex : f.vex = some v
  r : f.rexR ≤ 1
  x : f.rexX ≤ 1
  b : f.rexB ≤ 1
  vvvv : v.vvvv < 16
  l : v.L < 2
  pp : v.pp = ppOf form.encoding.mandatoryPrefix
  ppLt : v.pp < 4
  map : 1 ≤ v.mmmmm ∧ v.mmmmm ≤ 3 ∧ vexMapOf v.mmmmm = form.encoding.map
  /-- The form's `L`, `W` and (no) `z`. -/
  vform : ∃ vf, form.encoding.vex = some vf ∧ (∀ l, vf.L = some l → v.L = l) ∧
    (∀ w, vf.W = some w → f.rexW = w) ∧ vf.z = none
  opcode : f.opcode = [UInt8.ofNat form.encoding.opcode] ∧ form.encoding.opcode < 256 ∧ form.encoding.plusR = false
  modrmB : ∀ m r rm, f.modrm = some (m, r, rm) → m < 4 ∧ r < 8 ∧ rm < 8
  modrm : match form.encoding.modrm with
    | none => f.modrm = none
    | some none => f.modrm.isSome
    | some (some n) => ∃ m rm, f.modrm = some (m, n, rm)
  mem : ∀ m r rm, f.modrm = some (m, r, rm) → (m = 3 ↔ form.encoding.memory = false)
  size : form.encoding.sizeFor (if f.rexW then 64 else if v.pp = 1 then 16 else 32) = os

theorem ppOf_lt (p : Option Nat) (h : p = none ∨ p = some 0x66 ∨ p = some 0xF2 ∨ p = some 0xF3) : ppOf p < 4 := by
  rcases h with rfl | rfl | rfl | rfl <;> decide

/-- `decodeModrm` with any context `c`, for an encoding whose opcode byte is at `pc + n`. -/
theorem decodeModrm_run_ctx (e : Enc) (enc : FormEncoding) (c : Instruction_Context) (pc : BitVec 64) (σ : St)
    (n : Nat) (hmodB : ∀ m r rm, e.fields.modrm = some (m, r, rm) → m < 4 ∧ r < 8 ∧ rm < 8)
    (hmod : match enc.modrm with
      | none => e.fields.modrm = none
      | some none => e.fields.modrm.isSome
      | some (some n) => ∃ m rm, e.fields.modrm = some (m, n, rm))
    (hmem : ∀ m r rm, e.fields.modrm = some (m, r, rm) → (m = 3 ↔ enc.memory = false))
    (hip : e.ipOffset = n + 1 + e.fields.modrmBytes.length)
    (hfm : ∀ m r rm, e.fields.modrm = some (m, r, rm) →
      (Mem_Fetch (⟨64, pc + BitVec.ofNat 64 (n + 1)⟩ : Bits) 8).run σ = .ok (⟨8, (modrmByte m r rm).toBitVec⟩, σ))
    (as : Int) :
    (decodeModrm enc c (Isa.bv 8 (e.fields.opcode.getLast?.getD 0).toNat)
      ⟨64, pc + BitVec.ofNat 64 (n + 1)⟩ e.operandSize as).run σ =
      .ok ({ e.decode pc σ.ds with context := c, address_size := as }, σ) := by
  unfold decodeModrm
  cases hmd : enc.modrm with
  | none =>
    rw [hmd] at hmod
    have hip' : e.ipOffset = n + 1 := by simp [hip, Fields.modrmBytes, hmod]
    simp [Enc.decode, hmod, hip', Isa.bv]
  | some d =>
    rw [hmd] at hmod
    obtain ⟨m, r, rm, hmr⟩ : ∃ m r rm, e.fields.modrm = some (m, r, rm) := by
      cases d with
      | none => obtain ⟨⟨m, r, rm⟩, hh⟩ := Option.isSome_iff_exists.mp hmod; exact ⟨m, r, rm, hh⟩
      | some n => obtain ⟨m, rm, hh⟩ := hmod; exact ⟨m, n, rm, hh⟩
    obtain ⟨hm4, hr8, hrm8⟩ := hmodB m r rm hmr
    have hip' : e.ipOffset = n + 1 + 1 := by simp [hip, Fields.modrmBytes, hmr]
    obtain ⟨s6, s3, s0⟩ := modrm_slices m r rm hm4 hr8 hrm8
    simp only [run_bind, hfm m r rm hmr, Outcome.bind, s6, s3, s0]
    have hkind : ((modrmByte m r rm).toNat >>> 6 % 4 != 3) = enc.memory := by
      have hm' : (modrmByte m r rm).toNat >>> 6 % 4 = m := by
        simp only [modrmByte]; rw [UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow]; omega
      have hk := hmem m r rm hmr
      rw [hm']; cases hme : enc.memory <;> simp_all
    have hipb : (⟨64, pc + BitVec.ofNat 64 (n + 1)⟩ : Bits) + (1 : Int) = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := by
      rw [hip', show ((1 : Int)) = ((1 : Nat) : Int) from rfl, bits64_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    cases d with
    | none =>
      simp [hkind, hipb, Enc.decode, hmr]
    | some k =>
      obtain ⟨m', rm', hh⟩ := hmod
      rw [hmr] at hh; cases hh
      have hr : (modrmByte m r rm).toNat >>> 3 % 8 = r := by
        simp only [modrmByte]; rw [UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow]; omega
      simp [hkind, hr, hipb, Enc.decode, hmr]


/-- `decodeOpcode` with any context `c` whose operand size gives `e`'s, for an encoding whose opcode
byte `b` is at `pc + n` and matches a form without `+r`; the address size is `c`'s. -/
theorem decodeOpcode_run_ctx (e : Enc) (enc : FormEncoding) (c : Instruction_Context) (pc : BitVec 64) (σ : St)
    (n : Nat) (b : Nat) (h256 : b < 256) (hplus : enc.plusR = false) (hb : b = enc.opcode)
    (hlast : e.fields.opcode.getLast? = some (UInt8.ofNat b))
    (hsize : enc.operandSize.getD (if enc.default64 && c.operand_size == 32 then 64 else c.operand_size) =
      e.operandSize)
    (hmodB : ∀ m r rm, e.fields.modrm = some (m, r, rm) → m < 4 ∧ r < 8 ∧ rm < 8)
    (hmod : match enc.modrm with
      | none => e.fields.modrm = none
      | some none => e.fields.modrm.isSome
      | some (some n) => ∃ m rm, e.fields.modrm = some (m, n, rm))
    (hmem : ∀ m r rm, e.fields.modrm = some (m, r, rm) → (m = 3 ↔ enc.memory = false))
    (hfo : (Mem_Fetch (⟨64, pc + BitVec.ofNat 64 n⟩ : Bits) 8).run σ = .ok (⟨8, (UInt8.ofNat b).toBitVec⟩, σ))
    (hip : e.ipOffset = n + 1 + e.fields.modrmBytes.length)
    (hfm : ∀ m r rm, e.fields.modrm = some (m, r, rm) →
      (Mem_Fetch (⟨64, pc + BitVec.ofNat 64 (n + 1)⟩ : Bits) 8).run σ = .ok (⟨8, (modrmByte m r rm).toBitVec⟩, σ)) :
    (decodeOpcode enc c ⟨64, pc + BitVec.ofNat 64 n⟩).run σ =
      .ok ({ e.decode pc σ.ds with context := c, address_size := c.address_size }, σ) := by
  subst hb
  have hopn : (UInt8.ofNat enc.opcode).toBitVec.toNat = enc.opcode := by
    simp only [UInt8.toNat_toBitVec]; rw [UInt8.toNat_ofNat']; omega
  have hob : (⟨8, (UInt8.ofNat enc.opcode).toBitVec⟩ : Bits) = Isa.bv 8 (e.fields.opcode.getLast?.getD 0).toNat := by
    rw [hlast, Option.getD_some, UInt8.toNat_ofNat', Nat.mod_eq_of_lt h256]
    simp only [Isa.bv, Bits.mk_inj]
    apply BitVec.eq_of_toNat_eq; rw [hopn]; simp; omega
  have hip1 : (⟨64, pc + BitVec.ofNat 64 n⟩ : Bits) + (1 : Int) = ⟨64, pc + BitVec.ofNat 64 (n + 1)⟩ := by
    rw [show ((1 : Int)) = ((1 : Nat) : Int) from rfl, bits64_add, BitVec.add_assoc, ← BitVec.ofNat_add]
  unfold decodeOpcode
  simp only [run_bind, hfo, Outcome.bind, hopn, hplus, beq_self_eq_true, Bool.false_eq_true, ite_false,
    ite_true]
  rw [hip1, hsize, hob]
  exact decodeModrm_run_ctx e enc c pc σ n hmodB hmod hmem hip hfm _


theorem vexBytes_length (f : Fields) (v : VexFields) : (f.vexBytes v).length ≤ 3 := by
  unfold Fields.vexBytes; split <;> simp

/-- What `decodeForm` returns for a VEX encoding `e` with VEX fields `v` at `pc`, with or without a
`67` (`decodeForm_run_vex`): `Enc.decodeV` with the address size the prefixes give (`ctxVA`). -/
def Enc.decodeVA (e : Enc) (v : VexFields) (pc : BitVec 64) (ds : Segment) : Decode :=
  { e.decode pc ds with
    context := ctxVA ds e.fields.asz e.fields.rexR e.fields.rexX e.fields.rexB e.fields.rexW v.vvvv v.L v.pp,
    address_size := e.addressSize }

theorem Enc.decodeVA_of_asz (e : Enc) (v : VexFields) (pc : BitVec 64) (ds : Segment) (h : e.fields.asz = false) :
    e.decodeVA v pc ds = e.decodeV v pc ds := by
  simp only [Enc.decodeVA, Enc.decodeV, Enc.addressSize, h, ctxVA_false]; rfl

/-- `decodeForm` on the encoder's bytes for a VEX encoding: a `67` if `asz` (`Fields.aszBytes`), the VEX
prefix, the opcode byte and the ModRM byte. -/
theorem decodeForm_run_vex (e : Enc) (p : Std.Rco Int64) (σ : St) (h : Inv σ) (hp : Placed e p σ)
    (hrip : σ.rip = p.lower.toBitVec) (v : VexFields) (hfits : FitsV e.form e.fields v e.operandSize)
    (rest : List UInt8)
    (hbytes : e.bytes = e.fields.aszBytes ++ e.fields.vexBytes v ++ e.fields.opcode ++ e.fields.modrmBytes ++ rest)
    (hip : e.ipOffset = (e.fields.aszBytes ++ e.fields.vexBytes v ++ e.fields.opcode ++ e.fields.modrmBytes).length) :
    (decodeForm e.form).run σ = .ok (e.decodeVA v p.lower.toBitVec σ.ds, σ) := by
  obtain ⟨hop, h256, hplus⟩ := hfits.opcode
  obtain ⟨vf, hvf, hL, hW, hz⟩ := hfits.vform
  obtain ⟨hm1, hm3, hmap⟩ := hfits.map
  have hvl := vexBytes_length e.fields v
  have hal : e.fields.aszBytes.length ≤ 1 := by unfold Fields.aszBytes; split <;> simp
  have hml : e.fields.modrmBytes.length ≤ 1 := by
    cases hm : e.fields.modrm <;> simp [Fields.modrmBytes, hm]
  have hfk : ∀ k (hk : k < (e.fields.aszBytes ++ e.fields.vexBytes v ++ e.fields.opcode ++ e.fields.modrmBytes).length),
      (Mem_Fetch ((⟨64, p.lower.toBitVec⟩ : Bits) + (k : Int)) 8).run σ =
        .ok (⟨8, (e.fields.aszBytes ++ e.fields.vexBytes v ++ e.fields.opcode ++ e.fields.modrmBytes)[k].toBitVec⟩, σ) := by
    intro k hk
    have hk' : k < e.bytes.length := by rw [hbytes]; simp only [List.length_append] at hk ⊢; omega
    rw [fetch_byte e p σ h hp hrip k hk' (by simp only [List.length_append, hop, List.length_singleton] at hk; omega)]
    congr 3
    simp only [hbytes]
    rw [List.getElem_append_left (by simp at hk ⊢; omega)]
  have hdp := Decode_Prefixes_run_vex σ h ⟨64, p.lower.toBitVec⟩ e.fields v hfits.r hfits.x hfits.b hfits.vvvv
    hfits.l hfits.ppLt ⟨hm1, hm3⟩ (fun k hk => by
      rw [hfk k (by simp at hk ⊢; omega)]
      congr 3
      simp only [List.append_assoc (e.fields.aszBytes ++ e.fields.vexBytes v) e.fields.opcode e.fields.modrmBytes,
        List.getElem_append_left hk])
  have hpp : ((Isa.bv 2 v.pp).v.toNat == ppOf e.form.encoding.mandatoryPrefix) = true := by
    have := hfits.ppLt; rw [← hfits.pp]; simp [Isa.bv, Nat.mod_eq_of_lt (show v.pp < 2 ^ 2 by omega)]
  simp only [decodeForm, run_bind, RIP, run_get, run_pure, Outcome.bind, hrip, hdp, hmap, beq_self_eq_true,
    ite_true, hvf]
  generalize hc : ctxVA σ.ds e.fields.asz e.fields.rexR e.fields.rexX e.fields.rexB e.fields.rexW v.vvvv v.L v.pp = c
  have hc1 : c.vex_prefix_present = true := by rw [← hc]; rfl
  have hc2 : c.vex_pp = Isa.bv 2 v.pp := by rw [← hc]; rfl
  have hc3 : c.vex_LL.v.toNat = v.L := by
    rw [← hc]; have := hfits.l; simp [ctxVA, ctxV, Isa.bv, Nat.mod_eq_of_lt (show v.L < 2 ^ 2 by omega)]
  have hc4 : c.rex_w.v.toNat = e.fields.rexW.toNat := by rw [← hc]; cases e.fields.rexW <;> rfl
  have hc6 : e.form.encoding.operandSize.getD (if e.form.encoding.default64 && c.operand_size == 32 then 64
      else c.operand_size) = e.operandSize := by rw [← hc]; exact hfits.size
  simp only [hc1, Bool.true_or, ite_true, hz]
  have hrest : (decodeOpcode e.form.encoding c ⟨64, p.lower.toBitVec + BitVec.ofNat 64 (e.fields.aszBytes ++ e.fields.vexBytes v).length⟩).run σ
      = .ok (e.decodeVA v p.lower.toBitVec σ.ds, σ) := by
    have hlen := hfk (e.fields.aszBytes ++ e.fields.vexBytes v).length (by simp [hop])
    have hfo : (Mem_Fetch (⟨64, p.lower.toBitVec + BitVec.ofNat 64 (e.fields.aszBytes ++ e.fields.vexBytes v).length⟩ : Bits) 8).run σ =
        .ok (⟨8, (UInt8.ofNat e.form.encoding.opcode).toBitVec⟩, σ) := by
      rw [← bits64_add, hlen]; simp [hop, List.getElem_append_right]
    have hfm : ∀ m r rm, e.fields.modrm = some (m, r, rm) →
        (Mem_Fetch (⟨64, p.lower.toBitVec + BitVec.ofNat 64 ((e.fields.aszBytes ++ e.fields.vexBytes v).length + 1)⟩ : Bits) 8).run σ =
          .ok (⟨8, (modrmByte m r rm).toBitVec⟩, σ) := by
      intro m r rm hmr
      have hmb : e.fields.modrmBytes = [modrmByte m r rm] := by simp [Fields.modrmBytes, hmr, modrmByte]
      rw [← bits64_add, hfk _ (by simp [hop, hmb]; omega)]
      have hidx : e.fields.aszBytes ++ e.fields.vexBytes v ++ e.fields.opcode ++ e.fields.modrmBytes =
          (e.fields.aszBytes ++ e.fields.vexBytes v) ++ [UInt8.ofNat e.form.encoding.opcode, modrmByte m r rm] := by
        simp [hop, hmb]
      simp only [hidx]
      rw [List.getElem_append_right (by simp)]
      simp
    rw [decodeOpcode_run_ctx e e.form.encoding c p.lower.toBitVec σ _ e.form.encoding.opcode h256 hplus rfl
      (by simp [hop]) hc6 hfits.modrmB hfits.modrm hfits.mem hfo (by rw [hip, hop]; simp; omega) hfm, ← hc]
    rfl
  have hpp' : (c.vex_pp.v.toNat == ppOf e.form.encoding.mandatoryPrefix) = true := by rw [hc2]; exact hpp
  have hL' : ∀ l, vf.L = some l → (c.vex_LL.v.toNat == l) = true := fun l hl => by simp [hc3, hL l hl]
  have hW' : ∀ w, vf.W = some w → (c.rex_w.v.toNat == w.toNat) = true := fun w hw => by simp [hc4, hW w hw]
  rw [bits64_add]
  cases hl : vf.L <;> cases hw : vf.W
  · simp only [hpp', ite_true]; exact hrest
  · simp only [hpp', hW' _ hw, ite_true]; exact hrest
  · simp only [hpp', hL' _ hl, ite_true]; exact hrest
  · simp only [hpp', hL' _ hl, hW' _ hw, ite_true]; exact hrest


/-- What `vexRow` needs of a form's encoding string: a VEX form (with no `z`) in map `0F`, `0F 38` or
`0F 3A`, a 128- or 256-bit (or `LIG`) vector length, a single opcode byte without `+r`, and a `66`,
`F2` or `F3` mandatory prefix or none. -/
def FormEncoding.vexOk (enc : FormEncoding) : Bool :=
  match enc.vex with
  | some vf => vf.z == none && (vf.L == none || vf.L == some 0 || vf.L == some 1) && 1 ≤ vexMap enc.map &&
      vexMap enc.map ≤ 3 && vexMapOf (vexMap enc.map) == enc.map && enc.opcode < 256 && !enc.plusR &&
      ppOf enc.mandatoryPrefix < 4
  | none => false

/-- The VEX fields `vexRow form vvvv` emits. -/
def vexFieldsOf (form : FormName) (vvvv : Nat) : VexFields :=
  { mmmmm := vexMap form.encoding.map, L := ((form.encoding.vex.getD { L := none, W := none, z := none }).L.getD 0),
    pp := ppOf form.encoding.mandatoryPrefix, vvvv }

/-- A `vexRow`'s encodings, with a `67` if `a`, fit its form, laid out as `decodeForm_run_vex` needs. -/
theorem vexRow_fits (val : Val) (wide : Bool) (form : FormName) (vvvv : Nat) (ps : List Place) (a : Bool) (e : Enc)
    (h : ((vexRow form vvvv ps).withAsz a).encode val wide = some e) (hok : form.encoding.vexOk = true) (hvv : vvvv < 16)
    (hps : ∀ p ∈ ps, p.ok) (hpr : ps.any Place.isOpReg = false)
    (hm : Covers form.encoding.modrm ((form.digits ++ ps).foldl Place.shape none))
    (hk : form.encoding.modrm.isSome → ps.foldl Place.kind none = some form.encoding.memory) :
    ∃ rest, FitsV e.form e.fields (vexFieldsOf form vvvv) e.operandSize ∧
      e.bytes = e.fields.aszBytes ++ e.fields.vexBytes (vexFieldsOf form vvvv) ++ e.fields.opcode ++
        e.fields.modrmBytes ++ rest ∧
      e.ipOffset = (e.fields.aszBytes ++ e.fields.vexBytes (vexFieldsOf form vvvv) ++ e.fields.opcode ++
        e.fields.modrmBytes).length ∧ e.fields.asz = a := by
  obtain ⟨vf, hvf⟩ : ∃ vf, form.encoding.vex = some vf := by
    cases hv : form.encoding.vex with
    | none => simp [FormEncoding.vexOk, hv] at hok
    | some vf => exact ⟨vf, rfl⟩
  simp only [FormEncoding.vexOk, hvf, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hz, hL⟩, hm1⟩, hm3⟩, hmap⟩, h256⟩, hplus⟩, hpp⟩ := hok
  have hdig : ∀ p ∈ form.digits, p.ok := by
    have hv := FormName.valid form
    intro p hp
    simp only [FormName.digits] at hp
    split at hp
    · rename_i n hn
      simp only [List.mem_singleton] at hp; subst hp
      simp only [FormEncoding.valid, hn] at hv
      show n < 8
      cases hesc : escOf form.encoding.map <;> simp only [hesc, Bool.and_eq_true, decide_eq_true_eq] at hv <;>
        exact hv.2
    · exact absurd hp List.not_mem_nil
  simp only [Row.encode] at h
  obtain ⟨f, hf, hfin⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rex, hrex, hform, hfld, hos, hb, hip⟩ := finish_layout f _ _ e hfin
  have hbase : ((vexRow form vvvv ps).withAsz a).base.vex = some (vexFieldsOf form vvvv) := rfl
  obtain ⟨-, hpa, -, hpv⟩ := foldlM_pre val wide _ _ f hf
  have hfv : f.vex = some (vexFieldsOf form vvvv) := hpv.trans hbase
  have hpre : f.prefix rex = f.aszBytes ++ f.vexBytes (vexFieldsOf form vvvv) := Fields.prefix_vex f rex _ hfv
  obtain ⟨hg, ho, -, hw, hmo, hkd⟩ :=
    foldlM_good val wide ((vexRow form vvvv ps).withAsz a).places ((vexRow form vvvv ps).withAsz a).base f none none
      (fun p hp => by
        simp only [vexRow, Row.withAsz, List.mem_append] at hp
        rcases hp with hp | hp
        · exact hdig p hp
        · exact hps p hp)
      ⟨⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩, fun _ _ _ h => nomatch h⟩ rfl (by simp [KindAbs, vexRow, Row.withAsz]) hf
  have h' : ModrmAbs form.encoding.modrm f.modrm := ModrmAbs.of_covers _ _ _ hm hmo
  have hop : f.opcode = [UInt8.ofNat form.encoding.opcode] := by
    rw [ho]; simp only [vexRow, Row.withAsz]
    exact opcode_fold_none _ _ (by rw [FormName.isOpReg_digits]; exact hpr)
  rw [hform, hfld, hos, show ((vexRow form vvvv ps).withAsz a).form = form from rfl]
  refine ⟨f.tail ++ f.imm, ⟨hfv, hg.bits.r, hg.bits.x, hg.bits.b, hvv, ?_, rfl, hpp, ⟨hm1, hm3, hmap⟩,
    ⟨vf, hvf, ?_, ?_, hz⟩, ⟨hop, h256, hplus⟩, hg.modrmB, ?_, ?_, ?_⟩, by rw [hb, hpre], by rw [hip, hpre], hpa⟩
  · simp only [vexFieldsOf, hvf, Option.getD_some]; rcases hL with (hl | hl) | hl <;> simp [hl]
  · intro l hl; simp [vexFieldsOf, hvf, hl]
  · intro w hw'; rw [hw]; simp [vexRow, Row.withAsz, hvf, hw']
  · revert h'; cases form.encoding.modrm with
    | none => exact id
    | some x => cases x <;> exact id
  · intro m rg rm hmr
    have hsome : form.encoding.modrm.isSome := by
      revert h'; cases form.encoding.modrm with
      | none => intro h'; simp [ModrmAbs, hmr] at h'
      | some x => intro _; rfl
    obtain ⟨mo, r', rm', hm', hiff⟩ := hkd _ (by simp only [vexRow, Row.withAsz, FormName.kind_digits]; exact hk hsome)
    rw [hmr] at hm'; cases hm'; exact hiff
  · rw [hw]; rfl

/-- The VEX fields of an encoding (default ones for a legacy encoding, where they are not used). -/
def Enc.vexF (e : Enc) : VexFields := e.fields.vex.getD { mmmmm := 0, L := 0, pp := 0, vvvv := 0 }

/-- An encoding laid out as `decodeForm_run_vex` needs: a VEX encoding that fits its form, with a
`67` if `asz` (32-bit addresses). -/
def VexLayoutA (e : Enc) : Prop :=
  ∃ rest, FitsV e.form e.fields e.vexF e.operandSize ∧
    e.bytes = e.fields.aszBytes ++ e.fields.vexBytes e.vexF ++ e.fields.opcode ++ e.fields.modrmBytes ++ rest ∧
    e.ipOffset = (e.fields.aszBytes ++ e.fields.vexBytes e.vexF ++ e.fields.opcode ++ e.fields.modrmBytes).length

/-- `VexLayoutA` without a `67` (64-bit addresses). -/
def VexLayout (e : Enc) : Prop :=
  ∃ rest, FitsV e.form e.fields e.vexF e.operandSize ∧
    e.bytes = e.fields.aszBytes ++ e.fields.vexBytes e.vexF ++ e.fields.opcode ++ e.fields.modrmBytes ++ rest ∧
    e.ipOffset = (e.fields.aszBytes ++ e.fields.vexBytes e.vexF ++ e.fields.opcode ++ e.fields.modrmBytes).length ∧
    e.fields.asz = false

theorem VexLayout.toA {e : Enc} (h : VexLayout e) : VexLayoutA e :=
  let ⟨rest, h1, h2, h3, _⟩ := h; ⟨rest, h1, h2, h3⟩

/-- A `vexRow`'s encodings with a `67` if `a` are laid out as `decodeForm_run_vex` needs. -/
theorem vexRow_layoutA (val : Val) (wide : Bool) (form : FormName) (vvvv : Nat) (ps : List Place) (a : Bool) (e : Enc)
    (h : ((vexRow form vvvv ps).withAsz a).encode val wide = some e) (hok : form.encoding.vexOk = true) (hvv : vvvv < 16)
    (hps : ∀ p ∈ ps, p.ok) (hpr : ps.any Place.isOpReg = false)
    (hm : Covers form.encoding.modrm ((form.digits ++ ps).foldl Place.shape none))
    (hk : form.encoding.modrm.isSome → ps.foldl Place.kind none = some form.encoding.memory) :
    VexLayoutA e ∧ e.fields.asz = a := by
  obtain ⟨rest, hf, hb, hi, ha⟩ := vexRow_fits val wide form vvvv ps a e h hok hvv hps hpr hm hk
  have hv : e.vexF = vexFieldsOf form vvvv := by simp [Enc.vexF, hf.vex]
  exact ⟨⟨rest, hv ▸ hf, hv ▸ hb, hv ▸ hi⟩, ha⟩

/-- A `vexRow`'s encodings are laid out as `decodeForm_run_vex` needs. -/
theorem vexRow_layout (val : Val) (wide : Bool) (form : FormName) (vvvv : Nat) (ps : List Place) (e : Enc)
    (h : (vexRow form vvvv ps).encode val wide = some e) (hok : form.encoding.vexOk = true) (hvv : vvvv < 16)
    (hps : ∀ p ∈ ps, p.ok) (hpr : ps.any Place.isOpReg = false)
    (hm : Covers form.encoding.modrm ((form.digits ++ ps).foldl Place.shape none))
    (hk : form.encoding.modrm.isSome → ps.foldl Place.kind none = some form.encoding.memory) : VexLayout e := by
  obtain ⟨⟨rest, hf, hb, hi⟩, ha⟩ := vexRow_layoutA val wide form vvvv ps false e h hok hvv hps hpr hm hk
  exact ⟨rest, hf, hb, hi, ha⟩

/-- The spec's step with the decoder's outputs given by a VEX encoding `e`'s fields, with or without
a `67`. -/
def Sdm.runAtVA (e : Enc) (pc : BitVec 64) (σ : St) : Outcome (Unit × St) :=
  (step (e.form.run (e.decodeVA e.vexF pc σ.ds))).run σ

/-- The spec's step with the decoder's outputs given by a VEX encoding `e`'s fields, without a `67`. -/
def Sdm.runAtV (e : Enc) (pc : BitVec 64) (σ : St) : Outcome (Unit × St) :=
  (step (e.form.run (e.decodeV e.vexF pc σ.ds))).run σ

theorem Sdm.runAtVA_of_asz (e : Enc) (pc : BitVec 64) (σ : St) (h : e.fields.asz = false) :
    Sdm.runAtVA e pc σ = Sdm.runAtV e pc σ := by
  simp only [Sdm.runAtVA, Sdm.runAtV, Enc.decodeVA_of_asz _ _ _ _ h]

/-- For a VEX encoding, with or without a `67`, the spec's step is the form run on the encoder's
fields. -/
theorem Sdm.run_eq_vexA (e : Enc) (p : Std.Rco Int64) (σ : St) (h : Inv σ) (hp : Placed e p σ)
    (hrip : σ.rip = p.lower.toBitVec) (hl : VexLayoutA e) : Sdm.run e σ = Sdm.runAtVA e p.lower.toBitVec σ := by
  obtain ⟨rest, hfits, hbytes, hip⟩ := hl
  have hd := decodeForm_run_vex e p (resetStep σ) (Inv_resetStep σ h) ⟨hp.1, hp.2, hp.3⟩ hrip e.vexF hfits rest
    hbytes hip
  simp only [Sdm.run, Sdm.runAtVA, step, run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hd]
  rfl

/-- For a VEX encoding, the spec's step is the form run on the encoder's fields. -/
theorem Sdm.run_eq_vex (e : Enc) (p : Std.Rco Int64) (σ : St) (h : Inv σ) (hp : Placed e p σ)
    (hrip : σ.rip = p.lower.toBitVec) (hl : VexLayout e) : Sdm.run e σ = Sdm.runAtV e p.lower.toBitVec σ := by
  obtain ⟨rest, h1, h2, h3, h4⟩ := hl
  rw [Sdm.run_eq_vexA e p σ h hp hrip ⟨rest, h1, h2, h3⟩, Sdm.runAtVA_of_asz _ _ _ h4]

/-- What the effective-address lemmas need of the context of a VEX encoding, with or without a `67`. -/
theorem MemCtx.ofEncVA (e : Enc) (v : VexFields) (pc : BitVec 64) (ds : Segment) :
    MemCtx (e.decodeVA v pc ds).context e.fields.rexB e.fields.rexX :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `Effective_Address` reads none of the context fields a VEX prefix sets. -/
theorem Effective_Address_vexctx (c : Instruction_Context) (a rx o : Bool) (v L pp w : Bits) (os rp : Int)
    (md rm : Bits) (ip : Bits) :
    Effective_Address 64 { c with
        vex_prefix_present := a, vvvv := v, vex_LL := L, vex_pp := pp, rex_w := w,
        operand_size := os, osz_prefix_present := o, rep_prefix := rp, rex_prefix_present := rx } md rm 1 ip =
      Effective_Address 64 c md rm 1 ip := rfl

/-- The effective address of a VEX encoding is the one `ea_mem_at` computes with the legacy context. -/
theorem EAIs_vex (σ : St) (e : Enc) (v : VexFields) (pc : BitVec 64) (ds : Segment) (md rm : Nat)
    (ip nip upper addr : BitVec 64) (u : Bool) (h : EAIs σ (e.decode pc ds).context md rm ip nip upper addr u) :
    EAIs σ (e.decodeV v pc ds).context md rm ip nip upper addr u := by
  obtain ⟨ea, seg, r, hE, hs, hH⟩ := h
  refine ⟨ea, seg, r, ?_, hs, hH⟩
  have hc : (e.decodeV v pc ds).context = { (e.decode pc ds).context with
      vex_prefix_present := true, vvvv := Isa.bv 4 v.vvvv, vex_LL := Isa.bv 2 v.L, vex_pp := Isa.bv 2 v.pp,
      rex_w := Isa.bv 1 e.fields.rexW.toNat,
      operand_size := (if e.fields.rexW then 64 else if v.pp = 1 then 16 else 32), osz_prefix_present := false,
      rep_prefix := 0, rex_prefix_present := false } := rfl
  rw [hc, Effective_Address_vexctx]
  exact hE

/-- What `Inv.avx512` gives: `CR4.OSXSAVE` and the `XCR0` components Kraken's VEX writes assume. -/
def VexOn (σ : St) : Prop := σ.cr4.getLsbD 18 ∧ σ.xcr0 &&& 0xE7 = 0xE7

/-- A VEX instruction needs AVX-512, so its theorem may assume `VexOn`. -/
theorem vex_feature {a : Width} {w : AvxWidth} (op : AvxOperation w) (hop : op.features = { avx512 := true }) :
    ∀ F : Features, (Instr.avx a w op).features ≤ F → ∀ σ, Inv σ F → VexOn σ :=
  fun _ hF _ h => h.avx512 (hF.1 (by simp [Instr.features, hop]))

theorem xcr0_bit (x : BitVec 64) (hx : x &&& 0xE7 = 0xE7) (i : Nat) (hi : i ∈ [0, 1, 2, 5, 6, 7]) :
    x.getLsbD i = true := by
  have := congrArg (·.getLsbD i) hx
  simp only [BitVec.getLsbD_and] at this
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all

/-- Under `VexOn`, the VEX forms' conditions do not fault: 64-bit mode is neither real-address nor
virtual-8086 mode, `CR4.OSXSAVE` is set, and `XCR0` enables the SSE and AVX state. -/
theorem vex_conds (σ : St) (h : Inv σ) (hv : VexOn σ) (c : Instruction_Context) :
    (cond_ModeRealOrVirtual c).run σ = .ok (false, σ) ∧ (cond_CR4_OSXSAVE_0 c).run σ = .ok (false, σ) ∧
      (cond_XCR0_AVX_0 c).run σ = .ok (false, σ) := by
  have epe : CR0_Type.PE ⟨64, σ.cr0⟩ = Isa.bv 1 1 := by
    simp only [CR0_Type.PE, show ((0 : Int)) = ((0 : Nat) : Int) from rfl, bit_eq_one]; exact h.paging.2.1
  have elma : IA32_EFER_Type.LMA ⟨64, σ.efer⟩ = Isa.bv 1 1 := by
    simp only [IA32_EFER_Type.LMA, show ((10 : Int)) = ((10 : Nat) : Int) from rfl, bit_eq_one]; exact h.longMode.2
  have eos : CR4_Type.OSXSAVE ⟨64, σ.cr4⟩ = Isa.bv 1 1 := by
    simp only [CR4_Type.OSXSAVE, show ((18 : Int)) = ((18 : Nat) : Int) from rfl, bit_eq_one]; exact hv.1
  have eavx : XCR0_Type.AVX ⟨64, σ.xcr0⟩ = Isa.bv 1 1 := by
    simp only [XCR0_Type.AVX, show ((2 : Int)) = ((2 : Nat) : Int) from rfl, bit_eq_one]
    exact xcr0_bit _ hv.2 2 (by simp)
  have esse : XCR0_Type.SSE ⟨64, σ.xcr0⟩ = Isa.bv 1 1 :=
    (bit_eq_one σ.xcr0 1).mpr (xcr0_bit _ hv.2 1 (by simp))
  have z1 : Isa.Is_Zero (Isa.bv 1 1) = false := by decide
  have a1 : Isa.Is_All_Ones (Isa.bv 1 1) = true := by decide
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [cond_ModeRealOrVirtual, cond_CR4_OSXSAVE_0, cond_XCR0_AVX_0, run_bind, CR0, CR4, IA32_EFER, XCR0,
      run_get, run_pure, Outcome.bind, epe, elma, eos, eavx, esse, z1, a1, Bool.false_eq_true, ite_false, ite_true,
      Bool.or_false] <;> rfl

theorem update_update {α} (f : Fin 32 → α) (i : Fin 32) (a b : α) : update (update f i a) i b = update f i b := by
  funext j; simp only [update]; split <;> rfl

theorem update_self {α} (f : Fin 32 → α) (i : Fin 32) (a : α) : update f i a i = a := by simp [update]

theorem setSlice_zero_upper (x : BitVec 512) (v : BitVec 128) :
    let y := (x &&& ~~~((BitVec.allOnes 128).setWidth 512 <<< 0)) ||| ((v.setWidth 128).setWidth 512 <<< 0)
    let z := (y &&& ~~~((BitVec.allOnes 128).setWidth 512 <<< 128)) ||| (((0#128).setWidth 128).setWidth 512 <<< 128)
    (z &&& ~~~((BitVec.allOnes 256).setWidth 512 <<< 256)) ||| (((0#256).setWidth 256).setWidth 512 <<< 256) =
      v.setWidth 512 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes, BitVec.getLsbD_zero]
  by_cases h1 : i < 128 <;> by_cases h2 : i < 256 <;> simp (disch := omega) [h1, h2, hi] <;> omega

/-- The spec's VEX write of `v` to XMM register `r` (`zero_upper` true), under `VexOn`: the register
becomes `v` with every bit above it clear, as Kraken's `setAvxReg (.xmm r)`. -/
theorem Write_XMM_run_vex (σ : St) (h : Inv σ) (hv : VexOn σ) (r : RegMm) (hr : r.num < 16) (v : BitVec 128) :
    (Write_XMM (xidx r.num) ⟨128, v⟩ true).run σ =
      .ok ((), { σ with zmm := update σ.zmm r.fin (v.setWidth 512) }) := by
  have h64 := In64 σ h.longMode.2 h.cs64
  have hu : Isa.Unsigned (xidx r.num) = (r.num : Int) := by
    rw [xidx_eq _ hr]; simp; omega
  have eavx : XCR0_Type.AVX ⟨64, σ.xcr0⟩ = Isa.bv 1 1 := by
    simp only [XCR0_Type.AVX, show ((2 : Int)) = ((2 : Nat) : Int) from rfl, bit_eq_one]
    exact xcr0_bit _ hv.2 2 (by simp)
  have ehi : XCR0_Type.ZMM_Hi256 ⟨64, σ.xcr0⟩ ++ XCR0_Type.Hi16_ZMM ⟨64, σ.xcr0⟩ = Isa.bv 2 3 := by
    have e6 : XCR0_Type.ZMM_Hi256 ⟨64, σ.xcr0⟩ = Isa.bv 1 1 := by
      simp only [XCR0_Type.ZMM_Hi256, show ((6 : Int)) = ((6 : Nat) : Int) from rfl, bit_eq_one]
      exact xcr0_bit _ hv.2 6 (by simp)
    have e7 : XCR0_Type.Hi16_ZMM ⟨64, σ.xcr0⟩ = Isa.bv 1 1 := by
      simp only [XCR0_Type.Hi16_ZMM, show ((7 : Int)) = ((7 : Nat) : Int) from rfl, bit_eq_one]
      exact xcr0_bit _ hv.2 7 (by simp)
    rw [e6, e7]; decide
  have qa : IsaEq.eq (XCR0_Type.AVX ⟨64, σ.xcr0⟩) (Isa.bv 1 1) = true := by rw [eavx]; decide
  have qh : IsaEq.eq (XCR0_Type.ZMM_Hi256 ⟨64, σ.xcr0⟩ ++ XCR0_Type.Hi16_ZMM ⟨64, σ.xcr0⟩) (Isa.bv 2 3) = true := by
    rw [ehi]; decide
  simp only [Write_XMM, XMM_write, ZMM, ZMM_write, XCR0, Isa.assert, run_bind, Outcome.bind, Isa.Zero_Extend, run_pure,
    run_get, run_modify]
  simp only [show decide (((128 : Nat) : Int) ≤ (128 : Int)) = true from rfl, ite_true, Outcome.pure_eq,
    run_lift_ok, Outcome.bind, h64, hu, regIndex_fin, run_bind, run_get, run_pure, run_modify, qa, qh,
    Isa.setSlice_mk, Bits.as_mk, Isa.Zero]
  simp only [update_self, update_update, Outcome.ok.injEq, Prod.mk.injEq, true_and]
  congr 2
  exact setSlice_zero_upper (σ.zmm r.fin) v

/-- The spec's read of `YMM r` is the low 256 bits of `ZMM r`. -/
theorem Read_YMM_run (σ : St) (h : Inv σ) (r : RegMm) (hr : r.num < 16) :
    (Read_YMM (xidx r.num)).run σ = .ok (⟨256, (σ.zmm r.fin).setWidth 256⟩, σ) := by
  have h64 := In64 σ h.longMode.2 h.cs64
  have hu : Isa.Unsigned (xidx r.num) = (r.num : Int) := by
    rw [xidx_eq _ hr]; simp; omega
  simp only [Read_YMM, YMM, ZMM, run_bind, h64, Outcome.bind, ite_true, run_pure, hu, regIndex_fin, run_lift_ok,
    run_get, Sliceable.slice_mk]
  simp

theorem setSlice_ymm_zero_upper (x : BitVec 512) (v : BitVec 256) :
    let y := (x &&& ~~~((BitVec.allOnes 256).setWidth 512 <<< 0)) ||| ((v.setWidth 256).setWidth 512 <<< 0)
    (y &&& ~~~((BitVec.allOnes 256).setWidth 512 <<< 256)) ||| (((0#256).setWidth 256).setWidth 512 <<< 256) =
      v.setWidth 512 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes, BitVec.getLsbD_zero]
  by_cases h2 : i < 256 <;> simp (disch := omega) [h2, hi] <;> omega

/-- The spec's write of `v` to YMM register `r`, under `VexOn`: the register becomes `v` with every bit
above it clear, as Kraken's `setAvxReg (.ymm r)`. -/
theorem Write_YMM_run (σ : St) (h : Inv σ) (hv : VexOn σ) (r : RegMm) (hr : r.num < 16) (v : BitVec 256) :
    (Write_YMM (xidx r.num) ⟨256, v⟩).run σ =
      .ok ((), { σ with zmm := update σ.zmm r.fin (v.setWidth 512) }) := by
  have h64 := In64 σ h.longMode.2 h.cs64
  have hu : Isa.Unsigned (xidx r.num) = (r.num : Int) := by
    rw [xidx_eq _ hr]; simp; omega
  have e6 : XCR0_Type.ZMM_Hi256 ⟨64, σ.xcr0⟩ = Isa.bv 1 1 := by
    simp only [XCR0_Type.ZMM_Hi256, show ((6 : Int)) = ((6 : Nat) : Int) from rfl, bit_eq_one]
    exact xcr0_bit _ hv.2 6 (by simp)
  have e7 : XCR0_Type.Hi16_ZMM ⟨64, σ.xcr0⟩ = Isa.bv 1 1 := by
    simp only [XCR0_Type.Hi16_ZMM, show ((7 : Int)) = ((7 : Nat) : Int) from rfl, bit_eq_one]
    exact xcr0_bit _ hv.2 7 (by simp)
  have qh : IsaEq.eq (XCR0_Type.ZMM_Hi256 ⟨64, σ.xcr0⟩ ++ XCR0_Type.Hi16_ZMM ⟨64, σ.xcr0⟩) (Isa.bv 2 3) = true := by
    rw [e6, e7]; decide
  simp only [Write_YMM, YMM_write, ZMM, ZMM_write, XCR0, run_bind, Outcome.bind, run_pure, run_get, run_modify]
  simp only [run_lift_ok, Outcome.bind, h64, hu, regIndex_fin, run_bind, run_get, run_pure, run_modify, qh, ite_true,
    Isa.setSlice_mk, Bits.as_mk, Isa.Zero]
  simp only [update_self, update_update, Outcome.ok.injEq, Prod.mk.injEq, true_and]
  congr 2
  exact setSlice_ymm_zero_upper (σ.zmm r.fin) v

/-! ## Glue for VEX instructions

`DetStep` and `FaultStep` with the spec's step on a VEX encoding's fields (`Sdm.runAtV`), and the
`matches_of_*With` lemmas for them: every encoding of the instruction is laid out as
`decodeForm_run_vex` needs (`VexLayout`). -/

structure DetStepV [Labels] (i : Instr) (e : Enc) (s : MachineData) (p : Std.Rco Int64) (σ : St) : Prop where
  intro ::
  run : ∃ (u : Bool) (σ' : Bool → St) (k : Bool → MachineState),
    (Sdm.runAtV e p.lower.toBitVec σ).Picks u (fun a => ((), σ' a)) ∧
    (∀ a, Inv (σ' a) ∧ (σ' a).fixed = σ.fixed ∧ Rel (k a) (σ' a)) ∧
    ∀ post, (Kraken.run i s p).All post ↔ Pick.all u (fun a => post (k a))

structure FaultStepV [Labels] (i : Instr) (e : Enc) (s : MachineData) (p : Std.Rco Int64) (σ : St) : Prop where
  intro ::
  run : ∃ (Q : Prop) (u : Bool) (σ' : Bool → St) (k : Bool → MachineState),
    (∀ post, (Kraken.run i s p).All post ↔ Q ∧ Pick.all u (fun a => post (k a))) ∧
    (¬ Q → ∀ P, ¬ (Sdm.runAtV e p.lower.toBitVec σ).All P) ∧
    (Q → (Sdm.runAtV e p.lower.toBitVec σ).Picks u (fun a => ((), σ' a)) ∧
      ∀ a, Inv (σ' a) ∧ (σ' a).fixed = σ.fixed ∧ Rel (k a) (σ' a))

/-- `matches_of_stepWith` for a VEX instruction. -/
theorem matches_of_stepVex (i : Instr)
    (P : St → Prop) (hP : ∀ F : Features, i.features ≤ F → ∀ σ, Inv σ F → P σ)
    (hl : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      VexLayout e)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      ∀ s σ, Setting e s p σ → P σ → DetStepV i e s p σ) : MatchesSDM i := by
  refine MatchesSDM.ofBaseWith P hP (fun p choice e he s σ post hs hPσ hk' => have hk := Kraken.Effects.All.imp _ hk' fun _ h => h.2; ?_)
    (fun _ _ p choice e he s σ post hs hPσ hspec => ?_)
  · obtain ⟨u, σ', k, hrun, hr, hK⟩ := (h p choice e he s σ hs hPσ).run
    rw [Sdm.run_eq_vex e p σ hs.inv hs.placed hs.rel.pc (hl p choice e he), hrun]
    exact ((hK post).mp hk).imp fun a hk => ⟨(hr a).1, (hr a).2.1, k a, (hr a).2.2, hk⟩
  · obtain ⟨u, σ', k, hrun, hr, hK⟩ := (h p choice e he s σ hs hPσ).run
    rw [Sdm.run_eq_vex e p σ hs.inv hs.placed hs.rel.pc (hl p choice e he), hrun] at hspec
    exact (hK post).mpr (hspec.imp fun a h => h (k a) (hr a).2.2)

/-- `matches_of_faultWith` for a VEX instruction. -/
theorem matches_of_faultVex (i : Instr)
    (P : St → Prop) (hP : ∀ F : Features, i.features ≤ F → ∀ σ, Inv σ F → P σ)
    (hl : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      VexLayout e)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      ∀ s σ, Setting e s p σ → P σ → FaultStepV i e s p σ) : MatchesSDM i := by
  refine MatchesSDM.ofBaseWith P hP (fun p choice e he s σ post hs hPσ hk' => have hk := Kraken.Effects.All.imp _ hk' fun _ h => h.2; ?_)
    (fun _ _ p choice e he s σ post hs hPσ hspec => ?_)
  · obtain ⟨Q, u, σ', k, hK, _, ht⟩ := (h p choice e he s σ hs hPσ).run
    rw [Sdm.run_eq_vex e p σ hs.inv hs.placed hs.rel.pc (hl p choice e he)]
    obtain ⟨hQ, hk⟩ := (hK post).mp hk
    obtain ⟨hrun, hr⟩ := ht hQ
    exact (hrun _).mpr (hk.imp fun a hk => ⟨(hr a).1, (hr a).2.1, k a, (hr a).2.2, hk⟩)
  · obtain ⟨Q, u, σ', k, hK, hf, ht⟩ := (h p choice e he s σ hs hPσ).run
    rw [Sdm.run_eq_vex e p σ hs.inv hs.placed hs.rel.pc (hl p choice e he)] at hspec
    by_cases hQ : Q
    · obtain ⟨hrun, hr⟩ := ht hQ
      exact (hK post).mpr ⟨hQ, ((hrun _).mp hspec).imp fun a h => h (k a) (hr a).2.2⟩
    · exact absurd hspec (hf hQ _)

/-! ## Glue for VEX instructions of either address size

`DetStepG`, `FaultStepG` and `MemStepG` with the spec's step on a VEX encoding's fields with or
without a `67` (`Sdm.runAtVA`), and the `matches_of_*WithG` lemmas for them: every encoding of the
instruction is laid out as `decodeForm_run_vex` needs (`VexLayoutA`). -/

abbrev DetStepVA [Labels] := DetStepG Sdm.runAtVA

abbrev FaultStepVA [Labels] := FaultStepG Sdm.runAtVA

abbrev MemStepVA [Labels] := MemStepG Sdm.runAtVA

theorem runsAs_vexA (i : Instr)
    (hl : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      VexLayoutA e) : ∀ [Labels], RunsAs Sdm.runAtVA i :=
  fun p choice e he σ hσ hp hrip => Sdm.run_eq_vexA e p σ hσ hp hrip (hl p choice e he)

/-- `matches_of_stepWithG` for a VEX instruction of either address size. -/
theorem matches_of_stepVexA (i : Instr)
    (P : St → Prop) (hP : ∀ F : Features, i.features ≤ F → ∀ σ, Inv σ F → P σ)
    (hl : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      VexLayoutA e)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      ∀ s σ, Setting e s p σ → P σ → DetStepVA i e s p σ) : MatchesSDM i :=
  matches_of_stepWithG Sdm.runAtVA i P hP h (runsAs_vexA i hl)

/-- `matches_of_faultWithG` for a VEX instruction of either address size. -/
theorem matches_of_faultVexA (i : Instr)
    (P : St → Prop) (hP : ∀ F : Features, i.features ≤ F → ∀ σ, Inv σ F → P σ)
    (hl : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      VexLayoutA e)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      ∀ s σ, Setting e s p σ → P σ → FaultStepVA i e s p σ) : MatchesSDM i :=
  matches_of_faultWithG Sdm.runAtVA i P hP h (runsAs_vexA i hl)

/-- `matches_of_memWithG` for a VEX instruction of either address size. -/
theorem matches_of_memVexA (i : Instr)
    (P : St → Prop) (hP : ∀ F : Features, i.features ≤ F → ∀ σ, Inv σ F → P σ)
    (hl : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      VexLayoutA e)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      ∀ s σ, Setting e s p σ → P σ → MemStepVA i e s p σ) : MatchesSDM i :=
  matches_of_memWithG Sdm.runAtVA i P hP h (runsAs_vexA i hl)

end KrakenSDM.Spec
