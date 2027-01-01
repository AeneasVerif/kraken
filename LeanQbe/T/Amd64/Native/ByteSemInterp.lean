module

public import LeanQbe.T.Amd64.Native.ByteSemInterpCore

/-!
# x86-64 Semantic Equivalence & Prefix-Free Determinism
(`LeanQbe.T.Amd64.Native.ByteSemInterp`)

Pure, arch-isolated (`0` Arm64, `0` legacy `Amd64/Asm/*`, `0` `@[extern]`/`unsafe`, `<= std3`):
semantic step equivalence (`decodeToKraken_of_decodeRel`) and variable-length determinism
(`xedKrakenDecodeRel_deterministic`) over `@Kraken.X64.Instr.interp`, building on
`LeanQbe.T.Amd64.Native.ByteSemInterpCore`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Native

open Std
open Kraken (Labels NondetSupportingType)
open Kraken.X64
open LeanQbe.T
open LeanQbe.T.Amd64.AsmV2

/-! ## 1. Semantic Equivalence & Prefix-Free Determinism -/

private theorem bitVec_truncate_ofInt_aux {n : Nat} (hdvd : (2 ^ n : Int) ∣ 2 ^ 64) (v : Int) :
    (BitVec.ofInt 64 v).truncate n = BitVec.ofInt n v := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  have hpos : ∀ k : Nat, (0 : Int) ≤ v % ↑(2 ^ k) := fun k =>
    Int.emod_nonneg v (Int.ofNat_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.pow_pos (by decide))))
  apply Int.ofNat.inj
  change (((v % ↑(2 ^ 64)).toNat % 2 ^ n : Nat) : Int) = ((v % ↑(2 ^ n)).toNat : Int)
  rw [Int.natCast_emod, Int.toNat_of_nonneg (hpos 64), Int.toNat_of_nonneg (hpos n)]
  exact Int.emod_emod_of_dvd v hdvd

private theorem bitVec_truncate_ofInt (w : Width) (v : Int) :
    (BitVec.ofInt 64 v).truncate w.bits = BitVec.ofInt w.bits v := by
  cases w with
  | W8 | W16 | W32 => exact bitVec_truncate_ofInt_aux (by decide) v
  | W64 => exact BitVec.setWidth_eq _

private theorem bitVec_signExtend_truncate_8 (w : Width) (bv : BitVec 8) :
    (bv.signExtend 64).truncate w.bits = bv.signExtend w.bits := by
  cases w with
  | W8 | W16 | W32 =>
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and,
      BitVec.getLsbD_signExtend, BitVec.getLsbD_signExtend,
      decide_eq_true (Nat.lt_trans hi (by decide)), decide_eq_true hi]
  | W64 => exact BitVec.setWidth_eq _

private theorem int64_ofNat_toNat_eq {n : Int} (h0 : 0 ≤ n) :
    (Int64.ofNat n.toNat : Int64) = Int64.ofBitVec (BitVec.ofInt 64 n) := by
  apply int64_eq_of_bv_eq
  rw [Int64.toBitVec_ofNat', Int64.toBitVec_ofBitVec, ← Int.toNat_of_nonneg h0,
    BitVec.ofInt_natCast]
  rfl

private theorem decodeImmInt64?_of_matches [Labels] (p : Std.Rco Int64)
    {w : Width} {immWidth iv : Nat} {c : ConstExpr} (h : xedImmMatches w immWidth iv c) :
    ∃ i, decodeImmInt64? w immWidth iv = some i ∧
      i.toBitVec.truncate w.bits = (ConstExpr.interp! c p).toBitVec.truncate w.bits := by
  rcases h with ⟨v, hev, ⟨rfl, hbv⟩ | ⟨hiw, hbv⟩ | ⟨rfl, rfl, hbv⟩⟩ <;>
    have hc := evalConstInt_interp p hev
  · refine ⟨Int64.ofBitVec ((BitVec.ofNat 8 iv).signExtend 64), rfl, ?_⟩
    rw [hc, Int64.toBitVec_ofBitVec, bitVec_signExtend_truncate_8, hbv,
      Int64.toBitVec_ofBitVec, bitVec_truncate_ofInt]
  · cases w <;> dsimp only [Width.bits] at hiw hbv <;> subst hiw
    · refine ⟨Int64.ofBitVec ((BitVec.ofNat 8 iv).signExtend 64), rfl, ?_⟩
      rw [hc, Int64.toBitVec_ofBitVec, bitVec_signExtend_truncate_8 .W8,
        Int64.toBitVec_ofBitVec, bitVec_truncate_ofInt .W8 v]
      dsimp only [Width.bits]
      rw [BitVec.signExtend_eq, hbv]
    · refine ⟨Int64.ofBitVec ((BitVec.ofNat 16 iv).zeroExtend 64), rfl, ?_⟩
      rw [hc, Int64.toBitVec_ofBitVec, Int64.toBitVec_ofBitVec, bitVec_truncate_ofInt .W16 v]
      dsimp only [Width.bits]
      rw [← hbv]
      exact BitVec.setWidth_setWidth_of_le (x := BitVec.ofNat 16 iv) (by decide)
    · refine ⟨Int64.ofBitVec ((BitVec.ofNat 32 iv).zeroExtend 64), rfl, ?_⟩
      rw [hc, Int64.toBitVec_ofBitVec, Int64.toBitVec_ofBitVec, bitVec_truncate_ofInt .W32 v]
      dsimp only [Width.bits]
      rw [← hbv]
      exact BitVec.setWidth_setWidth_of_le (x := BitVec.ofNat 32 iv) (by decide)
    · refine ⟨Int64.ofBitVec ((BitVec.ofNat 64 iv).zeroExtend 64), rfl, ?_⟩
      rw [hc, Int64.toBitVec_ofBitVec, Int64.toBitVec_ofBitVec]
      dsimp only [Width.bits, BitVec.truncate, BitVec.zeroExtend]
      rw [BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.setWidth_eq, hbv]
  · refine ⟨Int64.ofBitVec ((BitVec.ofNat 32 iv).signExtend 64), rfl, ?_⟩
    rw [hc, Int64.toBitVec_ofBitVec, Int64.toBitVec_ofBitVec, hbv]

private def OpdAt (p : Std.Rco Int64) (L : Labels) {w : Width} : Operand w → Operand w → Prop
  | .regOrMem rm₁, .regOrMem rm₂ => RmAt p L rm₁ rm₂
  | .imm c₁, .imm c₂ => ∃ i : Int64, c₁ = .int64 i ∧
    i.toBitVec.truncate w.bits = (@ConstExpr.interp! L c₂ p).toBitVec.truncate w.bits
  | _, _ => False
private def ShiftAt (p : Std.Rco Int64) (L : Labels) : ShiftCountExpr → ShiftCountExpr → Prop
  | .cl, .cl => True
  | .imm8 c₁, .imm8 c₂ => ∃ i : Int64, c₁ = .int64 i ∧
    i.toBitVec.take 8 = (@ConstExpr.interp! L c₂ p).toBitVec.take 8
  | _, _ => False
private def RelAt (p : Std.Rco Int64) (L : Labels) : RelRegOrMem → RelRegOrMem → Prop
  | .rel c₁, .rel c₂ => ∃ d : Int64, c₁ = .int64 d ∧ d = @ConstExpr.interp! L c₂ p
  | .reg g₁, .reg g₂ => g₁ = g₂
  | .mem a₁, .mem a₂ => a₁.base = a₂.base ∧ a₁.idx = a₂.idx ∧
    ∃ d : Int64, a₁.disp = .int64 d ∧ d = @ConstExpr.interp! L a₂.disp p
  | _, _ => False

private theorem decodeMemWidth?_of_matches {w : Width} {op : XedDecOp} {env : FieldEnv}
    (hw : xedMemWidthMatches w op env) : decodeMemWidth? op env = some w := by
  cases w with
  | W8 => delta decodeMemWidth?; rw [hw]; rfl
  | W16 | W32 | W64 =>
    rcases hw with ⟨hw1, hw2⟩; delta decodeMemWidth?; rw [hw1, hw2]; rfl

private theorem decodeExtSrcWidth?_of_matches {w : Width} {op : XedDecOp} {env : FieldEnv}
    (hw : xedMemSrcWidthMatches w op env) : decodeExtSrcWidth? op env = some w := by
  cases w with
  | W8 | W16 => delta decodeExtSrcWidth?; rw [hw]; rfl
  | W32 => rcases hw with ⟨hw1, hw2⟩; delta decodeExtSrcWidth?; rw [hw1, hw2]; rfl
  | W64 => exact False.elim hw

private theorem decodeRmWith?_of_matches [L : Labels]
    (wFn : XedDecOp → FieldEnv → Option Width) {w : Width} {rm : RegOrMem w}
    {op : XedDecOp} {env : FieldEnv} {pc : Int64} {sz : Nat}
    (hvis : op.vis != "SUPP") (hclean : XedOpsClean [op])
    (h : match rm with
      | .reg r => ∃ nm, op.reg? = some nm ∧ ∃ r64, r = .low r64 w ∧ nm = regName w r64
      | .mem a => ∃ m, op.mem? = some m ∧ xedMemMatches a m pc sz L.label! ∧ wFn op env = some w) :
    ∃ rm', decodeRmWith? wFn op env = some ⟨w, rm'⟩ ∧
      RmAt ⟨pc, pc + Int64.ofNat sz⟩ L rm' rm := by
  cases rm with
  | reg r =>
    obtain ⟨nm, hreg, r64, rfl, rfl⟩ := h
    refine ⟨.reg (.low r64 w), ?_, rfl⟩
    delta decodeRmWith?; rw [hreg]
    change Option.map _ (decodeRegAny? (regName w r64)) = _
    rw [decodeRegAny?_regName]; rfl
  | mem a =>
    obtain ⟨m, hmem, hm, hw⟩ := h
    have hreg0 : op.reg? = none :=
      (hclean op List.mem_cons_self hvis).1 (by rw [hmem]; rfl)
    obtain ⟨a', d, ha', hb, hi, hda, hd⟩ := decodeAddr?_of_matches hm
    refine ⟨.mem a', ?_, hb, hi, d, hda, hd⟩
    delta decodeRmWith?; rw [hreg0, hmem]
    change Option.bind (wFn op env)
      (fun w1 => Option.bind (decodeAddr? m)
        (fun a1 => some (⟨w1, .mem a1⟩ : Σ w : Width, RegOrMem w))) = _
    rw [hw]; change Option.bind (decodeAddr? m) _ = _
    rw [ha']; rfl

private theorem decodeRmAny?_of_matches [L : Labels] {w : Width} {rm : RegOrMem w}
    {op : XedDecOp} {env : FieldEnv} {pc : Int64} {sz : Nat}
    (hvis : op.vis != "SUPP") (hclean : XedOpsClean [op])
    (h : xedRmMatches rm op env pc sz L.label!) :
    ∃ rm', decodeRmAny? op env = some ⟨w, rm'⟩ ∧ RmAt ⟨pc, pc + Int64.ofNat sz⟩ L rm' rm :=
  decodeRmWith?_of_matches decodeMemWidth? hvis hclean (by
    cases rm with
    | reg _ => exact h
    | mem _ => obtain ⟨m, hm, hmm, hw⟩ := h; exact ⟨m, hm, hmm, decodeMemWidth?_of_matches hw⟩)

private theorem decodeRmW?_of_matches [L : Labels] {w : Width} {rm : RegOrMem w}
    {op : XedDecOp} {pc : Int64} {sz : Nat}
    (hvis : op.vis != "SUPP") (hclean : XedOpsClean [op])
    (h : match rm with | .reg r => ∃ nm, op.reg? = some nm ∧ xedRegMatches r nm
                       | .mem a => ∃ m, op.mem? = some m ∧ xedMemMatches a m pc sz L.label!) :
    ∃ rm', decodeRmW? w op = some rm' ∧ RmAt ⟨pc, pc + Int64.ofNat sz⟩ L rm' rm := by
  cases rm with
  | reg r =>
    obtain ⟨nm, hreg, hm⟩ := h
    refine ⟨.reg r, ?_, rfl⟩
    delta decodeRmW?; rw [hreg]
    change (RegOrMem.reg <$> decodeRegW? w nm) = _
    rw [decodeRegW?_of_matches hm]; rfl
  | mem a =>
    obtain ⟨m, hmem, hm⟩ := h
    have hreg0 : op.reg? = none :=
      (hclean op List.mem_cons_self hvis).1 (by rw [hmem]; rfl)
    obtain ⟨a', d, ha', hb, hi, hda, hd⟩ := decodeAddr?_of_matches hm
    refine ⟨.mem a', ?_, hb, hi, d, hda, hd⟩
    delta decodeRmW?; rw [hreg0, hmem]
    change (RegOrMem.mem <$> decodeAddr? m) = _
    rw [ha']; rfl

private theorem decodeMovExtSrc?_of_matches [L : Labels] {w : Width} {rm : RegOrMem w}
    {op : XedDecOp} {env : FieldEnv} {pc : Int64} {sz : Nat}
    (hvis : op.vis != "SUPP") (hclean : XedOpsClean [op])
    (h : xedMovExtSrcMatches rm op env pc sz L.label!) :
    ∃ rm', decodeMovExtSrc? op env = some ⟨w, rm'⟩ ∧ RmAt ⟨pc, pc + Int64.ofNat sz⟩ L rm' rm :=
  decodeRmWith?_of_matches decodeExtSrcWidth? hvis hclean (by
    cases rm with
    | reg _ => exact h
    | mem _ => obtain ⟨m, hm, hmm, hw⟩ := h; exact ⟨m, hm, hmm, decodeExtSrcWidth?_of_matches hw⟩)

private theorem decodeAnyRmW?_of_matches [L : Labels] {w : Width} {rm : RegOrMem w}
    {op : XedDecOp} {pc : Int64} {sz : Nat} {env : FieldEnv}
    (hvis : op.vis != "SUPP") (hclean : XedOpsClean [op])
    (h : xedRmMatches rm op env pc sz L.label!) :
    ∃ rm', decodeRmW? w op = some rm' ∧ RmAt ⟨pc, pc + Int64.ofNat sz⟩ L rm' rm := by
  refine @decodeRmW?_of_matches L w rm op pc sz hvis hclean ?_
  cases rm with | reg _ => exact h | mem _ => obtain ⟨m, hm, hmm, _⟩ := h; exact ⟨m, hm, hmm⟩

private theorem decodeFixedRmW?_of_matches [L : Labels] {w : Width} {rm : RegOrMem w}
    {op : XedDecOp} {pc : Int64} {sz : Nat} {env : FieldEnv}
    (hvis : op.vis != "SUPP") (hclean : XedOpsClean [op])
    (h : xedFixedRmMatches rm op env pc sz L.label!) :
    ∃ rm', decodeRmW? w op = some rm' ∧ RmAt ⟨pc, pc + Int64.ofNat sz⟩ L rm' rm := by
  refine @decodeRmW?_of_matches L w rm op pc sz hvis hclean ?_
  cases rm with | reg _ => exact h | mem _ => obtain ⟨m, hm, hmm, _⟩ := h; exact ⟨m, hm, hmm⟩

private theorem decodeOpdW?_of_matches [L : Labels] {w : Width} {opd : Operand w}
    {op : XedDecOp} {env : FieldEnv} {pc : Int64} {sz : Nat}
    (hvis : op.vis != "SUPP") (hclean : XedOpsClean [op])
    (h : xedOpdMatches opd op env pc sz L.label!) :
    ∃ opd', decodeOpdW? w op env = some opd' ∧ OpdAt ⟨pc, pc + Int64.ofNat sz⟩ L opd' opd := by
  cases opd with
  | regOrMem rm =>
    have himm0 : op.imm? = none := by
      cases hcl : op.imm? with
      | none => rfl
      | some _ =>
        have hbad := (hclean op List.mem_cons_self hvis).2.1 (by rw [hcl]; rfl)
        cases rm with
        | reg _ => obtain ⟨_, hr, _⟩ := h; rw [hbad.1] at hr; cases hr
        | mem _ => obtain ⟨_, hm, _⟩ := h; rw [hbad.2] at hm; cases hm
    obtain ⟨rm', hrm', hat⟩ := decodeAnyRmW?_of_matches hvis hclean h
    refine ⟨.regOrMem rm', ?_, hat⟩
    delta decodeOpdW?; rw [himm0]
    change (Operand.regOrMem <$> decodeRmW? w op) = _
    rw [hrm']; rfl
  | imm c =>
    obtain ⟨iv, himm, hm⟩ := h
    obtain ⟨i, hi, hbv⟩ := decodeImmInt64?_of_matches ⟨pc, pc + Int64.ofNat sz⟩ hm
    refine ⟨.imm (.int64 i), ?_, i, rfl, hbv⟩
    delta decodeOpdW?; rw [himm]
    change Option.map (Operand.imm ∘ ConstExpr.int64)
      (decodeImmInt64? w (env.get "IMM_WIDTH") iv) = _
    rw [hi]; rfl

private theorem decodeShift?_of_matches [L : Labels] {cnt : ShiftCountExpr}
    {op : XedDecOp} {p : Std.Rco Int64}
    (hvis : op.vis != "SUPP") (hclean : XedOpsClean [op]) (h : xedShiftMatches cnt op) :
    ∃ cnt', decodeShift? op = some cnt' ∧ ShiftAt p L cnt' cnt := by
  cases cnt with
  | cl =>
    refine ⟨.cl, ?_, trivial⟩
    delta decodeShift?; rw [show op.reg? = some "CL" from h]; rfl
  | imm8 c =>
    obtain ⟨n, hev, h0, _, himm⟩ := h
    have hreg0 : op.reg? = none :=
      (hclean op List.mem_cons_self hvis).2.1 (by rw [himm]; rfl) |>.1
    refine ⟨.imm8 (.int64 (Int64.ofNat n.toNat)), ?_, Int64.ofNat n.toNat, rfl, ?_⟩
    · delta decodeShift?; rw [hreg0, himm]; rfl
    · rw [evalConstInt_interp p hev, int64_ofNat_toNat_eq h0]

private theorem opd_interp_congr (L₁ L₂ : Labels) [AddressSize] {w : Width}
    {p : Std.Rco Int64} {o₁ o₂ : Operand w} (h : OpdAt p L₂ o₁ o₂)
    (s : MachineData) {ret₁ ret₂ : w.type → MachineData → Effects}
    (hret : ∀ v s', ret₁ v s' = ret₂ v s') :
    @Operand.interp w L₁ _ o₁ s p ret₁ = @Operand.interp w L₂ _ o₂ s p ret₂ := by
  cases o₁ <;> cases o₂
  · exact rm_interp_congr L₁ L₂ h s hret
  · cases h
  · cases h
  · rcases h with ⟨i, rfl, hbv⟩
    change ret₁ (i.toBitVec.truncate w.bits) s =
      ret₂ ((@ConstExpr.interp! L₂ _ p).toBitVec.truncate w.bits) s
    rw [hbv]; exact hret _ _

private theorem shift_masked_eq (L₁ L₂ : Labels) {p : Std.Rco Int64}
    {s₁ s₂ : ShiftCountExpr} (h : ShiftAt p L₂ s₁ s₂) (st : MachineData) (w : Width) :
    @ShiftCountExpr.interpMasked L₁ s₁ st p w = @ShiftCountExpr.interpMasked L₂ s₂ st p w := by
  cases s₁ <;> cases s₂
  · rfl
  · cases h
  · cases h
  · rcases h with ⟨i, rfl, hbv⟩
    change (i.toBitVec.take 8).toNat &&& _ =
      ((@ConstExpr.interp! L₂ _ p).toBitVec.take 8).toNat &&& _
    rw [hbv]

private theorem addr_interp_eq (L₁ L₂ : Labels) [asz : AddressSize]
    {p : Std.Rco Int64} {a₁ a₂ : AddrExpr} {d : Int64}
    (hb : a₁.base = a₂.base) (hi : a₁.idx = a₂.idx)
    (hd1 : a₁.disp = .int64 d) (hd2 : d = @ConstExpr.interp! L₂ a₂.disp p) (regs : Reg64s) :
    @AddrExpr.interp L₁ asz a₁ regs p = @AddrExpr.interp L₂ asz a₂ regs p := by
  delta AddrExpr.interp
  rw [hb, hi, hd1]
  change BitVec.ofInt asz.address_size.bits (_ + _ + d.toInt) =
    BitVec.ofInt asz.address_size.bits (_ + _ + (@ConstExpr.interp! L₂ a₂.disp p).toInt)
  rw [hd2]

private theorem rel_interp_congr (L₁ L₂ : Labels) [AddressSize]
    {p : Std.Rco Int64} {r₁ r₂ : RelRegOrMem} (h : RelAt p L₂ r₁ r₂)
    (s : MachineData) {ret₁ ret₂ : BitVec 64 → MachineData → Effects}
    (hret : ∀ v s', ret₁ v s' = ret₂ v s') :
    @RelRegOrMem.interp L₁ _ r₁ s p ret₁ = @RelRegOrMem.interp L₂ _ r₂ s p ret₂ := by
  cases r₁ <;> cases r₂ <;> try (cases h; done)
  · rcases h with ⟨d, rfl, hd2⟩
    change ret₁ (p.upper + d).toBitVec s = ret₂ (p.upper + @ConstExpr.interp! L₂ _ p).toBitVec s
    rw [hd2]; exact hret _ _
  · cases h; exact hret _ _
  · rcases h with ⟨hb, hi, d, hd1, hd2⟩
    change s.load ((@AddrExpr.interp L₁ _ _ s.regs p).zeroExtend _) .W64 ret₁ =
      s.load ((@AddrExpr.interp L₂ _ _ s.regs p).zeroExtend _) .W64 ret₂
    rw [addr_interp_eq L₁ L₂ hb hi hd1 hd2 s.regs]
    exact congrArg _ (funext fun v => funext fun s' => hret v s')

private theorem undef_congr {α : Type} [NondetSupportingType α] {P Q : α → Effects}
    (h : ∀ x, P x = Q x) : Kraken.Effects.undefined P = Kraken.Effects.undefined Q :=
  congrArg Kraken.Effects.undefined (funext h)

private theorem ite_undef_congr {α : Type} [NondetSupportingType α] (c : Prop) [Decidable c]
    (x : α) {P Q : α → Effects} (h : ∀ y, P y = Q y) :
    (if c then P x else Kraken.Effects.undefined P) =
      (if c then Q x else Kraken.Effects.undefined Q) := by
  by_cases hc : c
  · rw [ite_eq_left hc, ite_eq_left hc]; exact h x
  · rw [ite_eq_right hc, ite_eq_right hc]; exact undef_congr h

private theorem ite_undef_left_congr {α : Type} [NondetSupportingType α] (c : Prop) [Decidable c]
    {P Q : α → Effects} {e₁ e₂ : Effects} (h : ∀ y, P y = Q y) (he : e₁ = e₂) :
    (if c then Kraken.Effects.undefined P else e₁) =
      (if c then Kraken.Effects.undefined Q else e₂) := by
  by_cases hc : c
  · rw [ite_eq_left hc, ite_eq_left hc]; exact undef_congr h
  · rw [ite_eq_right hc, ite_eq_right hc]; exact he

private theorem ite_eq_congr (c : Prop) [Decidable c] {a₁ a₂ b₁ b₂ : Effects}
    (ha : a₁ = a₂) (hb : b₁ = b₂) : (if c then a₁ else b₁) = (if c then a₂ else b₂) := by
  by_cases hc : c
  · rw [ite_eq_left hc, ite_eq_left hc]; exact ha
  · rw [ite_eq_right hc, ite_eq_right hc]; exact hb

private inductive BinTag | add | or | adc | sbb | and | sub | xor | cmp | mov | test
private def BinTag.toOp : BinTag → {w : Width} → Dst w → Operand w → Operation w
  | .add => .add | .or => .or | .adc => .adc | .sbb => .sbb | .and => .and
  | .sub => .sub | .xor => .xor | .cmp => .cmp | .mov => .mov | .test => .test
private def BinTag.iclass : BinTag → String
  | .add => "ADD" | .or => "OR" | .adc => "ADC" | .sbb => "SBB" | .and => "AND"
  | .sub => "SUB" | .xor => "XOR" | .cmp => "CMP" | .mov => "MOV" | .test => "TEST"
private theorem binTag_interp_eq (L₁ L₂ : Labels) [AddressSize] {w : Width} {p : Std.Rco Int64}
    (t : BinTag) {d₁ d₂ : Dst w} {s₁ s₂ : Operand w} (hd : RmAt p L₂ d₁ d₂) (hs : OpdAt p L₂ s₁ s₂)
    (st : MachineData) (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) :
    @Operation.interp L₁ _ w (t.toOp d₁ s₁) p st next jmp =
      @Operation.interp L₂ _ w (t.toOp d₂ s₂) p st next jmp := by
  cases t with
  | add | adc | sub | sbb =>
    dsimp only [BinTag.toOp, Operation.interp]
    apply opd_interp_congr L₁ L₂ hs; intro a s; apply rm_interp_congr L₁ L₂ hd; intro b s
    exact rm_set_congr L₁ L₂ hd _ _ (fun _ => rfl)
  | or | and | xor =>
    dsimp only [BinTag.toOp, Operation.interp]
    apply rm_interp_congr L₁ L₂ hd; intro a s; apply opd_interp_congr L₁ L₂ hs; intro b s
    exact undef_congr (fun _ => rm_set_congr L₁ L₂ hd _ _ (fun _ => rfl))
  | cmp | test =>
    dsimp only [BinTag.toOp, Operation.interp]
    apply rm_interp_congr L₁ L₂ hd; intro a s
    exact opd_interp_congr L₁ L₂ hs s (fun _ _ => rfl)
  | mov =>
    dsimp only [BinTag.toOp, Operation.interp]
    apply opd_interp_congr L₁ L₂ hs; intro val s
    exact rm_set_congr L₁ L₂ hd _ _ (fun _ => rfl)

private inductive UnTag | not | neg | mul | imul1 | div | idiv | inc | dec
private def UnTag.toOp : UnTag → {w : Width} → Dst w → Operation w
  | .not => .not | .neg => .neg | .mul => .mul | .imul1 => .imul1
  | .div => .div | .idiv => .idiv | .inc => .inc | .dec => .dec
private def UnTag.iclass : UnTag → String
  | .not => "NOT" | .neg => "NEG" | .mul => "MUL" | .imul1 => "IMUL"
  | .div => "DIV" | .idiv => "IDIV" | .inc => "INC" | .dec => "DEC"
private theorem unTag_interp_eq (L₁ L₂ : Labels) [AddressSize] {w : Width} {p : Std.Rco Int64}
    (t : UnTag) {d₁ d₂ : Dst w} (hd : RmAt p L₂ d₁ d₂) (st : MachineData)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) :
    @Operation.interp L₁ _ w (t.toOp d₁) p st next jmp =
      @Operation.interp L₂ _ w (t.toOp d₂) p st next jmp := by
  cases t with
  | not | neg | inc | dec =>
    dsimp only [UnTag.toOp, Operation.interp]
    apply rm_interp_congr L₁ L₂ hd; intro _ _
    exact rm_set_congr L₁ L₂ hd _ _ (fun _ => rfl)
  | mul | imul1 | div | idiv =>
    dsimp only [UnTag.toOp, Operation.interp]
    exact rm_interp_congr L₁ L₂ hd st (fun _ _ => rfl)

private inductive ShTag | rol | ror | shl | shr | sar
private def ShTag.toOp : ShTag → {w : Width} → Dst w → ShiftCountExpr → Operation w
  | .rol => .rol | .ror => .ror | .shl => .shl | .shr => .shr | .sar => .sar
private def ShTag.iclass : ShTag → String
  | .rol => "ROL" | .ror => "ROR" | .shl => "SHL" | .shr => "SHR" | .sar => "SAR"
private theorem shTag_interp_eq (L₁ L₂ : Labels) [AddressSize] {w : Width} {p : Std.Rco Int64}
    (t : ShTag) {d₁ d₂ : Dst w} {c₁ c₂ : ShiftCountExpr} (hd : RmAt p L₂ d₁ d₂)
    (hc : ShiftAt p L₂ c₁ c₂) (st : MachineData) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) :
    @Operation.interp L₁ _ w (t.toOp d₁ c₁) p st next jmp =
      @Operation.interp L₂ _ w (t.toOp d₂ c₂) p st next jmp := by
  have hset : ∀ (s : MachineData) (v : w.type),
      @MachineData.set w L₁ _ s d₁ v p next = @MachineData.set w L₂ _ s d₂ v p next :=
    fun s v => rm_set_congr L₁ L₂ hd s v (fun _ => rfl)
  cases t with
  | rol | ror =>
    dsimp only [ShTag.toOp, Operation.interp]
    apply rm_interp_congr L₁ L₂ hd; intro a s
    rw [shift_masked_eq L₁ L₂ hc s w]
    exact ite_eq_congr _ (hset _ _) (ite_undef_congr _ _ fun _ => hset _ _)
  | sar =>
    dsimp only [ShTag.toOp, Operation.interp]
    apply rm_interp_congr L₁ L₂ hd; intro a s
    rw [shift_masked_eq L₁ L₂ hc s w]
    exact ite_eq_congr _ (hset _ _)
      (undef_congr fun _ => ite_undef_congr _ _ fun _ => hset _ _)
  | shl | shr =>
    dsimp only [ShTag.toOp, Operation.interp]
    apply rm_interp_congr L₁ L₂ hd; intro a s
    rw [shift_masked_eq L₁ L₂ hc s w]
    exact ite_eq_congr _ (hset _ _)
      (undef_congr fun _ => ite_undef_congr _ _ fun _ => ite_undef_congr _ _ fun _ => hset _ _)

private inductive ShdTag | shld | shrd
private def ShdTag.toOp : ShdTag → {w : Width} → Dst w → Reg w → ShiftCountExpr → Operation w
  | .shld => .shld | .shrd => .shrd

private theorem shdTag_interp_eq (L₁ L₂ : Labels) [AddressSize] {w : Width}
    {p : Std.Rco Int64} (t : ShdTag) {d₁ d₂ : Dst w} (src : Reg w) {c₁ c₂ : ShiftCountExpr}
    (hd : RmAt p L₂ d₁ d₂) (hc : ShiftAt p L₂ c₁ c₂)
    (st : MachineData) (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) :
    @Operation.interp L₁ _ w (t.toOp d₁ src c₁) p st next jmp =
      @Operation.interp L₂ _ w (t.toOp d₂ src c₂) p st next jmp := by
  have hset : ∀ (s : MachineData) (v : w.type),
      @MachineData.set w L₁ _ s d₁ v p next = @MachineData.set w L₂ _ s d₂ v p next :=
    fun s v => rm_set_congr L₁ L₂ hd s v (fun _ => rfl)
  cases t <;> (
    dsimp only [ShdTag.toOp, Operation.interp]
    apply rm_interp_congr L₁ L₂ hd; intro a s
    refine congrArg (src.interp s p) (funext fun b => funext fun s => ?_)
    rw [shift_masked_eq L₁ L₂ hc s w]
    refine ite_eq_congr _ (hset _ _) ?_
    refine ite_undef_left_congr _ (fun _ => ite_undef_left_congr _ (fun _ => hset _ _) (hset _ _))
      (undef_congr fun _ => ite_undef_congr _ _ fun _ =>
        ite_undef_left_congr _ (fun _ => hset _ _) (hset _ _)))

private inductive ShxTag | shlx | sarx | shrx
private def ShxTag.toOp : ShxTag → {w : Width} → Reg w → RegOrMem w → Reg w → Operation w
  | .shlx => .shlx | .sarx => .sarx | .shrx => .shrx

private theorem shxTag_interp_eq (L₁ L₂ : Labels) [AddressSize] {w : Width}
    {p : Std.Rco Int64} (t : ShxTag) (d : Reg w) {s₁ s₂ : RegOrMem w} (src2 : Reg w)
    (hs : RmAt p L₂ s₁ s₂) (st : MachineData) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) :
    @Operation.interp L₁ _ w (t.toOp d s₁ src2) p st next jmp =
      @Operation.interp L₂ _ w (t.toOp d s₂ src2) p st next jmp := by
  cases t <;> cases w <;> (
    dsimp only [ShxTag.toOp, Operation.interp]
    exact rm_interp_congr L₁ L₂ hs st (fun _ _ => rfl))

private inductive RegRmTag | popcnt | tzcnt | lzcnt | adcx | adox | cmovcc (cc : CondCode)
private def RegRmTag.toOp : RegRmTag → {w : Width} → Reg w → RegOrMem w → Operation w
  | .popcnt => .popcnt | .tzcnt => .tzcnt | .lzcnt => .lzcnt
  | .adcx => .adcx | .adox => .adox | .cmovcc cc => .cmovcc cc
private def RegRmTag.usesF3 : RegRmTag → Bool
  | .popcnt | .tzcnt | .lzcnt | .adox => true
  | .adcx | .cmovcc _ => false

private theorem regRmTag_interp_eq (L₁ L₂ : Labels) [AddressSize] {w : Width}
    {p : Std.Rco Int64} (t : RegRmTag) (d : Reg w) {s₁ s₂ : RegOrMem w}
    (hs : RmAt p L₂ s₁ s₂) (st : MachineData) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) :
    @Operation.interp L₁ _ w (t.toOp d s₁) p st next jmp =
      @Operation.interp L₂ _ w (t.toOp d s₂) p st next jmp := by
  cases t with
  | adcx | adox | cmovcc _ | popcnt | tzcnt | lzcnt =>
    dsimp only [RegRmTag.toOp, Operation.interp]
    exact rm_interp_congr L₁ L₂ hs st (fun _ _ => rfl)

private theorem instr_regular_congr (L₁ L₂ : Labels) {w : Width} {op₁ op₂ : Operation w}
    {st : MachineData} {p : Std.Rco Int64}
    {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects}
    (h : @Operation.interp L₁ ⟨.W64⟩ w op₁ p st next jmp =
      @Operation.interp L₂ ⟨.W64⟩ w op₂ p st next jmp) :
    @Instr.interp L₁ (.regular .W64 w op₁) st p next jmp =
      @Instr.interp L₂ (.regular .W64 w op₂) st p next jmp :=
  congrArg (Kraken.Effects.require_exec_access p) (funext fun _ => h)

private theorem decodeToKrakenCore_setcc (cc : CondCode) (x : XedDecodedInst)
    (ops : List XedDecOp) (dw osz p66 eosz : Nat) :
    decodeToKrakenCore ("SET" ++ condIclass cc) x ops dw osz p66 eosz =
      if osz == 0 then
        match ops with
        | [o0] => decodeRmW? .W8 o0 >>= fun d =>
          some { len := x.len, instr := .regular .W64 .W8 (.setcc cc d) }
        | _ => none
      else none := by
  cases cc <;> rfl

private theorem decodeToKrakenCore_cmovcc (cc : CondCode) (x : XedDecodedInst)
    (ops : List XedDecOp) (dw osz p66 eosz : Nat) :
    decodeToKrakenCore ("CMOV" ++ condIclass cc) x ops dw osz p66 eosz =
      match ops with
      | [o0, o1] => o0.reg? >>= fun nm0 => decodeRegAny? nm0 >>= fun ⟨w, d⟩ =>
        decodeRmW? w o1 >>= fun s =>
          some { len := x.len, instr := .regular .W64 w (.cmovcc cc d s) }
      | _ => none := by
  cases cc <;> rfl

private theorem decodeToKrakenCore_jcc (cc : CondCode) (x : XedDecodedInst)
    (ops : List XedDecOp) (dw osz p66 eosz : Nat) :
    decodeToKrakenCore ("J" ++ condIclass cc) x ops dw osz p66 eosz =
      if osz == 0 && p66 == 0 && eosz == 3 then
        match ops with
        | [o0] => o0.imm? >>= fun disp =>
          let rel := Int64.ofBitVec ((BitVec.ofNat dw disp).signExtend 64)
          some { len := x.len, instr := .regular .W64 .W64 (.jcc cc ""), jccRel? := some rel }
        | _ => none
      else none := by
  cases cc <;> rfl

private def DecBodyOk (L : Labels) (x : XedDecodedInst) (ins : Instr)
    (pc : Int64) (sz : Nat) : Prop :=
  iclassUsesF3 x.iclass = xedUsesF3 ins ∧
  ∃ dec : DecodedX64Step, decodeToKrakenBody x = some dec ∧ dec.len = sz ∧
    ∀ st next jmp,
      @Instr.interp (decLabels dec pc) dec.instr st ⟨pc, pc + Int64.ofNat sz⟩ next jmp =
      @Instr.interp L ins st ⟨pc, pc + Int64.ofNat sz⟩ next jmp

private theorem decBin (L : Labels) {x : XedDecodedInst} {w : Width} {pc : Int64}
    (hc : XedOpsClean x.ops) (t : BinTag) {d : Dst w} {s : Operand w}
    (hic : x.iclass = t.iclass)
    {o0 o1 : XedDecOp} (hops : x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1])
    (hdo : xedRmMatches d o0 x.env pc x.len L.label!)
    (hso : xedOpdMatches s o1 x.env pc x.len L.label!) :
    DecBodyOk L x (.regular .W64 w (t.toOp d s)) pc x.len := by
  have hc0 := op_clean_of_filter hc (hops ▸ List.mem_cons_self)
  have hc1 := op_clean_of_filter hc (hops ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨d', hd', hda⟩ := decodeRmAny?_of_matches hc0.1 hc0.2 hdo
  obtain ⟨s', hs', hsa⟩ := decodeOpdW?_of_matches hc1.1 hc1.2 hso
  refine ⟨by cases t <;> rw [hic] <;> rfl,
    { len := x.len, instr := .regular .W64 w (t.toOp d' s') }, ?_, rfl, fun st _ _ =>
      instr_regular_congr _ L (@binTag_interp_eq _ L ⟨.W64⟩ w _ t d' d s' s hda hsa st _ _)⟩
  have hcore : decodeToKrakenCore x.iclass x [o0, o1]
      (x.env.get "DISP_WIDTH") (x.env.get "OSZ") (x.env.get "PREFIX66") (x.env.get "EOSZ") =
      (decodeRmAny? o0 x.env >>= fun ⟨w1, d1⟩ =>
        decodeOpdW? w1 o1 x.env >>= fun s1 =>
          some { len := x.len, instr := .regular .W64 w1 (t.toOp d1 s1) }) := by
    cases t <;> rw [hic] <;> rfl
  delta decodeToKrakenBody; rw [hops, hcore, hd']
  change ((decodeOpdW? w o1 x.env >>= fun s1 =>
      some { len := x.len, instr := .regular .W64 w (t.toOp d' s1) }) >>= guardDirClean) = _
  rw [hs']; cases t <;> rfl

private theorem decUn (L : Labels) {x : XedDecodedInst} {w : Width} {pc : Int64}
    (hc : XedOpsClean x.ops) (t : UnTag) {d : Dst w} (hic : x.iclass = t.iclass)
    {o0 : XedDecOp}
    (hops : x.ops.filter (fun o => o.vis != "SUPP") = [o0])
    (hdo : xedRmMatches d o0 x.env pc x.len L.label!) :
    DecBodyOk L x (.regular .W64 w (t.toOp d)) pc x.len := by
  have hc0 := op_clean_of_filter hc (hops ▸ List.mem_cons_self)
  obtain ⟨d', hd', hda⟩ := decodeRmAny?_of_matches hc0.1 hc0.2 hdo
  refine ⟨by cases t <;> rw [hic] <;> rfl,
    { len := x.len, instr := .regular .W64 w (t.toOp d') }, ?_, rfl, fun st _ _ =>
      instr_regular_congr _ L (@unTag_interp_eq _ L ⟨.W64⟩ w _ t d' d hda st _ _)⟩
  have hcore : decodeToKrakenCore x.iclass x [o0]
      (x.env.get "DISP_WIDTH") (x.env.get "OSZ") (x.env.get "PREFIX66") (x.env.get "EOSZ") =
      (decodeRmAny? o0 x.env >>= fun ⟨w1, d1⟩ =>
        some { len := x.len, instr := .regular .W64 w1 (t.toOp d1) }) := by
    cases t <;> rw [hic] <;> rfl
  delta decodeToKrakenBody; rw [hops, hcore, hd']; cases t <;> rfl

private theorem decSh (L : Labels) {x : XedDecodedInst} {w : Width} {pc : Int64}
    (hc : XedOpsClean x.ops) (t : ShTag) {d : Dst w} {cnt : ShiftCountExpr}
    (hic : x.iclass = t.iclass) {o0 o1 : XedDecOp}
    (hops : x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1])
    (hdo : xedRmMatches d o0 x.env pc x.len L.label!) (hco : xedShiftMatches cnt o1) :
    DecBodyOk L x (.regular .W64 w (t.toOp d cnt)) pc x.len := by
  have hc0 := op_clean_of_filter hc (hops ▸ List.mem_cons_self)
  have hc1 := op_clean_of_filter hc (hops ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨d', hd', hda⟩ := decodeRmAny?_of_matches hc0.1 hc0.2 hdo
  obtain ⟨cnt', hc', hca⟩ :=
    @decodeShift?_of_matches L cnt o1 ⟨pc, pc + Int64.ofNat x.len⟩ hc1.1 hc1.2 hco
  refine ⟨by cases t <;> rw [hic] <;> rfl,
    { len := x.len, instr := .regular .W64 w (t.toOp d' cnt') }, ?_, rfl, fun st _ _ =>
      instr_regular_congr _ L (@shTag_interp_eq _ L ⟨.W64⟩ w _ t d' d cnt' cnt hda hca st _ _)⟩
  have hcore : decodeToKrakenCore x.iclass x [o0, o1]
      (x.env.get "DISP_WIDTH") (x.env.get "OSZ") (x.env.get "PREFIX66") (x.env.get "EOSZ") =
      (decodeRmAny? o0 x.env >>= fun ⟨w1, d1⟩ =>
        decodeShift? o1 >>= fun c1 =>
          some { len := x.len, instr := .regular .W64 w1 (t.toOp d1 c1) }) := by
    cases t <;> rw [hic] <;> rfl
  delta decodeToKrakenBody; rw [hops, hcore, hd', hc']; cases t <;> rfl

private theorem decShd (L : Labels) {x : XedDecodedInst} {w : Width} {pc : Int64}
    (hc : XedOpsClean x.ops) (t : ShdTag) {d : Dst w} {s : Reg w} {cnt : ShiftCountExpr}
    (hic : x.iclass = match t with | .shld => "SHLD" | .shrd => "SHRD")
    {o0 o1 o2 : XedDecOp}
    (hops : x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1, o2])
    (hdo : xedRmMatches d o0 x.env pc x.len L.label!)
    (hm1 : ∃ nm, o1.reg? = some nm ∧ xedRegMatches s nm) (hco : xedShiftMatches cnt o2) :
    DecBodyOk L x (.regular .W64 w (t.toOp d s cnt)) pc x.len := by
  have hc0 := op_clean_of_filter hc (hops ▸ List.mem_cons_self)
  have hc2 := op_clean_of_filter hc
    (hops ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨nm1, hreg1, hm1'⟩ := hm1
  obtain ⟨d', hd', hda⟩ := decodeRmAny?_of_matches hc0.1 hc0.2 hdo
  obtain ⟨cnt', hc', hca⟩ :=
    @decodeShift?_of_matches L cnt o2 ⟨pc, pc + Int64.ofNat x.len⟩ hc2.1 hc2.2 hco
  refine ⟨by cases t <;> rw [hic] <;> rfl,
    { len := x.len, instr := .regular .W64 w (t.toOp d' s cnt') }, ?_, rfl, fun st _ _ =>
      instr_regular_congr _ L (@shdTag_interp_eq _ L ⟨.W64⟩ w _ t d' d s cnt' cnt hda hca st _ _)⟩
  have hcore : decodeToKrakenCore x.iclass x [o0, o1, o2]
      (x.env.get "DISP_WIDTH") (x.env.get "OSZ") (x.env.get "PREFIX66") (x.env.get "EOSZ") =
      (decodeRmAny? o0 x.env >>= fun ⟨w1, d1⟩ =>
        o1.reg? >>= fun nm => decodeRegW? w1 nm >>= fun s1 =>
          decodeShift? o2 >>= fun c1 =>
            some { len := x.len, instr := .regular .W64 w1 (t.toOp d1 s1 c1) }) := by
    cases t <;> rw [hic] <;> rfl
  delta decodeToKrakenBody; rw [hops, hcore, hd', hreg1]
  change ((decodeRegW? w nm1 >>= fun s1 =>
      decodeShift? o2 >>= fun c1 =>
        some { len := x.len, instr := .regular .W64 w (t.toOp d' s1 c1) }) >>= guardDirClean) = _
  rw [decodeRegW?_of_matches hm1', hc']; cases t <;> rfl

private theorem decShx (L : Labels) {x : XedDecodedInst} {w : Width} {pc : Int64}
    (hc : XedOpsClean x.ops) (t : ShxTag) {d : Reg w} {s1 : RegOrMem w} {s2 : Reg w}
    (hic : x.iclass = match t with | .shlx => "SHLX" | .sarx => "SARX" | .shrx => "SHRX")
    (hosz : x.env.get "OSZ" = 0)
    {o0 o1 o2 : XedDecOp}
    (hops : x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1, o2])
    (hm0 : ∃ nm, o0.reg? = some nm ∧ xedRegMatches d nm)
    (hs1 : xedFixedRmMatches s1 o1 x.env pc x.len L.label!)
    (hm2 : ∃ nm, o2.reg? = some nm ∧ xedRegMatches s2 nm) :
    DecBodyOk L x (.regular .W64 w (t.toOp d s1 s2)) pc x.len := by
  have hc1 := op_clean_of_filter hc (hops ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨nm0, hr0, r0, rfl, rfl⟩ := hm0; obtain ⟨nm2, hr2, hm2'⟩ := hm2
  obtain ⟨s1', hs1', hsa⟩ :=
    @decodeFixedRmW?_of_matches L w s1 o1 pc x.len x.env hc1.1 hc1.2 hs1
  refine ⟨by cases t <;> rw [hic] <;> rfl,
    { len := x.len, instr := .regular .W64 w (t.toOp (.low r0 w) s1' s2) }, ?_, rfl,
    fun st _ _ => instr_regular_congr _ L
      (@shxTag_interp_eq _ L ⟨.W64⟩ w _ t (.low r0 w) s1' s1 s2 hsa st _ _)⟩
  have hcore : decodeToKrakenCore x.iclass x [o0, o1, o2]
      (x.env.get "DISP_WIDTH") 0 (x.env.get "PREFIX66") (x.env.get "EOSZ") =
      (o0.reg? >>= fun nm => decodeRegAny? nm >>= fun ⟨w1, d1⟩ =>
        decodeRmW? w1 o1 >>= fun s1a => o2.reg? >>= fun nm2a =>
          decodeRegW? w1 nm2a >>= fun s2a =>
            some { len := x.len, instr := .regular .W64 w1 (t.toOp d1 s1a s2a) }) := by
    cases t <;> rw [hic] <;> rfl
  delta decodeToKrakenBody; rw [hops, hosz, hcore, hr0]
  change ((decodeRegAny? (regName w r0) >>= _) >>= guardDirClean) = _
  rw [decodeRegAny?_regName w r0]
  change ((decodeRmW? w o1 >>= fun s1a => o2.reg? >>= fun nm2a =>
      decodeRegW? w nm2a >>= fun s2a =>
        some { len := x.len, instr := .regular .W64 w (t.toOp (.low r0 w) s1a s2a) }) >>=
      guardDirClean) = _
  rw [hs1', hr2]
  change ((decodeRegW? w nm2 >>= _) >>= guardDirClean) = _
  rw [decodeRegW?_of_matches hm2']; cases t <;> rfl

private theorem decRegRm (L : Labels) {x : XedDecodedInst} {w : Width} {pc : Int64}
    (t : RegRmTag) {d : Reg w} {s : RegOrMem w}
    (hic : x.iclass = match t with
      | .popcnt => "POPCNT" | .tzcnt => "TZCNT" | .lzcnt => "LZCNT"
      | .adcx => "ADCX" | .adox => "ADOX" | .cmovcc cc => "CMOV" ++ condIclass cc)
    (hosz : match t with
      | .adcx => x.env.get "OSZ" = 0 ∧ x.env.get "PREFIX66" = 1
      | .adox => x.env.get "OSZ" = 0 ∧ x.env.get "PREFIX66" = 0
      | _ => True)
    {o0 o1 : XedDecOp} (hops : x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1])
    (hm0 : ∃ nm, o0.reg? = some nm ∧ xedRegMatches d nm)
    (hs : ∃ s', decodeRmW? w o1 = some s' ∧ RmAt ⟨pc, pc + Int64.ofNat x.len⟩ L s' s) :
    iclassUsesF3 x.iclass = t.usesF3 ∧
    ∃ dec : DecodedX64Step, decodeToKrakenBody x = some dec ∧ dec.len = x.len ∧
      ∀ st next jmp,
        @Instr.interp (decLabels dec pc) dec.instr st ⟨pc, pc + Int64.ofNat x.len⟩ next jmp =
        @Instr.interp L (.regular .W64 w (t.toOp d s)) st
          ⟨pc, pc + Int64.ofNat x.len⟩ next jmp := by
  obtain ⟨nm0, hr0, r0, rfl, rfl⟩ := hm0; obtain ⟨s', hs', hsa⟩ := hs
  refine ⟨by cases t with
      | cmovcc cc => cases cc <;> rw [hic] <;> rfl
      | popcnt | tzcnt | lzcnt | adcx | adox => rw [hic]; rfl,
    { len := x.len, instr := .regular .W64 w (t.toOp (.low r0 w) s') }, ?_, rfl,
    fun st _ _ => instr_regular_congr _ L
      (@regRmTag_interp_eq _ L ⟨.W64⟩ w _ t (.low r0 w) s' s hsa st _ _)⟩
  have hcore : decodeToKrakenCore x.iclass x [o0, o1]
      (x.env.get "DISP_WIDTH") (x.env.get "OSZ") (x.env.get "PREFIX66") (x.env.get "EOSZ") =
      (o0.reg? >>= fun nm0 => decodeRegAny? nm0 >>= fun ⟨w1, d1⟩ =>
        decodeRmW? w1 o1 >>= fun s1 =>
          some { len := x.len, instr := .regular .W64 w1 (t.toOp d1 s1) }) := by
    cases t with
    | cmovcc cc => rw [hic, decodeToKrakenCore_cmovcc]; rfl
    | popcnt | tzcnt | lzcnt => rw [hic]; rfl
    | adcx | adox => rw [hic, hosz.1, hosz.2]; rfl
  delta decodeToKrakenBody; rw [hops, hcore, hr0]
  change ((decodeRegAny? (regName w r0) >>= _) >>= guardDirClean) = _
  rw [decodeRegAny?_regName w r0]
  change ((decodeRmW? w o1 >>= _) >>= guardDirClean) = _
  rw [hs']; cases t <;> rfl

private theorem decExt (L : Labels) {x : XedDecodedInst} {w : Width} {pc : Int64}
    (isZx : Bool) (hc : XedOpsClean x.ops) {r0 : Reg w} {wSrc : Width} {s : RegOrMem wSrc}
    (hic : x.iclass = if isZx then "MOVZX" else (if wSrc == .W32 then "MOVSXD" else "MOVSX"))
    {o0 o1 : XedDecOp}
    (hops : x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1])
    (hd : ∃ nm, o0.reg? = some nm ∧ xedRegMatches r0 nm)
    (hs : xedMovExtSrcMatches s o1 x.env pc x.len L.label!) :
    let op : Operation w := if isZx then .movzx (.reg r0) s else .movsx (.reg r0) s
    DecBodyOk L x (.regular .W64 w op) pc x.len := by
  obtain ⟨nm0, hr0, r0, rfl, rfl⟩ := hd
  have hc1 := op_clean_of_filter hc (hops ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨s', hs', hsa⟩ := decodeMovExtSrc?_of_matches hc1.1 hc1.2 hs
  cases isZx
  · have hmw : x.iclass = "MOVSXD" ∨ x.iclass = "MOVSX" := by
      rw [hic]; cases wSrc <;> first | exact Or.inl rfl | exact Or.inr rfl
    refine ⟨by rcases hmw with h1 | h1 <;> rw [h1] <;> rfl,
      { len := x.len, instr := .regular .W64 w (.movsx (.reg (.low r0 w)) s') },
      ?_, rfl, fun st _ _ => instr_regular_congr _ L (by
        dsimp only [Operation.interp]
        exact @rm_interp_congr (decLabels _ pc) L ⟨.W64⟩ _ _ _ _ hsa st _ _ (fun _ _ => rfl))⟩
    rcases hmw with h1 | h1 <;> (
      delta decodeToKrakenBody; rw [h1, hops]
      change ((o0.reg? >>= fun nm0 => decodeRegAny? nm0 >>= fun ⟨w1, d1⟩ =>
          decodeMovExtSrc? o1 x.env >>= fun ⟨_, s1⟩ =>
            some { len := x.len, instr := .regular .W64 w1 (.movsx (.reg d1) s1) }) >>=
          guardDirClean) = _
      rw [hr0]; change ((decodeRegAny? (regName w r0) >>= _) >>= guardDirClean) = _
      rw [decodeRegAny?_regName w r0]
      change ((decodeMovExtSrc? o1 x.env >>= _) >>= guardDirClean) = _
      rw [hs']; rfl)
  · refine ⟨by rw [hic]; rfl,
      { len := x.len, instr := .regular .W64 w (.movzx (.reg (.low r0 w)) s') },
      ?_, rfl, fun st _ _ => instr_regular_congr _ L (by
        dsimp only [Operation.interp]
        exact @rm_interp_congr (decLabels _ pc) L ⟨.W64⟩ _ _ _ _ hsa st _ _ (fun _ _ => rfl))⟩
    delta decodeToKrakenBody; rw [hic, hops]
    change ((o0.reg? >>= fun nm0 => decodeRegAny? nm0 >>= fun ⟨w1, d1⟩ =>
        decodeMovExtSrc? o1 x.env >>= fun ⟨_, s1⟩ =>
          some { len := x.len, instr := .regular .W64 w1 (.movzx (.reg d1) s1) }) >>=
        guardDirClean) = _
    rw [hr0]; change ((decodeRegAny? (regName w r0) >>= _) >>= guardDirClean) = _
    rw [decodeRegAny?_regName w r0]
    change ((decodeMovExtSrc? o1 x.env >>= _) >>= guardDirClean) = _
    rw [hs']; rfl

private theorem decJmp (L : Labels) {x : XedDecodedInst} {pc : Int64} (isCall : Bool)
    (tgt : RelRegOrMem) (hic : x.iclass = if isCall then "CALL_NEAR" else "JMP")
    (hosz : x.env.get "OSZ" = 0) (hp66 : x.env.get "PREFIX66" = 0) (heosz : x.env.get "EOSZ" = 3)
    (hc : XedOpsClean x.ops)
    (hm : match tgt with
      | .rel c => ∃ o0, x.ops.filter (fun o : XedDecOp => o.vis != "SUPP") = [o0] ∧
          xedRelMatches c o0 (x.env.get "DISP_WIDTH") pc x.len L.label!
      | .reg r => ∃ o0 nm, x.ops.filter (fun o : XedDecOp => o.vis != "SUPP") = [o0] ∧
          o0.reg? = some nm ∧ xedRegMatches r nm
      | .mem a => ∃ o0 m, x.ops.filter (fun o : XedDecOp => o.vis != "SUPP") = [o0] ∧
          o0.mem? = some m ∧ xedMemMatches a m pc x.len L.label!) :
    let op : Operation .W64 := if isCall then .call tgt else .jmp tgt
    DecBodyOk L x (.regular .W64 .W64 op) pc x.len := by
  let mkOp : RelRegOrMem → Operation .W64 := fun t => if isCall then .call t else .jmp t
  have hf3 : iclassUsesF3 x.iclass = xedUsesF3 (.regular .W64 .W64 (mkOp tgt)) := by
    cases isCall <;> rw [hic] <;> rfl
  have hrelF : ∀ {o0 : XedDecOp}, x.ops.filter (fun o : XedDecOp => o.vis != "SUPP") = [o0] →
      o0.imm? = none → (o0.lhs == "RELBR") = false := fun {o0} hops himm0 => by
    have hc0 := op_clean_of_filter hc (hops ▸ List.mem_cons_self)
    cases hl : o0.lhs == "RELBR"
    · rfl
    · have hne := hc0.2 o0 List.mem_cons_self hc0.1 |>.2.2 hl
      rw [himm0] at hne; cases hne
  have himmF : ∀ {o0 : XedDecOp}, o0 ∈ x.ops.filter (fun o : XedDecOp => o.vis != "SUPP") →
      (o0.reg?.isSome = true ∨ o0.mem?.isSome = true) → o0.imm? = none := fun {o0} hm hrm => by
    have hc0 := op_clean_of_filter hc hm; cases hi : o0.imm?
    · rfl
    · have hb := hc0.2 o0 List.mem_cons_self hc0.1 |>.2.1 (by rw [hi]; rfl)
      rcases hrm with hr | hm'
      · rw [hb.1] at hr; cases hr
      · rw [hb.2] at hm'; cases hm'
  have hcore : ∀ (o0 : XedDecOp),
      decodeToKrakenCore x.iclass x [o0] (x.env.get "DISP_WIDTH") 0 0 3 =
        (if o0.lhs == "RELBR" then o0.imm? >>= fun d1 =>
            some { len := x.len, instr := .regular .W64 .W64 (mkOp (.rel (.int64 (Int64.ofBitVec
              ((BitVec.ofNat (x.env.get "DISP_WIDTH") d1).signExtend 64))))) }
          else match o0.reg? with
            | some nm1 => decodeRegW? .W64 nm1 >>= fun r1 =>
                some { len := x.len, instr := .regular .W64 .W64 (mkOp (.reg r1)) }
            | none => o0.mem? >>= fun m1 => decodeAddr? m1 >>= fun a1 =>
                some { len := x.len, instr := .regular .W64 .W64 (mkOp (.mem a1)) }) := by
    intro o0; cases isCall <;> rw [hic] <;> rfl
  cases tgt with
  | rel c =>
    obtain ⟨o0, hops, hlhs, _, disp, himm, hrel⟩ := hm; have hd := decodeRelDisp_interp hrel
    let rel := Int64.ofBitVec ((BitVec.ofNat (x.env.get "DISP_WIDTH") disp).signExtend 64)
    let dec : DecodedX64Step :=
      { len := x.len, instr := .regular .W64 .W64 (mkOp (.rel (.int64 rel))) }
    refine ⟨hf3, dec, ?_, rfl, fun st _ _ => instr_regular_congr _ L (by
      cases isCall <;> (
        dsimp only [mkOp, Operation.interp]
        exact @rel_interp_congr (decLabels dec pc) L ⟨.W64⟩ ⟨pc, pc + Int64.ofNat x.len⟩
          (.rel (.int64 rel)) (.rel c) ⟨rel, rfl, hd⟩ st _ _ (fun _ _ => rfl)))⟩
    delta decodeToKrakenBody; rw [hops, hosz, hp66, heosz, hcore o0]
    rw [beq_iff_eq.mpr hlhs, ite_eq_left rfl, himm]; cases isCall <;> rfl
  | reg r =>
    obtain ⟨o0, nm, hops, hr0, hm0⟩ := hm
    have hlhs := hrelF hops (himmF (hops ▸ List.mem_cons_self) (Or.inl (by rw [hr0]; rfl)))
    refine ⟨hf3, { len := x.len, instr := .regular .W64 .W64 (mkOp (.reg r)) }, ?_, rfl,
      fun _ _ _ => by cases isCall <;> rfl⟩
    delta decodeToKrakenBody; rw [hops, hosz, hp66, heosz, hcore o0, hlhs, hr0]
    change ((decodeRegW? .W64 nm >>= _) >>= guardDirClean) = _
    rw [decodeRegW?_of_matches hm0]; cases isCall <;> rfl
  | mem a =>
    obtain ⟨o0, m, hops, hmem, hm'⟩ := hm
    have hc0 := op_clean_of_filter hc (hops ▸ List.mem_cons_self)
    have hreg0 : o0.reg? = none := hc0.2 o0 List.mem_cons_self hc0.1 |>.1 (by rw [hmem]; rfl)
    have hlhs := hrelF hops (himmF (hops ▸ List.mem_cons_self) (Or.inr (by rw [hmem]; rfl)))
    obtain ⟨a', da, ha', hb, hi, hda, hd⟩ := decodeAddr?_of_matches hm'
    let dec : DecodedX64Step := { len := x.len, instr := .regular .W64 .W64 (mkOp (.mem a')) }
    refine ⟨hf3, dec, ?_, rfl, fun st _ _ => instr_regular_congr _ L (by
      cases isCall <;> (
        dsimp only [mkOp, Operation.interp]
        exact @rel_interp_congr (decLabels dec pc) L ⟨.W64⟩ ⟨pc, pc + Int64.ofNat x.len⟩
          (.mem a') (.mem a) ⟨hb, hi, da, hda, hd⟩ st _ _ (fun _ _ => rfl)))⟩
    delta decodeToKrakenBody; rw [hops, hosz, hp66, heosz, hcore o0, hlhs, hreg0, hmem]
    change ((decodeAddr? m >>= _) >>= guardDirClean) = _
    rw [ha']; cases isCall <;> rfl

private theorem decPushPop (L : Labels) (pc : Int64) {x : XedDecodedInst} (isPop : Bool)
    (r : Reg .W64) (hic : x.iclass = if isPop then "POP" else "PUSH")
    (hosz : x.env.get "OSZ" = 0) (heosz : x.env.get "EOSZ" = 3)
    {o0 : XedDecOp} {nm : String} (hops : x.ops.filter (fun o => o.vis != "SUPP") = [o0])
    (hr0 : o0.reg? = some nm) (hm0 : xedRegMatches r nm) :
    let op : Operation .W64 := if isPop then .pop (.reg r) else .push (.regOrMem (.reg r))
    DecBodyOk L x (.regular .W64 .W64 op) pc x.len := by
  cases isPop
  · refine ⟨by rw [hic]; rfl,
      { len := x.len, instr := .regular .W64 .W64 (.push (.regOrMem (.reg r))) },
      ?_, rfl, fun _ _ _ => rfl⟩
    delta decodeToKrakenBody; rw [hic, hops, hosz, heosz]
    change ((o0.reg? >>= fun nm1 => decodeRegW? .W64 nm1 >>= fun r1 =>
        some { len := x.len, instr := .regular .W64 .W64 (.push (.regOrMem (.reg r1))) }) >>=
      guardDirClean) = _
    rw [hr0]; change ((decodeRegW? .W64 nm >>= _) >>= guardDirClean) = _
    rw [decodeRegW?_of_matches hm0]; rfl
  · refine ⟨by rw [hic]; rfl,
      { len := x.len, instr := .regular .W64 .W64 (.pop (.reg r)) },
      ?_, rfl, fun _ _ _ => rfl⟩
    delta decodeToKrakenBody; rw [hic, hops, hosz, heosz]
    change ((o0.reg? >>= fun nm1 => decodeRegW? .W64 nm1 >>= fun r1 =>
        some { len := x.len, instr := .regular .W64 .W64 (.pop (.reg r1)) }) >>=
      guardDirClean) = _
    rw [hr0]; change ((decodeRegW? .W64 nm >>= _) >>= guardDirClean) = _
    rw [decodeRegW?_of_matches hm0]; rfl

private theorem decImul2 (L : Labels) {x : XedDecodedInst} {w : Width} {pc : Int64} (r0 : Reg64)
    (hic : x.iclass = "IMUL")
    {dst? : Option (RegOrMem w)} (hdst : dst? = none ∨ dst? = some (.reg (.low r0 w)))
    {src2 s' : Operand w} (hsa : OpdAt ⟨pc, pc + Int64.ofNat x.len⟩ L s' src2)
    (hdec : decodeToKrakenBody x = some
      { len := x.len, instr := .regular .W64 w (.imul dst? (.reg (.low r0 w)) s') }) :
    DecBodyOk L x (.regular .W64 w (.imul none (.reg (.low r0 w)) src2)) pc x.len :=
  ⟨by rw [hic]; rfl, _, hdec, rfl, fun st _ _ => instr_regular_congr _ L (by
    rcases hdst with rfl | rfl <;> (
      dsimp only [Operation.interp, RegOrMem.interp]
      exact @opd_interp_congr (decLabels _ pc) L ⟨.W64⟩ w
        ⟨pc, pc + Int64.ofNat x.len⟩ s' src2 hsa st _ _ (fun _ _ => rfl)))⟩

private theorem decSetcc (L : Labels) {x : XedDecodedInst} {pc : Int64} (cc : CondCode)
    {d : Dst .W8} (hc : XedOpsClean x.ops) (hic : x.iclass = "SET" ++ condIclass cc)
    (hosz : x.env.get "OSZ" = 0) {o0 : XedDecOp}
    (hops : x.ops.filter (fun o => o.vis != "SUPP") = [o0])
    (hd : xedRmMatches d o0 x.env pc x.len L.label!) :
    DecBodyOk L x (.regular .W64 .W8 (.setcc cc d)) pc x.len := by
  have hc0 := op_clean_of_filter hc (hops ▸ List.mem_cons_self)
  obtain ⟨d', hd', hda⟩ := decodeAnyRmW?_of_matches hc0.1 hc0.2 hd
  refine ⟨by cases cc <;> rw [hic] <;> rfl,
    { len := x.len, instr := .regular .W64 .W8 (.setcc cc d') }, ?_, rfl,
    fun _ _ _ => instr_regular_congr _ L (by
      dsimp only [Operation.interp]
      exact @rm_set_congr (decLabels _ pc) L ⟨.W64⟩ _ _ _ _ hda _ _ _ _ (fun _ => rfl))⟩
  delta decodeToKrakenBody; rw [hic, hops, hosz, decodeToKrakenCore_setcc]
  change ((decodeRmW? .W8 o0 >>= fun d1 =>
      some { len := x.len, instr := .regular .W64 .W8 (.setcc cc d1) }) >>= guardDirClean) = _
  rw [hd']; rfl

private theorem decJcc (L : Labels) {x : XedDecodedInst} {pc : Int64} (cc : CondCode)
    (l : Kraken.Label) (hic : x.iclass = "J" ++ condIclass cc)
    (hosz : x.env.get "OSZ" = 0) (hp66 : x.env.get "PREFIX66" = 0) (heosz : x.env.get "EOSZ" = 3)
    {o0 : XedDecOp} (hops : x.ops.filter (fun o => o.vis != "SUPP") = [o0])
    {disp : Nat} (himm : o0.imm? = some disp)
    (hrel : pc + Int64.ofNat x.len +
      Int64.ofBitVec ((BitVec.ofNat (x.env.get "DISP_WIDTH") disp).signExtend 64) = L.label! l) :
    DecBodyOk L x (.regular .W64 .W64 (.jcc cc l)) pc x.len := by
  let rel := Int64.ofBitVec ((BitVec.ofNat (x.env.get "DISP_WIDTH") disp).signExtend 64)
  refine ⟨by cases cc <;> rw [hic] <;> rfl,
    { len := x.len, instr := .regular .W64 .W64 (.jcc cc ""), jccRel? := some rel },
    ?_, rfl, fun st next jmp => instr_regular_congr _ L (by
      dsimp only [Operation.interp, Labels.label!, Labels.label?, decLabels, Option.map_some]
      change _ = (if cc.interp st.status then jmp (L.label! l) st else next st)
      rw [hrel])⟩
  delta decodeToKrakenBody
  rw [hic, hops, hosz, hp66, heosz, decodeToKrakenCore_jcc]
  change ((o0.imm? >>= fun d1 =>
      some { len := x.len, instr := .regular .W64 .W64 (.jcc cc ""),
             jccRel? := some (Int64.ofBitVec
               ((BitVec.ofNat (x.env.get "DISP_WIDTH") d1).signExtend 64)) }) >>=
    guardDirClean) = _
  rw [himm]; rfl

private theorem decodeToKrakenBody_avx {x : XedDecodedInst} (h : x.iclass ∈ avxBodyIclasses) :
    decodeToKrakenBody x = decodeAvxBody x (x.ops.filter (fun o => o.vis != "SUPP"))
      (x.env.get "OSZ") (x.env.get "PREFIX66") >>= guardDirClean := by
  delta avxBodyIclasses at h
  rcases List.mem_cons.mp h with h | h; · delta decodeToKrakenBody; rw [h]; rfl
  rcases List.mem_cons.mp h with h | h; · delta decodeToKrakenBody; rw [h]; rfl
  rcases List.mem_cons.mp h with h | h; · delta decodeToKrakenBody; rw [h]; rfl
  rcases List.mem_cons.mp h with h | h; · delta decodeToKrakenBody; rw [h]; rfl
  rcases List.mem_cons.mp h with h | h; · delta decodeToKrakenBody; rw [h]; rfl
  rcases List.mem_cons.mp h with h | h; · delta decodeToKrakenBody; rw [h]; rfl
  rcases List.mem_cons.mp h with h | h; · delta decodeToKrakenBody; rw [h]; rfl
  rcases List.mem_cons.mp h with h | h; · delta decodeToKrakenBody; rw [h]; rfl
  rcases List.mem_cons.mp h with h | h; · delta decodeToKrakenBody; rw [h]; rfl
  rcases List.mem_cons.mp h with h | h; · delta decodeToKrakenBody; rw [h]; rfl
  rcases List.mem_cons.mp h with h | h; · delta decodeToKrakenBody; rw [h]; rfl
  rcases List.mem_cons.mp h with h | h; · delta decodeToKrakenBody; rw [h]; rfl
  rcases List.mem_cons.mp h with h | h; · delta decodeToKrakenBody; rw [h]; rfl
  rcases List.mem_cons.mp h with h | h; · delta decodeToKrakenBody; rw [h]; rfl
  rcases List.mem_cons.mp h with h | h; · delta decodeToKrakenBody; rw [h]; rfl
  rcases List.mem_cons.mp h with h | h; · delta decodeToKrakenBody; rw [h]; rfl
  rcases List.mem_cons.mp h with h | h; · delta decodeToKrakenBody; rw [h]; rfl
  rcases List.mem_cons.mp h with h | h; · delta decodeToKrakenBody; rw [h]; rfl
  rcases List.mem_cons.mp h with h | h; · delta decodeToKrakenBody; rw [h]; rfl
  rcases List.mem_cons.mp h with h | h; · delta decodeToKrakenBody; rw [h]; rfl
  rcases List.mem_cons.mp h with h | h; · delta decodeToKrakenBody; rw [h]; rfl
  rcases List.mem_cons.mp h with h | h; · delta decodeToKrakenBody; rw [h]; rfl
  rcases List.mem_cons.mp h with h | h; · delta decodeToKrakenBody; rw [h]; rfl
  rcases List.mem_cons.mp h with h | h; · delta decodeToKrakenBody; rw [h]; rfl
  rcases List.mem_cons.mp h with h | h; · delta decodeToKrakenBody; rw [h]; rfl
  rcases List.mem_cons.mp h with h | h; · delta decodeToKrakenBody; rw [h]; rfl
  rcases List.mem_cons.mp h with h | h; · delta decodeToKrakenBody; rw [h]; rfl
  rcases List.mem_cons.mp h with h | h; · delta decodeToKrakenBody; rw [h]; rfl
  rcases List.mem_cons.mp h with h | h; · delta decodeToKrakenBody; rw [h]; rfl
  rcases List.mem_cons.mp h with h | h; · delta decodeToKrakenBody; rw [h]; rfl
  rcases List.mem_cons.mp h with h | h; · delta decodeToKrakenBody; rw [h]; rfl
  rcases List.mem_cons.mp h with h | h; · delta decodeToKrakenBody; rw [h]; rfl
  rcases List.mem_cons.mp h with h | h; · delta decodeToKrakenBody; rw [h]; rfl
  rcases List.mem_cons.mp h with h | h; · delta decodeToKrakenBody; rw [h]; rfl
  rcases List.mem_cons.mp h with h | h; · delta decodeToKrakenBody; rw [h]; rfl
  rcases List.mem_cons.mp h with h | h; · delta decodeToKrakenBody; rw [h]; rfl
  rcases List.mem_cons.mp h with h | h; · delta decodeToKrakenBody; rw [h]; rfl
  rcases List.mem_cons.mp h with h | h; · delta decodeToKrakenBody; rw [h]; rfl
  rcases List.mem_cons.mp h with h | h; · delta decodeToKrakenBody; rw [h]; rfl
  rcases List.mem_cons.mp h with h | h; · delta decodeToKrakenBody; rw [h]; rfl
  rcases List.mem_cons.mp h with h | h; · delta decodeToKrakenBody; rw [h]; rfl
  rcases List.mem_cons.mp h with h | h; · delta decodeToKrakenBody; rw [h]; rfl
  rcases List.mem_cons.mp h with h | h; · delta decodeToKrakenBody; rw [h]; rfl
  rcases List.mem_cons.mp h with h | h; · delta decodeToKrakenBody; rw [h]; rfl
  rcases List.mem_cons.mp h with h | h; · delta decodeToKrakenBody; rw [h]; rfl
  rcases List.mem_cons.mp h with h | h; · delta decodeToKrakenBody; rw [h]; rfl
  rcases List.mem_cons.mp h with h | h; · delta decodeToKrakenBody; rw [h]; rfl
  rcases List.mem_cons.mp h with h | h; · delta decodeToKrakenBody; rw [h]; rfl
  rcases List.mem_cons.mp h with h | h; · delta decodeToKrakenBody; rw [h]; rfl
  rcases List.mem_cons.mp h with h | h; · delta decodeToKrakenBody; rw [h]; rfl
  cases h

private theorem decLea (L : Labels) {x : XedDecodedInst} {pc : Int64} {w : Width}
    (r0 : Reg64) (a : AddrExpr) (hic : x.iclass = "LEA")
    {o0 o1 : XedDecOp} (hops : x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1])
    (hr0 : o0.reg? = some (regName w r0)) {m : XedMem} (hm : o1.mem? = some m)
    (hmem : xedMemMatches a m pc x.len L.label!) :
    DecBodyOk L x (.regular .W64 w (.lea (.low r0 w) a)) pc x.len := by
  let p : Std.Rco Int64 := ⟨pc, pc + Int64.ofNat x.len⟩
  obtain ⟨a', da, ha', hb, hi, hda, hd⟩ := decodeAddr?_of_matches hmem
  refine ⟨by rw [hic]; rfl,
    { len := x.len, instr := .regular .W64 w (.lea (.low r0 w) a') }, ?_, rfl,
    fun st next _ => instr_regular_congr _ L (by
      dsimp only [Operation.interp]
      rw [@addr_interp_eq (decLabels _ pc) L ⟨.W64⟩ p a' a da hb hi hda hd st.regs])⟩
  delta decodeToKrakenBody; rw [hic, hops]
  change ((o0.reg? >>= fun nm0 => decodeRegAny? nm0 >>= fun ⟨w1, d1⟩ =>
      o1.mem? >>= fun m1 => decodeAddr? m1 >>= fun a1 =>
        some { len := x.len, instr := .regular .W64 w1 (.lea d1 a1) }) >>= guardDirClean) = _
  rw [hr0]; change ((decodeRegAny? (regName w r0) >>= _) >>= guardDirClean) = _
  rw [decodeRegAny?_regName w r0]; change ((o1.mem? >>= _) >>= guardDirClean) = _
  rw [hm]; change ((decodeAddr? m >>= _) >>= guardDirClean) = _
  rw [ha']; rfl

private theorem decImulImm (L : Labels) {x : XedDecodedInst} {pc : Int64} {w : Width}
    (r0 : Reg64) (c : ConstExpr) (hic : x.iclass = "IMUL") {o0 o1 o2 : XedDecOp} {iv : Nat}
    (hops : x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1, o2])
    (hr0 : o0.reg? = some (regName w r0))
    {nm1 : String} (hr1 : o1.reg? = some nm1) (hm1 : xedRegMatches (.low r0 w) nm1)
    (himm : o2.imm? = some iv)
    (hm : xedImmMatches w (x.env.get "IMM_WIDTH") iv c) :
    DecBodyOk L x (.regular .W64 w (.imul none (.reg (.low r0 w)) (.imm c))) pc x.len := by
  let p : Std.Rco Int64 := ⟨pc, pc + Int64.ofNat x.len⟩
  obtain ⟨i, hi, hbv⟩ := decodeImmInt64?_of_matches p hm
  refine decImul2 L r0 hic (Or.inr rfl) (s' := .imm (.int64 i)) ⟨i, rfl, hbv⟩ ?_
  have hrm1 : decodeRmW? w o1 = some (.reg (.low r0 w)) := by
    delta decodeRmW?; rw [hr1]
    change (RegOrMem.reg <$> decodeRegW? w nm1) = _
    rw [decodeRegW?_of_matches hm1]; rfl
  delta decodeToKrakenBody; rw [hic, hops]
  change ((o0.reg? >>= fun nm0 => decodeRegAny? nm0 >>= fun ⟨w1, d1⟩ =>
      decodeRmW? w1 o1 >>= fun s1 => o2.imm? >>= fun iv1 =>
        decodeImmInt64? w1 (x.env.get "IMM_WIDTH") iv1 >>= fun v1 =>
          some { len := x.len,
                 instr := .regular .W64 w1 (.imul (some (.reg d1)) s1 (.imm (.int64 v1))) }) >>=
    guardDirClean) = _
  rw [hr0]; change ((decodeRegAny? (regName w r0) >>= _) >>= guardDirClean) = _
  rw [decodeRegAny?_regName w r0]; change ((decodeRmW? w o1 >>= _) >>= guardDirClean) = _
  rw [hrm1, himm]; change ((decodeImmInt64? w (x.env.get "IMM_WIDTH") iv >>= _) >>=
    guardDirClean) = _
  rw [hi]; rfl

private theorem decRorx (L : Labels) {x : XedDecodedInst} {pc : Int64} {w : Width}
    (r0 : Reg64) (s : RegOrMem w) (c : ConstExpr) (hc : XedOpsClean x.ops)
    (hic : x.iclass = "RORX") (hosz : x.env.get "OSZ" = 0)
    {o0 o1 o2 : XedDecOp} {n : Int}
    (hops : x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1, o2])
    (hr0 : o0.reg? = some (regName w r0))
    (hs : xedFixedRmMatches s o1 x.env pc x.len L.label!) (hev : evalConstInt c = .ok n)
    (h0 : 0 ≤ n) (himm : o2.imm? = some n.toNat) :
    DecBodyOk L x (.regular .W64 w (.rorx (.low r0 w) s c)) pc x.len := by
  let p : Std.Rco Int64 := ⟨pc, pc + Int64.ofNat x.len⟩
  have hc1 := op_clean_of_filter hc (hops ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨s', hs', hsa⟩ := decodeFixedRmW?_of_matches hc1.1 hc1.2 hs
  have hceq : (Int64.ofNat n.toNat : Int64) = @ConstExpr.interp! L c p := by
    rw [@evalConstInt_interp L p c n hev, int64_ofNat_toNat_eq h0]
  let ins : Instr :=
    .regular .W64 w (.rorx (.low r0 w) s' (.int64 (Int64.ofNat n.toNat)))
  refine ⟨by rw [hic]; rfl, { len := x.len, instr := ins }, ?_, rfl,
    fun st next _ => instr_regular_congr _ L (by
      cases w <;> (
        dsimp only [Operation.interp]
        refine @rm_interp_congr (decLabels _ pc) L ⟨.W64⟩ _ _ _ _ hsa st _ _ (fun a s => ?_)
        dsimp only [ConstExpr.interp!]; rw [hceq]))⟩
  delta decodeToKrakenBody; rw [hic, hops, hosz]
  change ((o0.reg? >>= fun nm0 => decodeRegAny? nm0 >>= fun ⟨w1, d1⟩ =>
      decodeRmW? w1 o1 >>= fun s1 => o2.imm? >>= fun n1 =>
        some { len := x.len,
               instr := .regular .W64 w1 (.rorx d1 s1 (.int64 (Int64.ofNat n1))) }) >>=
    guardDirClean) = _
  rw [hr0]; change ((decodeRegAny? (regName w r0) >>= _) >>= guardDirClean) = _
  rw [decodeRegAny?_regName w r0]; change ((decodeRmW? w o1 >>= _) >>= guardDirClean) = _
  rw [hs', himm]; rfl

private theorem decMulx (L : Labels) {x : XedDecodedInst} {pc : Int64} {w : Width}
    (r0 : Reg64) (lo : Reg w) (s : RegOrMem w) (hc : XedOpsClean x.ops)
    (hic : x.iclass = "MULX") (hosz : x.env.get "OSZ" = 0)
    {o0 o1 o2 : XedDecOp}
    (hops : x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1, o2])
    (hr0 : o0.reg? = some (regName w r0)) {nm1 : String} (hr1 : o1.reg? = some nm1)
    (hm1 : xedRegMatches lo nm1) (hs : xedFixedRmMatches s o2 x.env pc x.len L.label!) :
    DecBodyOk L x (.regular .W64 w (.mulx (.low r0 w) lo s)) pc x.len := by
  have hc2 := op_clean_of_filter hc
    (hops ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨s', hs', hsa⟩ := decodeFixedRmW?_of_matches hc2.1 hc2.2 hs
  refine ⟨by rw [hic]; rfl,
    { len := x.len, instr := .regular .W64 w (.mulx (.low r0 w) lo s') }, ?_, rfl,
    fun st _ _ => instr_regular_congr _ L (by
      dsimp only [Operation.interp]
      exact @rm_interp_congr (decLabels _ pc) L ⟨.W64⟩ _ _ _ _ hsa st _ _ (fun _ _ => rfl))⟩
  delta decodeToKrakenBody; rw [hic, hops, hosz]
  change ((o0.reg? >>= fun nm0 => decodeRegAny? nm0 >>= fun ⟨w1, hi1⟩ =>
      o1.reg? >>= fun nm1a => decodeRegW? w1 nm1a >>= fun lo1 =>
        decodeRmW? w1 o2 >>= fun s1 =>
          some { len := x.len, instr := .regular .W64 w1 (.mulx hi1 lo1 s1) }) >>=
    guardDirClean) = _
  rw [hr0]; change ((decodeRegAny? (regName w r0) >>= _) >>= guardDirClean) = _
  rw [decodeRegAny?_regName w r0]; change ((o1.reg? >>= _) >>= guardDirClean) = _
  rw [hr1]; change ((decodeRegW? w nm1 >>= _) >>= guardDirClean) = _
  rw [decodeRegW?_of_matches hm1, hs']; rfl

private theorem decNop (L : Labels) {x : XedDecodedInst} {pc : Int64} {aw w : Width} (len : Nat)
    (h1 : 1 ≤ len) (h9 : len ≤ 9) (hlenEq : x.len = len) (hic : x.iclass = "NOP")
    (hlo : len ≤ 2 → x.ops.filter (fun o => o.vis != "SUPP") = [])
    (hhi : 3 ≤ len → ∃ o0 : XedDecOp, x.ops.filter (fun o => o.vis != "SUPP") = [o0] ∧
      o0.mem?.isSome = true) :
    DecBodyOk L x (.regular aw w .nop) pc x.len := by
  let p := nopWidths x.len
  refine ⟨by rw [hic]; cases aw <;> cases w <;> rfl,
    { len := x.len, instr := .regular p.1 p.2 .nop }, ?_, rfl,
    fun _ _ _ => rfl⟩
  delta decodeToKrakenBody; rw [hic]
  by_cases h2 : len ≤ 2
  · rw [hlo h2]
    change ((if decide (1 ≤ x.len) && decide (x.len ≤ 9) &&
        (if x.len ≤ 2 then true else false) then
        some { len := x.len, instr := .regular p.1 p.2 .nop }
      else none) >>= guardDirClean) = _
    rw [hlenEq, decide_eq_true h1, decide_eq_true h9, ite_eq_left h2]; rfl
  · have h3 : 3 ≤ len := Nat.succ_le_of_lt (Nat.lt_of_not_le h2)
    obtain ⟨o0, hops, hm0⟩ := hhi h3
    rw [hops]
    change ((if decide (1 ≤ x.len) && decide (x.len ≤ 9) &&
        (if x.len ≤ 2 then false else o0.mem?.isSome) then
        some { len := x.len, instr := .regular p.1 p.2 .nop }
      else none) >>= guardDirClean) = _
    rw [hlenEq, decide_eq_true h1, decide_eq_true h9, ite_eq_right h2, hm0]; rfl

private theorem decodeToKrakenBody_of_xedMatches (L : Labels) {x : XedDecodedInst}
    {ins : Instr} {pc : Int64} {sz : Nat} (hc : XedOpsClean x.ops)
    (hno : noBareRelLabelInstr ins = true) (hm : XedMatchesKraken x ins pc sz L.label!) :
    DecBodyOk L x ins pc sz := by
  have hmOrig := hm
  rcases hm with ⟨hlen, _, hm⟩; subst hlen
  cases ins with
  | avx az aw op =>
    obtain ⟨dec, hbody, hicMem, hlen, hinterp⟩ := decodeAvxBody_of_xedMatches L hc hno hmOrig
    exact ⟨iclassUsesF3_avx_of_xedMatches hmOrig,
      dec, (decodeToKrakenBody_avx hicMem).trans hbody, hlen, hinterp⟩
  | regular az w op =>
    cases az with
    | W16 | W32 | W8 =>
      cases op with
      | nop =>
        cases w <;> first
          | exact False.elim hm
          | (rcases hm with ⟨h1, h9, hlenEq, hic, hlo, hhi⟩
             exact decNop L _ h1 h9 hlenEq hic (fun h => (hlo h).1)
               (fun h => let ⟨o0, _, ho, hm0, _⟩ := hhi h; ⟨o0, ho, by rw [hm0]; rfl⟩))
      | _ => cases hm
    | W64 =>
      let p : Std.Rco Int64 := ⟨pc, pc + Int64.ofNat x.len⟩
      cases op with
      | add _ _ => rcases hm with ⟨ic, _, _, _, ho, d, s⟩; exact decBin L hc .add ic ho d s
      | or _ _ => rcases hm with ⟨ic, _, _, _, ho, d, s⟩; exact decBin L hc .or ic ho d s
      | adc _ _ => rcases hm with ⟨ic, _, _, _, ho, d, s⟩; exact decBin L hc .adc ic ho d s
      | sbb _ _ => rcases hm with ⟨ic, _, _, _, ho, d, s⟩; exact decBin L hc .sbb ic ho d s
      | and _ _ => rcases hm with ⟨ic, _, _, _, ho, d, s⟩; exact decBin L hc .and ic ho d s
      | sub _ _ => rcases hm with ⟨ic, _, _, _, ho, d, s⟩; exact decBin L hc .sub ic ho d s
      | xor _ _ => rcases hm with ⟨ic, _, _, _, ho, d, s⟩; exact decBin L hc .xor ic ho d s
      | cmp _ _ => rcases hm with ⟨ic, _, _, _, ho, d, s⟩; exact decBin L hc .cmp ic ho d s
      | mov _ _ => rcases hm with ⟨ic, _, _, _, ho, d, s⟩; exact decBin L hc .mov ic ho d s
      | test _ _ => rcases hm with ⟨ic, _, _, _, ho, d, s⟩; exact decBin L hc .test ic ho d s
      | not d => rcases hm with ⟨hic, _, _, hops, hd⟩; exact decUn L hc .not hic hops hd
      | neg d => rcases hm with ⟨hic, _, _, hops, hd⟩; exact decUn L hc .neg hic hops hd
      | mul d => rcases hm with ⟨hic, _, _, hops, hd⟩; exact decUn L hc .mul hic hops hd
      | imul1 d => rcases hm with ⟨hic, _, _, hops, hd⟩; exact decUn L hc .imul1 hic hops hd
      | div d => rcases hm with ⟨hic, _, _, hops, hd⟩; exact decUn L hc .div hic hops hd
      | idiv d => rcases hm with ⟨hic, _, _, hops, hd⟩; exact decUn L hc .idiv hic hops hd
      | inc d => rcases hm with ⟨hic, _, _, hops, hd⟩; exact decUn L hc .inc hic hops hd
      | dec d => rcases hm with ⟨hic, _, _, hops, hd⟩; exact decUn L hc .dec hic hops hd
      | rol _ _ => rcases hm with ⟨ic, _, _, _, ho, d, l⟩; exact decSh L hc .rol ic ho d l
      | ror _ _ => rcases hm with ⟨ic, _, _, _, ho, d, l⟩; exact decSh L hc .ror ic ho d l
      | shl _ _ => rcases hm with ⟨ic, _, _, _, ho, d, l⟩; exact decSh L hc .shl ic ho d l
      | shr _ _ => rcases hm with ⟨ic, _, _, _, ho, d, l⟩; exact decSh L hc .shr ic ho d l
      | sar _ _ => rcases hm with ⟨ic, _, _, _, ho, d, l⟩; exact decSh L hc .sar ic ho d l
      | shld d s c => rcases hm with ⟨_, hic, _, _, _, _, hops, hd, m1, hl⟩
                      exact decShd L hc .shld hic hops hd m1 hl
      | shrd d s c => rcases hm with ⟨_, hic, _, _, _, _, hops, hd, m1, hl⟩
                      exact decShd L hc .shrd hic hops hd m1 hl
      | shlx d s1 s2 => rcases hm with ⟨_, hic, hosz, _, _, _, hops, m0, s1, m2⟩
                        exact decShx L hc .shlx hic hosz hops m0 s1 m2
      | sarx d s1 s2 => rcases hm with ⟨_, hic, hosz, _, _, _, hops, m0, s1, m2⟩
                        exact decShx L hc .sarx hic hosz hops m0 s1 m2
      | shrx d s1 s2 => rcases hm with ⟨_, hic, hosz, _, _, _, hops, m0, s1, m2⟩
                        exact decShx L hc .shrx hic hosz hops m0 s1 m2
      | popcnt d s =>
        rcases hm with ⟨_, hic, _, _, _, hops, m0, hs⟩
        have hc1 := op_clean_of_filter hc (hops ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        exact decRegRm L .popcnt hic trivial hops m0 (decodeAnyRmW?_of_matches hc1.1 hc1.2 hs)
      | tzcnt d s =>
        rcases hm with ⟨_, hic, _, _, _, hops, m0, hs⟩
        have hc1 := op_clean_of_filter hc (hops ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        exact decRegRm L .tzcnt hic trivial hops m0 (decodeAnyRmW?_of_matches hc1.1 hc1.2 hs)
      | lzcnt d s =>
        rcases hm with ⟨_, hic, _, _, _, hops, m0, hs⟩
        have hc1 := op_clean_of_filter hc (hops ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        exact decRegRm L .lzcnt hic trivial hops m0 (decodeAnyRmW?_of_matches hc1.1 hc1.2 hs)
      | adcx d s =>
        rcases hm with ⟨_, hic, hosz, hp66, _, _, hops, m0, hs⟩
        have hc1 := op_clean_of_filter hc (hops ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        exact decRegRm L .adcx hic ⟨hosz, hp66⟩ hops m0
          (decodeFixedRmW?_of_matches hc1.1 hc1.2 hs)
      | adox d s =>
        rcases hm with ⟨_, hic, hosz, hp66, _, _, hops, m0, hs⟩
        have hc1 := op_clean_of_filter hc (hops ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        exact decRegRm L .adox hic ⟨hosz, hp66⟩ hops m0
          (decodeFixedRmW?_of_matches hc1.1 hc1.2 hs)
      | cmovcc cc d s =>
        rcases hm with ⟨_, hic, _, _, _, hops, m0, hs⟩
        have hc1 := op_clean_of_filter hc (hops ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        exact decRegRm L (.cmovcc cc) hic trivial hops m0
          (decodeAnyRmW?_of_matches hc1.1 hc1.2 hs)
      | movsx d s =>
        rcases hm with ⟨_, hic, _, _, _, hops, hd, hdr, hs⟩
        cases d with
        | mem _ => exact False.elim hdr
        | reg _ => exact decExt L false hc hic hops hd hs
      | movzx d s =>
        rcases hm with ⟨_, hic, _, _, _, hops, hd, hdr, hs⟩
        cases d with
        | mem _ => exact False.elim hdr
        | reg _ => exact decExt L true hc hic hops hd hs
      | setcc cc d =>
        rcases hm with ⟨rfl, hic, hosz, o0, hops, hd⟩
        exact decSetcc L cc hc hic hosz hops hd
      | lea d a =>
        rcases hm with ⟨_, hic, _, o0, o1, hops, ⟨nm0, hr0, r0, rfl, rfl⟩, ⟨m, hm, hmem⟩⟩
        exact decLea L r0 a hic hops hr0 hm hmem
      | imul dst src1 src2 => cases dst with | some _ => cases hm | none => cases src1 with
        | mem _ => cases hm
        | reg d => rcases hm with ⟨_, hic, _, hm⟩; cases src2 with
          | regOrMem rm =>
            rcases hm with ⟨o0, o1, hops, ⟨nm0, hr0, r0, rfl, rfl⟩, hrm⟩
            have hc1 := op_clean_of_filter hc (hops ▸ List.mem_cons_of_mem _ List.mem_cons_self)
            obtain ⟨rm', hrm', hrma⟩ := decodeAnyRmW?_of_matches hc1.1 hc1.2 hrm
            exact decImul2 L r0 hic (Or.inl rfl) (s' := .regOrMem rm') hrma (by
              delta decodeToKrakenBody; rw [hic, hops]
              change ((o0.reg? >>= fun nm0 => decodeRegAny? nm0 >>= fun ⟨w1, d1⟩ =>
                  decodeRmW? w1 o1 >>= fun rm1 =>
                    some { len := x.len,
                           instr := .regular .W64 w1 (.imul none (.reg d1) (.regOrMem rm1)) }) >>=
                guardDirClean) = _
              rw [hr0]; change ((decodeRegAny? (regName w r0) >>= _) >>= guardDirClean) = _
              rw [decodeRegAny?_regName w r0]
              change ((decodeRmW? w o1 >>= _) >>= guardDirClean) = _
              rw [hrm']; rfl)
          | imm c =>
            rcases hm with ⟨o0, o1, o2, iv, hops, ⟨nm0, hr0, r0, rfl, rfl⟩,
              ⟨nm1, hr1, hm1⟩, himm, hm⟩
            exact decImulImm L r0 c hic hops hr0 hr1 hm1 himm hm
      | bswap d =>
        rcases hm with ⟨hw, hic, hosz, o0, hops, ⟨nm0, hr0, r0, rfl, rfl⟩⟩
        refine ⟨by rw [hic]; rfl,
          { len := x.len, instr := .regular .W64 w (.bswap (.low r0 w)) },
          ?_, rfl, fun _ _ _ => rfl⟩
        rcases hw with rfl | rfl <;> (
          delta decodeToKrakenBody; rw [hic, hops, hosz]
          change ((o0.reg? >>= fun nm0 => decodeRegAny? nm0 >>= fun ⟨w1, d1⟩ =>
              if w1 == .W32 || w1 == .W64 then
                some { len := x.len, instr := .regular .W64 w1 (.bswap d1) }
              else none) >>= guardDirClean) = _
          rw [hr0]; change ((decodeRegAny? _ >>= _) >>= guardDirClean) = _
          rw [decodeRegAny?_regName]; rfl)
      | rorx d s c =>
        rcases hm with ⟨_, hic, hosz, o0, o1, o2, n, hops, ⟨nm0, hr0, r0, rfl, rfl⟩,
          hs, hev, h0, _, himm⟩
        exact decRorx L r0 s c hc hic hosz hops hr0 hs hev h0 himm
      | mulx hi lo s =>
        rcases hm with ⟨_, hic, hosz, o0, o1, o2, hops, ⟨nm0, hr0, r0, rfl, rfl⟩,
          ⟨nm1, hr1, hm1⟩, hs⟩
        exact decMulx L r0 lo s hc hic hosz hops hr0 hr1 hm1 hs
      | jcc cc l =>
        rcases hm with ⟨rfl, hic, hosz, hp66, heosz, o0, hops, _, _, disp, himm, hrel⟩
        exact decJcc L cc l hic hosz hp66 heosz hops himm hrel
      | jmp tgt => cases tgt with
        | rel c => rcases hm with ⟨rfl, hic, hosz, hp66, heosz, o0, hops, hrel⟩
                   exact decJmp L false (.rel c) hic hosz hp66 heosz hc ⟨o0, hops, hrel⟩
        | reg r => rcases hm with ⟨rfl, hic, hosz, hp66, heosz, o0, nm, hops, hr0, hm0⟩
                   exact decJmp L false (.reg r) hic hosz hp66 heosz hc
                     ⟨o0, nm, hops, hr0, hm0⟩
        | mem a => rcases hm with ⟨rfl, hic, hosz, hp66, o0, m, hops, hmem, hm', _, heosz⟩
                   exact decJmp L false (.mem a) hic hosz hp66 heosz hc ⟨o0, m, hops, hmem, hm'⟩
      | call tgt => cases tgt with
        | rel c => rcases hm with ⟨rfl, hic, _, hosz, hp66, heosz, o0, hops, hrel⟩
                   exact decJmp L true (.rel c) hic hosz hp66 heosz hc ⟨o0, hops, hrel⟩
        | reg r => rcases hm with ⟨rfl, hic, hosz, hp66, heosz, o0, nm, hops, hr0, hm0⟩
                   exact decJmp L true (.reg r) hic hosz hp66 heosz hc
                     ⟨o0, nm, hops, hr0, hm0⟩
        | mem a => rcases hm with ⟨rfl, hic, hosz, hp66, o0, m, hops, hmem, hm', _, heosz⟩
                   exact decJmp L true (.mem a) hic hosz hp66 heosz hc ⟨o0, m, hops, hmem, hm'⟩
      | push src => cases src with | imm _ => cases hm | regOrMem rm => cases rm with
        | mem _ => cases hm
        | reg r => rcases hm with ⟨rfl, hic, hosz, heosz, _, _, hops, hr0, hm0⟩
                   exact decPushPop L pc false r hic hosz heosz hops hr0 hm0
      | pop d => cases d with | mem _ => cases hm | reg r =>
        rcases hm with ⟨rfl, hic, hosz, heosz, _, _, hops, hr0, hm0⟩
        exact decPushPop L pc true r hic hosz heosz hops hr0 hm0
      | ret =>
        rcases hm with ⟨rfl, hic, hosz, hp66, heosz, hops⟩
        refine ⟨by rw [hic]; rfl,
          { len := x.len, instr := .regular .W64 .W64 .ret }, ?_, rfl, fun _ _ _ => rfl⟩
        delta decodeToKrakenBody; rw [hic, hops, hosz, hp66, heosz]; rfl
      | prefetch hint _ =>
        cases hint with
        | t2 | nta => cases hm
        | t0 =>
          rcases hm with ⟨rfl, hic, hosz, o0, m, hops, hmem, _, hm'⟩
          obtain ⟨a', _, ha', _, _, _, _⟩ := @decodeAddr?_of_matches L _ _ pc x.len hm'
          refine ⟨by rw [hic]; rfl,
            { len := x.len, instr := .regular .W64 .W64 (.prefetch .t0 a') },
            ?_, rfl, fun _ _ _ => rfl⟩
          delta decodeToKrakenBody; rw [hic, hops, hosz]
          change ((decodeMem? o0 >>= fun a1 =>
            some { len := x.len, instr := .regular .W64 .W64 (.prefetch .t0 a1) }) >>=
              guardDirClean) = _
          delta decodeMem?; rw [hmem]; dsimp only [Option.bind]; rw [ha']; rfl
        | t1 =>
          rcases hm with ⟨rfl, hic, hosz, o0, m, hops, hmem, _, hm'⟩
          obtain ⟨a', _, ha', _, _, _, _⟩ := @decodeAddr?_of_matches L _ _ pc x.len hm'
          refine ⟨by rw [hic]; rfl,
            { len := x.len, instr := .regular .W64 .W64 (.prefetch .t1 a') },
            ?_, rfl, fun _ _ _ => rfl⟩
          delta decodeToKrakenBody; rw [hic, hops, hosz]
          change ((decodeMem? o0 >>= fun a1 =>
            some { len := x.len, instr := .regular .W64 .W64 (.prefetch .t1 a1) }) >>=
              guardDirClean) = _
          delta decodeMem?; rw [hmem]; dsimp only [Option.bind]; rw [ha']; rfl
      | nop =>
        cases w <;> (
          rcases hm with ⟨h1, h9, hlenEq, hic, hlo, hhi⟩
          exact decNop L _ h1 h9 hlenEq hic (fun h => (hlo h).1)
            (fun h => let ⟨o0, _, ho, hm0, _⟩ := hhi h; ⟨o0, ho, by rw [hm0]; rfl⟩))
      | movs _ | stos _ | cld | std | cbw | cwd | rcr _ _ | rcl _ _
      | movbe _ _ | bsf _ _ | bsr _ _ | bt _ _ | bts _ _ | btr _ _ | btc _ _ | xchg _ _
      | andn _ _ _ | bextr _ _ _ | blsi _ _ | blsmsk _ _ | blsr _ _ | bzhi _ _ _
      | pdep _ _ _ | pext _ _ _ | jrcxz _ | loop _ _ => cases hm

private theorem decodeToKraken_of_xedMatches (L : Labels) {x : XedDecodedInst} {ins : Instr}
    {pc : Int64} {sz : Nat} (hc : XedOpsClean x.ops) (hno : noBareRelLabelInstr ins = true)
    (hm : XedMatchesKraken x ins pc sz L.label!) :
    ∃ dec : DecodedX64Step, decodeToKraken x = some dec ∧ dec.len = sz ∧
      ∀ st next jmp,
        @Instr.interp (decLabels dec pc) dec.instr st ⟨pc, pc + Int64.ofNat sz⟩ next jmp =
        @Instr.interp L ins st ⟨pc, pc + Int64.ofNat sz⟩ next jmp := by
  obtain ⟨hf3, dec, hb, hlen, hi⟩ := decodeToKrakenBody_of_xedMatches L hc hno hm
  rcases hm with ⟨_, ⟨hasz, hseg, hlock, hrep⟩, _⟩
  have hp : decodePrefixOk x = true := by
    delta decodePrefixOk
    rw [beq_iff_eq.mpr hasz, beq_iff_eq.mpr hseg, beq_iff_eq.mpr hlock, hf3,
      beq_iff_eq.mpr hrep]
    rfl
  exact ⟨dec, by delta decodeToKraken; rw [hp, ite_eq_left rfl]; exact hb, hlen, hi⟩

/-- Every instruction produced by `decodeToKraken` satisfies `dirClean` (never emits `DF`/`MXCSR`
or string ops). -/
public theorem dirClean_of_decodeToKraken {x : XedDecodedInst} {dec : DecodedX64Step}
    (h : decodeToKraken x = some dec) : dirClean (.instr dec.instr) = true := by
  delta decodeToKraken at h
  cases hp : decodePrefixOk x with
  | false => rw [hp] at h; cases h
  | true =>
    rw [hp, ite_eq_left rfl] at h
    delta decodeToKrakenBody at h
    obtain ⟨s, _, hs⟩ := Option.bind_eq_some_iff.mp h
    delta guardDirClean at hs
    cases hc : dirClean (.instr s.instr) with
    | false => rw [hc] at hs; cases hs
    | true => rw [hc, ite_eq_left rfl] at hs; cases Option.some.inj hs; exact hc

/-- Constructive decoder completeness & semantic equivalence against
`XedKrakenDecodeRel` (`<= std3`). -/
public theorem decodeToKraken_of_decodeRel (L : Labels) {bs : List UInt8} {sz : Nat}
    {ins : Instr} {pc : Int64} (hno : noBareRelLabelInstr ins = true)
    (hrel : XedKrakenDecodeRel bs sz ins pc L.label!) :
    ∃ (x : XedDecodedInst) (dec : DecodedX64Step),
      decodeXed? (ByteArray.mk bs.toArray) = some x ∧ decodeToKraken x = some dec ∧
      dec.len = sz ∧ ∀ st next jmp,
        @Instr.interp (decLabels dec pc) dec.instr st ⟨pc, pc + Int64.ofNat sz⟩ next jmp =
        @Instr.interp L ins st ⟨pc, pc + Int64.ofNat sz⟩ next jmp := by
  obtain ⟨x, hxDec, hxMat⟩ := hrel
  obtain ⟨dec, hk, hlen, hi⟩ :=
    decodeToKraken_of_xedMatches L (xedDecodes_opsClean hxDec) hno hxMat
  exact ⟨x, dec, decodeXed?_complete hxDec, hk, hlen, hi⟩

/-- **Prefix-Free x86-64 Decode Determinism (`<= std3`):** variable byte lengths and interpreted
step semantics `@Instr.interp` are uniquely determined across all `XedKrakenDecodeRel` derivations
with `noBareRelLabelInstr`. -/
public theorem xedKrakenDecodeRel_deterministic {bs : List UInt8} {sz₁ sz₂ : Nat}
    {ins₁ ins₂ : Instr} {pc : Int64} {labels₁ labels₂ : Kraken.Label → Int64}
    (hno₁ : noBareRelLabelInstr ins₁ = true) (hno₂ : noBareRelLabelInstr ins₂ = true)
    (h₁ : XedKrakenDecodeRel bs sz₁ ins₁ pc labels₁)
    (h₂ : XedKrakenDecodeRel bs sz₂ ins₂ pc labels₂) :
    sz₁ = sz₂ ∧ ∀ st next jmp,
      @Instr.interp ⟨fun l => some (labels₁ l)⟩ ins₁ st ⟨pc, pc + Int64.ofNat sz₁⟩ next jmp =
      @Instr.interp ⟨fun l => some (labels₂ l)⟩ ins₂ st ⟨pc, pc + Int64.ofNat sz₂⟩ next jmp := by
  obtain ⟨x₁, dec₁, hx₁, hk₁, hl₁, ht₁⟩ :=
    decodeToKraken_of_decodeRel ⟨fun l => some (labels₁ l)⟩ hno₁ h₁
  obtain ⟨x₂, dec₂, hx₂, hk₂, hl₂, ht₂⟩ :=
    decodeToKraken_of_decodeRel ⟨fun l => some (labels₂ l)⟩ hno₂ h₂
  rw [hx₁] at hx₂; cases Option.some.inj hx₂; rw [hk₁] at hk₂; cases Option.some.inj hk₂
  have hsz : sz₁ = sz₂ := hl₁.symm.trans hl₂; subst hsz
  exact ⟨rfl, fun st next jmp => (ht₁ st next jmp).symm.trans (ht₂ st next jmp)⟩
end LeanQbe.T.Amd64.Native
