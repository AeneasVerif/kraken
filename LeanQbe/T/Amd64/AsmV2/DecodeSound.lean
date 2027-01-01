module

public import LeanQbe.T.Amd64.AsmV2.DecodeEnv

/-!
# Generic Pattern-to-Decode Bridge (`DecodeSound`, `<= std3`)

Zero `bv_decide`, zero `native_decide`, zero `sorry`. Proves `matchPatToks_of_scanPatToks`:
one generic structural induction handling ALL `409` usable 64-bit forms verified in
`RuleTableData` uniformly regardless of guard/NT order.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.AsmV2

open Kraken.X64

/-! ## 1. Private Atomic Pattern-Step Helpers -/

private theorem parseRegPat3_decide (p2 p1 p0 : XedBitVal) :
    ∀ (r : Fin 8),
      (match bitsToNatAux 0 [p2, p1, p0] with
       | some n => !(n == r.val) || matchBitVals [p2, p1, p0] (bits3 r.val) == some r.val
       | none => true) = true := by
  cases p2 <;> cases p1 <;> cases p0 <;> decide

private theorem parseRegPat?_spec_priv {rp : List XedBitVal} {rf : Option Nat} {r : Nat}
    (hr : r < 8) (h : parseRegPat? rp = some rf) (hrf : rf.all (· == r) = true) :
    rp.length = 3 ∧ matchBitVals rp (bits3 r) = some r := by
  dsimp only [parseRegPat?] at h
  cases hw : (rp == [.wild, .wild, .wild])
  · rw [hw, ite_eq_right Bool.false_ne_true] at h
    cases hlen : (rp.length == 3)
    · rw [hlen, ite_eq_right Bool.false_ne_true] at h; cases h
    · rw [hlen, ite_eq_left rfl, Option.map_eq_some_iff] at h
      rcases h with ⟨n, hn, rfl⟩
      dsimp only [Option.all] at hrf
      have h3 : rp.length = 3 := beq_iff_eq.mp hlen
      rcases rp with _ | ⟨p2, _ | ⟨p1, _ | ⟨p0, _ | _⟩⟩⟩
      all_goals try (cases h3; done)
      have hd := parseRegPat3_decide p2 p1 p0 ⟨r, hr⟩
      dsimp only at hd
      rw [hn] at hd; dsimp only at hd; rw [hrf] at hd
      exact ⟨rfl, beq_iff_eq.mp hd⟩
  · rw [hw, ite_eq_left rfl] at h
    rw [beq_iff_eq.mp hw]
    exact ⟨rfl, matchBitVals_wild3 hr⟩

private theorem takeBits_buf_exact_len (bytes : ByteArray) (off : Nat) (bs1 bs2 : List Bool) :
    takeBits bytes off (bs1 ++ bs2) bs1.length = some (bs1, off, bs2) := by
  induction bs1 with
  | nil => rfl
  | cons _ _ ih =>
    dsimp only [List.length_cons, List.cons_append, takeBits]; rw [ih]

private theorem matchPatToks_byte_single (pre : List UInt8) (b : UInt8) (tail : List UInt8)
    (env : FieldEnv) {bs : List XedBitVal} (hb : bits8ToByte? bs = some b) :
    matchPatToks (ByteArray.mk (pre ++ b :: tail).toArray) [.bits bs] env pre.length [] =
      some (env, pre.length + 1) := by
  obtain ⟨hlen, hm⟩ := bits8ToByte?_spec hb
  dsimp only [matchPatToks]
  rw [hlen, takeBits_8 pre b tail]; dsimp only
  rw [hm]; rfl

private theorem takeBits_empty_succ (pre : List UInt8) (b : UInt8) (tail : List UInt8)
    (y0 : Bool) (ys zs : List Bool) (hbyte : byteBitsMSB b = y0 :: (ys ++ zs)) :
    takeBits (ByteArray.mk (pre ++ b :: tail).toArray) pre.length [] (ys.length + 1) =
      some (y0 :: ys, pre.length + 1, zs) := by
  let bytes := ByteArray.mk (pre ++ b :: tail).toArray
  change (match readByteAt? bytes pre.length with
    | none => none
    | some byte =>
      match byteBitsMSB byte with
      | b1 :: rest =>
        match takeBits bytes (pre.length + 1) rest ys.length with
        | some (tl, off', buf') => some (b1 :: tl, off', buf')
        | none => none
      | [] => none) = some (y0 :: ys, pre.length + 1, zs)
  have hb0 := readByteAt?_append_0 pre (b :: tail)
  simp only [List.getElem?_cons_zero] at hb0
  rw [hb0]; dsimp only; rw [hbyte]; dsimp only
  rw [takeBits_buf_exact_len bytes (pre.length + 1) ys zs]

private theorem takeBits_5_of_byteBitsMSB (pre : List UInt8) (b : UInt8) (tail : List UInt8)
    (hi lo : Nat) (hbyte : byteBitsMSB b = bits5 hi ++ bits3 lo) :
    takeBits (ByteArray.mk (pre ++ b :: tail).toArray) pre.length [] 5 =
      some (bits5 hi, pre.length + 1, bits3 lo) := by
  have hlen5' : (bits5 hi).length = 5 := rfl
  cases hb5 : bits5 hi with
  | nil => rw [hb5] at hlen5'; cases hlen5'
  | cons y0 ys =>
    rw [hb5, List.cons_append] at hbyte
    have hys : ys.length = 4 := by rw [hb5, List.length_cons] at hlen5'; omega
    have htk := takeBits_empty_succ pre b tail y0 ys (bits3 lo) hbyte
    rw [hys] at htk; exact htk

private theorem matchPatToks_srm_pair (pre : List UInt8) (base : UInt8) (r : Reg64)
    (tail : List UInt8) (env : FieldEnv) {bs : List XedBitVal} {hi : Nat}
    (hbs : bits5ToNat? bs = some hi) (hbase : base.toNat = hi * 8) :
    let b := UInt8.ofNat (base.toNat + (regLo3 r).toNat)
    matchPatToks (ByteArray.mk (pre ++ b :: tail).toArray)
      [.bits bs, .capture "SRM" [.wild, .wild, .wild]] env pre.length [] =
      some (env.set "SRM" (regLo3 r).toNat, pre.length + 1) := by
  intro b
  obtain ⟨hlen5, hlt32, hm5⟩ := bits5ToNat?_spec hbs
  have hlo : (regLo3 r).toNat < 8 := (regLo3 r).isLt
  have hbyte : byteBitsMSB b = bits5 hi ++ bits3 (regLo3 r).toNat := by
    dsimp only [b]; rw [hbase]; exact byteBitsMSB_ofNat_5_3 hlt32 hlo
  have ht5 := takeBits_5_of_byteBitsMSB pre b tail hi (regLo3 r).toNat hbyte
  have ht3 : takeBits (ByteArray.mk (pre ++ b :: tail).toArray) (pre.length + 1)
      (bits3 (regLo3 r).toNat) 3 =
      some (bits3 (regLo3 r).toNat, pre.length + 1, []) :=
    takeBits_buf_exact_len (ByteArray.mk (pre ++ b :: tail).toArray)
      (pre.length + 1) (bits3 (regLo3 r).toNat) []
  have hlen3 : ([XedBitVal.wild, .wild, .wild] : List XedBitVal).length = 3 := rfl
  dsimp only [matchPatToks]
  rw [hlen5, ht5]; dsimp only
  rw [hm5]; dsimp only
  rw [hlen3, ht3]; dsimp only
  rw [matchBitVals_wild3 hlo]; rfl

private theorem matchPatToks_srm0_pair (pre : List UInt8) (hi : Nat) (tail : List UInt8)
    (env : FieldEnv) {bs : List XedBitVal} (hbs : bits5ToNat? bs = some hi) :
    let b := UInt8.ofNat (hi * 8)
    matchPatToks (ByteArray.mk (pre ++ b :: tail).toArray)
      [.bits bs, .capture "SRM" [.b0, .b0, .b0], .guard "SRM" .eq 0] env pre.length [] =
      some (env.set "SRM" 0, pre.length + 1) := by
  intro b
  obtain ⟨hlen5, hlt32, hm5⟩ := bits5ToNat?_spec hbs
  have hbyte : byteBitsMSB b = bits5 hi ++ bits3 0 := by
    rw [show b = UInt8.ofNat (hi * 8 + 0) from rfl]
    exact byteBitsMSB_ofNat_5_3 hlt32 (by decide)
  have ht5 := takeBits_5_of_byteBitsMSB pre b tail hi 0 hbyte
  have ht3 : takeBits (ByteArray.mk (pre ++ b :: tail).toArray) (pre.length + 1) (bits3 0) 3 =
      some (bits3 0, pre.length + 1, []) :=
    takeBits_buf_exact_len (ByteArray.mk (pre ++ b :: tail).toArray)
      (pre.length + 1) (bits3 0) []
  have hm0 : matchBitVals [.b0, .b0, .b0] (bits3 0) = some 0 := rfl
  have hlen3 : ([XedBitVal.b0, .b0, .b0] : List XedBitVal).length = 3 := rfl
  have hev : evalGuard (env.set "SRM" 0) "SRM" .eq 0 = true := by
    dsimp only [evalGuard]; rw [FieldEnv.get_set_eq]; rfl
  dsimp only [matchPatToks]
  rw [hlen5, ht5]; dsimp only
  rw [hm5]; dsimp only
  rw [hlen3, ht3]; dsimp only
  rw [hm0]; dsimp only
  rw [hev]; rfl

private theorem matchPatToks_modrm_seq (pre : List UInt8) (reg3 : BitVec 3) (rm : Rm)
    (tail : List UInt8) (env : FieldEnv) (modPat rp : List XedBitVal) (op : XedGuardOp)
    (mv : Nat) (rf : Option Nat)
    (hmod : match rm with
      | .reg _ => modPat = [.b1, .b1] ∧ op = .eq ∧ mv = 3
      | .mem _ => modPat = [.wild, .wild] ∧ op = .neq ∧ mv = 3)
    (hrp : parseRegPat? rp = some rf) (hrf : rf.all (· == reg3.toNat) = true) :
    matchPatToks (ByteArray.mk (pre ++ rmModRMByte reg3 rm :: tail).toArray)
      [.capture "MOD" modPat, .guard "MOD" op mv, .capture "REG" rp,
       .capture "RM" [.wild, .wild, .wild]] env pre.length [] =
      some ((((env.set "MOD" (rmModVal rm)).set "REG" reg3.toNat).set "RM" (rmRmVal rm)),
        pre.length + 1) := by
  have hm4 : rmModVal rm < 4 := by
    cases rm with
    | reg _ => dsimp only [rmModVal]; decide
    | mem a =>
      cases a <;> dsimp only [rmModVal] <;> first | decide | exact (dispMod _).isLt
  have hreg8 : reg3.toNat < 8 := reg3.isLt
  have hrm8 : rmRmVal rm < 8 := by
    cases rm with
    | reg r => exact (regLo3 r).isLt
    | mem a =>
      cases a with
      | baseDisp b _ =>
        dsimp only [rmRmVal]
        cases (b == .rsp || b == .r12)
        · rw [ite_eq_right Bool.false_ne_true]; exact (regLo3 b).isLt
        · rw [ite_eq_left rfl]; decide
      | sib _ _ _ _ => dsimp only [rmRmVal]; decide
      | idxOnly _ _ _ => dsimp only [rmRmVal]; decide
      | ripRel _ => dsimp only [rmRmVal]; decide
  have hbyte : byteBitsMSB (rmModRMByte reg3 rm) =
      bits2 (rmModVal rm) ++ bits3 reg3.toNat ++ bits3 (rmRmVal rm) := by
    delta rmModRMByte mkModRM
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm4, Nat.mod_eq_of_lt hrm8]
    exact byteBitsMSB_ofNat_2_3_3 hm4 hreg8 hrm8
  have hlenMod : modPat.length = 2 := by
    cases rm <;> rcases hmod with ⟨rfl, _⟩ <;> rfl
  obtain ⟨hlenRp, hmRp⟩ := parseRegPat?_spec_priv hreg8 hrp hrf
  have hmMod : matchBitVals modPat (bits2 (rmModVal rm)) = some (rmModVal rm) := by
    cases rm
    · rcases hmod with ⟨rfl, _⟩; dsimp only [rmModVal]; decide
    · rcases hmod with ⟨rfl, _⟩; exact matchBitVals_wild2 hm4
  have hguard : evalGuard (env.set "MOD" (rmModVal rm)) "MOD" op mv = true := by
    cases rm with
    | reg _ =>
      rcases hmod with ⟨_, rfl, rfl⟩
      dsimp only [evalGuard, rmModVal]; rw [FieldEnv.get_set_eq]; rfl
    | mem a =>
      rcases hmod with ⟨_, rfl, rfl⟩
      have hne3 : rmModVal (.mem a) ≠ 3 := by
        cases a with
        | baseDisp _ d => cases d <;> dsimp only [rmModVal, dispMod] <;> decide
        | sib _ _ _ d => cases d <;> dsimp only [rmModVal, dispMod] <;> decide
        | idxOnly _ _ _ => dsimp only [rmModVal]; decide
        | ripRel _ => dsimp only [rmModVal]; decide
      dsimp only [evalGuard]; rw [FieldEnv.get_set_eq]
      exact bne_iff_ne.mpr hne3
  cases hb2 : bits2 (rmModVal rm) with
  | nil => have : (bits2 (rmModVal rm)).length = 2 := rfl; rw [hb2] at this; cases this
  | cons x0 rest2 =>
    have hb2len : rest2.length = 1 := by
      have : (bits2 (rmModVal rm)).length = 2 := rfl; rw [hb2, List.length_cons] at this; omega
    have hb_eq : byteBitsMSB (rmModRMByte reg3 rm) =
        x0 :: (rest2 ++ (bits3 reg3.toNat ++ bits3 (rmRmVal rm))) := by
      rw [hbyte, hb2]; simp only [List.cons_append, List.append_assoc]
    have htk2 :
        takeBits (ByteArray.mk (pre ++ rmModRMByte reg3 rm :: tail).toArray) pre.length [] 2 =
        some (bits2 (rmModVal rm), pre.length + 1, bits3 reg3.toNat ++ bits3 (rmRmVal rm)) := by
      have htk1 := takeBits_empty_succ pre (rmModRMByte reg3 rm) tail x0 rest2
        (bits3 reg3.toNat ++ bits3 (rmRmVal rm)) hb_eq
      rw [hb2len, ← hb2] at htk1; exact htk1
    have htk3a : takeBits (ByteArray.mk (pre ++ rmModRMByte reg3 rm :: tail).toArray)
        (pre.length + 1) (bits3 reg3.toNat ++ bits3 (rmRmVal rm)) 3 =
        some (bits3 reg3.toNat, pre.length + 1, bits3 (rmRmVal rm)) :=
      takeBits_buf_exact_len (ByteArray.mk (pre ++ rmModRMByte reg3 rm :: tail).toArray)
        (pre.length + 1) (bits3 reg3.toNat) (bits3 (rmRmVal rm))
    have htk3b : takeBits (ByteArray.mk (pre ++ rmModRMByte reg3 rm :: tail).toArray)
        (pre.length + 1) (bits3 (rmRmVal rm)) 3 =
        some (bits3 (rmRmVal rm), pre.length + 1, []) :=
      takeBits_buf_exact_len (ByteArray.mk (pre ++ rmModRMByte reg3 rm :: tail).toArray)
        (pre.length + 1) (bits3 (rmRmVal rm)) []
    have hlen3 : ([XedBitVal.wild, .wild, .wild] : List XedBitVal).length = 3 := rfl
    dsimp only [matchPatToks]
    rw [hlenMod, htk2]; dsimp only
    rw [hmMod]; dsimp only
    rw [hguard, ite_eq_left rfl]
    rw [hlenRp, htk3a]; dsimp only
    rw [hmRp]; dsimp only
    rw [hlen3, htk3b]; dsimp only
    rw [matchBitVals_wild3 hrm8]; rfl

/-! ## 2. Per-Token Step Lemmas (`stepPatTok_*`) & `matchPatToks_of_scanPatToks` -/

private def DescEndRel (d : XedFormDesc) (stEnd : PatScanState) : Prop :=
  d.key.opcodes = stEnd.opcodes ∧
  d.key.srmBase? = stEnd.srmBase? ∧
  d.key.modIs3? = stEnd.modIs3? ∧
  d.key.regFixed? = stEnd.regFixed? ∧
  d.key.immShape = stEnd.immShape ∧
  !(d.key.isVex && rolesUseZmm d.roles) = true ∧
  stEnd.seenVex = d.key.isVex ∧
  stEnd.seenEvex = rolesUseZmm d.roles ∧
  (if d.key.isVex || rolesUseZmm d.roles then d.mapNo = stEnd.reqMap?.getD 1
   else stEnd.reqMap?.all (· == d.mapNo) = true) ∧
  (if rolesUseZmm d.roles then stEnd.vexVl = 2
   else if d.key.isVex && !isVexLigIclass d.key.iclass then
     stEnd.vexVl = (if rolesUseYmm d.roles then 1 else 0)
   else stEnd.seenVexVl = false) ∧
  stEnd.req66? = d.key.req66? ∧
  stEnd.reqF3 = d.key.reqF3 ∧
  stEnd.reqRexW? = d.key.reqRexW? ∧
  stEnd.vexPp = d.key.vexPp ∧
  stEnd.reqNovsr = d.reqNovsr ∧
  stEnd.reqNoRexB =
    (!d.key.isVex && !rolesUseZmm d.roles && d.roles.isEmpty &&
      d.key.opcodes == [0x90] && d.key.iclass == "NOP") ∧
  stEnd.hasDf64 = d.hasDf64 ∧
  stEnd.hasForce64 = d.hasForce64 ∧
  (stEnd.modIs3? == some false) = stEnd.seenModrmNt ∧
  stEnd.seenImmune66 = (d.key.iclass == "ADCX" || d.key.iclass == "ADOX") ∧
  (stEnd.seenImmune66 &&
    (stEnd.hasDf64 || stEnd.hasForce64 || stEnd.immShape != .none ||
     stEnd.opcodes != [0x0F, 0x38, 0xF6])) = false ∧
  stEnd.seenRefining66 = (rolesHasVec d.roles && isRefining66Iclass d.key.iclass) ∧
  (stEnd.seenRefining66 &&
    (stEnd.seenVex || stEnd.seenEvex || stEnd.hasDf64 || stEnd.hasForce64 ||
     stEnd.immShape == .simmz || stEnd.immShape == .uimmv)) = false ∧
  (if rolesUseZmm d.roles && stEnd.modIs3? == some false then
      (stEnd.evexEsize * stEnd.evexNelem) / 8 == descExpectedDispScale d.key.iclass
    else stEnd.evexEsize == 0 && stEnd.evexNelem == 0) = true

private theorem DescEndRel.opc {d : XedFormDesc} {s : PatScanState}
    (h : DescEndRel d s) : d.key.opcodes = s.opcodes := h.1
private theorem DescEndRel.srm {d : XedFormDesc} {s : PatScanState}
    (h : DescEndRel d s) : d.key.srmBase? = s.srmBase? := h.2.1
private theorem DescEndRel.mod {d : XedFormDesc} {s : PatScanState}
    (h : DescEndRel d s) : d.key.modIs3? = s.modIs3? := h.2.2.1
private theorem DescEndRel.reg {d : XedFormDesc} {s : PatScanState}
    (h : DescEndRel d s) : d.key.regFixed? = s.regFixed? := h.2.2.2.1
private theorem DescEndRel.imm {d : XedFormDesc} {s : PatScanState}
    (h : DescEndRel d s) : d.key.immShape = s.immShape := h.2.2.2.2.1
private theorem DescEndRel.disj {d : XedFormDesc} {s : PatScanState}
    (h : DescEndRel d s) : !(d.key.isVex && rolesUseZmm d.roles) = true := h.2.2.2.2.2.1
private theorem DescEndRel.vex {d : XedFormDesc} {s : PatScanState}
    (h : DescEndRel d s) : s.seenVex = d.key.isVex := h.2.2.2.2.2.2.1
private theorem DescEndRel.evex {d : XedFormDesc} {s : PatScanState}
    (h : DescEndRel d s) : s.seenEvex = rolesUseZmm d.roles := h.2.2.2.2.2.2.2.1
private theorem DescEndRel.map {d : XedFormDesc} {s : PatScanState}
    (h : DescEndRel d s) :
    if d.key.isVex || rolesUseZmm d.roles then d.mapNo = s.reqMap?.getD 1
    else s.reqMap?.all (· == d.mapNo) = true := h.2.2.2.2.2.2.2.2.1
private theorem DescEndRel.vl {d : XedFormDesc} {s : PatScanState}
    (h : DescEndRel d s) :
    if rolesUseZmm d.roles then s.vexVl = 2
    else if d.key.isVex && !isVexLigIclass d.key.iclass then
      s.vexVl = (if rolesUseYmm d.roles then 1 else 0)
    else s.seenVexVl = false := h.2.2.2.2.2.2.2.2.2.1
private theorem DescEndRel.req66 {d : XedFormDesc} {s : PatScanState}
    (h : DescEndRel d s) : s.req66? = d.key.req66? := h.2.2.2.2.2.2.2.2.2.2.1
private theorem DescEndRel.reqF3 {d : XedFormDesc} {s : PatScanState}
    (h : DescEndRel d s) : s.reqF3 = d.key.reqF3 := h.2.2.2.2.2.2.2.2.2.2.2.1
private theorem DescEndRel.rexW {d : XedFormDesc} {s : PatScanState}
    (h : DescEndRel d s) : s.reqRexW? = d.key.reqRexW? := h.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem DescEndRel.pp {d : XedFormDesc} {s : PatScanState}
    (h : DescEndRel d s) : s.vexPp = d.key.vexPp := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem DescEndRel.novsr {d : XedFormDesc} {s : PatScanState}
    (h : DescEndRel d s) : s.reqNovsr = d.reqNovsr := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem DescEndRel.noRexB {d : XedFormDesc} {s : PatScanState}
    (h : DescEndRel d s) :
    s.reqNoRexB =
      (!d.key.isVex && !rolesUseZmm d.roles && d.roles.isEmpty &&
        d.key.opcodes == [0x90] && d.key.iclass == "NOP") := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem DescEndRel.df {d : XedFormDesc} {s : PatScanState}
    (h : DescEndRel d s) : s.hasDf64 = d.hasDf64 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem DescEndRel.f64 {d : XedFormDesc} {s : PatScanState}
    (h : DescEndRel d s) : s.hasForce64 = d.hasForce64 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem DescEndRel.modNt {d : XedFormDesc} {s : PatScanState}
    (h : DescEndRel d s) : (s.modIs3? == some false) = s.seenModrmNt :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem DescEndRel.imm66 {d : XedFormDesc} {s : PatScanState}
    (h : DescEndRel d s) : s.seenImmune66 = (d.key.iclass == "ADCX" || d.key.iclass == "ADOX") :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem DescEndRel.imm66Ok {d : XedFormDesc} {s : PatScanState}
    (h : DescEndRel d s) :
    (s.seenImmune66 &&
      (s.hasDf64 || s.hasForce64 || s.immShape != .none ||
       s.opcodes != [0x0F, 0x38, 0xF6])) = false :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem DescEndRel.ref66 {d : XedFormDesc} {s : PatScanState}
    (h : DescEndRel d s) :
    s.seenRefining66 = (rolesHasVec d.roles && isRefining66Iclass d.key.iclass) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem DescEndRel.ref66Ok {d : XedFormDesc} {s : PatScanState}
    (h : DescEndRel d s) :
    (s.seenRefining66 &&
      (s.seenVex || s.seenEvex || s.hasDf64 || s.hasForce64 ||
       s.immShape == .simmz || s.immShape == .uimmv)) = false :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem DescEndRel.scale {d : XedFormDesc} {s : PatScanState}
    (h : DescEndRel d s) :
    (if rolesUseZmm d.roles && s.modIs3? == some false then
        (s.evexEsize * s.evexNelem) / 8 == descExpectedDispScale d.key.iclass
      else s.evexEsize == 0 && s.evexNelem == 0) = true :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem not_or4_true {a b c d : Bool} (h : !(a || b || c || d) = true) :
    a = false ∧ b = false ∧ c = false ∧ d = false := by
  cases a <;> cases b <;> cases c <;> cases d <;> first | exact ⟨rfl, rfl, rfl, rfl⟩ | cases h

private theorem not_or3_true {a b c : Bool} (h : !(a || b || c) = true) :
    a = false ∧ b = false ∧ c = false := by
  cases a <;> cases b <;> cases c <;> first | exact ⟨rfl, rfl, rfl⟩ | cases h

private theorem option_eq_none_of_isSome_false {α : Type} {o : Option α} (h : o.isSome = false) :
    o = none := by
  cases o <;> first | rfl | cases h

private theorem envAt_modrmNt_false (p : EncPacket) (st : PatScanState) (env : FieldEnv)
    (hntF : st.seenModrmNt = false) :
    (match p.modrm?, st.seenModrmNt with
     | some (_, .mem a), true =>
       env.get "REXX" = (if (addrRexXB a).1 then 1 else 0) →
       env.get "REXB" = (if (addrRexXB a).2 then 1 else 0) →
       evalXedMem env =
         expectedXedMemScaled
           (if env.get "VEXVALID" == 2 then (st.evexEsize * st.evexNelem) / 8 else 1) a
     | _, _ => True) := by
  rw [hntF]
  cases p.modrm? with
  | none => trivial
  | some pr => rcases pr with ⟨_, rm⟩; cases rm <;> trivial

private theorem envAt_modIs3_none (p : EncPacket) (st : PatScanState) (env : FieldEnv)
    (hmodN : st.modIs3? = none) :
    (match p.modrm?, st.modIs3? with
     | some (reg3, rm), some _ =>
       env.get "MOD" = rmModVal rm ∧ env.get "REG" = reg3.toNat ∧ env.get "RM" = rmRmVal rm
     | _, _ => True) := by
  rw [hmodN]
  cases p.modrm? <;> trivial

private theorem envAt_srm_none_left {p : EncPacket} (st : PatScanState) (env : FieldEnv)
    (hsrmN : p.srm? = none) :
    (match p.srm?, st.srmBase? with
     | some (_, r), some _ => env.get "SRM" = (regLo3 r).toNat
     | _, _ => True) := by
  rw [hsrmN]; trivial

private theorem envAt_srm_none_right (p : EncPacket) {st : PatScanState} (env : FieldEnv)
    (hsrmN : st.srmBase? = none) :
    (match p.srm?, st.srmBase? with
     | some (_, r), some _ => env.get "SRM" = (regLo3 r).toNat
     | _, _ => True) := by
  rw [hsrmN]; cases p.srm? <;> trivial

private theorem matchPatToks_nil_of_end {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {stEnd : PatScanState} {env : FieldEnv} {tail : List UInt8}
    (hmatch : PacketMatchesDesc p isOne isRel d = true)
    (he : DescEndRel d stEnd) (hEnv : EnvAt p d isOne isRel stEnd env) :
    matchPatToks (ByteArray.mk (encodePacket p ++ tail).toArray) [] env
      (scanPreBytes p stEnd).length [] = some (env, (encodePacket p).length) ∧
    FinalEnvAt p d isOne isRel env := by
  have hOpc : p.opcodes = stEnd.opcodes := (hmatch_opcodes hmatch).trans he.opc
  have hsrmEq : p.srm?.map Prod.fst = stEnd.srmBase? := (hmatch_srm hmatch).trans he.srm
  have hmodEq : p.modrm?.isSome = stEnd.modIs3?.isSome ∧
      (stEnd.seenModrmNt = true ↔ ∃ reg3 a, p.modrm? = some (reg3, .mem a)) := by
    rcases hmatch_modOk hmatch with
      ⟨hpm, hm3, _⟩ | ⟨reg3, r, hpm, hm3, _⟩ | ⟨reg3, a, hpm, hm3, _⟩
    · have he3 : stEnd.modIs3? = none := he.mod.symm.trans hm3
      have hnt : stEnd.seenModrmNt = false := by rw [← he.modNt, he3]; rfl
      rw [hpm, he3, hnt]
      exact ⟨rfl, ⟨(fun h => by cases h), (fun h => by rcases h with ⟨_, _, h⟩; cases h)⟩⟩
    · have he3 : stEnd.modIs3? = some true := he.mod.symm.trans hm3
      have hnt : stEnd.seenModrmNt = false := by rw [← he.modNt, he3]; rfl
      rw [hpm, he3, hnt]
      exact ⟨rfl, ⟨(fun h => by cases h), (fun h => by rcases h with ⟨_, _, h⟩; cases h)⟩⟩
    · have he3 : stEnd.modIs3? = some false := he.mod.symm.trans hm3
      have hnt : stEnd.seenModrmNt = true := by rw [← he.modNt, he3]; rfl
      rw [hpm, he3, hnt]
      exact ⟨rfl, ⟨fun _ => ⟨reg3, a, rfl⟩, fun _ => rfl⟩⟩
  have himmEq : stEnd.immShape = .none → encodeImm p.imm = [] :=
    fun hnone => hmatch_encodeImm_nil_of_none hmatch (he.imm.trans hnone)
  have hmnt : stEnd.seenModrmNt = true → stEnd.modIs3?.isSome = true := by
    intro hnt; rw [← he.modNt] at hnt
    cases hmm : stEnd.modIs3? with
    | none => rw [hmm] at hnt; cases hnt
    | some _ => rfl
  have hpreLen : (scanPreBytes p stEnd).length = (encodePacket p).length := by
    have hsb : stEnd.srmBase?.isSome = false → srmBytes p = [] := by
      intro hf; cases hsr : p.srm?
      · dsimp only [srmBytes]; rw [hsr]
      · rw [hsr, Option.map_some] at hsrmEq; rw [← hsrmEq] at hf; cases hf
    have hmb : stEnd.modIs3?.isSome = false → modrmHeadBytes p = [] := by
      intro hf; cases hpm : p.modrm?
      · dsimp only [modrmHeadBytes]; rw [hpm]
      · rw [hpm, hf] at hmodEq; cases hmodEq.1
    have htb : stEnd.seenModrmNt = false → modrmTailBytes p = [] := by
      intro hf; cases hpm : p.modrm?
      · dsimp only [modrmTailBytes]; rw [hpm]
      · next pr => rcases pr with ⟨_, rm⟩; cases rm with
        | reg _ => dsimp only [modrmTailBytes]; rw [hpm]; rfl
        | mem _ =>
          have h2 := hmodEq.2.mpr ⟨_, _, hpm⟩
          rw [hf] at h2; cases h2
    have henc := scanPre_append_rem p stEnd [] (by rw [List.append_nil]; exact hOpc) (fun _ => rfl)
      (fun hf _ => hsb hf) (fun hf _ => hmb hf) (fun hf _ => htb hf) hmnt
    have hrem : scanRemBytes p stEnd = [] := by
      delta scanRemBytes
      have hd : p.opcodes.drop stEnd.opcodes.length = [] := by rw [hOpc]; exact List.drop_length
      rw [hd]
      cases hs1 : stEnd.srmBase?.isSome <;> cases hm1 : stEnd.modIs3?.isSome <;>
        cases hn1 : stEnd.seenModrmNt <;> cases hi1 : (stEnd.immShape != .none)
      all_goals
        try rw [hsb hs1]
        try rw [hmb hm1]
        try rw [htb hn1]
        try rw [himmEq (bne_eq_false_iff_eq.mp hi1)]
        rfl
    rw [hrem, List.append_nil] at henc; rw [henc]
  have hclrEq : (stEnd.seenImmune66 || stEnd.seenRefining66) =
      (d.key.iclass == "ADCX" || d.key.iclass == "ADOX" ||
        (rolesHasVec d.roles && isRefining66Iclass d.key.iclass)) := by
    rw [he.imm66, he.ref66, Bool.or_assoc]
  refine ⟨by dsimp only [matchPatToks, List.isEmpty]; rw [hpreLen]; rfl, ?_⟩
  refine ⟨hclrEq ▸ hEnv.1, fun hdf ho => hEnv.2.1 (by rw [he.df, he.f64]; exact hdf) ho,
    ?_, ?_, ?_, ?_⟩
  · cases hsr : p.srm? with
    | none => trivial
    | some sr =>
      have h3 := hEnv.2.2.1
      cases hs : stEnd.srmBase? with
      | none => rw [hsr, hs] at hsrmEq; cases hsrmEq
      | some _ => rw [hsr, hs] at h3; exact h3
  · cases hpm : p.modrm? with
    | none => trivial
    | some pr =>
      have h4 := hEnv.2.2.2.1
      cases hmi : stEnd.modIs3? with
      | none => rw [hpm, hmi] at hmodEq; cases hmodEq.1
      | some _ => rw [hpm, hmi] at h4; exact h4
  · cases hpm : p.modrm? with
    | none => trivial
    | some pr => rcases pr with ⟨_, rm⟩; cases rm with
      | reg _ => trivial
      | mem a =>
        have h5 := hEnv.2.2.2.2.2.1
        have hnt : stEnd.seenModrmNt = true := hmodEq.2.mpr ⟨_, _, hpm⟩
        rw [hpm, hnt] at h5
        have hmF : (stEnd.modIs3? == some false) = true := by rw [he.modNt, hnt]
        rw [hmatch_dispScale_eq hmatch he.disj hEnv.1 hmF he.scale] at h5
        exact h5
  · cases hi : (stEnd.immShape != .none)
    · exact hmatch_immEnvAt_of_none hmatch (he.imm.trans (bne_eq_false_iff_eq.mp hi)) env
    · exact hEnv.2.2.2.2.2.2.1 hi

private theorem stepPatTok_bits {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {st stEnd : PatScanState} {env : FieldEnv} {bs : List XedBitVal} {rest : List XedPatTok}
    {tail : List UInt8}
    (hmatch : PacketMatchesDesc p isOne isRel d = true)
    (he : DescEndRel d stEnd)
    (hnb : !((st.seenRep0 || st.reqNotF3) && st.reqF3) = true)
    (hmnt : st.seenModrmNt = true → st.modIs3?.isSome = true)
    (hs : scanPatToks st (.bits bs :: rest) = some stEnd)
    (hEnv : EnvAt p d isOne isRel st env) :
    ∃ rest' st' env', rest'.length < (.bits bs :: rest).length ∧
      !((st'.seenRep0 || st'.reqNotF3) && st'.reqF3) = true ∧
      (st'.seenModrmNt = true → st'.modIs3?.isSome = true) ∧
      scanPatToks st' rest' = some stEnd ∧ ScanMono st' stEnd ∧
      EnvAt p d isOne isRel st' env' ∧
      (∀ env₂, matchPatToks (ByteArray.mk (encodePacket p ++ tail).toArray) rest' env'
          (scanPreBytes p st').length [] = some (env₂, (encodePacket p).length) →
        matchPatToks (ByteArray.mk (encodePacket p ++ tail).toArray) (.bits bs :: rest) env
          (scanPreBytes p st).length [] = some (env₂, (encodePacket p).length)) := by
  rcases scanPatToks_bits_elim hs with
    ⟨b, hb, hok, hs'⟩ | ⟨hi, rest2, _, h5s, hrest, hok, hs'⟩ | ⟨hi, rest2, _, h5s, hrest, hok, hs'⟩
  · have hokF := not_or4_true hok
    let st1 := { st with opcodes := st.opcodes ++ [b] }
    have hmono1 := scanPatToks_mono (st := st1) hnb hmnt hs'
    rcases hmono1.opPrefix with ⟨ex1, hex1⟩
    have hOpcEnd : p.opcodes = st.opcodes ++ (b :: ex1) := by
      have hpo := hmatch_opcodes hmatch
      rw [hpo, he.opc, hex1]; dsimp only [st1]
      simp only [List.append_assoc, List.singleton_append]
    have hpreEq : encodePacket p ++ tail =
        scanPreBytes p st ++ b ::
          ((ex1 ++ srmBytes p ++ modrmHeadBytes p ++
            modrmTailBytes p ++ encodeImm p.imm) ++ tail) := by
      have henc := scanPre_append_rem p st (b :: ex1)
        hOpcEnd
        (fun hbad => by rw [hokF.1, hokF.2.1, hokF.2.2.2, hokF.2.2.1] at hbad; cases hbad)
        (fun _ h => by rw [hokF.2.1, hokF.2.2.2, hokF.2.2.1] at h; cases h)
        (fun _ h => by rw [hokF.2.2.2, hokF.2.2.1] at h; cases h)
        (fun _ h => by rw [hokF.2.2.1] at h; cases h) hmnt
      rw [← henc]
      have hrem : scanRemBytes p st =
          b :: (ex1 ++ srmBytes p ++ modrmHeadBytes p ++
            modrmTailBytes p ++ encodeImm p.imm) := by
        delta scanRemBytes
        rw [hokF.1, hokF.2.1, hokF.2.2.1, hokF.2.2.2, hOpcEnd, List.drop_left]
        simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, List.cons_append,
          List.append_assoc]
      rw [hrem]; simp only [List.cons_append, List.append_assoc]
    have hstep : matchPatToks (ByteArray.mk (encodePacket p ++ tail).toArray) [.bits bs] env
        (scanPreBytes p st).length [] = some (env, (scanPreBytes p st1).length) := by
      have hlen1 : (scanPreBytes p st1).length = (scanPreBytes p st).length + 1 := by
        delta scanPreBytes; dsimp only [st1]
        rw [hokF.1, hokF.2.1, hokF.2.2.1, hokF.2.2.2]
        simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, List.length_append,
          List.length_singleton, Nat.add_assoc]
      rw [hpreEq, hlen1]
      exact matchPatToks_byte_single (scanPreBytes p st) b _ env hb
    refine ⟨rest, st1, env, Nat.lt_succ_self _, hnb, hmnt,
      hs', hmono1, hEnv, fun env₂ hm => ?_⟩
    rw [show (XedPatTok.bits bs :: rest) = [.bits bs] ++ rest from rfl,
      matchPatToks_append _ [.bits bs] rest env (scanPreBytes p st).length [] hstep]
    exact hm
  · subst hrest
    have hokF := not_or3_true hok
    have hntF : st.seenModrmNt = false := by
      cases hnt : st.seenModrmNt
      · rfl
      · have hm := hmnt hnt; rw [hokF.2.1] at hm; cases hm
    let base := UInt8.ofNat (hi * 8)
    let st1 := { st with srmBase? := some base }
    have hmono1 := scanPatToks_mono (st := st1) hnb hmnt hs'
    have hOpcEq : p.opcodes = st.opcodes := by
      rw [hmatch_opcodes hmatch, he.opc]
      exact hmono1.opFrozen (by dsimp only [st1]; simp only [Option.isSome_some, Bool.true_or])
    have hsrmEnd : d.key.srmBase? = some base := he.srm.trans (hmono1.srmEq rfl)
    have hpSrm : ∃ r, p.srm? = some (base, r) := by
      have hps := hmatch_srm hmatch
      rw [hsrmEnd] at hps
      cases hs0 : p.srm? with
      | none => rw [hs0] at hps; cases hps
      | some sr =>
        rcases sr with ⟨b0, r⟩; rw [hs0] at hps
        injection hps with hb0; subst hb0; exact ⟨r, rfl⟩
    rcases hpSrm with ⟨r, hr⟩
    have hbaseEq : base.toNat = hi * 8 :=
      toNat_ofNat_lt_256 (by have := (bits5ToNat?_spec h5s).2.1; omega)
    have hpreEq : encodePacket p ++ tail =
        scanPreBytes p st ++ (UInt8.ofNat (base.toNat + (regLo3 r).toNat)) ::
          ((modrmHeadBytes p ++ modrmTailBytes p ++ encodeImm p.imm) ++ tail) := by
      have henc := scanPre_append_rem p st [] (by rw [List.append_nil]; exact hOpcEq)
        (fun _ => rfl)
        (fun _ h => by rw [hokF.2.1, hntF, hokF.2.2] at h; cases h)
        (fun _ h => by rw [hntF, hokF.2.2] at h; cases h)
        (fun _ h => by rw [hokF.2.2] at h; cases h)
        (fun h => by rw [hntF] at h; cases h)
      rw [← henc]
      have hrem : scanRemBytes p st =
          (UInt8.ofNat (base.toNat + (regLo3 r).toNat)) ::
            (modrmHeadBytes p ++ modrmTailBytes p ++ encodeImm p.imm) := by
        delta scanRemBytes
        rw [hokF.1, hokF.2.1, hokF.2.2, hntF, hOpcEq, List.drop_length]
        dsimp only [srmBytes]; rw [hr]
        simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, List.nil_append,
          List.cons_append, List.append_assoc]
      rw [hrem]; simp only [List.cons_append, List.append_assoc]
    let env1 := env.set "SRM" (regLo3 r).toNat
    have hstep : matchPatToks (ByteArray.mk (encodePacket p ++ tail).toArray)
        [.bits bs, .capture "SRM" [.wild, .wild, .wild]] env (scanPreBytes p st).length [] =
        some (env1, (scanPreBytes p st1).length) := by
      have hlen1 : (scanPreBytes p st1).length = (scanPreBytes p st).length + 1 := by
        delta scanPreBytes; dsimp only [st1, srmBytes]; rw [hr, hokF.1, hokF.2.1, hokF.2.2, hntF]
        simp only [Option.isSome_some, Bool.false_eq_true, ↓reduceIte, List.append_nil,
          List.length_append, List.length_singleton, Nat.add_assoc]
      rw [hpreEq, hlen1]
      exact matchPatToks_srm_pair (scanPreBytes p st) base r _ env h5s hbaseEq
    have hEnv1 : EnvAt p d isOne isRel st1 env1 := by
      have hmodN := option_eq_none_of_isSome_false hokF.2.1
      refine ⟨spineEnvInv_set hEnv.1 (by decide) (fun _ => by decide) _,
        fun hdf ho => by
          rw [FieldEnv.get_set_ne _ (by decide)]
          rw [FieldEnv.get_set_ne _ (by decide)] at ho; exact hEnv.2.1 hdf ho,
        by dsimp only [st1]; rw [hr]; exact FieldEnv.get_set_eq _ _ _,
        envAt_modIs3_none p st1 env1 hmodN,
        fun hnt hnr => by
          rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)]
          exact hEnv.2.2.2.2.1 hnt hnr,
        envAt_modrmNt_false p st1 env1 hntF,
        (fun himm => by rw [hokF.2.2] at himm; cases himm),
        (by rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)]
            exact hEnv.2.2.2.2.2.2.2)⟩
    refine ⟨rest2, st1, env1, by dsimp only [List.length]; omega, hnb, hmnt, hs', hmono1, hEnv1,
      fun env₂ hm => ?_⟩
    rw [show (XedPatTok.bits bs :: .capture "SRM" [.wild, .wild, .wild] :: rest2) =
        [.bits bs, .capture "SRM" [.wild, .wild, .wild]] ++ rest2 from rfl,
      matchPatToks_append _ _ rest2 env (scanPreBytes p st).length [] hstep]
    exact hm
  · subst hrest
    have hokF := not_or4_true hok
    let b := UInt8.ofNat (hi * 8)
    let st1 := { st with opcodes := st.opcodes ++ [b] }
    have hmono1 := scanPatToks_mono (st := st1) hnb hmnt hs'
    rcases hmono1.opPrefix with ⟨ex1, hex1⟩
    have hOpcEnd : p.opcodes = st.opcodes ++ (b :: ex1) := by
      have hpo := hmatch_opcodes hmatch
      rw [hpo, he.opc, hex1]; dsimp only [st1]
      simp only [List.append_assoc, List.singleton_append]
    have hpreEq : encodePacket p ++ tail =
        scanPreBytes p st ++ b ::
          ((ex1 ++ srmBytes p ++ modrmHeadBytes p ++
            modrmTailBytes p ++ encodeImm p.imm) ++ tail) := by
      have henc := scanPre_append_rem p st (b :: ex1)
        hOpcEnd
        (fun hbad => by rw [hokF.1, hokF.2.1, hokF.2.2.2, hokF.2.2.1] at hbad; cases hbad)
        (fun _ h => by rw [hokF.2.1, hokF.2.2.2, hokF.2.2.1] at h; cases h)
        (fun _ h => by rw [hokF.2.2.2, hokF.2.2.1] at h; cases h)
        (fun _ h => by rw [hokF.2.2.1] at h; cases h) hmnt
      rw [← henc]
      have hrem : scanRemBytes p st =
          b :: (ex1 ++ srmBytes p ++ modrmHeadBytes p ++
            modrmTailBytes p ++ encodeImm p.imm) := by
        delta scanRemBytes
        rw [hokF.1, hokF.2.1, hokF.2.2.1, hokF.2.2.2, hOpcEnd, List.drop_left]
        simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, List.cons_append,
          List.append_assoc]
      rw [hrem]; simp only [List.cons_append, List.append_assoc]
    let env1 := env.set "SRM" 0
    have hstep : matchPatToks (ByteArray.mk (encodePacket p ++ tail).toArray)
        [.bits bs, .capture "SRM" [.b0, .b0, .b0], .guard "SRM" .eq 0] env
          (scanPreBytes p st).length [] =
        some (env1, (scanPreBytes p st1).length) := by
      have hlen1 : (scanPreBytes p st1).length = (scanPreBytes p st).length + 1 := by
        delta scanPreBytes; dsimp only [st1]
        rw [hokF.1, hokF.2.1, hokF.2.2.1, hokF.2.2.2]
        simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, List.length_append,
          List.length_singleton, Nat.add_assoc]
      rw [hpreEq, hlen1]
      exact matchPatToks_srm0_pair (scanPreBytes p st) hi _ env h5s
    have hEnv1 : EnvAt p d isOne isRel st1 env1 := by
      have hsrmN := option_eq_none_of_isSome_false hokF.1
      have hmodN := option_eq_none_of_isSome_false hokF.2.1
      refine ⟨spineEnvInv_set hEnv.1 (by decide) (fun _ => by decide) _,
        fun hdf ho => by
          rw [FieldEnv.get_set_ne _ (by decide)]
          rw [FieldEnv.get_set_ne _ (by decide)] at ho; exact hEnv.2.1 hdf ho,
        envAt_srm_none_right p env1 hsrmN,
        envAt_modIs3_none p st1 env1 hmodN,
        fun hnt hnr => by
          rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)]
          exact hEnv.2.2.2.2.1 hnt hnr,
        envAt_modrmNt_false p st1 env1 hokF.2.2.2,
        (fun himm => by rw [hokF.2.2.1] at himm; cases himm),
        (by rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)]
            exact hEnv.2.2.2.2.2.2.2)⟩
    refine ⟨rest2, st1, env1, by dsimp only [List.length]; omega, hnb, hmnt, hs', hmono1, hEnv1,
      fun env₂ hm => ?_⟩
    rw [show (XedPatTok.bits bs :: .capture "SRM" [.b0, .b0, .b0] ::
          .guard "SRM" .eq 0 :: rest2) =
        [.bits bs, .capture "SRM" [.b0, .b0, .b0], .guard "SRM" .eq 0] ++ rest2 from rfl,
      matchPatToks_append _ _ rest2 env (scanPreBytes p st).length [] hstep]
    exact hm

private theorem matchPatToks_insert_guards (bytes : ByteArray)
    (gs rest : List XedPatTok) (env : FieldEnv) (off : Nat) (buf : List Bool)
    (hgs : ∀ g ∈ gs, ∃ f op v, g = .guard f op v ∧ evalGuard env f op v = true) :
    matchPatToks bytes (gs ++ rest) env off buf = matchPatToks bytes rest env off buf := by
  induction gs with
  | nil => rfl
  | cons g tl ih =>
    rcases hgs g List.mem_cons_self with ⟨f, op, v, rfl, hev⟩
    dsimp only [List.cons_append, matchPatToks]
    rw [hev, ite_eq_left rfl]
    exact ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'))

private theorem matchPatToks_modrm_seq_mid (bytes : ByteArray) (modPat rp : List XedBitVal)
    (gop : XedGuardOp) (mid : List XedPatTok) (env : FieldEnv) (off : Nat)
    (hgs : ∀ g ∈ mid, ∃ f op v, g = .guard f op v ∧
      ∀ m, evalGuard (env.set "MOD" m) f op v = true) :
    matchPatToks bytes
      (.capture "MOD" modPat :: .guard "MOD" gop 3 :: mid ++
        [.capture "REG" rp, .capture "RM" [.wild, .wild, .wild]]) env off [] =
    matchPatToks bytes
      [.capture "MOD" modPat, .guard "MOD" gop 3, .capture "REG" rp,
       .capture "RM" [.wild, .wild, .wild]] env off [] := by
  dsimp only [List.cons_append, matchPatToks]
  cases takeBits bytes off [] modPat.length with
  | none => rfl
  | some r =>
    rcases r with ⟨bits, off', buf'⟩
    dsimp only
    cases matchBitVals modPat bits with
    | none => rfl
    | some m =>
      dsimp only
      cases evalGuard (env.set "MOD" m) "MOD" gop 3
      · rfl
      · rw [ite_eq_left rfl, ite_eq_left rfl]
        exact matchPatToks_insert_guards bytes mid _ (env.set "MOD" m) off' buf'
          (fun g hg => let ⟨f, op, v, heq, hev⟩ := hgs g hg; ⟨f, op, v, heq, hev m⟩)

private theorem stepPatTok_capture_core {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {st stEnd : PatScanState} {env : FieldEnv} {mid : List XedPatTok} {rp : List XedBitVal}
    {rest2 : List XedPatTok} {rf : Option Nat} {tail : List UInt8}
    (is3 : Bool) (modPat : List XedBitVal) (gop : XedGuardOp)
    (reg3 : BitVec 3) (rm : Rm)
    (hmod1 : match rm with
      | .reg _ => modPat = [.b1, .b1] ∧ gop = .eq ∧ 3 = 3
      | .mem _ => modPat = [.wild, .wild] ∧ gop = .neq ∧ 3 = 3)
    (hgs : ∀ g ∈ mid, ∃ f op v, g = .guard f op v ∧
      ∀ m, evalGuard (env.set "MOD" m) f op v = true)
    (hmatch : PacketMatchesDesc p isOne isRel d = true)
    (he : DescEndRel d stEnd)
    (hnb : !((st.seenRep0 || st.reqNotF3) && st.reqF3) = true)
    (hok : !(st.modIs3?.isSome || st.srmBase?.isSome || st.immShape != .none) = true)
    (hntF : st.seenModrmNt = false)
    (hrp : parseRegPat? rp = some rf)
    (hs' : scanPatToks { st with
      seenEvex := st.seenEvex || !mid.isEmpty
      modIs3? := some is3, regFixed? := rf } rest2 = some stEnd)
    (hpm : p.modrm? = some (reg3, rm)) (hrf : rf.all (· == reg3.toNat) = true)
    (hEnv : EnvAt p d isOne isRel st env) :
    let st1 := { st with
      seenEvex := st.seenEvex || !mid.isEmpty
      modIs3? := some is3, regFixed? := rf }
    let env1 := ((env.set "MOD" (rmModVal rm)).set "REG" reg3.toNat).set "RM" (rmRmVal rm)
    !((st1.seenRep0 || st1.reqNotF3) && st1.reqF3) = true ∧
    (st1.seenModrmNt = true → st1.modIs3?.isSome = true) ∧
    ScanMono st1 stEnd ∧ EnvAt p d isOne isRel st1 env1 ∧
    matchPatToks (ByteArray.mk (encodePacket p ++ tail).toArray)
      (.capture "MOD" modPat :: .guard "MOD" gop 3 :: mid ++
        [.capture "REG" rp, .capture "RM" [.wild, .wild, .wild]]) env
        (scanPreBytes p st).length [] =
      some (env1, (scanPreBytes p st1).length) := by
  intro st1 env1
  have hokF := not_or3_true hok
  have hmono1 := scanPatToks_mono (st := st1) hnb (fun _ => rfl) hs'
  have hOpcEq : p.opcodes = st.opcodes := by
    rw [hmatch_opcodes hmatch, he.opc]
    exact hmono1.opFrozen (by dsimp only [st1]; simp only [Option.isSome_some, Bool.or_true,
      Bool.true_or])
  have hsrmNone : p.srm? = none := by
    have hps := hmatch_srm hmatch
    have hs0N := option_eq_none_of_isSome_false hokF.2.1
    have hse : stEnd.srmBase? = none :=
      (hmono1.srmFrozen (by dsimp only [st1]; simp only [Option.isSome_some, Bool.true_or])).trans
        hs0N
    rw [he.srm, hse] at hps
    cases hs0 : p.srm? <;> rw [hs0] at hps <;> first | rfl | cases hps
  have hpreEq : encodePacket p ++ tail =
      scanPreBytes p st ++
        rmModRMByte reg3 rm :: ((modrmTailBytes p ++ encodeImm p.imm) ++ tail) := by
    have henc := scanPre_append_rem p st [] (by rw [List.append_nil]; exact hOpcEq)
      (fun _ => rfl)
      (fun _ _ => by dsimp only [srmBytes]; rw [hsrmNone])
      (fun _ h => by rw [hntF, hokF.2.2] at h; cases h)
      (fun _ h => by rw [hokF.2.2] at h; cases h)
      (fun h => by rw [hntF] at h; cases h)
    rw [← henc]
    have hrem :
        scanRemBytes p st = rmModRMByte reg3 rm :: (modrmTailBytes p ++ encodeImm p.imm) := by
      delta scanRemBytes; rw [hokF.1, hokF.2.1, hokF.2.2, hntF, hOpcEq, List.drop_length]
      dsimp only [srmBytes, modrmHeadBytes]; rw [hsrmNone, hpm]
      simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, List.nil_append,
        List.cons_append]
    rw [hrem]; simp only [List.cons_append, List.append_assoc]
  have hstep : matchPatToks (ByteArray.mk (encodePacket p ++ tail).toArray)
      (.capture "MOD" modPat :: .guard "MOD" gop 3 :: mid ++
        [.capture "REG" rp, .capture "RM" [.wild, .wild, .wild]]) env
        (scanPreBytes p st).length [] =
      some (env1, (scanPreBytes p st1).length) := by
    rw [matchPatToks_modrm_seq_mid _ modPat rp gop mid env _ hgs]
    have hlen1 : (scanPreBytes p st1).length = (scanPreBytes p st).length + 1 := by
      delta scanPreBytes; dsimp only [st1, modrmHeadBytes]; rw [hpm]
      rw [hokF.1, hokF.2.1, hokF.2.2, hntF]
      simp only [Option.isSome_some, Bool.false_eq_true, ↓reduceIte, List.append_nil,
        List.length_append, List.length_singleton, Nat.add_assoc]
    rw [hpreEq, hlen1]
    exact matchPatToks_modrm_seq (scanPreBytes p st) reg3 rm _ env modPat rp gop 3 rf hmod1 hrp hrf
  have hEnv1 : EnvAt p d isOne isRel st1 env1 := by
    refine ⟨spineEnvInv_set (spineEnvInv_set (spineEnvInv_set hEnv.1 (by decide)
          (fun _ => by decide) _) (by decide) (fun _ => by decide) _)
        (by decide) (fun _ => by decide) _,
      fun hdf ho => by
        dsimp only [env1] at ho ⊢
        rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide),
          FieldEnv.get_set_ne _ (by decide)] at ho ⊢
        exact hEnv.2.1 hdf ho,
      envAt_srm_none_left st1 env1 hsrmNone,
      by dsimp only [st1, env1]; rw [hpm]
         exact ⟨by rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide),
                       FieldEnv.get_set_eq],
                by rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_eq],
                FieldEnv.get_set_eq _ _ _⟩,
      fun _ hnr => by
        dsimp only [env1]
        rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide),
          FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide),
          FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)]
        exact hEnv.2.2.2.2.1 (by rw [hntF]; rfl) hnr,
      envAt_modrmNt_false p st1 env1 hntF,
      (fun himm => by rw [hokF.2.2] at himm; cases himm),
      (by dsimp only [env1, st1]
          rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide),
            FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide),
            FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)]
          exact hEnv.2.2.2.2.2.2.2)⟩
  exact ⟨hnb, fun _ => rfl, hmono1, hEnv1, hstep⟩

private theorem stepPatTok_capture {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {st stEnd : PatScanState} {env : FieldEnv} {fld : String} {bs : List XedBitVal}
    {rest : List XedPatTok} {tail : List UInt8}
    (hmatch : PacketMatchesDesc p isOne isRel d = true)
    (he : DescEndRel d stEnd)
    (hnb : !((st.seenRep0 || st.reqNotF3) && st.reqF3) = true)
    (hmnt : st.seenModrmNt = true → st.modIs3?.isSome = true)
    (hs : scanPatToks st (.capture fld bs :: rest) = some stEnd)
    (hEnv : EnvAt p d isOne isRel st env) :
    ∃ rest' st' env', rest'.length < (.capture fld bs :: rest).length ∧
      !((st'.seenRep0 || st'.reqNotF3) && st'.reqF3) = true ∧
      (st'.seenModrmNt = true → st'.modIs3?.isSome = true) ∧
      scanPatToks st' rest' = some stEnd ∧ ScanMono st' stEnd ∧
      EnvAt p d isOne isRel st' env' ∧
      (∀ env₂, matchPatToks (ByteArray.mk (encodePacket p ++ tail).toArray) rest' env'
          (scanPreBytes p st').length [] = some (env₂, (encodePacket p).length) →
        matchPatToks (ByteArray.mk (encodePacket p ++ tail).toArray) (.capture fld bs :: rest) env
          (scanPreBytes p st).length [] = some (env₂, (encodePacket p).length)) := by
  rcases scanPatToks_capture_elim hs with
    ⟨mid, rp, rest2, rf, hmid, hfl, hbs, hrest, hok, hrp, hs'⟩ |
    ⟨mid, rp, rest2, rf, hmid, hfl, hbs, hrest, hok, hrp, hs'⟩
  all_goals
    subst hfl; subst hbs; subst hrest
    have hmodF : st.modIs3?.isSome = false := (not_or3_true hok).1
    have hntF : st.seenModrmNt = false := by
      cases hnt : st.seenModrmNt
      · rfl
      · have hm := hmnt hnt; rw [hmodF] at hm; cases hm
  · let st1 := { st with
      seenEvex := st.seenEvex || !mid.isEmpty
      modIs3? := some true, regFixed? := rf }
    have hmono0 := scanPatToks_mono (st := st1) hnb (fun _ => rfl) hs'
    have hmodEnd : d.key.modIs3? = some true ∧ d.key.regFixed? = rf := by
      have hm := hmono0.modEq rfl; exact ⟨he.mod.trans hm.1, he.reg.trans hm.2⟩
    have hgs : ∀ g ∈ mid, ∃ f op v, g = .guard f op v ∧
        ∀ m, evalGuard (env.set "MOD" m) f op v = true := by
      rcases hmid with rfl | rfl
      · intro g hg; cases hg
      · have hz : rolesUseZmm d.roles = true := he.evex ▸ hmono0.evex (Bool.or_true _)
        have ⟨hbc, hub, _⟩ := evex_bcrc_ubit_of_zmm hmatch he.disj hEnv.1 hz
        intro g hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · exact ⟨"BCRC", .eq, 0, rfl, fun m => by
            dsimp only [evalGuard]; rw [FieldEnv.get_set_ne _ (by decide), hbc]; rfl⟩
        · exact ⟨"UBIT", .eq, 1, rfl, fun m => by
            dsimp only [evalGuard]; rw [FieldEnv.get_set_ne _ (by decide), hub]; rfl⟩
    have hpMod : ∃ reg3 r, p.modrm? = some (reg3, .reg r) ∧ rf.all (· == reg3.toNat) = true := by
      rcases hmatch_modOk hmatch with
        ⟨_, hm3, _⟩ | ⟨reg3, r, hpm, _, hrf⟩ | ⟨_, _, _, hm3, _⟩
      · rw [hmodEnd.1] at hm3; cases hm3
      · exact ⟨reg3, r, hpm, hmodEnd.2 ▸ hrf⟩
      · rw [hmodEnd.1] at hm3; cases hm3
    rcases hpMod with ⟨reg3, r, hpm, hrf⟩
    obtain ⟨hnb1, hmnt1, hmono1, hEnv1, hstep⟩ := stepPatTok_capture_core true [.b1, .b1] .eq reg3
      (.reg r) ⟨rfl, rfl, rfl⟩ hgs hmatch he hnb hok hntF hrp hs' hpm hrf hEnv
    refine ⟨rest2, st1, _, by simp only [List.length_cons, List.length_append]; omega,
      hnb1, hmnt1, hs', hmono1, hEnv1, fun env₂ hm => ?_⟩
    have hap := matchPatToks_append (ByteArray.mk (encodePacket p ++ tail).toArray)
      (.capture "MOD" [.b1, .b1] :: .guard "MOD" .eq 3 :: mid ++
        [.capture "REG" rp, .capture "RM" [.wild, .wild, .wild]]) rest2 env
      (scanPreBytes p st).length [] hstep
    simp only [List.cons_append, List.append_assoc] at hap ⊢
    exact hap.trans hm
  · let st1 := { st with
      seenEvex := st.seenEvex || !mid.isEmpty
      modIs3? := some false, regFixed? := rf }
    have hmono0 := scanPatToks_mono (st := st1) hnb (fun _ => rfl) hs'
    have hmodEnd : d.key.modIs3? = some false ∧ d.key.regFixed? = rf := by
      have hm := hmono0.modEq rfl; exact ⟨he.mod.trans hm.1, he.reg.trans hm.2⟩
    have hgs : ∀ g ∈ mid, ∃ f op v, g = .guard f op v ∧
        ∀ m, evalGuard (env.set "MOD" m) f op v = true := by
      rcases hmid with rfl | rfl
      · intro g hg; cases hg
      · have hz : rolesUseZmm d.roles = true := he.evex ▸ hmono0.evex (Bool.or_true _)
        have ⟨_, hub, _⟩ := evex_bcrc_ubit_of_zmm hmatch he.disj hEnv.1 hz
        intro g hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        subst hg
        exact ⟨"UBIT", .eq, 1, rfl, fun m => by
          dsimp only [evalGuard]; rw [FieldEnv.get_set_ne _ (by decide), hub]; rfl⟩
    have hpMod : ∃ reg3 a, p.modrm? = some (reg3, .mem a) ∧ rf.all (· == reg3.toNat) = true := by
      rcases hmatch_modOk hmatch with
        ⟨_, hm3, _⟩ | ⟨_, _, _, hm3, _⟩ | ⟨reg3, a, hpm, _, hrf⟩
      · rw [hmodEnd.1] at hm3; cases hm3
      · rw [hmodEnd.1] at hm3; cases hm3
      · exact ⟨reg3, a, hpm, hmodEnd.2 ▸ hrf⟩
    rcases hpMod with ⟨reg3, a, hpm, hrf⟩
    obtain ⟨hnb1, hmnt1, hmono1, hEnv1, hstep⟩ :=
      stepPatTok_capture_core false [.wild, .wild] .neq reg3
      (.mem a) ⟨rfl, rfl, rfl⟩ hgs hmatch he hnb hok hntF hrp hs' hpm hrf hEnv
    refine ⟨rest2, st1, _, by simp only [List.length_cons, List.length_append]; omega,
      hnb1, hmnt1, hs', hmono1, hEnv1, fun env₂ hm => ?_⟩
    have hap := matchPatToks_append (ByteArray.mk (encodePacket p ++ tail).toArray)
      (.capture "MOD" [.wild, .wild] :: .guard "MOD" .neq 3 :: mid ++
        [.capture "REG" rp, .capture "RM" [.wild, .wild, .wild]]) rest2 env
      (scanPreBytes p st).length [] hstep
    simp only [List.cons_append, List.append_assoc] at hap ⊢
    exact hap.trans hm

private theorem stepPatTok_modrm {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {st stEnd : PatScanState} {env : FieldEnv} {rest : List XedPatTok} {tail : List UInt8}
    (hval : validPacket p = true)
    (hmatch : PacketMatchesDesc p isOne isRel d = true)
    (hnBoth : isOne = true → isRel = false)
    (he : DescEndRel d stEnd)
    (hnb : !((st.seenRep0 || st.reqNotF3) && st.reqF3) = true)
    (hmnt : st.seenModrmNt = true → st.modIs3?.isSome = true)
    (hmodF : st.modIs3? = some false)
    (hntF : st.seenModrmNt = false)
    (himmF : st.immShape = .none)
    (hs : scanPatToks { st with seenModrmNt := true } rest = some stEnd)
    (hEnv : EnvAt p d isOne isRel st env) :
    ∃ st' env',
      !((st'.seenRep0 || st'.reqNotF3) && st'.reqF3) = true ∧
      (st'.seenModrmNt = true → st'.modIs3?.isSome = true) ∧
      scanPatToks st' rest = some stEnd ∧ ScanMono st' stEnd ∧
      EnvAt p d isOne isRel st' env' ∧
      evalPatternNt (ByteArray.mk (encodePacket p ++ tail).toArray) (scanPreBytes p st).length
        env "MODRM" =
        some (env', (scanPreBytes p st').length) := by
  let st1 := { st with seenModrmNt := true }
  have hmIs : st1.modIs3?.isSome = true := by dsimp only [st1]; rw [hmodF]; rfl
  have hmono1 := scanPatToks_mono (st := st1) hnb (fun _ => hmIs) hs
  have hOpcEq : p.opcodes = st.opcodes := by
    rw [hmatch_opcodes hmatch, he.opc]
    exact hmono1.opFrozen (by dsimp only [st1]; simp only [Bool.or_true, Bool.true_or])
  have hmodEnd : d.key.modIs3? = some false :=
    he.mod.trans ((hmono1.modEq hmIs).1.trans hmodF)
  have hpMod : ∃ reg3 a, p.modrm? = some (reg3, .mem a) ∧ validMemAddr a = true := by
    rcases hmatch_modOk hmatch with
      ⟨_, hm3, _⟩ | ⟨_, _, _, hm3, _⟩ | ⟨reg3, a, hpm, _, _⟩
    · rw [hmodEnd] at hm3; cases hm3
    · rw [hmodEnd] at hm3; cases hm3
    · exact ⟨reg3, a, hpm, validPacket_modrm_mem hval hpm⟩
  rcases hpMod with ⟨reg3, a, hpm, hvalA⟩
  have hnr : isRel = false := by
    cases hr : isRel
    · rfl
    · cases h1 : isOne
      · have hnone := hmatch_rel_modrm_none (hr ▸ h1 ▸ hmatch)
        rw [hpm] at hnone; cases hnone
      · have hrf := hnBoth h1; rw [hr] at hrf; cases hrf
  let pre0 := encodeSpine p.spine ++ st.opcodes ++ (if st.srmBase?.isSome then srmBytes p else [])
  have hpreEq0 : scanPreBytes p st = pre0 ++ [rmModRMByte reg3 (.mem a)] := by
    delta scanPreBytes; dsimp only [pre0, modrmHeadBytes]; rw [hpm, hmodF, hntF, himmF]
    simp only [Option.isSome_some, ↓reduceIte, Bool.false_eq_true, bne_self_eq_false,
      List.append_nil, List.append_assoc]
  have hpreEq1 : (scanPreBytes p st1).length = pre0.length + (encodeRm reg3 (.mem a)).length := by
    delta scanPreBytes; dsimp only [st1, pre0, modrmHeadBytes, modrmTailBytes]
    rw [hpm, hmodF, himmF, encodeRm_eq]
    simp only [Option.isSome_some, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true,
      List.append_nil, List.length_append, List.length_cons, List.length_nil]
    omega
  have hsrmRem : st.srmBase?.isSome = false → srmBytes p = [] := by
    intro hs0
    have hs0N := option_eq_none_of_isSome_false hs0
    have hps := hmatch_srm hmatch
    have hse : stEnd.srmBase? = none :=
      (hmono1.srmFrozen (by dsimp only [st1]; simp only [Bool.or_true, Bool.true_or])).trans hs0N
    rw [he.srm, hse] at hps
    dsimp only [srmBytes]
    cases hsr0 : p.srm? <;> rw [hsr0] at hps <;> first | rfl | cases hps
  have hbuf :
      encodePacket p ++ tail = pre0 ++ encodeRm reg3 (.mem a) ++ (encodeImm p.imm ++ tail) := by
    have henc := scanPre_append_rem p st [] (by rw [List.append_nil]; exact hOpcEq) (fun _ => rfl)
      (fun hf _ => hsrmRem hf)
      (fun hf _ => by rw [hmodF] at hf; cases hf)
      (fun _ h => by rw [himmF] at h; cases h) hmnt
    rw [← henc]
    have hrem : scanRemBytes p st = rmTailBytes (.mem a) ++ encodeImm p.imm := by
      delta scanRemBytes; rw [hOpcEq, List.drop_length, hmodF, hntF, himmF]
      dsimp only [modrmTailBytes]; rw [hpm]
      cases hs0 : st.srmBase?.isSome
      · rw [hsrmRem hs0]; rfl
      · rfl
    rw [hrem, hpreEq0, encodeRm_eq]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hmod4 := hEnv.2.2.2.1; rw [hpm, hmodF] at hmod4
  have hd0 := hEnv.2.2.2.2.1 (by rw [hntF]; rfl) (by rw [hnr]; rfl)
  have hevM := evalModrmTail_mem pre0 reg3 a (encodeImm p.imm ++ tail) env hvalA hmod4.1 hmod4.2.2
  have hlenPre : (scanPreBytes p st).length = pre0.length + 1 := by
    rw [hpreEq0, List.length_append, List.length_singleton]
  let env1 := expectedMemEnv env a
  have hEnv1 : EnvAt p d isOne isRel st1 env1 := by
    refine ⟨spineEnvInv_expectedMemEnv hEnv.1 a,
      (fun hdf ho => by
        rw [expectedMemEnv_get_of_ne _ a (by decide)]
        rw [expectedMemEnv_get_of_ne _ a (by decide)] at ho; exact hEnv.2.1 hdf ho),
      ?_, ?_, (fun hbad => by cases hbad), ?_,
      (fun himm => by rw [himmF] at himm; cases himm),
      (by rw [expectedMemEnv_get_of_ne _ a (by decide),
              expectedMemEnv_get_of_ne _ a (by decide)]
          exact hEnv.2.2.2.2.2.2.2)⟩
    · cases hsr0 : p.srm? <;> cases hsb0 : st.srmBase? <;> try trivial
      have h3 := hEnv.2.2.1; rw [hsr0, hsb0] at h3
      rw [expectedMemEnv_get_of_ne _ a (by decide)]; exact h3
    · dsimp only [st1]; rw [hpm, hmodF]; dsimp only
      rw [expectedMemEnv_get_of_ne _ a (by decide), expectedMemEnv_get_of_ne _ a (by decide),
        expectedMemEnv_get_of_ne _ a (by decide)]
      exact hmod4
    · dsimp only [st1]; rw [hpm]; dsimp only; intro hxx hxb
      rw [expectedMemEnv_get_of_ne _ a (by decide)] at hxx hxb
      rw [expectedMemEnv_get_of_ne _ a (by decide)]
      have hres := evalXedMem_expectedMemEnv env a hvalA hEnv.1.2.2.1.2.1
        hmod4.1 hmod4.2.2 hxx hxb hd0.1 hd0.2
      rw [hEnv.2.2.2.2.2.2.2.1, hEnv.2.2.2.2.2.2.2.2] at hres
      exact hres
  refine ⟨st1, env1, hnb, fun _ => hmIs, hs, hmono1, hEnv1, ?_⟩
  change evalModrmTail (ByteArray.mk (encodePacket p ++ tail).toArray) (scanPreBytes p st).length
      env = some (env1, (scanPreBytes p st1).length)
  rw [hbuf, hlenPre, hpreEq1]; exact hevM

private theorem stepPatTok_imm {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {st stEnd : PatScanState} {env : FieldEnv} {nm : String} {ish : ImmShape}
    {rest : List XedPatTok} {tail : List UInt8}
    (hmatch : PacketMatchesDesc p isOne isRel d = true)
    (he : DescEndRel d stEnd)
    (hnb : !((st.seenRep0 || st.reqNotF3) && st.reqF3) = true)
    (hmnt : st.seenModrmNt = true → st.modIs3?.isSome = true)
    (hni : ntImmShape? nm = some ish)
    (himm : st.immShape = .none)
    (hs : scanPatToks { st with immShape := ish } rest = some stEnd)
    (hEnv : EnvAt p d isOne isRel st env) :
    ∃ st' env',
      !((st'.seenRep0 || st'.reqNotF3) && st'.reqF3) = true ∧
      (st'.seenModrmNt = true → st'.modIs3?.isSome = true) ∧
      scanPatToks st' rest = some stEnd ∧ ScanMono st' stEnd ∧
      EnvAt p d isOne isRel st' env' ∧
      evalPatternNt (ByteArray.mk (encodePacket p ++ tail).toArray) (scanPreBytes p st).length
        env nm =
        some (env', (scanPreBytes p st').length) := by
  have hishNe : ish ≠ .none := (ntImmShape?_spec hni).1
  have hishB : (ish != .none) = true := bne_iff_ne.mpr hishNe
  let st1 := { st with immShape := ish }
  have hmono1 := scanPatToks_mono (st := st1) hnb hmnt hs
  have hOpcEq : p.opcodes = st.opcodes := by
    rw [hmatch_opcodes hmatch, he.opc]
    exact hmono1.opFrozen (by dsimp only [st1]; rw [hishB, Bool.or_true])
  have hsrmRem : (if st.srmBase?.isSome then [] else srmBytes p) = [] := by
    cases hs0 : st.srmBase?.isSome
    · have hs0N := option_eq_none_of_isSome_false hs0
      have hps := hmatch_srm hmatch
      have hse : stEnd.srmBase? = none :=
        (hmono1.srmFrozen (by dsimp only [st1]; rw [hishB, Bool.or_true])).trans hs0N
      rw [he.srm, hse] at hps
      cases hsr : p.srm? <;> rw [hsr] at hps <;> dsimp only [srmBytes] <;>
        first | (rw [hsr]; rfl) | cases hps
    · rfl
  have hmodRem : (if st.modIs3?.isSome then [] else modrmHeadBytes p) = [] := by
    cases hm0 : st.modIs3?.isSome
    · have hm0N := option_eq_none_of_isSome_false hm0
      have hme : stEnd.modIs3? = none :=
        (hmono1.modFrozen (by dsimp only [st1]; rw [hishB, Bool.or_true])).1.trans hm0N
      rcases hmatch_modOk hmatch with ⟨hpm, _, _⟩ | ⟨_, _, _, hm3, _⟩ | ⟨_, _, _, hm3, _⟩
      · dsimp only [modrmHeadBytes]; rw [hpm]; rfl
      · rw [he.mod, hme] at hm3; cases hm3
      · rw [he.mod, hme] at hm3; cases hm3
    · rfl
  have htailRem : (if st.seenModrmNt then [] else modrmTailBytes p) = [] := by
    cases hnt0 : st.seenModrmNt
    · have hntE : stEnd.seenModrmNt = false := (hmono1.modrmNtFrozen hishB).trans hnt0
      have hmodNE : stEnd.modIs3? ≠ some false := by
        intro hbad; have hntm := he.modNt; rw [hbad, hntE] at hntm; cases hntm
      rcases hmatch_modOk hmatch with ⟨hpm, _, _⟩ | ⟨_, _, hpm, _, _⟩ | ⟨_, _, _, hm3, _⟩
      · dsimp only [modrmTailBytes]; rw [hpm]; rfl
      · dsimp only [modrmTailBytes]; rw [hpm]; rfl
      · exact absurd (he.mod.symm.trans hm3) hmodNE
    · rfl
  have hbuf : encodePacket p ++ tail = scanPreBytes p st ++ encodeImm p.imm ++ tail := by
    have hsE : st.srmBase?.isSome = false → srmBytes p = [] :=
      fun h => by rw [h] at hsrmRem; exact hsrmRem
    have hmE : st.modIs3?.isSome = false → modrmHeadBytes p = [] :=
      fun h => by rw [h] at hmodRem; exact hmodRem
    have htE : st.seenModrmNt = false → modrmTailBytes p = [] :=
      fun h => by rw [h] at htailRem; exact htailRem
    have henc := scanPre_append_rem p st [] (by rw [List.append_nil]; exact hOpcEq)
      (fun _ => rfl) (fun h _ => hsE h) (fun h _ => hmE h) (fun h _ => htE h) hmnt
    rw [← henc]
    have hrem : scanRemBytes p st = encodeImm p.imm := by
      delta scanRemBytes; rw [hOpcEq, List.drop_length, hsrmRem, hmodRem, htailRem, himm]
      cases (st.srmBase?.isSome || st.modIs3?.isSome || st.seenModrmNt ||
        (ImmShape.none != .none)) <;> rfl
    rw [hrem]
  have hpre1Len :
      (scanPreBytes p st1).length = (scanPreBytes p st).length + (encodeImm p.imm).length := by
    delta scanPreBytes; dsimp only [st1]; rw [himm, hishB]
    simp only [↓reduceIte, bne_self_eq_false, Bool.false_eq_true, List.append_nil,
      List.length_append, Nat.add_assoc]
  have hnoImm66 : (ish = .simmz ∨ ish = .uimmv) →
      (st.seenImmune66 || st.seenRefining66) = false := by
    intro hzu
    have himmEnd : stEnd.immShape = ish := hmono1.immEq hishB
    have h1 : st.seenImmune66 = false := by
      have hok := he.imm66Ok
      cases hse : stEnd.seenImmune66
      · cases hs0 : st.seenImmune66
        · rfl
        · have hm := hmono1.immune66 hs0; rw [hse] at hm; cases hm
      · rw [hse, himmEnd, hishB] at hok
        simp only [Bool.true_and, Bool.or_true, Bool.true_or] at hok; cases hok
    have h2 : st.seenRefining66 = false := by
      have hok := he.ref66Ok
      cases hse : stEnd.seenRefining66
      · cases hs0 : st.seenRefining66
        · rfl
        · have hm := hmono1.refining66 hs0; rw [hse] at hm; cases hm
      · rcases hzu with rfl | rfl <;> (
          rw [hse, himmEnd] at hok
          simp only [beq_self_eq_true, Bool.true_and, Bool.or_true, Bool.true_or] at hok
          cases hok)
    rw [h1, h2]; rfl
  obtain ⟨env1, hevI, hEnv1⟩ :=
    evalPatternNt_imm (pre := scanPreBytes p st) (tail := tail) hni hmono1 hmatch
      he.imm.symm hnoImm66 hEnv
  refine ⟨st1, env1, hnb, hmnt, hs, hmono1, hEnv1, ?_⟩
  rw [hbuf, hpre1Len]; exact hevI

private theorem scanPreBytes_eq_of_flags (p : EncPacket) (s1 s2 : PatScanState)
    (hop : s1.opcodes = s2.opcodes) (hsrm : s1.srmBase? = s2.srmBase?)
    (hmod : s1.modIs3? = s2.modIs3?) (hnt : s1.seenModrmNt = s2.seenModrmNt)
    (himm : s1.immShape = s2.immShape) :
    scanPreBytes p s1 = scanPreBytes p s2 := by
  delta scanPreBytes; rw [hop, hsrm, hmod, hnt, himm]

private theorem stepPatTok_nt {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {st stEnd : PatScanState} {nm : String} {rest : List XedPatTok} {env : FieldEnv}
    {tail : List UInt8}
    (hval : validPacket p = true)
    (hmatch : PacketMatchesDesc p isOne isRel d = true)
    (hnBoth : isOne = true → isRel = false)
    (he : DescEndRel d stEnd)
    (hnb : !((st.seenRep0 || st.reqNotF3) && st.reqF3) = true)
    (hmnt : st.seenModrmNt = true → st.modIs3?.isSome = true)
    (hs : scanPatToks st (.nt nm :: rest) = some stEnd)
    (hEnv : EnvAt p d isOne isRel st env) :
    ∃ st' env',
      !((st'.seenRep0 || st'.reqNotF3) && st'.reqF3) = true ∧
      (st'.seenModrmNt = true → st'.modIs3?.isSome = true) ∧
      scanPatToks st' rest = some stEnd ∧ ScanMono st' stEnd ∧
      EnvAt p d isOne isRel st' env' ∧
      evalPatternNt (ByteArray.mk (encodePacket p ++ tail).toArray) (scanPreBytes p st).length
        env nm = some (env', (scanPreBytes p st').length) := by
  rcases scanPatToks_nt_elim hs with
    ⟨rfl, hmodF, hntF, himmF, hs'⟩ | ⟨rfl, hs'⟩ | ⟨rfl, hs'⟩ | ⟨rfl, hs'⟩ |
    ⟨h4r, hs'⟩ | ⟨rfl, hdfS, hs'⟩ | ⟨hign, hs'⟩ | ⟨sz, hsz, hs'⟩ |
    ⟨hnf, hs'⟩ | ⟨ne, hne, hs'⟩ | ⟨ish, hni, himm, hs'⟩
  · exact stepPatTok_modrm hval hmatch hnBoth he hnb hmnt hmodF hntF himmF hs' hEnv
  · let st1 := { st with hasDf64 := true }
    have hmono1 := scanPatToks_mono (st := st1) hnb hmnt hs'
    have hdfTrue : d.hasDf64 = true := he.df ▸ hmono1.df64 rfl
    have hosz0 : env.get "OSZ" = 0 := hmatch_osz_zero_of_df64 hmatch (Or.inl hdfTrue) hEnv.1
    let env1 := (env.set "DF64" 1).set "EOSZ" 3
    have hEnv1 := envAt_set_df64 (hdf := Or.inl hdfTrue) hEnv "DF64" (by decide)
      (fun _ => rfl) (fun h => absurd h (by decide)) env1 (Or.inl ⟨rfl, rfl⟩)
    refine ⟨st1, env1, hnb, hmnt, hs', hmono1, hEnv1, ?_⟩
    change some ((env.set "DF64" 1).set "EOSZ"
        (if env.get "REXW" == 1 then 3 else if env.get "OSZ" == 1 then 1 else 3),
        (scanPreBytes p st).length) = some (env1, (scanPreBytes p st1).length)
    rw [hosz0, scanPreBytes_eq_of_flags p st1 st rfl rfl rfl rfl rfl]
    cases (env.get "REXW" == 1) <;> rfl
  · let st1 := { st with hasForce64 := true }
    have hmono1 := scanPatToks_mono (st := st1) hnb hmnt hs'
    have hf64True : d.hasForce64 = true := he.f64 ▸ hmono1.force64 rfl
    have hosz0 : env.get "OSZ" = 0 := hmatch_osz_zero_of_df64 hmatch (Or.inr hf64True) hEnv.1
    let env0 := env.set "EOSZ" 3
    let env1 := env0.set "OSZ" 0
    have hEnv0 := envAt_set_df64 (hdf := Or.inr hf64True) hEnv "EOSZ" (by decide)
      (fun h => absurd h (by decide)) (fun _ => rfl) env0 (Or.inr ⟨rfl, rfl⟩)
    have hEnv1 : EnvAt p d isOne isRel st1 env1 :=
      envAt_set_noop (by dsimp only [env0]; rw [FieldEnv.get_set_ne _ (by decide)]; exact hosz0)
        hEnv0
    refine ⟨st1, env1, hnb, hmnt, hs', hmono1, hEnv1, ?_⟩
    rw [scanPreBytes_eq_of_flags p st1 st rfl rfl rfl rfl rfl]; rfl
  · let st1 := { st with seenImmune66 := true }
    have hmono1 := scanPatToks_mono (st := st1) hnb hmnt hs'
    have himmEnd : stEnd.seenImmune66 = true := hmono1.immune66 rfl
    have hok := he.imm66Ok; rw [himmEnd] at hok
    simp only [Bool.true_and, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hok
    have hdfF : st.hasDf64 = false := by
      cases h : st.hasDf64
      · rfl
      · have hm := hmono1.df64 h; rw [hok.1.1.1] at hm; cases hm
    have hf64F : st.hasForce64 = false := by
      cases h : st.hasForce64
      · rfl
      · have hm := hmono1.force64 h; rw [hok.1.1.2] at hm; cases hm
    have hopcAdx : p.opcodes = [0x0F, 0x38, 0xF6] :=
      (hmatch_opcodes hmatch).trans (he.opc.trans hok.2)
    have hnoBoth : (env.get "REP" != 0 && env.get "OSZ" != 0) = false := by
      have hspInv := hEnv.1.2.2.2.2.2.2
      cases hsp0 : p.spine with
      | legacy h66 hF3 rex? =>
        rw [hsp0] at hspInv
        have hnbAdx := validPacket_adx_no_66_f3 hval hsp0 hopcAdx
        rw [hspInv.2.2.2.2.1, hspInv.2.2.2.2.2.1]
        cases h66 <;> cases hF3 <;> cases (st.seenImmune66 || st.seenRefining66) <;>
          first | rfl | cases hnbAdx
      | vex3 _ _ _ _ _ _ _ | vexAvx _ _ _ _ _ _ _ _ | evex _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        rw [hsp0] at hspInv; rw [hspInv.2.2.2.1]; exact Bool.and_false _
    let env1 := (env.set "EOSZ" (if env.get "REXW" == 1 then 3 else 2)).set "OSZ" 0
    refine ⟨st1, env1, hnb, hmnt, hs', hmono1, envAt_set_immune66 hdfF hf64F hEnv, ?_⟩
    change (if env.get "REP" != 0 && env.get "OSZ" != 0 then none
        else some (env1, (scanPreBytes p st).length)) = some (env1, (scanPreBytes p st1).length)
    rw [hnoBoth, scanPreBytes_eq_of_flags p st1 st rfl rfl rfl rfl rfl]; rfl
  · let st1 := { st with seenRefining66 := true }
    have hmono1 := scanPatToks_mono (st := st1) hnb hmnt hs'
    have hrefEnd : stEnd.seenRefining66 = true := hmono1.refining66 rfl
    have hok := he.ref66Ok; rw [hrefEnd] at hok
    simp only [Bool.true_and, Bool.or_eq_false_iff] at hok
    have hdfF : st.hasDf64 = false := by
      cases h : st.hasDf64
      · rfl
      · have hm := hmono1.df64 h; rw [hok.1.1.1.2] at hm; cases hm
    have hf64F : st.hasForce64 = false := by
      cases h : st.hasForce64
      · rfl
      · have hm := hmono1.force64 h; rw [hok.1.1.2] at hm; cases hm
    let env1 := (env.set "EOSZ" (if env.get "REXW" == 1 then 3 else 2)).set "OSZ" 0
    refine ⟨st1, env1, hnb, hmnt, hs', hmono1, envAt_set_refining66 hdfF hf64F hEnv, ?_⟩
    rw [scanPreBytes_eq_of_flags p st1 st rfl rfl rfl rfl rfl]
    rcases h4r with rfl | rfl <;> rfl
  · have hmono1 := scanPatToks_mono hnb hmnt hs'
    have hdfTrue : d.hasDf64 = true := he.df ▸ hmono1.df64 hdfS
    have hosz0 : env.get "OSZ" = 0 := hmatch_osz_zero_of_df64 hmatch (Or.inl hdfTrue) hEnv.1
    have heosz3 : env.get "EOSZ" = 3 := hEnv.2.1 (by rw [hdfS]; exact Bool.true_or _) hosz0
    let env1 := (env.set "EOSZ" 3).set "OSZ" 0
    have hEnv1 : EnvAt p d isOne isRel st env1 :=
      envAt_set_noop (by rw [FieldEnv.get_set_ne _ (by decide)]; exact hosz0)
        (envAt_set_noop heosz3 hEnv)
    exact ⟨st, env1, hnb, hmnt, hs', hmono1, hEnv1, rfl⟩
  · refine ⟨st, env, hnb, hmnt, hs', scanPatToks_mono hnb hmnt hs', hEnv, ?_⟩
    rcases hign with rfl | rfl | rfl <;> rfl
  · let st1 := { st with seenEvex := true, evexEsize := sz }
    refine ⟨st1, env.set "ELEMENT_SIZE" sz, hnb, hmnt, hs',
      scanPatToks_mono (st := st1) hnb hmnt hs',
      envAt_set_evex_meta (Or.inl rfl) sz (Or.inl ⟨rfl, rfl⟩) hEnv, ?_⟩
    rw [scanPreBytes_eq_of_flags p st1 st rfl rfl rfl rfl rfl]
    rcases hsz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · let ne := if st.evexEsize == 64 then 8 else 16
    let st1 := { st with seenEvex := true, evexNelem := ne }
    have hmono1 := scanPatToks_mono (st := st1) hnb hmnt hs'
    have hz : rolesUseZmm d.roles = true := he.evex ▸ hmono1.evex rfl
    have ⟨hbc, _, hvl2⟩ := evex_bcrc_ubit_of_zmm hmatch he.disj hEnv.1 hz
    refine ⟨st1, env.set "NELEM" ne, hnb, hmnt, hs', hmono1,
      envAt_set_evex_meta (Or.inr rfl) ne (Or.inr ⟨rfl, rfl⟩) hEnv, ?_⟩
    rw [scanPreBytes_eq_of_flags p st1 st rfl rfl rfl rfl rfl]
    rcases hnf with rfl | rfl
    · change (if env.get "VL" == 2 then
          some (env.set "NELEM"
            (if env.get "BCRC" == 1 then 1 else if env.get "ELEMENT_SIZE" == 64 then 8 else 16),
            (scanPreBytes p st).length)
        else none) = some (env.set "NELEM" ne, (scanPreBytes p st).length)
      rw [hvl2, hbc, hEnv.2.2.2.2.2.2.2.1]; rfl
    · change (if env.get "VL" == 2 then
          some (env.set "NELEM" (if env.get "ELEMENT_SIZE" == 64 then 8 else 16),
            (scanPreBytes p st).length)
        else none) = some (env.set "NELEM" ne, (scanPreBytes p st).length)
      rw [hvl2, hEnv.2.2.2.2.2.2.2.1]; rfl
  · let st1 := { st with seenEvex := true, evexNelem := ne }
    refine ⟨st1, env.set "NELEM" ne, hnb, hmnt, hs',
      scanPatToks_mono (st := st1) hnb hmnt hs',
      envAt_set_evex_meta (Or.inr rfl) ne (Or.inr ⟨rfl, rfl⟩) hEnv, ?_⟩
    rw [scanPreBytes_eq_of_flags p st1 st rfl rfl rfl rfl rfl]
    rcases hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · exact stepPatTok_imm hmatch he hnb hmnt hni himm hs' hEnv

private theorem matchPatToks_of_scanPatToks_aux {p : EncPacket} {d : XedFormDesc}
    {isOne isRel : Bool} {stEnd : PatScanState} {tail : List UInt8}
    (hval : validPacket p = true)
    (hmatch : PacketMatchesDesc p isOne isRel d = true)
    (hnBoth : isOne = true → isRel = false)
    (he : DescEndRel d stEnd) :
    ∀ (toks : List XedPatTok) (st : PatScanState) (env : FieldEnv),
      !((st.seenRep0 || st.reqNotF3) && st.reqF3) = true →
      (st.seenModrmNt = true → st.modIs3?.isSome = true) →
      scanPatToks st toks = some stEnd → ScanMono st stEnd →
      EnvAt p d isOne isRel st env →
      ∃ env₂,
        matchPatToks (ByteArray.mk (encodePacket p ++ tail).toArray) toks env
          (scanPreBytes p st).length [] = some (env₂, (encodePacket p).length) ∧
        FinalEnvAt p d isOne isRel env₂
  | [], st, env, _, _, hs, _, hEnv => by
    change some st = some stEnd at hs; injection hs with hs; subst hs
    exact ⟨env, matchPatToks_nil_of_end hmatch he hEnv⟩
  | .guard fld op v :: rest, st, env, hnb, hmnt, hs, _, hEnv => by
    change ((applyGuardState st fld op v).bind fun st' => scanPatToks st' rest) = some stEnd at hs
    cases hg : applyGuardState st fld op v with
    | none => rw [hg] at hs; cases hs
    | some st1 =>
      rw [hg] at hs; dsimp only [Option.bind] at hs
      have ⟨hnb1, hmnt1, hop1, hdf1, hf641, hsrm1, hmod1, hmntEq1, himm1, himm661, href661,
          hes1, hne1⟩ :=
        applyGuardState_preserved hnb hmnt hg
      have hmono1 := scanPatToks_mono hnb1 hmnt1 hs
      have hevG := evalGuard_of_applyGuardState hg hmono1 hmatch hEnv.1 he.disj he.vex he.evex
        he.map he.vl he.req66 he.reqF3 he.rexW he.pp he.novsr he.noRexB
      have hpreEq1 := scanPreBytes_eq_of_flags p st1 st hop1 hsrm1 hmod1 hmntEq1 himm1
      have hEnv1 : EnvAt p d isOne isRel st1 env := by
        have hclr1 : (st1.seenImmune66 || st1.seenRefining66) =
            (st.seenImmune66 || st.seenRefining66) := by rw [himm661, href661]
        refine ⟨hclr1 ▸ hEnv.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hdf1, hf641]; exact hEnv.2.1
        · rw [hsrm1]; exact hEnv.2.2.1
        · rw [hmod1]; exact hEnv.2.2.2.1
        · rw [hmntEq1]; exact hEnv.2.2.2.2.1
        · rw [hmntEq1, hes1, hne1]; exact hEnv.2.2.2.2.2.1
        · rw [himm1]; exact hEnv.2.2.2.2.2.2.1
        · rw [hes1, hne1]; exact hEnv.2.2.2.2.2.2.2
      obtain ⟨env₂, hmRec, hfin⟩ :=
        matchPatToks_of_scanPatToks_aux hval hmatch hnBoth he rest st1 env hnb1 hmnt1 hs hmono1
          hEnv1
      refine ⟨env₂, ?_, hfin⟩
      dsimp only [matchPatToks]; rw [hevG, ite_eq_left rfl, ← hpreEq1]; exact hmRec
  | .bits bs :: rest, st, env, hnb, hmnt, hs, _, hEnv => by
    obtain ⟨rest', st', env', hlt, hnb', hmnt', hs', hmono', hEnv', hwrap⟩ :=
      stepPatTok_bits (tail := tail) hmatch he hnb hmnt hs hEnv
    obtain ⟨env₂, hmRec, hfin⟩ :=
      matchPatToks_of_scanPatToks_aux hval hmatch hnBoth he rest' st' env' hnb' hmnt' hs' hmono'
        hEnv'
    exact ⟨env₂, hwrap env₂ hmRec, hfin⟩
  | .capture fld bs :: rest, st, env, hnb, hmnt, hs, _, hEnv => by
    obtain ⟨rest', st', env', hlt, hnb', hmnt', hs', hmono', hEnv', hwrap⟩ :=
      stepPatTok_capture (tail := tail) hmatch he hnb hmnt hs hEnv
    obtain ⟨env₂, hmRec, hfin⟩ :=
      matchPatToks_of_scanPatToks_aux hval hmatch hnBoth he rest' st' env' hnb' hmnt' hs' hmono'
        hEnv'
    exact ⟨env₂, hwrap env₂ hmRec, hfin⟩
  | .nt nm :: rest, st, env, hnb, hmnt, hs, _, hEnv => by
    obtain ⟨st', env', hnb', hmnt', hs', hmono', hEnv', hevN⟩ :=
      stepPatTok_nt (tail := tail) hval hmatch hnBoth he hnb hmnt hs hEnv
    obtain ⟨env₂, hmRec, hfin⟩ :=
      matchPatToks_of_scanPatToks_aux hval hmatch hnBoth he rest st' env' hnb' hmnt' hs' hmono'
        hEnv'
    exact ⟨env₂, by dsimp only [matchPatToks]; rw [hevN]; exact hmRec, hfin⟩
termination_by toks => toks.length
decreasing_by all_goals (simp_wf; try (first | exact Nat.lt_succ_self _ | assumption))

public theorem matchPatToks_of_scanPatToks {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {stEnd : PatScanState} {tail : List UInt8}
    (hval : validPacket p = true)
    (hmatch : PacketMatchesDesc p isOne isRel d = true)
    (hnBoth : isOne = true → isRel = false)
    (heOpc : d.key.opcodes = stEnd.opcodes) (heSrm : d.key.srmBase? = stEnd.srmBase?)
    (heMod : d.key.modIs3? = stEnd.modIs3?) (heReg : d.key.regFixed? = stEnd.regFixed?)
    (heImm : d.key.immShape = stEnd.immShape)
    (heDisj : !(d.key.isVex && rolesUseZmm d.roles) = true)
    (heVex : stEnd.seenVex = d.key.isVex)
    (heEvex : stEnd.seenEvex = rolesUseZmm d.roles)
    (heMap : if d.key.isVex || rolesUseZmm d.roles then d.mapNo = stEnd.reqMap?.getD 1
      else stEnd.reqMap?.all (· == d.mapNo) = true)
    (heVl : if rolesUseZmm d.roles then stEnd.vexVl = 2
      else if d.key.isVex && !isVexLigIclass d.key.iclass then
        stEnd.vexVl = (if rolesUseYmm d.roles then 1 else 0)
      else stEnd.seenVexVl = false)
    (he66 : stEnd.req66? = d.key.req66?) (heF3 : stEnd.reqF3 = d.key.reqF3)
    (heW : stEnd.reqRexW? = d.key.reqRexW?) (hePp : stEnd.vexPp = d.key.vexPp)
    (heNovsr : stEnd.reqNovsr = d.reqNovsr)
    (heNoRexB : stEnd.reqNoRexB =
      (!d.key.isVex && !rolesUseZmm d.roles && d.roles.isEmpty &&
        d.key.opcodes == [0x90] && d.key.iclass == "NOP"))
    (heDf : stEnd.hasDf64 = d.hasDf64)
    (heF64 : stEnd.hasForce64 = d.hasForce64)
    (heModNt : (stEnd.modIs3? == some false) = stEnd.seenModrmNt)
    (heImm66 : stEnd.seenImmune66 = (d.key.iclass == "ADCX" || d.key.iclass == "ADOX"))
    (heImm66Ok : (stEnd.seenImmune66 &&
      (stEnd.hasDf64 || stEnd.hasForce64 || stEnd.immShape != .none ||
       stEnd.opcodes != [0x0F, 0x38, 0xF6])) = false)
    (heRef66 : stEnd.seenRefining66 = (rolesHasVec d.roles && isRefining66Iclass d.key.iclass))
    (heRef66Ok : (stEnd.seenRefining66 &&
      (stEnd.seenVex || stEnd.seenEvex || stEnd.hasDf64 || stEnd.hasForce64 ||
       stEnd.immShape == .simmz || stEnd.immShape == .uimmv)) = false)
    (heScale : (if rolesUseZmm d.roles && stEnd.modIs3? == some false then
        (stEnd.evexEsize * stEnd.evexNelem) / 8 == descExpectedDispScale d.key.iclass
      else stEnd.evexEsize == 0 && stEnd.evexNelem == 0) = true) :
    ∀ (toks : List XedPatTok) (st : PatScanState) (env : FieldEnv),
      !((st.seenRep0 || st.reqNotF3) && st.reqF3) = true →
      (st.seenModrmNt = true → st.modIs3?.isSome = true) →
      scanPatToks st toks = some stEnd → ScanMono st stEnd →
      EnvAt p d isOne isRel st env →
      ∃ env₂,
        matchPatToks (ByteArray.mk (encodePacket p ++ tail).toArray) toks env
          (scanPreBytes p st).length [] = some (env₂, (encodePacket p).length) ∧
        FinalEnvAt p d isOne isRel env₂ :=
  matchPatToks_of_scanPatToks_aux hval hmatch hnBoth
    ⟨heOpc, heSrm, heMod, heReg, heImm, heDisj, heVex, heEvex, heMap, heVl, he66, heF3, heW,
     hePp, heNovsr, heNoRexB, heDf, heF64, heModNt, heImm66, heImm66Ok, heRef66, heRef66Ok,
     heScale⟩

end LeanQbe.T.Amd64.AsmV2
