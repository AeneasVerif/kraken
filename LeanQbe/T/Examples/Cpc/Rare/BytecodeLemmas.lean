/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Rare.Bytecode
import LeanQbe.T.Examples.Cpc.Wire.FormatLemmas

/-!
# `Cpc.Rare.BytecodeLemmas`: Single-Rule Codec & Decompiler Inverse Proofs (`<= std3`)

Kernel-checked (`<= std3`, `0` sorry, `0` warnings) round-trip and decompiler-inverse theorems
for `Cpc.Rare.Bytecode`:

* **Byte ↔ Word Round-Trip**: `byteListToWordsLE_wordsToByteListLE` (via
  `Wire.u32OfBytesLE?_toBytesLE`) and `bytesToWordsLE_wordsToBytesLE` (via `bs.data.toList`).
* **Opaque Byte-Lane Projections**: 8 `pack4x8_*` / `pack2x8u16_*` projection lemmas proved
  once via `omega` so `decodeExprWords_append` and `decodeOneInstrWords_append` rewrite in place
  without bottom-up `simp` expansion.
* **Single-Rule Round-Trip & Sound Inverse**: `decodeInstrsWords_encodeInstrsWords`,
  `decompileRuleInstrs_compileRuleInstrs`, `decode_encode`, `decodeRewrite_encodeRewrite`, and
  `compileRuleInstrs_of_decompileRuleInstrs`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Rare

/-! ## 1. Little-Endian Byte ↔ `UInt32` Word Round-Trip -/

public theorem byteListToWordsLE_wordsToByteListLE :
    ∀ (ws : List UInt32), byteListToWordsLE (wordsToByteListLE ws) = some ws
  | [] => rfl
  | w :: ws => by
    have hw := Wire.u32OfBytesLE?_toBytesLE w
    simp only [wordsToByteListLE, Wire.u32ToBytesLE, List.cons_append, List.nil_append]
    simp only [Wire.u32ToBytesLE] at hw
    change (do
      let w' ← Wire.u32OfBytesLE?
        [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8]
      let ws' ← byteListToWordsLE (wordsToByteListLE ws)
      some (w' :: ws')) = some (w :: ws)
    rw [hw, byteListToWordsLE_wordsToByteListLE ws]
    rfl

public theorem bytesToWordsLE_wordsToBytesLE (ws : List UInt32) :
    bytesToWordsLE (wordsToBytesLE ws) = some ws := by
  simp [bytesToWordsLE, wordsToBytesLE, byteListToWordsLE_wordsToByteListLE]

/-! ## 2. `pack4x8` / `pack2x8u16` Byte-Lane Projection Lemmas -/

public theorem u32_toNat_ofNat {n : Nat} (h : n < 4294967296) :
    (UInt32.ofNat n).toNat = n := by
  simp only [UInt32.toNat_ofNat']
  exact Nat.mod_eq_of_lt h

private theorem pack4x8_toNat {b0 b1 b2 b3 : Nat}
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256) :
    (pack4x8 b0 b1 b2 b3).toNat = b0 + b1 * 256 + b2 * 65536 + b3 * 16777216 := by
  unfold pack4x8
  exact u32_toNat_ofNat (by omega)

public theorem pack4x8_b0 {b0 b1 b2 b3 : Nat}
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256) :
    (pack4x8 b0 b1 b2 b3).toNat % 256 = b0 := by
  rw [pack4x8_toNat h0 h1 h2 h3]
  omega

public theorem pack4x8_b1 {b0 b1 b2 b3 : Nat}
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256) :
    ((pack4x8 b0 b1 b2 b3).toNat / 256) % 256 = b1 := by
  rw [pack4x8_toNat h0 h1 h2 h3]
  omega

public theorem pack4x8_b2 {b0 b1 b2 b3 : Nat}
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256) :
    ((pack4x8 b0 b1 b2 b3).toNat / 65536) % 256 = b2 := by
  rw [pack4x8_toNat h0 h1 h2 h3]
  omega

public theorem pack4x8_b3 {b0 b1 b2 b3 : Nat}
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256) :
    (pack4x8 b0 b1 b2 b3).toNat / 16777216 = b3 := by
  rw [pack4x8_toNat h0 h1 h2 h3]
  omega

public theorem pack4x8_hi16_zero {b0 b1 : Nat} (h0 : b0 < 256) (h1 : b1 < 256) :
    (pack4x8 b0 b1 0 0).toNat / 65536 = 0 := by
  rw [pack4x8_toNat h0 h1 (by omega) (by omega)]
  omega

private theorem pack2x8u16_toNat {b0 b1 hi16 : Nat}
    (h0 : b0 < 256) (h1 : b1 < 256) (hhi : hi16 < 65536) :
    (pack2x8u16 b0 b1 hi16).toNat = b0 + b1 * 256 + hi16 * 65536 := by
  unfold pack2x8u16
  exact u32_toNat_ofNat (by omega)

public theorem pack2x8u16_b0 {b0 b1 hi16 : Nat}
    (h0 : b0 < 256) (h1 : b1 < 256) (hhi : hi16 < 65536) :
    (pack2x8u16 b0 b1 hi16).toNat % 256 = b0 := by
  rw [pack2x8u16_toNat h0 h1 hhi]
  omega

public theorem pack2x8u16_b1 {b0 b1 hi16 : Nat}
    (h0 : b0 < 256) (h1 : b1 < 256) (hhi : hi16 < 65536) :
    ((pack2x8u16 b0 b1 hi16).toNat / 256) % 256 = b1 := by
  rw [pack2x8u16_toNat h0 h1 hhi]
  omega

public theorem pack2x8u16_hi16 {b0 b1 hi16 : Nat}
    (h0 : b0 < 256) (h1 : b1 < 256) (hhi : hi16 < 65536) :
    (pack2x8u16 b0 b1 hi16).toNat / 65536 = hi16 := by
  rw [pack2x8u16_toNat h0 h1 hhi]
  omega

/-! ## 3. RPN Expression & 17-Op `Instr` ↔ `UInt32` Word Round-Trip -/

private theorem wireOp_lt (op : Wire.RareOp) : op.toUInt8.toNat < 256 :=
  op.toUInt8.toBitVec.isLt

private theorem wireExprOp_lt (op : Wire.RareExprOp) : op.toUInt8.toNat < 256 :=
  op.toUInt8.toBitVec.isLt

private theorem decodeOneExprOpFields_append (op : ExprOp) (hop : op.wf = true)
    (rest : List UInt32) :
    match encodeExprOpWords op ++ rest with
    | [] => False
    | w :: tail =>
      let n := w.toNat
      decodeOneExprOpFields (n % 256) ((n / 256) % 256) (n / 65536) tail = some (op, rest) := by
  cases op with
  | pushr rn =>
    have hrn : rn < maxNumRegs := of_decide_eq_true hop
    have hrn256 : rn < 256 := by unfold maxNumRegs at hrn; omega
    have hlt := wireExprOp_lt .pushr
    dsimp only [encodeExprOpWords]
    rw [List.cons_append, List.nil_append]
    dsimp only
    rw [pack4x8_b0 hlt hrn256 (by omega) (by omega),
        pack4x8_b1 hlt hrn256 (by omega) (by omega),
        pack4x8_hi16_zero hlt hrn256]
    unfold decodeOneExprOpFields
    rw [ite_eq_right (by decide)]
    exact ite_eq_left hrn
  | pushi imm =>
    have himm : imm.toNat < 18446744073709551616 := imm.toBitVec.isLt
    have hlt := wireExprOp_lt .pushi
    have hlo : (UInt32.ofNat (imm.toNat % 4294967296)).toNat = imm.toNat % 4294967296 :=
      u32_toNat_ofNat (by omega)
    have hhiw : (UInt32.ofNat (imm.toNat / 4294967296)).toNat = imm.toNat / 4294967296 :=
      u32_toNat_ofNat (by omega)
    have hs : imm.toNat % 4294967296 + (imm.toNat / 4294967296) * 4294967296 = imm.toNat := by
      omega
    dsimp only [encodeExprOpWords]
    simp only [List.cons_append, List.nil_append]
    rw [pack4x8_b0 hlt (by omega) (by omega) (by omega),
        pack4x8_b1 hlt (by omega) (by omega) (by omega),
        pack4x8_hi16_zero hlt (by omega)]
    unfold decodeOneExprOpFields
    rw [ite_eq_right (by decide), UInt8.ofNat_toNat, Wire.RareExprOp.ofUInt8?_toUInt8]
    dsimp only
    rw [ite_eq_left (beq_self_eq_true 0), hlo, hhiw, hs, UInt64.ofNat_toNat]
  | add | sub | mul | pow2 | div | mod => rfl

private theorem encodeExprOpWords_ne_nil (op : ExprOp) (tail : List UInt32) :
    encodeExprOpWords op ++ tail ≠ [] := by
  cases op <;> intro h <;> cases h

public theorem decodeExprWords_append :
    ∀ (e : List ExprOp),
      e.all ExprOp.wf = true →
      ∀ (rest : List UInt32),
        decodeExprWords e.length (encodeExprWords e ++ rest) = some (e, rest)
  | [], _, _ => rfl
  | op :: ops, hwf, rest => by
    simp only [List.all_cons, Bool.and_eq_true] at hwf
    rcases hwf with ⟨hop, hops⟩
    have ih := decodeExprWords_append ops hops rest
    let tail := encodeExprWords ops ++ rest
    have h1 := decodeOneExprOpFields_append op hop tail
    have hne := encodeExprOpWords_ne_nil op tail
    dsimp only [List.length, encodeExprWords]
    rw [List.append_assoc]
    change decodeExprWords (ops.length + 1) (encodeExprOpWords op ++ tail) =
      some (op :: ops, rest)
    cases hws : encodeExprOpWords op ++ tail with
    | nil => exact False.elim (hne hws)
    | cons w wsTail =>
      rw [hws] at h1
      dsimp only at h1
      unfold decodeExprWords
      dsimp only
      rw [h1]
      dsimp only
      rw [ih]

private theorem decodeBvxKind_encodeBvxKind (k : BvxKind) :
    decodeBvxKind (encodeBvxKind k) = some k := by
  cases k <;> rfl

private theorem encodeBvxKind_lt (k : BvxKind) : encodeBvxKind k < 256 := by
  cases k <;> decide

private theorem decodeNumRel_encodeNumRel (r : NumRel) :
    decodeNumRel (encodeNumRel r) = some r := by
  cases r <;> rfl

private theorem encodeNumRel_lt (r : NumRel) : encodeNumRel r < 256 := by
  cases r <;> decide

private theorem decodeLitPred_encodeLitPred (p : LitPred) :
    decodeLitPred (encodeLitPred p) = some p := by
  cases p <;> rfl

private theorem encodeLitPred_lt (p : LitPred) : encodeLitPred p < 256 := by
  cases p <;> decide

private theorem decodeSortGuard_encodeSortGuard {kind : SortGuard} (hw : kind.wf = true) :
    let (kt, arg) := encodeSortGuard kind
    kt < 256 ∧ arg < 256 ∧ decodeSortGuard kt arg = some kind := by
  cases kind with
  | bool | int | real | seq =>
    exact ⟨by decide, by decide, rfl⟩
  | bv rw =>
    have hrw : rw < maxNumRegs := of_decide_eq_true hw
    have hrw256 : rw < 256 := by unfold maxNumRegs at hrw; omega
    refine ⟨by decide, hrw256, ?_⟩
    unfold decodeSortGuard
    rw [ite_eq_left (by decide)]
    exact ite_eq_left hrw
  | same r2 =>
    have hr2 : r2 < maxTermRegs := of_decide_eq_true hw
    have hr256 : r2 < 256 := by unfold maxTermRegs at hr2; omega
    refine ⟨by decide, hr256, ?_⟩
    unfold decodeSortGuard
    rw [ite_eq_left (by decide)]
    exact ite_eq_left hr2

public theorem decodeOneInstrWords_append (ins : Instr) (hwf : ins.wordWf = true)
    (rest : List UInt32) :
    decodeOneInstrWords (encodeInstrWords ins ++ rest) = some (ins, rest) := by
  cases ins with
  | end_ => rfl
  | concl => rfl
  | prem k =>
    have hk : k < 256 := of_decide_eq_true hwf
    have hlt := wireOp_lt .prem
    dsimp only [encodeInstrWords, opcPrem]
    rw [List.cons_append, List.nil_append]
    dsimp only [decodeOneInstrWords]
    rw [pack4x8_b0 hlt hk (by omega) (by omega),
        pack4x8_b1 hlt hk (by omega) (by omega),
        pack4x8_hi16_zero hlt hk]
    unfold decodeOneInstrFields
    rw [ite_eq_right (by decide)]
    rfl
  | var slot =>
    have hs : slot < 256 := of_decide_eq_true hwf
    have hlt := wireOp_lt .var
    dsimp only [encodeInstrWords, opcVar]
    rw [List.cons_append, List.nil_append]
    dsimp only [decodeOneInstrWords]
    rw [pack4x8_b0 hlt hs (by omega) (by omega),
        pack4x8_b1 hlt hs (by omega) (by omega),
        pack4x8_hi16_zero hlt hs]
    unfold decodeOneInstrFields
    rw [ite_eq_right (by decide)]
    rfl
  | app op n =>
    have hn : n < 256 := of_decide_eq_true hwf
    have hop : op.toNat < 65536 := op.toBitVec.isLt
    have hlt := wireOp_lt .app
    dsimp only [encodeInstrWords, opcApp]
    rw [List.cons_append, List.nil_append]
    dsimp only [decodeOneInstrWords]
    rw [pack2x8u16_b0 hlt hn hop, pack2x8u16_b1 hlt hn hop, pack2x8u16_hi16 hlt hn hop]
    unfold decodeOneInstrFields
    rw [ite_eq_right (by decide), UInt8.ofNat_toNat, Wire.RareOp.ofUInt8?_toUInt8]
    dsimp only
    rw [UInt16.ofNat_toNat]
  | appv op m se =>
    have hmLt : m < 128 := of_decide_eq_true hwf
    have hop : op.toNat < 65536 := op.toBitVec.isLt
    let b1 := m + if se then 128 else 0
    have hb1 : b1 < 256 := by cases se <;> dsimp [b1] <;> omega
    have hlt := wireOp_lt .appv
    have hm : b1 % 128 = m := by cases se <;> dsimp [b1] <;> omega
    have hse : decide (128 ≤ b1) = se := by
      cases se
      · dsimp [b1]; simp only [decide_eq_false_iff_not]; omega
      · dsimp [b1]; simp only [decide_eq_true_eq]; omega
    change decodeOneInstrWords (pack2x8u16 opcAppv b1 op.toNat :: rest) =
      some (.appv op m se, rest)
    dsimp only [decodeOneInstrWords, opcAppv]
    rw [pack2x8u16_b0 hlt hb1 hop, pack2x8u16_b1 hlt hb1 hop, pack2x8u16_hi16 hlt hb1 hop]
    unfold decodeOneInstrFields
    rw [ite_eq_right (by decide), UInt8.ofNat_toNat, Wire.RareOp.ofUInt8?_toUInt8]
    dsimp only
    rw [hm, hse, UInt16.ofNat_toNat]
  | list l =>
    have hl : l < maxListRegs := of_decide_eq_true hwf
    have hl256 : l < 256 := by unfold maxListRegs at hl; omega
    have hlt := wireOp_lt .list
    dsimp only [encodeInstrWords, opcList]
    rw [List.cons_append, List.nil_append]
    dsimp only [decodeOneInstrWords]
    rw [pack4x8_b0 hlt hl256 (by omega) (by omega),
        pack4x8_b1 hlt hl256 (by omega) (by omega),
        pack4x8_hi16_zero hlt hl256]
    unfold decodeOneInstrFields
    rw [ite_eq_right (by decide), UInt8.ofNat_toNat, Wire.RareOp.ofUInt8?_toUInt8]
    dsimp only
    simp only [hl, decide_true, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  | const c =>
    have hc : c.toNat < 65536 := c.toBitVec.isLt
    have hlt := wireOp_lt .const
    dsimp only [encodeInstrWords, opcConst]
    rw [List.cons_append, List.nil_append]
    dsimp only [decodeOneInstrWords]
    rw [pack2x8u16_b0 hlt (by omega) hc,
        pack2x8u16_b1 hlt (by omega) hc,
        pack2x8u16_hi16 hlt (by omega) hc]
    unfold decodeOneInstrFields
    rw [ite_eq_right (by decide), UInt8.ofNat_toNat, Wire.RareOp.ofUInt8?_toUInt8]
    dsimp only
    rw [ite_eq_left (beq_self_eq_true 0), UInt16.ofNat_toNat]
  | num r =>
    have hr : r < maxTermRegs := of_decide_eq_true hwf
    have hr256 : r < 256 := by unfold maxTermRegs at hr; omega
    have hlt := wireOp_lt .num
    dsimp only [encodeInstrWords, opcNum]
    rw [List.cons_append, List.nil_append]
    dsimp only [decodeOneInstrWords]
    rw [pack4x8_b0 hlt hr256 (by omega) (by omega),
        pack4x8_b1 hlt hr256 (by omega) (by omega),
        pack4x8_hi16_zero hlt hr256]
    unfold decodeOneInstrFields
    rw [ite_eq_right (by decide), UInt8.ofNat_toNat, Wire.RareOp.ofUInt8?_toUInt8]
    dsimp only
    simp only [hr, decide_true, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  | numx e =>
    dsimp only [Instr.wordWf, exprWf] at hwf
    simp only [Bool.and_eq_true] at hwf
    rcases hwf with ⟨hlen0, hall⟩
    have hlen : e.length < 256 := of_decide_eq_true hlen0
    have hlt := wireOp_lt .numx
    dsimp only [encodeInstrWords, opcNumx]
    rw [List.cons_append]
    dsimp only [decodeOneInstrWords]
    rw [pack4x8_b0 hlt hlen (by omega) (by omega),
        pack4x8_b1 hlt hlen (by omega) (by omega),
        pack4x8_hi16_zero hlt hlen]
    unfold decodeOneInstrFields
    rw [ite_eq_right (by decide), UInt8.ofNat_toNat, Wire.RareOp.ofUInt8?_toUInt8]
    dsimp only
    rw [ite_eq_left (beq_self_eq_true 0), decodeExprWords_append e hall rest]
  | bvlit rv rw =>
    dsimp only [Instr.wordWf] at hwf
    simp only [Bool.and_eq_true] at hwf
    rcases hwf with ⟨hrv0, hrw0⟩
    have hrv : rv < maxTermRegs := of_decide_eq_true hrv0
    have hrw : rw < maxNumRegs := of_decide_eq_true hrw0
    have hrv256 : rv < 256 := by unfold maxTermRegs at hrv; omega
    have hrw256 : rw < 256 := by unfold maxNumRegs at hrw; omega
    have hlt := wireOp_lt .bvlit
    dsimp only [encodeInstrWords, opcBvlit]
    rw [List.cons_append, List.nil_append]
    dsimp only [decodeOneInstrWords]
    rw [pack4x8_b0 hlt hrv256 hrw256 (by omega),
        pack4x8_b1 hlt hrv256 hrw256 (by omega),
        pack4x8_b2 hlt hrv256 hrw256 (by omega),
        pack4x8_b3 hlt hrv256 hrw256 (by omega)]
    unfold decodeOneInstrFields
    rw [ite_eq_right (by decide), UInt8.ofNat_toNat, Wire.RareOp.ofUInt8?_toUInt8]
    dsimp only
    simp only [hrv, hrw, decide_true, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  | bvx k e1 e2 =>
    dsimp only [Instr.wordWf, exprWf] at hwf
    simp only [Bool.and_eq_true] at hwf
    rcases hwf with ⟨⟨hl10, ha1⟩, ⟨hl20, ha2⟩⟩
    have hl1 : e1.length < 256 := of_decide_eq_true hl10
    have hl2 : e2.length < 256 := of_decide_eq_true hl20
    have hk := encodeBvxKind_lt k
    have hlt := wireOp_lt .bvx
    dsimp only [encodeInstrWords, opcBvx]
    rw [List.cons_append, List.append_assoc]
    dsimp only [decodeOneInstrWords]
    rw [pack4x8_b0 hlt hk hl1 hl2,
        pack4x8_b1 hlt hk hl1 hl2,
        pack4x8_b2 hlt hk hl1 hl2,
        pack4x8_b3 hlt hk hl1 hl2]
    unfold decodeOneInstrFields
    rw [ite_eq_right (by decide), UInt8.ofNat_toNat, Wire.RareOp.ofUInt8?_toUInt8]
    dsimp only
    rw [decodeBvxKind_encodeBvxKind,
      decodeExprWords_append e1 ha1 (encodeExprWords e2 ++ rest)]
    dsimp only
    rw [decodeExprWords_append e2 ha2 rest]
  | sort r kind =>
    dsimp only [Instr.wordWf] at hwf
    simp only [Bool.and_eq_true] at hwf
    rcases hwf with ⟨hr0, hkw⟩
    have hr : r < maxTermRegs := of_decide_eq_true hr0
    have hr256 : r < 256 := by unfold maxTermRegs at hr; omega
    have hsg := decodeSortGuard_encodeSortGuard hkw
    rcases hks : encodeSortGuard kind with ⟨kt, arg⟩
    rw [hks] at hsg
    rcases hsg with ⟨hkt, harg, hdec⟩
    have hlt := wireOp_lt .sort
    dsimp only [encodeInstrWords, opcSort]
    rw [hks, List.cons_append, List.nil_append]
    dsimp only [decodeOneInstrWords]
    rw [pack4x8_b0 hlt hr256 hkt harg,
        pack4x8_b1 hlt hr256 hkt harg,
        pack4x8_b2 hlt hr256 hkt harg,
        pack4x8_b3 hlt hr256 hkt harg]
    unfold decodeOneInstrFields
    rw [ite_eq_right (by decide), UInt8.ofNat_toNat, Wire.RareOp.ofUInt8?_toUInt8]
    dsimp only
    rw [ite_eq_left hr, hdec]
  | numv rn r =>
    dsimp only [Instr.wordWf] at hwf
    simp only [Bool.and_eq_true] at hwf
    rcases hwf with ⟨hrn0, hr0⟩
    have hrn : rn < maxNumRegs := of_decide_eq_true hrn0
    have hr : r < maxTermRegs := of_decide_eq_true hr0
    have hrn256 : rn < 256 := by unfold maxNumRegs at hrn; omega
    have hr256 : r < 256 := by unfold maxTermRegs at hr; omega
    have hlt := wireOp_lt .numv
    dsimp only [encodeInstrWords, opcNumv]
    rw [List.cons_append, List.nil_append]
    dsimp only [decodeOneInstrWords]
    rw [pack4x8_b0 hlt hrn256 hr256 (by omega),
        pack4x8_b1 hlt hrn256 hr256 (by omega),
        pack4x8_b2 hlt hrn256 hr256 (by omega),
        pack4x8_b3 hlt hrn256 hr256 (by omega)]
    unfold decodeOneInstrFields
    rw [ite_eq_right (by decide), UInt8.ofNat_toNat, Wire.RareOp.ofUInt8?_toUInt8]
    dsimp only
    simp only [hrn, hr, decide_true, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  | width rn r =>
    dsimp only [Instr.wordWf] at hwf
    simp only [Bool.and_eq_true] at hwf
    rcases hwf with ⟨hrn0, hr0⟩
    have hrn : rn < maxNumRegs := of_decide_eq_true hrn0
    have hr : r < maxTermRegs := of_decide_eq_true hr0
    have hrn256 : rn < 256 := by unfold maxNumRegs at hrn; omega
    have hr256 : r < 256 := by unfold maxTermRegs at hr; omega
    have hlt := wireOp_lt .width
    dsimp only [encodeInstrWords, opcWidth]
    rw [List.cons_append, List.nil_append]
    dsimp only [decodeOneInstrWords]
    rw [pack4x8_b0 hlt hrn256 hr256 (by omega),
        pack4x8_b1 hlt hrn256 hr256 (by omega),
        pack4x8_b2 hlt hrn256 hr256 (by omega),
        pack4x8_b3 hlt hrn256 hr256 (by omega)]
    unfold decodeOneInstrFields
    rw [ite_eq_right (by decide), UInt8.ofNat_toNat, Wire.RareOp.ofUInt8?_toUInt8]
    dsimp only
    simp only [hrn, hr, decide_true, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  | gnum rel e1 e2 =>
    dsimp only [Instr.wordWf, exprWf] at hwf
    simp only [Bool.and_eq_true] at hwf
    rcases hwf with ⟨⟨hl10, ha1⟩, ⟨hl20, ha2⟩⟩
    have hl1 : e1.length < 256 := of_decide_eq_true hl10
    have hl2 : e2.length < 256 := of_decide_eq_true hl20
    have hrel := encodeNumRel_lt rel
    have hlt := wireOp_lt .gnum
    dsimp only [encodeInstrWords, opcGnum]
    rw [List.cons_append, List.append_assoc]
    dsimp only [decodeOneInstrWords]
    rw [pack4x8_b0 hlt hrel hl1 hl2,
        pack4x8_b1 hlt hrel hl1 hl2,
        pack4x8_b2 hlt hrel hl1 hl2,
        pack4x8_b3 hlt hrel hl1 hl2]
    unfold decodeOneInstrFields
    rw [ite_eq_right (by decide), UInt8.ofNat_toNat, Wire.RareOp.ofUInt8?_toUInt8]
    dsimp only
    rw [decodeNumRel_encodeNumRel,
      decodeExprWords_append e1 ha1 (encodeExprWords e2 ++ rest)]
    dsimp only
    rw [decodeExprWords_append e2 ha2 rest]
  | glit pred r e =>
    dsimp only [Instr.wordWf, exprWf] at hwf
    simp only [Bool.and_eq_true] at hwf
    rcases hwf with ⟨hr0, ⟨hle0, hae⟩⟩
    have hr : r < maxTermRegs := of_decide_eq_true hr0
    have hle : e.length < 256 := of_decide_eq_true hle0
    have hr256 : r < 256 := by unfold maxTermRegs at hr; omega
    have hpred := encodeLitPred_lt pred
    have hlt := wireOp_lt .glit
    dsimp only [encodeInstrWords, opcGlit]
    rw [List.cons_append]
    dsimp only [decodeOneInstrWords]
    rw [pack4x8_b0 hlt hpred hr256 hle,
        pack4x8_b1 hlt hpred hr256 hle,
        pack4x8_b2 hlt hpred hr256 hle,
        pack4x8_b3 hlt hpred hr256 hle]
    unfold decodeOneInstrFields
    rw [ite_eq_right (by decide), UInt8.ofNat_toNat, Wire.RareOp.ofUInt8?_toUInt8]
    dsimp only
    rw [ite_eq_left hr, decodeLitPred_encodeLitPred, decodeExprWords_append e hae rest]

private theorem encodeInstrWords_len_pos (ins : Instr) :
    1 ≤ (encodeInstrWords ins).length := by
  cases ins <;> exact Nat.succ_le_succ (Nat.zero_le _)

private theorem encodeInstrsWords_len_ge :
    ∀ (inss : List Instr), inss.length ≤ (encodeInstrsWords inss).length
  | [] => Nat.le_refl 0
  | ins :: rest => by
    dsimp only [List.length, encodeInstrsWords]
    rw [List.length_append]
    have h1 := encodeInstrWords_len_pos ins
    have h2 := encodeInstrsWords_len_ge rest
    omega

private theorem encodeInstrWords_ne_nil (ins : Instr) (tail : List UInt32) :
    encodeInstrWords ins ++ tail ≠ [] := by
  cases ins <;> intro h <;> cases h

private theorem decodeInstrsWordsGo_encodeInstrsWords :
    ∀ (inss : List Instr) (fuel : Nat),
      inss.all Instr.wordWf = true →
      inss.length ≤ fuel →
      decodeInstrsWordsGo fuel (encodeInstrsWords inss) = some inss
  | [], 0, _, _ => rfl
  | [], _ + 1, _, _ => rfl
  | _ :: _, 0, _, hlen => by cases hlen
  | ins :: rest, fuel + 1, hwf, hlen => by
    simp only [List.all_cons, Bool.and_eq_true] at hwf
    rcases hwf with ⟨hins, hrest⟩
    simp only [List.length_cons] at hlen
    have hne := encodeInstrWords_ne_nil ins (encodeInstrsWords rest)
    dsimp only [encodeInstrsWords]
    cases hws : encodeInstrWords ins ++ encodeInstrsWords rest with
    | nil => exact False.elim (hne hws)
    | cons w wsTail =>
      dsimp only [decodeInstrsWordsGo]
      rw [← hws, decodeOneInstrWords_append ins hins (encodeInstrsWords rest)]
      dsimp only
      rw [decodeInstrsWordsGo_encodeInstrsWords rest fuel hrest (by omega)]

public theorem decodeInstrsWords_encodeInstrsWords (inss : List Instr)
    (hwf : inss.all Instr.wordWf = true) :
    decodeInstrsWords (encodeInstrsWords inss) = some inss :=
  decodeInstrsWordsGo_encodeInstrsWords inss (encodeInstrsWords inss).length hwf
    (encodeInstrsWords_len_ge inss)

/-! ## 4. `Rule` ↔ `List Instr` Decompiler Round-Trip & Sound Inverse -/

private theorem compileGuard_wordWf {g : Guard} (hg : g.wf = true) :
    (compileGuard g).wordWf = true := by
  cases g <;> exact hg

private theorem decompileGuard_compileGuard {g : Guard} (hg : g.wf = true) :
    decompileGuard (compileGuard g) = some g := by
  cases g <;> (dsimp only [compileGuard, decompileGuard]; rw [ite_eq_left hg])

private theorem ite_some_eq {α : Type} {c : Bool} {x y : α}
    (h : (if c = true then some x else none) = some y) : y = x ∧ c = true := by
  cases c
  · cases h
  · injection h with h; exact ⟨h.symm, rfl⟩

private theorem compileGuard_of_decompileGuard {ins : Instr} {g : Guard}
    (h : decompileGuard ins = some g) :
    compileGuard g = ins ∧ g.wf = true := by
  cases ins <;> dsimp only [decompileGuard] at h <;>
    first
    | cases h
    | (obtain ⟨rfl, hg⟩ := ite_some_eq h; exact ⟨rfl, hg⟩)

private theorem compilePat_wordWf :
    ∀ (p : Pat) (inAppv : Bool),
      p.wfIn inAppv = true → (compilePat p).all Instr.wordWf = true
  | .var r, _, h => by
    have hr : r < maxTermRegs := of_decide_eq_true h
    have hr256 : r < 256 := by unfold maxTermRegs at hr; omega
    dsimp only [compilePat, List.all, Instr.wordWf]
    simp only [hr256, decide_true, Bool.and_self]
  | .wild w, _, h => by
    have hw : w < maxWildSlots := of_decide_eq_true h
    have hw256 : wildSlotBias + w < 256 := by unfold wildSlotBias maxWildSlots at *; omega
    dsimp only [compilePat, List.all, Instr.wordWf]
    simp only [hw256, decide_true, Bool.and_self]
  | .app _ args, _, h => by
    dsimp only [Pat.wfIn] at h
    simp only [Bool.and_eq_true] at h
    dsimp only [compilePat, List.all, Instr.wordWf]
    rw [h.1, compilePatList_wordWf args false h.2]
    rfl
  | .appv _ _ items, _, h => by
    dsimp only [Pat.wfIn] at h
    simp only [Bool.and_eq_true] at h
    dsimp only [compilePat, List.all, Instr.wordWf]
    rw [h.1, compilePatList_wordWf items true h.2]
    rfl
  | .list _, _, h => by
    dsimp only [Pat.wfIn] at h
    simp only [Bool.and_eq_true] at h
    dsimp only [compilePat, List.all, Instr.wordWf]
    rw [h.2]; rfl
  | .const _, _, _ => rfl
  | .num _, _, h => by
    dsimp only [Pat.wfIn] at h
    dsimp only [compilePat, List.all, Instr.wordWf]
    rw [h]; rfl
  | .numx _, _, h => by
    dsimp only [Pat.wfIn] at h
    dsimp only [compilePat, List.all, Instr.wordWf]
    rw [h]; rfl
  | .bvlit _ _, _, h => by
    dsimp only [Pat.wfIn] at h
    dsimp only [compilePat, List.all, Instr.wordWf]
    rw [h]; rfl
  | .bvx _ _ _, _, h => by
    dsimp only [Pat.wfIn] at h
    dsimp only [compilePat, List.all, Instr.wordWf]
    rw [h]; rfl
  | .withGuard g body, _, h => by
    dsimp only [Pat.wfIn] at h
    simp only [Bool.and_eq_true] at h
    dsimp only [compilePat, List.all]
    rw [compileGuard_wordWf h.1, compilePat_wordWf body false h.2]
    rfl
where
  compilePatList_wordWf :
      ∀ (ps : List Pat) (flag : Bool),
        Pat.wfIn.argsInWf flag ps = true →
        (compilePat.compilePatList ps).all Instr.wordWf = true
    | [], _, _ => rfl
    | p :: ps, flag, h => by
      dsimp only [Pat.wfIn.argsInWf] at h
      simp only [Bool.and_eq_true] at h
      dsimp only [compilePat.compilePatList]
      rw [List.all_append, compilePat_wordWf p flag h.1, compilePatList_wordWf ps flag h.2]
      rfl

private theorem compilePrems_wordWf :
    ∀ (idx : Nat) (ps : List Pat),
      idx + ps.length < 256 →
      ps.all Pat.wf = true →
      (compilePrems idx ps).all Instr.wordWf = true
  | _, [], _, _ => rfl
  | idx, p :: ps, hlen, hwf => by
    simp only [List.length_cons] at hlen
    simp only [List.all_cons, Bool.and_eq_true] at hwf
    have hidx : decide (idx < 256) = true := decide_eq_true (by omega)
    dsimp only [compilePrems]
    rw [List.all_append]
    dsimp only [List.all, Instr.wordWf]
    rw [hidx, compilePat_wordWf p false hwf.1,
      compilePrems_wordWf (idx + 1) ps (by omega) hwf.2]
    rfl

public theorem compileRuleInstrs_wordWf {r : Rule} (hwf : r.wf = true) :
    (compileRuleInstrs r).all Instr.wordWf = true := by
  simp only [Rule.wf, Bool.and_eq_true] at hwf
  rcases hwf with ⟨⟨⟨⟨⟨⟨hc, hplen0⟩, hpall⟩, _⟩, hgall⟩, _⟩, _⟩
  have hplen : r.prems.length < 256 := by simpa using hplen0
  have hgwf : (r.guards.map compileGuard).all Instr.wordWf = true := by
    rw [List.all_map]
    refine List.all_eq_true.mpr ?_
    intro g hgmem
    exact compileGuard_wordWf (List.all_eq_true.mp hgall g hgmem)
  unfold compileRuleInstrs
  simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true]
  dsimp only [Instr.wordWf]
  rw [compilePat_wordWf r.concl false hc,
    compilePrems_wordWf 0 r.prems (by omega) hpall, hgwf]
  rfl

private theorem decompilePatGo_compilePat :
    ∀ (p : Pat) (inAppv : Bool) (fuel : Nat) (rest : List Instr),
      p.wfIn inAppv = true →
      (compilePat p).length ≤ fuel →
      decompilePatGo fuel inAppv (compilePat p ++ rest) = some (p, rest)
  | .var r, _, _ + 1, _, hwf, _ => by
    have hr : r < maxTermRegs := of_decide_eq_true hwf
    dsimp only [compilePat]
    rw [List.cons_append, List.nil_append]
    dsimp only [decompilePatGo]
    exact ite_eq_left hr
  | .var _, _, 0, _, _, hfuel => by cases hfuel
  | .wild w, _, _ + 1, _, hwf, _ => by
    have hw : w < maxWildSlots := of_decide_eq_true hwf
    have hnot : ¬ (wildSlotBias + w < maxTermRegs) := by
      unfold wildSlotBias maxTermRegs; omega
    have hlo : decide (wildSlotBias ≤ wildSlotBias + w) = true := decide_eq_true (by omega)
    have hhi : decide (wildSlotBias + w < wildSlotBias + maxWildSlots) = true :=
      decide_eq_true (by omega)
    have hsub : wildSlotBias + w - wildSlotBias = w := by omega
    dsimp only [compilePat]
    rw [List.cons_append, List.nil_append]
    dsimp only [decompilePatGo]
    rw [ite_eq_right hnot, hlo, hhi, ite_eq_left (Bool.and_self true), hsub]
  | .wild _, _, 0, _, _, hfuel => by cases hfuel
  | .app op args, _, fuel + 1, rest, hwf, hfuel => by
    dsimp only [Pat.wfIn] at hwf
    simp only [Bool.and_eq_true] at hwf
    have hn : args.length < 256 := of_decide_eq_true hwf.1
    dsimp only [compilePat, List.length] at hfuel
    have hlist := decompilePatListGo_compilePatList args false fuel rest hwf.2 (by omega)
    dsimp only [compilePat]
    rw [List.cons_append]
    dsimp only [decompilePatGo]
    rw [ite_eq_left hn, hlist]
  | .app _ _, _, 0, _, _, hfuel => by cases hfuel
  | .appv op se items, _, fuel + 1, rest, hwf, hfuel => by
    dsimp only [Pat.wfIn] at hwf
    simp only [Bool.and_eq_true] at hwf
    have hm : items.length < 128 := of_decide_eq_true hwf.1
    dsimp only [compilePat, List.length] at hfuel
    have hlist := decompilePatListGo_compilePatList items true fuel rest hwf.2 (by omega)
    dsimp only [compilePat]
    rw [List.cons_append]
    dsimp only [decompilePatGo]
    rw [ite_eq_left hm, hlist]
  | .appv _ _ _, _, 0, _, _, hfuel => by cases hfuel
  | .list l, _, _ + 1, _, hwf, _ => by
    dsimp only [Pat.wfIn] at hwf
    dsimp only [compilePat]
    rw [List.cons_append, List.nil_append]
    dsimp only [decompilePatGo]
    exact ite_eq_left hwf
  | .list _, _, 0, _, _, hfuel => by cases hfuel
  | .const _, _, _ + 1, _, _, _ => rfl
  | .const _, _, 0, _, _, hfuel => by cases hfuel
  | .num r, _, _ + 1, _, hwf, _ => by
    have hr : r < maxTermRegs := of_decide_eq_true hwf
    dsimp only [compilePat]
    rw [List.cons_append, List.nil_append]
    dsimp only [decompilePatGo]
    exact ite_eq_left hr
  | .num _, _, 0, _, _, hfuel => by cases hfuel
  | .numx _, _, _ + 1, _, hwf, _ => by
    dsimp only [Pat.wfIn] at hwf
    dsimp only [compilePat]
    rw [List.cons_append, List.nil_append]
    dsimp only [decompilePatGo]
    exact ite_eq_left hwf
  | .numx _, _, 0, _, _, hfuel => by cases hfuel
  | .bvlit rv rw, _, _ + 1, _, hwf, _ => by
    dsimp only [Pat.wfIn] at hwf
    dsimp only [compilePat]
    rw [List.cons_append, List.nil_append]
    dsimp only [decompilePatGo]
    exact ite_eq_left hwf
  | .bvlit _ _, _, 0, _, _, hfuel => by cases hfuel
  | .bvx _ _ _, _, _ + 1, _, hwf, _ => by
    dsimp only [Pat.wfIn] at hwf
    dsimp only [compilePat]
    rw [List.cons_append, List.nil_append]
    dsimp only [decompilePatGo]
    exact ite_eq_left hwf
  | .bvx _ _ _, _, 0, _, _, hfuel => by cases hfuel
  | .withGuard g body, _, fuel + 1, rest, hwf, hfuel => by
    dsimp only [Pat.wfIn] at hwf
    simp only [Bool.and_eq_true] at hwf
    dsimp only [compilePat, List.length] at hfuel
    have hbody := decompilePatGo_compilePat body false fuel rest hwf.2 (by omega)
    dsimp only [compilePat]
    rw [List.cons_append]
    cases g <;> (
      dsimp only [compileGuard, decompilePatGo, decompileGuard]
      rw [ite_eq_left hwf.1]
      dsimp only
      rw [hbody])
  | .withGuard _ _, _, 0, _, _, hfuel => by cases hfuel
where
  decompilePatListGo_compilePatList :
      ∀ (ps : List Pat) (flag : Bool) (fuel : Nat) (rest : List Instr),
        Pat.wfIn.argsInWf flag ps = true →
        (compilePat.compilePatList ps).length ≤ fuel →
        parseMany (decompilePatGo fuel flag) ps.length
          (compilePat.compilePatList ps ++ rest) = some (ps, rest)
    | [], _, _, _, _, _ => rfl
    | p :: ps, flag, fuel, rest, hwf, hfuel => by
      dsimp only [Pat.wfIn.argsInWf] at hwf
      simp only [Bool.and_eq_true] at hwf
      dsimp only [compilePat.compilePatList] at hfuel
      rw [List.length_append] at hfuel
      have hp := decompilePatGo_compilePat p flag fuel
        (compilePat.compilePatList ps ++ rest) hwf.1 (by omega)
      have hps := decompilePatListGo_compilePatList ps flag fuel rest hwf.2 (by omega)
      dsimp only [compilePat.compilePatList, List.length, parseMany]
      rw [List.append_assoc, hp]
      dsimp only
      rw [hps]

private theorem decompileGuardsEnd_map :
    ∀ (gs : List Guard),
      gs.all Guard.wf = true →
      decompileGuardsEnd (gs.map compileGuard ++ [.end_]) = some gs
  | [], _ => rfl
  | g :: gs, hwf => by
    simp only [List.all_cons, Bool.and_eq_true] at hwf
    have ih := decompileGuardsEnd_map gs hwf.2
    dsimp only [List.map]
    rw [List.cons_append]
    cases g <;> (
      dsimp only [compileGuard, decompileGuardsEnd, decompileGuard]
      rw [ite_eq_left hwf.1, ih])

private theorem decompilePremsGo_compilePrems :
    ∀ (ps : List Pat) (idx fuel : Nat) (gs : List Guard),
      ps.all Pat.wf = true →
      (compilePrems idx ps).length + 1 ≤ fuel →
      decompilePremsGo fuel idx (compilePrems idx ps ++ (gs.map compileGuard ++ [.end_])) =
        some (ps, gs.map compileGuard ++ [.end_])
  | [], _, 0, _, _, hfuel => by omega
  | [], _, _ + 1, [], _, _ => rfl
  | [], _, _ + 1, g :: _, _, _ => by
    cases g <;> rfl
  | _ :: _, _, 0, _, _, hfuel => by cases hfuel
  | p :: ps, idx, fuel + 1, gs, hwf, hfuel => by
    simp only [List.all_cons, Bool.and_eq_true] at hwf
    dsimp only [compilePrems] at hfuel ⊢
    simp only [List.cons_append, List.append_assoc, List.length_cons,
      List.length_append] at hfuel ⊢
    have hp := decompilePatGo_compilePat p false fuel
      (compilePrems (idx + 1) ps ++ (gs.map compileGuard ++ [.end_])) hwf.1 (by omega)
    have hps := decompilePremsGo_compilePrems ps (idx + 1) fuel gs hwf.2 (by omega)
    dsimp only [decompilePremsGo]
    rw [ite_eq_left (beq_self_eq_true idx), hp]
    dsimp only
    rw [hps]

/-- Instruction-level round-trip: `decompileRuleInstrs (compileRuleInstrs r) = some r`. -/
public theorem decompileRuleInstrs_compileRuleInstrs (r : Rule) (hwf : r.wf = true) :
    decompileRuleInstrs (compileRuleInstrs r) = some r := by
  have hwf0 := hwf
  simp only [Rule.wf, Bool.and_eq_true] at hwf0
  rcases hwf0 with ⟨⟨⟨⟨⟨⟨hc, _⟩, hpall⟩, _⟩, hgall⟩, _⟩, _⟩
  unfold compileRuleInstrs decompileRuleInstrs
  simp only [List.cons_append, List.append_assoc]
  let tail1 := compilePrems 0 r.prems ++ (r.guards.map compileGuard ++ [.end_])
  let fuel := (.concl :: (compilePat r.concl ++ tail1)).length + 1
  have hconcl : decompilePatGo fuel false (compilePat r.concl ++ tail1) =
      some (r.concl, tail1) := by
    refine decompilePatGo_compilePat r.concl false fuel tail1 hc ?_
    dsimp [fuel, tail1]
    simp only [List.length_cons, List.length_append]
    omega
  have hprems : decompilePremsGo fuel 0 tail1 =
      some (r.prems, r.guards.map compileGuard ++ [.end_]) := by
    refine decompilePremsGo_compilePrems r.prems 0 fuel r.guards hpall ?_
    dsimp [fuel, tail1]
    simp only [List.length_cons, List.length_append]
    omega
  have hguards := decompileGuardsEnd_map r.guards hgall
  change (match decompilePatGo fuel false (compilePat r.concl ++ tail1) with
    | some (concl, rest1) =>
      match decompilePremsGo fuel 0 rest1 with
      | some (prems, rest2) =>
        match decompileGuardsEnd rest2 with
        | some guards =>
          let r' : Rule := { concl := concl, prems := prems, guards := guards }
          if r'.wf then some r' else none
        | none => none
      | none => none
    | none => none) = some r
  rw [hconcl]
  dsimp only
  rw [hprems]
  dsimp only
  rw [hguards]
  dsimp only
  exact ite_eq_left hwf

/-- Main 17-op bytecode codec round-trip theorem (`<= std3`). -/
public theorem decode_encode (r : Rule) (hwf : r.wf = true) :
    decodeRule (encodeRule r) = some r := by
  unfold decodeRule encodeRule
  rw [bytesToWordsLE_wordsToBytesLE]
  dsimp only
  rw [decodeInstrsWords_encodeInstrsWords _ (compileRuleInstrs_wordWf hwf)]
  dsimp only
  exact decompileRuleInstrs_compileRuleInstrs r hwf

/-- Round-trip theorem for equational `RewriteRule` (`lhs => rhs`) bytecode encoding. -/
public theorem decodeRewrite_encodeRewrite (rw : RewriteRule) (eqOp : UInt16)
    (hname : rw.name = "") (hwf : rw.wf eqOp = true) :
    decodeRewriteRule (encodeRewriteRule rw eqOp) eqOp = some rw := by
  unfold decodeRewriteRule encodeRewriteRule RewriteRule.wf at *
  rw [decode_encode (rw.toRule eqOp) hwf]
  cases rw with
  | mk nm l r ps gs =>
    dsimp at hname
    subst hname
    dsimp only [RewriteRule.toRule]
    exact ite_eq_left (beq_self_eq_true eqOp)

private theorem compilePat_of_decompileGuard_step {fuel : Nat} {ins : Instr}
    {tail rest : List Instr} {p : Pat}
    (hg? : ∀ g, decompileGuard ins = some g → compileGuard g = ins)
    (hbody : ∀ body rest', decompilePatGo fuel false tail = some (body, rest') →
      compilePat body ++ rest' = tail)
    (h : (match decompileGuard ins with
      | some g =>
        match decompilePatGo fuel false tail with
        | some (body, rest') => some (Pat.withGuard g body, rest')
        | none => none
      | none => none) = some (p, rest)) :
    compilePat p ++ rest = ins :: tail := by
  cases hg : decompileGuard ins with
  | none => rw [hg] at h; cases h
  | some g =>
    rw [hg] at h
    dsimp only at h
    cases hb : decompilePatGo fuel false tail with
    | none => rw [hb] at h; cases h
    | some pr =>
      rw [hb] at h
      rcases pr with ⟨body, rest'⟩
      dsimp only at h
      injection h with hEq
      injection hEq with hp hr
      subst hp hr
      dsimp only [compilePat]
      rw [List.cons_append, hg? g hg, hbody body rest' hb]

private theorem compilePat_of_decompilePatGo :
    ∀ (fuel : Nat) (inAppv : Bool) (code rest : List Instr) (p : Pat),
      decompilePatGo fuel inAppv code = some (p, rest) →
      compilePat p ++ rest = code
  | 0, _, _, _, _, h => by cases h
  | _ + 1, _, [], _, _, h => by cases h
  | fuel + 1, inAppv, ins :: tail, rest, p, h => by
    cases ins with
    | var slot =>
      dsimp only [decompilePatGo] at h
      by_cases hs1 : slot < maxTermRegs
      · rw [ite_eq_left hs1] at h
        injection h with hEq; injection hEq with hp hr; subst hp hr; rfl
      · rw [ite_eq_right hs1] at h
        by_cases hs2 : (wildSlotBias ≤ slot && slot < wildSlotBias + maxWildSlots) = true
        · rw [ite_eq_left hs2] at h
          injection h with hEq; injection hEq with hp hr; subst hp hr
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hs2
          have hadd : wildSlotBias + (slot - wildSlotBias) = slot := by omega
          dsimp only [compilePat]
          rw [hadd]; rfl
        · rw [ite_eq_right hs2] at h; cases h
    | app op n =>
      dsimp only [decompilePatGo] at h
      by_cases hn : n < 256
      · rw [ite_eq_left hn] at h
        cases hl : parseMany (decompilePatGo fuel false) n tail with
        | none => rw [hl] at h; cases h
        | some pr =>
          rw [hl] at h
          rcases pr with ⟨args, rest'⟩
          dsimp only at h
          injection h with hEq; injection hEq with hp hr; subst hp hr
          obtain ⟨hlen, hcomp⟩ := compilePatList_of_decompilePatListGo fuel false n tail args
            rest' hl
          dsimp only [compilePat]
          rw [List.cons_append, hlen, hcomp]
      · rw [ite_eq_right hn] at h; cases h
    | appv op m se =>
      dsimp only [decompilePatGo] at h
      by_cases hm : m < 128
      · rw [ite_eq_left hm] at h
        cases hl : parseMany (decompilePatGo fuel true) m tail with
        | none => rw [hl] at h; cases h
        | some pr =>
          rw [hl] at h
          rcases pr with ⟨items, rest'⟩
          dsimp only at h
          injection h with hEq; injection hEq with hp hr; subst hp hr
          obtain ⟨hlen, hcomp⟩ := compilePatList_of_decompilePatListGo fuel true m tail items
            rest' hl
          dsimp only [compilePat]
          rw [List.cons_append, hlen, hcomp]
      · rw [ite_eq_right hm] at h; cases h
    | list l =>
      dsimp only [decompilePatGo] at h
      by_cases hc : (inAppv && decide (l < maxListRegs)) = true
      · rw [ite_eq_left hc] at h
        injection h with hEq; injection hEq with hp hr; subst hp hr; rfl
      · rw [ite_eq_right hc] at h; cases h
    | const c =>
      dsimp only [decompilePatGo] at h
      injection h with hEq; injection hEq with hp hr; subst hp hr; rfl
    | num r =>
      dsimp only [decompilePatGo] at h
      by_cases hc : r < maxTermRegs
      · rw [ite_eq_left hc] at h
        injection h with hEq; injection hEq with hp hr; subst hp hr; rfl
      · rw [ite_eq_right hc] at h; cases h
    | numx e =>
      dsimp only [decompilePatGo] at h
      by_cases hc : exprWf e = true
      · rw [ite_eq_left hc] at h
        injection h with hEq; injection hEq with hp hr; subst hp hr; rfl
      · rw [ite_eq_right hc] at h; cases h
    | bvlit rv rw =>
      dsimp only [decompilePatGo] at h
      by_cases hc : (decide (rv < maxTermRegs) && decide (rw < maxNumRegs)) = true
      · rw [ite_eq_left hc] at h
        injection h with hEq; injection hEq with hp hr; subst hp hr; rfl
      · rw [ite_eq_right hc] at h; cases h
    | bvx k e1 e2 =>
      dsimp only [decompilePatGo] at h
      by_cases hc : (exprWf e1 && exprWf e2) = true
      · rw [ite_eq_left hc] at h
        injection h with hEq; injection hEq with hp hr; subst hp hr; rfl
      · rw [ite_eq_right hc] at h; cases h
    | end_ | concl | prem _ =>
      cases h
    | sort r kind =>
      dsimp only [decompilePatGo] at h
      exact compilePat_of_decompileGuard_step
        (fun _ hg => (compileGuard_of_decompileGuard hg).1)
        (fun b r' hb => compilePat_of_decompilePatGo fuel false tail r' b hb) h
    | numv rn r =>
      dsimp only [decompilePatGo] at h
      exact compilePat_of_decompileGuard_step
        (fun _ hg => (compileGuard_of_decompileGuard hg).1)
        (fun b r' hb => compilePat_of_decompilePatGo fuel false tail r' b hb) h
    | width rn r =>
      dsimp only [decompilePatGo] at h
      exact compilePat_of_decompileGuard_step
        (fun _ hg => (compileGuard_of_decompileGuard hg).1)
        (fun b r' hb => compilePat_of_decompilePatGo fuel false tail r' b hb) h
    | gnum rel e1 e2 =>
      dsimp only [decompilePatGo] at h
      exact compilePat_of_decompileGuard_step
        (fun _ hg => (compileGuard_of_decompileGuard hg).1)
        (fun b r' hb => compilePat_of_decompilePatGo fuel false tail r' b hb) h
    | glit pred r e =>
      dsimp only [decompilePatGo] at h
      exact compilePat_of_decompileGuard_step
        (fun _ hg => (compileGuard_of_decompileGuard hg).1)
        (fun b r' hb => compilePat_of_decompilePatGo fuel false tail r' b hb) h
where
  compilePatList_of_decompilePatListGo :
      ∀ (fuel : Nat) (flag : Bool) (count : Nat) (code : List Instr)
        (ps : List Pat) (rest : List Instr),
        parseMany (decompilePatGo fuel flag) count code = some (ps, rest) →
        ps.length = count ∧ compilePat.compilePatList ps ++ rest = code
    | _, _, 0, code, ps, rest, h => by
      dsimp only [parseMany] at h
      injection h with hEq; injection hEq with hps hr; subst hps hr
      exact ⟨rfl, rfl⟩
    | fuel, flag, count + 1, code, ps, rest, h => by
      dsimp only [parseMany] at h
      cases hp : decompilePatGo fuel flag code with
      | none => rw [hp] at h; cases h
      | some pr1 =>
        rw [hp] at h
        rcases pr1 with ⟨p, rest1⟩
        dsimp only at h
        cases hps : parseMany (decompilePatGo fuel flag) count rest1 with
        | none => rw [hps] at h; cases h
        | some pr2 =>
          rw [hps] at h
          rcases pr2 with ⟨psTail, rest2⟩
          dsimp only at h
          injection h with hEq
          injection hEq with hpsEq hrEq
          subst hpsEq hrEq
          have hc1 := compilePat_of_decompilePatGo fuel flag code rest1 p hp
          obtain ⟨hlen, hc2⟩ := compilePatList_of_decompilePatListGo fuel flag count rest1
            psTail rest2 hps
          refine ⟨congrArg Nat.succ hlen, ?_⟩
          unfold compilePat.compilePatList
          rw [List.append_assoc, hc2, hc1]

private theorem compilePrems_of_decompilePremsGo :
    ∀ (fuel idx : Nat) (code rest : List Instr) (ps : List Pat),
      decompilePremsGo fuel idx code = some (ps, rest) →
      compilePrems idx ps ++ rest = code
  | 0, _, _, _, _, h => by cases h
  | _ + 1, _, [], rest, ps, h => by
    dsimp only [decompilePremsGo] at h
    injection h with hEq; injection hEq with hps hr; subst hps hr
    rfl
  | fuel + 1, idx, ins :: tail, rest, ps, h => by
    cases ins with
    | prem k =>
      dsimp only [decompilePremsGo] at h
      by_cases hk : (k == idx) = true
      · rw [ite_eq_left hk] at h
        simp only [beq_iff_eq] at hk
        subst hk
        cases hp : decompilePatGo fuel false tail with
        | none => rw [hp] at h; cases h
        | some pr1 =>
          rw [hp] at h
          rcases pr1 with ⟨p, rest1⟩
          dsimp only at h
          cases hps : decompilePremsGo fuel (k + 1) rest1 with
          | none => rw [hps] at h; cases h
          | some pr2 =>
            rw [hps] at h
            rcases pr2 with ⟨psTail, rest2⟩
            dsimp only at h
            injection h with hEq
            injection hEq with hpsEq hrEq
            subst hpsEq hrEq
            have hc1 := compilePat_of_decompilePatGo fuel false tail rest1 p hp
            have hc2 := compilePrems_of_decompilePremsGo fuel (k + 1) rest1 rest2 psTail hps
            unfold compilePrems
            simp only [List.cons_append, List.append_assoc]
            rw [hc2, hc1]
      · rw [ite_eq_right hk] at h; cases h
    | _ =>
      dsimp only [decompilePremsGo] at h
      injection h with hEq; injection hEq with hps hr; subst hps hr
      rfl

private theorem compileGuard_step_of_decompileGuardsEnd {ins : Instr}
    {rest : List Instr} {gs : List Guard}
    (hrec : ∀ gsTail, decompileGuardsEnd rest = some gsTail →
      gsTail.map compileGuard ++ [.end_] = rest)
    (h : (match decompileGuard ins, decompileGuardsEnd rest with
      | some g, some gs' => some (g :: gs')
      | _, _ => none) = some gs) :
    gs.map compileGuard ++ [.end_] = ins :: rest := by
  cases hg : decompileGuard ins with
  | none => rw [hg] at h; cases h
  | some g =>
    rw [hg] at h
    cases hgs : decompileGuardsEnd rest with
    | none => rw [hgs] at h; cases h
    | some gsTail =>
      rw [hgs] at h
      dsimp only at h
      injection h with hEq
      subst hEq
      dsimp only [List.map]
      rw [List.cons_append, (compileGuard_of_decompileGuard hg).1, hrec gsTail hgs]

private theorem compileGuards_of_decompileGuardsEnd :
    ∀ (code : List Instr) (gs : List Guard),
      decompileGuardsEnd code = some gs →
      gs.map compileGuard ++ [.end_] = code
  | [], _, h => by cases h
  | ins :: rest, gs, h => by
    cases ins with
    | end_ =>
      cases rest with
      | nil =>
        dsimp only [decompileGuardsEnd] at h
        injection h with h
        subst h
        rfl
      | cons _ _ => cases h
    | concl | prem _ | var _ | app _ _ | appv _ _ _ | list _ | const _ | num _ | numx _
    | bvlit _ _ | bvx _ _ _ =>
      cases h
    | sort _ _ =>
      exact compileGuard_step_of_decompileGuardsEnd
        (fun gsTail hgs => compileGuards_of_decompileGuardsEnd rest gsTail hgs) h
    | numv _ _ =>
      exact compileGuard_step_of_decompileGuardsEnd
        (fun gsTail hgs => compileGuards_of_decompileGuardsEnd rest gsTail hgs) h
    | width _ _ =>
      exact compileGuard_step_of_decompileGuardsEnd
        (fun gsTail hgs => compileGuards_of_decompileGuardsEnd rest gsTail hgs) h
    | gnum _ _ _ =>
      exact compileGuard_step_of_decompileGuardsEnd
        (fun gsTail hgs => compileGuards_of_decompileGuardsEnd rest gsTail hgs) h
    | glit _ _ _ =>
      exact compileGuard_step_of_decompileGuardsEnd
        (fun gsTail hgs => compileGuards_of_decompileGuardsEnd rest gsTail hgs) h

/-- Soundness of `decompileRuleInstrs`: any decoded `Rule` is well-formed and compiles back
to the exact input instruction stream `code`. -/
public theorem compileRuleInstrs_of_decompileRuleInstrs {code : List Instr} {r : Rule}
    (h : decompileRuleInstrs code = some r) :
    compileRuleInstrs r = code ∧ r.wf = true := by
  cases code with
  | nil => cases h
  | cons first rest =>
    cases first <;> try cases h
    let fuel := (Instr.concl :: rest).length + 1
    have h0 :
        (match decompilePatGo fuel false rest with
          | some (concl, rest1) =>
            match decompilePremsGo fuel 0 rest1 with
            | some (prems, rest2) =>
              match decompileGuardsEnd rest2 with
              | some guards =>
                let r' : Rule := { concl := concl, prems := prems, guards := guards }
                if r'.wf then some r' else none
              | none => none
            | none => none
          | none => none) = some r := h
    cases hc : decompilePatGo fuel false rest with
    | none => rw [hc] at h0; cases h0
    | some pr1 =>
      rw [hc] at h0
      rcases pr1 with ⟨concl, rest1⟩
      dsimp only at h0
      cases hp : decompilePremsGo fuel 0 rest1 with
      | none => rw [hp] at h0; cases h0
      | some pr2 =>
        rw [hp] at h0
        rcases pr2 with ⟨prems, rest2⟩
        dsimp only at h0
        cases hg : decompileGuardsEnd rest2 with
        | none => rw [hg] at h0; cases h0
        | some guards =>
          rw [hg] at h0
          dsimp only at h0
          by_cases hwf : ({ concl := concl, prems := prems, guards := guards } : Rule).wf = true
          · rw [ite_eq_left hwf] at h0
            injection h0 with h0
            subst h0
            have h1 := compilePat_of_decompilePatGo fuel false rest rest1 concl hc
            have h2 := compilePrems_of_decompilePremsGo fuel 0 rest1 rest2 prems hp
            have h3 := compileGuards_of_decompileGuardsEnd rest2 guards hg
            refine ⟨?_, hwf⟩
            unfold compileRuleInstrs
            dsimp only
            simp only [List.cons_append, List.append_assoc]
            rw [h3, h2, h1]
          · rw [ite_eq_right hwf] at h0; cases h0

end LeanQbe.T.Examples.Cpc.Rare
