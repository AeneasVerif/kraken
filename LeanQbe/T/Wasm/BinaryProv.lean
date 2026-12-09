/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Ast
public import LeanQbe.T.Wasm.Validate
public import LeanQbe.T.Wasm.Decode
public import LeanQbe.T.Wasm.Normalize
public import LeanQbe.T.Wasm.Pipeline
public import LeanQbe.T.Wasm.OrderAcyclic
public import LeanQbe.T.Wasm.Safety

/-!
# Kernel-Checked WebAssembly Binary Decoder Provenance (`LeanQbe.T.Wasm.BinaryProv`)

Reusable `<= std3` kernel-checked provenance kit tying raw `.wasm` `ByteArray` bytes directly to
validated core `WModule`s and lowered QBE `Module`s via `decodeWasmBytes`, `decodeAndLowerWasm`,
`decodeNormalizeWasm`, and `decodeNormalizeAndLowerWasm`:
1. **High-Level Provenance Witnesses (`WasmCoreBinaryProv`, `WasmBinaryGuestProv`):**
   Package decode + validation proofs to derive `Env.semScc`, `ModuleOk`, and order acyclicity.
2. **Linear-Time `O(n)` `List UInt8` Stream Decoders (`decodeFuncBodyL`, `decodeExportSectionL`):**
   Proved sound against `Decode.lean`'s `Reader` decoder for fast kernel-checked sharded decoding.
3. **Core-to-Normalizer Bridge (`binaryProv_of_sections5`):**
   Lifts 5-section core `.wasm` proofs to both `decodeAndLowerWasm` and `decodeNormalizeWasm`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Wasm

open LeanQbe.T

private theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {y : β}
    (h : x.bind f = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with | error _ => cases h | ok a => exact ⟨a, rfl, h⟩

private theorem except_map_ok {ε α β : Type} {f : α → β} {x : Except ε α} {y : β}
    (h : f <$> x = .ok y) : ∃ a, x = .ok a ∧ f a = y := by
  cases x with | error _ => cases h | ok a => exact ⟨a, rfl, Except.ok.inj h⟩

private theorem ite_err_ok {ε α : Type} {c : Prop} [Decidable c] {e : ε} {x : Except ε α}
    {y : α} (h : (if c then Except.error e else x) = .ok y) : ¬c ∧ x = .ok y := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; cases h
  · rw [ite_eq_right hc] at h; exact ⟨hc, h⟩

private theorem ite_ok_err {ε α : Type} {c : Prop} [Decidable c] {e : ε} {x : Except ε α}
    {y : α} (h : (if c then x else Except.error e) = .ok y) : c ∧ x = .ok y := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; exact ⟨hc, h⟩
  · rw [ite_eq_right hc] at h; cases h

private theorem beq_if_branch {α β : Type} [BEq α] [LawfulBEq α] {b c : α} {t e y : β}
    (h : (if (b == c) = true then t else e) = y) : (b = c ∧ t = y) ∨ (b ≠ c ∧ e = y) := by
  by_cases hbc : b = c
  · rw [hbc, beq_self_eq_true, ite_eq_left rfl] at h; exact .inl ⟨hbc, h⟩
  · rw [beq_false_of_ne hbc, ite_eq_right Bool.false_ne_true] at h; exact .inr ⟨hbc, h⟩

private def allU8Tree (f : UInt8 → Bool) : Nat → Nat → Bool
  | 0, base => f (UInt8.ofNat base)
  | d + 1, base => allU8Tree f d base && allU8Tree f d (base + 2 ^ d)

private theorem allU8Tree_sound (f : UInt8 → Bool) :
    ∀ d base k, base ≤ k → k < base + 2 ^ d → allU8Tree f d base = true →
      f (UInt8.ofNat k) = true
  | 0, base, k, hlo, hhi, hall => by have hk : k = base := by omega
                                     subst hk; exact hall
  | d + 1, base, k, hlo, hhi, hall => by
    dsimp only [allU8Tree] at hall; obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hall
    by_cases hlt : k < base + 2 ^ d
    · exact allU8Tree_sound f d base k hlo hlt h1
    · exact allU8Tree_sound f d (base + 2 ^ d) k (by omega) (by rw [Nat.pow_succ] at hhi; omega) h2

private def isHandledOp (b : UInt8) : Bool :=
  (decodePureOp? b).isSome || (decodeLoadOp? b).isSome || (decodeStoreOp? b).isSome ||
  b == 0x02 || b == 0x03 || b == 0x04 || b == 0x0C || b == 0x0D || b == 0x0E || b == 0x10 ||
  b == 0x20 || b == 0x21 || b == 0x22 || b == 0x23 || b == 0x3F || b == 0x40 || b == 0x41 ||
  b == 0x42 || b == 0xFC

private theorem isHandledOp_false {b : UInt8}
    (hp : decodePureOp? b = none) (hl : decodeLoadOp? b = none) (hs : decodeStoreOp? b = none)
    (h02 : b ≠ 0x02) (h03 : b ≠ 0x03) (h04 : b ≠ 0x04) (h0c : b ≠ 0x0C) (h0d : b ≠ 0x0D)
    (h0e : b ≠ 0x0E) (h10 : b ≠ 0x10) (h20 : b ≠ 0x20) (h21 : b ≠ 0x21) (h22 : b ≠ 0x22)
    (h23 : b ≠ 0x23) (h3f : b ≠ 0x3F) (h40 : b ≠ 0x40) (h41 : b ≠ 0x41) (h42 : b ≠ 0x42)
    (hfc : b ≠ 0xFC) : isHandledOp b = false := by
  dsimp only [isHandledOp]
  rw [hp, hl, hs, beq_false_of_ne h02, beq_false_of_ne h03, beq_false_of_ne h04,
    beq_false_of_ne h0c, beq_false_of_ne h0d, beq_false_of_ne h0e, beq_false_of_ne h10,
    beq_false_of_ne h20, beq_false_of_ne h21, beq_false_of_ne h22, beq_false_of_ne h23,
    beq_false_of_ne h3f, beq_false_of_ne h40, beq_false_of_ne h41, beq_false_of_ne h42,
    beq_false_of_ne hfc]; rfl

private theorem other_op_err {α : Type} {P : Prop} (f : UInt8 → Except String α) {b : UInt8}
    {y : α} (hall : allU8Tree (fun x => isHandledOp x || !(f x).isOk) 8 0 = true)
    (hnot : isHandledOp b = false) (h : f b = .ok y) : P := by
  have hb := allU8Tree_sound _ 8 0 b.toNat (Nat.zero_le _) (by simpa using b.toNat_lt) hall
  rw [UInt8.ofNat_toNat] at hb; rw [hnot, h] at hb; cases hb

private theorem emp_cap {α : Type} (n : Nat) : Array.emptyWithCapacity (α := α) n = #[] := by
  apply Array.ext'; simp

local macro "case_op " h:ident " : " x:ident " = " c:term " => " t:tacticSeq : tactic =>
  `(tactic| (by_cases $h : $x = $c; · subst $h; ($t)))

/-! ## 1. Reusable High-Level Binary Provenance Witnesses -/

/-- Kernel-checked `.wasm` binary provenance witness for a core `WModule` via `decodeWasmBytes`. -/
public structure WasmCoreBinaryProv (bs : ByteArray) (wm : WModule) : Prop where
  decode_ok : decodeWasmBytes bs = .ok wm
  valid_ok : validateModule wm = true
public theorem WasmCoreBinaryProv.auxBytes_zero {bs : ByteArray} {wm : WModule}
    (h : WasmCoreBinaryProv bs wm) : wm.auxBytes = 0 := decodeWasmBytes_auxBytes h.decode_ok
public theorem WasmCoreBinaryProv.decodeAndLower_ok {bs : ByteArray} {wm : WModule}
    (h : WasmCoreBinaryProv bs wm) : decodeAndLowerWasm bs = .ok (wm, lowerModule wm) := by
  dsimp only [decodeAndLowerWasm, Bind.bind, Except.bind]
  rw [h.decode_ok]; dsimp only [Except.bind]; rw [h.valid_ok]; rfl
public theorem WasmCoreBinaryProv.semScc {bs : ByteArray} {wm : WModule}
    (h : WasmCoreBinaryProv bs wm) (Γext : Env) :
    ∀ i, Env.le (Env.restrict (WasmSandboxEnv wm i) ((lowerModule wm).fns.map Fn.sig))
      (Env.semScc (lowerModule wm) Γext) := decodeAndLowerWasm_semScc h.decodeAndLower_ok Γext
public theorem WasmCoreBinaryProv.moduleOk {bs : ByteArray} {wm : WModule}
    (h : WasmCoreBinaryProv bs wm) (hacyc : (lowerModule wm).checkAcyclic = true) :
    ModuleOk (WasmSandboxEnvAny wm) (lowerModule wm) :=
  lowerModule_moduleOk h.valid_ok h.auxBytes_zero hacyc

/-- Kernel-checked `.wasm` binary provenance witness via `decodeNormalizeAndLowerWasm` (supports
both `isolatedState = false` / `auxBytes = 0` and `isolatedState = true` / arbitrary `auxBytes`). -/
public structure WasmBinaryGuestProv (cfg : WNormConfig) (bs : ByteArray) (wm : WModule) :
    Prop where
  decodeNorm_ok : decodeNormalizeWasm cfg bs = .ok wm
  valid_ok : validateModule wm = true
public theorem WasmBinaryGuestProv.decodeNormalizeAndLower_ok {cfg : WNormConfig} {bs : ByteArray}
    {wm : WModule} (h : WasmBinaryGuestProv cfg bs wm) :
    decodeNormalizeAndLowerWasm cfg bs = .ok (wm, lowerModule wm) := by
  dsimp only [decodeNormalizeAndLowerWasm, Bind.bind, Except.bind]
  rw [h.decodeNorm_ok]; dsimp only [Except.bind]; rw [h.valid_ok]; rfl
public theorem WasmBinaryGuestProv.auxBytes_of_false {cfg : WNormConfig} {bs : ByteArray}
    {wm : WModule} (h : WasmBinaryGuestProv cfg bs wm) (hiso : cfg.isolatedState = false) :
    wm.auxBytes = 0 := decodeNormalizeWasm_auxBytes_of_false hiso h.decodeNorm_ok
public theorem WasmBinaryGuestProv.state_semScc {cfg : WNormConfig} {bs : ByteArray} {wm : WModule}
    (h : WasmBinaryGuestProv cfg bs wm) (Γext : Env) :
    ∀ i, Env.le (Env.restrict (WasmSandboxStateEnv wm i) ((lowerModule wm).fns.map Fn.sig))
      (Env.semScc (lowerModule wm) Γext) :=
  decodeNormalizeAndLowerWasm_state_semScc h.decodeNormalizeAndLower_ok Γext
public theorem WasmBinaryGuestProv.semScc {cfg : WNormConfig} {bs : ByteArray} {wm : WModule}
    (h : WasmBinaryGuestProv cfg bs wm) (haux : wm.auxBytes = 0) (Γext : Env) :
    ∀ i, Env.le (Env.restrict (WasmSandboxEnv wm i) ((lowerModule wm).fns.map Fn.sig))
      (Env.semScc (lowerModule wm) Γext) :=
  decodeNormalizeAndLowerWasm_semScc h.decodeNormalizeAndLower_ok haux Γext
public theorem WasmBinaryGuestProv.semScc_false {cfg : WNormConfig} {bs : ByteArray} {wm : WModule}
    (h : WasmBinaryGuestProv cfg bs wm) (hiso : cfg.isolatedState = false) (Γext : Env) :
    ∀ i, Env.le (Env.restrict (WasmSandboxEnv wm i) ((lowerModule wm).fns.map Fn.sig))
      (Env.semScc (lowerModule wm) Γext) :=
  decodeNormalizeAndLowerWasm_semScc_false hiso h.decodeNormalizeAndLower_ok Γext
public theorem WasmBinaryGuestProv.moduleOk {cfg : WNormConfig} {bs : ByteArray} {wm : WModule}
    (h : WasmBinaryGuestProv cfg bs wm) (haux : wm.auxBytes = 0)
    (hacyc : (lowerModule wm).checkAcyclic = true) :
    ModuleOk (WasmSandboxEnvAny wm) (lowerModule wm) :=
  lowerModule_moduleOk h.valid_ok haux hacyc
public theorem WasmBinaryGuestProv.state_moduleOk {cfg : WNormConfig} {bs : ByteArray}
    {wm : WModule} (h : WasmBinaryGuestProv cfg bs wm)
    (hacyc : (lowerModule wm).checkAcyclic = true) :
    ModuleOk (WasmSandboxStateEnvAny wm) (lowerModule wm) :=
  lowerModule_state_moduleOk h.valid_ok hacyc
public theorem WasmBinaryGuestProv.order_checkAcyclic {cfg : WNormConfig} {bs : ByteArray}
    {wm : WModule} (h : WasmBinaryGuestProv cfg bs wm) {order : List Nat} (hnd : order.Nodup)
    (hord : wasmOrderAcyclic wm order = true) :
    ({ fns := (order.filterMap (fun i => wm.funcs[i]?)).map (lowerFn wm),
       externs := [], exits := [] } : Module).checkAcyclic = true :=
  lowerModule_order_checkAcyclic h.valid_ok hnd hord

/-! ## 2. Compact 64-Bit Little-Endian Word Unpacking -/

/-- Unpack `k` low bytes (little-endian) from a `Nat` word. -/
@[expose] public def unpackWord : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, w => UInt8.ofNat (w &&& 0xFF) :: unpackWord k (w >>> 8)

@[simp, scoped grind hom, scoped grind =]
public theorem unpackWord_length (k w : Nat) : (unpackWord k w).length = k := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih => dsimp only [unpackWord]; rw [List.length_cons, ih]

/-- Unpack `n` bytes from a list of 64-bit little-endian packed `Nat` words. -/
@[expose] public def unpackWords : Nat → List Nat → List UInt8
  | _, [] => []
  | n, w :: ws => if n ≤ 8 then unpackWord n w else unpackWord 8 w ++ unpackWords (n - 8) ws

@[scoped grind =]
public theorem unpackWords_length : ∀ (n : Nat) (ws : List Nat),
    n ≤ 8 * ws.length → (unpackWords n ws).length = n
  | n, [], h => by have hn : n = 0 := by simp at h; omega
                   subst hn; rfl
  | n, w :: ws, h => by
    dsimp only [unpackWords]; by_cases hle : n ≤ 8
    · rw [ite_eq_left hle]; exact unpackWord_length n w
    · rw [ite_eq_right hle, List.length_append, unpackWord_length]
      have := unpackWords_length (n - 8) ws (by simp [List.length_cons] at h; omega); omega

/-! ## 3. `Reader` Cursor Projection & Slice Lemmas -/

/-- Remaining unread bytes of a `Reader` as a `List UInt8`. -/
@[expose] public def Reader.toList (r : Reader) : List UInt8 := r.bytes.data.toList.drop r.pos

@[simp, scoped grind hom, scoped grind =]
public theorem Reader.remaining_eq_toList_length (r : Reader) : r.remaining = r.toList.length := by
  dsimp only [Reader.remaining, Reader.toList, ByteArray.size]
  rw [Array.size_eq_length_toList, List.length_drop]

@[simp, scoped grind =]
public theorem Reader.toList_of_zero (xs : List UInt8) :
    (Reader.mk ⟨xs.toArray⟩ 0).toList = xs := by dsimp only [Reader.toList]; exact List.drop_zero

public theorem Reader.readU8_of_toList {r : Reader} {b : UInt8} {rest : List UInt8}
    (h : r.toList = b :: rest) :
    r.readU8 = .ok (b, { r with pos := r.pos + 1 }) ∧
      ({ r with pos := r.pos + 1 } : Reader).toList = rest ∧ r.pos + 1 ≤ r.bytes.size := by
  rcases r with ⟨⟨arr⟩, pos⟩
  have hdrop : arr.toList.drop pos = b :: rest := h
  have hltL : pos < arr.toList.length := by
    have hpos : 0 < (arr.toList.drop pos).length := by rw [hdrop]; simp
    rw [List.length_drop] at hpos; omega
  have hltA : pos < arr.size := by rw [Array.size_eq_length_toList]; exact hltL
  have hstep := List.drop_eq_getElem_cons (l := arr.toList) (i := pos) hltL
  rw [hdrop] at hstep
  have hgetBang : (⟨arr⟩ : ByteArray).get! pos = b := by
    dsimp only [ByteArray.get!]; rw [getElem!_pos arr pos hltA]
    exact (Array.getElem_toList (h := hltL)).symm.trans (List.cons.inj hstep).1.symm
  exact ⟨by dsimp only [Reader.readU8, ByteArray.size]; rw [ite_eq_left hltA, hgetBang],
    (List.cons.inj hstep).2.symm, by dsimp only [ByteArray.size]; omega⟩

private theorem byteArray_extract_toList (ba : ByteArray) (b e : Nat) :
    (ba.extract b e).data.toList = (ba.data.toList.drop b).take (e - b) := by
  rw [ByteArray.data_extract, Array.toList_extract]

public theorem Reader.readBytes_of_toList {r : Reader} {xs rest : List UInt8}
    (hpos : r.pos ≤ r.bytes.size) (h : r.toList = xs ++ rest) :
    r.readBytes xs.length = .ok (⟨xs.toArray⟩, { r with pos := r.pos + xs.length }) ∧
      ({ r with pos := r.pos + xs.length } : Reader).toList = rest ∧
      r.pos + xs.length ≤ r.bytes.size := by
  rcases r with ⟨ba, pos⟩; dsimp only at hpos ⊢
  have hdrop : ba.data.toList.drop pos = xs ++ rest := h
  have hszEq : ba.size = ba.data.toList.length := by
    rw [ByteArray.size, Array.size_eq_length_toList]
  have hle : pos + xs.length ≤ ba.size := by
    have h1 : xs.length ≤ (ba.data.toList.drop pos).length := by
      rw [hdrop, List.length_append]; omega
    rw [List.length_drop] at h1; omega
  have hext : ba.extract pos (pos + xs.length) = ⟨xs.toArray⟩ := by
    cases hba : ba.extract pos (pos + xs.length) with
    | mk arr =>
      congr 1; apply Array.ext'
      rw [show arr.toList = (ba.extract pos (pos + xs.length)).data.toList by rw [hba],
        byteArray_extract_toList, Nat.add_sub_cancel_left, hdrop, List.take_left]
  exact ⟨by dsimp only [Reader.readBytes]; rw [ite_eq_left hle, hext],
    by dsimp only [Reader.toList]; rw [← List.drop_drop, hdrop, List.drop_left], hle⟩

public theorem Reader.ensureEmpty_of_toList {r : Reader} (what : String) (h : r.toList = []) :
    r.ensureEmpty what = .ok () := by
  dsimp only [Reader.ensureEmpty]; rw [Reader.remaining_eq_toList_length, h]; rfl

public theorem Reader.expectZero_of_toList {r : Reader} (what : String) {rest : List UInt8}
    (h : r.toList = 0 :: rest) :
    r.expectZero what = .ok { r with pos := r.pos + 1 } ∧
      ({ r with pos := r.pos + 1 } : Reader).toList = rest ∧ r.pos + 1 ≤ r.bytes.size := by
  obtain ⟨hr, htl, hle⟩ := Reader.readU8_of_toList h
  exact ⟨by dsimp only [Reader.expectZero, Bind.bind, Except.bind]; rw [hr]; rfl, htl, hle⟩

/-! ## 4. Linear-Time `O(n)` `List UInt8` Stream Decoders & Equivalence Proofs -/

/-- `O(1)`-per-byte unsigned LEB128 decoder on `List UInt8`. -/
@[expose] public def decodeULebL :
    Nat → Nat → Nat → Nat → List UInt8 → Except String (Nat × List UInt8)
  | 0, _, _, _, _ | _ + 1, _, _, _, [] => .error "uleb"
  | rem + 1, lastMask, res, shift, b :: rest =>
    let res' := res ||| ((b.toNat &&& 0x7F) <<< shift)
    if rem == 0 then
      if (b.toNat &&& lastMask) != 0 then .error "uleb overlong"
      else if (b.toNat &&& 0x80) != 0 then .error "uleb exceeds" else .ok (res', rest)
    else if (b.toNat &&& 0x80) == 0 then .ok (res', rest)
    else decodeULebL rem lastMask res' (shift + 7) rest

/-- `O(1)`-per-byte unsigned 32-bit LEB128 decoder on `List UInt8`. -/
@[expose] public def decodeU32L (xs : List UInt8) : Except String (UInt32 × List UInt8) :=
  Prod.map UInt32.ofNat id <$> decodeULebL 5 0x70 0 0 xs

/-- `O(1)`-per-byte unsigned 32-bit LEB128 `Nat` decoder on `List UInt8`. -/
@[expose] public def decodeU32NatL (xs : List UInt8) : Except String (Nat × List UInt8) :=
  Prod.map UInt32.toNat id <$> decodeU32L xs

/-- `O(1)`-per-byte signed LEB128 decoder on `List UInt8`. -/
@[expose] public def decodeSLebL :
    Nat → Nat → Nat → Nat → Nat → List UInt8 → Except String (Int × List UInt8)
  | 0, _, _, _, _, _ | _ + 1, _, _, _, _, [] => .error "sleb"
  | rem + 1, signMask, padMask, res, shift, b :: rest =>
    let res' := res ||| ((b.toNat &&& 0x7F) <<< shift)
    if (b.toNat &&& 0x80) == 0 then
      let val : Int :=
        if (b.toNat &&& 0x40) != 0 then (res' : Int) - ((1 : Int) <<< (shift + 7)) else res'
      if rem == 0 then
        let signBit := (b.toNat &&& signMask) != 0; let padBits := b.toNat &&& padMask
        if signBit && padBits != padMask then .error "sleb sign pad"
        else if !signBit && padBits != 0 then .error "sleb zero pad" else .ok (val, rest)
      else .ok (val, rest)
    else decodeSLebL rem signMask padMask res' (shift + 7) rest

@[expose] public def decodeS32L (xs : List UInt8) : Except String (BitVec 32 × List UInt8) :=
  Prod.map (BitVec.ofInt 32) id <$> decodeSLebL 5 0x08 0x70 0 0 xs

@[expose] public def decodeS64L (xs : List UInt8) : Except String (BitVec 64 × List UInt8) :=
  Prod.map (BitVec.ofInt 64) id <$> decodeSLebL 10 0x01 0x7E 0 0 xs

@[expose] public def decodeS33L (xs : List UInt8) : Except String (Int × List UInt8) :=
  decodeSLebL 5 0x10 0x60 0 0 xs

@[expose] public def decodeValTyL : List UInt8 → Except String (WValTy × List UInt8)
  | b :: rest => if b == 0x7F then .ok (.i32, rest) else if b == 0x7E then .ok (.i64, rest)
                 else .error "valty"
  | [] => .error "valty"

@[expose] public def decodeBlockTyL (xs : List UInt8) : Except String (WBlockTy × List UInt8) := do
  let (v, xs1) ← decodeS33L xs
  if v == -64 then .ok (.empty, xs1) else if v == -1 then .ok (.val .i32, xs1)
  else if v == -2 then .ok (.val .i64, xs1) else if v ≥ 0 then .ok (.func v.toNat, xs1)
  else .error "blockty"

@[expose] public def decodeMemArgL (xs : List UInt8) : Except String (WMemArg × List UInt8) := do
  let (align, xs1) ← decodeU32L xs; let (offset, xs2) ← decodeU32L xs1
  .ok (⟨offset, align.toNat⟩, xs2)

@[expose] public def decodeListL {α : Type} (fuel cnt : Nat)
    (dec : List UInt8 → Except String (α × List UInt8)) (xs : List UInt8) :
    Except String (List α × List UInt8) :=
  match cnt with
  | 0 => .ok ([], xs)
  | n + 1 =>
    if fuel == 0 then .error "decodeListL: fuel"
    else do let (x, xs1) ← dec xs; let (tl, xs2) ← decodeListL (fuel - 1) n dec xs1
            .ok (x :: tl, xs2)

mutual
@[expose] public def decodeInstrSeqL (fuel : Nat) (stopOnElse : Bool) (xs : List UInt8) :
    Except String (List WInstr × Bool × List UInt8) :=
  match fuel, xs with
  | 0, _ => .error "decodeInstrSeqL: fuel"
  | _ + 1, [] => .error "decodeInstrSeqL: eof"
  | fuel + 1, opByte :: xs1 =>
    if opByte == 0x0B then .ok ([], false, xs1)
    else if opByte == 0x05 then if stopOnElse then .ok ([], true, xs1) else .error "unexpected else"
    else do
      let (instr, xs2) ← decodeOneInstrL fuel opByte xs1
      let (rest, endedElse, xs3) ← decodeInstrSeqL fuel stopOnElse xs2
      .ok (instr :: rest, endedElse, xs3)

@[expose] public def decodeOneInstrL (fuel : Nat) (opByte : UInt8) (xs : List UInt8) :
    Except String (WInstr × List UInt8) :=
  match fuel with
  | 0 => .error "decodeOneInstrL: fuel"
  | fuel + 1 =>
    match decodePureOp? opByte with
    | some instr => .ok (instr, xs)
    | none =>
      match decodeLoadOp? opByte with
      | some (ty, w, sg) => (decodeMemArgL xs).map fun p => (.load ty w sg p.1, p.2)
      | none =>
        match decodeStoreOp? opByte with
        | some (ty, w) => (decodeMemArgL xs).map fun p => (.store ty w p.1, p.2)
        | none =>
          if opByte == 0x20 then (decodeU32NatL xs).map fun p => (.local_get p.1, p.2)
          else if opByte == 0x21 then (decodeU32NatL xs).map fun p => (.local_set p.1, p.2)
          else if opByte == 0x22 then (decodeU32NatL xs).map fun p => (.local_tee p.1, p.2)
          else if opByte == 0x41 then (decodeS32L xs).map fun p => (.i32_const p.1, p.2)
          else if opByte == 0x42 then (decodeS64L xs).map fun p => (.i64_const p.1, p.2)
          else if opByte == 0x0C then (decodeU32NatL xs).map fun p => (.br p.1, p.2)
          else if opByte == 0x0D then (decodeU32NatL xs).map fun p => (.br_if p.1, p.2)
          else if opByte == 0x10 then (decodeU32NatL xs).map fun p => (.call p.1, p.2)
          else if opByte == 0x02 then do
            let (bt, xs1) ← decodeBlockTyL xs; let (body, ee, xs2) ← decodeInstrSeqL fuel false xs1
            if ee then .error "block else" else .ok (.block bt body, xs2)
          else if opByte == 0x03 then do
            let (bt, xs1) ← decodeBlockTyL xs; let (body, ee, xs2) ← decodeInstrSeqL fuel false xs1
            if ee then .error "block else" else .ok (.loop bt body, xs2)
          else if opByte == 0x04 then do
            let (bt, xs1) ← decodeBlockTyL xs; let (tb, ee, xs2) ← decodeInstrSeqL fuel true xs1
            if ee then
              let (eb, ee2, xs3) ← decodeInstrSeqL fuel false xs2
              if ee2 then .error "nested else" else .ok (.if_ bt tb eb, xs3)
            else .ok (.if_ bt tb [], xs2)
          else if opByte == 0x0E then do
            let (cnt, xs1) ← decodeU32L xs
            let (ts, xs2) ← decodeListL (xs1.length + 1) cnt.toNat decodeU32NatL xs1
            let (defT, xs3) ← decodeU32NatL xs2; .ok (.br_table ts defT, xs3)
          else if opByte == 0x23 then (decodeU32NatL xs).map fun p => (.global_get p.1, p.2)
          else if opByte == 0x3F then match xs with
            | b :: xs1 => if b == 0 then .ok (.memory_size, xs1) else .error "memory.size"
            | _ => .error "memory.size"
          else if opByte == 0x40 then match xs with
            | b :: xs1 => if b == 0 then .ok (.memory_grow, xs1) else .error "memory.grow"
            | _ => .error "memory.grow"
          else if opByte == 0xFC then do
            let (subOp, xs1) ← decodeU32L xs
            if subOp.toNat == 0x0A then match xs1 with
              | b1 :: b2 :: xs3 =>
                if b1 == 0 && b2 == 0 then .ok (.memory_copy, xs3) else .error "memory.copy"
              | _ => .error "memory.copy"
            else if subOp.toNat == 0x0B then match xs1 with
              | b1 :: xs2 => if b1 == 0 then .ok (.memory_fill, xs2) else .error "memory.fill"
              | _ => .error "memory.fill"
            else .error "0xFC"
          else .error "opcode"
end

@[expose] public def decodeLocalDeclsL :
    Nat → Nat → List UInt8 → List WValTy → Except String (List WValTy × List UInt8)
  | 0, _, xs, locs => .ok (locs, xs)
  | rem + 1, totalLocals, xs, locs => do
    let (locCnt, xs1) ← decodeU32L xs; let (locTy, xs2) ← decodeValTyL xs1
    if totalLocals + locCnt.toNat > 65536 then .error "locals cap"
    decodeLocalDeclsL rem (totalLocals + locCnt.toNat) xs2
      (locs ++ List.replicate locCnt.toNat locTy)

/-- `O(n)` single-function body decoder on `List UInt8` (exact twin of `decodeFuncBody`). -/
@[expose] public def decodeFuncBodyL (bodyLen : Nat) (xs : List UInt8) :
    Except String (List WValTy × List WInstr) := do
  let (localDeclsCount, xs1) ← decodeU32L xs
  if localDeclsCount.toNat > 65536 then .error "local decls cap"
  let (locals, xs2) ← decodeLocalDeclsL localDeclsCount.toNat 0 xs1 []
  let (body, endedElse, xs3) ← decodeInstrSeqL (bodyLen + 1) false xs2
  if endedElse then .error "unexpected else"
  if !xs3.isEmpty then .error "trailing bytes" else .ok (locals, body)

/-- `O(n)` export-section decoder on `List UInt8` (exact twin of `decodeExportSectionChecked`). -/
@[expose] public def decodeExportEntriesL (numFuncs numTables numMems numGlobals : Nat) :
    Nat → List UInt8 → StrSet → List (Nat × String) →
    Except String (List (Nat × String) × List UInt8)
  | 0, xs, _, rev => .ok (rev.reverse, xs)
  | rem + 1, xs, seen, rev => do
    let (nameLen, xs1) ← decodeU32L xs
    if xs1.length < nameLen.toNat then .error "export eof"
    let some nameStr := String.fromUTF8? ⟨(xs1.take nameLen.toNat).toArray⟩ | .error "utf8"
    if seen.contains nameStr then .error "dup export"
    match xs1.drop nameLen.toNat with
    | [] => .error "export kind eof"
    | kind :: xs3 =>
      if kind > 0x03 then .error "export kind"
      let (itemIdx, xs4) ← decodeU32L xs3; let idx := itemIdx.toNat
      let rev' ←
        if kind == 0x00 then
          if idx ≥ numFuncs then .error "fn idx" else pure ((idx, nameStr) :: rev)
        else if kind == 0x01 then if idx ≥ numTables then .error "tbl idx" else pure rev
        else if kind == 0x02 then if idx ≥ numMems then .error "mem idx" else pure rev
        else if kind == 0x03 then if idx ≥ numGlobals then .error "glob idx" else pure rev
        else pure rev
      decodeExportEntriesL numFuncs numTables numMems numGlobals rem xs4 (seen.insert nameStr) rev'

@[expose] public def decodeExportSectionL (numFuncs numTables numMems numGlobals : Nat)
    (xs : List UInt8) : Except String (List (Nat × String)) := do
  let (count, xs1) ← decodeU32L xs
  let (exps, xs2) ←
    decodeExportEntriesL numFuncs numTables numMems numGlobals count.toNat xs1 .empty []
  if !xs2.isEmpty then .error "trailing export" else .ok exps

/-! ### Simulation Theorems: `List UInt8` Stream Decoders -> `Reader` Decoders -/

public theorem decodeULebAux_of_list (maxBytes lastMask : Nat) (label : String) :
    ∀ (rem res shift : Nat) (r : Reader) (xs : List UInt8) (v : Nat) (rest : List UInt8),
      r.toList = xs → decodeULebL rem lastMask res shift xs = .ok (v, rest) →
      ∃ r', decodeULebAux maxBytes lastMask label rem res shift r = .ok (v, r') ∧
        r'.toList = rest ∧ r'.bytes = r.bytes ∧ r'.pos ≤ r.bytes.size
  | 0, _, _, _, _, _, _, _, h | _ + 1, _, _, _, [], _, _, _, h => by cases h
  | rem + 1, res, shift, r, b :: tail, v, rest, hr, h => by
    obtain ⟨hread, htail, hle⟩ := Reader.readU8_of_toList hr
    dsimp only [decodeULebL] at h
    dsimp only [decodeULebAux, Bind.bind, Except.bind]; rw [hread]; dsimp only [Except.bind]
    by_cases hrem0 : (rem == 0) = true
    · rw [ite_eq_left hrem0] at h ⊢
      obtain ⟨hmask, h⟩ := ite_err_ok h; obtain ⟨hcont, h⟩ := ite_err_ok h
      rw [ite_eq_right hmask, ite_eq_right hcont]
      rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩; exact ⟨_, rfl, htail, rfl, hle⟩
    · rw [ite_eq_right hrem0] at h ⊢; by_cases hdone : ((b.toNat &&& 0x80) == 0) = true
      · rw [ite_eq_left hdone] at h ⊢
        rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩; exact ⟨_, rfl, htail, rfl, hle⟩
      · rw [ite_eq_right hdone] at h ⊢
        exact decodeULebAux_of_list maxBytes lastMask label rem _ (shift + 7) _ tail v rest htail h

public theorem decodeU32_of_list {r : Reader} {xs rest : List UInt8} {v : UInt32}
    (hr : r.toList = xs) (h : decodeU32L xs = .ok (v, rest)) :
    ∃ r', decodeU32 r = .ok (v, r') ∧ r'.toList = rest ∧ r'.bytes = r.bytes ∧
      r'.pos ≤ r.bytes.size := by
  obtain ⟨⟨n, tl⟩, hu, hEq⟩ := except_map_ok h; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
  obtain ⟨r', hr', htl', hb', hle'⟩ := decodeULebAux_of_list 5 0x70 "u32" 5 0 0 r xs n tl hr hu
  exact ⟨r', by dsimp only [decodeU32, decodeULeb, Functor.map, Except.map]; rw [hr']; rfl,
    htl', hb', hle'⟩

private theorem decodeULebL_append (suf : List UInt8) :
    ∀ (rem lastMask res shift : Nat) (a : List UInt8) (n : Nat) (tl : List UInt8),
      decodeULebL rem lastMask res shift a = .ok (n, tl) →
      decodeULebL rem lastMask res shift (a ++ suf) = .ok (n, tl ++ suf)
  | 0, _, _, _, _, _, _, h0 | _ + 1, _, _, _, [], _, _, h0 => by cases h0
  | rem + 1, lastMask, res, shift, b :: bs, n, tl, h0 => by
    dsimp only [List.cons_append, decodeULebL] at h0 ⊢
    by_cases hr0 : (rem == 0) = true
    · rw [ite_eq_left hr0] at h0 ⊢
      obtain ⟨h1, h0⟩ := ite_err_ok h0; obtain ⟨h2, h0⟩ := ite_err_ok h0
      rw [ite_eq_right h1, ite_eq_right h2]
      rcases Prod.mk.inj (Except.ok.inj h0) with ⟨rfl, rfl⟩; rfl
    · rw [ite_eq_right hr0] at h0 ⊢; by_cases h1 : ((b.toNat &&& 0x80) == 0) = true
      · rw [ite_eq_left h1] at h0 ⊢
        rcases Prod.mk.inj (Except.ok.inj h0) with ⟨rfl, rfl⟩; rfl
      · rw [ite_eq_right h1] at h0 ⊢; exact decodeULebL_append suf rem lastMask _ _ bs n tl h0

public theorem decodeU32L_append {xs suf rest : List UInt8} {v : UInt32}
    (h : decodeU32L xs = .ok (v, rest)) : decodeU32L (xs ++ suf) = .ok (v, rest ++ suf) := by
  obtain ⟨⟨n, tl⟩, hu, hEq⟩ := except_map_ok h; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
  dsimp only [decodeU32L]; rw [decodeULebL_append suf 5 0x70 0 0 xs n tl hu]; rfl

public theorem decodeU32Nat_of_list {r : Reader} {xs rest : List UInt8} {v : Nat}
    (hr : r.toList = xs) (h : decodeU32NatL xs = .ok (v, rest)) :
    ∃ r', decodeU32Nat r = .ok (v, r') ∧ r'.toList = rest := by
  obtain ⟨⟨u, tl⟩, hu, hEq⟩ := except_map_ok h; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
  obtain ⟨r', hr', htl', _, _⟩ := decodeU32_of_list hr hu
  exact ⟨r', by dsimp only [decodeU32Nat, Functor.map, Except.map]; rw [hr']; rfl, htl'⟩

public theorem decodeSLebAux_of_list (signMask padMask : Nat) (label : String) :
    ∀ (rem res shift : Nat) (r : Reader) (xs : List UInt8) (v : Int) (rest : List UInt8),
      r.toList = xs → decodeSLebL rem signMask padMask res shift xs = .ok (v, rest) →
      ∃ r', decodeSLebAux signMask padMask label rem res shift r = .ok (v, r') ∧ r'.toList = rest
  | 0, _, _, _, _, _, _, _, h | _ + 1, _, _, _, [], _, _, _, h => by cases h
  | rem + 1, res, shift, r, b :: tail, v, rest, hr, h => by
    obtain ⟨hread, htail, _⟩ := Reader.readU8_of_toList hr
    dsimp only [decodeSLebL] at h
    dsimp only [decodeSLebAux, Bind.bind, Except.bind]; rw [hread]; dsimp only [Except.bind]
    by_cases hdone : ((b.toNat &&& 0x80) == 0) = true
    · rw [ite_eq_left hdone] at h ⊢; by_cases hrem0 : (rem == 0) = true
      · rw [ite_eq_left hrem0] at h ⊢
        obtain ⟨h1, h⟩ := ite_err_ok h; obtain ⟨h2, h⟩ := ite_err_ok h
        rw [ite_eq_right h1, ite_eq_right h2]
        rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩; exact ⟨_, rfl, htail⟩
      · rw [ite_eq_right hrem0] at h ⊢
        rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩; exact ⟨_, rfl, htail⟩
    · rw [ite_eq_right hdone] at h ⊢
      exact decodeSLebAux_of_list signMask padMask label rem _ (shift + 7) _ tail v rest htail h

public theorem decodeS32_of_list {r : Reader} {xs rest : List UInt8} {v : BitVec 32}
    (hr : r.toList = xs) (h : decodeS32L xs = .ok (v, rest)) :
    ∃ r', decodeS32 r = .ok (v, r') ∧ r'.toList = rest := by
  obtain ⟨⟨n, tl⟩, hs, hEq⟩ := except_map_ok h; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
  obtain ⟨r', hr', htl'⟩ := decodeSLebAux_of_list 0x08 0x70 "s32" 5 0 0 r xs n tl hr hs
  exact ⟨r', by dsimp only [decodeS32, decodeSLeb, Functor.map, Except.map]; rw [hr']; rfl, htl'⟩

public theorem decodeS64_of_list {r : Reader} {xs rest : List UInt8} {v : BitVec 64}
    (hr : r.toList = xs) (h : decodeS64L xs = .ok (v, rest)) :
    ∃ r', decodeS64 r = .ok (v, r') ∧ r'.toList = rest := by
  obtain ⟨⟨n, tl⟩, hs, hEq⟩ := except_map_ok h; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
  obtain ⟨r', hr', htl'⟩ := decodeSLebAux_of_list 0x01 0x7E "s64" 10 0 0 r xs n tl hr hs
  exact ⟨r', by dsimp only [decodeS64, decodeSLeb, Functor.map, Except.map]; rw [hr']; rfl, htl'⟩

public theorem decodeS33_of_list {r : Reader} {xs rest : List UInt8} {v : Int}
    (hr : r.toList = xs) (h : decodeS33L xs = .ok (v, rest)) :
    ∃ r', decodeS33 r = .ok (v, r') ∧ r'.toList = rest := by
  obtain ⟨r', hr', htl'⟩ := decodeSLebAux_of_list 0x10 0x60 "s33" 5 0 0 r xs v rest hr h
  exact ⟨r', by dsimp only [decodeS33, decodeSLeb]; exact hr', htl'⟩

public theorem decodeValTy_of_list {r : Reader} {xs rest : List UInt8} {ty : WValTy}
    (hr : r.toList = xs) (h : decodeValTyL xs = .ok (ty, rest)) :
    ∃ r', decodeValTy r = .ok (ty, r') ∧ r'.toList = rest := by
  rcases xs with _ | ⟨b, tail⟩
  · cases h
  · dsimp only [decodeValTyL] at h; obtain ⟨hread, htl, _⟩ := Reader.readU8_of_toList hr
    have hok {t : WValTy} (hm : @Except.ok String _ (t, tail) = .ok (ty, rest)) :
        ∃ r', @Except.ok String _ (t, { r with pos := r.pos + 1 }) = .ok (ty, r') ∧
          r'.toList = rest := by
      rcases Prod.mk.inj (Except.ok.inj hm) with ⟨rfl, rfl⟩; exact ⟨_, rfl, htl⟩
    dsimp only [decodeValTy, Bind.bind, Except.bind]; rw [hread]; dsimp only [Except.bind]
    rcases beq_if_branch h with ⟨rfl, h⟩ | ⟨_, h⟩
    · exact hok h
    · rcases beq_if_branch h with ⟨rfl, h⟩ | ⟨_, h⟩
      · exact hok h
      · cases h

public theorem decodeBlockTy_of_list {r : Reader} {xs rest : List UInt8} {bt : WBlockTy}
    (hr : r.toList = xs) (h : decodeBlockTyL xs = .ok (bt, rest)) :
    ∃ r', decodeBlockTy r = .ok (bt, r') ∧ r'.toList = rest := by
  dsimp only [decodeBlockTyL, Bind.bind, Except.bind] at h
  obtain ⟨⟨v, xs1⟩, hs, h⟩ := except_bind_ok h
  obtain ⟨r1, hr1, htl1⟩ := decodeS33_of_list hr hs
  have hret : ∀ {x : WBlockTy}, @Except.ok String _ (x, xs1) = .ok (bt, rest) →
      ∃ r', @Except.ok String _ (x, r1) = .ok (bt, r') ∧ r'.toList = rest := by
    intro x hx; rcases Prod.mk.inj (Except.ok.inj hx) with ⟨rfl, rfl⟩; exact ⟨r1, rfl, htl1⟩
  dsimp only [decodeBlockTy, Bind.bind, Except.bind]; rw [hr1]; dsimp only [Except.bind]
  by_cases h1 : (v == -64) = true
  · rw [ite_eq_left h1] at h ⊢; exact hret h
  · rw [ite_eq_right h1] at h ⊢; by_cases h2 : (v == -1) = true
    · rw [ite_eq_left h2] at h ⊢; exact hret h
    · rw [ite_eq_right h2] at h ⊢; by_cases h3 : (v == -2) = true
      · rw [ite_eq_left h3] at h ⊢; exact hret h
      · rw [ite_eq_right h3] at h ⊢; obtain ⟨h4, h⟩ := ite_ok_err h
        rw [ite_eq_left h4]; exact hret h

public theorem decodeMemArg_of_list {r : Reader} {xs rest : List UInt8} {arg : WMemArg}
    (hr : r.toList = xs) (h : decodeMemArgL xs = .ok (arg, rest)) :
    ∃ r', decodeMemArg r = .ok (arg, r') ∧ r'.toList = rest := by
  dsimp only [decodeMemArgL, Bind.bind, Except.bind] at h
  obtain ⟨⟨al, xs1⟩, h1, h⟩ := except_bind_ok h; obtain ⟨⟨off, xs2⟩, h2, h⟩ := except_bind_ok h
  rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩
  obtain ⟨r1, hr1, htl1, _, _⟩ := decodeU32_of_list hr h1
  obtain ⟨r2, hr2, htl2, _, _⟩ := decodeU32_of_list htl1 h2
  exact ⟨r2, by
    dsimp only [decodeMemArg, Bind.bind, Except.bind]
    rw [hr1]; dsimp only [Except.bind]; rw [hr2]; rfl, htl2⟩

public theorem decodeList_of_list {α : Type}
    {decR : Reader → Except String (α × Reader)}
    {decL : List UInt8 → Except String (α × List UInt8)}
    (hsim : ∀ {r xs v rest}, r.toList = xs → decL xs = .ok (v, rest) →
      ∃ r', decR r = .ok (v, r') ∧ r'.toList = rest) :
    ∀ (fuel cnt : Nat) (r : Reader) (xs : List UInt8) (vs : List α) (rest : List UInt8),
      r.toList = xs → decodeListL fuel cnt decL xs = .ok (vs, rest) →
      ∃ r', decodeList fuel cnt decR r = .ok (vs, r') ∧ r'.toList = rest
  | _, 0, r, _, _, _, hr, h => by
    dsimp only [decodeListL] at h
    rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩; exact ⟨r, rfl, hr⟩
  | fuel, cnt + 1, r, xs, _, _, hr, h => by
    dsimp only [decodeListL, Bind.bind, Except.bind] at h
    obtain ⟨hne, h⟩ := ite_err_ok h
    obtain ⟨⟨x, xs1⟩, hx, h⟩ := except_bind_ok h; obtain ⟨⟨tl, xs2⟩, htl, h⟩ := except_bind_ok h
    rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩
    obtain ⟨r1, hr1, htl1⟩ := hsim hr hx
    obtain ⟨r2, hr2, htl2⟩ := decodeList_of_list hsim (fuel - 1) cnt r1 xs1 tl xs2 htl1 htl
    refine ⟨r2, ?_, htl2⟩
    dsimp only [decodeList, Bind.bind, Except.bind]
    rw [ite_eq_right hne, hr1]; dsimp only [Except.bind]; rw [hr2]

mutual
public theorem decodeInstrSeq_of_list (fuel : Nat) (stopOnElse : Bool) (r : Reader)
    (xs : List UInt8) (instrs : List WInstr) (endedElse : Bool) (rest : List UInt8)
    (hr : r.toList = xs)
    (h : decodeInstrSeqL fuel stopOnElse xs = .ok (instrs, endedElse, rest)) :
    ∃ r', decodeInstrSeq fuel stopOnElse r = .ok (instrs, endedElse, r') ∧ r'.toList = rest := by
  cases fuel with
  | zero => cases h
  | succ fuel =>
    cases xs with
    | nil => cases h
    | cons opByte xs1 =>
      obtain ⟨hread, htl1, _⟩ := Reader.readU8_of_toList hr
      dsimp only [decodeInstrSeqL, Bind.bind, Except.bind] at h
      dsimp only [decodeInstrSeq, Bind.bind, Except.bind]; rw [hread]; dsimp only [Except.bind]
      by_cases h0b : (opByte == 0x0B) = true
      · rw [ite_eq_left h0b] at h ⊢
        rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; exact ⟨_, rfl, htl1⟩
      · rw [ite_eq_right h0b] at h ⊢; by_cases h05 : (opByte == 0x05) = true
        · rw [ite_eq_left h05] at h ⊢; obtain ⟨hs, h⟩ := ite_ok_err h; rw [ite_eq_left hs]
          rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, h2⟩
          rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; exact ⟨_, rfl, htl1⟩
        · rw [ite_eq_right h05] at h ⊢
          obtain ⟨⟨ins, xs2⟩, hi, h⟩ := except_bind_ok h
          obtain ⟨⟨tl, ee, xs3⟩, hrest, h⟩ := except_bind_ok h
          rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
          obtain ⟨r2, hr2, htl2⟩ := decodeOneInstr_of_list fuel opByte _ xs1 ins xs2 htl1 hi
          obtain ⟨r3, hr3, htl3⟩ :=
            decodeInstrSeq_of_list fuel stopOnElse r2 xs2 tl ee xs3 htl2 hrest
          exact ⟨r3, by rw [hr2]; dsimp only [Except.bind]; rw [hr3], htl3⟩

public theorem decodeOneInstr_of_list (fuel : Nat) (opByte : UInt8) (r : Reader)
    (xs : List UInt8) (instr : WInstr) (rest : List UInt8)
    (hr : r.toList = xs)
    (h : decodeOneInstrL fuel opByte xs = .ok (instr, rest)) :
    ∃ r', decodeOneInstr fuel opByte r = .ok (instr, r') ∧ r'.toList = rest := by
  cases fuel with
  | zero => cases h
  | succ fuel =>
    have hmap : ∀ {α : Type} {decL : List UInt8 → Except String (α × List UInt8)}
        {decR : Reader → Except String (α × Reader)},
        (∀ {r xs v rest}, r.toList = xs → decL xs = .ok (v, rest) →
          ∃ r', decR r = .ok (v, r') ∧ r'.toList = rest) →
        ∀ (mkI : α → WInstr), ((decL xs).map fun p => (mkI p.1, p.2)) = .ok (instr, rest) →
        ∃ r', ((decR r).bind fun p => .ok (mkI p.1, p.2)) = .ok (instr, r') ∧ r'.toList = rest := by
      intro α decL decR hsim mkI hm
      obtain ⟨⟨v, xs1⟩, hd, hEq⟩ := except_map_ok (f := fun p : α × List UInt8 => (mkI p.1, p.2)) hm
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      obtain ⟨r1, hr1, htl1⟩ := hsim hr hd; exact ⟨r1, by rw [hr1]; rfl, htl1⟩
    have hexp0 : ∀ (what : String) (ins0 : WInstr),
        (match xs with
         | b :: xs1 => if b == 0 then Except.ok (ins0, xs1) else Except.error what
         | _ => Except.error what) = .ok (instr, rest) →
        ∃ r', ((r.expectZero what).bind fun r1 => .ok (ins0, r1)) = .ok (instr, r') ∧
          r'.toList = rest := by
      intro what ins0 hm
      cases xs with
      | nil => cases hm
      | cons b xs1 =>
        dsimp only at hm; obtain ⟨hb0, hm⟩ := ite_ok_err hm
        have h0 : b = 0 := beq_iff_eq.mp hb0
        subst h0; rcases Prod.mk.inj (Except.ok.inj hm) with ⟨rfl, rfl⟩
        obtain ⟨hz, htl1, _⟩ := Reader.expectZero_of_toList what hr
        exact ⟨_, by rw [hz]; rfl, htl1⟩
    have hblk : ∀ (mkI : WBlockTy → List WInstr → WInstr),
        ((decodeBlockTyL xs).bind fun p1 => (decodeInstrSeqL fuel false p1.2).bind fun p2 =>
          if p2.2.1 then .error "block else" else .ok (mkI p1.1 p2.1, p2.2.2)) = .ok (instr, rest) →
        ∃ r', ((decodeBlockTy r).bind fun p1 => (decodeInstrSeq fuel false p1.2).bind fun p2 =>
          if p2.2.1 then .error s!"structured block closed with 'else' at offset {p1.2.pos}"
          else .ok (mkI p1.1 p2.1, p2.2.2)) = .ok (instr, r') ∧ r'.toList = rest := by
      intro mkI hm
      obtain ⟨⟨bt, xs1⟩, hbt, hm⟩ := except_bind_ok hm
      obtain ⟨⟨body, ee, xs2⟩, hb, hm⟩ := except_bind_ok hm; dsimp only at hm
      cases ee with
      | true => rw [ite_eq_left rfl] at hm; cases hm
      | false =>
        rw [ite_eq_right Bool.false_ne_true] at hm
        rcases Prod.mk.inj (Except.ok.inj hm) with ⟨rfl, rfl⟩
        obtain ⟨r1, hr1, htl1⟩ := decodeBlockTy_of_list hr hbt
        obtain ⟨r2, hr2, htl2⟩ := decodeInstrSeq_of_list fuel false r1 xs1 body false xs2 htl1 hb
        exact ⟨r2, by rw [hr1]; dsimp only [Except.bind]; rw [hr2]; rfl, htl2⟩
    cases hp : decodePureOp? opByte with
    | some ins =>
      dsimp only [decodeOneInstrL] at h; rw [hp] at h
      rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩
      exact ⟨r, by dsimp only [decodeOneInstr]; rw [hp]; rfl, hr⟩
    | none =>
      cases hl : decodeLoadOp? opByte with
      | some triple =>
        rcases triple with ⟨ty, w, sg⟩
        dsimp only [decodeOneInstrL] at h; rw [hp, hl] at h
        dsimp only [decodeOneInstr, Bind.bind, Except.bind]; rw [hp, hl]
        exact hmap decodeMemArg_of_list (.load ty w sg) h
      | none =>
        cases hs : decodeStoreOp? opByte with
        | some pair =>
          rcases pair with ⟨ty, w⟩
          dsimp only [decodeOneInstrL] at h; rw [hp, hl, hs] at h
          dsimp only [decodeOneInstr, Bind.bind, Except.bind]; rw [hp, hl, hs]
          exact hmap decodeMemArg_of_list (.store ty w) h
        | none =>
          case_op h20 : opByte = 0x20 => exact hmap decodeU32Nat_of_list .local_get h
          case_op h21 : opByte = 0x21 => exact hmap decodeU32Nat_of_list .local_set h
          case_op h22 : opByte = 0x22 => exact hmap decodeU32Nat_of_list .local_tee h
          case_op h41 : opByte = 0x41 => exact hmap decodeS32_of_list .i32_const h
          case_op h42 : opByte = 0x42 => exact hmap decodeS64_of_list .i64_const h
          case_op h0c : opByte = 0x0C => exact hmap decodeU32Nat_of_list .br h
          case_op h0d : opByte = 0x0D => exact hmap decodeU32Nat_of_list .br_if h
          case_op h10 : opByte = 0x10 => exact hmap decodeU32Nat_of_list .call h
          case_op h02 : opByte = 0x02 => exact hblk .block h
          case_op h03 : opByte = 0x03 => exact hblk .loop h
          case_op h04 : opByte = 0x04 =>
            obtain ⟨⟨bt, xs1⟩, hbt, h⟩ := except_bind_ok h
            obtain ⟨⟨tb, ee, xs2⟩, ht, h⟩ := except_bind_ok h; dsimp only at h
            obtain ⟨r1, hr1, htl1⟩ := decodeBlockTy_of_list hr hbt
            obtain ⟨r2, hr2, htl2⟩ := decodeInstrSeq_of_list fuel true r1 xs1 tb ee xs2 htl1 ht
            dsimp only [decodeOneInstr, Bind.bind, Except.bind]
            rw [hr1]; dsimp only [Except.bind]; rw [hr2]; dsimp only [Except.bind]
            cases ee
            · rw [ite_eq_right Bool.false_ne_true] at h
              rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩; exact ⟨r2, rfl, htl2⟩
            · rw [ite_eq_left rfl] at h
              obtain ⟨⟨eb, ee2, xs3⟩, he, h⟩ := except_bind_ok h; dsimp only at h
              cases ee2
              · rw [ite_eq_right Bool.false_ne_true] at h
                rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩
                obtain ⟨r3, hr3, htl3⟩ :=
                  decodeInstrSeq_of_list fuel false r2 xs2 eb false xs3 htl2 he
                exact ⟨r3, by rw [ite_eq_left rfl, hr3]; rfl, htl3⟩
              · rw [ite_eq_left rfl] at h; cases h
          case_op h0e : opByte = 0x0E =>
            obtain ⟨⟨cnt, xs1⟩, hc, h⟩ := except_bind_ok h
            obtain ⟨⟨ts, xs2⟩, hts, h⟩ := except_bind_ok h
            obtain ⟨⟨defT, xs3⟩, hd, h⟩ := except_bind_ok h
            rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩
            obtain ⟨r1, hr1, htl1, _, _⟩ := decodeU32_of_list hr hc
            obtain ⟨r2, hr2, htl2⟩ := decodeList_of_list (fun h1 h2 => decodeU32Nat_of_list h1 h2)
              (xs1.length + 1) cnt.toNat r1 xs1 ts xs2 htl1 hts
            obtain ⟨r3, hr3, htl3⟩ := decodeU32Nat_of_list htl2 hd
            refine ⟨r3, ?_, htl3⟩; dsimp only [decodeOneInstr, Bind.bind, Except.bind]
            rw [hr1]; dsimp only [Except.bind]
            rw [Reader.remaining_eq_toList_length, htl1, hr2]; dsimp only [Except.bind]
            rw [hr3]; rfl
          case_op h23 : opByte = 0x23 => exact hmap decodeU32Nat_of_list .global_get h
          case_op h3f : opByte = 0x3F => exact hexp0 "memory.size" .memory_size h
          case_op h40 : opByte = 0x40 => exact hexp0 "memory.grow" .memory_grow h
          case_op hfc : opByte = 0xFC =>
            obtain ⟨⟨subOp, xs1⟩, hsub, h⟩ := except_bind_ok h
            obtain ⟨r1, hr1, htl1, _, _⟩ := decodeU32_of_list hr hsub; dsimp only at h
            dsimp only [decodeOneInstr, Bind.bind, Except.bind]; rw [hr1]; dsimp only [Except.bind]
            rcases beq_if_branch h with ⟨h10, h⟩ | ⟨_, h⟩
            · rcases xs1 with _ | ⟨b1, _ | ⟨b2, xs3⟩⟩
              · cases h
              · cases h
              · dsimp only at h; obtain ⟨h00, h⟩ := ite_ok_err h
                have h1 : b1 = 0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h00).1
                have h2 : b2 = 0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h00).2
                subst h1; subst h2; rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩
                obtain ⟨hz1, htl2, _⟩ := Reader.expectZero_of_toList "memory.copy[0]" htl1
                obtain ⟨hz2, htl3, _⟩ := Reader.expectZero_of_toList "memory.copy[1]" htl2
                refine ⟨_, ?_, htl3⟩; rw [h10]
                change ((r1.expectZero "memory.copy[0]").bind fun r2 =>
                  (r2.expectZero "memory.copy[1]").bind fun r3 => .ok (WInstr.memory_copy, r3)) = _
                rw [hz1]; dsimp only [Except.bind]; rw [hz2]
            · rcases beq_if_branch h with ⟨h11, h⟩ | ⟨_, h⟩
              · rcases xs1 with _ | ⟨b1, xs2⟩
                · cases h
                · dsimp only at h; obtain ⟨hb0, h⟩ := ite_ok_err h
                  have h0 : b1 = 0 := beq_iff_eq.mp hb0
                  subst h0; rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩
                  obtain ⟨hz1, htl2, _⟩ := Reader.expectZero_of_toList "memory.fill" htl1
                  refine ⟨_, ?_, htl2⟩; rw [h11]
                  change ((r1.expectZero "memory.fill").bind fun r2 =>
                    .ok (WInstr.memory_fill, r2)) = _
                  rw [hz1]; rfl
              · cases h
          exact other_op_err (fun b => decodeOneInstrL (fuel + 1) b xs) rfl
            (isHandledOp_false hp hl hs h02 h03 h04 h0c h0d h0e h10 h20 h21 h22 h23
              h3f h40 h41 h42 hfc) h
end

public theorem decodeLocalDecls_of_list (fnIdx : Nat) :
    ∀ (rem total : Nat) (r : Reader) (xs : List UInt8) (acc locs : List WValTy)
      (rest : List UInt8), r.toList = xs → decodeLocalDeclsL rem total xs acc = .ok (locs, rest) →
      ∃ r', decodeLocalDecls fnIdx rem total r acc = .ok (locs, r') ∧ r'.toList = rest
  | 0, _, r, _, _, _, _, hr, h => by
    dsimp only [decodeLocalDeclsL] at h
    rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩; exact ⟨r, rfl, hr⟩
  | rem + 1, total, r, xs, acc, locs, rest, hr, h => by
    dsimp only [decodeLocalDeclsL, Bind.bind, Except.bind] at h
    obtain ⟨⟨cnt, xs1⟩, hc, h⟩ := except_bind_ok h
    obtain ⟨⟨ty, xs2⟩, ht, h⟩ := except_bind_ok h; obtain ⟨hcap, h⟩ := ite_err_ok h
    obtain ⟨r1, hr1, htl1, _, _⟩ := decodeU32_of_list hr hc
    obtain ⟨r2, hr2, htl2⟩ := decodeValTy_of_list htl1 ht
    obtain ⟨r3, hr3, htl3⟩ := decodeLocalDecls_of_list fnIdx rem (total + cnt.toNat)
      r2 xs2 (acc ++ List.replicate cnt.toNat ty) locs rest htl2 h
    refine ⟨r3, ?_, htl3⟩; dsimp only [decodeLocalDecls, Bind.bind, Except.bind]
    rw [hr1]; dsimp only [Except.bind]; rw [hr2]; dsimp only [Except.bind]
    rw [ite_eq_right hcap]; exact hr3

public theorem decodeFuncBody_of_list {fnIdx bodyLen : Nat} {xs : List UInt8}
    {locals : List WValTy} {body : List WInstr} (hlen : xs.length = bodyLen)
    (h : decodeFuncBodyL bodyLen xs = .ok (locals, body)) :
    decodeFuncBody fnIdx ⟨xs.toArray⟩ = .ok (locals, body) := by
  dsimp only [decodeFuncBodyL, Bind.bind, Except.bind] at h
  obtain ⟨⟨cnt, xs1⟩, hc, h⟩ := except_bind_ok h; dsimp only at h
  obtain ⟨hcap, h⟩ := ite_err_ok h; obtain ⟨⟨locs, xs2⟩, hl, h⟩ := except_bind_ok h
  obtain ⟨⟨ins, ee, xs3⟩, hb, h⟩ := except_bind_ok h; dsimp only at h
  cases ee
  · rw [ite_eq_right Bool.false_ne_true] at h
    rcases xs3 with _ | _; ·
      rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩
      obtain ⟨r1, hr1, htl1, _, _⟩ := decodeU32_of_list (Reader.toList_of_zero xs) hc
      obtain ⟨r2, hr2, htl2⟩ :=
        decodeLocalDecls_of_list fnIdx cnt.toNat 0 r1 xs1 [] locs xs2 htl1 hl
      obtain ⟨r3, hr3, htl3⟩ :=
        decodeInstrSeq_of_list (bodyLen + 1) false r2 xs2 ins false [] htl2 hb
      dsimp only [decodeFuncBody, Bind.bind, Except.bind]
      rw [hr1]; dsimp only [Except.bind]; rw [ite_eq_right hcap, hr2]; dsimp only [Except.bind]
      rw [Reader.remaining_eq_toList_length, Reader.toList_of_zero, hlen, hr3]
      dsimp only [Except.bind]
      rw [ite_eq_right Bool.false_ne_true,
        Reader.ensureEmpty_of_toList s!"function {fnIdx} code body" htl3]
    · cases h
  · rw [ite_eq_left rfl] at h; cases h

public theorem decodeExportEntries_of_list (numFuncs numTables numMems numGlobals : Nat) :
    ∀ (rem : Nat) (r : Reader) (xs : List UInt8) (seen : StrSet)
      (rev exps : List (Nat × String)) (rest : List UInt8), r.toList = xs →
      decodeExportEntriesL numFuncs numTables numMems numGlobals rem xs seen rev =
        .ok (exps, rest) →
      ∃ r', decodeExportEntries numFuncs numTables numMems numGlobals rem r seen rev =
        .ok (exps, r') ∧ r'.toList = rest
  | 0, r, _, _, _, _, _, hr, h => by
    dsimp only [decodeExportEntriesL] at h
    rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩; exact ⟨r, rfl, hr⟩
  | rem + 1, r, xs, seen, rev, exps, rest, hr, h => by
    dsimp only [decodeExportEntriesL, Bind.bind, Except.bind] at h
    obtain ⟨⟨nlen, xs1⟩, hlen, h⟩ := except_bind_ok h; dsimp only at h
    obtain ⟨hge, h⟩ := ite_err_ok h
    have htakeLen : (xs1.take nlen.toNat).length = nlen.toNat := by rw [List.length_take]; omega
    cases hutf : String.fromUTF8? ⟨(xs1.take nlen.toNat).toArray⟩ with
    | none => rw [hutf] at h; cases h
    | some nameStr =>
      rw [hutf] at h; dsimp only at h; obtain ⟨hnotSeen, h⟩ := ite_err_ok h
      cases hdrop : xs1.drop nlen.toNat with
      | nil => rw [hdrop] at h; cases h
      | cons kind xs3 =>
        rw [hdrop] at h; dsimp only at h; obtain ⟨hkindOk, h⟩ := ite_err_ok h
        obtain ⟨⟨itemIdx, xs4⟩, hidx, h⟩ := except_bind_ok h; dsimp only at h
        obtain ⟨r1, hr1, htl1, hb1, hpos1⟩ := decodeU32_of_list hr hlen
        have htl1' : r1.toList = xs1.take nlen.toNat ++ (kind :: xs3) := htl1.trans
          ((List.take_append_drop nlen.toNat xs1).symm.trans (congrArg _ hdrop))
        obtain ⟨hrb, htl2, _⟩ := Reader.readBytes_of_toList (by rw [hb1]; exact hpos1) htl1'
        rw [htakeLen] at hrb htl2; obtain ⟨hrk, htl3, _⟩ := Reader.readU8_of_toList htl2
        obtain ⟨r4, hr4, htl4, _, _⟩ := decodeU32_of_list htl3 hidx
        have hclose : ∀ (cap : Nat) (err1 err2 : String) (rev' : List (Nat × String)),
            (if itemIdx.toNat ≥ cap then Except.error err1
              else decodeExportEntriesL numFuncs numTables numMems numGlobals
                rem xs4 (seen.insert nameStr) rev') = .ok (exps, rest) →
            ∃ r', (if itemIdx.toNat ≥ cap then Except.error err2
              else decodeExportEntries numFuncs numTables numMems numGlobals
                rem r4 (seen.insert nameStr) rev') = .ok (exps, r') ∧ r'.toList = rest := by
          intro cap err1 err2 rev' hm; obtain ⟨hcap, hm⟩ := ite_err_ok hm
          obtain ⟨r', hr', htl'⟩ := decodeExportEntries_of_list numFuncs numTables numMems
            numGlobals rem r4 xs4 (seen.insert nameStr) rev' exps rest htl4 hm
          exact ⟨r', by rw [ite_eq_right hcap]; exact hr', htl'⟩
        dsimp only [decodeExportEntries, Bind.bind, Except.bind]
        rw [hr1]; dsimp only [Except.bind]; rw [hrb]; dsimp only [Except.bind]
        rw [hutf]; dsimp only; rw [ite_eq_right hnotSeen, hrk]; dsimp only [Except.bind]
        rw [ite_eq_right hkindOk, hr4]; dsimp only [Except.bind]
        rcases (show ∀ k : UInt8, ¬ k > 3 → k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by
            intro ⟨k⟩; revert k; decide) kind hkindOk with rfl | rfl | rfl | rfl <;>
          exact hclose _ _ _ _ h

public theorem decodeExportSection_of_list {numFuncs numTables numMems numGlobals : Nat}
    {xs : List UInt8} {exps : List (Nat × String)}
    (h : decodeExportSectionL numFuncs numTables numMems numGlobals xs = .ok exps) :
    decodeExportSectionChecked numFuncs numTables numMems numGlobals ⟨⟨xs.toArray⟩, 0⟩ =
      .ok exps := by
  dsimp only [decodeExportSectionL, Bind.bind, Except.bind] at h
  obtain ⟨⟨cnt, xs1⟩, hc, h⟩ := except_bind_ok h
  obtain ⟨⟨es, xs2⟩, he, h⟩ := except_bind_ok h; dsimp only at h
  rcases xs2 with _ | _
  · change Except.ok es = Except.ok exps at h; cases Except.ok.inj h
    obtain ⟨r1, hr1, htl1, _, _⟩ := decodeU32_of_list (Reader.toList_of_zero xs) hc
    obtain ⟨r2, hr2, htl2⟩ := decodeExportEntries_of_list numFuncs numTables numMems numGlobals
      cnt.toNat r1 xs1 .empty [] exps [] htl1 he
    dsimp only [decodeExportSectionChecked, Bind.bind, Except.bind]
    rw [hr1]; dsimp only [Except.bind]; rw [hr2]; dsimp only [Except.bind]
    rw [Reader.ensureEmpty_of_toList "export section" htl2]
  · cases h

/-! ## 5. Core -> Raw Instruction & Code-Section Equivalence -/

/-- Lift a core `WInstr` into `RawWInstr`. -/
@[expose] public def WInstr.toRaw (i : WInstr) : RawWInstr := go i
where
  go : WInstr → RawWInstr
    | .block bt body => .block bt (goList body)
    | .loop bt body => .loop bt (goList body)
    | .if_ bt tb eb => .if_ bt (goList tb) (goList eb)
    | other => .leaf other
  goList : List WInstr → List RawWInstr
    | [] => []
    | x :: xs => go x :: goList xs

/-- Lift a core `WFunc` into an exported `RawWFunc`. -/
@[expose] public def WFunc.toRawExported (f : WFunc) : RawWFunc :=
  { name := f.name, typeIdx := f.typeIdx, locals := f.locals,
    body := f.body.map WInstr.toRaw, isExported := true }

private theorem toRaw_goList_eq_map : ∀ xs, WInstr.toRaw.goList xs = xs.map WInstr.toRaw
  | [] => rfl
  | x :: xs => congrArg (WInstr.toRaw x :: ·) (toRaw_goList_eq_map xs)
private theorem toRaw_block (bt : WBlockTy) (body : List WInstr) :
    (WInstr.block bt body).toRaw = .block bt (body.map WInstr.toRaw) :=
  congrArg (RawWInstr.block bt) (toRaw_goList_eq_map body)
private theorem toRaw_loop (bt : WBlockTy) (body : List WInstr) :
    (WInstr.loop bt body).toRaw = .loop bt (body.map WInstr.toRaw) :=
  congrArg (RawWInstr.loop bt) (toRaw_goList_eq_map body)
private theorem toRaw_if (bt : WBlockTy) (tb eb : List WInstr) :
    (WInstr.if_ bt tb eb).toRaw = .if_ bt (tb.map WInstr.toRaw) (eb.map WInstr.toRaw) := by
  change RawWInstr.if_ bt (WInstr.toRaw.goList tb) (WInstr.toRaw.goList eb) = _
  rw [toRaw_goList_eq_map, toRaw_goList_eq_map]

private def isLeafInstr : WInstr → Bool
  | .block _ _ | .loop _ _ | .if_ _ _ _ => false
  | _ => true

private theorem decodePureOp?_toRaw {opByte : UInt8} {ins : WInstr}
    (hp : decodePureOp? opByte = some ins) : ins.toRaw = .leaf ins := by
  have hb := (show ∀ b : UInt8,
    (match decodePureOp? b with | none => true | some x => isLeafInstr x) = true by
      intro ⟨b⟩; revert b; decide) opByte
  rw [hp] at hb; cases ins <;> first | rfl | cases hb

mutual
public theorem decodeInstrSeq_toRaw :
    ∀ (fuel : Nat) (stopOnElse : Bool) (r : Reader) (ins : List WInstr) (ee : Bool) (r' : Reader),
      decodeInstrSeq fuel stopOnElse r = .ok (ins, ee, r') →
      decodeRawInstrSeq fuel stopOnElse r = .ok (ins.map WInstr.toRaw, ee, r')
  | 0, _, _, _, _, _, h => by dsimp only [decodeInstrSeq] at h; cases h
  | fuel + 1, stopOnElse, r, ins, ee, r', h => by
    dsimp only [decodeInstrSeq, Bind.bind, Except.bind] at h
    dsimp only [decodeRawInstrSeq, Bind.bind, Except.bind]
    obtain ⟨⟨opByte, r1⟩, hr, h⟩ := except_bind_ok h; rw [hr]; dsimp only [Except.bind] at h ⊢
    by_cases h0b : (opByte == 0x0B) = true
    · rw [ite_eq_left h0b] at h ⊢
      rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; rfl
    · rw [ite_eq_right h0b] at h ⊢; by_cases h05 : (opByte == 0x05) = true
      · rw [ite_eq_left h05] at h ⊢; obtain ⟨hs, h⟩ := ite_ok_err h; rw [ite_eq_left hs]
        rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; rfl
      · rw [ite_eq_right h05] at h ⊢
        obtain ⟨⟨i, r2⟩, hi, h⟩ := except_bind_ok h
        obtain ⟨⟨tl, ee2, r3⟩, hrest, h⟩ := except_bind_ok h
        rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        rw [decodeOneInstr_toRaw fuel opByte r1 i r2 hi]; dsimp only [Except.bind]
        rw [decodeInstrSeq_toRaw fuel stopOnElse r2 tl ee2 r3 hrest]; rfl

public theorem decodeOneInstr_toRaw :
    ∀ (fuel : Nat) (opByte : UInt8) (r : Reader) (i : WInstr) (r' : Reader),
      decodeOneInstr fuel opByte r = .ok (i, r') →
      decodeOneRawInstr fuel opByte r = .ok (i.toRaw, r')
  | 0, _, _, _, _, h => by dsimp only [decodeOneInstr] at h; cases h
  | fuel + 1, opByte, r, i, r', h => by
    have hleaf : ∀ {α : Type} (dec : Except String (α × Reader)) (mkI : α → WInstr),
        (∀ a, (mkI a).toRaw = .leaf (mkI a)) →
        (dec.bind fun p => .ok (mkI p.1, p.2)) = .ok (i, r') →
        (dec.bind fun p => .ok (.leaf (mkI p.1), p.2)) = .ok (i.toRaw, r') := by
      intro α dec mkI hraw hm; obtain ⟨⟨a, r1⟩, hd, hm⟩ := except_bind_ok hm
      rcases Prod.mk.inj (Except.ok.inj hm) with ⟨rfl, rfl⟩; rw [hd, hraw]; rfl
    have hleaf0 : ∀ (dec : Except String Reader) (ins0 : WInstr), ins0.toRaw = .leaf ins0 →
        (dec.bind fun r1 => .ok (ins0, r1)) = .ok (i, r') →
        (dec.bind fun r1 => .ok (.leaf ins0, r1)) = .ok (i.toRaw, r') := by
      intro dec ins0 hraw hm; obtain ⟨r1, hd, hm⟩ := except_bind_ok hm
      rcases Prod.mk.inj (Except.ok.inj hm) with ⟨rfl, rfl⟩; rw [hd, hraw]; rfl
    have hblk : ∀ (mkC : WBlockTy → List WInstr → WInstr)
        (mkR : WBlockTy → List RawWInstr → RawWInstr),
        (∀ bt body, (mkC bt body).toRaw = mkR bt (body.map WInstr.toRaw)) →
        ((decodeBlockTy r).bind fun p1 => (decodeInstrSeq fuel false p1.2).bind fun p2 =>
          if p2.2.1 then .error s!"structured block closed with 'else' at offset {p1.2.pos}"
          else .ok (mkC p1.1 p2.1, p2.2.2)) = .ok (i, r') →
        ((decodeBlockTy r).bind fun p1 => (decodeRawInstrSeq fuel false p1.2).bind fun p2 =>
          if p2.2.1 then .error s!"structured block closed with 'else' at offset {p1.2.pos}"
          else .ok (mkR p1.1 p2.1, p2.2.2)) = .ok (i.toRaw, r') := by
      intro mkC mkR hraw hm
      obtain ⟨⟨bt, r1⟩, hbt, hm⟩ := except_bind_ok hm
      obtain ⟨⟨body, ee, r2⟩, hb, hm⟩ := except_bind_ok hm; dsimp only at hm
      cases ee with
      | true => rw [ite_eq_left rfl] at hm; cases hm
      | false =>
        rw [ite_eq_right Bool.false_ne_true] at hm
        rcases Prod.mk.inj (Except.ok.inj hm) with ⟨rfl, rfl⟩
        rw [hbt]; dsimp only [Except.bind]
        rw [decodeInstrSeq_toRaw fuel false r1 body false r2 hb, hraw]; rfl
    cases hp : decodePureOp? opByte with
    | some ins =>
      dsimp only [decodeOneInstr] at h; rw [hp] at h
      rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩
      dsimp only [decodeOneRawInstr]; rw [hp, decodePureOp?_toRaw hp]; rfl
    | none =>
      cases hl : decodeLoadOp? opByte with
      | some triple =>
        rcases triple with ⟨ty, w, sg⟩
        dsimp only [decodeOneInstr, Bind.bind, Except.bind] at h; rw [hp, hl] at h
        dsimp only [decodeOneRawInstr, Bind.bind, Except.bind]; rw [hp, hl]
        exact hleaf _ (.load ty w sg) (fun _ => rfl) h
      | none =>
        cases hs : decodeStoreOp? opByte with
        | some pair =>
          rcases pair with ⟨ty, w⟩
          dsimp only [decodeOneInstr, Bind.bind, Except.bind] at h; rw [hp, hl, hs] at h
          dsimp only [decodeOneRawInstr, Bind.bind, Except.bind]; rw [hp, hl, hs]
          exact hleaf _ (.store ty w) (fun _ => rfl) h
        | none =>
          case_op h02 : opByte = 0x02 => exact hblk .block .block toRaw_block h
          case_op h03 : opByte = 0x03 => exact hblk .loop .loop toRaw_loop h
          case_op h04 : opByte = 0x04 =>
            obtain ⟨⟨bt, r1⟩, hbt, h⟩ := except_bind_ok h
            obtain ⟨⟨tb, ee, r2⟩, ht, h⟩ := except_bind_ok h; dsimp only at h
            dsimp only [decodeOneRawInstr, Bind.bind, Except.bind]
            rw [hbt]; dsimp only [Except.bind]
            rw [decodeInstrSeq_toRaw fuel true r1 tb ee r2 ht]; dsimp only [Except.bind]
            cases ee
            · rw [ite_eq_right Bool.false_ne_true] at h
              rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩; rw [toRaw_if]; rfl
            · rw [ite_eq_left rfl] at h
              obtain ⟨⟨eb, ee2, r3⟩, he, h⟩ := except_bind_ok h; dsimp only at h
              cases ee2
              · rw [ite_eq_right Bool.false_ne_true] at h
                rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩
                rw [ite_eq_left rfl, decodeInstrSeq_toRaw fuel false r2 eb false r3 he, toRaw_if]
                rfl
              · rw [ite_eq_left rfl] at h; cases h
          case_op h0c : opByte = 0x0C => exact hleaf _ .br (fun _ => rfl) h
          case_op h0d : opByte = 0x0D => exact hleaf _ .br_if (fun _ => rfl) h
          case_op h0e : opByte = 0x0E =>
            obtain ⟨⟨cnt, r1⟩, hc, h⟩ := except_bind_ok h
            obtain ⟨⟨ts, r2⟩, hts, h⟩ := except_bind_ok h
            obtain ⟨⟨defT, r3⟩, hd, h⟩ := except_bind_ok h
            rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩
            dsimp only [decodeOneRawInstr, Bind.bind, Except.bind]
            rw [hc]; dsimp only [Except.bind]; rw [hts]; dsimp only [Except.bind]; rw [hd]; rfl
          case_op h10 : opByte = 0x10 => exact hleaf _ .call (fun _ => rfl) h
          case_op h20 : opByte = 0x20 => exact hleaf _ .local_get (fun _ => rfl) h
          case_op h21 : opByte = 0x21 => exact hleaf _ .local_set (fun _ => rfl) h
          case_op h22 : opByte = 0x22 => exact hleaf _ .local_tee (fun _ => rfl) h
          case_op h23 : opByte = 0x23 => exact hleaf _ .global_get (fun _ => rfl) h
          case_op h3f : opByte = 0x3F => exact hleaf0 _ .memory_size rfl h
          case_op h40 : opByte = 0x40 => exact hleaf0 _ .memory_grow rfl h
          case_op h41 : opByte = 0x41 => exact hleaf _ .i32_const (fun _ => rfl) h
          case_op h42 : opByte = 0x42 => exact hleaf _ .i64_const (fun _ => rfl) h
          case_op hfc : opByte = 0xFC =>
            obtain ⟨⟨subOp, r1⟩, hsub, h⟩ := except_bind_ok h; dsimp only at h
            dsimp only [decodeOneRawInstr, Bind.bind, Except.bind]
            rw [hsub]; dsimp only [Except.bind]
            by_cases h10 : subOp.toNat = 0x0A
            · rw [h10] at h ⊢
              obtain ⟨r2, hz1, h⟩ := except_bind_ok h; obtain ⟨r3, hz2, h⟩ := except_bind_ok h
              rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩
              change ((r1.expectZero "memory.copy[0]").bind fun r2 =>
                (r2.expectZero "memory.copy[1]").bind fun r3 =>
                  .ok (RawWInstr.leaf .memory_copy, r3)) = _
              rw [hz1]; dsimp only [Except.bind]; rw [hz2]; rfl
            · by_cases h11 : subOp.toNat = 0x0B
              · rw [h11] at h ⊢; obtain ⟨r2, hz1, h⟩ := except_bind_ok h
                rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩
                change ((r1.expectZero "memory.fill").bind fun r2 =>
                  .ok (RawWInstr.leaf .memory_fill, r2)) = _
                rw [hz1]; rfl
              · have hcases : subOp.toNat = 0 ∨ subOp.toNat = 1 ∨ subOp.toNat = 2 ∨
                    subOp.toNat = 3 ∨ subOp.toNat = 4 ∨ subOp.toNat = 5 ∨ subOp.toNat = 6 ∨
                    subOp.toNat = 7 ∨ subOp.toNat = 8 ∨ subOp.toNat = 9 ∨
                    subOp.toNat = (subOp.toNat - 12) + 12 := by omega
                rcases hcases with heq | heq | heq | heq | heq | heq | heq | heq | heq | heq |
                  heq <;> (rw [heq] at h; cases h)
          exact other_op_err (fun b => decodeOneInstr (fuel + 1) b r) rfl
            (isHandledOp_false hp hl hs h02 h03 h04 h0c h0d h0e h10 h20 h21 h22 h23
              h3f h40 h41 h42 hfc) h
end

public theorem decodeFuncBody_toRaw {fnIdx : Nat} {bodyBytes : ByteArray}
    {locals : List WValTy} {body : List WInstr}
    (h : decodeFuncBody fnIdx bodyBytes = .ok (locals, body)) :
    decodeRawFuncBody fnIdx bodyBytes = .ok (locals, body.map WInstr.toRaw) := by
  dsimp only [decodeFuncBody, Bind.bind, Except.bind] at h
  dsimp only [decodeRawFuncBody, Bind.bind, Except.bind]
  obtain ⟨⟨cnt, r1⟩, hc, h⟩ := except_bind_ok h; rw [hc]; dsimp only [Except.bind] at h ⊢
  obtain ⟨hcap, h⟩ := ite_err_ok h; rw [ite_eq_right hcap]
  obtain ⟨⟨locs, r2⟩, hl, h⟩ := except_bind_ok h; rw [hl]; dsimp only [Except.bind] at h ⊢
  obtain ⟨⟨ins, ee, r3⟩, hb, h⟩ := except_bind_ok h; dsimp only at h
  cases ee
  · rw [ite_eq_right Bool.false_ne_true] at h
    obtain ⟨_, hemp, h⟩ := except_bind_ok h
    rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩
    rw [decodeInstrSeq_toRaw _ false r2 ins false r3 hb]; dsimp only [Except.bind]
    rw [ite_eq_right Bool.false_ne_true, hemp]
  · rw [ite_eq_left rfl] at h; cases h

/-! ## 6. Compositional Sharded Code-Section & 5-Section Module Assembly -/

public section
/-- One encoded function entry in a WebAssembly Code section (`lenBytes ++ bodyBytes`). -/
structure CodeEntry where
  bodyLen : Nat
  lenBytes : List UInt8
  bodyBytes : List UInt8
  deriving Inhabited
end

/-- Flat byte contribution of a single `CodeEntry` in a Code section payload. -/
@[expose] public def CodeEntry.rawBytes (e : CodeEntry) : List UInt8 :=
  e.lenBytes ++ e.bodyBytes

/-- Independent per-function decode proof obligation (zero cross-function dependencies). -/
@[expose] public def CodeEntry.Ok (e : CodeEntry) (wf : WFunc) : Prop :=
  decodeU32L e.lenBytes = .ok (UInt32.ofNat e.bodyLen, []) ∧
    e.bodyBytes.length = e.bodyLen ∧
    e.bodyLen < 2 ^ 32 ∧
    decodeFuncBodyL e.bodyLen e.bodyBytes = .ok (wf.locals, wf.body)

/-- Sharded pairwise relation matching `CodeEntry`s against `WFunc`s. -/
public inductive CodeShardOk : List CodeEntry → List WFunc → Prop where
  | nil : CodeShardOk [] []
  | cons {e : CodeEntry} {wf : WFunc} {es : List CodeEntry} {wfs : List WFunc} :
      CodeEntry.Ok e wf → CodeShardOk es wfs → CodeShardOk (e :: es) (wf :: wfs)

public theorem CodeShardOk.append {e1 e2 : List CodeEntry} {f1 f2 : List WFunc}
    (h1 : CodeShardOk e1 f1) (h2 : CodeShardOk e2 f2) :
    CodeShardOk (e1 ++ e2) (f1 ++ f2) := by
  induction h1 with
  | nil => exact h2
  | cons he _ ih => exact .cons he ih

public theorem CodeShardOk.length_eq {es : List CodeEntry} {fs : List WFunc}
    (h : CodeShardOk es fs) : es.length = fs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg (· + 1) ih

private theorem zipIdx_filter_map_eq :
    ∀ (funcs : List WFunc) (base i : Nat), (hi : i < funcs.length) →
      (((funcs.zipIdx base).filter (fun p => p.2 == base + i)).map (fun p => p.1.name)) =
        [funcs[i].name]
  | [], _, _, h => by simp at h
  | f :: fs, base, 0, _ => by
    simp only [List.zipIdx_cons, Nat.add_zero, List.filter_cons, beq_self_eq_true, ↓reduceIte,
      List.map_cons, List.getElem_cons_zero, List.cons.injEq, true_and]
    have hnone : ∀ p ∈ fs.zipIdx (base + 1), (p.2 == base) = false := fun p hp => by
      obtain ⟨_, _, _⟩ := List.mem_zipIdx hp; exact beq_false_of_ne (by omega)
    rw [List.filter_eq_nil_iff.mpr (fun p hp => by simp [hnone p hp]), List.map_nil]
  | f :: fs, base, i' + 1, hi => by
    have hne : (base == base + (i' + 1)) = false := beq_false_of_ne (by omega)
    simp only [List.zipIdx_cons, List.filter_cons, hne, Bool.false_eq_true, ↓reduceIte,
      List.getElem_cons_succ]
    rw [show base + (i' + 1) = (base + 1) + i' by omega]
    exact zipIdx_filter_map_eq fs (base + 1) i' (by simp at hi; omega)

/-- Canonical `(idx, name)` export table matching every function in `funcs`. -/
@[expose] public def canonicalFnExports (funcs : List WFunc) : List (Nat × String) :=
  (funcs.zipIdx 0).map fun p => (p.2, p.1.name)

public theorem canonicalFnExports_filter (funcs : List WFunc) {i : Nat} (hi : i < funcs.length) :
    ((canonicalFnExports funcs).filter (·.1 == i)).map (·.2) = [funcs[i].name] := by
  have h1 := zipIdx_filter_map_eq funcs 0 i hi
  simp only [Nat.zero_add] at h1; rw [canonicalFnExports, List.filter_map, List.map_map]; exact h1

private theorem decodeCodeEntries_sim (types : List WFuncTy) (allFuncs : List WFunc) :
    ∀ (entries : List CodeEntry) (subFuncs : List WFunc) (i : Nat) (r : Reader)
      (rest : List UInt8) (usedNames : StrSet) (funcsRev : List WFunc),
      CodeShardOk entries subFuncs → allFuncs.drop i = subFuncs →
      r.toList = entries.flatMap CodeEntry.rawBytes ++ rest →
      ∃ r',
        decodeCodeEntries types (allFuncs.map WFunc.typeIdx) (canonicalFnExports allFuncs)
          entries.length i r usedNames funcsRev [] = .ok (funcsRev.reverse ++ subFuncs, r') ∧
        decodeRawCodeEntries types (allFuncs.map WFunc.typeIdx) (canonicalFnExports allFuncs)
          entries.length i r usedNames (funcsRev.map WFunc.toRawExported) [] =
          .ok ((funcsRev.reverse ++ subFuncs).map WFunc.toRawExported, r') ∧
        r'.toList = rest
  | [], [], _, r, rest, _, funcsRev, .nil, _, hr => by
    simp only [List.flatMap_nil, List.nil_append] at hr
    exact ⟨r, by dsimp only [List.length_nil, decodeCodeEntries, List.reverse_nil],
      by dsimp only [List.length_nil, decodeRawCodeEntries, List.reverse_nil]
         rw [List.append_nil, List.append_nil, List.map_reverse], hr⟩
  | e :: es, wf :: wfs, i, r, rest, usedNames, funcsRev, .cons hok hrest, hdrop, hr => by
    rcases hok with ⟨hlenDec, hbodyLen, hlt32, hbodyDec⟩
    have hi : i < allFuncs.length := by
      have hpos : 0 < (allFuncs.drop i).length := by rw [hdrop]; simp
      rw [List.length_drop] at hpos; omega
    have hgetAll : allFuncs[i] = wf := by
      have h0 := List.getElem_drop (xs := allFuncs) (i := i) (j := 0) (h := by simp; omega)
      simp only [Nat.add_zero] at h0; exact h0.symm.trans (by simp [hdrop])
    have hdropNext : allFuncs.drop (i + 1) = wfs := by
      have hstep := List.drop_eq_getElem_cons (l := allFuncs) (i := i) hi
      rw [hdrop] at hstep; exact (List.cons.inj hstep).2.symm
    let suf := e.bodyBytes ++ (es.flatMap CodeEntry.rawBytes ++ rest)
    have hr' : r.toList = e.lenBytes ++ suf := by
      simpa [suf, CodeEntry.rawBytes, List.flatMap_cons, List.append_assoc] using hr
    obtain ⟨r1, hr1, htl1, hb1, hpos1⟩ := decodeU32_of_list hr'
      (by simpa using decodeU32L_append (suf := suf) hlenDec)
    have huNat : (UInt32.ofNat e.bodyLen).toNat = e.bodyBytes.length := by
      rw [hbodyLen, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt32]
    obtain ⟨hrb, htl2, _⟩ := Reader.readBytes_of_toList (by rw [hb1]; exact hpos1) htl1
    have hrb' : r1.readBytes (UInt32.ofNat e.bodyLen).toNat =
        .ok (⟨e.bodyBytes.toArray⟩, { r1 with pos := r1.pos + e.bodyBytes.length }) := by
      rw [huNat]; exact hrb
    have hfb := decodeFuncBody_of_list (fnIdx := i) hbodyLen hbodyDec
    have htIdx : (allFuncs.map WFunc.typeIdx)[i]?.getD 0 = wf.typeIdx := by simp [hi, hgetAll]
    have hexp : ((canonicalFnExports allFuncs).filter (·.1 == i)).map (·.2) = [wf.name] := by
      simpa [hgetAll] using canonicalFnExports_filter allFuncs hi
    obtain ⟨rEnd, hCore, hRaw, htlEnd⟩ := decodeCodeEntries_sim types allFuncs es wfs (i + 1)
      { r1 with pos := r1.pos + e.bodyBytes.length } rest usedNames (wf :: funcsRev)
      hrest hdropNext htl2
    have hwfEq : (⟨wf.name, wf.typeIdx, wf.locals, wf.body⟩ : WFunc) = wf := by cases wf; rfl
    refine ⟨rEnd, ?_, ?_, htlEnd⟩
    · dsimp only [List.length_cons, decodeCodeEntries, Bind.bind, Except.bind]
      rw [hr1]; dsimp only [Except.bind]; rw [hrb']; dsimp only [Except.bind]
      rw [hfb]; dsimp only [Except.bind]; rw [htIdx, hexp]
      dsimp only [mkExportAliases, List.map_nil, List.reverse_nil, List.nil_append]
      rw [hwfEq]; simpa [List.reverse_cons, List.append_assoc] using hCore
    · dsimp only [List.length_cons, decodeRawCodeEntries, Bind.bind, Except.bind]
      rw [hr1]; dsimp only [Except.bind]; rw [hrb']; dsimp only [Except.bind]
      rw [decodeFuncBody_toRaw hfb]; dsimp only [Except.bind]; rw [htIdx, hexp]
      dsimp only [mkRawExportAliases, List.map_nil, List.reverse_nil, List.nil_append]
      simpa [WFunc.toRawExported, List.reverse_cons, List.append_assoc, List.map_append] using hRaw

public theorem decodeCodeSection_of_entries {types : List WFuncTy} {funcs : List WFunc}
    {countBytes : List UInt8} {entries : List CodeEntry}
    (hcnt : decodeU32L countBytes = .ok (UInt32.ofNat funcs.length, []))
    (hcntLt : funcs.length < 2 ^ 32) (hshard : CodeShardOk entries funcs) :
    let payload := countBytes ++ entries.flatMap CodeEntry.rawBytes
    decodeCodeSection ⟨⟨payload.toArray⟩, 0⟩ funcs.length types (funcs.map WFunc.typeIdx)
        (canonicalFnExports funcs) = .ok funcs ∧
    decodeRawCodeSection ⟨⟨payload.toArray⟩, 0⟩ funcs.length types (funcs.map WFunc.typeIdx)
        (canonicalFnExports funcs) = .ok (funcs.map WFunc.toRawExported) := by
  intro payload
  obtain ⟨r1, hr1, htl1, _, _⟩ := decodeU32_of_list (Reader.toList_of_zero payload)
    (by simpa using decodeU32L_append (suf := entries.flatMap CodeEntry.rawBytes) hcnt)
  have hcntNat : (UInt32.ofNat funcs.length).toNat = funcs.length := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hcntLt]
  obtain ⟨rEnd, hCore, hRaw, htlEnd⟩ := decodeCodeEntries_sim types funcs entries funcs 0 r1 []
    ((canonicalFnExports funcs).foldl (fun s x => s.insert x.2) StrSet.empty) []
    hshard (by simp) (by simpa using htl1)
  have hemp := Reader.ensureEmpty_of_toList "code section" htlEnd
  rw [hshard.length_eq] at hCore hRaw
  simp only [List.map_nil, List.reverse_nil, List.nil_append] at hCore hRaw
  constructor <;> (
    dsimp only [decodeCodeSection, decodeRawCodeSection, Bind.bind, Except.bind]
    rw [hr1]; dsimp only [Except.bind]
    rw [hcntNat, bne_self_eq_false, ite_eq_right Bool.false_ne_true])
  · rw [hCore]; dsimp only [Except.bind]; rw [hemp]
  · rw [hRaw]; dsimp only [Except.bind]; rw [hemp]

/-- Standard 8-byte WebAssembly binary header (`\0asm\x01\x00\x00\x00`). -/
@[expose] public def wasmHeaderBytes : List UInt8 :=
  [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00]

/-- Frame one WebAssembly section: `secId :: (lenBytes ++ payload)`. -/
@[expose] public def frameSection (secId : UInt8) (lenBytes payload : List UInt8) : List UInt8 :=
  secId :: (lenBytes ++ payload)

private theorem peel_wasm_header (body : List UInt8) :
    let bs : ByteArray := ⟨(wasmHeaderBytes ++ body).toArray⟩
    ¬(bs.size < 8) ∧ bs.extract 0 4 = ⟨#[0x00, 0x61, 0x73, 0x6D]⟩ ∧
      bs.extract 4 8 = ⟨#[0x01, 0x00, 0x00, 0x00]⟩ ∧ (Reader.mk bs 8).toList = body := by
  intro bs; have hbsList : bs.data.toList = wasmHeaderBytes ++ body := rfl
  have hbsGe8 : ¬(bs.size < 8) := by
    rw [ByteArray.size, Array.size_eq_length_toList, hbsList, List.length_append]
    simp [wasmHeaderBytes]
  have hext : ∀ (b e : Nat) (xs : List UInt8),
      ((wasmHeaderBytes ++ body).drop b).take (e - b) = xs → bs.extract b e = ⟨xs.toArray⟩ := by
    intro b e xs hx; cases hba : bs.extract b e with
    | mk arr =>
      congr 1; apply Array.ext'
      rw [show arr.toList = (bs.extract b e).data.toList by rw [hba],
        byteArray_extract_toList, hbsList, hx]
  exact ⟨hbsGe8, hext 0 4 _ rfl, hext 4 8 _ rfl, by dsimp only [Reader.toList]; rw [hbsList]; rfl⟩

private structure PeeledSec (bs : ByteArray) (secId : UInt8) (payload : List UInt8)
    (r rNext : Reader) : Prop where
  hlt : r.pos < bs.size
  reads : ∃ r1 r2, r.readU8 = .ok (secId, r1) ∧
    decodeU32 r1 = .ok (UInt32.ofNat payload.length, r2) ∧
    r2.readBytes (UInt32.ofNat payload.length).toNat = .ok (⟨payload.toArray⟩, rNext)
  hbytes : rNext.bytes = bs

private theorem peel_section {bs : ByteArray} {r : Reader} {secId : UInt8}
    {lenBytes payload rest : List UInt8} (hb : r.bytes = bs)
    (hr : r.toList = frameSection secId lenBytes payload ++ rest)
    (hlen : decodeU32L lenBytes = .ok (UInt32.ofNat payload.length, []))
    (hlt32 : payload.length < 2 ^ 32) :
    ∃ rNext, PeeledSec bs secId payload r rNext ∧ rNext.toList = rest := by
  have hr' : r.toList = secId :: (lenBytes ++ (payload ++ rest)) := by
    simpa [frameSection, List.cons_append, List.append_assoc] using hr
  have hlt : r.pos < bs.size := by
    have hpos : 0 < r.toList.length := by rw [hr']; simp
    rw [← Reader.remaining_eq_toList_length, Reader.remaining, hb] at hpos; omega
  obtain ⟨hr0, htl1, _⟩ := Reader.readU8_of_toList hr'
  obtain ⟨r2, hr2, htl2, hb2, hpos2⟩ := decodeU32_of_list htl1
    (by simpa using decodeU32L_append (suf := payload ++ rest) hlen)
  have hlenNat : (UInt32.ofNat payload.length).toNat = payload.length := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt32]
  obtain ⟨hrb, htl3, _⟩ := Reader.readBytes_of_toList (by rw [hb2]; exact hpos2) htl2
  exact ⟨{ r2 with pos := r2.pos + payload.length },
    ⟨hlt, ⟨_, r2, hr0, hr2, by rw [hlenNat]; exact hrb⟩, hb2.trans hb⟩, htl3⟩

private structure Sections5Proof (bs : ByteArray) (types : List WFuncTy) (funcs : List WFunc)
    (memory : Option WMemSpec) (p1 p3 p5 p7 p10 : List UInt8) (r1 r3 r5 r7 r10 : Reader) :
    Prop where
  s1 : PeeledSec bs 1 p1 ⟨bs, 8⟩ r1
  s3 : PeeledSec bs 3 p3 r1 r3
  s5 : PeeledSec bs 5 p5 r3 r5
  s7 : PeeledSec bs 7 p7 r5 r7
  s10 : PeeledSec bs 10 p10 r7 r10
  hEnd : ¬(r10.pos < bs.size)
  hsec1 : decodeTypeSection ⟨⟨p1.toArray⟩, 0⟩ = .ok types
  hsec3 : decodeFuncSection ⟨⟨p3.toArray⟩, 0⟩ = .ok (funcs.map WFunc.typeIdx)
  hsec5 : decodeMemorySection ⟨⟨p5.toArray⟩, 0⟩ = .ok memory
  hsec7 : decodeExportSectionChecked (funcs.map WFunc.typeIdx).length 0
    (if memory.isSome then 1 else 0) 0 ⟨⟨p7.toArray⟩, 0⟩ = .ok (canonicalFnExports funcs)
  hsec10Core : decodeCodeSection ⟨⟨p10.toArray⟩, 0⟩ (funcs.map WFunc.typeIdx).length types
    (funcs.map WFunc.typeIdx) (canonicalFnExports funcs) = .ok funcs
  hsec10Raw : decodeRawCodeSection ⟨⟨p10.toArray⟩, 0⟩ (funcs.map WFunc.typeIdx).length types
    (funcs.map WFunc.typeIdx) (canonicalFnExports funcs) = .ok (funcs.map WFunc.toRawExported)

private theorem peel_sec_eq {α : Type} {bs : ByteArray} {secId : UInt8} {p : List UInt8}
    {r rNext : Reader} (s : PeeledSec bs secId p r rNext)
    {k : (UInt8 × Reader) → (UInt32 × Reader) → (ByteArray × Reader) → Except String α}
    {e res : Except String α}
    (hk : ∀ r1 r2, k (secId, r1) (UInt32.ofNat p.length, r2) (⟨p.toArray⟩, rNext) = res) :
    (if r.pos < bs.size then
       Bind.bind r.readU8 fun a => Bind.bind (decodeU32 a.2) fun b =>
         Bind.bind (b.2.readBytes b.1.toNat) fun c => k a b c
     else e) = res := by
  obtain ⟨r1, r2, hu, hl, hb⟩ := s.reads
  rw [ite_eq_left s.hlt, hu]; dsimp only [Bind.bind, Except.bind]
  rw [hl]; dsimp only [Bind.bind, Except.bind]; rw [hb]; exact hk r1 r2

local macro "core_step " s:term " , " d:term " , " h:term : tactic =>
  `(tactic| (dsimp only [decodeCoreSectionsLoop]; refine peel_sec_eq $s fun _ _ => ?_;
             change Except.bind $d _ = _; rw [$h:term]; rfl))

local macro "raw_step " s:term " , " d:term " , " h:term : tactic =>
  `(tactic| (dsimp only [decodeRawSectionsLoop]; refine peel_sec_eq $s fun _ _ => ?_;
             change Except.bind $d _ = _; rw [$h:term]; rfl))

private theorem decodeCoreSections5_ok {bs : ByteArray} {types : List WFuncTy} {funcs : List WFunc}
    {memory : Option WMemSpec} {p1 p3 p5 p7 p10 : List UInt8} {r1 r3 r5 r7 r10 : Reader}
    (sp : Sections5Proof bs types funcs memory p1 p3 p5 p7 p10 r1 r3 r5 r7 r10) (fuel : Nat) :
    decodeCoreSectionsLoop bs (fuel + 5) ⟨bs, 8⟩ {} =
      .ok { types := types, funcs := funcs, memory := memory, globals := [], dataSegs := [] } := by
  let tis := funcs.map WFunc.typeIdx; let exps := canonicalFnExports funcs
  let a1 : CoreSecAcc := { lastRank := 1, types := types }
  let a3 : CoreSecAcc := { a1 with lastRank := 3, typeIndices := tis }
  let a5 : CoreSecAcc := { a3 with lastRank := 5, memory := memory }
  let a7 : CoreSecAcc := { a5 with lastRank := 7, fnExports := exps }
  let a10 : CoreSecAcc := { a7 with lastRank := 11, funcs := funcs, seenCode := true }
  have s1 (f) : decodeCoreSectionsLoop bs (f + 1) ⟨bs, 8⟩ {} = decodeCoreSectionsLoop bs f r1 a1 :=
    by core_step sp.s1, decodeTypeSection ⟨⟨p1.toArray⟩, 0⟩, sp.hsec1
  have s3 (f) : decodeCoreSectionsLoop bs (f + 1) r1 a1 = decodeCoreSectionsLoop bs f r3 a3 :=
    by core_step sp.s3, decodeFuncSection ⟨⟨p3.toArray⟩, 0⟩, sp.hsec3
  have s5 (f) : decodeCoreSectionsLoop bs (f + 1) r3 a3 = decodeCoreSectionsLoop bs f r5 a5 :=
    by core_step sp.s5, decodeMemorySection ⟨⟨p5.toArray⟩, 0⟩, sp.hsec5
  have s7 (f) : decodeCoreSectionsLoop bs (f + 1) r5 a5 = decodeCoreSectionsLoop bs f r7 a7 := by
    core_step sp.s7, decodeExportSectionChecked tis.length 0
      (if memory.isSome then 1 else 0) 0 ⟨⟨p7.toArray⟩, 0⟩, sp.hsec7
  have s10 (f) : decodeCoreSectionsLoop bs (f + 1) r7 a7 = decodeCoreSectionsLoop bs f r10 a10 := by
    core_step sp.s10, decodeCodeSection ⟨⟨p10.toArray⟩, 0⟩ tis.length types tis exps, sp.hsec10Core
  rw [s1, s3, s5, s7, s10]
  cases fuel <;> (
    dsimp only [decodeCoreSectionsLoop]; rw [ite_eq_right sp.hEnd]
    change (if !tis.isEmpty && false then _ else Except.ok _) = _; rw [Bool.and_false]; rfl)

private theorem decodeRawSections5_ok {bs : ByteArray} {types : List WFuncTy} {funcs : List WFunc}
    {memory : Option WMemSpec} {p1 p3 p5 p7 p10 : List UInt8} {r1 r3 r5 r7 r10 : Reader}
    (sp : Sections5Proof bs types funcs memory p1 p3 p5 p7 p10 r1 r3 r5 r7 r10) (fuel : Nat) :
    decodeRawSectionsLoop bs (fuel + 5) ⟨bs, 8⟩ {} =
      .ok { types := types, funcs := funcs.map WFunc.toRawExported, memory := memory,
            globals := [], dataSegs := [] } := by
  let tis := funcs.map WFunc.typeIdx; let exps := canonicalFnExports funcs
  let a1 : RawSecAcc := { lastRank := 1, types := types }
  let a3 : RawSecAcc := { a1 with lastRank := 3, typeIndices := tis }
  let a5 : RawSecAcc := { a3 with lastRank := 5, memory := memory }
  let a7 : RawSecAcc := { a5 with lastRank := 7, fnExports := exps }
  let a10 : RawSecAcc :=
    { a7 with lastRank := 11, funcs := funcs.map WFunc.toRawExported, seenCode := true }
  have s1 (f) : decodeRawSectionsLoop bs (f + 1) ⟨bs, 8⟩ {} = decodeRawSectionsLoop bs f r1 a1 :=
    by raw_step sp.s1, decodeTypeSection ⟨⟨p1.toArray⟩, 0⟩, sp.hsec1
  have s3 (f) : decodeRawSectionsLoop bs (f + 1) r1 a1 = decodeRawSectionsLoop bs f r3 a3 :=
    by raw_step sp.s3, decodeFuncSection ⟨⟨p3.toArray⟩, 0⟩, sp.hsec3
  have s5 (f) : decodeRawSectionsLoop bs (f + 1) r3 a3 = decodeRawSectionsLoop bs f r5 a5 :=
    by raw_step sp.s5, decodeMemorySection ⟨⟨p5.toArray⟩, 0⟩, sp.hsec5
  have s7 (f) : decodeRawSectionsLoop bs (f + 1) r5 a5 = decodeRawSectionsLoop bs f r7 a7 := by
    raw_step sp.s7, decodeExportSectionChecked tis.length 0
      (if memory.isSome then 1 else 0) 0 ⟨⟨p7.toArray⟩, 0⟩, sp.hsec7
  have s10 (f) : decodeRawSectionsLoop bs (f + 1) r7 a7 = decodeRawSectionsLoop bs f r10 a10 := by
    raw_step sp.s10, decodeRawCodeSection ⟨⟨p10.toArray⟩, 0⟩ tis.length types tis exps, sp.hsec10Raw
  rw [s1, s3, s5, s7, s10]
  cases fuel <;> (
    dsimp only [decodeRawSectionsLoop]; rw [ite_eq_right sp.hEnd]
    change (if !tis.isEmpty && false then _ else Except.ok _) = _; rw [Bool.and_false]; rfl)

/-- Assemble a standard 5-section core WebAssembly binary (`Type`, `Func`, `Memory`, `Export`,
`Code`) and prove simultaneously that BOTH `decodeWasmBytes` and `decodeRawWasmBytes` decode it
to the exact target module in `O(1)` section-peeling steps. -/
public theorem decodeCoreAndRaw_of_sections5
    {types : List WFuncTy} {funcs : List WFunc} {memory : Option WMemSpec}
    {l1 p1 l3 p3 l5 p5 l7 p7 l10 countBytes : List UInt8} {entries : List CodeEntry}
    (hl1 : decodeU32L l1 = .ok (UInt32.ofNat p1.length, [])) (hp1Lt : p1.length < 2 ^ 32)
    (hl3 : decodeU32L l3 = .ok (UInt32.ofNat p3.length, [])) (hp3Lt : p3.length < 2 ^ 32)
    (hl5 : decodeU32L l5 = .ok (UInt32.ofNat p5.length, [])) (hp5Lt : p5.length < 2 ^ 32)
    (hl7 : decodeU32L l7 = .ok (UInt32.ofNat p7.length, [])) (hp7Lt : p7.length < 2 ^ 32)
    (hcnt : decodeU32L countBytes = .ok (UInt32.ofNat funcs.length, []))
    (hcntLt : funcs.length < 2 ^ 32)
    (hl10 : decodeU32L l10 =
      .ok (UInt32.ofNat (countBytes ++ entries.flatMap CodeEntry.rawBytes).length, []))
    (hp10Lt : (countBytes ++ entries.flatMap CodeEntry.rawBytes).length < 2 ^ 32)
    (hsec1 : decodeTypeSection ⟨⟨p1.toArray⟩, 0⟩ = .ok types)
    (hsec3 : decodeFuncSection ⟨⟨p3.toArray⟩, 0⟩ = .ok (funcs.map WFunc.typeIdx))
    (hsec5 : decodeMemorySection ⟨⟨p5.toArray⟩, 0⟩ = .ok memory)
    (hsec7 : decodeExportSectionL funcs.length 0 (if memory.isSome then 1 else 0) 0 p7 =
      .ok (canonicalFnExports funcs))
    (hshard : CodeShardOk entries funcs) :
    let p10 := countBytes ++ entries.flatMap CodeEntry.rawBytes
    let bs : ByteArray :=
      ⟨(wasmHeaderBytes ++ frameSection 1 l1 p1 ++ frameSection 3 l3 p3 ++
        frameSection 5 l5 p5 ++ frameSection 7 l7 p7 ++ frameSection 10 l10 p10).toArray⟩
    decodeWasmBytes bs =
      .ok { types := types, funcs := funcs, memory := memory, globals := [], dataSegs := [] } ∧
    decodeRawWasmBytes bs =
      .ok { types := types, funcs := funcs.map WFunc.toRawExported, memory := memory,
            globals := [], dataSegs := [] } := by
  intro p10 bs
  let tail := frameSection 1 l1 p1 ++ (frameSection 3 l3 p3 ++ (frameSection 5 l5 p5 ++
    (frameSection 7 l7 p7 ++ (frameSection 10 l10 p10 ++ []))))
  have hbsEq : bs = ⟨(wasmHeaderBytes ++ tail).toArray⟩ := by
    simp only [bs, tail, List.append_assoc, List.append_nil]
  obtain ⟨hbsGe8, hmagic, hver, hr0⟩ := peel_wasm_header tail
  rw [← hbsEq] at hbsGe8 hmagic hver hr0
  obtain ⟨r1, s1, htl1⟩ := peel_section (bs := bs) rfl hr0 hl1 hp1Lt
  obtain ⟨r3, s3, htl3⟩ := peel_section s1.hbytes htl1 hl3 hp3Lt
  obtain ⟨r5, s5, htl5⟩ := peel_section s3.hbytes htl3 hl5 hp5Lt
  obtain ⟨r7, s7, htl7⟩ := peel_section s5.hbytes htl5 hl7 hp7Lt
  obtain ⟨r10, s10, htl10⟩ := peel_section s7.hbytes htl7 hl10 hp10Lt
  have hEnd : ¬(r10.pos < bs.size) := by
    have hrem := Reader.remaining_eq_toList_length r10
    dsimp only [Reader.remaining] at hrem; rw [htl10, List.length_nil, s10.hbytes] at hrem; omega
  obtain ⟨hsec10Core, hsec10Raw⟩ := decodeCodeSection_of_entries (types := types) hcnt hcntLt hshard
  have hlenMap : (funcs.map WFunc.typeIdx).length = funcs.length := List.length_map _
  let sp : Sections5Proof bs types funcs memory p1 p3 p5 p7 p10 r1 r3 r5 r7 r10 :=
    ⟨s1, s3, s5, s7, s10, hEnd, hsec1, hsec3, hsec5,
      by rw [hlenMap]; exact decodeExportSection_of_list hsec7,
      by rw [hlenMap]; exact hsec10Core, by rw [hlenMap]; exact hsec10Raw⟩
  have hfuel : bs.size + 100 = (bs.size + 95) + 5 := by omega
  constructor <;> (
    dsimp only [decodeWasmBytes, decodeCoreSections, decodeRawWasmBytes, Bind.bind, Except.bind,
      Except.map]
    rw [ite_eq_right hbsGe8, hmagic, bne_self_eq_false, ite_eq_right Bool.false_ne_true, hver,
      bne_self_eq_false, ite_eq_right Bool.false_ne_true, hfuel])
  · rw [decodeCoreSections5_ok sp _]
  · rw [decodeRawSections5_ok sp _]

/-! ## 7. Core-to-Normalizer Bridge (`decodeNormalizeWasm_of_core`) -/

/-- Canonical pass-through `WNormConfig` for already-normalized core Wasm modules (`auxBytes = 0`,
`inlineRounds = 0`, `resetSpOnExportedEntry = false`). -/
@[expose] public def coreNormCfg : WNormConfig :=
  { isolatedState := false, inlineRounds := 0, resetSpOnExportedEntry := false }

mutual
/-- Check that a core instruction has no `global.get`, no `.func` block type, and all direct call
targets `< numFuncs`. -/
@[expose] public def coreInstrNormClean (numFuncs : Nat) : WInstr → Bool
  | .block (.func _) _ | .loop (.func _) _ | .if_ (.func _) _ _ => false
  | .block _ body | .loop _ body => coreSeqNormClean numFuncs body
  | .if_ _ tb eb => coreSeqNormClean numFuncs tb && coreSeqNormClean numFuncs eb
  | .global_get _ => false
  | .call idx => idx < numFuncs
  | _ => true

@[expose] public def coreSeqNormClean (numFuncs : Nat) : List WInstr → Bool
  | [] => true
  | i :: rest => coreInstrNormClean numFuncs i && coreSeqNormClean numFuncs rest
end

/-- Check that every function type in `types` has `params.length ≤ maxWasmParams`. -/
@[expose] public def checkTypesParamsLe (types : List WFuncTy) : Bool :=
  types.all fun ft => decide (ft.params.length ≤ maxWasmParams)

/-- Check that every function in `funcs` has `typeIdx < numTypes`. -/
@[expose] public def checkFuncTypeIdxs (numTypes : Nat) (funcs : List WFunc) : Bool :=
  funcs.all fun f => decide (f.typeIdx < numTypes)

/-- Structurally recursive signature-interning loop over a list of type indices. -/
@[expose] public def internTypeIdxsLoop (rawTypes : Array WFuncTy) :
    List Nat → Array WFuncTy → Array Nat → Array WFuncTy × Array Nat
  | [], typesArr, fnIdxs => (typesArr, fnIdxs)
  | ti :: rest, typesArr, fnIdxs =>
    let origFt := rawTypes[ti]!
    let truncFt : WFuncTy :=
      { params := origFt.params.take maxWasmParams, results := origFt.results }
    let (newTi, t') := internFuncTy typesArr truncFt
    internTypeIdxsLoop rawTypes rest t' (fnIdxs.push newTi)

/-- Check that `types` are already interned in exact first-use order by `typeIdxs` (with every
function having `params.length ≤ maxWasmParams`). -/
@[expose] public def checkTypesInternFixed (types : List WFuncTy) (typeIdxs : List Nat) : Bool :=
  let rawTypes := types.toArray
  let (typesArr, fnIdxs) := internTypeIdxsLoop rawTypes typeIdxs #[] #[]
  typesArr == rawTypes && fnIdxs == typeIdxs.toArray

mutual
private theorem scanRawSeq_of_coreClean (fnParams : Array (List WValTy))
    (hAllLe : ∀ k, (hk : k < fnParams.size) → fnParams[k].length ≤ maxWasmParams) :
    ∀ (ins : List WInstr) (called : NatSet), coreSeqNormClean fnParams.size ins = true →
      ∃ called', scanRawSeq #[] fnParams maxWasmParams (ins.map WInstr.toRaw) {} called =
        .ok ({}, called')
  | [], called, _ => ⟨called, rfl⟩
  | i :: rest, called, hclean => by
    obtain ⟨h1c, h2c⟩ := Bool.and_eq_true_iff.mp hclean
    obtain ⟨c1, h1⟩ := scanRawInstr_of_coreClean fnParams hAllLe i called h1c
    obtain ⟨c2, h2⟩ := scanRawSeq_of_coreClean fnParams hAllLe rest c1 h2c
    exact ⟨c2, by
      rw [List.map_cons]; dsimp only [scanRawSeq, Bind.bind, Except.bind]; rw [h1]; exact h2⟩

private theorem scanRawInstr_of_coreClean (fnParams : Array (List WValTy))
    (hAllLe : ∀ k, (hk : k < fnParams.size) → fnParams[k].length ≤ maxWasmParams)
    (i : WInstr) (called : NatSet) (hclean : coreInstrNormClean fnParams.size i = true) :
    ∃ called', scanRawInstr #[] fnParams maxWasmParams i.toRaw {} called = .ok ({}, called') := by
  cases i with
  | block bt body => cases bt with
    | func _ => cases hclean
    | empty | val _ | inline _ =>
      rw [toRaw_block]; exact scanRawSeq_of_coreClean fnParams hAllLe body called hclean
  | loop bt body => cases bt with
    | func _ => cases hclean
    | empty | val _ | inline _ =>
      rw [toRaw_loop]; exact scanRawSeq_of_coreClean fnParams hAllLe body called hclean
  | if_ bt tb eb => cases bt with
    | func _ => cases hclean
    | empty | val _ | inline _ =>
      obtain ⟨h1c, h2c⟩ := Bool.and_eq_true_iff.mp hclean
      obtain ⟨c1, h1⟩ := scanRawSeq_of_coreClean fnParams hAllLe tb called h1c
      obtain ⟨c2, h2⟩ := scanRawSeq_of_coreClean fnParams hAllLe eb c1 h2c
      exact ⟨c2, by
        rw [toRaw_if]; dsimp only [scanRawInstr, Bind.bind, Except.bind]; rw [h1]; exact h2⟩
  | global_get _ => cases hclean
  | call idx =>
    have hlt : idx < fnParams.size := of_decide_eq_true hclean
    refine ⟨called.insert idx, ?_⟩
    change scanRawInstr #[] fnParams maxWasmParams (.leaf (.call idx)) {} called = _
    dsimp only [scanRawInstr]; rw [Array.getElem?_eq_getElem hlt]; dsimp only
    rw [ite_eq_left (hAllLe idx hlt)]
  | _ => exact ⟨called, rfl⟩
end

mutual
private theorem rewriteRawSeq_of_coreClean (ctx : FnRewriteCtx) (hshift : ctx.fnShift = 0)
    (hAllLe : ∀ k, (hk : k < ctx.fnParams.size) → ctx.fnParams[k].length ≤ ctx.cfg.maxParams) :
    ∀ (ins : List WInstr) (acc : Array WInstr) (typesArr : Array WFuncTy),
      coreSeqNormClean ctx.fnParams.size ins = true →
      rewriteRawSeq ctx (ins.map WInstr.toRaw) acc typesArr = .ok (acc ++ ins.toArray, typesArr)
  | [], acc, typesArr, _ => by
    rw [List.map_nil]; dsimp only [rewriteRawSeq]; rw [Array.append_empty]
  | i :: rest, acc, typesArr, hclean => by
    obtain ⟨h1c, h2c⟩ := Bool.and_eq_true_iff.mp hclean
    have h1 := rewriteRawInstr_of_coreClean ctx hshift hAllLe i acc typesArr h1c
    have h2 := rewriteRawSeq_of_coreClean ctx hshift hAllLe rest (acc.push i) typesArr h2c
    rw [List.map_cons]; dsimp only [rewriteRawSeq, Bind.bind, Except.bind]
    rw [h1]; dsimp only [Except.bind]; rw [h2]; congr 1; congr 1; apply Array.ext'; simp

private theorem rewriteRawInstr_of_coreClean (ctx : FnRewriteCtx) (hshift : ctx.fnShift = 0)
    (hAllLe : ∀ k, (hk : k < ctx.fnParams.size) → ctx.fnParams[k].length ≤ ctx.cfg.maxParams)
    (i : WInstr) (acc : Array WInstr) (typesArr : Array WFuncTy)
    (hclean : coreInstrNormClean ctx.fnParams.size i = true) :
    rewriteRawInstr ctx i.toRaw acc typesArr = .ok (acc.push i, typesArr) := by
  cases i with
  | block bt body => cases bt with
    | func _ => cases hclean
    | empty | val _ | inline _ =>
      rw [toRaw_block]; dsimp only [rewriteRawInstr, remapBlockTy, Bind.bind, Except.bind]
      rw [rewriteRawSeq_of_coreClean ctx hshift hAllLe body #[] typesArr hclean]
      dsimp only [Except.bind]; rw [Array.empty_append, List.toList_toArray]
  | loop bt body => cases bt with
    | func _ => cases hclean
    | empty | val _ | inline _ =>
      rw [toRaw_loop]; dsimp only [rewriteRawInstr, remapBlockTy, Bind.bind, Except.bind]
      rw [rewriteRawSeq_of_coreClean ctx hshift hAllLe body #[] typesArr hclean]
      dsimp only [Except.bind]; rw [Array.empty_append, List.toList_toArray]
  | if_ bt tb eb => cases bt with
    | func _ => cases hclean
    | empty | val _ | inline _ =>
      obtain ⟨h1c, h2c⟩ := Bool.and_eq_true_iff.mp hclean
      rw [toRaw_if]; dsimp only [rewriteRawInstr, remapBlockTy, Bind.bind, Except.bind]
      rw [rewriteRawSeq_of_coreClean ctx hshift hAllLe tb #[] typesArr h1c]
      dsimp only [Except.bind]
      rw [rewriteRawSeq_of_coreClean ctx hshift hAllLe eb #[] typesArr h2c]
      dsimp only [Except.bind]
      rw [Array.empty_append, Array.empty_append, List.toList_toArray, List.toList_toArray]
  | global_get _ => cases hclean
  | call idx =>
    have hlt : idx < ctx.fnParams.size := of_decide_eq_true hclean
    change rewriteRawInstr ctx (.leaf (.call idx)) acc typesArr = _
    dsimp only [rewriteRawInstr]; rw [Array.getElem?_eq_getElem hlt]; dsimp only
    rw [ite_eq_left (hAllLe idx hlt), hshift, Nat.add_zero]
  | _ => rfl
end

private theorem collectFnParamsLoop_of_core (rawTypes : Array WFuncTy)
    (hTyLe : ∀ k, (hk : k < rawTypes.size) → rawTypes[k].params.length ≤ maxWasmParams) :
    ∀ (fs : List WFunc) (base : Nat) (acc : Array (List WValTy)),
      (∀ f ∈ fs, f.typeIdx < rawTypes.size) →
      collectFnParamsLoop rawTypes maxWasmParams (fs.map WFunc.toRawExported) base acc false =
        .ok (acc ++ (fs.map fun f => rawTypes[f.typeIdx]!.params).toArray, false)
  | [], _, acc, _ => by
    rw [List.map_nil]; dsimp only [collectFnParamsLoop]; rw [List.map_nil, Array.append_empty]
  | f :: fs, base, acc, hvalid => by
    have hf : f.typeIdx < rawTypes.size := hvalid f (by simp)
    have hnotGt : decide (rawTypes[f.typeIdx].params.length > maxWasmParams) = false := by
      have := hTyLe f.typeIdx hf; simp only [decide_eq_false_iff_not]; omega
    have ih := collectFnParamsLoop_of_core rawTypes hTyLe fs (base + 1)
      (acc.push rawTypes[f.typeIdx].params) (fun g hg => hvalid g (by simp [hg]))
    rw [List.map_cons]; dsimp only [collectFnParamsLoop, WFunc.toRawExported]
    rw [Array.getElem?_eq_getElem hf]; dsimp only
    rw [hnotGt, Bool.false_or, ih, List.map_cons, getElem!_pos rawTypes f.typeIdx hf]
    congr 1; congr 1; apply Array.ext'
    simp only [Array.toList_append, Array.toList_push, List.append_assoc, List.singleton_append]

private theorem scanFuncsLoop_of_core (fnParams : Array (List WValTy))
    (hAllLe : ∀ k, (hk : k < fnParams.size) → fnParams[k].length ≤ maxWasmParams) :
    ∀ (fs : List WFunc) (statsAcc : Array FnNormStats) (called : NatSet),
      (∀ f ∈ fs, coreSeqNormClean fnParams.size f.body = true) →
      ∃ calledEnd,
        scanFuncsLoop #[] fnParams maxWasmParams (fs.map WFunc.toRawExported) statsAcc called 0 =
          .ok (statsAcc ++ Array.replicate fs.length ({} : FnNormStats), calledEnd, 0)
  | [], statsAcc, called, _ => ⟨called, by
      rw [List.map_nil]; dsimp only [List.length_nil, scanFuncsLoop]
      rw [Array.replicate_zero, Array.append_empty]⟩
  | f :: fs, statsAcc, called, hclean => by
    obtain ⟨c1, h1⟩ := scanRawSeq_of_coreClean fnParams hAllLe f.body called (hclean f (by simp))
    obtain ⟨cEnd, ih⟩ := scanFuncsLoop_of_core fnParams hAllLe fs (statsAcc.push {}) c1
      (fun g hg => hclean g (by simp [hg]))
    refine ⟨cEnd, ?_⟩
    rw [List.map_cons]; dsimp only [scanFuncsLoop, WFunc.toRawExported, Bind.bind, Except.bind]
    rw [h1]; dsimp only [Except.bind]
    change scanFuncsLoop #[] fnParams maxWasmParams (fs.map WFunc.toRawExported)
      (statsAcc.push {}) c1 0 = _
    rw [ih]; congr 1; congr 1; apply Array.ext'
    simp only [Array.toList_append, Array.toList_push, Array.toList_replicate, List.length_cons,
      List.replicate_succ, List.append_assoc, List.singleton_append]

private theorem internFuncTypesLoop_eq_idxLoop (rawTypes : Array WFuncTy) :
    ∀ (fs : List WFunc) (typesAcc : Array WFuncTy) (idxAcc : Array Nat),
      internFuncTypesLoop rawTypes maxWasmParams (fs.map WFunc.toRawExported) typesAcc idxAcc =
        internTypeIdxsLoop rawTypes (fs.map WFunc.typeIdx) typesAcc idxAcc
  | [], _, _ => rfl
  | f :: fs, typesAcc, idxAcc => by
    rw [List.map_cons, List.map_cons]
    dsimp only [internFuncTypesLoop, internTypeIdxsLoop, WFunc.toRawExported]
    exact internFuncTypesLoop_eq_idxLoop rawTypes fs _ _

private theorem normFuncsLoop_of_core (rawTypes : Array WFuncTy)
    (fnParams : Array (List WValTy)) (calledFns : NatSet) (fnNewTypeIdxs : Array Nat)
    (statsArr : Array FnNormStats)
    (hAllLe : ∀ k, (hk : k < fnParams.size) → fnParams[k].length ≤ maxWasmParams) :
    ∀ (fs : List WFunc) (base : Nat) (typesArr : Array WFuncTy) (outAcc : Array WFunc),
      (∀ k, (hk : k < fs.length) →
        base + k < fnParams.size ∧ fnNewTypeIdxs[base + k]! = fs[k].typeIdx ∧
        statsArr[base + k]! = {} ∧ coreSeqNormClean fnParams.size fs[k].body = true) →
      normFuncsLoop coreNormCfg rawTypes fnParams #[] calledFns none false 0 none 0 0
        fnNewTypeIdxs statsArr (fs.map WFunc.toRawExported) base typesArr outAcc =
        .ok (typesArr, outAcc ++ fs.toArray)
  | [], _, typesArr, outAcc, _ => by
    rw [List.map_nil]; dsimp only [normFuncsLoop]; rw [Array.append_empty]
  | f :: fs, base, typesArr, outAcc, hall => by
    have h0 := hall 0 (by simp); simp only [Nat.add_zero, List.getElem_cons_zero] at h0
    rcases h0 with ⟨hbp, hti0, hst0, hcl0⟩
    have hspNil : (fnParams[base]!).drop maxWasmParams = [] :=
      List.drop_eq_nil_of_le (by rw [getElem!_pos fnParams base hbp]; exact hAllLe base hbp)
    have hnorm1 : normalizeOneFunc coreNormCfg rawTypes fnParams #[] calledFns
        none false 0 none 0 0 base f.toRawExported fnNewTypeIdxs[base]! statsArr[base]! typesArr =
        .ok (f, typesArr) := by
      rcases f with ⟨fnName, fnTIdx, fnLocs, fnBody⟩
      dsimp only [WFunc.toRawExported] at hti0 hcl0 ⊢
      let baseLoc := (fnParams[base]!).length + fnLocs.length
      let rwCtx : FnRewriteCtx :=
        { cfg := { isolatedState := false, inlineRounds := 0 }, rawTypes := rawTypes,
          fnParams := fnParams, globalLocs := #[], fnShift := 0, spTmpIdx := baseLoc,
          i64GlobTmpIdx := baseLoc, i32ArgBase := baseLoc, i64ArgBase := baseLoc,
          auxSpSlot? := none, auxStackBase := 0, auxStackTop := 0 }
      have hrw := rewriteRawSeq_of_coreClean rwCtx rfl hAllLe fnBody #[] typesArr hcl0
      dsimp only [normalizeOneFunc, coreNormCfg, Bind.bind, Except.bind]; rw [hti0, hst0, hspNil]
      change Except.bind (rewriteRawSeq rwCtx (fnBody.map WInstr.toRaw) #[] typesArr)
        (fun v => Except.ok (WFunc.mk fnName fnTIdx (fnLocs ++ []) v.1.toList, v.2)) = _
      rw [hrw]; dsimp only [Except.bind]
      rw [List.append_nil, Array.empty_append, List.toList_toArray]
    have ih := normFuncsLoop_of_core rawTypes fnParams calledFns fnNewTypeIdxs statsArr hAllLe
      fs (base + 1) typesArr (outAcc.push f) (fun k hk => by
        have hk' := hall (k + 1) (by simp; omega); simp only [List.getElem_cons_succ] at hk'
        rwa [← (show base + (k + 1) = base + 1 + k by omega)])
    rw [List.map_cons]; dsimp only [normFuncsLoop, Bind.bind, Except.bind]
    rw [hnorm1]; dsimp only [Except.bind]; rw [ih]; congr 1; congr 1; apply Array.ext'; simp

/-- Universal core-to-normalizer theorem: any clean core `WModule` (`globals = []`, `dataSegs = []`,
all types `≤ maxWasmParams` in first-use order, no `.func` block types / `global.get`, valid call
targets) passes through `normalizeRawModule coreNormCfg` identically. -/
public theorem normalizeRawModule_of_core {types : List WFuncTy} {funcs : List WFunc}
    {memory : Option WMemSpec}
    (hTyLe : checkTypesParamsLe types = true)
    (hIdxOk : checkFuncTypeIdxs types.length funcs = true)
    (hIntern : checkTypesInternFixed types (funcs.map WFunc.typeIdx) = true)
    (hClean : funcs.all (fun f => coreSeqNormClean funcs.length f.body) = true) :
    normalizeRawModule coreNormCfg
      { types := types, funcs := funcs.map WFunc.toRawExported, memory := memory,
        globals := [], dataSegs := [] } =
    .ok { types := types, funcs := funcs, memory := memory, globals := [], dataSegs := [] } := by
  let rawTypes := types.toArray
  let rawMod : RawWModule :=
    { types := types, funcs := funcs.map WFunc.toRawExported, memory := memory }
  have hTyLe' : ∀ k, (hk : k < rawTypes.size) → rawTypes[k].params.length ≤ maxWasmParams :=
    fun k hk => of_decide_eq_true (List.all_eq_true.mp hTyLe rawTypes[k] (by simp [rawTypes]))
  have hIdxValid : ∀ f ∈ funcs, f.typeIdx < rawTypes.size := fun f hf => by
    simpa [rawTypes] using of_decide_eq_true (List.all_eq_true.mp hIdxOk f hf)
  have hLoop1 := collectFnParamsLoop_of_core rawTypes hTyLe' funcs 0 #[] hIdxValid
  rw [Array.empty_append] at hLoop1
  let fnParamsArr : Array (List WValTy) := (funcs.map fun f => rawTypes[f.typeIdx]!.params).toArray
  have hfnParamsSize : fnParamsArr.size = funcs.length := by simp [fnParamsArr]
  have hAllLe : ∀ k, (hk : k < fnParamsArr.size) → fnParamsArr[k].length ≤ maxWasmParams := by
    intro k hk; have hk' : k < funcs.length := by simpa [hfnParamsSize] using hk
    have hti : funcs[k].typeIdx < rawTypes.size := hIdxValid funcs[k] (List.getElem_mem hk')
    have hget : fnParamsArr[k] = rawTypes[funcs[k].typeIdx]!.params := by simp [fnParamsArr]
    rw [hget, getElem!_pos rawTypes funcs[k].typeIdx hti]; exact hTyLe' funcs[k].typeIdx hti
  obtain ⟨calledEnd, hLoop2⟩ := scanFuncsLoop_of_core fnParamsArr hAllLe funcs #[] .empty
    (fun f hf => by rw [hfnParamsSize]; exact List.all_eq_true.mp hClean f hf)
  rw [Array.empty_append] at hLoop2
  have hInternEq :
      internFuncTypesLoop rawTypes maxWasmParams (funcs.map WFunc.toRawExported) #[] #[] =
      (rawTypes, (funcs.map WFunc.typeIdx).toArray) := by
    rw [internFuncTypesLoop_eq_idxLoop]; obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hIntern
    exact Prod.ext (beq_iff_eq.mp h1) (beq_iff_eq.mp h2)
  have hLoop4 := normFuncsLoop_of_core rawTypes fnParamsArr calledEnd
    (funcs.map WFunc.typeIdx).toArray (Array.replicate funcs.length {}) hAllLe
    funcs 0 rawTypes #[] (fun k hk => by
      simp only [Nat.zero_add]
      refine ⟨by simpa [hfnParamsSize] using hk,
        by rw [getElem!_pos _ k (by simp [hk])]; simp,
        by rw [getElem!_pos _ k (by simp [hk])]; simp,
        by rw [hfnParamsSize]; exact List.all_eq_true.mp hClean funcs[k] (List.getElem_mem hk)⟩)
  rw [Array.empty_append] at hLoop4
  have hPlan : planGlobalsAndSlots coreNormCfg rawMod false = .ok {} := rfl
  have hInl : (inlineRawModuleWithStats coreNormCfg rawMod).1 = rawMod := rfl
  have hBody : normalizeRawModuleBody coreNormCfg rawMod =
      .ok { types := types, funcs := funcs, memory := memory } := by
    dsimp only [normalizeRawModuleBody, coreNormCfg, Bind.bind, Except.bind]
    rw [ite_eq_right (by decide : ¬(maxWasmParams > maxWasmParams))]
    dsimp only [coreNormCfg] at hInl hPlan hLoop4
    rw [hInl]; dsimp only [rawMod]; rw [List.length_map, emp_cap, hLoop1]; dsimp only [Except.bind]
    rw [emp_cap]; dsimp only [fnParamsArr] at hLoop2 hLoop4
    rw [hLoop2]; dsimp only [Except.bind]; rw [Bool.false_and, ite_eq_right Bool.false_ne_true]
    rw [hPlan]; dsimp only [Except.bind]; rw [Bool.false_and, ite_eq_right Bool.false_ne_true]
    dsimp only [rawTypes] at hInternEq hLoop4 ⊢
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [emp_cap, hInternEq, emp_cap]; dsimp only; rw [hLoop4]
  dsimp only [normalizeRawModule]; rw [hBody]; rfl

/-- End-to-end 5-section binary provenance theorem: constructs BOTH `WasmCoreBinaryProv`
(`decodeAndLowerWasm_semScc`) AND `WasmBinaryGuestProv coreNormCfg`
(`decodeNormalizeAndLowerWasm_semScc` / `decodeNormalizeAndLowerWasm_state_semScc`) from
compositional per-section and sharded per-function proofs. -/
public theorem binaryProv_of_sections5
    {types : List WFuncTy} {funcs : List WFunc} {memory : Option WMemSpec}
    {l1 p1 l3 p3 l5 p5 l7 p7 l10 countBytes : List UInt8}
    {entries : List CodeEntry}
    (hl1 : decodeU32L l1 = .ok (UInt32.ofNat p1.length, [])) (hp1Lt : p1.length < 2 ^ 32)
    (hl3 : decodeU32L l3 = .ok (UInt32.ofNat p3.length, [])) (hp3Lt : p3.length < 2 ^ 32)
    (hl5 : decodeU32L l5 = .ok (UInt32.ofNat p5.length, [])) (hp5Lt : p5.length < 2 ^ 32)
    (hl7 : decodeU32L l7 = .ok (UInt32.ofNat p7.length, [])) (hp7Lt : p7.length < 2 ^ 32)
    (hcnt : decodeU32L countBytes = .ok (UInt32.ofNat funcs.length, []))
    (hcntLt : funcs.length < 2 ^ 32)
    (hl10 : decodeU32L l10 =
      .ok (UInt32.ofNat (countBytes ++ entries.flatMap CodeEntry.rawBytes).length, []))
    (hp10Lt : (countBytes ++ entries.flatMap CodeEntry.rawBytes).length < 2 ^ 32)
    (hsec1 : decodeTypeSection ⟨⟨p1.toArray⟩, 0⟩ = .ok types)
    (hsec3 : decodeFuncSection ⟨⟨p3.toArray⟩, 0⟩ = .ok (funcs.map WFunc.typeIdx))
    (hsec5 : decodeMemorySection ⟨⟨p5.toArray⟩, 0⟩ = .ok memory)
    (hsec7 : decodeExportSectionL funcs.length 0 (if memory.isSome then 1 else 0) 0 p7 =
      .ok (canonicalFnExports funcs))
    (hshard : CodeShardOk entries funcs)
    (hTyLe : checkTypesParamsLe types = true)
    (hIdxOk : checkFuncTypeIdxs types.length funcs = true)
    (hIntern : checkTypesInternFixed types (funcs.map WFunc.typeIdx) = true)
    (hClean : funcs.all (fun f => coreSeqNormClean funcs.length f.body) = true)
    (hval : validateModule
      { types := types, funcs := funcs, memory := memory, globals := [], dataSegs := [] } = true) :
    let p10 := countBytes ++ entries.flatMap CodeEntry.rawBytes
    let bs : ByteArray :=
      ⟨(wasmHeaderBytes ++ frameSection 1 l1 p1 ++ frameSection 3 l3 p3 ++
        frameSection 5 l5 p5 ++ frameSection 7 l7 p7 ++ frameSection 10 l10 p10).toArray⟩
    let wm : WModule :=
      { types := types, funcs := funcs, memory := memory, globals := [], dataSegs := [] }
    WasmCoreBinaryProv bs wm ∧ WasmBinaryGuestProv coreNormCfg bs wm := by
  intro p10 bs wm
  obtain ⟨hCore, hRaw⟩ := decodeCoreAndRaw_of_sections5 hl1 hp1Lt hl3 hp3Lt hl5 hp5Lt hl7 hp7Lt hcnt
    hcntLt hl10 hp10Lt hsec1 hsec3 hsec5 hsec7 hshard
  exact ⟨⟨hCore, hval⟩, ⟨by
    dsimp only [decodeNormalizeWasm, Bind.bind, Except.bind]; rw [hRaw]
    exact normalizeRawModule_of_core hTyLe hIdxOk hIntern hClean, hval⟩⟩

end LeanQbe.T.Wasm
