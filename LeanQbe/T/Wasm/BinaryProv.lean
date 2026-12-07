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
   Package kernel-checked decode + validation proofs and immediately derive universal `Env.semScc`
   (`decodeAndLowerWasm_semScc`, `decodeNormalizeAndLowerWasm_semScc`,
   `decodeNormalizeAndLowerWasm_state_semScc`), `ModuleOk`, and topological-order acyclicity
   (`lowerModule_order_checkAcyclic`) for `AriscaWasmShipped` and future Wasm-SFI solvers.
2. **Linear-Time `O(n)` `List UInt8` Stream Decoders (`decodeFuncBodyL`, `decodeExportSectionL`):**
   Proved sound against `Decode.lean`'s `Reader` decoder with zero `ByteArray.extract` or `O(n^2)`
   indexing in the kernel, enabling compositional per-function and per-section proofs over
   multi-hundred-function `.wasm` binaries in seconds.
3. **Core-to-Normalizer Bridge (`decodeNormalizeWasm_of_sections5`):**
   Lifts any 5-section core `.wasm` binary proof directly to `decodeNormalizeWasm coreNormCfg` and
   `decodeNormalizeAndLowerWasm_semScc`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Wasm

open LeanQbe.T

/-! ## 1. Reusable High-Level Binary Provenance Witnesses -/

/-- Kernel-checked `.wasm` binary provenance witness for a core `WModule` via `decodeWasmBytes`. -/
structure WasmCoreBinaryProv (bs : ByteArray) (wm : WModule) : Prop where
  decode_ok : decodeWasmBytes bs = .ok wm
  valid_ok : validateModule wm = true

theorem WasmCoreBinaryProv.auxBytes_zero {bs : ByteArray} {wm : WModule}
    (h : WasmCoreBinaryProv bs wm) : wm.auxBytes = 0 :=
  decodeWasmBytes_auxBytes h.decode_ok

theorem WasmCoreBinaryProv.decodeAndLower_ok {bs : ByteArray} {wm : WModule}
    (h : WasmCoreBinaryProv bs wm) :
    decodeAndLowerWasm bs = .ok (wm, lowerModule wm) := by
  simp only [decodeAndLowerWasm, h.decode_ok, h.valid_ok, ↓reduceIte]

theorem WasmCoreBinaryProv.semScc {bs : ByteArray} {wm : WModule}
    (h : WasmCoreBinaryProv bs wm) (Γext : Env) :
    ∀ i, Env.le (Env.restrict (WasmSandboxEnv wm i) ((lowerModule wm).fns.map Fn.sig))
      (Env.semScc (lowerModule wm) Γext) :=
  decodeAndLowerWasm_semScc h.decodeAndLower_ok Γext

theorem WasmCoreBinaryProv.moduleOk {bs : ByteArray} {wm : WModule}
    (h : WasmCoreBinaryProv bs wm) (hacyc : (lowerModule wm).checkAcyclic = true) :
    ModuleOk (WasmSandboxEnvAny wm) (lowerModule wm) :=
  lowerModule_moduleOk h.valid_ok h.auxBytes_zero hacyc

/-- Kernel-checked `.wasm` binary provenance witness via `decodeNormalizeAndLowerWasm` (supports
both `isolatedState = false` / `auxBytes = 0` and `isolatedState = true` / arbitrary `auxBytes`). -/
structure WasmBinaryGuestProv (cfg : WNormConfig) (bs : ByteArray) (wm : WModule) : Prop where
  decodeNorm_ok : decodeNormalizeWasm cfg bs = .ok wm
  valid_ok : validateModule wm = true

theorem WasmBinaryGuestProv.decodeNormalizeAndLower_ok {cfg : WNormConfig} {bs : ByteArray}
    {wm : WModule} (h : WasmBinaryGuestProv cfg bs wm) :
    decodeNormalizeAndLowerWasm cfg bs = .ok (wm, lowerModule wm) := by
  simp only [decodeNormalizeAndLowerWasm, h.decodeNorm_ok, h.valid_ok, ↓reduceIte]

theorem WasmBinaryGuestProv.auxBytes_of_false {cfg : WNormConfig} {bs : ByteArray} {wm : WModule}
    (h : WasmBinaryGuestProv cfg bs wm) (hiso : cfg.isolatedState = false) :
    wm.auxBytes = 0 :=
  decodeNormalizeWasm_auxBytes_of_false hiso h.decodeNorm_ok

theorem WasmBinaryGuestProv.state_semScc {cfg : WNormConfig} {bs : ByteArray} {wm : WModule}
    (h : WasmBinaryGuestProv cfg bs wm) (Γext : Env) :
    ∀ i, Env.le (Env.restrict (WasmSandboxStateEnv wm i) ((lowerModule wm).fns.map Fn.sig))
      (Env.semScc (lowerModule wm) Γext) :=
  decodeNormalizeAndLowerWasm_state_semScc h.decodeNormalizeAndLower_ok Γext

theorem WasmBinaryGuestProv.semScc {cfg : WNormConfig} {bs : ByteArray} {wm : WModule}
    (h : WasmBinaryGuestProv cfg bs wm) (haux : wm.auxBytes = 0) (Γext : Env) :
    ∀ i, Env.le (Env.restrict (WasmSandboxEnv wm i) ((lowerModule wm).fns.map Fn.sig))
      (Env.semScc (lowerModule wm) Γext) :=
  decodeNormalizeAndLowerWasm_semScc h.decodeNormalizeAndLower_ok haux Γext

theorem WasmBinaryGuestProv.semScc_false {cfg : WNormConfig} {bs : ByteArray} {wm : WModule}
    (h : WasmBinaryGuestProv cfg bs wm) (hiso : cfg.isolatedState = false) (Γext : Env) :
    ∀ i, Env.le (Env.restrict (WasmSandboxEnv wm i) ((lowerModule wm).fns.map Fn.sig))
      (Env.semScc (lowerModule wm) Γext) :=
  decodeNormalizeAndLowerWasm_semScc_false hiso h.decodeNormalizeAndLower_ok Γext

theorem WasmBinaryGuestProv.moduleOk {cfg : WNormConfig} {bs : ByteArray} {wm : WModule}
    (h : WasmBinaryGuestProv cfg bs wm) (haux : wm.auxBytes = 0)
    (hacyc : (lowerModule wm).checkAcyclic = true) :
    ModuleOk (WasmSandboxEnvAny wm) (lowerModule wm) :=
  lowerModule_moduleOk h.valid_ok haux hacyc

theorem WasmBinaryGuestProv.state_moduleOk {cfg : WNormConfig} {bs : ByteArray} {wm : WModule}
    (h : WasmBinaryGuestProv cfg bs wm) (hacyc : (lowerModule wm).checkAcyclic = true) :
    ModuleOk (WasmSandboxStateEnvAny wm) (lowerModule wm) :=
  lowerModule_state_moduleOk h.valid_ok hacyc

theorem WasmBinaryGuestProv.order_checkAcyclic {cfg : WNormConfig} {bs : ByteArray} {wm : WModule}
    (h : WasmBinaryGuestProv cfg bs wm) {order : List Nat} (hnd : order.Nodup)
    (hord : wasmOrderAcyclic wm order = true) :
    ({ fns := (order.filterMap (fun i => wm.funcs[i]?)).map (lowerFn wm),
       externs := [], exits := [] } : Module).checkAcyclic = true :=
  lowerModule_order_checkAcyclic h.valid_ok hnd hord

/-! ## 2. Compact 64-Bit Little-Endian Word Unpacking -/

/-- Unpack `k` low bytes (little-endian) from a `Nat` word. -/
@[expose] def unpackWord : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, w => UInt8.ofNat (w &&& 0xFF) :: unpackWord k (w >>> 8)

theorem unpackWord_length (k w : Nat) : (unpackWord k w).length = k := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih => simp [unpackWord, ih]

/-- Unpack `n` bytes from a list of 64-bit little-endian packed `Nat` words. -/
@[expose] def unpackWords : Nat → List Nat → List UInt8
  | _, [] => []
  | n, w :: ws =>
    if n ≤ 8 then unpackWord n w
    else unpackWord 8 w ++ unpackWords (n - 8) ws

theorem unpackWords_length : ∀ (n : Nat) (ws : List Nat),
    n ≤ 8 * ws.length → (unpackWords n ws).length = n
  | n, [], h => by
    have hn : n = 0 := by simp at h; omega
    subst hn; rfl
  | n, w :: ws, h => by
    simp only [unpackWords]
    split
    · exact unpackWord_length n w
    · rename_i hgt
      simp only [List.length_append, unpackWord_length]
      have hsub : n - 8 ≤ 8 * ws.length := by simp [List.length_cons] at h; omega
      have ih := unpackWords_length (n - 8) ws hsub
      omega

/-! ## 3. `Reader` Cursor Projection & Slice Lemmas -/

/-- Remaining unread bytes of a `Reader` as a `List UInt8`. -/
@[expose] def Reader.toList (r : Reader) : List UInt8 :=
  r.bytes.data.toList.drop r.pos

theorem Reader.remaining_eq_toList_length (r : Reader) : r.remaining = r.toList.length := by
  simp only [Reader.remaining, Reader.toList, ByteArray.size, Array.size_eq_length_toList,
    List.length_drop]

theorem Reader.toList_of_zero (xs : List UInt8) :
    (Reader.mk ⟨xs.toArray⟩ 0).toList = xs := by
  simp [Reader.toList]

theorem Reader.readU8_of_toList {r : Reader} {b : UInt8} {rest : List UInt8}
    (h : r.toList = b :: rest) :
    r.readU8 = .ok (b, { r with pos := r.pos + 1 }) ∧
      ({ r with pos := r.pos + 1 } : Reader).toList = rest ∧
      r.pos + 1 ≤ r.bytes.size := by
  cases r with
  | mk ba pos =>
    have hdrop : ba.data.toList.drop pos = b :: rest := h
    have hltL : pos < ba.data.toList.length := by
      have hpos : 0 < (ba.data.toList.drop pos).length := by rw [hdrop]; simp
      rw [List.length_drop] at hpos; omega
    have hszEq : ba.size = ba.data.toList.length := by
      rw [ByteArray.size, Array.size_eq_length_toList]
    have hlt : pos < ba.size := by omega
    have hstep := List.drop_eq_getElem_cons (l := ba.data.toList) (i := pos) hltL
    rw [hdrop] at hstep
    have hget : ba.data.toList[pos]'hltL = b := (List.cons.inj hstep).1.symm
    have hrest : ba.data.toList.drop (pos + 1) = rest := (List.cons.inj hstep).2.symm
    have hgetBang : ba.get! pos = b := by
      cases ba with
      | mk arr =>
        simp only [ByteArray.get!]
        have hltA : pos < arr.size := by rw [Array.size_eq_length_toList]; exact hltL
        rw [getElem!_pos arr pos hltA]
        exact (Array.getElem_toList (h := hltL)).symm.trans hget
    exact ⟨by simp [Reader.readU8, hlt, hgetBang], hrest, by dsimp only; omega⟩

private theorem byteArray_extract_toList (ba : ByteArray) (b e : Nat) :
    (ba.extract b e).data.toList = (ba.data.toList.drop b).take (e - b) := by
  rw [ByteArray.data_extract, Array.toList_extract]

theorem Reader.readBytes_of_toList {r : Reader} {xs rest : List UInt8}
    (hpos : r.pos ≤ r.bytes.size) (h : r.toList = xs ++ rest) :
    r.readBytes xs.length = .ok (⟨xs.toArray⟩, { r with pos := r.pos + xs.length }) ∧
      ({ r with pos := r.pos + xs.length } : Reader).toList = rest ∧
      r.pos + xs.length ≤ r.bytes.size := by
  cases r with
  | mk ba pos =>
    dsimp only at hpos ⊢
    have hdrop : ba.data.toList.drop pos = xs ++ rest := h
    have hszEq : ba.size = ba.data.toList.length := by
      rw [ByteArray.size, Array.size_eq_length_toList]
    have hlen : pos + xs.length ≤ ba.data.toList.length := by
      have h1 : xs.length ≤ (ba.data.toList.drop pos).length := by
        rw [hdrop, List.length_append]; omega
      rw [List.length_drop] at h1; omega
    have hle : pos + xs.length ≤ ba.size := by omega
    have hext : ba.extract pos (pos + xs.length) = ⟨xs.toArray⟩ := by
      cases hba : ba.extract pos (pos + xs.length) with
      | mk arr =>
        congr 1; apply Array.ext'
        have h1 : arr.toList = (ba.extract pos (pos + xs.length)).data.toList := by rw [hba]
        rw [h1, byteArray_extract_toList, Nat.add_sub_cancel_left, hdrop, List.take_left]
    have hdrop' : ba.data.toList.drop (pos + xs.length) = rest := by
      rw [← List.drop_drop, hdrop, List.drop_left]
    exact ⟨by simp [Reader.readBytes, hle, hext], hdrop', hle⟩

theorem Reader.ensureEmpty_of_toList {r : Reader} (what : String) (h : r.toList = []) :
    r.ensureEmpty what = .ok () := by
  simp [Reader.ensureEmpty, Reader.remaining_eq_toList_length, h]

theorem Reader.expectZero_of_toList {r : Reader} (what : String) {rest : List UInt8}
    (h : r.toList = 0 :: rest) :
    r.expectZero what = .ok { r with pos := r.pos + 1 } ∧
      ({ r with pos := r.pos + 1 } : Reader).toList = rest ∧
      r.pos + 1 ≤ r.bytes.size := by
  obtain ⟨hr, htl, hle⟩ := Reader.readU8_of_toList h
  exact ⟨by simp [Reader.expectZero, Bind.bind, Except.bind, hr], htl, hle⟩

/-! ## 4. Linear-Time `O(n)` `List UInt8` Stream Decoders & Equivalence Proofs -/

/-- `O(1)`-per-byte unsigned LEB128 decoder on `List UInt8`. -/
@[expose] def decodeULebL : Nat → Nat → Nat → Nat → List UInt8 → Except String (Nat × List UInt8)
  | 0, _, _, _, _ => .error "uleb overflow"
  | _ + 1, _, _, _, [] => .error "uleb eof"
  | rem + 1, lastMask, res, shift, b :: rest =>
    let valBits := b.toNat &&& 0x7F
    if rem == 0 then
      if (b.toNat &&& lastMask) != 0 then .error "uleb overlong"
      else if (b.toNat &&& 0x80) != 0 then .error "uleb exceeds"
      else .ok (res ||| (valBits <<< shift), rest)
    else
      let res' := res ||| (valBits <<< shift)
      if (b.toNat &&& 0x80) == 0 then .ok (res', rest)
      else decodeULebL rem lastMask res' (shift + 7) rest

/-- `O(1)`-per-byte unsigned 32-bit LEB128 decoder on `List UInt8`. -/
@[expose] def decodeU32L (xs : List UInt8) : Except String (UInt32 × List UInt8) :=
  Prod.map UInt32.ofNat id <$> decodeULebL 5 0x70 0 0 xs

/-- `O(1)`-per-byte unsigned 32-bit LEB128 `Nat` decoder on `List UInt8`. -/
@[expose] def decodeU32NatL (xs : List UInt8) : Except String (Nat × List UInt8) :=
  Prod.map UInt32.toNat id <$> decodeU32L xs

/-- `O(1)`-per-byte signed LEB128 decoder on `List UInt8`. -/
@[expose] def decodeSLebL :
    Nat → Nat → Nat → Nat → Nat → List UInt8 → Except String (Int × List UInt8)
  | 0, _, _, _, _, _ => .error "sleb overflow"
  | _ + 1, _, _, _, _, [] => .error "sleb eof"
  | rem + 1, signMask, padMask, res, shift, b :: rest =>
    let res' := res ||| ((b.toNat &&& 0x7F) <<< shift)
    let shift' := shift + 7
    if (b.toNat &&& 0x80) == 0 then
      if rem == 0 then
        let signBit := (b.toNat &&& signMask) != 0
        let padBits := b.toNat &&& padMask
        if signBit && padBits != padMask then .error "sleb sign pad"
        else if !signBit && padBits != 0 then .error "sleb zero pad"
        else
          let val : Int :=
            if (b.toNat &&& 0x40) != 0 then (res' : Int) - ((1 : Int) <<< shift') else res'
          .ok (val, rest)
      else
        let val : Int :=
          if (b.toNat &&& 0x40) != 0 then (res' : Int) - ((1 : Int) <<< shift') else res'
        .ok (val, rest)
    else
      decodeSLebL rem signMask padMask res' shift' rest

@[expose] def decodeS32L (xs : List UInt8) : Except String (BitVec 32 × List UInt8) :=
  Prod.map (BitVec.ofInt 32) id <$> decodeSLebL 5 0x08 0x70 0 0 xs

@[expose] def decodeS64L (xs : List UInt8) : Except String (BitVec 64 × List UInt8) :=
  Prod.map (BitVec.ofInt 64) id <$> decodeSLebL 10 0x01 0x7E 0 0 xs

@[expose] def decodeS33L (xs : List UInt8) : Except String (Int × List UInt8) :=
  decodeSLebL 5 0x10 0x60 0 0 xs

@[expose] def decodeValTyL : List UInt8 → Except String (WValTy × List UInt8)
  | 0x7F :: rest => .ok (.i32, rest)
  | 0x7E :: rest => .ok (.i64, rest)
  | _ => .error "valty"

@[expose] def decodeBlockTyL (xs : List UInt8) : Except String (WBlockTy × List UInt8) := do
  let (v, xs1) ← decodeS33L xs
  if v == -64 then .ok (.empty, xs1)
  else if v == -1 then .ok (.val .i32, xs1)
  else if v == -2 then .ok (.val .i64, xs1)
  else if v ≥ 0 then .ok (.func v.toNat, xs1)
  else .error "blockty"

@[expose] def decodeMemArgL (xs : List UInt8) : Except String (WMemArg × List UInt8) := do
  let (align, xs1) ← decodeU32L xs
  let (offset, xs2) ← decodeU32L xs1
  .ok (⟨offset, align.toNat⟩, xs2)

@[expose] def decodeListL {α : Type} (fuel cnt : Nat)
    (dec : List UInt8 → Except String (α × List UInt8)) (xs : List UInt8) :
    Except String (List α × List UInt8) :=
  match cnt with
  | 0 => .ok ([], xs)
  | n + 1 =>
    if fuel == 0 then .error "decodeListL: fuel"
    else do
      let (x, xs1) ← dec xs
      let (tl, xs2) ← decodeListL (fuel - 1) n dec xs1
      .ok (x :: tl, xs2)

mutual
@[expose] def decodeInstrSeqL (fuel : Nat) (stopOnElse : Bool) (xs : List UInt8) :
    Except String (List WInstr × Bool × List UInt8) :=
  match fuel with
  | 0 => .error "decodeInstrSeqL: fuel"
  | fuel + 1 =>
    match xs with
    | [] => .error "decodeInstrSeqL: eof"
    | opByte :: xs1 =>
      if opByte == 0x0B then .ok ([], false, xs1)
      else if opByte == 0x05 then
        if stopOnElse then .ok ([], true, xs1) else .error "unexpected else"
      else do
        let (instr, xs2) ← decodeOneInstrL fuel opByte xs1
        let (rest, endedElse, xs3) ← decodeInstrSeqL fuel stopOnElse xs2
        .ok (instr :: rest, endedElse, xs3)

@[expose] def decodeOneInstrL (fuel : Nat) (opByte : UInt8) (xs : List UInt8) :
    Except String (WInstr × List UInt8) :=
  match fuel with
  | 0 => .error "decodeOneInstrL: fuel"
  | fuel + 1 => do
    if let some instr := decodePureOp? opByte then return (instr, xs)
    if let some (ty, w, sg) := decodeLoadOp? opByte then
      let (arg, xs1) ← decodeMemArgL xs; return (.load ty w sg arg, xs1)
    if let some (ty, w) := decodeStoreOp? opByte then
      let (arg, xs1) ← decodeMemArgL xs; return (.store ty w arg, xs1)
    match opByte with
    | 0x02 | 0x03 =>
      let (bt, xs1) ← decodeBlockTyL xs
      let (body, endedElse, xs2) ← decodeInstrSeqL fuel false xs1
      if endedElse then .error "block else"
      else .ok (if opByte == 0x02 then .block bt body else .loop bt body, xs2)
    | 0x04 =>
      let (bt, xs1) ← decodeBlockTyL xs
      let (thenBody, endedElse, xs2) ← decodeInstrSeqL fuel true xs1
      if endedElse then
        let (elseBody, endedElse2, xs3) ← decodeInstrSeqL fuel false xs2
        if endedElse2 then .error "nested else"
        else .ok (.if_ bt thenBody elseBody, xs3)
      else .ok (.if_ bt thenBody [], xs2)
    | 0x0C => let (d, xs1) ← decodeU32NatL xs; .ok (.br d, xs1)
    | 0x0D => let (d, xs1) ← decodeU32NatL xs; .ok (.br_if d, xs1)
    | 0x0E =>
      let (cnt, xs1) ← decodeU32L xs
      let (targets, xs2) ← decodeListL (xs1.length + 1) cnt.toNat decodeU32NatL xs1
      let (defT, xs3) ← decodeU32NatL xs2; .ok (.br_table targets defT, xs3)
    | 0x10 => let (idx, xs1) ← decodeU32NatL xs; .ok (.call idx, xs1)
    | 0x20 => let (idx, xs1) ← decodeU32NatL xs; .ok (.local_get idx, xs1)
    | 0x21 => let (idx, xs1) ← decodeU32NatL xs; .ok (.local_set idx, xs1)
    | 0x22 => let (idx, xs1) ← decodeU32NatL xs; .ok (.local_tee idx, xs1)
    | 0x23 => let (idx, xs1) ← decodeU32NatL xs; .ok (.global_get idx, xs1)
    | 0x3F =>
      match xs with
      | b :: xs1 => if b == 0 then .ok (.memory_size, xs1) else .error "memory.size"
      | _ => .error "memory.size"
    | 0x40 =>
      match xs with
      | b :: xs1 => if b == 0 then .ok (.memory_grow, xs1) else .error "memory.grow"
      | _ => .error "memory.grow"
    | 0x41 => let (c, xs1) ← decodeS32L xs; .ok (.i32_const c, xs1)
    | 0x42 => let (c, xs1) ← decodeS64L xs; .ok (.i64_const c, xs1)
    | 0xFC =>
      let (subOp, xs1) ← decodeU32L xs
      match subOp.toNat with
      | 0x0A =>
        match xs1 with
        | b1 :: b2 :: xs3 =>
          if b1 == 0 && b2 == 0 then .ok (.memory_copy, xs3) else .error "memory.copy"
        | _ => .error "memory.copy"
      | 0x0B =>
        match xs1 with
        | b1 :: xs2 => if b1 == 0 then .ok (.memory_fill, xs2) else .error "memory.fill"
        | _ => .error "memory.fill"
      | _ => .error "0xFC"
    | _ => .error "opcode"
end

@[expose] def decodeLocalDeclsL :
    Nat → Nat → List UInt8 → List WValTy → Except String (List WValTy × List UInt8)
  | 0, _, xs, locs => .ok (locs, xs)
  | rem + 1, totalLocals, xs, locs => do
    let (locCnt, xs1) ← decodeU32L xs
    let (locTy, xs2) ← decodeValTyL xs1
    if totalLocals + locCnt.toNat > 65536 then .error "locals cap"
    decodeLocalDeclsL rem (totalLocals + locCnt.toNat) xs2
      (locs ++ List.replicate locCnt.toNat locTy)

/-- `O(n)` single-function body decoder on `List UInt8` (exact twin of `decodeFuncBody`). -/
@[expose] def decodeFuncBodyL (bodyLen : Nat) (xs : List UInt8) :
    Except String (List WValTy × List WInstr) := do
  let (localDeclsCount, xs1) ← decodeU32L xs
  if localDeclsCount.toNat > 65536 then .error "local decls cap"
  let (locals, xs2) ← decodeLocalDeclsL localDeclsCount.toNat 0 xs1 []
  let (body, endedElse, xs3) ← decodeInstrSeqL (bodyLen + 1) false xs2
  if endedElse then .error "unexpected else"
  if !xs3.isEmpty then .error "trailing bytes"
  .ok (locals, body)

/-- `O(n)` export-section decoder on `List UInt8` (exact twin of `decodeExportSectionChecked`). -/
@[expose] def decodeExportEntriesL (numFuncs numTables numMems numGlobals : Nat) :
    Nat → List UInt8 → StrSet → List (Nat × String) →
    Except String (List (Nat × String) × List UInt8)
  | 0, xs, _, rev => .ok (rev.reverse, xs)
  | rem + 1, xs, seen, rev => do
    let (nameLen, xs1) ← decodeU32L xs
    if xs1.length < nameLen.toNat then .error "export eof"
    let nameBytes := xs1.take nameLen.toNat
    let xs2 := xs1.drop nameLen.toNat
    let some nameStr := String.fromUTF8? ⟨nameBytes.toArray⟩ | .error "utf8"
    if seen.contains nameStr then .error "dup export"
    let seen' := seen.insert nameStr
    match xs2 with
    | [] => .error "export kind eof"
    | kind :: xs3 =>
      if kind > 0x03 then .error "export kind"
      let (itemIdx, xs4) ← decodeU32L xs3
      let idx := itemIdx.toNat
      let rev' ← match kind with
        | 0x00 => if idx ≥ numFuncs then .error "fn idx" else pure ((idx, nameStr) :: rev)
        | 0x01 => if idx ≥ numTables then .error "tbl idx" else pure rev
        | 0x02 => if idx ≥ numMems then .error "mem idx" else pure rev
        | 0x03 => if idx ≥ numGlobals then .error "glob idx" else pure rev
        | _ => pure rev
      decodeExportEntriesL numFuncs numTables numMems numGlobals rem xs4 seen' rev'

@[expose] def decodeExportSectionL (numFuncs numTables numMems numGlobals : Nat) (xs : List UInt8) :
    Except String (List (Nat × String)) := do
  let (count, xs1) ← decodeU32L xs
  let (exps, xs2) ←
    decodeExportEntriesL numFuncs numTables numMems numGlobals count.toNat xs1 .empty []
  if !xs2.isEmpty then .error "trailing export"
  .ok exps

/-! ### Simulation Theorems: `List UInt8` Stream Decoders -> `Reader` Decoders -/

theorem decodeULebAux_of_list (maxBytes lastMask : Nat) (label : String) :
    ∀ (rem res shift : Nat) (r : Reader) (xs : List UInt8) (v : Nat) (rest : List UInt8),
      r.toList = xs →
      decodeULebL rem lastMask res shift xs = .ok (v, rest) →
      ∃ r', decodeULebAux maxBytes lastMask label rem res shift r = .ok (v, r') ∧
        r'.toList = rest ∧ r'.bytes = r.bytes ∧ r'.pos ≤ r.bytes.size
  | 0, _, _, _, _, _, _, _, h => by simp [decodeULebL] at h
  | _ + 1, _, _, _, [], _, _, _, h => by simp [decodeULebL] at h
  | rem + 1, res, shift, r, b :: tail, v, rest, hr, h => by
    obtain ⟨hread, htail, hle⟩ := Reader.readU8_of_toList hr
    simp only [decodeULebAux, Bind.bind, Except.bind, hread]
    simp only [decodeULebL] at h
    split at h
    · rename_i hrem0
      simp only [hrem0, ↓reduceIte]
      split at h
      · cases h
      · rename_i hmask
        simp only [hmask]
        split at h
        · cases h
        · rename_i hcont
          simp only [hcont]
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact ⟨_, rfl, htail, rfl, hle⟩
    · rename_i hremNe
      simp only [hremNe]
      split at h
      · rename_i hdone
        simp only [hdone, ↓reduceIte]
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨_, rfl, htail, rfl, hle⟩
      · rename_i hmore
        simp only [hmore]
        exact decodeULebAux_of_list maxBytes lastMask label rem
          (res ||| ((b.toNat &&& 0x7F) <<< shift)) (shift + 7)
          { r with pos := r.pos + 1 } tail v rest htail h

theorem decodeU32_of_list {r : Reader} {xs rest : List UInt8} {v : UInt32}
    (hr : r.toList = xs) (h : decodeU32L xs = .ok (v, rest)) :
    ∃ r', decodeU32 r = .ok (v, r') ∧ r'.toList = rest ∧ r'.bytes = r.bytes ∧
      r'.pos ≤ r.bytes.size := by
  simp only [decodeU32L, Functor.map, Except.map] at h
  cases hu : decodeULebL 5 0x70 0 0 xs with
  | error e => simp [hu] at h
  | ok p =>
    rcases p with ⟨n, tl⟩
    simp only [hu, Prod.map, id, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    obtain ⟨r', hr', htl', hb', hle'⟩ :=
      decodeULebAux_of_list 5 0x70 "u32" 5 0 0 r xs n tl hr hu
    exact ⟨r', by simp [decodeU32, decodeULeb, Functor.map, Except.map, Prod.map, id, hr'],
      htl', hb', hle'⟩

theorem decodeU32L_append {xs suf rest : List UInt8} {v : UInt32}
    (h : decodeU32L xs = .ok (v, rest)) :
    decodeU32L (xs ++ suf) = .ok (v, rest ++ suf) := by
  have haux : ∀ (rem lastMask res shift : Nat) (a : List UInt8) (n : Nat) (tl : List UInt8),
      decodeULebL rem lastMask res shift a = .ok (n, tl) →
      decodeULebL rem lastMask res shift (a ++ suf) = .ok (n, tl ++ suf) := by
    intro rem
    induction rem with
    | zero => intro _ _ _ _ _ _ h0; simp [decodeULebL] at h0
    | succ rem ih =>
      intro lastMask res shift a n tl h0
      cases a with
      | nil => simp [decodeULebL] at h0
      | cons b bs =>
        simp only [List.cons_append, decodeULebL] at h0 ⊢
        split at h0
        · rename_i hrem0
          simp only [hrem0, ↓reduceIte]
          split at h0
          · cases h0
          · rename_i h1; simp only [h1]
            split at h0
            · cases h0
            · rename_i h2; simp only [h2]
              simp only [Except.ok.injEq, Prod.mk.injEq] at h0
              rcases h0 with ⟨rfl, rfl⟩; rfl
        · rename_i hremNe
          simp only [hremNe]
          split at h0
          · rename_i h1; simp only [h1, ↓reduceIte]
            simp only [Except.ok.injEq, Prod.mk.injEq] at h0
            rcases h0 with ⟨rfl, rfl⟩; rfl
          · rename_i h1; simp only [h1]
            exact ih lastMask _ _ bs n tl h0
  simp only [decodeU32L, Functor.map, Except.map] at h ⊢
  cases hu : decodeULebL 5 0x70 0 0 xs with
  | error e => simp [hu] at h
  | ok p =>
    rcases p with ⟨n, tl⟩
    simp only [hu, Prod.map, id, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rw [haux 5 0x70 0 0 xs n tl hu]; rfl

theorem decodeU32Nat_of_list {r : Reader} {xs rest : List UInt8} {v : Nat}
    (hr : r.toList = xs) (h : decodeU32NatL xs = .ok (v, rest)) :
    ∃ r', decodeU32Nat r = .ok (v, r') ∧ r'.toList = rest := by
  simp only [decodeU32NatL, Functor.map, Except.map] at h
  cases hu : decodeU32L xs with
  | error e => simp [hu] at h
  | ok p =>
    rcases p with ⟨u, tl⟩
    simp only [hu, Prod.map, id, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    obtain ⟨r', hr', htl', _, _⟩ := decodeU32_of_list hr hu
    exact ⟨r', by simp [decodeU32Nat, Functor.map, Except.map, Prod.map, id, hr'], htl'⟩

theorem decodeSLebAux_of_list (signMask padMask : Nat) (label : String) :
    ∀ (rem res shift : Nat) (r : Reader) (xs : List UInt8) (v : Int) (rest : List UInt8),
      r.toList = xs →
      decodeSLebL rem signMask padMask res shift xs = .ok (v, rest) →
      ∃ r', decodeSLebAux signMask padMask label rem res shift r = .ok (v, r') ∧
        r'.toList = rest
  | 0, _, _, _, _, _, _, _, h => by simp [decodeSLebL] at h
  | _ + 1, _, _, _, [], _, _, _, h => by simp [decodeSLebL] at h
  | rem + 1, res, shift, r, b :: tail, v, rest, hr, h => by
    obtain ⟨hread, htail, _⟩ := Reader.readU8_of_toList hr
    simp only [decodeSLebAux, Bind.bind, Except.bind, hread]
    simp only [decodeSLebL] at h
    split at h
    · rename_i hdone
      simp only [hdone, ↓reduceIte]
      split at h
      · rename_i hrem0
        simp only [hrem0, ↓reduceIte]
        split at h
        · cases h
        · rename_i h1; simp only [h1]
          split at h
          · cases h
          · rename_i h2; simp only [h2]
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact ⟨_, rfl, htail⟩
      · rename_i hremNe
        simp only [hremNe]
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨_, rfl, htail⟩
    · rename_i hmore
      simp only [hmore]
      exact decodeSLebAux_of_list signMask padMask label rem
        (res ||| ((b.toNat &&& 0x7F) <<< shift)) (shift + 7)
        { r with pos := r.pos + 1 } tail v rest htail h

theorem decodeS32_of_list {r : Reader} {xs rest : List UInt8} {v : BitVec 32}
    (hr : r.toList = xs) (h : decodeS32L xs = .ok (v, rest)) :
    ∃ r', decodeS32 r = .ok (v, r') ∧ r'.toList = rest := by
  simp only [decodeS32L, Functor.map, Except.map] at h
  cases hs : decodeSLebL 5 0x08 0x70 0 0 xs with
  | error e => simp [hs] at h
  | ok p =>
    rcases p with ⟨n, tl⟩
    simp only [hs, Prod.map, id, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    obtain ⟨r', hr', htl'⟩ := decodeSLebAux_of_list 0x08 0x70 "s32" 5 0 0 r xs n tl hr hs
    exact ⟨r', by simp [decodeS32, decodeSLeb, Functor.map, Except.map, Prod.map, id, hr'], htl'⟩

theorem decodeS64_of_list {r : Reader} {xs rest : List UInt8} {v : BitVec 64}
    (hr : r.toList = xs) (h : decodeS64L xs = .ok (v, rest)) :
    ∃ r', decodeS64 r = .ok (v, r') ∧ r'.toList = rest := by
  simp only [decodeS64L, Functor.map, Except.map] at h
  cases hs : decodeSLebL 10 0x01 0x7E 0 0 xs with
  | error e => simp [hs] at h
  | ok p =>
    rcases p with ⟨n, tl⟩
    simp only [hs, Prod.map, id, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    obtain ⟨r', hr', htl'⟩ := decodeSLebAux_of_list 0x01 0x7E "s64" 10 0 0 r xs n tl hr hs
    exact ⟨r', by simp [decodeS64, decodeSLeb, Functor.map, Except.map, Prod.map, id, hr'], htl'⟩

theorem decodeS33_of_list {r : Reader} {xs rest : List UInt8} {v : Int}
    (hr : r.toList = xs) (h : decodeS33L xs = .ok (v, rest)) :
    ∃ r', decodeS33 r = .ok (v, r') ∧ r'.toList = rest := by
  obtain ⟨r', hr', htl'⟩ := decodeSLebAux_of_list 0x10 0x60 "s33" 5 0 0 r xs v rest hr h
  exact ⟨r', by simp [decodeS33, decodeSLeb, hr'], htl'⟩

theorem decodeValTy_of_list {r : Reader} {xs rest : List UInt8} {ty : WValTy}
    (hr : r.toList = xs) (h : decodeValTyL xs = .ok (ty, rest)) :
    ∃ r', decodeValTy r = .ok (ty, r') ∧ r'.toList = rest := by
  unfold decodeValTyL at h
  split at h
  · rename_i tl
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    obtain ⟨hread, htl, _⟩ := Reader.readU8_of_toList hr
    exact ⟨_, by simp [decodeValTy, Bind.bind, Except.bind, hread], htl⟩
  · rename_i tl
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    obtain ⟨hread, htl, _⟩ := Reader.readU8_of_toList hr
    exact ⟨_, by simp [decodeValTy, Bind.bind, Except.bind, hread], htl⟩
  · cases h

theorem decodeBlockTy_of_list {r : Reader} {xs rest : List UInt8} {bt : WBlockTy}
    (hr : r.toList = xs) (h : decodeBlockTyL xs = .ok (bt, rest)) :
    ∃ r', decodeBlockTy r = .ok (bt, r') ∧ r'.toList = rest := by
  simp only [decodeBlockTyL, Bind.bind, Except.bind] at h
  cases hs : decodeS33L xs with
  | error e => simp [hs] at h
  | ok p =>
    rcases p with ⟨v, xs1⟩
    simp only [hs] at h
    obtain ⟨r1, hr1, htl1⟩ := decodeS33_of_list hr hs
    simp only [decodeBlockTy, Bind.bind, Except.bind, hr1]
    split at h
    · rename_i h1; simp only [h1, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h ⊢
      rcases h with ⟨rfl, rfl⟩; exact ⟨r1, rfl, htl1⟩
    · rename_i h1; simp only [h1] at h ⊢
      split at h
      · rename_i h2; simp only [h2, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h ⊢
        rcases h with ⟨rfl, rfl⟩; exact ⟨r1, rfl, htl1⟩
      · rename_i h2; simp only [h2] at h ⊢
        split at h
        · rename_i h3; simp only [h3, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h ⊢
          rcases h with ⟨rfl, rfl⟩; exact ⟨r1, rfl, htl1⟩
        · rename_i h3; simp only [h3] at h ⊢
          split at h
          · rename_i h4; simp only [h4, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h ⊢
            rcases h with ⟨rfl, rfl⟩; exact ⟨r1, rfl, htl1⟩
          · cases h

theorem decodeMemArg_of_list {r : Reader} {xs rest : List UInt8} {arg : WMemArg}
    (hr : r.toList = xs) (h : decodeMemArgL xs = .ok (arg, rest)) :
    ∃ r', decodeMemArg r = .ok (arg, r') ∧ r'.toList = rest := by
  simp only [decodeMemArgL, Bind.bind, Except.bind] at h
  cases h1 : decodeU32L xs with
  | error e => simp [h1] at h
  | ok p1 =>
    rcases p1 with ⟨al, xs1⟩
    simp only [h1] at h
    cases h2 : decodeU32L xs1 with
    | error e => simp [h2] at h
    | ok p2 =>
      rcases p2 with ⟨off, xs2⟩
      simp only [h2, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      obtain ⟨r1, hr1, htl1, _, _⟩ := decodeU32_of_list hr h1
      obtain ⟨r2, hr2, htl2, _, _⟩ := decodeU32_of_list htl1 h2
      exact ⟨r2, by
        simp [decodeMemArg, Bind.bind, Except.bind, Pure.pure, Except.pure, hr1, hr2], htl2⟩

theorem decodeList_of_list {α : Type}
    {decR : Reader → Except String (α × Reader)}
    {decL : List UInt8 → Except String (α × List UInt8)}
    (hsim : ∀ {r xs v rest}, r.toList = xs → decL xs = .ok (v, rest) →
      ∃ r', decR r = .ok (v, r') ∧ r'.toList = rest) :
    ∀ (fuel cnt : Nat) (r : Reader) (xs : List UInt8) (vs : List α) (rest : List UInt8),
      r.toList = xs →
      decodeListL fuel cnt decL xs = .ok (vs, rest) →
      ∃ r', decodeList fuel cnt decR r = .ok (vs, r') ∧ r'.toList = rest
  | _, 0, r, xs, vs, rest, hr, h => by
    simp only [decodeListL, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨r, rfl, hr⟩
  | fuel, cnt + 1, r, xs, vs, rest, hr, h => by
    simp only [decodeListL] at h
    split at h
    · cases h
    · rename_i hne
      simp only [Bind.bind, Except.bind] at h
      cases hx : decL xs with
      | error e => simp [hx] at h
      | ok p1 =>
        rcases p1 with ⟨x, xs1⟩
        simp only [hx] at h
        cases htl : decodeListL (fuel - 1) cnt decL xs1 with
        | error e => simp [htl] at h
        | ok p2 =>
          rcases p2 with ⟨tl, xs2⟩
          simp only [htl, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          obtain ⟨r1, hr1, htl1⟩ := hsim hr hx
          obtain ⟨r2, hr2, htl2⟩ :=
            decodeList_of_list hsim (fuel - 1) cnt r1 xs1 tl xs2 htl1 htl
          exact ⟨r2, by simp [decodeList, hne, Bind.bind, Except.bind, hr1, hr2], htl2⟩

mutual
theorem decodeInstrSeq_of_list (fuel : Nat) (stopOnElse : Bool) (r : Reader)
    (xs : List UInt8) (instrs : List WInstr) (endedElse : Bool) (rest : List UInt8)
    (hr : r.toList = xs)
    (h : decodeInstrSeqL fuel stopOnElse xs = .ok (instrs, endedElse, rest)) :
    ∃ r', decodeInstrSeq fuel stopOnElse r = .ok (instrs, endedElse, r') ∧ r'.toList = rest := by
  cases fuel with
  | zero => simp [decodeInstrSeqL] at h
  | succ fuel =>
    cases xs with
    | nil => simp [decodeInstrSeqL] at h
    | cons opByte xs1 =>
      obtain ⟨hread, htl1, _⟩ := Reader.readU8_of_toList hr
      simp only [decodeInstrSeq, Bind.bind, Except.bind, hread]
      simp only [decodeInstrSeqL] at h
      split at h
      · rename_i h0b
        simp only [h0b, ↓reduceIte] at h ⊢
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨_, rfl, htl1⟩
      · rename_i h0b; simp only [h0b] at h ⊢
        split at h
        · rename_i h05; simp only [h05, ↓reduceIte] at h ⊢
          split at h
          · rename_i hs
            simp only [hs, ↓reduceIte] at h ⊢
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨_, rfl, htl1⟩
          · cases h
        · rename_i h05; simp only [h05, Bind.bind, Except.bind] at h ⊢
          cases hi : decodeOneInstrL fuel opByte xs1 with
          | error e => simp [hi] at h
          | ok p1 =>
            rcases p1 with ⟨ins, xs2⟩
            simp only [hi] at h
            cases hrest : decodeInstrSeqL fuel stopOnElse xs2 with
            | error e => simp [hrest] at h
            | ok p2 =>
              rcases p2 with ⟨tl, ee, xs3⟩
              simp only [hrest, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, rfl⟩
              obtain ⟨r2, hr2, htl2⟩ := decodeOneInstr_of_list fuel opByte _ xs1 ins xs2 htl1 hi
              obtain ⟨r3, hr3, htl3⟩ :=
                decodeInstrSeq_of_list fuel stopOnElse r2 xs2 tl ee xs3 htl2 hrest
              exact ⟨r3, by simp [hr2, hr3], htl3⟩

theorem decodeOneInstr_of_list (fuel : Nat) (opByte : UInt8) (r : Reader)
    (xs : List UInt8) (instr : WInstr) (rest : List UInt8)
    (hr : r.toList = xs)
    (h : decodeOneInstrL fuel opByte xs = .ok (instr, rest)) :
    ∃ r', decodeOneInstr fuel opByte r = .ok (instr, r') ∧ r'.toList = rest := by
  cases fuel with
  | zero => simp [decodeOneInstrL] at h
  | succ fuel =>
    simp only [decodeOneInstr, decodeOneInstrL] at h ⊢
    cases hp : decodePureOp? opByte with
    | some ins =>
      simp only [hp, Pure.pure, Except.pure] at h ⊢
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; exact ⟨r, rfl, hr⟩
    | none =>
      simp only [hp] at h ⊢
      cases hl : decodeLoadOp? opByte with
      | some triple =>
        rcases triple with ⟨ty, w, sg⟩
        simp only [hl, Bind.bind, Except.bind, Pure.pure, Except.pure] at h ⊢
        cases ha : decodeMemArgL xs with
        | error e => simp [ha] at h
        | ok p =>
          rcases p with ⟨arg, xs1⟩
          simp only [ha, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          obtain ⟨r1, hr1, htl1⟩ := decodeMemArg_of_list hr ha
          exact ⟨r1, by simp [hr1], htl1⟩
      | none =>
        simp only [hl] at h ⊢
        cases hs : decodeStoreOp? opByte with
        | some pair =>
          rcases pair with ⟨ty, w⟩
          simp only [hs, Bind.bind, Except.bind, Pure.pure, Except.pure] at h ⊢
          cases ha : decodeMemArgL xs with
          | error e => simp [ha] at h
          | ok p =>
            rcases p with ⟨arg, xs1⟩
            simp only [ha, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            obtain ⟨r1, hr1, htl1⟩ := decodeMemArg_of_list hr ha
            exact ⟨r1, by simp [hr1], htl1⟩
        | none =>
          simp only [hs] at h ⊢
          split at h
          · simp only [Bind.bind, Except.bind] at h ⊢
            cases hbt : decodeBlockTyL xs with
            | error e => simp [hbt] at h
            | ok p1 =>
              rcases p1 with ⟨bt, xs1⟩; simp only [hbt] at h
              cases hb : decodeInstrSeqL fuel false xs1 with
              | error e => simp [hb] at h
              | ok p2 =>
                rcases p2 with ⟨body, ee, xs2⟩; simp only [hb] at h
                cases ee with
                | true => simp at h
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  obtain ⟨r1, hr1, htl1⟩ := decodeBlockTy_of_list hr hbt
                  obtain ⟨r2, hr2, htl2⟩ :=
                    decodeInstrSeq_of_list fuel false r1 xs1 body false xs2 htl1 hb
                  exact ⟨r2, by simp [hr1, hr2], htl2⟩
          · simp only [Bind.bind, Except.bind] at h ⊢
            cases hbt : decodeBlockTyL xs with
            | error e => simp [hbt] at h
            | ok p1 =>
              rcases p1 with ⟨bt, xs1⟩; simp only [hbt] at h
              cases hb : decodeInstrSeqL fuel false xs1 with
              | error e => simp [hb] at h
              | ok p2 =>
                rcases p2 with ⟨body, ee, xs2⟩; simp only [hb] at h
                cases ee with
                | true => simp at h
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  obtain ⟨r1, hr1, htl1⟩ := decodeBlockTy_of_list hr hbt
                  obtain ⟨r2, hr2, htl2⟩ :=
                    decodeInstrSeq_of_list fuel false r1 xs1 body false xs2 htl1 hb
                  exact ⟨r2, by simp [hr1, hr2], htl2⟩
          · simp only [Bind.bind, Except.bind] at h ⊢
            cases hbt : decodeBlockTyL xs with
            | error e => simp [hbt] at h
            | ok p1 =>
              rcases p1 with ⟨bt, xs1⟩; simp only [hbt] at h
              cases ht : decodeInstrSeqL fuel true xs1 with
              | error e => simp [ht] at h
              | ok p2 =>
                rcases p2 with ⟨tb, ee, xs2⟩; simp only [ht] at h
                obtain ⟨r1, hr1, htl1⟩ := decodeBlockTy_of_list hr hbt
                obtain ⟨r2, hr2, htl2⟩ :=
                  decodeInstrSeq_of_list fuel true r1 xs1 tb ee xs2 htl1 ht
                cases ee with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  exact ⟨r2, by simp [hr1, hr2], htl2⟩
                | true =>
                  simp only [↓reduceIte] at h
                  cases he : decodeInstrSeqL fuel false xs2 with
                  | error e => simp [he] at h
                  | ok p3 =>
                    rcases p3 with ⟨eb, ee2, xs3⟩; simp only [he] at h
                    cases ee2 with
                    | true => simp at h
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq,
                        Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      obtain ⟨r3, hr3, htl3⟩ :=
                        decodeInstrSeq_of_list fuel false r2 xs2 eb false xs3 htl2 he
                      exact ⟨r3, by simp [hr1, hr2, hr3], htl3⟩
          · simp only [Bind.bind, Except.bind] at h ⊢
            cases hu : decodeU32NatL xs with
            | error e => simp [hu] at h
            | ok p =>
              rcases p with ⟨idx, xs1⟩; simp only [hu, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              obtain ⟨r1, hr1, htl1⟩ := decodeU32Nat_of_list hr hu
              exact ⟨r1, by simp [hr1], htl1⟩
          · simp only [Bind.bind, Except.bind] at h ⊢
            cases hu : decodeU32NatL xs with
            | error e => simp [hu] at h
            | ok p =>
              rcases p with ⟨idx, xs1⟩; simp only [hu, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              obtain ⟨r1, hr1, htl1⟩ := decodeU32Nat_of_list hr hu
              exact ⟨r1, by simp [hr1], htl1⟩
          · simp only [Bind.bind, Except.bind] at h ⊢
            cases hc : decodeU32L xs with
            | error e => simp [hc] at h
            | ok p1 =>
              rcases p1 with ⟨cnt, xs1⟩; simp only [hc] at h
              cases hts : decodeListL (xs1.length + 1) cnt.toNat decodeU32NatL xs1 with
              | error e => simp [hts] at h
              | ok p2 =>
                rcases p2 with ⟨ts, xs2⟩; simp only [hts] at h
                cases hd : decodeU32NatL xs2 with
                | error e => simp [hd] at h
                | ok p3 =>
                  rcases p3 with ⟨defT, xs3⟩
                  simp only [hd, Except.ok.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  obtain ⟨r1, hr1, htl1, _, _⟩ := decodeU32_of_list hr hc
                  have hrem : r1.remaining = xs1.length := by
                    rw [Reader.remaining_eq_toList_length, htl1]
                  obtain ⟨r2, hr2, htl2⟩ :=
                    decodeList_of_list (fun h1 h2 => decodeU32Nat_of_list h1 h2)
                      (xs1.length + 1) cnt.toNat r1 xs1 ts xs2 htl1 hts
                  obtain ⟨r3, hr3, htl3⟩ := decodeU32Nat_of_list htl2 hd
                  exact ⟨r3, by simp [hr1, hrem, hr2, hr3], htl3⟩
          · simp only [Bind.bind, Except.bind] at h ⊢
            cases hu : decodeU32NatL xs with
            | error e => simp [hu] at h
            | ok p =>
              rcases p with ⟨idx, xs1⟩; simp only [hu, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              obtain ⟨r1, hr1, htl1⟩ := decodeU32Nat_of_list hr hu
              exact ⟨r1, by simp [hr1], htl1⟩
          · simp only [Bind.bind, Except.bind] at h ⊢
            cases hu : decodeU32NatL xs with
            | error e => simp [hu] at h
            | ok p =>
              rcases p with ⟨idx, xs1⟩; simp only [hu, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              obtain ⟨r1, hr1, htl1⟩ := decodeU32Nat_of_list hr hu
              exact ⟨r1, by simp [hr1], htl1⟩
          · simp only [Bind.bind, Except.bind] at h ⊢
            cases hu : decodeU32NatL xs with
            | error e => simp [hu] at h
            | ok p =>
              rcases p with ⟨idx, xs1⟩; simp only [hu, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              obtain ⟨r1, hr1, htl1⟩ := decodeU32Nat_of_list hr hu
              exact ⟨r1, by simp [hr1], htl1⟩
          · simp only [Bind.bind, Except.bind] at h ⊢
            cases hu : decodeU32NatL xs with
            | error e => simp [hu] at h
            | ok p =>
              rcases p with ⟨idx, xs1⟩; simp only [hu, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              obtain ⟨r1, hr1, htl1⟩ := decodeU32Nat_of_list hr hu
              exact ⟨r1, by simp [hr1], htl1⟩
          · simp only [Bind.bind, Except.bind] at h ⊢
            cases hu : decodeU32NatL xs with
            | error e => simp [hu] at h
            | ok p =>
              rcases p with ⟨idx, xs1⟩; simp only [hu, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              obtain ⟨r1, hr1, htl1⟩ := decodeU32Nat_of_list hr hu
              exact ⟨r1, by simp [hr1], htl1⟩
          · cases xs with
            | nil => simp at h
            | cons b xs1 =>
              simp only [] at h
              split at h
              · rename_i hb0
                have h0 : b = 0 := by simpa using hb0
                subst h0
                simp only [Except.ok.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                obtain ⟨hz, htl1, _⟩ := Reader.expectZero_of_toList "memory.size" hr
                exact ⟨_, by simp [Bind.bind, Except.bind, hz], htl1⟩
              · cases h
          · cases xs with
            | nil => simp at h
            | cons b xs1 =>
              simp only [] at h
              split at h
              · rename_i hb0
                have h0 : b = 0 := by simpa using hb0
                subst h0
                simp only [Except.ok.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                obtain ⟨hz, htl1, _⟩ := Reader.expectZero_of_toList "memory.grow" hr
                exact ⟨_, by simp [Bind.bind, Except.bind, hz], htl1⟩
              · cases h
          · simp only [Bind.bind, Except.bind] at h ⊢
            cases hc : decodeS32L xs with
            | error e => simp [hc] at h
            | ok p =>
              rcases p with ⟨c, xs1⟩
              simp only [hc, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              obtain ⟨r1, hr1, htl1⟩ := decodeS32_of_list hr hc
              exact ⟨r1, by simp [hr1], htl1⟩
          · simp only [Bind.bind, Except.bind] at h ⊢
            cases hc : decodeS64L xs with
            | error e => simp [hc] at h
            | ok p =>
              rcases p with ⟨c, xs1⟩
              simp only [hc, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              obtain ⟨r1, hr1, htl1⟩ := decodeS64_of_list hr hc
              exact ⟨r1, by simp [hr1], htl1⟩
          · simp only [Bind.bind, Except.bind] at h ⊢
            cases hsub : decodeU32L xs with
            | error e => simp [hsub] at h
            | ok p =>
              rcases p with ⟨subOp, xs1⟩; simp only [hsub] at h
              obtain ⟨r1, hr1, htl1, _, _⟩ := decodeU32_of_list hr hsub
              simp only [hr1]
              by_cases h10 : subOp.toNat = 0x0A
              · simp only [h10] at h ⊢
                cases xs1 with
                | nil => simp at h
                | cons b1 tl1 =>
                  cases tl1 with
                  | nil => simp at h
                  | cons b2 xs3 =>
                    simp only [] at h
                    split at h
                    · rename_i h00
                      simp only [Bool.and_eq_true, beq_iff_eq] at h00
                      rcases h00 with ⟨rfl, rfl⟩
                      simp only [Except.ok.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      obtain ⟨hz1, htl2, _⟩ := Reader.expectZero_of_toList "memory.copy[0]" htl1
                      obtain ⟨hz2, htl3, _⟩ := Reader.expectZero_of_toList "memory.copy[1]" htl2
                      exact ⟨_, by simp [hz1, hz2], htl3⟩
                    · cases h
              · by_cases h11 : subOp.toNat = 0x0B
                · simp only [h11] at h ⊢
                  cases xs1 with
                  | nil => simp at h
                  | cons b1 xs2 =>
                    simp only [] at h
                    split at h
                    · rename_i hb0
                      have h0 : b1 = 0 := by simpa using hb0
                      subst h0
                      simp only [Except.ok.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      obtain ⟨hz1, htl2, _⟩ := Reader.expectZero_of_toList "memory.fill" htl1
                      exact ⟨_, by simp [hz1], htl2⟩
                    · cases h
                · split at h
                  · rename_i hEq; exact absurd hEq h10
                  · rename_i hEq; exact absurd hEq h11
                  · cases h
          · cases h
end

theorem decodeLocalDecls_of_list (fnIdx : Nat) :
    ∀ (rem total : Nat) (r : Reader) (xs : List UInt8) (acc locs : List WValTy)
      (rest : List UInt8),
      r.toList = xs →
      decodeLocalDeclsL rem total xs acc = .ok (locs, rest) →
      ∃ r', decodeLocalDecls fnIdx rem total r acc = .ok (locs, r') ∧ r'.toList = rest
  | 0, _, r, xs, acc, locs, rest, hr, h => by
    simp only [decodeLocalDeclsL, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨r, rfl, hr⟩
  | rem + 1, total, r, xs, acc, locs, rest, hr, h => by
    simp only [decodeLocalDeclsL, Bind.bind, Except.bind] at h
    cases hc : decodeU32L xs with
    | error e => simp [hc] at h
    | ok p1 =>
      rcases p1 with ⟨cnt, xs1⟩; simp only [hc] at h
      cases ht : decodeValTyL xs1 with
      | error e => simp [ht] at h
      | ok p2 =>
        rcases p2 with ⟨ty, xs2⟩; simp only [ht] at h
        split at h
        · cases h
        · rename_i hcap
          obtain ⟨r1, hr1, htl1, _, _⟩ := decodeU32_of_list hr hc
          obtain ⟨r2, hr2, htl2⟩ := decodeValTy_of_list htl1 ht
          obtain ⟨r3, hr3, htl3⟩ := decodeLocalDecls_of_list fnIdx rem (total + cnt.toNat)
            r2 xs2 (acc ++ List.replicate cnt.toNat ty) locs rest htl2 h
          exact ⟨r3, by simp [decodeLocalDecls, Bind.bind, Except.bind, hr1, hr2, hcap, hr3], htl3⟩

theorem decodeFuncBody_of_list {fnIdx bodyLen : Nat} {xs : List UInt8}
    {locals : List WValTy} {body : List WInstr}
    (hlen : xs.length = bodyLen)
    (h : decodeFuncBodyL bodyLen xs = .ok (locals, body)) :
    decodeFuncBody fnIdx ⟨xs.toArray⟩ = .ok (locals, body) := by
  simp only [decodeFuncBodyL, Bind.bind, Except.bind] at h
  cases hc : decodeU32L xs with
  | error e => simp [hc] at h
  | ok p1 =>
    rcases p1 with ⟨cnt, xs1⟩; simp only [hc] at h
    split at h
    · cases h
    · rename_i hcap
      cases hl : decodeLocalDeclsL cnt.toNat 0 xs1 [] with
      | error e => simp [hl] at h
      | ok p2 =>
        rcases p2 with ⟨locs, xs2⟩; simp only [hl] at h
        cases hb : decodeInstrSeqL (bodyLen + 1) false xs2 with
        | error e => simp [hb] at h
        | ok p3 =>
          rcases p3 with ⟨ins, ee, xs3⟩; simp only [hb] at h
          cases ee with
          | true => simp at h
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            cases xs3 with
            | cons _ _ => simp at h
            | nil =>
              simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              have hr0 : (Reader.mk ⟨xs.toArray⟩ 0).toList = xs := Reader.toList_of_zero xs
              have hrem : (Reader.mk ⟨xs.toArray⟩ 0).remaining = bodyLen := by
                rw [Reader.remaining_eq_toList_length, hr0, hlen]
              obtain ⟨r1, hr1, htl1, _, _⟩ := decodeU32_of_list hr0 hc
              obtain ⟨r2, hr2, htl2⟩ :=
                decodeLocalDecls_of_list fnIdx cnt.toNat 0 r1 xs1 [] locs xs2 htl1 hl
              obtain ⟨r3, hr3, htl3⟩ :=
                decodeInstrSeq_of_list (bodyLen + 1) false r2 xs2 ins false [] htl2 hb
              have hemp := Reader.ensureEmpty_of_toList s!"function {fnIdx} code body" htl3
              unfold decodeFuncBody
              simp only [Bind.bind, Except.bind, hr1, hcap,
                Bool.false_eq_true, ↓reduceIte, hr2, hrem, hr3, hemp]

theorem decodeExportEntries_of_list (numFuncs numTables numMems numGlobals : Nat) :
    ∀ (rem : Nat) (r : Reader) (xs : List UInt8) (seen : StrSet)
      (rev exps : List (Nat × String)) (rest : List UInt8),
      r.toList = xs →
      decodeExportEntriesL numFuncs numTables numMems numGlobals rem xs seen rev =
        .ok (exps, rest) →
      ∃ r',
        decodeExportEntries numFuncs numTables numMems numGlobals rem r seen rev =
          .ok (exps, r') ∧
        r'.toList = rest
  | 0, r, xs, seen, rev, exps, rest, hr, h => by
    simp only [decodeExportEntriesL, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨r, rfl, hr⟩
  | rem + 1, r, xs, seen, rev, exps, rest, hr, h => by
    simp only [decodeExportEntriesL, Bind.bind, Except.bind] at h
    cases hlen : decodeU32L xs with
    | error e => simp [hlen] at h
    | ok p1 =>
      rcases p1 with ⟨nlen, xs1⟩; simp only [hlen] at h
      split at h
      · cases h
      · rename_i hge
        have hsplit : xs1 = xs1.take nlen.toNat ++ xs1.drop nlen.toNat :=
          (List.take_append_drop nlen.toNat xs1).symm
        have htakeLen : (xs1.take nlen.toNat).length = nlen.toNat := by
          rw [List.length_take]; omega
        cases hutf : String.fromUTF8? ⟨(xs1.take nlen.toNat).toArray⟩ with
        | none => simp [hutf] at h
        | some nameStr =>
          simp only [hutf] at h
          split at h
          · cases h
          · rename_i hnotSeen
            cases hdrop : xs1.drop nlen.toNat with
            | nil => simp [hdrop] at h
            | cons kind xs3 =>
              simp only [hdrop] at h
              split at h
              · cases h
              · rename_i hkindOk
                cases hidx : decodeU32L xs3 with
                | error e => simp [hidx] at h
                | ok p2 =>
                  rcases p2 with ⟨itemIdx, xs4⟩; simp only [hidx] at h
                  obtain ⟨r1, hr1, htl1, hb1, hpos1⟩ := decodeU32_of_list hr hlen
                  have htl1' : r1.toList = xs1.take nlen.toNat ++ (kind :: xs3) :=
                    htl1.trans (hsplit.trans (congrArg (xs1.take nlen.toNat ++ ·) hdrop))
                  obtain ⟨hrb, htl2, _⟩ :=
                    Reader.readBytes_of_toList (by rw [hb1]; exact hpos1) htl1'
                  have hrb' : r1.readBytes nlen.toNat =
                      .ok (⟨(xs1.take nlen.toNat).toArray⟩,
                        { r1 with pos := r1.pos + nlen.toNat }) := by
                    simpa only [htakeLen] using hrb
                  have htl2' : ({ r1 with pos := r1.pos + nlen.toNat } : Reader).toList =
                      kind :: xs3 := by simpa only [htakeLen] using htl2
                  obtain ⟨hrk, htl3, _⟩ := Reader.readU8_of_toList htl2'
                  obtain ⟨r4, hr4, htl4, _, _⟩ := decodeU32_of_list htl3 hidx
                  simp only [decodeExportEntries, Bind.bind, Except.bind, hr1, hrb', hutf,
                    hnotSeen, Bool.false_eq_true, ↓reduceIte, hrk, hkindOk, hr4]
                  split at h
                  · split at h
                    · cases h
                    · rename_i hok
                      simp only [hok, ↓reduceIte, Pure.pure, Except.pure] at h ⊢
                      exact decodeExportEntries_of_list numFuncs numTables numMems numGlobals
                        rem r4 xs4 (seen.insert nameStr) ((itemIdx.toNat, nameStr) :: rev)
                        exps rest htl4 h
                  · split at h
                    · cases h
                    · rename_i hok
                      simp only [hok, ↓reduceIte, Pure.pure, Except.pure] at h ⊢
                      exact decodeExportEntries_of_list numFuncs numTables numMems numGlobals
                        rem r4 xs4 (seen.insert nameStr) rev exps rest htl4 h
                  · split at h
                    · cases h
                    · rename_i hok
                      simp only [hok, ↓reduceIte, Pure.pure, Except.pure] at h ⊢
                      exact decodeExportEntries_of_list numFuncs numTables numMems numGlobals
                        rem r4 xs4 (seen.insert nameStr) rev exps rest htl4 h
                  · split at h
                    · cases h
                    · rename_i hok
                      simp only [hok, ↓reduceIte, Pure.pure, Except.pure] at h ⊢
                      exact decodeExportEntries_of_list numFuncs numTables numMems numGlobals
                        rem r4 xs4 (seen.insert nameStr) rev exps rest htl4 h
                  · simp only [Pure.pure, Except.pure] at h ⊢
                    exact decodeExportEntries_of_list numFuncs numTables numMems numGlobals
                      rem r4 xs4 (seen.insert nameStr) rev exps rest htl4 h

theorem decodeExportSection_of_list {numFuncs numTables numMems numGlobals : Nat}
    {xs : List UInt8} {exps : List (Nat × String)}
    (h : decodeExportSectionL numFuncs numTables numMems numGlobals xs = .ok exps) :
    decodeExportSectionChecked numFuncs numTables numMems numGlobals ⟨⟨xs.toArray⟩, 0⟩ =
      .ok exps := by
  simp only [decodeExportSectionL, Bind.bind, Except.bind] at h
  cases hc : decodeU32L xs with
  | error e => simp [hc] at h
  | ok p1 =>
    rcases p1 with ⟨cnt, xs1⟩; simp only [hc] at h
    cases he :
        decodeExportEntriesL numFuncs numTables numMems numGlobals cnt.toNat xs1 .empty [] with
    | error e => simp [he] at h
    | ok p2 =>
      rcases p2 with ⟨es, xs2⟩; simp only [he] at h
      cases xs2 with
      | cons _ _ => simp at h
      | nil =>
        simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Except.ok.injEq] at h
        subst h
        obtain ⟨r1, hr1, htl1, _, _⟩ := decodeU32_of_list (Reader.toList_of_zero xs) hc
        obtain ⟨r2, hr2, htl2⟩ :=
          decodeExportEntries_of_list numFuncs numTables numMems numGlobals
            cnt.toNat r1 xs1 .empty [] es [] htl1 he
        have hemp := Reader.ensureEmpty_of_toList "export section" htl2
        simp [decodeExportSectionChecked, Bind.bind, Except.bind, hr1, hr2, hemp]

/-! ## 5. Core -> Raw Instruction & Code-Section Equivalence -/

/-- Lift a core `WInstr` into `RawWInstr`. -/
@[expose] def WInstr.toRaw : WInstr → RawWInstr
  | .block bt body => .block bt (body.map WInstr.toRaw)
  | .loop bt body => .loop bt (body.map WInstr.toRaw)
  | .if_ bt tb eb => .if_ bt (tb.map WInstr.toRaw) (eb.map WInstr.toRaw)
  | other => .leaf other

/-- Lift a core `WFunc` into an exported `RawWFunc`. -/
@[expose] def WFunc.toRawExported (f : WFunc) : RawWFunc :=
  { name := f.name, typeIdx := f.typeIdx, locals := f.locals,
    body := f.body.map WInstr.toRaw, isExported := true }

private def isLeafInstr : WInstr → Bool
  | .block _ _ | .loop _ _ | .if_ _ _ _ => false
  | _ => true

private theorem toRaw_eq_leaf_of_isLeaf {ins : WInstr} (h : isLeafInstr ins = true) :
    ins.toRaw = .leaf ins := by
  cases ins <;> (try simp [isLeafInstr] at h) <;> simp [WInstr.toRaw]

private theorem decodePureOp?_toRaw {opByte : UInt8} {ins : WInstr}
    (hp : decodePureOp? opByte = some ins) : ins.toRaw = .leaf ins := by
  have hall : ∀ b : UInt8,
      (match decodePureOp? b with | none => true | some x => isLeafInstr x) = true := by
    decide
  have hb := hall opByte
  rw [hp] at hb
  exact toRaw_eq_leaf_of_isLeaf hb

mutual
theorem decodeInstrSeq_toRaw :
    ∀ (fuel : Nat) (stopOnElse : Bool) (r : Reader) (ins : List WInstr) (ee : Bool) (r' : Reader),
      decodeInstrSeq fuel stopOnElse r = .ok (ins, ee, r') →
      decodeRawInstrSeq fuel stopOnElse r = .ok (ins.map WInstr.toRaw, ee, r')
  | 0, _, _, _, _, _, h => by simp [decodeInstrSeq] at h
  | fuel + 1, stopOnElse, r, ins, ee, r', h => by
    simp only [decodeInstrSeq, Bind.bind, Except.bind] at h
    cases hr : r.readU8 with
    | error e => simp [hr] at h
    | ok p =>
      rcases p with ⟨opByte, r1⟩; simp only [hr] at h
      simp only [decodeRawInstrSeq, Bind.bind, Except.bind, hr]
      split at h
      · rename_i h0b
        simp only [h0b, ↓reduceIte] at h ⊢
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩; rfl
      · rename_i h0b; simp only [h0b] at h ⊢
        split at h
        · rename_i h05; simp only [h05, ↓reduceIte] at h ⊢
          split at h
          · rename_i hs
            simp only [hs, ↓reduceIte] at h ⊢
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩; rfl
          · cases h
        · rename_i h05; simp only [h05] at h ⊢
          cases hi : decodeOneInstr fuel opByte r1 with
          | error e => simp [hi] at h
          | ok p1 =>
            rcases p1 with ⟨i, r2⟩; simp only [hi] at h
            cases hrest : decodeInstrSeq fuel stopOnElse r2 with
            | error e => simp [hrest] at h
            | ok p2 =>
              rcases p2 with ⟨tl, ee2, r3⟩
              simp only [hrest, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, rfl⟩
              rw [decodeOneInstr_toRaw fuel opByte r1 i r2 hi]
              simp only []
              rw [decodeInstrSeq_toRaw fuel stopOnElse r2 tl ee2 r3 hrest]
              rfl

theorem decodeOneInstr_toRaw :
    ∀ (fuel : Nat) (opByte : UInt8) (r : Reader) (i : WInstr) (r' : Reader),
      decodeOneInstr fuel opByte r = .ok (i, r') →
      decodeOneRawInstr fuel opByte r = .ok (i.toRaw, r')
  | 0, _, _, _, _, h => by simp [decodeOneInstr] at h
  | fuel + 1, opByte, r, i, r', h => by
    simp only [decodeOneInstr, decodeOneRawInstr] at h ⊢
    cases hp : decodePureOp? opByte with
    | some ins =>
      simp only [hp, Pure.pure, Except.pure] at h ⊢
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rw [decodePureOp?_toRaw hp]
    | none =>
      simp only [hp] at h ⊢
      cases hl : decodeLoadOp? opByte with
      | some triple =>
        rcases triple with ⟨ty, w, sg⟩
        simp only [hl, Bind.bind, Except.bind, Pure.pure, Except.pure] at h ⊢
        cases ha : decodeMemArg r with
        | error e => simp [ha] at h
        | ok p =>
          rcases p with ⟨arg, r1⟩
          simp only [ha, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩; simp [WInstr.toRaw]
      | none =>
        simp only [hl] at h ⊢
        cases hs : decodeStoreOp? opByte with
        | some pair =>
          rcases pair with ⟨ty, w⟩
          simp only [hs, Bind.bind, Except.bind, Pure.pure, Except.pure] at h ⊢
          cases ha : decodeMemArg r with
          | error e => simp [ha] at h
          | ok p =>
            rcases p with ⟨arg, r1⟩
            simp only [ha, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩; simp [WInstr.toRaw]
        | none =>
          simp only [hs] at h ⊢
          split at h
          · simp only [Bind.bind, Except.bind] at h ⊢
            cases hbt : decodeBlockTy r with
            | error e => simp [hbt] at h
            | ok p1 =>
              rcases p1 with ⟨bt, r1⟩; simp only [hbt] at h ⊢
              cases hb : decodeInstrSeq fuel false r1 with
              | error e => simp [hb] at h
              | ok p2 =>
                rcases p2 with ⟨body, ee, r2⟩; simp only [hb] at h
                cases ee with
                | true => simp at h
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  rw [decodeInstrSeq_toRaw fuel false r1 body false r2 hb]
                  simp [WInstr.toRaw]
          · simp only [Bind.bind, Except.bind] at h ⊢
            cases hbt : decodeBlockTy r with
            | error e => simp [hbt] at h
            | ok p1 =>
              rcases p1 with ⟨bt, r1⟩; simp only [hbt] at h ⊢
              cases hb : decodeInstrSeq fuel false r1 with
              | error e => simp [hb] at h
              | ok p2 =>
                rcases p2 with ⟨body, ee, r2⟩; simp only [hb] at h
                cases ee with
                | true => simp at h
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  rw [decodeInstrSeq_toRaw fuel false r1 body false r2 hb]
                  simp [WInstr.toRaw]
          · simp only [Bind.bind, Except.bind] at h ⊢
            cases hbt : decodeBlockTy r with
            | error e => simp [hbt] at h
            | ok p1 =>
              rcases p1 with ⟨bt, r1⟩; simp only [hbt] at h ⊢
              cases ht : decodeInstrSeq fuel true r1 with
              | error e => simp [ht] at h
              | ok p2 =>
                rcases p2 with ⟨tb, ee, r2⟩; simp only [ht] at h
                rw [decodeInstrSeq_toRaw fuel true r1 tb ee r2 ht]
                cases ee with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
                  simp only [Except.ok.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩; simp [WInstr.toRaw]
                | true =>
                  simp only [↓reduceIte] at h ⊢
                  cases he : decodeInstrSeq fuel false r2 with
                  | error e => simp [he] at h
                  | ok p3 =>
                    rcases p3 with ⟨eb, ee2, r3⟩; simp only [he] at h
                    cases ee2 with
                    | true => simp at h
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq,
                        Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      rw [decodeInstrSeq_toRaw fuel false r2 eb false r3 he]
                      simp [WInstr.toRaw]
          · simp only [Bind.bind, Except.bind] at h ⊢
            cases hu : decodeU32Nat r with
            | error e => simp [hu] at h
            | ok p =>
              rcases p with ⟨idx, r1⟩; simp only [hu, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩; simp [WInstr.toRaw]
          · simp only [Bind.bind, Except.bind] at h ⊢
            cases hu : decodeU32Nat r with
            | error e => simp [hu] at h
            | ok p =>
              rcases p with ⟨idx, r1⟩; simp only [hu, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩; simp [WInstr.toRaw]
          · simp only [Bind.bind, Except.bind] at h ⊢
            cases hc : decodeU32 r with
            | error e => simp [hc] at h
            | ok p1 =>
              rcases p1 with ⟨cnt, r1⟩; simp only [hc] at h ⊢
              cases hts : decodeList (r1.remaining + 1) cnt.toNat decodeU32Nat r1 with
              | error e => simp [hts] at h
              | ok p2 =>
                rcases p2 with ⟨ts, r2⟩; simp only [hts] at h ⊢
                cases hd : decodeU32Nat r2 with
                | error e => simp [hd] at h
                | ok p3 =>
                  rcases p3 with ⟨defT, r3⟩
                  simp only [hd, Except.ok.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩; simp [WInstr.toRaw]
          · simp only [Bind.bind, Except.bind] at h ⊢
            cases hu : decodeU32Nat r with
            | error e => simp [hu] at h
            | ok p =>
              rcases p with ⟨idx, r1⟩; simp only [hu, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩; simp [WInstr.toRaw]
          · simp only [Bind.bind, Except.bind] at h ⊢
            cases hu : decodeU32Nat r with
            | error e => simp [hu] at h
            | ok p =>
              rcases p with ⟨idx, r1⟩; simp only [hu, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩; simp [WInstr.toRaw]
          · simp only [Bind.bind, Except.bind] at h ⊢
            cases hu : decodeU32Nat r with
            | error e => simp [hu] at h
            | ok p =>
              rcases p with ⟨idx, r1⟩; simp only [hu, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩; simp [WInstr.toRaw]
          · simp only [Bind.bind, Except.bind] at h ⊢
            cases hu : decodeU32Nat r with
            | error e => simp [hu] at h
            | ok p =>
              rcases p with ⟨idx, r1⟩; simp only [hu, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩; simp [WInstr.toRaw]
          · simp only [Bind.bind, Except.bind] at h ⊢
            cases hu : decodeU32Nat r with
            | error e => simp [hu] at h
            | ok p =>
              rcases p with ⟨idx, r1⟩; simp only [hu, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩; simp [WInstr.toRaw]
          · simp only [Bind.bind, Except.bind] at h ⊢
            cases hz : r.expectZero "memory.size" with
            | error e => simp [hz] at h
            | ok r1 =>
              simp only [hz, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩; simp [WInstr.toRaw]
          · simp only [Bind.bind, Except.bind] at h ⊢
            cases hz : r.expectZero "memory.grow" with
            | error e => simp [hz] at h
            | ok r1 =>
              simp only [hz, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩; simp [WInstr.toRaw]
          · simp only [Bind.bind, Except.bind] at h ⊢
            cases hc : decodeS32 r with
            | error e => simp [hc] at h
            | ok p =>
              rcases p with ⟨c, r1⟩; simp only [hc, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩; simp [WInstr.toRaw]
          · simp only [Bind.bind, Except.bind] at h ⊢
            cases hc : decodeS64 r with
            | error e => simp [hc] at h
            | ok p =>
              rcases p with ⟨c, r1⟩; simp only [hc, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩; simp [WInstr.toRaw]
          · simp only [Bind.bind, Except.bind] at h ⊢
            cases hsub : decodeU32 r with
            | error e => simp [hsub] at h
            | ok p =>
              rcases p with ⟨subOp, r1⟩; simp only [hsub] at h ⊢
              split at h
              · rename_i hsub10
                simp only [hsub10]
                cases hz1 : r1.expectZero "memory.copy[0]" with
                | error e => simp [hz1] at h
                | ok r2 =>
                  simp only [hz1] at h ⊢
                  cases hz2 : r2.expectZero "memory.copy[1]" with
                  | error e => simp [hz2] at h
                  | ok r3 =>
                    simp only [hz2, Except.ok.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨rfl, rfl⟩; simp [WInstr.toRaw]
              · rename_i hsub11
                simp only [hsub11]
                cases hz1 : r1.expectZero "memory.fill" with
                | error e => simp [hz1] at h
                | ok r2 =>
                  simp only [hz1, Except.ok.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩; simp [WInstr.toRaw]
              · cases h
          · cases h
end

theorem decodeFuncBody_toRaw {fnIdx : Nat} {bodyBytes : ByteArray}
    {locals : List WValTy} {body : List WInstr}
    (h : decodeFuncBody fnIdx bodyBytes = .ok (locals, body)) :
    decodeRawFuncBody fnIdx bodyBytes = .ok (locals, body.map WInstr.toRaw) := by
  simp only [decodeFuncBody, Bind.bind, Except.bind] at h
  cases hc : decodeU32 ⟨bodyBytes, 0⟩ with
  | error e => simp [hc] at h
  | ok p1 =>
    rcases p1 with ⟨cnt, r1⟩; simp only [hc] at h
    split at h
    · cases h
    · rename_i hcap
      cases hl : decodeLocalDecls fnIdx cnt.toNat 0 r1 [] with
      | error e => simp [hl] at h
      | ok p2 =>
        rcases p2 with ⟨locs, r2⟩; simp only [hl] at h
        cases hb : decodeInstrSeq ((Reader.mk bodyBytes 0).remaining + 1) false r2 with
        | error e => simp [hb] at h
        | ok p3 =>
          rcases p3 with ⟨ins, ee, r3⟩; simp only [hb] at h
          cases ee with
          | true => simp at h
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            split at h
            · cases h
            · rename_i u hemp
              simp only [Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              unfold decodeRawFuncBody
              simp only [Bind.bind, Except.bind, hc, hcap,
                Bool.false_eq_true, ↓reduceIte, hl,
                decodeInstrSeq_toRaw _ false r2 ins false r3 hb, hemp]

/-! ## 6. Compositional Sharded Code-Section & 5-Section Module Assembly -/

/-- One encoded function entry in a WebAssembly Code section (`lenBytes ++ bodyBytes`). -/
structure CodeEntry where
  bodyLen : Nat
  lenBytes : List UInt8
  bodyBytes : List UInt8
  deriving Inhabited

/-- Flat byte contribution of a single `CodeEntry` in a Code section payload. -/
@[expose] def CodeEntry.rawBytes (e : CodeEntry) : List UInt8 :=
  e.lenBytes ++ e.bodyBytes

/-- Independent per-function decode proof obligation (zero cross-function dependencies). -/
@[expose] def CodeEntry.Ok (e : CodeEntry) (wf : WFunc) : Prop :=
  decodeU32L e.lenBytes = .ok (UInt32.ofNat e.bodyLen, []) ∧
    e.bodyBytes.length = e.bodyLen ∧
    e.bodyLen < 2 ^ 32 ∧
    decodeFuncBodyL e.bodyLen e.bodyBytes = .ok (wf.locals, wf.body)

/-- Sharded pairwise relation matching `CodeEntry`s against `WFunc`s. -/
inductive CodeShardOk : List CodeEntry → List WFunc → Prop where
  | nil : CodeShardOk [] []
  | cons {e : CodeEntry} {wf : WFunc} {es : List CodeEntry} {wfs : List WFunc} :
      CodeEntry.Ok e wf → CodeShardOk es wfs → CodeShardOk (e :: es) (wf :: wfs)

theorem CodeShardOk.append {e1 e2 : List CodeEntry} {f1 f2 : List WFunc}
    (h1 : CodeShardOk e1 f1) (h2 : CodeShardOk e2 f2) :
    CodeShardOk (e1 ++ e2) (f1 ++ f2) := by
  induction h1 with
  | nil => exact h2
  | cons he _ ih => exact .cons he ih

theorem CodeShardOk.length_eq {es : List CodeEntry} {fs : List WFunc}
    (h : CodeShardOk es fs) : es.length = fs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg (· + 1) ih

private theorem zipIdx_filter_map_eq (funcs : List WFunc) :
    ∀ (base i : Nat) (hi : i < funcs.length),
      (((funcs.zipIdx base).filter (fun p => p.2 == base + i)).map (fun p => p.1.name)) =
        [funcs[i].name] := by
  induction funcs with
  | nil => intro _ _ h; simp at h
  | cons f fs ih =>
    intro base i hi
    cases i with
    | zero =>
      simp only [List.zipIdx_cons, Nat.add_zero, List.filter_cons, beq_self_eq_true, ↓reduceIte,
        List.map_cons, List.getElem_cons_zero, List.cons.injEq, true_and]
      have hnone : ∀ p ∈ fs.zipIdx (base + 1), (p.2 == base) = false := by
        intro p hp
        have hge : base + 1 ≤ p.2 := by
          obtain ⟨k, hk, hEq⟩ := List.mem_zipIdx hp
          omega
        exact beq_false_of_ne (by omega)
      rw [List.filter_eq_nil_iff.mpr (by intro p hp; simp [hnone p hp]), List.map_nil]
    | succ i' =>
      have hne : (base == base + (i' + 1)) = false := beq_false_of_ne (by omega)
      simp only [List.zipIdx_cons, List.filter_cons, hne, Bool.false_eq_true, ↓reduceIte,
        List.getElem_cons_succ]
      have hadd : base + (i' + 1) = (base + 1) + i' := by omega
      rw [hadd]
      exact ih (base + 1) i' (by simp at hi; omega)

/-- Canonical `(idx, name)` export table matching every function in `funcs`. -/
@[expose] def canonicalFnExports (funcs : List WFunc) : List (Nat × String) :=
  (funcs.zipIdx 0).map fun p => (p.2, p.1.name)

theorem canonicalFnExports_filter (funcs : List WFunc) {i : Nat} (hi : i < funcs.length) :
    ((canonicalFnExports funcs).filter (·.1 == i)).map (·.2) = [funcs[i].name] := by
  have h1 := zipIdx_filter_map_eq funcs 0 i hi
  simp only [Nat.zero_add] at h1
  rw [canonicalFnExports, List.filter_map, List.map_map]
  exact h1

private theorem decodeCodeEntries_sim (types : List WFuncTy) (allFuncs : List WFunc) :
    ∀ (entries : List CodeEntry) (subFuncs : List WFunc) (i : Nat) (r : Reader)
      (rest : List UInt8) (usedNames : StrSet) (funcsRev : List WFunc),
      CodeShardOk entries subFuncs →
      allFuncs.drop i = subFuncs →
      r.toList = entries.flatMap CodeEntry.rawBytes ++ rest →
      ∃ r',
        decodeCodeEntries types (allFuncs.map WFunc.typeIdx) (canonicalFnExports allFuncs)
          entries.length i r usedNames funcsRev [] =
          .ok (funcsRev.reverse ++ subFuncs, r') ∧
        decodeRawCodeEntries types (allFuncs.map WFunc.typeIdx) (canonicalFnExports allFuncs)
          entries.length i r usedNames (funcsRev.map WFunc.toRawExported) [] =
          .ok ((funcsRev.reverse ++ subFuncs).map WFunc.toRawExported, r') ∧
        r'.toList = rest
  | [], [], _, r, rest, _, funcsRev, .nil, _, hr => by
    simp only [List.flatMap_nil, List.nil_append] at hr
    refine ⟨r, ?_, ?_, hr⟩
    · simp [decodeCodeEntries]
    · simp [decodeRawCodeEntries, List.map_reverse]
  | e :: es, wf :: wfs, i, r, rest, usedNames, funcsRev, .cons hok hrest, hdrop, hr => by
    rcases hok with ⟨hlenDec, hbodyLen, hlt32, hbodyDec⟩
    have hi : i < allFuncs.length := by
      have hpos : 0 < (allFuncs.drop i).length := by rw [hdrop]; simp
      rw [List.length_drop] at hpos; omega
    have hgetAll : allFuncs[i] = wf := by
      have h0 := List.getElem_drop (xs := allFuncs) (i := i) (j := 0) (h := by simp; omega)
      simp only [Nat.add_zero] at h0
      have h1 : (allFuncs.drop i)[0]'(by rw [hdrop]; simp) = wf := by simp [hdrop]
      exact h0.symm.trans h1
    have hdropNext : allFuncs.drop (i + 1) = wfs := by
      have hstep := List.drop_eq_getElem_cons (l := allFuncs) (i := i) hi
      rw [hdrop] at hstep
      exact (List.cons.inj hstep).2.symm
    have hr' :
        r.toList = e.lenBytes ++ (e.bodyBytes ++ (es.flatMap CodeEntry.rawBytes ++ rest)) := by
      simpa [CodeEntry.rawBytes, List.flatMap_cons, List.append_assoc] using hr
    have huL : decodeU32L (e.lenBytes ++ (e.bodyBytes ++ (es.flatMap CodeEntry.rawBytes ++ rest))) =
        .ok (UInt32.ofNat e.bodyLen, e.bodyBytes ++ (es.flatMap CodeEntry.rawBytes ++ rest)) := by
      simpa using
        decodeU32L_append (suf := e.bodyBytes ++ (es.flatMap CodeEntry.rawBytes ++ rest)) hlenDec
    obtain ⟨r1, hr1, htl1, hb1, hpos1⟩ := decodeU32_of_list hr' huL
    have huNat : (UInt32.ofNat e.bodyLen).toNat = e.bodyBytes.length := by
      rw [hbodyLen, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt32]
    obtain ⟨hrb, htl2, _⟩ := Reader.readBytes_of_toList (by rw [hb1]; exact hpos1) htl1
    have hrb' : r1.readBytes (UInt32.ofNat e.bodyLen).toNat =
        .ok (⟨e.bodyBytes.toArray⟩, { r1 with pos := r1.pos + e.bodyBytes.length }) := by
      rw [huNat]; exact hrb
    have hfb : decodeFuncBody i ⟨e.bodyBytes.toArray⟩ = .ok (wf.locals, wf.body) :=
      decodeFuncBody_of_list hbodyLen hbodyDec
    have hfbRaw : decodeRawFuncBody i ⟨e.bodyBytes.toArray⟩ =
        .ok (wf.locals, wf.body.map WInstr.toRaw) :=
      decodeFuncBody_toRaw hfb
    have htIdx : (allFuncs.map WFunc.typeIdx)[i]?.getD 0 = wf.typeIdx := by
      simp [hi, hgetAll]
    have hexp : ((canonicalFnExports allFuncs).filter (·.1 == i)).map (·.2) = [wf.name] := by
      simpa [hgetAll] using canonicalFnExports_filter allFuncs hi
    obtain ⟨rEnd, hCore, hRaw, htlEnd⟩ :=
      decodeCodeEntries_sim types allFuncs es wfs (i + 1)
        { r1 with pos := r1.pos + e.bodyBytes.length }
        rest usedNames (wf :: funcsRev) hrest hdropNext htl2
    have hwfEq : (⟨wf.name, wf.typeIdx, wf.locals, wf.body⟩ : WFunc) = wf := by cases wf; rfl
    have hwfRawEq : (⟨wf.name, wf.typeIdx, wf.locals, wf.body.map WInstr.toRaw, true⟩ : RawWFunc) =
        wf.toRawExported := by rfl
    refine ⟨rEnd, ?_, ?_, htlEnd⟩
    · simp only [List.length_cons, decodeCodeEntries, Bind.bind, Except.bind, hr1, hrb', hfb,
        htIdx, hexp, mkExportAliases, List.map_nil, List.reverse_nil, List.nil_append, hwfEq]
      simpa [List.reverse_cons, List.append_assoc] using hCore
    · simp only [List.length_cons, decodeRawCodeEntries, Bind.bind, Except.bind, hr1, hrb', hfbRaw,
        htIdx, hexp, mkRawExportAliases, List.map_nil, List.reverse_nil, List.nil_append,
        hwfRawEq]
      simpa [List.reverse_cons, List.append_assoc, List.map_append] using hRaw

theorem decodeCodeSection_of_entries {types : List WFuncTy} {funcs : List WFunc}
    {countBytes : List UInt8} {entries : List CodeEntry}
    (hcnt : decodeU32L countBytes = .ok (UInt32.ofNat funcs.length, []))
    (hcntLt : funcs.length < 2 ^ 32)
    (hshard : CodeShardOk entries funcs) :
    let payload := countBytes ++ entries.flatMap CodeEntry.rawBytes
    decodeCodeSection ⟨⟨payload.toArray⟩, 0⟩ funcs.length types (funcs.map WFunc.typeIdx)
        (canonicalFnExports funcs) = .ok funcs ∧
    decodeRawCodeSection ⟨⟨payload.toArray⟩, 0⟩ funcs.length types (funcs.map WFunc.typeIdx)
        (canonicalFnExports funcs) = .ok (funcs.map WFunc.toRawExported) := by
  intro payload
  have hlenEq : entries.length = funcs.length := hshard.length_eq
  have hr0 : (Reader.mk ⟨payload.toArray⟩ 0).toList =
      countBytes ++ entries.flatMap CodeEntry.rawBytes := Reader.toList_of_zero payload
  have huL : decodeU32L (countBytes ++ entries.flatMap CodeEntry.rawBytes) =
      .ok (UInt32.ofNat funcs.length, entries.flatMap CodeEntry.rawBytes) := by
    simpa using decodeU32L_append (suf := entries.flatMap CodeEntry.rawBytes) hcnt
  obtain ⟨r1, hr1, htl1, _, _⟩ := decodeU32_of_list hr0 huL
  have hcntNat : (UInt32.ofNat funcs.length).toNat = funcs.length := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hcntLt]
  have htl1' : r1.toList = entries.flatMap CodeEntry.rawBytes ++ [] := by simpa using htl1
  obtain ⟨rEnd, hCore, hRaw, htlEnd⟩ :=
    decodeCodeEntries_sim types funcs entries funcs 0 r1 []
      ((canonicalFnExports funcs).foldl (fun s (_, nm) => s.insert nm) StrSet.empty) []
      hshard (by simp) htl1'
  have hemp := Reader.ensureEmpty_of_toList "code section" htlEnd
  rw [hlenEq] at hCore hRaw
  simp only [List.map_nil, List.reverse_nil, List.nil_append] at hCore hRaw
  constructor
  · unfold decodeCodeSection
    simp only [Bind.bind, Except.bind, hr1, hcntNat, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte, hCore, hemp]
  · unfold decodeRawCodeSection
    simp only [Bind.bind, Except.bind, hr1, hcntNat, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte]
    have hRaw' : decodeRawCodeEntries types (funcs.map WFunc.typeIdx) (canonicalFnExports funcs)
        funcs.length 0 r1
        ((canonicalFnExports funcs).foldl (fun s x => s.insert x.2) StrSet.empty) [] [] =
        .ok (funcs.map WFunc.toRawExported, rEnd) := hRaw
    rw [hRaw']; simp only [hemp]

/-- Standard 8-byte WebAssembly binary header (`\0asm\x01\x00\x00\x00`). -/
@[expose] def wasmHeaderBytes : List UInt8 :=
  [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00]

/-- Frame one WebAssembly section: `secId :: (lenBytes ++ payload)`. -/
@[expose] def frameSection (secId : UInt8) (lenBytes payload : List UInt8) : List UInt8 :=
  secId :: (lenBytes ++ payload)

private theorem peel_section {r : Reader} {secId : UInt8}
    {lenBytes payload rest : List UInt8}
    (hr : r.toList = frameSection secId lenBytes payload ++ rest)
    (hlen : decodeU32L lenBytes = .ok (UInt32.ofNat payload.length, []))
    (hlt32 : payload.length < 2 ^ 32) :
    r.pos < r.bytes.size ∧
    ∃ r1 r2 rNext,
      r.readU8 = .ok (secId, r1) ∧
      decodeU32 r1 = .ok (UInt32.ofNat payload.length, r2) ∧
      r2.readBytes (UInt32.ofNat payload.length).toNat = .ok (⟨payload.toArray⟩, rNext) ∧
      rNext.toList = rest ∧ rNext.bytes = r.bytes := by
  have hr' : r.toList = secId :: (lenBytes ++ (payload ++ rest)) := by
    simpa [frameSection, List.cons_append, List.append_assoc] using hr
  have hlt : r.pos < r.bytes.size := by
    have hpos : 0 < r.toList.length := by rw [hr']; simp
    rw [← Reader.remaining_eq_toList_length, Reader.remaining] at hpos; omega
  obtain ⟨hr0, htl1, _⟩ := Reader.readU8_of_toList hr'
  have huL : decodeU32L (lenBytes ++ (payload ++ rest)) =
      .ok (UInt32.ofNat payload.length, payload ++ rest) := by
    simpa using decodeU32L_append (suf := payload ++ rest) hlen
  obtain ⟨r2, hr2, htl2, hb2, hpos2⟩ := decodeU32_of_list htl1 huL
  have hlenNat : (UInt32.ofNat payload.length).toNat = payload.length := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt32]
  obtain ⟨hrb, htl3, _⟩ := Reader.readBytes_of_toList (by rw [hb2]; exact hpos2) htl2
  have hrb' : r2.readBytes (UInt32.ofNat payload.length).toNat =
      .ok (⟨payload.toArray⟩, { r2 with pos := r2.pos + payload.length }) := by
    rw [hlenNat]; exact hrb
  exact ⟨hlt, { r with pos := r.pos + 1 }, r2, { r2 with pos := r2.pos + payload.length },
    hr0, hr2, hrb', htl3, hb2⟩

/-- Assemble a standard 5-section core WebAssembly binary (`Type`, `Func`, `Memory`, `Export`,
`Code`) and prove simultaneously that BOTH `decodeWasmBytes` and `decodeRawWasmBytes` decode it
to the exact target module in `O(1)` section-peeling steps. -/
theorem decodeCoreAndRaw_of_sections5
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
  have hbsList : bs.data.toList =
      wasmHeaderBytes ++ (frameSection 1 l1 p1 ++ frameSection 3 l3 p3 ++
        frameSection 5 l5 p5 ++ frameSection 7 l7 p7 ++ frameSection 10 l10 p10) := by
    simp [bs, List.append_assoc]
  have hbsGe8 : ¬(bs.size < 8) := by
    have hsz : bs.size = bs.data.toList.length := by
      rw [ByteArray.size, Array.size_eq_length_toList]
    rw [hsz, hbsList, List.length_append]
    simp [wasmHeaderBytes]
  have hmagic : bs.extract 0 4 = ⟨#[0x00, 0x61, 0x73, 0x6D]⟩ := by
    cases hba : bs.extract 0 4 with
    | mk arr =>
      congr 1; apply Array.ext'
      have h1 : arr.toList = (bs.extract 0 4).data.toList := by rw [hba]
      rw [h1, byteArray_extract_toList, hbsList]; rfl
  have hver : bs.extract 4 8 = ⟨#[0x01, 0x00, 0x00, 0x00]⟩ := by
    cases hba : bs.extract 4 8 with
    | mk arr =>
      congr 1; apply Array.ext'
      have h1 : arr.toList = (bs.extract 4 8).data.toList := by rw [hba]
      rw [h1, byteArray_extract_toList, hbsList]; rfl
  have hr0 : (Reader.mk bs 8).toList =
      frameSection 1 l1 p1 ++
        (frameSection 3 l3 p3 ++
          (frameSection 5 l5 p5 ++
            (frameSection 7 l7 p7 ++ (frameSection 10 l10 p10 ++ [])))) := by
    simp [Reader.toList, hbsList, wasmHeaderBytes, List.append_assoc]
  obtain ⟨hlt1, r1a, r1b, r1, hr1u, hr1l, hr1b, htl1, hb1⟩ := peel_section hr0 hl1 hp1Lt
  obtain ⟨hlt3, r3a, r3b, r3, hr3u, hr3l, hr3b, htl3, hb3⟩ := peel_section htl1 hl3 hp3Lt
  obtain ⟨hlt5, r5a, r5b, r5, hr5u, hr5l, hr5b, htl5, hb5⟩ := peel_section htl3 hl5 hp5Lt
  obtain ⟨hlt7, r7a, r7b, r7, hr7u, hr7l, hr7b, htl7, hb7⟩ := peel_section htl5 hl7 hp7Lt
  obtain ⟨hlt10, r10a, r10b, r10, hr10u, hr10l, hr10b, htl10, hb10⟩ := peel_section htl7 hl10 hp10Lt
  have hEndNotLt : ¬(r10.pos < bs.size) := by
    have hrem := Reader.remaining_eq_toList_length r10
    rw [htl10, List.length_nil, Reader.remaining] at hrem
    have hbr : r10.bytes = bs := hb10.trans (hb7.trans (hb5.trans (hb3.trans hb1)))
    rw [hbr] at hrem; omega
  have hlt3' : r1.pos < bs.size := by rwa [hb1] at hlt3
  have hlt5' : r3.pos < bs.size := by rw [hb3, hb1] at hlt5; exact hlt5
  have hlt7' : r5.pos < bs.size := by rw [hb5, hb3, hb1] at hlt7; exact hlt7
  have hlt10' : r7.pos < bs.size := by rw [hb7, hb5, hb3, hb1] at hlt10; exact hlt10
  have hsec7R := decodeExportSection_of_list hsec7
  obtain ⟨hsec10Core, hsec10Raw⟩ :=
    decodeCodeSection_of_entries (types := types) hcnt hcntLt hshard
  have hfuel : bs.size + 100 = (bs.size + 95) + 5 := by omega
  have hlenMap : (funcs.map WFunc.typeIdx).length = funcs.length := List.length_map _
  have h10 : ((1 : UInt8) == 0) = false := by decide
  have h30 : ((3 : UInt8) == 0) = false := by decide
  have h50 : ((5 : UInt8) == 0) = false := by decide
  have h70 : ((7 : UInt8) == 0) = false := by decide
  have ha0 : ((10 : UInt8) == 0) = false := by decide
  constructor
  · simp only [decodeWasmBytes, decodeCoreSections, hbsGe8,
      Bool.false_eq_true, ↓reduceIte, hmagic, hver, bne_self_eq_false]
    rw [hfuel]
    simp only [decodeCoreSectionsLoop, hlt1, hlt3', hlt5', hlt7', hlt10', hEndNotLt, ↓reduceIte,
      Bind.bind, Except.bind, hr1u, hr1l, hr1b, hr3u, hr3l, hr3b, hr5u, hr5l, hr5b, hr7u, hr7l,
      hr7b, hr10u, hr10l, hr10b, coreSectionRank, hsec1, hsec3, hsec5, hlenMap, h10, h30, h50,
      h70, ha0, Pure.pure, Except.pure, Except.map, Bool.false_eq_true]
    simp only [Nat.not_le.mpr (by decide : 0 < 1), Nat.not_le.mpr (by decide : 1 < 3),
      Nat.not_le.mpr (by decide : 3 < 5), Nat.not_le.mpr (by decide : 5 < 7),
      Nat.not_le.mpr (by decide : 7 < 11), List.length_nil, ↓reduceIte, hsec7R]
    dsimp only [p10]; rw [hsec10Core]
    simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  · simp only [decodeRawWasmBytes, hbsGe8,
      Bool.false_eq_true, ↓reduceIte, hmagic, hver, bne_self_eq_false]
    rw [hfuel]
    simp only [decodeRawSectionsLoop, hlt1, hlt3', hlt5', hlt7', hlt10', hEndNotLt, ↓reduceIte,
      Bind.bind, Except.bind, hr1u, hr1l, hr1b, hr3u, hr3l, hr3b, hr5u, hr5l, hr5b, hr7u, hr7l,
      hr7b, hr10u, hr10l, hr10b, wasmSectionRank, hsec1, hsec3, hsec5, hlenMap, h10, h30, h50,
      h70, ha0, Pure.pure, Except.pure, Bool.false_eq_true]
    simp only [Nat.not_le.mpr (by decide : 0 < 1), Nat.not_le.mpr (by decide : 1 < 3),
      Nat.not_le.mpr (by decide : 3 < 5), Nat.not_le.mpr (by decide : 5 < 7),
      Nat.not_le.mpr (by decide : 7 < 11), List.length_nil, ↓reduceIte, hsec7R]
    dsimp only [p10]; rw [hsec10Raw]
    simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-! ## 7. Core-to-Normalizer Bridge (`decodeNormalizeWasm_of_core`) -/

/-- Canonical pass-through `WNormConfig` for already-normalized core Wasm modules (`auxBytes = 0`,
`inlineRounds = 0`, `resetSpOnExportedEntry = false`). -/
@[expose] def coreNormCfg : WNormConfig :=
  { isolatedState := false, inlineRounds := 0, resetSpOnExportedEntry := false }

mutual
/-- Check that a core instruction has no `global.get`, no `.func` block type, and all direct call
targets `< numFuncs`. -/
@[expose] def coreInstrNormClean (numFuncs : Nat) : WInstr → Bool
  | .block (.func _) _ | .loop (.func _) _ | .if_ (.func _) _ _ => false
  | .block _ body | .loop _ body => coreSeqNormClean numFuncs body
  | .if_ _ tb eb => coreSeqNormClean numFuncs tb && coreSeqNormClean numFuncs eb
  | .global_get _ => false
  | .call idx => idx < numFuncs
  | _ => true

@[expose] def coreSeqNormClean (numFuncs : Nat) : List WInstr → Bool
  | [] => true
  | i :: rest => coreInstrNormClean numFuncs i && coreSeqNormClean numFuncs rest
end

/-- Check that every function type in `types` has `params.length ≤ maxWasmParams`. -/
@[expose] def checkTypesParamsLe (types : List WFuncTy) : Bool :=
  types.all fun ft => decide (ft.params.length ≤ maxWasmParams)

/-- Check that every function in `funcs` has `typeIdx < numTypes`. -/
@[expose] def checkFuncTypeIdxs (numTypes : Nat) (funcs : List WFunc) : Bool :=
  funcs.all fun f => decide (f.typeIdx < numTypes)

/-- Structurally recursive signature-interning loop over a list of type indices. -/
@[expose] def internTypeIdxsLoop (rawTypes : Array WFuncTy) :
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
@[expose] def checkTypesInternFixed (types : List WFuncTy) (typeIdxs : List Nat) : Bool :=
  let rawTypes := types.toArray
  let (typesArr, fnIdxs) := internTypeIdxsLoop rawTypes typeIdxs #[] #[]
  typesArr == rawTypes && fnIdxs == typeIdxs.toArray

mutual
private theorem scanRawSeq_of_coreClean (fnParams : Array (List WValTy))
    (hAllLe : ∀ k, (hk : k < fnParams.size) → fnParams[k].length ≤ maxWasmParams) :
    ∀ (ins : List WInstr) (called : NatSet),
      coreSeqNormClean fnParams.size ins = true →
      ∃ called', scanRawSeq #[] fnParams maxWasmParams (ins.map WInstr.toRaw) {} called =
        .ok ({}, called')
  | [], called, _ => ⟨called, rfl⟩
  | i :: rest, called, hclean => by
    simp only [coreSeqNormClean, Bool.and_eq_true] at hclean
    obtain ⟨c1, h1⟩ := scanRawInstr_of_coreClean fnParams hAllLe i called hclean.1
    obtain ⟨c2, h2⟩ := scanRawSeq_of_coreClean fnParams hAllLe rest c1 hclean.2
    exact ⟨c2, by simp only [List.map_cons, scanRawSeq, Bind.bind, Except.bind, h1, h2]⟩

private theorem scanRawInstr_of_coreClean (fnParams : Array (List WValTy))
    (hAllLe : ∀ k, (hk : k < fnParams.size) → fnParams[k].length ≤ maxWasmParams) :
    ∀ (i : WInstr) (called : NatSet),
      coreInstrNormClean fnParams.size i = true →
      ∃ called', scanRawInstr #[] fnParams maxWasmParams i.toRaw {} called =
        .ok ({}, called')
  | .block bt body, called, hclean => by
    cases bt with
    | func _ => simp [coreInstrNormClean] at hclean
    | empty | val _ | inline _ =>
      simp only [coreInstrNormClean] at hclean
      simpa [WInstr.toRaw, scanRawInstr] using
        scanRawSeq_of_coreClean fnParams hAllLe body called hclean
  | .loop bt body, called, hclean => by
    cases bt with
    | func _ => simp [coreInstrNormClean] at hclean
    | empty | val _ | inline _ =>
      simp only [coreInstrNormClean] at hclean
      simpa [WInstr.toRaw, scanRawInstr] using
        scanRawSeq_of_coreClean fnParams hAllLe body called hclean
  | .if_ bt tb eb, called, hclean => by
    cases bt with
    | func _ => simp [coreInstrNormClean] at hclean
    | empty | val _ | inline _ =>
      simp only [coreInstrNormClean, Bool.and_eq_true] at hclean
      obtain ⟨c1, h1⟩ := scanRawSeq_of_coreClean fnParams hAllLe tb called hclean.1
      obtain ⟨c2, h2⟩ := scanRawSeq_of_coreClean fnParams hAllLe eb c1 hclean.2
      exact ⟨c2, by simp only [WInstr.toRaw, scanRawInstr, Bind.bind, Except.bind, h1, h2]⟩
  | .global_get _, _, hclean => by simp [coreInstrNormClean] at hclean
  | .call idx, called, hclean => by
    have hlt : idx < fnParams.size := by simpa [coreInstrNormClean] using hclean
    have hget : fnParams[idx]? = some fnParams[idx] := Array.getElem?_eq_getElem hlt
    have hle : fnParams[idx].length ≤ maxWasmParams := hAllLe idx hlt
    refine ⟨called.insert idx, ?_⟩
    simp [WInstr.toRaw, scanRawInstr, hget, hle]
  | .unreachable, called, _ | .nop, called, _ | .br _, called, _ | .br_if _, called, _
  | .br_table _ _, called, _ | .return_, called, _ | .drop, called, _ | .select, called, _
  | .local_get _, called, _ | .local_set _, called, _ | .local_tee _, called, _
  | .load _ _ _ _, called, _ | .store _ _ _, called, _ | .aux_load _ _, called, _
  | .aux_store _ _, called, _ | .memory_size, called, _ | .memory_grow, called, _
  | .memory_copy, called, _ | .memory_fill, called, _ | .i32_const _, called, _
  | .i64_const _, called, _ | .eqz _, called, _ | .unop _ _, called, _
  | .binop _ _, called, _ | .relop _ _, called, _ | .wrap_i64, called, _
  | .extend_i32_s, called, _ | .extend_i32_u, called, _ =>
    ⟨called, by simp [WInstr.toRaw, scanRawInstr]⟩
end

mutual
private theorem rewriteRawSeq_of_coreClean (ctx : FnRewriteCtx)
    (hshift : ctx.fnShift = 0)
    (hAllLe : ∀ k, (hk : k < ctx.fnParams.size) → ctx.fnParams[k].length ≤ ctx.cfg.maxParams) :
    ∀ (ins : List WInstr) (acc : Array WInstr) (typesArr : Array WFuncTy),
      coreSeqNormClean ctx.fnParams.size ins = true →
      rewriteRawSeq ctx (ins.map WInstr.toRaw) acc typesArr =
        .ok (acc ++ ins.toArray, typesArr)
  | [], acc, typesArr, _ => by simp [rewriteRawSeq]
  | i :: rest, acc, typesArr, hclean => by
    simp only [coreSeqNormClean, Bool.and_eq_true] at hclean
    have h1 := rewriteRawInstr_of_coreClean ctx hshift hAllLe i acc typesArr hclean.1
    have h2 := rewriteRawSeq_of_coreClean ctx hshift hAllLe rest (acc.push i) typesArr hclean.2
    simp only [List.map_cons, rewriteRawSeq, Bind.bind, Except.bind, h1, h2]
    congr 1; congr 1
    apply Array.ext'; simp

private theorem rewriteRawInstr_of_coreClean (ctx : FnRewriteCtx)
    (hshift : ctx.fnShift = 0)
    (hAllLe : ∀ k, (hk : k < ctx.fnParams.size) → ctx.fnParams[k].length ≤ ctx.cfg.maxParams) :
    ∀ (i : WInstr) (acc : Array WInstr) (typesArr : Array WFuncTy),
      coreInstrNormClean ctx.fnParams.size i = true →
      rewriteRawInstr ctx i.toRaw acc typesArr = .ok (acc.push i, typesArr)
  | .block bt body, acc, typesArr, hclean => by
    cases bt with
    | func _ => simp [coreInstrNormClean] at hclean
    | empty | val _ | inline _ =>
      simp only [coreInstrNormClean] at hclean
      have hb := rewriteRawSeq_of_coreClean ctx hshift hAllLe body #[] typesArr hclean
      simp [WInstr.toRaw, rewriteRawInstr, Bind.bind, Except.bind, remapBlockTy, hb]
  | .loop bt body, acc, typesArr, hclean => by
    cases bt with
    | func _ => simp [coreInstrNormClean] at hclean
    | empty | val _ | inline _ =>
      simp only [coreInstrNormClean] at hclean
      have hb := rewriteRawSeq_of_coreClean ctx hshift hAllLe body #[] typesArr hclean
      simp [WInstr.toRaw, rewriteRawInstr, Bind.bind, Except.bind, remapBlockTy, hb]
  | .if_ bt tb eb, acc, typesArr, hclean => by
    cases bt with
    | func _ => simp [coreInstrNormClean] at hclean
    | empty | val _ | inline _ =>
      simp only [coreInstrNormClean, Bool.and_eq_true] at hclean
      have ht := rewriteRawSeq_of_coreClean ctx hshift hAllLe tb #[] typesArr hclean.1
      have he := rewriteRawSeq_of_coreClean ctx hshift hAllLe eb #[] typesArr hclean.2
      simp [WInstr.toRaw, rewriteRawInstr, Bind.bind, Except.bind, remapBlockTy, ht, he]
  | .global_get _, _, _, hclean => by simp [coreInstrNormClean] at hclean
  | .call idx, acc, typesArr, hclean => by
    have hlt : idx < ctx.fnParams.size := by simpa [coreInstrNormClean] using hclean
    have hget : ctx.fnParams[idx]? = some ctx.fnParams[idx] := Array.getElem?_eq_getElem hlt
    have hle : ctx.fnParams[idx].length ≤ ctx.cfg.maxParams := hAllLe idx hlt
    simp [WInstr.toRaw, rewriteRawInstr, hget, hle, hshift]
  | .unreachable, _, _, _ | .nop, _, _, _ | .br _, _, _, _ | .br_if _, _, _, _
  | .br_table _ _, _, _, _ | .return_, _, _, _ | .drop, _, _, _ | .select, _, _, _
  | .local_get _, _, _, _ | .local_set _, _, _, _ | .local_tee _, _, _, _
  | .load _ _ _ _, _, _, _ | .store _ _ _, _, _, _ | .aux_load _ _, _, _, _
  | .aux_store _ _, _, _, _ | .memory_size, _, _, _ | .memory_grow, _, _, _
  | .memory_copy, _, _, _ | .memory_fill, _, _, _ | .i32_const _, _, _, _
  | .i64_const _, _, _, _ | .eqz _, _, _, _ | .unop _ _, _, _, _
  | .binop _ _, _, _, _ | .relop _ _, _, _, _ | .wrap_i64, _, _, _
  | .extend_i32_s, _, _, _ | .extend_i32_u, _, _, _ =>
    by simp [WInstr.toRaw, rewriteRawInstr]
end

private theorem collectFnParamsLoop_of_core (rawTypes : Array WFuncTy)
    (hTyLe : ∀ k, (hk : k < rawTypes.size) → rawTypes[k].params.length ≤ maxWasmParams) :
    ∀ (fs : List WFunc) (base : Nat) (acc : Array (List WValTy)),
      (∀ f ∈ fs, f.typeIdx < rawTypes.size) →
      collectFnParamsLoop rawTypes maxWasmParams (fs.map WFunc.toRawExported) base acc false =
        .ok (acc ++ (fs.map fun f => rawTypes[f.typeIdx]!.params).toArray, false)
  | [], _, acc, _ => by simp [collectFnParamsLoop]
  | f :: fs, base, acc, hvalid => by
    have hf : f.typeIdx < rawTypes.size := hvalid f (by simp)
    have hget : rawTypes[f.typeIdx]? = some rawTypes[f.typeIdx] := Array.getElem?_eq_getElem hf
    have hbang : rawTypes[f.typeIdx]! = rawTypes[f.typeIdx] := getElem!_pos rawTypes f.typeIdx hf
    have hnotGt : decide (rawTypes[f.typeIdx].params.length > maxWasmParams) = false := by
      have := hTyLe f.typeIdx hf; simp only [decide_eq_false_iff_not]; omega
    have ih := collectFnParamsLoop_of_core rawTypes hTyLe fs (base + 1)
      (acc.push rawTypes[f.typeIdx].params) (fun g hg => hvalid g (by simp [hg]))
    simp only [List.map_cons, collectFnParamsLoop, WFunc.toRawExported, hget, hnotGt,
      Bool.false_or]
    rw [ih, hbang]
    congr 1; congr 1
    apply Array.ext'
    simp only [Array.toList_append, Array.toList_push, List.append_assoc, List.singleton_append]

private theorem scanFuncsLoop_of_core (fnParams : Array (List WValTy))
    (hAllLe : ∀ k, (hk : k < fnParams.size) → fnParams[k].length ≤ maxWasmParams) :
    ∀ (fs : List WFunc) (statsAcc : Array FnNormStats) (called : NatSet),
      (∀ f ∈ fs, coreSeqNormClean fnParams.size f.body = true) →
      ∃ calledEnd,
        scanFuncsLoop #[] fnParams maxWasmParams (fs.map WFunc.toRawExported) statsAcc called 0 =
          .ok (statsAcc ++ Array.replicate fs.length ({} : FnNormStats), calledEnd, 0)
  | [], statsAcc, called, _ => ⟨called, by simp [scanFuncsLoop]⟩
  | f :: fs, statsAcc, called, hclean => by
    obtain ⟨c1, h1⟩ := scanRawSeq_of_coreClean fnParams hAllLe f.body called (hclean f (by simp))
    obtain ⟨cEnd, ih⟩ := scanFuncsLoop_of_core fnParams hAllLe fs (statsAcc.push {}) c1
      (fun g hg => hclean g (by simp [hg]))
    refine ⟨cEnd, ?_⟩
    have hmax0 : max (0 : Nat) 0 = 0 := rfl
    simp only [List.map_cons, scanFuncsLoop, WFunc.toRawExported, Bind.bind, Except.bind, h1, hmax0]
    rw [ih]
    congr 1; congr 1
    apply Array.ext'
    simp only [Array.toList_append, Array.toList_push, Array.toList_replicate, List.length_cons,
      List.replicate_succ, List.append_assoc, List.singleton_append]

private theorem internFuncTypesLoop_eq_idxLoop (rawTypes : Array WFuncTy) :
    ∀ (fs : List WFunc) (typesAcc : Array WFuncTy) (idxAcc : Array Nat),
      internFuncTypesLoop rawTypes maxWasmParams (fs.map WFunc.toRawExported) typesAcc idxAcc =
        internTypeIdxsLoop rawTypes (fs.map WFunc.typeIdx) typesAcc idxAcc
  | [], _, _ => rfl
  | f :: fs, typesAcc, idxAcc => by
    simp only [List.map_cons, internFuncTypesLoop, internTypeIdxsLoop, WFunc.toRawExported]
    exact internFuncTypesLoop_eq_idxLoop rawTypes fs _ _

private theorem normFuncsLoop_of_core (rawTypes : Array WFuncTy)
    (fnParams : Array (List WValTy)) (calledFns : NatSet) (fnNewTypeIdxs : Array Nat)
    (statsArr : Array FnNormStats)
    (hAllLe : ∀ k, (hk : k < fnParams.size) → fnParams[k].length ≤ maxWasmParams) :
    ∀ (fs : List WFunc) (base : Nat) (typesArr : Array WFuncTy) (outAcc : Array WFunc),
      (∀ k, (hk : k < fs.length) →
        base + k < fnParams.size ∧
        fnNewTypeIdxs[base + k]! = fs[k].typeIdx ∧
        statsArr[base + k]! = {} ∧
        coreSeqNormClean fnParams.size fs[k].body = true) →
      normFuncsLoop coreNormCfg rawTypes fnParams #[] calledFns none false 0 none 0 0
        fnNewTypeIdxs statsArr (fs.map WFunc.toRawExported) base typesArr outAcc =
        .ok (typesArr, outAcc ++ fs.toArray)
  | [], _, typesArr, outAcc, _ => by simp [normFuncsLoop]
  | f :: fs, base, typesArr, outAcc, hall => by
    have h0 := hall 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0
    rcases h0 with ⟨hbp, hti0, hst0, hcl0⟩
    have hparamsLe : (fnParams[base]!).length ≤ maxWasmParams := by
      rw [getElem!_pos fnParams base hbp]; exact hAllLe base hbp
    have hspNil : (fnParams[base]!).drop maxWasmParams = [] :=
      List.drop_eq_nil_of_le hparamsLe
    have hnorm1 : normalizeOneFunc coreNormCfg rawTypes fnParams #[] calledFns
        none false 0 none 0 0 base f.toRawExported fnNewTypeIdxs[base]! statsArr[base]! typesArr =
        .ok (f, typesArr) := by
      cases f with
      | mk fnName fnTIdx fnLocs fnBody =>
        simp only [WFunc.toRawExported] at hti0 hcl0 ⊢
        have hrw := rewriteRawSeq_of_coreClean
          { cfg := coreNormCfg, rawTypes := rawTypes, fnParams := fnParams, globalLocs := #[],
            fnShift := 0, spTmpIdx := (fnParams[base]!).length + fnLocs.length,
            i64GlobTmpIdx := (fnParams[base]!).length + fnLocs.length,
            i32ArgBase := (fnParams[base]!).length + fnLocs.length,
            i64ArgBase := (fnParams[base]!).length + fnLocs.length,
            auxSpSlot? := none, auxStackBase := 0, auxStackTop := 0 }
          rfl hAllLe fnBody #[] typesArr hcl0
        simp only [coreNormCfg] at hrw
        unfold normalizeOneFunc
        simp only [hti0, hst0, hspNil, coreNormCfg, List.isEmpty_nil, Bool.not_true,
          Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.replicate_zero,
          List.nil_append, List.append_nil, Nat.add_zero, Bind.bind, Except.bind, hrw,
          Array.empty_append]
    have ih := normFuncsLoop_of_core rawTypes fnParams calledFns fnNewTypeIdxs statsArr hAllLe
      fs (base + 1) typesArr (outAcc.push f) (fun k hk => by
        have hk' := hall (k + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at hk'
        have hadd : base + (k + 1) = base + 1 + k := by omega
        rwa [← hadd])
    simp only [List.map_cons, normFuncsLoop, Bind.bind, Except.bind, hnorm1]
    rw [ih]
    congr 1; congr 1
    apply Array.ext'; simp

/-- Universal core-to-normalizer theorem: any clean core `WModule` (`globals = []`, `dataSegs = []`,
all types `≤ maxWasmParams` in first-use order, no `.func` block types / `global.get`, valid call
targets) passes through `normalizeRawModule coreNormCfg` identically. -/
theorem normalizeRawModule_of_core {types : List WFuncTy} {funcs : List WFunc}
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
  have hTyLe' : ∀ k, (hk : k < rawTypes.size) → rawTypes[k].params.length ≤ maxWasmParams := by
    intro k hk
    have hmem : rawTypes[k] ∈ types := by
      simp [rawTypes]
    exact of_decide_eq_true (List.all_eq_true.mp hTyLe rawTypes[k] hmem)
  have hIdxValid : ∀ f ∈ funcs, f.typeIdx < rawTypes.size := by
    intro f hf
    have h := of_decide_eq_true (List.all_eq_true.mp hIdxOk f hf)
    simpa [rawTypes] using h
  have hEmpCap : Array.emptyWithCapacity (α := List WValTy) funcs.length = #[] := by
    apply Array.ext'; simp
  have hLoop1 := collectFnParamsLoop_of_core rawTypes hTyLe' funcs 0 #[] hIdxValid
  rw [Array.empty_append] at hLoop1
  let fnParamsArr : Array (List WValTy) := (funcs.map fun f => rawTypes[f.typeIdx]!.params).toArray
  have hfnParamsSize : fnParamsArr.size = funcs.length := by simp [fnParamsArr]
  have hAllLe : ∀ k, (hk : k < fnParamsArr.size) → fnParamsArr[k].length ≤ maxWasmParams := by
    intro k hk
    have hk' : k < funcs.length := by simpa [hfnParamsSize] using hk
    have hf : funcs[k] ∈ funcs := List.getElem_mem hk'
    have hti : funcs[k].typeIdx < rawTypes.size := hIdxValid funcs[k] hf
    have hget : fnParamsArr[k] = rawTypes[funcs[k].typeIdx]!.params := by
      simp [fnParamsArr]
    rw [hget, getElem!_pos rawTypes funcs[k].typeIdx hti]
    exact hTyLe' funcs[k].typeIdx hti
  have hClean' : ∀ f ∈ funcs, coreSeqNormClean fnParamsArr.size f.body = true := by
    intro f hf; rw [hfnParamsSize]; exact List.all_eq_true.mp hClean f hf
  obtain ⟨calledEnd, hLoop2⟩ := scanFuncsLoop_of_core fnParamsArr hAllLe funcs #[] .empty hClean'
  rw [Array.empty_append] at hLoop2
  have hEmpStats : Array.emptyWithCapacity (α := FnNormStats) funcs.length = #[] := by
    apply Array.ext'; simp
  have hEmpIdx : Array.emptyWithCapacity (α := Nat) funcs.length = #[] := by
    apply Array.ext'; simp
  have hInternEq :
      internFuncTypesLoop rawTypes maxWasmParams (funcs.map WFunc.toRawExported) #[] #[] =
      (rawTypes, (funcs.map WFunc.typeIdx).toArray) := by
    rw [internFuncTypesLoop_eq_idxLoop]
    unfold checkTypesInternFixed at hIntern
    simp only [Bool.and_eq_true, beq_iff_eq] at hIntern
    exact Prod.ext hIntern.1 hIntern.2
  have hLoop4 := normFuncsLoop_of_core rawTypes fnParamsArr calledEnd
    (funcs.map WFunc.typeIdx).toArray (Array.replicate funcs.length {}) hAllLe
    funcs 0 rawTypes #[] (fun k hk => by
      simp only [Nat.zero_add]
      have hk1 : k < (funcs.map WFunc.typeIdx).toArray.size := by simp [hk]
      have hk2 : k < (Array.replicate funcs.length ({} : FnNormStats)).size := by simp [hk]
      refine ⟨by simpa [hfnParamsSize] using hk, ?_, ?_, ?_⟩
      · rw [getElem!_pos _ k hk1]; simp
      · rw [getElem!_pos _ k hk2]; simp
      · rw [hfnParamsSize]; exact List.all_eq_true.mp hClean funcs[k] (List.getElem_mem hk))
  rw [Array.empty_append] at hLoop4
  have hEmpOut : Array.emptyWithCapacity (α := WFunc) (funcs.length + 0) = #[] := by
    apply Array.ext'; simp
  have hPlan : planGlobalsAndSlots coreNormCfg
      { types := types, funcs := funcs.map WFunc.toRawExported, memory := memory,
        globals := [], dataSegs := [] } false =
      .ok { immGlobals := [], globalLocs := #[], mutSlots := [], spInit? := none,
            spCanShareG0 := false, needInit := false } := by
    simp [planGlobalsAndSlots, coreNormCfg]
  have hInl : (inlineRawModuleWithStats coreNormCfg
      { types := types, funcs := funcs.map WFunc.toRawExported, memory := memory,
        globals := [], dataSegs := [] }).1 =
      { types := types, funcs := funcs.map WFunc.toRawExported, memory := memory,
        globals := [], dataSegs := [] } := by
    simp [inlineRawModuleWithStats, coreNormCfg]
  have hBody : normalizeRawModuleBody coreNormCfg
      { types := types, funcs := funcs.map WFunc.toRawExported, memory := memory,
        globals := [], dataSegs := [] } =
      .ok { types := types, funcs := funcs, memory := memory, globals := [], dataSegs := [],
            auxBytes := 0, auxInits := [] } := by
    unfold normalizeRawModuleBody
    have hnotGt : ¬(maxWasmParams > maxWasmParams) := by decide
    simp only [coreNormCfg] at hInl
    simp only [coreNormCfg, hnotGt, ↓reduceIte, Bind.bind, Except.bind, List.length_map, hEmpCap]
    rw [hLoop1]
    simp only [hInl, List.length_map, hEmpStats]
    dsimp only [fnParamsArr] at hLoop2 hLoop4
    rw [hLoop2]
    have hPlan' : planGlobalsAndSlots { isolatedState := false, inlineRounds := 0 }
        { types := types, funcs := funcs.map WFunc.toRawExported, memory := memory,
          globals := [], dataSegs := [] } false =
        .ok { immGlobals := [], globalLocs := #[], mutSlots := [], spInit? := none,
              spCanShareG0 := false, needInit := false } := hPlan
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hPlan', hEmpIdx]
    rw [hInternEq]
    simp only [hEmpOut]
    have hLoop4' : normFuncsLoop { isolatedState := false, inlineRounds := 0 } rawTypes
        (funcs.map fun f => rawTypes[f.typeIdx]!.params).toArray #[] calledEnd none false 0
        none 0 0 (funcs.map WFunc.typeIdx).toArray (Array.replicate funcs.length {})
        (funcs.map WFunc.toRawExported) 0 rawTypes #[] =
        .ok (rawTypes, funcs.toArray) := hLoop4
    rw [hLoop4']
  rw [normalizeRawModule, hBody]
  rfl

/-- End-to-end 5-section binary provenance theorem: constructs BOTH `WasmCoreBinaryProv`
(`decodeAndLowerWasm_semScc`) AND `WasmBinaryGuestProv coreNormCfg`
(`decodeNormalizeAndLowerWasm_semScc` / `decodeNormalizeAndLowerWasm_state_semScc`) from
compositional per-section and sharded per-function proofs. -/
theorem binaryProv_of_sections5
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
  obtain ⟨hCore, hRaw⟩ :=
    decodeCoreAndRaw_of_sections5 hl1 hp1Lt hl3 hp3Lt hl5 hp5Lt hl7 hp7Lt hcnt hcntLt hl10 hp10Lt
      hsec1 hsec3 hsec5 hsec7 hshard
  have hNorm : decodeNormalizeWasm coreNormCfg bs = .ok wm := by
    unfold decodeNormalizeWasm
    simp only [Bind.bind, Except.bind]
    rw [hRaw]
    exact normalizeRawModule_of_core hTyLe hIdxOk hIntern hClean
  exact ⟨⟨hCore, hval⟩, ⟨hNorm, hval⟩⟩

end LeanQbe.T.Wasm
