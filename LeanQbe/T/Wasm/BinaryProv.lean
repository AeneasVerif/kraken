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
2. **Compositional Sharded Code-Section Assembly (`CodeEntry`, `CodeShardOk`):**
   Composes independent per-function `decodeFuncBodyL` proofs directly with `Decode.lean`'s
   unified `List UInt8` binary decoder (`decodeSectionsLoopLG`).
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

/-! ## 2. Compact 64-Bit Little-Endian Word Unpacking & `Reader` Projection -/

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

@[simp, scoped grind hom, scoped grind =]
public theorem Reader.remaining_eq_toList_length (r : Reader) : r.remaining = r.toList.length := by
  dsimp only [Reader.remaining, Reader.toList, ByteArray.size]
  rw [Array.size_eq_length_toList, List.length_drop]

/-! ## 3. Stream Prefix Peeling & `WInstrOps` Core-to-Raw Simulation -/

private theorem reader_zero_toList (xs : List UInt8) :
    (⟨⟨xs.toArray⟩, 0⟩ : Reader).toList = xs := by
  simp [Reader.toList]

private theorem takeDrop_append :
    ∀ (pre acc suf : List UInt8),
      takeDrop pre.length acc (pre ++ suf) = .ok (acc.reverse ++ pre, suf)
  | [], acc, suf => by simp [takeDrop]
  | b :: pre, acc, suf => by
    simpa [takeDrop, List.reverse_cons, List.append_assoc] using
      takeDrop_append pre (b :: acc) suf

private theorem takeDrop_exact (pre suf : List UInt8) :
    takeDrop pre.length [] (pre ++ suf) = .ok (pre, suf) :=
  takeDrop_append pre [] suf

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

private theorem decodeU32L_append_nil {xs : List UInt8} {v : UInt32} (suf : List UInt8)
    (h : decodeU32L xs = .ok (v, [])) : decodeU32L (xs ++ suf) = .ok (v, suf) := by
  obtain ⟨⟨n, tl⟩, hu, hEq⟩ := except_map_ok h; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
  dsimp only [decodeU32L]; rw [decodeULebL_append suf 5 0x70 0 0 xs n [] hu]; rfl

private def WInstr.toRaw (i : WInstr) : RawWInstr := go i
where
  go : WInstr → RawWInstr
    | .block bt body => .block bt (goList body)
    | .loop bt body => .loop bt (goList body)
    | .if_ bt tb eb => .if_ bt (goList tb) (goList eb)
    | other => .leaf other
  goList : List WInstr → List RawWInstr
    | [] => []
    | x :: xs => go x :: goList xs

private def WFunc.toRawExported (f : WFunc) : RawWFunc :=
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

private theorem toRaw_of_isLeaf {i : WInstr} (h : isLeafInstr i = true) :
    i.toRaw = .leaf i := by
  cases i <;> first | rfl | cases h

private theorem decodePureOp?_isLeaf {opByte : UInt8} {ins : WInstr}
    (hp : decodePureOp? opByte = some ins) : isLeafInstr ins = true := by
  have hb := (show ∀ b : UInt8,
    (match decodePureOp? b with | none => true | some x => isLeafInstr x) = true by
      intro ⟨b⟩; revert b; decide) opByte
  rw [hp] at hb; exact hb

private theorem map_isLeaf {α : Type} {x : Except String α} {f : α → WInstr × List UInt8}
    {i : WInstr} {rest : List UInt8} (hf : ∀ a, isLeafInstr (f a).1 = true)
    (h : (x.map f) = .ok (i, rest)) : isLeafInstr i = true := by
  cases x with | error _ => cases h | ok a =>
    rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, _⟩; exact hf a

private theorem ite_isLeaf {c : Prop} [Decidable c]
    {a b : Except String (WInstr × List UInt8)} {i : WInstr} {rest : List UInt8}
    (ha : a = .ok (i, rest) → isLeafInstr i = true)
    (hb : b = .ok (i, rest) → isLeafInstr i = true)
    (h : (if c then a else b) = .ok (i, rest)) : isLeafInstr i = true := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; exact ha h
  · rw [ite_eq_right hc] at h; exact hb h

private theorem decodeLeafInstrL_toRaw {opByte : UInt8} {xs rest : List UInt8} {i : WInstr}
    (h : decodeLeafInstrL opByte xs = .ok (i, rest)) : i.toRaw = .leaf i := by
  apply toRaw_of_isLeaf
  dsimp only [decodeLeafInstrL] at h
  cases hp : decodePureOp? opByte with
  | some ins =>
    rw [hp] at h; rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, _⟩
    exact decodePureOp?_isLeaf hp
  | none =>
    rw [hp] at h
    cases hl : decodeLoadOp? opByte with
    | some t => rcases t with ⟨_, _, _⟩; rw [hl] at h; exact map_isLeaf (fun _ => rfl) h
    | none =>
      rw [hl] at h
      cases hs : decodeStoreOp? opByte with
      | some t => rcases t with ⟨_, _⟩; rw [hs] at h; exact map_isLeaf (fun _ => rfl) h
      | none =>
        rw [hs] at h; dsimp only at h
        refine ite_isLeaf (map_isLeaf fun _ => rfl) ?_ h; intro h
        refine ite_isLeaf (map_isLeaf fun _ => rfl) ?_ h; intro h
        refine ite_isLeaf (map_isLeaf fun _ => rfl) ?_ h; intro h
        refine ite_isLeaf (map_isLeaf fun _ => rfl) ?_ h; intro h
        refine ite_isLeaf (map_isLeaf fun _ => rfl) ?_ h; intro h
        refine ite_isLeaf (map_isLeaf fun _ => rfl) ?_ h; intro h
        refine ite_isLeaf (map_isLeaf fun _ => rfl) ?_ h; intro h
        refine ite_isLeaf (map_isLeaf fun _ => rfl) ?_ h; intro h
        refine ite_isLeaf ?_ ?_ h
        · intro h
          obtain ⟨_, _, h⟩ := except_bind_ok h; obtain ⟨_, _, h⟩ := except_bind_ok h
          obtain ⟨_, _, h⟩ := except_bind_ok h
          rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, _⟩; rfl
        · intro h
          refine ite_isLeaf (map_isLeaf fun _ => rfl) ?_ h; intro h
          refine ite_isLeaf (map_isLeaf fun _ => rfl) ?_ h; intro h
          refine ite_isLeaf (map_isLeaf fun _ => rfl) ?_ h; intro h
          refine ite_isLeaf ?_ (fun h => by cases h) h; intro h
          obtain ⟨_, _, h⟩ := except_bind_ok h
          refine ite_isLeaf ?_ (ite_isLeaf (map_isLeaf fun _ => rfl) (fun h => by cases h)) h
          intro h
          obtain ⟨_, _, h⟩ := except_bind_ok h; obtain ⟨_, _, h⟩ := except_bind_ok h
          rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, _⟩; rfl

mutual
private theorem decodeInstrSeqLG_toRaw :
    ∀ (fuel : Nat) (stopOnElse : Bool) (xs : List UInt8) (ins : List WInstr)
      (ee : Bool) (rest : List UInt8),
      decodeInstrSeqLG coreInstrOps fuel stopOnElse xs = .ok (ins, ee, rest) →
      decodeInstrSeqLG rawInstrOps fuel stopOnElse xs =
        .ok (ins.map WInstr.toRaw, ee, rest)
  | 0, _, _, _, _, _, h | _ + 1, _, [], _, _, _, h => by
    dsimp only [decodeInstrSeqLG] at h; cases h
  | fuel + 1, stopOnElse, opByte :: xs1, ins, ee, rest, h => by
    dsimp only [decodeInstrSeqLG, Bind.bind, Except.bind] at h ⊢
    cases h0b : opByte == 0x0B
    · cases h05 : opByte == 0x05
      · simp only [h0b, h05, Bool.false_eq_true, ↓reduceIte] at h ⊢
        obtain ⟨⟨i, xs2⟩, hi, h⟩ := except_bind_ok h
        obtain ⟨⟨tl, ee2, xs3⟩, htl, h⟩ := except_bind_ok h
        rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        rw [decodeOneInstrLG_toRaw fuel opByte xs1 i xs2 hi]; dsimp only [Except.bind]
        rw [decodeInstrSeqLG_toRaw fuel stopOnElse xs2 tl ee2 xs3 htl]; rfl
      · simp only [h0b, h05, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases stopOnElse <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
        · cases h
        · rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, h2⟩
          rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; rfl
    · simp only [h0b, ↓reduceIte] at h ⊢
      rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; rfl

private theorem decodeOneInstrLG_toRaw :
    ∀ (fuel : Nat) (opByte : UInt8) (xs : List UInt8) (i : WInstr) (rest : List UInt8),
      decodeOneInstrLG coreInstrOps fuel opByte xs = .ok (i, rest) →
      decodeOneInstrLG rawInstrOps fuel opByte xs = .ok (i.toRaw, rest)
  | 0, _, _, _, _, h => by dsimp only [decodeOneInstrLG] at h; cases h
  | fuel + 1, opByte, xs, i, rest, h => by
    dsimp only [decodeOneInstrLG, Bind.bind, Except.bind] at h ⊢
    cases h23 : (opByte == 0x02 || opByte == 0x03)
    · cases h04 : (opByte == 0x04)
      · cases h24 : (opByte == 0x24)
        · simp only [h23, h04, h24, Bool.false_eq_true, ↓reduceIte] at h ⊢
          obtain ⟨⟨ins, xs1⟩, hl, hEq⟩ := except_map_ok h
          rcases Prod.mk.inj hEq with ⟨hins, rfl⟩
          dsimp only [coreInstrOps, id] at hins; subst hins
          change (decodeLeafInstrL opByte xs).map (fun p => (RawWInstr.leaf p.1, p.2)) = _
          rw [hl]; dsimp only [Except.map]; rw [decodeLeafInstrL_toRaw hl]
        · simp only [h23, h04, h24, Bool.false_eq_true, ↓reduceIte, coreInstrOps] at h
          cases h
      · simp only [h23, h04, Bool.false_eq_true, ↓reduceIte] at h ⊢
        obtain ⟨⟨bt, xs1⟩, hbt, h⟩ := except_bind_ok h
        obtain ⟨⟨tb, ee, xs2⟩, ht, h⟩ := except_bind_ok h
        rw [hbt]; dsimp only [Except.bind]
        rw [decodeInstrSeqLG_toRaw fuel true xs1 tb ee xs2 ht]; dsimp only [Except.bind]
        cases ee
        · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
          rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩
          dsimp only [coreInstrOps, rawInstrOps]; rw [toRaw_if]; rfl
        · simp only [↓reduceIte] at h ⊢
          obtain ⟨⟨eb, ee2, xs3⟩, he, h⟩ := except_bind_ok h
          rw [decodeInstrSeqLG_toRaw fuel false xs2 eb ee2 xs3 he]; dsimp only [Except.bind]
          cases ee2
          · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
            rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩
            dsimp only [coreInstrOps, rawInstrOps]; rw [toRaw_if]
          · simp only [↓reduceIte] at h; cases h
    · simp only [h23, ↓reduceIte] at h ⊢
      obtain ⟨⟨bt, xs1⟩, hbt, h⟩ := except_bind_ok h
      obtain ⟨⟨body, ee, xs2⟩, hb, h⟩ := except_bind_ok h
      rw [hbt]; dsimp only [Except.bind]
      rw [decodeInstrSeqLG_toRaw fuel false xs1 body ee xs2 hb]; dsimp only [Except.bind]
      cases ee
      · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
        rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩
        dsimp only [coreInstrOps, rawInstrOps]
        cases opByte == 0x02 <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · rw [toRaw_loop]
        · rw [toRaw_block]
      · simp only [↓reduceIte] at h; cases h
end

private theorem decodeFuncBodyL_toRaw {bodyLen : Nat} {xs : List UInt8}
    {locals : List WValTy} {body : List WInstr}
    (h : decodeFuncBodyL bodyLen xs = .ok (locals, body)) :
    decodeFuncBodyLG rawInstrOps bodyLen xs = .ok (locals, body.map WInstr.toRaw) := by
  dsimp only [decodeFuncBodyL, decodeFuncBodyLG, Bind.bind, Except.bind] at h ⊢
  obtain ⟨⟨cnt, xs1⟩, hc, h⟩ := except_bind_ok h; rw [hc]; dsimp only [Except.bind] at h ⊢
  obtain ⟨hcap, h⟩ := ite_err_ok h; rw [ite_eq_right hcap]
  obtain ⟨⟨locs, xs2⟩, hl, h⟩ := except_bind_ok h; rw [hl]; dsimp only [Except.bind] at h ⊢
  obtain ⟨⟨ins, ee, xs3⟩, hb, h⟩ := except_bind_ok h
  rw [decodeInstrSeqLG_toRaw (bodyLen + 1) false xs2 ins ee xs3 hb]; dsimp only [Except.bind]
  cases ee
  · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    obtain ⟨_, hemp, h⟩ := except_bind_ok h; rw [hemp]; dsimp only [Except.bind]
    rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩; rfl
  · simp only [↓reduceIte] at h; cases h

/-! ## 4. Compositional Sharded Code-Section & Unified 5-Section Module Assembly -/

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

private theorem CodeShardOk.length_eq {es : List CodeEntry} {fs : List WFunc}
    (h : CodeShardOk es fs) : es.length = fs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg (· + 1) ih

private theorem zipIdx_filter_map_eq :
    ∀ (funcs : List WFunc) (base i : Nat), (hi : i < funcs.length) →
      (((funcs.zipIdx base).filter (fun p => p.2 == base + i)).map (fun p => p.1.name)) =
        [funcs[i].name]
  | [], _, _, h => by simp at h
  | _ :: fs, base, 0, _ => by
    simp only [List.zipIdx_cons, Nat.add_zero, List.filter_cons, beq_self_eq_true, ↓reduceIte,
      List.map_cons, List.getElem_cons_zero, List.cons.injEq, true_and]
    have hnone : ∀ p ∈ fs.zipIdx (base + 1), (p.2 == base) = false := fun p hp => by
      obtain ⟨_, _, _⟩ := List.mem_zipIdx hp; exact beq_false_of_ne (by omega)
    rw [List.filter_eq_nil_iff.mpr (fun p hp => by simp [hnone p hp]), List.map_nil]
  | _ :: fs, base, i' + 1, hi => by
    have hne : (base == base + (i' + 1)) = false := beq_false_of_ne (by omega)
    simp only [List.zipIdx_cons, List.filter_cons, hne, Bool.false_eq_true, ↓reduceIte,
      List.getElem_cons_succ]
    rw [show base + (i' + 1) = (base + 1) + i' by omega]
    exact zipIdx_filter_map_eq fs (base + 1) i' (by simp at hi; omega)

/-- Canonical `(idx, name)` export table matching every function in `funcs`. -/
@[expose] public def canonicalFnExports (funcs : List WFunc) : List (Nat × String) :=
  (funcs.zipIdx 0).map fun p => (p.2, p.1.name)

private theorem canonicalFnExports_filter (funcs : List WFunc) {i : Nat} (hi : i < funcs.length) :
    ((canonicalFnExports funcs).filter (·.1 == i)).map (·.2) = [funcs[i].name] := by
  have h1 := zipIdx_filter_map_eq funcs 0 i hi
  simp only [Nat.zero_add] at h1; rw [canonicalFnExports, List.filter_map, List.map_map]; exact h1

/-- Unified parameterized Code-entry loop simulation covering both `WFunc` and `RawWFunc`. -/
private theorem decodeCodeEntriesLG_sim {ι φ : Type} (ops : WInstrOps ι) (liftI : WInstr → ι)
    (mkFn : Sym → Nat → List WValTy → List ι → Bool → φ) (liftF : WFunc → φ)
    (hBody : ∀ len xs locs bd, decodeFuncBodyL len xs = .ok (locs, bd) →
      decodeFuncBodyLG ops len xs = .ok (locs, bd.map liftI))
    (hMk : ∀ wf : WFunc, mkFn wf.name wf.typeIdx wf.locals (wf.body.map liftI) true = liftF wf)
    (types : List WFuncTy) (allFuncs : List WFunc) :
    ∀ (entries : List CodeEntry) (subFuncs : List WFunc) (i : Nat) (usedNames : StrSet)
      (funcsRev : List WFunc),
      CodeShardOk entries subFuncs → allFuncs.drop i = subFuncs →
      decodeCodeEntriesLG ops mkFn types (allFuncs.map WFunc.typeIdx) (canonicalFnExports allFuncs)
        entries.length i (entries.flatMap CodeEntry.rawBytes) usedNames (funcsRev.map liftF) [] =
        .ok ((funcsRev.reverse ++ subFuncs).map liftF, [])
  | [], [], _, _, funcsRev, .nil, _ => by
    dsimp only [List.length_nil, decodeCodeEntriesLG, List.reverse_nil]
    rw [List.append_nil, List.append_nil, List.map_reverse]; rfl
  | e :: es, wf :: wfs, i, usedNames, funcsRev, .cons hok hrest, hdrop => by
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
    let restBytes := es.flatMap CodeEntry.rawBytes
    have huNat : (UInt32.ofNat e.bodyLen).toNat = e.bodyLen := by
      rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt32]
    have htd : takeDrop e.bodyLen [] (e.bodyBytes ++ restBytes) = .ok (e.bodyBytes, restBytes) := by
      rw [← hbodyLen]; exact takeDrop_exact e.bodyBytes restBytes
    have htIdx : (allFuncs.map WFunc.typeIdx)[i]?.getD 0 = wf.typeIdx := by simp [hi, hgetAll]
    have hexp : ((canonicalFnExports allFuncs).filter (·.1 == i)).map (·.2) = [wf.name] := by
      simpa [hgetAll] using canonicalFnExports_filter allFuncs hi
    have ih := decodeCodeEntriesLG_sim ops liftI mkFn liftF hBody hMk types allFuncs
      es wfs (i + 1) usedNames (wf :: funcsRev) hrest hdropNext
    rw [List.flatMap_cons, CodeEntry.rawBytes, List.append_assoc]
    dsimp only [List.length_cons, decodeCodeEntriesLG, Bind.bind, Except.bind]
    rw [decodeU32L_append_nil _ hlenDec]; dsimp only [Except.bind]
    rw [huNat, htd]; dsimp only [Except.bind]
    rw [hBody _ _ _ _ hbodyDec]; dsimp only [Except.bind]
    rw [htIdx, hexp]
    dsimp only [mkExportAliasesG, List.map_nil, List.reverse_nil, List.nil_append]
    rw [hMk wf]
    simpa [List.map_cons, List.reverse_cons, List.append_assoc, List.map_append] using ih

private theorem decodeCodeSectionLG_of_entries {ι φ : Type} (ops : WInstrOps ι) (liftI : WInstr → ι)
    (mkFn : Sym → Nat → List WValTy → List ι → Bool → φ) (liftF : WFunc → φ)
    (hBody : ∀ len xs locs bd, decodeFuncBodyL len xs = .ok (locs, bd) →
      decodeFuncBodyLG ops len xs = .ok (locs, bd.map liftI))
    (hMk : ∀ wf : WFunc, mkFn wf.name wf.typeIdx wf.locals (wf.body.map liftI) true = liftF wf)
    {types : List WFuncTy} {funcs : List WFunc} {countBytes : List UInt8}
    {entries : List CodeEntry}
    (hcnt : decodeU32L countBytes = .ok (UInt32.ofNat funcs.length, []))
    (hcntLt : funcs.length < 2 ^ 32) (hshard : CodeShardOk entries funcs) :
    decodeCodeSectionLG ops mkFn funcs.length types (funcs.map WFunc.typeIdx)
      (canonicalFnExports funcs) (countBytes ++ entries.flatMap CodeEntry.rawBytes) =
      .ok (funcs.map liftF) := by
  have hcntNat : (UInt32.ofNat funcs.length).toNat = funcs.length := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hcntLt]
  have hsim := decodeCodeEntriesLG_sim ops liftI mkFn liftF hBody hMk types funcs
    entries funcs 0
    ((canonicalFnExports funcs).foldl (fun (s : StrSet) x => s.insert x.2) .empty) []
    hshard (by simp)
  rw [hshard.length_eq, List.map_nil] at hsim
  dsimp only [List.reverse_nil, List.nil_append] at hsim
  dsimp only [decodeCodeSectionLG, Bind.bind, Except.bind]
  rw [decodeU32L_append_nil _ hcnt]; dsimp only [Except.bind]
  rw [hcntNat, bne_self_eq_false, ite_eq_right Bool.false_ne_true, hsim]
  rfl

/-- Frame one WebAssembly section: `secId :: (lenBytes ++ payload)`. -/
@[expose] public def frameSection (secId : UInt8) (lenBytes payload : List UInt8) : List UInt8 :=
  secId :: (lenBytes ++ payload)

private theorem peel_sec_header {α : Type} {lenBytes payload rest : List UInt8}
    (hlen : decodeU32L lenBytes = .ok (UInt32.ofNat payload.length, []))
    (hlt32 : payload.length < 2 ^ 32)
    {k : (UInt32 × List UInt8) → (List UInt8 × List UInt8) → Except String α}
    {res : Except String α}
    (hk : k (UInt32.ofNat payload.length, payload ++ rest) (payload, rest) = res) :
    (Bind.bind (decodeU32L ((lenBytes ++ payload) ++ rest)) fun p =>
      Bind.bind (takeDrop p.1.toNat [] p.2) fun q => k p q) = res := by
  have huNat : (UInt32.ofNat payload.length).toNat = payload.length := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt32]
  rw [List.append_assoc]; dsimp only [Bind.bind, Except.bind]
  rw [decodeU32L_append_nil (payload ++ rest) hlen]; dsimp only [Except.bind]
  rw [huNat, takeDrop_exact payload rest]; exact hk

/-- Single unified 5-section theorem proving `decodeSectionsLoopLG` for BOTH `allowExt = false`
(`decodeWasmBytes`) and `allowExt = true` (`decodeRawWasmBytes`). -/
private theorem decodeSectionsLoopLG_sections5 {ι φ : Type} (allowExt : Bool) (ops : WInstrOps ι)
    (mkFn : Sym → Nat → List WValTy → List ι → Bool → φ)
    {types : List WFuncTy} {tis : List Nat} {memory : Option WMemSpec}
    {exps : List (Nat × String)} {outFuncs : List φ}
    {l1 p1 l3 p3 l5 p5 l7 p7 l10 p10 : List UInt8} (fuel : Nat)
    (hl1 : decodeU32L l1 = .ok (UInt32.ofNat p1.length, [])) (hp1Lt : p1.length < 2 ^ 32)
    (hl3 : decodeU32L l3 = .ok (UInt32.ofNat p3.length, [])) (hp3Lt : p3.length < 2 ^ 32)
    (hl5 : decodeU32L l5 = .ok (UInt32.ofNat p5.length, [])) (hp5Lt : p5.length < 2 ^ 32)
    (hl7 : decodeU32L l7 = .ok (UInt32.ofNat p7.length, [])) (hp7Lt : p7.length < 2 ^ 32)
    (hl10 : decodeU32L l10 = .ok (UInt32.ofNat p10.length, [])) (hp10Lt : p10.length < 2 ^ 32)
    (hsec1 : decodeTypeSectionL p1 = .ok types)
    (hsec3 : decodeFuncSectionL p3 = .ok tis)
    (hsec5 : decodeMemorySectionL p5 = .ok memory)
    (hsec7 : decodeExportSectionL tis.length 0 (if memory.isSome then 1 else 0) 0 p7 = .ok exps)
    (hsec10 : decodeCodeSectionLG ops mkFn tis.length types tis exps p10 = .ok outFuncs) :
    decodeSectionsLoopLG allowExt ops mkFn (fuel + 5)
      (frameSection 1 l1 p1 ++ (frameSection 3 l3 p3 ++ (frameSection 5 l5 p5 ++
        (frameSection 7 l7 p7 ++ (frameSection 10 l10 p10 ++ []))))) {} =
      .ok { lastRank := 11, types := types, typeIndices := tis, numTables := 0, memory := memory,
            globals := [], fnExports := exps, funcs := outFuncs, dataSegs := [],
            dataCount? := none, seenCode := true } := by
  let a1 : SecAcc φ := { lastRank := 1, types := types }
  let a3 : SecAcc φ := { a1 with lastRank := 3, typeIndices := tis }
  let a5 : SecAcc φ := { a3 with lastRank := 5, memory := memory }
  let a7 : SecAcc φ := { a5 with lastRank := 7, fnExports := exps }
  let a10 : SecAcc φ := { a7 with lastRank := 11, funcs := outFuncs, seenCode := true }
  have s1 (f rest) : decodeSectionsLoopLG allowExt ops mkFn (f + 1)
      (frameSection 1 l1 p1 ++ rest) {} = decodeSectionsLoopLG allowExt ops mkFn f rest a1 := by
    dsimp only [frameSection, List.cons_append, decodeSectionsLoopLG]
    refine peel_sec_header hl1 hp1Lt ?_
    change Except.bind (Except.map _ (decodeTypeSectionL p1)) _ = _; rw [hsec1]; rfl
  have s3 (f rest) : decodeSectionsLoopLG allowExt ops mkFn (f + 1)
      (frameSection 3 l3 p3 ++ rest) a1 = decodeSectionsLoopLG allowExt ops mkFn f rest a3 := by
    dsimp only [frameSection, List.cons_append, decodeSectionsLoopLG]
    refine peel_sec_header hl3 hp3Lt ?_
    change Except.bind (Except.map _ (decodeFuncSectionL p3)) _ = _; rw [hsec3]; rfl
  have s5 (f rest) : decodeSectionsLoopLG allowExt ops mkFn (f + 1)
      (frameSection 5 l5 p5 ++ rest) a3 = decodeSectionsLoopLG allowExt ops mkFn f rest a5 := by
    dsimp only [frameSection, List.cons_append, decodeSectionsLoopLG]
    refine peel_sec_header hl5 hp5Lt ?_
    change Except.bind (Except.map _ (decodeMemorySectionL p5)) _ = _; rw [hsec5]; rfl
  have s7 (f rest) : decodeSectionsLoopLG allowExt ops mkFn (f + 1)
      (frameSection 7 l7 p7 ++ rest) a5 = decodeSectionsLoopLG allowExt ops mkFn f rest a7 := by
    dsimp only [frameSection, List.cons_append, decodeSectionsLoopLG]
    refine peel_sec_header hl7 hp7Lt ?_
    change Except.bind (Except.map _
      (decodeExportSectionL tis.length 0 (if memory.isSome then 1 else 0) 0 p7)) _ = _
    rw [hsec7]; rfl
  have s10 (f rest) : decodeSectionsLoopLG allowExt ops mkFn (f + 1)
      (frameSection 10 l10 p10 ++ rest) a7 =
      decodeSectionsLoopLG allowExt ops mkFn f rest a10 := by
    dsimp only [frameSection, List.cons_append, decodeSectionsLoopLG]
    refine peel_sec_header hl10 hp10Lt ?_
    change Except.bind (Except.map _
      (decodeCodeSectionLG ops mkFn tis.length types tis exps p10)) _ = _
    rw [hsec10]; rfl
  rw [s1, s3, s5, s7, s10]
  cases fuel <;> (
    dsimp only [decodeSectionsLoopLG, a10, Bool.not]
    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]; rfl)

/-! ## 5. Core-to-Normalizer Bridge (`binaryProv_of_sections5`) -/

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

/-- Check that `types` are already interned in exact first-use order by `typeIdxs`. -/
@[expose] public def checkTypesInternFixed (types : List WFuncTy) (typeIdxs : List Nat) : Bool :=
  let rawTypes := types.toArray
  let (typesArr, fnIdxs) := internTypeIdxsLoop rawTypes typeIdxs #[] #[]
  typesArr == rawTypes && fnIdxs == typeIdxs.toArray

mutual
private theorem scanRawSeq_of_coreClean (fnParams : Array (List WValTy))
    (hAllLe : ∀ k, (hk : k < fnParams.size) → fnParams[k].length ≤ maxWasmParams) :
    ∀ (ins : List WInstr) (called : NatSet), coreSeqNormClean fnParams.size ins = true →
      ∃ called', scanRawSeq #[] fnParams maxWasmParams (ins.map WInstr.toRaw)
        emptyFnNormStats called = .ok (emptyFnNormStats, called')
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
    ∃ called', scanRawInstr #[] fnParams maxWasmParams i.toRaw emptyFnNormStats called =
      .ok (emptyFnNormStats, called') := by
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
    change scanRawInstr #[] fnParams maxWasmParams (.leaf (.call idx)) emptyFnNormStats called = _
    dsimp only [scanRawInstr, WInstr.casesNorm]; rw [Array.getElem?_eq_getElem hlt]; dsimp only
    rw [ite_eq_left (hAllLe idx hlt)]
  | _ => exact ⟨called, rfl⟩
end

mutual
private theorem rewriteRawSeq_of_coreClean (maxP : Nat) (spSlot : UInt32)
    (rawTypes : Array WFuncTy) (fnParams : Array (List WValTy))
    (spT i64T i32B i64B : Nat)
    (hAllLe : ∀ k, (hk : k < fnParams.size) → fnParams[k].length ≤ maxP) :
    ∀ (ins : List WInstr) (acc : Array WInstr) (typesArr : Array WFuncTy),
      coreSeqNormClean fnParams.size ins = true →
      rewriteRawSeq maxP spSlot rawTypes fnParams #[] 0 spT i64T i32B i64B none 0
        (ins.map WInstr.toRaw) acc typesArr = .ok (acc ++ ins.toArray, typesArr)
  | [], acc, typesArr, _ => by
    rw [List.map_nil]; dsimp only [rewriteRawSeq]; rw [Array.append_empty]
  | i :: rest, acc, typesArr, hclean => by
    obtain ⟨h1c, h2c⟩ := Bool.and_eq_true_iff.mp hclean
    have h1 := rewriteRawInstr_of_coreClean maxP spSlot rawTypes fnParams spT i64T i32B i64B
      hAllLe i acc typesArr h1c
    have h2 := rewriteRawSeq_of_coreClean maxP spSlot rawTypes fnParams spT i64T i32B i64B
      hAllLe rest (acc.push i) typesArr h2c
    rw [List.map_cons]; dsimp only [rewriteRawSeq, Bind.bind, Except.bind]
    rw [h1]; dsimp only [Except.bind]; rw [h2]; congr 1; congr 1; apply Array.ext'; simp

private theorem rewriteRawInstr_of_coreClean (maxP : Nat) (spSlot : UInt32)
    (rawTypes : Array WFuncTy) (fnParams : Array (List WValTy))
    (spT i64T i32B i64B : Nat)
    (hAllLe : ∀ k, (hk : k < fnParams.size) → fnParams[k].length ≤ maxP)
    (i : WInstr) (acc : Array WInstr) (typesArr : Array WFuncTy)
    (hclean : coreInstrNormClean fnParams.size i = true) :
    rewriteRawInstr maxP spSlot rawTypes fnParams #[] 0 spT i64T i32B i64B none 0
      i.toRaw acc typesArr = .ok (acc.push i, typesArr) := by
  cases i with
  | block bt body => cases bt with
    | func _ => cases hclean
    | empty | val _ | inline _ =>
      rw [toRaw_block]; dsimp only [rewriteRawInstr, remapBlockTy, Bind.bind, Except.bind]
      rw [rewriteRawSeq_of_coreClean maxP spSlot rawTypes fnParams spT i64T i32B i64B hAllLe
        body #[] typesArr hclean]
      dsimp only [Except.bind]; rw [Array.empty_append, List.toList_toArray]
  | loop bt body => cases bt with
    | func _ => cases hclean
    | empty | val _ | inline _ =>
      rw [toRaw_loop]; dsimp only [rewriteRawInstr, remapBlockTy, Bind.bind, Except.bind]
      rw [rewriteRawSeq_of_coreClean maxP spSlot rawTypes fnParams spT i64T i32B i64B hAllLe
        body #[] typesArr hclean]
      dsimp only [Except.bind]; rw [Array.empty_append, List.toList_toArray]
  | if_ bt tb eb => cases bt with
    | func _ => cases hclean
    | empty | val _ | inline _ =>
      obtain ⟨h1c, h2c⟩ := Bool.and_eq_true_iff.mp hclean
      rw [toRaw_if]; dsimp only [rewriteRawInstr, remapBlockTy, Bind.bind, Except.bind]
      rw [rewriteRawSeq_of_coreClean maxP spSlot rawTypes fnParams spT i64T i32B i64B hAllLe
        tb #[] typesArr h1c]
      dsimp only [Except.bind]
      rw [rewriteRawSeq_of_coreClean maxP spSlot rawTypes fnParams spT i64T i32B i64B hAllLe
        eb #[] typesArr h2c]
      dsimp only [Except.bind]
      rw [Array.empty_append, Array.empty_append, List.toList_toArray, List.toList_toArray]
  | global_get _ => cases hclean
  | call idx =>
    have hlt : idx < fnParams.size := of_decide_eq_true hclean
    change rewriteRawInstr maxP spSlot rawTypes fnParams #[] 0 spT i64T i32B i64B none 0
      (.leaf (.call idx)) acc typesArr = _
    dsimp only [rewriteRawInstr, WInstr.casesNorm]
    rw [Array.getElem?_eq_getElem hlt]; dsimp only
    rw [ite_eq_left (hAllLe idx hlt), Nat.add_zero]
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
          .ok (statsAcc ++ Array.replicate fs.length emptyFnNormStats, calledEnd, 0)
  | [], statsAcc, called, _ => ⟨called, by
      rw [List.map_nil]; dsimp only [List.length_nil, scanFuncsLoop]
      rw [Array.replicate_zero, Array.append_empty]⟩
  | f :: fs, statsAcc, called, hclean => by
    obtain ⟨c1, h1⟩ := scanRawSeq_of_coreClean fnParams hAllLe f.body called (hclean f (by simp))
    obtain ⟨cEnd, ih⟩ := scanFuncsLoop_of_core fnParams hAllLe fs
      (statsAcc.push emptyFnNormStats) c1 (fun g hg => hclean g (by simp [hg]))
    refine ⟨cEnd, ?_⟩
    rw [List.map_cons]; dsimp only [scanFuncsLoop, WFunc.toRawExported, Bind.bind, Except.bind]
    rw [h1]; dsimp only [Except.bind, emptyFnNormStats]
    change scanFuncsLoop #[] fnParams maxWasmParams (fs.map WFunc.toRawExported)
      (statsAcc.push emptyFnNormStats) c1 0 = _
    rw [ih]; congr 1; congr 1; apply Array.ext'
    simp only [Array.toList_append, Array.toList_push, Array.toList_replicate, List.length_cons,
      List.replicate_succ, List.append_assoc, List.singleton_append]
    rfl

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
        statsArr[base + k]! = emptyFnNormStats ∧
        coreSeqNormClean fnParams.size fs[k].body = true) →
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
      have hrw := rewriteRawSeq_of_coreClean maxWasmParams 1020 rawTypes fnParams
        baseLoc baseLoc baseLoc baseLoc hAllLe fnBody #[] typesArr hcl0
      dsimp only [normalizeOneFunc, coreNormCfg, Bind.bind, Except.bind]
      rw [hti0, hst0, hspNil]
      change Except.bind
        (rewriteRawSeq maxWasmParams 1020 rawTypes fnParams #[] 0 baseLoc baseLoc baseLoc baseLoc
          none 0 (fnBody.map WInstr.toRaw) #[] typesArr)
        (fun v => Except.ok (WFunc.mk fnName fnTIdx (fnLocs ++ []) v.1.toList, v.2)) = _
      rw [hrw]; dsimp only [Except.bind]
      rw [List.append_nil, Array.empty_append, List.toList_toArray]
    have ih := normFuncsLoop_of_core rawTypes fnParams calledFns fnNewTypeIdxs statsArr hAllLe
      fs (base + 1) typesArr (outAcc.push f) (fun k hk => by
        have hk' := hall (k + 1) (by simp; omega); simp only [List.getElem_cons_succ] at hk'
        rwa [← (show base + (k + 1) = base + 1 + k by omega)])
    rw [List.map_cons]; dsimp only [normFuncsLoop, Bind.bind, Except.bind]
    rw [hnorm1]; dsimp only [Except.bind]; rw [ih]; congr 1; congr 1; apply Array.ext'; simp

private theorem normalizeRawModule_of_core {types : List WFuncTy} {funcs : List WFunc}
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
    fun k _ => of_decide_eq_true (List.all_eq_true.mp hTyLe rawTypes[k] (by simp [rawTypes]))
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
    (funcs.map WFunc.typeIdx).toArray (Array.replicate funcs.length emptyFnNormStats) hAllLe
    funcs 0 rawTypes #[] (fun k hk => by
      simp only [Nat.zero_add]
      refine ⟨by simpa [hfnParamsSize] using hk,
        by rw [getElem!_pos _ k (by simp [hk])]; simp,
        by rw [getElem!_pos _ k (by simp [hk])]; simp,
        by rw [hfnParamsSize]; exact List.all_eq_true.mp hClean funcs[k] (List.getElem_mem hk)⟩)
  rw [Array.empty_append] at hLoop4
  have hPlan : planGlobalsAndSlots coreNormCfg rawMod false =
      .ok ([], #[], [], none, false, false, 0, [], none, 0, 0) := rfl
  have hInl : (inlineRawModuleWithStats coreNormCfg rawMod).1 = rawMod := rfl
  have hBody : normalizeRawModuleBody coreNormCfg rawMod =
      .ok { types := types, funcs := funcs, memory := memory } := by
    dsimp only [normalizeRawModuleBody, coreNormCfg, Bind.bind, Except.bind]
    rw [ite_eq_right (by decide : ¬(maxWasmParams > maxWasmParams))]
    dsimp only [coreNormCfg] at hInl hPlan hLoop4
    rw [hInl]; dsimp only [rawMod]; rw [hLoop1]; dsimp only [Except.bind]
    dsimp only [fnParamsArr] at hLoop2 hLoop4
    rw [hLoop2]; dsimp only [Except.bind]; rw [Bool.false_and, ite_eq_right Bool.false_ne_true]
    rw [hPlan]; dsimp only [Except.bind, rawTypes] at hInternEq hLoop4 ⊢
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hInternEq]; dsimp only; rw [hLoop4]; rfl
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
  let tail := frameSection 1 l1 p1 ++ (frameSection 3 l3 p3 ++ (frameSection 5 l5 p5 ++
    (frameSection 7 l7 p7 ++ (frameSection 10 l10 p10 ++ []))))
  have hbsList : bs.data.toList = wasmHeaderBytes ++ tail := by
    simp only [bs, tail, List.append_assoc, List.append_nil]
  have hhdr : peelWasmHeaderL bs.data.toList = .ok tail := by
    rw [hbsList]; dsimp only [peelWasmHeaderL, Bind.bind, Except.bind]
    have h8 : wasmHeaderBytes.length = 8 := rfl
    rw [← h8, takeDrop_exact wasmHeaderBytes tail]; rfl
  have hsz : bs.size = (tail.length + 3) + 5 := by
    rw [ByteArray.size, Array.size_eq_length_toList, hbsList, List.length_append]
    have h8 : wasmHeaderBytes.length = 8 := rfl; omega
  have h1L : decodeTypeSectionL p1 = .ok types := by
    simpa [decodeTypeSection, reader_zero_toList] using hsec1
  have h3L : decodeFuncSectionL p3 = .ok (funcs.map WFunc.typeIdx) := by
    simpa [decodeFuncSection, reader_zero_toList] using hsec3
  have h5L : decodeMemorySectionL p5 = .ok memory := by
    simpa [decodeMemorySection, reader_zero_toList] using hsec5
  have hlenMap : (funcs.map WFunc.typeIdx).length = funcs.length := List.length_map _
  have h7L : decodeExportSectionL (funcs.map WFunc.typeIdx).length 0
      (if memory.isSome then 1 else 0) 0 p7 = .ok (canonicalFnExports funcs) := by
    rw [hlenMap]; exact hsec7
  have h10Core : decodeCodeSectionLG coreInstrOps mkCoreWFunc (funcs.map WFunc.typeIdx).length
      types (funcs.map WFunc.typeIdx) (canonicalFnExports funcs) p10 = .ok funcs := by
    rw [hlenMap]
    simpa [List.map_id'] using decodeCodeSectionLG_of_entries coreInstrOps id mkCoreWFunc id
      (fun _ _ _ _ h => by simpa [decodeFuncBodyL, List.map_id'] using h)
      (fun wf => by cases wf; simp [mkCoreWFunc]) hcnt hcntLt hshard
  have h10Raw : decodeCodeSectionLG rawInstrOps RawWFunc.mk (funcs.map WFunc.typeIdx).length
      types (funcs.map WFunc.typeIdx) (canonicalFnExports funcs) p10 =
      .ok (funcs.map WFunc.toRawExported) := by
    rw [hlenMap]
    exact decodeCodeSectionLG_of_entries rawInstrOps WInstr.toRaw RawWFunc.mk WFunc.toRawExported
      (fun _ _ _ _ h => decodeFuncBodyL_toRaw h) (fun _ => rfl) hcnt hcntLt hshard
  have hCore : decodeWasmBytes bs = .ok wm := by
    dsimp only [decodeWasmBytes, Bind.bind, Except.bind]
    rw [hhdr, hsz]; dsimp only [Except.bind]
    rw [decodeSectionsLoopLG_sections5 false coreInstrOps mkCoreWFunc (tail.length + 3)
      hl1 hp1Lt hl3 hp3Lt hl5 hp5Lt hl7 hp7Lt hl10 hp10Lt h1L h3L h5L h7L h10Core]
  have hRaw : decodeRawWasmBytes bs =
      .ok { types := types, funcs := funcs.map WFunc.toRawExported, memory := memory,
            globals := [], dataSegs := [] } := by
    dsimp only [decodeRawWasmBytes, Bind.bind, Except.bind]
    rw [hhdr, hsz]; dsimp only [Except.bind]
    rw [decodeSectionsLoopLG_sections5 true rawInstrOps RawWFunc.mk (tail.length + 3)
      hl1 hp1Lt hl3 hp3Lt hl5 hp5Lt hl7 hp7Lt hl10 hp10Lt h1L h3L h5L h7L h10Raw]
  exact ⟨⟨hCore, hval⟩, ⟨by
    dsimp only [decodeNormalizeWasm, Bind.bind, Except.bind]; rw [hRaw]
    exact normalizeRawModule_of_core hTyLe hIdxOk hIntern hClean, hval⟩⟩

end LeanQbe.T.Wasm
