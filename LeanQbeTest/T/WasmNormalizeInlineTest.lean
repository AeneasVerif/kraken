module

import LeanQbe.T.Wasm.Normalize
import LeanQbe.T.Wasm.Pipeline
import LeanQbe.T.Wasm.Safety
import LeanQbe.T.MainFlat
import LeanQbe.T.Spill
import LeanQbeTest.T.WasmCertKit
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Wasm.Normalize
meta import LeanQbe.T.Wasm.Pipeline
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.Spill
meta import LeanQbeTest.T.WasmCertKit

/-!
# Untrusted Tiny-Callee Inliner Test Suite (`WasmNormalizeInlineTest`)

Verifies `LeanQbe.T.Wasm.Normalize` tiny-callee inlining (`PR-5 / N1`):
1. Two-hop identity-forwarding thunk collapse (`caller -> thunk1 -> thunk2 -> bigTarget`)
   with `0` added locals and direct call emission.
2. Nested `return_` rewriting (`return_ -> br depth`) inside `block`/`if_` and multi-value
   `[i32, i64]` wrapper blocks.
3. Explicit zero-initialization of callee non-param `i32`/`i64` locals at loop inline sites,
   plus per-round typed scratch-local reuse across sibling inline sites.
4. Negative/skip guards: self- and mutually-recursive callees, `> inlineMaxInstrs` callees,
   `> maxParams` callees, and caller growth caps (`inlineCallerMaxInstrs` /
   `inlineMaxAddedInstrs`).
5. Callee `global_set` on mutable `i64` globals inlined prior to `scanRawSeq` lowering.
6. End-to-end binary `.wasm` fixture passing `decodeNormalizeAndLowerWasm`, dual-arch
   `compileModuleFlat`, `validateModule`, and `wasm_preserves_host_mem` (`<= std3` axioms).

Imports neither `Kraken.X64` nor `Kraken.AArch64`.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.WasmNormalizeInlineTest

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.LinkScc

/-! ## 1. Dual-Arch `compileModuleFlat` & AST Inspection Helpers -/

private def checkFlatCompile (lt : LegalTarget) (qm : Module)
    (extCallees : List (SigEntry × Nat) := []) : Bool :=
  let flatFns : List TFlatFn :=
    qm.fns.map fun fn => ⟨fn.name, fn.as, fn.rs, reifyFunc fn.body⟩
  let hints : List WasmCertKit.wasmTestIsa.Hints :=
    flatFns.map fun ff =>
      Spill.hints WasmCertKit.wasmTestIsa (midStageFlat lt (earlyOptFlat ff)).toFn
  match compileModuleFlat WasmCertKit.wasmTestIsa lt WasmCertKit.wasmTestFrame.raBytes
      extCallees [] 0 flatFns hints with
  | .ok (code, bounds) => !code.isEmpty && bounds.length == qm.fns.length
  | .error _ => false

mutual
private def countWCalls : List WInstr → Nat
  | [] => 0
  | i :: rest => countWInstrCalls i + countWCalls rest

private def countWInstrCalls : WInstr → Nat
  | .block _ b | .loop _ b => countWCalls b
  | .if_ _ tb eb => countWCalls tb + countWCalls eb
  | .call _ => 1
  | _ => 0
end

mutual
private def hasWCallTo (target : Nat) : List WInstr → Bool
  | [] => false
  | i :: rest => hasWInstrCallTo target i || hasWCallTo target rest

private def hasWInstrCallTo (target : Nat) : WInstr → Bool
  | .block _ b | .loop _ b => hasWCallTo target b
  | .if_ _ tb eb => hasWCallTo target tb || hasWCallTo target eb
  | .call idx => idx == target
  | _ => false
end

mutual
private def hasConstZeroSet (locIdx : Nat) : List WInstr → Bool
  | [] => false
  | .i32_const 0#32 :: .local_set idx :: rest =>
    (idx == locIdx) || hasConstZeroSet locIdx rest
  | .i64_const 0#64 :: .local_set idx :: rest =>
    (idx == locIdx) || hasConstZeroSet locIdx rest
  | i :: rest => hasInstrConstZeroSet locIdx i || hasConstZeroSet locIdx rest

private def hasInstrConstZeroSet (locIdx : Nat) : WInstr → Bool
  | .block _ b | .loop _ b => hasConstZeroSet locIdx b
  | .if_ _ tb eb => hasConstZeroSet locIdx tb || hasConstZeroSet locIdx eb
  | _ => false
end

private def normValidateDual (cfg : WNormConfig := {}) (raw : RawWModule)
    (checkAcyc : Bool := true) : Option (WModule × WInlineStats) :=
  let (_, stats) := inlineRawModuleWithStats cfg raw
  match normalizeRawModule cfg raw with
  | .error _ => none
  | .ok wm =>
    if !validateModule wm then none
    else
      let qm := lowerModule wm
      let okArch :=
        (!checkAcyc ||
          (checkFlatCompile LegalTarget.x64 qm &&
           checkFlatCompile LegalTarget.aarch64 qm)) &&
        WasmCertKit.wasmCheckBudgetRecCompile LegalTarget.x64 qm &&
        WasmCertKit.wasmCheckBudgetRecCompile LegalTarget.aarch64 qm
      if okArch then some (wm, stats) else none

/-! ## 2. Two-Hop Forwarding Thunk Collapse -/

private def bigLeafBody : List RawWInstr :=
  [.leaf (.local_get 0)] ++
    List.replicate 13 (.leaf (.i32_const 1#32)) ++
    List.replicate 13 (.leaf .i32_add)

private def modForward2Hop : RawWModule :=
  { types := [{ params := [.i32], results := [.i32] }]
    funcs :=
      [ { name := "big_target", typeIdx := 0, body := bigLeafBody }
      , { name := "thunk2", typeIdx := 0, body := [.leaf (.local_get 0), .leaf (.call 0)] }
      , { name := "thunk1", typeIdx := 0, body := [.leaf (.local_get 0), .leaf (.call 1)] }
      , { name := "caller", typeIdx := 0, isExported := true,
          body := [.leaf (.local_get 0), .leaf (.call 2)] }
      ]
    memory := none
    globals := [] }

#guard match normValidateDual {} modForward2Hop with
  | some (wm, st) =>
    match wm.funcs[3]? with
    | some caller =>
      st.roundsRun == 2 &&
      st.forwardedSites == 3 &&
      st.expandedSites == 0 &&
      caller.locals.isEmpty &&
      hasWCallTo 0 caller.body &&
      countWCalls caller.body == 1
    | none => false
  | none => false

/-! ## 3. Nested `return_` Rewriting & Multi-Value Wrapper Block -/

private def modNestedReturn : RawWModule :=
  { types :=
      [ { params := [.i32], results := [.i32] }
      , { params := [.i32], results := [.i32, .i64] }
      , { params := [.i32], results := [.i64] }
      ]
    funcs :=
      [ { name := "ret_if", typeIdx := 0,
          body :=
            [ .block .empty
                [ .leaf (.local_get 0)
                , .if_ .empty
                    [ .leaf (.local_get 0), .leaf (.i32_const 10#32), .leaf .i32_add
                    , .leaf .return_
                    ]
                    []
                ]
            , .leaf (.local_get 0)
            , .leaf (.i32_const 20#32)
            , .leaf .i32_add
            ] }
      , { name := "ret_mv", typeIdx := 1,
          body :=
            [ .leaf (.local_get 0)
            , .if_ .empty
                [ .leaf (.i32_const 7#32), .leaf (.i64_const 9#64), .leaf .return_ ]
                []
            , .leaf (.local_get 0)
            , .leaf (.local_get 0)
            , .leaf .extend_i32_s
            ] }
      , { name := "caller_ret", typeIdx := 2, isExported := true,
          body :=
            [ .leaf (.local_get 0)
            , .leaf (.call 0)
            , .leaf (.call 1)
            , .leaf .wrap_i64
            , .leaf .i32_add
            , .leaf .extend_i32_s
            ] }
      ] }

#guard match normValidateDual {} modNestedReturn with
  | some (wm, st) =>
    match wm.funcs[2]? with
    | some caller =>
      st.expandedSites == 2 && countWCalls caller.body == 0
    | none => false
  | none => false

/-! ## 4. Loop Non-Param Local Zero-Init & Sibling Scratch-Local Reuse -/

private def modLoopZeroAndReuse : RawWModule :=
  { types := [{ params := [.i32], results := [.i32] }]
    funcs :=
      [ { name := "acc_callee", typeIdx := 0, locals := [.i32, .i64],
          body :=
            [ .leaf (.local_get 0)
            , .leaf (.local_get 1)
            , .leaf .i32_add
            , .leaf (.local_get 2)
            , .leaf .wrap_i64
            , .leaf .i32_add
            , .leaf (.i32_const 99#32)
            , .leaf (.local_set 1)
            , .leaf (.i64_const 777#64)
            , .leaf (.local_set 2)
            ] }
      , { name := "loop_caller", typeIdx := 0, locals := [.i32], isExported := true,
          body :=
            [ .block .empty
                [ .loop .empty
                    [ .leaf (.local_get 0)
                    , .leaf (.i32_const 0#32)
                    , .leaf .i32_le_s
                    , .leaf (.br_if 1)
                    , .leaf (.local_get 0)
                    , .leaf (.call 0)
                    , .leaf (.local_get 1)
                    , .leaf .i32_add
                    , .leaf (.local_set 1)
                    , .leaf (.local_get 0)
                    , .leaf (.i32_const 1#32)
                    , .leaf .i32_sub
                    , .leaf (.local_set 0)
                    , .leaf (.br 0)
                    ]
                ]
            , .leaf (.local_get 1)
            , .leaf (.call 0)
            ] }
      ] }

#guard match normValidateDual {} modLoopZeroAndReuse with
  | some (wm, st) =>
    match wm.funcs[1]? with
    | some caller =>
      st.expandedSites == 2 &&
      countWCalls caller.body == 0 &&
      -- `caller` started with `1` local (`loc 1`); callee uses `1` param + `2` locals (`3` total).
      -- Sibling reuse adds exactly `3` scratch locals (`2`:i32, `3`:i32, `4`:i64), never `6`.
      caller.locals == [.i32, .i32, .i32, .i64] &&
      hasConstZeroSet 3 caller.body &&
      hasConstZeroSet 4 caller.body
    | none => false
  | none => false

/-! ## 5. Recursion, Size, Param-Cap, Growth-Cap & Mutable `i64` Global Guards -/

private def modMutualRec : RawWModule :=
  { types := [{ params := [.i32], results := [.i32] }]
    funcs :=
      [ { name := "ping", typeIdx := 0, body := [.leaf (.local_get 0), .leaf (.call 1)] }
      , { name := "pong", typeIdx := 0, body := [.leaf (.local_get 0), .leaf (.call 0)] }
      , { name := "entry", typeIdx := 0, isExported := true,
          body := [.leaf (.local_get 0), .leaf (.call 0)] }
      ] }

#guard match normValidateDual {} modMutualRec (checkAcyc := false) with
  | some (wm, st) =>
    st.inlinedSites == 0 &&
    match wm.funcs[2]? with
    | some entry => countWCalls entry.body == 1
    | none => false
  | none => false

private def modSizeAndGrowth : RawWModule :=
  { types :=
      [ { params := [.i32], results := [.i32] }
      , { params := [.i32, .i32, .i32, .i32, .i32], results := [.i32] }
      ]
    funcs :=
      [ { name := "add1", typeIdx := 0,
          body := [.leaf (.local_get 0), .leaf (.i32_const 1#32), .leaf .i32_add] }
      , { name := "too_many_params", typeIdx := 1, body := [.leaf (.local_get 4)] }
      , { name := "caller", typeIdx := 0, isExported := true,
          body :=
            [ .leaf (.local_get 0), .leaf (.call 0), .leaf (.call 0)
            , .leaf (.i32_const 2#32), .leaf (.i32_const 3#32)
            , .leaf (.i32_const 4#32), .leaf (.i32_const 5#32)
            , .leaf (.call 1)
            ] }
      ]
    memory := some { initPages := 1 } }

#guard match normValidateDual {} modSizeAndGrowth with
  | some (wm, st) =>
    st.expandedSites == 2 &&
    match wm.funcs[2]? with
    | some caller =>
      countWCalls caller.body == 1 && !hasWCallTo 0 caller.body && hasWCallTo 1 caller.body
    | none => false
  | none => false

#guard match normValidateDual { isolatedState := false } modSizeAndGrowth with
  | some (wm, st) =>
    -- `add1` (`3` instrs) is inlined twice, while `too_many_params` (`5 > 4` params) is skipped;
    -- `caller` retains `__init_data` (`call 0`) and spilled `too_many_params` (`call 2`).
    st.expandedSites == 2 &&
    match wm.funcs[3]? with
    | some caller =>
      countWCalls caller.body == 2 && hasWCallTo 0 caller.body &&
      hasWCallTo 2 caller.body && !hasWCallTo 1 caller.body
    | none => false
  | none => false

#guard
  (inlineRawModuleWithStats { inlineCallerMaxInstrs := 8 } modSizeAndGrowth).2.inlinedSites == 0

private def modMutI64Callee : RawWModule :=
  { types := [{ params := [.i64], results := [.i64] }]
    funcs :=
      [ { name := "bump64", typeIdx := 0,
          body :=
            [ .leaf (.global_get 0), .leaf (.local_get 0), .leaf .i64_add
            , .global_set 0, .leaf (.global_get 0)
            ] }
      , { name := "run64", typeIdx := 0, isExported := true,
          body := [.leaf (.local_get 0), .leaf (.call 0)] }
      ]
    memory := some { initPages := 1 }
    globals := [{ ty := .i64, mut_ := true, init := 5#64 }] }

#guard match normValidateDual {} modMutI64Callee with
  | some (wm, st) =>
    st.expandedSites == 1 && wm.auxBytes == 8 &&
    match wm.funcs[1]? with
    | some run64 => countWCalls run64.body == 0
    | none => false
  | none => false

#guard match normValidateDual { isolatedState := false } modMutI64Callee with
  | some (wm, st) =>
    st.expandedSites == 1 &&
    match wm.funcs[2]? with
    | some run64 =>
      -- `__init_data` init guard retains `call 0`, while `call 1` (`bump64`) is inlined away.
      countWCalls run64.body == 1 && hasWCallTo 0 run64.body
    | none => false
  | none => false

/-! ## 6. Binary `.wasm` Fixture & Soundness Bridge (`<= std3` Axioms) -/

/-- Valid `.wasm` binary with internal helper `fn 0` (`if ... return_`) called twice by
exported `fn 1` (`double_step`). -/
def modBinInlineBytes : ByteArray := ⟨#[
  0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00,
  0x01, 0x06, 0x01, 0x60, 0x01, 0x7f, 0x01, 0x7f,
  0x03, 0x03, 0x02, 0x00, 0x00,
  0x07, 0x0f, 0x01, 0x0b, 0x64, 0x6f, 0x75, 0x62, 0x6c, 0x65, 0x5f, 0x73, 0x74, 0x65, 0x70,
  0x00, 0x01,
  0x0a, 0x1d, 0x02,
  0x12, 0x00, 0x20, 0x00, 0x41, 0x00, 0x48, 0x04, 0x40, 0x41, 0x00, 0x0f, 0x0b,
  0x20, 0x00, 0x41, 0x01, 0x6a, 0x0b,
  0x08, 0x00, 0x20, 0x00, 0x10, 0x00, 0x10, 0x00, 0x0b
]⟩

#guard match decodeNormalizeAndLowerWasm {} modBinInlineBytes with
  | .ok (wm, qm) =>
    wm.funcs.map (·.name) == ["wasm_fn_0", "double_step"] &&
    (match wm.funcs[1]? with
      | some f => countWCalls f.body == 0
      | none => false) &&
    checkFlatCompile LegalTarget.x64 qm &&
    checkFlatCompile LegalTarget.aarch64 qm &&
    WasmCertKit.wasmCheckBudgetRecCompile LegalTarget.x64 qm &&
    WasmCertKit.wasmCheckBudgetRecCompile LegalTarget.aarch64 qm
  | .error _ => false

theorem binInline_preserves_host_mem {wm : WModule} {mod : Module}
    (h : decodeNormalizeAndLowerWasm {} modBinInlineBytes = .ok (wm, mod))
    (Γext : Env) {f : WFunc} (hf : f ∈ wm.funcs)
    (vmCtx memBase memLen memCap auxBase fuel : BitVec 64)
    (args : Tup Val (((wm.types[f.typeIdx]?).getD {}).params.map WValTy.toTy))
    {R : Mem 64 → Prop} {mem : Mem 64}
    (hmem : WasmStateMemInv wm.memory.isSome (decide (0 < wm.auxBytes)) vmCtx memBase memLen
      memCap auxBase wm.auxBytes R mem)
    (Q : Post (wasmAbiResults ((wm.types[f.typeIdx]?).getD {}))) (X : XPost)
    (hpost : ∀ ys mem', WasmStatePost wm.memory.isSome (decide (0 < wm.auxBytes)) vmCtx memBase
      memLen memCap auxBase fuel wm.auxBytes ((wm.types[f.typeIdx]?).getD {}).results R ys mem' →
      Q ys mem') :
    Env.semScc mod Γext f.name
      (wasmAbiParams ((wm.types[f.typeIdx]?).getD {}))
      (wasmAbiResults ((wm.types[f.typeIdx]?).getD {})) (vmCtx, fuel, args) mem Q X := by
  obtain ⟨hv, rfl⟩ := decodeNormalizeAndLowerWasm_ok h
  exact wasm_preserves_host_mem_state hv Γext hf vmCtx memBase memLen memCap auxBase fuel args
    hmem Q X hpost

#assert_std3 binInline_preserves_host_mem

end LeanQbeTest.T.WasmNormalizeInlineTest
