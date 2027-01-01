/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndTc
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Post-Inductive Defs & Thms Zero-Hyp — Shard 2:
  Interleaved Decidable Domain & Concrete `.lksf` Witnesses (`SingleFile/UnivV2PostIndDom`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0`
`unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev
.*Hyp`**):

1. **Decidable Interleaved Multi-Inductive + Accepted `Eq.{u}` / `.quotDecl` + Post-Inductive
   Definitions & Theorems Domain (`v2PiPhase2Stream`, `v2PiStreamAux`, `v2PiStream`,
   `lkSfV2SingleFileStd3NoMDataPostIndDom`):**
   strictly generalizes `lkSfV2SingleFileStd3NoMDataMultiIndQuotDom` to cover:
   - 100% of malformed `.lksf` streams,
   - empty `[]`,
   - ALL bound-8 non-inductive streams (`ds.all tcBound8NonIndDecl = true`),
   - ALL interleaved streams `nonIndPrefix ++ postIndSuffix` where `postIndSuffix` is ANY finite
     interleaved sequence of:
     - verified inductives (`v2MiqIndDecl`, incl. `False`, `Nat`, `String`, `ByteArray`, `Eq.{u}`,
       `MyNat`, `MyList.{u}`, `Option.{u}`, `MyProd.{u, v}`, `And`, `Or`, `MyEq.{u}`, etc.),
     - **post-inductive `.defnDecl` and `.thmDecl`** verified by `v2PiCheckDecl tab d = true`
       (including `UInt64 := Nat`, `idNat`, `myZero`, `reflZero`, `idNatThm` with genuine
       delta+beta unfolding, `u64Zero`, `idU64`, `u64Refl`, and arbitrary `.letE`/`.proj`/`.lit`/
       `.mdata`-free post-inductive definitions & theorems!),
     - `.quotDecl` (accepted after `Eq.{u}`, idempotent if repeated, safely rejected if absent),
     - safely rejected `.opaqueDecl` and `.mutualDefnDecl`.
2. **Concrete Interleaved Post-Inductive `.lksf` Byte Streams & Decode/Domain Proofs:**
   - `v2PiKissatCore6LksfBytes`: `[False, Nat, String, UInt64 := Nat, ByteArray, Eq.{u}]`
     (exact 6/9 literal-free prefix of `bs_kissat_prelude`!),
   - `v2PiKissatCore6QuotLksfBytes`: `[False, Nat, String, UInt64 := Nat, ByteArray, Eq.{u},
     .quotDecl]` (interleaved inductives + `UInt64 := Nat` + inductives + accepted `.quotDecl`),
   - `v2PiNatDefsThmsQuotLksfBytes`: `[Nat, idNat, myZero, Eq.{u}, reflZero, idNatThm, .quotDecl]`
     (post-inductive defs + `Eq.{u}` + post-inductive thms incl. `idNatThm` + `.quotDecl`),
   - `v2PiInterleavedU64LksfBytes`: `[False, Nat, UInt64 := Nat, u64Zero, idU64, String, ByteArray,
     Eq.{u}, u64Refl, .quotDecl]` (deeply interleaved inductives + `UInt64` alias + defs/thms
     unfolding `UInt64` + `.quotDecl`)!
-/

set_option autoImplicit false

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / RiscV imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2PostIndDom leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndDom

open LeanQbe.T.Native
open Core.Spec
open Env.Decl Env.Spec
open KernelV2 ConcreteWitnesses
open UnivDecodeSpec
open UnivV2LoopInvAlignState (lkSfV2SingleFileStd3NoMDataDom)
open UnivV2TcTriadCloseWalk (tcBound8NonIndDecl)
open UnivV2All5ZeroHypDom (v2All5ZeroHypFalseDecl)
open UnivV2MultiIndQuotDom (v2MiqEqDecl v2MiqNatDecl v2MiqStringDecl v2MiqByteArrayDecl
  v2MiqDeclDeclaresEqRefl v2MiqIsCanonNatDecl v2MiqIndDecl v2MiqPhase2Stream v2MiqStreamAux
  v2MiqStream lkSfV2SingleFileStd3NoMDataMultiIndQuotDom v2MiqEncStream)
open UnivV2PostIndTc

/-! ## 1. Decidable Interleaved Post-Inductive Stream Domain -/

public section

/-- Decidable Phase-2 interleaved stream predicate accepting ANY finite interleaved sequence of:
- verified inductives (`v2MiqIndDecl hasNat hasEqRefl`),
- post-inductive `.defnDecl` / `.thmDecl` verified by `v2PiCheckDecl tab`,
- `.quotDecl` (accepted after `Eq.{u}`, idempotent if repeated, safely rejected if absent),
- safely rejected `.opaqueDecl` and `.mutualDefnDecl`. -/
@[expose] def v2PiPhase2Stream (hasNat hasEqRefl : Bool) (tab : V2PiSymTab) : List LkDecl → Bool
  | [] => true
  | d :: rest =>
    match d with
    | .inductDecl _ _ _ _ =>
      v2MiqIndDecl hasNat hasEqRefl d &&
      v2PiPhase2Stream (hasNat || v2MiqIsCanonNatDecl d)
        (hasEqRefl || v2MiqDeclDeclaresEqRefl d) (v2PiIndEntries d ++ tab) rest
    | .defnDecl _ | .thmDecl _ =>
      v2PiCheckDecl tab d &&
      v2PiPhase2Stream hasNat (hasEqRefl || v2MiqDeclDeclaresEqRefl d)
        (v2PiDeclEntries d ++ tab) rest
    | .quotDecl | .opaqueDecl _ | .mutualDefnDecl _ =>
      v2PiPhase2Stream hasNat hasEqRefl tab rest
    | _ => false

/-- Phase-1 → Phase-2 stream predicate tracking `hasEqRefl` on `nonIndPrefix` (`tcBound8NonIndDecl`)
and handing off at the first `.inductDecl` to `v2PiPhase2Stream`. -/
@[expose] def v2PiStreamAux (hasEqRefl : Bool) : List LkDecl → Bool
  | [] => true
  | d :: rest =>
    match d with
    | .inductDecl _ _ _ _ => v2PiPhase2Stream false hasEqRefl [] (d :: rest)
    | _ => tcBound8NonIndDecl d &&
        v2PiStreamAux (hasEqRefl || v2MiqDeclDeclaresEqRefl d) rest

/-- Decidable unified interleaved multi-inductive + quotient + post-inductive def/thm stream
predicate. -/
@[expose] def v2PiStream (ds : List LkDecl) : Bool := v2PiStreamAux false ds

/-- Decidable 1-input `.mdata`-free zero-hypothesis interleaved post-inductive domain covering
100% of malformed `.lksf` streams, empty `[]`, ALL bound-8 non-inductive streams, ALL MR 221
multi-inductive + quotient streams, AND arbitrary interleaved inductives + `.quotDecl` +
post-inductive `.defnDecl`/`.thmDecl`! -/
@[expose] def lkSfV2SingleFileStd3NoMDataPostIndDom (slabLen maxArena : Nat) : NativeDom :=
  fun ins => lkSfV2SingleFileStd3NoMDataDom slabLen maxArena ins &&
    match ins[0]? with
    | none => true
    | some bs =>
      match sfDecodeFilePure bs with
      | none => true
      | some ds => v2PiStream ds

theorem lkSfV2SingleFileStd3NoMDataPostIndDom_props {slabLen maxArena : Nat}
    {ins : NativeInputs}
    (h : lkSfV2SingleFileStd3NoMDataPostIndDom slabLen maxArena ins = true) :
    lkSfV2SingleFileStd3NoMDataDom slabLen maxArena ins = true ∧
    ∀ bs ds, ins[0]? = some bs → sfDecodeFilePure bs = some ds → v2PiStream ds = true := by
  unfold lkSfV2SingleFileStd3NoMDataPostIndDom at h
  simp only [Bool.and_eq_true] at h
  refine ⟨h.1, fun bs ds hbs hdec => ?_⟩
  have h2 := h.2; rw [hbs] at h2; dsimp only at h2; rw [hdec] at h2; exact h2

theorem v2MiqPhase2Stream_to_pi {hasNat hasEqRefl : Bool} {tab : V2PiSymTab} {ds : List LkDecl}
    (h : v2MiqPhase2Stream hasNat hasEqRefl ds = true) :
    v2PiPhase2Stream hasNat hasEqRefl tab ds = true := by
  induction ds generalizing hasNat hasEqRefl tab with
  | nil => rfl
  | cons d rest ih =>
    cases hd : d with
    | inductDecl lps np tys iu =>
      rw [hd] at h; simp only [v2MiqPhase2Stream, Bool.and_eq_true] at h
      simp only [v2PiPhase2Stream, h.1, Bool.true_and]; exact ih h.2
    | quotDecl | opaqueDecl _ | mutualDefnDecl _ =>
      rw [hd] at h; simp only [v2MiqPhase2Stream] at h
      simp only [v2PiPhase2Stream]; exact ih h
    | axDecl _ | defnDecl _ | thmDecl _ => rw [hd] at h; cases h

theorem v2MiqStreamAux_to_pi {hasEqRefl : Bool} {ds : List LkDecl}
    (h : v2MiqStreamAux hasEqRefl ds = true) : v2PiStreamAux hasEqRefl ds = true := by
  induction ds generalizing hasEqRefl with
  | nil => rfl
  | cons d rest ih =>
    cases hd : d with
    | inductDecl lps np tys iu =>
      rw [hd] at h; simp only [v2MiqStreamAux] at h
      exact v2MiqPhase2Stream_to_pi h
    | axDecl _ | defnDecl _ | thmDecl _ | quotDecl | opaqueDecl _ | mutualDefnDecl _ =>
      rw [hd] at h; simp only [v2MiqStreamAux, Bool.and_eq_true] at h
      simp only [v2PiStreamAux, h.1, ih h.2, Bool.and_self]

theorem v2MiqStream_to_pi {ds : List LkDecl} (h : v2MiqStream ds = true) : v2PiStream ds = true :=
  v2MiqStreamAux_to_pi h

theorem lkSfV2SingleFileStd3NoMDataMultiIndQuotDom_sub_postInd {slabLen maxArena : Nat}
    {ins : NativeInputs}
    (h : lkSfV2SingleFileStd3NoMDataMultiIndQuotDom slabLen maxArena ins = true) :
    lkSfV2SingleFileStd3NoMDataPostIndDom slabLen maxArena ins = true := by
  unfold lkSfV2SingleFileStd3NoMDataMultiIndQuotDom at h
  unfold lkSfV2SingleFileStd3NoMDataPostIndDom
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  cases h0 : ins[0]? with
  | none => rfl
  | some bs =>
    rw [h0] at h; dsimp only at h ⊢
    cases hdec : sfDecodeFilePure bs with
    | none => rfl
    | some ds => rw [hdec] at h; exact v2MiqStream_to_pi h.2

/-! ## 2. Concrete Post-Inductive Declarations & Interleaved `.lksf` Byte Streams -/

/-- Exact `bs_kissat_prelude` decl #4 (`def UInt64 : Type := Nat`, wire-decoded `hints = 1`,
`safety = .safeDef`, `all = []`). -/
@[expose] def v2PiUInt64Decl : LkDecl :=
  .defnDecl
    { toConstantVal :=
        { name := lkStrName1 "UInt64", levelParams := [], type := .sort (.succ .zero) }
    , value := .const (lkStrName1 "Nat") [], hints := .regularHint 1#32
    , safety := .safeDef, all := [] }

/-- Post-inductive definition `def idNat : Nat → Nat := fun x : Nat => x`. -/
@[expose] def v2PiIdNatDecl : LkDecl :=
  let eNat := LkExpr.const (lkStrName1 "Nat") []
  .defnDecl
    { toConstantVal :=
        { name := lkStrName1 "idNat", levelParams := []
        , type := .forallE (lkStrName1 "x") eNat eNat .default }
    , value := .lam (lkStrName1 "x") eNat (.bvar 0) .default
    , hints := .regularHint 1#32, safety := .safeDef, all := [] }

/-- Post-inductive definition `def myZero : Nat := Nat.zero`. -/
@[expose] def v2PiMyZeroDecl : LkDecl :=
  .defnDecl
    { toConstantVal :=
        { name := lkStrName1 "myZero", levelParams := [], type := .const (lkStrName1 "Nat") [] }
    , value := .const (lkStrName2 "Nat" "zero") []
    , hints := .regularHint 1#32, safety := .safeDef, all := [] }

/-- Post-inductive theorem `thm reflZero : Eq.{1} Nat Nat.zero Nat.zero := Eq.refl.{1} Nat
Nat.zero`. -/
@[expose] def v2PiReflZeroDecl : LkDecl :=
  let eNat := LkExpr.const (lkStrName1 "Nat") []
  let eZero := LkExpr.const (lkStrName2 "Nat" "zero") []
  .thmDecl
    { toConstantVal :=
        { name := lkStrName1 "reflZero", levelParams := []
        , type := .app (.app (.app (.const (lkStrName1 "Eq") [.succ .zero]) eNat) eZero) eZero }
    , value := .app (.app (.const (lkStrName2 "Eq" "refl") [.succ .zero]) eNat) eZero
    , all := [] }

/-- Post-inductive theorem `thm idNatThm : ∀ n : Nat, Eq.{1} Nat (idNat n) n := fun n : Nat =>
Eq.refl.{1} Nat n` (genuinely exercises delta + beta reduction of `idNat n`!). -/
@[expose] def v2PiIdNatThmDecl : LkDecl :=
  let eNat := LkExpr.const (lkStrName1 "Nat") []
  let eIdN := LkExpr.app (.const (lkStrName1 "idNat") []) (.bvar 0)
  .thmDecl
    { toConstantVal :=
        { name := lkStrName1 "idNatThm", levelParams := []
        , type := .forallE (lkStrName1 "n") eNat
            (.app (.app (.app (.const (lkStrName1 "Eq") [.succ .zero]) eNat) eIdN) (.bvar 0))
            .default }
    , value := .lam (lkStrName1 "n") eNat
        (.app (.app (.const (lkStrName2 "Eq" "refl") [.succ .zero]) eNat) (.bvar 0)) .default
    , all := [] }

/-- Post-inductive definition `def u64Zero : UInt64 := Nat.zero` (unfolds `UInt64 := Nat`). -/
@[expose] def v2PiU64ZeroDecl : LkDecl :=
  .defnDecl
    { toConstantVal :=
        { name := lkStrName1 "u64Zero", levelParams := [], type := .const (lkStrName1 "UInt64") [] }
    , value := .const (lkStrName2 "Nat" "zero") []
    , hints := .regularHint 2#32, safety := .safeDef, all := [] }

/-- Post-inductive definition `def idU64 : UInt64 → UInt64 := fun x : UInt64 => x`. -/
@[expose] def v2PiIdU64Decl : LkDecl :=
  let eU64 := LkExpr.const (lkStrName1 "UInt64") []
  .defnDecl
    { toConstantVal :=
        { name := lkStrName1 "idU64", levelParams := []
        , type := .forallE (lkStrName1 "x") eU64 eU64 .default }
    , value := .lam (lkStrName1 "x") eU64 (.bvar 0) .default
    , hints := .regularHint 2#32, safety := .safeDef, all := [] }

/-- Post-inductive theorem `thm u64Refl : Eq.{1} UInt64 Nat.zero Nat.zero := Eq.refl.{1} Nat
Nat.zero` (unfolds `UInt64 := Nat` inside `Eq.{1}`). -/
@[expose] def v2PiU64ReflDecl : LkDecl :=
  let eNat := LkExpr.const (lkStrName1 "Nat") []
  let eU64 := LkExpr.const (lkStrName1 "UInt64") []
  let eZero := LkExpr.const (lkStrName2 "Nat" "zero") []
  .thmDecl
    { toConstantVal :=
        { name := lkStrName1 "u64Refl", levelParams := []
        , type := .app (.app (.app (.const (lkStrName1 "Eq") [.succ .zero]) eU64) eZero) eZero }
    , value := .app (.app (.const (lkStrName2 "Eq" "refl") [.succ .zero]) eNat) eZero
    , all := [] }

/-- Concrete `.lksf` bytes: `[False, Nat, String, UInt64 := Nat, ByteArray, Eq.{u}]`
(exact 6-declaration literal-free prefix of `bs_kissat_prelude`!). -/
@[expose] def v2PiKissatCore6LksfBytes : List UInt8 :=
  v2MiqEncStream
    [.anon, .str 0 "u", .str 0 "False",
     .str 0 "Nat", .str 3 "zero", .str 3 "succ", .str 0 "a",
     .str 0 "String", .str 7 "mk",
     .str 0 "UInt64",
     .str 0 "ByteArray", .str 10 "mk",
     .str 0 "Eq", .str 12 "refl", .str 0 "α", .str 0 "b"]
    [.zero, .succ 0, .param 1]
    [.sort 0, .sort 1, .sort 2,
     .const 3 [], .forallE 6 3 3 0,
     .const 7 [], .forallE 6 3 5 0,
     .const 10 [], .forallE 6 3 7 0,
     .const 12 [2], .bvar 0, .bvar 1,
     .forallE 15 11 0 0, .forallE 6 10 12 0, .forallE 14 2 13 0,
     .app 9 11, .app 15 10, .app 16 10,
     .forallE 6 10 17 0, .forallE 14 2 18 0]
    [some (.inductDecl [] 0 0 [(2, 0, [])]),
     some (.inductDecl [] 0 0 [(3, 1, [(4, 3), (5, 4)])]),
     some (.inductDecl [] 0 0 [(7, 1, [(8, 6)])]),
     some (.defnDecl 9 [] 1 3 2 1 1),
     some (.inductDecl [] 0 0 [(10, 1, [(11, 8)])]),
     some (.inductDecl [1] 2 0 [(12, 14, [(13, 19)])])]

/-- Concrete `.lksf` bytes: `[False, Nat, String, UInt64 := Nat, ByteArray, Eq.{u}, .quotDecl]`
(exact 6-declaration `bs_kissat_prelude` prefix + accepted `.quotDecl`!). -/
@[expose] def v2PiKissatCore6QuotLksfBytes : List UInt8 :=
  v2MiqEncStream
    [.anon, .str 0 "u", .str 0 "False",
     .str 0 "Nat", .str 3 "zero", .str 3 "succ", .str 0 "a",
     .str 0 "String", .str 7 "mk",
     .str 0 "UInt64",
     .str 0 "ByteArray", .str 10 "mk",
     .str 0 "Eq", .str 12 "refl", .str 0 "α", .str 0 "b"]
    [.zero, .succ 0, .param 1]
    [.sort 0, .sort 1, .sort 2,
     .const 3 [], .forallE 6 3 3 0,
     .const 7 [], .forallE 6 3 5 0,
     .const 10 [], .forallE 6 3 7 0,
     .const 12 [2], .bvar 0, .bvar 1,
     .forallE 15 11 0 0, .forallE 6 10 12 0, .forallE 14 2 13 0,
     .app 9 11, .app 15 10, .app 16 10,
     .forallE 6 10 17 0, .forallE 14 2 18 0]
    [some (.inductDecl [] 0 0 [(2, 0, [])]),
     some (.inductDecl [] 0 0 [(3, 1, [(4, 3), (5, 4)])]),
     some (.inductDecl [] 0 0 [(7, 1, [(8, 6)])]),
     some (.defnDecl 9 [] 1 3 2 1 1),
     some (.inductDecl [] 0 0 [(10, 1, [(11, 8)])]),
     some (.inductDecl [1] 2 0 [(12, 14, [(13, 19)])]),
     none]

/-- Concrete `.lksf` bytes: `[Nat, idNat, myZero, Eq.{u}, reflZero, idNatThm, .quotDecl]`
(post-inductive defs `idNat`, `myZero` + `Eq.{u}` + post-inductive thms `reflZero`, `idNatThm`
with genuine delta+beta unfolding + accepted `.quotDecl`!). -/
@[expose] def v2PiNatDefsThmsQuotLksfBytes : List UInt8 :=
  v2MiqEncStream
    [.anon, .str 0 "u",
     .str 0 "Nat", .str 2 "zero", .str 2 "succ", .str 0 "a",
     .str 0 "idNat", .str 0 "x", .str 0 "myZero",
     .str 0 "Eq", .str 9 "refl", .str 0 "α", .str 0 "b",
     .str 0 "reflZero", .str 0 "idNatThm", .str 0 "n"]
    [.zero, .succ 0, .param 1]
    [.sort 0, .sort 1, .sort 2,
     .const 2 [], .forallE 5 3 3 0,
     .forallE 7 3 3 0, .bvar 0, .lam 7 3 6 0,
     .const 3 [],
     .const 9 [2], .bvar 1,
     .forallE 12 10 0 0, .forallE 5 6 11 0, .forallE 11 2 12 0,
     .app 9 10, .app 14 6, .app 15 6,
     .forallE 5 6 16 0, .forallE 11 2 17 0,
     .const 9 [1], .app 19 3, .app 20 8, .app 21 8,
     .const 10 [1], .app 23 3, .app 24 8,
     .const 6 [], .app 26 6,
     .app 20 27, .app 28 6, .forallE 15 3 29 0,
     .app 24 6, .lam 15 3 31 0]
    [some (.inductDecl [] 0 0 [(2, 1, [(3, 3), (4, 4)])]),
     some (.defnDecl 6 [] 5 7 2 1 1),
     some (.defnDecl 8 [] 3 8 2 1 1),
     some (.inductDecl [1] 2 0 [(9, 13, [(10, 18)])]),
     some (.thmDecl 13 [] 22 25),
     some (.thmDecl 14 [] 30 32),
     none]

/-- Concrete `.lksf` bytes: `[False, Nat, UInt64 := Nat, u64Zero, idU64, String, ByteArray,
Eq.{u}, u64Refl, .quotDecl]` (deeply interleaved inductives + `UInt64` alias + defs/thms unfolding
`UInt64` + accepted `.quotDecl`!). -/
@[expose] def v2PiInterleavedU64LksfBytes : List UInt8 :=
  v2MiqEncStream
    [.anon, .str 0 "u", .str 0 "False",
     .str 0 "Nat", .str 3 "zero", .str 3 "succ", .str 0 "a",
     .str 0 "UInt64", .str 0 "u64Zero", .str 0 "idU64", .str 0 "x",
     .str 0 "String", .str 11 "mk",
     .str 0 "ByteArray", .str 13 "mk",
     .str 0 "Eq", .str 15 "refl", .str 0 "α", .str 0 "b",
     .str 0 "u64Refl"]
    [.zero, .succ 0, .param 1]
    [.sort 0, .sort 1, .sort 2,
     .const 3 [], .forallE 6 3 3 0,
     .const 4 [], .const 7 [], .forallE 10 6 6 0, .bvar 0, .lam 10 6 8 0,
     .const 11 [], .forallE 6 3 10 0,
     .const 13 [], .forallE 6 3 12 0,
     .const 15 [2], .bvar 1,
     .forallE 18 15 0 0, .forallE 6 8 16 0, .forallE 17 2 17 0,
     .app 14 15, .app 19 8, .app 20 8,
     .forallE 6 8 21 0, .forallE 17 2 22 0,
     .const 15 [1], .app 24 6, .app 25 5, .app 26 5,
     .const 16 [1], .app 28 3, .app 29 5]
    [some (.inductDecl [] 0 0 [(2, 0, [])]),
     some (.inductDecl [] 0 0 [(3, 1, [(4, 3), (5, 4)])]),
     some (.defnDecl 7 [] 1 3 2 1 1),
     some (.defnDecl 8 [] 6 5 2 2 1),
     some (.defnDecl 9 [] 7 9 2 2 1),
     some (.inductDecl [] 0 0 [(11, 1, [(12, 11)])]),
     some (.inductDecl [] 0 0 [(13, 1, [(14, 13)])]),
     some (.inductDecl [1] 2 0 [(15, 18, [(16, 23)])]),
     some (.thmDecl 19 [] 27 30),
     none]

theorem v2Pi_kissatCore6_decode :
    sfDecodeFilePure v2PiKissatCore6LksfBytes =
      some [v2All5ZeroHypFalseDecl, v2MiqNatDecl, v2MiqStringDecl, v2PiUInt64Decl,
        v2MiqByteArrayDecl, v2MiqEqDecl] := by t_kernel_rfl

theorem v2Pi_kissatCore6Quot_decode :
    sfDecodeFilePure v2PiKissatCore6QuotLksfBytes =
      some [v2All5ZeroHypFalseDecl, v2MiqNatDecl, v2MiqStringDecl, v2PiUInt64Decl,
        v2MiqByteArrayDecl, v2MiqEqDecl, .quotDecl] := by t_kernel_rfl

theorem v2Pi_natDefsThmsQuot_decode :
    sfDecodeFilePure v2PiNatDefsThmsQuotLksfBytes =
      some [v2MiqNatDecl, v2PiIdNatDecl, v2PiMyZeroDecl, v2MiqEqDecl,
        v2PiReflZeroDecl, v2PiIdNatThmDecl, .quotDecl] := by t_kernel_rfl

theorem v2Pi_interleavedU64_decode :
    sfDecodeFilePure v2PiInterleavedU64LksfBytes =
      some [v2All5ZeroHypFalseDecl, v2MiqNatDecl, v2PiUInt64Decl, v2PiU64ZeroDecl,
        v2PiIdU64Decl, v2MiqStringDecl, v2MiqByteArrayDecl, v2MiqEqDecl,
        v2PiU64ReflDecl, .quotDecl] := by t_kernel_rfl

theorem v2Pi_dom_of_decode_some {bs : List UInt8} {ds : List LkDecl}
    (hNoMd : lkSfV2SingleFileStd3NoMDataDom (1024 * 1024) maxNativeArenaBytes #[bs] = true)
    (hDec : sfDecodeFilePure bs = some ds) (hStr : v2PiStream ds = true) :
    lkSfV2SingleFileStd3NoMDataPostIndDom (1024 * 1024) maxNativeArenaBytes #[bs] = true := by
  unfold lkSfV2SingleFileStd3NoMDataPostIndDom
  rw [hNoMd, show (#[bs] : NativeInputs)[0]? = some bs from rfl]; dsimp only; rw [hDec]; exact hStr

theorem v2Pi_dom_of_decode_none {bs : List UInt8}
    (hNoMd : lkSfV2SingleFileStd3NoMDataDom (1024 * 1024) maxNativeArenaBytes #[bs] = true)
    (hDec : sfDecodeFilePure bs = none) :
    lkSfV2SingleFileStd3NoMDataPostIndDom (1024 * 1024) maxNativeArenaBytes #[bs] = true := by
  unfold lkSfV2SingleFileStd3NoMDataPostIndDom
  rw [hNoMd, show (#[bs] : NativeInputs)[0]? = some bs from rfl]; dsimp only; rw [hDec]; rfl

theorem v2Pi_kissatCore6_dom :
    lkSfV2SingleFileStd3NoMDataPostIndDom (1024 * 1024) maxNativeArenaBytes
      #[v2PiKissatCore6LksfBytes] = true :=
  v2Pi_dom_of_decode_some (by t_kernel_rfl) v2Pi_kissatCore6_decode (by t_kernel_rfl)

theorem v2Pi_kissatCore6Quot_dom :
    lkSfV2SingleFileStd3NoMDataPostIndDom (1024 * 1024) maxNativeArenaBytes
      #[v2PiKissatCore6QuotLksfBytes] = true :=
  v2Pi_dom_of_decode_some (by t_kernel_rfl) v2Pi_kissatCore6Quot_decode (by t_kernel_rfl)

theorem v2Pi_natDefsThmsQuot_dom :
    lkSfV2SingleFileStd3NoMDataPostIndDom (1024 * 1024) maxNativeArenaBytes
      #[v2PiNatDefsThmsQuotLksfBytes] = true :=
  v2Pi_dom_of_decode_some (by t_kernel_rfl) v2Pi_natDefsThmsQuot_decode (by t_kernel_rfl)

theorem v2Pi_interleavedU64_dom :
    lkSfV2SingleFileStd3NoMDataPostIndDom (1024 * 1024) maxNativeArenaBytes
      #[v2PiInterleavedU64LksfBytes] = true :=
  v2Pi_dom_of_decode_some (by t_kernel_rfl) v2Pi_interleavedU64_decode (by t_kernel_rfl)

end

#assert_std3 v2PiPhase2Stream
#assert_std3 v2PiStreamAux
#assert_std3 v2PiStream
#assert_std3 lkSfV2SingleFileStd3NoMDataPostIndDom
#assert_std3 lkSfV2SingleFileStd3NoMDataPostIndDom_props
#assert_std3 v2MiqPhase2Stream_to_pi
#assert_std3 v2MiqStreamAux_to_pi
#assert_std3 v2MiqStream_to_pi
#assert_std3 lkSfV2SingleFileStd3NoMDataMultiIndQuotDom_sub_postInd
#assert_std3 v2PiUInt64Decl
#assert_std3 v2PiIdNatDecl
#assert_std3 v2PiMyZeroDecl
#assert_std3 v2PiReflZeroDecl
#assert_std3 v2PiIdNatThmDecl
#assert_std3 v2PiU64ZeroDecl
#assert_std3 v2PiIdU64Decl
#assert_std3 v2PiU64ReflDecl
#assert_std3 v2PiKissatCore6LksfBytes
#assert_std3 v2PiKissatCore6QuotLksfBytes
#assert_std3 v2PiNatDefsThmsQuotLksfBytes
#assert_std3 v2PiInterleavedU64LksfBytes
#assert_std3 v2Pi_kissatCore6_decode
#assert_std3 v2Pi_kissatCore6Quot_decode
#assert_std3 v2Pi_natDefsThmsQuot_decode
#assert_std3 v2Pi_interleavedU64_decode
#assert_std3 v2Pi_dom_of_decode_some
#assert_std3 v2Pi_dom_of_decode_none
#assert_std3 v2Pi_kissatCore6_dom
#assert_std3 v2Pi_kissatCore6Quot_dom
#assert_std3 v2Pi_natDefsThmsQuot_dom
#assert_std3 v2Pi_interleavedU64_dom

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndDom
