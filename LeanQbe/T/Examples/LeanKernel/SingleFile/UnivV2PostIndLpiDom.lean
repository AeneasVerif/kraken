/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLitDom
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLpiTc
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Post-Inductive Let/Proj/Iota/Quot/Eta/ProofIrrel Zero-Hyp — Shard 2:
  Interleaved Decidable LPI Domain & Full 6-Feature `.lksf` Demo Stream
  (`SingleFile/UnivV2PostIndLpiDom`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0`
`unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev
.*Hyp`**):

1. **Decidable LPI Interleaved Stream Domain (`v2PiLpiUpdateFlagsInd`, `v2PiLpiPhase2Stream`,
   `v2PiLpiStreamAux`, `v2PiLpiStream`, `lkSfV2SingleFileStd3NoMDataPostIndLpiDom`):**
   strictly generalizes MR 223's `lkSfV2SingleFileStd3NoMDataPostIndLitDom`
   (`lkSfV2SingleFileStd3NoMDataPostIndLitDom_sub_postIndLpi`) reusing `v2PiLitIndDecl` with ZERO
   duplicated inductive specs while replacing `v2PiLitCheckDecl` with `v2PiLpiCheckDecl` and
   threading `(hasNat, hasEq, hasByteArray, hasQuot)`.
2. **Full 6-Feature Concrete `.lksf` Stream (`v2LpiFullDemoDecls`, `v2LpiFullDemoLksfBytes`):**
   20-declaration single `.lksf` file (`[False, Nat, String, ByteArray, Eq.{u}, .quotDecl]` +
   14 post-inductive defs & thms) exercising ALL 6 features in one file:
   1. nested `.letE` (`letDemo`, `letLamDemo`) + zeta-reduction theorem (`letDemoEq`),
   2. `.proj "ByteArray" 0` (`baGetData`) + projection iota-reduction (`baProjIota`),
   3. `Nat.rec` recursive defs (`natPred`, `natAdd`) + `Nat.rec` iota (`natAdd23 : natAdd 2 3 = 5`),
   4. `Eq.rec` (`eqSubstNat`, `eqSymmNat`) + `Eq.rec` iota (`eqSubstRefl`, `eqSymmRefl`),
   5. `Quot.lift` reduction (`quotLiftRed`),
   6. `eta` (`etaNat`) AND `proofIrrel` (`proofIrrelThm`)!
-/

set_option autoImplicit false

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2PostIndLpiDom leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLpiDom

open LeanQbe.T.Native
open Core.Spec
open Env.Decl Env.Spec
open KernelV2 ConcreteWitnesses
open UnivDecodeSpec
open UnivV2LoopInvAlignState (lkSfV2SingleFileStd3NoMDataDom lkSfV2SingleFileStd3NoMDataDom_of_len)
open UnivV2TcTriadCloseWalk (tcBound8NonIndDecl)
open UnivV2All5ZeroHypDom (v2All5ZeroHypFalseDecl)
open UnivV2MultiIndQuotDom (v2MiqNatDecl v2MiqStringDecl v2MiqByteArrayDecl v2MiqEqDecl
  v2MiqIsCanonNatDecl v2MiqIsCanonEqDecl v2MiqIsCanonByteArrayDecl v2MiqDeclDeclaresEqRefl)
open UnivV2PostIndLitTc
open UnivV2PostIndLitDom (v2PiLitIndDecl v2PiLitPhase2Stream v2PiLitStreamAux
  lkSfV2SingleFileStd3NoMDataPostIndLitDom)
open UnivV2PostIndLpiTcBase
open UnivV2PostIndLpiTc

/-! ## 1. Decidable LPI Interleaved Domain & Strict MR 223 Inclusion -/

public section

/-- Update `(hasNat, hasEq, hasByteArray, hasQuot)` across an accepted Phase-2 inductive. -/
@[expose] def v2PiLpiUpdateFlagsInd (fl : V2PiLpiFlags) (d : LkDecl) : V2PiLpiFlags :=
  (fl.1 || v2MiqIsCanonNatDecl d,
   fl.2.1 || v2MiqIsCanonEqDecl d,
   fl.2.2.1 || v2MiqIsCanonByteArrayDecl d,
   fl.2.2.2)

/-- Decidable Phase-2 interleaved stream predicate reusing MR 223's `v2PiLitIndDecl` while checking
post-inductive `.defnDecl`/`.thmDecl` with `v2PiLpiCheckDecl` and threading `V2PiLpiFlags`. -/
@[expose] def v2PiLpiPhase2Stream (hasNat hasEqRefl : Bool) (st : V2PiLpiSymTab) :
    List LkDecl → Bool
  | [] => true
  | d :: rest =>
    match d with
    | .inductDecl _ _ _ _ =>
      v2PiLitIndDecl hasNat hasEqRefl st.2 d &&
      v2PiLpiPhase2Stream (hasNat || v2MiqIsCanonNatDecl d)
        (hasEqRefl || v2MiqDeclDeclaresEqRefl d)
        (v2PiLpiUpdateFlagsInd st.1 d, v2PiLitIndEntries d ++ st.2) rest
    | .defnDecl _ | .thmDecl _ =>
      v2PiLpiCheckDecl st d &&
      v2PiLpiPhase2Stream hasNat (hasEqRefl || v2MiqDeclDeclaresEqRefl d)
        (st.1, v2PiLpiDeclEntries st d ++ st.2) rest
    | .quotDecl =>
      v2PiLpiPhase2Stream hasNat hasEqRefl
        ((st.1.1, st.1.2.1, st.1.2.2.1, st.1.2.2.2 || st.1.2.1), st.2) rest
    | .opaqueDecl _ | .mutualDefnDecl _ =>
      v2PiLpiPhase2Stream hasNat hasEqRefl st rest
    | _ => false

/-- Phase-1 → Phase-2 LPI stream predicate. -/
@[expose] def v2PiLpiStreamAux (hasEqRefl : Bool) : List LkDecl → Bool
  | [] => true
  | d :: rest =>
    match d with
    | .inductDecl _ _ _ _ =>
      v2PiLpiPhase2Stream false hasEqRefl ((false, false, false, false), []) (d :: rest)
    | _ => tcBound8NonIndDecl d &&
        v2PiLpiStreamAux (hasEqRefl || v2MiqDeclDeclaresEqRefl d) rest

/-- Decidable unified interleaved multi-inductive + quotient + post-inductive LPI stream
predicate. -/
@[expose] def v2PiLpiStream (ds : List LkDecl) : Bool := v2PiLpiStreamAux false ds

/-- Decidable 1-input `.mdata`-free zero-hypothesis interleaved LPI domain strictly generalizing
MR 223's `lkSfV2SingleFileStd3NoMDataPostIndLitDom`. -/
@[expose] def lkSfV2SingleFileStd3NoMDataPostIndLpiDom (slabLen maxArena : Nat) : NativeDom :=
  fun ins => lkSfV2SingleFileStd3NoMDataDom slabLen maxArena ins &&
    match ins[0]? with
    | none => true
    | some bs =>
      match sfDecodeFilePure bs with
      | none => true
      | some ds => v2PiLpiStream ds

theorem lkSfV2SingleFileStd3NoMDataPostIndLpiDom_props {slabLen maxArena : Nat}
    {ins : NativeInputs}
    (h : lkSfV2SingleFileStd3NoMDataPostIndLpiDom slabLen maxArena ins = true) :
    lkSfV2SingleFileStd3NoMDataDom slabLen maxArena ins = true ∧
    ∀ bs ds, ins[0]? = some bs → sfDecodeFilePure bs = some ds → v2PiLpiStream ds = true := by
  unfold lkSfV2SingleFileStd3NoMDataPostIndLpiDom at h; simp only [Bool.and_eq_true] at h
  refine ⟨h.1, fun bs ds hbs hdec => ?_⟩
  have h2 := h.2; rw [hbs] at h2; dsimp only at h2; rw [hdec] at h2; exact h2

end

private theorem lpid_phase2_sub : ∀ (ds : List LkDecl) (hasNat hasEqRefl : Bool)
    (fl : V2PiLpiFlags) (tab : V2PiLitSymTab),
    v2PiLitPhase2Stream hasNat hasEqRefl tab ds = true →
    v2PiLpiPhase2Stream hasNat hasEqRefl (fl, tab) ds = true
  | [], _, _, _, _, _ => rfl
  | d :: rest, hasNat, hasEqRefl, fl, tab, h => by
    cases d with
    | inductDecl _ _ _ _ =>
      unfold v2PiLitPhase2Stream at h; unfold v2PiLpiPhase2Stream
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, lpid_phase2_sub rest _ _ _ _ h.2⟩
    | defnDecl _ =>
      unfold v2PiLitPhase2Stream at h; unfold v2PiLpiPhase2Stream
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨v2PiLitCheckDecl_to_lpi h.1,
        by rw [v2PiLpiDeclEntries_of_lit h.1]; exact lpid_phase2_sub rest _ _ _ _ h.2⟩
    | thmDecl _ =>
      unfold v2PiLitPhase2Stream at h; unfold v2PiLpiPhase2Stream
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨v2PiLitCheckDecl_to_lpi h.1,
        by rw [v2PiLpiDeclEntries_of_lit h.1]; exact lpid_phase2_sub rest _ _ _ _ h.2⟩
    | quotDecl => exact lpid_phase2_sub rest _ _ _ _ h
    | opaqueDecl _ | mutualDefnDecl _ => exact lpid_phase2_sub rest _ _ _ _ h
    | axDecl _ => cases h

private theorem lpid_streamAux_sub : ∀ (ds : List LkDecl) (hasEqRefl : Bool),
    v2PiLitStreamAux hasEqRefl ds = true → v2PiLpiStreamAux hasEqRefl ds = true
  | [], _, _ => rfl
  | d :: rest, hasEqRefl, h => by
    cases d with
    | inductDecl lps np tys iu =>
      exact lpid_phase2_sub (.inductDecl lps np tys iu :: rest) false hasEqRefl
        (false, false, false, false) [] h
    | axDecl _ | defnDecl _ | thmDecl _ | opaqueDecl _ | quotDecl | mutualDefnDecl _ =>
      unfold v2PiLitStreamAux at h; unfold v2PiLpiStreamAux
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, lpid_streamAux_sub rest _ h.2⟩

public section

/-- Strict superset theorem: EVERY MR 223 input belongs to the MR 226 LPI domain! -/
theorem lkSfV2SingleFileStd3NoMDataPostIndLitDom_sub_postIndLpi {slabLen maxArena : Nat}
    {ins : NativeInputs}
    (h : lkSfV2SingleFileStd3NoMDataPostIndLitDom slabLen maxArena ins = true) :
    lkSfV2SingleFileStd3NoMDataPostIndLpiDom slabLen maxArena ins = true := by
  unfold lkSfV2SingleFileStd3NoMDataPostIndLitDom at h
  unfold lkSfV2SingleFileStd3NoMDataPostIndLpiDom
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  cases hi : ins[0]? with
  | none => rfl
  | some bs =>
    rw [hi] at h2; dsimp only at h2 ⊢
    cases hd : sfDecodeFilePure bs with
    | none => rfl
    | some ds => rw [hd] at h2; exact lpid_streamAux_sub ds false h2

/-! ## 2. Full 6-Feature Concrete `.lksf` Demo Stream (`v2LpiFullDemoLksfBytes`) -/

/-- Binary encoder for a `.letE` expression table entry (tag `8`). -/
@[expose] def v2LpiEncLetE (ni ti vi bdi : Nat) (nd : Bool) : List UInt8 :=
  sfPu8 8 ++ sfPu32 ni ++ sfPu32 ti ++ sfPu32 vi ++ sfPu32 bdi ++ sfPu8 (if nd then 1 else 0)

/-- Binary encoder for a `.proj` expression table entry (tag `11`). -/
@[expose] def v2LpiEncProj (ni fidx si : Nat) : List UInt8 :=
  sfPu8 11 ++ sfPu32 ni ++ sfPu64 fidx ++ sfPu32 si

/-- Stream assembler accepting raw encoded expression bytes (supporting tags `0..12` including
`.letE` tag `8` and `.proj` tag `11`). -/
@[expose] def v2LpiEncStreamRaw (names : List SfNameEnc) (lvls : List SfLevelEnc)
    (exprBytes : List (List UInt8)) (decls : List (Option SfDeclEnc)) : List UInt8 :=
  sfPu32 lkSfMagic ++ sfPu32 names.length ++ sfPu32 lvls.length ++
    sfPu32 exprBytes.length ++ sfPu32 decls.length ++
    names.flatMap sfEncName ++ lvls.flatMap sfEncLevel ++ exprBytes.flatten ++
    decls.flatMap fun od => match od with | none => sfPu8 4 | some d => sfEncDecl d

@[expose] def v2LpiDemoNames : List SfNameEnc :=
  [ .anon                       -- 0
  , .str 0 "False"              -- 1
  , .str 0 "Nat"                -- 2
  , .str 2 "zero"               -- 3
  , .str 2 "succ"               -- 4
  , .str 0 "a"                  -- 5
  , .str 0 "String"             -- 6
  , .str 6 "mk"                 -- 7
  , .str 0 "ByteArray"          -- 8
  , .str 8 "mk"                 -- 9
  , .str 0 "Eq"                 -- 10
  , .str 10 "refl"              -- 11
  , .str 0 "u"                  -- 12
  , .str 0 "α"                  -- 13
  , .str 0 "b"                  -- 14
  , .str 2 "rec"                -- 15: Nat.rec
  , .str 10 "rec"               -- 16: Eq.rec
  , .str 0 "Quot"               -- 17: Quot
  , .str 17 "mk"                -- 18: Quot.mk
  , .str 17 "lift"              -- 19: Quot.lift
  , .str 0 "letDemo"            -- 20
  , .str 0 "letDemoEq"          -- 21
  , .str 0 "baGetData"          -- 22
  , .str 0 "baProjIota"         -- 23
  , .str 0 "natPred"            -- 24
  , .str 0 "natAdd"             -- 25
  , .str 0 "natAdd23"           -- 26
  , .str 0 "eqSubstNat"         -- 27
  , .str 0 "eqSubstRefl"        -- 28
  , .str 0 "eqSymmNat"          -- 29
  , .str 0 "eqSymmRefl"         -- 30
  , .str 0 "quotLiftRed"        -- 31
  , .str 0 "etaNat"             -- 32
  , .str 0 "proofIrrelThm"      -- 33
  ]

@[expose] def v2LpiDemoLevels : List SfLevelEnc :=
  [ .zero      -- 0: 0
  , .succ 0    -- 1: 1
  , .param 12  -- 2: param u
  ]

@[expose] def v2LpiDemoExprBytes : List (List UInt8) :=
  [ sfEncExpr (.sort 0)                      -- 0: Prop
  , sfEncExpr (.sort 1)                      -- 1: Type 0
  , sfEncExpr (.const 2 [])                  -- 2: Nat
  , sfEncExpr (.forallE 5 2 2)               -- 3: Nat → Nat
  , sfEncExpr (.const 6 [])                  -- 4: String
  , sfEncExpr (.forallE 5 2 4)               -- 5: Nat → String
  , sfEncExpr (.const 8 [])                  -- 6: ByteArray
  , sfEncExpr (.forallE 5 2 6)               -- 7: Nat → ByteArray
  -- Eq.{u} & Eq.refl.{u}
  , sfEncExpr (.sort 2)                      -- 8: Sort u
  , sfEncExpr (.bvar 0)                      -- 9: #0
  , sfEncExpr (.bvar 1)                      -- 10: #1
  , sfEncExpr (.forallE 14 10 0)             -- 11: ∀ (b : #1), Prop
  , sfEncExpr (.forallE 5 9 11)              -- 12: ∀ (a : #0) (b : #1), Prop
  , sfEncExpr (.forallE 13 8 12)             -- 13: Eq.{u} type
  , sfEncExpr (.const 10 [2])                -- 14: Eq.{u}
  , sfEncExpr (.app 14 10)                   -- 15: Eq.{u} #1
  , sfEncExpr (.app 15 9)                    -- 16: Eq.{u} #1 #0
  , sfEncExpr (.app 16 9)                    -- 17: Eq.{u} #1 #0 #0
  , sfEncExpr (.forallE 5 9 17)              -- 18: ∀ (a : #0), Eq.{u} #1 #0 #0
  , sfEncExpr (.forallE 13 8 18)             -- 19: Eq.refl.{u} type
  -- Shared constants & literals
  , sfEncExpr (.const 10 [1])                -- 20: Eq.{1}
  , sfEncExpr (.app 20 2)                    -- 21: Eq.{1} Nat
  , sfEncExpr (.const 11 [1])                -- 22: Eq.refl.{1}
  , sfEncExpr (.app 22 2)                    -- 23: Eq.refl.{1} Nat
  , sfEncExpr (.const 10 [0])                -- 24: Eq.{0}
  , sfEncExpr (.const 11 [0])                -- 25: Eq.refl.{0}
  , sfEncExpr (.litNat 0)                    -- 26: 0
  , sfEncExpr (.litNat 2)                    -- 27: 2
  , sfEncExpr (.litNat 3)                    -- 28: 3
  , sfEncExpr (.litNat 5)                    -- 29: 5
  , sfEncExpr (.litNat 7)                    -- 30: 7
  , sfEncExpr (.litNat 42)                   -- 31: 42
  -- Feature 1: nested .letE (`letDemo := let x : Nat := 42; let y : Nat := x; y`) + zeta thm
  , v2LpiEncLetE 14 2 9 9 false              -- 32: let y : Nat := #0; #0
  , v2LpiEncLetE 5 2 31 32 false             -- 33: let x : Nat := 42; let y : Nat := x; y
  , sfEncExpr (.const 20 [])                 -- 34: letDemo
  , sfEncExpr (.app 21 34)                   -- 35: Eq.{1} Nat letDemo
  , sfEncExpr (.app 35 31)                   -- 36: Eq.{1} Nat letDemo 42
  , sfEncExpr (.app 23 31)                   -- 37: Eq.refl.{1} Nat 42
  -- Feature 2: .proj "ByteArray" 0 (`baGetData : ByteArray → Nat := fun b => b.0`) + proj iota
  , sfEncExpr (.forallE 14 6 2)              -- 38: ByteArray → Nat
  , v2LpiEncProj 8 0 9                       -- 39: (#0).0 (ByteArray.0)
  , sfEncExpr (.lam 14 6 39)                 -- 40: fun b : ByteArray => b.0
  , sfEncExpr (.const 22 [])                 -- 41: baGetData
  , sfEncExpr (.const 9 [])                  -- 42: ByteArray.mk
  , sfEncExpr (.app 42 31)                   -- 43: ByteArray.mk 42
  , sfEncExpr (.app 41 43)                   -- 44: baGetData (ByteArray.mk 42)
  , sfEncExpr (.app 21 44)                   -- 45: Eq.{1} Nat (baGetData (ByteArray.mk 42))
  , sfEncExpr (.app 45 31)                   -- 46: Eq.{1} Nat (baGetData (ByteArray.mk 42)) 42
  -- Feature 3: Nat.rec (`natPred`, `natAdd`) + Nat.rec iota (`natAdd 2 3 = 5`)
  , sfEncExpr (.const 15 [1])                -- 47: Nat.rec.{1}
  , sfEncExpr (.lam 5 2 2)                   -- 48: fun _ : Nat => Nat
  , sfEncExpr (.app 47 48)                   -- 49: Nat.rec.{1} (fun _ => Nat)
  , sfEncExpr (.lam 14 2 10)                 -- 50: fun _ : Nat => #1
  , sfEncExpr (.lam 5 2 50)                  -- 51: fun k _ : Nat => k
  , sfEncExpr (.app 49 26)                   -- 52: Nat.rec.{1} (fun _ => Nat) 0
  , sfEncExpr (.app 52 51)                   -- 53: Nat.rec.{1} (fun _ => Nat) 0 (fun k _ => k)
  , sfEncExpr (.app 53 9)                    -- 54: Nat.rec.{1} ... #0
  , sfEncExpr (.lam 5 2 54)                  -- 55: natPred value
  , sfEncExpr (.forallE 5 2 3)               -- 56: Nat → Nat → Nat
  , sfEncExpr (.const 4 [])                  -- 57: Nat.succ
  , sfEncExpr (.app 57 9)                    -- 58: Nat.succ #0
  , sfEncExpr (.lam 14 2 58)                 -- 59: fun ih : Nat => Nat.succ ih
  , sfEncExpr (.lam 5 2 59)                  -- 60: fun _ ih : Nat => Nat.succ ih
  , sfEncExpr (.app 49 10)                   -- 61: Nat.rec.{1} (fun _ => Nat) #1
  , sfEncExpr (.app 61 60)                   -- 62: Nat.rec.{1} motive #1 step
  , sfEncExpr (.app 62 9)                    -- 63: Nat.rec.{1} ... #0
  , sfEncExpr (.lam 14 2 63)                 -- 64: fun n : Nat => Nat.rec ... n
  , sfEncExpr (.lam 5 2 64)                  -- 65: natAdd value
  , sfEncExpr (.const 25 [])                 -- 66: natAdd
  , sfEncExpr (.app 66 27)                   -- 67: natAdd 2
  , sfEncExpr (.app 67 28)                   -- 68: natAdd 2 3
  , sfEncExpr (.app 21 68)                   -- 69: Eq.{1} Nat (natAdd 2 3)
  , sfEncExpr (.app 69 29)                   -- 70: Eq.{1} Nat (natAdd 2 3) 5
  , sfEncExpr (.app 23 29)                   -- 71: Eq.refl.{1} Nat 5
  -- Feature 4a: Eq.rec at Type 0 (`eqSubstNat`) + iota (`eqSubstRefl`)
  , sfEncExpr (.app 21 10)                   -- 72: Eq.{1} Nat #1
  , sfEncExpr (.app 72 9)                    -- 73: Eq.{1} Nat #1 #0
  , sfEncExpr (.forallE 5 73 3)              -- 74: Eq.{1} Nat #1 #0 → Nat → Nat
  , sfEncExpr (.forallE 14 2 74)             -- 75: ∀ b : Nat, Eq.{1} Nat #1 b → Nat → Nat
  , sfEncExpr (.forallE 5 2 75)              -- 76: eqSubstNat type
  , sfEncExpr (.const 16 [1, 1])             -- 77: Eq.rec.{1, 1}
  , sfEncExpr (.app 77 2)                    -- 78: Eq.rec.{1, 1} Nat
  , sfEncExpr (.bvar 3)                      -- 79: #3 (a at depth 4)
  , sfEncExpr (.bvar 2)                      -- 80: #2 (b at depth 4)
  , sfEncExpr (.app 78 79)                   -- 81: Eq.rec.{1, 1} Nat #3
  , sfEncExpr (.bvar 4)                      -- 82: #4 (a at depth 5, inside motive)
  , sfEncExpr (.app 21 82)                   -- 83: Eq.{1} Nat #4
  , sfEncExpr (.app 83 9)                    -- 84: Eq.{1} Nat #4 #0
  , sfEncExpr (.lam 5 84 2)                  -- 85: fun _ : Eq.{1} Nat #4 #0 => Nat
  , sfEncExpr (.lam 14 2 85)                 -- 86: fun y _ => Nat (motive at depth 4)
  , sfEncExpr (.app 81 86)                   -- 87: Eq.rec.{1, 1} Nat #3 motive
  , sfEncExpr (.app 87 9)                    -- 88: Eq.rec.{1, 1} Nat #3 motive #0 (x)
  , sfEncExpr (.app 88 80)                   -- 89: Eq.rec.{1, 1} Nat #3 motive #0 #2 (b)
  , sfEncExpr (.app 89 10)                   -- 90: Eq.rec.{1, 1} Nat #3 motive #0 #2 #1 (h)
  , sfEncExpr (.lam 5 2 90)                  -- 91: fun x : Nat => ...
  , sfEncExpr (.lam 5 73 91)                 -- 92: fun h : Eq.{1} Nat #1 #0 => ...
  , sfEncExpr (.lam 14 2 92)                 -- 93: fun b : Nat => ...
  , sfEncExpr (.lam 5 2 93)                  -- 94: eqSubstNat value
  , sfEncExpr (.const 27 [])                 -- 95: eqSubstNat
  , sfEncExpr (.app 95 26)                   -- 96: eqSubstNat 0
  , sfEncExpr (.app 96 26)                   -- 97: eqSubstNat 0 0
  , sfEncExpr (.app 23 26)                   -- 98: Eq.refl.{1} Nat 0
  , sfEncExpr (.app 97 98)                   -- 99: eqSubstNat 0 0 (Eq.refl 0)
  , sfEncExpr (.app 99 30)                   -- 100: eqSubstNat 0 0 (Eq.refl 0) 7
  , sfEncExpr (.app 21 100)                  -- 101: Eq.{1} Nat (eqSubstNat 0 0 (Eq.refl 0) 7)
  , sfEncExpr (.app 101 30)                  -- 102: Eq.{1} Nat (eqSubstNat 0 0 (Eq.refl 0) 7) 7
  , sfEncExpr (.app 23 30)                   -- 103: Eq.refl.{1} Nat 7
  -- Feature 4b: Eq.rec at Prop (`eqSymmNat`) + iota (`eqSymmRefl` at `Eq.{0}`)
  , sfEncExpr (.app 21 10)                   -- 104: Eq.{1} Nat #1 (b at depth 3)
  , sfEncExpr (.app 104 80)                  -- 105: Eq.{1} Nat #1 #2 (Eq b a at depth 3)
  , sfEncExpr (.forallE 5 73 105)            -- 106: Eq.{1} Nat #1 #0 → Eq.{1} Nat #0 #1
  , sfEncExpr (.forallE 14 2 106)            -- 107: ∀ b : Nat, ...
  , sfEncExpr (.forallE 5 2 107)             -- 108: eqSymmNat type
  , sfEncExpr (.const 16 [0, 1])             -- 109: Eq.rec.{0, 1}
  , sfEncExpr (.app 109 2)                   -- 110: Eq.rec.{0, 1} Nat
  , sfEncExpr (.app 110 80)                  -- 111: Eq.rec.{0, 1} Nat #2 (a at depth 3)
  , sfEncExpr (.app 21 79)                   -- 112: Eq.{1} Nat #3 (a at depth 4)
  , sfEncExpr (.app 112 9)                   -- 113: Eq.{1} Nat #3 #0
  , sfEncExpr (.app 21 10)                   -- 114: Eq.{1} Nat #1 (y at depth 5)
  , sfEncExpr (.app 114 82)                  -- 115: Eq.{1} Nat #1 #4 (Eq y a at depth 5)
  , sfEncExpr (.lam 5 113 115)               -- 116: fun _ : Eq a y => Eq y a
  , sfEncExpr (.lam 14 2 116)                -- 117: fun y _ => Eq y a
  , sfEncExpr (.app 111 117)                 -- 118: Eq.rec.{0, 1} Nat #2 motive
  , sfEncExpr (.app 23 80)                   -- 119: Eq.refl.{1} Nat #2
  , sfEncExpr (.app 118 119)                 -- 120: Eq.rec.{0, 1} Nat #2 motive (Eq.refl #2)
  , sfEncExpr (.app 120 10)                  -- 121: ... #1 (b)
  , sfEncExpr (.app 121 9)                   -- 122: ... #0 (h)
  , sfEncExpr (.lam 5 73 122)                -- 123: fun h => ...
  , sfEncExpr (.lam 14 2 123)                -- 124: fun b => ...
  , sfEncExpr (.lam 5 2 124)                 -- 125: eqSymmNat value
  , sfEncExpr (.const 29 [])                 -- 126: eqSymmNat
  , sfEncExpr (.app 126 26)                  -- 127: eqSymmNat 0
  , sfEncExpr (.app 127 26)                  -- 128: eqSymmNat 0 0
  , sfEncExpr (.app 128 98)                  -- 129: eqSymmNat 0 0 (Eq.refl 0)
  , sfEncExpr (.app 21 26)                   -- 130: Eq.{1} Nat 0
  , sfEncExpr (.app 130 26)                  -- 131: Eq.{1} Nat 0 0
  , sfEncExpr (.app 24 131)                  -- 132: Eq.{0} (Eq.{1} Nat 0 0)
  , sfEncExpr (.app 132 129)                 -- 133: Eq.{0} (Eq 0 0) (eqSymmNat 0 0 (Eq.refl 0))
  , sfEncExpr (.app 133 98)                  -- 134: eqSymmRefl type
  , sfEncExpr (.app 25 131)                  -- 135: Eq.refl.{0} (Eq.{1} Nat 0 0)
  , sfEncExpr (.app 135 98)                  -- 136: Eq.refl.{0} (Eq.{1} Nat 0 0) (Eq.refl 0)
  -- Feature 5: Quot.lift reduction (`quotLiftRed`)
  , sfEncExpr (.const 19 [1, 1])             -- 137: Quot.lift.{1, 1}
  , sfEncExpr (.app 137 2)                   -- 138: Quot.lift.{1, 1} Nat
  , sfEncExpr (.lam 14 2 73)                 -- 139: fun b : Nat => Eq.{1} Nat #1 b
  , sfEncExpr (.lam 5 2 139)                 -- 140: r := fun a b : Nat => Eq.{1} Nat a b
  , sfEncExpr (.app 138 140)                 -- 141: Quot.lift.{1, 1} Nat r
  , sfEncExpr (.app 141 2)                   -- 142: Quot.lift.{1, 1} Nat r Nat
  , sfEncExpr (.lam 5 2 9)                   -- 143: f := fun n : Nat => n
  , sfEncExpr (.app 142 143)                 -- 144: Quot.lift.{1, 1} Nat r Nat f
  , sfEncExpr (.lam 5 73 9)                  -- 145: fun h : Eq a b => h
  , sfEncExpr (.lam 14 2 145)                -- 146: fun b h => h
  , sfEncExpr (.lam 5 2 146)                 -- 147: h := fun a b (h : Eq a b) => h
  , sfEncExpr (.app 144 147)                 -- 148: Quot.lift.{1, 1} Nat r Nat f h
  , sfEncExpr (.const 18 [1])                -- 149: Quot.mk.{1}
  , sfEncExpr (.app 149 2)                   -- 150: Quot.mk.{1} Nat
  , sfEncExpr (.app 150 140)                 -- 151: Quot.mk.{1} Nat r
  , sfEncExpr (.app 151 26)                  -- 152: Quot.mk.{1} Nat r 0
  , sfEncExpr (.app 148 152)                 -- 153: Quot.lift.{1, 1} Nat r Nat f h (mk 0)
  , sfEncExpr (.app 21 153)                  -- 154: Eq.{1} Nat (Quot.lift ...)
  , sfEncExpr (.app 154 26)                  -- 155: quotLiftRed type
  -- Feature 6a: eta (`etaNat : ∀ f : Nat → Nat, Eq.{1} (Nat → Nat) (fun x => f x) f`)
  , sfEncExpr (.app 20 3)                    -- 156: Eq.{1} (Nat → Nat)
  , sfEncExpr (.app 10 9)                    -- 157: #1 #0 (f x)
  , sfEncExpr (.lam 5 2 157)                 -- 158: fun x : Nat => #1 x
  , sfEncExpr (.app 156 158)                 -- 159: Eq.{1} (Nat → Nat) (fun x => f x)
  , sfEncExpr (.app 159 9)                   -- 160: Eq.{1} (Nat → Nat) (fun x => f x) f
  , sfEncExpr (.forallE 5 3 160)             -- 161: etaNat type
  , sfEncExpr (.app 22 3)                    -- 162: Eq.refl.{1} (Nat → Nat)
  , sfEncExpr (.app 162 9)                   -- 163: Eq.refl.{1} (Nat → Nat) #0
  , sfEncExpr (.lam 5 3 163)                 -- 164: etaNat value
  -- Feature 6b: proofIrrel (`proofIrrelThm : ∀ (P : Prop) (p1 p2 : P), Eq.{0} P p1 p2`)
  , sfEncExpr (.app 24 80)                   -- 165: Eq.{0} #2 (P at depth 3)
  , sfEncExpr (.app 165 10)                  -- 166: Eq.{0} #2 #1 (p1)
  , sfEncExpr (.app 166 9)                   -- 167: Eq.{0} #2 #1 #0 (p2)
  , sfEncExpr (.forallE 14 10 167)           -- 168: ∀ p2 : #1, Eq.{0} #2 #1 p2
  , sfEncExpr (.forallE 5 9 168)             -- 169: ∀ p1 : #0, ∀ p2 : #1, Eq.{0} #2 p1 p2
  , sfEncExpr (.forallE 13 0 169)            -- 170: proofIrrelThm type
  , sfEncExpr (.app 25 80)                   -- 171: Eq.refl.{0} #2
  , sfEncExpr (.app 171 10)                  -- 172: Eq.refl.{0} #2 #1 (p1)
  , sfEncExpr (.lam 14 10 172)               -- 173: fun p2 : #1 => Eq.refl.{0} #2 #1
  , sfEncExpr (.lam 5 9 173)                 -- 174: fun p1 : #0 => fun p2 => Eq.refl.{0} #2 p1
  , sfEncExpr (.lam 13 0 174)                -- 175: proofIrrelThm value
  ]

@[expose] def v2LpiDemoDeclsEnc : List (Option SfDeclEnc) :=
  [ some (.inductDecl [] 0 0 [(1, 0, [])])                               -- 0: False
  , some (.inductDecl [] 0 0 [(2, 1, [(3, 2), (4, 3)])])                 -- 1: Nat
  , some (.inductDecl [] 0 0 [(6, 1, [(7, 5)])])                         -- 2: String
  , some (.inductDecl [] 0 0 [(8, 1, [(9, 7)])])                         -- 3: ByteArray
  , some (.inductDecl [12] 2 0 [(10, 13, [(11, 19)])])                   -- 4: Eq.{u}
  , none                                                                 -- 5: .quotDecl
  , some (.defnDecl 20 [] 2 33 2 1 1)                                    -- 6: letDemo
  , some (.thmDecl 21 [] 36 37)                                          -- 7: letDemoEq
  , some (.defnDecl 22 [] 38 40 2 1 1)                                   -- 8: baGetData
  , some (.thmDecl 23 [] 46 37)                                          -- 9: baProjIota
  , some (.defnDecl 24 [] 3 55 2 1 1)                                    -- 10: natPred
  , some (.defnDecl 25 [] 56 65 2 1 1)                                   -- 11: natAdd
  , some (.thmDecl 26 [] 70 71)                                          -- 12: natAdd23
  , some (.defnDecl 27 [] 76 94 2 1 1)                                   -- 13: eqSubstNat
  , some (.thmDecl 28 [] 102 103)                                        -- 14: eqSubstRefl
  , some (.defnDecl 29 [] 108 125 2 1 1)                                 -- 15: eqSymmNat
  , some (.thmDecl 30 [] 134 136)                                        -- 16: eqSymmRefl
  , some (.thmDecl 31 [] 155 98)                                         -- 17: quotLiftRed
  , some (.thmDecl 32 [] 161 164)                                        -- 18: etaNat
  , some (.thmDecl 33 [] 170 175)                                        -- 19: proofIrrelThm
  ]

/-- Concrete 20-declaration `.lksf` byte stream exercising ALL 6 MR-226 features (`.letE`/zeta,
`.proj "ByteArray" 0` + projection iota, `Nat.rec` + `natAdd 2 3 = 5`, `Eq.rec` at Type 0 & Prop,
`Quot.lift` reduction, `eta`, AND `proofIrrel`) in one single file! -/
@[expose] def v2LpiFullDemoLksfBytes : List UInt8 :=
  v2LpiEncStreamRaw v2LpiDemoNames v2LpiDemoLevels v2LpiDemoExprBytes v2LpiDemoDeclsEnc

/-- Expected decoded declaration list for `v2LpiFullDemoLksfBytes` (`20` declarations). -/
@[expose] def v2LpiFullDemoDecls : List LkDecl :=
  match sfDecodeFilePure v2LpiFullDemoLksfBytes with
  | some ds => ds
  | none => []

theorem v2LpiFullDemoLksfBytes_decode_eq :
    sfDecodeFilePure v2LpiFullDemoLksfBytes = some v2LpiFullDemoDecls := by t_kernel_rfl

theorem v2LpiFullDemoDecls_length : v2LpiFullDemoDecls.length = 20 := by t_kernel_rfl

theorem v2LpiFullDemoDecls_prefix :
    v2LpiFullDemoDecls.take 6 =
      [v2All5ZeroHypFalseDecl, v2MiqNatDecl, v2MiqStringDecl,
       v2MiqByteArrayDecl, v2MiqEqDecl, .quotDecl] := by t_kernel_rfl

theorem v2LpiFullDemoDecls_stream : v2PiLpiStream v2LpiFullDemoDecls = true := by t_kernel_rfl

theorem v2LpiFullDemoLksfBytes_in_dom {slabLen maxArena : Nat}
    (hLen : v2LpiFullDemoLksfBytes.length + (slabLen + 8) ≤ maxArena)
    (hSlab : 4096 ≤ slabLen) :
    lkSfV2SingleFileStd3NoMDataPostIndLpiDom slabLen maxArena #[v2LpiFullDemoLksfBytes] = true := by
  unfold lkSfV2SingleFileStd3NoMDataPostIndLpiDom
  have hBase : lkSfV2SingleFileStd3NoMDataDom slabLen maxArena #[v2LpiFullDemoLksfBytes] = true :=
    lkSfV2SingleFileStd3NoMDataDom_of_len hSlab hLen (by t_kernel_rfl)
  have h0 : (#[v2LpiFullDemoLksfBytes] : NativeInputs)[0]? = some v2LpiFullDemoLksfBytes := rfl
  rw [hBase, Bool.true_and, h0]; dsimp only
  rw [v2LpiFullDemoLksfBytes_decode_eq]; exact v2LpiFullDemoDecls_stream

end

#assert_std3 v2PiLpiUpdateFlagsInd
#assert_std3 v2PiLpiPhase2Stream
#assert_std3 v2PiLpiStreamAux
#assert_std3 v2PiLpiStream
#assert_std3 lkSfV2SingleFileStd3NoMDataPostIndLpiDom
#assert_std3 lkSfV2SingleFileStd3NoMDataPostIndLpiDom_props
#assert_std3 lkSfV2SingleFileStd3NoMDataPostIndLitDom_sub_postIndLpi
#assert_std3 v2LpiEncLetE
#assert_std3 v2LpiEncProj
#assert_std3 v2LpiEncStreamRaw
#assert_std3 v2LpiDemoNames
#assert_std3 v2LpiDemoLevels
#assert_std3 v2LpiDemoExprBytes
#assert_std3 v2LpiDemoDeclsEnc
#assert_std3 v2LpiFullDemoLksfBytes
#assert_std3 v2LpiFullDemoDecls
#assert_std3 v2LpiFullDemoLksfBytes_decode_eq
#assert_std3 v2LpiFullDemoDecls_length
#assert_std3 v2LpiFullDemoDecls_prefix
#assert_std3 v2LpiFullDemoDecls_stream
#assert_std3 v2LpiFullDemoLksfBytes_in_dom

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLpiDom
