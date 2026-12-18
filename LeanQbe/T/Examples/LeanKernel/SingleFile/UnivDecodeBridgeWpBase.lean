/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeSpec
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsData
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclCtors
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Pure Decoder Parity & Concrete `LkLiveHeapInvCore` `DecodeModel` (`UnivDecodeBridgeWpBase`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, `#assert_std3` on 100% of public declarations) Wave-C Track-1 (`SF-C1`) foundation:

1. **Exact Pure Decoder Parity (`univDecodeFilePure_eq_sfDecodeFilePure`):**
   - Proves `∀ bs : List UInt8, univDecodeFilePure bs = sfDecodeFilePure bs` (`0` `sorry`),
     plus companion `univDecPinOne_eq_sfDecodeCInfoPure`.
2. **Concrete `DecodeModel` (`lkDecodeModel`) over `LkLiveHeapInvCore` + `MultiHeapInv`:**
   - `DecodeSt := LkHeapMap × RawMap` (`RawMap := AllocMap`), `RawTok := Nat` (`cap`),
   - Exact ST RC conservation (`o.hdr.rc = lkRcStuckSt ∨ o.hdr.rc.toNat = roots p +
     internalRefsAux H p addrs`), `LkObjCsSzWf`, `LkDecodeMpzWf`, `LkDecodeNoDangling`,
     `raw`-disjointness from `H`/`Q`/`delStack`/`mpzBufs`,
   - Exact denotation `lkDecodeDen` covering all `25` `LkDecVal` constructors (with `o.hdr.rc = 1`
     on `.inductValPartial` / `.ctorValPartial`, `DepthBounded` on `.level`/`.levelList`, and
     `BVarRangeBounded` on `.expr`),
   - Direct bridge `lkDecodeInv_to_liveHeapInvCore` into `UnivHeapDen.LkLiveHeapInvCore`.
3. **Heap-Transition Primitives & Read-Only View Extractors:**
   - Direct transitions for `c0_mheap_malloc`, `c0_mheap_free`, `lk_inc`, fresh `lk_alloc_ctor`,
     `lk_alloc_string`, `lk_nat_from_u64`, `lk_alloc_mpz_limbs`, `lk_rh_mk_regular`, and in-place
     `rc = 1` mutations (`lk_induct_val_finish`, `lk_ctor_val_set_unsafe`),
   - Non-separating read-only views (`lkNameHashAt`, `lkStringFullAt`, `lkNameNumHashPartAt`,
     `lkLevelDataAt`, `lkExprObjDataAt`, `lkLevelListMemAt`, `lkNatModU64At`, `lkLitHashAt`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.BigNum
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeSpec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivDecodeBridgeWpBase leaked arch imports: {arch.toList}"

public section

/-! ## 1. Exact Pure Decoder Parity (`univDecodeFilePure = sfDecodeFilePure`) -/

private theorem opt_bind_some_eq_map {α β : Type} (o : Option α) (f : α → β) :
    o.bind (fun x => some (f x)) = o.map f := by
  cases o <;> rfl

theorem univDecU8_eq_sfDecU8 (bs : List UInt8) : univDecU8 bs = sfDecU8 bs := by
  cases bs <;> rfl

theorem univDecU32_eq_sfDecU32 (bs : List UInt8) : univDecU32 bs = sfDecU32 bs := by
  rcases bs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> rfl

theorem univDecU64_eq_sfDecU64 (bs : List UInt8) : univDecU64 bs = sfDecU64 bs := by
  rcases bs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩ <;> rfl

theorem univDecBytesExact_eq_sfDecBytesExact :
    ∀ (k : Nat) (bs : List UInt8), univDecBytesExact k bs = sfDecBytesExact k bs
  | 0, _ => rfl
  | k + 1, [] => rfl
  | k + 1, b :: r => by
    simp only [univDecBytesExact, sfDecBytesExact, univDecBytesExact_eq_sfDecBytesExact k r]

theorem univDecString_eq_sfDecString (bs : List UInt8) : univDecString bs = sfDecString bs := by
  unfold univDecString sfDecString sfMaxStrLen
  change (univDecU32 bs).bind _ = (sfDecU32 bs).bind _
  rw [univDecU32_eq_sfDecU32]
  cases sfDecU32 bs with
  | none => rfl
  | some p =>
    dsimp only [Option.bind]
    split <;> simp [univDecBytesExact_eq_sfDecBytesExact]

theorem univDecIdxListAux_eq_sfDecIdxListAux {α : Type} (tbl : Array α) :
    ∀ (k : Nat) (bs : List UInt8), univDecIdxListAux tbl k bs = sfDecIdxListAux tbl k bs
  | 0, _ => rfl
  | k + 1, bs => by
    unfold univDecIdxListAux sfDecIdxListAux
    change (univDecU32 bs).bind _ = (sfDecU32 bs).bind _
    rw [univDecU32_eq_sfDecU32]
    cases sfDecU32 bs with
    | none => rfl
    | some p =>
      dsimp only [Option.bind]
      cases tbl[p.1]? with
      | none => rfl
      | some x =>
        dsimp only [Option.bind]
        rw [univDecIdxListAux_eq_sfDecIdxListAux tbl k p.2]
        exact opt_bind_some_eq_map _ _

theorem univDecIdxList_eq_sfDecIdxList {α : Type} (tbl : Array α) (bs : List UInt8) :
    univDecIdxList tbl bs = sfDecIdxList tbl bs := by
  unfold univDecIdxList sfDecIdxList sfMaxListLen
  change (univDecU32 bs).bind _ = (sfDecU32 bs).bind _
  rw [univDecU32_eq_sfDecU32]
  cases sfDecU32 bs with
  | none => rfl
  | some p =>
    dsimp only [Option.bind]
    split <;> simp [univDecIdxListAux_eq_sfDecIdxListAux]

theorem univDecBinderInfo_eq_sfDecBinderInfo (n : Nat) :
    univDecBinderInfo n = sfDecBinderInfo n := by
  match n with | 0 | 1 | 2 | _ + 3 => rfl

theorem univDecSafetyClamp_eq_sfDecSafetyClamp (n : Nat) :
    univDecSafetyClamp n = sfDecSafetyClamp n := by
  match n with | 0 | 1 | 2 | _ + 3 => rfl

theorem univDecQuotKindClamp_eq_sfDecQuotKindClamp (n : Nat) :
    univDecQuotKindClamp n = sfDecQuotKindClamp n := by
  match n with | 0 | 1 | 2 | 3 | _ + 4 => rfl

theorem univDecLimbsAux_eq_sfDecLimbsAux :
    ∀ (k : Nat) (bs : List UInt8), univDecLimbsAux k bs = sfDecLimbsAux k bs
  | 0, _ => rfl
  | k + 1, bs => by
    unfold univDecLimbsAux sfDecLimbsAux
    change (univDecU64 bs).bind _ = (sfDecU64 bs).bind _
    rw [univDecU64_eq_sfDecU64]
    cases sfDecU64 bs with
    | none => rfl
    | some p =>
      dsimp only [Option.bind]
      rw [univDecLimbsAux_eq_sfDecLimbsAux k p.2]
      exact opt_bind_some_eq_map _ _

theorem univLimbsToNat_eq_sfLimbsToNat : ∀ ls : List Nat, univLimbsToNat ls = sfLimbsToNat ls
  | [] => rfl
  | w :: ws => by simp only [univLimbsToNat, sfLimbsToNat, univLimbsToNat_eq_sfLimbsToNat ws]

theorem univDecNamesAux_eq_sfDecodeNamesPure :
    ∀ (k : Nat) (acc : Array LkName) (bs : List UInt8),
      univDecNamesAux k acc bs = sfDecodeNamesPure k acc bs
  | 0, _, _ => rfl
  | k + 1, acc, bs => by
    unfold univDecNamesAux sfDecodeNamesPure sfDecodeNamePure
    change (univDecU8 bs).bind _ = ((sfDecU8 bs).bind _).bind _
    rw [univDecU8_eq_sfDecU8]
    cases sfDecU8 bs with
    | none => rfl
    | some p =>
      dsimp only [Option.bind]
      by_cases h0 : p.1 == 0
      · simp only [h0, ↓reduceIte]
        exact univDecNamesAux_eq_sfDecodeNamesPure k (acc.push .anonymous) p.2
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : p.1 == 1
        · simp only [h1, ↓reduceIte]
          change (univDecU32 p.2).bind _ = ((sfDecU32 p.2).bind _).bind _
          rw [univDecU32_eq_sfDecU32]
          cases sfDecU32 p.2 with
          | none => rfl
          | some p2 =>
            dsimp only [Option.bind]
            cases acc[p2.1]? with
            | none => rfl
            | some pnm =>
              dsimp only [Option.bind]
              change (univDecString p2.2).bind _ = ((sfDecString p2.2).map _).bind _
              rw [univDecString_eq_sfDecString]
              cases sfDecString p2.2 with
              | none => rfl
              | some p3 =>
                exact univDecNamesAux_eq_sfDecodeNamesPure k (acc.push (.str pnm p3.1)) p3.2
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : p.1 == 2
          · simp only [h2, ↓reduceIte]
            change (univDecU32 p.2).bind _ = ((sfDecU32 p.2).bind _).bind _
            rw [univDecU32_eq_sfDecU32]
            cases sfDecU32 p.2 with
            | none => rfl
            | some p2 =>
              dsimp only [Option.bind]
              change (univDecU64 p2.2).bind _ = ((sfDecU64 p2.2).bind _).bind _
              rw [univDecU64_eq_sfDecU64]
              cases sfDecU64 p2.2 with
              | none => rfl
              | some p3 =>
                dsimp only [Option.bind]
                cases acc[p2.1]? with
                | none => rfl
                | some pnm =>
                  exact univDecNamesAux_eq_sfDecodeNamesPure k (acc.push (.num pnm p3.1)) p3.2
          · simp only [h2, Bool.false_eq_true, ↓reduceIte]

theorem univDecLevelsAux_eq_sfDecodeLevelsPure (names : Array LkName) :
    ∀ (k : Nat) (acc : Array LkLevel) (bs : List UInt8),
      univDecLevelsAux names k acc bs = sfDecodeLevelsPure names k acc bs
  | 0, _, _ => rfl
  | k + 1, acc, bs => by
    unfold univDecLevelsAux sfDecodeLevelsPure sfDecodeLevelPure
    change (univDecU8 bs).bind _ = ((sfDecU8 bs).bind _).bind _
    rw [univDecU8_eq_sfDecU8]
    cases sfDecU8 bs with
    | none => rfl
    | some p =>
      dsimp only [Option.bind]
      by_cases h0 : p.1 == 0
      · simp only [h0, ↓reduceIte]
        exact univDecLevelsAux_eq_sfDecodeLevelsPure names k (acc.push .zero) p.2
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : p.1 == 1
        · simp only [h1, ↓reduceIte]
          change (univDecU32 p.2).bind _ = ((sfDecU32 p.2).bind _).bind _
          rw [univDecU32_eq_sfDecU32]
          cases sfDecU32 p.2 with
          | none => rfl
          | some p2 =>
            dsimp only [Option.bind]
            cases acc[p2.1]? with
            | none => rfl
            | some lu =>
              dsimp only [bind, Option.bind]
              by_cases hd : lu.structDepth + 1 > lkLevelMaxDepth
              · simp [hd]
              · simp only [hd, ↓reduceIte]
                exact univDecLevelsAux_eq_sfDecodeLevelsPure names k (acc.push (.succ lu)) p2.2
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]
          by_cases h23 : (p.1 == 2 || p.1 == 3) = true
          · simp only [h23, ↓reduceIte]
            change (univDecU32 p.2).bind _ = ((sfDecU32 p.2).bind _).bind _
            rw [univDecU32_eq_sfDecU32]
            cases sfDecU32 p.2 with
            | none => rfl
            | some p2 =>
              dsimp only [Option.bind]
              change (univDecU32 p2.2).bind _ = ((sfDecU32 p2.2).bind _).bind _
              rw [univDecU32_eq_sfDecU32]
              cases sfDecU32 p2.2 with
              | none => rfl
              | some p3 =>
                dsimp only [Option.bind]
                cases acc[p2.1]? with
                | none => rfl
                | some lu =>
                  dsimp only [bind, Option.bind]
                  cases acc[p3.1]? with
                  | none => rfl
                  | some lv =>
                    dsimp only [bind, Option.bind]
                    by_cases hd : Nat.max lu.structDepth lv.structDepth + 1 > lkLevelMaxDepth
                    · simp [hd]
                    · simp only [hd, ↓reduceIte]
                      exact univDecLevelsAux_eq_sfDecodeLevelsPure names k _ p3.2
          · simp only [h23, Bool.false_eq_true, ↓reduceIte]
            by_cases h4 : p.1 == 4
            · simp only [h4, ↓reduceIte]
              change (univDecU32 p.2).bind _ = ((sfDecU32 p.2).bind _).bind _
              rw [univDecU32_eq_sfDecU32]
              cases sfDecU32 p.2 with
              | none => rfl
              | some p2 =>
                dsimp only [Option.bind]
                cases names[p2.1]? with
                | none => rfl
                | some nm =>
                  exact univDecLevelsAux_eq_sfDecodeLevelsPure names k (acc.push (.param nm)) p2.2
            · simp only [h4, Bool.false_eq_true, ↓reduceIte]

theorem univDecExprOne_eq_sfDecodeExprPure (names : Array LkName) (levels : Array LkLevel)
    (exprs : Array LkExpr) (bs : List UInt8) :
    univDecExprOne names levels exprs bs = sfDecodeExprPure names levels exprs bs := by
  unfold univDecExprOne sfDecodeExprPure sfMaxLimbs
  change (univDecU8 bs).bind _ = (sfDecU8 bs).bind _
  rw [univDecU8_eq_sfDecU8]
  cases sfDecU8 bs with
  | none => rfl
  | some p =>
    dsimp only [Option.bind]
    by_cases h0 : p.1 == 0
    · simp only [h0, ↓reduceIte]
      change (univDecU64 p.2).bind _ = (sfDecU64 p.2).bind _
      rw [univDecU64_eq_sfDecU64]
    simp only [h0, Bool.false_eq_true, ↓reduceIte]
    by_cases h3 : p.1 == 3
    · simp only [h3, ↓reduceIte]
      change (univDecU32 p.2).bind _ = (sfDecU32 p.2).bind _
      rw [univDecU32_eq_sfDecU32]
      cases sfDecU32 p.2 with | none => rfl | some p2 => exact opt_bind_some_eq_map _ _
    simp only [h3, Bool.false_eq_true, ↓reduceIte]
    by_cases h4 : p.1 == 4
    · simp only [h4, ↓reduceIte]
      change (univDecU32 p.2).bind _ = (sfDecU32 p.2).bind _
      rw [univDecU32_eq_sfDecU32]
      cases sfDecU32 p.2 with
      | none => rfl
      | some p2 =>
        dsimp only [Option.bind]
        cases names[p2.1]? with
        | none => rfl
        | some nm =>
          dsimp only [Option.bind]
          change (univDecIdxList levels p2.2).bind _ = (sfDecIdxList levels p2.2).map _
          rw [univDecIdxList_eq_sfDecIdxList]; exact opt_bind_some_eq_map _ _
    simp only [h4, Bool.false_eq_true, ↓reduceIte]
    by_cases h5 : p.1 == 5
    · simp only [h5, ↓reduceIte]
      change (univDecU32 p.2).bind _ = (sfDecU32 p.2).bind _
      rw [univDecU32_eq_sfDecU32]
      cases sfDecU32 p.2 with
      | none => rfl
      | some p2 =>
        dsimp only [Option.bind]
        change (univDecU32 p2.2).bind _ = (sfDecU32 p2.2).bind _
        rw [univDecU32_eq_sfDecU32]
        cases sfDecU32 p2.2 with
        | none => rfl
        | some p3 =>
          dsimp only [Option.bind]
          cases exprs[p2.1]? with | none => rfl | some fe => exact opt_bind_some_eq_map _ _
    simp only [h5, Bool.false_eq_true, ↓reduceIte]
    by_cases h67 : (p.1 == 6 || p.1 == 7) = true
    · simp only [h67, ↓reduceIte]
      change (univDecU32 p.2).bind _ = (sfDecU32 p.2).bind _
      rw [univDecU32_eq_sfDecU32]
      cases sfDecU32 p.2 with
      | none => rfl
      | some p2 =>
        dsimp only [Option.bind]
        change (univDecU32 p2.2).bind _ = (sfDecU32 p2.2).bind _
        rw [univDecU32_eq_sfDecU32]
        cases sfDecU32 p2.2 with
        | none => rfl
        | some p3 =>
          dsimp only [Option.bind]
          change (univDecU32 p3.2).bind _ = (sfDecU32 p3.2).bind _
          rw [univDecU32_eq_sfDecU32]
          cases sfDecU32 p3.2 with
          | none => rfl
          | some p4 =>
            dsimp only [Option.bind]
            change (univDecU8 p4.2).bind _ = (sfDecU8 p4.2).bind _
            rw [univDecU8_eq_sfDecU8]
            cases sfDecU8 p4.2 with
            | none => rfl
            | some p5 =>
              dsimp only [Option.bind]
              cases names[p2.1]? with
              | none => rfl
              | some nm =>
                dsimp only [Option.bind]
                cases exprs[p3.1]? with
                | none => rfl
                | some te =>
                  dsimp only [Option.bind]
                  cases exprs[p4.1]? with
                  | none => rfl
                  | some be =>
                    dsimp only [bind, Option.bind, Option.map]
                    rw [univDecBinderInfo_eq_sfDecBinderInfo]
    simp only [h67, Bool.false_eq_true, ↓reduceIte]
    by_cases h8 : p.1 == 8
    · simp only [h8, ↓reduceIte]
      change (univDecU32 p.2).bind _ = (sfDecU32 p.2).bind _
      rw [univDecU32_eq_sfDecU32]
      cases sfDecU32 p.2 with
      | none => rfl
      | some p2 =>
        dsimp only [Option.bind]
        change (univDecU32 p2.2).bind _ = (sfDecU32 p2.2).bind _
        rw [univDecU32_eq_sfDecU32]
        cases sfDecU32 p2.2 with
        | none => rfl
        | some p3 =>
          dsimp only [Option.bind]
          change (univDecU32 p3.2).bind _ = (sfDecU32 p3.2).bind _
          rw [univDecU32_eq_sfDecU32]
          cases sfDecU32 p3.2 with
          | none => rfl
          | some p4 =>
            dsimp only [Option.bind]
            change (univDecU32 p4.2).bind _ = (sfDecU32 p4.2).bind _
            rw [univDecU32_eq_sfDecU32]
            cases sfDecU32 p4.2 with
            | none => rfl
            | some p5 =>
              dsimp only [Option.bind]
              change (univDecU8 p5.2).bind _ = (sfDecU8 p5.2).bind _
              rw [univDecU8_eq_sfDecU8]
              cases sfDecU8 p5.2 with
              | none => rfl
              | some p6 =>
                dsimp only [Option.bind]
                cases names[p2.1]? with
                | none => rfl
                | some _ =>
                  dsimp only [Option.bind]
                  cases exprs[p3.1]? with
                  | none => rfl
                  | some _ =>
                    dsimp only [Option.bind]
                    cases exprs[p4.1]? with
                    | none => rfl
                    | some _ => exact opt_bind_some_eq_map _ _
    simp only [h8, Bool.false_eq_true, ↓reduceIte]
    by_cases h9 : p.1 == 9
    · simp only [h9, ↓reduceIte]
      change (univDecU64 p.2).bind _ = (sfDecU64 p.2).map _
      rw [univDecU64_eq_sfDecU64]; exact opt_bind_some_eq_map _ _
    simp only [h9, Bool.false_eq_true, ↓reduceIte]
    by_cases h10 : p.1 == 10
    · simp only [h10, ↓reduceIte]
      change (univDecString p.2).bind _ = (sfDecString p.2).map _
      rw [univDecString_eq_sfDecString]; exact opt_bind_some_eq_map _ _
    simp only [h10, Bool.false_eq_true, ↓reduceIte]
    by_cases h11 : p.1 == 11
    · simp only [h11, ↓reduceIte]
      change (univDecU32 p.2).bind _ = (sfDecU32 p.2).bind _
      rw [univDecU32_eq_sfDecU32]
      cases sfDecU32 p.2 with
      | none => rfl
      | some p2 =>
        dsimp only [Option.bind]
        change (univDecU64 p2.2).bind _ = (sfDecU64 p2.2).bind _
        rw [univDecU64_eq_sfDecU64]
        cases sfDecU64 p2.2 with
        | none => rfl
        | some p3 =>
          dsimp only [Option.bind]
          change (univDecU32 p3.2).bind _ = (sfDecU32 p3.2).bind _
          rw [univDecU32_eq_sfDecU32]
          cases sfDecU32 p3.2 with
          | none => rfl
          | some p4 =>
            dsimp only [Option.bind]
            cases names[p2.1]? with | none => rfl | some _ => exact opt_bind_some_eq_map _ _
    simp only [h11, Bool.false_eq_true, ↓reduceIte]
    by_cases h12 : p.1 == 12
    · simp only [h12, ↓reduceIte]
      change (univDecU32 p.2).bind _ = (sfDecU32 p.2).bind _
      rw [univDecU32_eq_sfDecU32]
      cases sfDecU32 p.2 with
      | none => rfl
      | some p2 =>
        dsimp only [Option.bind]
        by_cases hnl : p2.1 > 4096
        · simp [hnl]
        · simp only [hnl, ↓reduceIte]
          change (univDecLimbsAux p2.1 p2.2).bind _ = (sfDecLimbsAux p2.1 p2.2).map _
          rw [univDecLimbsAux_eq_sfDecLimbsAux]
          cases sfDecLimbsAux p2.1 p2.2 with
          | none => rfl
          | some p3 => simp only [Option.bind, Option.map, univLimbsToNat_eq_sfLimbsToNat]
    simp only [h12, Bool.false_eq_true, ↓reduceIte]
    by_cases h13 : p.1 == 13
    · simp only [h13, ↓reduceIte]
      change (univDecU32 p.2).bind _ = (sfDecU32 p.2).bind _
      rw [univDecU32_eq_sfDecU32]
      cases sfDecU32 p.2 with | none => rfl | some p2 => exact opt_bind_some_eq_map _ _
    · simp only [h13, Bool.false_eq_true, ↓reduceIte]

theorem univDecExprsAux_eq_sfDecodeExprsPure (names : Array LkName) (levels : Array LkLevel) :
    ∀ (k : Nat) (acc : Array LkExpr) (bs : List UInt8),
      univDecExprsAux names levels k acc bs = sfDecodeExprsPure names levels k acc bs
  | 0, _, _ => rfl
  | k + 1, acc, bs => by
    unfold univDecExprsAux sfDecodeExprsPure
    change (univDecExprOne names levels acc bs).bind _ =
      (sfDecodeExprPure names levels acc bs).bind _
    rw [univDecExprOne_eq_sfDecodeExprPure]
    cases sfDecodeExprPure names levels acc bs with
    | none => rfl
    | some p => exact univDecExprsAux_eq_sfDecodeExprsPure names levels k (acc.push p.1) p.2

theorem univDecHints_eq_sfDecHints (bs : List UInt8) : univDecHints bs = sfDecHints bs := by
  unfold univDecHints sfDecHints
  change (univDecU8 bs).bind _ = (sfDecU8 bs).bind _
  rw [univDecU8_eq_sfDecU8]
  cases sfDecU8 bs with
  | none => rfl
  | some p =>
    dsimp only [Option.bind]
    change (univDecU32 p.2).bind _ = (sfDecU32 p.2).bind _
    rw [univDecU32_eq_sfDecU32]

theorem univDecCval_eq_sfDecCVal (names : Array LkName) (exprs : Array LkExpr) (bs : List UInt8) :
    univDecCval names exprs bs = sfDecCVal names exprs bs := by
  unfold univDecCval sfDecCVal
  change (univDecU32 bs).bind _ = (sfDecU32 bs).bind _
  rw [univDecU32_eq_sfDecU32]
  cases sfDecU32 bs with
  | none => rfl
  | some p1 =>
    dsimp only [Option.bind]
    cases names[p1.1]? with
    | none => rfl
    | some nm =>
      dsimp only [Option.bind]
      change (univDecIdxList names p1.2).bind _ = (sfDecIdxList names p1.2).bind _
      rw [univDecIdxList_eq_sfDecIdxList]
      cases sfDecIdxList names p1.2 with
      | none => rfl
      | some p2 =>
        dsimp only [Option.bind]
        change (univDecU32 p2.2).bind _ = (sfDecU32 p2.2).bind _
        rw [univDecU32_eq_sfDecU32]
        cases sfDecU32 p2.2 with | none => rfl | some p3 => exact opt_bind_some_eq_map _ _

theorem univDecCtorsAux_eq_sfDecCtorsPure (names : Array LkName) (exprs : Array LkExpr) :
    ∀ (k : Nat) (bs : List UInt8),
      univDecCtorsAux names exprs k bs = sfDecCtorsPure names exprs k bs
  | 0, _ => rfl
  | k + 1, bs => by
    unfold univDecCtorsAux sfDecCtorsPure
    change (univDecU32 bs).bind _ = (sfDecU32 bs).bind _
    rw [univDecU32_eq_sfDecU32]
    cases sfDecU32 bs with
    | none => rfl
    | some p1 =>
      dsimp only [Option.bind]
      change (univDecU32 p1.2).bind _ = (sfDecU32 p1.2).bind _
      rw [univDecU32_eq_sfDecU32]
      cases sfDecU32 p1.2 with
      | none => rfl
      | some p2 =>
        dsimp only [Option.bind]
        cases names[p1.1]? with
        | none => rfl
        | some cnm =>
          dsimp only [Option.bind]
          cases exprs[p2.1]? with
          | none => rfl
          | some cty =>
            dsimp only [Option.bind]
            rw [univDecCtorsAux_eq_sfDecCtorsPure names exprs k p2.2]
            exact opt_bind_some_eq_map _ _

theorem univDecIndType_eq_sfDecIndType (names : Array LkName) (exprs : Array LkExpr)
    (bs : List UInt8) :
    univDecIndType names exprs bs = sfDecIndType names exprs bs := by
  unfold univDecIndType sfDecIndType sfMaxListLen
  change (univDecU32 bs).bind _ = (sfDecU32 bs).bind _
  rw [univDecU32_eq_sfDecU32]
  cases sfDecU32 bs with
  | none => rfl
  | some p1 =>
    dsimp only [Option.bind]
    change (univDecU32 p1.2).bind _ = (sfDecU32 p1.2).bind _
    rw [univDecU32_eq_sfDecU32]
    cases sfDecU32 p1.2 with
    | none => rfl
    | some p2 =>
      dsimp only [Option.bind]
      change (univDecU32 p2.2).bind _ = (sfDecU32 p2.2).bind _
      rw [univDecU32_eq_sfDecU32]
      cases sfDecU32 p2.2 with
      | none => rfl
      | some p3 =>
        dsimp only [Option.bind]
        by_cases hnc : p3.1 > 256
        · simp [hnc]
        · simp only [hnc, ↓reduceIte]
          cases names[p1.1]? with
          | none => rfl
          | some nm =>
            dsimp only [Option.bind]
            cases exprs[p2.1]? with
            | none => rfl
            | some ty =>
              dsimp only [Option.bind]
              rw [univDecCtorsAux_eq_sfDecCtorsPure]
              exact opt_bind_some_eq_map _ _

theorem univDecIndTypesAux_eq_sfDecIndTypesPure (names : Array LkName) (exprs : Array LkExpr) :
    ∀ (k : Nat) (bs : List UInt8),
      univDecIndTypesAux names exprs k bs = sfDecIndTypesPure names exprs k bs
  | 0, _ => rfl
  | k + 1, bs => by
    unfold univDecIndTypesAux sfDecIndTypesPure
    change (univDecIndType names exprs bs).bind _ = (sfDecIndType names exprs bs).bind _
    rw [univDecIndType_eq_sfDecIndType]
    cases sfDecIndType names exprs bs with
    | none => rfl
    | some p1 =>
      dsimp only [Option.bind]
      rw [univDecIndTypesAux_eq_sfDecIndTypesPure names exprs k p1.2]
      exact opt_bind_some_eq_map _ _

theorem univDecDeclOne_eq_sfDecodeDeclPure (names : Array LkName) (exprs : Array LkExpr)
    (bs : List UInt8) :
    univDecDeclOne names exprs bs = sfDecodeDeclPure names exprs bs := by
  unfold univDecDeclOne sfDecodeDeclPure sfMaxIndTypes
  change (univDecU8 bs).bind _ = (sfDecU8 bs).bind _
  rw [univDecU8_eq_sfDecU8]
  cases sfDecU8 bs with
  | none => rfl
  | some p =>
    dsimp only [Option.bind]
    by_cases h4 : p.1 == 4
    · simp [h4]
    simp only [h4, Bool.false_eq_true, ↓reduceIte]
    by_cases h0 : p.1 == 0
    · simp only [h0, ↓reduceIte]
      change (univDecCval names exprs p.2).bind _ = (sfDecCVal names exprs p.2).bind _
      rw [univDecCval_eq_sfDecCVal]
      cases sfDecCVal names exprs p.2 with
      | none => rfl
      | some p2 =>
        dsimp only [Option.bind]
        change (univDecU8 p2.2).bind _ = (sfDecU8 p2.2).map _
        rw [univDecU8_eq_sfDecU8]; exact opt_bind_some_eq_map _ _
    simp only [h0, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : p.1 == 1
    · simp only [h1, ↓reduceIte]
      change (univDecCval names exprs p.2).bind _ = (sfDecCVal names exprs p.2).bind _
      rw [univDecCval_eq_sfDecCVal]
      cases sfDecCVal names exprs p.2 with
      | none => rfl
      | some p2 =>
        dsimp only [Option.bind]
        change (univDecU32 p2.2).bind _ = (sfDecU32 p2.2).bind _
        rw [univDecU32_eq_sfDecU32]
        cases sfDecU32 p2.2 with
        | none => rfl
        | some p3 =>
          dsimp only [Option.bind]
          cases exprs[p3.1]? with
          | none => rfl
          | some val =>
            dsimp only [Option.bind]
            change (univDecHints p3.2).bind _ = (sfDecHints p3.2).bind _
            rw [univDecHints_eq_sfDecHints]
            cases sfDecHints p3.2 with
            | none => rfl
            | some p4 =>
              dsimp only [Option.bind]
              change (univDecU8 p4.2).bind _ = (sfDecU8 p4.2).map _
              rw [univDecU8_eq_sfDecU8]
              cases sfDecU8 p4.2 with
              | none => rfl
              | some p5 =>
                simp only [Option.bind, Option.map, univDecSafetyClamp_eq_sfDecSafetyClamp]
    simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : p.1 == 2
    · simp only [h2, ↓reduceIte]
      change (univDecCval names exprs p.2).bind _ = (sfDecCVal names exprs p.2).bind _
      rw [univDecCval_eq_sfDecCVal]
      cases sfDecCVal names exprs p.2 with
      | none => rfl
      | some p2 =>
        dsimp only [Option.bind]
        change (univDecU32 p2.2).bind _ = (sfDecU32 p2.2).bind _
        rw [univDecU32_eq_sfDecU32]
        cases sfDecU32 p2.2 with | none => rfl | some p3 => exact opt_bind_some_eq_map _ _
    simp only [h2, Bool.false_eq_true, ↓reduceIte]
    by_cases h6 : p.1 == 6
    · simp only [h6, ↓reduceIte]
      change (univDecIdxList names p.2).bind _ = (sfDecIdxList names p.2).bind _
      rw [univDecIdxList_eq_sfDecIdxList]
      cases sfDecIdxList names p.2 with
      | none => rfl
      | some p2 =>
        dsimp only [Option.bind]
        change (univDecU64 p2.2).bind _ = (sfDecU64 p2.2).bind _
        rw [univDecU64_eq_sfDecU64]
        cases sfDecU64 p2.2 with
        | none => rfl
        | some p3 =>
          dsimp only [Option.bind]
          change (univDecU8 p3.2).bind _ = (sfDecU8 p3.2).bind _
          rw [univDecU8_eq_sfDecU8]
          cases sfDecU8 p3.2 with
          | none => rfl
          | some p4 =>
            dsimp only [Option.bind]
            change (univDecU32 p4.2).bind _ = (sfDecU32 p4.2).bind _
            rw [univDecU32_eq_sfDecU32]
            cases sfDecU32 p4.2 with
            | none => rfl
            | some p5 =>
              dsimp only [Option.bind]
              by_cases hnt : (p5.1 == 0 || p5.1 > 64) = true
              · simp [hnt]
              · simp only [hnt, Bool.false_eq_true, ↓reduceIte]
                change (univDecIndTypesAux names exprs p5.1 p5.2).bind _ =
                  (sfDecIndTypesPure names exprs p5.1 p5.2).map _
                rw [univDecIndTypesAux_eq_sfDecIndTypesPure]
                exact opt_bind_some_eq_map _ _
    · simp only [h6, Bool.false_eq_true, ↓reduceIte]

theorem univDecDeclsAux_eq_sfDecodeDeclsPure (names : Array LkName) (exprs : Array LkExpr) :
    ∀ (k : Nat) (bs : List UInt8),
      univDecDeclsAux names exprs k bs = sfDecodeDeclsPure names exprs k bs
  | 0, _ => rfl
  | k + 1, bs => by
    unfold univDecDeclsAux sfDecodeDeclsPure
    change (univDecDeclOne names exprs bs).bind _ = (sfDecodeDeclPure names exprs bs).bind _
    rw [univDecDeclOne_eq_sfDecodeDeclPure]
    cases sfDecodeDeclPure names exprs bs with
    | none => rfl
    | some p1 =>
      dsimp only [Option.bind]
      rw [univDecDeclsAux_eq_sfDecodeDeclsPure names exprs k p1.2]
      exact opt_bind_some_eq_map _ _

/-- **Exact Pure Decoder Parity (`SF-1b` ↔ `SF-0b`):**
`UnivDecodeHelpersWp.univDecodeFilePure` and `UnivDecodeSpec.sfDecodeFilePure` agree identically
on EVERY `bs : List UInt8`! -/
theorem univDecodeFilePure_eq_sfDecodeFilePure (bs : List UInt8) :
    univDecodeFilePure bs = sfDecodeFilePure bs := by
  unfold univDecodeFilePure sfDecodeFilePure sfHdrSize sfMagic sfMaxTableItems univMagicLksf
  by_cases hlen : bs.length < 20
  · simp [hlen]
  simp only [hlen, ↓reduceIte, bind, Option.bind]
  rw [univDecU32_eq_sfDecU32]
  cases sfDecU32 bs with
  | none => rfl
  | some p1 =>
    dsimp only
    rw [univDecU32_eq_sfDecU32]
    cases sfDecU32 p1.2 with
    | none => rfl
    | some p2 =>
      dsimp only
      rw [univDecU32_eq_sfDecU32]
      cases sfDecU32 p2.2 with
      | none => rfl
      | some p3 =>
        dsimp only
        rw [univDecU32_eq_sfDecU32]
        cases sfDecU32 p3.2 with
        | none => rfl
        | some p4 =>
          dsimp only
          rw [univDecU32_eq_sfDecU32]
          cases sfDecU32 p4.2 with
          | none => rfl
          | some p5 =>
            dsimp only
            by_cases hbad :
                (p1.1 != 0x46534B4C || p2.1 > 65536 || p3.1 > 65536 ||
                  p4.1 > 65536 || p5.1 > 65536) = true
            · simp only [hbad, ↓reduceIte]
            · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
              rw [univDecNamesAux_eq_sfDecodeNamesPure]
              cases sfDecodeNamesPure p2.1 #[] p5.2 with
              | none => rfl
              | some p6 =>
                dsimp only
                rw [univDecLevelsAux_eq_sfDecodeLevelsPure]
                cases sfDecodeLevelsPure p6.1 p3.1 #[] p6.2 with
                | none => rfl
                | some p7 =>
                  dsimp only
                  rw [univDecExprsAux_eq_sfDecodeExprsPure]
                  cases sfDecodeExprsPure p6.1 p7.1 p4.1 #[] p7.2 with
                  | none => rfl
                  | some p8 =>
                    dsimp only
                    rw [univDecDeclsAux_eq_sfDecodeDeclsPure]

/-- Companion Mode-V pin-entry decoder parity (`univDecPinOne` ↔ `sfDecodeCInfoPure`). -/
theorem univDecPinOne_eq_sfDecodeCInfoPure (names : Array LkName) (exprs : Array LkExpr)
    (bs : List UInt8) :
    (univDecPinOne names exprs bs).map
        (fun (ps, rem) => ((ps.name, ps.expected, ps.pinKind), rem)) =
      sfDecodeCInfoPure names exprs bs := by
  unfold univDecPinOne sfDecodeCInfoPure sfDecCVal
  change ((univDecU8 bs).bind _).map _ = (sfDecU8 bs).bind _
  rw [univDecU8_eq_sfDecU8]
  cases sfDecU8 bs with
  | none => rfl
  | some p1 =>
    dsimp only [Option.bind]
    change ((univDecU32 p1.2).bind _).map _ = ((sfDecU32 p1.2).bind _).bind _
    rw [univDecU32_eq_sfDecU32]
    cases sfDecU32 p1.2 with
    | none => rfl
    | some p2 =>
      dsimp only [Option.bind]
      cases names[p2.1]? with
      | none => rfl
      | some nm =>
        dsimp only [Option.bind]
        change ((univDecIdxList names p2.2).bind _).map _ =
          ((sfDecIdxList names p2.2).bind _).bind _
        rw [univDecIdxList_eq_sfDecIdxList]
        cases sfDecIdxList names p2.2 with
        | none => rfl
        | some p3 =>
          dsimp only [Option.bind]
          change ((univDecU32 p3.2).bind _).map _ = ((sfDecU32 p3.2).bind _).bind _
          rw [univDecU32_eq_sfDecU32]
          cases sfDecU32 p3.2 with
          | none => rfl
          | some p4 =>
            dsimp only [Option.bind]
            cases exprs[p4.1]? with
            | none => rfl
            | some ty =>
              dsimp only [Option.bind, Option.map]
              by_cases h0 : p1.1 == 0
              · simp only [h0, ↓reduceIte]
                change ((univDecU32 p4.2).bind _).map _ = (sfDecU32 p4.2).bind _
                rw [univDecU32_eq_sfDecU32]
                cases sfDecU32 p4.2 with
                | none => rfl
                | some p5 =>
                  dsimp only [Option.bind]
                  cases exprs[p5.1]? <;> rfl
              simp only [h0, Bool.false_eq_true, ↓reduceIte]
              by_cases h1 : p1.1 == 1
              · simp only [h1, ↓reduceIte]
                change ((univDecU32 p4.2).bind _).map _ = (sfDecU32 p4.2).bind _
                rw [univDecU32_eq_sfDecU32]
                cases sfDecU32 p4.2 with
                | none => rfl
                | some p5 =>
                  dsimp only [Option.bind]
                  cases exprs[p5.1]? with
                  | none => rfl
                  | some val =>
                    dsimp only [Option.bind]
                    change ((univDecHints p5.2).bind _).map _ = (sfDecHints p5.2).bind _
                    rw [univDecHints_eq_sfDecHints]
                    cases sfDecHints p5.2 with
                    | none => rfl
                    | some p6 =>
                      dsimp only [Option.bind]
                      change ((univDecU8 p6.2).bind _).map _ = (sfDecU8 p6.2).map _
                      rw [univDecU8_eq_sfDecU8]
                      cases sfDecU8 p6.2 with
                      | none => rfl
                      | some p7 =>
                        simp only [Option.bind, Option.map, univDecSafetyClamp_eq_sfDecSafetyClamp]
              simp only [h1, Bool.false_eq_true, ↓reduceIte]
              by_cases h2 : p1.1 == 2
              · simp only [h2, ↓reduceIte]
                change ((univDecU64 p4.2).bind _).map _ = (sfDecU64 p4.2).bind _
                rw [univDecU64_eq_sfDecU64]
                cases sfDecU64 p4.2 with
                | none => rfl
                | some p5 =>
                  dsimp only [Option.bind]
                  change ((univDecU64 p5.2).bind _).map _ = (sfDecU64 p5.2).bind _
                  rw [univDecU64_eq_sfDecU64]
                  cases sfDecU64 p5.2 with
                  | none => rfl
                  | some p6 =>
                    dsimp only [Option.bind]
                    change ((univDecIdxList names p6.2).bind _).map _ =
                      (sfDecIdxList names p6.2).bind _
                    rw [univDecIdxList_eq_sfDecIdxList]
                    cases sfDecIdxList names p6.2 with
                    | none => rfl
                    | some p7 =>
                      dsimp only [Option.bind]
                      change ((univDecIdxList names p7.2).bind _).map _ =
                        (sfDecIdxList names p7.2).bind _
                      rw [univDecIdxList_eq_sfDecIdxList]
                      cases sfDecIdxList names p7.2 with
                      | none => rfl
                      | some p8 =>
                        dsimp only [Option.bind]
                        change ((univDecU64 p8.2).bind _).map _ = (sfDecU64 p8.2).bind _
                        rw [univDecU64_eq_sfDecU64]
                        cases sfDecU64 p8.2 with
                        | none => rfl
                        | some p9 =>
                          dsimp only [Option.bind]
                          change ((univDecU8 p9.2).bind _).map _ = (sfDecU8 p9.2).map _
                          rw [univDecU8_eq_sfDecU8]
                          cases sfDecU8 p9.2 <;> rfl
              simp only [h2, Bool.false_eq_true, ↓reduceIte]
              by_cases h3 : p1.1 == 3
              · simp only [h3, ↓reduceIte]
                change ((univDecU32 p4.2).bind _).map _ = (sfDecU32 p4.2).bind _
                rw [univDecU32_eq_sfDecU32]
                cases sfDecU32 p4.2 with
                | none => rfl
                | some p5 =>
                  dsimp only [Option.bind]
                  change ((univDecU64 p5.2).bind _).map _ = (names[p5.1]?).bind _
                  rw [univDecU64_eq_sfDecU64]
                  cases names[p5.1]? with
                  | none =>
                    dsimp only [Option.bind]
                    cases sfDecU64 p5.2 with
                    | none => rfl
                    | some p6 =>
                      dsimp only [Option.bind]
                      change ((univDecU64 p6.2).bind _).map _ = none
                      rw [univDecU64_eq_sfDecU64]
                      cases sfDecU64 p6.2 with
                      | none => rfl
                      | some p7 =>
                        dsimp only [Option.bind]
                        change ((univDecU64 p7.2).bind _).map _ = none
                        rw [univDecU64_eq_sfDecU64]
                        cases sfDecU64 p7.2 with
                        | none => rfl
                        | some p8 =>
                          dsimp only [Option.bind]
                          change ((univDecU8 p8.2).bind _).map _ = none
                          rw [univDecU8_eq_sfDecU8]
                          cases sfDecU8 p8.2 <;> rfl
                  | some indNm =>
                    dsimp only [Option.bind]
                    cases sfDecU64 p5.2 with
                    | none => rfl
                    | some p6 =>
                      dsimp only [Option.bind]
                      change ((univDecU64 p6.2).bind _).map _ = (sfDecU64 p6.2).bind _
                      rw [univDecU64_eq_sfDecU64]
                      cases sfDecU64 p6.2 with
                      | none => rfl
                      | some p7 =>
                        dsimp only [Option.bind]
                        change ((univDecU64 p7.2).bind _).map _ = (sfDecU64 p7.2).bind _
                        rw [univDecU64_eq_sfDecU64]
                        cases sfDecU64 p7.2 with
                        | none => rfl
                        | some p8 =>
                          dsimp only [Option.bind]
                          change ((univDecU8 p8.2).bind _).map _ = (sfDecU8 p8.2).map _
                          rw [univDecU8_eq_sfDecU8]
                          cases sfDecU8 p8.2 <;> rfl
              simp only [h3, Bool.false_eq_true, ↓reduceIte]
              by_cases h5 : p1.1 == 5
              · simp only [h5, ↓reduceIte]
                change ((univDecU8 p4.2).bind _).map _ = (sfDecU8 p4.2).map _
                rw [univDecU8_eq_sfDecU8]
                cases sfDecU8 p4.2 with
                | none => rfl
                | some p5 =>
                  simp only [Option.bind, Option.map, univDecQuotKindClamp_eq_sfDecQuotKindClamp]
              · simp only [h5, Bool.false_eq_true, ↓reduceIte]; rfl

/-! ## 2. Concrete `LkLiveHeapInvCore` + `MultiHeapInv` State, RC Conservation, & `DecodeModel` -/

/-- Raw `C0MultiHeap` allocation map (`p ↦ some cap`) for caller-owned non-`LkObj` buffers
(`st_raw`, `names`, `levels`, `exprs`, `decls`, `pins`). -/
abbrev RawMap : Type := AllocMap

/-- Concrete decoder heap state `(H, raw)`: tracked live `LkObj` heap + tracked raw buffers. -/
abbrev DecodeSt : Type := LkHeapMap × RawMap

/-- Multiplicity of pointer `p` inside a child-pointer list `cs`. -/
@[expose] def countPtr (p : BitVec 64) : List (BitVec 64) → Nat
  | [] => 0
  | c :: cs => (if c = p then 1 else 0) + countPtr p cs

/-- Total internal child-edge references pointing to `p` from live objects listed in `addrs`. -/
@[expose] def internalRefsAux (H : LkHeapMap) (p : BitVec 64) : List (BitVec 64) → Nat
  | [] => 0
  | q :: qs =>
    (match H q with
     | some o => countPtr p o.pay.children
     | none => 0) + internalRefsAux H p qs

/-- Bag-sum of a list of object pointers (`[a₁, ..., aₖ] ↦ bagSingle a₁ + ... + bagSingle aₖ`). -/
@[expose] def bagOfPtrList : List (BitVec 64) → Bag
  | [] => bagEmpty
  | a :: as => bagAdd (bagSingle a) (bagOfPtrList as)

theorem countPtr_eq_bagOfPtrList (p : BitVec 64) :
    ∀ cs : List (BitVec 64), countPtr p cs = bagOfPtrList cs p
  | [] => rfl
  | c :: cs => by
    simp only [countPtr, bagOfPtrList, bagAdd, bagSingle, countPtr_eq_bagOfPtrList p cs]
    by_cases h : c = p
    · subst h; simp
    · simp [h, Ne.symm h]

theorem countPtr_zero_of_not_mem {p : BitVec 64} :
    ∀ {cs : List (BitVec 64)}, p ∉ cs → countPtr p cs = 0
  | [], _ => rfl
  | c :: cs, hm => by
    simp only [List.mem_cons, not_or] at hm
    simp only [countPtr, ite_eq_right (Ne.symm hm.1), Nat.zero_add,
      countPtr_zero_of_not_mem hm.2]

theorem mem_of_countPtr_pos {p : BitVec 64} :
    ∀ {cs : List (BitVec 64)}, 0 < countPtr p cs → p ∈ cs
  | [], h => by cases h
  | c :: cs, h => by
    simp only [countPtr] at h
    by_cases hc : c = p
    · subst hc; exact List.mem_cons_self
    · rw [ite_eq_right hc, Nat.zero_add] at h
      exact List.mem_cons_of_mem c (mem_of_countPtr_pos h)

theorem countPtr_pos_of_mem {p : BitVec 64} :
    ∀ {cs : List (BitVec 64)}, p ∈ cs → 0 < countPtr p cs
  | [], h => by cases h
  | c :: cs, h => by
    rcases List.mem_cons.mp h with rfl | hm
    · simp [countPtr]; omega
    · simp only [countPtr]; have := countPtr_pos_of_mem hm; omega

theorem internalRefsAux_congr {H1 H2 : LkHeapMap} {p : BitVec 64} :
    ∀ {addrs : List (BitVec 64)},
      (∀ q ∈ addrs, H1 q = H2 q) → internalRefsAux H1 p addrs = internalRefsAux H2 p addrs
  | [], _ => rfl
  | q :: qs, h => by
    simp only [internalRefsAux, h q List.mem_cons_self,
      internalRefsAux_congr (fun r hr => h r (List.mem_cons_of_mem q hr))]

theorem internalRefsAux_congr_children {H1 H2 : LkHeapMap} {p : BitVec 64} :
    ∀ {addrs : List (BitVec 64)},
      (∀ q ∈ addrs, (H1 q).map (fun o => o.pay.children) = (H2 q).map (fun o => o.pay.children)) →
      internalRefsAux H1 p addrs = internalRefsAux H2 p addrs
  | [], _ => rfl
  | q :: qs, h => by
    have hq := h q List.mem_cons_self
    have htl := internalRefsAux_congr_children (p := p)
      (fun r hr => h r (List.mem_cons_of_mem q hr))
    simp only [internalRefsAux, htl]
    cases h1 : H1 q <;> cases h2 : H2 q <;> simp [h1, h2] at hq ⊢
    rw [hq]

theorem internalRefsAux_split_mem {H : LkHeapMap} {p a : BitVec 64} {oa : LkHeapObj} :
    ∀ {addrs : List (BitVec 64)}, addrs.Nodup → a ∈ addrs → H a = some oa →
      internalRefsAux H p addrs = countPtr p oa.pay.children + internalRefsAux H p (addrs.erase a)
  | [], _, hmem, _ => by cases hmem
  | x :: xs, hnd, hmem, ha => by
    have ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
    by_cases hxa : x = a
    · subst hxa
      simp only [internalRefsAux, ha, List.erase_cons_head]
    · have hmem' : a ∈ xs := by
        rcases List.mem_cons.mp hmem with rfl | h
        · exact absurd rfl hxa
        · exact h
      have hbeq : (x == a) = false := beq_false_of_ne hxa
      simp only [List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte, internalRefsAux]
      rw [internalRefsAux_split_mem hxs_nd hmem' ha]
      omega

theorem internalRefsAux_zero_of_no_child {H : LkHeapMap} {p : BitVec 64} :
    ∀ {addrs : List (BitVec 64)},
      (∀ q ∈ addrs, ∀ o, H q = some o → p ∉ o.pay.children) →
      internalRefsAux H p addrs = 0
  | [], _ => rfl
  | q :: qs, h => by
    simp only [internalRefsAux,
      internalRefsAux_zero_of_no_child (fun r hr => h r (List.mem_cons_of_mem q hr)), Nat.add_zero]
    cases hq : H q with
    | none => rfl
    | some o => exact countPtr_zero_of_not_mem (h q List.mem_cons_self o hq)

theorem internalRefsAux_pos_of_child {H : LkHeapMap} {p q : BitVec 64} {o : LkHeapObj} :
    ∀ {addrs : List (BitVec 64)}, q ∈ addrs → H q = some o → p ∈ o.pay.children →
      0 < internalRefsAux H p addrs
  | [], hmem, _, _ => by cases hmem
  | x :: xs, hmem, hq, hch => by
    simp only [internalRefsAux]
    rcases List.mem_cons.mp hmem with rfl | hm'
    · rw [hq]; dsimp only; have := countPtr_pos_of_mem hch; omega
    · have := internalRefsAux_pos_of_child hm' hq hch; omega

/-- Pointer `p` is null, a tagged scalar, or mapped in tracked mutable heap `H`. -/
@[expose] def LkDecodeLiveAt (H : LkHeapMap) (p : BitVec 64) : Prop :=
  p = 0#64 ∨ isTaggedScalar p = true ∨ ∃ o, H p = some o

/-- Non-negative `mpz` limb-count & `mp_alloc` well-formedness on `H`. -/
@[expose] def LkDecodeMpzWf (H : LkHeapMap) : Prop :=
  ∀ p o mpAlloc mpSize mpD limbs lcap,
    H p = some o → o.pay = .mpz mpAlloc mpSize mpD limbs lcap →
    limbs.length < 2 ^ 31 ∧ mpAlloc.toNat < 2 ^ 31 ∧
    (mpD ≠ 0#64 → mpSize.toNat = limbs.length ∧ 0 < limbs.length)

/-- No live object in `H` contains a dangling child pointer outside `H` / scalars / null. -/
@[expose] def LkDecodeNoDangling (H : LkHeapMap) : Prop :=
  ∀ q o, H q = some o → ∀ c ∈ o.pay.children, LkDecodeLiveAt H c

/-- Exact ST RC conservation (or sticky-frozen `lkRcStuckSt`) over `H`, `addrs`, and `roots`. -/
@[expose] def LkDecodeRcCons (H : LkHeapMap) (addrs : List (BitVec 64)) (roots : Bag) : Prop :=
  ∀ p o, H p = some o →
    o.hdr.rc = lkRcStuckSt ∨
    (o.hdr.rc.toNat = roots p + internalRefsAux H p addrs ∧
     0 < o.hdr.rc.toNat ∧ o.hdr.rc.toNat < 2 ^ 31)

/-- `raw` allocation map is disjoint from `H`, `Q`, `delStack`, and all `mpzBuf?`s. -/
@[expose] def LkRawDisj (H Hq : LkHeapMap) (rm : LkRtMeta) (raw : RawMap) : Prop :=
  ∀ p c, raw p = some c →
    H p = none ∧ Hq p = none ∧
    (0 < rm.delCap → p ≠ rm.delStack) ∧
    (∀ q o lc, (H q = some o ∨ Hq q = some o) → o.pay.mpzBuf? = some (p, lc) → False)

/-- Generalized decoder heap-zone data (parameterized by pending `del_stack` queue `(Q, Hq)` and
popped node live map `popLive` so `lk_dec` worklist drop reuses the EXACT same structure!). -/
structure LkDecodeZoneData (rt : BitVec 64) (H Hq : LkHeapMap) (Q : List (BitVec 64))
    (raw : RawMap) (extraObjs : Nat) (popLive : AllocMap) where
  regs       : List RegionEntry
  live       : AllocMap
  rm         : LkRtMeta
  addrs      : List (BitVec 64)
  dsRest     : List (BitVec 64)
  dsCapBytes : Nat
  nd         : addrs.Nodup
  qnd        : Q.Nodup
  disjHQ     : ∀ p, H p = none ∨ Hq p = none
  domH       : ∀ p, (∃ o, H p = some o) ↔ p ∈ addrs
  domQ       : ∀ p, (∃ o, Hq p = some o) ↔ p ∈ Q
  delLen     : rm.delLen = Q.length
  delLe      : rm.delLen ≤ rm.delCap
  liveObjs   : rm.liveObjs = addrs.length + Q.length + extraObjs
  cap0       : rm.delCap = 0 → rm.delStack = 0#64 ∧ dsRest = [] ∧ dsCapBytes = 0
  capPos     : 0 < rm.delCap →
    rm.delStack ≠ 0#64 ∧ live rm.delStack = some dsCapBytes ∧
    rm.delCap * 8 ≤ dsCapBytes ∧ dsCapBytes ≤ 2 ^ 64 ∧ Q.length + dsRest.length = rm.delCap
  rawInLive  : ∀ p c, raw p = some c → live p = some c
  popInLive  : ∀ p c, popLive p = some c → live p = some c
  rawDisj    : LkRawDisj H Hq rm raw
  rawDisjPop : ∀ p c, raw p = some c → popLive p = none
  objWf      : ∀ p o, (H p = some o ∨ Hq p = some o) →
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧
    o.hdr.rc ≠ 0#32 ∧ live p = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
    LkObjCsSzWf o ∧
    (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
      mpD ≠ 0#64 ∧ mpD ≠ p ∧ live mpD = some lcap)
  mpzWf      : ∀ p o mpAlloc mpSize mpD limbs lcap,
    (H p = some o ∨ Hq p = some o) → o.pay = .mpz mpAlloc mpSize mpD limbs lcap →
    limbs.length < 2 ^ 31 ∧ mpAlloc.toNat < 2 ^ 31 ∧
    (mpD ≠ 0#64 → mpSize.toNat = limbs.length ∧ 0 < limbs.length)
  liveDom    : ∀ p, (∃ c, live p = some c) ↔
    (p ∈ addrs ∨ p ∈ Q ∨ (0 < rm.delCap ∧ p = rm.delStack) ∨
     (∃ c, raw p = some c) ∨ (∃ c, popLive p = some c) ∨
     ∃ q o lcap, (H q = some o ∨ Hq q = some o) ∧ o.pay.mpzBuf? = some (p, lcap))

/-- Spatial footprint of `LkDecodeZoneData`. -/
@[expose] def LkDecodeZoneData.mem {rt : BitVec 64} {H Hq : LkHeapMap} {Q : List (BitVec 64)}
    {raw : RawMap} {extraObjs : Nat} {popLive : AllocMap}
    (w : LkDecodeZoneData rt H Hq Q raw extraObjs popLive) : Mem 64 → Prop :=
  MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
  lkDelStackMem w.rm Q w.dsRest w.dsCapBytes ⋆
  lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem Hq Q

/-- Generalized decoder heap-zone spatial invariant (with `Q`, `Hq`, `raw`, `popLive`). -/
@[expose] def LkDecodeZoneCoreInv (rt : BitVec 64) (H Hq : LkHeapMap) (Q : List (BitVec 64))
    (raw : RawMap) (extraObjs : Nat) (popLive : AllocMap) : Mem 64 → Prop :=
  fun m => ∃ w : LkDecodeZoneData rt H Hq Q raw extraObjs popLive, w.mem m

/-- Concrete quiescent `DecodeModel.inv` over `(H, raw)` and root bag `roots`:
combines `LkDecodeZoneCoreInv` (`Q = []`, `Hq = empty`, `extraObjs = 0`, `popLive = empty`)
with root-liveness, no-dangling pointers, and exact ST RC conservation! -/
@[expose] def lkDecodeInv (rt : BitVec 64) (st : DecodeSt) (roots : Bag) : Mem 64 → Prop :=
  fun m =>
    ∃ w : LkDecodeZoneData rt st.1 LkHeapMap.empty [] st.2 0 AllocMap.empty,
      (∀ q, 0 < roots q → LkDecodeLiveAt st.1 q) ∧
      LkDecodeNoDangling st.1 ∧
      LkDecodeRcCons st.1 w.addrs roots ∧
      w.mem m

/-- Concrete raw-buffer liveness predicate (`DecodeModel.rawLive`). -/
@[expose] def lkDecodeRawLive (st : DecodeSt) (p : BitVec 64) (sz : Nat) (cap : Nat) : Prop :=
  st.2 p = some cap ∧ p ≠ 0#64 ∧ sz ≤ cap ∧ 16 ≤ cap ∧ p.toNat + cap < 2 ^ 64

/-- Concrete raw-buffer alignment slack (`DecodeModel.rawSlack`). -/
@[expose] def lkDecodeRawSlack (p : BitVec 64) (sz : Nat) (cap : Nat) : Mem 64 → Prop :=
  region (p + BitVec.ofNat 64 sz) (cap - sz)

/-- Concrete heap-realization denotation of all `25` `LkDecVal` constructors inside `st.1` (`H`). -/
@[expose] def lkDecodeDen (st : DecodeSt) (p : BitVec 64) : LkDecVal → Prop
  | .str bs => LiveStrIn st.1 p bs
  | .nat n => LiveNatIn st.1 p n
  | .name nm => LiveNameIn st.1 p nm
  | .level lv => LiveLevelIn st.1 p lv ∧ lv.DepthBounded
  | .lit l => LiveLitIn st.1 p l
  | .expr e => LiveExprIn st.1 p e
  | .hints h => h.Realizes st.1 LkPersistMap.empty p
  | .cval cv => cv.Realizes st.1 LkPersistMap.empty p
  | .axVal v => v.Realizes st.1 LkPersistMap.empty p
  | .defnVal v => v.Realizes st.1 LkPersistMap.empty p
  | .thmVal v => v.Realizes st.1 LkPersistMap.empty p
  | .ctorDecl c => c.Realizes st.1 LkPersistMap.empty p
  | .indType it => it.Realizes st.1 LkPersistMap.empty p
  | .decl d => LiveDeclIn st.1 p d
  | .nameList ns => LiveLpsIn st.1 p ns
  | .levelList ls =>
      LkListRealizes st.1 LkPersistMap.empty
        (fun u q => LiveLevelIn st.1 q u ∧ u.DepthBounded) ls p
  | .ctorList cs =>
      LkListRealizes st.1 LkPersistMap.empty (LkConstructor.Realizes st.1 LkPersistMap.empty) cs p
  | .indTypeList its =>
      LkListRealizes st.1 LkPersistMap.empty
        (LkInductiveType.Realizes st.1 LkPersistMap.empty) its p
  | .mdataNil => p = 1#64
  | .quotVal v => v.Realizes st.1 LkPersistMap.empty p
  | .inductValPartial _ _ _ _ _ => False
  | .inductVal v => v.Realizes st.1 LkPersistMap.empty p
  | .ctorValPartial _ _ _ _ _ => False
  | .ctorVal v => v.Realizes st.1 LkPersistMap.empty p
  | .cinfo ci => LiveCInfoIn st.1 p ci

/-- Linear (exclusive `o.hdr.rc = 1#32`) realization of a freshly allocated, un-finished
`LkInductiveVal` returned by `lk_induct_val_mk` prior to `lk_induct_val_finish`. -/
@[expose] def LkInductValPartialLive (H : LkHeapMap) (p : BitVec 64) (cv : LkConstantVal)
    (np nidx : Nat) (all ctors : List LkName) : Prop :=
  ∃ (o : LkHeapObj) (cvp npp nip ap ctp : BitVec 64),
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧ H p = some o ∧
    o.hdr.rc = 1#32 ∧ o.hdr.tag = 0#8 ∧ o.hdr.other = 6#8 ∧
    o.pay = .ctor [cvp, npp, nip, ap, ctp, 1#64] [0, 0, 0, 0, 0, 0, 0] ∧
    cv.Realizes H LkPersistMap.empty cvp ∧
    LiveNatIn H npp np ∧ LiveNatIn H nip nidx ∧
    LiveLpsIn H ap all ∧ LiveLpsIn H ctp ctors

/-- Linear (exclusive `o.hdr.rc = 1#32`) realization of a freshly allocated, un-finished
`LkConstructorVal` returned by `lk_ctor_val_mk` prior to `lk_ctor_val_set_unsafe`. -/
@[expose] def LkCtorValPartialLive (H : LkHeapMap) (p : BitVec 64) (cv : LkConstantVal)
    (ind : LkName) (cidx np nf : Nat) : Prop :=
  ∃ (o : LkHeapObj) (cvp indp cidxp npp nfp : BitVec 64),
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧ H p = some o ∧
    o.hdr.rc = 1#32 ∧ o.hdr.tag = 0#8 ∧ o.hdr.other = 5#8 ∧
    o.pay = .ctor [cvp, indp, cidxp, npp, nfp] [0] ∧
    cv.Realizes H LkPersistMap.empty cvp ∧ LiveNameIn H indp ind ∧
    LiveNatIn H cidxp cidx ∧ LiveNatIn H npp np ∧ LiveNatIn H nfp nf

theorem lkBox_ne_zero (n : BitVec 64) : lkBox n ≠ 0#64 := by
  intro h
  have hb := congrArg (fun x : BitVec 64 => x.getLsbD 0) h
  simp [lkBox] at hb

theorem lkBox_isTaggedScalar (n : BitVec 64) : isTaggedScalar (lkBox n) = true := by
  unfold isTaggedScalar lkBox
  have h1 : (((n <<< 1) ||| 1#64) &&& 1#64) = 1#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    cases i with
    | zero => simp
    | succ j =>
      have hj : (1#64 : BitVec 64).getLsbD (j + 1) = false := by simp [BitVec.getLsbD_one]
      simp [BitVec.getLsbD_and, hj]
  rw [h1]; rfl

theorem liveNatIn_ne_zero {H : LkHeapMap} {p : BitVec 64} {n : Nat}
    (h : LiveNatIn H p n) (hwf : ∀ q o, H q = some o → q ≠ 0#64) : p ≠ 0#64 := by
  rcases h with (⟨_, rfl⟩ | ⟨_, o, _, _, _, _, _, ho, _⟩) | ⟨_, hne, _⟩
  · exact lkBox_ne_zero _
  · exact hwf p o ho
  · exact hne

theorem liveNatIn_ne_zero_uncond {H : LkHeapMap} {p : BitVec 64} {n : Nat}
    (h : LiveNatIn H p n) :
    (∀ q o, H q = some o → q ≠ 0#64) → p ≠ 0#64 :=
  liveNatIn_ne_zero h

private theorem lkTwoZoneCtor_ne_zero {H : LkHeapMap} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8}
    (h : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) : p ≠ 0#64 := h.1

private theorem lkListRealizes_ne_zero {α : Type} {H : LkHeapMap}
    {R : α → BitVec 64 → Prop} {xs : List α} {p : BitVec 64}
    (h : LkListRealizes H LkPersistMap.empty R xs p) : p ≠ 0#64 := by
  cases xs with
  | nil => rw [h]; decide
  | cons _ _ => rcases h with ⟨_, _, hc, _⟩; exact hc.1

/-- Strong non-zero `LiveNatIn` lemma (note: for `mpz`, `LkNatDenotes` has `H p = some e`, so we
strengthen `lkDecodeDen` on `.nat` with `p ≠ 0#64` so `den_ne_zero` holds unconditionally over
arbitrary `st : DecodeSt` without requiring `inv`!). -/
@[expose] def lkDecodeDenNz (st : DecodeSt) (p : BitVec 64) (v : LkDecVal) : Prop :=
  p ≠ 0#64 ∧ lkDecodeDen st p v

theorem lkDecodeDenNz_ne_zero (st : DecodeSt) (p : BitVec 64) (v : LkDecVal)
    (h : lkDecodeDenNz st p v) : p ≠ 0#64 := h.1

theorem lkDecodeDenNz_bvar_lt (st : DecodeSt) (p : BitVec 64) (n : Nat)
    (h : lkDecodeDenNz st p (.expr (.bvar n))) : n < lkExprMaxBvr :=
  liveExprIn_bvarBounded h.2

theorem lkDecodeDenNz_level_depth (st : DecodeSt) (p : BitVec 64) (u : LkLevel)
    (h : lkDecodeDenNz st p (.level u)) : u.DepthBounded :=
  h.2.2

theorem lkDecodeDen_liveAt {st : DecodeSt} {p : BitVec 64} {v : LkDecVal}
    (h : lkDecodeDen st p v) : LkDecodeLiveAt st.1 p := by
  cases v with
  | str _ =>
    rcases h with ⟨_, _, _, ⟨o, _, _, _, ho, _⟩ | ⟨_, _, _, _, hp, _⟩⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp
  | nat _ =>
    rcases h with (⟨_, rfl⟩ | ⟨_, o, _, _, _, _, _, ho, _⟩) | ⟨_, _, _, _, hp, _⟩
    · exact Or.inr (Or.inl (lkBox_isTaggedScalar _))
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp
  | name nm =>
    cases nm with
    | anonymous => rw [h]; exact Or.inr (Or.inl (by decide))
    | str _ _ | num _ _ =>
      rcases h with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
      · exact Or.inr (Or.inr ⟨o, ho⟩)
      · cases hp
  | level lv =>
    cases lv with
    | zero => rw [h.1]; exact Or.inr (Or.inl (by decide))
    | succ _ | param _ | mvar _ =>
      rcases h.1 with ⟨_, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
      · exact Or.inr (Or.inr ⟨o, ho⟩)
      · cases hp
    | max _ _ | imax _ _ =>
      rcases h.1 with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
      · exact Or.inr (Or.inr ⟨o, ho⟩)
      · cases hp
  | lit l =>
    cases l with
    | natVal _ | strVal _ =>
      rcases h with ⟨_, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
      · exact Or.inr (Or.inr ⟨o, ho⟩)
      · cases hp
  | expr e =>
    cases e with
    | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
      rcases h with ⟨_, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
      · exact Or.inr (Or.inr ⟨o, ho⟩)
      · cases hp
    | const _ _ | app _ _ | mdata _ _ =>
      rcases h with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
      · exact Or.inr (Or.inr ⟨o, ho⟩)
      · cases hp
    | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
      rcases h with ⟨_, _, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
      · exact Or.inr (Or.inr ⟨o, ho⟩)
      · cases hp
    | letE _ _ _ _ _ =>
      rcases h with ⟨_, _, _, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
      · exact Or.inr (Or.inr ⟨o, ho⟩)
      · cases hp
  | hints rh =>
    cases rh with
    | opaqueHint | abbrevHint => rw [h]; exact Or.inr (Or.inl (by decide))
    | regularHint _ =>
      rcases h with ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩
      · exact Or.inr (Or.inr ⟨o, ho⟩)
      · cases hp
  | cval cv =>
    rcases cv with ⟨_, _, _⟩
    rcases h with ⟨_, _, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp
  | axVal av =>
    rcases av with ⟨_, _⟩
    rcases h with ⟨_, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp
  | defnVal dv =>
    rcases dv with ⟨_, _, _, _, _⟩
    rcases h with ⟨_, _, _, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp
  | thmVal tv =>
    rcases tv with ⟨_, _, _⟩
    rcases h with ⟨_, _, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp
  | ctorDecl cd =>
    rcases cd with ⟨_, _⟩
    rcases h with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp
  | indType it =>
    rcases it with ⟨_, _, _, _, _, _, _, _⟩
    rcases h with ⟨_, _, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp
  | decl d =>
    cases d with
    | quotDecl => rw [h]; exact Or.inr (Or.inl (by decide))
    | axDecl _ | defnDecl _ | thmDecl _ | opaqueDecl _ | mutualDefnDecl _ =>
      rcases h with ⟨_, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
      · exact Or.inr (Or.inr ⟨o, ho⟩)
      · cases hp
    | inductDecl _ _ _ _ =>
      rcases h with ⟨_, _, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
      · exact Or.inr (Or.inr ⟨o, ho⟩)
      · cases hp
  | nameList ns =>
    cases ns with
    | nil => rw [h]; exact Or.inr (Or.inl (by decide))
    | cons _ _ =>
      rcases h with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
      · exact Or.inr (Or.inr ⟨o, ho⟩)
      · cases hp
  | levelList ls =>
    cases ls with
    | nil => rw [h]; exact Or.inr (Or.inl (by decide))
    | cons _ _ =>
      rcases h with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
      · exact Or.inr (Or.inr ⟨o, ho⟩)
      · cases hp
  | ctorList cs =>
    cases cs with
    | nil => rw [h]; exact Or.inr (Or.inl (by decide))
    | cons _ _ =>
      rcases h with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
      · exact Or.inr (Or.inr ⟨o, ho⟩)
      · cases hp
  | indTypeList its =>
    cases its with
    | nil => rw [h]; exact Or.inr (Or.inl (by decide))
    | cons _ _ =>
      rcases h with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
      · exact Or.inr (Or.inr ⟨o, ho⟩)
      · cases hp
  | mdataNil => rw [h]; exact Or.inr (Or.inl (by decide))
  | quotVal qv =>
    rcases qv with ⟨_, _⟩
    rcases h with ⟨_, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp
  | inductValPartial _ _ _ _ _ => exact False.elim h
  | inductVal iv =>
    rcases iv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    rcases h with ⟨_, _, _, _, _, _, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp
  | ctorValPartial _ _ _ _ _ => exact False.elim h
  | ctorVal cv =>
    rcases cv with ⟨_, _, _, _, _, _⟩
    rcases h with ⟨_, _, _, _, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp
  | cinfo ci =>
    cases ci <;> (
      rcases h with ⟨_, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
      · exact Or.inr (Or.inr ⟨o, ho⟩)
      · cases hp)

/-- Footprint-scoped heap-preservation lemma for `lkDecodeDenNz` (`0` `rc` dependence!). -/
theorem lkDecodeDenNz_mono_on {S : BitVec 64 → Prop} {st st' : DecodeSt}
    (hm : LkHeapLeOn S st.1 st'.1) (hcl : HeapClosed st.1 S)
    {p : BitVec 64} (hS : S p) {v : LkDecVal}
    (hd : lkDecodeDenNz st p v) : lkDecodeDenNz st' p v := by
  refine ⟨hd.1, ?_⟩
  have h := hd.2
  have hm0 := hm.to_lkHeapMonoOn
  have ch : ∀ {q r : BitVec 64} {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8},
      S q → LkTwoZoneCtor st.1 LkPersistMap.empty q tag objs sc → r ∈ objs → S r :=
    fun hSq hc hr => hcl _ _ hSq (Or.inl ⟨_, _, _, hc, hr⟩)
  cases v with
  | str _ => exact liveStrIn_mono_on hm hS h
  | nat _ => exact liveNatIn_mono_on hm hS h
  | name _ => exact liveNameIn_mono_on hm hcl hS h
  | level _ => exact ⟨liveLevelIn_mono_on hm hcl hS h.1, h.2⟩
  | lit _ => exact liveLitIn_mono_on hm hcl hS h
  | expr _ => exact liveExprIn_mono_on hm hcl hS h
  | hints rh =>
    cases rh with
    | opaqueHint | abbrevHint => exact h
    | regularHint _ => exact lkTwoZoneCtor_monoOn hm0 hS h
  | cval _ => exact liveCValIn_mono_on hm hcl hS h
  | axVal av =>
    rcases av with ⟨_, _⟩; rcases h with ⟨cp, hc, hcv⟩
    exact ⟨cp, lkTwoZoneCtor_monoOn hm0 hS hc, liveCValIn_mono_on hm hcl (ch hS hc (by simp)) hcv⟩
  | defnVal dv =>
    rcases dv with ⟨_, _, _, _, _⟩; rcases h with ⟨cp, vp, hp, ap, hc, r1, r2, r3, r4⟩
    refine ⟨cp, vp, hp, ap, lkTwoZoneCtor_monoOn hm0 hS hc,
      liveCValIn_mono_on hm hcl (ch hS hc (by simp)) r1,
      liveExprIn_mono_on hm hcl (ch hS hc (by simp)) r2, ?_,
      liveLpsIn_mono_on hm hcl (ch hS hc (by simp)) r4⟩
    cases ‹LkReducibilityHints› with
    | opaqueHint | abbrevHint => exact r3
    | regularHint _ => exact lkTwoZoneCtor_monoOn hm0 (ch hS hc (by simp)) r3
  | thmVal tv =>
    rcases tv with ⟨_, _, _⟩; rcases h with ⟨cp, vp, ap, hc, r1, r2, r3⟩
    exact ⟨cp, vp, ap, lkTwoZoneCtor_monoOn hm0 hS hc,
      liveCValIn_mono_on hm hcl (ch hS hc (by simp)) r1,
      liveExprIn_mono_on hm hcl (ch hS hc (by simp)) r2,
      liveLpsIn_mono_on hm hcl (ch hS hc (by simp)) r3⟩
  | ctorDecl cd =>
    rcases cd with ⟨_, _⟩; rcases h with ⟨np, tp, hc, r1, r2⟩
    exact ⟨np, tp, lkTwoZoneCtor_monoOn hm0 hS hc,
      liveNameIn_mono_on hm hcl (ch hS hc (by simp)) r1,
      liveExprIn_mono_on hm hcl (ch hS hc (by simp)) r2⟩
  | indType it =>
    rcases it with ⟨_, _, _, _, _, _, _, _⟩; rcases h with ⟨np, tp, cp, hc, r1, r2, r3⟩
    refine ⟨np, tp, cp, lkTwoZoneCtor_monoOn hm0 hS hc,
      liveNameIn_mono_on hm hcl (ch hS hc (by simp)) r1,
      liveExprIn_mono_on hm hcl (ch hS hc (by simp)) r2,
      lkListRealizes_monoOn hm0 hcl (fun cd q hSq hcd => ?_) (ch hS hc (by simp)) r3⟩
    rcases cd with ⟨_, _⟩; rcases hcd with ⟨cnp, ctp, hcc, hr1, hr2⟩
    exact ⟨cnp, ctp, lkTwoZoneCtor_monoOn hm0 hSq hcc,
      liveNameIn_mono_on hm hcl (ch hSq hcc (by simp)) hr1,
      liveExprIn_mono_on hm hcl (ch hSq hcc (by simp)) hr2⟩
  | decl _ => exact liveDeclIn_mono_on hm hcl hS h
  | nameList _ => exact liveLpsIn_mono_on hm hcl hS h
  | levelList _ =>
    exact lkListRealizes_monoOn hm0 hcl
      (fun _ _ hSq hl => ⟨liveLevelIn_mono_on hm hcl hSq hl.1, hl.2⟩) hS h
  | ctorList _ =>
    exact lkListRealizes_monoOn hm0 hcl (fun cd q hSq hcd => by
      rcases cd with ⟨_, _⟩; rcases hcd with ⟨cnp, ctp, hcc, hr1, hr2⟩
      exact ⟨cnp, ctp, lkTwoZoneCtor_monoOn hm0 hSq hcc,
        liveNameIn_mono_on hm hcl (ch hSq hcc (by simp)) hr1,
        liveExprIn_mono_on hm hcl (ch hSq hcc (by simp)) hr2⟩) hS h
  | indTypeList _ =>
    exact lkListRealizes_monoOn hm0 hcl (fun it q hSq hit => by
      rcases it with ⟨_, _, _, _, _, _, _, _⟩; rcases hit with ⟨np, tp, cp, hc, r1, r2, r3⟩
      refine ⟨np, tp, cp, lkTwoZoneCtor_monoOn hm0 hSq hc,
        liveNameIn_mono_on hm hcl (ch hSq hc (by simp)) r1,
        liveExprIn_mono_on hm hcl (ch hSq hc (by simp)) r2,
        lkListRealizes_monoOn hm0 hcl (fun cd r hSr hcd => ?_) (ch hSq hc (by simp)) r3⟩
      rcases cd with ⟨_, _⟩; rcases hcd with ⟨cnp, ctp, hcc, hr1, hr2⟩
      exact ⟨cnp, ctp, lkTwoZoneCtor_monoOn hm0 hSr hcc,
        liveNameIn_mono_on hm hcl (ch hSr hcc (by simp)) hr1,
        liveExprIn_mono_on hm hcl (ch hSr hcc (by simp)) hr2⟩) hS h
  | mdataNil => exact h
  | quotVal qv =>
    rcases qv with ⟨_, _⟩; rcases h with ⟨cp, hc, hcv⟩
    exact ⟨cp, lkTwoZoneCtor_monoOn hm0 hS hc, liveCValIn_mono_on hm hcl (ch hS hc (by simp)) hcv⟩
  | inductValPartial _ _ _ _ _ => exact False.elim h
  | inductVal iv =>
    rcases iv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    rcases h with ⟨rfl, cp, npp, nip, ap, ctp, nnp, hc, r1, r2, r3, r4, r5, r6⟩
    exact ⟨rfl, cp, npp, nip, ap, ctp, nnp, lkTwoZoneCtor_monoOn hm0 hS hc,
      liveCValIn_mono_on hm hcl (ch hS hc (by simp)) r1,
      liveNatIn_mono_on hm (ch hS hc (by simp)) r2,
      liveNatIn_mono_on hm (ch hS hc (by simp)) r3,
      liveLpsIn_mono_on hm hcl (ch hS hc (by simp)) r4,
      liveLpsIn_mono_on hm hcl (ch hS hc (by simp)) r5,
      liveNatIn_mono_on hm (ch hS hc (by simp)) r6⟩
  | ctorValPartial _ _ _ _ _ => exact False.elim h
  | ctorVal cv =>
    rcases cv with ⟨_, _, _, _, _, _⟩
    rcases h with ⟨cp, ip, cip, npp, nfp, hc, r1, r2, r3, r4, r5⟩
    exact ⟨cp, ip, cip, npp, nfp, lkTwoZoneCtor_monoOn hm0 hS hc,
      liveCValIn_mono_on hm hcl (ch hS hc (by simp)) r1,
      liveNameIn_mono_on hm hcl (ch hS hc (by simp)) r2,
      liveNatIn_mono_on hm (ch hS hc (by simp)) r3,
      liveNatIn_mono_on hm (ch hS hc (by simp)) r4,
      liveNatIn_mono_on hm (ch hS hc (by simp)) r5⟩
  | cinfo _ => exact liveCInfoIn_mono_on hm hcl hS h

private theorem scalarVal_props {p : BitVec 64} {v : LkDecVal} (hs : LkDecScalarVal p v) :
    p ≠ 0#64 ∧ isTaggedScalar p = true ∧ ∀ st, lkDecodeDenNz st p v := by
  cases hs with
  | natZero =>
    exact ⟨by decide, by decide, fun _ => ⟨by decide, Or.inl (Or.inl ⟨by decide, by decide⟩)⟩⟩
  | nameAnon => exact ⟨by decide, by decide, fun _ => ⟨by decide, rfl⟩⟩
  | levelZero =>
    exact ⟨by decide, by decide, fun _ =>
      ⟨by decide, rfl, by unfold LkLevel.DepthBounded LkLevel.structDepth lkLevelMaxDepth; decide⟩⟩
  | nameListNil | levelListNil | ctorListNil | indTypeListNil | mdataNil
  | rhOpaque | rhAbbrev | declQuot =>
    exact ⟨by decide, by decide, fun _ => ⟨by decide, rfl⟩⟩

theorem lkDecode_scalar_intro (rt : BitVec 64) (st : DecodeSt) (roots : Bag) (p : BitVec 64)
    (v : LkDecVal) (R : Mem 64 → Prop) (m : Mem 64) (hs : LkDecScalarVal p v)
    (hm : (lkDecodeInv rt st roots ⋆ R) m) :
    ∃ st' : DecodeSt,
      ((∀ q w, 0 < roots q → lkDecodeDenNz st q w → lkDecodeDenNz st' q w) ∧
       (∀ ptr sz tok, lkDecodeRawLive st ptr sz tok → lkDecodeRawLive st' ptr sz tok)) ∧
      lkDecodeDenNz st' p v ∧ (lkDecodeInv rt st' (bagAdd (bagSingle p) roots) ⋆ R) m := by
  obtain ⟨_, hsc, hden⟩ := scalarVal_props hs
  refine ⟨st, ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩, hden st, ?_⟩
  refine sep_mono (fun m1 ⟨w, hrl, hnd, hrc, hmem⟩ => ?_) hm
  refine ⟨w, fun q hq => ?_, hnd, fun q o ho => ?_, hmem⟩
  · dsimp only [bagAdd, bagSingle] at hq
    by_cases hqp : q = p
    · subst hqp; exact Or.inr (Or.inl hsc)
    · rw [ite_eq_right hqp, Nat.zero_add] at hq; exact hrl q hq
  · have hns := (w.objWf q o (Or.inl ho)).2.1
    have hne : q ≠ p := fun heq => by rw [heq, hsc] at hns; cases hns
    have hb : bagAdd (bagSingle p) roots q = roots q := by
      simp only [bagAdd, bagSingle, ite_eq_right hne, Nat.zero_add]
    rw [hb]; exact hrc q o ho

/-- **Concrete `DecodeModel` (`lkDecodeModel`)** backed by `UnivHeapDen.LkLiveHeapInvCore` +
`MultiHeapInv` with ST RC conservation, `LkObjCsSzWf`, `LkDecodeMpzWf`, and `RawMap`! -/
@[expose] def lkDecodeModel : DecodeModel where
  St := DecodeSt
  RawTok := Nat
  inv := lkDecodeInv
  rawLive := lkDecodeRawLive
  rawSlack := lkDecodeRawSlack
  den := lkDecodeDenNz
  den_ne_zero := lkDecodeDenNz_ne_zero
  den_bvar_lt := lkDecodeDenNz_bvar_lt
  den_level_depth := lkDecodeDenNz_level_depth
  scalar_intro := lkDecode_scalar_intro

/-- Direct spatial projection from `lkDecodeInv rt (H, raw) roots` to
`UnivHeapDen.LkLiveHeapInvCore rt H` (framing `delStack` cleanly into `Fds`). -/
theorem lkDecodeInv_to_liveHeapInvCore {rt : BitVec 64} {st : DecodeSt} {roots : Bag}
    {m : Mem 64} (h : lkDecodeInv rt st roots m) :
    ∃ Fds : Mem 64 → Prop, (LkLiveHeapInvCore rt st.1 ⋆ Fds) m := by
  rcases h with ⟨w, _, _, _, hmem⟩
  dsimp only [LkDecodeZoneData.mem] at hmem
  have hm1 : ((MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
      lkHeapObjsMem st.1 w.addrs) ⋆
      (lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [])) m := by
    framecalc using hmem
  refine ⟨lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [],
    sep_mono (fun _ hc => ⟨w.regs, w.live, w.rm, w.addrs, w.nd, w.domH,
      fun p o ho => w.objWf p o (Or.inl ho), hc⟩) hm1⟩

end

/-! ## 3. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 univDecU8_eq_sfDecU8
#assert_std3 univDecU32_eq_sfDecU32
#assert_std3 univDecU64_eq_sfDecU64
#assert_std3 univDecBytesExact_eq_sfDecBytesExact
#assert_std3 univDecString_eq_sfDecString
#assert_std3 univDecIdxListAux_eq_sfDecIdxListAux
#assert_std3 univDecIdxList_eq_sfDecIdxList
#assert_std3 univDecBinderInfo_eq_sfDecBinderInfo
#assert_std3 univDecSafetyClamp_eq_sfDecSafetyClamp
#assert_std3 univDecQuotKindClamp_eq_sfDecQuotKindClamp
#assert_std3 univDecLimbsAux_eq_sfDecLimbsAux
#assert_std3 univLimbsToNat_eq_sfLimbsToNat
#assert_std3 univDecNamesAux_eq_sfDecodeNamesPure
#assert_std3 univDecLevelsAux_eq_sfDecodeLevelsPure
#assert_std3 univDecExprOne_eq_sfDecodeExprPure
#assert_std3 univDecExprsAux_eq_sfDecodeExprsPure
#assert_std3 univDecHints_eq_sfDecHints
#assert_std3 univDecCval_eq_sfDecCVal
#assert_std3 univDecCtorsAux_eq_sfDecCtorsPure
#assert_std3 univDecIndType_eq_sfDecIndType
#assert_std3 univDecIndTypesAux_eq_sfDecIndTypesPure
#assert_std3 univDecDeclOne_eq_sfDecodeDeclPure
#assert_std3 univDecDeclsAux_eq_sfDecodeDeclsPure
#assert_std3 univDecodeFilePure_eq_sfDecodeFilePure
#assert_std3 univDecPinOne_eq_sfDecodeCInfoPure
#assert_std3 RawMap
#assert_std3 DecodeSt
#assert_std3 countPtr
#assert_std3 internalRefsAux
#assert_std3 bagOfPtrList
#assert_std3 countPtr_eq_bagOfPtrList
#assert_std3 countPtr_zero_of_not_mem
#assert_std3 mem_of_countPtr_pos
#assert_std3 countPtr_pos_of_mem
#assert_std3 internalRefsAux_congr
#assert_std3 internalRefsAux_congr_children
#assert_std3 internalRefsAux_split_mem
#assert_std3 internalRefsAux_zero_of_no_child
#assert_std3 internalRefsAux_pos_of_child
#assert_std3 LkDecodeLiveAt
#assert_std3 LkDecodeMpzWf
#assert_std3 LkDecodeNoDangling
#assert_std3 LkDecodeRcCons
#assert_std3 LkRawDisj
#assert_std3 LkDecodeZoneData
#assert_std3 LkDecodeZoneData.mem
#assert_std3 LkDecodeZoneCoreInv
#assert_std3 lkDecodeInv
#assert_std3 lkDecodeRawLive
#assert_std3 lkDecodeRawSlack
#assert_std3 lkDecodeDen
#assert_std3 LkInductValPartialLive
#assert_std3 LkCtorValPartialLive
#assert_std3 lkBox_ne_zero
#assert_std3 lkBox_isTaggedScalar
#assert_std3 liveNatIn_ne_zero
#assert_std3 liveNatIn_ne_zero_uncond
#assert_std3 lkDecodeDenNz
#assert_std3 lkDecodeDenNz_ne_zero
#assert_std3 lkDecodeDenNz_bvar_lt
#assert_std3 lkDecodeDenNz_level_depth
#assert_std3 lkDecodeDen_liveAt
#assert_std3 lkDecodeDenNz_mono_on
#assert_std3 lkDecode_scalar_intro
#assert_std3 lkDecodeModel
#assert_std3 lkDecodeInv_to_liveHeapInvCore

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpBase
