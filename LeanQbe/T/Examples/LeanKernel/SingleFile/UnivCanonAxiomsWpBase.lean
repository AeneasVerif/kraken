/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.WpDecode
public import LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Canonical `<= std3` Axiom Predicates, `Std3DeclPolicy` & Two-Zone Memory Bridge
(`SingleFile/UnivCanonAxiomsWpBase`)

100% architecture-free (`0` ISA imports, `set_option framecalc.check true`, `<= std3`,
`#assert_std3`, `0` `sorry`, `0` `maxHeartbeats`) foundation for `SingleFile/UnivCanonAxiomsWp`:

1. **Pure Canonical `std3` Predicates & `TrExprS` → `Std3DeclPolicy` Bridge:**
   Exact AST predicates for Lean `4.38.0` `propext`, `Quot.sound`, and `Classical.choice` on both
   `Ro*` and `Lk*` values (`LkAxiomIsCanonStd3`), proving
   `lkAxiomIsCanonStd3_implies_std3DeclPolicy` into `Spec/VDecl.lean`
   (`vPropextType`, `vQuotSoundType`, `vClassicalChoiceType`).
2. **Concrete C0 Two-Zone Layout Bridge (`Runtime/Spec` & `Core/Spec` → `Accel/Hook/Spec`):**
   Bridges `LkTwoZoneInv rt H P` + `LkName`/`LkLevel`/`LkExpr`/`LkConstantVal`/`LkAxiomVal`/
   `LkConstInfo.Realizes` directly to `RoName`/`RoLevel`/`RoExpr`/`RoConstInfo`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCanonAxiomsWpBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Spec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGateSpec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.Decode
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
open LeanQbe.T.Examples.LeanKernel.SingleFile.WpDecode
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivCanonAxiomsWpBase leaked arch imports: {arch.toList}"

public section

/-! ## 1. Pure Canonical `std3` Axiom Predicates -/

/-- Exact 63-bit de Bruijn index decoded from `((idx << 1) | 1) >> 1`. -/
@[expose] def roBvarIdx (idx : BitVec 64) : Nat := (((idx <<< 1#64) ||| 1#64) >>> 1#64).toNat

@[expose] def roNameIsStr1Pure (nm : RoNameVal) (sz w0 w1 : BitVec 64) : Bool :=
  match nm with
  | .str .anon s _ =>
    decide (1 ≤ sz.toNat ∧ sz.toNat ≤ 16) && (s == packedBytes sz.toNat w0 w1)
  | _ => false

@[expose] def roNameIsStr2Pure (nm : RoNameVal) (pSz pW0 pW1 sSz sW0 : BitVec 64) : Bool :=
  match nm with
  | .str (.str .anon p _) s _ =>
    decide (1 ≤ pSz.toNat ∧ pSz.toNat ≤ 16) && (p == packedBytes pSz.toNat pW0 pW1) &&
    decide (1 ≤ sSz.toNat ∧ sSz.toNat ≤ 16) && (s == packedBytes sSz.toNat sW0 0#64)
  | _ => false

@[expose] def roLvlIsOnePure : RoLevelVal → Bool
  | .succ .zero => true
  | _ => false

@[expose] def roLvlIsParamPure (lv : RoLevelVal) (uNm : RoNameVal) : Bool := lv == .param uNm

@[expose] def roLvlIsMaxOneParamPure (lv : RoLevelVal) (uNm : RoNameVal) : Bool :=
  lv == .max (.succ .zero) (.param uNm)

@[expose] def roExprIsBvarPure (e : RoExprVal) (idx : Nat) : Bool :=
  match e with | .bvar _ n => n == idx | _ => false

@[expose] def roExprIsSortZeroPure : RoExprVal → Bool
  | .sort _ .zero => true
  | _ => false

@[expose] def roExprIsSortParamPure (e : RoExprVal) (uNm : RoNameVal) : Bool :=
  match e with | .sort _ lv => roLvlIsParamPure lv uNm | _ => false

@[expose] def roExprIsConst0Pure (e : RoExprVal) (sz w0 : BitVec 64) : Bool :=
  match e with | .const _ nm [] => roNameIsStr1Pure nm sz w0 0#64 | _ => false

@[expose] def roExprIsConst1LvlPure (e : RoExprVal) (sz w0 : BitVec 64)
    (lvlKind : BitVec 32) (uOpt : Option RoNameVal) : Bool :=
  match e with
  | .const _ nm [lv] =>
    if roNameIsStr1Pure nm sz w0 0#64 then
      if lvlKind == 0#32 then roLvlIsOnePure lv
      else if lvlKind == 1#32 then
        match uOpt with | some uNm => roLvlIsParamPure lv uNm | none => false
      else if lvlKind == 2#32 then
        match uOpt with | some uNm => roLvlIsMaxOneParamPure lv uNm | none => false
      else false
    else false
  | _ => false

@[expose] def roExprIsQuotMkAppPure (e : RoExprVal) (uNm : RoNameVal) (aIdx : Nat) : Bool :=
  match e with
  | .app _ f1 a1 =>
    if !roExprIsBvarPure a1 aIdx then false else
    match f1 with
    | .app _ f2 a2 =>
      if !roExprIsBvarPure a2 3 then false else
      match f2 with
      | .app _ hd a3 =>
        if !roExprIsBvarPure a3 4 then false else
        match hd with
        | .const _ nm [lv] =>
          roNameIsStr2Pure nm 5#64 0x00000000746F7551#64 0#64 3#64 0x0000000000006B6D#64 &&
          roLvlIsParamPure lv uNm
        | _ => false
      | _ => false
    | _ => false
  | _ => false

@[expose] def roCheckPropextTypePure (ty : RoExprVal) : Bool :=
  match ty with
  | .forallE _ _ _ d0 b1 =>
    if !roExprIsSortZeroPure d0 then false else
    match b1 with
    | .forallE _ _ _ d1 b2 =>
      if !roExprIsSortZeroPure d1 then false else
      match b2 with
      | .forallE _ _ _ dIff ret =>
        match dIff with
        | .app _ iff1 ia0 =>
          if !roExprIsBvarPure ia0 0 then false else
          match iff1 with
          | .app _ iff0 ia1 =>
            if !roExprIsBvarPure ia1 1 then false else
            if !roExprIsConst0Pure iff0 4#64 0x0000000000666649#64 then false else
            match ret with
            | .app _ eq2 r1 =>
              if !roExprIsBvarPure r1 1 then false else
              match eq2 with
              | .app _ eq1 r2 =>
                if !roExprIsBvarPure r2 2 then false else
                match eq1 with
                | .app _ eq0 r0 =>
                  if !roExprIsSortZeroPure r0 then false else
                  roExprIsConst1LvlPure eq0 3#64 0x0000000000007145#64 0#32 none
                | _ => false
              | _ => false
            | _ => false
          | _ => false
        | _ => false
      | _ => false
    | _ => false
  | _ => false

@[expose] def roCheckChoiceTypePure (ty : RoExprVal) (uNm : RoNameVal) : Bool :=
  match ty with
  | .forallE _ _ _ d0 b1 =>
    if !roExprIsSortParamPure d0 uNm then false else
    match b1 with
    | .forallE _ _ _ dNe ret =>
      if !roExprIsBvarPure ret 1 then false else
      match dNe with
      | .app _ ne0 a0 =>
        if !roExprIsBvarPure a0 0 then false else
        roExprIsConst1LvlPure ne0 9#64 0x7974706D656E6F4E#64 1#32 (some uNm)
      | _ => false
    | _ => false
  | _ => false

@[expose] def roCheckQuotSoundRetPure (ret : RoExprVal) (uNm : RoNameVal) : Bool :=
  match ret with
  | .app _ eq2 mkB =>
    if !roExprIsQuotMkAppPure mkB uNm 1 then false else
    match eq2 with
    | .app _ eq1 mkA =>
      if !roExprIsQuotMkAppPure mkA uNm 2 then false else
      match eq1 with
      | .app _ eq0 qt =>
        match qt with
        | .app _ qt1 qa3 =>
          if !roExprIsBvarPure qa3 3 then false else
          match qt1 with
          | .app _ qt0 qa4 =>
            if !roExprIsBvarPure qa4 4 then false else
            if !roExprIsConst1LvlPure qt0 5#64 0x00000000746F7551#64 1#32 (some uNm) then false else
            roExprIsConst1LvlPure eq0 3#64 0x0000000000007145#64 2#32 (some uNm)
          | _ => false
        | _ => false
      | _ => false
    | _ => false
  | _ => false

@[expose] def roCheckQuotSoundTypePure (ty : RoExprVal) (uNm : RoNameVal) : Bool :=
  match ty with
  | .forallE _ _ _ d0 b1 =>
    if !roExprIsSortParamPure d0 uNm then false else
    match b1 with
    | .forallE _ _ _ r1 b2 =>
      match r1 with
      | .forallE _ _ _ r1d r2 =>
        if !roExprIsBvarPure r1d 0 then false else
        match r2 with
        | .forallE _ _ _ r2d r2s =>
          if !roExprIsBvarPure r2d 1 then false else
          if !roExprIsSortZeroPure r2s then false else
          match b2 with
          | .forallE _ _ _ d2 b3 =>
            if !roExprIsBvarPure d2 1 then false else
            match b3 with
            | .forallE _ _ _ d3 b4 =>
              if !roExprIsBvarPure d3 2 then false else
              match b4 with
              | .forallE _ _ _ hTy ret =>
                match hTy with
                | .app _ h1 ha0 =>
                  if !roExprIsBvarPure ha0 0 then false else
                  match h1 with
                  | .app _ h0 ha1 =>
                    if !roExprIsBvarPure ha1 1 then false else
                    if !roExprIsBvarPure h0 2 then false else
                    roCheckQuotSoundRetPure ret uNm
                  | _ => false
                | _ => false
              | _ => false
            | _ => false
          | _ => false
        | _ => false
      | _ => false
    | _ => false
  | _ => false

@[expose] def roConstInfoIsCanonStd3Axiom : RoConstInfoVal → Bool
  | .axInfo cv 0#8 =>
    if roNameIsStr1Pure cv.name 8#64 0x00747865706F7270#64 0#64 then
      cv.levelParams.isEmpty && roCheckPropextTypePure cv.type
    else
      match cv.levelParams with
      | [uNm] =>
        if uNm == .anon then false
        else if roNameIsStr2Pure cv.name 5#64 0x00000000746F7551#64 0#64
                  6#64 0x000000646E756F73#64 then
          roCheckQuotSoundTypePure cv.type uNm
        else if roNameIsStr2Pure cv.name 10#64 0x6163697373616C43#64 0x000000000000006C#64
                  7#64 0x00006563696F6863#64 then
          roCheckChoiceTypePure cv.type uNm
        else false
      | _ => false
  | _ => false

/-- Exact `LkExpr` shape of canonical `propext`. -/
@[expose] def LkExprIsPropextType (ty : LkExpr) : Prop :=
  ∃ (n0 n1 n2 : LkName) (bi0 bi1 bi2 : LkBinderInfo),
    ty = .forallE n0 (.sort .zero) (.forallE n1 (.sort .zero) (.forallE n2
      (.app (.app (.const (lkStrName1 "Iff") []) (.bvar 1)) (.bvar 0))
      (.app (.app (.app (.const (lkStrName1 "Eq") [.succ .zero]) (.sort .zero))
        (.bvar 2)) (.bvar 1)) bi2) bi1) bi0

/-- Exact `LkExpr` shape of canonical `Classical.choice` parameterized by level param `u`. -/
@[expose] def LkExprIsChoiceType (u : LkName) (ty : LkExpr) : Prop :=
  ∃ (n0 n1 : LkName) (bi0 bi1 : LkBinderInfo),
    ty = .forallE n0 (.sort (.param u))
      (.forallE n1 (.app (.const (lkStrName1 "Nonempty") [.param u]) (.bvar 0)) (.bvar 1) bi1) bi0

/-- Exact `LkExpr` shape of canonical `Quot.sound` parameterized by level param `u`. -/
@[expose] def LkExprIsQuotSoundType (u : LkName) (ty : LkExpr) : Prop :=
  ∃ (n0 n1 nr0 nr1 n2 n3 n4 : LkName) (bi0 bi1 bir0 bir1 bi2 bi3 bi4 : LkBinderInfo),
    let relTy := LkExpr.forallE nr0 (.bvar 0) (.forallE nr1 (.bvar 1) (.sort .zero) bir1) bir0
    let qt := LkExpr.app (.app (.const (lkStrName1 "Quot") [.param u]) (.bvar 4)) (.bvar 3)
    let mkA :=
      LkExpr.app (.app (.app (.const (lkStrName2 "Quot" "mk") [.param u]) (.bvar 4)) (.bvar 3))
        (.bvar 2)
    let mkB :=
      LkExpr.app (.app (.app (.const (lkStrName2 "Quot" "mk") [.param u]) (.bvar 4)) (.bvar 3))
        (.bvar 1)
    ty = .forallE n0 (.sort (.param u)) (.forallE n1 relTy (.forallE n2 (.bvar 1)
      (.forallE n3 (.bvar 2) (.forallE n4 (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0))
        (.app (.app (.app (.const (lkStrName1 "Eq") [.max (.succ .zero) (.param u)]) qt) mkA) mkB)
        bi4) bi3) bi2) bi1) bi0

/-- Kernel-level canonical `<= std3` axiom predicate on `LkAxiomVal`. -/
@[expose] def LkAxiomIsCanonStd3 (av : LkAxiomVal) : Prop :=
  av.isUnsafe = false ∧
  ((av.toConstantVal.name = lkStrName1 "propext" ∧ av.toConstantVal.levelParams = [] ∧
    LkExprIsPropextType av.toConstantVal.type) ∨
   (∃ u : LkName, u ≠ .anonymous ∧ av.toConstantVal.name = lkStrName2 "Quot" "sound" ∧
    av.toConstantVal.levelParams = [u] ∧ LkExprIsQuotSoundType u av.toConstantVal.type) ∨
   (∃ u : LkName, u ≠ .anonymous ∧ av.toConstantVal.name = lkStrName2 "Classical" "choice" ∧
    av.toConstantVal.levelParams = [u] ∧ LkExprIsChoiceType u av.toConstantVal.type))

/-! ## 2. `Lk* → Ro*` Translation & Semantic Bridge (`LkAxiomIsCanonStd3 → Std3DeclPolicy`) -/

@[expose] def lkNameToRo : LkName → RoNameVal
  | .anonymous => .anon
  | .str pre s => .str (lkNameToRo pre) (s ++ [0]) (LkName.str pre s).hash
  | .num pre n => .num (lkNameToRo pre) n (LkName.num pre n).hash

@[expose] def lkLevelToRo : LkLevel → RoLevelVal
  | .zero => .zero
  | .succ u => .succ (lkLevelToRo u)
  | .max u v => .max (lkLevelToRo u) (lkLevelToRo v)
  | .imax u v => .imax (lkLevelToRo u) (lkLevelToRo v)
  | .param n => .param (lkNameToRo n)
  | .mvar n => .mvar (lkNameToRo n)

@[expose] def lkLitToRo : LkLiteral → RoLitVal
  | .natVal n => .natVal n
  | .strVal s => .strVal (s ++ [0])

@[expose] def lkExprToRo : LkExpr → RoExprVal
  | .bvar i => .bvar (LkExpr.bvar i).data i
  | .fvar id => .fvar (LkExpr.fvar id).data (lkNameToRo id)
  | .mvar id => .mvar (LkExpr.mvar id).data (lkNameToRo id)
  | .sort u => .sort (LkExpr.sort u).data (lkLevelToRo u)
  | .const nm us => .const (LkExpr.const nm us).data (lkNameToRo nm) (us.map lkLevelToRo)
  | .app f a => .app (LkExpr.app f a).data (lkExprToRo f) (lkExprToRo a)
  | .lam nm ty bd bi =>
    .lam (LkExpr.lam nm ty bd bi).data bi.toU8 (lkNameToRo nm) (lkExprToRo ty) (lkExprToRo bd)
  | .forallE nm ty bd bi =>
    .forallE (LkExpr.forallE nm ty bd bi).data bi.toU8
      (lkNameToRo nm) (lkExprToRo ty) (lkExprToRo bd)
  | .letE nm ty val bd nd =>
    .letE (LkExpr.letE nm ty val bd nd).data (if nd then 1#8 else 0#8)
      (lkNameToRo nm) (lkExprToRo ty) (lkExprToRo val) (lkExprToRo bd)
  | .lit l => .lit (LkExpr.lit l).data (lkLitToRo l)
  | .mdata md inner => .mdata (LkExpr.mdata md inner).data (lkExprToRo inner)
  | .proj tnm idx st =>
    .proj (LkExpr.proj tnm idx st).data (lkNameToRo tnm) idx (lkExprToRo st)

@[expose] def lkConstValToRo (cv : LkConstantVal) : RoConstVal :=
  ⟨lkNameToRo cv.name, cv.levelParams.map lkNameToRo, lkExprToRo cv.type⟩

theorem lkNameToRo_inj {a b : LkName} (h : lkNameToRo a = lkNameToRo b) : a = b := by
  induction a generalizing b with
  | anonymous => cases b <;> simp [lkNameToRo] at h; rfl
  | str p1 s1 ih =>
    cases b with
    | str p2 s2 =>
      simp only [lkNameToRo, RoNameVal.str.injEq] at h
      rw [ih h.1, List.append_cancel_right h.2.1]
    | _ => simp [lkNameToRo] at h
  | num p1 n1 ih =>
    cases b with
    | num p2 n2 => simp only [lkNameToRo, RoNameVal.num.injEq] at h; rw [ih h.1, h.2.1]
    | _ => simp [lkNameToRo] at h

theorem lkNameToRo_eq_anon_iff (nm : LkName) : lkNameToRo nm = .anon ↔ nm = .anonymous := by
  cases nm <;> simp [lkNameToRo]

private theorem pb_propext :
    packedBytes (8#64 : BitVec 64).toNat 0x00747865706F7270#64 0#64 =
      "propext".toUTF8.toList ++ [0] := by rw [byteArray_toList_eq_data_toList]; decide
private theorem pb_quot :
    packedBytes (5#64 : BitVec 64).toNat 0x00000000746F7551#64 0#64 =
      "Quot".toUTF8.toList ++ [0] := by rw [byteArray_toList_eq_data_toList]; decide
private theorem pb_sound :
    packedBytes (6#64 : BitVec 64).toNat 0x000000646E756F73#64 0#64 =
      "sound".toUTF8.toList ++ [0] := by rw [byteArray_toList_eq_data_toList]; decide
private theorem pb_classical :
    packedBytes (10#64 : BitVec 64).toNat 0x6163697373616C43#64 0x000000000000006C#64 =
      "Classical".toUTF8.toList ++ [0] := by rw [byteArray_toList_eq_data_toList]; decide
private theorem pb_choice :
    packedBytes (7#64 : BitVec 64).toNat 0x00006563696F6863#64 0#64 =
      "choice".toUTF8.toList ++ [0] := by rw [byteArray_toList_eq_data_toList]; decide
private theorem pb_mk :
    packedBytes (3#64 : BitVec 64).toNat 0x0000000000006B6D#64 0#64 =
      "mk".toUTF8.toList ++ [0] := by rw [byteArray_toList_eq_data_toList]; decide
private theorem pb_iff :
    packedBytes (4#64 : BitVec 64).toNat 0x0000000000666649#64 0#64 =
      "Iff".toUTF8.toList ++ [0] := by rw [byteArray_toList_eq_data_toList]; decide
private theorem pb_eq :
    packedBytes (3#64 : BitVec 64).toNat 0x0000000000007145#64 0#64 =
      "Eq".toUTF8.toList ++ [0] := by rw [byteArray_toList_eq_data_toList]; decide
private theorem pb_nonempty :
    packedBytes (9#64 : BitVec 64).toNat 0x7974706D656E6F4E#64 0#64 =
      "Nonempty".toUTF8.toList ++ [0] := by rw [byteArray_toList_eq_data_toList]; decide

private theorem roNameIsStr1Pure_lkNameToRo_iff (nm : LkName) (s0 : String)
    {sz w0 w1 : BitVec 64} (h1 : 1 ≤ sz.toNat) (h2 : sz.toNat ≤ 16)
    (hp : packedBytes sz.toNat w0 w1 = s0.toUTF8.toList ++ [0]) :
    roNameIsStr1Pure (lkNameToRo nm) sz w0 w1 = true ↔ nm = lkStrName1 s0 := by
  cases nm with
  | anonymous | num _ _ => simp [lkNameToRo, roNameIsStr1Pure, lkStrName1]
  | str pre s =>
    cases pre with
    | anonymous =>
      simp only [lkNameToRo, roNameIsStr1Pure, lkStrName1, hp, Bool.and_eq_true,
        decide_eq_true_eq, beq_iff_eq, LkName.str.injEq, true_and]
      exact ⟨fun h => List.append_cancel_right h.2, fun h => ⟨⟨h1, h2⟩, h ▸ rfl⟩⟩
    | str _ _ | num _ _ => simp [lkNameToRo, roNameIsStr1Pure, lkStrName1]

private theorem roNameIsStr2Pure_lkNameToRo_iff (nm : LkName) (s1 s2 : String)
    {pSz pW0 pW1 sSz sW0 : BitVec 64}
    (hp1 : 1 ≤ pSz.toNat) (hp2 : pSz.toNat ≤ 16) (hs1 : 1 ≤ sSz.toNat) (hs2 : sSz.toNat ≤ 16)
    (hpb1 : packedBytes pSz.toNat pW0 pW1 = s1.toUTF8.toList ++ [0])
    (hpb2 : packedBytes sSz.toNat sW0 0#64 = s2.toUTF8.toList ++ [0]) :
    roNameIsStr2Pure (lkNameToRo nm) pSz pW0 pW1 sSz sW0 = true ↔ nm = lkStrName2 s1 s2 := by
  cases nm with
  | anonymous | num _ _ => simp [lkNameToRo, roNameIsStr2Pure, lkStrName2, lkStrName1]
  | str pre s =>
    cases pre with
    | str pre2 p =>
      cases pre2 with
      | anonymous =>
        simp only [lkNameToRo, roNameIsStr2Pure, lkStrName2, lkStrName1, hpb1, hpb2,
          Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, LkName.str.injEq, true_and]
        exact ⟨fun ⟨⟨⟨_, hp⟩, _⟩, hs⟩ => ⟨List.append_cancel_right hp, List.append_cancel_right hs⟩,
          fun ⟨hp, hs⟩ => ⟨⟨⟨⟨hp1, hp2⟩, hp ▸ rfl⟩, ⟨hs1, hs2⟩⟩, hs ▸ rfl⟩⟩
      | str _ _ | num _ _ => simp [lkNameToRo, roNameIsStr2Pure, lkStrName2, lkStrName1]
    | _ => simp [lkNameToRo, roNameIsStr2Pure, lkStrName2, lkStrName1]

private theorem lkLevelToRo_eq_zero_iff (lv : LkLevel) : lkLevelToRo lv = .zero ↔ lv = .zero := by
  cases lv <;> simp [lkLevelToRo]

private theorem roLvlIsOnePure_lk_iff (lv : LkLevel) :
    roLvlIsOnePure (lkLevelToRo lv) = true ↔ lv = .succ .zero := by
  cases lv with
  | succ u => cases u <;> simp [lkLevelToRo, roLvlIsOnePure]
  | _ => simp [lkLevelToRo, roLvlIsOnePure]

private theorem roLvlIsParamPure_lk_iff (lv : LkLevel) (u : LkName) :
    roLvlIsParamPure (lkLevelToRo lv) (lkNameToRo u) = true ↔ lv = .param u := by
  cases lv with
  | param n =>
    simp only [roLvlIsParamPure, lkLevelToRo, beq_iff_eq, RoLevelVal.param.injEq,
      LkLevel.param.injEq]
    exact ⟨lkNameToRo_inj, congrArg lkNameToRo⟩
  | _ => simp [roLvlIsParamPure, lkLevelToRo]

private theorem roLvlIsMaxOneParamPure_lk_iff (lv : LkLevel) (u : LkName) :
    roLvlIsMaxOneParamPure (lkLevelToRo lv) (lkNameToRo u) = true ↔
      lv = .max (.succ .zero) (.param u) := by
  cases lv with
  | max a b =>
    simp only [roLvlIsMaxOneParamPure, lkLevelToRo, beq_iff_eq, RoLevelVal.max.injEq,
      LkLevel.max.injEq]
    have h1 : lkLevelToRo a = .succ .zero ↔ a = .succ .zero := by
      cases a with | succ x => simp [lkLevelToRo, lkLevelToRo_eq_zero_iff] | _ => simp [lkLevelToRo]
    rw [h1]
    cases b with
    | param n =>
      simp only [lkLevelToRo, RoLevelVal.param.injEq, LkLevel.param.injEq]
      exact ⟨fun ⟨ha, hb⟩ => ⟨ha, lkNameToRo_inj hb⟩, fun ⟨ha, hb⟩ => ⟨ha, congrArg lkNameToRo hb⟩⟩
    | _ => simp [lkLevelToRo]
  | _ => simp [roLvlIsMaxOneParamPure, lkLevelToRo]

private theorem roExprIsBvarPure_lk_iff (e : LkExpr) (k : Nat) :
    roExprIsBvarPure (lkExprToRo e) k = true ↔ e = .bvar k := by
  cases e <;> simp [lkExprToRo, roExprIsBvarPure]

private theorem roExprIsSortZeroPure_lk_iff (e : LkExpr) :
    roExprIsSortZeroPure (lkExprToRo e) = true ↔ e = .sort .zero := by
  cases e with
  | sort u => cases u <;> simp [lkExprToRo, lkLevelToRo, roExprIsSortZeroPure]
  | _ => simp [lkExprToRo, roExprIsSortZeroPure]

private theorem roExprIsSortParamPure_lk_iff (e : LkExpr) (u : LkName) :
    roExprIsSortParamPure (lkExprToRo e) (lkNameToRo u) = true ↔ e = .sort (.param u) := by
  cases e with
  | sort lv =>
    simp only [lkExprToRo, roExprIsSortParamPure, LkExpr.sort.injEq]
    exact roLvlIsParamPure_lk_iff lv u
  | _ => simp [lkExprToRo, roExprIsSortParamPure]

private theorem roExprIsConst0Pure_lk_iff (e : LkExpr) (s0 : String) {sz w0 : BitVec 64}
    (h1 : 1 ≤ sz.toNat) (h2 : sz.toNat ≤ 16)
    (hp : packedBytes sz.toNat w0 0#64 = s0.toUTF8.toList ++ [0]) :
    roExprIsConst0Pure (lkExprToRo e) sz w0 = true ↔ e = .const (lkStrName1 s0) [] := by
  cases e with
  | const nm us =>
    cases us with
    | nil =>
      simp only [lkExprToRo, List.map_nil, roExprIsConst0Pure, LkExpr.const.injEq, and_true]
      exact roNameIsStr1Pure_lkNameToRo_iff nm s0 h1 h2 hp
    | cons _ _ => simp [lkExprToRo, roExprIsConst0Pure]
  | _ => simp [lkExprToRo, roExprIsConst0Pure]

private theorem roExprIsConst1_lk_iff (e : LkExpr) (s0 : String) {sz w0 : BitVec 64}
    {lvlKind : BitVec 32} {uOpt : Option RoNameVal} {target : LkLevel}
    (h1 : 1 ≤ sz.toNat) (h2 : sz.toNat ≤ 16)
    (hp : packedBytes sz.toNat w0 0#64 = s0.toUTF8.toList ++ [0])
    (hLv : ∀ lv : LkLevel,
      (if lvlKind == 0#32 then roLvlIsOnePure (lkLevelToRo lv)
       else if lvlKind == 1#32 then
         match uOpt with | some uNm => roLvlIsParamPure (lkLevelToRo lv) uNm | none => false
       else if lvlKind == 2#32 then
         match uOpt with | some uNm => roLvlIsMaxOneParamPure (lkLevelToRo lv) uNm | none => false
       else false) = true ↔ lv = target) :
    roExprIsConst1LvlPure (lkExprToRo e) sz w0 lvlKind uOpt = true ↔
      e = .const (lkStrName1 s0) [target] := by
  cases e with
  | const nm us =>
    cases us with
    | cons lv rest =>
      cases rest with
      | nil =>
        simp only [lkExprToRo, List.map_cons, List.map_nil, roExprIsConst1LvlPure,
          LkExpr.const.injEq, List.cons.injEq, and_true]
        rw [← roNameIsStr1Pure_lkNameToRo_iff nm s0 h1 h2 hp, ← hLv lv]
        cases roNameIsStr1Pure (lkNameToRo nm) sz w0 0#64 <;> simp
      | cons _ _ => simp [lkExprToRo, roExprIsConst1LvlPure]
    | nil => simp [lkExprToRo, roExprIsConst1LvlPure]
  | _ => simp [lkExprToRo, roExprIsConst1LvlPure]

private theorem lk_bool_gate {P Q : Bool} (h : (if !P then false else Q) = true) :
    P = true ∧ Q = true := by cases hP : P <;> simp [hP] at h; exact ⟨rfl, h⟩

private theorem lk_forallE_gate {e : LkExpr} {f : RoExprVal → RoExprVal → Bool}
    (h : (match lkExprToRo e with | .forallE _ _ _ t b => f t b | _ => false) = true) :
    ∃ n t b bi, e = .forallE n t b bi ∧ f (lkExprToRo t) (lkExprToRo b) = true := by
  cases e with | forallE n t b bi => exact ⟨n, t, b, bi, rfl, h⟩ | _ => simp [lkExprToRo] at h

private theorem lk_app_gate {e : LkExpr} {f : RoExprVal → RoExprVal → Bool}
    (h : (match lkExprToRo e with | .app _ a b => f a b | _ => false) = true) :
    ∃ a b, e = .app a b ∧ f (lkExprToRo a) (lkExprToRo b) = true := by
  cases e with | app a b => exact ⟨a, b, rfl, h⟩ | _ => simp [lkExprToRo] at h

private theorem lk_bvar_gate {e : LkExpr} {k : Nat} {Q : Bool}
    (h : (if !roExprIsBvarPure (lkExprToRo e) k then false else Q) = true) :
    e = .bvar k ∧ Q = true := by
  obtain ⟨hb, hq⟩ := lk_bool_gate h; exact ⟨(roExprIsBvarPure_lk_iff e k).mp hb, hq⟩

private theorem lk_sort0_gate {e : LkExpr} {Q : Bool}
    (h : (if !roExprIsSortZeroPure (lkExprToRo e) then false else Q) = true) :
    e = .sort .zero ∧ Q = true := by
  obtain ⟨hs, hq⟩ := lk_bool_gate h; exact ⟨(roExprIsSortZeroPure_lk_iff e).mp hs, hq⟩

private theorem lk_sortP_gate {e : LkExpr} {u : LkName} {Q : Bool}
    (h : (if !roExprIsSortParamPure (lkExprToRo e) (lkNameToRo u) then false else Q) = true) :
    e = .sort (.param u) ∧ Q = true := by
  obtain ⟨hs, hq⟩ := lk_bool_gate h; exact ⟨(roExprIsSortParamPure_lk_iff e u).mp hs, hq⟩

private theorem roExprIsQuotMkAppPure_lk_iff (e : LkExpr) (u : LkName) (aIdx : Nat) :
    roExprIsQuotMkAppPure (lkExprToRo e) (lkNameToRo u) aIdx = true ↔
      e = .app (.app (.app (.const (lkStrName2 "Quot" "mk") [.param u]) (.bvar 4)) (.bvar 3))
            (.bvar aIdx) := by
  refine ⟨fun h0 => ?_, fun h => ?_⟩
  · obtain ⟨f1, a1, rfl, h1⟩ := lk_app_gate h0; obtain ⟨rfl, h2⟩ := lk_bvar_gate h1
    obtain ⟨f2, a2, rfl, h3⟩ := lk_app_gate h2; obtain ⟨rfl, h4⟩ := lk_bvar_gate h3
    obtain ⟨hd, a3, rfl, h5⟩ := lk_app_gate h4; obtain ⟨rfl, h6⟩ := lk_bvar_gate h5
    cases hd with
    | const nm us =>
      cases us with
      | cons lv rest =>
        cases rest with
        | nil =>
          simp only [lkExprToRo, List.map_cons, List.map_nil, Bool.and_eq_true] at h6
          have := (roNameIsStr2Pure_lkNameToRo_iff nm "Quot" "mk" (by decide) (by decide)
            (by decide) (by decide) pb_quot pb_mk).mp h6.1
          have hlv := (roLvlIsParamPure_lk_iff lv u).mp h6.2; subst this; subst hlv; rfl
        | cons _ _ => simp [lkExprToRo] at h6
      | nil => simp [lkExprToRo] at h6
    | _ => simp [lkExprToRo] at h6
  · subst h
    simp only [lkExprToRo, List.map_cons, List.map_nil, roExprIsQuotMkAppPure, roExprIsBvarPure,
      beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
    exact ⟨(roNameIsStr2Pure_lkNameToRo_iff (lkStrName2 "Quot" "mk") "Quot" "mk" (by decide)
        (by decide) (by decide) (by decide) pb_quot pb_mk).mpr rfl,
      (roLvlIsParamPure_lk_iff (.param u) u).mpr rfl⟩

theorem roCheckPropextTypePure_lkExprToRo_iff (ty : LkExpr) :
    roCheckPropextTypePure (lkExprToRo ty) = true ↔ LkExprIsPropextType ty := by
  refine ⟨fun h0 => ?_, fun ⟨n0, n1, n2, bi0, bi1, bi2, h⟩ => ?_⟩
  · obtain ⟨n0, d0, b1, bi0, rfl, h1⟩ := lk_forallE_gate h0; obtain ⟨rfl, h2⟩ := lk_sort0_gate h1
    obtain ⟨n1, d1, b2, bi1, rfl, h3⟩ := lk_forallE_gate h2; obtain ⟨rfl, h4⟩ := lk_sort0_gate h3
    obtain ⟨n2, dIff, ret, bi2, rfl, h5⟩ := lk_forallE_gate h4
    obtain ⟨iff1, ia0, rfl, h6⟩ := lk_app_gate h5; obtain ⟨rfl, h7⟩ := lk_bvar_gate h6
    obtain ⟨iff0, ia1, rfl, h8⟩ := lk_app_gate h7; obtain ⟨rfl, h9⟩ := lk_bvar_gate h8
    obtain ⟨hiff0, h10⟩ := lk_bool_gate h9
    have := (roExprIsConst0Pure_lk_iff iff0 "Iff" (by decide) (by decide) pb_iff).mp hiff0
    subst this
    obtain ⟨eq2, r1, rfl, h11⟩ := lk_app_gate h10; obtain ⟨rfl, h12⟩ := lk_bvar_gate h11
    obtain ⟨eq1, r2, rfl, h13⟩ := lk_app_gate h12; obtain ⟨rfl, h14⟩ := lk_bvar_gate h13
    obtain ⟨eq0, r0, rfl, h15⟩ := lk_app_gate h14; obtain ⟨rfl, h16⟩ := lk_sort0_gate h15
    have := (roExprIsConst1_lk_iff eq0 "Eq" (by decide) (by decide) pb_eq
      (fun lv => by simpa using roLvlIsOnePure_lk_iff lv)).mp h16; subst this
    exact ⟨n0, n1, n2, bi0, bi1, bi2, rfl⟩
  · subst h
    have hIff := (roExprIsConst0Pure_lk_iff (.const (lkStrName1 "Iff") []) "Iff" (by decide)
      (by decide) pb_iff).mpr rfl
    have hEq := (roExprIsConst1_lk_iff (.const (lkStrName1 "Eq") [.succ .zero]) "Eq"
      (lvlKind := 0#32) (uOpt := none) (by decide) (by decide) pb_eq
      (fun lv => by simpa using roLvlIsOnePure_lk_iff lv)).mpr rfl
    simp only [lkExprToRo, lkLevelToRo, List.map_nil, List.map_cons, roCheckPropextTypePure,
      roExprIsSortZeroPure, roExprIsBvarPure, beq_self_eq_true, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte]
    simp only [lkExprToRo, lkLevelToRo, List.map_nil, List.map_cons] at hIff hEq; simp [hIff, hEq]

theorem roCheckChoiceTypePure_lkExprToRo_iff (ty : LkExpr) (u : LkName) :
    roCheckChoiceTypePure (lkExprToRo ty) (lkNameToRo u) = true ↔ LkExprIsChoiceType u ty := by
  refine ⟨fun h0 => ?_, fun ⟨n0, n1, bi0, bi1, h⟩ => ?_⟩
  · obtain ⟨n0, d0, b1, bi0, rfl, h1⟩ := lk_forallE_gate h0; obtain ⟨rfl, h2⟩ := lk_sortP_gate h1
    obtain ⟨n1, dNe, ret, bi1, rfl, h3⟩ := lk_forallE_gate h2; obtain ⟨rfl, h4⟩ := lk_bvar_gate h3
    obtain ⟨ne0, a0, rfl, h5⟩ := lk_app_gate h4; obtain ⟨rfl, h6⟩ := lk_bvar_gate h5
    have := (roExprIsConst1_lk_iff ne0 "Nonempty" (by decide) (by decide) pb_nonempty
      (fun lv => by simpa using roLvlIsParamPure_lk_iff lv u)).mp h6; subst this
    exact ⟨n0, n1, bi0, bi1, rfl⟩
  · subst h
    have hNe := (roExprIsConst1_lk_iff (.const (lkStrName1 "Nonempty") [.param u]) "Nonempty"
      (lvlKind := 1#32) (uOpt := some (lkNameToRo u)) (by decide) (by decide) pb_nonempty
      (fun lv => by simpa using roLvlIsParamPure_lk_iff lv u)).mpr rfl
    simp only [lkExprToRo, lkLevelToRo, List.map_nil, List.map_cons, roCheckChoiceTypePure,
      roExprIsSortParamPure, roLvlIsParamPure, roExprIsBvarPure, beq_self_eq_true, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    simp only [lkExprToRo, lkLevelToRo, List.map_nil, List.map_cons] at hNe; exact hNe

theorem roCheckQuotSoundTypePure_lkExprToRo_iff (ty : LkExpr) (u : LkName) :
    roCheckQuotSoundTypePure (lkExprToRo ty) (lkNameToRo u) = true ↔
      LkExprIsQuotSoundType u ty := by
  refine ⟨fun h0 => ?_, fun ⟨n0, n1, nr0, nr1, n2, n3, n4, bi0, bi1, bir0, bir1, bi2, bi3, bi4,
      h⟩ => ?_⟩
  · obtain ⟨n0, d0, b1, bi0, rfl, h1⟩ := lk_forallE_gate h0; obtain ⟨rfl, h2⟩ := lk_sortP_gate h1
    obtain ⟨n1, r1, b2, bi1, rfl, h3⟩ := lk_forallE_gate h2
    obtain ⟨nr0, r1d, r2, bir0, rfl, h4⟩ := lk_forallE_gate h3; obtain ⟨rfl, h5⟩ := lk_bvar_gate h4
    obtain ⟨nr1, r2d, r2s, bir1, rfl, h6⟩ := lk_forallE_gate h5; obtain ⟨rfl, h7⟩ := lk_bvar_gate h6
    obtain ⟨rfl, h8⟩ := lk_sort0_gate h7
    obtain ⟨n2, d2, b3, bi2, rfl, h9⟩ := lk_forallE_gate h8; obtain ⟨rfl, h10⟩ := lk_bvar_gate h9
    obtain ⟨n3, d3, b4, bi3, rfl, h11⟩ := lk_forallE_gate h10; obtain ⟨rfl, h12⟩ := lk_bvar_gate h11
    obtain ⟨n4, hTy, ret, bi4, rfl, h13⟩ := lk_forallE_gate h12
    obtain ⟨h1e, ha0, rfl, h14⟩ := lk_app_gate h13; obtain ⟨rfl, h15⟩ := lk_bvar_gate h14
    obtain ⟨h0e, ha1, rfl, h16⟩ := lk_app_gate h15; obtain ⟨rfl, h17⟩ := lk_bvar_gate h16
    obtain ⟨rfl, h18⟩ := lk_bvar_gate h17
    obtain ⟨eq2, mkB, rfl, h19⟩ := lk_app_gate h18; obtain ⟨hmkB, h20⟩ := lk_bool_gate h19
    have := (roExprIsQuotMkAppPure_lk_iff mkB u 1).mp hmkB; subst this
    obtain ⟨eq1, mkA, rfl, h21⟩ := lk_app_gate h20; obtain ⟨hmkA, h22⟩ := lk_bool_gate h21
    have := (roExprIsQuotMkAppPure_lk_iff mkA u 2).mp hmkA; subst this
    obtain ⟨eq0, qt, rfl, h23⟩ := lk_app_gate h22; obtain ⟨qt1, qa3, rfl, h24⟩ := lk_app_gate h23
    obtain ⟨rfl, h25⟩ := lk_bvar_gate h24
    obtain ⟨qt0, qa4, rfl, h26⟩ := lk_app_gate h25; obtain ⟨rfl, h27⟩ := lk_bvar_gate h26
    obtain ⟨hqt0, h28⟩ := lk_bool_gate h27
    have := (roExprIsConst1_lk_iff qt0 "Quot" (by decide) (by decide) pb_quot
      (fun lv => by simpa using roLvlIsParamPure_lk_iff lv u)).mp hqt0; subst this
    have := (roExprIsConst1_lk_iff eq0 "Eq" (by decide) (by decide) pb_eq
      (fun lv => by simpa using roLvlIsMaxOneParamPure_lk_iff lv u)).mp h28; subst this
    exact ⟨n0, n1, nr0, nr1, n2, n3, n4, bi0, bi1, bir0, bir1, bi2, bi3, bi4, rfl⟩
  · subst h
    have hMk1 := (roExprIsQuotMkAppPure_lk_iff _ u 1).mpr rfl
    have hMk2 := (roExprIsQuotMkAppPure_lk_iff _ u 2).mpr rfl
    have hQ := (roExprIsConst1_lk_iff (.const (lkStrName1 "Quot") [.param u]) "Quot"
      (lvlKind := 1#32) (uOpt := some (lkNameToRo u)) (by decide) (by decide) pb_quot
      (fun lv => by simpa using roLvlIsParamPure_lk_iff lv u)).mpr rfl
    have hEq := (roExprIsConst1_lk_iff (.const (lkStrName1 "Eq") [.max (.succ .zero) (.param u)])
      "Eq" (lvlKind := 2#32) (uOpt := some (lkNameToRo u)) (by decide) (by decide) pb_eq
      (fun lv => by simpa using roLvlIsMaxOneParamPure_lk_iff lv u)).mpr rfl
    simp only [lkExprToRo, lkLevelToRo, List.map_nil, List.map_cons, roCheckQuotSoundTypePure,
      roCheckQuotSoundRetPure, roExprIsSortParamPure, roLvlIsParamPure, roExprIsBvarPure,
      roExprIsSortZeroPure, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    simp only [lkExprToRo, lkLevelToRo, List.map_nil, List.map_cons] at hMk1 hMk2 hQ hEq
    simp [hMk1, hMk2, hQ, hEq]

theorem roConstInfoIsCanonStd3Axiom_lkAxiomVal_iff (av : LkAxiomVal) :
    roConstInfoIsCanonStd3Axiom
        (.axInfo (lkConstValToRo av.toConstantVal) (if av.isUnsafe then 1#8 else 0#8)) = true ↔
      LkAxiomIsCanonStd3 av := by
  cases hU : av.isUnsafe with
  | true => simp [roConstInfoIsCanonStd3Axiom, LkAxiomIsCanonStd3, hU]
  | false =>
    simp only [roConstInfoIsCanonStd3Axiom, LkAxiomIsCanonStd3, lkConstValToRo, hU,
      Bool.false_eq_true, ↓reduceIte, true_and]
    have hPiff := roNameIsStr1Pure_lkNameToRo_iff av.toConstantVal.name "propext"
      (by decide) (by decide) pb_propext
    have hQiff := roNameIsStr2Pure_lkNameToRo_iff av.toConstantVal.name "Quot" "sound"
      (by decide) (by decide) (by decide) (by decide) pb_quot pb_sound
    have hCiff := roNameIsStr2Pure_lkNameToRo_iff av.toConstantVal.name "Classical" "choice"
      (by decide) (by decide) (by decide) (by decide) pb_classical pb_choice
    by_cases hP : roNameIsStr1Pure (lkNameToRo av.toConstantVal.name) 8#64
        0x00747865706F7270#64 0#64 = true
    · have hNmP := hPiff.mp hP; rw [ite_eq_left hP]; refine ⟨fun h => ?_, fun h => ?_⟩
      · simp only [Bool.and_eq_true, List.isEmpty_iff, List.map_eq_nil_iff] at h
        exact Or.inl ⟨hNmP, h.1, (roCheckPropextTypePure_lkExprToRo_iff _).mp h.2⟩
      · rcases h with ⟨_, hlps, hty⟩ | ⟨_, _, hq, _, _⟩ | ⟨_, _, hc, _, _⟩
        · simp only [hlps, List.map_nil, List.isEmpty_nil, Bool.true_and]
          exact (roCheckPropextTypePure_lkExprToRo_iff _).mpr hty
        · rw [hNmP] at hq; simp [lkStrName1, lkStrName2] at hq
        · rw [hNmP] at hc; simp [lkStrName1, lkStrName2] at hc
    · have hNmNeP := mt hPiff.mpr hP; rw [ite_eq_right hP]
      cases hLps : av.toConstantVal.levelParams with
      | nil => simp [hNmNeP]
      | cons u rest =>
        cases rest with
        | cons _ _ => simp [hNmNeP]
        | nil =>
          simp only [List.map_cons, List.map_nil]
          by_cases huA : u = .anonymous
          · subst huA
            simp only [lkNameToRo, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, false_iff]
            rintro (⟨h1, _, _⟩ | ⟨_, hu', _, hl, _⟩ | ⟨_, hu', _, hl, _⟩)
            · exact hNmNeP h1
            · injection hl with he; exact hu' he.symm
            · injection hl with he; exact hu' he.symm
          · have hRoNe : (lkNameToRo u == .anon) = false := by
              simp [beq_eq_false_iff_ne, lkNameToRo_eq_anon_iff, huA]
            rw [ite_eq_right (by simp [hRoNe])]
            by_cases hQ : roNameIsStr2Pure (lkNameToRo av.toConstantVal.name) 5#64
                0x00000000746F7551#64 0#64 6#64 0x000000646E756F73#64 = true
            · have hNmQ := hQiff.mp hQ; rw [ite_eq_left hQ]
              refine ⟨fun h => Or.inr (Or.inl ⟨u, huA, hNmQ, rfl,
                  (roCheckQuotSoundTypePure_lkExprToRo_iff _ u).mp h⟩), fun h => ?_⟩
              rcases h with ⟨h1, _, _⟩ | ⟨_, _, _, hlu, hty⟩ | ⟨_, _, hNmC', _, _⟩
              · exact absurd h1 hNmNeP
              · injection hlu with huEq; subst huEq
                exact (roCheckQuotSoundTypePure_lkExprToRo_iff _ u).mpr hty
              · rw [hNmQ] at hNmC'; simp only [lkStrName2, lkStrName1, LkName.str.injEq] at hNmC'
                exact absurd (String.toUTF8_toList_inj hNmC'.2) (by decide)
            · have hNmNeQ := mt hQiff.mpr hQ; rw [ite_eq_right hQ]
              by_cases hC : roNameIsStr2Pure (lkNameToRo av.toConstantVal.name) 10#64
                  0x6163697373616C43#64 0x000000000000006C#64 7#64 0x00006563696F6863#64 = true
              · have hNmC := hCiff.mp hC; rw [ite_eq_left hC]
                refine ⟨fun h => Or.inr (Or.inr ⟨u, huA, hNmC, rfl,
                    (roCheckChoiceTypePure_lkExprToRo_iff _ u).mp h⟩), fun h => ?_⟩
                rcases h with ⟨h1, _, _⟩ | ⟨_, _, h2, _, _⟩ | ⟨_, _, _, hlu, hty⟩
                · exact absurd h1 hNmNeP
                · exact absurd h2 hNmNeQ
                · injection hlu with huEq; subst huEq
                  exact (roCheckChoiceTypePure_lkExprToRo_iff _ u).mpr hty
              · have hNmNeC := mt hCiff.mpr hC; rw [ite_eq_right hC]
                simp only [Bool.false_eq_true, false_iff]
                rintro (⟨h1, _, _⟩ | ⟨_, _, h2, _, _⟩ | ⟨_, _, h3, _, _⟩)
                · exact hNmNeP h1
                · exact hNmNeQ h2
                · exact hNmNeC h3

/-! ### `TrExprS` Uniqueness & `LkAxiomIsCanonStd3 → Std3DeclPolicy` -/

private theorem trExprS_sort_zero_eq {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} {e' : VExpr} (h : TrExprS env lkenv lps Δ (.sort .zero) e') : e' = .sort .zero := by
  cases h with | sort hu => simp [lkLevelToVLevel] at hu; subst hu; rfl

private theorem trExprS_sort_param0_eq {env : Spec.VEnv} {lkenv : LkEnv} {u : LkName}
    {Δ : VLCtx} {e' : VExpr} (h : TrExprS env lkenv [u] Δ (.sort (.param u)) e') :
    e' = .sort (.param 0) := by
  cases h with | sort hu => simp [lkLevelToVLevel, lkLookupParamIdx] at hu; subst hu; rfl

private theorem trExprS_bvar_lam_eq {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} {i : Nat} {e' : VExpr}
    (h : TrExprS env lkenv lps Δ (.bvar i) e') (hl : Δ.lookupBVar i = some (.bvar i)) :
    e' = .bvar i := by cases h with | bvar hlk => rw [hl] at hlk; exact (Option.some.inj hlk).symm

private theorem trExprS_const_eq {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} {nm : LkName} {us : List LkLevel} {us' : List VLevel} {e' : VExpr}
    (h : TrExprS env lkenv lps Δ (.const nm us) e')
    (hus : lkLevelsToVLevels lps us = some us') : e' = .const (lkNameToVName nm) us' := by
  cases h with | const h' => rw [hus] at h'; cases h'; rfl

private theorem trExprS_app_inv {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} {f0 a0 : LkExpr} {r' : VExpr} (h : TrExprS env lkenv lps Δ (.app f0 a0) r') :
    ∃ f' a', r' = .app f' a' ∧ TrExprS env lkenv lps Δ f0 f' ∧ TrExprS env lkenv lps Δ a0 a' := by
  cases h with | app hf ha => exact ⟨_, _, rfl, hf, ha⟩

private theorem trExprS_forallE_inv {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} {nm : LkName} {ty bd : LkExpr} {bi : LkBinderInfo} {r' : VExpr}
    (h : TrExprS env lkenv lps Δ (.forallE nm ty bd bi) r') :
    ∃ ty' bd', r' = .forallE ty' bd' ∧
      TrExprS env lkenv lps Δ ty ty' ∧ TrExprS env lkenv lps (Δ.pushLam none ty') bd bd' := by
  cases h with | forallE ht hb => exact ⟨_, _, rfl, ht, hb⟩

theorem lkExprIsPropextType_trExprS_eq {env : Spec.VEnv} {lkenv : LkEnv}
    {ty : LkExpr} {ty' : VExpr}
    (hSh : LkExprIsPropextType ty) (hTr : TrExprS env lkenv [] .empty ty ty') :
    ty' = vPropextType := by
  rcases hSh with ⟨_, _, _, _, _, _, rfl⟩
  obtain ⟨_, _, rfl, ht0, hb1⟩ := trExprS_forallE_inv hTr; rw [trExprS_sort_zero_eq ht0] at hb1 ⊢
  obtain ⟨_, _, rfl, ht1, hb2⟩ := trExprS_forallE_inv hb1; rw [trExprS_sort_zero_eq ht1] at hb2 ⊢
  obtain ⟨_, _, rfl, ht2, hret⟩ := trExprS_forallE_inv hb2
  obtain ⟨_, _, rfl, hiff1, ha0⟩ := trExprS_app_inv ht2
  obtain ⟨_, _, rfl, hiff0, ha1⟩ := trExprS_app_inv hiff1
  rw [trExprS_const_eq hiff0 rfl, trExprS_bvar_lam_eq ha1 rfl,
    trExprS_bvar_lam_eq ha0 rfl] at hret ⊢
  obtain ⟨_, _, rfl, heq2, hr1⟩ := trExprS_app_inv hret
  obtain ⟨_, _, rfl, heq1, hr2⟩ := trExprS_app_inv heq2
  obtain ⟨_, _, rfl, heq0, hr0⟩ := trExprS_app_inv heq1
  rw [trExprS_const_eq heq0 rfl, trExprS_sort_zero_eq hr0, trExprS_bvar_lam_eq hr2 rfl,
    trExprS_bvar_lam_eq hr1 rfl]; rfl

theorem lkExprIsChoiceType_trExprS_eq {env : Spec.VEnv} {lkenv : LkEnv}
    {u : LkName} {ty : LkExpr} {ty' : VExpr}
    (hSh : LkExprIsChoiceType u ty) (hTr : TrExprS env lkenv [u] .empty ty ty') :
    ty' = vClassicalChoiceType := by
  rcases hSh with ⟨_, _, _, _, rfl⟩
  obtain ⟨_, _, rfl, ht0, hb1⟩ := trExprS_forallE_inv hTr; rw [trExprS_sort_param0_eq ht0] at hb1 ⊢
  obtain ⟨_, _, rfl, ht1, hret⟩ := trExprS_forallE_inv hb1
  obtain ⟨_, _, rfl, hne0, ha0⟩ := trExprS_app_inv ht1
  have hPLs : lkLevelsToVLevels [u] [.param u] = some [.param 0] := by
    simp [lkLevelsToVLevels, lkLevelToVLevel, lkLookupParamIdx]
  rw [trExprS_const_eq hne0 hPLs, trExprS_bvar_lam_eq ha0 rfl] at hret ⊢
  rw [trExprS_bvar_lam_eq hret rfl]; rfl

theorem lkExprIsQuotSoundType_trExprS_eq {env : Spec.VEnv} {lkenv : LkEnv}
    {u : LkName} {ty : LkExpr} {ty' : VExpr}
    (hSh : LkExprIsQuotSoundType u ty) (hTr : TrExprS env lkenv [u] .empty ty ty') :
    ty' = vQuotSoundType := by
  rcases hSh with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
  have hEqLs : lkLevelsToVLevels [u] [.max (.succ .zero) (.param u)] =
      some [.max (.succ .zero) (.param 0)] := by
    simp [lkLevelsToVLevels, lkLevelToVLevel, lkLookupParamIdx]
  have hPLs : lkLevelsToVLevels [u] [.param u] = some [.param 0] := by
    simp [lkLevelsToVLevels, lkLevelToVLevel, lkLookupParamIdx]
  obtain ⟨_, _, rfl, ht0, hb1⟩ := trExprS_forallE_inv hTr; rw [trExprS_sort_param0_eq ht0] at hb1 ⊢
  obtain ⟨_, _, rfl, ht1, hb2⟩ := trExprS_forallE_inv hb1
  obtain ⟨_, _, rfl, hrt0, hrb1⟩ := trExprS_forallE_inv ht1
  rw [trExprS_bvar_lam_eq hrt0 rfl] at hrb1 hb2 ⊢
  obtain ⟨_, _, rfl, hrt1, hrs0⟩ := trExprS_forallE_inv hrb1
  rw [trExprS_bvar_lam_eq hrt1 rfl] at hrs0 hb2 ⊢; rw [trExprS_sort_zero_eq hrs0] at hb2 ⊢
  obtain ⟨_, _, rfl, ht2, hb3⟩ := trExprS_forallE_inv hb2; rw [trExprS_bvar_lam_eq ht2 rfl] at hb3 ⊢
  obtain ⟨_, _, rfl, ht3, hb4⟩ := trExprS_forallE_inv hb3; rw [trExprS_bvar_lam_eq ht3 rfl] at hb4 ⊢
  obtain ⟨_, _, rfl, ht4, hret⟩ := trExprS_forallE_inv hb4
  obtain ⟨_, _, rfl, hh1, hha0⟩ := trExprS_app_inv ht4
  obtain ⟨_, _, rfl, hh0, hha1⟩ := trExprS_app_inv hh1
  rw [trExprS_bvar_lam_eq hh0 rfl, trExprS_bvar_lam_eq hha1 rfl,
    trExprS_bvar_lam_eq hha0 rfl] at hret ⊢
  obtain ⟨_, _, rfl, heq2, hmkB⟩ := trExprS_app_inv hret
  obtain ⟨_, _, rfl, heq1, hmkA⟩ := trExprS_app_inv heq2
  obtain ⟨_, _, rfl, heq0, hqt⟩ := trExprS_app_inv heq1
  obtain ⟨_, _, rfl, hqt1, hqa3⟩ := trExprS_app_inv hqt
  obtain ⟨_, _, rfl, hqt0, hqa4⟩ := trExprS_app_inv hqt1
  obtain ⟨_, _, rfl, hmkA2, hmka2⟩ := trExprS_app_inv hmkA
  obtain ⟨_, _, rfl, hmkA1, hmka3⟩ := trExprS_app_inv hmkA2
  obtain ⟨_, _, rfl, hmkA0, hmka4⟩ := trExprS_app_inv hmkA1
  obtain ⟨_, _, rfl, hmkB2, hmkb1⟩ := trExprS_app_inv hmkB
  obtain ⟨_, _, rfl, hmkB1, hmkb3⟩ := trExprS_app_inv hmkB2
  obtain ⟨_, _, rfl, hmkB0, hmkb4⟩ := trExprS_app_inv hmkB1
  rw [trExprS_const_eq heq0 hEqLs, trExprS_const_eq hqt0 hPLs, trExprS_bvar_lam_eq hqa4 rfl,
    trExprS_bvar_lam_eq hqa3 rfl, trExprS_const_eq hmkA0 hPLs, trExprS_bvar_lam_eq hmka4 rfl,
    trExprS_bvar_lam_eq hmka3 rfl, trExprS_bvar_lam_eq hmka2 rfl, trExprS_const_eq hmkB0 hPLs,
    trExprS_bvar_lam_eq hmkb4 rfl, trExprS_bvar_lam_eq hmkb3 rfl, trExprS_bvar_lam_eq hmkb1 rfl]
  rfl

/-- **Pure Semantic Bridge (`LkAxiomIsCanonStd3 → Std3DeclPolicy`):**
any kernel `LkAxiomVal` accepted by the canonical `std3` axiom AST checker unconditionally
satisfies `Env.DeclCicBridge.Std3DeclPolicy env lkenv (.axDecl av)` (`0` `sorry`, `<= std3`). -/
theorem lkAxiomIsCanonStd3_implies_std3DeclPolicy {av : LkAxiomVal}
    (h : LkAxiomIsCanonStd3 av) (env : Spec.VEnv) (lkenv : LkEnv) :
    Std3DeclPolicy env lkenv (.axDecl av) := by
  rcases h with ⟨hSafe, (⟨hNm, hLps, hTy⟩ | ⟨u, _, hNm, hLps, hTy⟩ | ⟨u, _, hNm, hLps, hTy⟩)⟩
  · refine ⟨hSafe, fun ty' hTr => ?_⟩
    rw [hLps] at hTr ⊢; rw [hNm, lkExprIsPropextType_trExprS_eq hTy hTr]
    exact Or.inl ⟨rfl, rfl, rfl⟩
  · refine ⟨hSafe, fun ty' hTr => ?_⟩
    rw [hLps] at hTr ⊢; rw [hNm, lkExprIsQuotSoundType_trExprS_eq hTy hTr]
    exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  · refine ⟨hSafe, fun ty' hTr => ?_⟩
    rw [hLps] at hTr ⊢; rw [hNm, lkExprIsChoiceType_trExprS_eq hTy hTr]
    exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)

/-! ## 3. Concrete C0 Two-Zone Memory Bridge (`Runtime/Spec` & `Core/Spec` → `Ro*`) -/

/-- Persistent payload length bound (`≤ 2^64`, vacuously true for `LkPersistMap.empty`). -/
@[expose] def LkPersistFits (P : LkPersistMap) : Prop :=
  ∀ p po, P p = some po → po.payBytes.length ≤ 2 ^ 64

/-- Signed `i32` MPZ header hygiene (`mpAlloc`, `mpSize < 2^31`, matching `LkHookMpz`). -/
@[expose] def LkMpzSignedOk (H : LkHeapMap) (P : LkPersistMap) : Prop :=
  (∀ p e mpAlloc mpSize mpD limbs lcap,
    H p = some e → e.pay = .mpz mpAlloc mpSize mpD limbs lcap →
    limbs.length < 2 ^ 31 ∧ mpAlloc.toNat < 2 ^ 31) ∧
  (∀ p po mpAlloc mpSize mpD limbs pad,
    P p = some po → po.mpzLimbs = some (mpD, limbs) →
    po.payBytes = scalarToBytes i32 mpAlloc ++ scalarToBytes i32 mpSize ++
      scalarToBytes i64 mpD ++ pad →
    limbs.length ≤ mpAlloc.toNat ∧ mpAlloc.toNat < 2 ^ 31)

theorem lkPersistFits_empty : LkPersistFits LkPersistMap.empty :=
  fun _ _ h => by simp [LkPersistMap.empty] at h

private theorem isTaggedScalar_false_and1 {p : BitVec 64} (h : isTaggedScalar p = false) :
    (p &&& 1#64) = 0#64 := by
  unfold isTaggedScalar at h; simp only [bne_eq_false_iff_eq] at h; exact h

private theorem bv64_255_getLsbD (i : Nat) (hi : i < 32) :
    (255#64 : BitVec 64).getLsbD i = decide (i < 8) :=
  (by decide : ∀ k : Fin 32, (255#64 : BitVec 64).getLsbD k.val = decide (k.val < 8)) ⟨i, hi⟩

private theorem hdrTag_toWord (h : LeanObjHdr) : hdrTag h.toWord = h.tag.setWidth 32 := by
  unfold hdrTag LeanObjHdr.toWord
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.ushiftRight_eq']
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and,
    bv64_255_getLsbD i hi, show (56 : BitVec 64).toNat = 56 from rfl]
  by_cases h8 : i < 8
  · simp [h8, show i < 64 by omega, show 56 + i < 64 by omega, show ¬ (56 + i < 32) by omega,
      show ¬ (56 + i < 48) by omega, show ¬ (56 + i < 56) by omega,
      BitVec.getLsbD_of_ge h.rc (56 + i) (by omega),
      BitVec.getLsbD_of_ge h.csSz (56 + i - 32) (by omega),
      BitVec.getLsbD_of_ge h.other (56 + i - 48) (by omega), show 56 + i - 56 = i by omega]
  · simp [h8, BitVec.getLsbD_of_ge h.tag i (by omega)]

private theorem hdrNumObjs_toWord (h : LeanObjHdr) :
    hdrNumObjs h.toWord = h.other.setWidth 32 := by
  unfold hdrNumObjs LeanObjHdr.toWord
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.ushiftRight_eq']
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and,
    bv64_255_getLsbD i hi, show (48 : BitVec 64).toNat = 48 from rfl]
  by_cases h8 : i < 8
  · simp [h8, show i < 64 by omega, show 48 + i < 64 by omega, show ¬ (48 + i < 32) by omega,
      show ¬ (48 + i < 48) by omega, show 48 + i < 56 by omega,
      BitVec.getLsbD_of_ge h.rc (48 + i) (by omega),
      BitVec.getLsbD_of_ge h.csSz (48 + i - 32) (by omega), show 48 + i - 48 = i by omega]
  · simp [h8, BitVec.getLsbD_of_ge h.other i (by omega)]

private theorem bv8_setWidth32_eq_ofNat {b : BitVec 8} {n : Nat} (h : b.toNat = n) :
    b.setWidth 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq; have hb := b.isLt
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), h,
    Nat.mod_eq_of_lt (by omega)]

private theorem bytes_scalarToBytes_i64_eq (a v : BitVec 64) :
    bytes a (scalarToBytes i64 v) = cell64 a v := by
  show bytes a (Int.toBytes 8 (BitVec.setWidth 64 v).toInt) = bytes a (Int.toBytes 8 v.toInt)
  rw [BitVec.setWidth_eq]

private theorem bytes_scalarToBytes_i32_eq (a : BitVec 64) (v : BitVec 32) :
    bytes a (scalarToBytes i32 v) = cell (t := i32) a v := by
  show bytes a (Int.toBytes 4 (BitVec.setWidth 32 v).toInt) = bytes a (Int.toBytes 4 v.toInt)
  rw [BitVec.setWidth_eq]

private theorem flatMap_i64_length (ws : List (BitVec 64)) :
    (ws.flatMap (scalarToBytes i64)).length = ws.length * 8 := by
  induction ws with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, scalarToBytes_length, ih, List.length_cons]
    have h8 : i64.bytes = 8 := rfl; rw [h8]; omega

private theorem bytes_flatMap_scalarToBytes_i64 (a : BitVec 64) :
    ∀ (ws : List (BitVec 64)), ws.length * 8 ≤ 2 ^ 64 →
      bytes a (ws.flatMap (scalarToBytes i64)) = array64 a ws
  | [], _ => by simp [bytes_nil, array64]
  | w :: ws, hlen => by
    have hfl := flatMap_i64_length ws
    have h8 : (scalarToBytes i64 w).length = 8 := scalarToBytes_length i64 w
    have hlen' : ((scalarToBytes i64 w) ++ ws.flatMap (scalarToBytes i64)).length ≤ 2 ^ 64 := by
      rw [List.length_append, h8, hfl]; simp only [List.length_cons] at hlen; omega
    simp only [List.flatMap_cons, array64]
    rw [bytes_append_split a (scalarToBytes i64 w) _ 8 h8 hlen', bytes_scalarToBytes_i64_eq]
    have h8eq : BitVec.ofNat 64 8 = 8#64 := rfl
    rw [h8eq, bytes_flatMap_scalarToBytes_i64 (a + 8#64) ws
      (by simp only [List.length_cons] at hlen; omega)]
    rfl

private theorem lkTwoZoneInv_open_heap {rt p : BitVec 64} {H : LkHeapMap} {P : LkPersistMap}
    {m : Mem 64} {e : LkHeapObj}
    (hinv : LkTwoZoneInv rt H P m) (hH : H p = some e) :
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧ e.pay.Wf e.hdr e.cap ∧
    ∃ R, (cell64 p e.hdr.toWord ⋆ e.pay.atPtr p e.cap ⋆ R) m := by
  rcases hinv with ⟨_, hsep⟩
  rcases sep_iff.mp hsep with ⟨mH, mP, hu, hd, hHz, hPm⟩
  rcases hHz with ⟨regs, live, rm, addrs, dsRest, dsCap, hnd, _, _, hdom, _, _, _, _, _, _,
    hwf, _, hmH⟩
  have hmem : p ∈ addrs := (hdom p).mp ⟨e, hH⟩
  have hwfP := hwf p e (Or.inl hH)
  rw [lkHeapObjsMem_split_mem H hnd hmem hH] at hmH
  unfold LkHeapObj.atPtr at hmH; rw [LeanObjHdr.bytesRep_atPtr_eq_cell64] at hmH
  have hmAll := sep_iff.mpr ⟨mH, mP, hu, hd, hmH, hPm⟩
  refine ⟨hwfP.1, hwfP.2.1, hwfP.2.2.2.2.2.1,
    MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
      (if rm.delCap = 0 then emp
       else array64 rm.delStack ([] ++ dsRest) ⋆
         region (rm.delStack + BitVec.ofNat 64 (rm.delCap * 8)) (dsCap - rm.delCap * 8)) ⋆
      lkHeapObjsMem H (addrs.erase p) ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem P, ?_⟩
  framecalc using hmAll

private theorem lkTwoZoneInv_open_persist {rt p : BitVec 64} {H : LkHeapMap} {P : LkPersistMap}
    {m : Mem 64} {po : LkPersistObj}
    (hinv : LkTwoZoneInv rt H P m) (hP : P p = some po) :
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧
    ∃ R, (cell64 p po.hdr.toWord ⋆ bytes (p + 8#64) po.payBytes ⋆
      (match po.mpzLimbs with | none => emp | some (mpD, limbs) => array64 mpD limbs) ⋆ R) m := by
  rcases hinv with ⟨_, hsep⟩
  rcases sep_iff.mp hsep with ⟨mH, mP, hu, hd, hHz, hPm⟩
  rcases hPm with ⟨pAddrs, hpnd, hpdom, hpwf, hmP⟩
  have hmem : p ∈ pAddrs := (hpdom p).mp ⟨po, hP⟩
  have hwfP := hpwf p po hP
  rw [lkPersistObjsMem_split_mem P hpnd hmem hP] at hmP
  unfold LkPersistObj.atPtr at hmP; rw [LeanObjHdr.bytesRep_atPtr_eq_cell64] at hmP
  have hmAll := sep_iff.mpr ⟨mH, mP, hu, hd, hHz, hmP⟩
  let mpzM : Mem 64 → Prop :=
    match po.mpzLimbs with | none => emp | some (mpD, limbs) => array64 mpD limbs
  change (LkHeapZoneInv rt H [] LkHeapMap.empty ⋆
    ((cell64 p po.hdr.toWord ⋆ bytes (p + 8#64) po.payBytes ⋆ mpzM) ⋆
      lkPersistObjsMem P (pAddrs.erase p))) m at hmAll
  refine ⟨hwfP.1, hwfP.2.1,
    lkPersistObjsMem P (pAddrs.erase p) ⋆ LkHeapZoneInv rt H [] LkHeapMap.empty, ?_⟩
  change (cell64 p po.hdr.toWord ⋆ bytes (p + 8#64) po.payBytes ⋆ mpzM ⋆
    (lkPersistObjsMem P (pAddrs.erase p) ⋆ LkHeapZoneInv rt H [] LkHeapMap.empty)) m
  framecalc using hmAll

/-- Extract read-only header, object pointer array, and scalar bytes from `LkTwoZoneCtor`. -/
theorem lkTwoZoneCtor_ro {rt p : BitVec 64} {H : LkHeapMap} {P : LkPersistMap} {m : Mem 64}
    {tag : Nat} {objs : List (BitVec 64)} {scalars : List UInt8}
    (hinv : LkTwoZoneInv rt H P m) (hfits : LkPersistFits P)
    (hct : LkTwoZoneCtor H P p tag objs scalars) :
    ∃ hdr : BitVec 64,
      p ≠ 0#64 ∧ (p &&& 1#64) = 0#64 ∧
      hdrTag hdr = BitVec.ofNat 32 tag ∧ hdrNumObjs hdr = BitVec.ofNat 32 objs.length ∧
      RoCell64 m p hdr ∧ RoArray64 m (p + 8#64) objs ∧
      RoBytes m (p + 8#64 + BitVec.ofNat 64 (objs.length * 8)) scalars ∧
      scalars.length ≤ 2 ^ 64 := by
  rcases hct with ⟨hne, hns, hH | hP⟩
  · rcases hH with ⟨e, hHe, htag, hoth, hpay⟩
    obtain ⟨_, _, hwf, R, hm⟩ := lkTwoZoneInv_open_heap hinv hHe
    rw [hpay] at hwf hm; dsimp only [LkObjPayload.atPtr, LkObjPayload.Wf] at hwf hm
    have haddr : p + BitVec.ofNat 64 (8 + objs.length * 8) =
        p + 8#64 + BitVec.ofNat 64 (objs.length * 8) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      show (8 + objs.length * 8) % 2 ^ 64 = (8 % 2 ^ 64 + (objs.length * 8) % 2 ^ 64) % 2 ^ 64
      rw [Nat.add_mod]
    rw [haddr] at hm
    exact ⟨e.hdr.toWord, hne, isTaggedScalar_false_and1 hns,
      by rw [hdrTag_toWord, bv8_setWidth32_eq_ofNat htag],
      by rw [hdrNumObjs_toWord, bv8_setWidth32_eq_ofNat hoth],
      ⟨_, by framecalc using hm⟩, ⟨_, by framecalc using hm⟩, ⟨_, by framecalc using hm⟩, by omega⟩
  · rcases hP with ⟨po, hPp, htag, hoth, pad, hbytes⟩
    obtain ⟨_, _, R, hm⟩ := lkTwoZoneInv_open_persist hinv hPp
    have hlenP := hfits p po hPp; rw [hbytes] at hm hlenP
    have hlen1 := flatMap_i64_length objs
    have hlenAll : ((objs.flatMap (scalarToBytes i64)) ++ (scalars ++ pad)).length ≤ 2 ^ 64 := by
      simpa [List.append_assoc] using hlenP
    rw [List.append_assoc] at hm
    rw [bytes_append_split (p + 8#64) _ (scalars ++ pad) (objs.length * 8) hlen1 hlenAll,
      bytes_flatMap_scalarToBytes_i64 (p + 8#64) objs (by
        rw [List.length_append, hlen1] at hlenAll; omega)] at hm
    have hlen2 : (scalars ++ pad).length ≤ 2 ^ 64 := by rw [List.length_append] at hlenAll; omega
    rw [bytes_append_split _ scalars pad scalars.length rfl hlen2] at hm
    exact ⟨po.hdr.toWord, hne, isTaggedScalar_false_and1 hns,
      by rw [hdrTag_toWord, bv8_setWidth32_eq_ofNat htag],
      by rw [hdrNumObjs_toWord, bv8_setWidth32_eq_ofNat hoth],
      ⟨_, by framecalc using hm⟩, ⟨_, by framecalc using hm⟩, ⟨_, by framecalc using hm⟩,
      by rw [List.length_append] at hlen2; omega⟩

private theorem bytes_pop64 (a v : BitVec 64) (rest : List UInt8)
    (hlen : (scalarToBytes i64 v ++ rest).length ≤ 2 ^ 64) :
    bytes a (scalarToBytes i64 v ++ rest) = (cell64 a v ⋆ bytes (a + 8#64) rest) := by
  rw [bytes_append_split a (scalarToBytes i64 v) rest 8 (scalarToBytes_length i64 v) hlen,
    bytes_scalarToBytes_i64_eq]

private theorem bytes_pop32 (a : BitVec 64) (v : BitVec 32) (rest : List UInt8)
    (hlen : (scalarToBytes i32 v ++ rest).length ≤ 2 ^ 64) :
    bytes a (scalarToBytes i32 v ++ rest) = (cell (t := i32) a v ⋆ bytes (a + 4#64) rest) := by
  rw [bytes_append_split a (scalarToBytes i32 v) rest 4 (scalarToBytes_length i32 v) hlen,
    bytes_scalarToBytes_i32_eq]

/-- Bridge `LkStringRealizes` → `RoString` (`bs ++ [0]`). -/
theorem lkStringRealizes_to_roString {rt p : BitVec 64} {H : LkHeapMap} {P : LkPersistMap}
    {m : Mem 64} {bs : List UInt8} (hinv : LkTwoZoneInv rt H P m) (hfits : LkPersistFits P)
    (hs : LkStringRealizes H P p bs) : RoString m p (bs ++ [0]) := by
  rcases hs with ⟨hne, hns, hlt, hH | hP⟩
  · rcases hH with ⟨e, sz, arrCap, ulen, hHe, htag, hpay, hsz⟩
    obtain ⟨_, _, _, R, hm⟩ := lkTwoZoneInv_open_heap hinv hHe
    rw [hpay, hsz] at hm; dsimp only [LkObjPayload.atPtr] at hm
    exact ⟨e.hdr.toWord, hne, isTaggedScalar_false_and1 hns,
      by rw [hdrTag_toWord, bv8_setWidth32_eq_ofNat htag]; rfl, by simpa using hlt,
      ⟨_, by framecalc using hm⟩,
      ⟨_, by simpa using (show (cell64 (p + 8#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆ _) m by
        framecalc using hm)⟩, ⟨_, by framecalc using hm⟩⟩
  · rcases hP with ⟨po, arrCap, ulen, pad, hPp, htag, hbytes⟩
    obtain ⟨_, _, R, hm⟩ := lkTwoZoneInv_open_persist hinv hPp
    have hlenP := hfits p po hPp; rw [hbytes] at hm hlenP
    have hre : scalarToBytes i64 (BitVec.ofNat 64 (bs.length + 1)) ++
        scalarToBytes i64 (BitVec.ofNat 64 arrCap) ++ scalarToBytes i64 (BitVec.ofNat 64 ulen) ++
        bs ++ [0] ++ pad = scalarToBytes i64 (BitVec.ofNat 64 (bs.length + 1)) ++
        (scalarToBytes i64 (BitVec.ofNat 64 arrCap) ++
        (scalarToBytes i64 (BitVec.ofNat 64 ulen) ++ ((bs ++ [0]) ++ pad))) := by
      simp [List.append_assoc]
    rw [hre] at hm hlenP
    have h1 : (scalarToBytes i64 (BitVec.ofNat 64 arrCap) ++
        (scalarToBytes i64 (BitVec.ofNat 64 ulen) ++ ((bs ++ [0]) ++ pad))).length ≤ 2 ^ 64 := by
      rw [List.length_append] at hlenP; omega
    have h2 : (scalarToBytes i64 (BitVec.ofNat 64 ulen) ++ ((bs ++ [0]) ++ pad)).length ≤
        2 ^ 64 := by rw [List.length_append] at h1; omega
    have h3 : ((bs ++ [0]) ++ pad).length ≤ 2 ^ 64 := by rw [List.length_append] at h2; omega
    rw [bytes_pop64 _ _ _ hlenP, bytes_pop64 _ _ _ h1, bytes_pop64 _ _ _ h2,
      bytes_append_split _ (bs ++ [0]) pad (bs ++ [0]).length rfl h3,
      show p + 8#64 + 8#64 + 8#64 + 8#64 = p + 32#64 by bv_omega] at hm
    exact ⟨po.hdr.toWord, hne, isTaggedScalar_false_and1 hns,
      by rw [hdrTag_toWord, bv8_setWidth32_eq_ofNat htag]; rfl, by simpa using hlt,
      ⟨_, by framecalc using hm⟩,
      ⟨_, by simpa using (show (cell64 (p + 8#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆ _) m by
        framecalc using hm)⟩, ⟨_, by framecalc using hm⟩⟩

private theorem limbs_getLast_ne_zero {limbs : List (BitVec 64)}
    (hpos : 0 < limbs.length) (hne : limbs[limbs.length - 1]! ≠ 0#64) :
    limbs.getLast? ≠ some 0#64 := by
  rw [List.getLast?_eq_getElem?]; have hlt : limbs.length - 1 < limbs.length := by omega
  rw [List.getElem?_eq_getElem hlt]
  have heq : limbs[limbs.length - 1]! = limbs[limbs.length - 1]'hlt := by simp [getElem!_pos, hlt]
  exact fun h => hne (heq ▸ Option.some.inj h)

private theorem limbs_len1_gt_maxSmall {limbs : List (BitVec 64)} {n : Nat}
    (hgt : lkMaxSmallNat < n) (hval : limbsVal limbs = n) (hlen : limbs.length = 1) :
    (limbs[0]?.getD 0#64).ule 0x7FFFFFFFFFFFFFFF#64 = false := by
  cases limbs with
  | nil => simp at hlen
  | cons w rest =>
    cases rest with
    | cons _ _ => simp at hlen
    | nil =>
      simp only [limbsVal_cons, limbsVal_nil, Nat.mul_zero, Nat.add_zero] at hval
      simp only [List.getElem?_cons_zero, Option.getD_some, BitVec.ule, decide_eq_false_iff_not,
        Nat.not_le]
      unfold lkMaxSmallNat at hgt; have : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 63 - 1 :=
        by decide
      change (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).toNat < w.toNat; omega

private theorem bv32_sle_zero_false {x : BitVec 32} (hpos : 0 < x.toNat)
    (hlt : x.toNat < 2 ^ 31) : x.sle 0#32 = false := by
  unfold BitVec.sle; simp only [decide_eq_false_iff_not, Int.not_le]
  have hti := x.toInt_eq_toNat_cond; have hlt2 : 2 * x.toNat < 2 ^ 32 := by omega
  simp only [hlt2, ↓reduceIte] at hti; have : (0#32 : BitVec 32).toInt = 0 := rfl; omega

private theorem bv32_slt_false {a b : BitVec 32} (hle : b.toNat ≤ a.toNat)
    (ha : a.toNat < 2 ^ 31) : a.slt b = false := by
  unfold BitVec.slt; simp only [decide_eq_false_iff_not, Int.not_lt]
  have hta := a.toInt_eq_toNat_cond; have htb := b.toInt_eq_toNat_cond
  have ha2 : 2 * a.toNat < 2 ^ 32 := by omega
  have hb2 : 2 * b.toNat < 2 ^ 32 := by omega
  simp only [ha2, ↓reduceIte] at hta; simp only [hb2, ↓reduceIte] at htb; omega

/-- Bridge `LkNatTwoZone` → `RoNat`. -/
theorem lkNatTwoZone_to_roNat {rt p : BitVec 64} {H : LkHeapMap} {P : LkPersistMap}
    {m : Mem 64} {n : Nat} (hinv : LkTwoZoneInv rt H P m) (hfits : LkPersistFits P)
    (hmpz : LkMpzSignedOk H P) (hn : LkNatTwoZone H P p n) : RoNat m p n := by
  rcases hn with (⟨hle, rfl⟩ | ⟨hgt, e, mpAlloc, mpSize, mpD, limbs, lcap, hHe, htag, hpay,
      hdne, hsz, hpos, hlast, hval⟩) |
      ⟨hgt, hne, hns, po, hPp, htag, mpAlloc, mpSize, mpD, limbs, pad, hdne, hpos, hlt31,
        hsz, hlast, hval, hml, hbytes⟩
  · refine Or.inl ⟨by unfold lkBox; apply BitVec.eq_of_getLsbD_eq; intro i _; cases i <;> simp, ?_⟩
    unfold lkBox; unfold lkMaxSmallNat at hle
    have hbv : (((BitVec.ofNat 64 n <<< 1) ||| 1#64) >>> (1 : BitVec 64)) = BitVec.ofNat 64 n := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight,
        show (1 : BitVec 64).toNat = 1 from rfl]
      by_cases h63 : i < 63
      · have h1i : (1#64 : BitVec 64).getLsbD (1 + i) = false := by
          rw [BitVec.getLsbD_ofNat]
          simp only [show 1 + i < 64 by omega, decide_true, Bool.true_and]
          exact Nat.testBit_lt_two_pow (by have := Nat.le_self_pow (by omega : 1 + i ≠ 0) 2; omega)
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, show 1 + i < 64 by omega,
          decide_true, Bool.true_and, show ¬ (1 + i < 1) by omega, decide_false, Bool.not_false,
          h1i, Bool.or_false, show 1 + i - 1 = i by omega]
      · have hi63 : i = 63 := by omega
        subst hi63
        have hmsb : (BitVec.ofNat 64 n).getLsbD 63 = false := by
          rw [BitVec.getLsbD_ofNat]; simp only [show (63 : Nat) < 64 by decide, decide_true,
            Bool.true_and]; exact Nat.testBit_lt_two_pow (by omega)
        rw [show 1 + 63 = 64 from rfl, BitVec.getLsbD_of_ge _ 64 (by decide), hmsb]
    rw [hbv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · obtain ⟨hne, hns, hwf, R, hm⟩ := lkTwoZoneInv_open_heap hinv hHe
    have ⟨hlt31, hall31⟩ := hmpz.1 p e mpAlloc mpSize mpD limbs lcap hHe hpay
    rw [hpay] at hwf hm; dsimp only [LkObjPayload.atPtr, LkObjPayload.Wf] at hwf hm
    rw [ite_eq_right hdne] at hm; have hwfD := hwf.2.2.2.2 hdne
    exact Or.inr ⟨e.hdr.toWord, mpAlloc, mpSize, mpD, limbs, hne, isTaggedScalar_false_and1 hns,
      by rw [hdrTag_toWord, bv8_setWidth32_eq_ofNat htag]; rfl,
      bv32_sle_zero_false (by omega) (by omega), bv32_slt_false (by omega) hall31, hdne, hsz.symm,
      by omega, limbs_getLast_ne_zero hpos hlast, limbs_len1_gt_maxSmall hgt hval,
      ⟨_, by unfold lkMpzCell; framecalc using hm⟩, ⟨_, by framecalc using hm⟩, hval.symm⟩
  · obtain ⟨_, _, R, hm⟩ := lkTwoZoneInv_open_persist hinv hPp; have hlenP := hfits p po hPp
    have ⟨hleA, hall31⟩ := hmpz.2 p po mpAlloc mpSize mpD limbs pad hPp hml hbytes
    rw [hml] at hm; rw [hbytes] at hm hlenP; dsimp only at hm
    have hre : scalarToBytes i32 mpAlloc ++ scalarToBytes i32 mpSize ++ scalarToBytes i64 mpD ++ pad
        = scalarToBytes i32 mpAlloc ++ (scalarToBytes i32 mpSize ++ (scalarToBytes i64 mpD ++ pad))
        := by simp [List.append_assoc]
    rw [hre] at hm hlenP
    have h1 : (scalarToBytes i32 mpSize ++ (scalarToBytes i64 mpD ++ pad)).length ≤ 2 ^ 64 := by
      rw [List.length_append] at hlenP; omega
    have h2 : (scalarToBytes i64 mpD ++ pad).length ≤ 2 ^ 64 := by
      rw [List.length_append] at h1; omega
    rw [bytes_pop32 _ _ _ hlenP, bytes_pop32 _ _ _ h1, bytes_pop64 _ _ _ h2,
      show p + 8#64 + 4#64 = p + 12#64 by bv_omega,
      show p + 12#64 + 4#64 = p + 16#64 by bv_omega] at hm
    have hszNat : mpSize.toNat = limbs.length := by
      rw [hsz, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact Or.inr ⟨po.hdr.toWord, mpAlloc, mpSize, mpD, limbs, hne, isTaggedScalar_false_and1 hns,
      by rw [hdrTag_toWord, bv8_setWidth32_eq_ofNat htag]; rfl,
      bv32_sle_zero_false (by omega) (by omega), bv32_slt_false (by omega) hall31, hdne,
      hszNat.symm,
      by omega, limbs_getLast_ne_zero hpos hlast, limbs_len1_gt_maxSmall hgt hval,
      ⟨_, by unfold lkMpzCell; framecalc using hm⟩, ⟨_, by framecalc using hm⟩, hval.symm⟩

private theorem roBytes_to_cell64 {m : Mem 64} {a v : BitVec 64}
    (h : RoBytes m a (scalarToBytes i64 v)) : RoCell64 m a v := by
  rcases h with ⟨R, hm⟩; have h1 : (bytes a (scalarToBytes i64 v) ⋆ R) m := hm
  rw [bytes_scalarToBytes_i64_eq] at h1; exact ⟨R, h1⟩

private theorem roBytes_to_cell8 {m : Mem 64} {a : BitVec 64} {b : UInt8}
    (h : RoBytes m a [b]) : RoCell8 m a b.toBitVec := by
  simpa using roBytes_cell8 h (i := 0) (by simp) (by simp)

private theorem roBytes_split_i64_u8 {m : Mem 64} {a v : BitVec 64} {b : UInt8}
    (h : RoBytes m a (scalarToBytes i64 v ++ [b])) :
    RoCell64 m a v ∧ RoCell8 m (a + 8#64) b.toBitVec := by
  rcases h with ⟨R, hm⟩; have h1 : (bytes a (scalarToBytes i64 v ++ [b]) ⋆ R) m := hm
  have hlen : (scalarToBytes i64 v ++ [b]).length ≤ 2 ^ 64 := by
    rw [List.length_append, scalarToBytes_length]; show 8 + 1 ≤ 2 ^ 64; omega
  rw [bytes_pop64 a v [b] hlen] at h1
  exact ⟨⟨_, by framecalc using h1⟩, roBytes_to_cell8 ⟨_, by framecalc using h1⟩⟩

private theorem roArr0 {m : Mem 64} {p a : BitVec 64} {xs : List (BitVec 64)}
    (h : RoArray64 m (p + 8#64) (a :: xs)) : RoCell64 m (p + 8#64) a := by
  have := roArray64_cell64 h (i := 0) (by simp)
  rwa [show p + 8#64 + BitVec.ofNat 64 (0 * 8) = p + 8#64 by bv_omega] at this

private theorem roArr1 {m : Mem 64} {p a b : BitVec 64} {xs : List (BitVec 64)}
    (h : RoArray64 m (p + 8#64) (a :: b :: xs)) : RoCell64 m (p + 16#64) b := by
  have := roArray64_cell64 h (i := 1) (by simp)
  rwa [show p + 8#64 + BitVec.ofNat 64 (1 * 8) = p + 16#64 by bv_omega] at this

private theorem roArr2 {m : Mem 64} {p a b c : BitVec 64} {xs : List (BitVec 64)}
    (h : RoArray64 m (p + 8#64) (a :: b :: c :: xs)) : RoCell64 m (p + 24#64) c := by
  have := roArray64_cell64 h (i := 2) (by simp)
  rwa [show p + 8#64 + BitVec.ofNat 64 (2 * 8) = p + 24#64 by bv_omega] at this

private theorem roArr3 {m : Mem 64} {p a b c d : BitVec 64} {xs : List (BitVec 64)}
    (h : RoArray64 m (p + 8#64) (a :: b :: c :: d :: xs)) : RoCell64 m (p + 32#64) d := by
  have := roArray64_cell64 h (i := 3) (by simp)
  rwa [show p + 8#64 + BitVec.ofNat 64 (3 * 8) = p + 32#64 by bv_omega] at this

theorem lkName_realizes_to_roName {rt : BitVec 64} {H : LkHeapMap} {P : LkPersistMap} {m : Mem 64}
    (hinv : LkTwoZoneInv rt H P m) (hfits : LkPersistFits P) (hmpz : LkMpzSignedOk H P) :
    ∀ {nm : LkName} {p : BitVec 64}, nm.Realizes H P p → RoName m p (lkNameToRo nm)
  | .anonymous, _, hr => hr
  | .str pre s, p, ⟨pp, sp, hct, hpre, hs⟩ => by
    obtain ⟨hdr, hn, hv, ht, _, hcH, harr, hsc, _⟩ := lkTwoZoneCtor_ro hinv hfits hct
    have hcHsh := roBytes_to_cell64 hsc
    rw [show p + 8#64 + BitVec.ofNat 64 ([pp, sp].length * 8) = p + 24#64 by
      simp [List.length_cons]; bv_omega] at hcHsh
    exact ⟨hdr, pp, sp, hn, hv, ht, hcH, roArr0 harr, roArr1 harr, hcHsh,
      lkName_realizes_to_roName hinv hfits hmpz hpre, lkStringRealizes_to_roString hinv hfits hs⟩
  | .num pre n, p, ⟨pp, np, hct, hpre, hn⟩ => by
    obtain ⟨hdr, h0, hv, ht, _, hcH, harr, hsc, _⟩ := lkTwoZoneCtor_ro hinv hfits hct
    have hcHsh := roBytes_to_cell64 hsc
    rw [show p + 8#64 + BitVec.ofNat 64 ([pp, np].length * 8) = p + 24#64 by
      simp [List.length_cons]; bv_omega] at hcHsh
    exact ⟨hdr, pp, np, h0, hv, ht, hcH, roArr0 harr, roArr1 harr, hcHsh,
      lkName_realizes_to_roName hinv hfits hmpz hpre, lkNatTwoZone_to_roNat hinv hfits hmpz hn⟩

theorem lkLevel_realizes_to_roLevel {rt : BitVec 64} {H : LkHeapMap} {P : LkPersistMap} {m : Mem 64}
    (hinv : LkTwoZoneInv rt H P m) (hfits : LkPersistFits P) (hmpz : LkMpzSignedOk H P) :
    ∀ {lv : LkLevel} {p : BitVec 64}, lv.Realizes H P p → RoLevel m p (lkLevelToRo lv)
  | .zero, _, hr => hr
  | .succ _, _, ⟨up, hct, hu⟩ => by
    obtain ⟨hdr, hn, hv, ht, _, hcH, harr, _, _⟩ := lkTwoZoneCtor_ro hinv hfits hct
    exact ⟨hdr, up, hn, hv, ht, hcH, roArr0 harr, lkLevel_realizes_to_roLevel hinv hfits hmpz hu⟩
  | .max _ _, _, ⟨up, vp, hct, hu, hv⟩ | .imax _ _, _, ⟨up, vp, hct, hu, hv⟩ => by
    obtain ⟨hdr, hn, hv', ht, _, hcH, harr, _, _⟩ := lkTwoZoneCtor_ro hinv hfits hct
    exact ⟨hdr, up, vp, hn, hv', ht, hcH, roArr0 harr, roArr1 harr,
      lkLevel_realizes_to_roLevel hinv hfits hmpz hu,
      lkLevel_realizes_to_roLevel hinv hfits hmpz hv⟩
  | .param _, _, ⟨np, hct, hn⟩ | .mvar _, _, ⟨np, hct, hn⟩ => by
    obtain ⟨hdr, h0, hv, ht, _, hcH, harr, _, _⟩ := lkTwoZoneCtor_ro hinv hfits hct
    exact ⟨hdr, np, h0, hv, ht, hcH, roArr0 harr, lkName_realizes_to_roName hinv hfits hmpz hn⟩

theorem lkListName_realizes_to_roListName {rt : BitVec 64} {H : LkHeapMap} {P : LkPersistMap}
    {m : Mem 64} (hinv : LkTwoZoneInv rt H P m) (hfits : LkPersistFits P)
    (hmpz : LkMpzSignedOk H P) :
    ∀ {xs : List LkName} {p : BitVec 64},
      LkListRealizes H P (LkName.Realizes H P) xs p → RoListName m p (xs.map lkNameToRo)
  | [], _, hr => hr
  | _ :: _, _, ⟨hp, tp, hct, hx, hxs⟩ => by
    obtain ⟨hdr, hn, hv, ht, _, hcH, harr, _, _⟩ := lkTwoZoneCtor_ro hinv hfits hct
    exact ⟨hdr, hp, tp, hn, hv, ht, hcH, roArr0 harr, roArr1 harr,
      lkName_realizes_to_roName hinv hfits hmpz hx,
      lkListName_realizes_to_roListName hinv hfits hmpz hxs⟩

theorem lkListLevel_realizes_to_roListLevel {rt : BitVec 64} {H : LkHeapMap} {P : LkPersistMap}
    {m : Mem 64} (hinv : LkTwoZoneInv rt H P m) (hfits : LkPersistFits P)
    (hmpz : LkMpzSignedOk H P) :
    ∀ {xs : List LkLevel} {p : BitVec 64},
      LkListRealizes H P (LkLevel.Realizes H P) xs p → RoListLevel m p (xs.map lkLevelToRo)
  | [], _, hr => hr
  | _ :: _, _, ⟨hp, tp, hct, hx, hxs⟩ => by
    obtain ⟨hdr, hn, hv, ht, _, hcH, harr, _, _⟩ := lkTwoZoneCtor_ro hinv hfits hct
    exact ⟨hdr, hp, tp, hn, hv, ht, hcH, roArr0 harr, roArr1 harr,
      lkLevel_realizes_to_roLevel hinv hfits hmpz hx,
      lkListLevel_realizes_to_roListLevel hinv hfits hmpz hxs⟩

theorem lkLiteral_realizes_to_roLit {rt : BitVec 64} {H : LkHeapMap} {P : LkPersistMap} {m : Mem 64}
    (hinv : LkTwoZoneInv rt H P m) (hfits : LkPersistFits P) (hmpz : LkMpzSignedOk H P) :
    ∀ {l : LkLiteral} {p : BitVec 64}, l.Realizes H P p → RoLit m p (lkLitToRo l)
  | .natVal _, _, ⟨np, hct, hn⟩ => by
    obtain ⟨hdr, h0, hv, ht, _, hcH, harr, _, _⟩ := lkTwoZoneCtor_ro hinv hfits hct
    exact ⟨hdr, np, h0, hv, ht, hcH, roArr0 harr, lkNatTwoZone_to_roNat hinv hfits hmpz hn⟩
  | .strVal _, _, ⟨sp, hct, hs⟩ => by
    obtain ⟨hdr, h0, hv, ht, _, hcH, harr, _, _⟩ := lkTwoZoneCtor_ro hinv hfits hct
    exact ⟨hdr, sp, h0, hv, ht, hcH, roArr0 harr, lkStringRealizes_to_roString hinv hfits hs⟩

private theorem u8_toNat_toUInt8_toBitVec (b : BitVec 8) : b.toNat.toUInt8.toBitVec = b := by
  apply BitVec.eq_of_toNat_eq; rw [UInt8.toNat_toBitVec]
  show b.toNat % 256 = b.toNat; exact Nat.mod_eq_of_lt b.isLt

private theorem lkCtor_roExprHdr {m : Mem 64} {p hdr d : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} (hne : p ≠ 0#64) (hev : (p &&& 1#64) = 0#64)
    (htag : hdrTag hdr = BitVec.ofNat 32 tag) (hno : hdrNumObjs hdr = BitVec.ofNat 32 objs.length)
    (hcH : RoCell64 m p hdr) (hcD : RoCell64 m (p + 8#64 + BitVec.ofNat 64 (objs.length * 8)) d)
    (hnoLt : objs.length < 2 ^ 32) :
    RoExprHdr m p (BitVec.ofNat 32 tag) (BitVec.ofNat 32 objs.length) d := by
  refine ⟨hdr, hne, hev, htag, hno, hcH, ?_⟩
  have hsh : ((BitVec.ofNat 32 objs.length).setWidth 64 <<< (3 : BitVec 64)) =
      BitVec.ofNat 64 (objs.length * 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, show (3 : BitVec 64).toNat = 3 from rfl, Nat.mod_eq_of_lt hnoLt,
      Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  rwa [hsh]

theorem lkExpr_realizes_to_roExpr {rt : BitVec 64} {H : LkHeapMap} {P : LkPersistMap} {m : Mem 64}
    (hinv : LkTwoZoneInv rt H P m) (hfits : LkPersistFits P) (hmpz : LkMpzSignedOk H P) :
    ∀ {e : LkExpr} {p : BitVec 64}, e.Realizes H P p → RoExpr m p (lkExprToRo e)
  | .bvar _, _, ⟨ip, hct, hi, _⟩ => by
    obtain ⟨hdr, hn, hv, ht, ho, hcH, harr, hsc, _⟩ := lkTwoZoneCtor_ro hinv hfits hct
    exact ⟨ip, lkCtor_roExprHdr hn hv ht ho hcH (roBytes_to_cell64 hsc) (by simp), roArr0 harr,
      lkNatTwoZone_to_roNat hinv hfits hmpz hi⟩
  | .fvar _, _, ⟨np, hct, hid⟩ | .mvar _, _, ⟨np, hct, hid⟩ => by
    obtain ⟨hdr, hn, hv, ht, ho, hcH, harr, hsc, _⟩ := lkTwoZoneCtor_ro hinv hfits hct
    exact ⟨np, lkCtor_roExprHdr hn hv ht ho hcH (roBytes_to_cell64 hsc) (by simp), roArr0 harr,
      lkName_realizes_to_roName hinv hfits hmpz hid⟩
  | .sort _, _, ⟨up, hct, hu, _⟩ => by
    obtain ⟨hdr, hn, hv, ht, ho, hcH, harr, hsc, _⟩ := lkTwoZoneCtor_ro hinv hfits hct
    exact ⟨up, lkCtor_roExprHdr hn hv ht ho hcH (roBytes_to_cell64 hsc) (by simp), roArr0 harr,
      lkLevel_realizes_to_roLevel hinv hfits hmpz hu⟩
  | .const _ _, _, ⟨np, usp, hct, hnm, hus, _⟩ => by
    obtain ⟨hdr, hn, hv, ht, ho, hcH, harr, hsc, _⟩ := lkTwoZoneCtor_ro hinv hfits hct
    exact ⟨np, usp, lkCtor_roExprHdr hn hv ht ho hcH (roBytes_to_cell64 hsc) (by simp), roArr0 harr,
      roArr1 harr, lkName_realizes_to_roName hinv hfits hmpz hnm,
      lkListLevel_realizes_to_roListLevel hinv hfits hmpz hus⟩
  | .app _ _, _, ⟨fp, ap, hct, hf, ha⟩ => by
    obtain ⟨hdr, hn, hv, ht, ho, hcH, harr, hsc, _⟩ := lkTwoZoneCtor_ro hinv hfits hct
    exact ⟨fp, ap, lkCtor_roExprHdr hn hv ht ho hcH (roBytes_to_cell64 hsc) (by simp), roArr0 harr,
      roArr1 harr, lkExpr_realizes_to_roExpr hinv hfits hmpz hf,
      lkExpr_realizes_to_roExpr hinv hfits hmpz ha⟩
  | .lam _ _ _ _, p, ⟨np, tp, bp, hct, hnm, hty, hbd⟩
  | .forallE _ _ _ _, p, ⟨np, tp, bp, hct, hnm, hty, hbd⟩ => by
    obtain ⟨hdr, hn, hv, ht, ho, hcH, harr, hsc, _⟩ := lkTwoZoneCtor_ro hinv hfits hct
    obtain ⟨hcD, hcBi⟩ := roBytes_split_i64_u8 hsc
    rw [u8_toNat_toUInt8_toBitVec, show p + 8#64 + BitVec.ofNat 64 ([np, tp, bp].length * 8) +
      8#64 = p + 40#64 by simp [List.length_cons]; bv_omega] at hcBi
    exact ⟨np, tp, bp, lkCtor_roExprHdr hn hv ht ho hcH hcD (by simp), roArr0 harr, roArr1 harr,
      roArr2 harr, hcBi, lkName_realizes_to_roName hinv hfits hmpz hnm,
      lkExpr_realizes_to_roExpr hinv hfits hmpz hty, lkExpr_realizes_to_roExpr hinv hfits hmpz hbd⟩
  | .letE _ _ _ _ nd, p, ⟨np, tp, vp, bp, hct, hnm, hty, hval, hbd⟩ => by
    obtain ⟨hdr, hn, hv, ht, ho, hcH, harr, hsc, _⟩ := lkTwoZoneCtor_ro hinv hfits hct
    obtain ⟨hcD, hcNd⟩ := roBytes_split_i64_u8 hsc
    have hndEq : (if nd then (1 : UInt8) else 0).toBitVec = (if nd then 1#8 else 0#8) := by
      cases nd <;> rfl
    rw [hndEq, show p + 8#64 + BitVec.ofNat 64 ([np, tp, vp, bp].length * 8) + 8#64 = p + 48#64 by
      simp [List.length_cons]; bv_omega] at hcNd
    exact ⟨np, tp, vp, bp, lkCtor_roExprHdr hn hv ht ho hcH hcD (by simp), roArr0 harr, roArr1 harr,
      roArr2 harr, roArr3 harr, hcNd, lkName_realizes_to_roName hinv hfits hmpz hnm,
      lkExpr_realizes_to_roExpr hinv hfits hmpz hty, lkExpr_realizes_to_roExpr hinv hfits hmpz hval,
      lkExpr_realizes_to_roExpr hinv hfits hmpz hbd⟩
  | .lit _, _, ⟨lp, hct, hl⟩ => by
    obtain ⟨hdr, hn, hv, ht, ho, hcH, harr, hsc, _⟩ := lkTwoZoneCtor_ro hinv hfits hct
    exact ⟨lp, lkCtor_roExprHdr hn hv ht ho hcH (roBytes_to_cell64 hsc) (by simp), roArr0 harr,
      lkLiteral_realizes_to_roLit hinv hfits hmpz hl⟩
  | .mdata _ _, _, ⟨mp, ep, hct, _, hin⟩ => by
    obtain ⟨hdr, hn, hv, ht, ho, hcH, harr, hsc, _⟩ := lkTwoZoneCtor_ro hinv hfits hct
    exact ⟨ep, mp, lkCtor_roExprHdr hn hv ht ho hcH (roBytes_to_cell64 hsc) (by simp), roArr0 harr,
      roArr1 harr, lkExpr_realizes_to_roExpr hinv hfits hmpz hin⟩
  | .proj _ _ _, _, ⟨sp, ip, ep, hct, hsn, hidx, hst⟩ => by
    obtain ⟨hdr, hn, hv, ht, ho, hcH, harr, hsc, _⟩ := lkTwoZoneCtor_ro hinv hfits hct
    exact ⟨sp, ip, ep, lkCtor_roExprHdr hn hv ht ho hcH (roBytes_to_cell64 hsc) (by simp),
      roArr0 harr, roArr1 harr, roArr2 harr, lkName_realizes_to_roName hinv hfits hmpz hsn,
      lkNatTwoZone_to_roNat hinv hfits hmpz hidx, lkExpr_realizes_to_roExpr hinv hfits hmpz hst⟩

theorem lkConstantVal_realizes_to_roConstValRep {rt : BitVec 64} {H : LkHeapMap}
    {P : LkPersistMap} {m : Mem 64} {cv : LkConstantVal} {p : BitVec 64}
    (hinv : LkTwoZoneInv rt H P m) (hfits : LkPersistFits P) (hmpz : LkMpzSignedOk H P)
    (hr : cv.Realizes H P p) : RoConstValRep m p (lkConstValToRo cv) := by
  rcases cv with ⟨nm, lps, ty⟩; rcases hr with ⟨np, lp, tp, hct, hnm, hlps, hty⟩
  obtain ⟨_, hne, hev, _, _, _, harr, _, _⟩ := lkTwoZoneCtor_ro hinv hfits hct
  exact ⟨np, lp, tp, hne, hev, roArr0 harr, roArr1 harr, roArr2 harr,
    lkName_realizes_to_roName hinv hfits hmpz hnm,
    lkListName_realizes_to_roListName hinv hfits hmpz hlps,
    lkExpr_realizes_to_roExpr hinv hfits hmpz hty⟩

theorem lkConstInfo_axInfo_realizes_to_roConstInfo {rt : BitVec 64} {H : LkHeapMap}
    {P : LkPersistMap} {m : Mem 64} {av : LkAxiomVal} {ciO : BitVec 64}
    (hinv : LkTwoZoneInv rt H P m) (hfits : LkPersistFits P) (hmpz : LkMpzSignedOk H P)
    (hr : (LkConstInfo.axInfo av).Realizes H P ciO) :
    RoConstInfo m ciO (.axInfo (lkConstValToRo av.toConstantVal) (if av.isUnsafe then 1#8 else 0#8))
    := by
  rcases av with ⟨cv, isU⟩; rcases hr with ⟨vp, hct0, ⟨cvp, hctV, hcv⟩⟩
  obtain ⟨hdr, hne, hev, htag, _, hcH, harr0, _, _⟩ := lkTwoZoneCtor_ro hinv hfits hct0
  obtain ⟨_, hneV, hevV, _, _, _, harrV, hscV, _⟩ := lkTwoZoneCtor_ro hinv hfits hctV
  have hiuC := roBytes_to_cell8 hscV
  have hiuEq : (if isU then (1 : UInt8) else 0).toBitVec = (if isU then 1#8 else 0#8) := by
    cases isU <;> rfl
  rw [hiuEq, show vp + 8#64 + BitVec.ofNat 64 ([cvp].length * 8) = vp + 16#64 by
    simp [List.length_cons]; bv_omega] at hiuC
  exact ⟨hdr, vp, cvp, hne, hev, htag, hneV, hevV, hcH, roArr0 harr0, roArr0 harrV, hiuC,
    lkConstantVal_realizes_to_roConstValRep hinv hfits hmpz hcv⟩

theorem lkConstInfo_nonAx_roHdr {rt : BitVec 64} {H : LkHeapMap} {P : LkPersistMap}
    {m : Mem 64} {ci : LkConstInfo} {ciO : BitVec 64}
    (hinv : LkTwoZoneInv rt H P m) (hfits : LkPersistFits P)
    (hnotAx : ∀ av, ci ≠ .axInfo av) (hr : ci.Realizes H P ciO) :
    ∃ hdr : BitVec 64,
      ciO ≠ 0#64 ∧ (ciO &&& 1#64) = 0#64 ∧ hdrTag hdr ≠ 0#32 ∧ RoCell64 m ciO hdr := by
  cases ci with
  | axInfo av => exact absurd rfl (hnotAx av)
  | defnInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ | inductInfo _ | ctorInfo _ | recInfo _ =>
    rcases hr with ⟨_, hct, _⟩
    obtain ⟨hdr, hne, hev, htag, _, hcH, _, _, _⟩ := lkTwoZoneCtor_ro hinv hfits hct
    exact ⟨hdr, hne, hev, by rw [htag]; decide, hcH⟩

end

/-! ## 4. `#assert_std3` Audit Bundle -/

private theorem univCanonAxiomsWpBase_std3_bundle : True := by
  let _ := @roBvarIdx; let _ := @roNameIsStr1Pure; let _ := @roNameIsStr2Pure
  let _ := @roLvlIsOnePure; let _ := @roLvlIsParamPure; let _ := @roLvlIsMaxOneParamPure
  let _ := @roExprIsBvarPure; let _ := @roExprIsSortZeroPure; let _ := @roExprIsSortParamPure
  let _ := @roExprIsConst0Pure; let _ := @roExprIsConst1LvlPure; let _ := @roExprIsQuotMkAppPure
  let _ := @roCheckPropextTypePure; let _ := @roCheckChoiceTypePure
  let _ := @roCheckQuotSoundRetPure; let _ := @roCheckQuotSoundTypePure
  let _ := @roConstInfoIsCanonStd3Axiom; let _ := @LkExprIsPropextType; let _ := @LkExprIsChoiceType
  let _ := @LkExprIsQuotSoundType; let _ := @LkAxiomIsCanonStd3; let _ := @lkNameToRo
  let _ := @lkLevelToRo; let _ := @lkLitToRo; let _ := @lkExprToRo; let _ := @lkConstValToRo
  let _ := @lkNameToRo_inj; let _ := @lkNameToRo_eq_anon_iff
  let _ := @roCheckPropextTypePure_lkExprToRo_iff; let _ := @roCheckChoiceTypePure_lkExprToRo_iff
  let _ := @roCheckQuotSoundTypePure_lkExprToRo_iff
  let _ := @roConstInfoIsCanonStd3Axiom_lkAxiomVal_iff; let _ := @lkExprIsPropextType_trExprS_eq
  let _ := @lkExprIsChoiceType_trExprS_eq; let _ := @lkExprIsQuotSoundType_trExprS_eq
  let _ := @lkAxiomIsCanonStd3_implies_std3DeclPolicy; let _ := @LkPersistFits
  let _ := @LkMpzSignedOk; let _ := @lkPersistFits_empty; let _ := @lkTwoZoneCtor_ro
  let _ := @lkStringRealizes_to_roString; let _ := @lkNatTwoZone_to_roNat
  let _ := @lkName_realizes_to_roName; let _ := @lkLevel_realizes_to_roLevel
  let _ := @lkListName_realizes_to_roListName; let _ := @lkListLevel_realizes_to_roListLevel
  let _ := @lkLiteral_realizes_to_roLit; let _ := @lkExpr_realizes_to_roExpr
  let _ := @lkConstantVal_realizes_to_roConstValRep
  let _ := @lkConstInfo_axInfo_realizes_to_roConstInfo; let _ := @lkConstInfo_nonAx_roHdr
  trivial

#assert_std3 univCanonAxiomsWpBase_std3_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCanonAxiomsWpBase
