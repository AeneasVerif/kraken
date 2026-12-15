/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Spec.Cert
public import LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
public import LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
public import LeanQbe.T.Logic.MemLemmas
public import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import Kraken.Separation

/-!
# Wave 4f Track 4f-B Shared Concrete Helpers & Pure 5-Decl CIC Fixtures

Shared concrete `Mem 64` builder primitives (`put64`, `put32`, `put8`, `putHdr`, `putBytes`) and
pure concrete `LkDecl`/`LkEnv`/`Spec.VEnv` fixtures (`False`, `True`, `Bool`, `idBool`, `true_ok`)
used by `Lk4fDeclIndCicTest` and `Lk4fDeclIndCicTest2` (keeping every test file cleanly `< 2500`
LOC, `<= std3`, `0` ISA imports).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.Lk4fDeclIndCicTest

open LeanQbe.T LeanQbe.T.Rep
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open scoped LeanQbe.T.FC

public section

abbrev CicEnv := LeanQbe.T.Examples.LeanKernel.Spec.VEnv
abbrev cicEmpty : CicEnv := LeanQbe.T.Examples.LeanKernel.Spec.VEnv.empty

/-! ## 1. Concrete `Mem 64` Builder Primitives -/

theorem put64 {a : BitVec 64} (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region a 8 ⋆ R) m) : ∃ m', (cell64 a v ⋆ R) m' :=
  let ⟨_, h0⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx) h)
  ⟨_, (store_cell64 v h0).2⟩

theorem put32 {a : BitVec 64} (v : BitVec 32) {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region a 4 ⋆ R) m) : ∃ m', (cell (t := i32) a v ⋆ R) m' :=
  let ⟨_, h0⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 4) hx) h)
  ⟨_, (store_cell (t := i32) v (by decide) h0).2⟩

theorem put8 {a : BitVec 64} (v : BitVec 8) {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region a 1 ⋆ R) m) : ∃ m', (cell (t := i8) a v ⋆ R) m' :=
  let ⟨_, h0⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 1) hx) h)
  ⟨_, (store_cell (t := i8) v (by decide) h0).2⟩

theorem putHdr {a : BitVec 64} (hdr : LeanObjHdr) {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region a 8 ⋆ R) m) : ∃ m', (LeanObjHdr.bytesRep.atPtr a hdr ⋆ R) m' :=
  let ⟨m', hm'⟩ := put64 hdr.toWord h; ⟨m', by rwa [LeanObjHdr.bytesRep_atPtr_eq_cell64]⟩

theorem putBytes {a : BitVec 64} (bs : List UInt8) (hfit : bs.length ≤ 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64} (h : (region a bs.length ⋆ R) m) :
    ∃ m', (bytes a bs ⋆ R) m' := by
  induction bs generalizing a R m with
  | nil =>
    rw [List.length_nil, region_zero, eq_nil_At a] at h
    exact ⟨m, by simpa [bytes] using h⟩
  | cons b rest ih =>
    simp only [List.length_cons] at hfit h
    rw [show rest.length + 1 = 1 + rest.length by omega,
      region_split (a := a) (n1 := 1) (n2 := rest.length) (by omega)] at h
    obtain ⟨m1, hm1⟩ := put8 b.toBitVec
      (show (region a 1 ⋆ (region (a + 1#64) rest.length ⋆ R)) m by framecalc using h)
    obtain ⟨m2, hm2⟩ := ih (a := a + 1#64) (by omega)
      (show (region (a + 1#64) rest.length ⋆ (cell (t := i8) a b.toBitVec ⋆ R)) m1 by
        framecalc using hm1)
    refine ⟨m2, ?_⟩
    have hb1 : bytes a [b] = cell (t := i8) a b.toBitVec := by
      funext mf; unfold bytes cell; dsimp only [Ty.size, Ty.bytes, toBits, scalarToBytes]
      have hto : ∀ n : Fin 256,
          Int.toBytes 1 (BitVec.setWidth 8 (BitVec.ofFin (w := 8) n)).toInt =
            [UInt8.ofBitVec (BitVec.ofFin (w := 8) n)] := by decide +kernel
      cases b with | ofBitVec bv => cases bv with | ofFin n =>
        exact (congrArg (fun l => l.At a = mf) (hto n)).symm
    have hsp : bytes a (b :: rest) = (bytes a [b] ⋆ bytes (a + 1#64) rest) := by
      simpa [bytes] using Mem.At_append_sep [b] rest a (by simp; omega)
    rw [hsp, hb1]; framecalc using hm2

/-! ## 2. Pure 5-Declaration Concrete Fixtures (`False`, `True`, `Bool`, `idBool`, `true_ok`) -/

@[expose] def nvNmFalse : LkName := lkStrName1 "False"
@[expose] def nvNmFalseRec : LkName := vNameToLkName vNameFalse.mkRec
@[expose] def nvNmTrue : LkName := lkStrName1 "True"
@[expose] def nvNmTrueIntro : LkName := lkStrName2 "True" "intro"
@[expose] def nvNmTrueRec : LkName := vNameToLkName vNameTrue.mkRec
@[expose] def nvNmBool : LkName := lkStrName1 "Bool"
@[expose] def nvNmBoolFalse : LkName := lkStrName2 "Bool" "false"
@[expose] def nvNmBoolTrue : LkName := lkStrName2 "Bool" "true"
@[expose] def nvNmBoolRec : LkName := vNameToLkName vNameBool.mkRec
@[expose] def nvNmIdBool : LkName := lkStrName1 "idBool"
@[expose] def nvNmTrueOk : LkName := lkStrName1 "true_ok"
@[expose] def nvNmU : LkName := lkStrName1 "u"
@[expose] def nvNmM : LkName := lkStrName1 "m"
@[expose] def nvNmT : LkName := lkStrName1 "t"
@[expose] def nvNmB : LkName := lkStrName1 "b"
@[expose] def vNameIdBool : VName := VName.mkStr1 "idBool"
@[expose] def vNameTrueOk : VName := VName.mkStr1 "true_ok"

-- 1. `inductive False : Prop`
@[expose] def nvLkFalseType : LkInductiveType :=
  { name := nvNmFalse, type := .sort .zero, ctors := [], hasLargeElim := true }
@[expose] def nvLkFalseRecExpr : LkExpr :=
  .forallE nvNmM (.forallE nvNmT (.const nvNmFalse []) (.sort (.param nvNmU)) .default)
    (.forallE nvNmT (.const nvNmFalse []) (.app (.bvar 1) (.bvar 0)) .default) .implicit
@[expose] def nvLkFalseIndVal : LkInductiveVal :=
  { toConstantVal := ⟨nvNmFalse, [], .sort .zero⟩, numParams := 0, numIndices := 0
  , all := [nvNmFalse], ctors := [], numNested := 0, isRec := false, isUnsafe := false
  , hasLargeElim := true, isReflexive := false }
@[expose] def nvLkFalseRecVal : LkRecursorVal :=
  { toConstantVal := ⟨nvNmFalseRec, [nvNmU], nvLkFalseRecExpr⟩, all := [nvNmFalse]
  , numParams := 0, numIndices := 0, numMotives := 1, numMinors := 0, rules := []
  , k := false, isUnsafe := false }

-- 2. `inductive True : Prop | intro`
@[expose] def nvLkTrueCtor : LkConstructor := { name := nvNmTrueIntro, type := .const nvNmTrue [] }
@[expose] def nvLkTrueType : LkInductiveType :=
  { name := nvNmTrue, type := .sort .zero, ctors := [nvLkTrueCtor], isK := true
  , hasLargeElim := true }
@[expose] def nvLkTrueRecExpr : LkExpr :=
  .forallE nvNmM (.forallE nvNmT (.const nvNmTrue []) (.sort (.param nvNmU)) .default)
    (.forallE nvNmT (.app (.bvar 0) (.const nvNmTrueIntro []))
      (.forallE nvNmT (.const nvNmTrue []) (.app (.bvar 2) (.bvar 0)) .default) .default) .implicit
@[expose] def nvLkTrueRecRhs : LkExpr :=
  .lam nvNmM (.forallE nvNmT (.const nvNmTrue []) (.sort (.param nvNmU)) .default)
    (.lam nvNmT (.app (.bvar 0) (.const nvNmTrueIntro [])) (.bvar 0) .default) .implicit
@[expose] def nvLkTrueIndVal : LkInductiveVal :=
  { toConstantVal := ⟨nvNmTrue, [], .sort .zero⟩, numParams := 0, numIndices := 0
  , all := [nvNmTrue], ctors := [nvNmTrueIntro], numNested := 0, isRec := false, isUnsafe := false
  , isK := true, hasLargeElim := true, isReflexive := false }
@[expose] def nvLkTrueCtorVal : LkConstructorVal :=
  { toConstantVal := ⟨nvNmTrueIntro, [], .const nvNmTrue []⟩, induct := nvNmTrue, cidx := 0
  , numParams := 0, numFields := 0, isUnsafe := false }
@[expose] def nvLkTrueRecVal : LkRecursorVal :=
  { toConstantVal := ⟨nvNmTrueRec, [nvNmU], nvLkTrueRecExpr⟩, all := [nvNmTrue]
  , numParams := 0, numIndices := 0, numMotives := 1, numMinors := 1
  , rules := [⟨nvNmTrueIntro, 0, nvLkTrueRecRhs⟩], k := true, isUnsafe := false }

-- 3. `inductive Bool : Type | false | true`
@[expose] def nvLkBoolFalseCtor : LkConstructor :=
  { name := nvNmBoolFalse, type := .const nvNmBool [] }
@[expose] def nvLkBoolTrueCtor : LkConstructor :=
  { name := nvNmBoolTrue, type := .const nvNmBool [] }
@[expose] def nvLkBoolType : LkInductiveType :=
  { name := nvNmBool, type := .sort (.succ .zero), ctors := [nvLkBoolFalseCtor, nvLkBoolTrueCtor]
  , hasLargeElim := true }
@[expose] def nvLkBoolRecExpr : LkExpr :=
  .forallE nvNmM (.forallE nvNmT (.const nvNmBool []) (.sort (.param nvNmU)) .default)
    (.forallE nvNmT (.app (.bvar 0) (.const nvNmBoolFalse []))
      (.forallE nvNmT (.app (.bvar 1) (.const nvNmBoolTrue []))
        (.forallE nvNmT (.const nvNmBool []) (.app (.bvar 3) (.bvar 0)) .default) .default)
      .default) .implicit
@[expose] def nvLkBoolRuleRhs (bv : Nat) : LkExpr :=
  .lam nvNmM (.forallE nvNmT (.const nvNmBool []) (.sort (.param nvNmU)) .default)
    (.lam nvNmT (.app (.bvar 0) (.const nvNmBoolFalse []))
      (.lam nvNmT (.app (.bvar 1) (.const nvNmBoolTrue [])) (.bvar bv) .default) .default) .implicit
@[expose] def nvLkBoolIndVal : LkInductiveVal :=
  { toConstantVal := ⟨nvNmBool, [], .sort (.succ .zero)⟩, numParams := 0, numIndices := 0
  , all := [nvNmBool], ctors := [nvNmBoolFalse, nvNmBoolTrue], numNested := 0, isRec := false
  , isUnsafe := false, hasLargeElim := true, isReflexive := false }
@[expose] def nvLkBoolFalseVal : LkConstructorVal :=
  { toConstantVal := ⟨nvNmBoolFalse, [], .const nvNmBool []⟩, induct := nvNmBool, cidx := 0
  , numParams := 0, numFields := 0, isUnsafe := false }
@[expose] def nvLkBoolTrueVal : LkConstructorVal :=
  { toConstantVal := ⟨nvNmBoolTrue, [], .const nvNmBool []⟩, induct := nvNmBool, cidx := 1
  , numParams := 0, numFields := 0, isUnsafe := false }
@[expose] def nvLkBoolRecVal : LkRecursorVal :=
  { toConstantVal := ⟨nvNmBoolRec, [nvNmU], nvLkBoolRecExpr⟩, all := [nvNmBool]
  , numParams := 0, numIndices := 0, numMotives := 1, numMinors := 2
  , rules := [⟨nvNmBoolFalse, 0, nvLkBoolRuleRhs 1⟩, ⟨nvNmBoolTrue, 0, nvLkBoolRuleRhs 0⟩]
  , k := false, isUnsafe := false }

-- 4. `def idBool : Bool → Bool := fun (b : Bool) => b` & 5. `thm true_ok : True := True.intro`
@[expose] def nvLkIdBoolTy : LkExpr :=
  .forallE nvNmB (.const nvNmBool []) (.const nvNmBool []) .default
@[expose] def nvLkIdBoolValExpr : LkExpr := .lam nvNmB (.const nvNmBool []) (.bvar 0) .default
@[expose] def nvLkIdBoolDefn : LkDefinitionVal :=
  { toConstantVal := ⟨nvNmIdBool, [], nvLkIdBoolTy⟩, value := nvLkIdBoolValExpr
  , hints := .regularHint 1#32, safety := .safeDef, all := [nvNmIdBool] }
@[expose] def nvVIdBoolTy : VExpr := .forallE (.const vNameBool []) (.const vNameBool [])
@[expose] def nvVIdBoolVal : VExpr := .lam (.const vNameBool []) (.bvar 0)
@[expose] def nvLkTrueOkThm : LkTheoremVal :=
  { toConstantVal := ⟨nvNmTrueOk, [], .const nvNmTrue []⟩, value := .const nvNmTrueIntro []
  , all := [nvNmTrueOk] }

-- Concrete 5-step `LkEnv` chain from empty `{}`:
@[expose] def nvLkEnv1 : LkEnv :=
  { constants := [(nvNmFalse, .inductInfo nvLkFalseIndVal),
                  (nvNmFalseRec, .recInfo nvLkFalseRecVal)]
  , quotInit := false, trustLevel := 0 }
@[expose] def nvLkEnv2 : LkEnv :=
  { constants := (nvNmTrue, .inductInfo nvLkTrueIndVal) ::
      (nvNmTrueIntro, .ctorInfo nvLkTrueCtorVal) ::
      (nvNmTrueRec, .recInfo nvLkTrueRecVal) :: nvLkEnv1.constants
  , quotInit := false, trustLevel := 0 }
@[expose] def nvLkEnv3 : LkEnv :=
  { constants := (nvNmBool, .inductInfo nvLkBoolIndVal) ::
      (nvNmBoolFalse, .ctorInfo nvLkBoolFalseVal) ::
      (nvNmBoolTrue, .ctorInfo nvLkBoolTrueVal) ::
      (nvNmBoolRec, .recInfo nvLkBoolRecVal) :: nvLkEnv2.constants
  , quotInit := false, trustLevel := 0 }
@[expose] def nvLkEnv4 : LkEnv :=
  { constants := (nvNmIdBool, .defnInfo nvLkIdBoolDefn) :: nvLkEnv3.constants
  , quotInit := false, trustLevel := 0 }
@[expose] def nvLkEnv5 : LkEnv :=
  { constants := (nvNmTrueOk, .thmInfo nvLkTrueOkThm) :: nvLkEnv4.constants
  , quotInit := false, trustLevel := 0 }
@[expose] def nvDecl1 : LkDecl := .inductDecl [] 0 [nvLkFalseType] false
@[expose] def nvDecl2 : LkDecl := .inductDecl [] 0 [nvLkTrueType] false
@[expose] def nvDecl3 : LkDecl := .inductDecl [] 0 [nvLkBoolType] false
@[expose] def nvDecl4 : LkDecl := .defnDecl nvLkIdBoolDefn
@[expose] def nvDecl5 : LkDecl := .thmDecl nvLkTrueOkThm

theorem idBool_utf8 : "idBool".toUTF8.toList = [105, 100, 66, 111, 111, 108] := by decide +kernel
theorem trueOk_utf8 : "true_ok".toUTF8.toList = [116, 114, 117, 101, 95, 111, 107] := by
  decide +kernel

theorem root_ne {a b : VName} {sa sb : String}
    (ha : vNameRoot a = some sa.toUTF8.toList) (hb : vNameRoot b = some sb.toUTF8.toList)
    (hne : sa ≠ sb) : a ≠ b := fun h => by
  subst h; rw [ha] at hb; injection hb with hs; exact hne (String.toUTF8_toList_inj hs)

theorem lk_ne_root {a b : LkName} {sa sb : String}
    (ha : vNameRoot (lkNameToVName a) = some sa.toUTF8.toList)
    (hb : vNameRoot (lkNameToVName b) = some sb.toUTF8.toList) (hne : sa ≠ sb) :
    (a == b) = false :=
  beq_eq_false_iff_ne.mpr fun h => root_ne ha hb hne (congrArg lkNameToVName h)

theorem root_of_mem_false {nm : VName} (h : nm ∈ vFalseDecl.allDeclaredNames) :
    vNameRoot nm = some "False".toUTF8.toList := by
  simp only [VInductDecl.allDeclaredNames, vFalseDecl, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> rfl

theorem root_of_mem_true {nm : VName} (h : nm ∈ vTrueDecl.allDeclaredNames) :
    vNameRoot nm = some "True".toUTF8.toList := by
  simp only [VInductDecl.allDeclaredNames, vTrueDecl, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> rfl

theorem root_of_mem_bool {nm : VName} (h : nm ∈ vBoolDecl.allDeclaredNames) :
    vNameRoot nm = some "Bool".toUTF8.toList := by
  simp only [VInductDecl.allDeclaredNames, vBoolDecl, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> rfl

theorem hooks_of_nonstd_root {d : VDecl} {s : String}
    (hrt : ∀ nm ∈ declDeclaredNames d, vNameRoot nm = some s.toUTF8.toList)
    (h1 : s ≠ "Eq") (h2 : s ≠ "Iff") (h3 : s ≠ "Nonempty") (h4 : s ≠ "Quot") (h5 : s ≠ "False") :
    RespectsStdHooks d :=
  ⟨fun hm => False.elim (root_ne (hrt _ hm) rfl h1 rfl),
   fun hm => False.elim (root_ne (hrt _ hm) rfl h2 rfl),
   fun hm => False.elim (root_ne (hrt _ hm) rfl h3 rfl),
   fun hm => False.elim (root_ne (hrt _ hm) rfl h4 rfl),
   fun hm => False.elim (root_ne (hrt _ hm) rfl h4 rfl),
   fun hm => False.elim (root_ne (hrt _ hm) rfl h5 rfl)⟩

theorem nv_false_wf : vFalseDecl.WF cicEmpty := by
  refine ⟨by decide, trivial, ?_, fun _ _ => rfl, .nil, ?_, ?_, ?_, ?_,
    VInductDecl.synthClosed_of_bool (by decide)⟩
  · simp [VInductDecl.allDeclaredNames, vFalseDecl]
    exact VName.mkStr1_ne_mkStr2 "False" "False" "rec"
  · intro it hit; simp [vFalseDecl] at hit; subst hit; exact .nil
  · intro it hit _ hc; simp [vFalseDecl] at hit; subst hit; cases hc
  · exact ⟨fun _ => Or.inr trivial, fun _ => rfl⟩
  · exact ⟨(fun h => nomatch h), fun ⟨_, hc⟩ => nomatch hc⟩

theorem nv_false_wfb : InductWFB (fun k => k ≤ 8) VBudget.empty cicEmpty vFalseDecl
    (fun _ => True) := by
  refine ⟨nv_false_wf, fun us hlen _ => ?_⟩
  have hnil := List.eq_nil_of_length_eq_zero hlen; subst hnil
  exact ⟨by simp [vFalseDecl, VLevel.eval], .nil,
    fun it hit => by simp [vFalseDecl] at hit; subst hit; exact .nil,
    fun it hit _ hc => by simp [vFalseDecl] at hit; subst hit; cases hc⟩

theorem nv_false_hooks : RespectsStdHooks (.induct vFalseDecl) :=
  ⟨fun hm => False.elim (root_ne (root_of_mem_false hm) rfl (by decide) rfl),
   fun hm => False.elim (root_ne (root_of_mem_false hm) rfl (by decide) rfl),
   fun hm => False.elim (root_ne (root_of_mem_false hm) rfl (by decide) rfl),
   fun hm => False.elim (root_ne (root_of_mem_false hm) rfl (by decide) rfl),
   fun hm => False.elim (root_ne (root_of_mem_false hm) rfl (by decide) rfl), fun _ => rfl⟩

theorem nv_true_wf {env : CicEnv} (hal : EnvFreshAligned nvLkEnv1 env) :
    vTrueDecl.WF env := by
  have hFr : ∀ nm ∈ vTrueDecl.allDeclaredNames, env.constants nm = none := by
    intro nm hnm
    have hF : ∀ s : LkName, vNameRoot (lkNameToVName s) = some "True".toUTF8.toList →
        nvLkEnv1.find? s = none := fun s hs => by
      simp [nvLkEnv1, LkEnv.find?, lk_ne_root (a := nvNmFalse) rfl hs (by decide),
        lk_ne_root (a := nvNmFalseRec) rfl hs (by decide)]
    simp [VInductDecl.allDeclaredNames, vTrueDecl] at hnm
    rcases hnm with rfl | rfl | rfl
    · exact hal nvNmTrue (hF nvNmTrue rfl)
    · exact hal nvNmTrueIntro (hF nvNmTrueIntro rfl)
    · exact hal nvNmTrueRec (hF nvNmTrueRec rfl)
  refine ⟨by decide, trivial, ?_, hFr, .nil, ?_, ?_, ?_, ?_,
    VInductDecl.synthClosed_of_bool (by decide)⟩
  · simp [VInductDecl.allDeclaredNames, vTrueDecl]
    exact ⟨⟨VName.mkStr1_ne_mkStr2 "True" "True" "intro",
            VName.mkStr1_ne_mkStr2 "True" "True" "rec"⟩,
           VName.mkStr2_ne_of_snd_ne (by decide)⟩
  · intro it hit; simp [vTrueDecl] at hit; subst hit; exact .nil
  · intro it hit c hc; simp [vTrueDecl] at hit; subst hit; simp at hc; subst hc
    exact ⟨.nil, (fun _ h => nomatch h), .nil⟩
  · exact ⟨fun _ => Or.inr (fun _ hi => nomatch hi), fun _ => rfl⟩
  · exact ⟨fun _ => ⟨VLevel.isZero_zero, rfl⟩, fun _ => rfl⟩

theorem nv_true_wfb {bud : VBudget} {env : CicEnv} (hal : EnvFreshAligned nvLkEnv1 env) :
    InductWFB (fun k => k ≤ 8) bud env vTrueDecl (fun _ => True) := by
  refine ⟨nv_true_wf hal, fun us hlen _ => ?_⟩
  have hnil := List.eq_nil_of_length_eq_zero hlen; subst hnil
  exact ⟨by simp [vTrueDecl, VLevel.eval], .nil,
    fun it hit => by simp [vTrueDecl] at hit; subst hit; exact .nil,
    fun it hit c hc => by
      simp [vTrueDecl] at hit; subst hit; simp at hc; subst hc; exact ⟨.nil, .nil⟩⟩

theorem nv_true_hooks : RespectsStdHooks (.induct vTrueDecl) :=
  hooks_of_nonstd_root (fun _ hm => root_of_mem_true hm)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem nv_bool_wf {env : CicEnv} (hal : EnvFreshAligned nvLkEnv2 env) :
    vBoolDecl.WF env := by
  have hFr : ∀ nm ∈ vBoolDecl.allDeclaredNames, env.constants nm = none := by
    intro nm hnm
    have hF : ∀ s : LkName, vNameRoot (lkNameToVName s) = some "Bool".toUTF8.toList →
        nvLkEnv2.find? s = none := fun s hs => by
      simp [nvLkEnv2, nvLkEnv1, LkEnv.find?, lk_ne_root (a := nvNmTrue) rfl hs (by decide),
        lk_ne_root (a := nvNmTrueIntro) rfl hs (by decide),
        lk_ne_root (a := nvNmTrueRec) rfl hs (by decide),
        lk_ne_root (a := nvNmFalse) rfl hs (by decide),
        lk_ne_root (a := nvNmFalseRec) rfl hs (by decide)]
    simp [VInductDecl.allDeclaredNames, vBoolDecl] at hnm
    rcases hnm with rfl | rfl | rfl | rfl
    · exact hal nvNmBool (hF nvNmBool rfl)
    · exact hal nvNmBoolFalse (hF nvNmBoolFalse rfl)
    · exact hal nvNmBoolTrue (hF nvNmBoolTrue rfl)
    · exact hal nvNmBoolRec (hF nvNmBoolRec rfl)
  refine ⟨by decide, trivial, ?_, hFr, .nil, ?_, ?_, ?_, ?_,
    VInductDecl.synthClosed_of_bool (by decide)⟩
  · simp [VInductDecl.allDeclaredNames, vBoolDecl]
    exact ⟨⟨VName.mkStr1_ne_mkStr2 "Bool" "Bool" "false",
            VName.mkStr1_ne_mkStr2 "Bool" "Bool" "true",
            VName.mkStr1_ne_mkStr2 "Bool" "Bool" "rec"⟩,
           ⟨VName.mkStr2_ne_of_snd_ne (by decide), VName.mkStr2_ne_of_snd_ne (by decide)⟩,
           VName.mkStr2_ne_of_snd_ne (by decide)⟩
  · intro it hit; simp [vBoolDecl] at hit; subst hit; exact .nil
  · intro it hit c hc; simp [vBoolDecl] at hit; subst hit; simp at hc
    rcases hc with rfl | rfl <;> exact ⟨.nil, (fun _ h => nomatch h), .nil⟩
  · exact ⟨fun _ => Or.inl (fun _ => Nat.zero_lt_one), fun _ => rfl⟩
  · exact ⟨(fun h => nomatch h), fun ⟨hz, _⟩ => by have h0 := hz (fun _ => 0); cases h0⟩

theorem nv_bool_wfb {bud : VBudget} {env : CicEnv} (hal : EnvFreshAligned nvLkEnv2 env) :
    InductWFB (fun k => k ≤ 8) bud env vBoolDecl (fun _ => True) := by
  refine ⟨nv_bool_wf hal, fun us hlen _ => ?_⟩
  have hnil := List.eq_nil_of_length_eq_zero hlen; subst hnil
  exact ⟨by simp [vBoolDecl, VLevel.eval], .nil,
    fun it hit => by simp [vBoolDecl] at hit; subst hit; exact .nil,
    fun it hit c hc => by
      simp [vBoolDecl] at hit; subst hit; simp at hc
      rcases hc with rfl | rfl <;> exact ⟨.nil, .nil⟩⟩

theorem nv_bool_hooks : RespectsStdHooks (.induct vBoolDecl) :=
  hooks_of_nonstd_root (fun _ hm => root_of_mem_bool hm)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem nv_ht_const {env : CicEnv} {nm : VName} {ty : VExpr}
    (hf : env.constants nm = some ⟨0, ty⟩) (U : Nat) (Γ : List VExpr)
    (hI : ty.instL [] = ty := by rfl) : env.HasType U Γ (.const nm []) ty :=
  hI ▸ LeanQbe.T.Examples.LeanKernel.Spec.VEnv.IsDefEq.constDF
    (ls1 := []) (ls2 := []) hf rfl rfl (fun _ hm => nomatch hm) (fun _ hm => nomatch hm) .nil

theorem nv_sortU_ok : lkLevelToVLevel [nvNmU] (.param nvNmU) = some (.param 0) := by
  simp [lkLevelToVLevel, lkLookupParamIdx]

theorem nv_addInduct_step1 :
    AddInduct {} cicEmpty [] 0 [nvLkFalseType] false nvLkEnv1 (vFalseDecl.addInduct cicEmpty) ∧
    AddInductDomainClosed {} nvLkEnv1 [nvLkFalseType] := by
  let env1 := vFalseDecl.addInduct cicEmpty
  have hTyF := nv_ht_const ((addInduct_const_lookup nv_false_wf).1 0 (by decide))
  have hadd : AddInduct {} cicEmpty [] 0 [nvLkFalseType] false nvLkEnv1 env1 := by
    refine ⟨rfl, List.nodup_nil, vFalseDecl, rfl, rfl, rfl, .induct nv_false_wf, rfl, rfl,
      (fun _ _ h => nomatch h), ?_⟩
    intro d lkIt vIt hlk hv; cases d with
    | succ _ => cases hlk
    | zero =>
      dsimp only [vFalseDecl] at hv
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hlk hv; subst hlk; subst hv
      have hne1 : nvNmFalse ≠ vNameToLkName vNameFalse.mkRec := fun h =>
        VName.mkStr1_ne_mkStr2 "False" "False" "rec" (congrArg lkNameToVName h)
      refine ⟨rfl, rfl,
        ⟨.sort .zero, .succ .zero, .sort rfl, .sortDF trivial trivial (VLevel.equiv_refl _)⟩,
        ⟨nvLkFalseIndVal, by simp [nvLkEnv1, nvLkFalseType, LkEnv.find?], rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, ⟨List.nodup_nil, rfl, .sort rfl,
            ⟨.succ .zero, .sortDF trivial trivial (VLevel.equiv_refl _)⟩⟩⟩,
        fun _ _ _ h1 _ => by simp [nvLkFalseType] at h1,
        ⟨nvLkFalseRecVal, by simp [nvLkEnv1, LkEnv.find?, nvNmFalseRec, hne1], rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, fun _ _ _ _ hR _ _ => by simp [nvLkFalseRecVal] at hR,
          ⟨List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, rfl,
            .forallE (.forallE (.const rfl) (.sort nv_sortU_ok))
              (.forallE (.const rfl) (.app (.bvar rfl) (.bvar rfl))),
            ⟨_, .forallEDF
              (.forallEDF (hTyF 1 [])
                (.sortDF Nat.zero_lt_one Nat.zero_lt_one (VLevel.equiv_refl _)))
              (.forallEDF (hTyF 1 _) (by
                have hM1 : env1.HasType 1
                    [.const vNameFalse [], .forallE (.const vNameFalse []) (.sort (.param 0))]
                    (.bvar 1) (.forallE (.const vNameFalse []) (.sort (.param 0))) :=
                  .bvar (.succ .zero)
                exact .appDF hM1 (.bvar .zero)))⟩⟩⟩⟩
  refine ⟨hadd, fun nm ci hf => ?_⟩
  unfold LkEnv.find? at hf; dsimp only [nvLkEnv1] at hf
  by_cases h1 : nvNmFalse = nm
  · subst h1; simp at hf; subst hf; exact Or.inr ⟨0, nvLkFalseType, rfl, Or.inl ⟨rfl, _, rfl⟩⟩
  simp only [List.find?_cons, beq_eq_false_iff_ne.mpr h1] at hf
  by_cases h2 : nvNmFalseRec = nm
  · subst h2; simp at hf; subst hf
    exact Or.inr ⟨0, nvLkFalseType, rfl, Or.inr (Or.inr ⟨rfl, _, rfl⟩)⟩
  simp [beq_eq_false_iff_ne.mpr h2] at hf

theorem nv_addInduct_step2 {env1 : CicEnv} (hal1 : EnvFreshAligned nvLkEnv1 env1) :
    AddInduct nvLkEnv1 env1 [] 0 [nvLkTrueType] false nvLkEnv2 (vTrueDecl.addInduct env1) ∧
    AddInductDomainClosed nvLkEnv1 nvLkEnv2 [nvLkTrueType] := by
  have hwf := nv_true_wf hal1; let env2 := vTrueDecl.addInduct env1
  have hpres : ∀ nm ci, nvLkEnv1.find? nm = some ci → nvLkEnv2.find? nm = some ci := by
    intro nm ci hf
    have hrtF : vNameRoot (lkNameToVName nm) = some "False".toUTF8.toList := by
      unfold LkEnv.find? at hf; dsimp only [nvLkEnv1] at hf
      by_cases h1 : nvNmFalse = nm; · subst h1; rfl
      simp only [List.find?_cons, beq_eq_false_iff_ne.mpr h1] at hf
      by_cases h2 : nvNmFalseRec = nm; · subst h2; rfl
      simp [beq_eq_false_iff_ne.mpr h2] at hf
    unfold LkEnv.find? at hf ⊢; dsimp only [nvLkEnv2]
    simp only [List.find?_cons, lk_ne_root (a := nvNmTrue) rfl hrtF (by decide),
      lk_ne_root (a := nvNmTrueIntro) rfl hrtF (by decide),
      lk_ne_root (a := nvNmTrueRec) rfl hrtF (by decide)]
    exact hf
  have hTyT := nv_ht_const ((addInduct_const_lookup hwf).1 0 (by decide))
  have hTyTI := nv_ht_const ((addInduct_const_lookup hwf).2.1 0 (by decide) 0 (by decide))
  have hadd : AddInduct nvLkEnv1 env1 [] 0 [nvLkTrueType] false nvLkEnv2 env2 := by
    refine ⟨rfl, List.nodup_nil, vTrueDecl, rfl, rfl, rfl, .induct hwf, rfl, rfl, hpres, ?_⟩
    intro d lkIt vIt hlk hv; cases d with
    | succ _ => cases hlk
    | zero =>
      dsimp only [vTrueDecl] at hv
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hlk hv; subst hlk; subst hv
      refine ⟨rfl, rfl,
        ⟨.sort .zero, .succ .zero, .sort rfl, .sortDF trivial trivial (VLevel.equiv_refl _)⟩,
        ⟨nvLkTrueIndVal, by simp [nvLkEnv2, nvLkTrueType, LkEnv.find?], rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, ⟨List.nodup_nil, rfl, .sort rfl,
            ⟨.succ .zero, .sortDF trivial trivial (VLevel.equiv_refl _)⟩⟩⟩, ?_, ?_⟩
      · intro ci lkC vC h1 h2; cases ci with
        | succ _ => simp [nvLkTrueType] at h1
        | zero =>
          simp only [nvLkTrueType, List.getElem?_cons_zero, Option.some.injEq] at h1 h2
          subst h1; subst h2
          have hTIn : (vTrueDecl.addIndTypes env1).constants vNameTrue = some ⟨0, .sort .zero⟩ := by
            simp [VInductDecl.addIndTypes, vTrueDecl, VInductDecl.indTypeExpr, VExpr.foralls,
              LeanQbe.T.Examples.LeanKernel.Spec.VEnv.addConstRaw]
          have hne1 : (nvNmTrue == nvNmTrueIntro) = false := beq_eq_false_iff_ne.mpr fun h =>
            VName.mkStr1_ne_mkStr2 "True" "True" "intro" (congrArg lkNameToVName h)
          refine ⟨rfl, ⟨.const vNameTrue [], .zero, .const rfl, nv_ht_const hTIn 0 []⟩,
            ⟨nvLkTrueCtorVal, by simp [nvLkEnv2, nvLkTrueCtor, LkEnv.find?, hne1], rfl, rfl, rfl,
              rfl, rfl, rfl, rfl, ⟨List.nodup_nil, rfl, .const rfl, ⟨.zero, hTyT 0 []⟩⟩⟩⟩
      · have hne1 : nvNmTrue ≠ vNameToLkName vNameTrue.mkRec := fun h =>
          VName.mkStr1_ne_mkStr2 "True" "True" "rec" (congrArg lkNameToVName h)
        have hne2 : nvNmTrueIntro ≠ vNameToLkName vNameTrue.mkRec := fun h =>
          VName.mkStr2_ne_of_snd_ne (by decide) (congrArg lkNameToVName h)
        have hMot : env2.HasType 1 [] (.forallE (.const vNameTrue []) (.sort (.param 0)))
            (.sort (.imax .zero (.succ (.param 0)))) :=
          .forallEDF (hTyT 1 []) (.sortDF Nat.zero_lt_one Nat.zero_lt_one (VLevel.equiv_refl _))
        have hM0 : env2.HasType 1 [.forallE (.const vNameTrue []) (.sort (.param 0))]
            (.bvar 0) (.forallE (.const vNameTrue []) (.sort (.param 0))) := .bvar .zero
        have hMin : env2.HasType 1 [.forallE (.const vNameTrue []) (.sort (.param 0))]
            (.app (.bvar 0) (.const vNameTrueIntro [])) (.sort (.param 0)) :=
          .appDF hM0 (hTyTI 1 _)
        refine ⟨nvLkTrueRecVal, by simp [nvLkEnv2, LkEnv.find?, nvNmTrueRec, hne1, hne2],
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
        · intro ci lkRule lkC vC hR hC hVC; cases ci with
          | succ _ => simp [nvLkTrueRecVal] at hR
          | zero =>
            simp only [nvLkTrueRecVal, nvLkTrueType, List.getElem?_cons_zero, Option.some.injEq]
              at hR hC hVC; subst hR; subst hC; subst hVC
            exact ⟨rfl, rfl, (vTrueDecl.mkRecRule 0 ⟨vNameTrueIntro, [], [], []⟩).rhs, _,
              .lam (.forallE (.const rfl) (.sort nv_sortU_ok))
                (.lam (.app (.bvar rfl) (.const rfl)) (.bvar rfl)),
              .lamDF hMot (.lamDF hMin (.bvar .zero))⟩
        · exact ⟨List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, rfl,
            .forallE (.forallE (.const rfl) (.sort nv_sortU_ok))
              (.forallE (.app (.bvar rfl) (.const rfl))
                (.forallE (.const rfl) (.app (.bvar rfl) (.bvar rfl)))),
            ⟨_, .forallEDF hMot (.forallEDF hMin (.forallEDF (hTyT 1 _) (by
              have hM2 : env2.HasType 1
                  [.const vNameTrue [], .app (.bvar 0) (.const vNameTrueIntro []),
                   .forallE (.const vNameTrue []) (.sort (.param 0))]
                  (.bvar 2) (.forallE (.const vNameTrue []) (.sort (.param 0))) :=
                .bvar (.succ (.succ .zero))
              exact .appDF hM2 (.bvar .zero))))⟩⟩
  refine ⟨hadd, fun nm ci hf => ?_⟩
  unfold LkEnv.find? at hf; dsimp only [nvLkEnv2] at hf
  by_cases h1 : nvNmTrue = nm
  · subst h1; simp at hf; subst hf; exact Or.inr ⟨0, nvLkTrueType, rfl, Or.inl ⟨rfl, _, rfl⟩⟩
  simp only [List.find?_cons, beq_eq_false_iff_ne.mpr h1] at hf
  by_cases h2 : nvNmTrueIntro = nm
  · subst h2; simp at hf; subst hf
    exact Or.inr ⟨0, nvLkTrueType, rfl, Or.inr (Or.inl ⟨0, nvLkTrueCtor, rfl, rfl, _, rfl⟩)⟩
  simp only [beq_eq_false_iff_ne.mpr h2] at hf
  by_cases h3 : nvNmTrueRec = nm
  · subst h3; simp at hf; subst hf
    exact Or.inr ⟨0, nvLkTrueType, rfl, Or.inr (Or.inr ⟨rfl, _, rfl⟩)⟩
  simp only [beq_eq_false_iff_ne.mpr h3] at hf; exact Or.inl hf

theorem nv_addInduct_step3 {env2 : CicEnv} (hal2 : EnvFreshAligned nvLkEnv2 env2) :
    AddInduct nvLkEnv2 env2 [] 0 [nvLkBoolType] false nvLkEnv3 (vBoolDecl.addInduct env2) ∧
    AddInductDomainClosed nvLkEnv2 nvLkEnv3 [nvLkBoolType] := by
  have hwf := nv_bool_wf hal2; let env3 := vBoolDecl.addInduct env2
  have hpres : ∀ nm ci, nvLkEnv2.find? nm = some ci → nvLkEnv3.find? nm = some ci := by
    intro nm ci hf
    have hne : ∀ s : LkName, vNameRoot (lkNameToVName s) = some "Bool".toUTF8.toList →
        (s == nm) = false := fun s hs => beq_eq_false_iff_ne.mpr fun h => by
      subst h; unfold LkEnv.find? at hf; dsimp only [nvLkEnv2, nvLkEnv1] at hf
      simp only [List.find?_cons, lk_ne_root (a := nvNmTrue) rfl hs (by decide),
        lk_ne_root (a := nvNmTrueIntro) rfl hs (by decide),
        lk_ne_root (a := nvNmTrueRec) rfl hs (by decide),
        lk_ne_root (a := nvNmFalse) rfl hs (by decide),
        lk_ne_root (a := nvNmFalseRec) rfl hs (by decide), List.find?_nil] at hf
      cases hf
    unfold LkEnv.find? at hf ⊢; dsimp only [nvLkEnv3]
    simp only [List.find?_cons, hne nvNmBool rfl, hne nvNmBoolFalse rfl,
      hne nvNmBoolTrue rfl, hne nvNmBoolRec rfl]
    exact hf
  have hTyB := nv_ht_const ((addInduct_const_lookup hwf).1 0 (by decide))
  have hTyBF := nv_ht_const ((addInduct_const_lookup hwf).2.1 0 (by decide) 0 (by decide))
  have hTyBT := nv_ht_const ((addInduct_const_lookup hwf).2.1 0 (by decide) 1 (by decide))
  have hadd : AddInduct nvLkEnv2 env2 [] 0 [nvLkBoolType] false nvLkEnv3 env3 := by
    refine ⟨rfl, List.nodup_nil, vBoolDecl, rfl, rfl, rfl, .induct hwf, rfl, rfl, hpres, ?_⟩
    intro d lkIt vIt hlk hv; cases d with
    | succ _ => cases hlk
    | zero =>
      dsimp only [vBoolDecl] at hv
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hlk hv; subst hlk; subst hv
      refine ⟨rfl, rfl,
        ⟨.sort (.succ .zero), .succ (.succ .zero), .sort rfl,
          .sortDF trivial trivial (VLevel.equiv_refl _)⟩,
        ⟨nvLkBoolIndVal, by simp [nvLkEnv3, nvLkBoolType, LkEnv.find?], rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, ⟨List.nodup_nil, rfl, .sort rfl,
            ⟨.succ (.succ .zero), .sortDF trivial trivial (VLevel.equiv_refl _)⟩⟩⟩, ?_, ?_⟩
      · intro ci lkC vC h1 h2
        have hBIn : (vBoolDecl.addIndTypes env2).constants vNameBool =
            some ⟨0, .sort (.succ .zero)⟩ := by
          simp [VInductDecl.addIndTypes, vBoolDecl, VInductDecl.indTypeExpr, VExpr.foralls,
            LeanQbe.T.Examples.LeanKernel.Spec.VEnv.addConstRaw]
        have hneB0 : (nvNmBool == nvNmBoolFalse) = false := beq_eq_false_iff_ne.mpr fun h =>
          VName.mkStr1_ne_mkStr2 "Bool" "Bool" "false" (congrArg lkNameToVName h)
        have hneB1 : (nvNmBool == nvNmBoolTrue) = false := beq_eq_false_iff_ne.mpr fun h =>
          VName.mkStr1_ne_mkStr2 "Bool" "Bool" "true" (congrArg lkNameToVName h)
        have hne01 : (nvNmBoolFalse == nvNmBoolTrue) = false := beq_eq_false_iff_ne.mpr fun h =>
          VName.mkStr2_ne_of_snd_ne (by decide) (congrArg lkNameToVName h)
        match ci, h1, h2 with
        | 0, h1, h2 =>
          simp only [nvLkBoolType, List.getElem?_cons_zero, Option.some.injEq] at h1 h2
          subst h1; subst h2
          exact ⟨rfl, ⟨.const vNameBool [], .succ .zero, .const rfl, nv_ht_const hBIn 0 []⟩,
            ⟨nvLkBoolFalseVal, by simp [nvLkEnv3, nvLkBoolFalseCtor, LkEnv.find?, hneB0], rfl, rfl,
              rfl, rfl, rfl, rfl, rfl, ⟨List.nodup_nil, rfl, .const rfl, ⟨.succ .zero, hTyB 0 []⟩⟩⟩⟩
        | 1, h1, h2 =>
          simp only [nvLkBoolType, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq] at h1 h2; subst h1; subst h2
          exact ⟨rfl, ⟨.const vNameBool [], .succ .zero, .const rfl, nv_ht_const hBIn 0 []⟩,
            ⟨nvLkBoolTrueVal, by simp [nvLkEnv3, nvLkBoolTrueCtor, LkEnv.find?, hneB1, hne01], rfl,
              rfl, rfl, rfl, rfl, rfl, rfl,
              ⟨List.nodup_nil, rfl, .const rfl, ⟨.succ .zero, hTyB 0 []⟩⟩⟩⟩
        | _ + 2, h1, _ => simp [nvLkBoolType] at h1
      · have hne1 : nvNmBool ≠ vNameToLkName vNameBool.mkRec := fun h =>
          VName.mkStr1_ne_mkStr2 "Bool" "Bool" "rec" (congrArg lkNameToVName h)
        have hne2 : nvNmBoolFalse ≠ vNameToLkName vNameBool.mkRec := fun h =>
          VName.mkStr2_ne_of_snd_ne (by decide) (congrArg lkNameToVName h)
        have hne3 : nvNmBoolTrue ≠ vNameToLkName vNameBool.mkRec := fun h =>
          VName.mkStr2_ne_of_snd_ne (by decide) (congrArg lkNameToVName h)
        have hMot : env3.HasType 1 [] (.forallE (.const vNameBool []) (.sort (.param 0)))
            (.sort (.imax (.succ .zero) (.succ (.param 0)))) :=
          .forallEDF (hTyB 1 []) (.sortDF Nat.zero_lt_one Nat.zero_lt_one (VLevel.equiv_refl _))
        have hM0 : env3.HasType 1 [.forallE (.const vNameBool []) (.sort (.param 0))]
            (.bvar 0) (.forallE (.const vNameBool []) (.sort (.param 0))) := .bvar .zero
        have hMin0 : env3.HasType 1 [.forallE (.const vNameBool []) (.sort (.param 0))]
            (.app (.bvar 0) (.const vNameBoolFalse [])) (.sort (.param 0)) :=
          .appDF hM0 (hTyBF 1 _)
        have hM1 : env3.HasType 1
            [.app (.bvar 0) (.const vNameBoolFalse []),
             .forallE (.const vNameBool []) (.sort (.param 0))]
            (.bvar 1) (.forallE (.const vNameBool []) (.sort (.param 0))) := .bvar (.succ .zero)
        have hMin1 : env3.HasType 1
            [.app (.bvar 0) (.const vNameBoolFalse []),
             .forallE (.const vNameBool []) (.sort (.param 0))]
            (.app (.bvar 1) (.const vNameBoolTrue [])) (.sort (.param 0)) :=
          .appDF hM1 (hTyBT 1 _)
        refine ⟨nvLkBoolRecVal, by simp [nvLkEnv3, LkEnv.find?, nvNmBoolRec, hne1, hne2, hne3],
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
        · intro ci lkRule lkC vC hR hC hVC
          match ci, hR, hC, hVC with
          | 0, hR, hC, hVC =>
            simp only [nvLkBoolRecVal, nvLkBoolType, List.getElem?_cons_zero, Option.some.injEq]
              at hR hC hVC; subst hR; subst hC; subst hVC
            exact ⟨rfl, rfl, (vBoolDecl.mkRecRule 0 ⟨vNameBoolFalse, [], [], []⟩).rhs, _,
              .lam (.forallE (.const rfl) (.sort nv_sortU_ok))
                (.lam (.app (.bvar rfl) (.const rfl))
                  (.lam (.app (.bvar rfl) (.const rfl)) (.bvar rfl))),
              .lamDF hMot (.lamDF hMin0 (.lamDF hMin1 (.bvar (.succ .zero))))⟩
          | 1, hR, hC, hVC =>
            simp only [nvLkBoolRecVal, nvLkBoolType, List.getElem?_cons_succ,
              List.getElem?_cons_zero, Option.some.injEq] at hR hC hVC
            subst hR; subst hC; subst hVC
            exact ⟨rfl, rfl, (vBoolDecl.mkRecRule 1 ⟨vNameBoolTrue, [], [], []⟩).rhs, _,
              .lam (.forallE (.const rfl) (.sort nv_sortU_ok))
                (.lam (.app (.bvar rfl) (.const rfl))
                  (.lam (.app (.bvar rfl) (.const rfl)) (.bvar rfl))),
              .lamDF hMot (.lamDF hMin0 (.lamDF hMin1 (.bvar .zero)))⟩
          | _ + 2, hR, _, _ => simp [nvLkBoolRecVal] at hR
        · exact ⟨List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, rfl,
            .forallE (.forallE (.const rfl) (.sort nv_sortU_ok))
              (.forallE (.app (.bvar rfl) (.const rfl))
                (.forallE (.app (.bvar rfl) (.const rfl))
                  (.forallE (.const rfl) (.app (.bvar rfl) (.bvar rfl))))),
            ⟨_, .forallEDF hMot (.forallEDF hMin0 (.forallEDF hMin1 (.forallEDF (hTyB 1 _) (by
              have hM3 : env3.HasType 1
                  [.const vNameBool [], .app (.bvar 1) (.const vNameBoolTrue []),
                   .app (.bvar 0) (.const vNameBoolFalse []),
                   .forallE (.const vNameBool []) (.sort (.param 0))]
                  (.bvar 3) (.forallE (.const vNameBool []) (.sort (.param 0))) :=
                .bvar (.succ (.succ (.succ .zero)))
              exact .appDF hM3 (.bvar .zero)))))⟩⟩
  refine ⟨hadd, fun nm ci hf => ?_⟩
  unfold LkEnv.find? at hf; dsimp only [nvLkEnv3] at hf
  by_cases h1 : nvNmBool = nm
  · subst h1; simp at hf; subst hf; exact Or.inr ⟨0, nvLkBoolType, rfl, Or.inl ⟨rfl, _, rfl⟩⟩
  simp only [List.find?_cons, beq_eq_false_iff_ne.mpr h1] at hf
  by_cases h2 : nvNmBoolFalse = nm
  · subst h2; simp at hf; subst hf
    exact Or.inr ⟨0, nvLkBoolType, rfl, Or.inr (Or.inl ⟨0, nvLkBoolFalseCtor, rfl, rfl, _, rfl⟩)⟩
  simp only [beq_eq_false_iff_ne.mpr h2] at hf
  by_cases h3 : nvNmBoolTrue = nm
  · subst h3; simp at hf; subst hf
    exact Or.inr ⟨0, nvLkBoolType, rfl, Or.inr (Or.inl ⟨1, nvLkBoolTrueCtor, rfl, rfl, _, rfl⟩)⟩
  simp only [beq_eq_false_iff_ne.mpr h3] at hf
  by_cases h4 : nvNmBoolRec = nm
  · subst h4; simp at hf; subst hf
    exact Or.inr ⟨0, nvLkBoolType, rfl, Or.inr (Or.inr ⟨rfl, _, rfl⟩)⟩
  simp only [beq_eq_false_iff_ne.mpr h4] at hf; exact Or.inl hf

theorem nv_find_bool_of_tr3 {env : CicEnv} (htr : TrEnv' nvLkEnv3 env) :
    env.constants vNameBool = some ⟨0, .sort (.succ .zero)⟩ := by
  obtain ⟨⟨uv, ty⟩, hf, _, huv, htrTy, _⟩ :=
    htr.consts_tr nvNmBool (.inductInfo nvLkBoolIndVal) (by simp [nvLkEnv3, LkEnv.find?])
  cases htrTy with
  | sort hl =>
    simp only [nvLkBoolIndVal, lkLevelToVLevel, Option.map_some, Option.some.injEq] at hl huv
    subst hl; subst huv; exact hf

theorem nv_find_true_of_tr4 {env : CicEnv} (htr : TrEnv' nvLkEnv4 env) :
    env.constants vNameTrue = some ⟨0, .sort .zero⟩ ∧
    env.constants vNameTrueIntro = some ⟨0, .const vNameTrue []⟩ := by
  have hNe : ∀ b, vNameRoot (lkNameToVName b) = some "True".toUTF8.toList →
      (nvNmIdBool == b) = false ∧ (nvNmBool == b) = false ∧ (nvNmBoolFalse == b) = false ∧
      (nvNmBoolTrue == b) = false ∧ (nvNmBoolRec == b) = false := fun _ hb =>
    ⟨lk_ne_root rfl hb (by decide), lk_ne_root rfl hb (by decide), lk_ne_root rfl hb (by decide),
     lk_ne_root rfl hb (by decide), lk_ne_root rfl hb (by decide)⟩
  have hfT : nvLkEnv4.find? nvNmTrue = some (.inductInfo nvLkTrueIndVal) := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hNe nvNmTrue rfl
    simp [nvLkEnv4, nvLkEnv3, nvLkEnv2, LkEnv.find?, h1, h2, h3, h4, h5]
  have hneTTI : (nvNmTrue == nvNmTrueIntro) = false := beq_eq_false_iff_ne.mpr fun h =>
    VName.mkStr1_ne_mkStr2 "True" "True" "intro" (congrArg lkNameToVName h)
  have hfTI : nvLkEnv4.find? nvNmTrueIntro = some (.ctorInfo nvLkTrueCtorVal) := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hNe nvNmTrueIntro rfl
    simp [nvLkEnv4, nvLkEnv3, nvLkEnv2, LkEnv.find?, h1, h2, h3, h4, h5, hneTTI]
  obtain ⟨⟨u1, t1⟩, h1, _, hu1, htr1, _⟩ := htr.consts_tr nvNmTrue _ hfT
  obtain ⟨⟨u2, t2⟩, h2, _, hu2, htr2, _⟩ := htr.consts_tr nvNmTrueIntro _ hfTI
  cases htr1 with
  | sort hl1 =>
    simp only [nvLkTrueIndVal, lkLevelToVLevel, Option.some.injEq] at hl1 hu1; subst hl1; subst hu1
    cases htr2 with
    | const hl2 =>
      simp only [nvLkTrueCtorVal, lkLevelsToVLevels, Option.some.injEq] at hl2 hu2
      cases hl2; subst hu2; exact ⟨h1, h2⟩

theorem nv_find_false_of_tr5 {env : CicEnv} (htr : TrEnv' nvLkEnv5 env) :
    env.constants stdFalseName = some ⟨0, .sort .zero⟩ := by
  have hfF : nvLkEnv5.find? nvNmFalse = some (.inductInfo nvLkFalseIndVal) := by
    simp [nvLkEnv5, nvLkEnv4, nvLkEnv3, nvLkEnv2, nvLkEnv1, LkEnv.find?,
      lk_ne_root (a := nvNmTrueOk) (b := nvNmFalse) rfl rfl (by decide),
      lk_ne_root (a := nvNmIdBool) (b := nvNmFalse) rfl rfl (by decide),
      lk_ne_root (a := nvNmBool) (b := nvNmFalse) rfl rfl (by decide),
      lk_ne_root (a := nvNmBoolFalse) (b := nvNmFalse) rfl rfl (by decide),
      lk_ne_root (a := nvNmBoolTrue) (b := nvNmFalse) rfl rfl (by decide),
      lk_ne_root (a := nvNmBoolRec) (b := nvNmFalse) rfl rfl (by decide),
      lk_ne_root (a := nvNmTrue) (b := nvNmFalse) rfl rfl (by decide),
      lk_ne_root (a := nvNmTrueIntro) (b := nvNmFalse) rfl rfl (by decide),
      lk_ne_root (a := nvNmTrueRec) (b := nvNmFalse) rfl rfl (by decide)]
  obtain ⟨⟨u0, t0⟩, h0, _, hu0, htr0, _⟩ := htr.consts_tr nvNmFalse _ hfF
  cases htr0 with
  | sort hl0 =>
    simp only [nvLkFalseIndVal, lkLevelToVLevel, Option.some.injEq] at hl0 hu0
    cases hl0; subst hu0; exact h0

theorem nv_idBool_typing {bud : VBudget} {env : CicEnv} (htr : TrEnv' nvLkEnv3 env) :
    nvLkEnv3.addConst (.defnInfo nvLkIdBoolDefn) = some nvLkEnv4 ∧
    TrExprS env nvLkEnv3 [] .empty nvLkIdBoolTy nvVIdBoolTy ∧
    TrExprS env nvLkEnv3 [] .empty nvLkIdBoolValExpr nvVIdBoolVal ∧
    env.HasType 0 [] nvVIdBoolTy (.sort (.succ .zero)) ∧
    env.HasType 0 [] nvVIdBoolVal nvVIdBoolTy ∧
    nvVIdBoolTy.WF 0 0 ∧ nvVIdBoolVal.WF 0 0 ∧
    nvVIdBoolTy.hasConst (fun n => (env.constants n).isNone) = false ∧
    nvVIdBoolVal.hasConst (fun n => (env.constants n).isNone) = false ∧
    (∀ (us : List Nat), us.length = 0 → bud.okConst vNameBool [] →
      HasTypeB (fun k => k ≤ 8) bud env 0 (fun i => us.getD i 0) [] nvVIdBoolVal nvVIdBoolTy) := by
  have hFindB := nv_find_bool_of_tr3 htr
  have hCont : nvLkEnv3.contains nvNmIdBool = false := by
    unfold LkEnv.contains LkEnv.find?; dsimp only [nvLkEnv3, nvLkEnv2, nvLkEnv1]
    simp [lk_ne_root (a := nvNmBool) (b := nvNmIdBool) rfl rfl (by decide),
      lk_ne_root (a := nvNmBoolFalse) (b := nvNmIdBool) rfl rfl (by decide),
      lk_ne_root (a := nvNmBoolTrue) (b := nvNmIdBool) rfl rfl (by decide),
      lk_ne_root (a := nvNmBoolRec) (b := nvNmIdBool) rfl rfl (by decide),
      lk_ne_root (a := nvNmTrue) (b := nvNmIdBool) rfl rfl (by decide),
      lk_ne_root (a := nvNmTrueIntro) (b := nvNmIdBool) rfl rfl (by decide),
      lk_ne_root (a := nvNmTrueRec) (b := nvNmIdBool) rfl rfl (by decide),
      lk_ne_root (a := nvNmFalse) (b := nvNmIdBool) rfl rfl (by decide),
      lk_ne_root (a := nvNmFalseRec) (b := nvNmIdBool) rfl rfl (by decide)]
  have hAdd : nvLkEnv3.addConst (.defnInfo nvLkIdBoolDefn) = some nvLkEnv4 := by
    simp [LkEnv.addConst, LkConstInfo.name, LkConstInfo.toConstantVal, nvLkIdBoolDefn, hCont]; rfl
  have hTyB := nv_ht_const hFindB 0
  refine ⟨hAdd, .forallE (.const rfl) (.const rfl), .lam (.const rfl) (.bvar rfl),
    .defeq (.sortDF (l1 := .imax (.succ .zero) (.succ .zero)) (l2 := .succ .zero)
      ⟨trivial, trivial⟩ trivial (fun _ => by simp [VLevel.eval])) (.forallEDF (hTyB []) (hTyB _)),
    .lamDF (hTyB []) (.bvar .zero), VExpr.wf_of_wfBool (by decide), VExpr.wf_of_wfBool (by decide),
    by simp [nvVIdBoolTy, VExpr.hasConst, hFindB], by simp [nvVIdBoolVal, VExpr.hasConst, hFindB],
    fun us hlen hBudB => by
      have hnil := List.eq_nil_of_length_eq_zero hlen; subst hnil
      exact .lamDF (by simp [VLevel.inst, VLevel.eval])
        (.constDF hFindB rfl rfl (fun _ hm => nomatch hm) (fun _ hm => nomatch hm) .nil
          (by simpa using hBudB)) (.bvar .zero)⟩

theorem nv_trueOk_typing {bud : VBudget} {env : CicEnv} (htr : TrEnv' nvLkEnv4 env) :
    nvLkEnv4.addConst (.thmInfo nvLkTrueOkThm) = some nvLkEnv5 ∧
    TrExprS env nvLkEnv4 [] .empty (.const nvNmTrue []) (.const vNameTrue []) ∧
    TrExprS env nvLkEnv4 [] .empty (.const nvNmTrueIntro []) (.const vNameTrueIntro []) ∧
    env.HasType 0 [] (.const vNameTrue []) (.sort .zero) ∧
    env.HasType 0 [] (.const vNameTrueIntro []) (.const vNameTrue []) ∧
    (VExpr.const vNameTrue []).WF 0 0 ∧ (VExpr.const vNameTrueIntro []).WF 0 0 ∧
    (VExpr.const vNameTrue []).hasConst (fun n => (env.constants n).isNone) = false ∧
    (VExpr.const vNameTrueIntro []).hasConst (fun n => (env.constants n).isNone) = false ∧
    (∀ (us : List Nat), us.length = 0 → bud.okConst vNameTrueIntro [] →
      HasTypeB (fun k => k ≤ 8) bud env 0 (fun i => us.getD i 0) []
        (.const vNameTrueIntro []) (.const vNameTrue [])) := by
  have hCont : nvLkEnv4.contains nvNmTrueOk = false := by
    unfold LkEnv.contains LkEnv.find?; dsimp only [nvLkEnv4, nvLkEnv3, nvLkEnv2, nvLkEnv1]
    simp [lk_ne_root (a := nvNmIdBool) (b := nvNmTrueOk) rfl rfl (by decide),
      lk_ne_root (a := nvNmBool) (b := nvNmTrueOk) rfl rfl (by decide),
      lk_ne_root (a := nvNmBoolFalse) (b := nvNmTrueOk) rfl rfl (by decide),
      lk_ne_root (a := nvNmBoolTrue) (b := nvNmTrueOk) rfl rfl (by decide),
      lk_ne_root (a := nvNmBoolRec) (b := nvNmTrueOk) rfl rfl (by decide),
      lk_ne_root (a := nvNmTrue) (b := nvNmTrueOk) rfl rfl (by decide),
      lk_ne_root (a := nvNmTrueIntro) (b := nvNmTrueOk) rfl rfl (by decide),
      lk_ne_root (a := nvNmTrueRec) (b := nvNmTrueOk) rfl rfl (by decide),
      lk_ne_root (a := nvNmFalse) (b := nvNmTrueOk) rfl rfl (by decide),
      lk_ne_root (a := nvNmFalseRec) (b := nvNmTrueOk) rfl rfl (by decide)]
  have hAdd : nvLkEnv4.addConst (.thmInfo nvLkTrueOkThm) = some nvLkEnv5 := by
    simp [LkEnv.addConst, LkConstInfo.name, LkConstInfo.toConstantVal, nvLkTrueOkThm, hCont]; rfl
  obtain ⟨hFindT, hFindTI⟩ := nv_find_true_of_tr4 htr
  exact ⟨hAdd, .const rfl, .const rfl, nv_ht_const hFindT 0 [], nv_ht_const hFindTI 0 [],
    VExpr.wf_of_wfBool (by decide), VExpr.wf_of_wfBool (by decide),
    by simp [VExpr.hasConst, hFindT], by simp [VExpr.hasConst, hFindTI], fun us hlen hBudTI => by
      have hnil := List.eq_nil_of_length_eq_zero hlen; subst hnil
      exact .constDF hFindTI rfl rfl (fun _ hm => nomatch hm) (fun _ hm => nomatch hm) .nil
        (by simpa using hBudTI)⟩

end

end LeanQbeTest.T.Lk4fDeclIndCicTest
