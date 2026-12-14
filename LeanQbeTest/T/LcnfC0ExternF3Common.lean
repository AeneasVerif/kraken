module

public import LeanQbe.T.LeanLCNF.Sem.E2E
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.LeanLCNF.C0Extern
meta import LeanQbe.T.LeanLCNF.C0ExternElab
meta import LeanQbe.T.LeanLCNF.Splice
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Shared Arch-Neutral Shard `F3` End-to-End `C0Extern` Specs & Proofs (`LcnfC0ExternF3Common`)

Defines the shared zero-exit pure-C0 kernel (`f3KernelMod`, `f3KernelEnv`), the Lean caller stubs
and extracted `f3RealLc` (`lcnf_of_lean_with_exts!` + `splice_lcnf_tflat_with_exts!`, `@&` borrow
checking), the mixed-ABI `f3MixLcMod` (exercising `passRt := false` FFI, `passRt := false` zero-exit
C0 kernel, `passRt := true` FFI, and `passRt := true, c0Void := true` FFI together), unified
Tier-H contracts (`f3Delta`), `HModuleOk`, `HEnv.ExtsOk`, and
`Env.le (liftC0ExtsEnv ...) (linkC0RtWithFfiEnv ...)` bridges shared identically by
`LcnfC0ExternF3Test` (`Amd64`) and `LcnfC0ExternF3Arm64Test` (`Arm64`).
This module never imports `Amd64`, `Arm64`, or `Kraken`.
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.LcnfC0ExternF3Common

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Sem
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi

/-! ## 1. Pure Zero-Exit C0 Kernel (`f3KernelMod`, `exits = []`) -/

/-- Pure zero-exit C0 leaf kernel: `f3_add_k(x) = x + 42`. -/
@[expose] def fnF3AddK : Fn :=
  ⟨"f3_add_k", [i64], [i64], fun _ _ (x, ()) =>
    .let_ ⟨.add i64, (.var x, .imm 42#64, ())⟩ fun (r, ()) =>
    .ret (.var r, ())⟩

/-- Zero-exit C0 kernel module (`exits = []`), lifted first via `weakenNoExit`. -/
@[expose] def f3KernelMod : Module :=
  { fns := [fnF3AddK], externs := [], exits := [] }

/-- First-order specification of `f3_add_k`. -/
@[expose] def f3AddKSpec : Spec [i64] [i64] := fun (x, ()) m Q _ =>
  Q (x + 42#64, ()) m

/-- Environment contract for `f3KernelMod`. -/
@[expose] def f3KernelEnv : Env := fun nm as rs =>
  if h : nm = "f3_add_k" ∧ as = [i64] ∧ rs = [i64] then
    h.2.1 ▸ h.2.2 ▸ f3AddKSpec
  else fun _ _ _ _ => False

theorem f3KernelMod_acyc : f3KernelMod.checkAcyclic = true := by
  decide

private theorem fnF3AddK_wf : fnF3AddK.Wf := by
  dsimp only [Fn.Wf, fnF3AddK]
  intro _ _ _ _ ⟨x1, ⟨⟩⟩ ⟨x2, ⟨⟩⟩
  exact Wf.let_
    (OpRel.mk (.add i64) (.cons (.var (.head _)) (.cons (.imm _) .nil)))
    fun ⟨r1, ⟨⟩⟩ ⟨r2, ⟨⟩⟩ => Wf.ret (.cons (.var (.head _)) .nil)

theorem f3KernelMod_moduleOk : ModuleOk f3KernelEnv f3KernelMod := by
  refine Module.moduleOk_of_checkAcyclic f3KernelMod_acyc ?_ ?_
  · intro f hf
    rcases List.mem_singleton.mp hf with rfl
    exact fnF3AddK_wf
  · intro f hf xs m Q X hpre
    rcases List.mem_singleton.mp hf with rfl
    dsimp only [f3KernelEnv] at hpre
    simp only [fnF3AddK, and_self, ↓reduceDIte, f3AddKSpec] at hpre
    rcases xs with ⟨x, ⟨⟩⟩
    exact hpre

/-! ## 2. Lean Stubs, `@&` Borrow Extraction (`lcnf_of_lean_with_exts!`), & Splicing -/

@[noinline] public def f3BaLen (ba : @& ByteArray) : USize :=
  ba.size.toUSize

@[noinline] public def f3AddK (x : USize) : USize :=
  x + 42

@[noinline] public def f3RealCaller (ba : @& ByteArray) : USize :=
  f3AddK (f3BaLen ba)

/-- Combined `C0Extern` table covering both user C0 kernel `f3_add_k` and FFI runtime primitives
(`passRt := false`, `passRt := true`, `c0Void := true`). -/
@[expose] def f3Exts : List C0Extern :=
  [ { leanName := "LeanQbeTest.T.LcnfC0ExternF3Common.f3BaLen"
      c0Sym := "lcnf_ffi_ba_len"
      params := [.object]
      borrows := [true]
      retTy := .usize
      passRt := false }
  , { leanName := "LeanQbeTest.T.LcnfC0ExternF3Common.f3AddK"
      c0Sym := "f3_add_k"
      params := [.usize]
      borrows := [false]
      retTy := .usize
      passRt := false }
  , { leanName := "LeanQbeTest.T.LcnfC0ExternF3Common.f3GetEnd"
      c0Sym := "lcnf_ffi_get_end"
      params := []
      borrows := []
      retTy := .usize
      passRt := true }
  , { leanName := "LeanQbeTest.T.LcnfC0ExternF3Common.f3RestoreScratch"
      c0Sym := "lcnf_ffi_restore_scratch"
      params := [.usize]
      borrows := [false]
      retTy := .tagged
      passRt := true
      c0Void := true }
  ]

def f3CombinedRtMod : Module :=
  { fns := f3KernelMod.fns ++ ffiMod.fns, externs := [], exits := [] }

theorem f3Exts_valid : checkC0Externs f3Exts (some f3CombinedRtMod) = true := by
  decide

lcnf_of_lean_with_exts! f3RealLc f3Exts [f3RealCaller]
splice_lcnf_tflat_with_exts! f3RealTfs f3RealLc f3Exts

theorem f3RealLc_fo : f3RealLc.inFirstOrderFragmentExts f3Exts false = true := by
  decide

theorem f3RealLc_lower : lowerModuleWithExts f3RealLc f3Exts = .ok f3RealTfs :=
  f3RealTfs_lower

theorem f3RealLc_acyc :
    (linkLcnfWithC0RtFfi f3KernelMod.fns f3RealTfs false).checkAcyclic = true := by
  t_kernel_rfl

theorem f3RealTfs_wf : ∀ f ∈ (lcnfProgMod f3RealTfs).fns, f.Wf :=
  tflatFnsToFns_wf f3RealTfs

/-! ## 3. Mixed All-ABI `C0Extern` Module (`f3MixLcMod`) & Unified Tier-H Contracts -/

/-- Full mixed-ABI `LcModule` exercising ALL four `C0Extern` call shapes together:
`passRt := true` (`lcnf_ffi_get_end`), `passRt := false` FFI (`lcnf_ffi_ba_len`),
`passRt := true, c0Void := true` (`lcnf_ffi_restore_scratch`), and `passRt := false` user zero-exit
C0 kernel (`f3_add_k`). -/
@[expose] def f3MixCallerDecl : LcDecl :=
  { name := "LeanQbeTest.T.LcnfC0ExternF3Common.f3MixCaller"
    params := [{ id := 0, ty := .object, borrow := true }]
    retTy := .usize
    body :=
      .let_ 1 .usize (.fap "LeanQbeTest.T.LcnfC0ExternF3Common.f3GetEnd" []) <|
      .let_ 2 .usize (.fap "LeanQbeTest.T.LcnfC0ExternF3Common.f3BaLen" [.var 0]) <|
      .let_ 3 .tagged (.fap "LeanQbeTest.T.LcnfC0ExternF3Common.f3RestoreScratch" [.var 1]) <|
      .let_ 4 .usize (.fap "LeanQbeTest.T.LcnfC0ExternF3Common.f3AddK" [.var 2]) <|
      .ret (.var 4) }

@[expose] def f3MixLcMod : LcModule :=
  { name := "f3_mix_mod"
    decls := [f3MixCallerDecl]
    externs :=
      [ { name := "LeanQbeTest.T.LcnfC0ExternF3Common.f3GetEnd", params := [], retTy := .usize }
      , { name := "LeanQbeTest.T.LcnfC0ExternF3Common.f3BaLen", params := [.object],
          retTy := .usize }
      , { name := "LeanQbeTest.T.LcnfC0ExternF3Common.f3RestoreScratch", params := [.usize],
          retTy := .tagged }
      , { name := "LeanQbeTest.T.LcnfC0ExternF3Common.f3AddK", params := [.usize],
          retTy := .usize } ]
    roots := ["LeanQbeTest.T.LcnfC0ExternF3Common.f3MixCaller"]
    snaps := [] }

splice_lcnf_tflat_with_exts! f3MixTfs f3MixLcMod f3Exts

theorem f3MixLcMod_fo : f3MixLcMod.inFirstOrderFragmentExts f3Exts false = true := by
  decide

theorem f3MixLcMod_lower : lowerModuleWithExts f3MixLcMod f3Exts = .ok f3MixTfs :=
  f3MixTfs_lower

theorem f3MixLcMod_acyc :
    (linkLcnfWithC0RtFfi f3KernelMod.fns f3MixTfs false).checkAcyclic = true := by
  t_kernel_rfl

theorem f3MixLcMod_noLoop :
    ∀ d ∈ (f3MixLcMod.stripExts f3Exts).decls,
      hasSelfTail d.name d.params.length d.body = false := by
  intro d hd
  simp only [LcModule.stripExts, f3MixLcMod] at hd
  rcases List.mem_singleton.mp hd with rfl
  decide

theorem f3MixTfs_wf : ∀ f ∈ (lcnfProgMod f3MixTfs).fns, f.Wf :=
  tflatFnsToFns_wf f3MixTfs

@[expose] def f3BaLenHSpec : HSpec := fun ws σ Q _ =>
  ∃ (ba : BitVec 64) (baObj : LcnfObj),
    ws = [Word.i64 ba] ∧ baObj ∈ σ.objs ∧ baObj.addr = ba ∧ BaCanon baObj ∧
    Q (Word.i64 (BitVec.ofNat 64 baObj.scalarData.length)) σ

@[expose] def f3AddKHSpec : HSpec := fun ws σ Q _ =>
  ∃ x : BitVec 64, ws = [Word.i64 x] ∧ Q (Word.i64 (x + 42#64)) σ

@[expose] def f3GetEndHSpec : HSpec := fun ws σ Q _ =>
  ws = [] ∧ Q (Word.i64 σ.st.hdr.s_end) σ

@[expose] def f3MixRestoreHSpec : HSpec := fun ws σ Q _ =>
  ws = [Word.i64 σ.st.hdr.s_end] ∧
  ∀ st' : RtC0State,
    st'.PreservesMetaExceptEnd σ.st →
    st'.hdr.s_end = σ.st.hdr.s_end →
    st'.rem = σ.st.rem →
    Q (Word.i64 1#64) { σ with st := st' }

@[expose] def f3MixCallerHSpec : HSpec := fun ws σ Q _ =>
  ∃ (ba : BitVec 64) (baObj : LcnfObj),
    ws = [Word.i64 ba] ∧ baObj ∈ σ.objs ∧ baObj.addr = ba ∧ BaCanon baObj ∧
    ∀ st' : RtC0State,
      st'.PreservesMetaExceptEnd σ.st →
      st'.hdr.s_end = σ.st.hdr.s_end →
      st'.rem = σ.st.rem →
      Q (Word.i64 (BitVec.ofNat 64 baObj.scalarData.length + 42#64)) { σ with st := st' }

@[expose] def f3Delta : HEnv := fun nm ws σ Q X =>
  if nm = "LeanQbeTest.T.LcnfC0ExternF3Common.f3BaLen" ∨
     nm = mangleLc "LeanQbeTest.T.LcnfC0ExternF3Common.f3BaLen" then
    f3BaLenHSpec ws σ Q X
  else if nm = "LeanQbeTest.T.LcnfC0ExternF3Common.f3AddK" ∨
          nm = mangleLc "LeanQbeTest.T.LcnfC0ExternF3Common.f3AddK" then
    f3AddKHSpec ws σ Q X
  else if nm = "LeanQbeTest.T.LcnfC0ExternF3Common.f3GetEnd" ∨
          nm = mangleLc "LeanQbeTest.T.LcnfC0ExternF3Common.f3GetEnd" then
    f3GetEndHSpec ws σ Q X
  else if nm = "LeanQbeTest.T.LcnfC0ExternF3Common.f3RestoreScratch" ∨
          nm = mangleLc "LeanQbeTest.T.LcnfC0ExternF3Common.f3RestoreScratch" then
    f3MixRestoreHSpec ws σ Q X
  else if nm = "LeanQbeTest.T.LcnfC0ExternF3Common.f3MixCaller" then
    f3MixCallerHSpec ws σ Q X
  else False

private theorem matchesSym_cases {e : C0Extern} {nm : String}
    (h : e.matchesSym nm = true) :
    nm = e.leanName ∨ nm = e.lcnfSym := by
  simpa [C0Extern.matchesSym, Bool.or_eq_true, beq_iff_eq] using h

private theorem lcnfHeap_focus_local :
    ∀ (objs : List LcnfObj) {idx : Nat} (h : idx < objs.length),
      lcnfHeap objs = (lcnfObjMem (objs[idx]'h) ⋆ lcnfHeap (objs.eraseIdx idx))
  | [], idx, h => absurd h (Nat.not_lt_zero idx)
  | o :: _, 0, _ => rfl
  | o :: os, k + 1, h => by
    have hk : k < os.length := Nat.lt_of_succ_lt_succ h
    change (lcnfObjMem o ⋆ lcnfHeap os) =
      (lcnfObjMem (os[k]'hk) ⋆ (lcnfObjMem o ⋆ lcnfHeap (os.eraseIdx k)))
    rw [lcnfHeap_focus_local os hk]
    ac_rfl

private theorem baObj_mem_of_lcnfHeap {objs : List LcnfObj} {baObj : LcnfObj}
    (hmem : baObj ∈ objs) :
    ∃ (idx : Nat) (hidx : idx < objs.length), objs[idx]'hidx = baObj ∧
      ∀ m, lcnfHeap objs m → (lcnfObjMem baObj ⋆ lcnfHeap (objs.eraseIdx idx)) m := by
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hmem
  refine ⟨idx, hidx, rfl, fun m hm => ?_⟩
  rwa [← lcnfHeap_focus_local objs hidx]

private theorem f3Delta_baLen {nm : String}
    (h : nm = "LeanQbeTest.T.LcnfC0ExternF3Common.f3BaLen" ∨
         nm = mangleLc "LeanQbeTest.T.LcnfC0ExternF3Common.f3BaLen") :
    f3Delta nm = f3BaLenHSpec := by
  rcases h with rfl | rfl <;> funext ws σ Q X <;>
    dsimp only [f3Delta] <;> rw [ite_eq_left (by decide)]

private theorem f3Delta_addK {nm : String}
    (h : nm = "LeanQbeTest.T.LcnfC0ExternF3Common.f3AddK" ∨
         nm = mangleLc "LeanQbeTest.T.LcnfC0ExternF3Common.f3AddK") :
    f3Delta nm = f3AddKHSpec := by
  rcases h with rfl | rfl <;> funext ws σ Q X <;>
    dsimp only [f3Delta] <;>
    rw [ite_eq_right (by decide), ite_eq_left (by decide)]

private theorem f3Delta_getEnd {nm : String}
    (h : nm = "LeanQbeTest.T.LcnfC0ExternF3Common.f3GetEnd" ∨
         nm = mangleLc "LeanQbeTest.T.LcnfC0ExternF3Common.f3GetEnd") :
    f3Delta nm = f3GetEndHSpec := by
  rcases h with rfl | rfl <;> funext ws σ Q X <;>
    dsimp only [f3Delta] <;>
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]

private theorem f3Delta_restoreScratch {nm : String}
    (h : nm = "LeanQbeTest.T.LcnfC0ExternF3Common.f3RestoreScratch" ∨
         nm = mangleLc "LeanQbeTest.T.LcnfC0ExternF3Common.f3RestoreScratch") :
    f3Delta nm = f3MixRestoreHSpec := by
  rcases h with rfl | rfl <;> funext ws σ Q X <;>
    dsimp only [f3Delta] <;>
    rw [ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_right (by decide), ite_eq_left (by decide)]

theorem f3Delta_extsOk : HEnv.ExtsOk f3Exts f3Delta := by
  intro ext hext nm hmatch as σ Q₁ Q₂ X₁ X₂ hQ _ hS
  simp only [f3Exts, List.mem_cons, List.not_mem_nil, or_false] at hext
  rcases hext with rfl | rfl | rfl | rfl
  · rw [f3Delta_baLen (matchesSym_cases hmatch)] at hS ⊢
    rcases hS with ⟨ba, baObj, rfl, hmem, haddr, hcan, hq⟩
    exact ⟨ba, baObj, rfl, hmem, haddr, hcan, hQ _ σ (GlobalsPres.refl σ) rfl hq⟩
  · rw [f3Delta_addK (matchesSym_cases hmatch)] at hS ⊢
    rcases hS with ⟨x, rfl, hq⟩
    exact ⟨x, rfl, hQ _ σ (GlobalsPres.refl σ) rfl hq⟩
  · rw [f3Delta_getEnd (matchesSym_cases hmatch)] at hS ⊢
    exact ⟨hS.1, hQ _ σ (GlobalsPres.refl σ) rfl hS.2⟩
  · rw [f3Delta_restoreScratch (matchesSym_cases hmatch)] at hS ⊢
    refine ⟨hS.1, fun st' hpm hend hrem => ?_⟩
    exact hQ _ { σ with st := st' } ⟨hpm.2.1.symm, fun _ o ho _ _ => ho⟩ rfl
      (hS.2 st' hpm hend hrem)

theorem f3Delta_mix_retTyped :
    HEnv.RetTyped (f3MixLcMod.stripExts f3Exts) f3Delta := by
  intro d hd as σ Q₁ Q₂ X₁ X₂ hQ _ hS
  simp only [LcModule.stripExts, f3MixLcMod] at hd
  rcases List.mem_singleton.mp hd with rfl
  simp only [f3Delta, f3MixCallerDecl, ↓reduceIte, f3MixCallerHSpec] at hS ⊢
  rcases hS with ⟨ba, baObj, rfl, hmem, haddr, hcan, hcont⟩
  exact ⟨ba, baObj, rfl, hmem, haddr, hcan, fun st' h1 h2 h3 =>
    hQ _ _ rfl (hcont st' h1 h2 h3)⟩

theorem f3Delta_extsEnv_le (progEnv : Env) :
    Env.le (liftC0ExtsEnv f3Exts f3Delta)
      (linkC0RtWithFfiEnv (f3KernelMod.fns.map Fn.name) f3KernelEnv progEnv) := by
  intro sym as rs xs m Q X ⟨ext, hext, hsym, ha, hr, nm, hmatch, hcall⟩
  subst hsym
  simp only [f3Exts, List.mem_cons, List.not_mem_nil, or_false] at hext
  rcases hext with rfl | rfl | rfl | rfl
  · rw [f3Delta_baLen (matchesSym_cases hmatch)] at hcall
    have hasEq : as = [i64] := ha.symm
    have hrsEq : rs = [i64] := hr.symm
    subst hasEq; subst hrsEq
    unfold liftC0ExtCallSpec at hcall
    dsimp only [c0ExtUnpackArgs, c0ExtRetPred, C0Extern.c0ArgTys, C0Extern.c0RetTys,
      C0Extern.c0Sym, C0Extern.passRt, C0Extern.c0Void, LcTy.toTTy, LcTy.width] at hcall ⊢
    rcases xs with ⟨ba, ⟨⟩⟩
    rcases hcall with ⟨rt, σ, R, _, hinv, hmem, ba', baObj, hweq, hbaMem, haddr, hcan, _, hret, hQ⟩
    have hbaEq : ba = ba' := by
      have : Word.i64 ba = Word.i64 ba' := (List.cons.inj hweq).1
      exact Sigma.ext_iff.mp this |>.2 |> eq_of_heq
    subst hbaEq
    have hm' := hQ m hinv hmem
    dsimp only [Word.i64] at hm'
    obtain ⟨idx, hidx, rfl, _⟩ := baObj_mem_of_lcnfHeap hbaMem
    have hmemObj :
        (lcnfObjMem σ.objs[idx] ⋆
          (rtC0Inv rt σ.st ⋆ cell64 (rt + 33672#64) σ.scr ⋆
            cell64 (rt + 33680#64) (BitVec.ofNat 64 σ.scrLimbs.length) ⋆
            array64 σ.scr σ.scrLimbs ⋆ lcnfHeap (σ.objs.eraseIdx idx) ⋆ R)) m := by
      dsimp only [HState.mem, Runtime.Spec.BigNum.bigNumRtInv] at hmem
      rw [lcnfHeap_focus_local σ.objs hidx] at hmem
      have hcomm :
          (rtC0Inv rt σ.st ⋆ cell64 (rt + 33672#64) σ.scr ⋆
            cell64 (rt + 33680#64) (BitVec.ofNat 64 σ.scrLimbs.length) ⋆
            array64 σ.scr σ.scrLimbs ⋆
            (lcnfObjMem σ.objs[idx] ⋆ lcnfHeap (σ.objs.eraseIdx idx)) ⋆ R) =
          (lcnfObjMem σ.objs[idx] ⋆
            (rtC0Inv rt σ.st ⋆ cell64 (rt + 33672#64) σ.scr ⋆
              cell64 (rt + 33680#64) (BitVec.ofNat 64 σ.scrLimbs.length) ⋆
              array64 σ.scr σ.scrLimbs ⋆ lcnfHeap (σ.objs.eraseIdx idx) ⋆ R)) := by
        ac_rfl
      rw [← hcomm]
      exact hmem
    rw [linkC0RtWithFfiEnv_rt _ _
      (by decide : "lcnf_ffi_ba_len" ∉ f3KernelMod.fns.map Fn.name)
      (by decide : "lcnf_ffi_ba_len" ∈ rtWithFfiFnNames)]
    apply ffiEnv_le_rtC0WithFfiEnv
    refine ⟨by decide,
      Env.Sat.has ffiEnv_sat (List.mem_of_getElem? (i := 4) rfl) (by xfree) _ _ _ _ ?_⟩
    refine ⟨σ.objs[idx], _, haddr, hcan, hmemObj, hm'⟩
  · rw [f3Delta_addK (matchesSym_cases hmatch)] at hcall
    have hasEq : as = [i64] := ha.symm
    have hrsEq : rs = [i64] := hr.symm
    subst hasEq; subst hrsEq
    unfold liftC0ExtCallSpec at hcall
    dsimp only [c0ExtUnpackArgs, c0ExtRetPred, C0Extern.c0ArgTys, C0Extern.c0RetTys,
      C0Extern.c0Sym, C0Extern.passRt, C0Extern.c0Void, LcTy.toTTy, LcTy.width] at hcall ⊢
    rcases xs with ⟨x, ⟨⟩⟩
    rcases hcall with ⟨rt, σ, R, _, hinv, hmem, x', hweq, _, _, hQ⟩
    have hxEq : x = x' := by
      have : Word.i64 x = Word.i64 x' := (List.cons.inj hweq).1
      exact Sigma.ext_iff.mp this |>.2 |> eq_of_heq
    subst hxEq
    rw [linkC0RtWithFfiEnv_c0 _ _
      (by decide : "f3_add_k" ∈ f3KernelMod.fns.map Fn.name)]
    dsimp only [f3KernelEnv]
    have hq' := hQ m hinv hmem
    dsimp only [f3AddKSpec, Word.i64] at hq' ⊢
    exact hq'
  · rw [f3Delta_getEnd (matchesSym_cases hmatch)] at hcall
    have hasEq : as = [i64] := ha.symm
    have hrsEq : rs = [i64] := hr.symm
    subst hasEq; subst hrsEq
    unfold liftC0ExtCallSpec at hcall
    dsimp only [c0ExtUnpackArgs, c0ExtRetPred, C0Extern.c0ArgTys, C0Extern.c0RetTys,
      C0Extern.c0Sym, C0Extern.passRt, C0Extern.c0Void, LcTy.toTTy, LcTy.width] at hcall ⊢
    rcases xs with ⟨rt', ⟨⟩⟩
    rcases hcall with ⟨rt, σ, R, hrt, hinv, hmem, _, _, _, hQ⟩
    obtain rfl := hrt rt' rfl
    have hmemRt :
        (rtC0Inv rt' σ.st ⋆
          (cell64 (rt' + 33672#64) σ.scr ⋆
            cell64 (rt' + 33680#64) (BitVec.ofNat 64 σ.scrLimbs.length) ⋆
            array64 σ.scr σ.scrLimbs ⋆ lcnfHeap σ.objs ⋆ R)) m := by
      dsimp only [HState.mem, Runtime.Spec.BigNum.bigNumRtInv] at hmem
      have hcomm :
          (rtC0Inv rt' σ.st ⋆ cell64 (rt' + 33672#64) σ.scr ⋆
            cell64 (rt' + 33680#64) (BitVec.ofNat 64 σ.scrLimbs.length) ⋆
            array64 σ.scr σ.scrLimbs ⋆ lcnfHeap σ.objs ⋆ R) =
          (rtC0Inv rt' σ.st ⋆
            (cell64 (rt' + 33672#64) σ.scr ⋆
              cell64 (rt' + 33680#64) (BitVec.ofNat 64 σ.scrLimbs.length) ⋆
              array64 σ.scr σ.scrLimbs ⋆ lcnfHeap σ.objs ⋆ R)) := by
        ac_rfl
      rw [← hcomm]
      exact hmem
    rw [linkC0RtWithFfiEnv_rt _ _
      (by decide : "lcnf_ffi_get_end" ∉ f3KernelMod.fns.map Fn.name)
      (by decide : "lcnf_ffi_get_end" ∈ rtWithFfiFnNames)]
    apply ffiEnv_le_rtC0WithFfiEnv
    refine ⟨by decide,
      Env.Sat.has ffiEnv_sat (List.mem_of_getElem? (i := 0) rfl) (by xfree) _ _ _ _ ?_⟩
    refine ⟨σ.st, _, hmemRt, ?_⟩
    simpa [Word.i64] using hQ m hinv hmem
  · rw [f3Delta_restoreScratch (matchesSym_cases hmatch)] at hcall
    have hasEq : as = [i64, i64] := ha.symm
    have hrsEq : rs = [] := hr.symm
    subst hasEq; subst hrsEq
    unfold liftC0ExtCallSpec at hcall
    dsimp only [c0ExtUnpackArgs, c0ExtRetPred, C0Extern.c0ArgTys, C0Extern.c0RetTys,
      C0Extern.c0Sym, C0Extern.passRt, C0Extern.c0Void, LcTy.toTTy, LcTy.width] at hcall ⊢
    rcases xs with ⟨rt', savedEnd, ⟨⟩⟩
    rcases hcall with ⟨rt, σ, R, hrt, hinv, hmem, hweq, hcont⟩
    obtain rfl := hrt rt' rfl
    have hsavedEq : savedEnd = σ.st.hdr.s_end := by
      have : Word.i64 savedEnd = Word.i64 σ.st.hdr.s_end := (List.cons.inj hweq).1
      exact Sigma.ext_iff.mp this |>.2 |> eq_of_heq
    have hmemScr :
        (rtC0Inv rt' σ.st ⋆ region σ.st.hdr.s_end 0 ⋆ region σ.st.hdr.s_end 0 ⋆
          (cell64 (rt' + 33672#64) σ.scr ⋆
            cell64 (rt' + 33680#64) (BitVec.ofNat 64 σ.scrLimbs.length) ⋆
            array64 σ.scr σ.scrLimbs ⋆ lcnfHeap σ.objs ⋆ R)) m := by
      dsimp only [HState.mem, Runtime.Spec.BigNum.bigNumRtInv] at hmem
      simp only [region_zero]
      have hcomm :
          (rtC0Inv rt' σ.st ⋆ cell64 (rt' + 33672#64) σ.scr ⋆
            cell64 (rt' + 33680#64) (BitVec.ofNat 64 σ.scrLimbs.length) ⋆
            array64 σ.scr σ.scrLimbs ⋆ lcnfHeap σ.objs ⋆ R) =
          (rtC0Inv rt' σ.st ⋆ emp ⋆ emp ⋆
            (cell64 (rt' + 33672#64) σ.scr ⋆
              cell64 (rt' + 33680#64) (BitVec.ofNat 64 σ.scrLimbs.length) ⋆
              array64 σ.scr σ.scrLimbs ⋆ lcnfHeap σ.objs ⋆ R)) := by
        simp only [emp_sep, sep_assoc]
      rw [← hcomm]
      exact hmem
    rw [linkC0RtWithFfiEnv_rt _ _
      (by decide : "lcnf_ffi_restore_scratch" ∉ f3KernelMod.fns.map Fn.name)
      (by decide : "lcnf_ffi_restore_scratch" ∈ rtWithFfiFnNames)]
    apply ffiEnv_le_rtC0WithFfiEnv
    refine ⟨by decide,
      Env.Sat.has ffiEnv_sat (List.mem_of_getElem? (i := 2) rfl) (by xfree) _ _ _ _ ?_⟩
    refine ⟨σ.st, σ.st.hdr.s_end, σ.st.hdr.s_end, 0, 0, _,
      rfl, by simp, rfl, by simp [hsavedEq], hmemScr, ?_⟩
    intro stRestored m' hpmExcept hEnd hRem hmemRestored
    have hEnd' : stRestored.hdr.s_end = σ.st.hdr.s_end := hsavedEq ▸ hEnd
    have hRem' : stRestored.rem = σ.st.rem := by simpa using hRem
    have hpm : stRestored.PreservesMeta σ.st :=
      RtC0State.preservesMeta_of_exceptEnd hpmExcept hEnd'
    have hbd : stRestored.Bounded48 := by
      simpa [RtC0State.Bounded48, hpm.2.2.2.1] using hinv.1
    have hinv' : HInv rt' { σ with st := stRestored } :=
      ⟨hbd, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2.1, hinv.2.2.2.2.2⟩
    have hmem' : ({ σ with st := stRestored }.mem rt' ⋆ R) m' := by
      dsimp only [HState.mem, Runtime.Spec.BigNum.bigNumRtInv]
      have hcomm :
          (rtC0Inv rt' stRestored ⋆ cell64 (rt' + 33672#64) σ.scr ⋆
            cell64 (rt' + 33680#64) (BitVec.ofNat 64 σ.scrLimbs.length) ⋆
            array64 σ.scr σ.scrLimbs ⋆ lcnfHeap σ.objs ⋆ R) =
          (rtC0Inv rt' stRestored ⋆
            (cell64 (rt' + 33672#64) σ.scr ⋆
              cell64 (rt' + 33680#64) (BitVec.ofNat 64 σ.scrLimbs.length) ⋆
              array64 σ.scr σ.scrLimbs ⋆ lcnfHeap σ.objs ⋆ R)) := by
        ac_rfl
      rw [hcomm]
      exact hmemRestored
    exact (hcont stRestored hpmExcept hEnd' hRem').2.2 m' hinv' hmem'

theorem f3MixLcMod_hModuleOk : HModuleOk f3Delta (f3MixLcMod.stripExts f3Exts) := by
  intro d hd rt as σ Q X _ hpm hcall
  simp only [LcModule.stripExts, f3MixLcMod] at hd
  rcases List.mem_singleton.mp hd with rfl
  simp only [f3Delta, f3MixCallerDecl, ↓reduceIte, f3MixCallerHSpec] at hcall
  rcases hcall with ⟨ba, baObj, rfl, hmem, haddr, hcan, hcont⟩
  simp only [f3MixCallerDecl, HValEnv.bindAll]
  -- Step 1: f3GetEnd (`passRt := true`, 0 LCNF args)
  rw [HWp.eq_1, HVal.wp.eq_10]
  have hnp1 : isPrimName "LeanQbeTest.T.LcnfC0ExternF3Common.f3GetEnd" = false := by decide
  simp only [HValEnv.evalArgsOwn.eq_1, hnp1, Bool.false_eq_true, ↓reduceIte,
    List.length_nil, show 0 ≤ regArgs from by decide]
  refine ⟨(fun r σ' => r = Word.i64 σ.st.hdr.s_end ∧ σ' = σ), (fun _ _ => False), ?_, ?_, ?_⟩
  · rw [f3Delta_getEnd (.inl rfl)]
    dsimp only [f3GetEndHSpec]
    exact ⟨rfl, rfl, rfl⟩
  · rintro r1 σ1 ⟨h1, h2⟩
    subst h1 h2
    refine ⟨Word.i64 σ1.st.hdr.s_end, rfl, ?_⟩
    -- Step 2: f3BaLen (`passRt := false`, `@& ByteArray`)
    rw [HWp.eq_1, HVal.wp.eq_10]
    have hnp2 : isPrimName "LeanQbeTest.T.LcnfC0ExternF3Common.f3BaLen" = false := by decide
    simp only [HValEnv.evalArgsOwn.eq_2, HValEnv.evalArgsOwn.eq_1, HValEnv.evalArgOwn,
      HValEnv.set, hnp2, Bool.false_eq_true, ↓reduceIte,
      List.length_cons, List.length_nil, show 0 + 1 ≤ regArgs from by decide]
    refine ⟨(fun r σ' => r = Word.i64 (BitVec.ofNat 64 baObj.scalarData.length) ∧ σ' = σ1),
      (fun _ _ => False), ?_, ?_, ?_⟩
    · rw [f3Delta_baLen (.inl rfl)]
      dsimp only [f3BaLenHSpec]
      exact ⟨ba, baObj, rfl, hmem, haddr, hcan, rfl, rfl⟩
    · rintro r2 σ2 ⟨h1b, h2b⟩
      subst h1b h2b
      refine ⟨Word.i64 (BitVec.ofNat 64 baObj.scalarData.length), rfl, ?_⟩
      -- Step 3: f3RestoreScratch (`passRt := true, c0Void := true`)
      rw [HWp.eq_1, HVal.wp.eq_10]
      have hnp3 : isPrimName "LeanQbeTest.T.LcnfC0ExternF3Common.f3RestoreScratch" = false := by
        decide
      simp only [HValEnv.evalArgsOwn.eq_2, HValEnv.evalArgsOwn.eq_1, HValEnv.evalArgOwn,
        HValEnv.set, hnp3, Bool.false_eq_true, ↓reduceIte,
        List.length_cons, List.length_nil, show 0 + 1 ≤ regArgs from by decide]
      refine ⟨(fun r σ' => ∃ st' : RtC0State,
          r = Word.i64 1#64 ∧ σ' = { σ2 with st := st' } ∧
          st'.PreservesMetaExceptEnd σ2.st ∧
          st'.hdr.s_end = σ2.st.hdr.s_end ∧ st'.rem = σ2.st.rem),
        (fun _ _ => False), ?_, ?_, ?_⟩
      · rw [f3Delta_restoreScratch (.inl rfl)]
        dsimp only [f3MixRestoreHSpec]
        exact ⟨rfl, fun st' h1c h2c h3c => ⟨st', rfl, rfl, h1c, h2c, h3c⟩⟩
      · rintro r3 σ3 ⟨st', h1d, h2d, hpmEx, hEnd, hRem⟩
        subst h1d h2d
        refine ⟨Word.i64 1#64, rfl, ?_⟩
        -- Step 4: f3AddK (`passRt := false`, zero-exit user C0 kernel `f3_add_k`)
        rw [HWp.eq_1, HVal.wp.eq_10]
        have hnp4 : isPrimName "LeanQbeTest.T.LcnfC0ExternF3Common.f3AddK" = false := by decide
        simp only [HValEnv.evalArgsOwn.eq_2, HValEnv.evalArgsOwn.eq_1, HValEnv.evalArgOwn,
          HValEnv.set, hnp4, Bool.false_eq_true, ↓reduceIte,
          List.length_cons, List.length_nil, show 0 + 1 ≤ regArgs from by decide]
        refine ⟨(fun r σ' =>
            r = Word.i64 (BitVec.ofNat 64 baObj.scalarData.length + 42#64) ∧
            σ' = { σ2 with st := st' }),
          (fun _ _ => False), ?_, ?_, ?_⟩
        · rw [f3Delta_addK (.inl rfl)]
          dsimp only [f3AddKHSpec]
          exact ⟨BitVec.ofNat 64 baObj.scalarData.length, rfl, rfl, rfl⟩
        · rintro r4 σ4 ⟨h1e, h2e⟩
          subst h1e h2e
          refine ⟨Word.i64 (BitVec.ofNat 64 baObj.scalarData.length + 42#64), rfl, ?_⟩
          simp only [HWp.eq_5, HValEnv.evalArgAt, HValEnv.set, LcTy.toTTy, ↓reduceIte]
          exact hcont st' hpmEx hEnd hRem
        · exact fun _ _ hf => hf.elim
      · exact fun _ _ hf => hf.elim
    · exact fun _ _ hf => hf.elim
  · exact fun _ _ hf => hf.elim

/-- Closed Tier-T `Spec` for `mangleLc "LeanQbeTest.T.LcnfC0ExternF3Common.f3MixCaller"`. -/
@[expose] def f3MixCallerTopSpec : Spec [i64, i64] [i64] := fun (rt, ba, ()) m Q _ =>
  ∃ (σ : HState) (baObj : LcnfObj) (R : Mem 64 → Prop),
    HInv rt σ ∧ (σ.mem rt ⋆ R) m ∧
    baObj ∈ σ.objs ∧ baObj.addr = ba ∧ BaCanon baObj ∧
    ∀ st' m',
      st'.PreservesMetaExceptEnd σ.st →
      st'.hdr.s_end = σ.st.hdr.s_end →
      st'.rem = σ.st.rem →
      HInv rt { σ with st := st' } →
      ({ σ with st := st' }.mem rt ⋆ R) m' →
      Q (BitVec.ofNat 64 baObj.scalarData.length + 42#64, ()) m'

theorem f3MixCallerTopSpec_xfree (args : Tup Val [i64, i64]) (m : Mem 64)
    (Q : Post [i64]) (X X' : XPost) :
    f3MixCallerTopSpec args m Q X → f3MixCallerTopSpec args m Q X' := by
  intro h
  exact h

private theorem f3Delta_mixCaller :
    f3Delta f3MixCallerDecl.name = f3MixCallerHSpec := by
  funext ws σ Q X
  dsimp only [f3Delta, f3MixCallerDecl]
  rw [ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]

theorem f3MixCallerTopSpec_le {rt ba : BitVec 64} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (h : f3MixCallerTopSpec (rt, ba, ()) m Q X) :
    liftDeclSpecWithLits (firstOrderLEnvExts f3MixLcMod f3Exts false).bigNatLits
      (f3Delta f3MixCallerDecl.name) f3MixCallerDecl.params f3MixCallerDecl.retTy
      (rt, ba, ()) m Q X := by
  rcases h with ⟨σ, baObj, R, hinv, hmem, hbaMem, haddr, hcan, hcont⟩
  refine ⟨σ, R, by simp [f3MixCallerDecl, regArgs], hinv,
    by simp [OnceCellGlobalsOk, firstOrderLEnvExts], hmem, ?_⟩
  rw [f3Delta_mixCaller]
  dsimp only [f3MixCallerHSpec]
  refine ⟨ba, baObj,
    (by
      dsimp only [f3MixCallerDecl, regArgs, List.map, List.drop, LcTy.toTTy]
      simp only [spilledWords, List.append_nil]
      rfl),
    hbaMem, haddr, hcan, fun st' hpmEx hEnd hRem => ⟨rfl, ?_⟩⟩
  intro m' hinv' _ hmem'
  exact hcont st' m' hpmEx hEnd hRem hinv' hmem'


#assert_std3 f3KernelMod_acyc
#assert_std3 fnF3AddK_wf
#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``f3KernelMod_moduleOk, ``f3Exts_valid, ``f3RealLc_fo, ``f3RealLc_lower, ``f3RealLc_acyc,
  ``f3RealTfs_wf, ``f3MixLcMod_fo, ``f3MixLcMod_lower, ``f3MixLcMod_acyc, ``f3MixLcMod_noLoop,
  ``f3MixTfs_wf, ``matchesSym_cases, ``lcnfHeap_focus_local, ``baObj_mem_of_lcnfHeap,
  ``f3Delta_baLen, ``f3Delta_addK, ``f3Delta_getEnd, ``f3Delta_restoreScratch, ``f3Delta_extsOk,
  ``f3Delta_mix_retTyped, ``f3Delta_extsEnv_le, ``f3MixLcMod_hModuleOk,
  ``f3MixCallerTopSpec_xfree, ``f3Delta_mixCaller, ``f3MixCallerTopSpec_le]

end LeanQbeTest.T.LcnfC0ExternF3Common
