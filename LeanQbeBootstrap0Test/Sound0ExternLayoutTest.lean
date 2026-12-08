module

import LeanQbe.T.Bootstrap0.Sound0
import LeanQbe.T.Bootstrap0.Bridge0Sound
import LeanQbe.T.Amd64.ScalarTarg
import Kraken.X64.PrintATT
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Bootstrap0.Sound0
meta import LeanQbe.T.Bootstrap0.Bridge0Sound

/-!
# Non-Vacuous Extern-Linked Concrete Layout Test (`S3-11` Regression)

Validates the `S3-11` fix in `LeanQbe.T.Bootstrap0.Sound0`:
1. Negative witness (`unlinked_missing_extern`): when `externs ≠ []` and `extProg` is omitted,
   `x64ScalarTarget.Defined unlinkedHost "ext_inc"` is provably `False`.
2. Positive linked layout (`bridge_leanqbe0Compile_linked_layout` &
   `leanqbe0Compile_sound_linked_layout`) with `externs = [{ name := "ext_inc", ... }] ≠ []`
   and real compiled `extProg` for `ext_inc(x) = x + 10#64` linked alongside
   `caller_add_ext(x) = ext_inc(x) + 5#64`.
3. Concrete `x64ScalarMach.step` execution (`linked_exec_all`, `linked_exec_27`: `27 ↦ 42`)
   and strict `#assert_std3` axiom audit.
-/

set_option autoImplicit false

section

namespace LeanQbeBootstrap0Test.Sound0ExternLayoutTest

open LeanQbe.T
open LeanQbe.T.Amd64
open LeanQbe.T.Bootstrap0

private def dirsOf (r : CompileRes0) : List Dir0 := match r with | .ok d _ => d | .err _ _ => []
private def maxSlOf (r : CompileRes0) : UInt32 := match r with | .ok _ m => m | .err _ _ => 0

/-! ## 1. Separately Compiled External Callee (`ext_inc(x) = x + 10#64`) -/

private def extIncFn0 : TFlatFn0 :=
  { name := 0
    as := [.b64]
    rs := [.b64]
    body := .let1 (.bin .add .b64) [.var 0, .immBits .W64 10] (.ret [.var 0]) }

private def extMod0 : TFlatModule0 := { fns := [extIncFn0], externs := [], exits := [] }
private def symNameExt (id : Sym0) : Sym := if id == 0 then "ext_inc" else s!"ext_sym_{id.toNat}"
private def extDirs : List Dir0 := dirsOf (leanqbe0Compile extMod0)
private def extMaxSl : UInt32 := maxSlOf (leanqbe0Compile extMod0)
private def extBounds0 : List (Sym0 × Nat) := (extMod0.computeBounds0 [] 0).getD []
private def extProg : List _root_.Directive := toAmd64Program symNameExt extDirs

private theorem ext_compile_ok : leanqbe0Compile extMod0 = .ok extDirs extMaxSl := by t_kernel_rfl
private theorem ext_bounds_ok : extMod0.computeBounds0 [] 0 = some extBounds0 := by t_kernel_rfl

private def linkedEnv : Env := fun nm as rs =>
  match nm, as, rs with
  | "ext_inc", [.bits 64], [.bits 64] => fun args m Q _ => Q (args.1 + 10#64, ()) m
  | "caller_add_ext", [.bits 64], [.bits 64] =>
    fun args m Q _ => Q (args.1 + 10#64 + 5#64, ()) m
  | _, _, _ => fun _ _ _ _ => False

private theorem ext_wp0 :
    ∀ fn ∈ extMod0.fns, ∀ (args : Tup Val (ty0ListToTy fn.as)) m Q X,
      linkedEnv (symNameExt fn.name) (ty0ListToTy fn.as) (ty0ListToTy fn.rs) args m Q X →
      wp0 linkedEnv symNameExt fn.rs (pushTup args []) [] Q X fn.body m := by
  intro fn hfn; simp only [extMod0, List.mem_singleton] at hfn; subst hfn
  change ∀ (args : Tup Val [i64]) m (Q : Post (ty0ListToTy [.b64])) X,
    linkedEnv "ext_inc" [i64] (ty0ListToTy [.b64]) args m Q X →
    wp0 linkedEnv symNameExt [.b64] [⟨i64, args.1⟩] [] Q X extIncFn0.body m
  intro args m Q X hΓ; rcases args with ⟨x, ⟨⟩⟩
  dsimp only [extIncFn0, linkedEnv] at hΓ ⊢
  rw [wp0_let1]
  have hev : evalArgs0Ty [⟨i64, x⟩] (ty0ListToTy (op0ArgTys (.bin .add .b64)))
      [.var 0, .immBits .W64 10] = some (x, 10#64, ()) := rfl
  rw [hev]
  dsimp only [ty0ToTy, op0ToOpCode, OpCode.wp, lift2, Ty.hasFloat]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [wp0_ret]
  exact hΓ

/-! ## 2. Caller C0/TFlat Module with Non-Empty `externs` (`caller_add_ext`) -/

private def callerAddExtTf : Frontend.C0.TFlatFn :=
  { name := "caller_add_ext"
    as := [i64]
    rs := [i64]
    flat := .call "ext_inc" (as := [i64]) [i64] (.var 0, ())
      (.let_ (op2 (.add i64) (.var 0) (.imm 5#64)) (.ret (.var 0, ()))) }

private def callerTfs : List Frontend.C0.TFlatFn := [callerAddExtTf]
private def callerExterns : List Extern := [{ name := "ext_inc", as := [i64], rs := [i64] }]
private def callerMod : Module :=
  { fns := callerTfs.map Frontend.C0.TFlatFn.toFn, externs := callerExterns, exits := [] }
private def callerBridgePair : TFlatModule0 × List (Sym × Sym0) :=
  (ofTFlatModule callerTfs callerExterns []).toOption.getD
    ({ fns := [], externs := [], exits := [] }, [])
private def callerMod0 : TFlatModule0 := callerBridgePair.1
private def callerTbl : List (Sym × Sym0) := callerBridgePair.2
private def callerDirs : List Dir0 := dirsOf (leanqbe0Compile callerMod0)
private def callerMaxSl : UInt32 := maxSlOf (leanqbe0Compile callerMod0)
private def extSymId : Sym0 := (lookupSymId? callerTbl "ext_inc").get!
private def callerExtBounds : List (Sym0 × Nat) :=
  [(extSymId, (lookupBound0 extBounds0 0).getD 0)]
private def callerBounds : List (Sym0 × Nat) :=
  (callerMod0.computeBounds0 callerExtBounds 0).getD []

private theorem caller_bridge_ok :
    ofTFlatModule callerTfs callerExterns [] = .ok (callerMod0, callerTbl) := by t_kernel_rfl
private theorem caller_compile_ok :
    leanqbe0Compile callerMod0 = .ok callerDirs callerMaxSl := by t_kernel_rfl
private theorem caller_bounds_ok :
    callerMod0.computeBounds0 callerExtBounds 0 = some callerBounds := by t_kernel_rfl
private theorem callerMod0_externs_eq :
    callerMod0.externs = [{ name := extSymId, as := [.b64], rs := [.b64] }] := by t_kernel_rfl
private theorem callerMod0_exits_eq : callerMod0.exits = [] := by t_kernel_rfl
private theorem unlinked_small :
    x64ScalarProgSmall (toAmd64Program (symNameOf callerTbl) callerDirs ++ []) = true := by
  t_kernel_rfl
private theorem linked_small :
    x64ScalarProgSmall
      (toAmd64Program (symNameOf callerTbl) callerDirs ++ [] ++ extProg) = true := by
  t_kernel_rfl

private theorem caller_moduleOk : ModuleOk linkedEnv callerMod := by
  refine Module.moduleOk_of_checkAcyclic (by t_kernel_rfl) (fun fn hmem => ?_)
    (fun fn hmem => ?_) <;>
  · simp only [callerMod, callerTfs, List.map_cons, List.map_nil, List.mem_singleton] at hmem
    subst hmem
    first
    | exact Frontend.C0.TFlatFn.toFn_wf _
    | (intro xs m Q X hΓ; rcases xs with ⟨a, ⟨⟩⟩
       dsimp only [callerAddExtTf, Frontend.C0.TFlatFn.toFn, Func.wp, denoteFunc,
         linkedEnv] at hΓ ⊢
       have hden : denote Val Cont
           (TFlat.call "ext_inc" (as := [i64]) [i64] (.var 0, ())
             (.let_ (op2 (.add i64) (.var 0) (.imm 5#64)) (.ret (.var 0, ()))) : TFlat [i64])
           (pushTup (f := Val) (as := [i64]) (a, ()) []) [] =
           Expr.call "ext_inc" (as := [i64]) (bs := [i64]) (Arg.var a, ()) (fun xs =>
             denote Val Cont (.let_ (op2 (.add i64) (.var 0) (.imm 5#64)) (.ret (.var 0, ())))
               (pushTup (f := Val) (as := [i64]) xs [⟨i64, a⟩]) []) := rfl
       rw [hden]; dsimp only [wp, vals, Arg.val]
       refine ⟨fun r m' => r = (a + 10#64, ()) ∧ m' = m, fun _ _ _ _ => False, ⟨rfl, rfl⟩,
         fun r m' ⟨hr, hm⟩ => ?_, fun _ _ _ _ hf => hf.elim⟩
       subst hr; subst hm
       have hx0 : denoteArg ([⟨i64, a + 10#64⟩, ⟨i64, a⟩]) (Arg.var 0 : Arg K i64) =
           some (Arg.var (a + 10#64)) := by simp [denoteArg, lookupV, listGet?, castTy]
       have hden2 : denote Val Cont
           (.let_ (op2 (.add i64) (.var 0) (.imm 5#64)) (.ret (.var 0, ())) : TFlat [i64])
           (pushTup (f := Val) (as := [i64]) (a + 10#64, ()) [⟨i64, a⟩]) [] =
           Expr.let_ (op2 (.add i64) (.var (a + 10#64)) (.imm 5#64))
             (fun xs => Expr.ret (.var xs.1, ())) := by
         dsimp only [denote, op2, denoteArgs, pushTup]; rw [hx0]; rfl
       rw [hden2]; dsimp only [wp, Op.wp, OpCode.wp, op2, lift2, vals, Arg.val]
       simpa [Ty.hasFloat] using hΓ)

/-! ## 3. Anti-Vacuity Negative Witness (Unlinked Host Omits `"ext_inc"`) -/

set_option warn.classDefReducibility false in
private def unlinkedHost : x64ScalarMach.Host :=
  x64ScalarLayout.layoutOf (toAmd64Program (symNameOf callerTbl) callerDirs ++ []) unlinked_small

/-- Negative witness for `S3-11`: omitting `extProg` leaves `"ext_inc"` undefined in the concrete
layout host, proving that quantifying over `Defined unlinkedHost "ext_inc"` was vacuous. -/
theorem unlinked_missing_extern :
    callerExterns ≠ [] ∧ ¬ x64ScalarTarget.Defined unlinkedHost "ext_inc" := by
  refine ⟨by decide, fun ⟨k, hk⟩ => ?_⟩
  have hl_prog := x64ScalarLayout.prog_layoutOf
    (toAmd64Program (symNameOf callerTbl) callerDirs ++ []) unlinked_small
  change x64ScalarMach.prog unlinkedHost = _ at hl_prog
  rw [hl_prog] at hk
  have hmem := mem_dirLabels0_of_getElem? hk
  have hnot : (dirLabels0 (toAmd64Program (symNameOf callerTbl) callerDirs ++ [])).all
      (fun s => decide (s ≠ "ext_inc")) = true := by t_kernel_rfl
  exact of_decide_eq_true (List.all_eq_true.mp hnot "ext_inc" hmem) rfl

/-! ## 4. Non-Vacuous Linked Host Soundness & Concrete Execution (`27 ↦ 42`) -/

set_option warn.classDefReducibility false in
private def linkedHost : x64ScalarMach.Host :=
  x64ScalarLayout.layoutOf
    (toAmd64Program (symNameOf callerTbl) callerDirs ++ [] ++ extProg) linked_small

private theorem ext_linked_spec (hu : x64ScalarTarget.LabelsUnique linkedHost) :
    x64ScalarTarget.Defined linkedHost "ext_inc" ∧
    x64ScalarTarget.FnSpec linkedHost "ext_inc"
      (linkedEnv "ext_inc" [i64] [i64]) ((lookupBound0 extBounds0 0).getD 0) 0 := by
  have hl_prog := x64ScalarLayout.prog_layoutOf
    (toAmd64Program (symNameOf callerTbl) callerDirs ++ [] ++ extProg) linked_small
  change x64ScalarMach.prog linkedHost = _ at hl_prog
  have hprog_inf :
      (toAmd64Program (symNameOf callerTbl) callerDirs ++ [] ++ extProg).IsInfixAt
        (x64ScalarMach.prog linkedHost) 0 :=
    ⟨[], by rw [hl_prog, List.drop_zero, List.append_nil]⟩
  have hinf_ext : extProg.IsInfixAt (x64ScalarMach.prog linkedHost)
      (0 + (toAmd64Program (symNameOf callerTbl) callerDirs ++ []).length) :=
    hprog_inf.append.2
  have hbd_ext := modBoundsOk0_of_computeBounds0
    (by t_kernel_rfl : extMod0.checkAcyclic0 = true) ext_bounds_ok (fun _ h => nomatch h)
  have hres := leanqbe0Compile_fnSpec (h := linkedHost) (symName := symNameExt) (Γ := linkedEnv)
    ext_compile_ok (by t_kernel_rfl) hinf_ext hu hbd_ext
    (fun _ h => nomatch h) (fun _ h => nomatch h) ext_wp0
  exact hres extIncFn0 (by simp [extMod0])

private theorem callerExtBounds_disj :
    ∀ exName ∈ callerExtBounds.map Prod.fst, exName ∉ callerMod0.fns.map TFlatFn0.name := by
  have hall : (callerExtBounds.map Prod.fst).all
      (fun exName => decide (exName ∉ callerMod0.fns.map TFlatFn0.name)) = true := by t_kernel_rfl
  exact fun exName hex => of_decide_eq_true (List.all_eq_true.mp hall exName hex)

/-- End-to-end non-vacuous `bridge_leanqbe0Compile_linked_layout` theorem with `externs ≠ []`,
proving unique labels, `PrintAsm0` parity, and `Defined`/`FnSpec` for both `"ext_inc"` and
`"caller_add_ext"`. -/
theorem linked_host_ok :
    callerExterns ≠ [] ∧
    x64ScalarTarget.LabelsUnique linkedHost ∧
    printAsm0 (toAmd64Program (symNameOf callerTbl) callerDirs) =
      Kraken.X64.toATT (toAmd64Program (symNameOf callerTbl) callerDirs) ∧
    x64ScalarTarget.Defined linkedHost "ext_inc" ∧
    x64ScalarTarget.Defined linkedHost "caller_add_ext" ∧
    x64ScalarTarget.FnSpec (as := [i64]) (bs := [i64]) linkedHost "caller_add_ext"
      (fun args m Q _ => Q (args.1 + 10#64 + 5#64, ()) m)
      ((lookupBound0 callerBounds (lookupSymId? callerTbl "caller_add_ext").get!).getD 0) 0 := by
  have hext_nd : (([] : List Sym) ++ dirLabels0 extProg).Nodup :=
    of_decide_eq_true (by t_kernel_rfl)
  have hext_disj_fn : ∀ g ∈ ([] : List Sym) ++ dirLabels0 extProg,
      ∀ fn ∈ callerTfs, fn.name ≠ g := by
    have hall : (([] : List Sym) ++ dirLabels0 extProg).all
        (fun g => callerTfs.all (fun fn => decide (fn.name ≠ g))) = true := by t_kernel_rfl
    intro g hg fn hfn
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hall g hg) fn hfn)
  have hext_noloc : ∀ l ∈ dirLabels0 extProg, symNoLocPrefix0 l = true :=
    List.all_eq_true.mp (by t_kernel_rfl : (dirLabels0 extProg).all symNoLocPrefix0 = true)
  have hspec_ext_eq : Env.ofModule callerMod linkedEnv "ext_inc" [i64] [i64] =
      linkedEnv "ext_inc" [i64] [i64] := by
    funext args m Q X
    exact propext ⟨fun h => h.2, fun h => ⟨by simp [callerMod, callerExterns, Module.sigs,
      Extern.sig], h⟩⟩
  obtain ⟨hu, hprint, hfns⟩ := bridge_leanqbe0Compile_linked_layout (Γ := linkedEnv)
    callerTfs callerExterns [] extProg
    caller_bridge_ok caller_compile_ok (by t_kernel_rfl) (of_decide_eq_true (by t_kernel_rfl))
    (List.all_eq_true.mp (by t_kernel_rfl :
      callerTfs.all (fun tf => tf.flat.wfCheck (pushTypes tf.as []) []) = true))
    (List.all_eq_true.mp (by t_kernel_rfl :
      callerTfs.all (fun tf => tflatIdxLtU32 tf.flat) = true))
    (by t_kernel_rfl) hext_nd hext_disj_fn
    (List.all_eq_true.mp (by t_kernel_rfl :
      callerTfs.all (fun tf => symNoLocPrefix0 tf.name) = true))
    (fun _ h => nomatch h) hext_noloc caller_bounds_ok callerExtBounds_disj
    linked_small caller_moduleOk
    (fun ex hex ex0 hex0 _ hu => by
      simp only [callerExterns, List.mem_singleton] at hex; subst hex
      rw [callerMod0_externs_eq, List.mem_singleton] at hex0; subst hex0
      have hbd_eq : (lookupBound0 callerBounds extSymId).getD 0 =
          (lookupBound0 extBounds0 0).getD 0 := by t_kernel_rfl
      obtain ⟨hd, hs⟩ := ext_linked_spec hu
      change x64ScalarTarget.Defined linkedHost "ext_inc" ∧
        x64ScalarTarget.FnSpec linkedHost "ext_inc"
          (Env.ofModule callerMod linkedEnv "ext_inc" [i64] [i64])
          ((lookupBound0 callerBounds extSymId).getD 0) 0
      rw [hspec_ext_eq, hbd_eq]; exact ⟨hd, hs⟩)
  obtain ⟨hdef_ext, _⟩ := ext_linked_spec hu
  obtain ⟨hdef, hspec⟩ := hfns callerAddExtTf (by simp [callerTfs])
  have hspec₀ : x64ScalarTarget.FnSpec (as := [i64]) (bs := [i64]) linkedHost "caller_add_ext"
      (Env.ofModule callerMod linkedEnv "caller_add_ext" [i64] [i64])
      ((lookupBound0 callerBounds (lookupSymId? callerTbl "caller_add_ext").get!).getD 0) 0 :=
    hspec
  have hspec_eq : Env.ofModule callerMod linkedEnv "caller_add_ext" [i64] [i64] =
      (fun (args : Tup Val [i64]) m Q _ => Q (args.1 + 10#64 + 5#64, ()) m) := by
    funext args m Q X
    exact propext ⟨fun h => h.2, fun h => ⟨by simp [callerMod, callerTfs, Module.sigs,
      Frontend.C0.TFlatFn.toFn, Fn.sig, callerAddExtTf], h⟩⟩
  rw [hspec_eq] at hspec₀
  exact ⟨by decide, hu, hprint, hdef_ext, hdef, hspec₀⟩

private def callerFn0Expected : TFlatFn0 :=
  { name := (lookupSymId? callerTbl "caller_add_ext").get!
    as := [.b64]
    rs := [.b64]
    body := .call extSymId [.b64] [.b64] [.var 0]
      (.let1 (.bin .add .b64) [.var 0, .immBits .W64 5] (.ret [.var 0])) }

private theorem callerMod0_fns_eq : callerMod0.fns = [callerFn0Expected] := by t_kernel_rfl

private theorem caller_wp0 :
    ∀ fn ∈ callerMod0.fns, ∀ (args : Tup Val (ty0ListToTy fn.as)) m Q X,
      linkedEnv (symNameOf callerTbl fn.name) (ty0ListToTy fn.as) (ty0ListToTy fn.rs)
        args m Q X →
      wp0 linkedEnv (symNameOf callerTbl) fn.rs (pushTup args []) [] Q X fn.body m := by
  intro fn hfn; rw [callerMod0_fns_eq, List.mem_singleton] at hfn; subst hfn
  have hnm_ext : symNameOf callerTbl extSymId = "ext_inc" := by t_kernel_rfl
  have hnm_caller : symNameOf callerTbl callerFn0Expected.name = "caller_add_ext" := by
    t_kernel_rfl
  rw [hnm_caller]
  change ∀ (args : Tup Val [i64]) m (Q : Post (ty0ListToTy [.b64])) X,
    linkedEnv "caller_add_ext" [i64] (ty0ListToTy [.b64]) args m Q X →
    wp0 linkedEnv (symNameOf callerTbl) [.b64] [⟨i64, args.1⟩] [] Q X callerFn0Expected.body m
  intro args m Q X hΓ; rcases args with ⟨x, ⟨⟩⟩
  dsimp only [callerFn0Expected, linkedEnv] at hΓ ⊢
  rw [wp0_call]
  have hev1 : evalArgs0Ty [⟨i64, x⟩] (ty0ListToTy [.b64]) [.var 0] = some (x, ()) := rfl
  rw [hev1, hnm_ext]
  refine ⟨fun r m' => r = (x + 10#64, ()) ∧ m' = m, fun _ _ _ _ => False,
    ⟨rfl, rfl⟩, fun r m' ⟨hr, hm⟩ => ?_, fun _ _ _ _ hf => hf.elim⟩
  subst hr; subst hm
  change wp0 linkedEnv (symNameOf callerTbl) [.b64] [⟨i64, x + 10#64⟩, ⟨i64, x⟩] [] Q X _ m'
  rw [wp0_let1]
  have hev2 : evalArgs0Ty [⟨i64, x + 10#64⟩, ⟨i64, x⟩]
      (ty0ListToTy (op0ArgTys (.bin .add .b64))) [.var 0, .immBits .W64 5] =
      some (x + 10#64, 5#64, ()) := rfl
  rw [hev2]
  dsimp only [ty0ToTy, op0ToOpCode, OpCode.wp, lift2, Ty.hasFloat]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [wp0_ret]
  exact hΓ

/-- Direct instantiation of `leanqbe0Compile_sound_linked_layout` with non-empty `externs ≠ []`. -/
theorem linked_sound_ok :
    callerMod0.externs ≠ [] ∧
    x64ScalarTarget.LabelsUnique linkedHost ∧
    ∀ fn ∈ callerMod0.fns,
      x64ScalarTarget.Defined linkedHost (symNameOf callerTbl fn.name) ∧
      x64ScalarTarget.FnSpec linkedHost (symNameOf callerTbl fn.name)
        (linkedEnv (symNameOf callerTbl fn.name) (ty0ListToTy fn.as) (ty0ListToTy fn.rs))
        ((lookupBound0 callerBounds fn.name).getD 0) 0 := by
  have hnd : (callerMod0.fns.map (fun fn => symNameOf callerTbl fn.name) ++
      callerMod0.exits.map (symNameOf callerTbl) ++ dirLabels0 extProg).Nodup :=
    of_decide_eq_true (by t_kernel_rfl)
  have hnoloc_fns : ∀ fn ∈ callerMod0.fns, symNoLocPrefix0 (symNameOf callerTbl fn.name) = true :=
    List.all_eq_true.mp (by t_kernel_rfl :
      callerMod0.fns.all (fun fn => symNoLocPrefix0 (symNameOf callerTbl fn.name)) = true)
  have hnoloc_ext : ∀ l ∈ dirLabels0 extProg, symNoLocPrefix0 l = true :=
    List.all_eq_true.mp (by t_kernel_rfl : (dirLabels0 extProg).all symNoLocPrefix0 = true)
  have hbd : ModBoundsOk0 callerMod0 0 (fun f => (lookupBound0 callerBounds f).getD 0) :=
    modBoundsOk0_of_computeBounds0 (by t_kernel_rfl) caller_bounds_ok callerExtBounds_disj
  have hnm_ext : symNameOf callerTbl extSymId = "ext_inc" := by t_kernel_rfl
  have hres := leanqbe0Compile_sound_linked_layout (symName := symNameOf callerTbl)
    (Γ := linkedEnv) (mod := callerMod0) (extProg := extProg)
    caller_compile_ok (by t_kernel_rfl) hnd hnoloc_fns
    (fun _ h => by rw [callerMod0_exits_eq] at h; cases h)
    hnoloc_ext linked_small hbd
    (fun ex hex hu => by
      rw [callerMod0_externs_eq, List.mem_singleton] at hex; subst hex
      have hbd_eq : (lookupBound0 callerBounds extSymId).getD 0 =
          (lookupBound0 extBounds0 0).getD 0 := by t_kernel_rfl
      obtain ⟨hd, hs⟩ := ext_linked_spec hu
      rw [hnm_ext, hbd_eq]; exact ⟨hd, hs⟩)
    caller_wp0
  exact ⟨fun h => (by rw [callerMod0_externs_eq] at h; cases h), hres⟩

/-- Concrete `x64ScalarMach.step` machine execution across the linked call boundary
(`caller_add_ext(x) = ext_inc(x) + 5 = x + 15`) for all `x : BitVec 64`. -/
theorem linked_exec_all (x : BitVec 64) :
    Eventually (x64ScalarMach.step linkedHost)
      (fun st => st.pc = 0x1234 ∧ st.data.regs.get64 .rax = x + 10#64 + 5#64)
      (x64ScalarMach.mkState
        (x64ScalarInit.initState (as := [i64])
          ((lookupBound0 callerBounds (lookupSymId? callerTbl "caller_add_ext").get!).getD 0)
          [] (x, ()))
        (x64ScalarMach.labelAddr linkedHost "caller_add_ext")) :=
  TargetInit.run_ret1_i64_of_fnSpec x64ScalarInit linkedHost linked_host_ok.2.2.2.2.2 [] (x, ())
    (x + 10#64 + 5#64) (of_decide_eq_true (by t_kernel_rfl)) (by decide) (by decide)
    (Q := fun r _ => r = (x + 10#64 + 5#64, ())) rfl (fun _ _ h => h)

/-- Concrete instance: `caller_add_ext(27#64) = 42#64` via linked `ext_inc(27#64) = 37#64`. -/
theorem linked_exec_27 :
    Eventually (x64ScalarMach.step linkedHost)
      (fun st => st.pc = 0x1234 ∧ st.data.regs.get64 .rax = 42#64)
      (x64ScalarMach.mkState
        (x64ScalarInit.initState (as := [i64])
          ((lookupBound0 callerBounds (lookupSymId? callerTbl "caller_add_ext").get!).getD 0)
          [] (27#64, ()))
        (x64ScalarMach.labelAddr linkedHost "caller_add_ext")) :=
  linked_exec_all 27#64

#assert_std3 leanqbe0Compile_sound_linked_layout
#assert_std3 bridge_leanqbe0Compile_linked_layout
#assert_std3 unlinked_missing_extern
#assert_std3 linked_host_ok
#assert_std3 linked_sound_ok
#assert_std3 linked_exec_all
#assert_std3 linked_exec_27

end LeanQbeBootstrap0Test.Sound0ExternLayoutTest
