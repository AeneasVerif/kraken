/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.FastInterp.IrPrepass
import LeanQbe.T.FastInterp.IrPrepassLemmas
import LeanQbe.T.Examples.FastInterp.KissatFiPrepass
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.FastInterp.Entry
meta import LeanQbe.T.FastInterp.IrPrepass
meta import LeanQbe.T.Examples.FastInterp.KissatFiPrepass
meta import LeanQbe.T.Examples.FastInterp.KissatFi
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# FastInterp IR Pre-Pass `Kissat` Prefetch & Plan Tests (`IrPrepass.KissatPrefetch`)

Sharded from `FastInterpIrPrepassTest` (Sections 3, 3a `kissatFiPlan`, & 3c): opaque
instantiations `kissatOptDual_opaque_inst` / `kissatOptDualNoInl_opaque_inst`, `kissatFiPlan`
structure, and synthetic `.prefetch` no-op verification on 419-fn `kissatFiMod`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterp.IrPrepass.KissatPrefetch

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.FastInterp
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Kissat.Src.Full (kissatModule)
open LeanQbe.T.Examples.Kissat.Proofs.Full

private def fnCodeSlice (P : Prog) (nm : String) : Array Instr :=
  match P.findFn nm with
  | none => #[]
  | some idx =>
    match P.fns[idx]? with
    | none => #[]
    | some info => P.code.extract info.entry.toNat (info.entry.toNat + info.codeLen.toNat)

private def hasMulI (code : Array Instr) : Bool :=
  code.any fun | .mulI .. => true | _ => false

private def hasTrap (code : Array Instr) : Bool :=
  code.any fun | .trap => true | _ => false

mutual
private def countPrefetchTF {rs : List Ty} : TFlat rs → Nat
  | .let_ (ts := ts) op k =>
    let here := match ts, op with
      | [], ⟨.prefetch _, _⟩ => 1
      | _, _ => 0
    here + countPrefetchTF k
  | .load _ _ k | .store _ _ k | .call _ _ _ k _ => countPrefetchTF k
  | .jnz _ t e => countPrefetchTF t + countPrefetchTF e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => 0
  | .group bs k => countPrefetchBs bs + countPrefetchTF k
  | .roAddr _ k | .fnAddr _ k | .callTable _ _ _ _ k | .callInd _ _ _ k => countPrefetchTF k
  | .stackalloc _ _ _ body k => countPrefetchTF body + countPrefetchTF k

private def countPrefetchBs {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Nat
  | _, .nil => 0
  | _, .cons b bs => countPrefetchTF b + countPrefetchBs bs
end

private theorem kissatOptDual_opaque_inst {prog : Prog}
    (hc : FastInterp.compile kissatFiOptDualMod = .ok prog)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    let rc := runFastInterpRc (kissatFiOptDual_verified6 hc) bs1 bs2 n trivial hFit
    (rc = 0 ∨ rc = 10 ∨ rc = 20) ∧
    (rc = 20 → ∃ cnf, parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Unsat) ∧
    (rc = 10 → ∃ cnf α, parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Sat α) :=
  kissatFiOptDual_runFastInterpRc_sound hc bs1 bs2 n hFit

private theorem kissatOptDualNoInl_opaque_inst {prog : Prog}
    (hc : FastInterp.compile (mkKissatFiOptDualNoInlMod ()) = .ok prog)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    let rc := runFastInterpRc (kissatFiOptDualNoInl_verified6 rfl hc) bs1 bs2 n trivial hFit
    (rc = 0 ∨ rc = 10 ∨ rc = 20) ∧
    (rc = 20 → ∃ cnf, parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Unsat) ∧
    (rc = 10 → ∃ cnf α, parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Sat α) :=
  kissatFiOptDualNoInl_runFastInterpRc_sound rfl hc bs1 bs2 n hFit

#guard
  let ka := planFor kissatFiPlan "kitten_analyze"
  let ks := planFor kissatFiPlan "kitten_solve"
  let km := planFor kissatFiPlan "kissat_minimize_literal"
  let ksb := planFor kissatFiPlan "kissat_shrink_block"
  let kbt := planFor kissatFiPlan "kissat_backtrack_without_updating_phases"
  let kba := planFor kissatFiPlan "kissat_bump_analyzed"
  let kdu := planFor kissatFiPlan "kissat_deduce_first_uip_clause"
  let knc := planFor kissatFiPlan "kissat_new_clause"
  let kpc := planFor kissatFiPlan "kissat_parse_clause"
  let kfu := planFor kissatFiPlan "f64u_from_u64"
  let krp := planFor kissatFiPlan "f64u_round_pack"
  !(kissatFiPlan.any fun (_, cs) => cs.contains "f64u_add") &&
  !(ks.contains "kitten_propagate") &&
  ka.contains "kitten_add_ticks" &&
  ka.contains "kitten_move_to_front" &&
  ka.contains "kitten_assign" &&
  ka.contains "kitten_analyze_clause" &&
  ks.contains "kitten_analyze" &&
  ks.contains "kitten_assign" &&
  ks.contains "kitten_analyze_clause" &&
  km.contains "kissat_minimize_mark" &&
  ksb.contains "kissat_shrink_lower_literal" &&
  kbt.contains "kissat_push_heap" &&
  kba.contains "kissat_bump_variable" &&
  kba.contains "kissat_move_to_front" &&
  kdu.contains "kissat_analyze_reason" &&
  knc.contains "kissat_mark_added_literal" &&
  knc.contains "kissat_push_watch" &&
  kpc.contains "kissat_activate_literal" &&
  kfu.contains "f64u_msb64" &&
  !(krp.contains "f64u_msb64") &&
  (kissatFiPlan.map Prod.fst).eraseDups == kissatFiPlan.map Prod.fst

/-! ## Synthetic `.prefetch` in `419`-Fn `KissatFi` (`0` Traps, Raw & Prepass) -/

private def isKissatPfTarget (nm : Sym) : Bool :=
  nm == "kissat_solve_fi" || nm == "kissat_solve_bytes" || nm == "kissat_search_propagate" ||
  nm == "kissat_propagate_ignore_hot" || nm == "kissat_propagate_ignore" ||
  nm == "kissat_propagate_beyond_conflicts"

private def addSyntheticPrefetchBody (nm : Sym) :
    (as rs : List Ty) → Func as rs → Func as rs
  | [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64], body =>
    if nm == "kissat_solve_fi" then
      fun V L (p1, l1, p2, l2, po, n, ()) =>
        .let_ (Op.mk (.mul i64) (.var l1, .imm 17#64, ())) fun (off, ()) =>
        .let_ (Op.mk (.add i64) (.var p1, .var off, ())) fun (addr, ()) =>
        .let_ (Op.mk (.prefetch .t0) (.var addr, ())) fun _ =>
        .let_ (Op.mk (.prefetch .t1) (.var p1, ())) fun _ =>
        body V L (p1, l1, p2, l2, po, n, ())
    else body
  | .bits 64 :: _, _, body =>
    if nm == "kissat_solve_bytes" || nm == "kissat_search_propagate" then
      fun V L (a0, restVs) =>
        .let_ (Op.mk (.prefetch .t0) (.var a0, ())) fun _ =>
        .let_ (Op.mk (.prefetch .t1) (.var a0, ())) fun _ =>
        body V L (a0, restVs)
    else body
  | _, _, body => body

private def addSyntheticPrefetchFn (f : Fn) : Fn :=
  { f with body := addSyntheticPrefetchBody f.name f.as f.rs f.body }

private theorem addSyntheticPrefetchBody_wf (nm : Sym) (as rs : List Ty) (body : Func as rs)
    (hf : body.Wf) : (addSyntheticPrefetchBody nm as rs body).Wf := by
  unfold addSyntheticPrefetchBody
  split
  · by_cases hnm : nm == "kissat_solve_fi"
    · simp only [hnm, ↓reduceIte]
      intro V₁ V₂ L₁ L₂ xs₁ xs₂
      rcases xs₁ with ⟨p1₁, l1₁, p2₁, l2₁, po₁, n₁, ⟨⟩⟩
      rcases xs₂ with ⟨p1₂, l1₂, p2₂, l2₂, po₂, n₂, ⟨⟩⟩
      have hl1 : ⟨i64, (l1₁, l1₂)⟩ ∈
          Tup.zip (as := [i64, i64, i64, i64, i64, i64])
            (p1₁, l1₁, p2₁, l2₁, po₁, n₁, ()) (p1₂, l1₂, p2₂, l2₂, po₂, n₂, ()) := by
        simp [Tup.zip]
      refine .let_ (.mk _ (.cons (.var hl1) (.cons (.imm _) .nil))) fun off₁ off₂ => ?_
      rcases off₁ with ⟨o1, ⟨⟩⟩; rcases off₂ with ⟨o2, ⟨⟩⟩
      refine .let_
        (.mk _ (.cons (.var (by simp [Tup.zip])) (.cons (.var (by simp [Tup.zip])) .nil)))
        fun addr₁ addr₂ => ?_
      rcases addr₁ with ⟨a1, ⟨⟩⟩; rcases addr₂ with ⟨a2, ⟨⟩⟩
      refine .let_ (.mk _ (.cons (.var (by simp [Tup.zip])) .nil)) fun u₁ u₂ => ?_
      rcases u₁ with ⟨⟩; rcases u₂ with ⟨⟩
      refine .let_ (.mk _ (.cons (.var (by simp [Tup.zip])) .nil)) fun v₁ v₂ => ?_
      rcases v₁ with ⟨⟩; rcases v₂ with ⟨⟩
      exact (hf V₁ V₂ L₁ L₂ (p1₁, l1₁, p2₁, l2₁, po₁, n₁, ())
        (p1₂, l1₂, p2₂, l2₂, po₂, n₂, ())).weaken
        (fun p hm => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) (fun _ hm => hm)
    · simp only [hnm, Bool.false_eq_true, ↓reduceIte]; exact hf
  · cases hnm : (nm == "kissat_solve_bytes" || nm == "kissat_search_propagate")
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hf
    · simp only [↓reduceIte]
      intro V₁ V₂ L₁ L₂ xs₁ xs₂
      rcases xs₁ with ⟨a1, r1⟩; rcases xs₂ with ⟨a2, r2⟩
      refine .let_ (.mk _ (.cons (.var (by simp [Tup.zip, i64])) .nil)) fun u₁ u₂ => ?_
      rcases u₁ with ⟨⟩; rcases u₂ with ⟨⟩
      refine .let_ (.mk _ (.cons (.var (by simp [Tup.zip, i64])) .nil)) fun v₁ v₂ => ?_
      rcases v₁ with ⟨⟩; rcases v₂ with ⟨⟩
      simpa [Tup.zip] using hf V₁ V₂ L₁ L₂ (a1, r1) (a2, r2)
  · exact hf

private theorem addSyntheticPrefetchBody_callsOk {allowed : List SigEntry} {exits : List Sym}
    (nm : Sym) (as rs : List Ty) (body : Func as rs)
    (hc : (body (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((addSyntheticPrefetchBody nm as rs body) (fun _ => Unit) (fun _ => Unit)
      (Tup.units as)).callsOk allowed exits := by
  unfold addSyntheticPrefetchBody
  split
  · cases nm == "kissat_solve_fi" <;> exact hc
  · cases (nm == "kissat_solve_bytes" || nm == "kissat_search_propagate") <;> exact hc
  · exact hc

private theorem addSyntheticPrefetchBody_spec {Γ : Env}
    (nm : Sym) (as rs : List Ty) (body : Func as rs)
    (xs : Tup Val as) (m : Mem 64) (Q : Post rs) (X : XPost)
    (h : Func.wp Γ body xs m Q X) :
    Func.wp Γ (addSyntheticPrefetchBody nm as rs body) xs m Q X := by
  unfold addSyntheticPrefetchBody
  split
  · cases nm == "kissat_solve_fi"
    · exact h
    · rcases xs with ⟨p1, l1, p2, l2, po, n, ⟨⟩⟩; exact h
  · cases (nm == "kissat_solve_bytes" || nm == "kissat_search_propagate")
    · exact h
    · rcases xs with ⟨a0, restVs⟩; exact h
  · exact h

private def kissatFiPrefetchMod : Module :=
  kissatFiMod.mapFns addSyntheticPrefetchFn

private def selOptFn : Bool → Fn → Fn
  | true, f => fiPrepassFn f
  | false, f => f

private theorem selOptFn_name (b : Bool) (f : Fn) : (selOptFn b f).name = f.name := by
  cases b <;> rfl

private theorem selOptFn_as (b : Bool) (f : Fn) : (selOptFn b f).as = f.as := by
  cases b <;> rfl

private theorem selOptFn_rs (b : Bool) (f : Fn) : (selOptFn b f).rs = f.rs := by
  cases b <;> rfl

private theorem selOptFn_wf (b : Bool) (f : Fn) (hf : f.Wf) : (selOptFn b f).Wf := by
  cases b
  · exact hf
  · exact fiPrepassFn_wf f

private theorem selOptFn_callsOk {allowed : List SigEntry} {exits : List Sym}
    (b : Bool) (f : Fn) (hf : f.Wf) (hc : f.callsOk allowed exits) :
    (selOptFn b f).callsOk allowed exits := by
  cases b
  · exact hc
  · exact fiPrepassFn_callsOk hf hc

private theorem selOptFn_spec {Γ : Env} (b : Bool) (f : Fn) (hf : f.Wf) :
    ∀ xs m Q X,
      Func.wp Γ f.body (selOptFn_as b f ▸ xs) m
        (fun r m' => Q ((selOptFn_rs b f).symm ▸ r) m') X →
      Func.wp Γ (selOptFn b f).body xs m Q X := by
  cases b
  · intro xs m Q X hwp; exact hwp
  · intro xs m Q X hwp; exact fiPrepassFn_spec hf hwp

private def kissatFiPrefetchSelOptFn (f : Fn) : Fn :=
  selOptFn (isKissatPfTarget f.name) f

private def kissatFiPrefetchSelOptMod : Module :=
  kissatFiPrefetchMod.mapFns kissatFiPrefetchSelOptFn

private theorem kissatFiPrefetchMod_ok :
    ModuleOk (kissatFiDualEnvOf kissatDualPkg) kissatFiPrefetchMod :=
  Module.mapFns_ok
    (kissatFiModOfDual_moduleOk kissatDualPkg rfl rfl kissatDualPkg_fresh_fi)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun f hf => addSyntheticPrefetchBody_wf f.name f.as f.rs f.body hf)
    (fun _ _ f _ hc => addSyntheticPrefetchBody_callsOk f.name f.as f.rs f.body hc)
    (fun f _ xs m Q X h => addSyntheticPrefetchBody_spec f.name f.as f.rs f.body xs m Q X h)

private theorem kissatFiPrefetch_entry_mem :
    addSyntheticPrefetchFn kissat_solve_fi ∈ kissatFiPrefetchMod.fns :=
  List.mem_map_of_mem (kissatFiModOf_entry_mem kissatDualPkg.toKissatUnsatPkg)

private theorem kissatFiPrefetch_spec6At :
    Spec6At (kissatFiDualEnvOf kissatDualPkg) kissatFiPrefetchMod
      (addSyntheticPrefetchFn kissat_solve_fi)
      (fun _ _ _ => True) KissatFiBase0DualPost :=
  Spec6At.mapFns kissat_solve_fi_wf
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun f _ xs m Q X h => addSyntheticPrefetchBody_spec f.name f.as f.rs f.body xs m Q X h)
    (kissatFiDual_spec6At kissatDualPkg rfl rfl kissatDualPkg_fresh_fi)

private theorem kissatFiPrefetchSelOptMod_ok :
    ModuleOk (kissatFiDualEnvOf kissatDualPkg) kissatFiPrefetchSelOptMod :=
  Module.mapFns_ok kissatFiPrefetchMod_ok
    (fun f => selOptFn_name _ f) (fun f => selOptFn_as _ f) (fun f => selOptFn_rs _ f)
    (fun f hf => selOptFn_wf _ f hf)
    (fun _ _ f hf hc => selOptFn_callsOk _ f hf hc)
    (fun f hf => selOptFn_spec _ f hf)

private theorem kissatFiPrefetchSelOpt_spec6At :
    Spec6At (kissatFiDualEnvOf kissatDualPkg) kissatFiPrefetchSelOptMod
      (kissatFiPrefetchSelOptFn (addSyntheticPrefetchFn kissat_solve_fi))
      (fun _ _ _ => True) KissatFiBase0DualPost :=
  Spec6At.mapFns
    (addSyntheticPrefetchBody_wf kissat_solve_fi.name kissat_solve_fi.as kissat_solve_fi.rs
      kissat_solve_fi.body kissat_solve_fi_wf)
    (fun f => selOptFn_name _ f) (fun f => selOptFn_as _ f) (fun f => selOptFn_rs _ f)
    (fun f hf => selOptFn_spec _ f hf)
    kissatFiPrefetch_spec6At

private def sat3CnfStr : String :=
  "p cnf 3 3\n1 2 0\n-1 3 0\n-2 -3 0\n"

private def php32CnfStr : String :=
  "p cnf 6 9\n1 2 0\n3 4 0\n5 6 0\n-1 -3 0\n-1 -5 0\n-3 -5 0\n-2 -4 0\n-2 -6 0\n-4 -6 0\n"

#guard
  let pfBase := kissatFiMod.fns.foldl
    (fun acc fn => acc + countPrefetchTF (reifyFunc fn.body)) 0
  let pfBefore := kissatFiPrefetchMod.fns.foldl
    (fun acc fn => acc + countPrefetchTF (reifyFunc fn.body)) 0
  let optFlatFns := kissatFiPrefetchMod.fns.map fun fn =>
    if isKissatPfTarget fn.name then fiPrepassFnTFlat fn else fnToTFlatFn fn
  let pfAfter := optFlatFns.foldl (fun acc fn => acc + countPrefetchTF fn.body) 0
  match hRaw : FastInterp.compile kissatFiPrefetchMod,
        hOpt : FastInterp.compile kissatFiPrefetchSelOptMod,
        FastInterp.compileFlat [] optFlatFns with
  | .ok pRaw, .ok pOpt, .ok pFlat =>
    let vRaw := Verified6.ofSpec kissatFiPrefetchMod_ok rfl kissatFiPrefetch_entry_mem
      kissatFiPrefetch_spec6At hRaw
    let vOpt := Verified6.ofSpec kissatFiPrefetchSelOptMod_ok rfl
      (List.mem_map_of_mem kissatFiPrefetch_entry_mem) kissatFiPrefetchSelOpt_spec6At hOpt
    let satBs1 := kissatFiInput1 100000000 sat3CnfStr.toUTF8
    let phpBs1 := kissatFiInput1 100000000 php32CnfStr.toUTF8
    let work := 256 * 1024
    let checks :=
      pfBase == 15 && pfBefore == pfBase + 6 && pfAfter == 0 &&
      pRaw.fns.size == kissatModule.fns.length + 1 && pRaw.wf &&
      pOpt.fns.size == kissatModule.fns.length + 1 && pOpt.wf &&
      pFlat == pOpt &&
      !hasTrap pRaw.code && !hasTrap pOpt.code &&
      hasMulI (fnCodeSlice pRaw "kissat_solve_fi") &&
      !hasMulI (fnCodeSlice pOpt "kissat_solve_fi")
    if h1 : satBs1.size + ByteArray.empty.size + work < USize.size then
      if h2 : phpBs1.size + ByteArray.empty.size + work < USize.size then
        checks &&
        runFastInterpRc vRaw satBs1 ByteArray.empty work trivial h1 == 10 &&
        runFastInterpRc vRaw phpBs1 ByteArray.empty work trivial h2 == 20 &&
        runFastInterpRc vOpt satBs1 ByteArray.empty work trivial h1 == 10 &&
        runFastInterpRc vOpt phpBs1 ByteArray.empty work trivial h2 == 20
      else false
    else false
  | _, _, _ => false


#assert_std3 addSyntheticPrefetchBody_wf
#assert_std3 addSyntheticPrefetchBody_callsOk
#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``selOptFn_wf, ``selOptFn_callsOk, ``kissatFiPrefetch_entry_mem, ``kissatOptDual_opaque_inst,
  ``kissatOptDualNoInl_opaque_inst, ``addSyntheticPrefetchBody_spec, ``selOptFn_name,
  ``selOptFn_as, ``selOptFn_rs, ``selOptFn_spec, ``kissatFiPrefetchMod_ok,
  ``kissatFiPrefetch_spec6At, ``kissatFiPrefetchSelOptMod_ok, ``kissatFiPrefetchSelOpt_spec6At]

end LeanQbeTest.T.FastInterp.IrPrepass.KissatPrefetch
