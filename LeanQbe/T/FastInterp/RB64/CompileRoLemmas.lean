/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.CompileRoSimLemmas
public import LeanQbe.T.FlatInterpRo
import LeanQbe.T.FastInterp.RB64.SemLemmas
import LeanQbe.T.FastInterp.AVMFrameLemmas
import LeanQbe.T.FastInterp.CompileSoundCommon
import LeanQbe.T.FastInterp.EnvRelLemmas
import LeanQbe.T.FastInterp.WordDescrLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.FlatLemmas

/-!
# Top-Level `QBE IR → RB64` Soundness for SLRO, `fnAddr`, `callInd`, & `stackalloc`

Closes the unified `QbeToRB64.compileModuleRo` soundness stack strictly `<= std3` (A7-clean: zero
`FastInterp.Instr`/`CallBank` imports):
1. **General `wpRoInd` Soundness (`compileModuleRo_wpRoInd_of_envs`,
   `compileModuleRo_wpRoInd_acyclic`):** Total fuel-free `RB64.run` termination and separation-logic
   soundness for modules using `.roAddr`, `.fnAddr`, `.callInd`, `.callTable`, `.call`, and
   `.stackalloc` simultaneously (no `ModuleNoStackAlloc` gate!).
2. **`ModuleOkRo` & Legacy `ModuleOk` Corollaries (`compileModuleRo_wpRo_sound`,
   `compileModuleRo_wp_sound`):** Direct drop-in upgrades for existing `ModuleOkRo` and `ModuleOk`
   modules, including `.stackalloc`.
3. **Direct Operational Refinement (`compileModuleRo_interpRo_sound`):** Fuel-induction refinement
   from Stage A's `FlatInterpRo.interpFuncRoFull` to `RB64.run` for any `ModuleNoStackAlloc` module
   (supporting arbitrary recursion & mutual indirect recursion via `.fnAddr` + `.callInd` +
   `.roAddr` + `.data.rel.ro`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.FastInterp.RB64

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.FastInterp.QbeToRB64

/-! ## 1. Top-Level `wpRoInd`, `ModuleOkRo`, & `ModuleOk` Soundness -/

/-- Restrict an indirect-call specification environment `Ψ` to canonical sentinel handles of
functions at indices `< boundIdx`. -/
@[expose] def codeSpecRestrict (Ψ : CodeSpecEnv) (boundIdx : Nat) : CodeSpecEnv :=
  fun ptr as bs xs m P E =>
    (∃ i < boundIdx, ptr = (fnHandle (UInt32.ofNat i)).toBitVec) ∧ Ψ ptr as bs xs m P E

/-- Callees-first acyclic module soundness bundle for `wpRoInd`, supporting `.roAddr`, `.fnAddr`,
`.callInd`, `.callTable`, `.call`, and `.stackalloc` simultaneously. -/
structure AcyclicModuleRoInd (M : Module) (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) : Prop where
  fnWf : ∀ fn ∈ M.fns, fn.Wf
  directOk : ∀ (idx : Nat) (fn : Fn), M.fns[idx]? = some fn →
    ∀ xs m Q X, Γ fn.name fn.as fn.rs xs m Q X →
      Func.wpRoInd ro (Env.restrict Γ ((M.fns.take idx).map Fn.sig))
        (codeSpecRestrict Ψ idx) fn.body xs m Q X
  indOk : ∀ (idx : Nat) (fn : Fn), M.fns[idx]? = some fn →
    ∀ (as bs : List Ty) (xs : Tup Val as) (m : Mem 64) (Q : Post bs) (X : XPost),
      Ψ (fnHandle (UInt32.ofNat idx)).toBitVec as bs xs m Q X →
      ∃ (ha : fn.as = as) (hb : fn.rs = bs),
        Func.wpRoInd ro (Env.restrict Γ ((M.fns.take idx).map Fn.sig))
          (codeSpecRestrict Ψ idx) fn.body (ha ▸ xs) m (fun r m' => Q (hb ▸ r) m') X

/-- Top-level `wpRoInd` → `RB64.run` soundness given sound direct (`Γ`) and indirect (`Ψ`) callee
environments below `fnIdx`. -/
theorem compileModuleRo_wpRoInd_of_envs {M : Module} {roBase spInit : UInt64} {R : RB64.Prog}
    (hc : QbeToRB64.compileModuleRo M roBase spInit = .ok R)
    {ro : RoState} {roTable : List RoEntry} {roSize : Nat} {Γ : Env} {Ψ : CodeSpecEnv}
    {fnIdx spLo : Nat} {fn : Fn}
    (hbuild : buildRoTable M.rodata = .ok (roTable, roSize))
    (hRoAgree : RoLayoutAgree M ro roTable roBase)
    (hfnMem : fn ∈ M.fns) (hfnIdx : M.fns[fnIdx]? = some fn)
    (hwfFn : fn.Wf)
    (hDirect : DirectEnvSoundRo R M ro spLo spInit Γ fnIdx)
    (hInd : IndEnvSoundRo R M ro spLo spInit Ψ fnIdx)
    {args : Tup Val fn.as} {m_heap m_full : Mem 64} {Q : Post fn.rs}
    (hbud : spLo + R.totalStackBytes ≤ spInit.toNat)
    (hmem : (Eq ro.mem ⋆ Eq m_heap ⋆ region (BitVec.ofNat 64 spLo) (spInit.toNat - spLo)) m_full)
    (hwp : Func.wpRoInd ro Γ Ψ fn.body args m_heap Q (fun _ _ _ _ => False)) :
    ∃ (steps : Nat) (rets : Tup Val fn.rs) (m_heap' m_full' : Mem 64),
      RB64.run R steps (RB64.init R fn.name (encTup args) m_full) = .done (encTup rets) m_full' ∧
      (Eq ro.mem ⋆ Eq m_heap' ⋆ region (BitVec.ofNat 64 spLo) (spInit.toNat - spLo)) m_full' ∧
      Q rets m_heap' := by
  have hsp16 : spInit.toNat % 16 = 0 := (compileModuleRo_spInit hc).2
  have hszSb : R.fnStackBytes.size = M.fns.length := (compileModuleRo_fns_size hc).2.1
  rcases compileModuleRo_fn_info hc hfnMem with
    ⟨_, _, idx', info, _, hfnIdx', hpfns, _, hfind, _⟩
  have hidxEq : fnIdx = idx' := nodup_getElem?_inj (compileModuleRo_namesNodup hc)
    (by rw [List.getElem?_map, hfnIdx]; rfl)
    (by rw [List.getElem?_map, hfnIdx']; rfl)
  subst idx'
  have hfnLt : fnIdx < M.fns.length :=
    Nat.lt_of_not_ge (fun hge => by rw [List.getElem?_eq_none hge] at hfnIdx; cases hfnIdx)
  have hren := (Func.renorm_wpRoInd_iff hwfFn args m_heap Q (fun _ _ _ _ => False)).mpr hwp
  dsimp only [Func.wpRoInd, Func.renorm, denoteFunc] at hren
  let s0 := RB64.init R fn.name (encTup args) m_full
  have hs0 : s0 =
      { pc := info.entry.toNat
        frame := AVM.initFrame info.numSlots.toNat (encTup args)
        retCount := info.retCount.toNat
        mem := m_full
        stk := [] } := by
    dsimp only [s0, RB64.init]; rw [hfind]; dsimp only; rw [hpfns]
  have hbudFn : spLo + prefixStackBytes R.fnStackBytes (fnIdx + 1) ≤ spInit.toNat := by
    have hle : prefixStackBytes R.fnStackBytes (fnIdx + 1) ≤ R.totalStackBytes := by
      dsimp only [RB64.Prog.totalStackBytes]; rw [hszSb]
      exact prefixStackBytes_mono R.fnStackBytes (by omega)
    omega
  have hmemEmp : (Eq ro.mem ⋆ Eq m_heap ⋆ region (BitVec.ofNat 64 spLo) (spInit.toNat - spLo) ⋆
      emp) s0.mem := by
    rw [hs0]; dsimp only; rwa [sep_emp]
  obtain ⟨rets, m_heap', m_full', hQ, hmOut, hsim⟩ :=
    fnRo_wpRoInd_sim_of_envs hc hbuild hRoAgree hfnMem hfnIdx hpfns hDirect hInd
      (fun _ _ _ _ hf => hf) hren hbudFn (Nat.le_refl _) hsp16
      (by rw [hs0]; dsimp only [List.map, sumStackBytesNat]; omega)
      (by rw [hs0]) (by rw [hs0]) (by rw [hs0]) hmemEmp
  rw [sep_emp] at hmOut
  obtain ⟨steps, hrun⟩ := rb64SimCont_done_of_nil (by rw [hs0]) hsim
  exact ⟨steps, rets, m_heap', m_full', hrun, hmOut, hQ⟩

private theorem acyclicEnvSoundRo_take {M : Module} {roBase spInit : UInt64} {R : RB64.Prog}
    {ro : RoState} {roTable : List RoEntry} {roSize spLo : Nat} {Γ : Env} {Ψ : CodeSpecEnv}
    (hc : QbeToRB64.compileModuleRo M roBase spInit = .ok R)
    (hbuild : buildRoTable M.rodata = .ok (roTable, roSize))
    (hRoAgree : RoLayoutAgree M ro roTable roBase)
    (hAcyc : AcyclicModuleRoInd M ro Γ Ψ) :
    ∀ n : Nat, n ≤ M.fns.length →
      DirectEnvSoundRo R M ro spLo spInit (Env.restrict Γ ((M.fns.take n).map Fn.sig)) n ∧
      IndEnvSoundRo R M ro spLo spInit (codeSpecRestrict Ψ n) n
  | 0, _ =>
    ⟨fun _ _ _ _ _ _ _ ⟨hmem, _⟩ _ => by simp at hmem,
     fun _ _ _ _ _ _ _ ⟨⟨_, hi, _⟩, _⟩ _ => by omega⟩
  | n + 1, hle => by
    have hlt : n < M.fns.length := by omega
    obtain ⟨ihDir, ihInd⟩ := acyclicEnvSoundRo_take hc hbuild hRoAgree hAcyc n (by omega)
    have hnd := compileModuleRo_namesNodup hc
    have hfnIdx : M.fns[n]? = some M.fns[n] := List.getElem?_eq_getElem hlt
    have hfnMem : M.fns[n] ∈ M.fns := List.getElem_mem hlt
    rcases compileModuleRo_fn_info hc hfnMem with ⟨_, _, idx', cInfo, _, hfnIdx', hpI, _⟩
    have hidxEq : n = idx' := nodup_getElem?_inj hnd
      (by rw [List.getElem?_map, hfnIdx]; rfl)
      (by rw [List.getElem?_map, hfnIdx']; rfl)
    subst idx'
    constructor
    · intro f as bs xs m_cur PostC ExC ⟨hmem, hΓ⟩ hExFalse
      have htake : M.fns.take (n + 1) = M.fns.take n ++ [M.fns[n]] := by
        rw [List.take_add_one, hfnIdx]; rfl
      rw [htake, List.map_append, List.map_singleton, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hPrev | hCur
      · obtain ⟨cIdx, fn, cI, ha, hb, hnm, hcLt, hfnI, hpI', hrun⟩ :=
          ihDir f as bs xs m_cur PostC ExC ⟨hPrev, hΓ⟩ hExFalse
        refine ⟨cIdx, fn, cI, ha, hb, hnm, Nat.lt_succ_of_lt hcLt, hfnI, hpI', ?_⟩
        intro callerBase R_caller s_callee hbud
        exact hrun callerBase R_caller s_callee
          (Nat.le_trans (Nat.add_le_add_left
            (prefixStackBytes_mono R.fnStackBytes (Nat.le_succ n)) spLo) hbud)
      · have hfEq : M.fns[n].name = f := (congrArg Prod.fst hCur).symm
        have ha : M.fns[n].as = as := (congrArg (fun p => p.2.1) hCur).symm
        have hb : M.fns[n].rs = bs := (congrArg (fun p => p.2.2) hCur).symm
        refine ⟨n, M.fns[n], cInfo, ha, hb, hfEq, Nat.lt_succ_self n, hfnIdx, hpI, ?_⟩
        subst hfEq; subst ha; subst hb
        intro callerBase R_caller s_callee hbud hcbHi hcb16 hsum hpc hframe hrc hmemM
        have hwp := hAcyc.directOk n M.fns[n] hfnIdx xs m_cur PostC ExC hΓ
        have hren := (Func.renorm_wpRoInd_iff (hAcyc.fnWf _ hfnMem) xs m_cur PostC ExC).mpr hwp
        dsimp only [Func.wpRoInd, Func.renorm, denoteFunc] at hren
        exact fnRo_wpRoInd_sim_of_envs hc hbuild hRoAgree hfnMem hfnIdx hpI ihDir ihInd
          hExFalse hren hbud hcbHi hcb16 hsum hpc hframe hrc hmemM
    · intro fnPtr as bs xs m_cur PostC ExC ⟨⟨i, hi, hptr⟩, hΨ⟩ hExFalse
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hiLt | rfl
      · obtain ⟨cIdx, fn, cI, ha, hb, hpt, hcLt, hfnI, hpI', hrun⟩ :=
          ihInd fnPtr as bs xs m_cur PostC ExC ⟨⟨i, hiLt, hptr⟩, hΨ⟩ hExFalse
        refine ⟨cIdx, fn, cI, ha, hb, hpt, Nat.lt_succ_of_lt hcLt, hfnI, hpI', ?_⟩
        intro callerBase R_caller s_callee hbud
        exact hrun callerBase R_caller s_callee
          (Nat.le_trans (Nat.add_le_add_left
            (prefixStackBytes_mono R.fnStackBytes (Nat.le_succ n)) spLo) hbud)
      · rw [hptr] at hΨ
        obtain ⟨ha, hb, hwp⟩ := hAcyc.indOk i M.fns[i] hfnIdx as bs xs m_cur PostC ExC hΨ
        refine ⟨i, M.fns[i], cInfo, ha, hb, hptr, Nat.lt_succ_self i, hfnIdx, hpI, ?_⟩
        intro callerBase R_caller s_callee hbud hcbHi hcb16 hsum hpc hframe hrc hmemM
        have hren := (Func.renorm_wpRoInd_iff (hAcyc.fnWf _ hfnMem) (ha ▸ xs) m_cur
          (fun r m' => PostC (hb ▸ r) m') ExC).mpr hwp
        dsimp only [Func.wpRoInd, Func.renorm, denoteFunc] at hren
        obtain ⟨rets, m_ret, m_end, hPost', hmemOut, hsim⟩ :=
          fnRo_wpRoInd_sim_of_envs hc hbuild hRoAgree hfnMem hfnIdx hpI ihDir ihInd
            hExFalse hren hbud hcbHi hcb16 hsum hpc hframe hrc hmemM
        have hsim' : RB64SimCont R s_callee (hb ▸ rets) m_end := by cases hb; exact hsim
        exact ⟨hb ▸ rets, m_ret, m_end, hPost', hmemOut, hsim'⟩

/-- **Unified Acyclic `wpRoInd` → `RB64.run` Soundness (`<= std3`):**
For any `AcyclicModuleRoInd M ro Γ Ψ` compiled with `compileModuleRo M roBase spInit = .ok R`,
any function `fn` at `M.fns[fnIdx]? = some fn` satisfies full fuel-free `RB64.run` termination
preserving `ro.mem` and the guest stack arena `[spLo, spInit.toNat)`. -/
theorem compileModuleRo_wpRoInd_acyclic {M : Module} {roBase spInit : UInt64} {R : RB64.Prog}
    (hc : QbeToRB64.compileModuleRo M roBase spInit = .ok R)
    {ro : RoState} {roTable : List RoEntry} {roSize : Nat} {Γ : Env} {Ψ : CodeSpecEnv}
    (hbuild : buildRoTable M.rodata = .ok (roTable, roSize))
    (hRoAgree : RoLayoutAgree M ro roTable roBase)
    (hAcyc : AcyclicModuleRoInd M ro Γ Ψ)
    {fnIdx spLo : Nat} {fn : Fn} (hfnIdx : M.fns[fnIdx]? = some fn)
    {args : Tup Val fn.as} {m_heap m_full : Mem 64} {Q : Post fn.rs}
    (hbud : spLo + R.totalStackBytes ≤ spInit.toNat)
    (hmem : (Eq ro.mem ⋆ Eq m_heap ⋆ region (BitVec.ofNat 64 spLo) (spInit.toNat - spLo)) m_full)
    (hspec : Γ fn.name fn.as fn.rs args m_heap Q (fun _ _ _ _ => False)) :
    ∃ (steps : Nat) (rets : Tup Val fn.rs) (m_heap' m_full' : Mem 64),
      RB64.run R steps (RB64.init R fn.name (encTup args) m_full) = .done (encTup rets) m_full' ∧
      (Eq ro.mem ⋆ Eq m_heap' ⋆ region (BitVec.ofNat 64 spLo) (spInit.toNat - spLo)) m_full' ∧
      Q rets m_heap' := by
  have hfnMem : fn ∈ M.fns := List.mem_of_getElem? hfnIdx
  have hfnLt : fnIdx < M.fns.length :=
    Nat.lt_of_not_ge (fun hge => by rw [List.getElem?_eq_none hge] at hfnIdx; cases hfnIdx)
  obtain ⟨hDir, hInd⟩ := acyclicEnvSoundRo_take hc hbuild hRoAgree hAcyc fnIdx (by omega)
  have hwp := hAcyc.directOk fnIdx fn hfnIdx args m_heap Q (fun _ _ _ _ => False) hspec
  exact compileModuleRo_wpRoInd_of_envs hc hbuild hRoAgree hfnMem hfnIdx (hAcyc.fnWf fn hfnMem)
    hDir hInd hbud hmem hwp

/-- **`ModuleOkRo` Corollary (`<= std3`):** Any existing `ModuleOkRo Γ M` (`M.externs = []`)
compiled with `compileModuleRo` runs soundly on `RB64` with full `.rodata` AND `.stackalloc`
support. -/
theorem compileModuleRo_wpRo_sound {Γ : RoState → Env} {M : Module}
    {roBase spInit : UInt64} {R : RB64.Prog}
    (hM : ModuleOkRo Γ M) (hext : M.externs = [])
    (hc : QbeToRB64.compileModuleRo M roBase spInit = .ok R)
    {ro : RoState} {roTable : List RoEntry} {roSize : Nat}
    (hbuild : buildRoTable M.rodata = .ok (roTable, roSize))
    (hRoAgree : RoLayoutAgree M ro roTable roBase)
    (hconf : RoState.Conforms M ro)
    {fn : Fn} (hfn : fn ∈ M.fns) {args : Tup Val fn.as}
    {spLo : Nat} {m_heap m_full : Mem 64} {Q : Post fn.rs}
    (hbud : spLo + R.totalStackBytes ≤ spInit.toNat)
    (hmem : (Eq ro.mem ⋆ Eq m_heap ⋆ region (BitVec.ofNat 64 spLo) (spInit.toNat - spLo)) m_full)
    (hwp : Func.wpRo ro (Env.ofModule M (Γ ro)) fn.body args m_heap Q (fun _ _ _ _ => False)) :
    ∃ (steps : Nat) (rets : Tup Val fn.rs) (m_heap' m_full' : Mem 64),
      RB64.run R steps (RB64.init R fn.name (encTup args) m_full) = .done (encTup rets) m_full' ∧
      (Eq ro.mem ⋆ Eq m_heap' ⋆ region (BitVec.ofNat 64 spLo) (spInit.toNat - spLo)) m_full' ∧
      Q rets m_heap' := by
  let Ψ0 : CodeSpecEnv := fun _ _ _ _ _ _ _ => False
  have hAcyc : AcyclicModuleRoInd M ro (Env.ofModule M (Γ ro)) Ψ0 := by
    refine ⟨?_, ?_, fun _ _ _ _ _ _ _ _ _ hf => False.elim hf⟩
    · intro g hg
      rcases List.getElem_of_mem hg with ⟨idx, hlt, rfl⟩
      have hsplit : M.fns = M.fns.take idx ++ M.fns[idx] :: M.fns.drop (idx + 1) := by
        rw [← List.drop_eq_getElem_cons hlt, List.take_append_drop]
      exact (hM.fnsOk ro hconf _ _ _ hsplit).1
    · intro idx g hget xs m Q' X' hspec
      have hlt : idx < M.fns.length :=
        Nat.lt_of_not_ge (fun hge => by rw [List.getElem?_eq_none hge] at hget; cases hget)
      have hEq : M.fns[idx]'hlt = g := by
        rw [List.getElem?_eq_getElem hlt] at hget; exact Option.some.inj hget
      have hsplit : M.fns = M.fns.take idx ++ g :: M.fns.drop (idx + 1) := by
        rw [← hEq, ← List.drop_eq_getElem_cons hlt, List.take_append_drop]
      have hwpR := hM.wpRo_restrict hconf hsplit hspec.2
      rw [hext, List.map_nil, List.append_nil] at hwpR
      have hwpMono := wpRo_mono_ro (RoState.Extends.refl ro)
        (Γ₂ := Env.restrict (Env.ofModule M (Γ ro)) ((M.fns.take idx).map Fn.sig))
        (fun f as bs ys m' P E ⟨hm, hg⟩ => ⟨hm, by
          obtain ⟨fn', hfn', hsig⟩ := List.mem_map.mp hm
          exact List.mem_append_left _ (List.mem_map.mpr
            ⟨fn', List.mem_of_mem_take hfn', hsig⟩), hg⟩) (g.body Val Cont xs) m hwpR
      exact wpRo_to_wpRoInd (g.body Val Cont xs) m hwpMono
  rcases List.getElem_of_mem hfn with ⟨fnIdx, hfnLt, hfnEq⟩
  have hfnIdx : M.fns[fnIdx]? = some fn := by rw [← hfnEq]; exact List.getElem?_eq_getElem hfnLt
  have hsplit : M.fns = M.fns.take fnIdx ++ fn :: M.fns.drop (fnIdx + 1) := by
    rw [← hfnEq, ← List.drop_eq_getElem_cons hfnLt, List.take_append_drop]
  have ⟨hwfFn, hcallsFn, _, _⟩ := hM.fnsOk ro hconf _ _ _ hsplit
  rw [hext, List.map_nil, List.append_nil] at hcallsFn
  have hwpRestr : Func.wpRo ro
      (Env.restrict (Env.ofModule M (Γ ro)) ((M.fns.take fnIdx).map Fn.sig))
      fn.body args m_heap Q (fun _ _ _ _ => False) :=
    wpRo_env_agree_of_callsOk
      (hwfFn Val (fun _ => Unit) Cont (fun _ => Unit) args (Tup.units fn.as))
      hcallsFn (fun _ _ _ hm _ _ _ _ hg => ⟨hm, hg⟩) m_heap hwp
  obtain ⟨hDir, hInd⟩ := acyclicEnvSoundRo_take hc hbuild hRoAgree hAcyc fnIdx (by omega)
  exact compileModuleRo_wpRoInd_of_envs hc hbuild hRoAgree hfn hfnIdx hwfFn hDir hInd hbud hmem
    (wpRo_to_wpRoInd (fn.body Val Cont args) m_heap hwpRestr)

/-- **Legacy `ModuleOk` Corollary (`<= std3`):** Any `ModuleOk Γ M` (`M.externs = []`,
`M.rodata = []`) runs soundly on `RB64` via `compileModuleRo`, including full `.stackalloc`
support (zero `ModuleNoStackAlloc` gate). -/
theorem compileModuleRo_wp_sound {Γ : Env} {M : Module} {roBase spInit : UInt64} {R : RB64.Prog}
    (hM : ModuleOk Γ M) (hext : M.externs = []) (hroEmpty : M.rodata = [])
    (hc : QbeToRB64.compileModuleRo M roBase spInit = .ok R)
    {fn : Fn} (hfn : fn ∈ M.fns) {args : Tup Val fn.as}
    {spLo : Nat} {m_heap m_full : Mem 64} {Q : Post fn.rs}
    (hbud : spLo + R.totalStackBytes ≤ spInit.toNat)
    (hmem : (Eq m_heap ⋆ region (BitVec.ofNat 64 spLo) (spInit.toNat - spLo)) m_full)
    (hwp : Func.wp (Env.ofModule M Γ) fn.body args m_heap Q (fun _ _ _ _ => False)) :
    ∃ (steps : Nat) (rets : Tup Val fn.rs) (m_heap' m_full' : Mem 64),
      RB64.run R steps (RB64.init R fn.name (encTup args) m_full) = .done (encTup rets) m_full' ∧
      (Eq m_heap' ⋆ region (BitVec.ofNat 64 spLo) (spInit.toNat - spLo)) m_full' ∧
      Q rets m_heap' := by
  have hbuild : buildRoTable M.rodata = .ok ([], 0) := by rw [hroEmpty]; rfl
  have hRoAgree : RoLayoutAgree M RoState.empty [] roBase :=
    ⟨(fun _ _ hp => by cases hp), (fun _ _ hp => by cases hp)⟩
  let Ψ0 : CodeSpecEnv := fun _ _ _ _ _ _ _ => False
  have hAcyc : AcyclicModuleRoInd M RoState.empty (Env.ofModule M Γ) Ψ0 := by
    refine ⟨?_, ?_, fun _ _ _ _ _ _ _ _ _ hf => False.elim hf⟩
    · intro g hg
      rcases List.getElem_of_mem hg with ⟨idx, hlt, rfl⟩
      have hsplit : M.fns = M.fns.take idx ++ M.fns[idx] :: M.fns.drop (idx + 1) := by
        rw [← List.drop_eq_getElem_cons hlt, List.take_append_drop]
      exact (hM.fnsOk _ _ _ hsplit).1
    · intro idx g hget xs m Q' X' hspec
      have hlt : idx < M.fns.length :=
        Nat.lt_of_not_ge (fun hge => by rw [List.getElem?_eq_none hge] at hget; cases hget)
      have hEq : M.fns[idx]'hlt = g := by
        rw [List.getElem?_eq_getElem hlt] at hget; exact Option.some.inj hget
      have hsplit : M.fns = M.fns.take idx ++ g :: M.fns.drop (idx + 1) := by
        rw [← hEq, ← List.drop_eq_getElem_cons hlt, List.take_append_drop]
      have hwpR := hM.wp_restrict hsplit hspec.2
      rw [hext, List.map_nil, List.append_nil] at hwpR
      have hwpMono := Func.spec_env_mono (Γ' := Env.restrict (Env.ofModule M Γ)
          ((M.fns.take idx).map Fn.sig)) (fun f as bs ys m' P E ⟨hm, hg⟩ => ⟨hm, by
            obtain ⟨fn', hfn', hsig⟩ := List.mem_map.mp hm
            exact List.mem_append_left _ (List.mem_map.mpr
              ⟨fn', List.mem_of_mem_take hfn', hsig⟩), hg⟩) hwpR
      exact wpRo_to_wpRoInd (g.body Val Cont xs) m
        ((Func.wp_iff_wpRo_empty _ g.body xs m Q' X').mp hwpMono)
  rcases List.getElem_of_mem hfn with ⟨fnIdx, hfnLt, hfnEq⟩
  have hfnIdx : M.fns[fnIdx]? = some fn := by rw [← hfnEq]; exact List.getElem?_eq_getElem hfnLt
  have hsplit : M.fns = M.fns.take fnIdx ++ fn :: M.fns.drop (fnIdx + 1) := by
    rw [← hfnEq, ← List.drop_eq_getElem_cons hfnLt, List.take_append_drop]
  have ⟨hwfFn, hcallsFn, _⟩ := hM.fnsOk _ _ _ hsplit
  rw [hext, List.map_nil, List.append_nil] at hcallsFn
  have hwpRestr : Func.wp (Env.restrict (Env.ofModule M Γ) ((M.fns.take fnIdx).map Fn.sig))
      fn.body args m_heap Q (fun _ _ _ _ => False) :=
    wp_env_agree_of_callsOk
      (hwfFn Val (fun _ => Unit) Cont (fun _ => Unit) args (Tup.units fn.as))
      hcallsFn (fun _ _ _ hm _ _ _ _ hg => ⟨hm, hg⟩) m_heap hwp
  obtain ⟨hDir, hInd⟩ := acyclicEnvSoundRo_take hc hbuild hRoAgree hAcyc fnIdx (by omega)
  have hmemRo : (Eq RoState.empty.mem ⋆ Eq m_heap ⋆
      region (BitVec.ofNat 64 spLo) (spInit.toNat - spLo)) m_full := by
    dsimp only [RoState.empty]; rwa [eq_empty_eq_emp, emp_sep]
  obtain ⟨steps, rets, m_heap', m_full', hrun, hmOut, hQ⟩ :=
    compileModuleRo_wpRoInd_of_envs hc hbuild hRoAgree hfn hfnIdx hwfFn hDir hInd hbud hmemRo
      (wpRo_to_wpRoInd (fn.body Val Cont args) m_heap
        ((Func.wp_iff_wpRo_empty _ fn.body args m_heap Q (fun _ _ _ _ => False)).mp hwpRestr))
  dsimp only [RoState.empty] at hmOut
  rw [eq_empty_eq_emp, emp_sep] at hmOut
  exact ⟨steps, rets, m_heap', m_full', hrun, hmOut, hQ⟩

/-! ## 2. Direct `FlatInterpRo.interpFuncRoFull` → `RB64.run` Refinement (Arbitrary Recursion) -/

private def RB64CallRoOk (M : Module) (ro : RoState) (R : RB64.Prog) (sp fuelBound : Nat) : Prop :=
  ∀ (ffuel : Nat), ffuel ≤ fuelBound →
    ∀ (fn : Fn) (idx : Nat) (calleeInfo : RB64.FnInfo)
      (vargs : Tup Val fn.as) (rets : Tup Val fn.rs)
      (m m' : Mem 64) (s : AVM.State),
      fn ∈ M.fns →
      M.fns[idx]? = some fn →
      R.fns[idx]? = some calleeInfo →
      m.inter ro.mem = ∅ →
      s.pc = calleeInfo.entry.toNat →
      s.frame = AVM.initFrame calleeInfo.numSlots.toNat (encTup vargs) →
      s.retCount = calleeInfo.retCount.toNat →
      s.mem = roLoadMem ro.mem m →
      interpCoreRo M ro (RoCodeMap.ofModule M) sp ffuel none [] (pushTup vargs [])
        (reifyFunc fn.body) m = .ok rets m' →
      m'.inter ro.mem = ∅ ∧ RB64SimCont R s rets (roLoadMem ro.mem m')

private def RB64LblFrameInterpRo (R : RB64.Prog) (sigs : List SigEntry)
    (fnNames roNames : List Sym) (fnInfo : RB64.FnInfo)
    (fnTable : List FnEntry) (roTable : List RoEntry) (ctTable : List CallTableKey)
    {rs : List Ty} (frame : GroupFrame rs) (lblsPrefix fullLbls : List LblInfo) : Prop :=
  lblsPrefix.length = frame.entries.length ∧
  frame.vs.length ≤ fnInfo.numSlots.toNat ∧
  (∀ idx, idx < frame.entries.length →
    ∃ ts b infoLbl,
      frame.entries[idx]? = some ⟨ts, b⟩ ∧
      lblsPrefix[idx]? = some infoLbl ∧
      infoLbl.savedDepth = frame.vs.length ∧
      infoLbl.arity = ts.length ∧
      fnInfo.entry.toNat ≤ infoLbl.pc ∧
      infoLbl.pc + QbeToRB64.sizeRo
        { depth := frame.vs.length + ts.length, lbls := fullLbls.map (·.savedDepth) } b ≤
        fnInfo.entry.toNat + fnInfo.codeLen.toNat ∧
      QbeToRB64.reqSlotsTFlatRo
        { depth := frame.vs.length + ts.length, lbls := fullLbls.map (·.savedDepth) } b ≤
        fnInfo.numSlots.toNat ∧
      RB64CodeAtRo R infoLbl.pc
        { depth := frame.vs.length + ts.length, lbls := fullLbls,
          fnTable := fnTable, ctTable := ctTable, roTable := roTable, stackOff := 0 } b ∧
      tflatFiRoSupported sigs fnNames roNames b = true ∧
      b.noStackAlloc = true ∧
      tflatCallTablesIn ctTable b)

private def RB64LblRelInterpRo (R : RB64.Prog) (sigs : List SigEntry)
    (fnNames roNames : List Sym) (fnInfo : RB64.FnInfo)
    (fnTable : List FnEntry) (roTable : List RoEntry) (ctTable : List CallTableKey)
    {rs : List Ty} : List (GroupFrame rs) → List LblInfo → Prop
  | [], [] => True
  | frame :: rest, lbls =>
    ∃ lblsPrefix restLbls,
      lbls = lblsPrefix ++ restLbls ∧
      RB64LblFrameInterpRo R sigs fnNames roNames fnInfo fnTable roTable ctTable
        frame lblsPrefix lbls ∧
      RB64LblRelInterpRo R sigs fnNames roNames fnInfo fnTable roTable ctTable rest restLbls
  | _, _ => False

private theorem pushTBlocks_mem_roSupported (sigs : List SigEntry) (fnNames roNames : List Sym)
    {rs : List Ty} :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
    (acc : List ((_ : List Ty) × TFlat rs)) →
    tblocksFiRoSupported sigs fnNames roNames bodies = true →
    (∀ e ∈ acc, tflatFiRoSupported sigs fnNames roNames e.2 = true) →
    ∀ e ∈ pushTBlocks bodies acc, tflatFiRoSupported sigs fnNames roNames e.2 = true
  | _, .nil, _, _, hacc, e, he => hacc e he
  | _, .cons b bs, acc, hsup, hacc, e, he => by
    simp only [tblocksFiRoSupported, Bool.and_eq_true] at hsup
    apply pushTBlocks_mem_roSupported sigs fnNames roNames bs _ hsup.2 _ e he
    intro x hx; simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hsup.1
    · exact hacc x hx

private theorem pushTBlocks_mem_noStackAlloc {rs : List Ty} :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
    (acc : List ((_ : List Ty) × TFlat rs)) →
    bodies.noStackAlloc = true →
    (∀ e ∈ acc, e.2.noStackAlloc = true) →
    ∀ e ∈ pushTBlocks bodies acc, e.2.noStackAlloc = true
  | _, .nil, _, _, hacc, e, he => hacc e he
  | _, .cons b bs, acc, hno, hacc, e, he => by
    simp only [TBlocks.noStackAlloc, Bool.and_eq_true] at hno
    apply pushTBlocks_mem_noStackAlloc bs _ hno.2 _ e he
    intro x hx; simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hno.1
    · exact hacc x hx

private theorem pushTBlocks_mem_ctIn_ro (ctTable : List CallTableKey) {rs : List Ty} :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
    (acc : List ((_ : List Ty) × TFlat rs)) →
    tblocksCallTablesIn ctTable bodies →
    (∀ e ∈ acc, tflatCallTablesIn ctTable e.2) →
    ∀ e ∈ pushTBlocks bodies acc, tflatCallTablesIn ctTable e.2
  | _, .nil, _, _, hacc, e, he => hacc e he
  | _, .cons b bs, acc, hct, hacc, e, he => by
    dsimp only [tblocksCallTablesIn] at hct
    apply pushTBlocks_mem_ctIn_ro ctTable bs _ hct.2 _ e he
    intro x hx; simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hct.1
    · exact hacc x hx

private theorem rb64LblRelInterpRo_group {R : RB64.Prog} {sigs : List SigEntry}
    {fnNames roNames : List Sym} {fnInfo : RB64.FnInfo}
    {rs : List Ty} {sig : List (List Ty)} {pc : Nat} {ctx : RoCtx}
    {ls : List (GroupFrame rs)} {vs : List ((t : Ty) × Val t)}
    {bodies : TBlocks rs sig} {k : TFlat rs}
    (hlbl : RB64LblRelInterpRo R sigs fnNames roNames fnInfo ctx.fnTable ctx.roTable ctx.ctTable
      ls ctx.lbls)
    (hso : ctx.stackOff = 0)
    (hcode : RB64CodeAtRo R pc ctx (.group bodies k))
    (hlo : fnInfo.entry.toNat ≤ pc)
    (hhi : pc + QbeToRB64.sizeRo ctx.toDepth (.group bodies k) ≤
      fnInfo.entry.toNat + fnInfo.codeLen.toNat)
    (hdepth : vs.length = ctx.depth) (hvsLe : vs.length ≤ fnInfo.numSlots.toNat)
    (hreq : QbeToRB64.reqSlotsTBlocksRo
      { depth := ctx.depth, lbls := pushGroupDepths ctx.depth sig (ctx.lbls.map (·.savedDepth)) }
      bodies ≤ fnInfo.numSlots.toNat)
    (hsup : tblocksFiRoSupported sigs fnNames roNames bodies = true)
    (hno : bodies.noStackAlloc = true)
    (hctIn : tblocksCallTablesIn ctx.ctTable bodies) :
    RB64LblRelInterpRo R sigs fnNames roNames fnInfo ctx.fnTable ctx.roTable ctx.ctTable
      (GroupFrame.ofTBlocks bodies vs :: ls) (rb64GroupInnerCtxRo pc ctx bodies k).lbls := by
  let ctx' := rb64GroupInnerCtxRo pc ctx bodies k
  let dctx' : DepthCtx :=
    { depth := ctx.depth, lbls := pushGroupDepths ctx.depth sig (ctx.lbls.map (·.savedDepth)) }
  have hto : ctx'.toDepth = dctx' := rb64GroupInnerCtxRo_toDepth pc ctx bodies k
  let lblsPrefix := QbeToRB64.collectGroupLblsRo dctx' ctx.depth bodies
    (pc + QbeToRB64.sizeRo dctx' k) []
  have hlblEq : ctx'.lbls = lblsPrefix ++ ctx.lbls := by
    dsimp only [ctx', rb64GroupInnerCtxRo, lblsPrefix]
    exact rb64_collectGroupLblsRo_append dctx' ctx.depth bodies _ ctx.lbls
  refine ⟨lblsPrefix, ctx.lbls, hlblEq, ?_, hlbl⟩
  have hlenEnt : (pushTBlocks bodies []).length = sig.length := pushTBlocks_length bodies
  have hlenPref : lblsPrefix.length = sig.length := by
    simpa [lblsPrefix] using rb64_collectGroupLblsRo_length dctx' ctx.depth bodies _ []
  refine ⟨by dsimp only [GroupFrame.ofTBlocks]; omega,
    by dsimp only [GroupFrame.ofTBlocks]; exact hvsLe, ?_⟩
  intro idx hidx
  dsimp only [GroupFrame.ofTBlocks] at hidx ⊢
  have hidxSig : idx < sig.length := by omega
  have hblocks := (rb64CodeAtRo_group hcode).2
  have hblocks' : RB64.CodeSliceAt R.code (pc + QbeToRB64.sizeRo dctx' k)
      (QbeToRB64.emitBlocksRo (pc + QbeToRB64.sizeRo dctx' k) ctx' bodies) := by
    rw [← hto]; exact hblocks
  have hlu := rb64CodeSliceAt_blocksRo_lookup ctx' ctx.depth bodies
    (pc + QbeToRB64.sizeRo dctx' k) hblocks' idx hidxSig
  rw [hto, listGet?_eq_getElem?, listLblGet?_eq_getElem?] at hlu
  cases he : (pushTBlocks bodies [])[idx]? with
  | none =>
    exfalso
    have : idx < (pushTBlocks bodies []).length := by omega
    rw [List.getElem?_eq_getElem this] at he; cases he
  | some ent =>
    rcases ent with ⟨ts, b⟩
    rw [he] at hlu
    cases hl : lblsPrefix[idx]? with
    | none =>
      exfalso
      have : idx < lblsPrefix.length := by omega
      rw [List.getElem?_eq_getElem this] at hl; cases hl
    | some infoLbl =>
      rw [hl] at hlu
      rcases hlu with ⟨hsd, har, hpc1, hpc2, hcb⟩
      have hsupB : tflatFiRoSupported sigs fnNames roNames b = true :=
        pushTBlocks_mem_roSupported sigs fnNames roNames bodies [] hsup (fun _ hm => by cases hm)
          ⟨ts, b⟩ (List.mem_of_getElem? he)
      have hnoB : b.noStackAlloc = true :=
        pushTBlocks_mem_noStackAlloc bodies [] hno (fun _ hm => by cases hm)
          ⟨ts, b⟩ (List.mem_of_getElem? he)
      have hctB : tflatCallTablesIn ctx.ctTable b :=
        pushTBlocks_mem_ctIn_ro ctx.ctTable bodies [] hctIn (fun _ hm => by cases hm)
          ⟨ts, b⟩ (List.mem_of_getElem? he)
      have hreqB : QbeToRB64.reqSlotsTFlatRo (dctx'.pushDepth ts.length) b ≤
          fnInfo.numSlots.toNat :=
        pushTBlocks_mem_reqSlotsRo dctx' bodies [] fnInfo.numSlots.toNat hreq
          (fun _ hm => by cases hm) ⟨ts, b⟩ (List.mem_of_getElem? he)
      have hszGrp : QbeToRB64.sizeRo ctx.toDepth (.group bodies k) =
          QbeToRB64.sizeRo dctx' k + QbeToRB64.sizeBlocksRo dctx' bodies := rfl
      have hbd : infoLbl.pc + QbeToRB64.sizeRo (dctx'.pushDepth ts.length) b ≤
          fnInfo.entry.toNat + fnInfo.codeLen.toNat := by omega
      have hpushTo : dctx'.pushDepth ts.length =
          { depth := vs.length + ts.length
            lbls := (rb64GroupInnerCtxRo pc ctx bodies k).lbls.map (·.savedDepth) } := by
        rw [← hto]; dsimp only [RoCtx.toDepth, DepthCtx.pushDepth]; rw [hdepth]; rfl
      have hctxEq : ctx'.pushDepth ts.length =
          { depth := vs.length + ts.length, lbls := (rb64GroupInnerCtxRo pc ctx bodies k).lbls,
            fnTable := ctx.fnTable, ctTable := ctx.ctTable, roTable := ctx.roTable,
            stackOff := 0 } := by
        dsimp only [ctx', RoCtx.pushDepth, rb64GroupInnerCtxRo]
        rw [hdepth, hso]
      refine ⟨ts, b, infoLbl, rfl, rfl, hsd.trans hdepth.symm, har, by omega,
        ?_, ?_, ?_, hsupB, hnoB, hctB⟩
      · rw [← hpushTo]; exact hbd
      · rw [← hpushTo]; exact hreqB
      · rwa [hctxEq] at hcb

private theorem rb64LblRelInterpRo_lookupLabel {R : RB64.Prog} {sigs : List SigEntry}
    {fnNames roNames : List Sym} {fnInfo : RB64.FnInfo}
    {fnTable : List FnEntry} {roTable : List RoEntry} {ctTable : List CallTableKey} {rs : List Ty} :
    ∀ {ls : List (GroupFrame rs)} {lbls : List LblInfo} {j : Nat}
      {ts' : List Ty} {b : TFlat rs} {vs_tgt : List ((t : Ty) × Val t)}
      {ls_tgt : List (GroupFrame rs)},
    RB64LblRelInterpRo R sigs fnNames roNames fnInfo fnTable roTable ctTable ls lbls →
    lookupLabel ls j = some ⟨ts', b, vs_tgt, ls_tgt⟩ →
    ∃ infoLbl lbls_tgt,
      listLblGet? lbls j = some infoLbl ∧
      infoLbl.savedDepth = vs_tgt.length ∧
      vs_tgt.length ≤ fnInfo.numSlots.toNat ∧
      infoLbl.arity = ts'.length ∧
      fnInfo.entry.toNat ≤ infoLbl.pc ∧
      infoLbl.pc + QbeToRB64.sizeRo
        { depth := vs_tgt.length + ts'.length, lbls := lbls_tgt.map (·.savedDepth) } b ≤
        fnInfo.entry.toNat + fnInfo.codeLen.toNat ∧
      QbeToRB64.reqSlotsTFlatRo
        { depth := vs_tgt.length + ts'.length, lbls := lbls_tgt.map (·.savedDepth) } b ≤
        fnInfo.numSlots.toNat ∧
      RB64CodeAtRo R infoLbl.pc
        { depth := vs_tgt.length + ts'.length, lbls := lbls_tgt,
          fnTable := fnTable, ctTable := ctTable, roTable := roTable, stackOff := 0 } b ∧
      tflatFiRoSupported sigs fnNames roNames b = true ∧
      b.noStackAlloc = true ∧
      tflatCallTablesIn ctTable b ∧
      RB64LblRelInterpRo R sigs fnNames roNames fnInfo fnTable roTable ctTable ls_tgt lbls_tgt
  | [], _, _, _, _, _, _, _, hlu => by simp [lookupLabel] at hlu
  | frame :: rest, _, j, ts', b, vs_tgt, ls_tgt, hrel, hlu => by
    rcases hrel with ⟨lblsPrefix, restLbls, rfl, hframe, hrest⟩
    rcases hframe with ⟨hlenPref, hvsLe, hall⟩
    dsimp only [lookupLabel] at hlu
    split at hlu
    · rename_i hj
      rw [listGet?_eq_getElem?] at hlu
      cases he : frame.entries[j]? with
      | none => rw [he] at hlu; cases hlu
      | some ent =>
        rcases ent with ⟨ts0, b0⟩
        rw [he] at hlu
        simp only [Option.some.injEq, Sigma.mk.injEq] at hlu
        rcases hlu with ⟨rfl, heq_rest⟩
        have htuple : (b0, frame.vs, frame :: rest) = (b, vs_tgt, ls_tgt) := by
          simpa using eq_of_heq heq_rest
        injection htuple with hb hrem
        injection hrem with hvs hls
        subst hb; subst hvs; subst hls
        rcases hall j hj with
          ⟨ts1, b1, infoLbl, he1, hl1, hsd, har, hpc1, hpc2, hreqB, hcb, hsupB, hnoB, hctB⟩
        rw [he] at he1
        simp only [Option.some.injEq, Sigma.mk.injEq] at he1
        rcases he1 with ⟨rfl, heqB⟩
        have hb1 : b1 = b0 := (eq_of_heq (by simpa using heqB)).symm
        subst hb1
        have hgetLbl : listLblGet? (lblsPrefix ++ restLbls) j = some infoLbl := by
          rw [listLblGet?_eq_getElem?, List.getElem?_append_left (by omega)]
          exact hl1
        exact ⟨infoLbl, lblsPrefix ++ restLbls, hgetLbl, hsd, hvsLe, har, hpc1, hpc2, hreqB,
          hcb, hsupB, hnoB, hctB, ⟨lblsPrefix, restLbls, rfl, ⟨hlenPref, hvsLe, hall⟩, hrest⟩⟩
    · rename_i hnj
      have hih := rb64LblRelInterpRo_lookupLabel hrest hlu
      rcases hih with ⟨infoLbl, lbls_tgt, hgetR, hrest'⟩
      have hgetLbl : listLblGet? (lblsPrefix ++ restLbls) j = some infoLbl := by
        rw [listLblGet?_eq_getElem?, List.getElem?_append_right (by omega), hlenPref,
          ← listLblGet?_eq_getElem?]
        exact hgetR
      exact ⟨infoLbl, lbls_tgt, hgetLbl, hrest'⟩

private theorem lookupFn_eq_of_getElem?_ro {M : Module} (hnd : (M.fns.map Fn.name).Nodup)
    {idx : Nat} {fn : Fn} (hget : M.fns[idx]? = some fn)
    {as bs : List Ty} {body : Func as bs}
    (hlu : lookupFn M fn.name as bs = some body) :
    ∃ (h1 : fn.as = as) (h2 : fn.rs = bs), body = h1 ▸ h2 ▸ fn.body := by
  dsimp only [lookupFn] at hlu
  cases hf : M.fns.find? (fun g =>
      g.name == fn.name && Ty.listBeq g.as as && Ty.listBeq g.rs bs) with
  | none => rw [hf] at hlu; cases hlu
  | some g =>
    rw [hf] at hlu
    have hpred := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at hpred
    have hgMem : g ∈ M.fns := List.mem_of_find?_eq_some hf
    rcases List.getElem_of_mem hgMem with ⟨j, hj, hgj⟩
    have hjGet : M.fns[j]? = some g := by rw [← hgj]; exact List.getElem?_eq_getElem hj
    have hij : j = idx := nodup_getElem?_inj hnd
      (by rw [List.getElem?_map, hjGet]; exact congrArg some hpred.1.1)
      (by rw [List.getElem?_map, hget]; rfl)
    subst hij
    have hgEq : g = fn := Option.some.inj (hjGet.symm.trans hget)
    subst hgEq
    rcases hpred with ⟨⟨_, h1⟩, h2⟩
    dsimp only at hlu
    cases hdec1 : listTyDecEq g.as as with
    | isFalse hc => exact absurd h1 hc
    | isTrue he1 =>
      rw [hdec1] at hlu
      cases hdec2 : listTyDecEq g.rs bs with
      | isFalse hc => exact absurd h2 hc
      | isTrue he2 =>
        rw [hdec2] at hlu; injection hlu with hbody
        exact ⟨he1, he2, hbody.symm⟩

private theorem readSlice_agree_interp {f1 f2 : List UInt64} {base count : Nat}
    (h : ∀ k, k < base + count → f1[k]? = f2[k]?) :
    AVM.readSlice f1 base count = AVM.readSlice f2 base count := by
  induction count generalizing base with
  | zero => rfl
  | succ c ih =>
    dsimp only [AVM.readSlice]
    have h0 : f1[base]? = f2[base]? := h base (by omega)
    have hgd : f1.getD base 0 = f2.getD base 0 := by simp [List.getD_eq_getElem?_getD, h0]
    rw [hgd, ih (fun k hk => h k (by omega))]

private theorem rb64_wfRange_of_prog_wf_interp {R : RB64.Prog} (hwf : R.wf = true)
    {idx : Nat} {info : RB64.FnInfo} (hget : R.fns[idx]? = some info) :
    RB64.wfRange R.code R.fns info info.entry.toNat info.codeLen.toNat = true := by
  dsimp only [RB64.Prog.wf] at hwf
  simp only [Bool.and_eq_true, Array.all_eq_true] at hwf
  have hlt : idx < R.fns.size := (Array.getElem?_eq_some_iff.mp hget).1
  have hinf : R.fns[idx]'hlt = info := (Array.getElem?_eq_some_iff.mp hget).2
  exact (hinf ▸ hwf.2 idx hlt).2

private theorem rb64_reachIn_call_interpRo {M : Module} {ro : RoState}
    {roBase spInit : UInt64} {R : RB64.Prog} {sp fuelBound fuel' : Nat}
    (hc : QbeToRB64.compileModuleRo M roBase spInit = .ok R)
    (hcall : RB64CallRoOk M ro R sp fuelBound) (hfb : fuel' ≤ fuelBound)
    {info : RB64.FnInfo} {vs : List ((t : Ty) × Val t)}
    {fn : Fn} {idx : Nat} {vargs : Tup Val fn.as} {rets : Tup Val fn.rs}
    {m m1 : Mem 64} {s : AVM.State} {args : Tup (Arg K) fn.as}
    (h65 : info.numSlots.toNat < 65536)
    (hreq : vs.length + max fn.as.length fn.rs.length ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (hdisj : m.inter ro.mem = ∅) (hmem : s.mem = roLoadMem ro.mem m)
    (hrel : EnvRel vs s.frame) (heva : evalArgs vs args = some vargs)
    (hfnMem : fn ∈ M.fns) (hfnIdx : M.fns[idx]? = some fn)
    (hpreCode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitArgsTo vs.length vs.length args))
    (hcallGet : R.code[s.pc + fn.as.length]? =
      some (.bcall (UInt32.ofNat idx) (UInt16.ofNat vs.length) (UInt16.ofNat vs.length)))
    (hcallee : interpCoreRo M ro (RoCodeMap.ofModule M) sp fuel' none [] (pushTup vargs [])
      (reifyFunc fn.body) m = .ok rets m1) :
    ∃ (kTot : Nat) (retFrame : List UInt64),
      m1.inter ro.mem = ∅ ∧
      RB64.ReachIn R kTot s
        { s with pc := s.pc + fn.as.length + 1, frame := retFrame, mem := roLoadMem ro.mem m1 } ∧
      retFrame.length = info.numSlots.toNat ∧
      EnvRel (pushTup rets vs) retFrame ∧
      (∀ j, j < vs.length → retFrame[j]? = s.frame[j]?) := by
  rcases compileModuleRo_fn_info hc hfnMem with
    ⟨_, _, idx', calleeInfo, _, hfnIdx', hrfns', _, _, _, _, _, _, _, _, harEq, _, _⟩
  have hidxEq : idx = idx' := nodup_getElem?_inj (compileModuleRo_namesNodup hc)
    (by rw [List.getElem?_map, hfnIdx]; rfl) (by rw [List.getElem?_map, hfnIdx']; rfl)
  subst idx'
  have hu32 : (UInt32.ofNat idx).toNat = idx := by
    have hlt : idx < R.fns.size := (Array.getElem?_eq_some_iff.mp hrfns').1
    have hsz := (compileModuleRo_fns_size hc).2.2
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hpreReach := rb64_reachIn_emitArgsTo (R := R) h65 vs.length args vargs s
    hpreCode hrel heva (Nat.le_refl _) (by omega) hlen
  let preFrame := AVM.writeSlice s.frame vs.length (encTup vargs)
  let sPre : AVM.State := { s with pc := s.pc + fn.as.length, frame := preFrame }
  have hpreLenF : preFrame.length = info.numSlots.toNat := by
    dsimp only [preFrame]; rw [writeSlice_length, hlen]
  have hreadArgs : AVM.readSlice preFrame (UInt16.ofNat vs.length).toNat
      calleeInfo.arity.toNat = encTup vargs := by
    rw [u16_toNat_ofNat_lt (by omega), harEq]
    have hbd : vs.length + (encTup vargs).length ≤ s.frame.length := by
      rw [encTup_length, hlen]; omega
    simpa only [encTup_length] using
      readSlice_writeSlice s.frame vs.length (encTup vargs) hbd
  let saved : AVM.SavedFrame := ⟨sPre.pc + 1, preFrame, s.retCount, UInt16.ofNat vs.length⟩
  let sCallee : AVM.State :=
    { pc := calleeInfo.entry.toNat
      frame := AVM.initFrame calleeInfo.numSlots.toNat (encTup vargs)
      retCount := calleeInfo.retCount.toNat
      mem := s.mem
      stk := saved :: s.stk }
  have hstepCall : RB64.step R sPre = .next sCallee := by
    have hst := RB64.step_of_codeAt_bcall (s := sPre) hcallGet (by rw [hu32]; exact hrfns')
    dsimp only [sPre] at hst; rw [hreadArgs] at hst; exact hst
  obtain ⟨hdisj1, hsimC⟩ := hcall fuel' hfb fn idx calleeInfo vargs rets m m1 sCallee
    hfnMem hfnIdx hrfns' hdisj rfl rfl rfl hmem hcallee
  dsimp only [RB64SimCont] at hsimC
  rcases hsimC with ⟨kCall, hrCallRet⟩
  let retFrame := AVM.writeSlice preFrame (UInt16.ofNat vs.length).toNat (encTup rets)
  have hretEq :
      { s with pc := s.pc + fn.as.length + 1, frame := retFrame, mem := roLoadMem ro.mem m1 } =
      { pc := saved.pc
        frame := AVM.writeSlice saved.frame saved.retBase.toNat (encTup rets)
        retCount := saved.retCount, mem := roLoadMem ro.mem m1, stk := s.stk } := rfl
  rw [← hretEq] at hrCallRet
  have hpreRel : EnvRel vs preFrame := envRel_writeSlice_ge hrel (Nat.le_refl _) (encTup vargs)
  have hretRel : EnvRel (pushTup rets vs) retFrame := by
    dsimp only [retFrame]; rw [u16_toNat_ofNat_lt (by omega)]
    exact envRel_pushTup_writeSlice rets hpreRel (by rw [hpreLenF]; omega) (by omega)
  have hretLenF : retFrame.length = info.numSlots.toNat := by
    dsimp only [retFrame]; rw [writeSlice_length, hpreLenF]
  have hpresRet : ∀ j, j < vs.length → retFrame[j]? = s.frame[j]? := fun j hj => by
    dsimp only [retFrame, preFrame]
    rw [u16_toNat_ofNat_lt (by omega), writeSlice_getElem?_lt _ vs.length (encTup rets) hj,
      writeSlice_getElem?_lt _ vs.length (encTup vargs) hj]
  exact ⟨_, retFrame, hdisj1,
    RB64.reachIn_trans hpreReach (RB64.reachIn_trans (RB64.reachIn_step hstepCall) hrCallRet),
    hretLenF, hretRel, hpresRet⟩

private theorem rb64_reachIn_callTable_interpRo {M : Module} {ro : RoState}
    {roBase spInit : UInt64} {R : RB64.Prog} {sp fuelBound fuel' : Nat}
    (hc : QbeToRB64.compileModuleRo M roBase spInit = .ok R)
    (hcall : RB64CallRoOk M ro R sp fuelBound) (hfb : fuel' ≤ fuelBound)
    {info : RB64.FnInfo} {vs : List ((t : Ty) × Val t)}
    {tbl : CallTable} {f : Sym} {fn : Fn} {fnIdx tblIdx : Nat} {vidx : Val i32}
    {vargs : Tup Val fn.as} {rets : Tup Val fn.rs}
    {m m1 : Mem 64} {s : AVM.State} {idxArg : Arg K i32} {args : Tup (Arg K) fn.as}
    (h65 : info.numSlots.toNat < 65536)
    (hreq : vs.length + max (fn.as.length + argImmCost idxArg) fn.rs.length ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (hdisj : m.inter ro.mem = ∅) (hmem : s.mem = roLoadMem ro.mem m)
    (hrel : EnvRel vs s.frame) (hevi : evalArg vs idxArg = some vidx)
    (heva : evalArgs vs args = some vargs)
    (hfnMem : fn ∈ M.fns) (hfnIdx : M.fns[fnIdx]? = some fn)
    (hluIdx : lookupFnIdx (M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs))
      f fn.as fn.rs = some fnIdx)
    (htg : tbl.targets[vidx.toNat]? = some f)
    (hctGet : (collectFnsCallTables (M.fns.map fnToTFlatFn))[tblIdx]? = some (tbl, fn.as, fn.rs))
    (hpreArgs : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitArgsTo vs.length vs.length args))
    (hpreIdx : RB64.CodeSliceAt R.code (s.pc + fn.as.length)
      (QbeToRB64.materializeArg vs.length (vs.length + fn.as.length) idxArg).1)
    (hcallGet : R.code[s.pc + fn.as.length + argImmCost idxArg]? =
      some (.bcallt (UInt32.ofNat tblIdx)
        (QbeToRB64.materializeArg vs.length (vs.length + fn.as.length) idxArg).2.1
        (UInt16.ofNat vs.length) (UInt16.ofNat vs.length)
        (UInt16.ofNat fn.as.length) (UInt16.ofNat fn.rs.length)))
    (hcallee : interpCoreRo M ro (RoCodeMap.ofModule M) sp fuel' none [] (pushTup vargs [])
      (reifyFunc fn.body) m = .ok rets m1) :
    ∃ (kTot : Nat) (retFrame : List UInt64),
      m1.inter ro.mem = ∅ ∧
      RB64.ReachIn R kTot s
        { s with pc := s.pc + fn.as.length + argImmCost idxArg + 1,
                 frame := retFrame, mem := roLoadMem ro.mem m1 } ∧
      retFrame.length = info.numSlots.toNat ∧
      EnvRel (pushTup rets vs) retFrame ∧
      (∀ j, j < vs.length → retFrame[j]? = s.frame[j]?) := by
  rcases compileModuleRo_callTables_eq hc with ⟨hRcts, hRcts32⟩
  rcases resolveCallTables_getElem? hctGet htg hluIdx with ⟨tblArr, hgetArr, hgetEntry⟩
  rw [← hRcts] at hgetArr
  rcases compileModuleRo_fn_info hc hfnMem with
    ⟨_, _, idx', calleeInfo, _, hfnIdx', hrfns', _, _, _, _, _, _, _, _, harEq, hrcEq, _⟩
  have hidxEq : fnIdx = idx' := nodup_getElem?_inj (compileModuleRo_namesNodup hc)
    (by rw [List.getElem?_map, hfnIdx]; rfl) (by rw [List.getElem?_map, hfnIdx']; rfl)
  subst idx'
  have huTbl : (UInt32.ofNat tblIdx).toNat = tblIdx := by
    have hlt : tblIdx < R.callTables.size := (Array.getElem?_eq_some_iff.mp hgetArr).1
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have huFn : (UInt32.ofNat fnIdx).toNat = fnIdx := by
    have hlt : fnIdx < R.fns.size := (Array.getElem?_eq_some_iff.mp hrfns').1
    have hsz := (compileModuleRo_fns_size hc).2.2
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hpreReach := rb64_reachIn_emitArgsTo (R := R) h65 vs.length args vargs s
    hpreArgs hrel heva (Nat.le_refl _) (by omega) hlen
  let preFrame := AVM.writeSlice s.frame vs.length (encTup vargs)
  let sPre : AVM.State := { s with pc := s.pc + fn.as.length, frame := preFrame }
  have hpreLenF : preFrame.length = info.numSlots.toNat := by
    dsimp only [preFrame]; rw [writeSlice_length, hlen]
  have hpreRel : EnvRel vs preFrame := envRel_writeSlice_ge hrel (Nat.le_refl _) (encTup vargs)
  rcases rb64_reachIn_materializeArg (R := R) (s := sPre) (scratch := vs.length + fn.as.length)
      hpreIdx hpreRel hevi (Nat.le_add_right _ _) (by omega) h65 hpreLenF with
    ⟨midFrame, hrIdx, hmidLen, hmidRel, hmidPres, hmidIdxVal, _⟩
  let preIdxLen :=
    (QbeToRB64.materializeArg vs.length (vs.length + fn.as.length) idxArg).1.length
  let sMid : AVM.State := { sPre with pc := sPre.pc + preIdxLen, frame := midFrame }
  have hpreIdxLen : preIdxLen = argImmCost idxArg :=
    rb64_materializeArg_length vs.length (vs.length + fn.as.length) idxArg
  have hmidPc : sMid.pc = s.pc + fn.as.length + argImmCost idxArg := by
    dsimp only [sMid, sPre]; rw [hpreIdxLen]
  have hreadArgs : AVM.readSlice midFrame (UInt16.ofNat vs.length).toNat
      calleeInfo.arity.toNat = encTup vargs := by
    rw [u16_toNat_ofNat_lt (by omega), harEq, readSlice_agree_interp hmidPres]
    have hbd : vs.length + (encTup vargs).length ≤ s.frame.length := by
      rw [encTup_length, hlen]; omega
    simpa only [encTup_length] using readSlice_writeSlice s.frame vs.length (encTup vargs) hbd
  have harU16 : calleeInfo.arity = UInt16.ofNat fn.as.length := by
    apply UInt16.toNat.inj; rw [harEq, u16_toNat_ofNat_lt (by omega)]
  have hrcU16 : calleeInfo.retCount = UInt16.ofNat fn.rs.length := by
    apply UInt16.toNat.inj; rw [hrcEq, u16_toNat_ofNat_lt (by omega)]
  let saved : AVM.SavedFrame := ⟨sMid.pc + 1, midFrame, s.retCount, UInt16.ofNat vs.length⟩
  let sCallee : AVM.State :=
    { pc := calleeInfo.entry.toNat
      frame := AVM.initFrame calleeInfo.numSlots.toNat (encTup vargs)
      retCount := calleeInfo.retCount.toNat
      mem := s.mem
      stk := saved :: s.stk }
  have hstepCall : RB64.step R sMid = .next sCallee := by
    have hcallMid : R.code[sMid.pc]? =
        some (.bcallt (UInt32.ofNat tblIdx)
          (QbeToRB64.materializeArg vs.length (vs.length + fn.as.length) idxArg).2.1
          (UInt16.ofNat vs.length) (UInt16.ofNat vs.length)
          (UInt16.ofNat fn.as.length) (UInt16.ofNat fn.rs.length)) := by
      rw [hmidPc]; exact hcallGet
    have hidxNat : (AVM.frameGet sMid.frame
        (QbeToRB64.materializeArg vs.length (vs.length + fn.as.length) idxArg).2.1).toNat =
        vidx.toNat := by
      dsimp only [sMid] at hmidIdxVal ⊢
      rw [hmidIdxVal]; dsimp only [encVal]
      have h64 : vidx.toNat < 2 ^ 64 := Nat.lt_trans vidx.isLt (by decide)
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h64]
    have hst := RB64.step_of_codeAt_bcallt (s := sMid) hcallMid
      (by rw [hidxNat]; exact vidx.isLt) (by rw [huTbl]; exact hgetArr)
      (by rw [hidxNat]; exact hgetEntry) (by rw [huFn]; exact hrfns') harU16 hrcU16
    dsimp only [sMid, sPre] at hst; rw [hreadArgs] at hst; exact hst
  obtain ⟨hdisj1, hsimC⟩ := hcall fuel' hfb fn fnIdx calleeInfo vargs rets m m1 sCallee
    hfnMem hfnIdx hrfns' hdisj rfl rfl rfl hmem hcallee
  dsimp only [RB64SimCont] at hsimC
  rcases hsimC with ⟨kCall, hrCallRet⟩
  let retFrame := AVM.writeSlice midFrame (UInt16.ofNat vs.length).toNat (encTup rets)
  have hretEq :
      { s with pc := s.pc + fn.as.length + argImmCost idxArg + 1,
               frame := retFrame, mem := roLoadMem ro.mem m1 } =
      { pc := saved.pc
        frame := AVM.writeSlice saved.frame saved.retBase.toNat (encTup rets)
        retCount := saved.retCount, mem := roLoadMem ro.mem m1, stk := s.stk } := by
    dsimp only [saved, retFrame]; rw [hmidPc]
  rw [← hretEq] at hrCallRet
  have hretRel : EnvRel (pushTup rets vs) retFrame := by
    dsimp only [retFrame]; rw [u16_toNat_ofNat_lt (by omega)]
    exact envRel_pushTup_writeSlice rets hmidRel (by rw [hmidLen]; omega) (by omega)
  have hretLenF : retFrame.length = info.numSlots.toNat := by
    dsimp only [retFrame]; rw [writeSlice_length, hmidLen]
  have hpresRet : ∀ j, j < vs.length → retFrame[j]? = s.frame[j]? := fun j hj => by
    dsimp only [retFrame]
    rw [u16_toNat_ofNat_lt (by omega), writeSlice_getElem?_lt _ vs.length (encTup rets) hj,
      hmidPres j (by omega)]
    exact writeSlice_getElem?_lt _ vs.length (encTup vargs) hj
  exact ⟨_, retFrame, hdisj1,
    RB64.reachIn_trans hpreReach
      (RB64.reachIn_trans hrIdx (RB64.reachIn_trans (RB64.reachIn_step hstepCall) hrCallRet)),
    hretLenF, hretRel, hpresRet⟩

private theorem rb64_reachIn_callInd_interpRo {M : Module} {ro : RoState}
    {roBase spInit : UInt64} {R : RB64.Prog} {sp fuelBound fuel' : Nat}
    (hc : QbeToRB64.compileModuleRo M roBase spInit = .ok R)
    (hcall : RB64CallRoOk M ro R sp fuelBound) (hfb : fuel' ≤ fuelBound)
    {info : RB64.FnInfo} {vs : List ((t : Ty) × Val t)}
    {fn : Fn} {fnIdx : Nat} {pc : BitVec 64} {vargs : Tup Val fn.as} {rets : Tup Val fn.rs}
    {m m1 : Mem 64} {s : AVM.State} {fnArg : Arg K i64} {args : Tup (Arg K) fn.as}
    (h65 : info.numSlots.toNat < 65536)
    (hreq : vs.length + max (fn.as.length + argImmCost fnArg) fn.rs.length ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (hdisj : m.inter ro.mem = ∅) (hmem : s.mem = roLoadMem ro.mem m)
    (hrel : EnvRel vs s.frame) (hevp : evalArg vs fnArg = some pc)
    (heva : evalArgs vs args = some vargs)
    (hfnMem : fn ∈ M.fns) (hfnIdx : M.fns[fnIdx]? = some fn)
    (hpcEq : pc = (fnHandle (UInt32.ofNat fnIdx)).toBitVec)
    (hpreArgs : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitArgsTo vs.length vs.length args))
    (hprePtr : RB64.CodeSliceAt R.code (s.pc + fn.as.length)
      (QbeToRB64.materializeArg vs.length (vs.length + fn.as.length) fnArg).1)
    (hcallGet : R.code[s.pc + fn.as.length + argImmCost fnArg]? =
      some (.bcalli
        (QbeToRB64.materializeArg vs.length (vs.length + fn.as.length) fnArg).2.1
        (UInt16.ofNat vs.length) (UInt16.ofNat vs.length)
        (UInt16.ofNat fn.as.length) (UInt16.ofNat fn.rs.length)))
    (hcallee : interpCoreRo M ro (RoCodeMap.ofModule M) sp fuel' none [] (pushTup vargs [])
      (reifyFunc fn.body) m = .ok rets m1) :
    ∃ (kTot : Nat) (retFrame : List UInt64),
      m1.inter ro.mem = ∅ ∧
      RB64.ReachIn R kTot s
        { s with pc := s.pc + fn.as.length + argImmCost fnArg + 1,
                 frame := retFrame, mem := roLoadMem ro.mem m1 } ∧
      retFrame.length = info.numSlots.toNat ∧
      EnvRel (pushTup rets vs) retFrame ∧
      (∀ j, j < vs.length → retFrame[j]? = s.frame[j]?) := by
  rcases compileModuleRo_fn_info hc hfnMem with
    ⟨_, _, idx', calleeInfo, _, hfnIdx', hrfns', _, _, _, _, _, _, _, _, harEq, hrcEq, _⟩
  have hidxEq : fnIdx = idx' := nodup_getElem?_inj (compileModuleRo_namesNodup hc)
    (by rw [List.getElem?_map, hfnIdx]; rfl) (by rw [List.getElem?_map, hfnIdx']; rfl)
  subst idx'
  have huFn : (UInt32.ofNat fnIdx).toNat = fnIdx := by
    have hlt : fnIdx < R.fns.size := (Array.getElem?_eq_some_iff.mp hrfns').1
    have hsz := (compileModuleRo_fns_size hc).2.2
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hpreReach := rb64_reachIn_emitArgsTo (R := R) h65 vs.length args vargs s
    hpreArgs hrel heva (Nat.le_refl _) (by omega) hlen
  let preFrame := AVM.writeSlice s.frame vs.length (encTup vargs)
  let sPre : AVM.State := { s with pc := s.pc + fn.as.length, frame := preFrame }
  have hpreLenF : preFrame.length = info.numSlots.toNat := by
    dsimp only [preFrame]; rw [writeSlice_length, hlen]
  have hpreRel : EnvRel vs preFrame := envRel_writeSlice_ge hrel (Nat.le_refl _) (encTup vargs)
  rcases rb64_reachIn_materializeArg (R := R) (s := sPre) (scratch := vs.length + fn.as.length)
      hprePtr hpreRel hevp (Nat.le_add_right _ _) (by omega) h65 hpreLenF with
    ⟨midFrame, hrPtr, hmidLen, hmidRel, hmidPres, hmidPtrVal, _⟩
  let prePtrLen :=
    (QbeToRB64.materializeArg vs.length (vs.length + fn.as.length) fnArg).1.length
  let sMid : AVM.State := { sPre with pc := sPre.pc + prePtrLen, frame := midFrame }
  have hprePtrLen : prePtrLen = argImmCost fnArg :=
    rb64_materializeArg_length vs.length (vs.length + fn.as.length) fnArg
  have hmidPc : sMid.pc = s.pc + fn.as.length + argImmCost fnArg := by
    dsimp only [sMid, sPre]; rw [hprePtrLen]
  have hreadArgs : AVM.readSlice midFrame (UInt16.ofNat vs.length).toNat
      calleeInfo.arity.toNat = encTup vargs := by
    rw [u16_toNat_ofNat_lt (by omega), harEq, readSlice_agree_interp hmidPres]
    have hbd : vs.length + (encTup vargs).length ≤ s.frame.length := by
      rw [encTup_length, hlen]; omega
    simpa only [encTup_length] using readSlice_writeSlice s.frame vs.length (encTup vargs) hbd
  have harU16 : calleeInfo.arity = UInt16.ofNat fn.as.length := by
    apply UInt16.toNat.inj; rw [harEq, u16_toNat_ofNat_lt (by omega)]
  have hrcU16 : calleeInfo.retCount = UInt16.ofNat fn.rs.length := by
    apply UInt16.toNat.inj; rw [hrcEq, u16_toNat_ofNat_lt (by omega)]
  have hdecPtr : decodeFnHandle? (AVM.frameGet sMid.frame
      (QbeToRB64.materializeArg vs.length (vs.length + fn.as.length) fnArg).2.1) =
      some (UInt32.ofNat fnIdx) := by
    dsimp only [sMid] at hmidPtrVal ⊢
    rw [hmidPtrVal, hpcEq, encVal_i64_toBitVec, decodeFnHandle?_fnHandle]
  let saved : AVM.SavedFrame := ⟨sMid.pc + 1, midFrame, s.retCount, UInt16.ofNat vs.length⟩
  let sCallee : AVM.State :=
    { pc := calleeInfo.entry.toNat
      frame := AVM.initFrame calleeInfo.numSlots.toNat (encTup vargs)
      retCount := calleeInfo.retCount.toNat
      mem := s.mem
      stk := saved :: s.stk }
  have hstepCall : RB64.step R sMid = .next sCallee := by
    have hcallMid : R.code[sMid.pc]? =
        some (.bcalli (QbeToRB64.materializeArg vs.length (vs.length + fn.as.length) fnArg).2.1
          (UInt16.ofNat vs.length) (UInt16.ofNat vs.length)
          (UInt16.ofNat fn.as.length) (UInt16.ofNat fn.rs.length)) := by
      rw [hmidPc]; exact hcallGet
    have hst := RB64.step_of_codeAt_bcalli (s := sMid) hcallMid hdecPtr
      (by rw [huFn]; exact hrfns') harU16 hrcU16
    dsimp only [sMid, sPre] at hst; rw [hreadArgs] at hst; exact hst
  obtain ⟨hdisj1, hsimC⟩ := hcall fuel' hfb fn fnIdx calleeInfo vargs rets m m1 sCallee
    hfnMem hfnIdx hrfns' hdisj rfl rfl rfl hmem hcallee
  dsimp only [RB64SimCont] at hsimC
  rcases hsimC with ⟨kCall, hrCallRet⟩
  let retFrame := AVM.writeSlice midFrame (UInt16.ofNat vs.length).toNat (encTup rets)
  have hretEq :
      { s with pc := s.pc + fn.as.length + argImmCost fnArg + 1,
               frame := retFrame, mem := roLoadMem ro.mem m1 } =
      { pc := saved.pc
        frame := AVM.writeSlice saved.frame saved.retBase.toNat (encTup rets)
        retCount := saved.retCount, mem := roLoadMem ro.mem m1, stk := s.stk } := by
    dsimp only [saved, retFrame]; rw [hmidPc]
  rw [← hretEq] at hrCallRet
  have hretRel : EnvRel (pushTup rets vs) retFrame := by
    dsimp only [retFrame]; rw [u16_toNat_ofNat_lt (by omega)]
    exact envRel_pushTup_writeSlice rets hmidRel (by rw [hmidLen]; omega) (by omega)
  have hretLenF : retFrame.length = info.numSlots.toNat := by
    dsimp only [retFrame]; rw [writeSlice_length, hmidLen]
  have hpresRet : ∀ j, j < vs.length → retFrame[j]? = s.frame[j]? := fun j hj => by
    dsimp only [retFrame]
    rw [u16_toNat_ofNat_lt (by omega), writeSlice_getElem?_lt _ vs.length (encTup rets) hj,
      hmidPres j (by omega)]
    exact writeSlice_getElem?_lt _ vs.length (encTup vargs) hj
  exact ⟨_, retFrame, hdisj1,
    RB64.reachIn_trans hpreReach
      (RB64.reachIn_trans hrPtr (RB64.reachIn_trans (RB64.reachIn_step hstepCall) hrCallRet)),
    hretLenF, hretRel, hpresRet⟩

private theorem rb64_push1_frameSet_pres {rs : List Ty} {vs : List ((t : Ty) × Val t)}
    {ls : List (GroupFrame rs)} {s : AVM.State} {numSlots : Nat} {p : BitVec 64}
    (h65 : numSlots < 65536) (hdep1 : vs.length + 1 ≤ numSlots)
    (hlen : s.frame.length = numSlots) (hrel : EnvRel vs s.frame)
    (hls : RB64LsDepthOk vs.length ls) (hallRel : ∀ f ∈ ls, EnvRel f.vs s.frame) :
    let frame' := AVM.frameSet s.frame (UInt16.ofNat vs.length) (encVal (t := i64) p)
    frame'.length = numSlots ∧
    EnvRel (⟨i64, p⟩ :: vs) frame' ∧
    RB64LsDepthOk (⟨i64, p⟩ :: vs).length ls ∧
    ∀ f ∈ ls, EnvRel f.vs frame' := by
  refine ⟨by rw [frameSet_length, hlen], envRel_cons hrel (by omega) (by omega) i64 p,
    rb64LsDepthOk_mono (by simp only [List.length_cons]; omega) hls, fun f hf => ?_⟩
  refine envRel_of_agree (hallRel f hf) (by rw [frameSet_length]; omega) fun idx hlt => ?_
  dsimp only [AVM.frameSet]
  have hltVs : idx < vs.length := Nat.lt_of_lt_of_le hlt (rb64LsDepthOk_mem_le hls f hf)
  exact List.getElem?_set_ne (by rw [u16_toNat_ofNat_lt (by omega)]; omega)

private theorem rb64_store_interpRo_step {R : RB64.Prog} {info : RB64.FnInfo} {ro : RoState}
    {vs : List ((t : Ty) × Val t)} {t : Ty} {v : Arg K t} {a : Arg K i64}
    {vVal : Val t} {aVal : BitVec 64} {li : Int} {m : Mem 64} {s : AVM.State}
    (hwf : RB64.wfRange R.code R.fns info info.entry.toNat info.codeLen.toNat = true)
    (h65 : info.numSlots.toNat < 65536) (hsup : tyFiMemSupported t = true)
    (hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitStore vs.length v a))
    (hlo : info.entry.toNat ≤ s.pc)
    (hhi : s.pc + (QbeToRB64.emitStore vs.length v a).length ≤
      info.entry.toNat + info.codeLen.toNat)
    (hrel : EnvRel vs s.frame) (hreq : vs.length + 2 ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (hdisj : m.inter ro.mem = ∅) (hmem : s.mem = roLoadMem ro.mem m)
    (hevv : evalArg vs v = some vVal) (heva : evalArg vs a = some aVal)
    (hli : m.loadInt aVal t.bytes = some li) :
    ∃ frame',
      (storeMem m t aVal vVal).inter ro.mem = ∅ ∧
      storeMem s.mem t aVal vVal = roLoadMem ro.mem (storeMem m t aVal vVal) ∧
      RB64.ReachIn R (QbeToRB64.emitStore vs.length v a).length s
        { s with pc := s.pc + (QbeToRB64.emitStore vs.length v a).length
                 frame := frame', mem := storeMem s.mem t aVal vVal } ∧
      frame'.length = info.numSlots.toNat ∧
      EnvRel vs frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  have hokM : storeOk m t aVal := ⟨li, hli⟩
  have hdisjNext : (storeMem m t aVal vVal).inter ro.mem = ∅ :=
    storeMem_inter_eq_empty_of_disjoint hdisj hokM
  have hokTot : storeOk s.mem t aVal = true := by
    have h1 := storeOk_union_of_disjoint hdisj hokM
    rw [← roLoadMem_comm_of_disjoint hdisj, ← hmem] at h1
    exact propext ⟨fun _ => rfl, fun _ => h1⟩
  have hmemNext : storeMem s.mem t aVal vVal = roLoadMem ro.mem (storeMem m t aVal vVal) := by
    rw [hmem, roLoadMem_comm_of_disjoint hdisj, ← storeMem_union_of_disjoint hdisj hokM,
      ← roLoadMem_comm_of_disjoint hdisjNext]
  rcases RB64.emitStore_sound hwf h65 s vs v a vVal aVal hsup hcode hlo hhi hrel hreq hlen
    hevv heva hokTot with ⟨frame', hr, hflen', hrel', hpres⟩
  exact ⟨frame', hdisjNext, hmemNext, hr, hflen', hrel', hpres⟩

private theorem rb64_bnez_interpRo_step {R : RB64.Prog} {s : AVM.State}
    {vs : List ((t : Ty) × Val t)} {i tgtPc : Nat} {b : Bool}
    (hbrGet : R.code[s.pc]? = some (.bnez (slotOf vs.length i) (UInt32.ofNat tgtPc)))
    (hrel : EnvRel vs s.frame) (h65 : vs.length < 65536)
    (hevc : evalArg vs (.var (t := .bool) i) = some b) (htgt32 : tgtPc < 2 ^ 32) :
    RB64.ReachIn R 1 s { s with pc := if b then tgtPc else s.pc + 1 } := by
  have hl := envRel_lookupV hrel h65 hevc
  have htgt : (UInt32.ofNat tgtPc).toNat = tgtPc := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt htgt32]
  have hst := RB64.step_of_codeAt_bnez hbrGet
  cases b with
  | true =>
    have hne1 : (encVal (t := .bool) true != 0) = true := by decide
    simp only [hl, hne1, ↓reduceIte, htgt] at hst; exact RB64.reachIn_step hst
  | false =>
    have heq0 : (encVal (t := .bool) false != 0) = false := by decide
    simp only [hl, heq0, Bool.false_eq_true, ↓reduceIte] at hst; exact RB64.reachIn_step hst

private theorem rb64_ret_interpRo_case {R : RB64.Prog} {info : RB64.FnInfo} {ro : RoState}
    {rs : List Ty} {vs : List ((t : Ty) × Val t)} {vs' : Tup (Arg K) rs}
    {rets : Tup Val rs} {m : Mem 64} {ctx : RoCtx} {s : AVM.State}
    (hwf : RB64.wfRange R.code R.fns info info.entry.toNat info.codeLen.toNat = true)
    (h65 : info.numSlots.toNat < 65536) (hretc : s.retCount = info.retCount.toNat)
    (hretLen : info.retCount.toNat = rs.length) (hlo : info.entry.toNat ≤ s.pc)
    (hhi : s.pc + QbeToRB64.sizeRo ctx.toDepth (.ret vs') ≤ info.entry.toNat + info.codeLen.toNat)
    (hdepth : vs.length = ctx.depth)
    (hreq : QbeToRB64.reqSlotsTFlatRo ctx.toDepth (.ret vs') ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (hdisj : m.inter ro.mem = ∅) (hmem : s.mem = roLoadMem ro.mem m)
    (hrel : EnvRel vs s.frame) (hcode : RB64CodeAtRo R s.pc ctx (.ret vs'))
    (hev : evalArgs vs vs' = some rets) :
    m.inter ro.mem = ∅ ∧ RB64SimCont R s rets (roLoadMem ro.mem m) := by
  dsimp only [RB64CodeAtRo, QbeToRB64.emitRo] at hcode
  dsimp only [QbeToRB64.sizeRo, QbeToRB64.reqSlotsTFlatRo, RoCtx.toDepth] at hhi hreq
  rw [← hdepth] at hcode hreq
  have hlenRet := rb64_emitRet_length vs.length vs'
  have hret := RB64.emitRet_sound hwf h65 s vs vs' rets hcode hlo (by omega)
    hrel hreq hlen (hretc.trans hretLen) hev
  refine ⟨hdisj, ?_⟩
  dsimp only [RB64SimCont]
  cases hstk' : s.stk with
  | nil => rw [← hmem]; exact ⟨_, hret.1 hstk'⟩
  | cons saved rest => rw [← hmem]; exact ⟨_, hret.2 saved rest hstk'⟩

private theorem rb64_jump_interpRo_prep {R : RB64.Prog} {sigs : List SigEntry}
    {fnNames roNames : List Sym} {info : RB64.FnInfo} {fnTable : List FnEntry}
    {roTable : List RoEntry} {ctTable : List CallTableKey} {rs ts : List Ty}
    {ls : List (GroupFrame rs)} {vs : List ((t : Ty) × Val t)} {j : Nat}
    {args : Tup (Arg K) ts} {vargs : Tup Val ts} {b : TFlat rs}
    {vs_tgt : List ((t : Ty) × Val t)} {ls_tgt : List (GroupFrame rs)}
    {ctx : RoCtx} {s : AVM.State}
    (h32 : info.entry.toNat + info.codeLen.toNat < 2 ^ 32) (h65 : info.numSlots.toNat < 65536)
    (hdepth : vs.length = ctx.depth)
    (hreq : QbeToRB64.reqSlotsTFlatRo ctx.toDepth (.jump (rs := rs) j args) ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat) (hrel : EnvRel vs s.frame)
    (hls : RB64LsDepthOk vs.length ls)
    (hlbl : RB64LblRelInterpRo R sigs fnNames roNames info fnTable roTable ctTable ls ctx.lbls)
    (hallRel : ∀ f ∈ ls, EnvRel f.vs s.frame)
    (_hfnt : ctx.fnTable = fnTable) (_hct : ctx.ctTable = ctTable) (_hrt : ctx.roTable = roTable)
    (hcode : RB64CodeAtRo R s.pc ctx (.jump (rs := rs) j args))
    (heva : evalArgs vs args = some vargs)
    (hlu : lookupLabel ls j = some ⟨ts, b, vs_tgt, ls_tgt⟩) :
    ∃ (infoLbl : LblInfo) (lbls_tgt : List LblInfo) (frame' : List UInt64) (kSteps : Nat),
      let ctx' : RoCtx :=
        { depth := vs_tgt.length + ts.length, lbls := lbls_tgt,
          fnTable := fnTable, ctTable := ctTable, roTable := roTable, stackOff := 0 }
      RB64.ReachIn R kSteps s { s with pc := infoLbl.pc, frame := frame' } ∧
      info.entry.toNat ≤ infoLbl.pc ∧
      infoLbl.pc + QbeToRB64.sizeRo ctx'.toDepth b ≤ info.entry.toNat + info.codeLen.toNat ∧
      QbeToRB64.reqSlotsTFlatRo ctx'.toDepth b ≤ info.numSlots.toNat ∧
      frame'.length = info.numSlots.toNat ∧
      EnvRel (pushTup vargs vs_tgt) frame' ∧
      RB64LsDepthOk (pushTup vargs vs_tgt).length ls_tgt ∧
      RB64LblRelInterpRo R sigs fnNames roNames info fnTable roTable ctTable ls_tgt lbls_tgt ∧
      (∀ f ∈ ls_tgt, EnvRel f.vs frame') ∧
      RB64CodeAtRo R infoLbl.pc ctx' b ∧
      tflatFiRoSupported sigs fnNames roNames b = true ∧
      b.noStackAlloc = true ∧
      tflatCallTablesIn ctTable b := by
  obtain ⟨hls_tgt, ⟨f_tgt, hf_tgt, hfv_tgt⟩, hsub_tgt⟩ := rb64LsDepthOk_lookupLabel hls hlu
  obtain ⟨infoLbl, lbls_tgt, hgetLbl, hsd, _, _, hpc1, hpc2, hreqB, hcb, hsupB, hnoB,
    hctB, hlbl_tgt⟩ := rb64LblRelInterpRo_lookupLabel hlbl hlu
  dsimp only [RB64CodeAtRo, QbeToRB64.emitRo] at hcode; rw [hgetLbl] at hcode; dsimp only at hcode
  dsimp only [QbeToRB64.reqSlotsTFlatRo, RoCtx.toDepth] at hreq
  rw [listNatGet?_map_savedDepth, hgetLbl] at hreq; dsimp only [Option.map] at hreq
  rw [← hdepth, hsd] at hcode hreq
  have hrelTgt : EnvRel vs_tgt s.frame := hfv_tgt ▸ hallRel f_tgt hf_tgt
  have hsdLeVs : vs_tgt.length ≤ vs.length := hfv_tgt ▸ rb64LsDepthOk_mem_le hls f_tgt hf_tgt
  have hposB := rb64_sizeRo_pos
    { depth := vs_tgt.length + ts.length, lbls := lbls_tgt.map (·.savedDepth) } b
  obtain ⟨frame', hrJm, hflen', _, hrel', hpres⟩ :=
    rb64_reachIn_emitJumpMoves (R := R) (info := info) h65 h32 s vs vs_tgt infoLbl.pc
      args vargs hcode (by omega) hrel hrelTgt hsdLeVs hreq hlen heva
  exact ⟨infoLbl, lbls_tgt, frame', _, hrJm, hpc1, hpc2, hreqB, hflen', hrel',
    rb64LsDepthOk_mono (by rw [pushTup_length]; exact Nat.le_add_right _ _) hls_tgt, hlbl_tgt,
    fun f hf => envRel_of_agree (hallRel f (hsub_tgt f hf)) (by omega)
      (fun idx hlt => hpres idx (Nat.lt_of_lt_of_le hlt (rb64LsDepthOk_mem_le hls_tgt f hf))),
    hcb, hsupB, hnoB, hctB⟩

private theorem rb64_roAddr_interpRo_step {R : RB64.Prog} {roBase : UInt64} {info : RB64.FnInfo}
    {rs : List Ty} {ls : List (GroupFrame rs)} {vs : List ((t : Ty) × Val t)} {s : AVM.State}
    {ctx : RoCtx} {roTable : List RoEntry} {sym : Sym} {k : TFlat rs} {off : Nat} {p : BitVec 64}
    (hroB : R.roBase = roBase) (h65 : info.numSlots.toNat < 65536)
    (hdepth : vs.length = ctx.depth) (hreq : ctx.depth + 1 ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat) (hrel : EnvRel vs s.frame)
    (hls : RB64LsDepthOk vs.length ls) (hallRel : ∀ f ∈ ls, EnvRel f.vs s.frame)
    (hrt : ctx.roTable = roTable) (hluOff : lookupRoOff roTable sym = some off)
    (hval : roBase + (UInt32.ofNat off).toUInt64 = encVal (t := i64) p)
    (hcode : RB64CodeAtRo R s.pc ctx (.roAddr sym k)) :
    let frame' := AVM.frameSet s.frame (UInt16.ofNat vs.length) (encVal (t := i64) p)
    RB64.ReachIn R 1 s { s with pc := s.pc + 1, frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧ EnvRel (⟨i64, p⟩ :: vs) frame' ∧
      RB64LsDepthOk (⟨i64, p⟩ :: vs).length ls ∧ (∀ f ∈ ls, EnvRel f.vs frame') ∧
      RB64CodeAtRo R (s.pc + 1) (ctx.pushDepth 1) k := by
  have hca := rb64CodeAtRo_roAddr hcode; dsimp only at hca
  rw [hrt, hluOff, ← hdepth] at hca; dsimp only at hca
  have hst := RB64.step_of_codeAt_roAddr hca.1
  rw [hroB, hval] at hst
  obtain ⟨hflen', hrel', hls', hall'⟩ := rb64_push1_frameSet_pres (p := p) h65
    (by omega) hlen hrel hls hallRel
  exact ⟨RB64.reachIn_step hst, hflen', hrel', hls', hall', hca.2⟩

private theorem rb64_fnAddr_interpRo_step {R : RB64.Prog} {info : RB64.FnInfo}
    {rs : List Ty} {ls : List (GroupFrame rs)} {vs : List ((t : Ty) × Val t)} {s : AVM.State}
    {ctx : RoCtx} {fnTable : List FnEntry} {sym : Sym} {k : TFlat rs} {idx : Nat}
    (h65 : info.numSlots.toNat < 65536) (hdepth : vs.length = ctx.depth)
    (hreq : ctx.depth + 1 ≤ info.numSlots.toNat) (hlen : s.frame.length = info.numSlots.toNat)
    (hrel : EnvRel vs s.frame) (hls : RB64LsDepthOk vs.length ls)
    (hallRel : ∀ f ∈ ls, EnvRel f.vs s.frame) (hfnt : ctx.fnTable = fnTable)
    (hluIdx : lookupFnNameIdx fnTable sym = some idx)
    (hcode : RB64CodeAtRo R s.pc ctx (.fnAddr sym k)) :
    let p : BitVec 64 := (fnHandle (UInt32.ofNat idx)).toBitVec
    let frame' := AVM.frameSet s.frame (UInt16.ofNat vs.length) (encVal (t := i64) p)
    RB64.ReachIn R 1 s { s with pc := s.pc + 1, frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧ EnvRel (⟨i64, p⟩ :: vs) frame' ∧
      RB64LsDepthOk (⟨i64, p⟩ :: vs).length ls ∧ (∀ f ∈ ls, EnvRel f.vs frame') ∧
      RB64CodeAtRo R (s.pc + 1) (ctx.pushDepth 1) k := by
  have hca := rb64CodeAtRo_fnAddr hcode; dsimp only at hca
  rw [hfnt, hluIdx, ← hdepth] at hca; dsimp only at hca
  have hst := RB64.step_of_codeAt_movi hca.1
  rw [← encVal_i64_toBitVec (fnHandle (UInt32.ofNat idx))] at hst
  obtain ⟨hflen', hrel', hls', hall'⟩ :=
    rb64_push1_frameSet_pres (p := (fnHandle (UInt32.ofNat idx)).toBitVec) h65
      (by omega) hlen hrel hls hallRel
  exact ⟨RB64.reachIn_step hst, hflen', hrel', hls', hall', hca.2⟩

private theorem rb64_interpCoreRo_simCont (M : Module) (ro : RoState) (roTable : List RoEntry)
    (roBase spInit : UInt64) (R : RB64.Prog) (sp : Nat)
    (hc : QbeToRB64.compileModuleRo M roBase spInit = .ok R)
    (hRoAgree : RoLayoutAgree M ro roTable roBase)
    (fuelBound : Nat) (hcall : RB64CallRoOk M ro R sp fuelBound) :
    ∀ (fuel : Nat), fuel ≤ fuelBound + 1 →
    ∀ (info : RB64.FnInfo) {rs : List Ty}
      (ls : List (GroupFrame rs)) (vs : List ((t : Ty) × Val t))
      (tf : TFlat rs) (m m' : Mem 64) (res : Tup Val rs)
      (ctx : RoCtx) (s : AVM.State),
      s.retCount = info.retCount.toNat → info.retCount.toNat = rs.length →
      RB64.wfRange R.code R.fns info info.entry.toNat info.codeLen.toNat = true →
      info.entry.toNat + info.codeLen.toNat < 2 ^ 32 → info.numSlots.toNat < 65536 →
      info.entry.toNat ≤ s.pc →
      s.pc + QbeToRB64.sizeRo ctx.toDepth tf ≤ info.entry.toNat + info.codeLen.toNat →
      vs.length = ctx.depth → QbeToRB64.reqSlotsTFlatRo ctx.toDepth tf ≤ info.numSlots.toNat →
      s.frame.length = info.numSlots.toNat → m.inter ro.mem = ∅ →
      s.mem = roLoadMem ro.mem m → EnvRel vs s.frame → RB64LsDepthOk vs.length ls →
      RB64LblRelInterpRo R (M.fns.map Fn.sig) (M.fns.map Fn.name)
        (M.rodata.map RodataDef.name) info
        (M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)) roTable
        (collectFnsCallTables (M.fns.map fnToTFlatFn)) ls ctx.lbls →
      (∀ f ∈ ls, EnvRel f.vs s.frame) →
      ctx.fnTable = (M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)) →
      ctx.ctTable = collectFnsCallTables (M.fns.map fnToTFlatFn) →
      ctx.roTable = roTable → ctx.stackOff = 0 → RB64CodeAtRo R s.pc ctx tf →
      tflatFiRoSupported (M.fns.map Fn.sig) (M.fns.map Fn.name)
        (M.rodata.map RodataDef.name) tf = true →
      tf.noStackAlloc = true → tflatCallTablesIn ctx.ctTable tf →
      interpCoreRo M ro (RoCodeMap.ofModule M) sp fuel none ls vs tf m = .ok res m' →
      m'.inter ro.mem = ∅ ∧ RB64SimCont R s res (roLoadMem ro.mem m')
  | 0 => fun _ _ {_} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hinterp => by
    simp [interpCoreRo] at hinterp
  | fuel' + 1 => fun hfb info {rs} ls vs tf m m' res ctx s
      hretc hretLen hwf h32 h65 hlo hhi hdepth hreq hlen hdisj hmem hrel hls hlbl hallRel
      hfnt hct hrt hso hcode hsup hno hctIn hinterp => by
    have ih := rb64_interpCoreRo_simCont M ro roTable roBase spInit R sp hc hRoAgree fuelBound hcall
      fuel' (by omega)
    have hdepLe : vs.length ≤ info.numSlots.toNat := by
      have hge := reqSlotsTFlatRo_ge_depth ctx.toDepth tf
      change ctx.depth ≤ _ at hge; omega
    have h32Fns : M.fns.length < 2 ^ 32 := by have := compileModuleRo_fns_size hc; omega
    cases tf with
    | stackalloc _ _ _ _ _ => simp [TFlat.noStackAlloc] at hno
    | let_ op k =>
      rename_i ts
      dsimp only [interpCoreRo] at hinterp
      cases hev : evalOp vs op with
      | none => rw [hev] at hinterp; cases hinterp
      | some r =>
        rw [hev] at hinterp; dsimp only at hinterp
        simp only [tflatFiRoSupported, Bool.and_eq_true] at hsup
        dsimp only [QbeToRB64.sizeRo, QbeToRB64.reqSlotsTFlatRo] at hhi hreq
        have hca := rb64CodeAtRo_let hcode; rw [← hdepth] at hca
        have hlenOp := rb64_emitOp_length vs.length op
        have hposK := rb64_sizeRo_pos (ctx.toDepth.pushDepth ts.length) k
        have hop := RB64.emitOp_sound hwf h65 s vs op r hsup.1 hca.1 hlo (by omega)
          hrel (by rw [hdepth]; exact Nat.le_trans (Nat.le_max_left _ _) hreq) hlen hev
        rcases hop with ⟨frame', hr, hflen', _, hrel', hpres⟩
        let s' : AVM.State :=
          { s with pc := s.pc + (QbeToRB64.emitOp vs.length op).length, frame := frame' }
        obtain ⟨hdisj', hsim'⟩ := ih info ls (pushTup r vs) k m m' res (ctx.pushDepth ts.length) s'
          hretc hretLen hwf h32 h65 (by dsimp only [s']; omega)
          (by dsimp only [s']; rw [hlenOp, roCtx_pushDepth_toDepth]; omega)
          (by simp only [RoCtx.pushDepth, pushTup_length, hdepth])
          (by rw [roCtx_pushDepth_toDepth]; exact Nat.le_trans (Nat.le_max_right _ _) hreq)
          hflen' hdisj hmem hrel'
          (rb64LsDepthOk_mono (by rw [pushTup_length]; exact Nat.le_add_right _ _) hls) hlbl
          (fun f hf => envRel_of_agree (hallRel f hf) (by dsimp only [s']; omega)
            (fun idx hlt => hpres idx (Nat.lt_of_lt_of_le hlt (rb64LsDepthOk_mem_le hls f hf))))
          hfnt hct hrt hso hca.2 hsup.2 hno hctIn hinterp
        exact ⟨hdisj', rb64SimCont_of_reachIn hr rfl hsim'⟩
    | roAddr sym k =>
      dsimp only [interpCoreRo] at hinterp
      cases hp : ro.addr sym with
      | none => rw [hp] at hinterp; cases hinterp
      | some p =>
        rw [hp] at hinterp
        rcases hRoAgree.roAddr_agree sym p hp with ⟨off, hluOff, _, hval⟩
        simp only [tflatFiRoSupported, Bool.and_eq_true] at hsup
        dsimp only [QbeToRB64.sizeRo, QbeToRB64.reqSlotsTFlatRo] at hhi hreq
        obtain ⟨hr, hflen', hrel', hls', hall', hkCode⟩ := rb64_roAddr_interpRo_step
          (compileModuleRo_roBase hc) h65 hdepth (Nat.le_trans (Nat.le_max_left _ _) hreq)
          hlen hrel hls hallRel hrt hluOff hval hcode
        obtain ⟨hdisj', hsim'⟩ := ih info ls (⟨i64, p⟩ :: vs) k m m' res (ctx.pushDepth 1)
          { s with pc := s.pc + 1,
                   frame := AVM.frameSet s.frame (UInt16.ofNat vs.length) (encVal (t := i64) p) }
          hretc hretLen hwf h32 h65 (by dsimp only; omega)
          (by dsimp only; rw [roCtx_pushDepth_toDepth]; omega)
          (by simp only [RoCtx.pushDepth, List.length_cons, hdepth])
          (by rw [roCtx_pushDepth_toDepth]; exact Nat.le_trans (Nat.le_max_right _ _) hreq)
          hflen' hdisj hmem hrel' hls' hlbl hall' hfnt hct hrt hso hkCode hsup.2 hno hctIn hinterp
        exact ⟨hdisj', rb64SimCont_of_reachIn hr rfl hsim'⟩
    | fnAddr sym k =>
      dsimp only [interpCoreRo] at hinterp
      cases hp : (RoCodeMap.ofModule M).addrOfSym sym with
      | none => rw [hp] at hinterp; cases hinterp
      | some p =>
        rw [hp] at hinterp
        simp only [tflatFiRoSupported, Bool.and_eq_true] at hsup
        rcases lookupFnNameIdx_of_contains M sym hsup.1 with ⟨idx, fn, hlt, hget, hnm, hluIdx⟩
        have hcm := roCodeMap_ofModule_addrOfSym h32Fns (compileModuleRo_namesNodup hc) hget
        rw [hnm, hp] at hcm; injection hcm with hpEq; subst hpEq
        dsimp only [QbeToRB64.sizeRo, QbeToRB64.reqSlotsTFlatRo] at hhi hreq
        obtain ⟨hr, hflen', hrel', hls', hall', hkCode⟩ := rb64_fnAddr_interpRo_step
          h65 hdepth (Nat.le_trans (Nat.le_max_left _ _) hreq) hlen hrel hls hallRel hfnt
          hluIdx hcode
        obtain ⟨hdisj', hsim'⟩ := ih info ls
          (⟨i64, (fnHandle (UInt32.ofNat idx)).toBitVec⟩ :: vs) k m m' res (ctx.pushDepth 1)
          { s with
            pc := s.pc + 1
            frame := AVM.frameSet s.frame (UInt16.ofNat vs.length)
              (encVal (t := i64) (fnHandle (UInt32.ofNat idx)).toBitVec) }
          hretc hretLen hwf h32 h65 (by dsimp only; omega)
          (by dsimp only; rw [roCtx_pushDepth_toDepth]; omega)
          (by simp only [RoCtx.pushDepth, List.length_cons, hdepth])
          (by rw [roCtx_pushDepth_toDepth]; exact Nat.le_trans (Nat.le_max_right _ _) hreq)
          hflen' hdisj hmem hrel' hls' hlbl hall' hfnt hct hrt hso hkCode hsup.2 hno hctIn hinterp
        exact ⟨hdisj', rb64SimCont_of_reachIn hr rfl hsim'⟩
    | load t a k =>
      dsimp only [interpCoreRo] at hinterp
      cases heva : evalArg vs a with
      | none => rw [heva] at hinterp; cases hinterp
      | some aVal =>
        rw [heva] at hinterp; dsimp only at hinterp
        cases hld : loadVal (roLoadMem ro.mem m) t aVal with
        | none => rw [hld] at hinterp; cases hinterp
        | some v =>
          rw [hld] at hinterp
          simp only [tflatFiRoSupported, Bool.and_eq_true] at hsup
          dsimp only [QbeToRB64.sizeRo, QbeToRB64.reqSlotsTFlatRo] at hhi hreq
          have hca := rb64CodeAtRo_load hcode; rw [← hdepth] at hca
          have hlenLd := rb64_emitLoad_length vs.length t a
          have hposK := rb64_sizeRo_pos (ctx.toDepth.pushDepth 1) k
          have hload := RB64.emitLoad_sound hwf h65 s vs t a aVal v hsup.1 hca.1 hlo (by omega)
            hrel (by rw [hdepth]; exact Nat.le_trans (Nat.le_max_left _ _) hreq) hlen heva
            (by rw [hmem]; exact hld)
          rcases hload with ⟨frame', hr, hflen', hrel', hpres⟩
          let s' : AVM.State :=
            { s with pc := s.pc + (QbeToRB64.emitLoad vs.length t a).length, frame := frame' }
          obtain ⟨hdisj', hsim'⟩ := ih info ls (⟨t, v⟩ :: vs) k m m' res (ctx.pushDepth 1) s'
            hretc hretLen hwf h32 h65 (by dsimp only [s']; omega)
            (by dsimp only [s']; rw [hlenLd, roCtx_pushDepth_toDepth]; omega)
            (by simp only [RoCtx.pushDepth, List.length_cons, hdepth])
            (by rw [roCtx_pushDepth_toDepth]; exact Nat.le_trans (Nat.le_max_right _ _) hreq)
            hflen' hdisj hmem hrel'
            (rb64LsDepthOk_mono (by simp only [List.length_cons]; omega) hls) hlbl
            (fun f hf => envRel_of_agree (hallRel f hf) (by dsimp only [s']; omega)
              (fun idx hlt => hpres idx (Nat.lt_of_lt_of_le hlt (rb64LsDepthOk_mem_le hls f hf))))
            hfnt hct hrt hso hca.2 hsup.2 hno hctIn hinterp
          exact ⟨hdisj', rb64SimCont_of_reachIn hr rfl hsim'⟩
    | store v a k =>
      rename_i t
      dsimp only [interpCoreRo] at hinterp
      cases hevv : evalArg vs v with
      | none => rw [hevv] at hinterp; cases hinterp
      | some vVal =>
        cases heva : evalArg vs a with
        | none => rw [hevv, heva] at hinterp; cases hinterp
        | some aVal =>
          rw [hevv, heva] at hinterp; dsimp only at hinterp
          cases hli : m.loadInt aVal t.bytes with
          | none => rw [hli] at hinterp; cases hinterp
          | some li =>
            rw [hli] at hinterp
            simp only [tflatFiRoSupported, Bool.and_eq_true] at hsup
            dsimp only [QbeToRB64.sizeRo, QbeToRB64.reqSlotsTFlatRo] at hhi hreq
            have hca := rb64CodeAtRo_store hcode; rw [← hdepth] at hca
            have hlenSt := rb64_emitStore_length vs.length v a
            have hposK := rb64_sizeRo_pos ctx.toDepth k
            obtain ⟨frame', hdisjNext, hmemNext, hr, hflen', hrel', hpres⟩ :=
              rb64_store_interpRo_step hwf h65 hsup.1 hca.1 hlo (by omega) hrel
                (by rw [hdepth]; exact Nat.le_trans (Nat.le_max_left _ _) hreq) hlen
                hdisj hmem hevv heva hli
            let s' : AVM.State :=
              { s with pc := s.pc + (QbeToRB64.emitStore vs.length v a).length,
                       frame := frame', mem := storeMem s.mem t aVal vVal }
            obtain ⟨hdisj', hsim'⟩ := ih info ls vs k (storeMem m t aVal vVal) m' res ctx s'
              hretc hretLen hwf h32 h65 (by dsimp only [s']; omega)
              (by dsimp only [s']; rw [hlenSt]; omega) hdepth
              (Nat.le_trans (Nat.le_max_right _ _) hreq) hflen' hdisjNext hmemNext hrel' hls hlbl
              (fun f hf => envRel_of_agree (hallRel f hf) (by dsimp only [s']; omega)
                (fun idx hlt => hpres idx (Nat.lt_of_lt_of_le hlt (rb64LsDepthOk_mem_le hls f hf))))
              hfnt hct hrt hso hca.2 hsup.2 hno hctIn hinterp
            exact ⟨hdisj', rb64SimCont_of_reachIn hr rfl hsim'⟩
    | @call f as bs args k _ =>
      dsimp only [interpCoreRo] at hinterp
      cases heva : evalArgs vs args with
      | none => rw [heva] at hinterp; cases hinterp
      | some vargs =>
        rw [heva] at hinterp; dsimp only at hinterp
        simp only [tflatFiRoSupported, Bool.and_eq_true] at hsup
        rcases lookupFn_eq_lookupFnIdx M f as bs hsup.1 with
          ⟨idx, fn, _, hfnIdx, hfnMem, hluIdx, h1, h2, hluFn⟩
        rw [hluFn] at hinterp; dsimp only at hinterp
        have h1' : as = fn.as := h1.symm; have h2' : bs = fn.rs := h2.symm
        subst h1' h2'; dsimp only at hinterp
        cases hcallee : interpCoreRo M ro (RoCodeMap.ofModule M) sp fuel' none []
            (pushTup vargs []) (reifyFunc fn.body) m with
        | done _ _ _ | outOfFuel | ub | exit _ _ _ => rw [hcallee] at hinterp; cases hinterp
        | ok rets m1 =>
          rw [hcallee] at hinterp
          dsimp only [QbeToRB64.sizeRo, QbeToRB64.reqSlotsTFlatRo] at hhi hreq
          have hreqC : vs.length + max fn.as.length fn.rs.length ≤ info.numSlots.toNat := by
            rw [hdepth]; exact Nat.le_trans (Nat.le_max_left _ _) hreq
          have hca := rb64CodeAtRo_call hcode; dsimp only at hca
          rw [hfnt, hluIdx, ← hdepth] at hca; dsimp only at hca
          rw [rb64_emitArgsTo_length] at hca
          rcases hca with ⟨hpreCode, hcallGet, hkCode⟩
          obtain ⟨kTot, retFrame, hdisj1, hrAll, hretLenF, hretRel, hpresRet⟩ :=
            rb64_reachIn_call_interpRo hc hcall (by omega) h65 hreqC hlen hdisj hmem hrel heva
              hfnMem hfnIdx hpreCode hcallGet hcallee
          let s' : AVM.State :=
            { s with pc := s.pc + fn.as.length + 1, frame := retFrame, mem := roLoadMem ro.mem m1 }
          obtain ⟨hdisj', hsim'⟩ := ih info ls (pushTup rets vs) k m1 m' res
            (ctx.pushDepth fn.rs.length) s' hretc hretLen hwf h32 h65 (by dsimp only [s']; omega)
            (by dsimp only [s']; rw [roCtx_pushDepth_toDepth]; omega)
            (by simp only [RoCtx.pushDepth, pushTup_length, hdepth])
            (by rw [roCtx_pushDepth_toDepth]; exact Nat.le_trans (Nat.le_max_right _ _) hreq)
            hretLenF hdisj1 rfl hretRel
            (rb64LsDepthOk_mono (by rw [pushTup_length]; exact Nat.le_add_right _ _) hls) hlbl
            (fun f hf => envRel_of_agree (hallRel f hf) (by dsimp only [s']; omega)
              (fun j hlt => hpresRet j (Nat.lt_of_lt_of_le hlt (rb64LsDepthOk_mem_le hls f hf))))
            hfnt hct hrt hso hkCode hsup.2 hno hctIn hinterp
          exact ⟨hdisj', rb64SimCont_of_reachIn hrAll rfl hsim'⟩
    | callTable tbl bs idxArg args k =>
      rename_i as
      dsimp only [interpCoreRo] at hinterp
      cases hevi : evalArg vs idxArg with
      | none => rw [hevi] at hinterp; cases hinterp
      | some vidx =>
        cases heva : evalArgs vs args with
        | none => rw [hevi, heva] at hinterp; cases hinterp
        | some vargs =>
          rw [hevi, heva] at hinterp; dsimp only at hinterp
          cases htg : tbl.targets[vidx.toNat]? with
          | none => rw [htg] at hinterp; cases hinterp
          | some f =>
            rw [htg] at hinterp; dsimp only at hinterp
            simp only [tflatFiRoSupported, Bool.and_eq_true, decide_eq_true_eq] at hsup
            dsimp only [tflatCallTablesIn] at hctIn
            have hfAny : (M.fns.map Fn.sig).any (SigEntry.beq (f, as, bs)) = true :=
              List.all_eq_true.mp hsup.1.2 f (List.mem_of_getElem? htg)
            rcases lookupFn_eq_lookupFnIdx M f as bs hfAny with
              ⟨fnIdx, fn, _, hfnIdx, hfnMem, hluIdx, h1, h2, hluFn⟩
            rw [hluFn] at hinterp; dsimp only at hinterp
            have h1' : as = fn.as := h1.symm; have h2' : bs = fn.rs := h2.symm
            subst h1' h2'; dsimp only at hinterp
            cases hcallee : interpCoreRo M ro (RoCodeMap.ofModule M) sp fuel' none []
                (pushTup vargs []) (reifyFunc fn.body) m with
            | done _ _ _ | outOfFuel | ub | exit _ _ _ => rw [hcallee] at hinterp; cases hinterp
            | ok rets m1 =>
              rw [hcallee] at hinterp
              dsimp only [QbeToRB64.sizeRo, QbeToRB64.reqSlotsTFlatRo] at hhi hreq
              have hreqC : vs.length + max (fn.as.length + argImmCost idxArg) fn.rs.length ≤
                  info.numSlots.toNat := by
                rw [hdepth]; exact Nat.le_trans (Nat.le_max_left _ _) hreq
              rcases lookupCallTableIdx_of_mem hctIn.1 with ⟨tblIdx, hluTbl, _, hctGet⟩
              rw [hct] at hctGet
              have hca := rb64CodeAtRo_callTable hcode; dsimp only at hca
              rw [hluTbl, ← hdepth] at hca; dsimp only at hca
              rw [rb64_emitArgsTo_length, rb64_materializeArg_length] at hca
              rcases hca with ⟨hpreArgs, hpreIdx, hcallGet, hkCode⟩
              obtain ⟨kTot, retFrame, hdisj1, hrAll, hretLenF, hretRel, hpresRet⟩ :=
                rb64_reachIn_callTable_interpRo hc hcall (by omega) h65 hreqC hlen hdisj hmem hrel
                  hevi heva hfnMem hfnIdx hluIdx htg hctGet hpreArgs hpreIdx hcallGet hcallee
              let s' : AVM.State :=
                { s with pc := s.pc + fn.as.length + argImmCost idxArg + 1,
                         frame := retFrame, mem := roLoadMem ro.mem m1 }
              obtain ⟨hdisj', hsim'⟩ := ih info ls (pushTup rets vs) k m1 m' res
                (ctx.pushDepth fn.rs.length) s' hretc hretLen hwf h32 h65
                (by dsimp only [s']; omega)
                (by dsimp only [s']; rw [roCtx_pushDepth_toDepth]; omega)
                (by simp only [RoCtx.pushDepth, pushTup_length, hdepth])
                (by rw [roCtx_pushDepth_toDepth]; exact Nat.le_trans (Nat.le_max_right _ _) hreq)
                hretLenF hdisj1 rfl hretRel
                (rb64LsDepthOk_mono (by rw [pushTup_length]; exact Nat.le_add_right _ _) hls) hlbl
                (fun f hf => envRel_of_agree (hallRel f hf) (by dsimp only [s']; omega)
                  (fun j hlt =>
                    hpresRet j (Nat.lt_of_lt_of_le hlt (rb64LsDepthOk_mem_le hls f hf))))
                hfnt hct hrt hso hkCode hsup.2 hno hctIn.2 hinterp
              exact ⟨hdisj', rb64SimCont_of_reachIn hrAll rfl hsim'⟩
    | callInd fnArg bs args k =>
      rename_i as
      dsimp only [interpCoreRo] at hinterp
      cases hevp : evalArg vs fnArg with
      | none => rw [hevp] at hinterp; cases hinterp
      | some pc =>
        cases heva : evalArgs vs args with
        | none => rw [hevp, heva] at hinterp; cases hinterp
        | some vargs =>
          rw [hevp, heva] at hinterp; dsimp only at hinterp
          cases hsym : (RoCodeMap.ofModule M).symOfAddr pc with
          | none => rw [hsym] at hinterp; simp [RoCodeMap.ofModule] at hinterp
          | some f =>
            rw [hsym] at hinterp; dsimp only at hinterp
            rcases roCodeMap_ofModule_symOfAddr h32Fns hsym with ⟨fnIdx, fn, _, hfnIdx, hnm, hpcEq⟩
            have hfnMem : fn ∈ M.fns := List.mem_of_getElem? hfnIdx
            cases hluFn : lookupFn M f as bs with
            | none => rw [hluFn] at hinterp; cases hinterp
            | some calleeBody =>
              rw [hluFn] at hinterp; dsimp only at hinterp
              rw [← hnm] at hluFn
              obtain ⟨h1, h2, hbodyEq⟩ :=
                lookupFn_eq_of_getElem?_ro (compileModuleRo_namesNodup hc) hfnIdx hluFn
              have h1' : as = fn.as := h1.symm; have h2' : bs = fn.rs := h2.symm
              subst h1' h2'; subst hbodyEq; dsimp only at hinterp
              cases hcallee : interpCoreRo M ro (RoCodeMap.ofModule M) sp fuel' none []
                  (pushTup vargs []) (reifyFunc fn.body) m with
              | done _ _ _ | outOfFuel | ub | exit _ _ _ => rw [hcallee] at hinterp; cases hinterp
              | ok rets m1 =>
                rw [hcallee] at hinterp
                simp only [tflatFiRoSupported, Bool.and_eq_true] at hsup
                dsimp only [QbeToRB64.sizeRo, QbeToRB64.reqSlotsTFlatRo] at hhi hreq
                have hreqC : vs.length + max (fn.as.length + argImmCost fnArg) fn.rs.length ≤
                    info.numSlots.toNat := by
                  rw [hdepth]; exact Nat.le_trans (Nat.le_max_left _ _) hreq
                have hca := rb64CodeAtRo_callInd hcode; dsimp only at hca
                rw [← hdepth, rb64_emitArgsTo_length, rb64_materializeArg_length] at hca
                rcases hca with ⟨hpreArgs, hprePtr, hcallGet, hkCode⟩
                obtain ⟨kTot, retFrame, hdisj1, hrAll, hretLenF, hretRel, hpresRet⟩ :=
                  rb64_reachIn_callInd_interpRo hc hcall (by omega) h65 hreqC hlen hdisj hmem hrel
                    hevp heva hfnMem hfnIdx hpcEq hpreArgs hprePtr hcallGet hcallee
                let s' : AVM.State :=
                  { s with pc := s.pc + fn.as.length + argImmCost fnArg + 1,
                           frame := retFrame, mem := roLoadMem ro.mem m1 }
                obtain ⟨hdisj', hsim'⟩ := ih info ls (pushTup rets vs) k m1 m' res
                  (ctx.pushDepth fn.rs.length) s' hretc hretLen hwf h32 h65
                  (by dsimp only [s']; omega)
                  (by dsimp only [s']; rw [roCtx_pushDepth_toDepth]; omega)
                  (by simp only [RoCtx.pushDepth, pushTup_length, hdepth])
                  (by rw [roCtx_pushDepth_toDepth]; exact Nat.le_trans (Nat.le_max_right _ _) hreq)
                  hretLenF hdisj1 rfl hretRel
                  (rb64LsDepthOk_mono (by rw [pushTup_length]; exact Nat.le_add_right _ _) hls) hlbl
                  (fun f hf => envRel_of_agree (hallRel f hf) (by dsimp only [s']; omega)
                    (fun j hlt =>
                      hpresRet j (Nat.lt_of_lt_of_le hlt (rb64LsDepthOk_mem_le hls f hf))))
                  hfnt hct hrt hso hkCode hsup.2 hno hctIn hinterp
                exact ⟨hdisj', rb64SimCont_of_reachIn hrAll rfl hsim'⟩
    | jnz c t e =>
      dsimp only [interpCoreRo] at hinterp
      simp only [tflatFiRoSupported, TFlat.noStackAlloc, Bool.and_eq_true] at hsup hno
      dsimp only [tflatCallTablesIn] at hctIn
      cases c with
      | imm b =>
        cases b with
        | true =>
          exact ih info ls vs t m m' res ctx s hretc hretLen hwf h32 h65 hlo hhi hdepth hreq hlen
            hdisj hmem hrel hls hlbl hallRel hfnt hct hrt hso
            (rb64CodeAtRo_jnz_imm_true hcode) hsup.1 hno.1 hctIn.1 hinterp
        | false =>
          exact ih info ls vs e m m' res ctx s hretc hretLen hwf h32 h65 hlo hhi hdepth hreq hlen
            hdisj hmem hrel hls hlbl hallRel hfnt hct hrt hso
            (rb64CodeAtRo_jnz_imm_false hcode) hsup.2 hno.2 hctIn.2 hinterp
      | var i =>
        cases hcVal : evalArg vs (.var i) with
        | none => rw [hcVal] at hinterp; cases hinterp
        | some b =>
          rw [hcVal] at hinterp
          dsimp only [QbeToRB64.sizeRo, QbeToRB64.reqSlotsTFlatRo] at hhi hreq
          have hreqE :=
            Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hreq)
          have hreqT :=
            Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hreq)
          have hca := rb64CodeAtRo_jnz_var hcode; rw [← hdepth] at hca
          have hposT := rb64_sizeRo_pos ctx.toDepth t
          have hrBr := rb64_bnez_interpRo_step hca.1 hrel (by omega) hcVal (by omega)
          cases b with
          | true =>
            have hrT : RB64.ReachIn R 1 s
                { s with pc := s.pc + 1 + QbeToRB64.sizeRo ctx.toDepth e } := by
              simpa using hrBr
            obtain ⟨hdisj', hsim'⟩ := ih info ls vs t m m' res ctx
              { s with pc := s.pc + 1 + QbeToRB64.sizeRo ctx.toDepth e }
              hretc hretLen hwf h32 h65 (by dsimp only; omega) (by dsimp only; omega)
              hdepth hreqT hlen hdisj hmem hrel hls hlbl hallRel hfnt hct hrt hso
              hca.2.2 hsup.1 hno.1 hctIn.1 hinterp
            exact ⟨hdisj', rb64SimCont_of_reachIn hrT rfl hsim'⟩
          | false =>
            have hrE : RB64.ReachIn R 1 s { s with pc := s.pc + 1 } := by
              simpa using hrBr
            obtain ⟨hdisj', hsim'⟩ := ih info ls vs e m m' res ctx { s with pc := s.pc + 1 }
              hretc hretLen hwf h32 h65 (by dsimp only; omega) (by dsimp only; omega)
              hdepth hreqE hlen hdisj hmem hrel hls hlbl hallRel hfnt hct hrt hso
              hca.2.1 hsup.2 hno.2 hctIn.2 hinterp
            exact ⟨hdisj', rb64SimCont_of_reachIn hrE rfl hsim'⟩
    | jump j args =>
      rename_i ts; dsimp only [interpCoreRo] at hinterp
      cases heva : evalArgs vs args with
      | none => rw [heva] at hinterp; cases hinterp
      | some vargs =>
        rw [heva] at hinterp; dsimp only at hinterp
        cases hlu : lookupLabel ls j with
        | none => rw [hlu] at hinterp; cases hinterp
        | some ent =>
          rcases ent with ⟨ts', b, vs_tgt, ls_tgt⟩; rw [hlu] at hinterp; dsimp only at hinterp
          cases hdec : listTyDecEq ts' ts with
          | isFalse _ => rw [hdec] at hinterp; cases hinterp
          | isTrue hts =>
            rw [hdec] at hinterp; subst hts; dsimp only at hinterp
            obtain ⟨infoLbl, lbls_tgt, frame', _, hrJm, hpc1, hpc2, hreqB, hflen', hrel',
              hls', hlbl_tgt, hall', hcb, hsupB, hnoB, hctB⟩ :=
              rb64_jump_interpRo_prep h32 h65 hdepth hreq hlen hrel hls hlbl hallRel
                hfnt hct hrt hcode heva hlu
            let ctx' : RoCtx :=
              { depth := vs_tgt.length + ts'.length, lbls := lbls_tgt,
                fnTable := M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs),
                ctTable := collectFnsCallTables (M.fns.map fnToTFlatFn),
                roTable := roTable, stackOff := 0 }
            obtain ⟨hdisj', hsim'⟩ := ih info ls_tgt (pushTup vargs vs_tgt) b m m' res ctx'
              { s with pc := infoLbl.pc, frame := frame' } hretc hretLen hwf h32 h65 hpc1 hpc2
              (by dsimp only [ctx']; rw [pushTup_length]) hreqB hflen' hdisj hmem hrel' hls'
              hlbl_tgt hall' rfl rfl rfl rfl hcb hsupB hnoB hctB hinterp
            exact ⟨hdisj', rb64SimCont_of_reachIn hrJm rfl hsim'⟩
    | ret vs' =>
      dsimp only [interpCoreRo] at hinterp
      cases hev : evalArgs vs vs' with
      | none => rw [hev] at hinterp; cases hinterp
      | some rets =>
        rw [hev] at hinterp; injection hinterp with hr hm; subst hr; subst hm
        exact rb64_ret_interpRo_case hwf h65 hretc hretLen hlo hhi hdepth hreq hlen hdisj hmem
          hrel hcode hev
    | exit _ args =>
      dsimp only [interpCoreRo] at hinterp
      cases h : evalArgs vs args <;> rw [h] at hinterp <;> cases hinterp
    | hlt => dsimp only [interpCoreRo] at hinterp; cases hinterp
    | group bodies k =>
      rename_i sig; dsimp only [interpCoreRo] at hinterp
      simp only [tflatFiRoSupported, TFlat.noStackAlloc, Bool.and_eq_true] at hsup hno
      dsimp only [tflatCallTablesIn, QbeToRB64.sizeRo, QbeToRB64.reqSlotsTFlatRo] at hctIn hhi hreq
      let ctx' := rb64GroupInnerCtxRo s.pc ctx bodies k
      have hto := rb64GroupInnerCtxRo_toDepth s.pc ctx bodies k
      have hca := rb64CodeAtRo_group hcode
      have hlbl' : RB64LblRelInterpRo R (M.fns.map Fn.sig) (M.fns.map Fn.name)
          (M.rodata.map RodataDef.name) info
          (M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)) roTable
          (collectFnsCallTables (M.fns.map fnToTFlatFn))
          (GroupFrame.ofTBlocks bodies vs :: ls) ctx'.lbls := by
        rw [← hfnt, ← hct, ← hrt]
        exact rb64LblRelInterpRo_group (by rw [hfnt, hct, hrt]; exact hlbl) hso hcode hlo hhi
          hdepth hdepLe (Nat.le_trans (Nat.le_max_right _ _) hreq) hsup.1 hno.1 hctIn.1
      exact ih info (GroupFrame.ofTBlocks bodies vs :: ls) vs k m m' res ctx' s
        hretc hretLen hwf h32 h65 hlo (by dsimp only [RoCtx.toDepth] at hhi; rw [hto]; omega) hdepth
        (by rw [hto]; exact Nat.le_trans (Nat.le_max_left _ _) hreq)
        hlen hdisj hmem hrel ⟨Nat.le_refl _, hls⟩ hlbl'
        (fun f hf => (List.mem_cons.mp hf).elim (fun e => e ▸ hrel) (hallRel f))
        hfnt hct hrt hso hca.1 hsup.2 hno.2 hctIn.2 hinterp

private theorem rb64_callRoOk_all (M : Module) (ro : RoState) (roTable : List RoEntry)
    (roSize : Nat) (roBase spInit : UInt64) (R : RB64.Prog) (sp : Nat)
    (hc : QbeToRB64.compileModuleRo M roBase spInit = .ok R)
    [hno : ModuleNoStackAlloc M]
    (hbuild : buildRoTable M.rodata = .ok (roTable, roSize))
    (hRoAgree : RoLayoutAgree M ro roTable roBase) :
    ∀ fuelBound, RB64CallRoOk M ro R sp fuelBound
  | 0 => fun ffuel hle _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hinterp => by
    have h0 : ffuel = 0 := by omega
    subst h0; simp [interpCoreRo] at hinterp
  | k + 1 => fun ffuel hle fn idx calleeInfo vargs rets m m' s
      hfnMem hfnIdx hrfns hdisj hpc hframe hretc hmem hinterp => by
    have hih := rb64_callRoOk_all M ro roTable roSize roBase spInit R sp hc hbuild hRoAgree k
    rcases compileModuleRo_fn_info hc hfnMem with
      ⟨roTable', _, idx', info', hro', hfnIdx', hrfns', _, _, _, _, hsup, hclenEq, _, h32,
        harEq, hrcEq, harLe, h65, hreqSlots, hcodeAt⟩
    have hidxEq : idx = idx' := nodup_getElem?_inj (compileModuleRo_namesNodup hc)
      (by rw [List.getElem?_map, hfnIdx]; rfl)
      (by rw [List.getElem?_map, hfnIdx']; rfl)
    subst idx'
    have hinfoEq : calleeInfo = info' := Option.some.inj (hrfns.symm.trans hrfns')
    subst info'
    have hrtEq : roTable' = roTable := by
      have h1 := hro'.symm.trans hbuild
      injection h1 with hp; exact congrArg Prod.fst hp
    subst roTable'
    have hwfR : R.wf = true := (compileModuleRo_wf hc).1
    have hwfr := rb64_wfRange_of_prog_wf_interp hwfR hrfns
    have hflen : s.frame.length = calleeInfo.numSlots.toNat := by
      simp [hframe, AVM.initFrame, encTup_length]; omega
    have hrel : EnvRel (pushTup vargs []) s.frame := by
      rw [hframe]; exact envRel_initFrame vargs (by omega) (by omega)
    have hnoFn : (reifyFunc fn.body).noStackAlloc = true :=
      ModuleNoStackAlloc.fn_noStackAlloc hfnMem
    let ctx0 : RoCtx :=
      { depth := fn.as.length, lbls := [],
        fnTable := M.fns.mapIdx fun idx g => (g.name, idx, g.as, g.rs),
        ctTable := collectFnsCallTables (M.fns.map fnToTFlatFn),
        roTable := roTable, stackOff := 0 }
    exact rb64_interpCoreRo_simCont M ro roTable roBase spInit R sp hc hRoAgree k hih ffuel hle
      calleeInfo [] (pushTup vargs []) (reifyFunc fn.body) m m' rets ctx0 s
      hretc hrcEq hwfr h32 h65 (by omega)
      (by
        rw [hpc]; simp only [ctx0, RoCtx.toDepth, List.map_nil]
        rw [← hclenEq]; exact Nat.le_refl _)
      (by simp only [ctx0, pushTup_length, List.length_nil, Nat.zero_add]) hreqSlots hflen
      hdisj hmem hrel trivial trivial (fun _ hf => by cases hf) rfl rfl rfl rfl
      (by rw [hpc]; exact hcodeAt) hsup hnoFn (collectFnsCallTables_in hfnMem) hinterp

/-- **Direct Operational Refinement (`FlatInterpRo.interpFuncRoFull` → `RB64.run`, `<= std3`):**
For any `ModuleNoStackAlloc` module compiled via `QbeToRB64.compileModuleRo M roBase spInit = .ok R`
(including arbitrary recursion and mutual indirect recursion via `.fnAddr` + `.callInd` + `.roAddr`
+ `.data.rel.ro`), every terminating `interpFuncRoFull` run refines directly to `RB64.run`
preserving `.rodata` disjointness (`m'.inter ro.mem = ∅`). -/
theorem compileModuleRo_interpRo_sound {M : Module} {roBase spInit : UInt64} {R : RB64.Prog}
    (hc : QbeToRB64.compileModuleRo M roBase spInit = .ok R)
    [hno : ModuleNoStackAlloc M]
    {ro : RoState} {roTable : List RoEntry} {roSize : Nat}
    (hbuild : buildRoTable M.rodata = .ok (roTable, roSize))
    (hRoAgree : RoLayoutAgree M ro roTable roBase)
    {fn : Fn} {fuel : Nat} {args : Tup Val fn.as} {m m' : Mem 64} {res : Tup Val fn.rs}
    {sp : Nat} (hfn : fn ∈ M.fns) (hdisj : m.inter ro.mem = ∅)
    (hinterp : interpFuncRoFull M ro (RoCodeMap.ofModule M) fuel fn.body args m sp = .ok res m') :
    m'.inter ro.mem = ∅ ∧
    ∃ steps, RB64.run R steps (RB64.init R fn.name (encTup args) (roLoadMem ro.mem m)) =
      .done (encTup res) (roLoadMem ro.mem m') := by
  have hcore : interpCoreRo M ro (RoCodeMap.ofModule M) sp fuel none [] (pushTup args [])
      (reifyFunc fn.body) m = .ok res m' := by
    dsimp only [interpFuncRoFull, interpFlatRoFull] at hinterp
    cases hc0 : interpCoreRo M ro (RoCodeMap.ofModule M) sp fuel none [] (pushTup args [])
        (reifyFunc fn.body) m with
    | ok r m1 =>
      rw [hc0] at hinterp; dsimp only [CoreResult.toInterpResult] at hinterp
      cases hinterp; rfl
    | done _ _ _ | outOfFuel | ub | exit _ _ _ =>
      rw [hc0] at hinterp; dsimp only [CoreResult.toInterpResult] at hinterp; cases hinterp
  rcases compileModuleRo_fn_info hc hfn with ⟨_, _, idx, info, _, hfnIdx, hrfns, _, hfind, _⟩
  let s0 := RB64.init R fn.name (encTup args) (roLoadMem ro.mem m)
  have hs0 : s0 =
      { pc := info.entry.toNat
        frame := AVM.initFrame info.numSlots.toNat (encTup args)
        retCount := info.retCount.toNat
        mem := roLoadMem ro.mem m
        stk := [] } := by
    dsimp only [s0, RB64.init]; rw [hfind]; dsimp only; rw [hrfns]
  obtain ⟨hdisj', hsim⟩ := rb64_callRoOk_all M ro roTable roSize roBase spInit R sp hc hbuild
    hRoAgree fuel fuel (Nat.le_refl _) fn idx info args res m m' s0 hfn hfnIdx hrfns hdisj
    (by rw [hs0]) (by rw [hs0]) (by rw [hs0]) (by rw [hs0]) hcore
  have hstk0 : s0.stk = [] := by rw [hs0]
  exact ⟨hdisj', rb64SimCont_done_of_nil hstk0 hsim⟩

end LeanQbe.T.FastInterp.RB64
