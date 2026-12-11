module

public import LeanQbe.T.FastInterp.Compile
public import LeanQbe.T.FastInterp.Descr
public import LeanQbe.T.FastInterp.CodeLemmas
public import LeanQbe.T.FastInterp.EnvRelLemmas
public import LeanQbe.T.FastInterp.RelLemmas
public import LeanQbe.T.FastInterp.CompileSound
public import LeanQbe.T.FlatInterp

/-!
# Function-Call Closure and Top-Level `compile_sound` (`LeanQbe.T.FastInterp.CompileSoundCall`)

Discharges `CallOk M P fuelBound` for all fuel bounds by strong induction on `fuelBound`,
and establishes the top-level module compilation soundness theorem `compile_sound`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.FastInterp

open LeanQbe.T

private theorem wfRange_of_prog_wf {P : Prog} (hwf : Prog.wf P = true)
    {idx : Nat} {info : FnInfo} (hget : P.fns[idx]? = some info) :
    wfRange P.code P.fns info info.entry.toNat info.codeLen.toNat = true := by
  dsimp only [Prog.wf] at hwf
  simp only [Bool.and_eq_true, Array.all_eq_true] at hwf
  have hlt : idx < P.fns.size :=
    Nat.lt_of_not_ge (fun hge => by rw [Array.getElem?_eq_none hge] at hget; cases hget)
  have hall := hwf.2 idx hlt
  have hinf : P.fns[idx] = info := by
    rw [Array.getElem?_eq_getElem hlt] at hget
    exact Option.some.inj hget
  rw [hinf] at hall
  exact hall.2

private theorem callOk_all (M : Module) (P : Prog) (hc : compile M = .ok P) :
    ∀ fuelBound, CallOk M P fuelBound
  | 0 => fun ffuel hfb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hinterp => by
    have h0 : ffuel = 0 := by omega
    subst h0
    simp [interpFlat] at hinterp
  | fb + 1 => by
    have ihCall := callOk_all M P hc fb
    intro ffuel hfb fn idx calleeInfo vargs rets m m' s
      hfnMem hfnIdx hpfns hpc hframe hrc hmem hinterp
    rcases compile_fn_info hc hfnMem with
      ⟨idx', info', hfnIdx', hpfns', _, _, _, _, _, _, _, hsupFn,
        hcodeLenEq, _, h32, harEq, hrcEq, harLe, h65, hcode⟩
    have hnd := compile_namesNodup hc
    have hidxEq : idx = idx' := nodup_getElem?_inj hnd
      (by rw [List.getElem?_map, hfnIdx]; rfl)
      (by rw [List.getElem?_map, hfnIdx']; rfl)
    subst hidxEq
    rw [hpfns] at hpfns'
    injection hpfns' with hinfoEq
    subst hinfoEq
    have hwfr := wfRange_of_prog_wf (compile_wf hc) hpfns
    let ctx : Ctx :=
      { depth := fn.as.length
        lbls := []
        fnTable := M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)
        ctTable := collectFnsCallTables (M.fns.map fnToTFlatFn) }
    have hhi : s.pc + size ctx.toDepth (reifyFunc fn.body) ≤
        calleeInfo.entry.toNat + calleeInfo.codeLen.toNat := by
      rw [hpc, hcodeLenEq]
      exact Nat.le_refl _
    have hlenF : s.frame.length = calleeInfo.numSlots.toNat := by
      rw [hframe, initFrame_length]
    have hrel : EnvRel (pushTup vargs []) s.frame := by
      rw [hframe]
      exact envRel_initFrame vargs (by omega) h65
    exact interpFlat_simCont M P hc fb ihCall ffuel hfb
      calleeInfo [] (pushTup vargs []) (reifyFunc fn.body) m m' rets ctx s
      hrc hrcEq hwfr h32 h65 (by omega) hhi
      (by simp only [ctx, pushTup_length, List.length_nil, Nat.zero_add])
      (by simp only [pushTup_length, List.length_nil, Nat.zero_add]; omega)
      hlenF hmem hrel trivial trivial (fun _ hm => by cases hm) rfl rfl
      (by rw [hpc]; exact hcode) hsupFn (collectFnsCallTables_in hfnMem) hinterp

/-- Soundness of FastInterp compilation (`compile M = .ok P`) relative to the pure-Lean
`FlatInterp.interpFn` evaluator. -/
theorem compile_sound {M : Module} {P : Prog} (hc : compile M = .ok P)
    {fn : Fn} (hfn : fn ∈ M.fns) {fuel : Nat} {args : Tup Val fn.as}
    {m m' : Mem 64} {res : Tup Val fn.rs}
    (hinterp : interpFn M fuel fn args m = .ok res m') :
    ∃ n, AVM.run P n (AVM.init P fn.name (encTup args) m) = .done (encTup res) m' := by
  rcases compile_fn_info hc hfn with
    ⟨idx, info, hfnIdx, hpfns, _, hfind, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  let s0 := AVM.init P fn.name (encTup args) m
  have hs0 : s0 =
      { pc := info.entry.toNat
        frame := AVM.initFrame info.numSlots.toNat (encTup args)
        retCount := info.retCount.toNat
        mem := m
        stk := [] } := by
    dsimp only [s0, AVM.init]
    rw [hfind]
    dsimp only
    rw [hpfns]
  have hsim := callOk_all M P hc fuel fuel (Nat.le_refl _) fn idx info args res m m' s0
    hfn hfnIdx hpfns (by rw [hs0]) (by rw [hs0]) (by rw [hs0]) (by rw [hs0]) hinterp
  have hstk0 : s0.stk = [] := by rw [hs0]
  exact simCont_done_of_nil hstk0 hsim

mutual
theorem tflat_noStackAlloc_of_fiSupported {sigs : List SigEntry} {rs : List Ty} :
    (tf : TFlat rs) → tflatFiSupported sigs tf = true → tf.noStackAlloc = true
  | .let_ _ k, h | .load _ _ k, h | .store _ _ k, h | .call _ _ _ k _, h
  | .callTable _ _ _ _ k, h => by
    simp only [tflatFiSupported, Bool.and_eq_true] at h
    exact tflat_noStackAlloc_of_fiSupported k h.2
  | .stackalloc _ _ _ _ _, h => by cases h
  | .jnz _ t e, h => by
    simp only [tflatFiSupported, TFlat.noStackAlloc, Bool.and_eq_true] at h ⊢
    exact ⟨tflat_noStackAlloc_of_fiSupported t h.1, tflat_noStackAlloc_of_fiSupported e h.2⟩
  | .jump _ _, _ | .ret _, _ | .exit _ _, _ | .hlt, _ => rfl
  | .group bodies k, h => by
    simp only [tflatFiSupported, TFlat.noStackAlloc, Bool.and_eq_true] at h ⊢
    exact ⟨tblocks_noStackAlloc_of_fiSupported bodies h.1,
      tflat_noStackAlloc_of_fiSupported k h.2⟩

theorem tblocks_noStackAlloc_of_fiSupported {sigs : List SigEntry} {rs : List Ty} :
    {sig : List (List Ty)} → (bs : TBlocks rs sig) →
    tblocksFiSupported sigs bs = true → bs.noStackAlloc = true
  | _, .nil, _ => rfl
  | _, .cons b bs, h => by
    simp only [tblocksFiSupported, TBlocks.noStackAlloc, Bool.and_eq_true] at h ⊢
    exact ⟨tflat_noStackAlloc_of_fiSupported b h.1,
      tblocks_noStackAlloc_of_fiSupported bs h.2⟩
end

/-- Every successfully compiled FastInterp module contains no `.stackalloc` nodes. -/
theorem compile_noStackAlloc {M : Module} {P : Prog} (hc : compile M = .ok P) :
    ModuleNoStackAlloc M := by
  refine ⟨List.all_eq_true.mpr fun fn hfn => ?_⟩
  rcases compile_fn_info hc hfn with
    ⟨_, _, _, _, _, _, _, _, _, _, _, hsupFn, _, _, _, _, _, _, _, _⟩
  exact tflat_noStackAlloc_of_fiSupported (reifyFunc fn.body) hsupFn

end LeanQbe.T.FastInterp
