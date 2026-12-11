/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.Statements
public import LeanQbe.T.FastInterp.RB64.WfLemmas
public import LeanQbe.T.FastInterp.RB64.CompileLemmasRel
import LeanQbe.T.FastInterp.RB64.CompileLemmasCode
import LeanQbe.T.FastInterp.RB64.SemLemmas
import LeanQbe.T.FastInterp.AVMFrameLemmas
import LeanQbe.T.FastInterp.CompileSoundCommon
import LeanQbe.T.FastInterp.EnvRelLemmas
import LeanQbe.T.FastInterp.WordDescrLemmas

/-!
# Verified QBE → RB64 Module Soundness & Parallel Compilation Equivalence (`CompileLemmas`)

Re-exports `compileModule_wf : CompileModuleWf` and `reqSlots_lt_of_compile` (from `WfLemmas`),
and `compileEmitLoad_sound`, `compileEmitStore_sound`, `compileEmitRet_sound` (from
`CompileLemmasRel`), and proves:
* `compileModule_sound_of_bundle : CompileModuleSoundOfBundle` (parametric over `EmitSoundBundle`);
* `compileModule_sound_of : CompileModuleSoundOf` (parametric over `EmitOpSound`);
* `compileModulePar_eq : CompileModuleParEq` (`compileModulePar = compileModule`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.FastInterp.QbeToRB64

/-! ## 1. Callee Soundness & Helpers -/

private def RB64CallOk (M : Module) (R : RB64.Prog) (fuelBound : Nat) : Prop :=
  ∀ (ffuel : Nat), ffuel ≤ fuelBound →
    ∀ (fn : Fn) (idx : Nat) (calleeInfo : RB64.FnInfo)
      (vargs : Tup Val fn.as) (rets : Tup Val fn.rs)
      (m m' : Mem 64) (s : AVM.State),
      fn ∈ M.fns →
      M.fns[idx]? = some fn →
      R.fns[idx]? = some calleeInfo →
      s.pc = calleeInfo.entry.toNat →
      s.frame = AVM.initFrame calleeInfo.numSlots.toNat (encTup vargs) →
      s.retCount = calleeInfo.retCount.toNat →
      s.mem = m →
      interpFlat M ffuel [] (pushTup vargs []) (reifyFunc fn.body) m = .ok rets m' →
      RB64SimCont R s rets m'

private theorem rb64_wfRange_of_prog_wf {R : RB64.Prog} (hwf : R.wf = true)
    {idx : Nat} {info : RB64.FnInfo} (hget : R.fns[idx]? = some info) :
    RB64.wfRange R.code R.fns info info.entry.toNat info.codeLen.toNat = true := by
  dsimp only [RB64.Prog.wf] at hwf
  simp only [Bool.and_eq_true, Array.all_eq_true] at hwf
  have hlt : idx < R.fns.size :=
    Nat.lt_of_not_ge (fun hge => by rw [Array.getElem?_eq_none hge] at hget; cases hget)
  have hall := hwf.2 idx hlt
  have hinf : R.fns[idx] = info := by
    rw [Array.getElem?_eq_getElem hlt] at hget
    exact Option.some.inj hget
  rw [hinf] at hall
  exact hall.2

private theorem rb64_prog_wf_fns_size {R : RB64.Prog} (hwf : R.wf = true) :
    R.fns.size < 2 ^ 32 := by
  dsimp only [RB64.Prog.wf] at hwf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
  exact hwf.1.1.2

private theorem rb64_reachIn_call {M : Module} {R : RB64.Prog}
    (hc : QbeToRB64.compileModule M = .ok R) {fuelBound fuel' : Nat}
    (hcall : RB64CallOk M R fuelBound) (hfb : fuel' ≤ fuelBound)
    {info : RB64.FnInfo} {vs : List ((t : Ty) × Val t)}
    {fn : Fn} {idx : Nat} {vargs : Tup Val fn.as} {rets : Tup Val fn.rs}
    {m m1 : Mem 64} {s : AVM.State} {args : Tup (Arg K) fn.as}
    (h65 : info.numSlots.toNat < 65536)
    (hreq : vs.length + max fn.as.length fn.rs.length ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (hmem : s.mem = m) (hrel : EnvRel vs s.frame)
    (heva : evalArgs vs args = some vargs)
    (hfnMem : fn ∈ M.fns) (hfnIdx : M.fns[idx]? = some fn)
    (hpreCode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitArgsTo vs.length vs.length args))
    (hcallGet : R.code[s.pc + fn.as.length]? =
      some (.bcall (UInt32.ofNat idx) (UInt16.ofNat vs.length) (UInt16.ofNat vs.length)))
    (hcallee : interpFlat M fuel' [] (pushTup vargs []) (reifyFunc fn.body) m = .ok rets m1) :
    ∃ (kTot : Nat) (retFrame : List UInt64),
      RB64.ReachIn R kTot s
        { s with pc := s.pc + fn.as.length + 1, frame := retFrame, mem := m1 } ∧
      retFrame.length = info.numSlots.toNat ∧
      vs.length + fn.rs.length ≤ info.numSlots.toNat ∧
      EnvRel (pushTup rets vs) retFrame ∧
      (∀ j, j < vs.length → retFrame[j]? = s.frame[j]?) := by
  rcases compileModule_fn_info hc hfnMem with
    ⟨idx', calleeInfo, hfnIdx', hrfns', _, _, _, _, _, _, harEq, hrcEq, _, _, _, _⟩
  have hidxEq : idx = idx' := nodup_getElem?_inj (compileModule_namesNodup hc)
    (by rw [List.getElem?_map, hfnIdx]; rfl)
    (by rw [List.getElem?_map, hfnIdx']; rfl)
  subst hidxEq
  have hidx32 : idx < 2 ^ 32 := by
    have hsz := rb64_prog_wf_fns_size (compileModule_wf hc).1
    have hlt : idx < R.fns.size := Nat.lt_of_not_ge
      (fun hge => by rw [Array.getElem?_eq_none hge] at hrfns'; cases hrfns')
    omega
  have hu32 : (UInt32.ofNat idx).toNat = idx := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hidx32]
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
    simpa only [encTup_length] using readSlice_writeSlice s.frame vs.length (encTup vargs) hbd
  let saved : AVM.SavedFrame := ⟨sPre.pc + 1, preFrame, s.retCount, UInt16.ofNat vs.length⟩
  let sCallee : AVM.State :=
    { pc := calleeInfo.entry.toNat
      frame := AVM.initFrame calleeInfo.numSlots.toNat (encTup vargs)
      retCount := calleeInfo.retCount.toNat
      mem := s.mem
      stk := saved :: s.stk }
  have hstepCall : RB64.step R sPre = .next sCallee := by
    have hst := RB64.step_of_codeAt_bcall (s := sPre) hcallGet (by rw [hu32]; exact hrfns')
    dsimp only [sPre] at hst
    rw [hreadArgs] at hst
    exact hst
  have hsimCallee := hcall fuel' hfb fn idx calleeInfo vargs rets m m1 sCallee
    hfnMem hfnIdx hrfns' rfl rfl rfl hmem hcallee
  dsimp only [RB64SimCont] at hsimCallee
  rcases hsimCallee with ⟨kCall, hrCallRet⟩
  let retFrame := AVM.writeSlice preFrame (UInt16.ofNat vs.length).toNat (encTup rets)
  have hretEq : { s with pc := s.pc + fn.as.length + 1, frame := retFrame, mem := m1 } =
      { pc := saved.pc
        frame := AVM.writeSlice saved.frame saved.retBase.toNat (encTup rets)
        retCount := saved.retCount
        mem := m1
        stk := s.stk } := rfl
  rw [← hretEq] at hrCallRet
  have hpreRel : EnvRel vs preFrame := envRel_writeSlice_ge hrel (Nat.le_refl _) (encTup vargs)
  have hretRel : EnvRel (pushTup rets vs) retFrame := by
    dsimp only [retFrame]
    rw [u16_toNat_ofNat_lt (by omega)]
    exact envRel_pushTup_writeSlice rets hpreRel (by rw [hpreLenF]; omega) (by omega)
  have hretLenF : retFrame.length = info.numSlots.toNat := by
    dsimp only [retFrame]; rw [writeSlice_length, hpreLenF]
  have hpresRet : ∀ j, j < vs.length → retFrame[j]? = s.frame[j]? := by
    intro j hj
    dsimp only [retFrame, preFrame]
    rw [u16_toNat_ofNat_lt (by omega),
      writeSlice_getElem?_lt _ vs.length (encTup rets) hj,
      writeSlice_getElem?_lt _ vs.length (encTup vargs) hj]
  exact ⟨_, retFrame,
    RB64.reachIn_trans hpreReach (RB64.reachIn_trans (RB64.reachIn_step hstepCall) hrCallRet),
    hretLenF, by omega, hretRel, hpresRet⟩

private theorem rb64_encVal_i32_toNat (v : Val i32) : (encVal v).toNat = v.toNat := by
  dsimp only [encVal]
  have h64 : v.toNat < 2 ^ 64 := Nat.lt_trans v.isLt (by decide)
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h64]

private theorem rb64_readSlice_agree {f1 f2 : List UInt64} {base count : Nat}
    (h : ∀ k, k < base + count → f1[k]? = f2[k]?) :
    AVM.readSlice f1 base count = AVM.readSlice f2 base count := by
  induction count generalizing base with
  | zero => rfl
  | succ c ih =>
    dsimp only [AVM.readSlice]
    have h0 : f1[base]? = f2[base]? := h base (by omega)
    have hgd : f1.getD base 0 = f2.getD base 0 := by
      simp only [List.getD_eq_getElem?_getD, h0]
    rw [hgd, ih (fun k hk => h k (by omega))]

private theorem rb64_reachIn_callTable {M : Module} {R : RB64.Prog}
    (hc : QbeToRB64.compileModule M = .ok R) {fuelBound fuel' : Nat}
    (hcall : RB64CallOk M R fuelBound) (hfb : fuel' ≤ fuelBound)
    {info : RB64.FnInfo} {vs : List ((t : Ty) × Val t)}
    {tbl : CallTable} {f : Sym} {fn : Fn} {fnIdx tblIdx : Nat} {vidx : Val i32}
    {vargs : Tup Val fn.as} {rets : Tup Val fn.rs}
    {m m1 : Mem 64} {s : AVM.State} {idxArg : Arg K i32} {args : Tup (Arg K) fn.as}
    (h65 : info.numSlots.toNat < 65536)
    (hreq : vs.length + max (fn.as.length + argImmCost idxArg) fn.rs.length ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (hmem : s.mem = m) (hrel : EnvRel vs s.frame)
    (hevi : evalArg vs idxArg = some vidx)
    (heva : evalArgs vs args = some vargs)
    (hfnMem : fn ∈ M.fns) (hfnIdx : M.fns[fnIdx]? = some fn)
    (hluIdx : lookupFnIdx (M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs))
      f fn.as fn.rs = some fnIdx)
    (htg : tbl.targets[vidx.toNat]? = some f)
    (hctGet : (collectFnsCallTables (M.fns.map fnToTFlatFn))[tblIdx]? = some (tbl, fn.as, fn.rs))
    (hpreArgsCode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitArgsTo vs.length vs.length args))
    (hpreIdxCode : RB64.CodeSliceAt R.code (s.pc + fn.as.length)
      (QbeToRB64.materializeArg vs.length (vs.length + fn.as.length) idxArg).1)
    (hcallGet : R.code[s.pc + fn.as.length + argImmCost idxArg]? =
      some (.bcallt (UInt32.ofNat tblIdx)
        (QbeToRB64.materializeArg vs.length (vs.length + fn.as.length) idxArg).2.1
        (UInt16.ofNat vs.length) (UInt16.ofNat vs.length)
        (UInt16.ofNat fn.as.length) (UInt16.ofNat fn.rs.length)))
    (hcallee : interpFlat M fuel' [] (pushTup vargs []) (reifyFunc fn.body) m = .ok rets m1) :
    ∃ (kTot : Nat) (retFrame : List UInt64),
      RB64.ReachIn R kTot s
        { s with pc := s.pc + fn.as.length + argImmCost idxArg + 1, frame := retFrame, mem := m1 } ∧
      retFrame.length = info.numSlots.toNat ∧
      vs.length + fn.rs.length ≤ info.numSlots.toNat ∧
      EnvRel (pushTup rets vs) retFrame ∧
      (∀ j, j < vs.length → retFrame[j]? = s.frame[j]?) := by
  rcases compileModule_fn_info hc hfnMem with
    ⟨idx', calleeInfo, hfnIdx', hrfns', _, _, _, _, _, _, harEq, hrcEq, _, _, _, _⟩
  have hidxEq : fnIdx = idx' := nodup_getElem?_inj (compileModule_namesNodup hc)
    (by rw [List.getElem?_map, hfnIdx]; rfl)
    (by rw [List.getElem?_map, hfnIdx']; rfl)
  subst hidxEq
  rcases compileModule_callTables_eq hc with ⟨hRcts, hRcts32⟩
  have htblLt : tblIdx < (collectFnsCallTables (M.fns.map fnToTFlatFn)).length :=
    Nat.lt_of_not_ge (fun hge => by rw [List.getElem?_eq_none hge] at hctGet; cases hctGet)
  have htbl32 : tblIdx < 2 ^ 32 := by
    have hsz : R.callTables.size = (collectFnsCallTables (M.fns.map fnToTFlatFn)).length := by
      rw [hRcts]; simp [resolveCallTables]
    omega
  have huTbl : (UInt32.ofNat tblIdx).toNat = tblIdx := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt htbl32]
  have hfn32 : fnIdx < 2 ^ 32 := by
    have hsz := rb64_prog_wf_fns_size (compileModule_wf hc).1
    have hlt : fnIdx < R.fns.size := Nat.lt_of_not_ge
      (fun hge => by rw [Array.getElem?_eq_none hge] at hrfns'; cases hrfns')
    omega
  have huFn : (UInt32.ofNat fnIdx).toNat = fnIdx := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hfn32]
  have hpreReach := rb64_reachIn_emitArgsTo (R := R) h65 vs.length args vargs s
    hpreArgsCode hrel heva (Nat.le_refl _) (by omega) hlen
  let preFrame := AVM.writeSlice s.frame vs.length (encTup vargs)
  let sPre : AVM.State := { s with pc := s.pc + fn.as.length, frame := preFrame }
  have hpreLenF : preFrame.length = info.numSlots.toNat := by
    dsimp only [preFrame]; rw [writeSlice_length, hlen]
  have hpreRel : EnvRel vs preFrame := envRel_writeSlice_ge hrel (Nat.le_refl _) (encTup vargs)
  rcases rb64_reachIn_materializeArg (R := R) (s := sPre) (scratch := vs.length + fn.as.length)
      hpreIdxCode hpreRel hevi (Nat.le_add_right _ _) (by omega) h65 hpreLenF with
    ⟨midFrame, hrIdx, hmidLen, hmidRel, hmidPres, hmidIdxVal, _⟩
  let preIdxLen := (QbeToRB64.materializeArg vs.length (vs.length + fn.as.length) idxArg).1.length
  let sMid : AVM.State := { sPre with pc := sPre.pc + preIdxLen, frame := midFrame }
  have hpreIdxLen : preIdxLen = argImmCost idxArg :=
    rb64_materializeArg_length vs.length (vs.length + fn.as.length) idxArg
  have hmidPc : sMid.pc = s.pc + fn.as.length + argImmCost idxArg := by
    dsimp only [sMid, sPre]; rw [hpreIdxLen]
  have hreadArgs : AVM.readSlice midFrame (UInt16.ofNat vs.length).toNat
      calleeInfo.arity.toNat = encTup vargs := by
    rw [u16_toNat_ofNat_lt (by omega), harEq]
    rw [rb64_readSlice_agree hmidPres]
    have hbd : vs.length + (encTup vargs).length ≤ s.frame.length := by
      rw [encTup_length, hlen]; omega
    simpa only [encTup_length] using readSlice_writeSlice s.frame vs.length (encTup vargs) hbd
  rcases resolveCallTables_getElem? hctGet htg hluIdx with ⟨tblArr, hgetArr, hgetEntry⟩
  rw [← hRcts] at hgetArr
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
      rw [hmidIdxVal, rb64_encVal_i32_toNat]
    have hst := RB64.step_of_codeAt_bcallt (s := sMid) hcallMid
      (by rw [hidxNat]; exact vidx.isLt)
      (by rw [huTbl]; exact hgetArr)
      (by rw [hidxNat]; exact hgetEntry)
      (by rw [huFn]; exact hrfns')
      harU16 hrcU16
    dsimp only [sMid, sPre] at hst
    rw [hreadArgs] at hst
    exact hst
  have hsimCallee := hcall fuel' hfb fn fnIdx calleeInfo vargs rets m m1 sCallee
    hfnMem hfnIdx hrfns' rfl rfl rfl hmem hcallee
  dsimp only [RB64SimCont] at hsimCallee
  rcases hsimCallee with ⟨kCall, hrCallRet⟩
  let retFrame := AVM.writeSlice midFrame (UInt16.ofNat vs.length).toNat (encTup rets)
  let sRet1 : AVM.State :=
    { s with pc := s.pc + fn.as.length + argImmCost idxArg + 1, frame := retFrame, mem := m1 }
  have hretEq : sRet1 =
      { pc := saved.pc
        frame := AVM.writeSlice saved.frame saved.retBase.toNat (encTup rets)
        retCount := saved.retCount
        mem := m1
        stk := s.stk } := by
    dsimp only [sRet1, saved, retFrame]; rw [hmidPc]
  rw [← hretEq] at hrCallRet
  have hretRel : EnvRel (pushTup rets vs) retFrame := by
    dsimp only [retFrame]
    rw [u16_toNat_ofNat_lt (by omega)]
    exact envRel_pushTup_writeSlice rets hmidRel (by rw [hmidLen]; omega) (by omega)
  have hretLenF : retFrame.length = info.numSlots.toNat := by
    dsimp only [retFrame]; rw [writeSlice_length, hmidLen]
  have hpresRet : ∀ j, j < vs.length → retFrame[j]? = s.frame[j]? := by
    intro j hj
    dsimp only [retFrame]
    rw [u16_toNat_ofNat_lt (by omega),
      writeSlice_getElem?_lt _ vs.length (encTup rets) hj,
      hmidPres j (by omega)]
    exact writeSlice_getElem?_lt _ vs.length (encTup vargs) hj
  exact ⟨_, retFrame,
    RB64.reachIn_trans hpreReach
      (RB64.reachIn_trans hrIdx (RB64.reachIn_trans (RB64.reachIn_step hstepCall) hrCallRet)),
    hretLenF, by omega, hretRel, hpresRet⟩

/-! ## 2. Generalized `interpFlat` → `RB64SimCont` Simulation -/

private theorem rb64_interpFlat_simCont_of (hBundle : EmitSoundBundle)
    (M : Module) (R : RB64.Prog) (hc : QbeToRB64.compileModule M = .ok R)
    (fuelBound : Nat) (hcall : RB64CallOk M R fuelBound) :
    ∀ (fuel : Nat), fuel ≤ fuelBound + 1 →
    ∀ (info : RB64.FnInfo) {rs : List Ty}
      (ls : List (GroupFrame rs)) (vs : List ((t : Ty) × Val t))
      (tf : TFlat rs) (m m' : Mem 64) (res : Tup Val rs)
      (ctx : Ctx) (s : AVM.State),
      s.retCount = info.retCount.toNat →
      info.retCount.toNat = rs.length →
      RB64.wfRange R.code R.fns info info.entry.toNat info.codeLen.toNat = true →
      info.entry.toNat + info.codeLen.toNat < 2 ^ 32 →
      info.numSlots.toNat < 65536 →
      info.entry.toNat ≤ s.pc →
      s.pc + QbeToRB64.size ctx.toDepth tf ≤ info.entry.toNat + info.codeLen.toNat →
      vs.length = ctx.depth →
      QbeToRB64.reqSlotsTFlat ctx.toDepth tf ≤ info.numSlots.toNat →
      s.frame.length = info.numSlots.toNat →
      s.mem = m →
      EnvRel vs s.frame →
      RB64LsDepthOk vs.length ls →
      RB64LblRel R (M.fns.map Fn.sig) info
        (M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs))
        (collectFnsCallTables (M.fns.map fnToTFlatFn)) ls ctx.lbls →
      (∀ f ∈ ls, EnvRel f.vs s.frame) →
      ctx.fnTable = (M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)) →
      ctx.ctTable = collectFnsCallTables (M.fns.map fnToTFlatFn) →
      RB64CodeAt R s.pc ctx tf →
      tflatFiSupported (M.fns.map Fn.sig) tf = true →
      tflatCallTablesIn ctx.ctTable tf →
      interpFlat M fuel ls vs tf m = .ok res m' →
      RB64SimCont R s res m'
  | 0 => fun _ _ {_} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hinterp => by
    simp [interpFlat] at hinterp
  | fuel' + 1 => fun hfb info {rs} ls vs tf m m' res ctx s
      hretc hretLen hwf h32 h65 hlo hhi hdepth hreq hlen hmem hrel hls hlbl hallRel hfnt hct
      hcode hsup hctIn hinterp => by
    have ih := rb64_interpFlat_simCont_of hBundle M R hc fuelBound hcall fuel' (by omega)
    have hdepLe : vs.length ≤ info.numSlots.toNat := by
      have hge := reqSlotsTFlat_ge_depth ctx.toDepth tf
      change ctx.depth ≤ _ at hge; omega
    cases tf with
    | roAddr _ _ => simp [tflatFiSupported] at hsup
    | stackalloc _ _ _ _ _ => simp [tflatFiSupported] at hsup
    | let_ op k =>
      rename_i ts
      dsimp only [interpFlat] at hinterp
      cases hev : evalOp vs op with
      | none => rw [hev] at hinterp; cases hinterp
      | some r =>
        rw [hev] at hinterp; dsimp only at hinterp
        simp only [tflatFiSupported, Bool.and_eq_true] at hsup
        have hca := rb64CodeAt_let hcode; rw [← hdepth] at hca
        have hlenOp := rb64_emitOp_length vs.length op
        have hszLet : QbeToRB64.size ctx.toDepth (.let_ op k) =
            QbeToRB64.sizeOp op + QbeToRB64.size (ctx.toDepth.pushDepth ts.length) k := rfl
        have hreq' : max (QbeToRB64.opReqSlots vs.length op)
            (QbeToRB64.reqSlotsTFlat (ctx.toDepth.pushDepth ts.length) k) ≤
            info.numSlots.toNat := by
          change max (QbeToRB64.opReqSlots ctx.depth op)
            (QbeToRB64.reqSlotsTFlat (ctx.toDepth.pushDepth ts.length) k) ≤ _ at hreq
          rwa [← hdepth] at hreq
        have hop := hBundle.1 hwf h65 s vs op r hsup.1 hca.1 hlo
          (by have := rb64_size_pos (ctx.toDepth.pushDepth ts.length) k; omega)
          hrel (by omega) hlen hev
        rcases hop with ⟨frame', hr, hflen', _, hrel', hpres⟩
        let s' : AVM.State :=
          { s with pc := s.pc + (QbeToRB64.emitOp vs.length op).length
                   frame := frame' }
        have hsim' := ih info ls (pushTup r vs) k m m' res (ctx.pushDepth ts.length) s'
          hretc hretLen hwf h32 h65 (by dsimp only [s']; omega)
          (by dsimp only [s']; rw [hlenOp, ctx_pushDepth_toDepth]; omega)
          (by simp only [Ctx.pushDepth, pushTup_length, hdepth])
          (by rw [ctx_pushDepth_toDepth]; omega) hflen' hmem hrel'
          (rb64LsDepthOk_mono (by rw [pushTup_length]; exact Nat.le_add_right _ _) hls) hlbl
          (fun f hf => envRel_of_agree (hallRel f hf) (by dsimp only [s']; omega)
            (fun idx hlt => hpres idx (Nat.lt_of_lt_of_le hlt (rb64LsDepthOk_mem_le hls f hf))))
          hfnt hct hca.2 hsup.2 hctIn hinterp
        exact rb64SimCont_of_reachIn hr rfl hsim'
    | load t a k =>
      dsimp only [interpFlat] at hinterp
      cases heva : evalArg vs a with
      | none => rw [heva] at hinterp; cases hinterp
      | some aVal =>
        rw [heva] at hinterp; dsimp only at hinterp
        cases hld : loadVal m t aVal with
        | none => rw [hld] at hinterp; cases hinterp
        | some v =>
          rw [hld] at hinterp
          simp only [tflatFiSupported, Bool.and_eq_true] at hsup
          have hca := rb64CodeAt_load hcode; rw [← hdepth] at hca
          have hlenLd := rb64_emitLoad_length vs.length t a
          have hszLd : QbeToRB64.size ctx.toDepth (.load t a k) =
              QbeToRB64.sizeLoad t a + QbeToRB64.size (ctx.toDepth.pushDepth 1) k := rfl
          have hreq' : max (vs.length + 1)
              (QbeToRB64.reqSlotsTFlat (ctx.toDepth.pushDepth 1) k) ≤ info.numSlots.toNat := by
            change max (ctx.depth + 1)
              (QbeToRB64.reqSlotsTFlat (ctx.toDepth.pushDepth 1) k) ≤ _ at hreq
            rwa [← hdepth] at hreq
          have hload := hBundle.2.1 hwf h65 s vs t a aVal v hsup.1 hca.1 hlo
            (by have := rb64_size_pos (ctx.toDepth.pushDepth 1) k; omega)
            hrel (by omega) hlen heva (by rw [hmem]; exact hld)
          rcases hload with ⟨frame', hr, hflen', hrel', hpres⟩
          let s' : AVM.State :=
            { s with pc := s.pc + (QbeToRB64.emitLoad vs.length t a).length, frame := frame' }
          have hsim' := ih info ls (⟨t, v⟩ :: vs) k m m' res (ctx.pushDepth 1) s'
            hretc hretLen hwf h32 h65 (by dsimp only [s']; omega)
            (by dsimp only [s']; rw [hlenLd, ctx_pushDepth_toDepth]; omega)
            (by simp only [Ctx.pushDepth, List.length_cons, hdepth])
            (by rw [ctx_pushDepth_toDepth]; omega) hflen' hmem hrel'
            (rb64LsDepthOk_mono (by simp only [List.length_cons]; omega) hls) hlbl
            (fun f hf => envRel_of_agree (hallRel f hf) (by dsimp only [s']; omega)
              (fun idx hlt => hpres idx (Nat.lt_of_lt_of_le hlt (rb64LsDepthOk_mem_le hls f hf))))
            hfnt hct hca.2 hsup.2 hctIn hinterp
          exact rb64SimCont_of_reachIn hr rfl hsim'
    | store v a k =>
      rename_i t
      dsimp only [interpFlat] at hinterp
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
            simp only [tflatFiSupported, Bool.and_eq_true] at hsup
            have hca := rb64CodeAt_store hcode; rw [← hdepth] at hca
            have hlenSt := rb64_emitStore_length vs.length v a
            have hszSt : QbeToRB64.size ctx.toDepth (.store v a k) =
                QbeToRB64.sizeStore v a + QbeToRB64.size ctx.toDepth k := rfl
            have hreq' : max (vs.length + 2) (QbeToRB64.reqSlotsTFlat ctx.toDepth k) ≤
                info.numSlots.toNat := by
              change max (ctx.depth + 2) (QbeToRB64.reqSlotsTFlat ctx.toDepth k) ≤ _ at hreq
              rwa [← hdepth] at hreq
            have hok : storeOk s.mem _ aVal = true :=
              propext ⟨fun _ => rfl, fun _ => ⟨li, by rw [hmem]; exact hli⟩⟩
            have hst := hBundle.2.2.1 hwf h65 s vs v a vVal aVal hsup.1 hca.1 hlo
              (by have := rb64_size_pos ctx.toDepth k; omega)
              hrel (by omega) hlen hevv heva hok
            rcases hst with ⟨frame', hr, hflen', hrel', hpres⟩
            let s' : AVM.State :=
              { s with pc := s.pc + (QbeToRB64.emitStore vs.length v a).length
                       frame := frame', mem := storeMem s.mem _ aVal vVal }
            have hsim' := ih info ls vs k (storeMem m _ aVal vVal) m' res ctx s'
              hretc hretLen hwf h32 h65 (by dsimp only [s']; omega)
              (by dsimp only [s']; rw [hlenSt]; omega)
              hdepth (by omega) hflen' (by dsimp only [s']; rw [hmem]) hrel' hls hlbl
              (fun f hf => envRel_of_agree (hallRel f hf) (by dsimp only [s']; omega)
                (fun idx hlt => hpres idx (Nat.lt_of_lt_of_le hlt (rb64LsDepthOk_mem_le hls f hf))))
              hfnt hct hca.2 hsup.2 hctIn hinterp
            exact rb64SimCont_of_reachIn hr rfl hsim'
    | call f bs args k hint =>
      rename_i as
      dsimp only [interpFlat] at hinterp
      cases heva : evalArgs vs args with
      | none => rw [heva] at hinterp; cases hinterp
      | some vargs =>
        rw [heva] at hinterp; dsimp only at hinterp
        simp only [tflatFiSupported, Bool.and_eq_true] at hsup
        rcases lookupFn_eq_lookupFnIdx M f as bs hsup.1 with
          ⟨idx, fn, _, hfnIdx, hfnMem, hluIdx, h1, h2, hluFn⟩
        rw [hluFn] at hinterp; dsimp only at hinterp
        have h1' : as = fn.as := h1.symm; have h2' : bs = fn.rs := h2.symm
        subst h1' h2'; dsimp only at hinterp
        cases hcallee : interpFlat M fuel' [] (pushTup vargs []) (reifyFunc fn.body) m with
        | outOfFuel | ub | exit _ _ _ => rw [hcallee] at hinterp; cases hinterp
        | ok rets m1 =>
          rw [hcallee] at hinterp
          rcases rb64CodeAt_call hcode with ⟨hpreCode, hcallGet, hkCode⟩
          rw [← hdepth] at hpreCode hcallGet hkCode
          rw [hfnt, hluIdx, rb64_emitArgsTo_length] at hcallGet
          rw [rb64_emitArgsTo_length] at hkCode
          have hreq' : max (vs.length + max fn.as.length fn.rs.length)
              (QbeToRB64.reqSlotsTFlat (ctx.toDepth.pushDepth fn.rs.length) k) ≤
              info.numSlots.toNat := by
            change max (ctx.depth + max fn.as.length fn.rs.length)
              (QbeToRB64.reqSlotsTFlat (ctx.toDepth.pushDepth fn.rs.length) k) ≤ _ at hreq
            rwa [← hdepth] at hreq
          have hszCall : QbeToRB64.size ctx.toDepth (.call f fn.rs (hint := hint) args k) =
              fn.as.length + 1 + QbeToRB64.size (ctx.toDepth.pushDepth fn.rs.length) k := rfl
          rcases rb64_reachIn_call hc hcall (by omega) h65 (by omega) hlen hmem hrel heva
              hfnMem hfnIdx hpreCode hcallGet hcallee with
            ⟨kTot, retFrame, hrTot, hretLenF, _, hretRel, hpresRet⟩
          let sRet : AVM.State :=
            { s with pc := s.pc + fn.as.length + 1, frame := retFrame, mem := m1 }
          have hsimK := ih info ls (pushTup rets vs) k m1 m' res (ctx.pushDepth fn.rs.length) sRet
            hretc hretLen hwf h32 h65 (by dsimp only [sRet]; omega)
            (by dsimp only [sRet]; rw [ctx_pushDepth_toDepth]; omega)
            (by simp only [Ctx.pushDepth, pushTup_length, hdepth])
            (by rw [ctx_pushDepth_toDepth]; omega) hretLenF rfl hretRel
            (rb64LsDepthOk_mono (by rw [pushTup_length]; exact Nat.le_add_right _ _) hls) hlbl
            (fun f' hf' => envRel_of_agree (hallRel f' hf')
              (by dsimp only [sRet]; omega)
              (fun j hj => hpresRet j (Nat.lt_of_lt_of_le hj (rb64LsDepthOk_mem_le hls f' hf'))))
            hfnt hct hkCode hsup.2 hctIn hinterp
          exact rb64SimCont_of_reachIn hrTot rfl hsimK
    | callTable tbl bs idxArg args k =>
      rename_i as
      dsimp only [interpFlat] at hinterp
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
            simp only [tflatFiSupported, Bool.and_eq_true, decide_eq_true_eq] at hsup
            have hfAny : (M.fns.map Fn.sig).any (SigEntry.beq (f, as, bs)) = true :=
              List.all_eq_true.mp hsup.1.2 f (List.mem_of_getElem? htg)
            rcases lookupFn_eq_lookupFnIdx M f as bs hfAny with
              ⟨fnIdx, fn, _, hfnIdx, hfnMem, hluIdx, h1, h2, hluFn⟩
            rw [hluFn] at hinterp; dsimp only at hinterp
            have h1' : as = fn.as := h1.symm; have h2' : bs = fn.rs := h2.symm
            subst h1' h2'; dsimp only at hinterp
            cases hcallee : interpFlat M fuel' [] (pushTup vargs []) (reifyFunc fn.body) m with
            | outOfFuel | ub | exit _ _ _ => rw [hcallee] at hinterp; cases hinterp
            | ok rets m1 =>
              rw [hcallee] at hinterp
              rcases lookupCallTableIdx_of_mem hctIn.1 with ⟨tblIdx, hluTbl, _, hctGet⟩
              rcases rb64CodeAt_callTable hcode with
                ⟨hpreArgsCode, hpreIdxCode, hcallGet, hkCode⟩
              rw [← hdepth] at hpreArgsCode hpreIdxCode hcallGet hkCode
              rw [rb64_emitArgsTo_length] at hpreIdxCode
              have hcallGet' :
                  R.code[s.pc + fn.as.length + argImmCost idxArg]? =
                    some (.bcallt (UInt32.ofNat tblIdx)
                      (QbeToRB64.materializeArg vs.length (vs.length + fn.as.length) idxArg).2.1
                      (UInt16.ofNat vs.length) (UInt16.ofNat vs.length)
                      (UInt16.ofNat fn.as.length) (UInt16.ofNat fn.rs.length)) := by
                rw [hluTbl] at hcallGet
                change R.code[s.pc + (QbeToRB64.emitArgsTo vs.length vs.length args).length +
                    (QbeToRB64.materializeArg vs.length
                      (vs.length + fn.as.length) idxArg).1.length]? =
                  some (.bcallt (UInt32.ofNat tblIdx)
                    (QbeToRB64.materializeArg vs.length (vs.length + fn.as.length) idxArg).2.1
                    (UInt16.ofNat vs.length) (UInt16.ofNat vs.length)
                    (UInt16.ofNat fn.as.length) (UInt16.ofNat fn.rs.length)) at hcallGet
                rw [rb64_emitArgsTo_length, rb64_materializeArg_length] at hcallGet
                exact hcallGet
              have hkCode' :
                  RB64CodeAt R (s.pc + fn.as.length + argImmCost idxArg + 1)
                    (ctx.pushDepth fn.rs.length) k := by
                change RB64CodeAt R
                  (s.pc + (QbeToRB64.emitArgsTo vs.length vs.length args).length +
                    (QbeToRB64.materializeArg vs.length
                      (vs.length + fn.as.length) idxArg).1.length + 1)
                  (ctx.pushDepth fn.rs.length) k at hkCode
                rw [rb64_emitArgsTo_length, rb64_materializeArg_length] at hkCode
                exact hkCode
              have hreq' : max (vs.length + max (fn.as.length + argImmCost idxArg) fn.rs.length)
                  (QbeToRB64.reqSlotsTFlat (ctx.toDepth.pushDepth fn.rs.length) k) ≤
                  info.numSlots.toNat := by
                change max (ctx.depth + max (fn.as.length + argImmCost idxArg) fn.rs.length)
                  (QbeToRB64.reqSlotsTFlat (ctx.toDepth.pushDepth fn.rs.length) k) ≤ _ at hreq
                rwa [← hdepth] at hreq
              have hszCall : QbeToRB64.size ctx.toDepth (.callTable tbl fn.rs idxArg args k) =
                  fn.as.length + argImmCost idxArg + 1 +
                    QbeToRB64.size (ctx.toDepth.pushDepth fn.rs.length) k := rfl
              rcases rb64_reachIn_callTable hc hcall (by omega) h65 (by omega) hlen hmem hrel
                  hevi heva hfnMem hfnIdx hluIdx htg (hct ▸ hctGet)
                  hpreArgsCode hpreIdxCode hcallGet' hcallee with
                ⟨kTot, retFrame, hrTot, hretLenF, _, hretRel, hpresRet⟩
              let sRet : AVM.State :=
                { s with pc := s.pc + fn.as.length + argImmCost idxArg + 1,
                         frame := retFrame, mem := m1 }
              have hsimK := ih info ls (pushTup rets vs) k m1 m' res (ctx.pushDepth fn.rs.length)
                sRet hretc hretLen hwf h32 h65 (by dsimp only [sRet]; omega)
                (by dsimp only [sRet]; rw [ctx_pushDepth_toDepth]; omega)
                (by simp only [Ctx.pushDepth, pushTup_length, hdepth])
                (by rw [ctx_pushDepth_toDepth]; omega) hretLenF rfl hretRel
                (rb64LsDepthOk_mono (by rw [pushTup_length]; exact Nat.le_add_right _ _) hls) hlbl
                (fun f' hf' => envRel_of_agree (hallRel f' hf')
                  (by dsimp only [sRet]; omega)
                  (fun j hj => hpresRet j
                    (Nat.lt_of_lt_of_le hj (rb64LsDepthOk_mem_le hls f' hf'))))
                hfnt hct hkCode' hsup.2 hctIn.2 hinterp
              exact rb64SimCont_of_reachIn hrTot rfl hsimK
    | jnz c t e =>
      simp only [tflatFiSupported, Bool.and_eq_true] at hsup
      dsimp only [tflatCallTablesIn] at hctIn
      cases c with
      | imm b =>
        cases b with
        | true =>
          dsimp only [interpFlat, evalArg] at hinterp
          exact ih info ls vs t m m' res ctx s hretc hretLen hwf h32 h65 hlo hhi hdepth
            hreq hlen hmem hrel hls hlbl hallRel hfnt hct (rb64CodeAt_jnz_imm_true hcode)
            hsup.1 hctIn.1 hinterp
        | false =>
          dsimp only [interpFlat, evalArg] at hinterp
          exact ih info ls vs e m m' res ctx s hretc hretLen hwf h32 h65 hlo hhi hdepth
            hreq hlen hmem hrel hls hlbl hallRel hfnt hct (rb64CodeAt_jnz_imm_false hcode)
            hsup.2 hctIn.2 hinterp
      | var i =>
        dsimp only [interpFlat] at hinterp
        cases hev : evalArg vs (.var i) with
        | none => rw [hev] at hinterp; cases hinterp
        | some b =>
          rw [hev] at hinterp
          rcases rb64CodeAt_jnz_var hcode with ⟨hjnz, heCode, htCode⟩
          rw [← hdepth] at hjnz
          have hfg := envRel_lookupV hrel (by omega) hev
          have hszJnz : QbeToRB64.size ctx.toDepth (.jnz (.var i) t e) =
              1 + QbeToRB64.size ctx.toDepth e + QbeToRB64.size ctx.toDepth t := rfl
          have hreq' : max ctx.depth
              (max (QbeToRB64.reqSlotsTFlat ctx.toDepth e)
                (QbeToRB64.reqSlotsTFlat ctx.toDepth t)) ≤ info.numSlots.toNat := hreq
          cases b with
          | true =>
            have hlt32 : s.pc + 1 + QbeToRB64.size ctx.toDepth e < 2 ^ 32 := by omega
            have hstep := RB64.step_of_codeAt_bnez (s := s) hjnz
            rw [hfg, encVal_bne_zero_iff_bool true] at hstep
            simp only [↓reduceIte, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt32] at hstep
            let s' : AVM.State := { s with pc := s.pc + 1 + QbeToRB64.size ctx.toDepth e }
            have hsim' := ih info ls vs t m m' res ctx s' hretc hretLen hwf h32 h65
              (by dsimp only [s']; omega) (by dsimp only [s']; omega) hdepth (by omega) hlen hmem
              hrel hls hlbl hallRel hfnt hct htCode hsup.1 hctIn.1 hinterp
            exact rb64SimCont_of_reachIn (RB64.reachIn_step hstep) rfl hsim'
          | false =>
            have hstep := RB64.step_of_codeAt_bnez (s := s) hjnz
            rw [hfg, encVal_bne_zero_iff_bool false] at hstep
            simp only [Bool.false_eq_true, ↓reduceIte] at hstep
            let s' : AVM.State := { s with pc := s.pc + 1 }
            have hsim' := ih info ls vs e m m' res ctx s' hretc hretLen hwf h32 h65
              (by dsimp only [s']; omega) (by dsimp only [s']; omega) hdepth (by omega) hlen hmem
              hrel hls hlbl hallRel hfnt hct heCode hsup.2 hctIn.2 hinterp
            exact rb64SimCont_of_reachIn (RB64.reachIn_step hstep) rfl hsim'
    | jump j args =>
      rename_i ts
      dsimp only [interpFlat] at hinterp
      cases heva : evalArgs vs args with
      | none => rw [heva] at hinterp; cases hinterp
      | some vargs =>
        rw [heva] at hinterp
        cases hlu : lookupLabel ls j with
        | none => rw [hlu] at hinterp; cases hinterp
        | some ent =>
          rcases ent with ⟨ts', b, vs_tgt, ls_tgt⟩
          rw [hlu] at hinterp; dsimp only at hinterp
          cases hdec : listTyDecEq ts' _ with
          | isFalse => rw [hdec] at hinterp; cases hinterp
          | isTrue hts =>
            rw [hdec] at hinterp; dsimp only at hinterp; cases hts; dsimp only at hinterp
            rcases rb64LsDepthOk_lookupLabel hls hlu with
              ⟨hlsTgt, ⟨fTgt, hfTgtMem, hfv⟩, hsubLs⟩
            have hrelTgt : EnvRel vs_tgt s.frame := by rw [← hfv]; exact hallRel fTgt hfTgtMem
            rcases rb64LblRel_lookupLabel (hfnt ▸ hct ▸ hlbl) hlu with
              ⟨infoLbl, lbls_tgt, hgetLbl, hsd, _, _, hloLbl, hhiLbl, hreqLbl,
                hcodeLbl, hsupLbl, hctLbl, hlblTgt⟩
            dsimp only [RB64CodeAt, QbeToRB64.emit] at hcode
            rw [← hdepth, hgetLbl] at hcode; dsimp only at hcode
            dsimp only [QbeToRB64.reqSlotsTFlat, Ctx.toDepth] at hreq
            rw [listNatGet?_map_savedDepth, hgetLbl] at hreq
            dsimp only [Option.map] at hreq
            rw [← hdepth] at hreq
            rw [hsd] at hcode hreq
            have hsdLe : vs_tgt.length ≤ vs.length := by
              rw [← hfv]; exact rb64LsDepthOk_mem_le hls fTgt hfTgtMem
            have hbPos := rb64_size_pos
              { depth := vs_tgt.length + ts.length, lbls := lbls_tgt.map (·.savedDepth) } b
            rcases rb64_reachIn_emitJumpMoves h65 h32 s vs vs_tgt infoLbl.pc
                args vargs hcode (by omega) hrel hrelTgt hsdLe hreq hlen heva with
              ⟨frame', hr, hflen', _, hrel', hpres⟩
            let s' : AVM.State := { s with pc := infoLbl.pc, frame := frame' }
            let ctxTgt : Ctx :=
              { depth := vs_tgt.length + ts.length
                lbls := lbls_tgt
                fnTable := M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)
                ctTable := collectFnsCallTables (M.fns.map fnToTFlatFn) }
            have hsim' := ih info ls_tgt (pushTup vargs vs_tgt) b m m' res ctxTgt s'
              hretc hretLen hwf h32 h65 hloLbl hhiLbl
              (by simp only [ctxTgt, pushTup_length]) hreqLbl hflen' hmem hrel'
              (rb64LsDepthOk_mono (by rw [pushTup_length]; exact Nat.le_add_right _ _) hlsTgt)
              (by dsimp only [ctxTgt]; rw [← hfnt, ← hct]; exact hlblTgt)
              (fun f' hf' => envRel_of_agree (hallRel f' (hsubLs f' hf'))
                (by dsimp only [s']; omega)
                (fun idx hlt => hpres idx
                  (Nat.lt_of_lt_of_le hlt (rb64LsDepthOk_mem_le hlsTgt f' hf'))))
              rfl rfl (by dsimp only [s', ctxTgt]; rw [← hfnt, ← hct]; exact hcodeLbl)
              hsupLbl (by dsimp only [ctxTgt]; rw [← hct]; exact hctLbl) hinterp
            exact rb64SimCont_of_reachIn hr rfl hsim'
    | ret vs' =>
      dsimp only [interpFlat] at hinterp
      cases heva : evalArgs vs vs' with
      | none => rw [heva] at hinterp; cases hinterp
      | some rets =>
        rw [heva] at hinterp
        simp only [InterpResult.ok.injEq] at hinterp
        rcases hinterp with ⟨rfl, rfl⟩
        dsimp only [RB64CodeAt, QbeToRB64.emit] at hcode
        rw [← hdepth] at hcode
        dsimp only [QbeToRB64.size] at hhi
        rw [← rb64_emitRet_length vs.length vs'] at hhi
        dsimp only [QbeToRB64.reqSlotsTFlat, Ctx.toDepth] at hreq
        rw [← hdepth] at hreq
        rw [← hmem]
        have hret := hBundle.2.2.2 hwf h65 s vs vs' rets hcode hlo hhi hrel hreq
          hlen (hretc.trans hretLen) heva
        dsimp only [RB64SimCont]
        cases hstk : s.stk with
        | nil => exact ⟨_, hret.1 hstk⟩
        | cons saved rest => exact ⟨_, hret.2 saved rest hstk⟩
    | exit _ vs' =>
      dsimp only [interpFlat] at hinterp
      cases heva : evalArgs vs vs' with
      | none => rw [heva] at hinterp; cases hinterp
      | some _ => rw [heva] at hinterp; cases hinterp
    | hlt => simp [interpFlat] at hinterp
    | group bodies k =>
      dsimp only [interpFlat] at hinterp
      simp only [tflatFiSupported, Bool.and_eq_true] at hsup
      dsimp only [tflatCallTablesIn] at hctIn
      have hca := rb64CodeAt_group hcode
      let ctx' := rb64GroupInnerCtx s.pc ctx bodies k
      have hto := rb64GroupInnerCtx_toDepth s.pc ctx bodies k
      have hszGrp : QbeToRB64.size ctx.toDepth (.group bodies k) =
          QbeToRB64.size ctx'.toDepth k + QbeToRB64.sizeBlocks ctx'.toDepth bodies := by
        dsimp only [QbeToRB64.size]; rw [hto]; rfl
      have hreqGrp : max (QbeToRB64.reqSlotsTFlat ctx'.toDepth k)
          (QbeToRB64.reqSlotsTBlocks ctx'.toDepth bodies) ≤ info.numSlots.toNat := by
        dsimp only [QbeToRB64.reqSlotsTFlat, Ctx.toDepth] at hreq; rwa [← hto] at hreq
      have hlbl' := rb64LblRel_group (hfnt ▸ hct ▸ hlbl) hcode hlo hhi hdepth hdepLe
        (by rw [← hto]; exact Nat.le_trans (Nat.le_max_right _ _) hreqGrp) hsup.1 hctIn.1
      rw [hfnt, hct] at hlbl'
      have hallRel' : ∀ f ∈ GroupFrame.ofTBlocks bodies vs :: ls, EnvRel f.vs s.frame := by
        intro f hf; simp only [List.mem_cons] at hf
        rcases hf with rfl | hf
        · exact hrel
        · exact hallRel f hf
      exact ih info (GroupFrame.ofTBlocks bodies vs :: ls) vs k m m' res ctx' s
        hretc hretLen hwf h32 h65 hlo (by omega) hdepth (by omega) hlen hmem hrel
        ⟨Nat.le_refl _, hls⟩ hlbl' hallRel' hfnt hct hca.1 hsup.2 hctIn.2 hinterp

/-! ## 3. Function-Call Closure & Top-Level Module Soundness Headlines -/

private theorem rb64_callOk_all (hBundle : EmitSoundBundle)
    (M : Module) (R : RB64.Prog) (hc : QbeToRB64.compileModule M = .ok R) :
    ∀ fuelBound, RB64CallOk M R fuelBound
  | 0 => fun ffuel hfb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hinterp => by
    have h0 : ffuel = 0 := by omega
    subst h0; simp [interpFlat] at hinterp
  | fb + 1 => by
    have ihCall := rb64_callOk_all hBundle M R hc fb
    intro ffuel hfb fn idx calleeInfo vargs rets m m' s
      hfnMem hfnIdx hrfns hpc hframe hrc hmem hinterp
    rcases compileModule_fn_info hc hfnMem with
      ⟨idx', info', hfnIdx', hrfns', _, _, hsupFn, hcodeLenEq, _, h32,
        harEq, hrcEq, harLe, h65, hreqFn, hcode⟩
    have hidxEq : idx = idx' := nodup_getElem?_inj (compileModule_namesNodup hc)
      (by rw [List.getElem?_map, hfnIdx]; rfl)
      (by rw [List.getElem?_map, hfnIdx']; rfl)
    subst hidxEq
    rw [hrfns] at hrfns'; injection hrfns' with hinfoEq; subst hinfoEq
    have hwfr := rb64_wfRange_of_prog_wf (compileModule_wf hc).1 hrfns
    let ctx : Ctx :=
      { depth := fn.as.length, lbls := []
        fnTable := M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)
        ctTable := collectFnsCallTables (M.fns.map fnToTFlatFn) }
    have hhi : s.pc + QbeToRB64.size ctx.toDepth (reifyFunc fn.body) ≤
        calleeInfo.entry.toNat + calleeInfo.codeLen.toNat := by
      rw [hpc, hcodeLenEq]; exact Nat.le_refl _
    have hlenF : s.frame.length = calleeInfo.numSlots.toNat := by
      rw [hframe, initFrame_length]
    have hrel : EnvRel (pushTup vargs []) s.frame := by
      rw [hframe]; exact envRel_initFrame vargs (by omega) h65
    exact rb64_interpFlat_simCont_of hBundle M R hc fb ihCall ffuel hfb
      calleeInfo [] (pushTup vargs []) (reifyFunc fn.body) m m' rets ctx s
      hrc hrcEq hwfr h32 h65 (by omega) hhi
      (by simp only [ctx, pushTup_length, List.length_nil, Nat.zero_add])
      hreqFn hlenF hmem hrel trivial trivial (fun _ hm => by cases hm) rfl rfl
      (by rw [hpc]; exact hcode) hsupFn (collectFnsCallTables_in hfnMem) hinterp

/-- Parameterized QBE → RB64 module compilation soundness given `EmitSoundBundle`. -/
theorem compileModule_sound_of_bundle : CompileModuleSoundOfBundle := by
  intro hBundle M R hc g fuel args m m' res hg hinterp
  rcases compileModule_fn_info hc hg with
    ⟨idx, info, hfnIdx, hrfns, _, hfind, _, _, _, _, _, _, _, _, _, _⟩
  let s0 := RB64.init R g.name (encTup args) m
  have hs0 : s0 =
      { pc := info.entry.toNat
        frame := AVM.initFrame info.numSlots.toNat (encTup args)
        retCount := info.retCount.toNat
        mem := m
        stk := [] } := by
    dsimp only [s0, RB64.init]
    rw [hfind]; dsimp only; rw [hrfns]
  have hsim := rb64_callOk_all hBundle M R hc fuel fuel (Nat.le_refl _) g idx info args res m m' s0
    hg hfnIdx hrfns (by rw [hs0]) (by rw [hs0]) (by rw [hs0]) (by rw [hs0]) hinterp
  have hstk0 : s0.stk = [] := by rw [hs0]
  exact rb64SimCont_done_of_nil hstk0 hsim

/-- Parameterized QBE → RB64 module compilation soundness given only `EmitOpSound`
(discharging `emitLoad`, `emitStore`, and `emitRet` via `CompileLemmasRel`). -/
theorem compileModule_sound_of : CompileModuleSoundOf :=
  fun hop => compileModule_sound_of_bundle
    ⟨hop, compileEmitLoad_sound, compileEmitStore_sound, compileEmitRet_sound⟩

/-! ## 4. Parallel Compilation Equivalence (`CompileModuleParEq`) -/

private theorem rb64_checkPass1Seq_err (sigs : List SigEntry) :
    ∀ (fns : List Fn) (cur : Nat) (e : CompileError),
      QbeToRB64.checkPass1Seq (fns.map (QbeToRB64.checkAndSizeFn sigs)) cur = .error e →
      reifyCheckFns sigs fns = .error e := by
  intro fns
  induction fns with
  | nil => intro cur e h; simp [QbeToRB64.checkPass1Seq] at h
  | cons fn rest ih =>
    intro cur e h
    dsimp only [reifyCheckFns]
    simp only [List.map_cons, QbeToRB64.checkAndSizeFn] at h
    cases hchk : reifyCheckFnErr sigs fn with
    | error e' =>
      simp only [hchk, QbeToRB64.checkPass1Seq] at h ⊢
      exact congrArg Except.error (Except.error.inj h)
    | ok ff =>
      simp only [hchk, QbeToRB64.checkPass1Seq] at h ⊢
      cases h1 : QbeToRB64.checkPass1Seq (rest.map (QbeToRB64.checkAndSizeFn sigs))
          (cur + QbeToRB64.size { depth := ff.as.length, lbls := [] } ff.body) with
      | error e'' =>
        simp only [h1] at h
        rw [ih _ _ h1]
        exact congrArg Except.error (Except.error.inj h)
      | ok _ => simp only [h1] at h; contradiction

private theorem rb64_checkPass1Seq_ok (sigs : List SigEntry) :
    ∀ (fns : List Fn) (cur : Nat) (flatFns : List TFlatFn)
      (fnEntries : List (TFlatFn × Nat)) (tot : Nat),
      QbeToRB64.checkPass1Seq (fns.map (QbeToRB64.checkAndSizeFn sigs)) cur =
        .ok (flatFns, fnEntries, tot) →
      reifyCheckFns sigs fns = .ok flatFns ∧
        ∀ fnTable ctTable callTables codeAcc infoAcc nameAcc, codeAcc.size = cur →
          QbeToRB64.foldPass2Seq callTables
              (fnEntries.map fun p => QbeToRB64.compileTFlatStep fnTable p.2 p.1 ctTable)
              codeAcc infoAcc nameAcc =
            QbeToRB64.compileTFlatFnsLoop fnTable ctTable callTables flatFns
              codeAcc infoAcc nameAcc := by
  intro fns
  induction fns with
  | nil =>
    intro cur flatFns fnEntries tot h
    simp only [List.map_nil, QbeToRB64.checkPass1Seq] at h
    obtain ⟨rfl, rfl, rfl⟩ := Except.ok.inj h
    refine ⟨rfl, fun _ _ _ _ _ _ _ => ?_⟩
    simp only [List.map_nil, QbeToRB64.foldPass2Seq, QbeToRB64.compileTFlatFnsLoop]
  | cons fn rest ih =>
    intro cur flatFns fnEntries tot h
    dsimp only [reifyCheckFns]
    simp only [List.map_cons, QbeToRB64.checkAndSizeFn] at h
    cases hchk : reifyCheckFnErr sigs fn with
    | error _ => simp only [hchk, QbeToRB64.checkPass1Seq] at h; contradiction
    | ok ff =>
      simp only [hchk, QbeToRB64.checkPass1Seq] at h
      cases h1 : QbeToRB64.checkPass1Seq (rest.map (QbeToRB64.checkAndSizeFn sigs))
          (cur + QbeToRB64.size { depth := ff.as.length, lbls := [] } ff.body) with
      | error _ => simp only [h1] at h; contradiction
      | ok p1 =>
        rcases p1 with ⟨flatRest, restEntries, tot1⟩
        simp only [h1] at h
        obtain ⟨rfl, rfl, rfl⟩ := Except.ok.inj h
        obtain ⟨hReifyRest, hLoopRest⟩ := ih _ _ _ _ h1
        refine ⟨by rw [hReifyRest],
          fun fnTable ctTable callTables codeAcc infoAcc nameAcc hSzAcc => ?_⟩
        simp only [List.map_cons, QbeToRB64.compileTFlatFnsLoop]
        have hCur : cur = codeAcc.size := hSzAcc.symm
        rw [← hCur]
        cases hStep : QbeToRB64.compileTFlatStep fnTable cur ff ctTable with
        | error _ => rfl
        | ok res =>
          rcases res with ⟨codeArr, info, nm⟩
          dsimp only [QbeToRB64.compileTFlatStep] at hStep
          split at hStep; · cases hStep
          split at hStep; · cases hStep
          obtain ⟨rfl, rfl, rfl⟩ := Except.ok.inj hStep
          have hNewSz : (codeAcc ++ (QbeToRB64.emit cur
              { depth := ff.as.length, lbls := [],
                fnTable := fnTable, ctTable := ctTable } ff.body).toArray).size =
              cur + QbeToRB64.size { depth := ff.as.length, lbls := [] } ff.body := by
            rw [Array.size_append, hSzAcc, List.size_toArray]
            exact congrArg (cur + ·) (rb64_emit_length cur _ ff.body)
          exact hLoopRest fnTable ctTable callTables _ _ _ hNewSz

private theorem array_mkEmpty_eq_empty {α : Type} (n : Nat) :
    (Array.mkEmpty n : Array α) = #[] := by
  apply Array.ext'; rfl

/-- Parallel two-pass `QbeToRB64.compileModulePar` equals sequential `compileModule`. -/
theorem compileModulePar_eq : CompileModuleParEq := by
  intro M workers threshold
  dsimp only [QbeToRB64.compileModulePar]
  by_cases hext : !M.externs.isEmpty
  · simp only [hext, ↓reduceIte, QbeToRB64.compileModule]
  · simp only [hext, Bool.false_eq_true, ↓reduceIte]
    by_cases hdup : !M.checkNamesNodup
    · simp only [hdup, ↓reduceIte, QbeToRB64.compileModule, hext, Bool.false_eq_true]
    · simp only [hdup, Bool.false_eq_true, ↓reduceIte]
      by_cases hsmall : workers ≤ 1 || M.fns.length < threshold
      · simp [hsmall, QbeToRB64.compileModule, hext, hdup]
      · simp only [hsmall, Bool.false_eq_true, ↓reduceIte, QbeToRB64.compileModule, hext, hdup]
        have hp1 : (QbeToRB64.parMapListCert workers threshold
            (QbeToRB64.checkAndSizeFn (M.fns.map Fn.sig)) M.fns).1 =
            M.fns.map (QbeToRB64.checkAndSizeFn (M.fns.map Fn.sig)) :=
          (QbeToRB64.parMapListCert workers threshold _ M.fns).2
        rw [hp1]
        cases h1 : QbeToRB64.checkPass1Seq
            (M.fns.map (QbeToRB64.checkAndSizeFn (M.fns.map Fn.sig))) 0 with
        | error e =>
          rw [rb64_checkPass1Seq_err (M.fns.map Fn.sig) M.fns 0 e h1]
        | ok p1 =>
          rcases p1 with ⟨flatFns, fnEntries, totCode⟩
          dsimp only
          obtain ⟨hReify, hLoop⟩ := rb64_checkPass1Seq_ok (M.fns.map Fn.sig) M.fns 0 _ _ _ h1
          rw [hReify]
          let fnTable := flatFns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)
          let ctKeys := collectFnsCallTables flatFns
          let callTables := resolveCallTables fnTable ctKeys
          have hp2 : (QbeToRB64.parMapListCert workers threshold
              (fun (p : TFlatFn × Nat) =>
                QbeToRB64.compileTFlatStep fnTable p.2 p.1 ctKeys) fnEntries).1 =
              fnEntries.map fun p => QbeToRB64.compileTFlatStep fnTable p.2 p.1 ctKeys :=
            (QbeToRB64.parMapListCert workers threshold _ fnEntries).2
          rw [hp2, array_mkEmpty_eq_empty, array_mkEmpty_eq_empty, array_mkEmpty_eq_empty]
          exact hLoop fnTable ctKeys callTables #[] #[] #[] rfl

end LeanQbe.T.FastInterp.RB64
