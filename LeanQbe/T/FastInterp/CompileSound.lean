module

public import LeanQbe.T.FastInterp.Compile
public import LeanQbe.T.FastInterp.CompileSoundCommon
public import LeanQbe.T.FastInterp.Descr
public import LeanQbe.T.FastInterp.CodeLemmas
public import LeanQbe.T.FastInterp.EnvRelLemmas
public import LeanQbe.T.FastInterp.OpBridgeLemmas
public import LeanQbe.T.FastInterp.RelLemmas
public import LeanQbe.T.FlatInterp

/-!
# Generalized `interpFlat` → `AVM` Soundness (`LeanQbe.T.FastInterp.CompileSound`)

Proves `interpFlat_simCont`, showing by induction on `fuel` (parameterized by callee
soundness `CallOk M P fuelBound`) that every terminating `interpFlat` run simulates to `SimCont`
in the compiled `AVM` program `P`. Covers `.let_`, `.load`, `.store`, `.call`, `.jnz`, `.jump`,
`.ret`, `.hlt`, `.exit`, and `.group`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.FastInterp

open LeanQbe.T

/-- Callee soundness invariant up to fuel bound `fuelBound`: every successful `interpFlat`
execution of `fn ∈ M.fns` (at index `idx`) simulates to `SimCont P s rets m'`. -/
@[expose] def CallOk (M : Module) (P : Prog) (fuelBound : Nat) : Prop :=
  ∀ (ffuel : Nat), ffuel ≤ fuelBound →
    ∀ (fn : Fn) (idx : Nat) (calleeInfo : FnInfo)
      (vargs : Tup Val fn.as) (rets : Tup Val fn.rs)
      (m m' : Mem 64) (s : AVM.State),
      fn ∈ M.fns →
      M.fns[idx]? = some fn →
      P.fns[idx]? = some calleeInfo →
      s.pc = calleeInfo.entry.toNat →
      s.frame = AVM.initFrame calleeInfo.numSlots.toNat (encTup vargs) →
      s.retCount = calleeInfo.retCount.toNat →
      s.mem = m →
      interpFlat M ffuel [] (pushTup vargs []) (reifyFunc fn.body) m = .ok rets m' →
      SimCont P s rets m'

theorem compile_namesNodup {M : Module} {P : Prog} (h : compile M = .ok P) :
    (M.fns.map Fn.name).Nodup := by
  dsimp only [compile, bind, Except.bind, pure, Except.pure, Pure.pure] at h
  split at h; · cases h
  · rename_i hex
    split at h; · cases h
    · have hexEmpty : M.externs = [] := by
        have hb : (!M.externs.isEmpty) = false := by
          cases hb0 : (!M.externs.isEmpty) <;> simp_all
        cases h0 : M.externs <;> simp_all [List.isEmpty]
      have hndTrue : M.checkNamesNodup = true := by
        cases hb0 : M.checkNamesNodup <;> simp_all
      have hnodup := Module.namesNodup_of_checkNamesNodup hndTrue
      dsimp only [Module.namesNodup, Module.names] at hnodup
      rw [hexEmpty, List.map_nil, List.append_nil] at hnodup
      exact hnodup

private theorem lsDepthOk_lookupLabel {rs : List Ty} :
    ∀ {ls : List (GroupFrame rs)} {j : Nat} {ts : List Ty} {b : TFlat rs}
      {vs_tgt : List ((t : Ty) × Val t)} {ls_tgt : List (GroupFrame rs)} {d : Nat},
    LsDepthOk d ls →
    lookupLabel ls j = some ⟨ts, b, vs_tgt, ls_tgt⟩ →
    LsDepthOk vs_tgt.length ls_tgt ∧
      (∃ f ∈ ls, f.vs = vs_tgt) ∧
      (∀ f ∈ ls_tgt, f ∈ ls)
  | [], _, _, _, _, _, _, _, hlu => by simp [lookupLabel] at hlu
  | frame :: rest, j, ts, b, vs_tgt, ls_tgt, d, hls, hlu => by
    dsimp only [lookupLabel] at hlu
    split at hlu
    · cases hg : listGet? frame.entries j with
      | none => rw [hg] at hlu; cases hlu
      | some ent =>
        rcases ent with ⟨ts', b'⟩
        rw [hg] at hlu
        simp only [Option.some.injEq, Sigma.mk.injEq] at hlu
        rcases hlu with ⟨_, heq⟩
        have h1 : (⟨b', frame.vs, frame :: rest⟩ :
            (_ : TFlat rs) × List ((t : Ty) × Val t) × List (GroupFrame rs)) =
            ⟨b, vs_tgt, ls_tgt⟩ := eq_of_heq (by simpa using heq)
        injection h1 with _ h2
        injection h2 with hvs hlsEq
        subst hvs hlsEq
        exact ⟨⟨Nat.le_refl _, hls.2⟩, ⟨frame, List.mem_cons_self, rfl⟩, fun f hf => hf⟩
    · have hih := lsDepthOk_lookupLabel hls.2 hlu
      refine ⟨hih.1, ?_, fun f hf => List.mem_cons_of_mem _ (hih.2.2 f hf)⟩
      rcases hih.2.1 with ⟨f, hf, hfv⟩
      exact ⟨f, List.mem_cons_of_mem _ hf, hfv⟩

private theorem prog_wf_fns_size {P : Prog} (hwf : Prog.wf P = true) :
    P.fns.size < 2 ^ 32 := by
  dsimp only [Prog.wf] at hwf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
  exact hwf.1.1.2

private theorem encVal_i32_lt_2p32 (v : Val i32) : (encVal v).toNat < 2 ^ 32 := by
  dsimp only [encVal]
  have hlt : v.toNat < 2 ^ 32 := v.isLt
  have h64 : v.toNat < 2 ^ 64 := by omega
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h64]
  exact hlt

private theorem encVal_i32_toNat (v : Val i32) : (encVal v).toNat = v.toNat := by
  dsimp only [encVal]
  have h64 : v.toNat < 2 ^ 64 := Nat.lt_trans v.isLt (by decide)
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h64]

private theorem readSlice_agree {f1 f2 : List UInt64} {base count : Nat}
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

private theorem simCont_callTable_step (M : Module) (P : Prog) (hc : compile M = .ok P)
    (fuelBound : Nat) (hcall : CallOk M P fuelBound) (fuel' : Nat) (hfb : fuel' ≤ fuelBound)
    (info : FnInfo) {rs : List Ty}
    (ls : List (GroupFrame rs)) (vs : List ((t : Ty) × Val t))
    (tbl : CallTable) {as : List Ty} (bs : List Ty) (idxArg : Arg K i32)
    (args : Tup (Arg K) as) (k : TFlat rs) (m m' : Mem 64) (res : Tup Val rs)
    (ctx : Ctx) (s : AVM.State)
    (hretc : s.retCount = info.retCount.toNat)
    (hretLen : info.retCount.toNat = rs.length)
    (hwf : wfRange P.code P.fns info info.entry.toNat info.codeLen.toNat = true)
    (_h32 : info.entry.toNat + info.codeLen.toNat < 2 ^ 32)
    (h65 : info.numSlots.toNat < 65536)
    (hlo : info.entry.toNat ≤ s.pc)
    (hhi : s.pc + size ctx.toDepth (.callTable tbl bs idxArg args k) ≤
      info.entry.toNat + info.codeLen.toNat)
    (hdepth : vs.length = ctx.depth)
    (hdepLe : vs.length ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (hmem : s.mem = m)
    (hrel : EnvRel vs s.frame)
    (hls : LsDepthOk vs.length ls)
    (hlbl : LblRel P (M.fns.map Fn.sig) info
      (M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs))
      (collectFnsCallTables (M.fns.map fnToTFlatFn)) ls ctx.lbls)
    (hallRel : ∀ f ∈ ls, EnvRel f.vs s.frame)
    (hfnt : ctx.fnTable = (M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)))
    (hct : ctx.ctTable = collectFnsCallTables (M.fns.map fnToTFlatFn))
    (hcode : CodeAt P s.pc ctx (.callTable tbl bs idxArg args k))
    (hsup : tflatFiSupported (M.fns.map Fn.sig) (.callTable tbl bs idxArg args k) = true)
    (hctIn : tflatCallTablesIn ctx.ctTable (.callTable tbl bs idxArg args k))
    (hinterp : interpFlat M (fuel' + 1) ls vs (.callTable tbl bs idxArg args k) m = .ok res m')
    (ih : ∀ {rs' : List Ty} (ls' : List (GroupFrame rs')) (vs' : List ((t : Ty) × Val t))
      (tf' : TFlat rs') (m0 m1 : Mem 64) (res' : Tup Val rs') (ctx' : Ctx) (s' : AVM.State),
      s'.retCount = info.retCount.toNat → info.retCount.toNat = rs'.length →
      info.entry.toNat ≤ s'.pc →
      s'.pc + size ctx'.toDepth tf' ≤ info.entry.toNat + info.codeLen.toNat →
      vs'.length = ctx'.depth → vs'.length ≤ info.numSlots.toNat →
      s'.frame.length = info.numSlots.toNat → s'.mem = m0 → EnvRel vs' s'.frame →
      LsDepthOk vs'.length ls' →
      LblRel P (M.fns.map Fn.sig) info
        (M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs))
        (collectFnsCallTables (M.fns.map fnToTFlatFn)) ls' ctx'.lbls →
      (∀ f ∈ ls', EnvRel f.vs s'.frame) →
      ctx'.fnTable = (M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)) →
      ctx'.ctTable = collectFnsCallTables (M.fns.map fnToTFlatFn) →
      CodeAt P s'.pc ctx' tf' →
      tflatFiSupported (M.fns.map Fn.sig) tf' = true →
      tflatCallTablesIn ctx'.ctTable tf' →
      interpFlat M fuel' ls' vs' tf' m0 = .ok res' m1 →
      SimCont P s' res' m1) :
    SimCont P s res m' := by
  dsimp only [interpFlat] at hinterp
  cases hevi : evalArg vs idxArg with
  | none => rw [hevi] at hinterp; cases hinterp
  | some vidx =>
    cases heva : evalArgs vs args with
    | none => rw [hevi, heva] at hinterp; cases hinterp
    | some vargs =>
      rw [hevi, heva] at hinterp
      dsimp only at hinterp
      cases htg : tbl.targets[vidx.toNat]? with
      | none => rw [htg] at hinterp; cases hinterp
      | some f =>
        rw [htg] at hinterp
        dsimp only at hinterp
        simp only [tflatFiSupported, Bool.and_eq_true, decide_eq_true_eq] at hsup
        have hfsig : (M.fns.map Fn.sig).any (SigEntry.beq (f, as, bs)) = true :=
          List.all_eq_true.mp hsup.1.2 f (List.mem_of_getElem? htg)
        rcases lookupFn_eq_lookupFnIdx M f as bs hfsig with
          ⟨fnIdx, fn, _, hfnIdx, hfnMem, hluIdx, h1, h2, hluFn⟩
        rw [hluFn] at hinterp
        dsimp only at hinterp
        have h1' : as = fn.as := h1.symm
        have h2' : bs = fn.rs := h2.symm
        subst h1' h2'
        dsimp only at hinterp
        cases hcallee : interpFlat M fuel' [] (pushTup vargs []) (reifyFunc fn.body) m with
        | outOfFuel => rw [hcallee] at hinterp; cases hinterp
        | ub => rw [hcallee] at hinterp; cases hinterp
        | exit _ _ _ => rw [hcallee] at hinterp; cases hinterp
        | ok rets m1 =>
          rw [hcallee] at hinterp
          rcases compile_fn_info hc hfnMem with
            ⟨idx', calleeInfo, hfnIdx', hpfns', _, _, _, _, _, _, _, _, _, _, _,
              harEq, hrcEq, _, hcallee65, _⟩
          have hnd : (M.fns.map Fn.name).Nodup := compile_namesNodup hc
          have hidxEq : fnIdx = idx' := nodup_getElem?_inj hnd
            (by rw [List.getElem?_map, hfnIdx]; rfl)
            (by rw [List.getElem?_map, hfnIdx']; rfl)
          subst hidxEq
          rcases compile_callTables_eq hc with ⟨hPcts, hPcts32⟩
          rcases lookupCallTableIdx_of_mem hctIn.1 with ⟨tblIdx, hluTbl, htblLt, hctGet⟩
          have hca := codeAt_callTable hcode
          rcases hca with ⟨hpreArgsCode, hpreIdxCode, hcallGet, hkCode⟩
          rw [← hdepth] at hpreArgsCode hpreIdxCode hcallGet hkCode
          rw [hluTbl] at hcallGet
          have hpreArgsLen : (emitArgsTo vs.length vs.length args).length = fn.as.length :=
            emitArgsTo_length vs.length vs.length args
          have hpreIdxLen :
              (materializeArg vs.length (vs.length + fn.as.length) idxArg).1.length =
                argImmCost idxArg :=
            materializeArg_length vs.length (vs.length + fn.as.length) idxArg
          rw [hpreArgsLen] at hpreIdxCode hcallGet hkCode
          rw [hpreIdxLen] at hcallGet hkCode
          have hszCall : size ctx.toDepth (.callTable tbl fn.rs idxArg args k) =
              fn.as.length + argImmCost idxArg + 1 +
                size (ctx.toDepth.pushDepth fn.rs.length) k := rfl
          have hkPos : 0 < size (ctx.toDepth.pushDepth fn.rs.length) k :=
            size_pos (ctx.toDepth.pushDepth fn.rs.length) k
          let idxSlot := (materializeArg vs.length (vs.length + fn.as.length) idxArg).2.1
          have hcallWf : Instr.wf P.fns info
              (.callTable (UInt32.ofNat tblIdx) idxSlot
                (UInt16.ofNat vs.length) (UInt16.ofNat vs.length)
                (UInt16.ofNat fn.as.length) (UInt16.ofNat fn.rs.length)) = true := by
            rcases wfRange_getElem? hwf
                (pc := s.pc + fn.as.length + argImmCost idxArg) (by omega) (by omega) with
              ⟨ins, hins, hwfi⟩
            rw [hcallGet] at hins
            injection hins with hinsEq
            subst hinsEq
            exact hwfi
          simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hcallWf
          rw [u16_toNat_ofNat_lt (by omega), u16_toNat_ofNat_lt hsup.1.1.1,
            u16_toNat_ofNat_lt hsup.1.1.2] at hcallWf
          have hpreReach := reachIn_emitArgsTo (P := P) h65 vs.length args vargs s
            hpreArgsCode hrel heva (Nat.le_refl _) hcallWf.1.2 hlen
          let preFrame := AVM.writeSlice s.frame vs.length (encTup vargs)
          let sPre : AVM.State :=
            { s with pc := s.pc + fn.as.length, frame := preFrame }
          have hpreLenF : preFrame.length = info.numSlots.toNat := by
            dsimp only [preFrame]; rw [writeSlice_length, hlen]
          have hpreRel : EnvRel vs preFrame :=
            envRel_writeSlice_ge hrel (Nat.le_refl _) (encTup vargs)
          have hscLt : vs.length + fn.as.length + argImmCost idxArg ≤ info.numSlots.toNat := by
            cases idxArg with
            | var _ => simp only [argImmCost, Nat.add_zero]; exact hcallWf.1.2
            | imm _ =>
              have hidxSlotEq : idxSlot = UInt16.ofNat (vs.length + fn.as.length) := rfl
              have hidxLt := hcallWf.1.1
              rw [hidxSlotEq, u16_toNat_ofNat_lt (by omega)] at hidxLt
              dsimp only [argImmCost]; omega
          have hmat := reachIn_materializeArg_ex (s := sPre) (scratch := vs.length + fn.as.length)
            hpreIdxCode hpreRel hevi (Nat.le_add_right _ _) hscLt h65 hpreLenF
          rcases hmat with
            ⟨sMid, hrIdx, hmidPc, hmidStk, hmidMem, hmidRc, hmidLen, hmidRel, hmidPres,
              hmidIdxVal, _⟩
          have hreadArgs : AVM.readSlice sMid.frame (UInt16.ofNat vs.length).toNat
              calleeInfo.arity.toNat = encTup vargs := by
            rw [u16_toNat_ofNat_lt (by omega), harEq]
            rw [readSlice_agree hmidPres]
            have hbd : vs.length + (encTup vargs).length ≤ s.frame.length := by
              rw [encTup_length, hlen]; exact hcallWf.1.2
            simpa only [encTup_length] using
              readSlice_writeSlice s.frame vs.length (encTup vargs) hbd
          have htbl32 : tblIdx < 2 ^ 32 := by
            have hsz : P.callTables.size = ctx.ctTable.length := by
              rw [hPcts, hct]; simp [resolveCallTables]
            omega
          have huTbl : (UInt32.ofNat tblIdx).toNat = tblIdx := by
            rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt htbl32]
          have hfn32 : fnIdx < 2 ^ 32 := by
            have hsz := prog_wf_fns_size (compile_wf hc)
            have hlt : fnIdx < P.fns.size := Nat.lt_of_not_ge
              (fun hge => by rw [Array.getElem?_eq_none hge] at hpfns'; cases hpfns')
            omega
          have huFn : (UInt32.ofNat fnIdx).toNat = fnIdx := by
            rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hfn32]
          have hresTbl := resolveCallTables_getElem? (hct ▸ hctGet) htg hluIdx
          rcases hresTbl with ⟨tblArr, hgetArr, hgetEntry⟩
          rw [← hPcts] at hgetArr
          have harU16 : calleeInfo.arity = UInt16.ofNat fn.as.length := by
            apply UInt16.toNat.inj
            rw [harEq, u16_toNat_ofNat_lt hsup.1.1.1]
          have hrcU16 : calleeInfo.retCount = UInt16.ofNat fn.rs.length := by
            apply UInt16.toNat.inj
            rw [hrcEq, u16_toNat_ofNat_lt hsup.1.1.2]
          let saved : AVM.SavedFrame :=
            ⟨sMid.pc + 1, sMid.frame, sMid.retCount, UInt16.ofNat vs.length⟩
          let sCallee : AVM.State :=
            { pc := calleeInfo.entry.toNat
              frame := AVM.initFrame calleeInfo.numSlots.toNat (encTup vargs)
              retCount := calleeInfo.retCount.toNat
              mem := sMid.mem
              stk := saved :: sMid.stk }
          have hdCall : AVM.dstep P
              (Instr.callTable (UInt32.ofNat tblIdx) idxSlot
                (UInt16.ofNat vs.length) (UInt16.ofNat vs.length)
                (UInt16.ofNat fn.as.length) (UInt16.ofNat fn.rs.length)).sem sMid =
              .next sCallee := by
            dsimp only [Instr.sem, AVM.dstep]
            rw [hmidIdxVal, encVal_i32_toNat vidx]
            have hv32 : vidx.toNat < 2 ^ 32 := vidx.isLt
            simp only [hv32, ↓reduceIte, huTbl, hgetArr, hgetEntry, huFn, hpfns',
              harU16, hrcU16, beq_self_eq_true, Bool.and_self]
            dsimp only [sCallee]
            rw [← harU16, hreadArgs, hrcU16]
          have hcallGetMid : P.code[sMid.pc]? = some
              (.callTable (UInt32.ofNat tblIdx) idxSlot
                (UInt16.ofNat vs.length) (UInt16.ofNat vs.length)
                (UInt16.ofNat fn.as.length) (UInt16.ofNat fn.rs.length)) := by
            rw [hmidPc]; exact hcallGet
          have hrCallStep := reachIn_dstep hcallGetMid hdCall
          have hsimCallee := hcall fuel' (by omega) fn fnIdx calleeInfo vargs rets
            m m1 sCallee hfnMem hfnIdx hpfns' rfl rfl rfl (by dsimp [sCallee]; rw [hmidMem, hmem])
            hcallee
          dsimp only [SimCont] at hsimCallee
          rcases hsimCallee with ⟨kCall, hrCallRet⟩
          let retFrame := AVM.writeSlice sMid.frame (UInt16.ofNat vs.length).toNat (encTup rets)
          let sRet : AVM.State :=
            { pc := s.pc + fn.as.length + argImmCost idxArg + 1
              frame := retFrame
              retCount := s.retCount
              mem := m1
              stk := s.stk }
          have hretEq : sRet =
              { pc := saved.pc
                frame := AVM.writeSlice saved.frame saved.retBase.toNat (encTup rets)
                retCount := saved.retCount
                mem := m1
                stk := sMid.stk } := by
            dsimp only [sRet, saved]
            rw [hmidPc, hmidRc, hmidStk]
          rw [← hretEq] at hrCallRet
          have hretRel : EnvRel (pushTup rets vs) retFrame := by
            dsimp only [retFrame]
            rw [u16_toNat_ofNat_lt (by omega)]
            exact envRel_pushTup_writeSlice rets hmidRel
              (by rw [hmidLen]; exact hcallWf.2) (by omega)
          have hretLenF : retFrame.length = info.numSlots.toNat := by
            dsimp only [retFrame]; rw [writeSlice_length, hmidLen]
          have hpresRet : ∀ j, j < vs.length → retFrame[j]? = s.frame[j]? := by
            intro j hj
            dsimp only [retFrame]
            rw [u16_toNat_ofNat_lt (by omega),
              writeSlice_getElem?_lt _ vs.length (encTup rets) hj,
              hmidPres j (by omega)]
            exact writeSlice_getElem?_lt _ vs.length (encTup vargs) hj
          have hsimK := ih ls (pushTup rets vs) k m1 m' res (ctx.pushDepth fn.rs.length) sRet
            hretc hretLen (by dsimp only [sRet]; omega)
            (by dsimp only [sRet]; rw [ctx_pushDepth_toDepth]; omega)
            (by simp only [Ctx.pushDepth, pushTup_length, hdepth])
            (by rw [pushTup_length]; exact hcallWf.2) hretLenF rfl hretRel
            (lsDepthOk_mono (by rw [pushTup_length]; exact Nat.le_add_right _ _) hls) hlbl
            (fun f' hf' => envRel_of_agree (hallRel f' hf')
              (by dsimp only [sRet]; rw [hretLenF, hlen]; exact Nat.le_refl _)
              (fun j hj => hpresRet j (Nat.lt_of_lt_of_le hj (lsDepthOk_mem_le hls f' hf'))))
            hfnt hct hkCode hsup.2 hctIn.2 hinterp
          exact simCont_of_reachIn
            (reachIn_trans hpreReach (reachIn_trans hrIdx (reachIn_trans hrCallStep hrCallRet)))
            rfl hsimK

/-- Generalized `interpFlat` → `SimCont` simulation lemma parameterized by `CallOk`. -/
theorem interpFlat_simCont (M : Module) (P : Prog) (hc : compile M = .ok P)
    (fuelBound : Nat) (hcall : CallOk M P fuelBound) :
    ∀ (fuel : Nat), fuel ≤ fuelBound + 1 →
    ∀ (info : FnInfo) {rs : List Ty}
      (ls : List (GroupFrame rs)) (vs : List ((t : Ty) × Val t))
      (tf : TFlat rs) (m m' : Mem 64) (res : Tup Val rs)
      (ctx : Ctx) (s : AVM.State),
      s.retCount = info.retCount.toNat →
      info.retCount.toNat = rs.length →
      wfRange P.code P.fns info info.entry.toNat info.codeLen.toNat = true →
      info.entry.toNat + info.codeLen.toNat < 2 ^ 32 →
      info.numSlots.toNat < 65536 →
      info.entry.toNat ≤ s.pc →
      s.pc + size ctx.toDepth tf ≤ info.entry.toNat + info.codeLen.toNat →
      vs.length = ctx.depth →
      vs.length ≤ info.numSlots.toNat →
      s.frame.length = info.numSlots.toNat →
      s.mem = m →
      EnvRel vs s.frame →
      LsDepthOk vs.length ls →
      LblRel P (M.fns.map Fn.sig) info
        (M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs))
        (collectFnsCallTables (M.fns.map fnToTFlatFn)) ls ctx.lbls →
      (∀ f ∈ ls, EnvRel f.vs s.frame) →
      ctx.fnTable = (M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)) →
      ctx.ctTable = collectFnsCallTables (M.fns.map fnToTFlatFn) →
      CodeAt P s.pc ctx tf →
      tflatFiSupported (M.fns.map Fn.sig) tf = true →
      tflatCallTablesIn ctx.ctTable tf →
      interpFlat M fuel ls vs tf m = .ok res m' →
      SimCont P s res m'
  | 0 => fun _ _ {_} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hinterp => by
    simp [interpFlat] at hinterp
  | fuel' + 1 => fun hfb info {rs} ls vs tf m m' res ctx s
      hretc hretLen hwf h32 h65 hlo hhi hdepth hdepLe hlen hmem hrel hls hlbl hallRel hfnt hct
      hcode hsup hctIn hinterp => by
    have ih := interpFlat_simCont M P hc fuelBound hcall fuel' (by omega)
    cases tf with
    | roAddr _ _ => simp [tflatFiSupported] at hsup
    | callTable tbl bs idxArg args k =>
      exact simCont_callTable_step M P hc fuelBound hcall fuel' (by omega) info ls vs tbl bs idxArg
        args k m m' res ctx s hretc hretLen hwf h32 h65 hlo hhi hdepth hdepLe hlen hmem hrel hls
        hlbl hallRel hfnt hct hcode hsup hctIn hinterp
        (fun ls' vs' tf' m0 m1 res' ctx' s' hrc hrl hlo' hhi' hd' hdl' hfl' hm' hr' hls' hlb' hal'
          hfnt' hct' hcd' hsp' hci' hi' =>
          ih info ls' vs' tf' m0 m1 res' ctx' s' hrc hrl hwf h32 h65 hlo' hhi' hd' hdl' hfl' hm' hr'
            hls' hlb' hal' hfnt' hct' hcd' hsp' hci' hi')
    | let_ op k =>
      rename_i ts
      dsimp only [interpFlat] at hinterp
      cases hev : evalOp vs op with
      | none => rw [hev] at hinterp; cases hinterp
      | some r =>
        rw [hev] at hinterp
        dsimp only at hinterp
        simp only [tflatFiSupported, Bool.and_eq_true] at hsup
        have hca := codeAt_let hcode
        rw [← hdepth] at hca
        have hlenOp := emitOp_length vs.length op
        have hszLet : size ctx.toDepth (.let_ op k) =
            sizeOp op + size (ctx.toDepth.pushDepth ts.length) k := rfl
        have hop := reachIn_emitOp hwf h65 s vs op r hsup.1 hca.1 hlo
          (by have := size_pos (ctx.toDepth.pushDepth ts.length) k; omega) hrel hdepLe hlen hev
        rcases hop with ⟨frame', hr, hflen', hdep', hrel', hpres⟩
        let s' : AVM.State := { s with pc := s.pc + (emitOp vs.length op).length, frame := frame' }
        have hsim' := ih info ls (pushTup r vs) k m m' res (ctx.pushDepth ts.length) s'
          hretc hretLen hwf h32 h65 (by dsimp only [s']; omega)
          (by dsimp only [s']; rw [hlenOp, ctx_pushDepth_toDepth]; omega)
          (by simp only [Ctx.pushDepth, pushTup_length, hdepth])
          (by rw [pushTup_length]; exact hdep') hflen' hmem hrel'
          (lsDepthOk_mono (by rw [pushTup_length]; exact Nat.le_add_right _ _) hls) hlbl
          (fun f hf => envRel_of_agree (hallRel f hf) (by dsimp only [s']; omega)
            (fun idx hlt => hpres idx (Nat.lt_of_lt_of_le hlt (lsDepthOk_mem_le hls f hf))))
          hfnt hct hca.2 hsup.2 hctIn hinterp
        exact simCont_of_reachIn hr rfl hsim'
    | load t a k =>
      dsimp only [interpFlat] at hinterp
      cases heva : evalArg vs a with
      | none => rw [heva] at hinterp; cases hinterp
      | some aVal =>
        rw [heva] at hinterp
        dsimp only at hinterp
        cases hld : loadVal m t aVal with
        | none => rw [hld] at hinterp; cases hinterp
        | some v =>
          rw [hld] at hinterp
          simp only [tflatFiSupported, Bool.and_eq_true] at hsup
          have hca := codeAt_load hcode
          rw [← hdepth] at hca
          have hlenLd := emitLoad_length vs.length t a
          have hszLd : size ctx.toDepth (.load t a k) =
              argImmCost a + 1 + size (ctx.toDepth.pushDepth 1) k := rfl
          have hload := reachIn_emitLoad hwf h65 s vs t a aVal v hsup.1 hca.1 hlo
            (by have := size_pos (ctx.toDepth.pushDepth 1) k; omega) hrel hdepLe hlen heva
            (by rw [hmem]; exact hld)
          rcases hload with ⟨frame', hr, hflen', hdep', hrel', hpres⟩
          let s' : AVM.State :=
            { s with pc := s.pc + (emitLoad vs.length t a).length, frame := frame' }
          have hsim' := ih info ls (⟨t, v⟩ :: vs) k m m' res (ctx.pushDepth 1) s'
            hretc hretLen hwf h32 h65 (by dsimp only [s']; omega)
            (by dsimp only [s']; rw [hlenLd, ctx_pushDepth_toDepth]; omega)
            (by simp only [Ctx.pushDepth, List.length_cons, hdepth]) hdep' hflen' hmem
            (by simpa [pushTup] using hrel')
            (lsDepthOk_mono (by simp only [List.length_cons]; omega) hls) hlbl
            (fun f hf => envRel_of_agree (hallRel f hf) (by dsimp only [s']; omega)
              (fun idx hlt => hpres idx (Nat.lt_of_lt_of_le hlt (lsDepthOk_mem_le hls f hf))))
            hfnt hct hca.2 hsup.2 hctIn hinterp
          exact simCont_of_reachIn hr rfl hsim'
    | store v a k =>
      rename_i t
      dsimp only [interpFlat] at hinterp
      cases hevv : evalArg vs v with
      | none => rw [hevv] at hinterp; cases hinterp
      | some vVal =>
        cases heva : evalArg vs a with
        | none => rw [hevv, heva] at hinterp; cases hinterp
        | some aVal =>
          rw [hevv, heva] at hinterp
          dsimp only at hinterp
          cases hli : m.loadInt aVal t.bytes with
          | none => rw [hli] at hinterp; cases hinterp
          | some li =>
            rw [hli] at hinterp
            simp only [tflatFiSupported, Bool.and_eq_true] at hsup
            have hca := codeAt_store hcode
            rw [← hdepth] at hca
            have hlenSt := emitStore_length vs.length v a
            have hszSt : size ctx.toDepth (.store v a k) =
                argImmCost v + argImmCost a + 1 + size ctx.toDepth k := rfl
            have hst := reachIn_emitStore hwf h65 s vs v a vVal aVal hsup.1 hca.1 hlo
              (by have := size_pos ctx.toDepth k; omega) hrel hdepLe hlen hevv heva
              (by rw [hmem]; exact hli)
            rcases hst with ⟨frame', hr, hflen', hrel', hpres⟩
            let s' : AVM.State :=
              { s with
                pc := s.pc + (emitStore vs.length v a).length
                frame := frame'
                mem := storeMem s.mem _ aVal vVal }
            have hsim' := ih info ls vs k (storeMem m _ aVal vVal) m' res ctx s'
              hretc hretLen hwf h32 h65 (by dsimp only [s']; omega)
              (by dsimp only [s']; rw [hlenSt]; omega)
              hdepth hdepLe hflen' (by dsimp only [s']; rw [hmem]) hrel' hls hlbl
              (fun f hf => envRel_of_agree (hallRel f hf) (by dsimp only [s']; omega)
                (fun idx hlt => hpres idx (Nat.lt_of_lt_of_le hlt (lsDepthOk_mem_le hls f hf))))
              hfnt hct hca.2 hsup.2 hctIn hinterp
            exact simCont_of_reachIn hr rfl hsim'
    | call f bs args k hint =>
      rename_i as
      dsimp only [interpFlat] at hinterp
      cases heva : evalArgs vs args with
      | none => rw [heva] at hinterp; cases hinterp
      | some vargs =>
        rw [heva] at hinterp
        dsimp only at hinterp
        simp only [tflatFiSupported, Bool.and_eq_true] at hsup
        rcases lookupFn_eq_lookupFnIdx M f as bs hsup.1 with
          ⟨idx, fn, _, hfnIdx, hfnMem, hluIdx, h1, h2, hluFn⟩
        rw [hluFn] at hinterp
        dsimp only at hinterp
        have h1' : as = fn.as := h1.symm
        have h2' : bs = fn.rs := h2.symm
        subst h1' h2'
        dsimp only at hinterp
        cases hcallee : interpFlat M fuel' [] (pushTup vargs []) (reifyFunc fn.body) m with
        | outOfFuel => rw [hcallee] at hinterp; cases hinterp
        | ub => rw [hcallee] at hinterp; cases hinterp
        | exit _ _ _ => rw [hcallee] at hinterp; cases hinterp
        | ok rets m1 =>
          rw [hcallee] at hinterp
          rcases compile_fn_info hc hfnMem with
            ⟨idx', calleeInfo, hfnIdx', hpfns', _, _, _, _, _, _, _, _, _, _, _,
              harEq, hrcEq, _, hcallee65, _⟩
          have hnd : (M.fns.map Fn.name).Nodup := compile_namesNodup hc
          have hidxEq : idx = idx' := nodup_getElem?_inj hnd
            (by rw [List.getElem?_map, hfnIdx]; rfl)
            (by rw [List.getElem?_map, hfnIdx']; rfl)
          subst hidxEq
          have hca := codeAt_call hcode
          rcases hca with ⟨hpreCode, hcallGet, hkCode⟩
          rw [← hdepth] at hpreCode hcallGet hkCode
          rw [hfnt, hluIdx] at hcallGet
          have hpreLen : (emitArgsTo vs.length vs.length args).length = fn.as.length :=
            emitArgsTo_length vs.length vs.length args
          rw [hpreLen] at hcallGet hkCode
          have hszCall : size ctx.toDepth (.call f fn.rs (hint := hint) args k) =
              fn.as.length + 1 + size (ctx.toDepth.pushDepth fn.rs.length) k := rfl
          have hkPos : 0 < size (ctx.toDepth.pushDepth fn.rs.length) k :=
            size_pos (ctx.toDepth.pushDepth fn.rs.length) k
          have hcallWf : Instr.wf P.fns info
              (.call (UInt32.ofNat idx) (UInt16.ofNat vs.length) (UInt16.ofNat vs.length)) =
              true := by
            rcases wfRange_getElem? hwf (pc := s.pc + fn.as.length) (by omega) (by omega) with
              ⟨ins, hins, hwfi⟩
            rw [hcallGet] at hins
            injection hins with hinsEq
            subst hinsEq
            exact hwfi
          have hidx32 : idx < 2 ^ 32 := by
            have hsz := prog_wf_fns_size (compile_wf hc)
            have hlt : idx < P.fns.size := Nat.lt_of_not_ge
              (fun hge => by rw [Array.getElem?_eq_none hge] at hpfns'; cases hpfns')
            omega
          have hu32 : (UInt32.ofNat idx).toNat = idx := by
            rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hidx32]
          simp only [Instr.wf, hu32, hpfns', Bool.and_eq_true, decide_eq_true_eq] at hcallWf
          rw [u16_toNat_ofNat_lt (by omega)] at hcallWf
          have hpreReach := reachIn_emitArgsTo (P := P) h65 vs.length args vargs s
            hpreCode hrel heva (Nat.le_refl _) (by rw [← harEq]; exact hcallWf.1) hlen
          let preFrame := AVM.writeSlice s.frame vs.length (encTup vargs)
          let sPre : AVM.State :=
            { s with pc := s.pc + fn.as.length, frame := preFrame }
          have hpreLenF : preFrame.length = info.numSlots.toNat := by
            dsimp only [preFrame]; rw [writeSlice_length, hlen]
          have hreadArgs : AVM.readSlice preFrame (UInt16.ofNat vs.length).toNat
              calleeInfo.arity.toNat = encTup vargs := by
            rw [u16_toNat_ofNat_lt (by omega), harEq]
            have hbd : vs.length + (encTup vargs).length ≤ s.frame.length := by
              rw [encTup_length, hlen, ← harEq]; exact hcallWf.1
            simpa only [encTup_length] using
              readSlice_writeSlice s.frame vs.length (encTup vargs) hbd
          let saved : AVM.SavedFrame :=
            ⟨sPre.pc + 1, preFrame, s.retCount, UInt16.ofNat vs.length⟩
          let sCallee : AVM.State :=
            { pc := calleeInfo.entry.toNat
              frame := AVM.initFrame calleeInfo.numSlots.toNat (encTup vargs)
              retCount := calleeInfo.retCount.toNat
              mem := s.mem
              stk := saved :: s.stk }
          have hdCall : AVM.dstep P
              (Instr.call (UInt32.ofNat idx) (UInt16.ofNat vs.length)
                (UInt16.ofNat vs.length)).sem sPre = .next sCallee := by
            dsimp only [Instr.sem, AVM.dstep]
            rw [hu32, hpfns']
            dsimp only [sPre]
            rw [hreadArgs]
          have hrCallStep := reachIn_dstep hcallGet hdCall
          have hsimCallee := hcall fuel' (by omega) fn idx calleeInfo vargs rets
            m m1 sCallee hfnMem hfnIdx hpfns' rfl rfl rfl hmem hcallee
          dsimp only [SimCont] at hsimCallee
          rcases hsimCallee with ⟨kCall, hrCallRet⟩
          let retFrame := AVM.writeSlice preFrame (UInt16.ofNat vs.length).toNat (encTup rets)
          let sRet : AVM.State :=
            { pc := s.pc + fn.as.length + 1
              frame := retFrame
              retCount := s.retCount
              mem := m1
              stk := s.stk }
          have hretEq : sRet =
              { pc := saved.pc
                frame := AVM.writeSlice saved.frame saved.retBase.toNat (encTup rets)
                retCount := saved.retCount
                mem := m1
                stk := s.stk } := rfl
          rw [← hretEq] at hrCallRet
          have hpreRel : EnvRel vs preFrame :=
            envRel_writeSlice_ge hrel (Nat.le_refl _) (encTup vargs)
          have hretRel : EnvRel (pushTup rets vs) retFrame := by
            dsimp only [retFrame]
            rw [u16_toNat_ofNat_lt (by omega)]
            exact envRel_pushTup_writeSlice rets hpreRel
              (by rw [hpreLenF, ← hrcEq]; exact hcallWf.2)
              (by rw [← hrcEq]; omega)
          have hretLenF : retFrame.length = info.numSlots.toNat := by
            dsimp only [retFrame]; rw [writeSlice_length, hpreLenF]
          have hpresRet : ∀ j, j < vs.length → retFrame[j]? = s.frame[j]? := by
            intro j hj
            dsimp only [retFrame, preFrame]
            rw [u16_toNat_ofNat_lt (by omega),
              writeSlice_getElem?_lt _ vs.length (encTup rets) hj,
              writeSlice_getElem?_lt _ vs.length (encTup vargs) hj]
          have hsimK := ih info ls (pushTup rets vs) k m1 m' res (ctx.pushDepth fn.rs.length) sRet
            hretc hretLen hwf h32 h65 (by dsimp only [sRet]; omega)
            (by dsimp only [sRet]; rw [ctx_pushDepth_toDepth]; omega)
            (by simp only [Ctx.pushDepth, pushTup_length, hdepth])
            (by rw [pushTup_length, ← hrcEq]; exact hcallWf.2) hretLenF rfl hretRel
            (lsDepthOk_mono (by rw [pushTup_length]; exact Nat.le_add_right _ _) hls) hlbl
            (fun f' hf' => envRel_of_agree (hallRel f' hf')
              (by dsimp only [sRet]; rw [hretLenF, hlen]; exact Nat.le_refl _)
              (fun j hj => hpresRet j (Nat.lt_of_lt_of_le hj (lsDepthOk_mem_le hls f' hf'))))
            hfnt hct hkCode hsup.2 hctIn hinterp
          exact simCont_of_reachIn (reachIn_trans hpreReach (reachIn_trans hrCallStep hrCallRet))
            rfl hsimK
    | stackalloc _ _ _ _ _ => simp [interpFlat] at hinterp
    | jnz c t e =>
      simp only [tflatFiSupported, Bool.and_eq_true] at hsup
      cases c with
      | imm b =>
        cases b with
        | true =>
          dsimp only [interpFlat, evalArg] at hinterp
          exact ih info ls vs t m m' res ctx s hretc hretLen hwf h32 h65 hlo hhi hdepth hdepLe
            hlen hmem hrel hls hlbl hallRel hfnt hct (codeAt_jnz_imm_true hcode) hsup.1 hctIn.1
            hinterp
        | false =>
          dsimp only [interpFlat, evalArg] at hinterp
          exact ih info ls vs e m m' res ctx s hretc hretLen hwf h32 h65 hlo hhi hdepth hdepLe
            hlen hmem hrel hls hlbl hallRel hfnt hct (codeAt_jnz_imm_false hcode) hsup.2 hctIn.2
            hinterp
      | var i =>
        dsimp only [interpFlat] at hinterp
        cases hev : evalArg vs (.var i) with
        | none => rw [hev] at hinterp; cases hinterp
        | some b =>
          rw [hev] at hinterp
          have hca := codeAt_jnz_var hcode
          rcases hca with ⟨hjnz, heCode, htCode⟩
          rw [← hdepth] at hjnz
          have hfg := envRel_lookupV hrel (by omega) hev
          have hszJnz : size ctx.toDepth (.jnz (.var i) t e) =
              1 + size ctx.toDepth e + size ctx.toDepth t := rfl
          cases b with
          | true =>
            let s' : AVM.State := { s with pc := s.pc + 1 + size ctx.toDepth e }
            have hlt32 : s.pc + 1 + size ctx.toDepth e < 2 ^ 32 := by omega
            have hd : AVM.dstep P (Instr.jnz (slotOf vs.length i)
                (UInt32.ofNat (s.pc + 1 + size ctx.toDepth e))).sem s = .next s' := by
              dsimp only [Instr.sem, AVM.dstep]
              rw [hfg, encVal_bne_zero_iff_bool true]
              simp only [↓reduceIte, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt32]
              rfl
            have hr := reachIn_dstep hjnz hd
            have hsim' := ih info ls vs t m m' res ctx s' hretc hretLen hwf h32 h65
              (by dsimp only [s']; omega) (by dsimp only [s']; omega) hdepth hdepLe hlen hmem
              hrel hls hlbl hallRel hfnt hct htCode hsup.1 hctIn.1 hinterp
            exact simCont_of_reachIn hr rfl hsim'
          | false =>
            let s' : AVM.State := { s with pc := s.pc + 1 }
            have hd : AVM.dstep P (Instr.jnz (slotOf vs.length i)
                (UInt32.ofNat (s.pc + 1 + size ctx.toDepth e))).sem s = .next s' := by
              dsimp only [Instr.sem, AVM.dstep]
              rw [hfg, encVal_bne_zero_iff_bool false]
              simp only [Bool.false_eq_true, ↓reduceIte]
              rfl
            have hr := reachIn_dstep hjnz hd
            have hsim' := ih info ls vs e m m' res ctx s' hretc hretLen hwf h32 h65
              (by dsimp only [s']; omega) (by dsimp only [s']; omega) hdepth hdepLe hlen hmem
              hrel hls hlbl hallRel hfnt hct heCode hsup.2 hctIn.2 hinterp
            exact simCont_of_reachIn hr rfl hsim'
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
          rw [hlu] at hinterp
          dsimp only at hinterp
          cases hdec : listTyDecEq ts' _ with
          | isFalse => rw [hdec] at hinterp; cases hinterp
          | isTrue hts =>
            rw [hdec] at hinterp
            dsimp only at hinterp
            cases hts
            dsimp only at hinterp
            have hlsD := lsDepthOk_lookupLabel hls hlu
            rcases hlsD with ⟨hlsTgt, ⟨fTgt, hfTgtMem, hfv⟩, hsubLs⟩
            have hrelTgt : EnvRel vs_tgt s.frame := by rw [← hfv]; exact hallRel fTgt hfTgtMem
            have hlblD := lblRel_lookupLabel (hfnt ▸ hct ▸ hlbl) hlu
            rcases hlblD with
              ⟨infoLbl, lbls_tgt, hgetLbl, hsd, _, har, hloLbl, hhiLbl, hcodeLbl, hsupLbl,
                hctLbl, hlblTgt⟩
            dsimp only [CodeAt, emit] at hcode
            rw [← hdepth, hgetLbl] at hcode
            dsimp only at hcode
            dsimp only [size, Ctx.toDepth] at hhi
            rw [listNatGet?_map_savedDepth, hgetLbl] at hhi
            dsimp only [Option.map] at hhi
            rw [← hdepth, ← emitJumpMoves_length vs.length infoLbl.savedDepth infoLbl.pc args]
              at hhi
            rw [hsd] at hcode hhi
            have hsdLe : vs_tgt.length ≤ vs.length := by
              rw [← hfv]; exact lsDepthOk_mem_le hls fTgt hfTgtMem
            have hbPos : 0 < size
                { depth := vs_tgt.length + ts.length, lbls := lbls_tgt.map (·.savedDepth) } b :=
              size_pos _ b
            have hjmp := reachIn_emitJumpMoves hwf h65 h32 s vs vs_tgt infoLbl.pc args vargs
              hcode hlo hhi hloLbl (by omega) hrel hrelTgt hsdLe hdepLe hlen heva
            rcases hjmp with ⟨frame', hr, hflen', hdep', hrel', hpres⟩
            let s' : AVM.State := { s with pc := infoLbl.pc, frame := frame' }
            let ctxTgt : Ctx :=
              { depth := vs_tgt.length + ts.length
                lbls := lbls_tgt
                fnTable := M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)
                ctTable := collectFnsCallTables (M.fns.map fnToTFlatFn) }
            have hlblTgt' : LblRel P (M.fns.map Fn.sig) info
                (M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs))
                (collectFnsCallTables (M.fns.map fnToTFlatFn)) ls_tgt ctxTgt.lbls := by
              dsimp only [ctxTgt]; rw [← hfnt, ← hct]; exact hlblTgt
            have hcodeLbl' : CodeAt P s'.pc ctxTgt b := by
              dsimp only [s', ctxTgt]; rw [← hfnt, ← hct]; exact hcodeLbl
            have hsim' := ih info ls_tgt (pushTup vargs vs_tgt) b m m' res ctxTgt s'
              hretc hretLen hwf h32 h65 hloLbl hhiLbl
              (by simp only [ctxTgt, pushTup_length]) (by rw [pushTup_length]; exact hdep') hflen'
              hmem hrel'
              (lsDepthOk_mono (by rw [pushTup_length]; exact Nat.le_add_right _ _) hlsTgt) hlblTgt'
              (fun f' hf' => envRel_of_agree (hallRel f' (hsubLs f' hf'))
                (by dsimp only [s']; omega)
                (fun idx hlt => hpres idx
                  (Nat.lt_of_lt_of_le hlt (lsDepthOk_mem_le hlsTgt f' hf'))))
              rfl rfl hcodeLbl' hsupLbl (by dsimp only [ctxTgt]; rw [← hct]; exact hctLbl) hinterp
            exact simCont_of_reachIn hr rfl hsim'
    | ret vs' =>
      dsimp only [interpFlat] at hinterp
      cases heva : evalArgs vs vs' with
      | none => rw [heva] at hinterp; cases hinterp
      | some rets =>
        rw [heva] at hinterp; simp only [InterpResult.ok.injEq] at hinterp
        rcases hinterp with ⟨rfl, rfl⟩
        dsimp only [CodeAt, emit] at hcode; rw [← hdepth] at hcode
        dsimp only [size] at hhi; rw [← emitRet_length vs.length vs'] at hhi; rw [← hmem]
        exact simCont_emitRet hwf h65 s vs vs' rets hcode hlo hhi hrel hdepLe hlen hretc hretLen
          heva
    | exit _ vs' =>
      dsimp only [interpFlat] at hinterp
      cases heva : evalArgs vs vs' <;> rw [heva] at hinterp <;> cases hinterp
    | hlt => simp [interpFlat] at hinterp
    | group bodies k =>
      dsimp only [interpFlat] at hinterp
      simp only [tflatFiSupported, Bool.and_eq_true] at hsup
      have hca := codeAt_group hcode
      let ctx' := groupInnerCtx s.pc ctx bodies k
      have hto : ctx'.toDepth =
          { depth := ctx.depth
            lbls := pushGroupDepths ctx.depth _ (ctx.lbls.map (·.savedDepth)) } :=
        groupInnerCtx_toDepth s.pc ctx bodies k
      have hszGrp : size ctx.toDepth (.group bodies k) =
          size ctx'.toDepth k + sizeBlocks ctx'.toDepth bodies := by
        dsimp only [size]; rw [hto]; rfl
      have hlbl' := lblRel_group (hfnt ▸ hct ▸ hlbl) hcode hlo hhi hdepth hdepLe hsup.1 hctIn.1
      rw [hfnt, hct] at hlbl'
      have hallRel' : ∀ f ∈ GroupFrame.ofTBlocks bodies vs :: ls, EnvRel f.vs s.frame := by
        intro f hf; rcases List.mem_cons.mp hf with rfl | hf; exact hrel; exact hallRel f hf
      exact ih info (GroupFrame.ofTBlocks bodies vs :: ls) vs k m m' res ctx' s
        hretc hretLen hwf h32 h65 hlo (by omega) hdepth hdepLe hlen hmem hrel
        ⟨Nat.le_refl _, hls⟩ hlbl' hallRel' hfnt hct hca.1 hsup.2 hctIn.2 hinterp

end LeanQbe.T.FastInterp
