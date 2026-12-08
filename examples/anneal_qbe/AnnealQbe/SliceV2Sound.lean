module

public import AnnealQbe.SliceV2Mem
meta import LeanQbe.T.Native.Std3Guard

/-!
# Profile v2 Slice-Kernel Compiler Soundness (`AnnealQbe.SliceV2Sound`)

End-to-end semantic soundness for `compileSliceProgV2`:
- `evalSliceLoad_wp` / `evalSliceStore_wp`: slice element load & store WP soundness over
  `Kraken.Mem 64` (dynamic `[i]` and constant `[c]` indices);
- `evalStatementV2_step_wp` / `compileTermV2_step_wp`: single-step statement & terminator WP;
- `compileBlockV2_sound`: strong induction on Anneal step count `N` over `.group` `Closed`;
- Main theorem **`compileSliceProgV2_sound`**:
  `compileSliceProgV2 p = .ok M → ModuleOk (annealEnvV2 p) M` (`<= std3`),
  plus **`annealSpecV2_of_wellFormed_not_diverges`** bridging Anneal's `WellFormedV2` +
  `¬ DivergesV2` into `annealEnvV2 p`.
-/

set_option autoImplicit false

namespace AnnealQbe

open Trusted.MirAst Trusted.MirSemantics LeanQbe.T

/-! ## 1. Block Lookup & Slice Load/Store Helpers -/

private theorem lookupRepLabel_closedV2 {Γ : Env} {locals : List ATy} {retTy : ATy}
    {Q : Post retTy.flatTys} {X : XPost} {m : Mem 64} {numBlocks : Nat}
    (JsAll : Tup Cont (List.replicate numBlocks (flatTysList locals))) :
    ∀ (bbs : List BasicBlock) (Js : Tup Cont (List.replicate bbs.length (flatTysList locals)))
      (bIdx : Nat) (bb : BasicBlock),
      Closed Γ Q X (compileBlocksV2 (retTy := retTy) JsAll bbs) Js →
      Trusted.MirSemantics.getElem? bbs bIdx = some bb →
      ∃ j, lookupRepLabel bbs.length Js bIdx = some j ∧
        ∀ env : AEnv QVal locals,
          wp Γ Q X (compileStmtsV2 (retTy := retTy) JsAll bb.terminator bb.statements
            (AEnv.unpack locals (vals (AEnv.pack env)))) m →
          j (vals (AEnv.pack env)) m
  | [], (), _, _, _, h => by cases h
  | bb0 :: rest, (j0, jsRest), 0, bb, hc, hget => by
    cases hget
    exact ⟨j0, rfl, fun env hwp => hc.1 (vals (AEnv.pack env)) m hwp⟩
  | _ :: rest, (_, jsRest), k + 1, bb, hc, hget =>
    lookupRepLabel_closedV2 JsAll rest jsRest k bb hc.2 hget

private theorem aenv_get?_implies_list_getElem? :
    ∀ (ls : List ATy) {e : AEnv QVal ls} {i : Nat} {a : ATy} {av : AVal QVal a},
      AEnv.get? e i = some ⟨a, av⟩ → ls[i]? = some a := by
  intro ls
  induction ls with
  | nil => intro e i a av h; cases e; cases h
  | cons x xs ih =>
    intro e i a av h
    rcases e with ⟨_, er⟩
    cases i with
    | zero => cases h; rfl
    | succ k => exact ih h

private theorem ite_error_eq_ok {α β : Type} {c : Bool} {e : α} {t : Except α β} {x : β}
    (h : (if c = true then Except.error e else t) = .ok x) : t = .ok x := by
  by_cases hc : c = true
  · rw [ite_eq_left hc] at h; cases h
  · rw [ite_eq_right hc] at h; exact h

private theorem constantIndexOffset_false_eq {len off minLen idxN : Nat}
    (h : constantIndexOffset len off minLen false = .ok idxN) : idxN = off := by
  unfold constantIndexOffset at h
  by_cases h1 : (!Nat.ble minLen len) = true
  · rw [ite_eq_left h1] at h; cases h
  · rw [ite_eq_right h1] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : (!Nat.blt off len) = true
    · rw [ite_eq_left h2] at h; cases h
    · rw [ite_eq_right h2] at h; cases h; rfl

private theorem evalSliceReadCore_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {layout : AllocLayout} {am : MemoryState} {km : Mem 64}
    (hmem : MemRefinesV2 layout am km)
    {sm : Mutability} {ew : IntWidth} {es : Bool} {eb : Nat}
    (heb : ew.byteSize = eb) (hcases : eb = 1 ∨ eb = 2 ∨ eb = 4 ∨ eb = 8)
    {sSlot : LocalSlot} {ptr len idxV : Arg QVal i64} {idx minLen : Nat}
    (hsRel : SlotRelV2 layout (.sliceRef sm ew es eb) sSlot (.sliceRef ptr len))
    (hidx : idxV.val = BitVec.ofNat 64 idx)
    {sl0 sl1 : List LocalSlot} {am1 : MemoryState} {val : MVal} {dstTy : ATy}
    (hev : ((match readDerefSliceV2 sl0 am (.slice (.int ew es)) sSlot
        [.constantIndex idx minLen false] with
      | .error k => .error k
      | .ok (srcTy, optVal, locals1, mem1) =>
        if !MirTy.beq srcTy dstTy.toMirTy then .error .unsupported
        else match optVal with | some v => .ok (v, locals1, mem1) | none => .error .undefined) :
        Except FaultKind (MVal × List LocalSlot × MemoryState)) =
      .ok (val, sl1, am1))
    {k : BitVec (8 * eb) → Expr QVal Cont rs}
    (hk : ∀ loaded : BitVec (8 * eb),
      ValRelV2 layout (.int ew es (8 * eb)) val (loaded, ()) →
      sl1 = sl0 → am1 = am → wp Γ Q X (k loaded) km) :
    wp Γ Q X (emitSliceAddr ptr eb idxV fun addr => .load (.bits (8 * eb)) addr k) km := by
  dsimp only [readDerefSliceV2] at hev
  cases sSlot with
  | dead | indirect _ | partialTuple _ | movedEnumDiscr _ =>
    dsimp only at hev; first | cases hev | cases hsRel
  | immediate sOpt =>
    cases sOpt with
    | none => dsimp only at hev; cases hev
    | some sMVal =>
      dsimp only [SlotRelV2, AValRelV2, ValRelV2, AVal.eval, AVal.toTup, vals] at hsRel
      rcases hsRel with ⟨sp, sulen, aid, base, rfl, haid, hlay, hptrEq, _⟩
      dsimp only [sliceElemAddrV2] at hev
      have hlt : layoutOfTyV2 (.int ew es) = some (intLayout ew) := rfl
      rw [hlt] at hev; dsimp only at hev
      cases hco : constantIndexOffset sulen.toNat idx minLen false with
      | error _ => rw [hco] at hev; cases hev
      | ok idxN =>
        rw [hco] at hev; dsimp only at hev
        have hidxN := constantIndexOffset_false_eq hco
        subst idxN
        have hpml : projectMemoryLayoutV2 (.int ew es) [] = .ok (.int ew es, 0) := rfl
        rw [hpml, haid] at hev; dsimp only at hev
        cases hfa : findAllocation aid am.allocations with
        | none => rw [hfa] at hev; cases hev
        | some a =>
          rw [hfa] at hev; dsimp only at hev
          by_cases hok : (!a.live ||
              !isInBounds a (sp.offsetBytes.toNat + idx * (intLayout ew).size)
              (intLayout ew).size ||
              !isAligned a (sp.offsetBytes.toNat + idx * (intLayout ew).size)
                (intLayout ew).alignLog2) = true
          · rw [ite_eq_left hok] at hev; cases hev
          · rw [ite_eq_right hok] at hev; dsimp only at hev
            rw [Nat.add_zero] at hev
            cases hli : loadIndirectV2 am (.int ew es)
                ⟨aid, sp.offsetBytes.toNat + idx * (intLayout ew).size⟩ with
            | error _ => rw [hli] at hev; cases hev
            | ok optLoaded =>
              rw [hli] at hev; dsimp only at hev
              by_cases hmb : (!MirTy.beq (.int ew es) dstTy.toMirTy) = true
              · rw [ite_eq_left hmb] at hev; cases hev
              · rw [ite_eq_right hmb] at hev
                cases optLoaded with
                | none => cases hev
                | some loadedV =>
                  simp only [Except.ok.injEq, Prod.mk.injEq] at hev
                  rcases hev with ⟨rfl, rfl, rfl⟩
                  have ⟨_, hsz⟩ := intWidth_bitWidth_eq_8_mul_byteSize ew eb heb hcases
                  rw [hsz] at hli
                  obtain ⟨loadedBV, hloadVal, hrelBV⟩ :=
                    memRefinesV2_loadVal hmem heb hcases hlay hli
                  refine emitSliceAddr_wp hptrEq hidx (fun addr haddr => ?_)
                  dsimp only [wp]
                  rw [haddr, hloadVal]
                  exact ⟨loadedBV, rfl, hk loadedBV hrelBV rfl rfl⟩

private theorem evalSliceWriteCore_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {layout : AllocLayout} {locals : List ATy}
    (hwfLocs : ∀ a, a ∈ locals → a.wf)
    {slots : List LocalSlot} {am am' : MemoryState} {cm : CallerMemory} {km : Mem 64}
    {env : AEnv QVal locals}
    (henv : EnvRelV2 layout locals slots env)
    (hmem : MemRefinesV2 layout am km)
    (hcm : CallerIdsInMem cm am)
    {ew : IntWidth} {es : Bool} {eb : Nat}
    (heb : ew.byteSize = eb) (hcases : eb = 1 ∨ eb = 2 ∨ eb = 4 ∨ eb = 8)
    {dSlot : LocalSlot} {ptr len idxV : Arg QVal i64} {idx minLen : Nat}
    (hdRel : SlotRelV2 layout (.sliceRef .mut ew es eb) dSlot (.sliceRef ptr len))
    (hidx : idxV.val = BitVec.ofNat 64 idx)
    {dstMirTy : MirTy} {opnd : Operand} (hsupp : opndSupportedV2 opnd = true)
    {sl2 : List LocalSlot}
    (hresWrite : ∀ resPtr,
      (match dSlot with
      | .dead | .partialTuple _ | .movedEnumDiscr _ => Except.error FaultKind.undefined
      | .immediate optVal => Except.ok optVal
      | .indirect mplace => loadIndirectV2 am (.ref .mut (.slice (.int ew es))) mplace) =
      resPtr →
      ((match resPtr with
      | .error k => .error k
      | .ok none => .error .undefined
      | .ok (some (.slicePtr p len)) =>
        match sliceElemAddrV2 am (.int ew es) p len.toNat [.constantIndex idx minLen false] with
        | .error k => .error k
        | .ok (leafTy, aid, off) =>
          if !MirTy.beq leafTy dstMirTy then .error .unsupported
          else
            match evalRvalueV2 (locals.map ATy.toMirTy) slots am dstMirTy (.use opnd) with
            | .error k => .error k
            | .ok (val, sl1, am1) =>
              writePlaceDestV2 sl1 am1 (.derefSlice leafTy aid off) dstMirTy val
      | .ok (some _) => .error .unsupported) : Except FaultKind (List LocalSlot × MemoryState)) =
      .ok (sl2, am'))
    {k expr : Expr QVal Cont rs}
    (hexpr : ∀ (vArg : Arg QVal (.bits (8 * eb))),
      evalOperandAVal env opnd = some ⟨.int ew es (8 * eb), .int vArg⟩ →
      expr = emitSliceAddr ptr eb idxV fun addr => .store vArg addr k)
    (hk : ∀ km', EnvRelV2 layout locals sl2 env → MemRefinesV2 layout am' km' →
      CallerIdsInMem cm am' → wp Γ Q X k km') :
    wp Γ Q X expr km := by
  have hstep := hresWrite _ rfl
  cases dSlot with
  | dead | indirect _ | partialTuple _ | movedEnumDiscr _ =>
    first | cases hstep | cases hdRel
  | immediate dOpt =>
    cases dOpt with
    | none => cases hstep
    | some dMVal =>
      dsimp only [SlotRelV2, AValRelV2, ValRelV2, AVal.eval, AVal.toTup, vals] at hdRel
      rcases hdRel with ⟨dp, dulen, aid, base, rfl, haid, hlay, hptrEq, _⟩
      dsimp only [sliceElemAddrV2] at hstep
      have hlt : layoutOfTyV2 (.int ew es) = some (intLayout ew) := rfl
      rw [hlt] at hstep; dsimp only at hstep
      cases hco : constantIndexOffset dulen.toNat idx minLen false with
      | error _ => rw [hco] at hstep; cases hstep
      | ok idxN =>
        rw [hco] at hstep; dsimp only at hstep
        have hidxN := constantIndexOffset_false_eq hco
        subst idxN
        have hpml : projectMemoryLayoutV2 (.int ew es) [] = .ok (.int ew es, 0) := rfl
        rw [hpml, haid] at hstep; dsimp only at hstep
        cases hfa : findAllocation aid am.allocations with
        | none => rw [hfa] at hstep; cases hstep
        | some a =>
          rw [hfa] at hstep; dsimp only at hstep
          by_cases hok : (!a.live ||
              !isInBounds a (dp.offsetBytes.toNat + idx * (intLayout ew).size)
              (intLayout ew).size ||
              !isAligned a (dp.offsetBytes.toNat + idx * (intLayout ew).size)
                (intLayout ew).alignLog2) = true
          · rw [ite_eq_left hok] at hstep; cases hstep
          · rw [ite_eq_right hok] at hstep; dsimp only at hstep
            rw [Nat.add_zero] at hstep
            by_cases hmb : (!MirTy.beq (.int ew es) dstMirTy) = true
            · rw [ite_eq_left hmb] at hstep; cases hstep
            · rw [ite_eq_right hmb] at hstep
              have hmbT : MirTy.beq (.int ew es) dstMirTy = true := by
                cases h : MirTy.beq (.int ew es) dstMirTy
                · simp [h] at hmb
                · rfl
              have hdmEq : dstMirTy = .int ew es := by
                cases dstMirTy <;> simp [MirTy.beq, ← intWidthEq_eq_beq, intWidthEq_iff] at hmbT
                rcases hmbT with ⟨rfl, rfl⟩; rfl
              subst hdmEq
              dsimp only [evalRvalueV2] at hstep
              cases hs : evalOperandToSlotV2 (locals.map ATy.toMirTy) slots am opnd with
              | error _ => rw [hs] at hstep; cases hstep
              | ok tup =>
                rcases tup with ⟨vMirTy, optV, sl1, am1⟩
                rw [hs] at hstep; dsimp only at hstep
                by_cases hvb : (!MirTy.beq vMirTy (.int ew es)) = true
                · rw [ite_eq_left hvb] at hstep; cases hstep
                · rw [ite_eq_right hvb] at hstep
                  have hvbT : MirTy.beq vMirTy (.int ew es) = true := by
                    cases h : MirTy.beq vMirTy (.int ew es)
                    · simp [h] at hvb
                    · rfl
                  cases optV with
                  | none => cases hstep
                  | some v0 =>
                    dsimp only [writePlaceDestV2] at hstep
                    by_cases hchk : (!checkValV2 v0 (.int ew es)) = true
                    · rw [ite_eq_left hchk] at hstep; cases hstep
                    · rw [ite_eq_right hchk] at hstep
                      cases hfa1 : findAllocation aid am1.allocations with
                      | none => rw [hfa1] at hstep; cases hstep
                      | some a1 =>
                        rw [hfa1] at hstep; dsimp only at hstep
                        by_cases hlv1 : (!a1.live) = true
                        · rw [ite_eq_left hlv1] at hstep; cases hstep
                        · rw [ite_eq_right hlv1] at hstep
                          cases hsi : storeIndirectV2 am1 (.int ew es)
                              ⟨aid, dp.offsetBytes.toNat + idx * (intLayout ew).size⟩ v0 with
                          | error _ => rw [hsi] at hstep; cases hstep
                          | ok am2 =>
                            rw [hsi] at hstep
                            simp only [Except.ok.injEq, Prod.mk.injEq] at hstep
                            rcases hstep with ⟨rfl, rfl⟩
                            obtain ⟨va, vav, hvawf, hvtm, hevO, hvrel, henv1, ham1⟩ :=
                              evalOperandAVal_soundV2 hwfLocs henv hsupp hs
                            subst ham1
                            have ⟨hbw, hsz⟩ := intWidth_bitWidth_eq_8_mul_byteSize ew eb heb hcases
                            have hewWf : (ATy.int ew es (8 * eb)).wf := ⟨hbw, by omega⟩
                            have hvaEq : va = .int ew es (8 * eb) :=
                              aty_eq_of_mirTy_beq hvawf hewWf (hvtm ▸ hvbT)
                            subst hvaEq
                            cases vav with
                            | int vArg =>
                              rw [hexpr vArg hevO]
                              rw [hsz] at hsi
                              obtain ⟨hso, hmem'⟩ :=
                                memRefinesV2_storeMem hmem heb hcases hlay (hvrel v0 rfl) hsi
                              have hcm' := callerIdsInMem_of_store hcm hsi
                              refine emitSliceAddr_wp hptrEq hidx (fun addr haddr => ?_)
                              dsimp only [wp]
                              rw [haddr]
                              exact ⟨hso, hk _ henv1 hmem' hcm'⟩

/-! ## 2. Statement & Terminator WP Soundness -/

private theorem evalSliceStoreStmt_wp {Γ : Env} {retTy : ATy} {Q : Post retTy.flatTys} {X : XPost}
    {layout : AllocLayout} {pb : ParsedBodyV2}
    (hlocalsM : pb.body.locals = pb.locals.map ATy.toMirTy)
    (hwfLocs : ∀ a, a ∈ pb.locals → a.wf)
    {Js : Tup Cont (List.replicate pb.body.basicBlocks.length (flatTysList pb.locals))}
    {term : TerminatorKind} {dst : Place} {rv : Rvalue} {rest : List StatementKind}
    (hpe : ¬ dst.projection.isEmpty = true)
    (hsupp : (match matchSlicePlace pb.locals dst, rv with
      | some (.mut, _, _, _, _), .use o => opndSupportedV2 o
      | _, _ => false) = true)
    {frame : FrameState} {am am' : MemoryState} {cm : CallerMemory} {km : Mem 64}
    {env : AEnv QVal pb.locals}
    (henv : EnvRelV2 layout pb.locals frame.locals env)
    (hmem : MemRefinesV2 layout am km)
    (hcm : CallerIdsInMem cm am)
    {s' : State}
    (hstep : evalStatementV2 pb.body frame am cm (.assign dst rv) = .step s')
    (hcont : ∀ env' km' sl',
      s' = {
        frames := [{ frame with stmtIdx := frame.stmtIdx + 1, locals := sl' }],
        callerMem := cm, mem := am'
      } →
      EnvRelV2 layout pb.locals sl' env' →
      MemRefinesV2 layout am' km' →
      CallerIdsInMem cm am' →
      wp Γ Q X (compileStmtsV2 (retTy := retTy) Js term rest env') km')
    (hs'mem : s'.mem = am') :
    wp Γ Q X (compileStmtsV2 (retTy := retTy) Js term (.assign dst rv :: rest) env) km := by
  have ⟨opnd, hrv⟩ : ∃ opnd, rv = .use opnd := by
    cases rv <;> first | exact ⟨_, rfl⟩ |
      (cases hms : matchSlicePlace pb.locals dst with
       | none => rw [hms] at hsupp; cases hsupp
       | some tup =>
         rcases tup with ⟨dm0, _, _, _, _⟩; rw [hms] at hsupp; cases dm0 <;> cases hsupp)
  subst hrv
  dsimp only [evalStatementV2] at hstep; rw [hlocalsM] at hstep
  dsimp only [compileStmtsV2]
  rw [ite_eq_right hpe]
  have hdg := envRelV2_get? dst.localId henv
  cases hdg1 : Trusted.MirSemantics.getElem? (pb.locals.map ATy.toMirTy) dst.localId <;>
  cases hdg2 : Trusted.MirSemantics.getElem? frame.locals dst.localId <;>
  cases hdg3 : AEnv.get? env dst.localId <;>
  simp only [hdg1, hdg2, hdg3] at hdg <;>
  first | (cases hdg; done) | skip
  · unfold matchSlicePlace at hsupp
    have hnoneL : pb.locals[dst.localId]? = none := by
      have hgo : ∀ {ls : List ATy} {i : Nat},
          Trusted.MirSemantics.getElem? (ls.map ATy.toMirTy) i = none → ls[i]? = none := by
        intro ls i
        induction ls generalizing i with
        | nil => intro _; rfl
        | cons _ _ ih => cases i with | zero => intro h; cases h | succ k => exact ih
      exact hgo hdg1
    rw [hnoneL] at hsupp; cases hsupp
  · rename_i dMirTy dSlot dPair
    rcases dPair with ⟨dTy, dVal⟩; rcases hdg with ⟨rfl, hdMem, hdRel⟩
    unfold matchSlicePlace at hsupp
    rw [aenv_get?_implies_list_getElem? _ hdg3] at hsupp
    cases dVal with
    | sliceRef ptr len =>
      rename_i dm ew es eb
      have ⟨heb, hcases⟩ := hwfLocs (.sliceRef dm ew es eb) hdMem
      dsimp only [asSliceRef]
      cases hproj : dst.projection with
      | nil => rw [hproj] at hpe; exact absurd rfl hpe
      | cons pr0 prRest =>
        cases pr0 <;> try (rw [hproj] at hsupp; cases hsupp)
        cases prRest with
        | nil => rw [hproj] at hsupp; cases hsupp
        | cons pr1 prRest2 =>
          cases prRest2 with
          | cons _ _ => rw [hproj] at hsupp; simp at hsupp
          | nil =>
            cases dm with
            | shared =>
              rw [hproj] at hsupp
              cases pr1 with
              | index iL =>
                dsimp only at hsupp
                cases hli : pb.locals[iL]? with
                | none => rw [hli] at hsupp; cases hsupp
                | some a =>
                  rw [hli] at hsupp
                  cases a with
                  | int w s n =>
                    cases w <;> cases s <;> try cases hsupp
                    by_cases h64 : n = 64 <;> simp [h64] at hsupp
                  | _ => cases hsupp
              | constantIndex _ _ fe => cases fe <;> cases hsupp
              | _ => cases hsupp
            | «mut» =>
                cases hpst : placeStaticTyV2 (pb.locals.map ATy.toMirTy) dst with
                | none => rw [hpst] at hstep; cases hstep
                | some dstMirTy =>
                  rw [hpst] at hstep; dsimp only at hstep
                  cases pr1 with
                  | index idxLoc =>
                    rw [hproj] at hsupp; dsimp only at hsupp
                    have hig := envRelV2_get? idxLoc henv
                    cases hi1 : Trusted.MirSemantics.getElem?
                        (pb.locals.map ATy.toMirTy) idxLoc <;>
                    cases hi2 : Trusted.MirSemantics.getElem? frame.locals idxLoc <;>
                    cases hi3 : AEnv.get? env idxLoc <;>
                    simp only [hi1, hi2, hi3] at hig <;>
                    first | (cases hig; done) | skip
                    · have hnoneI : pb.locals[idxLoc]? = none := by
                        have hgo : ∀ {ls : List ATy} {i : Nat},
                            Trusted.MirSemantics.getElem? (ls.map ATy.toMirTy) i = none →
                            ls[i]? = none := by
                          intro ls i
                          induction ls generalizing i with
                          | nil => intro _; rfl
                          | cons _ _ ih =>
                            cases i with | zero => intro h; cases h | succ k => exact ih
                        exact hgo hi1
                      rw [hnoneI] at hsupp; cases hsupp
                    · rename_i iMirTy iSlot iPair
                      rcases iPair with ⟨iTy, iVal⟩; rcases hig with ⟨rfl, _, hiRel⟩
                      rw [aenv_get?_implies_list_getElem? _ hi3] at hsupp
                      cases iVal with
                      | @int iw is in_ idxV =>
                        cases iw <;> try cases hsupp
                        cases is <;> try cases hsupp
                        by_cases h64 : in_ = 64
                        · subst h64
                          try dsimp only at hsupp
                          unfold resolvePlaceDestV2 at hstep
                          rw [hproj] at hstep
                          dsimp only [resolveIndexProjsV2, readIndexLocalV2,
                            consResolvedProjV2] at hstep
                          rw [hi1, hi2] at hstep
                          cases iSlot with
                          | dead | indirect _ | partialTuple _ | movedEnumDiscr _ =>
                            first | cases hstep | cases hiRel
                          | immediate iOpt =>
                            cases iOpt with
                            | none => cases hstep
                            | some iMVal =>
                              dsimp only [SlotRelV2, AValRelV2, ValRelV2, ValRelV1,
                                AVal.eval, AVal.toTup, vals] at hiRel
                              rcases hiRel with ⟨isv, rfl, hisw, hiss, _, hidxEq⟩
                              dsimp only [ATy.toMirTy] at hstep
                              rw [hisw, hiss] at hstep
                              dsimp only [IntWidth.beq, ATy.toMirTy] at hstep
                              simp only [Bool.not_false, Bool.and_self, ↓reduceIte] at hstep
                              rw [hdg1, hdg2] at hstep
                              cases dSlot with
                              | dead => dsimp only at hstep; cases hstep
                              | indirect _ | partialTuple _ | movedEnumDiscr _ =>
                                exact False.elim hdRel
                              | immediate dOpt =>
                                dsimp only [ATy.toMirTy, isUnsizedTy, Mutability.beq] at hstep
                                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
                                dsimp only [parseSliceProj]
                                rw [hi3]; dsimp only [asUsize]; rw [dite_eq_left rfl]
                                have hstepCore : ∃ sl2,
                                    s' = {
                                      frames := [{ frame with
                                        stmtIdx := frame.stmtIdx + 1, locals := sl2 }],
                                      callerMem := cm, mem := am'
                                    } ∧
                                    ∀ resPtr,
                                    (match LocalSlot.immediate dOpt with
                                     | .dead | .partialTuple _ | .movedEnumDiscr _ =>
                                       Except.error FaultKind.undefined
                                     | .immediate optVal => Except.ok optVal
                                     | .indirect mplace =>
                                       loadIndirectV2 am (.ref .mut (.slice (.int ew es)))
                                         mplace) = resPtr →
                                    ((match resPtr with
                                    | .error k => .error k
                                    | .ok none => .error .undefined
                                    | .ok (some (.slicePtr p len)) =>
                                      match sliceElemAddrV2 am (.int ew es) p len.toNat
                                          [.constantIndex isv.bits.toNat (isv.bits.toNat + 1)
                                            false] with
                                      | .error k => .error k
                                      | .ok (leafTy, aid, off) =>
                                        if !MirTy.beq leafTy dstMirTy then .error .unsupported
                                        else
                                          match evalRvalueV2 (pb.locals.map ATy.toMirTy)
                                              frame.locals am dstMirTy (.use opnd) with
                                          | .error k => .error k
                                          | .ok (val, sl1, am1) =>
                                            writePlaceDestV2 sl1 am1 (.derefSlice leafTy aid off)
                                              dstMirTy val
                                    | .ok (some _) => .error .unsupported) :
                                      Except FaultKind (List LocalSlot × MemoryState)) =
                                      .ok (sl2, am') := by
                                  cases dOpt with
                                  | none => cases hstep
                                  | some pv =>
                                    cases pv <;> try cases hstep
                                    rename_i p len0
                                    dsimp only at hstep
                                    cases hse : sliceElemAddrV2 am (.int ew es) p len0.toNat
                                        [.constantIndex isv.bits.toNat (isv.bits.toNat + 1)
                                          false] with
                                    | error _ => rw [hse] at hstep; cases hstep
                                    | ok tse =>
                                      rcases tse with ⟨leafTy, aid, off⟩
                                      rw [hse] at hstep; dsimp only at hstep
                                      by_cases hmb : (!MirTy.beq leafTy dstMirTy) = true
                                      · rw [ite_eq_left hmb] at hstep; cases hstep
                                      · rw [ite_eq_right hmb] at hstep
                                        cases hev : evalRvalueV2 (pb.locals.map ATy.toMirTy)
                                            frame.locals am dstMirTy (.use opnd) with
                                        | error _ => rw [hev] at hstep; cases hstep
                                        | ok rvt =>
                                          rcases rvt with ⟨val, sl1, am1⟩
                                          rw [hev] at hstep; dsimp only at hstep
                                          cases hw : writePlaceDestV2 sl1 am1
                                              (.derefSlice leafTy aid off) dstMirTy val with
                                          | error _ => rw [hw] at hstep; cases hstep
                                          | ok wt =>
                                            rcases wt with ⟨sl2, am2⟩
                                            rw [hw] at hstep; dsimp only at hstep
                                            cases hch : checkAssignCopyHazardV2
                                                (pb.locals.map ATy.toMirTy) frame.locals am
                                                (.derefSlice leafTy aid off) dstMirTy
                                                (.use opnd) with
                                            | error _ => rw [hch] at hstep; cases hstep
                                            | ok _ =>
                                              rw [hch] at hstep; cases hstep
                                              dsimp only at hs'mem; subst hs'mem
                                              refine ⟨sl2, rfl, fun resPtr hrp => ?_⟩
                                              rw [← hrp]; dsimp only
                                              rw [hse]; dsimp only
                                              rw [ite_eq_right hmb]
                                              exact hw
                                rcases hstepCore with ⟨sl2, hs'Eq, hcore⟩
                                exact evalSliceWriteCore_wp hwfLocs henv hmem hcm heb hcases hdRel
                                  hidxEq hsupp hcore
                                  (fun vArg hevO => by
                                    rw [hevO]; dsimp only
                                    rw [dite_eq_left (ATy.beq_iff.mpr rfl)]; rfl)
                                  (fun km' henv' hmem' hcm' => hcont env km' sl2 hs'Eq
                                    henv' hmem' hcm')
                        · split at hsupp <;> simp_all
                      | _ => cases hsupp
                  | constantIndex off minLen fromEnd =>
                    cases fromEnd with
                    | true => rw [hproj] at hsupp; dsimp only at hsupp; cases hsupp
                    | false =>
                      rw [hproj] at hsupp; dsimp only at hsupp
                      unfold resolvePlaceDestV2 at hstep
                      rw [hproj] at hstep
                      dsimp only [resolveIndexProjsV2, consResolvedProjV2] at hstep
                      rw [hdg1, hdg2] at hstep
                      cases dSlot with
                      | dead => dsimp only at hstep; cases hstep
                      | indirect _ | partialTuple _ | movedEnumDiscr _ => exact False.elim hdRel
                      | immediate dOpt =>
                        dsimp only [ATy.toMirTy, isUnsizedTy, Mutability.beq] at hstep
                        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
                        dsimp only [parseSliceProj]
                        have hstepCore : ∃ sl2,
                            s' = {
                              frames := [{ frame with
                                stmtIdx := frame.stmtIdx + 1, locals := sl2 }],
                              callerMem := cm, mem := am'
                            } ∧
                            ∀ resPtr,
                            (match LocalSlot.immediate dOpt with
                             | .dead | .partialTuple _ | .movedEnumDiscr _ =>
                               Except.error FaultKind.undefined
                             | .immediate optVal => Except.ok optVal
                             | .indirect mplace =>
                               loadIndirectV2 am (.ref .mut (.slice (.int ew es))) mplace) =
                              resPtr →
                            ((match resPtr with
                            | .error k => .error k
                            | .ok none => .error .undefined
                            | .ok (some (.slicePtr p len)) =>
                              match sliceElemAddrV2 am (.int ew es) p len.toNat
                                  [.constantIndex off minLen false] with
                              | .error k => .error k
                              | .ok (leafTy, aid, off') =>
                                if !MirTy.beq leafTy dstMirTy then .error .unsupported
                                else
                                  match evalRvalueV2 (pb.locals.map ATy.toMirTy)
                                      frame.locals am dstMirTy (.use opnd) with
                                  | .error k => .error k
                                  | .ok (val, sl1, am1) =>
                                    writePlaceDestV2 sl1 am1 (.derefSlice leafTy aid off')
                                      dstMirTy val
                            | .ok (some _) => .error .unsupported) :
                              Except FaultKind (List LocalSlot × MemoryState)) =
                              .ok (sl2, am') := by
                          cases dOpt with
                          | none => cases hstep
                          | some pv =>
                            cases pv <;> try cases hstep
                            rename_i p len0
                            dsimp only at hstep
                            cases hse : sliceElemAddrV2 am (.int ew es) p len0.toNat
                                [.constantIndex off minLen false] with
                            | error _ => rw [hse] at hstep; cases hstep
                            | ok tse =>
                              rcases tse with ⟨leafTy, aid, off'⟩
                              rw [hse] at hstep; dsimp only at hstep
                              by_cases hmb : (!MirTy.beq leafTy dstMirTy) = true
                              · rw [ite_eq_left hmb] at hstep; cases hstep
                              · rw [ite_eq_right hmb] at hstep
                                cases hev : evalRvalueV2 (pb.locals.map ATy.toMirTy)
                                    frame.locals am dstMirTy (.use opnd) with
                                | error _ => rw [hev] at hstep; cases hstep
                                | ok rvt =>
                                  rcases rvt with ⟨val, sl1, am1⟩
                                  rw [hev] at hstep; dsimp only at hstep
                                  cases hw : writePlaceDestV2 sl1 am1
                                      (.derefSlice leafTy aid off') dstMirTy val with
                                  | error _ => rw [hw] at hstep; cases hstep
                                  | ok wt =>
                                    rcases wt with ⟨sl2, am2⟩
                                    rw [hw] at hstep; dsimp only at hstep
                                    cases hch : checkAssignCopyHazardV2
                                        (pb.locals.map ATy.toMirTy) frame.locals am
                                        (.derefSlice leafTy aid off') dstMirTy (.use opnd) with
                                    | error _ => rw [hch] at hstep; cases hstep
                                    | ok _ =>
                                      rw [hch] at hstep; cases hstep
                                      dsimp only at hs'mem; subst hs'mem
                                      refine ⟨sl2, rfl, fun resPtr hrp => ?_⟩
                                      rw [← hrp]; dsimp only
                                      rw [hse]; dsimp only
                                      rw [ite_eq_right hmb]
                                      exact hw
                        rcases hstepCore with ⟨sl2, hs'Eq, hcore⟩
                        exact evalSliceWriteCore_wp (idxV := .imm (BitVec.ofNat 64 off))
                          hwfLocs henv hmem hcm heb hcases hdRel rfl hsupp hcore
                          (fun vArg hevO => by
                            rw [hevO]; dsimp only
                            rw [dite_eq_left (ATy.beq_iff.mpr rfl)]; rfl)
                          (fun km' henv' hmem' hcm' => hcont env km' sl2 hs'Eq
                            henv' hmem' hcm')
                  | _ => rw [hproj] at hsupp; cases hsupp
    | _ => cases hsupp

private theorem evalStatementV2_step_wp {Γ : Env} {retTy : ATy} {Q : Post retTy.flatTys} {X : XPost}
    {layout : AllocLayout} {pb : ParsedBodyV2}
    (hlocalsM : pb.body.locals = pb.locals.map ATy.toMirTy)
    (hwfLocs : ∀ a, a ∈ pb.locals → a.wf)
    {Js : Tup Cont (List.replicate pb.body.basicBlocks.length (flatTysList pb.locals))}
    {term : TerminatorKind} {stmt : StatementKind} {rest : List StatementKind}
    (hsupp : stmtSupportedV2 pb.locals stmt = true)
    {frame : FrameState} {am am' : MemoryState} {cm : CallerMemory} {km : Mem 64}
    {env : AEnv QVal pb.locals}
    (henv : EnvRelV2 layout pb.locals frame.locals env)
    (hmem : MemRefinesV2 layout am km)
    (hcm : CallerIdsInMem cm am)
    {s' : State}
    (hstep : evalStatementV2 pb.body frame am cm stmt = .step s')
    (hcont : ∀ env' km' sl',
      s' = {
        frames := [{ frame with stmtIdx := frame.stmtIdx + 1, locals := sl' }],
        callerMem := cm, mem := am'
      } →
      EnvRelV2 layout pb.locals sl' env' →
      MemRefinesV2 layout am' km' →
      CallerIdsInMem cm am' →
      wp Γ Q X (compileStmtsV2 (retTy := retTy) Js term rest env') km')
    (hs'mem : s'.mem = am') :
    wp Γ Q X (compileStmtsV2 (retTy := retTy) Js term (stmt :: rest) env) km := by
  cases stmt with
  | nop =>
    dsimp only [evalStatementV2] at hstep; cases hstep
    dsimp only at hs'mem; subst hs'mem
    exact hcont env km frame.locals rfl henv hmem hcm
  | storageLive locId =>
    dsimp only [evalStatementV2] at hstep; rw [hlocalsM] at hstep
    have hg := envRelV2_get? locId henv
    cases h1 : Trusted.MirSemantics.getElem? (pb.locals.map ATy.toMirTy) locId <;>
    cases h2 : Trusted.MirSemantics.getElem? frame.locals locId <;>
    cases h3 : AEnv.get? env locId <;>
    simp only [h1, h2, h3] at hg hstep <;>
    first | (cases hstep; done) | (cases hg; done) | skip
    rename_i ty s pair
    rcases pair with ⟨a, av⟩; rcases hg with ⟨rfl, hamem, hsrel⟩
    cases hset : Trusted.MirSemantics.setElem? frame.locals locId (liveUninitSlot a.toMirTy) with
    | none => rw [hset] at hstep; cases hstep
    | some locals1 =>
      rw [hset] at hstep; dsimp only at hstep
      have hdealloc : deallocateLocal am s = .ok am := by cases s <;> first | rfl | cases hsrel
      rw [hdealloc] at hstep; cases hstep; dsimp only at hs'mem; subst hs'mem
      refine hcont env km locals1 rfl ?_ hmem hcm
      refine envRelV2_deinit_slot locId henv hset (fun a' av' hg' => ?_)
      rw [h3] at hg'; cases hg'
      exact slotRelV2_liveUninit (hwfLocs a hamem) av
  | storageDead locId =>
    dsimp only [evalStatementV2] at hstep
    by_cases h0 : Nat.beq locId 0 = true
    · rw [ite_eq_left h0] at hstep; cases hstep
    · rw [ite_eq_right h0] at hstep
      have hg := envRelV2_get? locId henv
      cases h1 : Trusted.MirSemantics.getElem? (pb.locals.map ATy.toMirTy) locId <;>
      cases h2 : Trusted.MirSemantics.getElem? frame.locals locId <;>
      cases h3 : AEnv.get? env locId <;>
      simp only [h1, h2, h3] at hg hstep <;>
      first | (cases hstep; done) | (cases hg; done) | skip
      rename_i ty s pair
      rcases pair with ⟨a, av⟩; rcases hg with ⟨rfl, _, hsrel⟩
      cases hset : Trusted.MirSemantics.setElem? frame.locals locId .dead with
      | none => rw [hset] at hstep; cases hstep
      | some locals1 =>
        rw [hset] at hstep; dsimp only at hstep
        have hdealloc : deallocateLocal am s = .ok am := by cases s <;> first | rfl | cases hsrel
        rw [hdealloc] at hstep; cases hstep; dsimp only at hs'mem; subst hs'mem
        refine hcont env km locals1 rfl ?_ hmem hcm
        exact envRelV2_deinit_slot locId henv hset (fun _ _ _ => trivial)
  | placeMention _ | unsupported => cases hsupp
  | assign dst rv =>
    dsimp only [stmtSupportedV2] at hsupp
    by_cases hpe : dst.projection.isEmpty = true
    · -- Unprojected local assignment `dst = rv`
      dsimp only [evalStatementV2] at hstep; rw [hlocalsM] at hstep
      have hdstEmpty : dst.projection = [] := List.isEmpty_iff.mp hpe
      simp only [hpe, ↓reduceIte] at hsupp
      have hg := envRelV2_get? dst.localId henv
      cases h1 : Trusted.MirSemantics.getElem? (pb.locals.map ATy.toMirTy) dst.localId <;>
      cases h2 : Trusted.MirSemantics.getElem? frame.locals dst.localId <;>
      cases h3 : AEnv.get? env dst.localId <;>
      simp only [h1, h2, h3] at hg <;>
      first | (cases hg; done) | skip
      · -- `none, none, none`
        have hpst : placeStaticTyV2 (pb.locals.map ATy.toMirTy) dst = none := by
          unfold placeStaticTyV2; rw [h1, hdstEmpty]
        rw [hpst] at hstep; cases hstep
      · rename_i ty s pair
        rcases pair with ⟨dstTy, dv⟩; rcases hg with ⟨rfl, hdstMem, _⟩
        have hdwf := hwfLocs dstTy hdstMem
        rw [aenv_get?_implies_list_getElem? _ h3] at hsupp
        have hpst : placeStaticTyV2 (pb.locals.map ATy.toMirTy) dst = some dstTy.toMirTy := by
          unfold placeStaticTyV2; rw [h1, hdstEmpty]
        have hres : resolvePlaceDestV2 (pb.locals.map ATy.toMirTy) frame.locals am dst
            dstTy.toMirTy = .ok (.local dst.localId) := by
          unfold resolvePlaceDestV2; rw [hdstEmpty]
        rw [hpst] at hstep; dsimp only at hstep; rw [hres] at hstep; dsimp only at hstep
        cases hev : evalRvalueV2 (pb.locals.map ATy.toMirTy) frame.locals am dstTy.toMirTy rv with
        | error _ => rw [hev] at hstep; cases hstep
        | ok rvtup =>
          rcases rvtup with ⟨val, sl1, am1⟩
          rw [hev] at hstep; dsimp only at hstep
          cases hw : writePlaceDestV2 sl1 am1 (.local dst.localId) dstTy.toMirTy val with
          | error _ => rw [hw] at hstep; cases hstep
          | ok wtup =>
            rcases wtup with ⟨sl2, am2⟩
            rw [hw] at hstep; dsimp only at hstep
            cases hch : checkAssignCopyHazardV2 (pb.locals.map ATy.toMirTy) frame.locals am
                (.local dst.localId) dstTy.toMirTy rv with
            | error _ => rw [hch] at hstep; cases hstep
            | ok _ =>
              rw [hch] at hstep; cases hstep; dsimp only at hs'mem; subst hs'mem
              unfold writePlaceDestV2 at hw
              by_cases hchk : checkValV2 val dstTy.toMirTy = true
              · simp only [hchk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hw
                have hwriteLocal : ∀ (henv1 : EnvRelV2 layout pb.locals sl1 env)
                    (av' : AVal QVal dstTy), AValRelV2 layout dstTy val av' →
                    ∃ env', AEnv.set? env dst.localId dstTy av' = some env' ∧
                      EnvRelV2 layout pb.locals sl2 env' ∧ am2 = am1 := by
                  intro henv1 av' hav'
                  have hg1 := envRelV2_get? dst.localId henv1
                  rw [h1, h3] at hg1
                  cases h2' : Trusted.MirSemantics.getElem? sl1 dst.localId with
                  | none => rw [h2'] at hg1; cases hg1
                  | some s1 =>
                    rw [h2'] at hg1 hw
                    cases s1 with
                    | dead | indirect _ | partialTuple _ | movedEnumDiscr _ =>
                      first | cases hw | cases hg1.2.2
                    | immediate _ =>
                      dsimp only at hw
                      cases hset2 : Trusted.MirSemantics.setElem? sl1 dst.localId
                          (.immediate (some val)) with
                      | none => rw [hset2] at hw; cases hw
                      | some sl2' =>
                        rw [hset2] at hw
                        simp only [Except.ok.injEq, Prod.mk.injEq] at hw
                        rcases hw with ⟨rfl, rfl⟩
                        obtain ⟨env', hsetE, henv2⟩ :=
                          envRelV2_set? dst.localId henv1 hset2 h3 av' hav'
                        exact ⟨env', hsetE, henv2, rfl⟩
                have hfb : ∀ (rv' : Rvalue) (k : AVal QVal dstTy → Expr QVal Cont retTy.flatTys),
                    (match rv' with
                     | .use o => opndSupportedV2 o
                     | .binaryOp _ l r => opndSupportedV2 l && opndSupportedV2 r
                     | .unaryOp .not o | .unaryOp .neg o => opndSupportedV2 o
                     | .cast .intToInt o castTy =>
                       opndSupportedV2 o &&
                         match ATy.ofMirTy castTy with | some a => a.isV1 | none => false
                     | .discriminant p => p.projection.isEmpty
                     | _ => false) = true →
                    evalRvalueV2 (pb.locals.map ATy.toMirTy) frame.locals am dstTy.toMirTy rv' =
                      .ok (val, sl1, am1) →
                    (∀ av' env', AEnv.set? env dst.localId dstTy av' = some env' →
                      k av' = compileStmtsV2 (retTy := retTy) Js term rest env') →
                    wp Γ Q X (compileRvalueV1 env dstTy rv' k) km := by
                  intro rv' k hrv' hev' hk
                  have ⟨_, henv1, ham1⟩ := compileRvalueV2_fallback_wp (Γ := Γ) (rs := [])
                    (Q := fun _ _ => True) (X := X) (km := km) (rv := rv') (k := fun _ => .ret ())
                    hwfLocs henv hdwf hrv' hev' hchk (fun _ _ => trivial)
                  exact (compileRvalueV2_fallback_wp (rv := rv') (k := k)
                    hwfLocs henv hdwf hrv' hev' hchk
                    (fun av' hav' => by
                      obtain ⟨env', hsetE, henv2, ham2⟩ := hwriteLocal henv1 av' hav'
                      rw [hk av' env' hsetE]
                      exact hcont env' km sl2 rfl henv2
                        (ham2 ▸ ham1 ▸ hmem) (ham2 ▸ ham1 ▸ hcm))).1
                dsimp only [compileStmtsV2]
                rw [ite_eq_left hpe, h3]; dsimp only
                cases rv with
                | use opnd =>
                  cases opnd with
                  | copy src =>
                    dsimp only at hsupp ⊢
                    by_cases hsp : src.projection.isEmpty = true
                    · simp only [hsp, ↓reduceIte]
                      exact hfb (.use (.copy src)) _ hsp hev (fun _ _ h => by rw [h])
                    · -- Slice element read `(*src)[i]` or `(*src)[c]`
                      simp only [hsp, Bool.false_eq_true, ↓reduceIte] at hsupp ⊢
                      have hsg := envRelV2_get? src.localId henv
                      cases hsg1 : Trusted.MirSemantics.getElem? (pb.locals.map ATy.toMirTy)
                          src.localId <;>
                      cases hsg2 : Trusted.MirSemantics.getElem? frame.locals src.localId <;>
                      cases hsg3 : AEnv.get? env src.localId <;>
                      simp only [hsg1, hsg2, hsg3] at hsg <;>
                      first | (cases hsg; done) | skip
                      · unfold matchSlicePlace at hsupp
                        have hnoneL : pb.locals[src.localId]? = none := by
                          have hlen := congrArg List.length hlocalsM
                          have hgo : ∀ {ls : List ATy} {i : Nat},
                              Trusted.MirSemantics.getElem? (ls.map ATy.toMirTy) i = none →
                              ls[i]? = none := by
                            intro ls i
                            induction ls generalizing i with
                            | nil => intro _; rfl
                            | cons _ _ ih =>
                              cases i with | zero => intro h; cases h | succ k => exact ih
                          exact hgo hsg1
                        rw [hnoneL] at hsupp; cases hsupp
                      · rename_i sMirTy sSlot sPair
                        rcases sPair with ⟨sTy, sVal⟩; rcases hsg with ⟨rfl, hsMem, hsRel⟩
                        unfold matchSlicePlace at hsupp
                        rw [aenv_get?_implies_list_getElem? _ hsg3] at hsupp
                        cases sVal with
                        | sliceRef ptr len =>
                          rename_i sm ew es eb
                          have ⟨heb, hcases⟩ := hwfLocs (.sliceRef sm ew es eb) hsMem
                          dsimp only [asSliceRef]
                          cases hproj : src.projection with
                          | nil => rw [hproj] at hsp; exact absurd rfl hsp
                          | cons pr0 prRest =>
                            cases pr0 <;>
                              try (rw [hproj] at hsupp; dsimp only at hsupp; cases hsupp)
                            cases prRest with
                            | nil => rw [hproj] at hsupp; dsimp only at hsupp; cases hsupp
                            | cons pr1 prRest2 =>
                              cases prRest2 with
                              | cons _ _ => rw [hproj] at hsupp; simp at hsupp
                              | nil =>
                                cases pr1 with
                                | index idxLoc =>
                                  rw [hproj] at hsupp; dsimp only at hsupp
                                  have hig := envRelV2_get? idxLoc henv
                                  cases hi1 : Trusted.MirSemantics.getElem?
                                      (pb.locals.map ATy.toMirTy) idxLoc <;>
                                  cases hi2 : Trusted.MirSemantics.getElem? frame.locals idxLoc <;>
                                  cases hi3 : AEnv.get? env idxLoc <;>
                                  simp only [hi1, hi2, hi3] at hig <;>
                                  first | (cases hig; done) | skip
                                  · have hnoneI : pb.locals[idxLoc]? = none := by
                                      have hgo : ∀ {ls : List ATy} {i : Nat},
                                          Trusted.MirSemantics.getElem? (ls.map ATy.toMirTy) i =
                                            none → ls[i]? = none := by
                                        intro ls i
                                        induction ls generalizing i with
                                        | nil => intro _; rfl
                                        | cons _ _ ih =>
                                          cases i with
                                          | zero => intro h; cases h
                                          | succ k => exact ih
                                      exact hgo hi1
                                    rw [hnoneI] at hsupp; cases hsupp
                                  · rename_i iMirTy iSlot iPair
                                    rcases iPair with ⟨iTy, iVal⟩; rcases hig with ⟨rfl, _, hiRel⟩
                                    rw [aenv_get?_implies_list_getElem? _ hi3] at hsupp
                                    cases iVal with
                                    | @int iw is in_ idxV =>
                                      cases iw <;> try cases hsupp
                                      cases is <;> try cases hsupp
                                      by_cases h64 : in_ = 64
                                      · subst h64
                                        have hdstEq : dstTy = .int ew es (8 * eb) :=
                                          ATy.beq_iff.mp hsupp
                                        subst hdstEq
                                        dsimp only [evalRvalueV2, evalOperandToSlotV2,
                                          readPlaceV2] at hev
                                        rw [hsg1, hsg2, hproj] at hev
                                        cases sSlot with
                                        | dead => dsimp only at hev; cases hev
                                        | indirect _ | partialTuple _ | movedEnumDiscr _ =>
                                          exact False.elim hsRel
                                        | immediate sOpt =>
                                          dsimp only [List.isEmpty, resolveIndexProjsV2,
                                            readIndexLocalV2, ATy.toMirTy] at hev
                                          simp only [Bool.not_false, Bool.false_eq_true,
                                            ↓reduceIte] at hev
                                          rw [hi1, hi2] at hev
                                          cases iSlot with
                                          | dead | indirect _ | partialTuple _ | movedEnumDiscr _ =>
                                            first | cases hev | cases hiRel
                                          | immediate iOpt =>
                                            cases iOpt with
                                            | none => cases hev
                                            | some iMVal =>
                                              dsimp only [SlotRelV2, AValRelV2, ValRelV2, ValRelV1,
                                                AVal.eval, AVal.toTup, vals] at hiRel
                                              rcases hiRel with ⟨isv, rfl, hisw, hiss, _, hidxEq⟩
                                              dsimp only [ATy.toMirTy] at hev
                                              rw [hisw, hiss] at hev
                                              dsimp only [IntWidth.beq, consResolvedProjV2,
                                                readDerefProjectedV2, isUnsizedTy] at hev
                                              simp only [Bool.not_false, Bool.and_self,
                                                ↓reduceIte] at hev
                                              dsimp only [parseSliceProj]
                                              rw [hi3]; dsimp only [asUsize]
                                              rw [dite_eq_left rfl]; dsimp only
                                              rw [dite_eq_left (ATy.beq_iff.mpr rfl)]
                                              refine evalSliceReadCore_wp
                                                (dstTy := .int ew es (8 * eb)) hmem heb hcases
                                                hsRel hidxEq hev (fun loaded hrelBV hsl ham => ?_)
                                              rw [hsl, ham] at hwriteLocal
                                              obtain ⟨env', hsetE, henv2, ham2⟩ :=
                                                hwriteLocal henv (.int (.var loaded)) hrelBV
                                              rw [hsetE]
                                              exact hcont env' km sl2 rfl henv2
                                                (ham2 ▸ hmem) (ham2 ▸ hcm)
                                      · split at hsupp <;> simp_all
                                    | _ => cases hsupp
                                | constantIndex off minLen fromEnd =>
                                  cases fromEnd with
                                  | true => rw [hproj] at hsupp; dsimp only at hsupp; cases hsupp
                                  | false =>
                                    rw [hproj] at hsupp; dsimp only at hsupp
                                    have hdstEq : dstTy = .int ew es (8 * eb) :=
                                      ATy.beq_iff.mp hsupp
                                    subst hdstEq
                                    dsimp only [evalRvalueV2, evalOperandToSlotV2,
                                      readPlaceV2] at hev
                                    rw [hsg1, hsg2, hproj] at hev
                                    cases sSlot with
                                    | dead => dsimp only at hev; cases hev
                                    | indirect _ | partialTuple _ | movedEnumDiscr _ =>
                                      exact False.elim hsRel
                                    | immediate sOpt =>
                                      dsimp only [List.isEmpty, resolveIndexProjsV2,
                                        consResolvedProjV2, readDerefProjectedV2, isUnsizedTy,
                                        ATy.toMirTy] at hev
                                      simp only [Bool.not_false, Bool.false_eq_true,
                                        ↓reduceIte] at hev
                                      dsimp only [parseSliceProj]
                                      rw [dite_eq_left (ATy.beq_iff.mpr rfl)]
                                      refine evalSliceReadCore_wp
                                        (idxV := .imm (BitVec.ofNat 64 off))
                                        (dstTy := .int ew es (8 * eb)) hmem heb hcases hsRel
                                        rfl hev (fun loaded hrelBV hsl ham => ?_)
                                      rw [hsl, ham] at hwriteLocal
                                      obtain ⟨env', hsetE, henv2, ham2⟩ :=
                                        hwriteLocal henv (.int (.var loaded)) hrelBV
                                      rw [hsetE]
                                      exact hcont env' km sl2 rfl henv2 (ham2 ▸ hmem)
                                        (ham2 ▸ hcm)
                                | _ => rw [hproj] at hsupp; dsimp only at hsupp; cases hsupp
                        | _ => cases hsupp
                  | move opndP =>
                    dsimp only at hsupp ⊢
                    exact hfb (.use (.move opndP)) _ hsupp hev (fun _ _ h => by rw [h])
                  | constant opndC =>
                    dsimp only at hsupp ⊢
                    exact hfb (.use (.constant opndC)) _ hsupp hev (fun _ _ h => by rw [h])
                | unaryOp uop opnd =>
                  cases uop with
                  | ptrMetadata =>
                    dsimp only at hsupp ⊢
                    have hopndS : opndSupportedV2 opnd = true := by
                      cases opnd with
                      | copy p | move p => simp only [Bool.and_eq_true] at hsupp; exact hsupp.1
                      | constant _ => cases hsupp
                    dsimp only [evalRvalueV2] at hev
                    cases hs : evalOperandToSlotV2 (pb.locals.map ATy.toMirTy) frame.locals am
                        opnd with
                    | error _ => rw [hs] at hev; cases hev
                    | ok tup =>
                      rcases tup with ⟨srcTy, optV, sl1', am1'⟩
                      rw [hs] at hev
                      cases optV with
                      | none => cases hev
                      | some sv0 =>
                        obtain ⟨a, av, _, htm, hevO, hrel, henv1, ham1⟩ :=
                          evalOperandAVal_soundV2 hwfLocs henv hopndS hs
                        cases av with
                        | @sliceRef sm ew es eb ptr len =>
                          rw [htm] at hev; dsimp only at hev
                          rw [show (ATy.sliceRef sm ew es eb).toMirTy =
                            .ref sm (.slice (.int ew es)) from rfl] at hev
                          have hrelS := hrel sv0 rfl
                          dsimp only [AValRelV2, ValRelV2, AVal.eval, AVal.toTup, vals] at hrelS
                          rcases hrelS with ⟨sp, sulen, aid, base, rfl, _, _, _, hlenEq⟩
                          dsimp only at hev
                          by_cases hmb : (!MirTy.beq dstTy.toMirTy (.int .isize false)) = true
                          · rw [ite_eq_left hmb] at hev; cases hev
                          · rw [ite_eq_right hmb] at hev
                            cases hrvV : refValidInMem am1' sm (.slice (.int ew es))
                                (.slicePtr sp sulen) with
                            | error _ => rw [hrvV] at hev; cases hev
                            | ok _ =>
                              rw [hrvV] at hev
                              simp only [Except.ok.injEq, Prod.mk.injEq] at hev
                              rcases hev with ⟨rfl, rfl, rfl⟩
                              have hdstEq : dstTy = .int .isize false 64 := by
                                cases opnd with
                                | copy p | move p =>
                                  simp only [Bool.and_eq_true] at hsupp
                                  have hpE : p.projection = [] := List.isEmpty_iff.mp hsupp.1
                                  dsimp only [evalOperandAVal] at hevO
                                  rw [hpE, List.isEmpty_nil, ite_eq_left rfl] at hevO
                                  rw [aenv_get?_implies_list_getElem? _ hevO] at hsupp
                                  exact ATy.beq_iff.mp hsupp.2
                                | constant _ => cases hsupp
                              subst hdstEq
                              rw [hevO]; dsimp only [asSliceRef]
                              rw [dite_eq_left (ATy.beq_iff.mpr rfl)]
                              have hrelLen : AValRelV2 layout (.int .isize false 64)
                                  (.scalar ⟨.isize, false,
                                    truncateBits .isize (BitVec.ofNat 128 sulen.toNat)⟩)
                                  (.int len) := by
                                dsimp only [AValRelV2, ValRelV2, ValRelV1, AVal.eval, AVal.toTup,
                                  vals]
                                have hlt64 : sulen.toNat < 2 ^ 64 := sulen.toFin.isLt
                                have hlt128 : sulen.toNat < 2 ^ 128 := by omega
                                have htr : truncateBits .isize (BitVec.ofNat 128 sulen.toNat) =
                                    BitVec.ofNat 128 sulen.toNat := by
                                  apply BitVec.eq_of_toNat_eq
                                  rw [truncateBits_toNat (n := 64) (by decide)
                                    (by omega) (by omega),
                                    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt128,
                                    Nat.mod_eq_of_lt hlt64]
                                refine ⟨_, rfl, rfl, rfl, ?_, ?_⟩
                                · unfold ScalarVal.wf; rw [htr, htr]; exact beq_self_eq_true _
                                · rw [htr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt128]
                                  exact hlenEq
                              obtain ⟨env', hsetE, henv2, ham2⟩ :=
                                hwriteLocal henv1 (.int len) hrelLen
                              rw [hsetE]
                              exact hcont env' km sl2 rfl henv2 (ham2 ▸ ham1 ▸ hmem)
                                (ham2 ▸ ham1 ▸ hcm)
                        | _ =>
                          rw [htm] at hev; dsimp only [ATy.toMirTy] at hev; cases hev
                  | not =>
                    dsimp only at hsupp ⊢
                    exact hfb (.unaryOp .not opnd) _ hsupp hev (fun _ _ h => by rw [h])
                  | neg =>
                    dsimp only at hsupp ⊢
                    exact hfb (.unaryOp .neg opnd) _ hsupp hev (fun _ _ h => by rw [h])
                | binaryOp bop bl br =>
                  dsimp only at hsupp ⊢
                  exact hfb (.binaryOp bop bl br) _ hsupp hev (fun _ _ h => by rw [h])
                | cast ck cop cty =>
                  cases ck with
                  | intToInt =>
                    dsimp only at hsupp ⊢
                    exact hfb (.cast .intToInt cop cty) _ hsupp hev (fun _ _ h => by rw [h])
                  | _ => cases hsupp
                | discriminant dp =>
                  dsimp only at hsupp ⊢
                  exact hfb (.discriminant dp) _ hsupp hev (fun _ _ h => by rw [h])
                | _ => cases hsupp
              · simp only [hchk, Bool.not_false, ↓reduceIte] at hw; cases hw
    · -- Mutable slice element write `(*dst)[i] = v` or `(*dst)[c] = v`
      simp only [hpe, Bool.false_eq_true, ↓reduceIte] at hsupp
      exact evalSliceStoreStmt_wp hlocalsM hwfLocs hpe hsupp henv hmem hcm hstep hcont hs'mem

private theorem evalPrimitiveOperandV2_preserves_env {layout : AllocLayout} {locals : List ATy}
    (hwfLocs : ∀ a, a ∈ locals → a.wf)
    {slots sl1 : List LocalSlot} {am am1 : MemoryState}
    {env : AEnv QVal locals} (henv : EnvRelV2 layout locals slots env)
    {cond : Operand} (hsupp : opndSupportedV2 cond = true) {cv : MVal}
    (hp : evalPrimitiveOperandV2 (locals.map ATy.toMirTy) slots am cond = .ok (cv, sl1, am1)) :
    EnvRelV2 layout locals sl1 env ∧ am1 = am := by
  dsimp only [evalPrimitiveOperandV2] at hp
  cases hs : evalOperandToSlotV2 (locals.map ATy.toMirTy) slots am cond with
  | error _ => rw [hs] at hp; cases hp
  | ok t0 =>
    rcases t0 with ⟨ty0, opt0, sl0, am0⟩
    rw [hs] at hp; dsimp only at hp
    by_cases hpr : (!isPrimitiveReadableTy ty0) = true
    · rw [ite_eq_left hpr] at hp; cases hp
    · rw [ite_eq_right hpr] at hp
      cases opt0 with
      | none => cases hp
      | some _ =>
        simp only [Except.ok.injEq, Prod.mk.injEq] at hp
        rcases hp with ⟨_, rfl, rfl⟩
        obtain ⟨_, _, _, _, _, _, henv1, ham1⟩ := evalOperandAVal_soundV2 hwfLocs henv hsupp hs
        exact ⟨henv1, ham1⟩

private theorem compileCoreSliceLen_wp {p : Program} {pb : ParsedBodyV2}
    (hpb : Trusted.MirSemantics.getElem? p.bodies pb.defId = some pb.body)
    (hlocalsM : pb.body.locals = pb.locals.map ATy.toMirTy)
    (hwfLocs : ∀ a, a ∈ pb.locals → a.wf)
    {Γ : Env} {Q : Post pb.retTy.flatTys} {X : XPost} {layout : AllocLayout}
    {Js : Tup Cont (List.replicate pb.body.basicBlocks.length (flatTysList pb.locals))}
    {cm retCm : CallerMemory} {retVal : MVal}
    {N bIdx : Nat} {bb : BasicBlock}
    {opnd : Operand} {dst : Place} {tgt : BasicBlockId} {uw : UnwindAction}
    {slots : List LocalSlot} {am : MemoryState} {km : Mem 64}
    {env : AEnv QVal pb.locals}
    (hbb : Trusted.MirSemantics.getElem? pb.body.basicBlocks bIdx = some bb)
    (hterm : bb.terminator = .coreCall .sliceLen [opnd] dst (some tgt) uw)
    (htermSupp : termSupportedV2 pb.locals (.coreCall .sliceLen [opnd] dst (some tgt) uw) = true)
    (henv : EnvRelV2 layout pb.locals slots env)
    (hmem : MemRefinesV2 layout am km)
    (hcm : CallerIdsInMem cm am)
    (hrun : runDetStepsV2 p {
      frames := [{
        defId := pb.defId, blockIdx := bIdx, stmtIdx := bb.statements.length, locals := slots
      }],
      callerMem := cm, mem := am
    } N = .done (.returned ⟨retVal, retCm⟩))
    (hjump : ∀ (tgt : BasicBlockId) (sl1 : List LocalSlot) (am1 : MemoryState)
      (km1 : Mem 64) (env1 : AEnv QVal pb.locals) (N' : Nat),
      N' < N →
      EnvRelV2 layout pb.locals sl1 env1 →
      MemRefinesV2 layout am1 km1 →
      CallerIdsInMem cm am1 →
      runDetStepsV2 p {
        frames := [{ defId := pb.defId, blockIdx := tgt, stmtIdx := 0, locals := sl1 }]
        callerMem := cm, mem := am1
      } N' = .done (.returned ⟨retVal, retCm⟩) →
      wp Γ Q X (jumpBlock (rs := pb.retTy.flatTys) Js tgt env1) km1) :
    wp Γ Q X (compileStmtsV2 (retTy := pb.retTy) Js
      (.coreCall .sliceLen [opnd] dst (some tgt) uw) [] env) km := by
  have hnone := getElem?_length_none bb.statements
  dsimp only [termSupportedV2] at htermSupp
  simp only [Bool.and_eq_true] at htermSupp
  rcases htermSupp with ⟨hdstEmptyB, hdstMatch⟩
  have hdstEmpty : dst.projection = [] := List.isEmpty_iff.mp hdstEmptyB
  have hopndSupp : opndSupportedV2 opnd = true := by
    cases h1 : pb.locals[dst.localId]? <;> rw [h1] at hdstMatch
    · cases hdstMatch
    · rename_i dTy0
      cases dTy0 <;> try cases hdstMatch
      rename_i dw0 ds0 dn0
      cases dw0 <;> try cases hdstMatch
      cases ds0 <;> try cases hdstMatch
      by_cases h64 : dn0 = 64
      · subst h64
        cases opnd with
        | copy p | move p => simp only [Bool.and_eq_true] at hdstMatch; exact hdstMatch.1
        | constant _ => cases hdstMatch
      · split at hdstMatch <;> simp_all
  have hcorePanicNotRet : ∀ a b c d,
      evalCorePanicAbort a b c d ≠ .done (.returned ⟨retVal, retCm⟩) := by
    intro a b c d h
    unfold evalCorePanicAbort at h
    cases a <;> cases d <;> cases b <;> cases h
  cases N with
  | zero =>
    dsimp only [runDetStepsV2, evalStepV2, activeFrameBody] at hrun
    rw [hpb] at hrun; dsimp only at hrun; rw [hbb] at hrun; dsimp only at hrun
    rw [hnone, Nat.beq_refl, ite_eq_left rfl, hterm] at hrun
    dsimp only [evalTerminatorV2] at hrun; rw [hterm] at hrun; dsimp only at hrun
    by_cases hbad : (!dst.projection.isEmpty ||
        !coreCallOperandsAdmittedV2 slots .sliceLen [opnd] dst) = true
    · rw [ite_eq_left hbad] at hrun; cases hrun
    · rw [ite_eq_right hbad] at hrun
      cases hg : Trusted.MirSemantics.getElem? pb.body.locals dst.localId with
      | none => rw [hg] at hrun; cases hrun
      | some dMirTy =>
        rw [hg] at hrun; dsimp only at hrun
        cases ha : evalArgOperandsV2 pb.body.locals slots am [opnd] with
        | error _ => rw [ha] at hrun; cases hrun
        | ok ta =>
          rcases ta with ⟨targs, sl1, am1⟩; rw [ha] at hrun; dsimp only at hrun
          cases hl1 : Trusted.MirSemantics.getElem? sl1 dst.localId with
          | none => rw [hl1] at hrun; cases hrun
          | some s1 =>
            rw [hl1] at hrun; cases s1 with
            | dead => cases hrun
            | _ =>
              cases ho : execCoreCallOpWithMemOutcome am1 .sliceLen targs dMirTy with
              | fault _ => rw [ho] at hrun; cases hrun
              | panicked => rw [ho] at hrun; exact absurd hrun (hcorePanicNotRet _ _ _ _)
              | ok rv am2 =>
                rw [ho] at hrun; dsimp only at hrun
                cases hw : writePlaceV2 pb.body.locals sl1 am2 dst dMirTy rv with
                | error _ => rw [hw] at hrun; cases hrun
                | ok _ => rw [hw] at hrun; cases hrun
  | succ N' =>
    dsimp only [runDetStepsV2, evalStepV2, activeFrameBody] at hrun
    rw [hpb] at hrun; dsimp only at hrun; rw [hbb] at hrun; dsimp only at hrun
    rw [hnone, Nat.beq_refl, ite_eq_left rfl, hterm] at hrun
    dsimp only [evalTerminatorV2] at hrun; rw [hterm, hlocalsM] at hrun; dsimp only at hrun
    by_cases hbad : (!dst.projection.isEmpty ||
        !coreCallOperandsAdmittedV2 slots .sliceLen [opnd] dst) = true
    · rw [ite_eq_left hbad] at hrun; cases hrun
    · rw [ite_eq_right hbad] at hrun
      cases hdstG : Trusted.MirSemantics.getElem? (pb.locals.map ATy.toMirTy) dst.localId with
      | none => rw [hdstG] at hrun; cases hrun
      | some dMirTy =>
        rw [hdstG] at hrun; dsimp only [evalArgOperandsV2] at hrun
        cases hs : evalOperandToSlotV2 (pb.locals.map ATy.toMirTy) slots am opnd with
        | error _ => rw [hs] at hrun; cases hrun
        | ok tup =>
          rcases tup with ⟨sMirTy, optS, sl1, am1⟩
          rw [hs] at hrun
          cases optS with
          | none => cases hrun
          | some sv0 =>
            dsimp only at hrun
            cases hloc1 : Trusted.MirSemantics.getElem? sl1 dst.localId with
            | none => rw [hloc1] at hrun; cases hrun
            | some s1 =>
              rw [hloc1] at hrun
              cases s1 with
              | dead => cases hrun
              | _ =>
                dsimp only at hrun
                obtain ⟨sa, sav, _, hstm, hevO, hsRel, henv1, ham1⟩ :=
                  evalOperandAVal_soundV2 hwfLocs henv hopndSupp hs
                cases sav with
                | @sliceRef sm ew es eb ptr len =>
                  have hsRel0 := hsRel sv0 rfl
                  dsimp only [AValRelV2, ValRelV2, AVal.eval, AVal.toTup, vals] at hsRel0
                  rcases hsRel0 with ⟨sp, sulen, aid, base, rfl, _, _, _, hlenEq⟩
                  rw [hstm] at hrun
                  dsimp only [ATy.toMirTy, execCoreCallOpWithMemOutcome, execAllocCoreCallOutcome,
                    execAllocCoreCallInfallible, execCoreCallWithMemOutcome, execCoreCallOp] at hrun
                  by_cases hdmNe : (!MirTy.beq dMirTy (.int .isize false)) = true
                  · rw [ite_eq_left hdmNe] at hrun; cases hrun
                  · rw [ite_eq_right hdmNe] at hrun
                    have hdmEq : dMirTy = .int .isize false := by
                      have hbeq : MirTy.beq dMirTy (.int .isize false) = true := by
                        cases h : MirTy.beq dMirTy (.int .isize false)
                        · simp [h] at hdmNe
                        · rfl
                      cases dMirTy <;> simp [MirTy.beq, ← intWidthEq_eq_beq,
                        intWidthEq_iff] at hbeq
                      rcases hbeq with ⟨rfl, rfl⟩; rfl
                    subst hdmEq
                    cases hrv : refValidInMem am1 sm (.slice (.int ew es))
                        (.slicePtr sp sulen) with
                    | error _ => rw [hrv] at hrun; cases hrun
                    | ok _ =>
                      rw [hrv] at hrun; dsimp only at hrun
                      dsimp only [writePlaceV2, resolvePlaceDestV2] at hrun
                      rw [hdstEmpty] at hrun; dsimp only [writePlaceDestV2] at hrun
                      by_cases hchk : (!checkValV2 (.scalar ⟨.isize, false,
                          truncateBits .isize (BitVec.ofNat 128 sulen.toNat)⟩)
                          (.int .isize false)) = true
                      · rw [ite_eq_left hchk] at hrun; cases hrun
                      · rw [ite_eq_right hchk] at hrun
                        rw [hloc1] at hrun; dsimp only at hrun
                        have hgd := envRelV2_get? dst.localId henv1
                        rw [hdstG, hloc1] at hgd
                        cases hdg3 : AEnv.get? env dst.localId with
                        | none => rw [hdg3] at hgd; cases hgd
                        | some dPair =>
                          rw [hdg3] at hgd
                          rcases dPair with ⟨dTy, dVal⟩
                          rcases hgd with ⟨hdtm, hdMem, hdSlotRel⟩
                          have hdTyEq : dTy = .int .isize false 64 := by
                            have hdwf := hwfLocs dTy hdMem
                            cases dTy <;> cases hdtm
                            rcases hdwf with ⟨hbw, _⟩
                            have : _ = 64 := hbw.symm
                            subst this; rfl
                          subst hdTyEq
                          first
                          | exact False.elim hdSlotRel
                          | (cases hset2 : Trusted.MirSemantics.setElem? sl1 dst.localId
                                 (.immediate (some (.scalar ⟨.isize, false,
                                   truncateBits .isize (BitVec.ofNat 128 sulen.toNat)⟩))) with
                             | none => rw [hset2] at hrun; cases hrun
                             | some sl2 =>
                               rw [hset2] at hrun
                               dsimp only [jumpToBlock, attachCallers] at hrun
                               have hrelLen : AValRelV2 layout (.int .isize false 64)
                                   (.scalar ⟨.isize, false,
                                     truncateBits .isize (BitVec.ofNat 128 sulen.toNat)⟩)
                                   (.int len) := by
                                 dsimp only [AValRelV2, ValRelV2, ValRelV1, AVal.eval, AVal.toTup,
                                   vals]
                                 have hlt64 : sulen.toNat < 2 ^ 64 := sulen.toFin.isLt
                                 have hlt128 : sulen.toNat < 2 ^ 128 := by omega
                                 have htr : truncateBits .isize (BitVec.ofNat 128 sulen.toNat) =
                                     BitVec.ofNat 128 sulen.toNat := by
                                   apply BitVec.eq_of_toNat_eq
                                   rw [truncateBits_toNat (n := 64) (by decide) (by omega)
                                     (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt128,
                                     Nat.mod_eq_of_lt hlt64]
                                 refine ⟨_, rfl, rfl, rfl, ?_, ?_⟩
                                 · unfold ScalarVal.wf; rw [htr, htr]; exact beq_self_eq_true _
                                 · rw [htr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt128]
                                   exact hlenEq
                               obtain ⟨env', hsetE, henv2⟩ :=
                                 envRelV2_set? dst.localId henv1 hset2 hdg3 (.int len) hrelLen
                               dsimp only [compileStmtsV2]
                               rw [hdstEmptyB]
                               rw [hevO]; dsimp only [asSliceRef]
                               rw [hsetE]
                               exact hjump tgt sl2 am1 km env' N' (Nat.lt_succ_self N') henv2
                                 (ham1 ▸ hmem) (ham1 ▸ hcm) hrun)
                | _ =>
                  rw [hstm] at hrun
                  dsimp only [ATy.toMirTy, execCoreCallOpWithMemOutcome, execAllocCoreCallOutcome,
                    execAllocCoreCallInfallible, execCoreCallWithMemOutcome, execCoreCallOp] at hrun
                  cases hrun

private theorem compileTermV2_step_wp {p : Program} {pb : ParsedBodyV2}
    (hpb : Trusted.MirSemantics.getElem? p.bodies pb.defId = some pb.body)
    (hlocalsM : pb.body.locals = pb.locals.map ATy.toMirTy)
    (hwfLocs : ∀ a, a ∈ pb.locals → a.wf)
    {Γ : Env} {Q : Post pb.retTy.flatTys} {X : XPost} {layout : AllocLayout}
    {Js : Tup Cont (List.replicate pb.body.basicBlocks.length (flatTysList pb.locals))}
    {cm retCm : CallerMemory} {retVal : MVal}
    (hpost : ∀ km1 retTup,
      ValRelV2 layout pb.retTy retVal retTup →
      (∀ a ∈ retCm.allocations, AllocRefines layout a km1) →
      Q retTup km1)
    {N bIdx : Nat} {bb : BasicBlock}
    {slots : List LocalSlot} {am : MemoryState} {km : Mem 64}
    {env : AEnv QVal pb.locals}
    (hbb : Trusted.MirSemantics.getElem? pb.body.basicBlocks bIdx = some bb)
    (hnc : bb.cleanup = false)
    (htermSupp : termSupportedV2 pb.locals bb.terminator = true)
    (henv : EnvRelV2 layout pb.locals slots env)
    (hmem : MemRefinesV2 layout am km)
    (hcm : CallerIdsInMem cm am)
    (hrun : runDetStepsV2 p {
      frames := [{
        defId := pb.defId, blockIdx := bIdx, stmtIdx := bb.statements.length, locals := slots
      }],
      callerMem := cm, mem := am
    } N = .done (.returned ⟨retVal, retCm⟩))
    (hjump : ∀ (tgt : BasicBlockId) (sl1 : List LocalSlot) (am1 : MemoryState)
      (km1 : Mem 64) (env1 : AEnv QVal pb.locals) (N' : Nat),
      N' < N →
      EnvRelV2 layout pb.locals sl1 env1 →
      MemRefinesV2 layout am1 km1 →
      CallerIdsInMem cm am1 →
      runDetStepsV2 p {
        frames := [{ defId := pb.defId, blockIdx := tgt, stmtIdx := 0, locals := sl1 }]
        callerMem := cm, mem := am1
      } N' = .done (.returned ⟨retVal, retCm⟩) →
      wp Γ Q X (jumpBlock (rs := pb.retTy.flatTys) Js tgt env1) km1) :
    wp Γ Q X (compileStmtsV2 (retTy := pb.retTy) Js bb.terminator [] env) km := by
  have hnone := getElem?_length_none bb.statements
  cases hterm : bb.terminator with
  | goto tgt =>
    cases N with
    | zero =>
      dsimp only [runDetStepsV2, evalStepV2, activeFrameBody] at hrun
      rw [hpb] at hrun; dsimp only at hrun; rw [hbb] at hrun; dsimp only at hrun
      rw [hnone, Nat.beq_refl, ite_eq_left rfl, hterm] at hrun
      dsimp only [evalTerminatorV2] at hrun; rw [hterm] at hrun
      dsimp only [jumpToBlock, attachCallers] at hrun; cases hrun
    | succ N' =>
      dsimp only [runDetStepsV2, evalStepV2, activeFrameBody] at hrun
      rw [hpb] at hrun; dsimp only at hrun; rw [hbb] at hrun; dsimp only at hrun
      rw [hnone, Nat.beq_refl, ite_eq_left rfl, hterm] at hrun
      dsimp only [evalTerminatorV2] at hrun; rw [hterm] at hrun
      dsimp only [jumpToBlock, attachCallers] at hrun
      exact hjump tgt slots am km env N' (Nat.lt_succ_self N') henv hmem hcm hrun
  | return_ =>
    have hstepRet : evalTerminatorV2 pb.body bb
        { defId := pb.defId, blockIdx := bIdx, stmtIdx := bb.statements.length, locals := slots }
        am cm p.panicStrategy p.hasLocalPanicHandler p.overflowChecks =
        .done (.returned ⟨retVal, retCm⟩) := by
      cases N with
      | zero =>
        dsimp only [runDetStepsV2, evalStepV2, activeFrameBody] at hrun
        rw [hpb] at hrun; dsimp only at hrun; rw [hbb] at hrun; dsimp only at hrun
        rw [hnone, Nat.beq_refl, ite_eq_left rfl, hterm] at hrun; exact hrun
      | succ _ =>
        dsimp only [runDetStepsV2, evalStepV2, activeFrameBody] at hrun
        rw [hpb] at hrun; dsimp only at hrun; rw [hbb] at hrun; dsimp only at hrun
        rw [hnone, Nat.beq_refl, ite_eq_left rfl, hterm] at hrun
        cases hrt : evalTerminatorV2 pb.body bb
            { defId := pb.defId, blockIdx := bIdx, stmtIdx := bb.statements.length,
              locals := slots }
            am cm p.panicStrategy p.hasLocalPanicHandler p.overflowChecks with
        | step next =>
          dsimp only [evalTerminatorV2] at hrt; rw [hterm, hnc] at hrt
          simp only [Bool.false_eq_true, ↓reduceIte] at hrt
          cases h1 : Trusted.MirSemantics.getElem? pb.body.locals 0 with
          | none => rw [h1] at hrt; cases hrt
          | some rTy0 =>
            rw [h1] at hrt
            cases h2 : Trusted.MirSemantics.getElem? slots 0 with
            | none => rw [h2] at hrt; cases hrt
            | some s0 =>
              rw [h2] at hrt; dsimp only at hrt
              have hfin : ∀ (rv0 : MVal),
                  (if hasEscapingRodataPtr cm am rTy0 rv0 then .fault .unsupported
                   else if !refsStayInCallerMem cm rTy0 rv0 || !refsValidInMem am rTy0 rv0 ||
                       !spansPairwiseDisjoint (valueAccessSpans am rTy0 rv0) then
                     .fault .undefined
                   else (.done (.returned ⟨rv0, extractReturnMemoryV2 cm am slots⟩) :
                     StepResult State TerminalOut)) ≠
                  .step next := by
                intro rv0 hf
                by_cases h1' : hasEscapingRodataPtr cm am rTy0 rv0 = true
                · rw [ite_eq_left h1'] at hf; cases hf
                · rw [ite_eq_right h1'] at hf
                  by_cases h2' : (!refsStayInCallerMem cm rTy0 rv0 || !refsValidInMem am rTy0 rv0 ||
                      !spansPairwiseDisjoint (valueAccessSpans am rTy0 rv0)) = true
                  · rw [ite_eq_left h2'] at hf; cases hf
                  · rw [ite_eq_right h2'] at hf; cases hf
              cases s0 with
              | dead | partialTuple _ | movedEnumDiscr _ => cases hrt
              | immediate opt =>
                cases opt with
                | none => cases hrt
                | some rv0 => dsimp only at hrt; exact absurd hrt (hfin rv0)
              | indirect mp =>
                dsimp only at hrt
                cases hl : loadIndirectV2 am rTy0 mp with
                | error _ => rw [hl] at hrt; cases hrt
                | ok opt =>
                  rw [hl] at hrt; cases opt with
                  | none => cases hrt
                  | some rv0 => dsimp only at hrt; exact absurd hrt (hfin rv0)
        | fault _ => rw [hrt] at hrun; cases hrun
        | done _ => rw [hrt] at hrun; cases hrun; rfl
    dsimp only [evalTerminatorV2] at hstepRet
    rw [hterm, hlocalsM, hnc] at hstepRet; dsimp only at hstepRet
    have hg0 := envRelV2_get? 0 henv
    cases h1 : Trusted.MirSemantics.getElem? (pb.locals.map ATy.toMirTy) 0 <;>
    cases h2 : Trusted.MirSemantics.getElem? slots 0 <;>
    cases h3 : AEnv.get? env 0 <;>
    simp only [h1, h2, h3] at hg0 hstepRet <;>
    first | (cases hstepRet; done) | (cases hg0; done) | skip
    rename_i rMirTy rSlot rPair
    rcases rPair with ⟨rTy, rVal⟩; rcases hg0 with ⟨rfl, _, hrRel⟩
    have hrEq : rTy = pb.retTy := by
      dsimp only [ParsedBodyV2.locals, AEnv.get?] at h3; cases h3; rfl
    subst hrEq
    cases rSlot with
    | dead | indirect _ | partialTuple _ | movedEnumDiscr _ =>
      first | cases hstepRet | cases hrRel
    | immediate optR =>
      cases optR with
      | none => cases hstepRet
      | some rv0 =>
        dsimp only at hstepRet
        by_cases hesc : hasEscapingRodataPtr cm am pb.retTy.toMirTy rv0 = true
        · rw [ite_eq_left hesc] at hstepRet; cases hstepRet
        · rw [ite_eq_right hesc] at hstepRet
          by_cases hbad : (!refsStayInCallerMem cm pb.retTy.toMirTy rv0 ||
              !refsValidInMem am pb.retTy.toMirTy rv0 ||
              !spansPairwiseDisjoint (valueAccessSpans am pb.retTy.toMirTy rv0)) = true
          · rw [ite_eq_left hbad] at hstepRet; cases hstepRet
          · rw [ite_eq_right hbad] at hstepRet; cases hstepRet
            dsimp only [compileStmtsV2, compileTermV1]
            rw [h3]; dsimp only
            rw [dite_eq_left (ATy.beq_iff.mpr rfl)]
            dsimp only [wp]
            exact hpost km (vals rVal.toTup) hrRel (memRefinesV2_extractReturn hmem hcm slots)
  | unreachable =>
    cases N <;> (
      dsimp only [runDetStepsV2, evalStepV2, activeFrameBody] at hrun
      rw [hpb] at hrun; dsimp only at hrun; rw [hbb] at hrun; dsimp only at hrun
      rw [hnone, Nat.beq_refl, ite_eq_left rfl, hterm] at hrun
      dsimp only [evalTerminatorV2] at hrun; rw [hterm] at hrun; cases hrun)
  | assert cond expected msg tgt uw =>
    rw [hterm] at htermSupp; dsimp only [termSupportedV2] at htermSupp
    have hfailNotRet : ∀ a b c d e f,
        evalAssertFailure a b c d e f ≠ .done (.returned ⟨retVal, retCm⟩) := by
      intro a b c d e f h
      unfold evalAssertFailure at h
      cases a with
      | overflow op =>
        cases op with
        | div | rem =>
          dsimp only at h
          by_cases hf : e = true
          · rw [ite_eq_left hf] at h; cases h
          · rw [ite_eq_right hf] at h; cases b <;> cases c <;> cases h
        | add | sub | mul | shl | shr =>
          dsimp only at h
          by_cases hf : (!f || e) = true
          · rw [ite_eq_left hf] at h; cases h
          · rw [ite_eq_right hf] at h; cases b <;> cases c <;> cases h
        | _ => cases h
      | overflowNeg =>
        dsimp only at h
        by_cases hf : (!f || e) = true
        · rw [ite_eq_left hf] at h; cases h
        · rw [ite_eq_right hf] at h; cases b <;> cases c <;> cases h
      | boundsCheck | divByZero | remByZero =>
        dsimp only at h
        by_cases hf : e = true
        · rw [ite_eq_left hf] at h; cases h
        · rw [ite_eq_right hf] at h; cases b <;> cases c <;> cases h
      | _ => cases h
    cases N with
    | zero =>
      dsimp only [runDetStepsV2, evalStepV2, activeFrameBody] at hrun
      rw [hpb] at hrun; dsimp only at hrun; rw [hbb] at hrun; dsimp only at hrun
      rw [hnone, Nat.beq_refl, ite_eq_left rfl, hterm] at hrun
      dsimp only [evalTerminatorV2] at hrun; rw [hterm] at hrun; dsimp only at hrun
      cases hp : evalPrimitiveOperandV2 pb.body.locals slots am cond with
      | error _ => rw [hp] at hrun; cases hrun
      | ok tup =>
        rcases tup with ⟨cv, sl1, am1⟩; rw [hp] at hrun; dsimp only at hrun
        cases cv with
        | bool b =>
          dsimp only at hrun
          by_cases hbe : (b == expected) = true
          · rw [ite_eq_left hbe] at hrun; cases hrun
          · rw [ite_eq_right hbe] at hrun
            exact absurd hrun (hfailNotRet _ _ _ _ _ _)
        | _ => cases hrun
    | succ N' =>
      dsimp only [runDetStepsV2, evalStepV2, activeFrameBody] at hrun
      rw [hpb] at hrun; dsimp only at hrun; rw [hbb] at hrun; dsimp only at hrun
      rw [hnone, Nat.beq_refl, ite_eq_left rfl, hterm] at hrun
      dsimp only [evalTerminatorV2] at hrun; rw [hterm, hlocalsM] at hrun; dsimp only at hrun
      cases hp : evalPrimitiveOperandV2 (pb.locals.map ATy.toMirTy) slots am cond with
      | error _ => rw [hp] at hrun; cases hrun
      | ok tup =>
        rcases tup with ⟨cv, sl1, am1⟩; rw [hp] at hrun; dsimp only at hrun
        cases cv with
        | bool b =>
          dsimp only at hrun
          by_cases hbe : (b == expected) = true
          · rw [ite_eq_left hbe] at hrun
            dsimp only [jumpToBlock, attachCallers] at hrun
            obtain ⟨henv1, ham1⟩ := evalPrimitiveOperandV2_preserves_env hwfLocs henv htermSupp hp
            exact hjump tgt sl1 am1 km env N' (Nat.lt_succ_self N') henv1 (ham1 ▸ hmem)
              (ham1 ▸ hcm) hrun
          · rw [ite_eq_right hbe] at hrun
            cases hfa : evalAssertFailure msg p.panicStrategy uw (extractCallerMemory cm am1)
                p.hasLocalPanicHandler p.overflowChecks with
            | fault _ => rw [hfa] at hrun; cases hrun
            | done out =>
              rw [hfa] at hrun; cases hrun
              exact absurd hfa (hfailNotRet _ _ _ _ _ _)
            | step _ =>
              unfold evalAssertFailure at hfa
              cases msg with
              | overflow op =>
                cases op with
                | div | rem =>
                  dsimp only at hfa
                  by_cases hf : p.hasLocalPanicHandler = true
                  · rw [ite_eq_left hf] at hfa; cases hfa
                  · rw [ite_eq_right hf] at hfa
                    cases hps : p.panicStrategy <;> rw [hps] at hfa <;> cases uw <;> cases hfa
                | add | sub | mul | shl | shr =>
                  dsimp only at hfa
                  by_cases hf : (!p.overflowChecks || p.hasLocalPanicHandler) = true
                  · rw [ite_eq_left hf] at hfa; cases hfa
                  · rw [ite_eq_right hf] at hfa
                    cases hps : p.panicStrategy <;> rw [hps] at hfa <;> cases uw <;> cases hfa
                | _ => cases hfa
              | overflowNeg =>
                dsimp only at hfa
                by_cases hf : (!p.overflowChecks || p.hasLocalPanicHandler) = true
                · rw [ite_eq_left hf] at hfa; cases hfa
                · rw [ite_eq_right hf] at hfa
                  cases hps : p.panicStrategy <;> rw [hps] at hfa <;> cases uw <;> cases hfa
              | boundsCheck | divByZero | remByZero =>
                dsimp only at hfa
                by_cases hf : p.hasLocalPanicHandler = true
                · rw [ite_eq_left hf] at hfa; cases hfa
                · rw [ite_eq_right hf] at hfa
                  cases hps : p.panicStrategy <;> rw [hps] at hfa <;> cases uw <;> cases hfa
              | _ => cases hfa
        | _ => cases hrun
  | switchInt discr targets =>
    rw [hterm] at htermSupp; dsimp only [termSupportedV2] at htermSupp
    cases N with
    | zero =>
      dsimp only [runDetStepsV2, evalStepV2, activeFrameBody] at hrun
      rw [hpb] at hrun; dsimp only at hrun; rw [hbb] at hrun; dsimp only at hrun
      rw [hnone, Nat.beq_refl, ite_eq_left rfl, hterm] at hrun
      dsimp only [evalTerminatorV2] at hrun; rw [hterm] at hrun; dsimp only at hrun
      cases hp : evalPrimitiveOperandV2 pb.body.locals slots am discr with
      | error _ => rw [hp] at hrun; cases hrun
      | ok tup =>
        rcases tup with ⟨dv, sl1, am1⟩; rw [hp] at hrun; dsimp only at hrun
        cases dv with
        | scalar sv =>
          dsimp only at hrun
          cases hevs : evalSwitchBranches sv.width sv.bits targets.otherwise targets.branches <;>
            rw [hevs] at hrun <;> cases hrun
        | bool b =>
          dsimp only at hrun
          cases hevs : evalBoolSwitchBranches b targets.otherwise targets.branches <;>
            rw [hevs] at hrun <;> cases hrun
        | char c =>
          dsimp only at hrun
          cases hevs : evalCharSwitchBranches c targets.otherwise targets.branches <;>
            rw [hevs] at hrun <;> cases hrun
        | _ =>
          dsimp only at hrun
          cases hbr : targets.branches <;> rw [hbr] at hrun <;> cases hrun
    | succ N' =>
      dsimp only [runDetStepsV2, evalStepV2, activeFrameBody] at hrun
      rw [hpb] at hrun; dsimp only at hrun; rw [hbb] at hrun; dsimp only at hrun
      rw [hnone, Nat.beq_refl, ite_eq_left rfl, hterm] at hrun
      dsimp only [evalTerminatorV2] at hrun; rw [hterm, hlocalsM] at hrun; dsimp only at hrun
      cases hp : evalPrimitiveOperandV2 (pb.locals.map ATy.toMirTy) slots am discr with
      | error _ => rw [hp] at hrun; cases hrun
      | ok tup =>
        rcases tup with ⟨dv, sl1, am1⟩; rw [hp] at hrun; dsimp only at hrun
        dsimp only [evalPrimitiveOperandV2] at hp
        cases hs : evalOperandToSlotV2 (pb.locals.map ATy.toMirTy) slots am discr with
        | error _ => rw [hs] at hp; cases hp
        | ok t0 =>
          rcases t0 with ⟨dTy0, optD, sl0, am0⟩; rw [hs] at hp; dsimp only at hp
          by_cases hpr : (!isPrimitiveReadableTy dTy0) = true
          · rw [ite_eq_left hpr] at hp; cases hp
          · rw [ite_eq_right hpr] at hp
            cases optD with
            | none => cases hp
            | some dv0 =>
              simp only [Except.ok.injEq, Prod.mk.injEq] at hp
              rcases hp with ⟨rfl, rfl, rfl⟩
              obtain ⟨da, dav, dawf, _, hevO, hdRel, henv1, ham1⟩ :=
                evalOperandAVal_soundV2 hwfLocs henv htermSupp hs
              have hdRel0 := hdRel dv0 rfl
              dsimp only [compileStmtsV2, compileTermV1]
              rw [hevO]; dsimp only
              cases dav with
              | @int dw ds dn vArg =>
                dsimp only [AValRelV2, ValRelV2, ValRelV1, AVal.eval, AVal.toTup, vals] at hdRel0
                rcases hdRel0 with ⟨sv, rfl, hsw, hss, hwfSv, hargEq⟩
                dsimp only at hrun; rw [hsw] at hrun
                cases hevs : evalSwitchBranches dw sv.bits targets.otherwise targets.branches with
                | error _ => rw [hevs] at hrun; cases hrun
                | ok tgt =>
                  rw [hevs] at hrun; dsimp only [jumpToBlock, attachCallers] at hrun
                  exact emitSwitchInt_scalar_wp dawf.1
                    (by rcases dawf.2 with rfl | rfl | rfl | rfl <;> omega)
                    (by rcases dawf.2 with rfl | rfl | rfl | rfl <;> omega) hargEq
                    (hjump tgt sl0 am0 km env N' (Nat.lt_succ_self N') henv1 (ham1 ▸ hmem)
                      (ham1 ▸ hcm) hrun)
                    targets.branches hevs
              | bool vArg =>
                dsimp only [AValRelV2, ValRelV2, ValRelV1, AVal.eval, AVal.toTup, vals] at hdRel0
                subst hdRel0; dsimp only at hrun
                cases hevs : evalBoolSwitchBranches vArg.val targets.otherwise targets.branches with
                | error _ => rw [hevs] at hrun; cases hrun
                | ok tgt =>
                  rw [hevs] at hrun; dsimp only [jumpToBlock, attachCallers] at hrun
                  exact emitSwitchInt_bool_wp
                    (hjump tgt sl0 am0 km env N' (Nat.lt_succ_self N') henv1 (ham1 ▸ hmem)
                      (ham1 ▸ hcm) hrun)
                    targets.branches hevs
              | char vArg =>
                dsimp only [AValRelV2, ValRelV2, ValRelV1, AVal.eval, AVal.toTup, vals] at hdRel0
                rcases hdRel0 with ⟨c, rfl, hargEq⟩; dsimp only at hrun
                cases hevs : evalCharSwitchBranches c targets.otherwise targets.branches with
                | error _ => rw [hevs] at hrun; cases hrun
                | ok tgt =>
                  rw [hevs] at hrun; dsimp only [jumpToBlock, attachCallers] at hrun
                  exact emitSwitchInt_char_wp hargEq
                    (hjump tgt sl0 am0 km env N' (Nat.lt_succ_self N') henv1 (ham1 ▸ hmem)
                      (ham1 ▸ hcm) hrun)
                    targets.branches hevs
              | unit =>
                dsimp only [AValRelV2, ValRelV2, ValRelV1, AVal.eval, AVal.toTup, vals] at hdRel0
                subst hdRel0; dsimp only at hrun
                cases hbr : targets.branches with
                | nil =>
                  rw [hbr] at hrun; dsimp only [jumpToBlock, attachCallers] at hrun
                  exact hjump targets.otherwise sl0 am0 km env N' (Nat.lt_succ_self N') henv1
                    (ham1 ▸ hmem) (ham1 ▸ hcm) hrun
                | cons _ _ => rw [hbr] at hrun; cases hrun
              | ordering _ =>
                dsimp only [AValRelV2, ValRelV2, ValRelV1, AVal.eval, AVal.toTup, vals] at hdRel0
                rcases hdRel0 with ⟨_, rfl, _⟩; dsimp only at hrun
                cases hbr : targets.branches with
                | nil =>
                  rw [hbr] at hrun; dsimp only [jumpToBlock, attachCallers] at hrun
                  exact hjump targets.otherwise sl0 am0 km env N' (Nat.lt_succ_self N') henv1
                    (ham1 ▸ hmem) (ham1 ▸ hcm) hrun
                | cons _ _ => rw [hbr] at hrun; cases hrun
              | enumZst =>
                dsimp only [AValRelV2, ValRelV2, ValRelV1, AVal.eval, AVal.toTup, vals] at hdRel0
                subst hdRel0; dsimp only at hrun
                cases hbr : targets.branches with
                | nil =>
                  rw [hbr] at hrun; dsimp only [jumpToBlock, attachCallers] at hrun
                  exact hjump targets.otherwise sl0 am0 km env N' (Nat.lt_succ_self N') henv1
                    (ham1 ▸ hmem) (ham1 ▸ hcm) hrun
                | cons _ _ => rw [hbr] at hrun; cases hrun
              | enumScalar _ =>
                dsimp only [AValRelV2, ValRelV2, ValRelV1, AVal.eval, AVal.toTup, vals] at hdRel0
                rcases hdRel0 with ⟨_, _, rfl, _, _⟩; dsimp only at hrun
                cases hbr : targets.branches with
                | nil =>
                  rw [hbr] at hrun; dsimp only [jumpToBlock, attachCallers] at hrun
                  exact hjump targets.otherwise sl0 am0 km env N' (Nat.lt_succ_self N') henv1
                    (ham1 ▸ hmem) (ham1 ▸ hcm) hrun
                | cons _ _ => rw [hbr] at hrun; cases hrun
              | ovPair _ _ =>
                dsimp only [AValRelV2, ValRelV2, ValRelV1, AVal.eval, AVal.toTup, vals] at hdRel0
                rcases hdRel0 with ⟨_, rfl, _, _, _, _⟩; dsimp only at hrun
                cases hbr : targets.branches with
                | nil =>
                  rw [hbr] at hrun; dsimp only [jumpToBlock, attachCallers] at hrun
                  exact hjump targets.otherwise sl0 am0 km env N' (Nat.lt_succ_self N') henv1
                    (ham1 ▸ hmem) (ham1 ▸ hcm) hrun
                | cons _ _ => rw [hbr] at hrun; cases hrun
              | sliceRef _ _ =>
                dsimp only [AValRelV2, ValRelV2, AVal.eval, AVal.toTup, vals] at hdRel0
                rcases hdRel0 with ⟨_, _, _, _, rfl, _, _, _, _⟩; dsimp only at hrun
                cases hbr : targets.branches with
                | nil =>
                  rw [hbr] at hrun; dsimp only [jumpToBlock, attachCallers] at hrun
                  exact hjump targets.otherwise sl0 am0 km env N' (Nat.lt_succ_self N') henv1
                    (ham1 ▸ hmem) (ham1 ▸ hcm) hrun
                | cons _ _ => rw [hbr] at hrun; cases hrun
  | coreCall op args dst optTgt uw =>
    rw [hterm] at htermSupp
    cases op <;> try cases htermSupp
    cases args with
    | nil => cases htermSupp
    | cons opnd restArgs =>
      cases restArgs with
      | cons _ _ => cases htermSupp
      | nil =>
        cases optTgt with
        | none => cases htermSupp
        | some tgt =>
          exact compileCoreSliceLen_wp hpb hlocalsM hwfLocs hbb hterm htermSupp henv hmem hcm
            hrun hjump
  | _ => rw [hterm] at htermSupp; cases htermSupp

/-! ## 3. Block-Level Strong Induction, Entry Init & Main Soundness Theorem -/

private theorem evalStatementV2_not_done (body : Body) (frame : FrameState)
    (am : MemoryState) (cm : CallerMemory) (stmt : StatementKind) (out : TerminalOut) :
    evalStatementV2 body frame am cm stmt ≠ .done out := by
  intro h
  cases stmt with
  | nop | unsupported => cases h
  | storageLive locId =>
    dsimp only [evalStatementV2] at h
    cases h1 : Trusted.MirSemantics.getElem? body.locals locId with
    | none => rw [h1] at h; cases h
    | some _ =>
      rw [h1] at h
      cases h2 : Trusted.MirSemantics.getElem? frame.locals locId with
      | none => rw [h2] at h; cases h
      | some _ =>
        rw [h2] at h; dsimp only at h
        cases h3 : Trusted.MirSemantics.setElem? frame.locals locId _ with
        | none => rw [h3] at h; cases h
        | some _ =>
          rw [h3] at h; dsimp only at h
          cases h4 : deallocateLocal am _ <;> rw [h4] at h <;> cases h
  | storageDead locId =>
    dsimp only [evalStatementV2] at h
    by_cases h0 : Nat.beq locId 0 = true
    · rw [ite_eq_left h0] at h; cases h
    · rw [ite_eq_right h0] at h
      cases h2 : Trusted.MirSemantics.getElem? frame.locals locId with
      | none => rw [h2] at h; cases h
      | some _ =>
        rw [h2] at h; dsimp only at h
        cases h3 : Trusted.MirSemantics.setElem? frame.locals locId .dead with
        | none => rw [h3] at h; cases h
        | some _ =>
          rw [h3] at h; dsimp only at h
          cases h4 : deallocateLocal am _ <;> rw [h4] at h <;> cases h
  | assign dst rv =>
    dsimp only [evalStatementV2] at h
    cases h1 : placeStaticTyV2 body.locals dst with
    | none => rw [h1] at h; cases h
    | some _ =>
      rw [h1] at h; dsimp only at h
      cases h2 : resolvePlaceDestV2 body.locals frame.locals am dst _ with
      | error _ => rw [h2] at h; cases h
      | ok _ =>
        rw [h2] at h; dsimp only at h
        cases h3 : evalRvalueV2 body.locals frame.locals am _ rv with
        | error _ => rw [h3] at h; cases h
        | ok _ =>
          rw [h3] at h; dsimp only at h
          cases h4 : writePlaceDestV2 _ _ _ _ _ with
          | error _ => rw [h4] at h; cases h
          | ok _ =>
            rw [h4] at h; dsimp only at h
            cases h5 : checkAssignCopyHazardV2 body.locals frame.locals am _ _ rv <;>
              rw [h5] at h <;> cases h
  | placeMention p =>
    dsimp only [evalStatementV2] at h
    cases h1 : readPlaceV2 body.locals frame.locals am false p with
    | error _ => rw [h1] at h; cases h
    | ok t1 =>
      rcases t1 with ⟨ty1, _, _, _⟩
      rw [h1] at h; dsimp only at h
      by_cases hz : placeMentionZstDerefV2 p ty1 = true
      · rw [ite_eq_left hz] at h; cases h
      · rw [ite_eq_right hz] at h; cases h

private theorem compileBlockV2_sound {p : Program} {pb : ParsedBodyV2}
    (hpb : Trusted.MirSemantics.getElem? p.bodies pb.defId = some pb.body)
    (hlocalsM : pb.body.locals = pb.locals.map ATy.toMirTy)
    (hwfLocs : ∀ a, a ∈ pb.locals → a.wf)
    (hbody : bodySupportedV2 pb.locals pb.body = true)
    {Γ : Env} {Q : Post pb.retTy.flatTys} {X : XPost} {layout : AllocLayout}
    {Js : Tup Cont (List.replicate pb.body.basicBlocks.length (flatTysList pb.locals))}
    (hclosed : Closed Γ Q X (compileBlocksV2 (retTy := pb.retTy) Js pb.body.basicBlocks) Js)
    {cm retCm : CallerMemory} {retVal : MVal}
    (hpost : ∀ km1 retTup,
      ValRelV2 layout pb.retTy retVal retTup →
      (∀ a ∈ retCm.allocations, AllocRefines layout a km1) →
      Q retTup km1) :
    ∀ (N : Nat) (bIdx : Nat) (bb : BasicBlock) (sIdx : Nat)
      (slots : List LocalSlot) (am : MemoryState) (km : Mem 64)
      (env : AEnv QVal pb.locals),
      Trusted.MirSemantics.getElem? pb.body.basicBlocks bIdx = some bb →
      sIdx ≤ bb.statements.length →
      EnvRelV2 layout pb.locals slots env →
      MemRefinesV2 layout am km →
      CallerIdsInMem cm am →
      runDetStepsV2 p {
        frames := [{ defId := pb.defId, blockIdx := bIdx, stmtIdx := sIdx, locals := slots }]
        callerMem := cm, mem := am
      } N = .done (.returned ⟨retVal, retCm⟩) →
      wp Γ Q X (compileStmtsV2 (retTy := pb.retTy) Js bb.terminator
        (bb.statements.drop sIdx) env) km := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro bIdx bb sIdx slots am km env hbb hsle henv hmem hcm hrun
    have hbbOk : bb.cleanup = false ∧ bb.statements.all (stmtSupportedV2 pb.locals) = true ∧
        termSupportedV2 pb.locals bb.terminator = true := by
      have hmemBB : bb ∈ pb.body.basicBlocks := by
        have hgo : ∀ {xs : List BasicBlock} {i : Nat},
            Trusted.MirSemantics.getElem? xs i = some bb → bb ∈ xs := by
          intro xs i
          induction xs generalizing i with
          | nil => intro h; cases h
          | cons x xs ihx =>
            cases i with
            | zero => intro h; cases h; exact List.mem_cons_self ..
            | succ k => intro h; exact List.mem_cons_of_mem _ (ihx h)
        exact hgo hbb
      have h1 := (List.all_eq_true.mp hbody) bb hmemBB
      simp only [Bool.and_eq_true] at h1
      have hnc : bb.cleanup = false := by cases h : bb.cleanup <;> simp [h] at h1; rfl
      exact ⟨hnc, h1.1.2, h1.2⟩
    by_cases hlt : sIdx < bb.statements.length
    · have hstmtSome : ∃ stmt, Trusted.MirSemantics.getElem? bb.statements sIdx = some stmt ∧
          bb.statements.drop sIdx = stmt :: bb.statements.drop (sIdx + 1) := by
        have hgo : ∀ (xs : List StatementKind) (i : Nat), i < xs.length →
            ∃ s, Trusted.MirSemantics.getElem? xs i = some s ∧
              xs.drop i = s :: xs.drop (i + 1) := by
          intro xs
          induction xs with
          | nil => intro i hi; cases hi
          | cons x xs ihx =>
            intro i hi
            cases i with
            | zero => exact ⟨x, rfl, rfl⟩
            | succ k => exact ihx k (Nat.lt_of_succ_lt_succ hi)
        exact hgo bb.statements sIdx hlt
      rcases hstmtSome with ⟨stmt, hstmtGet, hdrop⟩
      have hstmtSupp : stmtSupportedV2 pb.locals stmt = true := by
        have hmemS : stmt ∈ bb.statements := by
          have hgo : ∀ {xs : List StatementKind} {i : Nat},
              Trusted.MirSemantics.getElem? xs i = some stmt → stmt ∈ xs := by
            intro xs i
            induction xs generalizing i with
            | nil => intro h; cases h
            | cons x xs ihx =>
              cases i with
              | zero => intro h; cases h; exact List.mem_cons_self ..
              | succ k => intro h; exact List.mem_cons_of_mem _ (ihx h)
          exact hgo hstmtGet
        exact (List.all_eq_true.mp hbbOk.2.1) stmt hmemS
      cases N with
      | zero =>
        dsimp only [runDetStepsV2, evalStepV2, activeFrameBody] at hrun
        rw [hpb] at hrun; dsimp only at hrun
        rw [hbb] at hrun; dsimp only at hrun
        rw [hstmtGet] at hrun; dsimp only at hrun
        cases hst : evalStatementV2 pb.body
            { defId := pb.defId, blockIdx := bIdx, stmtIdx := sIdx, locals := slots } am cm stmt
        · rw [hst] at hrun; cases hrun
        · exact absurd hst (evalStatementV2_not_done _ _ _ _ _ _)
        · rw [hst] at hrun; cases hrun
      | succ N' =>
        dsimp only [runDetStepsV2] at hrun
        have hevStep : evalStepV2 p {
            frames := [{ defId := pb.defId, blockIdx := bIdx, stmtIdx := sIdx, locals := slots }]
            callerMem := cm, mem := am
          } = attachCallers [] (evalStatementV2 pb.body
            { defId := pb.defId, blockIdx := bIdx, stmtIdx := sIdx, locals := slots }
            am cm stmt) := by
          dsimp only [evalStepV2, activeFrameBody]
          rw [hpb]; dsimp only; rw [hbb]; dsimp only; rw [hstmtGet]
        rw [hevStep] at hrun
        cases hst : evalStatementV2 pb.body
            { defId := pb.defId, blockIdx := bIdx, stmtIdx := sIdx, locals := slots }
            am cm stmt with
        | fault _ => rw [hst] at hrun; cases hrun
        | done _ => exact absurd hst (evalStatementV2_not_done _ _ _ _ _ _)
        | step s' =>
          rw [hst] at hrun
          have hattach : attachCallers [] (.step s') = .step s' := by cases s'; rfl
          rw [hattach] at hrun; dsimp only at hrun
          rw [hdrop]
          refine evalStatementV2_step_wp hlocalsM hwfLocs hstmtSupp henv hmem hcm hst
            (fun env' km' sl' hs' henv' hmem' hcm' => ?_) rfl
          rw [hs'] at hrun
          exact ih N' (Nat.lt_succ_self N') bIdx bb (sIdx + 1) sl' s'.mem km' env'
            hbb (by omega) henv' hmem' hcm' hrun
    · have hsEq : sIdx = bb.statements.length := by omega
      subst hsEq; rw [List.drop_length]
      refine compileTermV2_step_wp hpb hlocalsM hwfLocs hpost hbb hbbOk.1 hbbOk.2.2 henv hmem
        hcm hrun (fun tgt sl1 am1 km1 env1 N' hltN henv1 hmem1 hcm1 hrun1 => ?_)
      have hbbT : ∃ bbT, Trusted.MirSemantics.getElem? pb.body.basicBlocks tgt = some bbT := by
        cases N' <;> (
          dsimp only [runDetStepsV2, evalStepV2, activeFrameBody] at hrun1
          rw [hpb] at hrun1; dsimp only at hrun1
          cases hbt : Trusted.MirSemantics.getElem? pb.body.basicBlocks tgt with
          | none => rw [hbt] at hrun1; cases hrun1
          | some bbT => exact ⟨bbT, rfl⟩)
      rcases hbbT with ⟨bbT, hbbT⟩
      obtain ⟨j, hlookup, hj⟩ := lookupRepLabel_closedV2 Js pb.body.basicBlocks Js tgt bbT
        hclosed hbbT
      unfold jumpBlock; rw [hlookup]; dsimp only [wp]
      refine hj env1 ?_
      have henvU := envRelV2_unpack_pack pb.locals sl1 env1 henv1
      exact ih N' hltN tgt bbT 0 sl1 am1 km1 _ hbbT (Nat.zero_le _) henvU hmem1 hcm1 hrun1

private theorem defaultEnv_relV2 {layout : AllocLayout} :
    ∀ (rs : List ATy), (∀ a, a ∈ rs → a.wf) →
      ∀ (body : Body) (args : List MVal) (idx : Nat),
        body.argumentCount < idx →
        EnvRelV2 layout rs (initLocalsLoop body args idx (rs.map ATy.toMirTy))
          (AEnv.defaultEnv rs)
  | [], _, _, _, _, _ => trivial
  | r :: rs, hwf, body, args, idx, hgt => by
    change EnvRelV2 layout (r :: rs)
      (initLocalsLoop body args idx (r.toMirTy :: rs.map ATy.toMirTy))
      (AVal.default r, AEnv.defaultEnv rs)
    unfold initLocalsLoop; dsimp only
    have hne0 : Nat.beq idx 0 = false := by cases idx with | zero => omega | succ _ => rfl
    have hle : Nat.ble idx body.argumentCount = false := by
      cases h : Nat.ble idx body.argumentCount
      · rfl
      · exact absurd (Nat.ble_eq.mp h) (by omega)
    simp only [hne0, hle, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, defaultEnv_relV2 rs (fun a ha => hwf a (List.mem_cons_of_mem _ ha)) body args
      (idx + 1) (by omega)⟩
    by_cases hs : hasStorageAnnotation body idx = true
    · rw [ite_eq_left hs]; trivial
    · rw [ite_eq_right hs]
      exact slotRelV2_liveUninit (hwf r (List.mem_cons_self ..)) (AVal.default r)

private theorem initEntryEnv_go_relV2 {layout : AllocLayout} (body : Body) (restTys : List ATy)
    (hwfRest : ∀ a, a ∈ restTys → a.wf) :
    ∀ (ps : List ATy) (argsPrefix argsRest : List MVal) (xs : Tup QVal (flatTysList ps)),
      body.argumentCount = argsPrefix.length + ps.length →
      ValsRelV2 layout ps argsRest xs →
      EnvRelV2 layout (ps ++ restTys)
        (initLocalsLoop body (argsPrefix ++ argsRest) (argsPrefix.length + 1)
          ((ps ++ restTys).map ATy.toMirTy))
        (initEntryEnv.go restTys ps xs)
  | [], argsPrefix, [], (), hlen, _ => by
    dsimp only [List.nil_append, initEntryEnv.go]
    exact defaultEnv_relV2 restTys hwfRest body (argsPrefix ++ []) (argsPrefix.length + 1)
      (by simp at hlen; omega)
  | [], _, _ :: _, (), _, h => False.elim h
  | _ :: _, _, [], _, _, h => False.elim h
  | p :: ps, argsPrefix, v :: vs, xs, hlen, hv => by
    change EnvRelV2 layout (p :: (ps ++ restTys))
      (initLocalsLoop body (argsPrefix ++ v :: vs) (argsPrefix.length + 1)
        (p.toMirTy :: (ps ++ restTys).map ATy.toMirTy))
      (AVal.ofTup p (tupSplit p.flatTys xs).1, initEntryEnv.go restTys ps (tupSplit p.flatTys xs).2)
    unfold initLocalsLoop; dsimp only
    dsimp only [ValsRelV2] at hv
    have hne0 : Nat.beq (argsPrefix.length + 1) 0 = false := rfl
    have hle : Nat.ble (argsPrefix.length + 1) body.argumentCount = true :=
      Nat.ble_eq.mpr (by simp at hlen; omega)
    have hget : Trusted.MirSemantics.getElem? (argsPrefix ++ v :: vs)
        (argsPrefix.length + 1 - 1) = some v := by
      have hsub : argsPrefix.length + 1 - 1 = argsPrefix.length := by omega
      rw [hsub]
      clear hsub hlen hv hne0 hle
      induction argsPrefix with
      | nil => rfl
      | cons _ tl ih => exact ih
    simp only [hne0, hle, Bool.false_eq_true, ↓reduceIte, hget]
    refine ⟨?_, ?_⟩
    · dsimp only [SlotRelV2, AValRelV2]
      rw [AVal.eval_ofTup]
      exact hv.1
    · have happ : argsPrefix ++ v :: vs = (argsPrefix ++ [v]) ++ vs := by simp
      have hlen2 : body.argumentCount = (argsPrefix ++ [v]).length + ps.length := by
        simp [List.length_append] at hlen ⊢; omega
      have hidx : argsPrefix.length + 1 + 1 = (argsPrefix ++ [v]).length + 1 := by simp
      rw [happ, hidx]
      exact initEntryEnv_go_relV2 body restTys hwfRest ps (argsPrefix ++ [v]) vs
        (tupSplit p.flatTys xs).2 hlen2 hv.2

private theorem initEntryEnv_relV2 {layout : AllocLayout} (pb : ParsedBodyV2)
    (hlocalsM : pb.body.locals = pb.locals.map ATy.toMirTy)
    (hargLen : pb.paramTys.length = pb.body.argumentCount)
    (hwfLocs : ∀ a, a ∈ pb.locals → a.wf)
    (argVals : List MVal) (argTup : Tup QVal (flatTysList pb.paramTys))
    (hargs : ValsRelV2 layout pb.paramTys argVals argTup) :
    EnvRelV2 layout pb.locals (initLocalsLoop pb.body argVals 0 pb.body.locals)
      (initEntryEnv pb.retTy pb.paramTys pb.restTys argTup) := by
  rw [hlocalsM]
  dsimp only [ParsedBodyV2.locals, List.map_cons, initLocalsLoop, initEntryEnv]
  have hretWf : pb.retTy.wf := hwfLocs pb.retTy (List.mem_cons_self ..)
  have hrestWf : ∀ a, a ∈ pb.restTys → a.wf := fun a ha =>
    hwfLocs a (List.mem_cons_of_mem _ (List.mem_append_right _ ha))
  refine ⟨?_, ?_⟩
  · have h0 : Nat.beq 0 0 = true := rfl
    rw [ite_eq_left h0]
    exact slotRelV2_liveUninit hretWf (AVal.default pb.retTy)
  · exact initEntryEnv_go_relV2 pb.body pb.restTys hrestWf pb.paramTys [] argVals argTup
      (by simpa using hargLen.symm) hargs

/-- Profile v2 slice-kernel behavioral specification for a parsed body `pb` in program `p`:
any terminating, fault-free Anneal Profile v2 execution starting from `ValRelV2`-related arguments
and `MemRefinesV2`-related memory returns a `ValRelV2`-related result AND a final Kraken memory
refining every allocation in `retCm` (`extractReturnMemoryV2`). -/
@[expose] public noncomputable def annealSpecV2 (p : Program) (pb : ParsedBodyV2) :
    Spec (flatTysList pb.paramTys) pb.retTy.flatTys :=
  fun args km0 Q _ =>
    ∃ (layout : AllocLayout) (argVals : List MVal) (N : Nat)
      (retVal : MVal) (am0 : MemoryState) (cm retCm : CallerMemory),
      ValsRelV2 layout pb.paramTys argVals args ∧
      MemRefinesV2 layout am0 km0 ∧
      CallerIdsInMem cm am0 ∧
      let initFrame : FrameState := {
        defId := pb.defId
        blockIdx := 0
        stmtIdx := 0
        locals := initLocalsLoop pb.body argVals 0 pb.body.locals
      }
      runDetStepsV2 p { frames := [initFrame], callerMem := cm, mem := am0 } N =
        .done (.returned ⟨retVal, retCm⟩) ∧
      (∀ km1 retTup,
        ValRelV2 layout pb.retTy retVal retTup →
        (∀ a ∈ retCm.allocations, AllocRefines layout a km1) →
        Q retTup km1)

/-- Semantic specification environment `Env` for a Profile v2 slice-kernel program `p`. -/
@[expose] public noncomputable def annealEnvV2 (p : Program) : Env :=
  fun name as rs args km Q X =>
    ∃ (pbs : List ParsedBodyV2) (pb : ParsedBodyV2)
      (has : flatTysList pb.paramTys = as) (hrs : pb.retTy.flatTys = rs),
      parseAllBodiesV2 p.bodies = some pbs ∧
      pb ∈ pbs ∧
      pb.body.identity = name ∧
      annealSpecV2 p pb (has ▸ args) km (fun r m' => Q (hrs ▸ r) m') X

/-- Per-function soundness of `compileBodyFuncV2` against `annealSpecV2`. -/
public theorem compileBodyFuncV2_sound {p : Program} {pb : ParsedBodyV2}
    (hpb : Trusted.MirSemantics.getElem? p.bodies pb.defId = some pb.body)
    (hlocalsM : pb.body.locals = pb.locals.map ATy.toMirTy)
    (hargLen : pb.paramTys.length = pb.body.argumentCount)
    (hwfLocs : ∀ a, a ∈ pb.locals → a.wf)
    (hbody : bodySupportedV2 pb.locals pb.body = true)
    (Γ : Env) (args : Tup QVal (flatTysList pb.paramTys)) (km0 : Mem 64)
    (Q : Post pb.retTy.flatTys) (X : XPost)
    (hspec : annealSpecV2 p pb args km0 Q X) :
    Func.wp Γ (compileBodyFuncV2 pb.retTy pb.paramTys pb.restTys pb.body.basicBlocks)
      args km0 Q X := by
  rcases hspec with ⟨layout, argVals, N, retVal, am0, cm, retCm, hargs, hmem, hcm, hrun, hpost⟩
  unfold compileBodyFuncV2
  dsimp only [Func.wp, wp]
  intro Js hclosed
  have hbb0 : ∃ bb0, Trusted.MirSemantics.getElem? pb.body.basicBlocks 0 = some bb0 := by
    cases hbbs : pb.body.basicBlocks with
    | nil =>
      cases N <;> (
        dsimp only [runDetStepsV2, evalStepV2, activeFrameBody] at hrun
        rw [hpb] at hrun; dsimp only at hrun; rw [hbbs] at hrun; cases hrun)
    | cons bb0 _ => exact ⟨bb0, rfl⟩
  rcases hbb0 with ⟨bb0, hbb0⟩
  obtain ⟨j0, hlookup, hj0⟩ := lookupRepLabel_closedV2 Js pb.body.basicBlocks Js 0 bb0 hclosed hbb0
  unfold jumpBlock; rw [hlookup]; dsimp only [wp]
  refine hj0 _ ?_
  have henv0 := initEntryEnv_relV2 pb hlocalsM hargLen hwfLocs argVals args hargs
  have henvU := envRelV2_unpack_pack pb.locals _ _ henv0
  exact compileBlockV2_sound hpb hlocalsM hwfLocs hbody hclosed hpost N 0 bb0 0 _ am0 km0 _
    hbb0 (Nat.zero_le _) henvU hmem hcm hrun

private theorem parseBodyV2_sound {idx : Nat} {b : Body} {pb : ParsedBodyV2}
    (h : parseBodyV2 idx b = some pb) :
    pb.defId = idx ∧ pb.body = b ∧ b.locals = pb.locals.map ATy.toMirTy ∧
    pb.paramTys.length = b.argumentCount ∧
    (∀ a, a ∈ pb.locals → a.wf ∧ a.isV2Slice = true) ∧ pb.retTy.isV1 = true := by
  unfold parseBodyV2 at h
  by_cases hbad : (b.isExternal || b.basicBlocks.isEmpty || b.identity.isEmpty ||
      !(b.argumentCount < b.locals.length)) = true
  · rw [ite_eq_left hbad] at h; cases h
  · rw [ite_eq_right hbad] at h
    have hargLt : b.argumentCount < b.locals.length := by
      cases hlt : decide (b.argumentCount < b.locals.length)
      · exfalso; apply hbad
        simp [hlt]
      · exact of_decide_eq_true hlt
    cases hpl : parseLocalsV2 b.locals with
    | none => rw [hpl] at h; cases h
    | some ls =>
      rw [hpl] at h
      cases ls with
      | nil => cases h
      | cons rTy tail =>
        dsimp only at h
        by_cases hr1 : rTy.isV1 = true
        · rw [ite_eq_left hr1] at h; cases h
          have ⟨hm, hwf⟩ := parseLocalsV2_sound hpl
          have hlocalsEq : rTy :: (tail.take b.argumentCount ++ tail.drop b.argumentCount) =
              rTy :: tail := by rw [List.take_append_drop]
          have htailLen : b.argumentCount ≤ tail.length := by
            have := congrArg List.length hm
            simp at this; omega
          refine ⟨rfl, rfl, ?_, by simp [htailLen], ?_, hr1⟩
          · dsimp only [ParsedBodyV2.locals]; rw [hlocalsEq]; exact hm
          · intro a ha; dsimp only [ParsedBodyV2.locals] at ha; rw [hlocalsEq] at ha
            exact hwf a ha
        · rw [ite_eq_right hr1] at h; cases h

private theorem parseAllBodiesV2_go_sound :
    ∀ (bodies : List Body) (idx : Nat) (pbs : List ParsedBodyV2),
      parseAllBodiesV2.go idx bodies = some pbs →
      pbs.map (fun pb => pb.body.identity) = bodies.map Body.identity ∧
      ∀ pb, pb ∈ pbs →
        ∃ (k : Nat), pb.defId = idx + k ∧
          Trusted.MirSemantics.getElem? bodies k = some pb.body ∧
          pb.body.locals = pb.locals.map ATy.toMirTy ∧
          pb.paramTys.length = pb.body.argumentCount ∧
          (∀ a, a ∈ pb.locals → a.wf) ∧
          bodySupportedV2 pb.locals pb.body = true
  | [], _, pbs, h => by cases h; exact ⟨rfl, fun _ hm => by cases hm⟩
  | b :: rest, idx, pbs, h => by
    dsimp only [parseAllBodiesV2.go] at h
    cases hpb : parseBodyV2 idx b with
    | none => rw [hpb] at h; cases h
    | some pb0 =>
      cases hrest : parseAllBodiesV2.go (idx + 1) rest with
      | none => rw [hpb, hrest] at h; cases h
      | some pbsRest =>
        rw [hpb, hrest] at h; dsimp only at h
        by_cases hsup : bodySupportedV2 pb0.locals pb0.body = true
        · rw [ite_eq_left hsup] at h; cases h
          have ⟨hdef0, hbody0, hloc0, harg0, hwf0, _⟩ := parseBodyV2_sound hpb
          have ⟨hids, hrestS⟩ := parseAllBodiesV2_go_sound rest (idx + 1) pbsRest hrest
          refine ⟨by simp [hbody0, hids], fun pb hmem => ?_⟩
          cases List.mem_cons.mp hmem with
          | inl heq =>
            subst heq
            exact ⟨0, by omega, by rw [hbody0]; rfl, by rw [hbody0]; exact hloc0,
              by rw [hbody0]; exact harg0, fun a ha => (hwf0 a ha).1, hsup⟩
          | inr hr =>
            obtain ⟨k, hdk, hgk, hlk, haK, hwk, hsk⟩ := hrestS pb hr
            exact ⟨k + 1, (hdk.trans (Nat.add_right_comm idx 1 k)).trans (Nat.add_assoc idx k 1),
              hgk, hlk, haK, hwk, hsk⟩
        · rw [ite_eq_right hsup] at h; cases h

/-- **Main Profile v2 Slice-Kernel Compiler Soundness Theorem (`<= std3`)**:
Whenever `compileSliceProgV2 p = .ok M`, the emitted `LeanQbe.T.Module` satisfies
`ModuleOk (annealEnvV2 p) M` (both unique function names and per-function PHOAS parametricity,
acyclic call safety, and `LeanQbe.T.wp` refinement against `annealSpecV2` with byte-accurate
slice memory). -/
public theorem compileSliceProgV2_sound {p : Program} {M : LeanQbe.T.Module}
    (hcomp : compileSliceProgV2 p = .ok M) :
    ModuleOk (annealEnvV2 p) M := by
  unfold compileSliceProgV2 at hcomp
  split at hcomp; · cases hcomp
  split at hcomp; · cases hcomp
  split at hcomp; · cases hcomp
  split at hcomp; · cases hcomp
  by_cases hndB : stringsNodup (p.bodies.map Body.identity) = true
  · simp only [hndB, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcomp
    cases hpbs : parseAllBodiesV2 p.bodies with
    | none => rw [hpbs] at hcomp; cases hcomp
    | some pbs =>
      rw [hpbs] at hcomp; cases hcomp
      have ⟨hids, hgo⟩ := parseAllBodiesV2_go_sound p.bodies 0 pbs hpbs
      have hndIds : (pbs.map (fun pb => pb.body.identity)).Nodup := by
        rw [hids]; exact stringsNodup_implies_nodup hndB
      have hspecAll : ∀ pb, pb ∈ pbs →
          Trusted.MirSemantics.getElem? p.bodies pb.defId = some pb.body ∧
          pb.body.locals = pb.locals.map ATy.toMirTy ∧
          pb.paramTys.length = pb.body.argumentCount ∧
          (∀ a, a ∈ pb.locals → a.wf) ∧
          bodySupportedV2 pb.locals pb.body = true := by
        intro pb hmem
        obtain ⟨k, hdk, hgk, hlk, haK, hwk, hsk⟩ := hgo pb hmem
        rw [Nat.zero_add] at hdk
        rw [hdk]
        exact ⟨hgk, hlk, haK, hwk, hsk⟩
      refine ⟨?_, ?_⟩
      · dsimp only [Module.namesNodup, Module.names]
        simp only [List.map_nil, List.append_nil, List.map_map, Function.comp_def,
          compileParsedBodyV2]
        exact hndIds
      · intro pre fn post hsplit
        have hsplitPb : ∃ prePb pb postPb,
            pbs = prePb ++ pb :: postPb ∧
            pre = prePb.map compileParsedBodyV2 ∧
            fn = compileParsedBodyV2 pb ∧
            post = postPb.map compileParsedBodyV2 := by
          have go : ∀ (f : ParsedBodyV2 → Fn) (xs : List ParsedBodyV2) (l : List Fn)
              (y : Fn) (r : List Fn), xs.map f = l ++ y :: r →
              ∃ (l' : List ParsedBodyV2) (x : ParsedBodyV2) (r' : List ParsedBodyV2),
                xs = l' ++ x :: r' ∧ l = l'.map f ∧ y = f x ∧ r = r'.map f := by
            intro f xs; induction xs with
            | nil => intro l y r h; cases l <;> cases h
            | cons hd tl ih =>
              intro l y r h; cases l with
              | nil => cases h; exact ⟨[], hd, tl, rfl, rfl, rfl, rfl⟩
              | cons b l' =>
                injection h with hhd htl
                obtain ⟨l0, x0, r0, h1, h2, h3, h4⟩ := ih l' y r htl
                exact ⟨hd :: l0, x0, r0, by simp [h1], by simp [hhd, h2], h3, h4⟩
          exact go compileParsedBodyV2 pbs pre fn post hsplit
        rcases hsplitPb with ⟨prePb, pb, postPb, hpbsEq, rfl, rfl, rfl⟩
        have hpbMem : pb ∈ pbs := by rw [hpbsEq]; exact List.mem_append_right _ List.mem_cons_self
        obtain ⟨hpbGet, hlocM, hargM, hwfL, hsup⟩ := hspecAll pb hpbMem
        refine ⟨compileBodyFuncV2_wf pb.retTy pb.paramTys pb.restTys pb.body.basicBlocks,
          compileParsedBodyV2_callsOk pb hsup, fun args km0 Q X hspec => ?_⟩
        rcases hspec with ⟨pbs', pb', has, hrs, hpbs', hmem', hid', hsp⟩
        rw [hpbs] at hpbs'; cases hpbs'
        have hpbEq : pb' = pb := by
          have hgoU : ∀ (xs : List ParsedBodyV2),
              (xs.map (fun x => x.body.identity)).Nodup →
              ∀ x y, x ∈ xs → y ∈ xs → x.body.identity = y.body.identity → x = y := by
            intro xs
            induction xs with
            | nil => intro _ _ _ hx; cases hx
            | cons hd tl iht =>
              intro hnd' x y hx hy heq
              rw [List.map_cons, List.nodup_cons] at hnd'
              cases List.mem_cons.mp hx with
              | inl hx0 =>
                subst hx0
                cases List.mem_cons.mp hy with
                | inl hy0 => exact hy0.symm
                | inr hyt => exfalso; apply hnd'.1; rw [heq]; exact List.mem_map_of_mem hyt
              | inr hxt =>
                cases List.mem_cons.mp hy with
                | inl hy0 =>
                  subst hy0; exfalso; apply hnd'.1; rw [← heq]; exact List.mem_map_of_mem hxt
                | inr hyt => exact iht hnd'.2 x y hxt hyt heq
          exact hgoU pbs hndIds pb' pb hmem' hpbMem hid'
        subst hpbEq
        have hasRfl : has = rfl := rfl
        have hrsRfl : hrs = rfl := rfl
        subst hasRfl; subst hrsRfl
        exact compileBodyFuncV2_sound hpbGet hlocM hargM hwfL hsup (annealEnvV2 p) args km0 Q X hsp
  · simp only [hndB, Bool.not_false, ↓reduceIte] at hcomp; cases hcomp

/-- Bridge from Anneal Profile v2's `WellFormedV2 p q ∧ ¬ DivergesV2 p q` (returning normally
with `out = .returned ⟨retVal, retCm⟩`) directly into `annealSpecV2 p pb`. -/
public theorem annealSpecV2_of_wellFormed_not_diverges {p : Program} {pb : ParsedBodyV2}
    {q : Query} {layout : AllocLayout} {args : Tup QVal (flatTysList pb.paramTys)} {km0 : Mem 64}
    {Q : Post pb.retTy.flatTys} {X : XPost}
    (hentry : p.entryDefId = pb.defId)
    (hpb : Trusted.MirSemantics.getElem? p.bodies pb.defId = some pb.body)
    (hwf : WellFormedV2 p q)
    (hndiv : ¬ DivergesV2 p q)
    (hret : ∀ out, BehaviorV2 p q out → ∃ r, out = .returned r)
    (hargs : ValsRelV2 layout pb.paramTys q.args args)
    (hmem : MemRefinesV2 layout
      (entryMemoryForArgsV2 q.callerMem ((pb.body.locals.drop 1).take pb.body.argumentCount) q.args)
      km0)
    (hpost : ∀ retVal retCm km1 retTup,
      BehaviorV2 p q (.returned ⟨retVal, retCm⟩) →
      ValRelV2 layout pb.retTy retVal retTup →
      (∀ a ∈ retCm.allocations, AllocRefines layout a km1) →
      Q retTup km1) :
    annealSpecV2 p pb args km0 Q X := by
  obtain ⟨s₀, N, out, hinit, hrun, hbeh⟩ := terminatesV2_of_wellFormed_not_diverges p q hwf hndiv
  obtain ⟨⟨retVal, retCm⟩, rfl⟩ := hret out hbeh
  unfold initStateV2 at hinit
  have hinit := ite_error_eq_ok (ite_error_eq_ok hinit)
  rw [hentry, hpb] at hinit; dsimp only at hinit
  have hinit := ite_error_eq_ok (ite_error_eq_ok (ite_error_eq_ok (ite_error_eq_ok
    (ite_error_eq_ok (ite_error_eq_ok (ite_error_eq_ok (ite_error_eq_ok
      (ite_error_eq_ok hinit))))))))
  cases hinit
  refine ⟨layout, q.args, N, retVal,
    entryMemoryForArgsV2 q.callerMem ((pb.body.locals.drop 1).take pb.body.argumentCount) q.args,
    q.callerMem, retCm, hargs, hmem,
    callerIdsInMem_entry q.callerMem ((pb.body.locals.drop 1).take pb.body.argumentCount) q.args,
    ?_, ?_⟩
  · exact hrun
  · intro km1 retTup hvalR hmemR
    exact hpost retVal retCm km1 retTup hbeh hvalR hmemR

#assert_std3 compileBodyFuncV2_sound
#assert_std3 compileSliceProgV2_sound
#assert_std3 annealSpecV2_of_wellFormed_not_diverges

end AnnealQbe
