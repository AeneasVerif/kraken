/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.Statements
public import LeanQbe.T.FastInterp.RB64.CompileLemmasCode
import LeanQbe.T.FastInterp.RB64.SemLemmas
import LeanQbe.T.FastInterp.AVMFrameLemmas
import LeanQbe.T.FastInterp.CompileSoundCommon
import LeanQbe.T.FastInterp.EnvRelLemmas
import LeanQbe.T.FastInterp.WordDescrLemmas
import LeanQbe.T.FastInterp.WordLemmas

/-!
# RB64 Simulation Relations and Non-Op Soundness Lemmas (`CompileLemmasRel`)

Provides the simulation relations and non-op instruction execution lemmas over `RB64.Sem`:
* `RB64SimCont`: continuation relation over `RB64.run` / `RB64.ReachIn`.
* `RB64LsDepthOk`, `RB64LblFrameOk`, `RB64LblRel`: lexical group depth and label-to-PC invariants
  carrying `reqSlotsTFlat ... ≤ fnInfo.numSlots.toNat`.
* `rb64_reachIn_materializeArg`, `rb64_reachIn_emitArgsTo`, `rb64_reachIn_emitJumpMoves`.
* `compileEmitLoad_sound : EmitLoadSound`, `compileEmitStore_sound : EmitStoreSound`,
  `compileEmitRet_sound : EmitRetSound` matching `RB64.Statements`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.FastInterp.QbeToRB64

/-! ## 1. Continuation Relation (`RB64SimCont`) -/

/-- Continuation relation for executing a compiled RB64 function to completion (`stk = []`) or
back into its saved caller continuation (`stk = saved :: rest`). -/
@[expose] def RB64SimCont (R : RB64.Prog) (s : AVM.State) {rs : List Ty}
    (rets : Tup Val rs) (m' : Mem 64) : Prop :=
  match s.stk with
  | [] => ∃ n, RB64.run R n s = .done (encTup rets) m'
  | saved :: rest =>
    ∃ k, RB64.ReachIn R k s
      { pc := saved.pc
        frame := AVM.writeSlice saved.frame saved.retBase.toNat (encTup rets)
        retCount := saved.retCount
        mem := m'
        stk := rest }

theorem rb64SimCont_of_reachIn {R : RB64.Prog} {k : Nat} {s1 s2 : AVM.State}
    {rs : List Ty} {rets : Tup Val rs} {m' : Mem 64}
    (hr : RB64.ReachIn R k s1 s2) (hstk : s2.stk = s1.stk)
    (hsim : RB64SimCont R s2 rets m') :
    RB64SimCont R s1 rets m' := by
  dsimp only [RB64SimCont] at hsim ⊢
  cases h1 : s1.stk with
  | nil =>
    have h2 : s2.stk = [] := hstk.trans h1
    rw [h2] at hsim
    rcases hsim with ⟨n, hrun⟩
    exact ⟨k + n, RB64.reachIn_run hr hrun⟩
  | cons saved rest =>
    have h2 : s2.stk = saved :: rest := hstk.trans h1
    rw [h2] at hsim
    rcases hsim with ⟨k2, hr2⟩
    exact ⟨k + k2, RB64.reachIn_trans hr hr2⟩

theorem rb64SimCont_done_of_nil {R : RB64.Prog} {s : AVM.State} {rs : List Ty}
    {rets : Tup Val rs} {m' : Mem 64} (hst : s.stk = []) (hsim : RB64SimCont R s rets m') :
    ∃ n, RB64.run R n s = .done (encTup rets) m' := by
  dsimp only [RB64SimCont] at hsim
  rw [hst] at hsim
  exact hsim

/-! ## 2. Group Stack Depth & Label-PC Relation (`RB64LsDepthOk`, `RB64LblRel`) -/

/-- Captured environment depths decrease monotonically down the group-frame stack `ls`,
all bounded by `vsLen`. -/
@[expose] def RB64LsDepthOk {rs : List Ty} (vsLen : Nat) : List (GroupFrame rs) → Prop
  | [] => True
  | f :: rest => f.vs.length ≤ vsLen ∧ RB64LsDepthOk f.vs.length rest

theorem rb64LsDepthOk_mono {rs : List Ty} {d1 d2 : Nat} {ls : List (GroupFrame rs)}
    (hle : d1 ≤ d2) (hok : RB64LsDepthOk d1 ls) : RB64LsDepthOk d2 ls := by
  cases ls with
  | nil => trivial
  | cons _ _ => exact ⟨Nat.le_trans hok.1 hle, hok.2⟩

theorem rb64LsDepthOk_mem_le {rs : List Ty} :
    ∀ {d : Nat} {ls : List (GroupFrame rs)},
    RB64LsDepthOk d ls → ∀ f ∈ ls, f.vs.length ≤ d
  | _, [], _, _, hmem => by cases hmem
  | _, _ :: _, hok, f, hmem => by
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · exact hok.1
    · exact Nat.le_trans (rb64LsDepthOk_mem_le hok.2 f hmem) hok.1

theorem rb64LsDepthOk_lookupLabel {rs : List Ty} :
    ∀ {ls : List (GroupFrame rs)} {j : Nat} {ts : List Ty} {b : TFlat rs}
      {vs_tgt : List ((t : Ty) × Val t)} {ls_tgt : List (GroupFrame rs)} {d : Nat},
    RB64LsDepthOk d ls →
    lookupLabel ls j = some ⟨ts, b, vs_tgt, ls_tgt⟩ →
    RB64LsDepthOk vs_tgt.length ls_tgt ∧
      (∃ f ∈ ls, f.vs = vs_tgt) ∧
      (∀ f ∈ ls_tgt, f ∈ ls)
  | [], _, _, _, _, _, _, _, hlu => by simp [lookupLabel] at hlu
  | frame :: rest, j, ts, b, vs_tgt, ls_tgt, _, hls, hlu => by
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
        exact ⟨⟨Nat.le_refl _, hls.2⟩, ⟨frame, List.mem_cons_self, rfl⟩, fun _ hf => hf⟩
    · have hih := rb64LsDepthOk_lookupLabel hls.2 hlu
      refine ⟨hih.1, ?_, fun f hf => List.mem_cons_of_mem _ (hih.2.2 f hf)⟩
      rcases hih.2.1 with ⟨f, hf, hfv⟩
      exact ⟨f, List.mem_cons_of_mem _ hf, hfv⟩

/-- One `GroupFrame` matches a contiguous prefix `lblsPrefix` of `fullLbls` in `R`. -/
@[expose] def RB64LblFrameOk (R : RB64.Prog) (sigs : List SigEntry) (fnInfo : RB64.FnInfo)
    (fnTable : List FnEntry) {rs : List Ty} (frame : GroupFrame rs)
    (lblsPrefix fullLbls : List LblInfo) : Prop :=
  lblsPrefix.length = frame.entries.length ∧
  frame.vs.length ≤ fnInfo.numSlots.toNat ∧
  (∀ idx, idx < frame.entries.length →
    ∃ ts b infoLbl,
      frame.entries[idx]? = some ⟨ts, b⟩ ∧
      lblsPrefix[idx]? = some infoLbl ∧
      infoLbl.savedDepth = frame.vs.length ∧
      infoLbl.arity = ts.length ∧
      fnInfo.entry.toNat ≤ infoLbl.pc ∧
      infoLbl.pc + QbeToRB64.size
        { depth := frame.vs.length + ts.length, lbls := fullLbls.map (·.savedDepth) } b ≤
        fnInfo.entry.toNat + fnInfo.codeLen.toNat ∧
      QbeToRB64.reqSlotsTFlat
        { depth := frame.vs.length + ts.length, lbls := fullLbls.map (·.savedDepth) } b ≤
        fnInfo.numSlots.toNat ∧
      RB64CodeAt R infoLbl.pc
        { depth := frame.vs.length + ts.length, lbls := fullLbls, fnTable := fnTable } b ∧
      tflatFiSupported sigs b = true ∧
      tflatNoCallTable b = true)

/-- Correspondence between the interpreter group stack `ls` and compiled `ctx.lbls`. -/
@[expose] def RB64LblRel (R : RB64.Prog) (sigs : List SigEntry) (fnInfo : RB64.FnInfo)
    (fnTable : List FnEntry) {rs : List Ty} :
    List (GroupFrame rs) → List LblInfo → Prop
  | [], [] => True
  | frame :: rest, lbls =>
    ∃ lblsPrefix restLbls,
      lbls = lblsPrefix ++ restLbls ∧
      RB64LblFrameOk R sigs fnInfo fnTable frame lblsPrefix lbls ∧
      RB64LblRel R sigs fnInfo fnTable rest restLbls
  | _, _ => False

private theorem pushTBlocks_mem_supported (sigs : List SigEntry) {rs : List Ty} :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
    (acc : List ((_ : List Ty) × TFlat rs)) →
    tblocksFiSupported sigs bodies = true →
    (∀ e ∈ acc, tflatFiSupported sigs e.2 = true) →
    ∀ e ∈ pushTBlocks bodies acc, tflatFiSupported sigs e.2 = true
  | _, .nil, _, _, hacc, e, he => hacc e he
  | _, .cons b bs, acc, hsup, hacc, e, he => by
    simp only [tblocksFiSupported, Bool.and_eq_true] at hsup
    apply pushTBlocks_mem_supported sigs bs _ hsup.2 _ e he
    intro x hx; simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hsup.1
    · exact hacc x hx

private theorem pushTBlocks_mem_noCallTable {rs : List Ty} :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
    (acc : List ((_ : List Ty) × TFlat rs)) →
    tblocksNoCallTable bodies = true →
    (∀ e ∈ acc, tflatNoCallTable e.2 = true) →
    ∀ e ∈ pushTBlocks bodies acc, tflatNoCallTable e.2 = true
  | _, .nil, _, _, hacc, e, he => hacc e he
  | _, .cons b bs, acc, hnc, hacc, e, he => by
    simp only [tblocksNoCallTable, Bool.and_eq_true] at hnc
    apply pushTBlocks_mem_noCallTable bs _ hnc.2 _ e he
    intro x hx; simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hnc.1
    · exact hacc x hx

private theorem rb64_emit_ctTable_irrel (base : Nat) (ctx1 ctx2 : Ctx)
    (hd : ctx1.depth = ctx2.depth) (hl : ctx1.lbls = ctx2.lbls) (hf : ctx1.fnTable = ctx2.fnTable)
    {rs : List Ty} : (tf : TFlat rs) → QbeToRB64.emit base ctx1 tf = QbeToRB64.emit base ctx2 tf
  | .let_ (ts := ts) op k => by
    dsimp only [QbeToRB64.emit]; rw [hd]
    congr 1; exact rb64_emit_ctTable_irrel _ (ctx1.pushDepth ts.length) (ctx2.pushDepth ts.length)
      (by simp [Ctx.pushDepth, hd]) hl hf k
  | .load t a k => by
    dsimp only [QbeToRB64.emit]; rw [hd]
    congr 1; exact rb64_emit_ctTable_irrel _ (ctx1.pushDepth 1) (ctx2.pushDepth 1)
      (by simp [Ctx.pushDepth, hd]) hl hf k
  | .store v a k => by
    dsimp only [QbeToRB64.emit]; rw [hd]
    congr 1; exact rb64_emit_ctTable_irrel _ ctx1 ctx2 hd hl hf k
  | .call f bs args k _ => by
    dsimp only [QbeToRB64.emit]; rw [hd, hf]
    congr 1; exact rb64_emit_ctTable_irrel _ (ctx1.pushDepth bs.length) (ctx2.pushDepth bs.length)
      (by simp [Ctx.pushDepth, hd]) hl hf k
  | .callTable _ _ _ _ _ => rfl
  | .roAddr _ _ => rfl
  | .stackalloc _ _ _ _ _ => rfl
  | .jnz (.imm true) t _ => rb64_emit_ctTable_irrel base ctx1 ctx2 hd hl hf t
  | .jnz (.imm false) _ e => rb64_emit_ctTable_irrel base ctx1 ctx2 hd hl hf e
  | .jnz (.var i) t e => by
    dsimp only [QbeToRB64.emit, Ctx.toDepth]; rw [hd, hl]
    congr 1; congr 1
    · exact rb64_emit_ctTable_irrel _ ctx1 ctx2 hd hl hf e
    · exact rb64_emit_ctTable_irrel _ ctx1 ctx2 hd hl hf t
  | .jump j args => by dsimp only [QbeToRB64.emit]; rw [hd, hl]
  | .ret vs => by dsimp only [QbeToRB64.emit]; rw [hd]
  | .exit _ _ | .hlt => rfl
  | .group bodies k => by
    dsimp only [QbeToRB64.emit]; rw [hd, hl]
    congr 1
    · apply rb64_emit_ctTable_irrel
      · rfl
      · rfl
      · exact hf
    · apply rb64_emitBlocks_ctTable_irrel
      · rfl
      · rfl
      · exact hf
where
  rb64_emitBlocks_ctTable_irrel (base : Nat) (ctx1 ctx2 : Ctx)
      (hd : ctx1.depth = ctx2.depth) (hl : ctx1.lbls = ctx2.lbls) (hf : ctx1.fnTable = ctx2.fnTable)
      {rs : List Ty} : {sig : List (List Ty)} → (bs : TBlocks rs sig) →
      QbeToRB64.emitBlocks base ctx1 bs = QbeToRB64.emitBlocks base ctx2 bs
    | _, .nil => rfl
    | _, .cons (ts := ts) b bs => by
      dsimp only [QbeToRB64.emitBlocks]
      have hb := rb64_emit_ctTable_irrel base (ctx1.pushDepth ts.length) (ctx2.pushDepth ts.length)
        (by simp [Ctx.pushDepth, hd]) hl hf b
      rw [hb]
      congr 1
      exact rb64_emitBlocks_ctTable_irrel _ ctx1 ctx2 hd hl hf bs

theorem rb64LblRel_group {R : RB64.Prog} {sigs : List SigEntry} {fnInfo : RB64.FnInfo}
    {rs : List Ty} {sig : List (List Ty)} {pc : Nat} {ctx : Ctx}
    {ls : List (GroupFrame rs)} {vs : List ((t : Ty) × Val t)}
    {bodies : TBlocks rs sig} {k : TFlat rs}
    (hlbl : RB64LblRel R sigs fnInfo ctx.fnTable ls ctx.lbls)
    (hcode : RB64CodeAt R pc ctx (.group bodies k))
    (hlo : fnInfo.entry.toNat ≤ pc)
    (hhi : pc + QbeToRB64.size ctx.toDepth (.group bodies k) ≤
      fnInfo.entry.toNat + fnInfo.codeLen.toNat)
    (hdepth : vs.length = ctx.depth) (hvsLe : vs.length ≤ fnInfo.numSlots.toNat)
    (hreq : QbeToRB64.reqSlotsTBlocks
      { depth := ctx.depth, lbls := pushGroupDepths ctx.depth sig (ctx.lbls.map (·.savedDepth)) }
      bodies ≤ fnInfo.numSlots.toNat)
    (hsup : tblocksFiSupported sigs bodies = true)
    (hnoct : tblocksNoCallTable bodies = true) :
    RB64LblRel R sigs fnInfo ctx.fnTable (GroupFrame.ofTBlocks bodies vs :: ls)
      (rb64GroupInnerCtx pc ctx bodies k).lbls := by
  let ctx' := rb64GroupInnerCtx pc ctx bodies k
  let dctx' : DepthCtx :=
    { depth := ctx.depth, lbls := pushGroupDepths ctx.depth sig (ctx.lbls.map (·.savedDepth)) }
  have hto : ctx'.toDepth = dctx' := rb64GroupInnerCtx_toDepth pc ctx bodies k
  let lblsPrefix := QbeToRB64.collectGroupLbls dctx' ctx.depth bodies
    (pc + QbeToRB64.size dctx' k) []
  have hlblEq : ctx'.lbls = lblsPrefix ++ ctx.lbls := by
    dsimp only [ctx', rb64GroupInnerCtx, lblsPrefix]
    exact rb64_collectGroupLbls_append dctx' ctx.depth bodies _ ctx.lbls
  refine ⟨lblsPrefix, ctx.lbls, hlblEq, ?_, hlbl⟩
  have hlenEnt : (pushTBlocks bodies []).length = sig.length := pushTBlocks_length bodies
  have hlenPref : lblsPrefix.length = sig.length := by
    simpa [lblsPrefix] using rb64_collectGroupLbls_length dctx' ctx.depth bodies _ []
  refine ⟨by dsimp only [GroupFrame.ofTBlocks]; omega,
    by dsimp only [GroupFrame.ofTBlocks]; exact hvsLe, ?_⟩
  intro idx hidx
  dsimp only [GroupFrame.ofTBlocks] at hidx ⊢
  have hidxSig : idx < sig.length := by omega
  have hblocks := (rb64CodeAt_group hcode).2
  have hblocks' : RB64.CodeSliceAt R.code (pc + QbeToRB64.size dctx' k)
      (QbeToRB64.emitBlocks (pc + QbeToRB64.size dctx' k) ctx' bodies) := by
    rw [← hto]; exact hblocks
  have hlu := rb64CodeSliceAt_blocks_lookup ctx' ctx.depth bodies
    (pc + QbeToRB64.size dctx' k) hblocks' idx hidxSig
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
      have hsupB : tflatFiSupported sigs b = true :=
        pushTBlocks_mem_supported sigs bodies [] hsup (fun _ hm => by cases hm)
          ⟨ts, b⟩ (List.mem_of_getElem? he)
      have hnoctB : tflatNoCallTable b = true :=
        pushTBlocks_mem_noCallTable bodies [] hnoct (fun _ hm => by cases hm)
          ⟨ts, b⟩ (List.mem_of_getElem? he)
      have hreqB : QbeToRB64.reqSlotsTFlat (dctx'.pushDepth ts.length) b ≤
          fnInfo.numSlots.toNat :=
        pushTBlocks_mem_reqSlots dctx' bodies [] fnInfo.numSlots.toNat hreq
          (fun _ hm => by cases hm) ⟨ts, b⟩ (List.mem_of_getElem? he)
      have hszGrp : QbeToRB64.size ctx.toDepth (.group bodies k) =
          QbeToRB64.size dctx' k + QbeToRB64.sizeBlocks dctx' bodies := rfl
      have hfnCtx : ctx'.fnTable = ctx.fnTable := rfl
      have hbd : infoLbl.pc + QbeToRB64.size (dctx'.pushDepth ts.length) b ≤
          fnInfo.entry.toNat + fnInfo.codeLen.toNat := by omega
      have hpushTo : dctx'.pushDepth ts.length =
          { depth := vs.length + ts.length
            lbls := (rb64GroupInnerCtx pc ctx bodies k).lbls.map (·.savedDepth) } := by
        rw [← hto]; dsimp only [Ctx.toDepth, DepthCtx.pushDepth]; rw [hdepth]; rfl
      refine ⟨ts, b, infoLbl, rfl, rfl, hsd.trans hdepth.symm, har, by omega,
        ?_, ?_, ?_, hsupB, hnoctB⟩
      · rw [← hpushTo]; exact hbd
      · rw [← hpushTo]; exact hreqB
      · dsimp only [RB64CodeAt] at hcb ⊢
        rwa [rb64_emit_ctTable_irrel infoLbl.pc (ctx'.pushDepth ts.length)
          { depth := vs.length + ts.length, lbls := (rb64GroupInnerCtx pc ctx bodies k).lbls,
            fnTable := ctx.fnTable }
          (by simp [ctx', Ctx.pushDepth, rb64GroupInnerCtx, hdepth])
          rfl hfnCtx b] at hcb

theorem rb64LblRel_lookupLabel {R : RB64.Prog} {sigs : List SigEntry} {fnInfo : RB64.FnInfo}
    {fnTable : List FnEntry} {rs : List Ty} :
    ∀ {ls : List (GroupFrame rs)} {lbls : List LblInfo} {j : Nat}
      {ts' : List Ty} {b : TFlat rs} {vs_tgt : List ((t : Ty) × Val t)}
      {ls_tgt : List (GroupFrame rs)},
    RB64LblRel R sigs fnInfo fnTable ls lbls →
    lookupLabel ls j = some ⟨ts', b, vs_tgt, ls_tgt⟩ →
    ∃ infoLbl lbls_tgt,
      listLblGet? lbls j = some infoLbl ∧
      infoLbl.savedDepth = vs_tgt.length ∧
      vs_tgt.length ≤ fnInfo.numSlots.toNat ∧
      infoLbl.arity = ts'.length ∧
      fnInfo.entry.toNat ≤ infoLbl.pc ∧
      infoLbl.pc + QbeToRB64.size
        { depth := vs_tgt.length + ts'.length, lbls := lbls_tgt.map (·.savedDepth) } b ≤
        fnInfo.entry.toNat + fnInfo.codeLen.toNat ∧
      QbeToRB64.reqSlotsTFlat
        { depth := vs_tgt.length + ts'.length, lbls := lbls_tgt.map (·.savedDepth) } b ≤
        fnInfo.numSlots.toNat ∧
      RB64CodeAt R infoLbl.pc
        { depth := vs_tgt.length + ts'.length, lbls := lbls_tgt, fnTable := fnTable } b ∧
      tflatFiSupported sigs b = true ∧
      tflatNoCallTable b = true ∧
      RB64LblRel R sigs fnInfo fnTable ls_tgt lbls_tgt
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
          ⟨ts1, b1, infoLbl, he1, hl1, hsd, har, hpc1, hpc2, hreqB, hcb, hsupB, hnoctB⟩
        rw [he] at he1
        simp only [Option.some.injEq, Sigma.mk.injEq] at he1
        rcases he1 with ⟨rfl, heqB⟩
        have hb1 : b1 = b0 := (eq_of_heq (by simpa using heqB)).symm
        subst hb1
        have hgetLbl : listLblGet? (lblsPrefix ++ restLbls) j = some infoLbl := by
          rw [listLblGet?_eq_getElem?, List.getElem?_append_left (by omega)]
          exact hl1
        exact ⟨infoLbl, lblsPrefix ++ restLbls, hgetLbl, hsd, hvsLe, har, hpc1, hpc2, hreqB,
          hcb, hsupB, hnoctB, ⟨lblsPrefix, restLbls, rfl, ⟨hlenPref, hvsLe, hall⟩, hrest⟩⟩
    · rename_i hnj
      have hih := rb64LblRel_lookupLabel hrest hlu
      rcases hih with ⟨infoLbl, lbls_tgt, hgetR, hrest'⟩
      have hgetLbl : listLblGet? (lblsPrefix ++ restLbls) j = some infoLbl := by
        rw [listLblGet?_eq_getElem?, List.getElem?_append_right (by omega), hlenPref,
          ← listLblGet?_eq_getElem?]
        exact hgetR
      exact ⟨infoLbl, lbls_tgt, hgetLbl, hrest'⟩

/-! ## 3. RB64 `materializeArg`, `emitArgsTo`, and `emitJumpMoves` Execution -/

theorem rb64_reachIn_materializeArg {R : RB64.Prog} {s : AVM.State} {vs : List ((t : Ty) × Val t)}
    {scratch numSlots : Nat} {t : Ty} {a : Arg K t} {v : Val t}
    (hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.materializeArg vs.length scratch a).1)
    (hrel : EnvRel vs s.frame)
    (ha : evalArg vs a = some v)
    (hsc_ge : vs.length ≤ scratch)
    (hsc_lt : scratch + argImmCost a ≤ numSlots)
    (h65 : numSlots < 65536)
    (hlen : s.frame.length = numSlots) :
    ∃ frame',
      let res := QbeToRB64.materializeArg vs.length scratch a
      let s' : AVM.State := { s with pc := s.pc + res.1.length, frame := frame' }
      RB64.ReachIn R res.1.length s s' ∧
        s'.frame.length = numSlots ∧
        EnvRel vs s'.frame ∧
        (∀ k, k < scratch → s'.frame[k]? = s.frame[k]?) ∧
        AVM.frameGet s'.frame res.2.1 = encVal v ∧
        res.2.2 = scratch + argImmCost a := by
  cases a with
  | var i =>
    dsimp only [QbeToRB64.materializeArg, argImmCost]
    refine ⟨s.frame, RB64.reachIn_zero R s, hlen, hrel, fun _ _ => rfl, ?_, rfl⟩
    exact envRel_lookupV hrel (by omega) ha
  | imm c =>
    dsimp only [QbeToRB64.materializeArg, argImmCost, evalArg] at ha ⊢
    injection ha with ha; subst ha
    have hget := RB64.codeSliceAt_head hcode
    have hstep := RB64.step_of_codeAt_movi (P := R) (s := s) hget
    refine ⟨AVM.frameSet s.frame (UInt16.ofNat scratch) (encVal c), RB64.reachIn_step hstep,
      by rw [frameSet_length]; exact hlen,
      envRel_frameSet_ge hrel (by rw [u16_toNat_ofNat_lt (by omega)]; exact hsc_ge) (encVal c),
      fun k hk => by
        dsimp only [AVM.frameSet]
        exact List.getElem?_set_ne (by rw [u16_toNat_ofNat_lt (by omega)]; omega),
      ?_, rfl⟩
    dsimp only [argImmCost] at hsc_lt
    exact frameGet_frameSet_self (encVal c) (by rw [u16_toNat_ofNat_lt (by omega), hlen]; omega)

private def rb64EvalJumpSrc (frame : List UInt64) : JumpSrc → UInt64
  | .slot s => AVM.frameGet frame s
  | .imm v => v

private theorem rb64_emitSrcMove_step {R : RB64.Prog} {s : AVM.State} {d : Slot} {src : JumpSrc}
    (hcode : R.code[s.pc]? = some (QbeToRB64.emitSrcMove d src)) :
    RB64.step R s =
      .next { s with
        pc := s.pc + 1
        frame := AVM.frameSet s.frame d (rb64EvalJumpSrc s.frame src) } := by
  cases src with
  | slot sv => exact RB64.step_of_codeAt_mov hcode
  | imm v => exact RB64.step_of_codeAt_movi hcode

theorem rb64_reachIn_emitArgsTo {R : RB64.Prog} {vs : List ((t : Ty) × Val t)} {numSlots : Nat}
    (h65 : numSlots < 65536) :
    {ts : List Ty} → (dstBase : Nat) → (args : Tup (Arg K) ts) → (vargs : Tup Val ts) →
    (s : AVM.State) →
    RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitArgsTo vs.length dstBase args) →
    EnvRel vs s.frame →
    evalArgs vs args = some vargs →
    vs.length ≤ dstBase →
    dstBase + ts.length ≤ numSlots →
    s.frame.length = numSlots →
    RB64.ReachIn R ts.length s
      { s with pc := s.pc + ts.length, frame := AVM.writeSlice s.frame dstBase (encTup vargs) }
  | [], _, (), (), s, _, _, _, _, _, _ => by
    simpa [encTup, AVM.writeSlice] using RB64.reachIn_zero R s
  | _ :: ts, dstBase, (a, as), (_, _), s, hcode, hrel, hev, hle, hbd, hlen => by
    dsimp only [evalArgs, Option.bind_eq_bind] at hev
    cases ha : evalArg vs a with
    | none => rw [ha] at hev; cases hev
    | some va =>
      cases has : evalArgs vs as with
      | none => rw [ha, has] at hev; cases hev
      | some vas =>
        rw [ha, has] at hev
        simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hev
        rcases hev with ⟨rfl, rfl⟩
        dsimp only [QbeToRB64.emitArgsTo] at hcode
        rcases RB64.codeSliceAt_cons.mp hcode with ⟨hget, hrest⟩
        have harg := envRel_evalArg hrel (by omega) ha
        have hval : rb64EvalJumpSrc s.frame (jumpSrcOfArg vs.length a) = encVal va := by
          cases a with
          | var i => exact harg.1
          | imm c => exact harg
        have hstep1 := RB64.reachIn_step (rb64_emitSrcMove_step hget)
        rw [hval] at hstep1
        let frame1 := AVM.frameSet s.frame (UInt16.ofNat dstBase) (encVal va)
        let s1 : AVM.State := { s with pc := s.pc + 1, frame := frame1 }
        have hrel1 : EnvRel vs s1.frame :=
          envRel_frameSet_ge hrel (s := UInt16.ofNat dstBase)
            (by rw [u16_toNat_ofNat_lt (by omega)]; exact hle) (encVal va)
        have hih := rb64_reachIn_emitArgsTo h65 (dstBase + 1) as vas s1 hrest hrel1 has
          (by omega) (by simp only [List.length_cons] at hbd; omega)
          (by simp [s1, frame1, frameSet_length, hlen])
        have hcomb := RB64.reachIn_trans hstep1 hih
        simp only [List.length_cons, Nat.add_comm ts.length 1] at hcomb ⊢
        simpa [s1, frame1, AVM.frameSet, UInt16.toNat_ofNat',
          Nat.mod_eq_of_lt (by omega : dstBase < 65536), encTup, AVM.writeSlice,
          Nat.add_assoc] using hcomb

private theorem rb64_jumpSrcOfArg_slot_lt {vs : List ((t : Ty) × Val t)} (h65 : vs.length < 65536)
    {t : Ty} {a : Arg K t} {va : Val t} (ha : evalArg vs a = some va) :
    ∀ s, jumpSrcOfArg vs.length a = .slot s → s.toNat < vs.length := by
  intro s hs
  cases a with
  | var i =>
    dsimp only [jumpSrcOfArg] at hs; injection hs with hseq; subst hseq
    dsimp only [evalArg, lookupV] at ha; rw [listGet?_eq_getElem?] at ha
    cases hg : vs[i]? with
    | none => rw [hg] at ha; cases ha
    | some _ =>
      have hi : i < vs.length :=
        Nat.lt_of_not_ge (fun hge => by rw [List.getElem?_eq_none hge] at hg; cases hg)
      exact (slotOf_toNat hi h65).2
  | imm _ => cases hs

private theorem rb64_collectJumpMoves_props {vs : List ((t : Ty) × Val t)}
    (h65 : vs.length < 65536) :
    ∀ {ts : List Ty} (dstBase : Nat) (args : Tup (Arg K) ts) (vargs : Tup Val ts),
    evalArgs vs args = some vargs →
    dstBase + ts.length ≤ 65536 →
    (collectJumpMoves vs.length dstBase args).length ≤ ts.length ∧
    (∀ m ∈ collectJumpMoves vs.length dstBase args,
      dstBase ≤ m.1.toNat ∧ m.1.toNat < dstBase + ts.length ∧
      ∀ s, m.2 = .slot s → s.toNat < vs.length) ∧
    (collectJumpMoves vs.length dstBase args).Pairwise (fun a b => a.1.toNat < b.1.toNat)
  | [] => fun _ _ _ _ _ => ⟨Nat.le_refl _, (fun _ hm => by cases hm), List.Pairwise.nil⟩
  | _ :: ts => fun dstBase (a, as) (_, _) hev hbd => by
    dsimp only [evalArgs, Option.bind_eq_bind] at hev
    cases ha : evalArg vs a with
    | none => rw [ha] at hev; cases hev
    | some va =>
      cases has : evalArgs vs as with
      | none => rw [ha, has] at hev; cases hev
      | some vas =>
        rw [ha, has] at hev
        simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hev
        rcases hev with ⟨rfl, rfl⟩
        have hsrc := rb64_jumpSrcOfArg_slot_lt h65 ha
        have ⟨hlenR, hmemR, hpwR⟩ := rb64_collectJumpMoves_props h65 (dstBase + 1) as vas has
          (by simp only [List.length_cons] at hbd; omega)
        have hdstTo : (UInt16.ofNat dstBase).toNat = dstBase :=
          u16_toNat_ofNat_lt (by simp only [List.length_cons] at hbd; omega)
        dsimp only [collectJumpMoves]
        cases hjs : jumpSrcOfArg vs.length a with
        | imm _ =>
          refine ⟨by simp only [List.length_cons]; omega, fun m hm => ?_,
            List.Pairwise.cons (fun b hb => by
              dsimp only; rw [hdstTo]; rcases hmemR b hb with ⟨h1, _, _⟩; omega) hpwR⟩
          simp only [List.mem_cons] at hm
          rcases hm with rfl | hm
          · exact ⟨by dsimp only; rw [hdstTo]; omega,
              by dsimp only; rw [hdstTo]; simp only [List.length_cons]; omega,
              fun _ hs => by cases hs⟩
          · rcases hmemR m hm with ⟨h1, h2, h3⟩
            exact ⟨by omega, by simp only [List.length_cons]; omega, h3⟩
        | slot sv =>
          by_cases heq : UInt16.ofNat dstBase == sv
          · simp only [heq, ↓reduceIte]
            refine ⟨by simp only [List.length_cons]; omega, fun m hm => ?_, hpwR⟩
            rcases hmemR m hm with ⟨h1, h2, h3⟩
            exact ⟨by omega, by simp only [List.length_cons]; omega, h3⟩
          · simp only [heq, Bool.false_eq_true, ↓reduceIte]
            refine ⟨by simp only [List.length_cons]; omega, fun m hm => ?_,
              List.Pairwise.cons (fun b hb => by
                dsimp only; rw [hdstTo]; rcases hmemR b hb with ⟨h1, _, _⟩; omega) hpwR⟩
            simp only [List.mem_cons] at hm
            rcases hm with rfl | hm
            · exact ⟨by dsimp only; rw [hdstTo]; omega,
                by dsimp only; rw [hdstTo]; simp only [List.length_cons]; omega,
                fun s hs => by injection hs with hseq; subst hseq; exact hsrc sv hjs⟩
            · rcases hmemR m hm with ⟨h1, h2, h3⟩
              exact ⟨by omega, by simp only [List.length_cons]; omega, h3⟩

private theorem rb64_collectJumpMoves_tgt_values {vs : List ((t : Ty) × Val t)}
    {frame finFrame : List UInt64} {numSlots : Nat}
    (hrel : EnvRel vs frame) (hvs : vs.length ≤ numSlots) (h65 : numSlots < 65536) :
    ∀ {ts : List Ty} (dstBase : Nat) (args : Tup (Arg K) ts) (vargs : Tup Val ts),
    evalArgs vs args = some vargs →
    dstBase + ts.length ≤ numSlots →
    (∀ m ∈ collectJumpMoves vs.length dstBase args,
      finFrame[m.1.toNat]? = some (rb64EvalJumpSrc frame m.2)) →
    (∀ idx, dstBase ≤ idx → idx < dstBase + ts.length →
      (∀ m ∈ collectJumpMoves vs.length dstBase args, idx ≠ m.1.toNat) →
      finFrame[idx]? = frame[idx]?) →
    ∀ k, k < ts.length → finFrame[dstBase + k]? = (encTup vargs)[k]?
  | [], _, (), (), _, _, _, _, _, hk => by cases hk
  | _ :: ts, dstBase, (a, as), (_, _), hev, hbd, hmov, hnot, k, hk => by
    dsimp only [evalArgs, Option.bind_eq_bind] at hev
    cases ha : evalArg vs a with
    | none => rw [ha] at hev; cases hev
    | some va =>
      cases has : evalArgs vs as with
      | none => rw [ha, has] at hev; cases hev
      | some vas =>
        rw [ha, has] at hev
        simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hev
        rcases hev with ⟨rfl, rfl⟩
        have hdstTo : (UInt16.ofNat dstBase).toNat = dstBase :=
          u16_toNat_ofNat_lt (by simp only [List.length_cons] at hbd; omega)
        have hrestProps := rb64_collectJumpMoves_props (vs := vs) (by omega) (dstBase + 1) as vas
          has (by simp only [List.length_cons] at hbd; omega)
        have jev : rb64EvalJumpSrc frame (jumpSrcOfArg vs.length a) = encVal va ∧
            (∀ s, jumpSrcOfArg vs.length a = .slot s → s.toNat < vs.length) := by
          refine ⟨?_, rb64_jumpSrcOfArg_slot_lt (by omega) ha⟩
          cases a with
          | var i => exact (envRel_evalArg hrel (by omega) ha).1
          | imm c => dsimp only [evalArg] at ha; injection ha with hc; subst hc; rfl
        cases k with
        | zero =>
          rw [Nat.add_zero]
          dsimp only [encTup, List.getElem?_cons_zero]
          dsimp only [collectJumpMoves] at hmov hnot
          cases hjs : jumpSrcOfArg vs.length a with
          | imm immv =>
            rw [hjs] at hmov jev
            have h0 := hmov _ List.mem_cons_self
            rw [hdstTo, jev.1] at h0; exact h0
          | slot sv =>
            rw [hjs] at hmov hnot
            by_cases heq : UInt16.ofNat dstBase == sv
            · simp only [heq, ↓reduceIte] at hmov hnot
              have hnotD : ∀ m ∈ collectJumpMoves vs.length (dstBase + 1) as,
                  dstBase ≠ m.1.toNat := fun m hm heqM => by
                rcases hrestProps.2.1 m hm with ⟨h1, _, _⟩; omega
              have hf0 := hnot dstBase (Nat.le_refl _)
                (by simp only [List.length_cons]; omega) hnotD
              have hsvEq : sv.toNat = dstBase := by
                rw [beq_iff_eq] at heq; rw [← heq, hdstTo]
              have hsvLt : sv.toNat < frame.length :=
                Nat.lt_of_lt_of_le (jev.2 sv hjs) (envRel_length hrel)
              have hfg : AVM.frameGet frame sv = encVal va := by rw [← jev.1, hjs]; rfl
              dsimp only [AVM.frameGet, List.getD] at hfg
              rw [List.getElem?_eq_getElem hsvLt] at hfg
              rw [hf0, ← hsvEq, List.getElem?_eq_getElem hsvLt]
              exact congrArg some hfg
            · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hmov
              rw [hjs] at jev
              have h0 := hmov _ List.mem_cons_self
              rw [hdstTo, jev.1] at h0; exact h0
        | succ k' =>
          simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
          dsimp only [encTup, List.getElem?_cons_succ]
          rw [show dstBase + (k' + 1) = (dstBase + 1) + k' by omega]
          apply rb64_collectJumpMoves_tgt_values hrel hvs h65 (dstBase + 1) as vas has
            (by simp only [List.length_cons] at hbd; omega)
          · intro m hm
            apply hmov m
            dsimp only [collectJumpMoves]
            cases jumpSrcOfArg vs.length a with
            | imm _ => exact List.mem_cons_of_mem _ hm
            | slot sv =>
              by_cases heq2 : UInt16.ofNat dstBase == sv
              · simp only [heq2, ↓reduceIte]; exact hm
              · simp only [heq2, Bool.false_eq_true, ↓reduceIte]; exact List.mem_cons_of_mem _ hm
          · intro idx hge hlt hnotR
            apply hnot idx (by omega) (by simp only [List.length_cons]; omega)
            intro m hm
            dsimp only [collectJumpMoves] at hm
            cases hjs3 : jumpSrcOfArg vs.length a with
            | imm _ =>
              rw [hjs3] at hm; simp only [List.mem_cons] at hm
              rcases hm with rfl | hm
              · rw [hdstTo]; omega
              · exact hnotR m hm
            | slot sv =>
              rw [hjs3] at hm
              by_cases heq : UInt16.ofNat dstBase == sv
              · simp only [heq, ↓reduceIte] at hm; exact hnotR m hm
              · simp only [heq, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hm
                rcases hm with rfl | hm
                · rw [hdstTo]; omega
                · exact hnotR m hm
          · exact hk

private theorem rb64_reachIn_jumpMoves_direct {R : RB64.Prog} {numSlots : Nat}
    (origFrame : List UInt64) :
    ∀ (ms : List (Slot × JumpSrc)) (written : List Slot) (s : AVM.State),
    (∀ m ∈ ms, m.1.toNat < numSlots) →
    ms.Pairwise (fun a b => a.1.toNat < b.1.toNat) →
    noOverwrite written ms = true →
    (∀ w : Slot, w ∉ written → s.frame[w.toNat]? = origFrame[w.toNat]?) →
    s.frame.length = numSlots →
    RB64.CodeSliceAt R.code s.pc (ms.map fun (d, src) => QbeToRB64.emitSrcMove d src) →
    ∃ frame',
      RB64.ReachIn R ms.length s { s with pc := s.pc + ms.length, frame := frame' } ∧
      frame'.length = numSlots ∧
      (∀ m ∈ ms, frame'[m.1.toNat]? = some (rb64EvalJumpSrc origFrame m.2)) ∧
      (∀ k, (∀ m ∈ ms, k ≠ m.1.toNat) → frame'[k]? = s.frame[k]?)
  | [] => fun _ s _ _ _ _ hlen _ =>
    ⟨s.frame, by simpa using RB64.reachIn_zero R s, hlen, (fun _ hm => by cases hm), fun _ _ => rfl⟩
  | (d, src) :: rest => fun written s hltD hpw hno hpres hlen hcode => by
    dsimp only [List.map_cons] at hcode
    rcases RB64.codeSliceAt_cons.mp hcode with ⟨hget, hc2⟩
    simp only [noOverwrite, Bool.and_eq_true] at hno
    rcases hno with ⟨hok, hnoR⟩
    have hsrcEq : rb64EvalJumpSrc s.frame src = rb64EvalJumpSrc origFrame src := by
      cases src with
      | imm _ => rfl
      | slot sv =>
        simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hok
        dsimp only [rb64EvalJumpSrc, AVM.frameGet, List.getD]
        rw [hpres sv hok]
    have hstep1 := RB64.reachIn_step (rb64_emitSrcMove_step hget)
    rw [hsrcEq] at hstep1
    let frame1 := AVM.frameSet s.frame d (rb64EvalJumpSrc origFrame src)
    let s1 : AVM.State := { s with pc := s.pc + 1, frame := frame1 }
    have hdLt : d.toNat < numSlots := hltD (d, src) List.mem_cons_self
    have hpw' := List.pairwise_cons.mp hpw
    have hpres1 : ∀ w : Slot, w ∉ d :: written → s1.frame[w.toNat]? = origFrame[w.toNat]? := by
      intro w hw; simp only [List.mem_cons, not_or] at hw
      dsimp only [s1, frame1, AVM.frameSet]
      rw [List.getElem?_set_ne (fun he => hw.1 (UInt16.toNat.inj he.symm))]
      exact hpres w hw.2
    have hih := rb64_reachIn_jumpMoves_direct (R := R) (numSlots := numSlots) origFrame rest
      (d :: written) s1 (fun m hm => hltD m (List.mem_cons_of_mem _ hm)) hpw'.2 hnoR hpres1
      (by simp [s1, frame1, frameSet_length, hlen]) hc2
    rcases hih with ⟨frame', hrR, hlen', hmemR, hnotR⟩
    have hcomb := RB64.reachIn_trans hstep1 hrR
    have heq_st : { s1 with pc := s1.pc + rest.length, frame := frame' } =
        { s with pc := s.pc + ((d, src) :: rest).length, frame := frame' } := by
      simp only [s1, List.length_cons, Nat.add_assoc, Nat.add_comm 1 rest.length]
    rw [heq_st, show 1 + rest.length = ((d, src) :: rest).length by
      simp only [List.length_cons, Nat.add_comm]] at hcomb
    refine ⟨frame', hcomb, hlen', fun m hm => ?_, fun k hk => ?_⟩
    · simp only [List.mem_cons] at hm
      rcases hm with rfl | hm
      · have hnotD : ∀ m' ∈ rest, d.toNat ≠ m'.1.toNat := fun m' hm' he => by
          have hltM := hpw'.1 m' hm'; dsimp only at hltM; omega
        rw [hnotR d.toNat hnotD]
        dsimp only [s1, frame1, AVM.frameSet]
        exact List.getElem?_set_self (by omega)
      · exact hmemR m hm
    · rw [hnotR k (fun m hm => hk m (List.mem_cons_of_mem _ hm))]
      dsimp only [s1, frame1, AVM.frameSet]
      exact List.getElem?_set_ne (hk (d, src) List.mem_cons_self).symm

private theorem rb64_reachIn_jumpPhase1_take {R : RB64.Prog} {numSlots : Nat}
    (h65 : numSlots < 65536) (s : AVM.State) (ms : List (Slot × JumpSrc))
    (scratchBase depth : Nat)
    (hcode : RB64.CodeSliceAt R.code s.pc
      (ms.mapIdx fun i (_, src) => QbeToRB64.emitSrcMove (UInt16.ofNat (scratchBase + i)) src))
    (hlen : s.frame.length = numSlots)
    (hdep : depth ≤ scratchBase) (hscBd : scratchBase + ms.length ≤ numSlots)
    (hsrcLt : ∀ m ∈ ms, ∀ sv, m.2 = .slot sv → sv.toNat < depth) :
    ∀ n, n ≤ ms.length →
    ∃ s1,
      RB64.ReachIn R n s s1 ∧
      s1.pc = s.pc + n ∧ s1.stk = s.stk ∧ s1.mem = s.mem ∧ s1.retCount = s.retCount ∧
      s1.frame.length = numSlots ∧
      (∀ u, u < scratchBase → s1.frame[u]? = s.frame[u]?) ∧
      (∀ i, i < n → s1.frame[scratchBase + i]? =
        ms[i]?.map (fun m => rb64EvalJumpSrc s.frame m.2))
  | 0 => fun _ =>
    ⟨s, RB64.reachIn_zero R s, rfl, rfl, rfl, rfl, hlen, fun _ _ => rfl, fun _ hi => by cases hi⟩
  | k + 1 => fun hle => by
    have hih := rb64_reachIn_jumpPhase1_take h65 s ms scratchBase depth hcode hlen hdep hscBd
      hsrcLt k (by omega)
    rcases hih with ⟨sk, hrk, hpck, hstkk, hmemk, hrck, hflenk, hpresK, hvalsK⟩
    have hltK : k < ms.length := by omega
    have hins : (ms.mapIdx fun i (_, src) =>
        QbeToRB64.emitSrcMove (UInt16.ofNat (scratchBase + i)) src)[k]? =
        some (QbeToRB64.emitSrcMove (UInt16.ofNat (scratchBase + k)) ms[k].2) := by
      rw [List.getElem?_mapIdx, List.getElem?_eq_getElem hltK]; rfl
    have hgetK : R.code[sk.pc]? =
        some (QbeToRB64.emitSrcMove (UInt16.ofNat (scratchBase + k)) ms[k].2) := by
      rw [hpck]
      have hg := hcode k (by simp; exact hltK)
      rw [hins] at hg; exact hg
    have hsrcEq : rb64EvalJumpSrc sk.frame ms[k].2 = rb64EvalJumpSrc s.frame ms[k].2 := by
      cases hsrcK : ms[k].2 with
      | imm _ => rfl
      | slot sv =>
        have hsv : sv.toNat < scratchBase :=
          Nat.lt_of_lt_of_le (hsrcLt ms[k] (List.getElem_mem hltK) sv hsrcK) hdep
        dsimp only [rb64EvalJumpSrc, AVM.frameGet, List.getD]
        rw [hpresK sv.toNat hsv]
    have hstep := RB64.reachIn_step (rb64_emitSrcMove_step hgetK)
    rw [hsrcEq] at hstep
    let d := UInt16.ofNat (scratchBase + k)
    let frameNext := AVM.frameSet sk.frame d (rb64EvalJumpSrc s.frame ms[k].2)
    let sNext : AVM.State := { sk with pc := sk.pc + 1, frame := frameNext }
    have hdLt : d.toNat = scratchBase + k := u16_toNat_ofNat_lt (by omega)
    refine ⟨sNext, RB64.reachIn_trans hrk hstep,
      by dsimp only [sNext]; omega, hstkk, hmemk, hrck,
      by dsimp only [sNext, frameNext]; rw [frameSet_length]; exact hflenk,
      fun u hu => ?_, fun i hi => ?_⟩
    · dsimp only [sNext, frameNext, AVM.frameSet]
      rw [List.getElem?_set_ne (by omega)]; exact hpresK u hu
    · dsimp only [sNext, frameNext, AVM.frameSet]
      by_cases heq : i = k
      · subst heq
        rw [List.getElem?_eq_getElem hltK, ← hdLt, List.getElem?_set_self (by omega)]; rfl
      · rw [List.getElem?_set_ne (by omega)]; exact hvalsK i (by omega)

private theorem rb64_reachIn_jumpPhase2_take {R : RB64.Prog} (s : AVM.State)
    (origFrame : List UInt64) (ms : List (Slot × JumpSrc)) (scratchBase numSlots : Nat)
    (hcode : RB64.CodeSliceAt R.code s.pc
      (ms.mapIdx fun i (d, _) => RB64.Instr.mov d (UInt16.ofNat (scratchBase + i))))
    (hlen : s.frame.length = numSlots)
    (hpw : ms.Pairwise (fun a b => a.1.toNat < b.1.toNat))
    (hdLt : ∀ m ∈ ms, m.1.toNat < scratchBase)
    (hscBd : scratchBase + ms.length ≤ numSlots) (h65 : numSlots < 65536)
    (hvals1 : ∀ i, i < ms.length → s.frame[scratchBase + i]? =
      ms[i]?.map (fun m => rb64EvalJumpSrc origFrame m.2)) :
    ∀ n, n ≤ ms.length →
    ∃ s2,
      RB64.ReachIn R n s s2 ∧
      s2.pc = s.pc + n ∧ s2.stk = s.stk ∧ s2.mem = s.mem ∧ s2.retCount = s.retCount ∧
      s2.frame.length = numSlots ∧
      (∀ i, n ≤ i → i < ms.length → s2.frame[scratchBase + i]? = s.frame[scratchBase + i]?) ∧
      (∀ j, j < n → ∀ m, ms[j]? = some m →
        s2.frame[m.1.toNat]? = some (rb64EvalJumpSrc origFrame m.2)) ∧
      (∀ idx, idx < scratchBase → (∀ j, j < n → ∀ m, ms[j]? = some m → idx ≠ m.1.toNat) →
        s2.frame[idx]? = s.frame[idx]?)
  | 0 => fun _ =>
    ⟨s, RB64.reachIn_zero R s, rfl, rfl, rfl, rfl, hlen,
      fun _ _ _ => rfl, (fun _ hj => by cases hj), fun _ _ _ => rfl⟩
  | k + 1 => fun hle => by
    have hih := rb64_reachIn_jumpPhase2_take s origFrame ms scratchBase numSlots hcode hlen hpw hdLt
      hscBd h65 hvals1 k (by omega)
    rcases hih with ⟨sk, hrk, hpck, hstkk, hmemk, hrck, hflenk, hscPres, hvalsK, hnotK⟩
    have hltK : k < ms.length := by omega
    have hins : (ms.mapIdx fun i (d, _) => RB64.Instr.mov d (UInt16.ofNat (scratchBase + i)))[k]? =
        some (.mov ms[k].1 (UInt16.ofNat (scratchBase + k))) := by
      rw [List.getElem?_mapIdx, List.getElem?_eq_getElem hltK]; rfl
    have hgetK : R.code[sk.pc]? = some (.mov ms[k].1 (UInt16.ofNat (scratchBase + k))) := by
      rw [hpck]
      have hg := hcode k (by simp; exact hltK)
      rw [hins] at hg; exact hg
    have hscSlot : (UInt16.ofNat (scratchBase + k)).toNat = scratchBase + k :=
      u16_toNat_ofNat_lt (by omega)
    have hfg : AVM.frameGet sk.frame (UInt16.ofNat (scratchBase + k)) =
        rb64EvalJumpSrc origFrame ms[k].2 := by
      dsimp only [AVM.frameGet, List.getD]
      rw [hscSlot, hscPres k (Nat.le_refl _) hltK, hvals1 k hltK, List.getElem?_eq_getElem hltK]
      rfl
    have hstep := RB64.reachIn_step (RB64.step_of_codeAt_mov hgetK)
    rw [hfg] at hstep
    let frameNext := AVM.frameSet sk.frame ms[k].1 (rb64EvalJumpSrc origFrame ms[k].2)
    let sNext : AVM.State := { sk with pc := sk.pc + 1, frame := frameNext }
    have hmkLt : ms[k].1.toNat < scratchBase := hdLt ms[k] (List.getElem_mem hltK)
    refine ⟨sNext, RB64.reachIn_trans hrk hstep,
      by dsimp only [sNext]; omega, hstkk, hmemk, hrck,
      by dsimp only [sNext, frameNext]; rw [frameSet_length]; exact hflenk, ?_, ?_, ?_⟩
    · intro i hi1 hi2
      dsimp only [sNext, frameNext, AVM.frameSet]
      rw [List.getElem?_set_ne (by omega)]; exact hscPres i (by omega) hi2
    · intro j hj m hm
      dsimp only [sNext, frameNext, AVM.frameSet]
      by_cases hjk : j = k
      · subst hjk
        rw [List.getElem?_eq_getElem hltK, Option.some.injEq] at hm
        subst hm; exact List.getElem?_set_self (by omega)
      · have hne : m.1.toNat ≠ ms[k].1.toNat := by
          have hpw_get := List.pairwise_iff_getElem.mp hpw
          rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hm
          subst hm
          have := hpw_get j k (by omega) hltK (by omega); omega
        rw [List.getElem?_set_ne hne.symm]; exact hvalsK j (by omega) m hm
    · intro idx hidx hnot
      dsimp only [sNext, frameNext, AVM.frameSet]
      have hneK : idx ≠ ms[k].1.toNat :=
        hnot k (Nat.lt_succ_self k) ms[k] (List.getElem?_eq_getElem hltK)
      rw [List.getElem?_set_ne hneK.symm]
      exact hnotK idx hidx (fun j hj m hm => hnot j (by omega) m hm)

theorem rb64_reachIn_emitJumpMoves {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536) (h32 : info.entry.toNat + info.codeLen.toNat < 2 ^ 32)
    (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {ts : List Ty} (vs_tgt : List ((t : Ty) × Val t)) (tgtPc : Nat)
    (args : Tup (Arg K) ts) (vargs : Tup Val ts)
    (hcode : RB64.CodeSliceAt R.code s.pc
      (QbeToRB64.emitJumpMoves vs.length vs_tgt.length tgtPc args))
    (htgtHi : tgtPc < info.entry.toNat + info.codeLen.toNat)
    (hrel : EnvRel vs s.frame) (hrelTgt : EnvRel vs_tgt s.frame)
    (hsd : vs_tgt.length ≤ vs.length)
    (hreq : max vs.length (vs_tgt.length + ts.length) + ts.length ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (hev : evalArgs vs args = some vargs) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitJumpMoves vs.length vs_tgt.length tgtPc args).length s
        { s with pc := tgtPc, frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs_tgt.length + ts.length ≤ info.numSlots.toNat ∧
      EnvRel (pushTup vargs vs_tgt) frame' ∧
      (∀ k, k < vs_tgt.length → frame'[k]? = s.frame[k]?) := by
  have hsdLe : vs_tgt.length + ts.length ≤ info.numSlots.toNat := by omega
  have hdepth : vs.length ≤ info.numSlots.toNat := by omega
  have hslotP := rb64_collectJumpMoves_props (vs := vs) (by omega) vs_tgt.length args vargs hev
    (by omega)
  have htgt32 : (UInt32.ofNat tgtPc).toNat = tgtPc := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  dsimp only [QbeToRB64.emitJumpMoves] at hcode ⊢
  split at hcode
  · rename_i hno
    simp only [hno, ↓reduceIte]
    let moves := collectJumpMoves vs.length vs_tgt.length args
    have hc1 := rb64CodeSliceAt_append_left hcode
    have hc2 := rb64CodeSliceAt_append_right hcode
    rw [List.length_map] at hc2
    have hlenTot : (moves.map (fun (d, src) => QbeToRB64.emitSrcMove d src) ++
        [RB64.Instr.jmp (UInt32.ofNat tgtPc)]).length = moves.length + 1 := by simp
    have hdir := rb64_reachIn_jumpMoves_direct (R := R) (numSlots := info.numSlots.toNat)
      s.frame moves [] s (fun m hm => by rcases hslotP.2.1 m hm with ⟨_, h2, _⟩; omega)
      hslotP.2.2 hno (fun _ _ => rfl) hlen hc1
    rcases hdir with ⟨frame', hrMoves, hlen', hmem', hnot'⟩
    have hjmp := RB64.step_of_codeAt_jmp
      (s := { s with pc := s.pc + moves.length, frame := frame' })
      (rb64CodeSliceAt_singleton_get hc2)
    rw [htgt32] at hjmp
    have hcomb := RB64.reachIn_trans hrMoves (RB64.reachIn_step hjmp)
    rw [← hlenTot] at hcomb
    have hloPres : ∀ k, k < vs_tgt.length → frame'[k]? = s.frame[k]? := fun k hk =>
      hnot' k (fun m hm hkm => by rcases hslotP.2.1 m hm with ⟨h1, _, _⟩; omega)
    have htgtVals := rb64_collectJumpMoves_tgt_values hrel hdepth h65 vs_tgt.length args vargs hev
      (by omega) hmem' (fun idx _ _ hnot => hnot' idx hnot)
    refine ⟨frame', hcomb, hlen', hsdLe, ?_, hloPres⟩
    exact envRel_of_range vargs hrelTgt (hlen'.trans hlen.symm) (by rw [hlen]; omega)
      (by omega) hloPres htgtVals
  · rename_i hno
    simp only [hno, Bool.false_eq_true, ↓reduceIte]
    let moves := collectJumpMoves vs.length vs_tgt.length args
    let scratchBase := max vs.length (vs_tgt.length + ts.length)
    let phase1 := moves.mapIdx fun i (_, src) =>
      QbeToRB64.emitSrcMove (UInt16.ofNat (scratchBase + i)) src
    let phase2 := moves.mapIdx fun i (d, _) => RB64.Instr.mov d (UInt16.ofNat (scratchBase + i))
    have hlen1 : phase1.length = moves.length := by simp [phase1]
    have hlen2 : phase2.length = moves.length := by simp [phase2]
    have hc12 := rb64CodeSliceAt_append_left (xs := phase1 ++ phase2)
      (ys := [RB64.Instr.jmp (UInt32.ofNat tgtPc)]) (by simpa only [List.append_assoc] using hcode)
    have hc3 := rb64CodeSliceAt_append_right (xs := phase1 ++ phase2)
      (ys := [RB64.Instr.jmp (UInt32.ofNat tgtPc)]) (by simpa only [List.append_assoc] using hcode)
    rw [List.length_append, hlen1, hlen2] at hc3
    have hc1 := rb64CodeSliceAt_append_left hc12
    have hc2 := rb64CodeSliceAt_append_right hc12
    rw [hlen1] at hc2
    have hlenTot : (phase1 ++ phase2 ++ [RB64.Instr.jmp (UInt32.ofNat tgtPc)]).length =
        moves.length + moves.length + 1 := by simp [phase1, phase2, Nat.add_assoc]
    have hscBd : scratchBase + moves.length ≤ info.numSlots.toNat := by
      have := hslotP.1; dsimp only [scratchBase, moves]; omega
    have hp1 := rb64_reachIn_jumpPhase1_take h65 s moves scratchBase vs.length hc1 hlen
      (Nat.le_max_left _ _) hscBd (fun m hm sv hsv => (hslotP.2.1 m hm).2.2 sv hsv)
      moves.length (Nat.le_refl _)
    rcases hp1 with ⟨s1, hr1, hpc1, hstk1, hmem1, hrc1, hlen1f, hpres1, hvals1⟩
    have hc2' : RB64.CodeSliceAt R.code s1.pc phase2 := by rw [hpc1]; exact hc2
    have hp2 := rb64_reachIn_jumpPhase2_take s1 s.frame moves scratchBase info.numSlots.toNat hc2'
      hlen1f hslotP.2.2 (fun m hm => by
        rcases hslotP.2.1 m hm with ⟨_, h2, _⟩
        exact Nat.lt_of_lt_of_le h2 (Nat.le_max_right _ _))
      hscBd h65 hvals1 moves.length (Nat.le_refl _)
    rcases hp2 with ⟨s2, hr2, hpc2, hstk2, hmem2, hrc2, hlen2f, _, hvals2, hnot2⟩
    have hget3 : R.code[s2.pc]? = some (.jmp (UInt32.ofNat tgtPc)) := by
      have hg := rb64CodeSliceAt_singleton_get hc3
      rwa [← Nat.add_assoc, ← hpc1, ← hpc2] at hg
    have hjmp := RB64.step_of_codeAt_jmp hget3
    rw [htgt32] at hjmp
    have hstEq : { s2 with pc := tgtPc } = { s with pc := tgtPc, frame := s2.frame } := by
      cases s; cases s1; cases s2
      simp only at hstk1 hstk2 hmem1 hmem2 hrc1 hrc2
      subst hstk1; subst hstk2; subst hmem1; subst hmem2; subst hrc1; subst hrc2; rfl
    rw [hstEq] at hjmp
    have hcomb := RB64.reachIn_trans (RB64.reachIn_trans hr1 hr2) (RB64.reachIn_step hjmp)
    rw [← hlenTot] at hcomb
    have hmem2' : ∀ m ∈ moves, s2.frame[m.1.toNat]? = some (rb64EvalJumpSrc s.frame m.2) := by
      intro m hm; rcases List.getElem_of_mem hm with ⟨j, hj, hgetJ⟩
      exact hvals2 j hj m (by rw [List.getElem?_eq_getElem hj, hgetJ])
    have hnot2' : ∀ idx, idx < scratchBase → (∀ m ∈ moves, idx ≠ m.1.toNat) →
        s2.frame[idx]? = s.frame[idx]? := fun idx hidx hnotM => by
      rw [hnot2 idx hidx (fun j hj m hm => hnotM m (List.mem_of_getElem? hm)), hpres1 idx hidx]
    have hloPres : ∀ k, k < vs_tgt.length → s2.frame[k]? = s.frame[k]? := fun k hk =>
      hnot2' k (Nat.lt_of_lt_of_le hk (Nat.le_trans hsd (Nat.le_max_left _ _)))
        (fun m hm hkm => by rcases hslotP.2.1 m hm with ⟨h1, _, _⟩; omega)
    have htgtVals := rb64_collectJumpMoves_tgt_values hrel hdepth h65 vs_tgt.length args vargs hev
      (by omega) hmem2' (fun idx _ hlt hnotM =>
        hnot2' idx (Nat.lt_of_lt_of_le hlt (Nat.le_max_right _ _)) hnotM)
    refine ⟨s2.frame, hcomb, hlen2f, hsdLe, ?_, hloPres⟩
    exact envRel_of_range vargs hrelTgt (hlen2f.trans hlen.symm) (by rw [hlen]; omega)
      (by omega) hloPres htgtVals

/-! ## 4. Frozen Load, Store, and Return Soundness (`EmitLoad/Store/RetSound`) -/

private theorem bytes_cases_of_memSupported {n : Nat}
    (h : tyFiMemSupported (.bits n) = true) :
    0 < n ∧ n ≤ 64 ∧ ((n + 7) / 8 = 1 ∨ (n + 7) / 8 = 2 ∨ (n + 7) / 8 = 4 ∨ (n + 7) / 8 = 8) := by
  simp only [tyFiMemSupported, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  rcases h with ⟨⟨h0, hn⟩, hb⟩
  exact ⟨h0, hn, by omega⟩

private theorem memLoad_bool_lbu {m : Mem 64} {addr : BitVec 64} {v : Bool}
    (hld : loadVal m .bool addr = some v) :
    AVM.memLoad m 1 false (encVal (t := .bits 64) addr + 0) 0xff =
      some (encVal (t := .bool) v) := by
  have h1 := memLoad_bool_eq m addr
  rw [hld, Option.map_some] at h1
  dsimp only [AVM.memLoad] at h1 ⊢
  rw [UInt64.add_zero]
  cases hl : m.loadInt (encVal (t := .bits 64) addr).toBitVec 1 with
  | none => rw [hl] at h1; cases h1
  | some i =>
    rw [hl] at h1
    simp only [Option.bind_some, ↓reduceIte, Bool.false_eq_true] at h1 ⊢
    split at h1
    · rename_i h01
      simp only [Option.some.injEq] at h1 ⊢
      have hcases : i = 0 ∨ i = 1 := by
        simp only [Bool.or_eq_true, beq_iff_eq] at h01; exact h01
      rcases hcases with rfl | rfl
      · rw [← h1]; decide
      · rw [← h1]; decide
    · cases h1

private theorem memLoad_bits_mask_split {m : Mem 64} {n b : Nat} (hn : n ≤ 64)
    (hb : (n + 7) / 8 = b) (bm : UInt64) (hbm : bm = widthMask (8 * b))
    (hb8 : 8 * b ≤ 64) {addr : BitVec 64} {v : BitVec n}
    (hld : loadVal m (.bits n) addr = some v) :
    ∃ raw : UInt64,
      AVM.memLoad m b false (encVal (t := .bits 64) addr + 0) bm = some raw ∧
      raw &&& widthMask n = encVal (t := .bits n) v ∧
      (n = 8 * b → raw = encVal (t := .bits n) v) := by
  have h1 := memLoad_bits_eq m hn addr
  rw [hld, Option.map_some] at h1
  change AVM.memLoad m ((n + 7) / 8) false (encVal (t := .bits 64) addr) (widthMask n) = _ at h1
  rw [hb] at h1
  dsimp only [AVM.memLoad] at h1 ⊢
  rw [UInt64.add_zero]
  cases hl : m.loadInt (encVal (t := .bits 64) addr).toBitVec b with
  | none => rw [hl] at h1; cases h1
  | some i =>
    rw [hl] at h1
    simp only [Option.bind_some, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h1 ⊢
    refine ⟨UInt64.ofNat i.toNat &&& bm, rfl, ?_, fun hnb => by rw [hbm, ← hnb, h1]⟩
    rw [← h1, hbm, widthMask_eq_mask64 hn, widthMask_eq_mask64 hb8]
    apply UInt64.toNat.inj
    rw [and_mask64_toNat hn, and_mask64_toNat hn, and_mask64_toNat hb8]
    have hle : n ≤ 8 * b := by omega
    have hdvd : 2 ^ n ∣ 2 ^ (8 * b) :=
      ⟨2 ^ (8 * b - n), by rw [← Nat.pow_add, Nat.add_sub_cancel' hle]⟩
    exact Nat.mod_mod_of_dvd _ hdvd

/-- Soundness of `QbeToRB64.emitLoad` matching the frozen `EmitLoadSound` contract. -/
theorem compileEmitLoad_sound : EmitLoadSound := by
  intro R info _ h65 s vs t a addr v hsup hcode _ _ hrel hreq hlen ha hld
  dsimp only [QbeToRB64.emitLoad] at hcode ⊢
  have hmat := rb64_reachIn_materializeArg (R := R) (numSlots := info.numSlots.toNat)
    (rb64CodeSliceAt_append_left hcode) hrel ha (Nat.le_refl _)
    (by cases a <;> dsimp only [argImmCost] <;> omega) h65 hlen
  have h2 := rb64CodeSliceAt_append_right hcode
  rcases hmat with ⟨frame1, hrmat, hflen1, hrel1, hpres1, hfget1, _⟩
  let s1 : AVM.State :=
    { s with
      pc := s.pc + (QbeToRB64.materializeArg vs.length vs.length a).1.length
      frame := frame1 }
  cases t with
  | bool =>
    have hget := RB64.codeSliceAt_head h2
    have hstep := RB64.step_of_codeAt_lbu (s := s1) hget
    dsimp only [s1] at hstep
    rw [hfget1, memLoad_bool_lbu hld] at hstep
    let frame' := AVM.frameSet frame1 (UInt16.ofNat vs.length) (encVal v)
    have hcomb := RB64.reachIn_trans hrmat (RB64.reachIn_step hstep)
    have heq : { s1 with pc := s1.pc + 1, frame := frame' } =
        { s with
          pc := s.pc + ((QbeToRB64.materializeArg vs.length vs.length a).1 ++
            [RB64.Instr.lbu (UInt16.ofNat vs.length)
              (QbeToRB64.materializeArg vs.length vs.length a).2.1 0]).length
          frame := frame' } := by
      simp only [s1, List.length_append, List.length_singleton, Nat.add_assoc]
    rw [heq] at hcomb
    rw [show (QbeToRB64.materializeArg vs.length vs.length a).1.length + 1 =
      ((QbeToRB64.materializeArg vs.length vs.length a).1 ++
        [RB64.Instr.lbu (UInt16.ofNat vs.length)
          (QbeToRB64.materializeArg vs.length vs.length a).2.1 0]).length by simp] at hcomb
    refine ⟨frame', hcomb, by rw [frameSet_length]; exact hflen1,
      envRel_cons hrel1 (by omega) (by omega) .bool v, fun k hk => ?_⟩
    dsimp only [frame', AVM.frameSet]
    rw [List.getElem?_set_ne (by rw [u16_toNat_ofNat_lt (by omega)]; omega)]
    exact hpres1 k hk
  | bits n =>
    rcases bytes_cases_of_memSupported hsup with ⟨hn0, hn64, hb | hb | hb | hb⟩
    all_goals
      have hsplit : ∃ raw : UInt64,
          AVM.memLoad s.mem ((n + 7) / 8) false (encVal (t := .bits 64) addr + 0)
            (widthMask (8 * ((n + 7) / 8))) = some raw ∧
          raw &&& widthMask n = encVal (t := .bits n) v ∧
          (n = 8 * ((n + 7) / 8) → raw = encVal (t := .bits n) v) :=
        memLoad_bits_mask_split hn64 rfl _ rfl (by omega) hld
      rcases hsplit with ⟨raw, hraw, hand, heqRaw⟩
      dsimp only at h2 ⊢
      rw [hb] at hraw heqRaw h2 ⊢
      rcases RB64.codeSliceAt_cons.mp h2 with ⟨hgetLd, htail⟩
      have hstepLd : RB64.step R s1 =
          .next { s1 with
            pc := s1.pc + 1
            frame := AVM.frameSet frame1 (UInt16.ofNat vs.length) raw } := by
        first
        | (have := RB64.step_of_codeAt_lbu (s := s1) hgetLd; dsimp only [s1] at this;
           rw [hfget1, show (0xff : UInt64) = widthMask (8 * 1) by decide, hraw] at this;
           exact this)
        | (have := RB64.step_of_codeAt_lhu (s := s1) hgetLd; dsimp only [s1] at this;
           rw [hfget1, show (0xffff : UInt64) = widthMask (8 * 2) by decide, hraw] at this;
           exact this)
        | (have := RB64.step_of_codeAt_lwu (s := s1) hgetLd; dsimp only [s1] at this;
           rw [hfget1, show (mask32 : UInt64) = widthMask (8 * 4) by decide, hraw] at this;
           exact this)
        | (have := RB64.step_of_codeAt_ld (s := s1) hgetLd; dsimp only [s1] at this;
           rw [hfget1, show (mask64 : UInt64) = widthMask (8 * 8) by decide, hraw] at this;
           exact this)
      by_cases hfull : (n == 8 || n == 16 || n == 32 || n == 64) = true
      · simp only [hfull, ↓reduceIte]
        have hrawEq : raw = encVal (t := .bits n) v :=
          heqRaw (by simp only [Bool.or_eq_true, beq_iff_eq] at hfull; omega)
        rw [hrawEq] at hstepLd
        let frame' := AVM.frameSet frame1 (UInt16.ofNat vs.length) (encVal v)
        have hcomb := RB64.reachIn_trans hrmat (RB64.reachIn_step hstepLd)
        refine ⟨frame',
          by simpa only [s1, List.length_append, List.length_cons, List.length_nil,
              Nat.add_assoc] using hcomb,
          by rw [frameSet_length]; exact hflen1,
          envRel_cons hrel1 (by omega) (by omega) (.bits n) v, fun k hk => ?_⟩
        dsimp only [frame', AVM.frameSet]
        rw [List.getElem?_set_ne (by rw [u16_toNat_ofNat_lt (by omega)]; omega)]
        exact hpres1 k hk
      · have hfullF : (n == 8 || n == 16 || n == 32 || n == 64) = false :=
          Bool.eq_false_iff.mpr hfull
        simp only [hfullF, Bool.false_eq_true, ↓reduceIte] at htail ⊢
        let s2 : AVM.State :=
          { s1 with pc := s1.pc + 1, frame := AVM.frameSet frame1 (UInt16.ofNat vs.length) raw }
        have hgetAnd := RB64.codeSliceAt_head htail
        have hstepAnd := RB64.step_of_codeAt_andi (s := s2) hgetAnd
        have hfg2 : AVM.frameGet s2.frame (UInt16.ofNat vs.length) = raw :=
          frameGet_frameSet_self raw (by rw [u16_toNat_ofNat_lt (by omega), hflen1]; omega)
        rw [hfg2, hand] at hstepAnd
        let frame' := AVM.frameSet s2.frame (UInt16.ofNat vs.length) (encVal v)
        have hframeEq : frame' = AVM.frameSet frame1 (UInt16.ofNat vs.length) (encVal v) := by
          dsimp only [frame', s2, AVM.frameSet]; rw [List.set_set]
        have hcomb := RB64.reachIn_trans (RB64.reachIn_trans hrmat (RB64.reachIn_step hstepLd))
          (RB64.reachIn_step hstepAnd)
        refine ⟨frame',
          by simpa only [s2, s1, List.length_append, List.length_cons, List.length_nil,
              Nat.add_assoc] using hcomb,
          by rw [hframeEq, frameSet_length]; exact hflen1,
          by rw [hframeEq]; exact envRel_cons hrel1 (by omega) (by omega) (.bits n) v,
          fun k hk => ?_⟩
        rw [hframeEq]; dsimp only [AVM.frameSet]
        rw [List.getElem?_set_ne (by rw [u16_toNat_ofNat_lt (by omega)]; omega)]
        exact hpres1 k hk
  | float _ | pair _ _ => simp [tyFiMemSupported] at hsup

/-- Soundness of `QbeToRB64.emitStore` matching the frozen `EmitStoreSound` contract. -/
theorem compileEmitStore_sound : EmitStoreSound := by
  intro R info _ h65 s vs t v a vv addr hsup hcode _ _ hrel hreq hlen hv ha hok
  have hstoreOk : storeOk s.mem t addr := Eq.mp hok.symm rfl
  rcases hstoreOk with ⟨li, hload⟩
  dsimp only [QbeToRB64.emitStore] at hcode
  have h12 := rb64CodeSliceAt_append_left hcode
  have h3 := rb64CodeSliceAt_append_right hcode
  have h1 := rb64CodeSliceAt_append_left h12
  have h2 := rb64CodeSliceAt_append_right h12
  have hm1 := rb64_reachIn_materializeArg (R := R) (numSlots := info.numSlots.toNat)
    h1 hrel hv (Nat.le_refl _) (by cases v <;> dsimp only [argImmCost] <;> omega) h65 hlen
  rcases hm1 with ⟨frame1, hr1, hflen1, hrel1, hpres1, hfg1, hsc1⟩
  let s1 : AVM.State :=
    { s with
      pc := s.pc + (QbeToRB64.materializeArg vs.length vs.length v).1.length
      frame := frame1 }
  have hm2 := rb64_reachIn_materializeArg (R := R) (numSlots := info.numSlots.toNat)
    (s := s1) h2 hrel1 ha (by rw [hsc1]; omega)
    (by rw [hsc1]; cases v <;> cases a <;> dsimp only [argImmCost] <;> omega) h65 hflen1
  rcases hm2 with ⟨frame2, hr2, hflen2, hrel2, hpres2, hfg2, _⟩
  let s2 : AVM.State :=
    { s1 with
      pc := s1.pc + (QbeToRB64.materializeArg vs.length
        (QbeToRB64.materializeArg vs.length vs.length v).2.2 a).1.length
      frame := frame2 }
  have hfg1' : AVM.frameGet frame2 (QbeToRB64.materializeArg vs.length vs.length v).2.1 =
      encVal vv := by
    have hlt1 : (QbeToRB64.materializeArg vs.length vs.length v).2.1.toNat <
        (QbeToRB64.materializeArg vs.length vs.length v).2.2 := by
      cases v with
      | var i =>
        dsimp only [QbeToRB64.materializeArg]
        dsimp only [evalArg, lookupV] at hv; rw [listGet?_eq_getElem?] at hv
        cases hg : vs[i]? with
        | none => rw [hg] at hv; cases hv
        | some _ =>
          have hi : i < vs.length :=
            Nat.lt_of_not_ge (fun hge => by rw [List.getElem?_eq_none hge] at hg; cases hg)
          exact (slotOf_toNat hi (by omega)).2
      | imm _ =>
        dsimp only [QbeToRB64.materializeArg]
        rw [u16_toNat_ofNat_lt (by omega)]; omega
    rw [← hfg1]
    simp only [AVM.frameGet, List.getD_eq_getElem?_getD]
    rw [hpres2 _ hlt1]
  have hms := memStore_eq_storeMem s.mem hsup vv addr
  rw [hload, Option.map_some] at hms
  have hpc2Eq : s.pc + ((QbeToRB64.materializeArg vs.length vs.length v).1 ++
      (QbeToRB64.materializeArg vs.length
        (QbeToRB64.materializeArg vs.length vs.length v).2.2 a).1).length = s2.pc := by
    simp only [s2, s1, List.length_append, Nat.add_assoc]
  rw [hpc2Eq] at h3
  have hstep3 : RB64.step R s2 =
      .next { s2 with pc := s2.pc + 1, mem := storeMem s.mem t addr vv } := by
    cases t with
    | bool =>
      have hget3 := RB64.codeSliceAt_head h3
      have := RB64.step_of_codeAt_sb (s := s2) hget3
      dsimp only [s2, s1] at this
      rw [hfg2, hfg1', UInt64.add_zero] at this
      change AVM.memStore s.mem 1 _ _ = _ at hms
      rw [hms] at this; exact this
    | bits n =>
      dsimp only [Ty.bytes, Ty.size] at hms
      dsimp only at h3
      rcases bytes_cases_of_memSupported hsup with ⟨_, _, hb | hb | hb | hb⟩ <;>
      · rw [hb] at h3 hms
        have hget3 := RB64.codeSliceAt_head h3
        first
        | (have := RB64.step_of_codeAt_sb (s := s2) hget3; dsimp only [s2, s1] at this;
           rw [hfg2, hfg1', UInt64.add_zero, hms] at this; exact this)
        | (have := RB64.step_of_codeAt_sh (s := s2) hget3; dsimp only [s2, s1] at this;
           rw [hfg2, hfg1', UInt64.add_zero, hms] at this; exact this)
        | (have := RB64.step_of_codeAt_sw (s := s2) hget3; dsimp only [s2, s1] at this;
           rw [hfg2, hfg1', UInt64.add_zero, hms] at this; exact this)
        | (have := RB64.step_of_codeAt_sd (s := s2) hget3; dsimp only [s2, s1] at this;
           rw [hfg2, hfg1', UInt64.add_zero, hms] at this; exact this)
    | float _ | pair _ _ => simp [tyFiMemSupported] at hsup
  have hcomb := RB64.reachIn_trans (RB64.reachIn_trans hr1 hr2) (RB64.reachIn_step hstep3)
  have hlenEq : (QbeToRB64.materializeArg vs.length vs.length v).1.length +
      (QbeToRB64.materializeArg vs.length
        (QbeToRB64.materializeArg vs.length vs.length v).2.2 a).1.length + 1 =
      (QbeToRB64.emitStore vs.length v a).length := by
    dsimp only [QbeToRB64.emitStore]
    rw [List.length_append, List.length_append, List.length_singleton]
  have heq : { s2 with pc := s2.pc + 1, mem := storeMem s.mem t addr vv } =
      { s with
        pc := s.pc + (QbeToRB64.emitStore vs.length v a).length
        frame := frame2
        mem := storeMem s.mem t addr vv } := by
    simp only [s2, s1, ← hlenEq, Nat.add_assoc]
  rw [heq, hlenEq] at hcomb
  refine ⟨frame2, hcomb, hflen2, hrel2, fun k hk => ?_⟩
  rw [hpres2 k (by rw [hsc1]; omega), hpres1 k hk]

/-- Soundness of `QbeToRB64.emitRet` matching the frozen `EmitRetSound` contract. -/
theorem compileEmitRet_sound : EmitRetSound := by
  intro R info _ h65 s vs rs args r hcode _ _ hrel hreq hlen hrc heval
  cases rs with
  | nil =>
    rcases args with ⟨⟩; rcases r with ⟨⟩
    have hget := RB64.codeSliceAt_head hcode
    have hread : AVM.readSlice s.frame (0 : Slot).toNat s.retCount = encTup (ts := []) () := by
      rw [hrc]; rfl
    refine ⟨fun hnil => ?_, fun saved rest hcons => ?_⟩
    · have hst := RB64.step_of_codeAt_bret_nil hget hnil
      rw [hread] at hst
      exact RB64.run_step_done hst
    · have hst := RB64.step_of_codeAt_bret_cons hget hcons
      rw [hread] at hst
      exact RB64.reachIn_step hst
  | cons r0 rs0 =>
    rcases args with ⟨a0, as0⟩; rcases r with ⟨v0, vs0⟩
    cases rs0 with
    | nil =>
      rcases as0 with ⟨⟩; rcases vs0 with ⟨⟩
      cases a0 with
      | var i =>
        dsimp only [QbeToRB64.emitRet] at hcode ⊢
        dsimp only [evalArgs, Option.bind_eq_bind] at heval
        cases ha : evalArg vs (.var i) with
        | none => rw [ha] at heval; cases heval
        | some va =>
          rw [ha] at heval
          simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at heval
          have hva : va = v0 := heval.1; subst hva
          have hl := envRel_lookupV hrel (by omega) ha
          have hread : AVM.readSlice s.frame (slotOf vs.length i).toNat s.retCount =
              encTup (ts := [r0]) (va, ()) := by
            rw [hrc]; simp only [List.length_singleton, AVM.readSlice, encTup]
            dsimp only [AVM.frameGet] at hl; rw [hl]
          have hget := RB64.codeSliceAt_head hcode
          refine ⟨fun hnil => ?_, fun saved rest hcons => ?_⟩
          · have hst := RB64.step_of_codeAt_bret_nil hget hnil
            rw [hread] at hst; exact RB64.run_step_done hst
          · have hst := RB64.step_of_codeAt_bret_cons hget hcons
            rw [hread] at hst; exact RB64.reachIn_step hst
      | imm c =>
        dsimp only [QbeToRB64.emitRet] at hcode ⊢
        have hc1 := rb64CodeSliceAt_append_left hcode
        have hc2 := rb64CodeSliceAt_append_right hcode
        rw [rb64_emitArgsTo_length (ts := [r0])] at hc2
        have hr1 := rb64_reachIn_emitArgsTo (R := R) h65 (ts := [r0]) vs.length (.imm c, ())
          (v0, ()) s hc1 hrel heval (Nat.le_refl _) (by omega) hlen
        simp only [List.length_singleton] at hr1
        let s1 : AVM.State :=
          { s with
            pc := s.pc + 1
            frame := AVM.writeSlice s.frame vs.length (encTup (ts := [r0]) (v0, ())) }
        have hread : AVM.readSlice s1.frame (UInt16.ofNat vs.length).toNat s1.retCount =
            encTup (ts := [r0]) (v0, ()) := by
          dsimp only [s1]
          rw [u16_toNat_ofNat_lt (by omega), hrc]
          exact readSlice_writeSlice s.frame vs.length (encTup (ts := [r0]) (v0, ()))
            (by rw [encTup_length, hlen]; omega)
        have hget := RB64.codeSliceAt_head hc2
        have hlenTot : (QbeToRB64.emitArgsTo vs.length vs.length (ts := [r0]) (.imm c, ()) ++
            [RB64.Instr.bret (UInt16.ofNat vs.length)]).length = 1 + 1 := by
          rw [List.length_append, List.length_singleton, rb64_emitArgsTo_length]; rfl
        rw [hlenTot]
        refine ⟨fun hnil => ?_, fun saved rest hcons => ?_⟩
        · have hst := RB64.step_of_codeAt_bret_nil (s := s1) hget hnil
          rw [hread] at hst
          exact RB64.reachIn_done_step hr1 hst
        · have hst := RB64.step_of_codeAt_bret_cons (s := s1) hget hcons
          rw [hread] at hst
          exact RB64.reachIn_trans hr1 (RB64.reachIn_step hst)
    | cons r1 rs1 =>
      dsimp only [QbeToRB64.emitRet] at hcode ⊢
      have hc1 := rb64CodeSliceAt_append_left hcode
      have hc2 := rb64CodeSliceAt_append_right hcode
      rw [rb64_emitArgsTo_length (ts := r0 :: r1 :: rs1)] at hc2
      have hr1 := rb64_reachIn_emitArgsTo (R := R) h65 (ts := r0 :: r1 :: rs1) vs.length
        (a0, as0) (v0, vs0) s hc1 hrel heval (Nat.le_refl _) (by omega) hlen
      let s1 : AVM.State :=
        { s with
          pc := s.pc + (r0 :: r1 :: rs1).length
          frame := AVM.writeSlice s.frame vs.length (encTup (ts := r0 :: r1 :: rs1) (v0, vs0)) }
      have hread : AVM.readSlice s1.frame (UInt16.ofNat vs.length).toNat s1.retCount =
          encTup (ts := r0 :: r1 :: rs1) (v0, vs0) := by
        dsimp only [s1]
        rw [u16_toNat_ofNat_lt (by omega), hrc]
        simpa only [encTup_length] using
          readSlice_writeSlice s.frame vs.length (encTup (ts := r0 :: r1 :: rs1) (v0, vs0))
            (by rw [encTup_length, hlen]; omega)
      have hget := RB64.codeSliceAt_head hc2
      have hlenTot : (QbeToRB64.emitArgsTo vs.length vs.length (ts := r0 :: r1 :: rs1) (a0, as0) ++
          [RB64.Instr.bret (UInt16.ofNat vs.length)]).length = (r0 :: r1 :: rs1).length + 1 := by
        rw [List.length_append, List.length_singleton, rb64_emitArgsTo_length]
      rw [hlenTot]
      refine ⟨fun hnil => ?_, fun saved rest hcons => ?_⟩
      · have hst := RB64.step_of_codeAt_bret_nil (s := s1) hget hnil
        rw [hread] at hst
        exact RB64.reachIn_done_step hr1 hst
      · have hst := RB64.step_of_codeAt_bret_cons (s := s1) hget hcons
        rw [hread] at hst
        exact RB64.reachIn_trans hr1 (RB64.reachIn_step hst)

end LeanQbe.T.FastInterp.RB64
