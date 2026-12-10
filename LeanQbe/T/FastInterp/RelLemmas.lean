module

public import LeanQbe.T.FastInterp.Compile
public import LeanQbe.T.FastInterp.Descr
public import LeanQbe.T.FastInterp.CodeLemmas
public import LeanQbe.T.FastInterp.EnvRelLemmas
public import LeanQbe.T.FastInterp.OpEmitLemmas
public import LeanQbe.T.FastInterp.WordDescrLemmas
public import LeanQbe.T.FlatInterp

/-!
# Simulation Relations and Non-Op Instruction Lemmas (`RelLemmas`)

Defines:
* `SimCont`: bytecode continuation relation (`AVM.run` to `.done` on empty stack, or `ReachIn`
  to caller return PC + `writeSlice` on non-empty stack) and `ReachIn` transport.
* `LsDepthOk` and `LblRel`: group-frame depth monotonicity and label-to-PC invariants.
* `reachIn_emitJumpMoves`: correctness of direct and scratch-staged parallel moves for `.jump`.
* `reachIn_emitLoad`, `reachIn_emitStore`, and `simCont_emitRet`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

open LeanQbe.T

/-! ## Continuation Relation (`SimCont`) -/

/-- Continuation relation for executing a compiled function to completion (`stk = []`) or back
into its saved caller continuation (`stk = saved :: rest`). -/
@[expose] public def SimCont (P : Prog) (s : AVM.State) {rs : List Ty}
    (rets : Tup Val rs) (m' : Mem 64) : Prop :=
  match s.stk with
  | [] => ∃ n, AVM.run P n s = .done (encTup rets) m'
  | saved :: rest =>
    ∃ k, ReachIn P k s
      { pc := saved.pc
        frame := AVM.writeSlice saved.frame saved.retBase.toNat (encTup rets)
        retCount := saved.retCount
        mem := m'
        stk := rest }

public theorem simCont_of_reachIn {P : Prog} {k : Nat} {s1 s2 : AVM.State}
    {rs : List Ty} {rets : Tup Val rs} {m' : Mem 64}
    (hr : ReachIn P k s1 s2) (hstk : s2.stk = s1.stk)
    (hsim : SimCont P s2 rets m') :
    SimCont P s1 rets m' := by
  dsimp only [SimCont] at hsim ⊢
  cases h1 : s1.stk with
  | nil =>
    have h2 : s2.stk = [] := hstk.trans h1
    rw [h2] at hsim
    rcases hsim with ⟨n, hrun⟩
    exact ⟨k + n, run_of_reachIn hr hrun⟩
  | cons saved rest =>
    have h2 : s2.stk = saved :: rest := hstk.trans h1
    rw [h2] at hsim
    rcases hsim with ⟨k2, hr2⟩
    exact ⟨k + k2, reachIn_trans hr hr2⟩

public theorem simCont_done_of_nil {P : Prog} {s : AVM.State} {rs : List Ty}
    {rets : Tup Val rs} {m' : Mem 64} (hst : s.stk = []) (hsim : SimCont P s rets m') :
    ∃ n, AVM.run P n s = .done (encTup rets) m' := by
  dsimp only [SimCont] at hsim
  rw [hst] at hsim
  exact hsim

/-! ## Group Stack Depth & Label-PC Relation (`LsDepthOk`, `LblRel`) -/

/-- Captured environment depths decrease monotonically down the group-frame stack `ls`,
all bounded by `vsLen`. -/
@[expose] public def LsDepthOk {rs : List Ty} (vsLen : Nat) : List (GroupFrame rs) → Prop
  | [] => True
  | f :: rest => f.vs.length ≤ vsLen ∧ LsDepthOk f.vs.length rest

public theorem lsDepthOk_mono {rs : List Ty} {d1 d2 : Nat} {ls : List (GroupFrame rs)}
    (hle : d1 ≤ d2) (hok : LsDepthOk d1 ls) : LsDepthOk d2 ls := by
  cases ls with
  | nil => trivial
  | cons f rest => exact ⟨Nat.le_trans hok.1 hle, hok.2⟩

public theorem lsDepthOk_mem_le {rs : List Ty} :
    ∀ {d : Nat} {ls : List (GroupFrame rs)},
    LsDepthOk d ls → ∀ f ∈ ls, f.vs.length ≤ d
  | _, [], _, _, hmem => by cases hmem
  | d, g :: rest, hok, f, hmem => by
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · exact hok.1
    · exact Nat.le_trans (lsDepthOk_mem_le hok.2 f hmem) hok.1

/-- One `GroupFrame` matches a contiguous prefix `lblsPrefix` of `fullLbls`. -/
@[expose] public def LblFrameOk (P : Prog) (sigs : List SigEntry) (fnInfo : FnInfo)
    (fnTable : List FnEntry) (ctTable : List CallTableKey) {rs : List Ty} (frame : GroupFrame rs)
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
      infoLbl.pc + size
        { depth := frame.vs.length + ts.length, lbls := fullLbls.map (·.savedDepth) } b ≤
        fnInfo.entry.toNat + fnInfo.codeLen.toNat ∧
      CodeAt P infoLbl.pc
        { depth := frame.vs.length + ts.length, lbls := fullLbls,
          fnTable := fnTable, ctTable := ctTable } b ∧
      tflatFiSupported sigs b = true ∧
      tflatCallTablesIn ctTable b)

/-- Correspondence between the interpreter group stack `ls` and compiled `ctx.lbls`. -/
@[expose] public def LblRel (P : Prog) (sigs : List SigEntry) (fnInfo : FnInfo)
    (fnTable : List FnEntry) (ctTable : List CallTableKey) {rs : List Ty} :
    List (GroupFrame rs) → List LblInfo → Prop
  | [], [] => True
  | frame :: rest, lbls =>
    ∃ lblsPrefix restLbls,
      lbls = lblsPrefix ++ restLbls ∧
      LblFrameOk P sigs fnInfo fnTable ctTable frame lblsPrefix lbls ∧
      LblRel P sigs fnInfo fnTable ctTable rest restLbls
  | _, _ => False

private theorem pushTBlocks_mem_callTablesIn (ct : List CallTableKey) {rs : List Ty} :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
    (acc : List ((_ : List Ty) × TFlat rs)) →
    tblocksCallTablesIn ct bodies →
    (∀ e ∈ acc, tflatCallTablesIn ct e.2) →
    ∀ e ∈ pushTBlocks bodies acc, tflatCallTablesIn ct e.2
  | _, .nil, _, _, hacc, e, he => hacc e he
  | _, .cons b bs, acc, hct, hacc, e, he => by
    apply pushTBlocks_mem_callTablesIn ct bs _ hct.2 _ e he
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hct.1
    · exact hacc x hx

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
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hsup.1
    · exact hacc x hx

private theorem pushTBlocks_length_eq {rs : List Ty} :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
    (acc : List ((_ : List Ty) × TFlat rs)) →
    (pushTBlocks bodies acc).length = acc.length + sig.length
  | _, .nil, acc => rfl
  | _ :: _, .cons (ts := ts) b bs, acc => by
    change (pushTBlocks bs (⟨ts, b⟩ :: acc)).length = _
    rw [pushTBlocks_length_eq bs _]
    simp only [List.length_cons]
    omega

private theorem collectGroupLbls_append_eq {rs : List Ty} (dctx' : DepthCtx) (sd : Nat) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) → (pc : Nat) →
    (acc : List LblInfo) →
    collectGroupLbls dctx' sd bodies pc acc =
      collectGroupLbls dctx' sd bodies pc [] ++ acc
  | _, .nil, _, acc => rfl
  | _, .cons (ts := ts) b bs, pc, acc => by
    dsimp only [collectGroupLbls]
    let info : LblInfo := ⟨pc, sd, ts.length⟩
    rw [collectGroupLbls_append_eq dctx' sd bs _ (info :: acc),
      collectGroupLbls_append_eq dctx' sd bs _ [info]]
    simp only [List.append_assoc, List.singleton_append]

private theorem collectGroupLbls_len_eq {rs : List Ty} (dctx' : DepthCtx) (sd : Nat) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) → (pc : Nat) →
    (acc : List LblInfo) →
    (collectGroupLbls dctx' sd bodies pc acc).length = acc.length + sig.length
  | _, .nil, _, acc => rfl
  | _, .cons _ bs, pc, acc => by
    dsimp only [collectGroupLbls]
    rw [collectGroupLbls_len_eq dctx' sd bs _ _]
    simp only [List.length_cons]
    omega

public theorem lblRel_group {P : Prog} {sigs : List SigEntry} {fnInfo : FnInfo}
    {rs : List Ty} {sig : List (List Ty)} {pc : Nat} {ctx : Ctx}
    {ls : List (GroupFrame rs)} {vs : List ((t : Ty) × Val t)}
    {bodies : TBlocks rs sig} {k : TFlat rs}
    (hlbl : LblRel P sigs fnInfo ctx.fnTable ctx.ctTable ls ctx.lbls)
    (hcode : CodeAt P pc ctx (.group bodies k))
    (hlo : fnInfo.entry.toNat ≤ pc)
    (hhi : pc + size ctx.toDepth (.group bodies k) ≤ fnInfo.entry.toNat + fnInfo.codeLen.toNat)
    (hdepth : vs.length = ctx.depth) (hvsLe : vs.length ≤ fnInfo.numSlots.toNat)
    (hsup : tblocksFiSupported sigs bodies = true)
    (hct : tblocksCallTablesIn ctx.ctTable bodies) :
    LblRel P sigs fnInfo ctx.fnTable ctx.ctTable (GroupFrame.ofTBlocks bodies vs :: ls)
      (groupInnerCtx pc ctx bodies k).lbls := by
  let ctx' := groupInnerCtx pc ctx bodies k
  let dctx' : DepthCtx :=
    { depth := ctx.depth, lbls := pushGroupDepths ctx.depth sig (ctx.lbls.map (·.savedDepth)) }
  have hto : ctx'.toDepth = dctx' := groupInnerCtx_toDepth pc ctx bodies k
  let lblsPrefix := collectGroupLbls dctx' ctx.depth bodies (pc + size dctx' k) []
  have hlblEq : ctx'.lbls = lblsPrefix ++ ctx.lbls := by
    dsimp only [ctx', groupInnerCtx, lblsPrefix]
    exact collectGroupLbls_append_eq dctx' ctx.depth bodies _ ctx.lbls
  refine ⟨lblsPrefix, ctx.lbls, hlblEq, ?_, hlbl⟩
  have hlenEnt : (pushTBlocks bodies []).length = sig.length := by
    simpa using pushTBlocks_length_eq bodies []
  have hlenPref : lblsPrefix.length = sig.length := by
    simpa [lblsPrefix] using collectGroupLbls_len_eq dctx' ctx.depth bodies _ []
  refine ⟨by dsimp only [GroupFrame.ofTBlocks]; omega,
    by dsimp only [GroupFrame.ofTBlocks]; exact hvsLe, ?_⟩
  intro idx hidx
  dsimp only [GroupFrame.ofTBlocks] at hidx ⊢
  have hidxSig : idx < sig.length := by omega
  have hblocks := (codeAt_group hcode).2
  have hblocks' : CodeSliceAt P.code (pc + size dctx' k)
      (emitBlocks (pc + size dctx' k) ctx' bodies) := by
    rw [← hto]; exact hblocks
  have hlu := codeSliceAt_blocks_lookup ctx' ctx.depth bodies (pc + size dctx' k)
    hblocks' idx hidxSig
  rw [hto] at hlu
  rw [listGet?_eq_getElem?, listLblGet?_eq_getElem?] at hlu
  cases he : (pushTBlocks bodies [])[idx]? with
  | none =>
    exfalso
    have : idx < (pushTBlocks bodies []).length := by omega
    rw [List.getElem?_eq_getElem this] at he
    cases he
  | some ent =>
    rcases ent with ⟨ts, b⟩
    rw [he] at hlu
    cases hl : lblsPrefix[idx]? with
    | none =>
      exfalso
      have : idx < lblsPrefix.length := by omega
      rw [List.getElem?_eq_getElem this] at hl
      cases hl
    | some infoLbl =>
      rw [hl] at hlu
      rcases hlu with ⟨hsd, har, hpc1, hpc2, hcb⟩
      have hsupB : tflatFiSupported sigs b = true :=
        pushTBlocks_mem_supported sigs bodies [] hsup (fun _ hm => by cases hm)
          ⟨ts, b⟩ (List.mem_of_getElem? he)
      have hctB : tflatCallTablesIn ctx.ctTable b :=
        pushTBlocks_mem_callTablesIn ctx.ctTable bodies [] hct (fun _ hm => by cases hm)
          ⟨ts, b⟩ (List.mem_of_getElem? he)
      have hszGrp : size ctx.toDepth (.group bodies k) =
          size dctx' k + sizeBlocks dctx' bodies := rfl
      have hfnCtx : ctx'.fnTable = ctx.fnTable := rfl
      have hctCtx : ctx'.ctTable = ctx.ctTable := rfl
      have hbd : infoLbl.pc + size (dctx'.pushDepth ts.length) b ≤
          fnInfo.entry.toNat + fnInfo.codeLen.toNat := by omega
      have hpushTo : dctx'.pushDepth ts.length =
          { depth := vs.length + ts.length
            lbls := (groupInnerCtx pc ctx bodies k).lbls.map (·.savedDepth) } := by
        rw [← hto]; dsimp only [Ctx.toDepth, DepthCtx.pushDepth]
        rw [hdepth]; rfl
      refine ⟨ts, b, infoLbl, rfl, rfl, hsd.trans hdepth.symm, har, by omega, ?_, ?_, hsupB, hctB⟩
      · rw [← hpushTo]; exact hbd
      · simpa only [ctx', Ctx.pushDepth, groupInnerCtx, hdepth, hfnCtx, hctCtx, hlblEq] using hcb

public theorem lblRel_lookupLabel {P : Prog} {sigs : List SigEntry} {fnInfo : FnInfo}
    {fnTable : List FnEntry} {ctTable : List CallTableKey} {rs : List Ty} :
    ∀ {ls : List (GroupFrame rs)} {lbls : List LblInfo} {j : Nat}
      {ts' : List Ty} {b : TFlat rs} {vs_tgt : List ((t : Ty) × Val t)}
      {ls_tgt : List (GroupFrame rs)},
    LblRel P sigs fnInfo fnTable ctTable ls lbls →
    lookupLabel ls j = some ⟨ts', b, vs_tgt, ls_tgt⟩ →
    ∃ infoLbl lbls_tgt,
      listLblGet? lbls j = some infoLbl ∧
      infoLbl.savedDepth = vs_tgt.length ∧
      vs_tgt.length ≤ fnInfo.numSlots.toNat ∧
      infoLbl.arity = ts'.length ∧
      fnInfo.entry.toNat ≤ infoLbl.pc ∧
      infoLbl.pc + size
        { depth := vs_tgt.length + ts'.length, lbls := lbls_tgt.map (·.savedDepth) } b ≤
        fnInfo.entry.toNat + fnInfo.codeLen.toNat ∧
      CodeAt P infoLbl.pc
        { depth := vs_tgt.length + ts'.length, lbls := lbls_tgt,
          fnTable := fnTable, ctTable := ctTable } b ∧
      tflatFiSupported sigs b = true ∧
      tflatCallTablesIn ctTable b ∧
      LblRel P sigs fnInfo fnTable ctTable ls_tgt lbls_tgt
  | [], _, _, _, _, _, _, hrel, hlu => by dsimp only [lookupLabel] at hlu; cases hlu
  | frame :: rest, lbls, j, ts', b, vs_tgt, ls_tgt, hrel, hlu => by
    rcases hrel with ⟨lblsPrefix, restLbls, rfl, hframe, hrest⟩
    rcases hframe with ⟨hlenPref, hvsLe, hall⟩
    dsimp only [lookupLabel] at hlu
    by_cases hj : j < frame.entries.length
    · simp only [hj, ↓reduceIte] at hlu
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
        rcases hall j hj with ⟨ts1, b1, infoLbl, he1, hl1, hsd, har, hpc1, hpc2, hcb, hsupB, hctB⟩
        rw [he] at he1
        simp only [Option.some.injEq, Sigma.mk.injEq] at he1
        rcases he1 with ⟨rfl, heqB⟩
        have hb1 : b1 = b0 := (eq_of_heq (by simpa using heqB)).symm
        subst hb1
        have hgetLbl : listLblGet? (lblsPrefix ++ restLbls) j = some infoLbl := by
          rw [listLblGet?_eq_getElem?, List.getElem?_append_left (by omega)]
          exact hl1
        exact ⟨infoLbl, lblsPrefix ++ restLbls, hgetLbl, hsd, hvsLe, har, hpc1, hpc2, hcb, hsupB,
          hctB, ⟨lblsPrefix, restLbls, rfl, ⟨hlenPref, hvsLe, hall⟩, hrest⟩⟩
    · simp only [hj, ↓reduceIte] at hlu
      have hih := lblRel_lookupLabel hrest hlu
      rcases hih with ⟨infoLbl, lbls_tgt, hgetR, hrest'⟩
      have hgetLbl : listLblGet? (lblsPrefix ++ restLbls) j = some infoLbl := by
        rw [listLblGet?_eq_getElem?, List.getElem?_append_right (by omega), hlenPref,
          ← listLblGet?_eq_getElem?]
        exact hgetR
      exact ⟨infoLbl, lbls_tgt, hgetLbl, hrest'⟩

/-! ## Jump Parallel-Move Correctness (`reachIn_emitJumpMoves`) -/

private def evalJumpSrc (frame : List UInt64) : JumpSrc → UInt64
  | .slot s => AVM.frameGet frame s
  | .imm v => v

private theorem emitSrcMove_dstep (P : Prog) (s : AVM.State) (d : Slot) (src : JumpSrc) :
    AVM.dstep P (emitSrcMove d src).sem s =
      .next { s with
        pc := s.pc + 1
        frame := AVM.frameSet s.frame d (evalJumpSrc s.frame src) } := by
  cases src <;> rfl

private theorem jumpSrcOfArg_slot_lt {vs : List ((t : Ty) × Val t)} (h65 : vs.length < 65536)
    {t : Ty} {a : Arg K t} {va : Val t} (ha : evalArg vs a = some va) :
    ∀ s, jumpSrcOfArg vs.length a = .slot s → s.toNat < vs.length := by
  intro s hs
  cases a with
  | var i =>
    dsimp only [jumpSrcOfArg] at hs
    injection hs with hseq; subst hseq
    dsimp only [evalArg, lookupV] at ha
    rw [listGet?_eq_getElem?] at ha
    cases hg : vs[i]? with
    | none => rw [hg] at ha; cases ha
    | some _ =>
      have hi : i < vs.length :=
        Nat.lt_of_not_ge (fun hge => by rw [List.getElem?_eq_none hge] at hg; cases hg)
      exact (slotOf_toNat hi h65).2
  | imm _ => cases hs

private theorem jumpSrcOfArg_eval {vs : List ((t : Ty) × Val t)} {frame : List UInt64}
    {numSlots : Nat} (hrel : EnvRel vs frame) (hle : vs.length ≤ numSlots) (h65 : numSlots < 65536)
    {t : Ty} {a : Arg K t} {v : Val t} (ha : evalArg vs a = some v) :
    evalJumpSrc frame (jumpSrcOfArg vs.length a) = encVal v ∧
      (∀ s, jumpSrcOfArg vs.length a = .slot s → s.toNat < vs.length) := by
  refine ⟨?_, jumpSrcOfArg_slot_lt (by omega) ha⟩
  cases a with
  | var i => exact (envRel_evalArg hrel (by omega) ha).1
  | imm c =>
    dsimp only [evalArg] at ha
    injection ha with hceq; subst hceq
    rfl

private theorem collectJumpMoves_slot_props {vs : List ((t : Ty) × Val t)}
    (h65 : vs.length < 65536) :
    ∀ {ts : List Ty} (dstBase : Nat) (args : Tup (Arg K) ts) (vargs : Tup Val ts),
    evalArgs vs args = some vargs →
    dstBase + ts.length ≤ 65536 →
    (∀ m ∈ collectJumpMoves vs.length dstBase args,
      dstBase ≤ m.1.toNat ∧ m.1.toNat < dstBase + ts.length ∧
      ∀ s, m.2 = .slot s → s.toNat < vs.length) ∧
    (collectJumpMoves vs.length dstBase args).Pairwise (fun a b => a.1.toNat < b.1.toNat)
  | [] => fun _ _ _ _ _ => by
    dsimp only [collectJumpMoves]
    exact ⟨fun _ hm => (by cases hm), List.Pairwise.nil⟩
  | _ :: ts => fun dstBase args vargs hev hbd => by
    rcases args with ⟨a, as⟩; rcases vargs with ⟨_, _⟩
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
        have hsrc := jumpSrcOfArg_slot_lt h65 ha
        have ⟨hmemR, hpwR⟩ := collectJumpMoves_slot_props h65 (dstBase + 1) as vas has
          (by simp only [List.length_cons] at hbd; omega)
        have hdstTo : (UInt16.ofNat dstBase).toNat = dstBase :=
          u16_toNat_ofNat_lt (by simp only [List.length_cons] at hbd; omega)
        dsimp only [collectJumpMoves]
        cases hjs : jumpSrcOfArg vs.length a with
        | imm immv =>
          refine ⟨fun m hm => ?_, List.Pairwise.cons (fun b hb => ?_) hpwR⟩
          · simp only [List.mem_cons] at hm
            rcases hm with rfl | hm
            · dsimp only; rw [hdstTo]
              exact ⟨by omega, by simp only [List.length_cons]; omega, fun _ hs => by cases hs⟩
            · rcases hmemR m hm with ⟨h1, h2, h3⟩
              exact ⟨by omega, by simp only [List.length_cons]; omega, h3⟩
          · dsimp only; rw [hdstTo]; rcases hmemR b hb with ⟨h1, _, _⟩
            omega
        | slot sv =>
          by_cases heq : UInt16.ofNat dstBase == sv
          · simp only [heq, ↓reduceIte]
            refine ⟨fun m hm => ?_, hpwR⟩
            rcases hmemR m hm with ⟨h1, h2, h3⟩
            exact ⟨by omega, by simp only [List.length_cons]; omega, h3⟩
          · simp only [heq, Bool.false_eq_true, ↓reduceIte]
            refine ⟨fun m hm => ?_, List.Pairwise.cons (fun b hb => ?_) hpwR⟩
            · simp only [List.mem_cons] at hm
              rcases hm with rfl | hm
              · dsimp only; rw [hdstTo]
                exact ⟨by omega, by simp only [List.length_cons]; omega,
                  fun s hs => by injection hs with hseq; subst hseq; exact hsrc sv hjs⟩
              · rcases hmemR m hm with ⟨h1, h2, h3⟩
                exact ⟨by omega, by simp only [List.length_cons]; omega, h3⟩
            · dsimp only; rw [hdstTo]; rcases hmemR b hb with ⟨h1, _, _⟩
              omega

private theorem collectJumpMoves_mem_at {vs : List ((t : Ty) × Val t)} (h65 : vs.length < 65536) :
    ∀ {ts : List Ty} (dstBase k : Nat) (args : Tup (Arg K) ts) (vargs : Tup Val ts),
    evalArgs vs args = some vargs →
    k < ts.length →
    dstBase + k < 65536 →
    vs.length ≤ dstBase + k →
    ∃ src, (UInt16.ofNat (dstBase + k), src) ∈ collectJumpMoves vs.length dstBase args
  | [], _, k, _, _, _, hk, _, _ => by cases hk
  | _ :: ts, dstBase, k, (a, as), (_, _), hev, hk, hbd, hge => by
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
        dsimp only [collectJumpMoves]
        cases k with
        | zero =>
          rw [Nat.add_zero] at hbd hge ⊢
          have hdstTo : (UInt16.ofNat dstBase).toNat = dstBase := u16_toNat_ofNat_lt hbd
          cases hjs : jumpSrcOfArg vs.length a with
          | imm immv => exact ⟨.imm immv, List.mem_cons_self⟩
          | slot sv =>
            have hsv : sv.toNat < vs.length := jumpSrcOfArg_slot_lt h65 ha sv hjs
            have hne : UInt16.ofNat dstBase ≠ sv := by
              intro h; apply absurd (congrArg UInt16.toNat h); omega
            have hbf : (UInt16.ofNat dstBase == sv) = false := beq_false_of_ne hne
            simp only [hbf, Bool.false_eq_true, ↓reduceIte]
            exact ⟨.slot sv, List.mem_cons_self⟩
        | succ k' =>
          simp only [List.length_cons] at hk
          have ⟨src, hmem⟩ := collectJumpMoves_mem_at h65 (dstBase + 1) k' as vas has
            (by omega) (by omega) (by omega)
          rw [show dstBase + 1 + k' = dstBase + (k' + 1) by omega] at hmem
          cases hjs : jumpSrcOfArg vs.length a with
          | imm _ => exact ⟨src, List.mem_cons_of_mem _ hmem⟩
          | slot sv =>
            by_cases heq : UInt16.ofNat dstBase == sv
            · simp only [heq, ↓reduceIte]; exact ⟨src, hmem⟩
            · simp only [heq, Bool.false_eq_true, ↓reduceIte]
              exact ⟨src, List.mem_cons_of_mem _ hmem⟩

private theorem collectJumpMoves_savedDepth_le {P : Prog} {info : FnInfo}
    (hwf : wfRange P.code P.fns info info.entry.toNat info.codeLen.toNat = true)
    (h65 : info.numSlots.toNat < 65536) {vs : List ((t : Ty) × Val t)}
    (hdepth : vs.length ≤ info.numSlots.toNat)
    {savedDepth tgtPc pc : Nat} (hsd : savedDepth ≤ vs.length)
    {ts : List Ty} (args : Tup (Arg K) ts) (vargs : Tup Val ts)
    (hev : evalArgs vs args = some vargs)
    (hcode : CodeSliceAt P.code pc (emitJumpMoves vs.length savedDepth tgtPc args))
    (hlo : info.entry.toNat ≤ pc)
    (hhi : pc + (emitJumpMoves vs.length savedDepth tgtPc args).length ≤
      info.entry.toNat + info.codeLen.toNat) :
    savedDepth + ts.length ≤ info.numSlots.toNat := by
  apply Classical.byContradiction; intro hgt
  have hlt : info.numSlots.toNat < savedDepth + ts.length := Nat.lt_of_not_ge hgt
  let k := info.numSlots.toNat - savedDepth
  have hk : k < ts.length := by omega
  have hdk : savedDepth + k = info.numSlots.toNat := by omega
  rcases collectJumpMoves_mem_at (vs := vs) (by omega) savedDepth k args vargs hev hk
      (by omega) (by omega) with ⟨src, hmem⟩
  rw [hdk] at hmem
  dsimp only [emitJumpMoves] at hcode hhi
  by_cases hno : noOverwrite [] (collectJumpMoves vs.length savedDepth args) = true
  · simp only [hno, ↓reduceIte] at hcode hhi
    have hins : emitSrcMove (UInt16.ofNat info.numSlots.toNat) src ∈
        (collectJumpMoves vs.length savedDepth args).map (fun (d, sr) => emitSrcMove d sr) ++
          [Instr.jmp (UInt32.ofNat tgtPc)] :=
      List.mem_append_left _ (List.mem_map.mpr ⟨(_, src), hmem, rfl⟩)
    have hwfIns := codeSliceAt_wf hwf hcode hlo hhi hins
    cases src with
    | slot sv =>
      dsimp only [emitSrcMove, Instr.wf] at hwfIns
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwfIns
      rw [u16_toNat_ofNat_lt h65] at hwfIns
      omega
    | imm v =>
      dsimp only [emitSrcMove, Instr.wf] at hwfIns
      simp only [decide_eq_true_eq] at hwfIns
      rw [u16_toNat_ofNat_lt h65] at hwfIns
      omega
  · have hnof : noOverwrite [] (collectJumpMoves vs.length savedDepth args) = false :=
      Bool.eq_false_iff.mpr hno
    simp only [hnof, Bool.false_eq_true, ↓reduceIte] at hcode hhi
    rcases List.getElem_of_mem hmem with ⟨idx, hidx, hget⟩
    let scratchBase := max vs.length (savedDepth + ts.length)
    have hins : Instr.mov (UInt16.ofNat info.numSlots.toNat) (UInt16.ofNat (scratchBase + idx)) ∈
        ((collectJumpMoves vs.length savedDepth args).mapIdx fun i (_, src) =>
          emitSrcMove (UInt16.ofNat (scratchBase + i)) src) ++
        ((collectJumpMoves vs.length savedDepth args).mapIdx fun i (d, _) =>
          .mov d (UInt16.ofNat (scratchBase + i))) ++ [Instr.jmp (UInt32.ofNat tgtPc)] := by
      apply List.mem_append_left
      apply List.mem_append_right
      refine List.mem_iff_getElem?.mpr ⟨idx, ?_⟩
      rw [List.getElem?_mapIdx, List.getElem?_eq_getElem hidx, hget]; rfl
    have hwfIns := codeSliceAt_wf hwf hcode hlo hhi hins
    dsimp only [Instr.wf] at hwfIns
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwfIns
    rw [u16_toNat_ofNat_lt h65] at hwfIns
    omega

private theorem collectJumpMoves_tgt_values {vs : List ((t : Ty) × Val t)}
    {frame finFrame : List UInt64} {numSlots : Nat}
    (hrel : EnvRel vs frame) (hvs : vs.length ≤ numSlots) (h65 : numSlots < 65536) :
    ∀ {ts : List Ty} (dstBase : Nat) (args : Tup (Arg K) ts) (vargs : Tup Val ts),
    evalArgs vs args = some vargs →
    dstBase + ts.length ≤ numSlots →
    (∀ m ∈ collectJumpMoves vs.length dstBase args,
      finFrame[m.1.toNat]? = some (evalJumpSrc frame m.2)) →
    (∀ idx, dstBase ≤ idx → idx < dstBase + ts.length →
      (∀ m ∈ collectJumpMoves vs.length dstBase args, idx ≠ m.1.toNat) →
      finFrame[idx]? = frame[idx]?) →
    ∀ k, k < ts.length → finFrame[dstBase + k]? = (encTup vargs)[k]?
  | [], _, (), (), _, _, _, _, k, hk => by cases hk
  | _ :: ts, dstBase, (a, as), (v, vs'), hev, hbd, hmov, hnot, k, hk => by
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
        have hrestProps := collectJumpMoves_slot_props (vs := vs) (by omega) (dstBase + 1) as vas
          has (by simp only [List.length_cons] at hbd; omega)
        have jev := jumpSrcOfArg_eval hrel hvs h65 ha
        cases k with
        | zero =>
          rw [Nat.add_zero]
          dsimp only [encTup, List.getElem?_cons_zero]
          dsimp only [collectJumpMoves] at hmov hnot
          cases hjs : jumpSrcOfArg vs.length a with
          | imm immv =>
            rw [hjs] at hmov jev
            have h0 := hmov _ List.mem_cons_self
            rw [hdstTo, jev.1] at h0
            exact h0
          | slot sv =>
            rw [hjs] at hmov hnot
            by_cases heq : UInt16.ofNat dstBase == sv
            · simp only [heq, ↓reduceIte] at hmov hnot
              have hnotD : ∀ m ∈ collectJumpMoves vs.length (dstBase + 1) as,
                  dstBase ≠ m.1.toNat := by
                intro m hm heqM
                rcases hrestProps.1 m hm with ⟨h1, _, _⟩
                omega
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
              rw [hdstTo, jev.1] at h0
              exact h0
        | succ k' =>
          simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
          dsimp only [encTup, List.getElem?_cons_succ]
          rw [show dstBase + (k' + 1) = (dstBase + 1) + k' by omega]
          apply collectJumpMoves_tgt_values hrel hvs h65 (dstBase + 1) as vas has
            (by simp only [List.length_cons] at hbd; omega)
          · intro m hm
            apply hmov m
            dsimp only [collectJumpMoves]
            cases hjs2 : jumpSrcOfArg vs.length a with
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
              rw [hjs3] at hm
              simp only [List.mem_cons] at hm
              rcases hm with rfl | hm
              · rw [hdstTo]; omega
              · exact hnotR m hm
            | slot sv =>
              rw [hjs3] at hm
              by_cases heq : UInt16.ofNat dstBase == sv
              · simp only [heq, ↓reduceIte] at hm
                exact hnotR m hm
              · simp only [heq, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hm
                rcases hm with rfl | hm
                · rw [hdstTo]; omega
                · exact hnotR m hm
          · exact hk

private theorem reachIn_jumpMoves_direct {P : Prog} {info : FnInfo}
    (hwf : wfRange P.code P.fns info info.entry.toNat info.codeLen.toNat = true)
    (origFrame : List UInt64) :
    ∀ (ms : List (Slot × JumpSrc)) (written : List Slot) (s : AVM.State),
    (∀ m ∈ ms, m.1.toNat < info.numSlots.toNat) →
    ms.Pairwise (fun a b => a.1.toNat < b.1.toNat) →
    noOverwrite written ms = true →
    (∀ w : Slot, w ∉ written → s.frame[w.toNat]? = origFrame[w.toNat]?) →
    s.frame.length = info.numSlots.toNat →
    CodeSliceAt P.code s.pc (ms.map fun (d, src) => emitSrcMove d src) →
    info.entry.toNat ≤ s.pc →
    s.pc + ms.length ≤ info.entry.toNat + info.codeLen.toNat →
    ∃ frame',
      ReachIn P ms.length s { s with pc := s.pc + ms.length, frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      (∀ m ∈ ms, frame'[m.1.toNat]? = some (evalJumpSrc origFrame m.2)) ∧
      (∀ k, (∀ m ∈ ms, k ≠ m.1.toNat) → frame'[k]? = s.frame[k]?)
  | [] => fun _ s _ _ _ _ hlen _ _ _ =>
    ⟨s.frame, by simpa using reachIn_zero P s, hlen, fun _ hm => (by cases hm), fun _ _ => rfl⟩
  | (d, src) :: rest => fun written s hltD hpw hno hpres hlen hcode hlo hhi => by
    dsimp only [List.map_cons] at hcode
    have hc1 := codeSliceAt_append_left (xs := [emitSrcMove d src]) hcode
    have hc2 := codeSliceAt_append_right (xs := [emitSrcMove d src]) hcode
    simp only [List.length_singleton] at hc2
    simp only [noOverwrite, Bool.and_eq_true] at hno
    rcases hno with ⟨hok, hnoR⟩
    have hsrcEq : evalJumpSrc s.frame src = evalJumpSrc origFrame src := by
      cases src with
      | imm _ => rfl
      | slot sv =>
        simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hok
        dsimp only [evalJumpSrc, AVM.frameGet, List.getD]
        rw [hpres sv hok]
    let frame1 := AVM.frameSet s.frame d (evalJumpSrc origFrame src)
    let s1 : AVM.State := { s with pc := s.pc + 1, frame := frame1 }
    have hdstep : AVM.dstep P (emitSrcMove d src).sem s = .next s1 := by
      rw [emitSrcMove_dstep, hsrcEq]
    have hr1 := reachIn_dstep (codeSliceAt_singleton_get hc1) hdstep
    have hdLt : d.toNat < info.numSlots.toNat := hltD (d, src) List.mem_cons_self
    have hpw' := List.pairwise_cons.mp hpw
    have hpres1 : ∀ w : Slot, w ∉ d :: written → s1.frame[w.toNat]? = origFrame[w.toNat]? := by
      intro w hw
      simp only [List.mem_cons, not_or] at hw
      dsimp only [s1, frame1, AVM.frameSet]
      have hne : w.toNat ≠ d.toNat := fun he => hw.1 (UInt16.toNat.inj he)
      rw [List.getElem?_set_ne hne.symm]
      exact hpres w hw.2
    have hih := reachIn_jumpMoves_direct hwf origFrame rest (d :: written) s1
      (fun m hm => hltD m (List.mem_cons_of_mem _ hm)) hpw'.2 hnoR hpres1
      (by simp [s1, frame1, frameSet_length, hlen]) hc2
      (by dsimp only [s1]; omega)
      (by dsimp only [s1]; simp only [List.length_cons] at hhi; omega)
    rcases hih with ⟨frame', hrR, hlen', hmemR, hnotR⟩
    have hcomb := reachIn_trans hr1 hrR
    have heq_st : { s1 with pc := s1.pc + rest.length, frame := frame' } =
        { s with pc := s.pc + ((d, src) :: rest).length, frame := frame' } := by
      simp only [s1, List.length_cons, Nat.add_assoc, Nat.add_comm 1 rest.length]
    rw [heq_st] at hcomb
    rw [show 1 + rest.length = ((d, src) :: rest).length by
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

private theorem reachIn_jumpPhase1_take {P : Prog} {info : FnInfo}
    (hwf : wfRange P.code P.fns info info.entry.toNat info.codeLen.toNat = true)
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (ms : List (Slot × JumpSrc))
    (scratchBase depth : Nat)
    (hcode : CodeSliceAt P.code s.pc
      (ms.mapIdx fun i (_, src) => emitSrcMove (UInt16.ofNat (scratchBase + i)) src))
    (hlo : info.entry.toNat ≤ s.pc)
    (hhi : s.pc + ms.length ≤ info.entry.toNat + info.codeLen.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (hdep : depth ≤ scratchBase) (hscLe : scratchBase ≤ info.numSlots.toNat)
    (hsrcLt : ∀ m ∈ ms, ∀ sv, m.2 = .slot sv → sv.toNat < depth) :
    ∀ n, n ≤ ms.length →
    ∃ s1,
      ReachIn P n s s1 ∧
      s1.pc = s.pc + n ∧ s1.stk = s.stk ∧ s1.mem = s.mem ∧ s1.retCount = s.retCount ∧
      s1.frame.length = info.numSlots.toNat ∧
      scratchBase + n ≤ info.numSlots.toNat ∧
      (∀ u, u < scratchBase → s1.frame[u]? = s.frame[u]?) ∧
      (∀ i, i < n → s1.frame[scratchBase + i]? =
        ms[i]?.map (fun m => evalJumpSrc s.frame m.2))
  | 0 => fun _ =>
    ⟨s, reachIn_zero P s, rfl, rfl, rfl, rfl, hlen, by omega,
      fun _ _ => rfl, fun _ hi => by cases hi⟩
  | k + 1 => fun hle => by
    have hih := reachIn_jumpPhase1_take hwf h65 s ms scratchBase depth hcode hlo hhi hlen hdep
      hscLe hsrcLt k (by omega)
    rcases hih with ⟨sk, hrk, hpck, hstkk, hmemk, hrck, hflenk, hscK, hpresK, hvalsK⟩
    have hltK : k < ms.length := by omega
    have hins : (ms.mapIdx fun i (_, src) =>
        emitSrcMove (UInt16.ofNat (scratchBase + i)) src)[k]? =
        some (emitSrcMove (UInt16.ofNat (scratchBase + k)) ms[k].2) := by
      rw [List.getElem?_mapIdx, List.getElem?_eq_getElem hltK]; rfl
    have hlenMap : (ms.mapIdx fun i (_, src) =>
        emitSrcMove (UInt16.ofNat (scratchBase + i)) src).length = ms.length := by simp
    have hgetK : P.code[sk.pc]? =
        some (emitSrcMove (UInt16.ofNat (scratchBase + k)) ms[k].2) := by
      rw [hpck]
      have hg := hcode.2 k (by rw [hlenMap]; exact hltK)
      rw [hins] at hg
      exact hg
    have hwfK := codeSliceAt_wf hwf hcode hlo (by rw [hlenMap]; exact hhi)
      (List.mem_of_getElem? hins)
    have hscNext : scratchBase + (k + 1) ≤ info.numSlots.toNat := by
      have hscLt65 : scratchBase + k < 65536 := by omega
      cases hsrcK : ms[k].2 with
      | slot sv =>
        rw [hsrcK] at hwfK
        dsimp only [emitSrcMove, Instr.wf] at hwfK
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hwfK
        rw [u16_toNat_ofNat_lt hscLt65] at hwfK
        omega
      | imm v =>
        rw [hsrcK] at hwfK
        dsimp only [emitSrcMove, Instr.wf] at hwfK
        simp only [decide_eq_true_eq] at hwfK
        rw [u16_toNat_ofNat_lt hscLt65] at hwfK
        omega
    have hsrcEq : evalJumpSrc sk.frame ms[k].2 = evalJumpSrc s.frame ms[k].2 := by
      cases hsrcK : ms[k].2 with
      | imm _ => rfl
      | slot sv =>
        have hsv : sv.toNat < scratchBase :=
          Nat.lt_of_lt_of_le (hsrcLt ms[k] (List.getElem_mem hltK) sv hsrcK) hdep
        dsimp only [evalJumpSrc, AVM.frameGet, List.getD]
        rw [hpresK sv.toNat hsv]
    let d := UInt16.ofNat (scratchBase + k)
    let frameNext := AVM.frameSet sk.frame d (evalJumpSrc s.frame ms[k].2)
    let sNext : AVM.State := { sk with pc := sk.pc + 1, frame := frameNext }
    have hdstep : AVM.dstep P (emitSrcMove d ms[k].2).sem sk = .next sNext := by
      rw [emitSrcMove_dstep, hsrcEq]
    have hdLt : d.toNat = scratchBase + k := u16_toNat_ofNat_lt (by omega)
    refine ⟨sNext, reachIn_trans hrk (reachIn_dstep hgetK hdstep),
      by dsimp only [sNext]; omega, hstkk, hmemk, hrck,
      by dsimp only [sNext, frameNext]; rw [frameSet_length]; exact hflenk,
      hscNext, fun u hu => ?_, fun i hi => ?_⟩
    · dsimp only [sNext, frameNext, AVM.frameSet]
      rw [List.getElem?_set_ne (by omega)]
      exact hpresK u hu
    · dsimp only [sNext, frameNext, AVM.frameSet]
      by_cases heq : i = k
      · subst heq
        rw [List.getElem?_eq_getElem hltK, ← hdLt, List.getElem?_set_self (by omega)]
        rfl
      · rw [List.getElem?_set_ne (by omega)]
        exact hvalsK i (by omega)

private theorem reachIn_jumpPhase2_take {P : Prog} (s : AVM.State) (origFrame : List UInt64)
    (ms : List (Slot × JumpSrc)) (scratchBase numSlots : Nat)
    (hcode : CodeSliceAt P.code s.pc
      (ms.mapIdx fun i (d, _) => Instr.mov d (UInt16.ofNat (scratchBase + i))))
    (hlen : s.frame.length = numSlots)
    (hpw : ms.Pairwise (fun a b => a.1.toNat < b.1.toNat))
    (hdLt : ∀ m ∈ ms, m.1.toNat < scratchBase)
    (hscBd : scratchBase + ms.length ≤ numSlots) (h65 : numSlots < 65536)
    (hvals1 : ∀ i, i < ms.length → s.frame[scratchBase + i]? =
      ms[i]?.map (fun m => evalJumpSrc origFrame m.2)) :
    ∀ n, n ≤ ms.length →
    ∃ s2,
      ReachIn P n s s2 ∧
      s2.pc = s.pc + n ∧ s2.stk = s.stk ∧ s2.mem = s.mem ∧ s2.retCount = s.retCount ∧
      s2.frame.length = numSlots ∧
      (∀ i, n ≤ i → i < ms.length → s2.frame[scratchBase + i]? = s.frame[scratchBase + i]?) ∧
      (∀ j, j < n → ∀ m, ms[j]? = some m →
        s2.frame[m.1.toNat]? = some (evalJumpSrc origFrame m.2)) ∧
      (∀ idx, idx < scratchBase → (∀ j, j < n → ∀ m, ms[j]? = some m → idx ≠ m.1.toNat) →
        s2.frame[idx]? = s.frame[idx]?)
  | 0 => fun _ =>
    ⟨s, reachIn_zero P s, rfl, rfl, rfl, rfl, hlen,
      fun _ _ _ => rfl, fun _ hj => (by cases hj), fun _ _ _ => rfl⟩
  | k + 1 => fun hle => by
    have hih := reachIn_jumpPhase2_take s origFrame ms scratchBase numSlots hcode hlen hpw hdLt
      hscBd h65 hvals1 k (by omega)
    rcases hih with ⟨sk, hrk, hpck, hstkk, hmemk, hrck, hflenk, hscPres, hvalsK, hnotK⟩
    have hltK : k < ms.length := by omega
    have hins : (ms.mapIdx fun i (d, _) => Instr.mov d (UInt16.ofNat (scratchBase + i)))[k]? =
        some (.mov ms[k].1 (UInt16.ofNat (scratchBase + k))) := by
      rw [List.getElem?_mapIdx, List.getElem?_eq_getElem hltK]; rfl
    have hlenMap : (ms.mapIdx fun i (d, _) =>
        Instr.mov d (UInt16.ofNat (scratchBase + i))).length = ms.length := by simp
    have hgetK : P.code[sk.pc]? = some (.mov ms[k].1 (UInt16.ofNat (scratchBase + k))) := by
      rw [hpck]
      have hg := hcode.2 k (by rw [hlenMap]; exact hltK)
      rw [hins] at hg
      exact hg
    have hscSlot : (UInt16.ofNat (scratchBase + k)).toNat = scratchBase + k :=
      u16_toNat_ofNat_lt (by omega)
    have hfg : AVM.frameGet sk.frame (UInt16.ofNat (scratchBase + k)) =
        evalJumpSrc origFrame ms[k].2 := by
      dsimp only [AVM.frameGet, List.getD]
      rw [hscSlot, hscPres k (Nat.le_refl _) hltK, hvals1 k hltK, List.getElem?_eq_getElem hltK]
      rfl
    let frameNext := AVM.frameSet sk.frame ms[k].1 (evalJumpSrc origFrame ms[k].2)
    let sNext : AVM.State := { sk with pc := sk.pc + 1, frame := frameNext }
    have hdstep : AVM.dstep P (Instr.mov ms[k].1 (UInt16.ofNat (scratchBase + k))).sem sk =
        .next sNext := by
      dsimp only [Instr.sem, AVM.dstep]
      rw [hfg]; rfl
    have hmkLt : ms[k].1.toNat < scratchBase := hdLt ms[k] (List.getElem_mem hltK)
    refine ⟨sNext, reachIn_trans hrk (reachIn_dstep hgetK hdstep),
      by dsimp only [sNext]; omega, hstkk, hmemk, hrck,
      by dsimp only [sNext, frameNext]; rw [frameSet_length]; exact hflenk, ?_, ?_, ?_⟩
    · intro i hi1 hi2
      dsimp only [sNext, frameNext, AVM.frameSet]
      rw [List.getElem?_set_ne (by omega)]
      exact hscPres i (by omega) hi2
    · intro j hj m hm
      dsimp only [sNext, frameNext, AVM.frameSet]
      by_cases hjk : j = k
      · subst hjk
        rw [List.getElem?_eq_getElem hltK, Option.some.injEq] at hm
        subst hm
        exact List.getElem?_set_self (by omega)
      · have hne : m.1.toNat ≠ ms[k].1.toNat := by
          have hpw_get := List.pairwise_iff_getElem.mp hpw
          rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hm
          subst hm
          have := hpw_get j k (by omega) hltK (by omega)
          omega
        rw [List.getElem?_set_ne hne.symm]
        exact hvalsK j (by omega) m hm
    · intro idx hidx hnot
      dsimp only [sNext, frameNext, AVM.frameSet]
      have hneK : idx ≠ ms[k].1.toNat :=
        hnot k (Nat.lt_succ_self k) ms[k] (List.getElem?_eq_getElem hltK)
      rw [List.getElem?_set_ne hneK.symm]
      exact hnotK idx hidx (fun j hj m hm => hnot j (by omega) m hm)

public theorem reachIn_emitJumpMoves {P : Prog} {info : FnInfo}
    (hwf : wfRange P.code P.fns info info.entry.toNat info.codeLen.toNat = true)
    (h65 : info.numSlots.toNat < 65536) (h32 : info.entry.toNat + info.codeLen.toNat < 2 ^ 32)
    (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {ts : List Ty} (vs_tgt : List ((t : Ty) × Val t)) (tgtPc : Nat)
    (args : Tup (Arg K) ts) (vargs : Tup Val ts)
    (hcode : CodeSliceAt P.code s.pc (emitJumpMoves vs.length vs_tgt.length tgtPc args))
    (hlo : info.entry.toNat ≤ s.pc)
    (hhi : s.pc + (emitJumpMoves vs.length vs_tgt.length tgtPc args).length ≤
      info.entry.toNat + info.codeLen.toNat)
    (_ : info.entry.toNat ≤ tgtPc)
    (htgtHi : tgtPc < info.entry.toNat + info.codeLen.toNat)
    (hrel : EnvRel vs s.frame) (hrelTgt : EnvRel vs_tgt s.frame)
    (hsd : vs_tgt.length ≤ vs.length) (hdepth : vs.length ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (hev : evalArgs vs args = some vargs) :
    ∃ frame',
      ReachIn P (emitJumpMoves vs.length vs_tgt.length tgtPc args).length s
        { s with pc := tgtPc, frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs_tgt.length + ts.length ≤ info.numSlots.toNat ∧
      EnvRel (pushTup vargs vs_tgt) frame' ∧
      (∀ k, k < vs_tgt.length → frame'[k]? = s.frame[k]?) := by
  have hsdLe : vs_tgt.length + ts.length ≤ info.numSlots.toNat :=
    collectJumpMoves_savedDepth_le hwf h65 hdepth hsd args vargs hev hcode hlo hhi
  have hslotP := collectJumpMoves_slot_props (vs := vs) (by omega) vs_tgt.length args vargs hev
    (by omega)
  have htgt32 : (UInt32.ofNat tgtPc).toNat = tgtPc := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  dsimp only [emitJumpMoves] at hcode hhi ⊢
  split at hcode
  · rename_i hno
    simp only [hno, ↓reduceIte] at hhi ⊢
    let moves := collectJumpMoves vs.length vs_tgt.length args
    have hc1 := codeSliceAt_append_left hcode
    have hc2 := codeSliceAt_append_right hcode
    rw [List.length_map] at hc2
    have hlenTot : (moves.map (fun (d, src) => emitSrcMove d src) ++
        [Instr.jmp (UInt32.ofNat tgtPc)]).length = moves.length + 1 := by simp
    have hdir := reachIn_jumpMoves_direct hwf s.frame moves [] s
      (fun m hm => by rcases hslotP.1 m hm with ⟨_, h2, _⟩; omega)
      hslotP.2 hno (fun _ _ => rfl) hlen hc1 hlo
      (by rw [hlenTot] at hhi; omega)
    rcases hdir with ⟨frame', hrMoves, hlen', hmem', hnot'⟩
    have hjmp : AVM.dstep P (Instr.jmp (UInt32.ofNat tgtPc)).sem
        { s with pc := s.pc + moves.length, frame := frame' } =
        .next { s with pc := tgtPc, frame := frame' } := by
      dsimp only [Instr.sem, AVM.dstep]
      rw [htgt32]
    have hcomb := reachIn_trans hrMoves (reachIn_dstep (codeSliceAt_singleton_get hc2) hjmp)
    rw [← hlenTot] at hcomb
    have hloPres : ∀ k, k < vs_tgt.length → frame'[k]? = s.frame[k]? := fun k hk =>
      hnot' k (fun m hm hkm => by rcases hslotP.1 m hm with ⟨h1, _, _⟩; omega)
    have htgtVals := collectJumpMoves_tgt_values hrel hdepth h65 vs_tgt.length args vargs hev hsdLe
      hmem' (fun idx _ _ hnot => hnot' idx hnot)
    refine ⟨frame', hcomb, hlen', hsdLe, ?_, hloPres⟩
    exact envRel_of_range vargs hrelTgt (hlen'.trans hlen.symm) (by rw [hlen]; exact hsdLe)
      (by omega) hloPres htgtVals
  · rename_i hno
    simp only [hno, Bool.false_eq_true, ↓reduceIte] at hhi ⊢
    let moves := collectJumpMoves vs.length vs_tgt.length args
    let scratchBase := max vs.length (vs_tgt.length + ts.length)
    let phase1 := moves.mapIdx fun i (_, src) => emitSrcMove (UInt16.ofNat (scratchBase + i)) src
    let phase2 := moves.mapIdx fun i (d, _) => Instr.mov d (UInt16.ofNat (scratchBase + i))
    have hlen1 : phase1.length = moves.length := by simp [phase1]
    have hlen2 : phase2.length = moves.length := by simp [phase2]
    have hc12 := codeSliceAt_append_left (xs := phase1 ++ phase2)
      (ys := [Instr.jmp (UInt32.ofNat tgtPc)]) (by simpa only [List.append_assoc] using hcode)
    have hc3 := codeSliceAt_append_right (xs := phase1 ++ phase2)
      (ys := [Instr.jmp (UInt32.ofNat tgtPc)]) (by simpa only [List.append_assoc] using hcode)
    rw [List.length_append, hlen1, hlen2] at hc3
    have hc1 := codeSliceAt_append_left hc12
    have hc2 := codeSliceAt_append_right hc12
    rw [hlen1] at hc2
    have hlenTot : (phase1 ++ phase2 ++ [Instr.jmp (UInt32.ofNat tgtPc)]).length =
        moves.length + moves.length + 1 := by simp [phase1, phase2, Nat.add_assoc]
    have hp1 := reachIn_jumpPhase1_take hwf h65 s moves scratchBase vs.length hc1 hlo
      (by rw [hlenTot] at hhi; omega) hlen (Nat.le_max_left _ _)
      (Nat.max_le.mpr ⟨hdepth, hsdLe⟩) (fun m hm sv hsv => (hslotP.1 m hm).2.2 sv hsv)
      moves.length (Nat.le_refl _)
    rcases hp1 with ⟨s1, hr1, hpc1, hstk1, hmem1, hrc1, hlen1f, hscBd, hpres1, hvals1⟩
    have hc2' : CodeSliceAt P.code s1.pc phase2 := by rw [hpc1]; exact hc2
    have hp2 := reachIn_jumpPhase2_take s1 s.frame moves scratchBase info.numSlots.toNat hc2'
      hlen1f hslotP.2 (fun m hm => by
        rcases hslotP.1 m hm with ⟨_, h2, _⟩
        exact Nat.lt_of_lt_of_le h2 (Nat.le_max_right _ _))
      hscBd h65 hvals1 moves.length (Nat.le_refl _)
    rcases hp2 with ⟨s2, hr2, hpc2, hstk2, hmem2, hrc2, hlen2f, _, hvals2, hnot2⟩
    have hjmp : AVM.dstep P (Instr.jmp (UInt32.ofNat tgtPc)).sem s2 =
        .next { s with pc := tgtPc, frame := s2.frame } := by
      dsimp only [Instr.sem, AVM.dstep]
      rw [htgt32, hstk2.trans hstk1, hmem2.trans hmem1, hrc2.trans hrc1]
    have hget3 : P.code[s2.pc]? = some (.jmp (UInt32.ofNat tgtPc)) := by
      have hg := codeSliceAt_singleton_get hc3
      rwa [← Nat.add_assoc, ← hpc1, ← hpc2] at hg
    have hcomb := reachIn_trans (reachIn_trans hr1 hr2) (reachIn_dstep hget3 hjmp)
    rw [← hlenTot] at hcomb
    have hmem2' : ∀ m ∈ moves, s2.frame[m.1.toNat]? = some (evalJumpSrc s.frame m.2) := by
      intro m hm
      rcases List.getElem_of_mem hm with ⟨j, hj, hgetJ⟩
      exact hvals2 j hj m (by rw [List.getElem?_eq_getElem hj, hgetJ])
    have hnot2' : ∀ idx, idx < scratchBase → (∀ m ∈ moves, idx ≠ m.1.toNat) →
        s2.frame[idx]? = s.frame[idx]? := by
      intro idx hidx hnotM
      rw [hnot2 idx hidx (fun j hj m hm => hnotM m (List.mem_of_getElem? hm)), hpres1 idx hidx]
    have hloPres : ∀ k, k < vs_tgt.length → s2.frame[k]? = s.frame[k]? := fun k hk =>
      hnot2' k (Nat.lt_of_lt_of_le hk (Nat.le_trans hsd (Nat.le_max_left _ _)))
        (fun m hm hkm => by rcases hslotP.1 m hm with ⟨h1, _, _⟩; omega)
    have htgtVals := collectJumpMoves_tgt_values hrel hdepth h65 vs_tgt.length args vargs hev hsdLe
      hmem2' (fun idx _ hlt hnotM =>
        hnot2' idx (Nat.lt_of_lt_of_le hlt (Nat.le_max_right _ _)) hnotM)
    refine ⟨s2.frame, hcomb, hlen2f, hsdLe, ?_, hloPres⟩
    exact envRel_of_range vargs hrelTgt (hlen2f.trans hlen.symm) (by rw [hlen]; exact hsdLe)
      (by omega) hloPres htgtVals

/-! ## Load, Store, and Return Execution Lemmas -/

private theorem bytes_cases_of_memSupported {n : Nat}
    (h : tyFiMemSupported (.bits n) = true) :
    0 < n ∧ n ≤ 64 ∧ ((n + 7) / 8 = 1 ∨ (n + 7) / 8 = 2 ∨ (n + 7) / 8 = 4 ∨ (n + 7) / 8 = 8) := by
  simp only [tyFiMemSupported, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  rcases h with ⟨⟨h0, hn⟩, hb⟩
  exact ⟨h0, hn, by omega⟩

public theorem reachIn_emitLoad {P : Prog} {info : FnInfo}
    (hwf : wfRange P.code P.fns info info.entry.toNat info.codeLen.toNat = true)
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    (t : Ty) (a : Arg K i64) (aVal : BitVec 64) (v : Val t)
    (hsup : tyFiMemSupported t = true)
    (hcode : CodeSliceAt P.code s.pc (emitLoad vs.length t a))
    (hlo : info.entry.toNat ≤ s.pc)
    (hhi : s.pc + (emitLoad vs.length t a).length ≤ info.entry.toNat + info.codeLen.toNat)
    (hrel : EnvRel vs s.frame) (hdepth : vs.length ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heva : evalArg vs a = some aVal) (hload : loadVal s.mem t aVal = some v) :
    ∃ frame',
      ReachIn P (emitLoad vs.length t a).length s
        { s with pc := s.pc + (emitLoad vs.length t a).length, frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup (as := [t]) (v, ()) vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  have hlenTot : (emitLoad vs.length t a).length = argImmCost a + 1 :=
    emitLoad_length vs.length t a
  dsimp only [emitLoad] at hcode
  have h1 := codeSliceAt_append_left hcode
  have h2 := codeSliceAt_append_right hcode
  have hlen1 := materializeArg_length vs.length vs.length a
  have hwfLast := codeSliceAt_wf hwf h2 (by omega)
    (by rw [hlenTot] at hhi; rw [hlen1]; exact hhi) (List.mem_singleton.mpr rfl)
  have hltNum : vs.length < info.numSlots.toNat := by
    cases t with
    | bool =>
      dsimp only [Instr.wf] at hwfLast
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwfLast
      rw [u16_toNat_ofNat_lt (by omega)] at hwfLast
      exact hwfLast.1
    | bits n =>
      dsimp only at hwfLast
      rcases bytes_cases_of_memSupported hsup with ⟨_, _, hb1 | hb2 | hb4 | hb8⟩
      · rw [hb1] at hwfLast; dsimp only [Instr.wf] at hwfLast
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hwfLast
        rw [u16_toNat_ofNat_lt (by omega)] at hwfLast; exact hwfLast.1
      · rw [hb2] at hwfLast; dsimp only [Instr.wf] at hwfLast
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hwfLast
        rw [u16_toNat_ofNat_lt (by omega)] at hwfLast; exact hwfLast.1
      · rw [hb4] at hwfLast; dsimp only [Instr.wf] at hwfLast
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hwfLast
        rw [u16_toNat_ofNat_lt (by omega)] at hwfLast; exact hwfLast.1
      · rw [hb8] at hwfLast; dsimp only [Instr.wf] at hwfLast
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hwfLast
        rw [u16_toNat_ofNat_lt (by omega)] at hwfLast; exact hwfLast.1
    | float _ | pair _ _ => simp [tyFiMemSupported] at hsup
  have hmat := reachIn_materializeArg_ex h1 hrel heva (Nat.le_refl _)
    (by cases a <;> dsimp only [argImmCost] <;> omega) h65 hlen
  dsimp only at hmat
  rcases hmat with ⟨s1, hrmat, hpc1, hstk, hmem, hrc, hflen, hrel1, hpres, hfget, _⟩
  let frame' := AVM.frameSet s1.frame (UInt16.ofNat vs.length) (encVal v)
  have hget2 := codeSliceAt_singleton_get (by simpa only [hlen1, ← hpc1] using h2)
  have hd2 : AVM.dstep P (match t with
      | .bool => Instr.ldBool (UInt16.ofNat vs.length) (materializeArg vs.length vs.length a).2.1
      | .bits n =>
        let m := widthMask n
        match (n + 7) / 8 with
        | 1 => Instr.ld1 (UInt16.ofNat vs.length) (materializeArg vs.length vs.length a).2.1 m
        | 2 => Instr.ld2 (UInt16.ofNat vs.length) (materializeArg vs.length vs.length a).2.1 m
        | 4 => Instr.ld4 (UInt16.ofNat vs.length) (materializeArg vs.length vs.length a).2.1 m
        | 8 => Instr.ld8 (UInt16.ofNat vs.length) (materializeArg vs.length vs.length a).2.1 m
        | _ => Instr.trap
      | _ => Instr.trap).sem s1 = .next { s1 with pc := s1.pc + 1, frame := frame' } := by
    cases t with
    | bool =>
      dsimp only [Instr.sem, AVM.dstep]
      rw [hfget, hmem, memLoad_bool_eq, hload]
      rfl
    | bits n =>
      dsimp only
      rcases bytes_cases_of_memSupported hsup with ⟨_, hn, hb1 | hb2 | hb4 | hb8⟩
      · rw [hb1]
        change AVM.dstep P (Instr.ld1 _ _ _).sem s1 = _
        dsimp only [Instr.sem, AVM.dstep]
        have hm := memLoad_bits_eq s.mem hn aVal
        change AVM.memLoad s.mem ((n + 7) / 8) false _ _ = _ at hm
        rw [hb1] at hm
        rw [hfget, hmem, hm, hload]; rfl
      · rw [hb2]
        change AVM.dstep P (Instr.ld2 _ _ _).sem s1 = _
        dsimp only [Instr.sem, AVM.dstep]
        have hm := memLoad_bits_eq s.mem hn aVal
        change AVM.memLoad s.mem ((n + 7) / 8) false _ _ = _ at hm
        rw [hb2] at hm
        rw [hfget, hmem, hm, hload]; rfl
      · rw [hb4]
        change AVM.dstep P (Instr.ld4 _ _ _).sem s1 = _
        dsimp only [Instr.sem, AVM.dstep]
        have hm := memLoad_bits_eq s.mem hn aVal
        change AVM.memLoad s.mem ((n + 7) / 8) false _ _ = _ at hm
        rw [hb4] at hm
        rw [hfget, hmem, hm, hload]; rfl
      · rw [hb8]
        change AVM.dstep P (Instr.ld8 _ _ _).sem s1 = _
        dsimp only [Instr.sem, AVM.dstep]
        have hm := memLoad_bits_eq s.mem hn aVal
        change AVM.memLoad s.mem ((n + 7) / 8) false _ _ = _ at hm
        rw [hb8] at hm
        rw [hfget, hmem, hm, hload]; rfl
    | float _ | pair _ _ => simp [tyFiMemSupported] at hsup
  have hcomb := reachIn_trans hrmat (reachIn_dstep hget2 hd2)
  have heq_st : { s1 with pc := s1.pc + 1, frame := frame' } =
      { s with pc := s.pc + (argImmCost a + 1), frame := frame' } := by
    simp only [hpc1, hstk, hmem, hrc, Nat.add_assoc]
  rw [heq_st] at hcomb
  rw [hlenTot]
  refine ⟨frame', hcomb, by simp [frame', frameSet_length, hflen], by omega,
    envRel_cons hrel1 (by omega) (by omega) t v, fun k hk => ?_⟩
  dsimp only [frame', AVM.frameSet]
  rw [List.getElem?_set_ne (by rw [u16_toNat_ofNat_lt (by omega)]; omega)]
  exact hpres k hk

public theorem reachIn_emitStore {P : Prog} {info : FnInfo}
    (hwf : wfRange P.code P.fns info info.entry.toNat info.codeLen.toNat = true)
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {t : Ty} (v : Arg K t) (a : Arg K i64) (vVal : Val t) (aVal : BitVec 64)
    {li : Int} (hsup : tyFiMemSupported t = true)
    (hcode : CodeSliceAt P.code s.pc (emitStore vs.length v a))
    (hlo : info.entry.toNat ≤ s.pc)
    (hhi : s.pc + (emitStore vs.length v a).length ≤ info.entry.toNat + info.codeLen.toNat)
    (hrel : EnvRel vs s.frame) (hdepth : vs.length ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (hevv : evalArg vs v = some vVal) (heva : evalArg vs a = some aVal)
    (hload : s.mem.loadInt aVal t.bytes = some li) :
    ∃ frame',
      ReachIn P (emitStore vs.length v a).length s
        { s with
          pc := s.pc + (emitStore vs.length v a).length
          frame := frame'
          mem := storeMem s.mem t aVal vVal } ∧
      frame'.length = info.numSlots.toNat ∧
      EnvRel vs frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  have hlenTot : (emitStore vs.length v a).length = argImmCost v + argImmCost a + 1 :=
    emitStore_length vs.length v a
  dsimp only [emitStore] at hcode
  have h12 := codeSliceAt_append_left hcode
  have h3 := codeSliceAt_append_right hcode
  simp only [List.length_append, materializeArg_length] at h3
  have hm2 := reachIn_mat2 hwf h65 s vs v a vVal aVal (s.pc + argImmCost v + argImmCost a + 1)
    h12 hlo (by omega)
    (by rw [hlenTot] at hhi; omega) hrel hdepth hlen hevv heva
  dsimp only at hm2
  rcases hm2 with ⟨s2, hr2, hpc2, hstk2, hmem2, hrc2, hflen2, hrel2, hpres2, hf1, hf2, _, _⟩
  have hms := memStore_eq_storeMem s.mem hsup vVal aVal
  rw [hload] at hms
  simp only [Option.map_some] at hms
  have hr3 : ReachIn P 1 s2
      { s2 with pc := s2.pc + 1, mem := storeMem s.mem t aVal vVal } := by
    cases t with
    | bool =>
      have hget3 := codeSliceAt_singleton_get h3
      rw [← Nat.add_assoc, ← hpc2] at hget3
      apply reachIn_dstep hget3
      dsimp only [Instr.sem, AVM.dstep]
      change AVM.memStore s.mem 1 _ _ = _ at hms
      rw [hf1, hf2, hmem2, hms]
    | bits n =>
      have hget3 := codeSliceAt_singleton_get h3
      dsimp only at hget3
      dsimp only [Ty.bytes] at hms
      rw [← Nat.add_assoc, ← hpc2] at hget3
      rcases bytes_cases_of_memSupported hsup with ⟨_, _, hb | hb | hb | hb⟩ <;>
      · rw [hb] at hget3 hms
        simp only at hget3
        apply reachIn_dstep hget3
        dsimp only [Instr.sem, AVM.dstep]
        rw [hf1, hf2, hmem2, hms]
    | float _ | pair _ _ => simp [tyFiMemSupported] at hsup
  have hcomb := reachIn_trans hr2 hr3
  have heq_st : { s2 with pc := s2.pc + 1, mem := storeMem s.mem t aVal vVal } =
      { s with
        pc := s.pc + (argImmCost v + argImmCost a + 1)
        frame := s2.frame
        mem := storeMem s.mem t aVal vVal } := by
    simp only [hpc2, hstk2, hrc2, Nat.add_assoc]
  rw [heq_st] at hcomb
  rw [hlenTot]
  exact ⟨s2.frame, hcomb, hflen2, hrel2, hpres2⟩

private theorem simCont_ret_dstep {P : Prog} {s : AVM.State} {rs : List Ty}
    (rets : Tup Val rs) (resBase : Slot)
    (hget : P.code[s.pc]? = some (.ret resBase))
    (hread : AVM.readSlice s.frame resBase.toNat s.retCount = encTup rets) :
    SimCont P s rets s.mem := by
  dsimp only [SimCont]
  cases hstk : s.stk with
  | nil =>
    refine ⟨1, ?_⟩
    dsimp only [AVM.run, AVM.step]
    rw [hget]
    dsimp only [Instr.sem, AVM.dstep]
    rw [hread, hstk]
  | cons saved rest =>
    refine ⟨1, ?_⟩
    have hd : AVM.dstep P (Instr.ret resBase).sem s =
        .next
          { pc := saved.pc
            frame := AVM.writeSlice saved.frame saved.retBase.toNat (encTup rets)
            retCount := saved.retCount
            mem := s.mem
            stk := rest } := by
      dsimp only [Instr.sem, AVM.dstep]
      rw [hread, hstk]
    exact reachIn_dstep hget hd

public theorem simCont_emitRet {P : Prog} {info : FnInfo}
    (hwf : wfRange P.code P.fns info info.entry.toNat info.codeLen.toNat = true)
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {rs : List Ty} (vs' : Tup (Arg K) rs) (rets : Tup Val rs)
    (hcode : CodeSliceAt P.code s.pc (emitRet vs.length vs'))
    (hlo : info.entry.toNat ≤ s.pc)
    (hhi : s.pc + (emitRet vs.length vs').length ≤ info.entry.toNat + info.codeLen.toNat)
    (hrel : EnvRel vs s.frame) (hdepth : vs.length ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (hretc : s.retCount = info.retCount.toNat) (hretLen : info.retCount.toNat = rs.length)
    (hev : evalArgs vs vs' = some rets) :
    SimCont P s rets s.mem := by
  cases rs with
  | nil =>
    rcases vs' with ⟨⟩; rcases rets with ⟨⟩
    dsimp only [emitRet] at hcode
    exact simCont_ret_dstep (rs := []) () 0 (codeSliceAt_singleton_get hcode)
      (by rw [hretc, hretLen, List.length_nil]; rfl)
  | cons r0 rs0 =>
    rcases vs' with ⟨a0, as0⟩; rcases rets with ⟨v0, vs0⟩
    cases rs0 with
    | nil =>
      rcases as0 with ⟨⟩; rcases vs0 with ⟨⟩
      cases a0 with
      | var i =>
        dsimp only [emitRet] at hcode
        dsimp only [evalArgs, Option.bind_eq_bind] at hev
        cases ha : evalArg vs (.var i) with
        | none => rw [ha] at hev; cases hev
        | some va =>
          rw [ha] at hev
          simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hev
          have hva : va = v0 := hev.1
          subst hva
          have hl := envRel_lookupV hrel (by omega) ha
          have hread : AVM.readSlice s.frame (slotOf vs.length i).toNat s.retCount =
              encTup (ts := [r0]) (va, ()) := by
            rw [hretc, hretLen, List.length_singleton]
            dsimp only [AVM.readSlice, encTup]
            dsimp only [AVM.frameGet] at hl
            rw [hl]
          exact simCont_ret_dstep (rs := [r0]) (va, ()) (slotOf vs.length i)
            (codeSliceAt_singleton_get hcode) hread
      | imm c =>
        dsimp only [emitRet] at hcode hhi
        have hc1 := codeSliceAt_append_left hcode
        have hc2 := codeSliceAt_append_right hcode
        rw [emitArgsTo_length (ts := [r0])] at hc2
        have hlenTot : (emitArgsTo vs.length vs.length (ts := [r0]) (Arg.imm c, ()) ++
            [Instr.ret (UInt16.ofNat vs.length)]).length = 2 := by
          rw [List.length_append, emitArgsTo_length (ts := [r0])]; rfl
        have hwfLast := codeSliceAt_wf hwf hc2 (by omega)
          (by rw [hlenTot] at hhi; exact hhi) (List.mem_singleton.mpr rfl)
        dsimp only [Instr.wf] at hwfLast
        simp only [decide_eq_true_eq] at hwfLast
        rw [u16_toNat_ofNat_lt (by omega)] at hwfLast
        have hr1 := reachIn_emitArgsTo (P := P) h65 (ts := [r0]) vs.length (Arg.imm c, ())
          (v0, ()) s hc1 hrel hev (Nat.le_refl _) (by rw [← hretLen]; exact hwfLast) hlen
        simp only [List.length_singleton] at hr1
        let s1 : AVM.State :=
          { s with
            pc := s.pc + 1
            frame := AVM.writeSlice s.frame vs.length (encTup (ts := [r0]) (v0, ())) }
        have hread : AVM.readSlice s1.frame (UInt16.ofNat vs.length).toNat s1.retCount =
            encTup (ts := [r0]) (v0, ()) := by
          dsimp only [s1]
          rw [u16_toNat_ofNat_lt (by omega), hretc, hretLen]
          have hbd : vs.length + (encTup (ts := [r0]) (v0, ())).length ≤ s.frame.length := by
            rw [encTup_length, hlen, ← hretLen]; exact hwfLast
          exact readSlice_writeSlice s.frame vs.length (encTup (ts := [r0]) (v0, ())) hbd
        have hsim1 := simCont_ret_dstep (rs := [r0]) (v0, ()) (UInt16.ofNat vs.length)
          (codeSliceAt_singleton_get hc2) hread
        exact simCont_of_reachIn hr1 rfl hsim1
    | cons r1 rs1 =>
      dsimp only [emitRet] at hcode hhi
      have hc1 := codeSliceAt_append_left hcode
      have hc2 := codeSliceAt_append_right hcode
      rw [emitArgsTo_length (ts := r0 :: r1 :: rs1)] at hc2
      have hlenTot : (emitArgsTo vs.length vs.length (ts := r0 :: r1 :: rs1) (a0, as0) ++
          [Instr.ret (UInt16.ofNat vs.length)]).length = (r0 :: r1 :: rs1).length + 1 := by
        rw [List.length_append, emitArgsTo_length (ts := r0 :: r1 :: rs1)]; rfl
      have hwfLast := codeSliceAt_wf hwf hc2 (by omega)
        (by rw [hlenTot] at hhi; exact hhi) (List.mem_singleton.mpr rfl)
      dsimp only [Instr.wf] at hwfLast
      simp only [decide_eq_true_eq] at hwfLast
      rw [u16_toNat_ofNat_lt (by omega)] at hwfLast
      have hr1 := reachIn_emitArgsTo (P := P) h65 (ts := r0 :: r1 :: rs1) vs.length (a0, as0)
        (v0, vs0) s hc1 hrel hev (Nat.le_refl _) (by rw [← hretLen]; exact hwfLast) hlen
      let s1 : AVM.State :=
        { s with
          pc := s.pc + (r0 :: r1 :: rs1).length
          frame := AVM.writeSlice s.frame vs.length (encTup (ts := r0 :: r1 :: rs1) (v0, vs0)) }
      have hread : AVM.readSlice s1.frame (UInt16.ofNat vs.length).toNat s1.retCount =
          encTup (ts := r0 :: r1 :: rs1) (v0, vs0) := by
        dsimp only [s1]
        rw [u16_toNat_ofNat_lt (by omega), hretc, hretLen]
        have hbd : vs.length + (encTup (ts := r0 :: r1 :: rs1) (v0, vs0)).length ≤
            s.frame.length := by
          rw [encTup_length, hlen, ← hretLen]; exact hwfLast
        simpa only [encTup_length] using
          readSlice_writeSlice s.frame vs.length (encTup (ts := r0 :: r1 :: rs1) (v0, vs0)) hbd
      have hsim1 := simCont_ret_dstep (rs := r0 :: r1 :: rs1) (v0, vs0) (UInt16.ofNat vs.length)
        (codeSliceAt_singleton_get hc2) hread
      change ReachIn P (r0 :: r1 :: rs1).length s _ at hr1
      exact simCont_of_reachIn hr1 rfl hsim1

end LeanQbe.T.FastInterp
