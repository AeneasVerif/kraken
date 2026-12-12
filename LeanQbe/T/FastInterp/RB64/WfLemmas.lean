/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.Statements
public import LeanQbe.T.FastInterp.RB64.CompileLemmasCode
import LeanQbe.T.FastInterp.RB64.WfLemmasOp
import LeanQbe.T.FastInterp.RB64.SemLemmas
import LeanQbe.T.FastInterp.CompileSoundCommon
import LeanQbe.T.FastInterp.EnvRelLemmas
import LeanQbe.T.FlatDirectLemmas

/-!
# Module Well-Formedness, Closure, and Slot Bounds (`WfLemmas`)

Proves the structural `RB64` contracts matching `LeanQbe.T.FastInterp.RB64.Statements`:
* `reqSlots_lt_of_compile`: `fnReqSlots (fnToTFlatFn fn) < 65536` for every `fn ∈ M.fns`.
* `compileModule_wf : CompileModuleWf` (`R.wf = true`, `R.closed = true`,
  `R.fnNames`, per-function `findFn` / `arity` / `retCount` / `numSlots < 65536`).
* `compileModule_fn_info`: full compiled function metadata and `RB64CodeAt` invariants for
  `CompileLemmas.lean`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.FastInterp.QbeToRB64

/-! ## 1. `emit` / `emitBlocks` Well-Formedness -/

private theorem collectGroupLbls_mem_bounds {rs : List Ty} (dctx' : DepthCtx) (savedDepth : Nat)
    (lo hi : Nat) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) → (curPc : Nat) → (acc : List LblInfo) →
    lo ≤ curPc → curPc + QbeToRB64.sizeBlocks dctx' bodies ≤ hi →
    (∀ info ∈ acc, lo ≤ info.pc ∧ info.pc < hi) →
    ∀ info ∈ QbeToRB64.collectGroupLbls dctx' savedDepth bodies curPc acc,
      lo ≤ info.pc ∧ info.pc < hi
  | _, .nil, _, acc, _, _, hacc, info, hmem => hacc info hmem
  | _, .cons (ts := ts) b bs, curPc, acc, hlo, hhi, hacc, info, hmem => by
    dsimp only [QbeToRB64.collectGroupLbls] at hmem
    dsimp only [QbeToRB64.sizeBlocks] at hhi
    have hpos : 0 < QbeToRB64.size (dctx'.pushDepth ts.length) b := rb64_size_pos _ b
    apply collectGroupLbls_mem_bounds dctx' savedDepth lo hi bs _ _
      (by omega) (by omega) _ info hmem
    intro x hx; simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · dsimp only; exact ⟨hlo, by omega⟩
    · exact hacc x hx

private theorem pushTypes_len {α : Type} :
    ∀ (ts acc : List α), (pushTypes ts acc).length = acc.length + ts.length
  | [], acc => by simp [pushTypes]
  | _ :: ts, acc => by
    dsimp only [pushTypes]; rw [pushTypes_len ts _]; simp only [List.length_cons]; omega

private theorem slotOf_lt_ns {depth i ns : Nat} (hi : i < depth) (hdp : depth ≤ ns)
    (h65 : ns < 65536) : (slotOf depth i).toNat < ns := by
  have := (slotOf_toNat hi (by omega)).2; omega

private theorem rb64_tgtInRange_of_bounds {caller : RB64.FnInfo} {pc : Nat}
    (h1 : caller.entry.toNat ≤ pc) (h2 : pc < caller.entry.toNat + caller.codeLen.toNat)
    (h3 : caller.entry.toNat + caller.codeLen.toNat < 2 ^ 32) :
    RB64.tgtInRange caller (UInt32.ofNat pc) = true := by
  dsimp only [RB64.tgtInRange, FastInterp.tgtInRange]
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨h1, h2⟩

mutual
private theorem emit_wf (sigs : List SigEntry) (fnTable : List FnEntry)
    (fns : Array RB64.FnInfo) (caller : RB64.FnInfo) {rs : List Ty}
    (hrc : caller.retCount.toNat = rs.length)
    (h65 : caller.numSlots.toNat < 65536)
    (h32 : caller.entry.toNat + caller.codeLen.toNat < 2 ^ 32)
    (htbl : ∀ f as bs, sigs.any (SigEntry.beq (f, as, bs)) = true →
      ∃ idx callee, lookupFnIdx fnTable f as bs = some idx ∧ idx < 2 ^ 32 ∧
        fns[idx]? = some callee ∧ callee.arity.toNat = as.length ∧
        callee.retCount.toNat = bs.length) :
    (base : Nat) → (ctx : Ctx) → (Γ : List Ty) → (Δ : List (List Ty)) →
    (tf : TFlat rs) →
    ctx.fnTable = fnTable →
    Γ.length = ctx.depth →
    caller.entry.toNat ≤ base →
    base + QbeToRB64.size ctx.toDepth tf ≤ caller.entry.toNat + caller.codeLen.toNat →
    (∀ info ∈ ctx.lbls, caller.entry.toNat ≤ info.pc ∧
      info.pc < caller.entry.toNat + caller.codeLen.toNat) →
    tflatFiSupported sigs tf = true →
    tf.wfCheck Γ Δ = true →
    QbeToRB64.reqSlotsTFlat ctx.toDepth tf ≤ caller.numSlots.toNat →
    AllWf fns caller (QbeToRB64.emit base ctx tf)
  | base, ctx, Γ, Δ, .let_ (ts := ts) op k, hft, hlenG, hlo, hhi, hlbls, hsup, hwfc, hreq => by
    simp only [tflatFiSupported, TFlat.wfCheck, Bool.and_eq_true] at hsup hwfc
    dsimp only [QbeToRB64.reqSlotsTFlat, QbeToRB64.size] at hreq hhi
    have hop := emitOp_wf fns caller h65 ctx.depth op hsup.1
      (hlenG ▸ argsInScope_of_checkArgs hwfc.1) (Nat.le_trans (Nat.le_max_left _ _) hreq)
    have hlenOp := rb64_emitOp_length ctx.depth op
    have hih := emit_wf sigs fnTable fns caller hrc h65 h32 htbl
      (base + (QbeToRB64.emitOp ctx.depth op).length)
      (ctx.pushDepth ts.length) (pushTypes ts Γ) Δ k hft
      (by rw [pushTypes_len, hlenG]; rfl) (by omega)
      (by rw [ctx_pushDepth_toDepth, hlenOp]; omega) hlbls hsup.2 hwfc.2
      (by rw [ctx_pushDepth_toDepth]; exact Nat.le_trans (Nat.le_max_right _ _) hreq)
    exact allWf_append hop hih
  | base, ctx, Γ, Δ, .load t a k, hft, hlenG, hlo, hhi, hlbls, hsup, hwfc, hreq => by
    simp only [tflatFiSupported, TFlat.wfCheck, Bool.and_eq_true] at hsup hwfc
    dsimp only [QbeToRB64.reqSlotsTFlat, QbeToRB64.size] at hreq hhi
    have hld := emitLoad_wf fns caller h65 ctx.depth t a
      (hlenG ▸ argInScope_of_checkArg hwfc.1) (Nat.le_trans (Nat.le_max_left _ _) hreq)
    have hlenLd := rb64_emitLoad_length ctx.depth t a
    have hih := emit_wf sigs fnTable fns caller hrc h65 h32 htbl
      (base + (QbeToRB64.emitLoad ctx.depth t a).length)
      (ctx.pushDepth 1) (t :: Γ) Δ k hft
      (by simp [hlenG, Ctx.pushDepth]) (by omega)
      (by rw [ctx_pushDepth_toDepth, hlenLd]; omega) hlbls hsup.2 hwfc.2
      (by rw [ctx_pushDepth_toDepth]; exact Nat.le_trans (Nat.le_max_right _ _) hreq)
    exact allWf_append hld hih
  | base, ctx, Γ, Δ, .store v a k, hft, hlenG, hlo, hhi, hlbls, hsup, hwfc, hreq => by
    simp only [tflatFiSupported, TFlat.wfCheck, Bool.and_eq_true] at hsup hwfc
    dsimp only [QbeToRB64.reqSlotsTFlat, QbeToRB64.size] at hreq hhi
    have hst := emitStore_wf fns caller h65 ctx.depth v a
      (hlenG ▸ argInScope_of_checkArg hwfc.1.1) (hlenG ▸ argInScope_of_checkArg hwfc.1.2)
      (Nat.le_trans (Nat.le_max_left _ _) hreq)
    have hlenSt := rb64_emitStore_length ctx.depth v a
    have hih := emit_wf sigs fnTable fns caller hrc h65 h32 htbl
      (base + (QbeToRB64.emitStore ctx.depth v a).length)
      ctx Γ Δ k hft hlenG (by omega) (by rw [hlenSt]; omega) hlbls hsup.2 hwfc.2
      (Nat.le_trans (Nat.le_max_right _ _) hreq)
    exact allWf_append hst hih
  | base, ctx, Γ, Δ, .call f (as := as) bs args k _,
      hft, hlenG, hlo, hhi, hlbls, hsup, hwfc, hreq => by
    simp only [tflatFiSupported, TFlat.wfCheck, Bool.and_eq_true] at hsup hwfc
    dsimp only [QbeToRB64.reqSlotsTFlat, QbeToRB64.size] at hreq hhi
    have hreqC : ctx.depth + max as.length bs.length ≤ caller.numSlots.toNat :=
      Nat.le_trans (Nat.le_max_left _ _) hreq
    have hpre := emitArgsTo_wf fns caller h65 ctx.depth ctx.depth args
      (hlenG ▸ argsInScope_of_checkArgs hwfc.1) (by omega) (by omega)
    rcases htbl f as bs hsup.1 with ⟨idx, callee, hidx, hidx32, hgetC, harC, hrcC⟩
    have hlenPre := rb64_emitArgsTo_length ctx.depth ctx.depth args
    have hcallOk : AllWf fns caller [match lookupFnIdx ctx.fnTable f as bs with
        | some i =>
          RB64.Instr.bcall (UInt32.ofNat i) (UInt16.ofNat ctx.depth) (UInt16.ofNat ctx.depth)
        | none => RB64.Instr.trap] := by
      rw [hft, hidx]
      have hu32 : (UInt32.ofNat idx).toNat = idx := by
        rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hidx32]
      have hu16 := u16_toNat_ofNat_lt (by omega : ctx.depth < 65536)
      exact allWf_singleton (by
        dsimp only [RB64.Instr.wf, RB64.CoreOp.wf]
        simp only [hu32, hgetC, hu16, harC, hrcC, Bool.and_eq_true, decide_eq_true_eq]
        omega)
    have hih := emit_wf sigs fnTable fns caller hrc h65 h32 htbl
      (base + (QbeToRB64.emitArgsTo ctx.depth ctx.depth args).length + 1)
      (ctx.pushDepth bs.length) (pushTypes bs Γ) Δ k hft
      (by rw [pushTypes_len, hlenG]; rfl) (by omega)
      (by rw [ctx_pushDepth_toDepth, hlenPre]; omega) hlbls hsup.2 hwfc.2
      (by rw [ctx_pushDepth_toDepth]; exact Nat.le_trans (Nat.le_max_right _ _) hreq)
    exact allWf_append (allWf_append hpre hcallOk) hih
  | base, ctx, Γ, Δ, .callTable tbl (as := as) bs idx args k,
      hft, hlenG, hlo, hhi, hlbls, hsup, hwfc, hreq => by
    simp only [tflatFiSupported, TFlat.wfCheck, Bool.and_eq_true] at hsup hwfc
    dsimp only [QbeToRB64.reqSlotsTFlat, QbeToRB64.size] at hreq hhi
    have hreqC : ctx.depth + max (as.length + argImmCost idx) bs.length ≤ caller.numSlots.toNat :=
      Nat.le_trans (Nat.le_max_left _ _) hreq
    have hpreArgs := emitArgsTo_wf fns caller h65 ctx.depth ctx.depth args
      (hlenG ▸ argsInScope_of_checkArgs hwfc.1.2) (by omega) (by omega)
    have hmat := materializeArg_wf_exact (fns := fns) h65 ctx.depth (ctx.depth + as.length) idx
      (hlenG ▸ argInScope_of_checkArg hwfc.1.1) (by omega) (by omega)
    have hlenArgs := rb64_emitArgsTo_length ctx.depth ctx.depth args
    have hlenIdx := rb64_materializeArg_length ctx.depth (ctx.depth + as.length) idx
    let idxSlot := (QbeToRB64.materializeArg ctx.depth (ctx.depth + as.length) idx).2.1
    have hcallOk : AllWf fns caller [match lookupCallTableIdx ctx.ctTable tbl as bs with
        | some tblIdx =>
          RB64.Instr.bcallt (UInt32.ofNat tblIdx) idxSlot
            (UInt16.ofNat ctx.depth) (UInt16.ofNat ctx.depth)
            (UInt16.ofNat as.length) (UInt16.ofNat bs.length)
        | none => RB64.Instr.trap] := by
      cases lookupCallTableIdx ctx.ctTable tbl as bs with
      | none => exact allWf_singleton rfl
      | some tblIdx =>
        have hdU := u16_toNat_ofNat_lt (by omega : ctx.depth < 65536)
        have haU := u16_toNat_ofNat_lt (by omega : as.length < 65536)
        have hbU := u16_toNat_ofNat_lt (by omega : bs.length < 65536)
        exact allWf_singleton (by
          dsimp only [RB64.Instr.wf, RB64.CoreOp.wf]
          simp only [hdU, haU, hbU, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨hmat.2.1, by omega⟩, by omega⟩)
    have hih := emit_wf sigs fnTable fns caller hrc h65 h32 htbl
      (base + (QbeToRB64.emitArgsTo ctx.depth ctx.depth args).length +
        (QbeToRB64.materializeArg ctx.depth (ctx.depth + as.length) idx).1.length + 1)
      (ctx.pushDepth bs.length) (pushTypes bs Γ) Δ k hft
      (by rw [pushTypes_len, hlenG]; rfl) (by omega)
      (by rw [ctx_pushDepth_toDepth, hlenArgs, hlenIdx]; omega) hlbls hsup.2 hwfc.2
      (by rw [ctx_pushDepth_toDepth]; exact Nat.le_trans (Nat.le_max_right _ _) hreq)
    exact allWf_append (allWf_append (allWf_append hpreArgs hmat.1) hcallOk) hih
  | base, ctx, Γ, Δ, .jnz (.imm true) t _, hft, hlenG, hlo, hhi, hlbls, hsup, hwfc, hreq => by
    simp only [tflatFiSupported, TFlat.wfCheck, Bool.and_eq_true] at hsup hwfc
    exact emit_wf sigs fnTable fns caller hrc h65 h32 htbl base ctx Γ Δ t
      hft hlenG hlo hhi hlbls hsup.1 hwfc.1.2 hreq
  | base, ctx, Γ, Δ, .jnz (.imm false) _ e, hft, hlenG, hlo, hhi, hlbls, hsup, hwfc, hreq => by
    simp only [tflatFiSupported, TFlat.wfCheck, Bool.and_eq_true] at hsup hwfc
    exact emit_wf sigs fnTable fns caller hrc h65 h32 htbl base ctx Γ Δ e
      hft hlenG hlo hhi hlbls hsup.2 hwfc.2 hreq
  | base, ctx, Γ, Δ, .jnz (.var i) t e, hft, hlenG, hlo, hhi, hlbls, hsup, hwfc, hreq => by
    simp only [tflatFiSupported, TFlat.wfCheck, Bool.and_eq_true] at hsup hwfc
    dsimp only [QbeToRB64.reqSlotsTFlat, QbeToRB64.size] at hreq hhi
    have hdep : ctx.depth ≤ caller.numSlots.toNat := Nat.le_trans (Nat.le_max_left _ _) hreq
    have hreqE : QbeToRB64.reqSlotsTFlat ctx.toDepth e ≤ caller.numSlots.toNat :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hreq)
    have hreqT : QbeToRB64.reqSlotsTFlat ctx.toDepth t ≤ caller.numSlots.toNat :=
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hreq)
    have hposT := rb64_size_pos ctx.toDepth t
    have hi : i < ctx.depth := hlenG ▸ argInScope_of_checkArg hwfc.1.1
    have hsl := slotOf_lt_ns hi hdep h65
    let szE := QbeToRB64.size ctx.toDepth e
    have htgt := rb64_tgtInRange_of_bounds (caller := caller) (pc := base + 1 + szE)
      (by omega) (by omega) h32
    have hbrWf : (RB64.Instr.bnez (slotOf ctx.depth i) (UInt32.ofNat (base + 1 + szE))).wf
        fns caller = true := by
      dsimp only [RB64.Instr.wf, RB64.CoreOp.wf]
      simp only [htgt, Bool.and_true, decide_eq_true_eq]
      exact hsl
    have hE := emit_wf sigs fnTable fns caller hrc h65 h32 htbl
      (base + 1) ctx Γ Δ e hft hlenG (by omega) (by omega) hlbls hsup.2 hwfc.2 hreqE
    have hT := emit_wf sigs fnTable fns caller hrc h65 h32 htbl
      (base + 1 + szE) ctx Γ Δ t hft hlenG (by omega) (by omega) hlbls hsup.1 hwfc.1.2 hreqT
    exact allWf_append (allWf_append (allWf_singleton hbrWf) hE) hT
  | _, ctx, Γ, _, .jump j args, _, hlenG, _, _, hlbls, _, hwfc, hreq => by
    simp only [TFlat.wfCheck, Bool.and_eq_true] at hwfc
    dsimp only [QbeToRB64.reqSlotsTFlat, Ctx.toDepth] at hreq
    rw [listNatGet?_map_savedDepth] at hreq
    dsimp only [QbeToRB64.emit]
    cases hget : listLblGet? ctx.lbls j with
    | none => exact allWf_singleton rfl
    | some info =>
      rw [hget] at hreq; dsimp only [Option.map] at hreq
      rw [listLblGet?_eq_getElem?] at hget
      have hbd := hlbls info (List.mem_of_getElem? hget)
      exact emitJumpMoves_wf fns caller h65 ctx.depth info.savedDepth info.pc args
        (hlenG ▸ argsInScope_of_checkArgs hwfc.2) hreq
        (rb64_tgtInRange_of_bounds hbd.1 hbd.2 h32)
  | _, ctx, Γ, _, .ret vs, _, hlenG, _, _, _, _, hwfc, hreq => by
    dsimp only [TFlat.wfCheck] at hwfc
    dsimp only [QbeToRB64.reqSlotsTFlat] at hreq
    exact emitRet_wf fns caller h65 ctx.depth hrc vs (hlenG ▸ argsInScope_of_checkArgs hwfc) hreq
  | _, _, _, _, .roAddr _ _, _, _, _, _, _, _, _, _
  | _, _, _, _, .fnAddr _ _, _, _, _, _, _, _, _, _
  | _, _, _, _, .callInd _ _ _ _, _, _, _, _, _, _, _, _
  | _, _, _, _, .stackalloc _ _ _ _ _, _, _, _, _, _, _, _, _
  | _, _, _, _, .exit _ _, _, _, _, _, _, _, _, _
  | _, _, _, _, .hlt, _, _, _, _, _, _, _, _ => allWf_singleton rfl
  | base, ctx, Γ, Δ, .group (sig := sig) bodies k,
      hft, hlenG, hlo, hhi, hlbls, hsup, hwfc, hreq => by
    simp only [tflatFiSupported, TFlat.wfCheck, Bool.and_eq_true] at hsup hwfc
    dsimp only [QbeToRB64.reqSlotsTFlat, QbeToRB64.size] at hreq hhi
    let dctx' : DepthCtx :=
      { depth := ctx.depth, lbls := pushGroupDepths ctx.depth sig (ctx.lbls.map (·.savedDepth)) }
    let ctx' := rb64GroupInnerCtx base ctx bodies k
    have hto : ctx'.toDepth = dctx' := rb64GroupInnerCtx_toDepth base ctx bodies k
    let kSize := QbeToRB64.size ctx'.toDepth k
    have hhi' : base + (kSize + QbeToRB64.sizeBlocks dctx' bodies) ≤
        caller.entry.toNat + caller.codeLen.toNat := by
      dsimp only [kSize]; rw [hto]; exact hhi
    have hlbls' : ∀ info ∈ ctx'.lbls,
        caller.entry.toNat ≤ info.pc ∧ info.pc < caller.entry.toNat + caller.codeLen.toNat := by
      have hkEq : QbeToRB64.size dctx' k = kSize := by dsimp only [kSize]; rw [hto]
      intro info hmem
      dsimp only [ctx', rb64GroupInnerCtx] at hmem
      exact collectGroupLbls_mem_bounds dctx' ctx.depth caller.entry.toNat
        (caller.entry.toNat + caller.codeLen.toNat) bodies (base + QbeToRB64.size dctx' k)
        ctx.lbls (by omega) (by rw [hkEq]; omega) hlbls info hmem
    have hK := emit_wf sigs fnTable fns caller hrc h65 h32 htbl
      base ctx' Γ (pushTypes sig Δ)
      k hft hlenG hlo (by omega) hlbls' hsup.2 hwfc.2
      (by rw [hto]; exact Nat.le_trans (Nat.le_max_left _ _) hreq)
    have hB := emitBlocks_wf sigs fnTable fns caller hrc h65 h32 htbl
      (base + kSize) ctx' Γ (pushTypes sig Δ) bodies hft hlenG (by omega)
      (by rw [hto]; omega) hlbls' hsup.1 hwfc.1
      (by rw [hto]; exact Nat.le_trans (Nat.le_max_right _ _) hreq)
    have hEmitEq : QbeToRB64.emit base ctx (.group bodies k) =
        QbeToRB64.emit base ctx' k ++ QbeToRB64.emitBlocks (base + kSize) ctx' bodies := by
      dsimp only [QbeToRB64.emit, kSize]; rw [hto]; rfl
    rw [hEmitEq]
    exact allWf_append hK hB

private theorem emitBlocks_wf (sigs : List SigEntry) (fnTable : List FnEntry)
    (fns : Array RB64.FnInfo) (caller : RB64.FnInfo) {rs : List Ty}
    (hrc : caller.retCount.toNat = rs.length)
    (h65 : caller.numSlots.toNat < 65536)
    (h32 : caller.entry.toNat + caller.codeLen.toNat < 2 ^ 32)
    (htbl : ∀ f as bs, sigs.any (SigEntry.beq (f, as, bs)) = true →
      ∃ idx callee, lookupFnIdx fnTable f as bs = some idx ∧ idx < 2 ^ 32 ∧
        fns[idx]? = some callee ∧ callee.arity.toNat = as.length ∧
        callee.retCount.toNat = bs.length) :
    {sig : List (List Ty)} → (base : Nat) → (ctx : Ctx) →
    (Γ : List Ty) → (Δ : List (List Ty)) → (bodies : TBlocks rs sig) →
    ctx.fnTable = fnTable →
    Γ.length = ctx.depth →
    caller.entry.toNat ≤ base →
    base + QbeToRB64.sizeBlocks ctx.toDepth bodies ≤ caller.entry.toNat + caller.codeLen.toNat →
    (∀ info ∈ ctx.lbls, caller.entry.toNat ≤ info.pc ∧
      info.pc < caller.entry.toNat + caller.codeLen.toNat) →
    tblocksFiSupported sigs bodies = true →
    bodies.wfCheck Γ Δ = true →
    QbeToRB64.reqSlotsTBlocks ctx.toDepth bodies ≤ caller.numSlots.toNat →
    AllWf fns caller (QbeToRB64.emitBlocks base ctx bodies)
  | _, _, _, _, _, .nil, _, _, _, _, _, _, _, _ => allWf_nil
  | _, base, ctx, Γ, Δ, .cons (ts := ts) b bs, hft, hlenG, hlo, hhi, hlbls, hsup, hwfc, hreq => by
    simp only [tblocksFiSupported, TBlocks.wfCheck, Bool.and_eq_true] at hsup hwfc
    dsimp only [QbeToRB64.reqSlotsTBlocks, QbeToRB64.sizeBlocks] at hreq hhi
    let szB := QbeToRB64.size (ctx.toDepth.pushDepth ts.length) b
    have hB := emit_wf sigs fnTable fns caller hrc h65 h32 htbl base
      (ctx.pushDepth ts.length) (pushTypes ts Γ) Δ b hft
      (by rw [pushTypes_len, hlenG]; rfl) hlo
      (by rw [ctx_pushDepth_toDepth]; omega) hlbls hsup.1 hwfc.1
      (by rw [ctx_pushDepth_toDepth]; exact Nat.le_trans (Nat.le_max_left _ _) hreq)
    have hlenB : (QbeToRB64.emit base (ctx.pushDepth ts.length) b).length = szB := by
      rw [rb64_emit_length, ctx_pushDepth_toDepth]
    have hBs := emitBlocks_wf sigs fnTable fns caller hrc h65 h32 htbl
      (base + szB) ctx Γ Δ bs hft hlenG (by omega) (by omega) hlbls hsup.2 hwfc.2
      (Nat.le_trans (Nat.le_max_right _ _) hreq)
    dsimp only [QbeToRB64.emitBlocks]; rw [hlenB]
    exact allWf_append hB hBs
end

/-! ## 2. Function Code-Range Closure (`emit_last_isTerminator`) -/

private theorem list_getLast?_append_right {α : Type} (xs ys : List α) (hne : ys ≠ []) :
    (xs ++ ys).getLast? = ys.getLast? := by
  have hpos : 0 < ys.length := List.length_pos_iff.mpr hne
  rw [List.getLast?_eq_getElem?, List.getLast?_eq_getElem?, List.length_append,
    show xs.length + ys.length - 1 = xs.length + (ys.length - 1) by omega,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

private theorem rb64_emitJumpMoves_last_isTerminator (depth dstBase tgtPc : Nat) :
    {ts : List Ty} → (args : Tup (Arg K) ts) →
    QbeToRB64.emitJumpMoves depth dstBase tgtPc args ≠ [] ∧
      ∃ ins, (QbeToRB64.emitJumpMoves depth dstBase tgtPc args).getLast? = some ins ∧
        ins.isTerminator = true := by
  intro ts args
  dsimp only [QbeToRB64.emitJumpMoves]
  split <;> (
    refine ⟨by simp, RB64.Instr.jmp (UInt32.ofNat tgtPc), ?_, rfl⟩
    rw [list_getLast?_append_right _ [RB64.Instr.jmp (UInt32.ofNat tgtPc)] (by simp)]; simp)

private theorem rb64_emitRet_last_isTerminator (depth : Nat) :
    {rs : List Ty} → (vs : Tup (Arg K) rs) →
    QbeToRB64.emitRet depth vs ≠ [] ∧
      ∃ ins, (QbeToRB64.emitRet depth vs).getLast? = some ins ∧ ins.isTerminator = true
  | [], () => ⟨by simp [QbeToRB64.emitRet], RB64.Instr.bret 0, by simp [QbeToRB64.emitRet], rfl⟩
  | [_], (.var i, ()) =>
    ⟨by simp [QbeToRB64.emitRet], RB64.Instr.bret (slotOf depth i),
      by simp [QbeToRB64.emitRet], rfl⟩
  | [_], (.imm _, ()) => by
    refine ⟨by simp [QbeToRB64.emitRet], RB64.Instr.bret (UInt16.ofNat depth), ?_, rfl⟩
    dsimp only [QbeToRB64.emitRet]
    rw [list_getLast?_append_right _ [RB64.Instr.bret (UInt16.ofNat depth)] (by simp)]; simp
  | _ :: _ :: _, _ => by
    refine ⟨by simp [QbeToRB64.emitRet], RB64.Instr.bret (UInt16.ofNat depth), ?_, rfl⟩
    dsimp only [QbeToRB64.emitRet]
    rw [list_getLast?_append_right _ [RB64.Instr.bret (UInt16.ofNat depth)] (by simp)]; simp

mutual
private theorem rb64_emit_last_isTerminator (base : Nat) (ctx : Ctx) :
    {rs : List Ty} → (tf : TFlat rs) →
    QbeToRB64.emit base ctx tf ≠ [] ∧
      ∃ ins, (QbeToRB64.emit base ctx tf).getLast? = some ins ∧ ins.isTerminator = true
  | _, .let_ (ts := ts) op k => by
    have hk := rb64_emit_last_isTerminator
      (base + (QbeToRB64.emitOp ctx.depth op).length) (ctx.pushDepth ts.length) k
    refine ⟨by simp [QbeToRB64.emit, hk.1], ?_⟩
    dsimp only [QbeToRB64.emit]; rw [list_getLast?_append_right _ _ hk.1]; exact hk.2
  | _, .load t a k => by
    have hk := rb64_emit_last_isTerminator
      (base + (QbeToRB64.emitLoad ctx.depth t a).length) (ctx.pushDepth 1) k
    refine ⟨by simp [QbeToRB64.emit, hk.1], ?_⟩
    dsimp only [QbeToRB64.emit]; rw [list_getLast?_append_right _ _ hk.1]; exact hk.2
  | _, .store v a k => by
    have hk := rb64_emit_last_isTerminator
      (base + (QbeToRB64.emitStore ctx.depth v a).length) ctx k
    refine ⟨by simp [QbeToRB64.emit, hk.1], ?_⟩
    dsimp only [QbeToRB64.emit]; rw [list_getLast?_append_right _ _ hk.1]; exact hk.2
  | _, .call _ bs args k _ => by
    let pre := QbeToRB64.emitArgsTo ctx.depth ctx.depth args
    have hk := rb64_emit_last_isTerminator
      (base + pre.length + 1) (ctx.pushDepth bs.length) k
    refine ⟨by simp [QbeToRB64.emit], ?_⟩
    dsimp only [QbeToRB64.emit]; rw [list_getLast?_append_right _ _ hk.1]; exact hk.2
  | _, .callTable _ (as := as) bs idx args k => by
    let preArgs := QbeToRB64.emitArgsTo ctx.depth ctx.depth args
    let preIdx := (QbeToRB64.materializeArg ctx.depth (ctx.depth + as.length) idx).1
    have hk := rb64_emit_last_isTerminator
      (base + preArgs.length + preIdx.length + 1) (ctx.pushDepth bs.length) k
    refine ⟨by simp [QbeToRB64.emit], ?_⟩
    dsimp only [QbeToRB64.emit]; rw [list_getLast?_append_right _ _ hk.1]; exact hk.2
  | _, .roAddr _ _ | _, .fnAddr _ _ | _, .callInd _ _ _ _ | _, .stackalloc _ _ _ _ _ =>
    ⟨by simp [QbeToRB64.emit], .trap, by simp [QbeToRB64.emit], rfl⟩
  | _, .jnz (.imm true) t _ => rb64_emit_last_isTerminator base ctx t
  | _, .jnz (.imm false) _ e => rb64_emit_last_isTerminator base ctx e
  | _, .jnz (.var _) t e => by
    have ht := rb64_emit_last_isTerminator (base + 1 + QbeToRB64.size ctx.toDepth e) ctx t
    refine ⟨by simp [QbeToRB64.emit], ?_⟩
    dsimp only [QbeToRB64.emit]; rw [list_getLast?_append_right _ _ ht.1]; exact ht.2
  | _, .jump j args => by
    dsimp only [QbeToRB64.emit]
    cases listLblGet? ctx.lbls j with
    | none => exact ⟨by simp, .trap, by simp, rfl⟩
    | some info => exact rb64_emitJumpMoves_last_isTerminator ctx.depth info.savedDepth info.pc args
  | _, .ret vs => rb64_emitRet_last_isTerminator ctx.depth vs
  | _, .exit _ _ => ⟨by simp [QbeToRB64.emit], .trap, by simp [QbeToRB64.emit], rfl⟩
  | _, .hlt => ⟨by simp [QbeToRB64.emit], .trap, by simp [QbeToRB64.emit], rfl⟩
  | rs, .group (sig := sig) bodies k => by
    match sig, bodies with
    | [], .nil =>
      have hk := rb64_emit_last_isTerminator base
        (rb64GroupInnerCtx base ctx (TBlocks.nil (rs := rs)) k) k
      dsimp only [QbeToRB64.emit, QbeToRB64.emitBlocks]
      rw [List.append_nil]; exact hk
    | ts :: sig', .cons b bs =>
      let ctx' := rb64GroupInnerCtx base ctx (.cons (ts := ts) b bs) k
      let kSize := QbeToRB64.size ctx'.toDepth k
      have hb := rb64_emitBlocks_last_isTerminator (base + kSize) ctx'
        (.cons (ts := ts) b bs) (by simp)
      have hEmitEq : QbeToRB64.emit base ctx (.group (.cons (ts := ts) b bs) k) =
          QbeToRB64.emit base ctx' k ++
            QbeToRB64.emitBlocks (base + kSize) ctx' (.cons (ts := ts) b bs) := by
        dsimp only [QbeToRB64.emit, kSize]
        rw [rb64GroupInnerCtx_toDepth]
        rfl
      rw [hEmitEq]
      refine ⟨fun h => absurd (List.append_eq_nil_iff.mp h).2 hb.1, ?_⟩
      rw [list_getLast?_append_right _ _ hb.1]; exact hb.2

private theorem rb64_emitBlocks_last_isTerminator (base : Nat) (ctx : Ctx) :
    {rs : List Ty} → {sig : List (List Ty)} → (bodies : TBlocks rs sig) → sig ≠ [] →
    QbeToRB64.emitBlocks base ctx bodies ≠ [] ∧
      ∃ ins, (QbeToRB64.emitBlocks base ctx bodies).getLast? = some ins ∧
        ins.isTerminator = true
  | _, _, .nil, hne => absurd rfl hne
  | _, _, .cons (ts := ts) (sig := sig') b bs, _ => by
    let codeB := QbeToRB64.emit base (ctx.pushDepth ts.length) b
    have hb := rb64_emit_last_isTerminator base (ctx.pushDepth ts.length) b
    match sig', bs with
    | [], .nil => simpa [QbeToRB64.emitBlocks] using hb
    | ts2 :: sig2, .cons b2 bs2 =>
      have hrest := rb64_emitBlocks_last_isTerminator (base + codeB.length) ctx
        (.cons (ts := ts2) (sig := sig2) b2 bs2) (by simp)
      refine ⟨fun h => ?_, ?_⟩
      · dsimp only [QbeToRB64.emitBlocks] at h
        exact hb.1 (List.append_eq_nil_iff.mp h).1
      · rw [QbeToRB64.emitBlocks, list_getLast?_append_right _ _ hrest.1]; exact hrest.2
end

/-! ## 3. Loop Specification, `reqSlots_lt_of_compile`, and `compileModule_wf` -/

/-- Per-function compilation record produced by `QbeToRB64.compileModule`. -/
structure RB64CompiledTFlatFnSpec (R : RB64.Prog) (fnTable : List FnEntry)
    (ctTable : List CallTableKey) (idx : Nat) (fn : TFlatFn) (info : RB64.FnInfo) : Prop where
  getInfo : R.fns[idx]? = some info
  getName : R.fnNames[idx]? = some fn.name
  codeLenPos : 0 < info.codeLen.toNat
  codeBounds : info.entry.toNat + info.codeLen.toNat ≤ R.code.size
  codeLt32 : info.entry.toNat + info.codeLen.toNat < 2 ^ 32
  arityEq : info.arity.toNat = fn.as.length
  retCountEq : info.retCount.toNat = fn.rs.length
  numSlotsEq : info.numSlots.toNat = QbeToRB64.fnReqSlots fn
  arityLeSlots : info.arity.toNat ≤ info.numSlots.toNat
  reqSlotsLeSlots : QbeToRB64.reqSlotsTFlat { depth := fn.as.length, lbls := [] } fn.body ≤
    info.numSlots.toNat
  slotsLt65536 : info.numSlots.toNat < 65536
  codeAt : RB64CodeAt R info.entry.toNat
    { depth := fn.as.length, lbls := [], fnTable := fnTable, ctTable := ctTable } fn.body
  codeLenEq : info.codeLen.toNat =
    (QbeToRB64.emit info.entry.toNat
      { depth := fn.as.length, lbls := [], fnTable := fnTable, ctTable := ctTable } fn.body).length

private theorem bool_eq_true_of_not_eq_false {b : Bool} (h : ¬(!b) = true) : b = true := by
  cases b <;> simp_all

private theorem getElem?_array_push_lt {α : Type} (arr : Array α) (x : α) {i : Nat}
    (hi : i < arr.size) : (arr.push x)[i]? = arr[i]? := by
  have hne : i ≠ arr.size := by omega
  simp [Array.getElem?_push, hne]

private theorem compileTFlatFnsLoop_spec (fnTable : List FnEntry) (ctTable : List CallTableKey)
    (callTables : Array (Array UInt32)) :
    ∀ (rest : List TFlatFn) (codeAcc : Array RB64.Instr) (infoAcc : Array RB64.FnInfo)
      (nameAcc : Array String) {R : RB64.Prog},
    infoAcc.size = nameAcc.size →
    (∀ fn ∈ rest, fn.as.length < 65536 ∧ fn.rs.length < 65536) →
    QbeToRB64.compileTFlatFnsLoop fnTable ctTable callTables rest codeAcc infoAcc nameAcc = .ok R →
    R.code.size < 2 ^ 32 ∧
    R.fns.size < 2 ^ 32 ∧
    R.callTables = callTables ∧
    R.callTables.size < 2 ^ 32 ∧
    R.fns.size = infoAcc.size + rest.length ∧
    R.fnNames.size = nameAcc.size + rest.length ∧
    codeAcc.size ≤ R.code.size ∧
    (∀ i, i < codeAcc.size → R.code[i]? = codeAcc[i]?) ∧
    (∀ i, i < infoAcc.size → R.fns[i]? = infoAcc[i]? ∧ R.fnNames[i]? = nameAcc[i]?) ∧
    (∀ j fn, j < rest.length → rest[j]? = some fn →
      ∃ info, RB64CompiledTFlatFnSpec R fnTable ctTable (infoAcc.size + j) fn info)
  | [], codeAcc, infoAcc, nameAcc, R, _, _, hloop => by
    dsimp only [QbeToRB64.compileTFlatFnsLoop] at hloop
    split at hloop; · cases hloop
    rename_i h32
    obtain rfl := Except.ok.inj hloop
    have h32' := bool_eq_true_of_not_eq_false h32
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h32'
    exact ⟨h32'.1.1, h32'.1.2, rfl, h32'.2, by simp, by simp, Nat.le_refl _, fun _ _ => rfl,
      fun _ _ => ⟨rfl, rfl⟩, fun j _ hj _ => by simp at hj⟩
  | fn :: rest, codeAcc, infoAcc, nameAcc, R, hsz, hlen65, hloop => by
    dsimp only [QbeToRB64.compileTFlatFnsLoop] at hloop
    have hfn65 := hlen65 fn List.mem_cons_self
    cases hstep : QbeToRB64.compileTFlatStep fnTable codeAcc.size fn ctTable with
    | error e => rw [hstep] at hloop; cases hloop
    | ok res =>
      rw [hstep] at hloop
      rcases res with ⟨codeArr, info, nm⟩
      dsimp only at hloop
      dsimp only [QbeToRB64.compileTFlatStep] at hstep
      split at hstep; · cases hstep
      rename_i hns
      split at hstep; · cases hstep
      rename_i hce
      cases hstep
      let numSlots := QbeToRB64.fnReqSlots fn
      let ctx0 : Ctx :=
        { depth := fn.as.length, lbls := [], fnTable := fnTable, ctTable := ctTable }
      let fnCode := QbeToRB64.emit codeAcc.size ctx0 fn.body
      have hns' : numSlots < 65536 := of_decide_eq_true (bool_eq_true_of_not_eq_false hns)
      have hce' : codeAcc.size + fnCode.length < 2 ^ 32 :=
        of_decide_eq_true (bool_eq_true_of_not_eq_false hce)
      let info0 : RB64.FnInfo := {
        entry := UInt32.ofNat codeAcc.size
        codeLen := UInt32.ofNat fnCode.length
        arity := UInt16.ofNat fn.as.length
        retCount := UInt16.ofNat fn.rs.length
        numSlots := UInt16.ofNat numSlots
      }
      change QbeToRB64.compileTFlatFnsLoop fnTable ctTable callTables rest
        (codeAcc ++ fnCode.toArray) (infoAcc.push info0) (nameAcc.push fn.name) = .ok R at hloop
      have hinfoEntry : info0.entry.toNat = codeAcc.size := by
        dsimp only [info0]; rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hinfoLen : info0.codeLen.toNat = fnCode.length := by
        dsimp only [info0]; rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hinfoArity : info0.arity.toNat = fn.as.length := by
        dsimp only [info0]; rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt hfn65.1]
      have hinfoRet : info0.retCount.toNat = fn.rs.length := by
        dsimp only [info0]; rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt hfn65.2]
      have hinfoSlots : info0.numSlots.toNat = numSlots := by
        dsimp only [info0]; rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt hns']
      have hlenPos : 0 < fnCode.length := by
        change 0 < (QbeToRB64.emit codeAcc.size ctx0 fn.body).length
        rw [rb64_emit_length]; exact rb64_size_pos _ _
      have hih := compileTFlatFnsLoop_spec fnTable ctTable callTables rest
        (codeAcc ++ fnCode.toArray) (infoAcc.push info0) (nameAcc.push fn.name) (by simp [hsz])
        (fun f hf => hlen65 f (List.mem_cons_of_mem fn hf)) hloop
      rcases hih with ⟨hc32, hf32, hctEq, hct32, hfLen, hnLen, hcodeLe, hcodeAt, hprev, hrest⟩
      have hszArr : (codeAcc ++ fnCode.toArray).size = codeAcc.size + fnCode.length := by simp
      refine ⟨hc32, hf32, hctEq, hct32,
        by rw [Array.size_push] at hfLen; simp only [List.length_cons]; omega,
        by rw [Array.size_push] at hnLen; simp only [List.length_cons]; omega,
        by omega,
        fun i hi => by rw [hcodeAt i (by omega), Array.getElem?_append_left hi],
        fun i hi => by
          have hi' : i < (infoAcc.push info0).size := by rw [Array.size_push]; omega
          rcases hprev i hi' with ⟨h1, h2⟩
          rw [getElem?_array_push_lt _ _ hi] at h1
          rw [getElem?_array_push_lt _ _ (hsz ▸ hi)] at h2
          exact ⟨h1, h2⟩,
        fun j fn' hj hget => ?_⟩
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget
        have hidxInfo : infoAcc.size < (infoAcc.push info0).size := by simp
        have hpInfo : R.fns[infoAcc.size]? = some info0 := by
          rw [(hprev infoAcc.size hidxInfo).1, Array.getElem?_push_size]
        have hpName : R.fnNames[infoAcc.size]? = some fn.name := by
          have hpn := (hprev infoAcc.size hidxInfo).2
          rw [hsz] at hpn; rw [hsz, hpn, Array.getElem?_push_size]
        have hslice : RB64.CodeSliceAt R.code codeAcc.size fnCode := fun k hk => by
          rw [hcodeAt _ (by omega), Array.getElem?_append_right (Nat.le_add_right _ _)]
          simp [Nat.add_sub_cancel_left]
        refine ⟨info0, hpInfo, hpName, by omega, by omega, by omega, hinfoArity, hinfoRet,
          hinfoSlots,
          by rw [hinfoArity, hinfoSlots]; exact Nat.le_max_left _ _,
          by rw [hinfoSlots]; exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _),
          by omega, ?_, ?_⟩
        · dsimp only [RB64CodeAt]; rw [hinfoEntry]; exact hslice
        · rw [hinfoEntry]; exact hinfoLen
      | succ j' =>
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj
        simp only [List.getElem?_cons_succ] at hget
        rcases hrest j' fn' hj hget with ⟨info', hs'⟩
        have heq : (infoAcc.push info0).size + j' = infoAcc.size + (j' + 1) := by
          rw [Array.size_push]; omega
        rw [heq] at hs'
        exact ⟨info', hs'⟩

private theorem tflatFiSupported_of_checkTFlatErr (sigs : List SigEntry) (fnName : String) :
    {rs : List Ty} → (tf : TFlat rs) →
    checkTFlatErr sigs fnName tf = .ok () → tflatFiSupported sigs tf = true
  | _, .let_ _ k, h => by
    dsimp only [checkTFlatErr] at h; dsimp only [tflatFiSupported]
    split at h
    · next hok =>
      simp only [hok, Bool.true_and]
      exact tflatFiSupported_of_checkTFlatErr sigs fnName k h
    · cases h
  | _, .load _ _ k, h => by
    dsimp only [checkTFlatErr] at h; dsimp only [tflatFiSupported]
    split at h
    · next hok =>
      simp only [hok, Bool.true_and]
      exact tflatFiSupported_of_checkTFlatErr sigs fnName k h
    · cases h
  | _, .roAddr _ _, h | _, .fnAddr _ _, h | _, .callInd _ _ _ _, h
  | _, .stackalloc _ _ _ _ _, h => by dsimp only [checkTFlatErr] at h; cases h
  | _, .store _ _ k, h => by
    dsimp only [checkTFlatErr] at h; dsimp only [tflatFiSupported]
    split at h
    · next hok =>
      simp only [hok, Bool.true_and]
      exact tflatFiSupported_of_checkTFlatErr sigs fnName k h
    · cases h
  | _, .call _ _ _ k _, h => by
    dsimp only [checkTFlatErr] at h; dsimp only [tflatFiSupported]
    split at h
    · next hok =>
      simp only [hok, Bool.true_and]
      exact tflatFiSupported_of_checkTFlatErr sigs fnName k h
    · cases h
  | _, .callTable tbl (as := as) bs _ _ k, h => by
    dsimp only [checkTFlatErr] at h; dsimp only [tflatFiSupported]
    split at h
    · cases h
    · rename_i hlen
      have hlen' : as.length < 65536 ∧ bs.length < 65536 := by
        simpa [Bool.and_eq_true, decide_eq_true_eq] using bool_eq_true_of_not_eq_false hlen
      cases hfind : tbl.targets.find? (fun f => !sigs.any (SigEntry.beq (f, as, bs))) with
      | some f => rw [hfind] at h; cases h
      | none =>
        rw [hfind] at h
        have hall : tbl.targets.all (fun f => sigs.any (SigEntry.beq (f, as, bs))) = true := by
          rw [List.all_eq_true]
          intro f hf
          have hne := List.find?_eq_none.mp hfind f hf
          simpa using hne
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨hlen'.1, hlen'.2⟩, hall⟩, tflatFiSupported_of_checkTFlatErr sigs fnName k h⟩
  | _, .jnz _ t e, h => by
    dsimp only [checkTFlatErr, bind, Except.bind] at h
    cases ht : checkTFlatErr sigs fnName t with
    | error _ => rw [ht] at h; cases h
    | ok u =>
      cases u; rw [ht] at h; simp only [tflatFiSupported, Bool.and_eq_true]
      exact ⟨tflatFiSupported_of_checkTFlatErr sigs fnName t ht,
        tflatFiSupported_of_checkTFlatErr sigs fnName e h⟩
  | _, .jump _ _, _ | _, .ret _, _ | _, .hlt, _ | _, .exit _ _, _ => rfl
  | _, .group bodies k, h => by
    dsimp only [checkTFlatErr, bind, Except.bind] at h
    cases hb : checkTBlocksErr sigs fnName bodies with
    | error _ => rw [hb] at h; cases h
    | ok u =>
      cases u; rw [hb] at h; simp only [tflatFiSupported, Bool.and_eq_true]
      exact ⟨tblocksFiSupported_of_checkTBlocksErr sigs fnName bodies hb,
        tflatFiSupported_of_checkTFlatErr sigs fnName k h⟩
where
  tblocksFiSupported_of_checkTBlocksErr (sigs : List SigEntry) (fnName : String) :
      {rs : List Ty} → {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
      checkTBlocksErr sigs fnName bodies = .ok () → tblocksFiSupported sigs bodies = true
    | _, _, .nil, _ => rfl
    | _, _, .cons b bs, h => by
      dsimp only [checkTBlocksErr, bind, Except.bind] at h
      cases hb : checkTFlatErr sigs fnName b with
      | error _ => rw [hb] at h; cases h
      | ok u =>
        cases u; rw [hb] at h; simp only [tblocksFiSupported, Bool.and_eq_true]
        exact ⟨tflatFiSupported_of_checkTFlatErr sigs fnName b hb,
          tblocksFiSupported_of_checkTBlocksErr sigs fnName bs h⟩

private theorem reifyCheckFns_ok_iff (sigs : List SigEntry) :
    ∀ (fns : List Fn) (flatFns : List TFlatFn),
      reifyCheckFns sigs fns = .ok flatFns →
      flatFns = fns.map fnToTFlatFn ∧
      ∀ fn ∈ fns, fn.as.all tyFiSupported = true ∧
        fn.rs.all tyFiSupported = true ∧
        fn.as.length < 65536 ∧ fn.rs.length < 65536 ∧
        (reifyFunc fn.body).wfCheck (pushTypes fn.as []) [] = true ∧
        tflatFiSupported sigs (reifyFunc fn.body) = true
  | [], _, h => by
    dsimp only [reifyCheckFns] at h; obtain rfl := Except.ok.inj h
    exact ⟨rfl, fun _ hm => by simp at hm⟩
  | fn :: rest, _, h => by
    dsimp only [reifyCheckFns] at h
    cases h1 : reifyCheckFnErr sigs fn with
    | error _ => rw [h1] at h; cases h
    | ok ff =>
      rw [h1] at h
      cases h2 : reifyCheckFns sigs rest with
      | error _ => rw [h2] at h; cases h
      | ok rest' =>
        rw [h2] at h; obtain rfl := Except.ok.inj h
        have hspec1 : ff = fnToTFlatFn fn ∧ fn.as.all tyFiSupported = true ∧
            fn.rs.all tyFiSupported = true ∧ fn.as.length < 65536 ∧ fn.rs.length < 65536 ∧
            (reifyFunc fn.body).wfCheck (pushTypes fn.as []) [] = true ∧
            tflatFiSupported sigs (reifyFunc fn.body) = true := by
          dsimp only [reifyCheckFnErr] at h1
          cases hs : checkFnSigAndSlots fn.name fn.as fn.rs with
          | error _ => rw [hs] at h1; cases h1
          | ok u =>
            cases u; rw [hs] at h1; dsimp only at h1
            split at h1; · cases h1
            rename_i h3
            cases hchk : checkTFlatErr sigs fn.name (reifyFunc fn.body) with
            | error _ => rw [hchk] at h1; cases h1
            | ok u' =>
              cases u'; rw [hchk] at h1; obtain rfl := Except.ok.inj h1
              dsimp only [checkFnSigAndSlots] at hs
              split at hs; · cases hs
              rename_i hs1
              split at hs; · cases hs
              rename_i hs2
              have hs1' := bool_eq_true_of_not_eq_false hs1
              have hs2' := bool_eq_true_of_not_eq_false hs2
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hs1' hs2'
              exact ⟨rfl, hs1'.1, hs1'.2, hs2'.1, hs2'.2, bool_eq_true_of_not_eq_false h3,
                tflatFiSupported_of_checkTFlatErr sigs fn.name _ hchk⟩
        obtain ⟨hEqRest, hSpecRest⟩ := reifyCheckFns_ok_iff sigs rest rest' h2
        refine ⟨by rw [hspec1.1, hEqRest, List.map_cons], fun g hg => ?_⟩
        simp only [List.mem_cons] at hg
        rcases hg with rfl | hg
        · exact hspec1.2
        · exact hSpecRest g hg

private theorem mapIdx_map_comp {α β γ : Type _} (g : α → β) (f : Nat → β → γ) (xs : List α) :
    (xs.map g).mapIdx f = xs.mapIdx (fun i x => f i (g x)) := by
  apply List.ext_getElem?; intro i
  simp only [List.getElem?_mapIdx, List.getElem?_map]
  cases xs[i]? <;> rfl

private theorem compileModule_meta_aux {M : Module} {R : RB64.Prog}
    (h : QbeToRB64.compileModule M = .ok R) :
    let sigs := M.fns.map Fn.sig
    let fnTable := M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)
    let ctKeys := collectFnsCallTables (M.fns.map fnToTFlatFn)
    M.externs = [] ∧ (R.fnNames.toList).Nodup ∧
    R.fnNames = (M.fns.map (·.name)).toArray ∧
    (∀ fn ∈ M.fns, fn.as.all tyFiSupported = true ∧ fn.rs.all tyFiSupported = true ∧
      fn.as.length < 65536 ∧ fn.rs.length < 65536 ∧
      (reifyFunc fn.body).wfCheck (pushTypes fn.as []) [] = true ∧
      tflatFiSupported sigs (reifyFunc fn.body) = true) ∧
    R.code.size < 2 ^ 32 ∧ R.fns.size < 2 ^ 32 ∧
    R.callTables = resolveCallTables fnTable ctKeys ∧ R.callTables.size < 2 ^ 32 ∧
    R.fns.size = M.fns.length ∧ R.fnNames.size = M.fns.length ∧
    (∀ idx fn, idx < M.fns.length → M.fns[idx]? = some fn →
      ∃ info, RB64CompiledTFlatFnSpec R fnTable ctKeys idx (fnToTFlatFn fn) info) := by
  dsimp only [QbeToRB64.compileModule] at h
  split at h; · cases h
  rename_i hex
  split at h; · cases h
  rename_i hnd
  have hexEmpty : M.externs = [] := by
    have := bool_eq_true_of_not_eq_false hex
    cases h0 : M.externs <;> simp_all [List.isEmpty]
  have hnodup : M.namesNodup :=
    Module.namesNodup_of_checkNamesNodup (bool_eq_true_of_not_eq_false hnd)
  let sigs := M.fns.map Fn.sig
  cases hrf : reifyCheckFns sigs M.fns with
  | error _ => rw [hrf] at h; cases h
  | ok flatFns =>
    rw [hrf] at h; dsimp only at h
    obtain ⟨hFlatEq, hallSpec⟩ := reifyCheckFns_ok_iff sigs M.fns flatFns hrf
    have htblEq :
        flatFns.mapIdx (fun idx fn => (fn.name, idx, fn.as, fn.rs)) =
          M.fns.mapIdx (fun idx fn => (fn.name, idx, fn.as, fn.rs)) := by
      rw [hFlatEq, mapIdx_map_comp]; rfl
    have hctKeysEq : collectFnsCallTables flatFns =
        collectFnsCallTables (M.fns.map fnToTFlatFn) := by
      rw [hFlatEq]
    have hloop := compileTFlatFnsLoop_spec
      (flatFns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs))
      (collectFnsCallTables flatFns)
      (resolveCallTables (flatFns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs))
        (collectFnsCallTables flatFns))
      flatFns #[] #[] #[] rfl
      (fun ff hm => by
        rw [hFlatEq] at hm
        obtain ⟨fn, hfn, rfl⟩ := List.mem_map.mp hm
        exact ⟨(hallSpec fn hfn).2.2.1, (hallSpec fn hfn).2.2.2.1⟩) h
    rcases hloop with ⟨hc32, hf32, hctEq, hct32, hfLen, hnLen, _, _, _, hspec⟩
    have hfLen' : R.fns.size = M.fns.length := by
      rw [hfLen, Array.size_empty, Nat.zero_add, hFlatEq, List.length_map]
    have hnLen' : R.fnNames.size = M.fns.length := by
      rw [hnLen, Array.size_empty, Nat.zero_add, hFlatEq, List.length_map]
    have hspec' : ∀ idx fn, idx < M.fns.length → M.fns[idx]? = some fn →
        ∃ info, RB64CompiledTFlatFnSpec R
          (M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs))
          (collectFnsCallTables (M.fns.map fnToTFlatFn))
          idx (fnToTFlatFn fn) info := by
      intro idx fn hi hget
      have hff : flatFns[idx]? = some (fnToTFlatFn fn) := by
        rw [hFlatEq, List.getElem?_map, hget]; rfl
      have hlt : idx < flatFns.length := by rw [hFlatEq, List.length_map]; exact hi
      rcases hspec idx (fnToTFlatFn fn) hlt hff with ⟨info, hs⟩
      rw [Array.size_empty, Nat.zero_add, htblEq, hctKeysEq] at hs
      exact ⟨info, hs⟩
    have hnamesList : R.fnNames.toList = M.fns.map Fn.name := by
      apply List.ext_getElem?; intro i
      rw [Array.getElem?_toList]
      by_cases hi : i < M.fns.length
      · have hfg := List.getElem?_eq_getElem hi
        rcases hspec' i M.fns[i] hi hfg with ⟨_, hs⟩
        rw [hs.getName, List.getElem?_map, hfg]; rfl
      · rw [Array.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
    have hnamesArr : R.fnNames = (M.fns.map (·.name)).toArray := by
      rw [← hnamesList, Array.toArray_toList]
    have hnodupNames : (R.fnNames.toList).Nodup := by
      rw [hnamesList]
      dsimp only [Module.namesNodup, Module.names] at hnodup
      rw [hexEmpty, List.map_nil, List.append_nil] at hnodup
      exact hnodup
    rw [htblEq, hctKeysEq] at hctEq
    exact ⟨hexEmpty, hnodupNames, hnamesArr, hallSpec, hc32, hf32, hctEq, hct32, hfLen', hnLen',
      hspec'⟩

private theorem namesNodup_of_nodup : ∀ {l : List String}, l.Nodup → namesNodup l = true
  | [], _ => rfl
  | x :: xs, hnd => by
    simp only [List.nodup_cons] at hnd
    simp only [namesNodup, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not]
    exact ⟨hnd.1, namesNodup_of_nodup hnd.2⟩

private theorem wfRange_of_all {code : Array RB64.Instr} {fns : Array RB64.FnInfo}
    {caller : RB64.FnInfo} :
    ∀ (xs : List RB64.Instr) (start : Nat),
      RB64.CodeSliceAt code start xs →
      (∀ ins ∈ xs, ins.wf fns caller = true) →
      RB64.wfRange code fns caller start xs.length = true
  | [], _, _, _ => rfl
  | x :: xs, start, hslice, hall => by
    have hx : code[start]? = some x := RB64.codeSliceAt_head hslice
    have hwfX : x.wf fns caller = true := hall x List.mem_cons_self
    have htail : RB64.CodeSliceAt code (start + 1) xs := (RB64.codeSliceAt_cons.mp hslice).2
    have hrec := wfRange_of_all xs (start + 1) htail
      (fun y hy => hall y (List.mem_cons_of_mem x hy))
    simp only [List.length_cons, RB64.wfRange, hx, hwfX, hrec, Bool.true_and]

private theorem getElem_eq_of_nodup {l : List String} (hnd : l.Nodup) {i j : Nat}
    (hi : i < l.length) (hj : j < l.length) (heq : l[i] = l[j]) : i = j := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons y ys ih =>
    simp only [List.nodup_cons] at hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq ▸ List.getElem_mem _) hnd.1
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq.symm ▸ List.getElem_mem _) hnd.1
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        exact congrArg Nat.succ (ih hnd.2 (by simp at hi; omega) (by simp at hj; omega) heq)

private theorem findIdx?_loop_eq : ∀ {arr : Array String} {x : String} {k idx : Nat},
    arr.toList.Nodup → k ≤ idx → idx < arr.size → arr[idx]? = some x →
    Array.findIdx?.loop (· == x) arr k = some idx := by
  intro arr x k idx hnd hk hlt hget
  have hdiff : ∀ d, idx = k + d → Array.findIdx?.loop (· == x) arr k = some idx := by
    intro d
    induction d generalizing k with
    | zero =>
      intro hd; subst hd; rw [Array.findIdx?.loop]; simp only [hlt, dite_true]
      have hkx : arr[idx] = x := by
        rw [Array.getElem?_eq_getElem hlt] at hget; exact Option.some.inj hget
      simp [hkx]
    | succ d' ih =>
      intro hd; rw [Array.findIdx?.loop]; have hklt : k < arr.size := by omega
      simp only [hklt, dite_true]
      have hne : arr[k] ≠ x := by
        intro heq
        have hidxget : arr[idx] = x := by
          rw [Array.getElem?_eq_getElem hlt] at hget; exact Option.some.inj hget
        have hdup : arr.toList[k] = arr.toList[idx] := by
          simp only [Array.getElem_toList]; exact heq.trans hidxget.symm
        have := getElem_eq_of_nodup hnd (by simpa using hklt) (by simpa using hlt) hdup; omega
      have hbeq : (arr[k] == x) = false := beq_false_of_ne hne
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]; exact ih (by omega) (by omega)
  exact hdiff (idx - k) (by omega)

/-- Every function in a successfully compiled module satisfies the pure `Nat` slot bound
`fnReqSlots (fnToTFlatFn fn) < 65536`. -/
theorem reqSlots_lt_of_compile {M : Module} {R : RB64.Prog}
    (hc : QbeToRB64.compileModule M = .ok R) {fn : Fn} (hfn : fn ∈ M.fns) :
    QbeToRB64.fnReqSlots (fnToTFlatFn fn) < 65536 := by
  have hm := compileModule_meta_aux hc
  rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, hspec⟩
  rcases List.getElem_of_mem hfn with ⟨idx, hlt, hfeq⟩
  have hget : M.fns[idx]? = some fn := by rw [← hfeq]; exact List.getElem?_eq_getElem hlt
  rcases hspec idx fn hlt hget with ⟨info, hs⟩
  rw [← hs.numSlotsEq]
  exact hs.slotsLt65536

/-- Full structural well-formedness, closure, function names, and per-function slot
bounds of `QbeToRB64.compileModule` matching the `CompileModuleWf` contract. -/
theorem compileModule_wf : CompileModuleWf := by
  intro M R hc
  have hm := compileModule_meta_aux hc
  rcases hm with ⟨_, hnodupNames, hnamesArr, hallSpec, hc32, hf32, _, _, hfLen, hnLen, hspec⟩
  let sigs := M.fns.map Fn.sig
  let fnTable := M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)
  let ctKeys := collectFnsCallTables (M.fns.map fnToTFlatFn)
  have htbl : ∀ f as bs, sigs.any (SigEntry.beq (f, as, bs)) = true →
      ∃ idx callee, lookupFnIdx fnTable f as bs = some idx ∧ idx < 2 ^ 32 ∧
        R.fns[idx]? = some callee ∧ callee.arity.toNat = as.length ∧
        callee.retCount.toNat = bs.length := by
    intro f as bs hany
    rcases lookupFn_eq_lookupFnIdx M f as bs hany with ⟨idx, fn, hlt, hget, _, hlu, h1, h2, _⟩
    rcases hspec idx fn hlt hget with ⟨callee, hs⟩
    exact ⟨idx, callee, hlu, by omega, hs.getInfo,
      hs.arityEq.trans (congrArg List.length h1),
      hs.retCountEq.trans (congrArg List.length h2)⟩
  have hallFnProp : ∀ idx (hi : idx < R.fns.size),
      let info := R.fns[idx]
      0 < info.codeLen.toNat ∧
      info.entry.toNat + info.codeLen.toNat ≤ R.code.size ∧
      info.arity.toNat ≤ info.numSlots.toNat ∧
      RB64.wfRange R.code R.fns info info.entry.toNat info.codeLen.toNat = true ∧
      RB64.FnInfo.closed R.code info = true := by
    intro idx hi
    have hiM : idx < M.fns.length := by omega
    have hfnGet : M.fns[idx]? = some M.fns[idx] := List.getElem?_eq_getElem hiM
    rcases hspec idx M.fns[idx] hiM hfnGet with ⟨info, hs⟩
    dsimp only [fnToTFlatFn] at hs
    have hgetI : R.fns[idx] = info := by
      have := hs.getInfo; rw [Array.getElem?_eq_getElem hi] at this; exact Option.some.inj this
    dsimp only; rw [hgetI]
    have hmemFn : M.fns[idx] ∈ M.fns := List.getElem_mem hiM
    have hfnSpec := hallSpec M.fns[idx] hmemFn
    let ctx0 : Ctx :=
      { depth := M.fns[idx].as.length, lbls := [], fnTable := fnTable, ctTable := ctKeys }
    let xs := QbeToRB64.emit info.entry.toNat ctx0 (reifyFunc M.fns[idx].body)
    have hCodeLenXs : info.codeLen.toNat = xs.length := hs.codeLenEq
    have hEmit := emit_wf sigs fnTable R.fns info hs.retCountEq
      hs.slotsLt65536 hs.codeLt32 htbl info.entry.toNat ctx0 (pushTypes M.fns[idx].as []) []
      (reifyFunc M.fns[idx].body) rfl (by simp [ctx0, pushTypes_len]) (Nat.le_refl _)
      (by
        rw [← rb64_emit_length info.entry.toNat ctx0, ← hCodeLenXs]
        exact Nat.le_refl _)
      (fun _ hm => by cases hm) hfnSpec.2.2.2.2.2 hfnSpec.2.2.2.2.1 hs.reqSlotsLeSlots
    have hCodeAtXs : RB64.CodeSliceAt R.code info.entry.toNat xs := hs.codeAt
    have hwfr : RB64.wfRange R.code R.fns info info.entry.toNat info.codeLen.toNat = true := by
      rw [hCodeLenXs]
      exact wfRange_of_all xs info.entry.toNat hCodeAtXs hEmit
    have hclosed : RB64.FnInfo.closed R.code info = true := by
      dsimp only [RB64.FnInfo.closed]
      have hlast := rb64_emit_last_isTerminator info.entry.toNat ctx0 (reifyFunc M.fns[idx].body)
      rcases hlast.2 with ⟨ins, hins, hterm⟩
      rw [List.getLast?_eq_getElem?] at hins
      have hpos : 0 < xs.length := by rw [← hCodeLenXs]; exact hs.codeLenPos
      have hget : R.code[info.entry.toNat + (xs.length - 1)]? = xs[xs.length - 1]? :=
        hCodeAtXs (xs.length - 1) (by omega)
      rw [hins] at hget
      rw [hCodeLenXs, show info.entry.toNat + xs.length - 1 = info.entry.toNat + (xs.length - 1)
        by omega, hget]
      exact hterm
    exact ⟨hs.codeLenPos, hs.codeBounds, hs.arityLeSlots, hwfr, hclosed⟩
  refine ⟨?_, ?_, hnamesArr, ?_⟩
  · dsimp only [RB64.Prog.wf]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Array.all_eq_true]
    refine ⟨⟨⟨⟨hfLen.trans hnLen.symm, hc32⟩, hf32⟩, namesNodup_of_nodup hnodupNames⟩,
      fun idx hi => ?_⟩
    have hp := hallFnProp idx hi
    exact ⟨⟨⟨hp.1, hp.2.1⟩, hp.2.2.1⟩, hp.2.2.2.1⟩
  · dsimp only [RB64.Prog.closed]
    rw [Array.all_eq_true]
    exact fun idx hi => (hallFnProp idx hi).2.2.2.2
  · intro g hg
    rcases List.getElem_of_mem hg with ⟨idx, hlt, hfeq⟩
    have hget : M.fns[idx]? = some g := by rw [← hfeq]; exact List.getElem?_eq_getElem hlt
    rcases hspec idx g hlt hget with ⟨info, hs⟩
    have hfind : R.findFn g.name = some idx := by
      dsimp only [RB64.Prog.findFn, Array.findIdx?]
      exact findIdx?_loop_eq hnodupNames (Nat.zero_le idx) (by omega) hs.getName
    exact ⟨idx, info, hfind, hs.getInfo, hs.arityEq, hs.retCountEq, hs.slotsLt65536⟩

/-- Detailed compiled function metadata for every `fn ∈ M.fns` after `QbeToRB64.compileModule`,
used by `CompileLemmas.lean` to prove `CompileModuleSoundOfBundle`. -/
theorem compileModule_fn_info {M : Module} {R : RB64.Prog}
    (hc : QbeToRB64.compileModule M = .ok R) {fn : Fn} (hfn : fn ∈ M.fns) :
    ∃ idx info,
      M.fns[idx]? = some fn ∧
      R.fns[idx]? = some info ∧
      R.fnNames[idx]? = some fn.name ∧
      R.findFn fn.name = some idx ∧
      tflatFiSupported (M.fns.map Fn.sig) (reifyFunc fn.body) = true ∧
      info.codeLen.toNat = QbeToRB64.size { depth := fn.as.length, lbls := [] }
        (reifyFunc fn.body) ∧
      info.entry.toNat + info.codeLen.toNat ≤ R.code.size ∧
      info.entry.toNat + info.codeLen.toNat < 2 ^ 32 ∧
      info.arity.toNat = fn.as.length ∧
      info.retCount.toNat = fn.rs.length ∧
      info.arity.toNat ≤ info.numSlots.toNat ∧
      info.numSlots.toNat < 65536 ∧
      QbeToRB64.reqSlotsTFlat { depth := fn.as.length, lbls := [] } (reifyFunc fn.body) ≤
        info.numSlots.toNat ∧
      RB64CodeAt R info.entry.toNat
        { depth := fn.as.length, lbls := [],
          fnTable := M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs),
          ctTable := collectFnsCallTables (M.fns.map fnToTFlatFn) }
        (reifyFunc fn.body) := by
  have hm := compileModule_meta_aux hc
  rcases hm with ⟨_, hnodupNames, _, hallSpec, _, _, _, _, _, hnLen, hspec⟩
  rcases List.getElem_of_mem hfn with ⟨idx, hlt, hfeq⟩
  have hfnGet : M.fns[idx]? = some fn := by rw [← hfeq]; exact List.getElem?_eq_getElem hlt
  rcases hspec idx fn hlt hfnGet with ⟨info, hs⟩
  have hsup := hallSpec fn hfn
  have hfind : R.findFn fn.name = some idx := by
    dsimp only [RB64.Prog.findFn, Array.findIdx?]
    exact findIdx?_loop_eq hnodupNames (Nat.zero_le idx) (by omega) hs.getName
  exact ⟨idx, info, hfnGet, hs.getInfo, hs.getName, hfind, hsup.2.2.2.2.2,
    by rw [hs.codeLenEq, rb64_emit_length]; rfl,
    hs.codeBounds, hs.codeLt32, hs.arityEq, hs.retCountEq, hs.arityLeSlots,
    hs.slotsLt65536, hs.reqSlotsLeSlots, hs.codeAt⟩

/-- Call-table metadata produced by `QbeToRB64.compileModule`. -/
theorem compileModule_callTables_eq {M : Module} {R : RB64.Prog}
    (hc : QbeToRB64.compileModule M = .ok R) :
    R.callTables =
      resolveCallTables (M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs))
        (collectFnsCallTables (M.fns.map fnToTFlatFn)) ∧
    R.callTables.size < 2 ^ 32 := by
  have hm := compileModule_meta_aux hc
  rcases hm with ⟨_, _, _, _, _, _, hctEq, hct32, _⟩
  exact ⟨hctEq, hct32⟩

/-- Unique function-name list extracted from a successful `QbeToRB64.compileModule`. -/
theorem compileModule_namesNodup {M : Module} {R : RB64.Prog}
    (hc : QbeToRB64.compileModule M = .ok R) : (M.fns.map Fn.name).Nodup := by
  have hm := compileModule_meta_aux hc
  rcases hm with ⟨_, hnodup, hnamesArr, _⟩
  have hEq : R.fnNames.toList = M.fns.map Fn.name := by rw [hnamesArr]
  rwa [← hEq]

/-- Every function in a successfully compiled RB64 module satisfies `tflatFiSupported`. -/
theorem compileModule_fiSupported {M : Module} {R : RB64.Prog}
    (hc : QbeToRB64.compileModule M = .ok R) {fn : Fn} (hfn : fn ∈ M.fns) :
    tflatFiSupported (M.fns.map Fn.sig) (reifyFunc fn.body) = true :=
  (compileModule_meta_aux hc).2.2.2.1 fn hfn |>.2.2.2.2.2

private theorem checkTFlatFns_ok_iff_reify_rb64 (sigs : List SigEntry) :
    ∀ (fns : List TFlatFn),
      (∀ f ∈ fns, f.wfCheck = true) →
      match checkTFlatFns sigs fns with
      | .error e => reifyCheckFns sigs (fns.map TFlatFn.toFn) = .error e
      | .ok () => reifyCheckFns sigs (fns.map TFlatFn.toFn) = .ok fns
  | [], _ => rfl
  | f :: rest, hwf => by
    have hwf0 : f.wfCheck = true := hwf f List.mem_cons_self
    have hwfr : ∀ g ∈ rest, g.wfCheck = true :=
      fun g hg => hwf g (List.mem_cons_of_mem f hg)
    have hrf : reifyFunc (denoteFunc (as := f.as) f.body) = f.body :=
      reifyFunc_denoteFunc_eq f.body hwf0
    have hOne : reifyCheckFnErr sigs f.toFn =
        match checkTFlatFnErr sigs f with
        | .error e => .error e
        | .ok () => .ok f := by
      dsimp only [reifyCheckFnErr, checkTFlatFnErr, TFlatFn.toFn]
      rw [hrf]
      cases checkFnSigAndSlots f.name f.as f.rs with
      | error e => rfl
      | ok u =>
        cases u; dsimp only
        have hwfF : f.wfCheck = true := hwf0
        have hwfRe : f.body.wfCheck (pushTypes f.as []) [] = true := hwf0
        simp only [hwfF, hwfRe, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases checkTFlatErr sigs f.name f.body <;> rfl
    dsimp only [checkTFlatFns]
    rw [List.map_cons, reifyCheckFns, hOne]
    cases checkTFlatFnErr sigs f with
    | error e => rfl
    | ok u =>
      cases u; dsimp only
      have ih := checkTFlatFns_ok_iff_reify_rb64 sigs rest hwfr
      cases hc : checkTFlatFns sigs rest with
      | error e => simp [hc] at ih; simp [ih]
      | ok u' => cases u'; simp [hc] at ih; simp [ih]

/-- `QbeToRB64.compileFlat externs fns` produces the exact same `Except CompileError RB64.Prog`
as `QbeToRB64.compileModule ⟨fns.map TFlatFn.toFn, externs, exits, rodata⟩` whenever all functions
in `fns` are `wfCheck`-valid, with zero `reifyFunc` / `denoteFunc` round-trips. -/
theorem compileFlat_eq_compileModule (externs : List Extern) (exits : List Sym)
    (rodata : List RodataDef) (fns : List TFlatFn) (hwf : ∀ f ∈ fns, f.wfCheck = true) :
    QbeToRB64.compileFlat externs fns =
      QbeToRB64.compileModule ⟨fns.map TFlatFn.toFn, externs, exits, rodata⟩ := by
  dsimp only [QbeToRB64.compileFlat, QbeToRB64.compileModule]
  have hndEq : checkTFlatNamesNodup externs fns =
      ({ fns := fns.map TFlatFn.toFn, externs := externs, exits := exits, rodata := rodata } :
        Module).checkNamesNodup := by
    dsimp only [checkTFlatNamesNodup, Module.checkNamesNodup, Module.names]
    rw [List.map_map]; rfl
  have hsigEq : fns.map tflatFnSig = (fns.map TFlatFn.toFn).map Fn.sig := by
    rw [List.map_map]; rfl
  have htblEq :
      (fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)) =
        (fns.map TFlatFn.toFn).mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs) := by
    rw [mapIdx_map_comp]; rfl
  rw [← hndEq, ← hsigEq]
  split; · rfl
  split; · rfl
  have hChk := checkTFlatFns_ok_iff_reify_rb64 (fns.map tflatFnSig) fns hwf
  cases hc : checkTFlatFns (fns.map tflatFnSig) fns with
  | error e => simp [hc] at hChk; simp [hChk]
  | ok u => cases u; simp [hc] at hChk; simp [hChk, htblEq]

end LeanQbe.T.FastInterp.RB64
