/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.CompileStackWfLemmas
public import LeanQbe.T.FastInterp.EnvRelLemmas
public import LeanQbe.T.FastInterp.OpBridgeLemmas
public import LeanQbe.T.FastInterp.RelLemmas
public import LeanQbe.T.FastInterp.CompileSound
public import LeanQbe.T.FastInterp.SlotAllocLemmas
public import LeanQbe.T.FastInterp.FuseLemmas
public import LeanQbe.T.FastInterp.Entry
public import LeanQbe.T.FastInterp.Pack64Lemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes

/-!
# Soundness of `compileStack` & `Pack64VM` Stack Execution

Proves end-to-end `<= std3` (`0` sorry, `0` unsafe) soundness for `FastInterp.compileStack`
lowering `Expr.stackalloc` to `Instr.stackAddr` (packed opcode `132`) and `CallBank.sp`:
* `compileStack_sound`: fuel-free total `AVM` termination and separation-logic soundness for any
  closed acyclic `ModuleOk Γ M` (`M.externs = []`) whenever the linear stack arena
  `[spLo, spInit.toNat)` has at least `P.totalStackBytes` bytes.
* `compileStack_opt_halts` & `compileStack_pack64_sound`: full pipeline transport across
  `slotAlloc`, `fuse`, `VM.runSafe`, and `Pack64VM.runPackedSafe` (`checkPacked = true`).
* `VM.checkSafeHalts` & `execPack64Stack`: pure `<= std3` proof-carrying `Pack64VM` runner on
  unboxed `ByteArray` linear memory.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

open Std.ExtHashMap
open LeanQbe.T

/-! ## 1. Arithmetic, `evalSp`, Suffix `EnvRel`, and Separation-Logic Arena Splitting -/

/-- Exact `Nat` sum of caller stack slab sizes along saved return PCs `stkPcs`. -/
@[expose] public def sumStackBytesNat (fns : Array FnInfo) (fnStackBytes : Array UInt32) :
    List Nat → Nat
  | [] => 0
  | retPc :: rest =>
    (pcStackBytes fns fnStackBytes retPc).toNat + sumStackBytesNat fns fnStackBytes rest

private theorem sumStackBytes_eq_ofNat (fns : Array FnInfo) (fnStackBytes : Array UInt32) :
    ∀ (pcs : List Nat),
      sumStackBytesNat fns fnStackBytes pcs < 2 ^ 64 →
      sumStackBytes fns fnStackBytes pcs = UInt64.ofNat (sumStackBytesNat fns fnStackBytes pcs)
  | [], _ => rfl
  | pc :: rest, hlt => by
    dsimp only [sumStackBytes, sumStackBytesNat] at hlt ⊢
    rw [sumStackBytes_eq_ofNat fns fnStackBytes rest (by omega)]
    apply UInt64.toNat.inj
    have h1 : (pcStackBytes fns fnStackBytes pc).toUInt64.toNat =
        (pcStackBytes fns fnStackBytes pc).toNat := UInt32.toNat_toUInt64 _
    have h2 : (UInt64.ofNat (sumStackBytesNat fns fnStackBytes rest)).toNat =
        sumStackBytesNat fns fnStackBytes rest := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [UInt64.toNat_add, h1, h2, Nat.mod_eq_of_lt hlt,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]

private theorem evalSp_at_fn {P : Prog} {idx : Nat} {info : FnInfo} {slab : Nat}
    {pc : Nat} {stk : List AVM.SavedFrame}
    (hact : P.stackActive = true) (hfns : P.fns[idx]? = some info)
    (hslab : P.fnStackBytes[idx]? = some (UInt32.ofNat slab)) (hslab32 : slab < 2 ^ 32)
    (hlo : info.entry.toNat ≤ pc) (hhi : pc < info.entry.toNat + info.codeLen.toNat)
    (hfit : slab + sumStackBytesNat P.fns P.fnStackBytes (stk.map (·.pc)) ≤ P.spInit.toNat) :
    P.evalSp pc (stk.map (·.pc)) =
      UInt64.ofNat (P.spInit.toNat - slab -
        sumStackBytesNat P.fns P.fnStackBytes (stk.map (·.pc))) ∧
    pcStackBytes P.fns P.fnStackBytes pc = UInt32.ofNat slab := by
  have hidx : idx < P.fns.size := (Array.getElem?_eq_some_iff.mp hfns).1
  have hfnEq : P.fns[idx]'hidx = info := (Array.getElem?_eq_some_iff.mp hfns).2
  have hpcSb := pcStackBytes_eq_of_stackLayoutOk hact hidx (hfnEq.symm ▸ hlo) (hfnEq.symm ▸ hhi)
  have hgd : P.fnStackBytes.getD idx 0 = UInt32.ofNat slab := by
    rw [Array.getD_eq_getD_getElem?, hslab]; rfl
  rw [hgd] at hpcSb
  refine ⟨?_, hpcSb⟩
  have hsp64 : P.spInit.toNat < 2 ^ 64 := P.spInit.toBitVec.isLt
  have hslabNat : (UInt32.ofNat slab).toUInt64.toNat = slab := by
    rw [UInt32.toNat_toUInt64, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hslab32]
  unfold Prog.evalSp evalSpAt
  have hact' : stackLayoutOk P.fns P.fnStackBytes = true := hact
  simp only [hact', ↓reduceIte, hpcSb]
  rw [sumStackBytes_eq_ofNat _ _ _ (by omega)]
  apply UInt64.toNat.inj
  have hle1 : (UInt32.ofNat slab).toUInt64 ≤ P.spInit := by
    rw [UInt64.le_iff_toNat_le, hslabNat]; omega
  have hsub1 : (P.spInit - (UInt32.ofNat slab).toUInt64).toNat = P.spInit.toNat - slab := by
    rw [UInt64.toNat_sub_of_le _ _ hle1, hslabNat]
  have hle2 : UInt64.ofNat (sumStackBytesNat P.fns P.fnStackBytes (stk.map (·.pc))) ≤
      P.spInit - (UInt32.ofNat slab).toUInt64 := by
    rw [UInt64.le_iff_toNat_le, hsub1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
  rw [UInt64.toNat_sub_of_le _ _ hle2, hsub1, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

private theorem aligned_of_frameBase {frameBase relOff align : Nat}
    (hfb : frameBase % 16 = 0) (hdvd : align ∣ 16) (hrel : align ∣ relOff)
    (hlt : frameBase + relOff < 2 ^ 64) :
    aligned (BitVec.ofNat 64 (frameBase + relOff)) align := by
  unfold aligned
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hdFb : align ∣ frameBase := Nat.dvd_trans hdvd (Nat.dvd_of_mod_eq_zero hfb)
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add hdFb hrel)

private theorem envRel_nil (frame : List UInt64) : EnvRel [] frame :=
  envRel_of_agree (envRel_initFrame (ts := []) () (numSlots := 0) (Nat.le_refl 0) (by decide))
    (by simp [AVM.initFrame]) (fun _ hk => by cases hk)

private theorem envRel_of_append_right :
    ∀ (vs_tgt pre : List ((t : Ty) × Val t)) {frame : List UInt64},
      (pre ++ vs_tgt).length ≤ 65536 →
      EnvRel (pre ++ vs_tgt) frame →
      EnvRel vs_tgt frame
  | [], _, _, _, _ => envRel_nil _
  | ⟨t, v⟩ :: rest, pre, frame, h65, h => by
    have hsplit : pre ++ ⟨t, v⟩ :: rest = (pre ++ [⟨t, v⟩]) ++ rest := by simp
    have hrest : EnvRel rest frame :=
      envRel_of_append_right rest (pre ++ [⟨t, v⟩]) (hsplit ▸ h65) (hsplit ▸ h)
    have hlen := h.len_le
    simp only [List.length_append, List.length_cons] at hlen h65
    have hcons := envRel_cons hrest (by omega) (by omega) t v
    have hgetMid : (pre ++ ⟨t, v⟩ :: rest)[pre.length]? = some ⟨t, v⟩ := by
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    have hslotMid := h.slot_eq pre.length (by simp) t v hgetMid
    rw [List.length_append, List.length_cons,
      show pre.length + (rest.length + 1) - 1 - pre.length = rest.length by omega] at hslotMid
    refine envRel_of_agree hcons (by rw [frameSet_length]; exact Nat.le_refl _) fun k hk => ?_
    dsimp only [AVM.frameSet]
    rw [u16_toNat_ofNat_lt (by omega)]
    by_cases hkr : k = rest.length
    · subst hkr; rw [List.getElem?_set_self (by omega)]; exact hslotMid
    · rw [List.getElem?_set_ne (Ne.symm hkr)]

private theorem region_split_at (base n1 n2 : Nat) (h : base + n1 + n2 ≤ 2 ^ 64) :
    region (BitVec.ofNat 64 base) (n1 + n2) =
      (region (BitVec.ofNat 64 base) n1 ⋆ region (BitVec.ofNat 64 (base + n1)) n2) := by
  rw [region_split (by omega)]
  have hbv : BitVec.ofNat 64 base + BitVec.ofNat 64 n1 = BitVec.ofNat 64 (base + n1) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]
  rw [hbv]

private def FrameMemInv (spLo frameBase slab spCur : Nat)
    (R_frame : Mem 64 → Prop) (m_cur m_full : Mem 64) : Prop :=
  (Eq m_cur ⋆ region (BitVec.ofNat 64 spLo) (frameBase - spLo) ⋆
    region (BitVec.ofNat 64 (frameBase + spCur)) (slab - spCur) ⋆ R_frame) m_full

private theorem frameMemInv_loadVal {spLo frameBase slab spCur : Nat}
    {R_frame : Mem 64 → Prop} {m_cur m_full : Mem 64} {t : Ty} {a : BitVec 64} {v : Val t}
    (hinv : FrameMemInv spLo frameBase slab spCur R_frame m_cur m_full)
    (hload : loadVal m_cur t a = some v) :
    loadVal m_full t a = some v := by
  unfold FrameMemInv at hinv
  have hsep : (Eq m_cur ⋆ (region (BitVec.ofNat 64 spLo) (frameBase - spLo) ⋆
      region (BitVec.ofNat 64 (frameBase + spCur)) (slab - spCur) ⋆ R_frame)) m_full :=
    sep_cast hinv (by ac_rfl)
  exact loadVal_frame hsep hload

private theorem frameMemInv_store {spLo frameBase slab spCur : Nat}
    {R_frame : Mem 64 → Prop} {m_cur m_full : Mem 64} {t : Ty} {a : BitVec 64} (v : Val t)
    (hinv : FrameMemInv spLo frameBase slab spCur R_frame m_cur m_full)
    (hok : storeOk m_cur t a) :
    (∃ li, m_full.loadInt a t.bytes = some li) ∧
      FrameMemInv spLo frameBase slab spCur R_frame
        (storeMem m_cur t a v) (storeMem m_full t a v) := by
  unfold FrameMemInv at hinv ⊢
  let Rest := region (BitVec.ofNat 64 spLo) (frameBase - spLo) ⋆
    region (BitVec.ofNat 64 (frameBase + spCur)) (slab - spCur) ⋆ R_frame
  have hsep : (Eq m_cur ⋆ Rest) m_full := sep_cast hinv (by dsimp only [Rest]; ac_rfl)
  exact ⟨storeOk_frame hsep hok,
    sep_cast (storeMem_frame hsep hok v) (by dsimp only [Rest]; ac_rfl)⟩

/-! ## 2. Frame-Independent Label Context Relation (`StackLblRel`) & Callee Invariant -/

private def LblEntryOk (P : Prog) (infoFn : FnInfo) (spLo frameBase slab spCur : Nat)
    (R_frame : Mem 64 → Prop) {rs : List Ty} (RetGoal : Tup Val rs → Mem 64 → Prop)
    (stk0 : List AVM.SavedFrame) (vs : List ((t : Ty) × Val t))
    (ent : (ts : List Ty) × Cont ts) (lbl : LblInfo) : Prop :=
  ∃ vs_tgt pre,
    vs = pre ++ vs_tgt ∧
    lbl.savedDepth = vs_tgt.length ∧
    lbl.arity = ent.1.length ∧
    infoFn.entry.toNat ≤ lbl.pc ∧
    lbl.pc < infoFn.entry.toNat + infoFn.codeLen.toNat ∧
    ∀ (vargs : Tup Val ent.1) (m_jmp : Mem 64) (s_jmp : AVM.State),
      ent.2 vargs m_jmp →
      s_jmp.pc = lbl.pc →
      s_jmp.retCount = infoFn.retCount.toNat →
      s_jmp.stk = stk0 →
      s_jmp.frame.length = infoFn.numSlots.toNat →
      EnvRel (pushTup vargs vs_tgt) s_jmp.frame →
      FrameMemInv spLo frameBase slab spCur R_frame m_jmp s_jmp.mem →
      ∃ rets m_end, RetGoal rets m_end ∧ SimCont P s_jmp rets m_end

private def StackLblRel (P : Prog) (infoFn : FnInfo) (spLo frameBase slab spCur : Nat)
    (R_frame : Mem 64 → Prop) {rs : List Ty} (RetGoal : Tup Val rs → Mem 64 → Prop)
    (stk0 : List AVM.SavedFrame) (vs : List ((t : Ty) × Val t))
    (ls_d : List ((ts : List Ty) × Cont ts)) (lbls : List LblInfo) : Prop :=
  ls_d.length = lbls.length ∧
    ∀ j, j < ls_d.length →
      ∃ ent lbl, ls_d[j]? = some ent ∧ lbls[j]? = some lbl ∧
        LblEntryOk P infoFn spLo frameBase slab spCur R_frame RetGoal stk0 vs ent lbl

private theorem stackLblRel_ext_vs {P : Prog} {infoFn : FnInfo}
    {spLo frameBase slab spCur : Nat} {R_frame : Mem 64 → Prop} {rs : List Ty}
    {RetGoal : Tup Val rs → Mem 64 → Prop} {stk0 : List AVM.SavedFrame}
    {vs : List ((t : Ty) × Val t)} (ext : List ((t : Ty) × Val t))
    {ls_d : List ((ts : List Ty) × Cont ts)} {lbls : List LblInfo}
    (h : StackLblRel P infoFn spLo frameBase slab spCur R_frame RetGoal stk0 vs ls_d lbls) :
    StackLblRel P infoFn spLo frameBase slab spCur R_frame RetGoal stk0 (ext ++ vs) ls_d lbls := by
  refine ⟨h.1, fun j hj => ?_⟩
  rcases h.2 j hj with ⟨ent, lbl, h1, h2, vs_tgt, pre, hvs, hsd, har, hlo, hhi, hcont⟩
  exact ⟨ent, lbl, h1, h2, vs_tgt, ext ++ pre, by rw [hvs, List.append_assoc],
    hsd, har, hlo, hhi, hcont⟩

private theorem stackLblRel_pushTup {P : Prog} {infoFn : FnInfo}
    {spLo frameBase slab spCur : Nat} {R_frame : Mem 64 → Prop} {rs : List Ty}
    {RetGoal : Tup Val rs → Mem 64 → Prop} {stk0 : List AVM.SavedFrame}
    {vs : List ((t : Ty) × Val t)} {ts : List Ty} (xs : Tup Val ts)
    {ls_d : List ((ts : List Ty) × Cont ts)} {lbls : List LblInfo}
    (h : StackLblRel P infoFn spLo frameBase slab spCur R_frame RetGoal stk0 vs ls_d lbls) :
    StackLblRel P infoFn spLo frameBase slab spCur R_frame RetGoal stk0
      (pushTup xs vs) ls_d lbls := by
  rw [pushTup_append xs vs]; exact stackLblRel_ext_vs (pushTup xs []) h

private theorem lookupL_eq_some_iff {ls_d : List ((ts : List Ty) × Cont ts)}
    {ts : List Ty} {j : Nat} {J : Cont ts} (h : lookupL ls_d ts j = some J) :
    ls_d[j]? = some ⟨ts, J⟩ := by
  dsimp only [lookupL] at h; rw [listGet?_eq_getElem?] at h
  cases hg : ls_d[j]? with
  | none => rw [hg] at h; cases h
  | some ent =>
    rcases ent with ⟨ts', J'⟩; rw [hg] at h; dsimp only [castListTy] at h
    cases hdec : listTyDecEq ts' ts with
    | isFalse _ => rw [hdec] at h; cases h
    | isTrue heq =>
      rw [hdec] at h; cases heq; cases h; rfl

private def EnvStackSound (P : Prog) (M : Module) (spLo : Nat) (spInit : UInt64)
    (Γ_sub : Env) (boundIdx : Nat) : Prop :=
  ∀ (f : Sym) (as bs : List Ty) (vargs : Tup Val as) (m_cur : Mem 64)
    (PostC : Post bs) (ExC : XPost),
    Γ_sub f as bs vargs m_cur PostC ExC →
    (∀ g cs xs m', ExC g cs xs m' → False) →
    ∃ (cIdx : Nat) (fn : Fn) (calleeInfo : FnInfo) (ha : fn.as = as) (hb : fn.rs = bs),
      fn.name = f ∧
      cIdx < boundIdx ∧
      M.fns[cIdx]? = some fn ∧
      P.fns[cIdx]? = some calleeInfo ∧
      ∀ (callerBase : Nat) (R_caller : Mem 64 → Prop) (s_callee : AVM.State),
        spLo + prefixStackBytes P.fnStackBytes boundIdx ≤ callerBase →
        callerBase ≤ spInit.toNat →
        callerBase % 16 = 0 →
        sumStackBytesNat P.fns P.fnStackBytes (s_callee.stk.map (·.pc)) =
          spInit.toNat - callerBase →
        s_callee.pc = calleeInfo.entry.toNat →
        s_callee.frame = AVM.initFrame calleeInfo.numSlots.toNat (encTup (ha ▸ vargs)) →
        s_callee.retCount = calleeInfo.retCount.toNat →
        (Eq m_cur ⋆ region (BitVec.ofNat 64 spLo) (callerBase - spLo) ⋆ R_caller) s_callee.mem →
        ∃ (rets : Tup Val fn.rs) (m_ret m_end : Mem 64),
          PostC (hb ▸ rets) m_ret ∧
          (Eq m_ret ⋆ region (BitVec.ofNat 64 spLo) (callerBase - spLo) ⋆ R_caller) m_end ∧
          SimCont P s_callee rets m_end

/-! ## 3. Group Continuation Builder & Direct `WP` → `AVM` Structural Simulation -/

private def mkGroupJs (P : Prog) (infoFn : FnInfo) (spLo frameBase slab spCur : Nat)
    (R_frame : Mem 64 → Prop) {rs : List Ty} (RetGoal : Tup Val rs → Mem 64 → Prop)
    (stk0 : List AVM.SavedFrame) (vs : List ((t : Ty) × Val t)) (dctx' : DepthCtx) :
    {sig : List (List Ty)} → TBlocks rs sig → Nat → Tup Cont sig
  | [], .nil, _ => ()
  | ts :: _, .cons b bs, curPc =>
    let sz := sizeStack (dctx'.pushDepth ts.length) b
    let J_head : Cont ts := fun vargs m_jmp =>
      ∀ (s_jmp : AVM.State),
        s_jmp.pc = curPc →
        s_jmp.retCount = infoFn.retCount.toNat →
        s_jmp.stk = stk0 →
        s_jmp.frame.length = infoFn.numSlots.toNat →
        EnvRel (pushTup vargs vs) s_jmp.frame →
        FrameMemInv spLo frameBase slab spCur R_frame m_jmp s_jmp.mem →
        ∃ rets m_end, RetGoal rets m_end ∧ SimCont P s_jmp rets m_end
    (J_head, mkGroupJs P infoFn spLo frameBase slab spCur R_frame RetGoal stk0 vs dctx' bs
      (curPc + sz))

private theorem pushTup_mkGroupJs_length (P : Prog) (infoFn : FnInfo)
    (spLo frameBase slab spCur : Nat) (R_frame : Mem 64 → Prop) {rs : List Ty}
    (RetGoal : Tup Val rs → Mem 64 → Prop) (stk0 : List AVM.SavedFrame)
    (vs : List ((t : Ty) × Val t)) (dctx' : DepthCtx) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) → (curPc : Nat) →
    (pushTup (mkGroupJs P infoFn spLo frameBase slab spCur R_frame RetGoal stk0 vs
      dctx' bodies curPc) []).length = sig.length
  | [], .nil, _ => rfl
  | ts :: sig', .cons b bs, curPc => by
    let tailJs := mkGroupJs P infoFn spLo frameBase slab spCur R_frame RetGoal stk0 vs dctx' bs
      (curPc + sizeStack (dctx'.pushDepth ts.length) b)
    let headJ := (mkGroupJs P infoFn spLo frameBase slab spCur R_frame RetGoal stk0 vs dctx'
      (.cons (ts := ts) b bs) curPc).1
    have hp : pushTup (mkGroupJs P infoFn spLo frameBase slab spCur R_frame RetGoal stk0 vs
        dctx' (.cons (ts := ts) b bs) curPc) [] =
        pushTup tailJs [] ++ [⟨ts, headJ⟩] :=
      pushTup_append tailJs [⟨ts, headJ⟩]
    rw [hp, List.length_append,
      pushTup_mkGroupJs_length P infoFn spLo frameBase slab spCur R_frame RetGoal stk0 vs
        dctx' bs _]
    simp

private theorem mkGroupJs_lblRel_prefix (P : Prog) (infoFn : FnInfo)
    (spLo frameBase slab spCur : Nat) (R_frame : Mem 64 → Prop) {rs : List Ty}
    (RetGoal : Tup Val rs → Mem 64 → Prop) (stk0 : List AVM.SavedFrame)
    (vs : List ((t : Ty) × Val t)) (dctx' : DepthCtx) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) → (curPc : Nat) →
    infoFn.entry.toNat ≤ curPc →
    curPc + sizeBlocksStack dctx' bodies ≤ infoFn.entry.toNat + infoFn.codeLen.toNat →
    ∀ j, j < sig.length →
      ∃ ent lbl,
        (pushTup (mkGroupJs P infoFn spLo frameBase slab spCur R_frame RetGoal stk0 vs
          dctx' bodies curPc) [])[j]? = some ent ∧
        (collectGroupLblsStack dctx' vs.length bodies curPc [])[j]? = some lbl ∧
        LblEntryOk P infoFn spLo frameBase slab spCur R_frame RetGoal stk0 vs ent lbl
  | [], .nil, _, _, _, _, hj => by simp at hj
  | ts :: sig', .cons b bs, curPc, hlo, hhi, j, hj => by
    rw [sizeBlocksStack] at hhi
    let sz := sizeStack (dctx'.pushDepth ts.length) b
    have hszPos : 0 < sizeStack (dctx'.pushDepth ts.length) b := sizeStack_pos _ b
    let J0 : Cont ts := (mkGroupJs P infoFn spLo frameBase slab spCur R_frame RetGoal stk0 vs
      dctx' (.cons (ts := ts) b bs) curPc).1
    let tailJs := mkGroupJs P infoFn spLo frameBase slab spCur R_frame RetGoal stk0 vs dctx' bs
      (curPc + sz)
    have hpEq : pushTup (mkGroupJs P infoFn spLo frameBase slab spCur R_frame RetGoal stk0 vs
        dctx' (.cons (ts := ts) b bs) curPc) [] =
        pushTup tailJs [] ++ [⟨ts, J0⟩] :=
      pushTup_append tailJs [⟨ts, J0⟩]
    have hcEq := collectGroupLblsStack_append dctx' vs.length bs (curPc + sz)
      [⟨curPc, vs.length, ts.length⟩]
    have hlen1 : (pushTup tailJs []).length = sig'.length :=
      pushTup_mkGroupJs_length P infoFn spLo frameBase slab spCur R_frame
        RetGoal stk0 vs dctx' bs (curPc + sz)
    have hlen2 : (collectGroupLblsStack dctx' vs.length bs (curPc + sz) []).length =
        sig'.length := by
      simpa using collectGroupLblsStack_length dctx' vs.length bs (curPc + sz) []
    by_cases hlt : j < sig'.length
    · obtain ⟨ent, lbl, hg1, hg2, hok⟩ := mkGroupJs_lblRel_prefix P infoFn spLo frameBase slab
        spCur R_frame RetGoal stk0 vs dctx' bs (curPc + sz) (by omega) (by omega) j hlt
      refine ⟨ent, lbl, ?_, ?_, hok⟩
      · rw [hpEq, List.getElem?_append_left (by omega)]; exact hg1
      · dsimp only [collectGroupLblsStack]
        rw [hcEq, List.getElem?_append_left (by omega)]; exact hg2
    · have heq : j = sig'.length := by simp only [List.length_cons] at hj; omega
      subst heq
      refine ⟨⟨ts, J0⟩, ⟨curPc, vs.length, ts.length⟩, ?_, ?_, ?_⟩
      · rw [hpEq, List.getElem?_append_right (by omega), hlen1, Nat.sub_self]; rfl
      · dsimp only [collectGroupLblsStack]
        rw [hcEq, List.getElem?_append_right (by omega), hlen2, Nat.sub_self]; rfl
      · refine ⟨vs, [], rfl, rfl, rfl, hlo, by dsimp only; omega, ?_⟩
        intro vargs m_jmp s_jmp hJ hpc hrc hstk hflen hrel hmem
        exact hJ s_jmp hpc hrc hstk hflen hrel hmem

private theorem readSlice_agree_s {f1 f2 : List UInt64} {base count : Nat}
    (h : ∀ k, k < base + count → f1[k]? = f2[k]?) :
    AVM.readSlice f1 base count = AVM.readSlice f2 base count := by
  induction count generalizing base with
  | zero => rfl
  | succ c ih =>
    dsimp only [AVM.readSlice]
    have h0 : f1[base]? = f2[base]? := h base (by omega)
    have hgd : f1.getD base 0 = f2.getD base 0 := by simp [List.getD_eq_getElem?_getD, h0]
    rw [hgd, ih (fun k hk => h k (by omega))]

private theorem encVal_i32_toNat_s (v : Val i32) :
    (encVal v).toNat = v.toNat ∧ (encVal v).toNat < 2 ^ 32 := by
  dsimp only [encVal]
  have hlt : v.toNat < 2 ^ 32 := v.isLt
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl, hlt⟩

private theorem wfRange_of_prog_wf_s {P : Prog} (hwf : Prog.wf P = true)
    {idx : Nat} {info : FnInfo} (hget : P.fns[idx]? = some info) :
    wfRange P.code P.fns info info.entry.toNat info.codeLen.toNat = true := by
  dsimp only [Prog.wf] at hwf
  simp only [Bool.and_eq_true, Array.all_eq_true] at hwf
  have hlt : idx < P.fns.size := (Array.getElem?_eq_some_iff.mp hget).1
  have hinf : P.fns[idx]'hlt = info := (Array.getElem?_eq_some_iff.mp hget).2
  have hall := hwf.2 idx hlt
  exact (hinf ▸ hall).2

private theorem prog_wf_fns_size_s {P : Prog} (hwf : Prog.wf P = true) :
    P.fns.size < 2 ^ 32 := by
  dsimp only [Prog.wf] at hwf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
  exact hwf.1.1.2

private theorem compileStack_meta_aux_len {M : Module} {spInit : UInt64} {P : Prog}
    (hc : compileStack M spInit = .ok P) : P.fns.size = M.fns.length := by
  have hloopSz : ∀ (ft : List FnEntry) (fm : Array (Nat × Nat)) (ct : List CallTableKey)
      (cts : Array (Array UInt32)) (fs : List TFlatFn) (cA : Array Instr) (iA : Array FnInfo)
      (nA : Array String) (sA : Array UInt32) {Q : Prog},
      compileTFlatStackFnsLoop ft fm ct cts spInit fs cA iA nA sA = .ok Q →
      Q.fns.size = iA.size + fs.length := by
    intro ft fm ct cts fs
    induction fs with
    | nil =>
      intro cA iA nA sA Q h; dsimp only [compileTFlatStackFnsLoop] at h
      split at h; · cases h
      · cases h; simp
    | cons f rest ih =>
      intro cA iA nA sA Q h; dsimp only [compileTFlatStackFnsLoop] at h
      cases hs : compileTFlatStackStep ft fm cA.size f ct with
      | error _ => rw [hs] at h; cases h
      | ok t =>
        rcases t with ⟨_, _, _, _⟩; rw [hs] at h
        rw [ih _ _ _ _ h, Array.size_push]; simp; omega
  have hrfLen : ∀ (sigs : List SigEntry) (fs : List Fn) (out : List TFlatFn),
      reifyCheckFnsStack sigs fs = .ok out → out.length = fs.length := by
    intro sigs fs
    induction fs with
    | nil => intro out h; simp only [reifyCheckFnsStack, Except.ok.injEq] at h; subst h; rfl
    | cons f rest ih =>
      intro out h; dsimp only [reifyCheckFnsStack] at h
      cases h1 : reifyCheckFnStackErr sigs f with
      | error _ => rw [h1] at h; cases h
      | ok ff =>
        rw [h1] at h
        cases h2 : reifyCheckFnsStack sigs rest with
        | error _ => rw [h2] at h; cases h
        | ok rest' =>
          rw [h2] at h; injection h with hEq; subst hEq
          simp [ih rest' h2]
  dsimp only [compileStack] at hc
  split at hc; · cases hc
  split at hc; · cases hc
  split at hc; · cases hc
  cases hrf : reifyCheckFnsStack (M.fns.map Fn.sig) M.fns with
  | error _ => rw [hrf] at hc; cases hc
  | ok flatFns =>
    rw [hrf] at hc
    rw [hloopSz _ _ _ _ flatFns #[] #[] #[] #[] hc, Array.size_empty, Nat.zero_add,
      hrfLen _ _ _ hrf]

private theorem simCont_invokeCallee {M : Module} {spInit : UInt64} {P : Prog}
    (hc : compileStack M spInit = .ok P)
    {Γ_sub : Env} {fnIdx spLo frameBase slab spCur : Nat}
    (hEnv : EnvStackSound P M spLo spInit Γ_sub fnIdx)
    {info : FnInfo} (hfns : P.fns[fnIdx]? = some info)
    (hslab : P.fnStackBytes[fnIdx]? = some (UInt32.ofNat slab))
    (hslab32 : slab < 2 ^ 32)
    (hbud : spLo + prefixStackBytes P.fnStackBytes fnIdx ≤ frameBase)
    (hfb16 : frameBase % 16 = 0)
    (_hspCurLe : spCur ≤ slab)
    {stk0 : List AVM.SavedFrame}
    (hcallerSum : slab + sumStackBytesNat P.fns P.fnStackBytes (stk0.map (·.pc)) =
      spInit.toNat - frameBase)
    (hfbHi : frameBase + slab ≤ spInit.toNat)
    {f : Sym} {as bs : List Ty} {vargs : Tup Val as} {m_cur : Mem 64}
    {PostC : Post bs} {ExC : XPost}
    (hΓ : Γ_sub f as bs vargs m_cur PostC ExC)
    (hExFalse : ∀ g cs xs m', ExC g cs xs m' → False)
    {cIdx : Nat} {calleeFn : Fn} {calleeInfo : FnInfo}
    (hfnCIdx : M.fns[cIdx]? = some calleeFn)
    (hnameC : calleeFn.name = f)
    (hluPfns : P.fns[cIdx]? = some calleeInfo)
    {sMid : AVM.State} {retPc vsLen : Nat} {R_frame : Mem 64 → Prop}
    (_hmidStk : sMid.stk = stk0)
    (hmidRc : sMid.retCount = info.retCount.toNat)
    (hmidMem : FrameMemInv spLo frameBase slab spCur R_frame m_cur sMid.mem)
    (hretPcLo : info.entry.toNat ≤ retPc)
    (hretPcHi : retPc < info.entry.toNat + info.codeLen.toNat)
    (hstepCall : ∀ (ha : calleeFn.as = as),
      ReachIn P 1 sMid
        { pc := calleeInfo.entry.toNat,
          frame := AVM.initFrame calleeInfo.numSlots.toNat (encTup (ha ▸ vargs)),
          retCount := calleeInfo.retCount.toNat,
          mem := sMid.mem,
          stk := ⟨retPc, sMid.frame, sMid.retCount, UInt16.ofNat vsLen⟩ :: stk0 }) :
    ∃ (rets : Tup Val bs) (m_ret m_mid : Mem 64),
      PostC rets m_ret ∧
      FrameMemInv spLo frameBase slab spCur R_frame m_ret m_mid ∧
      ∃ kSteps, ReachIn P kSteps sMid
        { pc := retPc,
          frame := AVM.writeSlice sMid.frame (UInt16.ofNat vsLen).toNat (encTup rets),
          retCount := info.retCount.toNat,
          mem := m_mid,
          stk := stk0 } := by
  obtain ⟨cIdx', fn', calleeInfo', ha, hb, hname', hcLt, hfnIdx', hpfns', hrunCallee⟩ :=
    hEnv f as bs vargs m_cur PostC ExC hΓ hExFalse
  have hneFns : M.fns ≠ [] := fun hem => by rw [hem] at hfnCIdx; simp at hfnCIdx
  have hact : P.stackActive = true := (compileStack_stackActive hc hneFns).1
  have hspInitEq : P.spInit = spInit := (compileStack_spInit hc).1
  have hnd := compileStack_namesNodup hc
  have hidxEq : cIdx = cIdx' := nodup_getElem?_inj hnd
    (by rw [List.getElem?_map, hfnCIdx]; exact congrArg some hnameC)
    (by rw [List.getElem?_map, hfnIdx']; exact congrArg some hname')
  subst cIdx'
  have hfnEq : fn' = calleeFn := Option.some.inj (hfnIdx'.symm.trans hfnCIdx)
  subst fn'
  have hinfoEq : calleeInfo' = calleeInfo := Option.some.inj (hpfns'.symm.trans hluPfns)
  subst calleeInfo'
  let saved : AVM.SavedFrame := ⟨retPc, sMid.frame, sMid.retCount, UInt16.ofNat vsLen⟩
  let sCallee : AVM.State :=
    { pc := calleeInfo.entry.toNat,
      frame := AVM.initFrame calleeInfo.numSlots.toNat (encTup (ha ▸ vargs)),
      retCount := calleeInfo.retCount.toNat,
      mem := sMid.mem,
      stk := saved :: stk0 }
  have hfitCaller : slab + sumStackBytesNat P.fns P.fnStackBytes (stk0.map (·.pc)) ≤
      P.spInit.toNat := by
    rw [hspInitEq, hcallerSum]; exact Nat.sub_le _ _
  have hpcSb := (evalSp_at_fn hact hfns hslab hslab32 hretPcLo hretPcHi hfitCaller).2
  have hsumCallee : sumStackBytesNat P.fns P.fnStackBytes (sCallee.stk.map (·.pc)) =
      spInit.toNat - frameBase := by
    dsimp only [sCallee, saved, List.map, sumStackBytesNat]
    rw [hpcSb, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hslab32]
    exact hcallerSum
  let R_caller := region (BitVec.ofNat 64 (frameBase + spCur)) (slab - spCur) ⋆ R_frame
  have hmemCallee :
      (Eq m_cur ⋆ region (BitVec.ofNat 64 spLo) (frameBase - spLo) ⋆ R_caller) sCallee.mem := by
    unfold FrameMemInv at hmidMem
    exact sep_cast hmidMem (by dsimp only [sCallee, R_caller]; ac_rfl)
  obtain ⟨rets0, m_ret, m_mid, hPost0, hmemMid, hsimC⟩ :=
    hrunCallee frameBase R_caller sCallee hbud
      (Nat.le_trans (Nat.le_add_right _ _) hfbHi) hfb16 hsumCallee rfl rfl rfl hmemCallee
  dsimp only [SimCont, sCallee] at hsimC
  rcases hsimC with ⟨k2, hr2⟩
  have hr1 := hstepCall ha
  have hrTot := reachIn_trans hr1 hr2
  dsimp only [saved] at hrTot
  rw [hmidRc] at hrTot
  have hencEq : encTup (hb ▸ rets0) = encTup rets0 := by cases hb; rfl
  refine ⟨hb ▸ rets0, m_ret, m_mid, hPost0, ?_, 1 + k2, ?_⟩
  · unfold FrameMemInv; exact sep_cast hmemMid (by dsimp only [R_caller]; ac_rfl)
  · rwa [hencEq]

private theorem frameMemInv_alloc_split {spLo frameBase slab spCur size align : Nat}
    {spInit : UInt64} {R_frame : Mem 64 → Prop} {m_cur m_s : Mem 64}
    (hsaOk : StackAllocOk size align)
    (hfbHi : frameBase + slab ≤ spInit.toNat)
    (hfb16 : frameBase % 16 = 0)
    (hspNextLe : stackAlignUp spCur align + size ≤ slab)
    (hmem : FrameMemInv spLo frameBase slab spCur R_frame m_cur m_s) :
    let relOff := stackAlignUp spCur align
    let spNext := relOff + size
    let p : BitVec 64 := BitVec.ofNat 64 (frameBase + relOff)
    let R_pad := region (BitVec.ofNat 64 (frameBase + spCur)) (relOff - spCur)
    ∃ (bs : List UInt8) (m_all : Mem 64),
      aligned p align ∧
      bs.length = size ∧
      (Eq m_cur ⋆ bytes p bs) m_all ∧
      FrameMemInv spLo frameBase slab spNext (R_pad ⋆ R_frame) m_all m_s ∧
      (∀ (m_out m' m_s' : Mem 64),
        (Eq m' ⋆ region p size) m_out →
        FrameMemInv spLo frameBase slab spNext (R_pad ⋆ R_frame) m_out m_s' →
        FrameMemInv spLo frameBase slab spCur R_frame m' m_s') := by
  intro relOff spNext p R_pad
  have hspCurLeRel : spCur ≤ relOff := stackAlignUp_ge hsaOk.1
  have hsp64 : spInit.toNat < 2 ^ 64 := spInit.toBitVec.isLt
  have hpAlign : aligned p align :=
    aligned_of_frameBase hfb16 hsaOk.2.1 stackAlignUp_dvd (by omega)
  let R_tail := region (BitVec.ofNat 64 (frameBase + spNext)) (slab - spNext)
  have hregSplit :
      region (BitVec.ofNat 64 (frameBase + spCur)) (slab - spCur) =
        (R_pad ⋆ region p size ⋆ R_tail) := by
    have h1 : slab - spCur = (relOff - spCur) + (size + (slab - spNext)) := by omega
    rw [h1, region_split_at (frameBase + spCur) (relOff - spCur) (size + (slab - spNext))
      (by omega), show frameBase + spCur + (relOff - spCur) = frameBase + relOff by omega,
      region_split_at (frameBase + relOff) size (slab - spNext) (by omega),
      show frameBase + relOff + size = frameBase + spNext by omega]
    dsimp only [R_pad, p, R_tail]; ac_rfl
  have hmemFocus : (region p size ⋆ (Eq m_cur ⋆
      region (BitVec.ofNat 64 spLo) (frameBase - spLo) ⋆ (R_pad ⋆ R_frame) ⋆ R_tail)) m_s := by
    unfold FrameMemInv at hmem
    rw [hregSplit] at hmem
    exact sep_cast hmem (by ac_rfl)
  obtain ⟨bs, hbsLen, hmemBytes⟩ := region_sep_elim hmemFocus
  have hmemGroup : ((Eq m_cur ⋆ bytes p bs) ⋆
      (region (BitVec.ofNat 64 spLo) (frameBase - spLo) ⋆ R_tail ⋆ (R_pad ⋆ R_frame))) m_s := by
    change ((Eq m_cur ⋆ Eq (bs.At p : Mem 64)) ⋆
      (region (BitVec.ofNat 64 spLo) (frameBase - spLo) ⋆ R_tail ⋆ (R_pad ⋆ R_frame))) m_s
    change (Eq (bs.At p : Mem 64) ⋆ (Eq m_cur ⋆
      region (BitVec.ofNat 64 spLo) (frameBase - spLo) ⋆ (R_pad ⋆ R_frame) ⋆ R_tail))
      m_s at hmemBytes
    exact sep_cast hmemBytes (by ac_rfl)
  rcases sep_iff.mp hmemGroup with ⟨m_all, m_rest, huAll, hdjAll, hmAllSep, hmRest⟩
  have hmemBody : FrameMemInv spLo frameBase slab spNext (R_pad ⋆ R_frame) m_all m_s := by
    unfold FrameMemInv
    exact sep_cast (sep_iff.mpr ⟨m_all, m_rest, huAll, hdjAll, rfl, hmRest⟩)
      (by dsimp only [R_tail]; ac_rfl)
  refine ⟨bs, m_all, hpAlign, hbsLen, hmAllSep, hmemBody, ?_⟩
  intro m_out m' m_s' hmOut hinvOut
  unfold FrameMemInv at hinvOut ⊢
  have hinv' : (Eq m_out ⋆ (region (BitVec.ofNat 64 spLo) (frameBase - spLo) ⋆
      R_tail ⋆ (R_pad ⋆ R_frame))) m_s' :=
    sep_cast hinvOut (by dsimp only [R_tail]; ac_rfl)
  rcases sep_iff.mp hinv' with ⟨f1, f2, hu1, hdj1, hf1, hf2⟩
  cases hf1
  have h1 : ((Eq m' ⋆ region p size) ⋆
      (region (BitVec.ofNat 64 spLo) (frameBase - spLo) ⋆
        R_tail ⋆ (R_pad ⋆ R_frame))) m_s' :=
    sep_iff.mpr ⟨m_out, f2, hu1, hdj1, hmOut, hf2⟩
  rw [hregSplit]
  exact sep_cast h1 (by dsimp only [R_tail]; ac_rfl)

private theorem fnName_of_lookupFnIdx {M : Module} {f : Sym} {as bs : List Ty}
    {cIdx : Nat} {calleeFn : Fn}
    (hfnCIdx : M.fns[cIdx]? = some calleeFn)
    (hluIdx : lookupFnIdx (M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)) f as bs =
      some cIdx) :
    calleeFn.name = f := by
  dsimp only [lookupFnIdx] at hluIdx
  cases hft : (M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)).find?
      (fun (nm, _, as', bs') => nm == f && Ty.listBeq as' as && Ty.listBeq bs' bs) with
  | none => rw [hft] at hluIdx; cases hluIdx
  | some ent =>
    rcases ent with ⟨nm, idx0, as0, bs0⟩
    rw [hft] at hluIdx; injection hluIdx with h0; subst h0
    have hmemEnt := List.mem_of_find?_eq_some hft
    have hpred := List.find?_some hft
    simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    rcases List.mem_mapIdx.mp hmemEnt with ⟨i0, hi0, hpair⟩
    injection hpair with hnm hrest
    injection hrest with hiEq _
    subst hiEq
    rw [List.getElem?_eq_getElem hi0] at hfnCIdx
    injection hfnCIdx with hfn0
    rw [← hfn0, hnm, hpred.1.1]

private theorem step_call_pre {M : Module} {spInit : UInt64} {P : Prog}
    (hc : compileStack M spInit = .ok P)
    {Γ_sub : Env} {fnIdx : Nat} {info : FnInfo} {slab spLo : Nat}
    (hfns : P.fns[fnIdx]? = some info)
    (hslab : P.fnStackBytes[fnIdx]? = some (UInt32.ofNat slab))
    (hslab32 : slab < 2 ^ 32)
    (hwfr : wfRange P.code P.fns info info.entry.toNat info.codeLen.toNat = true)
    (h65 : info.numSlots.toNat < 65536)
    (hEnv : EnvStackSound P M spLo spInit Γ_sub fnIdx)
    {rs as bs : List Ty} {f : Sym} {hint : InlineHint} {args : Tup (Arg K) as} {k : TFlat rs}
    {frameBase spCur : Nat} {R_frame : Mem 64 → Prop}
    {stk0 : List AVM.SavedFrame} {vs : List ((t : Ty) × Val t)}
    {ctx : Ctx} {m_cur : Mem 64} {s : AVM.State}
    {vargs : Tup Val as} {PostC : Post bs} {ExC : XPost}
    (heva : evalArgs vs args = some vargs)
    (hΓ : Γ_sub f as bs vargs m_cur PostC ExC)
    (hExFalse : ∀ g cs xs m', ExC g cs xs m' → False)
    (hbud : spLo + prefixStackBytes P.fnStackBytes fnIdx ≤ frameBase)
    (hfbHi : frameBase + slab ≤ spInit.toNat)
    (hfb16 : frameBase % 16 = 0)
    (hsum : slab + sumStackBytesNat P.fns P.fnStackBytes (stk0.map (·.pc)) =
      spInit.toNat - frameBase)
    (hspCurLe : spCur ≤ slab)
    (hrc : s.retCount = info.retCount.toNat)
    (hstk : s.stk = stk0)
    (hlo : info.entry.toNat ≤ s.pc)
    (hhi : s.pc + (as.length + 1 + sizeStack (ctx.toDepth.pushDepth bs.length) k) ≤
      info.entry.toNat + info.codeLen.toNat)
    (hdep : vs.length = ctx.depth)
    (hdepLe : vs.length ≤ info.numSlots.toNat)
    (hflen : s.frame.length = info.numSlots.toNat)
    (hrel : EnvRel vs s.frame)
    (hmem : FrameMemInv spLo frameBase slab spCur R_frame m_cur s.mem)
    (hfnt : ctx.fnTable = (M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)))
    (hcode : CodeAtStack P s.pc ctx spCur (.call f bs args k hint))
    (hfsig : (M.fns.map Fn.sig).any (SigEntry.beq (f, as, bs)) = true) :
    ∃ (rets : Tup Val bs) (m_ret m_mid : Mem 64) (postFrame : List UInt64) (kSteps : Nat),
      PostC rets m_ret ∧
      FrameMemInv spLo frameBase slab spCur R_frame m_ret m_mid ∧
      postFrame.length = info.numSlots.toNat ∧
      EnvRel (pushTup rets vs) postFrame ∧
      vs.length + bs.length ≤ info.numSlots.toNat ∧
      CodeAtStack P (s.pc + as.length + 1) (ctx.pushDepth bs.length) spCur k ∧
      ReachIn P kSteps s
        { pc := s.pc + as.length + 1, frame := postFrame,
          retCount := info.retCount.toNat, mem := m_mid, stk := stk0 } := by
  have hkPos := sizeStack_pos (ctx.toDepth.pushDepth bs.length) k
  rcases lookupFn_eq_lookupFnIdx M f as bs hfsig with
    ⟨cIdx, calleeFn, _, hfnCIdx, hfnMem, hluIdx, h1, h2, _⟩
  rcases compileStack_fn_info hc hfnMem with
    ⟨cIdx', calleeInfo, hfnCIdx', hpfns', _, _, _, _, _, _, _, _, _, _, _, _, _, harEq, hrcEq,
      _, _, _⟩
  have hidxEq : cIdx = cIdx' := nodup_getElem?_inj (compileStack_namesNodup hc)
    (by rw [List.getElem?_map, hfnCIdx]; rfl) (by rw [List.getElem?_map, hfnCIdx']; rfl)
  subst cIdx'
  have hnameC := fnName_of_lookupFnIdx hfnCIdx hluIdx
  have ⟨hpreCode, hcallGet, hkCode⟩ := codeAtStack_call hcode
  rw [← hdep] at hpreCode hcallGet hkCode
  rw [hfnt, hluIdx] at hcallGet
  have hpreLen := emitArgsTo_length vs.length vs.length args
  rw [hpreLen] at hcallGet hkCode
  have hcallWf : Instr.wf P.fns info
      (.call (UInt32.ofNat cIdx) (UInt16.ofNat vs.length) (UInt16.ofNat vs.length)) = true := by
    rcases wfRange_getElem? hwfr (pc := s.pc + as.length) (by omega) (by omega) with
      ⟨ins, hins, hwfi⟩
    rw [hcallGet] at hins; injection hins with heq; subst heq; exact hwfi
  have hfn32 : cIdx < 2 ^ 32 := by
    have hsz := prog_wf_fns_size_s (compileStack_wf hc)
    have hlt : cIdx < P.fns.size := (Array.getElem?_eq_some_iff.mp hpfns').1
    omega
  have huFn : (UInt32.ofNat cIdx).toNat = cIdx := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hfn32]
  dsimp only [Instr.wf] at hcallWf
  simp only [huFn, hpfns', Bool.and_eq_true, decide_eq_true_eq] at hcallWf
  rw [u16_toNat_ofNat_lt (by omega), harEq, hrcEq, h1, h2] at hcallWf
  have hpreReach := reachIn_emitArgsTo (P := P) h65 vs.length args vargs s
    hpreCode hrel heva (Nat.le_refl _) hcallWf.1 hflen
  let preFrame := AVM.writeSlice s.frame vs.length (encTup vargs)
  let sMid : AVM.State := { s with pc := s.pc + as.length, frame := preFrame }
  have hpreLenF : preFrame.length = info.numSlots.toNat := by
    dsimp only [preFrame]; rw [writeSlice_length, hflen]
  have hpreRel : EnvRel vs preFrame := envRel_writeSlice_ge hrel (Nat.le_refl _) _
  obtain ⟨rets, m_ret, m_mid, hPostRet, hmemMid, kSteps, hrCall⟩ :=
    simCont_invokeCallee hc hEnv hfns hslab hslab32 hbud hfb16 hspCurLe hsum hfbHi
      hΓ hExFalse hfnCIdx hnameC hpfns' (sMid := sMid)
      (retPc := s.pc + as.length + 1) (vsLen := vs.length)
      hstk hrc hmem (by omega) (by omega) fun ha => by
        apply reachIn_dstep hcallGet
        dsimp only [Instr.sem, AVM.dstep]
        rw [huFn, hpfns']; dsimp only
        have hread : AVM.readSlice preFrame (UInt16.ofNat vs.length).toNat
            calleeInfo.arity.toNat = encTup (ha ▸ vargs) := by
          have henc : encTup (ha ▸ vargs) = encTup vargs := by cases ha; rfl
          rw [henc, u16_toNat_ofNat_lt (by omega), harEq, h1]
          have hbd : vs.length + (encTup vargs).length ≤ s.frame.length := by
            rw [encTup_length, hflen]; exact hcallWf.1
          simpa only [encTup_length] using
            readSlice_writeSlice s.frame vs.length (encTup vargs) hbd
        rw [hread, hstk]
  let postFrame := AVM.writeSlice preFrame (UInt16.ofNat vs.length).toNat (encTup rets)
  have huVs : (UInt16.ofNat vs.length).toNat = vs.length := u16_toNat_ofNat_lt (by omega)
  have hpostLenF : postFrame.length = info.numSlots.toNat := by
    dsimp only [postFrame]; rw [writeSlice_length, hpreLenF]
  have hpostRel : EnvRel (pushTup rets vs) postFrame := by
    dsimp only [postFrame]; rw [huVs]
    exact envRel_pushTup_writeSlice rets hpreRel
      (by rw [hpreLenF]; exact hcallWf.2) (by have := hcallWf.2; omega)
  exact ⟨rets, m_ret, m_mid, postFrame, as.length + kSteps, hPostRet, hmemMid, hpostLenF,
    hpostRel, hcallWf.2, hkCode, reachIn_trans hpreReach hrCall⟩

private theorem step_callTable_pre {M : Module} {spInit : UInt64} {P : Prog}
    (hc : compileStack M spInit = .ok P)
    {Γ_sub : Env} {fnIdx : Nat} {info : FnInfo} {slab spLo : Nat}
    (hfns : P.fns[fnIdx]? = some info)
    (hslab : P.fnStackBytes[fnIdx]? = some (UInt32.ofNat slab))
    (hslab32 : slab < 2 ^ 32)
    (hwfr : wfRange P.code P.fns info info.entry.toNat info.codeLen.toNat = true)
    (h65 : info.numSlots.toNat < 65536)
    (hEnv : EnvStackSound P M spLo spInit Γ_sub fnIdx)
    {rs as bs : List Ty} {tbl : CallTable} {idxArg : Arg K i32}
    {args : Tup (Arg K) as} {k : TFlat rs}
    {frameBase spCur : Nat} {R_frame : Mem 64 → Prop}
    {stk0 : List AVM.SavedFrame} {vs : List ((t : Ty) × Val t)}
    {ctx : Ctx} {m_cur : Mem 64} {s : AVM.State}
    {vidx : Val i32} {vargs : Tup Val as} {f : Sym} {PostC : Post bs} {ExC : XPost}
    (hevi : evalArg vs idxArg = some vidx)
    (heva : evalArgs vs args = some vargs)
    (htg : tbl.targets[vidx.toNat]? = some f)
    (hΓ : Γ_sub f as bs vargs m_cur PostC ExC)
    (hExFalse : ∀ g cs xs m', ExC g cs xs m' → False)
    (hbud : spLo + prefixStackBytes P.fnStackBytes fnIdx ≤ frameBase)
    (hfbHi : frameBase + slab ≤ spInit.toNat)
    (hfb16 : frameBase % 16 = 0)
    (hsum : slab + sumStackBytesNat P.fns P.fnStackBytes (stk0.map (·.pc)) =
      spInit.toNat - frameBase)
    (hspCurLe : spCur ≤ slab)
    (hrc : s.retCount = info.retCount.toNat)
    (hstk : s.stk = stk0)
    (hlo : info.entry.toNat ≤ s.pc)
    (hhi : s.pc + (as.length + argImmCost idxArg + 1 +
      sizeStack (ctx.toDepth.pushDepth bs.length) k) ≤ info.entry.toNat + info.codeLen.toNat)
    (hdep : vs.length = ctx.depth)
    (hdepLe : vs.length ≤ info.numSlots.toNat)
    (hflen : s.frame.length = info.numSlots.toNat)
    (hrel : EnvRel vs s.frame)
    (hmem : FrameMemInv spLo frameBase slab spCur R_frame m_cur s.mem)
    (hct : ctx.ctTable = collectFnsCallTablesStack (M.fns.map fnToTFlatFn))
    (hcode : CodeAtStack P s.pc ctx spCur (.callTable tbl bs idxArg args k))
    (has65 : as.length < 65536) (hbs65 : bs.length < 65536)
    (htblAll :
      tbl.targets.all (fun fn => (M.fns.map Fn.sig).any (SigEntry.beq (fn, as, bs))) = true)
    (hctMem : (tbl, as, bs) ∈ ctx.ctTable) :
    ∃ (rets : Tup Val bs) (m_ret m_mid : Mem 64) (postFrame : List UInt64) (kSteps : Nat),
      PostC rets m_ret ∧
      FrameMemInv spLo frameBase slab spCur R_frame m_ret m_mid ∧
      postFrame.length = info.numSlots.toNat ∧
      EnvRel (pushTup rets vs) postFrame ∧
      vs.length + bs.length ≤ info.numSlots.toNat ∧
      CodeAtStack P (s.pc + as.length + argImmCost idxArg + 1) (ctx.pushDepth bs.length) spCur k ∧
      ReachIn P kSteps s
        { pc := s.pc + as.length + argImmCost idxArg + 1, frame := postFrame,
          retCount := info.retCount.toNat, mem := m_mid, stk := stk0 } := by
  have hkPos := sizeStack_pos (ctx.toDepth.pushDepth bs.length) k
  have hfsig : (M.fns.map Fn.sig).any (SigEntry.beq (f, as, bs)) = true :=
    List.all_eq_true.mp htblAll f (List.mem_of_getElem? htg)
  rcases lookupFn_eq_lookupFnIdx M f as bs hfsig with
    ⟨cIdx, calleeFn, _, hfnCIdx, hfnMem, hluIdx, h1, h2, _⟩
  rcases compileStack_fn_info hc hfnMem with
    ⟨cIdx', calleeInfo, hfnCIdx', hpfns', _, _, _, _, _, _, _, _, _, _, _, _, _,
      harEq, hrcEq, _, _, _⟩
  have hidxEq : cIdx = cIdx' := nodup_getElem?_inj (compileStack_namesNodup hc)
    (by rw [List.getElem?_map, hfnCIdx]; rfl) (by rw [List.getElem?_map, hfnCIdx']; rfl)
  subst cIdx'
  have hnameC := fnName_of_lookupFnIdx hfnCIdx hluIdx
  rcases compileStack_callTables_eq hc with ⟨hPcts, _⟩
  rcases lookupCallTableIdx_of_mem hctMem with ⟨tblIdx, hluTbl, htblLt, hctGet⟩
  have ⟨hpreArgsCode, hpreIdxCode, hcallGet, hkCode⟩ := codeAtStack_callTable hcode
  rw [← hdep] at hpreArgsCode hpreIdxCode hcallGet hkCode
  rw [hluTbl] at hcallGet; dsimp only at hcallGet
  have hpreArgsLen := emitArgsTo_length vs.length vs.length args
  have hpreIdxLen := materializeArg_length vs.length (vs.length + as.length) idxArg
  rw [hpreArgsLen] at hpreIdxCode hcallGet hkCode
  rw [hpreIdxLen] at hcallGet hkCode
  let idxSlot := (materializeArg vs.length (vs.length + as.length) idxArg).2.1
  have hcallWf : Instr.wf P.fns info
      (.callTable (UInt32.ofNat tblIdx) idxSlot
        (UInt16.ofNat vs.length) (UInt16.ofNat vs.length)
        (UInt16.ofNat as.length) (UInt16.ofNat bs.length)) = true := by
    rcases wfRange_getElem? hwfr (pc := s.pc + as.length + argImmCost idxArg)
        (by omega) (by omega) with ⟨ins, hins, hwfi⟩
    rw [hcallGet] at hins; injection hins with heq; subst heq; exact hwfi
  dsimp only [Instr.wf] at hcallWf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcallWf
  rw [u16_toNat_ofNat_lt (by omega), u16_toNat_ofNat_lt has65,
    u16_toNat_ofNat_lt hbs65] at hcallWf
  have hpreReach := reachIn_emitArgsTo (P := P) h65 vs.length args vargs s
    hpreArgsCode hrel heva (Nat.le_refl _) hcallWf.1.2 hflen
  let preFrame := AVM.writeSlice s.frame vs.length (encTup vargs)
  let sPre : AVM.State := { s with pc := s.pc + as.length, frame := preFrame }
  have hpreLenF : preFrame.length = info.numSlots.toNat := by
    dsimp only [preFrame]; rw [writeSlice_length, hflen]
  have hpreRel : EnvRel vs preFrame := envRel_writeSlice_ge hrel (Nat.le_refl _) _
  have hscLt : vs.length + as.length + argImmCost idxArg ≤ info.numSlots.toNat := by
    cases idxArg with
    | var _ => simp only [argImmCost, Nat.add_zero]; exact hcallWf.1.2
    | imm _ =>
      have hidxSlotEq : idxSlot = UInt16.ofNat (vs.length + as.length) := rfl
      have hidxLt := hcallWf.1.1
      rw [hidxSlotEq, u16_toNat_ofNat_lt (by omega)] at hidxLt
      dsimp only [argImmCost]; omega
  obtain ⟨sMid, hrIdx, hmidPc, hmidStk, hmidMem, hmidRc, hmidLen, _, hmidPres,
    hmidIdxVal, _⟩ := reachIn_materializeArg_ex (s := sPre) (scratch := vs.length + as.length)
    hpreIdxCode hpreRel hevi (Nat.le_add_right _ _) hscLt h65 hpreLenF
  have htbl32 : tblIdx < 2 ^ 32 := by
    have hsz : P.callTables.size = ctx.ctTable.length := by
      rw [hPcts, hct]; simp [resolveCallTables]
    omega
  have huTbl : (UInt32.ofNat tblIdx).toNat = tblIdx := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt htbl32]
  have hfn32 : cIdx < 2 ^ 32 := by
    have hsz := prog_wf_fns_size_s (compileStack_wf hc)
    have hlt : cIdx < P.fns.size := (Array.getElem?_eq_some_iff.mp hpfns').1
    omega
  have huFn : (UInt32.ofNat cIdx).toNat = cIdx := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hfn32]
  obtain ⟨tblArr, hgetArr, hgetEntry⟩ := resolveCallTables_getElem? (hct ▸ hctGet) htg hluIdx
  rw [← hPcts] at hgetArr
  have harU16 : calleeInfo.arity = UInt16.ofNat as.length :=
    UInt16.toNat.inj (by rw [harEq, h1, u16_toNat_ofNat_lt has65])
  have hrcU16 : calleeInfo.retCount = UInt16.ofNat bs.length :=
    UInt16.toNat.inj (by rw [hrcEq, h2, u16_toNat_ofNat_lt hbs65])
  obtain ⟨rets, m_ret, m_mid, hPostRet, hmemMid, kSteps, hrCall⟩ :=
    simCont_invokeCallee hc hEnv hfns hslab hslab32 hbud hfb16 hspCurLe hsum hfbHi
      hΓ hExFalse hfnCIdx hnameC hpfns' (sMid := sMid)
      (retPc := s.pc + as.length + argImmCost idxArg + 1) (vsLen := vs.length)
      (hmidStk.trans hstk) (hmidRc.trans hrc) (hmidMem.symm ▸ hmem) (by omega) (by omega)
      fun ha => by
        have hgetMid : P.code[sMid.pc]? = some (.callTable (UInt32.ofNat tblIdx) idxSlot
            (UInt16.ofNat vs.length) (UInt16.ofNat vs.length)
            (UInt16.ofNat as.length) (UInt16.ofNat bs.length)) := by
          rw [hmidPc]; exact hcallGet
        apply reachIn_dstep hgetMid
        dsimp only [Instr.sem, AVM.dstep]
        have ⟨hvNat, hv32⟩ := encVal_i32_toNat_s vidx
        rw [hmidIdxVal]; simp only [hv32, ↓reduceIte]; rw [huTbl, hgetArr]; dsimp only
        rw [hvNat, hgetEntry]; dsimp only
        rw [huFn, hpfns']; dsimp only
        have hsigOk : (calleeInfo.arity == UInt16.ofNat as.length &&
            calleeInfo.retCount == UInt16.ofNat bs.length) = true := by
          simp [harU16, hrcU16]
        simp only [hsigOk, ↓reduceIte]
        have hread : AVM.readSlice sMid.frame (UInt16.ofNat vs.length).toNat
            calleeInfo.arity.toNat = encTup (ha ▸ vargs) := by
          have henc : encTup (ha ▸ vargs) = encTup vargs := by cases ha; rfl
          rw [henc, u16_toNat_ofNat_lt (by omega), harEq, h1, readSlice_agree_s hmidPres]
          have hbd : vs.length + (encTup vargs).length ≤ s.frame.length := by
            rw [encTup_length, hflen]; exact hcallWf.1.2
          simpa only [encTup_length] using
            readSlice_writeSlice s.frame vs.length (encTup vargs) hbd
        rw [hread, hmidPc, hmidStk, hstk]
  let postFrame := AVM.writeSlice sMid.frame (UInt16.ofNat vs.length).toNat (encTup rets)
  have huVs : (UInt16.ofNat vs.length).toNat = vs.length := u16_toNat_ofNat_lt (by omega)
  have hpostLenF : postFrame.length = info.numSlots.toNat := by
    dsimp only [postFrame]; rw [writeSlice_length, hmidLen]
  have hmidRelVs : EnvRel vs sMid.frame :=
    envRel_of_agree hpreRel (by rw [hpreLenF, hmidLen]; exact Nat.le_refl _)
      fun k hk => hmidPres k (by omega)
  have hpostRel : EnvRel (pushTup rets vs) postFrame := by
    dsimp only [postFrame]; rw [huVs]
    exact envRel_pushTup_writeSlice rets hmidRelVs
      (by rw [hmidLen]; exact hcallWf.2) (by have := hcallWf.2; omega)
  exact ⟨rets, m_ret, m_mid, postFrame, as.length + argImmCost idxArg + kSteps,
    hPostRet, hmemMid, hpostLenF, hpostRel, hcallWf.2, hkCode,
    reachIn_trans (reachIn_trans hpreReach hrIdx) hrCall⟩

private theorem simCont_jump_case {P : Prog} {info : FnInfo} {spLo frameBase slab spCur : Nat}
    {R_frame : Mem 64 → Prop} {rs ts : List Ty} {Q : Post rs} {X : XPost} {Γ_sub : Env}
    {RetGoal : Tup Val rs → Mem 64 → Prop} {stk0 : List AVM.SavedFrame}
    {vs : List ((t : Ty) × Val t)} {ls_d : List ((ts : List Ty) × Cont ts)}
    {ctx : Ctx} {m_cur : Mem 64} {s : AVM.State} {j : Nat} {args : Tup (Arg K) ts}
    (hwfr : wfRange P.code P.fns info info.entry.toNat info.codeLen.toNat = true)
    (h32 : info.entry.toNat + info.codeLen.toNat < 2 ^ 32)
    (h65 : info.numSlots.toNat < 65536)
    (hrc : s.retCount = info.retCount.toNat)
    (hstk : s.stk = stk0)
    (hlo : info.entry.toNat ≤ s.pc)
    (hhi : s.pc + sizeStack ctx.toDepth (.jump (rs := rs) j args) ≤
      info.entry.toNat + info.codeLen.toNat)
    (hdep : vs.length = ctx.depth)
    (hdepLe : vs.length ≤ info.numSlots.toNat)
    (hflen : s.frame.length = info.numSlots.toNat)
    (hrel : EnvRel vs s.frame)
    (hmem : FrameMemInv spLo frameBase slab spCur R_frame m_cur s.mem)
    (hlbl : StackLblRel P info spLo frameBase slab spCur R_frame RetGoal stk0 vs ls_d ctx.lbls)
    (hcode : CodeAtStack P s.pc ctx spCur (.jump (rs := rs) j args))
    (hwp : wp Γ_sub Q X (denote Val Cont (.jump (rs := rs) j args) vs ls_d) m_cur) :
    ∃ rets m_end, RetGoal rets m_end ∧ SimCont P s rets m_end := by
  dsimp only [denote] at hwp
  cases hj : lookupL ls_d ts j with
  | none => rw [hj] at hwp; exact False.elim hwp
  | some J =>
    cases hargs : denoteArgs vs args with
    | none => rw [hj, hargs] at hwp; exact False.elim hwp
    | some dargs =>
      rw [hj, hargs] at hwp; dsimp only [wp] at hwp
      have heva := evalArgs_of_denoteArgs hargs
      have hgetLs := lookupL_eq_some_iff hj
      have hjLt : j < ls_d.length :=
        Nat.lt_of_not_ge (fun hge => by rw [List.getElem?_eq_none hge] at hgetLs; cases hgetLs)
      rcases hlbl.2 j hjLt with ⟨ent, lbl, hentEq, hlblGet, hok⟩
      rw [hgetLs] at hentEq; injection hentEq with hEnt; subst hEnt
      rcases hok with ⟨vs_tgt, pre, hvsSplit, hsd, _, hpcLo, hpcHi, hcont⟩
      have hlblGet' : listLblGet? ctx.lbls j = some lbl := by
        rwa [listLblGet?_eq_getElem?]
      dsimp only [CodeAtStack] at hcode; rw [emitStack, hlblGet'] at hcode
      dsimp only at hcode
      rw [sizeStack] at hhi
      have hnatGet : listNatGet? ctx.toDepth.lbls j = some vs_tgt.length := by
        dsimp only [Ctx.toDepth]
        let rec hm (l : List LblInfo) (i : Nat) :
            listNatGet? (l.map (·.savedDepth)) i = (listLblGet? l i).map (·.savedDepth) :=
          match l, i with
          | [], _ => rfl
          | _ :: _, 0 => rfl
          | _ :: xs, i + 1 => hm xs i
        rw [hm, hlblGet']; simp [hsd]
      rw [hnatGet] at hhi; dsimp only [Ctx.toDepth] at hhi
      rw [← hdep, hsd] at hcode
      rw [← hdep] at hhi
      have hlenJm := emitJumpMoves_length vs.length vs_tgt.length lbl.pc args
      have hrelTgt : EnvRel vs_tgt s.frame :=
        envRel_of_append_right vs_tgt pre (by rw [← hvsSplit]; omega) (hvsSplit ▸ hrel)
      have hsdLeVs : vs_tgt.length ≤ vs.length := by rw [hvsSplit, List.length_append]; omega
      obtain ⟨frame', hrJm, hflen', _, hrel', _⟩ :=
        reachIn_emitJumpMoves hwfr h65 h32 s vs vs_tgt lbl.pc args (vals dargs)
          hcode hlo (by omega) hpcLo hpcHi hrel hrelTgt hsdLeVs hdepLe hflen heva
      obtain ⟨rets, m_end, hgoal, hsimJ⟩ :=
        hcont (vals dargs) m_cur { s with pc := lbl.pc, frame := frame' }
          hwp rfl hrc hstk hflen' hrel' hmem
      exact ⟨rets, m_end, hgoal, simCont_of_reachIn hrJm rfl hsimJ⟩

private theorem step_stackAddr_one {M : Module} {spInit : UInt64} {P : Prog}
    (hc : compileStack M spInit = .ok P)
    {fnIdx : Nat} {info : FnInfo} {slab frameBase relOff : Nat}
    (hfns : P.fns[fnIdx]? = some info)
    (hslab : P.fnStackBytes[fnIdx]? = some (UInt32.ofNat slab))
    (hslab32 : slab < 2 ^ 32)
    (hwfr : wfRange P.code P.fns info info.entry.toNat info.codeLen.toNat = true)
    (h65 : info.numSlots.toNat < 65536)
    (hfbHi : frameBase + slab ≤ spInit.toNat)
    (hrelLe : relOff ≤ slab)
    {stk0 : List AVM.SavedFrame}
    (hsum : slab + sumStackBytesNat P.fns P.fnStackBytes (stk0.map (·.pc)) =
      spInit.toNat - frameBase)
    {vs : List ((t : Ty) × Val t)} {ctx : Ctx} {s : AVM.State}
    (hstk : s.stk = stk0)
    (hlo : info.entry.toNat ≤ s.pc)
    (hhi : s.pc < info.entry.toNat + info.codeLen.toNat)
    (hdep : vs.length = ctx.depth)
    (hflen : s.frame.length = info.numSlots.toNat)
    (hrel : EnvRel vs s.frame)
    (hsaGet : P.code[s.pc]? =
      some (.stackAddr (UInt16.ofNat ctx.depth) (UInt32.ofNat relOff))) :
    let p : BitVec 64 := BitVec.ofNat 64 (frameBase + relOff)
    let frame1 := AVM.frameSet s.frame (UInt16.ofNat ctx.depth) (encVal (t := i64) p)
    ReachIn P 1 s { s with pc := s.pc + 1, frame := frame1 } ∧
      frame1.length = info.numSlots.toNat ∧
      vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (⟨i64, p⟩ :: vs) frame1 := by
  have hsp64 : spInit.toNat < 2 ^ 64 := spInit.toBitVec.isLt
  let p : BitVec 64 := BitVec.ofNat 64 (frameBase + relOff)
  have hneFns : M.fns ≠ [] := fun hem => by
    have hlenEq := compileStack_meta_aux_len hc
    have hlt : fnIdx < P.fns.size := (Array.getElem?_eq_some_iff.mp hfns).1
    rw [hem, List.length_nil] at hlenEq; omega
  have hact : P.stackActive = true := (compileStack_stackActive hc hneFns).1
  have hspInitEq : P.spInit = spInit := (compileStack_spInit hc).1
  have hsaWf : Instr.wf P.fns info
      (.stackAddr (UInt16.ofNat ctx.depth) (UInt32.ofNat relOff)) = true := by
    rcases wfRange_getElem? hwfr (pc := s.pc) hlo hhi with ⟨ins, hins, hwfi⟩
    rw [hsaGet] at hins; injection hins with heq; subst heq; exact hwfi
  dsimp only [Instr.wf] at hsaWf
  simp only [decide_eq_true_eq] at hsaWf
  have hvs65 : vs.length ≤ info.numSlots.toNat := hflen ▸ hrel.len_le
  rw [← hdep, u16_toNat_ofNat_lt (by omega)] at hsaWf
  have hspVal : P.evalSp s.pc (s.stk.map (·.pc)) + (UInt32.ofNat relOff).toUInt64 =
      encVal (t := i64) p := by
    have hev := (evalSp_at_fn (stk := s.stk) hact hfns hslab hslab32 hlo hhi
      (by rw [hstk, hspInitEq]; omega)).1
    rw [hstk] at hev ⊢
    rw [hev, hspInitEq]
    have hfbEq : spInit.toNat - slab - sumStackBytesNat P.fns P.fnStackBytes (stk0.map (·.pc)) =
        frameBase := by omega
    rw [hfbEq]
    have hrel32 : (UInt32.ofNat relOff).toUInt64.toNat = relOff := by
      rw [UInt32.toNat_toUInt64, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    dsimp only [encVal, p]
    apply UInt64.toNat.inj
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hrel32,
      Nat.mod_eq_of_lt (by omega), UInt64.toNat_ofNat', BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  let frame1 := AVM.frameSet s.frame (UInt16.ofNat ctx.depth) (encVal (t := i64) p)
  have hrSa : ReachIn P 1 s { s with pc := s.pc + 1, frame := frame1 } := by
    apply reachIn_dstep hsaGet
    dsimp only [Instr.sem, AVM.dstep, frame1]; rw [hspVal]
  have hflen1 : frame1.length = info.numSlots.toNat := by
    dsimp only [frame1]; rw [frameSet_length, hflen]
  have hrel1 : EnvRel (⟨i64, p⟩ :: vs) frame1 := by
    dsimp only [frame1]; rw [← hdep]
    exact envRel_cons hrel (by omega) (by omega) i64 p
  exact ⟨hrSa, hflen1, hsaWf, hrel1⟩

mutual
private theorem tflatStack_simCont {M : Module} {spInit : UInt64} {P : Prog}
    (hc : compileStack M spInit = .ok P)
    {Γ_sub : Env} {fnIdx : Nat} {info : FnInfo} {slab spLo : Nat}
    (hfns : P.fns[fnIdx]? = some info)
    (hslab : P.fnStackBytes[fnIdx]? = some (UInt32.ofNat slab))
    (hslab32 : slab < 2 ^ 32)
    (hwfr : wfRange P.code P.fns info info.entry.toNat info.codeLen.toNat = true)
    (h32 : info.entry.toNat + info.codeLen.toNat < 2 ^ 32)
    (h65 : info.numSlots.toNat < 65536)
    (hEnv : EnvStackSound P M spLo spInit Γ_sub fnIdx) {rs : List Ty} :
    (tf : TFlat rs) →
    (frameBase spCur : Nat) →
    (R_frame : Mem 64 → Prop) →
    (Q : Post rs) → (X : XPost) →
    (RetGoal : Tup Val rs → Mem 64 → Prop) →
    (stk0 : List AVM.SavedFrame) →
    (vs : List ((t : Ty) × Val t)) →
    (ls_d : List ((ts : List Ty) × Cont ts)) →
    (ctx : Ctx) → (m_cur : Mem 64) → (s : AVM.State) →
    (∀ g cs xs m', X g cs xs m' → False) →
    (∀ r m_c m_f, Q r m_c → FrameMemInv spLo frameBase slab spCur R_frame m_c m_f →
      RetGoal r m_f) →
    spLo + prefixStackBytes P.fnStackBytes fnIdx ≤ frameBase →
    frameBase + slab ≤ spInit.toNat →
    frameBase % 16 = 0 →
    slab + sumStackBytesNat P.fns P.fnStackBytes (stk0.map (·.pc)) = spInit.toNat - frameBase →
    tflatMaxStackBytes spCur tf ≤ slab →
    s.retCount = info.retCount.toNat →
    info.retCount.toNat = rs.length →
    s.stk = stk0 →
    info.entry.toNat ≤ s.pc →
    s.pc + sizeStack ctx.toDepth tf ≤ info.entry.toNat + info.codeLen.toNat →
    vs.length = ctx.depth →
    vs.length ≤ info.numSlots.toNat →
    s.frame.length = info.numSlots.toNat →
    EnvRel vs s.frame →
    FrameMemInv spLo frameBase slab spCur R_frame m_cur s.mem →
    StackLblRel P info spLo frameBase slab spCur R_frame RetGoal stk0 vs ls_d ctx.lbls →
    ctx.fnTable = (M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)) →
    ctx.ctTable = collectFnsCallTablesStack (M.fns.map fnToTFlatFn) →
    CodeAtStack P s.pc ctx spCur tf →
    tflatFiStackSupported (M.fns.map Fn.sig) tf = true →
    tflatStackCallTablesIn ctx.ctTable tf →
    wp Γ_sub Q X (denote Val Cont tf vs ls_d) m_cur →
    ∃ rets m_end, RetGoal rets m_end ∧ SimCont P s rets m_end
  | .let_ (ts := ts) op k, frameBase, spCur, R_frame, Q, X, RetGoal, stk0, vs, ls_d, ctx,
      m_cur, s, hX, hRet, hbud, hfbHi, hfb16, hsum, hmax, hrc, hrcLen, hstk, hlo, hhi, hdep,
      hdepLe, hflen, hrel, hmem, hlbl, hfnt, hct, hcode, hsup, hctIn, hwp => by
    dsimp only [denote] at hwp
    cases hargs : denoteArgs vs op.args with
    | none => rw [hargs] at hwp; exact False.elim hwp
    | some dargs =>
      rw [hargs] at hwp; dsimp only [wp] at hwp
      rcases OpCode.eval?_of_wp op.code (vals dargs) hwp with ⟨r, hevalOp, hwpK⟩
      have heval : evalOp vs op = some r := by
        dsimp only [evalOp]; rw [evalArgs_of_denoteArgs hargs]; exact hevalOp
      simp only [tflatFiStackSupported, Bool.and_eq_true] at hsup
      rw [tflatStackCallTablesIn] at hctIn
      rw [sizeStack] at hhi
      have ⟨hcOp, hcK⟩ := codeAtStack_let hcode
      rw [← hdep] at hcOp hcK
      have hlenOp : (emitOp vs.length op).length = sizeOp op := by
        dsimp only [sizeOp]; exact emitOp_length vs.length op
      obtain ⟨frame', hrOp, hflen', hdepLe', hrel', _⟩ :=
        reachIn_emitOp hwfr h65 s vs op r hsup.1 hcOp hlo (by omega) hrel hdepLe hflen heval
      obtain ⟨rets, m_end, hgoal, hsimK⟩ :=
        tflatStack_simCont hc hfns hslab hslab32 hwfr h32 h65 hEnv k frameBase spCur R_frame
          Q X RetGoal stk0 (pushTup r vs) ls_d (ctx.pushDepth ts.length) m_cur
          { s with pc := s.pc + (emitOp vs.length op).length, frame := frame' }
          hX hRet hbud hfbHi hfb16 hsum hmax hrc hrcLen hstk (by dsimp only; omega)
          (by dsimp only; rw [ctx_pushDepth_toDepth]; omega)
          (by dsimp only [Ctx.pushDepth]; rw [pushTup_length]; omega)
          (by rw [pushTup_length]; omega)
          hflen' hrel' hmem (stackLblRel_pushTup r hlbl) hfnt hct hcK hsup.2 hctIn hwpK
      exact ⟨rets, m_end, hgoal, simCont_of_reachIn hrOp rfl hsimK⟩
  | .roAddr _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, hsup, _, _ => by
    simp [tflatFiStackSupported] at hsup
  | .load t a k, frameBase, spCur, R_frame, Q, X, RetGoal, stk0, vs, ls_d, ctx,
      m_cur, s, hX, hRet, hbud, hfbHi, hfb16, hsum, hmax, hrc, hrcLen, hstk, hlo, hhi, hdep,
      hdepLe, hflen, hrel, hmem, hlbl, hfnt, hct, hcode, hsup, hctIn, hwp => by
    dsimp only [denote] at hwp
    cases ha : denoteArg vs a with
    | none => rw [ha] at hwp; exact False.elim hwp
    | some da =>
      rw [ha] at hwp; dsimp only [wp] at hwp
      rcases hwp with ⟨v, hloadCur, hwpK⟩
      have heva := evalArg_of_denoteArg ha
      have hloadFull := frameMemInv_loadVal hmem hloadCur
      simp only [tflatFiStackSupported, Bool.and_eq_true] at hsup
      rw [tflatStackCallTablesIn] at hctIn
      rw [sizeStack] at hhi
      have ⟨hcLd, hcK⟩ := codeAtStack_load hcode
      rw [← hdep] at hcLd hcK
      have hlenLd := emitLoad_length vs.length t a
      obtain ⟨frame', hrLd, hflen', hdepLe', hrel', _⟩ :=
        reachIn_emitLoad hwfr h65 s vs t a da.val v hsup.1 hcLd hlo (by omega) hrel hdepLe hflen
          heva hloadFull
      obtain ⟨rets, m_end, hgoal, hsimK⟩ :=
        tflatStack_simCont hc hfns hslab hslab32 hwfr h32 h65 hEnv k frameBase spCur R_frame
          Q X RetGoal stk0 (⟨t, v⟩ :: vs) ls_d (ctx.pushDepth 1) m_cur
          { s with pc := s.pc + (emitLoad vs.length t a).length, frame := frame' }
          hX hRet hbud hfbHi hfb16 hsum hmax hrc hrcLen hstk (by dsimp only; omega)
          (by dsimp only; rw [ctx_pushDepth_toDepth]; omega)
          (by dsimp only [Ctx.pushDepth, List.length_cons]; omega) hdepLe' hflen' hrel' hmem
          (stackLblRel_pushTup (ts := [t]) (v, ()) hlbl) hfnt hct hcK hsup.2 hctIn hwpK
      exact ⟨rets, m_end, hgoal, simCont_of_reachIn hrLd rfl hsimK⟩
  | .store (t := t) v a k, frameBase, spCur, R_frame, Q, X, RetGoal, stk0, vs, ls_d, ctx,
      m_cur, s, hX, hRet, hbud, hfbHi, hfb16, hsum, hmax, hrc, hrcLen, hstk, hlo, hhi, hdep,
      hdepLe, hflen, hrel, hmem, hlbl, hfnt, hct, hcode, hsup, hctIn, hwp => by
    dsimp only [denote] at hwp
    cases hv : denoteArg vs v with
    | none => rw [hv] at hwp; exact False.elim hwp
    | some dv =>
      cases ha : denoteArg vs a with
      | none => rw [hv, ha] at hwp; exact False.elim hwp
      | some da =>
        rw [hv, ha] at hwp; dsimp only [wp] at hwp
        rcases hwp with ⟨hstOk, hwpK⟩
        obtain ⟨⟨li, hloadInt⟩, hmem'⟩ := frameMemInv_store dv.val hmem hstOk
        simp only [tflatFiStackSupported, Bool.and_eq_true] at hsup
        rw [tflatStackCallTablesIn] at hctIn
        rw [sizeStack] at hhi
        have ⟨hcSt, hcK⟩ := codeAtStack_store hcode
        rw [← hdep] at hcSt hcK
        have hlenSt := emitStore_length vs.length v a
        obtain ⟨frame', hrSt, hflen', hrel', _⟩ :=
          reachIn_emitStore hwfr h65 s vs v a dv.val da.val hsup.1 hcSt hlo (by omega)
            hrel hdepLe hflen (evalArg_of_denoteArg hv) (evalArg_of_denoteArg ha) hloadInt
        obtain ⟨rets, m_end, hgoal, hsimK⟩ :=
          tflatStack_simCont hc hfns hslab hslab32 hwfr h32 h65 hEnv k frameBase spCur R_frame
            Q X RetGoal stk0 vs ls_d ctx (storeMem m_cur t da.val dv.val)
            { s with pc := s.pc + (emitStore vs.length v a).length, frame := frame',
                     mem := storeMem s.mem t da.val dv.val }
            hX hRet hbud hfbHi hfb16 hsum hmax hrc hrcLen hstk
            (by dsimp only; omega) (by dsimp only; omega)
            hdep hdepLe hflen' hrel' hmem' hlbl hfnt hct hcK hsup.2 hctIn hwpK
        exact ⟨rets, m_end, hgoal, simCont_of_reachIn hrSt rfl hsimK⟩
  | .call f (as := as) bs args k _, frameBase, spCur, R_frame, Q, X, RetGoal, stk0, vs, ls_d,
      ctx, m_cur, s, hX, hRet, hbud, hfbHi, hfb16, hsum, hmax, hrc, hrcLen, hstk, hlo, hhi, hdep,
      hdepLe, hflen, hrel, hmem, hlbl, hfnt, hct, hcode, hsup, hctIn, hwp => by
    dsimp only [denote] at hwp
    cases hargs : denoteArgs vs args with
    | none => rw [hargs] at hwp; exact False.elim hwp
    | some dargs =>
      rw [hargs] at hwp; dsimp only [wp] at hwp
      rcases hwp with ⟨PostC, ExC, hΓ, hPostK, hExX⟩
      simp only [tflatFiStackSupported, Bool.and_eq_true] at hsup
      rw [tflatStackCallTablesIn] at hctIn
      rw [sizeStack] at hhi
      have hspCurLe : spCur ≤ slab := Nat.le_trans (tflatMaxStackBytes_ge spCur _) hmax
      obtain ⟨rets, m_ret, m_mid, postFrame, _, hPostRet, hmemMid, hpostLenF, hpostRel, hvsBsLe,
        hkCode, hrTot⟩ :=
        step_call_pre hc hfns hslab hslab32 hwfr h65 hEnv (evalArgs_of_denoteArgs hargs) hΓ
          (fun g cs xs m' hE => hX g cs xs m' (hExX g cs xs m' hE))
          hbud hfbHi hfb16 hsum hspCurLe hrc hstk hlo hhi hdep hdepLe hflen hrel hmem
          hfnt hcode hsup.1
      obtain ⟨retsEnd, m_end, hgoal, hsimK⟩ :=
        tflatStack_simCont hc hfns hslab hslab32 hwfr h32 h65 hEnv k frameBase spCur R_frame
          Q X RetGoal stk0 (pushTup rets vs) ls_d (ctx.pushDepth bs.length) m_ret
          { pc := s.pc + as.length + 1, frame := postFrame,
            retCount := info.retCount.toNat, mem := m_mid, stk := stk0 }
          hX hRet hbud hfbHi hfb16 hsum hmax rfl hrcLen rfl (by dsimp only; omega)
          (by dsimp only; rw [ctx_pushDepth_toDepth]; omega)
          (by dsimp only [Ctx.pushDepth]; rw [pushTup_length]; omega)
          (by rw [pushTup_length]; omega)
          hpostLenF hpostRel hmemMid (stackLblRel_pushTup rets hlbl) hfnt hct hkCode
          hsup.2 hctIn (hPostK rets m_ret hPostRet)
      exact ⟨retsEnd, m_end, hgoal, simCont_of_reachIn hrTot hstk.symm hsimK⟩
  | .callTable tbl (as := as) bs idxArg args k, frameBase, spCur, R_frame, Q, X, RetGoal,
      stk0, vs, ls_d, ctx, m_cur, s, hX, hRet, hbud, hfbHi, hfb16, hsum, hmax, hrc, hrcLen, hstk,
      hlo, hhi, hdep, hdepLe, hflen, hrel, hmem, hlbl, hfnt, hct, hcode, hsup, hctIn, hwp => by
    dsimp only [denote] at hwp
    cases hidxA : denoteArg vs idxArg with
    | none => rw [hidxA] at hwp; exact False.elim hwp
    | some didx =>
      cases hargs : denoteArgs vs args with
      | none => rw [hidxA, hargs] at hwp; exact False.elim hwp
      | some dargs =>
        rw [hidxA, hargs] at hwp; dsimp only [wp] at hwp
        rcases hwp with ⟨f, htg, PostC, ExC, hΓ, hPostK, hExX⟩
        simp only [tflatFiStackSupported, Bool.and_eq_true, decide_eq_true_eq] at hsup
        rw [tflatStackCallTablesIn] at hctIn
        rw [sizeStack] at hhi
        have hspCurLe : spCur ≤ slab := Nat.le_trans (tflatMaxStackBytes_ge spCur _) hmax
        obtain ⟨rets, m_ret, m_mid, postFrame, _, hPostRet, hmemMid, hpostLenF, hpostRel, hvsBsLe,
          hkCode, hrTot⟩ :=
          step_callTable_pre hc hfns hslab hslab32 hwfr h65 hEnv
            (evalArg_of_denoteArg hidxA) (evalArgs_of_denoteArgs hargs) htg hΓ
            (fun g cs xs m' hE => hX g cs xs m' (hExX g cs xs m' hE))
            hbud hfbHi hfb16 hsum hspCurLe hrc hstk hlo hhi hdep hdepLe hflen hrel hmem hct hcode
            hsup.1.1.1 hsup.1.1.2 hsup.1.2 hctIn.1
        obtain ⟨retsEnd, m_end, hgoal, hsimK⟩ :=
          tflatStack_simCont hc hfns hslab hslab32 hwfr h32 h65 hEnv k frameBase spCur R_frame
            Q X RetGoal stk0 (pushTup rets vs) ls_d (ctx.pushDepth bs.length) m_ret
            { pc := s.pc + as.length + argImmCost idxArg + 1, frame := postFrame,
              retCount := info.retCount.toNat, mem := m_mid, stk := stk0 }
            hX hRet hbud hfbHi hfb16 hsum hmax rfl hrcLen rfl (by dsimp only; omega)
            (by dsimp only; rw [ctx_pushDepth_toDepth]; omega)
            (by dsimp only [Ctx.pushDepth]; rw [pushTup_length]; omega)
            (by rw [pushTup_length]; omega)
            hpostLenF hpostRel hmemMid (stackLblRel_pushTup rets hlbl) hfnt hct hkCode
            hsup.2 hctIn.2 (hPostK rets m_ret hPostRet)
        exact ⟨retsEnd, m_end, hgoal, simCont_of_reachIn hrTot hstk.symm hsimK⟩
  | .stackalloc size align ts body k, frameBase, spCur, R_frame, Q, X, RetGoal, stk0, vs, ls_d,
      ctx, m_cur, s, hX, hRet, hbud, hfbHi, hfb16, hsum, hmax, hrc, hrcLen, hstk, hlo, hhi, hdep,
      _, hflen, hrel, hmem, hlbl, hfnt, hct, hcode, hsup, hctIn, hwp => by
    dsimp only [denote, wp] at hwp
    rcases hwp with ⟨hsaOk, hwpAll⟩
    simp only [tflatFiStackSupported, Bool.and_eq_true, decide_eq_true_eq] at hsup
    rw [tflatStackCallTablesIn] at hctIn
    rw [sizeStack] at hhi; dsimp only [Ctx.toDepth] at hhi
    dsimp only [tflatMaxStackBytes] at hmax
    have hmaxBody : tflatMaxStackBytes (stackAlignUp spCur align + size) body ≤ slab :=
      Nat.le_trans (Nat.le_max_left _ _) hmax
    have hmaxK : tflatMaxStackBytes spCur k ≤ slab :=
      Nat.le_trans (Nat.le_max_right _ _) hmax
    let relOff := stackAlignUp spCur align
    let spNext := relOff + size
    have hspCurLeRel : spCur ≤ relOff := stackAlignUp_ge hsaOk.1
    have hspNextLe : spNext ≤ slab :=
      Nat.le_trans (tflatMaxStackBytes_ge spNext body) hmaxBody
    have hsp64 : spInit.toNat < 2 ^ 64 := spInit.toBitVec.isLt
    let p : BitVec 64 := BitVec.ofNat 64 (frameBase + relOff)
    let R_pad := region (BitVec.ofNat 64 (frameBase + spCur)) (relOff - spCur)
    obtain ⟨bs, m_all, hpAlign, hbsLen, hmAllSep, hmemBody, hreclaim⟩ :=
      frameMemInv_alloc_split hsaOk hfbHi hfb16 hspNextLe hmem
    have ⟨hsaGet, hcBody, hcK⟩ := codeAtStack_stackalloc hcode
    let bodyDctx : DepthCtx := { depth := ctx.depth + 1, lbls := [ctx.depth] }
    let donePc := s.pc + 1 + sizeStack bodyDctx body
    let bodyCtx : Ctx :=
      { ctx with depth := ctx.depth + 1, lbls := [⟨donePc, ctx.depth, ts.length⟩] }
    have hkPos := sizeStack_pos (ctx.toDepth.pushDepth ts.length) k
    have hhi' : s.pc + (1 + sizeStack bodyDctx body +
        sizeStack (ctx.toDepth.pushDepth ts.length) k) ≤
        info.entry.toNat + info.codeLen.toNat := hhi
    let frame1 := AVM.frameSet s.frame (UInt16.ofNat ctx.depth) (encVal (t := i64) p)
    obtain ⟨hrSa, hflen1, hvs1Le, hrel1⟩ :=
      step_stackAddr_one hc hfns hslab hslab32 hwfr h65 hfbHi (by omega) hsum
        hstk hlo (by omega) hdep hflen hrel hsaGet
    let doneCont : Cont ts := fun res m_out =>
      ∃ m', (Eq m' ⋆ region p size) m_out ∧
        wp Γ_sub Q X (denote Val Cont k (pushTup res vs) ls_d) m'
    have hwpBody := hwpAll p bs hpAlign hbsLen m_all hmAllSep doneCont (fun _ _ h => h)
    have hlblBody : StackLblRel P info spLo frameBase slab spNext (R_pad ⋆ R_frame) RetGoal stk0
        (⟨i64, p⟩ :: vs) [⟨ts, doneCont⟩] bodyCtx.lbls := by
      refine ⟨rfl, fun j hj => ?_⟩
      have hj0 : j = 0 := by simp at hj; omega
      subst hj0
      refine ⟨⟨ts, doneCont⟩, ⟨donePc, ctx.depth, ts.length⟩, rfl, rfl,
        vs, [⟨i64, p⟩], rfl, hdep.symm, rfl,
        by dsimp only [donePc]; omega, by dsimp only [donePc]; omega, ?_⟩
      intro vargs m_jmp s_jmp hdone hpcJ hrcJ hstkJ hflenJ hrelJ hmemJ
      rcases hdone with ⟨m', hmOut, hwpK⟩
      have hmemK := hreclaim m_jmp m' s_jmp.mem hmOut hmemJ
      have hcK' : CodeAtStack P s_jmp.pc (ctx.pushDepth ts.length) spCur k := by
        rw [hpcJ]; exact hcK
      have hdepTsLe : (pushTup vargs vs).length ≤ info.numSlots.toNat := hflenJ ▸ hrelJ.len_le
      exact tflatStack_simCont hc hfns hslab hslab32 hwfr h32 h65 hEnv k frameBase spCur R_frame
        Q X RetGoal stk0 (pushTup vargs vs) ls_d (ctx.pushDepth ts.length) m' s_jmp
        hX hRet hbud hfbHi hfb16 hsum hmaxK hrcJ hrcLen hstkJ
        (by rw [hpcJ]; dsimp only [donePc]; omega)
        (by rw [hpcJ, ctx_pushDepth_toDepth]; dsimp only [donePc]; omega)
        (by dsimp only [Ctx.pushDepth]; rw [pushTup_length]; omega)
        hdepTsLe hflenJ hrelJ hmemK (stackLblRel_pushTup vargs hlbl)
        hfnt hct hcK' hsup.2 hctIn.2 hwpK
    obtain ⟨rets, m_end, hgoal, hsimBody⟩ :=
      tflatStack_simCont hc hfns hslab hslab32 hwfr h32 h65 hEnv body frameBase spNext
        (R_pad ⋆ R_frame)
        (fun r m_out => ∃ m', (Eq m' ⋆ region p size) m_out ∧ Q r m')
        (fun g cs xs m_out => (X g cs xs ⋆ region p size) m_out)
        RetGoal stk0 (⟨i64, p⟩ :: vs) [⟨ts, doneCont⟩] bodyCtx m_all
        { s with pc := s.pc + 1, frame := frame1 }
        (fun g cs xs m_out hsep => by
          rcases sep_iff.mp hsep with ⟨m1, _, _, _, hX1, _⟩; exact hX g cs xs m1 hX1)
        (fun r m_out m_s ⟨m', hmOut, hQ'⟩ hinvOut =>
          hRet r m' m_s hQ' (hreclaim m_out m' m_s hmOut hinvOut))
        hbud hfbHi hfb16 hsum hmaxBody hrc hrcLen hstk (by dsimp only; omega)
        (by dsimp only [bodyCtx, Ctx.toDepth, List.map]
            change s.pc + 1 + sizeStack bodyDctx body ≤ _; omega)
        (by dsimp only [bodyCtx, List.length_cons]; omega)
        (by dsimp only [List.length_cons]; exact hvs1Le) hflen1 hrel1 hmemBody hlblBody
        hfnt hct hcBody hsup.1.2 hctIn.1 hwpBody
    exact ⟨rets, m_end, hgoal, simCont_of_reachIn hrSa rfl hsimBody⟩
  | .jnz c t e, frameBase, spCur, R_frame, Q, X, RetGoal, stk0, vs, ls_d, ctx,
      m_cur, s, hX, hRet, hbud, hfbHi, hfb16, hsum, hmax, hrc, hrcLen, hstk, hlo, hhi, hdep,
      hdepLe, hflen, hrel, hmem, hlbl, hfnt, hct, hcode, hsup, hctIn, hwp => by
    dsimp only [denote] at hwp
    cases hcArg : denoteArg vs c with
    | none => rw [hcArg] at hwp; exact False.elim hwp
    | some dc =>
      rw [hcArg] at hwp; dsimp only [wp] at hwp
      have hevc := evalArg_of_denoteArg hcArg
      simp only [tflatFiStackSupported, Bool.and_eq_true] at hsup
      rw [tflatStackCallTablesIn] at hctIn
      dsimp only [tflatMaxStackBytes] at hmax
      have hmaxT := Nat.le_trans (Nat.le_max_left _ _) hmax
      have hmaxE := Nat.le_trans (Nat.le_max_right _ _) hmax
      cases c with
      | imm b =>
        cases b with
        | true =>
          dsimp only [denoteArg] at hcArg; injection hcArg with hdc; subst hdc
          rw [sizeStack] at hhi
          have hcT : CodeAtStack P s.pc ctx spCur t := by
            dsimp only [CodeAtStack] at hcode ⊢; rwa [emitStack] at hcode
          exact tflatStack_simCont hc hfns hslab hslab32 hwfr h32 h65 hEnv t frameBase spCur
            R_frame Q X RetGoal stk0 vs ls_d ctx m_cur s hX hRet hbud hfbHi hfb16 hsum hmaxT
            hrc hrcLen hstk hlo hhi hdep hdepLe hflen hrel hmem hlbl hfnt hct hcT
            hsup.1 hctIn.1 (hwp.1 rfl)
        | false =>
          dsimp only [denoteArg] at hcArg; injection hcArg with hdc; subst hdc
          rw [sizeStack] at hhi
          have hcE : CodeAtStack P s.pc ctx spCur e := by
            dsimp only [CodeAtStack] at hcode ⊢; rwa [emitStack] at hcode
          exact tflatStack_simCont hc hfns hslab hslab32 hwfr h32 h65 hEnv e frameBase spCur
            R_frame Q X RetGoal stk0 vs ls_d ctx m_cur s hX hRet hbud hfbHi hfb16 hsum hmaxE
            hrc hrcLen hstk hlo hhi hdep hdepLe hflen hrel hmem hlbl hfnt hct hcE
            hsup.2 hctIn.2 (hwp.2 rfl)
      | var i =>
        rw [sizeStack] at hhi
        have ⟨hbrGet, hcE, hcT⟩ := codeAtStack_jnz_var hcode
        rw [← hdep] at hbrGet
        have hl := envRel_lookupV hrel (by omega) hevc
        have hposT := sizeStack_pos ctx.toDepth t
        have htgt32 : (UInt32.ofNat (s.pc + 1 + sizeStack ctx.toDepth e)).toNat =
            s.pc + 1 + sizeStack ctx.toDepth e := by
          rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        cases hb : dc.val with
        | true =>
          have hrBr : ReachIn P 1 s { s with pc := s.pc + 1 + sizeStack ctx.toDepth e } := by
            apply reachIn_dstep hbrGet
            dsimp only [Instr.sem, AVM.dstep]
            rw [hl, hb, htgt32]; rfl
          obtain ⟨rets, m_end, hgoal, hsimT⟩ :=
            tflatStack_simCont hc hfns hslab hslab32 hwfr h32 h65 hEnv t frameBase spCur
              R_frame Q X RetGoal stk0 vs ls_d ctx m_cur
              { s with pc := s.pc + 1 + sizeStack ctx.toDepth e }
              hX hRet hbud hfbHi hfb16 hsum hmaxT hrc hrcLen hstk (by dsimp only; omega)
              (by dsimp only; omega) hdep hdepLe hflen hrel hmem hlbl hfnt hct hcT
              hsup.1 hctIn.1 (hwp.1 hb)
          exact ⟨rets, m_end, hgoal, simCont_of_reachIn hrBr rfl hsimT⟩
        | false =>
          have hrBr : ReachIn P 1 s { s with pc := s.pc + 1 } := by
            apply reachIn_dstep hbrGet
            dsimp only [Instr.sem, AVM.dstep]
            rw [hl, hb]; rfl
          obtain ⟨rets, m_end, hgoal, hsimE⟩ :=
            tflatStack_simCont hc hfns hslab hslab32 hwfr h32 h65 hEnv e frameBase spCur
              R_frame Q X RetGoal stk0 vs ls_d ctx m_cur { s with pc := s.pc + 1 }
              hX hRet hbud hfbHi hfb16 hsum hmaxE hrc hrcLen hstk (by dsimp only; omega)
              (by dsimp only; omega) hdep hdepLe hflen hrel hmem hlbl hfnt hct hcE
              hsup.2 hctIn.2 (hwp.2 hb)
          exact ⟨rets, m_end, hgoal, simCont_of_reachIn hrBr rfl hsimE⟩
  | .jump j args, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hrc, _, hstk, hlo, hhi, hdep, hdepLe, hflen, hrel, hmem, hlbl, _, _, hcode, _, _, hwp =>
    simCont_jump_case hwfr h32 h65 hrc hstk hlo hhi hdep hdepLe hflen hrel hmem hlbl hcode hwp
  | .ret vs', frameBase, spCur, R_frame, Q, X, RetGoal, _, vs, ls_d, ctx,
      m_cur, s, _, hRet, _, _, _, _, _, hrc, hrcLen, _, hlo, hhi, hdep,
      hdepLe, hflen, hrel, hmem, _, _, _, hcode, _, _, hwp => by
    dsimp only [denote] at hwp
    cases hvs' : denoteArgs vs vs' with
    | none => rw [hvs'] at hwp; exact False.elim hwp
    | some dargs =>
      rw [hvs'] at hwp; dsimp only [wp] at hwp
      have hev := evalArgs_of_denoteArgs hvs'
      dsimp only [CodeAtStack] at hcode; rw [emitStack, ← hdep] at hcode
      rw [sizeStack] at hhi
      have hlenRet := emitRet_length vs.length vs'
      have hsim := simCont_emitRet hwfr h65 s vs vs' (vals dargs) hcode hlo (by omega)
        hrel hdepLe hflen hrc hrcLen hev
      exact ⟨vals dargs, s.mem, hRet (vals dargs) m_cur s.mem hwp hmem, hsim⟩
  | .exit f args, _, _, _, _, _, _, _, vs, ls_d, _,
      m_cur, _, hX, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwp => by
    dsimp only [denote] at hwp
    cases hargs : denoteArgs vs args with
    | none => rw [hargs] at hwp; exact False.elim hwp
    | some dargs =>
      rw [hargs] at hwp; dsimp only [wp] at hwp
      exact False.elim (hX f _ (vals dargs) m_cur hwp)
  | .hlt, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwp =>
    False.elim hwp
  | .group (sig := sig) bodies k, frameBase, spCur, R_frame, Q, X, RetGoal, stk0, vs, ls_d,
      ctx, m_cur, s, hX, hRet, hbud, hfbHi, hfb16, hsum, hmax, hrc, hrcLen, hstk, hlo, hhi, hdep,
      hdepLe, hflen, hrel, hmem, hlbl, hfnt, hct, hcode, hsup, hctIn, hwp => by
    dsimp only [denote, wp] at hwp
    simp only [tflatFiStackSupported, Bool.and_eq_true] at hsup
    rw [tflatStackCallTablesIn] at hctIn
    dsimp only [tflatMaxStackBytes] at hmax
    have hmaxB := Nat.le_trans (Nat.le_max_left _ _) hmax
    have hmaxK := Nat.le_trans (Nat.le_max_right _ _) hmax
    rw [sizeStack] at hhi; dsimp only [Ctx.toDepth] at hhi
    let ctx' := groupInnerCtxStack s.pc ctx bodies k
    have hto := groupInnerCtxStack_toDepth s.pc ctx bodies k
    let dctx' := ctx'.toDepth
    have hdctxEq : dctx' =
        { depth := ctx.depth,
          lbls := pushGroupDepths ctx.depth sig (ctx.lbls.map (·.savedDepth)) } := hto
    have ⟨hcK, hcBlocks⟩ := codeAtStack_group hcode
    let startPc := s.pc + sizeStack dctx' k
    have hhi' : startPc + sizeBlocksStack dctx' bodies ≤
        info.entry.toNat + info.codeLen.toNat := by
      dsimp only [startPc]; rw [hdctxEq]; omega
    let Js := mkGroupJs P info spLo frameBase slab spCur R_frame RetGoal stk0 vs dctx'
      bodies startPc
    have hlbl' : StackLblRel P info spLo frameBase slab spCur R_frame RetGoal stk0 vs
        (pushTup Js ls_d) ctx'.lbls := by
      have hpApp := pushTup_append Js ls_d
      have hcApp : ctx'.lbls =
          collectGroupLblsStack dctx' vs.length bodies startPc [] ++ ctx.lbls := by
        dsimp only [ctx', groupInnerCtxStack, startPc]
        rw [hdctxEq, hdep]
        exact collectGroupLblsStack_append _ ctx.depth bodies _ ctx.lbls
      have hlen1 : (pushTup Js []).length = sig.length :=
        pushTup_mkGroupJs_length P info spLo frameBase slab spCur R_frame
          RetGoal stk0 vs dctx' bodies startPc
      have hlen2 : (collectGroupLblsStack dctx' vs.length bodies startPc []).length =
          sig.length := by
        simpa using collectGroupLblsStack_length dctx' vs.length bodies startPc []
      rw [hpApp, hcApp]
      refine ⟨by rw [List.length_append, List.length_append, hlen1, hlen2, hlbl.1], fun j hj => ?_⟩
      rw [List.length_append, hlen1] at hj
      by_cases hlt : j < sig.length
      · obtain ⟨ent, lbl, hg1, hg2, hok⟩ := mkGroupJs_lblRel_prefix P info spLo frameBase slab
          spCur R_frame RetGoal stk0 vs dctx' bodies startPc (by dsimp only [startPc]; omega)
          hhi' j hlt
        exact ⟨ent, lbl,
          by rw [List.getElem?_append_left (by rw [hlen1]; exact hlt)]; exact hg1,
          by rw [List.getElem?_append_left (by rw [hlen2]; exact hlt)]; exact hg2, hok⟩
      · obtain ⟨ent, lbl, hg1, hg2, hok⟩ := hlbl.2 (j - sig.length) (by omega)
        exact ⟨ent, lbl,
          by rw [List.getElem?_append_right (by rw [hlen1]; omega), hlen1]; exact hg1,
          by rw [List.getElem?_append_right (by rw [hlen2]; omega), hlen2]; exact hg2, hok⟩
    have hclosed : Closed Γ_sub Q X (denoteB Val Cont bodies vs (pushTup Js ls_d)) Js :=
      tblocksStack_closed hc hfns hslab hslab32 hwfr h32 h65 hEnv bodies
        frameBase spCur R_frame Q X RetGoal stk0 vs (pushTup Js ls_d) ctx' startPc
        hX hRet hbud hfbHi hfb16 hsum hmaxB hrcLen (by dsimp only [startPc]; omega)
        hhi' hdep hdepLe hlbl' hfnt hct hcBlocks hsup.1 hctIn.1 rfl
    exact tflatStack_simCont hc hfns hslab hslab32 hwfr h32 h65 hEnv k frameBase spCur R_frame
      Q X RetGoal stk0 vs (pushTup Js ls_d) ctx' m_cur s hX hRet hbud hfbHi hfb16 hsum hmaxK
      hrc hrcLen hstk hlo (by dsimp only [startPc, dctx'] at hhi'; omega) hdep hdepLe hflen hrel
      hmem hlbl' hfnt hct hcK hsup.2 hctIn.2 (hwp Js hclosed)

private theorem tblocksStack_closed {M : Module} {spInit : UInt64} {P : Prog}
    (hc : compileStack M spInit = .ok P)
    {Γ_sub : Env} {fnIdx : Nat} {info : FnInfo} {slab spLo : Nat}
    (hfns : P.fns[fnIdx]? = some info)
    (hslab : P.fnStackBytes[fnIdx]? = some (UInt32.ofNat slab))
    (hslab32 : slab < 2 ^ 32)
    (hwfr : wfRange P.code P.fns info info.entry.toNat info.codeLen.toNat = true)
    (h32 : info.entry.toNat + info.codeLen.toNat < 2 ^ 32)
    (h65 : info.numSlots.toNat < 65536)
    (hEnv : EnvStackSound P M spLo spInit Γ_sub fnIdx) {rs : List Ty} :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
    (frameBase spCur : Nat) →
    (R_frame : Mem 64 → Prop) →
    (Q : Post rs) → (X : XPost) →
    (RetGoal : Tup Val rs → Mem 64 → Prop) →
    (stk0 : List AVM.SavedFrame) →
    (vs : List ((t : Ty) × Val t)) →
    (ls_d' : List ((ts : List Ty) × Cont ts)) →
    (ctx' : Ctx) → (curPc : Nat) →
    (∀ g cs xs m', X g cs xs m' → False) →
    (∀ r m_c m_f, Q r m_c → FrameMemInv spLo frameBase slab spCur R_frame m_c m_f →
      RetGoal r m_f) →
    spLo + prefixStackBytes P.fnStackBytes fnIdx ≤ frameBase →
    frameBase + slab ≤ spInit.toNat →
    frameBase % 16 = 0 →
    slab + sumStackBytesNat P.fns P.fnStackBytes (stk0.map (·.pc)) = spInit.toNat - frameBase →
    tblocksMaxStackBytes spCur bodies ≤ slab →
    info.retCount.toNat = rs.length →
    info.entry.toNat ≤ curPc →
    curPc + sizeBlocksStack ctx'.toDepth bodies ≤ info.entry.toNat + info.codeLen.toNat →
    vs.length = ctx'.depth →
    vs.length ≤ info.numSlots.toNat →
    StackLblRel P info spLo frameBase slab spCur R_frame RetGoal stk0 vs ls_d' ctx'.lbls →
    ctx'.fnTable = (M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)) →
    ctx'.ctTable = collectFnsCallTablesStack (M.fns.map fnToTFlatFn) →
    CodeSliceAt P.code curPc (emitBlocksStack curPc ctx' spCur bodies) →
    tblocksFiStackSupported (M.fns.map Fn.sig) bodies = true →
    tblocksStackCallTablesIn ctx'.ctTable bodies →
    ∀ {Js_cur : Tup Cont sig},
      Js_cur = mkGroupJs P info spLo frameBase slab spCur R_frame RetGoal stk0 vs
        ctx'.toDepth bodies curPc →
      Closed Γ_sub Q X (denoteB Val Cont bodies vs ls_d') Js_cur
  | [], .nil, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, rfl => trivial
  | ts :: _, .cons b bs, frameBase, spCur, R_frame, Q, X, RetGoal, stk0, vs, ls_d', ctx',
      curPc, hX, hRet, hbud, hfbHi, hfb16, hsum, hmaxB, hrcLen, hlo, hhi, hdep, hdepLe, hlbl',
      hfnt, hct, hcBlocks, hsup, hctIn, _, rfl => by
    rw [emitBlocksStack] at hcBlocks
    have hcB : CodeAtStack P curPc (ctx'.pushDepth ts.length) spCur b :=
      codeSliceAt_append_left hcBlocks
    have hcBs := codeSliceAt_append_right hcBlocks
    rw [emitStack_length, ctx_pushDepth_toDepth] at hcBs
    rw [sizeBlocksStack] at hhi
    simp only [tblocksFiStackSupported, Bool.and_eq_true] at hsup
    rw [tblocksStackCallTablesIn] at hctIn
    dsimp only [tblocksMaxStackBytes] at hmaxB
    have hmaxHead := Nat.le_trans (Nat.le_max_left _ _) hmaxB
    have hmaxTail := Nat.le_trans (Nat.le_max_right _ _) hmaxB
    dsimp only [denoteB, Closed, mkGroupJs]
    refine ⟨?_,
      tblocksStack_closed hc hfns hslab hslab32 hwfr h32 h65 hEnv bs frameBase spCur R_frame
        Q X RetGoal stk0 vs ls_d' ctx' (curPc + sizeStack (ctx'.toDepth.pushDepth ts.length) b)
        hX hRet hbud hfbHi hfb16 hsum hmaxTail hrcLen (by omega) (by omega) hdep hdepLe hlbl'
        hfnt hct hcBs hsup.2 hctIn.2 rfl⟩
    intro vargs m_jmp hwpB s_jmp hpcJ hrcJ hstkJ hflenJ hrelJ hmemJ
    have hcB' : CodeAtStack P s_jmp.pc (ctx'.pushDepth ts.length) spCur b := by
      rw [hpcJ]; exact hcB
    have hdepTsLe : (pushTup vargs vs).length ≤ info.numSlots.toNat := hflenJ ▸ hrelJ.len_le
    exact tflatStack_simCont hc hfns hslab hslab32 hwfr h32 h65 hEnv b frameBase spCur R_frame
      Q X RetGoal stk0 (pushTup vargs vs) ls_d' (ctx'.pushDepth ts.length) m_jmp s_jmp
      hX hRet hbud hfbHi hfb16 hsum hmaxHead hrcJ hrcLen hstkJ
      (by rw [hpcJ]; exact hlo)
      (by rw [hpcJ, ctx_pushDepth_toDepth]; omega)
      (by dsimp only [Ctx.pushDepth]; rw [pushTup_length]; omega)
      hdepTsLe hflenJ hrelJ hmemJ (stackLblRel_pushTup vargs hlbl')
      hfnt hct hcB' hsup.1 hctIn.1 hwpB
end

/-! ## 4. Whole-Function & Callee-First Acyclic Module Closure (`compileStack_sound`) -/

private theorem fnStack_sim_of_env {M : Module} {spInit : UInt64} {P : Prog}
    (hc : compileStack M spInit = .ok P)
    {Γ_sub : Env} {fnIdx : Nat} {fn : Fn} {info : FnInfo} {spLo : Nat}
    (hfnMem : fn ∈ M.fns) (hfnIdx : M.fns[fnIdx]? = some fn)
    (hfns : P.fns[fnIdx]? = some info)
    (hEnv : EnvStackSound P M spLo spInit Γ_sub fnIdx)
    {vargs : Tup Val fn.as} {m_cur : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hX : ∀ g cs xs m', X g cs xs m' → False)
    (hwp : wp Γ_sub Q X (denote Val Cont (reifyFunc fn.body) (pushTup vargs []) []) m_cur)
    {callerBase : Nat} {R_caller : Mem 64 → Prop} {s_callee : AVM.State}
    (hbud : spLo + prefixStackBytes P.fnStackBytes (fnIdx + 1) ≤ callerBase)
    (hcbHi : callerBase ≤ spInit.toNat) (hcb16 : callerBase % 16 = 0)
    (hsum : sumStackBytesNat P.fns P.fnStackBytes (s_callee.stk.map (·.pc)) =
      spInit.toNat - callerBase)
    (hpc : s_callee.pc = info.entry.toNat)
    (hframe : s_callee.frame = AVM.initFrame info.numSlots.toNat (encTup vargs))
    (hrc : s_callee.retCount = info.retCount.toNat)
    (hmem : (Eq m_cur ⋆ region (BitVec.ofNat 64 spLo) (callerBase - spLo) ⋆ R_caller)
      s_callee.mem) :
    ∃ (rets : Tup Val fn.rs) (m_ret m_end : Mem 64),
      Q rets m_ret ∧
      (Eq m_ret ⋆ region (BitVec.ofNat 64 spLo) (callerBase - spLo) ⋆ R_caller) m_end ∧
      SimCont P s_callee rets m_end := by
  rcases compileStack_fn_info hc hfnMem with
    ⟨idx', info', hfnIdx', hpfns', _, _, hslab, hslab32, _, _, _, _, _, hsupFn,
      hcodeLenEq, _, h32, harEq, hrcEq, harLe, h65, hcode⟩
  have hidxEq : fnIdx = idx' := nodup_getElem?_inj (compileStack_namesNodup hc)
    (by rw [List.getElem?_map, hfnIdx]; rfl) (by rw [List.getElem?_map, hfnIdx']; rfl)
  subst idx'
  have hinfoEq : info' = info := Option.some.inj (hpfns'.symm.trans hfns)
  subst info'
  let slab := fnStackSlabBytes (reifyFunc fn.body)
  have hslabGd : (P.fnStackBytes.getD fnIdx 0).toNat = slab := by
    rw [Array.getD_eq_getD_getElem?, hslab]; dsimp only [Option.getD]
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hslab32]
  have hbudPref : spLo + (prefixStackBytes P.fnStackBytes fnIdx + slab) ≤ callerBase := by
    simpa only [prefixStackBytes, hslabGd] using hbud
  let calleeBase := callerBase - slab
  have hcbMod16 : calleeBase % 16 = 0 := by
    have hd1 : 16 ∣ callerBase := Nat.dvd_of_mod_eq_zero hcb16
    have hd2 : 16 ∣ slab := Nat.dvd_of_mod_eq_zero (fnStackSlabBytes_mod16 _)
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_sub hd1 hd2)
  have hsp64 : spInit.toNat < 2 ^ 64 := spInit.toBitVec.isLt
  have hregSplit : region (BitVec.ofNat 64 spLo) (callerBase - spLo) =
      (region (BitVec.ofNat 64 spLo) (calleeBase - spLo) ⋆
        region (BitVec.ofNat 64 calleeBase) slab) := by
    rw [show callerBase - spLo = (calleeBase - spLo) + slab by omega,
      region_split_at spLo (calleeBase - spLo) slab (by omega),
      show spLo + (calleeBase - spLo) = calleeBase by omega]
  have hmemEntry : FrameMemInv spLo calleeBase slab 0 R_caller m_cur s_callee.mem := by
    unfold FrameMemInv
    rw [Nat.add_zero, Nat.sub_zero]
    rw [hregSplit] at hmem
    exact sep_cast hmem (by ac_rfl)
  let RetGoal : Tup Val fn.rs → Mem 64 → Prop := fun r m_s =>
    ∃ m_ret, Q r m_ret ∧
      (Eq m_ret ⋆ region (BitVec.ofNat 64 spLo) (callerBase - spLo) ⋆ R_caller) m_s
  have hwfr := wfRange_of_prog_wf_s (compileStack_wf hc) hfns
  let ctx0 : Ctx :=
    { depth := fn.as.length, lbls := [],
      fnTable := M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs),
      ctTable := collectFnsCallTablesStack (M.fns.map fnToTFlatFn) }
  obtain ⟨rets, m_end, ⟨m_ret, hQ, hmEnd⟩, hsim⟩ :=
    tflatStack_simCont hc hfns hslab hslab32 hwfr h32 h65 hEnv (reifyFunc fn.body)
      calleeBase 0 R_caller Q X RetGoal s_callee.stk (pushTup vargs []) [] ctx0 m_cur s_callee
      hX (fun r m_c m_f hQr hinvF => by
        unfold FrameMemInv at hinvF
        rw [Nat.add_zero, Nat.sub_zero] at hinvF
        refine ⟨m_c, hQr, ?_⟩
        rw [hregSplit]; exact sep_cast hinvF (by ac_rfl))
      (by omega) (by omega) hcbMod16 (by omega) (fnStackSlabBytes_ge _)
      hrc hrcEq rfl (by omega) (by rw [hpc, hcodeLenEq]; exact Nat.le_refl _)
      (by simp [ctx0, pushTup_length])
      (by simp only [pushTup_length, List.length_nil]; omega)
      (by rw [hframe, initFrame_length])
      (by rw [hframe]; exact envRel_initFrame vargs (by omega) h65)
      hmemEntry ⟨rfl, fun _ hj => by simp at hj⟩ rfl rfl (by rw [hpc]; exact hcode)
      hsupFn (collectFnsCallTablesStack_in hfnMem) hwp
  exact ⟨rets, m_ret, m_end, hQ, hmEnd, hsim⟩

private theorem envStackSound_take {Γ : Env} {M : Module} {spInit : UInt64} {P : Prog}
    (hM : ModuleOk Γ M) (hext : M.externs = []) (hc : compileStack M spInit = .ok P)
    (spLo : Nat) :
    ∀ n : Nat,
      EnvStackSound P M spLo spInit
        (Env.restrict (Env.ofModule M Γ) ((M.fns.take n).map Fn.sig)) n
  | 0 => fun _ _ _ _ _ _ _ h _ => by simp [Env.restrict] at h
  | n + 1 => by
    by_cases hlt : n < M.fns.length
    · have ih := envStackSound_take hM hext hc spLo n
      intro f as bs xs m_cur PostC ExC ⟨hmem, hΓ⟩ hExFalse
      have htake : M.fns.take (n + 1) = M.fns.take n ++ [M.fns[n]] :=
        List.take_succ_eq_append_getElem hlt
      rw [htake, List.map_append, List.map_singleton, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hp | hcur
      · obtain ⟨cIdx, fn, cInfo, ha, hb, hnm, hcLt, hfnI, hpI, hrun⟩ :=
          ih f as bs xs m_cur PostC ExC ⟨hp, hΓ⟩ hExFalse
        refine ⟨cIdx, fn, cInfo, ha, hb, hnm, Nat.lt_succ_of_lt hcLt, hfnI, hpI, ?_⟩
        intro callerBase R_caller s_callee hbud
        exact hrun callerBase R_caller s_callee
          (Nat.le_trans (Nat.add_le_add_left
            (prefixStackBytes_mono P.fnStackBytes (Nat.le_succ n)) spLo) hbud)
      · let fn := M.fns[n]
        have hfnMem : fn ∈ M.fns := List.getElem_mem hlt
        have hfnIdx : M.fns[n]? = some fn := List.getElem?_eq_getElem hlt
        have hsplit : M.fns = M.fns.take n ++ fn :: M.fns.drop (n + 1) := by
          rw [← List.drop_eq_getElem_cons hlt, List.take_append_drop]
        have hfEq : fn.name = f := (congrArg (·.1) hcur).symm
        have ha : fn.as = as := (congrArg (·.2.1) hcur).symm
        have hb : fn.rs = bs := (congrArg (·.2.2) hcur).symm
        rcases compileStack_fn_info hc hfnMem with ⟨idx', cInfo, hfnIdx', hpI, _⟩
        have hidxEq : n = idx' := nodup_getElem?_inj (compileStack_namesNodup hc)
          (by rw [List.getElem?_map, hfnIdx]; rfl) (by rw [List.getElem?_map, hfnIdx']; rfl)
        subst idx'
        refine ⟨n, fn, cInfo, ha, hb, hfEq, Nat.lt_succ_self n, hfnIdx, hpI, ?_⟩
        subst hfEq; subst ha; subst hb
        intro callerBase R_caller s_callee hbud hcbHi hcb16 hsum hpc hframe hrc hmemM
        have hwpR := hM.wp_restrict hsplit hΓ.2
        rw [hext, List.map_nil, List.append_nil] at hwpR
        have hwpMono := Func.spec_env_mono (Γ' := Env.restrict (Env.ofModule M Γ)
          ((M.fns.take n).map Fn.sig)) (fun g cs ds ys m' Q' X' ⟨hg1, hg2⟩ => by
            obtain ⟨fn', hfn', hsig⟩ := List.mem_map.mp hg1
            refine ⟨hg1, List.mem_append_left _ (List.mem_map.mpr
              ⟨fn', List.mem_of_mem_take hfn', hsig⟩), hg2⟩) hwpR
        have hwfFn := (hM.fnsOk _ _ _ hsplit).1
        have hrenorm := Func.renorm_spec hwfFn hwpMono
        dsimp only [Func.wp, Func.renorm, denoteFunc] at hrenorm
        exact fnStack_sim_of_env hc hfnMem hfnIdx hpI ih hExFalse hrenorm
          hbud hcbHi hcb16 hsum hpc hframe hrc hmemM
    · intro f as bs xs m_cur PostC ExC ⟨hmem, hΓ⟩ hExFalse
      have htake : M.fns.take (n + 1) = M.fns.take n := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      rw [htake] at hmem
      obtain ⟨cIdx, fn, cInfo, ha, hb, hnm, hcLt, hfnI, hpI, hrun⟩ :=
        envStackSound_take hM hext hc spLo n f as bs xs m_cur PostC ExC ⟨hmem, hΓ⟩ hExFalse
      refine ⟨cIdx, fn, cInfo, ha, hb, hnm, Nat.lt_succ_of_lt hcLt, hfnI, hpI, ?_⟩
      intro callerBase R_caller s_callee hbud
      exact hrun callerBase R_caller s_callee
        (Nat.le_trans (Nat.add_le_add_left
          (prefixStackBytes_mono P.fnStackBytes (Nat.le_succ n)) spLo) hbud)

/-- **Fuel-Free Total `AVM` Soundness for `compileStack` (`<= std3`):**
For any closed acyclic `ModuleOk Γ M` (`M.externs = []`), `fn ∈ M.fns`, and
`compileStack M spInit = .ok P`, if `m_full` separates logical heap `m_heap` from a linear guest
stack arena `[spLo, spInit.toNat)` of size `≥ P.totalStackBytes`, then any `Func.wp` with
`X := False` halts in `AVM.run` without trapping and returns `(encTup rets, m_full')` preserving
the disjoint stack arena and satisfying `Q rets m_heap'`. -/
public theorem compileStack_sound {Γ : Env} {M : Module} {spInit : UInt64} {P : Prog}
    (hM : ModuleOk Γ M) (hext : M.externs = []) (hc : compileStack M spInit = .ok P)
    {fn : Fn} (hfn : fn ∈ M.fns) {args : Tup Val fn.as}
    {spLo : Nat} {m_heap m_full : Mem 64} {Q : Post fn.rs}
    (hbud : spLo + P.totalStackBytes ≤ spInit.toNat)
    (hmem : (Eq m_heap ⋆ region (BitVec.ofNat 64 spLo) (spInit.toNat - spLo)) m_full)
    (hwp : Func.wp (Env.ofModule M Γ) fn.body args m_heap Q (fun _ _ _ _ => False)) :
    ∃ (steps : Nat) (rets : Tup Val fn.rs) (m_heap' m_full' : Mem 64),
      AVM.run P steps (AVM.init P fn.name (encTup args) m_full) = .done (encTup rets) m_full' ∧
      (Eq m_heap' ⋆ region (BitVec.ofNat 64 spLo) (spInit.toNat - spLo)) m_full' ∧
      Q rets m_heap' := by
  have hneFns : M.fns ≠ [] := fun hem => by rw [hem] at hfn; cases hfn
  have hszSb : P.fnStackBytes.size = M.fns.length :=
    (compileStack_stackActive hc hneFns).2.trans (compileStack_meta_aux_len hc)
  have hsp16 : spInit.toNat % 16 = 0 := (compileStack_spInit hc).2
  rcases compileStack_fn_info hc hfn with ⟨fnIdx, info, hfnIdx, hpfns, _, hfind, _⟩
  have hfnLt : fnIdx < M.fns.length :=
    Nat.lt_of_not_ge (fun hge => by rw [List.getElem?_eq_none hge] at hfnIdx; cases hfnIdx)
  have hfnEqAt : M.fns[fnIdx]'hfnLt = fn := by
    rw [List.getElem?_eq_getElem hfnLt] at hfnIdx; exact Option.some.inj hfnIdx
  have hsplit : M.fns = M.fns.take fnIdx ++ fn :: M.fns.drop (fnIdx + 1) := by
    rw [← hfnEqAt, ← List.drop_eq_getElem_cons hfnLt, List.take_append_drop]
  have ⟨hwfFn, hcallsFn, _⟩ := hM.fnsOk _ fn _ hsplit
  rw [hext, List.map_nil, List.append_nil] at hcallsFn
  have hwpRestr : Func.wp
      (Env.restrict (Env.ofModule M Γ) ((M.fns.take fnIdx).map Fn.sig))
      fn.body args m_heap Q (fun _ _ _ _ => False) :=
    wp_env_agree_of_callsOk
      (hwfFn Val (fun _ => Unit) Cont (fun _ => Unit) args (Tup.units fn.as))
      hcallsFn (fun _ _ _ hm _ _ _ _ hg => ⟨hm, hg⟩) m_heap hwp
  have hrenorm := Func.renorm_spec hwfFn hwpRestr
  dsimp only [Func.wp, Func.renorm, denoteFunc] at hrenorm
  have hEnvSub := envStackSound_take hM hext hc spLo fnIdx
  let s0 := AVM.init P fn.name (encTup args) m_full
  have hs0 : s0 =
      { pc := info.entry.toNat,
        frame := AVM.initFrame info.numSlots.toNat (encTup args),
        retCount := info.retCount.toNat,
        mem := m_full,
        stk := [] } := by
    dsimp only [s0, AVM.init]; rw [hfind]; dsimp only; rw [hpfns]
  have hbudFn : spLo + prefixStackBytes P.fnStackBytes (fnIdx + 1) ≤ spInit.toNat := by
    have hle : prefixStackBytes P.fnStackBytes (fnIdx + 1) ≤ P.totalStackBytes := by
      dsimp only [Prog.totalStackBytes]; rw [hszSb]
      exact prefixStackBytes_mono P.fnStackBytes (by omega)
    omega
  have hmemEmp :
      (Eq m_heap ⋆ region (BitVec.ofNat 64 spLo) (spInit.toNat - spLo) ⋆ emp) s0.mem := by
    rw [hs0]; dsimp only; rwa [sep_emp]
  obtain ⟨rets, m_heap', m_full', hQ, hmOut, hsim⟩ :=
    fnStack_sim_of_env hc hfn hfnIdx hpfns hEnvSub (fun _ _ _ _ hf => hf) hrenorm
      hbudFn (Nat.le_refl _) hsp16 (by rw [hs0]; dsimp only [List.map, sumStackBytesNat]; omega)
      (by rw [hs0]) (by rw [hs0]) (by rw [hs0]) hmemEmp
  rw [sep_emp] at hmOut
  obtain ⟨steps, hrun⟩ := simCont_done_of_nil (by rw [hs0]) hsim
  exact ⟨steps, rets, m_heap', m_full', hrun, hmOut, hQ⟩

/-! ## 5. Optimized Pipeline (`slotAlloc` + `fuse`) & `Pack64VM.runPackedSafe` Bridge -/

/-- Empty-heap witness: any raw `ByteArray` `mem0` of size `spInit.toNat` separates `∅` from
the guest stack arena `[0, spInit.toNat)`. -/
public theorem empty_heap_stack_region (mem0 : ByteArray) (spInit : UInt64)
    (heq : mem0.size = spInit.toNat) :
    (Eq (∅ : Mem 64) ⋆ region 0#64 spInit.toNat) (mem0.data.toList.At 0#64) := by
  rw [eq_empty_eq_emp, emp_sep]
  refine ⟨mem0.data.toList, ?_, rfl⟩
  simpa using heq

/-- Fuel-free `VM.SafeHalts` and `VM.runSafe` refinement after `compileStack |> slotAlloc |> fuse`.
-/
public theorem compileStack_opt_vm_sound {Γ : Env} {M : Module} {spInit : UInt64} {P : Prog}
    (hM : ModuleOk Γ M) (hext : M.externs = []) (hc : compileStack M spInit = .ok P)
    {fn : Fn} (hfn : fn ∈ M.fns) (args : Tup Val fn.as)
    (mem0 : ByteArray) (hmemSz : mem0.size < USize.size)
    {spLo : Nat} {m_heap : Mem 64} {Q : Post fn.rs}
    (hbud : spLo + P.totalStackBytes ≤ spInit.toNat)
    (hmem : (Eq m_heap ⋆ region (BitVec.ofNat 64 spLo) (spInit.toNat - spLo))
      (mem0.data.toList.At 0#64))
    (hwp : Func.wp (Env.ofModule M Γ) fn.body args m_heap Q (fun _ _ _ _ => False)) :
    let P_opt := fuse (slotAlloc P)
    let entryIdx := (P_opt.findFn fn.name).getD 0
    let entryInfo := P_opt.fns[entryIdx]?.getD default
    let s0 := initVMState entryInfo (encTup args) mem0
    ∃ (hs : VM.SafeHalts P_opt s0) (rets : Tup Val fn.rs) (m_heap' m_full' : Mem 64),
      let res := VM.runSafe P_opt s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs
      res.1 = encTup rets ∧
      res.2.size = mem0.size ∧
      MemRefines res.2 m_full' ∧
      (Eq m_heap' ⋆ region (BitVec.ofNat 64 spLo) (spInit.toNat - spLo)) m_full' ∧
      Q rets m_heap' := by
  obtain ⟨steps, rets, m_heap', m_full', hrun, hmOut, hQ⟩ :=
    compileStack_sound hM hext hc hfn hbud hmem hwp
  have hwfP := compileStack_wf hc
  have hclP := compileStack_closed hc
  have hwfSa := slotAlloc_wf P hwfP
  have hclSa := slotAlloc_closed P hclP
  have hwfOpt := fuse_wf (slotAlloc P) hwfSa
  have hclOpt := fuse_closed (slotAlloc P) hclSa
  obtain ⟨stepsSa, hrunSa⟩ := slotAlloc_avm_sim hwfP hrun
  obtain ⟨stepsOpt, hrunOpt⟩ := fuse_sound hwfSa hrunSa
  rcases compileStack_fn_info hc hfn with
    ⟨idx, info, _, hpfns, _, hfind, _, _, _, _, _, _, _, _, _, _, _, harEq, _⟩
  obtain ⟨hfindSa, hinfoSa, harSa, _⟩ := slotAlloc_fn_spec P fn.name hfind hpfns
  obtain ⟨hfindOpt, hinfoOpt, harOpt, _, _⟩ := fuse_fn_spec (slotAlloc P) fn.name hfindSa hinfoSa
  let P_opt := fuse (slotAlloc P)
  let entryIdx := (P_opt.findFn fn.name).getD 0
  let entryInfo := P_opt.fns[entryIdx]?.getD default
  have hidxEq : entryIdx = idx := by dsimp only [entryIdx, P_opt]; simp [hfindOpt]
  have hfindOpt' : P_opt.findFn fn.name = some entryIdx := by
    rw [hidxEq]; exact hfindOpt
  have hentryOpt' : P_opt.fns[entryIdx]? = some entryInfo := by
    dsimp only [entryInfo, P_opt]; rw [hidxEq]; exact hinfoOpt
  have harOptEq : entryInfo.arity.toNat = fn.as.length := by
    have h1 : entryInfo = (fuse (slotAlloc P)).fns[idx]?.getD default := by
      dsimp only [entryInfo, P_opt]; rw [hidxEq]
    rw [h1, harOpt, harSa, harEq]
  have hargsLen : (encTup args).length ≤ entryInfo.arity.toNat := by
    rw [encTup_length, harOptEq]; exact Nat.le_refl _
  have hrel0 := stateRel_of_init hwfOpt hclOpt hfindOpt' hentryOpt' hargsLen hmemSz
    (byteArray_refines_at0 mem0 hmemSz)
  obtain ⟨hs, hrsEq, hrefOut⟩ := vm_refines hwfOpt hrel0 hrunOpt
  let s0 := initVMState entryInfo (encTup args) mem0
  have hszOut : (VM.runSafe P_opt s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs).2.size =
      mem0.size := runSafe_mem_size hs
  exact ⟨hs, rets, m_heap', m_full', hrsEq, hszOut, hrefOut, hmOut, hQ⟩

/-- **End-to-End Fuel-Free `Pack64VM.runPackedSafe` Soundness for `Expr.stackalloc` (`<= std3`):**
For any closed acyclic `ModuleOk Γ M` (`M.externs = []`), `compileStack M spInit = .ok P`,
`P_opt := fuse (slotAlloc P)`, and `checkPacked P_opt pp = true`, executing `Pack64VM.runPackedSafe`
(opcode `132` + `CallBank.sp`) on `mem0` (`mem0.size < 2^40`, `mem0.size < USize.size`) terminates
without trapping and returns `(encTup rets, memOut)` refining `m_full'` with `Q rets m_heap'`. -/
public theorem compileStack_pack64_sound {Γ : Env} {M : Module} {spInit : UInt64} {P : Prog}
    (hM : ModuleOk Γ M) (hext : M.externs = []) (hc : compileStack M spInit = .ok P)
    {fn : Fn} (hfn : fn ∈ M.fns) (args : Tup Val fn.as)
    (mem0 : ByteArray) (hmemSz : mem0.size < USize.size)
    (hlt40 : mem0.size.toUInt64 < (0x10000000000 : UInt64))
    (pp : PackedProg) (hchk : checkPacked (fuse (slotAlloc P)) pp = true)
    {spLo : Nat} {m_heap : Mem 64} {Q : Post fn.rs}
    (hbud : spLo + P.totalStackBytes ≤ spInit.toNat)
    (hmem : (Eq m_heap ⋆ region (BitVec.ofNat 64 spLo) (spInit.toNat - spLo))
      (mem0.data.toList.At 0#64))
    (hwp : Func.wp (Env.ofModule M Γ) fn.body args m_heap Q (fun _ _ _ _ => False)) :
    let P_opt := fuse (slotAlloc P)
    let entryIdx := (P_opt.findFn fn.name).getD 0
    let entryInfo := P_opt.fns[entryIdx]?.getD default
    let s0 := initVMState entryInfo (encTup args) mem0
    ∃ (hs : VM.SafeHalts P_opt s0) (rets : Tup Val fn.rs) (m_heap' m_full' : Mem 64),
      let res := runPackedSafe P_opt pp hchk s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs
      res.1 = encTup rets ∧
      res.2.size = mem0.size ∧
      MemRefines res.2 m_full' ∧
      (Eq m_heap' ⋆ region (BitVec.ofNat 64 spLo) (spInit.toNat - spLo)) m_full' ∧
      Q rets m_heap' := by
  obtain ⟨hs, rets, m_heap', m_full', hrs, hsz, href, hmOut, hQ⟩ :=
    compileStack_opt_vm_sound hM hext hc hfn args mem0 hmemSz hbud hmem hwp
  let P_opt := fuse (slotAlloc P)
  let entryIdx := (P_opt.findFn fn.name).getD 0
  let entryInfo := P_opt.fns[entryIdx]?.getD default
  let s0 := initVMState entryInfo (encTup args) mem0
  have heqPack := runPackedSafe_eq_runSafe_u64 P_opt pp hchk
    s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs hlt40
  refine ⟨hs, rets, m_heap', m_full', ?_, ?_, ?_, hmOut, hQ⟩
  · rw [heqPack]; exact hrs
  · rw [heqPack]; exact hsz
  · rw [heqPack]; exact href

/-! ## 6. Total `<= std3` Proof-Carrying `Pack64VM` Runner (`VM.checkSafeHalts`, `execPack64Stack`)
-/

private def checkSliceOk (hi : ByteArray) (base count : UInt16) :
    Option (PLift (Frame.SliceOk hi base count)) :=
  if h1 : base.toNat + count.toNat ≤ 65536 then
    if h2 : (base.toNat + count.toNat) * 8 ≤ hi.size then
      some ⟨⟨h1, fun i hiLt => by omega⟩⟩
    else none
  else none

private def checkInstrSafe (P : Prog) (s : VM.State) (hhi : s.hi.size < USize.size)
    (ins : Instr) : Option (PLift (VM.InstrSafe P s ins)) :=
  let ok1 (a : Slot) : Option (PLift (Frame.SlotOk s.hi a)) :=
    if h : a.toNat * 8 + 7 < s.hi.size then some ⟨h⟩ else none
  let ok2 (a b : Slot) : Option (PLift (Frame.SlotOk s.hi a ∧ Frame.SlotOk s.hi b)) :=
    match ok1 a, ok1 b with
    | some ⟨ha⟩, some ⟨hb⟩ => some ⟨⟨ha, hb⟩⟩
    | _, _ => none
  let ok3 (a b c : Slot) :
      Option (PLift (Frame.SlotOk s.hi a ∧ Frame.SlotOk s.hi b ∧ Frame.SlotOk s.hi c)) :=
    match ok1 a, ok2 b c with
    | some ⟨ha⟩, some ⟨hbc⟩ => some ⟨⟨ha, hbc⟩⟩
    | _, _ => none
  let ok4 (a b c d : Slot) : Option (PLift
      (Frame.SlotOk s.hi a ∧ Frame.SlotOk s.hi b ∧ Frame.SlotOk s.hi c ∧ Frame.SlotOk s.hi d)) :=
    match ok1 a, ok3 b c d with
    | some ⟨ha⟩, some ⟨hbcd⟩ => some ⟨⟨ha, hbcd⟩⟩
    | _, _ => none
  let ok5 (a b c d e : Slot) : Option (PLift (Frame.SlotOk s.hi a ∧ Frame.SlotOk s.hi b ∧
      Frame.SlotOk s.hi c ∧ Frame.SlotOk s.hi d ∧ Frame.SlotOk s.hi e)) :=
    match ok1 a, ok4 b c d e with
    | some ⟨ha⟩, some ⟨hbcde⟩ => some ⟨⟨ha, hbcde⟩⟩
    | _, _ => none
  match ins with
  | .addM d a b _ | .subM d a b _ | .mulM d a b _
  | .and d a b | .or d a b | .xor d a b
  | .shlM d a b _ _ | .lshr d a b _ | .ashr d a b _ _
  | .rotl d a b _ _ | .rotr d a b _ _
  | .cmp _ d a b _ | .udiv0 d a b | .sdiv0 d a b _ _ => ok3 d a b
  | .negM d a _ | .notM d a _ | .addI d a _ _ | .subI d a _ _ | .mulI d a _ _
  | .andI d a _ | .orI d a _ | .xorI d a _
  | .shlI d a _ _ | .lshrI d a _ | .ashrI d a _ _ _
  | .rotlI d a _ _ _ | .rotrI d a _ _ _
  | .mov d a | .cmpI _ d a _ _ | .zext d a | .sext d a _ _ | .trunc d a _
  | .clz d a _ | .ctz d a _ | .popcnt d a | .bswap d a _
  | .jeq d a _ | .jne d a _ | .jult d a _ | .juge d a _ | .incjlt d a _ => ok2 d a
  | .movI d _ | .stackAddr d _ | .jnz d _
  | .jeqI d _ _ | .jneI d _ _ | .jtst d _ _ | .jntst d _ _ | .jsgt8 d _ | .jslt8 d _ => ok1 d
  | .select d c a b | .umulw d c a b _ _ | .smulw d c a b _ _ _ => ok4 d c a b
  | .addc d0 d1 a b c _ _ | .subb d0 d1 a b c _ => ok5 d0 d1 a b c
  | .jmp _ => some ⟨trivial⟩
  | .trap => none
  | .udiv d a b | .urem d a b =>
    match ok3 d a b with
    | some ⟨⟨hd, ha, hb⟩⟩ =>
      if hnz : Frame.get s.hi b hb hhi ≠ 0 then
        some ⟨⟨hd, ha, hb, fun _ _ => hnz⟩⟩
      else none
    | none => none
  | .sdiv d a b sh m =>
    match ok3 d a b with
    | some ⟨⟨hd, ha, hb⟩⟩ =>
      if hs : (evalSdiv sh m (Frame.get s.hi a ha hhi)
          (Frame.get s.hi b hb hhi)).isSome = true then
        some ⟨⟨hd, ha, hb, fun _ _ _ => hs⟩⟩
      else none
    | none => none
  | .srem d a b sh m =>
    match ok3 d a b with
    | some ⟨⟨hd, ha, hb⟩⟩ =>
      if hs : (evalSrem sh m (Frame.get s.hi a ha hhi)
          (Frame.get s.hi b hb hhi)).isSome = true then
        some ⟨⟨hd, ha, hb, fun _ _ _ => hs⟩⟩
      else none
    | none => none
  | .ld1 d a _ | .st1 d a =>
    match ok2 d a with
    | some ⟨⟨hd, ha⟩⟩ =>
      if hm : (Frame.get s.hi a ha hhi).toUSize.toNat < s.mem.size then
        some ⟨⟨hd, ha, fun _ _ => hm⟩⟩
      else none
    | none => none
  | .ld2 d a _ | .st2 d a =>
    match ok2 d a with
    | some ⟨⟨hd, ha⟩⟩ =>
      if hm : (Frame.get s.hi a ha hhi).toUSize.toNat + 1 < s.mem.size then
        some ⟨⟨hd, ha, fun _ _ => hm⟩⟩
      else none
    | none => none
  | .ld4 d a _ | .st4 d a =>
    match ok2 d a with
    | some ⟨⟨hd, ha⟩⟩ =>
      if hm : (Frame.get s.hi a ha hhi).toUSize.toNat + 3 < s.mem.size then
        some ⟨⟨hd, ha, fun _ _ => hm⟩⟩
      else none
    | none => none
  | .ld8 d a _ | .st8 d a =>
    match ok2 d a with
    | some ⟨⟨hd, ha⟩⟩ =>
      if hm : (Frame.get s.hi a ha hhi).toUSize.toNat + 7 < s.mem.size then
        some ⟨⟨hd, ha, fun _ _ => hm⟩⟩
      else none
    | none => none
  | .ldBool d a =>
    match ok2 d a with
    | some ⟨⟨hd, ha⟩⟩ =>
      if hm : (Frame.get s.hi a ha hhi).toUSize.toNat < s.mem.size then
        if hb : ld1 s.mem (Frame.get s.hi a ha hhi).toUSize hm ≤ 1 then
          some ⟨⟨hd, ha, fun _ _ => ⟨hm, hb⟩⟩⟩
        else none
      else none
    | none => none
  | .ld4x d b i disp _ | .st4x d b i disp =>
    match ok3 d b i with
    | some ⟨⟨hd, hb, hi⟩⟩ =>
      if hm : (Frame.get s.hi b hb hhi + (Frame.get s.hi i hi hhi <<< 2) +
          disp).toUSize.toNat + 3 < s.mem.size then
        some ⟨⟨hd, hb, hi, fun _ _ _ => hm⟩⟩
      else none
    | none => none
  | .ld1x d b i disp _ | .st1x d b i disp =>
    match ok3 d b i with
    | some ⟨⟨hd, hb, hi⟩⟩ =>
      if hm : (Frame.get s.hi b hb hhi + Frame.get s.hi i hi hhi + disp).toUSize.toNat <
          s.mem.size then
        some ⟨⟨hd, hb, hi, fun _ _ _ => hm⟩⟩
      else none
    | none => none
  | .ld8d d b disp _ | .st8d d b disp =>
    match ok2 d b with
    | some ⟨⟨hd, hb⟩⟩ =>
      if hm : (Frame.get s.hi b hb hhi + disp).toUSize.toNat + 7 < s.mem.size then
        some ⟨⟨hd, hb, fun _ _ => hm⟩⟩
      else none
    | none => none
  | .ld8x d b i disp _ | .st8x d b i disp =>
    match ok3 d b i with
    | some ⟨⟨hd, hb, hi⟩⟩ =>
      if hm : (Frame.get s.hi b hb hhi + (Frame.get s.hi i hi hhi <<< 3) +
          disp).toUSize.toNat + 7 < s.mem.size then
        some ⟨⟨hd, hb, hi, fun _ _ _ => hm⟩⟩
      else none
    | none => none
  | .ld4d d b disp _ | .st4d d b disp =>
    match ok2 d b with
    | some ⟨⟨hd, hb⟩⟩ =>
      if hm : (Frame.get s.hi b hb hhi + disp).toUSize.toNat + 3 < s.mem.size then
        some ⟨⟨hd, hb, fun _ _ => hm⟩⟩
      else none
    | none => none
  | .ld1d d b disp _ | .st1d d b disp =>
    match ok2 d b with
    | some ⟨⟨hd, hb⟩⟩ =>
      if hm : (Frame.get s.hi b hb hhi + disp).toUSize.toNat < s.mem.size then
        some ⟨⟨hd, hb, fun _ _ => hm⟩⟩
      else none
    | none => none
  | .jvgt b i _ | .jvge b i _ =>
    match ok2 b i with
    | some ⟨⟨hb, hi⟩⟩ =>
      if hm : (Frame.get s.hi b hb hhi + Frame.get s.hi i hi hhi).toUSize.toNat < s.mem.size then
        some ⟨⟨hb, hi, fun _ _ _ => hm⟩⟩
      else none
    | none => none
  | .call fnIdx argBase _ =>
    if hfn : fnIdx.toNat < P.fns.size then
      let callee := P.fns[fnIdx.toNat]'hfn
      if har : callee.arity.toNat ≤ callee.numSlots.toNat then
        match checkSliceOk s.hi argBase callee.arity with
        | some ⟨hsl⟩ => some ⟨⟨hfn, fun _ => ⟨hsl, har⟩⟩⟩
        | none => none
      else none
    else none
  | .callTable tblIdx idxSlot argBase _ arity retCount =>
    match ok1 idxSlot with
    | some ⟨hidx⟩ =>
      if htbl : tblIdx.toNat < P.callTables.size then
        let vidx := Frame.get s.hi idxSlot hidx hhi
        let tbl := P.callTables[tblIdx.toNat]'htbl
        if hv32 : vidx.toNat < 2 ^ 32 then
          if hv : vidx.toNat < tbl.size then
            let fnIdx := tbl[vidx.toNat]'hv
            if hfn : fnIdx.toNat < P.fns.size then
              let callee := P.fns[fnIdx.toNat]'hfn
              if hsig : callee.arity = arity ∧ callee.retCount = retCount ∧
                  callee.arity.toNat ≤ callee.numSlots.toNat then
                match checkSliceOk s.hi argBase callee.arity with
                | some ⟨hsl⟩ =>
                  some ⟨⟨hidx, htbl, fun _ _ _ =>
                    ⟨hv32, hv, fun _ => ⟨hfn, fun _ => ⟨hsig.1, hsig.2.1, hsl, hsig.2.2⟩⟩⟩⟩⟩
                | none => none
              else none
            else none
          else none
        else none
      else none
    | none => none
  | .ret resBase =>
    match checkSliceOk s.hi resBase s.retCount with
    | some ⟨hsl⟩ =>
      match hs : s.stk with
      | [] => some ⟨⟨hsl, by simp [hs]⟩⟩
      | saved :: _ =>
        if hsh : saved.hi.size < USize.size then
          match checkSliceOk saved.hi saved.retBase s.retCount with
          | some ⟨hssl⟩ => some ⟨⟨hsl, by simp [hs]; exact ⟨hsh, hssl⟩⟩⟩
          | none => none
        else none
    | none => none

/-- Constructive single-step `VM.SafeStep` checker on unboxed `ByteArray` `VM.State` (`<= std3`). -/
public def VM.checkSafeStep (P : Prog) (s : VM.State) : Option (PLift (VM.SafeStep P s)) :=
  if hpc : s.pc.toNat < P.code.size then
    if hmem : s.mem.size < USize.size then
      if hhi : s.hi.size < USize.size then
        match checkInstrSafe P s hhi (P.code.uget s.pc hpc) with
        | some ⟨hins⟩ => some ⟨⟨hpc, hmem, hhi, hins⟩⟩
        | none => none
      else none
    else none
  else none

/-- Constructive bounded-fuel `VM.SafeHalts` certificate builder (`<= std3`, `0` `unsafe`). -/
public def VM.checkSafeHalts (P : Prog) : Nat → (s : VM.State) → Option (PLift (VM.SafeHalts P s))
  | 0, _ => none
  | fuel + 1, s =>
    match VM.checkSafeStep P s with
    | none => none
    | some ⟨hs⟩ =>
      match hstep : VM.stepSafe P s hs with
      | .done rs m => some ⟨⟨0, .zero hs ⟨rs, m, hstep⟩⟩⟩
      | .next s' =>
        match VM.checkSafeHalts P fuel s' with
        | none => none
        | some ⟨hsh⟩ =>
          some ⟨let ⟨n, hn⟩ := hsh
                ⟨n + 1, .succ hs (fun s1 h1 => by cases hstep.symm.trans h1; exact hn)⟩⟩

/-- Compile `M` via `compileStack M spInit`, optimize (`slotAlloc` + `fuse`), pack (`packProg`),
validate `checkPacked = true`, construct `VM.SafeHalts` via `VM.checkSafeHalts`, and execute the
compiled C `Pack64VM.runPackedSafe` loop (`<= std3`, `0` `unsafe`). -/
public def execPack64Stack (M : Module) (spInit : UInt64) (fnName : String)
    (args : List UInt64) (mem0 : ByteArray) (fuel : Nat) :
    Option (List UInt64 × ByteArray) :=
  match compileStack M spInit with
  | .error _ => none
  | .ok prog0 =>
    let prog := fuse (slotAlloc prog0)
    let pp := packProg prog
    if hchk : checkPacked prog pp = true then
      if _hlt40 : mem0.size.toUInt64 < (0x10000000000 : UInt64) then
        match prog.findFn fnName with
        | none => none
        | some idx =>
          match prog.fns[idx]? with
          | none => none
          | some info =>
            let s0 := initVMState info args mem0
            match VM.checkSafeHalts prog fuel s0 with
            | none => none
            | some ⟨hs⟩ =>
              some (runPackedSafe prog pp hchk s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs)
      else none
    else none

/-- Soundness of `execPack64Stack`: whenever `execPack64Stack` returns `some (rawRets, memOut)` on a
verified `ModuleOk Γ M` (`M.externs = []`), `(rawRets, memOut)` equals the fuel-free `VM.runSafe`
result and satisfies `Q rets m_heap'`. -/
public theorem execPack64Stack_sound {Γ : Env} {M : Module} {spInit : UInt64} {P : Prog}
    (hM : ModuleOk Γ M) (hext : M.externs = []) (hc : compileStack M spInit = .ok P)
    {fn : Fn} (hfn : fn ∈ M.fns) (args : Tup Val fn.as)
    (mem0 : ByteArray) (hmemSz : mem0.size < USize.size) (fuel : Nat)
    {spLo : Nat} {m_heap : Mem 64} {Q : Post fn.rs}
    (hbud : spLo + P.totalStackBytes ≤ spInit.toNat)
    (hmem : (Eq m_heap ⋆ region (BitVec.ofNat 64 spLo) (spInit.toNat - spLo))
      (mem0.data.toList.At 0#64))
    (hwp : Func.wp (Env.ofModule M Γ) fn.body args m_heap Q (fun _ _ _ _ => False))
    {rawRets : List UInt64} {memOut : ByteArray}
    (hexec : execPack64Stack M spInit fn.name (encTup args) mem0 fuel = some (rawRets, memOut)) :
    ∃ (rets : Tup Val fn.rs) (m_heap' m_full' : Mem 64),
      rawRets = encTup rets ∧
      memOut.size = mem0.size ∧
      MemRefines memOut m_full' ∧
      (Eq m_heap' ⋆ region (BitVec.ofNat 64 spLo) (spInit.toNat - spLo)) m_full' ∧
      Q rets m_heap' := by
  unfold execPack64Stack at hexec
  rw [hc] at hexec; dsimp only at hexec
  split at hexec; rotate_left; cases hexec
  next hchk =>
  split at hexec; rotate_left; cases hexec
  next hlt40 =>
  obtain ⟨hs0, rets, m_heap', m_full', hrs, hsz, href, hmOut, hQ⟩ :=
    compileStack_pack64_sound hM hext hc hfn args mem0 hmemSz hlt40 _ hchk hbud hmem hwp
  rcases compileStack_fn_info hc hfn with ⟨idx, info, _, hpfns, _, hfind, _⟩
  obtain ⟨hfindSa, hinfoSa, _, _⟩ := slotAlloc_fn_spec P fn.name hfind hpfns
  obtain ⟨hfindOpt, hinfoOpt, _, _, _⟩ := fuse_fn_spec (slotAlloc P) fn.name hfindSa hinfoSa
  rw [hfindOpt] at hexec; dsimp only at hexec
  rw [hinfoOpt] at hexec; dsimp only at hexec
  let P_opt := fuse (slotAlloc P)
  let sIdx := initVMState ((fuse (slotAlloc P)).fns[idx]?.getD default) (encTup args) mem0
  cases hch : VM.checkSafeHalts P_opt fuel sIdx with
  | none =>
    dsimp only [P_opt, sIdx] at hch
    rw [hch] at hexec; cases hexec
  | some pHs =>
    rcases pHs with ⟨hsExec⟩
    dsimp only [P_opt, sIdx] at hch hsExec
    rw [hch] at hexec; simp only [Option.some.injEq] at hexec
    have hEqPack : ∀ (i0 : Nat) (_ : i0 = idx)
        (hs' : VM.SafeHalts (fuse (slotAlloc P))
          (initVMState ((fuse (slotAlloc P)).fns[i0]?.getD default) (encTup args) mem0)),
        runPackedSafe (fuse (slotAlloc P)) (packProg (fuse (slotAlloc P))) hchk
          (initVMState ((fuse (slotAlloc P)).fns[idx]?.getD default) (encTup args) mem0).pc
          (initVMState ((fuse (slotAlloc P)).fns[idx]?.getD default) (encTup args) mem0).lo
          (initVMState ((fuse (slotAlloc P)).fns[idx]?.getD default) (encTup args) mem0).hi
          (initVMState ((fuse (slotAlloc P)).fns[idx]?.getD default) (encTup args) mem0).mem
          (initVMState ((fuse (slotAlloc P)).fns[idx]?.getD default) (encTup args) mem0).stk
          (initVMState ((fuse (slotAlloc P)).fns[idx]?.getD default) (encTup args) mem0).retCount
          hsExec =
        runPackedSafe (fuse (slotAlloc P)) (packProg (fuse (slotAlloc P))) hchk
          (initVMState ((fuse (slotAlloc P)).fns[i0]?.getD default) (encTup args) mem0).pc
          (initVMState ((fuse (slotAlloc P)).fns[i0]?.getD default) (encTup args) mem0).lo
          (initVMState ((fuse (slotAlloc P)).fns[i0]?.getD default) (encTup args) mem0).hi
          (initVMState ((fuse (slotAlloc P)).fns[i0]?.getD default) (encTup args) mem0).mem
          (initVMState ((fuse (slotAlloc P)).fns[i0]?.getD default) (encTup args) mem0).stk
          (initVMState ((fuse (slotAlloc P)).fns[i0]?.getD default) (encTup args) mem0).retCount
          hs' := by
      intro i0 hi0; subst hi0; intro _; rfl
    rw [hEqPack (((fuse (slotAlloc P)).findFn fn.name).getD 0) (by simp [hfindOpt]) hs0] at hexec
    have hOut2 := congrArg Prod.snd hexec
    dsimp only at hOut2
    exact ⟨rets, m_heap', m_full',
      (congrArg Prod.fst hexec).symm.trans hrs,
      (congrArg Array.size (congrArg ByteArray.data hOut2) |> fun _ =>
        (congrArg ByteArray.size hOut2).symm.trans hsz),
      hOut2 ▸ href, hmOut, hQ⟩

end LeanQbe.T.FastInterp
