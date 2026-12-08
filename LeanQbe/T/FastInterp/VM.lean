/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.VMStep

/-!
# Concrete Fuel-Free Proof-Carrying VM (`LeanQbe.T.FastInterp.VM`)

Re-exports `VMTypes` and `VMStep`, proves `StatePrefix` / `PoolHalts.of_safeHalts` /
`runSafeLoop_eq_slow`, and provides the fuel-free `runSafeLoop` and `runSafe` entry points.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

namespace VM

/-- Saved stack prefix refinement (`BytePrefix` pointwise on suspended frame buffers). -/
@[expose] public def StackPrefix : List SavedFrame → List SavedFrame → Prop
  | [], [] => True
  | a :: as, b :: bs =>
    a.pc = b.pc ∧ a.retBase = b.retBase ∧ a.retCount = b.retCount ∧
      Frame.BytePrefix a.hi b.hi ∧ StackPrefix as bs
  | _, _ => False

/-- State prefix refinement relating pool-free `State` to pooled `LoopCfg`. -/
@[expose] public def StatePrefix (s : State) (c : LoopCfg) : Prop :=
  c.pc = s.pc ∧ Frame.BytePrefix s.hi c.hi ∧ c.mem = s.mem ∧
    StackPrefix s.stk c.ctl.stk ∧ c.ctl.retCount = s.retCount ∧ PoolOk c.ctl.pool

private theorem bp_get {hiA hiB : ByteArray} (hbp : Frame.BytePrefix hiA hiB)
    (hszA : hiA.size < USize.size) (hszB : hiB.size < USize.size)
    {s : Slot} (ha : Frame.SlotOk hiA s) (hb : Frame.SlotOk hiB s) :
    Frame.get hiB s hb hszB = Frame.get hiA s ha hszA :=
  hbp.get_eq ha hb hszA hszB

private theorem instrSafe_of_bytePrefix {P : Prog} {pc : USize}
    {hiA hiB mem : ByteArray} {stkA stkB : List SavedFrame} {retCount : UInt16}
    (hp : Frame.BytePrefix hiA hiB) (hstk : StackPrefix stkA stkB)
    (hszA : hiA.size < USize.size) (ins : Instr) :
    InstrSafe P ⟨pc, hiA, mem, stkA, retCount⟩ ins →
    InstrSafe P ⟨pc, hiB, mem, stkB, retCount⟩ ins :=
  match ins with
  | .addM .. | .subM .. | .mulM .. | .and .. | .or .. | .xor ..
  | .shlM .. | .lshr .. | .ashr .. | .rotl .. | .rotr ..
  | .cmp .. | .udiv0 .. | .sdiv0 .. => fun h =>
    ⟨hp.slotOk h.1, hp.slotOk h.2.1, hp.slotOk h.2.2⟩
  | .negM .. | .notM .. | .addI .. | .subI .. | .mulI ..
  | .andI .. | .orI .. | .xorI .. | .shlI .. | .lshrI .. | .ashrI ..
  | .rotlI .. | .rotrI .. | .mov .. | .cmpI .. | .zext .. | .sext .. | .trunc ..
  | .clz .. | .ctz .. | .popcnt .. | .bswap ..
  | .jeq .. | .jne .. | .jult .. | .juge .. | .incjlt .. => fun h =>
    ⟨hp.slotOk h.1, hp.slotOk h.2⟩
  | .movI .. | .jnz .. | .jeqI .. | .jneI .. | .jtst .. | .jntst ..
  | .jsgt8 .. | .jslt8 .. => fun h =>
    hp.slotOk h
  | .select .. | .umulw .. | .smulw .. => fun h =>
    ⟨hp.slotOk h.1, hp.slotOk h.2.1, hp.slotOk h.2.2.1, hp.slotOk h.2.2.2⟩
  | .addc .. | .subb .. => fun h =>
    ⟨hp.slotOk h.1, hp.slotOk h.2.1, hp.slotOk h.2.2.1, hp.slotOk h.2.2.2.1, hp.slotOk h.2.2.2.2⟩
  | .udiv .. | .urem .. => fun h =>
    ⟨hp.slotOk h.1, hp.slotOk h.2.1, hp.slotOk h.2.2.1, fun hhiB hbB => by
      rw [bp_get hp hszA hhiB h.2.2.1 hbB]; exact h.2.2.2 hszA h.2.2.1⟩
  | .sdiv .. | .srem .. => fun h =>
    ⟨hp.slotOk h.1, hp.slotOk h.2.1, hp.slotOk h.2.2.1, fun hhiB haB hbB => by
      rw [bp_get hp hszA hhiB h.2.1 haB, bp_get hp hszA hhiB h.2.2.1 hbB]
      exact h.2.2.2 hszA h.2.1 h.2.2.1⟩
  | .ld1 .. | .ld2 .. | .ld4 .. | .ld8 .. | .ldBool ..
  | .st1 .. | .st2 .. | .st4 .. | .st8 ..
  | .ld8d .. | .st8d .. | .ld4d .. | .st4d .. | .ld1d .. | .st1d .. => fun h =>
    ⟨hp.slotOk h.1, hp.slotOk h.2.1, fun hhiB haB => by
      rw [bp_get hp hszA hhiB h.2.1 haB]; exact h.2.2 hszA h.2.1⟩
  | .ld4x .. | .st4x .. | .ld1x .. | .st1x .. | .ld8x .. | .st8x .. => fun h =>
    ⟨hp.slotOk h.1, hp.slotOk h.2.1, hp.slotOk h.2.2.1, fun hhiB hbB hiB => by
      rw [bp_get hp hszA hhiB h.2.1 hbB, bp_get hp hszA hhiB h.2.2.1 hiB]
      exact h.2.2.2 hszA h.2.1 h.2.2.1⟩
  | .jvgt .. | .jvge .. => fun h =>
    ⟨hp.slotOk h.1, hp.slotOk h.2.1, fun hhiB hbB hiB => by
      rw [bp_get hp hszA hhiB h.1 hbB, bp_get hp hszA hhiB h.2.1 hiB]
      exact h.2.2 hszA h.1 h.2.1⟩
  | .jmp .. => fun _ => trivial
  | .trap => fun h => False.elim h
  | .call .. => fun h =>
    ⟨h.1, fun hfn => ⟨hp.sliceOk (h.2 hfn).1, (h.2 hfn).2⟩⟩
  | .ret _ => fun h =>
    ⟨hp.sliceOk h.1, match stkA, stkB, hstk with
      | [], [], _ => trivial
      | sa :: _, sb :: _, hs =>
        ⟨hs.2.2.2.1.lt_usize, by rw [← hs.2.1]; exact hs.2.2.2.1.sliceOk h.2.2⟩⟩

private theorem stepCold_prefix {P : Prog} {pc : USize} {hiA hiB mem : ByteArray}
    {ctlA ctlB : CallStk} (hmem : mem.size < USize.size)
    (hhiA : hiA.size < USize.size) (hhiB : hiB.size < USize.size)
    (hbp : Frame.BytePrefix hiA hiB) (hstk : StackPrefix ctlA.stk ctlB.stk)
    (hrc : ctlA.retCount = ctlB.retCount) (hpool : PoolOk ctlB.pool)
    (ins : Instr) (hinsA : InstrSafe P ⟨pc, hiA, mem, ctlA.stk, ctlA.retCount⟩ ins)
    (hinsB : InstrSafe P ⟨pc, hiB, mem, ctlB.stk, ctlB.retCount⟩ ins) :
    match stepCold P pc hiA mem ctlA hmem hhiA ins hinsA,
          stepCold P pc hiB mem ctlB hmem hhiB ins hinsB with
    | .next pcA hiA' memA ctlA', .next pcB hiB' memB ctlB' =>
      pcB = pcA ∧ Frame.BytePrefix hiA' hiB' ∧ memB = memA ∧
        StackPrefix ctlA'.stk ctlB'.stk ∧ ctlB'.retCount = ctlA'.retCount ∧ PoolOk ctlB'.pool
    | _, _ => False := by
  have hg (s : Slot) (ha : Frame.SlotOk hiA s) (hb : Frame.SlotOk hiB s) :=
    bp_get hbp hhiA hhiB ha hb
  cases ins <;> dsimp only [stepCold]
  case ashr | rotl | rotr | udiv0 | sdiv0 =>
    rw [hg _ hinsA.2.1, hg _ hinsA.2.2]
    exact ⟨rfl, hbp.set_pres _ _ _ hhiA hhiB, rfl, hstk, hrc.symm, hpool⟩
  case udiv | sdiv | urem | srem =>
    rw [hg _ hinsA.2.1, hg _ hinsA.2.2.1]
    exact ⟨rfl, hbp.set_pres _ _ _ hhiA hhiB, rfl, hstk, hrc.symm, hpool⟩
  case rotlI | rotrI | clz | ctz | popcnt | bswap =>
    rw [hg _ hinsA.2]
    exact ⟨rfl, hbp.set_pres _ _ _ hhiA hhiB, rfl, hstk, hrc.symm, hpool⟩
  all_goals exact ⟨rfl, hbp, rfl, hstk, hrc.symm, hpool⟩

private theorem execCall_prefix (fns : Array FnInfo) (pc : USize)
    {hiA hiB mem : ByteArray} {stkA stkB : List SavedFrame} {retCount poolLen : UInt16}
    {pool : List ByteArray} {fnIdx : UInt32} {argBase retBase : Slot}
    (hhiA : hiA.size < USize.size) (hhiB : hiB.size < USize.size)
    (hbp : Frame.BytePrefix hiA hiB) (hstk : StackPrefix stkA stkB)
    (hpool : PoolOk pool) (hfn : fnIdx.toNat < fns.size)
    (hargA : Frame.SliceOk hiA argBase (fns[fnIdx.toNat]).arity)
    (hargB : Frame.SliceOk hiB argBase (fns[fnIdx.toNat]).arity)
    (har : (fns[fnIdx.toNat]).arity.toNat ≤ (fns[fnIdx.toNat]).numSlots.toNat) :
    match execCall fns pc hiA mem ⟨stkA, [], retCount, 0⟩ fnIdx argBase retBase
            hhiA (fun _ hx => by cases hx) hfn hargA har,
          execCall fns pc hiB mem ⟨stkB, pool, retCount, poolLen⟩ fnIdx argBase retBase
            hhiB hpool hfn hargB har with
    | .done rsA memA, .done rsB memB => rsB = rsA ∧ memB = memA
    | .next pcA hiA' memA ctlA', .next pcB hiB' memB ctlB' =>
      StatePrefix ⟨pcA, hiA', memA, ctlA'.stk, ctlA'.retCount⟩ ⟨pcB, hiB', memB, ctlB'⟩
    | _, _ => False := by
  unfold execCall
  dsimp only
  rw [finishAlloc_eq_of_eq _ _ _ _ _ _ _ _ _ _ _ _ _ (allocFromPool_nil_miss _)]
  have hfn' : fnIdx.toUSize.toNat < fns.size := by rw [u32_toUSize_toNat]; exact hfn
  have hu := fns_uget_eq fns fnIdx hfn hfn'
  have hspecB := Frame.allocFromPool_spec hpool (fns.uget fnIdx.toUSize hfn').numSlots
  have hfin : ∀ (res : Frame.AllocRes)
      (hbpB : Frame.BytePrefix (Frame.initRegs (fns.uget fnIdx.toUSize hfn').numSlots) res.buf)
      (hpB : PoolOk res.pool),
      match LoopOut.next (fns.uget fnIdx.toUSize hfn').entry.toUSize
              (Frame.copyArgsFast hiA argBase
                (Frame.initRegs (fns.uget fnIdx.toUSize hfn').numSlots)
                0 (fns.uget fnIdx.toUSize hfn').arity (hu ▸ hargA)
                (callee_slice_ok _ (hu ▸ har)) hhiA (Frame.initRegs_lt_usize _))
              mem ⟨⟨pc + 1, hiA, retBase, retCount⟩ :: stkA, [],
                (fns.uget fnIdx.toUSize hfn').retCount, 0⟩,
            finishAlloc (fns.uget fnIdx.toUSize hfn') pc hiB mem stkB argBase retBase retCount
              poolLen hhiB (hu ▸ hargB) (hu ▸ har) res hbpB with
      | .done rsA memA, .done rsB memB => rsB = rsA ∧ memB = memA
      | .next pcA hiA' memA ctlA', .next pcB hiB' memB ctlB' =>
        StatePrefix ⟨pcA, hiA', memA, ctlA'.stk, ctlA'.retCount⟩ ⟨pcB, hiB', memB, ctlB'⟩
      | _, _ => False := by
    intro res hbpB hpB
    cases res <;>
      refine ⟨rfl, ?_, rfl, ⟨rfl, rfl, rfl, hbp, hstk⟩, rfl, hpB⟩ <;>
      · simp only [Frame.copyArgsFast_eq]
        exact hbp.copySlice_pres hbpB argBase 0 (fns.uget fnIdx.toUSize hfn').arity
          _ _ _ _ hhiA hhiB (Frame.initRegs_lt_usize _) hbpB.lt_usize
  exact hfin _ hspecB.1 hspecB.2

private theorem execRet_prefix {hiA hiB mem : ByteArray}
    {stkA stkB : List SavedFrame} {retCount poolLen : UInt16} {pool : List ByteArray}
    (resBase : Slot) (hhiA : hiA.size < USize.size) (hhiB : hiB.size < USize.size)
    (hbp : Frame.BytePrefix hiA hiB) (hpool : PoolOk pool)
    (hresA : Frame.SliceOk hiA resBase retCount)
    (hresB : Frame.SliceOk hiB resBase retCount)
    (hsA : match stkA with
      | [] => True
      | saved :: _ => saved.hi.size < USize.size ∧ Frame.SliceOk saved.hi saved.retBase retCount)
    (hsB : match stkB with
      | [] => True
      | saved :: _ => saved.hi.size < USize.size ∧ Frame.SliceOk saved.hi saved.retBase retCount)
    (hstk : StackPrefix stkA stkB) :
    match execRet hiA mem ⟨stkA, [], retCount, 0⟩ resBase hhiA
            (fun _ hx => by cases hx) hresA hsA,
          execRet hiB mem ⟨stkB, pool, retCount, poolLen⟩ resBase hhiB
            hpool hresB hsB with
    | .done rsA memA, .done rsB memB => rsB = rsA ∧ memB = memA
    | .next pcA hiA' memA ctlA', .next pcB hiB' memB ctlB' =>
      pcB = pcA ∧ Frame.BytePrefix hiA' hiB' ∧ memB = memA ∧
        StackPrefix ctlA'.stk ctlB'.stk ∧ ctlB'.retCount = ctlA'.retCount ∧ PoolOk ctlB'.pool
    | _, _ => False := by
  cases stkA with
  | nil =>
    cases stkB with
    | cons _ _ => cases hstk
    | nil =>
      unfold execRet
      exact ⟨hbp.readSlice_eq resBase retCount hresA hresB hhiA hhiB, rfl⟩
  | cons sa restA =>
    cases stkB with
    | nil => cases hstk
    | cons sb restB =>
      obtain ⟨hspc, hsrb, hsrc, hsbp, hrest⟩ := hstk
      unfold execRet
      dsimp only
      have hrb_eq : sb.retBase = sa.retBase := hsrb.symm
      have hcopy : Frame.BytePrefix
          (Frame.copyRetFast hiA resBase sa.hi sa.retBase retCount hresA hsA.2 hhiA hsA.1)
          (Frame.copyRetFast hiB resBase sb.hi sb.retBase retCount hresB hsB.2 hhiB hsB.1) := by
        rw [Frame.copyRetFast_eq, Frame.copyRetFast_eq]
        have hdst_congr : ∀ (rb1 rb2 : Slot) (hr : rb1 = rb2)
            (h1 : Frame.SliceOk sb.hi rb1 retCount) (h2 : Frame.SliceOk sb.hi rb2 retCount),
            Frame.BytePrefix
              (Frame.copySlice hiA resBase sa.hi sa.retBase retCount hresA hsA.2 hhiA hsA.1)
              (Frame.copySlice hiB resBase sb.hi rb2 retCount hresB h2 hhiB hsB.1) →
            Frame.BytePrefix
              (Frame.copySlice hiA resBase sa.hi sa.retBase retCount hresA hsA.2 hhiA hsA.1)
              (Frame.copySlice hiB resBase sb.hi rb1 retCount hresB h1 hhiB hsB.1) := by
          intro rb1 rb2 hr h1 h2 hp; subst hr; exact hp
        exact hdst_congr sb.retBase sa.retBase hrb_eq _ (hsrb ▸ hsB.2)
          (hbp.copySlice_pres hsbp resBase sa.retBase retCount _ _ _ _ _ _ _ _)
      have hpool' : PoolOk (if (poolLen < 64 && 0 < hiB.usize && hiB.usize ≤ 2048) = true
          then hiB :: pool else pool) := by
        split
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hhiB
          · exact hpool x hx'
        · exact hpool
      exact ⟨hspc.symm, hcopy, rfl, hrest, hsrc.symm, hpool'⟩

private theorem ld1_congr {mem : ByteArray} {off1 off2 : USize} (heq : off1 = off2)
    (h1 : off1.toNat < mem.size) (h2 : off2.toNat < mem.size) :
    ld1 mem off1 h1 = ld1 mem off2 h2 := by subst heq; rfl

private theorem ld2_congr {mem : ByteArray} {off1 off2 : USize} (heq : off1 = off2)
    (h1 : off1.toNat + 1 < mem.size) (h2 : off2.toNat + 1 < mem.size)
    (hsz : mem.size < USize.size) :
    ld2 mem off1 h1 hsz = ld2 mem off2 h2 hsz := by subst heq; rfl

private theorem ld4_congr {mem : ByteArray} {off1 off2 : USize} (heq : off1 = off2)
    (h1 : off1.toNat + 3 < mem.size) (h2 : off2.toNat + 3 < mem.size)
    (hsz : mem.size < USize.size) :
    ld4 mem off1 h1 hsz = ld4 mem off2 h2 hsz := by subst heq; rfl

private theorem ld8_congr {mem : ByteArray} {off1 off2 : USize} (heq : off1 = off2)
    (h1 : off1.toNat + 7 < mem.size) (h2 : off2.toNat + 7 < mem.size)
    (hsz : mem.size < USize.size) :
    ld8 mem off1 h1 hsz = ld8 mem off2 h2 hsz := by subst heq; rfl

private theorem st1_congr {mem : ByteArray} {off1 off2 : USize} (v : UInt64) (heq : off1 = off2)
    (h1 : off1.toNat < mem.size) (h2 : off2.toNat < mem.size) :
    st1 mem off1 v h1 = st1 mem off2 v h2 := by subst heq; rfl

private theorem st2_congr {mem : ByteArray} {off1 off2 : USize} (v : UInt64) (heq : off1 = off2)
    (h1 : off1.toNat + 1 < mem.size) (h2 : off2.toNat + 1 < mem.size)
    (hsz : mem.size < USize.size) :
    st2 mem off1 v h1 hsz = st2 mem off2 v h2 hsz := by subst heq; rfl

private theorem st4_congr {mem : ByteArray} {off1 off2 : USize} (v : UInt64) (heq : off1 = off2)
    (h1 : off1.toNat + 3 < mem.size) (h2 : off2.toNat + 3 < mem.size)
    (hsz : mem.size < USize.size) :
    st4 mem off1 v h1 hsz = st4 mem off2 v h2 hsz := by subst heq; rfl

private theorem st8_congr {mem : ByteArray} {off1 off2 : USize} (v : UInt64) (heq : off1 = off2)
    (h1 : off1.toNat + 7 < mem.size) (h2 : off2.toNat + 7 < mem.size)
    (hsz : mem.size < USize.size) :
    st8 mem off1 v h1 hsz = st8 mem off2 v h2 hsz := by subst heq; rfl

private theorem bp_set2 {hiA hiB : ByteArray} (hbp : Frame.BytePrefix hiA hiB)
    (d0 d1 : Slot) (v0 v1 : UInt64)
    (ha0 : Frame.SlotOk hiA d0) (ha1 : Frame.SlotOk hiA d1)
    (hb0 : Frame.SlotOk hiB d0) (hb1 : Frame.SlotOk hiB d1)
    (hza : hiA.size < USize.size) (hzb : hiB.size < USize.size) :
    let hiA1 := Frame.set hiA d0 v0 ha0 hza
    let hiB1 := Frame.set hiB d0 v0 hb0 hzb
    have ha1' : Frame.SlotOk hiA1 d1 := by unfold Frame.SlotOk; rw [Frame.set_size]; exact ha1
    have hb1' : Frame.SlotOk hiB1 d1 := by unfold Frame.SlotOk; rw [Frame.set_size]; exact hb1
    Frame.BytePrefix
      (Frame.set hiA1 d1 v1 ha1' (Frame.set_size hiA d0 v0 ha0 hza ▸ hza))
      (Frame.set hiB1 d1 v1 hb1' (Frame.set_size hiB d0 v0 hb0 hzb ▸ hzb)) :=
  (hbp.set_pres v0 ha0 hb0 hza hzb).set_pres v1 _ _ _ _

private theorem incjlt_prefix {hiA hiB : ByteArray} (hbp : Frame.BytePrefix hiA hiB)
    (hszA : hiA.size < USize.size) (hszB : hiB.size < USize.size)
    (i lim : Slot) (ha1 : Frame.SlotOk hiA i) (ha2 : Frame.SlotOk hiA lim)
    (hb1 : Frame.SlotOk hiB i) (hb2 : Frame.SlotOk hiB lim)
    (tgt pc : USize) :
    let viA := Frame.get hiA i ha1 hszA + 1
    let hiA' := Frame.set hiA i viA ha1 hszA
    let hszA' : hiA'.size < USize.size := by rw [Frame.set_size]; exact hszA
    let hlimA : Frame.SlotOk hiA' lim := by unfold Frame.SlotOk; rw [Frame.set_size]; exact ha2
    let vlimA := Frame.get hiA' lim hlimA hszA'
    let viB := Frame.get hiB i hb1 hszB + 1
    let hiB' := Frame.set hiB i viB hb1 hszB
    let hszB' : hiB'.size < USize.size := by rw [Frame.set_size]; exact hszB
    let hlimB : Frame.SlotOk hiB' lim := by unfold Frame.SlotOk; rw [Frame.set_size]; exact hb2
    let vlimB := Frame.get hiB' lim hlimB hszB'
    (if viB < vlimB then tgt else pc + 1) = (if viA < vlimA then tgt else pc + 1) ∧
      Frame.BytePrefix hiA' hiB' := by
  intro viA hiA' hszA' hlimA vlimA viB hiB' hszB' hlimB vlimB
  have hvi : viB = viA := congrArg (· + 1) (bp_get hbp hszA hszB ha1 hb1)
  have hbp' : Frame.BytePrefix hiA' hiB' := by
    dsimp only [hiA', hiB']; rw [hvi]; exact hbp.set_pres viA ha1 hb1 hszA hszB
  have hvlim : vlimB = vlimA := bp_get hbp' hszA' hszB' hlimA hlimB
  exact ⟨by rw [hvi, hvlim], hbp'⟩

private theorem stepSafeAux_prefix {P : Prog} (pc : USize) (hiA hiB mem : ByteArray)
    (stkA stkB : List SavedFrame) (pool : List ByteArray) (rc poolLen : UInt16)
    (hmem : mem.size < USize.size) (hhiA : hiA.size < USize.size)
    (hhiB : hiB.size < USize.size) (hbp : Frame.BytePrefix hiA hiB)
    (hstk : StackPrefix stkA stkB) (hpool : PoolOk pool)
    (ins : Instr) (hinsA : InstrSafe P ⟨pc, hiA, mem, stkA, rc⟩ ins)
    (hinsB : InstrSafe P ⟨pc, hiB, mem, stkB, rc⟩ ins) :
    match stepSafeAux P P.fns rfl pc hiA mem ⟨stkA, [], rc, 0⟩
            hmem hhiA (fun _ hx => by cases hx) false (fun h => Bool.noConfusion h) ins hinsA,
          stepSafeAux P P.fns rfl pc hiB mem ⟨stkB, pool, rc, poolLen⟩
            hmem hhiB hpool false (fun h => Bool.noConfusion h) ins hinsB with
    | .done rsA memA, .done rsB memB => rsB = rsA ∧ memB = memA
    | .next pcA hiA' memA ctlA', .next pcB hiB' memB ctlB' =>
      StatePrefix ⟨pcA, hiA', memA, ctlA'.stk, ctlA'.retCount⟩ ⟨pcB, hiB', memB, ctlB'⟩
    | _, _ => False := by
  have hg (s : Slot) (ha : Frame.SlotOk hiA s) (hb : Frame.SlotOk hiB s) :=
    bp_get hbp hhiA hhiB ha hb
  cases ins <;> dsimp only [stepSafeAux]
  case trap => exact False.elim hinsA
  case call =>
    exact execCall_prefix P.fns pc hhiA hhiB hbp hstk hpool
      hinsA.1 (hinsA.2 hinsA.1).1 (hinsB.2 hinsB.1).1 (hinsA.2 hinsA.1).2
  case ret => exact execRet_prefix _ hhiA hhiB hbp hpool _ _ _ _ hstk
  case ashr | rotl | rotr | rotlI | rotrI | udiv | sdiv | urem | srem
     | udiv0 | sdiv0 | clz | ctz | popcnt | bswap =>
    exact stepCold_prefix (ctlA := ⟨stkA, [], rc, 0⟩) (ctlB := ⟨stkB, pool, rc, poolLen⟩)
      hmem hhiA hhiB hbp hstk rfl hpool _ hinsA hinsB
  case movI => exact ⟨rfl, hbp.set_pres _ hinsA hinsB hhiA hhiB, rfl, hstk, rfl, hpool⟩
  case jmp => exact ⟨rfl, hbp, rfl, hstk, rfl, hpool⟩
  case jnz | jeqI | jneI | jtst | jntst | jsgt8 | jslt8 =>
    rw [hg _ hinsA hinsB]
    exact ⟨rfl, hbp, rfl, hstk, rfl, hpool⟩
  case negM | notM | addI | subI | mulI | andI | orI | xorI
     | shlI | lshrI | ashrI | mov | cmpI | zext | sext | trunc =>
    rw [hg _ hinsA.2 hinsB.2]
    exact ⟨rfl, hbp.set_pres _ hinsA.1 hinsB.1 hhiA hhiB, rfl, hstk, rfl, hpool⟩
  case jeq | jne | jult | juge =>
    rw [hg _ hinsA.1 hinsB.1, hg _ hinsA.2 hinsB.2]
    exact ⟨rfl, hbp, rfl, hstk, rfl, hpool⟩
  case addM | subM | mulM | and | or | xor | shlM | lshr | cmp =>
    rw [hg _ hinsA.2.1 hinsB.2.1, hg _ hinsA.2.2 hinsB.2.2]
    exact ⟨rfl, hbp.set_pres _ hinsA.1 hinsB.1 hhiA hhiB, rfl, hstk, rfl, hpool⟩
  case select =>
    rw [hg _ hinsA.2.1 hinsB.2.1, hg _ hinsA.2.2.1 hinsB.2.2.1, hg _ hinsA.2.2.2 hinsB.2.2.2]
    exact ⟨rfl, hbp.set_pres _ hinsA.1 hinsB.1 hhiA hhiB, rfl, hstk, rfl, hpool⟩
  case addc | subb =>
    rw [hg _ hinsA.2.2.1 hinsB.2.2.1, hg _ hinsA.2.2.2.1 hinsB.2.2.2.1,
      hg _ hinsA.2.2.2.2 hinsB.2.2.2.2]
    exact ⟨rfl, bp_set2 hbp _ _ _ _ hinsA.1 hinsA.2.1 hinsB.1 hinsB.2.1 hhiA hhiB,
      rfl, hstk, rfl, hpool⟩
  case smulw =>
    rw [hg _ hinsA.2.2.1 hinsB.2.2.1, hg _ hinsA.2.2.2 hinsB.2.2.2]
    exact ⟨rfl, bp_set2 hbp _ _ _ _ hinsA.1 hinsA.2.1 hinsB.1 hinsB.2.1 hhiA hhiB,
      rfl, hstk, rfl, hpool⟩
  case umulw d0 d1 a b n m =>
    rw [hg _ hinsA.2.2.1 hinsB.2.2.1, hg _ hinsA.2.2.2 hinsB.2.2.2]
    by_cases h64 : (n == 64) = true
    · simp only [h64, ↓reduceIte]
      exact ⟨rfl, bp_set2 hbp _ _ _ _ hinsA.1 hinsA.2.1 hinsB.1 hinsB.2.1 hhiA hhiB,
        rfl, hstk, rfl, hpool⟩
    · by_cases h32 : n ≤ 32
      · simp only [h64, h32, ↓reduceIte, Bool.false_eq_true]
        exact ⟨rfl, bp_set2 hbp _ _ _ _ hinsA.1 hinsA.2.1 hinsB.1 hinsB.2.1 hhiA hhiB,
          rfl, hstk, rfl, hpool⟩
      · simp only [h64, h32, ↓reduceIte, Bool.false_eq_true]
        exact ⟨rfl, bp_set2 hbp _ _ _ _ hinsA.1 hinsA.2.1 hinsB.1 hinsB.2.1 hhiA hhiB,
          rfl, hstk, rfl, hpool⟩
  case ld1 =>
    have heq : (Frame.get hiB _ hinsB.2.1 hhiB).toUSize =
        (Frame.get hiA _ hinsA.2.1 hhiA).toUSize :=
      congrArg UInt64.toUSize (hg _ hinsA.2.1 hinsB.2.1)
    rw [ld1_congr heq (hinsB.2.2 hhiB hinsB.2.1) (hinsA.2.2 hhiA hinsA.2.1)]
    exact ⟨rfl, hbp.set_pres _ hinsA.1 hinsB.1 hhiA hhiB, rfl, hstk, rfl, hpool⟩
  case ldBool =>
    have heq : (Frame.get hiB _ hinsB.2.1 hhiB).toUSize =
        (Frame.get hiA _ hinsA.2.1 hhiA).toUSize :=
      congrArg UInt64.toUSize (hg _ hinsA.2.1 hinsB.2.1)
    rw [ld1_congr heq (hinsB.2.2 hhiB hinsB.2.1).1 (hinsA.2.2 hhiA hinsA.2.1).1]
    exact ⟨rfl, hbp.set_pres _ hinsA.1 hinsB.1 hhiA hhiB, rfl, hstk, rfl, hpool⟩
  case ld2 =>
    have heq : (Frame.get hiB _ hinsB.2.1 hhiB).toUSize =
        (Frame.get hiA _ hinsA.2.1 hhiA).toUSize :=
      congrArg UInt64.toUSize (hg _ hinsA.2.1 hinsB.2.1)
    rw [ld2_congr heq (hinsB.2.2 hhiB hinsB.2.1) (hinsA.2.2 hhiA hinsA.2.1) hmem]
    exact ⟨rfl, hbp.set_pres _ hinsA.1 hinsB.1 hhiA hhiB, rfl, hstk, rfl, hpool⟩
  case ld4 =>
    have heq : (Frame.get hiB _ hinsB.2.1 hhiB).toUSize =
        (Frame.get hiA _ hinsA.2.1 hhiA).toUSize :=
      congrArg UInt64.toUSize (hg _ hinsA.2.1 hinsB.2.1)
    rw [ld4_congr heq (hinsB.2.2 hhiB hinsB.2.1) (hinsA.2.2 hhiA hinsA.2.1) hmem]
    exact ⟨rfl, hbp.set_pres _ hinsA.1 hinsB.1 hhiA hhiB, rfl, hstk, rfl, hpool⟩
  case ld8 =>
    have heq : (Frame.get hiB _ hinsB.2.1 hhiB).toUSize =
        (Frame.get hiA _ hinsA.2.1 hhiA).toUSize :=
      congrArg UInt64.toUSize (hg _ hinsA.2.1 hinsB.2.1)
    rw [ld8_congr heq (hinsB.2.2 hhiB hinsB.2.1) (hinsA.2.2 hhiA hinsA.2.1) hmem]
    exact ⟨rfl, hbp.set_pres _ hinsA.1 hinsB.1 hhiA hhiB, rfl, hstk, rfl, hpool⟩
  case ld8d d b disp m =>
    have heq : (Frame.get hiB b hinsB.2.1 hhiB + disp).toUSize =
        (Frame.get hiA b hinsA.2.1 hhiA + disp).toUSize := by
      rw [hg b hinsA.2.1 hinsB.2.1]
    rw [ld8_congr heq (hinsB.2.2 hhiB hinsB.2.1) (hinsA.2.2 hhiA hinsA.2.1) hmem]
    exact ⟨rfl, hbp.set_pres _ hinsA.1 hinsB.1 hhiA hhiB, rfl, hstk, rfl, hpool⟩
  case ld4x d b i disp m =>
    have heq : (Frame.get hiB b hinsB.2.1 hhiB +
        (Frame.get hiB i hinsB.2.2.1 hhiB <<< 2) + disp).toUSize =
        (Frame.get hiA b hinsA.2.1 hhiA +
        (Frame.get hiA i hinsA.2.2.1 hhiA <<< 2) + disp).toUSize := by
      rw [hg b hinsA.2.1 hinsB.2.1, hg i hinsA.2.2.1 hinsB.2.2.1]
    rw [ld4_congr heq (hinsB.2.2.2 hhiB hinsB.2.1 hinsB.2.2.1)
      (hinsA.2.2.2 hhiA hinsA.2.1 hinsA.2.2.1) hmem]
    exact ⟨rfl, hbp.set_pres _ hinsA.1 hinsB.1 hhiA hhiB, rfl, hstk, rfl, hpool⟩
  case ld1x d b i disp m =>
    have heq : (Frame.get hiB b hinsB.2.1 hhiB +
        Frame.get hiB i hinsB.2.2.1 hhiB + disp).toUSize =
        (Frame.get hiA b hinsA.2.1 hhiA +
        Frame.get hiA i hinsA.2.2.1 hhiA + disp).toUSize := by
      rw [hg b hinsA.2.1 hinsB.2.1, hg i hinsA.2.2.1 hinsB.2.2.1]
    rw [ld1_congr heq (hinsB.2.2.2 hhiB hinsB.2.1 hinsB.2.2.1)
      (hinsA.2.2.2 hhiA hinsA.2.1 hinsA.2.2.1)]
    exact ⟨rfl, hbp.set_pres _ hinsA.1 hinsB.1 hhiA hhiB, rfl, hstk, rfl, hpool⟩
  case ld8x d b i disp m =>
    have heq : (Frame.get hiB b hinsB.2.1 hhiB +
        (Frame.get hiB i hinsB.2.2.1 hhiB <<< 3) + disp).toUSize =
        (Frame.get hiA b hinsA.2.1 hhiA +
        (Frame.get hiA i hinsA.2.2.1 hhiA <<< 3) + disp).toUSize := by
      rw [hg b hinsA.2.1 hinsB.2.1, hg i hinsA.2.2.1 hinsB.2.2.1]
    rw [ld8_congr heq (hinsB.2.2.2 hhiB hinsB.2.1 hinsB.2.2.1)
      (hinsA.2.2.2 hhiA hinsA.2.1 hinsA.2.2.1) hmem]
    exact ⟨rfl, hbp.set_pres _ hinsA.1 hinsB.1 hhiA hhiB, rfl, hstk, rfl, hpool⟩
  case ld4d d b disp m =>
    have heq : (Frame.get hiB b hinsB.2.1 hhiB + disp).toUSize =
        (Frame.get hiA b hinsA.2.1 hhiA + disp).toUSize := by
      rw [hg b hinsA.2.1 hinsB.2.1]
    rw [ld4_congr heq (hinsB.2.2 hhiB hinsB.2.1) (hinsA.2.2 hhiA hinsA.2.1) hmem]
    exact ⟨rfl, hbp.set_pres _ hinsA.1 hinsB.1 hhiA hhiB, rfl, hstk, rfl, hpool⟩
  case ld1d d b disp m =>
    have heq : (Frame.get hiB b hinsB.2.1 hhiB + disp).toUSize =
        (Frame.get hiA b hinsA.2.1 hhiA + disp).toUSize := by
      rw [hg b hinsA.2.1 hinsB.2.1]
    rw [ld1_congr heq (hinsB.2.2 hhiB hinsB.2.1) (hinsA.2.2 hhiA hinsA.2.1)]
    exact ⟨rfl, hbp.set_pres _ hinsA.1 hinsB.1 hhiA hhiB, rfl, hstk, rfl, hpool⟩
  case st1 =>
    have heq : (Frame.get hiB _ hinsB.2.1 hhiB).toUSize =
        (Frame.get hiA _ hinsA.2.1 hhiA).toUSize :=
      congrArg UInt64.toUSize (hg _ hinsA.2.1 hinsB.2.1)
    rw [hg _ hinsA.1, st1_congr _ heq (hinsB.2.2 hhiB hinsB.2.1) (hinsA.2.2 hhiA hinsA.2.1)]
    exact ⟨rfl, hbp, rfl, hstk, rfl, hpool⟩
  case st2 =>
    simp only [Bool.false_eq_true, ↓reduceDIte]
    have heq : (Frame.get hiB _ hinsB.2.1 hhiB).toUSize =
        (Frame.get hiA _ hinsA.2.1 hhiA).toUSize :=
      congrArg UInt64.toUSize (hg _ hinsA.2.1 hinsB.2.1)
    rw [hg _ hinsA.1, st2_congr _ heq (hinsB.2.2 hhiB hinsB.2.1) (hinsA.2.2 hhiA hinsA.2.1) hmem]
    exact ⟨rfl, hbp, rfl, hstk, rfl, hpool⟩
  case st4 =>
    simp only [Bool.false_eq_true, ↓reduceDIte]
    have heq : (Frame.get hiB _ hinsB.2.1 hhiB).toUSize =
        (Frame.get hiA _ hinsA.2.1 hhiA).toUSize :=
      congrArg UInt64.toUSize (hg _ hinsA.2.1 hinsB.2.1)
    rw [hg _ hinsA.1, st4_congr _ heq (hinsB.2.2 hhiB hinsB.2.1) (hinsA.2.2 hhiA hinsA.2.1) hmem]
    exact ⟨rfl, hbp, rfl, hstk, rfl, hpool⟩
  case st8 =>
    simp only [Bool.false_eq_true, ↓reduceDIte]
    have heq : (Frame.get hiB _ hinsB.2.1 hhiB).toUSize =
        (Frame.get hiA _ hinsA.2.1 hhiA).toUSize :=
      congrArg UInt64.toUSize (hg _ hinsA.2.1 hinsB.2.1)
    rw [hg _ hinsA.1, st8_congr _ heq (hinsB.2.2 hhiB hinsB.2.1) (hinsA.2.2 hhiA hinsA.2.1) hmem]
    exact ⟨rfl, hbp, rfl, hstk, rfl, hpool⟩
  case st8d v b disp =>
    simp only [Bool.false_eq_true, ↓reduceDIte]
    have heq : (Frame.get hiB b hinsB.2.1 hhiB + disp).toUSize =
        (Frame.get hiA b hinsA.2.1 hhiA + disp).toUSize := by
      rw [hg b hinsA.2.1 hinsB.2.1]
    rw [hg v hinsA.1, st8_congr _ heq (hinsB.2.2 hhiB hinsB.2.1) (hinsA.2.2 hhiA hinsA.2.1) hmem]
    exact ⟨rfl, hbp, rfl, hstk, rfl, hpool⟩
  case st4x v b i disp =>
    simp only [Bool.false_eq_true, ↓reduceDIte]
    have heq : (Frame.get hiB b hinsB.2.1 hhiB +
        (Frame.get hiB i hinsB.2.2.1 hhiB <<< 2) + disp).toUSize =
        (Frame.get hiA b hinsA.2.1 hhiA +
        (Frame.get hiA i hinsA.2.2.1 hhiA <<< 2) + disp).toUSize := by
      rw [hg b hinsA.2.1 hinsB.2.1, hg i hinsA.2.2.1 hinsB.2.2.1]
    rw [hg v hinsA.1, st4_congr _ heq (hinsB.2.2.2 hhiB hinsB.2.1 hinsB.2.2.1)
      (hinsA.2.2.2 hhiA hinsA.2.1 hinsA.2.2.1) hmem]
    exact ⟨rfl, hbp, rfl, hstk, rfl, hpool⟩
  case st1x v b i disp =>
    have heq : (Frame.get hiB b hinsB.2.1 hhiB +
        Frame.get hiB i hinsB.2.2.1 hhiB + disp).toUSize =
        (Frame.get hiA b hinsA.2.1 hhiA +
        Frame.get hiA i hinsA.2.2.1 hhiA + disp).toUSize := by
      rw [hg b hinsA.2.1 hinsB.2.1, hg i hinsA.2.2.1 hinsB.2.2.1]
    rw [hg v hinsA.1, st1_congr _ heq (hinsB.2.2.2 hhiB hinsB.2.1 hinsB.2.2.1)
      (hinsA.2.2.2 hhiA hinsA.2.1 hinsA.2.2.1)]
    exact ⟨rfl, hbp, rfl, hstk, rfl, hpool⟩
  case st8x v b i disp =>
    simp only [Bool.false_eq_true, ↓reduceDIte]
    have heq : (Frame.get hiB b hinsB.2.1 hhiB +
        (Frame.get hiB i hinsB.2.2.1 hhiB <<< 3) + disp).toUSize =
        (Frame.get hiA b hinsA.2.1 hhiA +
        (Frame.get hiA i hinsA.2.2.1 hhiA <<< 3) + disp).toUSize := by
      rw [hg b hinsA.2.1 hinsB.2.1, hg i hinsA.2.2.1 hinsB.2.2.1]
    rw [hg v hinsA.1, st8_congr _ heq (hinsB.2.2.2 hhiB hinsB.2.1 hinsB.2.2.1)
      (hinsA.2.2.2 hhiA hinsA.2.1 hinsA.2.2.1) hmem]
    exact ⟨rfl, hbp, rfl, hstk, rfl, hpool⟩
  case st4d v b disp =>
    simp only [Bool.false_eq_true, ↓reduceDIte]
    have heq : (Frame.get hiB b hinsB.2.1 hhiB + disp).toUSize =
        (Frame.get hiA b hinsA.2.1 hhiA + disp).toUSize := by
      rw [hg b hinsA.2.1 hinsB.2.1]
    rw [hg v hinsA.1, st4_congr _ heq (hinsB.2.2 hhiB hinsB.2.1) (hinsA.2.2 hhiA hinsA.2.1) hmem]
    exact ⟨rfl, hbp, rfl, hstk, rfl, hpool⟩
  case st1d v b disp =>
    have heq : (Frame.get hiB b hinsB.2.1 hhiB + disp).toUSize =
        (Frame.get hiA b hinsA.2.1 hhiA + disp).toUSize := by
      rw [hg b hinsA.2.1 hinsB.2.1]
    rw [hg v hinsA.1, st1_congr _ heq (hinsB.2.2 hhiB hinsB.2.1) (hinsA.2.2 hhiA hinsA.2.1)]
    exact ⟨rfl, hbp, rfl, hstk, rfl, hpool⟩
  case jvgt b i tgt =>
    have heq : (Frame.get hiB b hinsB.1 hhiB + Frame.get hiB i hinsB.2.1 hhiB).toUSize =
        (Frame.get hiA b hinsA.1 hhiA + Frame.get hiA i hinsA.2.1 hhiA).toUSize := by
      rw [hg b hinsA.1 hinsB.1, hg i hinsA.2.1 hinsB.2.1]
    rw [ld1_congr heq (hinsB.2.2 hhiB hinsB.1 hinsB.2.1) (hinsA.2.2 hhiA hinsA.1 hinsA.2.1)]
    exact ⟨rfl, hbp, rfl, hstk, rfl, hpool⟩
  case jvge b i tgt =>
    have heq : (Frame.get hiB b hinsB.1 hhiB + Frame.get hiB i hinsB.2.1 hhiB).toUSize =
        (Frame.get hiA b hinsA.1 hhiA + Frame.get hiA i hinsA.2.1 hhiA).toUSize := by
      rw [hg b hinsA.1 hinsB.1, hg i hinsA.2.1 hinsB.2.1]
    rw [ld1_congr heq (hinsB.2.2 hhiB hinsB.1 hinsB.2.1) (hinsA.2.2 hhiA hinsA.1 hinsA.2.1)]
    exact ⟨rfl, hbp, rfl, hstk, rfl, hpool⟩
  case incjlt i lim tgt =>
    obtain ⟨hpc_eq, hbp'⟩ := incjlt_prefix hbp hhiA hhiB i lim hinsA.1 hinsA.2
      hinsB.1 hinsB.2 tgt.toUSize pc
    exact ⟨hpc_eq, hbp', rfl, hstk, rfl, hpool⟩

private theorem stepLoop_preserves_prefix {P : Prog} {s : State} {c : LoopCfg}
    (hs : SafeStep P s) (hsp : StatePrefix s c) :
    ∃ (hc : PoolSafe P c),
      match stepSafe P s hs, stepLoop P c hc with
      | .done rsA memA, .done rsB memB => rsB = rsA ∧ memB = memA
      | .next s', .next pc' hi' mem' ctl' => StatePrefix s' ⟨pc', hi', mem', ctl'⟩
      | _, _ => False := by
  rcases s with ⟨pc, hiA, mem, stkA, rc⟩
  rcases c with ⟨pcB, hiB, memB, ⟨stkB, pool, rcB, poolLen⟩⟩
  rcases hsp with ⟨rfl, hbp, rfl, hstk, rfl, hpool⟩
  have hpcB : pcB.toNat < P.code.size := hs.hpc
  have hmemB : memB.size < USize.size := hs.hmem
  have hhiB : hiB.size < USize.size := hbp.lt_usize
  have hinsB : InstrSafe P ⟨pcB, hiB, memB, stkB, rcB⟩ (P.code.uget pcB hpcB) :=
    instrSafe_of_bytePrefix hbp hstk hs.hhi _ hs.hins
  refine ⟨⟨hpcB, hmemB, hhiB, hpool, hinsB⟩, ?_⟩
  have hpref := stepSafeAux_prefix pcB hiA hiB memB stkA stkB pool rcB poolLen
    hs.hmem hs.hhi hhiB hbp hstk hpool (P.code.uget pcB hs.hpc) hs.hins hinsB
  unfold stepSafe stepLoop LoopOut.toStepOut
  cases hA : stepSafeAux P P.fns rfl pcB hiA memB ⟨stkA, [], rcB, 0⟩
      hs.hmem hs.hhi (fun _ hx => by cases hx) false (fun h => Bool.noConfusion h)
      (P.code.uget pcB hs.hpc) hs.hins with
  | done rsA memA =>
    rw [hA] at hpref
    cases hB : stepSafeAux P P.fns rfl pcB hiB memB ⟨stkB, pool, rcB, poolLen⟩
        hmemB hhiB hpool false (fun h => Bool.noConfusion h) (P.code.uget pcB hpcB) hinsB with
    | done rsB memB' => rw [hB] at hpref; exact hpref
    | next _ _ _ _ => rw [hB] at hpref; exact hpref
  | next pcA hiA' memA ctlA' =>
    rw [hA] at hpref
    cases hB : stepSafeAux P P.fns rfl pcB hiB memB ⟨stkB, pool, rcB, poolLen⟩
        hmemB hhiB hpool false (fun h => Bool.noConfusion h) (P.code.uget pcB hpcB) hinsB with
    | done _ _ => rw [hB] at hpref; exact hpref
    | next pcB' hiB' memB' ctlB' => rw [hB] at hpref; exact hpref

private theorem stackPrefix_refl {stk : List SavedFrame}
    (hok : ∀ f ∈ stk, f.hi.size < USize.size) : StackPrefix stk stk := by
  induction stk with
  | nil => trivial
  | cons f fs ih =>
    exact ⟨rfl, rfl, rfl, Frame.BytePrefix.refl (hok f (by simp)),
      ih fun g hg => hok g (by simp [hg])⟩

private theorem stepCold_is_next (P : Prog) (pc : USize) (hi mem : ByteArray) (ctl : CallStk)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (ins : Instr) (hins : InstrSafe P ⟨pc, hi, mem, ctl.stk, ctl.retCount⟩ ins) :
    ∃ pc' hi' mem' ctl', stepCold P pc hi mem ctl hmem hhi ins hins = .next pc' hi' mem' ctl' := by
  cases ins <;> exact ⟨_, _, _, _, rfl⟩

private theorem execRet_done_stk_nil {hi mem : ByteArray} {ctl : CallStk} {resBase : Slot}
    {hhi : hi.size < USize.size} {hpool : PoolOk ctl.pool}
    {hres : Frame.SliceOk hi resBase ctl.retCount}
    {hstk : match ctl.stk with
      | [] => True
      | saved :: _ =>
        saved.hi.size < USize.size ∧ Frame.SliceOk saved.hi saved.retBase ctl.retCount}
    {rs : List UInt64} {mem' : ByteArray}
    (hd : (execRet hi mem ctl resBase hhi hpool hres hstk).toStepOut = .done rs mem') :
    ctl.stk = [] := by
  rcases ctl with ⟨stk, pool, retCount, poolLen⟩
  cases stk with
  | nil => rfl
  | cons saved rest => cases hd

private theorem execRet_next_stk {hi mem : ByteArray} {ctl : CallStk} {resBase : Slot}
    {hhi : hi.size < USize.size} {hpool : PoolOk ctl.pool}
    {hres : Frame.SliceOk hi resBase ctl.retCount}
    {hstk : match ctl.stk with
      | [] => True
      | saved :: _ =>
        saved.hi.size < USize.size ∧ Frame.SliceOk saved.hi saved.retBase ctl.retCount}
    {s' : State}
    (hnext : (execRet hi mem ctl resBase hhi hpool hres hstk).toStepOut = .next s')
    (hok' : ∀ f ∈ s'.stk, f.hi.size < USize.size) :
    ∀ f ∈ ctl.stk, f.hi.size < USize.size := by
  rcases ctl with ⟨stk, pool, retCount, poolLen⟩
  cases stk with
  | nil => cases hnext
  | cons saved rest =>
    intro f hf
    simp only [execRet, LoopOut.toStepOut, StepOut.next.injEq] at hnext
    rcases List.mem_cons.mp hf with rfl | hf'
    · exact hstk.1
    · rw [← hnext] at hok'; exact hok' f hf'

private theorem finishAlloc_toStepOut_next (callee : FnInfo)
    (pc : USize) (hi mem : ByteArray) (stk : List SavedFrame)
    (argBase retBase : Slot) (retCount poolLen : UInt16)
    (hhi : hi.size < USize.size) (harg : Frame.SliceOk hi argBase callee.arity)
    (har : callee.arity.toNat ≤ callee.numSlots.toNat)
    (res : Frame.AllocRes) (hbp : Frame.BytePrefix (Frame.initRegs callee.numSlots) res.buf) :
    ∃ pc' hi' rc',
      (finishAlloc callee pc hi mem stk argBase retBase retCount poolLen hhi harg har
        res hbp).toStepOut =
        .next ⟨pc', hi', mem, ⟨pc + 1, hi, retBase, retCount⟩ :: stk, rc'⟩ := by
  cases res <;> exact ⟨_, _, _, rfl⟩

private theorem execCall_toStepOut_next (fns : Array FnInfo) (pc : USize) (hi mem : ByteArray)
    (ctl : CallStk) (fnIdx : UInt32) (argBase retBase : Slot)
    (hhi : hi.size < USize.size) (hpool : PoolOk ctl.pool) (hfn : fnIdx.toNat < fns.size)
    (harg : Frame.SliceOk hi argBase (fns[fnIdx.toNat]).arity)
    (har : (fns[fnIdx.toNat]).arity.toNat ≤ (fns[fnIdx.toNat]).numSlots.toNat) :
    ∃ pc' hi' rc',
      (execCall fns pc hi mem ctl fnIdx argBase retBase hhi hpool hfn harg har).toStepOut =
        .next ⟨pc', hi', mem, ⟨pc + 1, hi, retBase, ctl.retCount⟩ :: ctl.stk, rc'⟩ := by
  have hfn' : fnIdx.toUSize.toNat < fns.size := by rw [u32_toUSize_toNat]; exact hfn
  have hcallee : fns.uget fnIdx.toUSize hfn' = fns[fnIdx.toNat] := fns_uget_eq fns fnIdx hfn hfn'
  rcases ctl with ⟨stk, pool, retCount, poolLen⟩
  exact finishAlloc_toStepOut_next _ pc hi mem stk argBase retBase retCount poolLen
    hhi (hcallee ▸ harg) (hcallee ▸ har) _ _

private theorem execCall_next_stk {fns : Array FnInfo} {pc : USize} {hi mem : ByteArray}
    {ctl : CallStk} {fnIdx : UInt32} {argBase retBase : Slot}
    {hhi : hi.size < USize.size} {hpool : PoolOk ctl.pool}
    {hfn : fnIdx.toNat < fns.size}
    {harg : Frame.SliceOk hi argBase (fns[fnIdx.toNat]).arity}
    {har : (fns[fnIdx.toNat]).arity.toNat ≤ (fns[fnIdx.toNat]).numSlots.toNat}
    {s' : State}
    (hnext : (execCall fns pc hi mem ctl fnIdx argBase retBase
      hhi hpool hfn harg har).toStepOut = .next s')
    (hok' : ∀ f ∈ s'.stk, f.hi.size < USize.size) :
    ∀ f ∈ ctl.stk, f.hi.size < USize.size := by
  obtain ⟨pc', hi', rc', heq⟩ := execCall_toStepOut_next fns pc hi mem ctl fnIdx argBase retBase
    hhi hpool hfn harg har
  rw [heq, StepOut.next.injEq] at hnext
  rw [← hnext] at hok'
  exact fun f hf => hok' f (List.mem_cons_of_mem _ hf)

private theorem stepSafe_done_stk_nil {P : Prog} {s : State} {hs : SafeStep P s}
    {rs : List UInt64} {mem : ByteArray} (hd : stepSafe P s hs = .done rs mem) :
    s.stk = [] := by
  unfold stepSafe at hd
  have hgen : ∀ (ins : Instr) (hins : InstrSafe P s ins),
      (stepSafeAux P P.fns rfl s.pc s.hi s.mem ⟨s.stk, [], s.retCount, 0⟩ hs.hmem hs.hhi
        (fun _ hx => by cases hx) false (fun h => Bool.noConfusion h) ins hins).toStepOut =
        .done rs mem → s.stk = [] := by
    intro ins hins heq
    cases ins <;> dsimp only [stepSafeAux] at heq
    case ret => exact execRet_done_stk_nil heq
    case call =>
      obtain ⟨pc', hi', rc', hne⟩ := execCall_toStepOut_next P.fns s.pc s.hi s.mem
        ⟨s.stk, [], s.retCount, 0⟩ _ _ _ hs.hhi (fun _ hx => by cases hx) hins.1
        (hins.2 hins.1).1 (hins.2 hins.1).2
      rw [hne] at heq
      cases heq
    case trap => exact False.elim hins
    case umulw =>
      split at heq
      · cases heq
      · split at heq <;> cases heq
    all_goals
      simp only [LoopOut.toStepOut, Bool.false_eq_true, ↓reduceDIte] at heq
      first
      | cases heq
      | (obtain ⟨_, _, _, _, hc⟩ := stepCold_is_next P s.pc s.hi s.mem
           ⟨s.stk, [], s.retCount, 0⟩ hs.hmem hs.hhi _ hins
         rw [hc] at heq; cases heq)
  exact hgen _ hs.hins hd

private theorem stepSafe_next_stk {P : Prog} {s s' : State} {hs : SafeStep P s}
    (hnext : stepSafe P s hs = .next s')
    (hok' : ∀ f ∈ s'.stk, f.hi.size < USize.size) :
    ∀ f ∈ s.stk, f.hi.size < USize.size := by
  unfold stepSafe at hnext
  have hgen : ∀ (ins : Instr) (hins : InstrSafe P s ins),
      (stepSafeAux P P.fns rfl s.pc s.hi s.mem ⟨s.stk, [], s.retCount, 0⟩ hs.hmem hs.hhi
        (fun _ hx => by cases hx) false (fun h => Bool.noConfusion h) ins hins).toStepOut =
        .next s' → ∀ f ∈ s.stk, f.hi.size < USize.size := by
    intro ins hins heq f hf
    cases ins <;> dsimp only [stepSafeAux] at heq
    case ret => exact execRet_next_stk heq hok' f hf
    case call => exact execCall_next_stk heq hok' f hf
    case trap => exact False.elim hins
    case umulw =>
      split at heq
      · simp only [LoopOut.toStepOut, StepOut.next.injEq] at heq
        rw [← heq] at hok'; exact hok' f hf
      · split at heq <;>
          (simp only [LoopOut.toStepOut, StepOut.next.injEq] at heq
           rw [← heq] at hok'; exact hok' f hf)
    all_goals
      simp only [LoopOut.toStepOut, Bool.false_eq_true, ↓reduceDIte] at heq
      first
      | (cases heq; exact hok' f hf)
      | (obtain ⟨_, _, _, _, hc⟩ := stepCold_is_next P s.pc s.hi s.mem
           ⟨s.stk, [], s.retCount, 0⟩ hs.hmem hs.hhi _ hins
         rw [hc] at heq; cases heq; exact hok' f hf)
  exact hgen _ hs.hins hnext

private theorem safeHaltsIn_stk_lt_usize (P : Prog) :
    ∀ {n : Nat} {s : State}, SafeHaltsIn P n s → ∀ f ∈ s.stk, f.hi.size < USize.size
  | 0, s, .zero hs hdone => by
    obtain ⟨rs, mem, hd⟩ := hdone
    intro f hf
    rw [stepSafe_done_stk_nil hd] at hf
    cases hf
  | n + 1, s, .succ hs hnext => by
    cases hres : stepSafe P s hs with
    | done _ _ =>
      intro f hf
      rw [stepSafe_done_stk_nil hres] at hf
      cases hf
    | next s' =>
      exact stepSafe_next_stk hres (safeHaltsIn_stk_lt_usize P (hnext s' hres))

private theorem poolHaltsIn_of_safeHaltsIn (P : Prog) :
    ∀ {n : Nat} {s : State} {c : LoopCfg},
      SafeHaltsIn P n s → StatePrefix s c → PoolHaltsIn P n c
  | 0, s, c, .zero hs hdone, hsp => by
    obtain ⟨rs, mem, hd⟩ := hdone
    obtain ⟨hc, hmatch⟩ := stepLoop_preserves_prefix hs hsp
    rw [hd] at hmatch
    cases hB : stepLoop P c hc with
    | next _ _ _ _ => rw [hB] at hmatch; exact False.elim hmatch
    | done rsB memB =>
      rw [hB] at hmatch
      exact .zero hc ⟨rsB, memB, hB⟩
  | n + 1, s, c, .succ hs hnext, hsp => by
    obtain ⟨hc, hmatch⟩ := stepLoop_preserves_prefix hs hsp
    refine .succ hc fun pc' hi' mem' ctl' hB => ?_
    rw [hB] at hmatch
    cases hA : stepSafe P s hs with
    | done _ _ => rw [hA] at hmatch; exact False.elim hmatch
    | next s' =>
      rw [hA] at hmatch
      exact poolHaltsIn_of_safeHaltsIn P (hnext s' hA) hmatch

public theorem PoolHalts.of_safeHalts {P : Prog} {s : State} (h : SafeHalts P s) :
    PoolHalts P ⟨s.pc, s.hi, s.mem, ⟨s.stk, [], s.retCount, 0⟩⟩ := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, poolHaltsIn_of_safeHaltsIn P hn ?_⟩
  exact ⟨rfl, Frame.BytePrefix.refl (SafeHalts.safeStep ⟨n, hn⟩).hhi, rfl,
    stackPrefix_refl (safeHaltsIn_stk_lt_usize P hn), rfl, fun _ hx => by cases hx⟩

/-- Fuel-free proof-carrying VM execution loop with unpacked `code := P.code`, `fns := P.fns`,
unboxed loop-carried state + bundled `ctl : CallStk` (`≤ 6` C args in `runSafeLoop___redArg`),
and erased 40-bit BasicAA memory-size invariant `h40 : mem.size < 2 ^ 40`. -/
@[expose] public def runSafeLoop (P : Prog) (code : Array Instr) (hcode : code = P.code)
    (fns : Array FnInfo) (hfns : fns = P.fns)
    (pc : USize) (hi mem : ByteArray) (ctl : CallStk)
    (h40 : mem.size < 2 ^ 40)
    (h : PoolHalts P ⟨pc, hi, mem, ctl⟩) : List UInt64 × ByteArray :=
  have hs := h.poolSafe
  have hpc : pc.toNat < code.size := hcode ▸ hs.hpc
  have hins : InstrSafe P ⟨pc, hi, mem, ctl.stk, ctl.retCount⟩ (code.uget pc hpc) := by
    subst hcode; exact hs.hins
  match hres : stepSafeAux P fns hfns pc hi mem ctl hs.hmem hs.hhi hs.hpool true (fun _ => h40)
      (code.uget pc hpc) hins with
  | .done rs mem' => (rs, mem')
  | .next pc' hi' mem' ctl' =>
    have hres' : stepLoop P ⟨pc, hi, mem, ctl⟩ hs = .next pc' hi' mem' ctl' :=
      (stepLoop40_eq_stepLoop P code hcode fns hfns ⟨pc, hi, mem, ctl⟩ hs h40 hpc hins).symm.trans
        hres
    have h40' : mem'.size < 2 ^ 40 := by
      have hsz := stepLoop_mem_size P ⟨pc, hi, mem, ctl⟩ hs
      rw [hres'] at hsz
      exact hsz.symm ▸ h40
    runSafeLoop P code hcode fns hfns pc' hi' mem' ctl' h40' (h.next hres')
termination_by (⟨⟨pc, hi, mem, ctl⟩, h⟩ : { c : LoopCfg // PoolHalts P c })
decreasing_by exact hres'

private theorem runSafeLoop_eq_slow_in (P : Prog) :
    ∀ {n : Nat} {code : Array Instr} (hcode : code = P.code)
      {fns : Array FnInfo} (hfns : fns = P.fns)
      {s : State} {c : LoopCfg}
      (_hn : SafeHaltsIn P n s) (_ : StatePrefix s c)
      (h40 : c.mem.size < 2 ^ 40) (hc : PoolHalts P c) (h : SafeHalts P s),
      runSafeLoop P code hcode fns hfns c.pc c.hi c.mem c.ctl h40 hc =
      runSafeSlow P s.pc s.hi s.mem s.stk s.retCount h
  | 0, code, hcode, fns, hfns, s, c, .zero hs hdone, hsp, h40, hc, h => by
    subst hcode; subst hfns
    obtain ⟨rs, mem', hd⟩ := hdone
    obtain ⟨hc', hmatch⟩ := stepLoop_preserves_prefix h.safeStep hsp
    have hstepEq := stepLoop40_eq_stepLoop P P.code rfl P.fns rfl c hc.poolSafe h40
      hc.poolSafe.hpc hc.poolSafe.hins
    have hd' : stepSafe P s h.safeStep = .done rs mem' := hd
    rw [runSafeLoop, runSafeSlow]
    dsimp only
    split
    · next rs1 mem1 heq1 =>
      split
      · next rs2 mem2 heq2 =>
        have h1L : stepLoop P c hc.poolSafe = .done rs1 mem1 := hstepEq.symm.trans heq1
        have h1L' : stepLoop P c hc' = .done rs1 mem1 := h1L
        rw [heq2, h1L'] at hmatch
        exact Prod.ext hmatch.1 hmatch.2
      · next pc2 hi2 mem2 stk2 rc2 heq2 =>
        have hbad : StepOut.done rs mem' = .next ⟨pc2, hi2, mem2, stk2, rc2⟩ :=
          hd'.symm.trans heq2
        cases hbad
    · next pc1 hi1 mem1 ctl1 heq1 =>
      have h1L' : stepLoop P c hc' = .next pc1 hi1 mem1 ctl1 := hstepEq.symm.trans heq1
      rw [hd', h1L'] at hmatch
      exact False.elim hmatch
  | n + 1, code, hcode, fns, hfns, s, c, .succ hs hnext, hsp, h40, hc, h => by
    subst hcode; subst hfns
    obtain ⟨hc', hmatch⟩ := stepLoop_preserves_prefix h.safeStep hsp
    have hstepEq := stepLoop40_eq_stepLoop P P.code rfl P.fns rfl c hc.poolSafe h40
      hc.poolSafe.hpc hc.poolSafe.hins
    rw [runSafeLoop, runSafeSlow]
    dsimp only
    split
    · next rs1 mem1 heq1 =>
      split
      · next rs2 mem2 heq2 =>
        have h1L' : stepLoop P c hc' = .done rs1 mem1 := hstepEq.symm.trans heq1
        rw [heq2, h1L'] at hmatch
        exact Prod.ext hmatch.1 hmatch.2
      · next pc2 hi2 mem2 stk2 rc2 heq2 =>
        have h1L' : stepLoop P c hc' = .done rs1 mem1 := hstepEq.symm.trans heq1
        rw [heq2, h1L'] at hmatch
        exact False.elim hmatch
    · next pc1 hi1 mem1 ctl1 heq1 =>
      split
      · next rs2 mem2 heq2 =>
        have h1L' : stepLoop P c hc' = .next pc1 hi1 mem1 ctl1 := hstepEq.symm.trans heq1
        rw [heq2, h1L'] at hmatch
        exact False.elim hmatch
      · next pc2 hi2 mem2 stk2 rc2 heq2 =>
        have h1L' : stepLoop P c hc' = .next pc1 hi1 mem1 ctl1 := hstepEq.symm.trans heq1
        rw [heq2, h1L'] at hmatch
        exact runSafeLoop_eq_slow_in P rfl rfl (hnext _ heq2) hmatch _ _ (h.next heq2)

/-- `runSafeLoop` agrees identically with `runSafeSlow` (pool + 40-bit mask preserve results). -/
public theorem runSafeLoop_eq_slow (P : Prog) (code : Array Instr) (hcode : code = P.code)
    (fns : Array FnInfo) (hfns : fns = P.fns)
    (pc : USize) (hi mem : ByteArray) (stk : List SavedFrame) (retCount : UInt16)
    (h40 : mem.size < 2 ^ 40)
    (hc : PoolHalts P ⟨pc, hi, mem, ⟨stk, [], retCount, 0⟩⟩)
    (h : SafeHalts P ⟨pc, hi, mem, stk, retCount⟩) :
    runSafeLoop P code hcode fns hfns pc hi mem ⟨stk, [], retCount, 0⟩ h40 hc =
    runSafeSlow P pc hi mem stk retCount h := by
  obtain ⟨n, hn⟩ := h
  exact runSafeLoop_eq_slow_in P hcode hfns
    (s := ⟨pc, hi, mem, stk, retCount⟩) (c := ⟨pc, hi, mem, ⟨stk, [], retCount, 0⟩⟩) hn
    ⟨rfl, Frame.BytePrefix.refl (SafeHalts.safeStep ⟨n, hn⟩).hhi, rfl,
      stackPrefix_refl (safeHaltsIn_stk_lt_usize P hn), rfl, fun _ hx => by cases hx⟩
    h40 hc ⟨n, hn⟩

public theorem mem_lt_2p40_of_size_u64 {mem : ByteArray} (hsz : mem.size < USize.size)
    (hlt : mem.size.toUInt64 < (0x10000000000 : UInt64)) : mem.size < 2 ^ 40 := by
  have hlt64 : mem.size < 2 ^ 64 := Nat.lt_of_lt_of_le hsz USize.size_le
  rw [UInt64.lt_iff_toNat_lt] at hlt
  have h1 : mem.size.toUInt64.toNat = mem.size := by
    rw [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt64]
  have h2 : (0x10000000000 : UInt64).toNat = 2 ^ 40 := by decide
  omega

/-- Backward-compatible entry wrapper for `runSafeLoop` (erased `_lo : Unit` argument).
Checks `mem.size < 2^40` (`1 TiB`) once via `UInt64` compare (zero `Nat` bigint allocation,
zero `ByteArray` copy) and dispatches to the hot 6-register-arg `runSafeLoop` with `code := P.code`,
`fns := P.fns`, and an empty initial `ByteArray` frame pool. -/
@[expose, inline] public def runSafe (P : Prog) (pc : USize) (_lo : Unit) (hi mem : ByteArray)
    (stk : List SavedFrame) (retCount : UInt16)
    (h : SafeHalts P ⟨pc, hi, mem, stk, retCount⟩) : List UInt64 × ByteArray :=
  if hlt : mem.size.toUInt64 < (0x10000000000 : UInt64) then
    runSafeLoop P P.code rfl P.fns rfl pc hi mem ⟨stk, [], retCount, 0⟩
      (mem_lt_2p40_of_size_u64 h.safeStep.hmem hlt) (PoolHalts.of_safeHalts h)
  else
    runSafeSlow P pc hi mem stk retCount h

/-- `runSafe` agrees identically with `runSafeSlow` regardless of `mem.size < 2^40`. -/
public theorem runSafe_eq_slow (P : Prog) (pc : USize) (lo : Unit) (hi mem : ByteArray)
    (stk : List SavedFrame) (retCount : UInt16)
    (h : SafeHalts P ⟨pc, hi, mem, stk, retCount⟩) :
    runSafe P pc lo hi mem stk retCount h =
    runSafeSlow P pc hi mem stk retCount h := by
  unfold runSafe
  split
  · exact runSafeLoop_eq_slow ..
  · rfl

end VM

end LeanQbe.T.FastInterp
