/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Pack64
public import LeanQbe.T.FastInterp.Pack64Dec
public import LeanQbe.T.FastInterp.VM
public import LeanQbe.T.FastInterp.SuperOpLemmas

/-!
# Fuel-Free Packed 8-Byte Bytecode VM (`Pack64VM`)

Pure-Lean fuel-free packed VM (`runPackedSafe` / `runPackedLoop`) executing `PackedProg` (`Pack64`)
in a single tight `UInt8` dispatch loop (`disp41`: `0..40` + `255` dense primary table,
`41..111` secondary dispatch, `K=32` mined CFG-safe superinstructions) over pooled flat
`Frame` buffers and `Mem` linear memory, with `<= 6` register ABI arguments (`env`, `words`,
`pc`, `hi`, `mem`, `ctl`). Cold operations delegate via `@[noinline] stepPackCold`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

/-- Immutable packed VM runtime environment (`fns`, 64-bit `consts` pool, `cold` escape table). -/
public structure PackEnv where
  fns : Array FnInfo
  consts : ByteArray
  cold : Array Instr
  deriving Inhabited

@[expose, always_inline] public def packSext8 (x : UInt64) : Int64 :=
  ((x <<< (56 : UInt8).toUInt64).toInt64) >>> (56 : UInt8).toUInt64.toInt64

@[expose, always_inline] public def packSext8Cmp (a b : UInt64) : Bool :=
  packSext8 b ≤ packSext8 a

public theorem cast_hins {P : Prog} {s : VM.State} {i1 i2 : Instr}
    (heq : i1 = i2) (h : VM.InstrSafe P s i1) : VM.InstrSafe P s i2 :=
  heq ▸ h

public theorem pack_call_arg {P : Prog} {fns : Array FnInfo} (hfns : fns = P.fns)
    {s : VM.State} {fnIdx : UInt32} {ab rb : Slot}
    (h : VM.InstrSafe P s (.call fnIdx ab rb)) :
    fnIdx.toNat < fns.size := by
  cases hfns; exact h.1

public theorem pack_call_slice {P : Prog} {fns : Array FnInfo} (hfns : fns = P.fns)
    {s : VM.State} {fnIdx : UInt32} {ab rb : Slot}
    (h : VM.InstrSafe P s (.call fnIdx ab rb)) :
    Frame.SliceOk s.hi ab (fns[fnIdx.toNat]'(pack_call_arg hfns h)).arity := by
  cases hfns; exact (h.2 h.1).1

public theorem pack_call_ar {P : Prog} {fns : Array FnInfo} (hfns : fns = P.fns)
    {s : VM.State} {fnIdx : UInt32} {ab rb : Slot}
    (h : VM.InstrSafe P s (.call fnIdx ab rb)) :
    (fns[fnIdx.toNat]'(pack_call_arg hfns h)).arity.toNat ≤
      (fns[fnIdx.toNat]'(pack_call_arg hfns h)).numSlots.toNat := by
  cases hfns; exact (h.2 h.1).2

@[expose, always_inline] public def pg1 (w : ByteArray) (o : USize)
    (hf : o.toNat + 8 ≤ w.size) (hz : w.size < packWordsLimit)
    (hi : ByteArray) (hhi : hi.size < USize.size)
    (hs : Frame.SlotOk hi (ps1 w o hf hz)) : UInt64 :=
  Frame.get hi (ps1 w o hf hz) hs hhi

@[expose, always_inline] public def pg2 (w : ByteArray) (o : USize)
    (hf : o.toNat + 8 ≤ w.size) (hz : w.size < packWordsLimit)
    (hi : ByteArray) (hhi : hi.size < USize.size)
    (hs : Frame.SlotOk hi (ps2 w o hf hz)) : UInt64 :=
  Frame.get hi (ps2 w o hf hz) hs hhi

@[expose, always_inline] public def pg3 (w : ByteArray) (o : USize)
    (hf : o.toNat + 8 ≤ w.size) (hz : w.size < packWordsLimit)
    (hi : ByteArray) (hhi : hi.size < USize.size)
    (hs : Frame.SlotOk hi (ps3 w o hf hz)) : UInt64 :=
  Frame.get hi (ps3 w o hf hz) hs hhi

@[expose, always_inline] public def pg4 (w : ByteArray) (o : USize)
    (hf : o.toNat + 8 ≤ w.size) (hz : w.size < packWordsLimit)
    (hi : ByteArray) (hhi : hi.size < USize.size)
    (hs : Frame.SlotOk hi (ps4 w o hf hz)) : UInt64 :=
  Frame.get hi (ps4 w o hf hz) hs hhi

@[expose, always_inline] public def pg5 (w : ByteArray) (o : USize)
    (hf : o.toNat + 8 ≤ w.size) (hz : w.size < packWordsLimit)
    (hi : ByteArray) (hhi : hi.size < USize.size)
    (hs : Frame.SlotOk hi (ps5 w o hf hz)) : UInt64 :=
  Frame.get hi (ps5 w o hf hz) hs hhi

/-- Out-of-line cold instruction fallback delegating via `env.cold[idx]` directly to
`VM.stepSafeAux` (`6` runtime C arguments: `env`, `pc`, `hi`, `mem`, `ctl`, `idx`). -/
@[expose, noinline] public def stepPackCold (P : Prog) (env : PackEnv)
    (hfns : env.fns = P.fns) (pc : USize) (hi mem : ByteArray) (ctl : VM.CallStk)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size) (hpool : VM.PoolOk ctl.pool)
    (idx : UInt32) (hidx : idx.toNat < env.cold.size)
    (hsafe : VM.InstrSafe P ⟨pc, hi, mem, ctl.stk, ctl.retCount⟩ (env.cold[idx.toNat]'hidx)) :
    VM.LoopOut :=
  have hidx' : idx.toUSize.toNat < env.cold.size := pack_u32_toUSize_lt hidx
  have hsafe' : VM.InstrSafe P ⟨pc, hi, mem, ctl.stk, ctl.retCount⟩
      (env.cold.uget idx.toUSize hidx') := by
    simpa [Array.uget, UInt32.toNat_toUSize] using hsafe
  VM.stepSafeAux P env.fns hfns pc hi mem ctl hmem hhi hpool false
    (fun h => Bool.noConfusion h) (env.cold.uget idx.toUSize hidx') hsafe'


public theorem pack_pc_add1_toNat {P : Prog} {pp : PackedProg} (hm : checkMeta P pp = true)
    {pc : USize} (h : pc.toNat + 1 < P.code.size) :
    (pc + 1).toNat = pc.toNat + 1 := by
  have hc := checkMeta_code_lt hm
  unfold packCodeLimit at hc
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have h1_lt : 1 < 2 ^ System.Platform.numBits := by omega
  have hsum : pc.toNat + 1 < 2 ^ System.Platform.numBits := by omega
  have h1 : (1 : USize).toNat = 1 := by
    change 1 % USize.size = 1
    exact Nat.mod_eq_of_lt (by simpa [USize.size] using h1_lt)
  rw [USize.toNat_add, h1, Nat.mod_eq_of_lt hsum]

public theorem pack_pc_add2_toNat {P : Prog} {pp : PackedProg} (hm : checkMeta P pp = true)
    {pc : USize} (h : pc.toNat + 2 < P.code.size) :
    (pc + 2).toNat = pc.toNat + 2 := by
  have hc := checkMeta_code_lt hm
  unfold packCodeLimit at hc
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have h2_lt : 2 < 2 ^ System.Platform.numBits := by omega
  have hsum : pc.toNat + 2 < 2 ^ System.Platform.numBits := by omega
  have h2 : (2 : USize).toNat = 2 := by
    change 2 % USize.size = 2
    exact Nat.mod_eq_of_lt (by simpa [USize.size] using h2_lt)
  rw [USize.toNat_add, h2, Nat.mod_eq_of_lt hsum]

public theorem superDescOfOp?_baseKind (k : BaseKind) : superDescOfOp? k.opcode = none := by
  cases k <;> decide

private theorem pb0_eq_getElem {w : ByteArray} {off : USize} {idx : Nat}
    (hf : off.toNat + 8 ≤ w.size) (hi : idx = off.toNat) :
    @pb0 w off hf = w[idx]'(by omega) := by
  cases hi; rfl

public theorem decodeBase_of_op {P : Prog} {pp : PackedProg}
    (hchk : checkPacked P pp = true) {w : ByteArray} (hw : w = pp.words)
    {pc : USize} (hpc : pc.toNat < P.code.size)
    (hf : (pc * 8).toNat + 8 ≤ w.size) {op : UInt8}
    (hOp : @pb0 w (pc * 8) hf = op) (hns : superDescOfOp? op = none) :
    decodeWord w pp.consts pp.cold (pc * 8) hf
      (hw ▸ checkMeta_words_lt (checkPacked_sound hchk).1) = some (P.code.uget pc hpc) := by
  subst hw
  exact decodeWord_of_checkPacked_base hchk hpc (hOp ▸ hns)

/-- Multi-step transition relation connecting `stepPacked` (`1`, `2`, or `3` VM steps) to
`VM.stepLoop`. -/
public inductive PackedStepRel (P : Prog) : VM.LoopCfg → VM.LoopOut → Prop where
  | one {c : VM.LoopCfg} (hc : VM.PoolSafe P c) (out : VM.LoopOut) :
      VM.stepLoop P c hc = out → PackedStepRel P c out
  | trans {c c1 : VM.LoopCfg} (hc : VM.PoolSafe P c)
      (h1 : VM.stepLoop P c hc = .next c1.pc c1.hi c1.mem c1.ctl) (out : VM.LoopOut) :
      PackedStepRel P c1 out → PackedStepRel P c out

private theorem packedStepRel_next_aux {P : Prog} {c : VM.LoopCfg} {out : VM.LoopOut}
    (hrel : PackedStepRel P c out) (h : VM.PoolHalts P c)
    {pc' : USize} {hi' mem' : ByteArray} {ctl' : VM.CallStk}
    (hout : out = .next pc' hi' mem' ctl') :
    ∃ h' : VM.PoolHalts P ⟨pc', hi', mem', ctl'⟩,
      Relation.TransGen (VM.PoolRel P) ⟨⟨pc', hi', mem', ctl'⟩, h'⟩ ⟨c, h⟩ := by
  induction hrel with
  | one hc _ hstep =>
    have hstep' : VM.stepLoop P _ hc = .next pc' hi' mem' ctl' := hstep.trans hout
    exact ⟨h.next hstep', Relation.TransGen.single hstep'⟩
  | trans hc h1 _ rest ih =>
    have h1' := h.next h1
    obtain ⟨h', htr⟩ := ih h1' hout
    exact ⟨h', Relation.TransGen.tail htr h1⟩

/-- Stepping forward along `PackedStepRel` preserves `PoolHalts` and descends in
`Relation.TransGen (VM.PoolRel P)`. -/
public theorem PackedStepRel.next {P : Prog} {c : VM.LoopCfg} (h : VM.PoolHalts P c)
    {pc' : USize} {hi' mem' : ByteArray} {ctl' : VM.CallStk}
    (hrel : PackedStepRel P c (.next pc' hi' mem' ctl')) :
    ∃ h' : VM.PoolHalts P ⟨pc', hi', mem', ctl'⟩,
      Relation.TransGen (VM.PoolRel P) ⟨⟨pc', hi', mem', ctl'⟩, h'⟩ ⟨c, h⟩ :=
  packedStepRel_next_aux hrel h rfl

public theorem superPair_info {P : Prog} {pp : PackedProg}
    (hchk : checkPacked P pp = true) {w : ByteArray} (hw : w = pp.words)
    {pc : USize} (hpc : pc.toNat < P.code.size)
    (hf1 : (pc * 8).toNat + 8 ≤ w.size) {k1 k2 : BaseKind}
    (hd : ∃ desc, superDescOfOp? (@pb0 w (pc * 8) hf1) = some desc ∧
      desc.shape = .pair k1 k2) :
    ∃ (_ : pc.toNat + 1 < P.code.size)
      (hf2 : ((pc + 1) * 8).toNat + 8 ≤ w.size),
      @pb0 w ((pc + 1) * 8) hf2 = k2.opcode ∧
      P.code.uget pc hpc =
        decodeBaseWord k1 w (pc * 8) hf1 (hw ▸ checkMeta_words_lt (checkPacked_sound hchk).1) := by
  subst hw
  have hm := (checkPacked_sound hchk).1
  obtain ⟨desc, hdesc, hshape⟩ := hd
  have hcode1 : P.code.uget pc hpc =
      decodeBaseWord k1 pp.words (pc * 8) hf1 (checkMeta_words_lt hm) := by
    have hraw := decodeBaseWord_of_checkPacked hchk hpc hdesc
    rw [hshape] at hraw
    exact hraw.symm
  have ⟨hwv, hvs⟩ := verifySuperWords_sound (checkPacked_verifySuperWords hchk)
  have hidx1 : pc.toNat * 8 = (pc * 8).toNat := (pack_pc_mul8_toNat hm hpc).symm
  have hdescW : superDescOfOp? (pp.words[pc.toNat * 8]'(by omega)) = some desc := by
    rw [← pb0_eq_getElem hf1 hidx1]; exact hdesc
  have hmatch := hvs pc.toNat hpc desc hdescW
  rw [hshape] at hmatch
  obtain ⟨_h1Nat, _, _, hbyte2⟩ := hmatch
  have hpc1 : (pc + 1).toNat < P.code.size := by
    rw [pack_pc_add1_toNat hm _h1Nat]; exact _h1Nat
  have hf2 : ((pc + 1) * 8).toNat + 8 ≤ pp.words.size := by
    rw [pack_pc_mul8_toNat hm hpc1, hwv]; omega
  have hidx2 : (pc.toNat + 1) * 8 = ((pc + 1) * 8).toNat := by
    rw [pack_pc_mul8_toNat hm hpc1, pack_pc_add1_toNat hm _h1Nat]
  have hop2 : @pb0 pp.words ((pc + 1) * 8) hf2 = k2.opcode := by
    rw [pb0_eq_getElem hf2 hidx2]; exact hbyte2
  exact ⟨_h1Nat, hf2, hop2, hcode1⟩

public theorem superTriple_info {P : Prog} {pp : PackedProg}
    (hchk : checkPacked P pp = true) {w : ByteArray} (hw : w = pp.words)
    {pc : USize} (hpc : pc.toNat < P.code.size)
    (hf1 : (pc * 8).toNat + 8 ≤ w.size) {k1 k2 k3 : BaseKind}
    (hd : ∃ desc, superDescOfOp? (@pb0 w (pc * 8) hf1) = some desc ∧
      desc.shape = .triple k1 k2 k3) :
    ∃ (_ : pc.toNat + 2 < P.code.size)
      (hf2 : ((pc + 1) * 8).toNat + 8 ≤ w.size)
      (hf3 : ((pc + 2) * 8).toNat + 8 ≤ w.size),
      @pb0 w ((pc + 1) * 8) hf2 = k2.opcode ∧
      @pb0 w ((pc + 2) * 8) hf3 = k3.opcode ∧
      P.code.uget pc hpc =
        decodeBaseWord k1 w (pc * 8) hf1 (hw ▸ checkMeta_words_lt (checkPacked_sound hchk).1) := by
  subst hw
  have hm := (checkPacked_sound hchk).1
  obtain ⟨desc, hdesc, hshape⟩ := hd
  have hcode1 : P.code.uget pc hpc =
      decodeBaseWord k1 pp.words (pc * 8) hf1 (checkMeta_words_lt hm) := by
    have hraw := decodeBaseWord_of_checkPacked hchk hpc hdesc
    rw [hshape] at hraw
    exact hraw.symm
  have ⟨hwv, hvs⟩ := verifySuperWords_sound (checkPacked_verifySuperWords hchk)
  have hidx1 : pc.toNat * 8 = (pc * 8).toNat := (pack_pc_mul8_toNat hm hpc).symm
  have hdescW : superDescOfOp? (pp.words[pc.toNat * 8]'(by omega)) = some desc := by
    rw [← pb0_eq_getElem hf1 hidx1]; exact hdesc
  have hmatch := hvs pc.toNat hpc desc hdescW
  rw [hshape] at hmatch
  obtain ⟨_h2Nat, _, _, _, _, hbyte2, hbyte3⟩ := hmatch
  have hpc1 : (pc + 1).toNat < P.code.size := by
    rw [pack_pc_add1_toNat hm (by omega)]; omega
  have hpc2 : (pc + 2).toNat < P.code.size := by
    rw [pack_pc_add2_toNat hm _h2Nat]; exact _h2Nat
  have hf2 : ((pc + 1) * 8).toNat + 8 ≤ pp.words.size := by
    rw [pack_pc_mul8_toNat hm hpc1, hwv]; omega
  have hf3 : ((pc + 2) * 8).toNat + 8 ≤ pp.words.size := by
    rw [pack_pc_mul8_toNat hm hpc2, hwv]; omega
  have hidx2 : (pc.toNat + 1) * 8 = ((pc + 1) * 8).toNat := by
    rw [pack_pc_mul8_toNat hm hpc1, pack_pc_add1_toNat hm (by omega)]
  have hidx3 : (pc.toNat + 2) * 8 = ((pc + 2) * 8).toNat := by
    rw [pack_pc_mul8_toNat hm hpc2, pack_pc_add2_toNat hm _h2Nat]
  have hop2 : @pb0 pp.words ((pc + 1) * 8) hf2 = k2.opcode := by
    rw [pb0_eq_getElem hf2 hidx2]; exact hbyte2
  have hop3 : @pb0 pp.words ((pc + 2) * 8) hf3 = k3.opcode := by
    rw [pb0_eq_getElem hf3 hidx3]; exact hbyte3
  exact ⟨_h2Nat, hf2, hf3, hop2, hop3, hcode1⟩

public theorem baseWord_code_at_off {P : Prog} {pp : PackedProg}
    (hchk : checkPacked P pp = true) {w : ByteArray} (hw : w = pp.words)
    {pc' : USize} (hpc' : pc'.toNat < P.code.size)
    (hf' : (pc' * 8).toNat + 8 ≤ w.size) {k : BaseKind}
    (hop : @pb0 w (pc' * 8) hf' = k.opcode) :
    P.code.uget pc' hpc' =
      decodeBaseWord k w (pc' * 8) hf' (hw ▸ checkMeta_words_lt (checkPacked_sound hchk).1) := by
  subst hw
  have hdec := decodeWord_of_checkPacked_base hchk hpc' (hop ▸ superDescOfOp?_baseKind k)
  exact decodeBaseWord_of_decodeWord hop hdec

private theorem pack_u8_eq_iff (a b : UInt8) : (a = b) ↔ a.toNat = b.toNat :=
  ⟨congrArg UInt8.toNat, UInt8.toNat.inj⟩

private theorem superDescOfOp?_some_cases {op : UInt8} {d : SuperDesc}
    (h : superDescOfOp? op = some d) :
    op.toNat ≤ 40 ∨
      op ∈ ([43, 49, 52, 53, 54, 55, 56, 59, 60, 62, 63, 64, 69, 71, 73, 76, 79] : List UInt8) := by
  cases hidx : superIdxOfOp? op with
  | none =>
    unfold superDescOfOp? at h
    rw [hidx] at h
    cases h
  | some _ =>
    unfold superIdxOfOp? at hidx
    split at hidx <;> cases hidx <;>
      first | exact Or.inl (by decide) | exact Or.inr (by simp)

/-- Generic `@[always_inline]` pair superinstruction executor wired to `execSuperPair`. -/
@[expose, always_inline] public def stepSuperPair (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (w : ByteArray) (hw : w = pp.words)
    (pc : USize) (hi mem : ByteArray) (ctl : VM.CallStk)
    (hp : VM.PoolHalts P ⟨pc, hi, mem, ctl⟩)
    (hf1 : (pc * 8).toNat + 8 ≤ w.size)
    (k1 k2 : BaseKind) (hft1 : k1.isFallthrough = true)
    (hd : ∃ desc, superDescOfOp? (@pb0 w (pc * 8) hf1) = some desc ∧
      desc.shape = .pair k1 k2) : VM.LoopOut :=
  have hm := (checkPacked_sound hchk).1
  have hz : w.size < packWordsLimit := hw ▸ checkMeta_words_lt hm
  have hs := hp.poolSafe
  have hinfo := superPair_info hchk hw hs.hpc hf1 hd
  have hf2 : ((pc + 1) * 8).toNat + 8 ≤ w.size := hinfo.2.1
  have hop2 : @pb0 w ((pc + 1) * 8) hf2 = k2.opcode := hinfo.2.2.1
  have hcode1 := hinfo.2.2.2
  have hins1 : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ (decodeBaseWord k1 w (pc * 8) hf1 hz) :=
    instrSafe_decodeBaseWord_irrel k1 w (pc * 8) hf1 hz pc pc hi mem ctl.stk [] ctl.retCount 0
      (hcode1 ▸ hs.hins)
  have hstep2 : ∀ (hi1 mem1 : ByteArray),
      VM.stepSafeAux P P.fns rfl pc hi mem ⟨[], [], 0, 0⟩ hs.hmem hs.hhi superNilPoolOk false
        (fun h => Bool.noConfusion h) (decodeBaseWord k1 w (pc * 8) hf1 hz) hins1 =
        .next (pc + 1) hi1 mem1 ⟨[], [], 0, 0⟩ →
      VM.InstrSafe P ⟨pc + 1, hi1, mem1, [], 0⟩
        (decodeBaseWord k2 w ((pc + 1) * 8) hf2 hz) := fun hi1 mem1 haux1 =>
    have hloop1 : VM.stepLoop P ⟨pc, hi, mem, ctl⟩ hs = .next (pc + 1) hi1 mem1 ctl :=
      stepLoop_of_baseAux hs hcode1 haux1
    have hp1 := hp.next hloop1
    have hcode2 := baseWord_code_at_off hchk hw hp1.poolSafe.hpc hf2 hop2
    instrSafe_decodeBaseWord_irrel k2 w ((pc + 1) * 8) hf2 hz (pc + 1) (pc + 1) hi1 mem1
      ctl.stk [] ctl.retCount 0 (hcode2 ▸ hp1.poolSafe.hins)
  execSuperPair P k1 k2 hft1 w (pc * 8) ((pc + 1) * 8) hf1 hf2 hz pc hi mem hs.hhi hs.hmem
    hins1 hstep2 fun _ _ _ _ _ pc2 hi2 mem2 _ _ _ _ _ => .next pc2 hi2 mem2 ctl

private theorem stepSuperPair_sound (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (w : ByteArray) (hw : w = pp.words)
    (pc : USize) (hi mem : ByteArray) (ctl : VM.CallStk)
    (hp : VM.PoolHalts P ⟨pc, hi, mem, ctl⟩)
    (hf1 : (pc * 8).toNat + 8 ≤ w.size)
    (k1 k2 : BaseKind) (hft1 : k1.isFallthrough = true)
    (hd : ∃ desc, superDescOfOp? (@pb0 w (pc * 8) hf1) = some desc ∧
      desc.shape = .pair k1 k2) :
    PackedStepRel P ⟨pc, hi, mem, ctl⟩
      (stepSuperPair P pp hchk w hw pc hi mem ctl hp hf1 k1 k2 hft1 hd) := by
  have hinfo := superPair_info hchk hw hp.poolSafe.hpc hf1 hd
  have hf2 := hinfo.2.1
  have hop2 := hinfo.2.2.1
  have hcode1 := hinfo.2.2.2
  unfold stepSuperPair
  apply execSuperPair_spec
  intro _ hi1 mem1 _ _ pc2 hi2 mem2 _ _ _ haux1 haux2
  have hloop1 := stepLoop_of_baseAux hp.poolSafe hcode1 haux1
  have hp1 := hp.next hloop1
  have hcode2 := baseWord_code_at_off hchk hw hp1.poolSafe.hpc hf2 hop2
  have hloop2 := stepLoop_of_baseAux hp1.poolSafe hcode2 haux2
  exact PackedStepRel.trans hp.poolSafe hloop1 (.next pc2 hi2 mem2 ctl)
    (PackedStepRel.one hp1.poolSafe (.next pc2 hi2 mem2 ctl) hloop2)

/-- Generic `@[always_inline]` triple superinstruction executor wired to `execSuperTriple`. -/
@[expose, always_inline] public def stepSuperTriple (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (w : ByteArray) (hw : w = pp.words)
    (pc : USize) (hi mem : ByteArray) (ctl : VM.CallStk)
    (hp : VM.PoolHalts P ⟨pc, hi, mem, ctl⟩)
    (hf1 : (pc * 8).toNat + 8 ≤ w.size)
    (k1 k2 k3 : BaseKind) (hft1 : k1.isFallthrough = true) (hft2 : k2.isFallthrough = true)
    (hd : ∃ desc, superDescOfOp? (@pb0 w (pc * 8) hf1) = some desc ∧
      desc.shape = .triple k1 k2 k3) : VM.LoopOut :=
  have hm := (checkPacked_sound hchk).1
  have hz : w.size < packWordsLimit := hw ▸ checkMeta_words_lt hm
  have hs := hp.poolSafe
  have hinfo := superTriple_info hchk hw hs.hpc hf1 hd
  have hf2 : ((pc + 1) * 8).toNat + 8 ≤ w.size := hinfo.2.1
  have hf3 : ((pc + 2) * 8).toNat + 8 ≤ w.size := hinfo.2.2.1
  have hop2 : @pb0 w ((pc + 1) * 8) hf2 = k2.opcode := hinfo.2.2.2.1
  have hop3 : @pb0 w ((pc + 2) * 8) hf3 = k3.opcode := hinfo.2.2.2.2.1
  have hcode1 := hinfo.2.2.2.2.2
  have hins1 : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ (decodeBaseWord k1 w (pc * 8) hf1 hz) :=
    instrSafe_decodeBaseWord_irrel k1 w (pc * 8) hf1 hz pc pc hi mem ctl.stk [] ctl.retCount 0
      (hcode1 ▸ hs.hins)
  have hstep2 : ∀ (hi1 mem1 : ByteArray),
      VM.stepSafeAux P P.fns rfl pc hi mem ⟨[], [], 0, 0⟩ hs.hmem hs.hhi superNilPoolOk false
        (fun h => Bool.noConfusion h) (decodeBaseWord k1 w (pc * 8) hf1 hz) hins1 =
        .next (pc + 1) hi1 mem1 ⟨[], [], 0, 0⟩ →
      VM.InstrSafe P ⟨pc + 1, hi1, mem1, [], 0⟩
        (decodeBaseWord k2 w ((pc + 1) * 8) hf2 hz) := fun hi1 mem1 haux1 =>
    have hloop1 := stepLoop_of_baseAux hs hcode1 haux1
    have hp1 := hp.next hloop1
    have hcode2 := baseWord_code_at_off hchk hw hp1.poolSafe.hpc hf2 hop2
    instrSafe_decodeBaseWord_irrel k2 w ((pc + 1) * 8) hf2 hz (pc + 1) (pc + 1) hi1 mem1
      ctl.stk [] ctl.retCount 0 (hcode2 ▸ hp1.poolSafe.hins)
  have hstep3 : ∀ (hi1 mem1 : ByteArray) (hhi1 : hi1.size < USize.size)
      (hmem1 : mem1.size < USize.size)
      (haux1 : VM.stepSafeAux P P.fns rfl pc hi mem ⟨[], [], 0, 0⟩ hs.hmem hs.hhi
        superNilPoolOk false (fun h => Bool.noConfusion h)
        (decodeBaseWord k1 w (pc * 8) hf1 hz) hins1 =
        .next (pc + 1) hi1 mem1 ⟨[], [], 0, 0⟩)
      (hi2 mem2 : ByteArray),
      VM.stepSafeAux P P.fns rfl (pc + 1) hi1 mem1 ⟨[], [], 0, 0⟩ hmem1 hhi1 superNilPoolOk
        false (fun h => Bool.noConfusion h) (decodeBaseWord k2 w ((pc + 1) * 8) hf2 hz)
        (hstep2 hi1 mem1 haux1) = .next (pc + 2) hi2 mem2 ⟨[], [], 0, 0⟩ →
      VM.InstrSafe P ⟨pc + 2, hi2, mem2, [], 0⟩
        (decodeBaseWord k3 w ((pc + 2) * 8) hf3 hz) :=
    fun hi1 mem1 _hhi1 _hmem1 haux1 hi2 mem2 haux2 =>
      have hloop1 := stepLoop_of_baseAux hs hcode1 haux1
      have hp1 := hp.next hloop1
      have hcode2 := baseWord_code_at_off hchk hw hp1.poolSafe.hpc hf2 hop2
      have haux2' : VM.stepSafeAux P P.fns rfl (pc + 1) hi1 mem1 ⟨[], [], 0, 0⟩
          hp1.poolSafe.hmem hp1.poolSafe.hhi superNilPoolOk false
          (fun h => Bool.noConfusion h) (decodeBaseWord k2 w ((pc + 1) * 8) hf2 hz)
          (hstep2 hi1 mem1 haux1) = .next (pc + 2) hi2 mem2 ⟨[], [], 0, 0⟩ := haux2
      have hloop2 := stepLoop_of_baseAux hp1.poolSafe hcode2 haux2'
      have hp2 := hp1.next hloop2
      have hcode3 := baseWord_code_at_off hchk hw hp2.poolSafe.hpc hf3 hop3
      instrSafe_decodeBaseWord_irrel k3 w ((pc + 2) * 8) hf3 hz (pc + 2) (pc + 2) hi2 mem2
        ctl.stk [] ctl.retCount 0 (hcode3 ▸ hp2.poolSafe.hins)
  execSuperTriple P k1 k2 k3 hft1 hft2 w (pc * 8) ((pc + 1) * 8) ((pc + 2) * 8) hf1 hf2 hf3 hz
    pc hi mem hs.hhi hs.hmem hins1 hstep2 hstep3
    fun _ _ _ _ _ _ _ _ _ _ pc3 hi3 mem3 _ _ _ _ _ _ _ => .next pc3 hi3 mem3 ctl

private theorem stepSuperTriple_sound (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (w : ByteArray) (hw : w = pp.words)
    (pc : USize) (hi mem : ByteArray) (ctl : VM.CallStk)
    (hp : VM.PoolHalts P ⟨pc, hi, mem, ctl⟩)
    (hf1 : (pc * 8).toNat + 8 ≤ w.size)
    (k1 k2 k3 : BaseKind) (hft1 : k1.isFallthrough = true) (hft2 : k2.isFallthrough = true)
    (hd : ∃ desc, superDescOfOp? (@pb0 w (pc * 8) hf1) = some desc ∧
      desc.shape = .triple k1 k2 k3) :
    PackedStepRel P ⟨pc, hi, mem, ctl⟩
      (stepSuperTriple P pp hchk w hw pc hi mem ctl hp hf1 k1 k2 k3 hft1 hft2 hd) := by
  have hinfo := superTriple_info hchk hw hp.poolSafe.hpc hf1 hd
  have hf2 := hinfo.2.1
  have hf3 := hinfo.2.2.1
  have hop2 := hinfo.2.2.2.1
  have hop3 := hinfo.2.2.2.2.1
  have hcode1 := hinfo.2.2.2.2.2
  unfold stepSuperTriple
  apply execSuperTriple_spec
  intro _ hi1 mem1 _ _ _ hi2 mem2 _ _ pc3 hi3 mem3 _ _ _ _ haux1 haux2 haux3
  have hloop1 := stepLoop_of_baseAux hp.poolSafe hcode1 haux1
  have hp1 := hp.next hloop1
  have hcode2 := baseWord_code_at_off hchk hw hp1.poolSafe.hpc hf2 hop2
  have hloop2 := stepLoop_of_baseAux hp1.poolSafe hcode2 haux2
  have hp2 := hp1.next hloop2
  have hcode3 := baseWord_code_at_off hchk hw hp2.poolSafe.hpc hf3 hop3
  have hloop3 := stepLoop_of_baseAux hp2.poolSafe hcode3 haux3
  exact PackedStepRel.trans hp.poolSafe hloop1 (.next pc3 hi3 mem3 ctl)
    (PackedStepRel.trans hp1.poolSafe hloop2 (.next pc3 hi3 mem3 ctl)
      (PackedStepRel.one hp2.poolSafe (.next pc3 hi3 mem3 ctl) hloop3))

/-- Secondary dispatch (`41..111` base ops + secondary superops). -/
@[expose, always_inline] public def stepPackSecondary (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (env : PackEnv)
    (henv : env = ⟨pp.fns, pp.consts, pp.cold⟩) (w : ByteArray) (hw : w = pp.words)
    (pc : USize) (hi mem : ByteArray) (ctl : VM.CallStk)
    (hp : VM.PoolHalts P ⟨pc, hi, mem, ctl⟩)
    (hf : (pc * 8).toNat + 8 ≤ w.size) : VM.LoopOut :=
  have hs := hp.poolSafe
  have hmem : mem.size < USize.size := hs.hmem
  have hhi : hi.size < USize.size := hs.hhi
  have hpool : VM.PoolOk ctl.pool := hs.hpool
  have hm : checkMeta P pp = true := (checkPacked_sound hchk).1
  have hfns : env.fns = P.fns := henv ▸ checkMeta_fns_eq hm
  have hz : w.size < packWordsLimit := hw ▸ checkMeta_words_lt hm
  have hpc : pc.toNat < P.code.size := hs.hpc
  let o : USize := pc * 8
  let hdecBase (op : UInt8) (hOp : pb0 w hf = op) (hns : superDescOfOp? op = none) :
      decodeWord w env.consts env.cold o hf hz = some (P.code.uget pc hpc) := by
    subst henv; exact decodeBase_of_op hchk hw hpc hf hOp hns
  let set1 (d : Slot) (v : UInt64) (hd : Frame.SlotOk hi d) : VM.LoopOut :=
    .next (pc + 1) (Frame.set hi d v hd hhi) mem ctl
  let set2 (d0 d1 : Slot) (v0 v1 : UInt64)
      (hd0 : Frame.SlotOk hi d0) (hd1 : Frame.SlotOk hi d1) : VM.LoopOut :=
    let hi1 := Frame.set hi d0 v0 hd0 hhi
    have hsz1 : hi1.size = hi.size := Frame.set_size hi d0 v0 hd0 hhi
    have hd1' : Frame.SlotOk hi1 d1 := by unfold Frame.SlotOk; rw [hsz1]; exact hd1
    .next (pc + 1) (Frame.set hi1 d1 v1 hd1' (hsz1 ▸ hhi)) mem ctl
  let br (cond : Bool) : VM.LoopOut :=
    .next (if cond then (pimm w o hf hz).toUSize else pc + 1) hi mem ctl
  let ldPool (idx : UInt8) (hcb : idx.toNat * 8 + 8 ≤ env.consts.size) : UInt64 :=
    env.consts.ugetUInt64LE (idx.toUSize * 8) (pack_u8_mul8_le hcb)
  match hOp : pb0 w hf with
  | 41 =>
    have h := cast_hins (dec_op41 hOp (hdecBase 41 hOp rfl)) hp.poolSafe.hins
    let addr := pg2 w o hf hz hi hhi h.2.1
    set1 (ps1 w o hf hz) (ld1 mem addr.toUSize (h.2.2 hhi h.2.1)) h.1
  | 42 =>
    have h := cast_hins (dec_op42 hOp (hdecBase 42 hOp rfl)) hp.poolSafe.hins
    let vv := pg1 w o hf hz hi hhi h.1
    let addr := pg2 w o hf hz hi hhi h.2.1
    .next (pc + 1) hi (st8 mem addr.toUSize vv (h.2.2 hhi h.2.1) hmem) ctl
  | 43 =>
    stepSuperPair P pp hchk w hw pc hi mem ctl hp hf .movI32 .movI32 rfl
      ⟨⟨43, .pair .movI32 .movI32⟩, by rw [hOp]; rfl, rfl⟩
  | 44 =>
    have h := cast_hins (dec_op44 hOp (hdecBase 44 hOp rfl)) hp.poolSafe.hins
    set1 (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2.1 ^^^ pg3 w o hf hz hi hhi h.2.2) h.1
  | 45 => .next (pimm w o hf hz).toUSize hi mem ctl
  | 46 =>
    have h := cast_hins (dec_op46 hOp (hdecBase 46 hOp rfl)) hp.poolSafe.hins
    br (pg1 w o hf hz hi hhi h.1 != pg2 w o hf hz hi hhi h.2)
  | 47 =>
    have h := cast_hins (dec_op47 hOp (hdecBase 47 hOp rfl)) hp.poolSafe.hins
    let v := (pg2 w o hf hz hi hhi h.2 * (pimm w o hf hz).toUInt64) &&& 0xffffffff
    set1 (ps1 w o hf hz) v h.1
  | 48 =>
    have h := cast_hins (dec_op48 hOp (hdecBase 48 hOp rfl)) hp.poolSafe.hins
    set1 (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2.1 &&& pg3 w o hf hz hi hhi h.2.2) h.1
  | 49 =>
    stepSuperTriple P pp hchk w hw pc hi mem ctl hp hf .st8 .addI64 .jmp rfl rfl
      ⟨⟨49, .triple .st8 .addI64 .jmp⟩, by rw [hOp]; rfl, rfl⟩
  | 50 =>
    have hcb := dec_op50_bound hOp (hdecBase 50 hOp rfl)
    have h := cast_hins (dec_op50 hOp (hdecBase 50 hOp rfl)) hp.poolSafe.hins
    br ((pg1 w o hf hz hi hhi h &&& ldPool (pb2 w o hf hz) hcb) != 0)
  | 51 =>
    have h := cast_hins (dec_op51 hOp (hdecBase 51 hOp rfl)) hp.poolSafe.hins
    set1 (ps1 w o hf hz)
      ((pg2 w o hf hz hi hhi h.2.1 + pg3 w o hf hz hi hhi h.2.2) &&& 0xffffffff) h.1
  | 52 =>
    stepSuperPair P pp hchk w hw pc hi mem ctl hp hf .addI64 .ld8 rfl
      ⟨⟨52, .pair .addI64 .ld8⟩, by rw [hOp]; rfl, rfl⟩
  | 53 =>
    stepSuperPair P pp hchk w hw pc hi mem ctl hp hf .lshrI .juge rfl
      ⟨⟨53, .pair .lshrI .juge⟩, by rw [hOp]; rfl, rfl⟩
  | 54 =>
    stepSuperTriple P pp hchk w hw pc hi mem ctl hp hf .addM64 .ld1 .jeqI8 rfl rfl
      ⟨⟨54, .triple .addM64 .ld1 .jeqI8⟩, by rw [hOp]; rfl, rfl⟩
  | 55 =>
    stepSuperPair P pp hchk w hw pc hi mem ctl hp hf .movI32 .jmp rfl
      ⟨⟨55, .pair .movI32 .jmp⟩, by rw [hOp]; rfl, rfl⟩
  | 56 =>
    stepSuperPair P pp hchk w hw pc hi mem ctl hp hf .cmpIuge32 .jnz rfl
      ⟨⟨56, .pair .cmpIuge32 .jnz⟩, by rw [hOp]; rfl, rfl⟩
  | 57 =>
    have h := cast_hins (dec_op57 hOp (hdecBase 57 hOp rfl)) hp.poolSafe.hins
    set1 (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2 * (pimm w o hf hz).toUInt64) h.1
  | 58 =>
    have h := cast_hins (dec_op58 hOp (hdecBase 58 hOp rfl)) hp.poolSafe.hins
    let v := (pg2 w o hf hz hi hhi h.2 - (pimm w o hf hz).toUInt64) &&& 0xffffffff
    set1 (ps1 w o hf hz) v h.1
  | 59 =>
    stepSuperTriple P pp hchk w hw pc hi mem ctl hp hf .st8 .addI32 .jmp rfl rfl
      ⟨⟨59, .triple .st8 .addI32 .jmp⟩, by rw [hOp]; rfl, rfl⟩
  | 60 =>
    stepSuperTriple P pp hchk w hw pc hi mem ctl hp hf .addM64 .ld8 .subb rfl rfl
      ⟨⟨60, .triple .addM64 .ld8 .subb⟩, by rw [hOp]; rfl, rfl⟩
  | 61 =>
    have h := cast_hins (dec_op61 hOp (hdecBase 61 hOp rfl)) hp.poolSafe.hins
    br ((pg1 w o hf hz hi hhi h &&& (pb2 w o hf hz).toUInt64) != 0)
  | 62 =>
    stepSuperPair P pp hchk w hw pc hi mem ctl hp hf .ld4x .addI64 rfl
      ⟨⟨62, .pair .ld4x .addI64⟩, by rw [hOp]; rfl, rfl⟩
  | 63 =>
    stepSuperPair P pp hchk w hw pc hi mem ctl hp hf .ld4x .st4 rfl
      ⟨⟨63, .pair .ld4x .st4⟩, by rw [hOp]; rfl, rfl⟩
  | 64 =>
    stepSuperPair P pp hchk w hw pc hi mem ctl hp hf .addM64 .ld4x rfl
      ⟨⟨64, .pair .addM64 .ld4x⟩, by rw [hOp]; rfl, rfl⟩
  | 65 =>
    have h := cast_hins (dec_op65 hOp (hdecBase 65 hOp rfl)) hp.poolSafe.hins
    set1 (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2.1 - pg3 w o hf hz hi hhi h.2.2) h.1
  | 66 =>
    have h := cast_hins (dec_op66 hOp (hdecBase 66 hOp rfl)) hp.poolSafe.hins
    let addr := pg2 w o hf hz hi hhi h.2.1 + pg3 w o hf hz hi hhi h.2.2.1 +
      (pimm w o hf hz).toUInt64
    set1 (ps1 w o hf hz) (ld1 mem addr.toUSize (h.2.2.2 hhi h.2.1 h.2.2.1)) h.1
  | 67 =>
    have hcb := dec_op67_bound hOp (hdecBase 67 hOp rfl)
    have h := cast_hins (dec_op67 hOp (hdecBase 67 hOp rfl)) hp.poolSafe.hins
    br (pg1 w o hf hz hi hhi h == ldPool (pb2 w o hf hz) hcb)
  | 68 =>
    have h := cast_hins (dec_op68 hOp (hdecBase 68 hOp rfl)) hp.poolSafe.hins
    VM.execRet hi mem ctl (ps1 w o hf hz) hhi hpool h.1 h.2
  | 69 =>
    stepSuperTriple P pp hchk w hw pc hi mem ctl hp hf .ld4 .addI64 .andI32 rfl rfl
      ⟨⟨69, .triple .ld4 .addI64 .andI32⟩, by rw [hOp]; rfl, rfl⟩
  | 70 =>
    have h := cast_hins (dec_op70 hOp (hdecBase 70 hOp rfl)) hp.poolSafe.hins
    VM.execCall env.fns pc hi mem ctl (pimm w o hf hz) (ps1 w o hf hz) (ps2 w o hf hz)
      hhi hpool (pack_call_arg hfns h) (pack_call_slice hfns h) (pack_call_ar hfns h)
  | 71 =>
    stepSuperTriple P pp hchk w hw pc hi mem ctl hp hf .shlI32 .ld1x .jeqI8 rfl rfl
      ⟨⟨71, .triple .shlI32 .ld1x .jeqI8⟩, by rw [hOp]; rfl, rfl⟩
  | 72 =>
    have h := cast_hins (dec_op72 hOp (hdecBase 72 hOp rfl)) hp.poolSafe.hins
    br ((pg1 w o hf hz hi hhi h &&& (pb2 w o hf hz).toUInt64) == 0)
  | 73 =>
    stepSuperPair P pp hchk w hw pc hi mem ctl hp hf .addM64 .ld8 rfl
      ⟨⟨73, .pair .addM64 .ld8⟩, by rw [hOp]; rfl, rfl⟩
  | 74 =>
    have h := cast_hins (dec_op74 hOp (hdecBase 74 hOp rfl)) hp.poolSafe.hins
    set1 (ps1 w o hf hz) (if (pimm w o hf hz).toUInt64 ≤ pg2 w o hf hz hi hhi h.2 then 1 else 0) h.1
  | 75 =>
    have h := cast_hins (dec_op75 hOp (hdecBase 75 hOp rfl)) hp.poolSafe.hins
    set1 (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2 ||| (pimm w o hf hz).toUInt64) h.1
  | 76 =>
    stepSuperTriple P pp hchk w hw pc hi mem ctl hp hf .ld4x .ld1x .jneI8 rfl rfl
      ⟨⟨76, .triple .ld4x .ld1x .jneI8⟩, by rw [hOp]; rfl, rfl⟩
  | 77 =>
    have h := cast_hins (dec_op77 hOp (hdecBase 77 hOp rfl)) hp.poolSafe.hins
    let vv := pg1 w o hf hz hi hhi h.1
    let addr := pg2 w o hf hz hi hhi h.2.1
    .next (pc + 1) hi (st1 mem addr.toUSize vv (h.2.2 hhi h.2.1)) ctl
  | 78 =>
    have h := cast_hins (dec_op78 hOp (hdecBase 78 hOp rfl)) hp.poolSafe.hins
    set1 (ps1 w o hf hz) (if pg2 w o hf hz hi hhi h.2 < (pimm w o hf hz).toUInt64 then 1 else 0) h.1
  | 79 =>
    stepSuperTriple P pp hchk w hw pc hi mem ctl hp hf .ld1x .cmpIsge8 .jnz rfl rfl
      ⟨⟨79, .triple .ld1x .cmpIsge8 .jnz⟩, by rw [hOp]; rfl, rfl⟩
  | 80 =>
    have h := cast_hins (dec_op80 hOp (hdecBase 80 hOp rfl)) hp.poolSafe.hins
    set1 (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2.1 * pg3 w o hf hz hi hhi h.2.2) h.1
  | 81 =>
    have h := cast_hins (dec_op81 hOp (hdecBase 81 hOp rfl)) hp.poolSafe.hins
    set1 (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2.1 >>> (pg3 w o hf hz hi hhi h.2.2 &&& 63)) h.1
  | 82 =>
    have hcb := dec_op82_bound hOp (hdecBase 82 hOp rfl)
    have h := cast_hins (dec_op82 hOp (hdecBase 82 hOp rfl)) hp.poolSafe.hins
    set1 (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2 &&& ldPool (pb3 w o hf hz) hcb) h.1
  | 83 =>
    have h := cast_hins (dec_op83 hOp (hdecBase 83 hOp rfl)) hp.poolSafe.hins
    set1 (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2.1 <<< (pg3 w o hf hz hi hhi h.2.2 &&& 63)) h.1
  | 84 =>
    have h := cast_hins (dec_op84 hOp (hdecBase 84 hOp rfl)) hp.poolSafe.hins
    set1 (ps1 w o hf hz)
      ((pg2 w o hf hz hi hhi h.2.1 - pg3 w o hf hz hi hhi h.2.2) &&& 0xffffffff) h.1
  | 85 =>
    have h := cast_hins (dec_op85 hOp (hdecBase 85 hOp rfl)) hp.poolSafe.hins
    let va := pg3 w o hf hz hi hhi h.2.2.1
    let s1 := va + pg4 w o hf hz hi hhi h.2.2.2.1
    let s2 := s1 + (decide (pg5 w o hf hz hi hhi h.2.2.2.2 != 0)).toUInt64
    let r1 : UInt64 := (decide (s1 < va)).toUInt64 ||| (decide (s2 < s1)).toUInt64
    set2 (ps1 w o hf hz) (ps2 w o hf hz) s2 r1 h.1 h.2.1
  | 86 =>
    have hcb := dec_op86_bound hOp (hdecBase 86 hOp rfl)
    have h := cast_hins (dec_op86 hOp (hdecBase 86 hOp rfl)) hp.poolSafe.hins
    set1 (ps1 w o hf hz)
      (if ldPool (pb3 w o hf hz) hcb ≤ pg2 w o hf hz hi hhi h.2 then 1 else 0) h.1
  | 87 =>
    have hcb := dec_op87_bound hOp (hdecBase 87 hOp rfl)
    have h := cast_hins (dec_op87 hOp (hdecBase 87 hOp rfl)) hp.poolSafe.hins
    set1 (ps1 w o hf hz) (ldPool (pb2 w o hf hz) hcb) h
  | 88 =>
    have h := cast_hins (dec_op88 hOp (hdecBase 88 hOp rfl)) hp.poolSafe.hins
    let v := if packSext8Cmp (pg2 w o hf hz hi hhi h.2) (pimm w o hf hz).toUInt64 then 1 else 0
    set1 (ps1 w o hf hz) v h.1
  | 89 =>
    have h := cast_hins (dec_op89 hOp (hdecBase 89 hOp rfl)) hp.poolSafe.hins
    let va := pg3 w o hf hz hi hhi h.2.2.1
    let vb := pg4 w o hf hz hi hhi h.2.2.2
    set2 (ps1 w o hf hz) (ps2 w o hf hz) (va * vb) (VM.vmMulHi64 va vb) h.1 h.2.1
  | 90 =>
    have h := cast_hins (dec_op90 hOp (hdecBase 90 hOp rfl)) hp.poolSafe.hins
    set1 (ps1 w o hf hz)
      (if pg2 w o hf hz hi hhi h.2 == (pimm w o hf hz).toUInt64 then 1 else 0) h.1
  | 91 =>
    have h := cast_hins (dec_op91 hOp (hdecBase 91 hOp rfl)) hp.poolSafe.hins
    let v := ld1 mem (pg1 w o hf hz hi hhi h.1 + pg2 w o hf hz hi hhi h.2.1).toUSize
      (h.2.2 hhi h.1 h.2.1)
    br ((v &&& 0x80) == 0)
  | 92 =>
    have hcb := dec_op92_bound hOp (hdecBase 92 hOp rfl)
    have h := cast_hins (dec_op92 hOp (hdecBase 92 hOp rfl)) hp.poolSafe.hins
    set1 (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2 ||| ldPool (pb3 w o hf hz) hcb) h.1
  | 93 =>
    have h := cast_hins (dec_op93 hOp (hdecBase 93 hOp rfl)) hp.poolSafe.hins
    set1 (ps1 w o hf hz) (~~~pg2 w o hf hz hi hhi h.2) h.1
  | 94 =>
    have h := cast_hins (dec_op94 hOp (hdecBase 94 hOp rfl)) hp.poolSafe.hins
    set1 (ps1 w o hf hz)
      (if pg2 w o hf hz hi hhi h.2 != (pimm w o hf hz).toUInt64 then 1 else 0) h.1
  | 95 =>
    have h := cast_hins (dec_op95 hOp (hdecBase 95 hOp rfl)) hp.poolSafe.hins
    let vv := pg1 w o hf hz hi hhi h.1
    let addr := pg2 w o hf hz hi hhi h.2.1 + (pimm w o hf hz).toUInt64
    .next (pc + 1) hi (st8 mem addr.toUSize vv (h.2.2 hhi h.2.1) hmem) ctl
  | 96 =>
    have h := cast_hins (dec_op96 hOp (hdecBase 96 hOp rfl)) hp.poolSafe.hins
    set1 (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2 &&& 0xff) h.1
  | 97 =>
    have hcb := dec_op97_bound hOp (hdecBase 97 hOp rfl)
    have h := cast_hins (dec_op97 hOp (hdecBase 97 hOp rfl)) hp.poolSafe.hins
    br ((pg1 w o hf hz hi hhi h &&& ldPool (pb2 w o hf hz) hcb) == 0)
  | 98 =>
    have h := cast_hins (dec_op98 hOp (hdecBase 98 hOp rfl)) hp.poolSafe.hins
    br ((pg1 w o hf hz hi hhi h &&& 0x80) != 0)
  | 99 =>
    have hcb := dec_op99_bound hOp (hdecBase 99 hOp rfl)
    have h := cast_hins (dec_op99 hOp (hdecBase 99 hOp rfl)) hp.poolSafe.hins
    set1 (ps1 w o hf hz)
      (if pg2 w o hf hz hi hhi h.2 < ldPool (pb3 w o hf hz) hcb then 1 else 0) h.1
  | 100 =>
    have h := cast_hins (dec_op100 hOp (hdecBase 100 hOp rfl)) hp.poolSafe.hins
    set1 (ps1 w o hf hz)
      (if pg2 w o hf hz hi hhi h.2.1 == pg3 w o hf hz hi hhi h.2.2 then 1 else 0) h.1
  | 101 =>
    have h := cast_hins (dec_op101 hOp (hdecBase 101 hOp rfl)) hp.poolSafe.hins
    set1 (ps1 w o hf hz)
      (if (pg2 w o hf hz hi hhi h.2).toInt64 < (pimm w o hf hz).toUInt64.toInt64 then 1 else 0) h.1
  | 102 =>
    have h := cast_hins (dec_op102 hOp (hdecBase 102 hOp rfl)) hp.poolSafe.hins
    let vv := pg1 w o hf hz hi hhi h.1
    let addr := pg2 w o hf hz hi hhi h.2.1 + pg3 w o hf hz hi hhi h.2.2.1 +
      (pimm w o hf hz).toUInt64
    .next (pc + 1) hi (st1 mem addr.toUSize vv (h.2.2.2 hhi h.2.1 h.2.2.1)) ctl
  | 103 =>
    have h := cast_hins (dec_op103 hOp (hdecBase 103 hOp rfl)) hp.poolSafe.hins
    let i := ps1 w o hf hz
    let lim := ps2 w o hf hz
    let vi := Frame.get hi i h.1 hhi + 1
    let hi' := Frame.set hi i vi h.1 hhi
    have hsz' : hi'.size = hi.size := Frame.set_size hi i vi h.1 hhi
    have hlim : Frame.SlotOk hi' lim := by unfold Frame.SlotOk; rw [hsz']; exact h.2
    let vlim := Frame.get hi' lim hlim (hsz' ▸ hhi)
    .next (if vi < vlim then (pimm w o hf hz).toUSize else pc + 1) hi' mem ctl
  | 104 =>
    have h := cast_hins (dec_op104 hOp (hdecBase 104 hOp rfl)) hp.poolSafe.hins
    set1 (ps1 w o hf hz) (if pg3 w o hf hz hi hhi h.2.2 ≤ pg2 w o hf hz hi hhi h.2.1 then 1 else 0)
      h.1
  | 105 =>
    have h := cast_hins (dec_op105 hOp (hdecBase 105 hOp rfl)) hp.poolSafe.hins
    set1 (ps1 w o hf hz) (if pg3 w o hf hz hi hhi h.2.2 < pg2 w o hf hz hi hhi h.2.1 then 1 else 0)
      h.1
  | 106 =>
    have h := cast_hins (dec_op106 hOp (hdecBase 106 hOp rfl)) hp.poolSafe.hins
    set1 (ps1 w o hf hz) (if pg2 w o hf hz hi hhi h.2.1 ≤ pg3 w o hf hz hi hhi h.2.2 then 1 else 0)
      h.1
  | 107 =>
    have h := cast_hins (dec_op107 hOp (hdecBase 107 hOp rfl)) hp.poolSafe.hins
    let va := pg3 w o hf hz hi hhi h.2.2.1
    let vb := pg4 w o hf hz hi hhi h.2.2.2.1
    let cin : UInt64 := (decide (pg5 w o hf hz hi hhi h.2.2.2.2 != 0)).toUInt64
    let r1 : UInt64 := (decide (va < vb)).toUInt64 ||| ((decide (va == vb)).toUInt64 &&& cin)
    set2 (ps1 w o hf hz) (ps2 w o hf hz) (va - vb - cin) r1 h.1 h.2.1
  | 108 =>
    have h := cast_hins (dec_op108 hOp (hdecBase 108 hOp rfl)) hp.poolSafe.hins
    set1 (ps1 w o hf hz) (if pg2 w o hf hz hi hhi h.2 ≤ (pimm w o hf hz).toUInt64 then 1 else 0) h.1
  | 109 =>
    have h := cast_hins (dec_op109 hOp (hdecBase 109 hOp rfl)) hp.poolSafe.hins
    set1 (ps1 w o hf hz) (if (pimm w o hf hz).toUInt64 < pg2 w o hf hz hi hhi h.2 then 1 else 0) h.1
  | 110 =>
    have h := cast_hins (dec_op110 hOp (hdecBase 110 hOp rfl)) hp.poolSafe.hins
    set1 (ps1 w o hf hz) (if pg2 w o hf hz hi hhi h.2.1 < pg3 w o hf hz hi hhi h.2.2 then 1 else 0)
      h.1
  | 111 =>
    have h := cast_hins (dec_op111 hOp (hdecBase 111 hOp rfl)) hp.poolSafe.hins
    set1 (ps1 w o hf hz)
      (if pg2 w o hf hz hi hhi h.2.1 != pg3 w o hf hz hi hhi h.2.2 then 1 else 0) h.1
  | _ => .next pc hi mem ctl

/-- Fast packed dispatch (`disp41` primary `0..40` + `255` cold + secondary `41..111`). -/
@[expose, always_inline] public def stepPacked (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (env : PackEnv)
    (henv : env = ⟨pp.fns, pp.consts, pp.cold⟩) (w : ByteArray) (hw : w = pp.words)
    (pc : USize) (hi mem : ByteArray) (ctl : VM.CallStk)
    (hp : VM.PoolHalts P ⟨pc, hi, mem, ctl⟩) : VM.LoopOut :=
  have hs := hp.poolSafe
  have hmem : mem.size < USize.size := hs.hmem
  have hhi : hi.size < USize.size := hs.hhi
  have hpool : VM.PoolOk ctl.pool := hs.hpool
  have hm : checkMeta P pp = true := (checkPacked_sound hchk).1
  have hfns : env.fns = P.fns := henv ▸ checkMeta_fns_eq hm
  have hz : w.size < packWordsLimit := hw ▸ checkMeta_words_lt hm
  have hpc : pc.toNat < P.code.size := hs.hpc
  let o : USize := pc * 8
  have hf : o.toNat + 8 ≤ w.size := by
    dsimp only [o]; rw [hw, pack_pc_mul8_toNat hm hpc, checkMeta_words_size hm]; omega
  let hdecBase (op : UInt8) (hOp : pb0 w hf = op) (hns : superDescOfOp? op = none) :
      decodeWord w env.consts env.cold o hf hz = some (P.code.uget pc hpc) := by
    subst henv; exact decodeBase_of_op hchk hw hpc hf hOp hns
  let set1 (d : Slot) (v : UInt64) (hd : Frame.SlotOk hi d) : VM.LoopOut :=
    .next (pc + 1) (Frame.set hi d v hd hhi) mem ctl
  let set2 (d0 d1 : Slot) (v0 v1 : UInt64)
      (hd0 : Frame.SlotOk hi d0) (hd1 : Frame.SlotOk hi d1) : VM.LoopOut :=
    let hi1 := Frame.set hi d0 v0 hd0 hhi
    have hsz1 : hi1.size = hi.size := Frame.set_size hi d0 v0 hd0 hhi
    have hd1' : Frame.SlotOk hi1 d1 := by unfold Frame.SlotOk; rw [hsz1]; exact hd1
    .next (pc + 1) (Frame.set hi1 d1 v1 hd1' (hsz1 ▸ hhi)) mem ctl
  let br (cond : Bool) : VM.LoopOut :=
    .next (if cond then (pimm w o hf hz).toUSize else pc + 1) hi mem ctl
  let ldPool (idx : UInt8) (hcb : idx.toNat * 8 + 8 ≤ env.consts.size) : UInt64 :=
    env.consts.ugetUInt64LE (idx.toUSize * 8) (pack_u8_mul8_le hcb)
  match hOp : pb0 w hf with
  | 0 =>
    have h := cast_hins (dec_op0 hOp (hdecBase 0 hOp rfl)) hp.poolSafe.hins
    br (pg1 w o hf hz hi hhi h.1 < pg2 w o hf hz hi hhi h.2)
  | 1 =>
    have h := cast_hins (dec_op1 hOp (hdecBase 1 hOp rfl)) hp.poolSafe.hins
    br (pg1 w o hf hz hi hhi h == (pb2 w o hf hz).toUInt64)
  | 2 =>
    stepSuperTriple P pp hchk w hw pc hi mem ctl hp hf .shlI64 .addM64 .ld8 rfl rfl
      ⟨⟨2, .triple .shlI64 .addM64 .ld8⟩, by rw [hOp]; rfl, rfl⟩
  | 3 =>
    have h := cast_hins (dec_op3 hOp (hdecBase 3 hOp rfl)) hp.poolSafe.hins
    br (pg2 w o hf hz hi hhi h.2 ≤ pg1 w o hf hz hi hhi h.1)
  | 4 =>
    have h := cast_hins (dec_op4 hOp (hdecBase 4 hOp rfl)) hp.poolSafe.hins
    let addr := pg2 w o hf hz hi hhi h.2.1 + (pg3 w o hf hz hi hhi h.2.2.1 <<< 2) +
      (pimm w o hf hz).toUInt64
    set1 (ps1 w o hf hz) (ld4 mem addr.toUSize (h.2.2.2 hhi h.2.1 h.2.2.1) hmem) h.1
  | 5 =>
    stepSuperPair P pp hchk w hw pc hi mem ctl hp hf .shlI64 .addM64 rfl
      ⟨⟨5, .pair .shlI64 .addM64⟩, by rw [hOp]; rfl, rfl⟩
  | 6 =>
    have h := cast_hins (dec_op6 hOp (hdecBase 6 hOp rfl)) hp.poolSafe.hins
    let vv := pg1 w o hf hz hi hhi h.1
    let addr := pg2 w o hf hz hi hhi h.2.1
    .next (pc + 1) hi (st4 mem addr.toUSize vv (h.2.2 hhi h.2.1) hmem) ctl
  | 7 =>
    stepSuperTriple P pp hchk w hw pc hi mem ctl hp hf .shlI64 .addM64 .ld4 rfl rfl
      ⟨⟨7, .triple .shlI64 .addM64 .ld4⟩, by rw [hOp]; rfl, rfl⟩
  | 8 =>
    stepSuperPair P pp hchk w hw pc hi mem ctl hp hf .addI32 .jmp rfl
      ⟨⟨8, .pair .addI32 .jmp⟩, by rw [hOp]; rfl, rfl⟩
  | 9 =>
    have h := cast_hins (dec_op9 hOp (hdecBase 9 hOp rfl)) hp.poolSafe.hins
    set1 (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2.1 + pg3 w o hf hz hi hhi h.2.2) h.1
  | 10 =>
    have h := cast_hins (dec_op10 hOp (hdecBase 10 hOp rfl)) hp.poolSafe.hins
    set1 (ps1 w o hf hz) (pimm w o hf hz).toUInt64 h
  | 11 =>
    have h := cast_hins (dec_op11 hOp (hdecBase 11 hOp rfl)) hp.poolSafe.hins
    set1 (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2 + (pimm w o hf hz).toUInt64) h.1
  | 12 =>
    have h := cast_hins (dec_op12 hOp (hdecBase 12 hOp rfl)) hp.poolSafe.hins
    set1 (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2 >>> (pb3 w o hf hz).toUInt64) h.1
  | 13 =>
    have h := cast_hins (dec_op13 hOp (hdecBase 13 hOp rfl)) hp.poolSafe.hins
    br (pg1 w o hf hz hi hhi h != 0)
  | 14 =>
    stepSuperTriple P pp hchk w hw pc hi mem ctl hp hf .shlI64 .or .st8 rfl rfl
      ⟨⟨14, .triple .shlI64 .or .st8⟩, by rw [hOp]; rfl, rfl⟩
  | 15 =>
    stepSuperTriple P pp hchk w hw pc hi mem ctl hp hf .lshrI .addI64 .jmp rfl rfl
      ⟨⟨15, .triple .lshrI .addI64 .jmp⟩, by rw [hOp]; rfl, rfl⟩
  | 16 =>
    have h := cast_hins (dec_op16 hOp (hdecBase 16 hOp rfl)) hp.poolSafe.hins
    set1 (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2) h.1
  | 17 =>
    have h := cast_hins (dec_op17 hOp (hdecBase 17 hOp rfl)) hp.poolSafe.hins
    set1 (ps1 w o hf hz) ((pg2 w o hf hz hi hhi h.2 + (pimm w o hf hz).toUInt64) &&& 0xffffffff) h.1
  | 18 =>
    have h := cast_hins (dec_op18 hOp (hdecBase 18 hOp rfl)) hp.poolSafe.hins
    let addr := pg2 w o hf hz hi hhi h.2.1 + (pimm w o hf hz).toUInt64
    set1 (ps1 w o hf hz) (ld8 mem addr.toUSize (h.2.2 hhi h.2.1) hmem) h.1
  | 19 =>
    stepSuperPair P pp hchk w hw pc hi mem ctl hp hf .addI64 .jmp rfl
      ⟨⟨19, .pair .addI64 .jmp⟩, by rw [hOp]; rfl, rfl⟩
  | 20 =>
    stepSuperPair P pp hchk w hw pc hi mem ctl hp hf .addI64 .ld4 rfl
      ⟨⟨20, .pair .addI64 .ld4⟩, by rw [hOp]; rfl, rfl⟩
  | 21 =>
    have h := cast_hins (dec_op21 hOp (hdecBase 21 hOp rfl)) hp.poolSafe.hins
    set1 (ps1 w o hf hz) ((pg2 w o hf hz hi hhi h.2 <<< (pb3 w o hf hz).toUInt64) &&& 0xffffffff)
      h.1
  | 22 =>
    have h := cast_hins (dec_op22 hOp (hdecBase 22 hOp rfl)) hp.poolSafe.hins
    let vv := pg1 w o hf hz hi hhi h.1
    let addr := pg2 w o hf hz hi hhi h.2.1 + (pg3 w o hf hz hi hhi h.2.2.1 <<< 2) +
      (pimm w o hf hz).toUInt64
    .next (pc + 1) hi (st4 mem addr.toUSize vv (h.2.2.2 hhi h.2.1 h.2.2.1) hmem) ctl
  | 23 =>
    stepSuperPair P pp hchk w hw pc hi mem ctl hp hf .cmpIult32 .jnz rfl
      ⟨⟨23, .pair .cmpIult32 .jnz⟩, by rw [hOp]; rfl, rfl⟩
  | 24 =>
    stepSuperPair P pp hchk w hw pc hi mem ctl hp hf .movI32 .st4 rfl
      ⟨⟨24, .pair .movI32 .st4⟩, by rw [hOp]; rfl, rfl⟩
  | 25 =>
    have h := cast_hins (dec_op25 hOp (hdecBase 25 hOp rfl)) hp.poolSafe.hins
    let addr := pg2 w o hf hz hi hhi h.2.1
    set1 (ps1 w o hf hz) (ld4 mem addr.toUSize (h.2.2 hhi h.2.1) hmem) h.1
  | 26 =>
    have h := cast_hins (dec_op26 hOp (hdecBase 26 hOp rfl)) hp.poolSafe.hins
    set1 (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2 &&& (pimm w o hf hz).toUInt64) h.1
  | 27 =>
    have h := cast_hins (dec_op27 hOp (hdecBase 27 hOp rfl)) hp.poolSafe.hins
    br (pg1 w o hf hz hi hhi h != (pb2 w o hf hz).toUInt64)
  | 28 =>
    have h := cast_hins (dec_op28 hOp (hdecBase 28 hOp rfl)) hp.poolSafe.hins
    let addr := pg2 w o hf hz hi hhi h.2.1
    set1 (ps1 w o hf hz) (ld8 mem addr.toUSize (h.2.2 hhi h.2.1) hmem) h.1
  | 29 =>
    have h := cast_hins (dec_op29 hOp (hdecBase 29 hOp rfl)) hp.poolSafe.hins
    set1 (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2 <<< (pb3 w o hf hz).toUInt64) h.1
  | 30 =>
    stepSuperPair P pp hchk w hw pc hi mem ctl hp hf .addM64 .ld4 rfl
      ⟨⟨30, .pair .addM64 .ld4⟩, by rw [hOp]; rfl, rfl⟩
  | 31 =>
    have h := cast_hins (dec_op31 hOp (hdecBase 31 hOp rfl)) hp.poolSafe.hins
    set1 (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2 ^^^ (pimm w o hf hz).toUInt64) h.1
  | 32 =>
    have h := cast_hins (dec_op32 hOp (hdecBase 32 hOp rfl)) hp.poolSafe.hins
    set1 (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2.1 ||| pg3 w o hf hz hi hhi h.2.2) h.1
  | 33 =>
    stepSuperTriple P pp hchk w hw pc hi mem ctl hp hf .addI32 .shlI64 .addM64 rfl rfl
      ⟨⟨33, .triple .addI32 .shlI64 .addM64⟩, by rw [hOp]; rfl, rfl⟩
  | 34 =>
    have hcb := dec_op34_bound hOp (hdecBase 34 hOp rfl)
    have h := cast_hins (dec_op34 hOp (hdecBase 34 hOp rfl)) hp.poolSafe.hins
    br (pg1 w o hf hz hi hhi h != ldPool (pb2 w o hf hz) hcb)
  | 35 =>
    have h := cast_hins (dec_op35 hOp (hdecBase 35 hOp rfl)) hp.poolSafe.hins
    br (pg1 w o hf hz hi hhi h.1 == pg2 w o hf hz hi hhi h.2)
  | 36 =>
    stepSuperPair P pp hchk w hw pc hi mem ctl hp hf .mov .jmp rfl
      ⟨⟨36, .pair .mov .jmp⟩, by rw [hOp]; rfl, rfl⟩
  | 37 =>
    have h := cast_hins (dec_op37 hOp (hdecBase 37 hOp rfl)) hp.poolSafe.hins
    set1 (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2 &&& 0xffffffff) h.1
  | 38 =>
    stepSuperTriple P pp hchk w hw pc hi mem ctl hp hf .addM64 .ld8 .st8 rfl rfl
      ⟨⟨38, .triple .addM64 .ld8 .st8⟩, by rw [hOp]; rfl, rfl⟩
  | 39 =>
    have h := cast_hins (dec_op39 hOp (hdecBase 39 hOp rfl)) hp.poolSafe.hins
    set1 (ps1 w o hf hz) (pg2 w o hf hz hi hhi h.2 - (pimm w o hf hz).toUInt64) h.1
  | 40 =>
    stepSuperTriple P pp hchk w hw pc hi mem ctl hp hf .addM64 .movI32 .st1 rfl rfl
      ⟨⟨40, .triple .addM64 .movI32 .st1⟩, by rw [hOp]; rfl, rfl⟩
  | 255 =>
    have hdec := hdecBase 255 hOp rfl
    have hidx := decodeWord_cold_bound hOp hdec
    have hsafe := cast_hins (decodeWord_cold_ins hOp hdec).symm hs.hins
    stepPackCold P env hfns pc hi mem ctl hmem hhi hpool (pimm w o hf hz) hidx hsafe
  | _ =>
    stepPackSecondary P pp hchk env henv w hw pc hi mem ctl hp hf

private theorem u64_and_allOnes (x : UInt64) : x &&& 0xffffffffffffffff = x := by
  apply UInt64.eq_of_toBitVec_eq
  change x.toBitVec &&& BitVec.allOnes 64 = x.toBitVec
  exact BitVec.and_allOnes

private theorem ld1_and_ff (mem : ByteArray) (off : USize) (h : off.toNat < mem.size) :
    ld1 mem off h &&& 0xff = ld1 mem off h := by
  unfold ld1
  apply UInt64.toNat.inj
  have hb : (mem.uget off h).toNat < 256 := (mem.uget off h).toFin.isLt
  rw [UInt64.toNat_and, UInt8.toNat_toUInt64]
  change (mem.uget off h).toNat &&& (2 ^ 8 - 1) = (mem.uget off h).toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hb]

private theorem ld4_and_ffffffff (mem : ByteArray) (off : USize)
    (h : off.toNat + 3 < mem.size) (hsz : mem.size < USize.size) :
    ld4 mem off h hsz &&& 0xffffffff = ld4 mem off h hsz := by
  unfold ld4
  apply UInt64.toNat.inj
  have hw : (mem.ugetUInt32LE off (by omega)).toNat < 2 ^ 32 :=
    (mem.ugetUInt32LE off (by omega)).toFin.isLt
  rw [UInt64.toNat_and, UInt32.toNat_toUInt64]
  change (mem.ugetUInt32LE off (by omega)).toNat &&& (2 ^ 32 - 1) =
    (mem.ugetUInt32LE off (by omega)).toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hw]

private theorem u64_mod64_eq_and63 (x : UInt64) : x % (64 : UInt8).toUInt64 = x &&& 63 := by
  apply UInt64.toNat.inj
  rw [UInt64.toNat_mod, UInt64.toNat_and]
  change x.toNat % 64 = x.toNat &&& (2 ^ 6 - 1)
  rw [Nat.and_two_pow_sub_one_eq_mod]

private theorem sext64_0_eq (x : UInt64) : sext64 0 x = x.toInt64 := by
  unfold sext64
  apply Int64.toBitVec.inj
  change (x.toBitVec <<< 0).sshiftRight 0 = x.toBitVec
  simp

private theorem packSext8Cmp_eq (a b : UInt64) :
    packSext8Cmp a b = decide (sext64 56 b ≤ sext64 56 a) := rfl

private theorem vmEvalCmp_eq_0 (sh : UInt8) (a b : UInt64) :
    VM.vmEvalCmp 0 sh a b = if a == b then 1 else 0 := by
  rw [VM.vmEvalCmp_eq, evalCmp, evalCmpBool]

private theorem vmEvalCmp_eq_1 (sh : UInt8) (a b : UInt64) :
    VM.vmEvalCmp 1 sh a b = if a != b then 1 else 0 := by
  rw [VM.vmEvalCmp_eq, evalCmp, evalCmpBool]

private theorem vmEvalCmp_eq_2 (sh : UInt8) (a b : UInt64) :
    VM.vmEvalCmp 2 sh a b = if a < b then 1 else 0 := by
  rw [VM.vmEvalCmp_eq, evalCmp, evalCmpBool]; simp

private theorem vmEvalCmp_eq_3 (sh : UInt8) (a b : UInt64) :
    VM.vmEvalCmp 3 sh a b = if a ≤ b then 1 else 0 := by
  rw [VM.vmEvalCmp_eq, evalCmp, evalCmpBool]; simp

private theorem vmEvalCmp_eq_4 (sh : UInt8) (a b : UInt64) :
    VM.vmEvalCmp 4 sh a b = if b < a then 1 else 0 := by
  rw [VM.vmEvalCmp_eq, evalCmp, evalCmpBool]; simp

private theorem vmEvalCmp_eq_5 (sh : UInt8) (a b : UInt64) :
    VM.vmEvalCmp 5 sh a b = if b ≤ a then 1 else 0 := by
  rw [VM.vmEvalCmp_eq, evalCmp, evalCmpBool]; simp

private theorem vmEvalCmp_eq_sge8 (a b : UInt64) :
    VM.vmEvalCmp 9 56 a b = if packSext8Cmp a b then 1 else 0 := by
  rw [VM.vmEvalCmp_eq, evalCmp, evalCmpBool]
  by_cases h : sext64 56 b ≤ sext64 56 a <;> simp [packSext8Cmp_eq, h]

private theorem vmEvalCmp_eq_sge64 (a b : UInt64) :
    VM.vmEvalCmp 9 0 a b = if b.toInt64 ≤ a.toInt64 then 1 else 0 := by
  rw [VM.vmEvalCmp_eq, evalCmp, evalCmpBool]
  rw [sext64_0_eq, sext64_0_eq]
  simp

private theorem vmEvalCmp_eq_slt64 (a b : UInt64) :
    VM.vmEvalCmp 6 0 a b = if a.toInt64 < b.toInt64 then 1 else 0 := by
  rw [VM.vmEvalCmp_eq, evalCmp, evalCmpBool]
  rw [sext64_0_eq, sext64_0_eq]
  simp

private theorem stepLoop_of_instr_eq {P : Prog} {c : VM.LoopCfg} (hc : VM.PoolSafe P c)
    {ins : Instr} (heq : P.code.uget c.pc hc.hpc = ins)
    (hins : VM.InstrSafe P ⟨c.pc, c.hi, c.mem, c.ctl.stk, c.ctl.retCount⟩ ins) :
    VM.stepLoop P c hc =
      VM.stepSafeAux P P.fns rfl c.pc c.hi c.mem c.ctl hc.hmem hc.hhi hc.hpool false
        (fun h => Bool.noConfusion h) ins hins := by
  unfold VM.stepLoop
  revert hins
  rw [← heq]
  intro hins'
  rfl

private theorem stepPackCold_eq_stepLoop {P : Prog} {env : PackEnv} (hfns : env.fns = P.fns)
    {c : VM.LoopCfg} (hc : VM.PoolSafe P c)
    {idx : UInt32} (hidx : idx.toNat < env.cold.size)
    (heq : env.cold[idx.toNat]'hidx = P.code.uget c.pc hc.hpc)
    (hsafe : VM.InstrSafe P ⟨c.pc, c.hi, c.mem, c.ctl.stk, c.ctl.retCount⟩
      (env.cold[idx.toNat]'hidx)) :
    stepPackCold P env hfns c.pc c.hi c.mem c.ctl hc.hmem hc.hhi hc.hpool idx hidx hsafe =
      VM.stepLoop P c hc := by
  unfold stepPackCold
  have h1 : P.code.uget c.pc hc.hpc = env.cold.uget idx.toUSize (pack_u32_toUSize_lt hidx) := by
    simpa [Array.uget, UInt32.toNat_toUSize] using heq.symm
  rw [stepLoop_of_instr_eq hc h1 (by simpa [Array.uget, UInt32.toNat_toUSize] using hsafe)]
  rcases env with ⟨fns, consts, cold⟩
  dsimp only at hfns hsafe ⊢
  subst hfns
  rfl

private theorem execCall_congr_fns {P : Prog} {fns : Array FnInfo} (hfns : fns = P.fns)
    (pc : USize) (hi mem : ByteArray) (ctl : VM.CallStk) (fnIdx : UInt32) (ab rb : Slot)
    (hhi : hi.size < USize.size) (hpool : VM.PoolOk ctl.pool)
    (h1 : fnIdx.toNat < fns.size) (h2 : Frame.SliceOk hi ab (fns[fnIdx.toNat]'h1).arity)
    (h3 : (fns[fnIdx.toNat]'h1).arity.toNat ≤ (fns[fnIdx.toNat]'h1).numSlots.toNat)
    (h1' : fnIdx.toNat < P.fns.size) (h2' : Frame.SliceOk hi ab (P.fns[fnIdx.toNat]'h1').arity)
    (h3' : (P.fns[fnIdx.toNat]'h1').arity.toNat ≤ (P.fns[fnIdx.toNat]'h1').numSlots.toNat) :
    VM.execCall fns pc hi mem ctl fnIdx ab rb hhi hpool h1 h2 h3 =
      VM.execCall P.fns pc hi mem ctl fnIdx ab rb hhi hpool h1' h2' h3' := by
  revert h1 h2 h3; rw [hfns]; intros; rfl

private theorem u8_eq_iff (a b : UInt8) : (a = b) ↔ a.toNat = b.toNat :=
  ⟨congrArg UInt8.toNat, UInt8.toNat.inj⟩

private theorem br_decide_eq {P : Prop} [Decidable P] {α : Type} (t f : α) :
    (if decide P = true then t else f) = (if P then t else f) := by
  by_cases h : P <;> simp [h]

section
local macro "pack_close" : tactic =>
  `(tactic|
    first
    | done
    | (dsimp only [VM.stepSafeAux]
       simp only [pg1, pg2, pg3, pg4, pg5, ld1_and_ff, ld4_and_ffffffff,
         u64_and_allOnes, u64_mod64_eq_and63, vmEvalCmp_eq_0, vmEvalCmp_eq_1, vmEvalCmp_eq_2,
         vmEvalCmp_eq_3, vmEvalCmp_eq_4, vmEvalCmp_eq_5, vmEvalCmp_eq_sge8,
         vmEvalCmp_eq_sge64, vmEvalCmp_eq_slt64, br_decide_eq,
         Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
       try rfl))

set_option linter.unusedSimpArgs false in
private theorem stepPackSecondary_sound (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (env : PackEnv)
    (henv : env = ⟨pp.fns, pp.consts, pp.cold⟩) (w : ByteArray) (hw : w = pp.words)
    (pc : USize) (hi mem : ByteArray) (ctl : VM.CallStk)
    (hp : VM.PoolHalts P ⟨pc, hi, mem, ctl⟩)
    (hf : (pc * 8).toNat + 8 ≤ w.size)
    (hsec : 40 < (@pb0 w (pc * 8) hf).toNat ∧ @pb0 w (pc * 8) hf ≠ 255) :
    PackedStepRel P ⟨pc, hi, mem, ctl⟩
      (stepPackSecondary P pp hchk env henv w hw pc hi mem ctl hp hf) := by
  cases henv; cases hw
  have hs := hp.poolSafe
  have hm := (checkPacked_sound hchk).1
  have hz : pp.words.size < packWordsLimit := checkMeta_words_lt hm
  have hpc := hs.hpc
  let hdecBase (op : UInt8) (hOp : pb0 pp.words hf = op) (hns : superDescOfOp? op = none) :
      decodeWord pp.words pp.consts pp.cold (pc * 8) hf hz = some (P.code.uget pc hpc) :=
    decodeBase_of_op hchk rfl hpc hf hOp hns
  unfold stepPackSecondary
  dsimp only
  split
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op41 hOp (hdecBase 41 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op42 hOp (hdecBase 42 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    exact stepSuperPair_sound P pp hchk pp.words rfl pc hi mem ctl hp hf .movI32 .movI32 rfl
      ⟨⟨43, .pair .movI32 .movI32⟩, by rw [hOp]; rfl, rfl⟩
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op44 hOp (hdecBase 44 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      rw [stepLoop_of_instr_eq hs (dec_op45 hOp (hdecBase 45 hOp rfl)) (by trivial)] <;> rfl
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op46 hOp (hdecBase 46 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op47 hOp (hdecBase 47 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op48 hOp (hdecBase 48 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    exact stepSuperTriple_sound P pp hchk pp.words rfl pc hi mem ctl hp hf
      .st8 .addI64 .jmp rfl rfl ⟨⟨49, .triple .st8 .addI64 .jmp⟩, by rw [hOp]; rfl, rfl⟩
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op50 hOp (hdecBase 50 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op51 hOp (hdecBase 51 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    exact stepSuperPair_sound P pp hchk pp.words rfl pc hi mem ctl hp hf .addI64 .ld8 rfl
      ⟨⟨52, .pair .addI64 .ld8⟩, by rw [hOp]; rfl, rfl⟩
  · next hOp =>
    exact stepSuperPair_sound P pp hchk pp.words rfl pc hi mem ctl hp hf .lshrI .juge rfl
      ⟨⟨53, .pair .lshrI .juge⟩, by rw [hOp]; rfl, rfl⟩
  · next hOp =>
    exact stepSuperTriple_sound P pp hchk pp.words rfl pc hi mem ctl hp hf
      .addM64 .ld1 .jeqI8 rfl rfl ⟨⟨54, .triple .addM64 .ld1 .jeqI8⟩, by rw [hOp]; rfl, rfl⟩
  · next hOp =>
    exact stepSuperPair_sound P pp hchk pp.words rfl pc hi mem ctl hp hf .movI32 .jmp rfl
      ⟨⟨55, .pair .movI32 .jmp⟩, by rw [hOp]; rfl, rfl⟩
  · next hOp =>
    exact stepSuperPair_sound P pp hchk pp.words rfl pc hi mem ctl hp hf .cmpIuge32 .jnz rfl
      ⟨⟨56, .pair .cmpIuge32 .jnz⟩, by rw [hOp]; rfl, rfl⟩
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op57 hOp (hdecBase 57 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op58 hOp (hdecBase 58 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    exact stepSuperTriple_sound P pp hchk pp.words rfl pc hi mem ctl hp hf
      .st8 .addI32 .jmp rfl rfl ⟨⟨59, .triple .st8 .addI32 .jmp⟩, by rw [hOp]; rfl, rfl⟩
  · next hOp =>
    exact stepSuperTriple_sound P pp hchk pp.words rfl pc hi mem ctl hp hf
      .addM64 .ld8 .subb rfl rfl ⟨⟨60, .triple .addM64 .ld8 .subb⟩, by rw [hOp]; rfl, rfl⟩
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op61 hOp (hdecBase 61 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    exact stepSuperPair_sound P pp hchk pp.words rfl pc hi mem ctl hp hf .ld4x .addI64 rfl
      ⟨⟨62, .pair .ld4x .addI64⟩, by rw [hOp]; rfl, rfl⟩
  · next hOp =>
    exact stepSuperPair_sound P pp hchk pp.words rfl pc hi mem ctl hp hf .ld4x .st4 rfl
      ⟨⟨63, .pair .ld4x .st4⟩, by rw [hOp]; rfl, rfl⟩
  · next hOp =>
    exact stepSuperPair_sound P pp hchk pp.words rfl pc hi mem ctl hp hf .addM64 .ld4x rfl
      ⟨⟨64, .pair .addM64 .ld4x⟩, by rw [hOp]; rfl, rfl⟩
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op65 hOp (hdecBase 65 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op66 hOp (hdecBase 66 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op67 hOp (hdecBase 67 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op68 hOp (hdecBase 68 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)] <;> rfl
    )
  · next hOp =>
    exact stepSuperTriple_sound P pp hchk pp.words rfl pc hi mem ctl hp hf
      .ld4 .addI64 .andI32 rfl rfl ⟨⟨69, .triple .ld4 .addI64 .andI32⟩, by rw [hOp]; rfl, rfl⟩
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op70 hOp (hdecBase 70 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]
      dsimp only [VM.stepSafeAux]
      exact (execCall_congr_fns (checkMeta_fns_eq hm)
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
    )
  · next hOp =>
    exact stepSuperTriple_sound P pp hchk pp.words rfl pc hi mem ctl hp hf
      .shlI32 .ld1x .jeqI8 rfl rfl ⟨⟨71, .triple .shlI32 .ld1x .jeqI8⟩, by rw [hOp]; rfl, rfl⟩
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op72 hOp (hdecBase 72 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    exact stepSuperPair_sound P pp hchk pp.words rfl pc hi mem ctl hp hf .addM64 .ld8 rfl
      ⟨⟨73, .pair .addM64 .ld8⟩, by rw [hOp]; rfl, rfl⟩
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op74 hOp (hdecBase 74 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op75 hOp (hdecBase 75 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    exact stepSuperTriple_sound P pp hchk pp.words rfl pc hi mem ctl hp hf
      .ld4x .ld1x .jneI8 rfl rfl ⟨⟨76, .triple .ld4x .ld1x .jneI8⟩, by rw [hOp]; rfl, rfl⟩
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op77 hOp (hdecBase 77 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op78 hOp (hdecBase 78 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    exact stepSuperTriple_sound P pp hchk pp.words rfl pc hi mem ctl hp hf
      .ld1x .cmpIsge8 .jnz rfl rfl ⟨⟨79, .triple .ld1x .cmpIsge8 .jnz⟩, by rw [hOp]; rfl, rfl⟩
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op80 hOp (hdecBase 80 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op81 hOp (hdecBase 81 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op82 hOp (hdecBase 82 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op83 hOp (hdecBase 83 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op84 hOp (hdecBase 84 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op85 hOp (hdecBase 85 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op86 hOp (hdecBase 86 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op87 hOp (hdecBase 87 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)] <;> rfl
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op88 hOp (hdecBase 88 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]
      dsimp only [VM.stepSafeAux]
      simp only [pg2, vmEvalCmp_eq_sge8]
      rfl
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op89 hOp (hdecBase 89 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op90 hOp (hdecBase 90 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op91 hOp (hdecBase 91 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op92 hOp (hdecBase 92 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op93 hOp (hdecBase 93 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op94 hOp (hdecBase 94 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op95 hOp (hdecBase 95 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op96 hOp (hdecBase 96 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op97 hOp (hdecBase 97 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op98 hOp (hdecBase 98 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op99 hOp (hdecBase 99 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op100 hOp (hdecBase 100 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op101 hOp (hdecBase 101 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op102 hOp (hdecBase 102 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op103 hOp (hdecBase 103 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)] <;> rfl
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op104 hOp (hdecBase 104 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op105 hOp (hdecBase 105 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op106 hOp (hdecBase 106 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op107 hOp (hdecBase 107 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op108 hOp (hdecBase 108 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op109 hOp (hdecBase 109 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op110 hOp (hdecBase 110 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op111 hOp (hdecBase 111 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · exfalso
    rcases hsec with ⟨hgt, hne⟩
    have hns : superDescOfOp? (pb0 pp.words hf) = none := by
      cases hsop : superDescOfOp? (pb0 pp.words hf) with
      | none => rfl
      | some d =>
        exfalso
        rcases superDescOfOp?_some_cases hsop with hle | hmem
        · omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with
            h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
            exact absurd h (by assumption)
    have hdec := decodeWord_of_checkPacked_base hchk hpc hns
    have hval := decodeWord_op_valid hdec
    rcases hval with ⟨hlt, _⟩ | h255
    · simp only [u8_eq_iff, UInt8.reduceToNat, imp_false] at *
      omega
    · exact absurd h255 hne

/-- Multi-step soundness: `stepPacked` executes `1`, `2`, or `3` exact `VM.stepLoop` steps. -/
public theorem stepPacked_sound (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (env : PackEnv)
    (henv : env = ⟨pp.fns, pp.consts, pp.cold⟩) (w : ByteArray) (hw : w = pp.words)
    (pc : USize) (hi mem : ByteArray) (ctl : VM.CallStk)
    (hp : VM.PoolHalts P ⟨pc, hi, mem, ctl⟩) :
    PackedStepRel P ⟨pc, hi, mem, ctl⟩
      (stepPacked P pp hchk env henv w hw pc hi mem ctl hp) := by
  cases henv; cases hw
  have hs := hp.poolSafe
  have hm := (checkPacked_sound hchk).1
  have hz : pp.words.size < packWordsLimit := checkMeta_words_lt hm
  have hpc := hs.hpc
  have hf : (pc * 8).toNat + 8 ≤ pp.words.size := by
    rw [pack_pc_mul8_toNat hm hpc, checkMeta_words_size hm]; omega
  let hdecBase (op : UInt8) (hOp : pb0 pp.words hf = op) (hns : superDescOfOp? op = none) :
      decodeWord pp.words pp.consts pp.cold (pc * 8) hf hz = some (P.code.uget pc hpc) :=
    decodeBase_of_op hchk rfl hpc hf hOp hns
  unfold stepPacked
  dsimp only
  split
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op0 hOp (hdecBase 0 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]
      rw [br_decide_eq]; dsimp only [VM.stepSafeAux]; unfold pg1 pg2; rfl
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op1 hOp (hdecBase 1 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    exact stepSuperTriple_sound P pp hchk pp.words rfl pc hi mem ctl hp hf
      .shlI64 .addM64 .ld8 rfl rfl ⟨⟨2, .triple .shlI64 .addM64 .ld8⟩, by rw [hOp]; rfl, rfl⟩
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op3 hOp (hdecBase 3 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]
      rw [br_decide_eq]; dsimp only [VM.stepSafeAux]; unfold pg1 pg2; rfl
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op4 hOp (hdecBase 4 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    exact stepSuperPair_sound P pp hchk pp.words rfl pc hi mem ctl hp hf .shlI64 .addM64 rfl
      ⟨⟨5, .pair .shlI64 .addM64⟩, by rw [hOp]; rfl, rfl⟩
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op6 hOp (hdecBase 6 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    exact stepSuperTriple_sound P pp hchk pp.words rfl pc hi mem ctl hp hf
      .shlI64 .addM64 .ld4 rfl rfl ⟨⟨7, .triple .shlI64 .addM64 .ld4⟩, by rw [hOp]; rfl, rfl⟩
  · next hOp =>
    exact stepSuperPair_sound P pp hchk pp.words rfl pc hi mem ctl hp hf .addI32 .jmp rfl
      ⟨⟨8, .pair .addI32 .jmp⟩, by rw [hOp]; rfl, rfl⟩
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op9 hOp (hdecBase 9 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op10 hOp (hdecBase 10 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)] <;> rfl
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op11 hOp (hdecBase 11 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op12 hOp (hdecBase 12 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op13 hOp (hdecBase 13 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    exact stepSuperTriple_sound P pp hchk pp.words rfl pc hi mem ctl hp hf
      .shlI64 .or .st8 rfl rfl ⟨⟨14, .triple .shlI64 .or .st8⟩, by rw [hOp]; rfl, rfl⟩
  · next hOp =>
    exact stepSuperTriple_sound P pp hchk pp.words rfl pc hi mem ctl hp hf
      .lshrI .addI64 .jmp rfl rfl ⟨⟨15, .triple .lshrI .addI64 .jmp⟩, by rw [hOp]; rfl, rfl⟩
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op16 hOp (hdecBase 16 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op17 hOp (hdecBase 17 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op18 hOp (hdecBase 18 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    exact stepSuperPair_sound P pp hchk pp.words rfl pc hi mem ctl hp hf .addI64 .jmp rfl
      ⟨⟨19, .pair .addI64 .jmp⟩, by rw [hOp]; rfl, rfl⟩
  · next hOp =>
    exact stepSuperPair_sound P pp hchk pp.words rfl pc hi mem ctl hp hf .addI64 .ld4 rfl
      ⟨⟨20, .pair .addI64 .ld4⟩, by rw [hOp]; rfl, rfl⟩
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op21 hOp (hdecBase 21 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op22 hOp (hdecBase 22 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    exact stepSuperPair_sound P pp hchk pp.words rfl pc hi mem ctl hp hf .cmpIult32 .jnz rfl
      ⟨⟨23, .pair .cmpIult32 .jnz⟩, by rw [hOp]; rfl, rfl⟩
  · next hOp =>
    exact stepSuperPair_sound P pp hchk pp.words rfl pc hi mem ctl hp hf .movI32 .st4 rfl
      ⟨⟨24, .pair .movI32 .st4⟩, by rw [hOp]; rfl, rfl⟩
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op25 hOp (hdecBase 25 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op26 hOp (hdecBase 26 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op27 hOp (hdecBase 27 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op28 hOp (hdecBase 28 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op29 hOp (hdecBase 29 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    exact stepSuperPair_sound P pp hchk pp.words rfl pc hi mem ctl hp hf .addM64 .ld4 rfl
      ⟨⟨30, .pair .addM64 .ld4⟩, by rw [hOp]; rfl, rfl⟩
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op31 hOp (hdecBase 31 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op32 hOp (hdecBase 32 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    exact stepSuperTriple_sound P pp hchk pp.words rfl pc hi mem ctl hp hf
      .addI32 .shlI64 .addM64 rfl rfl ⟨⟨33, .triple .addI32 .shlI64 .addM64⟩, by rw [hOp]; rfl, rfl⟩
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op34 hOp (hdecBase 34 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op35 hOp (hdecBase 35 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    exact stepSuperPair_sound P pp hchk pp.words rfl pc hi mem ctl hp hf .mov .jmp rfl
      ⟨⟨36, .pair .mov .jmp⟩, by rw [hOp]; rfl, rfl⟩
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op37 hOp (hdecBase 37 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    exact stepSuperTriple_sound P pp hchk pp.words rfl pc hi mem ctl hp hf
      .addM64 .ld8 .st8 rfl rfl ⟨⟨38, .triple .addM64 .ld8 .st8⟩, by rw [hOp]; rfl, rfl⟩
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op39 hOp (hdecBase 39 hOp rfl)
      rw [stepLoop_of_instr_eq hs h (cast_hins h hs.hins)]; pack_close
    )
  · next hOp =>
    exact stepSuperTriple_sound P pp hchk pp.words rfl pc hi mem ctl hp hf
      .addM64 .movI32 .st1 rfl rfl ⟨⟨40, .triple .addM64 .movI32 .st1⟩, by rw [hOp]; rfl, rfl⟩
  · next hOp =>
    have hdec := hdecBase 255 hOp rfl
    exact PackedStepRel.one hs _ (stepPackCold_eq_stepLoop (env := ⟨pp.fns, pp.consts, pp.cold⟩)
      (checkMeta_fns_eq hm) hs (decodeWord_cold_bound hOp hdec)
      (decodeWord_cold_ins hOp hdec) _).symm
  · exact stepPackSecondary_sound P pp hchk ⟨pp.fns, pp.consts, pp.cold⟩ rfl pp.words rfl
      pc hi mem ctl hp _ ⟨by
        simp only [u8_eq_iff, UInt8.reduceToNat, imp_false] at *; omega,
        by assumption⟩
end

public structure TransCfg (P : Prog) where
  cfg : VM.LoopCfg
  h : VM.PoolHalts P cfg

public instance instTransCfgWF {P : Prog} : WellFoundedRelation (TransCfg P) :=
  ⟨fun a b => Relation.TransGen (VM.PoolRel P) ⟨a.cfg, a.h⟩ ⟨b.cfg, b.h⟩,
   ⟨fun x => by
     have hacc : Acc (Relation.TransGen (VM.PoolRel P)) ⟨x.cfg, x.h⟩ :=
       acc_transGen ((VM.poolRel_wf P).apply ⟨x.cfg, x.h⟩)
     exact InvImage.accessible
       (fun y : TransCfg P => (⟨y.cfg, y.h⟩ : { c : VM.LoopCfg // VM.PoolHalts P c })) hacc⟩⟩

/-- Fuel-free proof-carrying packed VM loop (`≤ 6` runtime C args: `env`, `w`, `pc`, `hi`,
`mem`, `ctl`). Terminates well-foundedly on `VM.PoolHalts` via `stepPacked_sound`. -/
@[expose] public def runPackedLoop (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (env : PackEnv)
    (henv : env = ⟨pp.fns, pp.consts, pp.cold⟩) (w : ByteArray) (hw : w = pp.words)
    (pc : USize) (hi mem : ByteArray) (ctl : VM.CallStk)
    (h : VM.PoolHalts P ⟨pc, hi, mem, ctl⟩) : List UInt64 × ByteArray :=
  match hres : stepPacked P pp hchk env henv w hw pc hi mem ctl h with
  | .done rs mem' => (rs, mem')
  | .next pc' hi' mem' ctl' =>
    have hrel : PackedStepRel P ⟨pc, hi, mem, ctl⟩ (.next pc' hi' mem' ctl') :=
      hres ▸ stepPacked_sound P pp hchk env henv w hw pc hi mem ctl h
    have hn' := PackedStepRel.next h hrel
    runPackedLoop P pp hchk env henv w hw pc' hi' mem' ctl' hn'.1
termination_by (⟨⟨pc, hi, mem, ctl⟩, h⟩ : TransCfg P)
decreasing_by exact hn'.2

/-- Fuel-free packed VM entrypoint taking `checkPacked P pp = true` and `VM.SafeHalts P s`,
matching `VM.runSafe`'s signature (zero fuel, zero heap instruction boxes). -/
@[expose, inline] public def runPackedSafe (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (pc : USize) (_lo : Unit)
    (hi mem : ByteArray) (stk : List VM.SavedFrame) (retCount : UInt16)
    (h : VM.SafeHalts P ⟨pc, hi, mem, stk, retCount⟩) : List UInt64 × ByteArray :=
  runPackedLoop P pp hchk ⟨pp.fns, pp.consts, pp.cold⟩ rfl pp.words rfl
    pc hi mem ⟨stk, [], retCount, 0⟩ (VM.PoolHalts.of_safeHalts h)

end LeanQbe.T.FastInterp
