module

public import KrakenASL.Proofs.Wp
public import KrakenASL.Proofs.Eval
public import KrakenASL.Proofs.BranchEval
public import KrakenASL.Proofs.MemBytes
public import KrakenASL.Proofs.NoRetired
public import KrakenASL.Proofs.KrakenMem

/-! # The spec's memory access, against Kraken's memory

Loads and stores reach the spec's `Mem` accessor, which checks alignment, may split a misaligned
access into bytes, and calls `AArch64_MemSingle` (replaced by Kraken's flat memory,
`translate/asl/replacements.asl`) on each piece. This file evaluates `Mem` for a general-purpose
register access (`GprAcc`) in the environment `Inv`:

- if every byte is mapped, a read returns the bytes little-endian, and a write stores them, whichever
  path `Mem` takes (one access, or one per byte); the state is otherwise unchanged;
- if some byte is not mapped, no behaviour returns normally (`NoOk`): the access faults.

It also evaluates what precedes the access in every load and store: the access descriptor
(`CreateAccDescGPR`), `CheckSPAlignment` and `AddressAdd`. -/

@[expose] public section

open Kraken.AArch64

namespace KrakenASL.Proofs

open KrakenASL KrakenASL.Spec KrakenASL.Asl

/-! ## Configuration queries only read the state -/

theorem pres_feat (f : Feature) : Pres (IsFeatureImplemented f) := by
  unfold IsFeatureImplemented; pres

theorem pres_scr : Pres SCR := by unfold SCR; pres
theorem pres_scr3 : Pres SCR_EL3 := by unfold SCR_EL3; pres
theorem pres_hcr : Pres HCR_EL2 := by unfold HCR_EL2; pres
theorem pres_haveEL (e : Bits) : Pres (HaveEL e) := by
  have := pres_feat; unfold HaveEL; pres
theorem pres_haveA32 (e : Bits) : Pres (HaveAArch32EL e) := by
  have := pres_feat; unfold HaveAArch32EL; pres
theorem pres_haveA64 : Pres HaveAArch64 := by have := pres_feat; unfold HaveAArch64; pres
theorem pres_hss : Pres HaveSecureState := by have := pres_feat; unfold HaveSecureState; pres
theorem pres_soi : Pres SecureOnlyImplementation := by
  have := pres_feat; have := pres_haveEL; unfold SecureOnlyImplementation; pres
theorem pres_isb3 : Pres IsSecureBelowEL3 := by
  have := pres_feat; have := pres_haveEL; have := pres_haveA64; have := pres_scr
  have := pres_scr3; have := pres_soi; unfold IsSecureBelowEL3; pres
theorem pres_e2h : Pres EffectiveHCR_EL2_E2H := by
  have := pres_feat; have := pres_hcr; unfold EffectiveHCR_EL2_E2H; pres

/-- The spec's mutually recursive configuration queries other than `ELUsingAArch32` only read the
state, given an `ELUsingAArch32` that does. -/
theorem pres_with {lim : Bits → M Bool} (h : ∀ e, Pres (lim e)) :
    Pres (IsSecureEL2Enabled_with lim) ∧ Pres (EL2Enabled_with lim) ∧
    (∀ e, Pres (ELIsInHost_with lim e)) ∧ Pres (EffectiveSCR_EL3_NS_with lim) ∧
    Pres (EffectiveSCR_EL3_RW_with lim) ∧ (∀ e s, Pres (ELStateUsingAArch32K_with lim e s)) ∧
    (∀ e s, Pres (ELStateUsingAArch32_with lim e s)) := by
  have := pres_feat; have := pres_haveEL; have := pres_haveA64; have := pres_haveA32
  have := pres_scr; have := pres_scr3; have := pres_soi; have := pres_hcr; have := pres_isb3
  have := pres_hss; have := pres_e2h
  have h1 : Pres (IsSecureEL2Enabled_with lim) := by unfold IsSecureEL2Enabled_with; pres
  have h2 : Pres (EL2Enabled_with lim) := by unfold EL2Enabled_with; pres
  have h3 : ∀ e, Pres (ELIsInHost_with lim e) := by intro e; unfold ELIsInHost_with; pres
  have h4 : Pres (EffectiveSCR_EL3_NS_with lim) := by unfold EffectiveSCR_EL3_NS_with; pres
  have h5 : Pres (EffectiveSCR_EL3_RW_with lim) := by unfold EffectiveSCR_EL3_RW_with; pres
  have h6 : ∀ e s, Pres (ELStateUsingAArch32K_with lim e s) := by
    intro e s; unfold ELStateUsingAArch32K_with; pres
  have h7 : ∀ e s, Pres (ELStateUsingAArch32_with lim e s) := by
    intro e s; unfold ELStateUsingAArch32_with; pres
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- `ELUsingAArch32` only reads the state, whatever room its `recurselimit` leaves. -/
theorem pres_lim : ∀ (n : Nat) (e : Bits), Pres (ELUsingAArch32_rec n e)
  | 0, _ => by rw [ELUsingAArch32_rec]; exact Pres.lift_fail _
  | n + 1, _ => by
    have := (pres_with (pres_lim n)).2.2.2.2.2.2
    have := pres_isb3
    rw [ELUsingAArch32_rec]; pres

theorem pres_ssael (e : Bits) : Pres (SecurityStateAtEL e) := by
  obtain ⟨-, h1, -, h7, -, -, -⟩ := pres_with (pres_lim 3)
  have := pres_feat; have := pres_haveEL; have := pres_soi; have := pres_scr; have := pres_scr3
  have : Pres EL2Enabled := h1
  have : ∀ e, Pres (ELUsingAArch32 e) := pres_lim 3
  have : Pres EffectiveSCR_EL3_NS := h7
  have : Pres EffectiveSCR_EL3_NSE := by unfold EffectiveSCR_EL3_NSE; pres
  unfold SecurityStateAtEL; pres

/-- A bind that returns normally ran its first part to a normal return. -/
theorem Outcome.ok_of_bind_ok {ε α β} {o : Outcome ε α} {f : α → Outcome ε β} {b : β}
    (h : o.bind f = .ok b) : ∃ a, o = .ok a ∧ f a = .ok b := by
  cases o with
  | ok a => exact ⟨a, rfl, h⟩
  | exc e => cases h
  | fail m => cases h
  | chooseBits w k => cases h
  | chooseInt k => cases h

/-- EL0's security state is defined in the environment: `NoAlignCheck` computes it (through
`TranslationRegime`) without failing. -/
theorem secState_run (σ : St) (h : Inv σ) :
    ∃ ss, (SecurityStateAtEL ⟨2, 0⟩).run σ = .ok (ss, σ) := by
  have ha := h.noAlignCheck σ rfl
  have hel := h.el0
  simp only [AlignmentEnforced, TranslationRegime, CurrentSecurityState, bind_run, getThe_run,
    Outcome.ok_bind', hel] at ha
  simp (config := { decide := true }) only [Asl.Bits.eq, Asl.Bits.lit, ite_true, ite_false,
    ite_run] at ha
  simp only [bind_run, getThe_run, Outcome.ok_bind', hel] at ha
  obtain ⟨_, h0, -⟩ := Outcome.ok_of_bind_ok ha
  obtain ⟨⟨ss, σ1⟩, h1, -⟩ := Outcome.ok_of_bind_ok h0
  have := (pres_ssael _).eq_of_ok h1
  subst this
  exact ⟨ss, h1⟩


theorem pres_s1tr (e : Bits) : Pres (S1TranslationRegime e) := by
  obtain ⟨-, -, h5, -, -, -, -⟩ := pres_with (pres_lim 3)
  have : ∀ e, Pres (ELUsingAArch32 e) := pres_lim 3
  have : ∀ e, Pres (ELIsInHost e) := h5
  have := pres_feat; have := pres_haveEL; have := pres_scr
  unfold S1TranslationRegime; pres

theorem pres_sctlrx : Pres SCTLR_ELx := by
  have := pres_s1tr
  have : Pres «S1TranslationRegime-1» := by unfold «S1TranslationRegime-1»; pres
  have : Pres SCTLR_EL1 := by unfold SCTLR_EL1; pres
  have : Pres SCTLR_EL2 := by unfold SCTLR_EL2; pres
  have : Pres SCTLR_EL3 := by unfold SCTLR_EL3; pres
  have : ∀ r, Pres (SCTLR_EL r) := by intro r; unfold SCTLR_EL; pres
  unfold SCTLR_ELx; pres

/-- EL0's system control register is defined in the environment, and wide enough for the bits the
spec reads: `LittleEndian` computes it (through `BigEndian`) and reads its bit 24. -/
theorem sctlr_run (σ : St) (h : Inv σ) : ∃ v : Bits, SCTLR_ELx.run σ = .ok (v, σ) ∧ 25 ≤ v.w := by
  have hb := h.littleEndian σ rfl
  have hu := usingAArch32_run σ h
  have hel := h.el0
  have e1 : (AccessType.AccessType_GPR == AccessType.AccessType_NV2) = false := rfl
  simp only [BigEndian, IsFeatureImplemented, bind_run, getThe_run, pure_run, Outcome.ok_bind', e1,
    Bool.and_false, Bool.false_eq_true, ite_false, hu, hel, ite_run] at hb
  simp (config := { decide := true }) only [Asl.Bits.eq, Asl.Bits.lit, ite_true] at hb
  obtain ⟨⟨v, σ1⟩, h1, h2⟩ := Outcome.ok_of_bind_ok hb
  have := pres_sctlrx.eq_of_ok h1
  subst this
  refine ⟨v, h1, ?_⟩
  simp only [Bits.slice] at h2
  split at h2
  · omega
  · cases h2

/-! ## The access descriptor of a general-purpose load or store -/

/-- What the memory access path reads of the descriptor of an ordinary load or store at EL0. -/
structure GprAcc (a : AccessDescriptor) : Prop where
  acctype : a.acctype = .AccessType_GPR
  el : a.el = Bits.lit 2 0
  exclusive : a.exclusive = false
  atomicop : a.atomicop = false
  rcw : a.rcw = false
  ls64 : a.ls64 = false
  acqsc : a.acqsc = false
  acqpc : a.acqpc = false
  relsc : a.relsc = false
  lscp : a.lscp = false

/-- The descriptor of the bytes after the first of a split access is still an ordinary one. -/
theorem GprAcc.split {a : AccessDescriptor} (ha : GprAcc a) :
    GprAcc { a with acctype := .AccessType_GPR, ispair := false, lowestaddress := false } :=
  ⟨rfl, ha.el, ha.exclusive, ha.atomicop, ha.rcw, ha.ls64, ha.acqsc, ha.acqpc, ha.relsc, ha.lscp⟩

theorem createAcc_run (σ : St) (h : Inv σ) (memop : MemOp) (nt tc ispair : Bool) (rt rt2 : Int)
    (P : AccessDescriptor × St → Prop) (Q : Exn × St → Prop)
    (hP : ∀ a, GprAcc a → a.ispair = ispair → P (a, σ)) :
    ((«CreateAccDescGPR-2» memop nt false tc ispair rt rt2).run σ).All P Q := by
  obtain ⟨ss, hss⟩ := secState_run σ h
  have hel := h.el0
  simp only [«CreateAccDescGPR-2», NewAccDesc, GenMPAMCurEL, GenMPAMAtEL, «NewAccDesc-1»,
    bind_run, getThe_run, pure_run, hel, hss, Asl.arbEnum, Asl.arbBits, arbInteger_run,
    arbBitVec_run, Outcome.ok_bind', Outcome.All_bind, Outcome.All_chooseBits,
    Outcome.All_chooseInt, Outcome.All_ok, Bool.not_false, ite_true, Int.reduceLE]
  intros
  exact hP _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl

/-! ## Address arithmetic: base plus offset (`NoPointerCheck`) -/

theorem pointerCheck_run (σ : St) (h : Inv σ) (r b : Bits) (hr : r.w = 64) (hb : b.w = 64) :
    (PointerCheckAtEL (Bits.lit 2 0) r b false).run σ = .ok (r, σ) := by
  have hc : (EffectiveCPTA (Bits.lit 2 0)).run σ = .ok (⟨1, 0⟩, σ) := h.noPointerCheck σ rfl
  obtain ⟨rw, rv⟩ := r; obtain ⟨bw, bv⟩ := b
  simp only at hr hb; subst hr hb
  simp only [PointerCheckAtEL, Bits.slice, bind_run, pure_run, Outcome.ok_bind', ite_run]
  simp (config := { decide := true }) only [ite_true, Outcome.ok_bind']
  split
  · simp only [hc, Outcome.ok_bind']
    simp (config := { decide := true }) only [Bits.eq, Bits.lit, ite_false]
  · simp (config := { decide := true }) only [ite_false]

theorem addressAdd_run (σ : St) (h : Inv σ) (b o : Bits) (a : AccessDescriptor) (hb : b.w = 64) (ha : a.el = Bits.lit 2 0) :
    («AddressAdd-1» b o a).run σ = .ok (⟨64, b.v.setWidth 64 + o.v.setWidth 64⟩, σ) := by
  have e : b.add o = ⟨64, b.v.setWidth 64 + o.v.setWidth 64⟩ := by
    obtain ⟨bw, bv⟩ := b; simp only at hb; subst hb
    simp [Bits.add, Bits.like]
  simp only [«AddressAdd-1», PointerAddCheckAtEL, bind_run, pure_run, Outcome.ok_bind', ha, e,
    pointerCheck_run σ h ⟨64, _⟩ b rfl hb]

theorem addressIncrement_run (σ : St) (h : Inv σ) (b : Bits) (i : Int) (a : AccessDescriptor)
    (hb : b.w = 64) (ha : a.el = Bits.lit 2 0) :
    (AddressIncrement b i a).run σ = .ok (⟨64, b.v.setWidth 64 + BitVec.ofInt 64 i⟩, σ) := by
  have e : b.add ⟨64, BitVec.ofInt 64 (i >>> (0 : Nat))⟩ =
      ⟨64, b.v.setWidth 64 + BitVec.ofInt 64 i⟩ := by
    obtain ⟨bw, bv⟩ := b; simp only at hb; subst hb
    simp [Bits.add, Bits.like]
  simp only [AddressIncrement, «AddressIncrement-1», Asl.Int.slice, PointerAddCheckAtEL,
    ConstrainUnpredictableBool, bind_run, pure_run, getThe_run, Outcome.ok_bind', ha, ite_run]
  simp (config := { decide := true }) only [ite_true, Outcome.ok_bind', Int.reduceToNat]
  rw [e]
  split
  · simp only [pointerCheck_run σ h ⟨64, _⟩ b rfl hb, Outcome.ok_bind']
  · simp only

/-! ## One access to Kraken's memory -/

/-- The replacement's stand-in for the tag check passes: tag-check faults have no effect at EL0
(`Inv.noTagCheck`). -/
theorem tagCheck_run (σ : St) (h : Inv σ) (a : AccessDescriptor) (hel : a.el = Bits.lit 2 0)
    (read : Bool) : (KrakenTagCheck a read).run σ = .ok ((), σ) := by
  have ht := h.noTagCheck σ rfl read
  have e : (TCFType.TCFType_Ignore != TCFType.TCFType_Ignore) = false := rfl
  simp only [KrakenTagCheck, hel, bind_run, ite_run, pure_run]
  cases a.tagchecked
  · rfl
  · simp only [ite_true, show Bits.lit 2 0 = ⟨2, 0⟩ from rfl, ht, Outcome.ok_bind', e, Bool.false_eq_true, ite_false]

/-- A mapped byte is at a `Low` address when the memory is in user space (`MemLow`). -/
theorem low_of_isSome {m : Asl.Mem} (hlow : MemLow m) {a : BitVec 64}
    (h : (m.get? a).isSome = true) : Low a :=
  hlow a (by rw [Std.ExtHashMap.mem_iff_isSome_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]; exact h)

theorem low_of_mapped {m : Asl.Mem} (hlow : MemLow m) {a : BitVec 64} {n : Nat}
    (hm : Asl.Mem.mapped m a n = true) (i : Nat) (hi : i < n) : Low (a + BitVec.ofNat 64 i) := by
  simp only [Asl.Mem.mapped, List.all_eq_true, List.mem_range] at hm
  exact low_of_isSome hlow (hm i hi)

theorem low_of_mapped0 {m : Asl.Mem} (hlow : MemLow m) {a : BitVec 64} {n : Nat}
    (hm : Asl.Mem.mapped m a n = true) (hn : 0 < n) : Low a := by
  simpa using low_of_mapped hlow hm 0 hn

/-- Storing at mapped addresses maps no new address, so the memory stays in user space. -/
theorem memLow_storeBytes {m : Asl.Mem} (hlow : MemLow m) (a : BitVec 64) (bs : List UInt8)
    (hm : Asl.Mem.mapped m a bs.length = true) : MemLow (m.storeBytes a bs) := by
  intro p hp
  rcases mem_storeBytes hp with hp | ⟨i, hi, rfl⟩
  · exact hlow p hp
  · exact low_of_mapped hlow hm i hi

/-- Kraken's store (`Mem.storeInt`) at mapped bytes keeps the memory in user space. -/
theorem memLow_storeInt {m : Asl.Mem} (hlow : MemLow m) (a : BitVec 64) (n : Nat) (v : Int)
    (hm : Asl.Mem.mapped m a n = true) : MemLow (_root_.Mem.storeInt m a n v) :=
  storeInt_eq_storeBytes m a n v ▸
    memLow_storeBytes hlow a (Int.toBytes n v) (by rw [Int.toBytes_length]; exact hm)

/-- The spec's memory is in user space, when related to Kraken's (`Rel.memLow`). -/
theorem _root_.KrakenASL.Rel.memLowσ {st : MachineState} {σ : St} (h : Rel st σ) :
    MemLow σ.mem := h.mem ▸ h.memLow

theorem top9_eq_zero_iff (addr : BitVec 64) :
    ((addr >>> 55).setWidth 9).toNat = 0 ↔ Low addr := by
  have := addr.isLt
  simp only [Low, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

/-- The replacement's refusal of an address that is not user space passes a `Low` address. -/
theorem addrCheck_run (σ : St) (addr : BitVec 64) (hl : Low addr) :
    (KrakenAddrCheck ⟨64, addr⟩).run σ = .ok ((), σ) := by
  have e := (top9_eq_zero_iff addr).mpr hl
  simp [KrakenAddrCheck, IsZero, «Zeros-1», Asl.Int.slice, Bits.slice, Bits.eq, e]

/-- ... and is a model failure on any other address. -/
theorem addrCheck_bad (σ : St) (addr : BitVec 64) (hl : ¬ Low addr) :
    ((KrakenAddrCheck ⟨64, addr⟩).run σ).Bad := by
  have e : ¬ (addr.toNat >>> 55 % 512 = 0) := by
    have := addr.isLt; simp only [Low] at hl; rw [Nat.shiftRight_eq_div_pow]; omega
  simp [KrakenAddrCheck, IsZero, «Zeros-1», Asl.Int.slice, Bits.slice, Bits.eq, Asl.unreachable]
  rw [ite_eq_right e]
  trivial

theorem checkAlign_run (σ : St) (h : Inv σ) (addr : Bits) (a : AccessDescriptor) (ha : GprAcc a)
    (al : Bool) (n : Int) :
    (AArch64_CheckAlignmentFault addr a al n).run σ = .ok (false, σ) := by
  have hae := h.noAlignCheck σ rfl
  simp only [AArch64_CheckAlignmentFault, bind_run, pure_run, Outcome.ok_bind', hae, ha.acctype,
    ha.rcw, ha.ls64, ha.exclusive, ha.atomicop, ha.acqsc, ha.acqpc, ha.relsc, ite_run,
    IsFeatureImplemented, getThe_run, Bool.or_false, Bool.not_false, Bool.and_false,
    Bool.false_eq_true, ite_false]
  have e : (AccessType.AccessType_GPR == AccessType.AccessType_GCS) = false := rfl
  simp only [e, Bool.false_eq_true, ite_false]
  split <;> rfl

theorem isAligned_run (σ : St) (addr : BitVec 64) (n : Nat) (hn : 0 < n) :
    (IsAlignedSize 64 ⟨64, addr⟩ (n : Int)).run σ = .ok (addr.toNat % n == 0, σ) := by
  have hn' : (0 : Int) < n := by omega
  simp only [IsAlignedSize, «IsAlignedSize-1», Asl.assert, Asl.mod, Bits.UInt, bind_run, pure_run,
    gt_iff_lt, hn', decide_true, ite_true, Outcome.ok_bind']
  have e : (addr.toNat : Int).emod n = (addr.toNat : Int) % n := rfl
  have e2 : (((addr.toNat : Int) % n) == 0) = (addr.toNat % n == 0) := by
    cases h1 : (addr.toNat % n == 0) <;> cases h2 : (((addr.toNat : Int) % n) == 0) <;>
      simp_all [beq_iff_eq] <;> omega
  rw [e, e2]

theorem sca_run (σ : St) (h : Inv σ) (addr : BitVec 64) (n : Nat) :
    ∃ g, (AllInSCAGranule ⟨64, addr⟩ (n : Int)).run σ = .ok (g, σ) := by
  obtain ⟨g1, g2, -⟩ := h.scaGranule
  obtain ⟨q, hq⟩ : ∃ q, σ.oracle_ImpDefInt "Aligned quantity for atomic access" = q := ⟨_, rfl⟩
  rw [hq] at g1 g2
  have q1 : q ≤ 4096 := by omega
  have q2 : 3 ≤ q := by omega
  have q3 : 0 < q := by omega
  have n1 : ∀ x : BitVec 64, ((x.toNat : Int) ≥ 0) = True := fun x => by simp
  simp only [AllInSCAGranule, AllInAlignedQuantity, AlignDownSize, «AlignDownSize-1», ImpDefInt,
    Asl.assert, Asl.checkInt, Asl.mod, Asl.Int.slice, Bits.UInt, Bits.addInt, bind_run, getThe_run,
    pure_run, Outcome.ok_bind', hq, ge_iff_le, gt_iff_lt, g1, g2, q1, q2, q3, decide_true,
    Bool.and_self, ite_true, ite_run, n1, decide_true]
  exact ⟨_, rfl⟩

/-- An aligned access of 1, 2, 4 or 8 bytes lies in one atomicity granule: the granule is a
multiple of 8 bytes (`ScaGranuleOK`). -/
theorem sca_aligned (σ : St) (h : Inv σ) (addr : BitVec 64) (k : Nat)
    (hk : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8) (hA : addr.toNat % k = 0) :
    (AllInSCAGranule ⟨64, addr⟩ (k : Int)).run σ = .ok (true, σ) := by
  obtain ⟨g1, g2, g3⟩ := h.scaGranule
  obtain ⟨q, hq⟩ : ∃ q, σ.oracle_ImpDefInt "Aligned quantity for atomic access" = q := ⟨_, rfl⟩
  rw [hq] at g1 g2 g3
  have q1 : q ≤ 4096 := by omega
  have q2 : 3 ≤ q := by omega
  have q3 : 0 < q := by omega
  have n1 : ∀ x : BitVec 64, ((x.toNat : Int) ≥ 0) = True := fun x => by simp
  simp only [AllInSCAGranule, AllInAlignedQuantity, AlignDownSize, «AlignDownSize-1», ImpDefInt,
    Asl.assert, Asl.checkInt, Asl.mod, Asl.Int.slice, Bits.UInt, Bits.addInt, bind_run, getThe_run,
    pure_run, Outcome.ok_bind', hq, ge_iff_le, gt_iff_lt, g1, g2, q1, q2, q3, decide_true,
    Bool.and_self, ite_true, ite_run, n1, decide_true]
  rw [ite_eq_left (by decide), Outcome.ok_bind', ite_eq_left (by decide), Outcome.ok_bind']
  have hx := addr.isLt
  have e0 : ∀ a b : Int, a.emod b = a % b := fun _ _ => rfl
  have e1 : (BitVec.ofInt 64 ((addr.toNat : Int) + ((k : Int) - 1))).toNat = addr.toNat + k - 1 := by
    rw [BitVec.toNat_ofInt]; rcases hk with rfl | rfl | rfl | rfl <;> omega
  have key : ((addr.toNat + k - 1 : Nat) : Int) - ((addr.toNat + k - 1 : Nat) : Int) % q =
      (addr.toNat : Int) - (addr.toNat : Int) % q := by
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        q = 16 ∨ q = 24 ∨ q = 32 ∨ q = 40 ∨ q = 48 ∨ q = 56 ∨ q = 64 := by omega
    all_goals rcases hk with rfl | rfl | rfl | rfl <;> omega
  simp only [e0, e1, key, Asl.Bits.eq, beq_self_eq_true, Bool.and_self]

/-- The replacement's single-copy-atomicity assertion (`KrakenSingleCheck`) on at most 16 bytes
passes on an access aligned to its size without FEAT_LSE2, and in one atomicity granule with it. -/
theorem singleCheck_run (σ : St) (addr : BitVec 64) (k : Nat) (hk : 0 < k) (hk16 : k ≤ 16)
    (a : AccessDescriptor)
    (hal : σ.oracle_IsFeatureImplemented Feature.FEAT_LSE2 = false → addr.toNat % k = 0)
    (hsca : σ.oracle_IsFeatureImplemented Feature.FEAT_LSE2 = true →
      (AllInSCAGranule ⟨64, addr⟩ (k : Int)).run σ = .ok (true, σ)) :
    (KrakenSingleCheck ⟨64, addr⟩ (k : Int) a).run σ = .ok ((), σ) := by
  have e32 : ((k : Int) == 32) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; omega
  cases hL : σ.oracle_IsFeatureImplemented Feature.FEAT_LSE2
  · have hA := hal hL
    simp only [KrakenSingleCheck, IsFeatureImplemented, bind_run, getThe_run, pure_run,
      Outcome.ok_bind', hL, Bool.not_false, ite_true, ite_run, isAligned_run σ addr k hk, hA,
      beq_self_eq_true, Asl.assert]
  · simp only [KrakenSingleCheck, IsFeatureImplemented, bind_run, getThe_run, pure_run,
      Outcome.ok_bind', hL, Bool.not_true, Bool.false_eq_true, ite_false, ite_run, e32,
      Bool.false_and, Bool.not_false, ite_true, hsca hL, Asl.assert]

/-- ... in particular on an aligned access of 1, 2, 4 or 8 bytes. -/
theorem singleCheck_aligned (σ : St) (h : Inv σ) (addr : BitVec 64) (k : Nat)
    (hk : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8) (hA : addr.toNat % k = 0) (a : AccessDescriptor) :
    (KrakenSingleCheck ⟨64, addr⟩ (k : Int) a).run σ = .ok ((), σ) :=
  singleCheck_run σ addr k (by omega) (by omega) a (fun _ => hA)
    (fun _ => sca_aligned σ h addr k hk hA)

/-- ... and on a single byte. -/
theorem singleCheck_byte (σ : St) (h : Inv σ) (addr : BitVec 64) (a : AccessDescriptor) :
    (KrakenSingleCheck ⟨64, addr⟩ ((1 : Nat) : Int) a).run σ = .ok ((), σ) :=
  singleCheck_aligned σ h addr 1 (.inl rfl) (Nat.mod_one _) a

/-- Whatever the access, the assertion passes or is a model failure: what follows a passing one
decides whether the whole is `Bad`. -/
theorem singleCheck_bad (σ : St) (h : Inv σ) (addr : BitVec 64) (k : Nat) (a : AccessDescriptor)
    {β} (f : Unit × St → Outcome (Exn × St) β) (hf : (f ((), σ)).Bad) :
    (((KrakenSingleCheck ⟨64, addr⟩ (k : Int) a).run σ).bind f).Bad := by
  obtain ⟨g, hg⟩ := sca_run σ h addr k
  cases hL : σ.oracle_IsFeatureImplemented Feature.FEAT_LSE2 <;>
  cases hW : σ.oracle_IsFeatureImplemented Feature.FEAT_LS64WB <;> cases g <;>
  simp only [KrakenSingleCheck, IsAlignedSize, «IsAlignedSize-1», IsFeatureImplemented, bind_run,
    getThe_run, pure_run, Outcome.ok_bind', hL, hW, hg, Asl.assert, Asl.mod, ite_run, Bool.not_false,
    Bool.not_true, ite_true, ite_false, Bool.false_eq_true] <;>
  (repeat' (first | (simp only [Outcome.ok_bind']) | split)) <;> first | exact hf | exact trivial

theorem memSingle_run (σ : St) (size : Int) (k : Nat) (hk : size = ((8 * k : Nat) : Int)) (addr : BitVec 64)
    (a : AccessDescriptor) (al : Bool) (bs : List UInt8) (hl : σ.mem.loadBytes addr k = some bs)
    (h : Inv σ) (hel : a.el = Bits.lit 2 0) (hla : Low addr)
    (hc : (KrakenSingleCheck ⟨64, addr⟩ (k : Int) a).run σ = .ok ((), σ)) :
    (AArch64_MemSingle size ⟨64, addr⟩ a al).run σ =
      .ok (⟨(8 * k : Nat), BitVec.ofNat (8 * k) (Nat.ofBytes bs)⟩, σ) := by
  subst hk
  have hd : (Asl.div ((8 * k : Nat) : Int) 8 : M Int) = pure (k : Int) := by
    simp only [Asl.div]; rw [ite_eq_left (by omega)]; congr 1; show ((8 * k : Nat) : Int) / 8 = k; omega
  simp only [AArch64_MemSingle, KrakenMemCheck, krakenMemMapped, krakenMemRead, Asl.memMapped,
    Asl.memRead, bind_run, get_run, pure_run, Outcome.ok_bind', BitVec.setWidth_eq, tagCheck_run σ h a hel,
    addrCheck_run σ addr hla, ite_run, hd, hc]
  have h8 : (((8 * k : Nat) : Int) / 8).toNat = k := by omega
  have h8' : (((8 * k : Nat) : Int)).toNat = 8 * k := by omega
  simp only [Int.toNat_natCast, mapped_of_loadBytes hl, h8, hl, Bool.not_true,
    Bool.false_eq_true, ite_false, Outcome.ok_bind', pure_run]
  rfl

/-! ## The spec's `Mem`, read -/

theorem bigEndian_run (σ : St) (h : Inv σ) : (BigEndian .AccessType_GPR).run σ = .ok (false, σ) :=
  h.littleEndian σ rfl

theorem div8_run (σ : St) (k : Nat) :
    (Asl.div ((8 * k : Nat) : Int) 8 : M Int).run σ = .ok ((k : Int), σ) := by
  simp only [Asl.div]; rw [ite_eq_left (by omega)]; show Outcome.ok _ = _; congr 2
  show ((8 * k : Nat) : Int) / 8 = k; omega

theorem memSingle8_run (σ : St) (addr : BitVec 64) (a : AccessDescriptor) (al : Bool) (b : UInt8)
    (hb : σ.mem.get? addr = some b) (h : Inv σ) (hel : a.el = Bits.lit 2 0) (hla : Low addr) :
    (AArch64_MemSingle 8 ⟨64, addr⟩ a al).run σ = .ok (⟨8, b.toBitVec⟩, σ) := by
  rw [memSingle_run σ 8 1 rfl addr a al [b] (loadBytes_one hb) h hel hla (singleCheck_byte σ h addr a)]
  congr 3
  exact BitVec.eq_of_toNat_eq (by simp [Nat.ofBytes])

theorem ofInt_idx (i : Nat) : BitVec.ofInt 64 (1 + Int.ofNat i) = BitVec.ofNat 64 (i + 1) := by
  rw [show (1 + Int.ofNat i) = ((i + 1 : Nat) : Int) by simp; omega, BitVec.ofInt_natCast]

theorem mem_read (σ : St) (h : Inv σ) (k : Nat) (hk : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8)
    (addr : BitVec 64) (a : AccessDescriptor) (ha : GprAcc a) (hp : a.ispair = false)
    (bs : List UInt8) (hl : σ.mem.loadBytes addr k = some bs) (hlow : MemLow σ.mem) :
    (Spec.Mem ((8 * k : Nat) : Int) ⟨64, addr⟩ a).run σ =
      .ok (⟨8 * k, BitVec.ofNat (8 * k) (Nat.ofBytes bs)⟩, σ) := by
  have hk0 : 0 < k := by omega
  obtain ⟨g, hg⟩ := sca_run σ h addr k
  have e1 : (AccessType.AccessType_GPR == AccessType.AccessType_ASIMD) = false := rfl
  have e2 : (AccessType.AccessType_GPR == AccessType.AccessType_SVE) = false := rfl
  have hz : (Asl.Int.slice 0 0 ((8 * k : Nat) : Int) : M Bits).run σ =
      .ok (⟨8 * k, 0⟩, σ) := by
    simp only [Asl.Int.slice]; rw [ite_eq_left (by omega)]
    show Outcome.ok _ = _; congr 3 <;> simp
  simp only [Spec.Mem, bind_run, div8_run, Outcome.ok_bind', hp, Bool.false_and, Bool.false_eq_true,
    ite_false, isAligned_run σ addr k hk0, checkAlign_run σ h _ a ha, ha.acctype, pure_run, e1, e2,
    Bool.false_and, Bool.and_false, IsFeatureImplemented, getThe_run, ite_run, hg,
    hz]
  obtain ⟨hlen, hget⟩ := loadBytes_spec hl
  have hla : Low addr := low_of_mapped0 hlow (mapped_of_loadBytes hl) hk0
  have hms := fun hc al => memSingle_run σ _ k rfl addr a al bs hl h ha.el hla hc
  have hmsL : σ.oracle_IsFeatureImplemented Feature.FEAT_LSE2 = true → g = true → ∀ al, _ :=
    fun hL hg' => hms (singleCheck_run σ addr k hk0 (by omega) a
      (fun hf => absurd (hL.symm.trans hf) (by decide)) (fun _ => hg' ▸ hg))
  have hfin : (⟨8 * k, BitVec.ofNat (8 * k) (Nat.ofBytes bs)⟩ : Bits) =
      ⟨8 * k, BitVec.ofNat (8 * k) (Nat.ofBytes bs)⟩ := rfl
  by_cases hA : (addr.toNat % k == 0) = true
  · simp only [hA, ite_true, hms (singleCheck_aligned σ h addr k hk (by simpa using hA) a),
      Outcome.ok_bind', bigEndian_run σ h, Bool.false_eq_true, ite_false, ite_self]
  · simp only [hA, Bool.false_eq_true, ite_false]
    have hk1 : 1 < k := by
      rcases Nat.lt_or_ge 1 k with h1 | h1
      · exact h1
      · exfalso; apply hA; obtain rfl : k = 1 := by omega
        simp [Nat.mod_one]
    have hb0 : σ.mem.get? addr = some (bs.getD 0 0) := by
      have := hget 0 hk0
      simp only [BitVec.add_zero] at this
      rw [this, List.getElem?_eq_getElem (by omega)]; simp [List.getD, List.getElem?_eq_getElem (show 0 < bs.length by omega)]
    have hss := setSlice_run (ε := Exn) σ ⟨8 * k, 0⟩ ⟨8, (bs.getD 0 0).toBitVec⟩ 0
      ⟨Int.le_refl _, by simp; omega⟩
    simp only [Asl.assert, show decide ((k : Int) > 1) = true by simp; omega, ite_true, pure_run,
      Outcome.ok_bind', memSingle8_run σ addr _ _ _ hb0 h ha.el hla, hss, ConstrainUnpredictable]
    have hbe := bigEndian_run σ h
    have hr : (((k : Int) - 1 - 1 + 1).toNat) = bs.length - 1 := by omega
    have hv0 : (setByte ⟨8 * k, 0⟩ 0 ⟨8, (bs.getD 0 0).toBitVec⟩).w = 8 * k := rfl
    have hfold := bytes_value (8 * k) bs (by omega) (by omega)
    have c1 : (Constraint.Constraint_FAULT == Constraint.Constraint_NONE) = false := rfl
    have c2 : (Constraint.Constraint_FAULT == Constraint.Constraint_FAULT) = true := rfl
    have c3 : (Constraint.Constraint_NONE == Constraint.Constraint_NONE) = true := rfl
    rcases h.devpage2 with hc | hc <;>
    cases hL : σ.oracle_IsFeatureImplemented Feature.FEAT_LSE2 <;> cases g <;>
    simp only [hbe, hc, hr, getThe_run, pure_run, bind_run, Outcome.ok_bind', ite_true,
      ite_false, Bool.false_eq_true, Bool.true_or, Bool.or_true, beq_self_eq_true,
      c1, hL, hmsL] <;>
    first
    | rfl
    | (rw [forIn_run σ (fun v : Bits => v.w = 8 * k)
          (fun i v => setByte v (i * 8) ⟨8, (bs.getD i.toNat 0).toBitVec⟩) _ _ _ hv0 ?_ ?_, hfold]
       · simp only [Outcome.ok_bind', hbe, Bool.false_eq_true, ite_false]
       · intro i _ v hv; exact hv
       · intro i hi v hv
         obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
         rw [List.mem_range] at hj
         have hjk : j + 1 < k := by omega
         have hb1 : σ.mem.get? (addr + BitVec.ofNat 64 (j + 1)) = some (bs.getD (j + 1) 0) := by
           rw [hget (j + 1) hjk, List.getElem?_eq_getElem (by omega)]
           simp [List.getD, List.getElem?_eq_getElem (show j + 1 < bs.length by omega)]
         have e3 : (1 + Int.ofNat j).toNat = j + 1 := by simp; omega
         have hsl := setSlice_run (ε := Exn) σ v ⟨8, (bs.getD (j + 1) 0).toBitVec⟩
           ((1 + Int.ofNat j) * 8) ⟨by omega, by rw [hv]; omega⟩
         simp only [bind_run]
         rw [addressIncrement_run σ h ⟨64, addr⟩ _ _ rfl (by exact ha.el)]
         simp only [ofInt_idx, BitVec.setWidth_eq, Outcome.ok_bind',
           memSingle8_run σ _ _ _ _ hb1 h ha.split.el (low_of_isSome hlow (by rw [hb1]; rfl)),
           pure_run, e3, hsl])

/-! ## The spec's `Mem`, written -/

/-- The state after storing `bs` at `addr`. -/
def stored (σ : St) (addr : BitVec 64) (bs : List UInt8) : St :=
  { σ with mem := σ.mem.storeBytes addr bs }

theorem stored_frame (σ : St) (addr : BitVec 64) (bs : List UInt8) :
    (stored σ addr bs).frame = σ.frame := rfl

@[simp] theorem stored_cu (σ : St) (addr : BitVec 64) (bs : List UInt8) :
    (stored σ addr bs).oracle_ConstrainUnpredictable = σ.oracle_ConstrainUnpredictable := rfl

theorem memSingleW_run (σ : St) (size : Int) (k : Nat) (hk : size = ((8 * k : Nat) : Int))
    (addr : BitVec 64) (a : AccessDescriptor) (al : Bool) (v : BitVec (8 * k))
    (hm : Asl.Mem.mapped σ.mem addr k = true) (h : Inv σ) (hel : a.el = Bits.lit 2 0)
    (hla : Low addr) (hc : (KrakenSingleCheck ⟨64, addr⟩ (k : Int) a).run σ = .ok ((), σ)) :
    («AArch64_MemSingle-1» size ⟨8 * k, v⟩ ⟨64, addr⟩ a al).run σ =
      .ok ((), stored σ addr (Nat.toBytes k v.toNat)) := by
  subst hk
  have h8 : (((8 * k : Nat) : Int) / 8).toNat = k := by omega
  simp only [«AArch64_MemSingle-1», KrakenMemCheck, krakenMemMapped, krakenMemWrite, Asl.memMapped,
    Asl.memWrite, bind_run, get_run, pure_run, Outcome.ok_bind', BitVec.setWidth_eq, tagCheck_run σ h a hel,
    addrCheck_run σ addr hla, div8_run, hc, Int.toNat_natCast, h8, hm, Bool.not_true, Bool.false_eq_true,
    ite_false, ite_true, ite_run]
  rw [memWrite_bytes]
  rfl

theorem storeBytes_take_succ (m : Asl.Mem) (addr : BitVec 64) (L : List UInt8) (j : Nat)
    (hj : j < L.length) (hL : L.length ≤ 16) :
    m.storeBytes addr (L.take (j + 1)) =
      (m.storeBytes addr (L.take j)).storeBytes (addr + BitVec.ofNat 64 j) [L.getD j 0] := by
  rw [take_succ_eq L j hj, storeBytes_append _ _ _ _ (by simp; omega)]
  simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)]

theorem slice_byte_run {σ' ε} (s : σ') (k : Nat) (v : BitVec (8 * k)) (j : Nat) (hj : j < k) :
    (Bits.slice ⟨8 * k, v⟩ ((j : Int) * 8) 8 : M σ' ε Bits).run s =
      .ok (⟨8, BitVec.ofNat 8 (v.toNat >>> (8 * j))⟩, s) := by
  simp only [Bits.slice]
  rw [ite_eq_left (by omega)]
  show Outcome.ok _ = _
  congr 3
  apply BitVec.eq_of_toNat_eq
  rw [show ((j : Int) * 8).toNat = 8 * j by omega]
  simp [BitVec.toNat_ushiftRight]

/-- The byte the spec stores for byte `j` of `v` is byte `j` of Kraken's bytes. -/
theorem toBytes_byte (k : Nat) (v : BitVec (8 * k)) (j : Nat) (hj : j < k) :
    Nat.toBytes 1 (BitVec.ofNat 8 (v.toNat >>> (8 * j))).toNat =
      [(Nat.toBytes k v.toNat).getD j 0] := by
  have hl : j < (Nat.toBytes k v.toNat).length := by rw [Nat.toBytes_length]; exact hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some,
    getElem_natToBytes]
  simp [Nat.toBytes, Nat.take]

/-- Storing bytes `1` to `m` of `L` one by one after byte 0. -/
theorem fold_store (σ : St) (addr : BitVec 64) (L : List UInt8) (hL : L.length ≤ 16) (m : Nat)
    (hm : m + 1 ≤ L.length) :
    (List.map (fun k => 1 + Int.ofNat k) (List.range m)).foldl
        (fun s i => stored s (addr + BitVec.ofInt 64 i) [L.getD i.toNat 0])
        (stored σ addr (L.take 1)) =
      stored σ addr (L.take (m + 1)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.foldl_append, ih (by omega)]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, stored]
    have e2 : (1 + Int.ofNat m).toNat = m + 1 := by simp; omega
    rw [e2, ofInt_idx, storeBytes_take_succ _ _ L (m + 1) (by omega) hL]

/-- The rest of the spec's misaligned store: bytes `1` to `k - 1`, one by one, after byte 0. -/
theorem store_loop (σ : St) (h : Inv σ) (k : Nat) (hk1 : 1 < k) (hk8 : k ≤ 16) (addr : BitVec 64)
    (v : BitVec (8 * k)) (hm : Asl.Mem.mapped σ.mem addr k = true) (al : Bool)
    (a' : AccessDescriptor) (hel : a'.el = Bits.lit 2 0) (hlow : MemLow σ.mem) :
    StateT.run (forIn (List.map (fun k => 1 + Int.ofNat k) (List.range ((k : Int) - 1 - 1 + 1).toNat))
        PUnit.unit (fun (l_i : Int) (_ : PUnit) => (do
          let x ← AddressIncrement ⟨64, addr⟩ l_i a'
          let y ← Bits.slice ⟨8 * k, v⟩ (l_i * 8) 8
          «AArch64_MemSingle-1» 8 y x a' al
          pure (ForInStep.yield PUnit.unit) : Spec.M (ForInStep PUnit))))
        (stored σ addr ((Nat.toBytes k v.toNat).take 1)) =
      Outcome.ok (⟨⟩, stored σ addr (Nat.toBytes k v.toNat)) := by
  have hlen : (Nat.toBytes k v.toNat).length = k := Nat.toBytes_length _ _
  have hr : (((k : Int) - 1 - 1 + 1).toNat) = (Nat.toBytes k v.toNat).length - 1 := by omega
  rw [hr, forIn_unit_run (fun s : St => Inv s ∧ Asl.Mem.mapped s.mem addr k = true)
    (fun i s => stored s (addr + BitVec.ofInt 64 i) [(Nat.toBytes k v.toNat).getD i.toNat 0])
    _ _ _ ?_ ?_ ?_, fold_store σ addr _ (by omega) _ (by omega), Nat.sub_add_cancel (by omega),
    List.take_length]
  · exact ⟨h.of_fixed rfl, mapped_storeBytes _ _ _ _ _ (by simp; omega) hm⟩
  · intro i _ s hs
    exact ⟨hs.1.of_fixed rfl, mapped_storeBytes _ _ _ _ _ (by simp) hs.2⟩
  · intro i hi s hs
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    rw [List.mem_range] at hj
    have hjk : j + 1 < k := by omega
    have e3 : (1 + Int.ofNat j).toNat = j + 1 := by simp; omega
    have hmj : Asl.Mem.mapped s.mem (addr + BitVec.ofNat 64 (j + 1)) 1 = true := by
      have := hs.2
      simp only [Asl.Mem.mapped, List.all_eq_true, List.mem_range] at this ⊢
      intro i hi
      have := this (j + 1) hjk
      simpa [show i = 0 by omega, BitVec.add_zero] using this
    have hsl := slice_byte_run (ε := Exn) s k v (j + 1) hjk
    rw [show (((j + 1 : Nat) : Int) * 8) = (1 + Int.ofNat j) * 8 by simp; omega] at hsl
    have hw := memSingleW_run s 8 1 rfl (addr + BitVec.ofNat 64 (j + 1)) a' al
      (BitVec.ofNat 8 (v.toNat >>> (8 * (j + 1)))) hmj hs.1 hel (low_of_mapped hlow hm (j + 1) hjk)
      (singleCheck_byte s hs.1 _ a')
    rw [toBytes_byte k v (j + 1) hjk] at hw
    simp only [bind_run]
    rw [addressIncrement_run s hs.1 ⟨64, addr⟩ _ a' rfl hel]
    simp only [Outcome.ok_bind', BitVec.setWidth_eq, hsl, ofInt_idx, hw, pure_run, e3]

theorem mem_write (σ : St) (h : Inv σ) (k : Nat) (hk : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8)
    (addr : BitVec 64) (a : AccessDescriptor) (ha : GprAcc a) (hp : a.ispair = false)
    (v : BitVec (8 * k)) (hm : Asl.Mem.mapped σ.mem addr k = true) (hlow : MemLow σ.mem) :
    («Mem-1» ((8 * k : Nat) : Int) ⟨8 * k, v⟩ ⟨64, addr⟩ a).run σ =
      .ok ((), stored σ addr (Nat.toBytes k v.toNat)) := by
  have hk0 : 0 < k := by omega
  obtain ⟨g, hg⟩ := sca_run σ h addr k
  have e1 : (AccessType.AccessType_GPR == AccessType.AccessType_ASIMD) = false := rfl
  have e2 : (AccessType.AccessType_GPR == AccessType.AccessType_SVE) = false := rfl
  have hla : Low addr := low_of_mapped0 hlow hm hk0
  have hms := fun hc al => memSingleW_run σ _ k rfl addr a al v hm h ha.el hla hc
  have hmsL : σ.oracle_IsFeatureImplemented Feature.FEAT_LSE2 = true → g = true → ∀ al, _ :=
    fun hL hg' => hms (singleCheck_run σ addr k hk0 (by omega) a
      (fun hf => absurd (hL.symm.trans hf) (by decide)) (fun _ => hg' ▸ hg))
  simp only [«Mem-1», bind_run, div8_run, Outcome.ok_bind', hp, Bool.false_and, Bool.false_eq_true,
    ite_false, isAligned_run σ addr k hk0, checkAlign_run σ h _ a ha, ha.acctype, pure_run, e1, e2,
    Bool.false_and, Bool.and_false, IsFeatureImplemented, getThe_run, ite_run, hg,
    bigEndian_run σ h]
  have hlen : (Nat.toBytes k v.toNat).length = k := Nat.toBytes_length _ _
  by_cases hA : (addr.toNat % k == 0) = true
  · simp only [hA, ite_true, hms (singleCheck_aligned σ h addr k hk (by simpa using hA) a), ite_self]
  · simp only [hA, Bool.false_eq_true, ite_false]
    have hk1 : 1 < k := by
      rcases Nat.lt_or_ge 1 k with h1 | h1
      · exact h1
      · exfalso; apply hA; obtain rfl : k = 1 := by omega
        simp [Nat.mod_one]
    have hm0 : Asl.Mem.mapped σ.mem addr 1 = true := by
      simp only [Asl.Mem.mapped, List.all_eq_true, List.mem_range] at hm ⊢
      intro i hi; exact hm i (by omega)
    have hsl0 := slice_byte_run (ε := Exn) σ k v 0 hk0
    simp only [Int.natCast_zero, Int.zero_mul, Nat.mul_zero, Nat.shiftRight_zero] at hsl0
    have hw0 := fun al => memSingleW_run σ 8 1 rfl addr a al (BitVec.ofNat 8 v.toNat) hm0 h ha.el hla
      (singleCheck_byte σ h addr a)
    have hb0 := toBytes_byte k v 0 hk0
    simp only [Nat.mul_zero, Nat.shiftRight_zero] at hb0
    have h1 : [(Nat.toBytes k v.toNat).getD 0 0] = (Nat.toBytes k v.toNat).take 1 := by
      rw [show (1 : Nat) = 0 + 1 from rfl, take_succ_eq _ 0 (by omega)]; rfl
    simp only [hb0, h1] at hw0
    have c1 : (Constraint.Constraint_FAULT == Constraint.Constraint_NONE) = false := rfl
    have c2 : (Constraint.Constraint_FAULT == Constraint.Constraint_FAULT) = true := rfl
    have c3 : (Constraint.Constraint_NONE == Constraint.Constraint_NONE) = true := rfl
    rcases h.devpage2 with hc | hc <;>
    cases hL : σ.oracle_IsFeatureImplemented Feature.FEAT_LSE2 <;> cases g <;>
    simp only [hc, getThe_run, pure_run, bind_run, Outcome.ok_bind', ite_true,
      ite_false, Bool.false_eq_true, Bool.true_or, Bool.or_true, Asl.assert, c1, c2, c3,
      ConstrainUnpredictable, hsl0, hw0, show decide ((k : Int) > 1) = true by simp; omega,
      stored_cu, hL, hmsL] <;>
    first
    | rfl
    | (rw [store_loop σ h k hk1 (by omega) addr v hm]
       · rfl
       · exact ha.el
       · exact hlow)

/-! ## Unmapped memory: the access faults -/

theorem diverges_takeException (t : Bits) (e : ExceptionRecord) (r : Bits) (o : Int) :
    Diverges (AArch64_TakeException t e r o) := by
  unfold AArch64_TakeException; exact diverges_throw _

theorem diverges_dataAbort (f : FaultRecord) : Diverges (AArch64_DataAbort f) := by
  have := diverges_takeException
  unfold AArch64_DataAbort
  diverge

theorem diverges_abort_translation (f : FaultRecord) (hs : f.statuscode = .Fault_Translation)
    (hg : f.gpcf.gpf = .GPCF_None) (hi : f.accessdesc.acctype ≠ .AccessType_IFETCH) :
    Diverges (AArch64_Abort f) := by
  refine ⟨fun s => ?_⟩
  have e1 : (f.statuscode == Fault.Fault_Debug) = false := by rw [hs]; rfl
  have e2 : (f.gpcf.gpf != GPCF.GPCF_None) = false := by rw [hg]; rfl
  have e3 : (f.statuscode == Fault.Fault_TagCheck) = false := by rw [hs]; rfl
  have e4 : (f.accessdesc.acctype == AccessType.AccessType_IFETCH) = false := by
    cases h : f.accessdesc.acctype <;> simp_all
  have e5 : (f.statuscode != Fault.Fault_None) = true := by rw [hs]; rfl
  have e6 : ((f.statuscode == Fault.Fault_SyncExternal) || (f.statuscode == Fault.Fault_SyncParity) ||
      (f.statuscode == Fault.Fault_SyncExternalOnWalk)) = false := by rw [hs]; rfl
  simp only [AArch64_Abort, IsDebugException, «IsExternalAbort-1», IsExternalAbort, Asl.assert,
    bind_run, pure_run, e4, hs, hg, ite_false, Bool.false_eq_true,
    Outcome.ok_bind', ite_run]
  simp (config := { decide := true }) only [ite_true, ite_false, Outcome.ok_bind']
  exact (diverges_dataAbort f).run s

theorem noFault_returns (a : AccessDescriptor) (addr : Bits) :
    Returns (fun f : FaultRecord => f.accessdesc = a ∧ f.gpcf.gpf = .GPCF_None) («NoFault-2» a addr) := by
  intro s
  simp only [«NoFault-2», NoFault, GPCNoFault, bind_run, pure_run, Outcome.ok_bind', Asl.arbBits,
    Asl.arbInt, Asl.arbBool, Asl.arbEnum, arbBitVec_run, arbInteger_run, Int.reduceLE, ite_true,
    Outcome.OkAll_bind, Outcome.OkAll]
  intros
  trivial

theorem diverges_memCheck (addr : Bits) (n : Int) (a : AccessDescriptor) (ha : GprAcc a) (s : St)
    (hm : Asl.Mem.mapped s.mem (addr.v.setWidth 64) n.toNat = false) :
    ((KrakenMemCheck addr n a).run s).NoOk := by
  rw [KrakenMemCheck, bind_run]
  have hmm : (krakenMemMapped addr n).run s = .ok (false, s) := by
    simp only [krakenMemMapped, Asl.memMapped, bind_run, get_run, pure_run, Outcome.ok_bind', hm]
  rw [hmm, Outcome.ok_bind']
  dsimp only
  rw [ite_eq_left (show (!false) = true from rfl)]
  refine (diverges_bind_returns _ _ (noFault_returns a addr) ?_).run s
  rintro f ⟨h1, h2⟩
  exact diverges_abort_translation { f with statuscode := .Fault_Translation, level := 3 } rfl h2 (by show f.accessdesc.acctype ≠ _; rw [h1, ha.acctype]; decide)

/-- An access that is not to mapped bytes at a `Low` address faults or is a model failure: the
replacement's address check refuses an address that is not `Low`, and its translation fault
catches an unmapped byte. -/
theorem memSingle_bad' (σ : St) (size : Int) (k : Nat) (hk : size = ((8 * k : Nat) : Int))
    (addr : BitVec 64) (a : AccessDescriptor) (ha : GprAcc a) (al : Bool)
    (hm : ¬ (Asl.Mem.mapped σ.mem addr k = true ∧ Low addr)) (h : Inv σ) :
    ((AArch64_MemSingle size ⟨64, addr⟩ a al).run σ).Bad := by
  subst hk
  simp only [AArch64_MemSingle, bind_run, div8_run, Outcome.ok_bind']
  refine singleCheck_bad σ h addr k a _ ?_
  by_cases hla : Low addr
  · simp only [tagCheck_run σ h a ha.el, addrCheck_run σ addr hla, Outcome.ok_bind']
    refine Outcome.Bad_bind_left _ _ (Outcome.Bad_of_NoOk _ (diverges_memCheck _ _ a ha σ ?_) ((nr_KrakenMemCheck _ _ _).run _))
    simpa [hla] using hm
  · simp only [tagCheck_run σ h a ha.el, Outcome.ok_bind']
    exact Outcome.Bad_bind_left _ _ (addrCheck_bad σ addr hla)

theorem memSingle_bad (σ : St) (size : Int) (k : Nat) (hk : size = ((8 * k : Nat) : Int))
    (addr : BitVec 64) (a : AccessDescriptor) (ha : GprAcc a) (al : Bool)
    (hm : Asl.Mem.mapped σ.mem addr k = false) (h : Inv σ) :
    ((AArch64_MemSingle size ⟨64, addr⟩ a al).run σ).Bad :=
  memSingle_bad' σ size k hk addr a ha al (by simp [hm]) h

theorem memSingleW_bad' (σ : St) (size : Int) (k : Nat) (hk : size = ((8 * k : Nat) : Int))
    (addr : BitVec 64) (a : AccessDescriptor) (ha : GprAcc a) (al : Bool) (v : Bits)
    (hm : ¬ (Asl.Mem.mapped σ.mem addr k = true ∧ Low addr)) (h : Inv σ) :
    ((«AArch64_MemSingle-1» size v ⟨64, addr⟩ a al).run σ).Bad := by
  subst hk
  simp only [«AArch64_MemSingle-1», bind_run, div8_run, Outcome.ok_bind']
  refine singleCheck_bad σ h addr k a _ ?_
  by_cases hla : Low addr
  · simp only [tagCheck_run σ h a ha.el, addrCheck_run σ addr hla, Outcome.ok_bind']
    refine Outcome.Bad_bind_left _ _ (Outcome.Bad_of_NoOk _ (diverges_memCheck _ _ a ha σ ?_) ((nr_KrakenMemCheck _ _ _).run _))
    simpa [hla] using hm
  · simp only [tagCheck_run σ h a ha.el, Outcome.ok_bind']
    exact Outcome.Bad_bind_left _ _ (addrCheck_bad σ addr hla)

theorem memSingleW_bad (σ : St) (size : Int) (k : Nat) (hk : size = ((8 * k : Nat) : Int))
    (addr : BitVec 64) (a : AccessDescriptor) (ha : GprAcc a) (al : Bool) (v : Bits)
    (hm : Asl.Mem.mapped σ.mem addr k = false) (h : Inv σ) :
    ((«AArch64_MemSingle-1» size v ⟨64, addr⟩ a al).run σ).Bad :=
  memSingleW_bad' σ size k hk addr a ha al v (by simp [hm]) h

theorem mapped_false_iff (m : Asl.Mem) (addr : BitVec 64) (k : Nat) :
    Asl.Mem.mapped m addr k = false ↔ ∃ i < k, m.get? (addr + BitVec.ofNat 64 i) = none := by
  simp [Asl.Mem.mapped, List.all_eq_false]

theorem mapped_one (m : Asl.Mem) (addr : BitVec 64) :
    Asl.Mem.mapped m addr 1 = (m.get? addr).isSome := by
  simp [Asl.Mem.mapped]

/-- A read that touches an unmapped byte faults: some behaviour of the spec is an exception or a
model failure (`Outcome.Bad`). That is what completeness needs where Kraken reports the unmapped
access: the spec's outcomes do not all end normally, so its hypothesis is false. Soundness does not
use it, since Kraken faults there. -/
theorem mem_read_bad (σ : St) (h : Inv σ) (k : Nat) (hk : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8)
    (addr : BitVec 64) (a : AccessDescriptor) (ha : GprAcc a) (hp : a.ispair = false)
    (hm : Asl.Mem.mapped σ.mem addr k = false) :
    ((Spec.Mem ((8 * k : Nat) : Int) ⟨64, addr⟩ a).run σ).Bad := by
  have hk0 : 0 < k := by omega
  obtain ⟨g, hg⟩ := sca_run σ h addr k
  have e1 : (AccessType.AccessType_GPR == AccessType.AccessType_ASIMD) = false := rfl
  have e2 : (AccessType.AccessType_GPR == AccessType.AccessType_SVE) = false := rfl
  have hz : (Asl.Int.slice 0 0 ((8 * k : Nat) : Int) : M Bits).run σ =
      .ok (⟨8 * k, 0⟩, σ) := by
    simp only [Asl.Int.slice]; rw [ite_eq_left (by omega)]
    show Outcome.ok _ = _; congr 3 <;> simp
  simp only [Spec.Mem, bind_run, div8_run, Outcome.ok_bind', hp, Bool.false_and, Bool.false_eq_true,
    ite_false, isAligned_run σ addr k hk0, checkAlign_run σ h _ a ha, ha.acctype, pure_run, e1, e2,
    Bool.false_and, Bool.and_false, IsFeatureImplemented, getThe_run, ite_run, hg, hz]
  have hms := fun al => memSingle_bad σ _ k rfl addr a ha al hm h
  have hsingle : ∀ al (f : Bits × St → Outcome (Exn × St) (Bits × St)),
      (((AArch64_MemSingle ((8 * k : Nat) : Int) ⟨64, addr⟩ a al).run σ).bind f).Bad :=
    fun al f => Outcome.Bad_bind_left _ _ (hms al)
  by_cases hA : (addr.toNat % k == 0) = true
  · cases hL : σ.oracle_IsFeatureImplemented Feature.FEAT_LSE2 <;> cases g <;>
      simp only [hA, ite_true, ite_false, Bool.false_eq_true] <;> exact hsingle _ _
  · simp only [hA, Bool.false_eq_true, ite_false]
    have hk1 : 1 < k := by
      rcases Nat.lt_or_ge 1 k with h1 | h1
      · exact h1
      · exfalso; apply hA; obtain rfl : k = 1 := by omega
        simp [Nat.mod_one]
    simp only [Asl.assert, show decide ((k : Int) > 1) = true by simp; omega, ite_true, pure_run,
      Outcome.ok_bind', ConstrainUnpredictable]
    -- Byte 0: unmapped, or some later byte is.
    by_cases hok0 : ∃ b0, σ.mem.get? addr = some b0 ∧ Low addr
    rotate_left
    · have hb : ∀ al, ((AArch64_MemSingle 8 ⟨64, addr⟩ a al).run σ).Bad := fun al =>
        memSingle_bad' σ 8 1 rfl addr a ha al (fun ⟨h1, h2⟩ => hok0 (by
          rw [mapped_one] at h1; obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h1
          exact ⟨b, hb, h2⟩)) h
      cases hL : σ.oracle_IsFeatureImplemented Feature.FEAT_LSE2 <;> cases g <;>
        simp only [ite_true, ite_false, Bool.false_eq_true] <;>
        first | exact hsingle _ _ | exact Outcome.Bad_bind_left _ _ (hb _)
    · obtain ⟨b0, h0, hl0⟩ := hok0
      have hss := setSlice_run (ε := Exn) σ ⟨8 * k, 0⟩ ⟨8, b0.toBitVec⟩ 0
        ⟨Int.le_refl _, by simp; omega⟩
      simp only [memSingle8_run σ addr _ _ _ h0 h ha.el hl0, Outcome.ok_bind', hss]
      have c1 : (Constraint.Constraint_FAULT == Constraint.Constraint_NONE) = false := rfl
      have c2 : (Constraint.Constraint_FAULT == Constraint.Constraint_FAULT) = true := rfl
      have c3 : (Constraint.Constraint_NONE == Constraint.Constraint_NONE) = true := rfl
      have hr : (((k : Int) - 1 - 1 + 1).toNat) = k - 1 := by omega
      obtain ⟨i, hi, hn⟩ := (mapped_false_iff _ _ _).mp hm
      have hi0 : i ≠ 0 := by
        rintro rfl
        have e0 : addr + BitVec.ofNat 64 0 = addr := by simp
        rw [e0, h0] at hn; cases hn
      have hloop : ∀ al (acc : AccessDescriptor), GprAcc acc → ∀ (v : Bits), v.w = 8 * k →
          ((forIn (List.map (fun k => 1 + Int.ofNat k) (List.range (k - 1))) v
            (fun (l_i : Int) (r : Bits) => (do
              let x ← AddressIncrement ⟨64, addr⟩ l_i acc
              let y ← AArch64_MemSingle 8 x acc al
              let z ← Bits.setSlice r (l_i * 8) 8 y
              pure (ForInStep.yield z) : Spec.M (ForInStep Bits)))).run σ).Bad := by
        intro al acc hacc v hv
        refine forIn_bad (fun (r : Bits) (s : St) => σ = s ∧ r.w = 8 * k)
          (fun i : Int => (σ.mem.get? (addr + BitVec.ofInt 64 i)).isSome = true ∧
            Low (addr + BitVec.ofInt 64 i))
          (fun i r => setByte r (i * 8) ⟨8, ((σ.mem.get? (addr + BitVec.ofInt 64 i)).getD 0).toBitVec⟩)
          (fun _ s => s) _ _ v σ ⟨rfl, hv⟩ (fun _ _ _ _ hs _ => hs) ?_ ?_ ?_
        · intro i hi r s hs hP
          obtain ⟨rfl, hw⟩ := hs
          obtain ⟨i', hi', rfl⟩ := List.mem_map.mp hi
          simp only [List.mem_range] at hi'
          obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hP.1
          simp only [bind_run]
          rw [addressIncrement_run σ h ⟨64, addr⟩ _ _ rfl hacc.el, Outcome.ok_bind']
          dsimp only
          rw [BitVec.setWidth_eq, memSingle8_run σ _ acc al b hb h hacc.el hP.2, Outcome.ok_bind',
            setSlice_run σ r _ _ ⟨by simp only [Int.ofNat_eq_natCast]; omega,
              by rw [hw]; simp only [Int.ofNat_eq_natCast]; push_cast; omega⟩, Outcome.ok_bind', hb]
          rfl
        · intro i hi r s hs hP
          obtain ⟨rfl, -⟩ := hs
          simp only [bind_run]
          rw [addressIncrement_run σ h ⟨64, addr⟩ _ _ rfl hacc.el, Outcome.ok_bind']
          refine Outcome.Bad_bind_left _ _ (memSingle_bad' σ 8 1 rfl _ acc hacc al ?_ h)
          rw [mapped_one, BitVec.setWidth_eq]; exact hP
        · refine ⟨1 + Int.ofNat (i - 1), List.mem_map.mpr ⟨i - 1, by simp; omega, rfl⟩, ?_⟩
          rw [ofInt_idx, Nat.sub_add_cancel (by omega), hn]; simp
      rcases h.devpage2 with hc | hc <;>
      cases hL : σ.oracle_IsFeatureImplemented Feature.FEAT_LSE2 <;> cases g <;>
      simp only [hc, hr, getThe_run, pure_run, bind_run, Outcome.ok_bind', ite_true,
        ite_false, Bool.false_eq_true, Bool.true_or, Bool.or_true, c1, c2, c3] <;>
      first
      | exact hsingle _ _
      | exact Outcome.Bad_bind_left _ _ (hloop _ _ ha.split _ rfl)

/-- The rest of a misaligned store, when some later byte is unmapped, faults. -/
theorem store_loop_bad (σ : St) (k : Nat) (addr : BitVec 64) (v : BitVec (8 * k)) (al : Bool)
    (a' : AccessDescriptor) (ha' : GprAcc a') (s1 : St) (h1 : Inv s1)
    (hs1 : ∀ p, (s1.mem.get? p).isSome = (σ.mem.get? p).isSome) (i0 : Nat) (hi0 : 0 < i0)
    (hi0k : i0 < k) (hn : σ.mem.get? (addr + BitVec.ofNat 64 i0) = none) :
    (StateT.run (forIn (List.map (fun k => 1 + Int.ofNat k) (List.range ((k : Int) - 1 - 1 + 1).toNat))
        PUnit.unit (fun (l_i : Int) (_ : PUnit) => (do
          let x ← AddressIncrement ⟨64, addr⟩ l_i a'
          let y ← Bits.slice ⟨8 * k, v⟩ (l_i * 8) 8
          «AArch64_MemSingle-1» 8 y x a' al
          pure (ForInStep.yield PUnit.unit) : Spec.M (ForInStep PUnit)))) s1).Bad := by
  refine forIn_bad (fun (_ : PUnit) (s : St) => Inv s ∧ ∀ p, (s.mem.get? p).isSome = (σ.mem.get? p).isSome)
    (fun i : Int => (σ.mem.get? (addr + BitVec.ofInt 64 i)).isSome = true ∧
      Low (addr + BitVec.ofInt 64 i))
    (fun _ _ => PUnit.unit)
    (fun i s => stored s (addr + BitVec.ofInt 64 i)
      (Nat.toBytes 1 (BitVec.ofNat 8 (v.toNat >>> (8 * i.toNat))).toNat))
    _ _ _ s1 ⟨h1, hs1⟩ ?_ ?_ ?_ ?_
  · intro i _ _ s hs hP
    refine ⟨hs.1.of_fixed rfl, fun p => ?_⟩
    show ((s.mem.storeBytes _ _).get? p).isSome = _
    rw [isSome_storeBytes1 _ _ _ (Nat.toBytes_length _ _) (by rw [hs.2]; exact hP.1), hs.2]
  · intro i hi _ s hs hP
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    rw [List.mem_range] at hj
    have hjk : j + 1 < k := by omega
    have e3 : (1 + Int.ofNat j).toNat = j + 1 := by simp; omega
    have hmj : Asl.Mem.mapped s.mem (addr + BitVec.ofNat 64 (j + 1)) 1 = true := by
      rw [mapped_one, hs.2, ← ofInt_idx]; exact hP.1
    have hsl := slice_byte_run (ε := Exn) s k v (j + 1) hjk
    rw [show (((j + 1 : Nat) : Int) * 8) = (1 + Int.ofNat j) * 8 by simp; omega] at hsl
    have hw := memSingleW_run s 8 1 rfl (addr + BitVec.ofNat 64 (j + 1)) a' al
      (BitVec.ofNat 8 (v.toNat >>> (8 * (j + 1)))) hmj hs.1 ha'.el (by rw [← ofInt_idx]; exact hP.2)
      (singleCheck_byte s hs.1 _ a')
    simp only [bind_run]
    rw [addressIncrement_run s hs.1 ⟨64, addr⟩ _ a' rfl ha'.el]
    simp only [Outcome.ok_bind', BitVec.setWidth_eq, hsl, ofInt_idx, hw, pure_run, e3]
  · intro i hi _ s hs hP
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    rw [List.mem_range] at hj
    have hjk : j + 1 < k := by omega
    have hsl := slice_byte_run (ε := Exn) s k v (j + 1) hjk
    rw [show (((j + 1 : Nat) : Int) * 8) = (1 + Int.ofNat j) * 8 by simp; omega] at hsl
    simp only [bind_run]
    rw [addressIncrement_run s hs.1 ⟨64, addr⟩ _ a' rfl ha'.el]
    simp only [Outcome.ok_bind', BitVec.setWidth_eq, hsl]
    refine Outcome.Bad_bind_left _ _ (memSingleW_bad' s 8 1 rfl _ a' ha' al _ ?_ hs.1)
    rw [mapped_one, hs.2]
    exact hP
  · refine ⟨1 + Int.ofNat (i0 - 1), List.mem_map.mpr ⟨i0 - 1, by simp; omega, rfl⟩, ?_⟩
    rw [ofInt_idx, Nat.sub_add_cancel hi0, hn]; simp

/-- A store that touches an unmapped byte faults, in the same sense as `mem_read_bad`. -/
theorem mem_write_bad (σ : St) (h : Inv σ) (k : Nat) (hk : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8)
    (addr : BitVec 64) (a : AccessDescriptor) (ha : GprAcc a) (hp : a.ispair = false)
    (v : BitVec (8 * k)) (hm : Asl.Mem.mapped σ.mem addr k = false) :
    ((«Mem-1» ((8 * k : Nat) : Int) ⟨8 * k, v⟩ ⟨64, addr⟩ a).run σ).Bad := by
  have hk0 : 0 < k := by omega
  obtain ⟨g, hg⟩ := sca_run σ h addr k
  have e1 : (AccessType.AccessType_GPR == AccessType.AccessType_ASIMD) = false := rfl
  have e2 : (AccessType.AccessType_GPR == AccessType.AccessType_SVE) = false := rfl
  have hms := fun al => memSingleW_bad σ _ k rfl addr a ha al ⟨8 * k, v⟩ hm h
  have hsingle : ∀ al (f : Unit × St → Outcome (Exn × St) (Unit × St)),
      (((«AArch64_MemSingle-1» ((8 * k : Nat) : Int) ⟨8 * k, v⟩ ⟨64, addr⟩ a al).run σ).bind f).Bad :=
    fun al f => Outcome.Bad_bind_left _ _ (hms al)
  simp only [«Mem-1», bind_run, div8_run, Outcome.ok_bind', hp, Bool.false_and, Bool.false_eq_true,
    ite_false, isAligned_run σ addr k hk0, checkAlign_run σ h _ a ha, ha.acctype, pure_run, e1, e2,
    Bool.false_and, Bool.and_false, IsFeatureImplemented, getThe_run, ite_run, hg,
    bigEndian_run σ h]
  by_cases hA : (addr.toNat % k == 0) = true
  · cases hL : σ.oracle_IsFeatureImplemented Feature.FEAT_LSE2 <;> cases g <;>
      simp only [hA, ite_true, ite_false, Bool.false_eq_true] <;>
      first | exact hms _ | exact hsingle _ _
  · simp only [hA, Bool.false_eq_true, ite_false]
    have hk1 : 1 < k := by
      rcases Nat.lt_or_ge 1 k with h1 | h1
      · exact h1
      · exfalso; apply hA; obtain rfl : k = 1 := by omega
        simp [Nat.mod_one]
    have hsl0 := slice_byte_run (ε := Exn) σ k v 0 hk0
    simp only [Int.natCast_zero, Int.zero_mul, Nat.mul_zero, Nat.shiftRight_zero] at hsl0
    have c1 : (Constraint.Constraint_FAULT == Constraint.Constraint_NONE) = false := rfl
    have c2 : (Constraint.Constraint_FAULT == Constraint.Constraint_FAULT) = true := rfl
    have c3 : (Constraint.Constraint_NONE == Constraint.Constraint_NONE) = true := rfl
    by_cases hok0 : ∃ b0, σ.mem.get? addr = some b0 ∧ Low addr
    rotate_left
    · have hb : ∀ al, ((«AArch64_MemSingle-1» 8 ⟨8, BitVec.ofNat 8 v.toNat⟩ ⟨64, addr⟩ a al).run σ).Bad :=
        fun al => memSingleW_bad' σ 8 1 rfl addr a ha al _ (fun ⟨h1, h2⟩ => hok0 (by
          rw [mapped_one] at h1; obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h1
          exact ⟨b, hb, h2⟩)) h
      rcases h.devpage2 with hc | hc <;>
      cases hL : σ.oracle_IsFeatureImplemented Feature.FEAT_LSE2 <;> cases g <;>
      simp only [getThe_run, pure_run, bind_run, Outcome.ok_bind', ite_true,
        ite_false, Bool.false_eq_true, Asl.assert, ConstrainUnpredictable, hsl0, show decide ((k : Int) > 1) = true by simp; omega] <;>
      first
      | exact hms _
      | exact hsingle _ _
      | exact hb _
      | exact Outcome.Bad_bind_left _ _ (hb _)
    · obtain ⟨b0, h0, hl0⟩ := hok0
      have hm0 : Asl.Mem.mapped σ.mem addr 1 = true := by rw [mapped_one, h0]; rfl
      have hw0 := fun al => memSingleW_run σ 8 1 rfl addr a al (BitVec.ofNat 8 v.toNat) hm0 h ha.el hl0
        (singleCheck_byte σ h addr a)
      obtain ⟨i, hi, hn⟩ := (mapped_false_iff _ _ _).mp hm
      have hi0 : i ≠ 0 := by
        rintro rfl
        have e0 : addr + BitVec.ofNat 64 0 = addr := by simp
        rw [e0, h0] at hn; cases hn
      have hl := fun al acc (hacc : GprAcc acc) => store_loop_bad σ k addr v al acc hacc
        (stored σ addr (Nat.toBytes 1 (BitVec.ofNat 8 v.toNat).toNat)) (h.of_fixed rfl)
        (isSome_storeBytes1 σ.mem addr _ (Nat.toBytes_length _ _) (by rw [h0]; rfl)) i
        (by omega) hi hn
      rcases h.devpage2 with hc | hc <;>
      cases hL : σ.oracle_IsFeatureImplemented Feature.FEAT_LSE2 <;> cases g <;>
      simp only [hc, getThe_run, pure_run, bind_run, Outcome.ok_bind', ite_true,
        ite_false, Bool.false_eq_true, Bool.true_or, Bool.or_true, Asl.assert, c1, c2, c3,
        ConstrainUnpredictable, hsl0, hw0, show decide ((k : Int) > 1) = true by simp; omega,
        stored_cu] <;>
      first
      | exact hms _
      | exact hsingle _ _
      | exact hl _ _ ha.split
      | exact Outcome.Bad_bind_left _ _ (hl _ _ ha.split)

/-! ## Stack alignment -/

theorem alignDown16_run (s : St) (x : BitVec 64) :
    (AlignDownSize 64 ⟨64, x⟩ 16).run s =
      .ok (⟨64, BitVec.ofInt 64 ((x.toNat : Int) - (x.toNat : Int) % 16)⟩, s) := by
  simp only [AlignDownSize, «AlignDownSize-1», Asl.assert, Asl.mod, Asl.Int.slice, Asl.Bits.UInt,
    bind_run, pure_run]
  rw [ite_eq_left (by simp), ite_eq_left (by decide)]
  simp only [pure_run, Outcome.ok_bind']
  rw [ite_eq_left (by decide)]
  simp [Int.shiftRight_zero]
  rfl

theorem alignDown16_eq (x : BitVec 64) :
    Asl.Bits.eq ⟨64, x⟩ ⟨64, BitVec.ofInt 64 ((x.toNat : Int) - (x.toNat : Int) % 16)⟩ =
      decide (x.toNat % 16 = 0) := by
  have hx := x.isLt
  have e : (BitVec.ofInt 64 ((x.toNat : Int) - (x.toNat : Int) % 16)).toNat = x.toNat - x.toNat % 16 := by
    rw [BitVec.toNat_ofInt]
    have : ((x.toNat : Int) - (x.toNat : Int) % 16) = ((x.toNat - x.toNat % 16 : Nat) : Int) := by omega
    rw [this, Int.emod_eq_of_lt (by omega) (by omega)]; omega
  simp only [Asl.Bits.eq, e, beq_self_eq_true, Bool.true_and]
  by_cases h : x.toNat % 16 = 0 <;> simp [h] <;> omega

/-- The spec's stack-alignment check, from EL0's system control register `v`: it faults exactly
when bit 4 (`SA0`) is set and SP is not 16-byte aligned. -/
theorem checkSP_run (σ : St) (h : Inv σ) (sp : BitVec 64) (hsp : σ._SP_EL0 = ⟨64, sp⟩)
    (v : Bits) (hv : SCTLR_ELx.run σ = .ok (v, σ)) (hw : 25 ≤ v.w) :
    CheckSPAlignment.run σ =
      if (v.v.getLsbD 4 && !decide (sp.toNat % 16 = 0)) = true then
        (AArch64_SPAlignmentFault.run σ).bind (fun p => .ok ((), p.2))
      else .ok ((), σ) := by
  have hel := h.el0
  have hs := SP_run σ 64 (by decide) hel (by rw [hsp])
  rw [hsp] at hs
  simp only at hs
  have hb : (Asl.Bits.slice v 4 1 : Spec.M Bits).run σ = .ok (⟨1, (v.v >>> 4).setWidth 1⟩, σ) := by
    simp only [Asl.Bits.slice]; rw [ite_eq_left (by omega)]; rfl
  have hbit : Asl.Bits.eq ⟨1, (v.v >>> 4).setWidth 1⟩ (Asl.Bits.lit 1 0) = !v.v.getLsbD 4 := by
    simp only [Asl.Bits.eq, Asl.Bits.lit]
    rw [BitVec.setWidth_one, BitVec.getLsbD_ushiftRight]
    cases v.v.getLsbD (4 + 0) <;> rfl
  simp only [CheckSPAlignment, bind_run, hs, Outcome.ok_bind', getThe_run, hel, hv, hb, hbit,
    ite_run, pure_run, Int.reduceToNat, BitVec.setWidth_eq]
  simp (config := { decide := true }) only [Asl.Bits.eq, Asl.Bits.lit, ite_true, ite_false,
    Bool.not_not]
  cases hg : v.v.getLsbD 4
  · simp
  · simp only [ite_true, alignDown16_run, Outcome.ok_bind']
    have := alignDown16_eq sp
    simp only [Asl.Bits.eq] at this
    simp only [this, Bool.true_and]

/-- The spec's stack-alignment check passes when SP is 16-byte aligned, or when the OS does not
check stack alignment (`SA0` clear). -/
theorem checkSP_aligned (σ : St) (h : Inv σ) (sp : BitVec 64) (hsp : σ._SP_EL0 = ⟨64, sp⟩)
    (ha : sp.toNat % 16 = 0 ∨ ¬ StackAlignChecked σ) : CheckSPAlignment.run σ = .ok ((), σ) := by
  obtain ⟨v, hv, hw⟩ := sctlr_run σ h
  rw [checkSP_run σ h sp hsp v hv hw]
  rcases ha with ha | hn
  · simp [ha]
  · cases hb : v.v.getLsbD 4
    · simp
    · exact absurd ⟨v, hv, hb⟩ hn

theorem diverges_spAlignmentFault : Diverges AArch64_SPAlignmentFault := by
  have := diverges_takeException
  unfold AArch64_SPAlignmentFault
  diverge

/-- Where the OS checks stack alignment, a misaligned SP makes the spec fault. -/
theorem checkSP_bad (σ : St) (h : Inv σ) (sp : BitVec 64) (hsp : σ._SP_EL0 = ⟨64, sp⟩)
    (hc : StackAlignChecked σ) (ha : sp.toNat % 16 ≠ 0) : (CheckSPAlignment.run σ).Bad := by
  obtain ⟨v, hv, hb⟩ := hc
  obtain ⟨v', hv', hw⟩ := sctlr_run σ h
  rw [hv] at hv'
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Outcome.ok.inj hv')
  rw [checkSP_run σ h sp hsp v hv hw]
  simp only [hb, ha, decide_false, Bool.not_false, Bool.and_self, ite_true]
  exact Outcome.Bad_bind_left _ _ (Outcome.Bad_of_NoOk _ (diverges_spAlignmentFault.run σ) (nr_AArch64_SPAlignmentFault.run σ))


/-! ## Witness states: memory in user space

The justification of `Instr.unpredictable` (`unpredictable_justified`) needs Kraken states from
which a load or store completes, whose memory is in user space (`MemLow`, part of `Rel`). Every
register holds `witV off post`, chosen so that the access address is `Low` whatever the offset
`off`, and SP stays 16-byte aligned. -/

/-- The witness's register value: `2^20` for a post-indexed access (the address is the base);
otherwise `2^20` minus the offset rounded down to a multiple of 16, so that the address, base plus
offset, is `2^20 + off % 16`. -/
def witV (off : Int) (post : Bool) : BitVec 64 :=
  if post then BitVec.ofNat 64 1048576 else BitVec.ofInt 64 (1048576 - 16 * (off / 16))

/-- Every register, and SP, holding `v`. -/
def witRegs (v : BitVec 64) : Reg64s :=
  let x := UInt64.ofBitVec v
  ⟨x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x⟩

theorem witRegs_get (v : BitVec 64) (b : RegOrSp .W64) : (witRegs v).getRegOrSp b = v := by
  obtain ⟨r, _⟩ := b
  cases r with
  | SP => simp [Reg64s.getRegOrSp, Reg64s.getRegOrSp64, witRegs, RegOrSp.base, BitVec.take]
  | reg x =>
    cases x <;>
      simp [Reg64s.getRegOrSp, Reg64s.getRegOrSp64, Reg64s.getXReg, witRegs, RegOrSp.base,
        BitVec.take]

theorem witV_sp (off : Int) (post : Bool) : (witV off post).toNat % 16 = 0 := by
  unfold witV
  split
  · simp
  · rw [BitVec.toNat_ofInt]
    have h1 : (1048576 - 16 * (off / 16)) % ((2 ^ 64 : Nat) : Int) % 16 = 0 := by
      rw [Int.emod_emod_of_dvd _ (by decide)]; omega
    have h2 := Int.emod_nonneg (1048576 - 16 * (off / 16)) (by decide : ((2 ^ 64 : Nat) : Int) ≠ 0)
    omega

/-- The address of a pre-indexed (or offset) access from the witness's base. -/
theorem witV_add (off : Int) :
    BitVec.ofInt 64 ((witV off false).toInt + off) = BitVec.ofInt 64 (1048576 + off % 16) := by
  unfold witV
  simp only [Bool.false_eq_true, ite_false]
  rw [BitVec.ofInt_add, BitVec.ofInt_toInt, ← BitVec.ofInt_add]
  congr 1
  omega

theorem witAddr_low (off : Int) (i : Nat) (hi : i < 16) :
    (BitVec.ofInt 64 (1048576 + off % 16) + BitVec.ofNat 64 i).toNat + 16 ≤ 2 ^ 55 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  have h1 := Int.emod_nonneg off (by decide : (16 : Int) ≠ 0)
  have h2 := Int.emod_lt_of_pos off (by decide : (0 : Int) < 16)
  omega

/-- `n ≤ 16` zero bytes at `a`, in an otherwise empty memory, are in user space if `a` is low
enough. -/
theorem memLow_fresh (a : BitVec 64) (n : Nat) (hn : n ≤ 16) (ha : a.toNat + 16 ≤ 2 ^ 55) :
    MemLow (_root_.Mem.storeBytes (∅ : Asl.Mem) a (List.replicate n 0)) := by
  intro p hp
  rcases mem_storeBytes hp with hp | ⟨i, hi, rfl⟩
  · simp at hp
  · simp only [List.length_replicate] at hi
    simp only [Low, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

/-- The first `n` of `m ≥ n` bytes stored at `a` in an otherwise empty memory are mapped. -/
theorem mapped_fresh (a : BitVec 64) (n m : Nat) (hn : n ≤ m) (hm : m ≤ 16) :
    Asl.Mem.mapped (_root_.Mem.storeBytes (∅ : Asl.Mem) a (List.replicate m 0)) a n = true := by
  simp only [Asl.Mem.mapped, List.all_eq_true, List.mem_range]
  intro i hi
  rw [get?_storeBytes _ _ _ _ (by simp; omega)]
  have him : i < m := by omega
  have : (a + BitVec.ofNat 64 i - a).toNat = i := by
    rw [show a + BitVec.ofNat 64 i - a = BitVec.ofNat 64 i by bv_omega, BitVec.toNat_ofNat]; omega
  simp [this, him]

end KrakenASL.Proofs
