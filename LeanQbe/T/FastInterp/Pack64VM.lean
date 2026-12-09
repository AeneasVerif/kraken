/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Pack64VMStep
public import LeanQbe.T.FastInterp.Pack64VMStepSound
public import LeanQbe.T.FastInterp.Pack64LimbLemmas
public import LeanQbe.T.FastInterp.Pack64NatDivLemmas
public import LeanQbe.T.FastInterp.Pack64StdKernelLemmas
public import LeanQbe.T.FastInterp.Pack64Float64Lemmas
public import LeanQbe.T.FastInterp.VM
public import LeanQbe.T.FastInterp.CallBankLiveLemmas
import LeanQbe.T.FastInterp.AVMFrameLemmas

/-!
# Fuel-Free Packed 8-Byte Bytecode VM Loop (`Pack64VM`)

Re-exports `Pack64VMStep`, `Pack64VMStepSound`, `Pack64LimbLemmas`, and `Pack64NatDivLemmas`,
and defines the fuel-free CPS kernel fast-path handlers and `runPackedLoop` / `runPackedSafe`
entry points over pre-scaled `pcByte = pc * 8` and single-bundle 6-arg `CallBank`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp
/-! ## Zero-Alloc 6-Arg CPS Kernel Fast-Path Handlers (`128`, `129`, `130`) -/

private theorem pack_exitPc_u32_eq (entry : UInt32) (ex : Nat) :
    ((entry + (USize.ofNat ex).toUInt32).toUSize <<< 3) =
      ((UInt32.ofNat (entry.toNat + ex)).toUSize <<< 3) := by
  congr 1; congr 1
  apply UInt32.toNat.inj
  have hdvd : 2 ^ 32 ∣ USize.size := by
    rw [USize.size_eq_two_pow]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  have hmod : (USize.ofNat ex).toUInt32.toNat = ex % 2 ^ 32 := by
    rw [USize.toNat_toUInt32, USize.toNat_ofNat', ← USize.size_eq_two_pow]
    exact Nat.mod_mod_of_dvd ex hdvd
  rw [UInt32.toNat_add, hmod, UInt32.toNat_ofNat']
  change (entry.toNat + ex % 2 ^ 32) % 2 ^ 32 = (entry.toNat + ex) % 2 ^ 32
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem pack_cold_stdKernel_spec {P : Prog} {pp : PackedProg}
    (hchk : checkPacked P pp = true) {env : PackEnv}
    (henv : env = ⟨pp.fns, pp.consts, pp.cold, pp.limbs, pp.stdKernels⟩)
    {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (_hpB : PackHaltsByte P pcByte hi mem bank)
    {hf : pcByte.toNat + 8 ≤ w.size} (hOp : pb0 w hf = stdKernelOpcode)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size) (hbank : CallBankOk bank)
    (hz : w.size < packWordsLimit) (hidx : (pimm w pcByte hf hz).toNat < env.cold.size)
    (hsafe : VM.InstrSafe ⟨#[], env.fns, #[]⟩ ⟨pcByte >>> 3, hi, mem, bank.toStack, bank.retCount⟩
      (env.cold[(pimm w pcByte hf hz).toNat]'hidx)) :
    PackStepSpec P pcByte hi mem bank
      (stepPackColdInv env (pcByte >>> 3) hi mem bank hmem hhi hbank
        (pimm w pcByte hf hz) hidx hsafe) := by
  have hm := (checkPacked_sound hchk).1
  have hfns : env.fns = P.fns := henv ▸ checkMeta_fns_eq hm
  refine PackStepSpec.of_packedStepRel fun pc hpcEq hc => ?_
  have hpcSame : pc = pcByte >>> 3 := by rw [hpcEq, pack_pcByte_shr3 hm hc.hpc]
  subst hpcSame
  have hdec : decodeWord w env.consts env.cold pcByte hf hz =
      some (P.code.uget (pcByte >>> 3) hc.hpc) := by
    subst henv; exact decodeBase_of_op_byte hchk hw hc.hpc hpcEq hf hOp rfl
  have hcoldEq := stepPackColdInv_eq hfns (pcByte >>> 3) hi mem bank hmem hhi hbank
    (pimm w pcByte hf hz) hidx hsafe (cast_hins (decodeWord_stdKernel_ins hOp hdec).symm hc.hins)
  exact ⟨stepBank P ⟨pcByte >>> 3, hi, mem, bank⟩ hc,
    hcoldEq.trans (stepPackCold_eq_bankOutToByte hfns hc (decodeWord_stdKernel_bound hOp hdec)
      (decodeWord_stdKernel_ins hOp hdec) _),
    PackedStepRel.one hc _ rfl⟩

private theorem pack_k_inr {P : Prog} {env : PackEnv} {w : ByteArray}
    {pcByte pcByte' : USize} {hi mem hi' mem' : ByteArray} {bank bank' : CallBank}
    {inv : PackLoopInv env w pcByte hi mem bank}
    {k : (env' : PackEnv) → (w' : ByteArray) → (pcByte' : USize) →
      (hi' mem' : ByteArray) → (bank' : CallBank) →
      (inv' : PackLoopInv env' w' pcByte' hi' mem' bank') →
      PackLoopLt ⟨env', w', pcByte', hi', mem', bank', inv'⟩
        ⟨env, w, pcByte, hi, mem, bank, inv⟩ →
      List UInt64 × ByteArray}
    (inv' : PackLoopInv env w pcByte' hi' mem' bank')
    (hlt : PackLoopLt ⟨env, w, pcByte', hi', mem', bank', inv'⟩
      ⟨env, w, pcByte, hi, mem, bank, inv⟩)
    (hspec : PackStepSpec P pcByte hi mem bank (.next pcByte' hi' mem' bank')) :
    (∃ rs mem'', PackStepSpec P pcByte hi mem bank (.done rs mem'') ∧
      k env w pcByte' hi' mem' bank' inv' hlt = (rs, mem'')) ∨
    (∃ pcByte'' hi'' mem'' bank'' inv'' hlt'',
      PackStepSpec P pcByte hi mem bank (.next pcByte'' hi'' mem'' bank'') ∧
      k env w pcByte' hi' mem' bank' inv' hlt =
        k env w pcByte'' hi'' mem'' bank'' inv'' hlt'') :=
  Or.inr ⟨pcByte', hi', mem', bank', inv', hlt, hspec, rfl⟩

/-- Zero-alloc 6-arg CPS tail-call handler for `LimbKernel` (`opcode 128`). -/
@[expose, specialize, noinline] public def stepPackLimbK
    (env : PackEnv) (w : ByteArray) (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (inv : PackLoopInv env w pcByte hi mem bank)
    (hOpEx : ∃ hf : pcByte.toNat + 8 ≤ w.size, pb0 w hf = limbOpcode)
    (k : (env' : PackEnv) → (w' : ByteArray) → (pcByte' : USize) →
      (hi' mem' : ByteArray) → (bank' : CallBank) →
      (inv' : PackLoopInv env' w' pcByte' hi' mem' bank') →
      PackLoopLt ⟨env', w', pcByte', hi', mem', bank', inv'⟩
        ⟨env, w, pcByte, hi, mem, bank, inv⟩ →
      List UInt64 × ByteArray) : List UInt64 × ByteArray :=
  have hp := packLoopInv_props inv
  have hmem : mem.size < USize.size := hp.1
  have hhi : hi.size < USize.size := hp.2.1
  have hbank : CallBankOk bank := hp.2.2.1
  have hz : w.size < packWordsLimit := hp.2.2.2.1
  have hf : pcByte.toNat + 8 ≤ w.size := hOpEx.1
  have hOp : pb0 w hf = limbOpcode := hOpEx.2
  let dispatchCold (hi' mem' : ByteArray) (hhiEq : hi' = hi) (hmemEq : mem' = mem)
      (hEqOut : ∀ P pp hchk henv hw hpB,
        have hidx : (pimm w pcByte hf hz).toNat < env.cold.size :=
          let ⟨_, hdec, _⟩ := packLoopInv_decBase inv hOp rfl; decodeWord_limb_bound hOp hdec
        have hsafe : VM.InstrSafe ⟨#[], env.fns, #[]⟩
            ⟨pcByte >>> 3, hi', mem', bank.toStack, bank.retCount⟩
            (env.cold[(pimm w pcByte hf hz).toNat]'hidx) := by
          subst hhiEq; subst hmemEq
          obtain ⟨_, hdec, hins⟩ := packLoopInv_decBase inv hOp rfl
          exact cast_hins (decodeWord_limb_ins hOp hdec).symm hins
        stepPackColdInv env (pcByte >>> 3) hi' mem' bank (hmemEq ▸ hmem) (hhiEq ▸ hhi) hbank
          (pimm w pcByte hf hz) hidx hsafe =
        stepPackLimb P pp hchk env henv w hw pcByte hi mem bank hpB hf hOp) :
      List UInt64 × ByteArray :=
    have hidx : (pimm w pcByte hf hz).toNat < env.cold.size :=
      let ⟨_, hdec, _⟩ := packLoopInv_decBase inv hOp rfl; decodeWord_limb_bound hOp hdec
    have hsafe : VM.InstrSafe ⟨#[], env.fns, #[]⟩
        ⟨pcByte >>> 3, hi', mem', bank.toStack, bank.retCount⟩
        (env.cold[(pimm w pcByte hf hz).toNat]'hidx) := by
      subst hhiEq; subst hmemEq
      obtain ⟨_, hdec, hins⟩ := packLoopInv_decBase inv hOp rfl
      exact cast_hins (decodeWord_limb_ins hOp hdec).symm hins
    match hres : stepPackColdInv env (pcByte >>> 3) hi' mem' bank (hmemEq ▸ hmem) (hhiEq ▸ hhi)
        hbank (pimm w pcByte hf hz) hidx hsafe with
    | .done rs mem'' => (rs, mem'')
    | .next pcByte' hi'' mem'' bank' =>
      have hn' := packLoopInv_step_next inv (stepPackColdInv_dirtyOk hres)
        fun P pp hchk henv hw hpB _ => by
        have hso := stepPackLimb_sound P pp hchk env henv w hw pcByte hi mem bank hpB hf hOp
        rw [← hEqOut P pp hchk henv hw hpB, hres] at hso; exact hso
      k env w pcByte' hi'' mem'' bank' hn'.1 hn'.2
  if hdir : bank.dirtyOk = true && System.Platform.numBits == 64 then
    let lIdxU := (pb1 w pcByte hf hz).toUSize
    let fIdxU := (pfn23 w pcByte hf hz).toUSize
    have hl : lIdxU.toNat < env.limbs.size := by
      obtain ⟨P, pp, hchk, henv, hw, hpB, _⟩ := inv
      have hm := (checkPacked_sound hchk).1
      have hpcB := packHaltsByte_pcByte hm hpB
      have hs := packHaltsByte_bankSafe hm hpB
      have hf' : ((pcByte >>> 3) * 8).toNat + 8 ≤ pp.words.size := by rw [← hw, ← hpcB]; exact hf
      have hOp' : @pb0 pp.words ((pcByte >>> 3) * 8) hf' = limbOpcode := by
        subst hw; exact (pb0_off_eq hpcB.symm hf' hf).trans hOp
      have hlim := checkPacked_limb_sound hchk hs.hpc hOp'
      have h1 : (pb1 w pcByte hf hz).toNat < env.limbs.size := by
        subst henv; subst hw; rw [pb1_off_eq hpcB hf hf' hz]; exact hlim.2.2.2.1
      simpa [lIdxU, UInt8.toNat_toUSize] using h1
    have hfn : fIdxU.toNat < env.fns.size := by
      obtain ⟨P, pp, hchk, henv, hw, hpB, _⟩ := inv
      have hm := (checkPacked_sound hchk).1
      have hpcB := packHaltsByte_pcByte hm hpB
      have hs := packHaltsByte_bankSafe hm hpB
      have hfns : env.fns = P.fns := henv ▸ checkMeta_fns_eq hm
      have hf' : ((pcByte >>> 3) * 8).toNat + 8 ≤ pp.words.size := by rw [← hw, ← hpcB]; exact hf
      have hOp' : @pb0 pp.words ((pcByte >>> 3) * 8) hf' = limbOpcode := by
        subst hw; exact (pb0_off_eq hpcB.symm hf' hf).trans hOp
      have hlim := checkPacked_limb_sound hchk hs.hpc hOp'
      have h2 : (pfn23 w pcByte hf hz).toNat < P.fns.size := by
        subst hw; rw [pfn23_off_eq hpcB hf hf' hz]; exact hlim.2.2.2.2.1
      rw [hfns]; simpa [fIdxU, UInt16.toNat_toUSize] using h2
    let desc := env.limbs.uget lIdxU hl
    let fn := env.fns.uget fIdxU hfn
    match hrun : execLimbKernelHiLin desc hi mem hhi with
    | .ok _ hi' mem' =>
      let pcByte' := (fn.entry + (USize.ofNat desc.exitOff).toUInt32).toUSize <<< 3
      have hn' := packLoopInv_step_next inv rfl fun P pp hchk henv hw hpB _ => by
        have hso := stepPackLimb_sound P pp hchk env henv w hw pcByte hi mem bank hpB hf hOp
        rw [← stepPackLimbInv_eq hchk env henv w hw pcByte hi mem bank hpB inv hf hOp] at hso
        unfold stepPackLimbInv at hso
        simp only [hdir, ↓reduceDIte] at hso
        split at hso
        · next _ hi'' mem'' hrun' =>
          cases hrun.symm.trans hrun'
          simpa [pcByte', fn, desc, lIdxU, fIdxU, pack_exitPc_u32_eq] using hso
        · next hi'' mem'' hrun' => cases hrun.symm.trans hrun'
      k env w pcByte' hi' mem' bank hn'.1 hn'.2
    | .fallback hi' mem' =>
      have hEq := execLimbKernelHiLin_fallback_eq hrun
      dispatchCold hi' mem' hEq.1 hEq.2 fun P pp hchk henv hw hpB => by
        rw [← stepPackLimbInv_eq hchk env henv w hw pcByte hi mem bank hpB inv hf hOp]
        unfold stepPackLimbInv
        simp only [hdir, ↓reduceDIte]
        split
        · next _ hi'' mem'' hrun' => cases hrun.symm.trans hrun'
        · next hi'' mem'' hrun' => cases hrun.symm.trans hrun'; rfl
  else
    dispatchCold hi mem rfl rfl fun P pp hchk henv hw hpB => by
      rw [← stepPackLimbInv_eq hchk env henv w hw pcByte hi mem bank hpB inv hf hOp]
      unfold stepPackLimbInv; simp only [hdir]; rfl

/-- Semantic specification of `stepPackLimbK`. -/
public theorem stepPackLimbK_spec
    {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    (env : PackEnv) (henv : env = ⟨pp.fns, pp.consts, pp.cold, pp.limbs, pp.stdKernels⟩)
    (w : ByteArray) (hw : w = pp.words)
    (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (inv : PackLoopInv env w pcByte hi mem bank)
    (hOpEx : ∃ hf : pcByte.toNat + 8 ≤ w.size, pb0 w hf = limbOpcode)
    (k : (env' : PackEnv) → (w' : ByteArray) → (pcByte' : USize) →
      (hi' mem' : ByteArray) → (bank' : CallBank) →
      (inv' : PackLoopInv env' w' pcByte' hi' mem' bank') →
      PackLoopLt ⟨env', w', pcByte', hi', mem', bank', inv'⟩
        ⟨env, w, pcByte, hi, mem, bank, inv⟩ →
      List UInt64 × ByteArray) :
    (∃ (rs : List UInt64) (mem' : ByteArray),
      PackStepSpec P pcByte hi mem bank (.done rs mem') ∧
      stepPackLimbK env w pcByte hi mem bank inv hOpEx k = (rs, mem')) ∨
    (∃ (pcByte' : USize) (hi' mem' : ByteArray) (bank' : CallBank)
      (inv' : PackLoopInv env w pcByte' hi' mem' bank')
      (hlt : PackLoopLt ⟨env, w, pcByte', hi', mem', bank', inv'⟩
        ⟨env, w, pcByte, hi, mem, bank, inv⟩),
      PackStepSpec P pcByte hi mem bank (.next pcByte' hi' mem' bank') ∧
      stepPackLimbK env w pcByte hi mem bank inv hOpEx k =
        k env w pcByte' hi' mem' bank' inv' hlt) := by
  have hso := stepPackLimb_sound P pp hchk env henv w hw pcByte hi mem bank hpB hOpEx.1 hOpEx.2
  rw [← stepPackLimbInv_eq hchk env henv w hw pcByte hi mem bank hpB inv hOpEx.1 hOpEx.2] at hso
  unfold stepPackLimbK; dsimp only
  split
  · next hdir =>
    unfold stepPackLimbInv at hso; simp only [hdir, ↓reduceDIte] at hso
    split
    · next _ hi' mem' hrun =>
      split at hso
      · next _ hi'' mem'' hrun' =>
        cases hrun.symm.trans hrun'
        exact pack_k_inr _ _ (by simpa [pack_exitPc_u32_eq] using hso)
      · next _ _ hrun' => cases hrun.symm.trans hrun'
    · next hi' mem' hrun =>
      split at hso
      · next _ _ _ hrun' => cases hrun.symm.trans hrun'
      · next hi'' mem'' hrun' =>
        cases hrun.symm.trans hrun'
        split
        · next rs mem'' hres => rw [hres] at hso; exact Or.inl ⟨rs, mem'', hso, rfl⟩
        · next pc' hi'' mem'' bank' hres =>
          rw [hres] at hso; exact pack_k_inr _ _ hso
  · next hdir =>
    unfold stepPackLimbInv at hso; simp only [hdir] at hso
    split
    · next rs mem'' hres => rw [hres] at hso; exact Or.inl ⟨rs, mem'', hso, rfl⟩
    · next pc' hi'' mem'' bank' hres =>
      rw [hres] at hso; exact pack_k_inr _ _ hso

public theorem natDivModBankStep_dirtyOk {hi mem : ByteArray} {bank : CallBank}
    {hhi : hi.size < USize.size} {hmem : mem.size < USize.size} {hbank : CallBankOk bank}
    {hstk : match bank.toStack with
      | [] => True
      | s :: _ => s.hi.size < USize.size ∧ Frame.SliceOk s.hi s.retBase bank.retCount}
    {pc' : USize} {hi' mem' : ByteArray} {bank' : CallBank}
    (hrun : natDivModBankStep hi mem bank hhi hmem hbank hstk = some (.next pc' hi' mem' bank')) :
    bank'.dirtyOk = bank.dirtyOk := by
  unfold natDivModBankStep at hrun
  split at hrun
  · split at hrun
    · dsimp only at hrun
      split at hrun
      · cases hrun
      · exact execRet_dirtyOk (Option.some.inj hrun)
    · cases hrun
  · cases hrun

/-- Zero-alloc 6-arg CPS tail-call handler for `NatDivKernel` (`opcode 129`). -/
@[expose, specialize, noinline] public def stepPackNatDivK
    (env : PackEnv) (w : ByteArray) (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (inv : PackLoopInv env w pcByte hi mem bank)
    (hOpEx : ∃ hf : pcByte.toNat + 8 ≤ w.size, pb0 w hf = natDivOpcode)
    (k : (env' : PackEnv) → (w' : ByteArray) → (pcByte' : USize) →
      (hi' mem' : ByteArray) → (bank' : CallBank) →
      (inv' : PackLoopInv env' w' pcByte' hi' mem' bank') →
      PackLoopLt ⟨env', w', pcByte', hi', mem', bank', inv'⟩
        ⟨env, w, pcByte, hi, mem, bank, inv⟩ →
      List UInt64 × ByteArray) : List UInt64 × ByteArray :=
  have hp := packLoopInv_props inv
  have hmem : mem.size < USize.size := hp.1
  have hhi : hi.size < USize.size := hp.2.1
  have hbank : CallBankOk bank := hp.2.2.1
  have hz : w.size < packWordsLimit := hp.2.2.2.1
  have hf : pcByte.toNat + 8 ≤ w.size := hOpEx.1
  have hOp : pb0 w hf = natDivOpcode := hOpEx.2
  let dispatchCold
      (hEqOut : ∀ P pp hchk henv hw hpB,
        have hidx : (pimm w pcByte hf hz).toNat < env.cold.size :=
          let ⟨_, hdec, _⟩ := packLoopInv_decBase inv hOp rfl; decodeWord_natDiv_bound hOp hdec
        have hsafe :=
          let ⟨_, hdec, hins⟩ := packLoopInv_decBase inv hOp rfl
          cast_hins (decodeWord_natDiv_ins hOp hdec).symm hins
        stepPackColdInv env (pcByte >>> 3) hi mem bank hmem hhi hbank
          (pimm w pcByte hf hz) hidx hsafe =
        stepPackNatDiv P pp hchk env henv w hw pcByte hi mem bank hpB hf hOp) :
      List UInt64 × ByteArray :=
    have hidx : (pimm w pcByte hf hz).toNat < env.cold.size :=
      let ⟨_, hdec, _⟩ := packLoopInv_decBase inv hOp rfl; decodeWord_natDiv_bound hOp hdec
    have hsafe :=
      let ⟨_, hdec, hins⟩ := packLoopInv_decBase inv hOp rfl
      cast_hins (decodeWord_natDiv_ins hOp hdec).symm hins
    match hres : stepPackColdInv env (pcByte >>> 3) hi mem bank hmem hhi hbank
        (pimm w pcByte hf hz) hidx hsafe with
    | .done rs mem' => (rs, mem')
    | .next pcByte' hi' mem' bank' =>
      have hn' := packLoopInv_step_next inv (stepPackColdInv_dirtyOk hres)
        fun P pp hchk henv hw hpB _ => by
        have hso := stepPackNatDiv_sound P pp hchk env henv w hw pcByte hi mem bank hpB hf hOp
        rw [← hEqOut P pp hchk henv hw hpB, hres] at hso; exact hso
      k env w pcByte' hi' mem' bank' hn'.1 hn'.2
  if hrc : bank.retCount = 0 then
    match hrun : natDivModBankStep hi mem bank hhi hmem hbank (callBankOk_head_ret0 hbank hrc) with
    | some (.done rs mem') => (rs, mem')
    | some (.next pc' hi' mem' bank') =>
      have hn' := packLoopInv_step_next inv (natDivModBankStep_dirtyOk hrun)
        fun P pp hchk henv hw hpB _ => by
        have hso := stepPackNatDiv_sound P pp hchk env henv w hw pcByte hi mem bank hpB hf hOp
        rw [← stepPackNatDivInv_eq hchk env henv w hw pcByte hi mem bank hpB inv hf hOp] at hso
        unfold stepPackNatDivInv at hso; simp only [hrc, ↓reduceDIte, hrun] at hso; exact hso
      k env w (pc' <<< 3) hi' mem' bank' hn'.1 hn'.2
    | none =>
      dispatchCold fun P pp hchk henv hw hpB => by
        rw [← stepPackNatDivInv_eq hchk env henv w hw pcByte hi mem bank hpB inv hf hOp]
        unfold stepPackNatDivInv; simp only [hrc, ↓reduceDIte, hrun]
  else
    dispatchCold fun P pp hchk henv hw hpB => by
      rw [← stepPackNatDivInv_eq hchk env henv w hw pcByte hi mem bank hpB inv hf hOp]
      unfold stepPackNatDivInv; simp only [hrc, ↓reduceDIte]

/-- Semantic specification of `stepPackNatDivK`. -/
public theorem stepPackNatDivK_spec
    {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    (env : PackEnv) (henv : env = ⟨pp.fns, pp.consts, pp.cold, pp.limbs, pp.stdKernels⟩)
    (w : ByteArray) (hw : w = pp.words)
    (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (inv : PackLoopInv env w pcByte hi mem bank)
    (hOpEx : ∃ hf : pcByte.toNat + 8 ≤ w.size, pb0 w hf = natDivOpcode)
    (k : (env' : PackEnv) → (w' : ByteArray) → (pcByte' : USize) →
      (hi' mem' : ByteArray) → (bank' : CallBank) →
      (inv' : PackLoopInv env' w' pcByte' hi' mem' bank') →
      PackLoopLt ⟨env', w', pcByte', hi', mem', bank', inv'⟩
        ⟨env, w, pcByte, hi, mem, bank, inv⟩ →
      List UInt64 × ByteArray) :
    (∃ (rs : List UInt64) (mem' : ByteArray),
      PackStepSpec P pcByte hi mem bank (.done rs mem') ∧
      stepPackNatDivK env w pcByte hi mem bank inv hOpEx k = (rs, mem')) ∨
    (∃ (pcByte' : USize) (hi' mem' : ByteArray) (bank' : CallBank)
      (inv' : PackLoopInv env w pcByte' hi' mem' bank')
      (hlt : PackLoopLt ⟨env, w, pcByte', hi', mem', bank', inv'⟩
        ⟨env, w, pcByte, hi, mem, bank, inv⟩),
      PackStepSpec P pcByte hi mem bank (.next pcByte' hi' mem' bank') ∧
      stepPackNatDivK env w pcByte hi mem bank inv hOpEx k =
        k env w pcByte' hi' mem' bank' inv' hlt) := by
  have hso := stepPackNatDiv_sound P pp hchk env henv w hw pcByte hi mem bank hpB hOpEx.1 hOpEx.2
  rw [← stepPackNatDivInv_eq hchk env henv w hw pcByte hi mem bank hpB inv hOpEx.1 hOpEx.2] at hso
  unfold stepPackNatDivK; dsimp only
  split
  · next hrc =>
    unfold stepPackNatDivInv at hso; simp only [hrc, ↓reduceDIte] at hso
    split
    · next rs mem' hrun =>
      rw [hrun] at hso; dsimp only [bankOutToByte] at hso
      exact Or.inl ⟨rs, mem', hso, rfl⟩
    · next pc' hi' mem' bank' hrun =>
      rw [hrun] at hso; dsimp only [bankOutToByte] at hso
      exact pack_k_inr _ _ hso
    · next hrun =>
      rw [hrun] at hso
      split
      · next rs mem' hres => rw [hres] at hso; exact Or.inl ⟨rs, mem', hso, rfl⟩
      · next pc' hi' mem' bank' hres =>
        rw [hres] at hso; exact pack_k_inr _ _ hso
  · next hrc =>
    unfold stepPackNatDivInv at hso; simp only [hrc, ↓reduceDIte] at hso
    split
    · next rs mem' hres => rw [hres] at hso; exact Or.inl ⟨rs, mem', hso, rfl⟩
    · next pc' hi' mem' bank' hres =>
      rw [hres] at hso; exact pack_k_inr _ _ hso

/-- Zero-allocation 6-arg CPS cold-fallback handler for `opcode 130` (`StdKernel`).
Strictly `6` runtime C args (`env, w, pcByte, hi, mem, bank`), enabling sibling `jmp` tail calls
from `stepPackLimbStdK` to `stepPackStdColdK` and back to `runPackedLoop` (`O(1)` stack depth). -/
@[expose, specialize, noinline] public def stepPackStdColdK (env : PackEnv) (w : ByteArray)
    (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (inv : PackLoopInv env w pcByte hi mem bank)
    (hOpEx : ∃ hf : pcByte.toNat + 8 ≤ w.size, pb0 w hf = stdKernelOpcode)
    (k : (env' : PackEnv) → (w' : ByteArray) → (pcByte' : USize) →
      (hi' mem' : ByteArray) → (bank' : CallBank) →
      (inv' : PackLoopInv env' w' pcByte' hi' mem' bank') →
      PackLoopLt ⟨env', w', pcByte', hi', mem', bank', inv'⟩
        ⟨env, w, pcByte, hi, mem, bank, inv⟩ →
      List UInt64 × ByteArray) : List UInt64 × ByteArray :=
  have hp := packLoopInv_props inv
  have hmem : mem.size < USize.size := hp.1
  have hhi : hi.size < USize.size := hp.2.1
  have hbank : CallBankOk bank := hp.2.2.1
  have hz : w.size < packWordsLimit := hp.2.2.2.1
  have hf : pcByte.toNat + 8 ≤ w.size := hOpEx.1
  have hOp : pb0 w hf = stdKernelOpcode := hOpEx.2
  have hidx : (pimm w pcByte hf hz).toNat < env.cold.size :=
    let ⟨_, hdec, _⟩ := packLoopInv_decBase inv hOp rfl; decodeWord_stdKernel_bound hOp hdec
  have hsafe : VM.InstrSafe ⟨#[], env.fns, #[]⟩
      ⟨pcByte >>> 3, hi, mem, bank.toStack, bank.retCount⟩
      (env.cold[(pimm w pcByte hf hz).toNat]'hidx) := by
    obtain ⟨_, hdec, hins⟩ := packLoopInv_decBase inv hOp rfl
    exact cast_hins (decodeWord_stdKernel_ins hOp hdec).symm hins
  match hres : stepPackColdInv env (pcByte >>> 3) hi mem bank hmem hhi hbank
      (pimm w pcByte hf hz) hidx hsafe with
  | .done rs mem'' => (rs, mem'')
  | .next pcByte' hi'' mem'' bank' =>
    have hn' := packLoopInv_step_next inv (stepPackColdInv_dirtyOk hres)
      fun P pp hchk henv hw hpB _ => by
      have hcs := pack_cold_stdKernel_spec hchk henv hw hpB hOp hmem hhi hbank hz hidx hsafe
      rw [hres] at hcs; exact hcs
    k env w pcByte' hi'' mem'' bank' hn'.1 hn'.2

@[expose, always_inline] public def stepPackStdColdKEq (env : PackEnv) (w : ByteArray)
    (pcByte : USize) {hi mem : ByteArray} (hi' mem' : ByteArray) (bank : CallBank)
    (hhiEq : hi' = hi) (hmemEq : mem' = mem)
    (inv : PackLoopInv env w pcByte hi mem bank)
    (hOpEx : ∃ hf : pcByte.toNat + 8 ≤ w.size, pb0 w hf = stdKernelOpcode)
    (k : (env' : PackEnv) → (w' : ByteArray) → (pcByte' : USize) →
      (hi' mem' : ByteArray) → (bank' : CallBank) →
      (inv' : PackLoopInv env' w' pcByte' hi' mem' bank') →
      PackLoopLt ⟨env', w', pcByte', hi', mem', bank', inv'⟩
        ⟨env, w, pcByte, hi, mem, bank, inv⟩ →
      List UInt64 × ByteArray) : List UInt64 × ByteArray := by
  subst hhiEq; subst hmemEq
  exact stepPackStdColdK env w pcByte hi' mem' bank inv hOpEx k

@[expose, always_inline] public def stepPackStdOkK (env : PackEnv) (w : ByteArray)
    (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (inv : PackLoopInv env w pcByte hi mem bank)
    (hOpEx : ∃ hf : pcByte.toNat + 8 ≤ w.size, pb0 w hf = stdKernelOpcode)
    (hdir : bank.dirtyOk = true)
    (kIdxU : USize) (hk : kIdxU.toNat < env.stdKernels.size)
    (hkEq : kIdxU = (pfn23 w pcByte hOpEx.1 (packLoopInv_props inv).2.2.2.1).toUSize)
    (hfn : (env.stdKernels.uget kIdxU hk).fnIdx.toUSize.toNat < env.fns.size)
    (fnEntry : UInt32)
    (hfnEntry : fnEntry = (env.fns.uget (env.stdKernels.uget kIdxU hk).fnIdx.toUSize hfn).entry)
    (exitOffU : USize) (hi' mem' : ByteArray)
    (hOk : ∃ ex, exitOffU = USize.ofNat ex ∧
      execStdKernelHi (env.stdKernels.uget kIdxU hk).desc hi mem
        (packLoopInv_props inv).2.1 = .ok ex hi' mem')
    (k : (env' : PackEnv) → (w' : ByteArray) → (pcByte' : USize) →
      (hi' mem' : ByteArray) → (bank' : CallBank) →
      (inv' : PackLoopInv env' w' pcByte' hi' mem' bank') →
      PackLoopLt ⟨env', w', pcByte', hi', mem', bank', inv'⟩
        ⟨env, w, pcByte, hi, mem, bank, inv⟩ →
      List UInt64 × ByteArray) : List UInt64 × ByteArray :=
  let pcByte' := (fnEntry + exitOffU.toUInt32).toUSize <<< 3
  have hn' := packLoopInv_step_next inv rfl fun P pp hchk henv hw hpB _ => by
    rcases hOk with ⟨ex, rfl, hrun⟩
    have hso := stepPackLimbStd_sound P pp hchk env henv w hw pcByte hi mem bank hpB
      hOpEx.1 hOpEx.2
    rw [← stepPackLimbStdInv_eq hchk env henv w hw pcByte hi mem bank hpB inv
      hOpEx.1 hOpEx.2] at hso
    unfold stepPackLimbStdInv at hso
    simp only [hdir, ↓reduceDIte] at hso
    split at hso
    · next ex' hi'' mem'' hrun' =>
      subst hkEq; subst hfnEntry
      cases hrun.symm.trans hrun'
      simpa [pcByte', pack_exitPc_u32_eq] using hso
    · next hi'' mem'' hrun' =>
      subst hkEq; cases hrun.symm.trans hrun'
  k env w pcByte' hi' mem' bank hn'.1 hn'.2

public theorem stepPackStd_hk {env : PackEnv} {w : ByteArray} {pcByte : USize}
    {hi mem : ByteArray} {bank : CallBank}
    (inv : PackLoopInv env w pcByte hi mem bank)
    {hf : pcByte.toNat + 8 ≤ w.size} (hOp : pb0 w hf = stdKernelOpcode) :
    (pfn23 w pcByte hf (packLoopInv_props inv).2.2.2.1).toUSize.toNat < env.stdKernels.size := by
  obtain ⟨P, pp, hchk, henv, hw, hpB, hdir⟩ := inv
  have hm := (checkPacked_sound hchk).1
  have hpcB := packHaltsByte_pcByte hm hpB
  have hs := packHaltsByte_bankSafe hm hpB
  have hf' : ((pcByte >>> 3) * 8).toNat + 8 ≤ pp.words.size := by rw [← hw, ← hpcB]; exact hf
  have hOp' : @pb0 pp.words ((pcByte >>> 3) * 8) hf' = stdKernelOpcode := by
    subst hw; exact (pb0_off_eq hpcB.symm hf' hf).trans hOp
  have hstd := checkPacked_stdKernel_sound hchk hs.hpc hOp'
  have h1 :
      (pfn23 w pcByte hf (packLoopInv_props ⟨P, pp, hchk, henv, hw, hpB, hdir⟩).2.2.2.1).toNat <
      env.stdKernels.size := by
    subst henv; subst hw; rw [pfn23_off_eq hpcB hf hf' _]; exact hstd.1
  simpa [UInt16.toNat_toUSize] using h1

public theorem stepPackStd_hfn {env : PackEnv} {w : ByteArray} {pcByte : USize}
    {hi mem : ByteArray} {bank : CallBank}
    (inv : PackLoopInv env w pcByte hi mem bank)
    {hf : pcByte.toNat + 8 ≤ w.size} (hOp : pb0 w hf = stdKernelOpcode)
    (hk : (pfn23 w pcByte hf (packLoopInv_props inv).2.2.2.1).toUSize.toNat <
      env.stdKernels.size) :
    (UInt32.toUSize
      (env.stdKernels.uget (pfn23 w pcByte hf (packLoopInv_props inv).2.2.2.1).toUSize hk).fnIdx
    ).toNat < env.fns.size := by
  obtain ⟨P, pp, hchk, henv, hw, hpB, hdir⟩ := inv
  have hm := (checkPacked_sound hchk).1
  have hpcB := packHaltsByte_pcByte hm hpB
  have hs := packHaltsByte_bankSafe hm hpB
  have hfns : env.fns = P.fns := henv ▸ checkMeta_fns_eq hm
  have hf' : ((pcByte >>> 3) * 8).toNat + 8 ≤ pp.words.size := by rw [← hw, ← hpcB]; exact hf
  have hOp' : @pb0 pp.words ((pcByte >>> 3) * 8) hf' = stdKernelOpcode := by
    subst hw; exact (pb0_off_eq hpcB.symm hf' hf).trans hOp
  have hstd := checkPacked_stdKernel_sound hchk hs.hpc hOp'
  have hentEq : env.stdKernels.uget
      (pfn23 w pcByte hf
        (packLoopInv_props ⟨P, pp, hchk, henv, hw, hpB, hdir⟩).2.2.2.1).toUSize hk =
      pp.stdKernels[(pfn23 pp.words ((pcByte >>> 3) * 8) hf'
        (checkMeta_words_lt hm)).toNat]'hstd.1 := by
    subst henv; subst hw
    have hki : (pfn23 pp.words pcByte hf (checkMeta_words_lt hm)).toUSize.toNat =
        (pfn23 pp.words ((pcByte >>> 3) * 8) hf' (checkMeta_words_lt hm)).toNat := by
      simp only [UInt16.toNat_toUSize, pfn23_off_eq hpcB hf hf' (checkMeta_words_lt hm)]
    simp only [Array.uget, hki]
  rw [hfns, UInt32.toNat_toUSize, hentEq]; exact hstd.2.2.1

private theorem stepPackStdColdK_spec
    {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    (env : PackEnv) (henv : env = ⟨pp.fns, pp.consts, pp.cold, pp.limbs, pp.stdKernels⟩)
    (w : ByteArray) (hw : w = pp.words)
    (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (inv : PackLoopInv env w pcByte hi mem bank)
    (hOpEx : ∃ hf : pcByte.toNat + 8 ≤ w.size, pb0 w hf = stdKernelOpcode)
    (k : (env' : PackEnv) → (w' : ByteArray) → (pcByte' : USize) →
      (hi' mem' : ByteArray) → (bank' : CallBank) →
      (inv' : PackLoopInv env' w' pcByte' hi' mem' bank') →
      PackLoopLt ⟨env', w', pcByte', hi', mem', bank', inv'⟩
        ⟨env, w, pcByte, hi, mem, bank, inv⟩ →
      List UInt64 × ByteArray) :
    (∃ (rs : List UInt64) (mem'' : ByteArray),
      PackStepSpec P pcByte hi mem bank (.done rs mem'') ∧
      stepPackStdColdK env w pcByte hi mem bank inv hOpEx k = (rs, mem'')) ∨
    (∃ (pcByte' : USize) (hi'' mem'' : ByteArray) (bank' : CallBank)
      (inv' : PackLoopInv env w pcByte' hi'' mem'' bank')
      (hlt : PackLoopLt ⟨env, w, pcByte', hi'', mem'', bank', inv'⟩
        ⟨env, w, pcByte, hi, mem, bank, inv⟩),
      PackStepSpec P pcByte hi mem bank (.next pcByte' hi'' mem'' bank') ∧
      stepPackStdColdK env w pcByte hi mem bank inv hOpEx k =
        k env w pcByte' hi'' mem'' bank' inv' hlt) := by
  have hp := packLoopInv_props inv
  unfold stepPackStdColdK; dsimp only
  have hidx : (pimm w pcByte hOpEx.1 hp.2.2.2.1).toNat < env.cold.size :=
    let ⟨_, hdec, _⟩ := packLoopInv_decBase inv hOpEx.2 rfl
    decodeWord_stdKernel_bound hOpEx.2 hdec
  have hsafe : VM.InstrSafe ⟨#[], env.fns, #[]⟩
      ⟨pcByte >>> 3, hi, mem, bank.toStack, bank.retCount⟩
      (env.cold[(pimm w pcByte hOpEx.1 hp.2.2.2.1).toNat]'hidx) := by
    obtain ⟨_, hdec, hins⟩ := packLoopInv_decBase inv hOpEx.2 rfl
    exact cast_hins (decodeWord_stdKernel_ins hOpEx.2 hdec).symm hins
  have hcs := pack_cold_stdKernel_spec hchk henv hw hpB hOpEx.2 hp.1 hp.2.1 hp.2.2.1
    hp.2.2.2.1 hidx hsafe
  split
  · next rs mem'' hres => rw [hres] at hcs; exact Or.inl ⟨rs, mem'', hcs, rfl⟩
  · next pc' hi'' mem'' bank' hres =>
    rw [hres] at hcs; exact pack_k_inr _ _ hcs

private theorem stepPackStdColdKEq_spec
    {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    (env : PackEnv) (henv : env = ⟨pp.fns, pp.consts, pp.cold, pp.limbs, pp.stdKernels⟩)
    (w : ByteArray) (hw : w = pp.words)
    (pcByte : USize) {hi mem : ByteArray} (hi' mem' : ByteArray) (bank : CallBank)
    (h1 : hi' = hi) (h2 : mem' = mem)
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (inv : PackLoopInv env w pcByte hi mem bank)
    (hOpEx : ∃ hf : pcByte.toNat + 8 ≤ w.size, pb0 w hf = stdKernelOpcode)
    (k : (env' : PackEnv) → (w' : ByteArray) → (pcByte' : USize) →
      (hi' mem' : ByteArray) → (bank' : CallBank) →
      (inv' : PackLoopInv env' w' pcByte' hi' mem' bank') →
      PackLoopLt ⟨env', w', pcByte', hi', mem', bank', inv'⟩
        ⟨env, w, pcByte, hi, mem, bank, inv⟩ →
      List UInt64 × ByteArray) :
    (∃ (rs : List UInt64) (mem'' : ByteArray),
      PackStepSpec P pcByte hi mem bank (.done rs mem'') ∧
      stepPackStdColdKEq env w pcByte hi' mem' bank h1 h2 inv hOpEx k = (rs, mem'')) ∨
    (∃ (pcByte' : USize) (hi'' mem'' : ByteArray) (bank' : CallBank)
      (inv' : PackLoopInv env w pcByte' hi'' mem'' bank')
      (hlt : PackLoopLt ⟨env, w, pcByte', hi'', mem'', bank', inv'⟩
        ⟨env, w, pcByte, hi, mem, bank, inv⟩),
      PackStepSpec P pcByte hi mem bank (.next pcByte' hi'' mem'' bank') ∧
      stepPackStdColdKEq env w pcByte hi' mem' bank h1 h2 inv hOpEx k =
        k env w pcByte' hi'' mem'' bank' inv' hlt) := by
  subst h1; subst h2
  exact stepPackStdColdK_spec hchk env henv w hw pcByte hi' mem' bank hpB inv hOpEx k

private theorem stepPackStdOkK_goal
    {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    (env : PackEnv) (henv : env = ⟨pp.fns, pp.consts, pp.cold, pp.limbs, pp.stdKernels⟩)
    (w : ByteArray) (hw : w = pp.words)
    (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (inv : PackLoopInv env w pcByte hi mem bank)
    (hOpEx : ∃ hf : pcByte.toNat + 8 ≤ w.size, pb0 w hf = stdKernelOpcode)
    (hdir : bank.dirtyOk = true)
    (kIdxU : USize) (hk : kIdxU.toNat < env.stdKernels.size)
    (hkDef : kIdxU = (pfn23 w pcByte hOpEx.1 (packLoopInv_props inv).2.2.2.1).toUSize)
    (hfn : (env.stdKernels.uget kIdxU hk).fnIdx.toUSize.toNat < env.fns.size)
    (exitOffU : USize) (hi' mem' : ByteArray)
    (hOk : ∃ ex, exitOffU = USize.ofNat ex ∧
      execStdKernelHi (env.stdKernels.uget kIdxU hk).desc hi mem
        (packLoopInv_props inv).2.1 = .ok ex hi' mem') :
    PackStepSpec P pcByte hi mem bank
      (.next (((env.fns.uget (env.stdKernels.uget kIdxU hk).fnIdx.toUSize hfn).entry +
        exitOffU.toUInt32).toUSize <<< 3) hi' mem' bank) := by
  rcases hOk with ⟨ex, rfl, hrun⟩
  have hso := stepPackLimbStd_sound P pp hchk env henv w hw pcByte hi mem bank hpB
    hOpEx.1 hOpEx.2
  rw [← stepPackLimbStdInv_eq hchk env henv w hw pcByte hi mem bank hpB inv
    hOpEx.1 hOpEx.2] at hso
  unfold stepPackLimbStdInv at hso
  simp only [hdir, ↓reduceDIte] at hso
  split at hso
  · next ex' hi'' mem'' hrun' =>
    subst hkDef; cases hrun.symm.trans hrun'
    simpa [pack_exitPc_u32_eq] using hso
  · next hi'' mem'' hrun' =>
    subst hkDef; cases hrun.symm.trans hrun'

/-- Zero-alloc 6-arg CPS handler for `.scan` (`opcode 130`, `subop = 2`). -/
@[expose, specialize, noinline] public def stepPackStdScanK
    (env : PackEnv) (w : ByteArray) (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (inv : PackLoopInv env w pcByte hi mem bank)
    (hOpEx : ∃ hf : pcByte.toNat + 8 ≤ w.size, pb0 w hf = stdKernelOpcode)
    (hdir : bank.dirtyOk = true)
    (k : (env' : PackEnv) → (w' : ByteArray) → (pcByte' : USize) →
      (hi' mem' : ByteArray) → (bank' : CallBank) →
      (inv' : PackLoopInv env' w' pcByte' hi' mem' bank') →
      PackLoopLt ⟨env', w', pcByte', hi', mem', bank', inv'⟩
        ⟨env, w, pcByte, hi, mem, bank, inv⟩ →
      List UInt64 × ByteArray) : List UInt64 × ByteArray :=
  have hp := packLoopInv_props inv
  let kIdxU := (pfn23 w pcByte hOpEx.1 hp.2.2.2.1).toUSize
  have hk := stepPackStd_hk inv hOpEx.2
  let ent := env.stdKernels.uget kIdxU hk
  have hfn := stepPackStd_hfn inv hOpEx.2 hk
  let fnEntry := (env.fns.uget ent.fnIdx.toUSize hfn).entry
  match hdesc : ent.desc with
  | .scan d =>
    if h64 : System.Platform.numBits == 64 then
      execScanKernelHiCPS d hi mem hp.2.1
        (fun exitOffU hi' mem' h =>
          stepPackStdOkK env w pcByte hi mem bank inv hOpEx hdir kIdxU hk rfl hfn fnEntry rfl
            exitOffU hi' mem' (by
              rcases h with ⟨ex, h1, h2⟩
              exact ⟨ex, h1, by rw [hdesc]; simp only [execStdKernelHi, h64, ↓reduceIte, h2]⟩) k)
        (fun hi' mem' h =>
          have hEq := execScanKernelHiLin_fallback_eq h
          stepPackStdColdKEq env w pcByte hi' mem' bank hEq.1 hEq.2 inv hOpEx k)
    else stepPackStdColdK env w pcByte hi mem bank inv hOpEx k
  | _ => stepPackStdColdK env w pcByte hi mem bank inv hOpEx k

/-- Zero-alloc 6-arg CPS handler for non-link `.indirectScan` (`opcode 130`, `subop = 6`). -/
@[expose, specialize, noinline] public def stepPackStdIndScanK
    (env : PackEnv) (w : ByteArray) (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (inv : PackLoopInv env w pcByte hi mem bank)
    (hOpEx : ∃ hf : pcByte.toNat + 8 ≤ w.size, pb0 w hf = stdKernelOpcode)
    (hdir : bank.dirtyOk = true)
    (k : (env' : PackEnv) → (w' : ByteArray) → (pcByte' : USize) →
      (hi' mem' : ByteArray) → (bank' : CallBank) →
      (inv' : PackLoopInv env' w' pcByte' hi' mem' bank') →
      PackLoopLt ⟨env', w', pcByte', hi', mem', bank', inv'⟩
        ⟨env, w, pcByte, hi, mem, bank, inv⟩ →
      List UInt64 × ByteArray) : List UInt64 × ByteArray :=
  have hp := packLoopInv_props inv
  let kIdxU := (pfn23 w pcByte hOpEx.1 hp.2.2.2.1).toUSize
  have hk := stepPackStd_hk inv hOpEx.2
  let ent := env.stdKernels.uget kIdxU hk
  have hfn := stepPackStd_hfn inv hOpEx.2 hk
  let fnEntry := (env.fns.uget ent.fnIdx.toUSize hfn).entry
  match hdesc : ent.desc with
  | .indirectScan (.link32U8 _) => stepPackStdColdK env w pcByte hi mem bank inv hOpEx k
  | .indirectScan d =>
    execIndirectScanHiCPS d hi mem hp.2.1
      (fun exitOffU hi' mem' h =>
        stepPackStdOkK env w pcByte hi mem bank inv hOpEx hdir kIdxU hk rfl hfn fnEntry rfl
          exitOffU hi' mem' (by
            rcases h with ⟨ex, h1, h2⟩
            exact ⟨ex, h1, by rw [hdesc]; simp only [execStdKernelHi, h2]⟩) k)
      (fun hi' mem' h =>
        have hEq := execIndirectScanHi_fallback_eq h
        stepPackStdColdKEq env w pcByte hi' mem' bank hEq.1 hEq.2 inv hOpEx k)
  | _ => stepPackStdColdK env w pcByte hi mem bank inv hOpEx k

/-- Zero-alloc 6-arg CPS handler for `.indirectScan (.link32U8 _)` (`kitten` propagate/flip). -/
@[expose, specialize, noinline] public def stepPackStdIndLinkK
    (env : PackEnv) (w : ByteArray) (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (inv : PackLoopInv env w pcByte hi mem bank)
    (hOpEx : ∃ hf : pcByte.toNat + 8 ≤ w.size, pb0 w hf = stdKernelOpcode)
    (hdir : bank.dirtyOk = true)
    (k : (env' : PackEnv) → (w' : ByteArray) → (pcByte' : USize) →
      (hi' mem' : ByteArray) → (bank' : CallBank) →
      (inv' : PackLoopInv env' w' pcByte' hi' mem' bank') →
      PackLoopLt ⟨env', w', pcByte', hi', mem', bank', inv'⟩
        ⟨env, w, pcByte, hi, mem, bank, inv⟩ →
      List UInt64 × ByteArray) : List UInt64 × ByteArray :=
  have hp := packLoopInv_props inv
  let kIdxU := (pfn23 w pcByte hOpEx.1 hp.2.2.2.1).toUSize
  have hk := stepPackStd_hk inv hOpEx.2
  let ent := env.stdKernels.uget kIdxU hk
  have hfn := stepPackStd_hfn inv hOpEx.2 hk
  let fnEntry := (env.fns.uget ent.fnIdx.toUSize hfn).entry
  match hdesc : ent.desc with
  | .indirectScan (.link32U8 dl) =>
    execIndirectScanHiCPS (.link32U8 dl) hi mem hp.2.1
      (fun exitOffU hi' mem' h =>
        stepPackStdOkK env w pcByte hi mem bank inv hOpEx hdir kIdxU hk rfl hfn fnEntry rfl
          exitOffU hi' mem' (by
            rcases h with ⟨ex, h1, h2⟩
            exact ⟨ex, h1, by rw [hdesc]; simp only [execStdKernelHi, h2]⟩) k)
      (fun hi' mem' h =>
        have hEq := execIndirectScanHi_fallback_eq h
        stepPackStdColdKEq env w pcByte hi' mem' bank hEq.1 hEq.2 inv hOpEx k)
  | _ => stepPackStdColdK env w pcByte hi mem bank inv hOpEx k

/-- Zero-alloc 6-arg CPS handler for `.leb128` (`opcode 130`, `subop = 3`). -/
@[expose, specialize, noinline] public def stepPackStdLeb128K
    (env : PackEnv) (w : ByteArray) (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (inv : PackLoopInv env w pcByte hi mem bank)
    (hOpEx : ∃ hf : pcByte.toNat + 8 ≤ w.size, pb0 w hf = stdKernelOpcode)
    (hdir : bank.dirtyOk = true)
    (k : (env' : PackEnv) → (w' : ByteArray) → (pcByte' : USize) →
      (hi' mem' : ByteArray) → (bank' : CallBank) →
      (inv' : PackLoopInv env' w' pcByte' hi' mem' bank') →
      PackLoopLt ⟨env', w', pcByte', hi', mem', bank', inv'⟩
        ⟨env, w, pcByte, hi, mem, bank, inv⟩ →
      List UInt64 × ByteArray) : List UInt64 × ByteArray :=
  have hp := packLoopInv_props inv
  let kIdxU := (pfn23 w pcByte hOpEx.1 hp.2.2.2.1).toUSize
  have hk := stepPackStd_hk inv hOpEx.2
  let ent := env.stdKernels.uget kIdxU hk
  have hfn := stepPackStd_hfn inv hOpEx.2 hk
  let fnEntry := (env.fns.uget ent.fnIdx.toUSize hfn).entry
  match hdesc : ent.desc with
  | .leb128 d =>
    execLeb128KernelHiCPS d hi mem hp.2.1
      (fun exitOffU hi' mem' h =>
        stepPackStdOkK env w pcByte hi mem bank inv hOpEx hdir kIdxU hk rfl hfn fnEntry rfl
          exitOffU hi' mem' (by
            rcases h with ⟨ex, h1, h2⟩
            exact ⟨d.exitOff ex, h1, by rw [hdesc]; simp only [execStdKernelHi, h2]⟩) k)
      (fun hi' mem' h =>
        have hEq := execLeb128KernelHiLin_fallback_eq h
        stepPackStdColdKEq env w pcByte hi' mem' bank hEq.1 hEq.2 inv hOpEx k)
  | _ => stepPackStdColdK env w pcByte hi mem bank inv hOpEx k

/-- Zero-alloc 6-arg CPS handler for `.mem` (`opcode 130`, `subop = 0`). -/
@[expose, specialize, noinline] public def stepPackStdMemK
    (env : PackEnv) (w : ByteArray) (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (inv : PackLoopInv env w pcByte hi mem bank)
    (hOpEx : ∃ hf : pcByte.toNat + 8 ≤ w.size, pb0 w hf = stdKernelOpcode)
    (hdir : bank.dirtyOk = true)
    (k : (env' : PackEnv) → (w' : ByteArray) → (pcByte' : USize) →
      (hi' mem' : ByteArray) → (bank' : CallBank) →
      (inv' : PackLoopInv env' w' pcByte' hi' mem' bank') →
      PackLoopLt ⟨env', w', pcByte', hi', mem', bank', inv'⟩
        ⟨env, w, pcByte, hi, mem, bank, inv⟩ →
      List UInt64 × ByteArray) : List UInt64 × ByteArray :=
  have hp := packLoopInv_props inv
  let kIdxU := (pfn23 w pcByte hOpEx.1 hp.2.2.2.1).toUSize
  have hk := stepPackStd_hk inv hOpEx.2
  let ent := env.stdKernels.uget kIdxU hk
  have hfn := stepPackStd_hfn inv hOpEx.2 hk
  let fnEntry := (env.fns.uget ent.fnIdx.toUSize hfn).entry
  match hdesc : ent.desc with
  | .mem d =>
    execMemKernelHiCPS d hi mem hp.2.1
      (fun hi' mem' h =>
        stepPackStdOkK env w pcByte hi mem bank inv hOpEx hdir kIdxU hk rfl hfn fnEntry rfl
          (USize.ofNat d.exitOff) hi' mem'
          ⟨d.exitOff, rfl, by rw [hdesc]; simp only [execStdKernelHi, h]⟩ k)
      (fun hi' mem' h =>
        have hEq := execMemKernelHi_fallback_eq h
        stepPackStdColdKEq env w pcByte hi' mem' bank hEq.1 hEq.2 inv hOpEx k)
  | _ => stepPackStdColdK env w pcByte hi mem bank inv hOpEx k

public theorem float64BankStep_dirtyOk {op : Float64Op} {hi mem : ByteArray} {bank : CallBank}
    {hhi : hi.size < USize.size} {hbank : CallBankOk bank}
    {hstk : match bank.toStack with
      | [] => True
      | s :: _ => s.hi.size < USize.size ∧ Frame.SliceOk s.hi s.retBase bank.retCount}
    {pc' : USize} {hi' mem' : ByteArray} {bank' : CallBank}
    (hEq : float64BankStep op hi mem bank hhi hbank hstk = some (.next pc' hi' mem' bank')) :
    bank'.dirtyOk = bank.dirtyOk := by
  unfold float64BankStep at hEq
  split at hEq
  · split at hEq
    · dsimp only at hEq
      exact execRet_dirtyOk (Option.some.inj hEq)
    · cases hEq
  · cases hEq

/-- Zero-alloc 6-arg CPS handler for `.float64` (`opcode 130`, `subop = 8`, bit-exact IEEE 754).
Isolated from other subops so `CallBank` fields are only unpacked on `float64` calls. -/
@[expose, specialize, noinline] public def stepPackStdFloat64K
    (env : PackEnv) (w : ByteArray) (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (inv : PackLoopInv env w pcByte hi mem bank)
    (hOpEx : ∃ hf : pcByte.toNat + 8 ≤ w.size, pb0 w hf = stdKernelOpcode)
    (k : (env' : PackEnv) → (w' : ByteArray) → (pcByte' : USize) →
      (hi' mem' : ByteArray) → (bank' : CallBank) →
      (inv' : PackLoopInv env' w' pcByte' hi' mem' bank') →
      PackLoopLt ⟨env', w', pcByte', hi', mem', bank', inv'⟩
        ⟨env, w, pcByte, hi, mem, bank, inv⟩ →
      List UInt64 × ByteArray) : List UInt64 × ByteArray :=
  have hp := packLoopInv_props inv
  let kIdxU := (pfn23 w pcByte hOpEx.1 hp.2.2.2.1).toUSize
  have hk := stepPackStd_hk inv hOpEx.2
  match hdesc : (env.stdKernels.uget kIdxU hk).desc with
  | .float64 op =>
    float64BankStepCPS op hi mem bank hp.2.1 hp.2.2.1
      (fun h16 hrcB => by
        obtain ⟨P, pp, hchk, henv, hw, hpB, _⟩ := inv
        have hkP : kIdxU.toNat < pp.stdKernels.size := by subst henv; exact hk
        have hdescP : (pp.stdKernels[kIdxU.toNat]'hkP).desc = .float64 op := by
          subst henv; exact hdesc
        exact float64_hstk hchk hw hpB hOpEx.1 hOpEx.2 hkP
          (by simp [kIdxU, UInt16.toNat_toUSize]) hdescP h16 hrcB)
      (fun _ => stepPackStdColdK env w pcByte hi mem bank inv hOpEx k)
      (fun rs mem' _ _ _ => (rs, mem'))
      (fun pc' hi' mem' bank' h16 hrcB hEq =>
        have hn' := packLoopInv_step_next inv (float64BankStep_dirtyOk hEq)
          fun P pp hchk henv hw hpB _ => by
          have hkP : kIdxU.toNat < pp.stdKernels.size := by subst henv; exact hk
          have hdescP : (pp.stdKernels[kIdxU.toNat]'hkP).desc = .float64 op := by
            subst henv; exact hdesc
          exact float64_packStepSpec hchk hw hpB hOpEx.1 hOpEx.2 hkP
            (by simp [kIdxU, UInt16.toNat_toUSize]) hdescP h16 hrcB hEq
        k env w (pc' <<< 3) hi' mem' bank' hn'.1 hn'.2)
  | _ => stepPackStdColdK env w pcByte hi mem bank inv hOpEx k

/-- Zero-alloc 6-arg CPS handler for `.addMul` (`opcode 130`, `subop = 9`: BigNum `mul1`/`addmul1`
1x/4x loops, `0` `Option`/`Prod`/`BankOut` allocs, `0` `lean_inc_ref(v_mem)`, `0` boxed `Nat`). -/
@[expose, specialize, noinline] public def stepPackStdAddMulK
    (env : PackEnv) (w : ByteArray) (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (inv : PackLoopInv env w pcByte hi mem bank)
    (hOpEx : ∃ hf : pcByte.toNat + 8 ≤ w.size, pb0 w hf = stdKernelOpcode)
    (hdir : bank.dirtyOk = true)
    (k : (env' : PackEnv) → (w' : ByteArray) → (pcByte' : USize) →
      (hi' mem' : ByteArray) → (bank' : CallBank) →
      (inv' : PackLoopInv env' w' pcByte' hi' mem' bank') →
      PackLoopLt ⟨env', w', pcByte', hi', mem', bank', inv'⟩
        ⟨env, w, pcByte, hi, mem, bank, inv⟩ →
      List UInt64 × ByteArray) : List UInt64 × ByteArray :=
  have hp := packLoopInv_props inv
  let kIdxU := (pfn23 w pcByte hOpEx.1 hp.2.2.2.1).toUSize
  have hk := stepPackStd_hk inv hOpEx.2
  let ent := env.stdKernels.uget kIdxU hk
  have hfn := stepPackStd_hfn inv hOpEx.2 hk
  let fnEntry := (env.fns.uget ent.fnIdx.toUSize hfn).entry
  match hdesc : ent.desc with
  | .addMul d =>
    execAddMulHiCPS d hi mem hp.2.1
      (fun hi' mem' h =>
        stepPackStdOkK env w pcByte hi mem bank inv hOpEx hdir kIdxU hk rfl hfn fnEntry rfl
          (USize.ofNat d.exitOff) hi' mem'
          ⟨d.exitOff, rfl, by rw [hdesc, execStdKernelHi_addMul_eq, h]⟩ k)
      (fun hi' mem' h1 h2 _ =>
        stepPackStdColdKEq env w pcByte hi' mem' bank h1 h2 inv hOpEx k)
  | _ => stepPackStdColdK env w pcByte hi mem bank inv hOpEx k

/-- Zero-alloc 6-arg CPS handler for `.sortShift`, `.limbAdd`, and `.memBit`. -/
@[expose, specialize, noinline] public def stepPackStdMiscK
    (env : PackEnv) (w : ByteArray) (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (inv : PackLoopInv env w pcByte hi mem bank)
    (hOpEx : ∃ hf : pcByte.toNat + 8 ≤ w.size, pb0 w hf = stdKernelOpcode)
    (hdir : bank.dirtyOk = true)
    (k : (env' : PackEnv) → (w' : ByteArray) → (pcByte' : USize) →
      (hi' mem' : ByteArray) → (bank' : CallBank) →
      (inv' : PackLoopInv env' w' pcByte' hi' mem' bank') →
      PackLoopLt ⟨env', w', pcByte', hi', mem', bank', inv'⟩
        ⟨env, w, pcByte, hi, mem, bank, inv⟩ →
      List UInt64 × ByteArray) : List UInt64 × ByteArray :=
  have hp := packLoopInv_props inv
  let kIdxU := (pfn23 w pcByte hOpEx.1 hp.2.2.2.1).toUSize
  have hk := stepPackStd_hk inv hOpEx.2
  let ent := env.stdKernels.uget kIdxU hk
  have hfn := stepPackStd_hfn inv hOpEx.2 hk
  let fnEntry := (env.fns.uget ent.fnIdx.toUSize hfn).entry
  match hdesc : ent.desc with
  | .sortShift d =>
    execSortShiftHiCPS d hi mem hp.2.1
      (fun hi' mem' h =>
        stepPackStdOkK env w pcByte hi mem bank inv hOpEx hdir kIdxU hk rfl hfn fnEntry rfl
          (USize.ofNat d.exitOff) hi' mem'
          ⟨d.exitOff, rfl, by rw [hdesc]; simp only [execStdKernelHi, h]⟩ k)
      (fun hi' mem' h =>
        have hEq := execSortShiftHi_fallback_eq h
        stepPackStdColdKEq env w pcByte hi' mem' bank hEq.1 hEq.2 inv hOpEx k)
  | .limbAdd d =>
    if h64 : System.Platform.numBits == 64 then
      match hrun : execLimbAddHi d hi mem hp.2.1 with
      | .ok _ hi' mem' =>
        stepPackStdOkK env w pcByte hi mem bank inv hOpEx hdir kIdxU hk rfl hfn fnEntry rfl
          (USize.ofNat d.exitOff) hi' mem'
          ⟨d.exitOff, rfl, by rw [hdesc]; simp only [execStdKernelHi, h64, ↓reduceIte, hrun]⟩ k
      | .fallback hi' mem' =>
        have hEq := execLimbAddHi_fallback_eq hrun
        stepPackStdColdKEq env w pcByte hi' mem' bank hEq.1 hEq.2 inv hOpEx k
    else stepPackStdColdK env w pcByte hi mem bank inv hOpEx k
  | .memBit d =>
    match hrun : execMemBitKernelHi d hi mem hp.2.1 with
    | .ok ex hi' mem' =>
      stepPackStdOkK env w pcByte hi mem bank inv hOpEx hdir kIdxU hk rfl hfn fnEntry rfl
        (USize.ofNat (d.targetOff ex)) hi' mem'
        ⟨d.targetOff ex, rfl, by rw [hdesc]; simp only [execStdKernelHi, hrun]⟩ k
    | .fallback hi' mem' =>
      have hEq := execMemBitKernelHi_fallback_eq hrun
      stepPackStdColdKEq env w pcByte hi' mem' bank hEq.1 hEq.2 inv hOpEx k
  | _ => stepPackStdColdK env w pcByte hi mem bank inv hOpEx k

/-- Zero-alloc 6-arg CPS dispatcher for `StdKernel` (`opcode 130`).
Thin `< 1 KiB` tag switch sibling-tail-calling per-subop 6-arg CPS handlers (`stepPackStdScanK`,
`stepPackStdIndScanK`, `stepPackStdIndLinkK`, `stepPackStdLeb128K`, `stepPackStdMemK`,
`stepPackStdFloat64K`, `stepPackStdMiscK`, `stepPackStdColdK`) to keep every handler L1i-resident
with zero prologue bloat (`O(1)` stack depth, `0` `BankOut`/`KernelLinOut` allocations). -/
@[expose, specialize, noinline] public def stepPackLimbStdK
    (env : PackEnv) (w : ByteArray) (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (inv : PackLoopInv env w pcByte hi mem bank)
    (hOpEx : ∃ hf : pcByte.toNat + 8 ≤ w.size, pb0 w hf = stdKernelOpcode)
    (k : (env' : PackEnv) → (w' : ByteArray) → (pcByte' : USize) →
      (hi' mem' : ByteArray) → (bank' : CallBank) →
      (inv' : PackLoopInv env' w' pcByte' hi' mem' bank') →
      PackLoopLt ⟨env', w', pcByte', hi', mem', bank', inv'⟩
        ⟨env, w, pcByte, hi, mem, bank, inv⟩ →
      List UInt64 × ByteArray) : List UInt64 × ByteArray :=
  have hp := packLoopInv_props inv
  let kIdxU := (pfn23 w pcByte hOpEx.1 hp.2.2.2.1).toUSize
  have hk := stepPackStd_hk inv hOpEx.2
  let ent := env.stdKernels.uget kIdxU hk
  if hdir : bank.dirtyOk = true then
    match ent.desc with
    | .scan _ => stepPackStdScanK env w pcByte hi mem bank inv hOpEx hdir k
    | .indirectScan (.link32U8 _) =>
      stepPackStdIndLinkK env w pcByte hi mem bank inv hOpEx hdir k
    | .indirectScan _ => stepPackStdIndScanK env w pcByte hi mem bank inv hOpEx hdir k
    | .leb128 _ => stepPackStdLeb128K env w pcByte hi mem bank inv hOpEx hdir k
    | .mem _ => stepPackStdMemK env w pcByte hi mem bank inv hOpEx hdir k
    | .addMul _ => stepPackStdAddMulK env w pcByte hi mem bank inv hOpEx hdir k
    | .float64 _ => stepPackStdFloat64K env w pcByte hi mem bank inv hOpEx k
    | .sortShift _ | .limbAdd _ | .memBit _ =>
      stepPackStdMiscK env w pcByte hi mem bank inv hOpEx hdir k
    | .natGcd => stepPackStdColdK env w pcByte hi mem bank inv hOpEx k
  else
    match ent.desc with
    | .float64 _ => stepPackStdFloat64K env w pcByte hi mem bank inv hOpEx k
    | _ => stepPackStdColdK env w pcByte hi mem bank inv hOpEx k

/-- Semantic specification of `stepPackLimbStdK` (covering all 9 stdlib kernel subops including
bit-exact `.float64`, `<= std3`). -/
public theorem stepPackLimbStdK_spec
    {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    (env : PackEnv) (henv : env = ⟨pp.fns, pp.consts, pp.cold, pp.limbs, pp.stdKernels⟩)
    (w : ByteArray) (hw : w = pp.words)
    (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (inv : PackLoopInv env w pcByte hi mem bank)
    (hOpEx : ∃ hf : pcByte.toNat + 8 ≤ w.size, pb0 w hf = stdKernelOpcode)
    (k : (env' : PackEnv) → (w' : ByteArray) → (pcByte' : USize) →
      (hi' mem' : ByteArray) → (bank' : CallBank) →
      (inv' : PackLoopInv env' w' pcByte' hi' mem' bank') →
      PackLoopLt ⟨env', w', pcByte', hi', mem', bank', inv'⟩
        ⟨env, w, pcByte, hi, mem, bank, inv⟩ →
      List UInt64 × ByteArray) :
    (∃ (rs : List UInt64) (mem' : ByteArray),
      PackStepSpec P pcByte hi mem bank (.done rs mem') ∧
      stepPackLimbStdK env w pcByte hi mem bank inv hOpEx k = (rs, mem')) ∨
    (∃ (pcByte' : USize) (hi' mem' : ByteArray) (bank' : CallBank)
      (inv' : PackLoopInv env w pcByte' hi' mem' bank')
      (hlt : PackLoopLt ⟨env, w, pcByte', hi', mem', bank', inv'⟩
        ⟨env, w, pcByte, hi, mem, bank, inv⟩),
      PackStepSpec P pcByte hi mem bank (.next pcByte' hi' mem' bank') ∧
      stepPackLimbStdK env w pcByte hi mem bank inv hOpEx k =
        k env w pcByte' hi' mem' bank' inv' hlt) := by
  have hp := packLoopInv_props inv
  have hColdK := stepPackStdColdK_spec hchk env henv w hw pcByte hi mem bank hpB inv hOpEx k
  have hColdKEq := fun hi' mem' h1 h2 =>
    stepPackStdColdKEq_spec hchk env henv w hw pcByte hi' mem' bank h1 h2 hpB inv hOpEx k
  have hOkGoal := stepPackStdOkK_goal hchk env henv w hw pcByte hi mem bank hpB inv hOpEx
  let KPost (val : List UInt64 × ByteArray) : Prop :=
    (∃ rs mem'', PackStepSpec P pcByte hi mem bank (.done rs mem'') ∧ val = (rs, mem'')) ∨
    (∃ pcByte' hi'' mem'' bank' inv' hlt,
      PackStepSpec P pcByte hi mem bank (.next pcByte' hi'' mem'' bank') ∧
      val = k env w pcByte' hi'' mem'' bank' inv' hlt)
  have hDispNat : ∀ (o : KernelLinOut Nat)
      (fOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
        (∃ ex, exitOffU = USize.ofNat ex ∧ o = .ok ex hi' mem') → List UInt64 × ByteArray)
      (fFl : (hi' mem' : ByteArray) → o = .fallback hi' mem' → List UInt64 × ByteArray),
      (∀ ex hi' mem' h, KPost (fOk (USize.ofNat ex) hi' mem' ⟨ex, rfl, h⟩)) →
      (∀ hi' mem' h, KPost (fFl hi' mem' h)) →
      KPost (indLinOutDispatch o fOk fFl) ∧ KPost (scanLinOutDispatch o fOk fFl) := by
    intro o fOk fFl hO hF
    cases o with
    | ok ex hi' mem' => exact ⟨hO ex hi' mem' rfl, hO ex hi' mem' rfl⟩
    | fallback hi' mem' => exact ⟨hF hi' mem' rfl, hF hi' mem' rfl⟩
  have hDispUnit : ∀ (o : KernelLinOut Unit)
      (fOk : (hi' mem' : ByteArray) → o = .ok () hi' mem' → List UInt64 × ByteArray)
      (fFl : (hi' mem' : ByteArray) → o = .fallback hi' mem' → List UInt64 × ByteArray),
      (∀ hi' mem' h, KPost (fOk hi' mem' h)) → (∀ hi' mem' h, KPost (fFl hi' mem' h)) →
      KPost (sortLinOutDispatch o fOk fFl) ∧ KPost (memLinOutDispatch o fOk fFl) := by
    intro o fOk fFl hO hF
    cases o with
    | ok u hi' mem' => cases u; exact ⟨hO hi' mem' rfl, hO hi' mem' rfl⟩
    | fallback hi' mem' => exact ⟨hF hi' mem' rfl, hF hi' mem' rfl⟩
  have hDispLeb : ∀ (d : Leb128KernelDesc) (o : KernelLinOut Leb128Exit)
      (fOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
        (∃ ex, exitOffU = USize.ofNat (d.exitOff ex) ∧ o = .ok ex hi' mem') →
          List UInt64 × ByteArray)
      (fFl : (hi' mem' : ByteArray) → o = .fallback hi' mem' → List UInt64 × ByteArray),
      (∀ ex hi' mem' h, KPost (fOk (USize.ofNat (d.exitOff ex)) hi' mem' ⟨ex, rfl, h⟩)) →
      (∀ hi' mem' h, KPost (fFl hi' mem' h)) → KPost (leb128LinOutDispatch d o fOk fFl) := by
    intro d o fOk fFl hO hF
    cases o with
    | ok ex hi' mem' => exact hO ex hi' mem' rfl
    | fallback hi' mem' => exact hF hi' mem' rfl
  have hDispAddMul : ∀ (o : Option (ByteArray × ByteArray))
      (fOk : (hi' mem' : ByteArray) → o = some (hi', mem') → List UInt64 × ByteArray)
      (fFl : (hi' mem' : ByteArray) → hi' = hi → mem' = mem → o = none → List UInt64 × ByteArray),
      (∀ hi' mem' h, KPost (fOk hi' mem' h)) → (∀ h, KPost (fFl hi mem rfl rfl h)) →
      KPost (addMulOutDispatch o hi mem fOk fFl) := by
    intro o fOk fFl hO hF; cases o with | some p => exact hO p.1 p.2 rfl | none => exact hF rfl
  have hF64 : KPost (stepPackStdFloat64K env w pcByte hi mem bank inv hOpEx k) := by
    unfold stepPackStdFloat64K; dsimp only
    split
    · next op hdesc =>
      rw [float64BankStepCPS_eq]
      split
      · next h16 =>
        split
        · next hrc =>
          have hk := stepPackStd_hk inv hOpEx.2
          have hkP : (pfn23 w pcByte hOpEx.1 hp.2.2.2.1).toUSize.toNat < pp.stdKernels.size := by
            subst henv; exact hk
          have hdescP :
              (pp.stdKernels[(pfn23 w pcByte hOpEx.1 hp.2.2.2.1).toUSize.toNat]'hkP).desc =
              .float64 op := by subst henv; exact hdesc
          have hstkF := float64_hstk hchk hw hpB hOpEx.1 hOpEx.2 hkP
            (by simp [UInt16.toNat_toUSize]) hdescP h16 hrc
          have hSpec := fun {outBank} (hEq : float64BankStep op hi mem bank hp.2.1 hp.2.2.1
              hstkF = some outBank) =>
            float64_packStepSpec hchk hw hpB hOpEx.1 hOpEx.2 hkP
              (by simp [UInt16.toNat_toUSize]) hdescP h16 hrc hEq
          have hDisp : ∀ (o : Option BankOut) (fN : Unit → List UInt64 × ByteArray)
              (fD : (rs : List UInt64) → (mem' : ByteArray) → o = some (.done rs mem') →
                List UInt64 × ByteArray)
              (fNx : (pc' : USize) → (hi' mem' : ByteArray) → (bank' : CallBank) →
                o = some (.next pc' hi' mem' bank') → List UInt64 × ByteArray),
              (o = none →
                (∃ rs mem'', PackStepSpec P pcByte hi mem bank (.done rs mem'') ∧
                  fN () = (rs, mem'')) ∨
                (∃ pcByte' hi'' mem'' bank' inv' hlt,
                  PackStepSpec P pcByte hi mem bank (.next pcByte' hi'' mem'' bank') ∧
                  fN () = k env w pcByte' hi'' mem'' bank' inv' hlt)) →
              (∀ rs mem' h, PackStepSpec P pcByte hi mem bank (.done rs mem') ∧
                fD rs mem' h = (rs, mem')) →
              (∀ (pc' : USize) hi' mem' bank' h, ∃ inv' hlt,
                PackStepSpec P pcByte hi mem bank (.next (pc' <<< 3) hi' mem' bank') ∧
                fNx pc' hi' mem' bank' h = k env w (pc' <<< 3) hi' mem' bank' inv' hlt) →
              (∃ rs mem'', PackStepSpec P pcByte hi mem bank (.done rs mem'') ∧
                optBankOutDispatch o fN fD fNx = (rs, mem'')) ∨
              (∃ pcByte' hi'' mem'' bank' inv' hlt,
                PackStepSpec P pcByte hi mem bank (.next pcByte' hi'' mem'' bank') ∧
                optBankOutDispatch o fN fD fNx =
                  k env w pcByte' hi'' mem'' bank' inv' hlt) := by
            intro o fN fD fNx h0 h1 h2
            cases o with
            | none => exact h0 rfl
            | some outBank =>
              cases outBank with
              | done rs mem' =>
                obtain ⟨hs, he⟩ := h1 rs mem' rfl; exact Or.inl ⟨rs, mem', hs, he⟩
              | next pc' hi' mem' bank' =>
                obtain ⟨inv', hlt, hs, he⟩ := h2 pc' hi' mem' bank' rfl
                exact Or.inr ⟨pc' <<< 3, hi', mem', bank', inv', hlt, hs, he⟩
          exact hDisp (float64BankStep op hi mem bank hp.2.1 hp.2.2.1 hstkF) _ _ _
            (fun _ => hColdK) (fun rs mem' ho => ⟨hSpec ho, rfl⟩)
            (fun pc' hi' mem' bank' ho => ⟨_, _, hSpec ho, rfl⟩)
        · exact hColdK
      · exact hColdK
    · exact hColdK
  have hIndSpec : ∀ (hdir : bank.dirtyOk = true) (d : IndirectScanDesc)
      (hdesc : (env.stdKernels.uget (pfn23 w pcByte hOpEx.1 hp.2.2.2.1).toUSize
        (stepPackStd_hk inv hOpEx.2)).desc = .indirectScan d),
      KPost (execIndirectScanHiCPS d hi mem hp.2.1
        (fun exitOffU hi' mem' h =>
          stepPackStdOkK env w pcByte hi mem bank inv hOpEx hdir _ (stepPackStd_hk inv hOpEx.2)
            rfl (stepPackStd_hfn inv hOpEx.2 (stepPackStd_hk inv hOpEx.2)) _ rfl exitOffU hi' mem'
            (by rcases h with ⟨ex, h1, h2⟩
                exact ⟨ex, h1, by rw [hdesc]; simp only [execStdKernelHi, h2]⟩) k)
        (fun hi' mem' h =>
          have hEq := execIndirectScanHi_fallback_eq h
          stepPackStdColdKEq env w pcByte hi' mem' bank hEq.1 hEq.2 inv hOpEx k)) := by
    intro hdir d hdesc
    rw [execIndirectScanHiCPS_eq]
    exact (hDispNat (execIndirectScanHi d hi mem hp.2.1) _ _
      (fun ex hi' mem' hrun => pack_k_inr _ _ (hOkGoal hdir _ _ rfl _ _ hi' mem'
        ⟨ex, rfl, by rw [hdesc]; simp only [execStdKernelHi, hrun]⟩))
      (fun hi' mem' hrun =>
        have hEq := execIndirectScanHi_fallback_eq hrun
        hColdKEq hi' mem' hEq.1 hEq.2)).1
  have hMiscSpec : ∀ (hdir : bank.dirtyOk = true),
      KPost (stepPackStdMiscK env w pcByte hi mem bank inv hOpEx hdir k) := by
    intro hdir
    unfold stepPackStdMiscK; dsimp only
    split
    · next d hdesc =>
      rw [execSortShiftHiCPS_eq]
      exact (hDispUnit (execSortShiftHi d hi mem hp.2.1) _ _
        (fun hi' mem' hrun => pack_k_inr _ _ (hOkGoal hdir _ _ rfl _ _ hi' mem'
          ⟨d.exitOff, rfl, by rw [hdesc]; simp only [execStdKernelHi, hrun]⟩))
        (fun hi' mem' hrun =>
          have hEq := execSortShiftHi_fallback_eq hrun
          hColdKEq hi' mem' hEq.1 hEq.2)).1
    · next d hdesc =>
      split
      · next h64 =>
        split
        · next _ hi' mem' hrun =>
          exact pack_k_inr _ _ (hOkGoal hdir _ _ rfl _ _ hi' mem' ⟨d.exitOff, rfl, by
            rw [hdesc]; simp only [execStdKernelHi, h64, ↓reduceIte, hrun]⟩)
        · next hi' mem' hrun =>
          have hEq := execLimbAddHi_fallback_eq hrun
          exact hColdKEq hi' mem' hEq.1 hEq.2
      · exact hColdK
    · next d hdesc =>
      split
      · next ex hi' mem' hrun =>
        exact pack_k_inr _ _ (hOkGoal hdir _ _ rfl _ _ hi' mem' ⟨d.targetOff ex, rfl, by
          rw [hdesc]; simp only [execStdKernelHi, hrun]⟩)
      · next hi' mem' hrun =>
        have hEq := execMemBitKernelHi_fallback_eq hrun
        exact hColdKEq hi' mem' hEq.1 hEq.2
    · exact hColdK
  unfold stepPackLimbStdK; dsimp only
  split
  · next hdir =>
    split
    · -- scan
      unfold stepPackStdScanK; dsimp only
      split
      · next d hdesc =>
        split
        · next h64 =>
          rw [execScanKernelHiCPS_eq]
          exact (hDispNat (execScanKernelHiLin d hi mem hp.2.1) _ _
            (fun ex hi' mem' hrun => pack_k_inr _ _ (hOkGoal hdir _ _ rfl _ _ hi' mem'
              ⟨ex, rfl, by rw [hdesc]; simp only [execStdKernelHi, h64, ↓reduceIte, hrun]⟩))
            (fun hi' mem' hrun =>
              have hEq := execScanKernelHiLin_fallback_eq hrun
              hColdKEq hi' mem' hEq.1 hEq.2)).2
        · exact hColdK
      · exact hColdK
    · -- indirectScan link32U8
      unfold stepPackStdIndLinkK; dsimp only
      split
      · next dl hdesc => exact hIndSpec hdir (.link32U8 dl) hdesc
      · exact hColdK
    · -- indirectScan non-link
      unfold stepPackStdIndScanK; dsimp only
      split
      · exact hColdK
      · next d _ hdesc => exact hIndSpec hdir d hdesc
      · exact hColdK
    · -- leb128
      unfold stepPackStdLeb128K; dsimp only
      split
      · next d hdesc =>
        rw [execLeb128KernelHiCPS_eq]
        exact hDispLeb d (execLeb128KernelHiLin d hi mem hp.2.1) _ _
          (fun ex hi' mem' hrun => pack_k_inr _ _ (hOkGoal hdir _ _ rfl _ _ hi' mem'
            ⟨d.exitOff ex, rfl, by rw [hdesc]; simp only [execStdKernelHi, hrun]⟩))
          (fun hi' mem' hrun =>
            have hEq := execLeb128KernelHiLin_fallback_eq hrun
            hColdKEq hi' mem' hEq.1 hEq.2)
      · exact hColdK
    · -- mem
      unfold stepPackStdMemK; dsimp only
      split
      · next d hdesc =>
        rw [execMemKernelHiCPS_eq]
        exact (hDispUnit (execMemKernelHi d hi mem hp.2.1) _ _
          (fun hi' mem' hrun => pack_k_inr _ _ (hOkGoal hdir _ _ rfl _ _ hi' mem'
            ⟨d.exitOff, rfl, by rw [hdesc]; simp only [execStdKernelHi, hrun]⟩))
          (fun hi' mem' hrun =>
            have hEq := execMemKernelHi_fallback_eq hrun
            hColdKEq hi' mem' hEq.1 hEq.2)).2
      · exact hColdK
    · -- addMul
      unfold stepPackStdAddMulK; dsimp only
      split
      · next d hdesc =>
        rw [execAddMulHiCPS_eq]
        exact hDispAddMul (execAddMulHi d hi mem hp.2.1) _ _
          (fun hi' mem' hrun => pack_k_inr _ _ (hOkGoal hdir _ _ rfl _ _ hi' mem'
            ⟨d.exitOff, rfl, by rw [hdesc, execStdKernelHi_addMul_eq, hrun]⟩))
          (fun _ => hColdKEq hi mem rfl rfl)
      · exact hColdK
    · -- float64
      exact hF64
    · -- sortShift
      exact hMiscSpec hdir
    · -- limbAdd
      exact hMiscSpec hdir
    · -- memBit
      exact hMiscSpec hdir
    · -- natGcd
      exact hColdK
  · -- dirtyOk = false
    split
    · exact hF64
    · exact hColdK

private theorem pack_cold_255_spec {P : Prog} {pp : PackedProg}
    (hchk : checkPacked P pp = true) {env : PackEnv}
    (henv : env = ⟨pp.fns, pp.consts, pp.cold, pp.limbs, pp.stdKernels⟩)
    {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (_hpB : PackHaltsByte P pcByte hi mem bank)
    {hf : pcByte.toNat + 8 ≤ w.size} (hOp : pb0 w hf = 255)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size) (hbank : CallBankOk bank)
    (hz : w.size < packWordsLimit) (hidx : (pimm w pcByte hf hz).toNat < env.cold.size)
    (hsafe : VM.InstrSafe ⟨#[], env.fns, #[]⟩ ⟨pcByte >>> 3, hi, mem, bank.toStack, bank.retCount⟩
      (env.cold[(pimm w pcByte hf hz).toNat]'hidx)) :
    PackStepSpec P pcByte hi mem bank
      (stepPackColdInv env (pcByte >>> 3) hi mem bank hmem hhi hbank
        (pimm w pcByte hf hz) hidx hsafe) := by
  have hm := (checkPacked_sound hchk).1
  have hfns : env.fns = P.fns := henv ▸ checkMeta_fns_eq hm
  refine PackStepSpec.of_packedStepRel fun pc hpcEq hc => ?_
  have hpcSame : pc = pcByte >>> 3 := by rw [hpcEq, pack_pcByte_shr3 hm hc.hpc]
  subst hpcSame
  have hdec : decodeWord w env.consts env.cold pcByte hf hz =
      some (P.code.uget (pcByte >>> 3) hc.hpc) := by
    subst henv; exact decodeBase_of_op_byte hchk hw hc.hpc hpcEq hf hOp rfl
  have hcoldEq := stepPackColdInv_eq hfns (pcByte >>> 3) hi mem bank hmem hhi hbank
    (pimm w pcByte hf hz) hidx hsafe (cast_hins (decodeWord_cold_ins hOp hdec).symm hc.hins)
  exact ⟨stepBank P ⟨pcByte >>> 3, hi, mem, bank⟩ hc,
    hcoldEq.trans (stepPackCold_eq_bankOutToByte hfns hc (decodeWord_cold_bound hOp hdec)
      (decodeWord_cold_ins hOp hdec) _),
    PackedStepRel.one hc _ rfl⟩

/-- Zero-alloc 6-arg CPS cold-escape handler for opcode `255`, keeping `runPackedLoop` free of
`BankOut` boxing/unboxing, `stepPackColdInv` non-tail calls, and `.done` allocation epilogues. -/
@[expose, specialize, noinline] public def stepPackStdCold255K
    (env : PackEnv) (w : ByteArray) (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (inv : PackLoopInv env w pcByte hi mem bank)
    (hOpEx : ∃ hf : pcByte.toNat + 8 ≤ w.size, pb0 w hf = 255)
    (k : (env' : PackEnv) → (w' : ByteArray) → (pcByte' : USize) →
      (hi' mem' : ByteArray) → (bank' : CallBank) →
      (inv' : PackLoopInv env' w' pcByte' hi' mem' bank') →
      PackLoopLt ⟨env', w', pcByte', hi', mem', bank', inv'⟩
        ⟨env, w, pcByte, hi, mem, bank, inv⟩ →
      List UInt64 × ByteArray) : List UInt64 × ByteArray :=
  have hp := packLoopInv_props inv
  have hmem : mem.size < USize.size := hp.1
  have hhi : hi.size < USize.size := hp.2.1
  have hbank : CallBankOk bank := hp.2.2.1
  have hz : w.size < packWordsLimit := hp.2.2.2.1
  have hf : pcByte.toNat + 8 ≤ w.size := hOpEx.1
  have hOp : pb0 w hf = 255 := hOpEx.2
  have hidx : (pimm w pcByte hf hz).toNat < env.cold.size :=
    let ⟨_, hdec, _⟩ := packLoopInv_decBase inv hOp rfl; decodeWord_cold_bound hOp hdec
  have hsafe : VM.InstrSafe ⟨#[], env.fns, #[]⟩
      ⟨pcByte >>> 3, hi, mem, bank.toStack, bank.retCount⟩
      (env.cold[(pimm w pcByte hf hz).toNat]'hidx) := by
    obtain ⟨_, hdec, hins⟩ := packLoopInv_decBase inv hOp rfl
    exact cast_hins (decodeWord_cold_ins hOp hdec).symm hins
  match hres : stepPackColdInv env (pcByte >>> 3) hi mem bank hmem hhi hbank
      (pimm w pcByte hf hz) hidx hsafe with
  | .done rs mem'' => (rs, mem'')
  | .next pcByte' hi'' mem'' bank' =>
    have hn' := packLoopInv_step_next inv (stepPackColdInv_dirtyOk hres)
      fun P pp hchk henv hw hpB _ => by
      have hcs := pack_cold_255_spec hchk henv hw hpB hOp hmem hhi hbank hz hidx hsafe
      rw [hres] at hcs; exact hcs
    k env w pcByte' hi'' mem'' bank' hn'.1 hn'.2

private theorem stepPackStdCold255K_spec
    {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    (env : PackEnv) (henv : env = ⟨pp.fns, pp.consts, pp.cold, pp.limbs, pp.stdKernels⟩)
    (w : ByteArray) (hw : w = pp.words)
    (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (inv : PackLoopInv env w pcByte hi mem bank)
    (hOpEx : ∃ hf : pcByte.toNat + 8 ≤ w.size, pb0 w hf = 255)
    (k : (env' : PackEnv) → (w' : ByteArray) → (pcByte' : USize) →
      (hi' mem' : ByteArray) → (bank' : CallBank) →
      (inv' : PackLoopInv env' w' pcByte' hi' mem' bank') →
      PackLoopLt ⟨env', w', pcByte', hi', mem', bank', inv'⟩
        ⟨env, w, pcByte, hi, mem, bank, inv⟩ →
      List UInt64 × ByteArray) :
    (∃ (rs : List UInt64) (mem'' : ByteArray),
      PackStepSpec P pcByte hi mem bank (.done rs mem'') ∧
      stepPackStdCold255K env w pcByte hi mem bank inv hOpEx k = (rs, mem'')) ∨
    (∃ (pcByte' : USize) (hi'' mem'' : ByteArray) (bank' : CallBank)
      (inv' : PackLoopInv env w pcByte' hi'' mem'' bank')
      (hlt : PackLoopLt ⟨env, w, pcByte', hi'', mem'', bank', inv'⟩
        ⟨env, w, pcByte, hi, mem, bank, inv⟩),
      PackStepSpec P pcByte hi mem bank (.next pcByte' hi'' mem'' bank') ∧
      stepPackStdCold255K env w pcByte hi mem bank inv hOpEx k =
        k env w pcByte' hi'' mem'' bank' inv' hlt) := by
  have hp := packLoopInv_props inv
  unfold stepPackStdCold255K; dsimp only
  have hidx : (pimm w pcByte hOpEx.1 hp.2.2.2.1).toNat < env.cold.size :=
    let ⟨_, hdec, _⟩ := packLoopInv_decBase inv hOpEx.2 rfl
    decodeWord_cold_bound hOpEx.2 hdec
  have hsafe : VM.InstrSafe ⟨#[], env.fns, #[]⟩
      ⟨pcByte >>> 3, hi, mem, bank.toStack, bank.retCount⟩
      (env.cold[(pimm w pcByte hOpEx.1 hp.2.2.2.1).toNat]'hidx) := by
    obtain ⟨_, hdec, hins⟩ := packLoopInv_decBase inv hOpEx.2 rfl
    exact cast_hins (decodeWord_cold_ins hOpEx.2 hdec).symm hins
  have hcs := pack_cold_255_spec hchk henv hw hpB hOpEx.2 hp.1 hp.2.1 hp.2.2.1
    hp.2.2.2.1 hidx hsafe
  split
  · next rs mem'' hres => rw [hres] at hcs; exact Or.inl ⟨rs, mem'', hcs, rfl⟩
  · next pc' hi'' mem'' bank' hres =>
    rw [hres] at hcs; exact pack_k_inr _ _ hcs

/-- Unified zero-alloc 6-arg CPS kernel/cold router (`130`, `255`, `128`, `129`) invoked from
`runPackedLoop`'s single `.doKernel` exit so `runPackedLoop` has zero `BankOut` boxing, zero
non-tail `stepPackColdInv` calls, and minimal register pressure. -/
@[expose, specialize, noinline] public def stepPackLimbDispatchK
    (env : PackEnv) (w : ByteArray) (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (inv : PackLoopInv env w pcByte hi mem bank)
    (hOpEx : ∃ hf : pcByte.toNat + 8 ≤ w.size,
      pb0 w hf = limbOpcode ∨ pb0 w hf = natDivOpcode ∨ pb0 w hf = stdKernelOpcode ∨
        pb0 w hf = 255)
    (k : (env' : PackEnv) → (w' : ByteArray) → (pcByte' : USize) →
      (hi' mem' : ByteArray) → (bank' : CallBank) →
      (inv' : PackLoopInv env' w' pcByte' hi' mem' bank') →
      PackLoopLt ⟨env', w', pcByte', hi', mem', bank', inv'⟩
        ⟨env, w, pcByte, hi, mem, bank, inv⟩ →
      List UInt64 × ByteArray) : List UInt64 × ByteArray :=
  let op := pb0 w hOpEx.1
  if hStd : op = stdKernelOpcode then
    stepPackLimbStdK env w pcByte hi mem bank inv ⟨hOpEx.1, hStd⟩ k
  else if hCold : op = 255 then
    stepPackStdCold255K env w pcByte hi mem bank inv ⟨hOpEx.1, hCold⟩ k
  else if hLimb : op = limbOpcode then
    stepPackLimbK env w pcByte hi mem bank inv ⟨hOpEx.1, hLimb⟩ k
  else
    have hNat : pb0 w hOpEx.1 = natDivOpcode := by
      rcases hOpEx.2 with h | h | h | h
      · exact absurd h hLimb
      · exact h
      · exact absurd h hStd
      · exact absurd h hCold
    stepPackNatDivK env w pcByte hi mem bank inv ⟨hOpEx.1, hNat⟩ k

/-- Semantic specification of `stepPackLimbDispatchK`. -/
public theorem stepPackLimbDispatchK_spec
    {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    (env : PackEnv) (henv : env = ⟨pp.fns, pp.consts, pp.cold, pp.limbs, pp.stdKernels⟩)
    (w : ByteArray) (hw : w = pp.words)
    (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (inv : PackLoopInv env w pcByte hi mem bank)
    (hOpEx : ∃ hf : pcByte.toNat + 8 ≤ w.size,
      pb0 w hf = limbOpcode ∨ pb0 w hf = natDivOpcode ∨ pb0 w hf = stdKernelOpcode ∨
        pb0 w hf = 255)
    (k : (env' : PackEnv) → (w' : ByteArray) → (pcByte' : USize) →
      (hi' mem' : ByteArray) → (bank' : CallBank) →
      (inv' : PackLoopInv env' w' pcByte' hi' mem' bank') →
      PackLoopLt ⟨env', w', pcByte', hi', mem', bank', inv'⟩
        ⟨env, w, pcByte, hi, mem, bank, inv⟩ →
      List UInt64 × ByteArray) :
    (∃ (rs : List UInt64) (mem' : ByteArray),
      PackStepSpec P pcByte hi mem bank (.done rs mem') ∧
      stepPackLimbDispatchK env w pcByte hi mem bank inv hOpEx k = (rs, mem')) ∨
    (∃ (pcByte' : USize) (hi' mem' : ByteArray) (bank' : CallBank)
      (inv' : PackLoopInv env w pcByte' hi' mem' bank')
      (hlt : PackLoopLt ⟨env, w, pcByte', hi', mem', bank', inv'⟩
        ⟨env, w, pcByte, hi, mem, bank, inv⟩),
      PackStepSpec P pcByte hi mem bank (.next pcByte' hi' mem' bank') ∧
      stepPackLimbDispatchK env w pcByte hi mem bank inv hOpEx k =
        k env w pcByte' hi' mem' bank' inv' hlt) := by
  unfold stepPackLimbDispatchK; dsimp only
  split
  · next hStd =>
    exact stepPackLimbStdK_spec hchk env henv w hw pcByte hi mem bank hpB inv ⟨hOpEx.1, hStd⟩ k
  · split
    · next hCold =>
      exact stepPackStdCold255K_spec hchk env henv w hw pcByte hi mem bank hpB inv
        ⟨hOpEx.1, hCold⟩ k
    · split
      · next hLimb =>
        exact stepPackLimbK_spec hchk env henv w hw pcByte hi mem bank hpB inv ⟨hOpEx.1, hLimb⟩ k
      · exact stepPackNatDivK_spec hchk env henv w hw pcByte hi mem bank hpB inv _ k

/-- Fuel-free proof-carrying packed VM loop (strictly `6` runtime C args: `env`, `w`, `pcByte`,
`hi`, `mem`, `bank`, with `P`/`pp` hidden in `PackLoopInv`). Terminates well-foundedly on
`PackLoopCfg` via `stepPacked_sound`, dispatching `call`/`ret` and macro-kernels (`128`, `129`,
`130`) via zero-alloc CPS tail calls. -/
@[expose] public def runPackedLoop (env : PackEnv) (w : ByteArray)
    (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (inv : PackLoopInv env w pcByte hi mem bank) : List UInt64 × ByteArray :=
  match hres : stepPacked env w pcByte hi mem bank inv with
  | .done rs mem' => (rs, mem')
  | .next pcByte' hi' mem' bank' =>
    have hn' := packLoopInv_step_next inv (congrArg CallBank.dirtyOk (stepPacked_bank_eq hres))
      fun P pp hchk henv hw hpB hdir => by
      have hso := stepPacked_sound P pp hchk env henv w hw pcByte hi mem bank hpB hdir inv
      rw [hres] at hso; exact hso
    runPackedLoop env w pcByte' hi' mem' bank' hn'.1
  | .doCall =>
    have hOp : ∃ hf : pcByte.toNat + 8 ≤ w.size, pb0 w hf = 70 := by
      obtain ⟨P, pp, hchk, henv, hw, hpB, hdir⟩ := inv
      have hso := stepPacked_sound P pp hchk env henv w hw pcByte hi mem bank hpB hdir
        ⟨P, pp, hchk, henv, hw, hpB, hdir⟩
      rw [hres] at hso; exact hso
    CallBank.execCallK env w pcByte hi mem bank inv hOp
      fun env' w' pcByte' hi' mem' bank' inv' _hlt =>
        runPackedLoop env' w' pcByte' hi' mem' bank' inv'
  | .doRet =>
    have hOp : ∃ hf : pcByte.toNat + 8 ≤ w.size, pb0 w hf = 68 := by
      obtain ⟨P, pp, hchk, henv, hw, hpB, hdir⟩ := inv
      have hso := stepPacked_sound P pp hchk env henv w hw pcByte hi mem bank hpB hdir
        ⟨P, pp, hchk, henv, hw, hpB, hdir⟩
      rw [hres] at hso; exact hso
    CallBank.execRetK env w pcByte hi mem bank inv hOp
      fun env' w' pcByte' hi' mem' bank' inv' _hlt =>
        runPackedLoop env' w' pcByte' hi' mem' bank' inv'
  | .doKernel =>
    have hOp : ∃ hf : pcByte.toNat + 8 ≤ w.size,
        pb0 w hf = limbOpcode ∨ pb0 w hf = natDivOpcode ∨ pb0 w hf = stdKernelOpcode ∨
          pb0 w hf = 255 := by
      obtain ⟨P, pp, hchk, henv, hw, hpB, hdir⟩ := inv
      have hso := stepPacked_sound P pp hchk env henv w hw pcByte hi mem bank hpB hdir
        ⟨P, pp, hchk, henv, hw, hpB, hdir⟩
      rw [hres] at hso; exact hso
    stepPackLimbDispatchK env w pcByte hi mem bank inv hOp
      fun env' w' pcByte' hi' mem' bank' inv' _hlt =>
        runPackedLoop env' w' pcByte' hi' mem' bank' inv'
termination_by (⟨env, w, pcByte, hi, mem, bank, inv⟩ : PackLoopCfg)
decreasing_by all_goals first | exact hn'.2 | exact _hlt

/-- Entry-time lookup finding a function `idx < fns.size` whose range covers `pc` with matching
`retCount` and frame byte capacity `fn.numSlots * 8 ≤ hiSize` (runs once at VM entry). -/
@[expose] public def findEntryFnIdx (fns : Array FnInfo) (pc : USize) (retCount : UInt16)
    (hiSize : Nat) : Nat → Option Nat
  | 0 => none
  | k + 1 =>
    match fns[k]? with
    | some fn =>
      if fn.entry.toNat ≤ pc.toNat && pc.toNat < fn.entry.toNat + fn.codeLen.toNat &&
          retCount == fn.retCount && fn.numSlots.toNat * 8 ≤ hiSize then
        some k
      else
        findEntryFnIdx fns pc retCount hiSize k
    | none => findEntryFnIdx fns pc retCount hiSize k

public theorem findEntryFnIdx_sound {fns : Array FnInfo} {pc : USize} {retCount : UInt16}
    {hiSize : Nat} : ∀ (n : Nat) {idx : Nat},
    findEntryFnIdx fns pc retCount hiSize n = some idx →
    ∃ (hidx : idx < fns.size),
      fns[idx].entry.toNat ≤ pc.toNat ∧
      pc.toNat < fns[idx].entry.toNat + fns[idx].codeLen.toNat ∧
      retCount = fns[idx].retCount ∧
      fns[idx].numSlots.toNat * 8 ≤ hiSize
  | 0, _, h => by cases h
  | k + 1, idx, h => by
    unfold findEntryFnIdx at h
    cases hk : fns[k]? with
    | none => rw [hk] at h; exact findEntryFnIdx_sound k h
    | some fn =>
      rw [hk] at h
      dsimp only at h
      split at h
      · next hcond =>
        cases h
        have hlt : k < fns.size := by
          rcases Nat.lt_or_ge k fns.size with hlt | hge
          · exact hlt
          · rw [Array.getElem?_eq_none hge] at hk; cases hk
        have hfn_eq : fns[k]'hlt = fn := by
          rw [Array.getElem?_eq_getElem hlt] at hk; exact Option.some.inj hk
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        rw [← hfn_eq] at hcond
        exact ⟨hlt, hcond.1.1.1, hcond.1.1.2, hcond.1.2, hcond.2⟩
      · exact findEntryFnIdx_sound k h

/-- Initial clean-mode `PackStateRel` for `CallBank.ofSavedFrames ... false`. -/
public theorem packStateRel_of_prefix_init {P : Prog} {s : VM.State} (h : VM.SafeHalts P s) :
    PackStateRel P s ⟨s.pc, s.hi, s.mem, CallBank.ofSavedFrames s.stk s.retCount false⟩ := by
  obtain ⟨n, hn⟩ := h
  have hstk := safeHaltsIn_stk_lt_usize P hn
  unfold PackStateRel
  have hf : ¬(CallBank.ofSavedFrames s.stk s.retCount false).dirtyOk = true := by
    simp [CallBank.ofSavedFrames]
  simp only [hf]
  exact ⟨rfl, Frame.BytePrefix.refl (VM.SafeHalts.safeStep ⟨n, hn⟩).hhi, rfl,
    by rw [CallBank.ofSavedFrames_toStack]; exact bankStackPrefix_refl hstk, rfl,
    CallBank.ofSavedFrames_ok s.stk s.retCount false hstk, rfl⟩

/-- Lift any `VM.SafeHalts` + `PackStateRel` witness to `PackHaltsByte` at `pc <<< 3`. -/
public theorem packHaltsByte_of_packStateRel {P : Prog} {s : VM.State}
    {pc : USize} {hi mem : ByteArray} {bank : CallBank}
    (h : VM.SafeHalts P s) (hsr : PackStateRel P s ⟨pc, hi, mem, bank⟩) :
    PackHaltsByte P (pc <<< 3) hi mem bank := by
  obtain ⟨n, hn⟩ := h
  exact ⟨pc, n, pack_pc_shl3_u pc, s, hn, hsr⟩

/-- Single-instruction packed decoder for `runPackedCleanLoop` (zero `superTable` reference,
zero runtime `P` use). -/
@[expose, always_inline] public def decodeCleanWord (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (pc : USize) (hpc : pc.toNat < P.code.size) : Instr :=
  have hm := (checkPacked_sound hchk).1
  have hf : (pc * 8).toNat + 8 ≤ pp.words.size := by
    rw [pack_pc_mul8_toNat hm hpc, checkMeta_words_size hm]; omega
  have hz : pp.words.size < packWordsLimit := checkMeta_words_lt hm
  match hsk : superFirstKind? (pb0 pp.words hf) with
  | some k => decodeBaseWord k pp.words (pc * 8) hf hz
  | none =>
    match hdw : decodeWord pp.words pp.consts pp.cold (pc * 8) hf hz with
    | some i => i
    | none =>
      False.elim (by
        have hns : superDescOfOp? (pb0 pp.words hf) = none := by
          cases hd : superDescOfOp? (pb0 pp.words hf) with
          | none => rfl
          | some d =>
            have heq := superFirstKind?_eq (pb0 pp.words hf)
            rw [hsk, hd] at heq; cases heq
        have hdec := decodeWord_of_checkPacked_base hchk hpc hns
        rw [hdw] at hdec; cases hdec)

public theorem decodeCleanWord_eq (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (pc : USize) (hpc : pc.toNat < P.code.size) :
    decodeCleanWord P pp hchk pc hpc = P.code.uget pc hpc := by
  have hm := (checkPacked_sound hchk).1
  have hf : (pc * 8).toNat + 8 ≤ pp.words.size := by
    rw [pack_pc_mul8_toNat hm hpc, checkMeta_words_size hm]; omega
  unfold decodeCleanWord
  dsimp only
  split
  · next k hsk =>
    have heq := superFirstKind?_eq (pb0 pp.words hf)
    rw [hsk] at heq
    cases hd : superDescOfOp? (pb0 pp.words hf) with
    | none => rw [hd] at heq; cases heq
    | some d =>
      rw [hd] at heq
      have hk : k = d.shape.firstKind := Option.some.inj heq
      subst hk
      exact decodeBaseWord_of_checkPacked hchk hpc hd
  · next hsk =>
    split
    · next i hdw =>
      have hns : superDescOfOp? (pb0 pp.words hf) = none := by
        cases hd : superDescOfOp? (pb0 pp.words hf) with
        | none => rfl
        | some d =>
          have heq := superFirstKind?_eq (pb0 pp.words hf)
          rw [hsk, hd] at heq; cases heq
      have hdec := decodeWord_of_checkPacked_base hchk hpc hns
      rw [hdw] at hdec; exact Option.some.inj hdec
    · next hdw =>
      exfalso
      have hns : superDescOfOp? (pb0 pp.words hf) = none := by
        cases hd : superDescOfOp? (pb0 pp.words hf) with
        | none => rfl
        | some d =>
          have heq := superFirstKind?_eq (pb0 pp.words hf)
          rw [hsk, hd] at heq; cases heq
      have hdec := decodeWord_of_checkPacked_base hchk hpc hns
      rw [hdw] at hdec; cases hdec

/-- Single-instruction packed stepper for `runPackedCleanLoop` (zero `superTable` reference,
zero runtime `P` use). -/
@[expose, always_inline] public def cleanStepWord (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (pc : USize) (hi mem : ByteArray) (bank : CallBank)
    (hs : BankSafe P ⟨pc, hi, mem, bank⟩) : BankOut :=
  have hm := (checkPacked_sound hchk).1
  have hfns := checkMeta_fns_eq hm
  let ins := decodeCleanWord P pp hchk pc hs.hpc
  have hinsEq : ins = P.code.uget pc hs.hpc := decodeCleanWord_eq P pp hchk pc hs.hpc
  have hinsSafe : VM.InstrSafe ⟨#[], pp.fns, #[]⟩ ⟨pc, hi, mem, bank.toStack, bank.retCount⟩ ins :=
    instrSafe_congr_fns hfns.symm (hinsEq.symm ▸ hs.hins)
  stepBankAux ⟨#[], pp.fns, #[]⟩ pp.fns rfl pc hi mem bank hs.hmem hs.hhi hs.hbank ins hinsSafe

public theorem cleanStepWord_eq (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (pc : USize) (hi mem : ByteArray) (bank : CallBank)
    (hs : BankSafe P ⟨pc, hi, mem, bank⟩) :
    cleanStepWord P pp hchk pc hi mem bank hs = stepBank P ⟨pc, hi, mem, bank⟩ hs := by
  have hm := (checkPacked_sound hchk).1
  have hfns := checkMeta_fns_eq hm
  unfold cleanStepWord
  dsimp only
  have hinsEq : decodeCleanWord P pp hchk pc hs.hpc = P.code.uget pc hs.hpc :=
    decodeCleanWord_eq P pp hchk pc hs.hpc
  rw [stepBank_of_instr_eq hs hinsEq.symm (hinsEq.symm ▸ hs.hins)]
  have hcongr := stepBankAux_congr_prog (P1 := ⟨#[], pp.fns, #[]⟩) (P2 := P)
    rfl hfns pc hi mem bank hs.hmem hs.hhi hs.hbank (decodeCleanWord P pp hchk pc hs.hpc)
    (instrSafe_congr_fns hfns.symm (hinsEq.symm ▸ hs.hins)) (hinsEq.symm ▸ hs.hins)
  have hfnEq : ∀ (fns : Array FnInfo) (hf : fns = P.fns),
      stepBankAux P fns hf pc hi mem bank hs.hmem hs.hhi hs.hbank
        (decodeCleanWord P pp hchk pc hs.hpc) (hinsEq.symm ▸ hs.hins) =
      stepBankAux P P.fns rfl pc hi mem bank hs.hmem hs.hhi hs.hbank
        (decodeCleanWord P pp hchk pc hs.hpc) (hinsEq.symm ▸ hs.hins) := by
    intro fns hf; subst hf; rfl
  exact hcongr.trans (hfnEq pp.fns hfns)

/-- Out-of-line single-instruction clean-frame fallback loop for the synthetic
`pp.dirtyOk = true ∧ (stk ≠ [] ∨ findEntryFnIdx = none)` branch of `runPackedSafe`. -/
@[expose, noinline] public def runPackedCleanLoop (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (pc : USize) (hi mem : ByteArray) (bank : CallBank)
    (hbh : BankHalts P ⟨pc, hi, mem, bank⟩) : List UInt64 × ByteArray :=
  match hres : cleanStepWord P pp hchk pc hi mem bank hbh.bankSafe with
  | .done rs mem' => (rs, mem')
  | .next pc' hi' mem' bank' =>
    have hsb : stepBank P ⟨pc, hi, mem, bank⟩ hbh.bankSafe = .next pc' hi' mem' bank' :=
      (cleanStepWord_eq P pp hchk pc hi mem bank hbh.bankSafe).symm.trans hres
    runPackedCleanLoop P pp hchk pc' hi' mem' bank' (hbh.next hsb)
termination_by (⟨⟨pc, hi, mem, bank⟩, hbh⟩ : { c : BankCfg // BankHalts P c })
decreasing_by exact hsb

/-- Fuel-free packed VM entrypoint taking `checkPacked P pp = true` and `VM.SafeHalts P s`,
matching `VM.runSafe`'s signature (zero fuel, zero heap instruction boxes). Enables unzeroed
dirty-frame `CallBank` reuse automatically whenever `pp.dirtyOk = true` and `stk = []`. -/
@[expose, inline] public def runPackedSafe (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (pc : USize) (_lo : Unit)
    (hi mem : ByteArray) (stk : List VM.SavedFrame) (retCount : UInt16)
    (h : VM.SafeHalts P ⟨pc, hi, mem, stk, retCount⟩) : List UInt64 × ByteArray :=
  let env : PackEnv := ⟨pp.fns, pp.consts, pp.cold, pp.limbs, pp.stdKernels⟩
  let pcByte : USize := pc <<< 3
  if hdir : pp.dirtyOk = true then
    match stk, h with
    | [], h0 =>
      match hfn : findEntryFnIdx pp.fns pc retCount hi.size pp.fns.size with
      | some idx =>
        have hm := (checkPacked_sound hchk).1
        have hds := checkMeta_dirtyOk_sound hm hdir
        have hgate : ProgLiveGate P :=
          ⟨hds.1, by rw [← progClosed_eq_closed P]; exact hds.2.1, hds.2.2⟩
        have hfi := findEntryFnIdx_sound pp.fns.size hfn
        have hfns_eq := checkMeta_fns_eq hm
        have hrel : PackStateRel P ⟨pc, hi, mem, [], retCount⟩
            ⟨pc, hi, mem, CallBank.initEmpty retCount true⟩ := by
          unfold PackStateRel
          have hdk : (CallBank.initEmpty retCount true).dirtyOk = true := rfl
          simp only [hdk, ↓reduceIte]
          exact ⟨hgate, LiveStateRel.of_init_empty hgate (hfns_eq ▸ hfi.1)
            (by simpa [hfns_eq] using hfi.2.1)
            (by simpa [hfns_eq] using hfi.2.2.1)
            (by simpa [hfns_eq] using hfi.2.2.2.1)
            (by simpa [hfns_eq] using hfi.2.2.2.2)
            h0.safeStep.hhi⟩
        runPackedLoop env pp.words pcByte hi mem
          (CallBank.initEmpty retCount true)
          ⟨P, pp, hchk, rfl, rfl, packHaltsByte_of_packStateRel h0 hrel, fun _ => rfl⟩
      | none =>
        runPackedCleanLoop P pp hchk pc hi mem (CallBank.ofSavedFrames [] retCount false)
          (packHaltsByte_bankHalts (checkPacked_sound hchk).1
            (packHaltsByte_of_packStateRel h0 (packStateRel_of_prefix_init h0)) |> fun hb =>
              by simpa [pack_pc_shl3_u,
                pack_pcByte_shr3 (checkPacked_sound hchk).1 h0.safeStep.hpc] using hb)
    | s0 :: rest, h0 =>
      runPackedCleanLoop P pp hchk pc hi mem (CallBank.ofSavedFrames (s0 :: rest) retCount false)
        (packHaltsByte_bankHalts (checkPacked_sound hchk).1
          (packHaltsByte_of_packStateRel h0 (packStateRel_of_prefix_init h0)) |> fun hb =>
            by simpa [pack_pc_shl3_u,
              pack_pcByte_shr3 (checkPacked_sound hchk).1 h0.safeStep.hpc] using hb)
  else
    runPackedLoop env pp.words pcByte hi mem
      (CallBank.ofSavedFrames stk retCount false)
      ⟨P, pp, hchk, rfl, rfl, packHaltsByte_of_packStateRel h (packStateRel_of_prefix_init h),
        fun hd => absurd hd hdir⟩

end LeanQbe.T.FastInterp
