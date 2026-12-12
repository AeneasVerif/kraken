/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Pack64VMStep
public import LeanQbe.T.FastInterp.Pack64VMStepSound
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
    (henv : env = mkPackEnv pp)
    {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (_hpB : PackHaltsByte P pcByte hi mem bank)
    {hf : pcByte.toNat + 8 ≤ w.size} (hOp : pb0 w hf = stdKernelOpcode)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size) (hbank : CallBankOk bank)
    (hz : w.size < packWordsLimit) (hidx : (pimm w pcByte hf hz).toNat < env.cold.size)
    (hsafe : VM.InstrSafe ⟨#[], env.fns, #[], env.callTables, #[], 0, 0⟩
      ⟨pcByte >>> 3, hi, mem, bank.toStack, bank.retCount⟩
      (env.cold[(pimm w pcByte hf hz).toNat]'hidx)) :
    PackStepSpec P pcByte hi mem bank
      (stepPackColdInv env (pcByte >>> 3) hi mem bank hmem hhi hbank
        (pimm w pcByte hf hz) hidx hsafe) := by
  have hm := (checkPacked_sound hchk).1
  have hfns : env.fns = P.fns := henv ▸ checkMeta_fns_eq hm
  have hct : env.callTables = P.callTables := henv ▸ checkMeta_callTables_eq hm
  have hfsb : env.fnStackBytes = P.fnStackBytes := henv ▸ checkMeta_fnStackBytes_eq hm
  have hro : env.roBase = P.roBase := henv ▸ checkMeta_roBase_eq hm
  refine PackStepSpec.of_packedStepRel fun pc hpcEq hc => ?_
  have hpcSame : pc = pcByte >>> 3 := by rw [hpcEq, pack_pcByte_shr3 hm hc.hpc]
  subst hpcSame
  have hdec : decodeWord w env.consts env.cold pcByte hf hz =
      some (P.code.uget (pcByte >>> 3) hc.hpc) := by
    subst henv; exact decodeBase_of_op_byte hchk hw hc.hpc hpcEq hf hOp rfl
  have hcoldEq := stepPackColdInv_eq hfns hct hfsb hro (pcByte >>> 3) hi mem bank hmem hhi hbank
    (pimm w pcByte hf hz) hidx hsafe (cast_hins (decodeWord_stdKernel_ins hOp hdec).symm hc.hins)
  exact ⟨stepBank P ⟨pcByte >>> 3, hi, mem, bank⟩ hc,
    hcoldEq.trans (stepPackCold_eq_bankOutToByte hfns hct hfsb hro hc
      (decodeWord_stdKernel_bound hOp hdec) (decodeWord_stdKernel_ins hOp hdec) _),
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
  have hsafe : VM.InstrSafe ⟨#[], env.fns, #[], env.callTables, #[], 0, 0⟩
      ⟨pcByte >>> 3, hi, mem, bank.toStack, bank.retCount⟩
      (env.cold[(pimm w pcByte hf hz).toNat]'hidx) := by
    obtain ⟨_, hdec, hins⟩ := packLoopInv_decBase inv hOp rfl
    exact cast_hins (decodeWord_stdKernel_ins hOp hdec).symm hins
  match hres : stepPackColdInv env (pcByte >>> 3) hi mem bank hmem hhi hbank
      (pimm w pcByte hf hz) hidx hsafe with
  | .done rs mem'' => (rs, mem'')
  | .next pcByte' hi'' mem'' bank' =>
    have hn' := packLoopInv_step_next inv fun P pp hchk henv hw hpB => by
      have hcs := pack_cold_stdKernel_spec hchk henv hw hpB hOp hmem hhi hbank hz hidx hsafe
      rw [hres] at hcs; exact hcs
    k env w pcByte' hi'' mem'' bank' hn'.1 hn'.2

@[expose, inline] public def stepPackStdColdKEq (env : PackEnv) (w : ByteArray)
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

@[expose, inline] public def stepPackStdOkK (env : PackEnv) (w : ByteArray)
    (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (inv : PackLoopInv env w pcByte hi mem bank)
    (hOpEx : ∃ hf : pcByte.toNat + 8 ≤ w.size, pb0 w hf = stdKernelOpcode)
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
  have hn' := packLoopInv_step_next inv fun P pp hchk henv hw hpB => by
    rcases hOk with ⟨ex, rfl, hrun⟩
    have hso := stepPackLimbStd_sound P pp hchk env henv w hw pcByte hi mem bank hpB
      hOpEx.1 hOpEx.2
    rw [← stepPackLimbStdInv_eq hchk env henv w hw pcByte hi mem bank hpB inv
      hOpEx.1 hOpEx.2] at hso
    unfold stepPackLimbStdInv at hso
    dsimp only at hso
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
  obtain ⟨P, pp, hchk, henv, hw, hpB⟩ := inv
  have hm := (checkPacked_sound hchk).1
  have hpcB := packHaltsByte_pcByte hm hpB
  have hs := packHaltsByte_bankSafe hm hpB
  have hf' : ((pcByte >>> 3) * 8).toNat + 8 ≤ pp.words.size := by rw [← hw, ← hpcB]; exact hf
  have hOp' : @pb0 pp.words ((pcByte >>> 3) * 8) hf' = stdKernelOpcode := by
    subst hw; exact (pb0_off_eq hpcB.symm hf' hf).trans hOp
  have hstd := checkPacked_stdKernel_sound hchk hs.hpc hOp'
  have h1 :
      (pfn23 w pcByte hf (packLoopInv_props ⟨P, pp, hchk, henv, hw, hpB⟩).2.2.2.1).toNat <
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
  obtain ⟨P, pp, hchk, henv, hw, hpB⟩ := inv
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
        (packLoopInv_props ⟨P, pp, hchk, henv, hw, hpB⟩).2.2.2.1).toUSize hk =
      pp.stdKernels[(pfn23 pp.words ((pcByte >>> 3) * 8) hf'
        (checkMeta_words_lt hm)).toNat]'hstd.1 := by
    subst henv; subst hw
    have hki : (pfn23 pp.words pcByte hf (checkMeta_words_lt hm)).toUSize.toNat =
        (pfn23 pp.words ((pcByte >>> 3) * 8) hf' (checkMeta_words_lt hm)).toNat := by
      simp only [UInt16.toNat_toUSize, pfn23_off_eq hpcB hf hf' (checkMeta_words_lt hm)]
    simp only [Array.uget, hki, mkPackEnv]
  rw [hfns, UInt32.toNat_toUSize, hentEq]; exact hstd.2.2.1

private theorem stepPackStdColdK_spec
    {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    (env : PackEnv) (henv : env = mkPackEnv pp)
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
  have hsafe : VM.InstrSafe ⟨#[], env.fns, #[], env.callTables, #[], 0, 0⟩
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
    (env : PackEnv) (henv : env = mkPackEnv pp)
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
    (env : PackEnv) (henv : env = mkPackEnv pp)
    (w : ByteArray) (hw : w = pp.words)
    (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (inv : PackLoopInv env w pcByte hi mem bank)
    (hOpEx : ∃ hf : pcByte.toNat + 8 ≤ w.size, pb0 w hf = stdKernelOpcode)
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
  dsimp only at hso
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
  let kCold (hi' mem' : ByteArray) (h1 : hi' = hi) (h2 : mem' = mem) :
      List UInt64 × ByteArray :=
    stepPackStdColdKEq env w pcByte hi' mem' bank h1 h2 inv hOpEx k
  let kOk (exitOffU : USize) (hi' mem' : ByteArray)
      (hOk : ∃ ex, exitOffU = USize.ofNat ex ∧
        execStdKernelHi ent.desc hi mem hp.2.1 = .ok ex hi' mem') :
      List UInt64 × ByteArray :=
    stepPackStdOkK env w pcByte hi mem bank inv hOpEx kIdxU hk rfl hfn fnEntry rfl
      exitOffU hi' mem' hOk k
  match hdesc : ent.desc with
  | .scan d =>
    if h64 : System.Platform.numBits == 64 then
      execScanKernelHiCPS d hi mem hp.2.1
        (fun exitOffU hi' mem' h =>
          kOk exitOffU hi' mem' (by
            rcases h with ⟨ex, h1, h2⟩
            exact ⟨ex, h1, by rw [hdesc]; simp only [execStdKernelHi, h64, ↓reduceIte, h2]⟩))
        (fun hi' mem' h =>
          have hEq := execScanKernelHiLin_fallback_eq h
          kCold hi' mem' hEq.1 hEq.2)
    else stepPackStdColdK env w pcByte hi mem bank inv hOpEx k
  | _ => stepPackStdColdK env w pcByte hi mem bank inv hOpEx k

/-- Zero-alloc 6-arg CPS handler for `.indirectScan (.link32U8 _)` (`kitten` propagate/flip).
Uses a flat 1-level match on borrowed `ent.desc` + `execIndirectScanLinkCPS` (`0` RC churn /
`0` re-boxing). -/
@[expose, specialize, noinline] public def stepPackStdIndLinkK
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
  have hfn := stepPackStd_hfn inv hOpEx.2 hk
  let fnEntry := (env.fns.uget ent.fnIdx.toUSize hfn).entry
  let kCold (hi' mem' : ByteArray) (h1 : hi' = hi) (h2 : mem' = mem) :
      List UInt64 × ByteArray :=
    stepPackStdColdKEq env w pcByte hi' mem' bank h1 h2 inv hOpEx k
  let kOk (exitOffU : USize) (hi' mem' : ByteArray)
      (hOk : ∃ ex, exitOffU = USize.ofNat ex ∧
        execStdKernelHi ent.desc hi mem hp.2.1 = .ok ex hi' mem') :
      List UInt64 × ByteArray :=
    stepPackStdOkK env w pcByte hi mem bank inv hOpEx kIdxU hk rfl hfn fnEntry rfl
      exitOffU hi' mem' hOk k
  match hdesc : ent.desc with
  | .indirectScan d =>
    match d with
    | .link32U8 dl =>
      execIndirectScanLinkCPS dl hi mem hp.2.1
        (fun exitOffU hi' mem' h =>
          kOk exitOffU hi' mem' (by
            rcases h with ⟨ex, h1, h2⟩
            exact ⟨ex, h1, by rw [hdesc]; simp only [execStdKernelHi, h2]⟩))
        (fun hi' mem' h =>
          have hEq := execIndirectScanHi_fallback_eq h
          kCold hi' mem' hEq.1 hEq.2)
    | _ => stepPackStdColdK env w pcByte hi mem bank inv hOpEx k
  | _ => stepPackStdColdK env w pcByte hi mem bank inv hOpEx k

/-- Zero-alloc 6-arg CPS handler for `.indirectScan` (`opcode 130`, `subop = 6`).
Uses a flat 1-level match on borrowed `ent.desc` (`0` RC churn / `0` re-boxing on immutable
`ent.desc`) and sibling-tail-calls `stepPackStdIndLinkK` for `.link32U8`. -/
@[expose, specialize, noinline] public def stepPackStdIndScanK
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
  have hfn := stepPackStd_hfn inv hOpEx.2 hk
  let fnEntry := (env.fns.uget ent.fnIdx.toUSize hfn).entry
  let kCold (hi' mem' : ByteArray) (h1 : hi' = hi) (h2 : mem' = mem) :
      List UInt64 × ByteArray :=
    stepPackStdColdKEq env w pcByte hi' mem' bank h1 h2 inv hOpEx k
  let kOk (exitOffU : USize) (hi' mem' : ByteArray)
      (hOk : ∃ ex, exitOffU = USize.ofNat ex ∧
        execStdKernelHi ent.desc hi mem hp.2.1 = .ok ex hi' mem') :
      List UInt64 × ByteArray :=
    stepPackStdOkK env w pcByte hi mem bank inv hOpEx kIdxU hk rfl hfn fnEntry rfl
      exitOffU hi' mem' hOk k
  match hdesc : ent.desc with
  | .indirectScan d =>
    match d with
    | .u32U8 d0 =>
      execIndU32U8HiCPS d0 hi mem hp.2.1
        (fun exitOffU hi' mem' h =>
          kOk exitOffU hi' mem' (by
            rcases h with ⟨ex, h1, h2⟩
            exact ⟨ex, h1, by rw [hdesc]; simp only [execStdKernelHi, execIndirectScanHi, h2]⟩))
        (fun hi' mem' h =>
          have hEq := execIndirectScanHi_fallback_eq (desc := .u32U8 d0) h
          kCold hi' mem' hEq.1 hEq.2)
    | .i32AbsScan d0 =>
      match hws : d0.watchSkip? with
      | some ws =>
        execIndWatchSkipHiCPS ws hi mem hp.2.1
          (fun exitOffU hi' mem' h =>
            kOk exitOffU hi' mem' (by
              rcases h with ⟨ex, h1, h2⟩
              exact ⟨ex, h1, by
                rw [hdesc]; simp only [execStdKernelHi, execIndirectScanHi, hws, h2]⟩))
          (fun hi' mem' h =>
            have hFb : execIndirectScanHi (.i32AbsScan d0) hi mem hp.2.1 = .fallback hi' mem' := by
              simp only [execIndirectScanHi, hws, h]
            have hEq := execIndirectScanHi_fallback_eq hFb
            kCold hi' mem' hEq.1 hEq.2)
      | none =>
        execIndI32AbsScanHiCPS d0 hi mem hp.2.1
          (fun exitOffU hi' mem' h =>
            kOk exitOffU hi' mem' (by
              rcases h with ⟨ex, h1, h2⟩
              exact ⟨ex, h1, by
                rw [hdesc]; simp only [execStdKernelHi, execIndirectScanHi, hws, h2]⟩))
          (fun hi' mem' h =>
            have hFb : execIndirectScanHi (.i32AbsScan d0) hi mem hp.2.1 = .fallback hi' mem' := by
              simp only [execIndirectScanHi, hws, h]
            have hEq := execIndirectScanHi_fallback_eq hFb
            kCold hi' mem' hEq.1 hEq.2)
    | .i32AbsClear d0 =>
      match he : d0.ext? with
      | some e =>
        execIndExtHiCPS e hi mem hp.2.1
          (fun exitOffU hi' mem' h =>
            kOk exitOffU hi' mem' (by
              rcases h with ⟨ex, h1, h2⟩
              exact ⟨ex, h1, by
                rw [hdesc]; simp only [execStdKernelHi, execIndirectScanHi, he, h2]⟩))
          (fun hi' mem' h =>
            have hFb : execIndirectScanHi (.i32AbsClear d0) hi mem hp.2.1 = .fallback hi' mem' := by
              simp only [execIndirectScanHi, he, h]
            have hEq := execIndirectScanHi_fallback_eq hFb
            kCold hi' mem' hEq.1 hEq.2)
      | none =>
        execIndI32AbsClearHiCPS d0 hi mem hp.2.1
          (fun exitOffU hi' mem' h =>
            kOk exitOffU hi' mem' (by
              rcases h with ⟨ex, h1, h2⟩
              exact ⟨ex, h1, by
                rw [hdesc]; simp only [execStdKernelHi, execIndirectScanHi, he, h2]⟩))
          (fun hi' mem' h =>
            have hFb : execIndirectScanHi (.i32AbsClear d0) hi mem hp.2.1 = .fallback hi' mem' := by
              simp only [execIndirectScanHi, he, h]
            have hEq := execIndirectScanHi_fallback_eq hFb
            kCold hi' mem' hEq.1 hEq.2)
    | .u32U32Count d0 =>
      match hwc : d0.watchCount? with
      | some wc =>
        execIndWatchCountHiCPS wc hi mem hp.2.1
          (fun exitOffU hi' mem' h =>
            kOk exitOffU hi' mem' (by
              rcases h with ⟨ex, h1, h2⟩
              exact ⟨ex, h1, by
                rw [hdesc]; simp only [execStdKernelHi, execIndirectScanHi, hwc, h2]⟩))
          (fun hi' mem' h =>
            have hFb : execIndirectScanHi (.u32U32Count d0) hi mem hp.2.1 = .fallback hi' mem' := by
              simp only [execIndirectScanHi, hwc, h]
            have hEq := execIndirectScanHi_fallback_eq hFb
            kCold hi' mem' hEq.1 hEq.2)
      | none =>
        execIndU32U32CountHiCPS d0 hi mem hp.2.1
          (fun exitOffU hi' mem' h =>
            kOk exitOffU hi' mem' (by
              rcases h with ⟨ex, h1, h2⟩
              exact ⟨ex, h1, by
                rw [hdesc]; simp only [execStdKernelHi, execIndirectScanHi, hwc, h2]⟩))
          (fun hi' mem' h =>
            have hFb : execIndirectScanHi (.u32U32Count d0) hi mem hp.2.1 = .fallback hi' mem' := by
              simp only [execIndirectScanHi, hwc, h]
            have hEq := execIndirectScanHi_fallback_eq hFb
            kCold hi' mem' hEq.1 hEq.2)
    | .link32U8 _ =>
      stepPackStdIndLinkK env w pcByte hi mem bank inv hOpEx k
  | _ => stepPackStdColdK env w pcByte hi mem bank inv hOpEx k

/-- Zero-alloc 6-arg CPS handler for `.leb128` (`opcode 130`, `subop = 3`). -/
@[expose, specialize, noinline] public def stepPackStdLeb128K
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
  have hfn := stepPackStd_hfn inv hOpEx.2 hk
  let fnEntry := (env.fns.uget ent.fnIdx.toUSize hfn).entry
  let kCold (hi' mem' : ByteArray) (h1 : hi' = hi) (h2 : mem' = mem) :
      List UInt64 × ByteArray :=
    stepPackStdColdKEq env w pcByte hi' mem' bank h1 h2 inv hOpEx k
  let kOk (exitOffU : USize) (hi' mem' : ByteArray)
      (hOk : ∃ ex, exitOffU = USize.ofNat ex ∧
        execStdKernelHi ent.desc hi mem hp.2.1 = .ok ex hi' mem') :
      List UInt64 × ByteArray :=
    stepPackStdOkK env w pcByte hi mem bank inv hOpEx kIdxU hk rfl hfn fnEntry rfl
      exitOffU hi' mem' hOk k
  match hdesc : ent.desc with
  | .leb128 d =>
    execLeb128KernelHiCPS d hi mem hp.2.1
      (fun exitOffU hi' mem' h =>
        kOk exitOffU hi' mem' (by
          rcases h with ⟨ex, h1, h2⟩
          exact ⟨d.exitOff ex, h1, by rw [hdesc]; simp only [execStdKernelHi, h2]⟩))
      (fun hi' mem' h =>
        have hEq := execLeb128KernelHiLin_fallback_eq h
        kCold hi' mem' hEq.1 hEq.2)
  | _ => stepPackStdColdK env w pcByte hi mem bank inv hOpEx k

/-- Zero-alloc 6-arg CPS handler for `.mem` (`opcode 130`, `subop = 0`). -/
@[expose, specialize, noinline] public def stepPackStdMemK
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
  have hfn := stepPackStd_hfn inv hOpEx.2 hk
  let fnEntry := (env.fns.uget ent.fnIdx.toUSize hfn).entry
  let kCold (hi' mem' : ByteArray) (h1 : hi' = hi) (h2 : mem' = mem) :
      List UInt64 × ByteArray :=
    stepPackStdColdKEq env w pcByte hi' mem' bank h1 h2 inv hOpEx k
  let kOk (exitOffU : USize) (hi' mem' : ByteArray)
      (hOk : ∃ ex, exitOffU = USize.ofNat ex ∧
        execStdKernelHi ent.desc hi mem hp.2.1 = .ok ex hi' mem') :
      List UInt64 × ByteArray :=
    stepPackStdOkK env w pcByte hi mem bank inv hOpEx kIdxU hk rfl hfn fnEntry rfl
      exitOffU hi' mem' hOk k
  match hdesc : ent.desc with
  | .mem d =>
    execMemKernelHiCPS d hi mem hp.2.1
      (fun hi' mem' h =>
        kOk (USize.ofNat d.exitOff) hi' mem'
          ⟨d.exitOff, rfl, by rw [hdesc]; simp only [execStdKernelHi, h]⟩)
      (fun hi' mem' h =>
        have hEq := execMemKernelHi_fallback_eq h
        kCold hi' mem' hEq.1 hEq.2)
  | _ => stepPackStdColdK env w pcByte hi mem bank inv hOpEx k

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
        obtain ⟨P, pp, hchk, henv, hw, hpB⟩ := inv
        have hkP : kIdxU.toNat < pp.stdKernels.size := by subst henv; exact hk
        have hdescP : (pp.stdKernels[kIdxU.toNat]'hkP).desc = .float64 op := by
          subst henv; exact hdesc
        exact float64_hstk hchk hw hpB hOpEx.1 hOpEx.2 hkP
          (by simp [kIdxU, UInt16.toNat_toUSize]) hdescP h16 hrcB)
      (fun _ => stepPackStdColdK env w pcByte hi mem bank inv hOpEx k)
      (fun rs mem' _ _ _ => (rs, mem'))
      (fun pc' hi' mem' bank' h16 hrcB hEq =>
        have hn' := packLoopInv_step_next inv fun P pp hchk henv hw hpB => by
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
  let kCold (hi' mem' : ByteArray) (h1 : hi' = hi) (h2 : mem' = mem) :
      List UInt64 × ByteArray :=
    stepPackStdColdKEq env w pcByte hi' mem' bank h1 h2 inv hOpEx k
  let kOk (exitOffU : USize) (hi' mem' : ByteArray)
      (hOk : ∃ ex, exitOffU = USize.ofNat ex ∧
        execStdKernelHi ent.desc hi mem hp.2.1 = .ok ex hi' mem') :
      List UInt64 × ByteArray :=
    stepPackStdOkK env w pcByte hi mem bank inv hOpEx kIdxU hk rfl hfn fnEntry rfl
      exitOffU hi' mem' hOk k
  match hdesc : ent.desc with
  | .addMul d =>
    execAddMulHiCPS d hi mem hp.2.1
      (fun hi' mem' h =>
        kOk (USize.ofNat d.exitOff) hi' mem'
          ⟨d.exitOff, rfl, by rw [hdesc, execStdKernelHi_addMul_eq, h]⟩)
      (fun hi' mem' h1 h2 _ => kCold hi' mem' h1 h2)
  | _ => stepPackStdColdK env w pcByte hi mem bank inv hOpEx k

/-- Zero-alloc 6-arg CPS handler for `.memSoa` (`opcode 130`, `subop = 10`: `2..4`-stream SoA
counted `memcpy` loops, `0` RC churn on `ent.desc`, `0` heap allocs). -/
@[expose, specialize, noinline] public def stepPackStdMemSoaK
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
  have hfn := stepPackStd_hfn inv hOpEx.2 hk
  let fnEntry := (env.fns.uget ent.fnIdx.toUSize hfn).entry
  let kCold (hi' mem' : ByteArray) (h1 : hi' = hi) (h2 : mem' = mem) :
      List UInt64 × ByteArray :=
    stepPackStdColdKEq env w pcByte hi' mem' bank h1 h2 inv hOpEx k
  let kOk (exitOffU : USize) (hi' mem' : ByteArray)
      (hOk : ∃ ex, exitOffU = USize.ofNat ex ∧
        execStdKernelHi ent.desc hi mem hp.2.1 = .ok ex hi' mem') :
      List UInt64 × ByteArray :=
    stepPackStdOkK env w pcByte hi mem bank inv hOpEx kIdxU hk rfl hfn fnEntry rfl
      exitOffU hi' mem' hOk k
  match hdesc : ent.desc with
  | .memSoa d =>
    execMemSoaHiCPS d hi mem hp.2.1
      (fun hi' mem' h =>
        kOk (USize.ofNat d.exitOff) hi' mem'
          ⟨d.exitOff, rfl, by rw [hdesc]; simp only [execStdKernelHi, h]⟩)
      (fun hi' mem' h =>
        have hEq := execMemSoaHi_fallback_eq h
        kCold hi' mem' hEq.1 hEq.2)
  | _ => stepPackStdColdK env w pcByte hi mem bank inv hOpEx k

/-- Zero-alloc 6-arg CPS handler for `.sortShift`, `.limbAdd`, and `.memBit`. -/
@[expose, specialize, noinline] public def stepPackStdMiscK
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
  have hfn := stepPackStd_hfn inv hOpEx.2 hk
  let fnEntry := (env.fns.uget ent.fnIdx.toUSize hfn).entry
  let kCold (hi' mem' : ByteArray) (h1 : hi' = hi) (h2 : mem' = mem) :
      List UInt64 × ByteArray :=
    stepPackStdColdKEq env w pcByte hi' mem' bank h1 h2 inv hOpEx k
  let kOk (exitOffU : USize) (hi' mem' : ByteArray)
      (hOk : ∃ ex, exitOffU = USize.ofNat ex ∧
        execStdKernelHi ent.desc hi mem hp.2.1 = .ok ex hi' mem') :
      List UInt64 × ByteArray :=
    stepPackStdOkK env w pcByte hi mem bank inv hOpEx kIdxU hk rfl hfn fnEntry rfl
      exitOffU hi' mem' hOk k
  match hdesc : ent.desc with
  | .sortShift d =>
    execSortShiftHiCPS d hi mem hp.2.1
      (fun hi' mem' h =>
        kOk (USize.ofNat d.exitOff) hi' mem'
          ⟨d.exitOff, rfl, by rw [hdesc]; simp only [execStdKernelHi, h]⟩)
      (fun hi' mem' h =>
        have hEq := execSortShiftHi_fallback_eq h
        kCold hi' mem' hEq.1 hEq.2)
  | .limbAdd d =>
    if h64 : System.Platform.numBits == 64 then
      match hrun : execLimbAddHi d hi mem hp.2.1 with
      | .ok _ hi' mem' =>
        kOk (USize.ofNat d.exitOff) hi' mem'
          ⟨d.exitOff, rfl, by rw [hdesc]; simp only [execStdKernelHi, h64, ↓reduceIte, hrun]⟩
      | .fallback hi' mem' =>
        have hEq := execLimbAddHi_fallback_eq hrun
        kCold hi' mem' hEq.1 hEq.2
    else stepPackStdColdK env w pcByte hi mem bank inv hOpEx k
  | .memBit d =>
    match hrun : execMemBitKernelHi d hi mem hp.2.1 with
    | .ok ex hi' mem' =>
      kOk (USize.ofNat (d.targetOff ex)) hi' mem'
        ⟨d.targetOff ex, rfl, by rw [hdesc]; simp only [execStdKernelHi, hrun]⟩
    | .fallback hi' mem' =>
      have hEq := execMemBitKernelHi_fallback_eq hrun
      kCold hi' mem' hEq.1 hEq.2
  | _ => stepPackStdColdK env w pcByte hi mem bank inv hOpEx k

/-- Zero-alloc 6-arg CPS dispatcher for `StdKernel` (`opcode 130`).
Zero-chase `pb1` byte switch sibling-tail-calling per-subop 6-arg CPS handlers (`stepPackStdMemK`,
`stepPackStdScanK`, `stepPackStdLeb128K`, `stepPackStdIndScanK`, `stepPackStdFloat64K`,
`stepPackStdAddMulK`, `stepPackStdMemSoaK`, `stepPackStdMiscK`, `stepPackStdColdK`) with `0`
`env.stdKernels` lookups in the router (`O(1)` stack depth, `0` `BankOut`/`KernelLinOut` allocs). -/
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
  match pb1 w pcByte hOpEx.1 hp.2.2.2.1 with
  | 0 => stepPackStdMemK env w pcByte hi mem bank inv hOpEx k
  | 2 => stepPackStdScanK env w pcByte hi mem bank inv hOpEx k
  | 3 => stepPackStdLeb128K env w pcByte hi mem bank inv hOpEx k
  | 6 => stepPackStdIndScanK env w pcByte hi mem bank inv hOpEx k
  | 8 => stepPackStdFloat64K env w pcByte hi mem bank inv hOpEx k
  | 9 => stepPackStdAddMulK env w pcByte hi mem bank inv hOpEx k
  | 10 => stepPackStdMemSoaK env w pcByte hi mem bank inv hOpEx k
  | 1 | 4 | 7 => stepPackStdMiscK env w pcByte hi mem bank inv hOpEx k
  | _ => stepPackStdColdK env w pcByte hi mem bank inv hOpEx k

/-- Semantic specification of `stepPackLimbStdK` (covering all 9 stdlib kernel subops including
bit-exact `.float64`, `<= std3`). -/
public theorem stepPackLimbStdK_spec
    {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    (env : PackEnv) (henv : env = mkPackEnv pp)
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
  have hIndLinkSpec :
      KPost (stepPackStdIndLinkK env w pcByte hi mem bank inv hOpEx k) := by
    unfold stepPackStdIndLinkK; dsimp only
    split
    · next d hdesc =>
      split
      · next dl hdesc =>
        change KPost (execIndirectScanHiCPS (.link32U8 dl) hi mem hp.2.1 _ _)
        rw [execIndirectScanHiCPS_eq]
        exact (hDispNat (execIndirectScanHi (.link32U8 dl) hi mem hp.2.1) _ _
          (fun ex hi' mem' hrun => pack_k_inr _ _ (hOkGoal _ _ rfl _ _ hi' mem'
            ⟨ex, rfl, by rw [hdesc]; simp only [execStdKernelHi, hrun]⟩))
          (fun hi' mem' hrun =>
            have hFb := execIndirectScanHi_fallback_eq hrun
            hColdKEq hi' mem' hFb.1 hFb.2)).1
      · exact hColdK
    · exact hColdK
  have hIndScanSpec :
      KPost (stepPackStdIndScanK env w pcByte hi mem bank inv hOpEx k) := by
    unfold stepPackStdIndScanK; dsimp only
    split
    · next d hdesc =>
      split
      · next d0 hdesc =>
        have hEq := execIndirectScanHiCPS_eq (.u32U8 d0) hi mem hp.2.1
          (fun exitOffU hi' mem' h =>
            stepPackStdOkK env w pcByte hi mem bank inv hOpEx _ (stepPackStd_hk inv hOpEx.2)
              rfl (stepPackStd_hfn inv hOpEx.2 (stepPackStd_hk inv hOpEx.2)) _ rfl exitOffU hi' mem'
              (by rcases h with ⟨ex, h1, h2⟩
                  exact ⟨ex, h1, by rw [hdesc]; simp only [execStdKernelHi, h2]⟩) k)
          (fun hi' mem' h =>
            have hFb := execIndirectScanHi_fallback_eq (desc := .u32U8 d0) h
            stepPackStdColdKEq env w pcByte hi' mem' bank hFb.1 hFb.2 inv hOpEx k)
        dsimp only [execIndirectScanHiCPS, execIndirectScanHi] at hEq
        rw [hEq]
        exact (hDispNat (execIndU32U8Hi d0 hi mem hp.2.1) _ _
          (fun ex hi' mem' hrun => pack_k_inr _ _ (hOkGoal _ _ rfl _ _ hi' mem'
            ⟨ex, rfl, by rw [hdesc]; simp only [execStdKernelHi, execIndirectScanHi, hrun]⟩))
          (fun hi' mem' hrun =>
            have hFb := execIndirectScanHi_fallback_eq (desc := .u32U8 d0) hrun
            hColdKEq hi' mem' hFb.1 hFb.2)).1
      · next d0 hdesc =>
        split
        · next ws hws =>
          rw [execIndWatchSkipHiCPS_eq]
          exact (hDispNat (execIndWatchSkipHi ws hi mem hp.2.1) _ _
            (fun ex hi' mem' hrun => pack_k_inr _ _ (hOkGoal _ _ rfl _ _ hi' mem'
              ⟨ex, rfl, by rw [hdesc]; simp only [execStdKernelHi, execIndirectScanHi, hws, hrun]⟩))
            (fun hi' mem' hrun =>
              have hFb := execIndirectScanHi_fallback_eq (desc := .i32AbsScan d0) (hhi := hp.2.1)
                (by simp only [execIndirectScanHi, hws, hrun])
              hColdKEq hi' mem' hFb.1 hFb.2)).1
        · next hws =>
          have hEq := execIndirectScanHiCPS_eq (.i32AbsScan d0) hi mem hp.2.1
            (fun exitOffU hi' mem' h =>
              stepPackStdOkK env w pcByte hi mem bank inv hOpEx _ (stepPackStd_hk inv hOpEx.2)
                rfl (stepPackStd_hfn inv hOpEx.2 (stepPackStd_hk inv hOpEx.2)) _ rfl
                exitOffU hi' mem'
                (by rcases h with ⟨ex, h1, h2⟩
                    exact ⟨ex, h1, by rw [hdesc]; simp only [execStdKernelHi, h2]⟩) k)
            (fun hi' mem' h =>
              have hFb := execIndirectScanHi_fallback_eq (desc := .i32AbsScan d0) h
              stepPackStdColdKEq env w pcByte hi' mem' bank hFb.1 hFb.2 inv hOpEx k)
          dsimp only [execIndirectScanHiCPS] at hEq
          split at hEq
          · next h => rw [hws] at h; cases h
          · rw [hEq]
            exact (hDispNat (execIndirectScanHi (.i32AbsScan d0) hi mem hp.2.1) _ _
              (fun ex hi' mem' hrun => pack_k_inr _ _ (hOkGoal _ _ rfl _ _ hi' mem'
                ⟨ex, rfl, by rw [hdesc]; simp only [execStdKernelHi, hrun]⟩))
              (fun hi' mem' hrun =>
                have hFb := execIndirectScanHi_fallback_eq hrun
                hColdKEq hi' mem' hFb.1 hFb.2)).1
      · next d0 hdesc =>
        split
        · next e he =>
          rw [execIndExtHiCPS_eq]
          exact (hDispNat (execIndExtHi e hi mem hp.2.1) _ _
            (fun ex hi' mem' hrun => pack_k_inr _ _ (hOkGoal _ _ rfl _ _ hi' mem'
              ⟨ex, rfl, by rw [hdesc]; simp only [execStdKernelHi, execIndirectScanHi, he, hrun]⟩))
            (fun hi' mem' hrun =>
              have hFb := execIndirectScanHi_fallback_eq (desc := .i32AbsClear d0) (hhi := hp.2.1)
                (by simp only [execIndirectScanHi, he, hrun])
              hColdKEq hi' mem' hFb.1 hFb.2)).1
        · next he =>
          have hEq := execIndirectScanHiCPS_eq (.i32AbsClear d0) hi mem hp.2.1
            (fun exitOffU hi' mem' h =>
              stepPackStdOkK env w pcByte hi mem bank inv hOpEx _ (stepPackStd_hk inv hOpEx.2)
                rfl (stepPackStd_hfn inv hOpEx.2 (stepPackStd_hk inv hOpEx.2)) _ rfl
                exitOffU hi' mem'
                (by rcases h with ⟨ex, h1, h2⟩
                    exact ⟨ex, h1, by rw [hdesc]; simp only [execStdKernelHi, h2]⟩) k)
            (fun hi' mem' h =>
              have hFb := execIndirectScanHi_fallback_eq (desc := .i32AbsClear d0) h
              stepPackStdColdKEq env w pcByte hi' mem' bank hFb.1 hFb.2 inv hOpEx k)
          dsimp only [execIndirectScanHiCPS] at hEq
          split at hEq
          · next h => rw [he] at h; cases h
          · rw [hEq]
            exact (hDispNat (execIndirectScanHi (.i32AbsClear d0) hi mem hp.2.1) _ _
              (fun ex hi' mem' hrun => pack_k_inr _ _ (hOkGoal _ _ rfl _ _ hi' mem'
                ⟨ex, rfl, by rw [hdesc]; simp only [execStdKernelHi, hrun]⟩))
              (fun hi' mem' hrun =>
                have hFb := execIndirectScanHi_fallback_eq hrun
                hColdKEq hi' mem' hFb.1 hFb.2)).1
      · next d0 hdesc =>
        split
        · next wc hwc =>
          rw [execIndWatchCountHiCPS_eq]
          exact (hDispNat (execIndWatchCountHi wc hi mem hp.2.1) _ _
            (fun ex hi' mem' hrun => pack_k_inr _ _ (hOkGoal _ _ rfl _ _ hi' mem'
              ⟨ex, rfl, by rw [hdesc]; simp only [execStdKernelHi, execIndirectScanHi, hwc, hrun]⟩))
            (fun hi' mem' hrun =>
              have hFb := execIndirectScanHi_fallback_eq (desc := .u32U32Count d0) (hhi := hp.2.1)
                (by simp only [execIndirectScanHi, hwc, hrun])
              hColdKEq hi' mem' hFb.1 hFb.2)).1
        · next hwc =>
          have hEq := execIndirectScanHiCPS_eq (.u32U32Count d0) hi mem hp.2.1
            (fun exitOffU hi' mem' h =>
              stepPackStdOkK env w pcByte hi mem bank inv hOpEx _ (stepPackStd_hk inv hOpEx.2)
                rfl (stepPackStd_hfn inv hOpEx.2 (stepPackStd_hk inv hOpEx.2)) _ rfl
                exitOffU hi' mem'
                (by rcases h with ⟨ex, h1, h2⟩
                    exact ⟨ex, h1, by rw [hdesc]; simp only [execStdKernelHi, h2]⟩) k)
            (fun hi' mem' h =>
              have hFb := execIndirectScanHi_fallback_eq (desc := .u32U32Count d0) h
              stepPackStdColdKEq env w pcByte hi' mem' bank hFb.1 hFb.2 inv hOpEx k)
          dsimp only [execIndirectScanHiCPS] at hEq
          split at hEq
          · next h => rw [hwc] at h; cases h
          · rw [hEq]
            exact (hDispNat (execIndirectScanHi (.u32U32Count d0) hi mem hp.2.1) _ _
              (fun ex hi' mem' hrun => pack_k_inr _ _ (hOkGoal _ _ rfl _ _ hi' mem'
                ⟨ex, rfl, by rw [hdesc]; simp only [execStdKernelHi, hrun]⟩))
              (fun hi' mem' hrun =>
                have hFb := execIndirectScanHi_fallback_eq hrun
                hColdKEq hi' mem' hFb.1 hFb.2)).1
      · exact hIndLinkSpec
    · exact hColdK
  have hMiscSpec :
      KPost (stepPackStdMiscK env w pcByte hi mem bank inv hOpEx k) := by
    unfold stepPackStdMiscK; dsimp only
    split
    · next d hdesc =>
      rw [execSortShiftHiCPS_eq]
      exact (hDispUnit (execSortShiftHi d hi mem hp.2.1) _ _
        (fun hi' mem' hrun => pack_k_inr _ _ (hOkGoal _ _ rfl _ _ hi' mem'
          ⟨d.exitOff, rfl, by rw [hdesc]; simp only [execStdKernelHi, hrun]⟩))
        (fun hi' mem' hrun =>
          have hEq := execSortShiftHi_fallback_eq hrun
          hColdKEq hi' mem' hEq.1 hEq.2)).1
    · next d hdesc =>
      split
      · next h64 =>
        split
        · next _ hi' mem' hrun =>
          exact pack_k_inr _ _ (hOkGoal _ _ rfl _ _ hi' mem' ⟨d.exitOff, rfl, by
            rw [hdesc]; simp only [execStdKernelHi, h64, ↓reduceIte, hrun]⟩)
        · next hi' mem' hrun =>
          have hEq := execLimbAddHi_fallback_eq hrun
          exact hColdKEq hi' mem' hEq.1 hEq.2
      · exact hColdK
    · next d hdesc =>
      split
      · next ex hi' mem' hrun =>
        exact pack_k_inr _ _ (hOkGoal _ _ rfl _ _ hi' mem' ⟨d.targetOff ex, rfl, by
          rw [hdesc]; simp only [execStdKernelHi, hrun]⟩)
      · next hi' mem' hrun =>
        have hEq := execMemBitKernelHi_fallback_eq hrun
        exact hColdKEq hi' mem' hEq.1 hEq.2
    · exact hColdK
  unfold stepPackLimbStdK; dsimp only
  split
  · -- subop 0: mem
    unfold stepPackStdMemK; dsimp only
    split
    · next d hdesc =>
      rw [execMemKernelHiCPS_eq]
      exact (hDispUnit (execMemKernelHi d hi mem hp.2.1) _ _
        (fun hi' mem' hrun => pack_k_inr _ _ (hOkGoal _ _ rfl _ _ hi' mem'
          ⟨d.exitOff, rfl, by rw [hdesc]; simp only [execStdKernelHi, hrun]⟩))
        (fun hi' mem' hrun =>
          have hEq := execMemKernelHi_fallback_eq hrun
          hColdKEq hi' mem' hEq.1 hEq.2)).2
    · exact hColdK
  · -- subop 2: scan
    unfold stepPackStdScanK; dsimp only
    split
    · next d hdesc =>
      split
      · next h64 =>
        rw [execScanKernelHiCPS_eq]
        exact (hDispNat (execScanKernelHiLin d hi mem hp.2.1) _ _
          (fun ex hi' mem' hrun => pack_k_inr _ _ (hOkGoal _ _ rfl _ _ hi' mem'
            ⟨ex, rfl, by rw [hdesc]; simp only [execStdKernelHi, h64, ↓reduceIte, hrun]⟩))
          (fun hi' mem' hrun =>
            have hEq := execScanKernelHiLin_fallback_eq hrun
            hColdKEq hi' mem' hEq.1 hEq.2)).2
      · exact hColdK
    · exact hColdK
  · -- subop 3: leb128
    unfold stepPackStdLeb128K; dsimp only
    split
    · next d hdesc =>
      rw [execLeb128KernelHiCPS_eq]
      exact hDispLeb d (execLeb128KernelHiLin d hi mem hp.2.1) _ _
        (fun ex hi' mem' hrun => pack_k_inr _ _ (hOkGoal _ _ rfl _ _ hi' mem'
          ⟨d.exitOff ex, rfl, by rw [hdesc]; simp only [execStdKernelHi, hrun]⟩))
        (fun hi' mem' hrun =>
          have hEq := execLeb128KernelHiLin_fallback_eq hrun
          hColdKEq hi' mem' hEq.1 hEq.2)
    · exact hColdK
  · -- subop 6: indirectScan
    exact hIndScanSpec
  · -- subop 8: float64
    exact hF64
  · -- subop 9: addMul
    unfold stepPackStdAddMulK; dsimp only
    split
    · next d hdesc =>
      rw [execAddMulHiCPS_eq]
      exact hDispAddMul (execAddMulHi d hi mem hp.2.1) _ _
        (fun hi' mem' hrun => pack_k_inr _ _ (hOkGoal _ _ rfl _ _ hi' mem'
          ⟨d.exitOff, rfl, by rw [hdesc, execStdKernelHi_addMul_eq, hrun]⟩))
        (fun _ => hColdKEq hi mem rfl rfl)
    · exact hColdK
  · -- subop 10: memSoa
    unfold stepPackStdMemSoaK; dsimp only
    split
    · next d hdesc =>
      rw [execMemSoaHiCPS_eq]
      exact (hDispUnit (execMemSoaHi d hi mem hp.2.1) _ _
        (fun hi' mem' hrun => pack_k_inr _ _ (hOkGoal _ _ rfl _ _ hi' mem'
          ⟨d.exitOff, rfl, by rw [hdesc]; simp only [execStdKernelHi, hrun]⟩))
        (fun hi' mem' hrun =>
          have hEq := execMemSoaHi_fallback_eq hrun
          hColdKEq hi' mem' hEq.1 hEq.2)).2
    · exact hColdK
  · -- subop 1: limbAdd
    exact hMiscSpec
  · -- subop 4: memBit
    exact hMiscSpec
  · -- subop 7: sortShift
    exact hMiscSpec
  · -- wildcard
    exact hColdK

/-- Zero-alloc 6-arg CPS tail-call wrapper for `StdKernel` (`opcode 130`) accepting
`pcNext = pcByte + 8` so `pcByte` stays dead across `runPackedLoop`'s flat dispatch switch. -/
@[expose, specialize, noinline] public def stepPackLimbStdKNext
    (env : PackEnv) (w : ByteArray) (pcNext : USize) (hi mem : ByteArray) (bank : CallBank)
    (inv : PackLoopInv env w (pcNext - 8) hi mem bank)
    (hOpEx : ∃ hf : (pcNext - 8).toNat + 8 ≤ w.size, pb0 w hf = stdKernelOpcode)
    (k : (env' : PackEnv) → (w' : ByteArray) → (pcByte' : USize) →
      (hi' mem' : ByteArray) → (bank' : CallBank) →
      (inv' : PackLoopInv env' w' pcByte' hi' mem' bank') →
      PackLoopLt ⟨env', w', pcByte', hi', mem', bank', inv'⟩
        ⟨env, w, pcNext - 8, hi, mem, bank, inv⟩ →
      List UInt64 × ByteArray) : List UInt64 × ByteArray :=
  stepPackLimbStdK env w (pcNext - 8) hi mem bank inv hOpEx k

public theorem stepPackLimbStdKNext_spec
    {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    (env : PackEnv) (henv : env = mkPackEnv pp)
    (w : ByteArray) (hw : w = pp.words)
    (pcNext : USize) (hi mem : ByteArray) (bank : CallBank)
    (hpB : PackHaltsByte P (pcNext - 8) hi mem bank)
    (inv : PackLoopInv env w (pcNext - 8) hi mem bank)
    (hOpEx : ∃ hf : (pcNext - 8).toNat + 8 ≤ w.size, pb0 w hf = stdKernelOpcode)
    (k : (env' : PackEnv) → (w' : ByteArray) → (pcByte' : USize) →
      (hi' mem' : ByteArray) → (bank' : CallBank) →
      (inv' : PackLoopInv env' w' pcByte' hi' mem' bank') →
      PackLoopLt ⟨env', w', pcByte', hi', mem', bank', inv'⟩
        ⟨env, w, pcNext - 8, hi, mem, bank, inv⟩ →
      List UInt64 × ByteArray) :
    (∃ (rs : List UInt64) (mem' : ByteArray),
      PackStepSpec P (pcNext - 8) hi mem bank (.done rs mem') ∧
      stepPackLimbStdKNext env w pcNext hi mem bank inv hOpEx k = (rs, mem')) ∨
    (∃ (pcByte' : USize) (hi' mem' : ByteArray) (bank' : CallBank)
      (inv' : PackLoopInv env w pcByte' hi' mem' bank')
      (hlt : PackLoopLt ⟨env, w, pcByte', hi', mem', bank', inv'⟩
        ⟨env, w, pcNext - 8, hi, mem, bank, inv⟩),
      PackStepSpec P (pcNext - 8) hi mem bank (.next pcByte' hi' mem' bank') ∧
      stepPackLimbStdKNext env w pcNext hi mem bank inv hOpEx k =
        k env w pcByte' hi' mem' bank' inv' hlt) :=
  stepPackLimbStdK_spec hchk env henv w hw (pcNext - 8) hi mem bank hpB inv hOpEx k

private theorem pack_cold_255_spec {P : Prog} {pp : PackedProg}
    (hchk : checkPacked P pp = true) {env : PackEnv}
    (henv : env = mkPackEnv pp)
    {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (_hpB : PackHaltsByte P pcByte hi mem bank)
    {hf : pcByte.toNat + 8 ≤ w.size} (hOp : pb0 w hf = 255)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size) (hbank : CallBankOk bank)
    (hz : w.size < packWordsLimit) (hidx : (pimm w pcByte hf hz).toNat < env.cold.size)
    (hsafe : VM.InstrSafe ⟨#[], env.fns, #[], env.callTables, #[], 0, 0⟩
      ⟨pcByte >>> 3, hi, mem, bank.toStack, bank.retCount⟩
      (env.cold[(pimm w pcByte hf hz).toNat]'hidx)) :
    PackStepSpec P pcByte hi mem bank
      (stepPackColdInv env (pcByte >>> 3) hi mem bank hmem hhi hbank
        (pimm w pcByte hf hz) hidx hsafe) := by
  have hm := (checkPacked_sound hchk).1
  have hfns : env.fns = P.fns := henv ▸ checkMeta_fns_eq hm
  have hct : env.callTables = P.callTables := henv ▸ checkMeta_callTables_eq hm
  have hfsb : env.fnStackBytes = P.fnStackBytes := henv ▸ checkMeta_fnStackBytes_eq hm
  have hro : env.roBase = P.roBase := henv ▸ checkMeta_roBase_eq hm
  refine PackStepSpec.of_packedStepRel fun pc hpcEq hc => ?_
  have hpcSame : pc = pcByte >>> 3 := by rw [hpcEq, pack_pcByte_shr3 hm hc.hpc]
  subst hpcSame
  have hdec : decodeWord w env.consts env.cold pcByte hf hz =
      some (P.code.uget (pcByte >>> 3) hc.hpc) := by
    subst henv; exact decodeBase_of_op_byte hchk hw hc.hpc hpcEq hf hOp rfl
  have hcoldEq := stepPackColdInv_eq hfns hct hfsb hro (pcByte >>> 3) hi mem bank hmem hhi hbank
    (pimm w pcByte hf hz) hidx hsafe (cast_hins (decodeWord_cold_ins hOp hdec).symm hc.hins)
  exact ⟨stepBank P ⟨pcByte >>> 3, hi, mem, bank⟩ hc,
    hcoldEq.trans (stepPackCold_eq_bankOutToByte hfns hct hfsb hro hc
      (decodeWord_cold_bound hOp hdec) (decodeWord_cold_ins hOp hdec) _),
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
  have hsafe : VM.InstrSafe ⟨#[], env.fns, #[], env.callTables, #[], 0, 0⟩
      ⟨pcByte >>> 3, hi, mem, bank.toStack, bank.retCount⟩
      (env.cold[(pimm w pcByte hf hz).toNat]'hidx) := by
    obtain ⟨_, hdec, hins⟩ := packLoopInv_decBase inv hOp rfl
    exact cast_hins (decodeWord_cold_ins hOp hdec).symm hins
  match hres : stepPackColdInv env (pcByte >>> 3) hi mem bank hmem hhi hbank
      (pimm w pcByte hf hz) hidx hsafe with
  | .done rs mem'' => (rs, mem'')
  | .next pcByte' hi'' mem'' bank' =>
    have hn' := packLoopInv_step_next inv fun P pp hchk henv hw hpB => by
      have hcs := pack_cold_255_spec hchk henv hw hpB hOp hmem hhi hbank hz hidx hsafe
      rw [hres] at hcs; exact hcs
    k env w pcByte' hi'' mem'' bank' hn'.1 hn'.2

public theorem stepPackStdCold255K_spec
    {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    (env : PackEnv) (henv : env = mkPackEnv pp)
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
  have hsafe : VM.InstrSafe ⟨#[], env.fns, #[], env.callTables, #[], 0, 0⟩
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

/-- Zero-alloc 6-arg CPS cold-escape tail-call wrapper for opcode `255` accepting
`pcNext = pcByte + 8` so `pcByte` stays dead across `runPackedLoop`'s flat dispatch switch. -/
@[expose, specialize, noinline] public def stepPackStdCold255KNext
    (env : PackEnv) (w : ByteArray) (pcNext : USize) (hi mem : ByteArray) (bank : CallBank)
    (inv : PackLoopInv env w (pcNext - 8) hi mem bank)
    (hOpEx : ∃ hf : (pcNext - 8).toNat + 8 ≤ w.size, pb0 w hf = 255)
    (k : (env' : PackEnv) → (w' : ByteArray) → (pcByte' : USize) →
      (hi' mem' : ByteArray) → (bank' : CallBank) →
      (inv' : PackLoopInv env' w' pcByte' hi' mem' bank') →
      PackLoopLt ⟨env', w', pcByte', hi', mem', bank', inv'⟩
        ⟨env, w, pcNext - 8, hi, mem, bank, inv⟩ →
      List UInt64 × ByteArray) : List UInt64 × ByteArray :=
  stepPackStdCold255K env w (pcNext - 8) hi mem bank inv hOpEx k

public theorem stepPackStdCold255KNext_spec
    {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    (env : PackEnv) (henv : env = mkPackEnv pp)
    (w : ByteArray) (hw : w = pp.words)
    (pcNext : USize) (hi mem : ByteArray) (bank : CallBank)
    (hpB : PackHaltsByte P (pcNext - 8) hi mem bank)
    (inv : PackLoopInv env w (pcNext - 8) hi mem bank)
    (hOpEx : ∃ hf : (pcNext - 8).toNat + 8 ≤ w.size, pb0 w hf = 255)
    (k : (env' : PackEnv) → (w' : ByteArray) → (pcByte' : USize) →
      (hi' mem' : ByteArray) → (bank' : CallBank) →
      (inv' : PackLoopInv env' w' pcByte' hi' mem' bank') →
      PackLoopLt ⟨env', w', pcByte', hi', mem', bank', inv'⟩
        ⟨env, w, pcNext - 8, hi, mem, bank, inv⟩ →
      List UInt64 × ByteArray) :
    (∃ (rs : List UInt64) (mem'' : ByteArray),
      PackStepSpec P (pcNext - 8) hi mem bank (.done rs mem'') ∧
      stepPackStdCold255KNext env w pcNext hi mem bank inv hOpEx k = (rs, mem'')) ∨
    (∃ (pcByte' : USize) (hi'' mem'' : ByteArray) (bank' : CallBank)
      (inv' : PackLoopInv env w pcByte' hi'' mem'' bank')
      (hlt : PackLoopLt ⟨env, w, pcByte', hi'', mem'', bank', inv'⟩
        ⟨env, w, pcNext - 8, hi, mem, bank, inv⟩),
      PackStepSpec P (pcNext - 8) hi mem bank (.next pcByte' hi'' mem'' bank') ∧
      stepPackStdCold255KNext env w pcNext hi mem bank inv hOpEx k =
        k env w pcByte' hi'' mem'' bank' inv' hlt) :=
  stepPackStdCold255K_spec hchk env henv w hw (pcNext - 8) hi mem bank hpB inv hOpEx k

/-- Out-of-line 6-arg cold-escape handler for opcode `255`, returning `BankOut` in-frame. -/
@[expose, noinline] public def stepPackStdCold255Direct
    (env : @& PackEnv) (w : @& ByteArray) (pcNext : USize)
    (hi mem : ByteArray) (bank : CallBank)
    (inv : PackLoopInv env w (pcNext - 8) hi mem bank)
    (hOpEx : ∃ hf : (pcNext - 8).toNat + 8 ≤ w.size, pb0 w hf = 255) : BankOut :=
  let pcByte := pcNext - 8
  have hp := packLoopInv_props inv
  have hmem : mem.size < USize.size := hp.1
  have hhi : hi.size < USize.size := hp.2.1
  have hbank : CallBankOk bank := hp.2.2.1
  have hz : w.size < packWordsLimit := hp.2.2.2.1
  have hf : pcByte.toNat + 8 ≤ w.size := hOpEx.1
  have hOp : pb0 w hf = 255 := hOpEx.2
  have hidx : (pimm w pcByte hf hz).toNat < env.cold.size :=
    let ⟨_, hdec, _⟩ := packLoopInv_decBase inv hOp rfl; decodeWord_cold_bound hOp hdec
  have hsafe : VM.InstrSafe ⟨#[], env.fns, #[], env.callTables, #[], 0, 0⟩
      ⟨pcByte >>> 3, hi, mem, bank.toStack, bank.retCount⟩
      (env.cold[(pimm w pcByte hf hz).toNat]'hidx) := by
    obtain ⟨_, hdec, hins⟩ := packLoopInv_decBase inv hOp rfl
    exact cast_hins (decodeWord_cold_ins hOp hdec).symm hins
  stepPackColdInv env (pcByte >>> 3) hi mem bank hmem hhi hbank (pimm w pcByte hf hz) hidx hsafe

public theorem stepPackStdCold255Direct_spec
    {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    (env : PackEnv) (henv : env = mkPackEnv pp)
    (w : ByteArray) (hw : w = pp.words)
    (pcNext : USize) (hi mem : ByteArray) (bank : CallBank)
    (hpB : PackHaltsByte P (pcNext - 8) hi mem bank)
    (inv : PackLoopInv env w (pcNext - 8) hi mem bank)
    (hOpEx : ∃ hf : (pcNext - 8).toNat + 8 ≤ w.size, pb0 w hf = 255) :
    PackStepSpec P (pcNext - 8) hi mem bank
      (stepPackStdCold255Direct env w pcNext hi mem bank inv hOpEx) := by
  have hp := packLoopInv_props inv
  unfold stepPackStdCold255Direct; dsimp only
  exact pack_cold_255_spec hchk henv hw hpB hOpEx.2 hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 _ _

public theorem packStepSpec_congr_pc {P : Prog} {pc1 pc2 : USize}
    {hi mem : ByteArray} {bank : CallBank} {out : BankOut}
    (h : pc1 = pc2) (hsp : PackStepSpec P pc1 hi mem bank out) :
    PackStepSpec P pc2 hi mem bank out := h ▸ hsp

/-- Inline `BankOut` continuation dispatcher used only for cold in-frame slow paths (`call`/`ret`
slow paths, `callTable` `131`, and `cold255` `255`); `op 130` stays zero-alloc CPS. -/
@[expose, inline] public def dispatchBankOut (env : PackEnv) (w : ByteArray)
    (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (inv : PackLoopInv env w pcByte hi mem bank) (out : BankOut)
    (hsp : ∀ P pp, checkPacked P pp = true → env = mkPackEnv pp → w = pp.words →
      PackHaltsByte P pcByte hi mem bank → PackStepSpec P pcByte hi mem bank out)
    (k : (pcByte' : USize) → (hi' mem' : ByteArray) → (bank' : CallBank) →
      (inv' : PackLoopInv env w pcByte' hi' mem' bank') →
      PackLoopLt ⟨env, w, pcByte', hi', mem', bank', inv'⟩
        ⟨env, w, pcByte, hi, mem, bank, inv⟩ →
      List UInt64 × ByteArray) : List UInt64 × ByteArray :=
  match out with
  | .done rs mem' => (rs, mem')
  | .next pcByte' hi' mem' bank' =>
    have hn' := packLoopInv_step_next inv fun P pp hchk henv hw hpB =>
      hsp P pp hchk henv hw hpB
    k pcByte' hi' mem' bank' hn'.1 hn'.2

/-- Fuel-free proof-carrying packed VM loop (strictly `6` runtime C args: `env`, `w`, `pcByte`,
`hi`, `mem`, `bank`, with `P`/`pp` hidden in `PackLoopInv`). Terminates well-foundedly on
`PackLoopCfg` via `stepPacked_sound`, keeping zero-RC exclusive `CallBank` `call`/`ret` fast paths
inline, dispatching `StdKernel` (`130`) via zero-alloc CPS (`stepPackLimbStdKNext`), and routing
cold slow paths (`call`/`ret` slow, `callTable` `131`, `cold255` `255`) in-frame. -/
@[expose] public def runPackedLoop (env : PackEnv) (w : ByteArray)
    (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (inv : PackLoopInv env w pcByte hi mem bank) : List UInt64 × ByteArray :=
  match hres : stepPacked env w pcByte hi mem bank inv with
  | .done rs mem' => (rs, mem')
  | .next pcByte' hi' mem' bank' =>
    have hn' := packLoopInv_step_next inv fun P pp hchk henv hw hpB => by
      have hso := stepPacked_sound P pp hchk env henv w hw pcByte hi mem bank hpB inv
      rw [hres] at hso; exact hso
    runPackedLoop env w pcByte' hi' mem' bank' hn'.1
  | .doCall pcNext =>
    have hNext : pcNext = pcByte + 8 ∧ ∃ hf : pcByte.toNat + 8 ≤ w.size, pb0 w hf = 70 := by
      obtain ⟨P, pp, hchk, henv, hw, hpB⟩ := inv
      have hso := stepPacked_sound P pp hchk env henv w hw pcByte hi mem bank hpB
        ⟨P, pp, hchk, henv, hw, hpB⟩
      rw [hres] at hso; exact hso
    have hsub : pcNext - 8 = pcByte := hNext.1 ▸ pack_pcNext_sub8 pcByte
    have hp := packLoopInv_props inv
    have hhi : hi.size < USize.size := hp.2.1
    have hbank : CallBankOk bank := hp.2.2.1
    have hz : w.size < packWordsLimit := hp.2.2.2.1
    have hf : pcByte.toNat + 8 ≤ w.size := hNext.2.1
    have hOp : pb0 w hf = 70 := hNext.2.2
    have hcall : VM.InstrSafe ⟨#[], env.fns, #[], env.callTables, #[], 0, 0⟩
        ⟨pcByte >>> 3, hi, mem, bank.toStack, bank.retCount⟩
        (.call (pimm w pcByte hf hz) (ps1 w pcByte hf hz) (ps2 w pcByte hf hz)) :=
      let ⟨_, hdec, hins⟩ := packLoopInv_decBase inv hOp rfl
      cast_hins (dec_op70 hOp hdec) hins
    have hpcB : pcByte = (pcByte >>> 3) * 8 := by
      obtain ⟨P, pp, hchk, _, _, hpB⟩ := inv
      exact packHaltsByte_pcByte (checkPacked_sound hchk).1 hpB
    have hlt32 : pcByte.toNat + 8 < 2 ^ 32 := by
      have hz' : w.size < packWordsLimit := hz
      unfold packWordsLimit at hz'; omega
    CallBank.execCallFastByteCPS env.fns env.stackActive (packLoopInv_stackActive inv)
      pcByte pcNext hNext.1 hi bank (pimm w pcByte hf hz)
      (ps1 w pcByte hf hz) (ps2 w pcByte hf hz)
      hhi hbank hpcB hlt32 hcall.1 (hcall.2 hcall.1).1 (hcall.2 hcall.1).2
      (fun frames ctl overflow depth retCount sp hEqBank =>
        have hinv0 : PackLoopInv env w (pcNext - 8) hi mem
            ⟨frames, ctl, overflow, depth, retCount, sp⟩ := by
          rw [hEqBank, hsub]; exact inv
        let out := CallBank.execCallSlowU env w pcNext hi mem
          frames ctl overflow depth retCount sp hinv0 (hsub.symm ▸ hNext.2)
        dispatchBankOut env w pcByte hi mem bank inv out
          (fun P pp hchk henv hw _ => by
            have hs := CallBank.execCallSlowU_spec hchk env henv w hw pcNext hi mem
              frames ctl overflow depth retCount sp hinv0 (hsub.symm ▸ hNext.2)
            rw [hEqBank] at hs
            exact packStepSpec_congr_pc hsub hs)
          fun pcByte' hi' mem' bank' inv' _hlt =>
            runPackedLoop env w pcByte' hi' mem' bank' inv')
      (fun pc' hi' bank' hEq =>
        have hn' := packLoopInv_step_next inv fun P pp hchk henv hw hpB => by
          have hm := (checkPacked_sound hchk).1
          have hpcB' := packHaltsByte_pcByte hm hpB
          have hfns : env.fns = P.fns := henv ▸ checkMeta_fns_eq hm
          have hfsb : env.fnStackBytes = P.fnStackBytes := henv ▸ checkMeta_fnStackBytes_eq hm
          refine PackStepSpec.of_packedStepRel fun pc hpcEq hc => ?_
          have hpcSame : pc = pcByte >>> 3 := by rw [hpcEq, pack_pcByte_shr3 hm hc.hpc]
          subst hpcSame
          refine ⟨stepBank P ⟨pcByte >>> 3, hi, mem, bank⟩ hc, ?_, PackedStepRel.one hc _ rfl⟩
          have hdec : decodeWord w env.consts env.cold pcByte hf hz =
              some (P.code.uget (pcByte >>> 3) hc.hpc) := by
            subst henv; exact decodeBase_of_op_byte hchk hw hc.hpc hpcB' hf hOp rfl
          have h := dec_op70 hOp hdec
          have hcall' := cast_hins h hc.hins
          rw [stepBank_of_instr_eq hc h hcall']
          dsimp only [bankOutToByte, stepBankAux, isCallOrRet]
          simp only [Bool.true_eq_false, ↓reduceDIte]
          have hce := execCallSp_congr_fns hfns hfsb
            (pcByte >>> 3) hi bank (pimm w pcByte hf hz) (ps1 w pcByte hf hz) (ps2 w pcByte hf hz)
            hc.hhi hc.hbank hcall.1 (hcall.2 hcall.1).1 (hcall.2 hcall.1).2
            hcall'.1 (hcall'.2 hcall'.1).1 (hcall'.2 hcall'.1).2
          have hce' := hce.symm.trans hEq
          exact (congrArg (fun r : USize × ByteArray × CallBank =>
            BankOut.next (r.1 <<< 3) r.2.1 mem r.2.2) hce').symm
        runPackedLoop env w (pc' <<< 3) hi' mem bank' hn'.1)
  | .doCallTable pcNext =>
    have hNext : pcNext = pcByte + 8 ∧
        ∃ hf : pcByte.toNat + 8 ≤ w.size, pb0 w hf = callTableOpcode := by
      obtain ⟨P, pp, hchk, henv, hw, hpB⟩ := inv
      have hso := stepPacked_sound P pp hchk env henv w hw pcByte hi mem bank hpB
        ⟨P, pp, hchk, henv, hw, hpB⟩
      rw [hres] at hso; exact hso
    have hsub : pcNext - 8 = pcByte := hNext.1 ▸ pack_pcNext_sub8 pcByte
    let out := CallBank.execCallTableDirect env w pcNext hi mem bank
      (hsub.symm ▸ inv) (hsub.symm ▸ hNext.2)
    dispatchBankOut env w pcByte hi mem bank inv out
      (fun P pp hchk henv hw _ => packStepSpec_congr_pc hsub
        (CallBank.execCallTableDirect_spec hchk env henv w hw pcNext hi mem bank
          (hsub.symm ▸ inv) (hsub.symm ▸ hNext.2)))
      fun pcByte' hi' mem' bank' inv' _hlt =>
        runPackedLoop env w pcByte' hi' mem' bank' inv'
  | .doRet pcNext =>
    have hNext : pcNext = pcByte + 8 ∧ ∃ hf : pcByte.toNat + 8 ≤ w.size, pb0 w hf = 68 := by
      obtain ⟨P, pp, hchk, henv, hw, hpB⟩ := inv
      have hso := stepPacked_sound P pp hchk env henv w hw pcByte hi mem bank hpB
        ⟨P, pp, hchk, henv, hw, hpB⟩
      rw [hres] at hso; exact hso
    have hsub : pcNext - 8 = pcByte := hNext.1 ▸ pack_pcNext_sub8 pcByte
    have hp := packLoopInv_props inv
    have hhi : hi.size < USize.size := hp.2.1
    have hbank : CallBankOk bank := hp.2.2.1
    have hz : w.size < packWordsLimit := hp.2.2.2.1
    have hf : pcByte.toNat + 8 ≤ w.size := hNext.2.1
    have hOp : pb0 w hf = 68 := hNext.2.2
    have hret : VM.InstrSafe ⟨#[], env.fns, #[], env.callTables, #[], 0, 0⟩
        ⟨pcByte >>> 3, hi, mem, bank.toStack, bank.retCount⟩
        (.ret (ps1 w pcByte hf hz)) :=
      let ⟨_, hdec, hins⟩ := packLoopInv_decBase inv hOp rfl
      cast_hins (dec_op68 hOp hdec) hins
    CallBank.execRetFastByteCPS (fns := env.fns) (fnStackBytes := env.fnStackBytes)
      (pcByte := pcByte) hi mem bank (ps1 w pcByte hf hz) hhi hbank hret.1 hret.2
      (fun frames ctl overflow depth retCount sp hEqBank =>
        have hinv0 : PackLoopInv env w (pcNext - 8) hi mem
            ⟨frames, ctl, overflow, depth, retCount, sp⟩ := by
          rw [hEqBank, hsub]; exact inv
        let out := CallBank.execRetSlowU env w pcNext hi mem
          frames ctl overflow depth retCount sp hinv0 (hsub.symm ▸ hNext.2)
        dispatchBankOut env w pcByte hi mem bank inv out
          (fun P pp hchk henv hw _ => by
            have hs := CallBank.execRetSlowU_spec hchk env henv w hw pcNext hi mem
              frames ctl overflow depth retCount sp hinv0 (hsub.symm ▸ hNext.2)
            rw [hEqBank] at hs
            exact packStepSpec_congr_pc hsub hs)
          fun pcByte' hi' mem' bank' inv' _hlt =>
            runPackedLoop env w pcByte' hi' mem' bank' inv')
      (fun pcByte' hi' mem' bank' hEx =>
        have hn' := packLoopInv_step_next inv fun P pp hchk henv hw hpB => by
          obtain ⟨pc', rfl, hEq⟩ := hEx
          have hm := (checkPacked_sound hchk).1
          have hpcB' := packHaltsByte_pcByte hm hpB
          have hfns : env.fns = P.fns := henv ▸ checkMeta_fns_eq hm
          have hfsb : env.fnStackBytes = P.fnStackBytes := henv ▸ checkMeta_fnStackBytes_eq hm
          refine PackStepSpec.of_packedStepRel fun pc hpcEq hc => ?_
          have hpcSame : pc = pcByte >>> 3 := by rw [hpcEq, pack_pcByte_shr3 hm hc.hpc]
          subst hpcSame
          refine ⟨stepBank P ⟨pcByte >>> 3, hi, mem, bank⟩ hc, ?_, PackedStepRel.one hc _ rfl⟩
          have hdec : decodeWord w env.consts env.cold pcByte hf hz =
              some (P.code.uget (pcByte >>> 3) hc.hpc) := by
            subst henv; exact decodeBase_of_op_byte hchk hw hc.hpc hpcB' hf hOp rfl
          have h := dec_op68 hOp hdec
          rw [stepBank_of_instr_eq hc h (cast_hins h hc.hins)]
          dsimp only [stepBankAux, isCallOrRet]
          simp only [Bool.true_eq_false, ↓reduceDIte]
          have hre := execRetSp_congr hfns hfsb (pcByte >>> 3) hi mem bank
            (ps1 w pcByte hf hz) hc.hhi hc.hbank hret.1 hret.1 hret.2 hret.2
          rw [← hre, hEq]; rfl
        runPackedLoop env w pcByte' hi' mem' bank' hn'.1)
  | .doKernel pcNext =>
    have hNext : pcNext = pcByte + 8 ∧
        ∃ hf : pcByte.toNat + 8 ≤ w.size, pb0 w hf = stdKernelOpcode := by
      obtain ⟨P, pp, hchk, henv, hw, hpB⟩ := inv
      have hso := stepPacked_sound P pp hchk env henv w hw pcByte hi mem bank hpB
        ⟨P, pp, hchk, henv, hw, hpB⟩
      rw [hres] at hso; exact hso
    have hsub : pcNext - 8 = pcByte := hNext.1 ▸ pack_pcNext_sub8 pcByte
    stepPackLimbStdKNext env w pcNext hi mem bank (hsub.symm ▸ inv) (hsub.symm ▸ hNext.2)
      fun env' w' pcByte' hi' mem' bank' inv' _hlt =>
        runPackedLoop env' w' pcByte' hi' mem' bank' inv'
  | .doCold pcNext =>
    have hNext : pcNext = pcByte + 8 ∧ ∃ hf : pcByte.toNat + 8 ≤ w.size, pb0 w hf = 255 := by
      obtain ⟨P, pp, hchk, henv, hw, hpB⟩ := inv
      have hso := stepPacked_sound P pp hchk env henv w hw pcByte hi mem bank hpB
        ⟨P, pp, hchk, henv, hw, hpB⟩
      rw [hres] at hso; exact hso
    have hsub : pcNext - 8 = pcByte := hNext.1 ▸ pack_pcNext_sub8 pcByte
    let out := stepPackStdCold255Direct env w pcNext hi mem bank
      (hsub.symm ▸ inv) (hsub.symm ▸ hNext.2)
    dispatchBankOut env w pcByte hi mem bank inv out
      (fun P pp hchk henv hw hpB => packStepSpec_congr_pc hsub
        (stepPackStdCold255Direct_spec hchk env henv w hw pcNext hi mem bank
          (hsub.symm ▸ hpB) (hsub.symm ▸ inv) (hsub.symm ▸ hNext.2)))
      fun pcByte' hi' mem' bank' inv' _hlt =>
        runPackedLoop env w pcByte' hi' mem' bank' inv'
termination_by (⟨env, w, pcByte, hi, mem, bank, inv⟩ : PackLoopCfg)
decreasing_by
  all_goals first
    | exact hn'.2
    | exact _hlt
    | exact packLoopLt_of_pc_eq hsub _hlt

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
  | some k =>
    if hk8 : k = .jtstC8 then
      match hdw : decCTgt pp.consts (pb2 pp.words (pc * 8) hf hz) (pimm pp.words (pc * 8) hf hz)
          (.jtst (ps1 pp.words (pc * 8) hf hz)) with
      | some i => i
      | none =>
        False.elim (by
          have heq := superFirstKind?_eq (pb0 pp.words hf)
          rw [hsk] at heq
          cases hd : superDescOfOp? (pb0 pp.words hf) with
          | none => rw [hd] at heq; cases heq
          | some d =>
            rw [hd] at heq
            have hdk : d.shape.firstKind = .jtstC8 := (Option.some.inj heq).symm.trans hk8
            have hdec := decodeJtstC8_of_checkPacked hchk hpc hd hdk
            rw [hdw] at hdec; cases hdec)
    else
      decodeBaseWord k pp.words (pc * 8) hf hz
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
      split
      · next hk8 =>
        have hdk : d.shape.firstKind = .jtstC8 := hk.symm.trans hk8
        have hdec := decodeJtstC8_of_checkPacked hchk hpc hd hdk
        split
        · next i hdw => rw [hdw] at hdec; exact Option.some.inj hdec
        · next hdw => rw [hdw] at hdec; cases hdec
      · next hk8 =>
        subst hk
        have hnc : d.shape.firstKind.usesConsts = false := by
          cases hfk : d.shape.firstKind <;> simp [hfk, BaseKind.usesConsts] at hk8 ⊢
        exact decodeBaseWord_of_checkPacked hchk hpc hd hnc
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
zero `CallBank`, zero runtime `P` use). -/
@[expose, always_inline] public def cleanStepWord (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (pc : USize) (hi mem : ByteArray)
    (stk : List VM.SavedFrame) (retCount : UInt16)
    (hs : VM.SafeStep P ⟨pc, hi, mem, stk, retCount⟩) : VM.StepOut :=
  have hm := (checkPacked_sound hchk).1
  have hfns := checkMeta_fns_eq hm
  have hct := checkMeta_callTables_eq hm
  let ins := decodeCleanWord P pp hchk pc hs.hpc
  have hinsEq : ins = P.code.uget pc hs.hpc := decodeCleanWord_eq P pp hchk pc hs.hpc
  have hinsSafe : VM.InstrSafe
      ⟨#[], pp.fns, #[], pp.callTables, pp.fnStackBytes, pp.spInit, pp.roBase⟩
      ⟨pc, hi, mem, stk, retCount⟩ ins :=
    instrSafe_congr_fns hfns.symm hct.symm (hinsEq.symm ▸ hs.hins)
  (VM.stepSafeAux ⟨#[], pp.fns, #[], pp.callTables, pp.fnStackBytes, pp.spInit, pp.roBase⟩
    pp.fns rfl pc hi mem
    ⟨stk, [], retCount, 0⟩
    hs.hmem hs.hhi (fun _ hx => by cases hx) false (fun h => Bool.noConfusion h) ins
    hinsSafe).toStepOut

private theorem vmStepSafeAux_congr_prog {P1 P2 : Prog} {fns : Array FnInfo}
    (h1 : fns = P1.fns) (h2 : fns = P2.fns)
    (hct : P1.callTables = P2.callTables)
    (hfsb : P1.fnStackBytes = P2.fnStackBytes)
    (hspi : P1.spInit = P2.spInit)
    (hro : P1.roBase = P2.roBase)
    (pc : USize) (hi mem : ByteArray) (ctl : VM.CallStk)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hpool : VM.PoolOk ctl.pool) (ins : Instr)
    (hs1 : VM.InstrSafe P1 ⟨pc, hi, mem, ctl.stk, ctl.retCount⟩ ins)
    (hs2 : VM.InstrSafe P2 ⟨pc, hi, mem, ctl.stk, ctl.retCount⟩ ins) :
    VM.stepSafeAux P1 fns h1 pc hi mem ctl hmem hhi hpool false (fun h => Bool.noConfusion h)
      ins hs1 =
    VM.stepSafeAux P2 fns h2 pc hi mem ctl hmem hhi hpool false (fun h => Bool.noConfusion h)
      ins hs2 := by
  cases ins with
  | stackAddr d off =>
    dsimp only [VM.stepSafeAux, Prog.evalSp]
    rw [← h1, ← h2, hfsb, hspi]
  | roAddr d off =>
    dsimp only [VM.stepSafeAux]
    rw [hro]
  | callTable tblIdx idxSlot argBase retBase arity retCount =>
    dsimp only [VM.stepSafeAux]
    have hcongr : ∀ (ct1 ct2 : Array (Array UInt32)) (heq : ct1 = ct2)
        (h1' : tblIdx.toNat < ct1.size) (h2' : tblIdx.toNat < ct2.size)
        (hv32_1 : (Frame.get hi idxSlot hs1.1 hhi).toNat < 2 ^ 32)
        (hv32_2 : (Frame.get hi idxSlot hs2.1 hhi).toNat < 2 ^ 32)
        (hv1 : (Frame.get hi idxSlot hs1.1 hhi).toNat < (ct1[tblIdx.toNat]'h1').size)
        (hv2 : (Frame.get hi idxSlot hs2.1 hhi).toNat < (ct2[tblIdx.toNat]'h2').size)
        (hf1 : ((ct1[tblIdx.toNat]'h1')[(Frame.get hi idxSlot hs1.1 hhi).toNat]'hv1).toNat <
          fns.size)
        (hf2 : ((ct2[tblIdx.toNat]'h2')[(Frame.get hi idxSlot hs2.1 hhi).toNat]'hv2).toNat <
          fns.size),
        let fn1 := fns[((ct1[tblIdx.toNat]'h1')[(Frame.get hi idxSlot hs1.1 hhi).toNat]'hv1).toNat]
        let fn2 := fns[((ct2[tblIdx.toNat]'h2')[(Frame.get hi idxSlot hs2.1 hhi).toNat]'hv2).toNat]
        ∀ (ha1 : Frame.SliceOk hi argBase fn1.arity)
          (ha2 : Frame.SliceOk hi argBase fn2.arity)
          (hr1 : fn1.arity.toNat ≤ fn1.numSlots.toNat)
          (hr2 : fn2.arity.toNat ≤ fn2.numSlots.toNat),
        VM.execCallTable fns ct1 pc hi mem ctl tblIdx idxSlot argBase retBase
          hhi hpool hs1.1 h1' hv32_1 hv1 hf1 ha1 hr1 =
        VM.execCallTable fns ct2 pc hi mem ctl tblIdx idxSlot argBase retBase
          hhi hpool hs2.1 h2' hv32_2 hv2 hf2 ha2 hr2 := by
      intro ct1 ct2 heq; subst heq; intros; rfl
    exact hcongr P1.callTables P2.callTables hct _ _ _ _ _ _ _ _ _ _ _ _
  | _ => first | rfl | exact False.elim hs1

public theorem cleanStepWord_eq (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (pc : USize) (hi mem : ByteArray)
    (stk : List VM.SavedFrame) (retCount : UInt16)
    (hs : VM.SafeStep P ⟨pc, hi, mem, stk, retCount⟩) :
    cleanStepWord P pp hchk pc hi mem stk retCount hs =
      VM.stepSafe P ⟨pc, hi, mem, stk, retCount⟩ hs := by
  have hm := (checkPacked_sound hchk).1
  have hfns := checkMeta_fns_eq hm
  have hct := checkMeta_callTables_eq hm
  have hfsb := checkMeta_fnStackBytes_eq hm
  have hspi := checkMeta_spInit_eq hm
  have hro := checkMeta_roBase_eq hm
  unfold cleanStepWord VM.stepSafe
  dsimp only
  have hinsEq : decodeCleanWord P pp hchk pc hs.hpc = P.code.uget pc hs.hpc :=
    decodeCleanWord_eq P pp hchk pc hs.hpc
  have hcongr := vmStepSafeAux_congr_prog
    (P1 := ⟨#[], pp.fns, #[], pp.callTables, pp.fnStackBytes, pp.spInit, pp.roBase⟩) (P2 := P)
    rfl hfns hct hfsb hspi hro pc hi mem ⟨stk, [], retCount, 0⟩ hs.hmem hs.hhi
    (fun _ hx => by cases hx) (decodeCleanWord P pp hchk pc hs.hpc)
    (instrSafe_congr_fns hfns.symm hct.symm (hinsEq.symm ▸ hs.hins)) (hinsEq.symm ▸ hs.hins)
  apply congrArg VM.LoopOut.toStepOut
  refine hcongr.trans ?_
  have hfnEq : ∀ (fns : Array FnInfo) (hf : fns = P.fns) (ins : Instr)
      (hins : ins = P.code.uget pc hs.hpc)
      (hs' : VM.InstrSafe P ⟨pc, hi, mem, stk, retCount⟩ ins),
      VM.stepSafeAux P fns hf pc hi mem ⟨stk, [], retCount, 0⟩ hs.hmem hs.hhi
        (fun _ hx => by cases hx) false (fun h => Bool.noConfusion h) ins hs' =
      VM.stepSafeAux P P.fns rfl pc hi mem ⟨stk, [], retCount, 0⟩ hs.hmem hs.hhi
        (fun _ hx => by cases hx) false (fun h => Bool.noConfusion h)
        (P.code.uget pc hs.hpc) hs.hins := by
    intro fns hf ins hins _; subst hf; subst hins; rfl
  exact hfnEq pp.fns hfns _ hinsEq _

/-- Out-of-line single-instruction fallback loop for the synthetic
`stk ≠ [] ∨ findEntryFnIdx = none` branch of `runPackedSafe` (zero `CallBank`, zero runtime `P`). -/
@[expose, noinline] public def runPackedCleanLoop (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (pc : USize) (hi mem : ByteArray)
    (stk : List VM.SavedFrame) (retCount : UInt16)
    (h : VM.SafeHalts P ⟨pc, hi, mem, stk, retCount⟩) : List UInt64 × ByteArray :=
  match hres : cleanStepWord P pp hchk pc hi mem stk retCount h.safeStep with
  | .done rs mem' => (rs, mem')
  | .next s' =>
    have hss : VM.stepSafe P ⟨pc, hi, mem, stk, retCount⟩ h.safeStep = .next s' :=
      (cleanStepWord_eq P pp hchk pc hi mem stk retCount h.safeStep).symm.trans hres
    runPackedCleanLoop P pp hchk s'.pc s'.hi s'.mem s'.stk s'.retCount (h.next hss)
termination_by (⟨⟨pc, hi, mem, stk, retCount⟩, h⟩ : { s : VM.State // VM.SafeHalts P s })
decreasing_by exact hss

private def savedFramePcs : List VM.SavedFrame → List Nat
  | [] => []
  | f :: fs => f.pc.toNat :: savedFramePcs fs

private theorem savedFramePcs_eq_map (stk : List VM.SavedFrame) :
    savedFramePcs stk = stk.map (·.pc.toNat) := by
  induction stk with
  | nil => rfl
  | cons _ _ ih => simp only [savedFramePcs, List.map_cons, ih]

/-- Compute initial guest stack pointer `sp` at VM entry (`0` when `fnStackBytes` is empty). -/
public def PackedProg.initSp (pp : PackedProg) (pc : USize) (stk : List VM.SavedFrame) : UInt64 :=
  evalSpAt pp.fns pp.fnStackBytes pp.spInit pc.toNat (savedFramePcs stk)

public theorem PackedProg.initSp_eq (pp : PackedProg) (pc : USize) (stk : List VM.SavedFrame) :
    pp.initSp pc stk =
      evalSpAt pp.fns pp.fnStackBytes pp.spInit pc.toNat (stk.map (·.pc.toNat)) := by
  unfold PackedProg.initSp; rw [savedFramePcs_eq_map]

/-- Initial `BankSpRel` for `CallBank.initEmpty` initialized from validated `pp` metadata. -/
public theorem bankSpRel_of_initEmpty {P : Prog} {pp : PackedProg}
    (hm : checkMeta P pp = true) (pc : USize) (hi mem : ByteArray) (retCount : UInt16) :
    BankSpRel P ⟨pc, hi, mem, CallBank.initEmpty retCount (pp.initSp pc [])⟩ := by
  have hfns := checkMeta_fns_eq hm
  have hfsb := checkMeta_fnStackBytes_eq hm
  have hspi := checkMeta_spInit_eq hm
  have hfd0 : flatDepth (0 : USize) = 0 := by
    unfold flatDepth; simp [callBankMaxDepth_toNat]
  rcases checkMeta_stackMeta_sound hm with hfsb0 | ⟨hwf, hcl, hsa, hcov⟩
  · refine Or.inl ⟨by simp [Prog.stackActive, stackLayoutOk, hfsb0], hfsb0, ?_,
      fun _ hk => by
        dsimp only [CallBank.initEmpty] at hk
        rw [hfd0] at hk
        exact absurd hk (Nat.not_lt_zero _)⟩
    dsimp only [CallBank.initEmpty]
    rw [PackedProg.initSp_eq, hfns, hfsb, hspi]
    simp [evalSpAt, stackLayoutOk, hfsb0]
  · refine Or.inr ⟨hwf, by rw [← progClosed_eq_closed P]; exact hcl, hsa, hcov, ?_,
      fun _ hk => by
        dsimp only [CallBank.initEmpty] at hk
        rw [hfd0] at hk
        exact absurd hk (Nat.not_lt_zero _)⟩
    change (CallBank.initEmpty retCount (pp.initSp pc [])).sp =
      P.evalSp pc.toNat
        ((CallBank.initEmpty retCount (pp.initSp pc [])).toStack.map (·.pc.toNat))
    rw [CallBank.initEmpty_toStack retCount (pp.initSp pc [])]
    dsimp only [CallBank.initEmpty]
    rw [PackedProg.initSp_eq, hfns, hfsb, hspi]
    rfl

/-- Fuel-free packed VM entrypoint taking `checkPacked P pp = true` and `VM.SafeHalts P s`,
matching `VM.runSafe`'s signature (zero fuel, zero heap instruction boxes, erased `P` preserving
6-arg `runPackedSafe___redArg` C ABI). Dispatches directly to the hot `runPackedLoop` whenever
`stk = []` and `findEntryFnIdx` locates the entry function, and falls back to `runPackedCleanLoop`
on synthetic non-entry/non-empty-stack calls. -/
@[expose, inline] public def runPackedSafe (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (pc : USize) (_lo : Unit)
    (hi mem : ByteArray) (stk : List VM.SavedFrame) (retCount : UInt16)
    (h : VM.SafeHalts P ⟨pc, hi, mem, stk, retCount⟩) : List UInt64 × ByteArray :=
  let env : PackEnv := mkPackEnv pp
  let pcByte : USize := pc <<< 3
  match stk, h with
  | [], h0 =>
    match hfn : findEntryFnIdx pp.fns pc retCount hi.size pp.fns.size with
    | some idx =>
      let sp0 := pp.initSp pc []
      have hm := (checkPacked_sound hchk).1
      have hds := checkMeta_progLiveGate hm
      have hgate : ProgLiveGate P :=
        ⟨hds.1, by rw [← progClosed_eq_closed P]; exact hds.2.1, hds.2.2⟩
      have hfi := findEntryFnIdx_sound pp.fns.size hfn
      have hfns_eq := checkMeta_fns_eq hm
      have hrel : PackStateRel P ⟨pc, hi, mem, [], retCount⟩
          ⟨pc, hi, mem, CallBank.initEmpty retCount sp0⟩ :=
        ⟨bankSpRel_of_initEmpty hm pc hi mem retCount, hgate,
          LiveStateRel.of_init_empty hgate (hfns_eq ▸ hfi.1)
            (by simpa [hfns_eq] using hfi.2.1)
            (by simpa [hfns_eq] using hfi.2.2.1)
            (by simpa [hfns_eq] using hfi.2.2.2.1)
            (by simpa [hfns_eq] using hfi.2.2.2.2)
            h0.safeStep.hhi sp0⟩
      runPackedLoop env pp.words pcByte hi mem
        (CallBank.initEmpty retCount sp0)
        ⟨P, pp, hchk, rfl, rfl, packHaltsByte_of_packStateRel h0 hrel⟩
    | none =>
      runPackedCleanLoop P pp hchk pc hi mem [] retCount h0
  | s0 :: rest, h0 =>
    runPackedCleanLoop P pp hchk pc hi mem (s0 :: rest) retCount h0

end LeanQbe.T.FastInterp
