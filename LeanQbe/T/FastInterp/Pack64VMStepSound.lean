/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Pack64VMStep
public import LeanQbe.T.FastInterp.Pack64SuperChainLemmas2
public import LeanQbe.T.FastInterp.Pack64StdKernelLemmas
public import LeanQbe.T.FastInterp.Pack64Float64Lemmas
public import LeanQbe.T.FastInterp.VM
public import LeanQbe.T.FastInterp.CallBankLiveLemmas
import LeanQbe.T.FastInterp.AVMFrameLemmas

/-!
# Fuel-Free Packed 8-Byte Bytecode VM Soundness & Loop (`Pack64VM`)

Re-exports `Pack64VMStep`, `Pack64LimbLemmas`, and `Pack64NatDivLemmas`, and proves
`stepPacked_sound`, and the fuel-free `runPackedLoop` / `runPackedSafe`
entry points over pre-scaled `pcByte = pc * 8` and single-bundle 6-arg `CallBank`
(`(env, w, pcByte, hi, mem, bank)`), supporting liveness-gated frame reuse, STLF-free `K=32`
superinstructions, and macro-kernel opcodes `128 = LimbKernel` and `129 = NatDivKernel`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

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

private theorem u64_mod32_eq_and31 (x : UInt64) : x % (32 : UInt8).toUInt64 = x &&& 31 := by
  apply UInt64.toNat.inj
  rw [UInt64.toNat_mod, UInt64.toNat_and]
  change x.toNat % 32 = x.toNat &&& (2 ^ 5 - 1)
  rw [Nat.and_two_pow_sub_one_eq_mod]

private theorem sext64_0_eq (x : UInt64) : sext64 0 x = x.toInt64 := by
  unfold sext64
  apply Int64.toBitVec.inj
  change (x.toBitVec <<< 0).sshiftRight 0 = x.toBitVec
  simp

private theorem packSext64_eq (sh : UInt8) (x : UInt64) :
    packSext64 sh x = sext64 sh x := rfl

private theorem packSext64_0_eq (x : UInt64) :
    packSext64 0 x = x.toInt64 := sext64_0_eq x

private theorem vmSext64_eq_packSext64 (sh : UInt8) (x : UInt64) :
    VM.vmSext64 sh x = packSext64 sh x := rfl

private theorem packSext8Cmp_eq (a b : UInt64) :
    packSext8Cmp a b = decide (sext64 56 b ≤ sext64 56 a) := rfl

private theorem bool_toUInt64_eq_ite (b : Bool) : b.toUInt64 = if b then 1 else 0 := by
  cases b <;> rfl

private theorem vmEvalCmp_eq_0 (sh : UInt8) (a b : UInt64) :
    VM.vmEvalCmp 0 sh a b = (a == b).toUInt64 := by
  rw [VM.vmEvalCmp_eq, evalCmp, evalCmpBool, bool_toUInt64_eq_ite]

private theorem vmEvalCmp_eq_1 (sh : UInt8) (a b : UInt64) :
    VM.vmEvalCmp 1 sh a b = (a != b).toUInt64 := by
  rw [VM.vmEvalCmp_eq, evalCmp, evalCmpBool, bool_toUInt64_eq_ite]

private theorem vmEvalCmp_eq_2 (sh : UInt8) (a b : UInt64) :
    VM.vmEvalCmp 2 sh a b = (decide (a < b)).toUInt64 := by
  rw [VM.vmEvalCmp_eq, evalCmp, evalCmpBool, bool_toUInt64_eq_ite]

private theorem vmEvalCmp_eq_3 (sh : UInt8) (a b : UInt64) :
    VM.vmEvalCmp 3 sh a b = (decide (a ≤ b)).toUInt64 := by
  rw [VM.vmEvalCmp_eq, evalCmp, evalCmpBool, bool_toUInt64_eq_ite]

private theorem vmEvalCmp_eq_4 (sh : UInt8) (a b : UInt64) :
    VM.vmEvalCmp 4 sh a b = (decide (b < a)).toUInt64 := by
  rw [VM.vmEvalCmp_eq, evalCmp, evalCmpBool, bool_toUInt64_eq_ite]

private theorem vmEvalCmp_eq_5 (sh : UInt8) (a b : UInt64) :
    VM.vmEvalCmp 5 sh a b = (decide (b ≤ a)).toUInt64 := by
  rw [VM.vmEvalCmp_eq, evalCmp, evalCmpBool, bool_toUInt64_eq_ite]

private theorem vmEvalCmp_eq_6 (sh : UInt8) (a b : UInt64) :
    VM.vmEvalCmp 6 sh a b = (decide (packSext64 sh a < packSext64 sh b)).toUInt64 := by
  rw [VM.vmEvalCmp_eq, evalCmp, evalCmpBool, packSext64_eq, packSext64_eq, bool_toUInt64_eq_ite]

private theorem vmEvalCmp_eq_7 (sh : UInt8) (a b : UInt64) :
    VM.vmEvalCmp 7 sh a b = (decide (packSext64 sh a ≤ packSext64 sh b)).toUInt64 := by
  rw [VM.vmEvalCmp_eq, evalCmp, evalCmpBool, packSext64_eq, packSext64_eq, bool_toUInt64_eq_ite]

private theorem vmEvalCmp_eq_8 (sh : UInt8) (a b : UInt64) :
    VM.vmEvalCmp 8 sh a b = (decide (packSext64 sh b < packSext64 sh a)).toUInt64 := by
  rw [VM.vmEvalCmp_eq, evalCmp, evalCmpBool, packSext64_eq, packSext64_eq, bool_toUInt64_eq_ite]

private theorem vmEvalCmp_eq_9 (sh : UInt8) (a b : UInt64) :
    VM.vmEvalCmp 9 sh a b = (decide (packSext64 sh b ≤ packSext64 sh a)).toUInt64 := by
  rw [VM.vmEvalCmp_eq, evalCmp, evalCmpBool, packSext64_eq, packSext64_eq, bool_toUInt64_eq_ite]

private theorem vmEvalCmp_eq_sge8 (a b : UInt64) :
    VM.vmEvalCmp 9 56 a b = (packSext8Cmp a b).toUInt64 := by
  rw [VM.vmEvalCmp_eq, evalCmp, evalCmpBool, packSext8Cmp_eq, bool_toUInt64_eq_ite]

private theorem vmEvalCmp_eq_sge64 (a b : UInt64) :
    VM.vmEvalCmp 9 0 a b = (decide (b.toInt64 ≤ a.toInt64)).toUInt64 := by
  rw [VM.vmEvalCmp_eq, evalCmp, evalCmpBool, sext64_0_eq, sext64_0_eq, bool_toUInt64_eq_ite]

private theorem vmEvalCmp_eq_slt64 (a b : UInt64) :
    VM.vmEvalCmp 6 0 a b = (decide (a.toInt64 < b.toInt64)).toUInt64 := by
  rw [VM.vmEvalCmp_eq, evalCmp, evalCmpBool, sext64_0_eq, sext64_0_eq, bool_toUInt64_eq_ite]

private theorem packBr_eq (w : ByteArray) (o : USize)
    (hf : o.toNat + 8 ≤ w.size) (hz : w.size < packWordsLimit)
    (pcNext : USize) (hi mem : ByteArray) (bank : CallBank) (cond : Bool) :
    packBr w o hf hz pcNext hi mem bank cond =
    PackOut.next (if cond then (pimm w o hf hz).toUSize else pcNext) hi mem bank := by
  cases cond <;> rfl

private theorem if_next_eq_next_if {p : Prop} [Decidable p]
    (pc1 pc2 : USize) (hi mem : ByteArray) (bank : CallBank) :
    (if p then PackOut.next pc1 hi mem bank else .next pc2 hi mem bank) =
    PackOut.next (if p then pc1 else pc2) hi mem bank := by
  by_cases h : p <;> simp [h]

private theorem pcByte_add8_eq_shl3 {pcByte : USize} (h : pcByte = (pcByte >>> 3) * 8) :
    pcByte + (8 : USize) = ((pcByte >>> 3) + (1 : USize)) <<< 3 := by
  conv => lhs; rw [h, ← pack_pcByte_add8_u (pcByte >>> 3)]
  rw [pack_pc_shl3_u]

private theorem imm_eq_shr3_shl3 {imm : UInt32} (hal : (imm &&& 7) = 0) :
    imm.toUSize = (imm >>> 3).toUSize <<< 3 :=
  (u32_and7_eq_zero_shr3_mul8 hal).symm.trans (pack_pc_shl3_u (imm >>> 3).toUSize).symm

private theorem br_pcByte_eq_shl3 {pcByte : USize} {imm : UInt32} (cond : Bool)
    (hpcB : pcByte = (pcByte >>> 3) * 8) (hal : (imm &&& 7) = 0) :
    (if cond then imm.toUSize else pcByte + (8 : USize)) =
    (if cond then (imm >>> 3).toUSize else (pcByte >>> 3) + (1 : USize)) <<< 3 := by
  cases cond
  · exact pcByte_add8_eq_shl3 hpcB
  · exact imm_eq_shr3_shl3 hal

private theorem br_pcByte_prop_eq_shl3 {p : Prop} [Decidable p] {pcByte : USize} {imm : UInt32}
    (hpcB : pcByte = (pcByte >>> 3) * 8) (hal : (imm &&& 7) = 0) :
    (if p then imm.toUSize else pcByte + (8 : USize)) =
    (if p then (imm >>> 3).toUSize else (pcByte >>> 3) + (1 : USize)) <<< 3 := by
  by_cases h : p
  · simp only [h, ↓reduceIte]; exact imm_eq_shr3_shl3 hal
  · simp only [h, ↓reduceIte]; exact pcByte_add8_eq_shl3 hpcB

private theorem u8_eq_iff (a b : UInt8) : (a = b) ↔ a.toNat = b.toNat :=
  ⟨congrArg UInt8.toNat, UInt8.toNat.inj⟩

private theorem br_decide_eq {P : Prop} [Decidable P] {α : Type} (t f : α) :
    (if decide P = true then t else f) = (if P then t else f) := by
  by_cases h : P <;> simp [h]

private theorem pack_single_step {P : Prog} {pp : PackedProg} (hm : checkMeta P pp = true)
    {w : ByteArray} {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hs0 : BankSafe P ⟨pcByte >>> 3, hi, mem, bank⟩) {out : PackOut}
    (h : ∀ (hc : BankSafe P ⟨pcByte >>> 3, hi, mem, bank⟩),
      out = PackOut.ofBankOut (bankOutToByte (stepBank P ⟨pcByte >>> 3, hi, mem, bank⟩ hc))) :
    PackStepOutSpec P w pcByte hi mem bank out := by
  cases out with
  | done rs mem' =>
    dsimp only [PackStepOutSpec]
    exact PackStepSpec.of_packedStepRel fun pc hpcEq hc => by
      have hpcSame : pc = pcByte >>> 3 := by rw [hpcEq, pack_pcByte_shr3 hm hc.hpc]
      subst hpcSame
      refine ⟨stepBank P ⟨pcByte >>> 3, hi, mem, bank⟩ hc, ?_, PackedStepRel.one hc _ rfl⟩
      have h0 := h hc
      cases hb : bankOutToByte (stepBank P ⟨pcByte >>> 3, hi, mem, bank⟩ hc) with
      | done r m => rw [hb] at h0; cases h0; rfl
      | next _ _ _ _ => rw [hb] at h0; cases h0
  | next pc' hi' mem' bank' =>
    dsimp only [PackStepOutSpec]
    exact PackStepSpec.of_packedStepRel fun pc hpcEq hc => by
      have hpcSame : pc = pcByte >>> 3 := by rw [hpcEq, pack_pcByte_shr3 hm hc.hpc]
      subst hpcSame
      refine ⟨stepBank P ⟨pcByte >>> 3, hi, mem, bank⟩ hc, ?_, PackedStepRel.one hc _ rfl⟩
      have h0 := h hc
      cases hb : bankOutToByte (stepBank P ⟨pcByte >>> 3, hi, mem, bank⟩ hc) with
      | done _ _ => rw [hb] at h0; cases h0
      | next _ _ _ _ => rw [hb] at h0; cases h0; rfl
  | doCall _ =>
    exfalso
    have h0 := h hs0
    cases hb : bankOutToByte (stepBank P ⟨pcByte >>> 3, hi, mem, bank⟩ hs0) <;>
      rw [hb] at h0 <;> cases h0
  | doCallTable _ =>
    exfalso
    have h0 := h hs0
    cases hb : bankOutToByte (stepBank P ⟨pcByte >>> 3, hi, mem, bank⟩ hs0) <;>
      rw [hb] at h0 <;> cases h0
  | doRet _ =>
    exfalso
    have h0 := h hs0
    cases hb : bankOutToByte (stepBank P ⟨pcByte >>> 3, hi, mem, bank⟩ hs0) <;>
      rw [hb] at h0 <;> cases h0
  | doKernel _ =>
    exfalso
    have h0 := h hs0
    cases hb : bankOutToByte (stepBank P ⟨pcByte >>> 3, hi, mem, bank⟩ hs0) <;>
      rw [hb] at h0 <;> cases h0
  | doCold _ =>
    exfalso
    have h0 := h hs0
    cases hb : bankOutToByte (stepBank P ⟨pcByte >>> 3, hi, mem, bank⟩ hs0) <;>
      rw [hb] at h0 <;> cases h0

section
local macro "pack_close" : tactic =>
  `(tactic|
    first
    | done
    | (dsimp only [PackOut.ofBankOut, bankOutToByte, BankOut.ofLoopOut, mkPackEnv,
         stepBankAux, stepBankNonCall, isCallOrRet, VM.stepSafeAux, VM.vmEvalSext, VM.vmEvalAshrI,
         packBinRR, packBinRI, packUnR, packShiftI, packPool16, packPool8Cmp,
         packSet1, packSet2, packLdPool, packLdPool16]
       simp only [pg1, pg2, pg3, pg4, pg5, ld1_and_ff, ld4_and_ffffffff,
         u64_and_allOnes_eq, u64_mod64_eq_and63, u64_mod32_eq_and31,
         vmSext64_eq_packSext64, packSext64_0_eq,
         vmEvalCmp_eq_0, vmEvalCmp_eq_1, vmEvalCmp_eq_2, vmEvalCmp_eq_3, vmEvalCmp_eq_4,
         vmEvalCmp_eq_5, vmEvalCmp_eq_sge8, vmEvalCmp_eq_sge64, vmEvalCmp_eq_slt64,
         vmEvalCmp_eq_6, vmEvalCmp_eq_7, vmEvalCmp_eq_8, vmEvalCmp_eq_9,
         packBr_eq, if_next_eq_next_if, br_decide_eq,
         Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
       try rfl))

local macro "pack_op" hm:term:max hpcB:term:max hdec:term:max : tactic =>
  `(tactic| (
    refine pack_single_step $hm (by assumption) fun hc_ => ?_
    have h_ins := $hdec
    rw [stepBank_of_instr_eq hc_ h_ins (cast_hins h_ins hc_.hins)]
    have hadd8_ := pcByte_add8_eq_shl3 $hpcB
    all_goals first | (pack_close; (try rw [hadd8_]); try rfl) | rfl))

local macro "pack_br_op" hm:term:max hpcB:term:max hdec:term:max hal:term:max : tactic =>
  `(tactic| (
    refine pack_single_step $hm (by assumption) fun hc_ => ?_
    have h_ins := $hdec
    have h_al := $hal
    rw [stepBank_of_instr_eq hc_ h_ins (cast_hins h_ins hc_.hins)]
    have hbr_ := fun c => br_pcByte_eq_shl3 c $hpcB h_al
    have hbrP_ := fun p [Decidable p] => br_pcByte_prop_eq_shl3 (p := p) $hpcB h_al
    dsimp only [PackOut.ofBankOut, bankOutToByte, BankOut.ofLoopOut,
      stepBankAux, stepBankNonCall, isCallOrRet, VM.stepSafeAux, packBrRR, packBrRI8,
      packBrPool8, packLdPool]
    try rw [packBr_eq]
    try rw [br_decide_eq]
    simp only [pg1, pg2, if_next_eq_next_if, ← hbr_, ← hbrP_,
      Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
    try rfl))

/-- Semantic specification of `CallBank.execCallK`. -/
public theorem CallBank.execCallK_spec
    {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    (env : PackEnv) (henv : env = mkPackEnv pp)
    (w : ByteArray) (hw : w = pp.words)
    (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (inv : PackLoopInv env w pcByte hi mem bank)
    (hOpEx : ∃ hf : pcByte.toNat + 8 ≤ w.size, pb0 w hf = 70)
    (k : (env' : PackEnv) → (w' : ByteArray) → (pcByte' : USize) →
      (hi' mem' : ByteArray) → (bank' : CallBank) →
      (inv' : PackLoopInv env' w' pcByte' hi' mem' bank') →
      PackLoopLt ⟨env', w', pcByte', hi', mem', bank', inv'⟩
        ⟨env, w, pcByte, hi, mem, bank, inv⟩ →
      List UInt64 × ByteArray) :
    ∃ (pcByte' : USize) (hi' : ByteArray) (bank' : CallBank)
      (inv' : PackLoopInv env w pcByte' hi' mem bank')
      (hlt : PackLoopLt ⟨env, w, pcByte', hi', mem, bank', inv'⟩
        ⟨env, w, pcByte, hi, mem, bank, inv⟩),
      PackStepSpec P pcByte hi mem bank (.next pcByte' hi' mem bank') ∧
      CallBank.execCallK env w pcByte hi mem bank inv hOpEx k =
        k env w pcByte' hi' mem bank' inv' hlt := by
  unfold CallBank.execCallK
  dsimp only
  erw [CallBank.execCallSpByteCPS_eq]
  refine ⟨_, _, _, _, _, ?_, rfl⟩
  have hm := (checkPacked_sound hchk).1
  have hfns : env.fns = P.fns := henv ▸ checkMeta_fns_eq hm
  have hfsb : env.fnStackBytes = P.fnStackBytes := henv ▸ checkMeta_fnStackBytes_eq hm
  have hp := packLoopInv_props inv
  have hz : w.size < packWordsLimit := hp.2.2.2.1
  have hf : pcByte.toNat + 8 ≤ w.size := hOpEx.1
  have hOp : pb0 w hf = 70 := hOpEx.2
  have hcall : VM.InstrSafe ⟨#[], env.fns, #[], env.callTables, #[], 0, 0⟩
      ⟨pcByte >>> 3, hi, mem, bank.toStack, bank.retCount⟩
      (.call (pimm w pcByte hf hz) (ps1 w pcByte hf hz) (ps2 w pcByte hf hz)) :=
    let ⟨_, hdec, hins⟩ := packLoopInv_decBase inv hOp rfl
    cast_hins (dec_op70 hOp hdec) hins
  refine PackStepSpec.of_packedStepRel fun pc hpcEq hc => ?_
  have hpcSame : pc = pcByte >>> 3 := by rw [hpcEq, pack_pcByte_shr3 hm hc.hpc]
  subst hpcSame
  have hpcB : pcByte = (pcByte >>> 3) * 8 := hpcEq
  refine ⟨stepBank P ⟨pcByte >>> 3, hi, mem, bank⟩ hc, ?_, PackedStepRel.one hc _ rfl⟩
  have hdec : decodeWord w env.consts env.cold pcByte hf hz =
      some (P.code.uget (pcByte >>> 3) hc.hpc) := by
    subst henv; exact decodeBase_of_op_byte hchk hw hc.hpc hpcB hf hOp rfl
  have h := dec_op70 hOp hdec
  have hcall' := cast_hins h hc.hins
  rw [stepBank_of_instr_eq hc h hcall']
  dsimp only [bankOutToByte, stepBankAux, isCallOrRet]
  simp only [Bool.true_eq_false, ↓reduceDIte]
  have hce := execCallSp_congr_fns hfns hfsb
    (pcByte >>> 3) hi bank (pimm w pcByte hf hz) (ps1 w pcByte hf hz) (ps2 w pcByte hf hz)
    hc.hhi hc.hbank hcall.1 (hcall.2 hcall.1).1 (hcall.2 hcall.1).2
    hcall'.1 (hcall'.2 hcall'.1).1 (hcall'.2 hcall'.1).2
  rw [hce]


/-- Semantic specification of `CallBank.execCallKNext`. -/
public theorem CallBank.execCallKNext_spec
    {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    (env : PackEnv) (henv : env = mkPackEnv pp)
    (w : ByteArray) (hw : w = pp.words)
    (pcNext : USize) (hi mem : ByteArray) (bank : CallBank)
    (inv : PackLoopInv env w (pcNext - 8) hi mem bank)
    (hOpEx : ∃ hf : (pcNext - 8).toNat + 8 ≤ w.size, pb0 w hf = 70)
    (k : (env' : PackEnv) → (w' : ByteArray) → (pcByte' : USize) →
      (hi' mem' : ByteArray) → (bank' : CallBank) →
      (inv' : PackLoopInv env' w' pcByte' hi' mem' bank') →
      PackLoopLt ⟨env', w', pcByte', hi', mem', bank', inv'⟩
        ⟨env, w, pcNext - 8, hi, mem, bank, inv⟩ →
      List UInt64 × ByteArray) :
    ∃ (pcByte' : USize) (hi' : ByteArray) (bank' : CallBank)
      (inv' : PackLoopInv env w pcByte' hi' mem bank')
      (hlt : PackLoopLt ⟨env, w, pcByte', hi', mem, bank', inv'⟩
        ⟨env, w, pcNext - 8, hi, mem, bank, inv⟩),
      PackStepSpec P (pcNext - 8) hi mem bank (.next pcByte' hi' mem bank') ∧
      CallBank.execCallKNext env w pcNext hi mem bank inv hOpEx k =
        k env w pcByte' hi' mem bank' inv' hlt :=
  CallBank.execCallK_spec hchk env henv w hw (pcNext - 8) hi mem bank inv hOpEx k

/-- Semantic specification of `CallBank.execCallTableK`. -/
public theorem CallBank.execCallTableK_spec
    {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    (env : PackEnv) (henv : env = mkPackEnv pp)
    (w : ByteArray) (hw : w = pp.words)
    (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (inv : PackLoopInv env w pcByte hi mem bank)
    (hOpEx : ∃ hf : pcByte.toNat + 8 ≤ w.size, pb0 w hf = callTableOpcode)
    (k : (env' : PackEnv) → (w' : ByteArray) → (pcByte' : USize) →
      (hi' mem' : ByteArray) → (bank' : CallBank) →
      (inv' : PackLoopInv env' w' pcByte' hi' mem' bank') →
      PackLoopLt ⟨env', w', pcByte', hi', mem', bank', inv'⟩
        ⟨env, w, pcByte, hi, mem, bank, inv⟩ →
      List UInt64 × ByteArray) :
    ∃ (pcByte' : USize) (hi' : ByteArray) (bank' : CallBank)
      (inv' : PackLoopInv env w pcByte' hi' mem bank')
      (hlt : PackLoopLt ⟨env, w, pcByte', hi', mem, bank', inv'⟩
        ⟨env, w, pcByte, hi, mem, bank, inv⟩),
      PackStepSpec P pcByte hi mem bank (.next pcByte' hi' mem bank') ∧
      CallBank.execCallTableK env w pcByte hi mem bank inv hOpEx k =
        k env w pcByte' hi' mem bank' inv' hlt := by
  unfold CallBank.execCallTableK
  dsimp only
  erw [CallBank.execCallSpByteCPS_eq]
  refine ⟨_, _, _, _, _, ?_, rfl⟩
  have hm := (checkPacked_sound hchk).1
  have hfns : env.fns = P.fns := henv ▸ checkMeta_fns_eq hm
  have hcts : env.callTables = P.callTables := henv ▸ checkMeta_callTables_eq hm
  have hfsb : env.fnStackBytes = P.fnStackBytes := henv ▸ checkMeta_fnStackBytes_eq hm
  have hp := packLoopInv_props inv
  have hhi : hi.size < USize.size := hp.2.1
  have hbank : CallBankOk bank := hp.2.2.1
  have hz : w.size < packWordsLimit := hp.2.2.2.1
  have hf : pcByte.toNat + 8 ≤ w.size := hOpEx.1
  have hOp : pb0 w hf = callTableOpcode := hOpEx.2
  let imm := pimm w pcByte hf hz
  let tblIdx := imm &&& 0xffff
  have hct : VM.InstrSafe ⟨#[], env.fns, #[], env.callTables, #[], 0, 0⟩
      ⟨pcByte >>> 3, hi, mem, bank.toStack, bank.retCount⟩
      (.callTable tblIdx (ps1 w pcByte hf hz) (ps2 w pcByte hf hz) (ps3 w pcByte hf hz)
        ((imm >>> 16) &&& 0xff).toUInt16 (imm >>> 24).toUInt16) :=
    let ⟨_, hdec, hins⟩ := packLoopInv_decBase inv hOp rfl
    cast_hins (dec_op131 hOp hdec) hins
  have htbl' : tblIdx.toUSize.toNat < env.callTables.size := by
    rw [VM.u32_toUSize_toNat]; exact hct.2.1
  let tbl := env.callTables.uget tblIdx.toUSize htbl'
  have htblEq : tbl = env.callTables[tblIdx.toNat]'hct.2.1 :=
    pack_uget_eq rfl (VM.u32_toUSize_toNat tblIdx) htbl' hct.2.1
  let vidx := pg1 w pcByte hf hz hi hhi hct.1
  have hv := hct.2.2 hhi hct.1 hct.2.1
  have hv32 : vidx.toNat < 2 ^ 32 := hv.1
  have hv' : vidx.toUSize.toNat < tbl.size := by
    rw [VM.u64_toUSize_toNat_of_lt hv32, htblEq]; exact hv.2.1
  let fnIdx := tbl.uget vidx.toUSize hv'
  have hfnEq : fnIdx = (env.callTables[tblIdx.toNat]'hct.2.1)[vidx.toNat]'hv.2.1 :=
    pack_uget_eq htblEq (VM.u64_toUSize_toNat_of_lt hv32) hv' hv.2.1
  have hfs := hv.2.2 hv.2.1
  have hcal := hfs.2 hfs.1
  have hfn : fnIdx.toNat < env.fns.size := by rw [hfnEq]; exact hfs.1
  have hcalEq : env.fns[fnIdx.toNat]'hfn =
      env.fns[((env.callTables[tblIdx.toNat]'hct.2.1)[vidx.toNat]'hv.2.1).toNat]'hfs.1 :=
    pack_getElem_congr rfl (congrArg UInt32.toNat hfnEq) hfn hfs.1
  refine PackStepSpec.of_packedStepRel fun pc hpcEq hc => ?_
  have hpcSame : pc = pcByte >>> 3 := by rw [hpcEq, pack_pcByte_shr3 hm hc.hpc]
  subst hpcSame
  have hpcB : pcByte = (pcByte >>> 3) * 8 := hpcEq
  refine ⟨stepBank P ⟨pcByte >>> 3, hi, mem, bank⟩ hc, ?_, PackedStepRel.one hc _ rfl⟩
  have hdec : decodeWord w env.consts env.cold pcByte hf hz =
      some (P.code.uget (pcByte >>> 3) hc.hpc) := by
    subst henv; exact decodeBase_of_op_byte hchk hw hc.hpc hpcB hf hOp rfl
  have h := dec_op131 hOp hdec
  have hct' := cast_hins h hc.hins
  rw [stepBank_of_instr_eq hc h hct']
  dsimp only [BankCfg.toState] at hct' ⊢
  rw [stepBankAux_callTable_eq]
  have hfnEqP : fnIdx =
      (P.callTables[tblIdx.toNat]'hct'.2.1)[
        (Frame.get hi (ps1 w pcByte hf hz) hct'.1 hc.hhi).toNat]'(
        hct'.2.2 hc.hhi hct'.1 hct'.2.1).2.1 :=
    hfnEq.trans (pack_getElem_congr (pack_getElem_congr hcts rfl _ _) rfl _ _)
  have hce := execCallSp_congr hfns hfsb
    (pcByte >>> 3) hi bank hfnEqP (ps2 w pcByte hf hz) (ps3 w pcByte hf hz)
    hc.hhi hc.hbank hfn (hcalEq ▸ hcal.2.2.1) (hcalEq ▸ hcal.2.2.2)
    ((hct'.2.2 hc.hhi hct'.1 hct'.2.1).2.2 _).1
    ((((hct'.2.2 hc.hhi hct'.1 hct'.2.1).2.2 _).2 _).2.2.1)
    ((((hct'.2.2 hc.hhi hct'.1 hct'.2.1).2.2 _).2 _).2.2.2)
  exact congrArg (fun r : USize × ByteArray × CallBank =>
    BankOut.next (r.1 <<< 3) r.2.1 mem r.2.2) hce

/-- Semantic specification of `CallBank.execCallTableKNext`. -/
public theorem CallBank.execCallTableKNext_spec
    {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    (env : PackEnv) (henv : env = mkPackEnv pp)
    (w : ByteArray) (hw : w = pp.words)
    (pcNext : USize) (hi mem : ByteArray) (bank : CallBank)
    (inv : PackLoopInv env w (pcNext - 8) hi mem bank)
    (hOpEx : ∃ hf : (pcNext - 8).toNat + 8 ≤ w.size, pb0 w hf = callTableOpcode)
    (k : (env' : PackEnv) → (w' : ByteArray) → (pcByte' : USize) →
      (hi' mem' : ByteArray) → (bank' : CallBank) →
      (inv' : PackLoopInv env' w' pcByte' hi' mem' bank') →
      PackLoopLt ⟨env', w', pcByte', hi', mem', bank', inv'⟩
        ⟨env, w, pcNext - 8, hi, mem, bank, inv⟩ →
      List UInt64 × ByteArray) :
    ∃ (pcByte' : USize) (hi' : ByteArray) (bank' : CallBank)
      (inv' : PackLoopInv env w pcByte' hi' mem bank')
      (hlt : PackLoopLt ⟨env, w, pcByte', hi', mem, bank', inv'⟩
        ⟨env, w, pcNext - 8, hi, mem, bank, inv⟩),
      PackStepSpec P (pcNext - 8) hi mem bank (.next pcByte' hi' mem bank') ∧
      CallBank.execCallTableKNext env w pcNext hi mem bank inv hOpEx k =
        k env w pcByte' hi' mem bank' inv' hlt :=
  CallBank.execCallTableK_spec hchk env henv w hw (pcNext - 8) hi mem bank inv hOpEx k

/-- Semantic specification of `CallBank.execRetK`. -/
public theorem CallBank.execRetK_spec
    {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    (env : PackEnv) (henv : env = mkPackEnv pp)
    (w : ByteArray) (hw : w = pp.words)
    (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (inv : PackLoopInv env w pcByte hi mem bank)
    (hOpEx : ∃ hf : pcByte.toNat + 8 ≤ w.size, pb0 w hf = 68)
    (k : (env' : PackEnv) → (w' : ByteArray) → (pcByte' : USize) →
      (hi' mem' : ByteArray) → (bank' : CallBank) →
      (inv' : PackLoopInv env' w' pcByte' hi' mem' bank') →
      PackLoopLt ⟨env', w', pcByte', hi', mem', bank', inv'⟩
        ⟨env, w, pcByte, hi, mem, bank, inv⟩ →
      List UInt64 × ByteArray) :
    (∃ (rs : List UInt64) (mem' : ByteArray),
      PackStepSpec P pcByte hi mem bank (.done rs mem') ∧
      CallBank.execRetK env w pcByte hi mem bank inv hOpEx k = (rs, mem')) ∨
    (∃ (pcByte' : USize) (hi' mem' : ByteArray) (bank' : CallBank)
      (inv' : PackLoopInv env w pcByte' hi' mem' bank')
      (hlt : PackLoopLt ⟨env, w, pcByte', hi', mem', bank', inv'⟩
        ⟨env, w, pcByte, hi, mem, bank, inv⟩),
      PackStepSpec P pcByte hi mem bank (.next pcByte' hi' mem' bank') ∧
      CallBank.execRetK env w pcByte hi mem bank inv hOpEx k =
        k env w pcByte' hi' mem' bank' inv' hlt) := by
  unfold CallBank.execRetK
  dsimp only
  erw [CallBank.execRetSpByteCPS_eq]
  have hm := (checkPacked_sound hchk).1
  have hfns : env.fns = P.fns := henv ▸ checkMeta_fns_eq hm
  have hfsb : env.fnStackBytes = P.fnStackBytes := henv ▸ checkMeta_fnStackBytes_eq hm
  have hp := packLoopInv_props inv
  have hhi : hi.size < USize.size := hp.2.1
  have hbank : CallBankOk bank := hp.2.2.1
  have hz : w.size < packWordsLimit := hp.2.2.2.1
  have hf : pcByte.toNat + 8 ≤ w.size := hOpEx.1
  have hOp : pb0 w hf = 68 := hOpEx.2
  have hret : VM.InstrSafe ⟨#[], env.fns, #[], env.callTables, #[], 0, 0⟩
      ⟨pcByte >>> 3, hi, mem, bank.toStack, bank.retCount⟩
      (.ret (ps1 w pcByte hf hz)) :=
    let ⟨_, hdec, hins⟩ := packLoopInv_decBase inv hOp rfl
    cast_hins (dec_op68 hOp hdec) hins
  have hstep : ∀ (o : BankOut)
      (ho : CallBank.execRetSp env.fns env.fnStackBytes (pcByte >>> 3) hi mem bank
        (ps1 w pcByte hf hz) hhi hbank hret.1 hret.2 = o),
      PackStepSpec P pcByte hi mem bank (bankOutToByte o) := fun o ho => by
    refine PackStepSpec.of_packedStepRel fun pc hpcEq hc => ?_
    have hpcSame : pc = pcByte >>> 3 := by rw [hpcEq, pack_pcByte_shr3 hm hc.hpc]
    subst hpcSame
    have hpcB : pcByte = (pcByte >>> 3) * 8 := hpcEq
    refine ⟨stepBank P ⟨pcByte >>> 3, hi, mem, bank⟩ hc, ?_, PackedStepRel.one hc _ rfl⟩
    have hdec : decodeWord w env.consts env.cold pcByte hf hz =
        some (P.code.uget (pcByte >>> 3) hc.hpc) := by
      subst henv; exact decodeBase_of_op_byte hchk hw hc.hpc hpcB hf hOp rfl
    have h := dec_op68 hOp hdec
    rw [stepBank_of_instr_eq hc h (cast_hins h hc.hins)]
    dsimp only [stepBankAux, isCallOrRet]
    simp only [Bool.true_eq_false, ↓reduceDIte]
    have hre := execRetSp_congr hfns hfsb (pcByte >>> 3) hi mem bank
      (ps1 w pcByte hf hz) hc.hhi hc.hbank hret.1 hret.1 hret.2 hret.2
    rw [← hre, ho]
  have hfin : ∀ (o : BankOut)
      (ho : CallBank.execRetSp env.fns env.fnStackBytes (pcByte >>> 3) hi mem bank
        (ps1 w pcByte hf hz) hhi hbank hret.1 hret.2 = o)
      (fD : (rs : List UInt64) → (mem' : ByteArray) →
        CallBank.execRetSp env.fns env.fnStackBytes (pcByte >>> 3) hi mem bank
          (ps1 w pcByte hf hz) hhi hbank hret.1 hret.2 = .done rs mem' →
        List UInt64 × ByteArray)
      (fN : (pc' : USize) → (hi' mem' : ByteArray) → (bank' : CallBank) →
        CallBank.execRetSp env.fns env.fnStackBytes (pcByte >>> 3) hi mem bank
          (ps1 w pcByte hf hz) hhi hbank hret.1 hret.2 =
          .next pc' hi' mem' bank' →
        List UInt64 × ByteArray),
      (∀ rs mem' h, fD rs mem' h = (rs, mem')) →
      (∀ pc' hi' mem' bank' h, ∃ inv' hlt,
        fN pc' hi' mem' bank' h = k env w (pc' <<< 3) hi' mem' bank' inv' hlt) →
      (∃ rs mem', PackStepSpec P pcByte hi mem bank (.done rs mem') ∧
        @BankOut.casesOn
          (fun x => CallBank.execRetSp env.fns env.fnStackBytes (pcByte >>> 3) hi mem bank
            (ps1 w pcByte hf hz) hhi hbank hret.1 hret.2 = x →
            List UInt64 × ByteArray) o fD fN ho = (rs, mem')) ∨
      (∃ pcByte' hi' mem' bank' inv' hlt,
        PackStepSpec P pcByte hi mem bank (.next pcByte' hi' mem' bank') ∧
        @BankOut.casesOn
          (fun x => CallBank.execRetSp env.fns env.fnStackBytes (pcByte >>> 3) hi mem bank
            (ps1 w pcByte hf hz) hhi hbank hret.1 hret.2 = x →
            List UInt64 × ByteArray) o fD fN ho = k env w pcByte' hi' mem' bank' inv' hlt) := by
    intro o ho fD fN hD hN
    cases o with
    | done rs mem' => exact Or.inl ⟨rs, mem', hstep _ ho, hD rs mem' ho⟩
    | next pc' hi' mem' bank' =>
      obtain ⟨inv', hlt, hEq⟩ := hN pc' hi' mem' bank' ho
      exact Or.inr ⟨pc' <<< 3, hi', mem', bank', inv', hlt, hstep _ ho, hEq⟩
  exact hfin _ rfl _ _ (fun _ _ _ => rfl) (fun _ _ _ _ _ => ⟨_, _, rfl⟩)

/-- Semantic specification of `CallBank.execRetKNext`. -/
public theorem CallBank.execRetKNext_spec
    {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    (env : PackEnv) (henv : env = mkPackEnv pp)
    (w : ByteArray) (hw : w = pp.words)
    (pcNext : USize) (hi mem : ByteArray) (bank : CallBank)
    (inv : PackLoopInv env w (pcNext - 8) hi mem bank)
    (hOpEx : ∃ hf : (pcNext - 8).toNat + 8 ≤ w.size, pb0 w hf = 68)
    (k : (env' : PackEnv) → (w' : ByteArray) → (pcByte' : USize) →
      (hi' mem' : ByteArray) → (bank' : CallBank) →
      (inv' : PackLoopInv env' w' pcByte' hi' mem' bank') →
      PackLoopLt ⟨env', w', pcByte', hi', mem', bank', inv'⟩
        ⟨env, w, pcNext - 8, hi, mem, bank, inv⟩ →
      List UInt64 × ByteArray) :
    (∃ (rs : List UInt64) (mem' : ByteArray),
      PackStepSpec P (pcNext - 8) hi mem bank (.done rs mem') ∧
      CallBank.execRetKNext env w pcNext hi mem bank inv hOpEx k = (rs, mem')) ∨
    (∃ (pcByte' : USize) (hi' mem' : ByteArray) (bank' : CallBank)
      (inv' : PackLoopInv env w pcByte' hi' mem' bank')
      (hlt : PackLoopLt ⟨env, w, pcByte', hi', mem', bank', inv'⟩
        ⟨env, w, pcNext - 8, hi, mem, bank, inv⟩),
      PackStepSpec P (pcNext - 8) hi mem bank (.next pcByte' hi' mem' bank') ∧
      CallBank.execRetKNext env w pcNext hi mem bank inv hOpEx k =
        k env w pcByte' hi' mem' bank' inv' hlt) :=
  CallBank.execRetK_spec hchk env henv w hw (pcNext - 8) hi mem bank inv hOpEx k

/-- Semantic specification of `CallBank.execCallSlowU`. -/
public theorem CallBank.execCallSlowU_spec
    {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    (env : PackEnv) (henv : env = mkPackEnv pp)
    (w : ByteArray) (hw : w = pp.words)
    (pcNext : USize) (hi mem : ByteArray)
    (frames : Array ByteArray) (ctl : ByteArray) (overflow : List VM.SavedFrame)
    (depth : USize) (retCount : UInt16) (sp : UInt64)
    (inv : PackLoopInv env w (pcNext - 8) hi mem ⟨frames, ctl, overflow, depth, retCount, sp⟩)
    (hOpEx : ∃ hf : (pcNext - 8).toNat + 8 ≤ w.size, pb0 w hf = 70) :
    PackStepSpec P (pcNext - 8) hi mem ⟨frames, ctl, overflow, depth, retCount, sp⟩
      (CallBank.execCallSlowU env w pcNext hi mem frames ctl overflow depth retCount sp
        inv hOpEx) := by
  let pcByte := pcNext - 8
  let bank : CallBank := ⟨frames, ctl, overflow, depth, retCount, sp⟩
  unfold CallBank.execCallSlowU
  dsimp only
  erw [CallBank.execCallSpByteCPS_eq]
  have hm := (checkPacked_sound hchk).1
  have hfns : env.fns = P.fns := henv ▸ checkMeta_fns_eq hm
  have hfsb : env.fnStackBytes = P.fnStackBytes := henv ▸ checkMeta_fnStackBytes_eq hm
  have hp := packLoopInv_props inv
  have hz : w.size < packWordsLimit := hp.2.2.2.1
  have hf : pcByte.toNat + 8 ≤ w.size := hOpEx.1
  have hOp : pb0 w hf = 70 := hOpEx.2
  have hcall : VM.InstrSafe ⟨#[], env.fns, #[], env.callTables, #[], 0, 0⟩
      ⟨pcByte >>> 3, hi, mem, bank.toStack, bank.retCount⟩
      (.call (pimm w pcByte hf hz) (ps1 w pcByte hf hz) (ps2 w pcByte hf hz)) :=
    let ⟨_, hdec, hins⟩ := packLoopInv_decBase inv hOp rfl
    cast_hins (dec_op70 hOp hdec) hins
  refine PackStepSpec.of_packedStepRel fun pc hpcEq hc => ?_
  have hpcSame : pc = pcByte >>> 3 := by
    dsimp only [pcByte]; rw [hpcEq, pack_pcByte_shr3 hm hc.hpc]
  subst hpcSame
  have hpcB : pcByte = (pcByte >>> 3) * 8 := hpcEq
  refine ⟨stepBank P ⟨pcByte >>> 3, hi, mem, bank⟩ hc, ?_, PackedStepRel.one hc _ rfl⟩
  have hdec : decodeWord w env.consts env.cold pcByte hf hz =
      some (P.code.uget (pcByte >>> 3) hc.hpc) := by
    subst henv; exact decodeBase_of_op_byte hchk hw hc.hpc hpcB hf hOp rfl
  have h := dec_op70 hOp hdec
  have hcall' := cast_hins h hc.hins
  rw [stepBank_of_instr_eq hc h hcall']
  dsimp only [bankOutToByte, stepBankAux, isCallOrRet]
  simp only [Bool.true_eq_false, ↓reduceDIte]
  have hce := execCallSp_congr_fns hfns hfsb
    (pcByte >>> 3) hi bank (pimm w pcByte hf hz) (ps1 w pcByte hf hz) (ps2 w pcByte hf hz)
    hc.hhi hc.hbank hcall.1 (hcall.2 hcall.1).1 (hcall.2 hcall.1).2
    hcall'.1 (hcall'.2 hcall'.1).1 (hcall'.2 hcall'.1).2
  rw [hce]

/-- Semantic specification of `CallBank.execCallTableDirect`. -/
public theorem CallBank.execCallTableDirect_spec
    {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    (env : PackEnv) (henv : env = mkPackEnv pp)
    (w : ByteArray) (hw : w = pp.words)
    (pcNext : USize) (hi mem : ByteArray) (bank : CallBank)
    (inv : PackLoopInv env w (pcNext - 8) hi mem bank)
    (hOpEx : ∃ hf : (pcNext - 8).toNat + 8 ≤ w.size, pb0 w hf = callTableOpcode) :
    PackStepSpec P (pcNext - 8) hi mem bank
      (CallBank.execCallTableDirect env w pcNext hi mem bank inv hOpEx) := by
  let pcByte := pcNext - 8
  unfold CallBank.execCallTableDirect
  dsimp only
  erw [CallBank.execCallSpByteCPS_eq]
  have hm := (checkPacked_sound hchk).1
  have hfns : env.fns = P.fns := henv ▸ checkMeta_fns_eq hm
  have hcts : env.callTables = P.callTables := henv ▸ checkMeta_callTables_eq hm
  have hfsb : env.fnStackBytes = P.fnStackBytes := henv ▸ checkMeta_fnStackBytes_eq hm
  have hp := packLoopInv_props inv
  have hhi : hi.size < USize.size := hp.2.1
  have hbank : CallBankOk bank := hp.2.2.1
  have hz : w.size < packWordsLimit := hp.2.2.2.1
  have hf : pcByte.toNat + 8 ≤ w.size := hOpEx.1
  have hOp : pb0 w hf = callTableOpcode := hOpEx.2
  let imm := pimm w pcByte hf hz
  let tblIdx := imm &&& 0xffff
  have hct : VM.InstrSafe ⟨#[], env.fns, #[], env.callTables, #[], 0, 0⟩
      ⟨pcByte >>> 3, hi, mem, bank.toStack, bank.retCount⟩
      (.callTable tblIdx (ps1 w pcByte hf hz) (ps2 w pcByte hf hz) (ps3 w pcByte hf hz)
        ((imm >>> 16) &&& 0xff).toUInt16 (imm >>> 24).toUInt16) :=
    let ⟨_, hdec, hins⟩ := packLoopInv_decBase inv hOp rfl
    cast_hins (dec_op131 hOp hdec) hins
  have htbl' : tblIdx.toUSize.toNat < env.callTables.size := by
    rw [VM.u32_toUSize_toNat]; exact hct.2.1
  let tbl := env.callTables.uget tblIdx.toUSize htbl'
  have htblEq : tbl = env.callTables[tblIdx.toNat]'hct.2.1 :=
    pack_uget_eq rfl (VM.u32_toUSize_toNat tblIdx) htbl' hct.2.1
  let vidx := pg1 w pcByte hf hz hi hhi hct.1
  have hv := hct.2.2 hhi hct.1 hct.2.1
  have hv32 : vidx.toNat < 2 ^ 32 := hv.1
  have hv' : vidx.toUSize.toNat < tbl.size := by
    rw [VM.u64_toUSize_toNat_of_lt hv32, htblEq]; exact hv.2.1
  let fnIdx := tbl.uget vidx.toUSize hv'
  have hfnEq : fnIdx = (env.callTables[tblIdx.toNat]'hct.2.1)[vidx.toNat]'hv.2.1 :=
    pack_uget_eq htblEq (VM.u64_toUSize_toNat_of_lt hv32) hv' hv.2.1
  have hfs := hv.2.2 hv.2.1
  have hcal := hfs.2 hfs.1
  have hfn : fnIdx.toNat < env.fns.size := by rw [hfnEq]; exact hfs.1
  have hcalEq : env.fns[fnIdx.toNat]'hfn =
      env.fns[((env.callTables[tblIdx.toNat]'hct.2.1)[vidx.toNat]'hv.2.1).toNat]'hfs.1 :=
    pack_getElem_congr rfl (congrArg UInt32.toNat hfnEq) hfn hfs.1
  refine PackStepSpec.of_packedStepRel fun pc hpcEq hc => ?_
  have hpcSame : pc = pcByte >>> 3 := by
    dsimp only [pcByte]; rw [hpcEq, pack_pcByte_shr3 hm hc.hpc]
  subst hpcSame
  have hpcB : pcByte = (pcByte >>> 3) * 8 := hpcEq
  refine ⟨stepBank P ⟨pcByte >>> 3, hi, mem, bank⟩ hc, ?_, PackedStepRel.one hc _ rfl⟩
  have hdec : decodeWord w env.consts env.cold pcByte hf hz =
      some (P.code.uget (pcByte >>> 3) hc.hpc) := by
    subst henv; exact decodeBase_of_op_byte hchk hw hc.hpc hpcB hf hOp rfl
  have h := dec_op131 hOp hdec
  have hct' := cast_hins h hc.hins
  rw [stepBank_of_instr_eq hc h hct']
  dsimp only [BankCfg.toState] at hct' ⊢
  rw [stepBankAux_callTable_eq]
  have hfnEqP : fnIdx =
      (P.callTables[tblIdx.toNat]'hct'.2.1)[
        (Frame.get hi (ps1 w pcByte hf hz) hct'.1 hc.hhi).toNat]'(
        hct'.2.2 hc.hhi hct'.1 hct'.2.1).2.1 :=
    hfnEq.trans (pack_getElem_congr (pack_getElem_congr hcts rfl _ _) rfl _ _)
  have hce := execCallSp_congr hfns hfsb
    (pcByte >>> 3) hi bank hfnEqP (ps2 w pcByte hf hz) (ps3 w pcByte hf hz)
    hc.hhi hc.hbank hfn (hcalEq ▸ hcal.2.2.1) (hcalEq ▸ hcal.2.2.2)
    ((hct'.2.2 hc.hhi hct'.1 hct'.2.1).2.2 _).1
    ((((hct'.2.2 hc.hhi hct'.1 hct'.2.1).2.2 _).2 _).2.2.1)
    ((((hct'.2.2 hc.hhi hct'.1 hct'.2.1).2.2 _).2 _).2.2.2)
  exact congrArg (fun r : USize × ByteArray × CallBank =>
    BankOut.next (r.1 <<< 3) r.2.1 mem r.2.2) hce

/-- Semantic specification of `CallBank.execRetSlowU`. -/
public theorem CallBank.execRetSlowU_spec
    {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    (env : PackEnv) (henv : env = mkPackEnv pp)
    (w : ByteArray) (hw : w = pp.words)
    (pcNext : USize) (hi mem : ByteArray)
    (frames : Array ByteArray) (ctl : ByteArray) (overflow : List VM.SavedFrame)
    (depth : USize) (retCount : UInt16) (sp : UInt64)
    (inv : PackLoopInv env w (pcNext - 8) hi mem ⟨frames, ctl, overflow, depth, retCount, sp⟩)
    (hOpEx : ∃ hf : (pcNext - 8).toNat + 8 ≤ w.size, pb0 w hf = 68) :
    PackStepSpec P (pcNext - 8) hi mem ⟨frames, ctl, overflow, depth, retCount, sp⟩
      (CallBank.execRetSlowU env w pcNext hi mem frames ctl overflow depth retCount sp
        inv hOpEx) := by
  let pcByte := pcNext - 8
  let bank : CallBank := ⟨frames, ctl, overflow, depth, retCount, sp⟩
  unfold CallBank.execRetSlowU
  dsimp only
  erw [CallBank.execRetSpByteCPS_eq]
  have hm := (checkPacked_sound hchk).1
  have hfns : env.fns = P.fns := henv ▸ checkMeta_fns_eq hm
  have hfsb : env.fnStackBytes = P.fnStackBytes := henv ▸ checkMeta_fnStackBytes_eq hm
  have hp := packLoopInv_props inv
  have hhi : hi.size < USize.size := hp.2.1
  have hbank : CallBankOk bank := hp.2.2.1
  have hz : w.size < packWordsLimit := hp.2.2.2.1
  have hf : pcByte.toNat + 8 ≤ w.size := hOpEx.1
  have hOp : pb0 w hf = 68 := hOpEx.2
  have hret : VM.InstrSafe ⟨#[], env.fns, #[], env.callTables, #[], 0, 0⟩
      ⟨pcByte >>> 3, hi, mem, bank.toStack, bank.retCount⟩
      (.ret (ps1 w pcByte hf hz)) :=
    let ⟨_, hdec, hins⟩ := packLoopInv_decBase inv hOp rfl
    cast_hins (dec_op68 hOp hdec) hins
  have hcases : ∀ (o : BankOut)
      (ho : CallBank.execRetSp env.fns env.fnStackBytes (pcByte >>> 3) hi mem bank
        (ps1 w pcByte hf hz) hhi hbank hret.1 hret.2 = o),
      @BankOut.casesOn
        (fun x => CallBank.execRetSp env.fns env.fnStackBytes (pcByte >>> 3) hi mem bank
          (ps1 w pcByte hf hz) hhi hbank hret.1 hret.2 = x → BankOut) o
        (fun rs mem' _ => .done rs mem')
        (fun pc' hi' mem' bank' _ => .next (pc' <<< 3) hi' mem' bank') ho =
      bankOutToByte o := by
    intro o ho; cases o <;> rfl
  rw [hcases _ rfl]
  refine PackStepSpec.of_packedStepRel fun pc hpcEq hc => ?_
  have hpcSame : pc = pcByte >>> 3 := by
    dsimp only [pcByte]; rw [hpcEq, pack_pcByte_shr3 hm hc.hpc]
  subst hpcSame
  have hpcB : pcByte = (pcByte >>> 3) * 8 := hpcEq
  refine ⟨stepBank P ⟨pcByte >>> 3, hi, mem, bank⟩ hc, ?_, PackedStepRel.one hc _ rfl⟩
  have hdec : decodeWord w env.consts env.cold pcByte hf hz =
      some (P.code.uget (pcByte >>> 3) hc.hpc) := by
    subst henv; exact decodeBase_of_op_byte hchk hw hc.hpc hpcB hf hOp rfl
  have h := dec_op68 hOp hdec
  rw [stepBank_of_instr_eq hc h (cast_hins h hc.hins)]
  dsimp only [stepBankAux, isCallOrRet]
  simp only [Bool.true_eq_false, ↓reduceDIte]
  have hre := execRetSp_congr hfns hfsb (pcByte >>> 3) hi mem bank
    (ps1 w pcByte hf hz) hc.hhi hc.hbank hret.1 hret.1 hret.2 hret.2
  rw [← hre]

public theorem stepPackColdInv_eq {P : Prog} {env : PackEnv} (hfns : env.fns = P.fns)
    (hct : env.callTables = P.callTables) (hfsb : env.fnStackBytes = P.fnStackBytes)
    (hro : env.roBase = P.roBase)
    (pc : USize) (hi mem : ByteArray) (bank : CallBank)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size) (hbank : CallBankOk bank)
    (idx : UInt32) (hidx : idx.toNat < env.cold.size)
    (hs1 : VM.InstrSafe ⟨#[], env.fns, #[], env.callTables, #[], 0, 0⟩
      ⟨pc, hi, mem, bank.toStack, bank.retCount⟩
      (env.cold[idx.toNat]'hidx))
    (hs2 : VM.InstrSafe P ⟨pc, hi, mem, bank.toStack, bank.retCount⟩
      (env.cold[idx.toNat]'hidx)) :
    stepPackColdInv env pc hi mem bank hmem hhi hbank idx hidx hs1 =
      stepPackCold P env hfns hct hfsb hro pc hi mem bank hmem hhi hbank idx hidx hs2 := by
  unfold stepPackColdInv stepPackCold
  exact congrArg bankOutToByte
    (stepBankAux_congr_prog rfl hfns rfl hct rfl hfsb rfl hro pc hi mem bank hmem hhi hbank
      _ _ _)


public theorem stepPackLimbStdInv_eq {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    (env : PackEnv) (henv : env = mkPackEnv pp)
    (w : ByteArray) (hw : w = pp.words)
    (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (hp : PackHaltsByte P pcByte hi mem bank) (inv : PackLoopInv env w pcByte hi mem bank)
    (hf : pcByte.toNat + 8 ≤ w.size) (hOp : pb0 w hf = stdKernelOpcode) :
    stepPackLimbStdInv env w pcByte hi mem bank inv hf hOp =
      stepPackLimbStd P pp hchk env henv w hw pcByte hi mem bank hp hf hOp := by
  have hfns : env.fns = P.fns := henv ▸ checkMeta_fns_eq (checkPacked_sound hchk).1
  have hct : env.callTables = P.callTables :=
    henv ▸ checkMeta_callTables_eq (checkPacked_sound hchk).1
  have hfsb : env.fnStackBytes = P.fnStackBytes :=
    henv ▸ checkMeta_fnStackBytes_eq (checkPacked_sound hchk).1
  have hro : env.roBase = P.roBase :=
    henv ▸ checkMeta_roBase_eq (checkPacked_sound hchk).1
  unfold stepPackLimbStdInv stepPackLimbStd
  dsimp only
  split
  · next _ _ _ heq =>
    split
    · next _ _ _ heq2 => cases heq.symm.trans heq2; rfl
    · next _ _ heq2 => cases heq.symm.trans heq2
  · next _ _ heq =>
    split
    · next _ _ _ heq2 => cases heq.symm.trans heq2
    · next _ _ heq2 =>
        cases heq.symm.trans heq2
        exact stepPackColdInv_eq hfns hct hfsb hro _ _ _ _ _ _ _ _ _ _ _



local macro "arm_op" hOp:ident hm:ident hpcB:ident hdecBase:ident
    arm:ident dec:ident op:term:max : tactic =>
  `(tactic| (
    have hB := PackOp.byte_eq $hOp
    dsimp only [stepPackedOp, $arm:ident]
    pack_op $hm $hpcB ($dec hB ($hdecBase $op hB rfl))))

local macro "arm_br" hOp:ident hm:ident hpcB:ident hdecBase:ident
    arm:ident dec:ident al:ident op:term:max : tactic =>
  `(tactic| (
    have hB := PackOp.byte_eq $hOp
    dsimp only [stepPackedOp, $arm:ident]
    pack_br_op $hm $hpcB ($dec hB ($hdecBase $op hB rfl)) ($al hB ($hdecBase $op hB rfl))))

local macro "arm_sup" hOp:ident hchk:ident hp:ident thm:ident : tactic =>
  `(tactic| (
    have hB := PackOp.byte_eq $hOp
    dsimp only [stepPackedOp]
    first
    | exact $thm $hchk rfl $hp _ hB (chain_add8_add8 _)
    | exact $thm $hchk rfl $hp _ hB (chain_add8_add16 _)
    | exact $thm $hchk rfl $hp _ hB (chain_add8_shl1 _)))

private def isValidPackOp (op : UInt8) : Bool :=
  (op.toNat < 127 && op != 49 && op != 101 && op != 108 && op != 109 &&
    op != 122 && op != 124 && op != 125) ||
  op == 130 || op == 131 || op == 132 ||
  (136 ≤ op.toNat && op.toNat ≤ 173) || op == 255

private theorem superDescOfOp?_none_of_invalid {op : UInt8} (h : isValidPackOp op = false) :
    superDescOfOp? op = none := by
  cases op with | ofBitVec op => revert op h; decide

private theorem invalid_op_absurd {P : Prog} {pp : PackedProg}
    (hchk : checkPacked P pp = true) {pcByte : USize}
    (hpc : (pcByte >>> 3).toNat < P.code.size) (hpcB : pcByte = (pcByte >>> 3) * 8)
    (hf : pcByte.toNat + 8 ≤ pp.words.size) {op : UInt8}
    (hOp : pb0 pp.words hf = op) (hinv : isValidPackOp op = false) : False := by
  have hns : superDescOfOp? op = none := superDescOfOp?_none_of_invalid hinv
  have hdec := decodeBase_of_op_byte hchk rfl hpc hpcB hf hOp hns
  have hval := decodeWord_op_valid hdec
  rw [hOp] at hval
  have hvalid : isValidPackOp op = true := by
    unfold isValidPackOp
    rcases hval with ⟨hlt, _, hnot⟩ | rfl | rfl | rfl | ⟨hlo, hhi⟩ | rfl
    · have hne : (op != 49 && op != 101 && op != 108 && op != 109 &&
          op != 122 && op != 124 && op != 125) = true := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
        simp [hnot]
      simp only [hlt, decide_true, Bool.true_and, Bool.and_assoc] at hne ⊢
      simp [hne]
    · rfl
    · rfl
    · rfl
    · simp [hlo, (by omega : op.toNat ≤ 173)]
    · rfl
  rw [hinv] at hvalid; cases hvalid

set_option linter.unusedSimpArgs false in
private theorem stepPackedOp_sound (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (pcByte pcNext : USize) (hpcNext : pcNext = pcByte + 8)
    (hi mem : ByteArray) (bank : CallBank)
    (hp : PackHaltsByte P pcByte hi mem bank)
    (inv : PackLoopInv (mkPackEnv pp) pp.words pcByte hi mem bank)
    (hf : pcByte.toNat + 8 ≤ pp.words.size)
    (op : PackOp) (hOp : packOpOfByte (pb0 pp.words hf) = op) :
    PackStepOutSpec P pp.words pcByte hi mem bank
      (stepPackedOp (mkPackEnv pp) pp.words pcByte pcNext hi mem bank inv hf op hOp) := by
  subst hpcNext
  have hm := (checkPacked_sound hchk).1
  have hpcB : pcByte = (pcByte >>> 3) * 8 := packHaltsByte_pcByte hm hp
  have hs := packHaltsByte_bankSafe hm hp
  have hz : pp.words.size < packWordsLimit := checkMeta_words_lt hm
  have hpc := hs.hpc
  let hdecBase (b : UInt8) (hB : pb0 pp.words hf = b) (hns : superDescOfOp? b = none) :
      decodeWord pp.words pp.consts pp.cold pcByte hf hz = some (P.code.uget (pcByte >>> 3) hpc) :=
    decodeBase_of_op_byte hchk rfl hpc hpcB hf hB hns
  cases op with
  | op0 => arm_br hOp hm hpcB hdecBase packArm0 dec_op0 dec_op0_align 0
  | op1 => arm_br hOp hm hpcB hdecBase packArm1 dec_op1 dec_op1_align 1
  | op2 => arm_sup hOp hchk hp execSup2_sound
  | op3 => arm_br hOp hm hpcB hdecBase packArm3 dec_op3 dec_op3_align 3
  | op4 => arm_op hOp hm hpcB hdecBase packArm4 dec_op4 4
  | op5 => arm_sup hOp hchk hp execSup5_sound
  | op6 => arm_op hOp hm hpcB hdecBase packArm6 dec_op6 6
  | op7 => arm_sup hOp hchk hp execSup7_sound
  | op8 => arm_sup hOp hchk hp execSup8_sound
  | op9 => arm_op hOp hm hpcB hdecBase packArm9 dec_op9 9
  | op10 => arm_op hOp hm hpcB hdecBase packArm10 dec_op10 10
  | op11 => arm_op hOp hm hpcB hdecBase packArm11 dec_op11 11
  | op12 => arm_op hOp hm hpcB hdecBase packArm12 dec_op12 12
  | op13 => arm_br hOp hm hpcB hdecBase packArm13 dec_op13 dec_op13_align 13
  | op14 => arm_sup hOp hchk hp execSup14_sound
  | op15 => arm_sup hOp hchk hp execSup15_sound
  | op16 => arm_op hOp hm hpcB hdecBase packArm16 dec_op16 16
  | op17 => arm_op hOp hm hpcB hdecBase packArm17 dec_op17 17
  | op18 => arm_op hOp hm hpcB hdecBase packArm18 dec_op18 18
  | op19 => arm_sup hOp hchk hp execSup19_sound
  | op20 => arm_sup hOp hchk hp execSup20_sound
  | op21 => arm_op hOp hm hpcB hdecBase packArm21 dec_op21 21
  | op22 => arm_op hOp hm hpcB hdecBase packArm22 dec_op22 22
  | op23 => arm_sup hOp hchk hp execSup23_sound
  | op24 => arm_sup hOp hchk hp execSup24_sound
  | op25 => arm_op hOp hm hpcB hdecBase packArm25 dec_op25 25
  | op26 => arm_op hOp hm hpcB hdecBase packArm26 dec_op26 26
  | op27 => arm_br hOp hm hpcB hdecBase packArm27 dec_op27 dec_op27_align 27
  | op28 => arm_op hOp hm hpcB hdecBase packArm28 dec_op28 28
  | op29 => arm_op hOp hm hpcB hdecBase packArm29 dec_op29 29
  | op30 => arm_sup hOp hchk hp execSup30_sound
  | op31 => arm_op hOp hm hpcB hdecBase packArm31 dec_op31 31
  | op32 => arm_op hOp hm hpcB hdecBase packArm32 dec_op32 32
  | op33 => arm_sup hOp hchk hp execSup33_sound
  | op34 => arm_br hOp hm hpcB hdecBase packArm34 dec_op34 dec_op34_align 34
  | op35 => arm_br hOp hm hpcB hdecBase packArm35 dec_op35 dec_op35_align 35
  | op36 => arm_sup hOp hchk hp execSup36_sound
  | op37 => arm_op hOp hm hpcB hdecBase packArm37 dec_op37 37
  | op38 => arm_sup hOp hchk hp execSup38_sound
  | op39 => arm_op hOp hm hpcB hdecBase packArm39 dec_op39 39
  | op40 => arm_sup hOp hchk hp execSup40_sound
  | op41 => arm_op hOp hm hpcB hdecBase packArm41 dec_op41 41
  | op42 => arm_op hOp hm hpcB hdecBase packArm42 dec_op42 42
  | op43 => arm_sup hOp hchk hp execSup43_sound
  | op44 => arm_op hOp hm hpcB hdecBase packArm44 dec_op44 44
  | op45 =>
    have hOp := PackOp.byte_eq hOp; dsimp only [stepPackedOp]
    dsimp only [PackStepOutSpec]
    refine PackStepSpec.of_packedStepRel fun pc hpcEq hc => ?_
    have hpcSame : pc = pcByte >>> 3 := by rw [hpcEq, pack_pcByte_shr3 hm hc.hpc]
    subst hpcSame
    refine ⟨stepBank P ⟨pcByte >>> 3, hi, mem, bank⟩ hc, ?_, PackedStepRel.one hc _ rfl⟩
    rw [stepBank_of_instr_eq hc (dec_op45 hOp (hdecBase 45 hOp rfl)) (by trivial)]
    dsimp only [bankOutToByte, BankOut.ofLoopOut, stepBankAux, stepBankNonCall, isCallOrRet,
      VM.stepSafeAux]
    simp only [↓reduceDIte]
    rw [imm_eq_shr3_shl3 (dec_op45_align hOp (hdecBase 45 hOp rfl))]
  | op46 => arm_br hOp hm hpcB hdecBase packArm46 dec_op46 dec_op46_align 46
  | op47 => arm_op hOp hm hpcB hdecBase packArm47 dec_op47 47
  | op48 => arm_op hOp hm hpcB hdecBase packArm48 dec_op48 48
  | op50 => arm_br hOp hm hpcB hdecBase packArm50 dec_op50 dec_op50_align 50
  | op51 => arm_op hOp hm hpcB hdecBase packArm51 dec_op51 51
  | op52 => arm_sup hOp hchk hp execSup52_sound
  | op53 => arm_sup hOp hchk hp execSup53_sound
  | op54 => arm_sup hOp hchk hp execSup54_sound
  | op55 => arm_sup hOp hchk hp execSup55_sound
  | op56 => arm_sup hOp hchk hp execSup56_sound
  | op57 => arm_op hOp hm hpcB hdecBase packArm57 dec_op57 57
  | op58 => arm_op hOp hm hpcB hdecBase packArm58 dec_op58 58
  | op59 => arm_sup hOp hchk hp execSup59_sound
  | op60 => arm_sup hOp hchk hp execSup60_sound
  | op61 => arm_br hOp hm hpcB hdecBase packArm61 dec_op61 dec_op61_align 61
  | op62 => arm_sup hOp hchk hp execSup62_sound
  | op63 => arm_sup hOp hchk hp execSup63_sound
  | op64 => arm_sup hOp hchk hp execSup64_sound
  | op65 => arm_op hOp hm hpcB hdecBase packArm65 dec_op65 65
  | op66 => arm_op hOp hm hpcB hdecBase packArm66 dec_op66 66
  | op67 => arm_br hOp hm hpcB hdecBase packArm67 dec_op67 dec_op67_align 67
  | op68 =>
    have hOp := PackOp.byte_eq hOp; dsimp only [stepPackedOp, PackStepOutSpec]
    exact ⟨rfl, hf, hOp⟩
  | op69 => arm_sup hOp hchk hp execSup69_sound
  | op70 =>
    have hOp := PackOp.byte_eq hOp; dsimp only [stepPackedOp, PackStepOutSpec]
    exact ⟨rfl, hf, hOp⟩
  | op71 => arm_sup hOp hchk hp execSup71_sound
  | op72 => arm_br hOp hm hpcB hdecBase packArm72 dec_op72 dec_op72_align 72
  | op73 => arm_sup hOp hchk hp execSup73_sound
  | op74 => arm_op hOp hm hpcB hdecBase packArm74 dec_op74 74
  | op75 => arm_op hOp hm hpcB hdecBase packArm75 dec_op75 75
  | op76 => arm_sup hOp hchk hp execSup76_sound
  | op77 => arm_op hOp hm hpcB hdecBase packArm77 dec_op77 77
  | op78 => arm_op hOp hm hpcB hdecBase packArm78 dec_op78 78
  | op79 => arm_sup hOp hchk hp execSup79_sound
  | op80 => arm_op hOp hm hpcB hdecBase packArm80 dec_op80 80
  | op81 => arm_op hOp hm hpcB hdecBase packArm81 dec_op81 81
  | op82 => arm_op hOp hm hpcB hdecBase packArm82 dec_op82 82
  | op83 => arm_op hOp hm hpcB hdecBase packArm83 dec_op83 83
  | op84 => arm_op hOp hm hpcB hdecBase packArm84 dec_op84 84
  | op85 => arm_op hOp hm hpcB hdecBase packArm85 dec_op85 85
  | op86 => arm_op hOp hm hpcB hdecBase packArm86 dec_op86 86
  | op87 => arm_op hOp hm hpcB hdecBase packArm87 dec_op87 87
  | op88 => arm_op hOp hm hpcB hdecBase packArm88 dec_op88 88
  | op89 => arm_op hOp hm hpcB hdecBase packArm89 dec_op89 89
  | op90 => arm_op hOp hm hpcB hdecBase packArm90 dec_op90 90
  | op91 => arm_br hOp hm hpcB hdecBase packArm91 dec_op91 dec_op91_align 91
  | op92 => arm_op hOp hm hpcB hdecBase packArm92 dec_op92 92
  | op93 => arm_op hOp hm hpcB hdecBase packArm93 dec_op93 93
  | op94 => arm_op hOp hm hpcB hdecBase packArm94 dec_op94 94
  | op95 => arm_op hOp hm hpcB hdecBase packArm95 dec_op95 95
  | op96 => arm_op hOp hm hpcB hdecBase packArm96 dec_op96 96
  | op97 => arm_br hOp hm hpcB hdecBase packArm97 dec_op97 dec_op97_align 97
  | op98 => arm_br hOp hm hpcB hdecBase packArm98 dec_op98 dec_op98_align 98
  | op99 => arm_op hOp hm hpcB hdecBase packArm99 dec_op99 99
  | op100 => arm_op hOp hm hpcB hdecBase packArm100 dec_op100 100
  | op102 => arm_op hOp hm hpcB hdecBase packArm102 dec_op102 102
  | op103 => arm_br hOp hm hpcB hdecBase packArm103 dec_op103 dec_op103_align 103
  | op104 => arm_op hOp hm hpcB hdecBase packArm104 dec_op104 104
  | op105 => arm_op hOp hm hpcB hdecBase packArm105 dec_op105 105
  | op106 => arm_op hOp hm hpcB hdecBase packArm106 dec_op106 106
  | op107 => arm_op hOp hm hpcB hdecBase packArm107 dec_op107 107
  | op110 => arm_op hOp hm hpcB hdecBase packArm110 dec_op110 110
  | op111 => arm_op hOp hm hpcB hdecBase packArm111 dec_op111 111
  | op112 => arm_br hOp hm hpcB hdecBase packArm112 dec_op112 dec_op112_align 112
  | op113 => arm_br hOp hm hpcB hdecBase packArm113 dec_op113 dec_op113_align 113
  | op114 => arm_op hOp hm hpcB hdecBase packArm114 dec_op114 114
  | op115 => arm_op hOp hm hpcB hdecBase packArm115 dec_op115 115
  | op116 => arm_op hOp hm hpcB hdecBase packArm116 dec_op116 116
  | op117 => arm_op hOp hm hpcB hdecBase packArm117 dec_op117 117
  | op118 => arm_op hOp hm hpcB hdecBase packArm118 dec_op118 118
  | op119 => arm_op hOp hm hpcB hdecBase packArm119 dec_op119 119
  | op120 => arm_op hOp hm hpcB hdecBase packArm120 dec_op120 120
  | op121 => arm_op hOp hm hpcB hdecBase packArm121 dec_op121 121
  | op123 => arm_op hOp hm hpcB hdecBase packArm123 dec_op123 123
  | op126 => arm_op hOp hm hpcB hdecBase packArm126 dec_op126 126
  | op130 =>
    have hOp := PackOp.byte_eq hOp; dsimp only [stepPackedOp, PackStepOutSpec]
    exact ⟨rfl, hf, hOp⟩
  | op131 =>
    have hOp := PackOp.byte_eq hOp; dsimp only [stepPackedOp, PackStepOutSpec]
    exact ⟨rfl, hf, hOp⟩
  | op132 =>
    have hB := PackOp.byte_eq hOp
    dsimp only [stepPackedOp, packArm132]
    refine pack_single_step hm hs fun hc => ?_
    have h := dec_op132 hB (hdecBase 132 hB rfl)
    rw [stepBank_of_instr_eq hc h (cast_hins h hc.hins)]
    dsimp only [PackOut.ofBankOut, bankOutToByte, stepBankAux, isCallOrRet, packSet1]
    simp only [Bool.true_eq_false, ↓reduceDIte, pcByte_add8_eq_shl3 hpcB]
  | op136 => arm_op hOp hm hpcB hdecBase packArm136 dec_op136 136
  | op137 => arm_op hOp hm hpcB hdecBase packArm137 dec_op137 137
  | op138 => arm_op hOp hm hpcB hdecBase packArm138 dec_op138 138
  | op139 => arm_op hOp hm hpcB hdecBase packArm139 dec_op139 139
  | op140 => arm_op hOp hm hpcB hdecBase packArm140 dec_op140 140
  | op141 => arm_op hOp hm hpcB hdecBase packArm141 dec_op141 141
  | op142 => arm_op hOp hm hpcB hdecBase packArm142 dec_op142 142
  | op143 =>
    have hB := PackOp.byte_eq hOp
    dsimp only [stepPackedOp]
    exact execSup143_sound hchk rfl rfl hp _ hB (chain_add8_add8 _)
  | op144 => arm_sup hOp hchk hp execSup144_sound
  | op145 => arm_sup hOp hchk hp execSup145_sound
  | op146 => arm_sup hOp hchk hp execSup146_sound
  | op147 => arm_sup hOp hchk hp execSup147_sound
  | op148 => arm_sup hOp hchk hp execSup148_sound
  | op149 => arm_sup hOp hchk hp execSup149_sound
  | op150 => arm_sup hOp hchk hp execSup150_sound
  | op151 => arm_sup hOp hchk hp execSup151_sound
  | op152 => arm_sup hOp hchk hp execSup152_sound
  | op153 => arm_sup hOp hchk hp execSup153_sound
  | op154 => arm_sup hOp hchk hp execSup154_sound
  | op155 => arm_sup hOp hchk hp execSup155_sound
  | op156 => arm_sup hOp hchk hp execSup156_sound
  | op157 => arm_sup hOp hchk hp execSup157_sound
  | op158 => arm_sup hOp hchk hp execSup158_sound
  | op159 => arm_sup hOp hchk hp execSup159_sound
  | op160 => arm_sup hOp hchk hp execSup160_sound
  | op161 => arm_sup hOp hchk hp execSup161_sound
  | op162 => arm_sup hOp hchk hp execSup162_sound
  | op163 => arm_sup hOp hchk hp execSup163_sound
  | op164 => arm_sup hOp hchk hp execSup164_sound
  | op165 => arm_sup hOp hchk hp execSup165_sound
  | op166 => arm_sup hOp hchk hp execSup166_sound
  | op167 => arm_sup hOp hchk hp execSup167_sound
  | op168 => arm_sup hOp hchk hp execSup168_sound
  | op169 => arm_sup hOp hchk hp execSup169_sound
  | op170 => arm_sup hOp hchk hp execSup170_sound
  | op171 => arm_sup hOp hchk hp execSup171_sound
  | op172 => arm_sup hOp hchk hp execSup172_sound
  | op173 =>
    have hB := PackOp.byte_eq hOp
    dsimp only [stepPackedOp]
    exact execSup173_sound hchk rfl rfl hp _ hB (chain_add8_add8 _)
  | op255 =>
    have hOp := PackOp.byte_eq hOp; dsimp only [stepPackedOp, PackStepOutSpec]
    exact ⟨rfl, hf, hOp⟩
  | _ => exact False.elim (invalid_op_absurd hchk hpc hpcB hf (PackOp.byte_eq hOp) rfl)

/-- Unified semantic step soundness (`PackStepSpec`): `stepPacked` preserves `pcByte = pc * 8`,
strictly decreases `VM.SafeHaltsIn` step count, preserves `PackStateRel` and `mem.size`, and
preserves `VM.runSafeSlow` across base ops, chain-validated superops, and `StdKernel`. -/
public theorem stepPacked_sound (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (env : PackEnv)
    (henv : env = mkPackEnv pp)
    (w : ByteArray) (hw : w = pp.words)
    (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (hp : PackHaltsByte P pcByte hi mem bank)
    (inv : PackLoopInv env w pcByte hi mem bank) :
    PackStepOutSpec P w pcByte hi mem bank
      (stepPacked env w pcByte hi mem bank inv) := by
  cases henv; cases hw
  exact stepPackedOp_sound P pp hchk pcByte (pcByte + 8) rfl hi mem bank hp inv
    (packLoopInv_props inv).2.2.2.2 _ rfl
end

end LeanQbe.T.FastInterp
