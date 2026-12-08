/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Pack64VMStep
public import LeanQbe.T.FastInterp.Pack64LimbLemmas
public import LeanQbe.T.FastInterp.Pack64NatDivLemmas
public import LeanQbe.T.FastInterp.Pack64StdKernelLemmas
public import LeanQbe.T.FastInterp.Pack64Float64Lemmas
public import LeanQbe.T.FastInterp.VM
public import LeanQbe.T.FastInterp.CallBankLiveLemmas
import LeanQbe.T.FastInterp.AVMFrameLemmas

/-!
# Fuel-Free Packed 8-Byte Bytecode VM Soundness & Loop (`Pack64VM`)

Re-exports `Pack64VMStep`, `Pack64LimbLemmas`, and `Pack64NatDivLemmas`, and proves
`stepPackSecondary_sound`, `stepPacked_sound`, and the fuel-free `runPackedLoop` / `runPackedSafe`
entry points over pre-scaled `pcByte = pc * 8` and single-bundle 6-arg `CallBank`
(`(env, w, pcByte, hi, mem, bank)`), supporting `dirtyOk` unzeroed frame reuse, STLF-free `K=32`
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

private theorem vmEvalCmp_eq_6 (sh : UInt8) (a b : UInt64) :
    VM.vmEvalCmp 6 sh a b = if packSext64 sh a < packSext64 sh b then 1 else 0 := by
  rw [VM.vmEvalCmp_eq, evalCmp, evalCmpBool, packSext64_eq, packSext64_eq]; simp

private theorem vmEvalCmp_eq_7 (sh : UInt8) (a b : UInt64) :
    VM.vmEvalCmp 7 sh a b = if packSext64 sh a ≤ packSext64 sh b then 1 else 0 := by
  rw [VM.vmEvalCmp_eq, evalCmp, evalCmpBool, packSext64_eq, packSext64_eq]; simp

private theorem vmEvalCmp_eq_8 (sh : UInt8) (a b : UInt64) :
    VM.vmEvalCmp 8 sh a b = if packSext64 sh b < packSext64 sh a then 1 else 0 := by
  rw [VM.vmEvalCmp_eq, evalCmp, evalCmpBool, packSext64_eq, packSext64_eq]; simp

private theorem vmEvalCmp_eq_9 (sh : UInt8) (a b : UInt64) :
    VM.vmEvalCmp 9 sh a b = if packSext64 sh b ≤ packSext64 sh a then 1 else 0 := by
  rw [VM.vmEvalCmp_eq, evalCmp, evalCmpBool, packSext64_eq, packSext64_eq]; simp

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

private theorem packBr_eq (w : ByteArray) (o : USize)
    (hf : o.toNat + 8 ≤ w.size) (hz : w.size < packWordsLimit)
    (pcByte : USize) (hi mem : ByteArray) (bank : CallBank) (cond : Bool) :
    packBr w o hf hz pcByte hi mem bank cond =
    PackOut.next (if cond then (pimm w o hf hz).toUSize else pcByte + 8) hi mem bank := by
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
  | doCall =>
    exfalso
    have h0 := h hs0
    cases hb : bankOutToByte (stepBank P ⟨pcByte >>> 3, hi, mem, bank⟩ hs0) <;>
      rw [hb] at h0 <;> cases h0
  | doRet =>
    exfalso
    have h0 := h hs0
    cases hb : bankOutToByte (stepBank P ⟨pcByte >>> 3, hi, mem, bank⟩ hs0) <;>
      rw [hb] at h0 <;> cases h0
  | doKernel =>
    exfalso
    have h0 := h hs0
    cases hb : bankOutToByte (stepBank P ⟨pcByte >>> 3, hi, mem, bank⟩ hs0) <;>
      rw [hb] at h0 <;> cases h0

section
local macro "pack_close" : tactic =>
  `(tactic|
    first
    | done
    | (dsimp only [PackOut.ofBankOut, bankOutToByte, BankOut.ofLoopOut, stepBankAux, isCallOrRet,
         VM.stepSafeAux, VM.vmEvalSext, VM.vmEvalAshrI,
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
    dsimp only [PackOut.ofBankOut, bankOutToByte, BankOut.ofLoopOut, stepBankAux, isCallOrRet,
      VM.stepSafeAux, packLdPool]
    try rw [packBr_eq]
    try rw [br_decide_eq]
    simp only [pg1, pg2, if_next_eq_next_if, ← hbr_, ← hbrP_,
      Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
    try rfl))

/-- Semantic specification of `CallBank.execCallK`. -/
public theorem CallBank.execCallK_spec
    {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    (env : PackEnv) (henv : env = ⟨pp.fns, pp.consts, pp.cold, pp.limbs, pp.stdKernels⟩)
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
  erw [CallBank.execCallCPS_eq]
  refine ⟨_, _, _, _, _, ?_, rfl⟩
  have hm := (checkPacked_sound hchk).1
  have hfns : env.fns = P.fns := henv ▸ checkMeta_fns_eq hm
  have hp := packLoopInv_props inv
  have hz : w.size < packWordsLimit := hp.2.2.2.1
  have hf : pcByte.toNat + 8 ≤ w.size := hOpEx.1
  have hOp : pb0 w hf = 70 := hOpEx.2
  have hcall : VM.InstrSafe ⟨#[], env.fns, #[]⟩ ⟨pcByte >>> 3, hi, mem, bank.toStack, bank.retCount⟩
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
  have hce := execCall_congr_fns hfns
    (pcByte >>> 3) hi bank (pimm w pcByte hf hz) (ps1 w pcByte hf hz) (ps2 w pcByte hf hz)
    hc.hhi hc.hbank hcall.1 (hcall.2 hcall.1).1 (hcall.2 hcall.1).2
    hcall'.1 (hcall'.2 hcall'.1).1 (hcall'.2 hcall'.1).2
  rw [hce]


/-- Semantic specification of `CallBank.execRetK`. -/
public theorem CallBank.execRetK_spec
    {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    (env : PackEnv) (henv : env = ⟨pp.fns, pp.consts, pp.cold, pp.limbs, pp.stdKernels⟩)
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
  erw [CallBank.execRetCPS_eq]
  have hm := (checkPacked_sound hchk).1
  have hp := packLoopInv_props inv
  have hhi : hi.size < USize.size := hp.2.1
  have hbank : CallBankOk bank := hp.2.2.1
  have hz : w.size < packWordsLimit := hp.2.2.2.1
  have hf : pcByte.toNat + 8 ≤ w.size := hOpEx.1
  have hOp : pb0 w hf = 68 := hOpEx.2
  have hret : VM.InstrSafe ⟨#[], env.fns, #[]⟩ ⟨pcByte >>> 3, hi, mem, bank.toStack, bank.retCount⟩
      (.ret (ps1 w pcByte hf hz)) :=
    let ⟨_, hdec, hins⟩ := packLoopInv_decBase inv hOp rfl
    cast_hins (dec_op68 hOp hdec) hins
  have hstep : ∀ (o : BankOut)
      (ho : CallBank.execRet hi mem bank (ps1 w pcByte hf hz) hhi hbank hret.1 hret.2 = o),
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
    rw [ho]
  have hfin : ∀ (o : BankOut)
      (ho : CallBank.execRet hi mem bank (ps1 w pcByte hf hz) hhi hbank hret.1 hret.2 = o)
      (fD : (rs : List UInt64) → (mem' : ByteArray) →
        CallBank.execRet hi mem bank (ps1 w pcByte hf hz) hhi hbank hret.1 hret.2 = .done rs mem' →
        List UInt64 × ByteArray)
      (fN : (pc' : USize) → (hi' mem' : ByteArray) → (bank' : CallBank) →
        CallBank.execRet hi mem bank (ps1 w pcByte hf hz) hhi hbank hret.1 hret.2 =
          .next pc' hi' mem' bank' →
        List UInt64 × ByteArray),
      (∀ rs mem' h, fD rs mem' h = (rs, mem')) →
      (∀ pc' hi' mem' bank' h, ∃ inv' hlt,
        fN pc' hi' mem' bank' h = k env w (pc' <<< 3) hi' mem' bank' inv' hlt) →
      (∃ rs mem', PackStepSpec P pcByte hi mem bank (.done rs mem') ∧
        @BankOut.casesOn
          (fun x => CallBank.execRet hi mem bank (ps1 w pcByte hf hz) hhi hbank hret.1 hret.2 = x →
            List UInt64 × ByteArray) o fD fN ho = (rs, mem')) ∨
      (∃ pcByte' hi' mem' bank' inv' hlt,
        PackStepSpec P pcByte hi mem bank (.next pcByte' hi' mem' bank') ∧
        @BankOut.casesOn
          (fun x => CallBank.execRet hi mem bank (ps1 w pcByte hf hz) hhi hbank hret.1 hret.2 = x →
            List UInt64 × ByteArray) o fD fN ho = k env w pcByte' hi' mem' bank' inv' hlt) := by
    intro o ho fD fN hD hN
    cases o with
    | done rs mem' => exact Or.inl ⟨rs, mem', hstep _ ho, hD rs mem' ho⟩
    | next pc' hi' mem' bank' =>
      obtain ⟨inv', hlt, hEq⟩ := hN pc' hi' mem' bank' ho
      exact Or.inr ⟨pc' <<< 3, hi', mem', bank', inv', hlt, hstep _ ho, hEq⟩
  exact hfin _ rfl _ _ (fun _ _ _ => rfl) (fun _ _ _ _ _ => ⟨_, _, rfl⟩)


public theorem stepPackColdInv_eq {P : Prog} {env : PackEnv} (hfns : env.fns = P.fns)
    (pc : USize) (hi mem : ByteArray) (bank : CallBank)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size) (hbank : CallBankOk bank)
    (idx : UInt32) (hidx : idx.toNat < env.cold.size)
    (hs1 : VM.InstrSafe ⟨#[], env.fns, #[]⟩ ⟨pc, hi, mem, bank.toStack, bank.retCount⟩
      (env.cold[idx.toNat]'hidx))
    (hs2 : VM.InstrSafe P ⟨pc, hi, mem, bank.toStack, bank.retCount⟩
      (env.cold[idx.toNat]'hidx)) :
    stepPackColdInv env pc hi mem bank hmem hhi hbank idx hidx hs1 =
      stepPackCold P env hfns pc hi mem bank hmem hhi hbank idx hidx hs2 := by
  unfold stepPackColdInv stepPackCold
  exact congrArg bankOutToByte (stepBankAux_congr_prog rfl hfns pc hi mem bank hmem hhi hbank _ _ _)


public theorem stepPackLimbInv_eq {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    (env : PackEnv) (henv : env = ⟨pp.fns, pp.consts, pp.cold, pp.limbs, pp.stdKernels⟩)
    (w : ByteArray) (hw : w = pp.words)
    (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (hp : PackHaltsByte P pcByte hi mem bank) (inv : PackLoopInv env w pcByte hi mem bank)
    (hf : pcByte.toNat + 8 ≤ w.size) (hOp : pb0 w hf = limbOpcode) :
    stepPackLimbInv env w pcByte hi mem bank inv hf hOp =
      stepPackLimb P pp hchk env henv w hw pcByte hi mem bank hp hf hOp := by
  have hfns : env.fns = P.fns := henv ▸ checkMeta_fns_eq (checkPacked_sound hchk).1
  unfold stepPackLimbInv stepPackLimb
  dsimp only
  split
  · split
    · next _ _ _ heq =>
      split
      · next _ _ _ heq2 => cases heq.symm.trans heq2; rfl
      · next _ _ heq2 => cases heq.symm.trans heq2
    · next _ _ heq =>
      split
      · next _ _ _ heq2 => cases heq.symm.trans heq2
      · next _ _ heq2 =>
          cases heq.symm.trans heq2
          exact stepPackColdInv_eq hfns _ _ _ _ _ _ _ _ _ _ _
  · exact stepPackColdInv_eq hfns _ _ _ _ _ _ _ _ _ _ _


public theorem stepPackNatDivInv_eq {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    (env : PackEnv) (henv : env = ⟨pp.fns, pp.consts, pp.cold, pp.limbs, pp.stdKernels⟩)
    (w : ByteArray) (hw : w = pp.words)
    (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (hp : PackHaltsByte P pcByte hi mem bank) (inv : PackLoopInv env w pcByte hi mem bank)
    (hf : pcByte.toNat + 8 ≤ w.size) (hOp : pb0 w hf = natDivOpcode) :
    stepPackNatDivInv env w pcByte hi mem bank inv hf hOp =
      stepPackNatDiv P pp hchk env henv w hw pcByte hi mem bank hp hf hOp := by
  have hfns : env.fns = P.fns := henv ▸ checkMeta_fns_eq (checkPacked_sound hchk).1
  unfold stepPackNatDivInv stepPackNatDiv
  dsimp only
  split
  · split
    · next _ heq => simp only [heq]
    · next heq => simp only [heq]; exact stepPackColdInv_eq hfns _ _ _ _ _ _ _ _ _ _ _
  · exact stepPackColdInv_eq hfns _ _ _ _ _ _ _ _ _ _ _


public theorem stepPackLimbStdInv_eq {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    (env : PackEnv) (henv : env = ⟨pp.fns, pp.consts, pp.cold, pp.limbs, pp.stdKernels⟩)
    (w : ByteArray) (hw : w = pp.words)
    (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (hp : PackHaltsByte P pcByte hi mem bank) (inv : PackLoopInv env w pcByte hi mem bank)
    (hf : pcByte.toNat + 8 ≤ w.size) (hOp : pb0 w hf = stdKernelOpcode) :
    stepPackLimbStdInv env w pcByte hi mem bank inv hf hOp =
      stepPackLimbStd P pp hchk env henv w hw pcByte hi mem bank hp hf hOp := by
  have hfns : env.fns = P.fns := henv ▸ checkMeta_fns_eq (checkPacked_sound hchk).1
  unfold stepPackLimbStdInv stepPackLimbStd
  dsimp only
  split
  · split
    · next _ _ _ heq =>
      split
      · next _ _ _ heq2 => cases heq.symm.trans heq2; rfl
      · next _ _ heq2 => cases heq.symm.trans heq2
    · next _ _ heq =>
      split
      · next _ _ _ heq2 => cases heq.symm.trans heq2
      · next _ _ heq2 =>
          cases heq.symm.trans heq2
          exact stepPackColdInv_eq hfns _ _ _ _ _ _ _ _ _ _ _
  · exact stepPackColdInv_eq hfns _ _ _ _ _ _ _ _ _ _ _


public theorem stepSuperPairInv_sound {P : Prog} {pp : PackedProg}
    (hchk : checkPacked P pp = true) (env : PackEnv)
    (_henv : env = ⟨pp.fns, pp.consts, pp.cold, pp.limbs, pp.stdKernels⟩)
    (w : ByteArray) (hw : w = pp.words)
    (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (hp : PackHaltsByte P pcByte hi mem bank)
    (inv : PackLoopInv env w pcByte hi mem bank)
    (hf1 : pcByte.toNat + 8 ≤ w.size)
    (k1 k2 : BaseKind) (hft1 : k1.isFallthrough = true)
    (hd : ∃ desc, superDescOfOp? (@pb0 w pcByte hf1) = some desc ∧
      desc.shape = .pair k1 k2) :
    PackStepOutSpec P w pcByte hi mem bank
      (stepSuperPairInv env w pcByte hi mem bank inv hf1 k1 k2 hft1 hd) := by
  have hm := (checkPacked_sound hchk).1
  have hz : w.size < packWordsLimit := hw ▸ checkMeta_words_lt hm
  have hpcB : pcByte = (pcByte >>> 3) * 8 := packHaltsByte_pcByte hm hp
  have hbh : BankHalts P ⟨pcByte >>> 3, hi, mem, bank⟩ := packHaltsByte_bankHalts hm hp
  have hf1' : ((pcByte >>> 3) * 8).toNat + 8 ≤ w.size := hpcB ▸ hf1
  have hd' : ∃ desc, superDescOfOp? (@pb0 w ((pcByte >>> 3) * 8) hf1') = some desc ∧
      desc.shape = .pair k1 k2 := by
    rw [pb0_off_eq hpcB.symm hf1' hf1]; exact hd
  have hinfo := superPair_info hchk hw hbh.bankSafe.hpc hf1' hd'
  have ho2 : pcByte + (8 : USize) = ((pcByte >>> 3) + (1 : USize)) * 8 := by
    rw [pack_pcByte_add8_u, ← hpcB]
  have hf2' := hinfo.2.1
  have hop2 := hinfo.2.2.1
  have hcode1 : P.code.uget (pcByte >>> 3) hbh.bankSafe.hpc =
      decodeBaseWord k1 w pcByte hf1 hz :=
    hinfo.2.2.2.trans (decodeBaseWord_off_eq hpcB.symm hf1' hf1 hz)
  unfold stepSuperPairInv
  apply execSuperPairCore_spec
  intro taken tgtImm hft2 htgt2 hi1 mem1 hhi1 hmem1 hi2 mem2 _ _ haux1 haux2
  have hins1P : VM.InstrSafe P ⟨pcByte >>> 3, hi, mem, [], 0⟩
      (decodeBaseWord k1 w pcByte hf1 hz) :=
    instrSafe_decodeBaseWord_irrel k1 w pcByte hf1 hz (pcByte >>> 3) (pcByte >>> 3)
      hi mem bank.toStack [] bank.retCount 0 (hcode1 ▸ hbh.bankSafe.hins)
  have haux1P := (stepSafeAux_congr_prog (isCallOrRet_decodeBaseWord k1 w pcByte hf1 hz)
    hins1P _ hbh.bankSafe.hmem hbh.bankSafe.hhi).trans haux1
  have hloop1 := stepBank_of_baseAux hbh.bankSafe hcode1 haux1P
  have hp1 := hbh.next hloop1
  have hcode2 : P.code.uget ((pcByte >>> 3) + 1) hp1.bankSafe.hpc =
      decodeBaseWord k2 w (pcByte + 8) (ho2 ▸ hf2') hz :=
    (baseWord_code_at_off hchk hw hp1.bankSafe.hpc hf2' hop2).trans
      (decodeBaseWord_off_eq ho2.symm hf2' (ho2 ▸ hf2') hz)
  have hins2P : VM.InstrSafe P ⟨(pcByte >>> 3) + 1, hi1, mem1, [], 0⟩
      (decodeBaseWord k2 w (pcByte + 8) (ho2 ▸ hf2') hz) :=
    instrSafe_decodeBaseWord_irrel k2 w (pcByte + 8) (ho2 ▸ hf2') hz
      ((pcByte >>> 3) + 1) ((pcByte >>> 3) + 1) hi1 mem1
      bank.toStack [] bank.retCount 0 (hcode2 ▸ hp1.bankSafe.hins)
  have haux2P := (stepSafeAux_congr_prog
    (isCallOrRet_decodeBaseWord k2 w (pcByte + 8) (ho2 ▸ hf2') hz)
    hins2P _ hmem1 hhi1).trans haux2
  have hloop2 := stepBank_of_baseAux hp1.bankSafe hcode2 haux2P
  have hrel : PackedStepRel P ⟨pcByte >>> 3, hi, mem, bank⟩
      (.next (if taken then (tgtImm >>> 3).toUSize else (pcByte >>> 3) + 2) hi2 mem2 bank) :=
    PackedStepRel.trans hbh.bankSafe hloop1 _ (PackedStepRel.one hp1.bankSafe _ hloop2)
  have hpcScale : (if taken then tgtImm.toUSize else pcByte + 16) =
      (if taken then (tgtImm >>> 3).toUSize else (pcByte >>> 3) + 2) <<< 3 := by
    cases taken with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, pack_pc_shl3_u, pack_pcByte_add16_u, ← hpcB]
    | true =>
      simp only [↓reduceIte, pack_pc_shl3_u]
      have hbr2 : k2.isFallthrough = false := by
        cases hfk : k2.isFallthrough with
        | false => rfl
        | true => cases hft2 hfk
      have hal2' := baseWord_tgt_align_at_off hchk hw hp1.bankSafe.hpc hf2' hop2 hbr2
      have hal2 : (simm w (pcByte + 8) (ho2 ▸ hf2') hz &&& 7) = 0 := by
        rw [simm_off_eq ho2 (ho2 ▸ hf2') hf2' hz]; exact hal2'
      rw [htgt2 rfl]
      exact (u32_and7_eq_zero_shr3_mul8 hal2).symm
  dsimp only [PackStepOutSpec]
  refine PackStepSpec.of_packedStepRel fun pc hpcEq hc => ?_
  have hpcSame : pc = pcByte >>> 3 := by
    rw [hpcEq, pack_pcByte_shr3 hm hc.hpc]
  subst hpcSame
  exact ⟨.next (if taken then (tgtImm >>> 3).toUSize else (pcByte >>> 3) + 2) hi2 mem2 bank,
    by dsimp only [bankOutToByte]; rw [hpcScale], hrel⟩


public theorem stepSuperTripleInv_sound {P : Prog} {pp : PackedProg}
    (hchk : checkPacked P pp = true) (env : PackEnv)
    (_henv : env = ⟨pp.fns, pp.consts, pp.cold, pp.limbs, pp.stdKernels⟩)
    (w : ByteArray) (hw : w = pp.words)
    (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (hp : PackHaltsByte P pcByte hi mem bank)
    (inv : PackLoopInv env w pcByte hi mem bank)
    (hf1 : pcByte.toNat + 8 ≤ w.size)
    (k1 k2 k3 : BaseKind) (hft1 : k1.isFallthrough = true) (hft2 : k2.isFallthrough = true)
    (hd : ∃ desc, superDescOfOp? (@pb0 w pcByte hf1) = some desc ∧
      desc.shape = .triple k1 k2 k3) :
    PackStepOutSpec P w pcByte hi mem bank
      (stepSuperTripleInv env w pcByte hi mem bank inv hf1 k1 k2 k3 hft1 hft2 hd) := by
  have hm := (checkPacked_sound hchk).1
  have hz : w.size < packWordsLimit := hw ▸ checkMeta_words_lt hm
  have hpcB : pcByte = (pcByte >>> 3) * 8 := packHaltsByte_pcByte hm hp
  have hbh : BankHalts P ⟨pcByte >>> 3, hi, mem, bank⟩ := packHaltsByte_bankHalts hm hp
  have hf1' : ((pcByte >>> 3) * 8).toNat + 8 ≤ w.size := hpcB ▸ hf1
  have hd' : ∃ desc, superDescOfOp? (@pb0 w ((pcByte >>> 3) * 8) hf1') = some desc ∧
      desc.shape = .triple k1 k2 k3 := by
    rw [pb0_off_eq hpcB.symm hf1' hf1]; exact hd
  have hinfo := superTriple_info hchk hw hbh.bankSafe.hpc hf1' hd'
  have ho2 : pcByte + (8 : USize) = ((pcByte >>> 3) + (1 : USize)) * 8 := by
    rw [pack_pcByte_add8_u, ← hpcB]
  have ho3 : pcByte + (16 : USize) = ((pcByte >>> 3) + (2 : USize)) * 8 := by
    rw [pack_pcByte_add16_u, ← hpcB]
  have hf2' := hinfo.2.1
  have hf3' := hinfo.2.2.1
  have hop2 := hinfo.2.2.2.1
  have hop3 := hinfo.2.2.2.2.1
  have hcode1 : P.code.uget (pcByte >>> 3) hbh.bankSafe.hpc =
      decodeBaseWord k1 w pcByte hf1 hz :=
    hinfo.2.2.2.2.2.trans (decodeBaseWord_off_eq hpcB.symm hf1' hf1 hz)
  unfold stepSuperTripleInv
  apply execSuperTripleCore_spec
  intro taken tgtImm hft3 htgt3 hi1 mem1 hhi1 hmem1 hi2 mem2 hhi2 hmem2
    hi3 mem3 _ _ haux1 haux2 haux3
  have hins1P : VM.InstrSafe P ⟨pcByte >>> 3, hi, mem, [], 0⟩
      (decodeBaseWord k1 w pcByte hf1 hz) :=
    instrSafe_decodeBaseWord_irrel k1 w pcByte hf1 hz (pcByte >>> 3) (pcByte >>> 3)
      hi mem bank.toStack [] bank.retCount 0 (hcode1 ▸ hbh.bankSafe.hins)
  have haux1P := (stepSafeAux_congr_prog (isCallOrRet_decodeBaseWord k1 w pcByte hf1 hz)
    hins1P _ hbh.bankSafe.hmem hbh.bankSafe.hhi).trans haux1
  have hloop1 := stepBank_of_baseAux hbh.bankSafe hcode1 haux1P
  have hp1 := hbh.next hloop1
  have hcode2 : P.code.uget ((pcByte >>> 3) + 1) hp1.bankSafe.hpc =
      decodeBaseWord k2 w (pcByte + 8) (ho2 ▸ hf2') hz :=
    (baseWord_code_at_off hchk hw hp1.bankSafe.hpc hf2' hop2).trans
      (decodeBaseWord_off_eq ho2.symm hf2' (ho2 ▸ hf2') hz)
  have hins2P : VM.InstrSafe P ⟨(pcByte >>> 3) + 1, hi1, mem1, [], 0⟩
      (decodeBaseWord k2 w (pcByte + 8) (ho2 ▸ hf2') hz) :=
    instrSafe_decodeBaseWord_irrel k2 w (pcByte + 8) (ho2 ▸ hf2') hz
      ((pcByte >>> 3) + 1) ((pcByte >>> 3) + 1) hi1 mem1
      bank.toStack [] bank.retCount 0 (hcode2 ▸ hp1.bankSafe.hins)
  have haux2P := (stepSafeAux_congr_prog
    (isCallOrRet_decodeBaseWord k2 w (pcByte + 8) (ho2 ▸ hf2') hz)
    hins2P _ hmem1 hhi1).trans haux2
  have hloop2 := stepBank_of_baseAux hp1.bankSafe hcode2 haux2P
  have hp2 := hp1.next hloop2
  have hcode3 : P.code.uget ((pcByte >>> 3) + 2) hp2.bankSafe.hpc =
      decodeBaseWord k3 w (pcByte + 16) (ho3 ▸ hf3') hz :=
    (baseWord_code_at_off hchk hw hp2.bankSafe.hpc hf3' hop3).trans
      (decodeBaseWord_off_eq ho3.symm hf3' (ho3 ▸ hf3') hz)
  have hins3P : VM.InstrSafe P ⟨(pcByte >>> 3) + 2, hi2, mem2, [], 0⟩
      (decodeBaseWord k3 w (pcByte + 16) (ho3 ▸ hf3') hz) :=
    instrSafe_decodeBaseWord_irrel k3 w (pcByte + 16) (ho3 ▸ hf3') hz
      ((pcByte >>> 3) + 2) ((pcByte >>> 3) + 2) hi2 mem2
      bank.toStack [] bank.retCount 0 (hcode3 ▸ hp2.bankSafe.hins)
  have haux3P := (stepSafeAux_congr_prog
    (isCallOrRet_decodeBaseWord k3 w (pcByte + 16) (ho3 ▸ hf3') hz)
    hins3P _ hmem2 hhi2).trans haux3
  have hloop3 := stepBank_of_baseAux hp2.bankSafe hcode3 haux3P
  have hrel : PackedStepRel P ⟨pcByte >>> 3, hi, mem, bank⟩
      (.next (if taken then (tgtImm >>> 3).toUSize else (pcByte >>> 3) + 3) hi3 mem3 bank) :=
    PackedStepRel.trans hbh.bankSafe hloop1 _
      (PackedStepRel.trans hp1.bankSafe hloop2 _ (PackedStepRel.one hp2.bankSafe _ hloop3))
  have hpcScale : (if taken then tgtImm.toUSize else pcByte + 24) =
      (if taken then (tgtImm >>> 3).toUSize else (pcByte >>> 3) + 3) <<< 3 := by
    cases taken with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, pack_pc_shl3_u, pack_pcByte_add24_u, ← hpcB]
    | true =>
      simp only [↓reduceIte, pack_pc_shl3_u]
      have hbr3 : k3.isFallthrough = false := by
        cases hfk : k3.isFallthrough with
        | false => rfl
        | true => cases hft3 hfk
      have hal3' := baseWord_tgt_align_at_off hchk hw hp2.bankSafe.hpc hf3' hop3 hbr3
      have hal3 : (simm w (pcByte + 16) (ho3 ▸ hf3') hz &&& 7) = 0 := by
        rw [simm_off_eq ho3 (ho3 ▸ hf3') hf3' hz]; exact hal3'
      rw [htgt3 rfl]
      exact (u32_and7_eq_zero_shr3_mul8 hal3).symm
  dsimp only [PackStepOutSpec]
  refine PackStepSpec.of_packedStepRel fun pc hpcEq hc => ?_
  have hpcSame : pc = pcByte >>> 3 := by
    rw [hpcEq, pack_pcByte_shr3 hm hc.hpc]
  subst hpcSame
  exact ⟨.next (if taken then (tgtImm >>> 3).toUSize else (pcByte >>> 3) + 3) hi3 mem3 bank,
    by dsimp only [bankOutToByte]; rw [hpcScale], hrel⟩


private def isPrimaryOp (op : UInt8) : Bool :=
  op == 1 || op == 11 || op == 12 || op == 0 || op == 2 || op == 39 || op == 9 || op == 85 ||
  op == 42 || op == 27 || op == 44 || op == 6 || op == 10 || op == 17 || op == 61 || op == 4 ||
  op == 13 || op == 7 || op == 5 || op == 35 || op == 38 || op == 28 || op == 130 || op == 3 ||
  op == 73 || op == 22 || op == 115 || op == 89 || op == 136 || op == 16 || op == 29 || op == 46 ||
  op == 57 || op == 26 || op == 37 || op == 68 || op == 70 || op == 25 || op == 45 || op == 48 ||
  op == 41 || op == 255

private abbrev secondaryOpsList : List UInt8 :=
  [103, 18, 86, 32, 114, 50, 20, 23, 78, 34, 30, 21, 77, 63, 62, 36, 60, 51, 43, 52, 66, 94, 75,
   90, 74, 31, 24, 53, 56, 47, 8, 65, 40, 67, 112, 33, 96, 19, 113, 119, 81, 64, 58, 105, 102,
   54, 55, 82, 59, 72, 80, 110, 87, 71, 98, 104, 83, 97, 69, 92, 100, 126, 76, 84, 14, 118, 123,
   121, 93, 117, 95, 99, 88, 106, 120, 116, 111, 122, 91, 49, 107, 15, 79, 101, 108, 109, 124,
   125, 128, 129]

private theorem superOp_not_primary_mem (op : UInt8)
    (h : (superDescOfOp? op).isSome = true) (hnp : isPrimaryOp op = false) :
    op ∈ secondaryOpsList := by
  revert op; decide

private theorem validOp_not_primary_mem (op : UInt8)
    (h : op.toNat < 127 ∨ op = 128 ∨ op = 129 ∨ op = 130 ∨ op = 136 ∨ op = 255)
    (hnp : isPrimaryOp op = false) :
    op ∈ secondaryOpsList := by
  revert op; decide

set_option linter.unusedSimpArgs false in
private theorem stepPackSecondary_sound (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (env : PackEnv)
    (henv : env = ⟨pp.fns, pp.consts, pp.cold, pp.limbs, pp.stdKernels⟩)
    (w : ByteArray) (hw : w = pp.words)
    (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (hp : PackHaltsByte P pcByte hi mem bank)
    (inv : PackLoopInv env w pcByte hi mem bank)
    (hf : pcByte.toNat + 8 ≤ w.size)
    (hsec : isPrimaryOp (@pb0 w pcByte hf) = false) :
    PackStepOutSpec P w pcByte hi mem bank
      (stepPackSecondary env w pcByte hi mem bank inv hf) := by
  cases henv; cases hw
  have hm := (checkPacked_sound hchk).1
  have hpcB : pcByte = (pcByte >>> 3) * 8 := packHaltsByte_pcByte hm hp
  have hs := packHaltsByte_bankSafe hm hp
  have hz : pp.words.size < packWordsLimit := checkMeta_words_lt hm
  have hpc := hs.hpc
  let hdecBase (op : UInt8) (hOp : pb0 pp.words hf = op) (hns : superDescOfOp? op = none) :
      decodeWord pp.words pp.consts pp.cold pcByte hf hz = some (P.code.uget (pcByte >>> 3) hpc) :=
    decodeBase_of_op_byte hchk rfl hpc hpcB hf hOp hns
  let stepP (op : UInt8) (a b : BaseKind) (hOp : pb0 pp.words hf = op)
      (h : superDescOfOp? op = some ⟨op, .pair a b⟩)
      (ha : a.isFallthrough = true := by rfl) :=
    stepSuperPairInv_sound hchk ⟨pp.fns, pp.consts, pp.cold, pp.limbs, pp.stdKernels⟩ rfl
      pp.words rfl pcByte hi mem bank hp inv hf a b ha
      ⟨⟨op, .pair a b⟩, by rw [hOp]; exact h, rfl⟩
  let stepT (op : UInt8) (a b c : BaseKind) (hOp : pb0 pp.words hf = op)
      (h : superDescOfOp? op = some ⟨op, .triple a b c⟩)
      (ha : a.isFallthrough = true := by rfl) (hb : b.isFallthrough = true := by rfl) :=
    stepSuperTripleInv_sound hchk ⟨pp.fns, pp.consts, pp.cold, pp.limbs, pp.stdKernels⟩ rfl
      pp.words rfl pcByte hi mem bank hp inv hf a b c ha hb
      ⟨⟨op, .triple a b c⟩, by rw [hOp]; exact h, rfl⟩
  unfold stepPackSecondary
  dsimp only
  split
  · next hOp =>
    pack_br_op hm hpcB (dec_op103 hOp (hdecBase 103 hOp rfl))
      (dec_op103_align hOp (hdecBase 103 hOp rfl))
  · next hOp => pack_op hm hpcB (dec_op18 hOp (hdecBase 18 hOp rfl))
  · next hOp => pack_op hm hpcB (dec_op86 hOp (hdecBase 86 hOp rfl))
  · next hOp => pack_op hm hpcB (dec_op32 hOp (hdecBase 32 hOp rfl))
  · next hOp => pack_op hm hpcB (dec_op114 hOp (hdecBase 114 hOp rfl))
  · next hOp =>
    pack_br_op hm hpcB (dec_op50 hOp (hdecBase 50 hOp rfl))
      (dec_op50_align hOp (hdecBase 50 hOp rfl))
  · next hOp => exact stepP 20 .addI64 .ld4 hOp rfl
  · next hOp => exact stepP 23 .cmpIult32 .jnz hOp rfl
  · next hOp => pack_op hm hpcB (dec_op78 hOp (hdecBase 78 hOp rfl))
  · next hOp =>
    pack_br_op hm hpcB (dec_op34 hOp (hdecBase 34 hOp rfl))
      (dec_op34_align hOp (hdecBase 34 hOp rfl))
  · next hOp => exact stepP 30 .addM64 .ld4 hOp rfl
  · next hOp => pack_op hm hpcB (dec_op21 hOp (hdecBase 21 hOp rfl))
  · next hOp => pack_op hm hpcB (dec_op77 hOp (hdecBase 77 hOp rfl))
  · next hOp => exact stepP 63 .ld4x .st4 hOp rfl
  · next hOp => exact stepP 62 .ld4x .addI64 hOp rfl
  · next hOp => exact stepP 36 .mov .jmp hOp rfl
  · next hOp => exact stepT 60 .addM64 .ld8 .subb hOp rfl
  · next hOp => pack_op hm hpcB (dec_op51 hOp (hdecBase 51 hOp rfl))
  · next hOp => exact stepP 43 .movI32 .movI32 hOp rfl
  · next hOp => exact stepP 52 .addI64 .ld8 hOp rfl
  · next hOp => pack_op hm hpcB (dec_op66 hOp (hdecBase 66 hOp rfl))
  · next hOp => pack_op hm hpcB (dec_op94 hOp (hdecBase 94 hOp rfl))
  · next hOp => pack_op hm hpcB (dec_op75 hOp (hdecBase 75 hOp rfl))
  · next hOp => pack_op hm hpcB (dec_op90 hOp (hdecBase 90 hOp rfl))
  · next hOp => pack_op hm hpcB (dec_op74 hOp (hdecBase 74 hOp rfl))
  · next hOp => pack_op hm hpcB (dec_op31 hOp (hdecBase 31 hOp rfl))
  · next hOp => exact stepP 24 .movI32 .st4 hOp rfl
  · next hOp => exact stepP 53 .lshrI .juge hOp rfl
  · next hOp => exact stepP 56 .cmpIuge32 .jnz hOp rfl
  · next hOp => pack_op hm hpcB (dec_op47 hOp (hdecBase 47 hOp rfl))
  · next hOp => exact stepP 8 .addI32 .jmp hOp rfl
  · next hOp => pack_op hm hpcB (dec_op65 hOp (hdecBase 65 hOp rfl))
  · next hOp => exact stepT 40 .addM64 .movI32 .st1 hOp rfl
  · next hOp =>
    pack_br_op hm hpcB (dec_op67 hOp (hdecBase 67 hOp rfl))
      (dec_op67_align hOp (hdecBase 67 hOp rfl))
  · next hOp =>
    pack_br_op hm hpcB (dec_op112 hOp (hdecBase 112 hOp rfl))
      (dec_op112_align hOp (hdecBase 112 hOp rfl))
  · next hOp => exact stepT 33 .addI32 .shlI64 .addM64 hOp rfl
  · next hOp => pack_op hm hpcB (dec_op96 hOp (hdecBase 96 hOp rfl))
  · next hOp => exact stepP 19 .addI64 .jmp hOp rfl
  · next hOp =>
    pack_br_op hm hpcB (dec_op113 hOp (hdecBase 113 hOp rfl))
      (dec_op113_align hOp (hdecBase 113 hOp rfl))
  · next hOp => pack_op hm hpcB (dec_op119 hOp (hdecBase 119 hOp rfl))
  · next hOp => pack_op hm hpcB (dec_op81 hOp (hdecBase 81 hOp rfl))
  · next hOp => exact stepP 64 .addM64 .ld4x hOp rfl
  · next hOp => pack_op hm hpcB (dec_op58 hOp (hdecBase 58 hOp rfl))
  · next hOp => pack_op hm hpcB (dec_op105 hOp (hdecBase 105 hOp rfl))
  · next hOp => pack_op hm hpcB (dec_op102 hOp (hdecBase 102 hOp rfl))
  · next hOp => exact stepT 54 .addM64 .ld1 .jeqI8 hOp rfl
  · next hOp => exact stepP 55 .movI32 .jmp hOp rfl
  · next hOp => pack_op hm hpcB (dec_op82 hOp (hdecBase 82 hOp rfl))
  · next hOp => exact stepT 59 .st8 .addI32 .jmp hOp rfl
  · next hOp =>
    pack_br_op hm hpcB (dec_op72 hOp (hdecBase 72 hOp rfl))
      (dec_op72_align hOp (hdecBase 72 hOp rfl))
  · next hOp => pack_op hm hpcB (dec_op80 hOp (hdecBase 80 hOp rfl))
  · next hOp => pack_op hm hpcB (dec_op110 hOp (hdecBase 110 hOp rfl))
  · next hOp => pack_op hm hpcB (dec_op87 hOp (hdecBase 87 hOp rfl))
  · next hOp => exact stepT 71 .shlI32 .ld1x .jeqI8 hOp rfl
  · next hOp =>
    pack_br_op hm hpcB (dec_op98 hOp (hdecBase 98 hOp rfl))
      (dec_op98_align hOp (hdecBase 98 hOp rfl))
  · next hOp => pack_op hm hpcB (dec_op104 hOp (hdecBase 104 hOp rfl))
  · next hOp => pack_op hm hpcB (dec_op83 hOp (hdecBase 83 hOp rfl))
  · next hOp =>
    pack_br_op hm hpcB (dec_op97 hOp (hdecBase 97 hOp rfl))
      (dec_op97_align hOp (hdecBase 97 hOp rfl))
  · next hOp => exact stepT 69 .ld4 .addI64 .andI32 hOp rfl
  · next hOp => pack_op hm hpcB (dec_op92 hOp (hdecBase 92 hOp rfl))
  · next hOp => pack_op hm hpcB (dec_op100 hOp (hdecBase 100 hOp rfl))
  · next hOp => pack_op hm hpcB (dec_op126 hOp (hdecBase 126 hOp rfl))
  · next hOp => exact stepT 76 .ld4x .ld1x .jneI8 hOp rfl
  · next hOp => pack_op hm hpcB (dec_op84 hOp (hdecBase 84 hOp rfl))
  · next hOp => exact stepT 14 .shlI64 .or .st8 hOp rfl
  · next hOp => pack_op hm hpcB (dec_op118 hOp (hdecBase 118 hOp rfl))
  · next hOp => pack_op hm hpcB (dec_op123 hOp (hdecBase 123 hOp rfl))
  · next hOp => pack_op hm hpcB (dec_op121 hOp (hdecBase 121 hOp rfl))
  · next hOp => pack_op hm hpcB (dec_op93 hOp (hdecBase 93 hOp rfl))
  · next hOp => pack_op hm hpcB (dec_op117 hOp (hdecBase 117 hOp rfl))
  · next hOp => pack_op hm hpcB (dec_op95 hOp (hdecBase 95 hOp rfl))
  · next hOp => pack_op hm hpcB (dec_op99 hOp (hdecBase 99 hOp rfl))
  · next hOp =>
    dsimp only [packSet1, PackStepOutSpec]
    refine PackStepSpec.of_packedStepRel fun pc hpcEq hc => ?_
    have hpcSame : pc = pcByte >>> 3 := by rw [hpcEq, pack_pcByte_shr3 hm hc.hpc]
    subst hpcSame
    refine ⟨stepBank P ⟨pcByte >>> 3, hi, mem, bank⟩ hc, ?_, PackedStepRel.one hc _ rfl⟩
    have h := dec_op88 hOp (hdecBase 88 hOp rfl)
    rw [stepBank_of_instr_eq hc h (cast_hins h hc.hins)]
    dsimp only [bankOutToByte, BankOut.ofLoopOut, stepBankAux, isCallOrRet,
      VM.stepSafeAux]
    simp only [pg2, vmEvalCmp_eq_sge8, pcByte_add8_eq_shl3 hpcB]
    rfl
  · next hOp => pack_op hm hpcB (dec_op106 hOp (hdecBase 106 hOp rfl))
  · next hOp => pack_op hm hpcB (dec_op120 hOp (hdecBase 120 hOp rfl))
  · next hOp => pack_op hm hpcB (dec_op116 hOp (hdecBase 116 hOp rfl))
  · next hOp => pack_op hm hpcB (dec_op111 hOp (hdecBase 111 hOp rfl))
  · next hOp => pack_op hm hpcB (dec_op122 hOp (hdecBase 122 hOp rfl))
  · next hOp =>
    pack_br_op hm hpcB (dec_op91 hOp (hdecBase 91 hOp rfl))
      (dec_op91_align hOp (hdecBase 91 hOp rfl))
  · next hOp => exact stepT 49 .st8 .addI64 .jmp hOp rfl
  · next hOp => pack_op hm hpcB (dec_op107 hOp (hdecBase 107 hOp rfl))
  · next hOp => exact stepT 15 .lshrI .addI64 .jmp hOp rfl
  · next hOp => exact stepT 79 .ld1x .cmpIsge8 .jnz hOp rfl
  · next hOp => pack_op hm hpcB (dec_op101 hOp (hdecBase 101 hOp rfl))
  · next hOp => pack_op hm hpcB (dec_op108 hOp (hdecBase 108 hOp rfl))
  · next hOp => pack_op hm hpcB (dec_op109 hOp (hdecBase 109 hOp rfl))
  · next hOp => pack_op hm hpcB (dec_op124 hOp (hdecBase 124 hOp rfl))
  · next hOp => pack_op hm hpcB (dec_op125 hOp (hdecBase 125 hOp rfl))
  · next hOp => exact ⟨hf, Or.inl hOp⟩
  · next hOp => exact ⟨hf, Or.inr (Or.inl hOp)⟩
  · exfalso
    have hns : superDescOfOp? (pb0 pp.words hf) = none := by
      cases hsop : superDescOfOp? (pb0 pp.words hf) with
      | none => rfl
      | some d =>
        exfalso
        have hmem := superOp_not_primary_mem (pb0 pp.words hf) (by simp [hsop]) hsec
        simp only [secondaryOpsList, List.mem_cons, List.not_mem_nil, or_false] at hmem
        repeat (rcases hmem with h | hmem; · exact absurd h (by assumption))
        exact absurd hmem (by assumption)
    have hdec := decodeBase_of_op_byte hchk rfl hpc hpcB hf rfl hns
    have hval := decodeWord_op_valid hdec
    have hmem := validOp_not_primary_mem (pb0 pp.words hf) (by
      rcases hval with ⟨hlt, _⟩ | h128 | h129 | h130 | h136 | h255
      · exact Or.inl hlt
      · exact Or.inr (Or.inl h128)
      · exact Or.inr (Or.inr (Or.inl h129))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h130)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h136))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h255))))) hsec
    simp only [secondaryOpsList, List.mem_cons, List.not_mem_nil, or_false] at hmem
    repeat (rcases hmem with h | hmem; · exact absurd h (by assumption))
    exact absurd hmem (by assumption)

/-- Unified semantic step soundness (`PackStepSpec`): `stepPacked` preserves `pcByte = pc * 8`,
strictly decreases `VM.SafeHaltsIn` step count, preserves `PackStateRel` and `mem.size`, and
preserves `VM.runSafeSlow` across base ops, STLF-free superops, `128 = LimbKernel`, and
`129 = NatDivKernel`. -/
public theorem stepPacked_sound (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (env : PackEnv)
    (henv : env = ⟨pp.fns, pp.consts, pp.cold, pp.limbs, pp.stdKernels⟩)
    (w : ByteArray) (hw : w = pp.words)
    (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (hp : PackHaltsByte P pcByte hi mem bank)
    (inv : PackLoopInv env w pcByte hi mem bank) :
    PackStepOutSpec P w pcByte hi mem bank
      (stepPacked env w pcByte hi mem bank inv) := by
  cases henv; cases hw
  have hm := (checkPacked_sound hchk).1
  have hpcB : pcByte = (pcByte >>> 3) * 8 := packHaltsByte_pcByte hm hp
  have hs := packHaltsByte_bankSafe hm hp
  have hz : pp.words.size < packWordsLimit := checkMeta_words_lt hm
  have hpc := hs.hpc
  have hf : pcByte.toNat + 8 ≤ pp.words.size := by
    rw [hpcB, pack_pc_mul8_toNat hm hpc, checkMeta_words_size hm]; omega
  let hdecBase (op : UInt8) (hOp : pb0 pp.words hf = op) (hns : superDescOfOp? op = none) :
      decodeWord pp.words pp.consts pp.cold pcByte hf hz = some (P.code.uget (pcByte >>> 3) hpc) :=
    decodeBase_of_op_byte hchk rfl hpc hpcB hf hOp hns
  let stepP (op : UInt8) (a b : BaseKind) (hOp : pb0 pp.words hf = op)
      (h : superDescOfOp? op = some ⟨op, .pair a b⟩)
      (ha : a.isFallthrough = true := by rfl) :=
    stepSuperPairInv_sound hchk ⟨pp.fns, pp.consts, pp.cold, pp.limbs, pp.stdKernels⟩ rfl
      pp.words rfl pcByte hi mem bank hp inv hf a b ha
      ⟨⟨op, .pair a b⟩, by rw [hOp]; exact h, rfl⟩
  let stepT (op : UInt8) (a b c : BaseKind) (hOp : pb0 pp.words hf = op)
      (h : superDescOfOp? op = some ⟨op, .triple a b c⟩)
      (ha : a.isFallthrough = true := by rfl) (hb : b.isFallthrough = true := by rfl) :=
    stepSuperTripleInv_sound hchk ⟨pp.fns, pp.consts, pp.cold, pp.limbs, pp.stdKernels⟩ rfl
      pp.words rfl pcByte hi mem bank hp inv hf a b c ha hb
      ⟨⟨op, .triple a b c⟩, by rw [hOp]; exact h, rfl⟩
  unfold stepPacked
  dsimp only
  split
  · next hOp =>
    pack_br_op hm hpcB (dec_op1 hOp (hdecBase 1 hOp rfl))
      (dec_op1_align hOp (hdecBase 1 hOp rfl))
  · next hOp => pack_op hm hpcB (dec_op11 hOp (hdecBase 11 hOp rfl))
  · next hOp => pack_op hm hpcB (dec_op12 hOp (hdecBase 12 hOp rfl))
  · next hOp =>
    pack_br_op hm hpcB (dec_op0 hOp (hdecBase 0 hOp rfl))
      (dec_op0_align hOp (hdecBase 0 hOp rfl))
  · next hOp => exact stepT 2 .shlI64 .addM64 .ld8 hOp rfl
  · next hOp => pack_op hm hpcB (dec_op39 hOp (hdecBase 39 hOp rfl))
  · next hOp => pack_op hm hpcB (dec_op9 hOp (hdecBase 9 hOp rfl))
  · next hOp => pack_op hm hpcB (dec_op85 hOp (hdecBase 85 hOp rfl))
  · next hOp => pack_op hm hpcB (dec_op42 hOp (hdecBase 42 hOp rfl))
  · next hOp =>
    pack_br_op hm hpcB (dec_op27 hOp (hdecBase 27 hOp rfl))
      (dec_op27_align hOp (hdecBase 27 hOp rfl))
  · next hOp => pack_op hm hpcB (dec_op44 hOp (hdecBase 44 hOp rfl))
  · next hOp => pack_op hm hpcB (dec_op6 hOp (hdecBase 6 hOp rfl))
  · next hOp => pack_op hm hpcB (dec_op10 hOp (hdecBase 10 hOp rfl))
  · next hOp => pack_op hm hpcB (dec_op17 hOp (hdecBase 17 hOp rfl))
  · next hOp =>
    pack_br_op hm hpcB (dec_op61 hOp (hdecBase 61 hOp rfl))
      (dec_op61_align hOp (hdecBase 61 hOp rfl))
  · next hOp => pack_op hm hpcB (dec_op4 hOp (hdecBase 4 hOp rfl))
  · next hOp =>
    pack_br_op hm hpcB (dec_op13 hOp (hdecBase 13 hOp rfl))
      (dec_op13_align hOp (hdecBase 13 hOp rfl))
  · next hOp => exact stepT 7 .shlI64 .addM64 .ld4 hOp rfl
  · next hOp => exact stepP 5 .shlI64 .addM64 hOp rfl
  · next hOp =>
    pack_br_op hm hpcB (dec_op35 hOp (hdecBase 35 hOp rfl))
      (dec_op35_align hOp (hdecBase 35 hOp rfl))
  · next hOp => exact stepT 38 .addM64 .ld8 .st8 hOp rfl
  · next hOp => pack_op hm hpcB (dec_op28 hOp (hdecBase 28 hOp rfl))
  · next hOp => exact ⟨hf, Or.inr (Or.inr (Or.inl hOp))⟩
  · next hOp =>
    pack_br_op hm hpcB (dec_op3 hOp (hdecBase 3 hOp rfl))
      (dec_op3_align hOp (hdecBase 3 hOp rfl))
  · next hOp => exact stepP 73 .addM64 .ld8 hOp rfl
  · next hOp => pack_op hm hpcB (dec_op22 hOp (hdecBase 22 hOp rfl))
  · next hOp => pack_op hm hpcB (dec_op115 hOp (hdecBase 115 hOp rfl))
  · next hOp => pack_op hm hpcB (dec_op89 hOp (hdecBase 89 hOp rfl))
  · next hOp => pack_op hm hpcB (dec_op136 hOp (hdecBase 136 hOp rfl))
  · next hOp => pack_op hm hpcB (dec_op16 hOp (hdecBase 16 hOp rfl))
  · next hOp => pack_op hm hpcB (dec_op29 hOp (hdecBase 29 hOp rfl))
  · next hOp =>
    pack_br_op hm hpcB (dec_op46 hOp (hdecBase 46 hOp rfl))
      (dec_op46_align hOp (hdecBase 46 hOp rfl))
  · next hOp => pack_op hm hpcB (dec_op57 hOp (hdecBase 57 hOp rfl))
  · next hOp => pack_op hm hpcB (dec_op26 hOp (hdecBase 26 hOp rfl))
  · next hOp => pack_op hm hpcB (dec_op37 hOp (hdecBase 37 hOp rfl))
  · next hOp => exact ⟨hf, hOp⟩
  · next hOp => exact ⟨hf, hOp⟩
  · next hOp => pack_op hm hpcB (dec_op25 hOp (hdecBase 25 hOp rfl))
  · next hOp =>
    dsimp only [PackStepOutSpec]
    refine PackStepSpec.of_packedStepRel fun pc hpcEq hc => ?_
    have hpcSame : pc = pcByte >>> 3 := by rw [hpcEq, pack_pcByte_shr3 hm hc.hpc]
    subst hpcSame
    refine ⟨stepBank P ⟨pcByte >>> 3, hi, mem, bank⟩ hc, ?_, PackedStepRel.one hc _ rfl⟩
    rw [stepBank_of_instr_eq hc (dec_op45 hOp (hdecBase 45 hOp rfl)) (by trivial)]
    dsimp only [bankOutToByte, BankOut.ofLoopOut, stepBankAux, isCallOrRet, VM.stepSafeAux]
    simp only [↓reduceDIte]
    rw [imm_eq_shr3_shl3 (dec_op45_align hOp (hdecBase 45 hOp rfl))]
  · next hOp => pack_op hm hpcB (dec_op48 hOp (hdecBase 48 hOp rfl))
  · next hOp => pack_op hm hpcB (dec_op41 hOp (hdecBase 41 hOp rfl))
  · next hOp => exact ⟨hf, Or.inr (Or.inr (Or.inr hOp))⟩
  · exact stepPackSecondary_sound P pp hchk
      ⟨pp.fns, pp.consts, pp.cold, pp.limbs, pp.stdKernels⟩ rfl pp.words rfl
      pcByte hi mem bank hp inv _ (by
        unfold isPrimaryOp
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        (repeat' apply And.intro) <;> assumption)
end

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
      have hn' := packLoopInv_step_next inv fun P pp hchk henv hw hpB => by
        have hso := stepPackLimb_sound P pp hchk env henv w hw pcByte hi mem bank hpB hf hOp
        rw [← hEqOut P pp hchk henv hw hpB, hres] at hso; exact hso
      k env w pcByte' hi'' mem'' bank' hn'.1 hn'.2
  if hdir : bank.dirtyOk = true && System.Platform.numBits == 64 then
    let lIdxU := (pb1 w pcByte hf hz).toUSize
    let fIdxU := (pfn23 w pcByte hf hz).toUSize
    have hl : lIdxU.toNat < env.limbs.size := by
      obtain ⟨P, pp, hchk, henv, hw, hpB⟩ := inv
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
      obtain ⟨P, pp, hchk, henv, hw, hpB⟩ := inv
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
      have hn' := packLoopInv_step_next inv fun P pp hchk henv hw hpB => by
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
      have hn' := packLoopInv_step_next inv fun P pp hchk henv hw hpB => by
        have hso := stepPackNatDiv_sound P pp hchk env henv w hw pcByte hi mem bank hpB hf hOp
        rw [← hEqOut P pp hchk henv hw hpB, hres] at hso; exact hso
      k env w pcByte' hi' mem' bank' hn'.1 hn'.2
  if hrc : bank.retCount = 0 then
    match hrun : natDivModBankStep hi mem bank hhi hmem hbank (callBankOk_head_ret0 hbank hrc) with
    | some (.done rs mem') => (rs, mem')
    | some (.next pc' hi' mem' bank') =>
      have hn' := packLoopInv_step_next inv fun P pp hchk henv hw hpB => by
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
    have hn' := packLoopInv_step_next inv fun P pp hchk henv hw hpB => by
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
  have hn' := packLoopInv_step_next inv fun P pp hchk henv hw hpB => by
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
  obtain ⟨P, pp, hchk, henv, hw, hpB⟩ := inv
  have hm := (checkPacked_sound hchk).1
  have hpcB := packHaltsByte_pcByte hm hpB
  have hs := packHaltsByte_bankSafe hm hpB
  have hf' : ((pcByte >>> 3) * 8).toNat + 8 ≤ pp.words.size := by rw [← hw, ← hpcB]; exact hf
  have hOp' : @pb0 pp.words ((pcByte >>> 3) * 8) hf' = stdKernelOpcode := by
    subst hw; exact (pb0_off_eq hpcB.symm hf' hf).trans hOp
  have hstd := checkPacked_stdKernel_sound hchk hs.hpc hOp'
  have h1 : (pfn23 w pcByte hf (packLoopInv_props ⟨P, pp, hchk, henv, hw, hpB⟩).2.2.2.1).toNat <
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
      (pfn23 w pcByte hf (packLoopInv_props ⟨P, pp, hchk, henv, hw, hpB⟩).2.2.2.1).toUSize hk =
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
    have hn' := packLoopInv_step_next inv fun P pp hchk henv hw hpB => by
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
    have hn' := packLoopInv_step_next inv fun P pp hchk henv hw hpB => by
      have hso := stepPacked_sound P pp hchk env henv w hw pcByte hi mem bank hpB inv
      rw [hres] at hso; exact hso
    runPackedLoop env w pcByte' hi' mem' bank' hn'.1
  | .doCall =>
    have hOp : ∃ hf : pcByte.toNat + 8 ≤ w.size, pb0 w hf = 70 := by
      obtain ⟨P, pp, hchk, henv, hw, hpB⟩ := inv
      have hso := stepPacked_sound P pp hchk env henv w hw pcByte hi mem bank hpB
        ⟨P, pp, hchk, henv, hw, hpB⟩
      rw [hres] at hso; exact hso
    CallBank.execCallK env w pcByte hi mem bank inv hOp
      fun env' w' pcByte' hi' mem' bank' inv' _hlt =>
        runPackedLoop env' w' pcByte' hi' mem' bank' inv'
  | .doRet =>
    have hOp : ∃ hf : pcByte.toNat + 8 ≤ w.size, pb0 w hf = 68 := by
      obtain ⟨P, pp, hchk, henv, hw, hpB⟩ := inv
      have hso := stepPacked_sound P pp hchk env henv w hw pcByte hi mem bank hpB
        ⟨P, pp, hchk, henv, hw, hpB⟩
      rw [hres] at hso; exact hso
    CallBank.execRetK env w pcByte hi mem bank inv hOp
      fun env' w' pcByte' hi' mem' bank' inv' _hlt =>
        runPackedLoop env' w' pcByte' hi' mem' bank' inv'
  | .doKernel =>
    have hOp : ∃ hf : pcByte.toNat + 8 ≤ w.size,
        pb0 w hf = limbOpcode ∨ pb0 w hf = natDivOpcode ∨ pb0 w hf = stdKernelOpcode ∨
          pb0 w hf = 255 := by
      obtain ⟨P, pp, hchk, henv, hw, hpB⟩ := inv
      have hso := stepPacked_sound P pp hchk env henv w hw pcByte hi mem bank hpB
        ⟨P, pp, hchk, henv, hw, hpB⟩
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
          ⟨P, pp, hchk, rfl, rfl, packHaltsByte_of_packStateRel h0 hrel⟩
      | none =>
        runPackedLoop env pp.words pcByte hi mem
          (CallBank.ofSavedFrames [] retCount false)
          ⟨P, pp, hchk, rfl, rfl, packHaltsByte_of_packStateRel h0 (packStateRel_of_prefix_init h0)⟩
    | s0 :: rest, h0 =>
      runPackedLoop env pp.words pcByte hi mem
        (CallBank.ofSavedFrames (s0 :: rest) retCount false)
        ⟨P, pp, hchk, rfl, rfl, packHaltsByte_of_packStateRel h0 (packStateRel_of_prefix_init h0)⟩
  else
    runPackedLoop env pp.words pcByte hi mem
      (CallBank.ofSavedFrames stk retCount false)
      ⟨P, pp, hchk, rfl, rfl, packHaltsByte_of_packStateRel h (packStateRel_of_prefix_init h)⟩

end LeanQbe.T.FastInterp
