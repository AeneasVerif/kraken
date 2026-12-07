/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Pack64VMStep
public import LeanQbe.T.FastInterp.VM
public import LeanQbe.T.FastInterp.CallBankLiveLemmas
import LeanQbe.T.FastInterp.AVMFrameLemmas

/-!
# Fuel-Free Packed 8-Byte Bytecode VM Soundness & Loop (`Pack64VM`)

Re-exports `Pack64VMStep` and proves `stepPackSecondary_sound`, `stepPacked_sound`, and the
fuel-free `runPackedLoop` / `runPackedSafe` entry points over single-bundle 6-arg `CallBank`
(supporting `dirtyOk` unzeroed frame reuse gated by `Fuse.checkProgLiveEntry` and `PackEnv.limbs`
side-table).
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
    (pc : USize) (hi mem : ByteArray) (bank : CallBank) (cond : Bool) :
    packBr w o hf hz pc hi mem bank cond =
    .next (if cond then (pimm w o hf hz).toUSize else pc + 1) hi mem bank := by
  cases cond <;> rfl

private theorem if_next_eq_next_if {p : Prop} [Decidable p]
    (pc1 pc2 : USize) (hi mem : ByteArray) (bank : CallBank) :
    (if p then BankOut.next pc1 hi mem bank else .next pc2 hi mem bank) =
    .next (if p then pc1 else pc2) hi mem bank := by
  by_cases h : p <;> simp [h]

private theorem stepPackCold_eq_stepBank {P : Prog} {env : PackEnv} (hfns : env.fns = P.fns)
    {c : BankCfg} (hc : BankSafe P c)
    {idx : UInt32} (hidx : idx.toNat < env.cold.size)
    (heq : env.cold[idx.toNat]'hidx = P.code.uget c.pc hc.hpc)
    (hsafe : VM.InstrSafe P c.toState (env.cold[idx.toNat]'hidx)) :
    stepPackCold P env hfns c.pc c.hi c.mem c.bank hc.hmem hc.hhi hc.hbank idx hidx hsafe =
      stepBank P c hc := by
  unfold stepPackCold
  have h1 : P.code.uget c.pc hc.hpc = env.cold.uget idx.toUSize (pack_u32_toUSize_lt hidx) := by
    simpa [Array.uget, UInt32.toNat_toUSize] using heq.symm
  rw [stepBank_of_instr_eq hc h1 (by simpa [Array.uget, UInt32.toNat_toUSize] using hsafe)]
  rcases env with ⟨fns, consts, cold, limbs⟩
  dsimp only at hfns hsafe ⊢
  subst hfns
  rfl

private theorem callBank_execCall_congr_fns {P : Prog} {fns : Array FnInfo} (hfns : fns = P.fns)
    (pc : USize) (hi : ByteArray) (bank : CallBank) (fnIdx : UInt32) (ab rb : Slot)
    (hhi : hi.size < USize.size) (hbank : CallBankOk bank)
    (h1 : fnIdx.toNat < fns.size) (h2 : Frame.SliceOk hi ab (fns[fnIdx.toNat]'h1).arity)
    (h3 : (fns[fnIdx.toNat]'h1).arity.toNat ≤ (fns[fnIdx.toNat]'h1).numSlots.toNat)
    (h1' : fnIdx.toNat < P.fns.size) (h2' : Frame.SliceOk hi ab (P.fns[fnIdx.toNat]'h1').arity)
    (h3' : (P.fns[fnIdx.toNat]'h1').arity.toNat ≤ (P.fns[fnIdx.toNat]'h1').numSlots.toNat) :
    CallBank.execCall fns pc hi bank fnIdx ab rb hhi hbank h1 h2 h3 =
      CallBank.execCall P.fns pc hi bank fnIdx ab rb hhi hbank h1' h2' h3' := by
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
    | (dsimp only [stepBankAux, isCallOrRet, VM.stepSafeAux, VM.vmEvalSext, VM.vmEvalAshrI,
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

local macro "pack_op" hs:term:max hdec:term:max : tactic =>
  `(tactic| (
    have hs_ := $hs
    refine PackedStepRel.one hs_ _ (by
      have h_ins := $hdec
      rw [stepBank_of_instr_eq hs_ h_ins (cast_hins h_ins hs_.hins)]
      all_goals first | (pack_close; done) | rfl)))

set_option linter.unusedSimpArgs false in
private theorem stepPackSecondary_sound (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (env : PackEnv)
    (henv : env = ⟨pp.fns, pp.consts, pp.cold, pp.limbs⟩) (w : ByteArray) (hw : w = pp.words)
    (pc : USize) (hi mem : ByteArray) (bank : CallBank)
    (hp : BankHalts P ⟨pc, hi, mem, bank⟩)
    (hf : (pc * 8).toNat + 8 ≤ w.size)
    (hsec : 40 < (@pb0 w (pc * 8) hf).toNat ∧ @pb0 w (pc * 8) hf ≠ 255) :
    PackedStepRel P ⟨pc, hi, mem, bank⟩
      (stepPackSecondary P pp hchk env henv w hw pc hi mem bank hp hf) := by
  cases henv; cases hw
  have hs := hp.bankSafe
  have hm := (checkPacked_sound hchk).1
  have hz : pp.words.size < packWordsLimit := checkMeta_words_lt hm
  have hpc := hs.hpc
  let hdecBase (op : UInt8) (hOp : pb0 pp.words hf = op) (hns : superDescOfOp? op = none) :
      decodeWord pp.words pp.consts pp.cold (pc * 8) hf hz = some (P.code.uget pc hpc) :=
    decodeBase_of_op hchk rfl hpc hf hOp hns
  let stepP (op : UInt8) (a b : BaseKind) (hOp : pb0 pp.words hf = op)
      (h : superDescOfOp? op = some ⟨op, .pair a b⟩)
      (ha : a.isFallthrough = true := by rfl) :=
    stepSuperPair_sound P pp hchk pp.words rfl pc hi mem bank hp hf a b ha
      ⟨⟨op, .pair a b⟩, by rw [hOp]; exact h, rfl⟩
  let stepT (op : UInt8) (a b c : BaseKind) (hOp : pb0 pp.words hf = op)
      (h : superDescOfOp? op = some ⟨op, .triple a b c⟩)
      (ha : a.isFallthrough = true := by rfl) (hb : b.isFallthrough = true := by rfl) :=
    stepSuperTriple_sound P pp hchk pp.words rfl pc hi mem bank hp hf a b c ha hb
      ⟨⟨op, .triple a b c⟩, by rw [hOp]; exact h, rfl⟩
  unfold stepPackSecondary
  dsimp only
  split
  · next hOp => pack_op hs (dec_op41 hOp (hdecBase 41 hOp rfl))
  · next hOp => pack_op hs (dec_op42 hOp (hdecBase 42 hOp rfl))
  · next hOp => exact stepP 43 .movI32 .movI32 hOp rfl
  · next hOp => pack_op hs (dec_op44 hOp (hdecBase 44 hOp rfl))
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      rw [stepBank_of_instr_eq hs (dec_op45 hOp (hdecBase 45 hOp rfl)) (by trivial)]
      dsimp only [stepBankAux, isCallOrRet, VM.stepSafeAux]; rfl
    )
  · next hOp => pack_op hs (dec_op46 hOp (hdecBase 46 hOp rfl))
  · next hOp => pack_op hs (dec_op47 hOp (hdecBase 47 hOp rfl))
  · next hOp => pack_op hs (dec_op48 hOp (hdecBase 48 hOp rfl))
  · next hOp => exact stepT 49 .st8 .addI64 .jmp hOp rfl
  · next hOp => pack_op hs (dec_op50 hOp (hdecBase 50 hOp rfl))
  · next hOp => pack_op hs (dec_op51 hOp (hdecBase 51 hOp rfl))
  · next hOp => exact stepP 52 .addI64 .ld8 hOp rfl
  · next hOp => exact stepP 53 .lshrI .juge hOp rfl
  · next hOp => exact stepT 54 .addM64 .ld1 .jeqI8 hOp rfl
  · next hOp => exact stepP 55 .movI32 .jmp hOp rfl
  · next hOp => exact stepP 56 .cmpIuge32 .jnz hOp rfl
  · next hOp => pack_op hs (dec_op57 hOp (hdecBase 57 hOp rfl))
  · next hOp => pack_op hs (dec_op58 hOp (hdecBase 58 hOp rfl))
  · next hOp => exact stepT 59 .st8 .addI32 .jmp hOp rfl
  · next hOp => exact stepT 60 .addM64 .ld8 .subb hOp rfl
  · next hOp => pack_op hs (dec_op61 hOp (hdecBase 61 hOp rfl))
  · next hOp => exact stepP 62 .ld4x .addI64 hOp rfl
  · next hOp => exact stepP 63 .ld4x .st4 hOp rfl
  · next hOp => exact stepP 64 .addM64 .ld4x hOp rfl
  · next hOp => pack_op hs (dec_op65 hOp (hdecBase 65 hOp rfl))
  · next hOp => pack_op hs (dec_op66 hOp (hdecBase 66 hOp rfl))
  · next hOp => pack_op hs (dec_op67 hOp (hdecBase 67 hOp rfl))
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op68 hOp (hdecBase 68 hOp rfl)
      rw [stepBank_of_instr_eq hs h (cast_hins h hs.hins)]
      dsimp only [stepBankAux, isCallOrRet]; rfl
    )
  · next hOp => exact stepT 69 .ld4 .addI64 .andI32 hOp rfl
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op70 hOp (hdecBase 70 hOp rfl)
      have hcall := cast_hins h hs.hins
      have hfns_eq := checkMeta_fns_eq hm
      rw [stepBank_of_instr_eq hs h hcall]
      dsimp only [stepBankAux, isCallOrRet]
      simp only [Bool.true_eq_false, ↓reduceDIte]
      have hce := callBank_execCall_congr_fns hfns_eq
        pc hi bank (pimm pp.words (pc * 8) hf hz) (ps1 pp.words (pc * 8) hf hz)
        (ps2 pp.words (pc * 8) hf hz) hs.hhi hs.hbank
        (pack_call_arg hfns_eq hcall) (pack_call_slice hfns_eq hcall) (pack_call_ar hfns_eq hcall)
        hcall.1 (hcall.2 hcall.1).1 (hcall.2 hcall.1).2
      rw [hce]
    )
  · next hOp => exact stepT 71 .shlI32 .ld1x .jeqI8 hOp rfl
  · next hOp => pack_op hs (dec_op72 hOp (hdecBase 72 hOp rfl))
  · next hOp => exact stepP 73 .addM64 .ld8 hOp rfl
  · next hOp => pack_op hs (dec_op74 hOp (hdecBase 74 hOp rfl))
  · next hOp => pack_op hs (dec_op75 hOp (hdecBase 75 hOp rfl))
  · next hOp => exact stepT 76 .ld4x .ld1x .jneI8 hOp rfl
  · next hOp => pack_op hs (dec_op77 hOp (hdecBase 77 hOp rfl))
  · next hOp => pack_op hs (dec_op78 hOp (hdecBase 78 hOp rfl))
  · next hOp => exact stepT 79 .ld1x .cmpIsge8 .jnz hOp rfl
  · next hOp => pack_op hs (dec_op80 hOp (hdecBase 80 hOp rfl))
  · next hOp => pack_op hs (dec_op81 hOp (hdecBase 81 hOp rfl))
  · next hOp => pack_op hs (dec_op82 hOp (hdecBase 82 hOp rfl))
  · next hOp => pack_op hs (dec_op83 hOp (hdecBase 83 hOp rfl))
  · next hOp => pack_op hs (dec_op84 hOp (hdecBase 84 hOp rfl))
  · next hOp => pack_op hs (dec_op85 hOp (hdecBase 85 hOp rfl))
  · next hOp => pack_op hs (dec_op86 hOp (hdecBase 86 hOp rfl))
  · next hOp => pack_op hs (dec_op87 hOp (hdecBase 87 hOp rfl))
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op88 hOp (hdecBase 88 hOp rfl)
      rw [stepBank_of_instr_eq hs h (cast_hins h hs.hins)]
      dsimp only [stepBankAux, isCallOrRet, VM.stepSafeAux, packSet1]
      simp only [pg2, vmEvalCmp_eq_sge8]
      rfl
    )
  · next hOp => pack_op hs (dec_op89 hOp (hdecBase 89 hOp rfl))
  · next hOp => pack_op hs (dec_op90 hOp (hdecBase 90 hOp rfl))
  · next hOp => pack_op hs (dec_op91 hOp (hdecBase 91 hOp rfl))
  · next hOp => pack_op hs (dec_op92 hOp (hdecBase 92 hOp rfl))
  · next hOp => pack_op hs (dec_op93 hOp (hdecBase 93 hOp rfl))
  · next hOp => pack_op hs (dec_op94 hOp (hdecBase 94 hOp rfl))
  · next hOp => pack_op hs (dec_op95 hOp (hdecBase 95 hOp rfl))
  · next hOp => pack_op hs (dec_op96 hOp (hdecBase 96 hOp rfl))
  · next hOp => pack_op hs (dec_op97 hOp (hdecBase 97 hOp rfl))
  · next hOp => pack_op hs (dec_op98 hOp (hdecBase 98 hOp rfl))
  · next hOp => pack_op hs (dec_op99 hOp (hdecBase 99 hOp rfl))
  · next hOp => pack_op hs (dec_op100 hOp (hdecBase 100 hOp rfl))
  · next hOp => pack_op hs (dec_op101 hOp (hdecBase 101 hOp rfl))
  · next hOp => pack_op hs (dec_op102 hOp (hdecBase 102 hOp rfl))
  · next hOp => pack_op hs (dec_op103 hOp (hdecBase 103 hOp rfl))
  · next hOp => pack_op hs (dec_op104 hOp (hdecBase 104 hOp rfl))
  · next hOp => pack_op hs (dec_op105 hOp (hdecBase 105 hOp rfl))
  · next hOp => pack_op hs (dec_op106 hOp (hdecBase 106 hOp rfl))
  · next hOp => pack_op hs (dec_op107 hOp (hdecBase 107 hOp rfl))
  · next hOp => pack_op hs (dec_op108 hOp (hdecBase 108 hOp rfl))
  · next hOp => pack_op hs (dec_op109 hOp (hdecBase 109 hOp rfl))
  · next hOp => pack_op hs (dec_op110 hOp (hdecBase 110 hOp rfl))
  · next hOp => pack_op hs (dec_op111 hOp (hdecBase 111 hOp rfl))
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op112 hOp (hdecBase 112 hOp rfl)
      rw [stepBank_of_instr_eq hs h (cast_hins h hs.hins)]
      rw [packBr_eq, br_decide_eq]; dsimp only [stepBankAux, isCallOrRet, VM.stepSafeAux]
      unfold pg1 pg2; rfl
    )
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op113 hOp (hdecBase 113 hOp rfl)
      rw [stepBank_of_instr_eq hs h (cast_hins h hs.hins)]
      rw [packBr_eq, br_decide_eq]; dsimp only [stepBankAux, isCallOrRet, VM.stepSafeAux]
      unfold pg1; rfl
    )
  · next hOp => pack_op hs (dec_op114 hOp (hdecBase 114 hOp rfl))
  · next hOp => pack_op hs (dec_op115 hOp (hdecBase 115 hOp rfl))
  · next hOp => pack_op hs (dec_op116 hOp (hdecBase 116 hOp rfl))
  · next hOp => pack_op hs (dec_op117 hOp (hdecBase 117 hOp rfl))
  · next hOp => pack_op hs (dec_op118 hOp (hdecBase 118 hOp rfl))
  · next hOp => pack_op hs (dec_op119 hOp (hdecBase 119 hOp rfl))
  · next hOp => pack_op hs (dec_op120 hOp (hdecBase 120 hOp rfl))
  · next hOp => pack_op hs (dec_op121 hOp (hdecBase 121 hOp rfl))
  · next hOp => pack_op hs (dec_op122 hOp (hdecBase 122 hOp rfl))
  · next hOp => pack_op hs (dec_op123 hOp (hdecBase 123 hOp rfl))
  · next hOp => pack_op hs (dec_op124 hOp (hdecBase 124 hOp rfl))
  · next hOp => pack_op hs (dec_op125 hOp (hdecBase 125 hOp rfl))
  · next hOp => pack_op hs (dec_op126 hOp (hdecBase 126 hOp rfl))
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

/-- Multi-step soundness: `stepPacked` executes `1`, `2`, or `3` exact `stepBank` steps. -/
public theorem stepPacked_sound (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (env : PackEnv)
    (henv : env = ⟨pp.fns, pp.consts, pp.cold, pp.limbs⟩) (w : ByteArray) (hw : w = pp.words)
    (pc : USize) (hi mem : ByteArray) (bank : CallBank)
    (hp : BankHalts P ⟨pc, hi, mem, bank⟩) :
    PackedStepRel P ⟨pc, hi, mem, bank⟩
      (stepPacked P pp hchk env henv w hw pc hi mem bank hp) := by
  cases henv; cases hw
  have hs := hp.bankSafe
  have hm := (checkPacked_sound hchk).1
  have hz : pp.words.size < packWordsLimit := checkMeta_words_lt hm
  have hpc := hs.hpc
  have hf : (pc * 8).toNat + 8 ≤ pp.words.size := by
    rw [pack_pc_mul8_toNat hm hpc, checkMeta_words_size hm]; omega
  let hdecBase (op : UInt8) (hOp : pb0 pp.words hf = op) (hns : superDescOfOp? op = none) :
      decodeWord pp.words pp.consts pp.cold (pc * 8) hf hz = some (P.code.uget pc hpc) :=
    decodeBase_of_op hchk rfl hpc hf hOp hns
  let stepP (op : UInt8) (a b : BaseKind) (hOp : pb0 pp.words hf = op)
      (h : superDescOfOp? op = some ⟨op, .pair a b⟩)
      (ha : a.isFallthrough = true := by rfl) :=
    stepSuperPair_sound P pp hchk pp.words rfl pc hi mem bank hp hf a b ha
      ⟨⟨op, .pair a b⟩, by rw [hOp]; exact h, rfl⟩
  let stepT (op : UInt8) (a b c : BaseKind) (hOp : pb0 pp.words hf = op)
      (h : superDescOfOp? op = some ⟨op, .triple a b c⟩)
      (ha : a.isFallthrough = true := by rfl) (hb : b.isFallthrough = true := by rfl) :=
    stepSuperTriple_sound P pp hchk pp.words rfl pc hi mem bank hp hf a b c ha hb
      ⟨⟨op, .triple a b c⟩, by rw [hOp]; exact h, rfl⟩
  unfold stepPacked
  dsimp only
  split
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op0 hOp (hdecBase 0 hOp rfl)
      rw [stepBank_of_instr_eq hs h (cast_hins h hs.hins)]
      rw [packBr_eq, br_decide_eq]; dsimp only [stepBankAux, isCallOrRet, VM.stepSafeAux]
      unfold pg1 pg2; rfl
    )
  · next hOp => pack_op hs (dec_op1 hOp (hdecBase 1 hOp rfl))
  · next hOp => exact stepT 2 .shlI64 .addM64 .ld8 hOp rfl
  · next hOp =>
    refine PackedStepRel.one hs _ (by
      have h := dec_op3 hOp (hdecBase 3 hOp rfl)
      rw [stepBank_of_instr_eq hs h (cast_hins h hs.hins)]
      rw [packBr_eq, br_decide_eq]; dsimp only [stepBankAux, isCallOrRet, VM.stepSafeAux]
      unfold pg1 pg2; rfl
    )
  · next hOp => pack_op hs (dec_op4 hOp (hdecBase 4 hOp rfl))
  · next hOp => exact stepP 5 .shlI64 .addM64 hOp rfl
  · next hOp => pack_op hs (dec_op6 hOp (hdecBase 6 hOp rfl))
  · next hOp => exact stepT 7 .shlI64 .addM64 .ld4 hOp rfl
  · next hOp => exact stepP 8 .addI32 .jmp hOp rfl
  · next hOp => pack_op hs (dec_op9 hOp (hdecBase 9 hOp rfl))
  · next hOp => pack_op hs (dec_op10 hOp (hdecBase 10 hOp rfl))
  · next hOp => pack_op hs (dec_op11 hOp (hdecBase 11 hOp rfl))
  · next hOp => pack_op hs (dec_op12 hOp (hdecBase 12 hOp rfl))
  · next hOp => pack_op hs (dec_op13 hOp (hdecBase 13 hOp rfl))
  · next hOp => exact stepT 14 .shlI64 .or .st8 hOp rfl
  · next hOp => exact stepT 15 .lshrI .addI64 .jmp hOp rfl
  · next hOp => pack_op hs (dec_op16 hOp (hdecBase 16 hOp rfl))
  · next hOp => pack_op hs (dec_op17 hOp (hdecBase 17 hOp rfl))
  · next hOp => pack_op hs (dec_op18 hOp (hdecBase 18 hOp rfl))
  · next hOp => exact stepP 19 .addI64 .jmp hOp rfl
  · next hOp => exact stepP 20 .addI64 .ld4 hOp rfl
  · next hOp => pack_op hs (dec_op21 hOp (hdecBase 21 hOp rfl))
  · next hOp => pack_op hs (dec_op22 hOp (hdecBase 22 hOp rfl))
  · next hOp => exact stepP 23 .cmpIult32 .jnz hOp rfl
  · next hOp => exact stepP 24 .movI32 .st4 hOp rfl
  · next hOp => pack_op hs (dec_op25 hOp (hdecBase 25 hOp rfl))
  · next hOp => pack_op hs (dec_op26 hOp (hdecBase 26 hOp rfl))
  · next hOp => pack_op hs (dec_op27 hOp (hdecBase 27 hOp rfl))
  · next hOp => pack_op hs (dec_op28 hOp (hdecBase 28 hOp rfl))
  · next hOp => pack_op hs (dec_op29 hOp (hdecBase 29 hOp rfl))
  · next hOp => exact stepP 30 .addM64 .ld4 hOp rfl
  · next hOp => pack_op hs (dec_op31 hOp (hdecBase 31 hOp rfl))
  · next hOp => pack_op hs (dec_op32 hOp (hdecBase 32 hOp rfl))
  · next hOp => exact stepT 33 .addI32 .shlI64 .addM64 hOp rfl
  · next hOp => pack_op hs (dec_op34 hOp (hdecBase 34 hOp rfl))
  · next hOp => pack_op hs (dec_op35 hOp (hdecBase 35 hOp rfl))
  · next hOp => exact stepP 36 .mov .jmp hOp rfl
  · next hOp => pack_op hs (dec_op37 hOp (hdecBase 37 hOp rfl))
  · next hOp => exact stepT 38 .addM64 .ld8 .st8 hOp rfl
  · next hOp => pack_op hs (dec_op39 hOp (hdecBase 39 hOp rfl))
  · next hOp => exact stepT 40 .addM64 .movI32 .st1 hOp rfl
  · next hOp =>
    have hdec := hdecBase 255 hOp rfl
    exact PackedStepRel.one hs _ (stepPackCold_eq_stepBank
      (env := ⟨pp.fns, pp.consts, pp.cold, pp.limbs⟩)
      (checkMeta_fns_eq hm) hs (decodeWord_cold_bound hOp hdec)
      (decodeWord_cold_ins hOp hdec) _).symm
  · exact stepPackSecondary_sound P pp hchk ⟨pp.fns, pp.consts, pp.cold, pp.limbs⟩ rfl pp.words rfl
      pc hi mem bank hp _ ⟨by
        simp only [u8_eq_iff, UInt8.reduceToNat, imp_false] at *; omega,
        by assumption⟩
end

public structure TransCfg (P : Prog) where
  cfg : BankCfg
  h : BankHalts P cfg

public instance instTransCfgWF {P : Prog} : WellFoundedRelation (TransCfg P) :=
  ⟨fun a b => Relation.TransGen (BankRel P) ⟨a.cfg, a.h⟩ ⟨b.cfg, b.h⟩,
   ⟨fun x => by
     have hacc : Acc (Relation.TransGen (BankRel P)) ⟨x.cfg, x.h⟩ :=
       acc_transGen ((bankRel_wf P).apply ⟨x.cfg, x.h⟩)
     exact InvImage.accessible
       (fun y : TransCfg P => (⟨y.cfg, y.h⟩ : { c : BankCfg // BankHalts P c })) hacc⟩⟩

/-- Fuel-free proof-carrying packed VM loop (`≤ 6` runtime C args: `env`, `w`, `pc`, `hi`,
`mem`, `bank`). Terminates well-foundedly on `BankHalts` via `stepPacked_sound`. -/
@[expose] public def runPackedLoop (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (env : PackEnv)
    (henv : env = ⟨pp.fns, pp.consts, pp.cold, pp.limbs⟩) (w : ByteArray) (hw : w = pp.words)
    (pc : USize) (hi mem : ByteArray) (bank : CallBank)
    (h : BankHalts P ⟨pc, hi, mem, bank⟩) : List UInt64 × ByteArray :=
  match hres : stepPacked P pp hchk env henv w hw pc hi mem bank h with
  | .done rs mem' => (rs, mem')
  | .next pc' hi' mem' bank' =>
    have hrel : PackedStepRel P ⟨pc, hi, mem, bank⟩ (.next pc' hi' mem' bank') :=
      hres ▸ stepPacked_sound P pp hchk env henv w hw pc hi mem bank h
    have hn' := PackedStepRel.next h hrel
    runPackedLoop P pp hchk env henv w hw pc' hi' mem' bank' hn'.1
termination_by (⟨⟨pc, hi, mem, bank⟩, h⟩ : TransCfg P)
decreasing_by exact hn'.2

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

/-- Fuel-free packed VM entrypoint taking `checkPacked P pp = true` and `VM.SafeHalts P s`,
matching `VM.runSafe`'s signature (zero fuel, zero heap instruction boxes). Enables unzeroed
dirty-frame `CallBank` reuse automatically whenever `pp.dirtyOk = true` and `stk = []`. -/
@[expose, inline] public def runPackedSafe (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (pc : USize) (_lo : Unit)
    (hi mem : ByteArray) (stk : List VM.SavedFrame) (retCount : UInt16)
    (h : VM.SafeHalts P ⟨pc, hi, mem, stk, retCount⟩) : List UInt64 × ByteArray :=
  let env : PackEnv := ⟨pp.fns, pp.consts, pp.cold, pp.limbs⟩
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
        have hbh : BankHalts P ⟨pc, hi, mem, CallBank.initEmpty retCount true⟩ :=
          BankHalts.of_safeHalts_live hgate (hfns_eq ▸ hfi.1)
            (by simpa [hfns_eq] using hfi.2.1)
            (by simpa [hfns_eq] using hfi.2.2.1)
            (by simpa [hfns_eq] using hfi.2.2.2.1)
            (by simpa [hfns_eq] using hfi.2.2.2.2)
            h0
        runPackedLoop P pp hchk env rfl pp.words rfl pc hi mem
          (CallBank.initEmpty retCount true) hbh
      | none =>
        runPackedLoop P pp hchk env rfl pp.words rfl pc hi mem
          (CallBank.ofSavedFrames [] retCount false)
          (BankHalts.of_safeHalts_prefix h0)
    | s0 :: rest, h0 =>
      runPackedLoop P pp hchk env rfl pp.words rfl pc hi mem
        (CallBank.ofSavedFrames (s0 :: rest) retCount false)
        (BankHalts.of_safeHalts_prefix h0)
  else
    runPackedLoop P pp hchk env rfl pp.words rfl pc hi mem
      (CallBank.ofSavedFrames stk retCount false)
      (BankHalts.of_safeHalts_prefix h)

end LeanQbe.T.FastInterp
