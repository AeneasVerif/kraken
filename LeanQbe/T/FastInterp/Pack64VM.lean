/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Pack64VMStep
public import LeanQbe.T.FastInterp.VM

/-!
# Fuel-Free Packed 8-Byte Bytecode VM Soundness & Loop (`Pack64VM`)

Re-exports `Pack64VMStep` and proves `stepPackSecondary_sound`, `stepPacked_sound`, and the
fuel-free `runPackedLoop` / `runPackedSafe` entry points.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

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
