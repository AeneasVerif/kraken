module

public import LeanQbe.T.Amd64.AsmV2.InstrSound2
public import LeanQbe.T.Amd64.AsmV2.InstrSound3
public import LeanQbe.T.Amd64.AsmV2.InstrSound4
public import LeanQbe.T.Amd64.AsmV2.InstrSound5
public import LeanQbe.T.Amd64.AsmV2.InstrSoundVec
import LeanQbe.T.Logic.PeelTactics

/-!
# Instruction Encoding Length Invariance & Directive Soundness (`InstrSound6`, `<= std3`)

Zero `bv_decide`, zero `native_decide`, zero `sorry`. Proves:
1. `encodeNonBranchPacket_len_eq`: packet length invariance wrt RIP oracle.
2. `encodeNonBranchPacket_sound`: unified non-branch `XedKrakenDecodeRel` soundness.
3. `resolveBranchPacket_sound` and `encodeCallRel32_sound`.
4. `encodeDirectiveAt_instr_sound`: instruction-level directive soundness.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.AsmV2

open LeanQbe.T.Asm

/-! ## 1. Length Invariance (`encodeNonBranchPacket_len_eq`) -/

private theorem withRipEst_ok_len_invariant
    {mk : (Nat → ConstExpr → Except String (BitVec 32)) → Except String EncPacket}
    {rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)} {p1 p2 : EncPacket}
    (hinv : ∀ f1 f2 a b, mk f1 = .ok a → mk f2 = .ok b →
      (encodePacket a).length = (encodePacket b).length)
    (h1 : withRipEst mk rr1 = .ok p1) (h2 : withRipEst mk rr2 = .ok p2) :
    (encodePacket p1).length = (encodePacket p2).length := by
  obtain ⟨p0, h0, hk1⟩ := withRipEst_spec h1 hinv
  obtain ⟨_, _, hk2⟩ := withRipEst_spec h2 hinv
  exact (hinv _ _ _ _ hk1 h0).trans (hinv _ _ _ _ h0 hk2)

private theorem ite_throw_len_eq {c : Bool} {msg : String}
    {e1 e2 : Except String EncPacket} {p1 p2 : EncPacket}
    (h1 : (if c then Except.error msg else e1) = .ok p1)
    (h2 : (if c then Except.error msg else e2) = .ok p2)
    (hk : e1 = .ok p1 → e2 = .ok p2 → (encodePacket p1).length = (encodePacket p2).length) :
    (encodePacket p1).length = (encodePacket p2).length := by
  cases c with
  | true => rw [ite_eq_left rfl] at h1; cases h1
  | false => rw [ite_eq_right Bool.false_ne_true] at h1 h2; exact hk h1 h2

private theorem bind_const_len_eq {α : Type} {ma : Except String α}
    {f1 f2 : α → Except String EncPacket} {p1 p2 : EncPacket}
    (h1 : Except.bind ma f1 = .ok p1) (h2 : Except.bind ma f2 = .ok p2)
    (hk : ∀ a, f1 a = .ok p1 → f2 a = .ok p2 →
      (encodePacket p1).length = (encodePacket p2).length) :
    (encodePacket p1).length = (encodePacket p2).length := by
  cases ma with
  | error _ => cases h1
  | ok a => exact hk a h1 h2

private theorem encodeNonBranchPacket_len_eq_priv
    (rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)) (ins : Instr) (p1 p2 : EncPacket)
    (h1 : encodeNonBranchPacket rr1 ins = .ok p1)
    (h2 : encodeNonBranchPacket rr2 ins = .ok p2) :
    (encodePacket p1).length = (encodePacket p2).length := by
  cases ins with
  | avx az aw op =>
    cases az with
    | W8 | W16 | W32 => delta encodeNonBranchPacket at h1; cases h1
    | W64 => exact encodeAvxPacket_len_eq rr1 rr2 aw op p1 p2 h1 h2
  | regular aw w op =>
    cases aw with
    | W8 | W16 | W32 => delta encodeNonBranchPacket at h1; cases h1
    | W64 =>
      cases op with
      | add d s | or d s | adc d s | sbb d s | and d s | sub d s | xor d s | cmp d s =>
        delta encodeNonBranchPacket encodeAluOp at h1 h2
        exact withRipEst_ok_len_invariant (alu_body_len_eq _ w d s) h1 h2
      | not rm | neg rm | mul rm | imul1 rm | div rm | idiv rm | inc rm | dec rm =>
        delta encodeNonBranchPacket encodeRmGrp at h1 h2
        exact withRipEst_ok_len_invariant (rmGrp_body_len_eq _ _ _ _ w rm) h1 h2
      | rol d c | ror d c | shl d c | shr d c | sar d c =>
        delta encodeNonBranchPacket encodeShiftOp at h1 h2
        exact withRipEst_ok_len_invariant (shift_body_len_eq _ _ w d c) h1 h2
      | shld d _ c | shrd d _ c =>
        delta encodeNonBranchPacket encodeDoubleShiftOp at h1 h2
        dsimp only [bind, Except.bind, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h1 h2
        exact ite_throw_len_eq h1 h2 fun h1 h2 =>
          bind_const_len_eq h1 h2 fun r h1 h2 =>
            withRipEst_ok_len_invariant (doubleShift_body_len_eq _ _ _ w d r c) h1 h2
      | shlx _ s1 _ | sarx _ s1 _ | shrx _ s1 _ =>
        delta encodeNonBranchPacket encodeBmi2ShiftOp at h1 h2
        dsimp only [bind, Except.bind, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h1 h2
        exact ite_throw_len_eq h1 h2 fun h1 h2 =>
          bind_const_len_eq h1 h2 fun rd h1 h2 =>
            bind_const_len_eq h1 h2 fun r2 h1 h2 =>
              withRipEst_ok_len_invariant (bmi2_body_len_eq _ _ w rd r2 s1) h1 h2
      | popcnt _ s | tzcnt _ s | lzcnt _ s =>
        delta encodeNonBranchPacket at h1 h2
        dsimp only [bind, Except.bind, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h1 h2
        exact ite_throw_len_eq h1 h2 fun h1 h2 =>
          bind_const_len_eq h1 h2 fun rd h1 h2 =>
            withRipEst_ok_len_invariant (twoByte0f_body_len_eq _ true _ w rd s) h1 h2
      | adcx _ s =>
        delta encodeNonBranchPacket at h1 h2
        dsimp only [bind, Except.bind, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h1 h2
        exact ite_throw_len_eq h1 h2 fun h1 h2 =>
          bind_const_len_eq h1 h2 fun rd h1 h2 =>
            withRipEst_ok_len_invariant (adx_body_len_eq false w rd s) h1 h2
      | adox _ s =>
        delta encodeNonBranchPacket at h1 h2
        dsimp only [bind, Except.bind, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h1 h2
        exact ite_throw_len_eq h1 h2 fun h1 h2 =>
          bind_const_len_eq h1 h2 fun rd h1 h2 =>
            withRipEst_ok_len_invariant (adx_body_len_eq true w rd s) h1 h2
      | mov d s =>
        delta encodeNonBranchPacket encodeMovOp at h1 h2
        exact withRipEst_ok_len_invariant (mov_body_len_eq w d s) h1 h2
      | movsx d s =>
        delta encodeNonBranchPacket encodeMovsxOp at h1 h2
        cases d with
        | mem _ => cases h1
        | reg _ =>
          dsimp only [bind, Except.bind, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h1 h2
          exact bind_const_len_eq h1 h2 fun rd h1 h2 =>
            ite_throw_len_eq h1 h2 fun h1 h2 =>
              withRipEst_ok_len_invariant (movsx_body_len_eq w _ rd s) h1 h2
      | movzx d s =>
        delta encodeNonBranchPacket encodeMovzxOp at h1 h2
        cases d with
        | mem _ => cases h1
        | reg _ =>
          dsimp only [bind, Except.bind, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h1 h2
          exact bind_const_len_eq h1 h2 fun rd h1 h2 =>
            ite_throw_len_eq h1 h2 fun h1 h2 =>
              withRipEst_ok_len_invariant (movzx_body_len_eq w _ rd s) h1 h2
      | setcc cc d =>
        delta encodeNonBranchPacket at h1 h2
        cases w with
        | W16 | W32 | W64 => cases h1
        | W8 =>
          dsimp only [bind, Except.bind] at h1 h2
          exact withRipEst_ok_len_invariant (setcc_body_len_eq cc d) h1 h2
      | cmovcc cc _ s =>
        delta encodeNonBranchPacket at h1 h2
        dsimp only [bind, Except.bind, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h1 h2
        exact ite_throw_len_eq h1 h2 fun h1 h2 =>
          bind_const_len_eq h1 h2 fun rd h1 h2 =>
            withRipEst_ok_len_invariant (cmovcc_body_len_eq cc w rd s) h1 h2
      | lea _ a =>
        delta encodeNonBranchPacket at h1 h2
        dsimp only [bind, Except.bind, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h1 h2
        exact ite_throw_len_eq h1 h2 fun h1 h2 =>
          bind_const_len_eq h1 h2 fun rd h1 h2 =>
            withRipEst_ok_len_invariant (lea_body_len_eq w rd a) h1 h2
      | test a b =>
        delta encodeNonBranchPacket encodeTestOp at h1 h2
        exact withRipEst_ok_len_invariant (test_body_len_eq w a b) h1 h2
      | imul b1 d s =>
        cases b1 with
        | some _ => delta encodeNonBranchPacket at h1; cases h1
        | none =>
          cases d with
          | mem _ => delta encodeNonBranchPacket at h1; cases h1
          | reg _ =>
            delta encodeNonBranchPacket encodeImul2Op at h1 h2
            dsimp only [bind, Except.bind, MonadExcept.throw, throwThe,
              MonadExceptOf.throw] at h1 h2
            exact ite_throw_len_eq h1 h2 fun h1 h2 =>
              bind_const_len_eq h1 h2 fun rd h1 h2 =>
                withRipEst_ok_len_invariant (imul2_body_len_eq w rd s) h1 h2
      | bswap _ | ret | nop _ =>
        delta encodeNonBranchPacket at h1 h2; rw [h1] at h2; injection h2 with h2; rw [h2]
      | push opd =>
        cases opd with
        | imm _ => delta encodeNonBranchPacket at h1; cases h1
        | regOrMem rm =>
          cases rm with
          | mem _ => delta encodeNonBranchPacket at h1; cases h1
          | reg _ =>
            delta encodeNonBranchPacket at h1 h2; rw [h1] at h2; injection h2 with h2; rw [h2]
      | pop dst =>
        cases dst with
        | mem _ => delta encodeNonBranchPacket at h1; cases h1
        | reg _ =>
          delta encodeNonBranchPacket at h1 h2; rw [h1] at h2; injection h2 with h2; rw [h2]
      | rorx _ s _ =>
        delta encodeNonBranchPacket at h1 h2
        dsimp only [bind, Except.bind, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h1 h2
        exact ite_throw_len_eq h1 h2 fun h1 h2 =>
          bind_const_len_eq h1 h2 fun rd h1 h2 =>
            bind_const_len_eq h1 h2 fun imm h1 h2 =>
              withRipEst_ok_len_invariant (rorx_body_len_eq w rd s imm) h1 h2
      | mulx _ _ s =>
        delta encodeNonBranchPacket at h1 h2
        dsimp only [bind, Except.bind, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h1 h2
        exact ite_throw_len_eq h1 h2 fun h1 h2 =>
          bind_const_len_eq h1 h2 fun rhi h1 h2 =>
            bind_const_len_eq h1 h2 fun rlo h1 h2 =>
              withRipEst_ok_len_invariant (mulx_body_len_eq w rhi rlo s) h1 h2
      | jmp tgt =>
        cases tgt with
        | rel _ => delta encodeNonBranchPacket at h1; cases h1
        | reg _ =>
          delta encodeNonBranchPacket at h1 h2; rw [h1] at h2; injection h2 with h2; rw [h2]
        | mem a =>
          delta encodeNonBranchPacket at h1 h2
          dsimp only [bind, Except.bind, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h1 h2
          exact ite_throw_len_eq h1 h2 fun h1 h2 =>
            withRipEst_ok_len_invariant (ctrlMemInd_body_len_eq false a) h1 h2
      | call tgt =>
        cases tgt with
        | rel _ => delta encodeNonBranchPacket at h1; cases h1
        | reg _ =>
          delta encodeNonBranchPacket at h1 h2; rw [h1] at h2; injection h2 with h2; rw [h2]
        | mem a =>
          delta encodeNonBranchPacket at h1 h2
          dsimp only [bind, Except.bind, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h1 h2
          exact ite_throw_len_eq h1 h2 fun h1 h2 =>
            withRipEst_ok_len_invariant (ctrlMemInd_body_len_eq true a) h1 h2
      | prefetch hint a =>
        delta encodeNonBranchPacket at h1 h2
        dsimp only [bind, Except.bind, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h1 h2
        exact ite_throw_len_eq h1 h2 fun h1 h2 => by
          cases hint with
          | t0 =>
            dsimp only at h1 h2
            exact withRipEst_ok_len_invariant (prefetch_body_len_eq .t0 a) h1 h2
          | t1 =>
            dsimp only at h1 h2
            exact withRipEst_ok_len_invariant (prefetch_body_len_eq .t1 a) h1 h2
          | t2 | nta => cases h1
      | jcc _ _ | movs _ | stos _ | rcl _ _ | rcr _ _ | cld | std | nopalign _ _
      | bsr _ _ | btc _ _ | xchg _ _ =>
        delta encodeNonBranchPacket at h1; cases h1

public theorem encodeNonBranchPacket_len_eq
    (rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)) (ins : Instr) (p1 p2 : EncPacket)
    (h1 : encodeNonBranchPacket rr1 ins = .ok p1)
    (h2 : encodeNonBranchPacket rr2 ins = .ok p2) :
    (encodePacket p1).length = (encodePacket p2).length :=
  encodeNonBranchPacket_len_eq_priv rr1 rr2 ins p1 p2 h1 h2

/-! ## 2. Relative Branches, Calls, and `encodeDirectiveAt` Soundness -/

private theorem int64_pc_add_delta {m : Nat} (baseAddr : Int64) (curPc len tpc : Nat)
    (bv : BitVec m)
    (hbv : bv.signExtend 64 = BitVec.ofInt 64 ((tpc : Int) - ((curPc + len : Nat) : Int))) :
    (baseAddr + Int64.ofNat curPc) + Int64.ofNat len + Int64.ofBitVec (bv.signExtend 64) =
      baseAddr + Int64.ofNat tpc := by
  have hbv_eq : ((baseAddr + Int64.ofNat curPc) + Int64.ofNat len +
      Int64.ofBitVec (bv.signExtend 64)).toBitVec = (baseAddr + Int64.ofNat tpc).toBitVec := by
    simp only [Int64.toBitVec_add, Int64.toBitVec_ofBitVec, Int64.toBitVec_ofNat', hbv]
    bv_omega
  cases a : (baseAddr + Int64.ofNat curPc) + Int64.ofNat len + Int64.ofBitVec (bv.signExtend 64)
  cases b : baseAddr + Int64.ofNat tpc
  rw [a, b] at hbv_eq
  exact congrArg Int64.ofUInt64 (UInt64.eq_of_toBitVec_eq hbv_eq)

private theorem resolveBranchPacket_sound_priv (isJcc isShort : Bool) (cc : CondCode) (delta : Int)
    {p : EncPacket} (h : resolveBranchPacket isJcc isShort cc delta = .ok p)
    (tail : List UInt8) :
    let dw := if isShort then 8 else 32
    (encodePacket p).length = (if isShort then 2 else if isJcc then 6 else 5) ∧
    ∃ x, XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x ∧
      x.len = (encodePacket p).length ∧
      x.iclass = (if isJcc then "J" ++ condIclass cc else "JMP") ∧
      x.env.get "DISP_WIDTH" = dw ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = 0 ∧
      x.env.get "OSZ" = 0 ∧ x.env.get "PREFIX66" = 0 ∧ x.env.get "EOSZ" = 3 ∧
      ∃ o0 disp, x.ops.filter (fun o => o.vis != "SUPP") = [o0] ∧
        o0.lhs = "RELBR" ∧ o0.imm? = some disp ∧
        (BitVec.ofNat dw disp).signExtend 64 = BitVec.ofInt 64 delta := by
  delta resolveBranchPacket at h
  cases isShort
  · simp only [Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at h
    cases hc : checkSignedBits "near branch" 32 delta with
    | error _ => rw [hc] at h; cases h
    | ok d32 =>
      rw [hc] at h; simp only [Except.ok.injEq] at h; subst h
      obtain ⟨hbv, _, _, hse⟩ := checkSignedBits_spec (by decide) (by decide) hc
      let d := if isJcc then jccDesc cc false else jmpRelDesc false
      let pkt : EncPacket :=
        if isJcc then
          { iclass := "J" ++ condIclass cc, spine := .legacy false false none,
            opcodes := [0x0F, UInt8.ofNat (0x80 + (encCond cc).toNat)], imm := .u32 d32 }
        else
          { iclass := "JMP", spine := .legacy false false none,
            opcodes := [0xE9], imm := .u32 d32 }
      have hlenEq : (encodePacket pkt).length = (if isJcc then 6 else 5) := by
        cases isJcc <;> rfl
      have hlen : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 := by
        rw [hlenEq]; cases isJcc <;> decide
      have hval : validPacket pkt = true :=
        validPacket_legacy_std (by cases isJcc <;> exact ⟨_, _, _, rfl⟩)
          (fun b0 br h0 => by
            cases isJcc <;> simp only [pkt, Bool.false_eq_true, ↓reduceIte,
              List.cons.injEq] at h0 <;> rcases h0 with ⟨rfl, rfl⟩
            · exact ⟨by decide, fun hc => by cases hc⟩
            · exact ⟨by decide, fun _ => List.cons_ne_nil _ _⟩)
          (fun h0 => by cases isJcc <;> cases h0)
          (fun _ _ _ hs => by cases isJcc <;> cases hs)
          (fun _ _ hm => by cases isJcc <;> cases hm) hlen
          (fun _ h0 _ => by cases isJcc <;> cases h0)
      have hhas : hasFormSpec d = true := by
        cases isJcc
        · exact hasFormSpec_jmpRel false
        · exact hasFormSpec_jcc cc false
      have hmat : PacketMatchesDesc pkt false true d = true := by
        cases isJcc
        · apply packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl rfl rfl rfl
            (Or.inr ⟨rfl, (fun hc => by cases hc), (fun hc => by cases hc)⟩) rfl rfl rfl rfl
        · apply packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl (by cases cc <;> rfl) rfl rfl
            (Or.inr ⟨rfl, (fun hc => by cases hc), (fun hc => by cases hc)⟩) rfl rfl rfl rfl
      obtain ⟨form, env₂, hxd, hfin, hroles⟩ :=
        encodePacket_decodes_of_desc tail hhas hval hmat (fun hc => by cases hc)
      have hroles1 : collectOpRoles form.operands = some [.relbr] := by
        cases isJcc <;> exact hroles
      obtain ⟨o0, hopsEq, ho0⟩ := nonSuppOps_1 (env := env₂) hroles1
      have himm := hfin.2.2.2.2.2
      have hdEq : pkt.imm = .u32 d32 := by cases isJcc <;> rfl
      dsimp only [ImmEnvAt] at himm
      rw [hdEq] at himm; dsimp only at himm
      have hpre := prefix_fields_of_final hfin
      have hoszRep := hpre.2.2.2.1 _ _ _ (by cases isJcc <;> rfl)
      have hp66 : env₂.get "PREFIX66" = 0 := prefix66_of_final hfin (by cases isJcc <;> rfl)
      have he3 : env₂.get "EOSZ" = 3 :=
        hfin.2.1 (by cases isJcc <;> rfl) hoszRep.1
      refine ⟨hlenEq, _, hxd, rfl, (by cases isJcc <;> rfl), himm.2,
        hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1, hp66, he3,
        o0, env₂.get "DISP", hopsEq, ho0.1, ho0.2, ?_⟩
      cases isJcc <;>
        (rw [himm.1, hbv, BitVec.ofNat_toNat]
         change BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofInt 32 delta)) = _
         rw [BitVec.setWidth_eq, ← hbv]; exact hse)
  · simp only [↓reduceIte, bind, Except.bind, pure, Except.pure] at h
    cases hc : checkSignedBits "short branch" 8 delta with
    | error _ => rw [hc] at h; cases h
    | ok d8 =>
      rw [hc] at h; simp only [Except.ok.injEq] at h; subst h
      obtain ⟨hbv, _, _, hse⟩ := checkSignedBits_spec (by decide) (by decide) hc
      let d := if isJcc then jccDesc cc true else jmpRelDesc true
      let pkt : EncPacket :=
        if isJcc then
          { iclass := "J" ++ condIclass cc, spine := .legacy false false none,
            opcodes := [UInt8.ofNat (0x70 + (encCond cc).toNat)], imm := .u8 d8 }
        else
          { iclass := "JMP", spine := .legacy false false none,
            opcodes := [0xEB], imm := .u8 d8 }
      have hlenEq : (encodePacket pkt).length = 2 := by cases isJcc <;> rfl
      have hlen : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 := by
        rw [hlenEq]; decide
      have hval : validPacket pkt = true :=
        validPacket_legacy_std (by cases isJcc <;> exact ⟨_, _, _, rfl⟩)
          (fun b0 br h0 => by
            cases isJcc <;> simp only [pkt, Bool.false_eq_true, ↓reduceIte,
              List.cons.injEq] at h0 <;> rcases h0 with ⟨rfl, rfl⟩
            · exact ⟨by decide, fun hc => by cases hc⟩
            · exact ⟨by cases cc <;> decide,
                by cases cc <;> exact fun hc => by revert hc; decide⟩)
          (fun h0 => by cases isJcc <;> cases h0)
          (fun _ _ _ hs => by cases isJcc <;> cases hs)
          (fun _ _ hm => by cases isJcc <;> cases hm) hlen
          (fun _ h0 _ => by cases isJcc <;> cases h0)
      have hhas : hasFormSpec d = true := by
        cases isJcc
        · exact hasFormSpec_jmpRel true
        · exact hasFormSpec_jcc cc true
      have hmat : PacketMatchesDesc pkt false true d = true := by
        cases isJcc
        · apply packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl rfl rfl rfl
            (Or.inr ⟨rfl, (fun hc => by cases hc), (fun hc => by cases hc)⟩) rfl rfl rfl rfl
        · apply packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl (by cases cc <;> rfl) rfl rfl
            (Or.inr ⟨rfl, (fun hc => by cases hc), (fun hc => by cases hc)⟩) rfl rfl rfl rfl
      obtain ⟨form, env₂, hxd, hfin, hroles⟩ :=
        encodePacket_decodes_of_desc tail hhas hval hmat (fun hc => by cases hc)
      have hroles1 : collectOpRoles form.operands = some [.relbr] := by
        cases isJcc <;> exact hroles
      obtain ⟨o0, hopsEq, ho0⟩ := nonSuppOps_1 (env := env₂) hroles1
      have himm := hfin.2.2.2.2.2
      have hdEq : pkt.imm = .u8 d8 := by cases isJcc <;> rfl
      dsimp only [ImmEnvAt] at himm
      rw [hdEq] at himm; dsimp only at himm
      have hpre := prefix_fields_of_final hfin
      have hoszRep := hpre.2.2.2.1 _ _ _ (by cases isJcc <;> rfl)
      have hp66 : env₂.get "PREFIX66" = 0 := prefix66_of_final hfin (by cases isJcc <;> rfl)
      have he3 : env₂.get "EOSZ" = 3 :=
        hfin.2.1 (by cases isJcc <;> rfl) hoszRep.1
      refine ⟨hlenEq, _, hxd, rfl, (by cases isJcc <;> rfl), himm.2,
        hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1, hp66, he3,
        o0, env₂.get "DISP", hopsEq, ho0.1, ho0.2, ?_⟩
      cases isJcc <;>
        (rw [himm.1, hbv, BitVec.ofNat_toNat]
         change BitVec.signExtend 64 (BitVec.setWidth 8 (BitVec.ofInt 8 delta)) = _
         rw [BitVec.setWidth_eq, ← hbv]; exact hse)

public theorem resolveBranchPacket_sound (isJcc isShort : Bool) (cc : CondCode) (delta : Int)
    {p : EncPacket} (h : resolveBranchPacket isJcc isShort cc delta = .ok p)
    (tail : List UInt8) :
    let dw := if isShort then 8 else 32
    (encodePacket p).length = (if isShort then 2 else if isJcc then 6 else 5) ∧
    ∃ x, XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x ∧
      x.len = (encodePacket p).length ∧
      x.iclass = (if isJcc then "J" ++ condIclass cc else "JMP") ∧
      x.env.get "DISP_WIDTH" = dw ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = 0 ∧
      x.env.get "OSZ" = 0 ∧ x.env.get "PREFIX66" = 0 ∧ x.env.get "EOSZ" = 3 ∧
      ∃ o0 disp, x.ops.filter (fun o => o.vis != "SUPP") = [o0] ∧
        o0.lhs = "RELBR" ∧ o0.imm? = some disp ∧
        (BitVec.ofNat dw disp).signExtend 64 = BitVec.ofInt 64 delta :=
  resolveBranchPacket_sound_priv isJcc isShort cc delta h tail

private theorem encodeCallRel32_sound_priv (delta : Int) {d32 : BitVec 32}
    (hc : checkSignedBits "call rel32" 32 delta = .ok d32) (tail : List UInt8) :
    let pkt : EncPacket :=
      { iclass := "CALL_NEAR", spine := .legacy false false none,
        opcodes := [0xE8], imm := .u32 d32 }
    (encodePacket pkt).length = 5 ∧
    ∃ x, XedDecodes (ByteArray.mk (encodePacket pkt ++ tail).toArray) x ∧
      x.len = (encodePacket pkt).length ∧ x.iclass = "CALL_NEAR" ∧
      x.env.get "DISP_WIDTH" = 32 ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = 0 ∧
      x.env.get "OSZ" = 0 ∧ x.env.get "PREFIX66" = 0 ∧ x.env.get "EOSZ" = 3 ∧
      ∃ o0 disp, x.ops.filter (fun o => o.vis != "SUPP") = [o0] ∧
        o0.lhs = "RELBR" ∧ o0.imm? = some disp ∧
        (BitVec.ofNat 32 disp).signExtend 64 = BitVec.ofInt 64 delta := by
  intro pkt
  obtain ⟨hbv, _, _, hse⟩ := checkSignedBits_spec (by decide) (by decide) hc
  have hlenEq : (encodePacket pkt).length = 5 := rfl
  have hlen : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 := by
    rw [hlenEq]; decide
  have hval : validPacket pkt = true :=
    validPacket_legacy_std ⟨_, _, _, rfl⟩
      (fun b0 br h0 => by
        simp only [pkt, List.cons.injEq] at h0; rcases h0 with ⟨rfl, rfl⟩
        exact ⟨by decide, fun hc => by cases hc⟩)
      (fun h0 => by cases h0) (fun _ _ _ hs => by cases hs)
      (fun _ _ hm => by cases hm) hlen
  have hmat : PacketMatchesDesc pkt false true callRelDesc = true :=
    packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (Or.inr ⟨rfl, (fun hc => by cases hc), (fun hc => by cases hc)⟩) rfl rfl rfl rfl
  obtain ⟨form, env₂, hxd, hfin, hroles⟩ :=
    encodePacket_decodes_of_desc tail hasFormSpec_callRel hval hmat (fun hc => by cases hc)
  obtain ⟨o0, hopsEq, ho0⟩ := nonSuppOps_1 hroles
  have himm := hfin.2.2.2.2.2
  dsimp only [ImmEnvAt, pkt] at himm
  have hpre := prefix_fields_of_final hfin; have hoszRep := hpre.2.2.2.1 _ _ _ rfl
  have hp66 : env₂.get "PREFIX66" = 0 := prefix66_of_final hfin rfl
  have he3 : env₂.get "EOSZ" = 3 := hfin.2.1 rfl hoszRep.1
  refine ⟨hlenEq, _, hxd, rfl, rfl, himm.2,
    hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1, hp66, he3,
    o0, env₂.get "DISP", hopsEq, ho0.1, ho0.2, ?_⟩
  rw [himm.1, hbv, BitVec.ofNat_toNat, BitVec.setWidth_eq, ← hbv]
  exact hse

public theorem encodeCallRel32_sound (delta : Int) {d32 : BitVec 32}
    (hc : checkSignedBits "call rel32" 32 delta = .ok d32) (tail : List UInt8) :
    let pkt : EncPacket :=
      { iclass := "CALL_NEAR", spine := .legacy false false none,
        opcodes := [0xE8], imm := .u32 d32 }
    (encodePacket pkt).length = 5 ∧
    ∃ x, XedDecodes (ByteArray.mk (encodePacket pkt ++ tail).toArray) x ∧
      x.len = (encodePacket pkt).length ∧ x.iclass = "CALL_NEAR" ∧
      x.env.get "DISP_WIDTH" = 32 ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = 0 ∧
      x.env.get "OSZ" = 0 ∧ x.env.get "PREFIX66" = 0 ∧ x.env.get "EOSZ" = 3 ∧
      ∃ o0 disp, x.ops.filter (fun o => o.vis != "SUPP") = [o0] ∧
        o0.lhs = "RELBR" ∧ o0.imm? = some disp ∧
        (BitVec.ofNat 32 disp).signExtend 64 = BitVec.ofInt 64 delta :=
  encodeCallRel32_sound_priv delta hc tail

private theorem withRipEst_ok_zero_of_ok
    {mk : (Nat → ConstExpr → Except String (BitVec 32)) → Except String EncPacket}
    {rr : Nat → ConstExpr → Except String (BitVec 32)} {p : EncPacket}
    (h : withRipEst mk rr = .ok p) :
    ∃ p0, withRipEst mk (fun _ _ => .ok 0#32) = .ok p0 := by
  delta withRipEst at h ⊢
  dsimp only [bind, Except.bind] at h ⊢
  cases h0 : mk (fun _ _ => .ok 0#32) with
  | error _ => rw [h0] at h; cases h
  | ok p0 => exact ⟨p0, rfl⟩

private theorem ite_throw_ok_zero {c : Bool} {msg : String}
    {e e0 : Except String EncPacket} {p : EncPacket}
    (h : (if c then Except.error msg else e) = .ok p)
    (hk : e = .ok p → ∃ p0, e0 = .ok p0) :
    ∃ p0, (if c then Except.error msg else e0) = .ok p0 := by
  cases c with
  | true => rw [ite_eq_left rfl] at h; cases h
  | false =>
    rw [ite_eq_right Bool.false_ne_true] at h ⊢
    exact hk h

private theorem bind_const_ok_zero {α : Type} {ma : Except String α}
    {f f0 : α → Except String EncPacket} {p : EncPacket}
    (h : Except.bind ma f = .ok p)
    (hk : ∀ a, f a = .ok p → ∃ p0, f0 a = .ok p0) :
    ∃ p0, Except.bind ma f0 = .ok p0 := by
  cases ma with
  | error _ => cases h
  | ok a =>
    obtain ⟨p0, hp0⟩ := hk a h
    exact ⟨p0, hp0⟩

private theorem encodeNonBranchPacket_ok_zero_of_ok
    {rr : Nat → ConstExpr → Except String (BitVec 32)} {ins : Instr} {p : EncPacket}
    (h : encodeNonBranchPacket rr ins = .ok p) :
    ∃ p0, encodeNonBranchPacket (fun _ _ => .ok 0#32) ins = .ok p0 := by
  cases ins with
  | avx az aw op =>
    cases az with
    | W8 | W16 | W32 => delta encodeNonBranchPacket at h; cases h
    | W64 => exact encodeAvxPacket_ok_zero_of_ok h
  | regular aw w op =>
    cases aw with
    | W8 | W16 | W32 => delta encodeNonBranchPacket at h; cases h
    | W64 =>
      cases op with
      | jcc _ _ | movs _ | stos _ | rcl _ _ | rcr _ _ | cld | std | nopalign _ _
      | bsr _ _ | btc _ _ | xchg _ _ =>
        delta encodeNonBranchPacket at h; cases h
      | add _ _ | or _ _ | adc _ _ | sbb _ _ | and _ _ | sub _ _ | xor _ _ | cmp _ _ =>
        delta encodeNonBranchPacket encodeAluOp at h ⊢
        exact withRipEst_ok_zero_of_ok h
      | not _ | neg _ | mul _ | imul1 _ | div _ | idiv _ | inc _ | dec _ =>
        delta encodeNonBranchPacket encodeRmGrp at h ⊢
        exact withRipEst_ok_zero_of_ok h
      | rol _ _ | ror _ _ | shl _ _ | shr _ _ | sar _ _ =>
        delta encodeNonBranchPacket encodeShiftOp at h ⊢
        exact withRipEst_ok_zero_of_ok h
      | mov _ _ =>
        delta encodeNonBranchPacket encodeMovOp at h ⊢
        exact withRipEst_ok_zero_of_ok h
      | test _ _ =>
        delta encodeNonBranchPacket encodeTestOp at h ⊢
        exact withRipEst_ok_zero_of_ok h
      | bswap _ | ret | nop _ =>
        delta encodeNonBranchPacket at h ⊢; exact ⟨p, h⟩
      | shld _ _ _ | shrd _ _ _ =>
        delta encodeNonBranchPacket encodeDoubleShiftOp at h ⊢
        dsimp only [bind, Except.bind, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h ⊢
        exact ite_throw_ok_zero h fun h =>
          bind_const_ok_zero h fun _ h => withRipEst_ok_zero_of_ok h
      | shlx _ _ _ | sarx _ _ _ | shrx _ _ _ =>
        delta encodeNonBranchPacket encodeBmi2ShiftOp at h ⊢
        dsimp only [bind, Except.bind, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h ⊢
        exact ite_throw_ok_zero h fun h =>
          bind_const_ok_zero h fun _ h =>
            bind_const_ok_zero h fun _ h => withRipEst_ok_zero_of_ok h
      | popcnt _ _ | tzcnt _ _ | lzcnt _ _ | adcx _ _ | adox _ _ | cmovcc _ _ _ | lea _ _ =>
        delta encodeNonBranchPacket at h ⊢
        dsimp only [bind, Except.bind, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h ⊢
        exact ite_throw_ok_zero h fun h =>
          bind_const_ok_zero h fun _ h => withRipEst_ok_zero_of_ok h
      | setcc _ _ =>
        delta encodeNonBranchPacket at h ⊢
        dsimp only [bind, Except.bind, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h ⊢
        exact ite_throw_ok_zero h fun h => withRipEst_ok_zero_of_ok h
      | prefetch hint _ =>
        delta encodeNonBranchPacket at h ⊢
        dsimp only [bind, Except.bind, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h ⊢
        exact ite_throw_ok_zero h fun h => by
          cases hint with
          | t0 | t1 => dsimp only at h ⊢; exact withRipEst_ok_zero_of_ok h
          | t2 | nta => cases h
      | movsx d _ =>
        delta encodeNonBranchPacket encodeMovsxOp at h ⊢
        cases d with
        | mem _ => cases h
        | reg _ =>
          dsimp only [bind, Except.bind, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h ⊢
          exact bind_const_ok_zero h fun _ h =>
            ite_throw_ok_zero h fun h => withRipEst_ok_zero_of_ok h
      | movzx d _ =>
        delta encodeNonBranchPacket encodeMovzxOp at h ⊢
        cases d with
        | mem _ => cases h
        | reg _ =>
          dsimp only [bind, Except.bind, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h ⊢
          exact bind_const_ok_zero h fun _ h =>
            ite_throw_ok_zero h fun h => withRipEst_ok_zero_of_ok h
      | imul b1 d _ =>
        cases b1 with
        | some _ => delta encodeNonBranchPacket at h; cases h
        | none =>
          cases d with
          | mem _ => delta encodeNonBranchPacket at h; cases h
          | reg _ =>
            delta encodeNonBranchPacket encodeImul2Op at h ⊢
            dsimp only [bind, Except.bind, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h ⊢
            exact ite_throw_ok_zero h fun h =>
              bind_const_ok_zero h fun _ h => withRipEst_ok_zero_of_ok h
      | rorx _ _ _ | mulx _ _ _ =>
        delta encodeNonBranchPacket at h ⊢
        dsimp only [bind, Except.bind, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h ⊢
        exact ite_throw_ok_zero h fun h =>
          bind_const_ok_zero h fun _ h =>
            bind_const_ok_zero h fun _ h => withRipEst_ok_zero_of_ok h
      | push opd =>
        cases opd with
        | imm _ => delta encodeNonBranchPacket at h; cases h
        | regOrMem rm =>
          cases rm with
          | mem _ => delta encodeNonBranchPacket at h; cases h
          | reg _ => delta encodeNonBranchPacket at h ⊢; exact ⟨p, h⟩
      | pop dst =>
        cases dst with
        | mem _ => delta encodeNonBranchPacket at h; cases h
        | reg _ => delta encodeNonBranchPacket at h ⊢; exact ⟨p, h⟩
      | jmp tgt | call tgt =>
        cases tgt with
        | rel _ => delta encodeNonBranchPacket at h; cases h
        | reg _ => delta encodeNonBranchPacket at h ⊢; exact ⟨p, h⟩
        | mem _ =>
          delta encodeNonBranchPacket at h ⊢
          dsimp only [bind, Except.bind, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h ⊢
          exact ite_throw_ok_zero h fun h => withRipEst_ok_zero_of_ok h

private theorem encodeAdxKind_sound {isO : Bool} {w : Width} {d : Reg w} {s : RegOrMem w}
    {resRip : Nat → ConstExpr → Except String (BitVec 32)} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (h : (do
      if w != Width.W32 && w != Width.W64 then throw "adcx/adox requires W32/W64"
      let rd ← resolveReg64 d
      withRipEst (fun rr => do
        let srm ← resolveRm rr 0 s
        let (x, b) := rmRexXB srm
        let rex := mkRex? (w == Width.W64) (regHi1 rd) x b false
        .ok { iclass := if isO then "ADOX" else "ADCX",
              spine := .legacy (!isO) isO rex,
              opcodes := [0x0F, 0x38, 0xF6], modrm? := some (regLo3 rd, srm) }) resRip) = .ok p)
    (hrip : RipResInv resRip pc (encodePacket p).length labels) :
    (w = .W32 ∨ w = .W64) ∧
    ∃ x, XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x ∧
      let ops := x.ops.filter (fun o => o.vis != "SUPP")
      x.len = (encodePacket p).length ∧ x.iclass = (if isO then "ADOX" else "ADCX") ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = (if isO then 3 else 0) ∧
      x.env.get "OSZ" = 0 ∧ x.env.get "PREFIX66" = (if isO then 0 else 1) ∧
      ∃ o0 o1, ops = [o0, o1] ∧
        (∃ nm, o0.reg? = some nm ∧ xedRegMatches d nm) ∧
        xedFixedRmMatches s o1 x.env pc (encodePacket p).length labels := by
  dsimp only [bind, Except.bind] at h
  peel1 h => _ hbad
  peel1 h => rd hrd
  have hw32_64 : w = .W32 ∨ w = .W64 := by revert hbad; cases w <;> decide
  obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, hp66, o0, o1, hopsEq, ho0M, ho1M⟩ :=
    encodeAdxOp_sound (isO := isO) tail hw32_64 hrd h hrip
  exact ⟨hw32_64, x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, hp66, o0, o1, hopsEq, ho0M, ho1M⟩

private theorem encodeNonBranchPacket_sound_priv
    {resRip : Nat → ConstExpr → Except String (BitVec 32)} {ins : Instr} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (h : encodeNonBranchPacket resRip ins = .ok p)
    (hrip : RipResInv resRip pc (encodePacket p).length labels) :
    XedKrakenDecodeRel (encodePacket p ++ tail) (encodePacket p).length ins pc labels := by
  cases ins with
  | avx az aw op =>
    cases az with
    | W8 | W16 | W32 => delta encodeNonBranchPacket at h; cases h
    | W64 => exact encodeAvxPacket_sound tail h hrip
  | regular aw w op =>
    cases aw with
    | W8 | W16 | W32 => delta encodeNonBranchPacket at h; cases h
    | W64 =>
      cases op with
      | add d s | or d s | adc d s | sbb d s | and d s | sub d s | xor d s | cmp d s =>
        obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, o0, o1, hopsEq, ho0M, ho1M⟩ :=
          encodeAluOp_sound tail h hrip
        exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hic, hosz, o0, o1, hopsEq, ho0M, ho1M⟩
      | not d | neg d | mul d | imul1 d | div d | idiv d | inc d | dec d =>
        delta encodeNonBranchPacket at h
        obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, o0, hopsEq, ho0M⟩ :=
          encodeRmGrp_sound tail (by decide)
            (fun m => hasFormSpec_rmGrp (w == .W8) m (by simp)) (by decide) (by decide) h hrip
        exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hic, hosz, o0, hopsEq, ho0M⟩
      | rol d c | ror d c | shl d c | shr d c | sar d c =>
        delta encodeNonBranchPacket at h
        obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, o0, o1, hopsEq, ho0M, ho1M⟩ :=
          encodeShiftOp_sound tail (by decide)
            (fun w8 m ic io => hasFormSpec_shift w8 m ic io (by simp)) h hrip
        exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hic, hosz, o0, o1, hopsEq, ho0M, ho1M⟩
      | shld d s c | shrd d s c =>
        delta encodeNonBranchPacket at h
        obtain ⟨hw8, x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz,
            o0, o1, o2, hopsEq, ho0M, ho1M, ho2M⟩ :=
          encodeDoubleShiftOp_sound tail (by decide)
            (fun m ic => hasFormSpec_doubleShift m ic (by simp)) (by decide) (by decide) h hrip
        exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hw8, hic, hosz,
          o0, o1, o2, hopsEq, ho0M, ho1M, ho2M⟩
      | shlx d s1 s2 | sarx d s1 s2 | shrx d s1 s2 =>
        delta encodeNonBranchPacket at h
        obtain ⟨hw, x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz,
            o0, o1, o2, hopsEq, ho0M, ho1M, ho2M⟩ :=
          encodeBmi2ShiftOp_sound tail (by decide)
            (fun m => hasFormSpec_bmi2 (w == .W64) m (by decide)) h hrip
        exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hw, hic, hosz,
          o0, o1, o2, hopsEq, ho0M, ho1M, ho2M⟩
      | popcnt d s | tzcnt d s | lzcnt d s =>
        delta encodeNonBranchPacket at h
        dsimp only [bind, Except.bind] at h
        by_cases hw8 : w = .W8
        · subst hw8; cases h
        · have hw8f : (w == .W8) = false := width_beq_false_of_ne hw8
          simp only [hw8f, Bool.false_eq_true, ↓reduceIte] at h
          cases hrd : resolveReg64 d with
          | error _ => rw [hrd] at h; cases h
          | ok rd =>
            rw [hrd] at h
            obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, o0, o1, hopsEq, ho0M, ho1M⟩ :=
              encodeBitcntOp_sound tail (by decide) (fun m => hasFormSpec_bitcnt m (by simp))
                (by decide) hw8 hrd h hrip
            exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hw8, hic, hosz,
              o0, o1, hopsEq, ho0M, ho1M⟩
      | adcx d s =>
        obtain ⟨hw, x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, hp66,
            o0, o1, hopsEq, ho0M, ho1M⟩ :=
          encodeAdxKind_sound (isO := false) tail h hrip
        exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hw, hic, hosz, hp66,
          o0, o1, hopsEq, ho0M, ho1M⟩
      | adox d s =>
        obtain ⟨hw, x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, hp66,
            o0, o1, hopsEq, ho0M, ho1M⟩ :=
          encodeAdxKind_sound (isO := true) tail h hrip
        exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hw, hic, hosz, hp66,
          o0, o1, hopsEq, ho0M, ho1M⟩
      | mov d s =>
        obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, o0, o1, hopsEq, ho0M, ho1M⟩ :=
          encodeMovOp_sound tail h hrip
        exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hic, hosz, o0, o1, hopsEq, ho0M, ho1M⟩
      | movsx d s =>
        delta encodeNonBranchPacket at h
        obtain ⟨hp, x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz,
            o0, o1, hopsEq, ho0M, hdR, ho1M⟩ :=
          encodeMovsxOp_sound tail h hrip
        cases d with
        | reg _ =>
          exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hp, hic, hosz,
            o0, o1, hopsEq, ho0M, trivial, ho1M⟩
        | mem _ => exact False.elim hdR
      | movzx d s =>
        delta encodeNonBranchPacket at h
        obtain ⟨hp, x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz,
            o0, o1, hopsEq, ho0M, hdR, ho1M⟩ :=
          encodeMovzxOp_sound tail h hrip
        cases d with
        | reg _ =>
          exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hp, hic, hosz,
            o0, o1, hopsEq, ho0M, trivial, ho1M⟩
        | mem _ => exact False.elim hdR
      | setcc cc d =>
        delta encodeNonBranchPacket at h
        dsimp only [bind, Except.bind] at h
        by_cases hw8 : w = .W8
        · subst hw8
          have hwf : (Width.W8 != .W8) = false := rfl
          rw [hwf] at h
          obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, o0, hopsEq, ho0M⟩ :=
            encodeSetccPacket_sound tail h hrip
          exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, rfl, hic, hosz, o0, hopsEq, ho0M⟩
        · have hbad : (w != .W8) = true := by simp [bne, width_beq_false_of_ne hw8]
          simp only [hbad, ↓reduceIte] at h; cases h
      | cmovcc cc d s =>
        delta encodeNonBranchPacket at h
        dsimp only [bind, Except.bind] at h
        by_cases hw8 : w = .W8
        · subst hw8; cases h
        · have hw8f : (w == .W8) = false := width_beq_false_of_ne hw8
          simp only [hw8f, Bool.false_eq_true, ↓reduceIte] at h
          cases hrd : resolveReg64 d with
          | error _ => rw [hrd] at h; cases h
          | ok rd =>
            rw [hrd] at h
            obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, o0, o1, hopsEq, ho0M, ho1M⟩ :=
              encodeCmovccPacket_sound tail hw8 hrd h hrip
            exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hw8, hic, hosz,
              o0, o1, hopsEq, ho0M, ho1M⟩
      | lea d a =>
        delta encodeNonBranchPacket at h
        dsimp only [bind, Except.bind] at h
        by_cases hw8 : w = .W8
        · subst hw8; cases h
        · have hw8f : (w == .W8) = false := width_beq_false_of_ne hw8
          simp only [hw8f, Bool.false_eq_true, ↓reduceIte] at h
          cases hrd : resolveReg64 d with
          | error _ => rw [hrd] at h; cases h
          | ok rd =>
            rw [hrd] at h
            obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, o0, o1, hopsEq, ho0M, ho1M⟩ :=
              encodeLeaPacket_sound tail hw8 hrd h hrip
            exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hw8, hic, hosz,
              o0, o1, hopsEq, ho0M, ho1M⟩
      | test a b =>
        obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, o0, o1, hopsEq, ho0M, ho1M⟩ :=
          encodeTestOp_sound tail h hrip
        exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hic, hosz, o0, o1, hopsEq, ho0M, ho1M⟩
      | imul b1 d s =>
        cases b1 with
        | some _ => delta encodeNonBranchPacket at h; cases h
        | none =>
          cases d with
          | mem _ => delta encodeNonBranchPacket at h; cases h
          | reg dr =>
            delta encodeNonBranchPacket at h
            obtain ⟨hw8, x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, hrest⟩ :=
              encodeImul2Op_sound tail h hrip
            cases s with
            | regOrMem _ =>
              exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hw8, hic, hosz, hrest⟩
            | imm _ =>
              exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hw8, hic, hosz, hrest⟩
      | bswap d =>
        delta encodeNonBranchPacket at h
        obtain ⟨hw, x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, o0, hopsEq, ho0M⟩ :=
          encodeBswapOp_sound tail h
        exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hw, hic, hosz, o0, hopsEq, ho0M⟩
      | rorx d s c =>
        delta encodeNonBranchPacket at h
        obtain ⟨hw, x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz,
            o0, o1, o2, n, hopsEq, ho0M, ho1M, hev, hge, hlt, ho2Eq⟩ :=
          encodeRorxOp_sound tail h hrip
        exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hw, hic, hosz,
          o0, o1, o2, n, hopsEq, ho0M, ho1M, hev, hge, hlt, ho2Eq⟩
      | mulx hi lo s =>
        delta encodeNonBranchPacket at h
        obtain ⟨hw, x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz,
            o0, o1, o2, hopsEq, ho0M, ho1M, ho2M⟩ :=
          encodeMulxOp_sound tail h hrip
        exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hw, hic, hosz,
          o0, o1, o2, hopsEq, ho0M, ho1M, ho2M⟩
      | jmp tgt =>
        cases tgt with
        | rel _ => delta encodeNonBranchPacket at h; cases h
        | reg r =>
          delta encodeNonBranchPacket at h
          by_cases hw64 : w = .W64
          · subst hw64
            dsimp only [bind, Except.bind] at h
            obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, hp66, he3,
                o0, nm, hopsEq, hnm, hxm⟩ :=
              encodeCtrlRegInd_sound false h tail
            exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, rfl, hic, hosz, hp66, he3,
              o0, nm, hopsEq, hnm, hxm⟩
          · have hbad : (w != .W64) = true := by simp [bne, width_beq_false_of_ne hw64]
            simp only [bind, Except.bind, hbad, ↓reduceIte] at h; cases h
        | mem a =>
          delta encodeNonBranchPacket at h
          by_cases hw64 : w = .W64
          · subst hw64
            dsimp only [bind, Except.bind] at h
            obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, hp66,
                o0, m, hopsEq, hm, hxm, hmw⟩ :=
              encodeCtrlMemInd_sound false tail h hrip
            exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, rfl, hic, hosz, hp66,
              o0, m, hopsEq, hm, hxm, hmw⟩
          · have hbad : (w != .W64) = true := by simp [bne, width_beq_false_of_ne hw64]
            simp only [bind, Except.bind, hbad, ↓reduceIte] at h; cases h
      | call tgt =>
        cases tgt with
        | rel _ => delta encodeNonBranchPacket at h; cases h
        | reg r =>
          delta encodeNonBranchPacket at h
          by_cases hw64 : w = .W64
          · subst hw64
            dsimp only [bind, Except.bind] at h
            obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, hp66, he3,
                o0, nm, hopsEq, hnm, hxm⟩ :=
              encodeCtrlRegInd_sound true h tail
            exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, rfl, hic, hosz, hp66, he3,
              o0, nm, hopsEq, hnm, hxm⟩
          · have hbad : (w != .W64) = true := by simp [bne, width_beq_false_of_ne hw64]
            simp only [bind, Except.bind, hbad, ↓reduceIte] at h; cases h
        | mem a =>
          delta encodeNonBranchPacket at h
          by_cases hw64 : w = .W64
          · subst hw64
            dsimp only [bind, Except.bind] at h
            obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, hp66,
                o0, m, hopsEq, hm, hxm, hmw⟩ :=
              encodeCtrlMemInd_sound true tail h hrip
            exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, rfl, hic, hosz, hp66,
              o0, m, hopsEq, hm, hxm, hmw⟩
          · have hbad : (w != .W64) = true := by simp [bne, width_beq_false_of_ne hw64]
            simp only [bind, Except.bind, hbad, ↓reduceIte] at h; cases h
      | push opd =>
        cases opd with
        | imm _ => delta encodeNonBranchPacket at h; cases h
        | regOrMem rm =>
          cases rm with
          | mem _ => delta encodeNonBranchPacket at h; cases h
          | reg r =>
            delta encodeNonBranchPacket at h
            by_cases hw64 : w = .W64
            · subst hw64
              dsimp only [bind, Except.bind] at h
              obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, he3,
                  o0, nm, hopsEq, hnm, hxm⟩ :=
                encodePushPop_sound false h tail
              exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, rfl, hic, hosz, he3,
                o0, nm, hopsEq, hnm, hxm⟩
            · have hbad : (w != .W64) = true := by simp [bne, width_beq_false_of_ne hw64]
              simp only [bind, Except.bind, hbad, ↓reduceIte] at h; cases h
      | pop dst =>
        cases dst with
        | mem _ => delta encodeNonBranchPacket at h; cases h
        | reg r =>
          delta encodeNonBranchPacket at h
          by_cases hw64 : w = .W64
          · subst hw64
            dsimp only [bind, Except.bind] at h
            obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, he3,
                o0, nm, hopsEq, hnm, hxm⟩ :=
              encodePushPop_sound true h tail
            exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, rfl, hic, hosz, he3,
              o0, nm, hopsEq, hnm, hxm⟩
          · have hbad : (w != .W64) = true := by simp [bne, width_beq_false_of_ne hw64]
            simp only [bind, Except.bind, hbad, ↓reduceIte] at h; cases h
      | ret =>
        delta encodeNonBranchPacket at h
        by_cases hw64 : w = .W64
        · subst hw64
          dsimp only [bind, Except.bind] at h
          cases h
          obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, hp66, he3, hops0⟩ :=
            encodeRet_sound tail
          exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, rfl, hic, hosz, hp66, he3, hops0⟩
        · have hbad : (w != .W64) = true := by simp [bne, width_beq_false_of_ne hw64]
          simp only [bind, Except.bind, hbad, ↓reduceIte] at h; cases h
      | prefetch hint a =>
        delta encodeNonBranchPacket at h
        by_cases hw64 : w = .W64
        · subst hw64
          dsimp only [bind, Except.bind] at h
          cases hint with
          | t0 =>
            simp only at h
            obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz,
                o0, m, hopsEq, hm, hmw, hxm⟩ :=
              encodePrefetch_sound .t0 tail h hrip
            exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, rfl, hic, hosz,
              o0, m, hopsEq, hm, hmw, hxm⟩
          | t1 =>
            simp only at h
            obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz,
                o0, m, hopsEq, hm, hmw, hxm⟩ :=
              encodePrefetch_sound .t1 tail h hrip
            exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, rfl, hic, hosz,
              o0, m, hopsEq, hm, hmw, hxm⟩
          | t2 | nta =>
            simp only at h; cases h
        · have hbad : (w != .W64) = true := by simp [bne, width_beq_false_of_ne hw64]
          simp only [bind, Except.bind, hbad, ↓reduceIte] at h; cases h
      | nop len =>
        delta encodeNonBranchPacket at h
        by_cases hw64 : w = .W64
        · subst hw64
          dsimp only [bind, Except.bind] at h
          exact encodeNop_sound tail h
        · have hbad : (w != .W64) = true := by simp [bne, width_beq_false_of_ne hw64]
          simp only [bind, Except.bind, hbad, ↓reduceIte] at h; cases h
      | jcc _ _ | movs _ | stos _ | rcl _ _ | rcr _ _ | cld | std | nopalign _ _
      | bsr _ _ | btc _ _ | xchg _ _ =>
        delta encodeNonBranchPacket at h; cases h

public theorem encodeNonBranchPacket_sound
    {resRip : Nat → ConstExpr → Except String (BitVec 32)} {ins : Instr} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (h : encodeNonBranchPacket resRip ins = .ok p)
    (hrip : RipResInv resRip pc (encodePacket p).length labels) :
    XedKrakenDecodeRel (encodePacket p ++ tail) (encodePacket p).length ins pc labels :=
  encodeNonBranchPacket_sound_priv tail h hrip

private theorem isRelBranchInstr_ok_elim {ins : Instr} {isJcc : Bool} {cc : CondCode}
    {tgt : Sum String Int}
    (hbr : isRelBranchInstr ins = some (isJcc, cc, .ok tgt)) :
    (∃ sym, isJcc = true ∧ tgt = .inl sym ∧ ins = .regular .W64 .W64 (.jcc cc sym)) ∨
    (∃ c0 sym, isJcc = false ∧ cc = .o ∧ tgt = .inl sym ∧ extractRelLabel? c0 = some sym ∧
      ins = .regular .W64 .W64 (.jmp (.rel c0))) ∨
    (∃ c0 v, isJcc = false ∧ cc = .o ∧ tgt = .inr v ∧ extractRelLabel? c0 = none ∧
      evalConstInt c0 = .ok v ∧ ins = .regular .W64 .W64 (.jmp (.rel c0))) := by
  cases ins with
  | avx _ _ _ => cases hbr
  | regular aw w op =>
    cases aw with
    | W8 | W16 | W32 => cases hbr
    | W64 =>
      cases w with
      | W8 | W16 | W32 => cases hbr
      | W64 =>
        cases op with
        | jcc cc0 l0 =>
          delta isRelBranchInstr at hbr; dsimp only at hbr
          cases hem : l0.isEmpty
          · rw [hem, ite_eq_right Bool.false_ne_true] at hbr
            injection hbr with hbr
            have h1 := congrArg Prod.fst hbr
            have h2 := congrArg (Prod.fst ∘ Prod.snd) hbr
            have h3 := congrArg (Prod.snd ∘ Prod.snd) hbr
            dsimp only [Function.comp] at h1 h2 h3
            injection h3 with h3
            exact Or.inl ⟨l0, h1.symm, h3.symm, h2 ▸ rfl⟩
          · rw [hem, ite_eq_left rfl] at hbr
            injection hbr with hbr
            have h3 := congrArg (Prod.snd ∘ Prod.snd) hbr
            cases h3
        | jmp tgt0 =>
          cases tgt0 with
          | reg _ | mem _ => cases hbr
          | rel c0 =>
            delta isRelBranchInstr at hbr; dsimp only at hbr
            cases hel : extractRelLabel? c0 with
            | some l0 =>
              rw [hel] at hbr; dsimp only at hbr
              cases hem : l0.isEmpty
              · rw [hem, ite_eq_right Bool.false_ne_true] at hbr
                injection hbr with hbr
                have h1 := congrArg Prod.fst hbr
                have h2 := congrArg (Prod.fst ∘ Prod.snd) hbr
                have h3 := congrArg (Prod.snd ∘ Prod.snd) hbr
                dsimp only [Function.comp] at h1 h2 h3
                injection h3 with h3
                exact Or.inr (Or.inl ⟨c0, l0, h1.symm, h2.symm, h3.symm, hel, rfl⟩)
              · rw [hem, ite_eq_left rfl] at hbr
                injection hbr with hbr
                have h3 := congrArg (Prod.snd ∘ Prod.snd) hbr
                cases h3
            | none =>
              rw [hel] at hbr; dsimp only at hbr
              injection hbr with hbr
              have h1 := congrArg Prod.fst hbr
              have h2 := congrArg (Prod.fst ∘ Prod.snd) hbr
              have h3 := congrArg (Prod.snd ∘ Prod.snd) hbr
              dsimp only [Function.comp, Except.map] at h1 h2 h3
              cases hev : evalConstInt c0 with
              | error _ => rw [hev] at h3; cases h3
              | ok v =>
                rw [hev] at h3; dsimp only at h3
                injection h3 with h3
                exact Or.inr (Or.inr ⟨c0, v, h1.symm, h2.symm, h3.symm, hel, hev, rfl⟩)
        | _ => cases hbr

private theorem isRelCallInstr_ok_elim {ins : Instr} {tgt : Sum String Int}
    (hrc : isRelCallInstr ins = some (.ok tgt)) :
    (∃ c0 sym, tgt = .inl sym ∧ extractRelLabel? c0 = some sym ∧
      ins = .regular .W64 .W64 (.call (.rel c0))) ∨
    (∃ c0 v, tgt = .inr v ∧ extractRelLabel? c0 = none ∧ evalConstInt c0 = .ok v ∧
      ins = .regular .W64 .W64 (.call (.rel c0))) := by
  cases ins with
  | avx _ _ _ => cases hrc
  | regular aw w op =>
    cases aw with
    | W8 | W16 | W32 => cases hrc
    | W64 =>
      cases w with
      | W8 | W16 | W32 => cases hrc
      | W64 =>
        cases op with
        | call tgt0 =>
          cases tgt0 with
          | reg _ | mem _ => cases hrc
          | rel c0 =>
            delta isRelCallInstr at hrc; dsimp only at hrc
            cases hel : extractRelLabel? c0 with
            | some l0 =>
              rw [hel] at hrc; dsimp only at hrc
              cases hem : l0.isEmpty
              · rw [hem, ite_eq_right Bool.false_ne_true] at hrc
                injection hrc with hrc; injection hrc with hrc
                exact Or.inl ⟨c0, l0, hrc.symm, hel, rfl⟩
              · rw [hem, ite_eq_left rfl] at hrc
                injection hrc with hrc; cases hrc
            | none =>
              rw [hel] at hrc; dsimp only [Except.map] at hrc
              injection hrc with hrc
              cases hev : evalConstInt c0 with
              | error _ => rw [hev] at hrc; cases hrc
              | ok v =>
                rw [hev] at hrc; dsimp only at hrc
                injection hrc with hrc
                exact Or.inr ⟨c0, v, hrc.symm, hel, hev, rfl⟩
        | _ => cases hrc

private theorem encodeDirectiveAt_branch_decode
    {lookup : String → Option Nat} {labels : Kraken.Label → Int64}
    (baseAddr : Int64)
    (hlbl : ∀ sym tpc, lookup sym = some tpc → labels sym = baseAddr + Int64.ofNat tpc)
    {curPc : Nat} {ins : Instr} {isJcc isShort : Bool} {cc : CondCode}
    {tgt : Sum String Int} {delta : Int} {pkt : EncPacket}
    (hbr : isRelBranchInstr ins = some (isJcc, cc, .ok tgt))
    (hp : resolveBranchPacket isJcc isShort cc delta = .ok pkt)
    (hdelta : match tgt with
      | .inl sym => ∃ tpc, lookup sym = some tpc ∧
          delta = (tpc : Int) - ((curPc + (encodePacket pkt).length : Nat) : Int)
      | .inr d => delta = d)
    (tail : List UInt8) :
    XedKrakenDecodeRel (encodePacket pkt ++ tail) (encodePacket pkt).length ins
      (baseAddr + Int64.ofNat curPc) labels := by
  obtain ⟨_, x, hxd, hlen, hic, hdw, hasz, hseg, hlock, hrep, hosz, hp66, he3,
      o0, disp, hopsEq, hlhs, ho0i, hext⟩ :=
    resolveBranchPacket_sound_priv isJcc isShort cc delta hp tail
  have hdwOr : (if isShort then 8 else 32) = 8 ∨ (if isShort then 8 else 32) = 32 := by
    cases isShort <;> decide
  rcases isRelBranchInstr_ok_elim hbr with
    ⟨sym, rfl, rfl, rfl⟩ | ⟨c0, sym, rfl, rfl, rfl, hel, rfl⟩ |
      ⟨c0, v, rfl, rfl, rfl, hel, hev, rfl⟩
  · rcases hdelta with ⟨tpc, hlkp, rfl⟩
    have hrel : xedRelMatches (.sub (.label sym) .after_current_instruction) o0
        (if isShort then 8 else 32)
        (baseAddr + Int64.ofNat curPc) (encodePacket pkt).length labels := by
      refine ⟨hlhs, hdwOr, disp, ho0i, ?_⟩
      dsimp only [extractRelLabel?]
      rw [int64_pc_add_delta baseAddr curPc (encodePacket pkt).length tpc _ hext,
        hlbl sym tpc hlkp]
    exact ⟨x, hxd, hlen, ⟨hasz, hseg, hlock, hrep⟩, rfl, hic, hosz, hp66, he3, o0, hopsEq,
      hdw ▸ hrel⟩
  · rcases hdelta with ⟨tpc, hlkp, rfl⟩
    have hrel : xedRelMatches c0 o0 (if isShort then 8 else 32)
        (baseAddr + Int64.ofNat curPc) (encodePacket pkt).length labels := by
      refine ⟨hlhs, hdwOr, disp, ho0i, ?_⟩
      rw [hel]; dsimp only
      rw [int64_pc_add_delta baseAddr curPc (encodePacket pkt).length tpc _ hext,
        hlbl sym tpc hlkp]
    exact ⟨x, hxd, hlen, ⟨hasz, hseg, hlock, hrep⟩, rfl, hic, hosz, hp66, he3, o0, hopsEq,
      hdw ▸ hrel⟩
  · dsimp only at hdelta; subst hdelta
    have hrel : xedRelMatches c0 o0 (if isShort then 8 else 32)
        (baseAddr + Int64.ofNat curPc) (encodePacket pkt).length labels :=
      ⟨hlhs, hdwOr, disp, ho0i, by rw [hel]; exact ⟨delta, hev, hext⟩⟩
    exact ⟨x, hxd, hlen, ⟨hasz, hseg, hlock, hrep⟩, rfl, hic, hosz, hp66, he3, o0, hopsEq,
      hdw ▸ hrel⟩

private theorem encodeDirectiveAt_call_decode
    {lookup : String → Option Nat} {labels : Kraken.Label → Int64}
    (baseAddr : Int64)
    (hlbl : ∀ sym tpc, lookup sym = some tpc → labels sym = baseAddr + Int64.ofNat tpc)
    {curPc : Nat} {ins : Instr} {tgt : Sum String Int} {delta : Int} {d32 : BitVec 32}
    (hrc : isRelCallInstr ins = some (.ok tgt))
    (hc32 : checkSignedBits "call rel32" 32 delta = .ok d32)
    (hdelta : match tgt with
      | .inl sym => ∃ tpc, lookup sym = some tpc ∧
          delta = (tpc : Int) - ((curPc + 5 : Nat) : Int)
      | .inr d => delta = d)
    (tail : List UInt8) :
    let pkt : EncPacket :=
      { iclass := "CALL_NEAR", spine := .legacy false false none,
        opcodes := [0xE8], imm := .u32 d32 }
    XedKrakenDecodeRel (encodePacket pkt ++ tail) (encodePacket pkt).length ins
      (baseAddr + Int64.ofNat curPc) labels := by
  intro pkt
  obtain ⟨hsz, x, hxd, hlen, hic, hdw, hasz, hseg, hlock, hrep, hosz, hp66, he3,
      o0, disp, hopsEq, hlhs, ho0i, hext⟩ :=
    encodeCallRel32_sound_priv delta hc32 tail
  rcases isRelCallInstr_ok_elim hrc with
    ⟨c0, sym, rfl, hel, rfl⟩ | ⟨c0, v, rfl, hel, hev, rfl⟩
  · rcases hdelta with ⟨tpc, hlkp, rfl⟩
    rw [← hsz] at hext
    have hrel : xedRelMatches c0 o0 32 (baseAddr + Int64.ofNat curPc)
        (encodePacket pkt).length labels := by
      refine ⟨hlhs, Or.inr rfl, disp, ho0i, ?_⟩
      rw [hel]; dsimp only
      rw [int64_pc_add_delta baseAddr curPc (encodePacket pkt).length tpc _ hext,
        hlbl sym tpc hlkp]
    exact ⟨x, hxd, hlen, ⟨hasz, hseg, hlock, hrep⟩, rfl, hic, hdw, hosz, hp66, he3, o0, hopsEq,
      hdw ▸ hrel⟩
  · dsimp only at hdelta; subst hdelta
    have hrel : xedRelMatches c0 o0 32 (baseAddr + Int64.ofNat curPc)
        (encodePacket pkt).length labels :=
      ⟨hlhs, Or.inr rfl, disp, ho0i, by rw [hel]; exact ⟨delta, hev, hext⟩⟩
    exact ⟨x, hxd, hlen, ⟨hasz, hseg, hlock, hrep⟩, rfl, hic, hdw, hosz, hp66, he3, o0, hopsEq,
      hdw ▸ hrel⟩

private theorem encodeDirectiveAt_instr_sound_priv
    {rc : RelaxChoices} {lookup : String → Option Nat} {labels : Kraken.Label → Int64}
    (baseAddr : Int64)
    (hlbl : ∀ sym tpc, lookup sym = some tpc → labels sym = baseAddr + Int64.ofNat tpc)
    {curPc brIdx : Nat} {ins : Instr} {bs : List UInt8} {brIdx' : Nat}
    (h : encodeDirectiveAt rc lookup curPc brIdx (.instr ins) = .ok (bs, brIdx')) :
    (dirByteLen rc brIdx (.instr ins) = .ok (bs.length, brIdx') ∧
      1 ≤ bs.length ∧ bs.length ≤ 15) ∧
    ∀ tail : List UInt8,
      XedKrakenDecodeRel (bs ++ tail) bs.length ins (baseAddr + Int64.ofNat curPc) labels := by
  delta encodeDirectiveAt at h
  delta dirByteLen
  dsimp only at h ⊢
  cases hbr : isRelBranchInstr ins with
  | some br =>
    rcases br with ⟨isJcc, cc, res⟩
    rw [hbr] at h
    dsimp only [bind, Except.bind] at h
    cases res with
    | error _ => cases h
    | ok tgt =>
      dsimp only at h ⊢
      let isShort := rc.isShortBranch brIdx
      let len := if isShort then 2 else if isJcc then 6 else 5
      cases tgt with
      | inl sym =>
        dsimp only at h
        cases hlkp : lookup sym with
        | none => rw [hlkp] at h; cases h
        | some tpc =>
          rw [hlkp] at h; dsimp only at h
          let delta : Int := (tpc : Int) - ((curPc + len : Nat) : Int)
          cases hp : resolveBranchPacket isJcc isShort cc delta with
          | error _ => rw [hp] at h; cases h
          | ok pkt =>
            rw [hp] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have hsz : (encodePacket pkt).length = len :=
              (resolveBranchPacket_sound_priv _ _ _ _ hp []).1
            have hb1 : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 := by
              rw [hsz]; dsimp only [len]; cases isShort <;> cases isJcc <;> decide
            refine ⟨⟨by simp only [bind, Except.bind, hsz, len, isShort], hb1⟩,
              fun tail => encodeDirectiveAt_branch_decode baseAddr hlbl hbr hp
                ⟨tpc, hlkp, by rw [hsz]⟩ tail⟩
      | inr delta =>
        dsimp only at h
        cases hp : resolveBranchPacket isJcc isShort cc delta with
        | error _ => rw [hp] at h; cases h
        | ok pkt =>
          rw [hp] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hsz : (encodePacket pkt).length = len :=
            (resolveBranchPacket_sound_priv _ _ _ _ hp []).1
          have hb1 : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 := by
            rw [hsz]; dsimp only [len]; cases isShort <;> cases isJcc <;> decide
          refine ⟨⟨by simp only [bind, Except.bind, hsz, len, isShort], hb1⟩,
            fun tail => encodeDirectiveAt_branch_decode baseAddr hlbl hbr hp rfl tail⟩
  | none =>
    rw [hbr] at h
    cases hrc : isRelCallInstr ins with
    | some res =>
      rw [hrc] at h
      dsimp only [bind, Except.bind] at h
      cases res with
      | error _ => cases h
      | ok tgt =>
        dsimp only at h ⊢
        cases tgt with
        | inl sym =>
          dsimp only at h
          cases hlkp : lookup sym with
          | none => rw [hlkp] at h; cases h
          | some tpc =>
            rw [hlkp] at h; dsimp only at h
            let delta : Int := (tpc : Int) - ((curPc + 5 : Nat) : Int)
            cases hc32 : checkSignedBits "call rel32" 32 delta with
            | error _ => rw [hc32] at h; cases h
            | ok d32 =>
              rw [hc32] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              exact ⟨⟨rfl, by change 1 ≤ 5 ∧ 5 ≤ 15; decide⟩,
                fun tail => encodeDirectiveAt_call_decode baseAddr hlbl hrc hc32
                  ⟨tpc, hlkp, rfl⟩ tail⟩
        | inr delta =>
          dsimp only at h
          cases hc32 : checkSignedBits "call rel32" 32 delta with
          | error _ => rw [hc32] at h; cases h
          | ok d32 =>
            rw [hc32] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact ⟨⟨rfl, by change 1 ≤ 5 ∧ 5 ≤ 15; decide⟩,
              fun tail => encodeDirectiveAt_call_decode baseAddr hlbl hrc hc32 rfl tail⟩
    | none =>
      rw [hrc] at h; dsimp only at h ⊢
      let rr : Nat → ConstExpr → Except String (BitVec 32) := fun len disp =>
        match extractRelLabel? disp with
        | some sym =>
          match lookup sym with
          | some tpc => checkSignedBits "ripRel32" 32 ((tpc : Int) - ((curPc + len : Nat) : Int))
          | none => .error s!"undefined RIP-relative target '{sym}'"
        | none => do checkSignedBits "ripRel32" 32 (← evalConstInt disp)
      change (encodeNonBranchPacket rr ins >>= fun pkt => .ok (encodePacket pkt, brIdx)) =
        .ok (bs, brIdx') at h
      cases hpk : encodeNonBranchPacket rr ins with
      | error _ => rw [hpk] at h; cases h
      | ok pkt =>
        rw [hpk] at h; dsimp only [bind, Except.bind] at h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hdec : ∀ tail : List UInt8,
            XedKrakenDecodeRel (encodePacket pkt ++ tail) (encodePacket pkt).length ins
              (baseAddr + Int64.ofNat curPc) labels := by
          intro tail
          refine encodeNonBranchPacket_sound_priv tail hpk ?_
          intro c d32 hr
          dsimp only [rr] at hr
          cases hel : extractRelLabel? c with
          | some sym =>
            rw [hel] at hr; dsimp only at hr ⊢
            cases hlkp : lookup sym with
            | none => rw [hlkp] at hr; cases hr
            | some tpc =>
              rw [hlkp] at hr
              obtain ⟨_, _, _, hse⟩ := checkSignedBits_spec (by decide) (by decide) hr
              rw [int64_pc_add_delta baseAddr curPc (encodePacket pkt).length tpc _ hse,
                hlbl sym tpc hlkp]
          | none =>
            rw [hel] at hr; dsimp only [bind, Except.bind] at hr ⊢
            cases hev : evalConstInt c with
            | error _ => rw [hev] at hr; cases hr
            | ok v =>
              rw [hev] at hr
              obtain ⟨_, _, _, hse⟩ := checkSignedBits_spec (by decide) (by decide) hr
              exact ⟨v, rfl, hse⟩
        have hb : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 := by
          obtain ⟨x, hxd, hxm⟩ := hdec []
          have hlen : x.len = (encodePacket pkt).length := hxm.1
          cases hxd with
          | mk _ _ _ _ h1 h15 _ =>
            dsimp only at hlen; rw [← hlen]
            exact ⟨h1, h15⟩
        obtain ⟨pkt0, hp0⟩ := encodeNonBranchPacket_ok_zero_of_ok hpk
        have hlenEq := encodeNonBranchPacket_len_eq_priv _ _ _ _ _ hpk hp0
        refine ⟨⟨?_, hb⟩, hdec⟩
        dsimp only [bind, Except.bind]
        rw [hp0]; dsimp only
        rw [hlenEq]

public theorem encodeDirectiveAt_instr_sound
    {rc : RelaxChoices} {lookup : String → Option Nat} {labels : Kraken.Label → Int64}
    (baseAddr : Int64)
    (hlbl : ∀ sym tpc, lookup sym = some tpc → labels sym = baseAddr + Int64.ofNat tpc)
    {curPc brIdx : Nat} {ins : Instr} {bs : List UInt8} {brIdx' : Nat}
    (h : encodeDirectiveAt rc lookup curPc brIdx (.instr ins) = .ok (bs, brIdx')) :
    (dirByteLen rc brIdx (.instr ins) = .ok (bs.length, brIdx') ∧
      1 ≤ bs.length ∧ bs.length ≤ 15) ∧
    ∀ tail : List UInt8,
      XedKrakenDecodeRel (bs ++ tail) bs.length ins (baseAddr + Int64.ofNat curPc) labels :=
  encodeDirectiveAt_instr_sound_priv baseAddr hlbl h

end LeanQbe.T.Amd64.AsmV2
