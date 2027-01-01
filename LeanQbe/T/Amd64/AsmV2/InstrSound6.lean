module

public import LeanQbe.T.Amd64.AsmV2.InstrSound2
public import LeanQbe.T.Amd64.AsmV2.InstrSound3
public import LeanQbe.T.Amd64.AsmV2.InstrSound4
public import LeanQbe.T.Amd64.AsmV2.InstrSound5
public import LeanQbe.T.Amd64.AsmV2.InstrSoundVec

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

open LeanQbe.T.Asm Kraken.X64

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
    | W8 | W16 | W32 =>
      cases op with
      | nop => unfold encodeNonBranchPacket at h1 h2; rw [h1] at h2; cases h2; rfl
      | _ => unfold encodeNonBranchPacket at h1; cases h1
    | W64 =>
      cases op with
      | nop => unfold encodeNonBranchPacket at h1 h2; rw [h1] at h2; cases h2; rfl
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
      | bswap _ | ret =>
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
      | jcc _ _ | movs _ | stos _ | rcl _ _ | rcr _ _ | cld | std | cbw | cwd
      | movbe _ _ | bsf _ _ | bsr _ _ | bt _ _ | bts _ _ | btr _ _ | btc _ _ | xchg _ _
      | andn _ _ _ | bextr _ _ _ | blsi _ _ | blsmsk _ _ | blsr _ _ | bzhi _ _ _
      | pdep _ _ _ | pext _ _ _ | jrcxz _ | loop _ _ =>
        delta encodeNonBranchPacket at h1; cases h1

public theorem encodeNonBranchPacket_len_eq
    (rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)) (ins : Instr) (p1 p2 : EncPacket)
    (h1 : encodeNonBranchPacket rr1 ins = .ok p1)
    (h2 : encodeNonBranchPacket rr2 ins = .ok p2) :
    (encodePacket p1).length = (encodePacket p2).length :=
  encodeNonBranchPacket_len_eq_priv rr1 rr2 ins p1 p2 h1 h2

/-! ## 2. Relative Branches, Calls, and `encodeDirectiveAt` Soundness -/

private theorem except_bind_ok_cps {α β : Type} {x : Except String α}
    {f : α → Except String β} {y : β}
    (h : (x >>= f) = .ok y) {P : Prop} (k : ∀ a, x = .ok a → f a = .ok y → P) : P := by
  cases hx : x with
  | error _ => rw [hx] at h; cases h
  | ok a => rw [hx] at h; exact k a hx h

private theorem except_guard_ok_cps {c : Bool} {msg : String} {β : Type} {rest : Except String β}
    {y : β} (h : (if c = true then Except.error msg else rest) = .ok y) {P : Prop}
    (k : c = false → rest = .ok y → P) : P := by
  cases hc : c with
  | true => rw [hc] at h; cases h
  | false => rw [hc] at h; exact k hc h

private theorem int64_pc_add_delta {m : Nat} (baseAddr : Int64) (curPc len tpc : Nat)
    (bv : BitVec m)
    (hbv : bv.signExtend 64 = BitVec.ofInt 64 ((tpc : Int) - ((curPc + len : Nat) : Int))) :
    (baseAddr + Int64.ofNat curPc) + Int64.ofNat len + Int64.ofBitVec (bv.signExtend 64) =
      baseAddr + Int64.ofNat tpc := by
  have hbv_eq : ((baseAddr + Int64.ofNat curPc) + Int64.ofNat len +
      Int64.ofBitVec (bv.signExtend 64)).toBitVec = (baseAddr + Int64.ofNat tpc).toBitVec := by
    simp only [Int64.toBitVec_add, Int64.toBitVec_ofBitVec, Int64.toBitVec_ofNat', hbv]
    rw [BitVec.add_assoc baseAddr.toBitVec, BitVec.add_assoc baseAddr.toBitVec]
    congr 1
    rw [← BitVec.ofNat_add, ← BitVec.ofInt_natCast 64 (curPc + len),
      ← BitVec.ofInt_natCast 64 tpc, ← BitVec.ofInt_add, Int.add_comm, Int.sub_add_cancel]
  cases a : (baseAddr + Int64.ofNat curPc) + Int64.ofNat len + Int64.ofBitVec (bv.signExtend 64)
  cases b : baseAddr + Int64.ofNat tpc
  rw [a, b] at hbv_eq
  exact congrArg Int64.ofUInt64 (UInt64.eq_of_toBitVec_eq hbv_eq)

private theorem relbr_pkt_sound {p : EncPacket} {d : XedFormDesc} {ic : String}
    {dw len : Nat} {delta : Int} (tail : List UInt8)
    (hlenEq : (encodePacket p).length = len) (hlen : 1 ≤ len ∧ len ≤ 15)
    (hspec : hasFormSpec d = true) (hval : validPacket p = true)
    (hmat : PacketMatchesDesc p false true d = true)
    (hsp : p.spine = .legacy false false none) (hic : d.key.iclass = ic)
    (hroles : d.roles = [.relbr]) (hdf : (d.hasDf64 || d.hasForce64) = true)
    (hnoAdx : (d.key.iclass == "ADCX" || d.key.iclass == "ADOX") = false)
    (hnoVec66 : (rolesHasVec d.roles && isRefining66Iclass d.key.iclass) = false)
    (himm : ∀ env, ImmEnvAt p false true env →
      env.get "DISP_WIDTH" = dw ∧
      (BitVec.ofNat dw (env.get "DISP")).signExtend 64 = BitVec.ofInt 64 delta) :
    (encodePacket p).length = len ∧
    ∃ x, XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x ∧
      x.len = (encodePacket p).length ∧ x.iclass = ic ∧
      x.env.get "DISP_WIDTH" = dw ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = 0 ∧
      x.env.get "OSZ" = 0 ∧ x.env.get "PREFIX66" = 0 ∧ x.env.get "EOSZ" = 3 ∧
      ∃ o0 disp, x.ops.filter (fun o => o.vis != "SUPP") = [o0] ∧
        o0.lhs = "RELBR" ∧ o0.imm? = some disp ∧
        (BitVec.ofNat dw disp).signExtend 64 = BitVec.ofInt 64 delta := by
  have _ := hlen
  obtain ⟨form, env₂, hdec⟩ :=
    encodePacket_decodes_of_desc tail hspec hval hmat (fun hc => nomatch hc)
  have hroles1 : collectOpRoles form.operands = some [.relbr] :=
    hdec.2.2.trans (congrArg some hroles)
  obtain ⟨o0, hops⟩ := nonSuppOps_1 (env := env₂) hroles1
  have hd := himm env₂ hdec.2.1.2.2.2.2.2
  have hpre := prefix_fields_of_final hdec.2.1 hnoAdx hnoVec66
  have hoszRep := hpre.2.2.2.1 false false none hsp
  have hp66 := prefix66_of_final hdec.2.1 hsp
  have he3 := hdec.2.1.2.1 hdf hoszRep.1
  exact ⟨hlenEq, _, hdec.1, rfl, hic, hd.1, hpre.1, hpre.2.1, hpre.2.2.1,
    hoszRep.2, hoszRep.1, hp66, he3, o0, env₂.get "DISP", hops.1, hops.2.1, hops.2.2, hd.2⟩

private theorem relbr_u32_imm {p : EncPacket} {d32 : BitVec 32} {delta : Int}
    (hp : p.imm = .u32 d32) (hc : checkSignedBits "near branch" 32 delta = .ok d32)
    {env : FieldEnv} (hi : ImmEnvAt p false true env) :
    env.get "DISP_WIDTH" = 32 ∧
    (BitVec.ofNat 32 (env.get "DISP")).signExtend 64 = BitVec.ofInt 64 delta := by
  obtain ⟨hbv, _, _, hse⟩ := checkSignedBits_spec (by decide) (by decide) hc
  dsimp only [ImmEnvAt] at hi; rw [hp] at hi
  exact ⟨hi.2, by rw [hi.1, hbv, BitVec.ofNat_toNat, BitVec.setWidth_eq, ← hbv]; exact hse⟩

private theorem relbr_u8_imm {p : EncPacket} {d8 : BitVec 8} {delta : Int}
    (hp : p.imm = .u8 d8) (hc : checkSignedBits "short branch" 8 delta = .ok d8)
    {env : FieldEnv} (hi : ImmEnvAt p false true env) :
    env.get "DISP_WIDTH" = 8 ∧
    (BitVec.ofNat 8 (env.get "DISP")).signExtend 64 = BitVec.ofInt 64 delta := by
  obtain ⟨hbv, _, _, hse⟩ := checkSignedBits_spec (by decide) (by decide) hc
  dsimp only [ImmEnvAt] at hi; rw [hp] at hi
  exact ⟨hi.2, by rw [hi.1, hbv, BitVec.ofNat_toNat, BitVec.setWidth_eq, ← hbv]; exact hse⟩

private theorem jcc_noAdx (cc : CondCode) :
    (("J" ++ condIclass cc) == "ADCX" || ("J" ++ condIclass cc) == "ADOX") = false := by
  cases cc <;> rfl

private theorem valid_branch_near_eq {p : EncPacket} {isJcc : Bool} {cc : CondCode}
    {d32 : BitVec 32}
    (hp : p = if isJcc then
        EncPacket.mk ("J" ++ condIclass cc) (.legacy false false none)
          [0x0F, UInt8.ofNat (0x80 + (encCond cc).toNat)] none none (.u32 d32)
      else EncPacket.mk "JMP" (.legacy false false none) [0xE9] none none (.u32 d32)) :
    (encodePacket p).length = (if isJcc then 6 else 5) ∧
    validPacket p = true ∧
    PacketMatchesDesc p false true
      (if isJcc then jccDesc cc false else jmpRelDesc false) = true := by
  subst hp; cases isJcc
  · refine ⟨rfl, validPacket_legacy_std ⟨_, _, _, rfl⟩
        (fun _ _ h0 => by
          rcases List.cons.inj h0 with ⟨rfl, rfl⟩; exact ⟨by decide, fun h => nomatch h⟩)
        (fun h => nomatch h) (fun _ _ _ h => nomatch h) (fun _ _ h => nomatch h)
        (by change 1 ≤ 5 ∧ 5 ≤ 15; decide) (fun _ h _ => nomatch h),
      packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (Or.inr ⟨rfl, (fun h => nomatch h), (fun h => nomatch h)⟩) rfl rfl rfl rfl⟩
  · refine ⟨rfl, validPacket_legacy_std ⟨_, _, _, rfl⟩
        (fun _ _ h0 => by
          rcases List.cons.inj h0 with ⟨rfl, rfl⟩; exact ⟨by decide, fun _ => List.cons_ne_nil _ _⟩)
        (fun h => nomatch h) (fun _ _ _ h => nomatch h) (fun _ _ h => nomatch h)
        (by change 1 ≤ 6 ∧ 6 ≤ 15; decide) (fun _ h _ => nomatch h),
      packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl (by cases cc <;> rfl) rfl rfl
        (Or.inr ⟨rfl, (fun h => nomatch h), (fun h => nomatch h)⟩) rfl rfl rfl rfl⟩

private theorem valid_branch_short_eq {p : EncPacket} {isJcc : Bool} {cc : CondCode}
    {d8 : BitVec 8}
    (hp : p = if isJcc then
        EncPacket.mk ("J" ++ condIclass cc) (.legacy false false none)
          [UInt8.ofNat (0x70 + (encCond cc).toNat)] none none (.u8 d8)
      else EncPacket.mk "JMP" (.legacy false false none) [0xEB] none none (.u8 d8)) :
    (encodePacket p).length = 2 ∧
    validPacket p = true ∧
    PacketMatchesDesc p false true (if isJcc then jccDesc cc true else jmpRelDesc true) = true := by
  subst hp; cases isJcc
  · refine ⟨rfl, validPacket_legacy_std ⟨_, _, _, rfl⟩
        (fun _ _ h0 => by
          rcases List.cons.inj h0 with ⟨rfl, rfl⟩; exact ⟨by decide, fun h => nomatch h⟩)
        (fun h => nomatch h) (fun _ _ _ h => nomatch h) (fun _ _ h => nomatch h)
        (by change 1 ≤ 2 ∧ 2 ≤ 15; decide) (fun _ h _ => nomatch h),
      packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (Or.inr ⟨rfl, (fun h => nomatch h), (fun h => nomatch h)⟩) rfl rfl rfl rfl⟩
  · refine ⟨rfl, validPacket_legacy_std ⟨_, _, _, rfl⟩
        (fun _ _ h0 => by
          rcases List.cons.inj h0 with ⟨rfl, rfl⟩
          exact ⟨by cases cc <;> decide, by cases cc <;> exact fun h => by revert h; decide⟩)
        (fun h => nomatch h) (fun _ _ _ h => nomatch h) (fun _ _ h => nomatch h)
        (by change 1 ≤ 2 ∧ 2 ≤ 15; decide) (fun _ h _ => nomatch h),
      packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl (by cases cc <;> rfl) rfl rfl
        (Or.inr ⟨rfl, (fun h => nomatch h), (fun h => nomatch h)⟩) rfl rfl rfl rfl⟩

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
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    refine except_bind_ok_cps h fun d32 hc hk => ?_
    have hp := (Except.ok.inj hk).symm
    have hv := valid_branch_near_eq hp
    exact relbr_pkt_sound (d := if isJcc then jccDesc cc false else jmpRelDesc false) tail
      hv.1 (by cases isJcc <;> decide)
      (by
        cases isJcc
        · exact hasFormSpec_jmpRel false
        · exact hasFormSpec_jcc cc false)
      hv.2.1 hv.2.2 (by rw [hp]; cases isJcc <;> rfl) (by cases isJcc <;> rfl)
      (by cases isJcc <;> rfl) (by cases isJcc <;> rfl)
      (by
        cases isJcc
        · rfl
        · exact jcc_noAdx cc)
      (by cases isJcc <;> rfl)
      (fun _ hi => relbr_u32_imm (by rw [hp]; cases isJcc <;> rfl) hc hi)
  · simp only [↓reduceIte] at h
    refine except_bind_ok_cps h fun d8 hc hk => ?_
    have hp := (Except.ok.inj hk).symm
    have hv := valid_branch_short_eq hp
    exact relbr_pkt_sound (d := if isJcc then jccDesc cc true else jmpRelDesc true) tail
      hv.1 (by cases isJcc <;> decide)
      (by
        cases isJcc
        · exact hasFormSpec_jmpRel true
        · exact hasFormSpec_jcc cc true)
      hv.2.1 hv.2.2 (by rw [hp]; cases isJcc <;> rfl) (by cases isJcc <;> rfl)
      (by cases isJcc <;> rfl) (by cases isJcc <;> rfl)
      (by
        cases isJcc
        · rfl
        · exact jcc_noAdx cc)
      (by cases isJcc <;> rfl)
      (fun _ hi => relbr_u8_imm (by rw [hp]; cases isJcc <;> rfl) hc hi)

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
        (BitVec.ofNat 32 disp).signExtend 64 = BitVec.ofInt 64 delta :=
  relbr_pkt_sound (d := callRelDesc) tail rfl (by decide) hasFormSpec_callRel
    (validPacket_legacy_std ⟨_, _, _, rfl⟩
      (fun _ _ h0 => by
        rcases List.cons.inj h0 with ⟨rfl, rfl⟩; exact ⟨by decide, fun h => nomatch h⟩)
      (fun h => nomatch h) (fun _ _ _ h => nomatch h) (fun _ _ h => nomatch h)
      (by change 1 ≤ 5 ∧ 5 ≤ 15; decide))
    (packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (Or.inr ⟨rfl, (fun h => nomatch h), (fun h => nomatch h)⟩) rfl rfl rfl rfl)
    rfl rfl rfl rfl rfl rfl fun _ hi => by
      obtain ⟨hbv, _, _, hse⟩ := checkSignedBits_spec (by decide) (by decide) hc
      dsimp only [ImmEnvAt] at hi
      exact ⟨hi.2, by rw [hi.1, hbv, BitVec.ofNat_toNat, BitVec.setWidth_eq, ← hbv]; exact hse⟩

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
    | W8 | W16 | W32 =>
      cases op with
      | nop => unfold encodeNonBranchPacket at h ⊢; exact ⟨p, h⟩
      | _ => unfold encodeNonBranchPacket at h; cases h
    | W64 =>
      cases op with
      | nop => unfold encodeNonBranchPacket at h ⊢; exact ⟨p, h⟩
      | jcc _ _ | movs _ | stos _ | rcl _ _ | rcr _ _ | cld | std | cbw | cwd
      | movbe _ _ | bsf _ _ | bsr _ _ | bt _ _ | bts _ _ | btr _ _ | btc _ _ | xchg _ _
      | andn _ _ _ | bextr _ _ _ | blsi _ _ | blsmsk _ _ | blsr _ _ | bzhi _ _ _
      | pdep _ _ _ | pext _ _ _ | jrcxz _ | loop _ _ =>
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
      | bswap _ | ret =>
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
        xedFixedRmMatches s o1 x.env pc (encodePacket p).length labels :=
  except_guard_ok_cps h fun hbad h => except_bind_ok_cps h fun _ hrd h =>
    have hw32_64 : w = .W32 ∨ w = .W64 := by
      cases w with
      | W8 | W16 => cases hbad
      | W32 => exact Or.inl rfl
      | W64 => exact Or.inr rfl
    ⟨hw32_64, encodeAdxOp_sound (isO := isO) tail hw32_64 hrd h hrip⟩

private theorem repack_head {bs : List UInt8} {sz rep : Nat} {ic : String}
    {Q : XedDecodedInst → Prop}
    (h : ∃ x, XedDecodes (ByteArray.mk bs.toArray) x ∧
      x.len = sz ∧ x.iclass = ic ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = rep ∧ Q x) :
    ∃ x, XedDecodes (ByteArray.mk bs.toArray) x ∧
      x.len = sz ∧
      (x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
       x.env.get "LOCK" = 0 ∧ x.env.get "REP" = rep) ∧
      x.iclass = ic ∧ Q x := by
  obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hQ⟩ := h
  exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hic, hQ⟩

private theorem repack_head_pre {bs : List UInt8} {sz rep : Nat} {ic : String} {P : Prop}
    {Q : XedDecodedInst → Prop}
    (h : P ∧ ∃ x, XedDecodes (ByteArray.mk bs.toArray) x ∧
      x.len = sz ∧ x.iclass = ic ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = rep ∧ Q x) :
    ∃ x, XedDecodes (ByteArray.mk bs.toArray) x ∧
      x.len = sz ∧
      (x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
       x.env.get "LOCK" = 0 ∧ x.env.get "REP" = rep) ∧
      P ∧ x.iclass = ic ∧ Q x := by
  obtain ⟨hp, x, hxd, hl, hic, hasz, hseg, hlock, hrep, hQ⟩ := h
  exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hp, hic, hQ⟩

private theorem repack_head_with {bs : List UInt8} {sz rep : Nat} {ic : String} {P : Prop}
    {Q : XedDecodedInst → Prop} (hp : P)
    (h : ∃ x, XedDecodes (ByteArray.mk bs.toArray) x ∧
      x.len = sz ∧ x.iclass = ic ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = rep ∧ Q x) :
    ∃ x, XedDecodes (ByteArray.mk bs.toArray) x ∧
      x.len = sz ∧
      (x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
       x.env.get "LOCK" = 0 ∧ x.env.get "REP" = rep) ∧
      P ∧ x.iclass = ic ∧ Q x :=
  repack_head_pre ⟨hp, h⟩

private theorem guard_not_w8_reg_cps {w : Width} {d : Reg w} {msg : String}
    {f : Reg64 → Except String EncPacket} {p : EncPacket}
    (h : (if (w == .W8) = true then Except.error msg else resolveReg64 d >>= f) = .ok p)
    {P : Prop} (k : w ≠ .W8 → ∀ rd, resolveReg64 d = .ok rd → f rd = .ok p → P) : P := by
  cases w with
  | W8 => cases h
  | W16 | W32 | W64 => exact except_bind_ok_cps h (k (by decide))

private theorem guard_w64_cps {w : Width} {msg : String} {rest : Except String EncPacket}
    {p : EncPacket} (h : (if (w != .W64) = true then Except.error msg else rest) = .ok p)
    {P : Prop} (k : w = .W64 → rest = .ok p → P) : P := by
  cases w with
  | W8 | W16 | W32 => cases h
  | W64 => exact k rfl h

private theorem guard_w8_cps {w : Width} {msg : String} {rest : Except String EncPacket}
    {p : EncPacket} (h : (if (w != .W8) = true then Except.error msg else rest) = .ok p)
    {P : Prop} (k : w = .W8 → rest = .ok p → P) : P := by
  cases w with
  | W16 | W32 | W64 => cases h
  | W8 => exact k rfl h

private theorem encodeNonBranchPacket_nop_sound
    {resRip : Nat → ConstExpr → Except String (BitVec 32)} {aw w : Width} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (h : encodeNonBranchPacket resRip (.regular aw w .nop) = .ok p) :
    XedKrakenDecodeRel (encodePacket p ++ tail) (encodePacket p).length
      (.regular aw w .nop) pc labels := by
  cases aw <;> cases w <;> first
    | exact encodeNop_sound (len := 1) tail rfl h
    | exact encodeNop_sound (len := 2) tail rfl h
    | exact encodeNop_sound (len := 3) tail rfl h
    | exact encodeNop_sound (len := 4) tail rfl h
    | exact encodeNop_sound (len := 5) tail rfl h
    | exact encodeNop_sound (len := 6) tail rfl h
    | exact encodeNop_sound (len := 7) tail rfl h
    | exact encodeNop_sound (len := 8) tail rfl h
    | exact encodeNop_sound (len := 9) tail rfl h
    | cases h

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
    | W8 | W16 | W32 =>
      cases op with
      | nop => exact encodeNonBranchPacket_nop_sound tail h
      | _ => unfold encodeNonBranchPacket at h; cases h
    | W64 =>
      cases op with
      | nop => exact encodeNonBranchPacket_nop_sound tail h
      | add d s | or d s | adc d s | sbb d s | and d s | sub d s | xor d s | cmp d s =>
        exact repack_head (encodeAluOp_sound tail h hrip)
      | not d | neg d | mul d | imul1 d | div d | idiv d | inc d | dec d =>
        delta encodeNonBranchPacket at h; refine repack_head ?_
        exact encodeRmGrp_sound tail (by dsimp only; decide)
          (fun m => hasFormSpec_rmGrp (w == .W8) m
            (by dsimp only; repeat first | exact List.Mem.head _ | apply List.Mem.tail))
          (by decide) (by decide) h hrip
      | rol d c | ror d c | shl d c | shr d c | sar d c =>
        delta encodeNonBranchPacket at h; refine repack_head ?_
        exact encodeShiftOp_sound tail (by dsimp only; decide)
          (fun w8 m ic io => hasFormSpec_shift w8 m ic io
            (by dsimp only; repeat first | exact List.Mem.head _ | apply List.Mem.tail)) h hrip
      | shld d s c | shrd d s c =>
        delta encodeNonBranchPacket at h; refine repack_head_pre ?_
        exact encodeDoubleShiftOp_sound tail (by dsimp only; decide)
          (fun m ic => hasFormSpec_doubleShift m ic
            (by dsimp only; repeat first | exact List.Mem.head _ | apply List.Mem.tail))
          (by decide) (by decide) h hrip
      | shlx d s1 s2 | sarx d s1 s2 | shrx d s1 s2 =>
        delta encodeNonBranchPacket at h; refine repack_head_pre ?_
        exact encodeBmi2ShiftOp_sound tail (by dsimp only; decide)
          (fun m => hasFormSpec_bmi2 (w == .W64) m (by dsimp only; decide)) h hrip
      | popcnt d s | tzcnt d s | lzcnt d s =>
        delta encodeNonBranchPacket at h
        refine guard_not_w8_reg_cps h fun hw8 _ hrd h => repack_head_with hw8 ?_
        exact encodeBitcntOp_sound tail (by dsimp only; decide)
          (fun m => hasFormSpec_bitcnt m
            (by dsimp only; repeat first | exact List.Mem.head _ | apply List.Mem.tail))
          (by decide) hw8 hrd h hrip
      | adcx d s =>
        exact repack_head_pre (encodeAdxKind_sound (isO := false) tail h hrip)
      | adox d s =>
        exact repack_head_pre (encodeAdxKind_sound (isO := true) tail h hrip)
      | mov d s =>
        exact repack_head (encodeMovOp_sound tail h hrip)
      | movsx d s =>
        cases d with
        | mem _ => delta encodeNonBranchPacket encodeMovsxOp at h; cases h
        | reg _ =>
          delta encodeNonBranchPacket at h
          exact repack_head_pre (encodeMovsxOp_sound tail h hrip)
      | movzx d s =>
        cases d with
        | mem _ => delta encodeNonBranchPacket encodeMovzxOp at h; cases h
        | reg _ =>
          delta encodeNonBranchPacket at h
          exact repack_head_pre (encodeMovzxOp_sound tail h hrip)
      | setcc cc d =>
        delta encodeNonBranchPacket at h
        exact guard_w8_cps h fun hw8 h => by
          subst hw8; exact repack_head_with rfl (encodeSetccPacket_sound tail h hrip)
      | cmovcc cc d s =>
        delta encodeNonBranchPacket at h
        exact guard_not_w8_reg_cps h fun hw8 _ hrd h =>
          repack_head_with hw8 (encodeCmovccPacket_sound tail hw8 hrd h hrip)
      | lea d a =>
        delta encodeNonBranchPacket at h
        exact guard_not_w8_reg_cps h fun hw8 _ hrd h =>
          repack_head_with hw8 (encodeLeaPacket_sound tail hw8 hrd h hrip)
      | test a b =>
        exact repack_head (encodeTestOp_sound tail h hrip)
      | imul b1 d s =>
        cases b1 with
        | some _ => delta encodeNonBranchPacket at h; cases h
        | none =>
          cases d with
          | mem _ => delta encodeNonBranchPacket at h; cases h
          | reg _ =>
            delta encodeNonBranchPacket at h
            cases s <;> exact repack_head_pre (encodeImul2Op_sound tail h hrip)
      | bswap d =>
        delta encodeNonBranchPacket at h
        exact repack_head_pre (encodeBswapOp_sound tail h)
      | rorx d s c =>
        delta encodeNonBranchPacket at h
        exact repack_head_pre (encodeRorxOp_sound tail h hrip)
      | mulx hi lo s =>
        delta encodeNonBranchPacket at h
        exact repack_head_pre (encodeMulxOp_sound tail h hrip)
      | jmp tgt =>
        cases tgt with
        | rel _ => delta encodeNonBranchPacket at h; cases h
        | reg r =>
          delta encodeNonBranchPacket at h
          exact guard_w64_cps h fun hw64 h => by
            subst hw64; exact repack_head_with rfl (encodeCtrlRegInd_sound false h tail)
        | mem a =>
          delta encodeNonBranchPacket at h
          exact guard_w64_cps h fun hw64 h => by
            subst hw64; exact repack_head_with rfl (encodeCtrlMemInd_sound false tail h hrip)
      | call tgt =>
        cases tgt with
        | rel _ => delta encodeNonBranchPacket at h; cases h
        | reg r =>
          delta encodeNonBranchPacket at h
          exact guard_w64_cps h fun hw64 h => by
            subst hw64; exact repack_head_with rfl (encodeCtrlRegInd_sound true h tail)
        | mem a =>
          delta encodeNonBranchPacket at h
          exact guard_w64_cps h fun hw64 h => by
            subst hw64; exact repack_head_with rfl (encodeCtrlMemInd_sound true tail h hrip)
      | push opd =>
        cases opd with
        | imm _ => delta encodeNonBranchPacket at h; cases h
        | regOrMem rm =>
          cases rm with
          | mem _ => delta encodeNonBranchPacket at h; cases h
          | reg r =>
            delta encodeNonBranchPacket at h
            exact guard_w64_cps h fun hw64 h => by
              subst hw64; exact repack_head_with rfl (encodePushPop_sound false h tail)
      | pop dst =>
        cases dst with
        | mem _ => delta encodeNonBranchPacket at h; cases h
        | reg r =>
          delta encodeNonBranchPacket at h
          exact guard_w64_cps h fun hw64 h => by
            subst hw64; exact repack_head_with rfl (encodePushPop_sound true h tail)
      | ret =>
        delta encodeNonBranchPacket at h
        exact guard_w64_cps h fun hw64 h => by
          subst hw64; cases Except.ok.inj h
          exact repack_head_with rfl (encodeRet_sound tail)
      | prefetch hint a =>
        delta encodeNonBranchPacket at h
        exact guard_w64_cps h fun hw64 h => by
          subst hw64
          cases hint with
          | t0 => exact repack_head_with rfl (encodePrefetch_sound .t0 tail h hrip)
          | t1 => exact repack_head_with rfl (encodePrefetch_sound .t1 tail h hrip)
          | t2 | nta => cases h
      | jcc _ _ | movs _ | stos _ | rcl _ _ | rcr _ _ | cld | std | cbw | cwd
      | movbe _ _ | bsf _ _ | bsr _ _ | bt _ _ | bts _ _ | btr _ _ | btc _ _ | xchg _ _
      | andn _ _ _ | bextr _ _ _ | blsi _ _ | blsmsk _ _ | blsr _ _ | bzhi _ _ _
      | pdep _ _ _ | pext _ _ _ | jrcxz _ | loop _ _ =>
        delta encodeNonBranchPacket at h; cases h

public theorem encodeNonBranchPacket_sound
    {resRip : Nat → ConstExpr → Except String (BitVec 32)} {ins : Instr} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (h : encodeNonBranchPacket resRip ins = .ok p)
    (hrip : RipResInv resRip pc (encodePacket p).length labels) :
    XedKrakenDecodeRel (encodePacket p ++ tail) (encodePacket p).length ins pc labels :=
  encodeNonBranchPacket_sound_priv tail h hrip

private theorem isRelBranchInstr_ok_cps {ins : Instr} {isJcc : Bool} {cc : CondCode}
    {tgt : Sum String Int} (hbr : isRelBranchInstr ins = some (isJcc, cc, .ok tgt)) {P : Prop}
    (k1 : ∀ sym, isJcc = true → tgt = .inl sym → ins = .regular .W64 .W64 (.jcc cc sym) → P)
    (k2 : ∀ c0 sym, isJcc = false → cc = .o → tgt = .inl sym → extractRelLabel? c0 = some sym →
      ins = .regular .W64 .W64 (.jmp (.rel c0)) → P)
    (k3 : ∀ c0 v, isJcc = false → cc = .o → tgt = .inr v → extractRelLabel? c0 = none →
      evalConstInt c0 = .ok v → ins = .regular .W64 .W64 (.jmp (.rel c0)) → P) : P := by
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
            rcases Prod.mk.inj (Option.some.inj hbr) with ⟨h1, h23⟩
            rcases Prod.mk.inj h23 with ⟨h2, h3⟩
            exact k1 l0 h1.symm (Except.ok.inj h3).symm (h2 ▸ rfl)
          · rw [hem, ite_eq_left rfl] at hbr
            cases (Prod.mk.inj (Prod.mk.inj (Option.some.inj hbr)).2).2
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
                rcases Prod.mk.inj (Option.some.inj hbr) with ⟨h1, h23⟩
                rcases Prod.mk.inj h23 with ⟨h2, h3⟩
                exact k2 c0 l0 h1.symm h2.symm (Except.ok.inj h3).symm hel rfl
              · rw [hem, ite_eq_left rfl] at hbr
                cases (Prod.mk.inj (Prod.mk.inj (Option.some.inj hbr)).2).2
            | none =>
              rw [hel] at hbr; dsimp only [Except.map] at hbr
              rcases Prod.mk.inj (Option.some.inj hbr) with ⟨h1, h23⟩
              rcases Prod.mk.inj h23 with ⟨h2, h3⟩
              cases hev : evalConstInt c0 with
              | error _ => rw [hev] at h3; cases h3
              | ok v =>
                rw [hev] at h3
                exact k3 c0 v h1.symm h2.symm (Except.ok.inj h3).symm hel hev rfl
        | _ => cases hbr

private theorem isRelCallInstr_ok_cps {ins : Instr} {tgt : Sum String Int}
    (hrc : isRelCallInstr ins = some (.ok tgt)) {P : Prop}
    (k1 : ∀ c0 sym, tgt = .inl sym → extractRelLabel? c0 = some sym →
      ins = .regular .W64 .W64 (.call (.rel c0)) → P)
    (k2 : ∀ c0 v, tgt = .inr v → extractRelLabel? c0 = none → evalConstInt c0 = .ok v →
      ins = .regular .W64 .W64 (.call (.rel c0)) → P) : P := by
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
                exact k1 c0 l0 (Except.ok.inj (Option.some.inj hrc)).symm hel rfl
              · rw [hem, ite_eq_left rfl] at hrc
                cases Option.some.inj hrc
            | none =>
              rw [hel] at hrc; dsimp only [Except.map] at hrc
              have h3 := Option.some.inj hrc
              cases hev : evalConstInt c0 with
              | error _ => rw [hev] at h3; cases h3
              | ok v => rw [hev] at h3; exact k2 c0 v (Except.ok.inj h3).symm hel hev rfl
        | _ => cases hrc

private theorem relbr_branch_finish {bs : List UInt8} {sz lenExpected dw : Nat} {ic : String}
    {delta : Int} {c0 : ConstExpr} {pc : Int64} {labels : Kraken.Label → Int64}
    (hdwOr : dw = 8 ∨ dw = 32)
    (hs : sz = lenExpected ∧ ∃ x, XedDecodes (ByteArray.mk bs.toArray) x ∧
      x.len = sz ∧ x.iclass = ic ∧ x.env.get "DISP_WIDTH" = dw ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = 0 ∧
      x.env.get "OSZ" = 0 ∧ x.env.get "PREFIX66" = 0 ∧ x.env.get "EOSZ" = 3 ∧
      ∃ o0 disp, x.ops.filter (fun o => o.vis != "SUPP") = [o0] ∧
        o0.lhs = "RELBR" ∧ o0.imm? = some disp ∧
        (BitVec.ofNat dw disp).signExtend 64 = BitVec.ofInt 64 delta)
    (htgt : ∀ disp, (BitVec.ofNat dw disp).signExtend 64 = BitVec.ofInt 64 delta →
      match extractRelLabel? c0 with
      | some sym =>
        pc + Int64.ofNat sz + Int64.ofBitVec ((BitVec.ofNat dw disp).signExtend 64) = labels sym
      | none =>
        ∃ v, evalConstInt c0 = .ok v ∧
          (BitVec.ofNat dw disp).signExtend 64 = BitVec.ofInt 64 v) :
    ∃ x, XedDecodes (ByteArray.mk bs.toArray) x ∧ x.len = sz ∧
      (x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
       x.env.get "LOCK" = 0 ∧ x.env.get "REP" = 0) ∧
      Width.W64 = .W64 ∧ x.iclass = ic ∧
      x.env.get "OSZ" = 0 ∧ x.env.get "PREFIX66" = 0 ∧ x.env.get "EOSZ" = 3 ∧
      ∃ o0, x.ops.filter (fun o => o.vis != "SUPP") = [o0] ∧
        xedRelMatches c0 o0 (x.env.get "DISP_WIDTH") pc sz labels := by
  obtain ⟨_, x, hxd, hlen, hic, hdw, hasz, hseg, hlock, hrep, hosz, hp66, he3,
      o0, disp, hopsEq, hlhs, ho0i, hext⟩ := hs
  exact ⟨x, hxd, hlen, ⟨hasz, hseg, hlock, hrep⟩, rfl, hic, hosz, hp66, he3, o0, hopsEq,
    hdw ▸ ⟨hlhs, hdwOr, disp, ho0i, htgt disp hext⟩⟩

private theorem relbr_call_finish {bs : List UInt8} {sz : Nat}
    {delta : Int} {c0 : ConstExpr} {pc : Int64} {labels : Kraken.Label → Int64}
    (hs : sz = 5 ∧ ∃ x, XedDecodes (ByteArray.mk bs.toArray) x ∧
      x.len = sz ∧ x.iclass = "CALL_NEAR" ∧ x.env.get "DISP_WIDTH" = 32 ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = 0 ∧
      x.env.get "OSZ" = 0 ∧ x.env.get "PREFIX66" = 0 ∧ x.env.get "EOSZ" = 3 ∧
      ∃ o0 disp, x.ops.filter (fun o => o.vis != "SUPP") = [o0] ∧
        o0.lhs = "RELBR" ∧ o0.imm? = some disp ∧
        (BitVec.ofNat 32 disp).signExtend 64 = BitVec.ofInt 64 delta)
    (htgt : sz = 5 → ∀ disp, (BitVec.ofNat 32 disp).signExtend 64 = BitVec.ofInt 64 delta →
      match extractRelLabel? c0 with
      | some sym =>
        pc + Int64.ofNat sz + Int64.ofBitVec ((BitVec.ofNat 32 disp).signExtend 64) = labels sym
      | none =>
        ∃ v, evalConstInt c0 = .ok v ∧
          (BitVec.ofNat 32 disp).signExtend 64 = BitVec.ofInt 64 v) :
    ∃ x, XedDecodes (ByteArray.mk bs.toArray) x ∧ x.len = sz ∧
      (x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
       x.env.get "LOCK" = 0 ∧ x.env.get "REP" = 0) ∧
      Width.W64 = .W64 ∧ x.iclass = "CALL_NEAR" ∧ x.env.get "DISP_WIDTH" = 32 ∧
      x.env.get "OSZ" = 0 ∧ x.env.get "PREFIX66" = 0 ∧ x.env.get "EOSZ" = 3 ∧
      ∃ o0, x.ops.filter (fun o => o.vis != "SUPP") = [o0] ∧
        xedRelMatches c0 o0 (x.env.get "DISP_WIDTH") pc sz labels := by
  obtain ⟨hsz, x, hxd, hlen, hic, hdw, hasz, hseg, hlock, hrep, hosz, hp66, he3,
      o0, disp, hopsEq, hlhs, ho0i, hext⟩ := hs
  exact ⟨x, hxd, hlen, ⟨hasz, hseg, hlock, hrep⟩, rfl, hic, hdw, hosz, hp66, he3, o0, hopsEq,
    hdw ▸ ⟨hlhs, Or.inr rfl, disp, ho0i, htgt hsz disp hext⟩⟩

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
  have hs := resolveBranchPacket_sound_priv isJcc isShort cc delta hp tail
  have hdwOr : (if isShort then 8 else 32) = 8 ∨ (if isShort then 8 else 32) = 32 := by
    cases isShort <;> decide
  refine isRelBranchInstr_ok_cps hbr ?_ ?_ ?_
  · rintro sym rfl rfl rfl
    rcases hdelta with ⟨tpc, hlkp, rfl⟩
    exact relbr_branch_finish hdwOr hs fun _ hext => by
      dsimp only [extractRelLabel?]
      rw [int64_pc_add_delta baseAddr curPc (encodePacket pkt).length tpc _ hext, hlbl sym tpc hlkp]
  · rintro c0 sym rfl rfl rfl hel rfl
    rcases hdelta with ⟨tpc, hlkp, rfl⟩
    exact relbr_branch_finish hdwOr hs fun _ hext => by
      rw [hel]; dsimp only
      rw [int64_pc_add_delta baseAddr curPc (encodePacket pkt).length tpc _ hext, hlbl sym tpc hlkp]
  · rintro c0 v rfl rfl rfl hel hev rfl
    dsimp only at hdelta; subst hdelta
    exact relbr_branch_finish hdwOr hs fun _ hext => by rw [hel]; exact ⟨delta, hev, hext⟩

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
  have hs := encodeCallRel32_sound_priv delta hc32 tail
  refine isRelCallInstr_ok_cps hrc ?_ ?_
  · rintro c0 sym rfl hel rfl
    rcases hdelta with ⟨tpc, hlkp, rfl⟩
    exact relbr_call_finish hs fun hsz _ hext => by
      rw [hel]; dsimp only; rw [← hsz] at hext
      rw [int64_pc_add_delta baseAddr curPc (encodePacket pkt).length tpc _ hext, hlbl sym tpc hlkp]
  · rintro c0 v rfl hel hev rfl
    dsimp only at hdelta; subst hdelta
    exact relbr_call_finish hs fun _ _ hext => by rw [hel]; exact ⟨delta, hev, hext⟩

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
    cases res with
    | error _ => cases h
    | ok tgt =>
      dsimp only [bind, Except.bind] at h ⊢
      let isShort := rc.isShortBranch brIdx
      let len := if isShort then 2 else if isJcc then 6 else 5
      cases tgt with
      | inl sym =>
        dsimp only at h
        cases hlkp : lookup sym with
        | none => rw [hlkp] at h; cases h
        | some tpc =>
          rw [hlkp] at h
          refine except_bind_ok_cps h fun pkt hp h => ?_
          rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩
          have hsz : (encodePacket pkt).length = len :=
            (resolveBranchPacket_sound_priv _ _ _ _ hp []).1
          refine ⟨⟨by simp only [hsz, len, isShort],
              by rw [hsz]; dsimp only [len]; cases isShort <;> cases isJcc <;> decide⟩,
            fun tail => encodeDirectiveAt_branch_decode baseAddr hlbl hbr hp
              ⟨tpc, hlkp, by rw [hsz]⟩ tail⟩
      | inr delta =>
        dsimp only at h
        refine except_bind_ok_cps h fun pkt hp h => ?_
        rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩
        have hsz : (encodePacket pkt).length = len :=
          (resolveBranchPacket_sound_priv _ _ _ _ hp []).1
        refine ⟨⟨by simp only [hsz, len, isShort],
            by rw [hsz]; dsimp only [len]; cases isShort <;> cases isJcc <;> decide⟩,
          fun tail => encodeDirectiveAt_branch_decode baseAddr hlbl hbr hp rfl tail⟩
  | none =>
    rw [hbr] at h
    cases hrc : isRelCallInstr ins with
    | some res =>
      rw [hrc] at h
      cases res with
      | error _ => cases h
      | ok tgt =>
        dsimp only [bind, Except.bind] at h ⊢
        cases tgt with
        | inl sym =>
          dsimp only at h
          cases hlkp : lookup sym with
          | none => rw [hlkp] at h; cases h
          | some tpc =>
            rw [hlkp] at h
            refine except_bind_ok_cps h fun d32 hc32 h => ?_
            rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩
            exact ⟨⟨rfl, by change 1 ≤ 5 ∧ 5 ≤ 15; decide⟩,
              fun tail => encodeDirectiveAt_call_decode baseAddr hlbl hrc hc32
                ⟨tpc, hlkp, rfl⟩ tail⟩
        | inr delta =>
          dsimp only at h
          refine except_bind_ok_cps h fun d32 hc32 h => ?_
          rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩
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
      refine except_bind_ok_cps (x := encodeNonBranchPacket rr ins) h fun pkt hpk h => ?_
      rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩
      have hdec : ∀ tail : List UInt8,
          XedKrakenDecodeRel (encodePacket pkt ++ tail) (encodePacket pkt).length ins
            (baseAddr + Int64.ofNat curPc) labels := fun tail =>
        encodeNonBranchPacket_sound_priv tail hpk fun c d32 hr => by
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
            rw [hel] at hr; dsimp only at hr ⊢
            exact except_bind_ok_cps hr fun v hev hr =>
              ⟨v, hev, (checkSignedBits_spec (by decide) (by decide) hr).2.2.2⟩
      have hb : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 := by
        obtain ⟨x, hxd, hxm⟩ := hdec []
        have hlen : x.len = (encodePacket pkt).length := hxm.1
        cases hxd with
        | mk _ _ _ _ h1 h15 _ => dsimp only at hlen; rw [← hlen]; exact ⟨h1, h15⟩
      obtain ⟨pkt0, hp0⟩ := encodeNonBranchPacket_ok_zero_of_ok hpk
      have hlenEq := encodeNonBranchPacket_len_eq_priv _ _ _ _ _ hpk hp0
      exact ⟨⟨by dsimp only [bind, Except.bind]; rw [hp0]; dsimp only; rw [hlenEq], hb⟩, hdec⟩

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
