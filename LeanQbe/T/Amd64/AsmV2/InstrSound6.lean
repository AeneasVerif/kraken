module

public import LeanQbe.T.Amd64.AsmV2.InstrSound2
public import LeanQbe.T.Amd64.AsmV2.InstrSound3
public import LeanQbe.T.Amd64.AsmV2.InstrSound4
public import LeanQbe.T.Amd64.AsmV2.InstrSound5

/-!
# Instruction Encoding Length Invariance & Directive Soundness (`InstrSound6`, `<= std3`)

Zero `bv_decide`, zero `native_decide`, zero `sorry`. Proves:
1. `encodeNonBranchPacket_len_eq`: packet length invariance wrt RIP oracle.
2. `encodeNonBranchPacket_sound`: unified non-branch `XedKrakenDecodeRel` soundness.
3. `resolveBranchPacket_sound` and `encodeCallRel32_sound`.
4. `encodeDirectiveAt_instr_sound`: instruction-level directive soundness.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.AsmV2

open Kraken LeanQbe.T.Asm

/-! ## 1. Length Invariance (`encodeNonBranchPacket_len_eq`) -/

private theorem resolveRm_len_of_shape {w : Width}
    {rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)} {rm : RegOrMem w} {r1 r2 : Rm}
    (h1 : resolveRm rr1 0 rm = .ok r1) (h2 : resolveRm rr2 0 rm = .ok r2) :
    rmRexXB r1 = rmRexXB r2 ∧ rmNeed8 w r1 = rmNeed8 w r2 ∧
    (∀ g, (encodeRm g r1).length = (encodeRm g r2).length) := by
  have hs := resolveRm_shape_eq h1 h2
  exact ⟨hs.1, hs.2.1, hs.2.2.2.1⟩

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

theorem encodeNonBranchPacket_len_eq
    (rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)) (ins : Instr) (p1 p2 : EncPacket)
    (h1 : encodeNonBranchPacket rr1 ins = .ok p1)
    (h2 : encodeNonBranchPacket rr2 ins = .ok p2) :
    (encodePacket p1).length = (encodePacket p2).length := by
  cases ins with
  | avx _ _ _ => simp [encodeNonBranchPacket] at h1
  | regular aw w op =>
    cases aw with
    | W8 | W16 | W32 => simp [encodeNonBranchPacket] at h1
    | W64 =>
      cases op with
      | add d s | or d s | adc d s | sbb d s | and d s | sub d s | xor d s | cmp d s =>
        unfold encodeNonBranchPacket encodeAluOp at h1 h2
        exact withRipEst_ok_len_invariant (alu_body_len_eq _ w d s) h1 h2
      | not rm | neg rm | mul rm | imul1 rm | div rm | idiv rm | inc rm | dec rm =>
        unfold encodeNonBranchPacket encodeRmGrp at h1 h2
        exact withRipEst_ok_len_invariant (rmGrp_body_len_eq _ _ _ _ w rm) h1 h2
      | rol d c | ror d c | shl d c | shr d c | sar d c =>
        unfold encodeNonBranchPacket encodeShiftOp at h1 h2
        exact withRipEst_ok_len_invariant (shift_body_len_eq _ _ w d c) h1 h2
      | shld d s c | shrd d s c =>
        unfold encodeNonBranchPacket encodeDoubleShiftOp at h1 h2
        dsimp only [bind, Except.bind] at h1 h2
        cases hc : (w == .W8) <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 h2
        · cases hrs : resolveReg64 s <;> rw [hrs] at h1 h2
          · cases h1
          · exact withRipEst_ok_len_invariant (doubleShift_body_len_eq _ _ _ w d _ c) h1 h2
        · cases h1
      | shlx d s1 s2 | sarx d s1 s2 | shrx d s1 s2 =>
        unfold encodeNonBranchPacket encodeBmi2ShiftOp at h1 h2
        dsimp only [bind, Except.bind] at h1 h2
        cases hc : (w != .W32 && w != .W64) <;>
          simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 h2
        · cases hrd : resolveReg64 d <;> rw [hrd] at h1 h2
          · cases h1
          · dsimp only at h1 h2
            cases hr2 : resolveReg64 s2 <;> rw [hr2] at h1 h2
            · cases h1
            · exact withRipEst_ok_len_invariant (bmi2_body_len_eq _ _ w _ _ s1) h1 h2
        · cases h1
      | popcnt d s | tzcnt d s | lzcnt d s =>
        unfold encodeNonBranchPacket at h1 h2
        dsimp only [bind, Except.bind] at h1 h2
        cases hc : (w == .W8) <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 h2
        · cases hrd : resolveReg64 d <;> rw [hrd] at h1 h2
          · cases h1
          · exact withRipEst_ok_len_invariant (twoByte0f_body_len_eq _ true _ w _ s) h1 h2
        · cases h1
      | adcx d s =>
        unfold encodeNonBranchPacket at h1 h2
        dsimp only [bind, Except.bind] at h1 h2
        cases hc : (w != .W32 && w != .W64) <;>
          simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 h2
        · cases hrd : resolveReg64 d <;> (rw [hrd] at h1 h2; try dsimp only at h1 h2)
          · cases h1
          · exact withRipEst_ok_len_invariant (adx_body_len_eq false w _ s) h1 h2
        · cases h1
      | adox d s =>
        unfold encodeNonBranchPacket at h1 h2
        dsimp only [bind, Except.bind] at h1 h2
        cases hc : (w != .W32 && w != .W64) <;>
          simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 h2
        · cases hrd : resolveReg64 d <;> (rw [hrd] at h1 h2; try dsimp only at h1 h2)
          · cases h1
          · exact withRipEst_ok_len_invariant (adx_body_len_eq true w _ s) h1 h2
        · cases h1
      | mov d s =>
        unfold encodeNonBranchPacket encodeMovOp at h1 h2
        exact withRipEst_ok_len_invariant (mov_body_len_eq w d s) h1 h2
      | movsx d s =>
        unfold encodeNonBranchPacket encodeMovsxOp at h1 h2
        dsimp only [bind, Except.bind] at h1 h2
        cases d with
        | mem _ => cases h1
        | reg dr =>
          dsimp only at h1 h2
          cases hrd : resolveReg64 dr <;> rw [hrd] at h1 h2
          · cases h1
          · dsimp only at h1 h2
            split at h1
            · cases h1
            · rename_i hok
              simp only [Bool.not_eq_true] at hok
              simp only [hok, Bool.false_eq_true, ↓reduceIte] at h2
              exact withRipEst_ok_len_invariant (movsx_body_len_eq w _ _ s) h1 h2
      | movzx d s =>
        unfold encodeNonBranchPacket encodeMovzxOp at h1 h2
        dsimp only [bind, Except.bind] at h1 h2
        cases d with
        | mem _ => cases h1
        | reg dr =>
          dsimp only at h1 h2
          cases hrd : resolveReg64 dr <;> rw [hrd] at h1 h2
          · cases h1
          · dsimp only at h1 h2
            split at h1
            · cases h1
            · rename_i hok
              simp only [Bool.not_eq_true] at hok
              simp only [hok, Bool.false_eq_true, ↓reduceIte] at h2
              exact withRipEst_ok_len_invariant (movzx_body_len_eq w _ _ s) h1 h2
      | setcc cc d =>
        unfold encodeNonBranchPacket at h1 h2
        dsimp only [bind, Except.bind] at h1 h2
        cases hc : (w != .W8) <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 h2
        · cases w with
          | W8 => exact withRipEst_ok_len_invariant (setcc_body_len_eq cc d) h1 h2
          | W16 | W32 | W64 => contradiction
        · cases h1
      | cmovcc cc d s =>
        unfold encodeNonBranchPacket at h1 h2
        dsimp only [bind, Except.bind] at h1 h2
        cases hc : (w == .W8) <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 h2
        · cases hrd : resolveReg64 d <;> rw [hrd] at h1 h2
          · cases h1
          · exact withRipEst_ok_len_invariant (cmovcc_body_len_eq cc w _ s) h1 h2
        · cases h1
      | lea d a =>
        unfold encodeNonBranchPacket at h1 h2
        dsimp only [bind, Except.bind] at h1 h2
        cases hc : (w == .W8) <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 h2
        · cases hrd : resolveReg64 d <;> rw [hrd] at h1 h2
          · cases h1
          · exact withRipEst_ok_len_invariant (lea_body_len_eq w _ a) h1 h2
        · cases h1
      | test a b =>
        unfold encodeNonBranchPacket encodeTestOp at h1 h2
        exact withRipEst_ok_len_invariant (test_body_len_eq w a b) h1 h2
      | imul b1 d s =>
        cases b1 with
        | some _ => simp [encodeNonBranchPacket] at h1
        | none =>
          cases d with
          | mem _ => simp [encodeNonBranchPacket] at h1
          | reg dr =>
            unfold encodeNonBranchPacket encodeImul2Op at h1 h2
            dsimp only [bind, Except.bind] at h1 h2
            cases hc : (w == .W8) <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 h2
            · cases hrd : resolveReg64 dr <;> rw [hrd] at h1 h2
              · cases h1
              · exact withRipEst_ok_len_invariant (imul2_body_len_eq w _ s) h1 h2
            · cases h1
      | bswap _ | ret | nop _ =>
        unfold encodeNonBranchPacket at h1 h2; rw [h1] at h2; cases h2; rfl
      | push opd =>
        cases opd with
        | imm _ => simp [encodeNonBranchPacket] at h1
        | regOrMem rm =>
          cases rm with
          | mem _ => simp [encodeNonBranchPacket] at h1
          | reg _ => unfold encodeNonBranchPacket at h1 h2; rw [h1] at h2; cases h2; rfl
      | pop dst =>
        cases dst with
        | mem _ => simp [encodeNonBranchPacket] at h1
        | reg _ => unfold encodeNonBranchPacket at h1 h2; rw [h1] at h2; cases h2; rfl
      | rorx d s c =>
        unfold encodeNonBranchPacket at h1 h2
        dsimp only [bind, Except.bind] at h1 h2
        cases hc : (w != .W32 && w != .W64) <;>
          simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 h2
        · cases hrd : resolveReg64 d <;> rw [hrd] at h1 h2
          · cases h1
          · dsimp only at h1 h2
            cases him : resolveImm8Const "rorx" c <;> rw [him] at h1 h2
            · cases h1
            · exact withRipEst_ok_len_invariant (rorx_body_len_eq w _ s _) h1 h2
        · cases h1
      | mulx hi lo s =>
        unfold encodeNonBranchPacket at h1 h2
        dsimp only [bind, Except.bind] at h1 h2
        cases hc : (w != .W32 && w != .W64) <;>
          simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 h2
        · cases hhi : resolveReg64 hi <;> rw [hhi] at h1 h2
          · cases h1
          · dsimp only at h1 h2
            cases hlo : resolveReg64 lo <;> rw [hlo] at h1 h2
            · cases h1
            · exact withRipEst_ok_len_invariant (mulx_body_len_eq w _ _ s) h1 h2
        · cases h1
      | jmp tgt =>
        cases tgt with
        | rel _ => simp [encodeNonBranchPacket] at h1
        | reg _ => unfold encodeNonBranchPacket at h1 h2; rw [h1] at h2; cases h2; rfl
        | mem a =>
          unfold encodeNonBranchPacket at h1 h2
          dsimp only at h1 h2
          cases hc : (w != .W64) <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 h2
          · exact withRipEst_ok_len_invariant (ctrlMemInd_body_len_eq false a) h1 h2
          · cases h1
      | call tgt =>
        cases tgt with
        | rel _ => simp [encodeNonBranchPacket] at h1
        | reg _ => unfold encodeNonBranchPacket at h1 h2; rw [h1] at h2; cases h2; rfl
        | mem a =>
          unfold encodeNonBranchPacket at h1 h2
          dsimp only at h1 h2
          cases hc : (w != .W64) <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 h2
          · exact withRipEst_ok_len_invariant (ctrlMemInd_body_len_eq true a) h1 h2
          · cases h1
      | prefetch hint a =>
        unfold encodeNonBranchPacket at h1 h2
        dsimp only at h1 h2
        cases hc : (w != .W64) <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 h2
        · exact withRipEst_ok_len_invariant (prefetch_body_len_eq hint a) h1 h2
        · cases h1
      | jcc _ _ | movs _ | stos _ | rcl _ _ | rcr _ _ | cld | std | nopalign _ _ =>
        simp [encodeNonBranchPacket] at h1

/-! ## 2. Relative Branches, Calls, and `encodeDirectiveAt` Soundness -/

private theorem int64_pc_add_delta {m : Nat} (baseAddr : Int64) (curPc len tpc : Nat)
    (bv : BitVec m)
    (hbv : bv.signExtend 64 = BitVec.ofInt 64 ((tpc : Int) - ((curPc + len : Nat) : Int))) :
    (baseAddr + Int64.ofNat curPc) + Int64.ofNat len + Int64.ofBitVec (bv.signExtend 64) =
      baseAddr + Int64.ofNat tpc := by
  have hbv_eq : ((baseAddr + Int64.ofNat curPc) + Int64.ofNat len +
      Int64.ofBitVec (bv.signExtend 64)).toBitVec = (baseAddr + Int64.ofNat tpc).toBitVec := by
    have hof : ∀ n : Nat, (Int64.ofNat n).toBitVec = BitVec.ofInt 64 (n : Int) := by
      intro n
      apply BitVec.eq_of_toNat_eq
      simp [Int64.ofNat, Int64.toBitVec]
    simp only [Int64.toBitVec_add, Int64.toBitVec_ofBitVec, hof]
    rw [hbv, BitVec.add_assoc, BitVec.add_assoc]
    congr 1
    rw [← BitVec.ofInt_add, ← BitVec.ofInt_add]
    congr 1
    omega
  cases a : (baseAddr + Int64.ofNat curPc) + Int64.ofNat len + Int64.ofBitVec (bv.signExtend 64)
  cases b : baseAddr + Int64.ofNat tpc
  rw [a, b] at hbv_eq
  congr 1
  exact UInt64.eq_of_toBitVec_eq hbv_eq

theorem resolveBranchPacket_sound (isJcc isShort : Bool) (cc : CondCode) (delta : Int)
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
      x.env.get "OSZ" = 0 ∧ x.env.get "EOSZ" = 3 ∧
      ∃ o0 disp, x.ops.filter (fun o => o.vis != "SUPP") = [o0] ∧
        o0.lhs = "RELBR" ∧ o0.imm? = some disp ∧
        (BitVec.ofNat dw disp).signExtend 64 = BitVec.ofInt 64 delta := by
  unfold resolveBranchPacket at h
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
        cases isJcc <;> simp [pkt, encodePacket, encodeSpine, encodeImm, u32LE]
      have hlen : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 := by
        cases isJcc <;> simp [hlenEq]
      have hval : validPacket pkt = true :=
        validPacket_legacy_std (by cases isJcc <;> exact ⟨_, _, _, rfl⟩)
          (fun b0 br h0 => by
            cases isJcc <;> simp only [pkt, ↓reduceIte, List.cons.injEq] at h0 <;>
              rcases h0 with ⟨rfl, rfl⟩
            · exact ⟨by decide, fun hc => by cases hc⟩
            · exact ⟨by decide, fun _ => by simp⟩)
          (fun h0 => by cases isJcc <;> simp [pkt] at h0)
          (fun _ _ _ hs => by cases isJcc <;> simp [pkt] at hs)
          (fun _ _ hm => by cases isJcc <;> simp [pkt] at hm) hlen
      have hhas : hasFormSpec d = true := by
        cases isJcc
        · exact hasFormSpec_jmpRel false
        · exact hasFormSpec_jcc cc false
      have hmat : PacketMatchesDesc pkt false true d = true := by
        cases isJcc
        · apply packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl rfl rfl rfl
            (Or.inr ⟨rfl, by simp [d, jmpRelDesc], by simp [d, jmpRelDesc]⟩) rfl rfl rfl rfl
        · apply packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl (by cases cc <;> rfl) rfl rfl
            (Or.inr ⟨rfl, by simp [d, jccDesc], by simp [d, jccDesc]⟩) rfl rfl rfl rfl
      obtain ⟨form, env₂, hxd, hfin, hroles⟩ :=
        encodePacket_decodes_of_desc tail hhas hval hmat (fun hc => by cases hc)
      have hroles1 : collectOpRoles form.operands = some [.relbr] := by
        cases isJcc <;> simpa [d, jmpRelDesc, jccDesc] using hroles
      obtain ⟨o0, hopsEq, ho0⟩ := nonSuppOps_1 (env := env₂) hroles1
      have himm := hfin.2.2.2.2.2
      simp only [ImmEnvAt] at himm
      have hdEq : pkt.imm = .u32 d32 := by cases isJcc <;> rfl
      rw [hdEq] at himm
      have hpre := prefix_fields_of_final hfin
      have hoszRep := hpre.2.2.2.1 _ _ _ (by cases isJcc <;> rfl)
      have he3 : env₂.get "EOSZ" = 3 :=
        hfin.2.1 (by cases isJcc <;> simp [d, jmpRelDesc, jccDesc]) hoszRep.1
      refine ⟨hlenEq, _, hxd, rfl, (by cases isJcc <;> rfl), himm.2,
        hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1, he3,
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
      have hlenEq : (encodePacket pkt).length = 2 := by
        cases isJcc <;> simp [pkt, encodePacket, encodeSpine, encodeImm]
      have hlen : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 := by
        simp [hlenEq]
      have hval : validPacket pkt = true :=
        validPacket_legacy_std (by cases isJcc <;> exact ⟨_, _, _, rfl⟩)
          (fun b0 br h0 => by
            cases isJcc <;> simp only [pkt, ↓reduceIte, List.cons.injEq] at h0 <;>
              rcases h0 with ⟨rfl, rfl⟩
            · exact ⟨by decide, fun hc => by cases hc⟩
            · exact ⟨by cases cc <;> decide,
                by cases cc <;> exact fun hc => by revert hc; decide⟩)
          (fun h0 => by cases isJcc <;> simp [pkt] at h0)
          (fun _ _ _ hs => by cases isJcc <;> simp [pkt] at hs)
          (fun _ _ hm => by cases isJcc <;> simp [pkt] at hm) hlen
      have hhas : hasFormSpec d = true := by
        cases isJcc
        · exact hasFormSpec_jmpRel true
        · exact hasFormSpec_jcc cc true
      have hmat : PacketMatchesDesc pkt false true d = true := by
        cases isJcc
        · apply packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl rfl rfl rfl
            (Or.inr ⟨rfl, by simp [d, jmpRelDesc], by simp [d, jmpRelDesc]⟩) rfl rfl rfl rfl
        · apply packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl (by cases cc <;> rfl) rfl rfl
            (Or.inr ⟨rfl, by simp [d, jccDesc], by simp [d, jccDesc]⟩) rfl rfl rfl rfl
      obtain ⟨form, env₂, hxd, hfin, hroles⟩ :=
        encodePacket_decodes_of_desc tail hhas hval hmat (fun hc => by cases hc)
      have hroles1 : collectOpRoles form.operands = some [.relbr] := by
        cases isJcc <;> simpa [d, jmpRelDesc, jccDesc] using hroles
      obtain ⟨o0, hopsEq, ho0⟩ := nonSuppOps_1 (env := env₂) hroles1
      have himm := hfin.2.2.2.2.2
      simp only [ImmEnvAt] at himm
      have hdEq : pkt.imm = .u8 d8 := by cases isJcc <;> rfl
      rw [hdEq] at himm
      have hpre := prefix_fields_of_final hfin
      have hoszRep := hpre.2.2.2.1 _ _ _ (by cases isJcc <;> rfl)
      have he3 : env₂.get "EOSZ" = 3 :=
        hfin.2.1 (by cases isJcc <;> simp [d, jmpRelDesc, jccDesc]) hoszRep.1
      refine ⟨hlenEq, _, hxd, rfl, (by cases isJcc <;> rfl), himm.2,
        hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1, he3,
        o0, env₂.get "DISP", hopsEq, ho0.1, ho0.2, ?_⟩
      cases isJcc <;>
        (rw [himm.1, hbv, BitVec.ofNat_toNat]
         change BitVec.signExtend 64 (BitVec.setWidth 8 (BitVec.ofInt 8 delta)) = _
         rw [BitVec.setWidth_eq, ← hbv]; exact hse)

theorem encodeCallRel32_sound (delta : Int) {d32 : BitVec 32}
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
      x.env.get "OSZ" = 0 ∧ x.env.get "EOSZ" = 3 ∧
      ∃ o0 disp, x.ops.filter (fun o => o.vis != "SUPP") = [o0] ∧
        o0.lhs = "RELBR" ∧ o0.imm? = some disp ∧
        (BitVec.ofNat 32 disp).signExtend 64 = BitVec.ofInt 64 delta := by
  intro pkt
  obtain ⟨hbv, _, _, hse⟩ := checkSignedBits_spec (by decide) (by decide) hc
  have hlenEq : (encodePacket pkt).length = 5 := by
    simp [pkt, encodePacket, encodeSpine, encodeImm, u32LE]
  have hlen : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 := by simp [hlenEq]
  have hval : validPacket pkt = true :=
    validPacket_legacy_std ⟨_, _, _, rfl⟩
      (fun b0 br h0 => by
        simp only [pkt, List.cons.injEq] at h0; rcases h0 with ⟨rfl, rfl⟩
        exact ⟨by decide, fun hc => by cases hc⟩)
      (fun h0 => by simp [pkt] at h0) (fun _ _ _ hs => by simp [pkt] at hs)
      (fun _ _ hm => by simp [pkt] at hm) hlen
  have hmat : PacketMatchesDesc pkt false true callRelDesc = true :=
    packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (Or.inr ⟨rfl, by decide, by decide⟩) rfl rfl rfl rfl
  obtain ⟨form, env₂, hxd, hfin, hroles⟩ :=
    encodePacket_decodes_of_desc tail hasFormSpec_callRel hval hmat (fun hc => by cases hc)
  have hroles1 : collectOpRoles form.operands = some [.relbr] := by
    simpa [callRelDesc] using hroles
  obtain ⟨o0, hopsEq, ho0⟩ := nonSuppOps_1 hroles1
  have himm := hfin.2.2.2.2.2
  simp only [ImmEnvAt, pkt] at himm
  have hpre := prefix_fields_of_final hfin; have hoszRep := hpre.2.2.2.1 _ _ _ rfl
  have he3 : env₂.get "EOSZ" = 3 := hfin.2.1 rfl hoszRep.1
  refine ⟨hlenEq, _, hxd, rfl, rfl, himm.2,
    hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1, he3,
    o0, env₂.get "DISP", hopsEq, ho0.1, ho0.2, ?_⟩
  rw [himm.1, hbv, BitVec.ofNat_toNat, BitVec.setWidth_eq, ← hbv]
  exact hse

private theorem withRipEst_ok_zero_of_ok
    {mk : (Nat → ConstExpr → Except String (BitVec 32)) → Except String EncPacket}
    {rr : Nat → ConstExpr → Except String (BitVec 32)} {p : EncPacket}
    (h : withRipEst mk rr = .ok p) :
    ∃ p0, withRipEst mk (fun _ _ => .ok 0#32) = .ok p0 := by
  unfold withRipEst at h ⊢
  dsimp only [bind, Except.bind] at h ⊢
  cases h0 : mk (fun _ _ => .ok 0#32) with
  | error _ => rw [h0] at h; cases h
  | ok p0 => exact ⟨p0, rfl⟩

private theorem encodeNonBranchPacket_ok_zero_of_ok
    {rr : Nat → ConstExpr → Except String (BitVec 32)} {ins : Instr} {p : EncPacket}
    (h : encodeNonBranchPacket rr ins = .ok p) :
    ∃ p0, encodeNonBranchPacket (fun _ _ => .ok 0#32) ins = .ok p0 := by
  cases ins with
  | avx _ _ _ => unfold encodeNonBranchPacket at h; cases h
  | regular aw w op =>
    cases aw with
    | W8 | W16 | W32 => unfold encodeNonBranchPacket at h; cases h
    | W64 =>
      cases op with
      | add _ _ | or _ _ | adc _ _ | sbb _ _ | and _ _ | sub _ _ | xor _ _ | cmp _ _ =>
        unfold encodeNonBranchPacket encodeAluOp at h ⊢
        exact withRipEst_ok_zero_of_ok h
      | not _ | neg _ | mul _ | imul1 _ | div _ | idiv _ | inc _ | dec _ =>
        unfold encodeNonBranchPacket encodeRmGrp at h ⊢
        exact withRipEst_ok_zero_of_ok h
      | rol _ _ | ror _ _ | shl _ _ | shr _ _ | sar _ _ =>
        unfold encodeNonBranchPacket encodeShiftOp at h ⊢
        exact withRipEst_ok_zero_of_ok h
      | mov _ _ =>
        unfold encodeNonBranchPacket encodeMovOp at h ⊢
        exact withRipEst_ok_zero_of_ok h
      | test _ _ =>
        unfold encodeNonBranchPacket encodeTestOp at h ⊢
        exact withRipEst_ok_zero_of_ok h
      | shld d s c | shrd d s c =>
        unfold encodeNonBranchPacket encodeDoubleShiftOp at h ⊢
        dsimp only [bind, Except.bind] at h ⊢
        cases hc : (w == .W8) <;> simp only [hc, ↓reduceIte, Bool.false_eq_true] at h ⊢
        · cases hrs : resolveReg64 s <;> rw [hrs] at h
          · cases h
          · exact withRipEst_ok_zero_of_ok h
        · cases h
      | shlx d s1 s2 | sarx d s1 s2 | shrx d s1 s2 =>
        unfold encodeNonBranchPacket encodeBmi2ShiftOp at h ⊢
        dsimp only [bind, Except.bind] at h ⊢
        cases hc : (w != .W32 && w != .W64) <;>
          simp only [hc, ↓reduceIte, Bool.false_eq_true] at h ⊢
        · cases hrd : resolveReg64 d <;> rw [hrd] at h
          · cases h
          · dsimp only at h ⊢
            cases hr2 : resolveReg64 s2 <;> rw [hr2] at h
            · cases h
            · exact withRipEst_ok_zero_of_ok h
        · cases h
      | popcnt d s | tzcnt d s | lzcnt d s =>
        unfold encodeNonBranchPacket at h ⊢
        dsimp only [bind, Except.bind] at h ⊢
        cases hc : (w == .W8) <;> simp only [hc, ↓reduceIte, Bool.false_eq_true] at h ⊢
        · cases hrd : resolveReg64 d <;> rw [hrd] at h
          · cases h
          · exact withRipEst_ok_zero_of_ok h
        · cases h
      | adcx d s | adox d s =>
        unfold encodeNonBranchPacket at h ⊢
        dsimp only [bind, Except.bind] at h ⊢
        cases hc : (w != .W32 && w != .W64) <;>
          simp only [hc, ↓reduceIte, Bool.false_eq_true] at h ⊢
        · cases hrd : resolveReg64 d <;> rw [hrd] at h
          · cases h
          · exact withRipEst_ok_zero_of_ok h
        · cases h
      | movsx d s =>
        unfold encodeNonBranchPacket encodeMovsxOp at h ⊢
        dsimp only [bind, Except.bind] at h ⊢
        cases d with
        | mem _ => cases h
        | reg dr =>
          dsimp only at h ⊢
          cases hrd : resolveReg64 dr <;> rw [hrd] at h
          · cases h
          · dsimp only at h ⊢
            split at h
            · cases h
            · rename_i hok
              simp only [Bool.not_eq_true] at hok
              simp only [hok, Bool.false_eq_true, ↓reduceIte]
              exact withRipEst_ok_zero_of_ok h
      | movzx d s =>
        unfold encodeNonBranchPacket encodeMovzxOp at h ⊢
        dsimp only [bind, Except.bind] at h ⊢
        cases d with
        | mem _ => cases h
        | reg dr =>
          dsimp only at h ⊢
          cases hrd : resolveReg64 dr <;> rw [hrd] at h
          · cases h
          · dsimp only at h ⊢
            split at h
            · cases h
            · rename_i hok
              simp only [Bool.not_eq_true] at hok
              simp only [hok, Bool.false_eq_true, ↓reduceIte]
              exact withRipEst_ok_zero_of_ok h
      | setcc cc d =>
        unfold encodeNonBranchPacket at h ⊢
        dsimp only [bind, Except.bind] at h ⊢
        cases hc : (w != .W8) <;> simp only [hc, ↓reduceIte, Bool.false_eq_true] at h ⊢
        · exact withRipEst_ok_zero_of_ok h
        · cases h
      | cmovcc cc d s =>
        unfold encodeNonBranchPacket at h ⊢
        dsimp only [bind, Except.bind] at h ⊢
        cases hc : (w == .W8) <;> simp only [hc, ↓reduceIte, Bool.false_eq_true] at h ⊢
        · cases hrd : resolveReg64 d <;> rw [hrd] at h
          · cases h
          · exact withRipEst_ok_zero_of_ok h
        · cases h
      | lea d a =>
        unfold encodeNonBranchPacket at h ⊢
        dsimp only [bind, Except.bind] at h ⊢
        cases hc : (w == .W8) <;> simp only [hc, ↓reduceIte, Bool.false_eq_true] at h ⊢
        · cases hrd : resolveReg64 d <;> rw [hrd] at h
          · cases h
          · exact withRipEst_ok_zero_of_ok h
        · cases h
      | imul b1 d s =>
        cases b1 with
        | some _ => unfold encodeNonBranchPacket at h; cases h
        | none =>
          cases d with
          | mem _ => unfold encodeNonBranchPacket at h; cases h
          | reg dr =>
            unfold encodeNonBranchPacket encodeImul2Op at h ⊢
            dsimp only [bind, Except.bind] at h ⊢
            cases hc : (w == .W8) <;> simp only [hc, ↓reduceIte, Bool.false_eq_true] at h ⊢
            · cases hrd : resolveReg64 dr <;> rw [hrd] at h
              · cases h
              · exact withRipEst_ok_zero_of_ok h
            · cases h
      | bswap _ | ret | nop _ =>
        unfold encodeNonBranchPacket at h ⊢; exact ⟨p, h⟩
      | push opd =>
        cases opd with
        | imm _ => unfold encodeNonBranchPacket at h; cases h
        | regOrMem rm =>
          cases rm with
          | mem _ => unfold encodeNonBranchPacket at h; cases h
          | reg _ => unfold encodeNonBranchPacket at h ⊢; exact ⟨p, h⟩
      | pop dst =>
        cases dst with
        | mem _ => unfold encodeNonBranchPacket at h; cases h
        | reg _ => unfold encodeNonBranchPacket at h ⊢; exact ⟨p, h⟩
      | rorx d s c =>
        unfold encodeNonBranchPacket at h ⊢
        dsimp only [bind, Except.bind] at h ⊢
        cases hc : (w != .W32 && w != .W64) <;>
          simp only [hc, ↓reduceIte, Bool.false_eq_true] at h ⊢
        · cases hrd : resolveReg64 d <;> rw [hrd] at h
          · cases h
          · dsimp only at h ⊢
            cases him : resolveImm8Const "rorx" c <;> rw [him] at h
            · cases h
            · exact withRipEst_ok_zero_of_ok h
        · cases h
      | mulx hi lo s =>
        unfold encodeNonBranchPacket at h ⊢
        dsimp only [bind, Except.bind] at h ⊢
        cases hc : (w != .W32 && w != .W64) <;>
          simp only [hc, ↓reduceIte, Bool.false_eq_true] at h ⊢
        · cases hhi : resolveReg64 hi <;> rw [hhi] at h
          · cases h
          · dsimp only at h ⊢
            cases hlo : resolveReg64 lo <;> rw [hlo] at h
            · cases h
            · exact withRipEst_ok_zero_of_ok h
        · cases h
      | jmp tgt =>
        cases tgt with
        | rel _ => unfold encodeNonBranchPacket at h; cases h
        | reg _ => unfold encodeNonBranchPacket at h ⊢; exact ⟨p, h⟩
        | mem a =>
          unfold encodeNonBranchPacket at h ⊢
          dsimp only at h ⊢
          cases hc : (w != .W64) <;> simp only [hc, ↓reduceIte, Bool.false_eq_true] at h ⊢
          · exact withRipEst_ok_zero_of_ok h
          · cases h
      | call tgt =>
        cases tgt with
        | rel _ => unfold encodeNonBranchPacket at h; cases h
        | reg _ => unfold encodeNonBranchPacket at h ⊢; exact ⟨p, h⟩
        | mem a =>
          unfold encodeNonBranchPacket at h ⊢
          dsimp only at h ⊢
          cases hc : (w != .W64) <;> simp only [hc, ↓reduceIte, Bool.false_eq_true] at h ⊢
          · exact withRipEst_ok_zero_of_ok h
          · cases h
      | prefetch hint a =>
        unfold encodeNonBranchPacket at h ⊢
        dsimp only at h ⊢
        cases hc : (w != .W64) <;> simp only [hc, ↓reduceIte, Bool.false_eq_true] at h ⊢
        · exact withRipEst_ok_zero_of_ok h
        · cases h
      | jcc _ _ | movs _ | stos _ | rcl _ _ | rcr _ _ | cld | std | nopalign _ _ =>
        unfold encodeNonBranchPacket at h; cases h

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
      x.env.get "OSZ" = (if isO then 0 else 1) ∧
      ∃ o0 o1, ops = [o0, o1] ∧
        (∃ nm, o0.reg? = some nm ∧ xedRegMatches d nm) ∧
        xedFixedRmMatches s o1 x.env pc (encodePacket p).length labels := by
  by_cases hw32_64 : w = .W32 ∨ w = .W64
  · have hok : (w != .W32 && w != .W64) = false := by
      rcases hw32_64 with rfl | rfl <;> decide
    rw [hok] at h; dsimp only at h
    cases hrd : resolveReg64 d with
    | error _ => rw [hrd] at h; cases h
    | ok rd =>
      rw [hrd] at h
      obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, o0, o1, hopsEq, ho0M, ho1M⟩ :=
        encodeAdxOp_sound (isO := isO) tail hw32_64 hrd h hrip
      exact ⟨hw32_64, x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz,
        o0, o1, hopsEq, ho0M, ho1M⟩
  · have hbad : (w != .W32 && w != .W64) = true := by
      cases w with
      | W8 => decide | W16 => decide
      | W32 => exact absurd (Or.inl rfl) hw32_64 | W64 => exact absurd (Or.inr rfl) hw32_64
    dsimp only [bind, Except.bind] at h
    rw [hbad] at h; cases h

theorem encodeNonBranchPacket_sound
    {resRip : Nat → ConstExpr → Except String (BitVec 32)} {ins : Instr} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (h : encodeNonBranchPacket resRip ins = .ok p)
    (hrip : RipResInv resRip pc (encodePacket p).length labels) :
    XedKrakenDecodeRel (encodePacket p ++ tail) (encodePacket p).length ins pc labels := by
  cases ins with
  | avx _ _ _ => unfold encodeNonBranchPacket at h; cases h
  | regular aw w op =>
    cases aw with
    | W8 | W16 | W32 => unfold encodeNonBranchPacket at h; cases h
    | W64 =>
      cases op with
      | add d s | or d s | adc d s | sbb d s | and d s | sub d s | xor d s | cmp d s =>
        obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, o0, o1, hopsEq, ho0M, ho1M⟩ :=
          encodeAluOp_sound tail h hrip
        exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hic, hosz, o0, o1, hopsEq, ho0M, ho1M⟩
      | not d | neg d | mul d | imul1 d | div d | idiv d | inc d | dec d =>
        unfold encodeNonBranchPacket at h
        obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, o0, hopsEq, ho0M⟩ :=
          encodeRmGrp_sound tail (by decide)
            (fun m => hasFormSpec_rmGrp (w == .W8) m (by simp)) (by decide) (by decide) h hrip
        exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hic, hosz, o0, hopsEq, ho0M⟩
      | rol d c | ror d c | shl d c | shr d c | sar d c =>
        unfold encodeNonBranchPacket at h
        obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, o0, o1, hopsEq, ho0M, ho1M⟩ :=
          encodeShiftOp_sound tail (by decide)
            (fun w8 m ic io => hasFormSpec_shift w8 m ic io (by simp)) h hrip
        exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hic, hosz, o0, o1, hopsEq, ho0M, ho1M⟩
      | shld d s c | shrd d s c =>
        unfold encodeNonBranchPacket at h
        obtain ⟨hw8, x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz,
            o0, o1, o2, hopsEq, ho0M, ho1M, ho2M⟩ :=
          encodeDoubleShiftOp_sound tail (by decide)
            (fun m ic => hasFormSpec_doubleShift m ic (by simp)) (by decide) (by decide) h hrip
        exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hw8, hic, hosz,
          o0, o1, o2, hopsEq, ho0M, ho1M, ho2M⟩
      | shlx d s1 s2 | sarx d s1 s2 | shrx d s1 s2 =>
        unfold encodeNonBranchPacket at h
        obtain ⟨hw, x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz,
            o0, o1, o2, hopsEq, ho0M, ho1M, ho2M⟩ :=
          encodeBmi2ShiftOp_sound tail (by decide)
            (fun m => hasFormSpec_bmi2 (w == .W64) m (by decide)) h hrip
        exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hw, hic, hosz,
          o0, o1, o2, hopsEq, ho0M, ho1M, ho2M⟩
      | popcnt d s | tzcnt d s | lzcnt d s =>
        unfold encodeNonBranchPacket at h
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
        obtain ⟨hw, x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, o0, o1, hopsEq, ho0M, ho1M⟩ :=
          encodeAdxKind_sound (isO := false) tail h hrip
        exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hw, hic, hosz, o0, o1, hopsEq, ho0M, ho1M⟩
      | adox d s =>
        obtain ⟨hw, x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, o0, o1, hopsEq, ho0M, ho1M⟩ :=
          encodeAdxKind_sound (isO := true) tail h hrip
        exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hw, hic, hosz, o0, o1, hopsEq, ho0M, ho1M⟩
      | mov d s =>
        obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, o0, o1, hopsEq, ho0M, ho1M⟩ :=
          encodeMovOp_sound tail h hrip
        exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hic, hosz, o0, o1, hopsEq, ho0M, ho1M⟩
      | movsx d s =>
        unfold encodeNonBranchPacket at h
        obtain ⟨hp, x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz,
            o0, o1, hopsEq, ho0M, hdR, ho1M⟩ :=
          encodeMovsxOp_sound tail h hrip
        cases d with
        | reg _ =>
          exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hp, hic, hosz,
            o0, o1, hopsEq, ho0M, trivial, ho1M⟩
        | mem _ => exact False.elim hdR
      | movzx d s =>
        unfold encodeNonBranchPacket at h
        obtain ⟨hp, x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz,
            o0, o1, hopsEq, ho0M, hdR, ho1M⟩ :=
          encodeMovzxOp_sound tail h hrip
        cases d with
        | reg _ =>
          exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hp, hic, hosz,
            o0, o1, hopsEq, ho0M, trivial, ho1M⟩
        | mem _ => exact False.elim hdR
      | setcc cc d =>
        unfold encodeNonBranchPacket at h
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
        unfold encodeNonBranchPacket at h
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
        unfold encodeNonBranchPacket at h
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
        | some _ => unfold encodeNonBranchPacket at h; cases h
        | none =>
          cases d with
          | mem _ => unfold encodeNonBranchPacket at h; cases h
          | reg dr =>
            unfold encodeNonBranchPacket at h
            obtain ⟨hw8, x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, hrest⟩ :=
              encodeImul2Op_sound tail h hrip
            cases s with
            | regOrMem _ =>
              exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hw8, hic, hosz, hrest⟩
            | imm _ =>
              exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hw8, hic, hosz, hrest⟩
      | bswap d =>
        unfold encodeNonBranchPacket at h
        obtain ⟨hw, x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, o0, hopsEq, ho0M⟩ :=
          encodeBswapOp_sound tail h
        exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hw, hic, hosz, o0, hopsEq, ho0M⟩
      | rorx d s c =>
        unfold encodeNonBranchPacket at h
        obtain ⟨hw, x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz,
            o0, o1, o2, n, hopsEq, ho0M, ho1M, hev, hge, hlt, ho2Eq⟩ :=
          encodeRorxOp_sound tail h hrip
        exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hw, hic, hosz,
          o0, o1, o2, n, hopsEq, ho0M, ho1M, hev, hge, hlt, ho2Eq⟩
      | mulx hi lo s =>
        unfold encodeNonBranchPacket at h
        obtain ⟨hw, x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz,
            o0, o1, o2, hopsEq, ho0M, ho1M, ho2M⟩ :=
          encodeMulxOp_sound tail h hrip
        exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hw, hic, hosz,
          o0, o1, o2, hopsEq, ho0M, ho1M, ho2M⟩
      | jmp tgt =>
        cases tgt with
        | rel _ => unfold encodeNonBranchPacket at h; cases h
        | reg r =>
          unfold encodeNonBranchPacket at h
          by_cases hw64 : w = .W64
          · subst hw64
            simp only at h
            obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, he3,
                o0, nm, hopsEq, hnm, hxm⟩ :=
              encodeCtrlRegInd_sound false h tail
            exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, rfl, hic, hosz, he3,
              o0, nm, hopsEq, hnm, hxm⟩
          · have hbad : (w != .W64) = true := by simp [bne, width_beq_false_of_ne hw64]
            simp only [hbad, ↓reduceIte] at h; cases h
        | mem a =>
          unfold encodeNonBranchPacket at h
          by_cases hw64 : w = .W64
          · subst hw64
            simp only at h
            obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz,
                o0, m, hopsEq, hm, hxm, hmw⟩ :=
              encodeCtrlMemInd_sound false tail h hrip
            exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, rfl, hic, hosz,
              o0, m, hopsEq, hm, hxm, hmw⟩
          · have hbad : (w != .W64) = true := by simp [bne, width_beq_false_of_ne hw64]
            simp only [hbad, ↓reduceIte] at h; cases h
      | call tgt =>
        cases tgt with
        | rel _ => unfold encodeNonBranchPacket at h; cases h
        | reg r =>
          unfold encodeNonBranchPacket at h
          by_cases hw64 : w = .W64
          · subst hw64
            simp only at h
            obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, he3,
                o0, nm, hopsEq, hnm, hxm⟩ :=
              encodeCtrlRegInd_sound true h tail
            exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, rfl, hic, hosz, he3,
              o0, nm, hopsEq, hnm, hxm⟩
          · have hbad : (w != .W64) = true := by simp [bne, width_beq_false_of_ne hw64]
            simp only [hbad, ↓reduceIte] at h; cases h
        | mem a =>
          unfold encodeNonBranchPacket at h
          by_cases hw64 : w = .W64
          · subst hw64
            simp only at h
            obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz,
                o0, m, hopsEq, hm, hxm, hmw⟩ :=
              encodeCtrlMemInd_sound true tail h hrip
            exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, rfl, hic, hosz,
              o0, m, hopsEq, hm, hxm, hmw⟩
          · have hbad : (w != .W64) = true := by simp [bne, width_beq_false_of_ne hw64]
            simp only [hbad, ↓reduceIte] at h; cases h
      | push opd =>
        cases opd with
        | imm _ => unfold encodeNonBranchPacket at h; cases h
        | regOrMem rm =>
          cases rm with
          | mem _ => unfold encodeNonBranchPacket at h; cases h
          | reg r =>
            unfold encodeNonBranchPacket at h
            by_cases hw64 : w = .W64
            · subst hw64
              simp only at h
              obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, he3,
                  o0, nm, hopsEq, hnm, hxm⟩ :=
                encodePushPop_sound false h tail
              exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, rfl, hic, hosz, he3,
                o0, nm, hopsEq, hnm, hxm⟩
            · have hbad : (w != .W64) = true := by simp [bne, width_beq_false_of_ne hw64]
              simp only [hbad, ↓reduceIte] at h; cases h
      | pop dst =>
        cases dst with
        | mem _ => unfold encodeNonBranchPacket at h; cases h
        | reg r =>
          unfold encodeNonBranchPacket at h
          by_cases hw64 : w = .W64
          · subst hw64
            simp only at h
            obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, he3,
                o0, nm, hopsEq, hnm, hxm⟩ :=
              encodePushPop_sound true h tail
            exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, rfl, hic, hosz, he3,
              o0, nm, hopsEq, hnm, hxm⟩
          · have hbad : (w != .W64) = true := by simp [bne, width_beq_false_of_ne hw64]
            simp only [hbad, ↓reduceIte] at h; cases h
      | ret =>
        unfold encodeNonBranchPacket at h
        by_cases hw64 : w = .W64
        · subst hw64
          simp only at h
          cases h
          obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, he3, hops0⟩ :=
            encodeRet_sound tail
          exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, rfl, hic, hosz, he3, hops0⟩
        · have hbad : (w != .W64) = true := by simp [bne, width_beq_false_of_ne hw64]
          simp only [hbad, ↓reduceIte] at h; cases h
      | prefetch hint a =>
        unfold encodeNonBranchPacket at h
        by_cases hw64 : w = .W64
        · subst hw64
          simp only at h
          obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz,
              o0, m, hopsEq, hm, hmw, hxm⟩ :=
            encodePrefetch_sound hint tail h hrip
          exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, rfl, by cases hint <;> exact hic, hosz,
            o0, m, hopsEq, hm, hmw, hxm⟩
        · have hbad : (w != .W64) = true := by simp [bne, width_beq_false_of_ne hw64]
          simp only [hbad, ↓reduceIte] at h; cases h
      | nop len =>
        unfold encodeNonBranchPacket at h
        by_cases hw64 : w = .W64
        · subst hw64
          simp only at h
          exact encodeNop_sound tail h
        · have hbad : (w != .W64) = true := by simp [bne, width_beq_false_of_ne hw64]
          simp only [hbad, ↓reduceIte] at h; cases h
      | jcc _ _ | movs _ | stos _ | rcl _ _ | rcr _ _ | cld | std | nopalign _ _ =>
        unfold encodeNonBranchPacket at h; cases h

theorem encodeDirectiveAt_instr_sound
    {rc : RelaxChoices} {lookup : String → Option Nat} {labels : Kraken.Label → Int64}
    (baseAddr : Int64)
    (hlbl : ∀ sym tpc, lookup sym = some tpc → labels sym = baseAddr + Int64.ofNat tpc)
    {curPc brIdx : Nat} {ins : Instr} {bs : List UInt8} {brIdx' : Nat}
    (h : encodeDirectiveAt rc lookup curPc brIdx (.instr ins) = .ok (bs, brIdx')) :
    (dirByteLen rc brIdx (.instr ins) = .ok (bs.length, brIdx') ∧
      1 ≤ bs.length ∧ bs.length ≤ 15) ∧
    ∀ tail : List UInt8,
      XedKrakenDecodeRel (bs ++ tail) bs.length ins (baseAddr + Int64.ofNat curPc) labels := by
  unfold encodeDirectiveAt at h
  unfold dirByteLen
  dsimp only at h ⊢
  cases hbr : isRelBranchInstr ins with
  | some br =>
    rcases br with ⟨isJcc, cc, res⟩
    rw [hbr] at h
    dsimp only [bind, Except.bind] at h
    cases res with
    | error e => cases h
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
          | error e => rw [hp] at h; cases h
          | ok pkt =>
            rw [hp] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have hsz : (encodePacket pkt).length = len :=
              (resolveBranchPacket_sound _ _ _ _ hp []).1
            have hb1 : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 := by
              rw [hsz]; dsimp only [len]
              split
              · decide
              · split <;> decide
            refine ⟨⟨by simp only [bind, Except.bind, hsz, len, isShort],
              hb1⟩, fun tail => ?_⟩
            obtain ⟨_, x, hxd, hlen, hic, hdw, hasz, hseg, hlock, hrep, hosz, he3,
                o0, disp, hopsEq, hlhs, ho0i, hext⟩ :=
              resolveBranchPacket_sound isJcc isShort cc delta hp tail
            cases ins with
            | avx _ _ _ => simp [isRelBranchInstr] at hbr
            | regular aw w op =>
              cases aw with
              | W8 | W16 | W32 => simp [isRelBranchInstr] at hbr
              | W64 =>
                cases w with
                | W8 | W16 | W32 => simp [isRelBranchInstr] at hbr
                | W64 =>
                  cases op with
                  | jcc cc0 l0 =>
                    by_cases hem : l0.isEmpty = true
                    · simp [isRelBranchInstr, hem] at hbr
                    · have hemF : l0.isEmpty = false := Bool.eq_false_iff.mpr hem
                      simp only [isRelBranchInstr, hemF, Bool.false_eq_true, ↓reduceIte,
                        Option.some.injEq, Prod.mk.injEq, Except.ok.injEq, Sum.inl.injEq] at hbr
                      rcases hbr with ⟨rfl, rfl, rfl, rfl⟩
                      have hrel : xedRelMatches (.label sym) o0 (if isShort then 8 else 32)
                          (baseAddr + Int64.ofNat curPc) (encodePacket pkt).length labels := by
                        refine ⟨hlhs, (by cases isShort <;> simp), disp, ho0i, ?_⟩
                        simp only [extractRelLabel?]
                        dsimp only [delta] at hext; rw [← hsz] at hext
                        rw [int64_pc_add_delta baseAddr curPc (encodePacket pkt).length tpc _ hext]
                        rw [hlbl sym tpc hlkp]
                      exact ⟨x, hxd, hlen, ⟨hasz, hseg, hlock, hrep⟩, rfl,
                        by simpa using hic, hosz, he3, o0, hopsEq, by rw [hdw]; exact hrel⟩
                  | jmp tgt0 =>
                    cases tgt0 with
                    | reg _ | mem _ => simp [isRelBranchInstr] at hbr
                    | rel c0 =>
                      simp only [isRelBranchInstr] at hbr
                      cases hel : extractRelLabel? c0 with
                      | none =>
                        rw [hel] at hbr
                        cases hev : evalConstInt c0 <;> simp [Except.map, hev] at hbr
                      | some l0 =>
                        rw [hel] at hbr
                        by_cases hem : l0.isEmpty = true
                        · simp [hem] at hbr
                        · have hemF : l0.isEmpty = false := Bool.eq_false_iff.mpr hem
                          simp only [hemF, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
                            Prod.mk.injEq, Except.ok.injEq, Sum.inl.injEq] at hbr
                          rcases hbr with ⟨rfl, rfl, rfl, rfl⟩
                          have hrel : xedRelMatches c0 o0 (if isShort then 8 else 32)
                              (baseAddr + Int64.ofNat curPc)
                              (encodePacket pkt).length labels := by
                            refine ⟨hlhs, (by cases isShort <;> simp), disp, ho0i, ?_⟩
                            rw [hel]; dsimp only
                            dsimp only [delta] at hext; rw [← hsz] at hext
                            rw [int64_pc_add_delta baseAddr curPc (encodePacket pkt).length
                              tpc _ hext]
                            rw [hlbl sym tpc hlkp]
                          exact ⟨x, hxd, hlen, ⟨hasz, hseg, hlock, hrep⟩, rfl,
                            by simpa using hic, hosz, he3, o0, hopsEq, by rw [hdw]; exact hrel⟩
                  | _ => simp [isRelBranchInstr] at hbr
      | inr delta =>
        dsimp only at h
        cases hp : resolveBranchPacket isJcc isShort cc delta with
        | error e => rw [hp] at h; cases h
        | ok pkt =>
          rw [hp] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hsz : (encodePacket pkt).length = len :=
            (resolveBranchPacket_sound _ _ _ _ hp []).1
          have hb1 : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 := by
            rw [hsz]; dsimp only [len]
            split
            · decide
            · split <;> decide
          refine ⟨⟨by simp only [bind, Except.bind, hsz, len, isShort],
            hb1⟩, fun tail => ?_⟩
          obtain ⟨_, x, hxd, hlen, hic, hdw, hasz, hseg, hlock, hrep, hosz, he3,
              o0, disp, hopsEq, hlhs, ho0i, hext⟩ :=
            resolveBranchPacket_sound isJcc isShort cc delta hp tail
          cases ins with
          | avx _ _ _ => simp [isRelBranchInstr] at hbr
          | regular aw w op =>
            cases aw with
            | W8 | W16 | W32 => simp [isRelBranchInstr] at hbr
            | W64 =>
              cases w with
              | W8 | W16 | W32 => simp [isRelBranchInstr] at hbr
              | W64 =>
                cases op with
                | jcc _ l0 =>
                  by_cases hem : l0.isEmpty = true <;>
                    simp [isRelBranchInstr, hem] at hbr
                | jmp tgt0 =>
                  cases tgt0 with
                  | reg _ | mem _ => simp [isRelBranchInstr] at hbr
                  | rel c0 =>
                    simp only [isRelBranchInstr] at hbr
                    cases hel : extractRelLabel? c0 with
                    | some l0 =>
                      rw [hel] at hbr
                      by_cases hem : l0.isEmpty = true <;> simp [hem] at hbr
                    | none =>
                      rw [hel] at hbr
                      simp only [Option.some.injEq, Prod.mk.injEq] at hbr
                      rcases hbr with ⟨rfl, rfl, hmap⟩
                      cases hev : evalConstInt c0 with
                      | error _ => rw [hev] at hmap; cases hmap
                      | ok v =>
                        rw [hev] at hmap
                        simp only [Except.map, Except.ok.injEq, Sum.inr.injEq] at hmap
                        rw [← hmap] at hext
                        have hrel : xedRelMatches c0 o0 (if isShort then 8 else 32)
                            (baseAddr + Int64.ofNat curPc) (encodePacket pkt).length labels := by
                          refine ⟨hlhs, (by cases isShort <;> simp), disp, ho0i, ?_⟩
                          rw [hel]
                          exact ⟨v, hev, hext⟩
                        exact ⟨x, hxd, hlen, ⟨hasz, hseg, hlock, hrep⟩, rfl,
                          by simpa using hic, hosz, he3, o0, hopsEq, by rw [hdw]; exact hrel⟩
                | _ => simp [isRelBranchInstr] at hbr
  | none =>
    rw [hbr] at h
    cases hrc : isRelCallInstr ins with
    | some res =>
      rw [hrc] at h
      dsimp only [bind, Except.bind] at h
      cases res with
      | error e => cases h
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
            | error e => rw [hc32] at h; cases h
            | ok d32 =>
              rw [hc32] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              let pkt : EncPacket :=
                { iclass := "CALL_NEAR", spine := .legacy false false none,
                  opcodes := [0xE8], imm := .u32 d32 }
              have hsz : (encodePacket pkt).length = 5 := (encodeCallRel32_sound delta hc32 []).1
              have hb1 : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 := by
                rw [hsz]; decide
              refine ⟨⟨by simp only [bind, Except.bind, pkt, hsz], hb1⟩, fun tail => ?_⟩
              obtain ⟨_, x, hxd, hlen, hic, hdw, hasz, hseg, hlock, hrep, hosz, he3,
                  o0, disp, hopsEq, hlhs, ho0i, hext⟩ :=
                encodeCallRel32_sound delta hc32 tail
              cases ins with
              | avx _ _ _ => simp [isRelCallInstr] at hrc
              | regular aw w op =>
                cases aw with
                | W8 | W16 | W32 => simp [isRelCallInstr] at hrc
                | W64 =>
                  cases w with
                  | W8 | W16 | W32 => simp [isRelCallInstr] at hrc
                  | W64 =>
                    cases op with
                    | call tgt0 =>
                      cases tgt0 with
                      | reg _ | mem _ => simp [isRelCallInstr] at hrc
                      | rel c0 =>
                        simp only [isRelCallInstr] at hrc
                        cases hel : extractRelLabel? c0 with
                        | none =>
                          rw [hel] at hrc
                          cases hev : evalConstInt c0 <;> simp [Except.map, hev] at hrc
                        | some l0 =>
                          rw [hel] at hrc
                          by_cases hem : l0.isEmpty = true
                          · simp [hem] at hrc
                          · have hemF : l0.isEmpty = false := Bool.eq_false_iff.mpr hem
                            simp only [hemF, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
                              Except.ok.injEq, Sum.inl.injEq] at hrc
                            rw [← hrc] at hlkp
                            have hrel : xedRelMatches c0 o0 32 (baseAddr + Int64.ofNat curPc)
                                (encodePacket pkt).length labels := by
                              refine ⟨hlhs, Or.inr rfl, disp, ho0i, ?_⟩
                              rw [hel]; dsimp only
                              dsimp only [delta] at hext; rw [← hsz] at hext
                              rw [int64_pc_add_delta baseAddr curPc (encodePacket pkt).length tpc _
                                hext]
                              rw [hlbl l0 tpc hlkp]
                            dsimp only [pkt] at hrel
                            exact ⟨x, hxd, hlen, ⟨hasz, hseg, hlock, hrep⟩, rfl, hic, hdw,
                              hosz, he3, o0, hopsEq, by rw [hdw]; exact hrel⟩
                    | _ => simp [isRelCallInstr] at hrc
        | inr delta =>
          dsimp only at h
          cases hc32 : checkSignedBits "call rel32" 32 delta with
          | error e => rw [hc32] at h; cases h
          | ok d32 =>
            rw [hc32] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            let pkt : EncPacket :=
              { iclass := "CALL_NEAR", spine := .legacy false false none,
                opcodes := [0xE8], imm := .u32 d32 }
            have hsz : (encodePacket pkt).length = 5 := (encodeCallRel32_sound delta hc32 []).1
            have hb1 : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 := by
              rw [hsz]; decide
            refine ⟨⟨by simp only [bind, Except.bind, pkt, hsz], hb1⟩, fun tail => ?_⟩
            obtain ⟨_, x, hxd, hlen, hic, hdw, hasz, hseg, hlock, hrep, hosz, he3,
                o0, disp, hopsEq, hlhs, ho0i, hext⟩ :=
              encodeCallRel32_sound delta hc32 tail
            cases ins with
            | avx _ _ _ => simp [isRelCallInstr] at hrc
            | regular aw w op =>
              cases aw with
              | W8 | W16 | W32 => simp [isRelCallInstr] at hrc
              | W64 =>
                cases w with
                | W8 | W16 | W32 => simp [isRelCallInstr] at hrc
                | W64 =>
                  cases op with
                  | call tgt0 =>
                    cases tgt0 with
                    | reg _ | mem _ => simp [isRelCallInstr] at hrc
                    | rel c0 =>
                      simp only [isRelCallInstr] at hrc
                      cases hel : extractRelLabel? c0 with
                      | some l0 =>
                        rw [hel] at hrc
                        by_cases hem : l0.isEmpty = true <;> simp [hem] at hrc
                      | none =>
                        rw [hel] at hrc
                        simp only [Option.some.injEq] at hrc
                        cases hev : evalConstInt c0 with
                        | error _ => rw [hev] at hrc; cases hrc
                        | ok v =>
                          rw [hev] at hrc
                          simp only [Except.map, Except.ok.injEq, Sum.inr.injEq] at hrc
                          rw [← hrc] at hext
                          have hrel : xedRelMatches c0 o0 32 (baseAddr + Int64.ofNat curPc)
                              (encodePacket pkt).length labels := by
                            refine ⟨hlhs, Or.inr rfl, disp, ho0i, ?_⟩
                            rw [hel]; exact ⟨v, hev, hext⟩
                          dsimp only [pkt] at hrel
                          exact ⟨x, hxd, hlen, ⟨hasz, hseg, hlock, hrep⟩, rfl, hic, hdw,
                            hosz, he3, o0, hopsEq, by rw [hdw]; exact hrel⟩
                  | _ => simp [isRelCallInstr] at hrc
    | none =>
      rw [hrc] at h; dsimp only [bind, Except.bind] at h ⊢
      split at h
      · cases h
      · rename_i pkt hpk
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hdec : ∀ tail : List UInt8,
            XedKrakenDecodeRel (encodePacket pkt ++ tail) (encodePacket pkt).length ins
              (baseAddr + Int64.ofNat curPc) labels := by
          intro tail
          refine encodeNonBranchPacket_sound tail hpk ?_
          intro c d32 hr
          dsimp only at hr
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
        have hlenEq := encodeNonBranchPacket_len_eq _ _ _ _ _ hpk hp0
        refine ⟨⟨?_, hb⟩, hdec⟩
        rw [hp0]
        dsimp only [bind, Except.bind, pure, Except.pure]
        rw [hlenEq]

end LeanQbe.T.Amd64.AsmV2
