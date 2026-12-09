import P384.MontSep

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 512
set_option maxRecDepth 4096

open Std.ExtHashMap
open Kraken (WellFormedLayout)
open Kraken.X64
open Kraken.X64.Stack

namespace P384.MontCommon

abbrev storeRetProg : Program := Asm.mul_by_2q.tail.drop 27

private theorem reducePoly_drop19 : AsmB.reducePolyProg.drop 19 = storeRetProg := rfl

theorem store6_rdi {prog : Program} [WellFormedLayout prog] {k : Nat} {r0 r1 r2 r3 r4 r5 : Reg64}
    (h0i : prog[k + 0]? = some (.instr (.regular .W64 .W64 (.mov (.mem ⟨some (.reg .rdi), none, .int64 0⟩) (.regOrMem (.reg (.low r0 .W64)))))))
    (h1i : prog[k + 1]? = some (.instr (.regular .W64 .W64 (.mov (.mem ⟨some (.reg .rdi), none, .int64 8⟩) (.regOrMem (.reg (.low r1 .W64)))))))
    (h2i : prog[k + 2]? = some (.instr (.regular .W64 .W64 (.mov (.mem ⟨some (.reg .rdi), none, .int64 16⟩) (.regOrMem (.reg (.low r2 .W64)))))))
    (h3i : prog[k + 3]? = some (.instr (.regular .W64 .W64 (.mov (.mem ⟨some (.reg .rdi), none, .int64 24⟩) (.regOrMem (.reg (.low r3 .W64)))))))
    (h4i : prog[k + 4]? = some (.instr (.regular .W64 .W64 (.mov (.mem ⟨some (.reg .rdi), none, .int64 32⟩) (.regOrMem (.reg (.low r4 .W64)))))))
    (h5i : prog[k + 5]? = some (.instr (.regular .W64 .W64 (.mov (.mem ⟨some (.reg .rdi), none, .int64 40⟩) (.regOrMem (.reg (.low r5 .W64)))))))
    {s : MachineData} {old : Limbs6} {F : DataMem → Prop} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Limbs6At s.regs.rdi.toBitVec old ⋆ F)
    (hk : ∀ (m' : DataMem),
      (m' =⋆ Limbs6At s.regs.rdi.toBitVec
        ⟨s.regs.get64 r0, s.regs.get64 r1, s.regs.get64 r2,
         s.regs.get64 r3, s.regs.get64 r4, s.regs.get64 r5⟩ ⋆ F) →
      Eventually (step1 prog.toExecutable) post ⟨{ s with dmem := m' }, prog.toExecutable.addrOf (k + 6)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf (k + 0)⟩ := by
  let a := s.regs.rdi.toBitVec
  have ha : s.regs.get64 .rdi = a := rfl
  let v0 := s.regs.get64 r0
  let v1 := s.regs.get64 r1
  let v2 := s.regs.get64 r2
  let v3 := s.regs.get64 r3
  let v4 := s.regs.get64 r4
  let v5 := s.regs.get64 r5
  refine step_mov_mr h0i (old := old.l0)
    (R := Word64At (a + 8#64) old.l1 ⋆ Word64At (a + 16#64) old.l2 ⋆
          Word64At (a + 24#64) old.l3 ⋆ Word64At (a + 32#64) old.l4 ⋆
          Word64At (a + 40#64) old.l5 ⋆ F)
    (by rw [ha, norm_off0]; exact sep_mp (by dsimp only [Limbs6At]; ac_rfl) hmem) ?_
  intro m0 hm0; rw [ha, norm_off0] at hm0; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_mr h1i (old := old.l1)
    (R := Word64At a v0 ⋆ Word64At (a + 16#64) old.l2 ⋆
          Word64At (a + 24#64) old.l3 ⋆ Word64At (a + 32#64) old.l4 ⋆
          Word64At (a + 40#64) old.l5 ⋆ F)
    (by rw [ha, norm_off8]; exact sep_mp (by ac_rfl) hm0) ?_
  intro m1 hm1; rw [ha, norm_off8] at hm1; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_mr h2i (old := old.l2)
    (R := Word64At a v0 ⋆ Word64At (a + 8#64) v1 ⋆
          Word64At (a + 24#64) old.l3 ⋆ Word64At (a + 32#64) old.l4 ⋆
          Word64At (a + 40#64) old.l5 ⋆ F)
    (by rw [ha, norm_off16]; exact sep_mp (by ac_rfl) hm1) ?_
  intro m2 hm2; rw [ha, norm_off16] at hm2; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_mr h3i (old := old.l3)
    (R := Word64At a v0 ⋆ Word64At (a + 8#64) v1 ⋆ Word64At (a + 16#64) v2 ⋆
          Word64At (a + 32#64) old.l4 ⋆ Word64At (a + 40#64) old.l5 ⋆ F)
    (by rw [ha, norm_off24]; exact sep_mp (by ac_rfl) hm2) ?_
  intro m3 hm3; rw [ha, norm_off24] at hm3; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_mr h4i (old := old.l4)
    (R := Word64At a v0 ⋆ Word64At (a + 8#64) v1 ⋆ Word64At (a + 16#64) v2 ⋆
          Word64At (a + 24#64) v3 ⋆ Word64At (a + 40#64) old.l5 ⋆ F)
    (by rw [ha, norm_off32]; exact sep_mp (by ac_rfl) hm3) ?_
  intro m4 hm4; rw [ha, norm_off32] at hm4; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_mr h5i (old := old.l5)
    (R := Word64At a v0 ⋆ Word64At (a + 8#64) v1 ⋆ Word64At (a + 16#64) v2 ⋆
          Word64At (a + 24#64) v3 ⋆ Word64At (a + 32#64) v4 ⋆ F)
    (by rw [ha, norm_off40]; exact sep_mp (by ac_rfl) hm4) ?_
  intro m5 hm5; rw [ha, norm_off40] at hm5; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  exact hk m5 (sep_mp (by dsimp only [Limbs6At]; ac_rfl) hm5)

theorem store_reglimbs_and_ret {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : storeRetProg.IsInfixAt prog k)
    {s : MachineData} {ra : Int64} {old : Limbs6} {R : DataMem → Prop}
    (hmem : s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆ Limbs6At s.regs.rdi.toBitVec old ⋆ R) :
    Eventually (step1 prog.toExecutable)
      (fun st =>
        st.pc = ra ∧
        st.data.regs = s.regs.set64 .rsp (s.regs.rsp.toBitVec + 8#64) ∧
        st.data.df = s.df ∧
        st.data.zmms = s.zmms ∧
        st.data.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆
          Limbs6At s.regs.rdi.toBitVec (RegLimbs s.regs) ⋆ R)
      ⟨s, prog.toExecutable.addrOf k⟩ := by
  rw [show k = k + 0 from rfl]
  refine store6_rdi
    (get_step hk (by decide) rfl) (get_step hk (by decide) rfl) (get_step hk (by decide) rfl)
    (get_step hk (by decide) rfl) (get_step hk (by decide) rfl) (get_step hk (by decide) rfl)
    (F := RetCell ra s.regs.rsp.toBitVec ⋆ R) (sep_mp (by ac_rfl) hmem) ?_
  intro m5 hm5
  refine step_ret (get_step hk (by decide) rfl) (ra := ra)
    (R := Limbs6At s.regs.rdi.toBitVec (RegLimbs s.regs) ⋆ R)
    (sep_mp (by dsimp only [RetCell, Word64At, RegLimbs, Reg64s.get64]; ac_rfl) hm5) ?_
  exact ⟨rfl, rfl, rfl, rfl, sep_mp (by dsimp only [RegLimbs, Reg64s.get64]; ac_rfl) hm5⟩

theorem reduce_sub_poly_general {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : AsmB.reducePolyProg.IsInfixAt prog k)
    {s : MachineData} {sum old : Limbs6} {c1 : Bool}
    {lpoly ra : Int64} {R_poly R_write : DataMem → Prop}
    (hlpoly : prog.toExecutable.labels.label? ".Lpoly" = some lpoly)
    (hreg : RegLimbs s.regs = sum)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 c1.toNat)
    (hlt : (sum.toNat : ℤ) + (if c1 then (2 ^ 384 : ℤ) else 0) < 2 * (p : ℤ))
    (hpoly : s.dmem =⋆ LpolyAt lpoly.toBitVec ⋆ R_poly)
    (hwrite : s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆ Limbs6At s.regs.rdi.toBitVec old ⋆ R_write) :
    Eventually (step1 prog.toExecutable)
      (fun st =>
        st.pc = ra ∧
        ∃ res : Limbs6,
          res.Canonical ∧
          res.toFp = ((sum.toNat + if c1 then 2 ^ 384 else 0 : ℕ) : Fp) ∧
          RegLimbs st.data.regs = res ∧
          st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 ∧
          st.data.regs.rdi = s.regs.rdi ∧
          st.data.regs.rbp = s.regs.rbp ∧
          st.data.df = s.df ∧
          st.data.zmms = s.zmms ∧
          st.data.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆
            Limbs6At s.regs.rdi.toBitVec res ⋆ R_write)
      ⟨s, prog.toExecutable.addrOf k⟩ := by
  have hs0 : s.regs.r14.toBitVec = sum.l0 := by rw [← hreg]; rfl
  have hs1 : s.regs.r15.toBitVec = sum.l1 := by rw [← hreg]; rfl
  have hs2 : s.regs.r8.toBitVec  = sum.l2 := by rw [← hreg]; rfl
  have hs3 : s.regs.r9.toBitVec  = sum.l3 := by rw [← hreg]; rfl
  have hs4 : s.regs.r10.toBitVec = sum.l4 := by rw [← hreg]; rfl
  have hs5 : s.regs.r11.toBitVec = sum.l5 := by rw [← hreg]; rfl
  rw [show k = k + 0 from rfl]
  refine step_mov_rr (get_step hk (by decide) rfl) ?_; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_sub_r_rip (get_step hk (by decide) rfl) hlpoly
    (by rw [norm_off0]; exact limbs6_p0 hpoly) ?_
  intro t0 b0 st0 hst0 ht0; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rr (get_step hk (by decide) rfl) ?_; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_sbb_r_rip (get_step hk (by decide) rfl) hlpoly
    (by rw [norm_off8]; exact limbs6_p1 hpoly) ?_
  intro t1 b1 st1 hst1 ht1; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rr (get_step hk (by decide) rfl) ?_; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_sbb_r_rip (get_step hk (by decide) rfl) hlpoly
    (by rw [norm_off16]; exact limbs6_p2 hpoly) ?_
  intro t2 b2 st2 hst2 ht2; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rr (get_step hk (by decide) rfl) ?_; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_sbb_ri (get_step hk (by decide) rfl) ?_
  intro t3 b3 st3 hst3 ht3; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rr (get_step hk (by decide) rfl) ?_; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_sbb_ri (get_step hk (by decide) rfl) ?_
  intro t4 b4 st4 hst4 ht4; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rr (get_step hk (by decide) rfl) ?_; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_sbb_ri (get_step hk (by decide) rfl) ?_
  intro t5 b5 st5 hst5 ht5; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_sbb_bit_zero (get_step hk (by decide) rfl) (c1 := c1) (by
    dsimp only [Reg64s.get64, Reg64s.set64]; exact hr12) ?_
  intro r12' st6 hst6; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_cmovc_rr (get_step hk (by decide) rfl) ?_; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_cmovc_rr (get_step hk (by decide) rfl) ?_; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_cmovc_rr (get_step hk (by decide) rfl) ?_; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_cmovc_rr (get_step hk (by decide) rfl) ?_; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_cmovc_rr (get_step hk (by decide) rfl) ?_; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_cmovc_rr (get_step hk (by decide) rfl) ?_; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  have htail : storeRetProg.IsInfixAt prog (k + 19) := by
    rw [← reducePoly_drop19]
    exact isInfixAt_split_drop (by decide) hk
  refine eventually_weaken _ _ _ _ ?_ (store_reglimbs_and_ret htail (ra := ra) (old := old)
    (R := R_write) (by simpa only [Reg64s.set64] using hwrite))
  rintro st ⟨hpc, hregs, hdf, hzmms, hm⟩
  refine ⟨hpc, ?_⟩
  let t : Limbs6 := ⟨t0, t1, t2, t3, t4, t5⟩
  let c2 : Bool := !c1 && b5
  let res : Limbs6 := if c2 then sum else t
  have hsub6 : (t.toNat : ℤ) - (if b5 then (2 ^ 384 : ℤ) else 0) = (sum.toNat : ℤ) - (p : ℤ) := by
    rw [← Limbs6.Lpoly_toNat]
    apply sub6_telescope
    · simpa only [Reg64s.get64, Reg64s.set64, hs0] using ht0
    · simpa only [Reg64s.get64, Reg64s.set64, hs1, hst0] using ht1
    · simpa only [Reg64s.get64, Reg64s.set64, hs2, hst1] using ht2
    · simpa only [Reg64s.get64, Reg64s.set64, hs3, hst2, neg_int64_toBitVec, Limbs6.Lpoly] using ht3
    · simpa only [Reg64s.get64, Reg64s.set64, hs4, hst3, neg_int64_toBitVec, Limbs6.Lpoly] using ht4
    · simpa only [Reg64s.get64, Reg64s.set64, hs5, hst4, neg_int64_toBitVec, Limbs6.Lpoly] using ht5
  have hsub7 := sub7_of_sub6 hsub6 hlt
  have hspec := cond_sub_p_int sum.toNat_lt t.toNat_lt c1 c2 hlt hsub7
  have hres_nat : res.toNat = if c2 then sum.toNat else t.toNat := by
    dsimp only [res]; split_ifs <;> rfl
  have hreg_eq :
      RegLimbs { s.regs with
        rax := UInt64.ofBitVec s.regs.r14.toBitVec,
        rcx := UInt64.ofBitVec s.regs.r15.toBitVec,
        rdx := UInt64.ofBitVec s.regs.r8.toBitVec,
        rbx := UInt64.ofBitVec s.regs.r9.toBitVec,
        rsi := UInt64.ofBitVec s.regs.r10.toBitVec,
        r13 := UInt64.ofBitVec s.regs.r11.toBitVec,
        r12 := UInt64.ofBitVec r12',
        r14 := UInt64.ofBitVec (if st6.cf = true then s.regs.r14.toBitVec else t0),
        r15 := UInt64.ofBitVec (if st6.cf = true then s.regs.r15.toBitVec else t1),
        r8  := UInt64.ofBitVec (if st6.cf = true then s.regs.r8.toBitVec else t2),
        r9  := UInt64.ofBitVec (if st6.cf = true then s.regs.r9.toBitVec else t3),
        r10 := UInt64.ofBitVec (if st6.cf = true then s.regs.r10.toBitVec else t4),
        r11 := UInt64.ofBitVec (if st6.cf = true then s.regs.r11.toBitVec else t5) } = res := by
    have hcf' : st6.cf = c2 := by simpa only [hst5] using hst6
    dsimp only [RegLimbs, res, t]
    simp only [hs0, hs1, hs2, hs3, hs4, hs5, hcf']
    cases c2 <;> rfl
  refine ⟨res, ?_, ?_, ?_, ?_, ?_, ?_, hdf, hzmms, ?_⟩
  · unfold Limbs6.Canonical; rw [hres_nat]; exact hspec.1
  · unfold Limbs6.toFp; rw [hres_nat]; exact hspec.2
  · rw [hregs]; simpa only [RegLimbs, Reg64s.set64] using hreg_eq
  · rw [hregs]; rfl
  · rw [hregs]; rfl
  · rw [hregs]; rfl
  · simpa only [hreg_eq] using hm

theorem mul_mont_epilogue_spec {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : AsmB.mulMontEpilogue.IsInfixAt prog k)
    {s : MachineData} {T : ℕ} {u m old : Limbs6} {b_in : Bool}
    {lpoly ra : Int64} {R_poly R_m R_write : DataMem → Prop}
    (hlpoly : prog.toExecutable.labels.label? ".Lpoly" = some lpoly)
    (hT : T < p * 2 ^ 384)
    (hreg : RegLimbs s.regs = u)
    (hcf : s.status.cf = b_in)
    (hmont : (T : ℤ) + (m.toNat : ℤ) * (p : ℤ) =
      2 ^ 384 * ((m.toNat : ℤ) + (u.toNat : ℤ) - (if b_in then (2 ^ 192 : ℤ) else 0)))
    (hpoly : s.dmem =⋆ LpolyAt lpoly.toBitVec ⋆ R_poly)
    (hm_mem : s.dmem =⋆ Limbs6At (s.regs.rsp.toBitVec + 8#64) m ⋆ R_m)
    (hwrite : s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆ Limbs6At s.regs.rdi.toBitVec old ⋆ R_write) :
    Eventually (step1 prog.toExecutable)
      (fun st =>
        st.pc = ra ∧
        ∃ res : Limbs6,
          res.Canonical ∧
          res.toFp = (T : Fp) * (R_inv_p : Fp) ∧
          RegLimbs st.data.regs = res ∧
          st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 ∧
          st.data.regs.rdi = s.regs.rdi ∧
          st.data.regs.rbp = s.regs.rbp ∧
          st.data.df = s.df ∧
          st.data.zmms = s.zmms ∧
          st.data.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆
            Limbs6At s.regs.rdi.toBitVec res ⋆ R_write)
      ⟨s, prog.toExecutable.addrOf k⟩ := by
  have hu0 : s.regs.r14.toBitVec = u.l0 := by rw [← hreg]; rfl
  have hu1 : s.regs.r15.toBitVec = u.l1 := by rw [← hreg]; rfl
  have hu2 : s.regs.r8.toBitVec  = u.l2 := by rw [← hreg]; rfl
  have hu3 : s.regs.r9.toBitVec  = u.l3 := by rw [← hreg]; rfl
  have hu4 : s.regs.r10.toBitVec = u.l4 := by rw [← hreg]; rfl
  have hu5 : s.regs.r11.toBitVec = u.l5 := by rw [← hreg]; rfl
  have hsp16 : s.regs.rsp.toBitVec + 16#64 = s.regs.rsp.toBitVec + 8#64 + 8#64 := by bv_omega
  have hsp24 : s.regs.rsp.toBitVec + 24#64 = s.regs.rsp.toBitVec + 8#64 + 16#64 := by bv_omega
  have hsp32 : s.regs.rsp.toBitVec + 32#64 = s.regs.rsp.toBitVec + 8#64 + 24#64 := by bv_omega
  have hsp40 : s.regs.rsp.toBitVec + 40#64 = s.regs.rsp.toBitVec + 8#64 + 32#64 := by bv_omega
  have hsp48 : s.regs.rsp.toBitVec + 48#64 = s.regs.rsp.toBitVec + 8#64 + 40#64 := by bv_omega
  rw [show k = k + 0 from rfl]
  refine step_sbb_ri (get_step hk (by decide) rfl) ?_
  intro u3' b3' st0 hst0 hu3'; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_sbb_ri (get_step hk (by decide) rfl) ?_
  intro u4' b4' st1 hst1 hu4'; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_sbb_ri (get_step hk (by decide) rfl) ?_
  intro u5' b5' st2 hst2 hu5'; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_sbb_self (get_step hk (by decide) rfl) ?_
  intro st3; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_add_rm_add (get_step hk (by decide) rfl)
    (by dsimp only [Reg64s.get64]; rw [norm_add8_0]; exact limbs6_p0 hm_mem) ?_
  intro s0 c0 st4 hst4 hs0; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_adc_rm_add (get_step hk (by decide) rfl)
    (by dsimp only [Reg64s.get64]; rw [norm_add8_8, hsp16]; exact limbs6_p1 hm_mem) ?_
  intro s1 c1_ st5 hst5 hs1; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_adc_rm_add (get_step hk (by decide) rfl)
    (by dsimp only [Reg64s.get64]; rw [norm_add8_16, hsp24]; exact limbs6_p2 hm_mem) ?_
  intro s2 c2 st6 hst6 hs2; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_adc_rm_add (get_step hk (by decide) rfl)
    (by dsimp only [Reg64s.get64]; rw [norm_add8_24, hsp32]; exact limbs6_p3 hm_mem) ?_
  intro s3 c3 st7 hst7 hs3; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_adc_rm_add (get_step hk (by decide) rfl)
    (by dsimp only [Reg64s.get64]; rw [norm_add8_32, hsp40]; exact limbs6_p4 hm_mem) ?_
  intro s4 c4 st8 hst8 hs4; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_adc_rm_add (get_step hk (by decide) rfl)
    (by dsimp only [Reg64s.get64]; rw [norm_add8_40, hsp48]; exact limbs6_p5 hm_mem) ?_
  intro s5 c5 st9 hst9 hs5; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_adc_ri0_bv (get_step hk (by decide) rfl) ?_
  intro st10; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  let acc : Limbs6 := ⟨u.l0, u.l1, u.l2, u3', u4', u5'⟩
  let sum : Limbs6 := ⟨s0, s1, s2, s3, s4, s5⟩
  have hprop : (acc.toNat : ℤ) - (if b5' then (2 ^ 384 : ℤ) else 0) =
      (u.toNat : ℤ) - (if b_in then (2 ^ 192 : ℤ) else 0) := by
    simp only [Reg64s.get64, hu3, hu4, hu5, hcf, hst0, hst1, zero_int64_toBitVec,
      BitVec.toNat_ofNat] at hu3' hu4' hu5'
    have hbi : (if b_in then (2 ^ 192 : ℤ) else 0) = 2 ^ 192 * (if b_in then (1 : ℤ) else 0) := by
      cases b_in <;> simp
    have hb5 : (if b5' then (2 ^ 384 : ℤ) else 0) = 2 ^ 384 * (if b5' then (1 : ℤ) else 0) := by
      cases b5' <;> simp
    rw [ite_pow64 b3'] at hu3'
    rw [ite_pow64 b4'] at hu4'
    rw [ite_pow64 b5'] at hu5'
    rw [hbi, hb5]
    dsimp only [Limbs6.toNat, acc]; push_cast
    linear_combination 2 ^ 192 * hu3' + 2 ^ 256 * hu4' + 2 ^ 320 * hu5'
  have hmont' : (T : ℤ) + (m.toNat : ℤ) * (p : ℤ) =
      2 ^ 384 * ((m.toNat : ℤ) + (acc.toNat : ℤ) - (if b5' then (2 ^ 384 : ℤ) else 0)) := by
    linear_combination hmont - 2 ^ 384 * hprop
  have hadd : (sum.toNat : ℤ) + (if c5 then (2 ^ 384 : ℤ) else 0) = (acc.toNat : ℤ) + (m.toNat : ℤ) := by
    apply add6_telescope
    · simpa only [Reg64s.get64, hu0] using hs0
    · simpa only [Reg64s.get64, hu1, hst4] using hs1
    · simpa only [Reg64s.get64, hu2, hst5] using hs2
    · simpa only [Reg64s.get64, UInt64.toBitVec_ofBitVec, hst6] using hs3
    · simpa only [Reg64s.get64, UInt64.toBitVec_ofBitVec, hst7] using hs4
    · simpa only [Reg64s.get64, UInt64.toBitVec_ofBitVec, hst8] using hs5
  have hacc := mont_final_accounting hT m.toNat_lt sum.toNat_lt b5' c5 hmont' hadd
  have htail : AsmB.reducePolyProg.IsInfixAt prog (k + 11) := by
    rw [← AsmB.mulMontEpilogue_tail_eq]
    exact isInfixAt_split_drop (by decide) hk
  refine eventually_weaken _ _ _ _ ?_
    (reduce_sub_poly_general htail (s := {
      regs := { s.regs with
        r9 := UInt64.ofBitVec s3, r10 := UInt64.ofBitVec s4, r11 := UInt64.ofBitVec s5,
        r12 := UInt64.ofBitVec ((if st2.cf = true then 0xffffffffffffffff#64 else 0#64) +
          BitVec.ofNat 64 st9.cf.toNat),
        r14 := UInt64.ofBitVec s0, r15 := UInt64.ofBitVec s1, r8 := UInt64.ofBitVec s2 },
      zmms := s.zmms, status := st10, df := s.df, dmem := s.dmem })
      (sum := sum) (old := old) (c1 := c5 && !b5') (lpoly := lpoly) (ra := ra)
      (R_poly := R_poly) (R_write := R_write) hlpoly rfl
      (by simp only [hst2, hst9]; exact hacc.1)
      hacc.2.1 hpoly hwrite)
  rintro st ⟨hpc, res, hcan, hfp, hrl, hrsp, hrdi, hrbp, hdf, hzmms, hm⟩
  exact ⟨hpc, res, hcan, hfp.trans hacc.2.2, hrl, hrsp, hrdi, hrbp, hdf, hzmms, hm⟩

theorem sqr_mont_epilogue_spec {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : AsmB.sqrMontEpilogue.IsInfixAt prog k)
    {s : MachineData} {T : ℕ} {u m old : Limbs6} {b_in : Bool}
    {lpoly ra : Int64} {R_poly R_u4 R_u5 R_write : DataMem → Prop}
    (hlpoly : prog.toExecutable.labels.label? ".Lpoly" = some lpoly)
    (hT : T < p * 2 ^ 384)
    (hm_reg : RegLimbs s.regs = m)
    (hu0 : s.regs.r12.toBitVec = u.l0)
    (hu1 : s.regs.r13.toBitVec = u.l1)
    (hu2 : s.regs.rsi.toBitVec = u.l2)
    (hu3 : s.regs.rax.toBitVec = u.l3)
    (hcf : s.status.cf = b_in)
    (hmont : (T : ℤ) + (m.toNat : ℤ) * (p : ℤ) =
      2 ^ 384 * ((m.toNat : ℤ) + (u.toNat : ℤ) - (if b_in then (2 ^ 192 : ℤ) else 0)))
    (hpoly : s.dmem =⋆ LpolyAt lpoly.toBitVec ⋆ R_poly)
    (hu4_mem : s.dmem =⋆ Word64At (s.regs.rsp.toBitVec + 88#64) u.l4 ⋆ R_u4)
    (hu5_mem : s.dmem =⋆ Word64At (s.regs.rsp.toBitVec + 96#64) u.l5 ⋆ R_u5)
    (hwrite : s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆ Limbs6At s.regs.rdi.toBitVec old ⋆ R_write) :
    Eventually (step1 prog.toExecutable)
      (fun st =>
        st.pc = ra ∧
        ∃ res : Limbs6,
          res.Canonical ∧
          res.toFp = (T : Fp) * (R_inv_p : Fp) ∧
          RegLimbs st.data.regs = res ∧
          st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 ∧
          st.data.regs.rdi = s.regs.rdi ∧
          st.data.regs.rbp = s.regs.rbp ∧
          st.data.df = s.df ∧
          st.data.zmms = s.zmms ∧
          st.data.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆
            Limbs6At s.regs.rdi.toBitVec res ⋆ R_write)
      ⟨s, prog.toExecutable.addrOf k⟩ := by
  have hm0 : s.regs.r14.toBitVec = m.l0 := by rw [← hm_reg]; rfl
  have hm1 : s.regs.r15.toBitVec = m.l1 := by rw [← hm_reg]; rfl
  have hm2 : s.regs.r8.toBitVec  = m.l2 := by rw [← hm_reg]; rfl
  have hm3 : s.regs.r9.toBitVec  = m.l3 := by rw [← hm_reg]; rfl
  have hm4 : s.regs.r10.toBitVec = m.l4 := by rw [← hm_reg]; rfl
  have hm5 : s.regs.r11.toBitVec = m.l5 := by rw [← hm_reg]; rfl
  rw [show k = k + 0 from rfl]
  refine step_sbb_ri (get_step hk (by decide) rfl) ?_
  intro u3' b3' st0 hst0 hu3'; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rm (get_step hk (by decide) rfl)
    (by dsimp only [Reg64s.get64]; rw [norm_off88]; exact hu4_mem) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_sbb_ri (get_step hk (by decide) rfl) ?_
  intro u4' b4' st1 hst1 hu4'; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rm (get_step hk (by decide) rfl)
    (by dsimp only [Reg64s.get64]; rw [norm_off96]; exact hu5_mem) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_sbb_ri (get_step hk (by decide) rfl) ?_
  intro u5' b5' st2 hst2 hu5'; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_sbb_self (get_step hk (by decide) rfl) ?_
  intro st3; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_add_rr (get_step hk (by decide) rfl) ?_
  intro s0 c0 st4 hst4 hs0; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_adc_rr (get_step hk (by decide) rfl) ?_
  intro s1 c1_ st5 hst5 hs1; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_adc_rr (get_step hk (by decide) rfl) ?_
  intro s2 c2 st6 hst6 hs2; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_adc_rr (get_step hk (by decide) rfl) ?_
  intro s3 c3 st7 hst7 hs3; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_adc_rr (get_step hk (by decide) rfl) ?_
  intro s4 c4 st8 hst8 hs4; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_adc_rr (get_step hk (by decide) rfl) ?_
  intro s5 c5 st9 hst9 hs5; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_adc_ri0_bv (get_step hk (by decide) rfl) ?_
  intro st10; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rr (get_step hk (by decide) rfl) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  let acc : Limbs6 := ⟨u.l0, u.l1, u.l2, u3', u4', u5'⟩
  let sum : Limbs6 := ⟨s0, s1, s2, s3, s4, s5⟩
  have hprop : (acc.toNat : ℤ) - (if b5' then (2 ^ 384 : ℤ) else 0) =
      (u.toNat : ℤ) - (if b_in then (2 ^ 192 : ℤ) else 0) := by
    simp only [Reg64s.get64, hu3, hcf, hst0, hst1, zero_int64_toBitVec,
      BitVec.toNat_ofNat] at hu3' hu4' hu5'
    have hbi : (if b_in then (2 ^ 192 : ℤ) else 0) = 2 ^ 192 * (if b_in then (1 : ℤ) else 0) := by
      cases b_in <;> simp
    have hb5 : (if b5' then (2 ^ 384 : ℤ) else 0) = 2 ^ 384 * (if b5' then (1 : ℤ) else 0) := by
      cases b5' <;> simp
    rw [ite_pow64 b3'] at hu3'
    rw [ite_pow64 b4'] at hu4'
    rw [ite_pow64 b5'] at hu5'
    rw [hbi, hb5]
    dsimp only [Limbs6.toNat, acc]; push_cast
    linear_combination 2 ^ 192 * hu3' + 2 ^ 256 * hu4' + 2 ^ 320 * hu5'
  have hmont' : (T : ℤ) + (m.toNat : ℤ) * (p : ℤ) =
      2 ^ 384 * ((m.toNat : ℤ) + (acc.toNat : ℤ) - (if b5' then (2 ^ 384 : ℤ) else 0)) := by
    linear_combination hmont - 2 ^ 384 * hprop
  have hadd : (sum.toNat : ℤ) + (if c5 then (2 ^ 384 : ℤ) else 0) = (acc.toNat : ℤ) + (m.toNat : ℤ) := by
    apply add6_telescope
    · simpa only [Reg64s.get64, hu0, hm0] using hs0
    · simpa only [Reg64s.get64, hu1, hm1, hst4] using hs1
    · simpa only [Reg64s.get64, hu2, hm2, hst5] using hs2
    · simpa only [Reg64s.get64, UInt64.toBitVec_ofBitVec, hm3, hst6] using hs3
    · simpa only [Reg64s.get64, UInt64.toBitVec_ofBitVec, hm4, hst7] using hs4
    · simpa only [Reg64s.get64, UInt64.toBitVec_ofBitVec, hm5, hst8] using hs5
  have hacc := mont_final_accounting hT m.toNat_lt sum.toNat_lt b5' c5 hmont' hadd
  have htail : AsmB.reducePolyProg.IsInfixAt prog (k + 14) := by
    rw [← AsmB.sqrMontEpilogue_tail_eq]
    exact isInfixAt_split_drop (by decide) hk
  refine eventually_weaken _ _ _ _ ?_
    (reduce_sub_poly_general htail (s := {
      regs := { s.regs with
        rax := UInt64.ofBitVec u3', rcx := UInt64.ofBitVec u4', rdx := UInt64.ofBitVec u5',
        rbx := UInt64.ofBitVec ((if st2.cf = true then 0xffffffffffffffff#64 else 0#64) +
          BitVec.ofNat 64 st9.cf.toNat),
        r12 := UInt64.ofBitVec ((if st2.cf = true then 0xffffffffffffffff#64 else 0#64) +
          BitVec.ofNat 64 st9.cf.toNat),
        r14 := UInt64.ofBitVec s0, r15 := UInt64.ofBitVec s1, r8 := UInt64.ofBitVec s2,
        r9 := UInt64.ofBitVec s3, r10 := UInt64.ofBitVec s4, r11 := UInt64.ofBitVec s5 },
      zmms := s.zmms, status := st10, df := s.df, dmem := s.dmem })
      (sum := sum) (old := old) (c1 := c5 && !b5') (lpoly := lpoly) (ra := ra)
      (R_poly := R_poly) (R_write := R_write) hlpoly rfl
      (by simp only [hst2, hst9]; exact hacc.1)
      hacc.2.1 hpoly hwrite)
  rintro st ⟨hpc, res, hcan, hfp, hrl, hrsp, hrdi, hrbp, hdf, hzmms, hm⟩
  exact ⟨hpc, res, hcan, hfp.trans hacc.2.2, hrl, hrsp, hrdi, hrbp, hdf, hzmms, hm⟩

end P384.MontCommon
