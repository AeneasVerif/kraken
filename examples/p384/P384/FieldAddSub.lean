import P384.Asm
import P384.InstrRules

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 512

open Std.ExtHashMap
open Kraken (WellFormedLayout)
open Kraken.X64
open Kraken.X64.Stack

namespace P384.FieldAddSub

private abbrev storeRetProg : Program := Asm.mul_by_2q.tail.drop 27
private abbrev reducePolyProg : Program := Asm.mul_by_2q.tail.drop 8
private abbrev reduceLoneProg : Program := Asm.sub_fromq.tail.drop 6

private theorem add_to_drop8 : Asm.add_toq.tail.drop 8 = reducePolyProg := rfl
private theorem reducePoly_drop19 : reducePolyProg.drop 19 = storeRetProg := rfl
private theorem sub_drop18 : Asm.subq.tail.drop 18 = reduceLoneProg := rfl
private theorem reduceLone_drop13 : reduceLoneProg.drop 13 = storeRetProg := rfl

private theorem isInfixAt_split_drop {p host : List Directive} {k m : Nat} (hm : m ≤ p.length)
    (hk : p.IsInfixAt host k) : (p.drop m).IsInfixAt host (k + m) := by
  have heq : p.take m ++ p.drop m = p := List.take_append_drop m p
  rw [← heq] at hk
  have h2 := hk.append.2
  rwa [List.length_take, Nat.min_eq_left hm] at h2

private theorem sep_mp {m : DataMem} {P Q : DataMem → Prop} (heq : P = Q) (h : P m) : Q m :=
  heq ▸ h

private theorem limbs6_p0 {m : DataMem} {a : BitVec 64} {x : Limbs6} {R : DataMem → Prop}
    (h : m =⋆ Limbs6At a x ⋆ R) :
    m =⋆ Word64At a x.l0 ⋆ (Word64At (a + 8#64) x.l1 ⋆ Word64At (a + 16#64) x.l2 ⋆
      Word64At (a + 24#64) x.l3 ⋆ Word64At (a + 32#64) x.l4 ⋆ Word64At (a + 40#64) x.l5 ⋆ R) :=
  sep_mp (by dsimp only [Limbs6At]; ac_rfl) h

private theorem limbs6_p1 {m : DataMem} {a : BitVec 64} {x : Limbs6} {R : DataMem → Prop}
    (h : m =⋆ Limbs6At a x ⋆ R) :
    m =⋆ Word64At (a + 8#64) x.l1 ⋆ (Word64At a x.l0 ⋆ Word64At (a + 16#64) x.l2 ⋆
      Word64At (a + 24#64) x.l3 ⋆ Word64At (a + 32#64) x.l4 ⋆ Word64At (a + 40#64) x.l5 ⋆ R) :=
  sep_mp (by dsimp only [Limbs6At]; ac_rfl) h

private theorem limbs6_p2 {m : DataMem} {a : BitVec 64} {x : Limbs6} {R : DataMem → Prop}
    (h : m =⋆ Limbs6At a x ⋆ R) :
    m =⋆ Word64At (a + 16#64) x.l2 ⋆ (Word64At a x.l0 ⋆ Word64At (a + 8#64) x.l1 ⋆
      Word64At (a + 24#64) x.l3 ⋆ Word64At (a + 32#64) x.l4 ⋆ Word64At (a + 40#64) x.l5 ⋆ R) :=
  sep_mp (by dsimp only [Limbs6At]; ac_rfl) h

private theorem limbs6_p3 {m : DataMem} {a : BitVec 64} {x : Limbs6} {R : DataMem → Prop}
    (h : m =⋆ Limbs6At a x ⋆ R) :
    m =⋆ Word64At (a + 24#64) x.l3 ⋆ (Word64At a x.l0 ⋆ Word64At (a + 8#64) x.l1 ⋆
      Word64At (a + 16#64) x.l2 ⋆ Word64At (a + 32#64) x.l4 ⋆ Word64At (a + 40#64) x.l5 ⋆ R) :=
  sep_mp (by dsimp only [Limbs6At]; ac_rfl) h

private theorem limbs6_p4 {m : DataMem} {a : BitVec 64} {x : Limbs6} {R : DataMem → Prop}
    (h : m =⋆ Limbs6At a x ⋆ R) :
    m =⋆ Word64At (a + 32#64) x.l4 ⋆ (Word64At a x.l0 ⋆ Word64At (a + 8#64) x.l1 ⋆
      Word64At (a + 16#64) x.l2 ⋆ Word64At (a + 24#64) x.l3 ⋆ Word64At (a + 40#64) x.l5 ⋆ R) :=
  sep_mp (by dsimp only [Limbs6At]; ac_rfl) h

private theorem limbs6_p5 {m : DataMem} {a : BitVec 64} {x : Limbs6} {R : DataMem → Prop}
    (h : m =⋆ Limbs6At a x ⋆ R) :
    m =⋆ Word64At (a + 40#64) x.l5 ⋆ (Word64At a x.l0 ⋆ Word64At (a + 8#64) x.l1 ⋆
      Word64At (a + 16#64) x.l2 ⋆ Word64At (a + 24#64) x.l3 ⋆ Word64At (a + 32#64) x.l4 ⋆ R) :=
  sep_mp (by dsimp only [Limbs6At]; ac_rfl) h

private theorem and_mask64 (v : BitVec 64) (b : Bool) :
    v &&& (if b then 0xffffffffffffffff#64 else 0#64) = if b then v else 0#64 := by
  cases b
  · simp
  · rw [ite_eq_left rfl, ite_eq_left rfl, show (0xffffffffffffffff#64) = BitVec.allOnes 64 from rfl]
    exact BitVec.and_allOnes

private theorem mask64_and (v : BitVec 64) (b : Bool) :
    (if b then 0xffffffffffffffff#64 else 0#64) &&& v = if b then v else 0#64 := by
  rw [BitVec.and_comm]
  exact and_mask64 v b

private theorem neg_int64_toBitVec : (-1 : Int64).toBitVec = 0xffffffffffffffff#64 := rfl

private theorem norm_off0 (x : BitVec 64) : x + (0 : Int64).toBitVec = x := by simp
private theorem norm_off8 (x : BitVec 64) : x + (8 : Int64).toBitVec = x + 8#64 := rfl
private theorem norm_off16 (x : BitVec 64) : x + (16 : Int64).toBitVec = x + 16#64 := rfl
private theorem norm_off24 (x : BitVec 64) : x + (24 : Int64).toBitVec = x + 24#64 := rfl
private theorem norm_off32 (x : BitVec 64) : x + (32 : Int64).toBitVec = x + 32#64 := rfl
private theorem norm_off40 (x : BitVec 64) : x + (40 : Int64).toBitVec = x + 40#64 := rfl

private theorem word64_to_owned {m : DataMem} {a v : BitVec 64} {R : DataMem → Prop}
    (h : m =⋆ Word64At a v ⋆ R) : m =⋆ Owned 8 a ⋆ R :=
  Owned.intro h (Int.toBytes_length 8 v.toInt)

private theorem retcell_to_owned {m : DataMem} {ra : Int64} {a : BitVec 64} {R : DataMem → Prop}
    (h : m =⋆ RetCell ra a ⋆ R) : m =⋆ Owned 8 a ⋆ R :=
  Owned.intro h (Int.toBytes_length 8 ra.toBitVec.toInt)

private theorem store6_rdi {prog : Program} [WellFormedLayout prog] {k : Nat} {r0 r1 r2 r3 r4 r5 : Reg64}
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

private theorem store_reglimbs_and_ret {prog : Program} [WellFormedLayout prog] {k : Nat}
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
    (List.IsInfixAt.getElem?_eq hk (by decide) rfl) (List.IsInfixAt.getElem?_eq hk (by decide) rfl) (List.IsInfixAt.getElem?_eq hk (by decide) rfl)
    (List.IsInfixAt.getElem?_eq hk (by decide) rfl) (List.IsInfixAt.getElem?_eq hk (by decide) rfl) (List.IsInfixAt.getElem?_eq hk (by decide) rfl)
    (F := RetCell ra s.regs.rsp.toBitVec ⋆ R) (sep_mp (by ac_rfl) hmem) ?_
  intro m5 hm5
  refine step_ret (List.IsInfixAt.getElem?_eq hk (by decide) rfl) (ra := ra)
    (R := Limbs6At s.regs.rdi.toBitVec (RegLimbs s.regs) ⋆ R)
    (sep_mp (by dsimp only [RetCell, Word64At, RegLimbs, Reg64s.get64]; ac_rfl) hm5) ?_
  exact ⟨rfl, rfl, rfl, rfl, sep_mp (by dsimp only [RegLimbs, Reg64s.get64]; ac_rfl) hm5⟩

private theorem reduce_sub_poly_and_ret {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : reducePolyProg.IsInfixAt prog k)
    {s : MachineData} {a b sum old : Limbs6} {c1 : Bool}
    {lpoly ra : Int64} {R_poly R_write : DataMem → Prop}
    (hlpoly : prog.toExecutable.labels.label? ".Lpoly" = some lpoly)
    (ha : a.Canonical) (hb : b.Canonical)
    (hreg : RegLimbs s.regs = sum)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 c1.toNat)
    (hsum : (sum.toNat : ℤ) + (if c1 then (2 ^ 384 : ℤ) else 0) = (a.toNat : ℤ) + (b.toNat : ℤ))
    (hpoly : s.dmem =⋆ LpolyAt lpoly.toBitVec ⋆ R_poly)
    (hwrite : s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆ Limbs6At s.regs.rdi.toBitVec old ⋆ R_write) :
    Eventually (step1 prog.toExecutable)
      (fun st =>
        st.pc = ra ∧
        ∃ res : Limbs6,
          res.Canonical ∧
          res.toFp = a.toFp + b.toFp ∧
          res.toFpMont = a.toFpMont + b.toFpMont ∧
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
  refine step_mov_rr (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_sub_r_rip (List.IsInfixAt.getElem?_eq hk (by decide) rfl) hlpoly
    (by rw [norm_off0]; exact limbs6_p0 hpoly) ?_
  intro t0 b0 st0 hst0 ht0; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rr (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_sbb_r_rip (List.IsInfixAt.getElem?_eq hk (by decide) rfl) hlpoly
    (by rw [norm_off8]; exact limbs6_p1 hpoly) ?_
  intro t1 b1 st1 hst1 ht1; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rr (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_sbb_r_rip (List.IsInfixAt.getElem?_eq hk (by decide) rfl) hlpoly
    (by rw [norm_off16]; exact limbs6_p2 hpoly) ?_
  intro t2 b2 st2 hst2 ht2; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rr (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_sbb_ri (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_
  intro t3 b3 st3 hst3 ht3; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rr (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_sbb_ri (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_
  intro t4 b4 st4 hst4 ht4; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rr (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_sbb_ri (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_
  intro t5 b5 st5 hst5 ht5; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_sbb_bit_zero (List.IsInfixAt.getElem?_eq hk (by decide) rfl) (c1 := c1) (by
    dsimp only [Reg64s.get64, Reg64s.set64]; exact hr12) ?_
  intro r12' st6 hst6; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_cmovc_rr (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_cmovc_rr (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_cmovc_rr (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_cmovc_rr (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_cmovc_rr (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_cmovc_rr (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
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
  have hsub7 : (t.toNat : ℤ) - (if c2 then (2 ^ 384 : ℤ) else 0) =
      (sum.toNat : ℤ) + (if c1 then (2 ^ 384 : ℤ) else 0) - (p : ℤ) :=
    sub7_of_sub6 hsub6 (by unfold Limbs6.Canonical at ha hb; omega)
  have hspec := add_cond_sub_int ha hb sum.toNat_lt t.toNat_lt c1 c2 hsum hsub7
  have hres_nat : res.toNat = if c2 then sum.toNat else t.toNat := by
    dsimp only [res]; split_ifs <;> rfl
  have hcan : res.Canonical := by unfold Limbs6.Canonical; rw [hres_nat]; exact hspec.1
  have hfp : res.toFp = a.toFp + b.toFp := by unfold Limbs6.toFp; rw [hres_nat]; exact hspec.2
  have hreg_pre : RegLimbs
      { s.regs with
        rax := UInt64.ofBitVec s.regs.r14.toBitVec,
        rcx := UInt64.ofBitVec s.regs.r15.toBitVec,
        rdx := UInt64.ofBitVec s.regs.r8.toBitVec,
        rbx := UInt64.ofBitVec s.regs.r9.toBitVec,
        rsi := UInt64.ofBitVec s.regs.r10.toBitVec,
        r13 := UInt64.ofBitVec s.regs.r11.toBitVec,
        r12 := UInt64.ofBitVec r12',
        r14 := UInt64.ofBitVec (if st6.cf = true then s.regs.r14.toBitVec else t0),
        r15 := UInt64.ofBitVec (if st6.cf = true then s.regs.r15.toBitVec else t1),
        r8  := UInt64.ofBitVec (if st6.cf = true then s.regs.r8.toBitVec  else t2),
        r9  := UInt64.ofBitVec (if st6.cf = true then s.regs.r9.toBitVec  else t3),
        r10 := UInt64.ofBitVec (if st6.cf = true then s.regs.r10.toBitVec else t4),
        r11 := UInt64.ofBitVec (if st6.cf = true then s.regs.r11.toBitVec else t5) } = res := by
    dsimp only [RegLimbs, UInt64.toBitVec_ofBitVec, res, t, c2]
    rw [hst6, hst5, hs0, hs1, hs2, hs3, hs4, hs5]
    cases c1 <;> cases b5 <;> rfl
  refine ⟨res, hcan, hfp, Limbs6.toFpMont_eq_add hfp, ?_, ?_, ?_, ?_, hdf, hzmms, ?_⟩
  · rw [hregs]
    simpa only [RegLimbs, Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec] using hreg_pre
  · rw [hregs]; rfl
  · rw [hregs]; rfl
  · rw [hregs]; rfl
  · rwa [hreg_pre] at hm

private theorem reduce_sub_lone_and_ret {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : reduceLoneProg.IsInfixAt prog k)
    {s : MachineData} {a b diff old : Limbs6} {borrow1 : Bool}
    {llone ra : Int64} {R_lone R_write : DataMem → Prop}
    (hllone : prog.toExecutable.labels.label? ".LONE_mont" = some llone)
    (ha : a.Canonical) (hb : b.Canonical)
    (hreg : RegLimbs s.regs = diff)
    (hcf : s.status.cf = borrow1)
    (hdiff : (diff.toNat : ℤ) - (if borrow1 then (2 ^ 384 : ℤ) else 0) = (a.toNat : ℤ) - (b.toNat : ℤ))
    (hlone : s.dmem =⋆ LONE_montAt llone.toBitVec ⋆ R_lone)
    (hwrite : s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆ Limbs6At s.regs.rdi.toBitVec old ⋆ R_write) :
    Eventually (step1 prog.toExecutable)
      (fun st =>
        st.pc = ra ∧
        ∃ res : Limbs6,
          res.Canonical ∧
          res.toFp = a.toFp - b.toFp ∧
          res.toFpMont = a.toFpMont - b.toFpMont ∧
          RegLimbs st.data.regs = res ∧
          st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 ∧
          st.data.regs.rbx = s.regs.rbx ∧
          st.data.regs.rbp = s.regs.rbp ∧
          st.data.regs.rsi = s.regs.rsi ∧
          st.data.regs.rdi = s.regs.rdi ∧
          st.data.regs.r13 = s.regs.r13 ∧
          st.data.df = s.df ∧
          st.data.zmms = s.zmms ∧
          st.data.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆
            Limbs6At s.regs.rdi.toBitVec res ⋆ R_write)
      ⟨s, prog.toExecutable.addrOf k⟩ := by
  have hd0 : s.regs.r14.toBitVec = diff.l0 := by rw [← hreg]; rfl
  have hd1 : s.regs.r15.toBitVec = diff.l1 := by rw [← hreg]; rfl
  have hd2 : s.regs.r8.toBitVec  = diff.l2 := by rw [← hreg]; rfl
  have hd3 : s.regs.r9.toBitVec  = diff.l3 := by rw [← hreg]; rfl
  have hd4 : s.regs.r10.toBitVec = diff.l4 := by rw [← hreg]; rfl
  have hd5 : s.regs.r11.toBitVec = diff.l5 := by rw [← hreg]; rfl
  rw [show k = k + 0 from rfl]
  refine step_sbb_self (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_
  intro _; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rr (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_and_r_rip (List.IsInfixAt.getElem?_eq hk (by decide) rfl) hllone
    (by rw [norm_off0]; exact limbs6_p0 hlone) ?_
  intro _; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rr (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_and_r_rip (List.IsInfixAt.getElem?_eq hk (by decide) rfl) hllone
    (by rw [norm_off8]; exact limbs6_p1 hlone) ?_
  intro _; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rr (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_and_r_rip (List.IsInfixAt.getElem?_eq hk (by decide) rfl) hllone
    (by rw [norm_off16]; exact limbs6_p2 hlone) ?_
  intro _; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_sub_rr (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_
  intro r0 q0 st0 hst0 hr0; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_sbb_rr (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_
  intro r1 q1 st1 hst1 hr1; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_sbb_rr (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_
  intro r2 q2 st2 hst2 hr2; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_sbb_ri (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_
  intro r3 q3 st3 hst3 hr3; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_sbb_ri (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_
  intro r4 q4 st4 hst4 hr4; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_sbb_ri (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_
  intro r5 q5 st5 hst5 hr5; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  have htail : storeRetProg.IsInfixAt prog (k + 13) := by
    rw [← reduceLone_drop13]
    exact isInfixAt_split_drop (by decide) hk
  refine eventually_weaken _ _ _ _ ?_ (store_reglimbs_and_ret htail (ra := ra) (old := old)
    (R := R_write) (by simpa only [Reg64s.set64] using hwrite))
  rintro st ⟨hpc, hregs, hdf, hzmms, hm⟩
  refine ⟨hpc, ?_⟩
  let res : Limbs6 := ⟨r0, r1, r2, r3, r4, r5⟩
  let maskC : Limbs6 := if borrow1 then Limbs6.LONE_mont else Limbs6.zero
  have hmaskC_nat : (maskC.toNat : ℤ) = if borrow1 then (C : ℤ) else 0 := by
    cases borrow1 <;> simp [maskC, Limbs6.LONE_mont_toNat, Limbs6.zero_toNat]
  have hsub2 : (res.toNat : ℤ) - (if q5 then (2 ^ 384 : ℤ) else 0) =
      (diff.toNat : ℤ) - (if borrow1 then (C : ℤ) else 0) := by
    rw [← hmaskC_nat]
    apply sub6_telescope
    · simp only [Reg64s.get64, hd0, hcf, and_mask64] at hr0
      cases borrow1 <;> simpa [maskC, Limbs6.zero] using hr0
    · simp only [Reg64s.get64, hd1, hcf, hst0, and_mask64] at hr1
      cases borrow1 <;> simpa [maskC, Limbs6.zero] using hr1
    · simp only [Reg64s.get64, hd2, hcf, hst1, and_mask64] at hr2
      cases borrow1 <;> simpa [maskC, Limbs6.zero] using hr2
    · simp only [Reg64s.get64, hd3, hst2] at hr3
      cases borrow1 <;> simpa [maskC, Limbs6.LONE_mont, Limbs6.zero] using hr3
    · simp only [Reg64s.get64, hd4, hst3] at hr4
      cases borrow1 <;> simpa [maskC, Limbs6.LONE_mont, Limbs6.zero] using hr4
    · simp only [Reg64s.get64, hd5, hst4] at hr5
      cases borrow1 <;> simpa [maskC, Limbs6.LONE_mont, Limbs6.zero] using hr5
  have hspec := sub_masked_C_int ha hb diff.toNat_lt res.toNat_lt borrow1 q5 hdiff hsub2
  refine ⟨res, hspec.1, hspec.2, Limbs6.toFpMont_eq_sub hspec.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hdf, hzmms, ?_⟩
  · rw [hregs]; rfl
  · rw [hregs]; rfl
  · rw [hregs]; rfl
  · rw [hregs]; rfl
  · rw [hregs]; rfl
  · rw [hregs]; rfl
  · rw [hregs]; rfl
  · simpa only [RegLimbs, Reg64s.set64, UInt64.toBitVec_ofBitVec] using hm

private theorem mul_by_2_body_spec {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : Asm.mul_by_2q.tail.IsInfixAt prog k)
    {t : MachineData} {a old : Limbs6} {lpoly ra : Int64} {R : DataMem → Prop}
    (hlpoly : prog.toExecutable.labels.label? ".Lpoly" = some lpoly)
    (ha : a.Canonical)
    (hreg : RegLimbs t.regs = a)
    (hmem : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ LpolyAt lpoly.toBitVec ⋆
      Limbs6At t.regs.rdi.toBitVec old ⋆ R) :
    Eventually (step1 prog.toExecutable)
      (fun st =>
        st.pc = ra ∧
        ∃ res : Limbs6,
          res.Canonical ∧
          res.toFp = 2 * a.toFp ∧
          res.toFpMont = 2 * a.toFpMont ∧
          RegLimbs st.data.regs = res ∧
          st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧
          st.data.regs.rdi = t.regs.rdi ∧
          st.data.regs.rbp = t.regs.rbp ∧
          st.data.df = t.df ∧
          st.data.zmms = t.zmms ∧
          st.data.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ LpolyAt lpoly.toBitVec ⋆
            Limbs6At t.regs.rdi.toBitVec res ⋆ R)
      ⟨t, prog.toExecutable.addrOf k⟩ := by
  have ha0 : t.regs.r14.toBitVec = a.l0 := by rw [← hreg]; rfl
  have ha1 : t.regs.r15.toBitVec = a.l1 := by rw [← hreg]; rfl
  have ha2 : t.regs.r8.toBitVec  = a.l2 := by rw [← hreg]; rfl
  have ha3 : t.regs.r9.toBitVec  = a.l3 := by rw [← hreg]; rfl
  have ha4 : t.regs.r10.toBitVec = a.l4 := by rw [← hreg]; rfl
  have ha5 : t.regs.r11.toBitVec = a.l5 := by rw [← hreg]; rfl
  rw [show k = k + 0 from rfl]
  refine step_xor_self (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_
  intro _ _; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_add_rr (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_
  intro s0 c0 st0 hst0 hs0; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_adc_rr (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_
  intro s1 c1 st1 hst1 hs1; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_adc_rr (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_
  intro s2 c2 st2 hst2 hs2; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_adc_rr (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_
  intro s3 c3 st3 hst3 hs3; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_adc_rr (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_
  intro s4 c4 st4 hst4 hs4; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_adc_rr (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_
  intro s5 c5 st5 hst5 hs5; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_adc_r_zero_of_zero (List.IsInfixAt.getElem?_eq hk (by decide) rfl) rfl ?_
  intro _; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  let sum : Limbs6 := ⟨s0, s1, s2, s3, s4, s5⟩
  have hsum : (sum.toNat : ℤ) + (if c5 then (2 ^ 384 : ℤ) else 0) = (a.toNat : ℤ) + (a.toNat : ℤ) := by
    apply add6_telescope
    · simpa only [Reg64s.get64, Reg64s.set64, ha0] using hs0
    · simpa only [Reg64s.get64, Reg64s.set64, ha1, hst0] using hs1
    · simpa only [Reg64s.get64, Reg64s.set64, ha2, hst1] using hs2
    · simpa only [Reg64s.get64, Reg64s.set64, ha3, hst2] using hs3
    · simpa only [Reg64s.get64, Reg64s.set64, ha4, hst3] using hs4
    · simpa only [Reg64s.get64, Reg64s.set64, ha5, hst4] using hs5
  have htail : reducePolyProg.IsInfixAt prog (k + 8) := isInfixAt_split_drop (by decide) hk
  refine eventually_weaken _ _ _ _ ?_ (reduce_sub_poly_and_ret htail hlpoly ha ha (sum := sum)
    (c1 := c5) (old := old) (ra := ra)
    (R_poly := RetCell ra t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R)
    (R_write := LpolyAt lpoly.toBitVec ⋆ R)
    rfl (by simp [hst5]) hsum
    (sep_mp (by ac_rfl) hmem)
    (by dsimp only [Reg64s.set64]; exact sep_mp (by ac_rfl) hmem))
  rintro st ⟨hpc, res, hcan, hfp, hmont, hreg', hrsp, hrdi, hrbp, hdf, hzmms, hm⟩
  refine ⟨hpc, res, hcan, by rw [hfp, two_mul], by rw [hmont, two_mul], hreg', hrsp, hrdi, hrbp, hdf, hzmms, ?_⟩
  dsimp only [Reg64s.set64] at hm
  exact sep_mp (by ac_rfl) hm

theorem mul_by_2q_spec {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : Asm.mul_by_2q.IsInfixAt prog k)
    (a old : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hlpoly : prog.toExecutable.labels.label? ".Lpoly" = some lpoly) :
    CallSpec prog "__ecp_nistz384_mul_by_2q" ra
      (fun t => a.Canonical ∧ RegLimbs t.regs = a ∧
        t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ LpolyAt lpoly.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = 2 * a.toFp ∧ res.toFpMont = 2 * a.toFpMont ∧
        RegLimbs st.regs = res ∧
        st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧
        st.regs.rdi = t.regs.rdi ∧ st.regs.rbp = t.regs.rbp ∧
        st.df = t.df ∧ st.zmms = t.zmms ∧
        st.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ LpolyAt lpoly.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec res ⋆ R)
      (Kraken.Program.mem_labels_of_infix hk (by decide) rfl) := by
  refine Kraken.CallSpec.of_infix hk (by decide) rfl ?_
  rintro t ⟨ha, hreg, hmem⟩
  rw [Asm.mul_by_2q_eq] at hk
  exact step_label_infix hk fun hbody => mul_by_2_body_spec hbody hlpoly ha hreg hmem

theorem mul_by_2x_spec {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : Asm.mul_by_2x.IsInfixAt prog k)
    (a old : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hlpoly : prog.toExecutable.labels.label? ".Lpoly" = some lpoly) :
    CallSpec prog "__ecp_nistz384_mul_by_2x" ra
      (fun t => a.Canonical ∧ RegLimbs t.regs = a ∧
        t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ LpolyAt lpoly.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = 2 * a.toFp ∧ res.toFpMont = 2 * a.toFpMont ∧
        RegLimbs st.regs = res ∧
        st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧
        st.regs.rdi = t.regs.rdi ∧ st.regs.rbp = t.regs.rbp ∧
        st.df = t.df ∧ st.zmms = t.zmms ∧
        st.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ LpolyAt lpoly.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec res ⋆ R)
      (Kraken.Program.mem_labels_of_infix hk (by decide) rfl) := by
  refine Kraken.CallSpec.of_infix hk (by decide) rfl ?_
  rintro t ⟨ha, hreg, hmem⟩
  rw [Asm.mul_by_2x_eq] at hk
  exact step_label_infix hk fun hbody => mul_by_2_body_spec hbody hlpoly ha hreg hmem

private theorem add_to_body_spec {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : Asm.add_toq.tail.IsInfixAt prog k)
    {t : MachineData} {a b old : Limbs6} {lpoly ra : Int64}
    {R_poly R_b R_write : DataMem → Prop}
    (hlpoly : prog.toExecutable.labels.label? ".Lpoly" = some lpoly)
    (ha : a.Canonical) (hb : b.Canonical)
    (hreg : RegLimbs t.regs = a)
    (hpoly : t.dmem =⋆ LpolyAt lpoly.toBitVec ⋆ R_poly)
    (hmem_b : t.dmem =⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ R_b)
    (hwrite : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R_write) :
    Eventually (step1 prog.toExecutable)
      (fun st =>
        st.pc = ra ∧
        ∃ res : Limbs6,
          res.Canonical ∧
          res.toFp = a.toFp + b.toFp ∧
          res.toFpMont = a.toFpMont + b.toFpMont ∧
          RegLimbs st.data.regs = res ∧
          st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧
          st.data.regs.rdi = t.regs.rdi ∧
          st.data.regs.rbp = t.regs.rbp ∧
          st.data.df = t.df ∧
          st.data.zmms = t.zmms ∧
          st.data.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
            Limbs6At t.regs.rdi.toBitVec res ⋆ R_write)
      ⟨t, prog.toExecutable.addrOf k⟩ := by
  have ha0 : t.regs.r14.toBitVec = a.l0 := by rw [← hreg]; rfl
  have ha1 : t.regs.r15.toBitVec = a.l1 := by rw [← hreg]; rfl
  have ha2 : t.regs.r8.toBitVec  = a.l2 := by rw [← hreg]; rfl
  have ha3 : t.regs.r9.toBitVec  = a.l3 := by rw [← hreg]; rfl
  have ha4 : t.regs.r10.toBitVec = a.l4 := by rw [← hreg]; rfl
  have ha5 : t.regs.r11.toBitVec = a.l5 := by rw [← hreg]; rfl
  rw [show k = k + 0 from rfl]
  refine step_xor_self (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_
  intro _ _; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_add_rm (List.IsInfixAt.getElem?_eq hk (by decide) rfl)
    (by dsimp only [Reg64s.get64, Reg64s.set64]; rw [norm_off0]; exact limbs6_p0 hmem_b) ?_
  intro s0 c0 st0 hst0 hs0; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_adc_rm (List.IsInfixAt.getElem?_eq hk (by decide) rfl)
    (by dsimp only [Reg64s.get64, Reg64s.set64]; rw [norm_off8]; exact limbs6_p1 hmem_b) ?_
  intro s1 c1 st1 hst1 hs1; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_adc_rm (List.IsInfixAt.getElem?_eq hk (by decide) rfl)
    (by dsimp only [Reg64s.get64, Reg64s.set64]; rw [norm_off16]; exact limbs6_p2 hmem_b) ?_
  intro s2 c2 st2 hst2 hs2; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_adc_rm (List.IsInfixAt.getElem?_eq hk (by decide) rfl)
    (by dsimp only [Reg64s.get64, Reg64s.set64]; rw [norm_off24]; exact limbs6_p3 hmem_b) ?_
  intro s3 c3 st3 hst3 hs3; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_adc_rm (List.IsInfixAt.getElem?_eq hk (by decide) rfl)
    (by dsimp only [Reg64s.get64, Reg64s.set64]; rw [norm_off32]; exact limbs6_p4 hmem_b) ?_
  intro s4 c4 st4 hst4 hs4; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_adc_rm (List.IsInfixAt.getElem?_eq hk (by decide) rfl)
    (by dsimp only [Reg64s.get64, Reg64s.set64]; rw [norm_off40]; exact limbs6_p5 hmem_b) ?_
  intro s5 c5 st5 hst5 hs5; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_adc_r_zero_of_zero (List.IsInfixAt.getElem?_eq hk (by decide) rfl) rfl ?_
  intro st6; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  let sum : Limbs6 := ⟨s0, s1, s2, s3, s4, s5⟩
  have hsum : (sum.toNat : ℤ) + (if c5 then (2 ^ 384 : ℤ) else 0) = (a.toNat : ℤ) + (b.toNat : ℤ) := by
    apply add6_telescope
    · simpa only [Reg64s.get64, Reg64s.set64, ha0] using hs0
    · simpa only [Reg64s.get64, Reg64s.set64, ha1, hst0] using hs1
    · simpa only [Reg64s.get64, Reg64s.set64, ha2, hst1] using hs2
    · simpa only [Reg64s.get64, Reg64s.set64, ha3, hst2] using hs3
    · simpa only [Reg64s.get64, Reg64s.set64, ha4, hst3] using hs4
    · simpa only [Reg64s.get64, Reg64s.set64, ha5, hst4] using hs5
  have htail : reducePolyProg.IsInfixAt prog (k + 8) := by
    rw [← add_to_drop8]; exact isInfixAt_split_drop (by decide) hk
  exact reduce_sub_poly_and_ret htail hlpoly ha hb
    (s := { t with
      regs := { t.regs with
        r8 := ⟨s2⟩, r9 := ⟨s3⟩, r10 := ⟨s4⟩, r11 := ⟨s5⟩,
        r12 := ⟨BitVec.ofNat 64 st5.cf.toNat⟩, r14 := ⟨s0⟩, r15 := ⟨s1⟩ },
      status := st6 })
    (sum := sum) (c1 := c5) (old := old) (ra := ra)
    (R_poly := R_poly) (R_write := R_write)
    rfl (by simp [hst5]) hsum hpoly hwrite

theorem add_toq_spec {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : Asm.add_toq.IsInfixAt prog k)
    (a b old : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hlpoly : prog.toExecutable.labels.label? ".Lpoly" = some lpoly) :
    CallSpec prog "__ecp_nistz384_add_toq" ra
      (fun t => a.Canonical ∧ b.Canonical ∧ RegLimbs t.regs = a ∧
        t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ LpolyAt lpoly.toBitVec ⋆
          Limbs6At t.regs.rbp.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = a.toFp + b.toFp ∧ res.toFpMont = a.toFpMont + b.toFpMont ∧
        RegLimbs st.regs = res ∧
        st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧
        st.regs.rdi = t.regs.rdi ∧ st.regs.rbp = t.regs.rbp ∧
        st.df = t.df ∧ st.zmms = t.zmms ∧
        st.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ LpolyAt lpoly.toBitVec ⋆
          Limbs6At t.regs.rbp.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R)
      (Kraken.Program.mem_labels_of_infix hk (by decide) rfl) := by
  refine Kraken.CallSpec.of_infix hk (by decide) rfl ?_
  rintro t ⟨ha, hb, hreg, hmem⟩
  rw [Asm.add_toq_eq] at hk
  refine step_label_infix hk fun hbody => ?_
  refine eventually_weaken _ _ _ _ ?_
    (add_to_body_spec hbody hlpoly ha hb hreg (old := old) (ra := ra)
      (R_poly := RetCell ra t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (R_b := RetCell ra t.regs.rsp.toBitVec ⋆ LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (R_write := LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ R)
      (sep_mp (by ac_rfl) hmem) (sep_mp (by ac_rfl) hmem) (sep_mp (by ac_rfl) hmem))
  rintro st ⟨hpc, res, hcan, hfp, hmont, hreg', hrsp, hrdi, hrbp, hdf, hzmms, hm⟩
  exact ⟨hpc, res, hcan, hfp, hmont, hreg', hrsp, hrdi, hrbp, hdf, hzmms, sep_mp (by ac_rfl) hm⟩

theorem add_toq_inplace_spec {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : Asm.add_toq.IsInfixAt prog k)
    (a b : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hlpoly : prog.toExecutable.labels.label? ".Lpoly" = some lpoly) :
    CallSpec prog "__ecp_nistz384_add_toq" ra
      (fun t => a.Canonical ∧ b.Canonical ∧ RegLimbs t.regs = a ∧
        t.regs.rdi = t.regs.rbp ∧
        t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ LpolyAt lpoly.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec b ⋆ R)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = a.toFp + b.toFp ∧ res.toFpMont = a.toFpMont + b.toFpMont ∧
        RegLimbs st.regs = res ∧
        st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧
        st.regs.rdi = t.regs.rdi ∧ st.regs.rbp = t.regs.rbp ∧
        st.df = t.df ∧ st.zmms = t.zmms ∧
        st.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ LpolyAt lpoly.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec res ⋆ R)
      (Kraken.Program.mem_labels_of_infix hk (by decide) rfl) := by
  refine Kraken.CallSpec.of_infix hk (by decide) rfl ?_
  rintro t ⟨ha, hb, hreg, heq, hmem⟩
  rw [Asm.add_toq_eq] at hk
  refine step_label_infix hk fun hbody => ?_
  refine eventually_weaken _ _ _ _ ?_
    (add_to_body_spec hbody hlpoly ha hb hreg (old := b) (ra := ra)
      (R_poly := RetCell ra t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec b ⋆ R)
      (R_b := RetCell ra t.regs.rsp.toBitVec ⋆ LpolyAt lpoly.toBitVec ⋆ R)
      (R_write := LpolyAt lpoly.toBitVec ⋆ R)
      (sep_mp (by ac_rfl) hmem) (by rw [← heq]; exact sep_mp (by ac_rfl) hmem) (sep_mp (by ac_rfl) hmem))
  rintro st ⟨hpc, res, hcan, hfp, hmont, hreg', hrsp, hrdi, hrbp, hdf, hzmms, hm⟩
  exact ⟨hpc, res, hcan, hfp, hmont, hreg', hrsp, hrdi, hrbp, hdf, hzmms, sep_mp (by ac_rfl) hm⟩

theorem add_tox_spec {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : Asm.add_tox.IsInfixAt prog k)
    (a b old : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hlpoly : prog.toExecutable.labels.label? ".Lpoly" = some lpoly) :
    CallSpec prog "__ecp_nistz384_add_tox" ra
      (fun t => a.Canonical ∧ b.Canonical ∧ RegLimbs t.regs = a ∧
        t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ LpolyAt lpoly.toBitVec ⋆
          Limbs6At t.regs.rbp.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = a.toFp + b.toFp ∧ res.toFpMont = a.toFpMont + b.toFpMont ∧
        RegLimbs st.regs = res ∧
        st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧
        st.regs.rdi = t.regs.rdi ∧ st.regs.rbp = t.regs.rbp ∧
        st.df = t.df ∧ st.zmms = t.zmms ∧
        st.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ LpolyAt lpoly.toBitVec ⋆
          Limbs6At t.regs.rbp.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R)
      (Kraken.Program.mem_labels_of_infix hk (by decide) rfl) := by
  refine Kraken.CallSpec.of_infix hk (by decide) rfl ?_
  rintro t ⟨ha, hb, hreg, hmem⟩
  rw [Asm.add_tox_eq] at hk
  refine step_label_infix hk fun hbody => ?_
  refine eventually_weaken _ _ _ _ ?_
    (add_to_body_spec hbody hlpoly ha hb hreg (old := old) (ra := ra)
      (R_poly := RetCell ra t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (R_b := RetCell ra t.regs.rsp.toBitVec ⋆ LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (R_write := LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ R)
      (sep_mp (by ac_rfl) hmem) (sep_mp (by ac_rfl) hmem) (sep_mp (by ac_rfl) hmem))
  rintro st ⟨hpc, res, hcan, hfp, hmont, hreg', hrsp, hrdi, hrbp, hdf, hzmms, hm⟩
  exact ⟨hpc, res, hcan, hfp, hmont, hreg', hrsp, hrdi, hrbp, hdf, hzmms, sep_mp (by ac_rfl) hm⟩

theorem add_tox_inplace_spec {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : Asm.add_tox.IsInfixAt prog k)
    (a b : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hlpoly : prog.toExecutable.labels.label? ".Lpoly" = some lpoly) :
    CallSpec prog "__ecp_nistz384_add_tox" ra
      (fun t => a.Canonical ∧ b.Canonical ∧ RegLimbs t.regs = a ∧
        t.regs.rdi = t.regs.rbp ∧
        t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ LpolyAt lpoly.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec b ⋆ R)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = a.toFp + b.toFp ∧ res.toFpMont = a.toFpMont + b.toFpMont ∧
        RegLimbs st.regs = res ∧
        st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧
        st.regs.rdi = t.regs.rdi ∧ st.regs.rbp = t.regs.rbp ∧
        st.df = t.df ∧ st.zmms = t.zmms ∧
        st.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ LpolyAt lpoly.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec res ⋆ R)
      (Kraken.Program.mem_labels_of_infix hk (by decide) rfl) := by
  refine Kraken.CallSpec.of_infix hk (by decide) rfl ?_
  rintro t ⟨ha, hb, hreg, heq, hmem⟩
  rw [Asm.add_tox_eq] at hk
  refine step_label_infix hk fun hbody => ?_
  refine eventually_weaken _ _ _ _ ?_
    (add_to_body_spec hbody hlpoly ha hb hreg (old := b) (ra := ra)
      (R_poly := RetCell ra t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec b ⋆ R)
      (R_b := RetCell ra t.regs.rsp.toBitVec ⋆ LpolyAt lpoly.toBitVec ⋆ R)
      (R_write := LpolyAt lpoly.toBitVec ⋆ R)
      (sep_mp (by ac_rfl) hmem) (by rw [← heq]; exact sep_mp (by ac_rfl) hmem) (sep_mp (by ac_rfl) hmem))
  rintro st ⟨hpc, res, hcan, hfp, hmont, hreg', hrsp, hrdi, hrbp, hdf, hzmms, hm⟩
  exact ⟨hpc, res, hcan, hfp, hmont, hreg', hrsp, hrdi, hrbp, hdf, hzmms, sep_mp (by ac_rfl) hm⟩

private theorem sub_from_body_spec {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : Asm.sub_fromq.tail.IsInfixAt prog k)
    {t : MachineData} {a b old : Limbs6} {llone ra : Int64}
    {R_lone R_b R_write : DataMem → Prop}
    (hllone : prog.toExecutable.labels.label? ".LONE_mont" = some llone)
    (ha : a.Canonical) (hb : b.Canonical)
    (hreg : RegLimbs t.regs = a)
    (hlone : t.dmem =⋆ LONE_montAt llone.toBitVec ⋆ R_lone)
    (hmem_b : t.dmem =⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ R_b)
    (hwrite : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R_write) :
    Eventually (step1 prog.toExecutable)
      (fun st =>
        st.pc = ra ∧
        ∃ res : Limbs6,
          res.Canonical ∧
          res.toFp = a.toFp - b.toFp ∧
          res.toFpMont = a.toFpMont - b.toFpMont ∧
          RegLimbs st.data.regs = res ∧
          st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧
          st.data.regs.rbx = t.regs.rbx ∧
          st.data.regs.rbp = t.regs.rbp ∧
          st.data.regs.rsi = t.regs.rsi ∧
          st.data.regs.rdi = t.regs.rdi ∧
          st.data.regs.r13 = t.regs.r13 ∧
          st.data.df = t.df ∧
          st.data.zmms = t.zmms ∧
          st.data.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
            Limbs6At t.regs.rdi.toBitVec res ⋆ R_write)
      ⟨t, prog.toExecutable.addrOf k⟩ := by
  have ha0 : t.regs.r14.toBitVec = a.l0 := by rw [← hreg]; rfl
  have ha1 : t.regs.r15.toBitVec = a.l1 := by rw [← hreg]; rfl
  have ha2 : t.regs.r8.toBitVec  = a.l2 := by rw [← hreg]; rfl
  have ha3 : t.regs.r9.toBitVec  = a.l3 := by rw [← hreg]; rfl
  have ha4 : t.regs.r10.toBitVec = a.l4 := by rw [← hreg]; rfl
  have ha5 : t.regs.r11.toBitVec = a.l5 := by rw [← hreg]; rfl
  rw [show k = k + 0 from rfl]
  refine step_sub_rm (List.IsInfixAt.getElem?_eq hk (by decide) rfl)
    (by dsimp only [Reg64s.get64, Reg64s.set64]; rw [norm_off0]; exact limbs6_p0 hmem_b) ?_
  intro d0 b0 st0 hst0 hd0; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_sbb_rm (List.IsInfixAt.getElem?_eq hk (by decide) rfl)
    (by dsimp only [Reg64s.get64, Reg64s.set64]; rw [norm_off8]; exact limbs6_p1 hmem_b) ?_
  intro d1 b1 st1 hst1 hd1; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_sbb_rm (List.IsInfixAt.getElem?_eq hk (by decide) rfl)
    (by dsimp only [Reg64s.get64, Reg64s.set64]; rw [norm_off16]; exact limbs6_p2 hmem_b) ?_
  intro d2 b2 st2 hst2 hd2; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_sbb_rm (List.IsInfixAt.getElem?_eq hk (by decide) rfl)
    (by dsimp only [Reg64s.get64, Reg64s.set64]; rw [norm_off24]; exact limbs6_p3 hmem_b) ?_
  intro d3 b3 st3 hst3 hd3; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_sbb_rm (List.IsInfixAt.getElem?_eq hk (by decide) rfl)
    (by dsimp only [Reg64s.get64, Reg64s.set64]; rw [norm_off32]; exact limbs6_p4 hmem_b) ?_
  intro d4 b4 st4 hst4 hd4; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_sbb_rm (List.IsInfixAt.getElem?_eq hk (by decide) rfl)
    (by dsimp only [Reg64s.get64, Reg64s.set64]; rw [norm_off40]; exact limbs6_p5 hmem_b) ?_
  intro d5 b5 st5 hst5 hd5; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  let diff : Limbs6 := ⟨d0, d1, d2, d3, d4, d5⟩
  have hdiff : (diff.toNat : ℤ) - (if b5 then (2 ^ 384 : ℤ) else 0) = (a.toNat : ℤ) - (b.toNat : ℤ) := by
    apply sub6_telescope
    · simpa only [Reg64s.get64, Reg64s.set64, ha0] using hd0
    · simpa only [Reg64s.get64, Reg64s.set64, ha1, hst0] using hd1
    · simpa only [Reg64s.get64, Reg64s.set64, ha2, hst1] using hd2
    · simpa only [Reg64s.get64, Reg64s.set64, ha3, hst2] using hd3
    · simpa only [Reg64s.get64, Reg64s.set64, ha4, hst3] using hd4
    · simpa only [Reg64s.get64, Reg64s.set64, ha5, hst4] using hd5
  have htail : reduceLoneProg.IsInfixAt prog (k + 6) := isInfixAt_split_drop (by decide) hk
  exact reduce_sub_lone_and_ret htail hllone ha hb
    (s := { t with
      regs := { t.regs with
        r8 := ⟨d2⟩, r9 := ⟨d3⟩, r10 := ⟨d4⟩, r11 := ⟨d5⟩, r14 := ⟨d0⟩, r15 := ⟨d1⟩ },
      status := st5 })
    (diff := diff) (borrow1 := b5) (old := old) (ra := ra)
    (R_lone := R_lone) (R_write := R_write)
    rfl hst5 hdiff hlone hwrite

theorem sub_fromq_spec {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : Asm.sub_fromq.IsInfixAt prog k)
    (a b old : Limbs6) (llone ra : Int64) (R : DataMem → Prop)
    (hllone : prog.toExecutable.labels.label? ".LONE_mont" = some llone) :
    CallSpec prog "__ecp_nistz384_sub_fromq" ra
      (fun t => a.Canonical ∧ b.Canonical ∧ RegLimbs t.regs = a ∧
        t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          Limbs6At t.regs.rbp.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = a.toFp - b.toFp ∧ res.toFpMont = a.toFpMont - b.toFpMont ∧
        RegLimbs st.regs = res ∧
        st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧
        st.regs.rbx = t.regs.rbx ∧ st.regs.rbp = t.regs.rbp ∧
        st.regs.rsi = t.regs.rsi ∧ st.regs.rdi = t.regs.rdi ∧ st.regs.r13 = t.regs.r13 ∧
        st.df = t.df ∧ st.zmms = t.zmms ∧
        st.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          Limbs6At t.regs.rbp.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R)
      (Kraken.Program.mem_labels_of_infix hk (by decide) rfl) := by
  refine Kraken.CallSpec.of_infix hk (by decide) rfl ?_
  rintro t ⟨ha, hb, hreg, hmem⟩
  rw [Asm.sub_fromq_eq] at hk
  refine step_label_infix hk fun hbody => ?_
  refine eventually_weaken _ _ _ _ ?_
    (sub_from_body_spec hbody hllone ha hb hreg (old := old) (ra := ra)
      (R_lone := RetCell ra t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (R_b := RetCell ra t.regs.rsp.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (R_write := LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ R)
      (sep_mp (by ac_rfl) hmem) (sep_mp (by ac_rfl) hmem) (sep_mp (by ac_rfl) hmem))
  rintro st ⟨hpc, res, hcan, hfp, hmont, hreg', hrsp, hrbx, hrbp, hrsi, hrdi, hr13, hdf, hzmms, hm⟩
  exact ⟨hpc, res, hcan, hfp, hmont, hreg', hrsp, hrbx, hrbp, hrsi, hrdi, hr13, hdf, hzmms, sep_mp (by ac_rfl) hm⟩

theorem sub_fromq_inplace_spec {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : Asm.sub_fromq.IsInfixAt prog k)
    (a b : Limbs6) (llone ra : Int64) (R : DataMem → Prop)
    (hllone : prog.toExecutable.labels.label? ".LONE_mont" = some llone) :
    CallSpec prog "__ecp_nistz384_sub_fromq" ra
      (fun t => a.Canonical ∧ b.Canonical ∧ RegLimbs t.regs = a ∧
        t.regs.rdi = t.regs.rbp ∧
        t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec b ⋆ R)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = a.toFp - b.toFp ∧ res.toFpMont = a.toFpMont - b.toFpMont ∧
        RegLimbs st.regs = res ∧
        st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧
        st.regs.rbx = t.regs.rbx ∧ st.regs.rbp = t.regs.rbp ∧
        st.regs.rsi = t.regs.rsi ∧ st.regs.rdi = t.regs.rdi ∧ st.regs.r13 = t.regs.r13 ∧
        st.df = t.df ∧ st.zmms = t.zmms ∧
        st.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec res ⋆ R)
      (Kraken.Program.mem_labels_of_infix hk (by decide) rfl) := by
  refine Kraken.CallSpec.of_infix hk (by decide) rfl ?_
  rintro t ⟨ha, hb, hreg, heq, hmem⟩
  rw [Asm.sub_fromq_eq] at hk
  refine step_label_infix hk fun hbody => ?_
  refine eventually_weaken _ _ _ _ ?_
    (sub_from_body_spec hbody hllone ha hb hreg (old := b) (ra := ra)
      (R_lone := RetCell ra t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec b ⋆ R)
      (R_b := RetCell ra t.regs.rsp.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆ R)
      (R_write := LONE_montAt llone.toBitVec ⋆ R)
      (sep_mp (by ac_rfl) hmem) (by rw [← heq]; exact sep_mp (by ac_rfl) hmem) (sep_mp (by ac_rfl) hmem))
  rintro st ⟨hpc, res, hcan, hfp, hmont, hreg', hrsp, hrbx, hrbp, hrsi, hrdi, hr13, hdf, hzmms, hm⟩
  exact ⟨hpc, res, hcan, hfp, hmont, hreg', hrsp, hrbx, hrbp, hrsi, hrdi, hr13, hdf, hzmms, sep_mp (by ac_rfl) hm⟩

theorem sub_fromx_spec {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : Asm.sub_fromx.IsInfixAt prog k)
    (a b old : Limbs6) (llone ra : Int64) (R : DataMem → Prop)
    (hllone : prog.toExecutable.labels.label? ".LONE_mont" = some llone) :
    CallSpec prog "__ecp_nistz384_sub_fromx" ra
      (fun t => a.Canonical ∧ b.Canonical ∧ RegLimbs t.regs = a ∧
        t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          Limbs6At t.regs.rbp.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = a.toFp - b.toFp ∧ res.toFpMont = a.toFpMont - b.toFpMont ∧
        RegLimbs st.regs = res ∧
        st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧
        st.regs.rbx = t.regs.rbx ∧ st.regs.rbp = t.regs.rbp ∧
        st.regs.rsi = t.regs.rsi ∧ st.regs.rdi = t.regs.rdi ∧ st.regs.r13 = t.regs.r13 ∧
        st.df = t.df ∧ st.zmms = t.zmms ∧
        st.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          Limbs6At t.regs.rbp.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R)
      (Kraken.Program.mem_labels_of_infix hk (by decide) rfl) := by
  refine Kraken.CallSpec.of_infix hk (by decide) rfl ?_
  rintro t ⟨ha, hb, hreg, hmem⟩
  rw [Asm.sub_fromx_eq] at hk
  refine step_label_infix hk fun hbody => ?_
  refine eventually_weaken _ _ _ _ ?_
    (sub_from_body_spec hbody hllone ha hb hreg (old := old) (ra := ra)
      (R_lone := RetCell ra t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (R_b := RetCell ra t.regs.rsp.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (R_write := LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec b ⋆ R)
      (sep_mp (by ac_rfl) hmem) (sep_mp (by ac_rfl) hmem) (sep_mp (by ac_rfl) hmem))
  rintro st ⟨hpc, res, hcan, hfp, hmont, hreg', hrsp, hrbx, hrbp, hrsi, hrdi, hr13, hdf, hzmms, hm⟩
  exact ⟨hpc, res, hcan, hfp, hmont, hreg', hrsp, hrbx, hrbp, hrsi, hrdi, hr13, hdf, hzmms, sep_mp (by ac_rfl) hm⟩

theorem sub_fromx_inplace_spec {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : Asm.sub_fromx.IsInfixAt prog k)
    (a b : Limbs6) (llone ra : Int64) (R : DataMem → Prop)
    (hllone : prog.toExecutable.labels.label? ".LONE_mont" = some llone) :
    CallSpec prog "__ecp_nistz384_sub_fromx" ra
      (fun t => a.Canonical ∧ b.Canonical ∧ RegLimbs t.regs = a ∧
        t.regs.rdi = t.regs.rbp ∧
        t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec b ⋆ R)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = a.toFp - b.toFp ∧ res.toFpMont = a.toFpMont - b.toFpMont ∧
        RegLimbs st.regs = res ∧
        st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧
        st.regs.rbx = t.regs.rbx ∧ st.regs.rbp = t.regs.rbp ∧
        st.regs.rsi = t.regs.rsi ∧ st.regs.rdi = t.regs.rdi ∧ st.regs.r13 = t.regs.r13 ∧
        st.df = t.df ∧ st.zmms = t.zmms ∧
        st.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec res ⋆ R)
      (Kraken.Program.mem_labels_of_infix hk (by decide) rfl) := by
  refine Kraken.CallSpec.of_infix hk (by decide) rfl ?_
  rintro t ⟨ha, hb, hreg, heq, hmem⟩
  rw [Asm.sub_fromx_eq] at hk
  refine step_label_infix hk fun hbody => ?_
  refine eventually_weaken _ _ _ _ ?_
    (sub_from_body_spec hbody hllone ha hb hreg (old := b) (ra := ra)
      (R_lone := RetCell ra t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec b ⋆ R)
      (R_b := RetCell ra t.regs.rsp.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆ R)
      (R_write := LONE_montAt llone.toBitVec ⋆ R)
      (sep_mp (by ac_rfl) hmem) (by rw [← heq]; exact sep_mp (by ac_rfl) hmem) (sep_mp (by ac_rfl) hmem))
  rintro st ⟨hpc, res, hcan, hfp, hmont, hreg', hrsp, hrbx, hrbp, hrsi, hrdi, hr13, hdf, hzmms, hm⟩
  exact ⟨hpc, res, hcan, hfp, hmont, hreg', hrsp, hrbx, hrbp, hrsi, hrdi, hr13, hdf, hzmms, sep_mp (by ac_rfl) hm⟩

private theorem sub_body_spec {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : Asm.subq.tail.IsInfixAt prog k)
    {t : MachineData} {a b old : Limbs6} {llone ra : Int64}
    {R_lone R_a R_write : DataMem → Prop}
    (hllone : prog.toExecutable.labels.label? ".LONE_mont" = some llone)
    (ha : a.Canonical) (hb : b.Canonical)
    (hreg : RegLimbs t.regs = b)
    (hlone : t.dmem =⋆ LONE_montAt llone.toBitVec ⋆ R_lone)
    (hmem_a : t.dmem =⋆ Limbs6At t.regs.rbp.toBitVec a ⋆ R_a)
    (hwrite : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R_write) :
    Eventually (step1 prog.toExecutable)
      (fun st =>
        st.pc = ra ∧
        ∃ res : Limbs6,
          res.Canonical ∧
          res.toFp = a.toFp - b.toFp ∧
          res.toFpMont = a.toFpMont - b.toFpMont ∧
          RegLimbs st.data.regs = res ∧
          st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧
          st.data.regs.rbx = t.regs.rbx ∧
          st.data.regs.rbp = t.regs.rbp ∧
          st.data.regs.rsi = t.regs.rsi ∧
          st.data.regs.rdi = t.regs.rdi ∧
          st.data.regs.r13 = t.regs.r13 ∧
          st.data.df = t.df ∧
          st.data.zmms = t.zmms ∧
          st.data.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
            Limbs6At t.regs.rdi.toBitVec res ⋆ R_write)
      ⟨t, prog.toExecutable.addrOf k⟩ := by
  have hb0 : t.regs.r14.toBitVec = b.l0 := by rw [← hreg]; rfl
  have hb1 : t.regs.r15.toBitVec = b.l1 := by rw [← hreg]; rfl
  have hb2 : t.regs.r8.toBitVec  = b.l2 := by rw [← hreg]; rfl
  have hb3 : t.regs.r9.toBitVec  = b.l3 := by rw [← hreg]; rfl
  have hb4 : t.regs.r10.toBitVec = b.l4 := by rw [← hreg]; rfl
  have hb5 : t.regs.r11.toBitVec = b.l5 := by rw [← hreg]; rfl
  rw [show k = k + 0 from rfl]
  refine step_mov_rm (List.IsInfixAt.getElem?_eq hk (by decide) rfl)
    (by dsimp only [Reg64s.get64, Reg64s.set64]; rw [norm_off0]; exact limbs6_p0 hmem_a) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_sub_rr (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_
  intro d0 q0 st0 hst0 hd0; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rr (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rm (List.IsInfixAt.getElem?_eq hk (by decide) rfl)
    (by dsimp only [Reg64s.get64, Reg64s.set64]; rw [norm_off8]; exact limbs6_p1 hmem_a) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_sbb_rr (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_
  intro d1 q1 st1 hst1 hd1; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rr (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rm (List.IsInfixAt.getElem?_eq hk (by decide) rfl)
    (by dsimp only [Reg64s.get64, Reg64s.set64]; rw [norm_off16]; exact limbs6_p2 hmem_a) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_sbb_rr (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_
  intro d2 q2 st2 hst2 hd2; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rr (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rm (List.IsInfixAt.getElem?_eq hk (by decide) rfl)
    (by dsimp only [Reg64s.get64, Reg64s.set64]; rw [norm_off24]; exact limbs6_p3 hmem_a) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_sbb_rr (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_
  intro d3 q3 st3 hst3 hd3; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rr (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rm (List.IsInfixAt.getElem?_eq hk (by decide) rfl)
    (by dsimp only [Reg64s.get64, Reg64s.set64]; rw [norm_off32]; exact limbs6_p4 hmem_a) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_sbb_rr (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_
  intro d4 q4 st4 hst4 hd4; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rr (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rm (List.IsInfixAt.getElem?_eq hk (by decide) rfl)
    (by dsimp only [Reg64s.get64, Reg64s.set64]; rw [norm_off40]; exact limbs6_p5 hmem_a) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_sbb_rr (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_
  intro d5 q5 st5 hst5 hd5; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rr (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  let diff : Limbs6 := ⟨d0, d1, d2, d3, d4, d5⟩
  have hdiff : (diff.toNat : ℤ) - (if q5 then (2 ^ 384 : ℤ) else 0) = (a.toNat : ℤ) - (b.toNat : ℤ) := by
    apply sub6_telescope
    · simpa only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec, hb0] using hd0
    · simpa only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec, hb1, hst0] using hd1
    · simpa only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec, hb2, hst1] using hd2
    · simpa only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec, hb3, hst2] using hd3
    · simpa only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec, hb4, hst3] using hd4
    · simpa only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec, hb5, hst4] using hd5
  have htail : reduceLoneProg.IsInfixAt prog (k + 18) := by
    rw [← sub_drop18]; exact isInfixAt_split_drop (by decide) hk
  exact reduce_sub_lone_and_ret htail hllone ha hb
    (s := { t with
      regs := { t.regs with
        rax := ⟨d5⟩, r8 := ⟨d2⟩, r9 := ⟨d3⟩, r10 := ⟨d4⟩, r11 := ⟨d5⟩, r14 := ⟨d0⟩, r15 := ⟨d1⟩ },
      status := st5 })
    (diff := diff) (borrow1 := q5) (old := old) (ra := ra)
    (R_lone := R_lone) (R_write := R_write)
    rfl hst5 hdiff hlone hwrite

theorem subq_spec {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : Asm.subq.IsInfixAt prog k)
    (a b old : Limbs6) (llone ra : Int64) (R : DataMem → Prop)
    (hllone : prog.toExecutable.labels.label? ".LONE_mont" = some llone) :
    CallSpec prog "__ecp_nistz384_subq" ra
      (fun t => a.Canonical ∧ b.Canonical ∧ RegLimbs t.regs = b ∧
        t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          Limbs6At t.regs.rbp.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = a.toFp - b.toFp ∧ res.toFpMont = a.toFpMont - b.toFpMont ∧
        RegLimbs st.regs = res ∧
        st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧
        st.regs.rbx = t.regs.rbx ∧ st.regs.rbp = t.regs.rbp ∧
        st.regs.rsi = t.regs.rsi ∧ st.regs.rdi = t.regs.rdi ∧ st.regs.r13 = t.regs.r13 ∧
        st.df = t.df ∧ st.zmms = t.zmms ∧
        st.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          Limbs6At t.regs.rbp.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R)
      (Kraken.Program.mem_labels_of_infix hk (by decide) rfl) := by
  refine Kraken.CallSpec.of_infix hk (by decide) rfl ?_
  rintro t ⟨ha, hb, hreg, hmem⟩
  rw [Asm.subq_eq] at hk
  refine step_label_infix hk fun hbody => ?_
  refine eventually_weaken _ _ _ _ ?_
    (sub_body_spec hbody hllone ha hb hreg (old := old) (ra := ra)
      (R_lone := RetCell ra t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (R_a := RetCell ra t.regs.rsp.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (R_write := LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec a ⋆ R)
      (sep_mp (by ac_rfl) hmem) (sep_mp (by ac_rfl) hmem) (sep_mp (by ac_rfl) hmem))
  rintro st ⟨hpc, res, hcan, hfp, hmont, hreg', hrsp, hrbx, hrbp, hrsi, hrdi, hr13, hdf, hzmms, hm⟩
  exact ⟨hpc, res, hcan, hfp, hmont, hreg', hrsp, hrbx, hrbp, hrsi, hrdi, hr13, hdf, hzmms, sep_mp (by ac_rfl) hm⟩

theorem subq_inplace_spec {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : Asm.subq.IsInfixAt prog k)
    (a b : Limbs6) (llone ra : Int64) (R : DataMem → Prop)
    (hllone : prog.toExecutable.labels.label? ".LONE_mont" = some llone) :
    CallSpec prog "__ecp_nistz384_subq" ra
      (fun t => a.Canonical ∧ b.Canonical ∧ RegLimbs t.regs = b ∧
        t.regs.rdi = t.regs.rbp ∧
        t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec a ⋆ R)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = a.toFp - b.toFp ∧ res.toFpMont = a.toFpMont - b.toFpMont ∧
        RegLimbs st.regs = res ∧
        st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧
        st.regs.rbx = t.regs.rbx ∧ st.regs.rbp = t.regs.rbp ∧
        st.regs.rsi = t.regs.rsi ∧ st.regs.rdi = t.regs.rdi ∧ st.regs.r13 = t.regs.r13 ∧
        st.df = t.df ∧ st.zmms = t.zmms ∧
        st.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec res ⋆ R)
      (Kraken.Program.mem_labels_of_infix hk (by decide) rfl) := by
  refine Kraken.CallSpec.of_infix hk (by decide) rfl ?_
  rintro t ⟨ha, hb, hreg, heq, hmem⟩
  rw [Asm.subq_eq] at hk
  refine step_label_infix hk fun hbody => ?_
  refine eventually_weaken _ _ _ _ ?_
    (sub_body_spec hbody hllone ha hb hreg (old := a) (ra := ra)
      (R_lone := RetCell ra t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆ R)
      (R_a := RetCell ra t.regs.rsp.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆ R)
      (R_write := LONE_montAt llone.toBitVec ⋆ R)
      (sep_mp (by ac_rfl) hmem) (by rw [← heq]; exact sep_mp (by ac_rfl) hmem) (sep_mp (by ac_rfl) hmem))
  rintro st ⟨hpc, res, hcan, hfp, hmont, hreg', hrsp, hrbx, hrbp, hrsi, hrdi, hr13, hdf, hzmms, hm⟩
  exact ⟨hpc, res, hcan, hfp, hmont, hreg', hrsp, hrbx, hrbp, hrsi, hrdi, hr13, hdf, hzmms, sep_mp (by ac_rfl) hm⟩

theorem subx_spec {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : Asm.subx.IsInfixAt prog k)
    (a b old : Limbs6) (llone ra : Int64) (R : DataMem → Prop)
    (hllone : prog.toExecutable.labels.label? ".LONE_mont" = some llone) :
    CallSpec prog "__ecp_nistz384_subx" ra
      (fun t => a.Canonical ∧ b.Canonical ∧ RegLimbs t.regs = b ∧
        t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          Limbs6At t.regs.rbp.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = a.toFp - b.toFp ∧ res.toFpMont = a.toFpMont - b.toFpMont ∧
        RegLimbs st.regs = res ∧
        st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧
        st.regs.rbx = t.regs.rbx ∧ st.regs.rbp = t.regs.rbp ∧
        st.regs.rsi = t.regs.rsi ∧ st.regs.rdi = t.regs.rdi ∧ st.regs.r13 = t.regs.r13 ∧
        st.df = t.df ∧ st.zmms = t.zmms ∧
        st.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          Limbs6At t.regs.rbp.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R)
      (Kraken.Program.mem_labels_of_infix hk (by decide) rfl) := by
  refine Kraken.CallSpec.of_infix hk (by decide) rfl ?_
  rintro t ⟨ha, hb, hreg, hmem⟩
  rw [Asm.subx_eq] at hk
  refine step_label_infix hk fun hbody => ?_
  refine eventually_weaken _ _ _ _ ?_
    (sub_body_spec hbody hllone ha hb hreg (old := old) (ra := ra)
      (R_lone := RetCell ra t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (R_a := RetCell ra t.regs.rsp.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (R_write := LONE_montAt llone.toBitVec ⋆ Limbs6At t.regs.rbp.toBitVec a ⋆ R)
      (sep_mp (by ac_rfl) hmem) (sep_mp (by ac_rfl) hmem) (sep_mp (by ac_rfl) hmem))
  rintro st ⟨hpc, res, hcan, hfp, hmont, hreg', hrsp, hrbx, hrbp, hrsi, hrdi, hr13, hdf, hzmms, hm⟩
  exact ⟨hpc, res, hcan, hfp, hmont, hreg', hrsp, hrbx, hrbp, hrsi, hrdi, hr13, hdf, hzmms, sep_mp (by ac_rfl) hm⟩

theorem subx_inplace_spec {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : Asm.subx.IsInfixAt prog k)
    (a b : Limbs6) (llone ra : Int64) (R : DataMem → Prop)
    (hllone : prog.toExecutable.labels.label? ".LONE_mont" = some llone) :
    CallSpec prog "__ecp_nistz384_subx" ra
      (fun t => a.Canonical ∧ b.Canonical ∧ RegLimbs t.regs = b ∧
        t.regs.rdi = t.regs.rbp ∧
        t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec a ⋆ R)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = a.toFp - b.toFp ∧ res.toFpMont = a.toFpMont - b.toFpMont ∧
        RegLimbs st.regs = res ∧
        st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧
        st.regs.rbx = t.regs.rbx ∧ st.regs.rbp = t.regs.rbp ∧
        st.regs.rsi = t.regs.rsi ∧ st.regs.rdi = t.regs.rdi ∧ st.regs.r13 = t.regs.r13 ∧
        st.df = t.df ∧ st.zmms = t.zmms ∧
        st.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec res ⋆ R)
      (Kraken.Program.mem_labels_of_infix hk (by decide) rfl) := by
  refine Kraken.CallSpec.of_infix hk (by decide) rfl ?_
  rintro t ⟨ha, hb, hreg, heq, hmem⟩
  rw [Asm.subx_eq] at hk
  refine step_label_infix hk fun hbody => ?_
  refine eventually_weaken _ _ _ _ ?_
    (sub_body_spec hbody hllone ha hb hreg (old := a) (ra := ra)
      (R_lone := RetCell ra t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆ R)
      (R_a := RetCell ra t.regs.rsp.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆ R)
      (R_write := LONE_montAt llone.toBitVec ⋆ R)
      (sep_mp (by ac_rfl) hmem) (by rw [← heq]; exact sep_mp (by ac_rfl) hmem) (sep_mp (by ac_rfl) hmem))
  rintro st ⟨hpc, res, hcan, hfp, hmont, hreg', hrsp, hrbx, hrbp, hrsi, hrdi, hr13, hdf, hzmms, hm⟩
  exact ⟨hpc, res, hcan, hfp, hmont, hreg', hrsp, hrbx, hrbp, hrsi, hrdi, hr13, hdf, hzmms, sep_mp (by ac_rfl) hm⟩

private theorem neg_core_spec {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : Asm.ecp_nistz384_neg.IsInfixAt prog k)
    {t : MachineData} {a old : Limbs6} {lpoly ra : Int64}
    {R_poly R_a R_write : DataMem → Prop}
    (hlpoly : prog.toExecutable.labels.label? ".Lpoly" = some lpoly)
    (ha : a.Canonical)
    (hdf : t.df = false)
    (hpoly : t.dmem =⋆ Reserve 16 t.regs.rsp.toBitVec ⋆ LpolyAt lpoly.toBitVec ⋆ R_poly)
    (hmem_a : t.dmem =⋆ Reserve 16 t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆ R_a)
    (hwrite : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ Reserve 16 t.regs.rsp.toBitVec ⋆
      Limbs6At t.regs.rdi.toBitVec old ⋆ R_write) :
    Eventually (step1 prog.toExecutable)
      (fun st =>
        st.pc = ra ∧
        ∃ res : Limbs6,
          res.Canonical ∧
          res.toFp = -a.toFp ∧
          res.toFpMont = -a.toFpMont ∧
          SysV.Ret 16 (Limbs6At t.regs.rdi.toBitVec res ⋆ R_write) ra t st.data)
      ⟨t, prog.toExecutable.addrOf k⟩ := by
  rw [reserve16_eq] at hpoly hmem_a hwrite
  obtain ⟨bs1, hbs1, hwrite⟩ := Owned.elim (sep_mp (by ac_rfl) hwrite :
    t.dmem =⋆ Owned 8 (t.regs.rsp.toBitVec - 8#64) ⋆
      (Owned 8 (t.regs.rsp.toBitVec - 8#64 - 8#64) ⋆ RetCell ra t.regs.rsp.toBitVec ⋆
       Limbs6At t.regs.rdi.toBitVec old ⋆ R_write))
  obtain ⟨bs2, hbs2, hwrite⟩ := Owned.elim (sep_mp (by ac_rfl) hwrite :
    t.dmem =⋆ Owned 8 (t.regs.rsp.toBitVec - 8#64 - 8#64) ⋆
      (Eq (bs1.At (t.regs.rsp.toBitVec - 8#64)) ⋆ RetCell ra t.regs.rsp.toBitVec ⋆
       Limbs6At t.regs.rdi.toBitVec old ⋆ R_write))
  obtain ⟨bsp1, hbsp1, hpoly⟩ := Owned.elim (sep_mp (by ac_rfl) hpoly :
    t.dmem =⋆ Owned 8 (t.regs.rsp.toBitVec - 8#64) ⋆
      (Owned 8 (t.regs.rsp.toBitVec - 8#64 - 8#64) ⋆ LpolyAt lpoly.toBitVec ⋆ R_poly))
  obtain ⟨bsp2, hbsp2, hpoly⟩ := Owned.elim (sep_mp (by ac_rfl) hpoly :
    t.dmem =⋆ Owned 8 (t.regs.rsp.toBitVec - 8#64 - 8#64) ⋆
      (Eq (bsp1.At (t.regs.rsp.toBitVec - 8#64)) ⋆ LpolyAt lpoly.toBitVec ⋆ R_poly))
  obtain ⟨bsa1, hbsa1, hmem_a⟩ := Owned.elim (sep_mp (by ac_rfl) hmem_a :
    t.dmem =⋆ Owned 8 (t.regs.rsp.toBitVec - 8#64) ⋆
      (Owned 8 (t.regs.rsp.toBitVec - 8#64 - 8#64) ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆ R_a))
  obtain ⟨bsa2, hbsa2, hmem_a⟩ := Owned.elim (sep_mp (by ac_rfl) hmem_a :
    t.dmem =⋆ Owned 8 (t.regs.rsp.toBitVec - 8#64 - 8#64) ⋆
      (Eq (bsa1.At (t.regs.rsp.toBitVec - 8#64)) ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆ R_a))
  rw [show k = k + 0 from rfl]
  refine step_label (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_push_r (List.IsInfixAt.getElem?_eq hk (by decide) rfl) (bs := bs1)
    (R := Eq (bs2.At (t.regs.rsp.toBitVec - 8#64 - 8#64)) ⋆ RetCell ra t.regs.rsp.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec old ⋆ R_write)
    (by dsimp only [Reg64s.get64]; exact sep_mp (by ac_rfl) hwrite) hbs1 ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  have hwrite1 := storeInt_bytes (v := t.regs.r12.toBitVec) (sep_mp (by ac_rfl) hwrite :
    t.dmem =⋆ Eq (bs1.At (t.regs.rsp.toBitVec - 8#64)) ⋆
      (Eq (bs2.At (t.regs.rsp.toBitVec - 8#64 - 8#64)) ⋆ RetCell ra t.regs.rsp.toBitVec ⋆
       Limbs6At t.regs.rdi.toBitVec old ⋆ R_write)) hbs1
  have hpoly1 := storeInt_bytes (v := t.regs.r12.toBitVec) (sep_mp (by ac_rfl) hpoly :
    t.dmem =⋆ Eq (bsp1.At (t.regs.rsp.toBitVec - 8#64)) ⋆
      (Eq (bsp2.At (t.regs.rsp.toBitVec - 8#64 - 8#64)) ⋆ LpolyAt lpoly.toBitVec ⋆ R_poly)) hbsp1
  have hmem_a1 := storeInt_bytes (v := t.regs.r12.toBitVec) (sep_mp (by ac_rfl) hmem_a :
    t.dmem =⋆ Eq (bsa1.At (t.regs.rsp.toBitVec - 8#64)) ⋆
      (Eq (bsa2.At (t.regs.rsp.toBitVec - 8#64 - 8#64)) ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆ R_a)) hbsa1
  refine step_push_r (List.IsInfixAt.getElem?_eq hk (by decide) rfl) (bs := bs2)
    (R := Word64At (t.regs.rsp.toBitVec - 8#64) t.regs.r12.toBitVec ⋆ RetCell ra t.regs.rsp.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec old ⋆ R_write)
    (by dsimp only [Reg64s.get64]; exact sep_mp (by ac_rfl) hwrite1) hbs2 ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  have hwrite2 := storeInt_bytes (v := t.regs.r13.toBitVec) (sep_mp (by ac_rfl) hwrite1 :
    _ =⋆ Eq (bs2.At (t.regs.rsp.toBitVec - 8#64 - 8#64)) ⋆
      (Word64At (t.regs.rsp.toBitVec - 8#64) t.regs.r12.toBitVec ⋆ RetCell ra t.regs.rsp.toBitVec ⋆
       Limbs6At t.regs.rdi.toBitVec old ⋆ R_write)) hbs2
  have hpoly2 : _ =⋆ LpolyAt lpoly.toBitVec ⋆
      (Word64At (t.regs.rsp.toBitVec - 8#64 - 8#64) t.regs.r13.toBitVec ⋆
       Word64At (t.regs.rsp.toBitVec - 8#64) t.regs.r12.toBitVec ⋆ R_poly) :=
    sep_mp (by ac_rfl) (storeInt_bytes (v := t.regs.r13.toBitVec) (sep_mp (by ac_rfl) hpoly1 :
      _ =⋆ Eq (bsp2.At (t.regs.rsp.toBitVec - 8#64 - 8#64)) ⋆
        (Word64At (t.regs.rsp.toBitVec - 8#64) t.regs.r12.toBitVec ⋆ LpolyAt lpoly.toBitVec ⋆ R_poly)) hbsp2)
  have hmem_a2 : _ =⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
      (Word64At (t.regs.rsp.toBitVec - 8#64 - 8#64) t.regs.r13.toBitVec ⋆
       Word64At (t.regs.rsp.toBitVec - 8#64) t.regs.r12.toBitVec ⋆ R_a) :=
    sep_mp (by ac_rfl) (storeInt_bytes (v := t.regs.r13.toBitVec) (sep_mp (by ac_rfl) hmem_a1 :
      _ =⋆ Eq (bsa2.At (t.regs.rsp.toBitVec - 8#64 - 8#64)) ⋆
        (Word64At (t.regs.rsp.toBitVec - 8#64) t.regs.r12.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆ R_a)) hbsa2)
  generalize Mem.storeInt (Mem.storeInt t.dmem (t.regs.rsp.toBitVec - 8#64) 8 t.regs.r12.toBitVec.toInt)
    (t.regs.rsp.toBitVec - 8#64 - 8#64) 8 t.regs.r13.toBitVec.toInt = m_stk at hwrite2 hpoly2 hmem_a2 ⊢
  refine step_label (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]

  refine step_mov_rm (List.IsInfixAt.getElem?_eq hk (by decide) rfl)
    (by dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]; rw [norm_off0]; exact limbs6_p0 hmem_a2) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_or_rm (List.IsInfixAt.getElem?_eq hk (by decide) rfl)
    (by dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]; rw [norm_off8]; exact limbs6_p1 hmem_a2) ?_
  intro _; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_or_rm (List.IsInfixAt.getElem?_eq hk (by decide) rfl)
    (by dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]; rw [norm_off16]; exact limbs6_p2 hmem_a2) ?_
  intro _; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_or_rm (List.IsInfixAt.getElem?_eq hk (by decide) rfl)
    (by dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]; rw [norm_off24]; exact limbs6_p3 hmem_a2) ?_
  intro _; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_or_rm (List.IsInfixAt.getElem?_eq hk (by decide) rfl)
    (by dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]; rw [norm_off32]; exact limbs6_p4 hmem_a2) ?_
  intro _; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_or_rm (List.IsInfixAt.getElem?_eq hk (by decide) rfl)
    (by dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]; rw [norm_off40]; exact limbs6_p5 hmem_a2) ?_
  intro _; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_neg_r (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_
  intro st_neg hst_neg; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_sbb_self (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_
  intro _; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]

  refine step_mov_r_rip (List.IsInfixAt.getElem?_eq hk (by decide) rfl) hlpoly
    (by dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]; rw [norm_off0]; exact limbs6_p0 hpoly2) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_sub_rm (List.IsInfixAt.getElem?_eq hk (by decide) rfl)
    (by dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]; rw [norm_off0]; exact limbs6_p0 hmem_a2) ?_
  intro d0 b0 st0 hst0 hd0; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_r_rip (List.IsInfixAt.getElem?_eq hk (by decide) rfl) hlpoly
    (by dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]; rw [norm_off8]; exact limbs6_p1 hpoly2) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_sbb_rm (List.IsInfixAt.getElem?_eq hk (by decide) rfl)
    (by dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]; rw [norm_off8]; exact limbs6_p1 hmem_a2) ?_
  intro d1 b1 st1 hst1 hd1; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_r_rip (List.IsInfixAt.getElem?_eq hk (by decide) rfl) hlpoly
    (by dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]; rw [norm_off16]; exact limbs6_p2 hpoly2) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_sbb_rm (List.IsInfixAt.getElem?_eq hk (by decide) rfl)
    (by dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]; rw [norm_off16]; exact limbs6_p2 hmem_a2) ?_
  intro d2 b2 st2 hst2 hd2; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_ri (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_sbb_rm (List.IsInfixAt.getElem?_eq hk (by decide) rfl)
    (by dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]; rw [norm_off24]; exact limbs6_p3 hmem_a2) ?_
  intro d3 b3 st3 hst3 hd3; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_ri (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_sbb_rm (List.IsInfixAt.getElem?_eq hk (by decide) rfl)
    (by dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]; rw [norm_off32]; exact limbs6_p4 hmem_a2) ?_
  intro d4 b4 st4 hst4 hd4; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_ri (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_sbb_rm (List.IsInfixAt.getElem?_eq hk (by decide) rfl)
    (by dsimp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec]; rw [norm_off40]; exact limbs6_p5 hmem_a2) ?_
  intro d5 b5 st5 hst5 hd5; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]

  refine step_and_rr (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_; intro _; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_and_rr (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_; intro _; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_and_rr (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_; intro _; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_and_rr (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_; intro _; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_and_rr (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_; intro _; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_and_rr (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_; intro _; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]

  have hst_neg' : st_neg.cf = ((a.l0 ||| a.l1 ||| a.l2 ||| a.l3 ||| a.l4 ||| a.l5) != 0#64) := by
    simpa only [Reg64s.get64, UInt64.toBitVec_ofBitVec] using hst_neg
  let nz : Bool := (a.l0 ||| a.l1 ||| a.l2 ||| a.l3 ||| a.l4 ||| a.l5) != 0#64
  let diff : Limbs6 := ⟨d0, d1, d2, d3, d4, d5⟩
  let res : Limbs6 := if nz then diff else Limbs6.zero
  rw [show k + 30 = (k + 30) + 0 from rfl]
  refine store6_rdi
    (List.IsInfixAt.getElem?_eq hk (i := 30) (by decide) rfl)
    (by rw [Nat.add_assoc]; exact List.IsInfixAt.getElem?_eq hk (i := 31) (by decide) rfl)
    (by rw [Nat.add_assoc]; exact List.IsInfixAt.getElem?_eq hk (i := 32) (by decide) rfl)
    (by rw [Nat.add_assoc]; exact List.IsInfixAt.getElem?_eq hk (i := 33) (by decide) rfl)
    (by rw [Nat.add_assoc]; exact List.IsInfixAt.getElem?_eq hk (i := 34) (by decide) rfl)
    (by rw [Nat.add_assoc]; exact List.IsInfixAt.getElem?_eq hk (i := 35) (by decide) rfl)
    (F := Word64At (t.regs.rsp.toBitVec - 8#64 - 8#64) t.regs.r13.toBitVec ⋆
          Word64At (t.regs.rsp.toBitVec - 8#64) t.regs.r12.toBitVec ⋆
          RetCell ra t.regs.rsp.toBitVec ⋆ R_write)
    (sep_mp (by ac_rfl) hwrite2) ?_
  intro m5 hm5
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hm_res : m5 =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
      (Word64At (t.regs.rsp.toBitVec - 8#64 - 8#64) t.regs.r13.toBitVec ⋆
       Word64At (t.regs.rsp.toBitVec - 8#64) t.regs.r12.toBitVec ⋆
       Limbs6At t.regs.rdi.toBitVec res ⋆ R_write) := by
    have hlimbs_eq :
        ({ l0 := (if st_neg.cf = true then 0xffffffffffffffff#64 else 0#64) &&& d0,
           l1 := (if st_neg.cf = true then 0xffffffffffffffff#64 else 0#64) &&& d1,
           l2 := (if st_neg.cf = true then 0xffffffffffffffff#64 else 0#64) &&& d2,
           l3 := (if st_neg.cf = true then 0xffffffffffffffff#64 else 0#64) &&& d3,
           l4 := (if st_neg.cf = true then 0xffffffffffffffff#64 else 0#64) &&& d4,
           l5 := (if st_neg.cf = true then 0xffffffffffffffff#64 else 0#64) &&& d5 } : Limbs6) = res := by
      simp only [hst_neg', mask64_and]
      change { l0 := if nz then d0 else 0#64, l1 := if nz then d1 else 0#64,
               l2 := if nz then d2 else 0#64, l3 := if nz then d3 else 0#64,
               l4 := if nz then d4 else 0#64, l5 := if nz then d5 else 0#64 } = res
      cases h : nz <;> simp [res, diff, Limbs6.zero, h]
    dsimp only [Reg64s.get64, UInt64.toBitVec_ofBitVec] at hm5
    rw [hlimbs_eq] at hm5
    exact sep_mp (by ac_rfl) hm5

  have hrsp8 : t.regs.rsp.toBitVec - 8#64 - 8#64 + (8 : Int64).toBitVec = t.regs.rsp.toBitVec - 8#64 := by
    rw [norm_off8]; bv_omega
  have hrsp16 : t.regs.rsp.toBitVec - 8#64 - 8#64 + (16 : Int64).toBitVec = t.regs.rsp.toBitVec := by
    rw [norm_off16]; bv_omega
  refine step_mov_rm (List.IsInfixAt.getElem?_eq hk (by decide) rfl) (val := t.regs.r13.toBitVec)
    (R := RetCell ra t.regs.rsp.toBitVec ⋆
          Word64At (t.regs.rsp.toBitVec - 8#64) t.regs.r12.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec res ⋆ R_write)
    (by dsimp only [Reg64s.get64]; rw [norm_off0]; exact sep_mp (by ac_rfl) hm_res) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_mov_rm (List.IsInfixAt.getElem?_eq hk (by decide) rfl) (val := t.regs.r12.toBitVec)
    (R := RetCell ra t.regs.rsp.toBitVec ⋆
          Word64At (t.regs.rsp.toBitVec - 8#64 - 8#64) t.regs.r13.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec res ⋆ R_write)
    (by dsimp only [Reg64s.get64]; rw [hrsp8]; exact sep_mp (by ac_rfl) hm_res) ?_
  rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_lea_disp (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_label (List.IsInfixAt.getElem?_eq hk (by decide) rfl) ?_; rw [Nat.add_assoc]; dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, Nat.reduceAdd]
  refine step_ret (List.IsInfixAt.getElem?_eq hk (by decide) rfl) (ra := ra)
    (R := Word64At (t.regs.rsp.toBitVec - 8#64 - 8#64) t.regs.r13.toBitVec ⋆
          Word64At (t.regs.rsp.toBitVec - 8#64) t.regs.r12.toBitVec ⋆
          Limbs6At t.regs.rdi.toBitVec res ⋆ R_write)
    (by dsimp only [Reg64s.get64]; rw [hrsp16]; exact hm_res) ?_

  have hsub : (diff.toNat : ℤ) - (if b5 then (2 ^ 384 : ℤ) else 0) = (p : ℤ) - (a.toNat : ℤ) := by
    rw [← Limbs6.Lpoly_toNat]
    apply sub6_telescope
    · simpa only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec] using hd0
    · simpa only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec, hst0] using hd1
    · simpa only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec, hst1] using hd2
    · simpa only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec, hst2,
        neg_int64_toBitVec, Limbs6.Lpoly] using hd3
    · simpa only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec, hst3,
        neg_int64_toBitVec, Limbs6.Lpoly] using hd4
    · simpa only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec, hst4,
        neg_int64_toBitVec, Limbs6.Lpoly] using hd5
  have hdiff_eq : diff.toNat = p - a.toNat := by
    unfold Limbs6.Canonical at ha
    have hdlt := diff.toNat_lt
    have hpR := p_lt_R
    cases b5 <;> simp_all <;> omega
  have hnz_iff : nz = true ↔ a.toNat ≠ 0 := by
    simp only [nz, bne_iff_ne, ne_eq, Limbs6.or_all_eq_zero_iff]
  have hres_nat : res.toNat = if a.toNat = 0 then 0 else p - a.toNat := by
    by_cases h0 : a.toNat = 0
    · have hnzf : nz = false := by
        cases h : nz with
        | false => rfl
        | true => exact absurd h0 (hnz_iff.mp h)
      simp [res, h0, hnzf, Limbs6.zero_toNat]
    · have hnzt : nz = true := hnz_iff.mpr h0
      simp [res, h0, hnzt, hdiff_eq]
  have hspec := neg_mod_p_spec ha
  have hcan : res.Canonical := by unfold Limbs6.Canonical; rw [hres_nat]; exact hspec.1
  have hfp : res.toFp = -a.toFp := by unfold Limbs6.toFp; rw [hres_nat]; exact hspec.2
  refine ⟨rfl, res, hcan, hfp, Limbs6.toFpMont_eq_neg hfp, ?_, hdf, ?_, ?_⟩
  · simp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec, hrsp16]; rfl
  · refine ⟨rfl, rfl, ?_, ?_, rfl, rfl⟩ <;>
      simp only [Reg64s.set64, UInt64.ofBitVec_toBitVec]
  · rw [reserve16_eq]
    have h1 := retcell_to_owned hm_res
    have h2 := word64_to_owned (sep_mp (by ac_rfl) h1 :
      m5 =⋆ Word64At (t.regs.rsp.toBitVec - 8#64 - 8#64) t.regs.r13.toBitVec ⋆
        (Owned 8 t.regs.rsp.toBitVec ⋆
         Word64At (t.regs.rsp.toBitVec - 8#64) t.regs.r12.toBitVec ⋆
         Limbs6At t.regs.rdi.toBitVec res ⋆ R_write))
    have h3 := word64_to_owned (sep_mp (by ac_rfl) h2 :
      m5 =⋆ Word64At (t.regs.rsp.toBitVec - 8#64) t.regs.r12.toBitVec ⋆
        (Owned 8 (t.regs.rsp.toBitVec - 8#64 - 8#64) ⋆ Owned 8 t.regs.rsp.toBitVec ⋆
         Limbs6At t.regs.rdi.toBitVec res ⋆ R_write))
    exact sep_mp (by ac_rfl) h3

theorem ecp_nistz384_neg_spec {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : Asm.ecp_nistz384_neg.IsInfixAt prog k)
    (a old : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hlpoly : prog.toExecutable.labels.label? ".Lpoly" = some lpoly) :
    CallSpec prog "ecp_nistz384_neg" ra
      (fun t => a.Canonical ∧
        SysV.Call 16 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = -a.toFp ∧ res.toFpMont = -a.toFpMont ∧
        SysV.Ret 16 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix hk (by decide) rfl) := by
  refine Kraken.CallSpec.of_infix hk (by decide) rfl ?_
  rintro t ⟨ha, -, hdf, hmem⟩
  refine eventually_weaken _ _ _ _ ?_
    (neg_core_spec hk hlpoly ha hdf (old := old) (ra := ra)
      (R_poly := RetCell ra t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (R_a := RetCell ra t.regs.rsp.toBitVec ⋆ LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec old ⋆ R)
      (R_write := LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rsi.toBitVec a ⋆ R)
      (sep_mp (by ac_rfl) hmem) (sep_mp (by ac_rfl) hmem) (sep_mp (by ac_rfl) hmem))
  rintro st ⟨hpc, res, hcan, hfp, hmont, hrsp, hdf', hsaved, hm⟩
  exact ⟨hpc, res, hcan, hfp, hmont, hrsp, hdf', hsaved, sep_mp (by ac_rfl) hm⟩

theorem ecp_nistz384_neg_inplace_spec {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : Asm.ecp_nistz384_neg.IsInfixAt prog k)
    (a : Limbs6) (lpoly ra : Int64) (R : DataMem → Prop)
    (hlpoly : prog.toExecutable.labels.label? ".Lpoly" = some lpoly) :
    CallSpec prog "ecp_nistz384_neg" ra
      (fun t => a.Canonical ∧ t.regs.rdi = t.regs.rsi ∧
        SysV.Call 16 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = -a.toFp ∧ res.toFpMont = -a.toFpMont ∧
        SysV.Ret 16 (LpolyAt lpoly.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix hk (by decide) rfl) := by
  refine Kraken.CallSpec.of_infix hk (by decide) rfl ?_
  rintro t ⟨ha, heq, -, hdf, hmem⟩
  refine eventually_weaken _ _ _ _ ?_
    (neg_core_spec hk hlpoly ha hdf (old := a) (ra := ra)
      (R_poly := RetCell ra t.regs.rsp.toBitVec ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆ R)
      (R_a := RetCell ra t.regs.rsp.toBitVec ⋆ LpolyAt lpoly.toBitVec ⋆ R)
      (R_write := LpolyAt lpoly.toBitVec ⋆ R)
      (sep_mp (by ac_rfl) hmem) (by rw [← heq]; exact sep_mp (by ac_rfl) hmem) (sep_mp (by ac_rfl) hmem))
  rintro st ⟨hpc, res, hcan, hfp, hmont, hrsp, hdf', hsaved, hm⟩
  exact ⟨hpc, res, hcan, hfp, hmont, hrsp, hdf', hsaved, sep_mp (by ac_rfl) hm⟩

end P384.FieldAddSub
