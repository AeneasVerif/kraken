import P384.AsmD
import P384.AvxRules
import P384.SelectW5

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Std.ExtHashMap
open Kraken (WellFormedLayout)
open Kraken.X64
open Kraken.X64.Stack
open P384.MontCommon
open P384.OrdInstrRules
open P384.AvxRules
open P384.SelectW5 (select1 abstract_zmms get_xmm_setLegacy_ne get_ymm_set_ymm_ne get_ymm_set_xmm_ne
  bv32_ofNat_add_one bv32_ofNat_add_two bv32_beq_ofNat bv64_succ_sub_one bv64_ofNat_eq_zero_iff)

namespace P384.SelectW6

theorem select1_aff_rep (tbl : List RawAffinePoint) (pts : List AffinePoint)
    (hlen : tbl.length = pts.length)
    (hrep : ∀ i (hi : i < tbl.length), AffineRep tbl[i] (pts[i]'(hlen ▸ hi)))
    (idx : Nat) :
    AffineRep (select1 .zero tbl idx) (select1 0 pts idx) := by
  unfold select1
  by_cases h : 1 ≤ idx ∧ idx ≤ tbl.length
  · have h' : 1 ≤ idx ∧ idx ≤ pts.length := ⟨h.1, hlen ▸ h.2⟩
    simp only [h, h']
    exact hrep (idx - 1) (by omega)
  · have h' : ¬(1 ≤ idx ∧ idx ≤ pts.length) := by omega
    simp only [h, h', ↓reduceDIte]
    exact affineRep_zero

private theorem step_pand_abs {prog : Program} [WellFormedLayout prog] {k : Nat} {dst src : RegMm}
    (hd : prog[k]? = some (.instr (.avx .W64 .W128 (.pand (.avx (.xmm dst)) (.avx (.xmm src))))))
    {s : MachineData} {a b : BitVec 128} {post : @Post MachineState}
    (ha : s.zmms.get (.xmm dst) = a) (hb : s.zmms.get (.xmm src) = b)
    (hk : ∀ z' : RegZmms,
      z'.get (.xmm dst) = (a &&& b) →
      (∀ r : RegMm, r ≠ dst → z'.get (.xmm r) = s.zmms.get (.xmm r)) →
      Eventually (step1 prog.toExecutable) post ⟨{ s with zmms := z' }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ :=
  step_pand_rr hd (hk _ (by rw [get_xmm_setLegacy_self, ha, hb])
    (fun _ hr => get_xmm_setLegacy_ne _ hr.symm _))

private theorem step_por_abs {prog : Program} [WellFormedLayout prog] {k : Nat} {dst src : RegMm}
    (hd : prog[k]? = some (.instr (.avx .W64 .W128 (.por (.avx (.xmm dst)) (.avx (.xmm src))))))
    {s : MachineData} {a b : BitVec 128} {post : @Post MachineState}
    (ha : s.zmms.get (.xmm dst) = a) (hb : s.zmms.get (.xmm src) = b)
    (hk : ∀ z' : RegZmms,
      z'.get (.xmm dst) = (a ||| b) →
      (∀ r : RegMm, r ≠ dst → z'.get (.xmm r) = s.zmms.get (.xmm r)) →
      Eventually (step1 prog.toExecutable) post ⟨{ s with zmms := z' }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ :=
  step_por_rr hd (hk _ (by rw [get_xmm_setLegacy_self, ha, hb])
    (fun _ hr => get_xmm_setLegacy_ne _ hr.symm _))

private theorem step_vpand_abs {prog : Program} [WellFormedLayout prog] {k : Nat} {dst s1 s2 : RegMm}
    (hd : prog[k]? = some (.instr (.avx .W64 .W256 (.vpand (.avx (.ymm dst)) (.avx (.ymm s1)) (.avx (.ymm s2))))))
    {s : MachineData} {a b : BitVec 256} {post : @Post MachineState}
    (ha : s.zmms.get (.ymm s1) = a) (hb : s.zmms.get (.ymm s2) = b)
    (hk : ∀ z' : RegZmms,
      z'.get (.ymm dst) = (a &&& b) →
      (∀ r : RegMm, r ≠ dst → z'.get (.ymm r) = s.zmms.get (.ymm r)) →
      Eventually (step1 prog.toExecutable) post ⟨{ s with zmms := z' }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ :=
  step_vpand_rrr hd (hk _ (by rw [get_ymm_set_self, ha, hb])
    (fun _ hr => get_ymm_set_ymm_ne _ hr.symm _))

private theorem step_vpxor_abs {prog : Program} [WellFormedLayout prog] {k : Nat} {dst s1 s2 : RegMm}
    (hd : prog[k]? = some (.instr (.avx .W64 .W256 (.vpxor (.avx (.ymm dst)) (.avx (.ymm s1)) (.avx (.ymm s2))))))
    {s : MachineData} {a b : BitVec 256} {post : @Post MachineState}
    (ha : s.zmms.get (.ymm s1) = a) (hb : s.zmms.get (.ymm s2) = b)
    (hk : ∀ z' : RegZmms,
      z'.get (.ymm dst) = (a ^^^ b) →
      (∀ r : RegMm, r ≠ dst → z'.get (.ymm r) = s.zmms.get (.ymm r)) →
      Eventually (step1 prog.toExecutable) post ⟨{ s with zmms := z' }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ :=
  step_vpxor_rrr hd (hk _ (by rw [get_ymm_set_self, ha, hb])
    (fun _ hr => get_ymm_set_ymm_ne _ hr.symm _))

private theorem w6_nohw_len : AsmD.select_w6_nohw.length = 46 := rfl

private theorem w6_nohw_loop_step {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : AsmD.select_w6_nohw.IsInfixAt prog k)
    {idx : BitVec 32} {dst : BitVec 64} {post : @Post MachineState} :
    ∀ (rem : List RawAffinePoint) (k0 : Nat) (ptr : BitVec 64)
      (a0 a1 a2 a3 a4 a5 : BitVec 128) (s : MachineData) (R : DataMem → Prop),
      1 ≤ rem.length →
      k0 + rem.length ≤ 33 →
      ptr.toNat % 16 = 0 →
      s.regs.rax.toBitVec = BitVec.ofNat 64 rem.length →
      s.regs.rsi.toBitVec = ptr →
      s.regs.rdi.toBitVec = dst →
      s.zmms.get (.xmm .mm0) = broadcast4 1#32 →
      s.zmms.get (.xmm .mm1) = broadcast4 idx →
      s.zmms.get (.xmm .mm8) = broadcast4 (BitVec.ofNat 32 k0) →
      s.zmms.get (.xmm .mm2) = a0 → s.zmms.get (.xmm .mm3) = a1 →
      s.zmms.get (.xmm .mm4) = a2 → s.zmms.get (.xmm .mm5) = a3 →
      s.zmms.get (.xmm .mm6) = a4 → s.zmms.get (.xmm .mm7) = a5 →
      ((k0 ≤ idx.toNat ∧ idx.toNat < k0 + rem.length) →
        a0 = 0#128 ∧ a1 = 0#128 ∧ a2 = 0#128 ∧ a3 = 0#128 ∧ a4 = 0#128 ∧ a5 = 0#128) →
      (s.dmem =⋆ AffTableAt ptr rem ⋆ R) →
      (∀ (g : Reg64s) (z : RegZmms) (st' : StatusFlags),
        g.rsp = s.regs.rsp → g.rdi = s.regs.rdi →
        g.rbx = s.regs.rbx → g.rbp = s.regs.rbp →
        g.r12 = s.regs.r12 → g.r13 = s.regs.r13 →
        g.r14 = s.regs.r14 → g.r15 = s.regs.r15 →
        z.get (.xmm .mm2) = (if h : k0 ≤ idx.toNat ∧ idx.toNat < k0 + rem.length then rem[idx.toNat - k0].w0 else a0) →
        z.get (.xmm .mm3) = (if h : k0 ≤ idx.toNat ∧ idx.toNat < k0 + rem.length then rem[idx.toNat - k0].w1 else a1) →
        z.get (.xmm .mm4) = (if h : k0 ≤ idx.toNat ∧ idx.toNat < k0 + rem.length then rem[idx.toNat - k0].w2 else a2) →
        z.get (.xmm .mm5) = (if h : k0 ≤ idx.toNat ∧ idx.toNat < k0 + rem.length then rem[idx.toNat - k0].w3 else a3) →
        z.get (.xmm .mm6) = (if h : k0 ≤ idx.toNat ∧ idx.toNat < k0 + rem.length then rem[idx.toNat - k0].w4 else a4) →
        z.get (.xmm .mm7) = (if h : k0 ≤ idx.toNat ∧ idx.toNat < k0 + rem.length then rem[idx.toNat - k0].w5 else a5) →
        Eventually (step1 prog.toExecutable) post
          ⟨{ s with regs := g, zmms := z, status := st' }, prog.toExecutable.addrOf (k + 38)⟩) →
      Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf (k + 12)⟩ := by
  intro rem
  induction rem with
  | nil =>
    intro _ _ _ _ _ _ _ _ _ _ hlen
    simp at hlen
  | cons p rest ih =>
    intro k0 ptr a0 a1 a2 a3 a4 a5 s R
      _ hbound halign hrax hrsi hrdi hm0 hm1 hm8
      hm2 hm3 hm4 hm5 hm6 hm7 hzero hmem hcont
    have hmem_p : s.dmem =⋆
        Word128At ptr p.w0 ⋆ Word128At (ptr + 16#64) p.w1 ⋆ Word128At (ptr + 32#64) p.w2 ⋆
        Word128At (ptr + 48#64) p.w3 ⋆ Word128At (ptr + 64#64) p.w4 ⋆ Word128At (ptr + 80#64) p.w5 ⋆
        (AffTableAt (ptr + 96#64) rest ⋆ R) := by
      rw [AffTableAt, affAt_eq_w128x6] at hmem
      exact sep_mp (by sep_ac) hmem
    have hget_rsi : s.regs.get64 .rsi = ptr := hrsi
    have hstep := fun (i : Nat) (hi : i < 46) d (hd : AsmD.select_w6_nohw[i] = d) =>
      List.IsInfixAt.getElem?_eq hk (by rw [w6_nohw_len]; exact hi) hd
    let F := AffTableAt (ptr + 96#64) rest ⋆ R
    let mask : BitVec 128 := if decide (idx.toNat = k0) then BitVec.allOnes 128 else 0#128
    refine step_label (hstep 12 (by omega) _ rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
    refine step_movdqa_rr (hstep 13 (by omega) _ rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
    refine step_paddd_rr (hstep 14 (by omega) _ rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
    refine step_pcmpeqd_rr (hstep 15 (by omega) _ rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
    refine abstract_zmms fun zm hzm => ?_
    have hzm_15 : zm.get (.xmm .mm15) = mask := by
      rw [hzm, get_xmm_setLegacy_self, get_xmm_setLegacy_ne _ (by decide), get_xmm_setLegacy_self,
          get_xmm_setLegacy_ne _ (by decide), get_xmm_setLegacy_ne _ (by decide),
          hm8, hm1, pcmpeqd_broadcast4, bv32_beq_ofNat (by omega)]
    have hzm_8 : zm.get (.xmm .mm8) = broadcast4 (BitVec.ofNat 32 (k0 + 1)) := by
      rw [hzm, get_xmm_setLegacy_ne _ (by decide), get_xmm_setLegacy_self,
          get_xmm_setLegacy_ne _ (by decide), get_xmm_setLegacy_ne _ (by decide),
          hm8, hm0, paddd_broadcast4, bv32_ofNat_add_one]
    have hzm_o (r : RegMm) (h8 : r ≠ .mm8) (h15 : r ≠ .mm15) : zm.get (.xmm r) = s.zmms.get (.xmm r) := by
      rw [hzm, get_xmm_setLegacy_ne _ h15.symm, get_xmm_setLegacy_ne _ h8.symm, get_xmm_setLegacy_ne _ h15.symm]
    clear hzm
    refine step_movdqa_rm (hstep 16 (by omega) _ rfl) (val := p.w0)
      (R := Word128At (ptr + 16#64) p.w1 ⋆ Word128At (ptr + 32#64) p.w2 ⋆
        Word128At (ptr + 48#64) p.w3 ⋆ Word128At (ptr + 64#64) p.w4 ⋆ Word128At (ptr + 80#64) p.w5 ⋆ F)
      (by dsimp only; rw [hget_rsi, show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]; exact halign)
      (by dsimp only [F]; rw [hget_rsi, show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]
          exact sep_mp (by sep_ac) hmem_p) ?_
    rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
    refine step_movdqa_rm (hstep 17 (by omega) _ rfl) (val := p.w1)
      (R := Word128At ptr p.w0 ⋆ Word128At (ptr + 32#64) p.w2 ⋆
        Word128At (ptr + 48#64) p.w3 ⋆ Word128At (ptr + 64#64) p.w4 ⋆ Word128At (ptr + 80#64) p.w5 ⋆ F)
      (by dsimp only; rw [hget_rsi]; exact aligned16_add halign (by decide))
      (by dsimp only [F]; rw [hget_rsi, show (16 : Int64).toBitVec = 16#64 from rfl]; exact sep_mp (by sep_ac) hmem_p) ?_
    rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
    refine step_movdqa_rm (hstep 18 (by omega) _ rfl) (val := p.w2)
      (R := Word128At ptr p.w0 ⋆ Word128At (ptr + 16#64) p.w1 ⋆
        Word128At (ptr + 48#64) p.w3 ⋆ Word128At (ptr + 64#64) p.w4 ⋆ Word128At (ptr + 80#64) p.w5 ⋆ F)
      (by dsimp only; rw [hget_rsi]; exact aligned16_add halign (by decide))
      (by dsimp only [F]; rw [hget_rsi, show (32 : Int64).toBitVec = 32#64 from rfl]; exact sep_mp (by sep_ac) hmem_p) ?_
    rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
    refine step_movdqa_rm (hstep 19 (by omega) _ rfl) (val := p.w3)
      (R := Word128At ptr p.w0 ⋆ Word128At (ptr + 16#64) p.w1 ⋆ Word128At (ptr + 32#64) p.w2 ⋆
        Word128At (ptr + 64#64) p.w4 ⋆ Word128At (ptr + 80#64) p.w5 ⋆ F)
      (by dsimp only; rw [hget_rsi]; exact aligned16_add halign (by decide))
      (by dsimp only [F]; rw [hget_rsi, show (48 : Int64).toBitVec = 48#64 from rfl]; exact sep_mp (by sep_ac) hmem_p) ?_
    rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
    refine step_movdqa_rm (hstep 20 (by omega) _ rfl) (val := p.w4)
      (R := Word128At ptr p.w0 ⋆ Word128At (ptr + 16#64) p.w1 ⋆ Word128At (ptr + 32#64) p.w2 ⋆
        Word128At (ptr + 48#64) p.w3 ⋆ Word128At (ptr + 80#64) p.w5 ⋆ F)
      (by dsimp only; rw [hget_rsi]; exact aligned16_add halign (by decide))
      (by dsimp only [F]; rw [hget_rsi, show (64 : Int64).toBitVec = 64#64 from rfl]; exact sep_mp (by sep_ac) hmem_p) ?_
    rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
    refine step_movdqa_rm (hstep 21 (by omega) _ rfl) (val := p.w5)
      (R := Word128At ptr p.w0 ⋆ Word128At (ptr + 16#64) p.w1 ⋆ Word128At (ptr + 32#64) p.w2 ⋆
        Word128At (ptr + 48#64) p.w3 ⋆ Word128At (ptr + 64#64) p.w4 ⋆ F)
      (by dsimp only; rw [hget_rsi]; exact aligned16_add halign (by decide))
      (by dsimp only [F]; rw [hget_rsi, show (80 : Int64).toBitVec = 80#64 from rfl]; exact sep_mp (by sep_ac) hmem_p) ?_
    rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
    refine step_lea_disp (hstep 22 (by omega) _ rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
    refine abstract_zmms fun z0 hz0 => ?_
    have hz0_15 : z0.get (.xmm .mm15) = mask := by
      rw [hz0, get_xmm_setLegacy_ne _ (by decide), get_xmm_setLegacy_ne _ (by decide),
          get_xmm_setLegacy_ne _ (by decide), get_xmm_setLegacy_ne _ (by decide),
          get_xmm_setLegacy_ne _ (by decide), get_xmm_setLegacy_ne _ (by decide), hzm_15]
    have hz0_8 : z0.get (.xmm .mm8) = broadcast4 (BitVec.ofNat 32 (k0 + 1)) := by
      rw [hz0, get_xmm_setLegacy_ne _ (by decide), get_xmm_setLegacy_ne _ (by decide),
          get_xmm_setLegacy_ne _ (by decide), get_xmm_setLegacy_ne _ (by decide),
          get_xmm_setLegacy_ne _ (by decide), get_xmm_setLegacy_ne _ (by decide), hzm_8]
    have hz0_9  : z0.get (.xmm .mm9)  = p.w0 := by
      rw [hz0, get_xmm_setLegacy_ne _ (by decide), get_xmm_setLegacy_ne _ (by decide),
          get_xmm_setLegacy_ne _ (by decide), get_xmm_setLegacy_ne _ (by decide),
          get_xmm_setLegacy_ne _ (by decide), get_xmm_setLegacy_self]
    have hz0_10 : z0.get (.xmm .mm10) = p.w1 := by
      rw [hz0, get_xmm_setLegacy_ne _ (by decide), get_xmm_setLegacy_ne _ (by decide),
          get_xmm_setLegacy_ne _ (by decide), get_xmm_setLegacy_ne _ (by decide), get_xmm_setLegacy_self]
    have hz0_11 : z0.get (.xmm .mm11) = p.w2 := by
      rw [hz0, get_xmm_setLegacy_ne _ (by decide), get_xmm_setLegacy_ne _ (by decide),
          get_xmm_setLegacy_ne _ (by decide), get_xmm_setLegacy_self]
    have hz0_12 : z0.get (.xmm .mm12) = p.w3 := by
      rw [hz0, get_xmm_setLegacy_ne _ (by decide), get_xmm_setLegacy_ne _ (by decide), get_xmm_setLegacy_self]
    have hz0_13 : z0.get (.xmm .mm13) = p.w4 := by
      rw [hz0, get_xmm_setLegacy_ne _ (by decide), get_xmm_setLegacy_self]
    have hz0_14 : z0.get (.xmm .mm14) = p.w5 := by
      rw [hz0, get_xmm_setLegacy_self]
    have hz0_lo (r : RegMm) (h8 : r ≠ .mm8) (h9 : r ≠ .mm9) (h10 : r ≠ .mm10) (h11 : r ≠ .mm11)
        (h12 : r ≠ .mm12) (h13 : r ≠ .mm13) (h14 : r ≠ .mm14) (h15 : r ≠ .mm15) :
        z0.get (.xmm r) = s.zmms.get (.xmm r) := by
      rw [hz0, get_xmm_setLegacy_ne _ h14.symm, get_xmm_setLegacy_ne _ h13.symm,
          get_xmm_setLegacy_ne _ h12.symm, get_xmm_setLegacy_ne _ h11.symm,
          get_xmm_setLegacy_ne _ h10.symm, get_xmm_setLegacy_ne _ h9.symm, hzm_o r h8 h15]
    clear hz0
    refine step_pand_abs (hstep 23 (by omega) _ rfl) hz0_9 hz0_15 fun z1 h1a h1o => ?_
    rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
    refine step_pand_abs (hstep 24 (by omega) _ rfl)
      (by rw [h1o .mm10 (by decide), hz0_10]) (by rw [h1o .mm15 (by decide), hz0_15]) fun z2 h2a h2o => ?_
    rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
    refine step_por_abs (hstep 25 (by omega) _ rfl)
      (by rw [h2o .mm2 (by decide), h1o .mm2 (by decide),
              hz0_lo .mm2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hm2])
      (by rw [h2o .mm9 (by decide), h1a]) fun z3 h3a h3o => ?_
    rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
    refine step_pand_abs (hstep 26 (by omega) _ rfl)
      (by rw [h3o .mm11 (by decide), h2o .mm11 (by decide), h1o .mm11 (by decide), hz0_11])
      (by rw [h3o .mm15 (by decide), h2o .mm15 (by decide), h1o .mm15 (by decide), hz0_15]) fun z4 h4a h4o => ?_
    rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
    refine step_por_abs (hstep 27 (by omega) _ rfl)
      (by rw [h4o .mm3 (by decide), h3o .mm3 (by decide), h2o .mm3 (by decide), h1o .mm3 (by decide),
              hz0_lo .mm3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hm3])
      (by rw [h4o .mm10 (by decide), h3o .mm10 (by decide), h2a]) fun z5 h5a h5o => ?_
    rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
    refine step_pand_abs (hstep 28 (by omega) _ rfl)
      (by rw [h5o .mm12 (by decide), h4o .mm12 (by decide), h3o .mm12 (by decide),
              h2o .mm12 (by decide), h1o .mm12 (by decide), hz0_12])
      (by rw [h5o .mm15 (by decide), h4o .mm15 (by decide), h3o .mm15 (by decide),
              h2o .mm15 (by decide), h1o .mm15 (by decide), hz0_15]) fun z6 h6a h6o => ?_
    rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
    refine step_por_abs (hstep 29 (by omega) _ rfl)
      (by rw [h6o .mm4 (by decide), h5o .mm4 (by decide), h4o .mm4 (by decide),
              h3o .mm4 (by decide), h2o .mm4 (by decide), h1o .mm4 (by decide),
              hz0_lo .mm4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hm4])
      (by rw [h6o .mm11 (by decide), h5o .mm11 (by decide), h4a]) fun z7 h7a h7o => ?_
    rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
    refine step_pand_abs (hstep 30 (by omega) _ rfl)
      (by rw [h7o .mm13 (by decide), h6o .mm13 (by decide), h5o .mm13 (by decide),
              h4o .mm13 (by decide), h3o .mm13 (by decide), h2o .mm13 (by decide),
              h1o .mm13 (by decide), hz0_13])
      (by rw [h7o .mm15 (by decide), h6o .mm15 (by decide), h5o .mm15 (by decide),
              h4o .mm15 (by decide), h3o .mm15 (by decide), h2o .mm15 (by decide),
              h1o .mm15 (by decide), hz0_15]) fun z8 h8a h8o => ?_
    rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
    refine step_por_abs (hstep 31 (by omega) _ rfl)
      (by rw [h8o .mm5 (by decide), h7o .mm5 (by decide), h6o .mm5 (by decide),
              h5o .mm5 (by decide), h4o .mm5 (by decide), h3o .mm5 (by decide),
              h2o .mm5 (by decide), h1o .mm5 (by decide),
              hz0_lo .mm5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hm5])
      (by rw [h8o .mm12 (by decide), h7o .mm12 (by decide), h6a]) fun z9 h9a h9o => ?_
    rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
    refine step_pand_abs (hstep 32 (by omega) _ rfl)
      (by rw [h9o .mm14 (by decide), h8o .mm14 (by decide), h7o .mm14 (by decide),
              h6o .mm14 (by decide), h5o .mm14 (by decide), h4o .mm14 (by decide),
              h3o .mm14 (by decide), h2o .mm14 (by decide), h1o .mm14 (by decide), hz0_14])
      (by rw [h9o .mm15 (by decide), h8o .mm15 (by decide), h7o .mm15 (by decide),
              h6o .mm15 (by decide), h5o .mm15 (by decide), h4o .mm15 (by decide),
              h3o .mm15 (by decide), h2o .mm15 (by decide), h1o .mm15 (by decide), hz0_15])
      fun z10 h10a h10o => ?_
    rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
    refine step_por_abs (hstep 33 (by omega) _ rfl)
      (by rw [h10o .mm6 (by decide), h9o .mm6 (by decide), h8o .mm6 (by decide),
              h7o .mm6 (by decide), h6o .mm6 (by decide), h5o .mm6 (by decide),
              h4o .mm6 (by decide), h3o .mm6 (by decide), h2o .mm6 (by decide),
              h1o .mm6 (by decide),
              hz0_lo .mm6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hm6])
      (by rw [h10o .mm13 (by decide), h9o .mm13 (by decide), h8a]) fun z11 h11a h11o => ?_
    rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
    refine step_prefetcht0 (hstep 34 (by omega) _ rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
    refine step_por_abs (hstep 35 (by omega) _ rfl)
      (by rw [h11o .mm7 (by decide), h10o .mm7 (by decide), h9o .mm7 (by decide),
              h8o .mm7 (by decide), h7o .mm7 (by decide), h6o .mm7 (by decide),
              h5o .mm7 (by decide), h4o .mm7 (by decide), h3o .mm7 (by decide),
              h2o .mm7 (by decide), h1o .mm7 (by decide),
              hz0_lo .mm7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hm7])
      (by rw [h11o .mm14 (by decide), h10a]) fun z12 h12a h12o => ?_
    rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
    refine step_dec_r (hstep 36 (by omega) _ rfl) ?_
    intro st' hzf; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
    have hrax' : s.regs.get64 .rax - 1#64 = BitVec.ofNat 64 rest.length := by
      change s.regs.rax.toBitVec - 1#64 = _; rw [hrax, List.length_cons, bv64_succ_sub_one]
    have hzf' : st'.zf = decide (rest.length = 0) := by
      rw [hzf]; dsimp only [Reg64s.set64, Reg64s.get64]
      rw [show s.regs.rax.toBitVec - 1#64 = BitVec.ofNat 64 rest.length from hrax',
          bv64_ofNat_eq_zero_iff (by simp at hbound; omega)]
    have hb_acc (a v : BitVec 128) (hz : idx.toNat = k0 → a = 0#128) :
        a ||| (v &&& mask) = if idx.toNat = k0 then v else a := by
      dsimp only [mask]; rw [mask_select_or]
      by_cases he : idx.toNat = k0
      · simp [he, hz he]
      · simp [he]
    have hz_here : idx.toNat = k0 →
        a0 = 0#128 ∧ a1 = 0#128 ∧ a2 = 0#128 ∧ a3 = 0#128 ∧ a4 = 0#128 ∧ a5 = 0#128 := fun he =>
      hzero ⟨by omega, by simp; omega⟩
    have hf0 : z12.get (.xmm .mm2) = if idx.toNat = k0 then p.w0 else a0 := by
      rw [h12o .mm2 (by decide), h11o .mm2 (by decide), h10o .mm2 (by decide),
          h9o .mm2 (by decide), h8o .mm2 (by decide), h7o .mm2 (by decide),
          h6o .mm2 (by decide), h5o .mm2 (by decide), h4o .mm2 (by decide), h3a]
      exact hb_acc _ _ (fun h => (hz_here h).1)
    have hf1 : z12.get (.xmm .mm3) = if idx.toNat = k0 then p.w1 else a1 := by
      rw [h12o .mm3 (by decide), h11o .mm3 (by decide), h10o .mm3 (by decide),
          h9o .mm3 (by decide), h8o .mm3 (by decide), h7o .mm3 (by decide),
          h6o .mm3 (by decide), h5a]
      exact hb_acc _ _ (fun h => (hz_here h).2.1)
    have hf2 : z12.get (.xmm .mm4) = if idx.toNat = k0 then p.w2 else a2 := by
      rw [h12o .mm4 (by decide), h11o .mm4 (by decide), h10o .mm4 (by decide),
          h9o .mm4 (by decide), h8o .mm4 (by decide), h7a]
      exact hb_acc _ _ (fun h => (hz_here h).2.2.1)
    have hf3 : z12.get (.xmm .mm5) = if idx.toNat = k0 then p.w3 else a3 := by
      rw [h12o .mm5 (by decide), h11o .mm5 (by decide), h10o .mm5 (by decide), h9a]
      exact hb_acc _ _ (fun h => (hz_here h).2.2.2.1)
    have hf4 : z12.get (.xmm .mm6) = if idx.toNat = k0 then p.w4 else a4 := by
      rw [h12o .mm6 (by decide), h11a]
      exact hb_acc _ _ (fun h => (hz_here h).2.2.2.2.1)
    have hf5 : z12.get (.xmm .mm7) = if idx.toNat = k0 then p.w5 else a5 := by
      rw [h12a]; exact hb_acc _ _ (fun h => (hz_here h).2.2.2.2.2)
    have hconst (r : RegMm)
        (h2 : r ≠ .mm2) (h3 : r ≠ .mm3) (h4 : r ≠ .mm4) (h5 : r ≠ .mm5) (h6 : r ≠ .mm6) (h7 : r ≠ .mm7)
        (h9 : r ≠ .mm9) (h10 : r ≠ .mm10) (h11 : r ≠ .mm11) (h12 : r ≠ .mm12) (h13 : r ≠ .mm13) (h14 : r ≠ .mm14) :
        z12.get (.xmm r) = z0.get (.xmm r) := by
      rw [h12o r h7, h11o r h6, h10o r h14, h9o r h5, h8o r h13, h7o r h4,
          h6o r h12, h5o r h3, h4o r h11, h3o r h2, h2o r h10, h1o r h9]
    cases rest with
    | nil =>
      refine step_jnz_fallthrough (hstep 37 (by omega) _ rfl) (by simpa using hzf') ?_
      rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
      refine hcont _ z12 st' rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_ ?_ ?_
      · rw [hf0]; by_cases he : idx.toNat = k0 <;> simp [he]; omega
      · rw [hf1]; by_cases he : idx.toNat = k0 <;> simp [he]; omega
      · rw [hf2]; by_cases he : idx.toNat = k0 <;> simp [he]; omega
      · rw [hf3]; by_cases he : idx.toNat = k0 <;> simp [he]; omega
      · rw [hf4]; by_cases he : idx.toNat = k0 <;> simp [he]; omega
      · rw [hf5]; by_cases he : idx.toNat = k0 <;> simp [he]; omega
    | cons q qs =>
      refine step_jnz_taken (hstep 37 (by omega) _ rfl) (Kraken.label?_of_infix hk (i := 12) (by decide) rfl) (by simp [hzf']) ?_
      refine ih (k0 + 1) (ptr + 96#64)
        (if idx.toNat = k0 then p.w0 else a0) (if idx.toNat = k0 then p.w1 else a1)
        (if idx.toNat = k0 then p.w2 else a2) (if idx.toNat = k0 then p.w3 else a3)
        (if idx.toNat = k0 then p.w4 else a4) (if idx.toNat = k0 then p.w5 else a5)
        _ (AffAt ptr p ⋆ R)
        (by simp) (by simp at hbound ⊢; omega) (aligned16_add halign (by decide))
        (by dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]; exact hrax')
        (by dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]; rw [hrsi]; rfl)
        (by exact hrdi)
        (by rw [hconst .mm0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                hz0_lo .mm0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hm0])
        (by rw [hconst .mm1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                hz0_lo .mm1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hm1])
        (by rw [hconst .mm8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hz0_8])
        hf0 hf1 hf2 hf3 hf4 hf5
        (fun hr => by
          have hne : idx.toNat ≠ k0 := by omega
          have hz := hzero ⟨by omega, by simp at hr ⊢; omega⟩
          simp [hne, hz])
        (by dsimp only; rw [AffTableAt] at hmem; exact sep_mp (by sep_ac) hmem)
        (fun g z st'' hrsp' hrdi' hrbx' hrbp' hr12' hr13' hr14' hr15'
            hz2 hz3 hz4 hz5 hz6 hz7 => by
          have hmerge (f : RawAffinePoint → BitVec 128) (a : BitVec 128) :
              (if h : k0 + 1 ≤ idx.toNat ∧ idx.toNat < k0 + 1 + (q :: qs).length
               then f ((q :: qs)[idx.toNat - (k0 + 1)])
               else (if idx.toNat = k0 then f p else a)) =
              (if h : k0 ≤ idx.toNat ∧ idx.toNat < k0 + (p :: q :: qs).length
               then f ((p :: q :: qs)[idx.toNat - k0]) else a) := by
            by_cases he : idx.toNat = k0
            · have h1 : ¬(k0 + 1 ≤ idx.toNat ∧ idx.toNat < k0 + 1 + (q :: qs).length) := by omega
              have h2 : k0 ≤ idx.toNat ∧ idx.toNat < k0 + (p :: q :: qs).length := by simp; omega
              rw [dite_eq_right h1, ite_eq_left he, dite_eq_left h2]; simp only [he, Nat.sub_self]; rfl
            · by_cases hr : k0 + 1 ≤ idx.toNat ∧ idx.toNat < k0 + 1 + (q :: qs).length
              · have h2 : k0 ≤ idx.toNat ∧ idx.toNat < k0 + (p :: q :: qs).length := by
                  simp at hr ⊢; omega
                rw [dite_eq_left hr, dite_eq_left h2]
                have hidx : idx.toNat - k0 = (idx.toNat - (k0 + 1)) + 1 := by omega
                simp only [hidx]; rfl
              · have h2 : ¬(k0 ≤ idx.toNat ∧ idx.toNat < k0 + (p :: q :: qs).length) := by
                  simp at hr ⊢; omega
                rw [dite_eq_right hr, ite_eq_right he, dite_eq_right h2]
          apply hcont g z st'' hrsp' hrdi' hrbx' hrbp' hr12' hr13' hr14' hr15'
          · rw [hz2]; exact hmerge RawAffinePoint.w0 a0
          · rw [hz3]; exact hmerge RawAffinePoint.w1 a1
          · rw [hz4]; exact hmerge RawAffinePoint.w2 a2
          · rw [hz5]; exact hmerge RawAffinePoint.w3 a3
          · rw [hz6]; exact hmerge RawAffinePoint.w4 a4
          · rw [hz7]; exact hmerge RawAffinePoint.w5 a5)

theorem select_w6_nohw_core {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : AsmD.select_w6_nohw.IsInfixAt prog k)
    {lone ra : Int64} (hlone : prog.toExecutable.labels.label? ".LOne" = some lone)
    (hlone_align : lone.toBitVec.toNat % 16 = 0)
    {t : MachineData} {tbl : List RawAffinePoint} {old : RawAffinePoint}
    {P R_one R_tbl R_write : DataMem → Prop}
    (hlen : tbl.length = 32)
    (htbl_align : t.regs.rsi.toBitVec.toNat % 16 = 0)
    (hdf : t.df = false)
    (hmem : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve 0 t.regs.rsp.toBitVec ⋆ P))
    (hp_one : ∀ m0, P m0 → m0 =⋆ LOne128At lone.toBitVec ⋆ R_one)
    (hp_tbl : ∀ m0, P m0 → m0 =⋆ AffTableAt t.regs.rsi.toBitVec tbl ⋆ R_tbl)
    (hp_write : ∀ m0, P m0 → m0 =⋆ AffAt t.regs.rdi.toBitVec old ⋆ R_write) :
    let idx := (t.regs.rdx.toBitVec.take 32).toNat
    let res := select1 .zero tbl idx
    Eventually (step1 prog.toExecutable)
      (fun st => st.pc = ra ∧
        st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧
        st.data.df = false ∧
        SysV.SavedRegs t st.data ∧
        st.data.dmem =⋆ Owned 8 t.regs.rsp.toBitVec ⋆
          (Reserve 0 t.regs.rsp.toBitVec ⋆ (AffAt t.regs.rdi.toBitVec res ⋆ R_write)))
      ⟨t, prog.toExecutable.addrOf k⟩ := by
  let idx32 : BitVec 32 := t.regs.rdx.toBitVec.take 32
  let dst := t.regs.rdi.toBitVec
  let res := select1 .zero tbl idx32.toNat
  have hstep := fun (i : Nat) (hi : i < 46) d (hd : AsmD.select_w6_nohw[i] = d) =>
    List.IsInfixAt.getElem?_eq hk (by rw [w6_nohw_len]; exact hi) hd
  have hm_one : t.dmem =⋆ LOne128At lone.toBitVec ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ Reserve 0 t.regs.rsp.toBitVec ⋆ R_one) :=
    sep_mp (by sep_ac) (sep_lift_right (fun _ h => sep_lift_right hp_one (sep_mp (sep_comm _ _) h)) (sep_mp (sep_comm _ _) hmem))
  have hm_tbl : t.dmem =⋆ AffTableAt t.regs.rsi.toBitVec tbl ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ Reserve 0 t.regs.rsp.toBitVec ⋆ R_tbl) :=
    sep_mp (by sep_ac) (sep_lift_right (fun _ h => sep_lift_right hp_tbl (sep_mp (sep_comm _ _) h)) (sep_mp (sep_comm _ _) hmem))
  have hm_w : t.dmem =⋆
      Word128At dst old.w0 ⋆ Word128At (dst + 16#64) old.w1 ⋆ Word128At (dst + 32#64) old.w2 ⋆
      Word128At (dst + 48#64) old.w3 ⋆ Word128At (dst + 64#64) old.w4 ⋆ Word128At (dst + 80#64) old.w5 ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ Reserve 0 t.regs.rsp.toBitVec ⋆ R_write) := by
    have h1 := sep_lift_right (fun _ h => sep_lift_right hp_write (sep_mp (sep_comm _ _) h)) (sep_mp (sep_comm _ _) hmem)
    rw [affAt_eq_w128x6] at h1
    exact sep_mp (by sep_ac) h1
  refine step_label (hstep 0 (by omega) _ rfl) ?_
  refine step_movdqa_r_rip (hstep 1 (by omega) _ rfl) hlone hlone_align (val := broadcast4 1#32) hm_one ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_movd_r32_xmm (hstep 2 (by omega) _ rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine abstract_zmms fun za hza => ?_
  have hza0 : za.get (.xmm .mm0) = broadcast4 1#32 := by
    rw [hza, get_xmm_setLegacy_ne _ (by decide), get_xmm_setLegacy_self]
  have hza1 : za.get (.xmm .mm1) = idx32.zeroExtend 128 := by
    rw [hza, get_xmm_setLegacy_self]; rfl
  clear hza
  refine step_pxor_self (hstep 3 (by omega) _ rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_pxor_self (hstep 4 (by omega) _ rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_pxor_self (hstep 5 (by omega) _ rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_pxor_self (hstep 6 (by omega) _ rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_pxor_self (hstep 7 (by omega) _ rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_pxor_self (hstep 8 (by omega) _ rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine abstract_zmms fun zb hzb => ?_
  have hzb_o (r : RegMm) (h2 : r ≠ .mm2) (h3 : r ≠ .mm3) (h4 : r ≠ .mm4)
      (h5 : r ≠ .mm5) (h6 : r ≠ .mm6) (h7 : r ≠ .mm7) : zb.get (.xmm r) = za.get (.xmm r) := by
    rw [hzb, get_xmm_setLegacy_ne _ h7.symm, get_xmm_setLegacy_ne _ h6.symm,
        get_xmm_setLegacy_ne _ h5.symm, get_xmm_setLegacy_ne _ h4.symm,
        get_xmm_setLegacy_ne _ h3.symm, get_xmm_setLegacy_ne _ h2.symm]
  have hzb2 : zb.get (.xmm .mm2) = 0#128 := by
    rw [hzb, get_xmm_setLegacy_ne _ (by decide), get_xmm_setLegacy_ne _ (by decide),
        get_xmm_setLegacy_ne _ (by decide), get_xmm_setLegacy_ne _ (by decide),
        get_xmm_setLegacy_ne _ (by decide), get_xmm_setLegacy_self]
  have hzb3 : zb.get (.xmm .mm3) = 0#128 := by
    rw [hzb, get_xmm_setLegacy_ne _ (by decide), get_xmm_setLegacy_ne _ (by decide),
        get_xmm_setLegacy_ne _ (by decide), get_xmm_setLegacy_ne _ (by decide), get_xmm_setLegacy_self]
  have hzb4 : zb.get (.xmm .mm4) = 0#128 := by
    rw [hzb, get_xmm_setLegacy_ne _ (by decide), get_xmm_setLegacy_ne _ (by decide),
        get_xmm_setLegacy_ne _ (by decide), get_xmm_setLegacy_self]
  have hzb5 : zb.get (.xmm .mm5) = 0#128 := by
    rw [hzb, get_xmm_setLegacy_ne _ (by decide), get_xmm_setLegacy_ne _ (by decide), get_xmm_setLegacy_self]
  have hzb6 : zb.get (.xmm .mm6) = 0#128 := by
    rw [hzb, get_xmm_setLegacy_ne _ (by decide), get_xmm_setLegacy_self]
  have hzb7 : zb.get (.xmm .mm7) = 0#128 := by
    rw [hzb, get_xmm_setLegacy_self]
  clear hzb
  refine step_movdqa_rr (hstep 9 (by omega) _ rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_pshufd_ri (hstep 10 (by omega) _ rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine abstract_zmms fun zc hzc => ?_
  have hzc_o (r : RegMm) (h1 : r ≠ .mm1) (h8 : r ≠ .mm8) : zc.get (.xmm r) = zb.get (.xmm r) := by
    rw [hzc, get_xmm_setLegacy_ne _ h1.symm, get_xmm_setLegacy_ne _ h8.symm]
  have hzc1 : zc.get (.xmm .mm1) = broadcast4 idx32 := by
    rw [hzc, get_xmm_setLegacy_self, get_xmm_setLegacy_ne _ (by decide),
        hzb_o .mm1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hza1]
    exact pshufd_0_zeroExtend idx32
  have hzc8 : zc.get (.xmm .mm8) = broadcast4 (BitVec.ofNat 32 1) := by
    rw [hzc, get_xmm_setLegacy_ne _ (by decide), get_xmm_setLegacy_self,
        hzb_o .mm0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hza0]
  clear hzc
  refine step_mov_ri (hstep 11 (by omega) _ rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine w6_nohw_loop_step hk tbl 1 t.regs.rsi.toBitVec
    0#128 0#128 0#128 0#128 0#128 0#128 _ _
    (by omega) (by omega) htbl_align (by rw [hlen]; rfl) rfl rfl
    (by rw [hzc_o .mm0 (by decide) (by decide),
            hzb_o .mm0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hza0])
    hzc1 hzc8
    (by rw [hzc_o .mm2 (by decide) (by decide), hzb2])
    (by rw [hzc_o .mm3 (by decide) (by decide), hzb3])
    (by rw [hzc_o .mm4 (by decide) (by decide), hzb4])
    (by rw [hzc_o .mm5 (by decide) (by decide), hzb5])
    (by rw [hzc_o .mm6 (by decide) (by decide), hzb6])
    (by rw [hzc_o .mm7 (by decide) (by decide), hzb7])
    (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (by exact hm_tbl) ?_
  intro g z st' hrsp hrdi hrbx hrbp hr12 hr13 hr14 hr15 hz2 hz3 hz4 hz5 hz6 hz7
  dsimp only [Reg64s.set64] at hrsp hrdi hrbx hrbp hr12 hr13 hr14 hr15
  have ⟨hw0, hw1, hw2, hw3, hw4, hw5⟩ := aff_zero_ws
  have hsel (f : RawAffinePoint → BitVec 128) (hf0 : f .zero = 0#128) :
      (if h : 1 ≤ idx32.toNat ∧ idx32.toNat < 1 + tbl.length
       then f (tbl[idx32.toNat - 1]) else 0#128) = f res := by
    dsimp only [res, select1]
    by_cases h : 1 ≤ idx32.toNat ∧ idx32.toNat ≤ tbl.length
    · have h' : 1 ≤ idx32.toNat ∧ idx32.toNat < 1 + tbl.length := by omega
      simp [h, h']
    · have h' : ¬(1 ≤ idx32.toNat ∧ idx32.toNat < 1 + tbl.length) := by omega
      simp [h, h', hf0]
  rw [hsel _ hw0] at hz2; rw [hsel _ hw1] at hz3; rw [hsel _ hw2] at hz4
  rw [hsel _ hw3] at hz5; rw [hsel _ hw4] at hz6; rw [hsel _ hw5] at hz7
  have hdi_bv : g.get64 .rdi = dst := congrArg UInt64.toBitVec hrdi
  let F := RetCell ra t.regs.rsp.toBitVec ⋆ Reserve 0 t.regs.rsp.toBitVec ⋆ R_write
  refine step_movdqu_mr (hstep 38 (by omega) _ rfl) (old := old.w0)
    (R := Word128At (dst + 16#64) old.w1 ⋆ Word128At (dst + 32#64) old.w2 ⋆
      Word128At (dst + 48#64) old.w3 ⋆ Word128At (dst + 64#64) old.w4 ⋆
      Word128At (dst + 80#64) old.w5 ⋆ F)
    (by dsimp only [F]; rw [hdi_bv, show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]
        exact sep_mp (by sep_ac) hm_w) fun m0 hm0 => ?_
  rw [hdi_bv, show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero, hz2] at hm0
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_movdqu_mr (hstep 39 (by omega) _ rfl) (old := old.w1)
    (R := Word128At dst res.w0 ⋆ Word128At (dst + 32#64) old.w2 ⋆
      Word128At (dst + 48#64) old.w3 ⋆ Word128At (dst + 64#64) old.w4 ⋆
      Word128At (dst + 80#64) old.w5 ⋆ F)
    (by rw [hdi_bv, show (16 : Int64).toBitVec = 16#64 from rfl]; exact sep_mp (by sep_ac) hm0) fun m1 hm1 => ?_
  rw [hdi_bv, show (16 : Int64).toBitVec = 16#64 from rfl, hz3] at hm1; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_movdqu_mr (hstep 40 (by omega) _ rfl) (old := old.w2)
    (R := Word128At dst res.w0 ⋆ Word128At (dst + 16#64) res.w1 ⋆
      Word128At (dst + 48#64) old.w3 ⋆ Word128At (dst + 64#64) old.w4 ⋆
      Word128At (dst + 80#64) old.w5 ⋆ F)
    (by rw [hdi_bv, show (32 : Int64).toBitVec = 32#64 from rfl]; exact sep_mp (by sep_ac) hm1) fun m2 hm2 => ?_
  rw [hdi_bv, show (32 : Int64).toBitVec = 32#64 from rfl, hz4] at hm2; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_movdqu_mr (hstep 41 (by omega) _ rfl) (old := old.w3)
    (R := Word128At dst res.w0 ⋆ Word128At (dst + 16#64) res.w1 ⋆ Word128At (dst + 32#64) res.w2 ⋆
      Word128At (dst + 64#64) old.w4 ⋆ Word128At (dst + 80#64) old.w5 ⋆ F)
    (by rw [hdi_bv, show (48 : Int64).toBitVec = 48#64 from rfl]; exact sep_mp (by sep_ac) hm2) fun m3 hm3 => ?_
  rw [hdi_bv, show (48 : Int64).toBitVec = 48#64 from rfl, hz5] at hm3; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_movdqu_mr (hstep 42 (by omega) _ rfl) (old := old.w4)
    (R := Word128At dst res.w0 ⋆ Word128At (dst + 16#64) res.w1 ⋆ Word128At (dst + 32#64) res.w2 ⋆
      Word128At (dst + 48#64) res.w3 ⋆ Word128At (dst + 80#64) old.w5 ⋆ F)
    (by rw [hdi_bv, show (64 : Int64).toBitVec = 64#64 from rfl]; exact sep_mp (by sep_ac) hm3) fun m4 hm4 => ?_
  rw [hdi_bv, show (64 : Int64).toBitVec = 64#64 from rfl, hz6] at hm4; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_movdqu_mr (hstep 43 (by omega) _ rfl) (old := old.w5)
    (R := Word128At dst res.w0 ⋆ Word128At (dst + 16#64) res.w1 ⋆ Word128At (dst + 32#64) res.w2 ⋆
      Word128At (dst + 48#64) res.w3 ⋆ Word128At (dst + 64#64) res.w4 ⋆ F)
    (by rw [hdi_bv, show (80 : Int64).toBitVec = 80#64 from rfl]; exact sep_mp (by sep_ac) hm4) fun m5 hm5 => ?_
  rw [hdi_bv, show (80 : Int64).toBitVec = 80#64 from rfl, hz7] at hm5; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hfold : m5 =⋆ RetCell ra g.rsp.toBitVec ⋆
      (Reserve 0 t.regs.rsp.toBitVec ⋆ (AffAt dst res ⋆ R_write)) := by
    rw [hrsp, affAt_eq_w128x6]
    dsimp only [F] at hm5
    exact sep_mp (by sep_ac) hm5
  refine step_ret (hstep 44 (by omega) _ rfl) (ra := ra) hfold ?_
  have hret_own : m5 =⋆ Owned 8 t.regs.rsp.toBitVec ⋆
      (Reserve 0 t.regs.rsp.toBitVec ⋆ (AffAt dst res ⋆ R_write)) := by
    rw [hrsp] at hfold
    rcases hfold with ⟨m1, m2, hu, hd, hm1, hm2⟩
    exact ⟨m1, m2, hu, hd, ⟨Int.toBytes 8 ra.toBitVec.toInt, Int.toBytes_length 8 _, hm1⟩, hm2⟩
  exact ⟨rfl,
    by dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]; rw [hrsp],
    hdf, ⟨hrbx, hrbp, hr12, hr13, hr14, hr15⟩, hret_own⟩

theorem ecp_nistz384_select_w6_nohw_spec {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : AsmD.select_w6_nohw.IsInfixAt prog k)
    (tbl : List RawAffinePoint) (old : RawAffinePoint) (lone ra : Int64)
    (R : DataMem → Prop)
    (hlone : prog.toExecutable.labels.label? ".LOne" = some lone)
    (hlone_align : lone.toBitVec.toNat % 16 = 0) :
    CallSpec prog "ecp_nistz384_select_w6_nohw" ra
      (fun t => tbl.length = 32 ∧ t.regs.rsi.toBitVec.toNat % 16 = 0 ∧
        SysV.Call 0 (LOne128At lone.toBitVec ⋆
          AffTableAt t.regs.rsi.toBitVec tbl ⋆ AffAt t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st =>
        let idx := (t.regs.rdx.toBitVec.take 32).toNat
        SysV.Ret 0 (LOne128At lone.toBitVec ⋆
          AffTableAt t.regs.rsi.toBitVec tbl ⋆
          AffAt t.regs.rdi.toBitVec (select1 .zero tbl idx) ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix hk (by decide) rfl) := by
  refine Kraken.CallSpec.of_infix hk (by decide) rfl ?_
  rintro t ⟨hlen, htbl_align, -, hdf, hmem⟩
  refine eventually_weaken _ _ _ _ ?_
    (select_w6_nohw_core hk hlone hlone_align hlen htbl_align hdf hmem
      (R_one := AffTableAt t.regs.rsi.toBitVec tbl ⋆ AffAt t.regs.rdi.toBitVec old ⋆ R)
      (R_tbl := LOne128At lone.toBitVec ⋆ AffAt t.regs.rdi.toBitVec old ⋆ R)
      (R_write := LOne128At lone.toBitVec ⋆ AffTableAt t.regs.rsi.toBitVec tbl ⋆ R)
      (fun _ h => sep_mp (by sep_ac) h)
      (fun _ h => sep_mp (by sep_ac) h)
      (fun _ h => sep_mp (by sep_ac) h))
  rintro st ⟨hpc, hrsp, hdf', hsaved, hm⟩
  exact ⟨hpc, hrsp, hdf', hsaved, sep_mp (by sep_ac) hm⟩

private theorem w6_avx2_len : AsmD.select_w6_avx2.length = 43 := rfl

private theorem w6_avx2_loop_step {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : AsmD.select_w6_avx2.IsInfixAt prog k)
    {idx : BitVec 32} {dst : BitVec 64} {post : @Post MachineState} :
    ∀ (m : Nat) (rem : List RawAffinePoint) (k0 : Nat) (ptr : BitVec 64)
      (a0 a1 a2 : BitVec 256) (s : MachineData) (R : DataMem → Prop),
      1 ≤ m →
      rem.length = 2 * m →
      k0 + 2 * m ≤ 33 →
      ptr.toNat % 32 = 0 →
      s.regs.rax.toBitVec = BitVec.ofNat 64 m →
      s.regs.rsi.toBitVec = ptr →
      s.regs.rdi.toBitVec = dst →
      s.zmms.get (.ymm .mm0) = broadcast8 2#32 →
      s.zmms.get (.ymm .mm1) = broadcast8 idx →
      s.zmms.get (.ymm .mm5) = broadcast8 (BitVec.ofNat 32 k0) →
      s.zmms.get (.ymm .mm10) = broadcast8 (BitVec.ofNat 32 (k0 + 1)) →
      s.zmms.get (.ymm .mm2) = a0 → s.zmms.get (.ymm .mm3) = a1 →
      s.zmms.get (.ymm .mm4) = a2 →
      ((k0 ≤ idx.toNat ∧ idx.toNat < k0 + rem.length) →
        a0 = 0#256 ∧ a1 = 0#256 ∧ a2 = 0#256) →
      (s.dmem =⋆ AffTableAt ptr rem ⋆ R) →
      (∀ (g : Reg64s) (z : RegZmms) (st' : StatusFlags),
        g.rsp = s.regs.rsp → g.rdi = s.regs.rdi →
        g.rbx = s.regs.rbx → g.rbp = s.regs.rbp →
        g.r12 = s.regs.r12 → g.r13 = s.regs.r13 →
        g.r14 = s.regs.r14 → g.r15 = s.regs.r15 →
        z.get (.ymm .mm2) = (if h : k0 ≤ idx.toNat ∧ idx.toNat < k0 + rem.length then rem[idx.toNat - k0].y0 else a0) →
        z.get (.ymm .mm3) = (if h : k0 ≤ idx.toNat ∧ idx.toNat < k0 + rem.length then rem[idx.toNat - k0].y1 else a1) →
        z.get (.ymm .mm4) = (if h : k0 ≤ idx.toNat ∧ idx.toNat < k0 + rem.length then rem[idx.toNat - k0].y2 else a2) →
        Eventually (step1 prog.toExecutable) post
          ⟨{ s with regs := g, zmms := z, status := st' }, prog.toExecutable.addrOf (k + 37)⟩) →
      Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf (k + 11)⟩ := by
  intro m
  induction m with
  | zero =>
    intro _ _ _ _ _ _ _ _ hm
    omega
  | succ m' ih =>
    intro rem k0 ptr a0 a1 a2 s R
      _ hlen hbound halign hrax hrsi hrdi hm0 hm1 hm5 hm10
      hm2 hm3 hm4 hzero hmem hcont
    obtain ⟨p, q, rest, rfl⟩ : ∃ p q rest, rem = p :: q :: rest := by
      rcases rem with _ | ⟨p, _ | ⟨q, rest⟩⟩
      · simp at hlen
      · simp at hlen; omega
      · exact ⟨p, q, rest, rfl⟩
    ·
      have hrest_len : rest.length = 2 * m' := by simp at hlen; omega
      have hmem_pq : s.dmem =⋆
          Word256At ptr p.y0 ⋆ Word256At (ptr + 32#64) p.y1 ⋆ Word256At (ptr + 64#64) p.y2 ⋆
          Word256At (ptr + 96#64) q.y0 ⋆ Word256At (ptr + 128#64) q.y1 ⋆ Word256At (ptr + 160#64) q.y2 ⋆
          (AffTableAt (ptr + 192#64) rest ⋆ R) := by
        rw [AffTableAt, AffTableAt, affAt_eq_w256x3, affAt_eq_w256x3] at hmem
        rw [show ptr + 96#64 + 32#64 = ptr + 128#64 by rw [BitVec.add_assoc]; rfl,
            show ptr + 96#64 + 64#64 = ptr + 160#64 by rw [BitVec.add_assoc]; rfl,
            show ptr + 96#64 + 96#64 = ptr + 192#64 by rw [BitVec.add_assoc]; rfl] at hmem
        exact sep_mp (by sep_ac) hmem
      have hget_rsi : s.regs.get64 .rsi = ptr := hrsi
      have hstep := fun (i : Nat) (hi : i < 43) d (hd : AsmD.select_w6_avx2[i] = d) =>
        List.IsInfixAt.getElem?_eq hk (by rw [w6_avx2_len]; exact hi) hd
      let F := AffTableAt (ptr + 192#64) rest ⋆ R
      let m9v  : BitVec 256 := if decide (idx.toNat = k0) then BitVec.allOnes 256 else 0#256
      let m14v : BitVec 256 := if decide (idx.toNat = k0 + 1) then BitVec.allOnes 256 else 0#256
      refine step_label (hstep 11 (by omega) _ rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
      refine step_vmovdqa_rm (hstep 12 (by omega) _ rfl) (val := p.y0)
        (R := Word256At (ptr + 32#64) p.y1 ⋆ Word256At (ptr + 64#64) p.y2 ⋆
          Word256At (ptr + 96#64) q.y0 ⋆ Word256At (ptr + 128#64) q.y1 ⋆ Word256At (ptr + 160#64) q.y2 ⋆ F)
        (by rw [hget_rsi, show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]; exact halign)
        (by dsimp only [F]; rw [hget_rsi, show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]
            exact sep_mp (by sep_ac) hmem_pq) ?_
      rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
      refine step_vmovdqa_rm (hstep 13 (by omega) _ rfl) (val := p.y1)
        (R := Word256At ptr p.y0 ⋆ Word256At (ptr + 64#64) p.y2 ⋆
          Word256At (ptr + 96#64) q.y0 ⋆ Word256At (ptr + 128#64) q.y1 ⋆ Word256At (ptr + 160#64) q.y2 ⋆ F)
        (by dsimp only; rw [hget_rsi]; exact aligned32_add halign (by decide))
        (by dsimp only [F]; rw [hget_rsi, show (32 : Int64).toBitVec = 32#64 from rfl]; exact sep_mp (by sep_ac) hmem_pq) ?_
      rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
      refine step_vmovdqa_rm (hstep 14 (by omega) _ rfl) (val := p.y2)
        (R := Word256At ptr p.y0 ⋆ Word256At (ptr + 32#64) p.y1 ⋆
          Word256At (ptr + 96#64) q.y0 ⋆ Word256At (ptr + 128#64) q.y1 ⋆ Word256At (ptr + 160#64) q.y2 ⋆ F)
        (by dsimp only; rw [hget_rsi]; exact aligned32_add halign (by decide))
        (by dsimp only [F]; rw [hget_rsi, show (64 : Int64).toBitVec = 64#64 from rfl]; exact sep_mp (by sep_ac) hmem_pq) ?_
      rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
      refine step_vmovdqa_rm (hstep 15 (by omega) _ rfl) (val := q.y0)
        (R := Word256At ptr p.y0 ⋆ Word256At (ptr + 32#64) p.y1 ⋆ Word256At (ptr + 64#64) p.y2 ⋆
          Word256At (ptr + 128#64) q.y1 ⋆ Word256At (ptr + 160#64) q.y2 ⋆ F)
        (by dsimp only; rw [hget_rsi]; exact aligned32_add halign (by decide))
        (by dsimp only [F]; rw [hget_rsi, show (96 : Int64).toBitVec = 96#64 from rfl]; exact sep_mp (by sep_ac) hmem_pq) ?_
      rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
      refine step_vmovdqa_rm (hstep 16 (by omega) _ rfl) (val := q.y1)
        (R := Word256At ptr p.y0 ⋆ Word256At (ptr + 32#64) p.y1 ⋆ Word256At (ptr + 64#64) p.y2 ⋆
          Word256At (ptr + 96#64) q.y0 ⋆ Word256At (ptr + 160#64) q.y2 ⋆ F)
        (by dsimp only; rw [hget_rsi]; exact aligned32_add halign (by decide))
        (by dsimp only [F]; rw [hget_rsi, show (128 : Int64).toBitVec = 128#64 from rfl]; exact sep_mp (by sep_ac) hmem_pq) ?_
      rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
      refine step_vmovdqa_rm (hstep 17 (by omega) _ rfl) (val := q.y2)
        (R := Word256At ptr p.y0 ⋆ Word256At (ptr + 32#64) p.y1 ⋆ Word256At (ptr + 64#64) p.y2 ⋆
          Word256At (ptr + 96#64) q.y0 ⋆ Word256At (ptr + 128#64) q.y1 ⋆ F)
        (by dsimp only; rw [hget_rsi]; exact aligned32_add halign (by decide))
        (by dsimp only [F]; rw [hget_rsi, show (160 : Int64).toBitVec = 160#64 from rfl]; exact sep_mp (by sep_ac) hmem_pq) ?_
      rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
      refine abstract_zmms fun zld hzld => ?_
      have hzld_6 : zld.get (.ymm .mm6) = p.y0 := by
        rw [hzld, get_ymm_set_ymm_ne _ (by decide), get_ymm_set_ymm_ne _ (by decide),
            get_ymm_set_ymm_ne _ (by decide), get_ymm_set_ymm_ne _ (by decide),
            get_ymm_set_ymm_ne _ (by decide), get_ymm_set_self]
      have hzld_7 : zld.get (.ymm .mm7) = p.y1 := by
        rw [hzld, get_ymm_set_ymm_ne _ (by decide), get_ymm_set_ymm_ne _ (by decide),
            get_ymm_set_ymm_ne _ (by decide), get_ymm_set_ymm_ne _ (by decide), get_ymm_set_self]
      have hzld_8 : zld.get (.ymm .mm8) = p.y2 := by
        rw [hzld, get_ymm_set_ymm_ne _ (by decide), get_ymm_set_ymm_ne _ (by decide),
            get_ymm_set_ymm_ne _ (by decide), get_ymm_set_self]
      have hzld_11 : zld.get (.ymm .mm11) = q.y0 := by
        rw [hzld, get_ymm_set_ymm_ne _ (by decide), get_ymm_set_ymm_ne _ (by decide), get_ymm_set_self]
      have hzld_12 : zld.get (.ymm .mm12) = q.y1 := by
        rw [hzld, get_ymm_set_ymm_ne _ (by decide), get_ymm_set_self]
      have hzld_13 : zld.get (.ymm .mm13) = q.y2 := by
        rw [hzld, get_ymm_set_self]
      have hzld_o (r : RegMm) (h6 : r ≠ .mm6) (h7 : r ≠ .mm7) (h8 : r ≠ .mm8)
          (h11 : r ≠ .mm11) (h12 : r ≠ .mm12) (h13 : r ≠ .mm13) :
          zld.get (.ymm r) = s.zmms.get (.ymm r) := by
        rw [hzld, get_ymm_set_ymm_ne _ h13.symm, get_ymm_set_ymm_ne _ h12.symm,
            get_ymm_set_ymm_ne _ h11.symm, get_ymm_set_ymm_ne _ h8.symm,
            get_ymm_set_ymm_ne _ h7.symm, get_ymm_set_ymm_ne _ h6.symm]
      clear hzld
      refine step_vpcmpeqd_rrr (hstep 18 (by omega) _ rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
      refine step_vpcmpeqd_rrr (hstep 19 (by omega) _ rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
      refine step_vpaddd_rrr (hstep 20 (by omega) _ rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
      refine step_vpaddd_rrr (hstep 21 (by omega) _ rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
      refine step_lea_disp (hstep 22 (by omega) _ rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
      refine abstract_zmms fun z0 hz0 => ?_
      have hz0_6  : z0.get (.ymm .mm6)  = p.y0 := by
        rw [hz0, get_ymm_set_ymm_ne _ (by decide), get_ymm_set_ymm_ne _ (by decide),
            get_ymm_set_ymm_ne _ (by decide), get_ymm_set_ymm_ne _ (by decide), hzld_6]
      have hz0_7  : z0.get (.ymm .mm7)  = p.y1 := by
        rw [hz0, get_ymm_set_ymm_ne _ (by decide), get_ymm_set_ymm_ne _ (by decide),
            get_ymm_set_ymm_ne _ (by decide), get_ymm_set_ymm_ne _ (by decide), hzld_7]
      have hz0_8  : z0.get (.ymm .mm8)  = p.y2 := by
        rw [hz0, get_ymm_set_ymm_ne _ (by decide), get_ymm_set_ymm_ne _ (by decide),
            get_ymm_set_ymm_ne _ (by decide), get_ymm_set_ymm_ne _ (by decide), hzld_8]
      have hz0_11 : z0.get (.ymm .mm11) = q.y0 := by
        rw [hz0, get_ymm_set_ymm_ne _ (by decide), get_ymm_set_ymm_ne _ (by decide),
            get_ymm_set_ymm_ne _ (by decide), get_ymm_set_ymm_ne _ (by decide), hzld_11]
      have hz0_12 : z0.get (.ymm .mm12) = q.y1 := by
        rw [hz0, get_ymm_set_ymm_ne _ (by decide), get_ymm_set_ymm_ne _ (by decide),
            get_ymm_set_ymm_ne _ (by decide), get_ymm_set_ymm_ne _ (by decide), hzld_12]
      have hz0_13 : z0.get (.ymm .mm13) = q.y2 := by
        rw [hz0, get_ymm_set_ymm_ne _ (by decide), get_ymm_set_ymm_ne _ (by decide),
            get_ymm_set_ymm_ne _ (by decide), get_ymm_set_ymm_ne _ (by decide), hzld_13]
      have hz0_9 : z0.get (.ymm .mm9) = m9v := by
        rw [hz0, get_ymm_set_ymm_ne _ (by decide), get_ymm_set_ymm_ne _ (by decide),
            get_ymm_set_ymm_ne _ (by decide), get_ymm_set_self,
            hzld_o .mm5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hzld_o .mm1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hm5, hm1, vpcmpeqd_broadcast8, bv32_beq_ofNat (by omega)]
      have hz0_14 : z0.get (.ymm .mm14) = m14v := by
        rw [hz0, get_ymm_set_ymm_ne _ (by decide), get_ymm_set_ymm_ne _ (by decide),
            get_ymm_set_self, get_ymm_set_ymm_ne _ (by decide), get_ymm_set_ymm_ne _ (by decide),
            hzld_o .mm10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hzld_o .mm1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hm10, hm1, vpcmpeqd_broadcast8, bv32_beq_ofNat (by omega)]
      have hz0_5 : z0.get (.ymm .mm5) = broadcast8 (BitVec.ofNat 32 (k0 + 2)) := by
        rw [hz0, get_ymm_set_ymm_ne _ (by decide), get_ymm_set_self,
            get_ymm_set_ymm_ne _ (by decide), get_ymm_set_ymm_ne _ (by decide),
            get_ymm_set_ymm_ne _ (by decide), get_ymm_set_ymm_ne _ (by decide),
            hzld_o .mm5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hzld_o .mm0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hm5, hm0, vpaddd_broadcast8, bv32_ofNat_add_two]
      have hz0_10 : z0.get (.ymm .mm10) = broadcast8 (BitVec.ofNat 32 (k0 + 2 + 1)) := by
        rw [hz0, get_ymm_set_self,
            get_ymm_set_ymm_ne _ (by decide), get_ymm_set_ymm_ne _ (by decide),
            get_ymm_set_ymm_ne _ (by decide), get_ymm_set_ymm_ne _ (by decide),
            get_ymm_set_ymm_ne _ (by decide), get_ymm_set_ymm_ne _ (by decide),
            hzld_o .mm10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hzld_o .mm0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hm10, hm0, vpaddd_broadcast8, bv32_ofNat_add_two, show k0 + 1 + 2 = k0 + 2 + 1 by omega]
      have hz0_lo (r : RegMm) (h5 : r ≠ .mm5) (h6 : r ≠ .mm6) (h7 : r ≠ .mm7) (h8 : r ≠ .mm8)
          (h9 : r ≠ .mm9) (h10 : r ≠ .mm10) (h11 : r ≠ .mm11) (h12 : r ≠ .mm12)
          (h13 : r ≠ .mm13) (h14 : r ≠ .mm14) :
          z0.get (.ymm r) = s.zmms.get (.ymm r) := by
        rw [hz0, get_ymm_set_ymm_ne _ h10.symm, get_ymm_set_ymm_ne _ h5.symm,
            get_ymm_set_ymm_ne _ h14.symm, get_ymm_set_ymm_ne _ h9.symm,
            hzld_o r h6 h7 h8 h11 h12 h13]
      clear hz0
      refine step_vpand_abs (hstep 23 (by omega) _ rfl) hz0_6 hz0_9 fun z1 h1a h1o => ?_
      rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
      refine step_vpand_abs (hstep 24 (by omega) _ rfl)
        (by rw [h1o .mm7 (by decide), hz0_7]) (by rw [h1o .mm9 (by decide), hz0_9]) fun z2 h2a h2o => ?_
      rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
      refine step_vpand_abs (hstep 25 (by omega) _ rfl)
        (by rw [h2o .mm8 (by decide), h1o .mm8 (by decide), hz0_8])
        (by rw [h2o .mm9 (by decide), h1o .mm9 (by decide), hz0_9]) fun z3 h3a h3o => ?_
      rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
      refine step_vpand_abs (hstep 26 (by omega) _ rfl)
        (by rw [h3o .mm11 (by decide), h2o .mm11 (by decide), h1o .mm11 (by decide), hz0_11])
        (by rw [h3o .mm14 (by decide), h2o .mm14 (by decide), h1o .mm14 (by decide), hz0_14]) fun z4 h4a h4o => ?_
      rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
      refine step_vpand_abs (hstep 27 (by omega) _ rfl)
        (by rw [h4o .mm12 (by decide), h3o .mm12 (by decide), h2o .mm12 (by decide), h1o .mm12 (by decide), hz0_12])
        (by rw [h4o .mm14 (by decide), h3o .mm14 (by decide), h2o .mm14 (by decide), h1o .mm14 (by decide), hz0_14])
        fun z5 h5a h5o => ?_
      rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
      refine step_vpand_abs (hstep 28 (by omega) _ rfl)
        (by rw [h5o .mm13 (by decide), h4o .mm13 (by decide), h3o .mm13 (by decide),
                h2o .mm13 (by decide), h1o .mm13 (by decide), hz0_13])
        (by rw [h5o .mm14 (by decide), h4o .mm14 (by decide), h3o .mm14 (by decide),
                h2o .mm14 (by decide), h1o .mm14 (by decide), hz0_14]) fun z6 h6a h6o => ?_
      rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
      refine step_vpxor_abs (hstep 29 (by omega) _ rfl)
        (by rw [h6o .mm2 (by decide), h5o .mm2 (by decide), h4o .mm2 (by decide),
                h3o .mm2 (by decide), h2o .mm2 (by decide), h1o .mm2 (by decide),
                hz0_lo .mm2 (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide), hm2])
        (by rw [h6o .mm6 (by decide), h5o .mm6 (by decide), h4o .mm6 (by decide),
                h3o .mm6 (by decide), h2o .mm6 (by decide), h1a]) fun z7 h7a h7o => ?_
      rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
      refine step_vpxor_abs (hstep 30 (by omega) _ rfl)
        (by rw [h7o .mm3 (by decide), h6o .mm3 (by decide), h5o .mm3 (by decide),
                h4o .mm3 (by decide), h3o .mm3 (by decide), h2o .mm3 (by decide),
                h1o .mm3 (by decide),
                hz0_lo .mm3 (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide), hm3])
        (by rw [h7o .mm7 (by decide), h6o .mm7 (by decide), h5o .mm7 (by decide),
                h4o .mm7 (by decide), h3o .mm7 (by decide), h2a]) fun z8 h8a h8o => ?_
      rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
      refine step_vpxor_abs (hstep 31 (by omega) _ rfl)
        (by rw [h8o .mm4 (by decide), h7o .mm4 (by decide), h6o .mm4 (by decide),
                h5o .mm4 (by decide), h4o .mm4 (by decide), h3o .mm4 (by decide),
                h2o .mm4 (by decide), h1o .mm4 (by decide),
                hz0_lo .mm4 (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide), hm4])
        (by rw [h8o .mm8 (by decide), h7o .mm8 (by decide), h6o .mm8 (by decide),
                h5o .mm8 (by decide), h4o .mm8 (by decide), h3a]) fun z9 h9a h9o => ?_
      rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
      refine step_vpxor_abs (hstep 32 (by omega) _ rfl)
        (by rw [h9o .mm2 (by decide), h8o .mm2 (by decide), h7a])
        (by rw [h9o .mm11 (by decide), h8o .mm11 (by decide), h7o .mm11 (by decide),
                h6o .mm11 (by decide), h5o .mm11 (by decide), h4a]) fun z10 h10a h10o => ?_
      rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
      refine step_vpxor_abs (hstep 33 (by omega) _ rfl)
        (by rw [h10o .mm3 (by decide), h9o .mm3 (by decide), h8a])
        (by rw [h10o .mm12 (by decide), h9o .mm12 (by decide), h8o .mm12 (by decide),
                h7o .mm12 (by decide), h6o .mm12 (by decide), h5a]) fun z11 h11a h11o => ?_
      rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
      refine step_vpxor_abs (hstep 34 (by omega) _ rfl)
        (by rw [h11o .mm4 (by decide), h10o .mm4 (by decide), h9a])
        (by rw [h11o .mm13 (by decide), h10o .mm13 (by decide), h9o .mm13 (by decide),
                h8o .mm13 (by decide), h7o .mm13 (by decide), h6a]) fun z12 h12a h12o => ?_
      rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
      refine step_dec_r (hstep 35 (by omega) _ rfl) ?_
      intro st' hzf; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
      have hrax' : s.regs.get64 .rax - 1#64 = BitVec.ofNat 64 m' := by
        change s.regs.rax.toBitVec - 1#64 = _; rw [hrax, bv64_succ_sub_one]
      have hzf' : st'.zf = decide (m' = 0) := by
        rw [hzf]; dsimp only [Reg64s.set64, Reg64s.get64]
        rw [show s.regs.rax.toBitVec - 1#64 = BitVec.ofNat 64 m' from hrax',
            bv64_ofNat_eq_zero_iff (by omega)]
      have hacc2 (a u v : BitVec 256)
          (hz : (idx.toNat = k0 ∨ idx.toNat = k0 + 1) → a = 0#256) :
          (a ^^^ (u &&& m9v)) ^^^ (v &&& m14v) =
          if idx.toNat = k0 then u else if idx.toNat = k0 + 1 then v else a := by
        dsimp only [m9v, m14v]; rw [mask_select_xor_comm, mask_select_xor_comm]
        by_cases h1 : idx.toNat = k0
        · simp [h1, hz (Or.inl h1)]
        · by_cases h2 : idx.toNat = k0 + 1
          · simp [h2, hz (Or.inr h2)]
          · simp [h1, h2]
      have hz_here : (idx.toNat = k0 ∨ idx.toNat = k0 + 1) →
          a0 = 0#256 ∧ a1 = 0#256 ∧ a2 = 0#256 := fun h =>
        hzero ⟨by omega, by simp; omega⟩
      have hf0 : z12.get (.ymm .mm2) = if idx.toNat = k0 then p.y0 else if idx.toNat = k0 + 1 then q.y0 else a0 := by
        rw [h12o .mm2 (by decide), h11o .mm2 (by decide), h10a]
        exact hacc2 _ _ _ (fun h => (hz_here h).1)
      have hf1 : z12.get (.ymm .mm3) = if idx.toNat = k0 then p.y1 else if idx.toNat = k0 + 1 then q.y1 else a1 := by
        rw [h12o .mm3 (by decide), h11a]
        exact hacc2 _ _ _ (fun h => (hz_here h).2.1)
      have hf2 : z12.get (.ymm .mm4) = if idx.toNat = k0 then p.y2 else if idx.toNat = k0 + 1 then q.y2 else a2 := by
        rw [h12a]; exact hacc2 _ _ _ (fun h => (hz_here h).2.2)
      have hconst (r : RegMm)
          (h2 : r ≠ .mm2) (h3 : r ≠ .mm3) (h4 : r ≠ .mm4) (h6 : r ≠ .mm6) (h7 : r ≠ .mm7)
          (h8 : r ≠ .mm8) (h11 : r ≠ .mm11) (h12 : r ≠ .mm12) (h13 : r ≠ .mm13) :
          z12.get (.ymm r) = z0.get (.ymm r) := by
        rw [h12o r h4, h11o r h3, h10o r h2, h9o r h4, h8o r h3, h7o r h2,
            h6o r h13, h5o r h12, h4o r h11, h3o r h8, h2o r h7, h1o r h6]
      cases m' with
      | zero =>
        have hrest_nil : rest = [] := List.eq_nil_of_length_eq_zero hrest_len
        subst hrest_nil
        refine step_jnz_fallthrough (hstep 36 (by omega) _ rfl) (by simpa using hzf') ?_
        rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
        have htwo (f : RawAffinePoint → BitVec 256) (a : BitVec 256) :
            (if idx.toNat = k0 then f p else if idx.toNat = k0 + 1 then f q else a) =
            (if h : k0 ≤ idx.toNat ∧ idx.toNat < k0 + [p, q].length then f ([p, q][idx.toNat - k0]) else a) := by
          by_cases h1 : idx.toNat = k0
          · simp [h1]
          · by_cases h2 : idx.toNat = k0 + 1
            · simp [h2]
            · have hr : ¬(k0 ≤ idx.toNat ∧ idx.toNat < k0 + 2) := by omega
              simp [h1, h2, hr]
        exact hcont _ z12 st' rfl rfl rfl rfl rfl rfl rfl rfl
          (hf0.trans (htwo RawAffinePoint.y0 a0))
          (hf1.trans (htwo RawAffinePoint.y1 a1))
          (hf2.trans (htwo RawAffinePoint.y2 a2))
      | succ m'' =>
        refine step_jnz_taken (hstep 36 (by omega) _ rfl) (Kraken.label?_of_infix hk (i := 11) (by decide) rfl) (by simp [hzf']) ?_
        refine ih rest (k0 + 2) (ptr + 192#64)
          (if idx.toNat = k0 then p.y0 else if idx.toNat = k0 + 1 then q.y0 else a0)
          (if idx.toNat = k0 then p.y1 else if idx.toNat = k0 + 1 then q.y1 else a1)
          (if idx.toNat = k0 then p.y2 else if idx.toNat = k0 + 1 then q.y2 else a2)
          _ (AffAt ptr p ⋆ AffAt (ptr + 96#64) q ⋆ R)
          (by omega) hrest_len (by omega) (aligned32_add halign (by decide))
          (by dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]; exact hrax')
          (by dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]; rw [hrsi]; rfl)
          (by exact hrdi)
          (by rw [hconst .mm0 (by decide) (by decide) (by decide) (by decide) (by decide)
                    (by decide) (by decide) (by decide) (by decide),
                  hz0_lo .mm0 (by decide) (by decide) (by decide) (by decide) (by decide)
                    (by decide) (by decide) (by decide) (by decide) (by decide), hm0])
          (by rw [hconst .mm1 (by decide) (by decide) (by decide) (by decide) (by decide)
                    (by decide) (by decide) (by decide) (by decide),
                  hz0_lo .mm1 (by decide) (by decide) (by decide) (by decide) (by decide)
                    (by decide) (by decide) (by decide) (by decide) (by decide), hm1])
          (by rw [hconst .mm5 (by decide) (by decide) (by decide) (by decide) (by decide)
                    (by decide) (by decide) (by decide) (by decide), hz0_5])
          (by rw [hconst .mm10 (by decide) (by decide) (by decide) (by decide) (by decide)
                    (by decide) (by decide) (by decide) (by decide), hz0_10])
          hf0 hf1 hf2
          (fun hr => by
            have hne1 : idx.toNat ≠ k0 := by omega
            have hne2 : idx.toNat ≠ k0 + 1 := by omega
            have hz := hzero ⟨by omega, by simp at hr ⊢; omega⟩
            simp [hne1, hne2, hz])
          (by dsimp only
              rw [AffTableAt, AffTableAt,
                  show ptr + 96#64 + 96#64 = ptr + 192#64 by rw [BitVec.add_assoc]; rfl] at hmem
              exact sep_mp (by sep_ac) hmem)
          (fun g z st'' hrsp' hrdi' hrbx' hrbp' hr12' hr13' hr14' hr15' hz2 hz3 hz4 => by
            have hmerge (f : RawAffinePoint → BitVec 256) (a : BitVec 256) :
                (if h : k0 + 2 ≤ idx.toNat ∧ idx.toNat < k0 + 2 + rest.length
                 then f (rest[idx.toNat - (k0 + 2)])
                 else (if idx.toNat = k0 then f p else if idx.toNat = k0 + 1 then f q else a)) =
                (if h : k0 ≤ idx.toNat ∧ idx.toNat < k0 + (p :: q :: rest).length
                 then f ((p :: q :: rest)[idx.toNat - k0]) else a) := by
              by_cases h1 : idx.toNat = k0
              · have ha : ¬(k0 + 2 ≤ idx.toNat ∧ idx.toNat < k0 + 2 + rest.length) := by omega
                have hb : k0 ≤ idx.toNat ∧ idx.toNat < k0 + (p :: q :: rest).length := by simp; omega
                rw [dite_eq_right ha, ite_eq_left h1, dite_eq_left hb]; simp only [h1, Nat.sub_self]; rfl
              · by_cases h2 : idx.toNat = k0 + 1
                · have ha : ¬(k0 + 2 ≤ idx.toNat ∧ idx.toNat < k0 + 2 + rest.length) := by omega
                  have hb : k0 ≤ idx.toNat ∧ idx.toNat < k0 + (p :: q :: rest).length := by simp; omega
                  rw [dite_eq_right ha, ite_eq_right h1, ite_eq_left h2, dite_eq_left hb]
                  simp only [h2, show k0 + 1 - k0 = 1 by omega]; rfl
                · by_cases hr : k0 + 2 ≤ idx.toNat ∧ idx.toNat < k0 + 2 + rest.length
                  · have hb : k0 ≤ idx.toNat ∧ idx.toNat < k0 + (p :: q :: rest).length := by
                      simp at hr ⊢; omega
                    rw [dite_eq_left hr, dite_eq_left hb]
                    have hidx : idx.toNat - k0 = (idx.toNat - (k0 + 2)) + 2 := by omega
                    simp only [hidx]; rfl
                  · have hb : ¬(k0 ≤ idx.toNat ∧ idx.toNat < k0 + (p :: q :: rest).length) := by
                      simp at hr ⊢; omega
                    rw [dite_eq_right hr, ite_eq_right h1, ite_eq_right h2, dite_eq_right hb]
            apply hcont g z st'' hrsp' hrdi' hrbx' hrbp' hr12' hr13' hr14' hr15'
            · rw [hz2]; exact hmerge RawAffinePoint.y0 a0
            · rw [hz3]; exact hmerge RawAffinePoint.y1 a1
            · rw [hz4]; exact hmerge RawAffinePoint.y2 a2)

theorem select_w6_avx2_core {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : AsmD.select_w6_avx2.IsInfixAt prog k)
    {lone ltwo ra : Int64}
    (hlone : prog.toExecutable.labels.label? ".LOne" = some lone) (hltwo : prog.toExecutable.labels.label? ".LTwo" = some ltwo)
    (hlone_align : lone.toBitVec.toNat % 32 = 0)
    (hltwo_align : ltwo.toBitVec.toNat % 32 = 0)
    {t : MachineData} {tbl : List RawAffinePoint} {old : RawAffinePoint}
    {P R_one R_two R_tbl R_write : DataMem → Prop}
    (hlen : tbl.length = 32)
    (htbl_align : t.regs.rsi.toBitVec.toNat % 32 = 0)
    (hdf : t.df = false)
    (hmem : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve 0 t.regs.rsp.toBitVec ⋆ P))
    (hp_one : ∀ m0, P m0 → m0 =⋆ LOne256At lone.toBitVec ⋆ R_one)
    (hp_two : ∀ m0, P m0 → m0 =⋆ LTwo256At ltwo.toBitVec ⋆ R_two)
    (hp_tbl : ∀ m0, P m0 → m0 =⋆ AffTableAt t.regs.rsi.toBitVec tbl ⋆ R_tbl)
    (hp_write : ∀ m0, P m0 → m0 =⋆ AffAt t.regs.rdi.toBitVec old ⋆ R_write) :
    let idx := (t.regs.rdx.toBitVec.take 32).toNat
    let res := select1 .zero tbl idx
    Eventually (step1 prog.toExecutable)
      (fun st => st.pc = ra ∧
        st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧
        st.data.df = false ∧
        SysV.SavedRegs t st.data ∧
        st.data.dmem =⋆ Owned 8 t.regs.rsp.toBitVec ⋆
          (Reserve 0 t.regs.rsp.toBitVec ⋆ (AffAt t.regs.rdi.toBitVec res ⋆ R_write)))
      ⟨t, prog.toExecutable.addrOf k⟩ := by
  let idx32 : BitVec 32 := t.regs.rdx.toBitVec.take 32
  let dst := t.regs.rdi.toBitVec
  let res := select1 .zero tbl idx32.toNat
  have hstep := fun (i : Nat) (hi : i < 43) d (hd : AsmD.select_w6_avx2[i] = d) =>
    List.IsInfixAt.getElem?_eq hk (by rw [w6_avx2_len]; exact hi) hd
  have hm_one : t.dmem =⋆ LOne256At lone.toBitVec ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ Reserve 0 t.regs.rsp.toBitVec ⋆ R_one) :=
    sep_mp (by sep_ac) (sep_lift_right (fun _ h => sep_lift_right hp_one (sep_mp (sep_comm _ _) h)) (sep_mp (sep_comm _ _) hmem))
  have hm_two : t.dmem =⋆ LTwo256At ltwo.toBitVec ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ Reserve 0 t.regs.rsp.toBitVec ⋆ R_two) :=
    sep_mp (by sep_ac) (sep_lift_right (fun _ h => sep_lift_right hp_two (sep_mp (sep_comm _ _) h)) (sep_mp (sep_comm _ _) hmem))
  have hm_tbl : t.dmem =⋆ AffTableAt t.regs.rsi.toBitVec tbl ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ Reserve 0 t.regs.rsp.toBitVec ⋆ R_tbl) :=
    sep_mp (by sep_ac) (sep_lift_right (fun _ h => sep_lift_right hp_tbl (sep_mp (sep_comm _ _) h)) (sep_mp (sep_comm _ _) hmem))
  have hm_w : t.dmem =⋆
      Word256At dst old.y0 ⋆ Word256At (dst + 32#64) old.y1 ⋆ Word256At (dst + 64#64) old.y2 ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ Reserve 0 t.regs.rsp.toBitVec ⋆ R_write) := by
    have h1 := sep_lift_right (fun _ h => sep_lift_right hp_write (sep_mp (sep_comm _ _) h)) (sep_mp (sep_comm _ _) hmem)
    rw [affAt_eq_w256x3] at h1
    exact sep_mp (by sep_ac) h1
  refine step_label (hstep 0 (by omega) _ rfl) ?_
  refine step_vzeroupper (hstep 1 (by omega) _ rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_vmovdqa_r_rip (hstep 2 (by omega) _ rfl) hltwo hltwo_align
    (val := broadcast8 2#32) hm_two ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_vpxor_self (hstep 3 (by omega) _ rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_vpxor_self (hstep 4 (by omega) _ rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_vpxor_self (hstep 5 (by omega) _ rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine abstract_zmms fun za hza => ?_
  have hza0 : za.get (.ymm .mm0) = broadcast8 2#32 := by
    rw [hza, get_ymm_set_ymm_ne _ (by decide), get_ymm_set_ymm_ne _ (by decide),
        get_ymm_set_ymm_ne _ (by decide), get_ymm_set_self]
  have hza2 : za.get (.ymm .mm2) = 0#256 := by
    rw [hza, get_ymm_set_ymm_ne _ (by decide), get_ymm_set_ymm_ne _ (by decide), get_ymm_set_self]
  have hza3 : za.get (.ymm .mm3) = 0#256 := by
    rw [hza, get_ymm_set_ymm_ne _ (by decide), get_ymm_set_self]
  have hza4 : za.get (.ymm .mm4) = 0#256 := by
    rw [hza, get_ymm_set_self]
  clear hza
  refine step_vmovdqa_r_rip (hstep 6 (by omega) _ rfl) hlone hlone_align
    (val := broadcast8 1#32) hm_one ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_vmovdqa_r_rip (hstep 7 (by omega) _ rfl) hltwo hltwo_align
    (val := broadcast8 2#32) hm_two ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_vmovd_r32_xmm (hstep 8 (by omega) _ rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine abstract_zmms fun zb hzb => ?_
  have hzb_oy (r : RegMm) (h1 : r ≠ .mm1) (h5 : r ≠ .mm5) (h10 : r ≠ .mm10) :
      zb.get (.ymm r) = za.get (.ymm r) := by
    rw [hzb, get_ymm_set_xmm_ne _ h1.symm, get_ymm_set_ymm_ne _ h10.symm, get_ymm_set_ymm_ne _ h5.symm]
  have hzb1 : zb.get (.ymm .mm1) = (idx32.zeroExtend 128).zeroExtend 256 := by
    rw [hzb, get_ymm_set_xmm_self]; rfl
  have hzb5 : zb.get (.ymm .mm5) = broadcast8 1#32 := by
    rw [hzb, get_ymm_set_xmm_ne _ (by decide), get_ymm_set_ymm_ne _ (by decide), get_ymm_set_self]
  have hzb10 : zb.get (.ymm .mm10) = broadcast8 2#32 := by
    rw [hzb, get_ymm_set_xmm_ne _ (by decide), get_ymm_set_self]
  clear hzb
  refine step_vpermd_rrr (hstep 9 (by omega) _ rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine abstract_zmms fun zc hzc => ?_
  have hze : (idx32.zeroExtend 128).zeroExtend 256 = idx32.zeroExtend 256 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    by_cases h128 : i < 128
    · simp [h128]
    · simp [h128, BitVec.getLsbD, Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le idx32.isLt (Nat.pow_le_pow_right (by omega) (by omega : 32 ≤ i)))]
  have hzc_oy (r : RegMm) (h1 : r ≠ .mm1) : zc.get (.ymm r) = zb.get (.ymm r) := by
    rw [hzc, get_ymm_set_ymm_ne _ h1.symm]
  have hzc1 : zc.get (.ymm .mm1) = broadcast8 idx32 := by
    rw [hzc, get_ymm_set_self, hzb1, hze, hzb_oy .mm2 (by decide) (by decide) (by decide), hza2]
    exact vpermd_0_zeroExtend idx32
  clear hzc
  refine step_mov_ri (hstep 10 (by omega) _ rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine w6_avx2_loop_step hk 16 tbl 1 t.regs.rsi.toBitVec
    0#256 0#256 0#256 _ _
    (by omega) (by omega) (by omega) htbl_align rfl rfl rfl
    (by rw [hzc_oy .mm0 (by decide), hzb_oy .mm0 (by decide) (by decide) (by decide), hza0])
    hzc1
    (by rw [hzc_oy .mm5 (by decide), hzb5])
    (by rw [hzc_oy .mm10 (by decide), hzb10])
    (by rw [hzc_oy .mm2 (by decide), hzb_oy .mm2 (by decide) (by decide) (by decide), hza2])
    (by rw [hzc_oy .mm3 (by decide), hzb_oy .mm3 (by decide) (by decide) (by decide), hza3])
    (by rw [hzc_oy .mm4 (by decide), hzb_oy .mm4 (by decide) (by decide) (by decide), hza4])
    (fun _ => ⟨rfl, rfl, rfl⟩)
    (by exact hm_tbl) ?_
  intro g z st' hrsp hrdi hrbx hrbp hr12 hr13 hr14 hr15 hz2 hz3 hz4
  dsimp only [Reg64s.set64] at hrsp hrdi hrbx hrbp hr12 hr13 hr14 hr15
  have ⟨hy0, hy1, hy2⟩ := aff_zero_ys
  have hsel (f : RawAffinePoint → BitVec 256) (hf0 : f .zero = 0#256) :
      (if h : 1 ≤ idx32.toNat ∧ idx32.toNat < 1 + tbl.length
       then f (tbl[idx32.toNat - 1]) else 0#256) = f res := by
    dsimp only [res, select1]
    by_cases h : 1 ≤ idx32.toNat ∧ idx32.toNat ≤ tbl.length
    · have h' : 1 ≤ idx32.toNat ∧ idx32.toNat < 1 + tbl.length := by omega
      simp [h, h']
    · have h' : ¬(1 ≤ idx32.toNat ∧ idx32.toNat < 1 + tbl.length) := by omega
      simp [h, h', hf0]
  rw [hsel _ hy0] at hz2; rw [hsel _ hy1] at hz3; rw [hsel _ hy2] at hz4
  have hdi_bv : g.get64 .rdi = dst := congrArg UInt64.toBitVec hrdi
  let F := RetCell ra t.regs.rsp.toBitVec ⋆ Reserve 0 t.regs.rsp.toBitVec ⋆ R_write
  refine step_vmovdqu_mr (hstep 37 (by omega) _ rfl) (old := old.y0)
    (R := Word256At (dst + 32#64) old.y1 ⋆ Word256At (dst + 64#64) old.y2 ⋆ F)
    (by dsimp only [F]; rw [hdi_bv, show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]
        exact sep_mp (by sep_ac) hm_w) fun m0 hm0 => ?_
  rw [hdi_bv, show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero, hz2] at hm0
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_vmovdqu_mr (hstep 38 (by omega) _ rfl) (old := old.y1)
    (R := Word256At dst res.y0 ⋆ Word256At (dst + 64#64) old.y2 ⋆ F)
    (by rw [hdi_bv, show (32 : Int64).toBitVec = 32#64 from rfl]; exact sep_mp (by sep_ac) hm0) fun m1 hm1 => ?_
  rw [hdi_bv, show (32 : Int64).toBitVec = 32#64 from rfl, hz3] at hm1; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_vmovdqu_mr (hstep 39 (by omega) _ rfl) (old := old.y2)
    (R := Word256At dst res.y0 ⋆ Word256At (dst + 32#64) res.y1 ⋆ F)
    (by rw [hdi_bv, show (64 : Int64).toBitVec = 64#64 from rfl]; exact sep_mp (by sep_ac) hm1) fun m2 hm2 => ?_
  rw [hdi_bv, show (64 : Int64).toBitVec = 64#64 from rfl, hz4] at hm2; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_vzeroupper (hstep 40 (by omega) _ rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hfold : m2 =⋆ RetCell ra g.rsp.toBitVec ⋆
      (Reserve 0 t.regs.rsp.toBitVec ⋆ (AffAt dst res ⋆ R_write)) := by
    rw [hrsp, affAt_eq_w256x3]
    dsimp only [F] at hm2
    exact sep_mp (by sep_ac) hm2
  refine step_ret (hstep 41 (by omega) _ rfl) (ra := ra) hfold ?_
  have hret_own : m2 =⋆ Owned 8 t.regs.rsp.toBitVec ⋆
      (Reserve 0 t.regs.rsp.toBitVec ⋆ (AffAt dst res ⋆ R_write)) := by
    rw [hrsp] at hfold
    rcases hfold with ⟨m1, m2, hu, hd, hm1, hm2⟩
    exact ⟨m1, m2, hu, hd, ⟨Int.toBytes 8 ra.toBitVec.toInt, Int.toBytes_length 8 _, hm1⟩, hm2⟩
  exact ⟨rfl,
    by dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]; rw [hrsp],
    hdf, ⟨hrbx, hrbp, hr12, hr13, hr14, hr15⟩, hret_own⟩

theorem ecp_nistz384_select_w6_avx2_spec {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : AsmD.select_w6_avx2.IsInfixAt prog k)
    (tbl : List RawAffinePoint) (old : RawAffinePoint) (lone ltwo ra : Int64)
    (R : DataMem → Prop)
    (hlone : prog.toExecutable.labels.label? ".LOne" = some lone) (hltwo : prog.toExecutable.labels.label? ".LTwo" = some ltwo)
    (hlone_align : lone.toBitVec.toNat % 32 = 0)
    (hltwo_align : ltwo.toBitVec.toNat % 32 = 0) :
    CallSpec prog "ecp_nistz384_select_w6_avx2" ra
      (fun t => tbl.length = 32 ∧ t.regs.rsi.toBitVec.toNat % 32 = 0 ∧
        SysV.Call 0 (LOne256At lone.toBitVec ⋆ LTwo256At ltwo.toBitVec ⋆
          AffTableAt t.regs.rsi.toBitVec tbl ⋆ AffAt t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st =>
        let idx := (t.regs.rdx.toBitVec.take 32).toNat
        SysV.Ret 0 (LOne256At lone.toBitVec ⋆ LTwo256At ltwo.toBitVec ⋆
          AffTableAt t.regs.rsi.toBitVec tbl ⋆
          AffAt t.regs.rdi.toBitVec (select1 .zero tbl idx) ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix hk (by decide) rfl) := by
  refine Kraken.CallSpec.of_infix hk (by decide) rfl ?_
  rintro t ⟨hlen, htbl_align, -, hdf, hmem⟩
  refine eventually_weaken _ _ _ _ ?_
    (select_w6_avx2_core hk hlone hltwo hlone_align hltwo_align hlen htbl_align hdf hmem
      (R_one := LTwo256At ltwo.toBitVec ⋆ AffTableAt t.regs.rsi.toBitVec tbl ⋆
        AffAt t.regs.rdi.toBitVec old ⋆ R)
      (R_two := LOne256At lone.toBitVec ⋆ AffTableAt t.regs.rsi.toBitVec tbl ⋆
        AffAt t.regs.rdi.toBitVec old ⋆ R)
      (R_tbl := LOne256At lone.toBitVec ⋆ LTwo256At ltwo.toBitVec ⋆
        AffAt t.regs.rdi.toBitVec old ⋆ R)
      (R_write := LOne256At lone.toBitVec ⋆ LTwo256At ltwo.toBitVec ⋆
        AffTableAt t.regs.rsi.toBitVec tbl ⋆ R)
      (fun _ h => sep_mp (by sep_ac) h)
      (fun _ h => sep_mp (by sep_ac) h)
      (fun _ h => sep_mp (by sep_ac) h)
      (fun _ h => sep_mp (by sep_ac) h))
  rintro st ⟨hpc, hrsp, hdf', hsaved, hm⟩
  exact ⟨hpc, hrsp, hdf', hsaved, sep_mp (by sep_ac) hm⟩

end P384.SelectW6
