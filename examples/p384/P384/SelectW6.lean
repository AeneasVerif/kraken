import Kraken.SeparationTactics
import P384.AsmD
import P384.AvxRules
import P384.SelectW5

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Kraken (WellFormedLayout Labels)
open Kraken.X64
open Kraken.X64.Stack
open P384.MontCommon
open P384.OrdInstrRules
open P384.AvxRules
open P384.SelectW5 (select1 lift_frame dite_select1
  bv32_beq_ofNat bv64_succ_sub_one bv64_ofNat_eq_zero_iff)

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

local macro "zmm_simp" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp only [$[$hs],*,
    get_xmm_setLegacy_self, get_ymm_set_self, get_xmm_set_self,
    get_xmm_set_ymm_self, get_ymm_set_xmm_self,
    get_xmm_setLegacy_ne, get_ymm_set_ymm_ne,
    get_xmm_set_ymm_ne, get_ymm_set_xmm_ne, get_xmm_set_xmm_ne,
    ne_eq, reduceCtorEq, not_false_eq_true]; try rfl))

private theorem step_pand_abs {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {dst src : RegMm}
    (hd : prog[k]? = some (.instr (.avx .W64 .W128 (.pand (.avx (.xmm dst)) (.avx (.xmm src))))))
    {s : MachineData} {a b : BitVec 128} {post : @Post MachineState}
    (ha : s.zmms.get (.xmm dst) = a) (hb : s.zmms.get (.xmm src) = b)
    (hk : ∀ z' : RegZmms,
      z'.get (.xmm dst) = (a &&& b) →
      (∀ r : RegMm, r ≠ dst → z'.get (.xmm r) = s.zmms.get (.xmm r)) →
      Eventually (step1 prog.toExecutable L) post ⟨{ s with zmms := z' }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ :=
  step_pand_rr hd (hk _ (by rw [get_xmm_setLegacy_self, ha, hb])
    (fun _ hr => get_xmm_setLegacy_ne _ hr.symm _))

private theorem step_por_abs {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {dst src : RegMm}
    (hd : prog[k]? = some (.instr (.avx .W64 .W128 (.por (.avx (.xmm dst)) (.avx (.xmm src))))))
    {s : MachineData} {a b : BitVec 128} {post : @Post MachineState}
    (ha : s.zmms.get (.xmm dst) = a) (hb : s.zmms.get (.xmm src) = b)
    (hk : ∀ z' : RegZmms,
      z'.get (.xmm dst) = (a ||| b) →
      (∀ r : RegMm, r ≠ dst → z'.get (.xmm r) = s.zmms.get (.xmm r)) →
      Eventually (step1 prog.toExecutable L) post ⟨{ s with zmms := z' }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ :=
  step_por_rr hd (hk _ (by rw [get_xmm_setLegacy_self, ha, hb])
    (fun _ hr => get_xmm_setLegacy_ne _ hr.symm _))

private theorem step_vpand_abs {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {dst s1 s2 : RegMm}
    (hd : prog[k]? = some (.instr (.avx .W64 .W256 (.vpand (.avx (.ymm dst)) (.avx (.ymm s1)) (.avx (.ymm s2))))))
    {s : MachineData} {a b : BitVec 256} {post : @Post MachineState}
    (ha : s.zmms.get (.ymm s1) = a) (hb : s.zmms.get (.ymm s2) = b)
    (hk : ∀ z' : RegZmms,
      z'.get (.ymm dst) = (a &&& b) →
      (∀ r : RegMm, r ≠ dst → z'.get (.ymm r) = s.zmms.get (.ymm r)) →
      Eventually (step1 prog.toExecutable L) post ⟨{ s with zmms := z' }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ :=
  step_vpand_rrr hd (hk _ (by rw [get_ymm_set_self, ha, hb])
    (fun _ hr => get_ymm_set_ymm_ne _ hr.symm _))

private theorem step_vpxor_abs {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {dst s1 s2 : RegMm}
    (hd : prog[k]? = some (.instr (.avx .W64 .W256 (.vpxor (.avx (.ymm dst)) (.avx (.ymm s1)) (.avx (.ymm s2))))))
    {s : MachineData} {a b : BitVec 256} {post : @Post MachineState}
    (ha : s.zmms.get (.ymm s1) = a) (hb : s.zmms.get (.ymm s2) = b)
    (hk : ∀ z' : RegZmms,
      z'.get (.ymm dst) = (a ^^^ b) →
      (∀ r : RegMm, r ≠ dst → z'.get (.ymm r) = s.zmms.get (.ymm r)) →
      Eventually (step1 prog.toExecutable L) post ⟨{ s with zmms := z' }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ :=
  step_vpxor_rrr hd (hk _ (by rw [get_ymm_set_self, ha, hb])
    (fun _ hr => get_ymm_set_ymm_ne _ hr.symm _))

private theorem w6_nohw_loop_step {L : Labels} [WellFormedLayout AsmD.select_w6_nohw]
    (hL : AsmD.select_w6_nohw.toExecutable.labels ⊆ L)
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
        Eventually (step1 AsmD.select_w6_nohw.toExecutable L) post
          ⟨{ s with regs := g, zmms := z, status := st' }, AsmD.select_w6_nohw.toExecutable.addrOf 38⟩) →
      Eventually (step1 AsmD.select_w6_nohw.toExecutable L) post ⟨s, AsmD.select_w6_nohw.toExecutable.addrOf 12⟩ := by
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
      ecancel using hmem
    have hget_rsi : s.regs.get64 .rsi = ptr := hrsi
    let F := AffTableAt (ptr + 96#64) rest ⋆ R
    let mask : BitVec 128 := if decide (idx.toNat = k0) then BitVec.allOnes 128 else 0#128
    refine step_label (k := 12) rfl ?_
    refine step_movdqa_rr (k := 13) rfl ?_
    refine step_paddd_rr (k := 14) rfl ?_; dsimp only
    refine step_pcmpeqd_rr (k := 15) rfl ?_; dsimp only
    refine abstract_zmms fun zm hzm => ?_
    have hzm_15 : zm.get (.xmm .mm15) = mask := by
      zmm_simp [hzm, hm8, hm1, pcmpeqd_broadcast4, bv32_beq_ofNat (n := k0) (by omega)]
    have hzm_8 : zm.get (.xmm .mm8) = broadcast4 (BitVec.ofNat 32 (k0 + 1)) := by
      zmm_simp [hzm, hm8, hm0, paddd_broadcast4, BitVec.ofNat_add]
    have hzm_o (r : RegMm) (h8 : r ≠ .mm8) (h15 : r ≠ .mm15) : zm.get (.xmm r) = s.zmms.get (.xmm r) := by
      zmm_simp [hzm, h8.symm, h15.symm]
    clear hzm
    refine step_movdqa_rm (k := 16) rfl (val := p.w0)
      (R := Word128At (ptr + 16#64) p.w1 ⋆ Word128At (ptr + 32#64) p.w2 ⋆
        Word128At (ptr + 48#64) p.w3 ⋆ Word128At (ptr + 64#64) p.w4 ⋆ Word128At (ptr + 80#64) p.w5 ⋆ F)
      (by dsimp only; rw [hget_rsi, show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]; exact halign)
      (by dsimp only [F]; rw [hget_rsi, show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]; ecancel using hmem_p) ?_
    dsimp only
    refine step_movdqa_rm (k := 17) rfl (val := p.w1)
      (R := Word128At ptr p.w0 ⋆ Word128At (ptr + 32#64) p.w2 ⋆
        Word128At (ptr + 48#64) p.w3 ⋆ Word128At (ptr + 64#64) p.w4 ⋆ Word128At (ptr + 80#64) p.w5 ⋆ F)
      (by dsimp only; rw [hget_rsi]; exact aligned16_add halign (by decide))
      (by dsimp only [F]; rw [hget_rsi, show (16 : Int64).toBitVec = 16#64 from rfl]; ecancel using hmem_p) ?_
    dsimp only
    refine step_movdqa_rm (k := 18) rfl (val := p.w2)
      (R := Word128At ptr p.w0 ⋆ Word128At (ptr + 16#64) p.w1 ⋆
        Word128At (ptr + 48#64) p.w3 ⋆ Word128At (ptr + 64#64) p.w4 ⋆ Word128At (ptr + 80#64) p.w5 ⋆ F)
      (by dsimp only; rw [hget_rsi]; exact aligned16_add halign (by decide))
      (by dsimp only [F]; rw [hget_rsi, show (32 : Int64).toBitVec = 32#64 from rfl]; ecancel using hmem_p) ?_
    dsimp only
    refine step_movdqa_rm (k := 19) rfl (val := p.w3)
      (R := Word128At ptr p.w0 ⋆ Word128At (ptr + 16#64) p.w1 ⋆ Word128At (ptr + 32#64) p.w2 ⋆
        Word128At (ptr + 64#64) p.w4 ⋆ Word128At (ptr + 80#64) p.w5 ⋆ F)
      (by dsimp only; rw [hget_rsi]; exact aligned16_add halign (by decide))
      (by dsimp only [F]; rw [hget_rsi, show (48 : Int64).toBitVec = 48#64 from rfl]; ecancel using hmem_p) ?_
    dsimp only
    refine step_movdqa_rm (k := 20) rfl (val := p.w4)
      (R := Word128At ptr p.w0 ⋆ Word128At (ptr + 16#64) p.w1 ⋆ Word128At (ptr + 32#64) p.w2 ⋆
        Word128At (ptr + 48#64) p.w3 ⋆ Word128At (ptr + 80#64) p.w5 ⋆ F)
      (by dsimp only; rw [hget_rsi]; exact aligned16_add halign (by decide))
      (by dsimp only [F]; rw [hget_rsi, show (64 : Int64).toBitVec = 64#64 from rfl]; ecancel using hmem_p) ?_
    dsimp only
    refine step_movdqa_rm (k := 21) rfl (val := p.w5)
      (R := Word128At ptr p.w0 ⋆ Word128At (ptr + 16#64) p.w1 ⋆ Word128At (ptr + 32#64) p.w2 ⋆
        Word128At (ptr + 48#64) p.w3 ⋆ Word128At (ptr + 64#64) p.w4 ⋆ F)
      (by dsimp only; rw [hget_rsi]; exact aligned16_add halign (by decide))
      (by dsimp only [F]; rw [hget_rsi, show (80 : Int64).toBitVec = 80#64 from rfl]; ecancel using hmem_p) ?_
    dsimp only
    refine step_lea_disp (k := 22) rfl ?_; dsimp only
    refine abstract_zmms fun z0 hz0 => ?_
    have hz0_15 : z0.get (.xmm .mm15) = mask := by zmm_simp [hz0, hzm_15]
    have hz0_8  : z0.get (.xmm .mm8)  = broadcast4 (BitVec.ofNat 32 (k0 + 1)) := by zmm_simp [hz0, hzm_8]
    have hz0_9  : z0.get (.xmm .mm9)  = p.w0 := by zmm_simp [hz0]
    have hz0_10 : z0.get (.xmm .mm10) = p.w1 := by zmm_simp [hz0]
    have hz0_11 : z0.get (.xmm .mm11) = p.w2 := by zmm_simp [hz0]
    have hz0_12 : z0.get (.xmm .mm12) = p.w3 := by zmm_simp [hz0]
    have hz0_13 : z0.get (.xmm .mm13) = p.w4 := by zmm_simp [hz0]
    have hz0_14 : z0.get (.xmm .mm14) = p.w5 := by zmm_simp [hz0]
    have hz0_lo (r : RegMm) (h8 : r ≠ .mm8) (h9 : r ≠ .mm9) (h10 : r ≠ .mm10) (h11 : r ≠ .mm11)
        (h12 : r ≠ .mm12) (h13 : r ≠ .mm13) (h14 : r ≠ .mm14) (h15 : r ≠ .mm15) :
        z0.get (.xmm r) = s.zmms.get (.xmm r) := by
      zmm_simp [hz0, h9.symm, h10.symm, h11.symm, h12.symm, h13.symm, h14.symm, hzm_o r h8 h15]
    clear hz0
    refine step_pand_abs (k := 23) rfl hz0_9 hz0_15 fun z1 h1a h1o => ?_; dsimp only
    refine step_pand_abs (k := 24) rfl
      (by zmm_simp [h1o, hz0_10]) (by zmm_simp [h1o, hz0_15]) fun z2 h2a h2o => ?_; dsimp only
    refine step_por_abs (k := 25) rfl
      (by zmm_simp [h2o, h1o, hz0_lo, hm2])
      (by zmm_simp [h2o, h1a]) fun z3 h3a h3o => ?_; dsimp only
    refine step_pand_abs (k := 26) rfl
      (by zmm_simp [h3o, h2o, h1o, hz0_11])
      (by zmm_simp [h3o, h2o, h1o, hz0_15]) fun z4 h4a h4o => ?_; dsimp only
    refine step_por_abs (k := 27) rfl
      (by zmm_simp [h4o, h3o, h2o, h1o, hz0_lo, hm3])
      (by zmm_simp [h4o, h3o, h2a]) fun z5 h5a h5o => ?_; dsimp only
    refine step_pand_abs (k := 28) rfl
      (by zmm_simp [h5o, h4o, h3o, h2o, h1o, hz0_12])
      (by zmm_simp [h5o, h4o, h3o, h2o, h1o, hz0_15]) fun z6 h6a h6o => ?_; dsimp only
    refine step_por_abs (k := 29) rfl
      (by zmm_simp [h6o, h5o, h4o, h3o, h2o, h1o, hz0_lo, hm4])
      (by zmm_simp [h6o, h5o, h4a]) fun z7 h7a h7o => ?_; dsimp only
    refine step_pand_abs (k := 30) rfl
      (by zmm_simp [h7o, h6o, h5o, h4o, h3o, h2o, h1o, hz0_13])
      (by zmm_simp [h7o, h6o, h5o, h4o, h3o, h2o, h1o, hz0_15]) fun z8 h8a h8o => ?_; dsimp only
    refine step_por_abs (k := 31) rfl
      (by zmm_simp [h8o, h7o, h6o, h5o, h4o, h3o, h2o, h1o, hz0_lo, hm5])
      (by zmm_simp [h8o, h7o, h6a]) fun z9 h9a h9o => ?_; dsimp only
    refine step_pand_abs (k := 32) rfl
      (by zmm_simp [h9o, h8o, h7o, h6o, h5o, h4o, h3o, h2o, h1o, hz0_14])
      (by zmm_simp [h9o, h8o, h7o, h6o, h5o, h4o, h3o, h2o, h1o, hz0_15])
      fun z10 h10a h10o => ?_; dsimp only
    refine step_por_abs (k := 33) rfl
      (by zmm_simp [h10o, h9o, h8o, h7o, h6o, h5o, h4o, h3o, h2o, h1o, hz0_lo, hm6])
      (by zmm_simp [h10o, h9o, h8a]) fun z11 h11a h11o => ?_; dsimp only
    refine step_prefetcht0 (k := 34) rfl ?_
    refine step_por_abs (k := 35) rfl
      (by zmm_simp [h11o, h10o, h9o, h8o, h7o, h6o, h5o, h4o, h3o, h2o, h1o, hz0_lo, hm7])
      (by zmm_simp [h11o, h10a]) fun z12 h12a h12o => ?_; dsimp only
    refine step_dec_r (k := 36) rfl ?_
    intro st' hzf; dsimp only
    have hrax' : s.regs.get64 .rax - 1#64 = BitVec.ofNat 64 rest.length := by
      dsimp only [Reg64s.get64]; rw [hrax, List.length_cons, bv64_succ_sub_one]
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
      zmm_simp [h12o, h11o, h10o, h9o, h8o, h7o, h6o, h5o, h4o, h3a]
      exact hb_acc _ _ (fun h => (hz_here h).1)
    have hf1 : z12.get (.xmm .mm3) = if idx.toNat = k0 then p.w1 else a1 := by
      zmm_simp [h12o, h11o, h10o, h9o, h8o, h7o, h6o, h5a]
      exact hb_acc _ _ (fun h => (hz_here h).2.1)
    have hf2 : z12.get (.xmm .mm4) = if idx.toNat = k0 then p.w2 else a2 := by
      zmm_simp [h12o, h11o, h10o, h9o, h8o, h7a]
      exact hb_acc _ _ (fun h => (hz_here h).2.2.1)
    have hf3 : z12.get (.xmm .mm5) = if idx.toNat = k0 then p.w3 else a3 := by
      zmm_simp [h12o, h11o, h10o, h9a]
      exact hb_acc _ _ (fun h => (hz_here h).2.2.2.1)
    have hf4 : z12.get (.xmm .mm6) = if idx.toNat = k0 then p.w4 else a4 := by
      zmm_simp [h12o, h11a]
      exact hb_acc _ _ (fun h => (hz_here h).2.2.2.2.1)
    have hf5 : z12.get (.xmm .mm7) = if idx.toNat = k0 then p.w5 else a5 := by
      rw [h12a]; exact hb_acc _ _ (fun h => (hz_here h).2.2.2.2.2)
    cases rest with
    | nil =>
      refine step_jnz_fallthrough (k := 37) rfl (by simpa using hzf') ?_
      have hlast (f : RawAffinePoint → BitVec 128) (a : BitVec 128) :
          (if idx.toNat = k0 then f p else a) =
          (if h : k0 ≤ idx.toNat ∧ idx.toNat < k0 + [p].length then f ([p][idx.toNat - k0]) else a) := by
        by_cases he : idx.toNat = k0 <;> simp [he]; omega
      exact hcont _ z12 st' rfl rfl rfl rfl rfl rfl rfl rfl
        (hf0.trans (hlast RawAffinePoint.w0 a0))
        (hf1.trans (hlast RawAffinePoint.w1 a1))
        (hf2.trans (hlast RawAffinePoint.w2 a2))
        (hf3.trans (hlast RawAffinePoint.w3 a3))
        (hf4.trans (hlast RawAffinePoint.w4 a4))
        (hf5.trans (hlast RawAffinePoint.w5 a5))
    | cons q qs =>
      have hloop : L.label? ".Lselect_loop_sse_w6" = some (AsmD.select_w6_nohw.toExecutable.addrOf 12) :=
        hL _ _ (Kraken.label?_eq_some_addrOf (p := AsmD.select_w6_nohw) (k := 12) (lbl := ".Lselect_loop_sse_w6") rfl)
      refine step_jnz_taken (k := 37) rfl hloop (by simp [hzf']) ?_
      refine ih (k0 + 1) (ptr + 96#64)
        (if idx.toNat = k0 then p.w0 else a0) (if idx.toNat = k0 then p.w1 else a1)
        (if idx.toNat = k0 then p.w2 else a2) (if idx.toNat = k0 then p.w3 else a3)
        (if idx.toNat = k0 then p.w4 else a4) (if idx.toNat = k0 then p.w5 else a5)
        _ (AffAt ptr p ⋆ R)
        (by simp) (by simp at hbound ⊢; omega) (aligned16_add halign (by decide))
        (by dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]; exact hrax')
        (by dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]; rw [hrsi]; rfl)
        hrdi
        (by zmm_simp [h12o, h11o, h10o, h9o, h8o, h7o, h6o, h5o, h4o, h3o, h2o, h1o, hz0_lo, hm0])
        (by zmm_simp [h12o, h11o, h10o, h9o, h8o, h7o, h6o, h5o, h4o, h3o, h2o, h1o, hz0_lo, hm1])
        (by zmm_simp [h12o, h11o, h10o, h9o, h8o, h7o, h6o, h5o, h4o, h3o, h2o, h1o, hz0_8])
        hf0 hf1 hf2 hf3 hf4 hf5
        (fun hr => by
          have hne : idx.toNat ≠ k0 := by omega
          have hz := hzero ⟨by omega, by simp at hr ⊢; omega⟩
          simp [hne, hz])
        (by dsimp only; rw [AffTableAt] at hmem; ecancel)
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

private theorem select_w6_nohw_core {L : Labels} [WellFormedLayout AsmD.select_w6_nohw]
    (hL : AsmD.select_w6_nohw.toExecutable.labels ⊆ L)
    {lone ra : Int64} (hlone : L.label? ".LOne" = some lone)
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
    Eventually (step1 AsmD.select_w6_nohw.toExecutable L)
      (fun st => st.pc = ra ∧
        st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧
        st.data.df = false ∧
        SysV.SavedRegs t st.data ∧
        st.data.dmem =⋆ Owned 8 t.regs.rsp.toBitVec ⋆
          (Reserve 0 t.regs.rsp.toBitVec ⋆ (AffAt t.regs.rdi.toBitVec res ⋆ R_write)))
      ⟨t, AsmD.select_w6_nohw.toExecutable.addrOf 0⟩ := by
  let idx32 : BitVec 32 := t.regs.rdx.toBitVec.take 32
  let dst := t.regs.rdi.toBitVec
  let res := select1 .zero tbl idx32.toNat
  have hm_one := lift_frame hmem hp_one
  have hm_tbl := lift_frame hmem hp_tbl
  have hm_w : t.dmem =⋆
      Word128At dst old.w0 ⋆ Word128At (dst + 16#64) old.w1 ⋆ Word128At (dst + 32#64) old.w2 ⋆
      Word128At (dst + 48#64) old.w3 ⋆ Word128At (dst + 64#64) old.w4 ⋆ Word128At (dst + 80#64) old.w5 ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ Reserve 0 t.regs.rsp.toBitVec ⋆ R_write) := by
    have h1 := lift_frame hmem hp_write
    rw [affAt_eq_w128x6] at h1
    ecancel using h1
  refine step_label (k := 0) rfl ?_
  refine step_movdqa_r_rip (k := 1) rfl hlone hlone_align (val := broadcast4 1#32) hm_one ?_
  refine step_movd_r32_xmm (k := 2) rfl ?_; dsimp only
  refine abstract_zmms fun za hza => ?_
  have hza0 : za.get (.xmm .mm0) = broadcast4 1#32 := by zmm_simp [hza]
  have hza1 : za.get (.xmm .mm1) = idx32.zeroExtend 128 := by zmm_simp [hza]
  clear hza
  refine step_pxor_self (k := 3) rfl ?_; dsimp only
  refine step_pxor_self (k := 4) rfl ?_; dsimp only
  refine step_pxor_self (k := 5) rfl ?_; dsimp only
  refine step_pxor_self (k := 6) rfl ?_; dsimp only
  refine step_pxor_self (k := 7) rfl ?_; dsimp only
  refine step_pxor_self (k := 8) rfl ?_; dsimp only
  refine abstract_zmms fun zb hzb => ?_
  have hzb_o (r : RegMm) (h2 : r ≠ .mm2) (h3 : r ≠ .mm3) (h4 : r ≠ .mm4)
      (h5 : r ≠ .mm5) (h6 : r ≠ .mm6) (h7 : r ≠ .mm7) : zb.get (.xmm r) = za.get (.xmm r) := by
    zmm_simp [hzb, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, h7.symm]
  have hzb2 : zb.get (.xmm .mm2) = 0#128 := by zmm_simp [hzb]
  have hzb3 : zb.get (.xmm .mm3) = 0#128 := by zmm_simp [hzb]
  have hzb4 : zb.get (.xmm .mm4) = 0#128 := by zmm_simp [hzb]
  have hzb5 : zb.get (.xmm .mm5) = 0#128 := by zmm_simp [hzb]
  have hzb6 : zb.get (.xmm .mm6) = 0#128 := by zmm_simp [hzb]
  have hzb7 : zb.get (.xmm .mm7) = 0#128 := by zmm_simp [hzb]
  clear hzb
  refine step_movdqa_rr (k := 9) rfl ?_; dsimp only
  refine step_pshufd_ri (k := 10) rfl ?_; dsimp only
  refine abstract_zmms fun zc hzc => ?_
  have hzc_o (r : RegMm) (h1 : r ≠ .mm1) (h8 : r ≠ .mm8) : zc.get (.xmm r) = zb.get (.xmm r) := by
    zmm_simp [hzc, h1.symm, h8.symm]
  have hzc1 : zc.get (.xmm .mm1) = broadcast4 idx32 := by
    zmm_simp [hzc, hzb_o, hza1]; exact pshufd_0_zeroExtend idx32
  have hzc8 : zc.get (.xmm .mm8) = broadcast4 (BitVec.ofNat 32 1) := by
    zmm_simp [hzc, hzb_o, hza0]
  clear hzc
  refine step_mov_ri (k := 11) rfl ?_; dsimp only
  refine w6_nohw_loop_step hL tbl 1 t.regs.rsi.toBitVec
    0#128 0#128 0#128 0#128 0#128 0#128 _ _
    (by omega) (by omega) htbl_align (by rw [hlen]; rfl) rfl rfl
    (by zmm_simp [hzc_o, hzb_o, hza0]) hzc1 hzc8
    (by zmm_simp [hzc_o, hzb2])
    (by zmm_simp [hzc_o, hzb3])
    (by zmm_simp [hzc_o, hzb4])
    (by zmm_simp [hzc_o, hzb5])
    (by zmm_simp [hzc_o, hzb6])
    (by zmm_simp [hzc_o, hzb7])
    (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    hm_tbl ?_
  intro g z st' hrsp hrdi hrbx hrbp hr12 hr13 hr14 hr15 hz2 hz3 hz4 hz5 hz6 hz7
  dsimp only [Reg64s.set64] at hrsp hrdi hrbx hrbp hr12 hr13 hr14 hr15
  have ⟨hw0, hw1, hw2, hw3, hw4, hw5⟩ := aff_zero_ws
  rw [dite_select1 _ hw0] at hz2; rw [dite_select1 _ hw1] at hz3; rw [dite_select1 _ hw2] at hz4
  rw [dite_select1 _ hw3] at hz5; rw [dite_select1 _ hw4] at hz6; rw [dite_select1 _ hw5] at hz7
  have hdi_bv : g.get64 .rdi = dst := congrArg UInt64.toBitVec hrdi
  let F := RetCell ra t.regs.rsp.toBitVec ⋆ Reserve 0 t.regs.rsp.toBitVec ⋆ R_write
  refine step_movdqu_mr (k := 38) rfl (old := old.w0)
    (R := Word128At (dst + 16#64) old.w1 ⋆ Word128At (dst + 32#64) old.w2 ⋆
      Word128At (dst + 48#64) old.w3 ⋆ Word128At (dst + 64#64) old.w4 ⋆
      Word128At (dst + 80#64) old.w5 ⋆ F)
    (by dsimp only [F]; rw [hdi_bv, show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]; ecancel using hm_w) fun m0 hm0 => ?_
  rw [hdi_bv, show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero, hz2] at hm0
  refine step_movdqu_mr (k := 39) rfl (old := old.w1)
    (R := Word128At dst res.w0 ⋆ Word128At (dst + 32#64) old.w2 ⋆
      Word128At (dst + 48#64) old.w3 ⋆ Word128At (dst + 64#64) old.w4 ⋆
      Word128At (dst + 80#64) old.w5 ⋆ F)
    (by rw [hdi_bv, show (16 : Int64).toBitVec = 16#64 from rfl]; ecancel using hm0) fun m1 hm1 => ?_
  rw [hdi_bv, show (16 : Int64).toBitVec = 16#64 from rfl, hz3] at hm1
  refine step_movdqu_mr (k := 40) rfl (old := old.w2)
    (R := Word128At dst res.w0 ⋆ Word128At (dst + 16#64) res.w1 ⋆
      Word128At (dst + 48#64) old.w3 ⋆ Word128At (dst + 64#64) old.w4 ⋆
      Word128At (dst + 80#64) old.w5 ⋆ F)
    (by rw [hdi_bv, show (32 : Int64).toBitVec = 32#64 from rfl]; ecancel using hm1) fun m2 hm2 => ?_
  rw [hdi_bv, show (32 : Int64).toBitVec = 32#64 from rfl, hz4] at hm2
  refine step_movdqu_mr (k := 41) rfl (old := old.w3)
    (R := Word128At dst res.w0 ⋆ Word128At (dst + 16#64) res.w1 ⋆ Word128At (dst + 32#64) res.w2 ⋆
      Word128At (dst + 64#64) old.w4 ⋆ Word128At (dst + 80#64) old.w5 ⋆ F)
    (by rw [hdi_bv, show (48 : Int64).toBitVec = 48#64 from rfl]; ecancel using hm2) fun m3 hm3 => ?_
  rw [hdi_bv, show (48 : Int64).toBitVec = 48#64 from rfl, hz5] at hm3
  refine step_movdqu_mr (k := 42) rfl (old := old.w4)
    (R := Word128At dst res.w0 ⋆ Word128At (dst + 16#64) res.w1 ⋆ Word128At (dst + 32#64) res.w2 ⋆
      Word128At (dst + 48#64) res.w3 ⋆ Word128At (dst + 80#64) old.w5 ⋆ F)
    (by rw [hdi_bv, show (64 : Int64).toBitVec = 64#64 from rfl]; ecancel using hm3) fun m4 hm4 => ?_
  rw [hdi_bv, show (64 : Int64).toBitVec = 64#64 from rfl, hz6] at hm4
  refine step_movdqu_mr (k := 43) rfl (old := old.w5)
    (R := Word128At dst res.w0 ⋆ Word128At (dst + 16#64) res.w1 ⋆ Word128At (dst + 32#64) res.w2 ⋆
      Word128At (dst + 48#64) res.w3 ⋆ Word128At (dst + 64#64) res.w4 ⋆ F)
    (by rw [hdi_bv, show (80 : Int64).toBitVec = 80#64 from rfl]; ecancel using hm4) fun m5 hm5 => ?_
  rw [hdi_bv, show (80 : Int64).toBitVec = 80#64 from rfl, hz7] at hm5
  have hfold : m5 =⋆ RetCell ra g.rsp.toBitVec ⋆
      (Reserve 0 t.regs.rsp.toBitVec ⋆ (AffAt dst res ⋆ R_write)) := by
    rw [hrsp, affAt_eq_w128x6]
    dsimp only [F] at hm5
    ecancel using hm5
  refine step_ret (k := 44) rfl (ra := ra) hfold ?_
  exact ⟨rfl,
    by dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]; rw [hrsp],
    hdf, ⟨hrbx, hrbp, hr12, hr13, hr14, hr15⟩, retcell_to_owned (hrsp ▸ hfold)⟩

theorem ecp_nistz384_select_w6_nohw_spec (L : Labels) [WellFormedLayout AsmD.select_w6_nohw]
    (hL : AsmD.select_w6_nohw.toExecutable.labels ⊆ L)
    (tbl : List RawAffinePoint) (old : RawAffinePoint) (lone ra : Int64)
    (R : DataMem → Prop)
    (hlone : L.label? ".LOne" = some lone)
    (hlone_align : lone.toBitVec.toNat % 16 = 0) :
    CallSpec AsmD.select_w6_nohw ra
      (fun t => tbl.length = 32 ∧ t.regs.rsi.toBitVec.toNat % 16 = 0 ∧
        SysV.Call 0 (LOne128At lone.toBitVec ⋆
          AffTableAt t.regs.rsi.toBitVec tbl ⋆ AffAt t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st =>
        let idx := (t.regs.rdx.toBitVec.take 32).toNat
        SysV.Ret 0 (LOne128At lone.toBitVec ⋆
          AffTableAt t.regs.rsi.toBitVec tbl ⋆
          AffAt t.regs.rdi.toBitVec (select1 .zero tbl idx) ⋆ R) ra t st)
      "ecp_nistz384_select_w6_nohw" (L := L) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? (k := 0) rfl]
  rintro t ⟨hlen, htbl_align, -, hdf, hmem⟩
  refine eventually_weaken _ _ _ _ ?_
    (select_w6_nohw_core hL hlone hlone_align hlen htbl_align hdf hmem
      (R_one := AffTableAt t.regs.rsi.toBitVec tbl ⋆ AffAt t.regs.rdi.toBitVec old ⋆ R)
      (R_tbl := LOne128At lone.toBitVec ⋆ AffAt t.regs.rdi.toBitVec old ⋆ R)
      (R_write := LOne128At lone.toBitVec ⋆ AffTableAt t.regs.rsi.toBitVec tbl ⋆ R)
      (fun _ _ => by ecancel)
      (fun _ _ => by ecancel)
      (fun _ _ => by ecancel))
  rintro st ⟨hpc, hrsp, hdf', hsaved, hm⟩
  exact ⟨hpc, hrsp, hdf', hsaved, by ecancel⟩

private theorem w6_avx2_loop_step {L : Labels} [WellFormedLayout AsmD.select_w6_avx2]
    (hL : AsmD.select_w6_avx2.toExecutable.labels ⊆ L)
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
        Eventually (step1 AsmD.select_w6_avx2.toExecutable L) post
          ⟨{ s with regs := g, zmms := z, status := st' }, AsmD.select_w6_avx2.toExecutable.addrOf 37⟩) →
      Eventually (step1 AsmD.select_w6_avx2.toExecutable L) post ⟨s, AsmD.select_w6_avx2.toExecutable.addrOf 11⟩ := by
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
        ecancel using hmem
      have hget_rsi : s.regs.get64 .rsi = ptr := hrsi
      let F := AffTableAt (ptr + 192#64) rest ⋆ R
      let m9v  : BitVec 256 := if decide (idx.toNat = k0) then BitVec.allOnes 256 else 0#256
      let m14v : BitVec 256 := if decide (idx.toNat = k0 + 1) then BitVec.allOnes 256 else 0#256
      refine step_label (k := 11) rfl ?_
      refine step_vmovdqa_rm (k := 12) rfl (val := p.y0)
        (R := Word256At (ptr + 32#64) p.y1 ⋆ Word256At (ptr + 64#64) p.y2 ⋆
          Word256At (ptr + 96#64) q.y0 ⋆ Word256At (ptr + 128#64) q.y1 ⋆ Word256At (ptr + 160#64) q.y2 ⋆ F)
        (by rw [hget_rsi, show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]; exact halign)
        (by dsimp only [F]; rw [hget_rsi, show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]; ecancel using hmem_pq) ?_
      refine step_vmovdqa_rm (k := 13) rfl (val := p.y1)
        (R := Word256At ptr p.y0 ⋆ Word256At (ptr + 64#64) p.y2 ⋆
          Word256At (ptr + 96#64) q.y0 ⋆ Word256At (ptr + 128#64) q.y1 ⋆ Word256At (ptr + 160#64) q.y2 ⋆ F)
        (by dsimp only; rw [hget_rsi]; exact aligned32_add halign (by decide))
        (by dsimp only [F]; rw [hget_rsi, show (32 : Int64).toBitVec = 32#64 from rfl]; ecancel using hmem_pq) ?_
      dsimp only
      refine step_vmovdqa_rm (k := 14) rfl (val := p.y2)
        (R := Word256At ptr p.y0 ⋆ Word256At (ptr + 32#64) p.y1 ⋆
          Word256At (ptr + 96#64) q.y0 ⋆ Word256At (ptr + 128#64) q.y1 ⋆ Word256At (ptr + 160#64) q.y2 ⋆ F)
        (by dsimp only; rw [hget_rsi]; exact aligned32_add halign (by decide))
        (by dsimp only [F]; rw [hget_rsi, show (64 : Int64).toBitVec = 64#64 from rfl]; ecancel using hmem_pq) ?_
      dsimp only
      refine step_vmovdqa_rm (k := 15) rfl (val := q.y0)
        (R := Word256At ptr p.y0 ⋆ Word256At (ptr + 32#64) p.y1 ⋆ Word256At (ptr + 64#64) p.y2 ⋆
          Word256At (ptr + 128#64) q.y1 ⋆ Word256At (ptr + 160#64) q.y2 ⋆ F)
        (by dsimp only; rw [hget_rsi]; exact aligned32_add halign (by decide))
        (by dsimp only [F]; rw [hget_rsi, show (96 : Int64).toBitVec = 96#64 from rfl]; ecancel using hmem_pq) ?_
      dsimp only
      refine step_vmovdqa_rm (k := 16) rfl (val := q.y1)
        (R := Word256At ptr p.y0 ⋆ Word256At (ptr + 32#64) p.y1 ⋆ Word256At (ptr + 64#64) p.y2 ⋆
          Word256At (ptr + 96#64) q.y0 ⋆ Word256At (ptr + 160#64) q.y2 ⋆ F)
        (by dsimp only; rw [hget_rsi]; exact aligned32_add halign (by decide))
        (by dsimp only [F]; rw [hget_rsi, show (128 : Int64).toBitVec = 128#64 from rfl]; ecancel using hmem_pq) ?_
      dsimp only
      refine step_vmovdqa_rm (k := 17) rfl (val := q.y2)
        (R := Word256At ptr p.y0 ⋆ Word256At (ptr + 32#64) p.y1 ⋆ Word256At (ptr + 64#64) p.y2 ⋆
          Word256At (ptr + 96#64) q.y0 ⋆ Word256At (ptr + 128#64) q.y1 ⋆ F)
        (by dsimp only; rw [hget_rsi]; exact aligned32_add halign (by decide))
        (by dsimp only [F]; rw [hget_rsi, show (160 : Int64).toBitVec = 160#64 from rfl]; ecancel using hmem_pq) ?_
      dsimp only
      refine abstract_zmms fun zld hzld => ?_
      have hzld_6  : zld.get (.ymm .mm6)  = p.y0 := by zmm_simp [hzld]
      have hzld_7  : zld.get (.ymm .mm7)  = p.y1 := by zmm_simp [hzld]
      have hzld_8  : zld.get (.ymm .mm8)  = p.y2 := by zmm_simp [hzld]
      have hzld_11 : zld.get (.ymm .mm11) = q.y0 := by zmm_simp [hzld]
      have hzld_12 : zld.get (.ymm .mm12) = q.y1 := by zmm_simp [hzld]
      have hzld_13 : zld.get (.ymm .mm13) = q.y2 := by zmm_simp [hzld]
      have hzld_o (r : RegMm) (h6 : r ≠ .mm6) (h7 : r ≠ .mm7) (h8 : r ≠ .mm8)
          (h11 : r ≠ .mm11) (h12 : r ≠ .mm12) (h13 : r ≠ .mm13) :
          zld.get (.ymm r) = s.zmms.get (.ymm r) := by
        zmm_simp [hzld, h6.symm, h7.symm, h8.symm, h11.symm, h12.symm, h13.symm]
      clear hzld
      refine step_vpcmpeqd_rrr (k := 18) rfl ?_; dsimp only
      refine step_vpcmpeqd_rrr (k := 19) rfl ?_; dsimp only
      refine step_vpaddd_rrr (k := 20) rfl ?_; dsimp only
      refine step_vpaddd_rrr (k := 21) rfl ?_; dsimp only
      refine step_lea_disp (k := 22) rfl ?_; dsimp only
      refine abstract_zmms fun z0 hz0 => ?_
      have hz0_6  : z0.get (.ymm .mm6)  = p.y0 := by zmm_simp [hz0, hzld_6]
      have hz0_7  : z0.get (.ymm .mm7)  = p.y1 := by zmm_simp [hz0, hzld_7]
      have hz0_8  : z0.get (.ymm .mm8)  = p.y2 := by zmm_simp [hz0, hzld_8]
      have hz0_11 : z0.get (.ymm .mm11) = q.y0 := by zmm_simp [hz0, hzld_11]
      have hz0_12 : z0.get (.ymm .mm12) = q.y1 := by zmm_simp [hz0, hzld_12]
      have hz0_13 : z0.get (.ymm .mm13) = q.y2 := by zmm_simp [hz0, hzld_13]
      have hz0_9 : z0.get (.ymm .mm9) = m9v := by
        zmm_simp [hz0, hzld_o, hm5, hm1, vpcmpeqd_broadcast8, bv32_beq_ofNat (n := k0) (by omega)]
      have hz0_14 : z0.get (.ymm .mm14) = m14v := by
        zmm_simp [hz0, hzld_o, hm10, hm1, vpcmpeqd_broadcast8, bv32_beq_ofNat (n := k0 + 1) (by omega)]
      have hz0_5 : z0.get (.ymm .mm5) = broadcast8 (BitVec.ofNat 32 (k0 + 2)) := by
        zmm_simp [hz0, hzld_o, hm5, hm0, vpaddd_broadcast8, BitVec.ofNat_add]
      have hz0_10 : z0.get (.ymm .mm10) = broadcast8 (BitVec.ofNat 32 (k0 + 2 + 1)) := by
        zmm_simp [hz0, hzld_o, hm10, hm0, vpaddd_broadcast8, BitVec.ofNat_add]
        congr 1
        bv_omega
      have hz0_lo (r : RegMm) (h5 : r ≠ .mm5) (h6 : r ≠ .mm6) (h7 : r ≠ .mm7) (h8 : r ≠ .mm8)
          (h9 : r ≠ .mm9) (h10 : r ≠ .mm10) (h11 : r ≠ .mm11) (h12 : r ≠ .mm12)
          (h13 : r ≠ .mm13) (h14 : r ≠ .mm14) :
          z0.get (.ymm r) = s.zmms.get (.ymm r) := by
        zmm_simp [hz0, h5.symm, h9.symm, h10.symm, h14.symm, hzld_o r h6 h7 h8 h11 h12 h13]
      clear hz0
      refine step_vpand_abs (k := 23) rfl hz0_6 hz0_9 fun z1 h1a h1o => ?_; dsimp only
      refine step_vpand_abs (k := 24) rfl
        (by zmm_simp [h1o, hz0_7]) (by zmm_simp [h1o, hz0_9]) fun z2 h2a h2o => ?_; dsimp only
      refine step_vpand_abs (k := 25) rfl
        (by zmm_simp [h2o, h1o, hz0_8])
        (by zmm_simp [h2o, h1o, hz0_9]) fun z3 h3a h3o => ?_; dsimp only
      refine step_vpand_abs (k := 26) rfl
        (by zmm_simp [h3o, h2o, h1o, hz0_11])
        (by zmm_simp [h3o, h2o, h1o, hz0_14]) fun z4 h4a h4o => ?_; dsimp only
      refine step_vpand_abs (k := 27) rfl
        (by zmm_simp [h4o, h3o, h2o, h1o, hz0_12])
        (by zmm_simp [h4o, h3o, h2o, h1o, hz0_14]) fun z5 h5a h5o => ?_; dsimp only
      refine step_vpand_abs (k := 28) rfl
        (by zmm_simp [h5o, h4o, h3o, h2o, h1o, hz0_13])
        (by zmm_simp [h5o, h4o, h3o, h2o, h1o, hz0_14]) fun z6 h6a h6o => ?_; dsimp only
      refine step_vpxor_abs (k := 29) rfl
        (by zmm_simp [h6o, h5o, h4o, h3o, h2o, h1o, hz0_lo, hm2])
        (by zmm_simp [h6o, h5o, h4o, h3o, h2o, h1a]) fun z7 h7a h7o => ?_; dsimp only
      refine step_vpxor_abs (k := 30) rfl
        (by zmm_simp [h7o, h6o, h5o, h4o, h3o, h2o, h1o, hz0_lo, hm3])
        (by zmm_simp [h7o, h6o, h5o, h4o, h3o, h2a]) fun z8 h8a h8o => ?_; dsimp only
      refine step_vpxor_abs (k := 31) rfl
        (by zmm_simp [h8o, h7o, h6o, h5o, h4o, h3o, h2o, h1o, hz0_lo, hm4])
        (by zmm_simp [h8o, h7o, h6o, h5o, h4o, h3a]) fun z9 h9a h9o => ?_; dsimp only
      refine step_vpxor_abs (k := 32) rfl
        (by zmm_simp [h9o, h8o, h7a])
        (by zmm_simp [h9o, h8o, h7o, h6o, h5o, h4a]) fun z10 h10a h10o => ?_; dsimp only
      refine step_vpxor_abs (k := 33) rfl
        (by zmm_simp [h10o, h9o, h8a])
        (by zmm_simp [h10o, h9o, h8o, h7o, h6o, h5a]) fun z11 h11a h11o => ?_; dsimp only
      refine step_vpxor_abs (k := 34) rfl
        (by zmm_simp [h11o, h10o, h9a])
        (by zmm_simp [h11o, h10o, h9o, h8o, h7o, h6a]) fun z12 h12a h12o => ?_; dsimp only
      refine step_dec_r (k := 35) rfl ?_
      intro st' hzf; dsimp only
      have hrax' : s.regs.get64 .rax - 1#64 = BitVec.ofNat 64 m' := by
        dsimp only [Reg64s.get64]; rw [hrax, bv64_succ_sub_one]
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
        zmm_simp [h12o, h11o, h10a]
        exact hacc2 _ _ _ (fun h => (hz_here h).1)
      have hf1 : z12.get (.ymm .mm3) = if idx.toNat = k0 then p.y1 else if idx.toNat = k0 + 1 then q.y1 else a1 := by
        zmm_simp [h12o, h11a]
        exact hacc2 _ _ _ (fun h => (hz_here h).2.1)
      have hf2 : z12.get (.ymm .mm4) = if idx.toNat = k0 then p.y2 else if idx.toNat = k0 + 1 then q.y2 else a2 := by
        rw [h12a]; exact hacc2 _ _ _ (fun h => (hz_here h).2.2)
      cases m' with
      | zero =>
        have hrest_nil : rest = [] := List.eq_nil_of_length_eq_zero hrest_len
        subst hrest_nil
        refine step_jnz_fallthrough (k := 36) rfl (by simpa using hzf') ?_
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
        have hloop : L.label? ".Lselect_loop_avx2_w6" = some (AsmD.select_w6_avx2.toExecutable.addrOf 11) :=
          hL _ _ (Kraken.label?_eq_some_addrOf (p := AsmD.select_w6_avx2) (k := 11) (lbl := ".Lselect_loop_avx2_w6") rfl)
        refine step_jnz_taken (k := 36) rfl hloop (by simp [hzf']) ?_
        refine ih rest (k0 + 2) (ptr + 192#64)
          (if idx.toNat = k0 then p.y0 else if idx.toNat = k0 + 1 then q.y0 else a0)
          (if idx.toNat = k0 then p.y1 else if idx.toNat = k0 + 1 then q.y1 else a1)
          (if idx.toNat = k0 then p.y2 else if idx.toNat = k0 + 1 then q.y2 else a2)
          _ (AffAt ptr p ⋆ AffAt (ptr + 96#64) q ⋆ R)
          (by omega) hrest_len (by omega) (aligned32_add halign (by decide))
          (by dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]; exact hrax')
          (by dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]; rw [hrsi]; rfl)
          hrdi
          (by zmm_simp [h12o, h11o, h10o, h9o, h8o, h7o, h6o, h5o, h4o, h3o, h2o, h1o, hz0_lo, hm0])
          (by zmm_simp [h12o, h11o, h10o, h9o, h8o, h7o, h6o, h5o, h4o, h3o, h2o, h1o, hz0_lo, hm1])
          (by zmm_simp [h12o, h11o, h10o, h9o, h8o, h7o, h6o, h5o, h4o, h3o, h2o, h1o, hz0_5])
          (by zmm_simp [h12o, h11o, h10o, h9o, h8o, h7o, h6o, h5o, h4o, h3o, h2o, h1o, hz0_10])
          hf0 hf1 hf2
          (fun hr => by
            have hne1 : idx.toNat ≠ k0 := by omega
            have hne2 : idx.toNat ≠ k0 + 1 := by omega
            have hz := hzero ⟨by omega, by simp at hr ⊢; omega⟩
            simp [hne1, hne2, hz])
          (by dsimp only
              rw [AffTableAt, AffTableAt,
                  show ptr + 96#64 + 96#64 = ptr + 192#64 by rw [BitVec.add_assoc]; rfl] at hmem
              ecancel)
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

private theorem select_w6_avx2_core {L : Labels} [WellFormedLayout AsmD.select_w6_avx2]
    (hL : AsmD.select_w6_avx2.toExecutable.labels ⊆ L)
    {lone ltwo ra : Int64}
    (hlone : L.label? ".LOne" = some lone) (hltwo : L.label? ".LTwo" = some ltwo)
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
    Eventually (step1 AsmD.select_w6_avx2.toExecutable L)
      (fun st => st.pc = ra ∧
        st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧
        st.data.df = false ∧
        SysV.SavedRegs t st.data ∧
        st.data.dmem =⋆ Owned 8 t.regs.rsp.toBitVec ⋆
          (Reserve 0 t.regs.rsp.toBitVec ⋆ (AffAt t.regs.rdi.toBitVec res ⋆ R_write)))
      ⟨t, AsmD.select_w6_avx2.toExecutable.addrOf 0⟩ := by
  let idx32 : BitVec 32 := t.regs.rdx.toBitVec.take 32
  let dst := t.regs.rdi.toBitVec
  let res := select1 .zero tbl idx32.toNat
  have hm_one := lift_frame hmem hp_one
  have hm_two := lift_frame hmem hp_two
  have hm_tbl := lift_frame hmem hp_tbl
  have hm_w : t.dmem =⋆
      Word256At dst old.y0 ⋆ Word256At (dst + 32#64) old.y1 ⋆ Word256At (dst + 64#64) old.y2 ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ Reserve 0 t.regs.rsp.toBitVec ⋆ R_write) := by
    have h1 := lift_frame hmem hp_write
    rw [affAt_eq_w256x3] at h1
    ecancel using h1
  refine step_label (k := 0) rfl ?_
  refine step_vzeroupper (k := 1) rfl ?_
  refine step_vmovdqa_r_rip (k := 2) rfl hltwo hltwo_align (val := broadcast8 2#32) hm_two ?_; dsimp only
  refine step_vpxor_self (k := 3) rfl ?_; dsimp only
  refine step_vpxor_self (k := 4) rfl ?_; dsimp only
  refine step_vpxor_self (k := 5) rfl ?_; dsimp only
  refine abstract_zmms fun za hza => ?_
  have hza0 : za.get (.ymm .mm0) = broadcast8 2#32 := by zmm_simp [hza]
  have hza2 : za.get (.ymm .mm2) = 0#256 := by zmm_simp [hza]
  have hza3 : za.get (.ymm .mm3) = 0#256 := by zmm_simp [hza]
  have hza4 : za.get (.ymm .mm4) = 0#256 := by zmm_simp [hza]
  clear hza
  refine step_vmovdqa_r_rip (k := 6) rfl hlone hlone_align (val := broadcast8 1#32) hm_one ?_; dsimp only
  refine step_vmovdqa_r_rip (k := 7) rfl hltwo hltwo_align (val := broadcast8 2#32) hm_two ?_; dsimp only
  refine step_vmovd_r32_xmm (k := 8) rfl ?_; dsimp only
  refine abstract_zmms fun zb hzb => ?_
  have hzb_oy (r : RegMm) (h1 : r ≠ .mm1) (h5 : r ≠ .mm5) (h10 : r ≠ .mm10) :
      zb.get (.ymm r) = za.get (.ymm r) := by
    zmm_simp [hzb, h1.symm, h5.symm, h10.symm]
  have hzb1  : zb.get (.ymm .mm1)  = (idx32.zeroExtend 128).zeroExtend 256 := by zmm_simp [hzb]
  have hzb5  : zb.get (.ymm .mm5)  = broadcast8 1#32 := by zmm_simp [hzb]
  have hzb10 : zb.get (.ymm .mm10) = broadcast8 2#32 := by zmm_simp [hzb]
  clear hzb
  refine step_vpermd_rrr (k := 9) rfl ?_; dsimp only
  refine abstract_zmms fun zc hzc => ?_
  have hze : (idx32.zeroExtend 128).zeroExtend 256 = idx32.zeroExtend 256 := by
    apply BitVec.eq_of_toNat_eq
    have := idx32.isLt
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
    omega
  have hzc_oy (r : RegMm) (h1 : r ≠ .mm1) : zc.get (.ymm r) = zb.get (.ymm r) := by
    zmm_simp [hzc, h1.symm]
  have hzc1 : zc.get (.ymm .mm1) = broadcast8 idx32 := by
    zmm_simp [hzc, hzb1, hze, hzb_oy, hza2]
    exact vpermd_0_zeroExtend idx32
  clear hzc
  refine step_mov_ri (k := 10) rfl ?_; dsimp only
  refine w6_avx2_loop_step hL 16 tbl 1 t.regs.rsi.toBitVec
    0#256 0#256 0#256 _ _
    (by omega) (by omega) (by omega) htbl_align rfl rfl rfl
    (by zmm_simp [hzc_oy, hzb_oy, hza0]) hzc1
    (by zmm_simp [hzc_oy, hzb5])
    (by zmm_simp [hzc_oy, hzb10])
    (by zmm_simp [hzc_oy, hzb_oy, hza2])
    (by zmm_simp [hzc_oy, hzb_oy, hza3])
    (by zmm_simp [hzc_oy, hzb_oy, hza4])
    (fun _ => ⟨rfl, rfl, rfl⟩)
    hm_tbl ?_
  intro g z st' hrsp hrdi hrbx hrbp hr12 hr13 hr14 hr15 hz2 hz3 hz4
  dsimp only [Reg64s.set64] at hrsp hrdi hrbx hrbp hr12 hr13 hr14 hr15
  have ⟨hy0, hy1, hy2⟩ := aff_zero_ys
  rw [dite_select1 _ hy0] at hz2; rw [dite_select1 _ hy1] at hz3; rw [dite_select1 _ hy2] at hz4
  have hdi_bv : g.get64 .rdi = dst := congrArg UInt64.toBitVec hrdi
  let F := RetCell ra t.regs.rsp.toBitVec ⋆ Reserve 0 t.regs.rsp.toBitVec ⋆ R_write
  refine step_vmovdqu_mr (k := 37) rfl (old := old.y0)
    (R := Word256At (dst + 32#64) old.y1 ⋆ Word256At (dst + 64#64) old.y2 ⋆ F)
    (by dsimp only [F]; rw [hdi_bv, show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]; ecancel) fun m0 hm0 => ?_
  rw [hdi_bv, show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero, hz2] at hm0
  refine step_vmovdqu_mr (k := 38) rfl (old := old.y1)
    (R := Word256At dst res.y0 ⋆ Word256At (dst + 64#64) old.y2 ⋆ F)
    (by rw [hdi_bv, show (32 : Int64).toBitVec = 32#64 from rfl]; ecancel) fun m1 hm1 => ?_
  rw [hdi_bv, show (32 : Int64).toBitVec = 32#64 from rfl, hz3] at hm1
  refine step_vmovdqu_mr (k := 39) rfl (old := old.y2)
    (R := Word256At dst res.y0 ⋆ Word256At (dst + 32#64) res.y1 ⋆ F)
    (by rw [hdi_bv, show (64 : Int64).toBitVec = 64#64 from rfl]; ecancel) fun m2 hm2 => ?_
  rw [hdi_bv, show (64 : Int64).toBitVec = 64#64 from rfl, hz4] at hm2
  refine step_vzeroupper (k := 40) rfl ?_
  have hfold : m2 =⋆ RetCell ra g.rsp.toBitVec ⋆
      (Reserve 0 t.regs.rsp.toBitVec ⋆ (AffAt dst res ⋆ R_write)) := by
    rw [hrsp, affAt_eq_w256x3]
    dsimp only [F] at hm2
    ecancel
  refine step_ret (k := 41) rfl (ra := ra) hfold ?_
  exact ⟨rfl,
    by dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]; rw [hrsp],
    hdf, ⟨hrbx, hrbp, hr12, hr13, hr14, hr15⟩, retcell_to_owned (hrsp ▸ hfold)⟩

theorem ecp_nistz384_select_w6_avx2_spec (L : Labels) [WellFormedLayout AsmD.select_w6_avx2]
    (hL : AsmD.select_w6_avx2.toExecutable.labels ⊆ L)
    (tbl : List RawAffinePoint) (old : RawAffinePoint) (lone ltwo ra : Int64)
    (R : DataMem → Prop)
    (hlone : L.label? ".LOne" = some lone) (hltwo : L.label? ".LTwo" = some ltwo)
    (hlone_align : lone.toBitVec.toNat % 32 = 0)
    (hltwo_align : ltwo.toBitVec.toNat % 32 = 0) :
    CallSpec AsmD.select_w6_avx2 ra
      (fun t => tbl.length = 32 ∧ t.regs.rsi.toBitVec.toNat % 32 = 0 ∧
        SysV.Call 0 (LOne256At lone.toBitVec ⋆ LTwo256At ltwo.toBitVec ⋆
          AffTableAt t.regs.rsi.toBitVec tbl ⋆ AffAt t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st =>
        let idx := (t.regs.rdx.toBitVec.take 32).toNat
        SysV.Ret 0 (LOne256At lone.toBitVec ⋆ LTwo256At ltwo.toBitVec ⋆
          AffTableAt t.regs.rsi.toBitVec tbl ⋆
          AffAt t.regs.rdi.toBitVec (select1 .zero tbl idx) ⋆ R) ra t st)
      "ecp_nistz384_select_w6_avx2" (L := L) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? (k := 0) rfl]
  rintro t ⟨hlen, htbl_align, -, hdf, hmem⟩
  refine eventually_weaken _ _ _ _ ?_
    (select_w6_avx2_core hL hlone hltwo hlone_align hltwo_align hlen htbl_align hdf hmem
      (R_one := LTwo256At ltwo.toBitVec ⋆ AffTableAt t.regs.rsi.toBitVec tbl ⋆
        AffAt t.regs.rdi.toBitVec old ⋆ R)
      (R_two := LOne256At lone.toBitVec ⋆ AffTableAt t.regs.rsi.toBitVec tbl ⋆
        AffAt t.regs.rdi.toBitVec old ⋆ R)
      (R_tbl := LOne256At lone.toBitVec ⋆ LTwo256At ltwo.toBitVec ⋆
        AffAt t.regs.rdi.toBitVec old ⋆ R)
      (R_write := LOne256At lone.toBitVec ⋆ LTwo256At ltwo.toBitVec ⋆
        AffTableAt t.regs.rsi.toBitVec tbl ⋆ R)
      (fun _ _ => by ecancel)
      (fun _ _ => by ecancel)
      (fun _ _ => by ecancel)
      (fun _ _ => by ecancel))
  rintro st ⟨hpc, hrsp, hdf', hsaved, hm⟩
  exact ⟨hpc, hrsp, hdf', hsaved, by ecancel⟩

end P384.SelectW6
