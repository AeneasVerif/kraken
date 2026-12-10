import Kraken.SeparationTactics
import P384.AsmD
import P384.AvxRules
import P384.MontSep

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Std.ExtHashMap
open Kraken (WellFormedLayout Labels)
open Kraken.X64
open Kraken.X64.Stack
open P384.MontCommon
open P384.OrdInstrRules
open P384.AvxRules

namespace P384.SelectW5

def select1 {α : Type} (zero : α) (tbl : List α) (idx : Nat) : α :=
  if h : 1 ≤ idx ∧ idx ≤ tbl.length then tbl[idx - 1] else zero

theorem select1_jac_rep (tbl : List RawJacobianPoint) (pts : List JacobianPoint)
    (hlen : tbl.length = pts.length)
    (hrep : ∀ i (hi : i < tbl.length), JacobianRep tbl[i] (pts[i]'(hlen ▸ hi)))
    (idx : Nat) :
    JacobianRep (select1 .zero tbl idx) (select1 0 pts idx) := by
  unfold select1
  by_cases h : 1 ≤ idx ∧ idx ≤ tbl.length
  · have h' : 1 ≤ idx ∧ idx ≤ pts.length := ⟨h.1, hlen ▸ h.2⟩
    simp only [h, h']
    exact hrep (idx - 1) (by omega)
  · have h' : ¬(1 ≤ idx ∧ idx ≤ pts.length) := by omega
    simp only [h, h', ↓reduceDIte]
    exact jacobianRep_zero

local macro "zmm_simp" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp only [$[$hs],*,
    get_xmm_setLegacy_self, get_ymm_set_self, get_xmm_set_self,
    get_xmm_set_ymm_self, get_ymm_set_xmm_self,
    get_xmm_setLegacy_ne, get_ymm_set_ymm_ne,
    get_xmm_set_ymm_ne, get_ymm_set_xmm_ne, get_xmm_set_xmm_ne,
    ne_eq, reduceCtorEq, not_false_eq_true]; try rfl))

theorem lift_frame {m : DataMem} {A B P Q R : DataMem → Prop}
    (h : m =⋆ A ⋆ (B ⋆ P)) (hp : ∀ m0, P m0 → m0 =⋆ Q ⋆ R) :
    m =⋆ Q ⋆ (A ⋆ B ⋆ R) :=
  sep_mp (by ecancel)
    (sep_lift_right (fun _ hm => sep_lift_right hp (sep_mp (sep_comm _ _) hm))
      (sep_mp (sep_comm _ _) h))

theorem dite_select1 {α β : Type} {zero : α} {z0 : β} (f : α → β) (hf0 : f zero = z0)
    (tbl : List α) (idx : Nat) :
    (if h : 1 ≤ idx ∧ idx < 1 + tbl.length then f (tbl[idx - 1]) else z0) =
    f (select1 zero tbl idx) := by
  dsimp only [select1]
  by_cases h : 1 ≤ idx ∧ idx ≤ tbl.length
  · have h' : 1 ≤ idx ∧ idx < 1 + tbl.length := by omega
    simp [h, h']
  · have h' : ¬(1 ≤ idx ∧ idx < 1 + tbl.length) := by omega
    simp [h, h', hf0]

theorem bv32_beq_ofNat {idx : BitVec 32} {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.ofNat 32 n == idx) = decide (idx.toNat = n) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h; rw [← h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  · intro h; apply BitVec.eq_of_toNat_eq; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

theorem bv64_succ_sub_one (m : Nat) :
    BitVec.ofNat 64 (m + 1) - 1#64 = BitVec.ofNat 64 m := by
  rw [BitVec.ofNat_add, BitVec.sub_eq_add_neg, BitVec.add_assoc,
      show BitVec.ofNat 64 1 + -1#64 = 0#64 from rfl, BitVec.add_zero]

theorem bv64_ofNat_eq_zero_iff {m : Nat} (hm : m < 2 ^ 64) :
    (BitVec.ofNat 64 m == 0#64) = decide (m = 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm] at this
    exact this
  · rintro rfl; rfl

private theorem step_w5_sse_lane {L : Labels} [WellFormedLayout AsmD.select_w5_nohw] {k : Nat}
    {off : Int64} {acc : RegMm}
    (h0 : AsmD.select_w5_nohw[k]?     = some (.instr (.avx .W64 .W128 (.movdqa (.avx (.xmm .mm12)) (.mem ⟨some (.reg .rsi), none, .int64 off⟩)))))
    (h1 : AsmD.select_w5_nohw[k + 1]? = some (.instr (.avx .W64 .W128 (.pand (.avx (.xmm .mm12)) (.avx (.xmm .mm13))))))
    (h2 : AsmD.select_w5_nohw[k + 2]? = some (.instr (.avx .W64 .W128 (.por  (.avx (.xmm acc))   (.avx (.xmm .mm12))))))
    (hne12 : acc ≠ .mm12 := by decide)
    {s : MachineData} {val a mask : BitVec 128} {R : DataMem → Prop} {post : @Post MachineState}
    (halign : (s.regs.get64 .rsi + off.toBitVec).toNat % 16 = 0)
    (hmem : s.dmem =⋆ Word128At (s.regs.get64 .rsi + off.toBitVec) val ⋆ R)
    (hmask : s.zmms.get (.xmm .mm13) = mask)
    (hacc  : s.zmms.get (.xmm acc) = a)
    (hk : ∀ z' : RegZmms,
      z'.get (.xmm acc) = (a ||| (val &&& mask)) →
      (∀ r : RegMm, r ≠ acc → r ≠ .mm12 → z'.get (.xmm r) = s.zmms.get (.xmm r)) →
      Eventually (step1 AsmD.select_w5_nohw.toExecutable L) post ⟨{ s with zmms := z' }, AsmD.select_w5_nohw.toExecutable.addrOf (k + 3)⟩) :
    Eventually (step1 AsmD.select_w5_nohw.toExecutable L) post ⟨s, AsmD.select_w5_nohw.toExecutable.addrOf k⟩ := by
  refine step_movdqa_rm h0 (val := val) halign hmem ?_
  refine step_pand_rr h1 ?_
  refine step_por_rr h2 ?_
  refine hk _ ?_ ?_
  · zmm_simp [hne12.symm, hacc, hmask]
  · intro r hra hr12
    zmm_simp [hra.symm, hr12.symm]

private theorem step_w5_avx2_lane256 {L : Labels} [WellFormedLayout AsmD.select_w5_avx2]
    {k : Nat} {off : Int64} {mreg acc : RegMm}
    (h0 : AsmD.select_w5_avx2[k]?     = some (.instr (.avx .W64 .W256 (.vpand (.avx (.ymm .mm11)) (.avx (.ymm mreg)) (.mem ⟨some (.reg .rsi), none, .int64 off⟩)))))
    (h1 : AsmD.select_w5_avx2[k + 1]? = some (.instr (.avx .W64 .W256 (.vpxor (.avx (.ymm acc))   (.avx (.ymm acc))  (.avx (.ymm .mm11))))))
    (ha11 : acc ≠ .mm11 := by decide)
    {s : MachineData} {val a mask : BitVec 256} {R : DataMem → Prop} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Word256At (s.regs.get64 .rsi + off.toBitVec) val ⋆ R)
    (hmask : s.zmms.get (.ymm mreg) = mask)
    (hacc  : s.zmms.get (.ymm acc) = a)
    (hk : ∀ z' : RegZmms,
      z'.get (.ymm acc) = (a ^^^ (mask &&& val)) →
      (∀ r : RegMm, r ≠ acc → r ≠ .mm11 → z'.get (.ymm r) = s.zmms.get (.ymm r)) →
      (∀ r : RegMm, r ≠ acc → r ≠ .mm11 → z'.get (.xmm r) = s.zmms.get (.xmm r)) →
      Eventually (step1 AsmD.select_w5_avx2.toExecutable L) post ⟨{ s with zmms := z' }, AsmD.select_w5_avx2.toExecutable.addrOf (k + 2)⟩) :
    Eventually (step1 AsmD.select_w5_avx2.toExecutable L) post ⟨s, AsmD.select_w5_avx2.toExecutable.addrOf k⟩ := by
  refine step_vpand_rrm h0 (val := val) hmem ?_
  refine step_vpxor_rrr h1 ?_
  refine hk _ ?_ ?_ ?_
  · zmm_simp [ha11.symm, hacc, hmask]
  · intro r hra hr11
    zmm_simp [hra.symm, hr11.symm]
  · intro r hra hr11
    zmm_simp [hra.symm, hr11.symm]

private theorem step_w5_avx2_lane128 {L : Labels} [WellFormedLayout AsmD.select_w5_avx2]
    {k : Nat} {off : Int64} {mreg : RegMm}
    (h0 : AsmD.select_w5_avx2[k]?     = some (.instr (.avx .W64 .W128 (.vpand (.avx (.xmm .mm11)) (.avx (.xmm mreg)) (.mem ⟨some (.reg .rsi), none, .int64 off⟩)))))
    (h1 : AsmD.select_w5_avx2[k + 1]? = some (.instr (.avx .W64 .W128 (.vpxor (.avx (.xmm .mm6))  (.avx (.xmm .mm6)) (.avx (.xmm .mm11))))))
    {s : MachineData} {val a mask : BitVec 128} {R : DataMem → Prop} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Word128At (s.regs.get64 .rsi + off.toBitVec) val ⋆ R)
    (hmask : s.zmms.get (.xmm mreg) = mask)
    (hacc  : s.zmms.get (.xmm .mm6) = a)
    (hk : ∀ z' : RegZmms,
      z'.get (.xmm .mm6) = (a ^^^ (mask &&& val)) →
      (∀ r : RegMm, r ≠ .mm6 → r ≠ .mm11 → z'.get (.ymm r) = s.zmms.get (.ymm r)) →
      (∀ r : RegMm, r ≠ .mm6 → r ≠ .mm11 → z'.get (.xmm r) = s.zmms.get (.xmm r)) →
      Eventually (step1 AsmD.select_w5_avx2.toExecutable L) post ⟨{ s with zmms := z' }, AsmD.select_w5_avx2.toExecutable.addrOf (k + 2)⟩) :
    Eventually (step1 AsmD.select_w5_avx2.toExecutable L) post ⟨s, AsmD.select_w5_avx2.toExecutable.addrOf k⟩ := by
  refine step_vpand_xmm_rrm h0 (val := val) hmem ?_
  refine step_vpxor_xmm_rrr h1 ?_
  refine hk _ ?_ ?_ ?_
  · zmm_simp [hacc, hmask]
  · intro r hra hr11
    zmm_simp [hra.symm, hr11.symm]
  · intro r hra hr11
    zmm_simp [hra.symm, hr11.symm]

private theorem w5_nohw_loop_step {L : Labels} [WellFormedLayout AsmD.select_w5_nohw]
    (hL : AsmD.select_w5_nohw.toExecutable.labels ⊆ L)
    {idx : BitVec 32} {dst : BitVec 64} {post : @Post MachineState} :
    ∀ (rem : List RawJacobianPoint) (k0 : Nat) (ptr : BitVec 64)
      (a0 a1 a2 a3 a4 a5 a6 a7 a8 : BitVec 128) (s : MachineData) (R : DataMem → Prop),
      1 ≤ rem.length →
      k0 + rem.length ≤ 17 →
      ptr.toNat % 16 = 0 →
      s.regs.rax.toBitVec = BitVec.ofNat 64 rem.length →
      s.regs.rsi.toBitVec = ptr →
      s.regs.rdi.toBitVec = dst →
      s.zmms.get (.xmm .mm0) = broadcast4 1#32 →
      s.zmms.get (.xmm .mm1) = broadcast4 idx →
      s.zmms.get (.xmm .mm11) = broadcast4 (BitVec.ofNat 32 k0) →
      s.zmms.get (.xmm .mm2) = a0 → s.zmms.get (.xmm .mm3) = a1 →
      s.zmms.get (.xmm .mm4) = a2 → s.zmms.get (.xmm .mm5) = a3 →
      s.zmms.get (.xmm .mm6) = a4 → s.zmms.get (.xmm .mm7) = a5 →
      s.zmms.get (.xmm .mm8) = a6 → s.zmms.get (.xmm .mm9) = a7 →
      s.zmms.get (.xmm .mm10) = a8 →
      ((k0 ≤ idx.toNat ∧ idx.toNat < k0 + rem.length) →
        a0 = 0#128 ∧ a1 = 0#128 ∧ a2 = 0#128 ∧ a3 = 0#128 ∧ a4 = 0#128 ∧
        a5 = 0#128 ∧ a6 = 0#128 ∧ a7 = 0#128 ∧ a8 = 0#128) →
      (s.dmem =⋆ JacTableAt ptr rem ⋆ R) →
      (∀ (g : Reg64s) (z : RegZmms) (st' : StatusFlags),
        g.rsp = s.regs.rsp → g.rdi = s.regs.rdi →
        g.rbx = s.regs.rbx → g.rbp = s.regs.rbp →
        g.r12 = s.regs.r12 → g.r13 = s.regs.r13 →
        g.r14 = s.regs.r14 → g.r15 = s.regs.r15 →
        z.get (.xmm .mm2)  = (if h : k0 ≤ idx.toNat ∧ idx.toNat < k0 + rem.length then rem[idx.toNat - k0].w0 else a0) →
        z.get (.xmm .mm3)  = (if h : k0 ≤ idx.toNat ∧ idx.toNat < k0 + rem.length then rem[idx.toNat - k0].w1 else a1) →
        z.get (.xmm .mm4)  = (if h : k0 ≤ idx.toNat ∧ idx.toNat < k0 + rem.length then rem[idx.toNat - k0].w2 else a2) →
        z.get (.xmm .mm5)  = (if h : k0 ≤ idx.toNat ∧ idx.toNat < k0 + rem.length then rem[idx.toNat - k0].w3 else a3) →
        z.get (.xmm .mm6)  = (if h : k0 ≤ idx.toNat ∧ idx.toNat < k0 + rem.length then rem[idx.toNat - k0].w4 else a4) →
        z.get (.xmm .mm7)  = (if h : k0 ≤ idx.toNat ∧ idx.toNat < k0 + rem.length then rem[idx.toNat - k0].w5 else a5) →
        z.get (.xmm .mm8)  = (if h : k0 ≤ idx.toNat ∧ idx.toNat < k0 + rem.length then rem[idx.toNat - k0].w6 else a6) →
        z.get (.xmm .mm9)  = (if h : k0 ≤ idx.toNat ∧ idx.toNat < k0 + rem.length then rem[idx.toNat - k0].w7 else a7) →
        z.get (.xmm .mm10) = (if h : k0 ≤ idx.toNat ∧ idx.toNat < k0 + rem.length then rem[idx.toNat - k0].w8 else a8) →
        Eventually (step1 AsmD.select_w5_nohw.toExecutable L) post
          ⟨{ s with regs := g, zmms := z, status := st' }, AsmD.select_w5_nohw.toExecutable.addrOf 49⟩) →
      Eventually (step1 AsmD.select_w5_nohw.toExecutable L) post ⟨s, AsmD.select_w5_nohw.toExecutable.addrOf 15⟩ := by
  intro rem
  induction rem with
  | nil =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ hlen
    simp at hlen
  | cons p rest ih =>
    intro k0 ptr a0 a1 a2 a3 a4 a5 a6 a7 a8 s R
      _ hbound halign hrax hrsi hrdi hm0 hm1 hm11
      hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9 hm10 hzero hmem hcont
    have hmem_p : s.dmem =⋆
        Word128At ptr p.w0 ⋆ Word128At (ptr + 16#64) p.w1 ⋆ Word128At (ptr + 32#64) p.w2 ⋆
        Word128At (ptr + 48#64) p.w3 ⋆ Word128At (ptr + 64#64) p.w4 ⋆ Word128At (ptr + 80#64) p.w5 ⋆
        Word128At (ptr + 96#64) p.w6 ⋆ Word128At (ptr + 112#64) p.w7 ⋆ Word128At (ptr + 128#64) p.w8 ⋆
        (JacTableAt (ptr + 144#64) rest ⋆ R) := by
      rw [JacTableAt, jacAt_eq_w128x9] at hmem
      ecancel using hmem
    have hget_rsi : s.regs.get64 .rsi = ptr := hrsi
    let mask : BitVec 128 := if decide (idx.toNat = k0) then BitVec.allOnes 128 else 0#128
    have hm_val : BitVec.packedBinOp 32
        (fun x y => if x == y then 0xffffffff#32 else 0#32)
        (broadcast4 (BitVec.ofNat 32 k0)) (broadcast4 idx) = mask := by
      rw [pcmpeqd_broadcast4, bv32_beq_ofNat (by omega)]
    have hk_next : BitVec.packedBinOp 32 (· + ·)
        (broadcast4 (BitVec.ofNat 32 k0)) (broadcast4 1#32) =
        broadcast4 (BitVec.ofNat 32 (k0 + 1)) := by
      rw [paddd_broadcast4, BitVec.ofNat_add]
    refine step_label (k := 15) rfl ?_
    refine step_movdqa_rr (k := 16) rfl ?_
    refine step_paddd_rr (k := 17) rfl ?_; dsimp only
    refine step_pcmpeqd_rr (k := 18) rfl ?_; dsimp only
    refine abstract_zmms fun z0 hz0_def => ?_
    have hz0_other (r : RegMm) (h11 : r ≠ .mm11) (h13 : r ≠ .mm13) :
        z0.get (.xmm r) = s.zmms.get (.xmm r) := by
      zmm_simp [hz0_def, h11.symm, h13.symm]
    have hz0_13 : z0.get (.xmm .mm13) = mask := by
      zmm_simp [hz0_def, hm11, hm1, hm_val]
    have hz0_11 : z0.get (.xmm .mm11) = broadcast4 (BitVec.ofNat 32 (k0 + 1)) := by
      zmm_simp [hz0_def, hm11, hm0, hk_next]
    clear hz0_def
    let F := JacTableAt (ptr + 144#64) rest ⋆ R
    refine step_w5_sse_lane (k := 19) rfl rfl rfl (by decide)
      (val := p.w0) (R := Word128At (ptr + 16#64) p.w1 ⋆ Word128At (ptr + 32#64) p.w2 ⋆
        Word128At (ptr + 48#64) p.w3 ⋆ Word128At (ptr + 64#64) p.w4 ⋆ Word128At (ptr + 80#64) p.w5 ⋆
        Word128At (ptr + 96#64) p.w6 ⋆ Word128At (ptr + 112#64) p.w7 ⋆ Word128At (ptr + 128#64) p.w8 ⋆ F)
      (by dsimp only; rw [hget_rsi, show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]; exact halign)
      (by dsimp only [F]; rw [hget_rsi, show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]; ecancel using hmem_p)
      hz0_13 (by zmm_simp [hz0_other, hm2]) fun z1 hz1_a hz1_o => ?_
    dsimp only
    refine step_w5_sse_lane (k := 22) rfl rfl rfl (by decide)
      (val := p.w1) (R := Word128At ptr p.w0 ⋆ Word128At (ptr + 32#64) p.w2 ⋆
        Word128At (ptr + 48#64) p.w3 ⋆ Word128At (ptr + 64#64) p.w4 ⋆ Word128At (ptr + 80#64) p.w5 ⋆
        Word128At (ptr + 96#64) p.w6 ⋆ Word128At (ptr + 112#64) p.w7 ⋆ Word128At (ptr + 128#64) p.w8 ⋆ F)
      (by dsimp only; rw [hget_rsi]; exact aligned16_add halign (by decide))
      (by dsimp only [F]; rw [hget_rsi, show (16 : Int64).toBitVec = 16#64 from rfl]; ecancel using hmem_p)
      (by zmm_simp [hz1_o, hz0_13])
      (by zmm_simp [hz1_o, hz0_other, hm3])
      fun z2 hz2_a hz2_o => ?_
    dsimp only
    refine step_w5_sse_lane (k := 25) rfl rfl rfl (by decide)
      (val := p.w2) (R := Word128At ptr p.w0 ⋆ Word128At (ptr + 16#64) p.w1 ⋆
        Word128At (ptr + 48#64) p.w3 ⋆ Word128At (ptr + 64#64) p.w4 ⋆ Word128At (ptr + 80#64) p.w5 ⋆
        Word128At (ptr + 96#64) p.w6 ⋆ Word128At (ptr + 112#64) p.w7 ⋆ Word128At (ptr + 128#64) p.w8 ⋆ F)
      (by dsimp only; rw [hget_rsi]; exact aligned16_add halign (by decide))
      (by dsimp only [F]; rw [hget_rsi, show (32 : Int64).toBitVec = 32#64 from rfl]; ecancel using hmem_p)
      (by zmm_simp [hz2_o, hz1_o, hz0_13])
      (by zmm_simp [hz2_o, hz1_o, hz0_other, hm4])
      fun z3 hz3_a hz3_o => ?_
    dsimp only
    refine step_w5_sse_lane (k := 28) rfl rfl rfl (by decide)
      (val := p.w3) (R := Word128At ptr p.w0 ⋆ Word128At (ptr + 16#64) p.w1 ⋆ Word128At (ptr + 32#64) p.w2 ⋆
        Word128At (ptr + 64#64) p.w4 ⋆ Word128At (ptr + 80#64) p.w5 ⋆
        Word128At (ptr + 96#64) p.w6 ⋆ Word128At (ptr + 112#64) p.w7 ⋆ Word128At (ptr + 128#64) p.w8 ⋆ F)
      (by dsimp only; rw [hget_rsi]; exact aligned16_add halign (by decide))
      (by dsimp only [F]; rw [hget_rsi, show (48 : Int64).toBitVec = 48#64 from rfl]; ecancel using hmem_p)
      (by zmm_simp [hz3_o, hz2_o, hz1_o, hz0_13])
      (by zmm_simp [hz3_o, hz2_o, hz1_o, hz0_other, hm5])
      fun z4 hz4_a hz4_o => ?_
    dsimp only
    refine step_w5_sse_lane (k := 31) rfl rfl rfl (by decide)
      (val := p.w4) (R := Word128At ptr p.w0 ⋆ Word128At (ptr + 16#64) p.w1 ⋆ Word128At (ptr + 32#64) p.w2 ⋆
        Word128At (ptr + 48#64) p.w3 ⋆ Word128At (ptr + 80#64) p.w5 ⋆
        Word128At (ptr + 96#64) p.w6 ⋆ Word128At (ptr + 112#64) p.w7 ⋆ Word128At (ptr + 128#64) p.w8 ⋆ F)
      (by dsimp only; rw [hget_rsi]; exact aligned16_add halign (by decide))
      (by dsimp only [F]; rw [hget_rsi, show (64 : Int64).toBitVec = 64#64 from rfl]; ecancel using hmem_p)
      (by zmm_simp [hz4_o, hz3_o, hz2_o, hz1_o, hz0_13])
      (by zmm_simp [hz4_o, hz3_o, hz2_o, hz1_o, hz0_other, hm6])
      fun z5 hz5_a hz5_o => ?_
    dsimp only
    refine step_w5_sse_lane (k := 34) rfl rfl rfl (by decide)
      (val := p.w5) (R := Word128At ptr p.w0 ⋆ Word128At (ptr + 16#64) p.w1 ⋆ Word128At (ptr + 32#64) p.w2 ⋆
        Word128At (ptr + 48#64) p.w3 ⋆ Word128At (ptr + 64#64) p.w4 ⋆
        Word128At (ptr + 96#64) p.w6 ⋆ Word128At (ptr + 112#64) p.w7 ⋆ Word128At (ptr + 128#64) p.w8 ⋆ F)
      (by dsimp only; rw [hget_rsi]; exact aligned16_add halign (by decide))
      (by dsimp only [F]; rw [hget_rsi, show (80 : Int64).toBitVec = 80#64 from rfl]; ecancel using hmem_p)
      (by zmm_simp [hz5_o, hz4_o, hz3_o, hz2_o, hz1_o, hz0_13])
      (by zmm_simp [hz5_o, hz4_o, hz3_o, hz2_o, hz1_o, hz0_other, hm7])
      fun z6 hz6_a hz6_o => ?_
    dsimp only
    refine step_w5_sse_lane (k := 37) rfl rfl rfl (by decide)
      (val := p.w6) (R := Word128At ptr p.w0 ⋆ Word128At (ptr + 16#64) p.w1 ⋆ Word128At (ptr + 32#64) p.w2 ⋆
        Word128At (ptr + 48#64) p.w3 ⋆ Word128At (ptr + 64#64) p.w4 ⋆ Word128At (ptr + 80#64) p.w5 ⋆
        Word128At (ptr + 112#64) p.w7 ⋆ Word128At (ptr + 128#64) p.w8 ⋆ F)
      (by dsimp only; rw [hget_rsi]; exact aligned16_add halign (by decide))
      (by dsimp only [F]; rw [hget_rsi, show (96 : Int64).toBitVec = 96#64 from rfl]; ecancel using hmem_p)
      (by zmm_simp [hz6_o, hz5_o, hz4_o, hz3_o, hz2_o, hz1_o, hz0_13])
      (by zmm_simp [hz6_o, hz5_o, hz4_o, hz3_o, hz2_o, hz1_o, hz0_other, hm8])
      fun z7 hz7_a hz7_o => ?_
    dsimp only
    refine step_w5_sse_lane (k := 40) rfl rfl rfl (by decide)
      (val := p.w7) (R := Word128At ptr p.w0 ⋆ Word128At (ptr + 16#64) p.w1 ⋆ Word128At (ptr + 32#64) p.w2 ⋆
        Word128At (ptr + 48#64) p.w3 ⋆ Word128At (ptr + 64#64) p.w4 ⋆ Word128At (ptr + 80#64) p.w5 ⋆
        Word128At (ptr + 96#64) p.w6 ⋆ Word128At (ptr + 128#64) p.w8 ⋆ F)
      (by dsimp only; rw [hget_rsi]; exact aligned16_add halign (by decide))
      (by dsimp only [F]; rw [hget_rsi, show (112 : Int64).toBitVec = 112#64 from rfl]; ecancel using hmem_p)
      (by zmm_simp [hz7_o, hz6_o, hz5_o, hz4_o, hz3_o, hz2_o, hz1_o, hz0_13])
      (by zmm_simp [hz7_o, hz6_o, hz5_o, hz4_o, hz3_o, hz2_o, hz1_o, hz0_other, hm9])
      fun z8 hz8_a hz8_o => ?_
    dsimp only
    refine step_w5_sse_lane (k := 43) rfl rfl rfl (by decide)
      (val := p.w8) (R := Word128At ptr p.w0 ⋆ Word128At (ptr + 16#64) p.w1 ⋆ Word128At (ptr + 32#64) p.w2 ⋆
        Word128At (ptr + 48#64) p.w3 ⋆ Word128At (ptr + 64#64) p.w4 ⋆ Word128At (ptr + 80#64) p.w5 ⋆
        Word128At (ptr + 96#64) p.w6 ⋆ Word128At (ptr + 112#64) p.w7 ⋆ F)
      (by dsimp only; rw [hget_rsi]; exact aligned16_add halign (by decide))
      (by dsimp only [F]; rw [hget_rsi, show (128 : Int64).toBitVec = 128#64 from rfl]; ecancel using hmem_p)
      (by zmm_simp [hz8_o, hz7_o, hz6_o, hz5_o, hz4_o, hz3_o, hz2_o, hz1_o, hz0_13])
      (by zmm_simp [hz8_o, hz7_o, hz6_o, hz5_o, hz4_o, hz3_o, hz2_o, hz1_o, hz0_other, hm10])
      fun z9 hz9_a hz9_o => ?_
    dsimp only
    refine step_lea_disp (k := 46) rfl ?_; dsimp only
    refine step_dec_r (k := 47) rfl ?_
    intro st' hzf; dsimp only
    have hrax' : s.regs.get64 .rax - 1#64 = BitVec.ofNat 64 rest.length := by
      dsimp only [Reg64s.get64]
      rw [hrax, List.length_cons, bv64_succ_sub_one]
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
        a0 = 0#128 ∧ a1 = 0#128 ∧ a2 = 0#128 ∧ a3 = 0#128 ∧ a4 = 0#128 ∧
        a5 = 0#128 ∧ a6 = 0#128 ∧ a7 = 0#128 ∧ a8 = 0#128 := fun he =>
      hzero ⟨by omega, by simp; omega⟩
    have hf0 : z9.get (.xmm .mm2)  = if idx.toNat = k0 then p.w0 else a0 := by
      zmm_simp [hz9_o, hz8_o, hz7_o, hz6_o, hz5_o, hz4_o, hz3_o, hz2_o, hz1_a]
      exact hb_acc _ _ (fun h => (hz_here h).1)
    have hf1 : z9.get (.xmm .mm3)  = if idx.toNat = k0 then p.w1 else a1 := by
      zmm_simp [hz9_o, hz8_o, hz7_o, hz6_o, hz5_o, hz4_o, hz3_o, hz2_a]
      exact hb_acc _ _ (fun h => (hz_here h).2.1)
    have hf2 : z9.get (.xmm .mm4)  = if idx.toNat = k0 then p.w2 else a2 := by
      zmm_simp [hz9_o, hz8_o, hz7_o, hz6_o, hz5_o, hz4_o, hz3_a]
      exact hb_acc _ _ (fun h => (hz_here h).2.2.1)
    have hf3 : z9.get (.xmm .mm5)  = if idx.toNat = k0 then p.w3 else a3 := by
      zmm_simp [hz9_o, hz8_o, hz7_o, hz6_o, hz5_o, hz4_a]
      exact hb_acc _ _ (fun h => (hz_here h).2.2.2.1)
    have hf4 : z9.get (.xmm .mm6)  = if idx.toNat = k0 then p.w4 else a4 := by
      zmm_simp [hz9_o, hz8_o, hz7_o, hz6_o, hz5_a]
      exact hb_acc _ _ (fun h => (hz_here h).2.2.2.2.1)
    have hf5 : z9.get (.xmm .mm7)  = if idx.toNat = k0 then p.w5 else a5 := by
      zmm_simp [hz9_o, hz8_o, hz7_o, hz6_a]
      exact hb_acc _ _ (fun h => (hz_here h).2.2.2.2.2.1)
    have hf6 : z9.get (.xmm .mm8)  = if idx.toNat = k0 then p.w6 else a6 := by
      zmm_simp [hz9_o, hz8_o, hz7_a]
      exact hb_acc _ _ (fun h => (hz_here h).2.2.2.2.2.2.1)
    have hf7 : z9.get (.xmm .mm9)  = if idx.toNat = k0 then p.w7 else a7 := by
      zmm_simp [hz9_o, hz8_a]
      exact hb_acc _ _ (fun h => (hz_here h).2.2.2.2.2.2.2.1)
    have hf8 : z9.get (.xmm .mm10) = if idx.toNat = k0 then p.w8 else a8 := by
      rw [hz9_a]; exact hb_acc _ _ (fun h => (hz_here h).2.2.2.2.2.2.2.2)
    cases rest with
    | nil =>
      refine step_jnz_fallthrough (k := 48) rfl (by simpa using hzf') ?_
      have hlast {α : Type} (f : RawJacobianPoint → α) (a : α) :
          (if idx.toNat = k0 then f p else a) =
          (if h : k0 ≤ idx.toNat ∧ idx.toNat < k0 + [p].length then f ([p][idx.toNat - k0]) else a) := by
        by_cases he : idx.toNat = k0 <;> simp [he]; omega
      exact hcont _ z9 st' rfl rfl rfl rfl rfl rfl rfl rfl
        (hf0.trans (hlast RawJacobianPoint.w0 a0))
        (hf1.trans (hlast RawJacobianPoint.w1 a1))
        (hf2.trans (hlast RawJacobianPoint.w2 a2))
        (hf3.trans (hlast RawJacobianPoint.w3 a3))
        (hf4.trans (hlast RawJacobianPoint.w4 a4))
        (hf5.trans (hlast RawJacobianPoint.w5 a5))
        (hf6.trans (hlast RawJacobianPoint.w6 a6))
        (hf7.trans (hlast RawJacobianPoint.w7 a7))
        (hf8.trans (hlast RawJacobianPoint.w8 a8))
    | cons q qs =>
      have hloop : L.label? ".Lselect_loop_sse_w5" = some (AsmD.select_w5_nohw.toExecutable.addrOf 15) :=
        hL _ _ (Kraken.label?_eq_some_addrOf (p := AsmD.select_w5_nohw) (k := 15) (lbl := ".Lselect_loop_sse_w5") rfl)
      refine step_jnz_taken (k := 48) rfl hloop (by simp [hzf']) ?_
      refine ih (k0 + 1) (ptr + 144#64)
        (if idx.toNat = k0 then p.w0 else a0) (if idx.toNat = k0 then p.w1 else a1)
        (if idx.toNat = k0 then p.w2 else a2) (if idx.toNat = k0 then p.w3 else a3)
        (if idx.toNat = k0 then p.w4 else a4) (if idx.toNat = k0 then p.w5 else a5)
        (if idx.toNat = k0 then p.w6 else a6) (if idx.toNat = k0 then p.w7 else a7)
        (if idx.toNat = k0 then p.w8 else a8) _ (JacAt ptr p ⋆ R)
        (by simp) (by simp at hbound ⊢; omega) (aligned16_add halign (by decide))
        (by dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]; exact hrax')
        (by dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]; rw [hrsi]; rfl)
        hrdi
        (by zmm_simp [hz9_o, hz8_o, hz7_o, hz6_o, hz5_o, hz4_o, hz3_o, hz2_o, hz1_o, hz0_other, hm0])
        (by zmm_simp [hz9_o, hz8_o, hz7_o, hz6_o, hz5_o, hz4_o, hz3_o, hz2_o, hz1_o, hz0_other, hm1])
        (by zmm_simp [hz9_o, hz8_o, hz7_o, hz6_o, hz5_o, hz4_o, hz3_o, hz2_o, hz1_o, hz0_11])
        hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8
        (fun hr => by
          have hne : idx.toNat ≠ k0 := by omega
          have hz := hzero ⟨by omega, by simp at hr ⊢; omega⟩
          simp [hne, hz])
        (by dsimp only; rw [JacTableAt] at hmem; ecancel)
        (fun g z st'' hrsp' hrdi' hrbx' hrbp' hr12' hr13' hr14' hr15'
            hz2 hz3 hz4 hz5 hz6 hz7 hz8 hz9 hz10 => by
          have hmerge (f : RawJacobianPoint → BitVec 128) (a : BitVec 128) :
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
          · rw [hz2]; exact hmerge RawJacobianPoint.w0 a0
          · rw [hz3]; exact hmerge RawJacobianPoint.w1 a1
          · rw [hz4]; exact hmerge RawJacobianPoint.w2 a2
          · rw [hz5]; exact hmerge RawJacobianPoint.w3 a3
          · rw [hz6]; exact hmerge RawJacobianPoint.w4 a4
          · rw [hz7]; exact hmerge RawJacobianPoint.w5 a5
          · rw [hz8]; exact hmerge RawJacobianPoint.w6 a6
          · rw [hz9]; exact hmerge RawJacobianPoint.w7 a7
          · rw [hz10]; exact hmerge RawJacobianPoint.w8 a8)

private theorem select_w5_nohw_core {L : Labels} [WellFormedLayout AsmD.select_w5_nohw]
    (hL : AsmD.select_w5_nohw.toExecutable.labels ⊆ L)
    {lone ra : Int64} (hlone : L.label? ".LOne" = some lone)
    (hlone_align : lone.toBitVec.toNat % 16 = 0)
    {t : MachineData} {tbl : List RawJacobianPoint} {old : RawJacobianPoint}
    {P R_one R_tbl R_write : DataMem → Prop}
    (hlen : tbl.length = 16)
    (htbl_align : t.regs.rsi.toBitVec.toNat % 16 = 0)
    (hdf : t.df = false)
    (hmem : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve 0 t.regs.rsp.toBitVec ⋆ P))
    (hp_one : ∀ m0, P m0 → m0 =⋆ LOne128At lone.toBitVec ⋆ R_one)
    (hp_tbl : ∀ m0, P m0 → m0 =⋆ JacTableAt t.regs.rsi.toBitVec tbl ⋆ R_tbl)
    (hp_write : ∀ m0, P m0 → m0 =⋆ JacAt t.regs.rdi.toBitVec old ⋆ R_write) :
    let idx := (t.regs.rdx.toBitVec.take 32).toNat
    let res := select1 .zero tbl idx
    Eventually (step1 AsmD.select_w5_nohw.toExecutable L)
      (fun st => st.pc = ra ∧
        st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧
        st.data.df = false ∧
        SysV.SavedRegs t st.data ∧
        st.data.dmem =⋆ Owned 8 t.regs.rsp.toBitVec ⋆
          (Reserve 0 t.regs.rsp.toBitVec ⋆ (JacAt t.regs.rdi.toBitVec res ⋆ R_write)))
      ⟨t, AsmD.select_w5_nohw.toExecutable.addrOf 0⟩ := by
  let idx32 : BitVec 32 := t.regs.rdx.toBitVec.take 32
  let dst := t.regs.rdi.toBitVec
  let res := select1 .zero tbl idx32.toNat
  have hm_one := lift_frame hmem hp_one
  have hm_tbl := lift_frame hmem hp_tbl
  have hm_w : t.dmem =⋆
      Word128At dst old.w0 ⋆ Word128At (dst + 16#64) old.w1 ⋆ Word128At (dst + 32#64) old.w2 ⋆
      Word128At (dst + 48#64) old.w3 ⋆ Word128At (dst + 64#64) old.w4 ⋆ Word128At (dst + 80#64) old.w5 ⋆
      Word128At (dst + 96#64) old.w6 ⋆ Word128At (dst + 112#64) old.w7 ⋆ Word128At (dst + 128#64) old.w8 ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ Reserve 0 t.regs.rsp.toBitVec ⋆ R_write) := by
    have h1 := lift_frame hmem hp_write
    rw [jacAt_eq_w128x9] at h1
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
  refine abstract_zmms fun zb hzb => ?_
  have hzb0 : zb.get (.xmm .mm0) = broadcast4 1#32 := by zmm_simp [hzb, hza0]
  have hzb1 : zb.get (.xmm .mm1) = idx32.zeroExtend 128 := by zmm_simp [hzb, hza1]
  have hzb2 : zb.get (.xmm .mm2) = 0#128 := by zmm_simp [hzb]
  have hzb3 : zb.get (.xmm .mm3) = 0#128 := by zmm_simp [hzb]
  have hzb4 : zb.get (.xmm .mm4) = 0#128 := by zmm_simp [hzb]
  have hzb5 : zb.get (.xmm .mm5) = 0#128 := by zmm_simp [hzb]
  have hzb6 : zb.get (.xmm .mm6) = 0#128 := by zmm_simp [hzb]
  clear hzb
  refine step_pxor_self (k := 8) rfl ?_; dsimp only
  refine step_pxor_self (k := 9) rfl ?_; dsimp only
  refine step_pxor_self (k := 10) rfl ?_; dsimp only
  refine step_pxor_self (k := 11) rfl ?_; dsimp only
  refine abstract_zmms fun zc hzc => ?_
  have hzc_o (r : RegMm) (h7 : r ≠ .mm7) (h8 : r ≠ .mm8) (h9 : r ≠ .mm9) (h10 : r ≠ .mm10) :
      zc.get (.xmm r) = zb.get (.xmm r) := by
    zmm_simp [hzc, h7.symm, h8.symm, h9.symm, h10.symm]
  have hzc7  : zc.get (.xmm .mm7)  = 0#128 := by zmm_simp [hzc]
  have hzc8  : zc.get (.xmm .mm8)  = 0#128 := by zmm_simp [hzc]
  have hzc9  : zc.get (.xmm .mm9)  = 0#128 := by zmm_simp [hzc]
  have hzc10 : zc.get (.xmm .mm10) = 0#128 := by zmm_simp [hzc]
  clear hzc
  refine step_movdqa_rr (k := 12) rfl ?_; dsimp only
  refine step_pshufd_ri (k := 13) rfl ?_; dsimp only
  refine abstract_zmms fun zd hzd => ?_
  have hzd_o (r : RegMm) (h1 : r ≠ .mm1) (h11 : r ≠ .mm11) : zd.get (.xmm r) = zc.get (.xmm r) := by
    zmm_simp [hzd, h1.symm, h11.symm]
  have hzd1 : zd.get (.xmm .mm1) = broadcast4 idx32 := by
    zmm_simp [hzd, hzc_o, hzb1]; exact pshufd_0_zeroExtend idx32
  have hzd11 : zd.get (.xmm .mm11) = broadcast4 (BitVec.ofNat 32 1) := by
    zmm_simp [hzd, hzc_o, hzb0]
  clear hzd
  refine step_mov_ri (k := 14) rfl ?_; dsimp only
  refine w5_nohw_loop_step hL tbl 1 t.regs.rsi.toBitVec
    0#128 0#128 0#128 0#128 0#128 0#128 0#128 0#128 0#128 _ _
    (by omega) (by omega) htbl_align (by rw [hlen]; rfl) rfl rfl
    (by zmm_simp [hzd_o, hzc_o, hzb0]) hzd1 hzd11
    (by zmm_simp [hzd_o, hzc_o, hzb2])
    (by zmm_simp [hzd_o, hzc_o, hzb3])
    (by zmm_simp [hzd_o, hzc_o, hzb4])
    (by zmm_simp [hzd_o, hzc_o, hzb5])
    (by zmm_simp [hzd_o, hzc_o, hzb6])
    (by zmm_simp [hzd_o, hzc7])
    (by zmm_simp [hzd_o, hzc8])
    (by zmm_simp [hzd_o, hzc9])
    (by zmm_simp [hzd_o, hzc10])
    (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    hm_tbl ?_
  intro g z st' hrsp hrdi hrbx hrbp hr12 hr13 hr14 hr15
    hz2 hz3 hz4 hz5 hz6 hz7 hz8 hz9 hz10
  dsimp only [Reg64s.set64] at hrsp hrdi hrbx hrbp hr12 hr13 hr14 hr15
  have ⟨hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8⟩ := jac_zero_ws
  rw [dite_select1 _ hw0] at hz2; rw [dite_select1 _ hw1] at hz3; rw [dite_select1 _ hw2] at hz4
  rw [dite_select1 _ hw3] at hz5; rw [dite_select1 _ hw4] at hz6; rw [dite_select1 _ hw5] at hz7
  rw [dite_select1 _ hw6] at hz8; rw [dite_select1 _ hw7] at hz9; rw [dite_select1 _ hw8] at hz10
  have hdi_bv : g.get64 .rdi = dst := congrArg UInt64.toBitVec hrdi
  let F := RetCell ra t.regs.rsp.toBitVec ⋆ Reserve 0 t.regs.rsp.toBitVec ⋆ R_write
  refine step_movdqu_mr (k := 49) rfl (old := old.w0)
    (R := Word128At (dst + 16#64) old.w1 ⋆ Word128At (dst + 32#64) old.w2 ⋆
      Word128At (dst + 48#64) old.w3 ⋆ Word128At (dst + 64#64) old.w4 ⋆ Word128At (dst + 80#64) old.w5 ⋆
      Word128At (dst + 96#64) old.w6 ⋆ Word128At (dst + 112#64) old.w7 ⋆ Word128At (dst + 128#64) old.w8 ⋆ F)
    (by dsimp only [F]; rw [hdi_bv, show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]; ecancel using hm_w) fun m0 hm0 => ?_
  rw [hdi_bv, show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero, hz2] at hm0
  refine step_movdqu_mr (k := 50) rfl (old := old.w1)
    (R := Word128At dst res.w0 ⋆ Word128At (dst + 32#64) old.w2 ⋆
      Word128At (dst + 48#64) old.w3 ⋆ Word128At (dst + 64#64) old.w4 ⋆ Word128At (dst + 80#64) old.w5 ⋆
      Word128At (dst + 96#64) old.w6 ⋆ Word128At (dst + 112#64) old.w7 ⋆ Word128At (dst + 128#64) old.w8 ⋆ F)
    (by rw [hdi_bv, show (16 : Int64).toBitVec = 16#64 from rfl]; ecancel using hm0) fun m1 hm1 => ?_
  dsimp only
  rw [hdi_bv, show (16 : Int64).toBitVec = 16#64 from rfl, hz3] at hm1
  refine step_movdqu_mr (k := 51) rfl (old := old.w2)
    (R := Word128At dst res.w0 ⋆ Word128At (dst + 16#64) res.w1 ⋆
      Word128At (dst + 48#64) old.w3 ⋆ Word128At (dst + 64#64) old.w4 ⋆ Word128At (dst + 80#64) old.w5 ⋆
      Word128At (dst + 96#64) old.w6 ⋆ Word128At (dst + 112#64) old.w7 ⋆ Word128At (dst + 128#64) old.w8 ⋆ F)
    (by rw [hdi_bv, show (32 : Int64).toBitVec = 32#64 from rfl]; ecancel using hm1) fun m2 hm2 => ?_
  dsimp only
  rw [hdi_bv, show (32 : Int64).toBitVec = 32#64 from rfl, hz4] at hm2
  refine step_movdqu_mr (k := 52) rfl (old := old.w3)
    (R := Word128At dst res.w0 ⋆ Word128At (dst + 16#64) res.w1 ⋆ Word128At (dst + 32#64) res.w2 ⋆
      Word128At (dst + 64#64) old.w4 ⋆ Word128At (dst + 80#64) old.w5 ⋆
      Word128At (dst + 96#64) old.w6 ⋆ Word128At (dst + 112#64) old.w7 ⋆ Word128At (dst + 128#64) old.w8 ⋆ F)
    (by rw [hdi_bv, show (48 : Int64).toBitVec = 48#64 from rfl]; ecancel using hm2) fun m3 hm3 => ?_
  dsimp only
  rw [hdi_bv, show (48 : Int64).toBitVec = 48#64 from rfl, hz5] at hm3
  refine step_movdqu_mr (k := 53) rfl (old := old.w4)
    (R := Word128At dst res.w0 ⋆ Word128At (dst + 16#64) res.w1 ⋆ Word128At (dst + 32#64) res.w2 ⋆
      Word128At (dst + 48#64) res.w3 ⋆ Word128At (dst + 80#64) old.w5 ⋆
      Word128At (dst + 96#64) old.w6 ⋆ Word128At (dst + 112#64) old.w7 ⋆ Word128At (dst + 128#64) old.w8 ⋆ F)
    (by rw [hdi_bv, show (64 : Int64).toBitVec = 64#64 from rfl]; ecancel using hm3) fun m4 hm4 => ?_
  dsimp only
  rw [hdi_bv, show (64 : Int64).toBitVec = 64#64 from rfl, hz6] at hm4
  refine step_movdqu_mr (k := 54) rfl (old := old.w5)
    (R := Word128At dst res.w0 ⋆ Word128At (dst + 16#64) res.w1 ⋆ Word128At (dst + 32#64) res.w2 ⋆
      Word128At (dst + 48#64) res.w3 ⋆ Word128At (dst + 64#64) res.w4 ⋆
      Word128At (dst + 96#64) old.w6 ⋆ Word128At (dst + 112#64) old.w7 ⋆ Word128At (dst + 128#64) old.w8 ⋆ F)
    (by rw [hdi_bv, show (80 : Int64).toBitVec = 80#64 from rfl]; ecancel using hm4) fun m5 hm5 => ?_
  dsimp only
  rw [hdi_bv, show (80 : Int64).toBitVec = 80#64 from rfl, hz7] at hm5
  refine step_movdqu_mr (k := 55) rfl (old := old.w6)
    (R := Word128At dst res.w0 ⋆ Word128At (dst + 16#64) res.w1 ⋆ Word128At (dst + 32#64) res.w2 ⋆
      Word128At (dst + 48#64) res.w3 ⋆ Word128At (dst + 64#64) res.w4 ⋆ Word128At (dst + 80#64) res.w5 ⋆
      Word128At (dst + 112#64) old.w7 ⋆ Word128At (dst + 128#64) old.w8 ⋆ F)
    (by rw [hdi_bv, show (96 : Int64).toBitVec = 96#64 from rfl]; ecancel using hm5) fun m6 hm6 => ?_
  dsimp only
  rw [hdi_bv, show (96 : Int64).toBitVec = 96#64 from rfl, hz8] at hm6
  refine step_movdqu_mr (k := 56) rfl (old := old.w7)
    (R := Word128At dst res.w0 ⋆ Word128At (dst + 16#64) res.w1 ⋆ Word128At (dst + 32#64) res.w2 ⋆
      Word128At (dst + 48#64) res.w3 ⋆ Word128At (dst + 64#64) res.w4 ⋆ Word128At (dst + 80#64) res.w5 ⋆
      Word128At (dst + 96#64) res.w6 ⋆ Word128At (dst + 128#64) old.w8 ⋆ F)
    (by rw [hdi_bv, show (112 : Int64).toBitVec = 112#64 from rfl]; ecancel using hm6) fun m7 hm7 => ?_
  dsimp only
  rw [hdi_bv, show (112 : Int64).toBitVec = 112#64 from rfl, hz9] at hm7
  refine step_movdqu_mr (k := 57) rfl (old := old.w8)
    (R := Word128At dst res.w0 ⋆ Word128At (dst + 16#64) res.w1 ⋆ Word128At (dst + 32#64) res.w2 ⋆
      Word128At (dst + 48#64) res.w3 ⋆ Word128At (dst + 64#64) res.w4 ⋆ Word128At (dst + 80#64) res.w5 ⋆
      Word128At (dst + 96#64) res.w6 ⋆ Word128At (dst + 112#64) res.w7 ⋆ F)
    (by rw [hdi_bv, show (128 : Int64).toBitVec = 128#64 from rfl]; ecancel using hm7) fun m8 hm8 => ?_
  dsimp only
  rw [hdi_bv, show (128 : Int64).toBitVec = 128#64 from rfl, hz10] at hm8
  have hfold : m8 =⋆ RetCell ra g.rsp.toBitVec ⋆
      (Reserve 0 t.regs.rsp.toBitVec ⋆ (JacAt dst res ⋆ R_write)) := by
    rw [hrsp, jacAt_eq_w128x9]
    dsimp only [F] at hm8
    ecancel using hm8
  refine step_ret (k := 58) rfl (ra := ra) hfold ?_
  exact ⟨rfl,
    by dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]; rw [hrsp],
    hdf, ⟨hrbx, hrbp, hr12, hr13, hr14, hr15⟩, retcell_to_owned (hrsp ▸ hfold)⟩

theorem ecp_nistz384_select_w5_nohw_spec (L : Labels) [WellFormedLayout AsmD.select_w5_nohw]
    (hL : AsmD.select_w5_nohw.toExecutable.labels ⊆ L)
    (tbl : List RawJacobianPoint) (old : RawJacobianPoint) (lone ra : Int64)
    (R : DataMem → Prop)
    (hlone : L.label? ".LOne" = some lone)
    (hlone_align : lone.toBitVec.toNat % 16 = 0) :
    CallSpec AsmD.select_w5_nohw ra
      (fun t => tbl.length = 16 ∧ t.regs.rsi.toBitVec.toNat % 16 = 0 ∧
        SysV.Call 0 (LOne128At lone.toBitVec ⋆
          JacTableAt t.regs.rsi.toBitVec tbl ⋆ JacAt t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st =>
        let idx := (t.regs.rdx.toBitVec.take 32).toNat
        SysV.Ret 0 (LOne128At lone.toBitVec ⋆
          JacTableAt t.regs.rsi.toBitVec tbl ⋆
          JacAt t.regs.rdi.toBitVec (select1 .zero tbl idx) ⋆ R) ra t st)
      "ecp_nistz384_select_w5_nohw" (L := L) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? (k := 0) rfl]
  rintro t ⟨hlen, htbl_align, -, hdf, hmem⟩
  refine eventually_weaken _ _ _ _ ?_
    (select_w5_nohw_core hL hlone hlone_align hlen htbl_align hdf hmem
      (R_one := JacTableAt t.regs.rsi.toBitVec tbl ⋆ JacAt t.regs.rdi.toBitVec old ⋆ R)
      (R_tbl := LOne128At lone.toBitVec ⋆ JacAt t.regs.rdi.toBitVec old ⋆ R)
      (R_write := LOne128At lone.toBitVec ⋆ JacTableAt t.regs.rsi.toBitVec tbl ⋆ R)
      (fun _ _ => by ecancel)
      (fun _ _ => by ecancel)
      (fun _ _ => by ecancel))
  rintro st ⟨hpc, hrsp, hdf', hsaved, hm⟩
  exact ⟨hpc, hrsp, hdf', hsaved, by ecancel⟩

private theorem w5_avx2_loop_step {L : Labels} [WellFormedLayout AsmD.select_w5_avx2]
    (hL : AsmD.select_w5_avx2.toExecutable.labels ⊆ L)
    {idx : BitVec 32} {dst : BitVec 64} {post : @Post MachineState} :
    ∀ (m : Nat) (rem : List RawJacobianPoint) (k0 : Nat) (ptr : BitVec 64)
      (a0 a1 a2 a3 : BitVec 256) (a4 : BitVec 128) (s : MachineData) (R : DataMem → Prop),
      1 ≤ m →
      rem.length = 2 * m →
      k0 + 2 * m ≤ 17 →
      s.regs.rax.toBitVec = BitVec.ofNat 64 m →
      s.regs.rsi.toBitVec = ptr →
      s.regs.rdi.toBitVec = dst →
      s.zmms.get (.ymm .mm0) = broadcast8 2#32 →
      s.zmms.get (.ymm .mm1) = broadcast8 idx →
      s.zmms.get (.ymm .mm7) = broadcast8 (BitVec.ofNat 32 k0) →
      s.zmms.get (.ymm .mm9) = broadcast8 (BitVec.ofNat 32 (k0 + 1)) →
      s.zmms.get (.ymm .mm2) = a0 → s.zmms.get (.ymm .mm3) = a1 →
      s.zmms.get (.ymm .mm4) = a2 → s.zmms.get (.ymm .mm5) = a3 →
      s.zmms.get (.xmm .mm6) = a4 →
      ((k0 ≤ idx.toNat ∧ idx.toNat < k0 + rem.length) →
        a0 = 0#256 ∧ a1 = 0#256 ∧ a2 = 0#256 ∧ a3 = 0#256 ∧ a4 = 0#128) →
      (s.dmem =⋆ JacTableAt ptr rem ⋆ R) →
      (∀ (g : Reg64s) (z : RegZmms) (st' : StatusFlags),
        g.rsp = s.regs.rsp → g.rdi = s.regs.rdi →
        g.rbx = s.regs.rbx → g.rbp = s.regs.rbp →
        g.r12 = s.regs.r12 → g.r13 = s.regs.r13 →
        g.r14 = s.regs.r14 → g.r15 = s.regs.r15 →
        z.get (.ymm .mm2) = (if h : k0 ≤ idx.toNat ∧ idx.toNat < k0 + rem.length then rem[idx.toNat - k0].y0 else a0) →
        z.get (.ymm .mm3) = (if h : k0 ≤ idx.toNat ∧ idx.toNat < k0 + rem.length then rem[idx.toNat - k0].y1 else a1) →
        z.get (.ymm .mm4) = (if h : k0 ≤ idx.toNat ∧ idx.toNat < k0 + rem.length then rem[idx.toNat - k0].y2 else a2) →
        z.get (.ymm .mm5) = (if h : k0 ≤ idx.toNat ∧ idx.toNat < k0 + rem.length then rem[idx.toNat - k0].y3 else a3) →
        z.get (.xmm .mm6) = (if h : k0 ≤ idx.toNat ∧ idx.toNat < k0 + rem.length then rem[idx.toNat - k0].w8 else a4) →
        Eventually (step1 AsmD.select_w5_avx2.toExecutable L) post
          ⟨{ s with regs := g, zmms := z, status := st' }, AsmD.select_w5_avx2.toExecutable.addrOf 41⟩) →
      Eventually (step1 AsmD.select_w5_avx2.toExecutable L) post ⟨s, AsmD.select_w5_avx2.toExecutable.addrOf 13⟩ := by
  intro m
  induction m with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ _ hm
    omega
  | succ m' ih =>
    intro rem k0 ptr a0 a1 a2 a3 a4 s R
      _ hlen hbound hrax hrsi hrdi hm0 hm1 hm7 hm9
      hm2 hm3 hm4 hm5 hm6 hzero hmem hcont
    obtain ⟨p, q, rest, rfl⟩ : ∃ p q rest, rem = p :: q :: rest := by
      rcases rem with _ | ⟨p, _ | ⟨q, rest⟩⟩
      · simp at hlen
      · simp at hlen; omega
      · exact ⟨p, q, rest, rfl⟩
    ·
      have hrest_len : rest.length = 2 * m' := by simp at hlen; omega
      have hmem_pq : s.dmem =⋆
          Word256At ptr p.y0 ⋆ Word256At (ptr + 32#64) p.y1 ⋆
          Word256At (ptr + 64#64) p.y2 ⋆ Word256At (ptr + 96#64) p.y3 ⋆
          Word128At (ptr + 128#64) p.w8 ⋆
          Word256At (ptr + 144#64) q.y0 ⋆ Word256At (ptr + 176#64) q.y1 ⋆
          Word256At (ptr + 208#64) q.y2 ⋆ Word256At (ptr + 240#64) q.y3 ⋆
          Word128At (ptr + 272#64) q.w8 ⋆
          (JacTableAt (ptr + 288#64) rest ⋆ R) := by
        rw [JacTableAt, JacTableAt, jacAt_eq_w256x4_w128, jacAt_eq_w256x4_w128] at hmem
        rw [show ptr + 144#64 + 32#64 = ptr + 176#64 by rw [BitVec.add_assoc]; rfl,
            show ptr + 144#64 + 64#64 = ptr + 208#64 by rw [BitVec.add_assoc]; rfl,
            show ptr + 144#64 + 96#64 = ptr + 240#64 by rw [BitVec.add_assoc]; rfl,
            show ptr + 144#64 + 128#64 = ptr + 272#64 by rw [BitVec.add_assoc]; rfl,
            show ptr + 144#64 + 144#64 = ptr + 288#64 by rw [BitVec.add_assoc]; rfl] at hmem
        ecancel using hmem
      have hget_rsi : s.regs.get64 .rsi = ptr := hrsi
      let m8v  : BitVec 256 := if decide (idx.toNat = k0) then BitVec.allOnes 256 else 0#256
      let m10v : BitVec 256 := if decide (idx.toNat = k0 + 1) then BitVec.allOnes 256 else 0#256
      let m8_128  : BitVec 128 := if decide (idx.toNat = k0) then BitVec.allOnes 128 else 0#128
      let m10_128 : BitVec 128 := if decide (idx.toNat = k0 + 1) then BitVec.allOnes 128 else 0#128
      have hm8_take : m8v.take 128 = m8_128 := by
        dsimp only [m8v, m8_128]
        by_cases h : idx.toNat = k0
        · simp only [h, decide_true, ↓reduceIte, allOnes256_take_128]
        · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, zero256_take_128]
      have hm10_take : m10v.take 128 = m10_128 := by
        dsimp only [m10v, m10_128]
        by_cases h : idx.toNat = k0 + 1
        · simp only [h, decide_true, ↓reduceIte, allOnes256_take_128]
        · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, zero256_take_128]
      refine step_label (k := 13) rfl ?_
      refine step_vpcmpeqd_rrr (k := 14) rfl ?_
      refine step_vpcmpeqd_rrr (k := 15) rfl ?_; dsimp only
      refine step_vpaddd_rrr (k := 16) rfl ?_; dsimp only
      refine step_vpaddd_rrr (k := 17) rfl ?_; dsimp only
      refine abstract_zmms fun z0 hz0 => ?_
      have hz0_8 : z0.get (.ymm .mm8) = m8v := by
        zmm_simp [hz0, hm7, hm1, vpcmpeqd_broadcast8, bv32_beq_ofNat (n := k0) (by omega)]
      have hz0_8x : z0.get (.xmm .mm8) = m8_128 := by
        zmm_simp [hz0, hm7, hm1, vpcmpeqd_broadcast8, bv32_beq_ofNat (n := k0) (by omega)]
        exact hm8_take
      have hz0_10 : z0.get (.ymm .mm10) = m10v := by
        zmm_simp [hz0, hm9, hm1, vpcmpeqd_broadcast8, bv32_beq_ofNat (n := k0 + 1) (by omega)]
      have hz0_10x : z0.get (.xmm .mm10) = m10_128 := by
        zmm_simp [hz0, hm9, hm1, vpcmpeqd_broadcast8, bv32_beq_ofNat (n := k0 + 1) (by omega)]
        exact hm10_take
      have hz0_7 : z0.get (.ymm .mm7) = broadcast8 (BitVec.ofNat 32 (k0 + 2)) := by
        zmm_simp [hz0, hm7, hm0, vpaddd_broadcast8, BitVec.ofNat_add]
      have hz0_9 : z0.get (.ymm .mm9) = broadcast8 (BitVec.ofNat 32 (k0 + 2 + 1)) := by
        zmm_simp [hz0, hm9, hm0, vpaddd_broadcast8, BitVec.ofNat_add]
        congr 1
        bv_omega
      have hz0_oy (r : RegMm) (h7 : r ≠ .mm7) (h8 : r ≠ .mm8) (h9 : r ≠ .mm9) (h10 : r ≠ .mm10) :
          z0.get (.ymm r) = s.zmms.get (.ymm r) := by
        zmm_simp [hz0, h7.symm, h8.symm, h9.symm, h10.symm]
      have hz0_6x : z0.get (.xmm .mm6) = a4 := by
        zmm_simp [hz0, hm6]
      clear hz0
      let F := JacTableAt (ptr + 288#64) rest ⋆ R
      refine step_w5_avx2_lane256 (k := 18) rfl rfl (by decide)
        (val := p.y0) (R := Word256At (ptr + 32#64) p.y1 ⋆ Word256At (ptr + 64#64) p.y2 ⋆
          Word256At (ptr + 96#64) p.y3 ⋆ Word128At (ptr + 128#64) p.w8 ⋆
          Word256At (ptr + 144#64) q.y0 ⋆ Word256At (ptr + 176#64) q.y1 ⋆
          Word256At (ptr + 208#64) q.y2 ⋆ Word256At (ptr + 240#64) q.y3 ⋆
          Word128At (ptr + 272#64) q.w8 ⋆ F)
        (by dsimp only [F]; rw [hget_rsi, show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]; ecancel using hmem_pq)
        hz0_8 (by zmm_simp [hz0_oy, hm2])
        fun z1 hz1_a hz1_y hz1_x => ?_
      dsimp only
      refine step_w5_avx2_lane256 (k := 20) rfl rfl (by decide)
        (val := p.y1) (R := Word256At ptr p.y0 ⋆ Word256At (ptr + 64#64) p.y2 ⋆
          Word256At (ptr + 96#64) p.y3 ⋆ Word128At (ptr + 128#64) p.w8 ⋆
          Word256At (ptr + 144#64) q.y0 ⋆ Word256At (ptr + 176#64) q.y1 ⋆
          Word256At (ptr + 208#64) q.y2 ⋆ Word256At (ptr + 240#64) q.y3 ⋆
          Word128At (ptr + 272#64) q.w8 ⋆ F)
        (by dsimp only [F]; rw [hget_rsi, show (32 : Int64).toBitVec = 32#64 from rfl]; ecancel using hmem_pq)
        (by zmm_simp [hz1_y, hz0_8])
        (by zmm_simp [hz1_y, hz0_oy, hm3])
        fun z2 hz2_a hz2_y hz2_x => ?_
      dsimp only
      refine step_w5_avx2_lane256 (k := 22) rfl rfl (by decide)
        (val := p.y2) (R := Word256At ptr p.y0 ⋆ Word256At (ptr + 32#64) p.y1 ⋆
          Word256At (ptr + 96#64) p.y3 ⋆ Word128At (ptr + 128#64) p.w8 ⋆
          Word256At (ptr + 144#64) q.y0 ⋆ Word256At (ptr + 176#64) q.y1 ⋆
          Word256At (ptr + 208#64) q.y2 ⋆ Word256At (ptr + 240#64) q.y3 ⋆
          Word128At (ptr + 272#64) q.w8 ⋆ F)
        (by dsimp only [F]; rw [hget_rsi, show (64 : Int64).toBitVec = 64#64 from rfl]; ecancel using hmem_pq)
        (by zmm_simp [hz2_y, hz1_y, hz0_8])
        (by zmm_simp [hz2_y, hz1_y, hz0_oy, hm4])
        fun z3 hz3_a hz3_y hz3_x => ?_
      dsimp only
      refine step_w5_avx2_lane256 (k := 24) rfl rfl (by decide)
        (val := p.y3) (R := Word256At ptr p.y0 ⋆ Word256At (ptr + 32#64) p.y1 ⋆
          Word256At (ptr + 64#64) p.y2 ⋆ Word128At (ptr + 128#64) p.w8 ⋆
          Word256At (ptr + 144#64) q.y0 ⋆ Word256At (ptr + 176#64) q.y1 ⋆
          Word256At (ptr + 208#64) q.y2 ⋆ Word256At (ptr + 240#64) q.y3 ⋆
          Word128At (ptr + 272#64) q.w8 ⋆ F)
        (by dsimp only [F]; rw [hget_rsi, show (96 : Int64).toBitVec = 96#64 from rfl]; ecancel using hmem_pq)
        (by zmm_simp [hz3_y, hz2_y, hz1_y, hz0_8])
        (by zmm_simp [hz3_y, hz2_y, hz1_y, hz0_oy, hm5])
        fun z4 hz4_a hz4_y hz4_x => ?_
      dsimp only
      refine step_w5_avx2_lane128 (k := 26) rfl rfl
        (val := p.w8) (R := Word256At ptr p.y0 ⋆ Word256At (ptr + 32#64) p.y1 ⋆
          Word256At (ptr + 64#64) p.y2 ⋆ Word256At (ptr + 96#64) p.y3 ⋆
          Word256At (ptr + 144#64) q.y0 ⋆ Word256At (ptr + 176#64) q.y1 ⋆
          Word256At (ptr + 208#64) q.y2 ⋆ Word256At (ptr + 240#64) q.y3 ⋆
          Word128At (ptr + 272#64) q.w8 ⋆ F)
        (by dsimp only [F]; rw [hget_rsi, show (128 : Int64).toBitVec = 128#64 from rfl]; ecancel using hmem_pq)
        (by zmm_simp [hz4_x, hz3_x, hz2_x, hz1_x, hz0_8x])
        (by zmm_simp [hz4_x, hz3_x, hz2_x, hz1_x, hz0_6x])
        fun z5 hz5_a hz5_y hz5_x => ?_
      dsimp only
      have hz5_10 : z5.get (.ymm .mm10) = m10v := by
        zmm_simp [hz5_y, hz4_y, hz3_y, hz2_y, hz1_y, hz0_10]
      refine step_w5_avx2_lane256 (k := 28) rfl rfl (by decide)
        (val := q.y0) (R := Word256At ptr p.y0 ⋆ Word256At (ptr + 32#64) p.y1 ⋆
          Word256At (ptr + 64#64) p.y2 ⋆ Word256At (ptr + 96#64) p.y3 ⋆
          Word128At (ptr + 128#64) p.w8 ⋆ Word256At (ptr + 176#64) q.y1 ⋆
          Word256At (ptr + 208#64) q.y2 ⋆ Word256At (ptr + 240#64) q.y3 ⋆
          Word128At (ptr + 272#64) q.w8 ⋆ F)
        (by dsimp only [F]; rw [hget_rsi, show (144 : Int64).toBitVec = 144#64 from rfl]; ecancel using hmem_pq)
        hz5_10
        (by zmm_simp [hz5_y, hz4_y, hz3_y, hz2_y, hz1_a])
        fun z6 hz6_a hz6_y hz6_x => ?_
      dsimp only
      refine step_w5_avx2_lane256 (k := 30) rfl rfl (by decide)
        (val := q.y1) (R := Word256At ptr p.y0 ⋆ Word256At (ptr + 32#64) p.y1 ⋆
          Word256At (ptr + 64#64) p.y2 ⋆ Word256At (ptr + 96#64) p.y3 ⋆
          Word128At (ptr + 128#64) p.w8 ⋆ Word256At (ptr + 144#64) q.y0 ⋆
          Word256At (ptr + 208#64) q.y2 ⋆ Word256At (ptr + 240#64) q.y3 ⋆
          Word128At (ptr + 272#64) q.w8 ⋆ F)
        (by dsimp only [F]; rw [hget_rsi, show (176 : Int64).toBitVec = 176#64 from rfl]; ecancel using hmem_pq)
        (by zmm_simp [hz6_y, hz5_10])
        (by zmm_simp [hz6_y, hz5_y, hz4_y, hz3_y, hz2_a])
        fun z7 hz7_a hz7_y hz7_x => ?_
      dsimp only
      refine step_w5_avx2_lane256 (k := 32) rfl rfl (by decide)
        (val := q.y2) (R := Word256At ptr p.y0 ⋆ Word256At (ptr + 32#64) p.y1 ⋆
          Word256At (ptr + 64#64) p.y2 ⋆ Word256At (ptr + 96#64) p.y3 ⋆
          Word128At (ptr + 128#64) p.w8 ⋆ Word256At (ptr + 144#64) q.y0 ⋆
          Word256At (ptr + 176#64) q.y1 ⋆ Word256At (ptr + 240#64) q.y3 ⋆
          Word128At (ptr + 272#64) q.w8 ⋆ F)
        (by dsimp only [F]; rw [hget_rsi, show (208 : Int64).toBitVec = 208#64 from rfl]; ecancel using hmem_pq)
        (by zmm_simp [hz7_y, hz6_y, hz5_10])
        (by zmm_simp [hz7_y, hz6_y, hz5_y, hz4_y, hz3_a])
        fun z8 hz8_a hz8_y hz8_x => ?_
      dsimp only
      refine step_w5_avx2_lane256 (k := 34) rfl rfl (by decide)
        (val := q.y3) (R := Word256At ptr p.y0 ⋆ Word256At (ptr + 32#64) p.y1 ⋆
          Word256At (ptr + 64#64) p.y2 ⋆ Word256At (ptr + 96#64) p.y3 ⋆
          Word128At (ptr + 128#64) p.w8 ⋆ Word256At (ptr + 144#64) q.y0 ⋆
          Word256At (ptr + 176#64) q.y1 ⋆ Word256At (ptr + 208#64) q.y2 ⋆
          Word128At (ptr + 272#64) q.w8 ⋆ F)
        (by dsimp only [F]; rw [hget_rsi, show (240 : Int64).toBitVec = 240#64 from rfl]; ecancel using hmem_pq)
        (by zmm_simp [hz8_y, hz7_y, hz6_y, hz5_10])
        (by zmm_simp [hz8_y, hz7_y, hz6_y, hz5_y, hz4_a])
        fun z9 hz9_a hz9_y hz9_x => ?_
      dsimp only
      refine step_w5_avx2_lane128 (k := 36) rfl rfl
        (val := q.w8) (R := Word256At ptr p.y0 ⋆ Word256At (ptr + 32#64) p.y1 ⋆
          Word256At (ptr + 64#64) p.y2 ⋆ Word256At (ptr + 96#64) p.y3 ⋆
          Word128At (ptr + 128#64) p.w8 ⋆ Word256At (ptr + 144#64) q.y0 ⋆
          Word256At (ptr + 176#64) q.y1 ⋆ Word256At (ptr + 208#64) q.y2 ⋆
          Word256At (ptr + 240#64) q.y3 ⋆ F)
        (by dsimp only [F]; rw [hget_rsi, show (272 : Int64).toBitVec = 272#64 from rfl]; ecancel using hmem_pq)
        (by zmm_simp [hz9_x, hz8_x, hz7_x, hz6_x, hz5_x, hz4_x, hz3_x, hz2_x, hz1_x, hz0_10x])
        (by zmm_simp [hz9_x, hz8_x, hz7_x, hz6_x, hz5_a])
        fun z10 hz10_a hz10_y _ => ?_
      dsimp only
      refine step_lea_disp (k := 38) rfl ?_; dsimp only
      refine step_dec_r (k := 39) rfl ?_
      intro st' hzf; dsimp only
      have hrax' : s.regs.get64 .rax - 1#64 = BitVec.ofNat 64 m' := by
        dsimp only [Reg64s.get64]; rw [hrax, bv64_succ_sub_one]
      have hzf' : st'.zf = decide (m' = 0) := by
        rw [hzf]; dsimp only [Reg64s.set64, Reg64s.get64]
        rw [show s.regs.rax.toBitVec - 1#64 = BitVec.ofNat 64 m' from hrax',
            bv64_ofNat_eq_zero_iff (by omega)]
      have hacc2 {w : Nat} (a u v : BitVec w)
          (hz : (idx.toNat = k0 ∨ idx.toNat = k0 + 1) → a = 0#w) :
          (a ^^^ ((if decide (idx.toNat = k0) then BitVec.allOnes w else 0#w) &&& u)) ^^^
            ((if decide (idx.toNat = k0 + 1) then BitVec.allOnes w else 0#w) &&& v) =
          if idx.toNat = k0 then u else if idx.toNat = k0 + 1 then v else a := by
        rw [mask_select_xor, mask_select_xor]
        by_cases h1 : idx.toNat = k0
        · simp [h1, hz (Or.inl h1)]
        · by_cases h2 : idx.toNat = k0 + 1
          · simp [h2, hz (Or.inr h2)]
          · simp [h1, h2]
      have hz_here : (idx.toNat = k0 ∨ idx.toNat = k0 + 1) →
          a0 = 0#256 ∧ a1 = 0#256 ∧ a2 = 0#256 ∧ a3 = 0#256 ∧ a4 = 0#128 := fun h =>
        hzero ⟨by omega, by simp; omega⟩
      have hf0 : z10.get (.ymm .mm2) = if idx.toNat = k0 then p.y0 else if idx.toNat = k0 + 1 then q.y0 else a0 := by
        zmm_simp [hz10_y, hz9_y, hz8_y, hz7_y, hz6_a]
        exact hacc2 _ _ _ (fun h => (hz_here h).1)
      have hf1 : z10.get (.ymm .mm3) = if idx.toNat = k0 then p.y1 else if idx.toNat = k0 + 1 then q.y1 else a1 := by
        zmm_simp [hz10_y, hz9_y, hz8_y, hz7_a]
        exact hacc2 _ _ _ (fun h => (hz_here h).2.1)
      have hf2 : z10.get (.ymm .mm4) = if idx.toNat = k0 then p.y2 else if idx.toNat = k0 + 1 then q.y2 else a2 := by
        zmm_simp [hz10_y, hz9_y, hz8_a]
        exact hacc2 _ _ _ (fun h => (hz_here h).2.2.1)
      have hf3 : z10.get (.ymm .mm5) = if idx.toNat = k0 then p.y3 else if idx.toNat = k0 + 1 then q.y3 else a3 := by
        zmm_simp [hz10_y, hz9_a]
        exact hacc2 _ _ _ (fun h => (hz_here h).2.2.2.1)
      have hf4 : z10.get (.xmm .mm6) = if idx.toNat = k0 then p.w8 else if idx.toNat = k0 + 1 then q.w8 else a4 := by
        rw [hz10_a]; exact hacc2 _ _ _ (fun h => (hz_here h).2.2.2.2)
      cases m' with
      | zero =>
        have hrest_nil : rest = [] := List.eq_nil_of_length_eq_zero hrest_len
        subst hrest_nil
        refine step_jnz_fallthrough (k := 40) rfl (by simpa using hzf') ?_
        have htwo {α : Type} (f : RawJacobianPoint → α) (a : α) :
            (if idx.toNat = k0 then f p else if idx.toNat = k0 + 1 then f q else a) =
            (if h : k0 ≤ idx.toNat ∧ idx.toNat < k0 + [p, q].length then f ([p, q][idx.toNat - k0]) else a) := by
          by_cases h1 : idx.toNat = k0
          · simp [h1]
          · by_cases h2 : idx.toNat = k0 + 1
            · simp [h2]
            · have hr : ¬(k0 ≤ idx.toNat ∧ idx.toNat < k0 + 2) := by omega
              simp [h1, h2, hr]
        refine hcont _ z10 st' rfl rfl rfl rfl rfl rfl rfl rfl
          (hf0.trans (htwo RawJacobianPoint.y0 a0))
          (hf1.trans (htwo RawJacobianPoint.y1 a1))
          (hf2.trans (htwo RawJacobianPoint.y2 a2))
          (hf3.trans (htwo RawJacobianPoint.y3 a3))
          (hf4.trans (htwo RawJacobianPoint.w8 a4))
      | succ m'' =>
        have hloop : L.label? ".Lselect_loop_avx2_w5" = some (AsmD.select_w5_avx2.toExecutable.addrOf 13) :=
          hL _ _ (Kraken.label?_eq_some_addrOf (p := AsmD.select_w5_avx2) (k := 13) (lbl := ".Lselect_loop_avx2_w5") rfl)
        refine step_jnz_taken (k := 40) rfl hloop (by simp [hzf']) ?_
        refine ih rest (k0 + 2) (ptr + 288#64)
          (if idx.toNat = k0 then p.y0 else if idx.toNat = k0 + 1 then q.y0 else a0)
          (if idx.toNat = k0 then p.y1 else if idx.toNat = k0 + 1 then q.y1 else a1)
          (if idx.toNat = k0 then p.y2 else if idx.toNat = k0 + 1 then q.y2 else a2)
          (if idx.toNat = k0 then p.y3 else if idx.toNat = k0 + 1 then q.y3 else a3)
          (if idx.toNat = k0 then p.w8 else if idx.toNat = k0 + 1 then q.w8 else a4)
          _ (JacAt ptr p ⋆ JacAt (ptr + 144#64) q ⋆ R)
          (by omega) hrest_len (by omega)
          (by dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]; exact hrax')
          (by dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]; rw [hrsi]; rfl)
          hrdi
          (by zmm_simp [hz10_y, hz9_y, hz8_y, hz7_y, hz6_y, hz5_y, hz4_y, hz3_y, hz2_y, hz1_y, hz0_oy, hm0])
          (by zmm_simp [hz10_y, hz9_y, hz8_y, hz7_y, hz6_y, hz5_y, hz4_y, hz3_y, hz2_y, hz1_y, hz0_oy, hm1])
          (by zmm_simp [hz10_y, hz9_y, hz8_y, hz7_y, hz6_y, hz5_y, hz4_y, hz3_y, hz2_y, hz1_y, hz0_7])
          (by zmm_simp [hz10_y, hz9_y, hz8_y, hz7_y, hz6_y, hz5_y, hz4_y, hz3_y, hz2_y, hz1_y, hz0_9])
          hf0 hf1 hf2 hf3 hf4
          (fun hr => by
            have hne1 : idx.toNat ≠ k0 := by omega
            have hne2 : idx.toNat ≠ k0 + 1 := by omega
            have hz := hzero ⟨by omega, by simp at hr ⊢; omega⟩
            simp [hne1, hne2, hz])
          (by dsimp only
              rw [JacTableAt, JacTableAt,
                  show ptr + 144#64 + 144#64 = ptr + 288#64 by rw [BitVec.add_assoc]; rfl] at hmem
              ecancel)
          (fun g z st'' hrsp' hrdi' hrbx' hrbp' hr12' hr13' hr14' hr15'
              hz2 hz3 hz4 hz5 hz6 => by
            have hmerge {α : Type} (f : RawJacobianPoint → α) (a : α) :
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
            · rw [hz2]; exact hmerge RawJacobianPoint.y0 a0
            · rw [hz3]; exact hmerge RawJacobianPoint.y1 a1
            · rw [hz4]; exact hmerge RawJacobianPoint.y2 a2
            · rw [hz5]; exact hmerge RawJacobianPoint.y3 a3
            · rw [hz6]; exact hmerge RawJacobianPoint.w8 a4)

private theorem select_w5_avx2_core {L : Labels} [WellFormedLayout AsmD.select_w5_avx2]
    (hL : AsmD.select_w5_avx2.toExecutable.labels ⊆ L)
    {lone ltwo ra : Int64}
    (hlone : L.label? ".LOne" = some lone) (hltwo : L.label? ".LTwo" = some ltwo)
    (hlone_align : lone.toBitVec.toNat % 32 = 0)
    (hltwo_align : ltwo.toBitVec.toNat % 32 = 0)
    {t : MachineData} {tbl : List RawJacobianPoint} {old : RawJacobianPoint}
    {P R_one R_two R_tbl R_write : DataMem → Prop}
    (hlen : tbl.length = 16)
    (hdf : t.df = false)
    (hmem : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve 0 t.regs.rsp.toBitVec ⋆ P))
    (hp_one : ∀ m0, P m0 → m0 =⋆ LOne256At lone.toBitVec ⋆ R_one)
    (hp_two : ∀ m0, P m0 → m0 =⋆ LTwo256At ltwo.toBitVec ⋆ R_two)
    (hp_tbl : ∀ m0, P m0 → m0 =⋆ JacTableAt t.regs.rsi.toBitVec tbl ⋆ R_tbl)
    (hp_write : ∀ m0, P m0 → m0 =⋆ JacAt t.regs.rdi.toBitVec old ⋆ R_write) :
    let idx := (t.regs.rdx.toBitVec.take 32).toNat
    let res := select1 .zero tbl idx
    Eventually (step1 AsmD.select_w5_avx2.toExecutable L)
      (fun st => st.pc = ra ∧
        st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧
        st.data.df = false ∧
        SysV.SavedRegs t st.data ∧
        st.data.dmem =⋆ Owned 8 t.regs.rsp.toBitVec ⋆
          (Reserve 0 t.regs.rsp.toBitVec ⋆ (JacAt t.regs.rdi.toBitVec res ⋆ R_write)))
      ⟨t, AsmD.select_w5_avx2.toExecutable.addrOf 0⟩ := by
  let idx32 : BitVec 32 := t.regs.rdx.toBitVec.take 32
  let dst := t.regs.rdi.toBitVec
  let res := select1 .zero tbl idx32.toNat
  have hm_one := lift_frame hmem hp_one
  have hm_two := lift_frame hmem hp_two
  have hm_tbl := lift_frame hmem hp_tbl
  have hm_w : t.dmem =⋆
      Word256At dst old.y0 ⋆ Word256At (dst + 32#64) old.y1 ⋆
      Word256At (dst + 64#64) old.y2 ⋆ Word256At (dst + 96#64) old.y3 ⋆
      Word128At (dst + 128#64) old.w8 ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ Reserve 0 t.regs.rsp.toBitVec ⋆ R_write) := by
    have h1 := lift_frame hmem hp_write
    rw [jacAt_eq_w256x4_w128] at h1
    ecancel using h1
  refine step_label (k := 0) rfl ?_
  refine step_vzeroupper (k := 1) rfl ?_
  refine step_vmovdqa_r_rip (k := 2) rfl hltwo hltwo_align (val := broadcast8 2#32) hm_two ?_; dsimp only
  refine step_vpxor_self (k := 3) rfl ?_; dsimp only
  refine step_vpxor_self (k := 4) rfl ?_; dsimp only
  refine step_vpxor_self (k := 5) rfl ?_; dsimp only
  refine step_vpxor_self (k := 6) rfl ?_; dsimp only
  refine step_vpxor_self (k := 7) rfl ?_; dsimp only
  refine abstract_zmms fun za hza => ?_
  have hza0  : za.get (.ymm .mm0) = broadcast8 2#32 := by zmm_simp [hza]
  have hza2  : za.get (.ymm .mm2) = 0#256 := by zmm_simp [hza]
  have hza3  : za.get (.ymm .mm3) = 0#256 := by zmm_simp [hza]
  have hza4  : za.get (.ymm .mm4) = 0#256 := by zmm_simp [hza]
  have hza5  : za.get (.ymm .mm5) = 0#256 := by zmm_simp [hza]
  have hza6x : za.get (.xmm .mm6) = 0#128 := by zmm_simp [hza, zero256_take_128]
  clear hza
  refine step_vmovdqa_r_rip (k := 8) rfl hlone hlone_align (val := broadcast8 1#32) hm_one ?_; dsimp only
  refine step_vmovdqa_r_rip (k := 9) rfl hltwo hltwo_align (val := broadcast8 2#32) hm_two ?_; dsimp only
  refine step_vmovd_r32_xmm (k := 10) rfl ?_; dsimp only
  refine abstract_zmms fun zb hzb => ?_
  have hzb_oy (r : RegMm) (h1 : r ≠ .mm1) (h7 : r ≠ .mm7) (h9 : r ≠ .mm9) :
      zb.get (.ymm r) = za.get (.ymm r) := by
    zmm_simp [hzb, h1.symm, h7.symm, h9.symm]
  have hzb1  : zb.get (.ymm .mm1) = (idx32.zeroExtend 128).zeroExtend 256 := by zmm_simp [hzb]
  have hzb7  : zb.get (.ymm .mm7) = broadcast8 1#32 := by zmm_simp [hzb]
  have hzb9  : zb.get (.ymm .mm9) = broadcast8 2#32 := by zmm_simp [hzb]
  have hzb6x : zb.get (.xmm .mm6) = 0#128 := by zmm_simp [hzb, hza6x]
  clear hzb
  refine step_vpermd_rrr (k := 11) rfl ?_; dsimp only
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
  have hzc6x : zc.get (.xmm .mm6) = 0#128 := by zmm_simp [hzc, hzb6x]
  clear hzc
  refine step_mov_ri (k := 12) rfl ?_; dsimp only
  refine w5_avx2_loop_step hL 8 tbl 1 t.regs.rsi.toBitVec
    0#256 0#256 0#256 0#256 0#128 _ _
    (by omega) (by omega) (by omega) rfl rfl rfl
    (by zmm_simp [hzc_oy, hzb_oy, hza0]) hzc1
    (by zmm_simp [hzc_oy, hzb7])
    (by zmm_simp [hzc_oy, hzb9])
    (by zmm_simp [hzc_oy, hzb_oy, hza2])
    (by zmm_simp [hzc_oy, hzb_oy, hza3])
    (by zmm_simp [hzc_oy, hzb_oy, hza4])
    (by zmm_simp [hzc_oy, hzb_oy, hza5])
    hzc6x
    (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩)
    hm_tbl ?_
  intro g z st' hrsp hrdi hrbx hrbp hr12 hr13 hr14 hr15 hz2 hz3 hz4 hz5 hz6
  dsimp only [Reg64s.set64] at hrsp hrdi hrbx hrbp hr12 hr13 hr14 hr15
  have ⟨hy0, hy1, hy2, hy3, hw8⟩ := jac_zero_ys
  rw [dite_select1 _ hy0] at hz2; rw [dite_select1 _ hy1] at hz3
  rw [dite_select1 _ hy2] at hz4; rw [dite_select1 _ hy3] at hz5
  rw [dite_select1 _ hw8] at hz6
  have hdi_bv : g.get64 .rdi = dst := congrArg UInt64.toBitVec hrdi
  let F := RetCell ra t.regs.rsp.toBitVec ⋆ Reserve 0 t.regs.rsp.toBitVec ⋆ R_write
  refine step_vmovdqu_mr (k := 41) rfl (old := old.y0)
    (R := Word256At (dst + 32#64) old.y1 ⋆ Word256At (dst + 64#64) old.y2 ⋆
      Word256At (dst + 96#64) old.y3 ⋆ Word128At (dst + 128#64) old.w8 ⋆ F)
    (by dsimp only [F]; rw [hdi_bv, show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]; ecancel using hm_w) fun m0 hm0 => ?_
  rw [hdi_bv, show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero, hz2] at hm0
  refine step_vmovdqu_mr (k := 42) rfl (old := old.y1)
    (R := Word256At dst res.y0 ⋆ Word256At (dst + 64#64) old.y2 ⋆
      Word256At (dst + 96#64) old.y3 ⋆ Word128At (dst + 128#64) old.w8 ⋆ F)
    (by rw [hdi_bv, show (32 : Int64).toBitVec = 32#64 from rfl]; ecancel using hm0) fun m1 hm1 => ?_
  rw [hdi_bv, show (32 : Int64).toBitVec = 32#64 from rfl, hz3] at hm1
  refine step_vmovdqu_mr (k := 43) rfl (old := old.y2)
    (R := Word256At dst res.y0 ⋆ Word256At (dst + 32#64) res.y1 ⋆
      Word256At (dst + 96#64) old.y3 ⋆ Word128At (dst + 128#64) old.w8 ⋆ F)
    (by rw [hdi_bv, show (64 : Int64).toBitVec = 64#64 from rfl]; ecancel using hm1) fun m2 hm2 => ?_
  rw [hdi_bv, show (64 : Int64).toBitVec = 64#64 from rfl, hz4] at hm2
  refine step_vmovdqu_mr (k := 44) rfl (old := old.y3)
    (R := Word256At dst res.y0 ⋆ Word256At (dst + 32#64) res.y1 ⋆
      Word256At (dst + 64#64) res.y2 ⋆ Word128At (dst + 128#64) old.w8 ⋆ F)
    (by rw [hdi_bv, show (96 : Int64).toBitVec = 96#64 from rfl]; ecancel using hm2) fun m3 hm3 => ?_
  rw [hdi_bv, show (96 : Int64).toBitVec = 96#64 from rfl, hz5] at hm3
  refine step_vmovdqu_xmm_mr (k := 45) rfl (old := old.w8)
    (R := Word256At dst res.y0 ⋆ Word256At (dst + 32#64) res.y1 ⋆
      Word256At (dst + 64#64) res.y2 ⋆ Word256At (dst + 96#64) res.y3 ⋆ F)
    (by rw [hdi_bv, show (128 : Int64).toBitVec = 128#64 from rfl]; ecancel using hm3) fun m4 hm4 => ?_
  rw [hdi_bv, show (128 : Int64).toBitVec = 128#64 from rfl, hz6] at hm4
  refine step_vzeroupper (k := 46) rfl ?_
  have hfold : m4 =⋆ RetCell ra g.rsp.toBitVec ⋆
      (Reserve 0 t.regs.rsp.toBitVec ⋆ (JacAt dst res ⋆ R_write)) := by
    rw [hrsp, jacAt_eq_w256x4_w128]
    dsimp only [F] at hm4
    ecancel using hm4
  refine step_ret (k := 47) rfl (ra := ra) hfold ?_
  exact ⟨rfl,
    by dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]; rw [hrsp],
    hdf, ⟨hrbx, hrbp, hr12, hr13, hr14, hr15⟩, retcell_to_owned (hrsp ▸ hfold)⟩

theorem ecp_nistz384_select_w5_avx2_spec (L : Labels) [WellFormedLayout AsmD.select_w5_avx2]
    (hL : AsmD.select_w5_avx2.toExecutable.labels ⊆ L)
    (tbl : List RawJacobianPoint) (old : RawJacobianPoint) (lone ltwo ra : Int64)
    (R : DataMem → Prop)
    (hlone : L.label? ".LOne" = some lone) (hltwo : L.label? ".LTwo" = some ltwo)
    (hlone_align : lone.toBitVec.toNat % 32 = 0)
    (hltwo_align : ltwo.toBitVec.toNat % 32 = 0) :
    CallSpec AsmD.select_w5_avx2 ra
      (fun t => tbl.length = 16 ∧
        SysV.Call 0 (LOne256At lone.toBitVec ⋆ LTwo256At ltwo.toBitVec ⋆
          JacTableAt t.regs.rsi.toBitVec tbl ⋆ JacAt t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st =>
        let idx := (t.regs.rdx.toBitVec.take 32).toNat
        SysV.Ret 0 (LOne256At lone.toBitVec ⋆ LTwo256At ltwo.toBitVec ⋆
          JacTableAt t.regs.rsi.toBitVec tbl ⋆
          JacAt t.regs.rdi.toBitVec (select1 .zero tbl idx) ⋆ R) ra t st)
      "ecp_nistz384_select_w5_avx2" (L := L) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? (k := 0) rfl]
  rintro t ⟨hlen, -, hdf, hmem⟩
  refine eventually_weaken _ _ _ _ ?_
    (select_w5_avx2_core hL hlone hltwo hlone_align hltwo_align hlen hdf hmem
      (R_one := LTwo256At ltwo.toBitVec ⋆ JacTableAt t.regs.rsi.toBitVec tbl ⋆
        JacAt t.regs.rdi.toBitVec old ⋆ R)
      (R_two := LOne256At lone.toBitVec ⋆ JacTableAt t.regs.rsi.toBitVec tbl ⋆
        JacAt t.regs.rdi.toBitVec old ⋆ R)
      (R_tbl := LOne256At lone.toBitVec ⋆ LTwo256At ltwo.toBitVec ⋆
        JacAt t.regs.rdi.toBitVec old ⋆ R)
      (R_write := LOne256At lone.toBitVec ⋆ LTwo256At ltwo.toBitVec ⋆
        JacTableAt t.regs.rsi.toBitVec tbl ⋆ R)
      (fun _ _ => by ecancel)
      (fun _ _ => by ecancel)
      (fun _ _ => by ecancel)
      (fun _ _ => by ecancel))
  rintro st ⟨hpc, hrsp, hdf', hsaved, hm⟩
  exact ⟨hpc, hrsp, hdf', hsaved, by ecancel⟩

end P384.SelectW5
