import P384.AsmD
import P384.AvxRules
import P384.MontSep

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Std.ExtHashMap
open Kraken (WellFormedLayout)
open Kraken.X64
open Kraken.X64.Stack
open P384.MontCommon
open P384.OrdInstrRules
open P384.AvxRules

namespace P384.SelectW5

def select1 {α : Type} (zero : α) (tbl : List α) (idx : Nat) : α :=
  if h : 1 ≤ idx ∧ idx ≤ tbl.length then tbl[idx - 1] else zero

theorem select1_zero {α : Type} (zero : α) (tbl : List α) :
    select1 zero tbl 0 = zero := by
  simp [select1]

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

theorem abstract_zmms {prog : Program} [WellFormedLayout prog] {pc : Int64} {r : Reg64s} {z : RegZmms} {st : StatusFlags}
    {df : Bool} {dm : DataMem} {post : @Post MachineState}
    (hk : ∀ z' : RegZmms, z' = z →
      Eventually (step1 prog.toExecutable) post ⟨⟨r, z', st, df, dm⟩, pc⟩) :
    Eventually (step1 prog.toExecutable) post ⟨⟨r, z, st, df, dm⟩, pc⟩ :=
  hk z rfl

private def regMmIdx : RegMm → Nat
  | .mm0  => 0  | .mm1  => 1  | .mm2  => 2  | .mm3  => 3
  | .mm4  => 4  | .mm5  => 5  | .mm6  => 6  | .mm7  => 7
  | .mm8  => 8  | .mm9  => 9  | .mm10 => 10 | .mm11 => 11
  | .mm12 => 12 | .mm13 => 13 | .mm14 => 14 | .mm15 => 15
  | .mm16 => 16 | .mm17 => 17 | .mm18 => 18 | .mm19 => 19
  | .mm20 => 20 | .mm21 => 21 | .mm22 => 22 | .mm23 => 23
  | .mm24 => 24 | .mm25 => 25 | .mm26 => 26 | .mm27 => 27
  | .mm28 => 28 | .mm29 => 29 | .mm30 => 30 | .mm31 => 31

private def regMmOfIdx : Nat → RegMm
  | 0  => .mm0  | 1  => .mm1  | 2  => .mm2  | 3  => .mm3
  | 4  => .mm4  | 5  => .mm5  | 6  => .mm6  | 7  => .mm7
  | 8  => .mm8  | 9  => .mm9  | 10 => .mm10 | 11 => .mm11
  | 12 => .mm12 | 13 => .mm13 | 14 => .mm14 | 15 => .mm15
  | 16 => .mm16 | 17 => .mm17 | 18 => .mm18 | 19 => .mm19
  | 20 => .mm20 | 21 => .mm21 | 22 => .mm22 | 23 => .mm23
  | 24 => .mm24 | 25 => .mm25 | 26 => .mm26 | 27 => .mm27
  | 28 => .mm28 | 29 => .mm29 | 30 => .mm30 | _  => .mm31

private theorem regMmOfIdx_regMmIdx (r : RegMm) : regMmOfIdx (regMmIdx r) = r := by
  cases r <;> rfl

private theorem regMmIdx_inj {r r' : RegMm} (h : regMmIdx r = regMmIdx r') : r = r' := by
  have h' := congrArg regMmOfIdx h
  rwa [regMmOfIdx_regMmIdx, regMmOfIdx_regMmIdx] at h'

private def regZmmsOfFun (f : RegMm → BitVec 512) : RegZmms :=
  ⟨f .mm0,  f .mm1,  f .mm2,  f .mm3,  f .mm4,  f .mm5,  f .mm6,  f .mm7,
   f .mm8,  f .mm9,  f .mm10, f .mm11, f .mm12, f .mm13, f .mm14, f .mm15,
   f .mm16, f .mm17, f .mm18, f .mm19, f .mm20, f .mm21, f .mm22, f .mm23,
   f .mm24, f .mm25, f .mm26, f .mm27, f .mm28, f .mm29, f .mm30, f .mm31⟩

private theorem get512_regZmmsOfFun (f : RegMm → BitVec 512) (r : RegMm) :
    (regZmmsOfFun f).get512 r = f r := by
  cases r <;> rfl

private theorem set512_eq_regZmmsOfFun (z : RegZmms) (r : RegMm) (v : BitVec 512) :
    z.set512 r v = regZmmsOfFun (fun r' => cond (Nat.beq (regMmIdx r') (regMmIdx r)) v (z.get512 r')) := by
  cases r <;> rfl

theorem get512_set512_ne (z : RegZmms) {r r' : RegMm} (h : r ≠ r') (v : BitVec 512) :
    (z.set512 r v).get512 r' = z.get512 r' := by
  rw [set512_eq_regZmmsOfFun, get512_regZmmsOfFun]
  have hne : Nat.beq (regMmIdx r') (regMmIdx r) = false := by
    cases hb : Nat.beq (regMmIdx r') (regMmIdx r)
    · rfl
    · exact absurd (regMmIdx_inj (Nat.eq_of_beq_eq_true hb)).symm h
  rw [hne]
  rfl

theorem get_xmm_setLegacy_ne (z : RegZmms) {r r' : RegMm} (h : r ≠ r') (v : BitVec 128) :
    (z.setLegacy (.xmm r) v).get (.xmm r') = z.get (.xmm r') := by
  dsimp only [RegZmms.get, RegZmms.setLegacy, AvxReg.base, AvxWidth.bits]
  rw [get512_set512_ne z h]

theorem get_ymm_set_ymm_ne (z : RegZmms) {r r' : RegMm} (h : r ≠ r') (v : BitVec 256) :
    (z.set (.ymm r) v).get (.ymm r') = z.get (.ymm r') := by
  dsimp only [RegZmms.get, RegZmms.set, AvxReg.base, AvxWidth.bits]
  rw [get512_set512_ne z h]

theorem get_xmm_set_ymm_ne (z : RegZmms) {r r' : RegMm} (h : r ≠ r') (v : BitVec 256) :
    (z.set (.ymm r) v).get (.xmm r') = z.get (.xmm r') := by
  dsimp only [RegZmms.get, RegZmms.set, AvxReg.base, AvxWidth.bits]
  rw [get512_set512_ne z h]

theorem get_ymm_set_xmm_ne (z : RegZmms) {r r' : RegMm} (h : r ≠ r') (v : BitVec 128) :
    (z.set (.xmm r) v).get (.ymm r') = z.get (.ymm r') := by
  dsimp only [RegZmms.get, RegZmms.set, AvxReg.base, AvxWidth.bits]
  rw [get512_set512_ne z h]

theorem get_xmm_set_xmm_ne (z : RegZmms) {r r' : RegMm} (h : r ≠ r') (v : BitVec 128) :
    (z.set (.xmm r) v).get (.xmm r') = z.get (.xmm r') := by
  dsimp only [RegZmms.get, RegZmms.set, AvxReg.base, AvxWidth.bits]
  rw [get512_set512_ne z h]

theorem bv32_ofNat_add_one (n : Nat) :
    BitVec.ofNat 32 n + 1#32 = BitVec.ofNat 32 (n + 1) := by
  rw [BitVec.ofNat_add]

theorem bv32_ofNat_add_two (n : Nat) :
    BitVec.ofNat 32 n + 2#32 = BitVec.ofNat 32 (n + 2) := by
  rw [BitVec.ofNat_add]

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

private theorem step_w5_sse_lane {prog : Program} [WellFormedLayout prog] {k : Nat} {off : Int64} {acc : RegMm}
    (h0 : prog[k]?     = some (.instr (.avx .W64 .W128 (.movdqa (.avx (.xmm .mm12)) (.mem ⟨some (.reg .rsi), none, .int64 off⟩)))))
    (h1 : prog[k + 1]? = some (.instr (.avx .W64 .W128 (.pand (.avx (.xmm .mm12)) (.avx (.xmm .mm13))))))
    (h2 : prog[k + 2]? = some (.instr (.avx .W64 .W128 (.por  (.avx (.xmm acc))   (.avx (.xmm .mm12))))))
    (hne12 : acc ≠ .mm12 := by decide)
    {s : MachineData} {val a mask : BitVec 128} {R : DataMem → Prop} {post : @Post MachineState}
    (halign : (s.regs.get64 .rsi + off.toBitVec).toNat % 16 = 0)
    (hmem : s.dmem =⋆ Word128At (s.regs.get64 .rsi + off.toBitVec) val ⋆ R)
    (hmask : s.zmms.get (.xmm .mm13) = mask)
    (hacc  : s.zmms.get (.xmm acc) = a)
    (hk : ∀ z' : RegZmms,
      z'.get (.xmm acc) = (a ||| (val &&& mask)) →
      (∀ r : RegMm, r ≠ acc → r ≠ .mm12 → z'.get (.xmm r) = s.zmms.get (.xmm r)) →
      Eventually (step1 prog.toExecutable) post ⟨{ s with zmms := z' }, prog.toExecutable.addrOf (k + 3)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_movdqa_rm h0 (val := val) halign hmem ?_
  refine step_pand_rr h1 ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_por_rr h2 ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine hk _ ?_ ?_
  · rw [get_xmm_setLegacy_self, get_xmm_setLegacy_ne _ hne12.symm,
        get_xmm_setLegacy_ne _ hne12.symm, hacc,
        get_xmm_setLegacy_self, get_xmm_setLegacy_self,
        get_xmm_setLegacy_ne _ (by decide : RegMm.mm12 ≠ .mm13), hmask]
  · intro r hra hr12
    rw [get_xmm_setLegacy_ne _ hra.symm, get_xmm_setLegacy_ne _ hr12.symm,
        get_xmm_setLegacy_ne _ hr12.symm]

private theorem step_w5_avx2_lane256 {prog : Program} [WellFormedLayout prog] {k : Nat} {off : Int64} {mreg acc : RegMm}
    (h0 : prog[k]?     = some (.instr (.avx .W64 .W256 (.vpand (.avx (.ymm .mm11)) (.avx (.ymm mreg)) (.mem ⟨some (.reg .rsi), none, .int64 off⟩)))))
    (h1 : prog[k + 1]? = some (.instr (.avx .W64 .W256 (.vpxor (.avx (.ymm acc))   (.avx (.ymm acc))  (.avx (.ymm .mm11))))))
    (ha11 : acc ≠ .mm11 := by decide)
    {s : MachineData} {val a mask : BitVec 256} {R : DataMem → Prop} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Word256At (s.regs.get64 .rsi + off.toBitVec) val ⋆ R)
    (hmask : s.zmms.get (.ymm mreg) = mask)
    (hacc  : s.zmms.get (.ymm acc) = a)
    (hk : ∀ z' : RegZmms,
      z'.get (.ymm acc) = (a ^^^ (mask &&& val)) →
      (∀ r : RegMm, r ≠ acc → r ≠ .mm11 → z'.get (.ymm r) = s.zmms.get (.ymm r)) →
      (∀ r : RegMm, r ≠ acc → r ≠ .mm11 → z'.get (.xmm r) = s.zmms.get (.xmm r)) →
      Eventually (step1 prog.toExecutable) post ⟨{ s with zmms := z' }, prog.toExecutable.addrOf (k + 2)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_vpand_rrm h0 (val := val) hmem ?_
  refine step_vpxor_rrr h1 ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine hk _ ?_ ?_ ?_
  · rw [get_ymm_set_self, get_ymm_set_ymm_ne _ ha11.symm, hacc, get_ymm_set_self, hmask]
  · intro r hra hr11
    rw [get_ymm_set_ymm_ne _ hra.symm, get_ymm_set_ymm_ne _ hr11.symm]
  · intro r hra hr11
    rw [get_xmm_set_ymm_ne _ hra.symm, get_xmm_set_ymm_ne _ hr11.symm]

private theorem step_w5_avx2_lane128 {prog : Program} [WellFormedLayout prog] {k : Nat} {off : Int64} {mreg : RegMm}
    (h0 : prog[k]?     = some (.instr (.avx .W64 .W128 (.vpand (.avx (.xmm .mm11)) (.avx (.xmm mreg)) (.mem ⟨some (.reg .rsi), none, .int64 off⟩)))))
    (h1 : prog[k + 1]? = some (.instr (.avx .W64 .W128 (.vpxor (.avx (.xmm .mm6))  (.avx (.xmm .mm6)) (.avx (.xmm .mm11))))))
    {s : MachineData} {val a mask : BitVec 128} {R : DataMem → Prop} {post : @Post MachineState}
    (hmem : s.dmem =⋆ Word128At (s.regs.get64 .rsi + off.toBitVec) val ⋆ R)
    (hmask : s.zmms.get (.xmm mreg) = mask)
    (hacc  : s.zmms.get (.xmm .mm6) = a)
    (hk : ∀ z' : RegZmms,
      z'.get (.xmm .mm6) = (a ^^^ (mask &&& val)) →
      (∀ r : RegMm, r ≠ .mm6 → r ≠ .mm11 → z'.get (.ymm r) = s.zmms.get (.ymm r)) →
      (∀ r : RegMm, r ≠ .mm6 → r ≠ .mm11 → z'.get (.xmm r) = s.zmms.get (.xmm r)) →
      Eventually (step1 prog.toExecutable) post ⟨{ s with zmms := z' }, prog.toExecutable.addrOf (k + 2)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_vpand_xmm_rrm h0 (val := val) hmem ?_
  refine step_vpxor_xmm_rrr h1 ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine hk _ ?_ ?_ ?_
  · rw [get_xmm_set_self, get_xmm_set_xmm_ne _ (by decide : RegMm.mm11 ≠ .mm6),
        hacc, get_xmm_set_self, hmask]
  · intro r hra hr11
    rw [get_ymm_set_xmm_ne _ hra.symm, get_ymm_set_xmm_ne _ hr11.symm]
  · intro r hra hr11
    rw [get_xmm_set_xmm_ne _ hra.symm, get_xmm_set_xmm_ne _ hr11.symm]

private theorem w5_nohw_len : AsmD.select_w5_nohw.length = 60 := rfl

private theorem w5_nohw_loop_step {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : AsmD.select_w5_nohw.IsInfixAt prog k)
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
        Eventually (step1 prog.toExecutable) post
          ⟨{ s with regs := g, zmms := z, status := st' }, prog.toExecutable.addrOf (k + 49)⟩) →
      Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf (k + 15)⟩ := by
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
      exact sep_mp (by sep_ac) hmem
    have hstep := fun (i : Nat) (hi : i < 60) d (hd : AsmD.select_w5_nohw[i] = d) =>
      List.IsInfixAt.getElem?_eq hk (by rw [w5_nohw_len]; exact hi) hd
    have hget_rsi : s.regs.get64 .rsi = ptr := hrsi
    let mask : BitVec 128 := if decide (idx.toNat = k0) then BitVec.allOnes 128 else 0#128
    have hm_val : BitVec.packedBinOp 32
        (fun x y => if x == y then 0xffffffff#32 else 0#32)
        (broadcast4 (BitVec.ofNat 32 k0)) (broadcast4 idx) = mask := by
      rw [pcmpeqd_broadcast4, bv32_beq_ofNat (by omega)]
    have hk_next : BitVec.packedBinOp 32 (· + ·)
        (broadcast4 (BitVec.ofNat 32 k0)) (broadcast4 1#32) =
        broadcast4 (BitVec.ofNat 32 (k0 + 1)) := by
      rw [paddd_broadcast4, bv32_ofNat_add_one]
    refine step_label (hstep 15 (by omega) _ rfl) ?_
    rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
    refine step_movdqa_rr (hstep 16 (by omega) _ rfl) ?_
    rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
    refine step_paddd_rr (hstep 17 (by omega) _ rfl) ?_
    rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
    refine step_pcmpeqd_rr (hstep 18 (by omega) _ rfl) ?_
    rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]

    refine abstract_zmms fun z0 hz0_def => ?_
    have hz0_other (r : RegMm) (h11 : r ≠ .mm11) (h13 : r ≠ .mm13) :
        z0.get (.xmm r) = s.zmms.get (.xmm r) := by
      rw [hz0_def, get_xmm_setLegacy_ne _ h13.symm, get_xmm_setLegacy_ne _ h11.symm,
          get_xmm_setLegacy_ne _ h13.symm]
    have hz0_13 : z0.get (.xmm .mm13) = mask := by
      rw [hz0_def, get_xmm_setLegacy_self,
          get_xmm_setLegacy_ne _ (by decide : RegMm.mm11 ≠ .mm13), get_xmm_setLegacy_self,
          get_xmm_setLegacy_ne _ (by decide : RegMm.mm11 ≠ .mm1),
          get_xmm_setLegacy_ne _ (by decide : RegMm.mm13 ≠ .mm1), hm11, hm1, hm_val]
    have hz0_11 : z0.get (.xmm .mm11) = broadcast4 (BitVec.ofNat 32 (k0 + 1)) := by
      rw [hz0_def, get_xmm_setLegacy_ne _ (by decide : RegMm.mm13 ≠ .mm11),
          get_xmm_setLegacy_self, get_xmm_setLegacy_ne _ (by decide : RegMm.mm13 ≠ .mm11),
          get_xmm_setLegacy_ne _ (by decide : RegMm.mm13 ≠ .mm0), hm11, hm0, hk_next]
    clear hz0_def
    let F := JacTableAt (ptr + 144#64) rest ⋆ R
    refine step_w5_sse_lane (k := k + 19)
      (hstep 19 (by omega) _ rfl) (by rw [Nat.add_assoc]; exact hstep 20 (by omega) _ rfl)
      (by rw [Nat.add_assoc]; exact hstep 21 (by omega) _ rfl) (by decide)
      (val := p.w0) (R := Word128At (ptr + 16#64) p.w1 ⋆ Word128At (ptr + 32#64) p.w2 ⋆
        Word128At (ptr + 48#64) p.w3 ⋆ Word128At (ptr + 64#64) p.w4 ⋆ Word128At (ptr + 80#64) p.w5 ⋆
        Word128At (ptr + 96#64) p.w6 ⋆ Word128At (ptr + 112#64) p.w7 ⋆ Word128At (ptr + 128#64) p.w8 ⋆ F)
      (by dsimp only; rw [hget_rsi, show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]; exact halign)
      (by dsimp only [F]; rw [hget_rsi, show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]; exact sep_mp (by sep_ac) hmem_p)
      hz0_13 (by rw [hz0_other .mm2 (by decide) (by decide), hm2]) fun z1 hz1_a hz1_o => ?_
    rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
    refine step_w5_sse_lane (k := k + 22)
      (hstep 22 (by omega) _ rfl) (by rw [Nat.add_assoc]; exact hstep 23 (by omega) _ rfl)
      (by rw [Nat.add_assoc]; exact hstep 24 (by omega) _ rfl) (by decide)
      (val := p.w1) (R := Word128At ptr p.w0 ⋆ Word128At (ptr + 32#64) p.w2 ⋆
        Word128At (ptr + 48#64) p.w3 ⋆ Word128At (ptr + 64#64) p.w4 ⋆ Word128At (ptr + 80#64) p.w5 ⋆
        Word128At (ptr + 96#64) p.w6 ⋆ Word128At (ptr + 112#64) p.w7 ⋆ Word128At (ptr + 128#64) p.w8 ⋆ F)
      (by dsimp only; rw [hget_rsi]; exact aligned16_add halign (by decide))
      (by dsimp only [F]; rw [hget_rsi, show (16 : Int64).toBitVec = 16#64 from rfl]; exact sep_mp (by sep_ac) hmem_p)
      (by rw [hz1_o .mm13 (by decide) (by decide), hz0_13])
      (by rw [hz1_o .mm3 (by decide) (by decide), hz0_other .mm3 (by decide) (by decide), hm3])
      fun z2 hz2_a hz2_o => ?_
    rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
    refine step_w5_sse_lane (k := k + 25)
      (hstep 25 (by omega) _ rfl) (by rw [Nat.add_assoc]; exact hstep 26 (by omega) _ rfl)
      (by rw [Nat.add_assoc]; exact hstep 27 (by omega) _ rfl) (by decide)
      (val := p.w2) (R := Word128At ptr p.w0 ⋆ Word128At (ptr + 16#64) p.w1 ⋆
        Word128At (ptr + 48#64) p.w3 ⋆ Word128At (ptr + 64#64) p.w4 ⋆ Word128At (ptr + 80#64) p.w5 ⋆
        Word128At (ptr + 96#64) p.w6 ⋆ Word128At (ptr + 112#64) p.w7 ⋆ Word128At (ptr + 128#64) p.w8 ⋆ F)
      (by dsimp only; rw [hget_rsi]; exact aligned16_add halign (by decide))
      (by dsimp only [F]; rw [hget_rsi, show (32 : Int64).toBitVec = 32#64 from rfl]; exact sep_mp (by sep_ac) hmem_p)
      (by rw [hz2_o .mm13 (by decide) (by decide), hz1_o .mm13 (by decide) (by decide), hz0_13])
      (by rw [hz2_o .mm4 (by decide) (by decide), hz1_o .mm4 (by decide) (by decide),
              hz0_other .mm4 (by decide) (by decide), hm4])
      fun z3 hz3_a hz3_o => ?_
    rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
    refine step_w5_sse_lane (k := k + 28)
      (hstep 28 (by omega) _ rfl) (by rw [Nat.add_assoc]; exact hstep 29 (by omega) _ rfl)
      (by rw [Nat.add_assoc]; exact hstep 30 (by omega) _ rfl) (by decide)
      (val := p.w3) (R := Word128At ptr p.w0 ⋆ Word128At (ptr + 16#64) p.w1 ⋆ Word128At (ptr + 32#64) p.w2 ⋆
        Word128At (ptr + 64#64) p.w4 ⋆ Word128At (ptr + 80#64) p.w5 ⋆
        Word128At (ptr + 96#64) p.w6 ⋆ Word128At (ptr + 112#64) p.w7 ⋆ Word128At (ptr + 128#64) p.w8 ⋆ F)
      (by dsimp only; rw [hget_rsi]; exact aligned16_add halign (by decide))
      (by dsimp only [F]; rw [hget_rsi, show (48 : Int64).toBitVec = 48#64 from rfl]; exact sep_mp (by sep_ac) hmem_p)
      (by rw [hz3_o .mm13 (by decide) (by decide), hz2_o .mm13 (by decide) (by decide),
              hz1_o .mm13 (by decide) (by decide), hz0_13])
      (by rw [hz3_o .mm5 (by decide) (by decide), hz2_o .mm5 (by decide) (by decide),
              hz1_o .mm5 (by decide) (by decide), hz0_other .mm5 (by decide) (by decide), hm5])
      fun z4 hz4_a hz4_o => ?_
    rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
    refine step_w5_sse_lane (k := k + 31)
      (hstep 31 (by omega) _ rfl) (by rw [Nat.add_assoc]; exact hstep 32 (by omega) _ rfl)
      (by rw [Nat.add_assoc]; exact hstep 33 (by omega) _ rfl) (by decide)
      (val := p.w4) (R := Word128At ptr p.w0 ⋆ Word128At (ptr + 16#64) p.w1 ⋆ Word128At (ptr + 32#64) p.w2 ⋆
        Word128At (ptr + 48#64) p.w3 ⋆ Word128At (ptr + 80#64) p.w5 ⋆
        Word128At (ptr + 96#64) p.w6 ⋆ Word128At (ptr + 112#64) p.w7 ⋆ Word128At (ptr + 128#64) p.w8 ⋆ F)
      (by dsimp only; rw [hget_rsi]; exact aligned16_add halign (by decide))
      (by dsimp only [F]; rw [hget_rsi, show (64 : Int64).toBitVec = 64#64 from rfl]; exact sep_mp (by sep_ac) hmem_p)
      (by rw [hz4_o .mm13 (by decide) (by decide), hz3_o .mm13 (by decide) (by decide),
              hz2_o .mm13 (by decide) (by decide), hz1_o .mm13 (by decide) (by decide), hz0_13])
      (by rw [hz4_o .mm6 (by decide) (by decide), hz3_o .mm6 (by decide) (by decide),
              hz2_o .mm6 (by decide) (by decide), hz1_o .mm6 (by decide) (by decide),
              hz0_other .mm6 (by decide) (by decide), hm6])
      fun z5 hz5_a hz5_o => ?_
    rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
    refine step_w5_sse_lane (k := k + 34)
      (hstep 34 (by omega) _ rfl) (by rw [Nat.add_assoc]; exact hstep 35 (by omega) _ rfl)
      (by rw [Nat.add_assoc]; exact hstep 36 (by omega) _ rfl) (by decide)
      (val := p.w5) (R := Word128At ptr p.w0 ⋆ Word128At (ptr + 16#64) p.w1 ⋆ Word128At (ptr + 32#64) p.w2 ⋆
        Word128At (ptr + 48#64) p.w3 ⋆ Word128At (ptr + 64#64) p.w4 ⋆
        Word128At (ptr + 96#64) p.w6 ⋆ Word128At (ptr + 112#64) p.w7 ⋆ Word128At (ptr + 128#64) p.w8 ⋆ F)
      (by dsimp only; rw [hget_rsi]; exact aligned16_add halign (by decide))
      (by dsimp only [F]; rw [hget_rsi, show (80 : Int64).toBitVec = 80#64 from rfl]; exact sep_mp (by sep_ac) hmem_p)
      (by rw [hz5_o .mm13 (by decide) (by decide), hz4_o .mm13 (by decide) (by decide),
              hz3_o .mm13 (by decide) (by decide), hz2_o .mm13 (by decide) (by decide),
              hz1_o .mm13 (by decide) (by decide), hz0_13])
      (by rw [hz5_o .mm7 (by decide) (by decide), hz4_o .mm7 (by decide) (by decide),
              hz3_o .mm7 (by decide) (by decide), hz2_o .mm7 (by decide) (by decide),
              hz1_o .mm7 (by decide) (by decide), hz0_other .mm7 (by decide) (by decide), hm7])
      fun z6 hz6_a hz6_o => ?_
    rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
    refine step_w5_sse_lane (k := k + 37)
      (hstep 37 (by omega) _ rfl) (by rw [Nat.add_assoc]; exact hstep 38 (by omega) _ rfl)
      (by rw [Nat.add_assoc]; exact hstep 39 (by omega) _ rfl) (by decide)
      (val := p.w6) (R := Word128At ptr p.w0 ⋆ Word128At (ptr + 16#64) p.w1 ⋆ Word128At (ptr + 32#64) p.w2 ⋆
        Word128At (ptr + 48#64) p.w3 ⋆ Word128At (ptr + 64#64) p.w4 ⋆ Word128At (ptr + 80#64) p.w5 ⋆
        Word128At (ptr + 112#64) p.w7 ⋆ Word128At (ptr + 128#64) p.w8 ⋆ F)
      (by dsimp only; rw [hget_rsi]; exact aligned16_add halign (by decide))
      (by dsimp only [F]; rw [hget_rsi, show (96 : Int64).toBitVec = 96#64 from rfl]; exact sep_mp (by sep_ac) hmem_p)
      (by rw [hz6_o .mm13 (by decide) (by decide), hz5_o .mm13 (by decide) (by decide),
              hz4_o .mm13 (by decide) (by decide), hz3_o .mm13 (by decide) (by decide),
              hz2_o .mm13 (by decide) (by decide), hz1_o .mm13 (by decide) (by decide), hz0_13])
      (by rw [hz6_o .mm8 (by decide) (by decide), hz5_o .mm8 (by decide) (by decide),
              hz4_o .mm8 (by decide) (by decide), hz3_o .mm8 (by decide) (by decide),
              hz2_o .mm8 (by decide) (by decide), hz1_o .mm8 (by decide) (by decide),
              hz0_other .mm8 (by decide) (by decide), hm8])
      fun z7 hz7_a hz7_o => ?_
    rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
    refine step_w5_sse_lane (k := k + 40)
      (hstep 40 (by omega) _ rfl) (by rw [Nat.add_assoc]; exact hstep 41 (by omega) _ rfl)
      (by rw [Nat.add_assoc]; exact hstep 42 (by omega) _ rfl) (by decide)
      (val := p.w7) (R := Word128At ptr p.w0 ⋆ Word128At (ptr + 16#64) p.w1 ⋆ Word128At (ptr + 32#64) p.w2 ⋆
        Word128At (ptr + 48#64) p.w3 ⋆ Word128At (ptr + 64#64) p.w4 ⋆ Word128At (ptr + 80#64) p.w5 ⋆
        Word128At (ptr + 96#64) p.w6 ⋆ Word128At (ptr + 128#64) p.w8 ⋆ F)
      (by dsimp only; rw [hget_rsi]; exact aligned16_add halign (by decide))
      (by dsimp only [F]; rw [hget_rsi, show (112 : Int64).toBitVec = 112#64 from rfl]; exact sep_mp (by sep_ac) hmem_p)
      (by rw [hz7_o .mm13 (by decide) (by decide), hz6_o .mm13 (by decide) (by decide),
              hz5_o .mm13 (by decide) (by decide), hz4_o .mm13 (by decide) (by decide),
              hz3_o .mm13 (by decide) (by decide), hz2_o .mm13 (by decide) (by decide),
              hz1_o .mm13 (by decide) (by decide), hz0_13])
      (by rw [hz7_o .mm9 (by decide) (by decide), hz6_o .mm9 (by decide) (by decide),
              hz5_o .mm9 (by decide) (by decide), hz4_o .mm9 (by decide) (by decide),
              hz3_o .mm9 (by decide) (by decide), hz2_o .mm9 (by decide) (by decide),
              hz1_o .mm9 (by decide) (by decide), hz0_other .mm9 (by decide) (by decide), hm9])
      fun z8 hz8_a hz8_o => ?_
    rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
    refine step_w5_sse_lane (k := k + 43)
      (hstep 43 (by omega) _ rfl) (by rw [Nat.add_assoc]; exact hstep 44 (by omega) _ rfl)
      (by rw [Nat.add_assoc]; exact hstep 45 (by omega) _ rfl) (by decide)
      (val := p.w8) (R := Word128At ptr p.w0 ⋆ Word128At (ptr + 16#64) p.w1 ⋆ Word128At (ptr + 32#64) p.w2 ⋆
        Word128At (ptr + 48#64) p.w3 ⋆ Word128At (ptr + 64#64) p.w4 ⋆ Word128At (ptr + 80#64) p.w5 ⋆
        Word128At (ptr + 96#64) p.w6 ⋆ Word128At (ptr + 112#64) p.w7 ⋆ F)
      (by dsimp only; rw [hget_rsi]; exact aligned16_add halign (by decide))
      (by dsimp only [F]; rw [hget_rsi, show (128 : Int64).toBitVec = 128#64 from rfl]; exact sep_mp (by sep_ac) hmem_p)
      (by rw [hz8_o .mm13 (by decide) (by decide), hz7_o .mm13 (by decide) (by decide),
              hz6_o .mm13 (by decide) (by decide), hz5_o .mm13 (by decide) (by decide),
              hz4_o .mm13 (by decide) (by decide), hz3_o .mm13 (by decide) (by decide),
              hz2_o .mm13 (by decide) (by decide), hz1_o .mm13 (by decide) (by decide), hz0_13])
      (by rw [hz8_o .mm10 (by decide) (by decide), hz7_o .mm10 (by decide) (by decide),
              hz6_o .mm10 (by decide) (by decide), hz5_o .mm10 (by decide) (by decide),
              hz4_o .mm10 (by decide) (by decide), hz3_o .mm10 (by decide) (by decide),
              hz2_o .mm10 (by decide) (by decide), hz1_o .mm10 (by decide) (by decide),
              hz0_other .mm10 (by decide) (by decide), hm10])
      fun z9 hz9_a hz9_o => ?_
    rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
    refine step_lea_disp (hstep 46 (by omega) _ rfl) ?_
    rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
    refine step_dec_r (hstep 47 (by omega) _ rfl) ?_
    intro st' hzf
    rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
    have hrax' : s.regs.get64 .rax - 1#64 = BitVec.ofNat 64 rest.length := by
      change s.regs.rax.toBitVec - 1#64 = _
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
      rw [hz9_o .mm2 (by decide) (by decide), hz8_o .mm2 (by decide) (by decide),
          hz7_o .mm2 (by decide) (by decide), hz6_o .mm2 (by decide) (by decide),
          hz5_o .mm2 (by decide) (by decide), hz4_o .mm2 (by decide) (by decide),
          hz3_o .mm2 (by decide) (by decide), hz2_o .mm2 (by decide) (by decide),
          hz1_a]; exact hb_acc _ _ (fun h => (hz_here h).1)
    have hf1 : z9.get (.xmm .mm3)  = if idx.toNat = k0 then p.w1 else a1 := by
      rw [hz9_o .mm3 (by decide) (by decide), hz8_o .mm3 (by decide) (by decide),
          hz7_o .mm3 (by decide) (by decide), hz6_o .mm3 (by decide) (by decide),
          hz5_o .mm3 (by decide) (by decide), hz4_o .mm3 (by decide) (by decide),
          hz3_o .mm3 (by decide) (by decide), hz2_a]; exact hb_acc _ _ (fun h => (hz_here h).2.1)
    have hf2 : z9.get (.xmm .mm4)  = if idx.toNat = k0 then p.w2 else a2 := by
      rw [hz9_o .mm4 (by decide) (by decide), hz8_o .mm4 (by decide) (by decide),
          hz7_o .mm4 (by decide) (by decide), hz6_o .mm4 (by decide) (by decide),
          hz5_o .mm4 (by decide) (by decide), hz4_o .mm4 (by decide) (by decide),
          hz3_a]; exact hb_acc _ _ (fun h => (hz_here h).2.2.1)
    have hf3 : z9.get (.xmm .mm5)  = if idx.toNat = k0 then p.w3 else a3 := by
      rw [hz9_o .mm5 (by decide) (by decide), hz8_o .mm5 (by decide) (by decide),
          hz7_o .mm5 (by decide) (by decide), hz6_o .mm5 (by decide) (by decide),
          hz5_o .mm5 (by decide) (by decide), hz4_a]; exact hb_acc _ _ (fun h => (hz_here h).2.2.2.1)
    have hf4 : z9.get (.xmm .mm6)  = if idx.toNat = k0 then p.w4 else a4 := by
      rw [hz9_o .mm6 (by decide) (by decide), hz8_o .mm6 (by decide) (by decide),
          hz7_o .mm6 (by decide) (by decide), hz6_o .mm6 (by decide) (by decide),
          hz5_a]; exact hb_acc _ _ (fun h => (hz_here h).2.2.2.2.1)
    have hf5 : z9.get (.xmm .mm7)  = if idx.toNat = k0 then p.w5 else a5 := by
      rw [hz9_o .mm7 (by decide) (by decide), hz8_o .mm7 (by decide) (by decide),
          hz7_o .mm7 (by decide) (by decide), hz6_a]; exact hb_acc _ _ (fun h => (hz_here h).2.2.2.2.2.1)
    have hf6 : z9.get (.xmm .mm8)  = if idx.toNat = k0 then p.w6 else a6 := by
      rw [hz9_o .mm8 (by decide) (by decide), hz8_o .mm8 (by decide) (by decide),
          hz7_a]; exact hb_acc _ _ (fun h => (hz_here h).2.2.2.2.2.2.1)
    have hf7 : z9.get (.xmm .mm9)  = if idx.toNat = k0 then p.w7 else a7 := by
      rw [hz9_o .mm9 (by decide) (by decide), hz8_a]; exact hb_acc _ _ (fun h => (hz_here h).2.2.2.2.2.2.2.1)
    have hf8 : z9.get (.xmm .mm10) = if idx.toNat = k0 then p.w8 else a8 := by
      rw [hz9_a]; exact hb_acc _ _ (fun h => (hz_here h).2.2.2.2.2.2.2.2)
    have hconst (r : RegMm)
        (h2 : r ≠ .mm2) (h3 : r ≠ .mm3) (h4 : r ≠ .mm4) (h5 : r ≠ .mm5) (h6 : r ≠ .mm6)
        (h7 : r ≠ .mm7) (h8 : r ≠ .mm8) (h9 : r ≠ .mm9) (h10 : r ≠ .mm10) (h12 : r ≠ .mm12) :
        z9.get (.xmm r) = z0.get (.xmm r) := by
      rw [hz9_o r h10 h12, hz8_o r h9 h12, hz7_o r h8 h12, hz6_o r h7 h12, hz5_o r h6 h12,
          hz4_o r h5 h12, hz3_o r h4 h12, hz2_o r h3 h12, hz1_o r h2 h12]
    cases rest with
    | nil =>
      refine step_jnz_fallthrough (hstep 48 (by omega) _ rfl) (by simpa using hzf') ?_
      rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
      refine hcont _ z9 st' rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [hf0]; exact by by_cases he : idx.toNat = k0 <;> simp [he]; omega
      · rw [hf1]; exact by by_cases he : idx.toNat = k0 <;> simp [he]; omega
      · rw [hf2]; exact by by_cases he : idx.toNat = k0 <;> simp [he]; omega
      · rw [hf3]; exact by by_cases he : idx.toNat = k0 <;> simp [he]; omega
      · rw [hf4]; exact by by_cases he : idx.toNat = k0 <;> simp [he]; omega
      · rw [hf5]; exact by by_cases he : idx.toNat = k0 <;> simp [he]; omega
      · rw [hf6]; exact by by_cases he : idx.toNat = k0 <;> simp [he]; omega
      · rw [hf7]; exact by by_cases he : idx.toNat = k0 <;> simp [he]; omega
      · rw [hf8]; exact by by_cases he : idx.toNat = k0 <;> simp [he]; omega
    | cons q qs =>
      refine step_jnz_taken (hstep 48 (by omega) _ rfl) (Kraken.label?_of_infix hk (i := 15) (by decide) rfl) (by simp [hzf']) ?_
      refine ih (k0 + 1) (ptr + 144#64)
        (if idx.toNat = k0 then p.w0 else a0) (if idx.toNat = k0 then p.w1 else a1)
        (if idx.toNat = k0 then p.w2 else a2) (if idx.toNat = k0 then p.w3 else a3)
        (if idx.toNat = k0 then p.w4 else a4) (if idx.toNat = k0 then p.w5 else a5)
        (if idx.toNat = k0 then p.w6 else a6) (if idx.toNat = k0 then p.w7 else a7)
        (if idx.toNat = k0 then p.w8 else a8) _ (JacAt ptr p ⋆ R)
        (by simp) (by simp at hbound ⊢; omega) (aligned16_add halign (by decide))
        (by dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]; exact hrax')
        (by dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]; rw [hrsi]; rfl)
        (by exact hrdi)
        (by rw [hconst .mm0 (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide),
                hz0_other .mm0 (by decide) (by decide), hm0])
        (by rw [hconst .mm1 (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide),
                hz0_other .mm1 (by decide) (by decide), hm1])
        (by rw [hconst .mm11 (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide), hz0_11])
        hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8
        (fun hr => by
          have hne : idx.toNat ≠ k0 := by omega
          have hz := hzero ⟨by omega, by simp at hr ⊢; omega⟩
          simp [hne, hz])
        (by dsimp only; rw [JacTableAt] at hmem; exact sep_mp (by sep_ac) hmem)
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

theorem select_w5_nohw_core {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : AsmD.select_w5_nohw.IsInfixAt prog k)
    {lone ra : Int64} (hlone : prog.toExecutable.labels.label? ".LOne" = some lone)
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
    Eventually (step1 prog.toExecutable)
      (fun st => st.pc = ra ∧
        st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧
        st.data.df = false ∧
        SysV.SavedRegs t st.data ∧
        st.data.dmem =⋆ Owned 8 t.regs.rsp.toBitVec ⋆
          (Reserve 0 t.regs.rsp.toBitVec ⋆ (JacAt t.regs.rdi.toBitVec res ⋆ R_write)))
      ⟨t, prog.toExecutable.addrOf k⟩ := by
  let idx32 : BitVec 32 := t.regs.rdx.toBitVec.take 32
  let dst := t.regs.rdi.toBitVec
  let res := select1 .zero tbl idx32.toNat
  have hstep := fun (i : Nat) (hi : i < 60) d (hd : AsmD.select_w5_nohw[i] = d) =>
    List.IsInfixAt.getElem?_eq hk (by rw [w5_nohw_len]; exact hi) hd
  have hm_one : t.dmem =⋆ LOne128At lone.toBitVec ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ Reserve 0 t.regs.rsp.toBitVec ⋆ R_one) :=
    sep_mp (by sep_ac) (sep_lift_right (fun _ h => sep_lift_right hp_one (sep_mp (sep_comm _ _) h)) (sep_mp (sep_comm _ _) hmem))
  have hm_tbl : t.dmem =⋆ JacTableAt t.regs.rsi.toBitVec tbl ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ Reserve 0 t.regs.rsp.toBitVec ⋆ R_tbl) :=
    sep_mp (by sep_ac) (sep_lift_right (fun _ h => sep_lift_right hp_tbl (sep_mp (sep_comm _ _) h)) (sep_mp (sep_comm _ _) hmem))
  have hm_w : t.dmem =⋆
      Word128At dst old.w0 ⋆ Word128At (dst + 16#64) old.w1 ⋆ Word128At (dst + 32#64) old.w2 ⋆
      Word128At (dst + 48#64) old.w3 ⋆ Word128At (dst + 64#64) old.w4 ⋆ Word128At (dst + 80#64) old.w5 ⋆
      Word128At (dst + 96#64) old.w6 ⋆ Word128At (dst + 112#64) old.w7 ⋆ Word128At (dst + 128#64) old.w8 ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ Reserve 0 t.regs.rsp.toBitVec ⋆ R_write) := by
    have h1 := sep_lift_right (fun _ h => sep_lift_right hp_write (sep_mp (sep_comm _ _) h)) (sep_mp (sep_comm _ _) hmem)
    rw [jacAt_eq_w128x9] at h1
    exact sep_mp (by sep_ac) h1
  refine step_label (hstep 0 (by omega) _ rfl) ?_
  refine step_movdqa_r_rip (hstep 1 (by omega) _ rfl) hlone hlone_align (val := broadcast4 1#32) hm_one ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_movd_r32_xmm (hstep 2 (by omega) _ rfl) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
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
  refine abstract_zmms fun zb hzb => ?_
  have hzb0 : zb.get (.xmm .mm0) = broadcast4 1#32 := by
    rw [hzb, get_xmm_setLegacy_ne _ (by decide), get_xmm_setLegacy_ne _ (by decide),
        get_xmm_setLegacy_ne _ (by decide), get_xmm_setLegacy_ne _ (by decide),
        get_xmm_setLegacy_ne _ (by decide), hza0]
  have hzb1 : zb.get (.xmm .mm1) = idx32.zeroExtend 128 := by
    rw [hzb, get_xmm_setLegacy_ne _ (by decide), get_xmm_setLegacy_ne _ (by decide),
        get_xmm_setLegacy_ne _ (by decide), get_xmm_setLegacy_ne _ (by decide),
        get_xmm_setLegacy_ne _ (by decide), hza1]
  have hzb2 : zb.get (.xmm .mm2) = 0#128 := by
    rw [hzb, get_xmm_setLegacy_ne _ (by decide), get_xmm_setLegacy_ne _ (by decide),
        get_xmm_setLegacy_ne _ (by decide), get_xmm_setLegacy_ne _ (by decide), get_xmm_setLegacy_self]
  have hzb3 : zb.get (.xmm .mm3) = 0#128 := by
    rw [hzb, get_xmm_setLegacy_ne _ (by decide), get_xmm_setLegacy_ne _ (by decide),
        get_xmm_setLegacy_ne _ (by decide), get_xmm_setLegacy_self]
  have hzb4 : zb.get (.xmm .mm4) = 0#128 := by
    rw [hzb, get_xmm_setLegacy_ne _ (by decide), get_xmm_setLegacy_ne _ (by decide), get_xmm_setLegacy_self]
  have hzb5 : zb.get (.xmm .mm5) = 0#128 := by
    rw [hzb, get_xmm_setLegacy_ne _ (by decide), get_xmm_setLegacy_self]
  have hzb6 : zb.get (.xmm .mm6) = 0#128 := by
    rw [hzb, get_xmm_setLegacy_self]
  clear hzb
  refine step_pxor_self (hstep 8 (by omega) _ rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_pxor_self (hstep 9 (by omega) _ rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_pxor_self (hstep 10 (by omega) _ rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_pxor_self (hstep 11 (by omega) _ rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine abstract_zmms fun zc hzc => ?_
  have hzc_o (r : RegMm) (h7 : r ≠ .mm7) (h8 : r ≠ .mm8) (h9 : r ≠ .mm9) (h10 : r ≠ .mm10) :
      zc.get (.xmm r) = zb.get (.xmm r) := by
    rw [hzc, get_xmm_setLegacy_ne _ h10.symm, get_xmm_setLegacy_ne _ h9.symm,
        get_xmm_setLegacy_ne _ h8.symm, get_xmm_setLegacy_ne _ h7.symm]
  have hzc7 : zc.get (.xmm .mm7) = 0#128 := by
    rw [hzc, get_xmm_setLegacy_ne _ (by decide), get_xmm_setLegacy_ne _ (by decide),
        get_xmm_setLegacy_ne _ (by decide), get_xmm_setLegacy_self]
  have hzc8 : zc.get (.xmm .mm8) = 0#128 := by
    rw [hzc, get_xmm_setLegacy_ne _ (by decide), get_xmm_setLegacy_ne _ (by decide), get_xmm_setLegacy_self]
  have hzc9 : zc.get (.xmm .mm9) = 0#128 := by
    rw [hzc, get_xmm_setLegacy_ne _ (by decide), get_xmm_setLegacy_self]
  have hzc10 : zc.get (.xmm .mm10) = 0#128 := by
    rw [hzc, get_xmm_setLegacy_self]
  clear hzc
  refine step_movdqa_rr (hstep 12 (by omega) _ rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_pshufd_ri (hstep 13 (by omega) _ rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine abstract_zmms fun zd hzd => ?_
  have hzd_o (r : RegMm) (h1 : r ≠ .mm1) (h11 : r ≠ .mm11) : zd.get (.xmm r) = zc.get (.xmm r) := by
    rw [hzd, get_xmm_setLegacy_ne _ h1.symm, get_xmm_setLegacy_ne _ h11.symm]
  have hzd1 : zd.get (.xmm .mm1) = broadcast4 idx32 := by
    rw [hzd, get_xmm_setLegacy_self, get_xmm_setLegacy_ne _ (by decide),
        hzc_o .mm1 (by decide) (by decide) (by decide) (by decide), hzb1]
    exact pshufd_0_zeroExtend idx32
  have hzd11 : zd.get (.xmm .mm11) = broadcast4 (BitVec.ofNat 32 1) := by
    rw [hzd, get_xmm_setLegacy_ne _ (by decide), get_xmm_setLegacy_self,
        hzc_o .mm0 (by decide) (by decide) (by decide) (by decide), hzb0]
  clear hzd
  refine step_mov_ri (hstep 14 (by omega) _ rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine w5_nohw_loop_step hk tbl 1 t.regs.rsi.toBitVec
    0#128 0#128 0#128 0#128 0#128 0#128 0#128 0#128 0#128 _ _
    (by omega) (by omega) htbl_align (by rw [hlen]; rfl) rfl rfl
    (by rw [hzd_o .mm0 (by decide) (by decide), hzc_o .mm0 (by decide) (by decide) (by decide) (by decide), hzb0])
    hzd1 hzd11
    (by rw [hzd_o .mm2 (by decide) (by decide), hzc_o .mm2 (by decide) (by decide) (by decide) (by decide), hzb2])
    (by rw [hzd_o .mm3 (by decide) (by decide), hzc_o .mm3 (by decide) (by decide) (by decide) (by decide), hzb3])
    (by rw [hzd_o .mm4 (by decide) (by decide), hzc_o .mm4 (by decide) (by decide) (by decide) (by decide), hzb4])
    (by rw [hzd_o .mm5 (by decide) (by decide), hzc_o .mm5 (by decide) (by decide) (by decide) (by decide), hzb5])
    (by rw [hzd_o .mm6 (by decide) (by decide), hzc_o .mm6 (by decide) (by decide) (by decide) (by decide), hzb6])
    (by rw [hzd_o .mm7 (by decide) (by decide), hzc7])
    (by rw [hzd_o .mm8 (by decide) (by decide), hzc8])
    (by rw [hzd_o .mm9 (by decide) (by decide), hzc9])
    (by rw [hzd_o .mm10 (by decide) (by decide), hzc10])
    (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (by exact hm_tbl) ?_
  intro g z st' hrsp hrdi hrbx hrbp hr12 hr13 hr14 hr15
    hz2 hz3 hz4 hz5 hz6 hz7 hz8 hz9 hz10
  dsimp only [Reg64s.set64] at hrsp hrdi hrbx hrbp hr12 hr13 hr14 hr15
  have ⟨hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8⟩ := jac_zero_ws
  have hsel (f : RawJacobianPoint → BitVec 128) (hf0 : f .zero = 0#128) :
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
  rw [hsel _ hw6] at hz8; rw [hsel _ hw7] at hz9; rw [hsel _ hw8] at hz10
  have hdi_bv : g.get64 .rdi = dst := congrArg UInt64.toBitVec hrdi
  let F := RetCell ra t.regs.rsp.toBitVec ⋆ Reserve 0 t.regs.rsp.toBitVec ⋆ R_write
  refine step_movdqu_mr (hstep 49 (by omega) _ rfl) (old := old.w0)
    (R := Word128At (dst + 16#64) old.w1 ⋆ Word128At (dst + 32#64) old.w2 ⋆
      Word128At (dst + 48#64) old.w3 ⋆ Word128At (dst + 64#64) old.w4 ⋆ Word128At (dst + 80#64) old.w5 ⋆
      Word128At (dst + 96#64) old.w6 ⋆ Word128At (dst + 112#64) old.w7 ⋆ Word128At (dst + 128#64) old.w8 ⋆ F)
    (by dsimp only [F]; rw [hdi_bv, show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]
        exact sep_mp (by sep_ac) hm_w) fun m0 hm0 => ?_
  rw [hdi_bv, show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero, hz2] at hm0
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_movdqu_mr (hstep 50 (by omega) _ rfl) (old := old.w1)
    (R := Word128At dst res.w0 ⋆ Word128At (dst + 32#64) old.w2 ⋆
      Word128At (dst + 48#64) old.w3 ⋆ Word128At (dst + 64#64) old.w4 ⋆ Word128At (dst + 80#64) old.w5 ⋆
      Word128At (dst + 96#64) old.w6 ⋆ Word128At (dst + 112#64) old.w7 ⋆ Word128At (dst + 128#64) old.w8 ⋆ F)
    (by rw [hdi_bv, show (16 : Int64).toBitVec = 16#64 from rfl]; exact sep_mp (by sep_ac) hm0) fun m1 hm1 => ?_
  rw [hdi_bv, show (16 : Int64).toBitVec = 16#64 from rfl, hz3] at hm1; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_movdqu_mr (hstep 51 (by omega) _ rfl) (old := old.w2)
    (R := Word128At dst res.w0 ⋆ Word128At (dst + 16#64) res.w1 ⋆
      Word128At (dst + 48#64) old.w3 ⋆ Word128At (dst + 64#64) old.w4 ⋆ Word128At (dst + 80#64) old.w5 ⋆
      Word128At (dst + 96#64) old.w6 ⋆ Word128At (dst + 112#64) old.w7 ⋆ Word128At (dst + 128#64) old.w8 ⋆ F)
    (by rw [hdi_bv, show (32 : Int64).toBitVec = 32#64 from rfl]; exact sep_mp (by sep_ac) hm1) fun m2 hm2 => ?_
  rw [hdi_bv, show (32 : Int64).toBitVec = 32#64 from rfl, hz4] at hm2; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_movdqu_mr (hstep 52 (by omega) _ rfl) (old := old.w3)
    (R := Word128At dst res.w0 ⋆ Word128At (dst + 16#64) res.w1 ⋆ Word128At (dst + 32#64) res.w2 ⋆
      Word128At (dst + 64#64) old.w4 ⋆ Word128At (dst + 80#64) old.w5 ⋆
      Word128At (dst + 96#64) old.w6 ⋆ Word128At (dst + 112#64) old.w7 ⋆ Word128At (dst + 128#64) old.w8 ⋆ F)
    (by rw [hdi_bv, show (48 : Int64).toBitVec = 48#64 from rfl]; exact sep_mp (by sep_ac) hm2) fun m3 hm3 => ?_
  rw [hdi_bv, show (48 : Int64).toBitVec = 48#64 from rfl, hz5] at hm3; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_movdqu_mr (hstep 53 (by omega) _ rfl) (old := old.w4)
    (R := Word128At dst res.w0 ⋆ Word128At (dst + 16#64) res.w1 ⋆ Word128At (dst + 32#64) res.w2 ⋆
      Word128At (dst + 48#64) res.w3 ⋆ Word128At (dst + 80#64) old.w5 ⋆
      Word128At (dst + 96#64) old.w6 ⋆ Word128At (dst + 112#64) old.w7 ⋆ Word128At (dst + 128#64) old.w8 ⋆ F)
    (by rw [hdi_bv, show (64 : Int64).toBitVec = 64#64 from rfl]; exact sep_mp (by sep_ac) hm3) fun m4 hm4 => ?_
  rw [hdi_bv, show (64 : Int64).toBitVec = 64#64 from rfl, hz6] at hm4; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_movdqu_mr (hstep 54 (by omega) _ rfl) (old := old.w5)
    (R := Word128At dst res.w0 ⋆ Word128At (dst + 16#64) res.w1 ⋆ Word128At (dst + 32#64) res.w2 ⋆
      Word128At (dst + 48#64) res.w3 ⋆ Word128At (dst + 64#64) res.w4 ⋆
      Word128At (dst + 96#64) old.w6 ⋆ Word128At (dst + 112#64) old.w7 ⋆ Word128At (dst + 128#64) old.w8 ⋆ F)
    (by rw [hdi_bv, show (80 : Int64).toBitVec = 80#64 from rfl]; exact sep_mp (by sep_ac) hm4) fun m5 hm5 => ?_
  rw [hdi_bv, show (80 : Int64).toBitVec = 80#64 from rfl, hz7] at hm5; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_movdqu_mr (hstep 55 (by omega) _ rfl) (old := old.w6)
    (R := Word128At dst res.w0 ⋆ Word128At (dst + 16#64) res.w1 ⋆ Word128At (dst + 32#64) res.w2 ⋆
      Word128At (dst + 48#64) res.w3 ⋆ Word128At (dst + 64#64) res.w4 ⋆ Word128At (dst + 80#64) res.w5 ⋆
      Word128At (dst + 112#64) old.w7 ⋆ Word128At (dst + 128#64) old.w8 ⋆ F)
    (by rw [hdi_bv, show (96 : Int64).toBitVec = 96#64 from rfl]; exact sep_mp (by sep_ac) hm5) fun m6 hm6 => ?_
  rw [hdi_bv, show (96 : Int64).toBitVec = 96#64 from rfl, hz8] at hm6; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_movdqu_mr (hstep 56 (by omega) _ rfl) (old := old.w7)
    (R := Word128At dst res.w0 ⋆ Word128At (dst + 16#64) res.w1 ⋆ Word128At (dst + 32#64) res.w2 ⋆
      Word128At (dst + 48#64) res.w3 ⋆ Word128At (dst + 64#64) res.w4 ⋆ Word128At (dst + 80#64) res.w5 ⋆
      Word128At (dst + 96#64) res.w6 ⋆ Word128At (dst + 128#64) old.w8 ⋆ F)
    (by rw [hdi_bv, show (112 : Int64).toBitVec = 112#64 from rfl]; exact sep_mp (by sep_ac) hm6) fun m7 hm7 => ?_
  rw [hdi_bv, show (112 : Int64).toBitVec = 112#64 from rfl, hz9] at hm7; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_movdqu_mr (hstep 57 (by omega) _ rfl) (old := old.w8)
    (R := Word128At dst res.w0 ⋆ Word128At (dst + 16#64) res.w1 ⋆ Word128At (dst + 32#64) res.w2 ⋆
      Word128At (dst + 48#64) res.w3 ⋆ Word128At (dst + 64#64) res.w4 ⋆ Word128At (dst + 80#64) res.w5 ⋆
      Word128At (dst + 96#64) res.w6 ⋆ Word128At (dst + 112#64) res.w7 ⋆ F)
    (by rw [hdi_bv, show (128 : Int64).toBitVec = 128#64 from rfl]; exact sep_mp (by sep_ac) hm7) fun m8 hm8 => ?_
  rw [hdi_bv, show (128 : Int64).toBitVec = 128#64 from rfl, hz10] at hm8; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hfold : m8 =⋆ RetCell ra g.rsp.toBitVec ⋆
      (Reserve 0 t.regs.rsp.toBitVec ⋆ (JacAt dst res ⋆ R_write)) := by
    rw [hrsp, jacAt_eq_w128x9]
    dsimp only [F] at hm8
    exact sep_mp (by sep_ac) hm8
  refine step_ret (hstep 58 (by omega) _ rfl) (ra := ra) hfold ?_
  have hret_own : m8 =⋆ Owned 8 t.regs.rsp.toBitVec ⋆
      (Reserve 0 t.regs.rsp.toBitVec ⋆ (JacAt dst res ⋆ R_write)) := by
    rw [hrsp] at hfold
    rcases hfold with ⟨m1, m2, hu, hd, hm1, hm2⟩
    exact ⟨m1, m2, hu, hd, ⟨Int.toBytes 8 ra.toBitVec.toInt, Int.toBytes_length 8 _, hm1⟩, hm2⟩
  exact ⟨rfl,
    by dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]; rw [hrsp],
    hdf, ⟨hrbx, hrbp, hr12, hr13, hr14, hr15⟩, hret_own⟩

theorem ecp_nistz384_select_w5_nohw_spec {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : AsmD.select_w5_nohw.IsInfixAt prog k)
    (tbl : List RawJacobianPoint) (old : RawJacobianPoint) (lone ra : Int64)
    (R : DataMem → Prop)
    (hlone : prog.toExecutable.labels.label? ".LOne" = some lone)
    (hlone_align : lone.toBitVec.toNat % 16 = 0) :
    CallSpec prog "ecp_nistz384_select_w5_nohw" ra
      (fun t => tbl.length = 16 ∧ t.regs.rsi.toBitVec.toNat % 16 = 0 ∧
        SysV.Call 0 (LOne128At lone.toBitVec ⋆
          JacTableAt t.regs.rsi.toBitVec tbl ⋆ JacAt t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st =>
        let idx := (t.regs.rdx.toBitVec.take 32).toNat
        SysV.Ret 0 (LOne128At lone.toBitVec ⋆
          JacTableAt t.regs.rsi.toBitVec tbl ⋆
          JacAt t.regs.rdi.toBitVec (select1 .zero tbl idx) ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix hk (by decide) rfl) := by
  refine Kraken.CallSpec.of_infix hk (by decide) rfl ?_
  rintro t ⟨hlen, htbl_align, -, hdf, hmem⟩
  refine eventually_weaken _ _ _ _ ?_
    (select_w5_nohw_core hk hlone hlone_align hlen htbl_align hdf hmem
      (R_one := JacTableAt t.regs.rsi.toBitVec tbl ⋆ JacAt t.regs.rdi.toBitVec old ⋆ R)
      (R_tbl := LOne128At lone.toBitVec ⋆ JacAt t.regs.rdi.toBitVec old ⋆ R)
      (R_write := LOne128At lone.toBitVec ⋆ JacTableAt t.regs.rsi.toBitVec tbl ⋆ R)
      (fun _ h => sep_mp (by sep_ac) h)
      (fun _ h => sep_mp (by sep_ac) h)
      (fun _ h => sep_mp (by sep_ac) h))
  rintro st ⟨hpc, hrsp, hdf', hsaved, hm⟩
  exact ⟨hpc, hrsp, hdf', hsaved, sep_mp (by sep_ac) hm⟩

private theorem w5_avx2_len : AsmD.select_w5_avx2.length = 49 := rfl

private theorem w5_avx2_loop_step {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : AsmD.select_w5_avx2.IsInfixAt prog k)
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
        Eventually (step1 prog.toExecutable) post
          ⟨{ s with regs := g, zmms := z, status := st' }, prog.toExecutable.addrOf (k + 41)⟩) →
      Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf (k + 13)⟩ := by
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
        exact sep_mp (by sep_ac) hmem
      have hget_rsi : s.regs.get64 .rsi = ptr := hrsi
      have hstep := fun (i : Nat) (hi : i < 49) d (hd : AsmD.select_w5_avx2[i] = d) =>
        List.IsInfixAt.getElem?_eq hk (by rw [w5_avx2_len]; exact hi) hd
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
      refine step_label (hstep 13 (by omega) _ rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
      refine step_vpcmpeqd_rrr (hstep 14 (by omega) _ rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
      refine step_vpcmpeqd_rrr (hstep 15 (by omega) _ rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
      refine step_vpaddd_rrr (hstep 16 (by omega) _ rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
      refine step_vpaddd_rrr (hstep 17 (by omega) _ rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
      refine abstract_zmms fun z0 hz0 => ?_
      have hz0_8 : z0.get (.ymm .mm8) = m8v := by
        rw [hz0, get_ymm_set_ymm_ne _ (by decide), get_ymm_set_ymm_ne _ (by decide),
            get_ymm_set_ymm_ne _ (by decide), get_ymm_set_self, hm7, hm1,
            vpcmpeqd_broadcast8, bv32_beq_ofNat (by omega)]
      have hz0_8x : z0.get (.xmm .mm8) = m8_128 := by
        rw [hz0, get_xmm_set_ymm_ne _ (by decide), get_xmm_set_ymm_ne _ (by decide),
            get_xmm_set_ymm_ne _ (by decide), get_xmm_set_ymm_self, hm7, hm1,
            vpcmpeqd_broadcast8, bv32_beq_ofNat (by omega)]
        exact hm8_take
      have hz0_10 : z0.get (.ymm .mm10) = m10v := by
        rw [hz0, get_ymm_set_ymm_ne _ (by decide), get_ymm_set_ymm_ne _ (by decide),
            get_ymm_set_self, get_ymm_set_ymm_ne _ (by decide), get_ymm_set_ymm_ne _ (by decide),
            hm9, hm1, vpcmpeqd_broadcast8, bv32_beq_ofNat (by omega)]
      have hz0_10x : z0.get (.xmm .mm10) = m10_128 := by
        rw [hz0, get_xmm_set_ymm_ne _ (by decide), get_xmm_set_ymm_ne _ (by decide),
            get_xmm_set_ymm_self, get_ymm_set_ymm_ne _ (by decide), get_ymm_set_ymm_ne _ (by decide),
            hm9, hm1, vpcmpeqd_broadcast8, bv32_beq_ofNat (by omega)]
        exact hm10_take
      have hz0_7 : z0.get (.ymm .mm7) = broadcast8 (BitVec.ofNat 32 (k0 + 2)) := by
        rw [hz0, get_ymm_set_ymm_ne _ (by decide), get_ymm_set_self,
            get_ymm_set_ymm_ne _ (by decide), get_ymm_set_ymm_ne _ (by decide),
            get_ymm_set_ymm_ne _ (by decide), get_ymm_set_ymm_ne _ (by decide),
            hm7, hm0, vpaddd_broadcast8, bv32_ofNat_add_two]
      have hz0_9 : z0.get (.ymm .mm9) = broadcast8 (BitVec.ofNat 32 (k0 + 2 + 1)) := by
        rw [hz0, get_ymm_set_self,
            get_ymm_set_ymm_ne _ (by decide), get_ymm_set_ymm_ne _ (by decide),
            get_ymm_set_ymm_ne _ (by decide), get_ymm_set_ymm_ne _ (by decide),
            get_ymm_set_ymm_ne _ (by decide), get_ymm_set_ymm_ne _ (by decide),
            hm9, hm0, vpaddd_broadcast8, bv32_ofNat_add_two, show k0 + 1 + 2 = k0 + 2 + 1 by omega]
      have hz0_oy (r : RegMm) (h7 : r ≠ .mm7) (h8 : r ≠ .mm8) (h9 : r ≠ .mm9) (h10 : r ≠ .mm10) :
          z0.get (.ymm r) = s.zmms.get (.ymm r) := by
        rw [hz0, get_ymm_set_ymm_ne _ h9.symm, get_ymm_set_ymm_ne _ h7.symm,
            get_ymm_set_ymm_ne _ h10.symm, get_ymm_set_ymm_ne _ h8.symm]
      have hz0_6x : z0.get (.xmm .mm6) = a4 := by
        rw [hz0, get_xmm_set_ymm_ne _ (by decide), get_xmm_set_ymm_ne _ (by decide),
            get_xmm_set_ymm_ne _ (by decide), get_xmm_set_ymm_ne _ (by decide), hm6]
      clear hz0
      let F := JacTableAt (ptr + 288#64) rest ⋆ R
      refine step_w5_avx2_lane256 (k := k + 18)
        (hstep 18 (by omega) _ rfl) (by rw [Nat.add_assoc]; exact hstep 19 (by omega) _ rfl) (by decide)
        (val := p.y0) (R := Word256At (ptr + 32#64) p.y1 ⋆ Word256At (ptr + 64#64) p.y2 ⋆
          Word256At (ptr + 96#64) p.y3 ⋆ Word128At (ptr + 128#64) p.w8 ⋆
          Word256At (ptr + 144#64) q.y0 ⋆ Word256At (ptr + 176#64) q.y1 ⋆
          Word256At (ptr + 208#64) q.y2 ⋆ Word256At (ptr + 240#64) q.y3 ⋆
          Word128At (ptr + 272#64) q.w8 ⋆ F)
        (by dsimp only [F]; rw [hget_rsi, show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]
            exact sep_mp (by sep_ac) hmem_pq)
        hz0_8 (by rw [hz0_oy .mm2 (by decide) (by decide) (by decide) (by decide), hm2])
        fun z1 hz1_a hz1_y hz1_x => ?_
      rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
      refine step_w5_avx2_lane256 (k := k + 20)
        (hstep 20 (by omega) _ rfl) (by rw [Nat.add_assoc]; exact hstep 21 (by omega) _ rfl) (by decide)
        (val := p.y1) (R := Word256At ptr p.y0 ⋆ Word256At (ptr + 64#64) p.y2 ⋆
          Word256At (ptr + 96#64) p.y3 ⋆ Word128At (ptr + 128#64) p.w8 ⋆
          Word256At (ptr + 144#64) q.y0 ⋆ Word256At (ptr + 176#64) q.y1 ⋆
          Word256At (ptr + 208#64) q.y2 ⋆ Word256At (ptr + 240#64) q.y3 ⋆
          Word128At (ptr + 272#64) q.w8 ⋆ F)
        (by dsimp only [F]; rw [hget_rsi, show (32 : Int64).toBitVec = 32#64 from rfl]; exact sep_mp (by sep_ac) hmem_pq)
        (by rw [hz1_y .mm8 (by decide) (by decide), hz0_8])
        (by rw [hz1_y .mm3 (by decide) (by decide), hz0_oy .mm3 (by decide) (by decide) (by decide) (by decide), hm3])
        fun z2 hz2_a hz2_y hz2_x => ?_
      rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
      refine step_w5_avx2_lane256 (k := k + 22)
        (hstep 22 (by omega) _ rfl) (by rw [Nat.add_assoc]; exact hstep 23 (by omega) _ rfl) (by decide)
        (val := p.y2) (R := Word256At ptr p.y0 ⋆ Word256At (ptr + 32#64) p.y1 ⋆
          Word256At (ptr + 96#64) p.y3 ⋆ Word128At (ptr + 128#64) p.w8 ⋆
          Word256At (ptr + 144#64) q.y0 ⋆ Word256At (ptr + 176#64) q.y1 ⋆
          Word256At (ptr + 208#64) q.y2 ⋆ Word256At (ptr + 240#64) q.y3 ⋆
          Word128At (ptr + 272#64) q.w8 ⋆ F)
        (by dsimp only [F]; rw [hget_rsi, show (64 : Int64).toBitVec = 64#64 from rfl]; exact sep_mp (by sep_ac) hmem_pq)
        (by rw [hz2_y .mm8 (by decide) (by decide), hz1_y .mm8 (by decide) (by decide), hz0_8])
        (by rw [hz2_y .mm4 (by decide) (by decide), hz1_y .mm4 (by decide) (by decide),
                hz0_oy .mm4 (by decide) (by decide) (by decide) (by decide), hm4])
        fun z3 hz3_a hz3_y hz3_x => ?_
      rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
      refine step_w5_avx2_lane256 (k := k + 24)
        (hstep 24 (by omega) _ rfl) (by rw [Nat.add_assoc]; exact hstep 25 (by omega) _ rfl) (by decide)
        (val := p.y3) (R := Word256At ptr p.y0 ⋆ Word256At (ptr + 32#64) p.y1 ⋆
          Word256At (ptr + 64#64) p.y2 ⋆ Word128At (ptr + 128#64) p.w8 ⋆
          Word256At (ptr + 144#64) q.y0 ⋆ Word256At (ptr + 176#64) q.y1 ⋆
          Word256At (ptr + 208#64) q.y2 ⋆ Word256At (ptr + 240#64) q.y3 ⋆
          Word128At (ptr + 272#64) q.w8 ⋆ F)
        (by dsimp only [F]; rw [hget_rsi, show (96 : Int64).toBitVec = 96#64 from rfl]; exact sep_mp (by sep_ac) hmem_pq)
        (by rw [hz3_y .mm8 (by decide) (by decide), hz2_y .mm8 (by decide) (by decide),
                hz1_y .mm8 (by decide) (by decide), hz0_8])
        (by rw [hz3_y .mm5 (by decide) (by decide), hz2_y .mm5 (by decide) (by decide),
                hz1_y .mm5 (by decide) (by decide), hz0_oy .mm5 (by decide) (by decide) (by decide) (by decide), hm5])
        fun z4 hz4_a hz4_y hz4_x => ?_
      rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
      refine step_w5_avx2_lane128 (k := k + 26)
        (hstep 26 (by omega) _ rfl) (by rw [Nat.add_assoc]; exact hstep 27 (by omega) _ rfl)
        (val := p.w8) (R := Word256At ptr p.y0 ⋆ Word256At (ptr + 32#64) p.y1 ⋆
          Word256At (ptr + 64#64) p.y2 ⋆ Word256At (ptr + 96#64) p.y3 ⋆
          Word256At (ptr + 144#64) q.y0 ⋆ Word256At (ptr + 176#64) q.y1 ⋆
          Word256At (ptr + 208#64) q.y2 ⋆ Word256At (ptr + 240#64) q.y3 ⋆
          Word128At (ptr + 272#64) q.w8 ⋆ F)
        (by dsimp only [F]; rw [hget_rsi, show (128 : Int64).toBitVec = 128#64 from rfl]; exact sep_mp (by sep_ac) hmem_pq)
        (by rw [hz4_x .mm8 (by decide) (by decide), hz3_x .mm8 (by decide) (by decide),
                hz2_x .mm8 (by decide) (by decide), hz1_x .mm8 (by decide) (by decide), hz0_8x])
        (by rw [hz4_x .mm6 (by decide) (by decide), hz3_x .mm6 (by decide) (by decide),
                hz2_x .mm6 (by decide) (by decide), hz1_x .mm6 (by decide) (by decide), hz0_6x])
        fun z5 hz5_a hz5_y hz5_x => ?_
      rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
      have hz5_10 : z5.get (.ymm .mm10) = m10v := by
        rw [hz5_y .mm10 (by decide) (by decide), hz4_y .mm10 (by decide) (by decide),
            hz3_y .mm10 (by decide) (by decide), hz2_y .mm10 (by decide) (by decide),
            hz1_y .mm10 (by decide) (by decide), hz0_10]
      refine step_w5_avx2_lane256 (k := k + 28)
        (hstep 28 (by omega) _ rfl) (by rw [Nat.add_assoc]; exact hstep 29 (by omega) _ rfl) (by decide)
        (val := q.y0) (R := Word256At ptr p.y0 ⋆ Word256At (ptr + 32#64) p.y1 ⋆
          Word256At (ptr + 64#64) p.y2 ⋆ Word256At (ptr + 96#64) p.y3 ⋆
          Word128At (ptr + 128#64) p.w8 ⋆ Word256At (ptr + 176#64) q.y1 ⋆
          Word256At (ptr + 208#64) q.y2 ⋆ Word256At (ptr + 240#64) q.y3 ⋆
          Word128At (ptr + 272#64) q.w8 ⋆ F)
        (by dsimp only [F]; rw [hget_rsi, show (144 : Int64).toBitVec = 144#64 from rfl]; exact sep_mp (by sep_ac) hmem_pq)
        hz5_10
        (by rw [hz5_y .mm2 (by decide) (by decide), hz4_y .mm2 (by decide) (by decide),
                hz3_y .mm2 (by decide) (by decide), hz2_y .mm2 (by decide) (by decide), hz1_a])
        fun z6 hz6_a hz6_y hz6_x => ?_
      rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
      refine step_w5_avx2_lane256 (k := k + 30)
        (hstep 30 (by omega) _ rfl) (by rw [Nat.add_assoc]; exact hstep 31 (by omega) _ rfl) (by decide)
        (val := q.y1) (R := Word256At ptr p.y0 ⋆ Word256At (ptr + 32#64) p.y1 ⋆
          Word256At (ptr + 64#64) p.y2 ⋆ Word256At (ptr + 96#64) p.y3 ⋆
          Word128At (ptr + 128#64) p.w8 ⋆ Word256At (ptr + 144#64) q.y0 ⋆
          Word256At (ptr + 208#64) q.y2 ⋆ Word256At (ptr + 240#64) q.y3 ⋆
          Word128At (ptr + 272#64) q.w8 ⋆ F)
        (by dsimp only [F]; rw [hget_rsi, show (176 : Int64).toBitVec = 176#64 from rfl]; exact sep_mp (by sep_ac) hmem_pq)
        (by rw [hz6_y .mm10 (by decide) (by decide), hz5_10])
        (by rw [hz6_y .mm3 (by decide) (by decide), hz5_y .mm3 (by decide) (by decide),
                hz4_y .mm3 (by decide) (by decide), hz3_y .mm3 (by decide) (by decide), hz2_a])
        fun z7 hz7_a hz7_y hz7_x => ?_
      rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
      refine step_w5_avx2_lane256 (k := k + 32)
        (hstep 32 (by omega) _ rfl) (by rw [Nat.add_assoc]; exact hstep 33 (by omega) _ rfl) (by decide)
        (val := q.y2) (R := Word256At ptr p.y0 ⋆ Word256At (ptr + 32#64) p.y1 ⋆
          Word256At (ptr + 64#64) p.y2 ⋆ Word256At (ptr + 96#64) p.y3 ⋆
          Word128At (ptr + 128#64) p.w8 ⋆ Word256At (ptr + 144#64) q.y0 ⋆
          Word256At (ptr + 176#64) q.y1 ⋆ Word256At (ptr + 240#64) q.y3 ⋆
          Word128At (ptr + 272#64) q.w8 ⋆ F)
        (by dsimp only [F]; rw [hget_rsi, show (208 : Int64).toBitVec = 208#64 from rfl]; exact sep_mp (by sep_ac) hmem_pq)
        (by rw [hz7_y .mm10 (by decide) (by decide), hz6_y .mm10 (by decide) (by decide), hz5_10])
        (by rw [hz7_y .mm4 (by decide) (by decide), hz6_y .mm4 (by decide) (by decide),
                hz5_y .mm4 (by decide) (by decide), hz4_y .mm4 (by decide) (by decide), hz3_a])
        fun z8 hz8_a hz8_y hz8_x => ?_
      rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
      refine step_w5_avx2_lane256 (k := k + 34)
        (hstep 34 (by omega) _ rfl) (by rw [Nat.add_assoc]; exact hstep 35 (by omega) _ rfl) (by decide)
        (val := q.y3) (R := Word256At ptr p.y0 ⋆ Word256At (ptr + 32#64) p.y1 ⋆
          Word256At (ptr + 64#64) p.y2 ⋆ Word256At (ptr + 96#64) p.y3 ⋆
          Word128At (ptr + 128#64) p.w8 ⋆ Word256At (ptr + 144#64) q.y0 ⋆
          Word256At (ptr + 176#64) q.y1 ⋆ Word256At (ptr + 208#64) q.y2 ⋆
          Word128At (ptr + 272#64) q.w8 ⋆ F)
        (by dsimp only [F]; rw [hget_rsi, show (240 : Int64).toBitVec = 240#64 from rfl]; exact sep_mp (by sep_ac) hmem_pq)
        (by rw [hz8_y .mm10 (by decide) (by decide), hz7_y .mm10 (by decide) (by decide),
                hz6_y .mm10 (by decide) (by decide), hz5_10])
        (by rw [hz8_y .mm5 (by decide) (by decide), hz7_y .mm5 (by decide) (by decide),
                hz6_y .mm5 (by decide) (by decide), hz5_y .mm5 (by decide) (by decide), hz4_a])
        fun z9 hz9_a hz9_y hz9_x => ?_
      rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
      refine step_w5_avx2_lane128 (k := k + 36)
        (hstep 36 (by omega) _ rfl) (by rw [Nat.add_assoc]; exact hstep 37 (by omega) _ rfl)
        (val := q.w8) (R := Word256At ptr p.y0 ⋆ Word256At (ptr + 32#64) p.y1 ⋆
          Word256At (ptr + 64#64) p.y2 ⋆ Word256At (ptr + 96#64) p.y3 ⋆
          Word128At (ptr + 128#64) p.w8 ⋆ Word256At (ptr + 144#64) q.y0 ⋆
          Word256At (ptr + 176#64) q.y1 ⋆ Word256At (ptr + 208#64) q.y2 ⋆
          Word256At (ptr + 240#64) q.y3 ⋆ F)
        (by dsimp only [F]; rw [hget_rsi, show (272 : Int64).toBitVec = 272#64 from rfl]; exact sep_mp (by sep_ac) hmem_pq)
        (by rw [hz9_x .mm10 (by decide) (by decide), hz8_x .mm10 (by decide) (by decide),
                hz7_x .mm10 (by decide) (by decide), hz6_x .mm10 (by decide) (by decide),
                hz5_x .mm10 (by decide) (by decide), hz4_x .mm10 (by decide) (by decide),
                hz3_x .mm10 (by decide) (by decide), hz2_x .mm10 (by decide) (by decide),
                hz1_x .mm10 (by decide) (by decide), hz0_10x])
        (by rw [hz9_x .mm6 (by decide) (by decide), hz8_x .mm6 (by decide) (by decide),
                hz7_x .mm6 (by decide) (by decide), hz6_x .mm6 (by decide) (by decide), hz5_a])
        fun z10 hz10_a hz10_y _ => ?_
      rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
      refine step_lea_disp (hstep 38 (by omega) _ rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
      refine step_dec_r (hstep 39 (by omega) _ rfl) ?_
      intro st' hzf; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
      have hrax' : s.regs.get64 .rax - 1#64 = BitVec.ofNat 64 m' := by
        change s.regs.rax.toBitVec - 1#64 = _; rw [hrax, bv64_succ_sub_one]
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
        rw [hz10_y .mm2 (by decide) (by decide), hz9_y .mm2 (by decide) (by decide),
            hz8_y .mm2 (by decide) (by decide), hz7_y .mm2 (by decide) (by decide), hz6_a]
        exact hacc2 _ _ _ (fun h => (hz_here h).1)
      have hf1 : z10.get (.ymm .mm3) = if idx.toNat = k0 then p.y1 else if idx.toNat = k0 + 1 then q.y1 else a1 := by
        rw [hz10_y .mm3 (by decide) (by decide), hz9_y .mm3 (by decide) (by decide),
            hz8_y .mm3 (by decide) (by decide), hz7_a]
        exact hacc2 _ _ _ (fun h => (hz_here h).2.1)
      have hf2 : z10.get (.ymm .mm4) = if idx.toNat = k0 then p.y2 else if idx.toNat = k0 + 1 then q.y2 else a2 := by
        rw [hz10_y .mm4 (by decide) (by decide), hz9_y .mm4 (by decide) (by decide), hz8_a]
        exact hacc2 _ _ _ (fun h => (hz_here h).2.2.1)
      have hf3 : z10.get (.ymm .mm5) = if idx.toNat = k0 then p.y3 else if idx.toNat = k0 + 1 then q.y3 else a3 := by
        rw [hz10_y .mm5 (by decide) (by decide), hz9_a]
        exact hacc2 _ _ _ (fun h => (hz_here h).2.2.2.1)
      have hf4 : z10.get (.xmm .mm6) = if idx.toNat = k0 then p.w8 else if idx.toNat = k0 + 1 then q.w8 else a4 := by
        rw [hz10_a]; exact hacc2 _ _ _ (fun h => (hz_here h).2.2.2.2)
      have hconst (r : RegMm)
          (h2 : r ≠ .mm2) (h3 : r ≠ .mm3) (h4 : r ≠ .mm4) (h5 : r ≠ .mm5)
          (h6 : r ≠ .mm6) (h11 : r ≠ .mm11) :
          z10.get (.ymm r) = z0.get (.ymm r) := by
        rw [hz10_y r h6 h11, hz9_y r h5 h11, hz8_y r h4 h11, hz7_y r h3 h11, hz6_y r h2 h11,
            hz5_y r h6 h11, hz4_y r h5 h11, hz3_y r h4 h11, hz2_y r h3 h11, hz1_y r h2 h11]
      cases m' with
      | zero =>
        have hrest_nil : rest = [] := List.eq_nil_of_length_eq_zero hrest_len
        subst hrest_nil
        refine step_jnz_fallthrough (hstep 40 (by omega) _ rfl) (by simpa using hzf') ?_
        rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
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
        refine step_jnz_taken (hstep 40 (by omega) _ rfl) (Kraken.label?_of_infix hk (i := 13) (by decide) rfl) (by simp [hzf']) ?_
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
          (by exact hrdi)
          (by rw [hconst .mm0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                  hz0_oy .mm0 (by decide) (by decide) (by decide) (by decide), hm0])
          (by rw [hconst .mm1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                  hz0_oy .mm1 (by decide) (by decide) (by decide) (by decide), hm1])
          (by rw [hconst .mm7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hz0_7])
          (by rw [hconst .mm9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hz0_9])
          hf0 hf1 hf2 hf3 hf4
          (fun hr => by
            have hne1 : idx.toNat ≠ k0 := by omega
            have hne2 : idx.toNat ≠ k0 + 1 := by omega
            have hz := hzero ⟨by omega, by simp at hr ⊢; omega⟩
            simp [hne1, hne2, hz])
          (by dsimp only
              rw [JacTableAt, JacTableAt,
                  show ptr + 144#64 + 144#64 = ptr + 288#64 by rw [BitVec.add_assoc]; rfl] at hmem
              exact sep_mp (by sep_ac) hmem)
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

theorem select_w5_avx2_core {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : AsmD.select_w5_avx2.IsInfixAt prog k)
    {lone ltwo ra : Int64}
    (hlone : prog.toExecutable.labels.label? ".LOne" = some lone) (hltwo : prog.toExecutable.labels.label? ".LTwo" = some ltwo)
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
    Eventually (step1 prog.toExecutable)
      (fun st => st.pc = ra ∧
        st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧
        st.data.df = false ∧
        SysV.SavedRegs t st.data ∧
        st.data.dmem =⋆ Owned 8 t.regs.rsp.toBitVec ⋆
          (Reserve 0 t.regs.rsp.toBitVec ⋆ (JacAt t.regs.rdi.toBitVec res ⋆ R_write)))
      ⟨t, prog.toExecutable.addrOf k⟩ := by
  let idx32 : BitVec 32 := t.regs.rdx.toBitVec.take 32
  let dst := t.regs.rdi.toBitVec
  let res := select1 .zero tbl idx32.toNat
  have hstep := fun (i : Nat) (hi : i < 49) d (hd : AsmD.select_w5_avx2[i] = d) =>
    List.IsInfixAt.getElem?_eq hk (by rw [w5_avx2_len]; exact hi) hd
  have hm_one : t.dmem =⋆ LOne256At lone.toBitVec ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ Reserve 0 t.regs.rsp.toBitVec ⋆ R_one) :=
    sep_mp (by sep_ac) (sep_lift_right (fun _ h => sep_lift_right hp_one (sep_mp (sep_comm _ _) h)) (sep_mp (sep_comm _ _) hmem))
  have hm_two : t.dmem =⋆ LTwo256At ltwo.toBitVec ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ Reserve 0 t.regs.rsp.toBitVec ⋆ R_two) :=
    sep_mp (by sep_ac) (sep_lift_right (fun _ h => sep_lift_right hp_two (sep_mp (sep_comm _ _) h)) (sep_mp (sep_comm _ _) hmem))
  have hm_tbl : t.dmem =⋆ JacTableAt t.regs.rsi.toBitVec tbl ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ Reserve 0 t.regs.rsp.toBitVec ⋆ R_tbl) :=
    sep_mp (by sep_ac) (sep_lift_right (fun _ h => sep_lift_right hp_tbl (sep_mp (sep_comm _ _) h)) (sep_mp (sep_comm _ _) hmem))
  have hm_w : t.dmem =⋆
      Word256At dst old.y0 ⋆ Word256At (dst + 32#64) old.y1 ⋆
      Word256At (dst + 64#64) old.y2 ⋆ Word256At (dst + 96#64) old.y3 ⋆
      Word128At (dst + 128#64) old.w8 ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ Reserve 0 t.regs.rsp.toBitVec ⋆ R_write) := by
    have h1 := sep_lift_right (fun _ h => sep_lift_right hp_write (sep_mp (sep_comm _ _) h)) (sep_mp (sep_comm _ _) hmem)
    rw [jacAt_eq_w256x4_w128] at h1
    exact sep_mp (by sep_ac) h1
  refine step_label (hstep 0 (by omega) _ rfl) ?_
  refine step_vzeroupper (hstep 1 (by omega) _ rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_vmovdqa_r_rip (hstep 2 (by omega) _ rfl) hltwo hltwo_align
    (val := broadcast8 2#32) hm_two ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_vpxor_self (hstep 3 (by omega) _ rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_vpxor_self (hstep 4 (by omega) _ rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_vpxor_self (hstep 5 (by omega) _ rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_vpxor_self (hstep 6 (by omega) _ rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_vpxor_self (hstep 7 (by omega) _ rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine abstract_zmms fun za hza => ?_
  have hza0 : za.get (.ymm .mm0) = broadcast8 2#32 := by
    rw [hza, get_ymm_set_ymm_ne _ (by decide), get_ymm_set_ymm_ne _ (by decide),
        get_ymm_set_ymm_ne _ (by decide), get_ymm_set_ymm_ne _ (by decide),
        get_ymm_set_ymm_ne _ (by decide), get_ymm_set_self]
  have hza2 : za.get (.ymm .mm2) = 0#256 := by
    rw [hza, get_ymm_set_ymm_ne _ (by decide), get_ymm_set_ymm_ne _ (by decide),
        get_ymm_set_ymm_ne _ (by decide), get_ymm_set_ymm_ne _ (by decide), get_ymm_set_self]
  have hza3 : za.get (.ymm .mm3) = 0#256 := by
    rw [hza, get_ymm_set_ymm_ne _ (by decide), get_ymm_set_ymm_ne _ (by decide),
        get_ymm_set_ymm_ne _ (by decide), get_ymm_set_self]
  have hza4 : za.get (.ymm .mm4) = 0#256 := by
    rw [hza, get_ymm_set_ymm_ne _ (by decide), get_ymm_set_ymm_ne _ (by decide), get_ymm_set_self]
  have hza5 : za.get (.ymm .mm5) = 0#256 := by
    rw [hza, get_ymm_set_ymm_ne _ (by decide), get_ymm_set_self]
  have hza6x : za.get (.xmm .mm6) = 0#128 := by
    rw [hza, get_xmm_set_ymm_self, zero256_take_128]
  clear hza
  refine step_vmovdqa_r_rip (hstep 8 (by omega) _ rfl) hlone hlone_align
    (val := broadcast8 1#32) hm_one ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_vmovdqa_r_rip (hstep 9 (by omega) _ rfl) hltwo hltwo_align
    (val := broadcast8 2#32) hm_two ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_vmovd_r32_xmm (hstep 10 (by omega) _ rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine abstract_zmms fun zb hzb => ?_
  have hzb_oy (r : RegMm) (h1 : r ≠ .mm1) (h7 : r ≠ .mm7) (h9 : r ≠ .mm9) :
      zb.get (.ymm r) = za.get (.ymm r) := by
    rw [hzb, get_ymm_set_xmm_ne _ h1.symm, get_ymm_set_ymm_ne _ h9.symm, get_ymm_set_ymm_ne _ h7.symm]
  have hzb1 : zb.get (.ymm .mm1) = (idx32.zeroExtend 128).zeroExtend 256 := by
    rw [hzb, get_ymm_set_xmm_self]; rfl
  have hzb7 : zb.get (.ymm .mm7) = broadcast8 1#32 := by
    rw [hzb, get_ymm_set_xmm_ne _ (by decide), get_ymm_set_ymm_ne _ (by decide), get_ymm_set_self]
  have hzb9 : zb.get (.ymm .mm9) = broadcast8 2#32 := by
    rw [hzb, get_ymm_set_xmm_ne _ (by decide), get_ymm_set_self]
  have hzb6x : zb.get (.xmm .mm6) = 0#128 := by
    rw [hzb, get_xmm_set_xmm_ne _ (by decide), get_xmm_set_ymm_ne _ (by decide),
        get_xmm_set_ymm_ne _ (by decide), hza6x]
  clear hzb
  refine step_vpermd_rrr (hstep 11 (by omega) _ rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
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
  have hzc6x : zc.get (.xmm .mm6) = 0#128 := by
    rw [hzc, get_xmm_set_ymm_ne _ (by decide), hzb6x]
  clear hzc
  refine step_mov_ri (hstep 12 (by omega) _ rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine w5_avx2_loop_step hk 8 tbl 1 t.regs.rsi.toBitVec
    0#256 0#256 0#256 0#256 0#128 _ _
    (by omega) (by omega) (by omega) rfl rfl rfl
    (by rw [hzc_oy .mm0 (by decide), hzb_oy .mm0 (by decide) (by decide) (by decide), hza0])
    hzc1
    (by rw [hzc_oy .mm7 (by decide), hzb7])
    (by rw [hzc_oy .mm9 (by decide), hzb9])
    (by rw [hzc_oy .mm2 (by decide), hzb_oy .mm2 (by decide) (by decide) (by decide), hza2])
    (by rw [hzc_oy .mm3 (by decide), hzb_oy .mm3 (by decide) (by decide) (by decide), hza3])
    (by rw [hzc_oy .mm4 (by decide), hzb_oy .mm4 (by decide) (by decide) (by decide), hza4])
    (by rw [hzc_oy .mm5 (by decide), hzb_oy .mm5 (by decide) (by decide) (by decide), hza5])
    hzc6x
    (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (by exact hm_tbl) ?_
  intro g z st' hrsp hrdi hrbx hrbp hr12 hr13 hr14 hr15 hz2 hz3 hz4 hz5 hz6
  dsimp only [Reg64s.set64] at hrsp hrdi hrbx hrbp hr12 hr13 hr14 hr15
  have ⟨hy0, hy1, hy2, hy3, hw8⟩ := jac_zero_ys
  have hsel {α : Type} (z0 : α) (f : RawJacobianPoint → α) (hf0 : f .zero = z0) :
      (if h : 1 ≤ idx32.toNat ∧ idx32.toNat < 1 + tbl.length
       then f (tbl[idx32.toNat - 1]) else z0) = f res := by
    dsimp only [res, select1]
    by_cases h : 1 ≤ idx32.toNat ∧ idx32.toNat ≤ tbl.length
    · have h' : 1 ≤ idx32.toNat ∧ idx32.toNat < 1 + tbl.length := by omega
      simp [h, h']
    · have h' : ¬(1 ≤ idx32.toNat ∧ idx32.toNat < 1 + tbl.length) := by omega
      simp [h, h', hf0]
  rw [hsel 0#256 _ hy0] at hz2; rw [hsel 0#256 _ hy1] at hz3
  rw [hsel 0#256 _ hy2] at hz4; rw [hsel 0#256 _ hy3] at hz5
  rw [hsel 0#128 _ hw8] at hz6
  have hdi_bv : g.get64 .rdi = dst := congrArg UInt64.toBitVec hrdi
  let F := RetCell ra t.regs.rsp.toBitVec ⋆ Reserve 0 t.regs.rsp.toBitVec ⋆ R_write
  refine step_vmovdqu_mr (hstep 41 (by omega) _ rfl) (old := old.y0)
    (R := Word256At (dst + 32#64) old.y1 ⋆ Word256At (dst + 64#64) old.y2 ⋆
      Word256At (dst + 96#64) old.y3 ⋆ Word128At (dst + 128#64) old.w8 ⋆ F)
    (by dsimp only [F]; rw [hdi_bv, show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]
        exact sep_mp (by sep_ac) hm_w) fun m0 hm0 => ?_
  rw [hdi_bv, show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero, hz2] at hm0
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_vmovdqu_mr (hstep 42 (by omega) _ rfl) (old := old.y1)
    (R := Word256At dst res.y0 ⋆ Word256At (dst + 64#64) old.y2 ⋆
      Word256At (dst + 96#64) old.y3 ⋆ Word128At (dst + 128#64) old.w8 ⋆ F)
    (by rw [hdi_bv, show (32 : Int64).toBitVec = 32#64 from rfl]; exact sep_mp (by sep_ac) hm0) fun m1 hm1 => ?_
  rw [hdi_bv, show (32 : Int64).toBitVec = 32#64 from rfl, hz3] at hm1; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_vmovdqu_mr (hstep 43 (by omega) _ rfl) (old := old.y2)
    (R := Word256At dst res.y0 ⋆ Word256At (dst + 32#64) res.y1 ⋆
      Word256At (dst + 96#64) old.y3 ⋆ Word128At (dst + 128#64) old.w8 ⋆ F)
    (by rw [hdi_bv, show (64 : Int64).toBitVec = 64#64 from rfl]; exact sep_mp (by sep_ac) hm1) fun m2 hm2 => ?_
  rw [hdi_bv, show (64 : Int64).toBitVec = 64#64 from rfl, hz4] at hm2; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_vmovdqu_mr (hstep 44 (by omega) _ rfl) (old := old.y3)
    (R := Word256At dst res.y0 ⋆ Word256At (dst + 32#64) res.y1 ⋆
      Word256At (dst + 64#64) res.y2 ⋆ Word128At (dst + 128#64) old.w8 ⋆ F)
    (by rw [hdi_bv, show (96 : Int64).toBitVec = 96#64 from rfl]; exact sep_mp (by sep_ac) hm2) fun m3 hm3 => ?_
  rw [hdi_bv, show (96 : Int64).toBitVec = 96#64 from rfl, hz5] at hm3; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_vmovdqu_xmm_mr (hstep 45 (by omega) _ rfl) (old := old.w8)
    (R := Word256At dst res.y0 ⋆ Word256At (dst + 32#64) res.y1 ⋆
      Word256At (dst + 64#64) res.y2 ⋆ Word256At (dst + 96#64) res.y3 ⋆ F)
    (by rw [hdi_bv, show (128 : Int64).toBitVec = 128#64 from rfl]; exact sep_mp (by sep_ac) hm3) fun m4 hm4 => ?_
  rw [hdi_bv, show (128 : Int64).toBitVec = 128#64 from rfl, hz6] at hm4; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_vzeroupper (hstep 46 (by omega) _ rfl) ?_; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  have hfold : m4 =⋆ RetCell ra g.rsp.toBitVec ⋆
      (Reserve 0 t.regs.rsp.toBitVec ⋆ (JacAt dst res ⋆ R_write)) := by
    rw [hrsp, jacAt_eq_w256x4_w128]
    dsimp only [F] at hm4
    exact sep_mp (by sep_ac) hm4
  refine step_ret (hstep 47 (by omega) _ rfl) (ra := ra) hfold ?_
  have hret_own : m4 =⋆ Owned 8 t.regs.rsp.toBitVec ⋆
      (Reserve 0 t.regs.rsp.toBitVec ⋆ (JacAt dst res ⋆ R_write)) := by
    rw [hrsp] at hfold
    rcases hfold with ⟨m1, m2, hu, hd, hm1, hm2⟩
    exact ⟨m1, m2, hu, hd, ⟨Int.toBytes 8 ra.toBitVec.toInt, Int.toBytes_length 8 _, hm1⟩, hm2⟩
  exact ⟨rfl,
    by dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec]; rw [hrsp],
    hdf, ⟨hrbx, hrbp, hr12, hr13, hr14, hr15⟩, hret_own⟩

theorem ecp_nistz384_select_w5_avx2_spec {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hk : AsmD.select_w5_avx2.IsInfixAt prog k)
    (tbl : List RawJacobianPoint) (old : RawJacobianPoint) (lone ltwo ra : Int64)
    (R : DataMem → Prop)
    (hlone : prog.toExecutable.labels.label? ".LOne" = some lone) (hltwo : prog.toExecutable.labels.label? ".LTwo" = some ltwo)
    (hlone_align : lone.toBitVec.toNat % 32 = 0)
    (hltwo_align : ltwo.toBitVec.toNat % 32 = 0) :
    CallSpec prog "ecp_nistz384_select_w5_avx2" ra
      (fun t => tbl.length = 16 ∧
        SysV.Call 0 (LOne256At lone.toBitVec ⋆ LTwo256At ltwo.toBitVec ⋆
          JacTableAt t.regs.rsi.toBitVec tbl ⋆ JacAt t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st =>
        let idx := (t.regs.rdx.toBitVec.take 32).toNat
        SysV.Ret 0 (LOne256At lone.toBitVec ⋆ LTwo256At ltwo.toBitVec ⋆
          JacTableAt t.regs.rsi.toBitVec tbl ⋆
          JacAt t.regs.rdi.toBitVec (select1 .zero tbl idx) ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix hk (by decide) rfl) := by
  refine Kraken.CallSpec.of_infix hk (by decide) rfl ?_
  rintro t ⟨hlen, -, hdf, hmem⟩
  refine eventually_weaken _ _ _ _ ?_
    (select_w5_avx2_core hk hlone hltwo hlone_align hltwo_align hlen hdf hmem
      (R_one := LTwo256At ltwo.toBitVec ⋆ JacTableAt t.regs.rsi.toBitVec tbl ⋆
        JacAt t.regs.rdi.toBitVec old ⋆ R)
      (R_two := LOne256At lone.toBitVec ⋆ JacTableAt t.regs.rsi.toBitVec tbl ⋆
        JacAt t.regs.rdi.toBitVec old ⋆ R)
      (R_tbl := LOne256At lone.toBitVec ⋆ LTwo256At ltwo.toBitVec ⋆
        JacAt t.regs.rdi.toBitVec old ⋆ R)
      (R_write := LOne256At lone.toBitVec ⋆ LTwo256At ltwo.toBitVec ⋆
        JacTableAt t.regs.rsi.toBitVec tbl ⋆ R)
      (fun _ h => sep_mp (by sep_ac) h)
      (fun _ h => sep_mp (by sep_ac) h)
      (fun _ h => sep_mp (by sep_ac) h)
      (fun _ h => sep_mp (by sep_ac) h))
  rintro st ⟨hpc, hrsp, hdf', hsaved, hm⟩
  exact ⟨hpc, hrsp, hdf', hsaved, sep_mp (by sep_ac) hm⟩

end P384.SelectW5
