import P384.MontSep
import P384.OrdSpec
import P384.OrdInstrRules
import P384.SepAc

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

open Std.ExtHashMap
open Kraken (WellFormedLayout)
open Kraken.X64
open P384.MontCommon
open P384.OrdSpec
open P384.OrdInstrRules

namespace P384.OrdRed

private theorem nC_lt_2_192 : nC < 2 ^ 192 := by
  unfold nC n; norm_num

private theorem mul_nC_lt_2_256 (m : BitVec 64) : m.toNat * nC < 2 ^ 256 := by
  have hm : m.toNat ≤ 2 ^ 64 - 1 := Nat.le_sub_one_of_lt m.isLt
  have h1 : m.toNat * nC ≤ (2 ^ 64 - 1) * 2 ^ 192 :=
    Nat.mul_le_mul hm (Nat.le_of_lt nC_lt_2_192)
  have h2 : (2 ^ 64 - 1) * 2 ^ 192 < 2 ^ 256 := by norm_num
  omega

private theorem sum7_lt_2_448 (u1 u2 u3 u4 u5 u6 u7 : BitVec 64) :
    u1.toNat + 2 ^ 64 * u2.toNat + 2 ^ 128 * u3.toNat + 2 ^ 192 * u4.toNat +
      2 ^ 256 * u5.toNat + 2 ^ 320 * u6.toNat + 2 ^ 384 * u7.toNat < 2 ^ 448 := by
  have := u1.isLt; have := u2.isLt; have := u3.isLt; have := u4.isLt
  have := u5.isLt; have := u6.isLt; have := u7.isLt
  omega

private def ordRedTailProg (rx r1 r2 r3 r4 r5 r6 r7 : Reg64) : Program := [
  .instr (.regular .W64 .W64 (.sub (.reg (.low r1 .W64)) (.regOrMem (.reg (.low .rcx .W64))))),
  .instr (.regular .W64 .W64 (.sbb (.reg (.low r2 .W64)) (.regOrMem (.reg (.low rx .W64))))),
  .instr (.regular .W64 .W64 (.sbb (.reg (.low r3 .W64)) (.regOrMem (.reg (.low .rdx .W64))))),
  .instr (.regular .W64 .W64 (.sbb (.reg (.low r4 .W64)) (.imm (.int64 0)))),
  .instr (.regular .W64 .W64 (.sbb (.reg (.low r5 .W64)) (.imm (.int64 0)))),
  .instr (.regular .W64 .W64 (.sbb (.reg (.low r6 .W64)) (.imm (.int64 0)))),
  .instr (.regular .W64 .W64 (.sbb (.reg (.low r7 .W64)) (.imm (.int64 0)))),
  .instr (.regular .W64 .W64 (.add (.reg (.low r6 .W64)) (.regOrMem (.reg (.low .rbx .W64))))),
  .instr (.regular .W64 .W64 (.adc (.reg (.low r7 .W64)) (.imm (.int64 0)))),
  .instr (.regular .W64 .W64 (.xor (.reg (.low rx .W64)) (.regOrMem (.reg (.low rx .W64)))))
]

private theorem step_ord_red_tail {prog : Program} [WellFormedLayout prog] {k : Nat}
    {rx r1 r2 r3 r4 r5 r6 r7 : Reg64}
    (hk : (ordRedTailProg rx r1 r2 r3 r4 r5 r6 r7).IsInfixAt prog k)
    (hnodup : ([.rax, .rbx, .rcx, .rdx, rx, r1, r2, r3, r4, r5, r6, r7] : List Reg64).Nodup)
    {s : MachineData} {x q1 q2 q3 : BitVec 64} {post : @Post MachineState}
    (hrbx : s.regs.get64 .rbx = x * nK_bv)
    (hrcx : s.regs.get64 .rcx = q1)
    (hrx  : s.regs.get64 rx   = q2)
    (hrdx : s.regs.get64 .rdx = q3)
    (hword : (x.toNat : ℤ) + ((x * nK_bv).toNat : ℤ) * (n : ℤ) =
      ((x * nK_bv).toNat : ℤ) * (2 ^ 384 : ℤ) -
        2 ^ 64 * ((q1.toNat + 2 ^ 64 * q2.toNat + 2 ^ 128 * q3.toNat : ℕ) : ℤ))
    (hbound : x.toNat + 2 ^ 64 *
        ((s.regs.get64 r1).toNat + 2 ^ 64 * (s.regs.get64 r2).toNat +
          2 ^ 128 * (s.regs.get64 r3).toNat + 2 ^ 192 * (s.regs.get64 r4).toNat +
          2 ^ 256 * (s.regs.get64 r5).toNat + 2 ^ 320 * (s.regs.get64 r6).toNat +
          2 ^ 384 * (s.regs.get64 r7).toNat) +
        (x * nK_bv).toNat * n < 2 ^ 512)
    (hcont : ∀ (regs' : Reg64s) (st' : StatusFlags) (u1 u2 u3 u4 u5 u6 u7 : BitVec 64),
      regs'.get64 rx = 0#64 →
      regs'.get64 r1 = u1 → regs'.get64 r2 = u2 → regs'.get64 r3 = u3 →
      regs'.get64 r4 = u4 → regs'.get64 r5 = u5 → regs'.get64 r6 = u6 → regs'.get64 r7 = u7 →
      (∀ r, r ≠ rx → r ≠ r1 → r ≠ r2 → r ≠ r3 → r ≠ r4 → r ≠ r5 → r ≠ r6 → r ≠ r7 →
        regs'.get64 r = s.regs.get64 r) →
      2 ^ 64 * ((u1.toNat : ℤ) + 2 ^ 64 * (u2.toNat : ℤ) + 2 ^ 128 * (u3.toNat : ℤ) +
          2 ^ 192 * (u4.toNat : ℤ) + 2 ^ 256 * (u5.toNat : ℤ) +
          2 ^ 320 * (u6.toNat : ℤ) + 2 ^ 384 * (u7.toNat : ℤ)) =
        (x.toNat : ℤ) +
        2 ^ 64 * (((s.regs.get64 r1).toNat : ℤ) + 2 ^ 64 * ((s.regs.get64 r2).toNat : ℤ) +
          2 ^ 128 * ((s.regs.get64 r3).toNat : ℤ) + 2 ^ 192 * ((s.regs.get64 r4).toNat : ℤ) +
          2 ^ 256 * ((s.regs.get64 r5).toNat : ℤ) + 2 ^ 320 * ((s.regs.get64 r6).toNat : ℤ) +
          2 ^ 384 * ((s.regs.get64 r7).toNat : ℤ)) +
        ((x * nK_bv).toNat : ℤ) * (n : ℤ) →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := regs', status := st' }, prog.toExecutable.addrOf (k + 10)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  have hne : ∀ {i j : Nat} (hi : i < 12) (hj : j < 12), i ≠ j →
      ([.rax, .rbx, .rcx, .rdx, rx, r1, r2, r3, r4, r5, r6, r7] : List Reg64)[i] ≠
      ([.rax, .rbx, .rcx, .rdx, rx, r1, r2, r3, r4, r5, r6, r7] : List Reg64)[j] :=
    fun hi hj hij => ne_of_nodup hnodup hi hj hij
  have hx1 := hne (i := 4) (j := 5) (by decide) (by decide) (by decide)
  have hx2 := hne (i := 4) (j := 6) (by decide) (by decide) (by decide)
  have hx3 := hne (i := 4) (j := 7) (by decide) (by decide) (by decide)
  have hx4 := hne (i := 4) (j := 8) (by decide) (by decide) (by decide)
  have hx5 := hne (i := 4) (j := 9) (by decide) (by decide) (by decide)
  have hx6 := hne (i := 4) (j := 10) (by decide) (by decide) (by decide)
  have hx7 := hne (i := 4) (j := 11) (by decide) (by decide) (by decide)
  have h12 := hne (i := 5) (j := 6) (by decide) (by decide) (by decide)
  have h13 := hne (i := 5) (j := 7) (by decide) (by decide) (by decide)
  have h14 := hne (i := 5) (j := 8) (by decide) (by decide) (by decide)
  have h15 := hne (i := 5) (j := 9) (by decide) (by decide) (by decide)
  have h16 := hne (i := 5) (j := 10) (by decide) (by decide) (by decide)
  have h17 := hne (i := 5) (j := 11) (by decide) (by decide) (by decide)
  have h23 := hne (i := 6) (j := 7) (by decide) (by decide) (by decide)
  have h24 := hne (i := 6) (j := 8) (by decide) (by decide) (by decide)
  have h25 := hne (i := 6) (j := 9) (by decide) (by decide) (by decide)
  have h26 := hne (i := 6) (j := 10) (by decide) (by decide) (by decide)
  have h27 := hne (i := 6) (j := 11) (by decide) (by decide) (by decide)
  have h34 := hne (i := 7) (j := 8) (by decide) (by decide) (by decide)
  have h35 := hne (i := 7) (j := 9) (by decide) (by decide) (by decide)
  have h36 := hne (i := 7) (j := 10) (by decide) (by decide) (by decide)
  have h37 := hne (i := 7) (j := 11) (by decide) (by decide) (by decide)
  have h45 := hne (i := 8) (j := 9) (by decide) (by decide) (by decide)
  have h46 := hne (i := 8) (j := 10) (by decide) (by decide) (by decide)
  have h47 := hne (i := 8) (j := 11) (by decide) (by decide) (by decide)
  have h56 := hne (i := 9) (j := 10) (by decide) (by decide) (by decide)
  have h57 := hne (i := 9) (j := 11) (by decide) (by decide) (by decide)
  have h67 := hne (i := 10) (j := 11) (by decide) (by decide) (by decide)
  have h1d := hne (i := 5) (j := 3) (by decide) (by decide) (by decide)
  have h2d := hne (i := 6) (j := 3) (by decide) (by decide) (by decide)
  have h1b := hne (i := 5) (j := 1) (by decide) (by decide) (by decide)
  have h2b := hne (i := 6) (j := 1) (by decide) (by decide) (by decide)
  have h3b := hne (i := 7) (j := 1) (by decide) (by decide) (by decide)
  have h4b := hne (i := 8) (j := 1) (by decide) (by decide) (by decide)
  have h5b := hne (i := 9) (j := 1) (by decide) (by decide) (by decide)
  have h6b := hne (i := 10) (j := 1) (by decide) (by decide) (by decide)
  have h7b := hne (i := 11) (j := 1) (by decide) (by decide) (by decide)
  dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hx1 hx2 hx3 hx4 hx5 hx6 hx7 h12 h13 h14 h15 h16 h17 h23 h24 h25 h26 h27 h34 h35 h36 h37 h45 h46 h47 h56 h57 h67 h1d h2d h1b h2b h3b h4b h5b h6b h7b
  have hlen : (ordRedTailProg rx r1 r2 r3 r4 r5 r6 r7).length = 10 := rfl
  rw [show k = k + 0 from rfl]
  refine step_sub_rr (get_step hk (by rw [hlen]; omega) rfl) ?_
  intro u1 b1 st1 hst1 hu1; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_sbb_rr (get_step hk (by rw [hlen]; omega) rfl) ?_
  intro u2 b2 st2 hst2 hu2; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_sbb_rr (get_step hk (by rw [hlen]; omega) rfl) ?_
  intro u3 b3 st3 hst3 hu3; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_sbb_ri (get_step hk (by rw [hlen]; omega) rfl) ?_
  intro u4 b4 st4 hst4 hu4; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_sbb_ri (get_step hk (by rw [hlen]; omega) rfl) ?_
  intro u5 b5 st5 hst5 hu5; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_sbb_ri (get_step hk (by rw [hlen]; omega) rfl) ?_
  intro w6 b6 st6 hst6 hw6; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_sbb_ri (get_step hk (by rw [hlen]; omega) rfl) ?_
  intro w7 b7 st7 hst7 hw7; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_add_rr (get_step hk (by rw [hlen]; omega) rfl) ?_
  intro u6 c6 st8 hst8 hu6; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_adc_ri0 (get_step hk (by rw [hlen]; omega) rfl) ?_
  intro u7 c7 st9 hst9 hu7; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_xor_self (get_step hk (by rw [hlen]; omega) rfl) ?_
  intro st10 _; rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  rw [hrcx] at hu1
  rw [get64_set64_ne _ h12, get64_set64_ne _ hx1.symm, hrx, hst1] at hu2
  rw [get64_set64_ne _ h23, get64_set64_ne _ h13, get64_set64_ne _ h2d,
      get64_set64_ne _ h1d, hrdx, hst2] at hu3
  rw [get64_set64_ne _ h34, get64_set64_ne _ h24, get64_set64_ne _ h14,
      hst3, zero_int64_toBitVec] at hu4
  rw [get64_set64_ne _ h45, get64_set64_ne _ h35, get64_set64_ne _ h25,
      get64_set64_ne _ h15, hst4, zero_int64_toBitVec] at hu5
  rw [get64_set64_ne _ h56, get64_set64_ne _ h46, get64_set64_ne _ h36,
      get64_set64_ne _ h26, get64_set64_ne _ h16, hst5, zero_int64_toBitVec] at hw6
  rw [get64_set64_ne _ h67, get64_set64_ne _ h57, get64_set64_ne _ h47,
      get64_set64_ne _ h37, get64_set64_ne _ h27, get64_set64_ne _ h17,
      hst6, zero_int64_toBitVec] at hw7
  rw [get64_set64_ne _ h7b, get64_set64_ne _ h6b, get64_set64_ne _ h5b,
      get64_set64_ne _ h4b, get64_set64_ne _ h3b, get64_set64_ne _ h2b,
      get64_set64_ne _ h1b, hrbx, get64_set64_ne _ h67.symm, get64_set64_self] at hu6
  rw [get64_set64_ne _ h67, get64_set64_self, hst8] at hu7
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.cast_zero, sub_zero] at hu4 hu5 hw6 hw7
  rw [ite_pow64 b1] at hu1; rw [ite_pow64 b2] at hu2
  rw [ite_pow64 b3] at hu3; rw [ite_pow64 b4] at hu4
  rw [ite_pow64 b5] at hu5; rw [ite_pow64 b6] at hw6
  rw [ite_pow64 b7] at hw7; rw [ite_pow64 c6] at hu6
  rw [ite_pow64 c7] at hu7
  let S : ℕ :=
    (s.regs.get64 r1).toNat + 2 ^ 64 * (s.regs.get64 r2).toNat +
    2 ^ 128 * (s.regs.get64 r3).toNat + 2 ^ 192 * (s.regs.get64 r4).toNat +
    2 ^ 256 * (s.regs.get64 r5).toNat + 2 ^ 320 * (s.regs.get64 r6).toNat +
    2 ^ 384 * (s.regs.get64 r7).toNat
  let S' : ℕ :=
    u1.toNat + 2 ^ 64 * u2.toNat + 2 ^ 128 * u3.toNat + 2 ^ 192 * u4.toNat +
    2 ^ 256 * u5.toNat + 2 ^ 320 * w6.toNat + 2 ^ 384 * w7.toNat
  let S'' : ℕ :=
    u1.toNat + 2 ^ 64 * u2.toNat + 2 ^ 128 * u3.toNat + 2 ^ 192 * u4.toNat +
    2 ^ 256 * u5.toNat + 2 ^ 320 * u6.toNat + 2 ^ 384 * u7.toNat
  let q_hi : ℕ := q1.toNat + 2 ^ 64 * q2.toNat + 2 ^ 128 * q3.toNat
  have hsub : (S' : ℤ) - (if b7 then (2 ^ 448 : ℤ) else 0) = (S : ℤ) - (q_hi : ℤ) := by
    rw [ite_pow448_ord b7]
    dsimp only [S, S', q_hi]; push_cast
    linear_combination
      hu1 + 2 ^ 64 * hu2 + 2 ^ 128 * hu3 + 2 ^ 192 * hu4 +
      2 ^ 256 * hu5 + 2 ^ 320 * hw6 + 2 ^ 384 * hw7
  have hadd : (S'' : ℤ) + (if c7 then (2 ^ 448 : ℤ) else 0) =
      (S' : ℤ) + ((x * nK_bv).toNat : ℤ) * (2 ^ 320 : ℤ) := by
    rw [ite_pow448_ord c7]
    dsimp only [S', S'']; push_cast
    linear_combination 2 ^ 320 * hu6 + 2 ^ 384 * hu7
  have hexact := ord_red_step_exact (sum7_lt_2_448 u1 u2 u3 u4 u5 u6 u7) hbound hword hsub hadd
  refine hcont _ st10 u1 u2 u3 u4 u5 u6 u7
    (by rw [get64_set64_self])
    (by rw [get64_set64_ne _ hx1, get64_set64_ne _ h17.symm, get64_set64_ne _ h16.symm,
            get64_set64_ne _ h17.symm, get64_set64_ne _ h16.symm, get64_set64_ne _ h15.symm,
            get64_set64_ne _ h14.symm, get64_set64_ne _ h13.symm, get64_set64_ne _ h12.symm,
            get64_set64_self])
    (by rw [get64_set64_ne _ hx2, get64_set64_ne _ h27.symm, get64_set64_ne _ h26.symm,
            get64_set64_ne _ h27.symm, get64_set64_ne _ h26.symm, get64_set64_ne _ h25.symm,
            get64_set64_ne _ h24.symm, get64_set64_ne _ h23.symm, get64_set64_self])
    (by rw [get64_set64_ne _ hx3, get64_set64_ne _ h37.symm, get64_set64_ne _ h36.symm,
            get64_set64_ne _ h37.symm, get64_set64_ne _ h36.symm, get64_set64_ne _ h35.symm,
            get64_set64_ne _ h34.symm, get64_set64_self])
    (by rw [get64_set64_ne _ hx4, get64_set64_ne _ h47.symm, get64_set64_ne _ h46.symm,
            get64_set64_ne _ h47.symm, get64_set64_ne _ h46.symm, get64_set64_ne _ h45.symm,
            get64_set64_self])
    (by rw [get64_set64_ne _ hx5, get64_set64_ne _ h57.symm, get64_set64_ne _ h56.symm,
            get64_set64_ne _ h57.symm, get64_set64_ne _ h56.symm, get64_set64_self])
    (by rw [get64_set64_ne _ hx6, get64_set64_ne _ h67.symm, get64_set64_self])
    (by rw [get64_set64_ne _ hx7, get64_set64_self])
    (by intro r hrx' h1' h2' h3' h4' h5' h6' h7'
        rw [get64_set64_ne _ hrx'.symm, get64_set64_ne _ h7'.symm, get64_set64_ne _ h6'.symm,
            get64_set64_ne _ h7'.symm, get64_set64_ne _ h6'.symm, get64_set64_ne _ h5'.symm,
            get64_set64_ne _ h4'.symm, get64_set64_ne _ h3'.symm, get64_set64_ne _ h2'.symm,
            get64_set64_ne _ h1'.symm])
    (by push_cast at hexact; exact hexact)

def ordRedAdxProg (rx r1 r2 r3 r4 r5 r6 r7 : Reg64) : Program :=
  [ .instr (.regular .W64 .W64 (.mov (.reg (.low .rbx .W64)) (.regOrMem (.reg (.low rx .W64))))),
    .instr (.regular .W64 .W64 (.imul none (.reg (.low .rbx .W64))
      (.regOrMem (.mem ⟨some .rip, none, .sub (.label ".LordK") .after_current_instruction⟩)))),
    .instr (.regular .W64 .W64 (.mov (.reg (.low .rdx .W64)) (.regOrMem (.reg (.low .rbx .W64))))),
    .instr (.regular .W64 .W64 (.mulx (.low .rcx .W64) (.low .rax .W64)
      (.mem ⟨some .rip, none, .sub (.add (.label ".LordC") (.int64 0)) .after_current_instruction⟩))),
    .instr (.regular .W64 .W64 (.mulx (.low rx .W64) (.low .rax .W64)
      (.mem ⟨some .rip, none, .sub (.add (.label ".LordC") (.int64 8)) .after_current_instruction⟩))),
    .instr (.regular .W64 .W64 (.add (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .rax .W64))))),
    .instr (.regular .W64 .W64 (.mulx (.low .rdx .W64) (.low .rax .W64)
      (.mem ⟨some .rip, none, .sub (.add (.label ".LordC") (.int64 16)) .after_current_instruction⟩))),
    .instr (.regular .W64 .W64 (.adc (.reg (.low rx .W64)) (.regOrMem (.reg (.low .rax .W64))))),
    .instr (.regular .W64 .W64 (.adc (.reg (.low .rdx .W64)) (.imm (.int64 0)))) ] ++
  ordRedTailProg rx r1 r2 r3 r4 r5 r6 r7

theorem step_ord_red_adx {prog : Program} [WellFormedLayout prog] {k : Nat}
    {rx r1 r2 r3 r4 r5 r6 r7 : Reg64}
    (hk : (ordRedAdxProg rx r1 r2 r3 r4 r5 r6 r7).IsInfixAt prog k)
    (hnodup : ([.rax, .rbx, .rcx, .rdx, rx, r1, r2, r3, r4, r5, r6, r7] : List Reg64).Nodup)
    {s : MachineData} {lordc lordk : Int64} {Rc Rk : DataMem → Prop} {post : @Post MachineState}
    (hlordc : prog.toExecutable.labels.label? ".LordC" = some lordc)
    (hlordk : prog.toExecutable.labels.label? ".LordK" = some lordk)
    (hmem_c : s.dmem =⋆ LordCAt lordc.toBitVec ⋆ Rc)
    (hmem_k : s.dmem =⋆ LordKAt lordk.toBitVec ⋆ Rk)
    (hbound : (s.regs.get64 rx).toNat + 2 ^ 64 *
        ((s.regs.get64 r1).toNat + 2 ^ 64 * (s.regs.get64 r2).toNat +
          2 ^ 128 * (s.regs.get64 r3).toNat + 2 ^ 192 * (s.regs.get64 r4).toNat +
          2 ^ 256 * (s.regs.get64 r5).toNat + 2 ^ 320 * (s.regs.get64 r6).toNat +
          2 ^ 384 * (s.regs.get64 r7).toNat) +
        ((s.regs.get64 rx) * nK_bv).toNat * n < 2 ^ 512)
    (hcont : ∀ (regs' : Reg64s) (st' : StatusFlags) (u1 u2 u3 u4 u5 u6 u7 : BitVec 64),
      regs'.get64 rx = 0#64 →
      regs'.get64 r1 = u1 → regs'.get64 r2 = u2 → regs'.get64 r3 = u3 →
      regs'.get64 r4 = u4 → regs'.get64 r5 = u5 → regs'.get64 r6 = u6 → regs'.get64 r7 = u7 →
      (∀ r, r ≠ .rax → r ≠ .rbx → r ≠ .rcx → r ≠ .rdx →
        r ≠ rx → r ≠ r1 → r ≠ r2 → r ≠ r3 → r ≠ r4 → r ≠ r5 → r ≠ r6 → r ≠ r7 →
        regs'.get64 r = s.regs.get64 r) →
      2 ^ 64 * ((u1.toNat : ℤ) + 2 ^ 64 * (u2.toNat : ℤ) + 2 ^ 128 * (u3.toNat : ℤ) +
          2 ^ 192 * (u4.toNat : ℤ) + 2 ^ 256 * (u5.toNat : ℤ) +
          2 ^ 320 * (u6.toNat : ℤ) + 2 ^ 384 * (u7.toNat : ℤ)) =
        ((s.regs.get64 rx).toNat : ℤ) +
        2 ^ 64 * (((s.regs.get64 r1).toNat : ℤ) + 2 ^ 64 * ((s.regs.get64 r2).toNat : ℤ) +
          2 ^ 128 * ((s.regs.get64 r3).toNat : ℤ) + 2 ^ 192 * ((s.regs.get64 r4).toNat : ℤ) +
          2 ^ 256 * ((s.regs.get64 r5).toNat : ℤ) + 2 ^ 320 * ((s.regs.get64 r6).toNat : ℤ) +
          2 ^ 384 * ((s.regs.get64 r7).toNat : ℤ)) +
        (((s.regs.get64 rx) * nK_bv).toNat : ℤ) * (n : ℤ) →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := regs', status := st' }, prog.toExecutable.addrOf (k + 19)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  have hne : ∀ {i j : Nat} (hi : i < 12) (hj : j < 12), i ≠ j →
      ([.rax, .rbx, .rcx, .rdx, rx, r1, r2, r3, r4, r5, r6, r7] : List Reg64)[i] ≠
      ([.rax, .rbx, .rcx, .rdx, rx, r1, r2, r3, r4, r5, r6, r7] : List Reg64)[j] :=
    fun hi hj hij => ne_of_nodup hnodup hi hj hij
  have hxa := hne (i := 4) (j := 0) (by decide) (by decide) (by decide)
  have hxb := hne (i := 4) (j := 1) (by decide) (by decide) (by decide)
  have hxc := hne (i := 4) (j := 2) (by decide) (by decide) (by decide)
  have hxd := hne (i := 4) (j := 3) (by decide) (by decide) (by decide)
  dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hxa hxb hxc hxd
  have hlen : (ordRedAdxProg rx r1 r2 r3 r4 r5 r6 r7).length = 19 := rfl
  let x := s.regs.get64 rx
  rw [show k = k + 0 from rfl]
  refine step_mov_rr (get_step hk (by rw [hlen]; omega) rfl) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_imulq_r_rip (get_step hk (by rw [hlen]; omega) rfl) hlordk hmem_k ?_
  intro st1; rw [get64_set64_self, Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_rr (get_step hk (by rw [hlen]; omega) rfl) ?_
  rw [get64_set64_self, Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mulxq_r_rip (get_step hk (by rw [hlen]; omega) rfl) hlordc
    (by rw [norm_off0]; exact lordC_p0 hmem_c) ?_
  intro p0 c0 hm0; rw [get64_set64_self] at hm0
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mulxq_r_rip (get_step hk (by rw [hlen]; omega) rfl) hlordc
    (by rw [norm_off8]; exact lordC_p1 hmem_c) ?_
  intro p1 c1 hm1
  rw [get64_set64_ne _ (by decide), get64_set64_ne _ (by decide), get64_set64_self] at hm1
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_add_rr (get_step hk (by rw [hlen]; omega) rfl) ?_
  intro q1 k1 st2 hst2 hq1
  rw [get64_set64_ne _ hxa, get64_set64_self,
      get64_set64_ne _ hxc, get64_set64_ne _ (by decide), get64_set64_self] at hq1
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mulxq_r_rip (get_step hk (by rw [hlen]; omega) rfl) hlordc
    (by rw [norm_off16]; exact lordC_p2 hmem_c) ?_
  intro p2 c2 hm2
  rw [get64_set64_ne _ (by decide), get64_set64_ne _ hxd, get64_set64_ne _ (by decide),
      get64_set64_ne _ (by decide), get64_set64_ne _ (by decide), get64_set64_self] at hm2
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_adc_rr (get_step hk (by rw [hlen]; omega) rfl) ?_
  intro q2 k2 st3 hst3 hq2
  rw [get64_set64_ne _ (by decide), get64_set64_self,
      get64_set64_ne _ hxd.symm, get64_set64_ne _ hxa.symm,
      get64_set64_ne _ hxc.symm, get64_set64_self, hst2] at hq2
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_adc_ri0 (get_step hk (by rw [hlen]; omega) rfl) ?_
  intro q3 k3 st4 hst4 hq3
  rw [get64_set64_ne _ hxd, get64_set64_self, hst3] at hq3
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  rw [ite_pow64 k1] at hq1; rw [ite_pow64 k2] at hq2; rw [ite_pow64 k3] at hq3
  let prodNat : ℕ := p0.toNat + 2 ^ 64 * q1.toNat + 2 ^ 128 * q2.toNat + 2 ^ 192 * q3.toNat
  have hk3_256 : (if k3 then ((2 ^ 256 : ℕ) : ℤ) else 0) =
      2 ^ 256 * (if k3 then (1 : ℤ) else 0) := by cases k3 <;> simp
  have hprod_ov : (prodNat : ℤ) + (if k3 then ((2 ^ 256 : ℕ) : ℤ) else 0) =
      (((x * nK_bv).toNat * nC : ℕ) : ℤ) := by
    rw [hk3_256]
    dsimp only [prodNat]; push_cast
    rw [← nC_limbs_int_eq]
    linear_combination hm0 + 2 ^ 64 * hm1 + 2 ^ 128 * hm2 +
      2 ^ 64 * hq1 + 2 ^ 128 * hq2 + 2 ^ 192 * hq3
  have hprod_clean := ord_no_ov1 hprod_ov (mul_nC_lt_2_256 (x * nK_bv))
  have hword : (x.toNat : ℤ) + ((x * nK_bv).toNat : ℤ) * (n : ℤ) =
      ((x * nK_bv).toNat : ℤ) * (2 ^ 384 : ℤ) -
        2 ^ 64 * ((q1.toNat + 2 ^ 64 * q2.toNat + 2 ^ 128 * q3.toNat : ℕ) : ℤ) :=
    ord_word_red_identity (p0 := p0) (by
      dsimp only [prodNat] at hprod_clean; push_cast at hprod_clean ⊢
      linear_combination hprod_clean)
  have hpres : ∀ r, r ≠ .rax → r ≠ .rbx → r ≠ .rcx → r ≠ .rdx → r ≠ rx →
      ((((((((((((s.regs.set64 .rbx x).set64 .rbx (x * nK_bv)).set64 .rdx (x * nK_bv)).set64
        .rax p0).set64 .rcx c0).set64 .rax p1).set64 rx c1).set64 .rcx q1).set64
        .rax p2).set64 .rdx c2).set64 rx q2).set64 .rdx q3).get64 r = s.regs.get64 r := by
    intro r ha hb hc hd hx'
    rw [get64_set64_ne _ hd.symm, get64_set64_ne _ hx'.symm, get64_set64_ne _ hd.symm,
        get64_set64_ne _ ha.symm, get64_set64_ne _ hc.symm, get64_set64_ne _ hx'.symm,
        get64_set64_ne _ ha.symm, get64_set64_ne _ hc.symm, get64_set64_ne _ ha.symm,
        get64_set64_ne _ hd.symm, get64_set64_ne _ hb.symm, get64_set64_ne _ hb.symm]
  have hr1 : _ = s.regs.get64 r1 := hpres r1
    (hne (i := 5) (j := 0) (by decide) (by decide) (by decide))
    (hne (i := 5) (j := 1) (by decide) (by decide) (by decide))
    (hne (i := 5) (j := 2) (by decide) (by decide) (by decide))
    (hne (i := 5) (j := 3) (by decide) (by decide) (by decide))
    (hne (i := 5) (j := 4) (by decide) (by decide) (by decide))
  have hr2 : _ = s.regs.get64 r2 := hpres r2
    (hne (i := 6) (j := 0) (by decide) (by decide) (by decide))
    (hne (i := 6) (j := 1) (by decide) (by decide) (by decide))
    (hne (i := 6) (j := 2) (by decide) (by decide) (by decide))
    (hne (i := 6) (j := 3) (by decide) (by decide) (by decide))
    (hne (i := 6) (j := 4) (by decide) (by decide) (by decide))
  have hr3 : _ = s.regs.get64 r3 := hpres r3
    (hne (i := 7) (j := 0) (by decide) (by decide) (by decide))
    (hne (i := 7) (j := 1) (by decide) (by decide) (by decide))
    (hne (i := 7) (j := 2) (by decide) (by decide) (by decide))
    (hne (i := 7) (j := 3) (by decide) (by decide) (by decide))
    (hne (i := 7) (j := 4) (by decide) (by decide) (by decide))
  have hr4 : _ = s.regs.get64 r4 := hpres r4
    (hne (i := 8) (j := 0) (by decide) (by decide) (by decide))
    (hne (i := 8) (j := 1) (by decide) (by decide) (by decide))
    (hne (i := 8) (j := 2) (by decide) (by decide) (by decide))
    (hne (i := 8) (j := 3) (by decide) (by decide) (by decide))
    (hne (i := 8) (j := 4) (by decide) (by decide) (by decide))
  have hr5 : _ = s.regs.get64 r5 := hpres r5
    (hne (i := 9) (j := 0) (by decide) (by decide) (by decide))
    (hne (i := 9) (j := 1) (by decide) (by decide) (by decide))
    (hne (i := 9) (j := 2) (by decide) (by decide) (by decide))
    (hne (i := 9) (j := 3) (by decide) (by decide) (by decide))
    (hne (i := 9) (j := 4) (by decide) (by decide) (by decide))
  have hr6 : _ = s.regs.get64 r6 := hpres r6
    (hne (i := 10) (j := 0) (by decide) (by decide) (by decide))
    (hne (i := 10) (j := 1) (by decide) (by decide) (by decide))
    (hne (i := 10) (j := 2) (by decide) (by decide) (by decide))
    (hne (i := 10) (j := 3) (by decide) (by decide) (by decide))
    (hne (i := 10) (j := 4) (by decide) (by decide) (by decide))
  have hr7 : _ = s.regs.get64 r7 := hpres r7
    (hne (i := 11) (j := 0) (by decide) (by decide) (by decide))
    (hne (i := 11) (j := 1) (by decide) (by decide) (by decide))
    (hne (i := 11) (j := 2) (by decide) (by decide) (by decide))
    (hne (i := 11) (j := 3) (by decide) (by decide) (by decide))
    (hne (i := 11) (j := 4) (by decide) (by decide) (by decide))
  have htail : (ordRedTailProg rx r1 r2 r3 r4 r5 r6 r7).IsInfixAt prog (k + 9) :=
    isInfixAt_slice (m := 9) (len := 10) (by rw [hlen]; omega) rfl hk
  refine step_ord_red_tail htail hnodup (x := x) (q1 := q1) (q2 := q2) (q3 := q3)
    (by rw [get64_set64_ne _ (by decide), get64_set64_ne _ hxb, get64_set64_ne _ (by decide),
            get64_set64_ne _ (by decide), get64_set64_ne _ (by decide), get64_set64_ne _ hxb,
            get64_set64_ne _ (by decide), get64_set64_ne _ (by decide), get64_set64_ne _ (by decide),
            get64_set64_ne _ (by decide), get64_set64_self])
    (by rw [get64_set64_ne _ (by decide), get64_set64_ne _ hxc, get64_set64_ne _ (by decide),
            get64_set64_ne _ (by decide), get64_set64_self])
    (by rw [get64_set64_ne _ hxd.symm, get64_set64_self])
    (by rw [get64_set64_self])
    hword
    (by rw [hr1, hr2, hr3, hr4, hr5, hr6, hr7]; exact hbound) ?_
  intro regs' st' u1 u2 u3 u4 u5 u6 u7 hrx' h1' h2' h3' h4' h5' h6' h7' hfr heq
  rw [hr1, hr2, hr3, hr4, hr5, hr6, hr7] at heq
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  exact hcont regs' st' u1 u2 u3 u4 u5 u6 u7 hrx' h1' h2' h3' h4' h5' h6' h7'
    (fun r ha hb hc hd hx'' h1'' h2'' h3'' h4'' h5'' h6'' h7'' =>
      (hfr r hx'' h1'' h2'' h3'' h4'' h5'' h6'' h7'').trans (hpres r ha hb hc hd hx''))
    heq

def ordRedNohwProg (rx r1 r2 r3 r4 r5 r6 r7 : Reg64) : Program :=
  [ .instr (.regular .W64 .W64 (.mov (.reg (.low .rbx .W64)) (.regOrMem (.reg (.low rx .W64))))),
    .instr (.regular .W64 .W64 (.imul none (.reg (.low .rbx .W64))
      (.regOrMem (.mem ⟨some .rip, none, .sub (.label ".LordK") .after_current_instruction⟩)))),
    .instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rbx .W64))))),
    .instr (.regular .W64 .W64 (.mul
      (.mem ⟨some .rip, none, .sub (.add (.label ".LordC") (.int64 0)) .after_current_instruction⟩))),
    .instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .rdx .W64))))),
    .instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rbx .W64))))),
    .instr (.regular .W64 .W64 (.mul
      (.mem ⟨some .rip, none, .sub (.add (.label ".LordC") (.int64 8)) .after_current_instruction⟩))),
    .instr (.regular .W64 .W64 (.add (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .rax .W64))))),
    .instr (.regular .W64 .W64 (.adc (.reg (.low .rdx .W64)) (.imm (.int64 0)))),
    .instr (.regular .W64 .W64 (.mov (.reg (.low rx .W64)) (.regOrMem (.reg (.low .rdx .W64))))),
    .instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rbx .W64))))),
    .instr (.regular .W64 .W64 (.mul
      (.mem ⟨some .rip, none, .sub (.add (.label ".LordC") (.int64 16)) .after_current_instruction⟩))),
    .instr (.regular .W64 .W64 (.add (.reg (.low rx .W64)) (.regOrMem (.reg (.low .rax .W64))))),
    .instr (.regular .W64 .W64 (.adc (.reg (.low .rdx .W64)) (.imm (.int64 0)))) ] ++
  ordRedTailProg rx r1 r2 r3 r4 r5 r6 r7

theorem step_ord_red_nohw {prog : Program} [WellFormedLayout prog] {k : Nat}
    {rx r1 r2 r3 r4 r5 r6 r7 : Reg64}
    (hk : (ordRedNohwProg rx r1 r2 r3 r4 r5 r6 r7).IsInfixAt prog k)
    (hnodup : ([.rax, .rbx, .rcx, .rdx, rx, r1, r2, r3, r4, r5, r6, r7] : List Reg64).Nodup)
    {s : MachineData} {lordc lordk : Int64} {Rc Rk : DataMem → Prop} {post : @Post MachineState}
    (hlordc : prog.toExecutable.labels.label? ".LordC" = some lordc)
    (hlordk : prog.toExecutable.labels.label? ".LordK" = some lordk)
    (hmem_c : s.dmem =⋆ LordCAt lordc.toBitVec ⋆ Rc)
    (hmem_k : s.dmem =⋆ LordKAt lordk.toBitVec ⋆ Rk)
    (hbound : (s.regs.get64 rx).toNat + 2 ^ 64 *
        ((s.regs.get64 r1).toNat + 2 ^ 64 * (s.regs.get64 r2).toNat +
          2 ^ 128 * (s.regs.get64 r3).toNat + 2 ^ 192 * (s.regs.get64 r4).toNat +
          2 ^ 256 * (s.regs.get64 r5).toNat + 2 ^ 320 * (s.regs.get64 r6).toNat +
          2 ^ 384 * (s.regs.get64 r7).toNat) +
        ((s.regs.get64 rx) * nK_bv).toNat * n < 2 ^ 512)
    (hcont : ∀ (regs' : Reg64s) (st' : StatusFlags) (u1 u2 u3 u4 u5 u6 u7 : BitVec 64),
      regs'.get64 rx = 0#64 →
      regs'.get64 r1 = u1 → regs'.get64 r2 = u2 → regs'.get64 r3 = u3 →
      regs'.get64 r4 = u4 → regs'.get64 r5 = u5 → regs'.get64 r6 = u6 → regs'.get64 r7 = u7 →
      (∀ r, r ≠ .rax → r ≠ .rbx → r ≠ .rcx → r ≠ .rdx →
        r ≠ rx → r ≠ r1 → r ≠ r2 → r ≠ r3 → r ≠ r4 → r ≠ r5 → r ≠ r6 → r ≠ r7 →
        regs'.get64 r = s.regs.get64 r) →
      2 ^ 64 * ((u1.toNat : ℤ) + 2 ^ 64 * (u2.toNat : ℤ) + 2 ^ 128 * (u3.toNat : ℤ) +
          2 ^ 192 * (u4.toNat : ℤ) + 2 ^ 256 * (u5.toNat : ℤ) +
          2 ^ 320 * (u6.toNat : ℤ) + 2 ^ 384 * (u7.toNat : ℤ)) =
        ((s.regs.get64 rx).toNat : ℤ) +
        2 ^ 64 * (((s.regs.get64 r1).toNat : ℤ) + 2 ^ 64 * ((s.regs.get64 r2).toNat : ℤ) +
          2 ^ 128 * ((s.regs.get64 r3).toNat : ℤ) + 2 ^ 192 * ((s.regs.get64 r4).toNat : ℤ) +
          2 ^ 256 * ((s.regs.get64 r5).toNat : ℤ) + 2 ^ 320 * ((s.regs.get64 r6).toNat : ℤ) +
          2 ^ 384 * ((s.regs.get64 r7).toNat : ℤ)) +
        (((s.regs.get64 rx) * nK_bv).toNat : ℤ) * (n : ℤ) →
      Eventually (step1 prog.toExecutable) post
        ⟨{ s with regs := regs', status := st' }, prog.toExecutable.addrOf (k + 24)⟩) :
    Eventually (step1 prog.toExecutable) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  have hne : ∀ {i j : Nat} (hi : i < 12) (hj : j < 12), i ≠ j →
      ([.rax, .rbx, .rcx, .rdx, rx, r1, r2, r3, r4, r5, r6, r7] : List Reg64)[i] ≠
      ([.rax, .rbx, .rcx, .rdx, rx, r1, r2, r3, r4, r5, r6, r7] : List Reg64)[j] :=
    fun hi hj hij => ne_of_nodup hnodup hi hj hij
  have hxa := hne (i := 4) (j := 0) (by decide) (by decide) (by decide)
  have hxb := hne (i := 4) (j := 1) (by decide) (by decide) (by decide)
  have hxc := hne (i := 4) (j := 2) (by decide) (by decide) (by decide)
  have hxd := hne (i := 4) (j := 3) (by decide) (by decide) (by decide)
  dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hxa hxb hxc hxd
  have hlen : (ordRedNohwProg rx r1 r2 r3 r4 r5 r6 r7).length = 24 := rfl
  let x := s.regs.get64 rx
  rw [show k = k + 0 from rfl]
  refine step_mov_rr (get_step hk (by rw [hlen]; omega) rfl) ?_
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_imulq_r_rip (get_step hk (by rw [hlen]; omega) rfl) hlordk hmem_k ?_
  intro st1; rw [get64_set64_self, Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_rr (get_step hk (by rw [hlen]; omega) rfl) ?_
  rw [get64_set64_self, Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mulq_rip (get_step hk (by rw [hlen]; omega) rfl) hlordc
    (by rw [norm_off0]; exact lordC_p0 hmem_c) ?_
  intro p0 c0 st2 hm0; rw [get64_set64_self] at hm0
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_rr (get_step hk (by rw [hlen]; omega) rfl) ?_
  rw [get64_set64_self, Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_rr (get_step hk (by rw [hlen]; omega) rfl) ?_
  rw [get64_set64_ne _ (by decide), get64_set64_ne _ (by decide),
      get64_set64_ne _ (by decide), get64_set64_ne _ (by decide), get64_set64_self,
      Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mulq_rip (get_step hk (by rw [hlen]; omega) rfl) hlordc
    (by rw [norm_off8]; exact lordC_p1 hmem_c) ?_
  intro p1 c1 st3 hm1; rw [get64_set64_self] at hm1
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_add_rr (get_step hk (by rw [hlen]; omega) rfl) ?_
  intro q1 k1 st4 hst4 hq1
  rw [get64_set64_ne _ (by decide), get64_set64_self,
      get64_set64_ne _ (by decide), get64_set64_ne _ (by decide),
      get64_set64_ne _ (by decide), get64_set64_self] at hq1
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_adc_ri0 (get_step hk (by rw [hlen]; omega) rfl) ?_
  intro d1 e1 st5 hst5 hd1
  rw [get64_set64_ne _ (by decide), get64_set64_self, hst4] at hd1
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_rr (get_step hk (by rw [hlen]; omega) rfl) ?_
  rw [get64_set64_self, Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mov_rr (get_step hk (by rw [hlen]; omega) rfl) ?_
  rw [get64_set64_ne _ hxb, get64_set64_ne _ (by decide), get64_set64_ne _ (by decide),
      get64_set64_ne _ (by decide), get64_set64_ne _ (by decide), get64_set64_ne _ (by decide),
      get64_set64_ne _ (by decide), get64_set64_ne _ (by decide), get64_set64_ne _ (by decide),
      get64_set64_ne _ (by decide), get64_set64_self,
      Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_mulq_rip (get_step hk (by rw [hlen]; omega) rfl) hlordc
    (by rw [norm_off16]; exact lordC_p2 hmem_c) ?_
  intro p2 c2 st6 hm2; rw [get64_set64_self] at hm2
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_add_rr (get_step hk (by rw [hlen]; omega) rfl) ?_
  intro q2 k2 st7 hst7 hq2
  rw [get64_set64_ne _ (by decide), get64_set64_self,
      get64_set64_ne _ hxd.symm, get64_set64_ne _ hxa.symm,
      get64_set64_ne _ hxa.symm, get64_set64_self] at hq2
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  refine step_adc_ri0 (get_step hk (by rw [hlen]; omega) rfl) ?_
  intro q3 e2 st8 hst8 hq3
  rw [get64_set64_ne _ hxd, get64_set64_self, hst7] at hq3
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  rw [ite_pow64 k1] at hq1; rw [ite_pow64 e1] at hd1
  rw [ite_pow64 k2] at hq2; rw [ite_pow64 e2] at hq3
  have he1_128 : (if e1 then ((2 ^ 128 : ℕ) : ℤ) else 0) =
      2 ^ 128 * (if e1 then (1 : ℤ) else 0) := by cases e1 <;> simp
  have hmid1_ov : ((q1.toNat + 2 ^ 64 * d1.toNat : ℕ) : ℤ) +
      (if e1 then ((2 ^ 128 : ℕ) : ℤ) else 0) =
      ((c0.toNat + (x * nK_bv).toNat * nC1.toNat : ℕ) : ℤ) := by
    rw [he1_128]; push_cast; linear_combination hq1 + 2 ^ 64 * hd1 + hm1
  have hmid1 := ord_no_ov1 hmid1_ov (ord_mul_add_lt c0.isLt (x * nK_bv).isLt nC1.isLt)
  have he2_128 : (if e2 then ((2 ^ 128 : ℕ) : ℤ) else 0) =
      2 ^ 128 * (if e2 then (1 : ℤ) else 0) := by cases e2 <;> simp
  have hmid2_ov : ((q2.toNat + 2 ^ 64 * q3.toNat : ℕ) : ℤ) +
      (if e2 then ((2 ^ 128 : ℕ) : ℤ) else 0) =
      ((d1.toNat + (x * nK_bv).toNat * nC2.toNat : ℕ) : ℤ) := by
    rw [he2_128]; push_cast; linear_combination hq2 + 2 ^ 64 * hq3 + hm2
  have hmid2 := ord_no_ov1 hmid2_ov (ord_mul_add_lt d1.isLt (x * nK_bv).isLt nC2.isLt)
  have hword : (x.toNat : ℤ) + ((x * nK_bv).toNat : ℤ) * (n : ℤ) =
      ((x * nK_bv).toNat : ℤ) * (2 ^ 384 : ℤ) -
        2 ^ 64 * ((q1.toNat + 2 ^ 64 * q2.toNat + 2 ^ 128 * q3.toNat : ℕ) : ℤ) :=
    ord_word_red_identity (p0 := p0) (by
      push_cast at hmid1 hmid2 ⊢
      rw [← nC_limbs_int_eq]
      linear_combination hm0 + 2 ^ 64 * hmid1 + 2 ^ 128 * hmid2)
  set regsMid := (((((((((((((((((s.regs.set64 .rbx x).set64 .rbx (x * nK_bv)).set64
    .rax (x * nK_bv)).set64 .rax p0).set64 .rdx c0).set64 .rcx c0).set64
    .rax (x * nK_bv)).set64 .rax p1).set64 .rdx c1).set64 .rcx q1).set64
    .rdx d1).set64 rx d1).set64 .rax (x * nK_bv)).set64 .rax p2).set64
    .rdx c2).set64 rx q2).set64 .rdx q3)
  have hpres : ∀ r, r ≠ .rax → r ≠ .rbx → r ≠ .rcx → r ≠ .rdx → r ≠ rx →
      regsMid.get64 r = s.regs.get64 r := by
    intro r ha hb hc hd hx'
    dsimp only [regsMid]
    rw [get64_set64_ne _ hd.symm, get64_set64_ne _ hx'.symm, get64_set64_ne _ hd.symm,
        get64_set64_ne _ ha.symm, get64_set64_ne _ ha.symm, get64_set64_ne _ hx'.symm,
        get64_set64_ne _ hd.symm, get64_set64_ne _ hc.symm, get64_set64_ne _ hd.symm,
        get64_set64_ne _ ha.symm, get64_set64_ne _ ha.symm, get64_set64_ne _ hc.symm,
        get64_set64_ne _ hd.symm, get64_set64_ne _ ha.symm, get64_set64_ne _ ha.symm,
        get64_set64_ne _ hb.symm, get64_set64_ne _ hb.symm]
  have hr1 : regsMid.get64 r1 = s.regs.get64 r1 := hpres r1
    (hne (i := 5) (j := 0) (by decide) (by decide) (by decide))
    (hne (i := 5) (j := 1) (by decide) (by decide) (by decide))
    (hne (i := 5) (j := 2) (by decide) (by decide) (by decide))
    (hne (i := 5) (j := 3) (by decide) (by decide) (by decide))
    (hne (i := 5) (j := 4) (by decide) (by decide) (by decide))
  have hr2 : regsMid.get64 r2 = s.regs.get64 r2 := hpres r2
    (hne (i := 6) (j := 0) (by decide) (by decide) (by decide))
    (hne (i := 6) (j := 1) (by decide) (by decide) (by decide))
    (hne (i := 6) (j := 2) (by decide) (by decide) (by decide))
    (hne (i := 6) (j := 3) (by decide) (by decide) (by decide))
    (hne (i := 6) (j := 4) (by decide) (by decide) (by decide))
  have hr3 : regsMid.get64 r3 = s.regs.get64 r3 := hpres r3
    (hne (i := 7) (j := 0) (by decide) (by decide) (by decide))
    (hne (i := 7) (j := 1) (by decide) (by decide) (by decide))
    (hne (i := 7) (j := 2) (by decide) (by decide) (by decide))
    (hne (i := 7) (j := 3) (by decide) (by decide) (by decide))
    (hne (i := 7) (j := 4) (by decide) (by decide) (by decide))
  have hr4 : regsMid.get64 r4 = s.regs.get64 r4 := hpres r4
    (hne (i := 8) (j := 0) (by decide) (by decide) (by decide))
    (hne (i := 8) (j := 1) (by decide) (by decide) (by decide))
    (hne (i := 8) (j := 2) (by decide) (by decide) (by decide))
    (hne (i := 8) (j := 3) (by decide) (by decide) (by decide))
    (hne (i := 8) (j := 4) (by decide) (by decide) (by decide))
  have hr5 : regsMid.get64 r5 = s.regs.get64 r5 := hpres r5
    (hne (i := 9) (j := 0) (by decide) (by decide) (by decide))
    (hne (i := 9) (j := 1) (by decide) (by decide) (by decide))
    (hne (i := 9) (j := 2) (by decide) (by decide) (by decide))
    (hne (i := 9) (j := 3) (by decide) (by decide) (by decide))
    (hne (i := 9) (j := 4) (by decide) (by decide) (by decide))
  have hr6 : regsMid.get64 r6 = s.regs.get64 r6 := hpres r6
    (hne (i := 10) (j := 0) (by decide) (by decide) (by decide))
    (hne (i := 10) (j := 1) (by decide) (by decide) (by decide))
    (hne (i := 10) (j := 2) (by decide) (by decide) (by decide))
    (hne (i := 10) (j := 3) (by decide) (by decide) (by decide))
    (hne (i := 10) (j := 4) (by decide) (by decide) (by decide))
  have hr7 : regsMid.get64 r7 = s.regs.get64 r7 := hpres r7
    (hne (i := 11) (j := 0) (by decide) (by decide) (by decide))
    (hne (i := 11) (j := 1) (by decide) (by decide) (by decide))
    (hne (i := 11) (j := 2) (by decide) (by decide) (by decide))
    (hne (i := 11) (j := 3) (by decide) (by decide) (by decide))
    (hne (i := 11) (j := 4) (by decide) (by decide) (by decide))
  have htail : (ordRedTailProg rx r1 r2 r3 r4 r5 r6 r7).IsInfixAt prog (k + 14) :=
    isInfixAt_slice (m := 14) (len := 10) (by rw [hlen]; omega) rfl hk
  refine step_ord_red_tail htail hnodup (x := x) (q1 := q1) (q2 := q2) (q3 := q3)
    (by dsimp only [regsMid]
        rw [get64_set64_ne _ (by decide), get64_set64_ne _ hxb, get64_set64_ne _ (by decide),
            get64_set64_ne _ (by decide), get64_set64_ne _ (by decide), get64_set64_ne _ hxb,
            get64_set64_ne _ (by decide), get64_set64_ne _ (by decide), get64_set64_ne _ (by decide),
            get64_set64_ne _ (by decide), get64_set64_ne _ (by decide), get64_set64_ne _ (by decide),
            get64_set64_ne _ (by decide), get64_set64_ne _ (by decide), get64_set64_ne _ (by decide),
            get64_set64_self])
    (by dsimp only [regsMid]
        rw [get64_set64_ne _ (by decide), get64_set64_ne _ hxc, get64_set64_ne _ (by decide),
            get64_set64_ne _ (by decide), get64_set64_ne _ (by decide), get64_set64_ne _ hxc,
            get64_set64_ne _ (by decide), get64_set64_self])
    (by dsimp only [regsMid]; rw [get64_set64_ne _ hxd.symm, get64_set64_self])
    (by dsimp only [regsMid]; rw [get64_set64_self])
    hword
    (by rw [hr1, hr2, hr3, hr4, hr5, hr6, hr7]; exact hbound) ?_
  intro regs' st' u1 u2 u3 u4 u5 u6 u7 hrx' h1' h2' h3' h4' h5' h6' h7' hfr heq
  rw [hr1, hr2, hr3, hr4, hr5, hr6, hr7] at heq
  rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]
  exact hcont regs' st' u1 u2 u3 u4 u5 u6 u7 hrx' h1' h2' h3' h4' h5' h6' h7'
    (fun r ha hb hc hd hx'' h1'' h2'' h3'' h4'' h5'' h6'' h7'' =>
      (hfr r hx'' h1'' h2'' h3'' h4'' h5'' h6'' h7'').trans (hpres r ha hb hc hd hx''))
    heq

end P384.OrdRed
