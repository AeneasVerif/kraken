import P384.MontSep

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 512
set_option maxRecDepth 4096

open Std.ExtHashMap
open Kraken (WellFormedLayout)
open Kraken.X64
open Kraken.X64.Stack
open P384.MontSep

namespace P384.MontCommon

private def montRedTailProg (rx r1 r2 r3 rb : Reg64) : Program := ⸨prog|
  leaq (%❰rx❱, %rax, 1), %❰.low rx .W64❱
  sbbq %rcx, %rax
  sbbq $0, %rcx
  xorl %edx, %edx
  addq %❰.low rx .W64❱, %rcx
  adcq %❰.low rb .W64❱, %rdx
  subq %rax, %❰.low r1 .W64❱
  sbbq %rcx, %❰.low r2 .W64❱
  sbbq %rdx, %❰.low r3 .W64❱
  setc %❰.low rb .W8❱
⸩

def montRedAdxProg (rx r1 r2 r3 rb : Reg64) : Program :=
  ⸨prog|
    movq %❰.low rx .W64❱, %rax
    shlq $32, %rax
    rorxq $32, %❰.low rx .W64❱, %rcx
    addl %❰.low rx .W32❱, %ecx
  ⸩ ++
  montRedTailProg rx r1 r2 r3 rb

def montRedNohwProg (rx r1 r2 r3 rb : Reg64) : Program :=
  ⸨prog|
    movq %❰.low rx .W64❱, %rax
    shlq $32, %rax
    movq %❰.low rx .W64❱, %rcx
    shrq $32, %rcx
    addl %❰.low rx .W32❱, %ecx
  ⸩ ++
  montRedTailProg rx r1 r2 r3 rb

local macro "unfold_nodup " h:ident : tactic =>
  `(tactic| simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil,
    not_false_eq_true, and_true, List.nodup_nil] at $h:ident)

private theorem mont_red_tail {L : Kraken.Labels} {rx r1 r2 r3 rb : Reg64}
    [WellFormedLayout (montRedTailProg rx r1 r2 r3 rb)]
    (hnodup : ([.rax, .rcx, .rdx, rx, r1, r2, r3, rb] : List Reg64).Nodup)
    {b_in : Bool} :
    FragmentSpec (montRedTailProg rx r1 r2 r3 rb)
      (fun s =>
        ∃ (c32 : BitVec 32) (cf0 : Bool),
          s.regs.get64 .rax = s.regs.get64 rx <<< 32 ∧
          s.regs.get64 .rcx = c32.zeroExtend 64 ∧
          s.regs.get64 rb = BitVec.ofNat 64 b_in.toNat ∧
          s.status.cf = cf0 ∧
          (c32.toNat : ℤ) + (if cf0 then (2 ^ 32 : ℤ) else 0) =
            (((s.regs.get64 rx).toNat % 2 ^ 32 : ℕ) : ℤ) +
            (((s.regs.get64 rx).toNat / 2 ^ 32 : ℕ) : ℤ))
      (fun s s' =>
        ∃ (regs' : Reg64s) (st' : StatusFlags) (r1' r2' r3' : BitVec 64) (b_out : Bool),
          s' = { s with regs := regs', status := st' } ∧
          st'.cf = b_out ∧
          regs'.get64 rx = s.regs.get64 rx + (s.regs.get64 rx <<< 32) ∧
          regs'.get64 r1 = r1' ∧
          regs'.get64 r2 = r2' ∧
          regs'.get64 r3 = r3' ∧
          regs'.get64 rb = BitVec.ofNat 64 b_out.toNat ∧
          (∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ rx → r ≠ r1 → r ≠ r2 → r ≠ r3 → r ≠ rb →
            regs'.get64 r = s.regs.get64 r) ∧
          ((s.regs.get64 rx).toNat : ℤ) + 2 ^ 64 * ((s.regs.get64 r1).toNat : ℤ) +
              2 ^ 128 * ((s.regs.get64 r2).toNat : ℤ) + 2 ^ 192 * ((s.regs.get64 r3).toNat : ℤ) -
              (if b_in then (2 ^ 192 : ℤ) else 0) +
              ((s.regs.get64 rx + (s.regs.get64 rx <<< 32)).toNat : ℤ) * (p : ℤ) =
            2 ^ 64 * ((r1'.toNat : ℤ) + 2 ^ 64 * (r2'.toNat : ℤ) + 2 ^ 128 * (r3'.toNat : ℤ) -
              (if b_out then (2 ^ 192 : ℤ) else 0)) +
              ((s.regs.get64 rx + (s.regs.get64 rx <<< 32)).toNat : ℤ) * (2 ^ 384 : ℤ)) L := by
  refine FragmentSpec.of_addrOf_zero ?_
  rintro s ⟨c32, cf0, hrax, hrcx, hrb, hcf0, hc32⟩
  generalize hrx : s.regs.get64 rx = x at hrax hc32 ⊢
  unfold_nodup hnodup
  have hc32_ze : (c32.zeroExtend 64).toNat = c32.toNat := by
    have := c32.isLt; simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]; omega
  have hrb_nat : ((BitVec.ofNat 64 b_in.toNat).toNat : ℤ) = if b_in then 1 else 0 := by
    cases b_in <;> decide
  refine step_lea_idx1 rfl ?_; rw [hrx, hrax]
  refine step_sbb_rr rfl ?_
  intro rax' cf1 st1 hst1 hrax'; simp_reg at hrax'; rw [hrax, hrcx, hc32_ze, hcf0] at hrax'
  refine step_sbb_ri rfl ?_
  intro rcx' cf2 st2 hst2 hrcx'; simp_reg at hrcx'
  rw [hrcx, hc32_ze, hst1, show ((0 : Int64).toBitVec.toNat : ℤ) = 0 by decide, sub_zero] at hrcx'
  refine step_xorl_self rfl ?_; intro st3 _ _
  refine step_add_rr rfl ?_
  intro rcx'' cf3 st4 hst4 hrcx''; simp_reg at hrcx''
  refine step_adc_rr rfl ?_
  intro rdx' cf4 st5 hst5 hrdx'; simp_reg at hrdx'
  rw [hrb, hst4, hrb_nat] at hrdx'
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.cast_zero, add_zero] at hrdx'
  refine step_sub_rr rfl ?_
  intro r1' b1 st6 hst6 hr1'; simp_reg at hr1'
  refine step_sbb_rr rfl ?_
  intro r2' b2 st7 hst7 hr2'; simp_reg at hr2'; rw [hst6] at hr2'
  refine step_sbb_rr rfl ?_
  intro r3' b3 st8 hst8 hr3'; simp_reg at hr3'; rw [hst7] at hr3'
  refine step_setc_low8 rfl (by simp_reg; rw [hrb]; exact drop8_of_bool_bit b_in) ?_
  have hred := mont_word_red_identity x b_in c32 cf0 hc32 rax' cf1 hrax' rcx' cf2 hrcx'
    rcx'' cf3 hrcx'' rdx' cf4 hrdx'
  refine Eventually.done _ ⟨rfl, _, st8, r1', r2', r3', b3, rfl, hst8,
    by simp_reg, by simp_reg, by simp_reg, by simp_reg, by rw [get64_set64_self, hst8],
    fun r h0 h1 h2 h3 h4 h5 h6 h7 => by simp_reg,
    mont_step_sub3_identity hred hr1' hr2' hr3'⟩

theorem mont_red_adx_spec {L : Kraken.Labels} {rx r1 r2 r3 rb : Reg64}
    [WellFormedLayout (montRedAdxProg rx r1 r2 r3 rb)]
    (hnodup : ([.rax, .rcx, .rdx, rx, r1, r2, r3, rb] : List Reg64).Nodup)
    {b_in : Bool} :
    FragmentSpec (montRedAdxProg rx r1 r2 r3 rb)
      (fun s => s.regs.get64 rb = BitVec.ofNat 64 b_in.toNat)
      (fun s s' =>
        ∃ (regs' : Reg64s) (st' : StatusFlags) (r1' r2' r3' : BitVec 64) (b_out : Bool),
          s' = { s with regs := regs', status := st' } ∧
          st'.cf = b_out ∧
          regs'.get64 rx = s.regs.get64 rx + (s.regs.get64 rx <<< 32) ∧
          regs'.get64 r1 = r1' ∧
          regs'.get64 r2 = r2' ∧
          regs'.get64 r3 = r3' ∧
          regs'.get64 rb = BitVec.ofNat 64 b_out.toNat ∧
          (∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ rx → r ≠ r1 → r ≠ r2 → r ≠ r3 → r ≠ rb →
            regs'.get64 r = s.regs.get64 r) ∧
          ((s.regs.get64 rx).toNat : ℤ) + 2 ^ 64 * ((s.regs.get64 r1).toNat : ℤ) +
              2 ^ 128 * ((s.regs.get64 r2).toNat : ℤ) + 2 ^ 192 * ((s.regs.get64 r3).toNat : ℤ) -
              (if b_in then (2 ^ 192 : ℤ) else 0) +
              ((s.regs.get64 rx + (s.regs.get64 rx <<< 32)).toNat : ℤ) * (p : ℤ) =
            2 ^ 64 * ((r1'.toNat : ℤ) + 2 ^ 64 * (r2'.toNat : ℤ) + 2 ^ 128 * (r3'.toNat : ℤ) -
              (if b_out then (2 ^ 192 : ℤ) else 0)) +
              ((s.regs.get64 rx + (s.regs.get64 rx <<< 32)).toNat : ℤ) * (2 ^ 384 : ℤ)) L := by
  refine FragmentSpec.of_addrOf_zero fun s hrb => ?_
  have hnodup' := hnodup
  unfold_nodup hnodup'
  refine step_mov_rr rfl ?_
  refine step_shlq_32 rfl ?_; intro _; rw [get64_set64_self]
  refine step_rorxq_32 rfl ?_; simp_reg
  refine step_addl_rr rfl ?_
  intro c32 cf0 st0 hst0 hc32
  simp_reg at hc32
  rw [rotateRight32_low32_eq_ushiftRight32_low32, low32_toNat, hi32_toNat] at hc32
  have hfr₁ : ∀ r, r ≠ .rax → r ≠ .rcx →
      ((((s.regs.set64 .rax (s.regs.get64 rx)).set64 .rax (s.regs.get64 rx <<< 32)).set64
        .rcx ((s.regs.get64 rx).rotateRight 32)).set64 .rcx (c32.zeroExtend 64)).get64 r =
      s.regs.get64 r := fun r h0 h1 => by simp_reg
  have hrx := hfr₁ rx (by grind) (by grind)
  kfrag (mont_red_tail hnodup (b_in := b_in))
    ⟨c32, cf0, by simp_reg, by simp_reg, by rw [hfr₁ rb (by grind) (by grind), hrb],
      hst0, hrx.symm ▸ hc32⟩
  rintro _ ⟨regs', st', r1', r2', r3', b_out, rfl, hcf', hrx', hr1', hr2', hr3', hrb', hfr₂, heq⟩
  rw [hrx, hfr₁ r1 (by grind) (by grind), hfr₁ r2 (by grind) (by grind),
      hfr₁ r3 (by grind) (by grind)] at heq
  rw [hrx] at hrx'
  exact Eventually.done _ ⟨rfl, regs', st', r1', r2', r3', b_out, rfl, hcf', hrx', hr1', hr2',
    hr3', hrb', fun r h0 h1 h2 h3 h4 h5 h6 h7 =>
      (hfr₂ r h0 h1 h2 h3 h4 h5 h6 h7).trans (hfr₁ r h0 h1), heq⟩

theorem mont_red_nohw_spec {L : Kraken.Labels} {rx r1 r2 r3 rb : Reg64}
    [WellFormedLayout (montRedNohwProg rx r1 r2 r3 rb)]
    (hnodup : ([.rax, .rcx, .rdx, rx, r1, r2, r3, rb] : List Reg64).Nodup)
    {b_in : Bool} :
    FragmentSpec (montRedNohwProg rx r1 r2 r3 rb)
      (fun s => s.regs.get64 rb = BitVec.ofNat 64 b_in.toNat)
      (fun s s' =>
        ∃ (regs' : Reg64s) (st' : StatusFlags) (r1' r2' r3' : BitVec 64) (b_out : Bool),
          s' = { s with regs := regs', status := st' } ∧
          st'.cf = b_out ∧
          regs'.get64 rx = s.regs.get64 rx + (s.regs.get64 rx <<< 32) ∧
          regs'.get64 r1 = r1' ∧
          regs'.get64 r2 = r2' ∧
          regs'.get64 r3 = r3' ∧
          regs'.get64 rb = BitVec.ofNat 64 b_out.toNat ∧
          (∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ rx → r ≠ r1 → r ≠ r2 → r ≠ r3 → r ≠ rb →
            regs'.get64 r = s.regs.get64 r) ∧
          ((s.regs.get64 rx).toNat : ℤ) + 2 ^ 64 * ((s.regs.get64 r1).toNat : ℤ) +
              2 ^ 128 * ((s.regs.get64 r2).toNat : ℤ) + 2 ^ 192 * ((s.regs.get64 r3).toNat : ℤ) -
              (if b_in then (2 ^ 192 : ℤ) else 0) +
              ((s.regs.get64 rx + (s.regs.get64 rx <<< 32)).toNat : ℤ) * (p : ℤ) =
            2 ^ 64 * ((r1'.toNat : ℤ) + 2 ^ 64 * (r2'.toNat : ℤ) + 2 ^ 128 * (r3'.toNat : ℤ) -
              (if b_out then (2 ^ 192 : ℤ) else 0)) +
              ((s.regs.get64 rx + (s.regs.get64 rx <<< 32)).toNat : ℤ) * (2 ^ 384 : ℤ)) L := by
  refine FragmentSpec.of_addrOf_zero fun s hrb => ?_
  have hnodup' := hnodup
  unfold_nodup hnodup'
  refine step_mov_rr rfl ?_
  refine step_shlq_32 rfl ?_; intro _; rw [get64_set64_self]
  refine step_mov_rr rfl ?_; simp_reg
  refine step_shrq_32 rfl ?_; intro _; rw [get64_set64_self]
  refine step_addl_rr rfl ?_
  intro c32 cf0 st0 hst0 hc32
  simp_reg at hc32
  rw [low32_toNat, hi32_toNat] at hc32
  have hfr₁ : ∀ r, r ≠ .rax → r ≠ .rcx →
      (((((s.regs.set64 .rax (s.regs.get64 rx)).set64 .rax (s.regs.get64 rx <<< 32)).set64
        .rcx (s.regs.get64 rx)).set64 .rcx ((s.regs.get64 rx).ushiftRight 32)).set64
        .rcx (c32.zeroExtend 64)).get64 r = s.regs.get64 r := fun r h0 h1 => by simp_reg
  have hrx := hfr₁ rx (by grind) (by grind)
  kfrag (mont_red_tail hnodup (b_in := b_in))
    ⟨c32, cf0, by simp_reg, by simp_reg, by rw [hfr₁ rb (by grind) (by grind), hrb],
      hst0, hrx.symm ▸ hc32⟩
  rintro _ ⟨regs', st', r1', r2', r3', b_out, rfl, hcf', hrx', hr1', hr2', hr3', hrb', hfr₂, heq⟩
  rw [hrx, hfr₁ r1 (by grind) (by grind), hfr₁ r2 (by grind) (by grind),
      hfr₁ r3 (by grind) (by grind)] at heq
  rw [hrx] at hrx'
  exact Eventually.done _ ⟨rfl, regs', st', r1', r2', r3', b_out, rfl, hcf', hrx', hr1', hr2',
    hr3', hrb', fun r h0 h1 h2 h3 h4 h5 h6 h7 =>
      (hfr₂ r h0 h1 h2 h3 h4 h5 h6 h7).trans (hfr₁ r h0 h1), heq⟩

end P384.MontCommon
