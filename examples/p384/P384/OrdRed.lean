import P384.MontSep
import P384.OrdSpec
import P384.OrdInstrRules

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

open Kraken (WellFormedLayout Labels)
open Kraken.X64
open P384.MontCommon
open P384.OrdSpec
open P384.OrdInstrRules

namespace P384.OrdRed

local macro "expand_nodup " h:ident : tactic =>
  `(tactic| (
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, and_assoc] at $h:ident
    repeat (rcases $h:ident with ⟨_, $h:ident⟩)))

local macro "rsimp" : tactic =>
  `(tactic| simp (discharger := first | decide | assumption | (symm; assumption)) only
      [get64_set64_self, get64_set64_ne])

local macro "rsimp_at " hs:ident,+ : tactic =>
  `(tactic| simp (discharger := first | decide | assumption | (symm; assumption)) only
      [get64_set64_self, get64_set64_ne] at $[$hs:ident]*)

private theorem ite_pow_int (k : ℕ) (b : Bool) :
    (if b then ((2 ^ k : ℕ) : ℤ) else 0) = 2 ^ k * (if b then (1 : ℤ) else 0) := by
  cases b <;> simp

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

private def ordRedTailProg (rx r1 r2 r3 r4 r5 r6 r7 : Reg64) : Program := ⸨prog|
  subq %rcx, %❰.low r1 .W64❱
  sbbq %❰.low rx .W64❱, %❰.low r2 .W64❱
  sbbq %rdx, %❰.low r3 .W64❱
  sbbq $0, %❰.low r4 .W64❱
  sbbq $0, %❰.low r5 .W64❱
  sbbq $0, %❰.low r6 .W64❱
  sbbq $0, %❰.low r7 .W64❱
  addq %rbx, %❰.low r6 .W64❱
  adcq $0, %❰.low r7 .W64❱
  xorq %❰.low rx .W64❱, %❰.low rx .W64❱
⸩

private theorem ordRedTailProg_spec {L : Labels}
    {rx r1 r2 r3 r4 r5 r6 r7 : Reg64}
    [WellFormedLayout (ordRedTailProg rx r1 r2 r3 r4 r5 r6 r7)]
    (hnodup : ([.rax, .rbx, .rcx, .rdx, rx, r1, r2, r3, r4, r5, r6, r7] : List Reg64).Nodup)
    (x : BitVec 64) :
    FragmentSpec (ordRedTailProg rx r1 r2 r3 r4 r5 r6 r7)
      (fun s =>
        ∃ q1 q2 q3 : BitVec 64,
          s.regs.get64 .rbx = x * nK_bv ∧
          s.regs.get64 .rcx = q1 ∧
          s.regs.get64 rx   = q2 ∧
          s.regs.get64 .rdx = q3 ∧
          (x.toNat : ℤ) + ((x * nK_bv).toNat : ℤ) * (n : ℤ) =
            ((x * nK_bv).toNat : ℤ) * (2 ^ 384 : ℤ) -
              2 ^ 64 * ((q1.toNat + 2 ^ 64 * q2.toNat + 2 ^ 128 * q3.toNat : ℕ) : ℤ) ∧
          x.toNat + 2 ^ 64 *
              ((s.regs.get64 r1).toNat + 2 ^ 64 * (s.regs.get64 r2).toNat +
                2 ^ 128 * (s.regs.get64 r3).toNat + 2 ^ 192 * (s.regs.get64 r4).toNat +
                2 ^ 256 * (s.regs.get64 r5).toNat + 2 ^ 320 * (s.regs.get64 r6).toNat +
                2 ^ 384 * (s.regs.get64 r7).toNat) +
              (x * nK_bv).toNat * n < 2 ^ 512)
      (fun s s' =>
        ∃ (regs' : Reg64s) (st' : StatusFlags) (u1 u2 u3 u4 u5 u6 u7 : BitVec 64),
          s' = { s with regs := regs', status := st' } ∧
          regs'.get64 rx = 0#64 ∧
          regs'.get64 r1 = u1 ∧ regs'.get64 r2 = u2 ∧ regs'.get64 r3 = u3 ∧
          regs'.get64 r4 = u4 ∧ regs'.get64 r5 = u5 ∧ regs'.get64 r6 = u6 ∧ regs'.get64 r7 = u7 ∧
          (∀ r, r ≠ rx → r ≠ r1 → r ≠ r2 → r ≠ r3 → r ≠ r4 → r ≠ r5 → r ≠ r6 → r ≠ r7 →
            regs'.get64 r = s.regs.get64 r) ∧
          2 ^ 64 * ((u1.toNat : ℤ) + 2 ^ 64 * (u2.toNat : ℤ) + 2 ^ 128 * (u3.toNat : ℤ) +
              2 ^ 192 * (u4.toNat : ℤ) + 2 ^ 256 * (u5.toNat : ℤ) +
              2 ^ 320 * (u6.toNat : ℤ) + 2 ^ 384 * (u7.toNat : ℤ)) =
            (x.toNat : ℤ) +
            2 ^ 64 * (((s.regs.get64 r1).toNat : ℤ) + 2 ^ 64 * ((s.regs.get64 r2).toNat : ℤ) +
              2 ^ 128 * ((s.regs.get64 r3).toNat : ℤ) + 2 ^ 192 * ((s.regs.get64 r4).toNat : ℤ) +
              2 ^ 256 * ((s.regs.get64 r5).toNat : ℤ) + 2 ^ 320 * ((s.regs.get64 r6).toNat : ℤ) +
              2 ^ 384 * ((s.regs.get64 r7).toNat : ℤ)) +
            ((x * nK_bv).toNat : ℤ) * (n : ℤ)) L :=
  FragmentSpec.of_addrOf_zero fun s ⟨q1, q2, q3, hrbx, hrcx, hrx, hrdx, hword, hbound⟩ => by
  expand_nodup hnodup
  refine step_sub_rr rfl ?_; intro u1 b1 st1 hst1 hu1
  refine step_sbb_rr rfl ?_; intro u2 b2 st2 hst2 hu2
  refine step_sbb_rr rfl ?_; intro u3 b3 st3 hst3 hu3
  refine step_sbb_ri rfl ?_; intro u4 b4 st4 hst4 hu4
  refine step_sbb_ri rfl ?_; intro u5 b5 st5 hst5 hu5
  refine step_sbb_ri rfl ?_; intro w6 b6 st6 hst6 hw6
  refine step_sbb_ri rfl ?_; intro w7 b7 st7 hst7 hw7
  refine step_add_rr rfl ?_; intro u6 c6 st8 hst8 hu6
  refine step_adc_ri0 rfl ?_; intro u7 c7 st9 hst9 hu7
  refine step_xor_self rfl ?_; intro st10 _
  rsimp_at hu1, hu2, hu3, hu4, hu5, hw6, hw7, hu6, hu7
  simp only [hrcx, hrx, hrdx, hrbx, hst1, hst2, hst3, hst4, hst5, hst6, hst8,
    zero_int64_toBitVec, BitVec.toNat_ofNat, Nat.zero_mod, Nat.cast_zero, sub_zero,
    ite_pow64] at hu1 hu2 hu3 hu4 hu5 hw6 hw7 hu6 hu7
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
  refine Eventually.done _ ⟨rfl, _, st10, u1, u2, u3, u4, u5, u6, u7, rfl,
    by rsimp, by rsimp, by rsimp, by rsimp, by rsimp, by rsimp, by rsimp, by rsimp,
    fun r hrx' h1' h2' h3' h4' h5' h6' h7' => by rsimp,
    by push_cast at hexact; exact hexact⟩

def ordRedAdxProg (rx r1 r2 r3 r4 r5 r6 r7 : Reg64) : Program :=
  ⸨prog|
    movq %❰.low rx .W64❱, %rbx
    imulq .LordK(%rip), %rbx
    movq %rbx, %rdx
    mulxq .LordC+0(%rip), %rax, %rcx
    mulxq .LordC+8(%rip), %rax, %❰.low rx .W64❱
    addq %rax, %rcx
    mulxq .LordC+16(%rip), %rax, %rdx
    adcq %rax, %❰.low rx .W64❱
    adcq $0, %rdx
  ⸩ ++
  ordRedTailProg rx r1 r2 r3 r4 r5 r6 r7

theorem ordRedAdxProg_spec {L : Labels}
    {rx r1 r2 r3 r4 r5 r6 r7 : Reg64}
    [WellFormedLayout (ordRedAdxProg rx r1 r2 r3 r4 r5 r6 r7)]
    (hnodup : ([.rax, .rbx, .rcx, .rdx, rx, r1, r2, r3, r4, r5, r6, r7] : List Reg64).Nodup)
    {lordc lordk : Int64} {Rc Rk : DataMem → Prop}
    (hlordc : L.label? ".LordC" = some lordc)
    (hlordk : L.label? ".LordK" = some lordk) :
    FragmentSpec (ordRedAdxProg rx r1 r2 r3 r4 r5 r6 r7)
      (fun s =>
        (s.dmem =⋆ LordCAt lordc.toBitVec ⋆ Rc) ∧
        (s.dmem =⋆ LordKAt lordk.toBitVec ⋆ Rk) ∧
        (s.regs.get64 rx).toNat + 2 ^ 64 *
            ((s.regs.get64 r1).toNat + 2 ^ 64 * (s.regs.get64 r2).toNat +
              2 ^ 128 * (s.regs.get64 r3).toNat + 2 ^ 192 * (s.regs.get64 r4).toNat +
              2 ^ 256 * (s.regs.get64 r5).toNat + 2 ^ 320 * (s.regs.get64 r6).toNat +
              2 ^ 384 * (s.regs.get64 r7).toNat) +
            ((s.regs.get64 rx) * nK_bv).toNat * n < 2 ^ 512)
      (fun s s' =>
        ∃ (regs' : Reg64s) (st' : StatusFlags) (u1 u2 u3 u4 u5 u6 u7 : BitVec 64),
          s' = { s with regs := regs', status := st' } ∧
          regs'.get64 rx = 0#64 ∧
          regs'.get64 r1 = u1 ∧ regs'.get64 r2 = u2 ∧ regs'.get64 r3 = u3 ∧
          regs'.get64 r4 = u4 ∧ regs'.get64 r5 = u5 ∧ regs'.get64 r6 = u6 ∧ regs'.get64 r7 = u7 ∧
          (∀ r, r ≠ .rax → r ≠ .rbx → r ≠ .rcx → r ≠ .rdx →
            r ≠ rx → r ≠ r1 → r ≠ r2 → r ≠ r3 → r ≠ r4 → r ≠ r5 → r ≠ r6 → r ≠ r7 →
            regs'.get64 r = s.regs.get64 r) ∧
          2 ^ 64 * ((u1.toNat : ℤ) + 2 ^ 64 * (u2.toNat : ℤ) + 2 ^ 128 * (u3.toNat : ℤ) +
              2 ^ 192 * (u4.toNat : ℤ) + 2 ^ 256 * (u5.toNat : ℤ) +
              2 ^ 320 * (u6.toNat : ℤ) + 2 ^ 384 * (u7.toNat : ℤ)) =
            ((s.regs.get64 rx).toNat : ℤ) +
            2 ^ 64 * (((s.regs.get64 r1).toNat : ℤ) + 2 ^ 64 * ((s.regs.get64 r2).toNat : ℤ) +
              2 ^ 128 * ((s.regs.get64 r3).toNat : ℤ) + 2 ^ 192 * ((s.regs.get64 r4).toNat : ℤ) +
              2 ^ 256 * ((s.regs.get64 r5).toNat : ℤ) + 2 ^ 320 * ((s.regs.get64 r6).toNat : ℤ) +
              2 ^ 384 * ((s.regs.get64 r7).toNat : ℤ)) +
            (((s.regs.get64 rx) * nK_bv).toNat : ℤ) * (n : ℤ)) L :=
  FragmentSpec.of_addrOf_zero fun s ⟨hmem_c, hmem_k, hbound⟩ => by
  let x := s.regs.get64 rx
  refine step_mov_rr rfl ?_; dsimp only [Nat.reduceAdd]
  refine step_imulq_r_rip rfl hlordk hmem_k ?_; intro st1; rw [get64_set64_self]; dsimp only [Nat.reduceAdd]
  refine step_mov_rr rfl ?_; rw [get64_set64_self]; dsimp only [Nat.reduceAdd]
  refine step_mulxq_r_rip rfl hlordc (by rw [norm_off0]; exact lordC_p0 hmem_c) ?_
  intro p0 c0 hm0; dsimp only [Nat.reduceAdd]
  refine step_mulxq_r_rip rfl hlordc (by rw [norm_off8]; exact lordC_p1 hmem_c) ?_
  intro p1 c1 hm1; dsimp only [Nat.reduceAdd]
  refine step_add_rr rfl ?_; intro q1 k1 st2 hst2 hq1; dsimp only [Nat.reduceAdd]
  refine step_mulxq_r_rip rfl hlordc (by rw [norm_off16]; exact lordC_p2 hmem_c) ?_
  intro p2 c2 hm2; dsimp only [Nat.reduceAdd]
  refine step_adc_rr rfl ?_; intro q2 k2 st3 hst3 hq2; dsimp only [Nat.reduceAdd]
  refine step_adc_ri0 rfl ?_; intro q3 k3 st4 hst4 hq3; dsimp only [Nat.reduceAdd]
  have hnodup' := hnodup
  expand_nodup hnodup'
  rsimp_at hm0, hm1, hm2, hq1, hq2, hq3
  simp only [hst2, hst3, ite_pow64] at hq1 hq2 hq3
  let prodNat : ℕ := p0.toNat + 2 ^ 64 * q1.toNat + 2 ^ 128 * q2.toNat + 2 ^ 192 * q3.toNat
  have hprod_ov : (prodNat : ℤ) + (if k3 then ((2 ^ 256 : ℕ) : ℤ) else 0) =
      (((x * nK_bv).toNat * nC : ℕ) : ℤ) := by
    rw [ite_pow_int 256 k3]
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
  set regsMid := ((((((((((((s.regs.set64 .rbx x).set64 .rbx (x * nK_bv)).set64
    .rdx (x * nK_bv)).set64 .rax p0).set64 .rcx c0).set64 .rax p1).set64 rx c1).set64
    .rcx q1).set64 .rax p2).set64 .rdx c2).set64 rx q2).set64 .rdx q3)
  have hpres : ∀ r, r ≠ .rax → r ≠ .rbx → r ≠ .rcx → r ≠ .rdx → r ≠ rx →
      regsMid.get64 r = s.regs.get64 r := by
    intro r ha hb hc hd hx'; dsimp only [regsMid]; rsimp
  kfrag (ordRedTailProg_spec hnodup x) (by
    refine ⟨q1, q2, q3, by dsimp only [regsMid]; rsimp, by dsimp only [regsMid]; rsimp,
      by dsimp only [regsMid]; rsimp, by dsimp only [regsMid]; rsimp, hword, ?_⟩
    simp (discharger := first | decide | assumption | (symm; assumption)) only [hpres]
    exact hbound)
  intro s' ⟨regs', st', u1, u2, u3, u4, u5, u6, u7, hs', hrx', h1', h2', h3', h4', h5', h6', h7', hfr, heq⟩
  simp (discharger := first | decide | assumption | (symm; assumption)) only [hpres] at heq
  exact Eventually.done _ ⟨rfl, regs', st', u1, u2, u3, u4, u5, u6, u7, hs', hrx',
    h1', h2', h3', h4', h5', h6', h7',
    fun r ha hb hc hd hx'' h1'' h2'' h3'' h4'' h5'' h6'' h7'' =>
      (hfr r hx'' h1'' h2'' h3'' h4'' h5'' h6'' h7'').trans (hpres r ha hb hc hd hx''),
    heq⟩

def ordRedNohwProg (rx r1 r2 r3 r4 r5 r6 r7 : Reg64) : Program :=
  ⸨prog|
    movq %❰.low rx .W64❱, %rbx
    imulq .LordK(%rip), %rbx
    movq %rbx, %rax
    mulq .LordC+0(%rip)
    movq %rdx, %rcx
    movq %rbx, %rax
    mulq .LordC+8(%rip)
    addq %rax, %rcx
    adcq $0, %rdx
    movq %rdx, %❰.low rx .W64❱
    movq %rbx, %rax
    mulq .LordC+16(%rip)
    addq %rax, %❰.low rx .W64❱
    adcq $0, %rdx
  ⸩ ++
  ordRedTailProg rx r1 r2 r3 r4 r5 r6 r7

theorem ordRedNohwProg_spec {L : Labels}
    {rx r1 r2 r3 r4 r5 r6 r7 : Reg64}
    [WellFormedLayout (ordRedNohwProg rx r1 r2 r3 r4 r5 r6 r7)]
    (hnodup : ([.rax, .rbx, .rcx, .rdx, rx, r1, r2, r3, r4, r5, r6, r7] : List Reg64).Nodup)
    {lordc lordk : Int64} {Rc Rk : DataMem → Prop}
    (hlordc : L.label? ".LordC" = some lordc)
    (hlordk : L.label? ".LordK" = some lordk) :
    FragmentSpec (ordRedNohwProg rx r1 r2 r3 r4 r5 r6 r7)
      (fun s =>
        (s.dmem =⋆ LordCAt lordc.toBitVec ⋆ Rc) ∧
        (s.dmem =⋆ LordKAt lordk.toBitVec ⋆ Rk) ∧
        (s.regs.get64 rx).toNat + 2 ^ 64 *
            ((s.regs.get64 r1).toNat + 2 ^ 64 * (s.regs.get64 r2).toNat +
              2 ^ 128 * (s.regs.get64 r3).toNat + 2 ^ 192 * (s.regs.get64 r4).toNat +
              2 ^ 256 * (s.regs.get64 r5).toNat + 2 ^ 320 * (s.regs.get64 r6).toNat +
              2 ^ 384 * (s.regs.get64 r7).toNat) +
            ((s.regs.get64 rx) * nK_bv).toNat * n < 2 ^ 512)
      (fun s s' =>
        ∃ (regs' : Reg64s) (st' : StatusFlags) (u1 u2 u3 u4 u5 u6 u7 : BitVec 64),
          s' = { s with regs := regs', status := st' } ∧
          regs'.get64 rx = 0#64 ∧
          regs'.get64 r1 = u1 ∧ regs'.get64 r2 = u2 ∧ regs'.get64 r3 = u3 ∧
          regs'.get64 r4 = u4 ∧ regs'.get64 r5 = u5 ∧ regs'.get64 r6 = u6 ∧ regs'.get64 r7 = u7 ∧
          (∀ r, r ≠ .rax → r ≠ .rbx → r ≠ .rcx → r ≠ .rdx →
            r ≠ rx → r ≠ r1 → r ≠ r2 → r ≠ r3 → r ≠ r4 → r ≠ r5 → r ≠ r6 → r ≠ r7 →
            regs'.get64 r = s.regs.get64 r) ∧
          2 ^ 64 * ((u1.toNat : ℤ) + 2 ^ 64 * (u2.toNat : ℤ) + 2 ^ 128 * (u3.toNat : ℤ) +
              2 ^ 192 * (u4.toNat : ℤ) + 2 ^ 256 * (u5.toNat : ℤ) +
              2 ^ 320 * (u6.toNat : ℤ) + 2 ^ 384 * (u7.toNat : ℤ)) =
            ((s.regs.get64 rx).toNat : ℤ) +
            2 ^ 64 * (((s.regs.get64 r1).toNat : ℤ) + 2 ^ 64 * ((s.regs.get64 r2).toNat : ℤ) +
              2 ^ 128 * ((s.regs.get64 r3).toNat : ℤ) + 2 ^ 192 * ((s.regs.get64 r4).toNat : ℤ) +
              2 ^ 256 * ((s.regs.get64 r5).toNat : ℤ) + 2 ^ 320 * ((s.regs.get64 r6).toNat : ℤ) +
              2 ^ 384 * ((s.regs.get64 r7).toNat : ℤ)) +
            (((s.regs.get64 rx) * nK_bv).toNat : ℤ) * (n : ℤ)) L :=
  FragmentSpec.of_addrOf_zero fun s ⟨hmem_c, hmem_k, hbound⟩ => by
  have hnodup' := hnodup
  expand_nodup hnodup'
  let x := s.regs.get64 rx
  refine step_mov_rr rfl ?_
  refine step_imulq_r_rip rfl hlordk hmem_k ?_; intro st1; rw [get64_set64_self]
  refine step_mov_rr rfl ?_; rw [get64_set64_self]
  refine step_mulq_rip rfl hlordc (by rw [norm_off0]; exact lordC_p0 hmem_c) ?_
  intro p0 c0 st2 hm0
  refine step_mov_rr rfl ?_; rw [get64_set64_self]
  refine step_mov_rr rfl ?_; rsimp
  refine step_mulq_rip rfl hlordc (by rw [norm_off8]; exact lordC_p1 hmem_c) ?_
  intro p1 c1 st3 hm1
  refine step_add_rr rfl ?_; intro q1 k1 st4 hst4 hq1
  refine step_adc_ri0 rfl ?_; intro d1 e1 st5 hst5 hd1
  refine step_mov_rr rfl ?_; rw [get64_set64_self]
  refine step_mov_rr rfl ?_; rsimp
  refine step_mulq_rip rfl hlordc (by rw [norm_off16]; exact lordC_p2 hmem_c) ?_
  intro p2 c2 st6 hm2
  refine step_add_rr rfl ?_; intro q2 k2 st7 hst7 hq2
  refine step_adc_ri0 rfl ?_; intro q3 e2 st8 hst8 hq3
  rsimp_at hm0, hm1, hm2, hq1, hd1, hq2, hq3
  simp only [hst4, hst7, ite_pow64] at hq1 hd1 hq2 hq3
  have hmid1_ov : ((q1.toNat + 2 ^ 64 * d1.toNat : ℕ) : ℤ) +
      (if e1 then ((2 ^ 128 : ℕ) : ℤ) else 0) =
      ((c0.toNat + (x * nK_bv).toNat * nC1.toNat : ℕ) : ℤ) := by
    rw [ite_pow_int 128 e1]; push_cast; linear_combination hq1 + 2 ^ 64 * hd1 + hm1
  have hmid1 := ord_no_ov1 hmid1_ov (ord_mul_add_lt c0.isLt (x * nK_bv).isLt nC1.isLt)
  have hmid2_ov : ((q2.toNat + 2 ^ 64 * q3.toNat : ℕ) : ℤ) +
      (if e2 then ((2 ^ 128 : ℕ) : ℤ) else 0) =
      ((d1.toNat + (x * nK_bv).toNat * nC2.toNat : ℕ) : ℤ) := by
    rw [ite_pow_int 128 e2]; push_cast; linear_combination hq2 + 2 ^ 64 * hq3 + hm2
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
    intro r ha hb hc hd hx'; dsimp only [regsMid]; rsimp
  kfrag (ordRedTailProg_spec hnodup x) (by
    refine ⟨q1, q2, q3, by dsimp only [regsMid]; rsimp, by dsimp only [regsMid]; rsimp,
      by dsimp only [regsMid]; rsimp, by dsimp only [regsMid]; rsimp, hword, ?_⟩
    simp (discharger := first | decide | assumption | (symm; assumption)) only [hpres]
    exact hbound)
  intro s' ⟨regs', st', u1, u2, u3, u4, u5, u6, u7, hs', hrx', h1', h2', h3', h4', h5', h6', h7', hfr, heq⟩
  simp (discharger := first | decide | assumption | (symm; assumption)) only [hpres] at heq
  exact Eventually.done _ ⟨rfl, regs', st', u1, u2, u3, u4, u5, u6, u7, hs', hrx',
    h1', h2', h3', h4', h5', h6', h7',
    fun r ha hb hc hd hx'' h1'' h2'' h3'' h4'' h5'' h6'' h7'' =>
      (hfr r hx'' h1'' h2'' h3'' h4'' h5'' h6'' h7'').trans (hpres r ha hb hc hd hx''),
    heq⟩

end P384.OrdRed
