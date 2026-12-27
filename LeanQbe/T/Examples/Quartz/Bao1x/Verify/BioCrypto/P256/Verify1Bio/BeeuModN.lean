/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio.FieldOps

/-!
# Binary Extended Euclidean Modular Inverse mod `n256` (`Verify1Bio.BeeuModN`)

Symbolic verification over `Eventually verifyStep` of:
- `halve_pair` (`0x678..0x6b0`): shifts out all factors of 2 from `u` while halving `x` mod `n256`.
- `beeu_inv_n` (`0x6b0..0x760`): computes `s⁻¹ mod n256 = ordInvChain s` for `1 ≤ s < n256`
  in a 128-byte workspace `[u, v, x1, x2]` using 32 B stack (`16 B` self + `16 B` `halve_pair`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio

open Kraken.RISCV
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Elementary Number-Theoretic Helpers for BEEU mod `n256` -/

private theorem n256_odd : n256 % 2 = 1 := by decide
private theorem n256_gt_one : 1 < n256 := by decide
private theorem n256_lt_pow256 : n256 < 2 ^ 256 := by decide

private theorem gcd_s_n256 {s : Nat} (hs1 : 1 ≤ s) (hsn : s < n256) : Nat.gcd s n256 = 1 := by
  have hinv := ordInv_mul_eq_one (a := s) (by rw [Nat.mod_eq_of_lt hsn]; omega)
  unfold ordMul at hinv
  have hdiv : Nat.gcd s n256 ∣ ordInv s * s := Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_left s n256) _
  have hdn : Nat.gcd s n256 ∣ n256 * (ordInv s * s / n256) :=
    Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_right s n256) _
  have hmod : ordInv s * s = n256 * (ordInv s * s / n256) + (ordInv s * s) % n256 :=
    (Nat.div_add_mod _ _).symm
  rw [hinv] at hmod
  have h1 : Nat.gcd s n256 ∣ 1 := (Nat.dvd_add_right hdn).mp (hmod ▸ hdiv)
  exact Nat.eq_one_of_dvd_one h1

private theorem mod_n256_cancel_two {a b : Nat} (h : (2 * a) % n256 = (2 * b) % n256) :
    a % n256 = b % n256 := by
  let inv2 := (n256 + 1) / 2
  have h2 : (inv2 * 2) % n256 = 1 := by decide
  have hmul : (inv2 * ((2 * a) % n256)) % n256 = (inv2 * ((2 * b) % n256)) % n256 := by rw [h]
  rw [Nat.mul_mod_mod, Nat.mul_mod_mod, ← Nat.mul_assoc, ← Nat.mul_assoc,
    Nat.mul_mod (inv2 * 2) a, Nat.mul_mod (inv2 * 2) b, h2, Nat.one_mul, Nat.one_mul,
    Nat.mod_mod, Nat.mod_mod] at hmul
  exact hmul

private theorem mod_n256_cancel_add {a b c : Nat} (h : (a + c) % n256 = (b + c) % n256) :
    a % n256 = b % n256 := by
  have h1 : (a % n256 + c % n256) % n256 = (b % n256 + c % n256) % n256 := by
    rw [← Nat.add_mod, ← Nat.add_mod]
    exact h
  have ha := Nat.mod_lt a n256_pos
  have hb := Nat.mod_lt b n256_pos
  have hc := Nat.mod_lt c n256_pos
  have hred : ∀ x y, x < n256 → y < n256 →
      (x + y) % n256 = if x + y < n256 then x + y else x + y - n256 := by
    intro x y hx hy
    by_cases hlt : x + y < n256
    · rw [ite_eq_left hlt, Nat.mod_eq_of_lt hlt]
    · rw [ite_eq_right hlt, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hred _ _ ha hc, hred _ _ hb hc] at h1
  split at h1 <;> split at h1 <;> omega

private theorem halve_step_math {u u' x x' s : Nat}
    (_huEven : u % 2 = 0) (hu' : 2 * u' = u) (hxLt : x < n256)
    (hinv : (x * s) % n256 = u % n256)
    (hxStep : 2 * x' = x ∨ 2 * x' = x + n256) :
    x' < n256 ∧ (x' * s) % n256 = u' % n256 := by
  refine ⟨by rcases hxStep with h | h <;> omega, ?_⟩
  apply mod_n256_cancel_two
  rw [← Nat.mul_assoc]
  rcases hxStep with h | h
  · rw [h, hinv, ← hu']
  · rw [h, Nat.add_mul, Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod, hinv, ← hu']

private theorem sub_step_math {hi lo xhi xlo x' s : Nat}
    (hlt : lo < hi) (hxhi : xhi < n256) (hxlo : xlo < n256)
    (hinvH : (xhi * s) % n256 = hi % n256) (hinvL : (xlo * s) % n256 = lo % n256)
    (hxEq : (xlo ≤ xhi ∧ x' = xhi - xlo) ∨ (xhi < xlo ∧ x' = xhi + n256 - xlo)) :
    x' < n256 ∧ (x' * s) % n256 = (hi - lo) % n256 := by
  refine ⟨by rcases hxEq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega, ?_⟩
  apply mod_n256_cancel_add (c := lo)
  rw [Nat.sub_add_cancel (Nat.le_of_lt hlt), ← hinvH, Nat.add_mod (x' * s) lo, ← hinvL,
    ← Nat.add_mod, ← Nat.add_mul]
  rcases hxEq with ⟨hle, rfl⟩ | ⟨hgt, rfl⟩
  · rw [Nat.sub_add_cancel hle]
  · rw [Nat.sub_add_cancel (by omega : xlo ≤ xhi + n256), Nat.add_mul, Nat.add_mod,
      Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]

private theorem gcd_div_pow2 {u u' v k : Nat} (hg : Nat.gcd u v = 1) (h : u = 2 ^ k * u') :
    Nat.gcd u' v = 1 := by
  have hd : Nat.gcd u' v ∣ u :=
    Nat.dvd_trans (Nat.gcd_dvd_left u' v) ⟨2 ^ k, by rw [Nat.mul_comm, h]⟩
  have h1 : Nat.gcd u' v ∣ Nat.gcd u v := Nat.dvd_gcd hd (Nat.gcd_dvd_right u' v)
  rw [hg] at h1
  exact Nat.eq_one_of_dvd_one h1

private theorem gcd_sub_of_lt {a b : Nat} (h : b < a) : Nat.gcd (a - b) b = Nat.gcd a b := by
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right (a - b) b)
    have h1 := Nat.dvd_add (Nat.gcd_dvd_left (a - b) b) (Nat.gcd_dvd_right (a - b) b)
    rwa [Nat.sub_add_cancel (Nat.le_of_lt h)] at h1
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right a b)
    have h1 : Nat.gcd a b ∣ (a - b) + b := by
      rw [Nat.sub_add_cancel (Nat.le_of_lt h)]
      exact Nat.gcd_dvd_left a b
    exact (Nat.dvd_add_left (Nat.gcd_dvd_right a b)).mp h1

private theorem beeu_neq_after_halve {u v u' v' ku kv : Nat}
    (hg : Nat.gcd u v = 1) (hu1 : u ≠ 1) (hv1 : v ≠ 1)
    (hu : u = 2 ^ ku * u') (hv : v = 2 ^ kv * v') : u' ≠ v' := by
  intro heq
  have hg1 : Nat.gcd u' v = 1 := gcd_div_pow2 hg hu
  have hg2 : Nat.gcd v' u' = 1 := gcd_div_pow2 (by rw [Nat.gcd_comm]; exact hg1) hv
  rw [heq, Nat.gcd_self] at hg2
  have hu'1 : u' = 1 := heq.trans hg2
  rw [hu'1, Nat.mul_one] at hu
  rw [hg2, Nat.mul_one] at hv
  have hku : 1 ≤ ku := by
    cases ku with
    | zero => simp at hu; exact absurd hu hu1
    | succ _ => omega
  have hkv : 1 ≤ kv := by
    cases kv with
    | zero => simp at hv; exact absurd hv hv1
    | succ _ => omega
  have h2u : 2 ∣ u := by
    rw [hu, show ku = (ku - 1) + 1 by omega, Nat.pow_succ]
    exact Nat.dvd_mul_left 2 _
  have h2v : 2 ∣ v := by
    rw [hv, show kv = (kv - 1) + 1 by omega, Nat.pow_succ]
    exact Nat.dvd_mul_left 2 _
  have h21 : 2 ∣ 1 := hg ▸ Nat.dvd_gcd h2u h2v
  omega

private theorem evalWords32_mod2 {xs : List (BitVec 32)} (hlen : xs.length = 8) :
    evalWords32 xs % 2 = (xs[0]'(by omega)).toNat % 2 := by
  rcases xs with _ | ⟨x0, rest⟩
  · simp at hlen
  · rw [evalWords32_cons, List.getElem_cons_zero]
    have : 2 ^ 32 = 2 * 2 ^ 31 := by decide
    rw [this, Nat.mul_assoc]
    omega

private theorem bv32_andi1_eq_zero_iff (w : BitVec 32) :
    (w &&& (1 : Int64).toBitVec.setWidth 32 = 0#32) ↔ w.toNat % 2 = 0 := by
  rw [bv32_pos1]
  have htoNat : (w &&& 1#32).toNat = w.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 by decide, Nat.and_one_is_mod]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [htoNat, show (0#32 : BitVec 32).toNat = 0 by decide] at this
    exact this
  · intro h
    exact BitVec.eq_of_toNat_eq (by rw [htoNat, h]; rfl)

private theorem bv32_sub16 (sp : BitVec 32) :
    sp + (-16 : Int64).toBitVec.setWidth 32 = sp - 16#32 := by
  have h : (-16 : Int64).toBitVec.setWidth 32 = -16#32 := by decide
  rw [h, BitVec.sub_eq_add_neg]

private theorem bv32_sub16_add16 (sp : BitVec 32) :
    (sp - 16#32) + (16 : Int64).toBitVec.setWidth 32 = sp := by
  have h : (16 : Int64).toBitVec.setWidth 32 = 16#32 := by decide
  rw [h, BitVec.sub_eq_add_neg, BitVec.add_assoc, show (-16#32 : BitVec 32) + 16#32 =
    0#32 by decide,
    BitVec.add_zero]

private theorem bv32_add_imm (base : BitVec 32) (n : Nat) (_hn : n < 2 ^ 32) :
    base + (Int64.ofNat n).toBitVec.setWidth 32 = base + BitVec.ofNat 32 n := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  change ((BitVec.ofNat 64 n).setWidth 32).toNat = (BitVec.ofNat 32 n).toNat
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

private theorem framePreserved_idx' {base : BitVec 32} {n k : Nat} {F : Mem 32 → Prop}
    {dm : Mem 32} {v : Int} (hF : FramePreserved base n F) (hfit : base.toNat + 4 * n ≤ 2 ^ 32)
    (hk : k < n) (hFd : F dm) :
    F (Mem.storeInt dm (base + BitVec.ofNat 32 (4 * k)) 4 v) := by
  have ha : (base + BitVec.ofNat 32 (4 * k)).toNat = base.toNat + 4 * k := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  exact hF dm _ v hFd (by rw [ha]; omega) (by rw [ha]; omega)

/-! ## 2. `halve_pair` (`0x678..0x6b0`) Specification -/

private theorem halve_pair_loop {uPtr xPtr sp16 : BitVec 32} {s retPc : Nat}
    {stk : List (BitVec 32)} {R F : Mem 32 → Prop} {post : MachineState 32 → Prop}
    (hstkLen : stk.length = 4) (hretEven : retPc % 2 = 0) (hretLt : retPc < 2 ^ 32)
    (huAl : uPtr.toNat % 4 = 0) (huFit : uPtr.toNat + 32 ≤ 2 ^ 32)
    (hxAl : xPtr.toNat % 4 = 0) (hxFit : xPtr.toNat + 32 ≤ 2 ^ 32)
    (hspAl : sp16.toNat % 4 = 0) (hspFit : sp16.toNat + 16 ≤ 2 ^ 32)
    (hstkRa : stk[0]'(by omega) = BitVec.ofNat 32 retPc)
    (hstkU : stk[1]'(by omega) = uPtr) (hstkX : stk[2]'(by omega) = xPtr)
    (hFu : FramePreserved uPtr 8 F) (hFx : FramePreserved xPtr 8 F)
    (huDisjRo : 0x0d24 ≤ uPtr.toNat ∧ uPtr.toNat + 32 ≤ 0x1000)
    (hxDisjRo : 0x0d24 ≤ xPtr.toNat ∧ xPtr.toNat + 32 ≤ 0x1000) :
    ∀ (uVal : Nat) (d : MachineData 32) (uWs xWs : List (BitVec 32)),
      evalWords32 uWs = uVal → 0 < uVal →
      uWs.length = 8 → xWs.length = 8 →
      evalWords32 xWs < n256 → (evalWords32 xWs * s) % n256 = uVal % n256 →
      d.regs.get .x2 = sp16 →
      (d.dmem =⋆ WordsAt sp16 stk ⋆ (WordsAt uPtr uWs ⋆ (WordsAt xPtr xWs ⋆ R))) →
      HasVerifyRodata d.dmem → F d.dmem →
      (∀ (d' : MachineData 32) (uOut xOut : List (BitVec 32)) (k : Nat),
        uOut.length = 8 → xOut.length = 8 →
        uVal = 2 ^ k * evalWords32 uOut → 0 < evalWords32 uOut → evalWords32 uOut % 2 = 1 →
        evalWords32 xOut < n256 → (evalWords32 xOut * s) % n256 = evalWords32 uOut % n256 →
        d'.regs.get .x2 = sp16 + 16#32 →
        (d'.dmem =⋆ WordsAt sp16 stk ⋆ (WordsAt uPtr uOut ⋆ (WordsAt xPtr xOut ⋆ R))) →
        HasVerifyRodata d'.dmem → F d'.dmem →
        post ⟨d', Int64.ofNat retPc⟩) →
      Eventually verifyStep post ⟨d, Int64.ofNat 0x680⟩ := by
  intro uVal
  refine Nat.strongRecOn uVal fun uVal ih d uWs xWs huVal huPos huLen hxLen hxLt hinv hsp hmem hro
    hFd hpost => ?_
  have hstkHas : MemHasWords d.dmem sp16 stk := memHasWords_of_sep hmem (by rw [hstkLen]; decide)
  have huMem : d.dmem =⋆ WordsAt uPtr uWs ⋆ (WordsAt sp16 stk ⋆ (WordsAt xPtr xWs ⋆ R)) := by
    have h := Std.ExtHashMap.sep_comm_l (WordsAt sp16 stk) (WordsAt uPtr uWs) (WordsAt xPtr xWs ⋆ R)
    exact h ▸ hmem
  have huHas : MemHasWords d.dmem uPtr uWs := memHasWords_of_sep huMem (by rw [huLen]; decide)
  have hldStk : ∀ k (hk : k < 4),
      MemHasU32 d.dmem (sp16 + BitVec.ofNat 32 (4 * k)) (stk[k]'(by omega)) :=
    fun k hk => memHasWords_idx hstkHas (by rw [hstkLen]; decide) (by omega)
  refine verifyStep_lw (pc := 0x680) (sz := 2) (rd := .x10) (rs1 := .x2) (off := 4) (v := uPtr)
    (by decide) (by rw [hsp, bv32_pos4, ← hstkU]; exact hldStk 1 (by decide))
    (by rw [hsp, bv32_pos4]; exact aligned_base_idx (k := 1) hspAl (by omega)) ?_
  refine verifyStep_lw (pc := 0x682) (sz := 2) (rd := .x13) (rs1 := .x10) (off := 0)
    (v := uWs[0]'(by omega)) (by decide)
    (by vreg_norm; rw [bv32_add_zero_i64]
        have h := memHasWords_idx huHas (by rw [huLen]; decide) (i := 0) (by omega)
        simpa using h)
    (by vreg_norm; rw [bv32_add_zero_i64]; exact isAligned_w32_of_mod huAl) ?_
  refine verifyStep_alu (pc := 0x684) (sz := 2) (op := .ANDI .x13 .x13 (.int64 1))
    (by decide) rfl ?_
  refine verifyStep_bne (pc := 0x686) (sz := 2) (tgt := 0x6aa) (rs1 := .x13) (rs2 := .x0) (off :=
    36)
    (by decide) (by decide) (by decide) (by decide) ?_
  vreg_norm
  by_cases huOdd : (uWs[0]'(by omega)).toNat % 2 = 1
  · have hne : (uWs[0]'(by omega) &&& (1 : Int64).toBitVec.setWidth 32) ≠ 0#32 := by
      intro h; have := (bv32_andi1_eq_zero_iff _).mp h; omega
    simp only [hne, not_false_eq_true, ↓reduceIte]
    refine verifyStep_lw (pc := 0x6aa) (sz := 2) (rd := .x1) (rs1 := .x2) (off := 0)
      (v := BitVec.ofNat 32 retPc) (by decide)
      (by vreg_norm; rw [hsp, bv32_add_zero_i64, ← hstkRa]
          simpa using hldStk 0 (by decide))
      (by vreg_norm; rw [hsp, bv32_add_zero_i64]; exact isAligned_w32_of_mod hspAl) ?_
    refine verifyStep_alu (pc := 0x6ac) (sz := 2) (op := .ADDI .x2 .x2 (.int64 16))
      (by decide) rfl ?_
    refine verifyStep_jalr0 (pc := 0x6ae) (sz := 2) (rd := .x0) (rs1 := .x1) (retPc := retPc)
      (by decide) (by vreg_norm) hretEven hretLt ?_
    refine .done _ (hpost _ uWs xWs 0 huLen hxLen (by simp [huVal]) (by omega)
      (by rw [evalWords32_mod2 huLen]; exact huOdd) hxLt (by rw [huVal]; exact hinv)
      (by vreg_norm; rw [hsp, show (16 : Int64).toBitVec.setWidth 32 = 16#32 by decide])
      hmem hro hFd)
  · have huEven0 : (uWs[0]'(by omega)).toNat % 2 = 0 := by omega
    have huEven : uVal % 2 = 0 := by rw [← huVal, evalWords32_mod2 huLen]; exact huEven0
    have heq0 : uWs[0]'(by omega) &&& (1 : Int64).toBitVec.setWidth 32 = 0#32 :=
      (bv32_andi1_eq_zero_iff _).mpr huEven0
    simp only [heq0, not_true_eq_false, ↓reduceIte]
    refine verifyStep_alu (pc := 0x688) (sz := 2) (op := .ADDI .x11 .x0 (.int64 0))
      (by decide) rfl ?_
    refine verifyStep_jal (pc := 0x68a) (sz := 2) (tgt := 0x5d4) (rd := .x1) (off := -182)
      (by decide) (by decide) (by decide) (by decide) ?_
    let Fro : Mem 32 → Prop := fun dm => F dm ∧ HasVerifyRodata dm
    have hFuRo : FramePreserved uPtr 8 Fro :=
      framePreserved_and hFu (framePreserved_rodata huDisjRo.1 huDisjRo.2)
    have hFxRo : FramePreserved xPtr 8 Fro :=
      framePreserved_and hFx (framePreserved_rodata hxDisjRo.1 hxDisjRo.2)
    refine eventually_verifyStep_join (shr1_8_spec (retPc := 0x68c) (cin0 :=
      0#32) huLen (by decide) (by decide) (by decide)
      huAl huFit hFuRo (by vreg_norm) (by vreg_norm) (by vreg_norm; exact bv32_pos0)
      huMem ⟨hFd, hro⟩ fun d1 u1 cout1 hu1Len hcout1 hu1Eq hlp1 _ _ hmem1 hFro1 => ?_)
    have hsp1 : d1.regs.get .x2 = sp16 := by rw [hlp1.1]; vreg_norm; exact hsp
    have hu1Half : 2 * evalWords32 u1 = uVal := by
      rw [show (0#32 : BitVec 32).toNat = 0 by decide, Nat.zero_mul, Nat.add_zero, huVal] at hu1Eq
      omega
    have hu1Lt : evalWords32 u1 < uVal := by omega
    have hu1Pos : 0 < evalWords32 u1 := by omega
    have hmem1' : d1.dmem =⋆ WordsAt sp16 stk ⋆ (WordsAt uPtr u1 ⋆ (WordsAt xPtr xWs ⋆ R)) := by
      have h := Std.ExtHashMap.sep_comm_l (WordsAt uPtr u1) (WordsAt sp16 stk) (WordsAt xPtr xWs ⋆
        R)
      exact h ▸ hmem1
    have hxMem1 : d1.dmem =⋆ WordsAt xPtr xWs ⋆ (WordsAt sp16 stk ⋆ (WordsAt uPtr u1 ⋆ R)) := by
      have h1 := Std.ExtHashMap.sep_comm_l (WordsAt uPtr u1) (WordsAt xPtr xWs) R
      have h2 := Std.ExtHashMap.sep_comm_l (WordsAt sp16 stk) (WordsAt xPtr xWs) (WordsAt uPtr u1 ⋆
        R)
      rw [h1] at hmem1'
      exact h2 ▸ hmem1'
    have hstkHas1 : MemHasWords d1.dmem sp16 stk :=
      memHasWords_of_sep hmem1' (by rw [hstkLen]; decide)
    have hxHas1 : MemHasWords d1.dmem xPtr xWs := memHasWords_of_sep hxMem1 (by rw [hxLen]; decide)
    refine verifyStep_lw (pc := 0x68c) (sz := 2) (rd := .x10) (rs1 := .x2) (off := 8) (v := xPtr)
      (by decide)
      (by rw [hsp1, bv32_pos8, ← hstkX]
          exact memHasWords_idx hstkHas1 (by rw [hstkLen]; decide) (i := 2) (by omega))
      (by rw [hsp1, bv32_pos8]; exact aligned_base_idx (k := 2) hspAl (by omega)) ?_
    refine verifyStep_lw (pc := 0x68e) (sz := 2) (rd := .x13) (rs1 := .x10) (off := 0)
      (v := xWs[0]'(by omega)) (by decide)
      (by vreg_norm; rw [bv32_add_zero_i64]
          have h := memHasWords_idx hxHas1 (by rw [hxLen]; decide) (i := 0) (by omega)
          simpa using h)
      (by vreg_norm; rw [bv32_add_zero_i64]; exact isAligned_w32_of_mod hxAl) ?_
    refine verifyStep_aluRun (pc := 0x690) (n := 2) (pcEnd := 0x694)
      (ops := [(0x690, .ANDI .x13 .x13 (.int64 1)), (0x692, .ADDI .x11 .x0 (.int64 0))])
      (by decide) ?_
    refine verifyStep_beq (pc := 0x694) (sz := 2) (tgt := 0x6a6) (rs1 := .x13) (rs2 := .x0) (off :=
      18)
      (by decide) (by decide) (by decide) (by decide) ?_
    vreg_norm
    by_cases hxEven0 : (xWs[0]'(by omega)).toNat % 2 = 0
    · have hxEv : xWs[0]'(by omega) &&& (1 : Int64).toBitVec.setWidth 32 = 0#32 :=
        (bv32_andi1_eq_zero_iff _).mpr hxEven0
      simp only [hxEv, ↓reduceIte]
      refine verifyStep_jal (pc := 0x6a6) (sz := 2) (tgt := 0x5d4) (rd := .x1) (off := -210)
        (by decide) (by decide) (by decide) (by decide) ?_
      refine eventually_verifyStep_join (shr1_8_spec (retPc := 0x6a8) (cin0 :=
        0#32) hxLen (by decide) (by decide) (by decide)
        hxAl hxFit hFxRo (by vreg_norm) (by vreg_norm) (by vreg_norm; exact bv32_pos0)
        hxMem1 hFro1 fun d2 x1 cout2 hx1Len hcout2 hx1Eq hlp2 _ _ hmem2 hFro2 => ?_)
      refine verifyStep_jal (pc := 0x6a8) (sz := 2) (tgt := 0x680) (rd := .x0) (off := -40)
        (by decide) (by decide) (by decide) (by decide) ?_
      have hxEven : evalWords32 xWs % 2 = 0 := by rw [evalWords32_mod2 hxLen]; exact hxEven0
      have hxHalf : 2 * evalWords32 x1 = evalWords32 xWs := by
        rw [show (0#32 : BitVec 32).toNat = 0 by decide, Nat.zero_mul, Nat.add_zero] at hx1Eq
        omega
      have ⟨hx1Lt, hinv1⟩ := halve_step_math huEven hu1Half hxLt hinv (Or.inl hxHalf)
      have hmem2' : d2.dmem =⋆ WordsAt sp16 stk ⋆ (WordsAt uPtr u1 ⋆ (WordsAt xPtr x1 ⋆ R)) := by
        have h1 :=
          Std.ExtHashMap.sep_comm_l (WordsAt xPtr x1) (WordsAt sp16 stk) (WordsAt uPtr u1 ⋆ R)
        have h2 := Std.ExtHashMap.sep_comm_l (WordsAt xPtr x1) (WordsAt uPtr u1) R
        rw [h1, h2] at hmem2
        exact hmem2
      refine ih (evalWords32 u1) hu1Lt _ u1 x1 rfl hu1Pos hu1Len hx1Len hx1Lt hinv1
        (by vreg_norm; rw [hlp2.1]; vreg_norm; exact hsp1) hmem2' hFro2.2 hFro2.1 ?_
      intro d' uOut xOut k huOL hxOL huEq huOP huOdd' hxOLt hinvO hspO hmemO hroO hFO
      exact hpost d' uOut xOut (k + 1) huOL hxOL
        (by rw [← hu1Half, huEq, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc])
        huOP huOdd' hxOLt hinvO hspO hmemO hroO hFO
    · have hxOdd0 : (xWs[0]'(by omega)).toNat % 2 = 1 := by omega
      have hne : (xWs[0]'(by omega) &&& (1 : Int64).toBitVec.setWidth 32) ≠ 0#32 := by
        intro h; have := (bv32_andi1_eq_zero_iff _).mp h; omega
      simp only [hne, ↓reduceIte]
      refine verifyStep_alu (pc := 0x696) (sz := 2) (op := .ADD .x11 .x0 .x10) (by decide) rfl ?_
      refine verifyStep_la (pc := 0x698) (rd := .x12) (addr := 0x0c44#32) (hi := 0) (lo := 1452)
        (by decide) (by decide) (by decide) (by decide) ?_
      refine verifyStep_jal (pc := 0x6a0) (sz := 2) (tgt := 0x586) (rd := .x1) (off := -282)
        (by decide) (by decide) (by decide) (by decide) ?_
      have hNP_N : NonPartialOverlap xPtr 0x0c44#32 8 :=
        Or.inr (Or.inr (by rw [show (0x0c44#32 : BitVec 32).toNat = 0xc44 by decide]; omega))
      refine eventually_verifyStep_join (add8_spec (retPc := 0x6a2) (ys := constNWords) hxLen hxLen
        (by decide) (by decide) (by decide)
        hxAl hxAl (by decide) hxFit hxFit (by decide) (Or.inl rfl) hNP_N hFxRo
        (by vreg_norm) (by vreg_norm) (by vreg_norm) (by vreg_norm)
        hxMem1 hFro1 hxHas1 (hasVerifyRodata_constN hFro1.2)
        fun d2 xSum cAdd hxSumLen hcAddLe hxSumEq hlp2 ha0_2 hmem2 hFro2 => ?_)
      have hsp2 : d2.regs.get .x2 = sp16 := by rw [hlp2.1]; vreg_norm; exact hsp1
      have hstkHas2 : MemHasWords d2.dmem sp16 stk := by
        have h :=
          Std.ExtHashMap.sep_comm_l (WordsAt xPtr xSum) (WordsAt sp16 stk) (WordsAt uPtr u1 ⋆ R)
        exact memHasWords_of_sep (h ▸ hmem2) (by rw [hstkLen]; decide)
      refine verifyStep_alu (pc := 0x6a2) (sz := 2) (op := .ADD .x11 .x0 .x10) (by decide) rfl ?_
      refine verifyStep_lw (pc := 0x6a4) (sz := 2) (rd := .x10) (rs1 := .x2) (off := 8) (v := xPtr)
        (by decide)
        (by vreg_norm; rw [hsp2, bv32_pos8, ← hstkX]
            exact memHasWords_idx hstkHas2 (by rw [hstkLen]; decide) (i := 2) (by omega))
        (by vreg_norm; rw [hsp2, bv32_pos8]; exact aligned_base_idx (k := 2) hspAl (by omega)) ?_
      refine verifyStep_jal (pc := 0x6a6) (sz := 2) (tgt := 0x5d4) (rd := .x1) (off := -210)
        (by decide) (by decide) (by decide) (by decide) ?_
      refine eventually_verifyStep_join (shr1_8_spec (retPc :=
        0x6a8) hxSumLen hcAddLe (by decide) (by decide)
        hxAl hxFit hFxRo (by vreg_norm) (by vreg_norm) (by vreg_norm; exact ha0_2)
        hmem2 hFro2 fun d3 x1 cout3 hx1Len hcout3 hx1Eq hlp3 _ _ hmem3 hFro3 => ?_)
      refine verifyStep_jal (pc := 0x6a8) (sz := 2) (tgt := 0x680) (rd := .x0) (off := -40)
        (by decide) (by decide) (by decide) (by decide) ?_
      have hxOdd : evalWords32 xWs % 2 = 1 := by rw [evalWords32_mod2 hxLen]; exact hxOdd0
      have hxHalf : 2 * evalWords32 x1 = evalWords32 xWs + n256 := by
        rw [evalWords32_constN] at hxSumEq
        have hno := n256_odd
        omega
      have ⟨hx1Lt, hinv1⟩ := halve_step_math huEven hu1Half hxLt hinv (Or.inr hxHalf)
      have hmem3' : d3.dmem =⋆ WordsAt sp16 stk ⋆ (WordsAt uPtr u1 ⋆ (WordsAt xPtr x1 ⋆ R)) := by
        have h1 :=
          Std.ExtHashMap.sep_comm_l (WordsAt xPtr x1) (WordsAt sp16 stk) (WordsAt uPtr u1 ⋆ R)
        have h2 := Std.ExtHashMap.sep_comm_l (WordsAt xPtr x1) (WordsAt uPtr u1) R
        rw [h1, h2] at hmem3
        exact hmem3
      refine ih (evalWords32 u1) hu1Lt _ u1 x1 rfl hu1Pos hu1Len hx1Len hx1Lt hinv1
        (by vreg_norm; rw [hlp3.1]; vreg_norm; exact hsp2) hmem3' hFro3.2 hFro3.1 ?_
      intro d' uOut xOut k huOL hxOL huEq huOP huOdd' hxOLt hinvO hspO hmemO hroO hFO
      exact hpost d' uOut xOut (k + 1) huOL hxOL
        (by rw [← hu1Half, huEq, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc])
        huOP huOdd' hxOLt hinvO hspO hmemO hroO hFO

/-- Full specification of `halve_pair` (`0x678`). -/
theorem halve_pair_spec {d : MachineData 32} {uPtr xPtr sp : BitVec 32}
    {uWs xWs stkOld : List (BitVec 32)} {s retPc : Nat}
    {R F : Mem 32 → Prop} {post : MachineState 32 → Prop}
    (huLen : uWs.length = 8) (hxLen : xWs.length = 8) (hstkLen : stkOld.length = 4)
    (hretEven : retPc % 2 = 0) (hretLt : retPc < 2 ^ 32)
    (huPos : 0 < evalWords32 uWs) (hxLt : evalWords32 xWs < n256)
    (hinv : (evalWords32 xWs * s) % n256 = evalWords32 uWs % n256)
    (hspGe : 16 ≤ sp.toNat) (hspAl : sp.toNat % 4 = 0)
    (huAl : uPtr.toNat % 4 = 0) (hxAl : xPtr.toNat % 4 = 0)
    (huDisjRo : 0x0d24 ≤ uPtr.toNat ∧ uPtr.toNat + 32 ≤ 0x1000)
    (hxDisjRo : 0x0d24 ≤ xPtr.toNat ∧ xPtr.toNat + 32 ≤ 0x1000)
    (hspDisjRo : 0x0d24 ≤ (sp - 16#32).toNat ∧ (sp - 16#32).toNat + 16 ≤ 0x1000)
    (hFu : FramePreserved uPtr 8 F) (hFx : FramePreserved xPtr 8 F)
    (hFsp : FramePreserved (sp - 16#32) 4 F)
    (hra : d.regs.get .x1 = BitVec.ofNat 32 retPc) (hsp : d.regs.get .x2 = sp)
    (ha0 : d.regs.get .x10 = uPtr) (ha1 : d.regs.get .x11 = xPtr)
    (hmem : d.dmem =⋆ WordsAt (sp - 16#32) stkOld ⋆ (WordsAt uPtr uWs ⋆ (WordsAt xPtr xWs ⋆ R)))
    (hro : HasVerifyRodata d.dmem) (hFd : F d.dmem)
    (hpost : ∀ (d' : MachineData 32) (stk' uOut xOut : List (BitVec 32)) (k : Nat),
      stk'.length = 4 → uOut.length = 8 → xOut.length = 8 →
      evalWords32 uWs = 2 ^ k * evalWords32 uOut → 0 < evalWords32 uOut → evalWords32 uOut % 2 = 1 →
      evalWords32 xOut < n256 → (evalWords32 xOut * s) % n256 = evalWords32 uOut % n256 →
      d'.regs.get .x2 = sp →
      (d'.dmem =⋆ WordsAt (sp - 16#32) stk' ⋆ (WordsAt uPtr uOut ⋆ (WordsAt xPtr xOut ⋆ R))) →
      HasVerifyRodata d'.dmem → F d'.dmem → post ⟨d', Int64.ofNat retPc⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat 0x678⟩ := by
  let sp16 := sp - 16#32
  have hsp16Nat : sp16.toNat = sp.toNat - 16 := by
    simp only [sp16, BitVec.toNat_sub, show (16#32 : BitVec 32).toNat = 16 by decide]
    have := sp.isLt
    omega
  have hsp16Al : sp16.toNat % 4 = 0 := by omega
  have hsp16Fit : sp16.toNat + 16 ≤ 2 ^ 32 := by have := sp.isLt; omega
  have hFroSp : FramePreserved sp16 4 (fun dm => F dm ∧ HasVerifyRodata dm) :=
    framePreserved_and hFsp (framePreserved_rodata hspDisjRo.1 hspDisjRo.2)
  refine verifyStep_alu (pc := 0x678) (sz := 2) (op := .ADDI .x2 .x2 (.int64 (-16)))
    (by decide) rfl ?_
  have hsp1 : (execAluOp 0x678 d.regs (.ADDI .x2 .x2 (.int64 (-16)))).get .x2 = sp16 := by
    vreg_norm; rw [hsp, bv32_sub16]
  refine verifyStep_sw_wordsAt (pc := 0x67a) (sz := 2) (rs2 := .x1) (rs1 := .x2) (off := 0)
    (base := sp16) (ws := stkOld) (i := 0) (by decide) hmem (by rw [hstkLen]; decide) (by omega)
    (by rw [hsp1, bv32_add_zero_i64]; simp) (aligned_base_idx hsp16Al (by omega)) ?_
  intro dm1 hdm1 hmem1
  have hF1 := hdm1 ▸ framePreserved_idx' hFroSp hsp16Fit (by decide) ⟨hFd, hro⟩
  refine verifyStep_sw_wordsAt (pc := 0x67c) (sz := 2) (rs2 := .x10) (rs1 := .x2) (off := 4)
    (base := sp16) (i := 1) (by decide) hmem1 (by simp [hstkLen]) (by simp [hstkLen])
    (by rw [hsp1, bv32_pos4]) (aligned_base_idx hsp16Al (by omega)) ?_
  intro dm2 hdm2 hmem2
  have hF2 := hdm2 ▸ framePreserved_idx' hFroSp hsp16Fit (by decide) hF1
  refine verifyStep_sw_wordsAt (pc := 0x67e) (sz := 2) (rs2 := .x11) (rs1 := .x2) (off := 8)
    (base := sp16) (i := 2) (by decide) hmem2 (by simp [hstkLen]) (by simp [hstkLen])
    (by rw [hsp1, bv32_pos8]) (aligned_base_idx hsp16Al (by omega)) ?_
  intro dm3 hdm3 hmem3
  have hF3 := hdm3 ▸ framePreserved_idx' hFroSp hsp16Fit (by decide) hF2
  have hra1 : (execAluOp 0x678 d.regs (.ADDI .x2 .x2 (.int64 (-16)))).get .x1 =
      BitVec.ofNat 32 retPc := by vreg_norm; exact hra
  have ha01 : (execAluOp 0x678 d.regs (.ADDI .x2 .x2 (.int64 (-16)))).get .x10 = uPtr := by
    vreg_norm; exact ha0
  have ha11 : (execAluOp 0x678 d.regs (.ADDI .x2 .x2 (.int64 (-16)))).get .x11 = xPtr := by
    vreg_norm; exact ha1
  rw [hra1, ha01, ha11] at hmem3
  let stk1 := ((stkOld.set 0 (BitVec.ofNat 32 retPc)).set 1 uPtr).set 2 xPtr
  refine halve_pair_loop (uPtr := uPtr) (xPtr := xPtr) (sp16 := sp16) (s := s) (retPc := retPc)
    (stk := stk1) (by simp [stk1, hstkLen]) hretEven hretLt huAl (by omega) hxAl (by omega)
    hsp16Al hsp16Fit (by simp [stk1]) (by simp [stk1]) (by simp [stk1])
    hFu hFx huDisjRo hxDisjRo (evalWords32 uWs) _ uWs xWs rfl huPos huLen hxLen hxLt hinv hsp1
    hmem3 hF3.2 hF3.1 ?_
  intro d' uOut xOut k huOL hxOL huEq huOP huOdd hxOLt hinvO hspO hmemO hroO hFO
  have hspBack : sp16 + 16#32 = sp := by
    have := bv32_sub16_add16 sp
    rwa [show (16 : Int64).toBitVec.setWidth 32 = 16#32 by decide] at this
  exact hpost d' stk1 uOut xOut k (by simp [stk1, hstkLen]) huOL hxOL huEq huOP huOdd hxOLt hinvO
    (hspO.trans hspBack) hmemO hroO hFO

/-! ## 3. `beeu_inv_n` (`0x6b0..0x760`) Specification -/

/-- Symmetric subtraction tail (`0x71c..0x748`): updates `hi ← hi - lo` and `hiX ← (hiX -
  loX) mod n256`,
jumping back to the loop header `0x6de`. -/
private theorem beeu_sub_tail {d : MachineData 32}
    {sp16 hiPtr loPtr : BitVec 32} {stkHi hiWs loWs hiXWs loXWs : List (BitVec 32)}
    {s : Nat} {Rest F : Mem 32 → Prop} {post : MachineState 32 → Prop}
    (hstkLen : stkHi.length = 4) (hhiLen : hiWs.length = 8) (hloLen : loWs.length = 8)
    (hhiXLen : hiXWs.length = 8) (hloXLen : loXWs.length = 8)
    (hspAl : sp16.toNat % 4 = 0) (hspFit : sp16.toNat + 16 ≤ 2 ^ 32)
    (hhiAl : hiPtr.toNat % 4 = 0) (hloAl : loPtr.toNat % 4 = 0)
    (hhiRo : 0x0d24 ≤ hiPtr.toNat ∧ hiPtr.toNat + 32 ≤ 0x1000)
    (hloRo : 0x0d24 ≤ loPtr.toNat ∧ loPtr.toNat + 32 ≤ 0x1000)
    (hhiXRo : 0x0d24 ≤ (hiPtr + 64#32).toNat ∧ (hiPtr + 64#32).toNat + 32 ≤ 0x1000)
    (hloXRo : 0x0d24 ≤ (loPtr + 64#32).toNat ∧ (loPtr + 64#32).toNat + 32 ≤ 0x1000)
    (hspRo : 0x0d24 ≤ sp16.toNat ∧ sp16.toNat + 16 ≤ 0x1000)
    (hdisjHL : hiPtr.toNat + 32 ≤ loPtr.toNat ∨ loPtr.toNat + 32 ≤ hiPtr.toNat)
    (hdisjX : (hiPtr + 64#32).toNat + 32 ≤ (loPtr + 64#32).toNat ∨
      (loPtr + 64#32).toNat + 32 ≤ (hiPtr + 64#32).toNat)
    (hlt : evalWords32 loWs < evalWords32 hiWs)
    (hhiXLt : evalWords32 hiXWs < n256) (hloXLt : evalWords32 loXWs < n256)
    (hinvH : (evalWords32 hiXWs * s) % n256 = evalWords32 hiWs % n256)
    (hinvL : (evalWords32 loXWs * s) % n256 = evalWords32 loWs % n256)
    (hFsp : FramePreserved sp16 4 F) (hFhi : FramePreserved hiPtr 8 F)
    (hFhiX : FramePreserved (hiPtr + 64#32) 8 F)
    (hsp : d.regs.get .x2 = sp16) (hx10 : d.regs.get .x10 = hiPtr) (hx12 : d.regs.get .x12 = loPtr)
    (hmem : d.dmem =⋆ WordsAt sp16 stkHi ⋆
      (WordsAt hiPtr hiWs ⋆ (WordsAt loPtr loWs ⋆
        (WordsAt (hiPtr + 64#32) hiXWs ⋆ (WordsAt (loPtr + 64#32) loXWs ⋆ Rest)))))
    (hro : HasVerifyRodata d.dmem) (hFd : F d.dmem)
    (hcont : ∀ (d' : MachineData 32) (stkHi' hiOut hiXOut : List (BitVec 32))
      (hstkHi'L : stkHi'.length = 4), hiOut.length = 8 → hiXOut.length = 8 →
      stkHi'[0]'(by omega) = stkHi[0]'(by omega) → stkHi'[1]'(by omega) = stkHi[1]'(by omega) →
      evalWords32 hiOut = evalWords32 hiWs - evalWords32 loWs →
      evalWords32 hiXOut < n256 →
      (evalWords32 hiXOut * s) % n256 = evalWords32 hiOut % n256 →
      d'.regs.get .x2 = sp16 →
      (d'.dmem =⋆ WordsAt sp16 stkHi' ⋆
        (WordsAt hiPtr hiOut ⋆ (WordsAt loPtr loWs ⋆
          (WordsAt (hiPtr + 64#32) hiXOut ⋆ (WordsAt (loPtr + 64#32) loXWs ⋆ Rest))))) →
      HasVerifyRodata d'.dmem → F d'.dmem →
      Eventually verifyStep post ⟨d', Int64.ofNat 0x6de⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat 0x71c⟩ := by
  let Fro : Mem 32 → Prop := fun dm => F dm ∧ HasVerifyRodata dm
  have hFroSp : FramePreserved sp16 4 Fro :=
    framePreserved_and hFsp (framePreserved_rodata hspRo.1 hspRo.2)
  have hFroHi : FramePreserved hiPtr 8 Fro :=
    framePreserved_and hFhi (framePreserved_rodata hhiRo.1 hhiRo.2)
  have hFroHiX : FramePreserved (hiPtr + 64#32) 8 Fro :=
    framePreserved_and hFhiX (framePreserved_rodata hhiXRo.1 hhiXRo.2)
  have hhiXAl : (hiPtr + 64#32).toNat % 4 = 0 := by
    simp only [BitVec.toNat_add, show (64#32 : BitVec 32).toNat = 64 by decide]; omega
  have hloXAl : (loPtr + 64#32).toNat % 4 = 0 := by
    simp only [BitVec.toNat_add, show (64#32 : BitVec 32).toNat = 64 by decide]; omega
  have h64eq : (64 : Int64).toBitVec.setWidth 32 = 64#32 := by decide
  refine verifyStep_sw_wordsAt (pc := 0x71c) (sz := 2) (rs2 := .x10) (rs1 := .x2) (off := 8)
    (base := sp16) (ws := stkHi) (i := 2) (by decide) hmem (by rw [hstkLen]; decide) (by omega)
    (by rw [hsp, bv32_pos8]) (aligned_base_idx hspAl (by omega)) ?_
  intro dm1 hdm1 hmem1
  rw [hx10] at hdm1 hmem1
  have hFro1 : Fro dm1 := hdm1 ▸ framePreserved_idx' hFroSp hspFit (by decide) ⟨hFd, hro⟩
  refine verifyStep_sw_wordsAt (pc := 0x71e) (sz := 2) (rs2 := .x12) (rs1 := .x2) (off := 12)
    (base := sp16) (i := 3) (by decide) hmem1 (by simp [hstkLen]) (by simp [hstkLen])
    (by rw [hsp]; congr 1) (aligned_base_idx hspAl (by omega)) ?_
  intro dm2 hdm2 hmem2
  rw [hx12] at hdm2 hmem2
  have hFro2 : Fro dm2 := hdm2 ▸ framePreserved_idx' hFroSp hspFit (by decide) hFro1
  let stk1 := (stkHi.set 2 hiPtr).set 3 loPtr
  have hstk1Len : stk1.length = 4 := by simp [stk1, hstkLen]
  refine verifyStep_alu (pc := 0x720) (sz := 2) (op := .ADD .x11 .x0 .x10) (by decide) rfl ?_
  refine verifyStep_jal (pc := 0x722) (sz := 2) (tgt := 0x5ac) (rd := .x1) (off := -374)
    (by decide) (by decide) (by decide) (by decide) ?_
  have hmemHi : dm2 =⋆ WordsAt hiPtr hiWs ⋆
      (WordsAt sp16 stk1 ⋆ (WordsAt loPtr loWs ⋆
        (WordsAt (hiPtr + 64#32) hiXWs ⋆ (WordsAt (loPtr + 64#32) loXWs ⋆ Rest)))) := by
    have h := Std.ExtHashMap.sep_comm_l (WordsAt sp16 stk1) (WordsAt hiPtr hiWs)
      (WordsAt loPtr loWs ⋆ (WordsAt (hiPtr + 64#32) hiXWs ⋆ (WordsAt (loPtr + 64#32) loXWs ⋆
        Rest)))
    exact h ▸ hmem2
  have hhasHi : MemHasWords dm2 hiPtr hiWs := memHasWords_of_sep hmemHi (by rw [hhiLen]; decide)
  have hhasLo : MemHasWords dm2 loPtr loWs := by
    have h1 := Std.ExtHashMap.sep_comm_l (WordsAt sp16 stk1) (WordsAt loPtr loWs)
      (WordsAt (hiPtr + 64#32) hiXWs ⋆ (WordsAt (loPtr + 64#32) loXWs ⋆ Rest))
    have h2 := Std.ExtHashMap.sep_comm_l (WordsAt hiPtr hiWs) (WordsAt loPtr loWs)
      (WordsAt sp16 stk1 ⋆ (WordsAt (hiPtr + 64#32) hiXWs ⋆ (WordsAt (loPtr + 64#32) loXWs ⋆ Rest)))
    rw [h1, h2] at hmemHi
    exact memHasWords_of_sep hmemHi (by rw [hloLen]; decide)
  refine eventually_verifyStep_join (sub8_spec (retPc :=
    0x724) hhiLen hhiLen hloLen (by decide) (by decide)
    hhiAl hhiAl hloAl (by omega) (by omega) (by omega) (Or.inl rfl) (Or.inr hdisjHL) hFroHi
    (by vreg_norm) (by vreg_norm; exact hx10) (by vreg_norm; exact hx10)
    (by vreg_norm; exact hx12) hmemHi hFro2 hhasHi hhasLo
    fun d1 hiOut bout1 hhiOLen hbout1 hsub1 hlp1 _ hmem3 hFro3 => ?_)
  have hsp1 : d1.regs.get .x2 = sp16 := by rw [hlp1.1]; vreg_norm; exact hsp
  have hhiOutEq : evalWords32 hiOut = evalWords32 hiWs - evalWords32 loWs := by
    have hlt1 := evalWords32_8_lt hhiOLen
    have hlt2 := evalWords32_8_lt hhiLen
    have hlt3 := evalWords32_8_lt hloLen
    omega
  have hmem3Re : d1.dmem =⋆ WordsAt sp16 stk1 ⋆
      (WordsAt hiPtr hiOut ⋆ (WordsAt loPtr loWs ⋆
        (WordsAt (hiPtr + 64#32) hiXWs ⋆ (WordsAt (loPtr + 64#32) loXWs ⋆ Rest)))) := by
    have h := Std.ExtHashMap.sep_comm_l (WordsAt hiPtr hiOut) (WordsAt sp16 stk1)
      (WordsAt loPtr loWs ⋆ (WordsAt (hiPtr + 64#32) hiXWs ⋆ (WordsAt (loPtr + 64#32) loXWs ⋆
        Rest)))
    exact h ▸ hmem3
  have hstkHas1 : MemHasWords d1.dmem sp16 stk1 :=
    memHasWords_of_sep hmem3Re (by rw [hstk1Len]; decide)
  refine verifyStep_lw (pc := 0x724) (sz := 2) (rd := .x10) (rs1 := .x2) (off := 8) (v := hiPtr)
    (by decide)
    (by rw [hsp1, bv32_pos8]
        have h := memHasWords_idx hstkHas1 (by rw [hstk1Len]; decide) (i := 2) (by omega)
        simpa [stk1, hstkLen] using h)
    (by rw [hsp1, bv32_pos8]; exact aligned_base_idx (k := 2) hspAl (by omega)) ?_
  refine verifyStep_aluRun (pc := 0x726) (n := 2) (pcEnd := 0x72c)
    (ops := [(0x726, .ADDI .x10 .x10 (.int64 64)), (0x72a, .ADD .x11 .x0 .x10)]) (by decide) ?_
  refine verifyStep_lw (pc := 0x72c) (sz := 2) (rd := .x12) (rs1 := .x2) (off := 12) (v := loPtr)
    (by decide)
    (by vreg_norm; rw [hsp1, show (12 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 *
      3) by decide]
        have h := memHasWords_idx hstkHas1 (by rw [hstk1Len]; decide) (i := 3) (by omega)
        simpa [stk1, hstkLen] using h)
    (by vreg_norm; rw [hsp1, show (12 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 *
      3) by decide]
        exact aligned_base_idx (k := 3) hspAl (by omega)) ?_
  refine verifyStep_alu (pc := 0x72e) (sz := 4) (op :=
    .ADDI .x12 .x12 (.int64 64)) (by decide) rfl ?_
  refine verifyStep_jal (pc := 0x732) (sz := 2) (tgt := 0x5ac) (rd := .x1) (off := -390)
    (by decide) (by decide) (by decide) (by decide) ?_
  have hmemHiX : d1.dmem =⋆ WordsAt (hiPtr + 64#32) hiXWs ⋆
      (WordsAt sp16 stk1 ⋆ (WordsAt hiPtr hiOut ⋆
        (WordsAt loPtr loWs ⋆ (WordsAt (loPtr + 64#32) loXWs ⋆ Rest)))) := by
    have h1 := Std.ExtHashMap.sep_comm_l (WordsAt loPtr loWs) (WordsAt (hiPtr + 64#32) hiXWs)
      (WordsAt (loPtr + 64#32) loXWs ⋆ Rest)
    have h2 := Std.ExtHashMap.sep_comm_l (WordsAt hiPtr hiOut) (WordsAt (hiPtr + 64#32) hiXWs)
      (WordsAt loPtr loWs ⋆ (WordsAt (loPtr + 64#32) loXWs ⋆ Rest))
    have h3 := Std.ExtHashMap.sep_comm_l (WordsAt sp16 stk1) (WordsAt (hiPtr + 64#32) hiXWs)
      (WordsAt hiPtr hiOut ⋆ (WordsAt loPtr loWs ⋆ (WordsAt (loPtr + 64#32) loXWs ⋆ Rest)))
    rw [h1, h2, h3] at hmem3Re
    exact hmem3Re
  have hhasHiX : MemHasWords d1.dmem (hiPtr + 64#32) hiXWs :=
    memHasWords_of_sep hmemHiX (by rw [hhiXLen]; decide)
  have hhasLoX : MemHasWords d1.dmem (loPtr + 64#32) loXWs := by
    have h1 := Std.ExtHashMap.sep_comm_l (WordsAt loPtr loWs) (WordsAt (loPtr + 64#32) loXWs) Rest
    have h2 := Std.ExtHashMap.sep_comm_l (WordsAt hiPtr hiOut) (WordsAt (loPtr + 64#32) loXWs)
      (WordsAt loPtr loWs ⋆ Rest)
    have h3 := Std.ExtHashMap.sep_comm_l (WordsAt sp16 stk1) (WordsAt (loPtr + 64#32) loXWs)
      (WordsAt hiPtr hiOut ⋆ (WordsAt loPtr loWs ⋆ Rest))
    have h4 := Std.ExtHashMap.sep_comm_l (WordsAt (hiPtr + 64#32) hiXWs) (WordsAt (loPtr +
      64#32) loXWs)
      (WordsAt sp16 stk1 ⋆ (WordsAt hiPtr hiOut ⋆ (WordsAt loPtr loWs ⋆ Rest)))
    rw [h1, h2, h3, h4] at hmemHiX
    exact memHasWords_of_sep hmemHiX (by rw [hloXLen]; decide)
  refine eventually_verifyStep_join (sub8_spec (retPc :=
    0x734) hhiXLen hhiXLen hloXLen (by decide) (by decide)
    hhiXAl hhiXAl hloXAl (by omega) (by omega) (by omega) (Or.inl rfl) (Or.inr hdisjX) hFroHiX
    (by vreg_norm) (by vreg_norm; rw [h64eq]) (by vreg_norm; rw [h64eq])
    (by vreg_norm; rw [h64eq]) hmemHiX hFro3 hhasHiX hhasLoX
    fun d2 xMid bout2 hxMidLen hbout2 hsub2 hlp2 ha0_2 hmem4 hFro4 => ?_)
  have hsp2 : d2.regs.get .x2 = sp16 := by rw [hlp2.1]; vreg_norm; exact hsp1
  have hmem4Re : d2.dmem =⋆ WordsAt sp16 stk1 ⋆
      (WordsAt hiPtr hiOut ⋆ (WordsAt loPtr loWs ⋆
        (WordsAt (hiPtr + 64#32) xMid ⋆ (WordsAt (loPtr + 64#32) loXWs ⋆ Rest)))) := by
    have h1 := Std.ExtHashMap.sep_comm_l (WordsAt (hiPtr + 64#32) xMid) (WordsAt sp16 stk1)
      (WordsAt hiPtr hiOut ⋆ (WordsAt loPtr loWs ⋆ (WordsAt (loPtr + 64#32) loXWs ⋆ Rest)))
    have h2 := Std.ExtHashMap.sep_comm_l (WordsAt (hiPtr + 64#32) xMid) (WordsAt hiPtr hiOut)
      (WordsAt loPtr loWs ⋆ (WordsAt (loPtr + 64#32) loXWs ⋆ Rest))
    have h3 := Std.ExtHashMap.sep_comm_l (WordsAt (hiPtr + 64#32) xMid) (WordsAt loPtr loWs)
      (WordsAt (loPtr + 64#32) loXWs ⋆ Rest)
    rw [h1, h2, h3] at hmem4
    exact hmem4
  refine verifyStep_beq (pc := 0x734) (sz := 2) (tgt := 0x6de) (rs1 := .x10) (rs2 := .x0) (off :=
    -86)
    (by decide) (by decide) (by decide) (by decide) ?_
  rw [ha0_2, RegFile.get_x0]
  by_cases hbor0 : bout2 = 0#32
  · simp only [hbor0, ↓reduceIte]
    have hbn0 : bout2.toNat = 0 := by rw [hbor0]; decide
    rw [hbn0, Nat.zero_mul, Nat.add_zero] at hsub2
    have ⟨hxLt', hinv'⟩ := sub_step_math (x' := evalWords32 xMid) hlt hhiXLt hloXLt hinvH hinvL
      (Or.inl ⟨by omega, by omega⟩)
    rw [← hhiOutEq] at hinv'
    exact hcont d2 stk1 hiOut xMid hstk1Len hhiOLen hxMidLen
      (by simp [stk1]) (by simp [stk1]) hhiOutEq hxLt' hinv'
      hsp2 hmem4Re hFro4.2 hFro4.1
  · simp only [hbor0, ↓reduceIte]
    have hbn1 : bout2.toNat = 1 := by
      have hne0 : bout2.toNat ≠ 0 := fun h => hbor0 (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
      omega
    have hstkHas2 : MemHasWords d2.dmem sp16 stk1 :=
      memHasWords_of_sep hmem4Re (by rw [hstk1Len]; decide)
    have hhasXMid : MemHasWords d2.dmem (hiPtr + 64#32) xMid :=
      memHasWords_of_sep hmem4 (by rw [hxMidLen]; decide)
    refine verifyStep_lw (pc := 0x736) (sz := 2) (rd := .x10) (rs1 := .x2) (off := 8) (v := hiPtr)
      (by decide)
      (by rw [hsp2, bv32_pos8]
          have h := memHasWords_idx hstkHas2 (by rw [hstk1Len]; decide) (i := 2) (by omega)
          simpa [stk1, hstkLen] using h)
      (by rw [hsp2, bv32_pos8]; exact aligned_base_idx (k := 2) hspAl (by omega)) ?_
    refine verifyStep_aluRun (pc := 0x738) (n := 2) (pcEnd := 0x73e)
      (ops := [(0x738, .ADDI .x10 .x10 (.int64 64)), (0x73c, .ADD .x11 .x0 .x10)]) (by decide) ?_
    refine verifyStep_la (pc := 0x73e) (rd := .x12) (addr := 0x0c44#32) (hi := 0) (lo := 1286)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine verifyStep_jal (pc := 0x746) (sz := 2) (tgt := 0x586) (rd := .x1) (off := -448)
      (by decide) (by decide) (by decide) (by decide) ?_
    have hNP_N : NonPartialOverlap (hiPtr + 64#32) 0x0c44#32 8 :=
      Or.inr (Or.inr (by rw [show (0x0c44#32 : BitVec 32).toNat = 0xc44 by decide]; omega))
    refine eventually_verifyStep_join (add8_spec (retPc := 0x748) (ys :=
      constNWords) hxMidLen hxMidLen
      (by decide) (by decide) (by decide)
      hhiXAl hhiXAl (by decide) (by omega) (by omega) (by decide) (Or.inl rfl) hNP_N hFroHiX
      (by vreg_norm) (by vreg_norm; rw [h64eq]) (by vreg_norm; rw [h64eq]) (by vreg_norm)
      hmem4 hFro4 hhasXMid (hasVerifyRodata_constN hFro4.2)
      fun d3 hiXOut cAdd hhiXOLen hcAdd haddEq hlp3 _ hmem5 hFro5 => ?_)
    refine verifyStep_jal (pc := 0x748) (sz := 2) (tgt := 0x6de) (rd := .x0) (off := -106)
      (by decide) (by decide) (by decide) (by decide) ?_
    rw [evalWords32_constN] at haddEq
    have hltOut := evalWords32_8_lt hhiXOLen
    have hltMid := evalWords32_8_lt hxMidLen
    have hnLt := n256_lt_pow256
    have hc1 : cAdd.toNat = 1 := by omega
    have hxEq : evalWords32 hiXOut = evalWords32 hiXWs + n256 - evalWords32 loXWs := by omega
    have hhiLtLo : evalWords32 hiXWs < evalWords32 loXWs := by omega
    have ⟨hxLt', hinv'⟩ := sub_step_math hlt hhiXLt hloXLt hinvH hinvL
      (Or.inr ⟨hhiLtLo, hxEq⟩)
    rw [← hhiOutEq] at hinv'
    have hmem5Re : d3.dmem =⋆ WordsAt sp16 stk1 ⋆
        (WordsAt hiPtr hiOut ⋆ (WordsAt loPtr loWs ⋆
          (WordsAt (hiPtr + 64#32) hiXOut ⋆ (WordsAt (loPtr + 64#32) loXWs ⋆ Rest)))) := by
      have h1 := Std.ExtHashMap.sep_comm_l (WordsAt (hiPtr + 64#32) hiXOut) (WordsAt sp16 stk1)
        (WordsAt hiPtr hiOut ⋆ (WordsAt loPtr loWs ⋆ (WordsAt (loPtr + 64#32) loXWs ⋆ Rest)))
      have h2 := Std.ExtHashMap.sep_comm_l (WordsAt (hiPtr + 64#32) hiXOut) (WordsAt hiPtr hiOut)
        (WordsAt loPtr loWs ⋆ (WordsAt (loPtr + 64#32) loXWs ⋆ Rest))
      have h3 := Std.ExtHashMap.sep_comm_l (WordsAt (hiPtr + 64#32) hiXOut) (WordsAt loPtr loWs)
        (WordsAt (loPtr + 64#32) loXWs ⋆ Rest)
      rw [h1, h2, h3] at hmem5
      exact hmem5
    exact hcont _ stk1 hiOut hiXOut hstk1Len hhiOLen hhiXOLen
      (by simp [stk1]) (by simp [stk1]) hhiOutEq hxLt' hinv'
      (by vreg_norm; rw [hlp3.1]; vreg_norm; exact hsp2) hmem5Re hFro5.2 hFro5.1

private theorem beeu_mem_has {dm : Mem 32} {sp16 ws : BitVec 32}
    {stkLo stkHi uWs vWs x1Ws x2Ws : List (BitVec 32)} {R : Mem 32 → Prop}
    (hhiL : stkHi.length = 4) (huL : uWs.length = 8) (hvL : vWs.length = 8)
    (hmem : dm =⋆ WordsAt (sp16 - 16#32) stkLo ⋆ (WordsAt sp16 stkHi ⋆
      (WordsAt ws uWs ⋆ (WordsAt (ws + 32#32) vWs ⋆
        (WordsAt (ws + 64#32) x1Ws ⋆ (WordsAt (ws + 96#32) x2Ws ⋆ R)))))) :
    MemHasWords dm sp16 stkHi ∧ MemHasWords dm ws uWs ∧ MemHasWords dm (ws + 32#32) vWs := by
  refine ⟨?_, ?_, ?_⟩
  · have h := Std.ExtHashMap.sep_comm_l (WordsAt (sp16 - 16#32) stkLo) (WordsAt sp16 stkHi)
      (WordsAt ws uWs ⋆ (WordsAt (ws + 32#32) vWs ⋆
        (WordsAt (ws + 64#32) x1Ws ⋆ (WordsAt (ws + 96#32) x2Ws ⋆ R))))
    exact memHasWords_of_sep (h ▸ hmem) (by rw [hhiL]; decide)
  · have h1 := Std.ExtHashMap.sep_comm_l (WordsAt sp16 stkHi) (WordsAt ws uWs)
      (WordsAt (ws + 32#32) vWs ⋆ (WordsAt (ws + 64#32) x1Ws ⋆ (WordsAt (ws + 96#32) x2Ws ⋆ R)))
    have h2 := Std.ExtHashMap.sep_comm_l (WordsAt (sp16 - 16#32) stkLo) (WordsAt ws uWs)
      (WordsAt sp16 stkHi ⋆ (WordsAt (ws + 32#32) vWs ⋆
        (WordsAt (ws + 64#32) x1Ws ⋆ (WordsAt (ws + 96#32) x2Ws ⋆ R))))
    rw [h1, h2] at hmem
    exact memHasWords_of_sep hmem (by rw [huL]; decide)
  · have h1 := Std.ExtHashMap.sep_comm_l (WordsAt ws uWs) (WordsAt (ws + 32#32) vWs)
      (WordsAt (ws + 64#32) x1Ws ⋆ (WordsAt (ws + 96#32) x2Ws ⋆ R))
    have h2 := Std.ExtHashMap.sep_comm_l (WordsAt sp16 stkHi) (WordsAt (ws + 32#32) vWs)
      (WordsAt ws uWs ⋆ (WordsAt (ws + 64#32) x1Ws ⋆ (WordsAt (ws + 96#32) x2Ws ⋆ R)))
    have h3 := Std.ExtHashMap.sep_comm_l (WordsAt (sp16 - 16#32) stkLo) (WordsAt (ws + 32#32) vWs)
      (WordsAt sp16 stkHi ⋆ (WordsAt ws uWs ⋆
        (WordsAt (ws + 64#32) x1Ws ⋆ (WordsAt (ws + 96#32) x2Ws ⋆ R))))
    rw [h1, h2, h3] at hmem
    exact memHasWords_of_sep hmem (by rw [hvL]; decide)

private theorem beeu_v1_ret {d2 : MachineData 32} {sp16 ws : BitVec 32} {s retPc : Nat}
    {stkLo stkHi uWs vWs x1Ws x2Ws : List (BitVec 32)}
    {R F : Mem 32 → Prop} {post : MachineState 32 → Prop}
    (hretEven : retPc % 2 = 0) (hretLt : retPc < 2 ^ 32)
    (hs1 : 1 ≤ s) (hsn : s < n256)
    (hspAl : sp16.toNat % 4 = 0) (hspFit : sp16.toNat + 16 ≤ 2 ^ 32)
    (hwsAl : ws.toNat % 4 = 0)
    (hwsRo : 0x0d24 ≤ ws.toNat ∧ ws.toNat + 128 ≤ 0x1000)
    (hloL : stkLo.length = 4) (hhiL : stkHi.length = 4)
    (huL : uWs.length = 8) (hvL : vWs.length = 8)
    (hx1L : x1Ws.length = 8) (hx2L : x2Ws.length = 8)
    (hRa : stkHi[0]'(by omega) = BitVec.ofNat 32 retPc)
    (hWs : stkHi[1]'(by omega) = ws)
    (hv1 : evalWords32 vWs = 1) (hx2Lt : evalWords32 x2Ws < n256)
    (hinv2 : (evalWords32 x2Ws * s) % n256 = evalWords32 vWs % n256)
    (hFx1 : FramePreserved (ws + 64#32) 8 F)
    (hsp2 : d2.regs.get .x2 = sp16)
    (hmem : d2.dmem =⋆ WordsAt (sp16 - 16#32) stkLo ⋆ (WordsAt sp16 stkHi ⋆
      (WordsAt ws uWs ⋆ (WordsAt (ws + 32#32) vWs ⋆
        (WordsAt (ws + 64#32) x1Ws ⋆ (WordsAt (ws + 96#32) x2Ws ⋆ R))))))
    (hro : HasVerifyRodata d2.dmem) (hFd : F d2.dmem)
    (hpost : ∀ (d' : MachineData 32) (stkLo' stkHi' u' v' res x2' : List (BitVec 32)),
      stkLo'.length = 4 → stkHi'.length = 4 →
      u'.length = 8 → v'.length = 8 → res.length = 8 → x2'.length = 8 →
      evalWords32 res = ordInvChain s →
      d'.regs.get .x2 = sp16 + 16#32 →
      (d'.dmem =⋆ WordsAt (sp16 - 16#32) stkLo' ⋆ (WordsAt sp16 stkHi' ⋆
        (WordsAt ws u' ⋆ (WordsAt (ws + 32#32) v' ⋆
          (WordsAt (ws + 64#32) res ⋆ (WordsAt (ws + 96#32) x2' ⋆ R)))))) →
      HasVerifyRodata d'.dmem → F d'.dmem →
      post ⟨d', Int64.ofNat retPc⟩) :
    Eventually verifyStep post ⟨d2, Int64.ofNat 0x74a⟩ := by
  have hws64Nat : (ws + 64#32).toNat = ws.toNat + 64 := by
    simp only [BitVec.toNat_add, show (64#32 : BitVec 32).toNat = 64 by decide]
    omega
  have hws96Nat : (ws + 96#32).toNat = ws.toNat + 96 := by
    simp only [BitVec.toNat_add, show (96#32 : BitVec 32).toNat = 96 by decide]
    omega
  have h64eq : (64 : Int64).toBitVec.setWidth 32 = 64#32 := by decide
  have h96eq : (96 : Int64).toBitVec.setWidth 32 = 96#32 := by decide
  obtain ⟨hstkHas, _, _⟩ := beeu_mem_has hhiL huL hvL hmem
  refine verifyStep_lw (pc := 0x74a) (sz := 2) (rd := .x13) (rs1 := .x2) (off := 4) (v := ws)
    (by decide)
    (by rw [hsp2, bv32_pos4, ← hWs]
        exact memHasWords_idx hstkHas (by rw [hhiL]; decide) (i := 1) (by omega))
    (by rw [hsp2, bv32_pos4]; exact aligned_base_idx (k := 1) hspAl (by omega)) ?_
  refine verifyStep_aluRun (pc := 0x74c) (n := 3) (pcEnd := 0x756)
    (ops := [(0x74c, .ADDI .x10 .x13 (.int64 64)), (0x750, .ADDI .x11 .x13 (.int64 96)),
      (0x754, .ADDI .x12 .x0 (.int64 8))]) (by decide) ?_
  refine verifyStep_jal (pc := 0x756) (sz := 2) (tgt := 0x504) (rd := .x1) (off := -594)
    (by decide) (by decide) (by decide) (by decide) ?_
  have hmemX1 : d2.dmem =⋆ WordsAt (ws + 64#32) x1Ws ⋆
      (WordsAt (sp16 - 16#32) stkLo ⋆ (WordsAt sp16 stkHi ⋆
        (WordsAt ws uWs ⋆ (WordsAt (ws + 32#32) vWs ⋆ (WordsAt (ws + 96#32) x2Ws ⋆ R))))) := by
    have h1 := Std.ExtHashMap.sep_comm_l (WordsAt (ws + 32#32) vWs) (WordsAt (ws + 64#32) x1Ws)
      (WordsAt (ws + 96#32) x2Ws ⋆ R)
    have h2 := Std.ExtHashMap.sep_comm_l (WordsAt ws uWs) (WordsAt (ws + 64#32) x1Ws)
      (WordsAt (ws + 32#32) vWs ⋆ (WordsAt (ws + 96#32) x2Ws ⋆ R))
    have h3 := Std.ExtHashMap.sep_comm_l (WordsAt sp16 stkHi) (WordsAt (ws + 64#32) x1Ws)
      (WordsAt ws uWs ⋆ (WordsAt (ws + 32#32) vWs ⋆ (WordsAt (ws + 96#32) x2Ws ⋆ R)))
    have h4 := Std.ExtHashMap.sep_comm_l (WordsAt (sp16 - 16#32) stkLo) (WordsAt (ws + 64#32) x1Ws)
      (WordsAt sp16 stkHi ⋆ (WordsAt ws uWs ⋆
        (WordsAt (ws + 32#32) vWs ⋆ (WordsAt (ws + 96#32) x2Ws ⋆ R))))
    rw [h1, h2, h3, h4] at hmem
    exact hmem
  have hx2Has : MemHasWords d2.dmem (ws + 96#32) x2Ws := by
    have h1 := Std.ExtHashMap.sep_comm_l (WordsAt (ws + 32#32) vWs) (WordsAt (ws + 96#32) x2Ws) R
    have h2 := Std.ExtHashMap.sep_comm_l (WordsAt ws uWs) (WordsAt (ws + 96#32) x2Ws)
      (WordsAt (ws + 32#32) vWs ⋆ R)
    have h3 := Std.ExtHashMap.sep_comm_l (WordsAt sp16 stkHi) (WordsAt (ws + 96#32) x2Ws)
      (WordsAt ws uWs ⋆ (WordsAt (ws + 32#32) vWs ⋆ R))
    have h4 := Std.ExtHashMap.sep_comm_l (WordsAt (sp16 - 16#32) stkLo) (WordsAt (ws + 96#32) x2Ws)
      (WordsAt sp16 stkHi ⋆ (WordsAt ws uWs ⋆ (WordsAt (ws + 32#32) vWs ⋆ R)))
    have h5 := Std.ExtHashMap.sep_comm_l (WordsAt (ws + 64#32) x1Ws) (WordsAt (ws + 96#32) x2Ws)
      (WordsAt (sp16 - 16#32) stkLo ⋆
        (WordsAt sp16 stkHi ⋆ (WordsAt ws uWs ⋆ (WordsAt (ws + 32#32) vWs ⋆ R))))
    rw [h1, h2, h3, h4, h5] at hmemX1
    exact memHasWords_of_sep hmemX1 (by rw [hx2L]; decide)
  let Fro : Mem 32 → Prop := fun dm => F dm ∧ HasVerifyRodata dm
  have hFroX1 : FramePreserved (ws + 64#32) 8 Fro :=
    framePreserved_and hFx1 (framePreserved_rodata (by omega) (by omega))
  refine eventually_verifyStep_join (copy_w_spec (n := 8) (retPc := 0x758) (by decide) hx1L hx2L
    (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
    (Or.inr (Or.inl (by omega))) hFroX1
    (by vreg_norm) (by vreg_norm; rw [h64eq]) (by vreg_norm; rw [h96eq])
    (by vreg_norm; exact bv32_pos8) hmemX1 hx2Has ⟨hFd, hro⟩ fun d3 hlp3 hmem3 hFro3 => ?_)
  have hsp3 : d3.regs.get .x2 = sp16 := by rw [hlp3.1]; vreg_norm; exact hsp2
  have hmem3Re : d3.dmem =⋆ WordsAt (sp16 - 16#32) stkLo ⋆ (WordsAt sp16 stkHi ⋆
      (WordsAt ws uWs ⋆ (WordsAt (ws + 32#32) vWs ⋆
        (WordsAt (ws + 64#32) x2Ws ⋆ (WordsAt (ws + 96#32) x2Ws ⋆ R))))) := by
    have h1 := Std.ExtHashMap.sep_comm_l (WordsAt (ws + 64#32) x2Ws) (WordsAt (sp16 - 16#32) stkLo)
      (WordsAt sp16 stkHi ⋆ (WordsAt ws uWs ⋆
        (WordsAt (ws + 32#32) vWs ⋆ (WordsAt (ws + 96#32) x2Ws ⋆ R))))
    have h2 := Std.ExtHashMap.sep_comm_l (WordsAt (ws + 64#32) x2Ws) (WordsAt sp16 stkHi)
      (WordsAt ws uWs ⋆ (WordsAt (ws + 32#32) vWs ⋆ (WordsAt (ws + 96#32) x2Ws ⋆ R)))
    have h3 := Std.ExtHashMap.sep_comm_l (WordsAt (ws + 64#32) x2Ws) (WordsAt ws uWs)
      (WordsAt (ws + 32#32) vWs ⋆ (WordsAt (ws + 96#32) x2Ws ⋆ R))
    have h4 := Std.ExtHashMap.sep_comm_l (WordsAt (ws + 64#32) x2Ws) (WordsAt (ws + 32#32) vWs)
      (WordsAt (ws + 96#32) x2Ws ⋆ R)
    rw [h1, h2, h3, h4] at hmem3
    exact hmem3
  have hstkHas3 : MemHasWords d3.dmem sp16 stkHi := by
    have h := Std.ExtHashMap.sep_comm_l (WordsAt (sp16 - 16#32) stkLo) (WordsAt sp16 stkHi)
      (WordsAt ws uWs ⋆ (WordsAt (ws + 32#32) vWs ⋆
        (WordsAt (ws + 64#32) x2Ws ⋆ (WordsAt (ws + 96#32) x2Ws ⋆ R))))
    exact memHasWords_of_sep (h ▸ hmem3Re) (by rw [hhiL]; decide)
  refine verifyStep_lw (pc := 0x758) (sz := 2) (rd := .x1) (rs1 := .x2) (off := 0)
    (v := BitVec.ofNat 32 retPc) (by decide)
    (by rw [hsp3, bv32_add_zero_i64, ← hRa]
        simpa using memHasWords_idx hstkHas3 (by rw [hhiL]; decide) (i := 0) (by omega))
    (by rw [hsp3, bv32_add_zero_i64]; exact isAligned_w32_of_mod hspAl) ?_
  refine verifyStep_alu (pc := 0x75a) (sz := 2) (op := .ADDI .x2 .x2 (.int64 16))
    (by decide) rfl ?_
  refine verifyStep_jalr0 (pc := 0x75c) (sz := 2) (rd := .x0) (rs1 := .x1) (retPc := retPc)
    (by decide) (by vreg_norm) hretEven hretLt ?_
  have hmul1 : (evalWords32 x2Ws * s) % n256 = 1 := by
    rw [hinv2, hv1, Nat.mod_eq_of_lt n256_gt_one]
  exact .done _ (hpost _ stkLo stkHi uWs vWs x2Ws x2Ws hloL hhiL huL hvL hx2L hx2L
    (eq_ordInvChain_of_mul_one hs1 hsn hx2Lt hmul1)
    (by vreg_norm; rw [hsp3, show (16 : Int64).toBitVec.setWidth 32 = 16#32 by decide])
    hmem3Re hFro3.2 hFro3.1)

private theorem beeu_inv_n_loop {sp16 ws : BitVec 32} {s retPc : Nat}
    {R F : Mem 32 → Prop} {post : MachineState 32 → Prop}
    (hretEven : retPc % 2 = 0) (hretLt : retPc < 2 ^ 32)
    (hs1 : 1 ≤ s) (hsn : s < n256)
    (hspAl : sp16.toNat % 4 = 0) (hspGe : 16 ≤ sp16.toNat)
    (hwsAl : ws.toNat % 4 = 0)
    (hspLoRo : 0x0d24 ≤ (sp16 - 16#32).toNat ∧ (sp16 - 16#32).toNat + 32 ≤ 0x1000)
    (hwsRo : 0x0d24 ≤ ws.toNat ∧ ws.toNat + 128 ≤ 0x1000)
    (hFsp : FramePreserved (sp16 - 16#32) 8 F) (hFws : FramePreserved ws 32 F) :
    ∀ (sumUV : Nat) (d : MachineData 32) (stkLo stkHi uWs vWs x1Ws x2Ws : List (BitVec 32)),
      evalWords32 uWs + evalWords32 vWs = sumUV →
      stkLo.length = 4 → ∀ (hstkHiL : stkHi.length = 4),
      uWs.length = 8 → vWs.length = 8 → x1Ws.length = 8 → x2Ws.length = 8 →
      stkHi[0]'(by omega) = BitVec.ofNat 32 retPc → stkHi[1]'(by omega) = ws →
      0 < evalWords32 uWs → 0 < evalWords32 vWs →
      Nat.gcd (evalWords32 uWs) (evalWords32 vWs) = 1 →
      evalWords32 x1Ws < n256 → evalWords32 x2Ws < n256 →
      (evalWords32 x1Ws * s) % n256 = evalWords32 uWs % n256 →
      (evalWords32 x2Ws * s) % n256 = evalWords32 vWs % n256 →
      d.regs.get .x2 = sp16 →
      (d.dmem =⋆ WordsAt (sp16 - 16#32) stkLo ⋆ (WordsAt sp16 stkHi ⋆
        (WordsAt ws uWs ⋆ (WordsAt (ws + 32#32) vWs ⋆
          (WordsAt (ws + 64#32) x1Ws ⋆ (WordsAt (ws + 96#32) x2Ws ⋆ R)))))) →
      HasVerifyRodata d.dmem → F d.dmem →
      (∀ (d' : MachineData 32) (stkLo' stkHi' u' v' res x2' : List (BitVec 32)),
        stkLo'.length = 4 → stkHi'.length = 4 →
        u'.length = 8 → v'.length = 8 → res.length = 8 → x2'.length = 8 →
        evalWords32 res = ordInvChain s →
        d'.regs.get .x2 = sp16 + 16#32 →
        (d'.dmem =⋆ WordsAt (sp16 - 16#32) stkLo' ⋆ (WordsAt sp16 stkHi' ⋆
          (WordsAt ws u' ⋆ (WordsAt (ws + 32#32) v' ⋆
            (WordsAt (ws + 64#32) res ⋆ (WordsAt (ws + 96#32) x2' ⋆ R)))))) →
        HasVerifyRodata d'.dmem → F d'.dmem →
        post ⟨d', Int64.ofNat retPc⟩) →
      Eventually verifyStep post ⟨d, Int64.ofNat 0x6de⟩ := by
  have hspLoNat : (sp16 - 16#32).toNat = sp16.toNat - 16 := by
    simp only [BitVec.toNat_sub, show (16#32 : BitVec 32).toNat = 16 by decide]
    have := sp16.isLt; omega
  have hws32Nat : (ws + 32#32).toNat = ws.toNat + 32 := by
    simp only [BitVec.toNat_add, show (32#32 : BitVec 32).toNat = 32 by decide]; omega
  have hws64Nat : (ws + 64#32).toNat = ws.toNat + 64 := by
    simp only [BitVec.toNat_add, show (64#32 : BitVec 32).toNat = 64 by decide]; omega
  have hws96Nat : (ws + 96#32).toNat = ws.toNat + 96 := by
    simp only [BitVec.toNat_add, show (96#32 : BitVec 32).toNat = 96 by decide]; omega
  have hws32_64 : ws + 32#32 + 64#32 = ws + 96#32 := by
    rw [BitVec.add_assoc, show (32#32 : BitVec 32) + 64#32 = 96#32 by decide]
  have hFspLo : FramePreserved (sp16 - 16#32) 4 F :=
    fun dm a v hFd hlo hhi => hFsp dm a v hFd hlo (by omega)
  have hFspHi : FramePreserved sp16 4 F :=
    fun dm a v hFd hlo hhi => hFsp dm a v hFd (by omega) (by omega)
  have hFu : FramePreserved ws 8 F := fun dm a v hFd hlo hhi => hFws dm a v hFd hlo (by omega)
  have hFv : FramePreserved (ws + 32#32) 8 F :=
    fun dm a v hFd hlo hhi => hFws dm a v hFd (by omega) (by omega)
  have hFx1 : FramePreserved (ws + 64#32) 8 F :=
    fun dm a v hFd hlo hhi => hFws dm a v hFd (by omega) (by omega)
  have hFx2 : FramePreserved (ws + 96#32) 8 F :=
    fun dm a v hFd hlo hhi => hFws dm a v hFd (by omega) (by omega)
  have h32eq : (32 : Int64).toBitVec.setWidth 32 = 32#32 := by decide
  have h64eq : (64 : Int64).toBitVec.setWidth 32 = 64#32 := by decide
  have h96eq : (96 : Int64).toBitVec.setWidth 32 = 96#32 := by decide
  intro sumUV
  refine Nat.strongRecOn sumUV fun sumUV ih d stkLo stkHi uWs vWs x1Ws x2Ws hsum hloL hhiL
      huL hvL hx1L hx2L hRa hWs huPos hvPos hgcd hx1Lt hx2Lt hinv1 hinv2 hsp hmem hro hFd hpost =>
        ?_
  obtain ⟨hstkHas, huHas, hvHas⟩ := beeu_mem_has hhiL huL hvL hmem
  refine verifyStep_lw (pc := 0x6de) (sz := 2) (rd := .x10) (rs1 := .x2) (off := 4) (v := ws)
    (by decide)
    (by rw [hsp, bv32_pos4, ← hWs]
        exact memHasWords_idx hstkHas (by rw [hhiL]; decide) (i := 1) (by omega))
    (by rw [hsp, bv32_pos4]; exact aligned_base_idx (k := 1) hspAl (by omega)) ?_
  refine verifyStep_jal (pc := 0x6e0) (sz := 2) (tgt := 0x532) (rd := .x1) (off := -430)
    (by decide) (by decide) (by decide) (by decide) ?_
  refine eventually_verifyStep_join (is_one8_spec (retPc :=
    0x6e2) huL (by decide) (by decide) hwsAl (by omega)
    (by vreg_norm) (by vreg_norm) huHas fun d1 hd1m hlp1 ha0_1 => ?_)
  have hsp1 : d1.regs.get .x2 = sp16 := by rw [hlp1.1]; vreg_norm; exact hsp
  refine verifyStep_bne (pc := 0x6e2) (sz := 2) (tgt := 0x758) (rs1 := .x10) (rs2 := .x0) (off :=
    118)
    (by decide) (by decide) (by decide) (by decide) ?_
  rw [ha0_1, RegFile.get_x0]
  by_cases hu1 : evalWords32 uWs = 1
  · simp only [hu1, ↓reduceIte]
    refine verifyStep_lw (pc := 0x758) (sz := 2) (rd := .x1) (rs1 := .x2) (off := 0)
      (v := BitVec.ofNat 32 retPc) (by decide)
      (by rw [hd1m, hsp1, bv32_add_zero_i64, ← hRa]
          simpa using memHasWords_idx hstkHas (by rw [hhiL]; decide) (i := 0) (by omega))
      (by rw [hsp1, bv32_add_zero_i64]; exact isAligned_w32_of_mod hspAl) ?_
    refine verifyStep_alu (pc := 0x75a) (sz := 2) (op :=
      .ADDI .x2 .x2 (.int64 16)) (by decide) rfl ?_
    refine verifyStep_jalr0 (pc := 0x75c) (sz := 2) (rd := .x0) (rs1 := .x1) (retPc := retPc)
      (by decide) (by vreg_norm) hretEven hretLt ?_
    have hmul1 : (evalWords32 x1Ws * s) % n256 = 1 := by
      rw [hinv1, hu1, Nat.mod_eq_of_lt n256_gt_one]
    exact .done _ (hpost _ stkLo stkHi uWs vWs x1Ws x2Ws hloL hhiL huL hvL hx1L hx2L
      (eq_ordInvChain_of_mul_one hs1 hsn hx1Lt hmul1)
      (by vreg_norm; rw [hsp1, show (16 : Int64).toBitVec.setWidth 32 = 16#32 by decide])
      (hd1m.symm ▸ hmem) (hd1m.symm ▸ hro) (hd1m.symm ▸ hFd))
  · simp only [hu1, ↓reduceIte]
    refine verifyStep_lw (pc := 0x6e4) (sz := 2) (rd := .x10) (rs1 := .x2) (off := 4) (v := ws)
      (by decide)
      (by rw [hd1m, hsp1, bv32_pos4, ← hWs]
          exact memHasWords_idx hstkHas (by rw [hhiL]; decide) (i := 1) (by omega))
      (by rw [hsp1, bv32_pos4]; exact aligned_base_idx (k := 1) hspAl (by omega)) ?_
    refine verifyStep_alu (pc := 0x6e6) (sz := 4) (op := .ADDI .x10 .x10 (.int64 32))
      (by decide) rfl ?_
    refine verifyStep_jal (pc := 0x6ea) (sz := 2) (tgt := 0x532) (rd := .x1) (off := -440)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine eventually_verifyStep_join (is_one8_spec (retPc := 0x6ec) hvL (by decide) (by decide)
      (by omega) (by omega) (by vreg_norm) (by vreg_norm; rw [h32eq])
      (hd1m.symm ▸ hvHas) fun d2 hd2m hlp2 ha0_2 => ?_)
    have hsp2 : d2.regs.get .x2 = sp16 := by rw [hlp2.1]; vreg_norm; exact hsp1
    have hd2m' : d2.dmem = d.dmem := hd2m.trans hd1m
    refine verifyStep_bne (pc := 0x6ec) (sz := 2) (tgt := 0x74a) (rs1 := .x10) (rs2 := .x0) (off :=
      94)
      (by decide) (by decide) (by decide) (by decide) ?_
    rw [ha0_2, RegFile.get_x0]
    by_cases hv1 : evalWords32 vWs = 1
    · simp only [hv1, ↓reduceIte]
      exact beeu_v1_ret hretEven hretLt hs1 hsn hspAl (by omega) hwsAl hwsRo hloL hhiL huL hvL
        hx1L hx2L hRa hWs hv1 hx2Lt hinv2 hFx1 hsp2 (hd2m'.symm ▸ hmem) (hd2m'.symm ▸ hro)
        (hd2m'.symm ▸ hFd) hpost
    · simp only [hv1, ↓reduceIte]
      refine verifyStep_lw (pc := 0x6ee) (sz := 2) (rd := .x10) (rs1 := .x2) (off := 4) (v := ws)
        (by decide)
        (by rw [hd2m', hsp2, bv32_pos4, ← hWs]
            exact memHasWords_idx hstkHas (by rw [hhiL]; decide) (i := 1) (by omega))
        (by rw [hsp2, bv32_pos4]; exact aligned_base_idx (k := 1) hspAl (by omega)) ?_
      refine verifyStep_alu (pc := 0x6f0) (sz := 4) (op := .ADDI .x11 .x10 (.int64 64))
        (by decide) rfl ?_
      refine verifyStep_jal (pc := 0x6f4) (sz := 2) (tgt := 0x678) (rd := .x1) (off := -124)
        (by decide) (by decide) (by decide) (by decide) ?_
      have hmemH1 : d.dmem =⋆ WordsAt (sp16 - 16#32) stkLo ⋆
          (WordsAt ws uWs ⋆ (WordsAt (ws + 64#32) x1Ws ⋆
            (WordsAt sp16 stkHi ⋆ (WordsAt (ws + 32#32) vWs ⋆ (WordsAt (ws + 96#32) x2Ws ⋆
              R))))) := by
        have h1 := Std.ExtHashMap.sep_comm_l (WordsAt (ws + 32#32) vWs) (WordsAt (ws + 64#32) x1Ws)
          (WordsAt (ws + 96#32) x2Ws ⋆ R)
        have h2 := Std.ExtHashMap.sep_comm_l (WordsAt sp16 stkHi) (WordsAt ws uWs)
          (WordsAt (ws + 64#32) x1Ws ⋆ (WordsAt (ws + 32#32) vWs ⋆ (WordsAt (ws + 96#32) x2Ws ⋆ R)))
        have h3 := Std.ExtHashMap.sep_comm_l (WordsAt sp16 stkHi) (WordsAt (ws + 64#32) x1Ws)
          (WordsAt (ws + 32#32) vWs ⋆ (WordsAt (ws + 96#32) x2Ws ⋆ R))
        rw [h1, h2, h3] at hmem
        exact hmem
      refine eventually_verifyStep_join (halve_pair_spec (sp := sp16) (uPtr := ws)
        (xPtr := ws + 64#32) (s := s) (retPc := 0x6f6) huL hx1L hloL (by decide) (by decide)
        huPos hx1Lt hinv1 hspGe hspAl hwsAl (by omega) ⟨hwsRo.1, by omega⟩ ⟨by omega, by omega⟩
        ⟨hspLoRo.1, by omega⟩ hFu hFx1 hFspLo (by vreg_norm) (by vreg_norm; exact hsp2)
        (by vreg_norm) (by vreg_norm; rw [h64eq]) (hd2m'.symm ▸ hmemH1) (hd2m'.symm ▸ hro)
        (hd2m'.symm ▸ hFd) fun d3 stkLo1 u1 x1_1 ku hlo1L hu1L hx1_1L huEq hu1Pos _ hx1_1Lt
          hinv1' hsp3 hmemH1' hro3 hF3 => ?_)
      have hstkHas3 : MemHasWords d3.dmem sp16 stkHi := by
        have h1 := Std.ExtHashMap.sep_comm_l (WordsAt (ws + 64#32) x1_1) (WordsAt sp16 stkHi)
          (WordsAt (ws + 32#32) vWs ⋆ (WordsAt (ws + 96#32) x2Ws ⋆ R))
        have h2 := Std.ExtHashMap.sep_comm_l (WordsAt ws u1) (WordsAt sp16 stkHi)
          (WordsAt (ws + 64#32) x1_1 ⋆ (WordsAt (ws + 32#32) vWs ⋆ (WordsAt (ws + 96#32) x2Ws ⋆ R)))
        have h3 := Std.ExtHashMap.sep_comm_l (WordsAt (sp16 - 16#32) stkLo1) (WordsAt sp16 stkHi)
          (WordsAt ws u1 ⋆ (WordsAt (ws + 64#32) x1_1 ⋆ (WordsAt (ws + 32#32) vWs ⋆ (WordsAt (ws +
            96#32) x2Ws ⋆ R))))
        rw [h1, h2, h3] at hmemH1'
        exact memHasWords_of_sep hmemH1' (by rw [hhiL]; decide)
      refine verifyStep_lw (pc := 0x6f6) (sz := 2) (rd := .x10) (rs1 := .x2) (off := 4) (v := ws)
        (by decide)
        (by rw [hsp3, bv32_pos4, ← hWs]
            exact memHasWords_idx hstkHas3 (by rw [hhiL]; decide) (i := 1) (by omega))
        (by rw [hsp3, bv32_pos4]; exact aligned_base_idx (k := 1) hspAl (by omega)) ?_
      refine verifyStep_aluRun (pc := 0x6f8) (n := 2) (pcEnd := 0x700)
        (ops := [(0x6f8, .ADDI .x11 .x10 (.int64 96)), (0x6fc, .ADDI .x10 .x10 (.int64 32))])
        (by decide) ?_
      refine verifyStep_jal (pc := 0x700) (sz := 2) (tgt := 0x678) (rd := .x1) (off := -136)
        (by decide) (by decide) (by decide) (by decide) ?_
      have hmemH2 : d3.dmem =⋆ WordsAt (sp16 - 16#32) stkLo1 ⋆
          (WordsAt (ws + 32#32) vWs ⋆ (WordsAt (ws + 96#32) x2Ws ⋆
            (WordsAt sp16 stkHi ⋆ (WordsAt ws u1 ⋆ (WordsAt (ws + 64#32) x1_1 ⋆ R))))) := by
        have h1 := Std.ExtHashMap.sep_comm_l (WordsAt sp16 stkHi) (WordsAt (ws + 32#32) vWs)
          (WordsAt (ws + 96#32) x2Ws ⋆ R)
        have h2 := Std.ExtHashMap.sep_comm_l (WordsAt sp16 stkHi) (WordsAt (ws + 96#32) x2Ws) R
        have h3 := Std.ExtHashMap.sep_comm_l (WordsAt (ws + 64#32) x1_1) (WordsAt (ws + 32#32) vWs)
          (WordsAt (ws + 96#32) x2Ws ⋆ (WordsAt sp16 stkHi ⋆ R))
        have h4 := Std.ExtHashMap.sep_comm_l (WordsAt (ws + 64#32) x1_1) (WordsAt (ws + 96#32) x2Ws)
          (WordsAt sp16 stkHi ⋆ R)
        have h5 := Std.ExtHashMap.sep_comm_l (WordsAt (ws + 64#32) x1_1) (WordsAt sp16 stkHi) R
        have h6 := Std.ExtHashMap.sep_comm_l (WordsAt ws u1) (WordsAt (ws + 32#32) vWs)
          (WordsAt (ws + 96#32) x2Ws ⋆ (WordsAt sp16 stkHi ⋆ (WordsAt (ws + 64#32) x1_1 ⋆ R)))
        have h7 := Std.ExtHashMap.sep_comm_l (WordsAt ws u1) (WordsAt (ws + 96#32) x2Ws)
          (WordsAt sp16 stkHi ⋆ (WordsAt (ws + 64#32) x1_1 ⋆ R))
        have h8 := Std.ExtHashMap.sep_comm_l (WordsAt ws u1) (WordsAt sp16 stkHi)
          (WordsAt (ws + 64#32) x1_1 ⋆ R)
        rw [h1, h2, h3, h4, h5, h6, h7, h8] at hmemH1'
        exact hmemH1'
      refine eventually_verifyStep_join (halve_pair_spec (sp := sp16) (uPtr := ws + 32#32)
        (xPtr := ws + 96#32) (s := s) (retPc := 0x702) hvL hx2L hlo1L (by decide) (by decide)
        hvPos hx2Lt hinv2 hspGe hspAl (by omega) (by omega) ⟨by omega, by omega⟩ ⟨by omega,
          by omega⟩
        ⟨hspLoRo.1, by omega⟩ hFv hFx2 hFspLo (by vreg_norm) (by vreg_norm; exact hsp3)
        (by vreg_norm; rw [h32eq]) (by vreg_norm; rw [h96eq]) hmemH2 hro3 hF3
        fun d4 stkLo2 v1 x2_1 kv hlo2L hv1L hx2_1L hvEq hv1Pos _ hx2_1Lt hinv2' hsp4 hmemH2' hro4
          hF4 => ?_)
      have hmem4Base : d4.dmem =⋆ WordsAt (sp16 - 16#32) stkLo2 ⋆ (WordsAt sp16 stkHi ⋆
          (WordsAt ws u1 ⋆ (WordsAt (ws + 32#32) v1 ⋆
            (WordsAt (ws + 64#32) x1_1 ⋆ (WordsAt (ws + 96#32) x2_1 ⋆ R))))) := by
        have h1 := Std.ExtHashMap.sep_comm_l (WordsAt (ws + 96#32) x2_1) (WordsAt sp16 stkHi)
          (WordsAt ws u1 ⋆ (WordsAt (ws + 64#32) x1_1 ⋆ R))
        have h2 := Std.ExtHashMap.sep_comm_l (WordsAt (ws + 32#32) v1) (WordsAt sp16 stkHi)
          (WordsAt (ws + 96#32) x2_1 ⋆ (WordsAt ws u1 ⋆ (WordsAt (ws + 64#32) x1_1 ⋆ R)))
        have h3 := Std.ExtHashMap.sep_comm_l (WordsAt (ws + 96#32) x2_1) (WordsAt ws u1)
          (WordsAt (ws + 64#32) x1_1 ⋆ R)
        have h4 := Std.ExtHashMap.sep_comm_l (WordsAt (ws + 32#32) v1) (WordsAt ws u1)
          (WordsAt (ws + 96#32) x2_1 ⋆ (WordsAt (ws + 64#32) x1_1 ⋆ R))
        have h5 := Std.ExtHashMap.sep_comm_l (WordsAt (ws + 96#32) x2_1) (WordsAt (ws +
          64#32) x1_1) R
        rw [h1, h2, h3, h4, h5] at hmemH2'
        exact hmemH2'
      have hstkHas4 : MemHasWords d4.dmem sp16 stkHi := by
        have h := Std.ExtHashMap.sep_comm_l (WordsAt (sp16 - 16#32) stkLo2) (WordsAt sp16 stkHi)
          (WordsAt ws u1 ⋆ (WordsAt (ws + 32#32) v1 ⋆ (WordsAt (ws + 64#32) x1_1 ⋆ (WordsAt (ws +
            96#32) x2_1 ⋆ R))))
        exact memHasWords_of_sep (h ▸ hmem4Base) (by rw [hhiL]; decide)
      have hu1Has : MemHasWords d4.dmem ws u1 := by
        have h1 := Std.ExtHashMap.sep_comm_l (WordsAt sp16 stkHi) (WordsAt ws u1)
          (WordsAt (ws + 32#32) v1 ⋆ (WordsAt (ws + 64#32) x1_1 ⋆ (WordsAt (ws + 96#32) x2_1 ⋆ R)))
        have h2 := Std.ExtHashMap.sep_comm_l (WordsAt (sp16 - 16#32) stkLo2) (WordsAt ws u1)
          (WordsAt sp16 stkHi ⋆ (WordsAt (ws + 32#32) v1 ⋆ (WordsAt (ws + 64#32) x1_1 ⋆
            (WordsAt (ws + 96#32) x2_1 ⋆ R))))
        rw [h1, h2] at hmem4Base
        exact memHasWords_of_sep hmem4Base (by rw [hu1L]; decide)
      have hv1Has : MemHasWords d4.dmem (ws + 32#32) v1 := by
        have h1 := Std.ExtHashMap.sep_comm_l (WordsAt ws u1) (WordsAt (ws + 32#32) v1)
          (WordsAt (ws + 64#32) x1_1 ⋆ (WordsAt (ws + 96#32) x2_1 ⋆ R))
        have h2 := Std.ExtHashMap.sep_comm_l (WordsAt sp16 stkHi) (WordsAt (ws + 32#32) v1)
          (WordsAt ws u1 ⋆ (WordsAt (ws + 64#32) x1_1 ⋆ (WordsAt (ws + 96#32) x2_1 ⋆ R)))
        have h3 := Std.ExtHashMap.sep_comm_l (WordsAt (sp16 - 16#32) stkLo2) (WordsAt (ws +
          32#32) v1)
          (WordsAt sp16 stkHi ⋆ (WordsAt ws u1 ⋆ (WordsAt (ws + 64#32) x1_1 ⋆ (WordsAt (ws +
            96#32) x2_1 ⋆ R))))
        rw [h1, h2, h3] at hmem4Base
        exact memHasWords_of_sep hmem4Base (by rw [hv1L]; decide)
      refine verifyStep_lw (pc := 0x702) (sz := 2) (rd := .x10) (rs1 := .x2) (off := 4) (v := ws)
        (by decide)
        (by rw [hsp4, bv32_pos4, ← hWs]
            exact memHasWords_idx hstkHas4 (by rw [hhiL]; decide) (i := 1) (by omega))
        (by rw [hsp4, bv32_pos4]; exact aligned_base_idx (k := 1) hspAl (by omega)) ?_
      refine verifyStep_alu (pc := 0x704) (sz := 4) (op := .ADDI .x11 .x10 (.int64 32))
        (by decide) rfl ?_
      refine verifyStep_jal (pc := 0x708) (sz := 2) (tgt := 0x564) (rd := .x1) (off := -420)
        (by decide) (by decide) (by decide) (by decide) ?_
      refine eventually_verifyStep_join (lt8_spec (retPc :=
        0x70a) hu1L hv1L (by decide) (by decide) hwsAl
        (by omega) (by omega) (by omega) (by vreg_norm) (by vreg_norm)
        (by vreg_norm; rw [h32eq]) hu1Has hv1Has fun d5 hd5m hlp5 ha0_5 => ?_)
      have hsp5 : d5.regs.get .x2 = sp16 := by rw [hlp5.1]; vreg_norm; exact hsp4
      refine verifyStep_lw (pc := 0x70a) (sz := 2) (rd := .x13) (rs1 := .x2) (off := 4) (v := ws)
        (by decide)
        (by rw [hd5m, hsp5, bv32_pos4, ← hWs]
            exact memHasWords_idx hstkHas4 (by rw [hhiL]; decide) (i := 1) (by omega))
        (by rw [hsp5, bv32_pos4]; exact aligned_base_idx (k := 1) hspAl (by omega)) ?_
      refine verifyStep_beq (pc := 0x70c) (sz := 2) (tgt := 0x716) (rs1 := .x10) (rs2 :=
        .x0) (off := 10)
        (by decide) (by decide) (by decide) (by decide) ?_
      vreg_norm
      rw [ha0_5]
      have hgcd1 : Nat.gcd (evalWords32 u1) (evalWords32 v1) = 1 := by
        have hg1 := gcd_div_pow2 hgcd huEq
        rw [Nat.gcd_comm] at hg1 ⊢
        exact gcd_div_pow2 hg1 hvEq
      have hu1Le : evalWords32 u1 ≤ evalWords32 uWs := by
        have h1 : 1 ≤ 2 ^ ku := Nat.one_le_two_pow
        have := Nat.mul_le_mul_right (evalWords32 u1) h1
        omega
      have hv1Le : evalWords32 v1 ≤ evalWords32 vWs := by
        have h1 : 1 ≤ 2 ^ kv := Nat.one_le_two_pow
        have := Nat.mul_le_mul_right (evalWords32 v1) h1
        omega
      have hneq : evalWords32 u1 ≠ evalWords32 v1 :=
        beeu_neq_after_halve hgcd hu1 hv1 huEq hvEq
      by_cases hltUV : evalWords32 u1 < evalWords32 v1
      · simp only [hltUV, ↓reduceIte, show (1#32 : BitVec 32) ≠ 0#32 by decide]
        refine verifyStep_aluRun (pc := 0x70e) (n := 2) (pcEnd := 0x714)
          (ops := [(0x70e, .ADDI .x10 .x13 (.int64 32)), (0x712,
            .ADD .x12 .x0 .x13)]) (by decide) ?_
        refine verifyStep_jal (pc := 0x714) (sz := 2) (tgt := 0x71c) (rd := .x0) (off := 8)
          (by decide) (by decide) (by decide) (by decide) ?_
        have hmemV : d4.dmem =⋆ WordsAt sp16 stkHi ⋆
            (WordsAt (ws + 32#32) v1 ⋆ (WordsAt ws u1 ⋆
              (WordsAt (ws + 32#32 + 64#32) x2_1 ⋆ (WordsAt (ws + 64#32) x1_1 ⋆
                (WordsAt (sp16 - 16#32) stkLo2 ⋆ R))))) := by
          rw [hws32_64]
          have h1 := Std.ExtHashMap.sep_comm_l (WordsAt (sp16 - 16#32) stkLo2) (WordsAt sp16 stkHi)
            (WordsAt ws u1 ⋆ (WordsAt (ws + 32#32) v1 ⋆ (WordsAt (ws + 64#32) x1_1 ⋆ (WordsAt (ws +
              96#32) x2_1 ⋆ R))))
          have h2 := Std.ExtHashMap.sep_comm_l (WordsAt (sp16 - 16#32) stkLo2) (WordsAt ws u1)
            (WordsAt (ws + 32#32) v1 ⋆ (WordsAt (ws + 64#32) x1_1 ⋆ (WordsAt (ws + 96#32) x2_1 ⋆
              R)))
          have h3 := Std.ExtHashMap.sep_comm_l (WordsAt (sp16 - 16#32) stkLo2) (WordsAt (ws +
            32#32) v1)
            (WordsAt (ws + 64#32) x1_1 ⋆ (WordsAt (ws + 96#32) x2_1 ⋆ R))
          have h4 := Std.ExtHashMap.sep_comm_l (WordsAt (sp16 - 16#32) stkLo2) (WordsAt (ws +
            64#32) x1_1)
            (WordsAt (ws + 96#32) x2_1 ⋆ R)
          have h5 := Std.ExtHashMap.sep_comm_l (WordsAt (sp16 - 16#32) stkLo2) (WordsAt (ws +
            96#32) x2_1) R
          have h6 := Std.ExtHashMap.sep_comm_l (WordsAt ws u1) (WordsAt (ws + 32#32) v1)
            (WordsAt (ws + 64#32) x1_1 ⋆ (WordsAt (ws + 96#32) x2_1 ⋆ (WordsAt (sp16 -
              16#32) stkLo2 ⋆ R)))
          have h7 := Std.ExtHashMap.sep_comm_l (WordsAt (ws + 64#32) x1_1) (WordsAt (ws +
            96#32) x2_1)
            (WordsAt (sp16 - 16#32) stkLo2 ⋆ R)
          rw [h1, h2, h3, h4, h5, h6, h7] at hmem4Base
          exact hmem4Base
        refine beeu_sub_tail (sp16 := sp16) (hiPtr := ws + 32#32) (loPtr := ws) (s := s)
          hhiL hv1L hu1L hx2_1L hx1_1L hspAl (by omega) (by omega) hwsAl
          ⟨by omega, by omega⟩ ⟨hwsRo.1, by omega⟩ ⟨by rw [hws32_64]; omega,
            by rw [hws32_64]; omega⟩
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (Or.inr (by omega))
          (Or.inr (by rw [hws32_64]; omega)) hltUV hx2_1Lt hx1_1Lt hinv2' hinv1'
          hFspHi hFv (hws32_64.symm ▸ hFx2) (by vreg_norm; exact hsp5)
          (by vreg_norm; rw [h32eq]) (by vreg_norm) (hd5m.symm ▸ hmemV) (hd5m.symm ▸ hro4)
          (hd5m.symm ▸ hF4) ?_
        intro d6 stkHi' v2 x2_2 hhi'L hv2L hx2_2L hRa' hWs' hv2Eq hx2_2Lt hinv2'' hsp6 hmem6 hro6
          hF6
        rw [hws32_64] at hmem6
        have hmem6Re : d6.dmem =⋆ WordsAt (sp16 - 16#32) stkLo2 ⋆ (WordsAt sp16 stkHi' ⋆
            (WordsAt ws u1 ⋆ (WordsAt (ws + 32#32) v2 ⋆
              (WordsAt (ws + 64#32) x1_1 ⋆ (WordsAt (ws + 96#32) x2_2 ⋆ R))))) := by
          have h1 := Std.ExtHashMap.sep_comm_l (WordsAt (ws + 96#32) x2_2) (WordsAt (ws +
            64#32) x1_1)
            (WordsAt (sp16 - 16#32) stkLo2 ⋆ R)
          have h2 := Std.ExtHashMap.sep_comm_l (WordsAt (ws + 32#32) v2) (WordsAt ws u1)
            (WordsAt (ws + 64#32) x1_1 ⋆ (WordsAt (ws + 96#32) x2_2 ⋆ (WordsAt (sp16 -
              16#32) stkLo2 ⋆ R)))
          have h3 := Std.ExtHashMap.sep_comm_l (WordsAt (ws + 96#32) x2_2) (WordsAt (sp16 -
            16#32) stkLo2) R
          have h4 := Std.ExtHashMap.sep_comm_l (WordsAt (ws + 64#32) x1_1) (WordsAt (sp16 -
            16#32) stkLo2)
            (WordsAt (ws + 96#32) x2_2 ⋆ R)
          have h5 := Std.ExtHashMap.sep_comm_l (WordsAt (ws + 32#32) v2) (WordsAt (sp16 -
            16#32) stkLo2)
            (WordsAt (ws + 64#32) x1_1 ⋆ (WordsAt (ws + 96#32) x2_2 ⋆ R))
          have h6 := Std.ExtHashMap.sep_comm_l (WordsAt ws u1) (WordsAt (sp16 - 16#32) stkLo2)
            (WordsAt (ws + 32#32) v2 ⋆ (WordsAt (ws + 64#32) x1_1 ⋆ (WordsAt (ws + 96#32) x2_2 ⋆
              R)))
          have h7 := Std.ExtHashMap.sep_comm_l (WordsAt sp16 stkHi') (WordsAt (sp16 - 16#32) stkLo2)
            (WordsAt ws u1 ⋆ (WordsAt (ws + 32#32) v2 ⋆ (WordsAt (ws + 64#32) x1_1 ⋆ (WordsAt (ws +
              96#32) x2_2 ⋆ R))))
          rw [h1, h2, h3, h4, h5, h6, h7] at hmem6
          exact hmem6
        have hgcd2 : Nat.gcd (evalWords32 u1) (evalWords32 v2) = 1 := by
          rw [hv2Eq, Nat.gcd_comm, gcd_sub_of_lt hltUV, Nat.gcd_comm]
          exact hgcd1
        exact ih (evalWords32 u1 + evalWords32 v2) (by omega) d6 stkLo2 stkHi' u1 v2 x1_1 x2_2
          rfl hlo2L hhi'L hu1L hv2L hx1_1L hx2_2L (hRa'.trans hRa) (hWs'.trans hWs)
          hu1Pos (by omega) hgcd2 hx1_1Lt hx2_2Lt hinv1' hinv2'' hsp6 hmem6Re hro6 hF6 hpost
      · simp only [hltUV, ↓reduceIte]
        have hltVU : evalWords32 v1 < evalWords32 u1 := by omega
        refine verifyStep_aluRun (pc := 0x716) (n := 2) (pcEnd := 0x71c)
          (ops := [(0x716, .ADD .x10 .x0 .x13), (0x718,
            .ADDI .x12 .x13 (.int64 32))]) (by decide) ?_
        have hmemU : d4.dmem =⋆ WordsAt sp16 stkHi ⋆
            (WordsAt ws u1 ⋆ (WordsAt (ws + 32#32) v1 ⋆
              (WordsAt (ws + 64#32) x1_1 ⋆ (WordsAt (ws + 32#32 + 64#32) x2_1 ⋆
                (WordsAt (sp16 - 16#32) stkLo2 ⋆ R))))) := by
          rw [hws32_64]
          have h1 := Std.ExtHashMap.sep_comm_l (WordsAt (sp16 - 16#32) stkLo2) (WordsAt sp16 stkHi)
            (WordsAt ws u1 ⋆ (WordsAt (ws + 32#32) v1 ⋆ (WordsAt (ws + 64#32) x1_1 ⋆ (WordsAt (ws +
              96#32) x2_1 ⋆ R))))
          have h2 := Std.ExtHashMap.sep_comm_l (WordsAt (sp16 - 16#32) stkLo2) (WordsAt ws u1)
            (WordsAt (ws + 32#32) v1 ⋆ (WordsAt (ws + 64#32) x1_1 ⋆ (WordsAt (ws + 96#32) x2_1 ⋆
              R)))
          have h3 := Std.ExtHashMap.sep_comm_l (WordsAt (sp16 - 16#32) stkLo2) (WordsAt (ws +
            32#32) v1)
            (WordsAt (ws + 64#32) x1_1 ⋆ (WordsAt (ws + 96#32) x2_1 ⋆ R))
          have h4 := Std.ExtHashMap.sep_comm_l (WordsAt (sp16 - 16#32) stkLo2) (WordsAt (ws +
            64#32) x1_1)
            (WordsAt (ws + 96#32) x2_1 ⋆ R)
          have h5 := Std.ExtHashMap.sep_comm_l (WordsAt (sp16 - 16#32) stkLo2) (WordsAt (ws +
            96#32) x2_1) R
          rw [h1, h2, h3, h4, h5] at hmem4Base
          exact hmem4Base
        refine beeu_sub_tail (sp16 := sp16) (hiPtr := ws) (loPtr := ws + 32#32) (s := s)
          hhiL hu1L hv1L hx1_1L hx2_1L hspAl (by omega) hwsAl (by omega)
          ⟨hwsRo.1, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          ⟨by rw [hws32_64]; omega, by rw [hws32_64]; omega⟩ ⟨by omega, by omega⟩
          (Or.inl (by omega)) (Or.inl (by rw [hws32_64]; omega)) hltVU hx1_1Lt hx2_1Lt hinv1' hinv2'
          hFspHi hFu hFx1 (by vreg_norm; exact hsp5) (by vreg_norm) (by vreg_norm; rw [h32eq])
          (hd5m.symm ▸ hmemU) (hd5m.symm ▸ hro4) (hd5m.symm ▸ hF4) ?_
        intro d6 stkHi' u2 x1_2 hhi'L hu2L hx1_2L hRa' hWs' hu2Eq hx1_2Lt hinv1'' hsp6 hmem6 hro6
          hF6
        rw [hws32_64] at hmem6
        have hmem6Re : d6.dmem =⋆ WordsAt (sp16 - 16#32) stkLo2 ⋆ (WordsAt sp16 stkHi' ⋆
            (WordsAt ws u2 ⋆ (WordsAt (ws + 32#32) v1 ⋆
              (WordsAt (ws + 64#32) x1_2 ⋆ (WordsAt (ws + 96#32) x2_1 ⋆ R))))) := by
          have h1 := Std.ExtHashMap.sep_comm_l (WordsAt (ws + 96#32) x2_1) (WordsAt (sp16 -
            16#32) stkLo2) R
          have h2 := Std.ExtHashMap.sep_comm_l (WordsAt (ws + 64#32) x1_2) (WordsAt (sp16 -
            16#32) stkLo2)
            (WordsAt (ws + 96#32) x2_1 ⋆ R)
          have h3 := Std.ExtHashMap.sep_comm_l (WordsAt (ws + 32#32) v1) (WordsAt (sp16 -
            16#32) stkLo2)
            (WordsAt (ws + 64#32) x1_2 ⋆ (WordsAt (ws + 96#32) x2_1 ⋆ R))
          have h4 := Std.ExtHashMap.sep_comm_l (WordsAt ws u2) (WordsAt (sp16 - 16#32) stkLo2)
            (WordsAt (ws + 32#32) v1 ⋆ (WordsAt (ws + 64#32) x1_2 ⋆ (WordsAt (ws + 96#32) x2_1 ⋆
              R)))
          have h5 := Std.ExtHashMap.sep_comm_l (WordsAt sp16 stkHi') (WordsAt (sp16 - 16#32) stkLo2)
            (WordsAt ws u2 ⋆ (WordsAt (ws + 32#32) v1 ⋆ (WordsAt (ws + 64#32) x1_2 ⋆ (WordsAt (ws +
              96#32) x2_1 ⋆ R))))
          rw [h1, h2, h3, h4, h5] at hmem6
          exact hmem6
        have hgcd2 : Nat.gcd (evalWords32 u2) (evalWords32 v1) = 1 := by
          rw [hu2Eq, gcd_sub_of_lt hltVU]
          exact hgcd1
        exact ih (evalWords32 u2 + evalWords32 v1) (by omega) d6 stkLo2 stkHi' u2 v1 x1_2 x2_1
          rfl hlo2L hhi'L hu2L hv1L hx1_2L hx2_1L (hRa'.trans hRa) (hWs'.trans hWs)
          (by omega) hv1Pos hgcd2 hx1_2Lt hx2_1Lt hinv1'' hinv2' hsp6 hmem6Re hro6 hF6 hpost

/-- Full specification of `beeu_inv_n` (`0x6b0`): computes `ordInvChain (evalWords32 sWs)` into
`ws + 64` (slot 2 of the 128-byte workspace `ws`), using 32 bytes of stack `[sp - 32, sp)`. -/
theorem beeu_inv_n_spec {d : MachineData 32} {ws sPtr sp : BitVec 32}
    {wsOld sWs stkOld : List (BitVec 32)} {retPc : Nat}
    {R F : Mem 32 → Prop} {post : MachineState 32 → Prop}
    (hwsLen : wsOld.length = 32) (hsLen : sWs.length = 8) (hstkLen : stkOld.length = 8)
    (hretEven : retPc % 2 = 0) (hretLt : retPc < 2 ^ 32)
    (hs1 : 1 ≤ evalWords32 sWs) (hsn : evalWords32 sWs < n256)
    (hspGe : 32 ≤ sp.toNat) (hspAl : sp.toNat % 4 = 0)
    (hwsAl : ws.toNat % 4 = 0) (hsAl : sPtr.toNat % 4 = 0) (hsFit : sPtr.toNat + 32 ≤ 2 ^ 32)
    (hspRo : 0x0d24 ≤ (sp - 32#32).toNat ∧ (sp - 32#32).toNat + 32 ≤ 0x1000)
    (hwsRo : 0x0d24 ≤ ws.toNat ∧ ws.toNat + 128 ≤ 0x1000)
    (hdisjS_stk : (sp - 32#32).toNat + 32 ≤ sPtr.toNat ∨ sPtr.toNat + 32 ≤ (sp - 32#32).toNat)
    (hnpS_ws : NonPartialOverlap ws sPtr 8)
    (hFsp : FramePreserved (sp - 32#32) 8 F) (hFws : FramePreserved ws 32 F)
    (hra : d.regs.get .x1 = BitVec.ofNat 32 retPc) (hsp : d.regs.get .x2 = sp)
    (ha0 : d.regs.get .x10 = ws) (ha1 : d.regs.get .x11 = sPtr)
    (hmem : d.dmem =⋆ WordsAt (sp - 32#32) stkOld ⋆ (WordsAt ws wsOld ⋆ R))
    (hHasS : MemHasWords d.dmem sPtr sWs) (hro : HasVerifyRodata d.dmem) (hFd : F d.dmem)
    (hpost : ∀ (d' : MachineData 32) (stk' ws' : List (BitVec 32)),
      stk'.length = 8 → ws'.length = 32 →
      evalWords32 ((ws'.drop 16).take 8) = ordInvChain (evalWords32 sWs) →
      d'.regs.get .x2 = sp →
      (d'.dmem =⋆ WordsAt (sp - 32#32) stk' ⋆ (WordsAt ws ws' ⋆ R)) →
      HasVerifyRodata d'.dmem → F d'.dmem → post ⟨d', Int64.ofNat retPc⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat 0x6b0⟩ := by
  let sp16 := sp - 16#32
  have hsp32Eq : sp16 - 16#32 = sp - 32#32 := by
    simp only [sp16, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  have hsp16Nat : sp16.toNat = sp.toNat - 16 := by
    simp only [sp16, BitVec.toNat_sub, show (16#32 : BitVec 32).toNat = 16 by decide]
    have := sp.isLt; omega
  have hsp32Nat : (sp - 32#32).toNat = sp.toNat - 32 := by
    simp only [BitVec.toNat_sub, show (32#32 : BitVec 32).toNat = 32 by decide]
    have := sp.isLt; omega
  have hsp16Al : sp16.toNat % 4 = 0 := by omega
  have hsp16Fit : sp16.toNat + 16 ≤ 2 ^ 32 := by have := sp.isLt; omega
  have hspAdd16 : sp - 32#32 + 16#32 = sp16 := by
    rw [← hsp32Eq, BitVec.sub_eq_add_neg, BitVec.add_assoc,
      show (-16#32 : BitVec 32) + 16#32 = 0#32 by decide, BitVec.add_zero]
  have hstkSplit : WordsAt (sp - 32#32) stkOld =
      WordsAt (sp - 32#32) (stkOld.take 4) ⋆ WordsAt sp16 (stkOld.drop 4) := by
    have h := WordsAt_append (sp - 32#32) (stkOld.take 4) (stkOld.drop 4) (by simp [hstkLen])
    rw [List.take_append_drop, List.length_take_of_le (by omega : 4 ≤ stkOld.length)] at h
    simpa [show BitVec.ofNat 32 (4 * 4) = 16#32 by decide, hspAdd16] using h
  have hwsSplit : WordsAt ws wsOld =
      WordsAt ws (wsOld.take 8) ⋆
        (WordsAt (ws + 32#32) ((wsOld.drop 8).take 8) ⋆
          WordsAt (ws + 64#32) (wsOld.drop 16)) := by
    have h1 := WordsAt_append ws (wsOld.take 8) (wsOld.drop 8) (by simp [hwsLen])
    rw [List.take_append_drop, List.length_take_of_le (by omega : 8 ≤ wsOld.length)] at h1
    have h2 := WordsAt_append (ws + 32#32) ((wsOld.drop 8).take 8) ((wsOld.drop 8).drop 8)
      (by simp [hwsLen])
    rw [List.take_append_drop, List.length_take_of_le (by simp [hwsLen]), List.drop_drop,
      show 8 + 8 = 16 by decide, BitVec.add_assoc,
      show (32#32 : BitVec 32) + BitVec.ofNat 32 (4 * 8) = 64#32 by decide] at h2
    rw [h1, show BitVec.ofNat 32 (4 * 8) = 32#32 by decide, h2]
  rw [hstkSplit, hwsSplit, Std.ExtHashMap.sep_assoc] at hmem
  have hmemStkHi : d.dmem =⋆ WordsAt sp16 (stkOld.drop 4) ⋆
      (WordsAt (sp - 32#32) (stkOld.take 4) ⋆
        (WordsAt ws (wsOld.take 8) ⋆
          (WordsAt (ws + 32#32) ((wsOld.drop 8).take 8) ⋆
            (WordsAt (ws + 64#32) (wsOld.drop 16) ⋆ R)))) := by
    rw [Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_assoc] at hmem
    have h := Std.ExtHashMap.sep_comm_l (WordsAt (sp - 32#32) (stkOld.take 4))
      (WordsAt sp16 (stkOld.drop 4))
      (WordsAt ws (wsOld.take 8) ⋆ (WordsAt (ws + 32#32) ((wsOld.drop 8).take 8) ⋆
        (WordsAt (ws + 64#32) (wsOld.drop 16) ⋆ R)))
    exact h ▸ hmem
  let Fro : Mem 32 → Prop := fun dm => F dm ∧ HasVerifyRodata dm
  have hFroSpHi : FramePreserved sp16 4 (fun dm => Fro dm ∧ MemHasWords dm sPtr sWs) :=
    framePreserved_and
      (framePreserved_and (fun dm a v h h1 h2 => hFsp dm a v h (by omega) (by omega))
        (framePreserved_rodata (by omega) (by omega)))
      (framePreserved_hasWords (by omega) (by rw [hsLen]; omega)
        (by rw [hsLen]; rcases hdisjS_stk with h | h <;> omega))
  have hFroWs0 : FramePreserved ws 8 Fro :=
    framePreserved_and (fun dm a v h h1 h2 => hFws dm a v h h1 (by omega))
      (framePreserved_rodata hwsRo.1 (by omega))
  have hFroWs1 : FramePreserved (ws + 32#32) 8 Fro := by
    have h32 : (ws + 32#32).toNat = ws.toNat + 32 := by
      simp only [BitVec.toNat_add, show (32#32 : BitVec 32).toNat = 32 by decide]; omega
    exact framePreserved_and (fun dm a v h h1 h2 => hFws dm a v h (by omega) (by omega))
      (framePreserved_rodata (by omega) (by omega))
  have hFroWs23 : FramePreserved (ws + 64#32) 16 Fro := by
    have h64 : (ws + 64#32).toNat = ws.toNat + 64 := by
      simp only [BitVec.toNat_add, show (64#32 : BitVec 32).toNat = 64 by decide]; omega
    exact framePreserved_and (fun dm a v h h1 h2 => hFws dm a v h (by omega) (by omega))
      (framePreserved_rodata (by omega) (by omega))
  refine verifyStep_aluRun (pc := 0x6b0) (n := 2) (pcEnd := 0x6b4)
    (ops := [(0x6b0, .ADDI .x0 .x0 (.int64 0)), (0x6b2, .ADDI .x2 .x2 (.int64 (-16)))])
    (by decide) ?_
  have hsp1 : (applyAluRun d.regs [(0x6b0, .ADDI .x0 .x0 (.int64 0)),
      (0x6b2, .ADDI .x2 .x2 (.int64 (-16)))]).get .x2 = sp16 := by
    vreg_norm; rw [hsp, bv32_sub16]
  refine verifyStep_sw_wordsAt (pc := 0x6b4) (sz := 2) (rs2 := .x1) (rs1 := .x2) (off := 0)
    (base := sp16) (ws := stkOld.drop 4) (i := 0) (by decide) hmemStkHi (by simp [hstkLen])
    (by simp [hstkLen]) (by rw [hsp1, bv32_add_zero_i64]; simp)
    (aligned_base_idx hsp16Al (by omega)) ?_
  intro dm1 hdm1 hmem1
  have hF1 := hdm1 ▸ framePreserved_idx' hFroSpHi hsp16Fit (by decide) ⟨⟨hFd, hro⟩, hHasS⟩
  refine verifyStep_sw_wordsAt (pc := 0x6b6) (sz := 2) (rs2 := .x10) (rs1 := .x2) (off := 4)
    (base := sp16) (i := 1) (by decide) hmem1 (by simp [hstkLen]) (by simp [hstkLen])
    (by rw [hsp1, bv32_pos4]) (aligned_base_idx hsp16Al (by omega)) ?_
  intro dm2 hdm2 hmem2
  have hF2 := hdm2 ▸ framePreserved_idx' hFroSpHi hsp16Fit (by decide) hF1
  have hra1 : (applyAluRun d.regs [(0x6b0, .ADDI .x0 .x0 (.int64 0)),
      (0x6b2, .ADDI .x2 .x2 (.int64 (-16)))]).get .x1 = BitVec.ofNat 32 retPc :=
        by vreg_norm; exact hra
  have ha01 : (applyAluRun d.regs [(0x6b0, .ADDI .x0 .x0 (.int64 0)),
      (0x6b2, .ADDI .x2 .x2 (.int64 (-16)))]).get .x10 = ws := by vreg_norm; exact ha0
  rw [hra1, ha01] at hmem2
  let stkHi0 := ((stkOld.drop 4).set 0 (BitVec.ofNat 32 retPc)).set 1 ws
  have hstkHi0L : stkHi0.length = 4 := by simp [stkHi0, hstkLen]
  refine verifyStep_alu (pc := 0x6b8) (sz := 2) (op := .ADDI .x12 .x0 (.int64 8)) (by decide) rfl ?_
  refine verifyStep_jal (pc := 0x6ba) (sz := 2) (tgt := 0x504) (rd := .x1) (off := -438)
    (by decide) (by decide) (by decide) (by decide) ?_
  have hmemU0 : dm2 =⋆ WordsAt ws (wsOld.take 8) ⋆
      (WordsAt (sp - 32#32) (stkOld.take 4) ⋆ (WordsAt sp16 stkHi0 ⋆
        (WordsAt (ws + 32#32) ((wsOld.drop 8).take 8) ⋆
          (WordsAt (ws + 64#32) (wsOld.drop 16) ⋆ R)))) := by
    have h1 := Std.ExtHashMap.sep_comm_l (WordsAt (sp -
      32#32) (stkOld.take 4)) (WordsAt ws (wsOld.take 8))
      (WordsAt (ws + 32#32) ((wsOld.drop 8).take 8) ⋆ (WordsAt (ws + 64#32) (wsOld.drop 16) ⋆ R))
    have h2 := Std.ExtHashMap.sep_comm_l (WordsAt sp16 stkHi0) (WordsAt ws (wsOld.take 8))
      (WordsAt (sp - 32#32) (stkOld.take 4) ⋆ (WordsAt (ws + 32#32) ((wsOld.drop 8).take 8) ⋆
        (WordsAt (ws + 64#32) (wsOld.drop 16) ⋆ R)))
    have h3 := Std.ExtHashMap.sep_comm_l (WordsAt sp16 stkHi0) (WordsAt (sp -
      32#32) (stkOld.take 4))
      (WordsAt (ws + 32#32) ((wsOld.drop 8).take 8) ⋆ (WordsAt (ws + 64#32) (wsOld.drop 16) ⋆ R))
    rw [h1, h2, h3] at hmem2
    exact hmem2
  refine eventually_verifyStep_join (copy_w_spec (n := 8) (retPc :=
    0x6bc) (by decide) (by simp [hwsLen]) hsLen
    (by decide) (by decide) hwsAl hsAl (by omega) hsFit hnpS_ws hFroWs0
    (by vreg_norm) (by vreg_norm; exact ha0) (by vreg_norm; exact ha1)
    (by vreg_norm; exact bv32_pos8) hmemU0 hF2.2 hF2.1 fun d1 hlp1 hmem3 hFro3 => ?_)
  have hsp_d1 : d1.regs.get .x2 = sp16 := by rw [hlp1.1]; vreg_norm; exact hsp1
  have hstkHas1 : MemHasWords d1.dmem sp16 stkHi0 := by
    have h1 := Std.ExtHashMap.sep_comm_l (WordsAt (sp -
      32#32) (stkOld.take 4)) (WordsAt sp16 stkHi0)
      (WordsAt (ws + 32#32) ((wsOld.drop 8).take 8) ⋆ (WordsAt (ws + 64#32) (wsOld.drop 16) ⋆ R))
    have h2 := Std.ExtHashMap.sep_comm_l (WordsAt ws sWs) (WordsAt sp16 stkHi0)
      (WordsAt (sp - 32#32) (stkOld.take 4) ⋆ (WordsAt (ws + 32#32) ((wsOld.drop 8).take 8) ⋆
        (WordsAt (ws + 64#32) (wsOld.drop 16) ⋆ R)))
    rw [h1, h2] at hmem3
    exact memHasWords_of_sep hmem3 (by rw [hstkHi0L]; decide)
  have h32eq : (32 : Int64).toBitVec.setWidth 32 = 32#32 := by decide
  have h64eq : (64 : Int64).toBitVec.setWidth 32 = 64#32 := by decide
  refine verifyStep_lw (pc := 0x6bc) (sz := 2) (rd := .x10) (rs1 := .x2) (off := 4) (v := ws)
    (by decide)
    (by rw [hsp_d1, bv32_pos4]
        have h := memHasWords_idx hstkHas1 (by rw [hstkHi0L]; decide) (i := 1) (by omega)
        simpa [stkHi0, hstkLen] using h)
    (by rw [hsp_d1, bv32_pos4]; exact aligned_base_idx (k := 1) hsp16Al (by omega)) ?_
  refine verifyStep_alu (pc := 0x6be) (sz := 4) (op :=
    .ADDI .x10 .x10 (.int64 32)) (by decide) rfl ?_
  refine verifyStep_la (pc := 0x6c2) (rd := .x11) (addr := 0x0c44#32) (hi := 0) (lo := 1410)
    (by decide) (by decide) (by decide) (by decide) ?_
  refine verifyStep_alu (pc := 0x6ca) (sz := 2) (op := .ADDI .x12 .x0 (.int64 8)) (by decide) rfl ?_
  refine verifyStep_jal (pc := 0x6cc) (sz := 2) (tgt := 0x504) (rd := .x1) (off := -456)
    (by decide) (by decide) (by decide) (by decide) ?_
  have hws32Nat : (ws + 32#32).toNat = ws.toNat + 32 := by
    simp only [BitVec.toNat_add, show (32#32 : BitVec 32).toNat = 32 by decide]; omega
  have hws64Nat : (ws + 64#32).toNat = ws.toNat + 64 := by
    simp only [BitVec.toNat_add, show (64#32 : BitVec 32).toNat = 64 by decide]; omega
  have hmemV0 : d1.dmem =⋆ WordsAt (ws + 32#32) ((wsOld.drop 8).take 8) ⋆
      (WordsAt ws sWs ⋆ (WordsAt (sp - 32#32) (stkOld.take 4) ⋆
        (WordsAt sp16 stkHi0 ⋆ (WordsAt (ws + 64#32) (wsOld.drop 16) ⋆ R)))) := by
    have h1 := Std.ExtHashMap.sep_comm_l (WordsAt sp16 stkHi0) (WordsAt (ws +
      32#32) ((wsOld.drop 8).take 8))
      (WordsAt (ws + 64#32) (wsOld.drop 16) ⋆ R)
    have h2 := Std.ExtHashMap.sep_comm_l (WordsAt (sp - 32#32) (stkOld.take 4))
      (WordsAt (ws + 32#32) ((wsOld.drop 8).take 8))
      (WordsAt sp16 stkHi0 ⋆ (WordsAt (ws + 64#32) (wsOld.drop 16) ⋆ R))
    have h3 := Std.ExtHashMap.sep_comm_l (WordsAt ws sWs) (WordsAt (ws +
      32#32) ((wsOld.drop 8).take 8))
      (WordsAt (sp - 32#32) (stkOld.take 4) ⋆ (WordsAt sp16 stkHi0 ⋆ (WordsAt (ws +
        64#32) (wsOld.drop 16) ⋆ R)))
    rw [h1, h2, h3] at hmem3
    exact hmem3
  have hNP_N : NonPartialOverlap (ws + 32#32) 0x0c44#32 8 :=
    Or.inr (Or.inr (by rw [show (0x0c44#32 : BitVec 32).toNat = 0xc44 by decide]; omega))
  refine eventually_verifyStep_join (copy_w_spec (n := 8) (retPc := 0x6ce) (srcWs := constNWords)
    (by decide) (by simp [hwsLen]) (by decide)
    (by decide) (by decide) (by omega) (by decide) (by omega) (by decide) hNP_N hFroWs1
    (by vreg_norm) (by vreg_norm; rw [h32eq]) (by vreg_norm) (by vreg_norm; exact bv32_pos8)
    hmemV0 (hasVerifyRodata_constN hFro3.2) hFro3 fun d2 hlp2 hmem4 hFro4 => ?_)
  have hsp_d2 : d2.regs.get .x2 = sp16 := by rw [hlp2.1]; vreg_norm; exact hsp_d1
  have hstkHas2 : MemHasWords d2.dmem sp16 stkHi0 := by
    have h1 := Std.ExtHashMap.sep_comm_l (WordsAt (sp -
      32#32) (stkOld.take 4)) (WordsAt sp16 stkHi0)
      (WordsAt (ws + 64#32) (wsOld.drop 16) ⋆ R)
    have h2 := Std.ExtHashMap.sep_comm_l (WordsAt ws sWs) (WordsAt sp16 stkHi0)
      (WordsAt (sp - 32#32) (stkOld.take 4) ⋆ (WordsAt (ws + 64#32) (wsOld.drop 16) ⋆ R))
    have h3 := Std.ExtHashMap.sep_comm_l (WordsAt (ws + 32#32) constNWords) (WordsAt sp16 stkHi0)
      (WordsAt ws sWs ⋆ (WordsAt (sp - 32#32) (stkOld.take 4) ⋆ (WordsAt (ws +
        64#32) (wsOld.drop 16) ⋆ R)))
    rw [h1, h2, h3] at hmem4
    exact memHasWords_of_sep hmem4 (by rw [hstkHi0L]; decide)
  refine verifyStep_lw (pc := 0x6ce) (sz := 2) (rd := .x10) (rs1 := .x2) (off := 4) (v := ws)
    (by decide)
    (by rw [hsp_d2, bv32_pos4]
        have h := memHasWords_idx hstkHas2 (by rw [hstkHi0L]; decide) (i := 1) (by omega)
        simpa [stkHi0, hstkLen] using h)
    (by rw [hsp_d2, bv32_pos4]; exact aligned_base_idx (k := 1) hsp16Al (by omega)) ?_
  refine verifyStep_aluRun (pc := 0x6d0) (n := 2) (pcEnd := 0x6d6)
    (ops := [(0x6d0, .ADDI .x10 .x10 (.int64 64)), (0x6d4, .ADDI .x11 .x0 (.int64 16))])
    (by decide) ?_
  refine verifyStep_jal (pc := 0x6d6) (sz := 2) (tgt := 0x512) (rd := .x1) (off := -452)
    (by decide) (by decide) (by decide) (by decide) ?_
  have hmemX0 : d2.dmem =⋆ WordsAt (ws + 64#32) (wsOld.drop 16) ⋆
      (WordsAt (sp - 32#32) (stkOld.take 4) ⋆ (WordsAt sp16 stkHi0 ⋆
        (WordsAt ws sWs ⋆ (WordsAt (ws + 32#32) constNWords ⋆ R)))) := by
    have h1 := Std.ExtHashMap.sep_comm_l (WordsAt sp16 stkHi0) (WordsAt (ws +
      64#32) (wsOld.drop 16)) R
    have h2 := Std.ExtHashMap.sep_comm_l (WordsAt (sp - 32#32) (stkOld.take 4))
      (WordsAt (ws + 64#32) (wsOld.drop 16)) (WordsAt sp16 stkHi0 ⋆ R)
    have h3 := Std.ExtHashMap.sep_comm_l (WordsAt ws sWs) (WordsAt (ws + 64#32) (wsOld.drop 16))
      (WordsAt (sp - 32#32) (stkOld.take 4) ⋆ (WordsAt sp16 stkHi0 ⋆ R))
    have h4 := Std.ExtHashMap.sep_comm_l (WordsAt (ws + 32#32) constNWords)
      (WordsAt (ws + 64#32) (wsOld.drop 16))
      (WordsAt ws sWs ⋆ (WordsAt (sp - 32#32) (stkOld.take 4) ⋆ (WordsAt sp16 stkHi0 ⋆ R)))
    have h5 := Std.ExtHashMap.sep_comm_l (WordsAt ws sWs) (WordsAt (sp - 32#32) (stkOld.take 4))
      (WordsAt sp16 stkHi0 ⋆ R)
    have h6 := Std.ExtHashMap.sep_comm_l (WordsAt ws sWs) (WordsAt sp16 stkHi0) R
    have h7 := Std.ExtHashMap.sep_comm_l (WordsAt (ws + 32#32) constNWords)
      (WordsAt (sp - 32#32) (stkOld.take 4)) (WordsAt sp16 stkHi0 ⋆ (WordsAt ws sWs ⋆ R))
    have h8 := Std.ExtHashMap.sep_comm_l (WordsAt (ws + 32#32) constNWords) (WordsAt sp16 stkHi0)
      (WordsAt ws sWs ⋆ R)
    have h9 := Std.ExtHashMap.sep_comm_l (WordsAt (ws + 32#32) constNWords) (WordsAt ws sWs) R
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9] at hmem4
    exact hmem4
  refine eventually_verifyStep_join (zero_w_spec (n := 16) (retPc :=
    0x6d8) (by decide) (by simp [hwsLen])
    (by decide) (by decide) (by omega) (by omega) hFroWs23 (by vreg_norm)
    (by vreg_norm; rw [h64eq]) (by vreg_norm; decide) hmemX0 hFro4 fun d3 hlp3 hmem5 hFro5 => ?_)
  have hsp_d3 : d3.regs.get .x2 = sp16 := by rw [hlp3.1]; vreg_norm; exact hsp_d2
  have hstkHas3 : MemHasWords d3.dmem sp16 stkHi0 := by
    have h1 := Std.ExtHashMap.sep_comm_l (WordsAt (sp -
      32#32) (stkOld.take 4)) (WordsAt sp16 stkHi0)
      (WordsAt ws sWs ⋆ (WordsAt (ws + 32#32) constNWords ⋆ R))
    have h2 := Std.ExtHashMap.sep_comm_l (WordsAt (ws + 64#32) (List.replicate 16 0#32))
      (WordsAt sp16 stkHi0)
      (WordsAt (sp - 32#32) (stkOld.take 4) ⋆ (WordsAt ws sWs ⋆ (WordsAt (ws + 32#32) constNWords ⋆
        R)))
    rw [h1, h2] at hmem5
    exact memHasWords_of_sep hmem5 (by rw [hstkHi0L]; decide)
  have hrep16 : List.replicate 16 (0#32 : BitVec 32) =
      List.replicate 8 0#32 ++ List.replicate 8 0#32 := rfl
  have hmem5Sp : d3.dmem =⋆ WordsAt (ws + 64#32) (List.replicate 8 0#32) ⋆
      (WordsAt (ws + 96#32) (List.replicate 8 0#32) ⋆
        (WordsAt (sp - 32#32) (stkOld.take 4) ⋆ (WordsAt sp16 stkHi0 ⋆
          (WordsAt ws sWs ⋆ (WordsAt (ws + 32#32) constNWords ⋆ R))))) := by
    have h := WordsAt_append (ws + 64#32) (List.replicate 8 (0#32 : BitVec 32))
      (List.replicate 8 0#32) (by decide)
    rw [← hrep16, List.length_replicate, BitVec.add_assoc,
      show (64#32 : BitVec 32) + BitVec.ofNat 32 (4 * 8) = 96#32 by decide] at h
    rw [h, Std.ExtHashMap.sep_assoc] at hmem5
    exact hmem5
  refine verifyStep_lw (pc := 0x6d8) (sz := 2) (rd := .x10) (rs1 := .x2) (off := 4) (v := ws)
    (by decide)
    (by rw [hsp_d3, bv32_pos4]
        have h := memHasWords_idx hstkHas3 (by rw [hstkHi0L]; decide) (i := 1) (by omega)
        simpa [stkHi0, hstkLen] using h)
    (by rw [hsp_d3, bv32_pos4]; exact aligned_base_idx (k := 1) hsp16Al (by omega)) ?_
  refine verifyStep_alu (pc := 0x6da) (sz := 2) (op := .ADDI .x13 .x0 (.int64 1)) (by decide) rfl ?_
  refine verifyStep_sw_wordsAt (pc := 0x6dc) (sz := 2) (rs2 := .x13) (rs1 := .x10) (off := 64)
    (base := ws + 64#32) (ws := List.replicate 8 0#32) (i := 0) (by decide) hmem5Sp
    (by decide) (by decide) (by vreg_norm; rw [h64eq]; simp)
    (aligned_base_idx (by omega) (by omega)) ?_
  intro dm4 hdm4 hmem6
  have hx13_1 : (execAluOp 0x6da (d3.regs.set .x10 ws) (.ADDI .x13 .x0 (.int64 1))).get .x13 =
    1#32 := by
    vreg_norm; exact bv32_pos1
  rw [hx13_1] at hdm4 hmem6
  have hFro6 : Fro dm4 := hdm4 ▸ framePreserved_idx' hFroWs23 (by omega) (k := 0) (by decide) hFro5
  let x1Init := (List.replicate 8 (0#32 : BitVec 32)).set 0 1#32
  have hx1InitEval : evalWords32 x1Init = 1 := by decide
  have hmemLoop : dm4 =⋆ WordsAt (sp16 - 16#32) (stkOld.take 4) ⋆ (WordsAt sp16 stkHi0 ⋆
      (WordsAt ws sWs ⋆ (WordsAt (ws + 32#32) constNWords ⋆
        (WordsAt (ws + 64#32) x1Init ⋆ (WordsAt (ws + 96#32) (List.replicate 8 0#32) ⋆ R))))) := by
    rw [hsp32Eq]
    have h1 := Std.ExtHashMap.sep_comm_l (WordsAt (ws + 96#32) (List.replicate 8 0#32))
      (WordsAt (sp - 32#32) (stkOld.take 4))
      (WordsAt sp16 stkHi0 ⋆ (WordsAt ws sWs ⋆ (WordsAt (ws + 32#32) constNWords ⋆ R)))
    have h2 := Std.ExtHashMap.sep_comm_l (WordsAt (ws + 64#32) x1Init)
      (WordsAt (sp - 32#32) (stkOld.take 4))
      (WordsAt (ws + 96#32) (List.replicate 8 0#32) ⋆ (WordsAt sp16 stkHi0 ⋆
        (WordsAt ws sWs ⋆ (WordsAt (ws + 32#32) constNWords ⋆ R))))
    have h3 := Std.ExtHashMap.sep_comm_l (WordsAt (ws + 96#32) (List.replicate 8 0#32))
      (WordsAt sp16 stkHi0) (WordsAt ws sWs ⋆ (WordsAt (ws + 32#32) constNWords ⋆ R))
    have h4 := Std.ExtHashMap.sep_comm_l (WordsAt (ws + 64#32) x1Init) (WordsAt sp16 stkHi0)
      (WordsAt (ws + 96#32) (List.replicate 8 0#32) ⋆ (WordsAt ws sWs ⋆ (WordsAt (ws +
        32#32) constNWords ⋆ R)))
    have h5 := Std.ExtHashMap.sep_comm_l (WordsAt (ws + 96#32) (List.replicate 8 0#32))
      (WordsAt ws sWs) (WordsAt (ws + 32#32) constNWords ⋆ R)
    have h6 := Std.ExtHashMap.sep_comm_l (WordsAt (ws + 64#32) x1Init) (WordsAt ws sWs)
      (WordsAt (ws + 96#32) (List.replicate 8 0#32) ⋆ (WordsAt (ws + 32#32) constNWords ⋆ R))
    have h7 := Std.ExtHashMap.sep_comm_l (WordsAt (ws + 96#32) (List.replicate 8 0#32))
      (WordsAt (ws + 32#32) constNWords) R
    have h8 := Std.ExtHashMap.sep_comm_l (WordsAt (ws + 64#32) x1Init)
      (WordsAt (ws + 32#32) constNWords) (WordsAt (ws + 96#32) (List.replicate 8 0#32) ⋆ R)
    rw [h1, h2, h3, h4, h5, h6, h7, h8] at hmem6
    exact hmem6
  refine beeu_inv_n_loop (sp16 := sp16) (ws := ws) (s := evalWords32 sWs) (retPc := retPc)
    hretEven hretLt hs1 hsn hsp16Al (by omega) hwsAl (by rw [hsp32Eq]; exact hspRo) hwsRo
    (by rw [hsp32Eq]; exact hFsp) hFws (evalWords32 sWs + evalWords32 constNWords) _
    (stkOld.take 4) stkHi0 sWs constNWords x1Init (List.replicate 8 0#32)
    rfl (by simp [hstkLen]) hstkHi0L hsLen (by decide) (by decide) (by decide)
    (by simp [stkHi0]) (by simp [stkHi0]) (by omega)
    (by rw [evalWords32_constN]; exact n256_pos)
    (by rw [evalWords32_constN]; exact gcd_s_n256 hs1 hsn)
    (by rw [hx1InitEval]; exact n256_gt_one) (by rw [evalWords32_replicate_zero]; exact n256_pos)
    (by rw [hx1InitEval, Nat.one_mul])
    (by rw [evalWords32_replicate_zero, Nat.zero_mul, evalWords32_constN, Nat.mod_self]; rfl)
    (by vreg_norm; exact hsp_d3) hmemLoop hFro6.2 hFro6.1 ?_
  intro d' stkLo' stkHi' u' v' res x2' hlo'L hhi'L hu'L hv'L hresL hx2'L hresEq hsp' hmem' hro' hF'
  have hspBack : sp16 + 16#32 = sp := by
    have := bv32_sub16_add16 sp
    rwa [show (16 : Int64).toBitVec.setWidth 32 = 16#32 by decide] at this
  have hstkRe : WordsAt (sp - 32#32) stkLo' ⋆ WordsAt sp16 stkHi' =
      WordsAt (sp - 32#32) (stkLo' ++ stkHi') := by
    have h := WordsAt_append (sp - 32#32) stkLo' stkHi' (by omega)
    simpa [hlo'L, show BitVec.ofNat 32 (4 * 4) = 16#32 by decide, hspAdd16] using h.symm
  have hwsRe : WordsAt ws u' ⋆ (WordsAt (ws + 32#32) v' ⋆
      (WordsAt (ws + 64#32) res ⋆ WordsAt (ws + 96#32) x2')) =
      WordsAt ws (u' ++ v' ++ res ++ x2') := by
    have h3 := WordsAt_append (ws + 64#32) res x2' (by omega)
    rw [hresL, BitVec.add_assoc, show (64#32 : BitVec 32) + BitVec.ofNat 32 (4 * 8) =
      96#32 by decide] at h3
    have h2 := WordsAt_append (ws + 32#32) v' (res ++ x2') (by simp [hv'L, hresL, hx2'L])
    rw [hv'L, BitVec.add_assoc, show (32#32 : BitVec 32) + BitVec.ofNat 32 (4 * 8) =
      64#32 by decide] at h2
    have h1 := WordsAt_append ws u' (v' ++ (res ++ x2')) (by simp [hu'L, hv'L, hresL, hx2'L])
    rw [hu'L, show BitVec.ofNat 32 (4 * 8) = 32#32 by decide] at h1
    rw [← h3, ← h2, ← h1, List.append_assoc, List.append_assoc]
  rw [hsp32Eq, ← Std.ExtHashMap.sep_assoc, hstkRe] at hmem'
  have hmemFinal : d'.dmem =⋆ WordsAt (sp - 32#32) (stkLo' ++ stkHi') ⋆
      (WordsAt ws (u' ++ v' ++ res ++ x2') ⋆ R) := by
    rw [← hwsRe]
    simpa only [Std.ExtHashMap.sep_assoc] using hmem'
  have hdrop : ((u' ++ v' ++ res ++ x2').drop 16).take 8 = res := by
    have hlen16 : (u' ++ v').length = 16 := by simp [hu'L, hv'L]
    rw [List.append_assoc (u' ++ v'), List.drop_append_of_le_length (by omega),
      List.drop_of_length_le (by omega), List.nil_append, List.take_append_of_le_length (by omega),
      List.take_of_length_le (by omega)]
  exact hpost d' (stkLo' ++ stkHi') (u' ++ v' ++ res ++ x2') (by simp [hlo'L, hhi'L])
    (by simp [hu'L, hv'L, hresL, hx2'L]) (by rw [hdrop]; exact hresEq) (hsp'.trans hspBack)
    hmemFinal hro' hF'

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio
