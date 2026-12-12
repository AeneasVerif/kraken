/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CC.Proofs1
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude

/-!
# `GrindCheckers.CC.Proofs2`: WP Proofs for Congruence Propagation

Verifies (`<= std3`) `cc_sig_probe` and `cc_drain_wl`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.CC

open LeanQbe.T LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.GrindCheckers

/-! ## 1. Pure Helpers for `CcEq`, `CongrRel`, `SoundUFRel`, & Bitwise Mask -/

public theorem ccEq_equiv (ps : List (BitVec 32)) (n nEqs eqsOff : Nat) :
    EquivRel (CcEq ps n nEqs eqsOff) :=
  ⟨CcEq.refl, fun _ _ => CcEq.symm, fun _ _ _ => CcEq.trans⟩

public theorem ccEq_congr (ps : List (BitVec 32)) (n nEqs eqsOff : Nat) :
    CongrRel ps n (CcEq ps n nEqs eqsOff) :=
  ⟨fun _ hu _ hv htU htV hs h0 => CcEq.congr1 hu hv htU htV hs h0,
   fun _ hu _ hv htU htV hs h0 h1 => CcEq.congr2 hu hv htU htV hs h0 h1⟩

public theorem soundUF_init {R : Nat → Nat → Prop} (hR : EquivRel R) (n : Nat) (hn32 : n < 2 ^ 32)
    (ws : List (BitVec 32)) (hw : n ≤ ws.length)
    (hinit : ∀ i < n, ws.getD i 0#32 = BitVec.ofNat 32 i) : SoundUFRel R n ws := by
  refine ⟨hw, fun i hi => ?_⟩
  rw [hinit i hi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hi hn32)]
  exact ⟨hi, hR.1 i⟩

public theorem soundUF_of_eq_lt {R : Nat → Nat → Prop} {n : Nat} {ws ws' : List (BitVec 32)}
    (huf : SoundUFRel R n ws) (hlen : ws'.length = ws.length)
    (heq : ∀ i < n, ws'.getD i 0#32 = ws.getD i 0#32) : SoundUFRel R n ws' := by
  refine ⟨hlen ▸ huf.1, fun i hi => ?_⟩
  rw [heq i hi]
  exact huf.2 i hi

public theorem toNat_shr2 (x : BitVec 64) : (x >>> 2#64).toNat = x.toNat / 4 := by
  change (x >>> (2 : Nat)).toNat = x.toNat / 4
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

public theorem length_bytesOf32 (l : List (BitVec 32)) :
    (bytesOf (t := i32) l).length = 4 * l.length := by
  simpa [Ty.bytes, Ty.size, i32, Nat.mul_comm] using bytesOf_length (t := i32) l

private theorem idx_bucket_lt (n mask x : BitVec 64) (len : Nat)
    (hfit : 10 * n.toNat + mask.toNat + 1 ≤ len) :
    10 * n.toNat + (x &&& mask).toNat < len :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_succ_of_le (Common.bv64_and_le x mask)) _) hfit

private theorem addr_bucket_eq (work n mask x : BitVec 64) :
    work + (10 * n + (x &&& mask)) * 4 =
      work + BitVec.ofNat 64 (4 * (10 * n.toNat + (x &&& mask).toNat)) := by
  rw [addr_mul4_eq]
  congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_mul,
    show (10 : BitVec 64).toNat = 10 from rfl, Nat.mul_mod_mod, Nat.mod_add_mod]

private theorem mul_add_lt_10n {c n x len : Nat} (hc : c ≤ 9) (hx : x < n) (hlen : 10 * n ≤ len) :
    c * n + x < len :=
  Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hx (c * n))
    (by rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right n (Nat.lt_of_le_of_lt hc (by decide : 9 < 10)))) hlen

public theorem addr_6_4_mul4 (base k : BitVec 64) (hk : k.toNat < 2 ^ 32) (j : Nat)
    (hj : j ≤ 3) :
    base + (6 + 4 * k + BitVec.ofNat 64 j) * 4 =
      base + BitVec.ofNat 64 (4 * (6 + 4 * k.toNat + j)) := by
  rw [addr_mul4_eq]
  congr 1; refine congrArg (fun x => BitVec.ofNat 64 (4 * x)) ?_
  have hk64 : 4 * k.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hk (by decide : 0 < 4)) (by decide)
  have h4k : (4 * k : BitVec 64).toNat = 4 * k.toNat := by
    rw [BitVec.toNat_mul, show (4 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt hk64]
  have h64k_lt : 6 + 4 * k.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hk (by decide : 0 < 4)) 6)
      (by decide)
  have h64k : (6 + 4 * k : BitVec 64).toNat = 6 + 4 * k.toNat := by
    rw [BitVec.toNat_add, h4k, show (6 : BitVec 64).toNat = 6 from rfl, Nat.mod_eq_of_lt h64k_lt]
  have hj64 : (BitVec.ofNat 64 j).toNat = j :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hj (by decide : 3 < 2 ^ 64))
  have hsum_lt : 6 + 4 * k.toNat + j < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hj _)
      (Nat.lt_trans (Nat.add_lt_add_right (Nat.lt_trans
        (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hk (by decide : 0 < 4)) 6)
        (by decide : 6 + 4 * 2 ^ 32 < 2 ^ 64 - 4)) 3)
        (by decide : (2 ^ 64 - 4) + 3 < 2 ^ 64))
  rw [BitVec.toNat_add, h64k, hj64, Nat.mod_eq_of_lt hsum_lt]

public theorem addr_6_4_mul4_0 (base k : BitVec 64) (hk : k.toNat < 2 ^ 32) :
    base + (6 + 4 * k) * 4 = base + BitVec.ofNat 64 (4 * (6 + 4 * k.toNat)) := by
  simpa using addr_6_4_mul4 base k hk 0 (Nat.zero_le 3)

private theorem lt_6_4_add_of_le {n k : Nat} {ps : List (BitVec 32)}
    (hk : k < n) (h4n : 6 + 4 * n ≤ ps.length) (j : Nat) (hj : j ≤ 3) :
    6 + 4 * k + j < ps.length := by
  have h1 : 4 * k + 4 ≤ 4 * n := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 4 hk
  have h2 : 6 + 4 * k + j < 6 + 4 * n :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hj _)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 3 < 4) _)
        (Nat.add_le_add_left (by simpa only [Nat.add_assoc] using h1) 6))
  exact Nat.lt_of_lt_of_le h2 h4n

private theorem soundUF_set_ge_and {R : Nat → Nat → Prop} {n mask h : BitVec 64}
    {ws : List (BitVec 32)} {v : BitVec 32} (huf : SoundUFRel R n.toNat ws) :
    SoundUFRel R n.toNat (ws.set (10 * n.toNat + (h &&& mask).toNat) v) :=
  soundUF_set_ge huf (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 10))
    (Nat.le_add_right _ _))

private theorem lt_of_ult32_true {a b : BitVec 32} (h : a.ult b = true) : a.toNat < b.toNat :=
  decide_eq_true_eq.mp h

private theorem le_of_ult32_false {a b : BitVec 32} (h : a.ult b = false) : b.toNat ≤ a.toNat :=
  Nat.not_lt.mp (decide_eq_false_iff_not.mp h)

private theorem sigProbe_congr1 {ps : List (BitVec 32)} {n : Nat} {R : Nat → Nat → Prop}
    (hR : EquivRel R) (hCg : CongrRel ps n R) {u cur : BitVec 64} {r0 fca0 : BitVec 64}
    (hu : u.toNat < n) (hcur : cur.toNat < n)
    (hTag : ps.getD (6 + 4 * u.toNat) 0#32 = 1#32)
    (hCtag : ps.getD (6 + 4 * cur.toNat) 0#32 = ps.getD (6 + 4 * u.toNat) 0#32)
    (hCsym : ps.getD (6 + 4 * cur.toNat + 1) 0#32 = ps.getD (6 + 4 * u.toNat + 1) 0#32)
    (hRa0 : R (ps.getD (6 + 4 * u.toNat + 2) 0#32).toNat r0.toNat)
    (hRca0 : R (ps.getD (6 + 4 * cur.toNat + 2) 0#32).toNat fca0.toNat)
    (heq : fca0 = r0) : R u.toNat cur.toNat :=
  hCg.1 u.toNat hu cur.toNat hcur hTag (hCtag.trans hTag) hCsym.symm
    (hR.2.2 _ _ _ hRa0 (hR.2.1 _ _ (heq ▸ hRca0)))

private theorem sigProbe_congr2 {ps : List (BitVec 32)} {n : Nat} {R : Nat → Nat → Prop}
    (hR : EquivRel R) (hCg : CongrRel ps n R) {u cur : BitVec 64} {r0 fca0 r1 fca1 : BitVec 64}
    (hu : u.toNat < n) (hcur : cur.toNat < n)
    (huTag0 : ps.getD (6 + 4 * u.toNat) 0#32 ≠ 0#32)
    (huTagNe1 : ps.getD (6 + 4 * u.toNat) 0#32 ≠ 1#32)
    (huTagLe2 : (ps.getD (6 + 4 * u.toNat) 0#32).toNat ≤ 2)
    (hCtag : ps.getD (6 + 4 * cur.toNat) 0#32 = ps.getD (6 + 4 * u.toNat) 0#32)
    (hCsym : ps.getD (6 + 4 * cur.toNat + 1) 0#32 = ps.getD (6 + 4 * u.toNat + 1) 0#32)
    (hRa0 : R (ps.getD (6 + 4 * u.toNat + 2) 0#32).toNat r0.toNat)
    (hRca0 : R (ps.getD (6 + 4 * cur.toNat + 2) 0#32).toNat fca0.toNat)
    (heq0 : fca0 = r0)
    (hR1 : ps.getD (6 + 4 * u.toNat) 0#32 = 2#32 →
      (ps.getD (6 + 4 * u.toNat + 3) 0#32).toNat < n ∧
      R (ps.getD (6 + 4 * u.toNat + 3) 0#32).toNat r1.toNat)
    (hRca1 : R (ps.getD (6 + 4 * cur.toNat + 3) 0#32).toNat fca1.toNat)
    (heq1 : fca1 = r1) : R u.toNat cur.toNat := by
  have hne0 : (ps.getD (6 + 4 * u.toNat) 0#32).toNat ≠ 0 :=
    fun h0 => huTag0 (BitVec.eq_of_toNat_eq h0)
  have hne1 : (ps.getD (6 + 4 * u.toNat) 0#32).toNat ≠ 1 :=
    fun h1 => huTagNe1 (BitVec.eq_of_toNat_eq h1)
  have hTag2 : ps.getD (6 + 4 * u.toNat) 0#32 = 2#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    rcases Nat.lt_or_eq_of_le huTagLe2 with hlt2 | heq2
    · exfalso; rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt2) with hlt1 | heq1
      · exact hne0 (Nat.lt_one_iff.mp hlt1)
      · exact hne1 heq1
    · exact heq2
  exact hCg.2 u.toNat hu cur.toNat hcur hTag2 (hCtag.trans hTag2) hCsym.symm
    (hR.2.2 _ _ _ hRa0 (hR.2.1 _ _ (heq0 ▸ hRca0)))
    (hR.2.2 _ _ _ (hR1 hTag2).2 (hR.2.1 _ _ (heq1 ▸ hRca1)))

private theorem mul_add_ge_n {c n x : Nat} (hc : 1 ≤ c) : n ≤ c * n + x :=
  Nat.le_trans (Nat.le_mul_of_pos_left n hc) (Nat.le_add_right _ x)

private theorem store32_last {m : Mem 64} {p a : BitVec 64} {i : Nat}
    {xs : List (BitVec 32)} {R : Mem 64 → Prop} {Q : Mem 64 → Prop} {v : BitVec 32}
    (hi : i < xs.length) (hm : (array (t := i32) a xs ⋆ R) m)
    (heq : p = a + BitVec.ofNat 64 (4 * i))
    (hk : ∀ m', (array (t := i32) a (xs.set i v) ⋆ R) m' → Q m') :
    storeOk m i32 p ∧ Q (storeMem m i32 p v) := by
  obtain ⟨h1, h2⟩ := store_array v (t := i32) (by decide) hi hm
  change storeOk m i32 (a + BitVec.ofNat 64 (4 * i)) at h1
  change (array (t := i32) a (xs.set i v) ⋆ R)
    (storeMem m i32 (a + BitVec.ofNat 64 (4 * i)) v) at h2
  rw [← heq] at h1 h2
  exact ⟨h1, hk _ h2⟩

/-! ## 2. WP Proofs (`cc_sig_probe`, `cc_drain_wl`) -/

/-- `cc_sig_probe` satisfies `sigProbeSpec`. -/
public theorem cc_sig_probe_wp (Γ : Env)
    (hFind : ∀ args m Q X, findSpec args m Q X → Γ "cc_find" [i64, i64, i64] [i64] args m Q X)
    (hMerge : ∀ args m Q X,
      mergeSpec args m Q X → Γ "cc_merge" [i64, i64, i64, i64, i64] [i64] args m Q X)
    (hUnlink : ∀ args m Q X,
      sigUnlinkSpec args m Q X → Γ "cc_sig_unlink" [i64, i64, i64, i64] [] args m Q X) :
    ∀ xs m Q X, sigProbeSpec xs m Q X → Func.wp Γ cc_sig_probe_body xs m Q X := by
  rintro ⟨prob, work, n, mask, u, wlTail, ⟨⟩⟩ mem Q X
    ⟨ps, ws, R, F, hm, hR, hCg, hpslen, hpslt, hn1, hn32, hfit, hwslt, hu, hwl, huf, hQ⟩
  have hn60 : n.toNat < 2 ^ 60 := Nat.lt_trans hn32 (by decide)
  have hu32 : u.toNat < 2 ^ 32 := Nat.lt_trans hu hn32
  have hu0_lt : 6 + 4 * u.toNat < ps.length := lt_6_4_add_of_le hu hpslen 0 (by decide)
  have hu1_lt : 6 + 4 * u.toNat + 1 < ps.length := lt_6_4_add_of_le hu hpslen 1 (by decide)
  have hu2_lt : 6 + 4 * u.toNat + 2 < ps.length := lt_6_4_add_of_le hu hpslen 2 (by decide)
  have hu3_lt : 6 + 4 * u.toNat + 3 < ps.length := lt_6_4_add_of_le hu hpslen 3 (by decide)
  have hpu0 : prob + (6 + 4 * u) * 4 = prob + BitVec.ofNat 64 (4 * (6 + 4 * u.toNat)) :=
    addr_6_4_mul4_0 prob u hu32
  have hpu1 : prob + (6 + 4 * u + 1) * 4 =
      prob + BitVec.ofNat 64 (4 * (6 + 4 * u.toNat + 1)) :=
    addr_6_4_mul4 prob u hu32 1 (by decide)
  have hpu2 : prob + (6 + 4 * u + 2) * 4 =
      prob + BitVec.ofNat 64 (4 * (6 + 4 * u.toNat + 2)) :=
    addr_6_4_mul4 prob u hu32 2 (by decide)
  have hpu3 : prob + (6 + 4 * u + 3) * 4 =
      prob + BitVec.ofNat 64 (4 * (6 + 4 * u.toNat + 3)) :=
    addr_6_4_mul4 prob u hu32 3 (by decide)
  have hw_1n : n.toNat ≤ ws.length :=
    Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 10))
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ 1) hfit))
  have hw_4n : 4 * n.toNat ≤ ws.length :=
    Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 4 ≤ 10))
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ 1) hfit))
  have hmask60 : mask.toNat < 2 ^ 60 :=
    Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ 1) hfit))
      hwslt
  have hcap_eq : (mask + 1).toNat = mask.toNat + 1 := by
    rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.succ_lt_succ hmask60)
        (by decide : (2 ^ 60).succ < 2 ^ 64))]
  unfold Func.wp cc_sig_probe_body
  wp_unfold
  refine load32_step hu0_lt (sep_assoc_r hm) hpu0 ?_
  refine ⟨fun hTag0 => hQ wlTail ws mem rfl hwl huf hm, fun hTag0Ne => ?_⟩
  have hTag0 : ps.getD (6 + 4 * u.toNat) 0#32 ≠ 0#32 := by
    rw [getD0_eq_getElem _ _ hu0_lt]; exact hTag0Ne
  refine ⟨fun hTagGt2 => hQ wlTail ws mem rfl hwl huf hm, fun hTagLe2B => ?_⟩
  have huTagLe2 : (ps.getD (6 + 4 * u.toNat) 0#32).toNat ≤ 2 := by
    rw [getD0_eq_getElem _ _ hu0_lt]; exact le_of_ult32_false hTagLe2B
  refine load32_step hu1_lt (sep_assoc_r hm) hpu1 ?_
  refine load32_step hu2_lt (sep_assoc_r hm) hpu2 ?_
  refine ⟨fun ha0GeB => hQ wlTail ws mem rfl hwl huf hm, fun ha0LtB => ?_⟩
  have ha0Lt : (BitVec.setWidth 64 ps[6 + 4 * u.toNat + 2]).toNat < n.toNat :=
    lt_of_ule_false ha0LtB
  refine ⟨fun r0 m1 => ∃ ws1 : List (BitVec 32),
      ws1.length = ws.length ∧ R (ps.getD (6 + 4 * u.toNat + 2) 0#32).toNat r0.1.toNat ∧
      SoundUFRel R n.toNat ws1 ∧ (array (t := i32) prob ps ⋆ array (t := i32) work ws1 ⋆ F) m1,
    X, ?_, ?_, fun _ _ _ _ h => h⟩
  · apply hFind
    refine ⟨ws, R, array (t := i32) prob ps ⋆ F, sep_swap12 hm, hR, hw_1n, hwslt,
      ha0Lt, huf, fun r0 ws1 m1 hwl1 _ _ hRr0 huf1 hm1 => ?_⟩
    have hRa0 : R (ps.getD (6 + 4 * u.toNat + 2) 0#32).toNat r0.toNat := by
      simpa only [cc_arg_val_var, ← getD0_eq_getElem ps (6 + 4 * u.toNat + 2) hu2_lt,
        setWidth64_toNat_32] using hRr0
    exact ⟨ws1, hwl1, hRa0, huf1, sep_unswap12 hm1⟩
  · rintro ⟨r0, ⟨⟩⟩ m1 ⟨ws1, hwl1, hRa0, huf1, hm1⟩
    wp_unfold
    refine wp_join_group (ts := [i64])
      (fun (r1, ()) m2 => ∃ ws2 : List (BitVec 32),
        ws2.length = ws.length ∧ SoundUFRel R n.toNat ws2 ∧
        (array (t := i32) prob ps ⋆ array (t := i32) work ws2 ⋆ F) m2 ∧
        (ps.getD (6 + 4 * u.toNat) 0#32 = 2#32 →
          (ps.getD (6 + 4 * u.toNat + 3) 0#32).toNat < n.toNat ∧
          R (ps.getD (6 + 4 * u.toNat + 3) 0#32).toNat r1.toNat))
      ?_ ?_
    · rintro _ ⟨r1, ⟨⟩⟩ m2 ⟨ws2, hwl2, huf2, hm2, hR1⟩
      dsimp only [Blocks.get_here]
      wp_unfold
      refine ⟨fun _ m3 => ∃ ws3 : List (BitVec 32), ws3.length = ws2.length ∧
          (∀ i < n.toNat, ws3.getD i 0#32 = ws2.getD i 0#32) ∧
          (array (t := i32) prob ps ⋆ array (t := i32) work ws3 ⋆ F) m3,
        X, ?_, ?_, fun _ _ _ _ h => h⟩
      · apply hUnlink
        refine ⟨ws2, array (t := i32) prob ps ⋆ F, sep_swap12 hm2,
          hn1, by simp only [cc_arg_val_var, hcap_eq]; exact Nat.succ_pos _,
          by simp only [cc_arg_val_var, hcap_eq, hwl2]; exact hfit,
          hwl2 ▸ hwslt, hu, fun ws3 m3 hwl3 hpres3 hm3 => ?_⟩
        exact ⟨ws3, hwl3, hpres3, sep_unswap12 hm3⟩
      · rintro _ m3 ⟨ws3, hwl3, hpres3, hm3⟩
        have huf3 : SoundUFRel R n.toNat ws3 := soundUF_of_eq_lt huf2 hwl3 hpres3
        have hwl3' : ws3.length = ws.length := hwl3.trans hwl2
        wp_unfold
        refine load32_step (idx_bucket_lt n mask _ ws3.length (hwl3' ▸ hfit))
          (sep_swap12 hm3) (addr_bucket_eq work n mask _) ?_
        refine wp_loop_inv (ts := [i64, i64])
          (fun (cur, steps, ()) ml => ∃ ws4 : List (BitVec 32),
            ws4.length = ws.length ∧ steps.toNat ≤ n.toNat ∧ SoundUFRel R n.toNat ws4 ∧
            (array (t := i32) prob ps ⋆ array (t := i32) work ws4 ⋆ F) ml)
          (fun (_, steps, ()) _ => n.toNat - steps.toNat)
          (fun J2 hJ2 => ?_) (fun J2 (cur, steps, ()) ml hi2 ih2 => ?_)
        · wp_unfold
          exact hJ2 (_, 0#64, ()) m3 ⟨ws3, hwl3', Nat.zero_le _, huf3, hm3⟩
        · rcases hi2 with ⟨ws4, hwl4, hst4, huf4, hml4⟩
          dsimp only [Blocks.get_here]
          refine wp_join_group (ts := [])
            (fun _ mExit => ∃ wsE : List (BitVec 32),
              wsE.length = ws.length ∧ SoundUFRel R n.toNat wsE ∧
              (array (t := i32) prob ps ⋆ array (t := i32) work wsE ⋆ F) mExit)
            ?_ ?_
          · rintro _ ⟨⟩ mExit ⟨wsE, hwlE, hufE, hmE⟩
            dsimp only [Blocks.get_here]
            wp_unfold
            have h5u_lt : 5 * n.toNat + u.toNat < wsE.length :=
              hwlE.symm ▸ mul_add_lt_10n (by decide) hu
                (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ 1) hfit))
            have h4u_lt : 4 * n.toNat + u.toNat < wsE.length :=
              hwlE.symm ▸ mul_add_lt_10n (by decide) hu
                (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ 1) hfit))
            have h5u : work + (5 * n + u) * 4 =
                work + BitVec.ofNat 64 (4 * (5 * n.toNat + u.toNat)) :=
              addr_mul4_c_add work 5 n u (by decide) (fit_mul_lt_2p60 (hwlE ▸ h5u_lt) hwslt)
            have h4u : work + (4 * n + u) * 4 =
                work + BitVec.ofNat 64 (4 * (4 * n.toNat + u.toNat)) :=
              addr_mul4_c_add work 4 n u (by decide) (fit_mul_lt_2p60 (hwlE ▸ h4u_lt) hwslt)
            refine load32_with (idx_bucket_lt n mask _ wsE.length (hwlE ▸ hfit))
              (sep_swap12 hmE) (addr_bucket_eq work n mask _) fun v _ => ?_
            refine store32_step v h5u_lt
              (sep_swap12 hmE) h5u fun hmE1 => ?_
            refine store32_step (BitVec.setWidth 32 u)
              (by rw [List.length_set]; exact idx_bucket_lt n mask _ wsE.length (hwlE ▸ hfit))
              hmE1 (addr_bucket_eq work n mask _) fun hmE2 => ?_
            refine store32_last (by simp only [List.length_set]; exact h4u_lt) hmE2 h4u
              fun mE3 hmE3 => ?_
            refine hQ wlTail _ mE3 (by simp only [List.length_set]; exact hwlE) hwl ?_
              (sep_unswap12 hmE3)
            exact soundUF_set_ge (soundUF_set_ge_and (soundUF_set_ge hufE (mul_add_ge_n
              (by decide)))) (mul_add_ge_n (by decide))
          · intro Jexit hJexit
            wp_unfold
            refine ⟨fun hcurLtB => ⟨fun hstLtB => ?_,
                fun _ => hJexit () ml ⟨ws4, hwl4, huf4, hml4⟩⟩,
              fun _ => hJexit () ml ⟨ws4, hwl4, huf4, hml4⟩⟩
            have hcurLt : cur.toNat < n.toNat := lt_of_ult_true hcurLtB
            have hstLt : steps.toNat < n.toNat := lt_of_ult_true hstLtB
            have hcur32 : cur.toNat < 2 ^ 32 := Nat.lt_trans hcurLt hn32
            have hc0_lt : 6 + 4 * cur.toNat < ps.length :=
              lt_6_4_add_of_le hcurLt hpslen 0 (by decide)
            have hc1_lt : 6 + 4 * cur.toNat + 1 < ps.length :=
              lt_6_4_add_of_le hcurLt hpslen 1 (by decide)
            have hc2_lt : 6 + 4 * cur.toNat + 2 < ps.length :=
              lt_6_4_add_of_le hcurLt hpslen 2 (by decide)
            have hc3_lt : 6 + 4 * cur.toNat + 3 < ps.length :=
              lt_6_4_add_of_le hcurLt hpslen 3 (by decide)
            have hpc0 : prob + (6 + 4 * cur) * 4 =
                prob + BitVec.ofNat 64 (4 * (6 + 4 * cur.toNat)) :=
              addr_6_4_mul4_0 prob cur hcur32
            have hpc1 : prob + (6 + 4 * cur + 1) * 4 =
                prob + BitVec.ofNat 64 (4 * (6 + 4 * cur.toNat + 1)) :=
              addr_6_4_mul4 prob cur hcur32 1 (by decide)
            have hpc2 : prob + (6 + 4 * cur + 2) * 4 =
                prob + BitVec.ofNat 64 (4 * (6 + 4 * cur.toNat + 2)) :=
              addr_6_4_mul4 prob cur hcur32 2 (by decide)
            have hpc3 : prob + (6 + 4 * cur + 3) * 4 =
                prob + BitVec.ofNat 64 (4 * (6 + 4 * cur.toNat + 3)) :=
              addr_6_4_mul4 prob cur hcur32 3 (by decide)
            have h5c_lt : 5 * n.toNat + cur.toNat < ws4.length :=
              hwl4.symm ▸ mul_add_lt_10n (by decide) hcurLt
                (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ 1) hfit))
            have h5c : work + (5 * n + cur) * 4 =
                work + BitVec.ofNat 64 (4 * (5 * n.toNat + cur.toNat)) :=
              addr_mul4_c_add work 5 n cur (by decide) (fit_mul_lt_2p60 (hwl4 ▸ h5c_lt) hwslt)
            refine wp_join_group (ts := [])
              (fun _ mCont => ∃ wsN : List (BitVec 32),
                wsN.length = ws.length ∧ SoundUFRel R n.toNat wsN ∧
                (array (t := i32) prob ps ⋆ array (t := i32) work wsN ⋆ F) mCont)
              ?_ ?_
            · rintro _ ⟨⟩ mCont ⟨wsN, hwlN, hufN, hmN⟩
              dsimp only [Blocks.get_here]
              wp_unfold
              have h5cN_lt : 5 * n.toNat + cur.toNat < wsN.length := hwlN ▸ hwl4.symm ▸ h5c_lt
              refine load32_step h5cN_lt (sep_swap12 hmN) h5c ?_
              exact ih2 (_, steps + 1, ()) mCont (bv64_step_sub_lt hstLt hn60)
                ⟨wsN, hwlN, bv64_step_le hstLt hn60, hufN, hmN⟩
            · intro Jcont hJcont
              wp_unfold
              refine load32_step hc0_lt (sep_assoc_r hml4) hpc0 ?_
              refine ⟨fun hCtagB => ?_, fun _ => hJcont () ml ⟨ws4, hwl4, huf4, hml4⟩⟩
              refine load32_step hc1_lt (sep_assoc_r hml4) hpc1 ?_
              refine ⟨fun hCsymB => ?_, fun _ => hJcont () ml ⟨ws4, hwl4, huf4, hml4⟩⟩
              have hCtagEq : ps.getD (6 + 4 * cur.toNat) 0#32 =
                  ps.getD (6 + 4 * u.toNat) 0#32 := by
                rw [getD0_eq_getElem _ _ hc0_lt, getD0_eq_getElem _ _ hu0_lt]
                exact hCtagB
              have hCsymEq : ps.getD (6 + 4 * cur.toNat + 1) 0#32 =
                  ps.getD (6 + 4 * u.toNat + 1) 0#32 := by
                rw [getD0_eq_getElem _ _ hc1_lt, getD0_eq_getElem _ _ hu1_lt]
                exact hCsymB
              refine load32_step hc2_lt (sep_assoc_r hml4) hpc2 ?_
              refine wp_join_group (ts := [])
                (fun _ mJ => ∃ wsN : List (BitVec 32),
                  wsN.length = ws.length ∧ SoundUFRel R n.toNat wsN ∧
                  (array (t := i32) prob ps ⋆ array (t := i32) work wsN ⋆ F) mJ)
                (fun _ ⟨⟩ mJ hmJ => by wp_unfold; exact hJcont () mJ hmJ) ?_
              intro J3 hJ3
              wp_unfold
              refine ⟨fun hca0LtB => ?_, fun _ => hJ3 () ml ⟨ws4, hwl4, huf4, hml4⟩⟩
              have hca0lt : (BitVec.setWidth 64 ps[6 + 4 * cur.toNat + 2]).toNat < n.toNat :=
                lt_of_ult_true hca0LtB
              refine ⟨fun fca0 m5 => ∃ ws5 : List (BitVec 32),
                  ws5.length = ws.length ∧
                  R (ps.getD (6 + 4 * cur.toNat + 2) 0#32).toNat fca0.1.toNat ∧
                  SoundUFRel R n.toNat ws5 ∧
                  (array (t := i32) prob ps ⋆ array (t := i32) work ws5 ⋆ F) m5,
                X, ?_, ?_, fun _ _ _ _ h => h⟩
              · apply hFind
                refine ⟨ws4, R, array (t := i32) prob ps ⋆ F, sep_swap12 hml4,
                  hR, hwl4 ▸ hw_1n, hwl4 ▸ hwslt, hca0lt, huf4,
                  fun fca0 ws5 m5 hwl5 _ _ hRfca0 huf5 hm5 => ?_⟩
                have hRca0 : R (ps.getD (6 + 4 * cur.toNat + 2) 0#32).toNat fca0.toNat := by
                  simpa only [cc_arg_val_var, ← getD0_eq_getElem ps (6 + 4 * cur.toNat + 2) hc2_lt,
                    setWidth64_toNat_32] using hRfca0
                exact ⟨ws5, hwl5.trans hwl4, hRca0, huf5, sep_unswap12 hm5⟩
              · rintro ⟨fca0, ⟨⟩⟩ m5 ⟨ws5, hwl5, hRca0, huf5, hm5⟩
                wp_unfold
                refine ⟨fun hfca0B => ?_, fun _ => hJ3 () m5 ⟨ws5, hwl5, huf5, hm5⟩⟩
                have hfca0Eq : fca0 = r0 := hfca0B
                refine ⟨fun hTag1B => ?_, fun hTag1NeB => ?_⟩
                · have hTag1 : ps.getD (6 + 4 * u.toNat) 0#32 = 1#32 := by
                    rw [getD0_eq_getElem _ _ hu0_lt]; exact hTag1B
                  have hRucur : R u.toNat cur.toNat :=
                    sigProbe_congr1 hR hCg hu hcurLt hTag1 hCtagEq hCsymEq hRa0 hRca0 hfca0Eq
                  refine ⟨fun wlT6 m6 => ∃ ws6 : List (BitVec 32),
                      ws6.length = ws.length ∧ wlT6.1.toNat ≤ n.toNat ∧
                      SoundUFRel R n.toNat ws6 ∧
                      (array (t := i32) prob ps ⋆ array (t := i32) work ws6 ⋆ F) m6,
                    X, ?_, ?_, fun _ _ _ _ h => h⟩
                  · apply hMerge
                    refine ⟨ws5, R, array (t := i32) prob ps ⋆ F, sep_swap12 hm5,
                      hR, hn1, hn32, hwl5 ▸ hw_4n, hwl5 ▸ hwslt, hu, hcurLt, hwl, hRucur, huf5,
                      fun wlT6 ws6 m6 hwl6 hwlT6 huf6 hm6 => ?_⟩
                    exact ⟨ws6, hwl6.trans hwl5, hwlT6, huf6, sep_unswap12 hm6⟩
                  · rintro ⟨wlT6, ⟨⟩⟩ m6 ⟨ws6, hwl6, hwlT6, huf6, hm6⟩
                    wp_unfold
                    exact hQ wlT6 ws6 m6 hwl6 hwlT6 huf6 hm6
                · have hTagNe1 : ps.getD (6 + 4 * u.toNat) 0#32 ≠ 1#32 := by
                    rw [getD0_eq_getElem _ _ hu0_lt]; exact hTag1NeB
                  refine load32_step hc3_lt (sep_assoc_r hm5) hpc3 ?_
                  refine ⟨fun hca1LtB => ?_, fun _ => hJ3 () m5 ⟨ws5, hwl5, huf5, hm5⟩⟩
                  have hca1lt :
                      (BitVec.setWidth 64 ps[6 + 4 * cur.toNat + 3]).toNat < n.toNat :=
                    lt_of_ult_true hca1LtB
                  refine ⟨fun fca1 m6 => ∃ ws6 : List (BitVec 32),
                      ws6.length = ws.length ∧
                      R (ps.getD (6 + 4 * cur.toNat + 3) 0#32).toNat fca1.1.toNat ∧
                      SoundUFRel R n.toNat ws6 ∧
                      (array (t := i32) prob ps ⋆ array (t := i32) work ws6 ⋆ F) m6,
                    X, ?_, ?_, fun _ _ _ _ h => h⟩
                  · apply hFind
                    refine ⟨ws5, R, array (t := i32) prob ps ⋆ F, sep_swap12 hm5,
                      hR, hwl5 ▸ hw_1n, hwl5 ▸ hwslt, hca1lt, huf5,
                      fun fca1 ws6 m6 hwl6 _ _ hRfca1 huf6 hm6 => ?_⟩
                    have hRca1 : R (ps.getD (6 + 4 * cur.toNat + 3) 0#32).toNat fca1.toNat := by
                      simpa only [cc_arg_val_var, ← getD0_eq_getElem ps (6 + 4 * cur.toNat + 3)
                        hc3_lt, setWidth64_toNat_32] using hRfca1
                    exact ⟨ws6, hwl6.trans hwl5, hRca1, huf6, sep_unswap12 hm6⟩
                  · rintro ⟨fca1, ⟨⟩⟩ m6 ⟨ws6, hwl6, hRca1, huf6, hm6⟩
                    wp_unfold
                    refine ⟨fun hfca1B => ?_, fun _ => hJ3 () m6 ⟨ws6, hwl6, huf6, hm6⟩⟩
                    have hfca1Eq : fca1 = r1 := hfca1B
                    have hRucur : R u.toNat cur.toNat :=
                      sigProbe_congr2 hR hCg hu hcurLt hTag0 hTagNe1 huTagLe2
                        hCtagEq hCsymEq hRa0 hRca0 hfca0Eq hR1 hRca1 hfca1Eq
                    refine ⟨fun wlT7 m7 => ∃ ws7 : List (BitVec 32),
                        ws7.length = ws.length ∧ wlT7.1.toNat ≤ n.toNat ∧
                        SoundUFRel R n.toNat ws7 ∧
                        (array (t := i32) prob ps ⋆ array (t := i32) work ws7 ⋆ F) m7,
                      X, ?_, ?_, fun _ _ _ _ h => h⟩
                    · apply hMerge
                      refine ⟨ws6, R, array (t := i32) prob ps ⋆ F, sep_swap12 hm6,
                        hR, hn1, hn32, hwl6 ▸ hw_4n, hwl6 ▸ hwslt, hu, hcurLt, hwl, hRucur, huf6,
                        fun wlT7 ws7 m7 hwl7 hwlT7 huf7 hm7 => ?_⟩
                      exact ⟨ws7, hwl7.trans hwl6, hwlT7, huf7, sep_unswap12 hm7⟩
                    · rintro ⟨wlT7, ⟨⟩⟩ m7 ⟨ws7, hwl7, hwlT7, huf7, hm7⟩
                      wp_unfold
                      exact hQ wlT7 ws7 m7 hwl7 hwlT7 huf7 hm7
    · intro J1 hJ1
      wp_unfold
      refine ⟨fun hTag2B => ?_, fun hTag2NeB => ?_⟩
      · have hTag2 : ps.getD (6 + 4 * u.toNat) 0#32 = 2#32 := by
          rw [getD0_eq_getElem _ _ hu0_lt]; exact hTag2B
        refine load32_step hu3_lt (sep_assoc_r hm1) hpu3 ?_
        refine ⟨fun _ => hQ wlTail ws1 m1 hwl1 hwl huf1 hm1, fun ha1LtB => ?_⟩
        have ha1lt : (BitVec.setWidth 64 ps[6 + 4 * u.toNat + 3]).toNat < n.toNat :=
          lt_of_ule_false ha1LtB
        refine ⟨fun r1 m2 => ∃ ws2 : List (BitVec 32),
            ws2.length = ws.length ∧ SoundUFRel R n.toNat ws2 ∧
            (array (t := i32) prob ps ⋆ array (t := i32) work ws2 ⋆ F) m2 ∧
            (ps.getD (6 + 4 * u.toNat + 3) 0#32).toNat < n.toNat ∧
            R (ps.getD (6 + 4 * u.toNat + 3) 0#32).toNat r1.1.toNat,
          X, ?_, ?_, fun _ _ _ _ h => h⟩
        · apply hFind
          refine ⟨ws1, R, array (t := i32) prob ps ⋆ F, sep_swap12 hm1,
            hR, hwl1 ▸ hw_1n, hwl1 ▸ hwslt, ha1lt, huf1,
            fun r1 ws2 m2 hwl2 _ _ hRr1 huf2 hm2 => ?_⟩
          have ha1NatLt : (ps.getD (6 + 4 * u.toNat + 3) 0#32).toNat < n.toNat := by
            simpa only [← getD0_eq_getElem ps (6 + 4 * u.toNat + 3) hu3_lt,
              setWidth64_toNat_32] using ha1lt
          have hRa1 : R (ps.getD (6 + 4 * u.toNat + 3) 0#32).toNat r1.toNat := by
            simpa only [cc_arg_val_var, ← getD0_eq_getElem ps (6 + 4 * u.toNat + 3) hu3_lt,
              setWidth64_toNat_32] using hRr1
          exact ⟨ws2, hwl2.trans hwl1, huf2, sep_unswap12 hm2, ha1NatLt, hRa1⟩
        · rintro ⟨r1, ⟨⟩⟩ m2 ⟨ws2, hwl2, huf2, hm2, ha1NatLt, hRa1⟩
          wp_unfold
          exact hJ1 (r1, ()) m2 ⟨ws2, hwl2, huf2, hm2, fun _ => ⟨ha1NatLt, hRa1⟩⟩
      · exact hJ1 (0#64, ()) m1 ⟨ws1, hwl1, huf1, hm1, fun heq => by
          exfalso; rw [getD0_eq_getElem _ _ hu0_lt] at heq; rw [heq] at hTag2NeB; simp at hTag2NeB⟩

/-- `cc_drain_wl` satisfies `drainWlSpec`. -/
public theorem cc_drain_wl_wp (Γ : Env)
    (hFind : ∀ args m Q X, findSpec args m Q X → Γ "cc_find" [i64, i64, i64] [i64] args m Q X)
    (hProbe : ∀ args m Q X, sigProbeSpec args m Q X →
      Γ "cc_sig_probe" [i64, i64, i64, i64, i64, i64] [i64] args m Q X) :
    ∀ xs m Q X, drainWlSpec xs m Q X → Func.wp Γ cc_drain_wl_body xs m Q X := by
  rintro ⟨prob, work, n, mask, wlTail, ⟨⟩⟩ mem Q X
    ⟨ps, ws, R, F, hm, hR, hCg, hpslen, hpslt, hn1, hn32, hfit, hwslt, hwl, huf, hQ⟩
  have hn60 : n.toNat < 2 ^ 60 := Nat.lt_trans hn32 (by decide)
  have h2n64 : 2 * n.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hn60 (by decide : 0 < 2)) (by decide)
  have h2n_eq : (2#64 * n).toNat = 2 * n.toNat := by
    rw [BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt h2n64]
  have h10n_le : 10 * n.toNat ≤ ws.length :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ 1) hfit)
  have hw_1n : n.toNat ≤ ws.length :=
    Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 10)) h10n_le
  have hw_3n : 3 * n.toNat ≤ ws.length :=
    Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 3 ≤ 10)) h10n_le
  unfold Func.wp cc_drain_wl_body
  wp_unfold
  refine ⟨fun hwlGtB => hQ wlTail ws mem rfl huf hm, fun _ => ?_⟩
  refine wp_loop_inv (ts := [i64, i64])
    (fun (wt, wh, ()) ml => ∃ ws' : List (BitVec 32),
      ws'.length = ws.length ∧ wh.toNat ≤ n.toNat ∧ wt.toNat ≤ n.toNat ∧
      SoundUFRel R n.toNat ws' ∧
      (array (t := i32) prob ps ⋆ array (t := i32) work ws' ⋆ F) ml)
    (fun (_, wh, ()) _ => n.toNat - wh.toNat)
    (fun J hJ => ?_) (fun J (wt, wh, ()) ml hi ih => ?_)
  · wp_unfold
    exact hJ (wlTail, 0#64, ()) mem ⟨ws, rfl, Nat.zero_le _, hwl, huf, hm⟩
  · rcases hi with ⟨ws', hwl', hwh, hwt, huf', hml⟩
    dsimp only [Blocks.get_here]
    wp_unfold
    refine ⟨fun hwhLtB => ?_, fun _ => hQ wt ws' ml hwl' huf' hml⟩
    have hltWt : wh.toNat < wt.toNat := lt_of_ult_true hwhLtB
    have hwhLtN : wh.toNat < n.toNat := Nat.lt_of_lt_of_le hltWt hwt
    have h3wh_lt : 3 * n.toNat + wh.toNat < ws'.length :=
      hwl'.symm ▸ mul_add_lt_10n (by decide) hwhLtN h10n_le
    have ha3wh : work + (3 * n + wh) * 4 =
        work + BitVec.ofNat 64 (4 * (3 * n.toNat + wh.toNat)) :=
      addr_mul4_c_add work 3 n wh (by decide) (fit_mul_lt_2p60 (hwl' ▸ h3wh_lt) hwslt)
    refine load32_step h3wh_lt (sep_swap12 hml) ha3wh ?_
    refine wp_join_group (ts := [i64])
      (fun (wt', ()) mJ => ∃ wsJ : List (BitVec 32),
        wsJ.length = ws.length ∧ wt'.toNat ≤ n.toNat ∧ SoundUFRel R n.toNat wsJ ∧
        (array (t := i32) prob ps ⋆ array (t := i32) work wsJ ⋆ F) mJ)
      ?_ ?_
    · rintro _ ⟨wt', ⟨⟩⟩ mJ ⟨wsJ, hwlJ, hwtJ, hufJ, hmJ⟩
      dsimp only [Blocks.get_here]
      wp_unfold
      exact ih (wt', wh + 1, ()) mJ (bv64_step_sub_lt hwhLtN hn60)
        ⟨wsJ, hwlJ, bv64_step_le hwhLtN hn60, hwtJ, hufJ, hmJ⟩
    · intro J1 hJ1
      wp_unfold
      refine ⟨fun hOldLtB => ?_, fun _ => hJ1 (wt, ()) ml ⟨ws', hwl', hwt, huf', hml⟩⟩
      let oldRoot := BitVec.setWidth 64 ws'[3 * n.toNat + wh.toNat]
      have holdLt : oldRoot.toNat < n.toNat := lt_of_ult_true hOldLtB
      have h2old_lt : 2 * n.toNat + oldRoot.toNat < ws'.length :=
        hwl'.symm ▸ mul_add_lt_10n (by decide) holdLt h10n_le
      have ha2old : work + (2 * n + oldRoot) * 4 =
          work + BitVec.ofNat 64 (4 * (2 * n.toNat + oldRoot.toNat)) :=
        addr_mul4_c_add work 2 n oldRoot (by decide) (fit_mul_lt_2p60 (hwl' ▸ h2old_lt) hwslt)
      refine load32_step h2old_lt (sep_swap12 hml) ha2old ?_
      refine store32_step 4294967295#32 h2old_lt (sep_swap12 hml) ha2old fun hmOld => ?_
      have hufI0 : SoundUFRel R n.toNat (ws'.set (2 * n.toNat + oldRoot.toNat) 4294967295#32) :=
        soundUF_set_ge huf' (mul_add_ge_n (by decide))
      refine wp_loop_inv (ts := [i64, i64, i64])
        (fun (wt2, e, steps, ()) m2 => ∃ ws2 : List (BitVec 32),
          ws2.length = ws.length ∧ wt2.toNat ≤ n.toNat ∧ steps.toNat ≤ 2 * n.toNat ∧
          SoundUFRel R n.toNat ws2 ∧
          (array (t := i32) prob ps ⋆ array (t := i32) work ws2 ⋆ F) m2)
        (fun (_, _, steps, ()) _ => 2 * n.toNat - steps.toNat)
        (fun J2 hJ2 => ?_) (fun J2 (wt2, e, steps, ()) m2 hi2 ih2 => ?_)
      · wp_unfold
        exact hJ2 (wt, _, 0#64, ()) _
          ⟨_, by rw [List.length_set, hwl'], hwt, Nat.zero_le _, hufI0, sep_unswap12 hmOld⟩
      · rcases hi2 with ⟨ws2, hwl2, hwt2, hstp2, huf2, hml2⟩
        dsimp only [Blocks.get_here]
        wp_unfold
        refine ⟨fun heLtB => ⟨fun hstpLtB => ?_,
            fun _ => hJ1 (wt2, ()) m2 ⟨ws2, hwl2, hwt2, huf2, hml2⟩⟩,
          fun _ => hJ1 (wt2, ()) m2 ⟨ws2, hwl2, hwt2, huf2, hml2⟩⟩
        have heLtNat : e.toNat < 2 * n.toNat := h2n_eq ▸ lt_of_ult_true heLtB
        have hstpLt : steps.toNat < 2 * n.toNat := h2n_eq ▸ lt_of_ult_true hstpLtB
        have h8e_lt : 8 * n.toNat + e.toNat < ws2.length :=
          hwl2.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left heLtNat _)
            (by rw [← Nat.add_mul]; exact h10n_le)
        have h6e_lt : 6 * n.toNat + e.toNat < ws2.length :=
          hwl2.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left heLtNat _)
            (Nat.le_trans (by
              rw [← Nat.add_mul]
              exact Nat.mul_le_mul_right n.toNat (by decide : 8 ≤ 10)) h10n_le)
        have ha8e : work + (8 * n + e) * 4 =
            work + BitVec.ofNat 64 (4 * (8 * n.toNat + e.toNat)) :=
          addr_mul4_c_add work 8 n e (by decide) (fit_mul_lt_2p60 (hwl2 ▸ h8e_lt) hwslt)
        have ha6e : work + (6 * n + e) * 4 =
            work + BitVec.ofNat 64 (4 * (6 * n.toNat + e.toNat)) :=
          addr_mul4_c_add work 6 n e (by decide) (fit_mul_lt_2p60 (hwl2 ▸ h6e_lt) hwslt)
        refine load32_step h8e_lt (sep_swap12 hml2) ha8e ?_
        refine load32_step h6e_lt (sep_swap12 hml2) ha6e ?_
        refine ⟨fun nr m3 => ∃ ws3 : List (BitVec 32),
            ws3.length = ws.length ∧ nr.1.toNat < n.toNat ∧ SoundUFRel R n.toNat ws3 ∧
            (array (t := i32) prob ps ⋆ array (t := i32) work ws3 ⋆ F) m3,
          X, ?_, ?_, fun _ _ _ _ h => h⟩
        · apply hFind
          refine ⟨ws2, R, array (t := i32) prob ps ⋆ F, sep_swap12 hml2,
            hR, hwl2 ▸ hw_1n, hwl2 ▸ hwslt,
            (by simpa only [cc_arg_val_var, setWidth64_toNat_32, oldRoot] using holdLt), huf2,
            fun nr ws3 m3 hwl3 _ hnr _ huf3 hm3 => ?_⟩
          exact ⟨ws3, hwl3.trans hwl2, hnr, huf3, sep_unswap12 hm3⟩
        · rintro ⟨nr, ⟨⟩⟩ m3 ⟨ws3, hwl3, hnr, huf3, hm3⟩
          wp_unfold
          have h2nr_lt : 2 * n.toNat + nr.toNat < ws3.length :=
            hwl3.symm ▸ mul_add_lt_10n (by decide) hnr h10n_le
          have ha2nr : work + (2 * n + nr) * 4 =
              work + BitVec.ofNat 64 (4 * (2 * n.toNat + nr.toNat)) :=
            addr_mul4_c_add work 2 n nr (by decide) (fit_mul_lt_2p60 (hwl3 ▸ h2nr_lt) hwslt)
          refine load32_step h2nr_lt (sep_swap12 hm3) ha2nr ?_
          refine store32_step ws3[2 * n.toNat + nr.toNat]
            (hwl3.symm ▸ hwl2.symm ▸ h8e_lt) (sep_swap12 hm3) ha8e fun hmS1 => ?_
          refine store32_step (BitVec.setWidth 32 e)
            (by rw [List.length_set]; exact h2nr_lt) hmS1 ha2nr fun hmS2 => ?_
          have huf5 : SoundUFRel R n.toNat
              ((ws3.set (8 * n.toNat + e.toNat) ws3[2 * n.toNat + nr.toNat]).set
                (2 * n.toNat + nr.toNat) (BitVec.setWidth 32 e)) :=
            soundUF_set_ge (soundUF_set_ge huf3 (mul_add_ge_n (by decide)))
              (mul_add_ge_n (by decide))
          have hwl5 : ((ws3.set (8 * n.toNat + e.toNat) ws3[2 * n.toNat + nr.toNat]).set
              (2 * n.toNat + nr.toNat) (BitVec.setWidth 32 e)).length = ws.length := by
            simp only [List.length_set]; exact hwl3
          refine wp_join_group (ts := [i64])
            (fun (wt3, ()) mJ2 => ∃ wsJ2 : List (BitVec 32),
              wsJ2.length = ws.length ∧ wt3.toNat ≤ n.toNat ∧ SoundUFRel R n.toNat wsJ2 ∧
              (array (t := i32) prob ps ⋆ array (t := i32) work wsJ2 ⋆ F) mJ2)
            ?_ ?_
          · rintro _ ⟨wt3, ⟨⟩⟩ mJ2 ⟨wsJ2, hwlJ2, hwtJ2, hufJ2, hmJ2⟩
            dsimp only [Blocks.get_here]
            wp_unfold
            have hstp1 : (steps + 1).toNat = steps.toNat + 1 :=
              bv64_add1_toNat steps (Nat.lt_trans (Nat.succ_lt_succ hstpLt)
                (Nat.lt_trans (Nat.succ_lt_succ (Nat.mul_lt_mul_of_pos_left hn60
                  (by decide : 0 < 2))) (by decide : (2 * 2 ^ 60).succ < 2 ^ 64)))
            refine ih2 (wt3, _, steps + 1, ()) mJ2 ?_
              ⟨wsJ2, hwlJ2, hwtJ2, by rw [hstp1]; exact hstpLt, hufJ2, hmJ2⟩
            dsimp only; rw [hstp1]; exact Nat.sub_succ_lt_self _ _ hstpLt
          · intro J3 hJ3
            wp_unfold
            refine ⟨fun hpLtB => ?_, fun _ => hJ3 (wt2, ()) _
              ⟨_, hwl5, hwt2, huf5, sep_unswap12 hmS2⟩⟩
            have hpNat : (BitVec.setWidth 64 ws2[6 * n.toNat + e.toNat]).toNat < n.toNat :=
              lt_of_ult_true hpLtB
            refine ⟨fun wt3 m6 => ∃ ws6 : List (BitVec 32),
                ws6.length = ws.length ∧ wt3.1.toNat ≤ n.toNat ∧ SoundUFRel R n.toNat ws6 ∧
                (array (t := i32) prob ps ⋆ array (t := i32) work ws6 ⋆ F) m6,
              X, ?_, ?_, fun _ _ _ _ h => h⟩
            · apply hProbe
              refine ⟨ps, _, R, F, sep_unswap12 hmS2, hR, hCg, hpslen, hpslt, hn1, hn32,
                hwl5 ▸ hfit, hwl5 ▸ hwslt, hpNat, hwt2, huf5,
                fun wt3 ws6 m6 hwl6 hwt3 huf6 hm6 => ?_⟩
              exact ⟨ws6, hwl6.trans hwl5, hwt3, huf6, hm6⟩
            · rintro ⟨wt3, ⟨⟩⟩ m6 ⟨ws6, hwl6, hwt3, huf6, hm6⟩
              wp_unfold
              exact hJ3 (wt3, ()) m6 ⟨ws6, hwl6, hwt3, huf6, hm6⟩

end LeanQbe.T.Examples.GrindCheckers.CC
