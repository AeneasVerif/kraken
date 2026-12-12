module

public import LeanQbe.T.LegalOpWpLemmas1a
public import LeanQbe.T.LegalWpSimdLemmas1

/-!
# Legalization scalar widening identities & modular `legalOp_wp` helpers (Part 3a)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

section LegalWp

/-! #### Bit-width widening identities -/

theorem opWp_setWidth_neg {n w : Nat} (hnw : n ≤ w) (a : BitVec n) :
    BitVec.setWidth n (-(BitVec.setWidth w a)) = -a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_neg, BitVec.toNat_setWidth, BitVec.toNat_neg]
  have ha : a.toNat < 2 ^ n := a.isLt
  have hp : 2 ^ n ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hnw
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le ha hp)]
  by_cases ha0 : a.toNat = 0
  · simp [ha0]
  · have hpos : 0 < a.toNat := Nat.pos_of_ne_zero ha0
    have hlt1 : 2 ^ w - a.toNat < 2 ^ w := Nat.sub_lt (by omega) hpos
    have hlt2 : 2 ^ n - a.toNat < 2 ^ n := Nat.sub_lt (by omega) hpos
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
    have hdvd : 2 ^ n ∣ 2 ^ w := Nat.pow_dvd_pow 2 hnw
    rcases hdvd with ⟨k, hk⟩
    have hk0 : 0 < k := by
      rcases k with _ | k'
      · simp at hk
      · exact Nat.succ_pos k'
    have hdecomp : 2 ^ w - a.toNat = 2 ^ n * (k - 1) + (2 ^ n - a.toNat) := by
      rw [hk, Nat.mul_sub_left_distrib, Nat.mul_one]
      clear hlt1 hlt2; omega
    rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2]

theorem opWp_not_setWidth {n w : Nat} (hnw : n ≤ w) (a : BitVec n) :
    BitVec.setWidth n (~~~(BitVec.setWidth w a)) = ~~~a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi, Nat.lt_of_lt_of_le hi hnw]

theorem opWp_ternaryLogic_setWidth {n w : Nat} (hnw : n ≤ w)
    (a b c : BitVec n) (imm : BitVec 8) :
    BitVec.setWidth n
      (ternaryLogic (BitVec.setWidth w a) (BitVec.setWidth w b) (BitVec.setWidth w c) imm) =
      ternaryLogic a b c imm := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and]
  have hiw : i < w := Nat.lt_of_lt_of_le hi hnw
  unfold ternaryLogic
  suffices h : ∀ (l : List Nat) (accW : BitVec w) (accN : BitVec n),
      accW.getLsbD i = accN.getLsbD i →
      (l.foldl (fun acc k =>
        if imm.getLsbD k = true then
          acc |||
            (if (k / 4 % 2 == 1) = true then BitVec.setWidth w a else ~~~(BitVec.setWidth w a)) &&&
            (if (k / 2 % 2 == 1) = true then BitVec.setWidth w b else ~~~(BitVec.setWidth w b)) &&&
            (if (k % 2 == 1) = true then BitVec.setWidth w c else ~~~(BitVec.setWidth w c))
        else acc) accW).getLsbD i =
      (l.foldl (fun acc k =>
        if imm.getLsbD k = true then
          acc |||
            (if (k / 4 % 2 == 1) = true then a else ~~~a) &&&
            (if (k / 2 % 2 == 1) = true then b else ~~~b) &&&
            (if (k % 2 == 1) = true then c else ~~~c)
        else acc) accN).getLsbD i from
    h (List.range 8) 0#w 0#n (by simp)
  intro l
  induction l with
  | nil => intro _ _ hacc; exact hacc
  | cons k ks ih =>
    intro accW accN hacc
    dsimp only [List.foldl_cons]
    apply ih
    split
    · simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, hacc]
      have hbit : ∀ (x : BitVec n) (flag : Bool),
          (if flag = true then BitVec.setWidth w x else ~~~(BitVec.setWidth w x)).getLsbD i =
          (if flag = true then x else ~~~x).getLsbD i := by
        intro x flag; cases flag <;> simp [hi, hiw]
      rw [hbit a _, hbit b _, hbit c _]
    · exact hacc

private theorem opWp_fsh_shift_vals {n w s : Nat} (hsn : s < n) (hnw : n < w) :
    (BitVec.ofNat w s).toNat = s ∧
    (BitVec.ofNat w n - BitVec.ofNat w s).toNat = n - s := by
  have hnw2 : w < 2 ^ w := Nat.lt_two_pow_self
  have hsn2 : s < 2 ^ w := Nat.lt_trans hsn (Nat.lt_trans hnw hnw2)
  have hn2w : n < 2 ^ w := Nat.lt_trans hnw hnw2
  have hs_val : (BitVec.ofNat w s).toNat = s := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsn2]
  have hn_val : (BitVec.ofNat w n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn2w]
  refine ⟨hs_val, ?_⟩
  rw [BitVec.toNat_sub, hs_val, hn_val, ← Nat.sub_add_comm (Nat.le_of_lt hsn2),
    Nat.add_sub_assoc (Nat.le_of_lt hsn), Nat.add_mod_left,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le n s) hn2w)]

theorem opWp_fshl_widened {n w : Nat} (hn : 0 < n) (hnw : n < w)
    (a b c : BitVec n) :
    BitVec.setWidth n
      ((BitVec.setWidth w a <<< BitVec.ofNat w (c.toNat % n)) |||
       (BitVec.setWidth w b >>> (BitVec.ofNat w n - BitVec.ofNat w (c.toNat % n)))) =
      BitVec.extractLsb' n n ((a ++ b) <<< (c.toNat % n)) := by
  have hsn : c.toNat % n < n := Nat.mod_lt _ hn
  obtain ⟨hs_val, hdiff_val⟩ := opWp_fsh_shift_vals hsn hnw
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change BitVec.getLsbD (BitVec.setWidth n
    ((BitVec.setWidth w a <<< (BitVec.ofNat w (c.toNat % n)).toNat) |||
     (BitVec.setWidth w b >>> (BitVec.ofNat w n - BitVec.ofNat w (c.toNat % n)).toNat))) i = _
  simp only [BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_extractLsb', hs_val, hdiff_val, BitVec.getLsbD_append]
  generalize hs_eq : c.toNat % n = s at hsn ⊢
  clear hs_val hdiff_val hs_eq c
  have hiw : i < w := Nat.lt_trans hi hnw
  have hni2 : n + i < n + n := Nat.add_lt_add_left hi n
  by_cases his : i < s
  · have hins : n - s + i < w := by clear a b; omega
    have hsub : n + i - s < n := by clear a b; omega
    have hnis2 : ¬ (n + i < s) := by clear a b; omega
    have heq : n - s + i = n + i - s := by clear a b; omega
    simp only [decide_eq_true his, Bool.not_true,
      decide_eq_true hins, Bool.true_and, decide_eq_false hnis2, Bool.not_false,
      decide_eq_true hni2]
    simp [hsub, heq]
  · have hnis2 : ¬ (n + i < s) := by clear a b; omega
    have hn_le : ¬ (n + i - s < n) := by clear a b; omega
    have hb0 : b.getLsbD (n - s + i) = false := BitVec.getLsbD_of_ge b _ (by clear a b; omega)
    have hisw : i - s < w := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hiw
    simp only [decide_eq_false his, Bool.not_false, decide_eq_true hiw, Bool.true_and,
      decide_eq_true hisw, hb0, Bool.and_false, Bool.or_false,
      decide_eq_false hnis2, decide_eq_true hni2, hn_le, ↓reduceIte]
    congr 1; clear a b hb0; omega

theorem opWp_fshr_widened {n w : Nat} (hn : 0 < n) (hnw : n < w)
    (a b c : BitVec n) :
    BitVec.setWidth n
      ((BitVec.setWidth w b >>> BitVec.ofNat w (c.toNat % n)) |||
       (BitVec.setWidth w a <<< (BitVec.ofNat w n - BitVec.ofNat w (c.toNat % n)))) =
      BitVec.extractLsb' 0 n ((a ++ b) >>> (c.toNat % n)) := by
  have hsn : c.toNat % n < n := Nat.mod_lt _ hn
  obtain ⟨hs_val, hdiff_val⟩ := opWp_fsh_shift_vals hsn hnw
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change BitVec.getLsbD (BitVec.setWidth n
    ((BitVec.setWidth w b >>> (BitVec.ofNat w (c.toNat % n)).toNat) |||
     (BitVec.setWidth w a <<< (BitVec.ofNat w n - BitVec.ofNat w (c.toNat % n)).toNat))) i = _
  simp only [BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and,
    BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_extractLsb', Nat.zero_add, hs_val, hdiff_val, BitVec.getLsbD_append]
  generalize hs_eq : c.toNat % n = s at hsn ⊢
  clear hs_val hdiff_val hs_eq c
  have hiw : i < w := Nat.lt_trans hi hnw
  by_cases hins : i + s < n
  · have hins_n : s + i < n := by clear a b; omega
    have hins_w : s + i < w := Nat.lt_trans hins_n hnw
    have hlt_ns : i < n - s := by clear a b; omega
    simp [hlt_ns, hins_w, hins_n]
  · have hb0 : b.getLsbD (s + i) = false := BitVec.getLsbD_of_ge b _ (by clear a b; omega)
    have hge_ns : ¬ (i < n - s) := by clear a b hb0; omega
    have hsub_w : i - (n - s) < w := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hiw
    have hnot : ¬ (s + i < n) := by clear a b hb0; omega
    have heq : s + i - n = i - (n - s) := by clear a b hb0; omega
    simp [hb0, hge_ns, hsub_w, hnot, hiw, heq]

theorem opWp_clz_widened {n w : Nat} (hn : 0 < n) (hnw : n < w) (a : BitVec n) :
    (BitVec.setWidth w a).clz - BitVec.ofNat w (w - n) = BitVec.setWidth w a.clz := by
  have hnw2 : w < 2 ^ w := Nat.lt_two_pow_self
  have hnn2 : n < 2 ^ n := Nat.lt_two_pow_self
  have hp : 2 ^ n ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) (Nat.le_of_lt hnw)
  have hwnsub : (BitVec.ofNat w (w - n)).toNat = w - n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsw : (BitVec.setWidth w a).toNat = a.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a.isLt hp)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_setWidth, hwnsub, BitVec.toNat_clz, BitVec.toNat_clz]
  by_cases ha0 : a = 0
  · subst ha0
    have hsw0 : BitVec.setWidth w (0 : BitVec n) = (0 : BitVec w) := by
      apply BitVec.eq_of_toNat_eq; simp
    have h0n : (if (0 : BitVec n) = 0 then n else n - ((0 : BitVec n).toNat.log2 + 1)) = n := rfl
    have h0w :
      (if BitVec.setWidth w (0 : BitVec n) = 0 then w else w -
      ((BitVec.setWidth w (0 : BitVec n)).toNat.log2 + 1)) = w := by
      rw [hsw0]; rfl
    change (_ + (if BitVec.setWidth w 0 = 0 then w else w - ((BitVec.setWidth w 0).toNat.log2 + 1)))
      % 2 ^ w = _
    rw [h0w, h0n, ← Nat.sub_add_comm (show w - n ≤ 2 ^ w by omega), Nat.add_sub_assoc (by omega),
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · have ha0nat : a.toNat ≠ 0 := fun h => ha0 (BitVec.eq_of_toNat_eq h)
    have hsw_ne : BitVec.setWidth w a ≠ 0 := fun h => ha0nat (by
      have := congrArg BitVec.toNat h; simpa [hsw] using this)
    have hlog : a.toNat.log2 < n := (Nat.log2_lt ha0nat).mpr a.isLt
    simp only [ha0, hsw_ne, ↓reduceIte, hsw]
    have hle1 : a.toNat.log2 + 1 ≤ n := hlog
    have hle2 : w - n ≤ w - (a.toNat.log2 + 1) := Nat.sub_le_sub_left hle1 w
    have hsub_lt_w : w - (a.toNat.log2 + 1) - (w - n) < 2 ^ w :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)) hnw2
    have hsub_lt_n : n - (a.toNat.log2 + 1) < 2 ^ w :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ _) (Nat.le_of_lt hnw)) hnw2
    rw [← Nat.sub_add_comm (Nat.le_trans (Nat.sub_le w n) (Nat.le_of_lt hnw2)),
      Nat.add_sub_assoc hle2, Nat.add_mod_left,
      Nat.mod_eq_of_lt hsub_lt_w, Nat.mod_eq_of_lt hsub_lt_n]
    generalize a.toNat.log2 = lg at hle1 ⊢
    clear hnw2 hnn2 hp hwnsub hsw ha0 ha0nat hsw_ne hlog hle2 hsub_lt_w hsub_lt_n a
    omega

private theorem opWp_clz_ge_one_of_msb_false {n : Nat} (hn : 0 < n) {x : BitVec n}
    (hx : x.msb = false) : 1 ≤ x.clz.toNat := by
  rw [BitVec.toNat_clz]
  split
  · exact hn
  · rename_i hne
    have hxn0 : x.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
    have hlt_pow : x.toNat < 2 ^ (n - 1) := by
      rw [← Nat.not_le]
      intro hge'
      have hxmsb := hx
      rw [BitVec.msb_eq_getLsbD_last] at hxmsb
      have hdiv : x.toNat / 2 ^ (n - 1) = 1 := Nat.div_eq_of_lt_le (by omega) (by
        have hpow2 : (1 + 1) * 2 ^ (n - 1) = 2 ^ n := by
          calc (1 + 1) * 2 ^ (n - 1) = 2 ^ (n - 1) * 2 := by omega
            _ = 2 ^ ((n - 1) + 1) := (Nat.pow_succ 2 (n - 1)).symm
            _ = 2 ^ n := by congr 1; omega
        rw [hpow2]; exact x.isLt)
      have hbit : x.getLsbD (n - 1) = true := by
        rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat,
          Nat.testBit_eq_decide_div_mod_eq, hdiv]; rfl
      rw [hbit] at hxmsb; cases hxmsb
    have hlog : x.toNat.log2 < n - 1 := (Nat.log2_lt hxn0).mpr hlt_pow
    omega

theorem opWp_cls_widened {n w : Nat} (hn : 0 < n) (hnw : n < w) (a : BitVec n) :
    (if (BitVec.signExtend w a).msb = true then (~~~BitVec.signExtend w a).clz
      else (BitVec.signExtend w a).clz) -
      1#w - BitVec.ofNat w (w - n) =
      BitVec.setWidth w ((if a.msb = true then (~~~a).clz else a.clz) - 1#n) := by
  have hnw2 : w < 2 ^ w := Nat.lt_two_pow_self
  have hnn2 : n < 2 ^ n := Nat.lt_two_pow_self
  have hp : 2 ^ n ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) (Nat.le_of_lt hnw)
  have hmsb : (BitVec.signExtend w a).msb = a.msb := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_signExtend]
    have h1 : w - 1 < w := by omega
    have h2 : ¬ (w - 1 < n) := by omega
    simp [h1, h2, BitVec.msb_eq_getLsbD_last]
  rw [hmsb]
  let x : BitVec n := if a.msb = true then ~~~a else a
  have hxmsb : x.msb = false := by
    dsimp only [x]; cases ha : a.msb
    · exact ha
    · rw [BitVec.msb_eq_getLsbD_last]; simp only [↓reduceIte, BitVec.getLsbD_not,
        decide_eq_true (show n - 1 < n by omega), Bool.true_and]
      rw [← BitVec.msb_eq_getLsbD_last, ha]; rfl
  have hclz_ge : 1 ≤ x.clz.toNat := opWp_clz_ge_one_of_msb_false hn hxmsb
  have hclz_le : x.clz.toNat ≤ n := by
    rw [BitVec.toNat_clz]; split <;> omega
  have hbody :
    (if a.msb = true then (~~~BitVec.signExtend w a).clz else (BitVec.signExtend w a).clz) =
      (BitVec.setWidth w x).clz := by
    cases ha : a.msb
    · simp only
        [ha, Bool.false_eq_true, ↓reduceIte, x, BitVec.signExtend_eq_setWidth_of_msb_false ha]
    · simp only [ha, ↓reduceIte, x]
      congr 1
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_not, BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth,
        decide_eq_true hi, Bool.true_and, ha]
      by_cases hin : i < n
      · simp [hin]
      · simp [hin]
  have hbody2 : (if a.msb = true then (~~~a).clz else a.clz) = x.clz := by
    cases ha : a.msb <;> simp [x, ha]
  rw [hbody, hbody2]
  change (BitVec.setWidth w x).clz - 1#w - BitVec.ofNat w (w - n) = BitVec.setWidth w (x.clz - 1#n)
  have hclz := congrArg (· - 1#w) (opWp_clz_widened hn hnw x)
  have hassoc : (BitVec.setWidth w x).clz - 1#w - BitVec.ofNat w (w - n) =
      (BitVec.setWidth w x).clz - BitVec.ofNat w (w - n) - 1#w := by
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc,
      BitVec.add_comm (-1#w), ← BitVec.add_assoc, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]
  rw [hassoc, hclz]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_sub]
  generalize x.clz.toNat = c at hclz_ge hclz_le ⊢
  clear a x hmsb hxmsb hbody hbody2 hclz hassoc
  have h1w : (1#w).toNat = 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hn (Nat.lt_of_lt_of_le hnn2 hp))]
  rw [h1w]
  have hclzw : c < 2 ^ w := Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hclz_le hnn2) hp
  rw [Nat.mod_eq_of_lt hclzw]
  have hsubw : (2 ^ w - 1 + c) % 2 ^ w = c - 1 := by
    rw [show 2 ^ w - 1 + c = 2 ^ w + (c - 1) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hclzw)]
  rw [hsubw]
  by_cases hn1 : n = 1
  · subst hn1
    have hx1 : c = 1 := Nat.le_antisymm hclz_le hclz_ge
    simp [hx1]
  · have h2n : 1 < 2 ^ n := Nat.one_lt_pow (Nat.ne_of_gt hn) (by decide)
    have h1n : (1#n).toNat = 1 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2n]
    have hclzn : c < 2 ^ n := Nat.lt_of_le_of_lt hclz_le hnn2
    rw [h1n, show 2 ^ n - 1 + c = 2 ^ n + (c - 1) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hclzn),
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hclzw)]

theorem opWp_rbit_widened {n w : Nat} (_hn : 0 < n) (hnw : n < w) (a : BitVec n) :
    (BitVec.setWidth w a).reverse >>> (w - n) = BitVec.setWidth w a.reverse := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_reverse, BitVec.getLsbD_setWidth]
  by_cases hin : i < n
  · have hsum : w - n + i < w := by clear a; omega
    rw [BitVec.getMsbD_eq_getLsbD, decide_eq_true hsum, Bool.true_and, BitVec.getLsbD_setWidth]
    have hidx : w - 1 - (w - n + i) = n - 1 - i := by clear a; omega
    rw [hidx, decide_eq_true (Nat.lt_of_le_of_lt (Nat.sub_le _ _)
      (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hnw)), Bool.true_and,
      BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD, decide_eq_true hi, Bool.true_and,
      decide_eq_true hin, Bool.true_and]
  · have hge : n ≤ i := Nat.le_of_not_lt hin
    have hsum : ¬ (w - n + i < w) := by clear a; omega
    simp only [BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD, decide_eq_true hi,
      decide_eq_false hin, decide_eq_false hsum, Bool.true_and, Bool.false_and]

private theorem ctz_reverse_eq {n w : Nat} (hn : 0 < n) (hnw : n < w) (a : BitVec n) :
    (BitVec.setWidth w a ||| BitVec.ofNat w (2 ^ n)).reverse =
      (BitVec.setWidth w (a.reverse ++ 1#1)) <<< (w - 1 - n) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD, decide_eq_true hi, Bool.true_and,
    BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft]
  have hwk : n + 1 + (w - 1 - n) = w := by clear a hi; omega
  generalize w - 1 - n = k at hwk ⊢
  by_cases hilt : i < k
  · have hge_n : n + 1 ≤ w - 1 - i := by clear a; omega
    have hne_n : n ≠ w - 1 - i := Nat.ne_of_lt hge_n
    have hpow_bit : (BitVec.ofNat w (2 ^ n)).getLsbD (w - 1 - i) = false := by
      rw [BitVec.getLsbD_ofNat]; simp [hne_n]
    simp [hilt, hpow_bit, BitVec.getLsbD_of_ge a _ (Nat.le_of_succ_le hge_n)]
  · by_cases hieq : i = k
    · subst hieq
      have hwn : w - 1 - i = n := by clear a; omega
      have hpow_bit : (BitVec.ofNat w (2 ^ n)).getLsbD n = true := by
        rw [BitVec.getLsbD_ofNat]; simp [hnw]
      have h0w : 0 < w := Nat.lt_trans hn hnw
      simp only [hwn, hpow_bit, Bool.or_true, Nat.lt_irrefl _,
        Bool.true_and, Nat.sub_self, decide_eq_true h0w]
      rw [BitVec.getLsbD_append]; simp
    · have hlt_n : w - 1 - i < n := by clear a; omega
      have hne_n : n ≠ w - 1 - i := Nat.ne_of_gt hlt_n
      have hpow_bit : (BitVec.ofNat w (2 ^ n)).getLsbD (w - 1 - i) = false := by
        rw [BitVec.getLsbD_ofNat]; simp [hne_n]
      have hisub_w : i - k < w := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi
      have hwi : w - 1 - i < w := Nat.lt_trans hlt_n hnw
      simp only [hilt, decide_eq_true hwi, Bool.true_and, hpow_bit, Bool.or_false,
        decide_eq_true hisub_w]
      rw [BitVec.getLsbD_append]
      have hpos : ¬ (i - k < 1) := by clear a hpow_bit; omega
      simp only [hpos, ↓reduceIte, BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD]
      have hlt1 : i - k - 1 < n := by clear a hpow_bit; omega
      have heq_idx : n - 1 - (i - k - 1) = w - 1 - i := by clear a hpow_bit; omega
      simp [hlt1, heq_idx]

private theorem mul2_or_one (m : Nat) : (m * 2) ||| 1 = 2 * m + 1 := by
  rw [Nat.mul_comm m 2]
  apply Nat.eq_of_testBit_eq; intro k
  cases k with
  | zero => simp [Nat.testBit_zero, Nat.add_mod]
  | succ k' =>
    have h1' : (2 * m).testBit (k' + 1) = m.testBit k' := by
      rw [← Nat.testBit_div_two, Nat.mul_div_right m (by decide : 0 < 2)]
    have h2' : (2 * m + 1).testBit (k' + 1) = m.testBit k' := by
      rw [← Nat.testBit_div_two, Nat.mul_add_div (by decide : 0 < 2)]
      rfl
    have h3' : (1 : Nat).testBit (k' + 1) = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (Nat.one_lt_pow (Nat.succ_ne_zero _) (by decide))]; rfl
    simp [Nat.testBit_or, h1', h2', h3']

private theorem ctz_shifted_log2 {n w x : Nat} (hnw : n < w) (hx0 : x ≠ 0) :
    ((2 * x + 1) * 2 ^ (w - 1 - n)).log2 = w - n + x.log2 := by
  let l := x.log2
  have hpow_le : 2 ^ l ≤ x := (Nat.le_log2 hx0).mp (Nat.le_refl l)
  have hpow_lt : x < 2 ^ (l + 1) := (Nat.log2_lt hx0).mp (Nat.lt_succ_self l)
  have hr0 : (2 * x + 1) * 2 ^ (w - 1 - n) ≠ 0 :=
    Nat.mul_ne_zero (by omega) (Nat.ne_of_gt (Nat.two_pow_pos _))
  apply Nat.le_antisymm
  · apply Nat.lt_succ_iff.mp
    rw [Nat.log2_lt hr0]
    calc (2 * x + 1) * 2 ^ (w - 1 - n)
        < (2 * x + 2) * 2 ^ (w - 1 - n) :=
          Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
      _ ≤ (2 * 2 ^ (l + 1)) * 2 ^ (w - 1 - n) :=
          Nat.mul_le_mul_right _ (by clear hr0; omega)
      _ = 2 ^ (w - n + l + 1) := by
          rw [Nat.mul_comm 2 (2 ^ (l + 1)), ← Nat.pow_succ, ← Nat.pow_add]
          congr 1; clear hpow_le hpow_lt hr0; omega
  · rw [Nat.le_log2 hr0]
    have hp : 2 ^ (w - n + l) = (2 * 2 ^ l) * 2 ^ (w - 1 - n) := by
      rw [Nat.mul_comm 2 (2 ^ l), ← Nat.pow_succ, ← Nat.pow_add]
      congr 1; clear hpow_le hpow_lt hr0; omega
    rw [hp]
    exact Nat.mul_le_mul_right _ (Nat.le_succ_of_le (Nat.mul_le_mul_left 2 hpow_le))

theorem opWp_ctz_widened {n w : Nat} (hn : 0 < n) (hnw : n < w) (a : BitVec n) :
    ((BitVec.setWidth w a ||| BitVec.ofNat w (2 ^ n)).reverse).clz = BitVec.setWidth w
      a.reverse.clz := by
  have hnn2 : n < 2 ^ n := Nat.lt_two_pow_self
  have hpnw : 2 ^ n < 2 ^ w := Nat.pow_lt_pow_right (by decide) hnw
  let r' : BitVec w := (BitVec.setWidth w a ||| BitVec.ofNat w (2 ^ n)).reverse
  have hr'_eq : r' = (BitVec.setWidth w (a.reverse ++ 1#1)) <<< (w - 1 - n) :=
    ctz_reverse_eq hn hnw a
  have hr'_ne : r' ≠ 0 := by
    intro h0
    have hbit := congrArg (fun z : BitVec w => z.getLsbD (w - 1 - n)) h0
    rw [hr'_eq, BitVec.getLsbD_shiftLeft] at hbit
    have hwn : w - 1 - n < w := by clear hnn2 hpnw r' hr'_eq h0 hbit a; omega
    have h0w : 0 < w := Nat.lt_trans hn hnw
    simp only [BitVec.getLsbD_setWidth, Nat.lt_irrefl _, decide_eq_true hwn,
      Bool.true_and, Nat.sub_self, decide_eq_true h0w, BitVec.getLsbD_append] at hbit
    simp at hbit
  have hrev_toNat : r'.toNat = (2 * a.reverse.toNat + 1) * 2 ^ (w - 1 - n) := by
    rw [hr'_eq]
    have happ_lt : (a.reverse ++ 1#1).toNat < 2 ^ (n + 1) := (a.reverse ++ 1#1).isLt
    have h2n1 : 2 ^ (n + 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hnw
    have hsw : (BitVec.setWidth w (a.reverse ++ 1#1)).toNat = (a.reverse ++ 1#1).toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le happ_lt h2n1)]
    have hprod_lt : (a.reverse ++ 1#1).toNat * 2 ^ (w - 1 - n) < 2 ^ w := by
      have hp1 : 2 ^ (n + 1) * 2 ^ (w - 1 - n) = 2 ^ w := by
        rw [← Nat.pow_add, show n + 1 + (w - 1 - n) = w by
          clear hnn2 hpnw r' hr'_eq hr'_ne happ_lt h2n1 hsw a; omega]
      calc (a.reverse ++ 1#1).toNat * 2 ^ (w - 1 - n)
          < 2 ^ (n + 1) * 2 ^ (w - 1 - n) :=
            Nat.mul_lt_mul_of_pos_right happ_lt (Nat.two_pow_pos _)
        _ = 2 ^ w := hp1
    have hshift : (BitVec.setWidth w (a.reverse ++ 1#1) <<< (w - 1 - n)).toNat =
        (a.reverse ++ 1#1).toNat * 2 ^ (w - 1 - n) := by
      rw [BitVec.toNat_shiftLeft, hsw, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hprod_lt]
    have happ_val : (a.reverse ++ 1#1).toNat = 2 * a.reverse.toNat + 1 := by
      rw [BitVec.toNat_append]
      change (a.reverse.toNat <<< 1 ||| 1) = 2 * a.reverse.toNat + 1
      rw [Nat.shiftLeft_eq, Nat.pow_one]
      exact mul2_or_one a.reverse.toNat
    rw [hshift, happ_val]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_clz, BitVec.toNat_clz]
  change (if r' = 0 then w else w - (r'.toNat.log2 + 1)) = _
  rw [ite_eq_right (fun h => absurd h hr'_ne)]
  by_cases ha0 : a.reverse = 0
  · simp only [ha0, ↓reduceIte]
    have hrev_0 : (0 : BitVec n).toNat = 0 := rfl
    rw [ha0] at hrev_toNat
    simp only [hrev_0, Nat.mul_zero, Nat.zero_add, Nat.one_mul] at hrev_toNat
    have hlog : r'.toNat.log2 = w - 1 - n := by rw [hrev_toNat, Nat.log2_two_pow]
    have hsub : w - (w - 1 - n + 1) = n := by
      clear hnn2 hpnw r' hr'_eq hr'_ne hrev_toNat ha0 hlog a; omega
    rw [hlog, hsub, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hnn2 (Nat.le_of_lt hpnw))]
  · simp only [ha0, ↓reduceIte]
    have ha0nat : a.reverse.toNat ≠ 0 := fun h => ha0 (BitVec.eq_of_toNat_eq h)
    have hl_lt : a.reverse.toNat.log2 < n := (Nat.log2_lt ha0nat).mpr a.reverse.isLt
    have hlog_eq : r'.toNat.log2 = w - n + a.reverse.toNat.log2 := by
      rw [hrev_toNat]; exact ctz_shifted_log2 hnw ha0nat
    have hsub : w - (w - n + a.reverse.toNat.log2 + 1) = n - (a.reverse.toNat.log2 + 1) := by
      generalize a.reverse.toNat.log2 = l at hl_lt ⊢
      clear hnn2 hpnw r' hr'_eq hr'_ne hrev_toNat ha0 ha0nat hlog_eq a; omega
    rw [hlog_eq, hsub,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hnn2) hpnw)]

theorem opWp_popcnt_widened {n w : Nat} (hnw : n ≤ w) (a : BitVec n) :
    (BitVec.setWidth w a).cpop = BitVec.setWidth w a.cpop := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_cpop, BitVec.toNat_setWidth, BitVec.toNat_cpop]
  have hrec_eq : ∀ k acc, k ≤ n →
      (BitVec.setWidth w a).cpopNatRec k acc = a.cpopNatRec k acc := by
    intro k
    induction k with
    | zero => intro acc _; rfl
    | succ k' ih =>
      intro acc hk
      change (BitVec.setWidth w a).cpopNatRec k' (acc + ((BitVec.setWidth w a).getLsbD k').toNat) =
        a.cpopNatRec k' (acc + (a.getLsbD k').toNat)
      rw [BitVec.getLsbD_setWidth, decide_eq_true (Nat.lt_of_lt_of_le hk hnw), Bool.true_and,
        ih _ (Nat.le_of_lt hk)]
  have hrec_hi : ∀ k acc, n ≤ k → k ≤ w →
      (BitVec.setWidth w a).cpopNatRec k acc = (BitVec.setWidth w a).cpopNatRec n acc := by
    intro k
    induction k with
    | zero => intro acc hn0 _; simp [Nat.le_zero.mp hn0]
    | succ k' ih =>
      intro acc hnk hkw
      by_cases hne : n = k' + 1
      · subst hne; rfl
      · have hle : n ≤ k' := by omega
        change (BitVec.setWidth w a).cpopNatRec k' (acc + ((BitVec.setWidth w a).getLsbD k').toNat)
          = _
        have hzero : (BitVec.setWidth w a).getLsbD k' = false := by
          rw [BitVec.getLsbD_setWidth, Bool.and_eq_false_iff]
          right; exact BitVec.getLsbD_of_ge a k' hle
        rw [hzero]; exact ih acc hle (Nat.le_of_lt hkw)
  have hrec_le : ∀ k acc, a.cpopNatRec k acc ≤ acc + k := by
    intro k; induction k with
    | zero => intro acc; simp [BitVec.cpopNatRec]
    | succ k' ih =>
      intro acc
      change a.cpopNatRec k' (acc + (a.getLsbD k').toNat) ≤ acc + (k' + 1)
      have := ih (acc + (a.getLsbD k').toNat)
      have h1 : (a.getLsbD k').toNat ≤ 1 := by cases a.getLsbD k' <;> simp
      omega
  rw [hrec_hi w 0 hnw (Nat.le_refl w), hrec_eq n 0 (Nat.le_refl n)]
  have hle : a.cpopNatRec n 0 ≤ n := by simpa using hrec_le n 0
  by_cases hn0 : n = 0
  · subst hn0; simp [BitVec.cpopNatRec]
  · have hn2 : n < 2 ^ n := Nat.lt_two_pow_self
    have hp : 2 ^ n ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hnw
    exact (Nat.mod_eq_of_lt (by omega)).symm

theorem opWp_signExtend_toInt {n w : Nat} (hnw : n ≤ w) (a : BitVec n) :
    (BitVec.signExtend w a).toInt = a.toInt := by
  rw [BitVec.toInt_signExtend, Nat.min_eq_right hnw, ← BitVec.toInt_ofInt (n := n) a.toInt,
    BitVec.ofInt_toInt]

private theorem opWp_ofInt_toInt_eq_setWidth {n w : Nat} (hnw : n ≤ w) (x : BitVec w) :
    BitVec.ofInt n x.toInt = BitVec.setWidth n x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_setWidth, BitVec.toInt_eq_toNat_cond]
  have hdvd : ((2 ^ n : Nat) : Int) ∣ ((2 ^ w : Nat) : Int) :=
    Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 2 hnw)
  split
  · rw [← Int.natCast_emod, Int.toNat_natCast]
  · have hmod : ((x.toNat : Int) - ((2 ^ w : Nat) : Int)) % ((2 ^ n : Nat) : Int) =
        (x.toNat : Int) % ((2 ^ n : Nat) : Int) := by
      rw [Int.sub_emod, Int.emod_eq_zero_of_dvd hdvd, Int.sub_zero, Int.emod_emod]
    rw [hmod, ← Int.natCast_emod, Int.toNat_natCast]

private theorem opWp_ofInt_bmod_eq {n w : Nat} (hnw : n ≤ w) (k : Int) :
    BitVec.ofInt n (k.bmod (2 ^ w)) = BitVec.ofInt n k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  have hdvd : ((2 ^ n : Nat) : Int) ∣ ((2 ^ w : Nat) : Int) :=
    Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 2 hnw)
  have hmod : (k.bmod (2 ^ w)) % ((2 ^ n : Nat) : Int) = k % ((2 ^ n : Nat) : Int) := by
    unfold Int.bmod; dsimp only
    split
    · exact Int.emod_emod_of_dvd k hdvd
    · rw [Int.sub_emod, Int.emod_eq_zero_of_dvd hdvd, Int.sub_zero, Int.emod_emod,
        Int.emod_emod_of_dvd k hdvd]
  rw [hmod]

theorem opWp_sdiv_widened {n w : Nat} (hnw : n ≤ w) (a b : BitVec n) :
    BitVec.setWidth n (BitVec.sdiv (BitVec.signExtend w a) (BitVec.signExtend w b)) = BitVec.sdiv a
      b := by
  rw [← opWp_ofInt_toInt_eq_setWidth hnw, BitVec.toInt_sdiv,
    opWp_signExtend_toInt hnw a, opWp_signExtend_toInt hnw b,
    opWp_ofInt_bmod_eq hnw, ← opWp_ofInt_bmod_eq (n := n) (w := n) (Nat.le_refl n),
    ← BitVec.toInt_sdiv, BitVec.ofInt_toInt]

theorem opWp_srem_widened {n w : Nat} (hnw : n ≤ w) (a b : BitVec n) :
    BitVec.setWidth n (BitVec.srem (BitVec.signExtend w a) (BitVec.signExtend w b)) = BitVec.srem a
      b := by
  rw [← opWp_ofInt_toInt_eq_setWidth hnw, BitVec.toInt_srem,
    opWp_signExtend_toInt hnw a, opWp_signExtend_toInt hnw b,
    ← BitVec.toInt_srem, BitVec.ofInt_toInt]

theorem opWp_sdivDefined_widened {n w : Nat} (hn : 0 < n) (hnw : n < w)
    {a b : BitVec n} (hb : b ≠ 0) :
    sdivDefined (BitVec.signExtend w a) (BitVec.signExtend w b) = true := by
  unfold sdivDefined
  simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true']
  have hsbn : (BitVec.signExtend w b).toInt = b.toInt := opWp_signExtend_toInt (Nat.le_of_lt hnw) b
  have hbint : b.toInt ≠ 0 := by
    intro h
    apply hb
    have := congrArg (BitVec.ofInt n) h
    simpa [BitVec.ofInt_toInt] using this
  have hsbne : BitVec.signExtend w b ≠ 0 := fun h =>
    hbint (by rw [← hsbn, h]; exact BitVec.toInt_zero)
  refine ⟨hsbne, ?_⟩
  rw [Bool.eq_false_iff]
  intro hboth
  simp only [Bool.and_eq_true, beq_iff_eq] at hboth
  have hsaint : (BitVec.signExtend w a).toInt = (BitVec.intMin w).toInt := by
    rw [hboth.1]
  rw [opWp_signExtend_toInt (Nat.le_of_lt hnw) a, BitVec.toInt_intMin] at hsaint
  have hlt := @BitVec.le_toInt n a
  have hnw2 : w < 2 ^ w := Nat.lt_two_pow_self
  have hpw : 2 ^ (w - 1) < 2 ^ w := Nat.pow_lt_pow_right (by omega) (by omega)
  have hpn : 2 ^ (n - 1) < 2 ^ (w - 1) := Nat.pow_lt_pow_right (by omega) (by omega)
  rw [Nat.mod_eq_of_lt hpw] at hsaint
  rw [show (2 ^ (n - 1) : Int) = ((2 ^ (n - 1) : Nat) : Int) from (Int.natCast_pow 2 (n - 1)).symm]
    at hlt
  omega

theorem opWp_addc_widened {n w : Nat} (hn : 0 < n) (hnw : n < w) (a b : BitVec n) (c : Bool) :
    let sw := BitVec.setWidth w a + BitVec.setWidth w b + BitVec.ofNat w c.toNat
    BitVec.setWidth n sw = a + b + BitVec.ofNat n c.toNat ∧
    BitVec.ule (1#w <<< n) sw = decide (2 ^ n ≤ a.toNat + b.toNat + c.toNat) := by
  have hp1 : 2 ^ (n + 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hnw
  have hpn : 2 ^ n < 2 ^ w := Nat.pow_lt_pow_right (by omega) hnw
  have hac : a.toNat < 2 ^ n := a.isLt
  have hbc : b.toNat < 2 ^ n := b.isLt
  have hcc : c.toNat ≤ 1 := by cases c <;> simp
  have hab_lt : a.toNat + b.toNat < 2 ^ w := by omega
  have hsum_lt : a.toNat + b.toNat + c.toNat < 2 ^ w := by
    have : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    omega
  have hsa : (BitVec.setWidth w a).toNat = a.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans hac hpn)]
  have hsb : (BitVec.setWidth w b).toNat = b.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans hbc hpn)]
  have hsc : (BitVec.ofNat w c.toNat).toNat = c.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsw_toNat : (BitVec.setWidth w a + BitVec.setWidth w b + BitVec.ofNat w c.toNat).toNat =
      a.toNat + b.toNat + c.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add, hsa, hsb, hsc,
      Nat.mod_eq_of_lt hab_lt, Nat.mod_eq_of_lt hsum_lt]
  refine ⟨?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, hsw_toNat, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
    have hcmod : c.toNat % 2 ^ n = c.toNat := Nat.mod_eq_of_lt (by
      have : 1 < 2 ^ n := Nat.one_lt_pow (Nat.ne_of_gt hn) (by omega)
      omega)
    rw [hcmod, Nat.mod_add_mod]
  · change decide
      ((1#w <<< n).toNat ≤
      (BitVec.setWidth w a + BitVec.setWidth w b + BitVec.ofNat w c.toNat).toNat) = _
    rw [hsw_toNat, BitVec.toNat_shiftLeft, show (1#w).toNat = 1 by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)],
      Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hpn]

theorem opWp_subb_widened {n w : Nat} (hn : 0 < n) (hnw : n < w) (a b : BitVec n) (c : Bool) :
    let dw := BitVec.setWidth w a - BitVec.setWidth w b - BitVec.ofNat w c.toNat
    BitVec.setWidth n dw = a - b - BitVec.ofNat n c.toNat ∧
    decide ((BitVec.setWidth w a).toNat < (BitVec.setWidth w b).toNat + c.toNat) =
      decide (a.toNat < b.toNat + c.toNat) := by
  have hpn : 2 ^ n < 2 ^ w := Nat.pow_lt_pow_right (by omega) hnw
  have hsa : (BitVec.setWidth w a).toNat = a.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans a.isLt hpn)]
  have hsb : (BitVec.setWidth w b).toNat = b.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans b.isLt hpn)]
  refine ⟨?_, by rw [hsa, hsb]⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_sub, hsa, hsb,
    BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hcc : c.toNat ≤ 1 := by cases c <;> simp
  have hc_w : c.toNat % 2 ^ w = c.toNat := Nat.mod_eq_of_lt (by omega)
  have hc_n : c.toNat % 2 ^ n = c.toNat := Nat.mod_eq_of_lt (by
    have : 1 < 2 ^ n := Nat.one_lt_pow (Nat.ne_of_gt hn) (by omega)
    omega)
  rw [hc_w, hc_n]
  have hdvd : 2 ^ n ∣ 2 ^ w := Nat.pow_dvd_pow 2 (Nat.le_of_lt hnw)
  rw [Nat.mod_mod_of_dvd _ hdvd]
  have hmod1 : (2 ^ w - c.toNat + (2 ^ w - b.toNat + a.toNat) % 2 ^ w) % 2 ^ n =
      (2 ^ w - c.toNat + (2 ^ w - b.toNat + a.toNat)) % 2 ^ n := by
    rw [Nat.add_mod, Nat.mod_mod_of_dvd _ hdvd, ← Nat.add_mod]
  rw [hmod1]
  have h1 : 2 ^ w - c.toNat + (2 ^ w - b.toNat + a.toNat) =
      (2 ^ w - 2 ^ n) + (2 ^ w - 2 ^ n) + (2 ^ n - c.toNat + (2 ^ n - b.toNat + a.toNat)) := by
    have ha := a.isLt; have hb := b.isLt
    generalize a.toNat = an at ha ⊢; generalize b.toNat = bn at hb ⊢
    generalize c.toNat = cn at hcc ⊢
    clear hsa hsb hc_w hc_n hdvd hmod1 a b c
    omega
  rw [h1]
  rcases hdvd with ⟨k, hk⟩
  have hk0 : 0 < k := by
    rcases k with _ | k'
    · simp at hk
    · exact Nat.succ_pos k'
  have hsub_eq : 2 ^ w - 2 ^ n = 2 ^ n * (k - 1) := by
    rw [hk, Nat.mul_sub_left_distrib, Nat.mul_one]
  rw [hsub_eq, ← Nat.mul_add, Nat.mul_add_mod]
  conv => rhs; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem opWp_umulw_widened {n w : Nat} (_hn : 0 < n) (hnw : n < w) (a b : BitVec n) :
    let loW := BitVec.setWidth w a * BitVec.setWidth w b
    let hiW := BitVec.ofNat w ((BitVec.setWidth w a).toNat * (BitVec.setWidth w b).toNat / 2 ^ w)
    BitVec.setWidth n loW = a * b ∧
    BitVec.setWidth n ((loW >>> n) ||| (hiW <<< (w - n))) =
      BitVec.ofNat n (a.toNat * b.toNat / 2 ^ n) := by
  have hpn : 2 ^ n < 2 ^ w := Nat.pow_lt_pow_right (by omega) hnw
  have hsa : (BitVec.setWidth w a).toNat = a.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans a.isLt hpn)]
  have hsb : (BitVec.setWidth w b).toNat = b.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans b.isLt hpn)]
  let P := a.toNat * b.toNat
  have hP_lt_2n : P < 2 ^ (n + n) := by
    have : 2 ^ (n + n) = 2 ^ n * 2 ^ n := Nat.pow_add 2 n n
    rw [this]; exact Nat.mul_lt_mul'' a.isLt b.isLt
  have hP_lt_2w : P < 2 ^ (w + w) :=
    Nat.lt_of_lt_of_le hP_lt_2n (Nat.pow_le_pow_right (by omega) (by omega))
  refine ⟨?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_mul, hsa, hsb, BitVec.toNat_mul]
    exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_of_lt hnw))
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and,
      BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
    have hlo_eq : BitVec.setWidth w a * BitVec.setWidth w b = BitVec.ofNat w P := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, hsa, hsb, BitVec.toNat_ofNat]
    have hhi_eq :
      BitVec.ofNat w ((BitVec.setWidth w a).toNat * (BitVec.setWidth w b).toNat / 2 ^ w) =
        BitVec.ofNat w (P / 2 ^ w) := by
      rw [hsa, hsb]
    rw [hlo_eq, hhi_eq]
    have hlo_bit : ∀ j, j < w → (BitVec.ofNat w P).getLsbD j = P.testBit j := by
      intro j hj; rw [BitVec.getLsbD_ofNat, decide_eq_true hj, Bool.true_and]
    have hhi_bit : ∀ j, j < w → (BitVec.ofNat w (P / 2 ^ w)).getLsbD j = P.testBit (w + j) := by
      intro j hj
      rw [BitVec.getLsbD_ofNat, decide_eq_true hj, Bool.true_and,
        ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm w j]
    have hrhs_bit : (BitVec.ofNat n (a.toNat * b.toNat / 2 ^ n)).getLsbD i = P.testBit (n + i) := by
      rw [BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and,
        ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm n i]
    rw [hrhs_bit]
    by_cases hiw : i < w - n
    · have hni : n + i < w := by omega
      have hfalse1 : ¬ (w - n ≤ i) := by omega
      simp [hlo_bit _ hni, hfalse1]
    · have hni_ge : w ≤ n + i := by omega
      have hsub_lt : i - (w - n) < w := by omega
      have hiw_lt : i < w := by omega
      have hl_ge : (BitVec.ofNat w P).getLsbD (n + i) = false :=
        BitVec.getLsbD_of_ge (BitVec.ofNat w P) (n + i) hni_ge
      simp only
        [hl_ge, Bool.false_or, decide_eq_false hiw, Bool.not_false, decide_eq_true hiw_lt,
        Bool.true_and,
        hhi_bit _ hsub_lt]
      have hidx : w + (i - (w - n)) = n + i := by omega
      rw [hidx]

private theorem opWp_ofInt_setWidth {m k : Nat} (hmk : m ≤ k) (z : Int) :
    BitVec.setWidth m (BitVec.ofInt k z) = BitVec.ofInt m z := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  have hdvd : ((2 ^ m : Nat) : Int) ∣ ((2 ^ k : Nat) : Int) :=
    Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 2 hmk)
  have hnonneg1 : (0 : Int) ≤ z % ((2 ^ k : Nat) : Int) :=
    Int.emod_nonneg z (Int.natCast_ne_zero.mpr (Nat.ne_of_gt (Nat.pow_pos (by omega))))
  have hnonneg2 : (0 : Int) ≤ z % ((2 ^ m : Nat) : Int) :=
    Int.emod_nonneg z (Int.natCast_ne_zero.mpr (Nat.ne_of_gt (Nat.pow_pos (by omega))))
  have hmod_int : z % ((2 ^ k : Nat) : Int) % ((2 ^ m : Nat) : Int) = z % ((2 ^ m : Nat) : Int) :=
    Int.emod_emod_of_dvd z hdvd
  have := congrArg Int.toNat hmod_int
  rw [Int.toNat_emod hnonneg1 (Int.natCast_nonneg _)] at this
  exact this

theorem opWp_smulw_widened {n w : Nat} (hn : 0 < n) (hnw : n < w) (a b : BitVec n) :
    let sa := BitVec.signExtend w a
    let sb := BitVec.signExtend w b
    let loW := sa * sb
    let hiW := BitVec.extractLsb' w w (BitVec.ofInt (w + w) (sa.toInt * sb.toInt))
    BitVec.setWidth n loW = a * b ∧
    BitVec.setWidth n ((loW >>> n) ||| (hiW <<< (w - n))) =
      BitVec.extractLsb' n n (BitVec.ofInt (n + n) (a.toInt * b.toInt)) := by
  have hsa : (BitVec.signExtend w a).toInt = a.toInt := opWp_signExtend_toInt (Nat.le_of_lt hnw) a
  have hsb : (BitVec.signExtend w b).toInt = b.toInt := opWp_signExtend_toInt (Nat.le_of_lt hnw) b
  let P : Int := a.toInt * b.toInt
  let vW := BitVec.ofInt (w + w) P
  let vN := BitVec.ofInt (n + n) P
  have hvw_n : BitVec.setWidth (n + n) vW = vN := opWp_ofInt_setWidth (by omega) P
  have hmul_toInt : ∀ (k : Nat) (x y : BitVec k), x * y = BitVec.ofInt k (x.toInt * y.toInt) := by
    intro k x y
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofInt]
    have hkx : x.toInt % ((2 ^ k : Nat) : Int) = (x.toNat : Int) % ((2 ^ k : Nat) : Int) := by
      rw [BitVec.toInt_eq_toNat_cond x]
      split <;> simp
    have hky : y.toInt % ((2 ^ k : Nat) : Int) = (y.toNat : Int) % ((2 ^ k : Nat) : Int) := by
      rw [BitVec.toInt_eq_toNat_cond y]
      split <;> simp
    have hmul_mod : (x.toInt * y.toInt) % ((2 ^ k : Nat) : Int) =
        ((x.toNat * y.toNat : Nat) : Int) % ((2 ^ k : Nat) : Int) := by
      rw [Int.mul_emod, hkx, hky, ← Int.mul_emod, Int.natCast_mul]
    rw [hmul_mod, ← Int.natCast_emod, Int.toNat_natCast]
  have hloW_eq : BitVec.signExtend w a * BitVec.signExtend w b = BitVec.setWidth w vW := by
    rw [hmul_toInt, hsa, hsb, opWp_ofInt_setWidth (by omega) P]
  have hloN_eq : a * b = BitVec.setWidth n vN := by
    rw [hmul_toInt, opWp_ofInt_setWidth (by omega) P]
  dsimp only; rw [hsa, hsb]
  refine ⟨?_, ?_⟩
  · rw [hloW_eq, hloN_eq, BitVec.setWidth_setWidth_of_le _ (Nat.le_of_lt hnw),
      ← hvw_n, BitVec.setWidth_setWidth_of_le _ (by omega)]
  · rw [hloW_eq]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and,
      BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_extractLsb']
    have hni2n : n + i < n + n := by omega
    have hv_bit : vW.getLsbD (n + i) = vN.getLsbD (n + i) := by
      rw [← hvw_n, BitVec.getLsbD_setWidth, decide_eq_true hni2n, Bool.true_and]
    rw [← hv_bit]
    by_cases hiw : i < w - n
    · have hni : n + i < w := by omega
      have hfalse1 : ¬ (w - n ≤ i) := by omega
      simp [hni, hfalse1]
    · have hni_ge : ¬ (n + i < w) := by omega
      have hsub_lt : i - (w - n) < w := by omega
      have hiw_lt : i < w := by omega
      simp only [decide_eq_false hni_ge, Bool.false_and, Bool.false_or,
        decide_eq_false hiw, Bool.not_false, Bool.true_and,
        decide_eq_true hiw_lt, decide_eq_true hsub_lt]
      congr 1; omega

theorem opWp_fptoui_widened {n w : Nat} (_hn : 0 < n) (hnw : n ≤ w)
    {z : Int} (hz0 : 0 ≤ z) (hzn : z < 2 ^ n) :
    BitVec.ofInt w z = BitVec.setWidth w (BitVec.ofInt n z) := by
  rw [show (2 ^ n : Int) = ((2 ^ n : Nat) : Int) from (Int.natCast_pow 2 n).symm] at hzn
  have hp : 2 ^ n ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hnw
  have hzn' : z < ((2 ^ w : Nat) : Int) := by omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  have h1 : z % ((2 ^ w : Nat) : Int) = z := Int.emod_eq_of_lt hz0 hzn'
  have h2 : z % ((2 ^ n : Nat) : Int) = z := Int.emod_eq_of_lt hz0 hzn
  have h3 : z.toNat < 2 ^ w := by omega
  rw [h1, h2, Nat.mod_eq_of_lt h3]

theorem opWp_fptosi_widened {n w : Nat} (hnw : n ≤ w) (z : Int) :
    BitVec.setWidth n (BitVec.ofInt w z) = BitVec.ofInt n z :=
  opWp_ofInt_setWidth hnw z

/-! #### Modular group helpers for `legalOp_wp` -/

theorem op1_wp_eq {a : Ty} {rs : List Ty} (c : OpCode [a] rs) (x : Arg Val a)
  (P : Tup Val rs → Prop) :
    (op1 c x).wp P = c.wp (x.val, ()) P := rfl

theorem op2_wp_eq {a b : Ty} {rs : List Ty} (c : OpCode [a, b] rs) (x : Arg Val a) (y : Arg Val b)
  (P : Tup Val rs → Prop) :
    (op2 c x y).wp P = c.wp (x.val, y.val, ()) P := rfl

theorem op3_wp_eq {a b d : Ty} {rs : List Ty} (c : OpCode [a, b, d] rs) (x : Arg Val a)
  (y : Arg Val b) (z : Arg Val d) (P : Tup Val rs → Prop) :
    (op3 c x y z).wp P = c.wp (x.val, y.val, z.val, ()) P := rfl

theorem legalOp_intBin_wp (target : LegalTarget)
    {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {G : Ctx Val (LVar target Val)} (hG : CGoodWp target G)
    (mkCode : (u : Ty) → OpCode [u, u] [u])
    (f : {n : Nat} → BitVec n → BitVec n → BitVec n)
    (g : Bool → Bool → Bool)
    (hwp : ∀ u x y p, (mkCode u).wp (x, y, ()) p = p (lift2 f g u x y, ()))
    (hsk : ∀ u, opShiftKind (mkCode u) = none)
    (onBool : {V : Ty → Type} → {L : List Ty → Type} → {outRs : List Ty} →
      Arg V Ty.bool → Arg V Ty.bool → (Arg V Ty.bool → Expr V L outRs) → Expr V L outRs)
    (honBool :
      ∀ (a' b' : Arg Val Ty.bool) (a b : Bool) (cont : Arg Val Ty.bool → Expr Val Cont rs)
      (m' : Mem 64),
      a'.val = a → b'.val = b → (∀ r : Arg Val Ty.bool, r.val = g a b → wp Γ Q X (cont r) m') →
      wp Γ Q X (onBool a' b' cont) m')
    (honBits : ∀ n, target.supportsTy (Ty.bits n) = true →
      ∀ (a' b' : Arg Val (Ty.bits (target.widenWidth n))) (a b : BitVec n)
        (cont : Arg Val (Ty.bits (target.widenWidth n)) → Expr Val Cont rs) (m' : Mem 64),
        a'.val = BitVec.setWidth (target.widenWidth n) a →
        b'.val = BitVec.setWidth (target.widenWidth n) b →
        (∀ r : Arg Val (Ty.bits (target.widenWidth n)),
          r.val = BitVec.setWidth (target.widenWidth n) (f a b) → wp Γ Q X (cont r) m') →
        wp Γ Q X (legalBitsArith target n (mkCode (Ty.bits n)) a' b' cont) m')
    {t : Ty} (ht : target.supportsTy t = true)
    {a₁ b₁ : Arg Val t} {a₂ b₂ : Arg (LVar target Val) t}
    (ha : ArgRel G t a₁ a₂) (hb : ArgRel G t b₁ b₂)
    {P : Tup Val [t] → Prop} {k : Tup (LVar target Val) [t] → Expr Val Cont rs} {m : Mem 64}
    (hw : (mkCode t).wp (a₁.val, b₁.val, ()) P)
    (hk : ∀ (r : Tup Val [t]) (lr : Tup (LVar target Val) [t]),
      TRel (fun t x lv => valsTup lv = encodeVal target t x) r lr → P r → wp Γ Q X (k lr) m) :
    wp Γ Q X (
      legalBinTree target mkCode (fun u unif => target.vecIntOpSupported (mkCode u) u unif)
        onBool (fun n x y cont => legalBitsArith target n (mkCode (Ty.bits n)) x y cont)
        (legalFloatBits2 fun w => mkCode (.bits w)) (fun _ _ => false)
        t (legalArg target a₂) (legalArg target b₂) none fun r => k (r, ())) m := by
  rw [hwp] at hw
  refine legalBinTree_wp target mkCode
    (fun u unif => target.vecIntOpSupported (mkCode u) u unif)
    onBool (fun n x y cont => legalBitsArith target n (mkCode (Ty.bits n)) x y cont)
    (legalFloatBits2 fun w => mkCode (.bits w)) (fun _ _ => false)
    (onB := fun a b q => q (g a b)) (onBi := fun _ a b q => q (f a b))
      (onF := fun _ a b q => q (f a b))
    honBool honBits ?_ ?_ (fun u _ _ _ h => by simp [hsk] at h)
    (fun u _ _ _ h => by simp [hsk] at h)
    (fun _ _ _ _ hpq h => hpq _ h) (fun _ _ _ _ _ hpq h => hpq _ h)
      (fun _ _ _ _ _ hpq h => hpq _ h)
    t ht (legalArg target a₂) (legalArg target b₂) none a₁.val b₁.val
    (valsTup_legalArg target hG ha) (valsTup_legalArg target hG hb) (fun _ h => by cases h)
      (fun r => k (r, ())) m
    (opWp_treeRel2_lift2 f g (fun _ a b q => q (f a b)) (fun _ _ _ _ h => h) t _ _ _
      fun fres hfres => hk _ _ (TRel.cons hfres TRel.nil) hw)
  · intro fmt _ a' b' a b cont m' ha' hb' hpre
    exact legalFloatBits2_wp (fun w => mkCode (.bits w)) fmt f
      (fun x y post => by rw [hwp]; dsimp only [lift2]; exact Iff.rfl) a' b' a b ha' hb' hpre
  · intro u _ _ _ _ x y p htr
    rw [hwp]
    exact opWp_lift2_of_treeRel2 f g (fun _ a b q => q (f a b))
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ hpq h => hpq _ h) u x y p htr

theorem legalOp_bitwiseBin_wp (target : LegalTarget)
    {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {G : Ctx Val (LVar target Val)} (hG : CGoodWp target G)
    (mkCode : (u : Ty) → OpCode [u, u] [u])
    (f : {n : Nat} → BitVec n → BitVec n → BitVec n)
    (g : Bool → Bool → Bool)
    (hwp : ∀ u x y p, (mkCode u).wp (x, y, ()) p = p (lift2 f g u x y, ()))
    (hsk : ∀ u, opShiftKind (mkCode u) = none)
    (hcok : ∀ n, match mkCode (Ty.bits n) with
      | OpCode.and (Ty.bits _) => True | OpCode.or (Ty.bits _) => True | OpCode.xor (Ty.bits _) =>
          True
      | _ => False)
    {t : Ty} (ht : target.supportsTy t = true)
    {a₁ b₁ : Arg Val t} {a₂ b₂ : Arg (LVar target Val) t}
    (ha : ArgRel G t a₁ a₂) (hb : ArgRel G t b₁ b₂)
    {P : Tup Val [t] → Prop} {k : Tup (LVar target Val) [t] → Expr Val Cont rs} {m : Mem 64}
    (hw : (mkCode t).wp (a₁.val, b₁.val, ()) P)
    (hk : ∀ (r : Tup Val [t]) (lr : Tup (LVar target Val) [t]),
      TRel (fun t x lv => valsTup lv = encodeVal target t x) r lr → P r → wp Γ Q X (k lr) m) :
    wp Γ Q X (legalBinTree target mkCode (fun u unif => target.vecIntOpSupported (mkCode u) u unif)
      (fun x y cont => Expr.let_ (op2 (mkCode Ty.bool) x y) fun (r, _) => cont (Arg.var r))
      (fun n x y cont => legalBitsArith target n (mkCode (Ty.bits n)) x y cont)
      (legalFloatBit2 target (fun w => mkCode (Ty.bits w)) (fun fmt => mkCode (Ty.float fmt)))
      (fun _ _ => false) t (legalArg target a₂) (legalArg target b₂) none fun r =>
        k (r, ())) m := by
  rw [hwp] at hw
  refine legalBinTree_wp target mkCode
    (fun u unif => target.vecIntOpSupported (mkCode u) u unif)
    (fun x y cont => Expr.let_ (op2 (mkCode Ty.bool) x y) fun (r, _) => cont (Arg.var r))
    (fun n x y cont => legalBitsArith target n (mkCode (Ty.bits n)) x y cont)
    (legalFloatBit2 target (fun w => mkCode (Ty.bits w)) (fun fmt => mkCode (Ty.float fmt)))
    (fun _ _ => false)
    (onB := fun a b q => q (g a b)) (onBi := fun _ a b q => q (f a b))
      (onF := fun _ a b q => q (f a b))
    ?_ ?_ ?_ ?_ (fun u _ _ _ h => by simp [hsk] at h) (fun u _ _ _ h => by simp [hsk] at h)
    (fun _ _ _ _ hpq h => hpq _ h) (fun _ _ _ _ _ hpq h => hpq _ h) (fun _ _ _ _ _ hpq h => hpq _ h)
    t ht (legalArg target a₂) (legalArg target b₂) none a₁.val b₁.val
    (valsTup_legalArg target hG ha) (valsTup_legalArg target hG hb) (fun _ h => by cases h)
      (fun r => k (r, ())) m
    (opWp_treeRel2_lift2 f g (fun _ a b q => q (f a b)) (fun _ _ _ _ h => h) t _ _ _
      fun fres hfres => hk _ _ (TRel.cons hfres TRel.nil) hw)
  · intro a' b' a b cont m' ha' hb' hpre
    rw [wp_let, op2_wp_eq, hwp]; dsimp only [lift2]
    exact hpre _ (by rw [Arg.val_var, ha', hb'])
  · intro n hsn a' b' a b cont m' ha' hb' hpre
    refine legalBitsArith_wp target hsn (mkCode (Ty.bits n)) ?_ a' b' a b ha' hb'
      (by dsimp only [Op.wp, vals]; rw [hwp]; dsimp only [lift2]; exact hpre)
    have h := hcok n
    cases hmc : mkCode (Ty.bits n) <;>
      (rw [hmc] at h; first | exact True.intro | exact (h : False).elim)
  · intro fmt _ a' b' a b cont m' ha' hb' hpre
    exact legalFloatBit2_wp target (fun w => mkCode (Ty.bits w)) (fun fmt => mkCode (Ty.float fmt))
      fmt f (fun x y post => by rw [hwp]; dsimp only [lift2]; exact Iff.rfl)
      (fun x y post => by rw [hwp]; dsimp only [lift2]; exact Iff.rfl)
      a' b' a b ha' hb' hpre
  · intro u _ _ _ _ x y p htr
    rw [hwp]
    exact opWp_lift2_of_treeRel2 f g (fun _ a b q => q (f a b))
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ hpq h => hpq _ h) u x y p htr

theorem legalOp_shiftBin_wp (target : LegalTarget)
    {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {G : Ctx Val (LVar target Val)} (hG : CGoodWp target G)
    (mkCode : (u : Ty) → OpCode [u, u] [u])
    (f : {n : Nat} → BitVec n → BitVec n → BitVec n)
    (hwp : ∀ u x y p, (mkCode u).wp (x, y, ()) p = p (lift2 f (fun x _ => x) u x y, ()))
    (honBits : ∀ n, target.supportsTy (Ty.bits n) = true →
      ∀ (a' b' : Arg Val (Ty.bits (target.widenWidth n))) (a b : BitVec n)
        (cont : Arg Val (Ty.bits (target.widenWidth n)) → Expr Val Cont rs) (m' : Mem 64),
        a'.val = BitVec.setWidth (target.widenWidth n) a →
        b'.val = BitVec.setWidth (target.widenWidth n) b →
        (∀ r : Arg Val (Ty.bits (target.widenWidth n)),
          r.val = BitVec.setWidth (target.widenWidth n) (f a b) → wp Γ Q X (cont r) m') →
        wp Γ Q X (legalBitsArith target n (mkCode (Ty.bits n)) a' b' cont) m')
    (hrotl : ∀ u c w s, opShiftKind (mkCode u) = some true → uniformShiftLeaf? u c = some (w, s) →
      ∀ x : Val u, u.hasFloat = false ∧
        (if (s == 0) = true then x = lift2 f (fun x _ => x) u x c
         else lift2 (fun {n} a b => a.rotateRight (b.toNat % n)) (fun a _ => a) u x
           (splatBits w (BitVec.ofNat w (w - s)) u) = lift2 f (fun x _ => x) u x c))
    (hshl : ∀ u c w s, opShiftKind (mkCode u) = some false → uniformShiftLeaf? u c = some (w, s) →
      ∀ x : Val u, u.hasFloat = false ∧
        (if (s == 0) = true then x = lift2 f (fun x _ => x) u x c
         else lift2 (fun {_n} a b => a &&& b) (fun a b => a && b) u
           (lift2 (fun {n} a b => a.rotateRight (b.toNat % n)) (fun a _ => a) u x
             (splatBits w (BitVec.ofNat w (w - s)) u))
           (splatBits w (BitVec.allOnes w <<< s) u) = lift2 f (fun x _ => x) u x c))
    {isUnif : (u : Ty) → Arg (LVar target Val) u → Bool}
    {t : Ty} (ht : target.supportsTy t = true)
    {a₁ b₁ : Arg Val t} {a₂ b₂ : Arg (LVar target Val) t}
    (ha : ArgRel G t a₁ a₂) (hb : ArgRel G t b₁ b₂)
    {P : Tup Val [t] → Prop} {k : Tup (LVar target Val) [t] → Expr Val Cont rs} {m : Mem 64}
    (hw : (mkCode t).wp (a₁.val, b₁.val, ()) P)
    (hk : ∀ (r : Tup Val [t]) (lr : Tup (LVar target Val) [t]),
      TRel (fun t x lv => valsTup lv = encodeVal target t x) r lr → P r → wp Γ Q X (k lr) m) :
    wp Γ Q X (
      legalBinTree target mkCode (fun u unif => target.vecIntOpSupported (mkCode u) u unif)
        (fun x _ cont => cont x)
          (fun n x y cont => legalBitsArith target n (mkCode (Ty.bits n)) x y cont)
        (legalFloatBits2 fun w => mkCode (.bits w))
        isUnif
        t (legalArg target a₂) (legalArg target b₂) (some b₂) fun r => k (r, ())) m := by
  rw [hwp] at hw
  refine legalBinTree_wp target mkCode
    (fun u unif => target.vecIntOpSupported (mkCode u) u unif)
    (fun x _ cont => cont x)
      (fun n x y cont => legalBitsArith target n (mkCode (Ty.bits n)) x y cont)
    (legalFloatBits2 fun w => mkCode (.bits w))
    isUnif
    (onB := fun a _ q => q a) (onBi := fun _ a b q => q (f a b))
      (onF := fun _ a b q => q (f a b))
    ?_ honBits ?_
    ?_ ?_ ?_
    (fun _ _ _ _ hpq h => hpq _ h) (fun _ _ _ _ _ hpq h => hpq _ h)
      (fun _ _ _ _ _ hpq h => hpq _ h)
    t ht (legalArg target a₂) (legalArg target b₂) (some b₂) a₁.val b₁.val
    (valsTup_legalArg target hG ha) (valsTup_legalArg target hG hb)
    (fun c hc => by
      have hb2 : b₂ = Arg.imm c := Option.some.inj hc
      subst hb2
      cases hb
      rfl)
    (fun r => k (r, ())) m
    (opWp_treeRel2_lift2 f (fun x _ => x) (fun _ a b q => q (f a b)) (fun _ _ _ _ h => h) t _ _ _
      fun fres hfres => hk _ _ (TRel.cons hfres TRel.nil) hw)
  · intro a' _ a _ cont m' ha' _ hpre; exact hpre a' ha'
  · intro fmt _ a' b' a b cont m' ha' hb' hpre
    exact legalFloatBits2_wp (fun w => mkCode (.bits w)) fmt f
      (fun x y post => by rw [hwp]; dsimp only [lift2]; exact Iff.rfl) a' b' a b ha' hb' hpre
  · intro u _ _ _ _ x y p htr
    rw [hwp]
    exact opWp_lift2_of_treeRel2 f (fun x _ => x) (fun _ a b q => q (f a b))
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ hpq h => hpq _ h) u x y p htr
  · intro u c w s hsk hunif _ x p htr
    have hp := opWp_lift2_of_treeRel2 f (fun x _ => x) (fun _ a b q => q (f a b))
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ hpq h => hpq _ h) u x c p htr
    have hrot := hrotl u c w s hsk hunif x
    by_cases hs0 : (s == 0) = true
    · simp only [hs0, ↓reduceIte] at hrot ⊢; rw [hrot.2]; exact hp
    · simp only [hs0, Bool.false_eq_true, ↓reduceIte] at hrot ⊢
      rw [OpCode.wp_rotr, hrot.2]; exact hp
  · intro u c w s hsk hunif _ x p htr
    have hp := opWp_lift2_of_treeRel2 f (fun x _ => x) (fun _ a b q => q (f a b))
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ hpq h => hpq _ h) u x c p htr
    have hsh := hshl u c w s hsk hunif x
    by_cases hs0 : (s == 0) = true
    · simp only [hs0, ↓reduceIte] at hsh ⊢; rw [hsh.2]; exact hp
    · simp only [hs0, Bool.false_eq_true, ↓reduceIte] at hsh ⊢
      rw [OpCode.wp_rotr, OpCode.wp_and, hsh.2]; exact hp

theorem legalOp_floatBin_wp (target : LegalTarget)
    {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {G : Ctx Val (LVar target Val)} (hG : CGoodWp target G)
    (mkCode : (u : Ty) → OpCode [u, u] [u])
    (op : Float.Model.Format → Float.Model.UnpackedFloat → Float.Model.UnpackedFloat →
      Float.Model.UnpackedFloat)
    (hwp : ∀ u x y p, (mkCode u).wp (x, y, ()) p = liftFloatRel2 op u x y fun r => p (r, ()))
    (hsk : ∀ u, opShiftKind (mkCode u) = none)
    {t : Ty} (ht : target.supportsTy t = true)
    {a₁ b₁ : Arg Val t} {a₂ b₂ : Arg (LVar target Val) t}
    (ha : ArgRel G t a₁ a₂) (hb : ArgRel G t b₁ b₂)
    {P : Tup Val [t] → Prop} {k : Tup (LVar target Val) [t] → Expr Val Cont rs} {m : Mem 64}
    (hw : (mkCode t).wp (a₁.val, b₁.val, ()) P)
    (hk : ∀ (r : Tup Val [t]) (lr : Tup (LVar target Val) [t]),
      TRel (fun t x lv => valsTup lv = encodeVal target t x) r lr → P r → wp Γ Q X (k lr) m) :
    wp Γ Q X (
      legalBinTree target mkCode (fun u _ => target.vecFloatOpSupported (mkCode u) u)
        (fun x _ cont => cont x) (fun _ x _ cont => cont x)
        (fun fmt x y cont => Expr.let_ (op2 (mkCode (Ty.float fmt)) x y) fun (r, _) =>
          cont (Arg.var r))
        (fun _ _ => false) t (legalArg target a₂) (legalArg target b₂) none fun r =>
          k (r, ())) m := by
  rw [hwp] at hw
  refine legalBinTree_wp target mkCode
    (fun u _ => target.vecFloatOpSupported (mkCode u) u)
    (fun x _ cont => cont x) (fun _ x _ cont => cont x)
    (fun fmt x y cont => Expr.let_ (op2 (mkCode (Ty.float fmt)) x y) fun (r, _) =>
      cont (Arg.var r))
    (fun _ _ => false)
    (onB := fun a _ q => q a) (onBi := fun _ a _ q => q a)
    (onF := fun fmt a b q =>
      floatResultWp fmt (op fmt.format (unpackFloat fmt a) (unpackFloat fmt b)) q)
    (fun a' _ _ _ _ _ ha' _ hpre => hpre a' ha')
    (fun _ _ a' _ _ _ _ _ ha' _ hpre => hpre a' ha')
    ?_ ?_ (fun u _ _ _ h => by simp [hsk] at h) (fun u _ _ _ h => by simp [hsk] at h)
    (fun _ _ _ _ hpq h => hpq _ h) (fun _ _ _ _ _ hpq h => hpq _ h)
    (fun fmt _ _ _ _ hpq h => opWp_floatResultWp_mono fmt _ hpq h)
    t ht (legalArg target a₂) (legalArg target b₂) none a₁.val b₁.val
    (valsTup_legalArg target hG ha) (valsTup_legalArg target hG hb) (fun _ h => by cases h)
      (fun r => k (r, ())) m ?_
  · intro fmt _ a' b' a b cont m' ha' hb' hpre
    rw [wp_let, op2_wp_eq, hwp]
    change floatResultWp fmt (op fmt.format (unpackFloat fmt a'.val) (unpackFloat fmt b'.val))
      (fun r => wp Γ Q X (cont (Arg.var r)) m')
    rw [ha', hb']
    exact opWp_floatResultWp_mono fmt _ (fun res hres => hres (Arg.var res) rfl) hpre
  · intro u _ _ _ _ x y p htr
    rw [hwp]
    exact opWp_float2_of_treeRel2 op u x y p htr
  · exact opWp_treeRel2_float2 op t a₁.val b₁.val _
      (opWp_liftFloatRel2_mono op t a₁.val b₁.val (fun r hr => fun fres hfres =>
        hk _ _ (TRel.cons hfres TRel.nil) hr) hw)

theorem op1_setWidth_self {op : {k : Nat} → BitVec k → BitVec k} {n w : Nat}
    (h : n = w) {a' : BitVec w} {a : BitVec n} (ha : a' = BitVec.setWidth w a) :
    op a' = BitVec.setWidth w (op a) := by
  subst h; rw [ha, BitVec.setWidth_eq, BitVec.setWidth_eq]

theorem op2_setWidth_self {op : {k : Nat} → BitVec k → BitVec k → BitVec k} {n w : Nat}
    (h : n = w) {a' b' : BitVec w} {a b : BitVec n}
    (ha : a' = BitVec.setWidth w a) (hb : b' = BitVec.setWidth w b) :
    op a' b' = BitVec.setWidth w (op a b) := by
  subst h; rw [ha, hb, BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.setWidth_eq]

theorem op3_setWidth_self {op : {k : Nat} → BitVec k → BitVec k → BitVec k → BitVec k} {n w : Nat}
    (h : n = w) {a' b' c' : BitVec w} {a b c : BitVec n}
    (ha : a' = BitVec.setWidth w a) (hb : b' = BitVec.setWidth w b) (hc : c' = BitVec.setWidth w c)
      :
    op a' b' c' = BitVec.setWidth w (op a b c) := by
  subst h; rw
    [ha, hb, hc, BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.setWidth_eq]

theorem op2_pred_self {P : {k : Nat} → BitVec k → BitVec k → Prop} {n w : Nat}
    (h : n = w) {a' b' : BitVec w} {a b : BitVec n}
    (ha : a' = BitVec.setWidth w a) (hb : b' = BitVec.setWidth w b) :
    P a b → P a' b' := by
  subst h; rw [ha, hb, BitVec.setWidth_eq, BitVec.setWidth_eq]; exact id

theorem opWp_words64_two (ws : List (Arg Val i64)) (v : BitVec 128)
    (hbits : ∀ i < 128, words64GetLsb ws i = v.getLsbD i) (hlen : ws.length = 2) :
    (ws.getD 0 (Arg.imm 0#64)).val = BitVec.extractLsb' 0 64 v ∧
    (ws.getD 1 (Arg.imm 0#64)).val = BitVec.extractLsb' 64 64 v := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | _⟩⟩ <;> simp at hlen
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · rw [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and, Nat.zero_add,
      ← hbits i (by omega)]
    dsimp only [words64GetLsb]; simp only [Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
  · rw [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and, ← hbits (64 + i) (by omega)]
    dsimp only [words64GetLsb]
    simp only [show (64 + i) / 64 = 1 by omega, show (64 + i) % 64 = i by omega]

theorem dite_true_wp {α : Sort _} {P : α → Prop} {c : Prop} [Decidable c]
    {t : c → α} {e : ¬ c → α} (hc : c) (ht : P (t hc)) : P (dite c t e) := by
  rw [dite_eq_left hc]; exact ht

theorem dite_false_wp {α : Sort _} {P : α → Prop} {c : Prop} [Decidable c]
    {t : c → α} {e : ¬ c → α} (hc : ¬ c) (he : P (e hc)) : P (dite c t e) := by
  rw [dite_eq_right hc]; exact he

@[expose] def isNatTy (target : LegalTarget) : Ty → Bool
  | .bits n => target.isLegalTy (.bits n) && (target.widenWidth n == n)
  | t => target.isLegalTy t


end LegalWp

end LeanQbe.T
