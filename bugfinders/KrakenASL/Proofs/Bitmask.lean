module

public import KrakenASL.Proofs.Eval

/-! # `DecodeBitMasks` in closed form

The spec decodes a logical immediate's fields `N`, `immr`, `imms` with `DecodeBitMasks`. This file
proves that, on fields the encoder emits (`bitmaskImm` gives a value), it returns that value
(`dbm_run`), from closed forms of the library functions it calls: `Ones`, `ZeroExtend`, `ROR`,
`Replicate` (generically), and `HighestSetBitNZ` on 7 bits (case by case). -/

@[expose] public section

open Kraken.AArch64

namespace KrakenASL.Proofs.Bitmask

open KrakenASL KrakenASL.Spec KrakenASL.Asl KrakenASL.Proofs

theorem heq_lsb {n m : Nat} {a : BitVec n} {b : BitVec m} (h : n = m)
    (hv : ∀ i, a.getLsbD i = b.getLsbD i) : a ≍ b := by
  subst h; exact heq_of_eq (BitVec.eq_of_getLsbD_eq (fun i _ => hv i))

theorem Ones_run (σ : St) (n : Int) (h : 0 ≤ n) :
    («Ones-1» n).run σ = .ok (⟨n.toNat, BitVec.allOnes n.toNat⟩, σ) := by
  simp [«Ones-1», «Zeros-1», Asl.Int.slice, h, Bits.not]

theorem ROR_run (σ : St) (N : Nat) (x : BitVec N) (r : Nat) (hr : r < N) :
    (ROR N ⟨N, x⟩ r).run σ = .ok (⟨N, x.rotateRight r⟩, σ) := by
  have h0 : (N : Int) ≠ 0 := by omega
  have he : (r : Int).emod N = r := Int.emod_eq_of_lt (by omega) (by omega)
  have hN : N ≠ 0 := by omega
  simp [ROR, Asl.assert, Asl.mod, Asl.checkInt, Bits.slice, Bits.concat, he, hN,
    show 0 < N by omega,
    show 0 ≤ -(r : Int) + N ∧ (r : Int) + (-(r : Int) + N) ≤ N by omega, show (r : Int) ≤ N - 1 by omega, show (r : Int) ≤ N by omega]
  refine ⟨by omega, heq_lsb (by omega) (fun i => ?_)⟩
  simp [BitVec.getLsbD_append, BitVec.getLsbD_rotateRight, Nat.mod_eq_of_lt hr]
  have e1 : (-(r : Int) + N).toNat = N - r := by omega
  rw [e1]
  by_cases h1 : i < N - r
  · simp [h1, show (i : Int) < -↑r + ↑N by omega]
  · simp [h1, show ¬ (i : Int) < -↑r + ↑N by omega]
    rw [show decide (i - (N - r) < r) = decide (i < N) from decide_eq_decide.mpr (by omega)]

theorem rep_bit {N e : Nat} (x : BitVec e) (v : BitVec N) (m : Nat) (he : 0 < e) (hN : m * e + e ≤ N)
    (hv : ∀ i, v.getLsbD i = (decide (i < m * e) && x.getLsbD (i % e))) (i : Nat) :
    ((v &&& ~~~((BitVec.allOnes e).setWidth N <<< (m * e))) ||| ((x.setWidth e).setWidth N <<< (m * e))).getLsbD i =
      (decide (i < (m + 1) * e) && x.getLsbD (i % e)) := by
  rw [Nat.succ_mul]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hv]
  by_cases h1 : i < m * e
  · simp [h1, show i < N by omega, show i < m * e + e by omega]
  · by_cases h2 : i < m * e + e
    · obtain ⟨t, rfl⟩ : ∃ t, i = m * e + t := ⟨i - m * e, by omega⟩
      have hm : (m * e + t) % e = t := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      simp [h1, h2, hm, show t < e by omega, show m * e + t < N by omega, show t < N by omega]
    · simp [h1, h2]
      intro _ _ _
      exact BitVec.getLsbD_of_ge _ _ (by omega)

theorem rep_loop (σ : St) (N e : Nat) (x : BitVec e) (he : 0 < e) :
    ∀ n k0 (v0 : BitVec N), (k0 + n) * e ≤ N →
      (∀ i, v0.getLsbD i = (decide (i < k0 * e) && x.getLsbD (i % e))) → ∃ v : BitVec N,
      (forIn ((List.range n).map (fun k => ((k0 + k : Nat) : Int))) (⟨N, v0⟩ : Bits)
        (fun (i : Int) (s : Bits) => do
          let t ← s.setSlice (i * e) e ⟨e, x⟩
          pure (ForInStep.yield t)) : M Bits).run σ = .ok (⟨N, v⟩, σ) ∧
      ∀ i, v.getLsbD i = (decide (i < (k0 + n) * e) && x.getLsbD (i % e)) := by
  intro n
  induction n with
  | zero => intro k0 v0 _ hv; exact ⟨v0, rfl, by simpa using hv⟩
  | succ n ih =>
    intro k0 v0 hm hv
    have hm' : k0 * e + e ≤ N := by
      have : (k0 + (n + 1)) * e = k0 * e + e + n * e := by
        simp only [Nat.add_mul, Nat.one_mul]; omega
      omega
    have h2 := rep_bit x v0 k0 he hm' hv
    obtain ⟨v, hrun, hv'⟩ := ih (k0 + 1) _ (by rw [show k0 + 1 + n = k0 + (n + 1) by omega]; exact hm) h2
    refine ⟨v, ?_, by rw [show k0 + (n + 1) = k0 + 1 + n by omega]; exact hv'⟩
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have hf : ((fun k : Nat => ((k0 + k : Nat) : Int)) ∘ Nat.succ) = (fun k => ((k0 + 1 + k : Nat) : Int)) := by
      funext k; simp; omega
    rw [hf, List.forIn_cons]
    simp only [bind_run]
    have hs : (Bits.setSlice (⟨N, v0⟩ : Bits) (((k0 + 0 : Nat) : Int) * e) e ⟨e, x⟩ : M Bits) =
        pure ⟨N, (v0 &&& ~~~((BitVec.allOnes e).setWidth N <<< (k0 * e))) |||
          ((x.setWidth e).setWidth N <<< (k0 * e))⟩ := by
      simp [Bits.setSlice, show (k0 : Int) * e + e ≤ N by
        have : ((k0 * e : Nat) : Int) + e ≤ N := by omega
        simpa using this]
      constructor <;> rfl
    rw [hs]
    simp only [pure_run, Outcome.ok_bind', pure_run]
    exact hrun

theorem Rep_run (σ : St) (N e : Nat) (x : BitVec e) (he : 2 ≤ e) (hd : e ∣ N) :
    ∃ v : BitVec N, («Replicate-1» N e ⟨e, x⟩).run σ = .ok (⟨N, v⟩, σ) ∧
      ∀ i, v.getLsbD i = (decide (i < N) && x.getLsbD (i % e)) := by
  have h1 : ((e : Int) == 1) = false := by simp; omega
  obtain ⟨q, rfl⟩ := hd
  have hdiv : (div ((e * q : Nat) : Int) (e : Int) : M Int) = pure (q : Int) := by
    simp only [div]
    split
    · push_cast; exact congrArg pure (Int.mul_ediv_cancel_left _ (by omega))
    · rename_i h; exact absurd ⟨by omega, by push_cast; exact Int.mul_emod_right _ _⟩ h
  have hz : («Zeros-1» ((e * q : Nat) : Int) : M Bits) = pure ⟨e * q, 0⟩ := by
    simp [«Zeros-1», Asl.Int.slice]; rfl
  have hl : (List.map (fun k => 0 + Int.ofNat k) (List.range ((q : Int) - 1 - 0 + 1).toNat)) =
      (List.range q).map (fun k => ((0 + k : Nat) : Int)) := by
    rw [show ((q : Int) - 1 - 0 + 1).toNat = q by omega]
    apply List.map_congr_left; intro k _; simp
  obtain ⟨v, hrun, hv⟩ := rep_loop σ (e * q) e x (by omega) q 0 0 (by simp [Nat.mul_comm]) (by simp)
  refine ⟨v, ?_, by simpa [Nat.mul_comm] using hv⟩
  simp only [«Replicate-1», h1, Bool.false_eq_true, ite_false, bind_run, hdiv, hz, pure_run, Outcome.ok_bind', hl]
  rw [hrun]; rfl


theorem hsb7 (k : Nat) (hk : k < 128) (h0 : k ≠ 0) :
    HighestSetBitNZ 7 ⟨7, BitVec.ofNat 7 k⟩ = pure (Nat.log2 k : Int) := by
  match k, hk, h0 with
  | 0, _, h => exact absurd rfl h
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | 6, _, _ => rfl
  | 7, _, _ => rfl
  | 8, _, _ => rfl
  | 9, _, _ => rfl
  | 10, _, _ => rfl
  | 11, _, _ => rfl
  | 12, _, _ => rfl
  | 13, _, _ => rfl
  | 14, _, _ => rfl
  | 15, _, _ => rfl
  | 16, _, _ => rfl
  | 17, _, _ => rfl
  | 18, _, _ => rfl
  | 19, _, _ => rfl
  | 20, _, _ => rfl
  | 21, _, _ => rfl
  | 22, _, _ => rfl
  | 23, _, _ => rfl
  | 24, _, _ => rfl
  | 25, _, _ => rfl
  | 26, _, _ => rfl
  | 27, _, _ => rfl
  | 28, _, _ => rfl
  | 29, _, _ => rfl
  | 30, _, _ => rfl
  | 31, _, _ => rfl
  | 32, _, _ => rfl
  | 33, _, _ => rfl
  | 34, _, _ => rfl
  | 35, _, _ => rfl
  | 36, _, _ => rfl
  | 37, _, _ => rfl
  | 38, _, _ => rfl
  | 39, _, _ => rfl
  | 40, _, _ => rfl
  | 41, _, _ => rfl
  | 42, _, _ => rfl
  | 43, _, _ => rfl
  | 44, _, _ => rfl
  | 45, _, _ => rfl
  | 46, _, _ => rfl
  | 47, _, _ => rfl
  | 48, _, _ => rfl
  | 49, _, _ => rfl
  | 50, _, _ => rfl
  | 51, _, _ => rfl
  | 52, _, _ => rfl
  | 53, _, _ => rfl
  | 54, _, _ => rfl
  | 55, _, _ => rfl
  | 56, _, _ => rfl
  | 57, _, _ => rfl
  | 58, _, _ => rfl
  | 59, _, _ => rfl
  | 60, _, _ => rfl
  | 61, _, _ => rfl
  | 62, _, _ => rfl
  | 63, _, _ => rfl
  | 64, _, _ => rfl
  | 65, _, _ => rfl
  | 66, _, _ => rfl
  | 67, _, _ => rfl
  | 68, _, _ => rfl
  | 69, _, _ => rfl
  | 70, _, _ => rfl
  | 71, _, _ => rfl
  | 72, _, _ => rfl
  | 73, _, _ => rfl
  | 74, _, _ => rfl
  | 75, _, _ => rfl
  | 76, _, _ => rfl
  | 77, _, _ => rfl
  | 78, _, _ => rfl
  | 79, _, _ => rfl
  | 80, _, _ => rfl
  | 81, _, _ => rfl
  | 82, _, _ => rfl
  | 83, _, _ => rfl
  | 84, _, _ => rfl
  | 85, _, _ => rfl
  | 86, _, _ => rfl
  | 87, _, _ => rfl
  | 88, _, _ => rfl
  | 89, _, _ => rfl
  | 90, _, _ => rfl
  | 91, _, _ => rfl
  | 92, _, _ => rfl
  | 93, _, _ => rfl
  | 94, _, _ => rfl
  | 95, _, _ => rfl
  | 96, _, _ => rfl
  | 97, _, _ => rfl
  | 98, _, _ => rfl
  | 99, _, _ => rfl
  | 100, _, _ => rfl
  | 101, _, _ => rfl
  | 102, _, _ => rfl
  | 103, _, _ => rfl
  | 104, _, _ => rfl
  | 105, _, _ => rfl
  | 106, _, _ => rfl
  | 107, _, _ => rfl
  | 108, _, _ => rfl
  | 109, _, _ => rfl
  | 110, _, _ => rfl
  | 111, _, _ => rfl
  | 112, _, _ => rfl
  | 113, _, _ => rfl
  | 114, _, _ => rfl
  | 115, _, _ => rfl
  | 116, _, _ => rfl
  | 117, _, _ => rfl
  | 118, _, _ => rfl
  | 119, _, _ => rfl
  | 120, _, _ => rfl
  | 121, _, _ => rfl
  | 122, _, _ => rfl
  | 123, _, _ => rfl
  | 124, _, _ => rfl
  | 125, _, _ => rfl
  | 126, _, _ => rfl
  | 127, _, _ => rfl
  | k + 128, h, _ => omega

theorem mm7 : ∀ x : BitVec 7, Bits.matchMask ⟨7, x⟩ "000000x" = decide (x.toNat < 2) := by decide

theorem M_ext {α} {x y : M α} (h : ∀ σ, x.run σ = y.run σ) : x = y := funext h

theorem Ones_eq (n : Int) (h : 0 ≤ n) : («Ones-1» n : M Bits) = pure ⟨n.toNat, BitVec.allOnes n.toNat⟩ := by
  funext σ; exact Ones_run σ n h

theorem ZE_eq (N K : Int) (x : Bits) (h : x.w = K) (hK : 0 ≤ K) (hNK : K ≤ N) :
    («ZeroExtend-1» N K x : M Bits) = pure ⟨N.toNat, BitVec.ofNat N.toNat x.v.toNat⟩ := by
  funext σ; exact ZE_run' σ N K x h hK hNK

theorem ROR_eq (N : Nat) (x : BitVec N) (r : Nat) (hr : r < N) :
    (ROR N ⟨N, x⟩ r : M Bits) = pure ⟨N, x.rotateRight r⟩ := by
  funext σ; exact ROR_run σ N x r hr

theorem Rep_eq (N e : Nat) (x : BitVec e) (he : 2 ≤ e) (hd : e ∣ N) :
    («Replicate-1» N e ⟨e, x⟩ : M Bits) = pure ⟨N, (x.replicate (N / e)).setWidth N⟩ := by
  apply M_ext; intro σ
  obtain ⟨v, hrun, hv⟩ := Rep_run σ N e x he hd
  rw [hrun]
  simp only [pure_run, Outcome.ok.injEq, Prod.mk.injEq, and_true, Bits.mk.injEq, heq_eq_eq, true_and]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [hv, BitVec.getLsbD_setWidth, BitVec.getLsbD_replicate, Nat.mul_div_cancel' hd]; simp

theorem hsb_eq (x : BitVec 7) (h : 2 ≤ x.toNat) : HighestSetBitNZ 7 ⟨7, x⟩ = pure (Nat.log2 x.toNat : Int) := by
  have := hsb7 x.toNat x.isLt (by omega)
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

theorem and_levels (x : BitVec 6) (L : Nat) (hL : L ≤ 6) :
    ((⟨6, x⟩ : Bits).and ⟨6, BitVec.ofNat 6 (2 ^ L - 1)⟩).UInt = ((x.toNat % 2 ^ L : Nat) : Int) := by
  simp only [Bits.and, Bits.UInt, Bits.like, BitVec.setWidth_eq, BitVec.toNat_and, BitVec.toNat_ofNat]
  have : 2 ^ L - 1 < 2 ^ 6 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hL; have := Nat.one_le_two_pow (n := L); omega
  rw [Nat.mod_eq_of_lt this, Nat.and_two_pow_sub_one_eq_mod]

theorem dbm_run (σ : St) (M : Nat) (hM : M = 32 ∨ M = 64) (n : BitVec 1) (immr imms : BitVec 6) (m : BitVec M)
    (h : bitmaskImm M n immr imms = some m) :
    ∃ t, (DecodeBitMasks M ⟨1, n⟩ ⟨6, imms⟩ ⟨6, immr⟩ true).run σ = .ok ((false, ⟨M, m⟩, t), σ) := by
  simp only [bitmaskImm] at h
  split at h
  case isFalse => simp at h
  rename_i hc
  obtain rfl := (Option.some.inj h).symm
  generalize hx7 : n ++ ~~~imms = x7 at hc
  generalize hL : Nat.log2 x7.toNat = L at hc
  obtain ⟨hL1, hLM, hS⟩ := hc
  have hx : (⟨1, n⟩ : Bits).concat (Bits.not ⟨6, imms⟩) = ⟨7, x7⟩ := by rw [← hx7]; rfl
  have hx2 : 2 ≤ x7.toNat := by
    rcases Nat.lt_or_ge x7.toNat 2 with h | h
    · have : x7.toNat.log2 = 0 := by
        rcases (show x7.toNat = 0 ∨ x7.toNat = 1 by omega) with h | h <;> rw [h] <;> decide
      omega
    · exact h
  have hmm : Bits.matchMask ⟨7, x7⟩ "000000x" = false := by rw [mm7]; simpa using hx2
  have hL6 : L ≤ 6 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hL1
    rcases hM with rfl | rfl
    · exact (Nat.pow_le_pow_iff_right (by decide)).mp (show 2 ^ L ≤ 2 ^ 6 by omega)
    · exact (Nat.pow_le_pow_iff_right (by decide)).mp (show 2 ^ L ≤ 2 ^ 6 by omega)
  have hE2 : 2 ≤ 2 ^ L := by have := Nat.pow_le_pow_right (show 0 < 2 by decide) hL1; simpa using this
  have hEM : 2 ^ L ∣ M := by
    rcases hM with rfl | rfl
    · exact Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide)).mp (show 2 ^ L ≤ 2 ^ 5 by omega))
    · exact Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide)).mp (show 2 ^ L ≤ 2 ^ 6 by omega))
  have hpow : (Asl.pow 2 (L : Int) : Spec.M Int) = pure ((2 ^ L : Nat) : Int) := by simp [Asl.pow]
  have hshl : (Asl.shl 1 (L : Int) : Spec.M Int) = pure ((2 ^ L : Nat) : Int) := by simp [Asl.shl]
  have hlev : («ZeroExtend-1» 6 (L : Int) ⟨L, BitVec.allOnes L⟩ : Spec.M Bits) = pure ⟨6, BitVec.ofNat 6 (2 ^ L - 1)⟩ := by
    rw [ZE_eq 6 L ⟨L, BitVec.allOnes L⟩ rfl (by omega) (by omega)]; simp
  have h2E : (2 : Int) ≤ ((2 ^ L : Nat) : Int) := by omega
  have hEMi : ((2 ^ L : Nat) : Int) ≤ M := by omega
  have hEq : (((⟨6, imms⟩ : Bits).and ⟨6, BitVec.ofNat 6 (2 ^ L - 1)⟩).eq ⟨6, BitVec.ofNat 6 (2 ^ L - 1)⟩) = false := by
    have h1 := and_levels imms L hL6
    have : 2 ^ L - 1 < 2 ^ 6 := by
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) hL6; omega
    have h3 : (BitVec.ofNat 6 (2 ^ L - 1)).toNat = 2 ^ L - 1 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]
    simp only [Bits.UInt, Bits.and, Bits.like] at h1
    simp only [Bits.eq, Bits.and, Bits.like, beq_self_eq_true, Bool.true_and, beq_eq_false_iff_ne, ne_eq, h3]
    omega
  simp only [DecodeBitMasks, hx, hmm, hsb_eq x7 hx2, hL, pure_bind, Bool.false_eq_true, hpow,
    decide_eq_true_eq, h2E, hEMi, ↓reduceIte, Asl.assert,
    Ones_eq (L : Int) (by omega), Int.toNat_natCast, hlev, and_levels imms L hL6, and_levels immr L hL6, hshl,
    hEq, Bool.and_false]
  have hS' : imms.toNat % 2 ^ L + 1 ≤ 2 ^ L := by omega
  have hR : immr.toNat % 2 ^ L < 2 ^ L := Nat.mod_lt _ (by omega)
  generalize imms.toNat % 2 ^ L = S at hS hS' ⊢
  generalize immr.toNat % 2 ^ L = R at hR ⊢
  have hslice : (Asl.Int.slice ((S : Int) - R) 0 L : Spec.M Bits) = pure ⟨L, BitVec.ofInt L (((S : Int) - R) >>> 0)⟩ := by
    simp [Asl.Int.slice]
  generalize BitVec.ofInt L (((S : Int) - R) >>> 0) = dv at hslice
  have hdv := dv.isLt
  have hd2 : («ZeroExtend-1» ((2 ^ L : Nat) : Int) ((⟨L, dv⟩ : Bits).UInt + 1) ⟨(((⟨L, dv⟩ : Bits).UInt + 1)).toNat,
      BitVec.allOnes (((⟨L, dv⟩ : Bits).UInt + 1)).toNat⟩ : Spec.M Bits) =
      pure ⟨2 ^ L, BitVec.ofNat (2 ^ L) (2 ^ (dv.toNat + 1) - 1)⟩ := by
    rw [ZE_eq _ _ _ (by simp [Bits.UInt]) (by simp only [Bits.UInt]; omega) (by simp only [Bits.UInt]; omega)]
    have e : (((dv.toNat : Int) + 1)).toNat = dv.toNat + 1 := by omega
    simp only [Int.toNat_natCast, Bits.UInt, e, BitVec.toNat_allOnes]
  have hw2 : («ZeroExtend-1» ((2 ^ L : Nat) : Int) ((S : Int) + 1) ⟨((S : Int) + 1).toNat,
      BitVec.allOnes ((S : Int) + 1).toNat⟩ : Spec.M Bits) =
      pure ⟨2 ^ L, (BitVec.allOnes (S + 1)).setWidth (2 ^ L)⟩ := by
    rw [ZE_eq _ _ _ (by simp) (by omega) (by omega)]
    have e : (((S : Int) + 1)).toNat = S + 1 := by omega
    simp only [Int.toNat_natCast, e, BitVec.toNat_allOnes]
    congr 2
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]
  simp only [pure_bind, hslice, Ones_eq ((S : Int) + 1) (by omega), Ones_eq ((⟨L, dv⟩ : Bits).UInt + 1) (by simp [Bits.UInt]; omega),
    hd2, hw2, ROR_eq (2 ^ L) _ R hR, Rep_eq M (2 ^ L) _ hE2 hEM]
  exact ⟨_, rfl⟩

end KrakenASL.Proofs.Bitmask
