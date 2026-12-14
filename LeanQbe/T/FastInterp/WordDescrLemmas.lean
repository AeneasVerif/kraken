module

public import LeanQbe.T.FastInterp.Word
public import LeanQbe.T.FastInterp.WordLemmas
public import LeanQbe.T.FastInterp.WordArithLemmas
public import LeanQbe.T.FastInterp.OpSimLemmas
public import LeanQbe.T.FastInterp.Descr
public import LeanQbe.T.FastInterp.FrontendCommon
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.FrameCalc.WnfLemmas
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Bridge Between `Word` / `OpSim` and `Descr` / `AVM` (`WordDescrLemmas`)

Connects `Word.enc`, `Word.evalWord`, and `OpSimLemmas.opSim` (PR-FI1) with `Descr.encVal`,
`Descr.eval*`, `AVM.memLoad`, and `AVM.memStore` (PR-FI3), plus memory load/store equivalence
against `LeanQbe.T.loadVal` / `LeanQbe.T.storeMem`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.FastInterp

open LeanQbe.T

/-! ## Encoding & Fragment Compatibility -/

theorem encVal_eq_enc : {t : Ty} → (v : Val t) → encVal v = enc t v
  | .bool, _ | .bits _, _ | .float _, _ | .pair _ _, _ => rfl

theorem tyFiSupported_eq (t : Ty) : tyFiSupported t = t.wordSupported := by
  cases t <;> rfl

theorem opCodeFiSupported_eq {as rs : List Ty} (c : OpCode as rs) :
    opCodeFiSupported c = c.wordSupported := by
  cases c <;> dsimp only [opCodeFiSupported, OpCode.wordSupported] <;>
    simp only [tyFiSupported_eq]

theorem widthMask_eq_mask64 {n : Nat} (hn : n ≤ 64) : widthMask n = mask64 n := by
  dsimp only [widthMask, mask64]
  by_cases h64 : n = 64
  · subst h64; decide
  · simp only [beq_false_of_ne h64, Bool.false_eq_true, ↓reduceIte, show ¬ (n ≥ 64) by omega]

theorem encVal_bits_toNat {n : Nat} (hn : n ≤ 64) (x : BitVec n) :
    (encVal (t := .bits n) x).toNat = x.toNat := by
  rw [encVal_eq_enc (t := .bits n) x, enc_bits_toNat hn]

theorem encVal_bool_toNat (b : Bool) : (encVal (t := .bool) b).toNat = b.toNat := by
  rw [encVal_eq_enc (t := .bool) b, enc_bool_toNat]

theorem encVal_toBitVec_bits64 (a : BitVec 64) : (encVal (t := .bits 64) a).toBitVec = a := by
  apply BitVec.eq_of_toNat_eq
  rw [UInt64.toNat_toBitVec, encVal_bits_toNat (Nat.le_refl 64)]

theorem encVal_bne_zero_iff_bool (b : Bool) : (encVal (t := .bool) b != 0) = b := by
  cases b <;> decide

/-! ## Memory Load & Store Bridge (`loadVal` ↔ `AVM.memLoad`, `storeMem` ↔ `AVM.memStore`) -/

private theorem u64_eq_iff (a b : UInt64) : a = b ↔ a.toNat = b.toNat :=
  ⟨congrArg UInt64.toNat, UInt64.toNat.inj⟩

private theorem loadInt_nonneg (m : Mem 64) (a : BitVec 64) (bytes : Nat) {i : Int}
    (h : m.loadInt a bytes = some i) : 0 ≤ i := by
  rw [mem_loadInt_def] at h
  cases hbs : m.loadBytes a bytes with
  | none => rw [hbs] at h; cases h
  | some bs =>
    rw [hbs] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
    exact Int.ofBytes_ge_zero bs

theorem memLoad_bool_eq (m : Mem 64) (a : BitVec 64) :
    AVM.memLoad m 1 true (encVal (t := .bits 64) a) 1 = (loadVal m .bool a).map encVal := by
  dsimp only [AVM.memLoad, loadVal]; rw [encVal_toBitVec_bits64]
  change (m.loadInt a 1).bind _ = ((m.loadInt a 1).bind _).map encVal
  cases m.loadInt a 1 with
  | none => rfl
  | some _ => simp only [Option.bind_some, ↓reduceIte]; split <;> rfl

theorem memLoad_bits_eq (m : Mem 64) {n : Nat} (hn : n ≤ 64) (a : BitVec 64) :
    AVM.memLoad m (Ty.bits n).bytes false (encVal (t := .bits 64) a) (widthMask n) =
      (loadVal m (.bits n) a).map encVal := by
  dsimp only [AVM.memLoad, loadVal]; rw [encVal_toBitVec_bits64, widthMask_eq_mask64 hn]
  cases hl : m.loadInt a (Ty.bits n).bytes with
  | none => rfl
  | some i =>
    have hi0 : 0 ≤ i := loadInt_nonneg m a _ hl
    simp only [Option.bind_some, Bool.false_eq_true, ↓reduceIte, Option.map_some, ofBits]
    congr 1; apply UInt64.toNat.inj
    rw [and_mask64_toNat hn, UInt64.toNat_ofNat', encVal_bits_toNat hn, BitVec.toNat_ofInt]
    have hdvd : 2 ^ n ∣ 2 ^ 64 := ⟨2 ^ (64 - n), by rw [← Nat.pow_add, Nat.add_sub_cancel' hn]⟩
    rw [Nat.mod_mod_of_dvd _ hdvd]
    apply Int.ofNat.inj; simp only [Int.ofNat_eq_natCast]
    rw [Int.natCast_emod, Int.toNat_of_nonneg hi0]
    exact (Int.toNat_of_nonneg
      (Int.emod_nonneg i (Int.ne_of_gt (Int.pow_pos (by decide : (0 : Int) < 2))))).symm

private theorem int_take_bitVec_toInt {w : Nat} (x : BitVec w) :
    Int.take x.toInt w = Int.take (x.toNat : Int) w := by
  dsimp only [Int.take]; rw [BitVec.toInt_eq_toNat_cond]
  split
  · rfl
  · rw [Int.natCast_pow]; exact Int.sub_emod_right _ _

theorem memStore_eq_storeMem (m : Mem 64) :
    {t : Ty} → tyFiMemSupported t = true → (v : Val t) → (a : BitVec 64) →
    AVM.memStore m t.bytes (encVal (t := .bits 64) a) (encVal v) =
      (m.loadInt a t.bytes).map (fun _ => storeMem m t a v)
  | .bool, _, v, a => by
    dsimp only [AVM.memStore, storeMem]; rw [encVal_toBitVec_bits64]
    cases m.loadInt a Ty.bool.bytes with
    | none => rfl
    | some _ =>
      simp only [Option.map_some, mem_storeInt_def]; congr 1
      apply congrArg (m.storeBytes a)
      rw [← Int.toBytes_emod _ (encVal (t := .bool) v).toNat, ← Int.toBytes_emod _ _]
      congr 1; cases v <;> decide
  | .bits n, ht, v, a => by
    simp only [tyFiMemSupported, Bool.and_eq_true, decide_eq_true_eq] at ht
    rcases ht with ⟨⟨_, hn⟩, _⟩
    dsimp only [AVM.memStore, storeMem]; rw [encVal_toBitVec_bits64]
    cases m.loadInt a (Ty.bits n).bytes with
    | none => rfl
    | some _ =>
      simp only [Option.map_some, mem_storeInt_def]; congr 1
      apply congrArg (m.storeBytes a)
      rw [← Int.toBytes_emod _ (encVal (t := .bits n) v).toNat]
      conv => rhs; rw [← Int.toBytes_emod]
      congr 1
      have hnb : n ≤ 8 * (Ty.bits n).bytes := by dsimp only [Ty.bytes, Ty.size]; omega
      have hv_lt : v.toNat < 2 ^ (8 * (Ty.bits n).bytes) :=
        Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) hnb)
      have hnat : ((toBits (.bits n) v).setWidth (8 * (Ty.bits n).bytes)).toNat = v.toNat := by
        dsimp only [toBits]; rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hv_lt]
      rw [int_take_bitVec_toInt, hnat, encVal_bits_toNat hn]

/-! ## Word Primitive Equivalence (`Descr.eval*` vs `Word`) -/

private theorem u8_toUInt64_ofNat {k : Nat} (hk : k < 256) :
    (UInt8.ofNat k).toUInt64 = UInt64.ofNat k := by
  wnf_omega

private theorem u64_shr_ofNat (x : UInt64) {k : Nat} (hk : k < 64) :
    (x >>> UInt64.ofNat k).toNat = x.toNat / 2 ^ k := by
  rw [UInt64.toNat_shiftRight, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt hk, Nat.shiftRight_eq_div_pow]

private theorem u64_smod_64 {x : UInt64} (hx : x.toNat < 64) :
    x.toInt64.toBitVec.smod (64 : BitVec 64) = BitVec.ofNat 64 x.toNat := by
  conv => lhs; rw [show x = UInt64.ofNat x.toNat by wnf_omega]
  exact u64_ofNat_smod_64 hx

private theorem u8_rotAmt_eq {n : Nat} (hn0 : 0 < n) (hn : n ≤ 64) (b : BitVec n) :
    (UInt8.ofNat (b.toNat % n)).toUInt64 = enc (.bits n) b % (UInt8.ofNat n).toUInt64 := by
  have hbm : b.toNat % n < n := Nat.mod_lt _ hn0
  rw [u8_toUInt64_ofNat (by omega), u8_toUInt64_ofNat (by omega)]
  apply UInt64.toNat.inj
  rw [UInt64.toNat_mod, enc_bits_toNat hn, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega : b.toNat % n < 2 ^ 64), Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

private theorem u8_rotSub_eq {n : Nat} (hn0 : 0 < n) (hn : n ≤ 64) (b : BitVec n) :
    (UInt8.ofNat n - UInt8.ofNat (b.toNat % n)).toUInt64 =
      (UInt8.ofNat n).toUInt64 - enc (.bits n) b % (UInt8.ofNat n).toUInt64 := by
  have hbm : b.toNat % n < n := Nat.mod_lt _ hn0
  rw [← u8_rotAmt_eq hn0 hn b]; wnf_omega

theorem sext64_eq_toInt64_sextWord {n : Nat} (hn0 : 0 < n) (hn : n ≤ 64) (a : BitVec n) :
    sext64 (UInt8.ofNat (64 - n)) (enc (.bits n) a) =
      (sextWord n 64 (enc (.bits n) a)).toInt64 := by
  dsimp only [sext64, sextWord]
  simp only [beq_false_of_ne (by omega : n ≠ 0), Bool.false_eq_true, ↓reduceIte,
    u8_toUInt64_ofNat (by omega : 64 - n < 256)]
  rw [and_mask64_eq_of_lt (by decide) (UInt64.toNat_lt_size _)]
  rfl

theorem evalSext_eq_sextWord {m n : Nat} (hm0 : 0 < m) (hm : m ≤ 64) (hn : n ≤ 64) (a : BitVec m) :
    evalSext (UInt8.ofNat (64 - m)) (widthMask n) (enc (.bits m) a) =
      sextWord m n (enc (.bits m) a) := by
  dsimp only [evalSext]
  rw [widthMask_eq_mask64 hn, sext64_eq_toInt64_sextWord hm0 hm a]
  dsimp only [sextWord]
  simp only [beq_false_of_ne (by omega : m ≠ 0), Bool.false_eq_true, ↓reduceIte]
  rw [and_mask64_eq_of_lt (Nat.le_refl 64) (UInt64.toNat_lt_size _)]
  rfl

theorem evalAshr_eq_ashrWord {n : Nat} (hn0 : 0 < n) (hn : n ≤ 64) (a b : BitVec n) :
    evalAshr (UInt8.ofNat n) (widthMask n) (enc (.bits n) a) (enc (.bits n) b) =
      ashrWord n (enc (.bits n) a) (enc (.bits n) b) := by
  dsimp only [evalAshr, ashrWord]
  have hne0 : (n == 0) = false := beq_false_of_ne (by omega)
  simp only [hne0, Bool.false_eq_true, ↓reduceIte]
  rw [widthMask_eq_mask64 hn, u8_toUInt64_ofNat (by omega : n < 256)]
  have hsub : 64 - UInt64.ofNat n = UInt64.ofNat (64 - n) := by wnf_omega
  have hsext : (sextWord n 64 (enc (.bits n) a)).toInt64 =
      ((enc (.bits n) a <<< UInt64.ofNat (64 - n)).toInt64 >>>
        (UInt64.ofNat (64 - n)).toInt64) := by
    dsimp only [sextWord]; simp only [hne0, Bool.false_eq_true, ↓reduceIte]
    rw [and_mask64_eq_of_lt (Nat.le_refl 64) (UInt64.toNat_lt_size _)]; rfl
  rw [hsub, hsext]
  have hamt_lt : (enc (.bits n) b % UInt64.ofNat n).toNat < n := by
    rw [UInt64.toNat_mod, enc_bits_toNat hn, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
    exact Nat.mod_lt _ hn0
  have hsum : (UInt64.ofNat (64 - n) + enc (.bits n) b % UInt64.ofNat n).toNat =
      64 - n + (enc (.bits n) b % UInt64.ofNat n).toNat := by wnf_omega
  have hadd_bv : ((enc (.bits n) a <<< UInt64.ofNat (64 - n)).toInt64 >>>
      (UInt64.ofNat (64 - n)).toInt64) >>> (enc (.bits n) b % UInt64.ofNat n).toInt64 =
      (enc (.bits n) a <<< UInt64.ofNat (64 - n)).toInt64 >>>
        (UInt64.ofNat (64 - n) + enc (.bits n) b % UInt64.ofNat n).toInt64 := by
    apply Int64.toBitVec.inj
    rw [Int64.toBitVec_shiftRight, Int64.toBitVec_shiftRight, Int64.toBitVec_shiftRight,
      u64_ofNat_smod_64 (by omega), u64_smod_64 (by omega), u64_smod_64 (by omega), hsum]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hlsb : ∀ (x : BitVec 64) (k s : Nat), k < 64 →
        (x.sshiftRight s).getLsbD k = if k + s < 64 then x.getLsbD (k + s) else x.msb := by
      intro x k s hk
      rw [BitVec.getLsbD_eq_getElem hk, BitVec.getElem_sshiftRight, Nat.add_comm k s]
      by_cases hks : s + k < 64
      · simp only [hks, ↓reduceIte]; exact (BitVec.getLsbD_eq_getElem hks).symm
      · split <;> first | contradiction | rfl
    dsimp only [BitVec.sshiftRight']
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 64 - n < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (enc (.bits n) b % UInt64.ofNat n).toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 64 - n + (enc (.bits n) b % UInt64.ofNat n).toNat < 2 ^ 64),
      hlsb _ i _ hi, hlsb _ i _ hi]
    by_cases h1 : i + (enc (.bits n) b % UInt64.ofNat n).toNat < 64
    · simp only [h1, ↓reduceIte]; rw [hlsb _ _ (64 - n) h1]
      by_cases h2 : i + (enc (.bits n) b % UInt64.ofNat n).toNat + (64 - n) < 64
      · simp only [h2, show i + (64 - n + (enc (.bits n) b % UInt64.ofNat n).toNat) < 64 by omega,
          ↓reduceIte]; congr 1; omega
      · simp only [h2, show ¬(i + (64 - n + (enc (.bits n) b % UInt64.ofNat n).toNat) < 64) by
          omega, ↓reduceIte]
    · simp only [h1, show ¬(i + (64 - n + (enc (.bits n) b % UInt64.ofNat n).toNat) < 64) by omega,
        ↓reduceIte, BitVec.msb_sshiftRight]
  rw [← hadd_bv]

theorem evalAshrI_eq_ashrWord {n : Nat} (hn0 : 0 < n) (hn : n ≤ 64) (a b : BitVec n) :
    evalAshrI (UInt8.ofNat (b.toNat % n)) (UInt8.ofNat (64 - n)) (widthMask n) (enc (.bits n) a) =
      ashrWord n (enc (.bits n) a) (enc (.bits n) b) := by
  rw [← evalAshr_eq_ashrWord hn0 hn a b]; dsimp only [evalAshrI, evalAshr]
  rw [show (UInt8.ofNat (64 - n)).toUInt64 = 64 - (UInt8.ofNat n).toUInt64 by wnf_omega,
    u8_rotAmt_eq hn0 hn b]

theorem evalRotl_eq_rotlWord {n : Nat} (hn0 : 0 < n) (hn : n ≤ 64) (a b : BitVec n) :
    evalRotl (UInt8.ofNat n) (widthMask n) (enc (.bits n) a) (enc (.bits n) b) =
      rotlWord n (enc (.bits n) a) (enc (.bits n) b) := by
  dsimp only [evalRotl, rotlWord]
  simp only [beq_false_of_ne (by omega : n ≠ 0), Bool.false_eq_true, ↓reduceIte]
  rw [widthMask_eq_mask64 hn, u8_toUInt64_ofNat (by omega : n < 256)]
  by_cases hs0 : enc (.bits n) b % UInt64.ofNat n = 0
  · simp only [hs0, beq_self_eq_true, ↓reduceIte, UInt64.sub_zero, UInt64.shiftLeft_zero]
    apply UInt64.toNat.inj
    rw [and_mask64_toNat hn, UInt64.toNat_or, enc_bits_toNat hn]
    rcases (by omega : n < 64 ∨ n = 64) with hlt | rfl
    · rw [u64_shr_ofNat _ hlt, Nat.div_eq_of_lt (by rw [enc_bits_toNat hn]; exact a.isLt)]
      simp [Nat.mod_eq_of_lt a.isLt]
    · rw [UInt64.toNat_shiftRight, UInt64.toNat_ofNat', show (64 % 2 ^ 64 % 64 : Nat) = 0 by decide,
        Nat.shiftRight_zero, enc_bits_toNat (Nat.le_refl 64), Nat.or_self, Nat.mod_eq_of_lt a.isLt]
  · simp [beq_false_of_ne hs0]

theorem evalRotlI_eq_rotlWord {n : Nat} (hn0 : 0 < n) (hn : n ≤ 64) (a b : BitVec n) :
    evalRotlI (UInt8.ofNat (b.toNat % n)) (UInt8.ofNat n) (widthMask n) (enc (.bits n) a) =
      rotlWord n (enc (.bits n) a) (enc (.bits n) b) := by
  rw [← evalRotl_eq_rotlWord hn0 hn a b]; dsimp only [evalRotlI, evalRotl]
  rw [u8_rotAmt_eq hn0 hn b, u8_rotSub_eq hn0 hn b]

theorem evalRotr_eq_rotrWord {n : Nat} (hn0 : 0 < n) (hn : n ≤ 64) (a b : BitVec n) :
    evalRotr (UInt8.ofNat n) (widthMask n) (enc (.bits n) a) (enc (.bits n) b) =
      rotrWord n (enc (.bits n) a) (enc (.bits n) b) := by
  dsimp only [evalRotr, rotrWord]
  simp only [beq_false_of_ne (by omega : n ≠ 0), Bool.false_eq_true, ↓reduceIte]
  rw [widthMask_eq_mask64 hn, u8_toUInt64_ofNat (by omega : n < 256)]
  by_cases hs0 : enc (.bits n) b % UInt64.ofNat n = 0
  · simp only [hs0, beq_self_eq_true, ↓reduceIte, UInt64.sub_zero, UInt64.shiftRight_zero]
    rcases (by omega : n < 64 ∨ n = 64) with hlt | rfl
    · have hy0 : (enc (.bits n) a <<< UInt64.ofNat n) &&& mask64 n = 0 := by
        apply UInt64.toNat.inj
        rw [and_mask64_toNat hn, UInt64.toNat_shiftLeft, UInt64.toNat_ofNat',
          Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt hlt, Nat.shiftLeft_eq,
          Nat.mod_mod_of_dvd _ ⟨2 ^ (64 - n), by rw [← Nat.pow_add, Nat.add_sub_cancel' hn]⟩,
          Nat.mul_mod_left]; rfl
      have hdist : (enc (.bits n) a ||| (enc (.bits n) a <<< UInt64.ofNat n)) &&& mask64 n =
          (enc (.bits n) a &&& mask64 n) |||
            ((enc (.bits n) a <<< UInt64.ofNat n) &&& mask64 n) := by
        apply UInt64.eq_of_toBitVec_eq
        rw [UInt64.toBitVec_and, UInt64.toBitVec_or, BitVec.and_or_distrib_right]; rfl
      rw [hdist, hy0, and_mask64_eq_of_lt hn (by rw [enc_bits_toNat hn]; exact a.isLt),
        UInt64.or_zero]
    · apply UInt64.toNat.inj
      rw [and_mask64_toNat (Nat.le_refl 64), UInt64.toNat_or, UInt64.toNat_shiftLeft,
        UInt64.toNat_ofNat', show (64 % 2 ^ 64 % 64 : Nat) = 0 by decide, Nat.shiftLeft_zero,
        enc_bits_toNat (Nat.le_refl 64), Nat.mod_eq_of_lt a.isLt, Nat.or_self,
        Nat.mod_eq_of_lt a.isLt]
  · simp [beq_false_of_ne hs0]

theorem evalRotrI_eq_rotrWord {n : Nat} (hn0 : 0 < n) (hn : n ≤ 64) (a b : BitVec n) :
    evalRotrI (UInt8.ofNat (b.toNat % n)) (UInt8.ofNat n) (widthMask n) (enc (.bits n) a) =
      rotrWord n (enc (.bits n) a) (enc (.bits n) b) := by
  rw [← evalRotr_eq_rotrWord hn0 hn a b]; dsimp only [evalRotrI, evalRotr]
  rw [u8_rotAmt_eq hn0 hn b, u8_rotSub_eq hn0 hn b]

theorem evalCmp_eq_cmpWord_bits (o : CmpOp) {n : Nat} (hn : n ≤ 64) (a b : BitVec n) :
    evalCmp (cmpCode o) (if n == 0 then 0 else UInt8.ofNat (64 - n))
        (enc (.bits n) a) (enc (.bits n) b) =
      cmpWord o n (enc (.bits n) a) (enc (.bits n) b) := by
  by_cases hn0 : n = 0
  · subst hn0; have ha : a = 0#0 := Subsingleton.elim a 0#0
    have hb : b = 0#0 := Subsingleton.elim b 0#0; subst ha; subst hb; cases o <;> decide
  · simp only [beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte, evalCmp, evalCmpBool, cmpWord]
    have hsa := sext64_eq_toInt64_sextWord (Nat.pos_of_ne_zero hn0) hn a
    have hsb := sext64_eq_toInt64_sextWord (Nat.pos_of_ne_zero hn0) hn b
    cases o <;> simp [cmpCode, hsa, hsb] <;> split <;> rfl

theorem evalCmp_eq_cmpWord_bool (o : CmpOp) (a b : Bool) :
    evalCmp (cmpCode o) 63 (enc .bool a) (enc .bool b) =
      cmpWord o 1 (enc .bool a) (enc .bool b) := by
  cases o <;> cases a <;> cases b <;> decide

theorem cmpWord_swap_eq (o : CmpOp) {t : Ty} (ht : t.wordSupported = true) (a b : Val t) :
    cmpWord o.swap t.wordWidth (enc t b) (enc t a) = cmpWord o t.wordWidth (enc t a) (enc t b) := by
  cases t with
  | bool => cases o <;> cases a <;> cases b <;> decide
  | bits n =>
    simp only [Ty.wordSupported, decide_eq_true_eq] at ht; dsimp only [Ty.wordWidth]
    rw [cmpWord_bits o.swap ht b a, cmpWord_bits o ht a b, CmpOp.swap_evalBits]
  | float _ | pair _ _ => simp [Ty.wordSupported] at ht

theorem evalAddc_eq_addcWord {n : Nat} (hn : n ≤ 64) (a b : BitVec n) (c : Bool) :
    evalAddc (UInt8.ofNat n) (widthMask n) (enc (.bits n) a) (enc (.bits n) b) (enc .bool c) =
      addcWord n (enc (.bits n) a) (enc (.bits n) b) (enc .bool c) := by
  dsimp only [evalAddc, addcWord]; rw [widthMask_eq_mask64 hn]
  rw [show (if enc .bool c != 0 then (1 : UInt64) else 0) = enc .bool c by cases c <;> decide]
  by_cases hn64 : n = 64
  · subst hn64; simp
  · have hlt : n < 64 := by omega
    have hne : (UInt8.ofNat n == 64) = false := by wnf_omega
    simp only [hne, Bool.false_eq_true, ↓reduceIte, show ¬ (n ≥ 64) by omega]
    congr 1
    let s : UInt64 := enc (.bits n) a + enc (.bits n) b + enc .bool c
    change (if s > mask64 n then (1 : UInt64) else 0) =
      if (s >>> UInt64.ofNat n) != 0 then 1 else 0
    have hgt_iff : (s > mask64 n) ↔ 2 ^ n ≤ s.toNat := by
      have hm := mask64_toNat hn; have h2n : 1 ≤ 2 ^ n := Nat.pow_pos (by decide)
      show (mask64 n).toNat < s.toNat ↔ 2 ^ n ≤ s.toNat; rw [hm]; omega
    have hshr_iff : ((s >>> UInt64.ofNat n) != 0) ↔ 2 ^ n ≤ s.toNat := by
      rw [bne_iff_ne, ne_eq, u64_eq_iff, UInt64.toNat_zero, u64_shr_ofNat _ hlt,
        Nat.div_eq_zero_iff_lt (Nat.pow_pos (by decide))]; omega
    by_cases hcond : 2 ^ n ≤ s.toNat
    · simp [hgt_iff.mpr hcond, bne_iff_ne.mp (hshr_iff.mpr hcond)]
    · have h1 : ¬ (s > mask64 n) := fun hc => hcond (hgt_iff.mp hc)
      have h2 : ((s >>> UInt64.ofNat n) != 0) = false :=
        Bool.eq_false_iff.mpr (fun hc => hcond (hshr_iff.mp (of_decide_eq_true hc)))
      simp [h1, h2]

theorem evalSubb_eq_subbWord {n : Nat} (hn : n ≤ 64) (a b : BitVec n) (c : Bool) :
    evalSubb (widthMask n) (enc (.bits n) a) (enc (.bits n) b) (enc .bool c) =
      subbWord n (enc (.bits n) a) (enc (.bits n) b) (enc .bool c) := by
  dsimp only [evalSubb, subbWord]; rw [widthMask_eq_mask64 hn]
  rw [show (if enc .bool c != 0 then (1 : UInt64) else 0) = enc .bool c by cases c <;> decide]
  congr 1
  cases c
  · simp [enc_bool]
  · simp only [enc_bool, ↓reduceIte]
    have hlt_iff : ((enc (.bits n) a - enc (.bits n) b) < (1 : UInt64)) ↔
        enc (.bits n) a = enc (.bits n) b := by wnf_bv
    by_cases heq : enc (.bits n) a = enc (.bits n) b <;> simp [heq, hlt_iff]

theorem evalUmulw_eq_umulw {n : Nat} (hn0 : 0 < n) (hn : n ≤ 64) (a b : BitVec n) :
    evalUmulw (UInt8.ofNat n) (widthMask n) (enc (.bits n) a) (enc (.bits n) b) =
      ((enc (.bits n) a * enc (.bits n) b) &&& mask64 n,
       umulHiWord n (enc (.bits n) a) (enc (.bits n) b)) := by
  rw [widthMask_eq_mask64 hn]
  have humul : umul64 (enc (.bits n) a) (enc (.bits n) b) =
      (enc (.bits n) a * enc (.bits n) b, mulHi64 (enc (.bits n) a) (enc (.bits n) b)) := rfl
  dsimp only [evalUmulw, umulHiWord]
  simp only [beq_false_of_ne (by omega : n ≠ 0), Bool.false_eq_true, ↓reduceIte]
  by_cases hn64 : n = 64
  · subst hn64
    simp only [show (UInt8.ofNat 64 == 64) = true from rfl, ↓reduceIte,
      show (64 : Nat) ≥ 64 by decide, humul]
    congr 1; exact (and_mask64_eq_of_lt (Nat.le_refl 64) (UInt64.toNat_lt_size _)).symm
  · have hlt64 : n < 64 := by omega
    have hne64 : (UInt8.ofNat n == 64) = false := by wnf_omega
    simp only [hne64, Bool.false_eq_true, ↓reduceIte, show ¬ (n ≥ 64) by omega]
    by_cases hn32 : n ≤ 32
    · have hle32 : UInt8.ofNat n ≤ 32 := by wnf_omega
      simp only [hle32, ↓reduceIte, u8_toUInt64_ofNat (by omega : n < 256)]
      congr 1
      have ha_lt : (enc (.bits n) a).toNat < 2 ^ n := by rw [enc_bits_toNat hn]; exact a.isLt
      have hb_lt : (enc (.bits n) b).toNat < 2 ^ n := by rw [enc_bits_toNat hn]; exact b.isLt
      have h2n32 : 2 ^ n ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hn32
      have hp_lt : (enc (.bits n) a).toNat * (enc (.bits n) b).toNat < 2 ^ 64 :=
        (by decide : 2 ^ 32 * 2 ^ 32 = 2 ^ 64) ▸
          Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_of_lt_of_le ha_lt h2n32)
            (Nat.lt_of_lt_of_le hb_lt h2n32)
      have hmul_hi0 : mulHi64 (enc (.bits n) a) (enc (.bits n) b) = 0 :=
        UInt64.toNat.inj (by rw [mulHi64_toNat, Nat.div_eq_of_lt hp_lt]; rfl)
      rw [hmul_hi0, UInt64.zero_shiftLeft, UInt64.or_zero]
      apply UInt64.toNat.inj
      rw [and_mask64_toNat hn, u64_shr_ofNat _ hlt64, UInt64.toNat_mul, Nat.mod_eq_of_lt hp_lt]
      have hdiv_lt : (enc (.bits n) a).toNat * (enc (.bits n) b).toNat / 2 ^ n < 2 ^ n := by
        rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))]
        exact Nat.mul_lt_mul_of_lt_of_lt ha_lt hb_lt
      exact (Nat.mod_eq_of_lt hdiv_lt).symm
    · have hgt32 : ¬ (UInt8.ofNat n ≤ 32) := by wnf_omega
      simp only [hgt32, ↓reduceIte, humul, u8_toUInt64_ofNat (by omega : n < 256)]
      rw [show 64 - UInt64.ofNat n = UInt64.ofNat (64 - n) by wnf_omega, UInt64.or_comm]

theorem evalSmulw_eq_smulw {n : Nat} (hn0 : 0 < n) (hn : n ≤ 64) (a b : BitVec n) :
    evalSmulw (UInt8.ofNat n) (UInt8.ofNat (64 - n)) (widthMask n) (enc (.bits n) a)
        (enc (.bits n) b) =
      ((enc (.bits n) a * enc (.bits n) b) &&& mask64 n,
       smulHiWord n (enc (.bits n) a) (enc (.bits n) b)) := by
  rw [widthMask_eq_mask64 hn]
  have humul : ∀ x y, umul64 x y = (x * y, mulHi64 x y) := fun _ _ => rfl
  dsimp only [evalSmulw, smulHiWord]
  have hsa : (sext64 (UInt8.ofNat (64 - n)) (enc (.bits n) a)).toUInt64 =
      sextWord n 64 (enc (.bits n) a) := by rw [sext64_eq_toInt64_sextWord hn0 hn a]; rfl
  have hsb : (sext64 (UInt8.ofNat (64 - n)) (enc (.bits n) b)).toUInt64 =
      sextWord n 64 (enc (.bits n) b) := by rw [sext64_eq_toInt64_sextWord hn0 hn b]; rfl
  simp only [beq_false_of_ne (by omega : n ≠ 0), Bool.false_eq_true, ↓reduceIte, hsa, hsb, humul]
  dsimp only [smulHi64]
  have hshi_eq : ∀ (x y : UInt64),
      mulHi64 x y - (if x.toInt64 < 0 then y else 0) - (if y.toInt64 < 0 then x else 0) =
      if y.toInt64 < 0 then (if x.toInt64 < 0 then mulHi64 x y - y else mulHi64 x y) - x
      else (if x.toInt64 < 0 then mulHi64 x y - y else mulHi64 x y) := fun x y => by
    by_cases hx : x.toInt64 < 0 <;> by_cases hy : y.toInt64 < 0 <;> simp [hx, hy]
  by_cases hn64 : n = 64
  · subst hn64
    simp only [show (UInt8.ofNat 64 == 64) = true from rfl, ↓reduceIte,
      show (64 : Nat) ≥ 64 by decide]
    have hs64 : ∀ x : BitVec 64, sextWord 64 64 (enc (.bits 64) x) = enc (.bits 64) x := fun x => by
      apply UInt64.toNat.inj
      rw [← UInt64.toNat_toBitVec, sextWord_64_toBitVec (by decide) (Nat.le_refl 64) x,
        UInt64.toNat_toBitVec, enc_bits_toNat (Nat.le_refl 64)]; simp
    rw [hs64 a, hs64 b, and_mask64_eq_of_lt (Nat.le_refl 64) (UInt64.toNat_lt_size _)]
    congr 1; exact hshi_eq _ _
  · have hne64 : (UInt8.ofNat n == 64) = false := by wnf_omega
    simp only [hne64, Bool.false_eq_true, ↓reduceIte, show ¬ (n ≥ 64) by omega,
      u8_toUInt64_ofNat (by omega : 64 - n < 256), u8_toUInt64_ofNat (by omega : n < 256)]
    have hsa_bv : ∀ (x : BitVec n), (sextWord n 64 (enc (.bits n) x)).toNat % 2 ^ n = x.toNat := by
      intro x
      have hbv : ((sextWord n 64 (enc (.bits n) x)).toBitVec).setWidth n = x := by
        rw [sextWord_64_toBitVec hn0 hn x]
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]; simp [hi, show i < 64 by omega]
      rw [← UInt64.toNat_toBitVec, ← BitVec.toNat_setWidth, hbv]
    have hlo_mod :
        (sextWord n 64 (enc (.bits n) a) * sextWord n 64 (enc (.bits n) b)) &&& mask64 n =
        (enc (.bits n) a * enc (.bits n) b) &&& mask64 n := by
      apply UInt64.toNat.inj
      rw [and_mask64_toNat hn, and_mask64_toNat hn, UInt64.toNat_mul, UInt64.toNat_mul]
      have hd : 2 ^ n ∣ 2 ^ 64 := ⟨2 ^ (64 - n), by rw [← Nat.pow_add, Nat.add_sub_cancel' hn]⟩
      rw [Nat.mod_mod_of_dvd _ hd, Nat.mod_mod_of_dvd _ hd, Nat.mul_mod, hsa_bv a, hsa_bv b,
        enc_bits_toNat hn a, enc_bits_toNat hn b]
    rw [hlo_mod]; congr 1; rw [hshi_eq, UInt64.or_comm]

private theorem mask64_shr1_add1 {n : Nat} (hn0 : 0 < n) (hn : n ≤ 64) :
    ((mask64 n >>> 1) + 1) = (1 : UInt64) <<< UInt64.ofNat (n - 1) := by
  apply UInt64.toNat.inj
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    have : n = (n - 1) + 1 := by omega
    conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
  have h1n : (2 ^ (n - 1) : Nat) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hp : 1 ≤ 2 ^ (n - 1) := Nat.pow_pos (by decide)
  rw [UInt64.toNat_add, UInt64.toNat_shiftRight, mask64_toNat hn,
    show (1 : UInt64).toNat % 64 = 1 by decide, Nat.shiftRight_eq_div_pow, Nat.pow_one,
    UInt64.toNat_one, UInt64.toNat_shiftLeft, UInt64.toNat_one, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega : n - 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : n - 1 < 64),
    Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt h1n, hpow]
  generalize 2 ^ (n - 1) = p at h1n hp ⊢
  rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem evalSdiv_eq_sdivWord {n : Nat} (hn0 : 0 < n) (hn : n ≤ 64) (a b : BitVec n) :
    evalSdiv (UInt8.ofNat (64 - n)) (widthMask n) (enc (.bits n) a) (enc (.bits n) b) =
      if sdivWordOk n (enc (.bits n) a) (enc (.bits n) b) then
        some (sdivWord n (enc (.bits n) a) (enc (.bits n) b))
      else none := by
  rw [widthMask_eq_mask64 hn]; dsimp only [evalSdiv, sdivWordOk, sdivWord]
  simp only [beq_false_of_ne (by omega : n ≠ 0), Bool.false_eq_true, ↓reduceIte,
    bne_iff_ne.mpr (by omega : n ≠ 0), Bool.true_and, mask64_shr1_add1 hn0 hn,
    sext64_eq_toInt64_sextWord hn0 hn a, sext64_eq_toInt64_sextWord hn0 hn b]
  cases hb0 : enc (.bits n) b == 0
  · cases enc (.bits n) b == mask64 n
    · simp [bne, hb0]
    · cases enc (.bits n) a == (1 : UInt64) <<< UInt64.ofNat (n - 1) <;> simp [bne, hb0]
  · simp [bne, hb0]

theorem evalSrem_eq_sremWord {n : Nat} (hn0 : 0 < n) (hn : n ≤ 64) (a b : BitVec n) :
    evalSrem (UInt8.ofNat (64 - n)) (widthMask n) (enc (.bits n) a) (enc (.bits n) b) =
      if sdivWordOk n (enc (.bits n) a) (enc (.bits n) b) then
        some (sremWord n (enc (.bits n) a) (enc (.bits n) b))
      else none := by
  rw [widthMask_eq_mask64 hn]; dsimp only [evalSrem, sdivWordOk, sremWord]
  simp only [beq_false_of_ne (by omega : n ≠ 0), Bool.false_eq_true, ↓reduceIte,
    bne_iff_ne.mpr (by omega : n ≠ 0), Bool.true_and, mask64_shr1_add1 hn0 hn,
    sext64_eq_toInt64_sextWord hn0 hn a, sext64_eq_toInt64_sextWord hn0 hn b]
  cases hb0 : enc (.bits n) b == 0
  · cases enc (.bits n) b == mask64 n
    · simp [bne, hb0]
    · cases enc (.bits n) a == (1 : UInt64) <<< UInt64.ofNat (n - 1) <;> simp [bne, hb0]
  · simp [bne, hb0]

theorem evalSdiv0_eq_sdivWord {n : Nat} (hn0 : 0 < n) (hn : n ≤ 64) (a b : BitVec n) :
    evalSdiv0 (UInt8.ofNat (64 - n)) (widthMask n) (enc (.bits n) a) (enc (.bits n) b) =
      if enc (.bits n) b == 0 then 0 else sdivWord n (enc (.bits n) a) (enc (.bits n) b) := by
  rw [widthMask_eq_mask64 hn]; dsimp only [evalSdiv0, sdivWord]
  simp only [beq_false_of_ne (by omega : n ≠ 0), Bool.false_eq_true, ↓reduceIte,
    sext64_eq_toInt64_sextWord hn0 hn a, sext64_eq_toInt64_sextWord hn0 hn b]

/-! ## Bitwise Counting and Byte-Swap Equivalence (`clz64`, `evalCtz`, `popcnt64`, `bswap64`) -/

private theorem clz64_step {k : Nat} (hk : 0 < k) (hk2 : 2 * k ≤ 64) (x : UInt64)
    (hx0 : 0 < x.toNat) (hx_lt : x.toNat < 2 ^ (2 * k)) :
    let b := x >>> UInt64.ofNat k == 0
    let x' := if b then x else x >>> UInt64.ofNat k
    0 < x'.toNat ∧ x'.toNat < 2 ^ k ∧
    (if b then k else 0) + (k - 1 - x'.toNat.log2) = 2 * k - 1 - x.toNat.log2 := by
  dsimp only
  have hshr : (x >>> UInt64.ofNat k).toNat = x.toNat / 2 ^ k := u64_shr_ofNat x (by omega)
  have hbeq : (x >>> UInt64.ofNat k == 0) = decide (x.toNat < 2 ^ k) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, u64_eq_iff, UInt64.toNat_zero, hshr,
      Nat.div_eq_zero_iff_lt (Nat.pow_pos (by decide)), decide_eq_true_iff]
  by_cases hlt : x.toNat < 2 ^ k
  · simp only [hbeq, decide_eq_true hlt, ↓reduceIte]
    have hlog : x.toNat.log2 < k := (Nat.log2_lt (by omega)).mpr hlt
    exact ⟨hx0, hlt, by omega⟩
  · simp only [hbeq, decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
    have hp : 0 < 2 ^ k := Nat.pow_pos (by decide)
    have hdiv_pos : 0 < x.toNat / 2 ^ k := Nat.div_pos (by omega) hp
    have hdiv_lt : x.toNat / 2 ^ k < 2 ^ k := by
      rw [Nat.div_lt_iff_lt_mul hp, ← Nat.pow_add, show k + k = 2 * k by omega]; exact hx_lt
    have hlog_ge : k ≤ x.toNat.log2 := (Nat.le_log2 (by omega)).mpr (by omega)
    have hlog_lt : x.toNat.log2 < 2 * k := (Nat.log2_lt (by omega)).mpr hx_lt
    have hlog_div : (x.toNat / 2 ^ k).log2 = x.toNat.log2 - k := by
      apply Nat.le_antisymm
      · apply Nat.lt_succ_iff.mp; rw [Nat.log2_lt (by omega), Nat.div_lt_iff_lt_mul hp,
          ← Nat.pow_add, show x.toNat.log2 - k + 1 + k = x.toNat.log2 + 1 by omega]
        exact (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
      · apply (Nat.le_log2 (by omega)).mpr; apply (Nat.le_div_iff_mul_le hp).mpr
        rw [← Nat.pow_add, show x.toNat.log2 - k + k = x.toNat.log2 by omega]
        exact (Nat.le_log2 (by omega)).mp (Nat.le_refl _)
    rw [hshr, hlog_div]; exact ⟨hdiv_pos, hdiv_lt, by omega⟩

private theorem clz64_step_acc {k : Nat} (hk : 0 < k) (hk2 : 2 * k ≤ 64)
    (acc x : UInt64) (hacc : acc.toNat + 2 * k ≤ 64)
    (hx0 : 0 < x.toNat) (hx_lt : x.toNat < 2 ^ (2 * k)) :
    let b := x >>> UInt64.ofNat k == 0
    let acc' := if b then acc + UInt64.ofNat k else acc
    let x' := if b then x else x >>> UInt64.ofNat k
    acc'.toNat + k ≤ 64 ∧ 0 < x'.toNat ∧ x'.toNat < 2 ^ k ∧
    acc'.toNat + (k - 1 - x'.toNat.log2) = acc.toNat + (2 * k - 1 - x.toNat.log2) := by
  dsimp only
  have hs := clz64_step hk hk2 x hx0 hx_lt; dsimp only at hs
  split
  · rename_i hb; simp only [hb, ↓reduceIte] at hs ⊢
    have hadd : (acc + UInt64.ofNat k).toNat = acc.toNat + k := by wnf_omega
    exact ⟨by omega, hs.1, hs.2.1, by omega⟩
  · rename_i hb; simp only [hb, Bool.false_eq_true, ↓reduceIte] at hs ⊢
    exact ⟨by omega, hs.1, hs.2.1, by omega⟩

private theorem clz64_toNat (x : UInt64) :
    (clz64 x).toNat = if x.toNat = 0 then 64 else 64 - (x.toNat.log2 + 1) := by
  by_cases hx0 : x.toNat = 0
  · have hxeq : x = 0 := UInt64.toNat.inj hx0; subst hxeq; decide
  · have hxpos : 0 < x.toNat := Nat.pos_of_ne_zero hx0
    have hxb : (x == 0) = false := by wnf_omega
    unfold clz64; simp only [hxb, Bool.false_eq_true, ↓reduceIte]
    let a1 : UInt64 := if (x >>> 32 == 0) then 32 else 0
    let x1 : UInt64 := if (x >>> 32 == 0) then x else x >>> 32
    let a2 : UInt64 := if (x1 >>> 16 == 0) then a1 + 16 else a1
    let x2 : UInt64 := if (x1 >>> 16 == 0) then x1 else x1 >>> 16
    let a3 : UInt64 := if (x2 >>> 8 == 0) then a2 + 8 else a2
    let x3 : UInt64 := if (x2 >>> 8 == 0) then x2 else x2 >>> 8
    let a4 : UInt64 := if (x3 >>> 4 == 0) then a3 + 4 else a3
    let x4 : UInt64 := if (x3 >>> 4 == 0) then x3 else x3 >>> 4
    let a5 : UInt64 := if (x4 >>> 2 == 0) then a4 + 2 else a4
    let x5 : UInt64 := if (x4 >>> 2 == 0) then x4 else x4 >>> 2
    let a6 : UInt64 := if (x5 >>> 1 == 0) then a5 + 1 else a5
    let x6 : UInt64 := if (x5 >>> 1 == 0) then x5 else x5 >>> 1
    change a6.toNat = if x.toNat = 0 then 64 else 64 - (x.toNat.log2 + 1)
    have s32 : a1.toNat + 32 ≤ 64 ∧ 0 < x1.toNat ∧ x1.toNat < 2 ^ 32 ∧
        a1.toNat + (32 - 1 - x1.toNat.log2) = 0 + (64 - 1 - x.toNat.log2) :=
      clz64_step_acc (k := 32) (by decide) (by decide) 0 x (by decide) hxpos x.toNat_lt_size
    have s16 : a2.toNat + 16 ≤ 64 ∧ 0 < x2.toNat ∧ x2.toNat < 2 ^ 16 ∧
        a2.toNat + (16 - 1 - x2.toNat.log2) = a1.toNat + (32 - 1 - x1.toNat.log2) :=
      clz64_step_acc (k := 16) (by decide) (by decide) a1 x1 s32.1 s32.2.1 s32.2.2.1
    have s8 : a3.toNat + 8 ≤ 64 ∧ 0 < x3.toNat ∧ x3.toNat < 2 ^ 8 ∧
        a3.toNat + (8 - 1 - x3.toNat.log2) = a2.toNat + (16 - 1 - x2.toNat.log2) :=
      clz64_step_acc (k := 8) (by decide) (by decide) a2 x2 s16.1 s16.2.1 s16.2.2.1
    have s4 : a4.toNat + 4 ≤ 64 ∧ 0 < x4.toNat ∧ x4.toNat < 2 ^ 4 ∧
        a4.toNat + (4 - 1 - x4.toNat.log2) = a3.toNat + (8 - 1 - x3.toNat.log2) :=
      clz64_step_acc (k := 4) (by decide) (by decide) a3 x3 s8.1 s8.2.1 s8.2.2.1
    have s2 : a5.toNat + 2 ≤ 64 ∧ 0 < x5.toNat ∧ x5.toNat < 2 ^ 2 ∧
        a5.toNat + (2 - 1 - x5.toNat.log2) = a4.toNat + (4 - 1 - x4.toNat.log2) :=
      clz64_step_acc (k := 2) (by decide) (by decide) a4 x4 s4.1 s4.2.1 s4.2.2.1
    have s1 : a6.toNat + 1 ≤ 64 ∧ 0 < x6.toNat ∧ x6.toNat < 2 ^ 1 ∧
        a6.toNat + (1 - 1 - x6.toNat.log2) = a5.toNat + (2 - 1 - x5.toNat.log2) :=
      clz64_step_acc (k := 1) (by decide) (by decide) a5 x5 s2.1 s2.2.1 s2.2.2.1
    have hlog6 : x6.toNat.log2 = 0 := by
      have : x6.toNat = 1 := by omega
      rw [this]; decide
    have hxlog : x.toNat.log2 < 64 := (Nat.log2_lt hx0).mpr x.toNat_lt_size
    simp only [hx0, ↓reduceIte]; omega

theorem clz64_sub_eq_clzAux {n : Nat} (hn0 : 0 < n) (hn : n ≤ 64) (a : BitVec n) :
    clz64 (enc (.bits n) a) - (UInt8.ofNat (64 - n)).toUInt64 =
      clzAux n (enc (.bits n) a) &&& mask64 n := by
  rw [clzAux_eq hn a]
  have hclz : (clz64 (enc (.bits n) a)).toNat = (64 - n) + (enc (.bits n) a.clz).toNat := by
    rw [clz64_toNat, enc_bits_toNat hn, enc_bits_toNat hn, BitVec.toNat_clz]
    by_cases ha0 : a = 0#n
    · subst ha0; simp; omega
    · have hne : a.toNat ≠ 0 := fun h => ha0 (BitVec.eq_of_toNat_eq h)
      have hlog : a.toNat.log2 < n := (Nat.log2_lt hne).mpr a.isLt
      simp [ha0, hne]; omega
  wnf_omega

private theorem ctzAux_toNat_le : ∀ (k : Nat), k ≤ 64 → ∀ (x : UInt64), (ctzAux k x).toNat ≤ k
  | 0, _, _ => by simp [ctzAux]
  | k + 1, hk, x => by
    dsimp only [ctzAux]; split
    · simp
    · have ih := ctzAux_toNat_le k (by omega) (x >>> 1); wnf_omega

private theorem ctzAux_step_split (k m : Nat) (hk : 0 < k) (hkm : k + m ≤ 64) (x : UInt64) :
    (ctzAux (k + m) x).toNat =
      if (x &&& mask64 k) == 0 then k + (ctzAux m (x >>> UInt64.ofNat k)).toNat
      else (ctzAux k x).toNat := by
  induction k generalizing x with
  | zero => cases hk
  | succ k' ih =>
    rw [show k' + 1 + m = (k' + m) + 1 by omega]; dsimp only [ctzAux]
    cases k' with
    | zero =>
      rw [show mask64 1 = (1 : UInt64) by decide]
      cases hbit : (x &&& (1 : UInt64)) == 0
      · simp [bne, hbit]
      · simp only [bne, hbit, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hle := ctzAux_toNat_le m (by omega) (x >>> 1)
        rw [Nat.zero_add]
        change ((1 : UInt64) + ctzAux m (x >>> 1)).toNat = 1 + (ctzAux m (x >>> 1)).toNat
        wnf_omega
    | succ k'' =>
      have hmask_split : ((x &&& mask64 (k'' + 2)) == 0) =
          (((x &&& (1 : UInt64)) == 0) && (((x >>> 1) &&& mask64 (k'' + 1)) == 0)) := by
        rw [Bool.eq_iff_iff, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq,
          u64_eq_iff, u64_eq_iff, u64_eq_iff, UInt64.toNat_zero,
          and_mask64_toNat (by omega), and_mask64_toNat (by omega),
          show (x &&& (1 : UInt64)).toNat = x.toNat % 2 by wnf_omega,
          show (x >>> (1 : UInt64)).toNat = x.toNat / 2 by wnf_omega]
        have h2p : 2 ^ (k'' + 2) = 2 ^ (k'' + 1) * 2 := Nat.pow_succ 2 (k'' + 1)
        have hdiv : (x.toNat / 2) % 2 ^ (k'' + 1) = (x.toNat % 2 ^ (k'' + 2)) / 2 := by
          conv => rhs; rw [h2p, Nat.mod_mul_left_div_self]
        have hmod2 : x.toNat % 2 = (x.toNat % 2 ^ (k'' + 2)) % 2 :=
          (Nat.mod_mod_of_dvd x.toNat ⟨2 ^ (k'' + 1), by rw [h2p, Nat.mul_comm]⟩).symm
        rw [hdiv, hmod2]; generalize x.toNat % 2 ^ (k'' + 2) = r; omega
      rw [hmask_split]
      cases h0 : (x &&& (1 : UInt64)) == 0
      · simp [bne, h0]
      · simp only [bne, h0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
        have hih := ih (by omega) (by omega) (x >>> 1)
        have hle1 := ctzAux_toNat_le (k'' + 1 + m) (by omega) (x >>> 1)
        have hle2 := ctzAux_toNat_le (k'' + 1) (by omega) (x >>> 1)
        have ha1 : ((1 : UInt64) + ctzAux (k'' + 1 + m) (x >>> 1)).toNat =
            1 + (ctzAux (k'' + 1 + m) (x >>> 1)).toNat := by wnf_omega
        have ha2 : ((1 : UInt64) + ctzAux (k'' + 1) (x >>> 1)).toNat =
            1 + (ctzAux (k'' + 1) (x >>> 1)).toNat := by wnf_omega
        rw [ha1, hih]
        by_cases hk64 : k'' + 2 = 64
        · have hm0 : m = 0 := by omega
          subst hm0
          simp only [show ctzAux 0 (x >>> 1 >>> UInt64.ofNat (k'' + 1)) = 0 from rfl,
            show ctzAux 0 (x >>> UInt64.ofNat (k'' + 2)) = 0 from rfl,
            UInt64.toNat_zero, Nat.add_zero]
          split <;> first | omega | rw [ha2]
        · have hshr_add : (x >>> 1) >>> UInt64.ofNat (k'' + 1) = x >>> UInt64.ofNat (k'' + 2) := by
            apply UInt64.toNat.inj
            rw [u64_shr_ofNat _ (by omega), u64_shr_ofNat _ (by omega),
              show (x >>> (1 : UInt64)).toNat = x.toNat / 2 by wnf_omega,
              Nat.div_div_eq_div_mul, Nat.mul_comm 2 _, ← Nat.pow_succ]
          rw [hshr_add]
          split
          · rw [show k'' + 1 + 1 = k'' + 2 by omega]; omega
          · rw [ha2]

private theorem ctz64_step {k : Nat} (hk : 0 < k) (hk2 : 2 * k ≤ 64) (mk : UInt64)
    (hmk : mk = mask64 k) (acc y : UInt64) (hacc : acc.toNat + 2 * k ≤ 64)
    (hy : 0 < (y &&& mask64 (2 * k)).toNat) :
    let b := y &&& mk == 0
    let acc' := if b then acc + UInt64.ofNat k else acc
    let y' := if b then y >>> UInt64.ofNat k else y
    acc'.toNat + k ≤ 64 ∧ 0 < (y' &&& mask64 k).toNat ∧
    acc'.toNat + (ctzAux k y').toNat = acc.toNat + (ctzAux (2 * k) y).toNat := by
  dsimp only
  have hs := ctzAux_step_split k k hk (by omega : k + k ≤ 64) y
  rw [show k + k = 2 * k by omega, ← hmk] at hs
  have hdiv : (y &&& mask64 (2 * k)).toNat =
      (y &&& mk).toNat + 2 ^ k * ((y >>> UInt64.ofNat k) &&& mask64 k).toNat := by
    rw [hmk, and_mask64_toNat hk2, and_mask64_toNat (by omega), and_mask64_toNat (by omega),
      u64_shr_ofNat _ (by omega), show 2 * k = k + k by omega, Nat.pow_add]
    have h1 : y.toNat % (2 ^ k * 2 ^ k) % 2 ^ k = y.toNat % 2 ^ k :=
      Nat.mod_mod_of_dvd y.toNat ⟨2 ^ k, rfl⟩
    have h2 : (y.toNat % (2 ^ k * 2 ^ k)) / 2 ^ k = (y.toNat / 2 ^ k) % 2 ^ k := by
      rw [Nat.mod_mul_left_div_self]
    rw [← h1, ← h2]; exact (Nat.mod_add_div (y.toNat % (2 ^ k * 2 ^ k)) (2 ^ k)).symm
  split
  · rename_i hb; simp only [hb, ↓reduceIte] at hs
    have hyk0 : (y &&& mk).toNat = 0 := by wnf_omega
    have hadd : (acc + UInt64.ofNat k).toNat = acc.toNat + k := by wnf_omega
    have hpos2 : 0 < ((y >>> UInt64.ofNat k) &&& mask64 k).toNat :=
      Nat.pos_of_ne_zero fun h0 => by rw [hyk0, h0, Nat.mul_zero, Nat.zero_add] at hdiv; omega
    exact ⟨by omega, hpos2, by omega⟩
  · rename_i hb; simp only [hb, Bool.false_eq_true, ↓reduceIte] at hs
    have hyk_pos : 0 < (y &&& mk).toNat :=
      Nat.pos_of_ne_zero fun h0 => hb (beq_iff_eq.mpr (UInt64.toNat.inj h0))
    rw [← hmk]; exact ⟨by omega, hyk_pos, by omega⟩

private theorem ctzAux_64_zero : (ctzAux 64 0).toNat = 64 := by
  have hstep : ∀ k, k ≤ 64 → (ctzAux k 0).toNat = k := by
    intro k hk; induction k with
    | zero => rfl
    | succ k' ih =>
      dsimp only [ctzAux]
      rw [show (0 &&& (1 : UInt64) != 0) = false by decide]
      simp only [Bool.false_eq_true, ↓reduceIte, show ((0 : UInt64) >>> 1) = 0 from rfl]
      have hih := ih (by omega); wnf_omega
  exact hstep 64 (Nat.le_refl 64)

private theorem ctz64_toNat (x : UInt64) : (ctz64 x).toNat = (ctzAux 64 x).toNat := by
  by_cases hx0 : x.toNat = 0
  · have hxeq : x = 0 := UInt64.toNat.inj hx0; subst hxeq
    rw [show (ctz64 0).toNat = 64 by decide, ctzAux_64_zero]
  · have hxpos : 0 < (x &&& mask64 (2 * 32)).toNat := by
      rw [and_mask64_eq_of_lt (by decide) x.toNat_lt_size]; exact Nat.pos_of_ne_zero hx0
    have hxb : (x == 0) = false := by wnf_omega
    unfold ctz64; simp only [hxb, Bool.false_eq_true, ↓reduceIte]
    let a1 : UInt64 := if (x &&& 0x00000000ffffffff == 0) then 32 else 0
    let y1 : UInt64 := if (x &&& 0x00000000ffffffff == 0) then x >>> 32 else x
    let a2 : UInt64 := if (y1 &&& 0x000000000000ffff == 0) then a1 + 16 else a1
    let y2 : UInt64 := if (y1 &&& 0x000000000000ffff == 0) then y1 >>> 16 else y1
    let a3 : UInt64 := if (y2 &&& 0x00000000000000ff == 0) then a2 + 8 else a2
    let y3 : UInt64 := if (y2 &&& 0x00000000000000ff == 0) then y2 >>> 8 else y2
    let a4 : UInt64 := if (y3 &&& 0x000000000000000f == 0) then a3 + 4 else a3
    let y4 : UInt64 := if (y3 &&& 0x000000000000000f == 0) then y3 >>> 4 else y3
    let a5 : UInt64 := if (y4 &&& 0x0000000000000003 == 0) then a4 + 2 else a4
    let y5 : UInt64 := if (y4 &&& 0x0000000000000003 == 0) then y4 >>> 2 else y4
    let a6 : UInt64 := if (y5 &&& 1 == 0) then a5 + 1 else a5
    let y6 : UInt64 := if (y5 &&& 1 == 0) then y5 >>> 1 else y5
    change a6.toNat = (ctzAux 64 x).toNat
    have s32 : a1.toNat + 32 ≤ 64 ∧ 0 < (y1 &&& mask64 32).toNat ∧
        a1.toNat + (ctzAux 32 y1).toNat = 0 + (ctzAux 64 x).toNat :=
      ctz64_step (k := 32) (by decide) (by decide) 0x00000000ffffffff (by decide) 0 x
        (by decide) hxpos
    have s16 : a2.toNat + 16 ≤ 64 ∧ 0 < (y2 &&& mask64 16).toNat ∧
        a2.toNat + (ctzAux 16 y2).toNat = a1.toNat + (ctzAux 32 y1).toNat :=
      ctz64_step (k := 16) (by decide) (by decide) 0x000000000000ffff (by decide) a1 y1
        s32.1 s32.2.1
    have s8 : a3.toNat + 8 ≤ 64 ∧ 0 < (y3 &&& mask64 8).toNat ∧
        a3.toNat + (ctzAux 8 y3).toNat = a2.toNat + (ctzAux 16 y2).toNat :=
      ctz64_step (k := 8) (by decide) (by decide) 0x00000000000000ff (by decide) a2 y2
        s16.1 s16.2.1
    have s4 : a4.toNat + 4 ≤ 64 ∧ 0 < (y4 &&& mask64 4).toNat ∧
        a4.toNat + (ctzAux 4 y4).toNat = a3.toNat + (ctzAux 8 y3).toNat :=
      ctz64_step (k := 4) (by decide) (by decide) 0x000000000000000f (by decide) a3 y3
        s8.1 s8.2.1
    have s2 : a5.toNat + 2 ≤ 64 ∧ 0 < (y5 &&& mask64 2).toNat ∧
        a5.toNat + (ctzAux 2 y5).toNat = a4.toNat + (ctzAux 4 y4).toNat :=
      ctz64_step (k := 2) (by decide) (by decide) 0x0000000000000003 (by decide) a4 y4
        s4.1 s4.2.1
    have s1 : a6.toNat + 1 ≤ 64 ∧ 0 < (y6 &&& mask64 1).toNat ∧
        a6.toNat + (ctzAux 1 y6).toNat = a5.toNat + (ctzAux 2 y5).toNat :=
      ctz64_step (k := 1) (by decide) (by decide) 1 (by decide) a5 y5 s2.1 s2.2.1
    have hctz1 : (ctzAux 1 y6).toNat = 0 := by
      dsimp only [ctzAux]
      have hy6 : 0 < (y6 &&& (1 : UInt64)).toNat := by
        simpa [show (mask64 1 : UInt64) = 1 by decide] using s1.2.1
      have hne : (y6 &&& (1 : UInt64) != 0) = true := by wnf_omega
      simp [hne]
    omega

theorem evalCtz_eq_ctzAux {n : Nat} (hn0 : 0 < n) (hn : n ≤ 64) (a : BitVec n) :
    evalCtz (UInt8.ofNat n) (enc (.bits n) a) = ctzAux n (enc (.bits n) a) &&& mask64 n := by
  rw [ctzAux_eq hn a]; dsimp only [evalCtz]
  have ha_lt : (enc (.bits n) a).toNat < 2 ^ n := by rw [enc_bits_toNat hn]; exact a.isLt
  have hc_lt : (enc (.bits n) a.reverse.clz).toNat ≤ n := by
    rw [enc_bits_toNat hn, BitVec.toNat_clz]; split <;> omega
  by_cases ha0 : a = 0#n
  · subst ha0
    have h0 : enc (.bits n) (0#n) = 0 := by apply UInt64.toNat.inj; simp [enc_bits_toNat hn]
    have hrev : (0#n : BitVec n).reverse = 0#n := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_eq_getElem hi, BitVec.getElem_reverse]
      simp [BitVec.getElem_zero]
    have hclz0 : enc (.bits n) (0#n : BitVec n).clz = UInt64.ofNat n := by
      apply UInt64.toNat.inj
      rw [enc_bits_toNat hn, BitVec.toNat_clz, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      simp
    rw [h0, hrev, show ctz64 0 = 64 by decide, hclz0, u8_toUInt64_ofNat (by omega : n < 256)]
    by_cases hn64 : n = 64
    · subst hn64; decide
    · simp [show (64 : UInt64) > UInt64.ofNat n by wnf_omega]
  · have ha_pos : 0 < (enc (.bits n) a).toNat := by
      rw [enc_bits_toNat hn]; exact Nat.pos_of_ne_zero (fun h => ha0 (BitVec.eq_of_toNat_eq h))
    have hmask_ne : (enc (.bits n) a &&& mask64 n) ≠ 0 := by
      rw [and_mask64_eq_of_lt hn ha_lt]; intro hc; rw [hc] at ha_pos; simp at ha_pos
    have hctz_eq : (ctz64 (enc (.bits n) a)).toNat = (ctzAux n (enc (.bits n) a)).toNat := by
      rw [ctz64_toNat]
      have hsp := ctzAux_step_split n (64 - n) hn0 (by omega) (enc (.bits n) a)
      rw [Nat.add_sub_cancel' hn, beq_false_of_ne hmask_ne] at hsp; simpa using hsp
    have hctz_enc : ctz64 (enc (.bits n) a) = enc (.bits n) a.reverse.clz := by
      apply UInt64.toNat.inj
      have h1 := congrArg UInt64.toNat (ctzAux_eq hn a)
      rw [and_mask64_toNat hn, Nat.mod_eq_of_lt
        (Nat.lt_of_le_of_lt (ctzAux_toNat_le n hn _) Nat.lt_two_pow_self), ← hctz_eq] at h1
      exact h1
    rw [hctz_enc, u8_toUInt64_ofNat (by omega : n < 256)]
    simp [show ¬ (enc (.bits n) a.reverse.clz > UInt64.ofNat n) by wnf_omega]

end LeanQbe.T.FastInterp
