/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Cutsat.RuleSemantics
public import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit

/-!
# Shared Arithmetic, Memory-Slicing & Decoder Lemmas (`GrindCheckers.Cutsat.ProofsCommon`)

Reusable pure proof helpers (`<= std3`, zero `sorry`) for both Mode 0 (`i64`/`i128`) and Mode 1
(`LcnfC0BigNum`) WP proofs:
- Signed-magnitude `BitVec 64` arithmetic (`bv64_signed_mag`, `bv64_neg_toInt`,
  `bv64_add_no_ovf_toInt`, `bv64_umul128_nat`, `bv64_addc_nat`, `bv64_subb_nat`,
  `bv64_emod_of_neg_mag`)
- `array64` slicing, single-cell extraction, and `bytes`/`region` ↔ `array64` conversions
- `decodeFastFact`, `decodeFastFacts`, `decodeBnFact`, `sbnSlotWf` preservation lemmas
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.Cutsat

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.GrindCheckers.Common
open Int.Internal.Linear (Context)

export Common (bv64_signed_mag bv64_add_no_ovf_toInt bv64_neg_toInt
  bv64_toInt_of_lt_pow63 bv64_neg_mag_toInt bv64_neg_add_one_toInt
  bv64_umul128_eq neg_emod_eq array64_split_at array64_slice_out array64_slice_in
  array64_cell_out array64_cell_in exists_words64
  region_to_array64_tail array64_tail_to_region
  toNat_ofNat_lt64 bv64_mul8_div8 nat_mul8_div8 bv64_add_toNat bv64_add1_toNat
  bv64_add_mul8_div8 bv64_add3_mul8_div8 addr_mul8 addr_mul8_add
  getD_set_self getD_set_ne getD_eq_getElem getElem_eq_getD)

/-- `array64 p ws` equals `bytes p (bytes64 ws)`. -/
public theorem array64_eq_bytes_lia (p : BitVec 64) (ws : List (BitVec 64))
    (h : 8 * ws.length ≤ 2 ^ 64) : array64 p ws = bytes p (bytes64 ws) :=
  Common.array64_eq_bytes p ws h

/-! ## 1. Decoder Preservation Lemmas -/

public theorem decodeFastFact_coeffs_length (fs : List (BitVec 64)) (nVars stride idx : Nat) :
    (decodeFastFact fs nVars stride idx).coeffs.length = nVars := by
  simp [decodeFastFact]

private theorem decodeFastFact_eq_of_region (fs fs' : List (BitVec 64)) (nVars stride idx : Nat)
    (h : ∀ k, k < stride → fs'.getD (idx * stride + k) 0#64 = fs.getD (idx * stride + k) 0#64)
    (hs : stride = nVars + 3) :
    decodeFastFact fs' nVars stride idx = decodeFastFact fs nVars stride idx := by
  unfold decodeFastFact
  dsimp only
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  have h2 := h 2 (by omega)
  simp only [Nat.add_zero] at h0
  rw [h0, h1, h2]
  congr 1
  apply List.map_congr_left
  intro v hv
  have hvlt : v < nVars := List.mem_range.mp hv
  have hk := h (3 + v) (by omega)
  exact congrArg BitVec.toInt (by simpa [Nat.add_assoc] using hk)

private theorem decodeFastFacts_getD (fs : List (BitVec 64)) (nVars stride maxFacts i : Nat)
    (hi : i < maxFacts) :
    (decodeFastFacts fs nVars stride maxFacts).getD i ⟨99, 0, 0, []⟩ =
      decodeFastFact fs nVars stride i := by
  unfold decodeFastFacts
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

private theorem decodeFastBStack_getD (bs : List (BitVec 64)) (nVars stride maxDepth j : Nat)
    (hj : j < maxDepth) :
    (decodeFastBStack bs nVars stride maxDepth).getD j ⟨0, ⟨99, 0, 0, []⟩⟩ =
      decodeFastFrame bs nVars stride j := by
  unfold decodeFastBStack
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  rfl

private theorem decodeFastBStack_length (bs : List (BitVec 64)) (nVars stride maxDepth : Nat) :
    (decodeFastBStack bs nVars stride maxDepth).length = maxDepth := by
  simp [decodeFastBStack]

private theorem decodeBnFact_coeffs_length (fs : List (BitVec 64)) (nVars ss fstr idx : Nat) :
    (decodeBnFact fs nVars ss fstr idx).coeffs.length = nVars := by
  simp [decodeBnFact]

private theorem decodeBnFacts_getD (fs : List (BitVec 64)) (nVars ss fstr maxFacts i : Nat)
    (hi : i < maxFacts) :
    (decodeBnFacts fs nVars ss fstr maxFacts).getD i ⟨99, 0, 0, []⟩ =
      decodeBnFact fs nVars ss fstr i := by
  unfold decodeBnFacts
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

private theorem decodeBnBStack_getD (bs : List (BitVec 64)) (nVars ss fstr maxDepth j : Nat)
    (hj : j < maxDepth) :
    (decodeBnBStack bs nVars ss fstr maxDepth).getD j ⟨0, ⟨99, 0, 0, []⟩⟩ =
      decodeBnFrame bs nVars ss fstr j := by
  unfold decodeBnBStack
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  rfl

private theorem decodeBnBStack_length (bs : List (BitVec 64)) (nVars ss fstr maxDepth : Nat) :
    (decodeBnBStack bs nVars ss fstr maxDepth).length = maxDepth := by
  simp [decodeBnBStack]

/-! ## 2. Shared Cutsat `BitVec 64`, `List`, Meta, & WP Helpers -/

public theorem arg_val_var {t : Ty} (x : Val t) : Arg.val (.var x) = x := rfl
public theorem arg_val_imm {t : Ty} (c : Val t) : Arg.val (.imm c) = c := rfl

public theorem bv64_eq1 {r : BitVec 64} (h01 : r = 0#64 ∨ r = 1#64) (hne : r ≠ 0#64) :
    r = 1#64 := h01.resolve_left hne

public theorem bv64_ult_true {a b : BitVec 64} (h : BitVec.ult a b = true) :
    a.toNat < b.toNat := of_decide_eq_true h

public theorem bv64_ult_false {a b : BitVec 64} (h : BitVec.ult a b = false) :
    b.toNat ≤ a.toNat := Nat.le_of_not_lt (of_decide_eq_false h)

public theorem bv64_add_k_toNat (a : BitVec 64) (k : Nat) (h : a.toNat + k < 2 ^ 64) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, toNat_ofNat_lt64 (by omega), Nat.mod_eq_of_lt h]

public theorem bv64_add_k_mul8_div8 (a : BitVec 64) (k : Nat) (h : a.toNat + k < 2 ^ 60) :
    ((a + BitVec.ofNat 64 k) * 8#64).toNat / 8 = a.toNat + k := by
  have hk := toNat_ofNat_lt64 (n := k) (by omega)
  have h1 := bv64_add_mul8_div8 a (BitVec.ofNat 64 k) (by rw [hk]; exact h)
  rwa [hk] at h1

public theorem nat_add_k_mul8_div8 (a k : Nat) (h : a + k < 2 ^ 60) :
    (a + k) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 = a + k := by
  rw [Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))]
  exact nat_mul8_div8 (a + k) h

public theorem bv_mul8_div8 {x : BitVec 64} {n : Nat} (hx : x.toNat = n) (hlt : n < 2 ^ 58) :
    (x * 8#64).toNat / 8 = n ∧ x.toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8 = n ∧
    ((x + 1#64) * 8#64).toNat / 8 = n + 1 ∧ ((x + 2#64) * 8#64).toNat / 8 = n + 2 :=
  ⟨hx ▸ bv64_mul8_div8 x (by omega), hx ▸ nat_mul8_div8 n (by omega),
   hx ▸ bv64_add_k_mul8_div8 x 1 (by omega), hx ▸ bv64_add_k_mul8_div8 x 2 (by omega)⟩

public theorem bv64_mul_toNat (a b : BitVec 64) (h : a.toNat * b.toNat < 2 ^ 64) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt h]

public theorem bv64_step_le {x n : BitVec 64} (hlt : x.toNat < n.toNat) (hn : n.toNat < 2 ^ 60) :
    (x + 1#64).toNat ≤ n.toNat := by
  change (x + 1).toNat ≤ n.toNat; rw [bv64_add1_toNat x (by omega)]; exact hlt

public theorem bv64_step_sub_lt {x n : BitVec 64} (hlt : x.toNat < n.toNat)
    (hn : n.toNat < 2 ^ 60) : n.toNat - (x + 1#64).toNat < n.toNat - x.toNat := by
  change n.toNat - (x + 1).toNat < n.toNat - x.toNat; rw [bv64_add1_toNat x (by omega)]; omega

public theorem mul_step_le {a b k : Nat} (h : a < b) : a * k + k ≤ b * k :=
  Nat.succ_mul a k ▸ Nat.mul_le_mul_right k h

public theorem dvd_of_emod_zero {a g : Int} (h : a.emod g = 0) : g ∣ a :=
  Int.dvd_iff_emod_eq_zero.mpr h

public theorem getD0_set_self (ws : List (BitVec 64)) (k : Nat) (v : BitVec 64)
    (hk : k < ws.length) : (ws.set k v).getD k 0#64 = v :=
  getD_set_self ws k v 0#64 hk

public theorem getD0_set_ne (ws : List (BitVec 64)) (k j : Nat) (v : BitVec 64) (hne : j ≠ k) :
    (ws.set k v).getD j 0#64 = ws.getD j 0#64 :=
  getD_set_ne ws k j v 0#64 hne

public theorem getD0_eq_getElem (ws : List (BitVec 64)) (k : Nat) (hk : k < ws.length) :
    ws.getD k 0#64 = ws[k] :=
  getD_eq_getElem ws k 0#64 hk

public theorem getElem_eq_idx64 (xs : List (BitVec 64)) {a b : Nat}
    (ha : a < xs.length) (hb : b < xs.length) (h : a = b) : xs[a] = xs[b] := by
  subst h; rfl

public theorem list_set01_eq {α : Type _} (xs : List α) (a b : α) (h : 2 ≤ xs.length) :
    (xs.set 0 a).set 1 b = a :: b :: xs.drop 2 := by
  cases xs with | nil => simp at h | cons _ r => cases r with | nil => simp at h | cons _ _ => rfl

public theorem list_set012_eq {α : Type _} (xs : List α) (a b c : α) (h : 3 ≤ xs.length) :
    ((xs.set 0 a).set 1 b).set 2 c = a :: b :: c :: xs.drop 3 := by
  cases xs with
  | nil => simp at h
  | cons _ r1 =>
    cases r1 with
    | nil => simp at h
    | cons _ r2 => cases r2 with | nil => simp at h | cons _ _ => rfl

public theorem list_set8_eq (xs : List (BitVec 64)) (v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 64)
    (h : xs.length = 8) :
    ((((((((xs.set 0 v0).set 1 v1).set 2 v2).set 3 v3).set 4 v4).set 5 v5).set 6 v6).set 7 v7) =
      [v0, v1, v2, v3, v4, v5, v6, v7] := by
  match xs, h with | [_, _, _, _, _, _, _, _], _ => rfl

public theorem list_set12_eq (xs : List (BitVec 64))
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 : BitVec 64) (h : xs.length = 16) :
    ((((((((((((xs.set 0 v0).set 1 v1).set 2 v2).set 3 v3).set 4 v4).set 5 v5).set 6 v6).set
      7 v7).set 8 v8).set 9 v9).set 10 v10).set 11 v11) =
      v0 :: v1 :: v2 :: v3 :: v4 :: v5 :: v6 :: v7 :: v8 :: v9 :: v10 :: v11 :: xs.drop 12 := by
  match xs, h with | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ => rfl

private theorem evalTermsList_add_c (ctx : Context) :
    ∀ (c : Int) (ts : List (Nat × Int)), evalTermsList ctx c ts = c + evalTermsList ctx 0 ts
  | c, [] => (Int.add_zero c).symm
  | c, (_, _) :: rest => by
    simp only [evalTermsList, evalTermsList_add_c ctx c rest]
    exact Int.add_left_comm _ c _

public theorem fact_holds_of_hyp (ctx : Context) (f : Fact) (h : LiaHyp)
    (hkind : f.kind = h.kind) (hkindLe : h.kind ≤ 2) (hdivPos : h.kind = 2 → 0 < h.div)
    (hdiv : f.div = Int.ofNat h.div) (hconst : f.const = h.const)
    (hdot : dotEval ctx f.coeffs = evalTermsList ctx 0 h.terms)
    (hholds : h.holds ctx) : f.holds ctx := by
  have heval : f.eval ctx = evalTermsList ctx h.const h.terms := by
    unfold Fact.eval; rw [hconst, evalTermsList_add_c ctx h.const h.terms, hdot]
  unfold Fact.holds; unfold LiaHyp.holds at hholds; dsimp only at hholds
  rw [hkind, hdiv, heval]
  by_cases h0 : h.kind = 0
  · simp [h0] at hholds ⊢; exact hholds
  · by_cases h1 : h.kind = 1
    · simp [h1] at hholds ⊢; exact hholds
    · have h2 : h.kind = 2 := by omega
      simp [h2] at hholds ⊢; exact ⟨by have := hdivPos h2; omega, hholds⟩

public theorem parseProbW_of_hyps (ps : List (BitVec 64)) (nVars nHyps : Nat)
    (hyps : List LiaHyp) (off : Nat) (hps2 : 2 ≤ ps.length)
    (hmagic : (ps.getD 0 0#64).toNat % 2 ^ 32 = LIA_PROB_MAGIC)
    (hnvEq : (ps.getD 0 0#64).toNat / 2 ^ 32 = nVars)
    (hnhEq : (ps.getD 1 0#64).toNat = nHyps)
    (hparse : parseHypsW ps nVars 2 nHyps = some (hyps, off)) :
    parseProbW ps = some (nVars, hyps) := by
  unfold parseProbW
  rw [ite_eq_left_of_eq_true _ _ (eq_true hps2), ite_eq_left_of_eq_true _ _ (eq_true hmagic),
    hnvEq, hnhEq, hparse]

public theorem prob_magic_div (w0 : BitVec 64)
    (hlo : w0 &&& 0xFFFFFFFF#64 = BitVec.ofNat 64 LIA_PROB_MAGIC) :
    w0.toNat % 2 ^ 32 = LIA_PROB_MAGIC ∧
    (w0 >>> 32#64).toNat = w0.toNat / 2 ^ 32 := by
  have h1 : w0.toNat % 2 ^ 32 = LIA_PROB_MAGIC := by
    have ha := congrArg BitVec.toNat hlo
    rw [BitVec.toNat_and] at ha
    have hmask : (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 := rfl
    have hnat := Nat.and_two_pow_sub_one_eq_mod w0.toNat 32
    rwa [hmask, hnat] at ha
  have h2 : (w0 >>> 32#64).toNat = w0.toNat / 2 ^ 32 := by
    change (w0 >>> (32 : Nat)).toNat = w0.toNat / 2 ^ 32
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact ⟨h1, h2⟩

public theorem fast_meta_idx (ms : List (BitVec 64)) (h : ms.length = 8) :
    ms[0]'(by omega) = ms.getD 0 0#64 ∧ ms[0 / 8]'(by omega) = ms.getD 0 0#64 ∧
    ms[8 / 8]'(by omega) = ms.getD 1 0#64 ∧ ms[16 / 8]'(by omega) = ms.getD 2 0#64 ∧
    ms[24 / 8]'(by omega) = ms.getD 3 0#64 ∧ ms[32 / 8]'(by omega) = ms.getD 4 0#64 ∧
    ms[40 / 8]'(by omega) = ms.getD 5 0#64 ∧ ms[48 / 8]'(by omega) = ms.getD 6 0#64 ∧
    ms[56 / 8]'(by omega) = ms.getD 7 0#64 :=
  have g : ∀ k (hk : k < 8), ms[k]'(by omega) = ms.getD k 0#64 := fun k hk =>
    (getD0_eq_getElem ms k (by omega)).symm
  let g0 := g 0 (by decide)
  ⟨g0, g0, g 1 (by decide), g 2 (by decide), g 3 (by decide),
   g 4 (by decide), g 5 (by decide), g 6 (by decide), g 7 (by decide)⟩

public theorem fast_meta_set16_post (ms ms' : List (BitVec 64)) (offNew : BitVec 64)
    (nFacts maxFacts csLen : Nat)
    (hmsLen : ms.length = 8) (hnf : (ms.getD 1 0#64).toNat = nFacts)
    (hnfLt : nFacts < maxFacts) (hmfLe : maxFacts ≤ 65536)
    (hoffGe : (ms.getD 6 0#64).toNat ≤ offNew.toNat) (hoffLe : offNew.toNat ≤ csLen)
    (hms'Eq : ms' = (ms.set 1 (ms[1]'(by omega) + 1#64)).set 6 offNew) :
    (ms'.getD 0 0#64 = ms.getD 0 0#64 ∧ ms'.getD 2 0#64 = ms.getD 2 0#64 ∧
      ms'.getD 4 0#64 = ms.getD 4 0#64 ∧ ms'.getD 5 0#64 = ms.getD 5 0#64) ∧
    ms'.getD 3 0#64 = ms.getD 3 0#64 ∧
    (ms'.getD 1 0#64).toNat = nFacts + 1 ∧
    (ms.getD 6 0#64).toNat ≤ (ms'.getD 6 0#64).toNat ∧
    (ms'.getD 6 0#64).toNat ≤ csLen := by
  have h1g : (ms.set 1 (ms[1]'(by omega) + 1#64)).length = 8 := by rw [List.length_set, hmsLen]
  have h1e : ms[1]'(by omega) = ms.getD 1 0#64 := (getD0_eq_getElem ms 1 (by omega)).symm
  have hk : ∀ k, k ≠ 6 → k ≠ 1 →
      ((ms.set 1 (ms[1]'(by omega) + 1#64)).set 6 offNew).getD k 0#64 = ms.getD k 0#64 :=
    fun k h6 h1 => by rw [getD0_set_ne _ _ _ _ h6, getD0_set_ne _ _ _ _ h1]
  rw [hms'Eq]
  refine ⟨⟨hk 0 (by decide) (by decide), hk 2 (by decide) (by decide),
      hk 4 (by decide) (by decide), hk 5 (by decide) (by decide)⟩,
    hk 3 (by decide) (by decide), ?_, ?_, ?_⟩
  · rw [getD0_set_ne _ _ _ _ (by decide), getD0_set_self _ _ _ (by omega), h1e]
    change (ms.getD 1 0#64 + 1).toNat = nFacts + 1
    rw [bv64_add1_toNat _ (by omega), hnf]
  · rw [getD0_set_self _ _ _ (by omega)]; exact hoffGe
  · rw [getD0_set_self _ _ _ (by omega)]; exact hoffLe

public theorem fast_slot_mul_props (nfBv stBv : BitVec 64)
    (nVars nFacts maxFacts stride fsLen : Nat)
    (hnvLe : nVars ≤ 65536) (hmfLe : maxFacts ≤ 65536) (hstrEq : stride = nVars + 3)
    (hnfLt : nFacts < maxFacts) (hfsLen : fsLen = maxFacts * stride)
    (hnfBv : nfBv.toNat = nFacts) (hstBv : stBv.toNat = stride) :
    (nfBv * stBv).toNat = nFacts * stride ∧
    nFacts * stride + stride ≤ fsLen ∧
    ((nfBv * stBv) * 8#64).toNat / 8 = nFacts * stride ∧
    ((nfBv * stBv + 1#64) * 8#64).toNat / 8 = nFacts * stride + 1 ∧
    ((nfBv * stBv + 2#64) * 8#64).toNat / 8 = nFacts * stride + 2 := by
  have hm := mul_step_le (k := stride) hnfLt
  have hbd : maxFacts * stride < 2 ^ 35 := by
    have h1 := Nat.mul_le_mul hmfLe (show stride ≤ 65539 by omega); omega
  have hmul : (nfBv * stBv).toNat = nFacts * stride := by
    rw [bv64_mul_toNat _ _ (by rw [hnfBv, hstBv]; omega), hnfBv, hstBv]
  have hdiv := bv_mul8_div8 hmul (by omega)
  exact ⟨hmul, by omega, hdiv.1, hdiv.2.2.1, hdiv.2.2.2⟩

public abbrev opAdd (a b : Arg Val i64) : Op Val [i64] :=
  { sig := [i64, i64], code := OpCode.add i64, args := (a, b, ()) }
public abbrev opMul (a b : Arg Val i64) : Op Val [i64] :=
  { sig := [i64, i64], code := OpCode.mul i64, args := (a, b, ()) }
public abbrev opCmp (c : CmpOp) (a b : Arg Val i64) : Op Val [Ty.bool] :=
  { sig := [i64, i64], code := OpCode.cmp c i64 Ty.bool rfl, args := (a, b, ()) }
public abbrev eDivRet0 : Expr Val Cont [i64] := Expr.ret (.imm (t := i64) 0, ())

public theorem wp_ult_jnz {Γ : Env} {Q : Post [i64]} {X : XPost} {a b : BitVec 64}
    {t e : Expr Val Cont [i64]} {m : Mem 64}
    (ht : a.toNat < b.toNat → wp Γ Q X t m) (hf : b.toNat ≤ a.toNat → wp Γ Q X e m) :
    wp Γ Q X (Expr.let_ (opCmp .ult (.var a) (.var b)) fun c => Expr.jnz (.var c.fst) t e) m :=
  ⟨fun h => ht (of_decide_eq_true (by exact h)),
   fun h => hf (Nat.le_of_not_lt (of_decide_eq_false (by exact h)))⟩

public theorem wp_eq_imm_jnz {Γ : Env} {Q : Post [i64]} {X : XPost} {a b : BitVec 64}
    {t e : Expr Val Cont [i64]} {m : Mem 64}
    (ht : a = b → wp Γ Q X t m) (hf : a ≠ b → wp Γ Q X e m) :
    wp Γ Q X (Expr.let_ (opCmp .eq (.var a) (.imm b)) fun c => Expr.jnz (.var c.fst) t e) m :=
  ⟨fun h => ht (of_decide_eq_true (by exact h)),
   fun h => hf (of_decide_eq_false (by exact h))⟩

public theorem wp_ne_imm_jnz {Γ : Env} {Q : Post [i64]} {X : XPost} {a b : BitVec 64}
    {t e : Expr Val Cont [i64]} {m : Mem 64}
    (ht : a ≠ b → wp Γ Q X t m) (hf : a = b → wp Γ Q X e m) :
    wp Γ Q X (Expr.let_ (opCmp .ne (.var a) (.imm b)) fun c => Expr.jnz (.var c.fst) t e) m :=
  ⟨fun h => ht (of_decide_eq_true (by exact h)),
   fun h => hf (Decidable.of_not_not (of_decide_eq_false (by exact h)))⟩

public theorem wp_ugt_imm_jnz {Γ : Env} {Q : Post [i64]} {X : XPost} {a b : BitVec 64}
    {t e : Expr Val Cont [i64]} {m : Mem 64}
    (ht : b.toNat < a.toNat → wp Γ Q X t m) (hf : a.toNat ≤ b.toNat → wp Γ Q X e m) :
    wp Γ Q X (Expr.let_ (opCmp .ugt (.var a) (.imm b)) fun c => Expr.jnz (.var c.fst) t e) m :=
  ⟨fun h => ht (of_decide_eq_true (by exact h)),
   fun h => hf (Nat.le_of_not_lt (of_decide_eq_false (by exact h)))⟩

/-! ## 3. Mode 0 `FastLayout` Bound Lemmas & `signedInt` Bridge -/

/-- Pre-validated Mode 0 (`I64`) dimension & stride bundle eliminating inline `omega` chains. -/
public structure FastLayout where
  nVars : Nat
  nFacts : Nat
  maxFacts : Nat
  sp : Nat
  maxDepth : Nat
  stride : Nat
  hnvLe : nVars ≤ 65536
  hmfLe : maxFacts ≤ 65536
  hmdLe : maxDepth ≤ 4096
  hmf1 : 1 ≤ maxFacts
  hnfLe : nFacts ≤ maxFacts
  hspLe : sp ≤ maxDepth
  hstrEq : stride = nVars + 3

@[expose] public def FastLayout.coeff (L : FastLayout) : GrindScalarCoeff :=
  .i64 L.nVars L.maxFacts L.maxDepth L.stride

public theorem FastLayout.stride_le (L : FastLayout) : L.stride ≤ 65539 := by
  have := L.hnvLe; have := L.hstrEq; omega

public theorem FastLayout.maxFacts_stride_lt (L : FastLayout) :
    L.maxFacts * L.stride < 2 ^ 35 := by
  have := Nat.mul_le_mul L.hmfLe L.stride_le; omega

public theorem FastLayout.fact_base_bounds (L : FastLayout) (idxBv stBv : BitVec 64)
    (fsLen : Nat) (hidxLt : idxBv.toNat < L.maxFacts) (hstBv : stBv.toNat = L.stride)
    (hfsLen : fsLen = L.maxFacts * L.stride) :
    (idxBv * stBv).toNat = idxBv.toNat * L.stride ∧
    idxBv.toNat * L.stride + L.stride ≤ fsLen ∧
    idxBv.toNat * L.stride < 2 ^ 40 ∧
    ((idxBv * stBv) * 8#64).toNat / 8 = idxBv.toNat * L.stride ∧
    ((idxBv * stBv + 1#64) * 8#64).toNat / 8 = idxBv.toNat * L.stride + 1 ∧
    ((idxBv * stBv + 2#64) * 8#64).toNat / 8 = idxBv.toNat * L.stride + 2 := by
  have ⟨hmul, hbnd, h0, h1, h2⟩ := fast_slot_mul_props idxBv stBv L.nVars idxBv.toNat
    L.maxFacts L.stride fsLen L.hnvLe L.hmfLe L.hstrEq hidxLt hfsLen rfl hstBv
  have hlt := L.maxFacts_stride_lt
  exact ⟨hmul, hbnd, by omega, h0, h1, h2⟩

public theorem FastLayout.bstack_base_bounds (L : FastLayout) (jBv stBv : BitVec 64)
    (bsLen : Nat) (hjLt : jBv.toNat < L.maxDepth) (hstBv : stBv.toNat = L.stride)
    (hbsLen : bsLen = L.maxDepth * (L.stride + 1)) :
    (stBv + 1#64).toNat = L.stride + 1 ∧
    (jBv * (stBv + 1#64)).toNat = jBv.toNat * (L.stride + 1) ∧
    jBv.toNat * (L.stride + 1) + (L.stride + 1) ≤ bsLen ∧
    jBv.toNat * (L.stride + 1) < 2 ^ 40 := by
  have hstrLe := L.stride_le; have hmdLe := L.hmdLe
  have hbstr : (stBv + 1#64).toNat = L.stride + 1 :=
    (bv64_add1_toNat stBv (by omega)).trans (congrArg (· + 1) hstBv)
  have hbd : L.maxDepth * (L.stride + 1) < 2 ^ 35 := by
    have := Nat.mul_le_mul hmdLe (show L.stride + 1 ≤ 65540 by omega); omega
  have hm := mul_step_le (k := L.stride + 1) hjLt
  have hmul : (jBv * (stBv + 1#64)).toNat = jBv.toNat * (L.stride + 1) := by
    rw [bv64_mul_toNat _ _ (by rw [hbstr]; omega), hbstr]
  exact ⟨hbstr, hmul, by omega, by omega⟩

public theorem bv64_toSignedInt (x : BitVec 64) (hneMin : x ≠ 0x8000000000000000#64) :
    let neg := decide ((x >>> 63#64) ≠ 0#64)
    let mag := if (x >>> 63#64) ≠ 0#64 then 0#64 - x else x
    mag.toNat < 2 ^ 63 ∧ x.toInt = signedInt neg mag.toNat := by
  have ⟨h01, hmagLt, hint⟩ := bv64_signed_mag x hneMin
  refine ⟨hmagLt, ?_⟩
  rw [hint]
  rcases h01 with h0 | h1
  · simp [signedInt, h0]
  · have h10 : (1#64 : BitVec 64) ≠ 0#64 := by decide
    simp [signedInt, h1, h10]

public theorem bv64_pos_of_ne0 {c : BitVec 64} (hne0 : c ≠ 0#64) : 0 < c.toNat :=
  Nat.pos_of_ne_zero fun h0 => hne0 (BitVec.eq_of_toNat_eq h0)

public theorem bv64_sub1_toNat {x : BitVec 64} (hpos : 0 < x.toNat) :
    (x - 1#64).toNat = x.toNat - 1 := by
  have hlt := x.isLt; rw [BitVec.toNat_sub]; change (2 ^ 64 - 1 + x.toNat) % 2 ^ 64 = _; omega

public theorem decodeFastFact_set_ge (fs : List (BitVec 64))
    (nVars stride lim off : Nat) (v : BitVec 64) (hstr : stride = nVars + 3)
    (hge : lim * stride ≤ off) :
    ∀ idx, idx < lim →
      decodeFastFact (fs.set off v) nVars stride idx = decodeFastFact fs nVars stride idx := by
  intro idx hidx
  refine decodeFastFact_eq_of_region _ _ _ _ _ (fun k hk => ?_) hstr
  have hle : (idx + 1) * stride ≤ lim * stride := Nat.mul_le_mul_right stride hidx
  rw [Nat.succ_mul] at hle
  exact getD0_set_ne fs off (idx * stride + k) v (by omega)

public theorem decodeFastFrame_set_ge (bs : List (BitVec 64))
    (nVars stride lim off : Nat) (v : BitVec 64) (hstr : stride = nVars + 3)
    (hge : lim * (stride + 1) ≤ off) :
    ∀ j, j < lim →
      decodeFastFrame (bs.set off v) nVars stride j = decodeFastFrame bs nVars stride j := by
  intro j hj
  have hle : (j + 1) * (stride + 1) ≤ lim * (stride + 1) := Nat.mul_le_mul_right _ hj
  rw [Nat.succ_mul] at hle
  have hget : ∀ k, k < stride + 1 →
      (bs.set off v).getD (j * (stride + 1) + k) 0#64 = bs.getD (j * (stride + 1) + k) 0#64 :=
    fun k hk => getD0_set_ne bs off _ v (by omega)
  unfold decodeFastFrame; dsimp only
  have h0 := hget 0 (by omega); simp only [Nat.add_zero] at h0
  rw [h0, hget 1 (by omega), hget 2 (by omega), hget 3 (by omega)]; congr 2
  refine List.map_congr_left fun u hu => ?_
  have huN : u < nVars := List.mem_range.mp hu
  exact congrArg BitVec.toInt (Nat.add_assoc (j * (stride + 1)) 4 u ▸ hget (4 + u) (by omega))

/-! ## 4. Shared `BitVec`, `List`, Slice & Separation-Logic Reassociation Helpers -/

public theorem bv01_of_toNat {x : BitVec 64} (h : x.toNat = 0 ∨ x.toNat = 1) :
    x = 0#64 ∨ x = 1#64 :=
  h.imp BitVec.eq_of_toNat_eq BitVec.eq_of_toNat_eq

public theorem sep_rot2 {A B R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ R) m) : (B ⋆ A ⋆ R) m := by
  rwa [sep_comm A B] at h

public theorem sep_assoc_l3 {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C)) m) : (A ⋆ B ⋆ C) m := by
  rwa [← sep_assoc] at h

public theorem sep_assoc_r3 {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C) m) : (A ⋆ (B ⋆ C)) m := by
  rwa [sep_assoc] at h

end LeanQbe.T.Examples.GrindCheckers.Cutsat
