/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Cutsat.RuleSemantics
public import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
public import LeanQbe.T.Logic.FrameCalcExt.SimpRecipe

/-!
# Shared Arithmetic, Memory-Slicing & Decoder Lemmas (`GrindCheckers.Cutsat.ProofsCommon`)
Reusable pure proof helpers (`<= std3`, zero `sorry`) for Mode 0 (`i64`/`i128`) and Mode 1
(`LcnfC0BigNum`) WP proofs: signed-magnitude `BitVec 64`, `array64` slicing, and decoder lemmas.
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
  getD_set_self getD0_set_self getD_set_ne getD_eq_getElem getElem_eq_getD take_drop_len)

scoped fc_simp_set! coeffRangeSimp :=
  [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range, Option.map_some,
   Option.getD_some]
scoped fc_simp_set! rflagFalseSimp :=
  [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
scoped fc_simp_set! rflagTrueSimp :=
  [ne_eq, not_false_eq_true, decide_true, ↓reduceIte]

public theorem array64_eq_bytes_lia (p : BitVec 64) (ws : List (BitVec 64))
    (h : 8 * ws.length ≤ 2 ^ 64) : array64 p ws = bytes p (bytes64 ws) :=
  Common.array64_eq_bytes p ws h

/-! ## 1. Decoder Preservation Lemmas -/

public theorem decodeFastFact_coeffs_length (fs : List (BitVec 64)) (nVars stride idx : Nat) :
    (decodeFastFact fs nVars stride idx).coeffs.length = nVars := by
  dsimp only [decodeFastFact]; rw [List.length_map, List.length_range]

private theorem decodeFastFact_eq_of_region (fs fs' : List (BitVec 64)) (nVars stride idx : Nat)
    (h : ∀ k, k < stride → fs'.getD (idx * stride + k) 0#64 = fs.getD (idx * stride + k) 0#64)
    (hs : stride = nVars + 3) :
    decodeFastFact fs' nVars stride idx = decodeFastFact fs nVars stride idx := by
  have h3 : 3 ≤ stride := hs ▸ Nat.le_add_left 3 nVars
  dsimp only [decodeFastFact]
  have h0 := h 0 (Nat.lt_of_lt_of_le (by decide) h3)
  rw [Nat.add_zero] at h0
  rw [h0, h 1 (Nat.lt_of_lt_of_le (by decide) h3), h 2 (Nat.lt_of_lt_of_le (by decide) h3)]
  congr 1; refine List.map_congr_left fun v hv => ?_
  have hv3 : 3 + v < stride := hs ▸ Nat.add_comm 3 v ▸ Nat.add_lt_add_right (List.mem_range.mp hv) 3
  exact congrArg BitVec.toInt (Nat.add_assoc (idx * stride) 3 v ▸ h (3 + v) hv3)

/-! ## 2. Shared Cutsat `BitVec 64`, `List`, Meta, & WP Helpers -/

public theorem arg_val_var {t : Ty} (x : Val t) : Arg.val (.var x) = x := rfl
public theorem arg_val_imm {t : Ty} (c : Val t) : Arg.val (.imm c) = c := rfl

public theorem bv64_eq1 {r : BitVec 64} (h01 : r = 0#64 ∨ r = 1#64) (hne : r ≠ 0#64) :
    r = 1#64 := h01.resolve_left hne
public theorem bv64_add_k_toNat (a : BitVec 64) (k : Nat) (h : a.toNat + k < 2 ^ 64) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, toNat_ofNat_lt64 (Nat.lt_of_le_of_lt (Nat.le_add_left k _) h),
    Nat.mod_eq_of_lt h]
public theorem bv64_add_k_mul8_div8 (a : BitVec 64) (k : Nat) (h : a.toNat + k < 2 ^ 60) :
    ((a + BitVec.ofNat 64 k) * 8#64).toNat / 8 = a.toNat + k := by
  have hk := toNat_ofNat_lt64 (n := k)
    (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_left k _) h) (by decide))
  exact (bv64_add_mul8_div8 a (BitVec.ofNat 64 k) (hk.symm ▸ h)).trans (congrArg (a.toNat + ·) hk)
public theorem nat_add_k_mul8_div8 (a k : Nat) (h : a + k < 2 ^ 60) :
    (a + k) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 = a + k := by
  rw [Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))]; exact nat_mul8_div8 (a + k) h

public theorem bv_mul8_div8 {x : BitVec 64} {n : Nat} (hx : x.toNat = n) (hlt : n < 2 ^ 58) :
    (x * 8#64).toNat / 8 = n ∧ x.toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8 = n ∧
    ((x + 1#64) * 8#64).toNat / 8 = n + 1 ∧ ((x + 2#64) * 8#64).toNat / 8 = n + 2 :=
  have h60 : n < 2 ^ 60 := Nat.lt_trans hlt (by decide)
  ⟨hx ▸ bv64_mul8_div8 x (hx ▸ h60), hx ▸ nat_mul8_div8 n h60,
   hx ▸ bv64_add_k_mul8_div8 x 1 (hx ▸ Nat.lt_trans (Nat.add_lt_add_right hlt 1) (by decide)),
   hx ▸ bv64_add_k_mul8_div8 x 2 (hx ▸ Nat.lt_trans (Nat.add_lt_add_right hlt 2) (by decide))⟩

public theorem bv64_mul_toNat (a b : BitVec 64) (h : a.toNat * b.toNat < 2 ^ 64) :
    (a * b).toNat = a.toNat * b.toNat := by rw [BitVec.toNat_mul, Nat.mod_eq_of_lt h]

public theorem mul_step_le {a b k : Nat} (h : a < b) : a * k + k ≤ b * k :=
  Nat.succ_mul a k ▸ Nat.mul_le_mul_right k h

public theorem dvd_of_emod_zero {a g : Int} (h : a.emod g = 0) : g ∣ a :=
  Int.dvd_iff_emod_eq_zero.mpr h

public theorem getD0_set_ne (ws : List (BitVec 64)) (k j : Nat) (v : BitVec 64) (hne : j ≠ k) :
    (ws.set k v).getD j 0#64 = ws.getD j 0#64 := getD_set_ne ws k j v 0#64 hne

public theorem getD0_eq_getElem (ws : List (BitVec 64)) (k : Nat) (hk : k < ws.length) :
    ws.getD k 0#64 = ws[k] := getD_eq_getElem ws k 0#64 hk

public theorem getElem_eq_idx64 (xs : List (BitVec 64)) {a b : Nat}
    (ha : a < xs.length) (hb : b < xs.length) (h : a = b) : xs[a] = xs[b] := by subst h; rfl

private theorem list_drop_set0 {α : Type _} (xs : List α) (k : Nat) (v : α) (h : k < xs.length) :
    (xs.drop k).set 0 v = v :: xs.drop (k + 1) := by
  match hd : xs.drop k with
  | _ :: tail =>
    have h1 : xs.drop (k + 1) = tail := by rw [← List.drop_drop, hd]; rfl
    rw [h1]; rfl
  | [] =>
    have h0 : xs.length - k = 0 := (List.length_drop.symm.trans (congrArg List.length hd))
    exact absurd (h0 ▸ Nat.sub_pos_of_lt h) (by decide)

public theorem list_set01_eq {α : Type _} (xs : List α) (a b : α) (h : 2 ≤ xs.length) :
    (xs.set 0 a).set 1 b = a :: b :: xs.drop 2 :=
  (congrArg (·.set 1 b) (list_drop_set0 xs 0 a (Nat.lt_of_lt_of_le (by decide) h))).trans
    (congrArg (a :: ·) (list_drop_set0 xs 1 b h))

public theorem list_set012_eq {α : Type _} (xs : List α) (a b c : α) (h : 3 ≤ xs.length) :
    ((xs.set 0 a).set 1 b).set 2 c = a :: b :: c :: xs.drop 3 := by
  rw [list_set01_eq xs a b (Nat.le_trans (by decide) h)]
  exact congrArg (fun r => a :: b :: r) (list_drop_set0 xs 2 c h)

private theorem list_set4_eq {α : Type _} (xs : List α) (a b c d : α) (h : 4 ≤ xs.length) :
    (((xs.set 0 a).set 1 b).set 2 c).set 3 d = a :: b :: c :: d :: xs.drop 4 := by
  rw [list_set012_eq xs a b c (Nat.le_trans (by decide) h)]
  exact congrArg (fun r => a :: b :: c :: r) (list_drop_set0 xs 3 d h)

public theorem list_set8_eq (xs : List (BitVec 64)) (v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 64)
    (h : xs.length = 8) :
    ((((((((xs.set 0 v0).set 1 v1).set 2 v2).set 3 v3).set 4 v4).set 5 v5).set 6 v6).set 7 v7) =
      [v0, v1, v2, v3, v4, v5, v6, v7] := by
  rw [list_set4_eq xs v0 v1 v2 v3 (h.symm ▸ by decide)]
  have h8 := list_set4_eq (xs.drop 4) v4 v5 v6 v7 (by rw [List.length_drop, h]; exact Nat.le_refl 4)
  have hnil : (xs.drop 4).drop 4 = [] :=
    List.eq_nil_of_length_eq_zero (by rw [List.length_drop, List.length_drop, h])
  exact congrArg (fun r => v0 :: v1 :: v2 :: v3 :: r) (h8.trans (hnil ▸ rfl))

public theorem list_set12_eq (xs : List (BitVec 64))
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 : BitVec 64) (h : xs.length = 16) :
    ((((((((((((xs.set 0 v0).set 1 v1).set 2 v2).set 3 v3).set 4 v4).set 5 v5).set 6 v6).set
      7 v7).set 8 v8).set 9 v9).set 10 v10).set 11 v11) =
      v0 :: v1 :: v2 :: v3 :: v4 :: v5 :: v6 :: v7 :: v8 :: v9 :: v10 :: v11 :: xs.drop 12 := by
  rw [list_set4_eq xs v0 v1 v2 v3 (h.symm ▸ by decide)]
  refine congrArg (fun r => v0 :: v1 :: v2 :: v3 :: r) ?_
  change ((((((((xs.drop 4).set 0 v4).set 1 v5).set 2 v6).set 3 v7).set 4 v8).set 5 v9).set 6
    v10).set 7 v11 = _
  rw [list_set4_eq (xs.drop 4) v4 v5 v6 v7 (by rw [List.length_drop, h]; decide), List.drop_drop]
  exact congrArg (fun r => v4 :: v5 :: v6 :: v7 :: r)
    ((list_set4_eq (xs.drop 8) v8 v9 v10 v11 (by rw [List.length_drop, h]; decide)).trans
      (List.drop_drop ▸ rfl))

private theorem evalTermsList_add_c (ctx : Context) :
    ∀ (c : Int) (ts : List (Nat × Int)), evalTermsList ctx c ts = c + evalTermsList ctx 0 ts
  | c, [] => (Int.add_zero c).symm
  | c, (_, _) :: rest => by
    simp only [evalTermsList, evalTermsList_add_c ctx c rest]; exact Int.add_left_comm _ c _

public theorem fact_holds_of_hyp (ctx : Context) (f : Fact) (h : LiaHyp)
    (hkind : f.kind = h.kind) (hkindLe : h.kind ≤ 2) (hdivPos : h.kind = 2 → 0 < h.div)
    (hdiv : f.div = Int.ofNat h.div) (hconst : f.const = h.const)
    (hdot : dotEval ctx f.coeffs = evalTermsList ctx 0 h.terms)
    (hholds : h.holds ctx) : f.holds ctx := by
  have heval : f.eval ctx = evalTermsList ctx h.const h.terms := by
    dsimp only [Fact.eval]; rw [hconst, evalTermsList_add_c ctx h.const h.terms, hdot]
  dsimp only [Fact.holds]; dsimp only [LiaHyp.holds] at hholds
  rw [hkind, hdiv, heval]
  match hk : h.kind with
  | 0 => rw [hk] at hholds; exact hholds
  | 1 => rw [hk] at hholds; exact hholds
  | 2 => rw [hk] at hholds; exact ⟨Int.ofNat_lt.mpr (hdivPos hk), hholds⟩
  | n + 3 => exact absurd (Nat.le_trans (Nat.le_add_left 3 n) (hk ▸ hkindLe)) (by decide)

public theorem parseProbW_of_hyps (ps : List (BitVec 64)) (nVars nHyps : Nat)
    (hyps : List LiaHyp) (off : Nat) (hps2 : 2 ≤ ps.length)
    (hmagic : (ps.getD 0 0#64).toNat % 2 ^ 32 = LIA_PROB_MAGIC)
    (hnvEq : (ps.getD 0 0#64).toNat / 2 ^ 32 = nVars)
    (hnhEq : (ps.getD 1 0#64).toNat = nHyps)
    (hparse : parseHypsW ps nVars 2 nHyps = some (hyps, off)) :
    parseProbW ps = some (nVars, hyps) := by
  dsimp only [parseProbW]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hps2), ite_eq_left_of_eq_true _ _ (eq_true hmagic),
    hnvEq, hnhEq, hparse]

public theorem prob_magic_div (w0 : BitVec 64)
    (hlo : w0 &&& 0xFFFFFFFF#64 = BitVec.ofNat 64 LIA_PROB_MAGIC) :
    w0.toNat % 2 ^ 32 = LIA_PROB_MAGIC ∧ (w0 >>> 32#64).toNat = w0.toNat / 2 ^ 32 := by
  refine ⟨?_, ?_⟩
  · have ha := congrArg BitVec.toNat hlo
    rw [BitVec.toNat_and, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod] at ha
    exact ha
  · change (w0 >>> (32 : Nat)).toNat = w0.toNat / 2 ^ 32
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

public theorem fast_meta_idx (ms : List (BitVec 64)) (h : ms.length = 8) :
    ms[0]'(by rw [h]; decide) = ms.getD 0 0#64 ∧
    ms[0 / 8]'(by rw [h]; decide) = ms.getD 0 0#64 ∧
    ms[8 / 8]'(by rw [h]; decide) = ms.getD 1 0#64 ∧
    ms[16 / 8]'(by rw [h]; decide) = ms.getD 2 0#64 ∧
    ms[24 / 8]'(by rw [h]; decide) = ms.getD 3 0#64 ∧
    ms[32 / 8]'(by rw [h]; decide) = ms.getD 4 0#64 ∧
    ms[40 / 8]'(by rw [h]; decide) = ms.getD 5 0#64 ∧
    ms[48 / 8]'(by rw [h]; decide) = ms.getD 6 0#64 ∧
    ms[56 / 8]'(by rw [h]; decide) = ms.getD 7 0#64 :=
  have g : ∀ k (hk : k < 8), ms[k]'(h.symm ▸ hk) = ms.getD k 0#64 :=
    fun k hk => (getD0_eq_getElem ms k (h.symm ▸ hk)).symm
  let g0 := g 0 (by decide)
  ⟨g0, g0, g 1 (by decide), g 2 (by decide), g 3 (by decide),
   g 4 (by decide), g 5 (by decide), g 6 (by decide), g 7 (by decide)⟩

public theorem fast_meta_set16_post (ms ms' : List (BitVec 64)) (offNew : BitVec 64)
    (nFacts maxFacts csLen : Nat) (hmsLen : ms.length = 8) (hnf : (ms.getD 1 0#64).toNat = nFacts)
    (hnfLt : nFacts < maxFacts) (hmfLe : maxFacts ≤ 65536)
    (hoffGe : (ms.getD 6 0#64).toNat ≤ offNew.toNat) (hoffLe : offNew.toNat ≤ csLen)
    (hms'Eq : ms' = (ms.set 1 (ms[1]'(by rw [hmsLen]; decide) + 1#64)).set 6 offNew) :
    (ms'.getD 0 0#64 = ms.getD 0 0#64 ∧ ms'.getD 2 0#64 = ms.getD 2 0#64 ∧
      ms'.getD 4 0#64 = ms.getD 4 0#64 ∧ ms'.getD 5 0#64 = ms.getD 5 0#64) ∧
    ms'.getD 3 0#64 = ms.getD 3 0#64 ∧ (ms'.getD 1 0#64).toNat = nFacts + 1 ∧
    (ms.getD 6 0#64).toNat ≤ (ms'.getD 6 0#64).toNat ∧ (ms'.getD 6 0#64).toNat ≤ csLen := by
  have h1lt : 1 < ms.length := hmsLen.symm ▸ by decide
  have h6lt : 6 < (ms.set 1 (ms[1]'h1lt + 1#64)).length :=
    ((List.length_set ..).trans hmsLen).symm ▸ by decide
  have hk : ∀ k, k ≠ 6 → k ≠ 1 →
      ((ms.set 1 (ms[1]'h1lt + 1#64)).set 6 offNew).getD k 0#64 = ms.getD k 0#64 :=
    fun k h6 h1 => by rw [getD0_set_ne _ _ _ _ h6, getD0_set_ne _ _ _ _ h1]
  rw [hms'Eq]
  refine ⟨⟨hk 0 (by decide) (by decide), hk 2 (by decide) (by decide),
      hk 4 (by decide) (by decide), hk 5 (by decide) (by decide)⟩,
    hk 3 (by decide) (by decide), ?_, by rwa [getD0_set_self _ _ _ h6lt],
    by rwa [getD0_set_self _ _ _ h6lt]⟩
  rw [getD0_set_ne _ _ _ _ (by decide), getD0_set_self _ _ _ h1lt, ← getD0_eq_getElem ms 1 h1lt]
  change (ms.getD 1 0#64 + 1).toNat = nFacts + 1
  rw [bv64_add1_toNat _ (hnf.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_right hnfLt 1)
    (Nat.le_trans (Nat.add_le_add_right hmfLe 1) (by decide))), hnf]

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
  have hbd : maxFacts * stride < 2 ^ 35 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul hmfLe (hstrEq ▸ Nat.add_le_add_right hnvLe 3)) (by decide)
  have hnfLt35 : nFacts * stride < 2 ^ 35 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ stride) hm) hbd
  have hmul : (nfBv * stBv).toNat = nFacts * stride := by
    rw [bv64_mul_toNat _ _ (hnfBv.symm ▸ hstBv.symm ▸ Nat.lt_trans hnfLt35 (by decide)),
      hnfBv, hstBv]
  have hdiv := bv_mul8_div8 hmul (Nat.lt_trans hnfLt35 (by decide))
  exact ⟨hmul, hfsLen ▸ hm, hdiv.1, hdiv.2.2.1, hdiv.2.2.2⟩

public noncomputable abbrev opAdd (a b : Arg Val i64) : Op Val [i64] :=
  { sig := [i64, i64], code := OpCode.add i64, args := (a, b, ()) }
public noncomputable abbrev opMul (a b : Arg Val i64) : Op Val [i64] :=
  { sig := [i64, i64], code := OpCode.mul i64, args := (a, b, ()) }
public noncomputable abbrev opCmp (c : CmpOp) (a b : Arg Val i64) : Op Val [Ty.bool] :=
  { sig := [i64, i64], code := OpCode.cmp c i64 Ty.bool rfl, args := (a, b, ()) }
public noncomputable abbrev eDivRet0 : Expr Val Cont [i64] := Expr.ret (.imm (t := i64) 0, ())

public theorem wp_ult_jnz {Γ : Env} {Q : Post [i64]} {X : XPost} {a b : BitVec 64}
    {t e : Expr Val Cont [i64]} {m : Mem 64}
    (ht : a.toNat < b.toNat → wp Γ Q X t m) (hf : b.toNat ≤ a.toNat → wp Γ Q X e m) :
    wp Γ Q X (Expr.let_ (opCmp .ult (.var a) (.var b)) fun c => Expr.jnz (.var c.fst) t e) m :=
  ⟨fun h => ht (of_decide_eq_true h), fun h => hf (Nat.le_of_not_lt (of_decide_eq_false h))⟩

public theorem wp_eq_imm_jnz {Γ : Env} {Q : Post [i64]} {X : XPost} {a b : BitVec 64}
    {t e : Expr Val Cont [i64]} {m : Mem 64}
    (ht : a = b → wp Γ Q X t m) (hf : a ≠ b → wp Γ Q X e m) :
    wp Γ Q X (Expr.let_ (opCmp .eq (.var a) (.imm b)) fun c => Expr.jnz (.var c.fst) t e) m :=
  ⟨fun h => ht (of_decide_eq_true h), fun h => hf (of_decide_eq_false h)⟩

public theorem wp_ne_imm_jnz {Γ : Env} {Q : Post [i64]} {X : XPost} {a b : BitVec 64}
    {t e : Expr Val Cont [i64]} {m : Mem 64}
    (ht : a ≠ b → wp Γ Q X t m) (hf : a = b → wp Γ Q X e m) :
    wp Γ Q X (Expr.let_ (opCmp .ne (.var a) (.imm b)) fun c => Expr.jnz (.var c.fst) t e) m :=
  ⟨fun h => ht (of_decide_eq_true h), fun h => hf (Decidable.of_not_not (of_decide_eq_false h))⟩

public theorem wp_ugt_imm_jnz {Γ : Env} {Q : Post [i64]} {X : XPost} {a b : BitVec 64}
    {t e : Expr Val Cont [i64]} {m : Mem 64}
    (ht : b.toNat < a.toNat → wp Γ Q X t m) (hf : a.toNat ≤ b.toNat → wp Γ Q X e m) :
    wp Γ Q X (Expr.let_ (opCmp .ugt (.var a) (.imm b)) fun c => Expr.jnz (.var c.fst) t e) m :=
  ⟨fun h => ht (of_decide_eq_true h), fun h => hf (Nat.le_of_not_lt (of_decide_eq_false h))⟩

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

@[expose] public noncomputable def FastLayout.coeff (L : FastLayout) : GrindScalarCoeff :=
  .i64 L.nVars L.maxFacts L.maxDepth L.stride

private theorem FastLayout.stride_le (L : FastLayout) : L.stride ≤ 65539 :=
  L.hstrEq ▸ Nat.add_le_add_right L.hnvLe 3

public theorem FastLayout.maxFacts_stride_lt (L : FastLayout) :
    L.maxFacts * L.stride < 2 ^ 35 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul L.hmfLe L.stride_le) (by decide)

public theorem FastLayout.fact_base_bounds (L : FastLayout) (idxBv stBv : BitVec 64)
    (fsLen : Nat) (hidxLt : idxBv.toNat < L.maxFacts) (hstBv : stBv.toNat = L.stride)
    (hfsLen : fsLen = L.maxFacts * L.stride) :
    (idxBv * stBv).toNat = idxBv.toNat * L.stride ∧
    idxBv.toNat * L.stride + L.stride ≤ fsLen ∧
    idxBv.toNat * L.stride < 2 ^ 40 ∧
    ((idxBv * stBv) * 8#64).toNat / 8 = idxBv.toNat * L.stride ∧
    ((idxBv * stBv + 1#64) * 8#64).toNat / 8 = idxBv.toNat * L.stride + 1 ∧
    ((idxBv * stBv + 2#64) * 8#64).toNat / 8 = idxBv.toNat * L.stride + 2 :=
  have ⟨hmul, hbnd, h0, h1, h2⟩ := fast_slot_mul_props idxBv stBv L.nVars idxBv.toNat
    L.maxFacts L.stride fsLen L.hnvLe L.hmfLe L.hstrEq hidxLt hfsLen rfl hstBv
  have hlt40 : idxBv.toNat * L.stride < 2 ^ 40 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ L.stride) (hfsLen ▸ hbnd))
      L.maxFacts_stride_lt) (by decide)
  ⟨hmul, hbnd, hlt40, h0, h1, h2⟩

public theorem FastLayout.bstack_base_bounds (L : FastLayout) (jBv stBv : BitVec 64)
    (bsLen : Nat) (hjLt : jBv.toNat < L.maxDepth) (hstBv : stBv.toNat = L.stride)
    (hbsLen : bsLen = L.maxDepth * (L.stride + 1)) :
    (stBv + 1#64).toNat = L.stride + 1 ∧
    (jBv * (stBv + 1#64)).toNat = jBv.toNat * (L.stride + 1) ∧
    jBv.toNat * (L.stride + 1) + (L.stride + 1) ≤ bsLen ∧
    jBv.toNat * (L.stride + 1) < 2 ^ 40 := by
  have hbstr : (stBv + 1#64).toNat = L.stride + 1 :=
    (bv64_add1_toNat stBv (hstBv.symm ▸ Nat.lt_of_le_of_lt (Nat.add_le_add_right L.stride_le 1)
      (by decide))).trans (congrArg (· + 1) hstBv)
  have hbd : L.maxDepth * (L.stride + 1) < 2 ^ 35 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul L.hmdLe (Nat.add_le_add_right L.stride_le 1)) (by decide)
  have hm := mul_step_le (k := L.stride + 1) hjLt
  have hjLt35 : jBv.toNat * (L.stride + 1) < 2 ^ 35 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hm) hbd
  have hmul : (jBv * (stBv + 1#64)).toNat = jBv.toNat * (L.stride + 1) := by
    rw [bv64_mul_toNat _ _ (hbstr.symm ▸ Nat.lt_trans hjLt35 (by decide)), hbstr]
  exact ⟨hbstr, hmul, hbsLen ▸ hm, Nat.lt_trans hjLt35 (by decide)⟩

public theorem bv64_toSignedInt (x : BitVec 64) (hneMin : x ≠ 0x8000000000000000#64) :
    let neg := decide ((x >>> 63#64) ≠ 0#64)
    let mag := if (x >>> 63#64) ≠ 0#64 then 0#64 - x else x
    mag.toNat < 2 ^ 63 ∧ x.toInt = signedInt neg mag.toNat := by
  have ⟨h01, hmagLt, hint⟩ := bv64_signed_mag x hneMin
  refine ⟨hmagLt, hint.trans ?_⟩
  rcases h01 with h0 | h1
  · rw [h0]; rfl
  · rw [h1]; rfl

public theorem bv64_pos_of_ne0 {c : BitVec 64} (hne0 : c ≠ 0#64) : 0 < c.toNat :=
  Nat.pos_of_ne_zero fun h0 => hne0 (BitVec.eq_of_toNat_eq h0)

public theorem bv64_sub1_toNat {x : BitVec 64} (hpos : 0 < x.toNat) :
    (x - 1#64).toNat = x.toNat - 1 :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr hpos)

public theorem decodeFastFact_set_ge (fs : List (BitVec 64))
    (nVars stride lim off : Nat) (v : BitVec 64) (hstr : stride = nVars + 3)
    (hge : lim * stride ≤ off) :
    ∀ idx, idx < lim →
      decodeFastFact (fs.set off v) nVars stride idx = decodeFastFact fs nVars stride idx :=
  fun idx hidx => decodeFastFact_eq_of_region _ _ _ _ _ (fun k hk =>
    getD0_set_ne fs off (idx * stride + k) v
      (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _)
        (Nat.le_trans (mul_step_le hidx) hge)))) hstr

public theorem decodeFastFrame_set_ge (bs : List (BitVec 64))
    (nVars stride lim off : Nat) (v : BitVec 64) (hstr : stride = nVars + 3)
    (hge : lim * (stride + 1) ≤ off) :
    ∀ j, j < lim →
      decodeFastFrame (bs.set off v) nVars stride j = decodeFastFrame bs nVars stride j := by
  intro j hj
  have hget : ∀ k, k < stride + 1 →
      (bs.set off v).getD (j * (stride + 1) + k) 0#64 = bs.getD (j * (stride + 1) + k) 0#64 :=
    fun k hk => getD0_set_ne bs off _ v
      (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _)
        (Nat.le_trans (mul_step_le hj) hge)))
  have h4 : 4 ≤ stride + 1 := hstr ▸ Nat.le_add_left 4 nVars
  dsimp only [decodeFastFrame]
  have h0 := hget 0 (Nat.lt_of_lt_of_le (by decide) h4); rw [Nat.add_zero] at h0
  rw [h0, hget 1 (Nat.lt_of_lt_of_le (by decide) h4), hget 2 (Nat.lt_of_lt_of_le (by decide) h4),
    hget 3 (Nat.lt_of_lt_of_le (by decide) h4)]
  congr 2; refine List.map_congr_left fun u hu => congrArg BitVec.toInt ?_
  have hu4 : 4 + u < stride + 1 :=
    hstr ▸ Nat.add_comm 4 u ▸ Nat.add_lt_add_right (List.mem_range.mp hu) 4
  exact Nat.add_assoc (j * (stride + 1)) 4 u ▸ hget (4 + u) hu4

public theorem bv01_of_toNat {x : BitVec 64} (h : x.toNat = 0 ∨ x.toNat = 1) :
    x = 0#64 ∨ x = 1#64 := h.imp BitVec.eq_of_toNat_eq BitVec.eq_of_toNat_eq

end LeanQbe.T.Examples.GrindCheckers.Cutsat
