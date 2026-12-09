/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.Program
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.WfLemmas
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.OpsLemmas

/-!
# Core Separation-Logic WP Proofs for Native `WordNetlist → AigerSeq` Checkers
(`Quartz.Backend.WordAigNative.ProofsCore`)

Byte-level memory & bitvector arithmetic helpers plus separation-logic WP specs and proofs
for the 9 primitive gate and compound arithmetic checkers in `wordAigMod`:
- `waCheckAnd_wp`, `waCheckXor_wp`, `waCheckIte_wp`, `waCheckFa_wp`
- `waCheckAddSub_wp`, `waCheckCmp_wp`, `waCheckEq_wp`, `waCheckShift_wp`, `waCheckMul_wp`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Backend.WordAigNative

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.ShardCoverNative

public section

/-! ## 1. Unaligned `u32` Load & Bitvector Arithmetic Helpers -/

theorem bv32_ofUInt8_eq (b : UInt8) :
    b.toUInt32.toBitVec = BitVec.ofNat 32 b.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [UInt32.toNat_toBitVec, UInt8.toNat_toUInt32, BitVec.toNat_ofNat]
  have hb := b.toNat_lt; omega

theorem rdU32At_toBitVec_eq {bs : List UInt8} {off : Nat} (hoff : off + 4 ≤ bs.length) :
    (rdU32At bs off).toBitVec =
      BitVec.ofNat 32 (bs[off]'(by omega)).toNat |||
      (BitVec.ofNat 32 (bs[off + 1]'(by omega)).toNat <<< 8) |||
      (BitVec.ofNat 32 (bs[off + 2]'(by omega)).toNat <<< 16) |||
      (BitVec.ofNat 32 (bs[off + 3]'(by omega)).toNat <<< 24) := by
  unfold rdU32At
  simp only [hoff, ↓reduceDIte, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, bv32_ofUInt8_eq]
  have hs8 (x : BitVec 32) : x <<< (UInt32.toBitVec 8 % 32) = x <<< 8 := rfl
  have hs16 (x : BitVec 32) : x <<< (UInt32.toBitVec 16 % 32) = x <<< 16 := rfl
  have hs24 (x : BitVec 32) : x <<< (UInt32.toBitVec 24 % 32) = x <<< 24 := rfl
  rw [hs8, hs16, hs24]

theorem loadVal_u32_At {base : BitVec 64} {bs : List UInt8} {off : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hoff : off + 4 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (Eq (bs.At base) ⋆ R) m) :
    loadVal m i32 (base + BitVec.ofNat 64 off) = some (rdU32At bs off).toBitVec := by
  rw [rdU32At_toBitVec_eq hoff]
  exact loadVal_bytes_u32 hoff hlen hm

theorem loadVal_u32_At_zero {base : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hoff : 4 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (Eq (bs.At base) ⋆ R) m) :
    loadVal m i32 base = some (rdU32At bs 0).toBitVec := by
  simpa using loadVal_u32_At (off := 0) hoff hlen hm

theorem bv64_add_ofNat (a : BitVec 64) {x y : Nat} (hxy : x + y < 2 ^ 64) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : x < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : y < 2 ^ 64),
    Nat.mod_eq_of_lt hxy]

theorem bv64_ofNat_add {x y : Nat} (hxy : x + y < 2 ^ 64) :
    BitVec.ofNat 64 x + BitVec.ofNat 64 y = BitVec.ofNat 64 (x + y) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : x < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : y < 2 ^ 64),
    Nat.mod_eq_of_lt hxy]

theorem bv64_add_lit (a : BitVec 64) (x y : Nat) (hxy : x + y < 2 ^ 64) :
    a + BitVec.ofNat 64 x + OfNat.ofNat y = a + BitVec.ofNat 64 (x + y) :=
  bv64_add_ofNat a hxy

theorem bv64_lit_add (a : BitVec 64) (x y : Nat) (hxy : x + y < 2 ^ 64) :
    a + OfNat.ofNat x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) :=
  bv64_add_ofNat a hxy

theorem bv64_ofNat_add_lit (x y : Nat) (hxy : x + y < 2 ^ 64) :
    BitVec.ofNat 64 x + OfNat.ofNat y = BitVec.ofNat 64 (x + y) :=
  bv64_ofNat_add hxy

theorem bv64_lit_add_ofNat (x y : Nat) (hxy : x + y < 2 ^ 64) :
    OfNat.ofNat x + BitVec.ofNat 64 y = BitVec.ofNat 64 (x + y) :=
  bv64_ofNat_add hxy

theorem bv64_sub_ofNat {x y : Nat} (hyx : y ≤ x) (hx : x < 2 ^ 64) :
    BitVec.ofNat 64 x - BitVec.ofNat 64 y = BitVec.ofNat 64 (x - y) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (by omega : y < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : x - y < 2 ^ 64)]
  omega

theorem bv64_sub_lit (x y : Nat) (hyx : y ≤ x) (hx : x < 2 ^ 64) :
    BitVec.ofNat 64 x - OfNat.ofNat y = BitVec.ofNat 64 (x - y) :=
  bv64_sub_ofNat hyx hx

theorem bv64_mul_ofNat {x y : Nat} (hxy : x * y < 2 ^ 64) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    BitVec.ofNat 64 x * BitVec.ofNat 64 y = BitVec.ofNat 64 (x * y) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hxy]

theorem bv64_mul_lit (x y : Nat) (hxy : x * y < 2 ^ 64) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    BitVec.ofNat 64 x * OfNat.ofNat y = BitVec.ofNat 64 (x * y) :=
  bv64_mul_ofNat hxy hx hy

theorem bv64_shl_nat {n s : Nat} (hn : n * 2 ^ s < 2 ^ 64) :
    (BitVec.ofNat 64 n <<< s) = BitVec.ofNat 64 (n * 2 ^ s) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have h1 : n < 2 ^ 64 := by
    have hp : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    have : n ≤ n * 2 ^ s := Nat.le_mul_of_pos_right n (by omega)
    omega
  rw [Nat.mod_eq_of_lt h1, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hn]

theorem bv64_shl_bv {n s : Nat} (hs : s < 64) (hn : n * 2 ^ s < 2 ^ 64) :
    (BitVec.ofNat 64 n <<< (BitVec.ofNat 64 s % 64)) = BitVec.ofNat 64 (n * 2 ^ s) := by
  have hmod : (BitVec.ofNat 64 s % 64).toNat = s := by
    rw [BitVec.toNat_umod, BitVec.toNat_ofNat, show (64 : BitVec 64).toNat = 64 from rfl,
      Nat.mod_eq_of_lt (by omega : s < 2 ^ 64), Nat.mod_eq_of_lt hs]
  change (BitVec.ofNat 64 n <<< (BitVec.ofNat 64 s % 64).toNat) = BitVec.ofNat 64 (n * 2 ^ s)
  rw [hmod]
  exact bv64_shl_nat hn

theorem bv64_shr_nat {n s : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n >>> s) = BitVec.ofNat 64 (n / 2 ^ s) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn)]

theorem bv64_and_1 {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n &&& (1 : BitVec 64)) = BitVec.ofNat 64 (n % 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    show (1 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod,
    Nat.mod_eq_of_lt (by omega : n % 2 < 2 ^ 64)]

theorem bv64_ult_ofNat {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x).ult (BitVec.ofNat 64 y) = decide (x < y) := by
  simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

theorem bv64_ult_lit {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x).ult (OfNat.ofNat y) = decide (x < y) :=
  bv64_ult_ofNat hx hy

theorem bv64_ule_ofNat {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x).ule (BitVec.ofNat 64 y) = decide (x ≤ y) := by
  simp [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

theorem bv64_ule_lit {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x).ule (OfNat.ofNat y) = decide (x ≤ y) :=
  bv64_ule_ofNat hx hy

theorem bv64_lit_ule {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (OfNat.ofNat x : BitVec 64).ule (BitVec.ofNat 64 y) = decide (x ≤ y) :=
  bv64_ule_ofNat hx hy

theorem bv64_ofNat_eq_iff {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x = BitVec.ofNat 64 y) ↔ x = y := by
  constructor
  · intro h
    have h2 := congrArg BitVec.toNat h
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h2
    exact h2
  · intro h; subst h; rfl

theorem bv64_ofNat_eq_lit_iff {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x = OfNat.ofNat y) ↔ x = y :=
  bv64_ofNat_eq_iff hx hy

theorem bv64_8mul_toNat {n : Nat} (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 (8 * (BitVec.ofNat 64 n).toNat) = BitVec.ofNat 64 (8 * n) := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

theorem extuw_toBitVec (w : UInt32) :
    BitVec.setWidth 64 w.toBitVec = BitVec.ofNat 64 w.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, UInt32.toNat_toBitVec]

theorem bv32_ushr1_eq (w : UInt32) :
    (w.toBitVec >>> 1) = (w >>> 1).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, UInt32.toNat_toBitVec, UInt32.toNat_toBitVec,
    UInt32.toNat_shiftRight]
  rfl

theorem bv32_xor1_eq (w : UInt32) :
    (w.toBitVec ^^^ 1) = (w ^^^ 1).toBitVec := rfl

theorem bv32_xor0_eq (w : UInt32) :
    (w.toBitVec ^^^ 0) = w.toBitVec := by simp

theorem bv32_and1_eq (w : UInt32) :
    (w.toBitVec &&& 1) = (w &&& 1).toBitVec := rfl

theorem bv32_eq_iff (a b : UInt32) : a.toBitVec = b.toBitVec ↔ a = b := by
  constructor
  · intro h; cases a; cases b; congr
  · intro h; subst h; rfl

theorem stepCall {Γ : Env} {as bs rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {f : Sym} {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs} (P : Post bs)
    (hcall : Γ f as bs (vals args) m P X) (hk : ∀ r m', P r m' → wp Γ Q X (k r) m') :
    wp Γ Q X (.call f (as := as) (bs := bs) args k) m :=
  ⟨P, X, hcall, hk, fun _ _ _ _ hx => hx⟩

/-! ## 2. Raw Byte-Level `WAG1` / `CEC2` Gate Predicates & Bridge to `Check*Lit` -/

/-- Number of non-gate AIG nodes (`nPi + 1` for `CEC2`, `nI + nL + 1` for `WAG1`). -/
@[expose] def aigHdrAtoms (aigBs : List UInt8) : Nat :=
  if rdU32At aigBs 0 = cec2Magic then (rdU32At aigBs 8).toNat + 1
  else (rdU32At aigBs 4).toNat + (rdU32At aigBs 8).toNat + 1

/-- Number of AIG AND gates (`nGates` at offset `12` for `CEC2`, `16` for `WAG1`). -/
@[expose] def aigHdrGates (aigBs : List UInt8) : Nat :=
  if rdU32At aigBs 0 = cec2Magic then (rdU32At aigBs 12).toNat
  else (rdU32At aigBs 16).toNat

/-- Unified gate-array well-formedness supporting BOTH `WAG1` and `CEC2` buffers. -/
@[expose] def AigGatesWf (aigBs : List UInt8) : Prop :=
  20 ≤ aigBs.length ∧
  aigBs.length ≤ 2 ^ 64 ∧
  aigHdrAtoms aigBs + aigHdrGates aigBs < 0x04000000 ∧
  20 + 8 * aigHdrGates aigBs ≤ aigBs.length

/-- Well-formed `WAG1` header + exact length invariant. -/
@[expose] def AigBufWf (aigBs : List UInt8) : Prop :=
  20 ≤ aigBs.length ∧
  aigBs.length ≤ 2 ^ 64 ∧
  let nI := (rdU32At aigBs 4).toNat
  let nL := (rdU32At aigBs 8).toNat
  let nO := (rdU32At aigBs 12).toNat
  let nG := (rdU32At aigBs 16).toNat
  nI + nL + 1 + nG < 0x04000000 ∧
  nO ≤ 1048576 ∧
  aigBs.length = 20 + 8 * nG + 4 * nL + 4 * nO ∧
  rdU32At aigBs 0 = wag1Magic

theorem wag1Magic_ne_cec2Magic : wag1Magic ≠ cec2Magic := by decide

theorem aigHdrAtoms_wag1 {aigBs : List UInt8} (h : rdU32At aigBs 0 = wag1Magic) :
    aigHdrAtoms aigBs = (rdU32At aigBs 4).toNat + (rdU32At aigBs 8).toNat + 1 := by
  unfold aigHdrAtoms; rw [h, ite_eq_right wag1Magic_ne_cec2Magic]

theorem aigHdrGates_wag1 {aigBs : List UInt8} (h : rdU32At aigBs 0 = wag1Magic) :
    aigHdrGates aigBs = (rdU32At aigBs 16).toNat := by
  unfold aigHdrGates; rw [h, ite_eq_right wag1Magic_ne_cec2Magic]

theorem aigHdrAtoms_cec2 {aigBs : List UInt8} (h : rdU32At aigBs 0 = cec2Magic) :
    aigHdrAtoms aigBs = (rdU32At aigBs 8).toNat + 1 := by
  unfold aigHdrAtoms; rw [ite_eq_left h]

theorem aigHdrGates_cec2 {aigBs : List UInt8} (h : rdU32At aigBs 0 = cec2Magic) :
    aigHdrGates aigBs = (rdU32At aigBs 12).toNat := by
  unfold aigHdrGates; rw [ite_eq_left h]

theorem AigBufWf.toAigGatesWf {aigBs : List UInt8} (h : AigBufWf aigBs) : AigGatesWf aigBs := by
  rcases h with ⟨h20, h64, hTot, _, hLen, hMag⟩
  refine ⟨h20, h64, ?_, ?_⟩
  · rw [aigHdrAtoms_wag1 hMag, aigHdrGates_wag1 hMag]; exact hTot
  · rw [aigHdrGates_wag1 hMag]; omega

/-- Raw byte-level `CheckAndLit` over either `WAG1` or `CEC2` `aigBs`. -/
@[expose] def CheckAndRaw (aigBs : List UInt8) (res a b : UInt32) : Prop :=
  let nAtoms := aigHdrAtoms aigBs
  let total := nAtoms + aigHdrGates aigBs
  (a >>> 1).toNat < total ∧
  (b >>> 1).toNat < total ∧
  if a = 0 ∨ b = 0 then res = 0
  else if a = 1 then res = b
  else if b = 1 then res = a
  else if a = b then res = a
  else if a = (b ^^^ 1) then res = 0
  else
    (res &&& 1) = 0 ∧
    let nd := (res >>> 1).toNat
    nAtoms ≤ nd ∧ nd < total ∧
    let gl := rdU32At aigBs (20 + 8 * (nd - nAtoms))
    let gr := rdU32At aigBs (20 + 8 * (nd - nAtoms) + 4)
    (gl = a ∧ gr = b) ∨ (gl = b ∧ gr = a)

/-- Raw byte-level `CheckOrLit` over `aigBs`. -/
@[expose] def CheckOrRaw (aigBs : List UInt8) (res a b : UInt32) : Prop :=
  CheckAndRaw aigBs (res ^^^ 1) (a ^^^ 1) (b ^^^ 1)

/-- Raw byte-level `CheckXorLit` over `aigBs`. -/
@[expose] def CheckXorRaw (aigBs : List UInt8) (res a b w1 w2 : UInt32) : Prop :=
  CheckAndRaw aigBs w1 a b ∧ CheckAndRaw aigBs w2 (a ^^^ 1) (b ^^^ 1) ∧
  CheckAndRaw aigBs res (w1 ^^^ 1) (w2 ^^^ 1)

/-- Raw byte-level `CheckIteLit` over `aigBs`. -/
@[expose] def CheckIteRaw (aigBs : List UInt8) (res c t f w1 w2 : UInt32) : Prop :=
  (t = f ∧ res = t ∧ (t >>> 1).toNat < aigHdrAtoms aigBs + aigHdrGates aigBs) ∨
  (CheckAndRaw aigBs w1 c t ∧ CheckAndRaw aigBs w2 (c ^^^ 1) f ∧ CheckOrRaw aigBs res w1 w2)

/-- Raw byte-level `CheckFaLit` over `aigBs`. -/
@[expose] def CheckFaRaw (aigBs : List UInt8)
    (sum cout a b cin w1 w2 axb w3 w4 ab cAxb : UInt32) : Prop :=
  CheckXorRaw aigBs axb a b w1 w2 ∧
  CheckXorRaw aigBs sum axb cin w3 w4 ∧
  CheckAndRaw aigBs ab a b ∧
  CheckAndRaw aigBs cAxb axb cin ∧
  CheckOrRaw aigBs cout ab cAxb

theorem checkAndRaw_to_lit {aigBs : List UInt8} {g : AigerSeq} (hv : WagAigView aigBs g)
    {res a b : UInt32} (h : CheckAndRaw aigBs res a b) :
    CheckAndLit g.toAig res a b := by
  dsimp only [CheckAndRaw] at h
  rw [aigHdrAtoms_wag1 hv.magic_eq, aigHdrGates_wag1 hv.magic_eq] at h
  dsimp only [CheckAndLit, AigerSeq.toAig]
  have hA : g.I + g.L + 1 = (rdU32At aigBs 4).toNat + (rdU32At aigBs 8).toNat + 1 := by
    rw [hv.i_eq, hv.l_eq]
  have hG : g.ands.size = (rdU32At aigBs 16).toNat := by rw [hv.ands_sz, hv.a_eq]
  refine ⟨by rw [hA, hG]; exact h.1, by rw [hA, hG]; exact h.2.1, ?_⟩
  have hb := h.2.2
  by_cases h0 : a = 0 ∨ b = 0
  · simp only [h0, ↓reduceIte] at hb ⊢; exact hb
  · simp only [h0, ↓reduceIte] at hb ⊢
    by_cases ha1 : a = 1
    · simp only [ha1, ↓reduceIte] at hb ⊢; exact hb
    · simp only [ha1, ↓reduceIte] at hb ⊢
      by_cases hb1 : b = 1
      · simp only [hb1, ↓reduceIte] at hb ⊢; exact hb
      · simp only [hb1, ↓reduceIte] at hb ⊢
        by_cases hab : a = b
        · simp only [hab, ↓reduceIte] at hb ⊢; exact hb
        · simp only [hab, ↓reduceIte] at hb ⊢
          by_cases hinv : a = (b ^^^ 1)
          · simp only [hinv, ↓reduceIte] at hb ⊢; exact hb
          · simp only [hinv, ↓reduceIte] at hb ⊢
            rcases hb with ⟨heven, hge, hlt, hpair⟩
            have hidx : (res >>> 1).toNat - (g.I + g.L + 1) < g.A := by
              rw [hA, ← hv.a_eq]; omega
            refine ⟨heven, by rw [hA]; exact hge, hv.ands_sz ▸ hidx, ?_⟩
            have hge' := hv.ands_eq _ hidx
            rw [hge']; simpa [← hA] using hpair

theorem checkOrRaw_to_lit {aigBs : List UInt8} {g : AigerSeq} (hv : WagAigView aigBs g)
    {res a b : UInt32} (h : CheckOrRaw aigBs res a b) :
    CheckOrLit g.toAig res a b :=
  checkAndRaw_to_lit hv h

theorem checkXorRaw_to_lit {aigBs : List UInt8} {g : AigerSeq} (hv : WagAigView aigBs g)
    {res a b w1 w2 : UInt32} (h : CheckXorRaw aigBs res a b w1 w2) :
    CheckXorLit g.toAig res a b w1 w2 :=
  ⟨checkAndRaw_to_lit hv h.1, checkAndRaw_to_lit hv h.2.1, checkAndRaw_to_lit hv h.2.2⟩

theorem checkIteRaw_to_lit {aigBs : List UInt8} {g : AigerSeq} (hv : WagAigView aigBs g)
    {res c t f w1 w2 : UInt32} (h : CheckIteRaw aigBs res c t f w1 w2) :
    CheckIteLit g.toAig res c t f w1 w2 := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · left
    rw [aigHdrAtoms_wag1 hv.magic_eq, aigHdrGates_wag1 hv.magic_eq] at h3
    refine ⟨h1, h2, ?_⟩
    dsimp only [AigerSeq.toAig]
    rw [hv.ands_sz, ← hv.i_eq, ← hv.l_eq, ← hv.a_eq]; exact h3
  · right
    exact ⟨checkAndRaw_to_lit hv h1, checkAndRaw_to_lit hv h2, checkOrRaw_to_lit hv h3⟩

theorem checkFaRaw_to_lit {aigBs : List UInt8} {g : AigerSeq} (hv : WagAigView aigBs g)
    {sum cout a b cin w1 w2 axb w3 w4 ab cAxb : UInt32}
    (h : CheckFaRaw aigBs sum cout a b cin w1 w2 axb w3 w4 ab cAxb) :
    CheckFaLit g.toAig sum cout a b cin w1 w2 axb w3 w4 ab cAxb :=
  ⟨checkXorRaw_to_lit hv h.1, checkXorRaw_to_lit hv h.2.1, checkAndRaw_to_lit hv h.2.2.1,
   checkAndRaw_to_lit hv h.2.2.2.1, checkOrRaw_to_lit hv h.2.2.2.2⟩

/-- Lift `CheckAndRaw` on a `CEC2` buffer directly to `CheckAndLit origProb.orig`. -/
theorem checkAndRaw_to_cec_lit {cecBs : List UInt8} {p : CecProb}
    (hParse : parseCecProb cecBs = some p) {res a b : UInt32} (h : CheckAndRaw cecBs res a b) :
    CheckAndLit p.orig res a b := by
  have hL := parseCecProb_layout hParse
  dsimp only [CheckAndRaw] at h
  rw [aigHdrAtoms_cec2 hL.magic_eq, aigHdrGates_cec2 hL.magic_eq] at h
  dsimp only [CheckAndLit]
  have hA : p.orig.A + 1 = (rdU32At cecBs 8).toNat + 1 := by rw [hL.nPi_eq]
  have hG : p.orig.nodes.size = (rdU32At cecBs 12).toNat := hL.nGates_eq.symm
  refine ⟨by rw [hA, hG]; exact h.1, by rw [hA, hG]; exact h.2.1, ?_⟩
  have hb := h.2.2
  by_cases h0 : a = 0 ∨ b = 0
  · simp only [h0, ↓reduceIte] at hb ⊢; exact hb
  · simp only [h0, ↓reduceIte] at hb ⊢
    by_cases ha1 : a = 1
    · simp only [ha1, ↓reduceIte] at hb ⊢; exact hb
    · simp only [ha1, ↓reduceIte] at hb ⊢
      by_cases hb1 : b = 1
      · simp only [hb1, ↓reduceIte] at hb ⊢; exact hb
      · simp only [hb1, ↓reduceIte] at hb ⊢
        by_cases hab : a = b
        · simp only [hab, ↓reduceIte] at hb ⊢; exact hb
        · simp only [hab, ↓reduceIte] at hb ⊢
          by_cases hinv : a = (b ^^^ 1)
          · simp only [hinv, ↓reduceIte] at hb ⊢; exact hb
          · simp only [hinv, ↓reduceIte] at hb ⊢
            rcases hb with ⟨heven, hge, hlt, hpair⟩
            have hidx : (res >>> 1).toNat - (p.orig.A + 1) < p.orig.nodes.size := by
              rw [hA, hG]; omega
            refine ⟨heven, by rw [hA]; exact hge, hidx, ?_⟩
            rw [hL.gates_eq _ hidx]; simpa [← hA] using hpair

theorem checkOrRaw_to_cec_lit {cecBs : List UInt8} {p : CecProb}
    (hParse : parseCecProb cecBs = some p) {res a b : UInt32} (h : CheckOrRaw cecBs res a b) :
    CheckOrLit p.orig res a b :=
  checkAndRaw_to_cec_lit hParse h

theorem checkXorRaw_to_cec_lit {cecBs : List UInt8} {p : CecProb}
    (hParse : parseCecProb cecBs = some p) {res a b w1 w2 : UInt32}
    (h : CheckXorRaw cecBs res a b w1 w2) :
    CheckXorLit p.orig res a b w1 w2 :=
  ⟨checkAndRaw_to_cec_lit hParse h.1, checkAndRaw_to_cec_lit hParse h.2.1,
   checkAndRaw_to_cec_lit hParse h.2.2⟩

theorem checkIteRaw_to_cec_lit {cecBs : List UInt8} {p : CecProb}
    (hParse : parseCecProb cecBs = some p) {res c t f w1 w2 : UInt32}
    (h : CheckIteRaw cecBs res c t f w1 w2) :
    CheckIteLit p.orig res c t f w1 w2 := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · left
    have hL := parseCecProb_layout hParse
    rw [aigHdrAtoms_cec2 hL.magic_eq, aigHdrGates_cec2 hL.magic_eq] at h3
    refine ⟨h1, h2, ?_⟩
    rw [← hL.nPi_eq, ← hL.nGates_eq]; exact h3
  · right
    exact ⟨checkAndRaw_to_cec_lit hParse h1, checkAndRaw_to_cec_lit hParse h2,
      checkOrRaw_to_cec_lit hParse h3⟩

theorem checkFaRaw_to_cec_lit {cecBs : List UInt8} {p : CecProb}
    (hParse : parseCecProb cecBs = some p)
    {sum cout a b cin w1 w2 axb w3 w4 ab cAxb : UInt32}
    (h : CheckFaRaw cecBs sum cout a b cin w1 w2 axb w3 w4 ab cAxb) :
    CheckFaLit p.orig sum cout a b cin w1 w2 axb w3 w4 ab cAxb :=
  ⟨checkXorRaw_to_cec_lit hParse h.1, checkXorRaw_to_cec_lit hParse h.2.1,
   checkAndRaw_to_cec_lit hParse h.2.2.1, checkAndRaw_to_cec_lit hParse h.2.2.2.1,
   checkOrRaw_to_cec_lit hParse h.2.2.2.2⟩

/-! ## 3. `wa_check_and`, `wa_check_xor`, `wa_check_ite`, `wa_check_fa` -/

@[expose] def waCheckAndSpec : Spec [i64, i32, i32, i32] [i64] :=
  fun (aig, res, a, b, ()) m Q _ =>
    ∃ (aigBs : List UInt8) (R : Mem 64 → Prop),
      AigGatesWf aigBs ∧
      (Eq (aigBs.At aig) ⋆ R) m ∧
      (∀ rc : BitVec 64,
        (rc = 0#64 ∨ (rc = 1#64 ∧
          CheckAndRaw aigBs (UInt32.ofBitVec res) (UInt32.ofBitVec a) (UInt32.ofBitVec b))) →
        Q (rc, ()) m)

theorem waCheckAnd_wp (Γ : Env) :
    ∀ xs m Q X, waCheckAndSpec xs m Q X → Func.wp Γ waCheckAndBody xs m Q X := by
  rintro ⟨aig, res, a, b, ⟨⟩⟩ m Q X ⟨aigBs, R, hWf, hm, hQ⟩
  rcases hWf with ⟨h20, h64, hTot, hLen⟩
  let nAtoms := aigHdrAtoms aigBs
  let nG := aigHdrGates aigBs
  let total := nAtoms + nG
  let rU := UInt32.ofBitVec res
  let aU := UInt32.ofBitVec a
  let bU := UInt32.ofBitVec b
  have hrEq : rU.toBitVec = res := rfl
  have haEq : aU.toBitVec = a := rfl
  have hbEq : bU.toBitVec = b := rfl
  dsimp only [Func.wp, waCheckAndBody]; t_wp_unfold
  refine ⟨_, loadVal_u32_At_zero (by omega) h64 hm, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 4) (by omega) h64 hm, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 8) (by omega) h64 hm, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 12) (by omega) h64 hm, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 16) (by omega) h64 hm, ?_⟩
  have hSel :
      (if (rdU32At aigBs 0).toBitVec = 843269443 then (0 : BitVec 32)
        else (rdU32At aigBs 4).toBitVec).setWidth 64 +
      (rdU32At aigBs 8).toBitVec.setWidth 64 + 1 = BitVec.ofNat 64 nAtoms ∧
      (if (rdU32At aigBs 0).toBitVec = 843269443 then (rdU32At aigBs 12).toBitVec
        else (rdU32At aigBs 16).toBitVec).setWidth 64 = BitVec.ofNat 64 nG := by
    by_cases hC : rdU32At aigBs 0 = cec2Magic
    · have hEq : (rdU32At aigBs 0).toBitVec = 843269443 := by rw [hC]; rfl
      simp only [hEq, ↓reduceIte, extuw_toBitVec]
      have hA : nAtoms = (rdU32At aigBs 8).toNat + 1 := aigHdrAtoms_cec2 hC
      have hG : nG = (rdU32At aigBs 12).toNat := aigHdrGates_cec2 hC
      have h8Lt : (rdU32At aigBs 8).toNat < 2 ^ 32 := (rdU32At aigBs 8).toNat_lt
      constructor
      · rw [show (0 : BitVec 32).setWidth 64 = 0#64 from rfl, BitVec.zero_add,
          bv64_ofNat_add_lit _ 1 (by omega), hA]
      · rw [hG]
    · have hNe : (rdU32At aigBs 0).toBitVec ≠ 843269443 := fun h =>
        hC ((bv32_eq_iff _ cec2Magic).mp h)
      simp only [hNe, ↓reduceIte, extuw_toBitVec]
      have hA : nAtoms = (rdU32At aigBs 4).toNat + (rdU32At aigBs 8).toNat + 1 := by
        unfold nAtoms aigHdrAtoms; rw [ite_eq_right hC]
      have hG : nG = (rdU32At aigBs 16).toNat := by
        unfold nG aigHdrGates; rw [ite_eq_right hC]
      have h4Lt : (rdU32At aigBs 4).toNat < 2 ^ 32 := (rdU32At aigBs 4).toNat_lt
      have h8Lt : (rdU32At aigBs 8).toNat < 2 ^ 32 := (rdU32At aigBs 8).toNat_lt
      constructor
      · rw [bv64_ofNat_add (by omega), bv64_ofNat_add_lit _ 1 (by omega), hA]
      · rw [hG]
  simp only [hSel.1, hSel.2, bv64_ofNat_add (by omega : nAtoms + nG < 2 ^ 64)]
  rw [← haEq, bv32_ushr1_eq aU, extuw_toBitVec (aU >>> 1)]
  have hvaLt : (aU >>> 1).toNat < 2 ^ 32 := (aU >>> 1).toNat_lt
  have hvbLt : (bU >>> 1).toNat < 2 ^ 32 := (bU >>> 1).toNat_lt
  have hvrLt : (rU >>> 1).toNat < 2 ^ 32 := (rU >>> 1).toNat_lt
  rw [bv64_ult_ofNat (by omega) (by omega)]
  refine ⟨fun haOk => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
  have haBd : (aU >>> 1).toNat < total := of_decide_eq_true haOk
  rw [← hbEq, bv32_ushr1_eq bU, extuw_toBitVec (bU >>> 1),
    bv64_ult_ofNat (by omega) (by omega)]
  refine ⟨fun hbOk => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
  have hbBd : (bU >>> 1).toNat < total := of_decide_eq_true hbOk
  rw [← hrEq]
  refine ⟨fun ha0 => ?_, fun ha0Ne => ?_⟩
  · have ha0U : aU = 0 := (bv32_eq_iff aU 0).mp ha0
    split
    · rename_i hr0
      have hr0U : rU = 0 := (bv32_eq_iff rU 0).mp hr0
      apply hQ 1#64; right; refine ⟨rfl, haBd, hbBd, ?_⟩; simp [ha0U, hr0U, rU, aU]
    · exact hQ 0#64 (Or.inl rfl)
  · have ha0U : aU ≠ 0 := fun h => ha0Ne ((bv32_eq_iff aU 0).mpr h)
    refine ⟨fun hb0 => ?_, fun hb0Ne => ?_⟩
    · have hb0U : bU = 0 := (bv32_eq_iff bU 0).mp hb0
      split
      · rename_i hr0
        have hr0U : rU = 0 := (bv32_eq_iff rU 0).mp hr0
        apply hQ 1#64; right; refine ⟨rfl, haBd, hbBd, ?_⟩; simp [hb0U, hr0U, rU, bU]
      · exact hQ 0#64 (Or.inl rfl)
    · have hb0U : bU ≠ 0 := fun h => hb0Ne ((bv32_eq_iff bU 0).mpr h)
      refine ⟨fun ha1 => ?_, fun ha1Ne => ?_⟩
      · have ha1U : aU = 1 := (bv32_eq_iff aU 1).mp ha1
        split
        · rename_i hrb
          have hrbU : rU = bU := (bv32_eq_iff rU bU).mp hrb
          apply hQ 1#64; right; refine ⟨rfl, haBd, hbBd, ?_⟩; simp [ha1U, hb0U, hrbU, rU, aU, bU]
        · exact hQ 0#64 (Or.inl rfl)
      · have ha1U : aU ≠ 1 := fun h => ha1Ne ((bv32_eq_iff aU 1).mpr h)
        refine ⟨fun hb1 => ?_, fun hb1Ne => ?_⟩
        · have hb1U : bU = 1 := (bv32_eq_iff bU 1).mp hb1
          split
          · rename_i hra
            have hraU : rU = aU := (bv32_eq_iff rU aU).mp hra
            apply hQ 1#64; right; refine ⟨rfl, haBd, hbBd, ?_⟩
            simp [ha0U, ha1U, hb1U, hraU, rU, aU, bU]
          · exact hQ 0#64 (Or.inl rfl)
        · have hb1U : bU ≠ 1 := fun h => hb1Ne ((bv32_eq_iff bU 1).mpr h)
          refine ⟨fun hab => ?_, fun habNe => ?_⟩
          · have habU : aU = bU := (bv32_eq_iff aU bU).mp hab
            split
            · rename_i hra
              have hraU : rU = aU := (bv32_eq_iff rU aU).mp hra
              apply hQ 1#64; right; refine ⟨rfl, haBd, hbBd, ?_⟩
              rw [ite_eq_right (not_or.mpr ⟨ha0U, hb0U⟩), ite_eq_right ha1U,
                ite_eq_right hb1U, ite_eq_left habU]
              exact hraU
            · exact hQ 0#64 (Or.inl rfl)
          · have habU : aU ≠ bU := fun h => habNe ((bv32_eq_iff aU bU).mpr h)
            rw [bv32_xor1_eq bU]
            refine ⟨fun hinv => ?_, fun hinvNe => ?_⟩
            · have hinvU : aU = (bU ^^^ 1) := (bv32_eq_iff aU (bU ^^^ 1)).mp hinv
              split
              · rename_i hr0
                have hr0U : rU = 0 := (bv32_eq_iff rU 0).mp hr0
                apply hQ 1#64; right; refine ⟨rfl, haBd, hbBd, ?_⟩
                rw [ite_eq_right (not_or.mpr ⟨ha0U, hb0U⟩), ite_eq_right ha1U,
                  ite_eq_right hb1U, ite_eq_right habU, ite_eq_left hinvU]
                exact hr0U
              · exact hQ 0#64 (Or.inl rfl)
            · have hinvU : aU ≠ (bU ^^^ 1) :=
                fun h => hinvNe ((bv32_eq_iff aU (bU ^^^ 1)).mpr h)
              rw [bv32_and1_eq rU]
              refine ⟨fun hev => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
              have hevU : (rU &&& 1) = 0 := (bv32_eq_iff (rU &&& 1) 0).mp hev
              rw [bv32_ushr1_eq rU, extuw_toBitVec (rU >>> 1),
                bv64_ule_ofNat (by omega) (by omega)]
              refine ⟨fun hge => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
              have hgeN : nAtoms ≤ (rU >>> 1).toNat := of_decide_eq_true hge
              rw [bv64_ult_ofNat (by omega) (by omega)]
              refine ⟨fun hlt => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
              have hltN : (rU >>> 1).toNat < total := of_decide_eq_true hlt
              let idx := (rU >>> 1).toNat - nAtoms
              rw [bv64_sub_ofNat hgeN (by omega), bv64_8mul_toNat (by omega : idx < 2 ^ 64),
                bv64_lit_add aig 20 (8 * idx) (by omega)]
              have hidxLt : idx < nG := by omega
              refine ⟨_, loadVal_u32_At (off := 20 + 8 * idx) (by omega) h64 hm, ?_⟩
              rw [bv64_add_lit aig (20 + 8 * idx) 4 (by omega)]
              refine ⟨_, loadVal_u32_At (off := 20 + 8 * idx + 4) (by omega) h64 hm, ?_⟩
              let gl := rdU32At aigBs (20 + 8 * idx)
              let gr := rdU32At aigBs (20 + 8 * idx + 4)
              have hOkPair : ((gl = aU ∧ gr = bU) ∨ (gl = bU ∧ gr = aU)) →
                  CheckAndRaw aigBs rU aU bU := by
                intro hp
                refine ⟨haBd, hbBd, ?_⟩
                simp only [ha0U, hb0U, or_self, ↓reduceIte, ha1U, hb1U, habU, hinvU]
                exact ⟨hevU, hgeN, hltN, hp⟩
              refine ⟨fun hm1l => ?_, fun _ => ?_⟩
              · have hglA : gl = aU := (bv32_eq_iff gl aU).mp hm1l
                refine ⟨fun hm1r => ?_, fun _ => ?_⟩
                · have hgrB : gr = bU := (bv32_eq_iff gr bU).mp hm1r
                  exact hQ 1#64 (Or.inr ⟨rfl, hOkPair (Or.inl ⟨hglA, hgrB⟩)⟩)
                · refine ⟨fun hm2l => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
                  have hglB : gl = bU := (bv32_eq_iff gl bU).mp hm2l
                  split
                  · rename_i hgrA
                    exact hQ 1#64 (Or.inr
                      ⟨rfl, hOkPair (Or.inr ⟨hglB, (bv32_eq_iff gr aU).mp hgrA⟩)⟩)
                  · exact hQ 0#64 (Or.inl rfl)
              · refine ⟨fun hm2l => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
                have hglB : gl = bU := (bv32_eq_iff gl bU).mp hm2l
                split
                · rename_i hgrA
                  exact hQ 1#64 (Or.inr ⟨rfl, hOkPair (Or.inr ⟨hglB, (bv32_eq_iff gr aU).mp hgrA⟩)⟩)
                · exact hQ 0#64 (Or.inl rfl)

@[expose] def waCheckXorSpec : Spec [i64, i32, i32, i32, i32, i32] [i64] :=
  fun (aig, res, a, b, w1, w2, ()) m Q _ =>
    ∃ (aigBs : List UInt8) (R : Mem 64 → Prop),
      AigGatesWf aigBs ∧
      (Eq (aigBs.At aig) ⋆ R) m ∧
      (∀ rc : BitVec 64,
        (rc = 0#64 ∨ (rc = 1#64 ∧
          CheckXorRaw aigBs (UInt32.ofBitVec res) (UInt32.ofBitVec a) (UInt32.ofBitVec b)
            (UInt32.ofBitVec w1) (UInt32.ofBitVec w2))) →
        Q (rc, ()) m)

theorem waCheckXor_wp (Γ : Env)
    (hAnd : ∀ xs m Q X, waCheckAndSpec xs m Q X →
      Γ "wa_check_and" [i64, i32, i32, i32] [i64] xs m Q X) :
    ∀ xs m Q X, waCheckXorSpec xs m Q X → Func.wp Γ waCheckXorBody xs m Q X := by
  rintro ⟨aig, res, a, b, w1, w2, ⟨⟩⟩ m Q X ⟨aigBs, R, hWf, hm, hQ⟩
  let rU := UInt32.ofBitVec res; let aU := UInt32.ofBitVec a; let bU := UInt32.ofBitVec b
  let w1U := UInt32.ofBitVec w1; let w2U := UInt32.ofBitVec w2
  dsimp only [Func.wp, waCheckXorBody]
  refine stepCall (fun (rc, ()) m1 =>
    m = m1 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧ CheckAndRaw aigBs w1U aU bU)))
    (hAnd (aig, w1, a, b, ()) m _ X ⟨aigBs, R, hWf, hm, fun rc h => ⟨rfl, h⟩⟩)
    fun ⟨rc1, ⟨⟩⟩ m1 ⟨hm1, hrc1⟩ => ?_
  rcases hm1 with rfl; t_wp_unfold
  rcases hrc1 with rfl | ⟨rfl, h1⟩
  · exact ⟨fun _ => hQ 0#64 (Or.inl rfl), fun h => absurd rfl h⟩
  · refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    refine stepCall (fun (rc, ()) m2 =>
      m = m2 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧ CheckAndRaw aigBs w2U (aU ^^^ 1) (bU ^^^ 1))))
      (hAnd (aig, w2, a ^^^ 1, b ^^^ 1, ()) m _ X ⟨aigBs, R, hWf, hm, fun rc h => ⟨rfl, h⟩⟩)
      fun ⟨rc2, ⟨⟩⟩ m2 ⟨hm2, hrc2⟩ => ?_
    rcases hm2 with rfl; t_wp_unfold
    rcases hrc2 with rfl | ⟨rfl, h2⟩
    · exact ⟨fun _ => hQ 0#64 (Or.inl rfl), fun h => absurd rfl h⟩
    · refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      refine stepCall (fun (rc, ()) m3 =>
        m = m3 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧ CheckAndRaw aigBs rU (w1U ^^^ 1) (w2U ^^^ 1))))
        (hAnd (aig, res, w1 ^^^ 1, w2 ^^^ 1, ()) m _ X ⟨aigBs, R, hWf, hm, fun rc h => ⟨rfl, h⟩⟩)
        fun ⟨rc3, ⟨⟩⟩ m3 ⟨hm3, hrc3⟩ => ?_
      rcases hm3 with rfl; t_wp_unfold
      rcases hrc3 with rfl | ⟨rfl, h3⟩
      · exact hQ 0#64 (Or.inl rfl)
      · exact hQ 1#64 (Or.inr ⟨rfl, h1, h2, h3⟩)

@[expose] def waCheckIteSpec : Spec [i64, i32, i32, i32, i32, i64] [i64] :=
  fun (aig, c, t, f, res, aux, ()) m Q _ =>
    ∃ (aigBs witBs : List UInt8) (wit : BitVec 64) (auxOff : Nat) (R1 R2 : Mem 64 → Prop),
      AigGatesWf aigBs ∧
      witBs.length ≤ 2 ^ 64 ∧
      auxOff + 8 ≤ witBs.length ∧
      aux = wit + BitVec.ofNat 64 auxOff ∧
      (Eq (aigBs.At aig) ⋆ R1) m ∧
      (Eq (witBs.At wit) ⋆ R2) m ∧
      (∀ rc : BitVec 64,
        (rc = 0#64 ∨ (rc = 1#64 ∧
          CheckIteRaw aigBs (UInt32.ofBitVec res) (UInt32.ofBitVec c)
            (UInt32.ofBitVec t) (UInt32.ofBitVec f)
            (rdU32At witBs auxOff) (rdU32At witBs (auxOff + 4)))) →
        Q (rc, ()) m)

theorem waCheckIte_wp (Γ : Env)
    (hAnd : ∀ xs m Q X, waCheckAndSpec xs m Q X →
      Γ "wa_check_and" [i64, i32, i32, i32] [i64] xs m Q X) :
    ∀ xs m Q X, waCheckIteSpec xs m Q X → Func.wp Γ waCheckIteBody xs m Q X := by
  rintro ⟨aig, c, t, f, res, aux, ⟨⟩⟩ m Q X
    ⟨aigBs, witBs, wit, auxOff, R1, R2, hWf, hwLen, hAuxFit, hAuxEq, hm1, hm2, hQ⟩
  let cU := UInt32.ofBitVec c; let tU := UInt32.ofBitVec t
  let fU := UInt32.ofBitVec f; let rU := UInt32.ofBitVec res
  dsimp only [Func.wp, waCheckIteBody]; t_wp_unfold
  refine ⟨fun htf => ?_, fun _ => ?_⟩
  · have htfU : tU = fU := (bv32_eq_iff tU fU).mp htf
    refine ⟨fun hrt => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
    have hrtU : rU = tU := (bv32_eq_iff rU tU).mp hrt
    rcases hWf with ⟨h20, h64, hTot, _⟩
    let nAtoms := aigHdrAtoms aigBs
    let nG := aigHdrGates aigBs
    refine ⟨_, loadVal_u32_At_zero (by omega) h64 hm1, ?_⟩
    refine ⟨_, loadVal_u32_At (off := 4) (by omega) h64 hm1, ?_⟩
    refine ⟨_, loadVal_u32_At (off := 8) (by omega) h64 hm1, ?_⟩
    refine ⟨_, loadVal_u32_At (off := 12) (by omega) h64 hm1, ?_⟩
    refine ⟨_, loadVal_u32_At (off := 16) (by omega) h64 hm1, ?_⟩
    have hSel :
        (if (rdU32At aigBs 0).toBitVec = 843269443 then (0 : BitVec 32)
          else (rdU32At aigBs 4).toBitVec).setWidth 64 +
        (rdU32At aigBs 8).toBitVec.setWidth 64 + 1 = BitVec.ofNat 64 nAtoms ∧
        (if (rdU32At aigBs 0).toBitVec = 843269443 then (rdU32At aigBs 12).toBitVec
          else (rdU32At aigBs 16).toBitVec).setWidth 64 = BitVec.ofNat 64 nG := by
      by_cases hC : rdU32At aigBs 0 = cec2Magic
      · have hEq : (rdU32At aigBs 0).toBitVec = 843269443 := by rw [hC]; rfl
        simp only [hEq, ↓reduceIte, extuw_toBitVec]
        have hA : nAtoms = (rdU32At aigBs 8).toNat + 1 := aigHdrAtoms_cec2 hC
        have hG : nG = (rdU32At aigBs 12).toNat := aigHdrGates_cec2 hC
        have h8Lt : (rdU32At aigBs 8).toNat < 2 ^ 32 := (rdU32At aigBs 8).toNat_lt
        exact ⟨by rw [show (0 : BitVec 32).setWidth 64 = 0#64 from rfl, BitVec.zero_add,
            bv64_ofNat_add_lit _ 1 (by omega), hA], by rw [hG]⟩
      · have hNe : (rdU32At aigBs 0).toBitVec ≠ 843269443 := fun h =>
          hC ((bv32_eq_iff _ cec2Magic).mp h)
        simp only [hNe, ↓reduceIte, extuw_toBitVec]
        have hA : nAtoms = (rdU32At aigBs 4).toNat + (rdU32At aigBs 8).toNat + 1 := by
          unfold nAtoms aigHdrAtoms; rw [ite_eq_right hC]
        have hG : nG = (rdU32At aigBs 16).toNat := by
          unfold nG aigHdrGates; rw [ite_eq_right hC]
        have h4Lt : (rdU32At aigBs 4).toNat < 2 ^ 32 := (rdU32At aigBs 4).toNat_lt
        have h8Lt : (rdU32At aigBs 8).toNat < 2 ^ 32 := (rdU32At aigBs 8).toNat_lt
        exact ⟨by rw [bv64_ofNat_add (by omega), bv64_ofNat_add_lit _ 1 (by omega), hA],
          by rw [hG]⟩
    have hvtLt : (tU >>> 1).toNat < 2 ^ 32 := (tU >>> 1).toNat_lt
    simp only [hSel.1, hSel.2, bv64_ofNat_add (by omega : nAtoms + nG < 2 ^ 64),
      show t = tU.toBitVec from rfl, bv32_ushr1_eq tU, extuw_toBitVec (tU >>> 1)]
    rw [bv64_ult_ofNat (x := (tU >>> 1).toNat) (y := nAtoms + nG) (by omega) (by omega)]
    by_cases hbd : (tU >>> 1).toNat < nAtoms + nG
    · simp only [decide_eq_true hbd, ↓reduceIte]
      exact hQ 1#64 (Or.inr ⟨rfl, Or.inl ⟨htfU, hrtU, hbd⟩⟩)
    · simp only [decide_eq_false hbd, Bool.false_eq_true, ↓reduceIte]
      exact hQ 0#64 (Or.inl rfl)
  · subst hAuxEq
    refine ⟨_, loadVal_u32_At (off := auxOff) (by omega) hwLen hm2, ?_⟩
    rw [bv64_add_lit wit auxOff 4 (by omega)]
    refine ⟨_, loadVal_u32_At (off := auxOff + 4) (by omega) hwLen hm2, ?_⟩
    let w1 := rdU32At witBs auxOff
    let w2 := rdU32At witBs (auxOff + 4)
    refine stepCall (fun (rc, ()) m1 =>
      m = m1 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧ CheckAndRaw aigBs w1 cU tU)))
      (hAnd (aig, w1.toBitVec, c, t, ()) m _ X ⟨aigBs, R1, hWf, hm1, fun rc h => ⟨rfl, h⟩⟩)
      fun ⟨rc1, ⟨⟩⟩ m1 ⟨hm1', hrc1⟩ => ?_
    rcases hm1' with rfl; t_wp_unfold
    rcases hrc1 with rfl | ⟨rfl, h1⟩
    · exact ⟨fun _ => hQ 0#64 (Or.inl rfl), fun h => absurd rfl h⟩
    · refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      refine stepCall (fun (rc, ()) m2 =>
        m = m2 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧ CheckAndRaw aigBs w2 (cU ^^^ 1) fU)))
        (hAnd (aig, w2.toBitVec, c ^^^ 1, f, ()) m _ X
          ⟨aigBs, R1, hWf, hm1, fun rc h => ⟨rfl, h⟩⟩)
        fun ⟨rc2, ⟨⟩⟩ m2 ⟨hm2', hrc2⟩ => ?_
      rcases hm2' with rfl; t_wp_unfold
      rcases hrc2 with rfl | ⟨rfl, h2⟩
      · exact ⟨fun _ => hQ 0#64 (Or.inl rfl), fun h => absurd rfl h⟩
      · refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        refine stepCall (fun (rc, ()) m3 =>
          m = m3 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧ CheckOrRaw aigBs rU w1 w2)))
          (hAnd (aig, res ^^^ 1, w1.toBitVec ^^^ 1, w2.toBitVec ^^^ 1, ()) m _ X
            ⟨aigBs, R1, hWf, hm1, fun rc h => ⟨rfl, h⟩⟩)
          fun ⟨rc3, ⟨⟩⟩ m3 ⟨hm3', hrc3⟩ => ?_
        rcases hm3' with rfl; t_wp_unfold
        rcases hrc3 with rfl | ⟨rfl, h3⟩
        · exact hQ 0#64 (Or.inl rfl)
        · exact hQ 1#64 (Or.inr ⟨rfl, Or.inr ⟨h1, h2, h3⟩⟩)

@[expose] def waCheckFaSpec : Spec [i64, i32, i32, i32, i32, i64] [i64] :=
  fun (aig, a, b, cin, sum, aux, ()) m Q _ =>
    ∃ (aigBs witBs : List UInt8) (wit : BitVec 64) (auxOff : Nat) (R1 R2 : Mem 64 → Prop),
      AigGatesWf aigBs ∧
      witBs.length ≤ 2 ^ 64 ∧
      auxOff + 32 ≤ witBs.length ∧
      aux = wit + BitVec.ofNat 64 auxOff ∧
      (Eq (aigBs.At aig) ⋆ R1) m ∧
      (Eq (witBs.At wit) ⋆ R2) m ∧
      (∀ rc : BitVec 64,
        (rc = 0#64 ∨ (rc = 1#64 ∧
          CheckFaRaw aigBs (UInt32.ofBitVec sum) (rdU32At witBs (auxOff + 28))
            (UInt32.ofBitVec a) (UInt32.ofBitVec b) (UInt32.ofBitVec cin)
            (rdU32At witBs auxOff) (rdU32At witBs (auxOff + 4))
            (rdU32At witBs (auxOff + 8)) (rdU32At witBs (auxOff + 12))
            (rdU32At witBs (auxOff + 16)) (rdU32At witBs (auxOff + 20))
            (rdU32At witBs (auxOff + 24)))) →
        Q (rc, ()) m)

theorem waCheckFa_wp (Γ : Env)
    (hAnd : ∀ xs m Q X, waCheckAndSpec xs m Q X →
      Γ "wa_check_and" [i64, i32, i32, i32] [i64] xs m Q X)
    (hXor : ∀ xs m Q X, waCheckXorSpec xs m Q X →
      Γ "wa_check_xor" [i64, i32, i32, i32, i32, i32] [i64] xs m Q X) :
    ∀ xs m Q X, waCheckFaSpec xs m Q X → Func.wp Γ waCheckFaBody xs m Q X := by
  rintro ⟨aig, a, b, cin, sum, aux, ⟨⟩⟩ m Q X
    ⟨aigBs, witBs, wit, auxOff, R1, R2, hWf, hwLen, hAuxFit, hAuxEq, hm1, hm2, hQ⟩
  subst hAuxEq
  let aU := UInt32.ofBitVec a; let bU := UInt32.ofBitVec b
  let cU := UInt32.ofBitVec cin; let sU := UInt32.ofBitVec sum
  dsimp only [Func.wp, waCheckFaBody]; t_wp_unfold
  refine ⟨_, loadVal_u32_At (off := auxOff) (by omega) hwLen hm2, ?_⟩
  rw [bv64_add_lit wit auxOff 4 (by omega)]
  refine ⟨_, loadVal_u32_At (off := auxOff + 4) (by omega) hwLen hm2, ?_⟩
  rw [bv64_add_lit wit auxOff 8 (by omega)]
  refine ⟨_, loadVal_u32_At (off := auxOff + 8) (by omega) hwLen hm2, ?_⟩
  rw [bv64_add_lit wit auxOff 12 (by omega)]
  refine ⟨_, loadVal_u32_At (off := auxOff + 12) (by omega) hwLen hm2, ?_⟩
  rw [bv64_add_lit wit auxOff 16 (by omega)]
  refine ⟨_, loadVal_u32_At (off := auxOff + 16) (by omega) hwLen hm2, ?_⟩
  rw [bv64_add_lit wit auxOff 20 (by omega)]
  refine ⟨_, loadVal_u32_At (off := auxOff + 20) (by omega) hwLen hm2, ?_⟩
  rw [bv64_add_lit wit auxOff 24 (by omega)]
  refine ⟨_, loadVal_u32_At (off := auxOff + 24) (by omega) hwLen hm2, ?_⟩
  rw [bv64_add_lit wit auxOff 28 (by omega)]
  refine ⟨_, loadVal_u32_At (off := auxOff + 28) (by omega) hwLen hm2, ?_⟩
  let w1 := rdU32At witBs auxOff; let w2 := rdU32At witBs (auxOff + 4)
  let axb := rdU32At witBs (auxOff + 8); let w3 := rdU32At witBs (auxOff + 12)
  let w4 := rdU32At witBs (auxOff + 16); let ab := rdU32At witBs (auxOff + 20)
  let cAxb := rdU32At witBs (auxOff + 24); let cout := rdU32At witBs (auxOff + 28)
  refine stepCall (fun (rc, ()) m1 =>
    m = m1 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧ CheckXorRaw aigBs axb aU bU w1 w2)))
    (hXor (aig, axb.toBitVec, a, b, w1.toBitVec, w2.toBitVec, ()) m _ X
      ⟨aigBs, R1, hWf, hm1, fun rc h => ⟨rfl, h⟩⟩)
    fun ⟨rc1, ⟨⟩⟩ m1 ⟨hm1', hrc1⟩ => ?_
  rcases hm1' with rfl; t_wp_unfold
  rcases hrc1 with rfl | ⟨rfl, h1⟩
  · exact ⟨fun _ => hQ 0#64 (Or.inl rfl), fun h => absurd rfl h⟩
  · refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    refine stepCall (fun (rc, ()) m2 =>
      m = m2 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧ CheckXorRaw aigBs sU axb cU w3 w4)))
      (hXor (aig, sum, axb.toBitVec, cin, w3.toBitVec, w4.toBitVec, ()) m _ X
        ⟨aigBs, R1, hWf, hm1, fun rc h => ⟨rfl, h⟩⟩)
      fun ⟨rc2, ⟨⟩⟩ m2 ⟨hm2', hrc2⟩ => ?_
    rcases hm2' with rfl; t_wp_unfold
    rcases hrc2 with rfl | ⟨rfl, h2⟩
    · exact ⟨fun _ => hQ 0#64 (Or.inl rfl), fun h => absurd rfl h⟩
    · refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      refine stepCall (fun (rc, ()) m3 =>
        m = m3 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧ CheckAndRaw aigBs ab aU bU)))
        (hAnd (aig, ab.toBitVec, a, b, ()) m _ X
          ⟨aigBs, R1, hWf, hm1, fun rc h => ⟨rfl, h⟩⟩)
        fun ⟨rc3, ⟨⟩⟩ m3 ⟨hm3', hrc3⟩ => ?_
      rcases hm3' with rfl; t_wp_unfold
      rcases hrc3 with rfl | ⟨rfl, h3⟩
      · exact ⟨fun _ => hQ 0#64 (Or.inl rfl), fun h => absurd rfl h⟩
      · refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        refine stepCall (fun (rc, ()) m4 =>
          m = m4 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧ CheckAndRaw aigBs cAxb axb cU)))
          (hAnd (aig, cAxb.toBitVec, axb.toBitVec, cin, ()) m _ X
            ⟨aigBs, R1, hWf, hm1, fun rc h => ⟨rfl, h⟩⟩)
          fun ⟨rc4, ⟨⟩⟩ m4 ⟨hm4', hrc4⟩ => ?_
        rcases hm4' with rfl; t_wp_unfold
        rcases hrc4 with rfl | ⟨rfl, h4⟩
        · exact ⟨fun _ => hQ 0#64 (Or.inl rfl), fun h => absurd rfl h⟩
        · refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          refine stepCall (fun (rc, ()) m5 =>
            m = m5 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧ CheckOrRaw aigBs cout ab cAxb)))
            (hAnd (aig, cout.toBitVec ^^^ 1, ab.toBitVec ^^^ 1,
              cAxb.toBitVec ^^^ 1, ()) m _ X ⟨aigBs, R1, hWf, hm1, fun rc h => ⟨rfl, h⟩⟩)
            fun ⟨rc5, ⟨⟩⟩ m5 ⟨hm5', hrc5⟩ => ?_
          rcases hm5' with rfl; t_wp_unfold
          rcases hrc5 with rfl | ⟨rfl, h5⟩
          · exact hQ 0#64 (Or.inl rfl)
          · exact hQ 1#64 (Or.inr ⟨rfl, h1, h2, h3, h4, h5⟩)

/-! ## 4. Compound Checkers: `addsub`, `cmp`, `eq`, `shift`, `mul` -/

@[expose] def waCheckAddSubSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (aig, aPtr, bPtr, outPtr, aux, wAndSub, ()) m Q _ =>
    ∃ (aigBs witBs : List UInt8) (wit : BitVec 64)
      (aOff bOff outOff auxOff w : Nat) (isSub : Bool) (R1 R2 : Mem 64 → Prop),
      AigGatesWf aigBs ∧
      witBs.length ≤ 2 ^ 64 ∧
      w < 2 ^ 32 ∧
      aOff + 4 * w ≤ witBs.length ∧
      bOff + 4 * w ≤ witBs.length ∧
      outOff + 4 * w ≤ witBs.length ∧
      auxOff + 32 * w ≤ witBs.length ∧
      aPtr = wit + BitVec.ofNat 64 aOff ∧
      bPtr = wit + BitVec.ofNat 64 bOff ∧
      outPtr = wit + BitVec.ofNat 64 outOff ∧
      aux = wit + BitVec.ofNat 64 auxOff ∧
      wAndSub = BitVec.ofNat 64 (2 * w + if isSub then 1 else 0) ∧
      (Eq (aigBs.At aig) ⋆ R1) m ∧
      (Eq (witBs.At wit) ⋆ R2) m ∧
      (∀ rc : BitVec 64,
        (rc = 0#64 ∨ (rc = 1#64 ∧
          ∀ j < w,
            let cin := if j = 0 then (if isSub then 1 else 0)
                       else rdU32At witBs (auxOff + 32 * (j - 1) + 28)
            let bLit := if isSub then rdU32At witBs (bOff + 4 * j) ^^^ 1
                        else rdU32At witBs (bOff + 4 * j)
            let faOff := auxOff + 32 * j
            CheckFaRaw aigBs (rdU32At witBs (outOff + 4 * j)) (rdU32At witBs (faOff + 28))
              (rdU32At witBs (aOff + 4 * j)) bLit cin
              (rdU32At witBs faOff) (rdU32At witBs (faOff + 4))
              (rdU32At witBs (faOff + 8)) (rdU32At witBs (faOff + 12))
              (rdU32At witBs (faOff + 16)) (rdU32At witBs (faOff + 20))
              (rdU32At witBs (faOff + 24)))) →
        Q (rc, ()) m)

theorem waCheckAddSub_wp (Γ : Env)
    (hFa : ∀ xs m Q X, waCheckFaSpec xs m Q X →
      Γ "wa_check_fa" [i64, i32, i32, i32, i32, i64] [i64] xs m Q X) :
    ∀ xs m Q X, waCheckAddSubSpec xs m Q X → Func.wp Γ waCheckAddSubBody xs m Q X := by
  rintro ⟨aig, aPtr, bPtr, outPtr, aux, wAndSub, ⟨⟩⟩ m Q X
    ⟨aigBs, witBs, wit, aOff, bOff, outOff, auxOff, w, isSub, R1, R2,
      hWf, hwLen, hwLt, haF, hbF, hoF, haxF, haP, hbP, hoP, haxP, hws, hm1, hm2, hQ⟩
  subst haP hbP hoP haxP hws
  let sb : Nat := if isSub then 1 else 0
  have hsb : sb < 2 := by dsimp [sb]; cases isSub <;> decide
  dsimp only [Func.wp, waCheckAddSubBody]; t_wp_unfold
  have hshr : (BitVec.ofNat 64 (2 * w + sb) >>> 1) = BitVec.ofNat 64 w := by
    rw [bv64_shr_nat (by omega)]; congr 1; omega
  have hand : (BitVec.ofNat 64 (2 * w + sb) &&& (1 : BitVec 64)) = BitVec.ofNat 64 sb := by
    rw [bv64_and_1 (by omega)]; congr 1; omega
  rw [hshr]
  by_cases hw0 : w = 0
  · subst hw0
    exact ⟨fun _ => hQ 1#64 (Or.inr ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩),
      fun h => absurd rfl h⟩
  · have hwNe : BitVec.ofNat 64 w ≠ 0#64 := fun h =>
      hw0 ((bv64_ofNat_eq_lit_iff (by omega) (by decide)).mp h)
    refine ⟨fun h => absurd h hwNe, fun _ => ?_⟩
    rw [hand]
    let subU : UInt32 := if isSub then 1 else 0
    have htr : BitVec.setWidth 32 (BitVec.ofNat 64 sb) = subU.toBitVec := by
      dsimp [sb, subU]; cases isSub <;> rfl
    rw [htr]
    let invProp (j : Nat) : Prop :=
      ∀ k < j,
        let cin := if k = 0 then subU else rdU32At witBs (auxOff + 32 * (k - 1) + 28)
        let bLit := if isSub then rdU32At witBs (bOff + 4 * k) ^^^ 1
                    else rdU32At witBs (bOff + 4 * k)
        let faOff := auxOff + 32 * k
        CheckFaRaw aigBs (rdU32At witBs (outOff + 4 * k)) (rdU32At witBs (faOff + 28))
          (rdU32At witBs (aOff + 4 * k)) bLit cin
          (rdU32At witBs faOff) (rdU32At witBs (faOff + 4))
          (rdU32At witBs (faOff + 8)) (rdU32At witBs (faOff + 12))
          (rdU32At witBs (faOff + 16)) (rdU32At witBs (faOff + 20))
          (rdU32At witBs (faOff + 24))
    refine wp_loop_break_group
      (fun () mEnd => m = mEnd ∧ invProp w)
      (fun rem (jv, cinv, ()) mL =>
        ∃ j : Nat, j < w ∧ rem = w - j ∧ jv = BitVec.ofNat 64 j ∧ m = mL ∧
        cinv = (if j = 0 then subU else rdU32At witBs (auxOff + 32 * (j - 1) + 28)).toBitVec ∧
        invProp j)
      (fun _ () mEnd ⟨hmEnd, hAll⟩ => by
        rcases hmEnd with rfl; dsimp only [Blocks.get_here]; t_wp_unfold
        exact hQ 1#64 (Or.inr ⟨rfl, hAll⟩))
      ?_
      (fun _ L _ hL => by
        t_wp_unfold
        exact hL w (0, subU.toBitVec, ()) m ⟨0, by omega, by omega, rfl, rfl, by simp,
          fun k hk => absurd hk (Nat.not_lt_zero k)⟩)
    rintro B L rem ⟨jv, cinv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, rfl, hInv⟩
    dsimp only [Blocks.get_here]; t_wp_unfold
    rw [show (BitVec.ofNat 64 j <<< 2) = BitVec.ofNat 64 (4 * j) by
          simpa [Nat.mul_comm] using bv64_shl_nat (n := j) (s := 2) (by omega),
        bv64_add_ofNat wit (by omega : aOff + 4 * j < 2 ^ 64)]
    refine ⟨_, loadVal_u32_At (off := aOff + 4 * j) (by omega) hwLen hm2, ?_⟩
    rw [bv64_add_ofNat wit (by omega : bOff + 4 * j < 2 ^ 64)]
    refine ⟨_, loadVal_u32_At (off := bOff + 4 * j) (by omega) hwLen hm2, ?_⟩
    rw [bv64_add_ofNat wit (by omega : outOff + 4 * j < 2 ^ 64)]
    refine ⟨_, loadVal_u32_At (off := outOff + 4 * j) (by omega) hwLen hm2, ?_⟩
    rw [show (BitVec.ofNat 64 j <<< 5) = BitVec.ofNat 64 (32 * j) by
          simpa [Nat.mul_comm] using bv64_shl_nat (n := j) (s := 5) (by omega),
        bv64_add_ofNat wit (by omega : auxOff + 32 * j < 2 ^ 64)]
    let bLit : UInt32 := if isSub then rdU32At witBs (bOff + 4 * j) ^^^ 1
                         else rdU32At witBs (bOff + 4 * j)
    have hbXor : ((rdU32At witBs (bOff + 4 * j)).toBitVec ^^^ subU.toBitVec) = bLit.toBitVec := by
      dsimp [subU, bLit]; cases isSub
      · exact bv32_xor0_eq _
      · exact bv32_xor1_eq _
    rw [hbXor]
    let cinU := if j = 0 then subU else rdU32At witBs (auxOff + 32 * (j - 1) + 28)
    let faOff := auxOff + 32 * j
    refine stepCall (fun (rc, ()) m1 =>
      m = m1 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧
        CheckFaRaw aigBs (rdU32At witBs (outOff + 4 * j)) (rdU32At witBs (faOff + 28))
          (rdU32At witBs (aOff + 4 * j)) bLit cinU
          (rdU32At witBs faOff) (rdU32At witBs (faOff + 4))
          (rdU32At witBs (faOff + 8)) (rdU32At witBs (faOff + 12))
          (rdU32At witBs (faOff + 16)) (rdU32At witBs (faOff + 20))
          (rdU32At witBs (faOff + 24)))))
      (hFa (aig, (rdU32At witBs (aOff + 4 * j)).toBitVec, bLit.toBitVec, cinU.toBitVec,
        (rdU32At witBs (outOff + 4 * j)).toBitVec, wit + BitVec.ofNat 64 faOff, ()) m _ X
        ⟨aigBs, witBs, wit, faOff, R1, R2, hWf, hwLen, by omega, rfl, hm1, hm2,
          fun rc h => ⟨rfl, h⟩⟩)
      fun ⟨rc, ⟨⟩⟩ m1 ⟨hm1', hrc⟩ => ?_
    rcases hm1' with rfl; t_wp_unfold
    rcases hrc with rfl | ⟨rfl, hFaJ⟩
    · exact ⟨fun _ => hQ 0#64 (Or.inl rfl), fun h => absurd rfl h⟩
    · refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      rw [bv64_add_lit wit faOff 28 (by omega)]
      refine ⟨_, loadVal_u32_At (off := faOff + 28) (by omega) hwLen hm2, ?_⟩
      rw [bv64_ofNat_add_lit j 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
      have hInv' : invProp (j + 1) := by
        intro k hk; by_cases hkj : k < j
        · exact hInv k hkj
        · have hkeq : k = j := by omega
          subst hkeq; exact hFaJ
      refine ⟨fun hmore => hL (w - (j + 1)) _ _ (by have := of_decide_eq_true hmore; omega)
          ⟨j + 1, of_decide_eq_true hmore, rfl, rfl, rfl, by simp [faOff], hInv'⟩,
        fun hdone => ?_⟩
      have hjeq : j + 1 = w := by have := of_decide_eq_false hdone; omega
      exact hB () _ ⟨rfl, hjeq ▸ hInv'⟩

@[expose] def waCheckCmpSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (aig, aPtr, bPtr, outPtr, aux, wAndSlt, ()) m Q _ =>
    ∃ (aigBs witBs : List UInt8) (wit : BitVec 64)
      (aOff bOff outOff auxOff w : Nat) (isSlt : Bool) (R1 R2 : Mem 64 → Prop),
      AigGatesWf aigBs ∧
      witBs.length ≤ 2 ^ 64 ∧
      w < 2 ^ 32 ∧
      aOff + 4 * w ≤ witBs.length ∧
      bOff + 4 * w ≤ witBs.length ∧
      outOff + 4 ≤ witBs.length ∧
      auxOff + 36 * w ≤ witBs.length ∧
      aPtr = wit + BitVec.ofNat 64 aOff ∧
      bPtr = wit + BitVec.ofNat 64 bOff ∧
      outPtr = wit + BitVec.ofNat 64 outOff ∧
      aux = wit + BitVec.ofNat 64 auxOff ∧
      wAndSlt = BitVec.ofNat 64 (2 * w + if isSlt then 1 else 0) ∧
      (Eq (aigBs.At aig) ⋆ R1) m ∧
      (Eq (witBs.At wit) ⋆ R2) m ∧
      (∀ rc : BitVec 64,
        (rc = 0#64 ∨ (rc = 1#64 ∧
          if w = 0 then rdU32At witBs outOff = 0
          else
            let flip (j : Nat) (l : UInt32) := if isSlt && j == w - 1 then l ^^^ 1 else l
            let cinAt (k : Nat) := if k = 0 then 1 else rdU32At witBs (auxOff + 36 * (k - 1) + 32)
            (∀ j < w,
              let base := auxOff + 36 * j
              CheckFaRaw aigBs (rdU32At witBs (base + 28)) (rdU32At witBs (base + 32))
                (flip j (rdU32At witBs (aOff + 4 * j)))
                (flip j (rdU32At witBs (bOff + 4 * j)) ^^^ 1) (cinAt j)
                (rdU32At witBs base) (rdU32At witBs (base + 4))
                (rdU32At witBs (base + 8)) (rdU32At witBs (base + 12))
                (rdU32At witBs (base + 16)) (rdU32At witBs (base + 20))
                (rdU32At witBs (base + 24))) ∧
            rdU32At witBs outOff = cinAt w ^^^ 1)) →
        Q (rc, ()) m)

theorem waCheckCmp_wp (Γ : Env)
    (hAnd : ∀ xs m Q X, waCheckAndSpec xs m Q X →
      Γ "wa_check_and" [i64, i32, i32, i32] [i64] xs m Q X)
    (hXor : ∀ xs m Q X, waCheckXorSpec xs m Q X →
      Γ "wa_check_xor" [i64, i32, i32, i32, i32, i32] [i64] xs m Q X) :
    ∀ xs m Q X, waCheckCmpSpec xs m Q X → Func.wp Γ waCheckCmpBody xs m Q X := by
  rintro ⟨aig, aPtr, bPtr, outPtr, aux, wAndSlt, ⟨⟩⟩ m Q X
    ⟨aigBs, witBs, wit, aOff, bOff, outOff, auxOff, w, isSlt, R1, R2,
      hWf, hwLen, hwLt, haF, hbF, hoF, haxF, haP, hbP, hoP, haxP, hws, hm1, hm2, hQ⟩
  subst haP hbP hoP haxP hws
  let sb : Nat := if isSlt then 1 else 0
  have hsb : sb < 2 := by dsimp [sb]; cases isSlt <;> decide
  dsimp only [Func.wp, waCheckCmpBody]; t_wp_unfold
  have hshr : (BitVec.ofNat 64 (2 * w + sb) >>> 1) = BitVec.ofNat 64 w := by
    rw [bv64_shr_nat (by omega)]; congr 1; omega
  have hand : (BitVec.ofNat 64 (2 * w + sb) &&& (1 : BitVec 64)) = BitVec.ofNat 64 sb := by
    rw [bv64_and_1 (by omega)]; congr 1; omega
  rw [hshr]
  refine ⟨_, loadVal_u32_At (off := outOff) hoF hwLen hm2, ?_⟩
  let outL := rdU32At witBs outOff
  by_cases hw0 : w = 0
  · subst hw0
    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    split
    · rename_i hz
      exact hQ 1#64 (Or.inr ⟨rfl, by simp [(bv32_eq_iff outL 0).mp hz, outL]⟩)
    · exact hQ 0#64 (Or.inl rfl)
  · have hwNe : BitVec.ofNat 64 w ≠ 0#64 := fun h =>
      hw0 ((bv64_ofNat_eq_lit_iff (by omega) (by decide)).mp h)
    refine ⟨fun h => absurd h hwNe, fun _ => ?_⟩
    rw [hand, bv64_sub_lit w 1 (by omega) (by omega)]
    let flip (j : Nat) (l : UInt32) := if isSlt && j == w - 1 then l ^^^ 1 else l
    let cinAt (k : Nat) := if k = 0 then 1 else rdU32At witBs (auxOff + 36 * (k - 1) + 32)
    let invProp (j : Nat) : Prop :=
      ∀ k < j,
        let base := auxOff + 36 * k
        CheckFaRaw aigBs (rdU32At witBs (base + 28)) (rdU32At witBs (base + 32))
          (flip k (rdU32At witBs (aOff + 4 * k)))
          (flip k (rdU32At witBs (bOff + 4 * k)) ^^^ 1) (cinAt k)
          (rdU32At witBs base) (rdU32At witBs (base + 4))
          (rdU32At witBs (base + 8)) (rdU32At witBs (base + 12))
          (rdU32At witBs (base + 16)) (rdU32At witBs (base + 20))
          (rdU32At witBs (base + 24))
    refine wp_loop_break_group
      (fun (fc, ()) mEnd => m = mEnd ∧ fc = (cinAt w).toBitVec ∧ invProp w)
      (fun rem (jv, cinv, ()) mL =>
        ∃ j : Nat, j < w ∧ rem = w - j ∧ jv = BitVec.ofNat 64 j ∧ m = mL ∧
        cinv = (cinAt j).toBitVec ∧ invProp j)
      (fun _ (fc, ()) mEnd ⟨hmEnd, hfc, hAll⟩ => by
        rcases hmEnd with rfl; subst hfc; dsimp only [Blocks.get_here]; t_wp_unfold
        rw [bv32_xor1_eq (cinAt w)]
        split
        · rename_i heq
          have heq' : outL = cinAt w ^^^ 1 := (bv32_eq_iff outL (cinAt w ^^^ 1)).mp heq
          exact hQ 1#64 (Or.inr ⟨rfl, by
            simp only [hw0, ↓reduceIte]
            exact ⟨hAll, by simpa only [cinAt, hw0, ↓reduceIte] using heq'⟩⟩)
        · exact hQ 0#64 (Or.inl rfl))
      ?_
      (fun _ L _ hL => by
        t_wp_unfold
        exact hL w (0, 1#32, ()) m ⟨0, by omega, by omega, rfl, rfl, by simp [cinAt],
          fun k hk => absurd hk (Nat.not_lt_zero k)⟩)
    rintro B L rem ⟨jv, cinv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, rfl, hInv⟩
    dsimp only [Blocks.get_here]; t_wp_unfold
    rw [show (BitVec.ofNat 64 j <<< 2) = BitVec.ofNat 64 (4 * j) by
          simpa [Nat.mul_comm] using bv64_shl_nat (n := j) (s := 2) (by omega),
        bv64_add_ofNat wit (by omega : aOff + 4 * j < 2 ^ 64)]
    refine ⟨_, loadVal_u32_At (off := aOff + 4 * j) (by omega) hwLen hm2, ?_⟩
    rw [bv64_add_ofNat wit (by omega : bOff + 4 * j < 2 ^ 64)]
    refine ⟨_, loadVal_u32_At (off := bOff + 4 * j) (by omega) hwLen hm2, ?_⟩
    rw [bv64_mul_lit j 36 (by omega) (by omega) (by decide),
        show j * 36 = 36 * j by omega,
        bv64_add_ofNat wit (by omega : auxOff + 36 * j < 2 ^ 64)]
    let base := auxOff + 36 * j
    rw [bv64_add_lit wit base 28 (by omega)]
    refine ⟨_, loadVal_u32_At (off := base + 28) (by omega) hwLen hm2, ?_⟩
    rw [bv64_add_lit wit base 32 (by omega)]
    refine ⟨_, loadVal_u32_At (off := base + 32) (by omega) hwLen hm2, ?_⟩
    refine ⟨_, loadVal_u32_At (off := base) (by omega) hwLen hm2, ?_⟩
    rw [bv64_add_lit wit base 4 (by omega)]
    refine ⟨_, loadVal_u32_At (off := base + 4) (by omega) hwLen hm2, ?_⟩
    rw [bv64_add_lit wit base 8 (by omega)]
    refine ⟨_, loadVal_u32_At (off := base + 8) (by omega) hwLen hm2, ?_⟩
    rw [bv64_add_lit wit base 12 (by omega)]
    refine ⟨_, loadVal_u32_At (off := base + 12) (by omega) hwLen hm2, ?_⟩
    rw [bv64_add_lit wit base 16 (by omega)]
    refine ⟨_, loadVal_u32_At (off := base + 16) (by omega) hwLen hm2, ?_⟩
    rw [bv64_add_lit wit base 20 (by omega)]
    refine ⟨_, loadVal_u32_At (off := base + 20) (by omega) hwLen hm2, ?_⟩
    rw [bv64_add_lit wit base 24 (by omega)]
    refine ⟨_, loadVal_u32_At (off := base + 24) (by omega) hwLen hm2, ?_⟩
    have hFlipEq : BitVec.setWidth 32
        (BitVec.ofNat 64 sb &&& if BitVec.ofNat 64 j = BitVec.ofNat 64 (w - 1)
          then (1 : BitVec 64) else (0 : BitVec 64)) =
        (if isSlt && j == w - 1 then (1 : UInt32) else 0).toBitVec := by
      by_cases h : j = w - 1
      · subst h; dsimp [sb]; cases isSlt <;> simp
      · have hne : BitVec.ofNat 64 j ≠ BitVec.ofNat 64 (w - 1) :=
          fun heq => h ((bv64_ofNat_eq_iff (by omega) (by omega)).mp heq)
        have hbf : (j == w - 1) = false := beq_false_of_ne h
        simp only [hne, ↓reduceIte, hbf, Bool.and_false]
        dsimp [sb]; cases isSlt <;> rfl
    have hFlipX (u : UInt32) :
        (u.toBitVec ^^^ (if isSlt && j == w - 1 then (1 : UInt32) else 0).toBitVec) =
        (flip j u).toBitVec := by
      dsimp [flip]; cases (isSlt && j == w - 1)
      · exact bv32_xor0_eq u
      · exact bv32_xor1_eq u
    rw [hFlipEq, hFlipX, hFlipX, bv32_xor1_eq]
    let al := flip j (rdU32At witBs (aOff + 4 * j))
    let bl := flip j (rdU32At witBs (bOff + 4 * j)) ^^^ 1
    let w1 := rdU32At witBs base; let w2 := rdU32At witBs (base + 4)
    let axb := rdU32At witBs (base + 8); let w3 := rdU32At witBs (base + 12)
    let w4 := rdU32At witBs (base + 16); let ab := rdU32At witBs (base + 20)
    let cAxb := rdU32At witBs (base + 24); let sl := rdU32At witBs (base + 28)
    let cout := rdU32At witBs (base + 32)
    refine stepCall (fun (rc, ()) m1 =>
      m = m1 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧ CheckXorRaw aigBs axb al bl w1 w2)))
      (hXor (aig, axb.toBitVec, al.toBitVec, bl.toBitVec, w1.toBitVec, w2.toBitVec, ())
        m _ X ⟨aigBs, R1, hWf, hm1, fun rc h => ⟨rfl, h⟩⟩)
      fun ⟨rc1, ⟨⟩⟩ m1 ⟨hm1', hrc1⟩ => ?_
    rcases hm1' with rfl; t_wp_unfold
    rcases hrc1 with rfl | ⟨rfl, h1⟩
    · exact ⟨fun _ => hQ 0#64 (Or.inl rfl), fun h => absurd rfl h⟩
    · refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      refine stepCall (fun (rc, ()) m2 =>
        m = m2 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧ CheckXorRaw aigBs sl axb (cinAt j) w3 w4)))
        (hXor (aig, sl.toBitVec, axb.toBitVec, (cinAt j).toBitVec, w3.toBitVec,
          w4.toBitVec, ()) m _ X ⟨aigBs, R1, hWf, hm1, fun rc h => ⟨rfl, h⟩⟩)
        fun ⟨rc2, ⟨⟩⟩ m2 ⟨hm2', hrc2⟩ => ?_
      rcases hm2' with rfl; t_wp_unfold
      rcases hrc2 with rfl | ⟨rfl, h2⟩
      · exact ⟨fun _ => hQ 0#64 (Or.inl rfl), fun h => absurd rfl h⟩
      · refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        refine stepCall (fun (rc, ()) m3 =>
          m = m3 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧ CheckAndRaw aigBs ab al bl)))
          (hAnd (aig, ab.toBitVec, al.toBitVec, bl.toBitVec, ()) m _ X
            ⟨aigBs, R1, hWf, hm1, fun rc h => ⟨rfl, h⟩⟩)
          fun ⟨rc3, ⟨⟩⟩ m3 ⟨hm3', hrc3⟩ => ?_
        rcases hm3' with rfl; t_wp_unfold
        rcases hrc3 with rfl | ⟨rfl, h3⟩
        · exact ⟨fun _ => hQ 0#64 (Or.inl rfl), fun h => absurd rfl h⟩
        · refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          refine stepCall (fun (rc, ()) m4 =>
            m = m4 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧ CheckAndRaw aigBs cAxb axb (cinAt j))))
            (hAnd (aig, cAxb.toBitVec, axb.toBitVec, (cinAt j).toBitVec, ()) m _ X
              ⟨aigBs, R1, hWf, hm1, fun rc h => ⟨rfl, h⟩⟩)
            fun ⟨rc4, ⟨⟩⟩ m4 ⟨hm4', hrc4⟩ => ?_
          rcases hm4' with rfl; t_wp_unfold
          rcases hrc4 with rfl | ⟨rfl, h4⟩
          · exact ⟨fun _ => hQ 0#64 (Or.inl rfl), fun h => absurd rfl h⟩
          · refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
            refine stepCall (fun (rc, ()) m5 =>
              m = m5 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧ CheckOrRaw aigBs cout ab cAxb)))
              (hAnd (aig, cout.toBitVec ^^^ 1, ab.toBitVec ^^^ 1,
                cAxb.toBitVec ^^^ 1, ()) m _ X ⟨aigBs, R1, hWf, hm1, fun rc h => ⟨rfl, h⟩⟩)
              fun ⟨rc5, ⟨⟩⟩ m5 ⟨hm5', hrc5⟩ => ?_
            rcases hm5' with rfl; t_wp_unfold
            rcases hrc5 with rfl | ⟨rfl, h5⟩
            · exact ⟨fun _ => hQ 0#64 (Or.inl rfl), fun h => absurd rfl h⟩
            · refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
              rw [bv64_ofNat_add_lit j 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
              have hInv' : invProp (j + 1) := by
                intro k hk; by_cases hkj : k < j
                · exact hInv k hkj
                · have hkeq : k = j := by omega
                  subst hkeq; exact ⟨h1, h2, h3, h4, h5⟩
              refine ⟨fun hmore => hL (w - (j + 1)) _ _ (by have := of_decide_eq_true hmore; omega)
                  ⟨j + 1, of_decide_eq_true hmore, rfl, rfl, rfl, by simp [cinAt, base], hInv'⟩,
                fun hdone => ?_⟩
              have hjeq : j + 1 = w := by have := of_decide_eq_false hdone; omega
              exact hB (cout.toBitVec, ()) _ ⟨rfl, by rw [← hjeq]; simp [cinAt, cout, base],
                hjeq ▸ hInv'⟩

@[expose] def waCheckEqSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (aig, aPtr, bPtr, outPtr, aux, wv, ()) m Q _ =>
    ∃ (aigBs witBs : List UInt8) (wit : BitVec 64)
      (aOff bOff outOff auxOff w : Nat) (R1 R2 : Mem 64 → Prop),
      AigGatesWf aigBs ∧
      witBs.length ≤ 2 ^ 64 ∧
      w < 2 ^ 32 ∧
      aOff + 4 * w ≤ witBs.length ∧
      bOff + 4 * w ≤ witBs.length ∧
      outOff + 4 ≤ witBs.length ∧
      auxOff + 16 * w ≤ witBs.length ∧
      aPtr = wit + BitVec.ofNat 64 aOff ∧
      bPtr = wit + BitVec.ofNat 64 bOff ∧
      outPtr = wit + BitVec.ofNat 64 outOff ∧
      aux = wit + BitVec.ofNat 64 auxOff ∧
      wv = BitVec.ofNat 64 w ∧
      (Eq (aigBs.At aig) ⋆ R1) m ∧
      (Eq (witBs.At wit) ⋆ R2) m ∧
      (∀ rc : BitVec 64,
        (rc = 0#64 ∨ (rc = 1#64 ∧
          let accAt (k : Nat) := if k = 0 then 1 else rdU32At witBs (auxOff + 16 * (k - 1) + 12)
          (∀ j < w,
            let base := auxOff + 16 * j
            CheckXorRaw aigBs (rdU32At witBs (base + 8))
              (rdU32At witBs (aOff + 4 * j)) (rdU32At witBs (bOff + 4 * j))
              (rdU32At witBs base) (rdU32At witBs (base + 4)) ∧
            CheckAndRaw aigBs (accAt (j + 1)) (accAt j) (rdU32At witBs (base + 8) ^^^ 1)) ∧
          rdU32At witBs outOff = accAt w)) →
        Q (rc, ()) m)

theorem waCheckEq_wp (Γ : Env)
    (hAnd : ∀ xs m Q X, waCheckAndSpec xs m Q X →
      Γ "wa_check_and" [i64, i32, i32, i32] [i64] xs m Q X)
    (hXor : ∀ xs m Q X, waCheckXorSpec xs m Q X →
      Γ "wa_check_xor" [i64, i32, i32, i32, i32, i32] [i64] xs m Q X) :
    ∀ xs m Q X, waCheckEqSpec xs m Q X → Func.wp Γ waCheckEqBody xs m Q X := by
  rintro ⟨aig, aPtr, bPtr, outPtr, aux, wv, ⟨⟩⟩ m Q X
    ⟨aigBs, witBs, wit, aOff, bOff, outOff, auxOff, w, R1, R2,
      hWf, hwLen, hwLt, haF, hbF, hoF, haxF, haP, hbP, hoP, haxP, hwEq, hm1, hm2, hQ⟩
  subst haP hbP hoP haxP hwEq
  dsimp only [Func.wp, waCheckEqBody]; t_wp_unfold
  refine ⟨_, loadVal_u32_At (off := outOff) hoF hwLen hm2, ?_⟩
  let outL := rdU32At witBs outOff
  let accAt (k : Nat) := if k = 0 then 1 else rdU32At witBs (auxOff + 16 * (k - 1) + 12)
  by_cases hw0 : w = 0
  · subst hw0
    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    split
    · rename_i h1
      exact hQ 1#64 (Or.inr ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero j),
        (bv32_eq_iff outL 1).mp h1⟩)
    · exact hQ 0#64 (Or.inl rfl)
  · have hwNe : BitVec.ofNat 64 w ≠ 0#64 := fun h =>
      hw0 ((bv64_ofNat_eq_lit_iff (by omega) (by decide)).mp h)
    refine ⟨fun h => absurd h hwNe, fun _ => ?_⟩
    let invProp (j : Nat) : Prop :=
      ∀ k < j,
        let base := auxOff + 16 * k
        CheckXorRaw aigBs (rdU32At witBs (base + 8))
          (rdU32At witBs (aOff + 4 * k)) (rdU32At witBs (bOff + 4 * k))
          (rdU32At witBs base) (rdU32At witBs (base + 4)) ∧
        CheckAndRaw aigBs (accAt (k + 1)) (accAt k) (rdU32At witBs (base + 8) ^^^ 1)
    refine wp_loop_break_group
      (fun (fa, ()) mEnd => m = mEnd ∧ fa = (accAt w).toBitVec ∧ invProp w)
      (fun rem (jv, accv, ()) mL =>
        ∃ j : Nat, j < w ∧ rem = w - j ∧ jv = BitVec.ofNat 64 j ∧ m = mL ∧
        accv = (accAt j).toBitVec ∧ invProp j)
      (fun _ (fa, ()) mEnd ⟨hmEnd, hfa, hAll⟩ => by
        rcases hmEnd with rfl; subst hfa; dsimp only [Blocks.get_here]; t_wp_unfold
        split
        · rename_i heq
          exact hQ 1#64 (Or.inr ⟨rfl, hAll, (bv32_eq_iff outL (accAt w)).mp heq⟩)
        · exact hQ 0#64 (Or.inl rfl))
      ?_
      (fun _ L _ hL => by
        t_wp_unfold
        exact hL w (0, 1#32, ()) m ⟨0, by omega, by omega, rfl, rfl, by simp [accAt],
          fun k hk => absurd hk (Nat.not_lt_zero k)⟩)
    rintro B L rem ⟨jv, accv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, rfl, hInv⟩
    dsimp only [Blocks.get_here]; t_wp_unfold
    rw [show (BitVec.ofNat 64 j <<< 2) = BitVec.ofNat 64 (4 * j) by
          simpa [Nat.mul_comm] using bv64_shl_nat (n := j) (s := 2) (by omega),
        bv64_add_ofNat wit (by omega : aOff + 4 * j < 2 ^ 64)]
    refine ⟨_, loadVal_u32_At (off := aOff + 4 * j) (by omega) hwLen hm2, ?_⟩
    rw [bv64_add_ofNat wit (by omega : bOff + 4 * j < 2 ^ 64)]
    refine ⟨_, loadVal_u32_At (off := bOff + 4 * j) (by omega) hwLen hm2, ?_⟩
    rw [show (BitVec.ofNat 64 j <<< 4) = BitVec.ofNat 64 (16 * j) by
          simpa [Nat.mul_comm] using bv64_shl_nat (n := j) (s := 4) (by omega),
        bv64_add_ofNat wit (by omega : auxOff + 16 * j < 2 ^ 64)]
    let base := auxOff + 16 * j
    refine ⟨_, loadVal_u32_At (off := base) (by omega) hwLen hm2, ?_⟩
    rw [bv64_add_lit wit base 4 (by omega)]
    refine ⟨_, loadVal_u32_At (off := base + 4) (by omega) hwLen hm2, ?_⟩
    rw [bv64_add_lit wit base 8 (by omega)]
    refine ⟨_, loadVal_u32_At (off := base + 8) (by omega) hwLen hm2, ?_⟩
    rw [bv64_add_lit wit base 12 (by omega)]
    refine ⟨_, loadVal_u32_At (off := base + 12) (by omega) hwLen hm2, ?_⟩
    let w1 := rdU32At witBs base; let w2 := rdU32At witBs (base + 4)
    let xj := rdU32At witBs (base + 8); let acc1 := rdU32At witBs (base + 12)
    refine stepCall (fun (rc, ()) m1 =>
      m = m1 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧
        CheckXorRaw aigBs xj (rdU32At witBs (aOff + 4 * j))
          (rdU32At witBs (bOff + 4 * j)) w1 w2)))
      (hXor (aig, xj.toBitVec, (rdU32At witBs (aOff + 4 * j)).toBitVec,
        (rdU32At witBs (bOff + 4 * j)).toBitVec, w1.toBitVec, w2.toBitVec, ()) m _ X
        ⟨aigBs, R1, hWf, hm1, fun rc h => ⟨rfl, h⟩⟩)
      fun ⟨rc1, ⟨⟩⟩ m1 ⟨hm1', hrc1⟩ => ?_
    rcases hm1' with rfl; t_wp_unfold
    rcases hrc1 with rfl | ⟨rfl, h1⟩
    · exact ⟨fun _ => hQ 0#64 (Or.inl rfl), fun h => absurd rfl h⟩
    · refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      refine stepCall (fun (rc, ()) m2 =>
        m = m2 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧
          CheckAndRaw aigBs acc1 (accAt j) (xj ^^^ 1))))
        (hAnd (aig, acc1.toBitVec, (accAt j).toBitVec, xj.toBitVec ^^^ 1, ()) m _ X
          ⟨aigBs, R1, hWf, hm1, fun rc h => ⟨rfl, h⟩⟩)
        fun ⟨rc2, ⟨⟩⟩ m2 ⟨hm2', hrc2⟩ => ?_
      rcases hm2' with rfl; t_wp_unfold
      rcases hrc2 with rfl | ⟨rfl, h2⟩
      · exact ⟨fun _ => hQ 0#64 (Or.inl rfl), fun h => absurd rfl h⟩
      · refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        rw [bv64_ofNat_add_lit j 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
        have hAcc1Eq : acc1 = accAt (j + 1) := by simp [accAt, acc1, base]
        have hInv' : invProp (j + 1) := by
          intro k hk; by_cases hkj : k < j
          · exact hInv k hkj
          · have hkeq : k = j := by omega
            subst hkeq; exact ⟨h1, hAcc1Eq ▸ h2⟩
        refine ⟨fun hmore => hL (w - (j + 1)) _ _ (by have := of_decide_eq_true hmore; omega)
            ⟨j + 1, of_decide_eq_true hmore, rfl, rfl, rfl, by simp [accAt, base], hInv'⟩,
          fun hdone => ?_⟩
        have hjeq : j + 1 = w := by have := of_decide_eq_false hdone; omega
        exact hB (acc1.toBitVec, ()) _ ⟨rfl, by rw [← hjeq]; simp [accAt, acc1, base],
          hjeq ▸ hInv'⟩

@[expose] def waCheckShiftSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (aig, aPtr, sPtr, outPtr, aux, packed, ()) m Q _ =>
    ∃ (aigBs witBs : List UInt8) (wit : BitVec 64)
      (aOff sOff outOff auxOff w nw kind : Nat) (R1 R2 : Mem 64 → Prop),
      AigGatesWf aigBs ∧
      witBs.length ≤ 2 ^ 64 ∧
      w < 2 ^ 24 ∧ nw < 2 ^ 24 ∧ kind < 3 ∧
      aOff + 4 * w ≤ witBs.length ∧
      sOff + 4 * nw ≤ witBs.length ∧
      outOff + 4 * w ≤ witBs.length ∧
      auxOff + 12 * w * nw ≤ witBs.length ∧
      aPtr = wit + BitVec.ofNat 64 aOff ∧
      sPtr = wit + BitVec.ofNat 64 sOff ∧
      outPtr = wit + BitVec.ofNat 64 outOff ∧
      aux = wit + BitVec.ofNat 64 auxOff ∧
      packed = BitVec.ofNat 64 (w + nw * 2 ^ 24 + kind * 2 ^ 48) ∧
      (Eq (aigBs.At aig) ⋆ R1) m ∧
      (Eq (witBs.At wit) ⋆ R2) m ∧
      (∀ rc : BitVec 64,
        (rc = 0#64 ∨ (rc = 1#64 ∧
          let stageAt (p j : Nat) :=
            if p = 0 then rdU32At witBs (aOff + 4 * j)
            else rdU32At witBs (auxOff + 12 * w * (p - 1) + 4 * j)
          (∀ p < nw, ∀ j < w,
            let step := if p < 24 then 2 ^ p else w
            let base := auxOff + 12 * w * p
            CheckIteRaw aigBs (stageAt (p + 1) j) (rdU32At witBs (sOff + 4 * p))
              (shiftBitLit kind w step (stageAt p) j) (stageAt p j)
              (rdU32At witBs (base + 4 * w + 8 * j))
              (rdU32At witBs (base + 4 * w + 8 * j + 4))) ∧
          (∀ j < w, rdU32At witBs (outOff + 4 * j) = stageAt nw j))) →
        Q (rc, ()) m)

private theorem bv64_unpack_shift {w nw kind : Nat}
    (hw : w < 2 ^ 24) (hnw : nw < 2 ^ 24) (hk : kind < 3) :
    let pk := BitVec.ofNat 64 (w + nw * 2 ^ 24 + kind * 2 ^ 48)
    (pk &&& 0xFFFFFF) = BitVec.ofNat 64 w ∧
    ((pk >>> 24) &&& 0xFFFFFF) = BitVec.ofNat 64 nw ∧
    (pk >>> 48) = BitVec.ofNat 64 kind := by
  have hpk : w + nw * 2 ^ 24 + kind * 2 ^ 48 < 2 ^ 64 := by omega
  have hmask (n : Nat) (hn : n < 2 ^ 64) :
      (BitVec.ofNat 64 n &&& (0xFFFFFF : BitVec 64)) = BitVec.ofNat 64 (n % 2 ^ 24) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
      show (0xFFFFFF : BitVec 64).toNat = 2 ^ 24 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : n % 2 ^ 24 < 2 ^ 64)]
  refine ⟨?_, ?_, ?_⟩
  · rw [hmask _ hpk]; congr 1; omega
  · rw [bv64_shr_nat hpk, hmask _ (by omega)]; congr 1; omega
  · rw [bv64_shr_nat hpk]; congr 1; omega

theorem waCheckShift_wp (Γ : Env)
    (hIte : ∀ xs m Q X, waCheckIteSpec xs m Q X →
      Γ "wa_check_ite" [i64, i32, i32, i32, i32, i64] [i64] xs m Q X) :
    ∀ xs m Q X, waCheckShiftSpec xs m Q X → Func.wp Γ waCheckShiftBody xs m Q X := by
  rintro ⟨aig, aPtr, sPtr, outPtr, aux, packed, ⟨⟩⟩ m Q X
    ⟨aigBs, witBs, wit, aOff, sOff, outOff, auxOff, w, nw, kind, R1, R2,
      hWf, hwLen, hwLt, hnwLt, hkLt, haF, hsF, hoF, haxF,
      haP, hsP, hoP, haxP, hpkEq, hm1, hm2, hQ⟩
  subst haP hsP hoP haxP hpkEq
  obtain ⟨hUnW, hUnNw, hUnK⟩ := bv64_unpack_shift hwLt hnwLt hkLt
  let stageAt (p j : Nat) :=
    if p = 0 then rdU32At witBs (aOff + 4 * j)
    else rdU32At witBs (auxOff + 12 * w * (p - 1) + 4 * j)
  dsimp only [Func.wp, waCheckShiftBody]; t_wp_unfold
  rw [hUnW]
  by_cases hw0 : w = 0
  · subst hw0
    exact ⟨fun _ => hQ 1#64 (Or.inr ⟨rfl, fun _ _ j hj => absurd hj (Nat.not_lt_zero j),
        fun j hj => absurd hj (Nat.not_lt_zero j)⟩),
      fun h => absurd rfl h⟩
  · have hwNe : BitVec.ofNat 64 w ≠ 0#64 := fun h =>
      hw0 ((bv64_ofNat_eq_lit_iff (by omega) (by decide)).mp h)
    refine ⟨fun h => absurd h hwNe, fun _ => ?_⟩
    rw [hUnNw, hUnK]
    by_cases hnw0 : nw = 0
    · subst hnw0
      refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
      refine wp_loop_break_group
        (fun () mEnd => m = mEnd ∧
          ∀ k < w, rdU32At witBs (outOff + 4 * k) = rdU32At witBs (aOff + 4 * k))
        (fun rem (jv, ()) mL =>
          ∃ j : Nat, j < w ∧ rem = w - j ∧ jv = BitVec.ofNat 64 j ∧ m = mL ∧
          ∀ k < j, rdU32At witBs (outOff + 4 * k) = rdU32At witBs (aOff + 4 * k))
        (fun _ () mEnd ⟨hmEnd, hAll⟩ => by
          rcases hmEnd with rfl; dsimp only [Blocks.get_here]; t_wp_unfold
          exact hQ 1#64 (Or.inr ⟨rfl, fun p hp => absurd hp (Nat.not_lt_zero p),
            fun j hj => by simpa [stageAt] using hAll j hj⟩))
        ?_
        (fun _ L _ hL => by
          t_wp_unfold
          exact hL w (0, ()) m ⟨0, by omega, by omega, rfl, rfl,
            fun k hk => absurd hk (Nat.not_lt_zero k)⟩)
      rintro B L rem ⟨jv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, hInv⟩
      dsimp only [Blocks.get_here]; t_wp_unfold
      rw [show (BitVec.ofNat 64 j <<< 2) = BitVec.ofNat 64 (4 * j) by
            simpa [Nat.mul_comm] using bv64_shl_nat (n := j) (s := 2) (by omega),
          bv64_add_ofNat wit (by omega : aOff + 4 * j < 2 ^ 64)]
      refine ⟨_, loadVal_u32_At (off := aOff + 4 * j) (by omega) hwLen hm2, ?_⟩
      rw [bv64_add_ofNat wit (by omega : outOff + 4 * j < 2 ^ 64)]
      refine ⟨_, loadVal_u32_At (off := outOff + 4 * j) (by omega) hwLen hm2, ?_⟩
      refine ⟨fun heq => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
      have hEqU := (bv32_eq_iff _ _).mp heq
      rw [bv64_ofNat_add_lit j 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
      have hInv' : ∀ k < j + 1, rdU32At witBs (outOff + 4 * k) = rdU32At witBs (aOff + 4 * k) := by
        intro k hk; by_cases hkj : k < j
        · exact hInv k hkj
        · have hkeq : k = j := by omega
          subst hkeq; exact hEqU
      refine ⟨fun hmore => hL (w - (j + 1)) _ _ (by have := of_decide_eq_true hmore; omega)
          ⟨j + 1, of_decide_eq_true hmore, rfl, rfl, rfl, hInv'⟩,
        fun hdone => ?_⟩
      have hjeq : j + 1 = w := by have := of_decide_eq_false hdone; omega
      exact hB () _ ⟨rfl, hjeq ▸ hInv'⟩
    · have hnwNe : BitVec.ofNat 64 nw ≠ 0#64 := fun h =>
        hnw0 ((bv64_ofNat_eq_lit_iff (by omega) (by decide)).mp h)
      refine ⟨fun h => absurd h hnwNe, fun _ => ?_⟩
      rw [show (BitVec.ofNat 64 w <<< 2) = BitVec.ofNat 64 (4 * w) by
            simpa [Nat.mul_comm] using bv64_shl_nat (n := w) (s := 2) (by omega),
          bv64_mul_lit w 12 (by omega) (by omega) (by decide), show w * 12 = 12 * w by omega,
          bv64_sub_lit w 1 (by omega) (by omega),
          show (BitVec.ofNat 64 (w - 1) <<< 2) = BitVec.ofNat 64 (4 * (w - 1)) by
            simpa [Nat.mul_comm] using bv64_shl_nat (n := w - 1) (s := 2) (by omega)]
      let stgOff (p : Nat) : Nat := if p = 0 then aOff else auxOff + 12 * w * (p - 1)
      have hStageAtEq (p j : Nat) : stageAt p j = rdU32At witBs (stgOff p + 4 * j) := by
        dsimp [stageAt, stgOff]; cases p <;> rfl
      let stgProp (pLim : Nat) : Prop :=
        ∀ p < pLim, ∀ j < w,
          let step := if p < 24 then 2 ^ p else w
          let base := auxOff + 12 * w * p
          CheckIteRaw aigBs (stageAt (p + 1) j) (rdU32At witBs (sOff + 4 * p))
            (shiftBitLit kind w step (stageAt p) j) (stageAt p j)
            (rdU32At witBs (base + 4 * w + 8 * j))
            (rdU32At witBs (base + 4 * w + 8 * j + 4))
      refine wp_loop_break_group
        (fun (lastP, ()) mEnd =>
          m = mEnd ∧ lastP = wit + BitVec.ofNat 64 (stgOff nw) ∧ stgProp nw)
        (fun rem (pv, curP, ()) mL =>
          ∃ p : Nat, p < nw ∧ rem = nw - p ∧ pv = BitVec.ofNat 64 p ∧ m = mL ∧
          curP = wit + BitVec.ofNat 64 (stgOff p) ∧ stgProp p)
        (fun _ (lastP, ()) mEnd ⟨hmEnd, hLastP, hAllStg⟩ => by
          rcases hmEnd with rfl; subst hLastP; dsimp only [Blocks.get_here]
          have hLastFit : stgOff nw + 4 * w ≤ witBs.length := by
            dsimp [stgOff]; simp only [hnw0, ↓reduceIte]
            have hmul : 12 * w * nw = 12 * w * (nw - 1) + 12 * w := by
              conv => lhs; rw [show nw = (nw - 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
            omega
          refine wp_loop_break_group
            (fun () mEnd => m = mEnd ∧ ∀ k < w, rdU32At witBs (outOff + 4 * k) = stageAt nw k)
            (fun rem (jv, ()) mL =>
              ∃ j : Nat, j < w ∧ rem = w - j ∧ jv = BitVec.ofNat 64 j ∧ m = mL ∧
              ∀ k < j, rdU32At witBs (outOff + 4 * k) = stageAt nw k)
            (fun _ () mEnd ⟨hmEnd, hCp⟩ => by
              rcases hmEnd with rfl; dsimp only [Blocks.get_here]; t_wp_unfold
              exact hQ 1#64 (Or.inr ⟨rfl, hAllStg, hCp⟩))
            ?_
            (fun _ L _ hL => by
              t_wp_unfold
              exact hL w (0, ()) m ⟨0, by omega, by omega, rfl, rfl,
                fun k hk => absurd hk (Nat.not_lt_zero k)⟩)
          rintro Bc Lc remc ⟨jv, ⟨⟩⟩ mL hBc hLc ⟨j, hjLt, hremc, rfl, rfl, hInv⟩
          dsimp only [Blocks.get_here]; t_wp_unfold
          rw [show (BitVec.ofNat 64 j <<< 2) = BitVec.ofNat 64 (4 * j) by
                simpa [Nat.mul_comm] using bv64_shl_nat (n := j) (s := 2) (by omega),
              bv64_add_ofNat wit (by omega : stgOff nw + 4 * j < 2 ^ 64)]
          refine ⟨_, loadVal_u32_At (off := stgOff nw + 4 * j) (by omega) hwLen hm2, ?_⟩
          rw [bv64_add_ofNat wit (by omega : outOff + 4 * j < 2 ^ 64)]
          refine ⟨_, loadVal_u32_At (off := outOff + 4 * j) (by omega) hwLen hm2, ?_⟩
          refine ⟨fun heq => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
          have hEqU := (bv32_eq_iff _ _).mp heq
          rw [bv64_ofNat_add_lit j 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
          have hInv' : ∀ k < j + 1, rdU32At witBs (outOff + 4 * k) = stageAt nw k := by
            intro k hk; by_cases hkj : k < j
            · exact hInv k hkj
            · have hkeq : k = j := by omega
              subst hkeq; rw [hStageAtEq]; exact hEqU
          refine ⟨fun hmore => hLc (w - (j + 1)) _ _ (by have := of_decide_eq_true hmore; omega)
              ⟨j + 1, of_decide_eq_true hmore, rfl, rfl, rfl, hInv'⟩,
            fun hdone => ?_⟩
          have hjeq : j + 1 = w := by have := of_decide_eq_false hdone; omega
          exact hBc () _ ⟨rfl, hjeq ▸ hInv'⟩)
        ?_
        (fun _ L _ hL => by
          t_wp_unfold
          exact hL nw (0, wit + BitVec.ofNat 64 aOff, ()) m ⟨0, by omega, by omega, rfl, rfl,
            by simp [stgOff], fun p hp => absurd hp (Nat.not_lt_zero p)⟩)
      rintro Bs Ls rems ⟨pv, curP, ⟨⟩⟩ mL hBs hLs ⟨p, hpLt, hrems, rfl, rfl, rfl, hStgInv⟩
      dsimp only [Blocks.get_here]; t_wp_unfold
      have hCurFit : stgOff p + 4 * w ≤ witBs.length := by
        dsimp [stgOff]; by_cases hp0 : p = 0
        · simp [hp0]; omega
        · simp only [hp0, ↓reduceIte]
          have h1 : 12 * w * (p - 1) + 12 * w = 12 * w * p := by
            conv => rhs; rw [show p = (p - 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
          have h2 : 12 * w * p ≤ 12 * w * nw := Nat.mul_le_mul_left _ (by omega)
          omega
      have hNxtFit : auxOff + 12 * w * p + 12 * w ≤ witBs.length := by
        have h1 : 12 * w * p + 12 * w = 12 * w * (p + 1) := by
          rw [Nat.mul_add, Nat.mul_one]
        have h2 : 12 * w * (p + 1) ≤ 12 * w * nw := Nat.mul_le_mul_left _ (by omega)
        omega
      have hpOffLt : p * (12 * w) < 2 ^ 64 := by
        have : 12 * w * p < 2 ^ 64 := by omega
        rw [Nat.mul_comm]; exact this
      rw [show (BitVec.ofNat 64 p <<< 2) = BitVec.ofNat 64 (4 * p) by
            simpa [Nat.mul_comm] using bv64_shl_nat (n := p) (s := 2) (by omega),
          bv64_add_ofNat wit (by omega : sOff + 4 * p < 2 ^ 64)]
      refine ⟨_, loadVal_u32_At (off := sOff + 4 * p) (by omega) hwLen hm2, ?_⟩
      rw [bv64_ult_lit (by omega : p < 2 ^ 64) (by decide)]
      let step : Nat := if p < 24 then 2 ^ p else w
      have hStepEq : (if p < 24
          then (1 : BitVec 64) <<< ((BitVec.ofNat 64 p).toNat % 64)
          else BitVec.ofNat 64 w) = BitVec.ofNat 64 step := by
        by_cases hp24 : p < 24
        · simp only [step, hp24, ↓reduceIte, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : p < 2 ^ 64), Nat.mod_eq_of_lt (by omega : p < 64)]
          have hpow : 1 * 2 ^ p < 2 ^ 64 := by
            have : 2 ^ p < 2 ^ 24 := Nat.pow_lt_pow_right (by decide) hp24; omega
          simpa [Nat.one_mul] using bv64_shl_nat (n := 1) (s := p) hpow
        · simp only [step, hp24, ↓reduceIte]
      have hStepLt24 : step < 2 ^ 24 := by
        dsimp [step]; by_cases hp24 : p < 24
        · simp only [hp24, ↓reduceIte]
          exact Nat.pow_lt_pow_right (by decide) hp24
        · simp only [hp24, ↓reduceIte]; omega
      rw [bv64_mul_ofNat hpOffLt (by omega) (by omega),
          Nat.mul_comm p (12 * w),
          bv64_add_ofNat wit (by omega : auxOff + 12 * w * p < 2 ^ 64)]
      let base := auxOff + 12 * w * p
      rw [bv64_add_ofNat wit (by omega : base + 4 * w < 2 ^ 64),
          bv64_add_ofNat wit (by omega : stgOff p + 4 * (w - 1) < 2 ^ 64)]
      refine ⟨_, loadVal_u32_At (off := stgOff p + 4 * (w - 1)) (by omega) hwLen hm2, ?_⟩
      let signL := rdU32At witBs (stgOff p + 4 * (w - 1))
      let sp := rdU32At witBs (sOff + 4 * p)
      let bitProp (jLim : Nat) : Prop :=
        ∀ j < jLim,
          CheckIteRaw aigBs (stageAt (p + 1) j) sp
            (shiftBitLit kind w step (stageAt p) j) (stageAt p j)
            (rdU32At witBs (base + 4 * w + 8 * j))
            (rdU32At witBs (base + 4 * w + 8 * j + 4))
      refine wp_loop_break_group
        (fun () mEnd => m = mEnd ∧ bitProp w)
        (fun rem (jv, ()) mL =>
          ∃ j : Nat, j < w ∧ rem = w - j ∧ jv = BitVec.ofNat 64 j ∧ m = mL ∧ bitProp j)
        (fun _ () mEnd ⟨hmEnd, hBitAll⟩ => by
          rcases hmEnd with rfl; dsimp only [Blocks.get_here]; t_wp_unfold
          rw [bv64_ofNat_add_lit p 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
          have hStgInv' : stgProp (p + 1) := by
            intro q hq; by_cases hqp : q < p
            · exact hStgInv q hqp
            · have hqeq : q = p := by omega
              subst hqeq; exact hBitAll
          have hNxtEq : wit + BitVec.ofNat 64 base = wit + BitVec.ofNat 64 (stgOff (p + 1)) := by
            simp [stgOff, base]
          refine ⟨fun hmoreP => hLs (nw - (p + 1)) _ _ (by have := of_decide_eq_true hmoreP; omega)
              ⟨p + 1, of_decide_eq_true hmoreP, rfl, rfl, rfl, hNxtEq, hStgInv'⟩,
            fun hdoneP => ?_⟩
          have hpeq : p + 1 = nw := by have := of_decide_eq_false hdoneP; omega
          exact hBs (wit + BitVec.ofNat 64 base, ()) _
            ⟨rfl, by rw [← hpeq, hNxtEq], hpeq ▸ hStgInv'⟩)
        ?_
        (fun _ L _ hL => by
          t_wp_unfold
          exact hL w (0, ()) m ⟨0, by omega, by omega, rfl, rfl,
            fun j hj => absurd hj (Nat.not_lt_zero j)⟩)
      rintro Bb Lb remb ⟨jv, ⟨⟩⟩ mL hBb hLb ⟨j, hjLt, hremb, rfl, rfl, hBitInv⟩
      dsimp only [Blocks.get_here]; t_wp_unfold
      rw [show (BitVec.ofNat 64 j <<< 2) = BitVec.ofNat 64 (4 * j) by
            simpa [Nat.mul_comm] using bv64_shl_nat (n := j) (s := 2) (by omega),
          bv64_add_ofNat wit (by omega : stgOff p + 4 * j < 2 ^ 64)]
      refine ⟨_, loadVal_u32_At (off := stgOff p + 4 * j) (by omega) hwLen hm2, ?_⟩
      rw [bv64_add_ofNat wit (by omega : base + 4 * j < 2 ^ 64)]
      refine ⟨_, loadVal_u32_At (off := base + 4 * j) (by omega) hwLen hm2, ?_⟩
      rw [bv64_8mul_toNat (by omega : j < 2 ^ 64),
          bv64_add_ofNat wit (by omega : base + 4 * w + 8 * j < 2 ^ 64)]
      have hCurJ : rdU32At witBs (stgOff p + 4 * j) = stageAt p j := (hStageAtEq p j).symm
      have hNxtJ : rdU32At witBs (base + 4 * j) = stageAt (p + 1) j := by
        simp [stageAt, base]
      have hFinishBit :
          CheckIteRaw aigBs (stageAt (p + 1) j) sp
            (shiftBitLit kind w step (stageAt p) j) (stageAt p j)
            (rdU32At witBs (base + 4 * w + 8 * j))
            (rdU32At witBs (base + 4 * w + 8 * j + 4)) →
          bitProp (j + 1) := by
        intro hIteJ k hk; by_cases hkj : k < j
        · exact hBitInv k hkj
        · have hkeq : k = j := by omega
          subst hkeq; exact hIteJ
      have hRunIte : ∀ (shL : UInt32), shL = shiftBitLit kind w step (stageAt p) j →
          ∀ {rc : BitVec 64},
            (rc = 0#64 ∨ (rc = 1#64 ∧
              CheckIteRaw aigBs (stageAt (p + 1) j) sp shL (stageAt p j)
                (rdU32At witBs (base + 4 * w + 8 * j))
                (rdU32At witBs (base + 4 * w + 8 * j + 4)))) →
            (rc = 0#64 → Q (0#64, ()) m) ∧
            (rc ≠ 0#64 →
              ((BitVec.ofNat 64 j + 1).ult (BitVec.ofNat 64 w) = true →
                Lb (BitVec.ofNat 64 j + 1, ()) m) ∧
              ((BitVec.ofNat 64 j + 1).ult (BitVec.ofNat 64 w) = false → Bb () m)) := by
        intro shL hShEq rc hrc
        rcases hrc with rfl | ⟨rfl, hIteJ⟩
        · exact ⟨fun _ => hQ 0#64 (Or.inl rfl), fun h => absurd rfl h⟩
        · refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          rw [bv64_ofNat_add_lit j 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
          have hBitInv' := hFinishBit (hShEq ▸ hIteJ)
          refine ⟨fun hmore => hLb (w - (j + 1)) _ _ (by have := of_decide_eq_true hmore; omega)
              ⟨j + 1, of_decide_eq_true hmore, rfl, rfl, rfl, hBitInv'⟩,
            fun hdone => ?_⟩
          have hjeq : j + 1 = w := by have := of_decide_eq_false hdone; omega
          exact hBb () _ ⟨rfl, hjeq ▸ hBitInv'⟩
      rw [hCurJ, hNxtJ, hStepEq]
      refine ⟨fun hk0 => ?_, fun hkNe0 => ?_⟩
      · have hkEq0 : kind = 0 :=
          (bv64_ofNat_eq_lit_iff (by omega) (by decide)).mp hk0
        rw [bv64_ule_ofNat (by omega : step < 2 ^ 64) (by omega)]
        refine ⟨fun hge => ?_, fun hlt => ?_⟩
        · have hgeN : step ≤ j := of_decide_eq_true hge
          rw [bv64_sub_ofNat hgeN (by omega),
            show (BitVec.ofNat 64 (j - step) <<< 2) = BitVec.ofNat 64 (4 * (j - step)) by
              simpa [Nat.mul_comm] using bv64_shl_nat (n := j - step) (s := 2) (by omega),
            bv64_add_ofNat wit (by omega : stgOff p + 4 * (j - step) < 2 ^ 64)]
          refine ⟨_, loadVal_u32_At (off := stgOff p + 4 * (j - step)) (by omega) hwLen hm2, ?_⟩
          let shL := rdU32At witBs (stgOff p + 4 * (j - step))
          refine stepCall (fun (rc, ()) m1 =>
            m = m1 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧
              CheckIteRaw aigBs (stageAt (p + 1) j) sp shL (stageAt p j)
                (rdU32At witBs (base + 4 * w + 8 * j))
                (rdU32At witBs (base + 4 * w + 8 * j + 4)))))
            (hIte (aig, sp.toBitVec, shL.toBitVec, (stageAt p j).toBitVec,
              (stageAt (p + 1) j).toBitVec,
              wit + BitVec.ofNat 64 (base + 4 * w + 8 * j), ()) m _ X
              ⟨aigBs, witBs, wit, base + 4 * w + 8 * j, R1, R2, hWf, hwLen, by omega,
                rfl, hm1, hm2, fun rc h => ⟨rfl, h⟩⟩)
            fun ⟨rc, ⟨⟩⟩ m1 ⟨hm1', hrc⟩ => ?_
          rcases hm1' with rfl; t_wp_unfold
          exact hRunIte shL (by simp [shL, shiftBitLit, hkEq0, hgeN, hStageAtEq]) hrc
        · have hltN : ¬ step ≤ j := of_decide_eq_false hlt
          refine stepCall (fun (rc, ()) m1 =>
            m = m1 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧
              CheckIteRaw aigBs (stageAt (p + 1) j) sp 0 (stageAt p j)
                (rdU32At witBs (base + 4 * w + 8 * j))
                (rdU32At witBs (base + 4 * w + 8 * j + 4)))))
            (hIte (aig, sp.toBitVec, 0, (stageAt p j).toBitVec,
              (stageAt (p + 1) j).toBitVec,
              wit + BitVec.ofNat 64 (base + 4 * w + 8 * j), ()) m _ X
              ⟨aigBs, witBs, wit, base + 4 * w + 8 * j, R1, R2, hWf, hwLen, by omega,
                rfl, hm1, hm2, fun rc h => ⟨rfl, h⟩⟩)
            fun ⟨rc, ⟨⟩⟩ m1 ⟨hm1', hrc⟩ => ?_
          rcases hm1' with rfl; t_wp_unfold
          exact hRunIte 0 (by simp [shiftBitLit, hkEq0, hltN]) hrc
      · have hkNe0N : kind ≠ 0 := fun h =>
          hkNe0 ((bv64_ofNat_eq_lit_iff (by omega) (by decide)).mpr h)
        rw [bv64_ofNat_add (by omega : j + step < 2 ^ 64),
          bv64_ult_ofNat (by omega) (by omega)]
        refine ⟨fun hinW => ?_, fun houtW => ?_⟩
        · have hinWN : j + step < w := of_decide_eq_true hinW
          rw [show (BitVec.ofNat 64 (j + step) <<< 2) = BitVec.ofNat 64 (4 * (j + step)) by
                simpa [Nat.mul_comm] using bv64_shl_nat (n := j + step) (s := 2) (by omega),
              bv64_add_ofNat wit (by omega : stgOff p + 4 * (j + step) < 2 ^ 64)]
          refine ⟨_, loadVal_u32_At (off := stgOff p + 4 * (j + step)) (by omega) hwLen hm2, ?_⟩
          let shL := rdU32At witBs (stgOff p + 4 * (j + step))
          refine stepCall (fun (rc, ()) m1 =>
            m = m1 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧
              CheckIteRaw aigBs (stageAt (p + 1) j) sp shL (stageAt p j)
                (rdU32At witBs (base + 4 * w + 8 * j))
                (rdU32At witBs (base + 4 * w + 8 * j + 4)))))
            (hIte (aig, sp.toBitVec, shL.toBitVec, (stageAt p j).toBitVec,
              (stageAt (p + 1) j).toBitVec,
              wit + BitVec.ofNat 64 (base + 4 * w + 8 * j), ()) m _ X
              ⟨aigBs, witBs, wit, base + 4 * w + 8 * j, R1, R2, hWf, hwLen, by omega,
                rfl, hm1, hm2, fun rc h => ⟨rfl, h⟩⟩)
            fun ⟨rc, ⟨⟩⟩ m1 ⟨hm1', hrc⟩ => ?_
          rcases hm1' with rfl; t_wp_unfold
          exact hRunIte shL (by
            unfold shiftBitLit; have hk12 : kind = 1 ∨ kind = 2 := by omega
            rcases hk12 with rfl | rfl <;> simp [shL, hinWN, hStageAtEq]) hrc
        · have houtWN : ¬ j + step < w := of_decide_eq_false houtW
          have hFill : (if BitVec.ofNat 64 kind = 1 then (0 : BitVec 32)
              else signL.toBitVec) =
              (shiftBitLit kind w step (stageAt p) j).toBitVec := by
            have hk12 : kind = 1 ∨ kind = 2 := by omega
            rcases hk12 with rfl | rfl
            · simp [shiftBitLit, houtWN]
            · simp [shiftBitLit, houtWN, signL, hStageAtEq]
          rw [hFill]
          let shL := shiftBitLit kind w step (stageAt p) j
          refine stepCall (fun (rc, ()) m1 =>
            m = m1 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧
              CheckIteRaw aigBs (stageAt (p + 1) j) sp shL (stageAt p j)
                (rdU32At witBs (base + 4 * w + 8 * j))
                (rdU32At witBs (base + 4 * w + 8 * j + 4)))))
            (hIte (aig, sp.toBitVec, shL.toBitVec, (stageAt p j).toBitVec,
              (stageAt (p + 1) j).toBitVec,
              wit + BitVec.ofNat 64 (base + 4 * w + 8 * j), ()) m _ X
              ⟨aigBs, witBs, wit, base + 4 * w + 8 * j, R1, R2, hWf, hwLen, by omega,
                rfl, hm1, hm2, fun rc h => ⟨rfl, h⟩⟩)
            fun ⟨rc, ⟨⟩⟩ m1 ⟨hm1', hrc⟩ => ?_
          rcases hm1' with rfl; t_wp_unfold
          exact hRunIte shL rfl hrc

@[expose] def waCheckMulSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (aig, aPtr, bPtr, outPtr, aux, wv, ()) m Q _ =>
    ∃ (aigBs witBs : List UInt8) (wit : BitVec 64)
      (aOff bOff outOff auxOff w : Nat) (R1 R2 : Mem 64 → Prop),
      AigGatesWf aigBs ∧
      witBs.length ≤ 2 ^ 64 ∧
      w ≤ 1048576 ∧
      aOff + 4 * w ≤ witBs.length ∧
      bOff + 4 * w ≤ witBs.length ∧
      outOff + 4 * w ≤ witBs.length ∧
      (0 < w → auxOff + 12 * w + 48 * w * (w - 1) ≤ witBs.length) ∧
      aPtr = wit + BitVec.ofNat 64 aOff ∧
      bPtr = wit + BitVec.ofNat 64 bOff ∧
      outPtr = wit + BitVec.ofNat 64 outOff ∧
      aux = wit + BitVec.ofNat 64 auxOff ∧
      wv = BitVec.ofNat 64 w ∧
      (Eq (aigBs.At aig) ⋆ R1) m ∧
      (Eq (witBs.At wit) ⋆ R2) m ∧
      (∀ rc : BitVec 64,
        (rc = 0#64 ∨ (rc = 1#64 ∧
          (0 < w →
            let accAt (k j : Nat) :=
              if k = 0 then rdU32At witBs (auxOff + 4 * j)
              else rdU32At witBs (auxOff + 12 * w + 48 * w * (k - 1) + 12 * w + 4 * j)
            let termAt (k j : Nat) :=
              rdU32At witBs (auxOff + 12 * w + 48 * w * (k - 1) + 4 * j)
            (∀ j < w, CheckIteRaw aigBs (accAt 0 j) (rdU32At witBs bOff)
              (rdU32At witBs (aOff + 4 * j)) 0
              (rdU32At witBs (auxOff + 4 * w + 8 * j))
              (rdU32At witBs (auxOff + 4 * w + 8 * j + 4))) ∧
            (∀ k, 1 ≤ k → k < w →
              let base := auxOff + 12 * w + 48 * w * (k - 1)
              (∀ j < w, CheckIteRaw aigBs (termAt k j) (rdU32At witBs (bOff + 4 * k))
                (if k ≤ j then rdU32At witBs (aOff + 4 * (j - k)) else 0) 0
                (rdU32At witBs (base + 4 * w + 8 * j))
                (rdU32At witBs (base + 4 * w + 8 * j + 4))) ∧
              (∀ j < w,
                let faOff := base + 16 * w + 32 * j
                let cin := if j = 0 then 0 else rdU32At witBs (base + 16 * w + 32 * (j - 1) + 28)
                CheckFaRaw aigBs (accAt k j) (rdU32At witBs (faOff + 28))
                  (accAt (k - 1) j) (termAt k j) cin
                  (rdU32At witBs faOff) (rdU32At witBs (faOff + 4))
                  (rdU32At witBs (faOff + 8)) (rdU32At witBs (faOff + 12))
                  (rdU32At witBs (faOff + 16)) (rdU32At witBs (faOff + 20))
                  (rdU32At witBs (faOff + 24)))) ∧
            (∀ j < w, rdU32At witBs (outOff + 4 * j) = accAt (w - 1) j)))) →
        Q (rc, ()) m)

theorem waCheckMul_wp (Γ : Env)
    (hIte : ∀ xs m Q X, waCheckIteSpec xs m Q X →
      Γ "wa_check_ite" [i64, i32, i32, i32, i32, i64] [i64] xs m Q X)
    (hAdd : ∀ xs m Q X, waCheckAddSubSpec xs m Q X →
      Γ "wa_check_addsub" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, waCheckMulSpec xs m Q X → Func.wp Γ waCheckMulBody xs m Q X := by
  rintro ⟨aig, aPtr, bPtr, outPtr, aux, wv, ⟨⟩⟩ m Q X
    ⟨aigBs, witBs, wit, aOff, bOff, outOff, auxOff, w, R1, R2,
      hWf, hwLen, hwBd, haF, hbF, hoF, haxF,
      haP, hbP, hoP, haxP, hwEq, hm1, hm2, hQ⟩
  subst haP hbP hoP haxP hwEq
  dsimp only [Func.wp, waCheckMulBody]; t_wp_unfold
  by_cases hw0 : w = 0
  · subst hw0
    exact ⟨fun _ => hQ 1#64 (Or.inr ⟨rfl, fun h => absurd h (Nat.lt_irrefl 0)⟩),
      fun h => absurd rfl h⟩
  · have hwPos : 0 < w := by omega
    have haxFit := haxF hwPos
    have hwNe0 : BitVec.ofNat 64 w ≠ 0#64 := fun h =>
      hw0 ((bv64_ofNat_eq_lit_iff (by omega) (by decide)).mp h)
    refine ⟨fun h => absurd h hwNe0, fun _ => ?_⟩
    rw [show (BitVec.ofNat 64 w <<< 2) = BitVec.ofNat 64 (4 * w) by
          simpa [Nat.mul_comm] using bv64_shl_nat (n := w) (s := 2) (by omega),
        bv64_mul_lit w 12 (by omega) (by omega) (by decide), show w * 12 = 12 * w by omega,
        bv64_mul_lit w 48 (by omega) (by omega) (by decide), show w * 48 = 48 * w by omega]
    refine ⟨_, loadVal_u32_At (off := bOff) (by omega) hwLen hm2, ?_⟩
    rw [bv64_add_ofNat wit (by omega : auxOff + 4 * w < 2 ^ 64)]
    let b0 := rdU32At witBs bOff
    let accOff (k : Nat) : Nat :=
      if k = 0 then auxOff else auxOff + 12 * w + 48 * w * (k - 1) + 12 * w
    let accAt (k j : Nat) := rdU32At witBs (accOff k + 4 * j)
    let termAt (k j : Nat) := rdU32At witBs (auxOff + 12 * w + 48 * w * (k - 1) + 4 * j)
    have hAccAtDef (k j : Nat) :
        accAt k j = (if k = 0 then rdU32At witBs (auxOff + 4 * j)
          else rdU32At witBs (auxOff + 12 * w + 48 * w * (k - 1) + 12 * w + 4 * j)) := by
      dsimp [accAt, accOff]; cases k <;> rfl
    let st0Prop (jLim : Nat) : Prop :=
      ∀ j < jLim, CheckIteRaw aigBs (accAt 0 j) b0 (rdU32At witBs (aOff + 4 * j)) 0
        (rdU32At witBs (auxOff + 4 * w + 8 * j))
        (rdU32At witBs (auxOff + 4 * w + 8 * j + 4))
    refine wp_loop_break_group
      (fun () mEnd => m = mEnd ∧ st0Prop w)
      (fun rem (jv, ()) mL =>
        ∃ j : Nat, j < w ∧ rem = w - j ∧ jv = BitVec.ofNat 64 j ∧ m = mL ∧ st0Prop j)
      (fun _ () mEnd ⟨hmEnd, hSt0⟩ => by
        rcases hmEnd with rfl; dsimp only [Blocks.get_here]; t_wp_unfold
        by_cases hw1 : w = 1
        · subst hw1
          refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
          refine wp_loop_break_group
            (fun () mEnd => m = mEnd ∧ ∀ k < 1, rdU32At witBs (outOff + 4 * k) = accAt 0 k)
            (fun rem (jv, ()) mL =>
              ∃ j : Nat, j < 1 ∧ rem = 1 - j ∧ jv = BitVec.ofNat 64 j ∧ m = mL ∧
              ∀ k < j, rdU32At witBs (outOff + 4 * k) = accAt 0 k)
            (fun _ () mEnd ⟨hmEnd, hCp1⟩ => by
              rcases hmEnd with rfl; dsimp only [Blocks.get_here]; t_wp_unfold
              refine hQ 1#64 (Or.inr ⟨rfl, fun _ => ?_⟩)
              refine ⟨fun j hj => by simpa [hAccAtDef] using hSt0 j hj,
                fun k hk1 hk2 => by omega,
                fun j hj => by simpa [hAccAtDef] using hCp1 j hj⟩)
            ?_
            (fun _ L _ hL => by
              t_wp_unfold
              exact hL 1 (0, ()) m ⟨0, by omega, by omega, rfl, rfl,
                fun k hk => absurd hk (Nat.not_lt_zero k)⟩)
          rintro B1 L1 rem1 ⟨jv, ⟨⟩⟩ mL hB1 hL1 ⟨j, hjLt, hrem1, rfl, rfl, hInv⟩
          dsimp only [Blocks.get_here]; t_wp_unfold
          have hj0 : j = 0 := by omega
          subst hj0
          rw [show (BitVec.ofNat 64 0 <<< 2) = BitVec.ofNat 64 0 from rfl,
              bv64_add_ofNat wit (by omega : auxOff + 0 < 2 ^ 64)]
          refine ⟨_, loadVal_u32_At (off := auxOff + 0) (by omega) hwLen hm2, ?_⟩
          rw [bv64_add_ofNat wit (by omega : outOff + 0 < 2 ^ 64)]
          refine ⟨_, loadVal_u32_At (off := outOff + 0) (by omega) hwLen hm2, ?_⟩
          refine ⟨fun heq => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
          have hEqU := (bv32_eq_iff _ _).mp heq
          rw [bv64_ofNat_add_lit 0 1 (by decide)]
          refine ⟨fun hmore => absurd hmore (by decide), fun _ => ?_⟩
          exact hB1 () _ ⟨rfl, fun k hk => by
            have hk0 : k = 0 := by omega
            subst hk0; simpa [accAt, accOff] using hEqU⟩
        · have hwNe1 : BitVec.ofNat 64 w ≠ 1#64 := fun h =>
            hw1 ((bv64_ofNat_eq_lit_iff (by omega) (by decide)).mp h)
          refine ⟨fun h => absurd h hwNe1, fun _ => ?_⟩
          have h48pos : 0 < 48 * w * (w - 1) := Nat.mul_pos (by omega) (by omega)
          rw [show (BitVec.ofNat 64 w <<< 1) = BitVec.ofNat 64 (2 * w) by
                simpa [Nat.mul_comm] using bv64_shl_nat (n := w) (s := 1) (by omega),
              bv64_add_ofNat wit (by omega : auxOff + 12 * w < 2 ^ 64)]
          let stgProp (kLim : Nat) : Prop :=
            ∀ k, 1 ≤ k → k < kLim →
              let base := auxOff + 12 * w + 48 * w * (k - 1)
              (∀ j < w, CheckIteRaw aigBs (termAt k j) (rdU32At witBs (bOff + 4 * k))
                (if k ≤ j then rdU32At witBs (aOff + 4 * (j - k)) else 0) 0
                (rdU32At witBs (base + 4 * w + 8 * j))
                (rdU32At witBs (base + 4 * w + 8 * j + 4))) ∧
              (∀ j < w,
                let faOff := base + 16 * w + 32 * j
                let cin := if j = 0 then 0 else rdU32At witBs (base + 16 * w + 32 * (j - 1) + 28)
                CheckFaRaw aigBs (accAt k j) (rdU32At witBs (faOff + 28))
                  (accAt (k - 1) j) (termAt k j) cin
                  (rdU32At witBs faOff) (rdU32At witBs (faOff + 4))
                  (rdU32At witBs (faOff + 8)) (rdU32At witBs (faOff + 12))
                  (rdU32At witBs (faOff + 16)) (rdU32At witBs (faOff + 20))
                  (rdU32At witBs (faOff + 24)))
          refine wp_loop_break_group
            (fun (finP, ()) mEnd =>
              m = mEnd ∧ finP = wit + BitVec.ofNat 64 (accOff (w - 1)) ∧ stgProp w)
            (fun rem (kv, prevP, ()) mL =>
              ∃ k : Nat, 1 ≤ k ∧ k < w ∧ rem = w - k ∧ kv = BitVec.ofNat 64 k ∧ m = mL ∧
              prevP = wit + BitVec.ofNat 64 (accOff (k - 1)) ∧ stgProp k)
            (fun _ (finP, ()) mEnd ⟨hmEnd, hFinP, hStgAll⟩ => by
              rcases hmEnd with rfl; subst hFinP; dsimp only [Blocks.get_here]
              have hFinFit : accOff (w - 1) + 4 * w ≤ witBs.length := by
                dsimp [accOff]
                have hwm1 : w - 1 ≠ 0 := by omega
                simp only [hwm1, ↓reduceIte]
                have h1 : 48 * w * (w - 1) = 48 * w * (w - 1 - 1) + 48 * w := by
                  conv => lhs; rw [show w - 1 = (w - 1 - 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
                omega
              refine wp_loop_break_group
                (fun () mEnd => m = mEnd ∧
                  ∀ k < w, rdU32At witBs (outOff + 4 * k) = accAt (w - 1) k)
                (fun rem (jv, ()) mL =>
                  ∃ j : Nat, j < w ∧ rem = w - j ∧ jv = BitVec.ofNat 64 j ∧ m = mL ∧
                  ∀ k < j, rdU32At witBs (outOff + 4 * k) = accAt (w - 1) k)
                (fun _ () mEnd ⟨hmEnd, hCp⟩ => by
                  rcases hmEnd with rfl; dsimp only [Blocks.get_here]; t_wp_unfold
                  refine hQ 1#64 (Or.inr ⟨rfl, fun _ => ?_⟩)
                  refine ⟨fun j hj => by simpa [hAccAtDef] using hSt0 j hj,
                    fun k hk1 hk2 => by
                      have h := hStgAll k hk1 hk2
                      refine ⟨h.1, fun j hj => by simpa [hAccAtDef] using h.2 j hj⟩,
                    fun j hj => by simpa [hAccAtDef] using hCp j hj⟩)
                ?_
                (fun _ L _ hL => by
                  t_wp_unfold
                  exact hL w (0, ()) m ⟨0, by omega, by omega, rfl, rfl,
                    fun k hk => absurd hk (Nat.not_lt_zero k)⟩)
              rintro Bcp Lcp remc ⟨jv, ⟨⟩⟩ mL hBcp hLcp ⟨j, hjLt, hremc, rfl, rfl, hInv⟩
              dsimp only [Blocks.get_here]; t_wp_unfold
              rw [show (BitVec.ofNat 64 j <<< 2) = BitVec.ofNat 64 (4 * j) by
                    simpa [Nat.mul_comm] using bv64_shl_nat (n := j) (s := 2) (by omega),
                  bv64_add_ofNat wit (by omega : accOff (w - 1) + 4 * j < 2 ^ 64)]
              refine ⟨_, loadVal_u32_At (off := accOff (w - 1) + 4 * j) (by omega) hwLen hm2, ?_⟩
              rw [bv64_add_ofNat wit (by omega : outOff + 4 * j < 2 ^ 64)]
              refine ⟨_, loadVal_u32_At (off := outOff + 4 * j) (by omega) hwLen hm2, ?_⟩
              refine ⟨fun heq => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
              have hEqU := (bv32_eq_iff _ _).mp heq
              rw [bv64_ofNat_add_lit j 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
              have hInv' : ∀ k < j + 1, rdU32At witBs (outOff + 4 * k) = accAt (w - 1) k := by
                intro k hk; by_cases hkj : k < j
                · exact hInv k hkj
                · have hkeq : k = j := by omega
                  subst hkeq; exact hEqU
              refine ⟨fun hmore => hLcp (w - (j + 1)) _ _
                  (by have := of_decide_eq_true hmore; omega)
                  ⟨j + 1, of_decide_eq_true hmore, rfl, rfl, rfl, hInv'⟩,
                fun hdone => ?_⟩
              have hjeq : j + 1 = w := by have := of_decide_eq_false hdone; omega
              exact hBcp () _ ⟨rfl, hjeq ▸ hInv'⟩)
            ?_
            (fun _ L _ hL => by
              t_wp_unfold
              exact hL (w - 1) (1, wit + BitVec.ofNat 64 auxOff, ()) m
                ⟨1, by omega, by omega, rfl, rfl, rfl, by simp [accOff],
                  fun k hk1 hk2 => by omega⟩)
          rintro Bk Lk remk ⟨kv, prevP, ⟨⟩⟩ mL hBk hLk
            ⟨k, hk1, hkLt, hremk, rfl, rfl, rfl, hStgInv⟩
          dsimp only [Blocks.get_here]; t_wp_unfold
          have hkMulLt : (k - 1) * (48 * w) < 2 ^ 64 := by
            have hle : (k - 1) * (48 * w) ≤ (w - 1) * (48 * w) := Nat.mul_le_mul_right _ (by omega)
            have hbd : (w - 1) * (48 * w) ≤ 48 * (w * w) := by
              rw [Nat.mul_comm (w - 1) (48 * w), Nat.mul_assoc]
              exact Nat.mul_le_mul_left 48 (Nat.mul_le_mul_left w (by omega))
            have hw2 : w * w ≤ 1048576 * 1048576 := Nat.mul_le_mul hwBd hwBd
            omega
          have hBaseFit : auxOff + 12 * w + 48 * w * (k - 1) + 48 * w ≤ witBs.length := by
            have h1 : 48 * w * (k - 1) + 48 * w = 48 * w * k := by
              conv => rhs; rw [show k = (k - 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
            have h2 : 48 * w * k ≤ 48 * w * (w - 1) := Nat.mul_le_mul_left _ (by omega)
            omega
          rw [bv64_sub_lit k 1 hk1 (by omega),
            bv64_mul_ofNat hkMulLt (by omega) (by omega),
            Nat.mul_comm (k - 1) (48 * w),
            bv64_add_ofNat wit (by omega : auxOff + 12 * w + 48 * w * (k - 1) < 2 ^ 64)]
          let base := auxOff + 12 * w + 48 * w * (k - 1)
          rw [bv64_add_ofNat wit (by omega : base + 4 * w < 2 ^ 64),
            bv64_add_ofNat wit (by omega : base + 12 * w < 2 ^ 64),
            bv64_add_ofNat wit (by omega : base + 12 * w + 4 * w < 2 ^ 64),
            show (BitVec.ofNat 64 k <<< 2) = BitVec.ofNat 64 (4 * k) by
              simpa [Nat.mul_comm] using bv64_shl_nat (n := k) (s := 2) (by omega),
            bv64_add_ofNat wit (by omega : bOff + 4 * k < 2 ^ 64)]
          refine ⟨_, loadVal_u32_At (off := bOff + 4 * k) (by omega) hwLen hm2, ?_⟩
          let bk := rdU32At witBs (bOff + 4 * k)
          let tmProp (jLim : Nat) : Prop :=
            ∀ j < jLim, CheckIteRaw aigBs (termAt k j) bk
              (if k ≤ j then rdU32At witBs (aOff + 4 * (j - k)) else 0) 0
              (rdU32At witBs (base + 4 * w + 8 * j))
              (rdU32At witBs (base + 4 * w + 8 * j + 4))
          refine wp_loop_break_group
            (fun () mEnd => m = mEnd ∧ tmProp w)
            (fun rem (jv, ()) mL =>
              ∃ j : Nat, j < w ∧ rem = w - j ∧ jv = BitVec.ofNat 64 j ∧ m = mL ∧ tmProp j)
            (fun _ () mEnd ⟨hmEnd, hTmAll⟩ => by
              rcases hmEnd with rfl; dsimp only [Blocks.get_here]
              have hPrevFit : accOff (k - 1) + 4 * w ≤ witBs.length := by
                dsimp [accOff]; by_cases hk2 : k - 1 = 0
                · simp [hk2]; omega
                · simp only [hk2, ↓reduceIte]
                  have h1 : 48 * w * (k - 1 - 1) + 48 * w = 48 * w * (k - 1) := by
                    conv => rhs; rw [show k - 1 = (k - 1 - 1) + 1 by omega,
                      Nat.mul_add, Nat.mul_one]
                  omega
              have hAddAuxEq : base + 12 * w + 4 * w = base + 16 * w := by omega
              refine stepCall (fun (rc, ()) m1 =>
                m = m1 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧
                  ∀ j < w,
                    let faOff := base + 16 * w + 32 * j
                    let cin := if j = 0 then 0
                               else rdU32At witBs (base + 16 * w + 32 * (j - 1) + 28)
                    CheckFaRaw aigBs (accAt k j) (rdU32At witBs (faOff + 28))
                      (accAt (k - 1) j) (termAt k j) cin
                      (rdU32At witBs faOff) (rdU32At witBs (faOff + 4))
                      (rdU32At witBs (faOff + 8)) (rdU32At witBs (faOff + 12))
                      (rdU32At witBs (faOff + 16)) (rdU32At witBs (faOff + 20))
                      (rdU32At witBs (faOff + 24)))))
                (hAdd (aig, wit + BitVec.ofNat 64 (accOff (k - 1)),
                  wit + BitVec.ofNat 64 base,
                  wit + BitVec.ofNat 64 (base + 12 * w),
                  wit + BitVec.ofNat 64 (base + 12 * w + 4 * w), BitVec.ofNat 64 (2 * w), ())
                  m _ X ⟨aigBs, witBs, wit, accOff (k - 1), base, base + 12 * w,
                    base + 16 * w, w, false, R1, R2, hWf, hwLen, by omega, hPrevFit,
                    by omega, by omega, by omega, rfl, rfl, rfl, by rw [hAddAuxEq],
                    by simp, hm1, hm2, fun rc h => ⟨rfl, by
                      rcases h with rfl | ⟨rfl, hfa⟩
                      · exact Or.inl rfl
                      · refine Or.inr ⟨rfl, fun j hj => ?_⟩
                        have hj' := hfa j hj
                        have hAccKEq : rdU32At witBs (base + 12 * w + 4 * j) = accAt k j := by
                          simp [accAt, accOff, show k ≠ 0 by omega, base]
                        simpa [hAccKEq, accAt, termAt, base] using hj'⟩⟩)
                fun ⟨rcA, ⟨⟩⟩ m1 ⟨hm1', hrcA⟩ => ?_
              rcases hm1' with rfl; t_wp_unfold
              rcases hrcA with rfl | ⟨rfl, hAddK⟩
              · exact ⟨fun _ => hQ 0#64 (Or.inl rfl), fun h => absurd rfl h⟩
              · refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
                rw [bv64_ofNat_add_lit k 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
                have hStgInv' : stgProp (k + 1) := by
                  intro q hq1 hqLt; by_cases hqk : q < k
                  · exact hStgInv q hq1 hqk
                  · have hqeq : q = k := by omega
                    subst hqeq; exact ⟨hTmAll, hAddK⟩
                have hNextAccEq : wit + BitVec.ofNat 64 (base + 12 * w) =
                    wit + BitVec.ofNat 64 (accOff k) := by
                  simp [accOff, show k ≠ 0 by omega, base]
                refine ⟨fun hmoreK => hLk (w - (k + 1)) _ _
                    (by have := of_decide_eq_true hmoreK; omega)
                    ⟨k + 1, by omega, of_decide_eq_true hmoreK, rfl, rfl, rfl,
                      by simp [hNextAccEq], hStgInv'⟩,
                  fun hdoneK => ?_⟩
                have hkeq : k + 1 = w := by have := of_decide_eq_false hdoneK; omega
                exact hBk (wit + BitVec.ofNat 64 (base + 12 * w), ()) _
                  ⟨rfl, by rw [show w - 1 = k by omega, ← hNextAccEq], hkeq ▸ hStgInv'⟩)
            ?_
            (fun _ L _ hL => by
              t_wp_unfold
              exact hL w (0, ()) m ⟨0, by omega, by omega, rfl, rfl,
                fun j hj => absurd hj (Nat.not_lt_zero j)⟩)
          rintro Btm Ltm remt ⟨jv, ⟨⟩⟩ mL hBtm hLtm ⟨j, hjLt, hremt, rfl, rfl, hTmInv⟩
          dsimp only [Blocks.get_here]; t_wp_unfold
          rw [show (BitVec.ofNat 64 j <<< 2) = BitVec.ofNat 64 (4 * j) by
                simpa [Nat.mul_comm] using bv64_shl_nat (n := j) (s := 2) (by omega),
              bv64_add_ofNat wit (by omega : base + 4 * j < 2 ^ 64)]
          refine ⟨_, loadVal_u32_At (off := base + 4 * j) (by omega) hwLen hm2, ?_⟩
          rw [bv64_8mul_toNat (by omega : j < 2 ^ 64),
              bv64_add_ofNat wit (by omega : base + 4 * w + 8 * j < 2 ^ 64),
              bv64_ule_ofNat (by omega) (by omega)]
          refine ⟨fun hge => ?_, fun hlt => ?_⟩
          · have hgeN : k ≤ j := of_decide_eq_true hge
            rw [bv64_sub_ofNat hgeN (by omega),
              show (BitVec.ofNat 64 (j - k) <<< 2) = BitVec.ofNat 64 (4 * (j - k)) by
                simpa [Nat.mul_comm] using bv64_shl_nat (n := j - k) (s := 2) (by omega),
              bv64_add_ofNat wit (by omega : aOff + 4 * (j - k) < 2 ^ 64)]
            refine ⟨_, loadVal_u32_At (off := aOff + 4 * (j - k)) (by omega) hwLen hm2, ?_⟩
            refine stepCall (fun (rc, ()) m1 =>
              m = m1 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧
                CheckIteRaw aigBs (termAt k j) bk (rdU32At witBs (aOff + 4 * (j - k))) 0
                  (rdU32At witBs (base + 4 * w + 8 * j))
                  (rdU32At witBs (base + 4 * w + 8 * j + 4)))))
              (hIte (aig, bk.toBitVec, (rdU32At witBs (aOff + 4 * (j - k))).toBitVec,
                0, (rdU32At witBs (base + 4 * j)).toBitVec,
                wit + BitVec.ofNat 64 (base + 4 * w + 8 * j), ()) m _ X
                ⟨aigBs, witBs, wit, base + 4 * w + 8 * j, R1, R2, hWf, hwLen, by omega,
                  rfl, hm1, hm2, fun rc h => ⟨rfl, by simpa [termAt, base] using h⟩⟩)
              fun ⟨rc, ⟨⟩⟩ m1 ⟨hm1', hrc⟩ => ?_
            rcases hm1' with rfl; t_wp_unfold
            rcases hrc with rfl | ⟨rfl, hIteJ⟩
            · exact ⟨fun _ => hQ 0#64 (Or.inl rfl), fun h => absurd rfl h⟩
            · refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
              rw [bv64_ofNat_add_lit j 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
              have hTmInv' : tmProp (j + 1) := by
                intro r hr; by_cases hrj : r < j
                · exact hTmInv r hrj
                · have hreq : r = j := by omega
                  subst hreq; simpa [hgeN] using hIteJ
              refine ⟨fun hmore => hLtm (w - (j + 1)) _ _
                  (by have := of_decide_eq_true hmore; omega)
                  ⟨j + 1, of_decide_eq_true hmore, rfl, rfl, rfl, hTmInv'⟩,
                fun hdone => ?_⟩
              have hjeq : j + 1 = w := by have := of_decide_eq_false hdone; omega
              exact hBtm () _ ⟨rfl, hjeq ▸ hTmInv'⟩
          · have hltN : ¬ k ≤ j := of_decide_eq_false hlt
            refine stepCall (fun (rc, ()) m1 =>
              m = m1 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧
                CheckIteRaw aigBs (termAt k j) bk 0 0
                  (rdU32At witBs (base + 4 * w + 8 * j))
                  (rdU32At witBs (base + 4 * w + 8 * j + 4)))))
              (hIte (aig, bk.toBitVec, 0, 0,
                (rdU32At witBs (base + 4 * j)).toBitVec,
                wit + BitVec.ofNat 64 (base + 4 * w + 8 * j), ()) m _ X
                ⟨aigBs, witBs, wit, base + 4 * w + 8 * j, R1, R2, hWf, hwLen, by omega,
                  rfl, hm1, hm2, fun rc h => ⟨rfl, by simpa [termAt, base] using h⟩⟩)
              fun ⟨rc, ⟨⟩⟩ m1 ⟨hm1', hrc⟩ => ?_
            rcases hm1' with rfl; t_wp_unfold
            rcases hrc with rfl | ⟨rfl, hIteJ⟩
            · exact ⟨fun _ => hQ 0#64 (Or.inl rfl), fun h => absurd rfl h⟩
            · refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
              rw [bv64_ofNat_add_lit j 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
              have hTmInv' : tmProp (j + 1) := by
                intro r hr; by_cases hrj : r < j
                · exact hTmInv r hrj
                · have hreq : r = j := by omega
                  subst hreq; simpa [hltN] using hIteJ
              refine ⟨fun hmore => hLtm (w - (j + 1)) _ _
                  (by have := of_decide_eq_true hmore; omega)
                  ⟨j + 1, of_decide_eq_true hmore, rfl, rfl, rfl, hTmInv'⟩,
                fun hdone => ?_⟩
              have hjeq : j + 1 = w := by have := of_decide_eq_false hdone; omega
              exact hBtm () _ ⟨rfl, hjeq ▸ hTmInv'⟩)
      ?_
      (fun _ L _ hL => by
        t_wp_unfold
        exact hL w (0, ()) m ⟨0, by omega, by omega, rfl, rfl,
          fun j hj => absurd hj (Nat.not_lt_zero j)⟩)
    rintro B0 L0 rem0 ⟨jv, ⟨⟩⟩ mL hB0 hL0 ⟨j, hjLt, hrem0, rfl, rfl, hSt0Inv⟩
    dsimp only [Blocks.get_here]; t_wp_unfold
    rw [show (BitVec.ofNat 64 j <<< 2) = BitVec.ofNat 64 (4 * j) by
          simpa [Nat.mul_comm] using bv64_shl_nat (n := j) (s := 2) (by omega),
        bv64_add_ofNat wit (by omega : aOff + 4 * j < 2 ^ 64)]
    refine ⟨_, loadVal_u32_At (off := aOff + 4 * j) (by omega) hwLen hm2, ?_⟩
    rw [bv64_add_ofNat wit (by omega : auxOff + 4 * j < 2 ^ 64)]
    refine ⟨_, loadVal_u32_At (off := auxOff + 4 * j) (by omega) hwLen hm2, ?_⟩
    rw [bv64_8mul_toNat (by omega : j < 2 ^ 64),
        bv64_add_ofNat wit (by omega : auxOff + 4 * w + 8 * j < 2 ^ 64)]
    refine stepCall (fun (rc, ()) m1 =>
      m = m1 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧
        CheckIteRaw aigBs (accAt 0 j) b0 (rdU32At witBs (aOff + 4 * j)) 0
          (rdU32At witBs (auxOff + 4 * w + 8 * j))
          (rdU32At witBs (auxOff + 4 * w + 8 * j + 4)))))
      (hIte (aig, b0.toBitVec, (rdU32At witBs (aOff + 4 * j)).toBitVec, 0,
        (rdU32At witBs (auxOff + 4 * j)).toBitVec,
        wit + BitVec.ofNat 64 (auxOff + 4 * w + 8 * j), ()) m _ X
        ⟨aigBs, witBs, wit, auxOff + 4 * w + 8 * j, R1, R2, hWf, hwLen, by omega,
          rfl, hm1, hm2, fun rc h => ⟨rfl, by simpa [accAt, accOff] using h⟩⟩)
      fun ⟨rc, ⟨⟩⟩ m1 ⟨hm1', hrc⟩ => ?_
    rcases hm1' with rfl; t_wp_unfold
    rcases hrc with rfl | ⟨rfl, hIteJ⟩
    · exact ⟨fun _ => hQ 0#64 (Or.inl rfl), fun h => absurd rfl h⟩
    · refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      rw [bv64_ofNat_add_lit j 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
      have hSt0Inv' : st0Prop (j + 1) := by
        intro r hr; by_cases hrj : r < j
        · exact hSt0Inv r hrj
        · have hreq : r = j := by omega
          subst hreq; exact hIteJ
      refine ⟨fun hmore => hL0 (w - (j + 1)) _ _ (by have := of_decide_eq_true hmore; omega)
          ⟨j + 1, of_decide_eq_true hmore, rfl, rfl, rfl, hSt0Inv'⟩,
        fun hdone => ?_⟩
      have hjeq : j + 1 = w := by have := of_decide_eq_false hdone; omega
      exact hB0 () _ ⟨rfl, hjeq ▸ hSt0Inv'⟩

end

end LeanQbe.T.Examples.Quartz.Backend.WordAigNative
