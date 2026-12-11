/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.HareCrypto.CryptoBridge
public import LeanQbe.T.Examples.Crypto.ChaChaPoly.CoreProofs
public import LeanQbe.T.Examples.Crypto.X25519.Proofs2
public import LeanQbe.T.Examples.Crypto.Ed25519.Spec
public import LeanQbe.T.Examples.Crypto.Ed25519.Program
public import LeanQbe.T.Native.Portable
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.WPGenConjLemmas
import LeanQbe.T.WfLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Examples.Native.Curve25519Limbs

/-!
# Verified CT-Free `Ed25519` & Unified C Crypto `ModuleOk.linkExits` Bridge (`Ed25519Bridge`)

Arch-free (`0` X64/Arm64 imports, `<= std3`) functional `ModuleOk` certificate for
`Ed25519Bridge.ed25519CoreMod` / `ed25519LinkedMod` and the unified linked C crypto provider
`cryptoCMod` (`Sha256` + `ChaChaPoly` + `X25519`/`Ed25519`).
-/
set_option autoImplicit false
namespace LeanQbe.T.Examples.HareCrypto
open Std.ExtHashMap LeanQbe.T LeanQbe.T.Frontend.Hare LeanQbe.T.Native LeanQbe.T.ProofUtil
open scoped LeanQbe.T.Frontend.Hare LeanQbe.T.C0Grind
local notation "b64" => BitVec.ofNat 64
local notation "LV" => limbsVal
local notation "B64" => BitVec 64
local notation "Bytes" => List UInt8
local notation "MPred" => Mem 64 → Prop
local macro "EA(" bs:term ", " p:term ")" : term => `(Eq (($bs).At ($p)))
/-! ## 1. Verified CT-Free `Ed25519` & Unified C Crypto `ModuleOk.linkExits` Bridge -/
namespace Ed25519Bridge
open LeanQbe.T.Examples.Crypto LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.Bignum (p0 p1 p2 p3 load4K_spec store4K_spec add4K_spec sub4K_spec
  select4K_spec mulRow0K_spec mulRowAccK_spec limbsVal4_lt_pow256 limbsVal4_eq)
local notation "K4" rs => B64 → B64 → B64 → B64 → Expr Val Cont rs
local notation "K16" rs => B64 → B64 → B64 → B64 → B64 → B64 → B64 → B64 →
  B64 → B64 → B64 → B64 → B64 → B64 → B64 → B64 → Expr Val Cont rs
@[match_pattern] public abbrev i64_4 : List Ty := [.bits 64, .bits 64, .bits 64, .bits 64]
@[match_pattern] public abbrev i64_5 : List Ty :=
  [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64]
@[match_pattern] public abbrev i64_6 : List Ty :=
  [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64]
public def pointBounds (P : ExtPoint) : Prop :=
  P.X < p25519 ∧ P.Y < p25519 ∧ P.Z < p25519 ∧ P.T < p25519
public def ptLimbsOk (x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 t0 t1 t2 t3 : B64) (P : ExtPoint) :
    Prop := LV [x0, x1, x2, x3] = P.X ∧ P.X < p25519 ∧ LV [y0, y1, y2, y3] = P.Y ∧
  P.Y < p25519 ∧ LV [z0, z1, z2, z3] = P.Z ∧ P.Z < p25519 ∧ LV [t0, t1, t2, t3] = P.T ∧ P.T < p25519
public def readScalar4Mem (p : B64) (xs : List (B64)) (m : Mem 64) : Prop :=
  xs.length = 4 ∧ ∃ R : MPred, (array64 p xs ⋆ R) m
public def ed25519ScalarmultBaseRawSpec : Spec i64_5 [] := fun (out32, k0, k1, k2, k3, ()) m Q _ =>
    ∃ (out0 : List (B64)) (R : MPred), out0.length = 4 ∧ (array64 out32 out0 ⋆ R) m ∧ ∀ (rs :
    List (B64)) (m' : Mem 64), rs.length = 4 → bytes64 rs = edPointEncode (edScalarmultBase (LV
    [k0, k1, k2, k3])) → (array64 out32 rs ⋆ R) m' → Q () m'
public def ed25519DerivePubkeySpec : Spec [i64, i64] [] := fun (out32, ph, ()) m Q _ => ∃ (hs out0 :
    List (B64)) (R : MPred), hs.length = 4 ∧ out0.length = 4 ∧ (array64 out32 out0 ⋆ R) m ∧
    readScalar4Mem ph hs m ∧ ∀ (rs : List (B64)) (m' : Mem 64), rs.length = 4 → bytes64 rs =
    edDerivePubkeySpec (bytes64 hs) → (array64 out32 rs ⋆ R) m' → Q () m'
public def ed25519ScalarReduceSpec : Spec [i64, i64] [] :=
  fun (out32, pin64, ()) m Q _ => ∃ (ins out0 :
    List (B64)) (R : MPred), ins.length = 8 ∧ out0.length = 4 ∧ (array64 out32 out0 ⋆ R) m
    ∧ (∃ R2, (array64 pin64 ins ⋆ R2) m) ∧ ∀ (rs : List (B64)) (m' : Mem 64), rs.length = 4 →
    bytes64 rs = edScalarReduceBytes (bytes64 ins) → (array64 out32 rs ⋆ R) m' → Q () m'
@[expose] public def bytes6EnvSpec (req0 reqOut : Nat) (req1? : Option Nat)
    (extraOk : Bytes → Bytes → Prop) (outFn : Bytes → Bytes → Bytes) :
    Spec [i64, i64, i64, i64, i64, i64] [i64] := fun (p0, l0, p1, l1,
    pout, lout, ()) m Q _ => ∃ (in0Bs in1Bs out0Bs : Bytes) (R : MPred), in0Bs.length ≤
    Native.maxNativeArenaBytes ∧ in1Bs.length ≤ Native.maxNativeArenaBytes ∧ out0Bs.length ≤
    Native.maxNativeArenaBytes ∧ extraOk in0Bs in1Bs ∧ (EA(in0Bs, p0) ⋆ EA(in1Bs, p1) ⋆ EA(out0Bs,
    pout) ⋆ R) m ∧ l0 = b64 in0Bs.length ∧ l1 = b64 in1Bs.length ∧ lout = b64 out0Bs.length ∧ ∀ (rc
    : B64) (outBs : Bytes) (m' : Mem 64), outBs.length = out0Bs.length → (rc = 0#64 ∨ rc = 1#64) →
    (rc = 1#64 ↔ in0Bs.length = req0 ∧ out0Bs.length = reqOut ∧
      (match req1? with | some r1 => in1Bs.length = r1 | none => True)) →
    (rc = 1#64 → outBs = outFn in0Bs in1Bs) → (rc = 0#64 →
    outBs = out0Bs) → (EA(outBs, pout) ⋆ EA(in0Bs, p0) ⋆ EA(in1Bs, p1) ⋆ R) m' → Q (rc, ()) m'
@[expose] public def ed25519DerivePubkeyBytesSpec :=
  bytes6EnvSpec 32 32 none (fun _ _ => True) (fun h _ => edDerivePubkeySpec h)
@[expose] public def ed25519ScalarReduceBytesSpec :=
  bytes6EnvSpec 64 32 none (fun _ _ => True) (fun bs64 _ => edScalarReduceBytes bs64)
@[expose] public def ed25519CoreEnv : Env
  | "fe_sqr", i64_4, i64_4 => X25519.feSqrSpec
  | "fe_mul_pt", i64_5, i64_4 => X25519.feMulPtSpec
  | "fe_add_pt", i64_5, i64_4 => X25519.feAddPtSpec
  | "fe_sub_pt", i64_5, i64_4 => X25519.feSubPtSpec
  | "fe_inv", i64_5, i64_4 => X25519.feInvSpec
  | "ed25519_scalarmult_base_raw", i64_5, [] => ed25519ScalarmultBaseRawSpec
  | "ed25519_derive_pubkey", [.bits 64, .bits 64], [] => ed25519DerivePubkeySpec
  | "ed25519_scalar_reduce", [.bits 64, .bits 64], [] => ed25519ScalarReduceSpec
  | "ed25519_derive_pubkey_bytes", i64_6, [.bits 64] => ed25519DerivePubkeyBytesSpec
  | "ed25519_scalar_reduce_bytes", i64_6, [.bits 64] => ed25519ScalarReduceBytesSpec
  | _, _, _ => fun _ _ _ _ => False
@[expose] public def ed25519CoreMod : Module :=
  let mk (name : Sym) (as : List Ty) : Extern := { name := name, as := as, rs := i64_4 }
  { fns := [ed25519ScalarmultBaseRawFn, ed25519DerivePubkeyFn, ed25519ScalarReduceFn,
      ed25519DerivePubkeyBytesFn, ed25519ScalarReduceBytesFn]
    externs := [mk "fe_sqr" i64_4, mk "fe_mul_pt" i64_5, mk "fe_add_pt" i64_5,
      mk "fe_sub_pt" i64_5, mk "fe_inv" i64_5]
    exits := [] }
public def tmpMem4 (p : B64) (R : MPred) (m : Mem 64) : Prop :=
  ∃ tmp : List (B64), tmp.length = 4 ∧ (array64 p tmp ⋆ R) m
public abbrev FeHyp (s : Sym) (as : List Ty) (sp : Spec as i64_4) (Γ : Env) : Prop :=
  ∀ a m Q X, sp a m Q X → Γ s as i64_4 a m Q X
public abbrev FeSqrHyp := FeHyp "fe_sqr" i64_4 X25519.feSqrSpec
public abbrev FeMulHyp := FeHyp "fe_mul_pt" i64_5 X25519.feMulPtSpec
public abbrev FeAddHyp := FeHyp "fe_add_pt" i64_5 X25519.feAddPtSpec
public abbrev FeSubHyp := FeHyp "fe_sub_pt" i64_5 X25519.feSubPtSpec
public abbrev FeInvHyp := FeHyp "fe_inv" i64_5 X25519.feInvSpec
private theorem p2e (a b c : Nat) (h : a + b = c := by rfl) :
    (2 : Nat) ^ a * 2 ^ b = 2 ^ c := h ▸ (Nat.pow_add 2 a b).symm
private theorem nat_lt64_32 : 32 < 2 ^ 64 := nat_lt64_of (by omega)
private theorem nat_lt64_64 : 64 < 2 ^ 64 := nat_lt64_of (by omega)
private theorem mul8_le64_4 {n : Nat} (h : n = 4) : 8 * n ≤ 2 ^ 64 := by rw [h]; decide
private theorem mul8_le64_8 {n : Nat} (h : n = 8) : 8 * n ≤ 2 ^ 64 := by rw [h]; decide
private theorem pow2_255_eq : (2 : Nat) ^ 255 = 2 ^ 64 * (2 ^ 64 * (2 ^ 64 * 2 ^ 63)) := by decide
private theorem pow2_256_eq : (2 : Nat) ^ 256 = 2 ^ 64 * (2 ^ 64 * (2 ^ 64 * 2 ^ 64)) := by decide
private theorem pow2_252_eq : (2 : Nat) ^ 252 = 2 ^ 64 * (2 ^ 64 * (2 ^ 64 * 2 ^ 60)) := by decide
private theorem pow2_64_eq_2_63 : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := by decide
private theorem pow2_64_eq_16_60 : (2 : Nat) ^ 64 = 2 ^ 4 * 2 ^ 60 := by decide
private theorem zero_lt_p25519 : 0 < p25519 := by decide
private theorem one_lt_p25519 : 1 < p25519 := by decide
private theorem p25519_lt_pow255 : p25519 < 2 ^ 255 := by decide
private theorem zero_ne_one_bv64 : (0#64 : B64) ≠ 1#64 := by decide
private theorem one_ne_zero_bv64 : (1#64 : B64) ≠ 0#64 := by decide
private theorem maxNativeArenaBytes_lt64 : Native.maxNativeArenaBytes < 2 ^ 64 := by decide
private theorem ed2D_limbs : LV [ed2D0, ed2D1, ed2D2, ed2D3] = ed2D := by decide
private theorem edL_limbs : LV [edL0, edL1, edL2, edL3] = edL := by decide
private theorem edR_limbs : LV [edR0, edR1, edR2, edR3] = edR384 := by decide
private theorem edMu_limbs : LV [edMu0, edMu1, edMu2, edMu3] = edMu504 := by decide
private theorem zero_limbs4 : LV [0#64, 0#64, 0#64, 0#64] = 0 := by decide
private theorem one_limbs4 : LV [1#64, 0#64, 0#64, 0#64] = 1 := by decide
private theorem edPointBase_bounds : pointBounds edPointBase :=
  ⟨by decide, by decide, by decide, by decide⟩
private theorem edPointDouble_bounds (P : ExtPoint) : pointBounds (edPointDouble P) :=
  ⟨feMul_lt _ _, feMul_lt _ _, feMul_lt _ _, feMul_lt _ _⟩
private theorem edPointAdd_bounds (P1 P2 : ExtPoint) : pointBounds (edPointAdd P1 P2) :=
  ⟨feMul_lt _ _, feMul_lt _ _, feMul_lt _ _, feMul_lt _ _⟩
private theorem feNeg_eq_feSub_zero {a : Nat} : feNeg a = feSub 0 a := by simp only [feNeg, feSub]
private theorem feSub_eq_x25519 {a b : Nat} (ha : a < p25519) (hb : b < p25519) :
    X25519.feSub a b = feSub a b := by
  dsimp only [X25519.feSub, feSub]; rw [show Bignum.p25519 = p25519 from rfl, Nat.mod_eq_of_lt hb]
  split
  · rw [show a + p25519 - b = (a - b) + p25519 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt
      (by omega)]
  · exact (Nat.mod_eq_of_lt (by omega)).symm
private theorem feInvChain_eq_x25519 (z : Nat) : X25519.feInvChain z = feInv z := by
  rw [X25519.feInvChain_eq_feInv, feInv_eq_pow]; rfl
private theorem bv_or_add {n : Nat} (a b : BitVec n) (h : a &&& b = 0#n)
    (hlt : a.toNat + b.toNat < 2 ^ n) : (a ||| b).toNat = a.toNat + b.toNat := by
  rw [← BitVec.add_eq_or_of_and_eq_zero a b h, BitVec.toNat_add, Nat.mod_eq_of_lt hlt]
private theorem nat_or_two_pow_eq_add {x k : Nat} (hx : x < 2 ^ k) : x ||| 2 ^ k = x + 2 ^ k := by
  have hk2 : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
  have hsum : x + 2 ^ k < 2 ^ (k + 1) := (by rw [Nat.pow_succ]; omega)
  have h := bv_or_add (BitVec.ofNat (k + 1) x) (BitVec.ofNat (k + 1) (2 ^ k))
    (BitVec.eq_of_getLsbD_eq fun i hi => by
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, Nat.lt_of_lt_of_le hi (Nat.le_refl _),
        decide_true, Bool.true_and, Nat.zero_testBit, Bool.and_false]
      by_cases hik : i = k
      · subst hik; rw [Nat.testBit_lt_two_pow hx, Bool.false_and]
      · rw [Nat.testBit_two_pow_of_ne (Ne.symm hik), Bool.and_false])
    (by rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hx hk2),
      Nat.mod_eq_of_lt hk2]; exact hsum)
  rwa [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans hx hk2), Nat.mod_eq_of_lt hk2] at h
private theorem clampScalarNat_eq_x25519 (s : Nat) :
    X25519.clampScalarNat s = clampScalarNat s := by
  dsimp only [X25519.clampScalarNat, clampScalarNat]; let a := s % 2 ^ 256 / 8 * 8 % 2 ^ 255; let
    lo := a % 2 ^ 254; have hlo : lo < 2 ^ 254 := Nat.mod_lt _ (Nat.two_pow_pos 254)
  have hloEq : lo = s % 2 ^ 254 / 8 * 8 := by
    have hm1 : a % 2 ^ 254 = s % 2 ^ 256 / 8 * 8 % 2 ^ 254 := Nat.mod_mod_of_dvd _ ⟨2, by omega⟩
    have hm2 : 2 ^ 254 ∣ 2 ^ 256 := ⟨4, by omega⟩
    have hp := (p2e 3 251 254).symm; change (2 : Nat) ^ 254 = 8 * 2 ^ 251 at hp
    dsimp only [lo] at hm1 ⊢; rw [hm1]; omega
  rw [← hloEq]; change lo + 2 ^ 254 = a ||| 2 ^ 254
  have hsplit : a = lo + (a / 2 ^ 254) * 2 ^ 254 := by
    have hdm := Nat.mod_add_div a (2 ^ 254); rw [Nat.mul_comm] at hdm; exact hdm.symm
  have haLt : a < 2 ^ 255 := Nat.mod_lt _ (Nat.two_pow_pos 255)
  rcases (by omega : a / 2 ^ 254 = 0 ∨ a / 2 ^ 254 = 1) with h0 | h1
  · rw [hsplit, h0, Nat.zero_mul, Nat.add_zero]; exact (nat_or_two_pow_eq_add hlo).symm
  · rw [hsplit, h1, Nat.one_mul, ← nat_or_two_pow_eq_add hlo, Nat.or_assoc, Nat.or_self]
private theorem leBytesToNat_eq_littleEndian (bs : Bytes) :
    leBytesToNat bs = Native.littleEndian bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih => dsimp only [leBytesToNat, Native.littleEndian]; rw [ih]
private theorem leBytesToNat_bytes64 (xs : List (B64)) :
    leBytesToNat (bytes64 xs) = limbsVal xs := by
  rw [leBytesToNat_eq_littleEndian, Native.Curve25519Limbs.littleEndian_bytes64]
private theorem natToLEBytes_eq_bytes64_aux (xs : List (B64)) :
    natToLEBytes (8 * xs.length) (limbsVal xs) = bytes64 xs := by
  rw [← Native.Curve25519Limbs.littleEndian_bytes64 xs, ← leBytesToNat_eq_littleEndian]
  have h := natToLEBytes_leBytesToNat (bytes64 xs); rwa [bytes64_length xs] at h
private theorem bytes64_4_eq_natToLEBytes (xs : List (B64)) (hlen : xs.length = 4) :
    bytes64 xs = natToLEBytes 32 (limbsVal xs) := by
  have h := natToLEBytes_eq_bytes64_aux xs; rw [hlen] at h; exact h.symm
private theorem bytesOf_i64_eq_bytes64 (xs : List (B64)) : bytesOf (t := i64) xs = bytes64 xs := by
  induction xs with | nil => rfl | cons x rest ih =>
    change Int.toBytes 8 ((toBits i64 x).setWidth 64).toInt ++ bytesOf (t := i64) rest =
      Int.toBytes 8 x.toInt ++ bytes64 rest; rw [ih]; rfl
private theorem array64_eq_bytes_pred (p : B64) (xs : List (B64))
    (hfit : 8 * xs.length ≤ 2 ^ 64) : array64 p xs = EA(bytes64 xs, p) := by
  funext m; apply propext; constructor
  · intro hm; rw [array64_eq_array] at hm; exact ((array_eq_bytesOf (t := i64) p xs hfit hm).trans
      (congrArg (·.At p) (bytesOf_i64_eq_bytes64 xs))).symm
  · intro hm; rw [← hm]; exact array64_bytes p xs hfit
private theorem toBytes_ofInt64_eq (x : Int) :
    Int.toBytes 8 (BitVec.ofInt 64 x).toInt = Int.toBytes 8 x := by
  rw [← Int.toBytes_emod 8, ← Int.toBytes_emod 8 x]; congr 1
  simp only [Int.take, BitVec.toInt_eq_msb_cond,
    show ((BitVec.ofInt 64 x).toNat : Int) = x % (2 ^ 64 : Int) from by
      rw [BitVec.toNat_ofInt]; exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
  cases (BitVec.ofInt 64 x).msb
  · simp only [Bool.false_eq_true, ↓reduceIte, Int.emod_emod]
  · simp only [↓reduceIte, show (2 : Int) ^ 64 = ((2 ^ 64 : Nat) : Int) from rfl,
      Int.sub_emod_right, Int.emod_emod]
private theorem bytes_to_words64 : ∀ (m : Nat) (bs : Bytes), bs.length = 8 * m →
    ∃ xs : List (B64), xs.length = m ∧ bytes64 xs = bs
  | 0, [], _ => ⟨[], rfl, rfl⟩ | 0, _ :: _, h => by cases h
  | m + 1, bs, h => by
    let bs1 := bs.take 8; have h1 : bs1.length = 8 := List.length_take_of_le (by omega)
    obtain ⟨xs, hxs, hbx⟩ := bytes_to_words64 m (bs.drop 8) (by rw [List.length_drop, h]; omega)
    let w : B64 := BitVec.ofInt 64 (Int.ofBytes bs1)
    refine ⟨w :: xs, by rw [List.length_cons, hxs], ?_⟩
    change Int.toBytes 8 w.toInt ++ bytes64 xs = bs
    rw [hbx, show Int.toBytes 8 w.toInt = bs1 from by
      dsimp only [w]; rw [toBytes_ofInt64_eq]
      have ht := Int.toBytes_ofBytes_all bs1; rwa [h1] at ht]
    exact List.take_append_drop 8 bs
private theorem bytes32_4words_of_At {p : B64} {bs : Bytes} (h : bs.length = 32) :
    ∃ ws : List (B64), ws.length = 4 ∧ limbsVal ws = leBytesToNat bs ∧
      bytes64 ws = bs ∧ EA(bs, p) = array64 p ws := by
  obtain ⟨ws, hwLen, hwB⟩ := bytes_to_words64 4 bs h
  exact ⟨ws, hwLen, by rw [← hwB, leBytesToNat_bytes64], hwB,
    by rw [array64_eq_bytes_pred p ws (mul8_le64_4 hwLen), hwB]⟩
private theorem array64_split_4_4 (p : B64) (xs : List (B64)) (hlen : xs.length = 8) :
    ∃ a b : List (B64), a.length = 4 ∧ b.length = 4 ∧ xs = a ++ b ∧
      array64 p xs = (array64 p a ⋆ array64 (p + 32#64) b) := by
  refine ⟨xs.take 4, xs.drop 4, List.length_take_of_le (by omega),
    by rw [List.length_drop, hlen], (List.take_append_drop 4 xs).symm, ?_⟩
  have ha := array64_append p (xs.take 4) (xs.drop 4)
  rw [List.take_append_drop, List.length_take_of_le (by omega)] at ha; exact ha
private theorem const4K_spec {Γ rs} {Q : Post rs} {X m} (c0 c1 c2 c3 : B64) (k : K4 rs) : wp Γ Q X
    (k c0 c1 c2 c3) m → wp Γ Q X (const4K c0 c1 c2 c3 k) m := fun hk => hk
private theorem select4K_vars {Γ rs} {Q : Post rs} {X m} (c : Bool) (x0 x1 x2 x3 y0 y1 y2 y3 : B64)
    (k : K4 rs) (h : ∀ z0 z1 z2 z3 : B64, z0 = (if c = true then x0 else y0) → z1 = (if c = true
    then x1 else y1) → z2 = (if c = true then x2 else y2) → z3 = (if c = true then x3 else y3) → wp
    Γ Q X (k z0 z1 z2 z3) m) : wp Γ Q X (Bignum.select4K c x0 x1 x2 x3 y0 y1 y2 y3 k) m := by
  refine select4K_spec c x0 x1 x2 x3 y0 y1 y2 y3 k ?_
  cases c <;> simp only [ite_true, Bool.false_eq_true, ite_false]
    <;> exact h _ _ _ _ rfl rfl rfl rfl
private theorem stepFeSqr {Γ rs} {Q : Post rs} {X m} (hSqr : FeSqrHyp Γ) (a0 a1 a2 a3 : B64) (k :
    Tup Val i64_4 → Expr Val Cont rs) (hk : ∀ r0 r1 r2 r3 : B64, LV [r0, r1, r2, r3] = feSqr (LV
    [a0, a1, a2, a3]) → LV [r0, r1, r2, r3] < p25519 → wp Γ Q X (k (r0, r1, r2, r3, ())) m) : wp Γ
    Q X (@Expr.call Val Cont rs "fe_sqr" i64_4 i64_4
      (.var a0, .var a1, .var a2, .var a3, ()) k .auto)
    m := wp_call_of_spec _ k (hSqr _ m _ X hk)
private theorem stepFeMul {Γ rs} {Q : Post rs} {X m} {tmp : B64} {R : MPred} (hMul :
    FeMulHyp Γ) (htmp : tmpMem4 tmp R m) (a0 a1 a2 a3 b0 b1 b2 b3 : B64) (k : K4 rs) (hk : ∀ r0 r1
    r2 r3 : B64, ∀ m', LV [r0, r1, r2, r3] = feMul (LV [a0, a1, a2, a3]) (LV [b0, b1, b2, b3]) → LV
    [r0, r1, r2, r3] < p25519 → tmpMem4 tmp R m' → wp Γ Q X (k r0 r1 r2 r3) m') : wp Γ Q X
    (X25519.callFeMulK tmp a0 a1 a2 a3 b0 b1 b2 b3 k) m :=
  let ⟨_, hlen, hm⟩ := htmp; X25519.callFeMulK_spec hMul hlen hm a0 a1 a2 a3 b0 b1 b2 b3 k
    fun r0 r1 r2 r3 m' hr hlt hm' => hk r0 r1 r2 r3 m' hr hlt ⟨_, rfl, hm'⟩
private theorem stepFeAdd {Γ rs} {Q : Post rs} {X m} {tmp : B64} {R : MPred} (hAdd :
    FeAddHyp Γ) (htmp : tmpMem4 tmp R m) (a0 a1 a2 a3 b0 b1 b2 b3 : B64) (ha : LV [a0, a1, a2, a3]
    < p25519) (hb : LV [b0, b1, b2, b3] < p25519) (k : K4 rs) (hk : ∀ r0 r1 r2 r3 : B64, ∀ m', LV
    [r0, r1, r2, r3] = feAdd (LV [a0, a1, a2, a3]) (LV [b0, b1, b2, b3]) → LV [r0, r1, r2, r3] <
    p25519 → tmpMem4 tmp R m' → wp Γ Q X (k r0 r1 r2 r3) m') : wp Γ Q X (X25519.callFeAddK tmp a0
    a1 a2 a3 b0 b1 b2 b3 k) m :=
  let ⟨_, hlen, hm⟩ := htmp; X25519.callFeAddK_spec hAdd hlen hm a0 a1 a2 a3 b0 b1 b2 b3 ha hb k
    fun r0 r1 r2 r3 m' hr hlt hm' => hk r0 r1 r2 r3 m' hr hlt ⟨_, rfl, hm'⟩
private theorem stepFeSub {Γ rs} {Q : Post rs} {X m} {tmp : B64} {R : MPred} (hSub :
    FeSubHyp Γ) (htmp : tmpMem4 tmp R m) (a0 a1 a2 a3 b0 b1 b2 b3 : B64) (ha : LV [a0, a1, a2, a3]
    < p25519) (hb : LV [b0, b1, b2, b3] < p25519) (k : K4 rs) (hk : ∀ r0 r1 r2 r3 : B64, ∀ m', LV
    [r0, r1, r2, r3] = feSub (LV [a0, a1, a2, a3]) (LV [b0, b1, b2, b3]) → LV [r0, r1, r2, r3] <
    p25519 → tmpMem4 tmp R m' → wp Γ Q X (k r0 r1 r2 r3) m') : wp Γ Q X (X25519.callFeSubK tmp a0
    a1 a2 a3 b0 b1 b2 b3 k) m :=
  let ⟨_, hlen, hm⟩ := htmp; X25519.callFeSubK_spec hSub hlen hm a0 a1 a2 a3 b0 b1 b2 b3 ha hb k
    fun r0 r1 r2 r3 m' hr hlt hm' => hk r0 r1 r2 r3 m' (hr.trans (feSub_eq_x25519 ha hb)) hlt
      ⟨_, rfl, hm'⟩
private theorem stepFeInv {Γ rs} {Q : Post rs} {X m} {tmp : B64} {R : MPred} (hInv : FeInvHyp Γ)
    (htmp : tmpMem4 tmp R m) (z0 z1 z2 z3 : B64) (k : Tup Val i64_4 → Expr Val Cont rs)
    (hk : ∀ r0 r1 r2 r3 : B64, ∀ m', LV [r0, r1, r2, r3] = feInv (LV [z0, z1, z2, z3]) →
      LV [r0, r1, r2, r3] < p25519 → tmpMem4 tmp R m' → wp Γ Q X (k (r0, r1, r2, r3, ())) m') :
    wp Γ Q X (@Expr.call Val Cont rs "fe_inv" i64_5 i64_4
      (.var tmp, .var z0, .var z1, .var z2, .var z3, ()) k .auto) m :=
  let ⟨_, hlen, hm⟩ := htmp; wp_call_of_spec _ k (hInv _ m _ X ⟨_, R, hlen, hm, fun r0 r1 r2 r3 _
    m' h1 hr hlt hm' => hk r0 r1 r2 r3 m' (hr.trans (feInvChain_eq_x25519 _)) hlt ⟨_, h1, hm'⟩⟩)
private theorem edPointAddK_wp {Γ rs} {Q : Post rs} {X m} {tmp : B64} {R : MPred} (hMul : FeMulHyp
    Γ) (hAdd : FeAddHyp Γ) (hSub : FeSubHyp Γ) (htmp : tmpMem4 tmp R m) {P1 P2 : ExtPoint} (x1_0
    x1_1 x1_2 x1_3 y1_0 y1_1 y1_2 y1_3 z1_0 z1_1 z1_2 z1_3 t1_0 t1_1 t1_2 t1_3 x2_0 x2_1 x2_2 x2_3
    y2_0 y2_1 y2_2 y2_3 z2_0 z2_1 z2_2 z2_3 t2_0 t2_1 t2_2 t2_3 : B64) (hp1 : ptLimbsOk x1_0 x1_1
    x1_2 x1_3 y1_0 y1_1 y1_2 y1_3 z1_0 z1_1 z1_2 z1_3 t1_0 t1_1 t1_2 t1_3 P1) (hp2 : ptLimbsOk x2_0
    x2_1 x2_2 x2_3 y2_0 y2_1 y2_2 y2_3 z2_0 z2_1 z2_2 z2_3 t2_0 t2_1 t2_2 t2_3 P2) (k : K16 rs) (hk
    : ∀ rx0 rx1 rx2 rx3 ry0 ry1 ry2 ry3 rz0 rz1 rz2 rz3 rt0 rt1 rt2 rt3, ∀ m', ptLimbsOk rx0 rx1
    rx2 rx3 ry0 ry1 ry2 ry3 rz0 rz1 rz2 rz3 rt0 rt1 rt2 rt3 (edPointAdd P1 P2) → tmpMem4 tmp R m' →
    wp Γ Q X (k rx0 rx1 rx2 rx3 ry0 ry1 ry2 ry3 rz0 rz1 rz2 rz3 rt0 rt1 rt2 rt3) m') : wp Γ Q X
    (edPointAddK tmp x1_0 x1_1 x1_2 x1_3 y1_0 y1_1 y1_2 y1_3 z1_0 z1_1 z1_2 z1_3 t1_0 t1_1 t1_2
    t1_3 x2_0 x2_1 x2_2 x2_3 y2_0 y2_1 y2_2 y2_3 z2_0 z2_1 z2_2 z2_3 t2_0 t2_1 t2_2 t2_3 k) m := by
  rcases hp1 with ⟨hx1, hx1lt, hy1, hy1lt, hz1, hz1lt, ht1, ht1lt⟩
  rcases hp2 with ⟨hx2, hx2lt, hy2, hy2lt, hz2, hz2lt, ht2, ht2lt⟩; unfold edPointAddK
  refine stepFeSub hSub htmp y1_0 y1_1 y1_2 y1_3 x1_0 x1_1 x1_2 x1_3 (hy1 ▸ hy1lt) (hx1 ▸ hx1lt) _
    fun yx1_0 yx1_1 yx1_2 yx1_3 m1 hyx1 _ hm1 => stepFeSub hSub hm1 y2_0 y2_1 y2_2 y2_3 x2_0 x2_1
    x2_2 x2_3 (hy2 ▸ hy2lt) (hx2 ▸ hx2lt) _ fun yx2_0 yx2_1 yx2_2 yx2_3 m2 hyx2 _ hm2 =>
    stepFeMul hMul hm2 _ _ _ _ _ _ _ _ _ fun a0 a1 a2 a3 m3 ha hlta hm3 => stepFeAdd hAdd hm3
    y1_0 y1_1 y1_2 y1_3 x1_0 x1_1 x1_2 x1_3 (hy1 ▸ hy1lt) (hx1 ▸ hx1lt) _ fun px1_0 px1_1 px1_2
    px1_3 m4 hpx1 _ hm4 => stepFeAdd hAdd hm4 y2_0 y2_1 y2_2 y2_3 x2_0 x2_1 x2_2 x2_3 (hy2 ▸ hy2lt)
    (hx2 ▸ hx2lt) _ fun px2_0 px2_1 px2_2 px2_3 m5 hpx2 _ hm5 => stepFeMul hMul hm5 _ _ _ _ _ _ _
    _ _ fun b0 b1 b2 b3 m6 hb hltb hm6 => const4K_spec _ _ _ _ _ (stepFeMul hMul hm6 _ _ _ _ t1_0
    t1_1 t1_2 t1_3 _ fun dt0 dt1 dt2 dt3 m7 hdt _ hm7 => stepFeMul hMul hm7 _ _ _ _ t2_0 t2_1 t2_2
    t2_3 _ fun c0 c1 c2 c3 m8 hc hltc hm8 => stepFeMul hMul hm8 z1_0 z1_1 z1_2 z1_3 z2_0 z2_1 z2_2
    z2_3 _ fun zz0 zz1 zz2 zz3 m9 hzz hltzz hm9 => stepFeAdd hAdd hm9 _ _ _ _ _ _ _ _ hltzz hltzz _
    fun d0 d1 d2 d3 m10 hd hltd hm10 => stepFeSub hSub hm10 _ _ _ _ _ _ _ _ hltb hlta _ fun e0 e1
    e2 e3 m11 he hlte hm11 => stepFeSub hSub hm11 _ _ _ _ _ _ _ _ hltd hltc _ fun f0 f1 f2 f3 m12
    hf hltf hm12 => stepFeAdd hAdd hm12 _ _ _ _ _ _ _ _ hltd hltc _ fun g0 g1 g2 g3 m13 hg hltg hm13
    => stepFeAdd hAdd hm13 _ _ _ _ _ _ _ _ hltb hlta _ fun h0 h1 h2 h3 m14 hh hlth hm14 =>
    stepFeMul hMul hm14 _ _ _ _ _ _ _ _ _ fun rx0 rx1 rx2 rx3 m15 hrx hltrx hm15 => stepFeMul hMul
    hm15 _ _ _ _ _ _ _ _ _ fun ry0 ry1 ry2 ry3 m16 hry hltry hm16 => stepFeMul hMul hm16 _ _ _ _ _
    _ _ _ _ fun rz0 rz1 rz2 rz3 m17 hrz hltrz hm17 => stepFeMul hMul hm17 _ _ _ _ _ _ _ _ _
    fun rt0 rt1 rt2 rt3 m18 hrt hltrt hm18 => ?_)
  simp only [hrx, hry, hrz, hrt, he, hf, hg, hh, hb, ha, hd, hc, hzz, hdt, hpx1, hpx2, hyx1, hyx2,
    ed2D_limbs, hx1, hy1, hz1, ht1, hx2, hy2, hz2, ht2] at hltrx hltry hltrz hltrt
  refine hk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m18 ⟨?_, hltrx, ?_, hltry, ?_, hltrz, ?_, hltrt⟩
    hm18 <;> simp only [edPointAdd, hrx, hry, hrz, hrt, he, hf, hg, hh, hb, ha, hd, hc, hzz, hdt,
      hpx1, hpx2, hyx1, hyx2, ed2D_limbs, hx1, hy1, hz1, ht1, hx2, hy2, hz2, ht2]
private theorem edPointDoubleK_wp {Γ rs} {Q : Post rs} {X m} {tmp : B64} {R : MPred} (hSqr
    : FeSqrHyp Γ) (hMul : FeMulHyp Γ) (hAdd : FeAddHyp Γ) (hSub : FeSubHyp Γ) (htmp : tmpMem4 tmp R
    m) {P : ExtPoint} (x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 : B64) (hx : LV [x0, x1, x2, x3] = P.X)
    (hxlt : P.X < p25519) (hy : LV [y0, y1, y2, y3] = P.Y) (hylt : P.Y < p25519) (hz : LV [z0, z1,
    z2, z3] = P.Z) (_hzlt : P.Z < p25519) (k : K16 rs) (hk : ∀ rx0 rx1 rx2 rx3 ry0 ry1 ry2 ry3 rz0
    rz1 rz2 rz3 rt0 rt1 rt2 rt3, ∀ m', ptLimbsOk rx0 rx1 rx2 rx3 ry0 ry1 ry2 ry3 rz0 rz1 rz2 rz3
    rt0 rt1 rt2 rt3 (edPointDouble P) → tmpMem4 tmp R m' → wp Γ Q X (k rx0 rx1 rx2 rx3 ry0 ry1 ry2
    ry3 rz0 rz1 rz2 rz3 rt0 rt1 rt2 rt3) m') : wp Γ Q X (edPointDoubleK tmp x0 x1 x2 x3 y0 y1 y2 y3
    z0 z1 z2 z3 k) m := by
  unfold edPointDoubleK; refine stepFeSqr hSqr x0 x1 x2 x3 _ fun a0 a1 a2 a3 ha hlta => stepFeSqr
    hSqr y0 y1 y2 y3 _ fun b0 b1 b2 b3 hb hltb => stepFeSqr hSqr z0 z1 z2 z3 _ fun zz0 zz1 zz2 zz3
    hzz _ => stepFeAdd hAdd htmp _ _ _ _ _ _ _ _ (by omega) (by omega) _ fun c0 c1 c2 c3 m1 hc _
    hm1 => stepFeAdd hAdd hm1 _ _ _ _ _ _ _ _ hlta hltb _ fun h0_0 h0_1 h0_2 h0_3 m2 hh0 hlth0 hm2
    => stepFeAdd hAdd hm2 x0 x1 x2 x3 y0 y1 y2 y3 (hx ▸ hxlt) (hy ▸ hylt) _ fun xy0 xy1 xy2 xy3 m3
    hxy _ hm3 => stepFeSqr hSqr xy0 xy1 xy2 xy3 _ fun xy2_0 xy2_1 xy2_2 xy2_3 hxy2 hltxy2 =>
    stepFeSub hSub hm3 _ _ _ _ _ _ _ _ hltxy2 hlth0 _ fun e0 e1 e2 e3 m4 he hlte hm4 => stepFeSub
    hSub hm4 _ _ _ _ _ _ _ _ hltb hlta _ fun g0 g1 g2 g3 m5 hg hltg hm5 => stepFeSub hSub hm5 _ _ _
    _ _ _ _ _ hltg (by omega) _ fun f0 f1 f2 f3 m6 hf hltf hm6 => ?_
  t_wp_unfold; refine stepFeSub hSub hm6 _ _ _ _ h0_0 h0_1 h0_2 h0_3
    (by rw [show (0 : B64) = 0#64 from rfl, zero_limbs4]; exact zero_lt_p25519) hlth0 _
    fun h0 h1 h2 h3 m7 hh hlth hm7 => stepFeMul hMul hm7 e0 e1 e2 e3 f0 f1 f2 f3 _ fun rx0 rx1 rx2
    rx3 m8 hrx hltrx hm8 => stepFeMul hMul hm8 g0 g1 g2 g3 h0 h1 h2 h3 _ fun ry0 ry1 ry2 ry3 m9 hry
    hltry hm9 => stepFeMul hMul hm9 f0 f1 f2 f3 g0 g1 g2 g3 _ fun rz0 rz1 rz2 rz3 m10 hrz hltrz hm10
    => stepFeMul hMul hm10 e0 e1 e2 e3 h0 h1 h2 h3 _ fun rt0 rt1 rt2 rt3 m11 hrt hltrt hm11 => ?_
  have hhEq : LV [h0, h1, h2, h3] = feNeg (LV [h0_0, h0_1, h0_2, h0_3]) := by
    rw [hh, show (0 : B64) = 0#64 from rfl, zero_limbs4, feNeg_eq_feSub_zero]
  simp only [hrx, hry, hrz, hrt, he, hxy2, hxy, hhEq, hh0, hf, hg, hc, ha, hb, hzz, hx, hy, hz]
    at hltrx hltry hltrz hltrt
  refine hk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m11 ⟨?_, hltrx, ?_, hltry, ?_, hltrz, ?_, hltrt⟩
    hm11 <;> simp only [edPointDouble, hrx, hry, hrz, hrt, he, hxy2, hxy, hhEq, hh0, hf, hg, hc, ha,
      hb, hzz, hx, hy, hz]
private theorem bv_or_bit63 (y3 x0 : B64) (hy3 : y3.toNat < 2 ^ 63) :
    (y3 ||| ((x0 &&& 1#64) <<< (63 : Nat))).toNat = y3.toNat + 2 ^ 63 * (x0.toNat % 2) := by
  have hyb : y3[63] = false := by
    rw [BitVec.getElem_eq_testBit_toNat]; exact Nat.testBit_lt_two_pow hy3
  have hsh : ((x0 &&& 1#64) <<< (63 : Nat)).toNat = 2 ^ 63 * (x0.toNat % 2) := by
    rw [BitVec.toNat_shiftLeft, show (x0 &&& 1#64).toNat = x0.toNat % 2 from by
      rw [BitVec.toNat_and, show (1#64 : B64).toNat = 1 from rfl, Nat.and_one_is_mod],
      Nat.shiftLeft_eq, Nat.mul_comm _ (2 ^ 63)]
    have := Nat.mod_lt x0.toNat Nat.zero_lt_two
    have := pow2_64_eq_2_63; exact Nat.mod_eq_of_lt (by omega)
  have hlt := Nat.mod_lt x0.toNat Nat.zero_lt_two
  rw [← hsh]; refine bv_or_add y3 _ ?_ (by rw [hsh]; omega)
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, BitVec.getLsbD_shiftLeft]
  by_cases h63 : i < 63
  · simp only [h63, decide_true, Bool.not_true, Bool.and_false, Bool.false_and]
  · have hi63 : i = 63 := by omega
    subst hi63; simp only [BitVec.getLsbD_eq_getElem (by omega : 63 < 64), hyb, Bool.false_and]
private theorem edEncodePointK_wp {Γ rs} {Q : Post rs} {X m} {out32 : B64} {R : MPred}
    (hInv : FeInvHyp Γ) (hMul : FeMulHyp Γ) {out0 : List (B64)} (hlen : out0.length = 4) (hm :
    (array64 out32 out0 ⋆ R) m) {P : ExtPoint} (px0 px1 px2 px3 py0 py1 py2 py3 pz0 pz1 pz2 pz3 :
    B64) (hx : LV [px0, px1, px2, px3] = P.X) (hy : LV [py0, py1, py2, py3] = P.Y) (hz : LV [pz0,
    pz1, pz2, pz3] = P.Z) (k : Expr Val Cont rs) (hk : ∀ ws : List (B64), ∀ m', ws.length = 4 →
    bytes64 ws = edPointEncode P → (array64 out32 ws ⋆ R) m' → wp Γ Q X k m') : wp Γ Q X
    (edEncodePointK out32 px0 px1 px2 px3 py0 py1 py2 py3 pz0 pz1 pz2 pz3 k) m := by
  unfold edEncodePointK
  refine stepFeInv hInv ⟨out0, hlen, hm⟩ pz0 pz1 pz2 pz3 _ fun iz0 iz1 iz2 iz3 m1 hiz _ hm1 =>
    stepFeMul hMul hm1 px0 px1 px2 px3 iz0 iz1 iz2 iz3 _ fun x0 x1 x2 x3 m2 hx' _ hm2 =>
    stepFeMul hMul hm2 py0 py1 py2 py3 iz0 iz1 iz2 iz3 _ fun y0 y1 y2 y3 m3 hy' hlty hm3 => ?_
  t_wp_unfold; rcases hm3 with ⟨_, hlen1, hm1'⟩
  refine Bignum.store4K_spec hlen1 hm1' fun mf hmf => ?_
  have hy3 : y3.toNat < 2 ^ 63 := by
    have := limbsVal4_eq y0 y1 y2 y3; have := p25519_lt_pow255; have := pow2_255_eq; omega
  have hmod2 : LV [x0, x1, x2, x3] % 2 = x0.toNat % 2 := by
    rw [limbsVal4_eq]; have := pow2_64_eq_2_63; omega
  have hval : LV [y0, y1, y2, y3 ||| ((x0 &&& 1) <<< 63)] =
      feMul P.Y (feInv P.Z) + feMul P.X (feInv P.Z) % 2 * 2 ^ 255 := by
    have hxEq : LV [x0, x1, x2, x3] = feMul P.X (feInv P.Z) := by rw [hx', hx, hiz, hz]
    have hyEq : LV [y0, y1, y2, y3] = feMul P.Y (feInv P.Z) := by rw [hy', hy, hiz, hz]
    rw [limbsVal4_eq, show (1 : B64) = 1#64 from rfl, bv_or_bit63 y3 x0 hy3, ← hxEq, ← hyEq,
      limbsVal4_eq, hmod2]
    have := pow2_255_eq; omega
  exact hk [y0, y1, y2, y3 ||| ((x0 &&& 1) <<< 63)] mf rfl
    (by dsimp only [edPointEncode]; rw [← hval]; exact bytes64_4_eq_natToLEBytes _ rfl) hmf
private theorem ptLimbsOk_neutral : ptLimbsOk 0#64 0#64 0#64 0#64 1#64 0#64 0#64 0#64 1#64 0#64
    0#64 0#64 0#64 0#64 0#64 0#64 edPointNeutral := ⟨zero_limbs4, zero_lt_p25519, one_limbs4,
    one_lt_p25519, one_limbs4, one_lt_p25519, zero_limbs4, zero_lt_p25519⟩
private theorem ptLimbsOk_base : ptLimbsOk edBx0 edBx1 edBx2 edBx3 edBy0 edBy1 edBy2 edBy3 1#64
    0#64 0#64 0#64 edBt0 edBt1 edBt2 edBt3 edPointBase := ⟨by decide, edPointBase_bounds.1,
    by decide, edPointBase_bounds.2.1, one_limbs4, edPointBase_bounds.2.2.1, by decide,
    edPointBase_bounds.2.2.2⟩
private theorem bv_bit_ne_zero_iff (bit : B64) {kv rem : Nat} (h1 : 1 ≤ rem) (h256 : rem ≤ 256)
    (hbit : bit.toNat = kv / 2 ^ (b64 (rem - 1)).toNat % 2) : (bit != 0) = true ↔ (kv / 2 ^ (rem -
    1)) % 2 = 1 := by
  rw [bv64_ofNat_toNat (by omega)] at hbit; constructor
  · intro h; have hn0 : bit.toNat ≠ 0 :=
      fun h0 => (bne_iff_ne.mp h) (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
    have hlt := Nat.mod_lt (kv / 2 ^ (rem - 1)) Nat.zero_lt_two; omega
  · intro h1b; rw [bne_iff_ne]; intro h0
    rw [h0, show (0 : B64).toNat = 0 from rfl] at hbit; omega
private theorem rem_sub_one_eq {rem : Nat} (h1 : 1 ≤ rem) (h256 : rem ≤ 256) :
    (b64 rem - 1#64 : B64) = b64 (rem - 1) := by
  apply BitVec.eq_of_toNat_eq
  have hle : (1#64 : B64) ≤ b64 rem := by
    rw [BitVec.le_def, show (1#64 : B64).toNat = 1 from rfl, bv64_ofNat_toNat (by omega)]; exact h1
  rw [BitVec.toNat_sub_of_le hle, bv64_ofNat_toNat (by omega),
    show (1#64 : B64).toNat = 1 from rfl, bv64_ofNat_toNat (by omega)]
private theorem condSubLK_spec {Γ rs} {Q : Post rs} {X m} (x0 x1 x2 x3 : B64) (k : K4 rs) (hk : ∀
    r0 r1 r2 r3 : B64, LV [r0, r1, r2, r3] = (if LV [x0, x1, x2, x3] < edL then LV [x0, x1, x2, x3]
    else LV [x0, x1, x2, x3] - edL) → wp Γ Q X (k r0 r1 r2 r3) m) : wp Γ Q X (condSubLK x0 x1 x2 x3
    k) m := by
  unfold condSubLK
  refine wp_subb _ _ _ _ fun d0 w0 hd0 => wp_subb _ _ _ _ fun d1 w1 hd1 => wp_subb _ _ _ _
    fun d2 w2 hd2 => wp_subb _ _ _ _ fun d3 w3 hd3 => select4K_spec w3 x0 x1 x2 x3 d0 d1 d2 d3 _ ?_
  have hsubEq : LV [d0, d1, d2, d3] + edL = LV [x0, x1, x2, x3] + w3.toNat * 2 ^ 256 := by
    rw [← edL_limbs]; dsimp only [Arg.val] at hd0 hd1 hd2 hd3
    simp only [Bool.toNat_false, Nat.add_zero] at hd0; simp only [limbsVal4_eq]
    have := pow2_256_eq; omega
  by_cases hw : w3 = true
  · simp only [hw, ↓reduceIte]; refine hk x0 x1 x2 x3 ?_
    have hlt : LV [x0, x1, x2, x3] < edL := by
      have : w3.toNat = 1 := (by rw [hw]; rfl); have := limbsVal4_lt_pow256 d0 d1 d2 d3; omega
    simp only [hlt, ↓reduceIte]
  · have hwf : w3 = false := Bool.eq_false_iff.mpr hw
    simp only [hwf, Bool.false_eq_true, ↓reduceIte]; refine hk d0 d1 d2 d3 ?_
    have : w3.toNat = 0 := (by rw [hwf]; rfl); have hnlt : ¬ (LV [x0, x1, x2, x3] < edL) := by omega
    simp only [hnlt, ↓reduceIte]; omega
private theorem bv_or_60_4 (a b : B64) :
    ((a >>> 60) ||| (b <<< 4)).toNat = a.toNat / 2 ^ 60 + 16 * (b.toNat % 2 ^ 60) := by
  have hlt2 : b.toNat * 2 ^ 4 % 2 ^ 64 = 16 * (b.toNat % 2 ^ 60) := by
    have := pow2_64_eq_16_60
    rw [this, Nat.mul_comm b.toNat (2 ^ 4), Nat.mul_mod_mul_left]
  have ha := a.isLt; have h0 := bv_or_add (a >>> 60) (b <<< 4) (by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_zero]
    by_cases h4 : i < 4
    · simp only [h4, decide_true, Bool.not_true, Bool.and_false, Bool.false_and]
    · simp only [BitVec.getLsbD_of_ge a (60 + i) (by omega), Bool.false_and])
    (by rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq, hlt2]; omega)
  rwa [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, hlt2] at h0
private theorem shr252To3K_spec {Γ rs} {Q : Post rs} {X m} (w0 w1 w2 w3 w4 w5 w6 : B64) (hw6 :
    w6.toNat < 2 ^ 60) (k : B64 → B64 → B64 → Expr Val Cont rs) (hk : ∀ r0 r1 r2 : B64, LV [r0, r1,
    r2] = LV [w0, w1, w2, w3, w4, w5, w6] / 2 ^ 252 → wp Γ Q X (k r0 r1 r2) m) : wp Γ Q X
    (shr252To3K w3 w4 w5 w6 k) m := by
  unfold shr252To3K; t_wp_unfold; refine hk _ _ _ ?_; simp only [limbsVal, Nat.mul_zero,
    Nat.add_zero]; rw [bv_or_60_4 w3 w4, bv_or_60_4 w4 w5, bv_or_60_4 w5 w6, Nat.mod_eq_of_lt hw6]
  have hp60 := pow2_64_eq_16_60; change (2 : Nat) ^ 64 = 16 * 2 ^ 60 at hp60
  have hp252 := pow2_252_eq; have := w0.isLt; have := w1.isLt; have := w2.isLt
  have := Nat.mod_add_div w3.toNat (2 ^ 60); have := Nat.mod_add_div w4.toNat (2 ^ 60)
  have := Nat.mod_add_div w5.toNat (2 ^ 60); have := Nat.mod_lt w3.toNat (Nat.two_pow_pos 60); omega
private theorem mulRow3_eq {C a0 a1 a2 : Nat} {u0 u1 u2 u3 u4 v1 v2 v3 v4 v5 w2 w3 w4 w5 w6 : B64}
    (hu : LV [u0, u1, u2, u3, u4] = C * a0) (hv : LV [v1, v2, v3, v4, v5] = C * a1 + LV [u1, u2,
    u3, u4]) (hw : LV [w2, w3, w4, w5, w6] = C * a2 + LV [v2, v3, v4, v5]) : LV [u0, v1, w2, w3,
    w4, w5, w6] = C * (a0 + 2 ^ 64 * (a1 + 2 ^ 64 * a2)) := by
  have h1 : LV [u0, v1, v2, v3, v4, v5] = LV [u0, u1, u2, u3, u4] + 2 ^ 64 * (C * a1) :=
    (by simp only [limbsVal] at hv ⊢; omega)
  have h2 : LV [u0, v1, w2, w3, w4, w5, w6] = LV [u0, v1, v2, v3, v4, v5] + 2 ^ 128 * (C * a2) :=
    (by simp only [limbsVal] at hw ⊢; omega)
  rw [h2, h1, hu, (p2e 64 64 128).symm]
  simp only [Nat.mul_add, Nat.mul_left_comm, Nat.mul_assoc, Nat.add_assoc]
private theorem limbsVal6_lt (a b c d e f : B64) : LV [a, b, c, d, e, f] < 2 ^ 384 := by
  have hs : LV [a, b, c, d, e, f] = LV [a, b, c, d] + 2 ^ 256 * (e.toNat + 2 ^ 64 * f.toNat) := by
    simp only [limbsVal]; omega
  have := limbsVal4_lt_pow256 a b c d; have := e.isLt; have := f.isLt; have : (2 : Nat) ^ 256 * (2
    ^ 64 * 2 ^ 64) = 2 ^ 384 := (by rw [p2e 64 64 128, p2e 256 128 384]) ; rw [hs] ; omega
private theorem limbsVal8_lt (a b c d e f g h : B64) : LV [a, b, c, d, e, f, g, h] < 2 ^ 512 := by
  have hs : LV [a, b, c, d, e, f, g, h] = LV [a, b, c, d] + 2 ^ 256 * LV [e, f, g, h] := by
    simp only [limbsVal]; omega
  have := limbsVal4_lt_pow256 a b c d; have hb := limbsVal4_lt_pow256 e f g h
  have := Nat.mul_le_mul_left (2 ^ 256) (by exact hb : LV [e, f, g, h] + 1 ≤ 2 ^ 256)
  rw [Nat.mul_add, Nat.mul_one, p2e 256 256 512] at this; omega
private theorem edScalarReduce8K_wp {Γ rs} {Q : Post rs} {X m} (x0 x1 x2 x3 x4 x5 x6 x7 : B64) (k :
    K4 rs) : (∀ z0 z1 z2 z3 : B64, LV [z0, z1, z2, z3] = LV [x0, x1, x2, x3, x4, x5, x6, x7] % edL
    → wp Γ Q X (k z0 z1 z2 z3) m) → wp Γ Q X (edScalarReduce8K x0 x1 x2 x3 x4 x5 x6 x7 k) m := by
  intro hk; unfold edScalarReduce8K; refine const4K_spec _ _ _ _ _ (mulRow0K_spec edR0 edR1 edR2
    edR3 x6 _ fun p0 p1 p2 p3 p4 hp => mulRowAccK_spec edR0 edR1 edR2 edR3 x7 p1 p2 p3 p4 _ fun q1
    q2 q3 q4 q5 hq => add4K_spec x0 x1 x2 x3 p0 q1 q2 q3 _ fun r1_0 r1_1 r1_2 r1_3 c3 hc3 =>
    wp_addc _ _ _ _ fun r1_4 c4 hc4 => wp_addc _ _ _ _ fun r1_5 c5 hc5 => ?_)
  t_wp_unfold; dsimp only [Arg.val] at hp hq hc3 hc4 hc5 ⊢
  rw [edR_limbs] at hp hq
  let Xv := LV [x0, x1, x2, x3, x4, x5, x6, x7]; let r1 := Xv % 2 ^ 384 + (Xv / 2 ^ 384) * edR384
  have hxLt : Xv < 2 ^ 512 := limbsVal8_lt x0 x1 x2 x3 x4 x5 x6 x7; have hr1Lt : r1 < 2 ^ 385 := by
    have hhi : Xv / 2 ^ 384 < 2 ^ 128 := Nat.div_lt_of_lt_mul (p2e 384 128 512 ▸ hxLt)
    have hsum : r1 < (2 ^ 134 + 2 ^ 128) * 2 ^ 250 := by
      rw [Nat.add_mul, p2e 134 250 384]
      exact Nat.add_lt_add (Nat.mod_lt _ (Nat.two_pow_pos 384)) (Nat.lt_of_le_of_lt
        (Nat.mul_le_mul (Nat.le_pred_of_lt hhi) (Nat.le_of_lt (by decide : edR384 < 2 ^ 250)))
        (Nat.mul_lt_mul_of_pos_right (Nat.pred_lt (Nat.ne_of_gt (Nat.two_pow_pos 128)))
          (Nat.two_pow_pos 250)))
    rw [← p2e 135 250 385]; exact Nat.lt_of_lt_of_le hsum (Nat.mul_le_mul_right _ (by decide))
  let r1_6Bv : B64 := if c5 = true then 1#64 else 0#64
  have hr1_6ToNat : r1_6Bv.toNat = c5.toNat := (by cases c5 <;> rfl)
  have hpx : LV [p0, q1, q2, q3, q4, q5] = edR384 * (x6.toNat + 2 ^ 64 * x7.toNat) := by
    have h1 : LV [p0, q1, q2, q3, q4, q5] = LV [p0, p1, p2, p3, p4] +
        2 ^ 64 * (edR384 * x7.toNat) := (by simp only [limbsVal] at hq ⊢; omega)
    rw [h1, hp, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (2 ^ 64) edR384, Nat.mul_assoc]
  have hr1Limbs : LV [r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6Bv] = r1 := by
    have hsp : LV [x0, x1, x2, x3, x4, x5] + 2 ^ 384 * (x6.toNat + 2 ^ 64 * x7.toNat) = Xv := by
      simp only [Xv, limbsVal]; omega
    have hloLt := limbsVal6_lt x0 x1 x2 x3 x4 x5; have hpos := Nat.two_pow_pos 384
    have hloX : Xv % 2 ^ 384 = LV [x0, x1, x2, x3, x4, x5] := by
      generalize (2 : Nat) ^ 384 = M at hsp hloLt ⊢
      rw [← hsp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hloLt]
    have hhiX : Xv / 2 ^ 384 = x6.toNat + 2 ^ 64 * x7.toNat := by
      generalize (2 : Nat) ^ 384 = M at hsp hloLt hpos ⊢
      rw [← hsp, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hloLt, Nat.zero_add]
    have hr1Add : LV [r1_0, r1_1, r1_2, r1_3, r1_4, r1_5, r1_6Bv] =
        LV [x0, x1, x2, x3, x4, x5] + LV [p0, q1, q2, q3, q4, q5] := by
      simp only [limbsVal] at hc3 ⊢; rw [hr1_6ToNat]; omega
    rw [hr1Add, hpx, ← hloX, ← hhiX, Nat.mul_comm]
  refine shr252To3K_spec r1_0 r1_1 r1_2 r1_3 r1_4 r1_5 r1_6Bv
    (by rw [hr1_6ToNat]; exact Nat.lt_trans (Bool.toNat_lt c5) (by decide : 2 < 2 ^ 60))
    _ fun a0 a1 a2 ha => ?_
  have haEq : LV [a0, a1, a2] = r1 / 2 ^ 252 := by rw [ha, hr1Limbs]
  have haLt : LV [a0, a1, a2] < 2 ^ 133 := haEq ▸ Nat.div_lt_of_lt_mul (p2e 252 133 385 ▸ hr1Lt)
  refine const4K_spec _ _ _ _ _ (mulRow0K_spec edMu0 edMu1 edMu2 edMu3 a0 _ fun u0 u1 u2 u3 u4 hu =>
    mulRowAccK_spec edMu0 edMu1 edMu2 edMu3 a1 u1 u2 u3 u4 _ fun v1 v2 v3 v4 v5 hv =>
    mulRowAccK_spec edMu0 edMu1 edMu2 edMu3 a2 v2 v3 v4 v5 _ fun w2 w3 w4 w5 w6 hw => ?_)
  rw [edMu_limbs] at hu hv hw
  have hprodMu : LV [u0, v1, w2, w3, w4, w5, w6] = LV [a0, a1, a2] * edMu504 := by
    rw [mulRow3_eq hu hv hw, Nat.mul_comm]; simp only [limbsVal, Nat.mul_zero, Nat.add_zero]
  have hw6Lt : w6.toNat < 2 ^ 60 := by
    have hmul1 := Nat.mul_lt_mul_of_le_of_lt (Nat.le_of_lt (Nat.lt_trans haLt (by decide) :
      LV [a0, a1, a2] < 2 ^ 128 * 2 ^ 60)) (by decide : edMu504 < 2 ^ 256)
      (Nat.mul_pos (Nat.two_pow_pos 128) (Nat.two_pow_pos 60))
    rw [show (2 : Nat) ^ 128 * 2 ^ 60 * 2 ^ 256 = (2 ^ 256 * 2 ^ 128) * 2 ^ 60 from by
        rw [Nat.mul_right_comm, Nat.mul_comm (2 ^ 128)],
      p2e 256 128 384] at hmul1
    have hle : 2 ^ 384 * w6.toNat ≤ LV [u0, v1, w2, w3, w4, w5, w6] := by
      simp only [limbsVal]; omega
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt (by rwa [hprodMu] at hle) hmul1)
  refine shr252To3K_spec u0 v1 w2 w3 w4 w5 w6 hw6Lt _ fun k0 k1 k2 hkv => const4K_spec _ _ _ _ _
    (mulRow0K_spec edL0 edL1 edL2 edL3 k0 _ fun ql0 t1 t2 t3 t4 ht => mulRowAccK_spec edL0 edL1
    edL2 edL3 k1 t1 t2 t3 t4 _ fun ql1 s2 s3 s4 s5 hs => mulRowAccK_spec edL0 edL1 edL2 edL3 k2 s2
    s3 s4 s5 _ fun ql2 ql3 y4 y5 y6 hy => sub4K_spec r1_0 r1_1 r1_2 r1_3 ql0 ql1 ql2 ql3 _ fun d0
    d1 d2 d3 _w hd => ?_)
  have hqEq : LV [k0, k1, k2] = ((r1 / 2 ^ 252) * edMu504) / 2 ^ 252 := by rw [hkv, hprodMu, haEq]
  rw [edL_limbs] at ht hs hy
  have hprodL : LV [ql0, ql1, ql2, ql3, y4, y5, y6] = LV [k0, k1, k2] * edL := by
    rw [mulRow3_eq ht hs hy, Nat.mul_comm]; simp only [limbsVal, Nat.mul_zero, Nat.add_zero]
  have hbar := barrett_reduce_L_eq Xv hxLt
  have hdStep : LV [d0, d1, d2, d3] = edBarrettStep Xv := by
    have hqle : LV [k0, k1, k2] * edL ≤ r1 := Nat.le_of_mul_le_mul_right (calc
      (LV [k0, k1, k2] * edL) * 2 ^ 252 = (LV [k0, k1, k2] * 2 ^ 252) * edL :=
        Nat.mul_right_comm _ _ _
      _ ≤ ((r1 / 2 ^ 252) * edMu504) * edL :=
          Nat.mul_le_mul_right _ (hqEq ▸ Nat.div_mul_le_self _ _)
      _ = (r1 / 2 ^ 252) * (edMu504 * edL) := Nat.mul_assoc _ _ _
      _ ≤ (r1 / 2 ^ 252) * (2 ^ 252 * 2 ^ 252) :=
          Nat.mul_le_mul_left _ (by decide : edMu504 * edL ≤ 2 ^ 252 * 2 ^ 252)
      _ ≤ r1 * 2 ^ 252 := by
          rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _))
      (Nat.two_pow_pos 252)
    have hr1Sp : LV [r1_0, r1_1, r1_2, r1_3] + 2 ^ 256 * LV [r1_4, r1_5, r1_6Bv] = r1 := by
      rw [← hr1Limbs]; simp only [limbsVal]; omega
    have hqlSp : LV [ql0, ql1, ql2, ql3] + 2 ^ 256 * LV [y4, y5, y6] = LV [k0, k1, k2] * edL := by
      rw [← hprodL]; simp only [limbsVal]; omega
    have hsubEq : LV [d0, d1, d2, d3] + LV [ql0, ql1, ql2, ql3] =
        LV [r1_0, r1_1, r1_2, r1_3] + _w.toNat * 2 ^ 256 := hd
    have hsub : (LV [d0, d1, d2, d3] : Int) - edBarrettStep Xv = ((_w.toNat : Int) +
        (LV [y4, y5, y6] : Int) - (LV [r1_4, r1_5, r1_6Bv] : Int)) * 2 ^ 256 := by
      dsimp only [edBarrettStep]; rw [← hqEq]; omega
    have hcong : (LV [d0, d1, d2, d3] : Int) % 2 ^ 256 = (edBarrettStep Xv : Int) % 2 ^ 256 :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd
        ⟨_, by rw [hsub, Int.mul_comm]⟩)
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _)
        (by exact_mod_cast limbsVal4_lt_pow256 d0 d1 d2 d3),
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hbar.2.1)] at hcong
    exact_mod_cast hcong
  refine condSubLK_spec d0 d1 d2 d3 _ fun y0 y1 y2 y3 hy =>
    condSubLK_spec y0 y1 y2 y3 _ fun z0 z1 z2 z3 hz => hk z0 z1 z2 z3 ?_
  have hsw : ∀ a L : Nat, (if a < L then a else a - L) = (if a ≥ L then a - L else a) :=
    fun a L => by
      by_cases h : a < L
      · simp only [h, ↓reduceIte, Nat.not_le_of_gt h]
      · simp only [h, ↓reduceIte, Nat.le_of_not_gt h]
  rw [hz, hy, hdStep, hsw, hsw]; exact barrett_condSub2_eq Xv hxLt
public theorem ed25519ScalarmultBaseRaw_wp (hSqr : FeSqrHyp ed25519CoreEnv) (hMul : FeMulHyp
    ed25519CoreEnv) (hAdd : FeAddHyp ed25519CoreEnv) (hSub : FeSubHyp ed25519CoreEnv) (hInv :
    FeInvHyp ed25519CoreEnv) : ∀ args m Q X, ed25519ScalarmultBaseRawSpec args m Q X → Func.spec
    ed25519CoreEnv ed25519ScalarmultBaseRawProg args m Q X := by
  rintro ⟨out32, k0, k1, k2, k3, ⟨⟩⟩ m Q X ⟨out0, R, houtLen, hm, hQ⟩
  unfold Func.spec ed25519ScalarmultBaseRawProg; dsimp only [Func.wp]; let kv := LV [k0, k1, k2, k3]
  refine wp_loop_break_group (BrkPost := fun (fx0, fx1, fx2, fx3, fy0, fy1, fy2, fy3, fz0, fz1,
    fz2, fz3, _, _, _, _, ()) mf => LV [fx0, fx1, fx2, fx3] = (edScalarmultBase kv).X ∧
    (edScalarmultBase kv).X < p25519 ∧ LV [fy0, fy1, fy2, fy3] = (edScalarmultBase kv).Y ∧
    (edScalarmultBase kv).Y < p25519 ∧ LV [fz0, fz1, fz2, fz3] = (edScalarmultBase kv).Z ∧
    (edScalarmultBase kv).Z < p25519 ∧ tmpMem4 out32 R mf) (Inv := fun rem (qx0, qx1, qx2, qx3,
    qy0, qy1, qy2, qy3, qz0, qz1, qz2, qz3, qt0, qt1, qt2, qt3, remBv, ()) mi => ∃ curQ : ExtPoint,
    remBv = b64 rem ∧ 1 ≤ rem ∧ rem ≤ 256 ∧ pointBounds curQ ∧ ptLimbsOk qx0 qx1 qx2 qx3 qy0 qy1
    qy2 qy3 qz0 qz1 qz2 qz3 qt0 qt1 qt2 qt3 curQ ∧ edScalarmultAux rem kv edPointBase curQ =
    edScalarmultBase kv ∧ tmpMem4 out32 R mi) ?_ ?_ ?_
  · rintro B ⟨fx0, fx1, fx2, fx3, fy0, fy1, fy2, fy3, fz0, fz1, fz2, fz3, _, _, _, _, ⟨⟩⟩
      mf ⟨hx, _, hy, _, hz, _, ⟨outF, houtF, hmf⟩⟩
    t_wp_unfold; refine edEncodePointK_wp hInv hMul houtF hmf fx0 fx1 fx2 fx3 fy0 fy1 fy2 fy3
      fz0 fz1 fz2 fz3 hx hy hz _ fun ws mf' hws hbytes hmf' => wp_ret _ ▸ hQ ws mf' hws hbytes hmf'
  · rintro B L rem ⟨qx0, qx1, qx2, qx3, qy0, qy1, qy2, qy3, qz0, qz1, qz2, qz3, qt0, qt1, qt2, qt3,
      remBv, ⟨⟩⟩ mi hB hL ⟨curQ, rfl, h1, h256, hqb, hptQ, haux, htmp⟩
    t_wp_unfold; refine edPointDoubleK_wp hSqr hMul hAdd hSub htmp qx0 qx1 qx2 qx3 qy0 qy1 qy2 qy3
      qz0 qz1 qz2 qz3 hptQ.1 hptQ.2.1 hptQ.2.2.1 hptQ.2.2.2.1 hptQ.2.2.2.2.1 hptQ.2.2.2.2.2.1 _ fun
      q2x0 q2x1 q2x2 q2x3 q2y0 q2y1 q2y2 q2y3 q2z0 q2z1 q2z2 q2z3 q2t0 q2t1 q2t2 q2t3 m1 hpt2 htmp1
      => const4K_spec _ _ _ _ _ (const4K_spec _ _ _ _ _ (const4K_spec _ _ _ _ _ (const4K_spec _ _ _
      _ _ (edPointAddK_wp hMul hAdd hSub htmp1 q2x0 q2x1 q2x2 q2x3 q2y0 q2y1 q2y2 q2y3 q2z0 q2z1
      q2z2 q2z3 q2t0 q2t1 q2t2 q2t3 edBx0 edBx1 edBx2 edBx3 edBy0 edBy1 edBy2 edBy3 1#64 0#64 0#64
      0#64 edBt0 edBt1 edBt2 edBt3 hpt2 ptLimbsOk_base _ fun qpx0 qpx1 qpx2 qpx3 qpy0 qpy1 qpy2
      qpy3 qpz0 qpz1 qpz2 qpz3 qpt0 qpt1 qpt2 qpt3 m2 hptp htmp2 => ?_))))
    rw [show (b64 rem - 1 : B64) = b64 (rem - 1) from rem_sub_one_eq h1 h256]
    refine X25519.extractBit4K_spec k0 k1 k2 k3 (b64 (rem - 1))
      (by rw [bv64_ofNat_toNat (by omega)]; omega) _ fun bit ⟨hbit, _⟩ => ?_
    t_wp_unfold; refine select4K_vars _ qpx0 qpx1 qpx2 qpx3 q2x0 q2x1 q2x2 q2x3 _ fun nx0 nx1 nx2
      nx3 hnx0 hnx1 hnx2 hnx3 => select4K_vars _ qpy0 qpy1 qpy2 qpy3 q2y0 q2y1 q2y2 q2y3 _ fun ny0
      ny1 ny2 ny3 hny0 hny1 hny2 hny3 => select4K_vars _ qpz0 qpz1 qpz2 qpz3 q2z0 q2z1 q2z2 q2z3 _
      fun nz0 nz1 nz2 nz3 hnz0 hnz1 hnz2 hnz3 => select4K_vars _ qpt0 qpt1 qpt2 qpt3 q2t0 q2t1 q2t2
      q2t3 _ fun nt0 nt1 nt2 nt3 hnt0 hnt1 hnt2 hnt3 => ?_
    have hbitIff := bv_bit_ne_zero_iff bit (kv := kv) h1 h256 hbit; let takeAdd := (bit != 0)
    let nextQ := if takeAdd = true then edPointAdd (edPointDouble curQ) edPointBase
      else edPointDouble curQ
    have hnextEq : nextQ = if (kv / 2 ^ (rem - 1)) % 2 = 1
        then edPointAdd (edPointDouble curQ) edPointBase else edPointDouble curQ := by
      dsimp only [nextQ]
      by_cases hb : takeAdd = true
      · simp only [hb, ↓reduceIte, hbitIff.mp hb]
      · simp only [hb, Bool.false_eq_true, ↓reduceIte,
          show ¬ ((kv / 2 ^ (rem - 1)) % 2 = 1) from fun h => hb (hbitIff.mpr h)]
    have hptNext : ptLimbsOk nx0 nx1 nx2 nx3 ny0 ny1 ny2 ny3 nz0 nz1 nz2 nz3 nt0 nt1 nt2 nt3
        nextQ := by
      rw [hnx0, hnx1, hnx2, hnx3, hny0, hny1, hny2, hny3, hnz0, hnz1, hnz2, hnz3, hnt0, hnt1, hnt2,
        hnt3]
      cases hta : (bit != 0)
      · simp only [takeAdd, nextQ, hta, Bool.false_eq_true, ↓reduceIte, hpt2]
      · simp only [takeAdd, nextQ, hta, ↓reduceIte, hptp]
    have hnextB : pointBounds nextQ := by
      dsimp only [nextQ]; cases hta : (bit != 0)
      · simp only [takeAdd, hta, Bool.false_eq_true, ↓reduceIte, edPointDouble_bounds]
      · simp only [takeAdd, hta, ↓reduceIte, edPointAdd_bounds]
    obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
    have hauxStep : edScalarmultAux (rem - 1) kv edPointBase nextQ = edScalarmultBase kv := by
      have hne' : nextQ = if kv / 2 ^ r' % 2 = 1 then edPointAdd (edPointDouble curQ) edPointBase
          else edPointDouble curQ := by rw [hr', Nat.succ_sub_one] at hnextEq; exact hnextEq
      rw [← haux, hr', edScalarmultAux, Nat.succ_sub_one, hne']
    t_wp_unfold; refine ⟨fun hne => ?_, fun heq => ?_⟩
    · have : rem - 1 ≠ 0 := fun h0 => hne (by rw [h0]; rfl)
      exact hL (rem - 1) _ m2 (by omega)
        ⟨nextQ, rfl, by omega, by omega, hnextB, hptNext, hauxStep, htmp2⟩
    · have h0 : rem - 1 = 0 := by
        have h := congrArg BitVec.toNat heq
        rwa [bv64_ofNat_toNat (by omega), show (0 : B64).toNat = 0 from rfl] at h
      rw [h0, edScalarmultAux] at hauxStep; rcases hptNext with ⟨hx, hxlt, hy, hylt, hz, hzlt, _, _⟩
      exact hB _ m2 ⟨hauxStep ▸ hx, hauxStep ▸ hxlt, hauxStep ▸ hy, hauxStep ▸ hylt,
        hauxStep ▸ hz, hauxStep ▸ hzlt, htmp2⟩
  · intro B L hB hL; t_wp_unfold; refine hL 256 _ m ⟨edPointNeutral, rfl,
      Nat.succ_le_succ (Nat.zero_le 255), Nat.le_refl _,
      ⟨zero_lt_p25519, one_lt_p25519, one_lt_p25519, zero_lt_p25519⟩,
      ptLimbsOk_neutral, rfl, ⟨out0, houtLen, hm⟩⟩
public theorem ed25519DerivePubkey_wp : ∀ args m Q X, ed25519DerivePubkeySpec args m Q X →
    Func.spec ed25519CoreEnv ed25519DerivePubkeyProg args m Q X := by
  rintro ⟨out32, ph, ⟨⟩⟩ m Q X ⟨hs, out0, R, hhs, hout, hm, ⟨_, Rh, hhm⟩, hQ⟩
  unfold Func.spec ed25519DerivePubkeyProg; dsimp only [Func.wp]
  obtain ⟨s0, s1, s2, s3, rfl⟩ := X25519.list4_bv_eq hhs
  refine Bignum.load4K_spec s0 s1 s2 s3 hhm (X25519.clampScalar4K_spec s0 s1 s2 s3 _ fun k0 k1 k2
    k3 hclamp => wp_call_of_spec _ _ (⟨out0, R, hout, hm, fun rs m' hrs hbytes hm' => ?_⟩ :
    ed25519CoreEnv "ed25519_scalarmult_base_raw" i64_5 [] (out32, k0, k1, k2, k3, ()) m _ X))
  rw [clampScalarNat_eq_x25519] at hclamp
  exact hQ rs m' hrs (by rw [hbytes, hclamp, edDerivePubkeySpec, leBytesToNat_bytes64]) hm'
public theorem ed25519ScalarReduce_wp : ∀ args m Q X, ed25519ScalarReduceSpec args m Q X →
    Func.spec ed25519CoreEnv ed25519ScalarReduceProg args m Q X := by
  rintro ⟨out32, pin64, ⟨⟩⟩ m Q X ⟨ins, out0, R, hins, hout, hm, ⟨R2, hm2⟩, hQ⟩
  unfold Func.spec ed25519ScalarReduceProg; dsimp only [Func.wp]
  obtain ⟨xsLo, xsHi, hloL, hhiL, hcat, hsp⟩ := array64_split_4_4 pin64 ins hins; rw [hsp] at hm2
  obtain ⟨x0, x1, x2, x3, hxlo⟩ := X25519.list4_bv_eq hloL
  obtain ⟨x4, x5, x6, x7, hxhi⟩ := X25519.list4_bv_eq hhiL; subst hxlo hxhi
  refine Bignum.load4K_spec x0 x1 x2 x3 (R := array64 (pin64 + 32#64) [x4, x5, x6, x7] ⋆ R2)
    (by rw [← sep_assoc]; exact hm2) ?_; t_wp_unfold
  refine Bignum.load4K_spec x4 x5 x6 x7 (R := array64 pin64 [x0, x1, x2, x3] ⋆ R2)
    (by rw [show (32#64 : B64) = 32 from rfl] at hm2; rw [← sep_lc2]; exact hm2)
    (edScalarReduce8K_wp x0 x1 x2 x3 x4 x5 x6 x7 _ fun r0 r1 r2 r3 hr => Bignum.store4K_spec hout
      hm fun mf hmf => ?_)
  rw [wp_ret]; refine hQ [r0, r1, r2, r3] mf rfl ?_ hmf
  rw [bytes64_4_eq_natToLEBytes _ rfl, hr, hcat]; change natToLEBytes 32 (LV [x0, x1, x2, x3, x4,
    x5, x6, x7] % edL) = edScalarReduceBytes (bytes64 ([x0, x1, x2, x3] ++ [x4, x5, x6, x7]))
  dsimp only [edScalarReduceBytes, edScalarReduce]; rw [leBytesToNat_bytes64]
  simp only [List.cons_append, List.nil_append]
private theorem bv64_ofNat_eq_iff {n k : Nat} (hn : n ≤ Native.maxNativeArenaBytes)
    (hk : k < 2 ^ 64) : b64 n = b64 k ↔ n = k :=
  ⟨fun h => by
    have h2 := congrArg BitVec.toNat h
    rwa [bv64_ofNat_toNat (Nat.lt_of_le_of_lt hn maxNativeArenaBytes_lt64),
      bv64_ofNat_toNat hk] at h2, (· ▸ rfl)⟩
private theorem wrap2BufCheckK_wp {Γ : Env} (req0 reqOut : Nat) (callee : Sym) (hreq0 : req0 < 2 ^
    64) (hreqOut : reqOut < 2 ^ 64) {outFn : Bytes → Bytes → Bytes} (hcall : ∀ (p0 p1 pout : B64)
    (in0Bs in1Bs out0Bs : Bytes) (R : MPred) (m : Mem 64) (Q : Post []) (X : XPost), in0Bs.length =
    req0 → out0Bs.length = reqOut → (EA(in0Bs, p0) ⋆ EA(in1Bs, p1) ⋆ EA(out0Bs, pout) ⋆ R) m → (∀
    m', (EA(outFn in0Bs in1Bs, pout) ⋆ EA(in0Bs, p0) ⋆ EA(in1Bs, p1) ⋆ R) m' → (outFn in0Bs
    in1Bs).length = out0Bs.length → Q () m') → Γ callee [i64, i64] [] (pout, p0, ()) m Q X) : ∀
    args m Q X, bytes6EnvSpec req0 reqOut none (fun _ _ => True) outFn args m Q X → Func.spec Γ
    (wrap2BufCheckK req0 reqOut callee) args m Q X := by
  rintro ⟨p0, l0, p1, l1, pout, lout, ⟨⟩⟩ m Q X
    ⟨in0Bs, in1Bs, out0Bs, R, hn0, hn1, hnout, _, hm, hl0, hl1, hlout, hQ⟩
  subst hl0 hl1 hlout; unfold Func.spec wrap2BufCheckK; dsimp only [Func.wp]; t_wp_unfold
  have hc0 := bv64_ofNat_eq_iff hn0 hreq0; have hcOut := bv64_ofNat_eq_iff hnout hreqOut
  have hfail : ¬ (in0Bs.length = req0 ∧ out0Bs.length = reqOut) → Q (0#64, ()) m := fun hne =>
    hQ 0#64 out0Bs m rfl (Or.inl rfl) ⟨fun h => False.elim (zero_ne_one_bv64 h),
      fun ⟨h0, hO, _⟩ => False.elim (hne ⟨h0, hO⟩)⟩ (fun h => False.elim (zero_ne_one_bv64 h))
    (fun _ => rfl) (by sep_ac hm)
  refine ⟨fun h0t => ⟨fun hOt => ?_, fun hOf => hfail fun h => hOf (hcOut.mpr h.2)⟩,
    fun h0f => hfail fun h => h0f (hc0.mpr h.1)⟩
  refine wp_call_of_spec _ _ (hcall p0 p1 pout in0Bs in1Bs out0Bs R m _ X (hc0.mp h0t)
    (hcOut.mp hOt) hm fun m' hm' hlenEq => ?_)
  rw [wp_ret]; exact hQ 1#64 (outFn in0Bs in1Bs) m' hlenEq (Or.inr rfl)
    ⟨fun _ => ⟨hc0.mp h0t, hcOut.mp hOt, trivial⟩, fun _ => rfl⟩ (fun _ => rfl)
    (fun h => False.elim (one_ne_zero_bv64 h)) hm'
public theorem ed25519DerivePubkeyBytes_wp : ∀ args m Q X, ed25519DerivePubkeyBytesSpec args m Q X
    → Func.spec ed25519CoreEnv ed25519DerivePubkeyBytesProg args m Q X := by
  refine wrap2BufCheckK_wp 32 32 "ed25519_derive_pubkey" nat_lt64_32 nat_lt64_32 ?_
  intro p0 p1 pout in0Bs in1Bs out0Bs R m Q X h0 hOut hm hQ
  obtain ⟨hs, hhsLen, _, hhsB, hhsAt⟩ := bytes32_4words_of_At (p := p0) h0
  obtain ⟨out0, houtLen, _, _, houtAt⟩ := bytes32_4words_of_At (p := pout) hOut; rw [houtAt] at hm
  refine ⟨hs, out0, EA(in0Bs, p0) ⋆ EA(in1Bs, p1) ⋆ R, hhsLen, houtLen, by sep_ac hm,
    ⟨hhsLen, array64 pout out0 ⋆ EA(in1Bs, p1) ⋆ R, by rw [← hhsAt]; sep_ac hm⟩,
    fun rs m' hrs hres hm' => ?_⟩
  rw [array64_eq_bytes_pred pout rs (mul8_le64_4 hrs), hres, hhsB] at hm'
  exact hQ m' (by sep_ac hm')
    (by dsimp only [edDerivePubkeySpec, edPointEncode]; rw [natToLEBytes_length, hOut])
public theorem ed25519ScalarReduceBytes_wp : ∀ args m Q X, ed25519ScalarReduceBytesSpec args m Q X
    → Func.spec ed25519CoreEnv ed25519ScalarReduceBytesProg args m Q X := by
  refine wrap2BufCheckK_wp 64 32 "ed25519_scalar_reduce" nat_lt64_64 nat_lt64_32 ?_
  intro p0 p1 pout in0Bs in1Bs out0Bs R m Q X h0 hOut hm hQ
  obtain ⟨ins, hinsLen, hinsB⟩ := bytes_to_words64 8 in0Bs h0
  have hinsAt : EA(in0Bs, p0) = array64 p0 ins := by
    rw [array64_eq_bytes_pred p0 ins (mul8_le64_8 hinsLen), hinsB]
  obtain ⟨out0, houtLen, _, _, houtAt⟩ := bytes32_4words_of_At (p := pout) hOut; rw [houtAt] at hm
  refine ⟨ins, out0, EA(in0Bs, p0) ⋆ EA(in1Bs, p1) ⋆ R, hinsLen, houtLen, by sep_ac hm,
    ⟨array64 pout out0 ⋆ EA(in1Bs, p1) ⋆ R, by rw [← hinsAt]; sep_ac hm⟩,
    fun rs m' hrs hres hm' => ?_⟩
  rw [array64_eq_bytes_pred pout rs (mul8_le64_4 hrs), hres, hinsB] at hm'
  exact hQ m' (by sep_ac hm')
    (by dsimp only [edScalarReduceBytes]; rw [natToLEBytes_length, hOut])
private theorem ed25519CoreMod_checkAcyclic : ed25519CoreMod.checkAcyclic = true := by t_kernel_rfl
public theorem ed25519CoreMod_ok : ModuleOk ed25519CoreEnv ed25519CoreMod := by
  refine Module.moduleOk_of_checkAcyclic ed25519CoreMod_checkAcyclic (fun fn hfn => ?_)
    (fun fn hfn xs m Q X hspec => ?_) <;> simp only [ed25519CoreMod, List.mem_cons,
    List.not_mem_nil, or_false] at hfn <;> rcases hfn with rfl | rfl | rfl | rfl | rfl <;> first
  | t_wf_reify
  | exact ed25519ScalarmultBaseRaw_wp (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
      (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) xs m Q X hspec
  | exact ed25519DerivePubkey_wp xs m Q X hspec | exact ed25519ScalarReduce_wp xs m Q X hspec
  | exact ed25519DerivePubkeyBytes_wp xs m Q X hspec
  | exact ed25519ScalarReduceBytes_wp xs m Q X hspec
@[expose] public def ed25519LinkedMod : Module := X25519.x25519Mod.linkExits ed25519CoreMod
@[expose] public def ed25519LinkedEnv : Env :=
  Env.linkUnion X25519.x25519Mod X25519.x25519Env ed25519CoreMod ed25519CoreEnv
public theorem ed25519LinkedMod_ok : ModuleOk ed25519LinkedEnv ed25519LinkedMod :=
  ModuleOk.linkExits X25519.x25519Mod_ok ed25519CoreMod_ok (by decide)
    (fun s hs => by
      simp only [ed25519CoreMod, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide)
    (fun e he xs m P E hspec => by
      simp only [ed25519CoreMod, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl <;> exact hspec)
end Ed25519Bridge
@[expose] public def cryptoCMod : Module :=
  (Crypto.Sha256.sha256Mod.linkExits Crypto.ChaChaPoly.chaChaPolyMod).linkExits
    Ed25519Bridge.ed25519LinkedMod
@[expose] public def cryptoCEnv : Env := Env.linkUnion
  (Crypto.Sha256.sha256Mod.linkExits Crypto.ChaChaPoly.chaChaPolyMod)
  (Env.linkUnion Crypto.Sha256.sha256Mod Sha256Bridge.sha256Env Crypto.ChaChaPoly.chaChaPolyMod
    Crypto.ChaChaPoly.chaChaPolyEnv)
  Ed25519Bridge.ed25519LinkedMod Ed25519Bridge.ed25519LinkedEnv
public theorem cryptoCMod_ok : ModuleOk cryptoCEnv cryptoCMod := ModuleOk.linkExits
  (ModuleOk.linkExits Sha256Bridge.sha256Mod_ok ChaChaPolyBridge.chaChaPolyMod_ok (by decide)
    (fun _ h => by cases h) (fun _ h => by cases h))
  Ed25519Bridge.ed25519LinkedMod_ok (by decide) (fun _ h => by cases h) (fun _ h => by cases h)
end LeanQbe.T.Examples.HareCrypto
