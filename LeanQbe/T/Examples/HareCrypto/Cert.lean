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
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-! # HARE-STD-3 End-to-End Composed Hare + Verified Crypto Certificates (`Cert.lean`)
Establishes CT-free `ModuleOk` certificates for ChaCha20-Poly1305 and Ed25519, verified
HARE-COMPILER crypto wrappers/composition (`hareSha256Mod`, `hareChaChaMod`, `hareEd25519Mod`,
`hareCryptoSuiteMod`), and `ModuleOk.linkExits` certificates (`<= std3`, `0` ISA, `0` `sorry`). -/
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
@[expose] public section
@[match_pattern] public abbrev i64_4 : List Ty := [.bits 64, .bits 64, .bits 64, .bits 64]
@[match_pattern] public abbrev i64_5 : List Ty :=
  [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64]
@[match_pattern] public abbrev i64_6 : List Ty :=
  [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64]
def pointBounds (P : ExtPoint) : Prop := P.X < p25519 ∧ P.Y < p25519 ∧ P.Z < p25519 ∧ P.T < p25519
def ptLimbsOk (x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 t0 t1 t2 t3 : B64) (P : ExtPoint) : Prop := LV
    [x0, x1, x2, x3] = P.X ∧ P.X < p25519 ∧ LV [y0, y1, y2, y3] = P.Y ∧ P.Y < p25519 ∧ LV [z0, z1,
    z2, z3] = P.Z ∧ P.Z < p25519 ∧ LV [t0, t1, t2, t3] = P.T ∧ P.T < p25519
def readScalar4Mem (p : B64) (xs : List (B64)) (m : Mem 64) : Prop :=
  xs.length = 4 ∧ ∃ R : MPred, (array64 p xs ⋆ R) m
def ed25519ScalarmultBaseRawSpec : Spec i64_5 [] := fun (out32, k0, k1, k2, k3, ()) m Q _ => ∃
    (out0 : List (B64)) (R : MPred), out0.length = 4 ∧ (array64 out32 out0 ⋆ R) m ∧ ∀ (rs :
    List (B64)) (m' : Mem 64), rs.length = 4 → bytes64 rs = edPointEncode (edScalarmultBase (LV
    [k0, k1, k2, k3])) → (array64 out32 rs ⋆ R) m' → Q () m'
def ed25519DerivePubkeySpec : Spec [i64, i64] [] := fun (out32, ph, ()) m Q _ => ∃ (hs out0 : List
    (B64)) (R : MPred), hs.length = 4 ∧ out0.length = 4 ∧ (array64 out32 out0 ⋆ R) m ∧
    readScalar4Mem ph hs m ∧ ∀ (rs : List (B64)) (m' : Mem 64), rs.length = 4 → bytes64 rs =
    edDerivePubkeySpec (bytes64 hs) → (array64 out32 rs ⋆ R) m' → Q () m'
def ed25519ScalarReduceSpec : Spec [i64, i64] [] := fun (out32, pin64, ()) m Q _ => ∃ (ins out0 :
    List (B64)) (R : MPred), ins.length = 8 ∧ out0.length = 4 ∧ (array64 out32 out0 ⋆ R) m
    ∧ (∃ R2, (array64 pin64 ins ⋆ R2) m) ∧ ∀ (rs : List (B64)) (m' : Mem 64), rs.length = 4 →
    bytes64 rs = edScalarReduceBytes (bytes64 ins) → (array64 out32 rs ⋆ R) m' → Q () m'
def bytes6EnvSpec (req0 reqOut : Nat) (req1? : Option Nat) (extraOk : Bytes → Bytes → Prop) (outFn
    : Bytes → Bytes → Bytes) : Spec [i64, i64, i64, i64, i64, i64] [i64] := fun (p0, l0, p1, l1,
    pout, lout, ()) m Q _ => ∃ (in0Bs in1Bs out0Bs : Bytes) (R : MPred), in0Bs.length ≤
    Native.maxNativeArenaBytes ∧ in1Bs.length ≤ Native.maxNativeArenaBytes ∧ out0Bs.length ≤
    Native.maxNativeArenaBytes ∧ extraOk in0Bs in1Bs ∧ (EA(in0Bs, p0) ⋆ EA(in1Bs, p1) ⋆ EA(out0Bs,
    pout) ⋆ R) m ∧ l0 = b64 in0Bs.length ∧ l1 = b64 in1Bs.length ∧ lout = b64 out0Bs.length ∧ ∀ (rc
    : B64) (outBs : Bytes) (m' : Mem 64), outBs.length = out0Bs.length → (rc = 0#64 ∨ rc = 1#64) →
    (rc = 1#64 ↔ in0Bs.length = req0 ∧ out0Bs.length = reqOut ∧
      (match req1? with | some r1 => in1Bs.length = r1 | none => True)) →
    (rc = 1#64 → outBs = outFn in0Bs in1Bs) → (rc = 0#64 →
    outBs = out0Bs) → (EA(outBs, pout) ⋆ EA(in0Bs, p0) ⋆ EA(in1Bs, p1) ⋆ R) m' → Q (rc, ()) m'
def ed25519DerivePubkeyBytesSpec :=
  bytes6EnvSpec 32 32 none (fun _ _ => True) (fun h _ => edDerivePubkeySpec h)
def ed25519ScalarReduceBytesSpec :=
  bytes6EnvSpec 64 32 none (fun _ _ => True) (fun bs64 _ => edScalarReduceBytes bs64)
def ed25519CoreEnv : Env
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
def ed25519CoreMod : Module :=
  let mk (name : Sym) (as : List Ty) : Extern := { name := name, as := as, rs := i64_4 }
  { fns := [ed25519ScalarmultBaseRawFn, ed25519DerivePubkeyFn, ed25519ScalarReduceFn,
      ed25519DerivePubkeyBytesFn, ed25519ScalarReduceBytesFn]
    externs := [mk "fe_sqr" i64_4, mk "fe_mul_pt" i64_5, mk "fe_add_pt" i64_5,
      mk "fe_sub_pt" i64_5, mk "fe_inv" i64_5]
    exits := [] }
def tmpMem4 (p : B64) (R : MPred) (m : Mem 64) : Prop :=
  ∃ tmp : List (B64), tmp.length = 4 ∧ (array64 p tmp ⋆ R) m
abbrev FeHyp (s : Sym) (as : List Ty) (sp : Spec as i64_4) (Γ : Env) : Prop :=
  ∀ a m Q X, sp a m Q X → Γ s as i64_4 a m Q X
abbrev FeSqrHyp := FeHyp "fe_sqr" i64_4 X25519.feSqrSpec
abbrev FeMulHyp := FeHyp "fe_mul_pt" i64_5 X25519.feMulPtSpec
abbrev FeAddHyp := FeHyp "fe_add_pt" i64_5 X25519.feAddPtSpec
abbrev FeSubHyp := FeHyp "fe_sub_pt" i64_5 X25519.feSubPtSpec
abbrev FeInvHyp := FeHyp "fe_inv" i64_5 X25519.feInvSpec
end
private theorem p2e (a b c : Nat) (h : a + b = c := by decide) :
    (2 : Nat) ^ a * 2 ^ b = 2 ^ c := h ▸ (Nat.pow_add 2 a b).symm
private theorem ed2D_limbs : LV [ed2D0, ed2D1, ed2D2, ed2D3] = ed2D := by decide
private theorem edL_limbs : LV [edL0, edL1, edL2, edL3] = edL := by decide
private theorem zero_limbs4 : LV [0#64, 0#64, 0#64, 0#64] = 0 := by decide
private theorem one_limbs4 : LV [1#64, 0#64, 0#64, 0#64] = 1 := by decide
private theorem edPointBase_bounds : pointBounds edPointBase :=
  ⟨by decide, by decide, by decide, by decide⟩
private theorem edPointDouble_bounds (P : ExtPoint) : pointBounds (edPointDouble P) :=
  ⟨feMul_lt _ _, feMul_lt _ _, feMul_lt _ _, feMul_lt _ _⟩
private theorem edPointAdd_bounds (P1 P2 : ExtPoint) : pointBounds (edPointAdd P1 P2) :=
  ⟨feMul_lt _ _, feMul_lt _ _, feMul_lt _ _, feMul_lt _ _⟩
private theorem feNeg_eq_feSub_zero {a : Nat} : feNeg a = feSub 0 a := by simp [feNeg, feSub]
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
  have hk2 : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hsum : x + 2 ^ k < 2 ^ (k + 1) := (by rw [Nat.pow_succ]; omega)
  have h := bv_or_add (BitVec.ofNat (k + 1) x) (BitVec.ofNat (k + 1) (2 ^ k))
    (BitVec.eq_of_getLsbD_eq fun i hi => by
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat]
      by_cases hik : i = k; · subst hik; simp [Nat.testBit_lt_two_pow hx]
      · simp [show i < k + 1 from hi]; intro _; exact Nat.testBit_two_pow_of_ne (Ne.symm hik))
    (by simp [Nat.mod_eq_of_lt (Nat.lt_trans hx hk2), Nat.mod_eq_of_lt hk2, hsum])
  simpa [BitVec.toNat_or, Nat.mod_eq_of_lt (Nat.lt_trans hx hk2), Nat.mod_eq_of_lt hk2] using h
private theorem clampScalarNat_eq_x25519 (s : Nat) :
    X25519.clampScalarNat s = clampScalarNat s := by
  dsimp only [X25519.clampScalarNat, clampScalarNat]; let a := s % 2 ^ 256 / 8 * 8 % 2 ^ 255; let
    lo := a % 2 ^ 254; have hlo : lo < 2 ^ 254 := Nat.mod_lt _ (Nat.two_pow_pos 254)
  have hloEq : lo = s % 2 ^ 254 / 8 * 8 := by
    have hm1 : a % 2 ^ 254 = s % 2 ^ 256 / 8 * 8 % 2 ^ 254 := Nat.mod_mod_of_dvd _ ⟨2, by omega⟩
    have hm2 : 2 ^ 254 ∣ 2 ^ 256 := ⟨4, by omega⟩
    have hp : (2 : Nat) ^ 254 = 8 * 2 ^ 251 := (by decide); dsimp only [lo] at hm1 ⊢
    rw [hm1]; omega
  rw [← hloEq]; change lo + 2 ^ 254 = a ||| 2 ^ 254
  have hsplit : a = lo + (a / 2 ^ 254) * 2 ^ 254 := by
    have hdm := Nat.mod_add_div a (2 ^ 254); rw [Nat.mul_comm] at hdm; exact hdm.symm
  have haLt : a < 2 ^ 255 := Nat.mod_lt _ (Nat.two_pow_pos 255)
  rcases (by omega : a / 2 ^ 254 = 0 ∨ a / 2 ^ 254 = 1) with h0 | h1
  · rw [hsplit, h0, Nat.zero_mul, Nat.add_zero]; exact (nat_or_two_pow_eq_add hlo).symm
  · rw [hsplit, h1, Nat.one_mul, ← nat_or_two_pow_eq_add hlo]; apply Nat.eq_of_testBit_eq
    intro i; simp [Nat.testBit_or]
private theorem leBytesToNat_eq_littleEndian (bs : Bytes) :
    leBytesToNat bs = Native.littleEndian bs := by
  induction bs with | nil => rfl | cons b rest ih => simp [leBytesToNat, Native.littleEndian, ih]
private theorem leBytesToNat_bytes64 (xs : List (B64)) :
    leBytesToNat (bytes64 xs) = limbsVal xs := by
  rw [leBytesToNat_eq_littleEndian, Native.Curve25519Limbs.littleEndian_bytes64]
private theorem natToLEBytes_eq_bytes64_aux (xs : List (B64)) :
    natToLEBytes (8 * xs.length) (limbsVal xs) = bytes64 xs := by
  rw [← Native.Curve25519Limbs.littleEndian_bytes64 xs, ← leBytesToNat_eq_littleEndian]
  simpa [bytes64_length xs] using natToLEBytes_leBytesToNat (bytes64 xs)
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
  cases (BitVec.ofInt 64 x).msb; simp; simp only [↓reduceIte]
  rw [show (2 : Int) ^ 64 = ((2 ^ 64 : Nat) : Int) from rfl, Int.sub_emod_right, Int.emod_emod]
private theorem bytes_to_words64 : ∀ (m : Nat) (bs : Bytes), bs.length = 8 * m →
    ∃ xs : List (B64), xs.length = m ∧ bytes64 xs = bs
  | 0, [], _ => ⟨[], rfl, rfl⟩ | 0, _ :: _, h => (by simp at h)
  | m + 1, bs, h => by
    let bs1 := bs.take 8; have h1 : bs1.length = 8 := List.length_take_of_le (by omega)
    obtain ⟨xs, hxs, hbx⟩ := bytes_to_words64 m (bs.drop 8) (by rw [List.length_drop, h]; omega)
    let w : B64 := BitVec.ofInt 64 (Int.ofBytes bs1)
    refine ⟨w :: xs, by simp [hxs], ?_⟩; change Int.toBytes 8 w.toInt ++ bytes64 xs = bs
    rw [hbx, show Int.toBytes 8 w.toInt = bs1 from by
      dsimp only [w]; rw [toBytes_ofInt64_eq]
      have ht := Int.toBytes_ofBytes_all bs1; rwa [h1] at ht]
    exact List.take_append_drop 8 bs
private theorem bytes32_4words_of_At {p : B64} {bs : Bytes} (h : bs.length = 32) :
    ∃ ws : List (B64), ws.length = 4 ∧ limbsVal ws = leBytesToNat bs ∧
      bytes64 ws = bs ∧ EA(bs, p) = array64 p ws := by
  obtain ⟨ws, hwLen, hwB⟩ := bytes_to_words64 4 bs h
  exact ⟨ws, hwLen, by rw [← hwB, leBytesToNat_bytes64], hwB,
    by rw [array64_eq_bytes_pred p ws (by rw [hwLen]; decide), hwB]⟩
private theorem array64_split_4_4 (p : B64) (xs : List (B64)) (hlen : xs.length = 8) :
    ∃ a b : List (B64), a.length = 4 ∧ b.length = 4 ∧ xs = a ++ b ∧
      array64 p xs = (array64 p a ⋆ array64 (p + 32#64) b) := by
  refine ⟨xs.take 4, xs.drop 4, by simp [hlen], by simp [hlen],
    (List.take_append_drop 4 xs).symm, ?_⟩
  have ha := array64_append p (xs.take 4) (xs.drop 4)
  rw [List.take_append_drop, show (xs.take 4).length = 4 by simp [hlen]] at ha; exact ha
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
    Q X (@Expr.call Val Cont rs "fe_sqr" i64_4 i64_4 (.var a0, .var a1, .var a2, .var a3, ()) k)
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
    wp Γ Q X (@Expr.call Val Cont rs "fe_inv" i64_5 i64_4 (.var tmp, .var z0, .var z1, .var z2,
      .var z3, ()) k) m :=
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
    (by simp only [show (0 : B64) = 0#64 from rfl, zero_limbs4]; decide) hlth0 _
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
      simp [BitVec.toNat_and, Nat.and_one_is_mod], Nat.shiftLeft_eq, Nat.mul_comm _ (2 ^ 63)]
    have := Nat.mod_lt x0.toNat (by decide : 0 < 2)
    have : (2 : Nat) ^ 64 = 2 ^ 63 * 2 := (by decide); exact Nat.mod_eq_of_lt (by omega)
  have hlt := Nat.mod_lt x0.toNat (by decide : 0 < 2)
  rw [← hsh]; refine bv_or_add y3 _ ?_ (by rw [hsh]; omega)
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, BitVec.getLsbD_shiftLeft]
  by_cases h63 : i < 63; · simp [h63]
  · have : i = 63 := (by omega); subst this; simp [hyb]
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
    have := limbsVal4_eq y0 y1 y2 y3; have : p25519 < 2 ^ 255 := by decide
    have : (2 : Nat) ^ 255 = 2 ^ 64 * (2 ^ 64 * (2 ^ 64 * 2 ^ 63)) := (by decide); omega
  have hmod2 : LV [x0, x1, x2, x3] % 2 = x0.toNat % 2 := by
    rw [limbsVal4_eq]; have : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := (by decide); omega
  have hval : LV [y0, y1, y2, y3 ||| ((x0 &&& 1) <<< 63)] =
      feMul P.Y (feInv P.Z) + feMul P.X (feInv P.Z) % 2 * 2 ^ 255 := by
    have hxEq : LV [x0, x1, x2, x3] = feMul P.X (feInv P.Z) := by rw [hx', hx, hiz, hz]
    have hyEq : LV [y0, y1, y2, y3] = feMul P.Y (feInv P.Z) := by rw [hy', hy, hiz, hz]
    rw [limbsVal4_eq, show (1 : B64) = 1#64 from rfl, bv_or_bit63 y3 x0 hy3, ← hxEq, ← hyEq,
      limbsVal4_eq, hmod2]
    have : (2 : Nat) ^ 255 = 2 ^ 64 * (2 ^ 64 * (2 ^ 64 * 2 ^ 63)) := (by decide); omega
  exact hk [y0, y1, y2, y3 ||| ((x0 &&& 1) <<< 63)] mf rfl
    (by dsimp only [edPointEncode]; rw [← hval]; exact bytes64_4_eq_natToLEBytes _ rfl) hmf
private theorem ptLimbsOk_neutral : ptLimbsOk 0#64 0#64 0#64 0#64 1#64 0#64 0#64 0#64 1#64 0#64
    0#64 0#64 0#64 0#64 0#64 0#64 edPointNeutral := ⟨zero_limbs4, by decide, one_limbs4,
    by decide, one_limbs4, by decide, zero_limbs4, by decide⟩
private theorem ptLimbsOk_base : ptLimbsOk edBx0 edBx1 edBx2 edBx3 edBy0 edBy1 edBy2 edBy3 1#64
    0#64 0#64 0#64 edBt0 edBt1 edBt2 edBt3 edPointBase := ⟨by decide, edPointBase_bounds.1,
    by decide, edPointBase_bounds.2.1, one_limbs4, edPointBase_bounds.2.2.1, by decide,
    edPointBase_bounds.2.2.2⟩
private theorem bv_bit_ne_zero_iff (bit : B64) {kv rem : Nat} (h1 : 1 ≤ rem) (h256 : rem ≤ 256)
    (hbit : bit.toNat = kv / 2 ^ (b64 (rem - 1)).toNat % 2) : (bit != 0) = true ↔ (kv / 2 ^ (rem -
    1)) % 2 = 1 := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rem - 1 < 2 ^ 64)] at hbit; constructor
  · intro h; have hn0 : bit.toNat ≠ 0 :=
      fun h0 => (by simpa using h : bit ≠ 0#64) (BitVec.eq_of_toNat_eq (by simpa using h0))
    have hlt := Nat.mod_lt (kv / 2 ^ (rem - 1)) (by decide : 0 < 2); omega
  · intro h1b; simp only [bne_iff_ne, ne_eq]; intro h0; rw [h0] at hbit; simp at hbit; omega
private theorem rem_sub_one_eq {rem : Nat} (h1 : 1 ≤ rem) (h256 : rem ≤ 256) :
    (b64 rem - 1#64 : B64) = b64 (rem - 1) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : rem - 1 < 2 ^ 64)]; omega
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
    have : (2 : Nat) ^ 256 = 2 ^ 64 * (2 ^ 64 * (2 ^ 64 * 2 ^ 64)) := (by decide); omega
  by_cases hw : w3 = true
  · simp only [hw, ↓reduceIte]; refine hk x0 x1 x2 x3 ?_
    have hlt : LV [x0, x1, x2, x3] < edL := by
      have : w3.toNat = 1 := (by simp [hw]); have := limbsVal4_lt_pow256 d0 d1 d2 d3; omega
    simp only [hlt, ↓reduceIte]
  · have hwf : w3 = false := Bool.eq_false_iff.mpr hw
    simp only [hwf, Bool.false_eq_true, ↓reduceIte]; refine hk d0 d1 d2 d3 ?_
    have : w3.toNat = 0 := (by simp [hwf]); have hnlt : ¬ (LV [x0, x1, x2, x3] < edL) := (by omega)
    simp only [hnlt, ↓reduceIte]; omega
private theorem bv_or_60_4 (a b : B64) :
    ((a >>> 60) ||| (b <<< 4)).toNat = a.toNat / 2 ^ 60 + 16 * (b.toNat % 2 ^ 60) := by
  have hlt2 : b.toNat * 2 ^ 4 % 2 ^ 64 = 16 * (b.toNat % 2 ^ 60) := by
    have : (2 : Nat) ^ 64 = 2 ^ 4 * 2 ^ 60 := by decide
    rw [this, Nat.mul_comm b.toNat (2 ^ 4), Nat.mul_mod_mul_left]
  have ha := a.isLt; have h0 := bv_or_add (a >>> 60) (b <<< 4) (by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_zero]
    by_cases h4 : i < 4; · simp [h4]
    · simp [BitVec.getLsbD_of_ge a (60 + i) (by omega)])
    (by rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq, hlt2]; omega)
  simpa [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, hlt2] using h0
private theorem shr252To3K_spec {Γ rs} {Q : Post rs} {X m} (w0 w1 w2 w3 w4 w5 w6 : B64) (hw6 :
    w6.toNat < 2 ^ 60) (k : B64 → B64 → B64 → Expr Val Cont rs) (hk : ∀ r0 r1 r2 : B64, LV [r0, r1,
    r2] = LV [w0, w1, w2, w3, w4, w5, w6] / 2 ^ 252 → wp Γ Q X (k r0 r1 r2) m) : wp Γ Q X
    (shr252To3K w3 w4 w5 w6 k) m := by
  unfold shr252To3K; t_wp_unfold; refine hk _ _ _ ?_; simp only [limbsVal, Nat.mul_zero,
    Nat.add_zero]; rw [bv_or_60_4 w3 w4, bv_or_60_4 w4 w5, bv_or_60_4 w5 w6, Nat.mod_eq_of_lt hw6]
  have hp60 : (2 : Nat) ^ 64 = 16 * 2 ^ 60 := (by decide); have hp252 : (2 : Nat) ^ 252 = 2 ^ 64 *
    (2 ^ 64 * (2 ^ 64 * 2 ^ 60)) := (by decide); have := w0.isLt; have := w1.isLt; have := w2.isLt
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
  rw [h2, h1, hu, show (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 from by decide]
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
  rw [show LV [edR0, edR1, edR2, edR3] = edR384 from by decide] at hp hq
  let Xv := LV [x0, x1, x2, x3, x4, x5, x6, x7]; let r1 := Xv % 2 ^ 384 + (Xv / 2 ^ 384) * edR384
  have hxLt : Xv < 2 ^ 512 := limbsVal8_lt x0 x1 x2 x3 x4 x5 x6 x7; have hr1Lt : r1 < 2 ^ 385 := by
    have hhi : Xv / 2 ^ 384 < 2 ^ 128 := Nat.div_lt_of_lt_mul (p2e 384 128 512 ▸ hxLt)
    have hsum : r1 < (2 ^ 134 + 2 ^ 128) * 2 ^ 250 := by
      rw [Nat.add_mul, p2e 134 250 384]
      exact Nat.add_lt_add (Nat.mod_lt _ (Nat.two_pow_pos 384)) (Nat.lt_of_le_of_lt
        (Nat.mul_le_mul (Nat.le_pred_of_lt hhi) (Nat.le_of_lt (by decide : edR384 < 2 ^ 250)))
        (Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos 250)))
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
    (by rw [hr1_6ToNat]; cases c5 <;> decide) _ fun a0 a1 a2 ha => ?_
  have haEq : LV [a0, a1, a2] = r1 / 2 ^ 252 := by rw [ha, hr1Limbs]
  have haLt : LV [a0, a1, a2] < 2 ^ 133 := haEq ▸ Nat.div_lt_of_lt_mul (p2e 252 133 385 ▸ hr1Lt)
  refine const4K_spec _ _ _ _ _ (mulRow0K_spec edMu0 edMu1 edMu2 edMu3 a0 _ fun u0 u1 u2 u3 u4 hu =>
    mulRowAccK_spec edMu0 edMu1 edMu2 edMu3 a1 u1 u2 u3 u4 _ fun v1 v2 v3 v4 v5 hv =>
    mulRowAccK_spec edMu0 edMu1 edMu2 edMu3 a2 v2 v3 v4 v5 _ fun w2 w3 w4 w5 w6 hw => ?_)
  rw [show LV [edMu0, edMu1, edMu2, edMu3] = edMu504 from by decide] at hu hv hw
  have hprodMu : LV [u0, v1, w2, w3, w4, w5, w6] = LV [a0, a1, a2] * edMu504 := by
    rw [mulRow3_eq hu hv hw, Nat.mul_comm]; simp only [limbsVal, Nat.mul_zero, Nat.add_zero]
  have hw6Lt : w6.toNat < 2 ^ 60 := by
    have hmul1 := Nat.mul_lt_mul_of_le_of_lt (Nat.le_of_lt (Nat.lt_trans haLt (by decide) :
      LV [a0, a1, a2] < 2 ^ 128 * 2 ^ 60)) (by decide : edMu504 < 2 ^ 256)
      (Nat.mul_pos (Nat.two_pow_pos 128) (Nat.two_pow_pos 60))
    rw [show (2 : Nat) ^ 128 * 2 ^ 60 * 2 ^ 256 = (2 ^ 256 * 2 ^ 128) * 2 ^ 60 by ac_rfl,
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
      (LV [k0, k1, k2] * edL) * 2 ^ 252 = (LV [k0, k1, k2] * 2 ^ 252) * edL := by ac_rfl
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
    fun a L => by by_cases h : a < L <;> simp [h]; omega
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
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega) _ fun bit ⟨hbit, _⟩ => ?_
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
      by_cases hb : takeAdd = true; · simp [nextQ, hb, hbitIff.mp hb]
      · simp [nextQ, hb, show ¬ (kv / 2 ^ (rem - 1)) % 2 = 1 from fun h => hb (hbitIff.mpr h)]
    have hptNext : ptLimbsOk nx0 nx1 nx2 nx3 ny0 ny1 ny2 ny3 nz0 nz1 nz2 nz3 nt0 nt1 nt2 nt3
        nextQ := by rw [hnx0, hnx1, hnx2, hnx3, hny0, hny1, hny2, hny3, hnz0, hnz1, hnz2, hnz3,
      hnt0, hnt1, hnt2, hnt3]; cases hta : (bit != 0) <;> simp [takeAdd, nextQ, hta, hptp, hpt2]
    have hnextB : pointBounds nextQ := by
      dsimp only [nextQ]; cases hta : (bit != 0) <;> simp [takeAdd, hta, edPointDouble_bounds,
        edPointAdd_bounds]
    obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
    have hauxStep : edScalarmultAux (rem - 1) kv edPointBase nextQ = edScalarmultBase kv := by
      have hne' : nextQ = if kv / 2 ^ r' % 2 = 1 then edPointAdd (edPointDouble curQ) edPointBase
          else edPointDouble curQ := (by simpa [hr'] using hnextEq)
      rw [← haux, hr', edScalarmultAux]; simp only [Nat.succ_sub_one, hne']
    t_wp_unfold; refine ⟨fun hne => ?_, fun heq => ?_⟩
    · have : rem - 1 ≠ 0 := fun h0 => hne (by simp [h0]); exact hL (rem - 1) _ m2 (by omega)
        ⟨nextQ, rfl, by omega, by omega, hnextB, hptNext, hauxStep, htmp2⟩
    · have h0 : rem - 1 = 0 := by
        simpa [Nat.mod_eq_of_lt (by omega : rem - 1 < 2 ^ 64)] using congrArg BitVec.toNat heq
      rw [h0, edScalarmultAux] at hauxStep; rcases hptNext with ⟨hx, hxlt, hy, hylt, hz, hzlt, _, _⟩
      exact hB _ m2 ⟨hauxStep ▸ hx, hauxStep ▸ hxlt, hauxStep ▸ hy, hauxStep ▸ hylt,
        hauxStep ▸ hz, hauxStep ▸ hzlt, htmp2⟩
  · intro B L hB hL; t_wp_unfold; refine hL 256 _ m ⟨edPointNeutral, rfl, by decide, by decide,
      ⟨by decide, by decide, by decide, by decide⟩, ptLimbsOk_neutral, rfl, ⟨out0, houtLen, hm⟩⟩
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
    (by sep_ac hm2) ?_; t_wp_unfold
  refine Bignum.load4K_spec x4 x5 x6 x7 (R := array64 pin64 [x0, x1, x2, x3] ⋆ R2)
    (by simp only [show (32#64 : B64) = 32 from rfl] at hm2 ⊢; sep_ac hm2)
    (edScalarReduce8K_wp x0 x1 x2 x3 x4 x5 x6 x7 _ fun r0 r1 r2 r3 hr => Bignum.store4K_spec hout
      hm fun mf hmf => ?_)
  rw [wp_ret]; refine hQ [r0, r1, r2, r3] mf rfl ?_ hmf
  rw [bytes64_4_eq_natToLEBytes _ rfl, hr, hcat]; change natToLEBytes 32 (LV [x0, x1, x2, x3, x4,
    x5, x6, x7] % edL) = edScalarReduceBytes (bytes64 ([x0, x1, x2, x3] ++ [x4, x5, x6, x7]))
  dsimp only [edScalarReduceBytes, edScalarReduce]; rw [leBytesToNat_bytes64]
  simp only [List.cons_append, List.nil_append]
private theorem bv64_ofNat_eq_iff {n k : Nat} (hn : n ≤ Native.maxNativeArenaBytes)
    (hk : k < 2 ^ 64) : b64 n = b64 k ↔ n = k :=
  have ha : Native.maxNativeArenaBytes < 2 ^ 64 := by decide
  ⟨fun h => by simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hn ha),
    Nat.mod_eq_of_lt hk] using congrArg BitVec.toNat h, (· ▸ rfl)⟩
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
    hQ 0#64 out0Bs m rfl (Or.inl rfl) ⟨fun h => absurd h (by decide),
      fun ⟨h0, hO, _⟩ => False.elim (hne ⟨h0, hO⟩)⟩ (fun h => absurd h (by decide))
    (fun _ => rfl) (by sep_ac hm)
  refine ⟨fun h0t => ⟨fun hOt => ?_, fun hOf => hfail fun h => hOf (hcOut.mpr h.2)⟩,
    fun h0f => hfail fun h => h0f (hc0.mpr h.1)⟩
  refine wp_call_of_spec _ _ (hcall p0 p1 pout in0Bs in1Bs out0Bs R m _ X (hc0.mp h0t)
    (hcOut.mp hOt) hm fun m' hm' hlenEq => ?_)
  rw [wp_ret]; exact hQ 1#64 (outFn in0Bs in1Bs) m' hlenEq (Or.inr rfl)
    (by simp [hc0.mp h0t, hcOut.mp hOt]) (fun _ => rfl) (by simp) hm'
public theorem ed25519DerivePubkeyBytes_wp : ∀ args m Q X, ed25519DerivePubkeyBytesSpec args m Q X
    → Func.spec ed25519CoreEnv ed25519DerivePubkeyBytesProg args m Q X := by
  refine wrap2BufCheckK_wp 32 32 "ed25519_derive_pubkey" (by decide) (by decide) ?_
  intro p0 p1 pout in0Bs in1Bs out0Bs R m Q X h0 hOut hm hQ
  obtain ⟨hs, hhsLen, _, hhsB, hhsAt⟩ := bytes32_4words_of_At (p := p0) h0
  obtain ⟨out0, houtLen, _, _, houtAt⟩ := bytes32_4words_of_At (p := pout) hOut; rw [houtAt] at hm
  refine ⟨hs, out0, EA(in0Bs, p0) ⋆ EA(in1Bs, p1) ⋆ R, hhsLen, houtLen, by sep_ac hm,
    ⟨hhsLen, array64 pout out0 ⋆ EA(in1Bs, p1) ⋆ R, by rw [← hhsAt]; sep_ac hm⟩,
    fun rs m' hrs hres hm' => ?_⟩
  rw [array64_eq_bytes_pred pout rs (by rw [hrs]; decide), hres, hhsB] at hm'
  exact hQ m' (by sep_ac hm')
    (by simp [edDerivePubkeySpec, edPointEncode, natToLEBytes_length, hOut])
public theorem ed25519ScalarReduceBytes_wp : ∀ args m Q X, ed25519ScalarReduceBytesSpec args m Q X
    → Func.spec ed25519CoreEnv ed25519ScalarReduceBytesProg args m Q X := by
  refine wrap2BufCheckK_wp 64 32 "ed25519_scalar_reduce" (by decide) (by decide) ?_
  intro p0 p1 pout in0Bs in1Bs out0Bs R m Q X h0 hOut hm hQ
  obtain ⟨ins, hinsLen, hinsB⟩ := bytes_to_words64 8 in0Bs h0
  have hinsAt : EA(in0Bs, p0) = array64 p0 ins := by
    rw [array64_eq_bytes_pred p0 ins (by rw [hinsLen]; decide), hinsB]
  obtain ⟨out0, houtLen, _, _, houtAt⟩ := bytes32_4words_of_At (p := pout) hOut; rw [houtAt] at hm
  refine ⟨ins, out0, EA(in0Bs, p0) ⋆ EA(in1Bs, p1) ⋆ R, hinsLen, houtLen, by sep_ac hm,
    ⟨array64 pout out0 ⋆ EA(in1Bs, p1) ⋆ R, by rw [← hinsAt]; sep_ac hm⟩,
    fun rs m' hrs hres hm' => ?_⟩
  rw [array64_eq_bytes_pred pout rs (by rw [hrs]; decide), hres, hinsB] at hm'
  exact hQ m' (by sep_ac hm') (by simp [edScalarReduceBytes, natToLEBytes_length, hOut])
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
      rcases he with rfl | rfl | rfl | rfl | rfl <;> simpa [ed25519CoreEnv, X25519.x25519Env]
        using hspec)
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
/-! ## 3. HARE-STD-3 Composed Hare + Verified Crypto Bridge & `ModuleOk.linkExits` Suite -/
open LeanQbe.T.Examples.Crypto.Sha256 (H0 compressBytes padMessage chunkBlocks u64ToBEBytes
  sha256 sha256Digest wordToLEBytes)
open LeanQbe.T.Examples.Crypto.ChaChaPoly (poly1305_mac poly1305_mac_length aeadMaxPtLen
  aeadSealCombined aeadSealCombined_length aeadOpenCT aeadOpenCT_spec)
open LeanQbe.T.Examples.Crypto.Ed25519 (edDerivePubkeySpec edScalarReduceBytes)
local notation "nptr" => nullablePtrAddr
local notation "HWp" => Frontend.Hare.Expr.Wp
local macro "HWp(" r:term ")" : term => `(Frontend.Hare.Expr.Wp (retTy := $r))
local notation "HWf" => Frontend.Hare.Expr.Wf
local notation "sha256ReqTy" => slicesReqTy "sha256_req" ["out", "msg", "work"]
local notation "rfl2" => (fun _ _ => rfl)

@[expose] public def retOkVal : HVal hareCryptoRes := Sum.inl ()
@[expose] public def retErrVal (c : BitVec 8) : HVal hareCryptoRes := Sum.inr (Sum.inl c)
public abbrev errOr (Q : HPost hareCryptoRes) (m : Mem 64) (ok : Prop) :
    Option (BitVec 8) → Prop
  | some e => Q (retErrVal e) m | none => ok
private theorem retOk_wf {V₁ V₂ L₁ L₂ F₁ F₂ Gv Gl Gf} :
    Frontend.Hare.Expr.Wf (V₁ := V₁) (V₂ := V₂) (L₁ := L₁) (L₂ := L₂) (F₁ := F₁) (F₂ := F₂)
      Gv Gl Gf retOk retOk := .ret (.cast _ (.const (t := HareTy.void) ()))
private theorem retErr_wf {V₁ V₂ L₁ L₂ F₁ F₂ Gv Gl Gf} (c : BitVec 8) :
    Frontend.Hare.Expr.Wf (V₁ := V₁) (V₂ := V₂) (L₁ := L₁) (L₂ := L₂) (F₁ := F₁) (F₂ := F₂)
      Gv Gl Gf (retErr c) (retErr c) := .ret (.cast _ (.cast _ (.const (t := HareTy.u8) c)))
private theorem retOk_wp {ds Q PR A m} (h : unwind ds.length ds (fun m' => PR retOkVal m') m) :
    HWp ds Q PR A retOk m := h
private theorem retErr_wp {ds Q PR A m} {c : BitVec 8}
    (h : unwind ds.length ds (fun m' => PR (retErrVal c) m') m) : HWp ds Q PR A (retErr c) m := h
@[expose] public def cryptoResPart : ErrPartition [HareTy.void, hareErrTy] [HareTy.void]
    hareCryptoRes :=
  .ok rfl (.err rfl (.union Member.here.there) .nil)
@[expose] public def sha256CompressHSpec : FnSpec sha256CompressDecl.as sha256CompressDecl.r :=
  fun (out?, st?, blk?, wrk?, ()) m Q _ => ∃ (init : Crypto.Sha256.State)
    (out0 blk work0 : Bytes) (R : MPred), out0.length = 32 ∧ blk.length = 64 ∧ work0.length = 64 ∧
    (EA(out0, nptr out?) ⋆ EA(init.toLEBytes, nptr st?) ⋆ EA(blk, nptr blk?) ⋆
      EA(work0, nptr wrk?) ⋆ R) m ∧ ∀ (work' : Bytes) (m' : Mem 64), work'.length = 64 →
    (EA((compressBytes init blk).toLEBytes, nptr out?) ⋆ EA(init.toLEBytes, nptr st?) ⋆
      EA(blk, nptr blk?) ⋆ EA(work', nptr wrk?) ⋆ R) m' → Q 0#64 m'
@[expose] public def poly1305HSpec : FnSpec poly1305Decl.as poly1305Decl.r :=
  fun (tw?, k?, kl, msg?, ml, ()) m Q _ => ∃ (ws0 keyBs msgBs : Bytes) (R : MPred),
    ws0.length = 56 ∧ keyBs.length < 2 ^ 64 ∧ msgBs.length < 2 ^ 64 ∧ kl = b64 keyBs.length ∧
    ml = b64 msgBs.length ∧ (EA(ws0, nptr tw?) ⋆ EA(keyBs, nptr k?) ⋆ EA(msgBs, nptr msg?) ⋆ R) m
    ∧ ∀ (rc : B64) (tagOut wsTail : Bytes) (m' : Mem 64), tagOut.length = 16 → wsTail.length = 40
    → (rc = 0#64 ∨ rc = 1#64) → (rc = 1#64 ↔ keyBs.length = 32) → (rc = 1#64 → tagOut =
      poly1305_mac keyBs msgBs ∧ wsTail = List.replicate 40 0) → (EA(tagOut ++ wsTail, nptr tw?) ⋆
      EA(keyBs, nptr k?) ⋆ EA(msgBs, nptr msg?) ⋆ R) m' → Q rc m'
@[expose] public def aeadSealHSpec : FnSpec aeadSealDecl.as aeadSealDecl.r :=
  fun (ows?, kn?, aad?, al, pt?, pl, ()) m Q _ => aeadMaxPtLen < pl.toNat ∧ Q 0#64 m ∨
    ∃ (ws0 knBs aadBs ptBs : Bytes) (R : MPred), ws0.length = ptBs.length + 88 ∧ knBs.length = 44 ∧
      aadBs.length < 2 ^ 64 ∧ ptBs.length ≤ aeadMaxPtLen ∧ ptBs.length + 88 ≤ 2 ^ 64 ∧
      al = b64 aadBs.length ∧ pl = b64 ptBs.length ∧ (EA(ws0, nptr ows?) ⋆ EA(knBs, nptr kn?) ⋆
        EA(aadBs, nptr aad?) ⋆ EA(ptBs, nptr pt?) ⋆ R) m ∧ ∀ m',
      (EA(aeadSealCombined (knBs.take 32) (knBs.drop 32) aadBs ptBs ++ List.replicate 72 0,
        nptr ows?) ⋆ EA(knBs, nptr kn?) ⋆ EA(aadBs, nptr aad?) ⋆ EA(ptBs, nptr pt?) ⋆ R) m' →
      Q 1#64 m'
@[expose] public def aeadOpenHSpec : FnSpec aeadOpenDecl.as aeadOpenDecl.r :=
  fun (ows?, kn?, aad?, al, ct?, ctl, ()) m Q _ =>
    (ctl.toNat < 16 ∨ 16 + aeadMaxPtLen < ctl.toNat) ∧ Q 0#64 m ∨
    ∃ (ws0 knBs aadBs ctTagBs : Bytes) (ctLen : Nat) (R : MPred), ctTagBs.length = ctLen + 16 ∧
      ws0.length = ctLen + 88 ∧ knBs.length = 44 ∧ aadBs.length < 2 ^ 64 ∧ ctLen ≤ aeadMaxPtLen ∧
      ctLen + 88 ≤ 2 ^ 64 ∧ al = b64 aadBs.length ∧ ctl = b64 ctTagBs.length ∧ (EA(ws0, nptr ows?)
        ⋆ EA(knBs, nptr kn?) ⋆ EA(aadBs, nptr aad?) ⋆ EA(ctTagBs, nptr ct?) ⋆ R) m ∧ ∀ m',
      let res := aeadOpenCT (knBs.take 32) (knBs.drop 32) aadBs
        (ctTagBs.take ctLen) (ctTagBs.drop ctLen);
      (EA(res.2 ++ List.replicate 88 0, nptr ows?) ⋆ EA(knBs, nptr kn?) ⋆ EA(aadBs, nptr aad?) ⋆
        EA(ctTagBs, nptr ct?) ⋆ R) m' → Q (if res.1 then 1#64 else 0#64) m'
@[expose] public def edBytesHSpec (req0 reqOut : Nat) (outFn : Bytes → Bytes → Bytes) : FnSpec
    [HareTy.u8.nullablePtr, HareTy.size, HareTy.size, HareTy.size, HareTy.u8.nullablePtr,
    HareTy.size] HareTy.size := fun (p0?, l0, p1v, l1v, pout?, lout, ()) m Q _ => ∃ (in0Bs in1Bs
    out0Bs : Bytes) (R : MPred), in0Bs.length ≤ maxNativeArenaBytes ∧ in1Bs.length ≤
    maxNativeArenaBytes ∧ out0Bs.length ≤ maxNativeArenaBytes ∧ (EA(in0Bs, nptr p0?) ⋆
      EA(in1Bs, p1v) ⋆ EA(out0Bs, nptr pout?) ⋆ R) m ∧ l0 = b64 in0Bs.length ∧
    l1v = b64 in1Bs.length ∧ lout = b64 out0Bs.length ∧ ∀ (rc : B64) (outBs : Bytes) (m' : Mem 64),
    outBs.length = out0Bs.length → (rc = 0#64 ∨ rc = 1#64) → (rc = 1#64 ↔ in0Bs.length = req0 ∧
      out0Bs.length = reqOut) → (rc = 1#64 → outBs = outFn in0Bs in1Bs) → (rc = 0#64 → outBs =
      out0Bs) → (EA(outBs, nptr pout?) ⋆ EA(in0Bs, nptr p0?) ⋆ EA(in1Bs, p1v) ⋆ R) m' → Q rc m'
public abbrev edDerivePubkeyHSpec : FnSpec edDerivePubkeyDecl.as edDerivePubkeyDecl.r :=
  edBytesHSpec 32 32 (fun h _ => edDerivePubkeySpec h)
public abbrev edScalarReduceHSpec : FnSpec edScalarReduceDecl.as edScalarReduceDecl.r :=
  edBytesHSpec 64 32 (fun bs64 _ => edScalarReduceBytes bs64)
private theorem sha256CompressHSpec_ok : FnOk cryptoCEnv sha256CompressDecl.as sha256CompressDecl.r
    sha256CompressHSpec sha256CompressDecl.name := by
  rintro ⟨_, _, _, _, ⟨⟩⟩ ⟨_, _, _, _, ⟨⟩⟩ m _ _ ⟨rfl, rfl, rfl, rfl, ⟨⟩⟩ ⟨i, o, b, w, R, h1, h2,
    h3, hm, hQ⟩
  exact Env.linkUnion_inl (by decide) (Env.linkUnion_inl (by decide)
    ⟨i, o, b, w, R, h1, h2, h3, hm, fun w' m' hw hm' => ⟨0#64, rfl, hQ w' m' hw hm'⟩⟩)
private theorem poly1305HSpec_ok :
    FnOk cryptoCEnv poly1305Decl.as poly1305Decl.r poly1305HSpec poly1305Decl.name := by
  rintro ⟨_, _, _, _, _, ⟨⟩⟩ ⟨_, _, _, _, _, ⟨⟩⟩ m _ _ ⟨rfl, rfl, rfl, rfl, rfl, ⟨⟩⟩ ⟨w, k, msg, R,
    h1, h2, h3, h4, h5, hm, hQ⟩
  exact Env.linkUnion_inl (by decide) (Env.linkUnion_inr (by decide) ⟨w, k, msg, R, h1, h2, h3, h4,
    h5, hm, fun rc tag wt m' hA hB hC hD hE hm' => ⟨rc, rfl, hQ rc tag wt m' hA hB hC hD hE hm'⟩⟩)
private theorem aeadSealHSpec_ok :
    FnOk cryptoCEnv aeadSealDecl.as aeadSealDecl.r aeadSealHSpec aeadSealDecl.name := by
  rintro ⟨_, _, _, _, _, _, ⟨⟩⟩ ⟨_, _, _, _, _, _, ⟨⟩⟩ m _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨⟩⟩ hS
  refine Env.linkUnion_inl (by decide) (Env.linkUnion_inr (by decide) ?_)
  rcases hS with ⟨h, hq⟩ | ⟨w, kn, aad, pt, R, h1, h2, h3, h4, h5, h6, h7, hm, hQ⟩
  · exact Or.inl ⟨h, ⟨0#64, rfl, hq⟩⟩
  · exact Or.inr ⟨w, kn, aad, pt, R, h1, h2, h3, h4, h5, h6, h7, hm,
      fun m' h' => ⟨1#64, rfl, hQ m' h'⟩⟩
private theorem aeadOpenHSpec_ok :
    FnOk cryptoCEnv aeadOpenDecl.as aeadOpenDecl.r aeadOpenHSpec aeadOpenDecl.name := by
  rintro ⟨_, _, _, _, _, _, ⟨⟩⟩ ⟨_, _, _, _, _, _, ⟨⟩⟩ m _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨⟩⟩ hS
  refine Env.linkUnion_inl (by decide) (Env.linkUnion_inr (by decide) ?_)
  rcases hS with ⟨h, hq⟩ | ⟨w, kn, aad, ct, cL, R, h1, h2, h3, h4, h5, h6, h7, h8, hm, hQ⟩
  · exact Or.inl ⟨h, ⟨0#64, rfl, hq⟩⟩
  · exact Or.inr ⟨w, kn, aad, ct, cL, R, h1, h2, h3, h4, h5, h6, h7, h8, hm, fun m' hm' =>
      ⟨if (aeadOpenCT (kn.take 32) (kn.drop 32) aad (ct.take cL) (ct.drop cL)).1
        then 1#64 else 0#64, rfl, hQ m' hm'⟩⟩
private theorem edBytesHSpec_ok (req0 reqOut : Nat) (outFn : Bytes → Bytes → Bytes) (d : ExtDecl)
    (hdecl : d.as = [.nullablePtr .u8, .size, .size, .size, .nullablePtr .u8, .size] ∧ d.r =
      .size) (hspec : ∀ args m Q X, Ed25519Bridge.bytes6EnvSpec req0 reqOut none (fun _ _ => True)
      outFn args m Q X → cryptoCEnv d.name [i64, i64, i64, i64, i64, i64] [i64] args m Q X) :
    FnOk cryptoCEnv d.as d.r (hdecl.1 ▸ hdecl.2 ▸ edBytesHSpec req0 reqOut outFn) d.name := by
  rcases d with ⟨nm, as, r⟩; dsimp only at hdecl; rcases hdecl with ⟨rfl, rfl⟩
  rintro ⟨_, _, _, _, _, _, ⟨⟩⟩ ⟨_, _, _, _, _, _, ⟨⟩⟩ m _ E ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨⟩⟩
    ⟨i0, i1, o0, R, h1, h2, h3, hm, h4, h5, h6, hQ⟩
  exact hspec _ m _ (abortToXPost E) ⟨i0, i1, o0, R, h1, h2, h3, trivial, hm, h4, h5, h6,
    fun rc oB m' ho hrc hiff hok hnok hm' => ⟨rc, rfl, hQ rc oB m' ho hrc
      (by simpa using hiff) hok hnok hm'⟩⟩
private theorem edDerivePubkeyHSpec_ok : FnOk cryptoCEnv edDerivePubkeyDecl.as edDerivePubkeyDecl.r
    edDerivePubkeyHSpec edDerivePubkeyDecl.name :=
  edBytesHSpec_ok 32 32 (fun h _ => edDerivePubkeySpec h) edDerivePubkeyDecl ⟨rfl, rfl⟩
    fun _ _ _ _ h => Env.linkUnion_inr (by decide) (Env.linkUnion_inr (by decide) (by
      simpa [edDerivePubkeyDecl, Ed25519Bridge.ed25519CoreEnv,
        Ed25519Bridge.ed25519DerivePubkeyBytesSpec] using h))
private theorem edScalarReduceHSpec_ok : FnOk cryptoCEnv edScalarReduceDecl.as edScalarReduceDecl.r
    edScalarReduceHSpec edScalarReduceDecl.name :=
  edBytesHSpec_ok 64 32 (fun bs _ => edScalarReduceBytes bs) edScalarReduceDecl ⟨rfl, rfl⟩
    fun _ _ _ _ h => Env.linkUnion_inr (by decide) (Env.linkUnion_inr (by decide) (by
      simpa [edScalarReduceDecl, Ed25519Bridge.ed25519CoreEnv,
        Ed25519Bridge.ed25519ScalarReduceBytesSpec] using h))
public abbrev SliceCont (V L : HareTy → Type) (F : List HareTy → HareTy → Type)
    (ret t : HareTy) : List String → Type
  | [] => HExpr V L F ret t | _ :: rest => V HareTy.u8.slice → SliceCont V L F ret t rest
@[expose, reducible] public def sliceMems : (names : List String) →
    List (Sigma fun nm : String => Member (nm, HareTy.u8.slice) (sliceFieldsNames names))
  | [] => [] | nm :: r => ⟨nm, .here⟩ :: (sliceMems r).map fun ⟨s, m⟩ => ⟨s, m.there⟩
@[expose] public def bindSlices {V L F ret t nm fs} (req : V (.struct nm false fs)) :
    (ms : List (Sigma fun s : String => Member (s, HareTy.u8.slice) fs)) →
    SliceCont V L F ret t (ms.map Sigma.fst) → HExpr V L F ret t
  | [], k => k
  | ⟨_, m⟩ :: r, k => .let_ (.projStruct m (.var req)) fun v => bindSlices req r (k v)
@[reducible] private def SliceContWf {V₁ V₂ L₁ L₂ F₁ F₂ ret t} (Gv : VarCtx V₁ V₂)
    (Gl : LblCtx L₁ L₂) (Gf : FnCtx F₁ F₂) : (ns : List String) →
    SliceCont V₁ L₁ F₁ ret t ns → SliceCont V₂ L₂ F₂ ret t ns → Prop
  | [], e₁, e₂ => HWf Gv Gl Gf e₁ e₂
  | _ :: r, f₁, f₂ => ∀ v₁ v₂, SliceContWf (⟨.slice .u8, (v₁, v₂)⟩ :: Gv) Gl Gf r (f₁ v₁) (f₂ v₂)
private theorem bindSlices_wf {V₁ V₂ L₁ L₂ : HareTy → Type} {F₁ F₂ : List HareTy → HareTy → Type}
    (ret t : HareTy) {nm : String} {fs : StructFields} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂}
    {Gf : FnCtx F₁ F₂} {r₁ : V₁ (.struct nm false fs)} {r₂ : V₂ (.struct nm false fs)} (hr : ⟨_,
    (r₁, r₂)⟩ ∈ Gv) : ∀ (ms : List (Sigma fun s : String => Member (s, HareTy.u8.slice) fs))
    (k₁ : SliceCont V₁ L₁ F₁ ret t (ms.map Sigma.fst)) (k₂ : SliceCont V₂ L₂ F₂ ret t (ms.map
    Sigma.fst)), SliceContWf Gv Gl Gf _ k₁ k₂ → HWf Gv Gl Gf (bindSlices r₁ ms k₁) (bindSlices r₂
    ms k₂)
  | [], _, _, hk => hk
  | ⟨_, _⟩ :: r, k₁, k₂, hk => .let_ (.projStruct _ (.var hr)) fun v₁ v₂ =>
      bindSlices_wf ret t (List.mem_cons_of_mem _ hr) r (k₁ v₁) (k₂ v₂) (hk v₁ v₂)
private def applySlices {ret t nm fs} (vs : HVal (.struct nm false fs)) :
    (ms : List (Sigma fun s : String => Member (s, HareTy.u8.slice) fs)) →
    SliceCont HVal Label FnSpec ret t (ms.map Sigma.fst) → HExpr HVal Label FnSpec ret t
  | [], k => k | ⟨_, mem⟩ :: rest, k => applySlices vs rest (k (ValStruct.get vs mem))
private theorem bindSlices_wp (ret t : HareTy) {nm fs ds} {Q : HPost t} {PR : HPost ret} {A m}
    (vs : HVal (.struct nm false fs)) : ∀ (ms : List (Sigma fun s : String => Member (s,
    HareTy.u8.slice) fs)) (k : SliceCont HVal Label FnSpec ret t (ms.map Sigma.fst)), HWp(ret) ds Q
    PR A (applySlices vs ms k) m → HWp(ret) ds Q PR A (bindSlices (V := HVal) vs ms k) m
  | [], _, h => h
  | ⟨_, _⟩ :: r, _, h => by
      simpa [bindSlices, Frontend.Hare.Expr.Wp] using bindSlices_wp ret t vs r _ h
@[expose] public def withReqSlices {V L F ret t} (nm : String) (ns : List String)
    (p : V (slicesReqTy nm ns).ptr)
    (k : SliceCont V L F ret t ((sliceMems ns).map Sigma.fst)) : HExpr V L F ret t :=
  .let_ (.deref (.var p)) fun req => bindSlices req (sliceMems ns) k
private theorem withReqSlices_wf {V₁ V₂ L₁ L₂ : HareTy → Type} {F₁ F₂ : List HareTy → HareTy → Type}
    (ret t : HareTy) {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂} (nm : String)
    (ns : List String) {p₁ : V₁ (slicesReqTy nm ns).ptr} {p₂ : V₂ (slicesReqTy nm ns).ptr}
    (hp : ⟨_, (p₁, p₂)⟩ ∈ Gv) (k₁ : SliceCont V₁ L₁ F₁ ret t ((sliceMems ns).map Sigma.fst))
    (k₂ : SliceCont V₂ L₂ F₂ ret t ((sliceMems ns).map Sigma.fst)) (hk : ∀ r₁ r₂, SliceContWf
    (⟨slicesReqTy nm ns, (r₁, r₂)⟩ :: Gv) Gl Gf _ k₁ k₂) : HWf Gv Gl Gf (withReqSlices nm ns p₁
    k₁) (withReqSlices nm ns p₂ k₂) :=
  .let_ (.deref (.var hp)) fun r₁ r₂ =>
    bindSlices_wf ret t (List.mem_cons_self ..) (sliceMems ns) k₁ k₂ (hk r₁ r₂)
private theorem withReqSlices_wp (ret t : HareTy) {ds Q PR A m} (nm : String) (ns : List String)
    {p : HVal (slicesReqTy nm ns).ptr} {vs : HVal (slicesReqTy nm ns)} {R : MPred} (hm :
    (sliceStructAt p.addr ns vs ⋆ R) m) (k : SliceCont HVal Label FnSpec ret t ((sliceMems ns).map
    Sigma.fst)) (hk : HWp(ret) ds Q PR A (applySlices vs (sliceMems ns) k) m) : HWp(ret) ds Q PR
    A (withReqSlices nm ns p k) m :=
  ⟨vs, loadHare_slicesReq hm, bindSlices_wp ret t vs (sliceMems ns) k hk⟩
private theorem vg0 {s a fs} {vs : Frontend.Hare.ValStruct ((s, a) :: fs)} :
    ValStruct.get vs Member.here = vs.1 := rfl
private theorem vgS {x s t fs} {vs : Frontend.Hare.ValStruct ((s, t) :: fs)}
    (m : Member x fs) : ValStruct.get vs (Member.there m) = ValStruct.get vs.2 m := rfl
local macro "unslice" : tactic =>
  `(tactic| (dsimp only [sliceMems, List.map, applySlices]; repeat (first | erw [vgS] | erw [vg0])))
private theorem rep_add {α : Type} : ∀ a b : Nat, (x : α) →
    List.replicate (a + b) x = List.replicate a x ++ List.replicate b x
  | 0, _, _ => by simp
  | a + 1, b, x => by
      rw [show a + 1 + b = a + b + 1 by omega]; exact congrArg (x :: ·) (rep_add a b x)
private theorem sha256_pad_1blk (msg : Bytes) (hrem : msg.length % 64 ≤ 55) : padMessage msg =
    msg.take (64 * (msg.length / 64)) ++ (msg.drop (64 * (msg.length / 64)) ++ [128] ++
    List.replicate (55 - msg.length % 64) 0 ++ u64ToBEBytes (msg.length * 8)) := by
  have hlt := Nat.mod_lt msg.length (by decide : 0 < 64); rw [padMessage]; dsimp only
  simp only [show (msg.length + 1) % 64 = msg.length % 64 + 1 by omega, show msg.length % 64 + 1 ≤
    56 by omega, ↓reduceIte, show 56 - (msg.length % 64 + 1) = 55 - msg.length % 64 by omega,
    List.append_assoc]
  rw [← List.append_assoc (msg.take _), List.take_append_drop]
private theorem sha256_pad_2blk (msg : Bytes) (hrem : 56 ≤ msg.length % 64) : padMessage msg =
    msg.take (64 * (msg.length / 64)) ++ ((msg.drop (64 * (msg.length / 64)) ++ [128] ++
    List.replicate (63 - msg.length % 64) 0) ++ (List.replicate 56 0 ++
    u64ToBEBytes (msg.length * 8))) := by
  have hlt := Nat.mod_lt msg.length (by decide : 0 < 64)
  have hz : (if (msg.length + 1) % 64 ≤ 56 then 56 - (msg.length + 1) % 64 else
      120 - (msg.length + 1) % 64) = (63 - msg.length % 64) + 56 := by
    by_cases h63 : msg.length % 64 = 63
    · simp [show (msg.length + 1) % 64 = 0 by omega, h63]
    · simp [show (msg.length + 1) % 64 = msg.length % 64 + 1 by omega,
        show ¬ msg.length % 64 + 1 ≤ 56 by omega]; omega
  rw [padMessage]; dsimp only; rw [hz, rep_add]; simp only [List.append_assoc]
  rw [← List.append_assoc (msg.take _), List.take_append_drop]
private theorem chunkBlocks_append64 : ∀ k (pre tail : Bytes), pre.length = 64 * k → chunkBlocks
    (k + tail.length / 64) (pre ++ tail) = chunkBlocks k pre ++ chunkBlocks (tail.length / 64) tail
  | 0, pre, tail, hp => by
      have hn : pre = [] := List.eq_nil_of_length_eq_zero (by simpa using hp)
      subst hn; simp [chunkBlocks]
  | k + 1, pre, tail, hp => by
      have hge : 64 ≤ pre.length := (by omega); rw [Nat.add_right_comm, chunkBlocks]
      simp only [show ¬ (pre ++ tail).length < 64 by simp; omega, ↓reduceIte]
      rw [chunkBlocks]; simp only [show ¬ pre.length < 64 by omega, ↓reduceIte,
        List.take_append_of_le_length hge, List.drop_append_of_le_length hge, List.cons_append,
        chunkBlocks_append64 k (pre.drop 64) tail (by rw [List.length_drop, hp]; omega)]
private theorem chunkBlocks_exact1 (b : Bytes) (hb : b.length = 64) : chunkBlocks 1 b = [b] := by
  rw [chunkBlocks]; simp [hb, List.take_of_length_le (Nat.le_of_eq hb), chunkBlocks]
private theorem zero64_copy_set128 (tail : Bytes) (ht : tail.length < 64) :
    ((tail ++ List.replicate (64 - tail.length) 0).set tail.length 128) =
      tail ++ [128] ++ List.replicate (63 - tail.length) 0 := by
  rw [show 64 - tail.length = 1 + (63 - tail.length) by omega, rep_add, List.set_append_right]
    <;> simp [List.append_assoc]
private theorem sha256_fold_tail (msg blks : Bytes)
    (hpad : padMessage msg = msg.take (64 * (msg.length / 64)) ++ blks) :
    (chunkBlocks (msg.length / 64) (msg.take (64 * (msg.length / 64))) ++
      chunkBlocks (blks.length / 64) blks).foldl compressBytes H0 = sha256 msg := by
  let n := msg.length / 64; let pre := msg.take (64 * n)
  have hpL : pre.length = 64 * n := List.length_take_of_le (Nat.mul_div_le _ _)
  unfold sha256; rw [hpad]; symm; change (chunkBlocks ((pre ++ blks).length / 64) _).foldl _ _ = _
  rw [List.length_append, hpL, Nat.mul_add_div (by decide), chunkBlocks_append64 n pre blks hpL]
private theorem sha256_1blk_eq (msg : Bytes) (hrem : msg.length % 64 ≤ 55) :
    compressBytes ((chunkBlocks (msg.length / 64) (msg.take (64 * (msg.length / 64)))).foldl
      compressBytes H0) (msg.drop (64 * (msg.length / 64)) ++ [128] ++
      List.replicate (55 - msg.length % 64) 0 ++ u64ToBEBytes (msg.length * 8)) =
      sha256 msg := by
  have := Nat.div_add_mod msg.length 64; let blk := msg.drop (64 * (msg.length / 64)) ++ [128] ++
    List.replicate (55 - msg.length % 64) 0 ++ u64ToBEBytes (msg.length * 8)
  have htL : (msg.drop (64 * (msg.length / 64))).length = msg.length % 64 := by simp; omega
  have hbL : blk.length = 64 := by simp [blk, htL, u64ToBEBytes]; omega
  have hfold := sha256_fold_tail msg blk (sha256_pad_1blk msg hrem)
  rw [hbL, show (64 / 64 : Nat) = 1 from rfl, chunkBlocks_exact1 blk hbL, List.foldl_append]
    at hfold; exact hfold
private theorem sha256_2blk_eq (msg : Bytes) (hrem : 56 ≤ msg.length % 64) :
    compressBytes (compressBytes ((chunkBlocks (msg.length / 64)
      (msg.take (64 * (msg.length / 64)))).foldl compressBytes H0)
      (msg.drop (64 * (msg.length / 64)) ++ [128] ++ List.replicate (63 - msg.length % 64) 0))
      (List.replicate 56 0 ++ u64ToBEBytes (msg.length * 8)) = sha256 msg := by
  have hlt := Nat.mod_lt msg.length (by decide : 0 < 64); have := Nat.div_add_mod msg.length 64
  let blk1 := msg.drop (64 * (msg.length / 64)) ++ [128] ++ List.replicate (63 - msg.length % 64) 0
  let blk2 := List.replicate 56 0 ++ u64ToBEBytes (msg.length * 8)
  have htL : (msg.drop (64 * (msg.length / 64))).length = msg.length % 64 := by simp; omega
  have hb1L : blk1.length = 64 := by simp [blk1, htL]; omega
  have hb2L : blk2.length = 64 := by simp [blk2, u64ToBEBytes]
  have hcb2 : chunkBlocks ((blk1 ++ blk2).length / 64) (blk1 ++ blk2) = [blk1, blk2] := by
    simpa [hb1L, hb2L, chunkBlocks_exact1 blk1 hb1L, chunkBlocks_exact1 blk2 hb2L] using
      chunkBlocks_append64 1 blk1 blk2 hb1L
  have hfold := sha256_fold_tail msg (blk1 ++ blk2) (sha256_pad_2blk msg hrem)
  rw [hcb2, List.foldl_append] at hfold; exact hfold
/-! ### 2B. Verified Hare SHA-256 Core & Wrappers -/
private theorem subslice_wp {ret ds PR A m} {Q : HPost (.slice .u8)} {s : SliceVal} {eLo eHi}
    {lo hi : B64} {n : Nat} (hloE : ∀ K m', HWp ds K PR A eLo m' = K lo m') (hhiE : ∀ K m', HWp ds
    K PR A eHi m' = K hi m') (hv : SliceValid s n) (hnw : SliceNoWrap s n) (hlo : lo.toNat ≤
    hi.toNat) (hhi : hi.toNat ≤ n) (hQ : ∀ sub, SliceValid sub (hi.toNat - lo.toNat) → SliceNoWrap
    sub (hi.toNat - lo.toNat) → (0 < hi.toNat - lo.toNat → sub.dataAddr = s.dataAddr + b64
    lo.toNat) → Q sub m) : HWp(ret) ds Q PR A (.subslice (.var s) eLo eHi) m := by
  simp only [Frontend.Hare.Expr.Wp]; rw [hloE, hhiE]
  simp only [hlo, Nat.le_trans hhi (Nat.le_of_eq hv.1), and_self, ↓reduceIte]
  have hsv := subslice_valid hv hnw hlo hhi; dsimp only at hsv; cases hd : s.data
  · simp only [hd] at hsv
    have h0 : n = 0 := by by_cases hn : n = 0; exact hn; have := hv.2.2.2 hn; simp [hd] at this
    exact ⟨BitVec.eq_of_toNat_eq (by simp; omega), BitVec.eq_of_toNat_eq (by simp; omega),
      hQ _ hsv.1 hsv.2.1 (fun h => absurd h (by omega))⟩
  · rename_i p; simp only [hd, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hsv
    have hstr : HareTy.u8.stride = 1 := by decide
    simp only [hstr, Nat.mul_one, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact hQ _ hsv.1 hsv.2.1 (fun h => (hsv.2.2 h).trans (by simp))
private theorem hare_wp_const {ret a ds K PR A m} (v : HVal a) :
    HWp(ret) ds K PR A (.const v) m ↔ K v m := Iff.rfl
private theorem hare_wp_let {ret a b ds Q PR A m} (e : HExpr HVal Label FnSpec ret a)
    (k : HVal a → HExpr HVal Label FnSpec ret b) :
    HWp ds Q PR A (.let_ e k) m ↔ HWp ds (fun x m' => HWp ds Q PR A (k x) m') PR A e m := Iff.rfl
private theorem hare_wp_let_pure {ret a b ds Q PR A m} {v : HVal a} (e)
    (h : ∀ K m', HWp ds K PR A e m' = K v m') (k : HVal a → HExpr HVal Label FnSpec ret b) :
    HWp ds Q PR A (.let_ e k) m ↔ HWp ds Q PR A (k v) m := by
  change HWp ds (fun x m' => HWp ds Q PR A (k x) m') PR A e m ↔ _; rw [h]
private theorem hare_wp_if_cmp_size {o : HareCmp} {ret outTy ds Q PR A m} {x y : B64} (ea eb)
    (thn els : HExpr HVal Label FnSpec ret outTy) (ha : ∀ K m', HWp ds K PR A ea m' = K x m')
    (hb : ∀ K m', HWp ds K PR A eb m' = K y m') : HWp ds Q PR A (.if_ (.binop (.intCmp o .size) ea
    eb) thn els) m ↔ ((o.evalBits false x y = true → HWp ds Q PR A thn m) ∧
    (o.evalBits false x y = false → HWp ds Q PR A els m)) := by
  change HWp ds (fun a m₁ => HWp ds (fun b m₂ => _) PR A eb m₁) PR A ea m ↔ _; rw [ha, hb]; rfl
private theorem bv64_ofNat_toNat {k : Nat} (h : k < 2 ^ 64) : (b64 k).toNat = k := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
private theorem hare_guard_lt_wp {ret outTy ds Q PR A m} {x y : B64} (ea eb) (thn els : HExpr HVal
    Label FnSpec ret outTy) (ha : ∀ K m', HWp ds K PR A ea m' = K x m') (hb : ∀ K m', HWp ds K PR A
    eb m' = K y m') (ht : x.toNat < y.toNat → HWp ds Q PR A thn m) (he : y.toNat ≤ x.toNat → HWp ds
    Q PR A els m) : HWp ds Q PR A (.if_ (.binop (.intCmp .lt .size) ea eb) thn els) m := by
  rw [hare_wp_if_cmp_size _ _ _ _ ha hb]; simp only [HareCmp.evalBits, BitVec.ult]
  exact ⟨fun h => ht (by simpa using h), fun h => he (Nat.not_lt.mp (by simpa using h))⟩
private theorem hare_guard_ne_wp {ret outTy ds Q PR A m} {x y : B64} (ea eb) (thn els : HExpr HVal
    Label FnSpec ret outTy) (ha : ∀ K m', HWp ds K PR A ea m' = K x m') (hb : ∀ K m', HWp ds K PR
    A eb m' = K y m') (ht : x.toNat ≠ y.toNat → HWp ds Q PR A thn m) (he : x.toNat = y.toNat → HWp
    ds Q PR A els m) : HWp ds Q PR A (.if_ (.binop (.intCmp .ne .size) ea eb) thn els) m := by
  rw [hare_wp_if_cmp_size _ _ _ _ ha hb]; simp only [HareCmp.evalBits, bne_iff_ne, ne_eq]
  exact ⟨fun h => ht fun h' => h (BitVec.eq_of_toNat_eq h'),
    fun h => he (congrArg BitVec.toNat (by simpa using h))⟩
private theorem hare_slice_lt_err {ds Q A m} {s : SliceVal} {n k : Nat} (c : BitVec 8) (els)
    (hv : SliceValid s n) (hk : k < 2 ^ 64)
    (hLt : n < k → unwind ds.length ds (fun m' => Q (retErrVal c) m') m)
    (hGe : k ≤ n → HWp ds Q Q A els m) : HWp(hareCryptoRes) ds Q Q A (.if_ (.binop (.intCmp
    .lt .size) (.sliceLen (.var (t := .slice .u8) s)) (.const (b64 k))) (retErr c) els) m :=
  hare_guard_lt_wp _ _ _ els rfl2 rfl2
    (fun h => retErr_wp (hLt (by rwa [hv.1.symm, bv64_ofNat_toNat hk] at h)))
    (fun h => hGe (by rwa [hv.1.symm, bv64_ofNat_toNat hk] at h))
private theorem hare_slice_gt_err {ds Q A m} {s : SliceVal} {n k : Nat} (c : BitVec 8) (els)
    (hv : SliceValid s n) (hk : k < 2 ^ 64)
    (hGt : k < n → unwind ds.length ds (fun m' => Q (retErrVal c) m') m)
    (hLe : n ≤ k → HWp ds Q Q A els m) : HWp(hareCryptoRes) ds Q Q A (.if_ (.binop (.intCmp
    .lt .size) (.const (b64 k)) (.sliceLen (.var (t := .slice .u8) s))) (retErr c) els) m :=
  hare_guard_lt_wp _ _ _ els rfl2 rfl2
    (fun h => retErr_wp (hGt (by rwa [hv.1.symm, bv64_ofNat_toNat hk] at h)))
    (fun h => hLe (by rwa [hv.1.symm, bv64_ofNat_toNat hk] at h))
private theorem hare_slice_ne_err {ds Q A m} {s : SliceVal} {n k : Nat} (c : BitVec 8) (els)
    (hv : SliceValid s n) (hk : k < 2 ^ 64)
    (hNe : n ≠ k → unwind ds.length ds (fun m' => Q (retErrVal c) m') m)
    (hEq : n = k → HWp ds Q Q A els m) : HWp(hareCryptoRes) ds Q Q A (.if_ (.binop (.intCmp
    .ne .size) (.sliceLen (.var (t := .slice .u8) s)) (.const (b64 k))) (retErr c) els) m :=
  hare_guard_ne_wp _ _ _ els rfl2 rfl2
    (fun h => retErr_wp (hNe (by rwa [hv.1.symm, bv64_ofNat_toNat hk] at h)))
    (fun h => hEq (by rwa [hv.1.symm, bv64_ofNat_toNat hk] at h))
private theorem hare_wp_let_div_size {ret b ds Q PR A m} (x y : B64) (ea eb) (k : B64 → HExpr HVal
    Label FnSpec ret b) (ha : ∀ K m', HWp ds K PR A ea m' = K x m') (hb : ∀ K m', HWp ds K PR A eb
    m' = K y m') (hy : y ≠ 0) (hk : HWp ds Q PR A (k (x / y)) m) :
    HWp ds Q PR A (.let_ (.binop (.div .size) ea eb) k) m := by
  change HWp ds (fun a m₁ => HWp ds (fun b m₂ => divWp .size a b
    (fun r => HWp ds Q PR A (k r) m₂)) PR A eb m₁) PR A ea m; rw [ha, hb]; exact ⟨hy, hk⟩
private theorem hare_wp_let_sliceStore_u8 {ret outTy ds Q PR A m} (s : SliceVal) (idx : B64)
    (v : BitVec 8) (k : PUnit → HExpr HVal Label FnSpec ret outTy) (hlt : idx.toNat < s.len.toNat)
    (p : NonNullPtr) (hp : s.data = some p) (hs : storeOkHare m .u8 (p.addr + b64 (idx.toNat *
      HareTy.u8.stride)) v ∧ HWp ds Q PR A (k ()) (storeMemHare m .u8 (p.addr + b64 (idx.toNat *
      HareTy.u8.stride)) v)) :
    HWp ds Q PR A (.let_ (.sliceStore (.var s) (.var idx) (.const (t := .u8) v)) k) m := by
  change if idx.toNat < s.len.toNat then ∃ p, s.data = some p ∧ _ else A .indexOob m
  simp only [hlt, ↓reduceIte]; exact ⟨p, hp, hs⟩
private theorem sha256State_le_len (s : Crypto.Sha256.State) : s.toLEBytes.length = 32 := by
  simp [Crypto.Sha256.State.toLEBytes, Crypto.Sha256.State.toWords, wordToLEBytes]
private theorem sha256Digest_length (bs : Bytes) : (sha256Digest bs).length = 32 := by
  simp [sha256Digest, Crypto.Sha256.State.toBEBytes, Crypto.Sha256.State.toWords,
    Crypto.Sha256.wordToBEBytes]
private theorem split_prefix_At (p : B64) (bs : Bytes) {k : Nat} (hk : k ≤ bs.length)
    (h64 : bs.length ≤ 2 ^ 64) : EA(bs, p) = (EA(bs.take k, p) ⋆ EA(bs.drop k, p + b64 k)) := by
  have h := eq_append_At p (bs.take k) (bs.drop k)
    (by rw [List.length_take_of_le hk, List.length_drop]; omega)
  rwa [List.take_append_drop, List.length_take_of_le hk] at h
private theorem subslice_prefix_wp {ret ds PR A m} {Q : HPost (.slice .u8)} {s : SliceVal}
    {eLo eHi} {bs : Bytes} (R : MPred) (k : Nat) (hLo : ∀ K m', HWp ds K PR A eLo m' = K 0#64 m')
    (hHi : ∀ K m', HWp ds K PR A eHi m' = K (b64 k) m') (hv : SliceValid s bs.length)
    (hnw : SliceNoWrap s bs.length) (hk : k ≤ bs.length) (hk0 : 0 < k)
    (hm : (EA(bs, s.dataAddr) ⋆ R) m) (hQ : ∀ sub, SliceValid sub k → SliceNoWrap sub k →
      sub.dataAddr = s.dataAddr → (EA(bs.take k, sub.dataAddr) ⋆ EA(bs.drop k, s.dataAddr + b64 k)
      ⋆ R) m → Q sub m) : HWp(ret) ds Q PR A (.subslice (.var s) eLo eHi) m := by
  have hk64 : k < 2 ^ 64 := Nat.lt_of_le_of_lt hk hv.2.2.1
  refine subslice_wp hLo hHi hv hnw (Nat.zero_le _) (by rw [bv64_ofNat_toNat hk64]; exact hk)
    fun sub hsv hsnw hsA => ?_
  rw [show (0#64 : B64).toNat = 0 from rfl, bv64_ofNat_toNat hk64, Nat.sub_zero] at hsv hsnw hsA
  have hA := hsA (by omega); simp only [BitVec.add_zero] at hA
  have hsp := split_prefix_At s.dataAddr bs hk (Nat.le_of_lt hv.2.2.1)
  rw [hsp, show EA(bs.take k, s.dataAddr) = EA(bs.take k, sub.dataAddr) from hA ▸ rfl] at hm
  exact hQ sub hsv hsnw hA (sep_ac hm)
private theorem hareCopy0_wp {ret : HareTy} {ds PR A m} {Q : HPost .void} {dst src : SliceVal}
    {dstBs srcBs : Bytes} {R : MPred} (dOff n : Nat) (hdv : SliceValid dst dstBs.length)
    (hsv : SliceValid src srcBs.length) (hd : dOff + n ≤ dstBs.length) (hs : n ≤ srcBs.length)
    (hm : (EA(dstBs, dst.dataAddr) ⋆ EA(srcBs, src.dataAddr) ⋆ R) m) (hQ : ∀ m', (EA(dstBs.take dOff
    ++ srcBs.take n ++ dstBs.drop (dOff + n), dst.dataAddr) ⋆ EA(srcBs, src.dataAddr) ⋆ R) m' →
    Q () m') : HWp(ret) ds Q PR A (hareCopyExpr dst src (b64 dOff) 0#64 (b64 n)) m := by
  have hd64 := Nat.lt_of_le_of_lt hd hdv.2.2.1; have hn64 := Nat.lt_of_le_of_lt hs hsv.2.2.1
  have hdB : (b64 dOff).toNat = dOff := bv64_ofNat_toNat (by omega)
  have hnB : (b64 n).toNat = n := bv64_ofNat_toNat hn64
  refine hareCopyExpr_wp hdv hsv (by rw [hdB, hnB]; exact hd) (by
    rw [show (0#64 : B64).toNat = 0 from rfl, hnB]; omega) hm fun m' hm' => ?_
  rw [show (0#64 : B64).toNat = 0 from rfl, hdB, hnB, List.drop_zero] at hm'; exact hQ m' hm'
private theorem hareZeroExact_wp {ret : HareTy} {ds PR A m} {Q : HPost .void} {z : SliceVal}
    {bs : Bytes} {R : MPred} (n : Nat) (hz : SliceValid z bs.length) (hb : bs.length = n)
    (hn64 : n < 2 ^ 64) (hm : (EA(bs, z.dataAddr) ⋆ R) m)
    (hQ : ∀ m', (EA(List.replicate n 0, z.dataAddr) ⋆ R) m' → Q () m') :
    HWp(ret) ds Q PR A (hareZeroExpr z (b64 n)) m := by
  refine hareZeroExpr_wp hz (by rw [bv64_ofNat_toNat hn64, hb]; exact Nat.le_refl _)
    hm fun m' hm' => ?_
  rw [bv64_ofNat_toNat hn64, List.drop_of_length_le (by rw [hb]; exact Nat.le_refl _),
    List.append_nil] at hm'
  exact hQ m' hm'
private theorem eq_At_split5 {p : B64} {a b c d e : Bytes} (ha : a.length = 32)
    (hb : b.length = 32) (hc : c.length = 64) (hd : d.length = 64) (hle : 192 + e.length ≤ 2 ^ 64) :
    EA(a ++ b ++ c ++ d ++ e, p) = (EA(a, p) ⋆ EA(b, p + 32#64) ⋆
      EA(c, p + 64#64) ⋆ EA(d, p + 128#64) ⋆ EA(e, p + 192#64)) := by
  simp only [List.append_assoc]
  rw [eq_append_At p a _ (by simp [ha, hb, hc, hd]; omega), ha, eq_append_At (p + 32#64) b _
    (by simp [hb, hc, hd]; omega), hb, eq_append_At (p + 32#64 + 32#64) c _
    (by simp [hc, hd]; omega), hc, eq_append_At (p + 32#64 + 32#64 + 64#64) d e
    (by simp [hd]; omega), hd, show p + 32#64 + 32#64 = p + 64#64 by rw [BitVec.add_assoc]; rfl,
    show p + 64#64 + 64#64 = p + 128#64 by rw [BitVec.add_assoc]; rfl,
    show p + 128#64 + 64#64 = p + 192#64 by rw [BitVec.add_assoc]; rfl,
    show b64 32 = 32#64 from rfl, show b64 64 = 64#64 from rfl]; simp only [sep_assoc]
private theorem sha256_work192_split (p : B64) (bs : Bytes) (hw : 192 ≤ bs.length)
    (h64 : bs.length ≤ 2 ^ 64) : (bs.take 32).length = 32 ∧ ((bs.drop 32).take 32).length = 32 ∧
      ((bs.drop 64).take 64).length = 64 ∧ ((bs.drop 128).take 64).length = 64 ∧ EA(bs, p) =
      (EA(bs.take 32, p) ⋆ EA((bs.drop 32).take 32, p + 32#64) ⋆ EA((bs.drop 64).take 64, p +
      64#64) ⋆ EA((bs.drop 128).take 64, p + 128#64) ⋆ EA(bs.drop 192, p + 192#64)) := by
  have h0 : (bs.take 32).length = 32 := List.length_take_of_le (by omega)
  have h1 : ((bs.drop 32).take 32).length = 32 := List.length_take_of_le (by simp; omega)
  have h2 : ((bs.drop 64).take 64).length = 64 := List.length_take_of_le (by simp; omega)
  have h3 : ((bs.drop 128).take 64).length = 64 := List.length_take_of_le (by simp; omega)
  have hsp := eq_At_split5 (p := p) h0 h1 h2 h3 (by simp; omega : 192 + (bs.drop 192).length ≤ _)
  have hwFull : bs.take 32 ++ (bs.drop 32).take 32 ++ (bs.drop 64).take 64 ++ (bs.drop
      128).take 64 ++ bs.drop 192 = bs := by
    simp only [List.append_assoc]; rw [show bs.drop 192 = (bs.drop 128).drop 64 by simp,
      List.take_append_drop, show bs.drop 128 = (bs.drop 64).drop 64 by simp, List.take_append_drop,
      show bs.drop 64 = (bs.drop 32).drop 32 by simp, List.take_append_drop, List.take_append_drop]
  rw [hwFull] at hsp; exact ⟨h0, h1, h2, h3, hsp⟩
@[expose] public def sha256CompressBlockExpr {V L F ret} (compress : F sha256CompressDecl.as
    sha256CompressDecl.r) (dstSt curSt blk wrk : V (.slice .u8)) : HExpr V L F ret .void := .let_
    (.call compress (.cons (.sliceData (.var dstSt)) (.cons (.sliceData (.var curSt)) (.cons
    (.sliceData (.var blk)) (.cons (.sliceData (.var wrk)) .nil))))) fun _ => .const ()
private theorem sha256CompressBlockExpr_wf {V₁ V₂ L₁ L₂ F₁ F₂ ret} {Gv : VarCtx V₁ V₂} {Gl :
    LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂} {c₁ : F₁ sha256CompressDecl.as sha256CompressDecl.r} {c₂ :
    F₂ sha256CompressDecl.as sha256CompressDecl.r} {d₁ cur₁ b₁ w₁ d₂ cur₂ b₂ w₂ : _}
    (hc : ⟨(sha256CompressDecl.as, sha256CompressDecl.r), c₁, c₂⟩ ∈ Gf) (hd : ⟨.slice .u8, (d₁,
    d₂)⟩ ∈ Gv) (hcur : ⟨.slice .u8, (cur₁, cur₂)⟩ ∈ Gv) (hb : ⟨.slice .u8, (b₁, b₂)⟩ ∈ Gv)
    (hw : ⟨.slice .u8, (w₁, w₂)⟩ ∈ Gv) : HWf Gv Gl Gf (sha256CompressBlockExpr (ret := ret) c₁ d₁
    cur₁ b₁ w₁) (sha256CompressBlockExpr (ret := ret) c₂ d₂ cur₂ b₂ w₂) :=
  .let_ (.call hc (.cons (.sliceData (.var hd)) (.cons (.sliceData (.var hcur)) (.cons (.sliceData
    (.var hb)) (.cons (.sliceData (.var hw)) .nil))))) fun _ _ => .const (t := .void) ()
private theorem sha256CompressBlockExpr_wp {ret ds Q PR A m} {dst cur blk wrk : SliceVal} {out0
    blkBs wrk0 : Bytes} {init : Crypto.Sha256.State} {R : MPred} (hoL : out0.length = 32)
    (hbL : blkBs.length = 64) (hwL : wrk0.length = 64) (hm : (EA(out0, dst.dataAddr) ⋆
    EA(init.toLEBytes, cur.dataAddr) ⋆ EA(blkBs, blk.dataAddr) ⋆ EA(wrk0, wrk.dataAddr) ⋆ R) m)
    (hQ : ∀ (wrk' : Bytes) m', wrk'.length = 64 → (EA((compressBytes init blkBs).toLEBytes,
    dst.dataAddr) ⋆ EA(init.toLEBytes, cur.dataAddr) ⋆ EA(blkBs, blk.dataAddr) ⋆ EA(wrk',
    wrk.dataAddr) ⋆ R) m' → Q () m') :
    HWp(ret) ds Q PR A (sha256CompressBlockExpr sha256CompressHSpec dst cur blk wrk) m :=
  ⟨_, A, ⟨init, out0, blkBs, wrk0, R, hoL, hbL, hwL, hm, fun w m' hw hm' => hQ w m' hw hm'⟩,
    fun _ _ h => h, fun _ _ h => h⟩
private theorem sha256StepBlock_wp {ret ds PR A m} {Q : HPost .void} {stA stB blk wrk : SliceVal}
    {curSt : Crypto.Sha256.State} {stBk blkBs wrkK : Bytes} {R : MPred} (hstAv : SliceValid stA 32)
    (hstBv : SliceValid stB 32) (hsbL : stBk.length = 32) (hblkL : blkBs.length = 64)
    (hwkL : wrkK.length = 64) (hm : (EA(stBk, stB.dataAddr) ⋆ EA(curSt.toLEBytes, stA.dataAddr) ⋆
    EA(blkBs, blk.dataAddr) ⋆ EA(wrkK, wrk.dataAddr) ⋆ R) m) (hQ : ∀ (wrk' : Bytes) m', wrk'.length
    = 64 → let ns := compressBytes curSt blkBs
      (EA(ns.toLEBytes, stA.dataAddr) ⋆ EA(ns.toLEBytes, stB.dataAddr) ⋆ EA(blkBs, blk.dataAddr) ⋆
      EA(wrk', wrk.dataAddr) ⋆ R) m' → Q () m') : HWp(ret) ds Q PR A (.let_
    (sha256CompressBlockExpr sha256CompressHSpec stB stA blk wrk) fun _ => hareCopyExpr stA stB
    0#64 0#64 32#64) m := by
  rw [hare_wp_let]; refine sha256CompressBlockExpr_wp (out0 := stBk) (init := curSt)
    (blkBs := blkBs) (wrk0 := wrkK) (R := R) hsbL hblkL hwkL hm fun wrk' m1 hwk' hm1 => ?_
  have hcurL := sha256State_le_len curSt
  have hnextL := sha256State_le_len (compressBytes curSt blkBs)
  refine hareCopy0_wp 0 32 (dstBs := curSt.toLEBytes)
    (srcBs := (compressBytes curSt blkBs).toLEBytes)
    (R := EA(blkBs, blk.dataAddr) ⋆ EA(wrk', wrk.dataAddr) ⋆ R) (by simpa [hcurL] using hstAv)
    (by simpa [hnextL] using hstBv) (by simp [hcurL]) (by simp [hnextL]) (by sep_ac hm1)
    fun m2 hm2 => ?_
  simp only [List.take_zero, List.nil_append, Nat.zero_add, List.take_of_length_le
    (Nat.le_of_eq hnextL), List.drop_of_length_le (Nat.le_of_eq hcurL), List.append_nil] at hm2
  exact hQ wrk' m2 hwk' (sep_ac hm2)
private theorem sha256StepBlockLet_wp {ret b ds} {Q : HPost b} {PR A m} {stA stB blk wrk :
    SliceVal} {curSt : Crypto.Sha256.State} {stBk blkBs wrkK : Bytes} {R : MPred} {k : HExpr HVal
    Label FnSpec ret b} (hstAv : SliceValid stA 32) (hstBv : SliceValid stB 32) (hsbL : stBk.length
    = 32) (hblkL : blkBs.length = 64) (hwkL : wrkK.length = 64) (hm : (EA(stBk, stB.dataAddr) ⋆
    EA(curSt.toLEBytes, stA.dataAddr) ⋆ EA(blkBs, blk.dataAddr) ⋆ EA(wrkK, wrk.dataAddr) ⋆ R) m)
    (hQ : ∀ (wrk' : Bytes) m', wrk'.length = 64 → let ns := compressBytes curSt blkBs
      (EA(ns.toLEBytes, stA.dataAddr) ⋆ EA(ns.toLEBytes, stB.dataAddr) ⋆ EA(blkBs, blk.dataAddr) ⋆
      EA(wrk', wrk.dataAddr) ⋆ R) m' → HWp(ret) ds Q PR A k m') : HWp(ret) ds Q PR A (.let_
    (sha256CompressBlockExpr sha256CompressHSpec stB stA blk wrk) fun _ => .let_ (hareCopyExpr stA
    stB 0#64 0#64 32#64) fun _ => k) m := by
  change HWp(ret) ds (fun _ m' => HWp(ret) ds Q PR A k m') PR A (.let_ (sha256CompressBlockExpr
    sha256CompressHSpec stB stA blk wrk) fun _ => hareCopyExpr stA stB 0#64 0#64 32#64) m
  exact sha256StepBlock_wp hstAv hstBv hsbL hblkL hwkL hm hQ
@[expose] public def sha256TailExpr {V L F} (compress : F sha256CompressDecl.as
    sha256CompressDecl.r) (stA stB blk wrk out msg work : V (.slice .u8))
    (c0 c32 c56 c64 nblks : V .size) : HExpr V L F hareCryptoRes hareCryptoRes :=
  .let_ (.binop (.mul .size) (.var nblks) (.var c64)) fun preLen =>
  .let_ (.binop (.sub .size) (.sliceLen (.var msg)) (.var preLen)) fun rem => .let_
  (hareZeroExpr blk c64) fun _ => .let_ (hareCopyExpr blk msg c0 preLen rem) fun _ => .let_
  (.sliceStore (.var blk) (.var rem) (.const (t := .u8) 128#8)) fun _ => .let_ (.if_ (.binop
  (.intCmp .lt .size) (.const 55#64) (.var rem)) (.let_ (sha256CompressBlockExpr compress stB stA
  blk wrk) fun _ => .let_ (hareCopyExpr stA stB c0 c0 c32) fun _ => hareZeroExpr blk c64) (.const
  ())) fun _ => .let_ (.binop (.mul .size) (.sliceLen (.var msg)) (.const 8#64)) fun bitLen =>
  .let_ (hareWriteU64BEExpr blk c56 bitLen) fun _ => .let_ (sha256CompressBlockExpr compress stB
  stA blk wrk) fun _ => .let_ (hareLe32ToBe4Expr out stB) fun _ => .let_ (.const (t := .size)
  192#64) fun c192 => .let_ (hareZeroExpr work c192) fun _ => retOk
@[expose] public def sha256CoreExpr {V L F} (compress : F sha256CompressDecl.as
    sha256CompressDecl.r) (out msg work : V (.slice .u8)) :
    HExpr V L F hareCryptoRes hareCryptoRes :=
  .if_ (.binop (.intCmp .lt .size) (.sliceLen (.var work)) (.const 192#64)) (retErr errSmallBuf)
  <| .if_ (.binop (.intCmp .lt .size) (.sliceLen (.var out)) (.const 32#64)) (retErr errSmallBuf)
  <| .if_ (.binop (.intCmp .lt .size) (.const 2305843009213693951#64) (.sliceLen (.var msg)))
    (retErr errMsgTooLong)
  <| .let_ (.subslice (.var work) (.const 0#64) (.const 32#64)) fun stA => .let_ (.subslice (.var
  work) (.const 32#64) (.const 64#64)) fun stB => .let_ (.subslice (.var work) (.const 64#64)
  (.const 128#64)) fun blk => .let_ (.subslice (.var work) (.const 128#64) (.const 192#64)) fun wrk
  => .let_ (.const (t := .size) 0#64) fun c0 => .let_ (.const (t := .size) 32#64) fun c32 => .let_
  (.const (t := .size) 56#64) fun c56 => .let_ (.const (t := .size) 64#64) fun c64 => .let_
  (hareStoreConstExpr stA 0 H0.toLEBytes) fun _ => .let_ (.binop (.div .size) (.sliceLen (.var msg))
  (.var c64)) fun nblks => .let_ (hareForLoop nblks fun iv => .let_ (.binop (.mul .size) (.var iv)
  (.var c64)) fun off => .let_ (.binop (.add .size) (.var off) (.var c64)) fun offEnd => .let_
  (.subslice (.var msg) (.var off) (.var offEnd)) fun mblk => .let_ (sha256CompressBlockExpr
  compress stB stA mblk wrk) fun _ => hareCopyExpr stA stB c0 c0 c32) fun _ => sha256TailExpr
  compress stA stB blk wrk out msg work c0 c32 c56 c64 nblks
public abbrev shaCoreSig : List HareTy := [.slice .u8, .slice .u8, .slice .u8]
@[expose] public def sha256CoreSpec : FnSpec shaCoreSig hareCryptoRes :=
  fun (out, msg, work, ()) m Q _ => ∃ (out0 msgBs workBs : Bytes) (R : MPred), SliceValid out
    out0.length ∧ SliceValid msg msgBs.length ∧ SliceNoWrap msg msgBs.length ∧ SliceValid work
    workBs.length ∧ SliceNoWrap work workBs.length ∧ (EA(out0, out.dataAddr) ⋆ EA(msgBs,
      msg.dataAddr) ⋆ EA(workBs, work.dataAddr) ⋆ R) m ∧ ∀ m' out' work',
      errOr Q m (out' = sha256Digest msgBs ++ out0.drop 32 → work' = List.replicate 192 0 ++
          workBs.drop 192 → (EA(out', out.dataAddr) ⋆ EA(msgBs, msg.dataAddr) ⋆
          EA(work', work.dataAddr) ⋆ R) m' → Q retOkVal m')
        (if workBs.length < 192 then some errSmallBuf else if out0.length < 32 then some
          errSmallBuf else if 2305843009213693951 < msgBs.length then some errMsgTooLong else none)
local macro "hwf" : tactic => `(tactic| (repeat (first
  | exact .const (t := .void) () | exact .const _ | exact .var (by simp [List.mem_cons, *])
  | refine withReqSlices_wf _ _ _ _ (by simp [List.mem_cons, *]) _ _ (fun _ _ => ?_)
  | refine hareForLoop_wf (by simp [List.mem_cons, *]) _ _ (fun _ _ _ _ _ _ => ?_)
  | exact hareZeroExpr_wf (by simp [List.mem_cons, *]) (by simp [List.mem_cons, *])
  | exact hareCopyExpr_wf (by simp [List.mem_cons, *]) (by simp [List.mem_cons, *])
      (by simp [List.mem_cons, *]) (by simp [List.mem_cons, *]) (by simp [List.mem_cons, *])
  | exact hareLe32ToBe4Expr_wf (by simp [List.mem_cons, *]) (by simp [List.mem_cons, *])
  | exact hareWriteU64BEExpr_wf (by simp [List.mem_cons, *]) (by simp [List.mem_cons, *])
      (by simp [List.mem_cons, *]) | exact hareStoreConstExpr_wf (by simp [List.mem_cons, *]) _ _
  | exact sha256CompressBlockExpr_wf (by simp [List.mem_cons, *]) (by simp [List.mem_cons, *])
      (by simp [List.mem_cons, *]) (by simp [List.mem_cons, *]) (by simp [List.mem_cons, *])
  | exact retOk_wf | exact retErr_wf _ | refine .let_ ?_ (fun _ _ => ?_) | refine .if_ ?_ ?_ ?_
  | refine .sliceLen ?_ | refine .sliceData ?_ | refine .sliceIndex ?_ ?_
  | refine .sliceStore ?_ ?_ ?_ | refine .subslice ?_ ?_ ?_ | refine .deref ?_ | refine .ret ?_
  | refine .binop _ ?_ ?_ | refine .cast _ ?_ | refine Frontend.Hare.Expr.tryProp_wf _ ?_
  | refine .cons ?_ ?_ | exact .nil | intro _ | refine .call (by simp [List.mem_cons, *]) ?_
  | refine .defer_ (by exact hareZeroExpr_noRet _ _) (by exact hareZeroExpr_noRet _ _) ?_ ?_)))
private theorem sha256CoreExpr_wf {V₁ V₂ L₁ L₂ F₁ F₂} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂}
    {Gf : FnCtx F₁ F₂} {c₁ : F₁ sha256CompressDecl.as sha256CompressDecl.r} {c₂ : F₂
    sha256CompressDecl.as sha256CompressDecl.r} {o₁ m₁ w₁ : V₁ (.slice .u8)} {o₂ m₂ w₂ : V₂ (.slice
    .u8)} (hc : ⟨(sha256CompressDecl.as, sha256CompressDecl.r), c₁, c₂⟩ ∈ Gf) (ho : ⟨.slice .u8,
    (o₁, o₂)⟩ ∈ Gv) (hm : ⟨.slice .u8, (m₁, m₂)⟩ ∈ Gv) (hw : ⟨.slice .u8, (w₁, w₂)⟩ ∈ Gv) : HWf
    Gv Gl Gf (sha256CoreExpr c₁ o₁ m₁ w₁) (sha256CoreExpr c₂ o₂ m₂ w₂) := by
  dsimp only [sha256CoreExpr, sha256TailExpr]; hwf
private theorem mul64_bv64 (k : Nat) (hk : 64 * k + 64 < 2 ^ 64) :
    (b64 k * 64#64).toNat = 64 * k ∧ (b64 k * 64#64 + 64#64).toNat = 64 * k + 64 :=
  have h1 : (b64 k * 64#64).toNat = 64 * k := by
    rw [BitVec.toNat_mul, bv64_ofNat_toNat (by omega), bv64_ofNat_toNat (by decide),
      Nat.mod_eq_of_lt (by omega)]; omega
  ⟨h1, by rw [BitVec.toNat_add, h1, bv64_ofNat_toNat (by decide), Nat.mod_eq_of_lt hk]⟩
private theorem sha256_tail_wp {Q : HPost hareCryptoRes} {A : HAbortPost} {stA stB blk wrk out msg
    work : HVal (.slice .u8)} {nblks : Nat} {baseSt : Crypto.Sha256.State} {w2 stB2 wrk2 out0 msgBs
    workBs : Bytes} {R : MPred} {m2 : Mem 64} (hov : SliceValid out out0.length) (hmv : SliceValid
    msg msgBs.length) (hwv : SliceValid work workBs.length) (hstAv : SliceValid stA 32) (hstBv :
    SliceValid stB 32) (hblkv : SliceValid blk 64) (hoGe : 32 ≤ out0.length) (hwGe : 192 ≤
    workBs.length) (hmL : msg.len.toNat = msgBs.length) (hmLeMax : msgBs.length ≤
    2305843009213693951) (hstAA' : stA.dataAddr = work.dataAddr) (hstBA' : stB.dataAddr =
    work.dataAddr + 32#64) (hblkA' : blk.dataAddr = work.dataAddr + 64#64) (hwrkA' : wrk.dataAddr =
    work.dataAddr + 128#64) (hw2L : w2.length = 64) (hstB2L : stB2.length = 32) (hwrk2L :
    wrk2.length = 64) (hnblks : nblks = msgBs.length / 64) (hbaseEq : baseSt = (chunkBlocks nblks
    (msgBs.take (64 * nblks))).foldl compressBytes H0) (hm2 : (EA(baseSt.toLEBytes, stA.dataAddr) ⋆
    EA(stB2, stB.dataAddr) ⋆ EA(w2, blk.dataAddr) ⋆ EA(wrk2, wrk.dataAddr) ⋆ EA(msgBs,
    msg.dataAddr) ⋆ EA(workBs.drop 192, work.dataAddr + 192#64) ⋆ EA(out0, out.dataAddr) ⋆ R) m2)
    (hQok : ∀ (m' : Mem 64) (out' work' : Bytes), out' = sha256Digest msgBs ++ out0.drop 32 →
      work' = List.replicate 192 0 ++ workBs.drop 192 → (EA(out', out.dataAddr) ⋆ EA(msgBs,
      msg.dataAddr) ⋆ EA(work', work.dataAddr) ⋆ R) m' → Q retOkVal m') :
    HWp(hareCryptoRes) [] Q Q A (sha256TailExpr sha256CompressHSpec stA stB blk wrk out msg work
      0#64 32#64 56#64 64#64 (b64 nblks)) m2 := by
  have hPreLe : 64 * nblks ≤ msgBs.length := by rw [hnblks]; exact Nat.mul_div_le msgBs.length 64
  have hpreNat := (mul64_bv64 nblks (by omega)).1
  have hpreEq : 64 * nblks = 64 * (msgBs.length / 64) := by rw [hnblks]
  have hremNat : (msg.len - b64 nblks * 64#64).toNat = msgBs.length % 64 := by
    have := Nat.div_add_mod msgBs.length 64; rw [BitVec.toNat_sub_of_le
      (by rw [BitVec.le_def, hpreNat, hmL]; exact hPreLe), hpreNat, hmL, hnblks]; omega
  let tail := msgBs.drop (64 * (msgBs.length / 64))
  have htailL : tail.length = msgBs.length % 64 := by
    have := Nat.div_add_mod msgBs.length 64; simp [tail]; omega
  dsimp only [sha256TailExpr]; repeat rw [hare_wp_let_pure _ rfl2]; rw [hare_wp_let]
  let Rtail : MPred := EA(workBs.drop 192, work.dataAddr + 192#64) ⋆ EA(out0, out.dataAddr) ⋆
    EA(msgBs, msg.dataAddr) ⋆ R
  apply hareZeroExact_wp 64 (bs := w2) (R := EA(baseSt.toLEBytes, stA.dataAddr) ⋆ EA(stB2,
      stB.dataAddr) ⋆ EA(wrk2, wrk.dataAddr) ⋆ Rtail)
    (by simpa [hw2L] using hblkv) hw2L (by decide) (by dsimp only [Rtail]; exact sep_ac hm2)
  intro m3 hm3; rw [hare_wp_let]
  apply hareCopyExpr_wp (dstBs := List.replicate 64 0) (srcBs := msgBs) (R := EA(baseSt.toLEBytes,
      stA.dataAddr) ⋆ EA(stB2, stB.dataAddr) ⋆ EA(wrk2, wrk.dataAddr) ⋆ EA(workBs.drop 192,
      work.dataAddr + 192#64) ⋆ EA(out0, out.dataAddr) ⋆ R)
    (by simpa using hblkv) hmv (by simp; omega) (by rw [hpreNat, hremNat]; omega)
    (by dsimp only [Rtail] at hm3; exact sep_ac hm3)
  intro m4 hm4
  rw [show (0#64 : B64).toNat = 0 by decide, List.take_zero, List.nil_append, hpreNat, hremNat,
    List.drop_replicate, show 64 - (0 + msgBs.length % 64) = 64 - tail.length by rw [htailL]; omega,
    show List.take (msgBs.length % 64) (List.drop (64 * nblks) msgBs) = tail by
      dsimp only [tail]; rw [← hpreEq]
      exact List.take_of_length_le (Nat.le_of_eq (by rw [hpreEq, htailL]))] at hm4
  have hm4s : (EA(tail ++ List.replicate (64 - tail.length) 0, blk.dataAddr) ⋆ (EA(baseSt.toLEBytes,
      stA.dataAddr) ⋆ EA(stB2, stB.dataAddr) ⋆ EA(wrk2, wrk.dataAddr) ⋆ Rtail)) m4 :=
    by dsimp only [Rtail]; exact sep_ac hm4
  have hblkPadL : (tail ++ List.replicate (64 - tail.length) 0).length = 64 := by simp; omega
  obtain ⟨pb, hpb, hpbAddr⟩ := slice_dataAddr_of_pos hblkv (by decide); rw [hpbAddr] at hm4s
  obtain ⟨hokS, hm5⟩ := storeHare_At_u8 (a := pb.addr) (i := msgBs.length % 64) 128 (by omega)
    (by omega) hm4s; have hstr : HareTy.u8.stride = 1 := by decide
  refine hare_wp_let_sliceStore_u8 blk (msg.len - b64 nblks * 64#64) 128 _ (by
    simp [hremNat, ← hblkv.1]; omega) pb hpb ⟨by simpa [hremNat, hstr] using hokS, ?_⟩
  rw [hremNat, hstr, Nat.mul_one, ← hpbAddr, ← htailL]
  rw [← hpbAddr, ← htailL, zero64_copy_set128 tail (by omega)] at hm5
  have finishWp : ∀ (curSt : Crypto.Sha256.State) (padPre stBk wrkK : Bytes) (m6 : Mem 64),
      padPre.length = 56 → stBk.length = 32 → wrkK.length = 64 →
      compressBytes curSt (padPre ++ u64ToBEBytes (msgBs.length * 8)) = sha256 msgBs →
      (EA(curSt.toLEBytes, stA.dataAddr) ⋆ EA(stBk, stB.dataAddr) ⋆ EA(padPre ++ List.replicate 8 0,
        blk.dataAddr) ⋆ EA(wrkK, wrk.dataAddr) ⋆ Rtail) m6 →
      HWp(hareCryptoRes) [] Q Q A (.let_ (.binop (.mul .size) (.sliceLen (.var msg)) (.const 8#64))
        fun bitLen => .let_ (hareWriteU64BEExpr blk 56#64 bitLen) fun _ => .let_
        (sha256CompressBlockExpr sha256CompressHSpec stB stA blk wrk) fun _ => .let_
        (hareLe32ToBe4Expr out stB) fun _ => .let_ (.const (t := .size) 192#64) fun c192 =>
        .let_ (hareZeroExpr work c192) fun _ => retOk) m6 := by
    intro curSt padPre stBk wrkK m6 hpL hsbL hwkL hshaEq hm6
    repeat rw [hare_wp_let_pure _ rfl2]; rw [hare_wp_let]
    refine hareWriteU64BEExpr_wp (dstBs := padPre ++ List.replicate 8 0) (R := EA(curSt.toLEBytes,
        stA.dataAddr) ⋆ EA(stBk, stB.dataAddr) ⋆ EA(wrkK, wrk.dataAddr) ⋆ Rtail)
      (by simpa [hpL] using hblkv) (by simp [hpL])
      (by dsimp only [Rtail] at hm6 ⊢; exact sep_ac hm6) fun m7 hm7 => ?_
    rw [show (56#64 : B64).toNat = 56 by decide, show (msg.len * 8#64).toNat = msgBs.length * 8 by
        rw [BitVec.toNat_mul, hmL, bv64_ofNat_toNat (by decide), Nat.mod_eq_of_lt (by omega)],
      List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      show 56 + 8 = (padPre ++ List.replicate 8 (0 : UInt8)).length by simp [hpL],
      List.drop_of_length_le (Nat.le_refl _), List.append_nil] at hm7
    have hbeL : (padPre ++ u64ToBEBytes (msgBs.length * 8)).length = 64 := by
      simp [hpL, u64ToBEBytes]
    rw [hare_wp_let]; refine sha256CompressBlockExpr_wp (out0 := stBk) (init := curSt)
      (blkBs := padPre ++ u64ToBEBytes (msgBs.length * 8)) (wrk0 := wrkK) (R := Rtail) hsbL hbeL
      hwkL (by dsimp only [Rtail] at hm7 ⊢; exact sep_ac hm7) fun wrkK' m8 hwk'L hm8 => ?_
    rw [hshaEq] at hm8; rw [hare_wp_let]; refine hareLe32ToBe4Expr_wp (dstBs := out0)
      (srcTail := []) (st := sha256 msgBs) (R := EA(curSt.toLEBytes, stA.dataAddr) ⋆ EA(padPre ++
        u64ToBEBytes (msgBs.length * 8), blk.dataAddr) ⋆ EA(wrkK', wrk.dataAddr) ⋆ EA(workBs.drop
        192, work.dataAddr + 192#64) ⋆ EA(msgBs, msg.dataAddr) ⋆ R) hov hstBv hoGe
      (by dsimp only [Rtail] at hm8; exact sep_ac hm8) fun m9 hm9 => ?_
    have hcurL := sha256State_le_len curSt; have hshaL := sha256State_le_len (sha256 msgBs)
    let w192 := curSt.toLEBytes ++ (sha256 msgBs).toLEBytes ++ (padPre ++ u64ToBEBytes
      (msgBs.length * 8)) ++ wrkK'
    have hw192L : w192.length = 192 := by
      simp only [w192, List.length_append, hcurL, hshaL, hbeL, hwk'L]
    have hm9m : (EA(w192 ++ workBs.drop 192, work.dataAddr) ⋆ EA(sha256Digest msgBs ++ out0.drop
        32, out.dataAddr) ⋆ EA(msgBs, msg.dataAddr) ⋆ R) m9 := by
      have hsp := eq_At_split5 (p := work.dataAddr) (e := workBs.drop 192) hcurL hshaL hbeL hwk'L
        (by have := hwv.2.2.1; rw [List.length_drop]; omega)
      dsimp only [w192]; simp only [List.append_assoc] at hsp ⊢; rw [hsp]
      rw [hstAA', hstBA', hblkA', hwrkA'] at hm9; exact sep_ac hm9
    have h192F : (w192 ++ workBs.drop 192).length = workBs.length := by
      rw [List.length_append, hw192L, List.length_drop]; omega
    repeat rw [hare_wp_let_pure _ rfl2]; rw [hare_wp_let]
    refine hareZeroExpr_wp (bs := w192 ++ workBs.drop 192) (R := EA(sha256Digest msgBs ++
        out0.drop 32, out.dataAddr) ⋆ EA(msgBs, msg.dataAddr) ⋆ R) (h192F ▸ hwv)
      (by rw [List.length_append, hw192L]; simp) (by sep_ac hm9m) fun m10 hm10 => retOk_wp ?_
    rw [show (192#64 : B64).toNat = 192 by decide, List.drop_append_of_le_length (by omega),
      show w192.drop 192 = [] by simp [hw192L], List.nil_append] at hm10
    exact hQok m10 _ _ rfl rfl (sep_ac hm10)
  let blk1 := tail ++ [128] ++ List.replicate (63 - tail.length) 0
  have hblk1L : blk1.length = 64 := by simp [blk1]; omega
  rw [hare_wp_let]; refine hare_guard_lt_wp _ _ _ _ rfl2 rfl2 (fun h56 => ?_) (fun hle55 => ?_)
  · rw [bv64_ofNat_toNat (by decide), hremNat] at h56
    apply sha256StepBlockLet_wp (k := _) (stA := stA) (stB := stB) (blk := blk) (wrk := wrk)
      (curSt := baseSt) (stBk := stB2) (blkBs := blk1) (wrkK := wrk2) (R := Rtail)
      (by simpa using hstAv) (by simpa using hstBv) hstB2L hblk1L hwrk2L
      (by dsimp only [blk1, Rtail] at hm5 ⊢; exact sep_ac hm5)
    intro wrk3 m7 hwrk3L st0 hm7
    obtain ⟨st3, hst3⟩ : ∃ st3, st3 = compressBytes baseSt blk1 := ⟨_, rfl⟩
    rw [show st0 = st3 from hst3.symm] at hm7
    refine hareZeroExact_wp 64 (bs := blk1) (R := EA(st3.toLEBytes, stA.dataAddr) ⋆
        EA(st3.toLEBytes, stB.dataAddr) ⋆ EA(wrk3, wrk.dataAddr) ⋆ Rtail)
      (by simpa [hblk1L] using hblkv) hblk1L (by decide)
      (by dsimp only [Rtail] at hm7 ⊢; exact sep_ac hm7) fun m8 hm8 => ?_
    rw [show List.replicate 64 (0 : UInt8) = List.replicate 56 0 ++ List.replicate 8 0 from by
      rw [show (64 : Nat) = 56 + 8 from rfl, rep_add]] at hm8
    exact finishWp st3 (List.replicate 56 0) st3.toLEBytes wrk3 m8 (by simp)
      (sha256State_le_len _) hwrk3L (by
        rw [hst3, hbaseEq, hnblks]; dsimp only [blk1, tail]; rw [htailL]
        exact sha256_2blk_eq msgBs (by omega))
      (by dsimp only [Rtail] at hm8 ⊢; exact sep_ac hm8)
  · rw [bv64_ofNat_toNat (by decide), hremNat] at hle55; rw [hare_wp_const]
    have hsplit : tail ++ [128] ++ List.replicate (63 - tail.length) 0 = (tail ++ [128] ++
        List.replicate (55 - msgBs.length % 64) 0) ++ List.replicate 8 0 := by
      rw [htailL, show 63 - msgBs.length % 64 = (55 - msgBs.length % 64) + 8 by omega, rep_add]
      simp only [List.append_assoc]
    exact finishWp baseSt (tail ++ [128] ++ List.replicate (55 - msgBs.length % 64) 0) stB2 wrk2 _
      (by simp [htailL]; omega) hstB2L hwrk2L
      (by rw [hbaseEq, hnblks]; dsimp only [tail]; exact sha256_1blk_eq msgBs hle55)
      (by rw [hsplit] at hm5; exact sep_ac hm5)
private theorem sha256Core_wp : ∀ args m Q A, sha256CoreSpec args m Q A → HWp(hareCryptoRes) [] Q Q
    A (sha256CoreExpr sha256CompressHSpec args.1 args.2.1 args.2.2.1) m := by
  rintro ⟨out, msg, work, ⟨⟩⟩ m Q A ⟨out0, msgBs, workBs, R, hov, hmv, hmnw, hwv, hwnw, hm, hQ⟩
  unfold sha256CoreExpr; have hw64 := hwv.2.2.1; have hm64 := hmv.2.2.1; have hmL := hmv.1.symm
  refine hare_slice_lt_err errSmallBuf _ hwv (by decide) (fun h => by
    simpa [errOr, h, unwind_nil] using hQ m out0 workBs) fun hwGe => ?_
  refine hare_slice_lt_err errSmallBuf _ hov (by decide) (fun h => by
    simpa [errOr, show ¬ workBs.length < 192 by omega, h, unwind_nil] using hQ m out0 workBs)
    fun hoGe => ?_
  refine hare_slice_gt_err errMsgTooLong _ hmv (by decide) (fun h => by
    simpa [errOr, show ¬ workBs.length < 192 by omega, show ¬ out0.length < 32 by omega, h,
      unwind_nil] using hQ m out0 workBs) fun hmLeMax => ?_
  have hQok := hQ; simp only [errOr, show ¬ workBs.length < 192 by omega, ↓reduceIte, show ¬
    out0.length < 32 by omega, show ¬ 2305843009213693951 < msgBs.length by omega] at hQok
  rw [hare_wp_let]; refine subslice_wp rfl2 rfl2 hwv hwnw (lo := 0#64) (hi := 32#64) (by decide)
    (by simp; omega) fun stA hstAv _ hstAA => ?_
  rw [hare_wp_let]; refine subslice_wp rfl2 rfl2 hwv hwnw (lo := 32#64) (hi := 64#64) (by decide)
    (by simp; omega) fun stB hstBv _ hstBA => ?_
  rw [hare_wp_let]; refine subslice_wp rfl2 rfl2 hwv hwnw (lo := 64#64) (hi := 128#64) (by decide)
    (by simp; omega) fun blk hblkv _ hblkA => ?_
  rw [hare_wp_let]; refine subslice_wp rfl2 rfl2 hwv hwnw (lo := 128#64) (hi := 192#64) (by decide)
    (by simp; omega) fun wrk hwrkv _ hwrkA => ?_; repeat rw [hare_wp_let_pure _ rfl2]
  have hstAA' : stA.dataAddr = work.dataAddr := by simpa using hstAA (by decide)
  have hstBA' := hstBA (by decide); have hblkA' := hblkA (by decide)
  have hwrkA' := hwrkA (by decide)
  let w0 := workBs.take 32; let w1 := (workBs.drop 32).take 32; let w2 := (workBs.drop 64).take 64
  let w3 := (workBs.drop 128).take 64; let wTail := workBs.drop 192
  let Rw := EA(wTail, work.dataAddr + 192#64) ⋆ EA(out0, out.dataAddr) ⋆ R
  obtain ⟨hw0L : w0.length = 32, hw1L : w1.length = 32, hw2L : w2.length = 64,
    hw3L : w3.length = 64, hsp⟩ := sha256_work192_split work.dataAddr workBs (by omega)
      (Nat.le_of_lt hw64)
  have hm1 : (EA(w0, stA.dataAddr) ⋆ EA(w1, stB.dataAddr) ⋆ EA(w2, blk.dataAddr) ⋆ EA(w3,
      wrk.dataAddr) ⋆ EA(msgBs, msg.dataAddr) ⋆ Rw) m := by
    rw [hsp] at hm; rw [hstAA', hstBA', hblkA', hwrkA']
    dsimp only [Rw, w0, w1, w2, w3, wTail] at hm ⊢; exact sep_ac hm
  have hH0L : H0.toLEBytes.length = 32 := (by decide); rw [hare_wp_let]
  refine hareStoreConstExpr_wp (dstBs := w0) (ys := H0.toLEBytes) (R := EA(w1, stB.dataAddr) ⋆
      EA(w2, blk.dataAddr) ⋆ EA(w3, wrk.dataAddr) ⋆ EA(msgBs, msg.dataAddr) ⋆ Rw) (by simpa [hw0L]
      using hstAv) (by rw [hw0L, hH0L]; decide) (by sep_ac hm1) fun m1 hm1' => ?_
  rw [show w0.take 0 ++ H0.toLEBytes ++ w0.drop (0 + H0.toLEBytes.length) = H0.toLEBytes by
    simp [hw0L, hH0L]] at hm1'
  refine hare_wp_let_div_size msg.len 64#64 _ _ _ rfl2 rfl2 (by decide) ?_
  let nblks := (msg.len / 64#64).toNat; have hnblks : nblks = msgBs.length / 64 := by
    dsimp only [nblks]; rw [BitVec.toNat_udiv, hmL, bv64_ofNat_toNat (by decide)]
  have hPreLe : 64 * nblks ≤ msgBs.length := by rw [hnblks]; exact Nat.mul_div_le msgBs.length 64
  rw [hare_wp_let]; refine hareForLoop_wp (Inv := fun k mk => k ≤ nblks ∧ ∃ stBk wrkK : Bytes,
      stBk.length = 32 ∧ wrkK.length = 64 ∧
      let curSt := (chunkBlocks k (msgBs.take (64 * k))).foldl compressBytes H0
      (EA(curSt.toLEBytes, stA.dataAddr) ⋆ EA(stBk, stB.dataAddr) ⋆ EA(w2, blk.dataAddr) ⋆
        EA(wrkK, wrk.dataAddr) ⋆ EA(msgBs, msg.dataAddr) ⋆ Rw) mk)
    ⟨Nat.zero_le _, w1, w3, hw1L, hw3L, by simpa [chunkBlocks] using sep_ac hm1'⟩ ?_
    fun m2 ⟨_, stB2, wrk2, hstB2L, hwrk2L, hm2⟩ => ?_
  · intro k hk mK P ⟨_, stBk, wrkK, hstBkL, hwrkKL, hmK⟩ hP
    have hkm : 64 * k + 64 ≤ msgBs.length := by
      have : k + 1 ≤ msgBs.length / 64 := (by omega); omega
    obtain ⟨hoffNat, hendNat⟩ := mul64_bv64 k (by omega); repeat rw [hare_wp_let_pure _ rfl2]
    rw [hare_wp_let]; refine subslice_wp rfl2 rfl2 hmv hmnw (by omega) (by omega)
      fun mblk hmblkV _ hmblkA => ?_
    rw [hendNat, hoffNat, show 64 * k + 64 - 64 * k = 64 by omega] at hmblkV hmblkA
    have hmblkA' := hmblkA (by decide); let mPre := msgBs.take (64 * k)
    let mBlk := (msgBs.drop (64 * k)).take 64; let mPost := msgBs.drop (64 * k + 64)
    have hmBlkL : mBlk.length = 64 := by dsimp [mBlk]; rw [List.length_take_of_le (by simp; omega)]
    have hmSplit : EA(msgBs, msg.dataAddr) = (EA(mPre, msg.dataAddr) ⋆ EA(mBlk, mblk.dataAddr) ⋆
        EA(mPost, msg.dataAddr + b64 (64 * k + 64))) := by
      rw [ChaChaPolyBridge.eq_At_split3 (64 * k) 64 hkm (Nat.le_of_lt hm64), List.drop_drop,
        ← hmblkA']
    let curSt := (chunkBlocks k mPre).foldl compressBytes H0
    refine sha256StepBlock_wp (stA := stA) (stB := stB) (blk := mblk) (wrk := wrk) (curSt := curSt)
      (stBk := stBk) (blkBs := mBlk) (wrkK := wrkK) (R := EA(mPre, msg.dataAddr) ⋆ EA(mPost,
      msg.dataAddr + b64 (64 * k + 64)) ⋆ EA(w2, blk.dataAddr) ⋆ Rw) (by simpa using hstAv)
      (by simpa using hstBv) hstBkL hmBlkL hwrkKL (by
        rw [hmSplit] at hmK; dsimp only [curSt, mPre] at hmK ⊢; exact sep_ac hmK)
      fun wrkK' mK2 hwrkK'L hmK2 => ?_
    refine hP mK2 ⟨by omega, (compressBytes curSt mBlk).toLEBytes, wrkK', sha256State_le_len _,
      hwrkK'L, ?_⟩
    have hcb : chunkBlocks (k + 1) (msgBs.take (64 * (k + 1))) = chunkBlocks k mPre ++ [mBlk] := by
      rw [show 64 * (k + 1) = 64 * k + 64 by omega, List.take_add, show k + 1 = k + mBlk.length /
        64 by simp [hmBlkL], chunkBlocks_append64 k mPre mBlk (List.length_take_of_le (by omega)),
        hmBlkL, Nat.div_self (by decide), chunkBlocks_exact1 mBlk hmBlkL]
    dsimp only; rw [hcb, List.foldl_append]; simp only [List.foldl]
    rw [hmSplit]; dsimp only [curSt] at hmK2 ⊢; exact sep_ac hmK2
  · rw [show msg.len / 64#64 = b64 nblks from BitVec.eq_of_toNat_eq (bv64_ofNat_toNat (msg.len /
      64#64).isLt).symm]
    exact sha256_tail_wp hov hmv hwv (by simpa using hstAv) (by simpa using hstBv) (by simpa using
      hblkv) hoGe hwGe hmL hmLeMax hstAA' hstBA' hblkA' hwrkA' hw2L hstB2L hwrk2L hnblks rfl (by
      dsimp only [Rw, wTail] at hm2; dsimp only [wTail]; exact sep_ac hm2) hQok
public abbrev shaSA (p : HVal (sha256ReqTy).ptr) (vs : HVal sha256ReqTy) : MPred :=
  sliceStructAt p.addr ["out", "msg", "work"] vs
@[expose] public def sha256SliceSpec (exactOut : Bool) : FnSpec [(sha256ReqTy).ptr] hareCryptoRes
    := fun (p, ()) m Q _ => ∃ (vs : HVal (sha256ReqTy)) (out0 msgBs workBs : Bytes) (R : MPred),
    SliceValid vs.1 out0.length ∧ SliceValid vs.2.1 msgBs.length ∧ SliceNoWrap vs.2.1 msgBs.length ∧
    SliceValid vs.2.2.1 workBs.length ∧ SliceNoWrap vs.2.2.1 workBs.length ∧
    (shaSA p vs ⋆ EA(out0, vs.1.dataAddr) ⋆ EA(msgBs, vs.2.1.dataAddr) ⋆
      EA(workBs, vs.2.2.1.dataAddr) ⋆ R) m ∧ ∀ m' out' work',
      errOr Q m (out' = sha256Digest msgBs ++ out0.drop 32 → work' = List.replicate 192 0 ++
          workBs.drop 192 → (shaSA p vs ⋆ EA(out', vs.1.dataAddr) ⋆ EA(msgBs, vs.2.1.dataAddr) ⋆
          EA(work', vs.2.2.1.dataAddr) ⋆ R) m' → Q retOkVal m')
        (if exactOut && out0.length != 32 then some errInvalidLen else if workBs.length < 192 then
          some errSmallBuf else if out0.length < 32 then some errSmallBuf else
          if 2305843009213693951 < msgBs.length then some errMsgTooLong else none)
@[expose] public def mkSha256Body {V L F} (exactOut : Bool) (shaCore : F shaCoreSig hareCryptoRes)
    (req : V (sha256ReqTy).ptr) : HExpr V L F hareCryptoRes hareCryptoRes :=
  withReqSlices "sha256_req" ["out", "msg", "work"] req fun out msg work =>
    let call := .call shaCore (.cons (.var out) (.cons (.var msg) (.cons (.var work) .nil)))
    if exactOut then .if_ (.binop (.intCmp .ne .size) (.sliceLen (.var out)) (.const 32#64))
      (retErr errInvalidLen) call else call
private theorem mkSha256Body_wf {V₁ V₂ L₁ L₂ F₁ F₂} (exactOut : Bool) {Gv : VarCtx V₁ V₂} {Gl :
    LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂} {s₁ : F₁ shaCoreSig hareCryptoRes}
    {s₂ : F₂ shaCoreSig hareCryptoRes} {p₁ : V₁ (sha256ReqTy).ptr} {p₂ : V₂ (sha256ReqTy).ptr}
    (hs : ⟨(shaCoreSig, hareCryptoRes), s₁, s₂⟩ ∈ Gf) (hp : ⟨(sha256ReqTy).ptr, (p₁, p₂)⟩ ∈ Gv) :
    HWf Gv Gl Gf (mkSha256Body exactOut s₁ p₁) (mkSha256Body exactOut s₂ p₂) := by
  cases exactOut <;> simp only [mkSha256Body, Bool.false_eq_true, ↓reduceIte] <;> hwf
private theorem mkSha256_wp (exactOut : Bool) : ∀ args m Q A, sha256SliceSpec exactOut args m Q A →
    HWp(hareCryptoRes) [] Q Q A (mkSha256Body exactOut sha256CoreSpec args.1) m := by
  rintro ⟨p, ⟨⟩⟩ m Q A ⟨vs, out0, msgBs, workBs, R, hov, hmv, hmnw, hwv, hwnw, hm, hQ⟩
  dsimp only [shaSA] at hm hQ; dsimp only [mkSha256Body]
  refine withReqSlices_wp hareCryptoRes hareCryptoRes "sha256_req"
    ["out", "msg", "work"] (p := p) (vs := vs) (m := m) (R := EA(out0, vs.1.dataAddr) ⋆
      EA(msgBs, vs.2.1.dataAddr) ⋆ EA(workBs, vs.2.2.1.dataAddr) ⋆ R) (by sep_ac hm) _ ?_
  unslice
  have doCall : ¬ (exactOut = true ∧ out0.length ≠ 32) → HWp(hareCryptoRes) [] Q Q A (.call
    sha256CoreSpec (.cons (.var vs.1) (.cons (.var vs.2.1) (.cons (.var vs.2.2.1) .nil)))) m := by
    intro hEx; dsimp only [Frontend.Hare.Expr.Wp, ExprList.Wp]
    refine ⟨_, A, ⟨out0, msgBs, workBs, shaSA p vs ⋆ R, hov,
      hmv, hmnw, hwv, hwnw, by dsimp only [shaSA]; exact sep_ac hm, fun m' out' work' => ?_⟩,
      fun _ _ h => h, fun _ _ h => h⟩
    have hQ' := hQ m' out' work'; dsimp only [errOr] at hQ' ⊢
    rw [show (exactOut && out0.length != 32) = false by
      cases exactOut <;> simp at hEx ⊢ <;> exact hEx] at hQ'
    by_cases hw : workBs.length < 192; · simpa [hw] using hQ'
    by_cases ho : out0.length < 32; · simpa [hw, ho] using hQ'
    by_cases hmB : 2305843009213693951 < msgBs.length; · simpa [hw, ho, hmB] using hQ'
    simp only [hw, ho, hmB, ↓reduceIte, Bool.false_eq_true] at hQ' ⊢
    exact fun h1 h2 hm' => hQ' h1 h2 (sep_ac hm')
  cases exactOut
  · exact doCall (fun h => absurd h.1 Bool.false_ne_true)
  · simp only [↓reduceIte]; refine hare_slice_ne_err errInvalidLen _ hov (by decide)
      (fun h => by simpa [errOr, h, unwind_nil] using hQ m out0 workBs)
      fun h => doCall fun ⟨_, hn⟩ => hn h
/-! ### 2C. Verified Hare Ed25519, Poly1305, & `aeadCore` Wrappers -/
local notation "edReqTy" => slicesReqTy "ed_req" ["out", "in"]
local notation "polyReqTy" => slicesReqTy "poly1305_req" ["tag", "key", "msg", "work"]
public abbrev edSA (p : HVal (edReqTy).ptr) (vs : HVal edReqTy) : MPred :=
  sliceStructAt p.addr ["out", "in"] vs
public abbrev polySA (p : HVal (polyReqTy).ptr) (vs : HVal polyReqTy) : MPred :=
  sliceStructAt p.addr ["tag", "key", "msg", "work"] vs
public abbrev edBytesSig : List HareTy :=
  [.nullablePtr .u8, .size, .size, .size, .nullablePtr .u8, .size]
public abbrev aeadSig : List HareTy :=
  [.nullablePtr .u8, .nullablePtr .u8, .nullablePtr .u8, .size, .nullablePtr .u8, .size]
private theorem eq_nil_At (p : B64) : EA(([] : Bytes), p) = emp := by
  funext f; simp [list_At_nil_eq_empty, emp_iff]
private theorem nptr_data (s : SliceVal) : nptr s.data = s.dataAddr := by
  rcases s with ⟨d, _⟩; cases d <;> rfl
private theorem sv_len_eq {s : SliceVal} {n : Nat} (hv : SliceValid s n) : s.len = b64 n :=
  BitVec.eq_of_toNat_eq (by rw [hv.1.symm, bv64_ofNat_toNat hv.2.2.1])
@[expose] public def edBytesSliceSpec (isPub : Bool) : FnSpec [(edReqTy).ptr] hareCryptoRes :=
  fun (p, ()) m Q _ => ∃ (vs : HVal (edReqTy)) (out0 in0Bs : Bytes) (R : MPred),
    SliceValid vs.1 out0.length ∧ SliceValid vs.2.1 in0Bs.length ∧
    (edSA p vs ⋆ EA(out0, vs.1.dataAddr) ⋆ EA(in0Bs, vs.2.1.dataAddr) ⋆ R) m ∧ ∀ m' out',
      errOr Q m (out' = (if isPub then edDerivePubkeySpec in0Bs else edScalarReduceBytes in0Bs) →
          (edSA p vs ⋆ EA(out', vs.1.dataAddr) ⋆ EA(in0Bs, vs.2.1.dataAddr) ⋆ R) m' → Q retOkVal m')
        (if in0Bs.length != (if isPub then 32 else 64) ∨ out0.length != 32 then some errInvalidLen
          else none)
@[expose] public def mkEdBytesBody {V L F} (isPub : Bool) (edFn : F edBytesSig .size)
    (req : V (edReqTy).ptr) : HExpr V L F hareCryptoRes hareCryptoRes :=
  withReqSlices "ed_req" ["out", "in"] req fun out in0 =>
    .if_ (.binop (.intCmp .ne .size) (.sliceLen (.var in0)) (.const (b64 (if isPub then 32 else
      64)))) (retErr errInvalidLen) <| .if_ (.binop (.intCmp .ne .size) (.sliceLen (.var out))
      (.const (b64 32))) (retErr errInvalidLen) <| .let_ (.call edFn (.cons (.sliceData (.var
      in0)) (.cons (.sliceLen (.var in0)) (.cons (.const (t := .size) 0#64) (.cons (.const (t :=
      .size) 0#64) (.cons (.sliceData (.var out)) (.cons (.sliceLen (.var out)) .nil))))))) fun _ =>
      retOk
private theorem mkEdBytesBody_wf {V₁ V₂ L₁ L₂ F₁ F₂} (isPub : Bool) {Gv : VarCtx V₁ V₂} {Gl :
    LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂} {f₁ : F₁ edBytesSig .size} {f₂ : F₂ edBytesSig .size} {p₁ :
    V₁ (edReqTy).ptr} {p₂ : V₂ (edReqTy).ptr} (hf : ⟨(edBytesSig, .size), f₁, f₂⟩ ∈ Gf)
    (hp : ⟨(edReqTy).ptr, (p₁, p₂)⟩ ∈ Gv) :
    HWf Gv Gl Gf (mkEdBytesBody isPub f₁ p₁) (mkEdBytesBody isPub f₂ p₂) := by
  dsimp only [mkEdBytesBody]; hwf
private theorem mkEdBytes_wp (isPub : Bool) : ∀ args m Q A, edBytesSliceSpec isPub args m Q A →
    HWp(hareCryptoRes) [] Q Q A (mkEdBytesBody isPub (if isPub then edDerivePubkeyHSpec else
      edScalarReduceHSpec) args.1) m := by
  rintro ⟨p, ⟨⟩⟩ m Q A ⟨vs, out0, in0Bs, R, hov, hiv, hm, hQ⟩
  dsimp only [edSA] at hm hQ; dsimp only [mkEdBytesBody]
  refine withReqSlices_wp hareCryptoRes hareCryptoRes "ed_req"
    ["out", "in"] (p := p) (vs := vs) (m := m) (R := EA(out0, vs.1.dataAddr) ⋆ EA(in0Bs,
      vs.2.1.dataAddr) ⋆ R) (by sep_ac hm) _ ?_
  unslice
  refine hare_slice_ne_err errInvalidLen _ hiv (by cases isPub <;> decide)
    (fun h => by simpa [h, unwind_nil] using hQ m out0) fun hin => ?_
  refine hare_slice_ne_err errInvalidLen _ hov (by decide)
    (fun h => by simpa [hin, h, unwind_nil] using hQ m out0) fun hou => ?_
  have hQok := hQ; simp only [errOr, hin, hou, bne_self_eq_false, or_self] at hQok
  rw [hare_wp_let]; dsimp only [Frontend.Hare.Expr.Wp, ExprList.Wp]
  let Pout : B64 → Mem 64 → Prop := fun _ m' => ∃ out', out' = (if isPub then
    edDerivePubkeySpec in0Bs else edScalarReduceBytes in0Bs) ∧
    (edSA p vs ⋆ EA(out', vs.1.dataAddr) ⋆ EA(in0Bs, vs.2.1.dataAddr) ⋆ R) m'
  refine ⟨Pout, A, ?_,
    fun _ m' ⟨out', hout, hm'⟩ => retOk_wp (hQok m' out' hout (by
      dsimp only [edSA] at hm'; exact sep_ac hm')), fun _ _ h => h⟩
  · have hmax : ∀ k, k ≤ 64 → k ≤ maxNativeArenaBytes := fun _ h => by
      dsimp [maxNativeArenaBytes]; omega
    have hpub : (if isPub then 32 else 64) ≤ maxNativeArenaBytes := by
      cases isPub <;> exact hmax _ (by decide)
    have hspec : edBytesHSpec (if isPub then 32 else 64) 32 (if isPub then (fun h _ =>
        edDerivePubkeySpec h) else (fun bs _ => edScalarReduceBytes bs)) (vs.2.1.data, vs.2.1.len,
        0#64, 0#64, vs.1.data, vs.1.len, ()) m Pout A := by
      refine ⟨in0Bs, [], out0, edSA p vs ⋆ R,
        hin.symm ▸ hpub, hmax _ (by decide), hmax _ (by omega), ?_,
        sv_len_eq hiv, rfl, sv_len_eq hov, fun rc outBs m' ho hrc hiff hok _ hm' => ?_⟩
      · rw [nptr_data, nptr_data, eq_nil_At] at *; dsimp only [edSA]; exact sep_ac hm
      · have hout := hok (hiff.mpr ⟨hin, hou⟩); rw [nptr_data, nptr_data, eq_nil_At] at hm'
        refine ⟨outBs, ?_, by dsimp only [edSA] at *; exact sep_ac hm'⟩; cases isPub <;> exact hout
    cases isPub <;> simpa [edDerivePubkeyHSpec, edScalarReduceHSpec] using hspec
@[expose] public def poly1305SliceSpec : FnSpec [(polyReqTy).ptr] hareCryptoRes :=
  fun (p, ()) m Q _ => ∃ (vs : HVal (polyReqTy)) (tag0 keyBs msgBs workBs : Bytes) (R : MPred),
    SliceValid vs.1 tag0.length ∧ SliceValid vs.2.1 keyBs.length ∧ SliceValid vs.2.2.1
    msgBs.length ∧ SliceValid vs.2.2.2.1 workBs.length ∧ SliceNoWrap vs.2.2.2.1 workBs.length ∧
    (polySA p vs ⋆ EA(tag0, vs.1.dataAddr) ⋆ EA(keyBs, vs.2.1.dataAddr) ⋆
      EA(msgBs, vs.2.2.1.dataAddr) ⋆ EA(workBs, vs.2.2.2.1.dataAddr) ⋆ R) m ∧ ∀ m' tag' work',
      errOr Q m (tag' = poly1305_mac keyBs msgBs → work' = List.replicate 56 0 ++ workBs.drop 56 →
          (polySA p vs ⋆ EA(tag', vs.1.dataAddr) ⋆ EA(keyBs, vs.2.1.dataAddr) ⋆
            EA(msgBs, vs.2.2.1.dataAddr) ⋆ EA(work', vs.2.2.2.1.dataAddr) ⋆ R) m' → Q retOkVal m')
        (if workBs.length < 56 then some errSmallBuf else
          if tag0.length != 16 ∨ keyBs.length != 32 then some errInvalidLen else none)
@[expose] public def harePoly1305Body {V L F} (poly : F poly1305Decl.as poly1305Decl.r)
    (req : V (polyReqTy).ptr) : HExpr V L F hareCryptoRes hareCryptoRes :=
  withReqSlices "poly1305_req" ["tag", "key", "msg", "work"] req fun tag key msg work =>
    .if_ (.binop (.intCmp .lt .size) (.sliceLen (.var work)) (.const (b64 56)))
      (retErr errSmallBuf) <| .if_ (.binop (.intCmp .ne .size) (.sliceLen (.var tag))
      (.const (b64 16))) (retErr errInvalidLen) <| .if_ (.binop (.intCmp .ne .size) (.sliceLen
      (.var key)) (.const (b64 32))) (retErr errInvalidLen) <| .let_ (.subslice (.var work)
      (.const 0#64) (.const 56#64)) fun tw => .let_ (.const (t := .size) 0#64) fun c0 => .let_
      (.const (t := .size) 16#64) fun c16 => .let_ (.const (t := .size) 56#64) fun c56 => .defer_
      (hareZeroExpr tw c56) (.let_ (.call poly (.cons (.sliceData (.var tw)) (.cons (.sliceData
      (.var key)) (.cons (.sliceLen (.var key)) (.cons (.sliceData (.var msg)) (.cons (.sliceLen
      (.var msg)) .nil)))))) fun _ => .let_ (hareCopyExpr tag tw c0 c0 c16) fun _ => retOk)
private theorem harePoly1305Body_wf {V₁ V₂ L₁ L₂ F₁ F₂} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂}
    {Gf : FnCtx F₁ F₂} {pf₁ : F₁ poly1305Decl.as poly1305Decl.r} {pf₂ : F₂ poly1305Decl.as
    poly1305Decl.r} {p₁ p₂ : _} (hp : ⟨(polyReqTy).ptr, (p₁, p₂)⟩ ∈ Gv)
    (hpf : ⟨(poly1305Decl.as, poly1305Decl.r), pf₁, pf₂⟩ ∈ Gf) :
    HWf Gv Gl Gf (harePoly1305Body pf₁ p₁) (harePoly1305Body pf₂ p₂) := by
  dsimp only [harePoly1305Body]; hwf
private theorem hare_wipe_prefix0 {sub work : HVal (.slice .u8)} {k : Nat} {zBs workBs : Bytes}
    {R : MPred} {rv : HVal hareCryptoRes} {Q : HPost hareCryptoRes} {A : HAbortPost} {m : Mem 64}
    (hwv : SliceValid work workBs.length) (hsubv : SliceValid sub k) (hzL : zBs.length = k)
    (hk : k ≤ workBs.length) (hk64 : k < 2 ^ 64) (hsubA : 0 < k → sub.dataAddr = work.dataAddr)
    (hm : (EA(zBs, sub.dataAddr) ⋆ EA(workBs.drop k, work.dataAddr + b64 k) ⋆ R) m)
    (hQ : ∀ m', (EA(List.replicate k 0 ++ workBs.drop k, work.dataAddr) ⋆ R) m' → Q rv m') :
    HWp [] (fun _ m'' => Q rv m'') neverPost A (hareZeroExpr sub (b64 k)) m := by
  refine hareZeroExact_wp k (bs := zBs) (R := EA(workBs.drop k, work.dataAddr + b64 k) ⋆ R)
    (by simpa [hzL] using hsubv) hzL hk64 (sep_ac hm) fun m' hm' => ?_
  refine hQ m' ?_; by_cases hpos : 0 < k
  · rw [hsubA hpos] at hm'
    rw [eq_append_At work.dataAddr (List.replicate k 0) (workBs.drop k) (by
      have := hwv.2.2.1; rw [List.length_drop]; simp; omega), List.length_replicate]
    exact sep_ac hm'
  · have hk0 : k = 0 := by omega
    subst hk0; simp [eq_nil_At, emp_sep] at hm' ⊢; exact hm'
private theorem harePoly1305_wp : ∀ args m Q A, poly1305SliceSpec args m Q A →
    HWp(hareCryptoRes) [] Q Q A (harePoly1305Body poly1305HSpec args.1) m := by
  rintro ⟨p, ⟨⟩⟩ m Q A ⟨vs, tag0, keyBs, msgBs, workBs, R, htv, hkv, hmv, hwv, hwnw, hm, hQ⟩
  dsimp only [polySA] at hm hQ; dsimp only [harePoly1305Body]
  refine withReqSlices_wp hareCryptoRes hareCryptoRes "poly1305_req"
    ["tag", "key", "msg", "work"] (p := p) (vs := vs) (m := m) (R := EA(tag0, vs.1.dataAddr) ⋆
      EA(keyBs, vs.2.1.dataAddr) ⋆ EA(msgBs, vs.2.2.1.dataAddr) ⋆
      EA(workBs, vs.2.2.2.1.dataAddr) ⋆ R) (by sep_ac hm) _ ?_
  unslice
  refine hare_slice_lt_err errSmallBuf _ hwv (by decide)
    (fun h => by simpa [h, unwind_nil] using hQ m tag0 workBs) fun hw => ?_
  refine hare_slice_ne_err errInvalidLen _ htv (by decide) (fun h => by
    simpa [show ¬ workBs.length < 56 by omega, h, unwind_nil] using hQ m tag0 workBs) fun ht => ?_
  refine hare_slice_ne_err errInvalidLen _ hkv (by decide) (fun h => by
    simpa [show ¬ workBs.length < 56 by omega, ht, h, unwind_nil] using hQ m tag0 workBs)
    fun hk => ?_
  have hQok := hQ; simp only [errOr, show ¬ workBs.length < 56 by omega, ht, hk, bne_self_eq_false,
    or_self, ↓reduceIte] at hQok
  rw [hare_wp_let]
  refine subslice_prefix_wp (polySA p vs ⋆ EA(tag0, vs.1.dataAddr) ⋆ EA(keyBs, vs.2.1.dataAddr) ⋆
      EA(msgBs, vs.2.2.1.dataAddr) ⋆ R) 56 rfl2 rfl2 hwv hwnw hw (by decide)
    (by dsimp only [polySA]; exact sep_ac hm) fun tw htwv _ htwA' hm0 => ?_
  repeat rw [hare_wp_let_pure _ rfl2]
  dsimp only [Frontend.Hare.Expr.Wp, ExprList.Wp]
  let Ppoly : B64 → Mem 64 → Prop := fun _ m1 =>
    (EA(poly1305_mac keyBs msgBs ++ List.replicate 40 0, tw.dataAddr) ⋆ polySA p vs ⋆
      EA(tag0, vs.1.dataAddr) ⋆ EA(keyBs, vs.2.1.dataAddr) ⋆ EA(msgBs, vs.2.2.1.dataAddr) ⋆
      EA(workBs.drop 56, vs.2.2.2.1.dataAddr + 56#64) ⋆ R) m1
  refine ⟨Ppoly, A, ⟨workBs.take 56, keyBs, msgBs, polySA p vs ⋆ EA(tag0, vs.1.dataAddr) ⋆
      EA(workBs.drop 56, vs.2.2.2.1.dataAddr + 56#64) ⋆ R,
    List.length_take_of_le hw, hkv.2.2.1, hmv.2.2.1, sv_len_eq hkv, sv_len_eq hmv, by
      simp only [nptr_data]; dsimp only [polySA] at hm0 ⊢; exact sep_ac hm0,
    fun rc tagOut wsTail m1 htagL hwtL hrc hiff hok hm1 => ?_⟩, fun _ m1 hm1 => ?_, fun _ _ h => h⟩
  · simp only [nptr_data] at hm1; obtain ⟨hmac, hwt⟩ := hok (hiff.mpr hk)
    dsimp only [Ppoly, polySA]; rw [← hmac, ← hwt]; exact sep_ac hm1
  · refine hareCopy0_wp 0 16 (dstBs := tag0) (srcBs := poly1305_mac keyBs msgBs ++ List.replicate
      40 0) (R := polySA p vs ⋆ EA(keyBs, vs.2.1.dataAddr) ⋆ EA(msgBs, vs.2.2.1.dataAddr) ⋆
      EA(workBs.drop 56, vs.2.2.2.1.dataAddr + 56#64) ⋆ R) htv
      (by simpa [poly1305_mac_length] using htwv) (by simp [ht]) (by simp [poly1305_mac_length])
      (by dsimp only [Ppoly, polySA] at hm1 ⊢; sep_ac hm1) fun m2 hm2 => retOk_wp ?_
    rw [List.take_zero, List.nil_append, Nat.zero_add, List.drop_of_length_le (by omega),
      List.append_nil, List.take_append_of_le_length (by simp [poly1305_mac_length]),
      List.take_of_length_le (by simp [poly1305_mac_length])] at hm2
    dsimp only [List.length]; rw [unwind_one]
    exact hare_wipe_prefix0 (zBs := poly1305_mac keyBs msgBs ++ List.replicate 40 0)
      (R := polySA p vs ⋆ EA(poly1305_mac keyBs msgBs, vs.1.dataAddr) ⋆ EA(keyBs, vs.2.1.dataAddr)
        ⋆ EA(msgBs, vs.2.2.1.dataAddr) ⋆ R)
      hwv htwv (by simp [poly1305_mac_length]) hw (by decide) (fun _ => htwA')
      (by dsimp only [polySA] at hm2 ⊢; exact sep_ac hm2)
      fun m3 hm3 => hQok m3 _ _ rfl rfl (by dsimp only [polySA] at hm3 ⊢; exact sep_ac hm3)
public abbrev aeadOutNeed (isSeal : Bool) (dataLen : Nat) : Nat :=
  if isSeal then dataLen + 16 else dataLen - 16
public abbrev aeadWorkNeed (isSeal : Bool) (dataLen : Nat) : Nat :=
  (if isSeal then dataLen else dataLen - 16) + 88
@[expose] public def aeadBodyErr? (isSeal : Bool) (outLen dataLen workLen pre : Nat) :
    Option (BitVec 8) :=
  if !isSeal && dataLen < 16 then some errInvalidLen
  else if (if isSeal then aeadMaxPtLen else 16 + aeadMaxPtLen) < dataLen then some errMsgTooLong
  else if outLen != aeadOutNeed isSeal dataLen then some errInvalidLen
  else if workLen < pre + aeadWorkNeed isSeal dataLen then some errSmallBuf else none
@[expose] public def aeadEval (isSeal : Bool) (key nonce aad data : Bytes) : Bool × Bytes :=
  if isSeal then (true, aeadSealCombined key nonce aad data)
  else aeadOpenCT key nonce aad (data.take (data.length - 16)) (data.drop (data.length - 16))
private theorem aeadBodyErr_none_work {isSeal oL dL wL p}
    (h : aeadBodyErr? isSeal oL dL wL p = none) : p + aeadWorkNeed isSeal dL ≤ wL := by
  dsimp only [aeadBodyErr?] at h
  by_cases h1 : (!isSeal && decide (dL < 16)) = true; · simp [h1] at h
  by_cases h2 : (if isSeal then aeadMaxPtLen else 16 + aeadMaxPtLen) < dL; · simp [h1, h2] at h
  by_cases h3 : (oL != aeadOutNeed isSeal dL) = true; · simp [h1, h2, h3] at h
  by_cases h4 : wL < p + aeadWorkNeed isSeal dL; · simp [h1, h2, h3, h4] at h
  omega
@[expose] public def aeadCoreSpec (isSeal : Bool) : FnSpec
    [.slice .u8, .slice .u8, .slice .u8, .slice .u8, .slice .u8] hareCryptoRes :=
  fun (kn, out, aad, data, work, ()) m Q _ => ∃ (kn0 out0 aadBs dataBs workBs : Bytes) (R : MPred),
    SliceValid kn kn0.length ∧ SliceValid out out0.length ∧ SliceValid aad aadBs.length ∧
    SliceValid data dataBs.length ∧ SliceValid work workBs.length ∧ SliceNoWrap work workBs.length ∧
    (EA(kn0, kn.dataAddr) ⋆ EA(out0, out.dataAddr) ⋆ EA(aadBs, aad.dataAddr) ⋆
      EA(dataBs, data.dataAddr) ⋆ EA(workBs, work.dataAddr) ⋆ R) m ∧ ∀ m' out' work',
      errOr Q m (let res := aeadEval isSeal (kn0.take 32) (kn0.drop 32) aadBs dataBs
          let workNeed := aeadWorkNeed isSeal dataBs.length
          out' = res.2 → work' = List.replicate workNeed 0 ++ workBs.drop workNeed →
          (EA(kn0, kn.dataAddr) ⋆ EA(out', out.dataAddr) ⋆ EA(aadBs, aad.dataAddr) ⋆ EA(dataBs,
            data.dataAddr) ⋆ EA(work', work.dataAddr) ⋆ R) m' →
          Q (if res.1 then retOkVal else retErrVal errAuthFailed) m')
        (if kn0.length != 44 then some errInvalidLen else
          aeadBodyErr? isSeal out0.length dataBs.length workBs.length 0)
@[expose] public def aeadTailExpr {V L F} (aeadFn : F aeadSig .size)
    (kn out aad data work : V (.slice .u8)) (outNeed workNeed : V .size) :
    HExpr V L F hareCryptoRes hareCryptoRes :=
  .if_ (.binop (.intCmp .ne .size) (.sliceLen (.var out)) (.var outNeed)) (retErr errInvalidLen) <|
  .if_ (.binop (.intCmp .lt .size) (.sliceLen (.var work)) (.var workNeed)) (retErr errSmallBuf) <|
  .let_ (.subslice (.var work) (.const 0#64) (.var workNeed)) fun ows =>
  .defer_ (hareZeroExpr ows workNeed) (.let_ (.call aeadFn (.cons (.sliceData (.var ows)) (.cons
    (.sliceData (.var kn)) (.cons (.sliceData (.var aad)) (.cons (.sliceLen (.var aad)) (.cons
    (.sliceData (.var data)) (.cons (.sliceLen (.var data)) .nil))))))) fun rc =>
    .let_ (.const (t := .size) 0#64) fun c0 => .if_ (.binop (.intCmp .ne .size) (.var rc) (.const
    0#64)) (.let_ (hareCopyExpr out ows c0 c0 outNeed) fun _ => retOk)
    (.let_ (hareZeroExpr out outNeed) fun _ => retErr errAuthFailed))
@[expose] public def aeadCoreExpr {V L F} (isSeal : Bool) (aeadFn : F aeadSig .size)
    (kn out aad data work : V (.slice .u8)) : HExpr V L F hareCryptoRes hareCryptoRes :=
  .if_ (.binop (.intCmp .ne .size) (.sliceLen (.var kn)) (.const (b64 44)))
    (retErr errInvalidLen) <| if isSeal then
    .if_ (.binop (.intCmp .lt .size) (.const (b64 aeadMaxPtLen)) (.sliceLen (.var data)))
      (retErr errMsgTooLong) <| .let_ (.binop (.add .size) (.sliceLen (.var data)) (.const 16#64))
      fun oN => .let_ (.binop (.add .size) (.sliceLen (.var data)) (.const 88#64)) fun wN =>
      aeadTailExpr aeadFn kn out aad data work oN wN
  else
    .if_ (.binop (.intCmp .lt .size) (.sliceLen (.var data)) (.const (b64 16)))
      (retErr errInvalidLen) <| .if_ (.binop (.intCmp .lt .size) (.const (b64 (16 +
      aeadMaxPtLen))) (.sliceLen (.var data))) (retErr errMsgTooLong) <| .let_ (.binop (.sub .size)
      (.sliceLen (.var data)) (.const 16#64)) fun ctL => .let_ (.binop (.add .size) (.var ctL)
      (.const 88#64)) fun wN => aeadTailExpr aeadFn kn out aad data work ctL wN
private theorem aeadCoreExpr_wf {V₁ V₂ L₁ L₂ F₁ F₂} (isSeal : Bool) {Gv : VarCtx V₁ V₂} {Gl :
    LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂} {af₁ af₂ : _} {kn₁ out₁ aad₁ data₁ work₁ kn₂ out₂ aad₂ data₂
    work₂ : _} (haf : ⟨(aeadSig, .size), af₁, af₂⟩ ∈ Gf) (hk : ⟨.slice .u8, (kn₁, kn₂)⟩ ∈ Gv)
    (ho : ⟨.slice .u8, (out₁, out₂)⟩ ∈ Gv) (ha : ⟨.slice .u8, (aad₁, aad₂)⟩ ∈ Gv)
    (hd : ⟨.slice .u8, (data₁, data₂)⟩ ∈ Gv) (hw : ⟨.slice .u8, (work₁, work₂)⟩ ∈ Gv) : HWf Gv Gl
    Gf (aeadCoreExpr isSeal af₁ kn₁ out₁ aad₁ data₁ work₁) (aeadCoreExpr isSeal af₂ kn₂ out₂ aad₂
    data₂ work₂) := by
  cases isSeal <;> simp only [aeadCoreExpr, aeadTailExpr, Bool.false_eq_true, ↓reduceIte] <;> hwf
private theorem aeadCore_wp (isSeal : Bool) : ∀ args m Q A, aeadCoreSpec isSeal args m Q A →
    HWp(hareCryptoRes) [] Q Q A (aeadCoreExpr isSeal (if isSeal then aeadSealHSpec else
      aeadOpenHSpec) args.1 args.2.1 args.2.2.1 args.2.2.2.1 args.2.2.2.2.1) m := by
  rintro ⟨kn, out, aad, data, work, ⟨⟩⟩ m Q A ⟨kn0, out0, aadBs, dataBs, workBs, R, hkv, hov,
    hav, hdv, hwv, hwnw, hm, hQ⟩
  have hmaxB : 16 + aeadMaxPtLen + 88 < 2 ^ 64 := by dsimp [aeadMaxPtLen]; decide
  unfold aeadCoreExpr
  refine hare_slice_ne_err errInvalidLen _ hkv (by decide)
    (fun h => by simpa [h, unwind_nil] using hQ m out0 workBs) fun hkn44 => ?_
  have htailWp : ∀ (ptLen : Nat), ptLen = (if isSeal then dataBs.length else dataBs.length - 16) →
      (¬ isSeal → 16 ≤ dataBs.length) → ptLen ≤ aeadMaxPtLen →
      HWp(hareCryptoRes) [] Q Q A (aeadTailExpr (if isSeal then aeadSealHSpec else aeadOpenHSpec)
        kn out aad data work (b64 (if isSeal then dataBs.length + 16 else ptLen))
        (b64 (ptLen + 88))) m := by
    intro ptLen hpt h16 hleMax
    let oNeedN := if isSeal then dataBs.length + 16 else ptLen; let wNeedN := ptLen + 88
    have hoNeed : oNeedN = ptLen + (if isSeal then 16 else 0) := by
      cases isSeal <;> dsimp only [oNeedN] at hpt ⊢ <;> simp_all <;> omega
    have hwNeed : wNeedN = ptLen + 88 := rfl
    have hoNeed' : oNeedN = aeadOutNeed isSeal dataBs.length := by
      dsimp only [oNeedN, aeadOutNeed]; rw [hpt]; cases isSeal <;> rfl
    have hwNeed' : wNeedN = aeadWorkNeed isSeal dataBs.length := by rw [hwNeed, hpt]
    have hPre1 : (!isSeal && decide (dataBs.length < 16)) = false := by
      cases isSeal <;> simp_all <;> omega
    have hPre2 : ¬ (if isSeal then aeadMaxPtLen else 16 + aeadMaxPtLen) < dataBs.length := by
      cases isSeal <;> simp_all <;> omega
    have hbO : (b64 oNeedN).toNat = oNeedN :=
      bv64_ofNat_toNat (by dsimp only [oNeedN]; cases isSeal <;> simp_all <;> omega)
    have hbW : (b64 wNeedN).toNat = wNeedN := bv64_ofNat_toNat (by omega)
    unfold aeadTailExpr
    refine hare_guard_ne_wp _ _ _ _ rfl2 rfl2 (fun h => retErr_wp (by
      rw [hov.1.symm, hbO] at h; have hQ' := hQ m out0 workBs
      simpa [hkn44, aeadBodyErr?, hPre1, hPre2, hoNeed'.symm, h, unwind_nil] using hQ'))
      fun hoEq => ?_
    rw [hov.1.symm, hbO] at hoEq
    refine hare_guard_lt_wp _ _ _ _ rfl2 rfl2 (fun h => retErr_wp (by
      rw [hwv.1.symm, hbW] at h; have hQ' := hQ m out0 workBs
      simpa [hkn44, aeadBodyErr?, hPre1, hPre2, hoNeed'.symm, hoEq, ← hwNeed', h, unwind_nil] using
        hQ')) fun hwGe => ?_
    rw [hwv.1.symm, hbW] at hwGe
    have hQok := hQ; dsimp only at hQok; simp only [hkn44, bne_self_eq_false, ↓reduceIte,
      aeadBodyErr?, hPre1, hPre2, hoNeed'.symm, hoEq, ← hwNeed', Nat.zero_add,
      show ¬ workBs.length < wNeedN by omega, Bool.false_eq_true] at hQok
    rw [hare_wp_let]; refine subslice_prefix_wp (EA(kn0, kn.dataAddr) ⋆ EA(out0, out.dataAddr) ⋆
        EA(aadBs, aad.dataAddr) ⋆ EA(dataBs, data.dataAddr) ⋆ R) wNeedN rfl2 rfl2 hwv hwnw hwGe
      (by omega) (by sep_ac hm) fun ows howsv _ howsA' hm0 => ?_
    have hws0L : (workBs.take wNeedN).length = wNeedN := List.length_take_of_le hwGe
    dsimp only [Frontend.Hare.Expr.Wp, ExprList.Wp]
    let res := aeadEval isSeal (kn0.take 32) (kn0.drop 32) aadBs dataBs
    let Rw : MPred := EA(kn0, kn.dataAddr) ⋆ EA(aadBs, aad.dataAddr) ⋆ EA(dataBs, data.dataAddr) ⋆
      EA(workBs.drop wNeedN, work.dataAddr + b64 wNeedN) ⋆ R
    let slots : Bytes → Bytes → Mem 64 → Prop := fun wB oB =>
      EA(wB, ows.dataAddr) ⋆ EA(oB, out.dataAddr) ⋆ Rw
    have hfin : ∀ (padN : Nat) (rc : B64) (m1 : Mem 64), padN = (if isSeal then 72 else 88) →
        rc = (if res.1 then 1#64 else 0#64) → res.2.length = oNeedN →
        (res.1 = false → res.2 = List.replicate oNeedN 0) →
        slots (res.2 ++ List.replicate padN 0) out0 m1 →
        HWp(hareCryptoRes) [fun K m' => HWp [] (fun _ m'' => K m'') neverPost A
            (hareZeroExpr ows (b64 (ptLen + 88))) m']
          (fun v m' => HWp [] (fun _ m'' => Q v m'') neverPost A (hareZeroExpr ows (b64 (ptLen +
            88))) m') Q A (.let_ (.const (t := .size) 0#64) fun c0 => .if_ (.binop (.intCmp
          .ne .size) (.const rc) (.const 0#64)) (.let_ (hareCopyExpr out ows c0 c0 (b64 oNeedN))
          fun _ => retOk) (.let_ (hareZeroExpr out (b64 oNeedN)) fun _ => retErr errAuthFailed))
          m1 := by
      intro padN rc m1 hpad hrc hresL hres0 hm1; rw [hare_wp_let_pure _ rfl2]
      have howL : (res.2 ++ List.replicate padN 0).length = wNeedN := by
        simp only [List.length_append, List.length_replicate, hresL, hpad, wNeedN]
        cases isSeal <;> dsimp only [oNeedN] <;> simp_all <;> omega
      have hwipe : ∀ (vOut : HVal hareCryptoRes) (m2 : Mem 64),
          slots (res.2 ++ List.replicate padN 0) res.2 m2 →
          vOut = (if res.1 then retOkVal else retErrVal errAuthFailed) →
          unwind 1 [fun K m' => HWp [] (fun _ m'' => K m'') neverPost A
            (hareZeroExpr ows (b64 (ptLen + 88))) m'] (fun m' => Q vOut m') m2 := by
        intro vOut m2 hm2 hvEq; rw [unwind_one]
        exact hare_wipe_prefix0 (zBs := res.2 ++ List.replicate padN 0)
          (R := EA(kn0, kn.dataAddr) ⋆ EA(res.2, out.dataAddr) ⋆ EA(aadBs, aad.dataAddr) ⋆
            EA(dataBs, data.dataAddr) ⋆ R)
          hwv howsv howL hwGe (by omega) (fun _ => howsA')
          (by dsimp only [slots, Rw] at hm2; sep_ac hm2) fun m3 hm3 => by
            have hQ2 := hQok m3 res.2 (List.replicate wNeedN 0 ++ workBs.drop wNeedN) rfl rfl
              (sep_ac hm3)
            simpa [res, hvEq] using hQ2
      refine hare_guard_ne_wp _ _ _ _ rfl2 rfl2 (fun hne => ?_) (fun heq => ?_)
      · have hT : res.1 = true := by cases h : res.1 <;> simp [hrc, h] at hne; rfl
        have hoFit : oNeedN ≤ (res.2 ++ List.replicate padN 0).length := by
          rw [howL]; dsimp only [wNeedN, oNeedN]; cases isSeal <;> simp [hpt] <;> omega
        refine hareCopy0_wp 0 oNeedN (dstBs := out0) (srcBs := res.2 ++ List.replicate padN 0)
          (R := Rw) hov (by simpa [howL] using howsv) (by omega) hoFit
          (by dsimp only [slots, Rw] at hm1 ⊢; sep_ac hm1) fun m2 hm2 => ?_
        rw [List.take_zero, List.nil_append, Nat.zero_add, List.drop_of_length_le (by omega),
          List.append_nil, List.take_append_of_le_length (by omega),
          List.take_of_length_le (by omega)] at hm2
        exact retOk_wp (hwipe retOkVal m2 (by dsimp only [slots]; exact sep_ac hm2) (by simp [hT]))
      · have hF : res.1 = false := by cases h : res.1 <;> simp [hrc, h] at heq; rfl
        refine hareZeroExact_wp oNeedN (bs := out0) (R := EA(res.2 ++ List.replicate padN 0,
            ows.dataAddr) ⋆ Rw) hov hoEq (by omega) (by dsimp only [slots, Rw] at hm1 ⊢; sep_ac hm1)
          fun m2 hm2 => ?_
        rw [← hres0 hF] at hm2
        exact retErr_wp (hwipe (retErrVal errAuthFailed) m2
          (by dsimp only [slots]; exact sep_ac hm2) (by simp [hF]))
    let Paead : B64 → Mem 64 → Prop := fun rc m1 => rc = (if res.1 then 1#64 else 0#64) ∧
      slots (res.2 ++ List.replicate (if isSeal then 72 else 88) 0) out0 m1
    let RoW := EA(out0, out.dataAddr) ⋆ EA(workBs.drop wNeedN, work.dataAddr + b64 wNeedN) ⋆ R
    refine ⟨Paead, A, ?_, fun rc m1 h1 => ?_, fun _ _ h => h⟩
    · cases isSeal
      · refine Or.inr ⟨workBs.take wNeedN, kn0, aadBs, dataBs, ptLen, RoW,
          (by have h16' := h16 Bool.false_ne_true; simp at hpt; omega),
          by simpa [wNeedN] using hws0L, hkn44, hav.2.2.1, hleMax, by omega, sv_len_eq hav,
          sv_len_eq hdv, by simp only [nptr_data, RoW]; exact sep_ac hm0, fun m' hm' => ?_⟩
        simp only [nptr_data, RoW] at hm'; have hpt' : ptLen = dataBs.length - 16 := by
          simpa using hpt
        dsimp only [Paead, res, slots, Rw, aeadEval]
        exact ⟨by simp only [Bool.false_eq_true, ↓reduceIte, ← hpt']; cases (aeadOpenCT
            (kn0.take 32) (kn0.drop 32) aadBs (dataBs.take ptLen) (dataBs.drop ptLen)).1 <;> rfl,
          by simp only [Bool.false_eq_true, ↓reduceIte, ← hpt']; exact sep_ac hm'⟩
      · refine Or.inr ⟨workBs.take wNeedN, kn0, aadBs, dataBs, RoW,
          by simpa [wNeedN, hpt] using hws0L, hkn44, hav.2.2.1,
          by simp at hpt; omega, by simp at hpt; omega, sv_len_eq hav, sv_len_eq hdv,
          by simp only [nptr_data, RoW]; exact sep_ac hm0, fun m' hm' => ?_⟩
        simp only [nptr_data, RoW] at hm'; dsimp only [Paead, res, slots, Rw, aeadEval]
        exact ⟨by simp, by simp only [↓reduceIte]; exact sep_ac hm'⟩
    · rcases h1 with ⟨hrc, hm1⟩; cases isSeal
      · have hs := aeadOpenCT_spec (kn0.take 32) (kn0.drop 32) aadBs (dataBs.take ptLen)
          (dataBs.drop ptLen)
        have hpt' : ptLen = dataBs.length - 16 := by simpa using hpt
        have htakeL : (dataBs.take ptLen).length = ptLen := List.length_take_of_le (by omega)
        exact hfin 88 rc m1 rfl hrc (by dsimp only [res, aeadEval, oNeedN]; simp only [
            Bool.false_eq_true, ↓reduceIte, ← hpt', hs.1, htakeL])
          (fun hF => by dsimp only [res, aeadEval] at hF ⊢; simp only [Bool.false_eq_true,
            ↓reduceIte, ← hpt'] at hF ⊢; rw [(hs.2.2 hF).2, htakeL]; rfl) hm1
      · exact hfin 72 rc m1 rfl hrc (by simp [res, aeadEval, oNeedN, aeadSealCombined_length])
          (fun h => absurd h (by simp [res, aeadEval])) hm1
  have b64AddC : ∀ {x : B64} {a c : Nat}, x.toNat = a → c < 2 ^ 64 → a + c < 2 ^ 64 →
      x + b64 c = b64 (a + c) := fun hx hc hac => BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_add, hx, bv64_ofNat_toNat hc, bv64_ofNat_toNat hac, Nat.mod_eq_of_lt hac])
  have b64SubC : ∀ {x : B64} {a c : Nat}, x.toNat = a → c ≤ a → a < 2 ^ 64 →
      x - b64 c = b64 (a - c) := fun hx hca ha => BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hx, bv64_ofNat_toNat (by omega)]; exact hca),
      hx, bv64_ofNat_toNat (by omega), bv64_ofNat_toNat (by omega)])
  cases isSeal
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine hare_slice_lt_err errInvalidLen _ hdv (by decide)
      (fun h => by simpa [hkn44, aeadBodyErr?, h, unwind_nil] using hQ m out0 workBs) fun h16 => ?_
    refine hare_slice_gt_err errMsgTooLong _ hdv (by omega) (fun h => by
      simpa [hkn44, aeadBodyErr?, show ¬ dataBs.length < 16 by omega, h, unwind_nil] using
        hQ m out0 workBs) fun hMax => ?_
    repeat rw [hare_wp_let_pure _ rfl2]
    rw [b64SubC hdv.1.symm h16 (by omega), b64AddC (bv64_ofNat_toNat (by omega)) (by decide)
      (by omega)]
    exact htailWp (dataBs.length - 16) rfl (fun _ => h16) (by omega)
  · simp only [↓reduceIte]
    refine hare_slice_gt_err errMsgTooLong _ hdv (by omega)
      (fun h => by simpa [hkn44, aeadBodyErr?, h, unwind_nil] using hQ m out0 workBs) fun hMax => ?_
    repeat rw [hare_wp_let_pure _ rfl2]
    rw [b64AddC hdv.1.symm (by decide) (by omega), b64AddC hdv.1.symm (by decide) (by omega)]
    exact htailWp dataBs.length rfl (fun h => absurd rfl h) hMax
/-! ### 2D. `aeadOrSeed`, 4 Verified `HareExtModule`s, `ModuleOk.linkExits`, `#assert_std3` -/
local notation "cryptoReqTy" =>
  slicesReqTy "crypto_req" ["out", "key", "nonce", "aad", "data", "work"]
public abbrev aeadCoreSig : List HareTy :=
  [.slice .u8, .slice .u8, .slice .u8, .slice .u8, .slice .u8]
private theorem rep0_drop_overwrite (a b : Nat) (xs : Bytes) :
    List.replicate a 0 ++ (List.replicate b 0 ++ xs.drop b).drop a =
      List.replicate (max a b) 0 ++ xs.drop (max a b) := by
  by_cases h : a ≤ b
  · rw [Nat.max_eq_right h, show b = a + (b - a) by omega, rep_add, List.append_assoc,
      List.drop_left' (by simp), ← List.append_assoc, ← rep_add]
  · rw [Nat.max_eq_left (by omega), List.drop_append, List.length_replicate, List.drop_replicate,
      show b - a = 0 by omega, List.replicate_zero, List.nil_append, List.drop_drop,
      show b + (a - b) = a by omega]
private theorem hare_wp_defer {ret t ds cleanup body} {Q : HPost t} {PR : HPost ret} {A m}
    (h : HWp(ret) ((fun K m' => HWp [] (fun _ m'' => K m'') neverPost A cleanup m') :: ds)
      (fun v m' => HWp [] (fun _ m'' => Q v m'') neverPost A cleanup m') PR A body m) :
    HWp(ret) ds Q PR A (.defer_ cleanup body) m := h
public abbrev cryptoSA (p : HVal (cryptoReqTy).ptr) (vs : HVal cryptoReqTy) : MPred :=
  sliceStructAt p.addr ["out", "key", "nonce", "aad", "data", "work"] vs
public abbrev aeadPre5R (Fbase : MPred) (vs : HVal cryptoReqTy)
    (outBs keyBs nonceBs aadBs dataBs : Bytes) (R : MPred) : MPred :=
  Fbase ⋆ EA(outBs, vs.1.dataAddr) ⋆ EA(keyBs, vs.2.1.dataAddr) ⋆ EA(nonceBs, vs.2.2.1.dataAddr) ⋆
  EA(aadBs, vs.2.2.2.1.dataAddr) ⋆ EA(dataBs, vs.2.2.2.2.1.dataAddr) ⋆ R
public abbrev aeadFullSlotsR (Fbase : MPred) (vs : HVal cryptoReqTy)
    (outBs keyBs nonceBs aadBs dataBs workBs : Bytes) (R : MPred) : MPred :=
  aeadPre5R Fbase vs outBs keyBs nonceBs aadBs dataBs
    (EA(workBs, vs.2.2.2.2.2.1.dataAddr) ⋆ R)
public abbrev aeadAfterPreQ (isSeed isSeal : Bool) (Fbase : MPred) (vs : HVal cryptoReqTy)
    (out0 keyBs nonceBs aadBs dataBs workBs : Bytes) (R : MPred) (Q : HPost hareCryptoRes) : Prop :=
  ∀ m' out' work',
    let preWork := if isSeed then 236 else 44
    let effKey := if isSeed then sha256Digest keyBs else keyBs
    if isSeed && 2305843009213693951 < keyBs.length then
      out' = out0 → work' = List.replicate 44 0 ++ workBs.drop 44 →
      aeadFullSlotsR Fbase vs out' keyBs nonceBs aadBs dataBs work' R m' →
      Q (retErrVal errMsgTooLong) m'
    else match aeadBodyErr? isSeal out0.length dataBs.length workBs.length 44 with
    | some e => out' = out0 → work' = List.replicate preWork 0 ++ workBs.drop preWork →
        aeadFullSlotsR Fbase vs out' keyBs nonceBs aadBs dataBs work' R m' → Q (retErrVal e) m'
    | none =>
        let res := aeadEval isSeal effKey nonceBs aadBs dataBs
        let totWork := max preWork (44 + aeadWorkNeed isSeal dataBs.length)
        out' = res.2 → work' = List.replicate totWork 0 ++ workBs.drop totWork →
        aeadFullSlotsR Fbase vs out' keyBs nonceBs aadBs dataBs work' R m' →
        Q (if res.1 then retOkVal else retErrVal errAuthFailed) m'
@[expose] public def aeadOrSeedSliceSpec (isSeed isSeal : Bool) :
    FnSpec [(cryptoReqTy).ptr] hareCryptoRes :=
  fun (p, ()) m Q _ => ∃ (vs : HVal (cryptoReqTy))
      (out0 keyBs nonceBs aadBs dataBs workBs : Bytes) (R : MPred),
    SliceValid vs.1 out0.length ∧ SliceValid vs.2.1 keyBs.length ∧
    SliceNoWrap vs.2.1 keyBs.length ∧ SliceValid vs.2.2.1 nonceBs.length ∧
    SliceValid vs.2.2.2.1 aadBs.length ∧ SliceValid vs.2.2.2.2.1 dataBs.length ∧
    SliceValid vs.2.2.2.2.2.1 workBs.length ∧ SliceNoWrap vs.2.2.2.2.2.1 workBs.length ∧
    aeadFullSlotsR (cryptoSA p vs) vs out0 keyBs nonceBs aadBs dataBs workBs R m ∧
    errOr Q m (aeadAfterPreQ isSeed isSeal (cryptoSA p vs) vs out0 keyBs nonceBs aadBs dataBs workBs
      R Q) (if nonceBs.length != 12 then some errInvalidLen else if !isSeed && keyBs.length != 32
      then some errInvalidLen else if workBs.length < (if isSeed then 236 else 44) then some
      errSmallBuf else none)
@[expose] public def aeadOrSeedTail {V L F} (shaCore? : Option (F shaCoreSig hareCryptoRes))
    (aeadCore : F aeadCoreSig hareCryptoRes) (out key nonce aad data work : V (.slice .u8)) :
    HExpr V L F hareCryptoRes hareCryptoRes :=
  .if_ (.binop (.intCmp .lt .size) (.sliceLen (.var work)) (.const (b64 (if shaCore?.isSome then
    236 else 44)))) (retErr errSmallBuf) <| .let_ (.const (t := .size) 0#64) fun c0 => .let_ (.const
    (t := .size) 12#64) fun c12 => .let_ (.const (t := .size) 32#64) fun c32 => .let_ (.const
    (t := .size) 44#64) fun c44 => .let_ (.subslice (.var work) (.var c0) (.var c44)) fun kn =>
    .let_ (.subslice (.var work) (.var c44) (.sliceLen (.var work))) fun subWork => .defer_
    (hareZeroExpr kn c44) <| (match shaCore? with
    | some shaCore => .let_ (.subslice (.var kn) (.var c0) (.var c32)) fun knKey => .let_
        (.tryProp cryptoResPart (.call shaCore (.cons (.var knKey) (.cons (.var key) (.cons (.var
        subWork) .nil))))) fun _ => .let_ (hareCopyExpr kn nonce c32 c0 c12) fun _ => .call
        aeadCore (.cons (.var kn) (.cons (.var out) (.cons (.var aad) (.cons (.var data) (.cons
        (.var subWork) .nil)))))
    | none => .let_ (hareCopyExpr kn key c0 c0 c32) fun _ => .let_ (hareCopyExpr kn nonce c32 c0
        c12) fun _ => .call aeadCore (.cons (.var kn) (.cons (.var out) (.cons (.var aad) (.cons
        (.var data) (.cons (.var subWork) .nil))))))
@[expose] public def mkAeadOrSeedBody {V L F} (shaCore? : Option (F shaCoreSig hareCryptoRes))
    (aeadCore : F aeadCoreSig hareCryptoRes) (req : V (cryptoReqTy).ptr) :
    HExpr V L F hareCryptoRes hareCryptoRes :=
  withReqSlices "crypto_req" ["out", "key", "nonce", "aad", "data", "work"] req
    fun out key nonce aad data work =>
      .if_ (.binop (.intCmp .ne .size) (.sliceLen (.var nonce)) (.const 12#64))
        (retErr errInvalidLen) <| match shaCore? with
        | some _ => aeadOrSeedTail shaCore? aeadCore out key nonce aad data work
        | none => .if_ (.binop (.intCmp .ne .size) (.sliceLen (.var key)) (.const 32#64))
            (retErr errInvalidLen) (aeadOrSeedTail shaCore? aeadCore out key nonce aad data work)
private theorem mkAeadOrSeedBody_wf {V₁ V₂ L₁ L₂ F₁ F₂} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂}
    {Gf : FnCtx F₁ F₂} (sc?₁ : Option (F₁ shaCoreSig hareCryptoRes))
    (sc?₂ : Option (F₂ shaCoreSig hareCryptoRes)) {ac₁ : F₁ aeadCoreSig hareCryptoRes}
    {ac₂ : F₂ aeadCoreSig hareCryptoRes} {p₁ : V₁ (cryptoReqTy).ptr} {p₂ : V₂ (cryptoReqTy).ptr}
    (hsc : (sc?₁ = none ∧ sc?₂ = none) ∨
      ∃ s₁ s₂, sc?₁ = some s₁ ∧ sc?₂ = some s₂ ∧ ⟨(shaCoreSig, hareCryptoRes), s₁, s₂⟩ ∈ Gf)
    (hac : ⟨(aeadCoreSig, hareCryptoRes), ac₁, ac₂⟩ ∈ Gf)
    (hp : ⟨(cryptoReqTy).ptr, (p₁, p₂)⟩ ∈ Gv) :
    HWf Gv Gl Gf (mkAeadOrSeedBody sc?₁ ac₁ p₁) (mkAeadOrSeedBody sc?₂ ac₂ p₂) := by
  rcases hsc with ⟨rfl, rfl⟩ | ⟨s₁, s₂, rfl, rfl, hmem⟩ <;>
    dsimp only [mkAeadOrSeedBody, aeadOrSeedTail] <;> hwf
private theorem aead_wrep_seed (n : Nat) (xs : Bytes) :
    List.replicate 44 0 ++ (List.replicate n 0 ++ (List.replicate 192 0 ++ xs.drop 236).drop n) =
      List.replicate (max 236 (44 + n)) 0 ++ xs.drop (max 236 (44 + n)) := by
  rw [show (236 : Nat) = 44 + 192 from rfl, ← List.drop_drop (l := xs)]
  rw [rep0_drop_overwrite n 192 (xs.drop 44), ← List.append_assoc, ← rep_add, List.drop_drop,
    show 44 + max n 192 = max (44 + 192) (44 + n) by omega]
private theorem hare_wipeKn_at {kn subWork sWrk : HVal (.slice .u8)} {kn44 sw' workBs : Bytes}
    {Rmid : MPred} {rv : HVal hareCryptoRes} {Q : HPost hareCryptoRes} {A : AbortPost} {m : Mem 64}
    (hwv : SliceValid sWrk workBs.length) (hknv : SliceValid kn 44) (hknL : kn44.length = 44)
    (hswL : sw'.length = workBs.length - 44) (hknA : kn.dataAddr = sWrk.dataAddr)
    (hswA : 44 < workBs.length → subWork.dataAddr = sWrk.dataAddr + 44#64)
    (hm : (EA(kn44, kn.dataAddr) ⋆ (EA(sw', subWork.dataAddr) ⋆ Rmid)) m)
    (hQ : ∀ m', (EA(List.replicate 44 0 ++ sw', sWrk.dataAddr) ⋆ Rmid) m' → Q rv m') :
    HWp [] (fun _ m'' => Q rv m'') neverPost A (hareZeroExpr kn 44#64) m := by
  refine hareZeroExact_wp 44 (bs := kn44) (R := EA(sw', subWork.dataAddr) ⋆ Rmid)
    (by simpa [hknL] using hknv) hknL (by decide) hm fun m' hm' => ?_
  refine hQ m' ?_
  by_cases hgt : 44 < workBs.length
  · rw [hknA, hswA hgt] at hm'
    rw [eq_append_At sWrk.dataAddr (List.replicate 44 0) sw' (by
      simp; have := hwv.2.2.1; omega), List.length_replicate, show b64 44 = 44#64 from rfl]
    exact sep_ac hm'
  · have hsw0 : sw' = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp only [hsw0, List.append_nil, eq_nil_At] at hm' ⊢; rw [← hknA]; exact sep_ac hm'
private theorem mkAeadAfterKey_wp (isSeed isSeal : Bool) (vs : HVal cryptoReqTy)
    (kn subWork : HVal (.slice .u8)) (out0 keyBs nonceBs aadBs dataBs workBs : Bytes)
    (Fbase R : MPred) (mK : Mem 64) (knMid subW0 : Bytes) (Q : HPost hareCryptoRes)
    (A : AbortPost) (hov : SliceValid vs.1 out0.length) (_hkv : SliceValid vs.2.1 keyBs.length)
    (hnv : SliceValid vs.2.2.1 nonceBs.length) (hav : SliceValid vs.2.2.2.1 aadBs.length)
    (hdv : SliceValid vs.2.2.2.2.1 dataBs.length) (hwv : SliceValid vs.2.2.2.2.2.1 workBs.length)
    (hknv : SliceValid kn 44) (hswv : SliceValid subWork (workBs.length - 44))
    (hswnw : SliceNoWrap subWork (workBs.length - 44))
    (hknA' : kn.dataAddr = vs.2.2.2.2.2.1.dataAddr)
    (hswA : 44 < workBs.length → subWork.dataAddr = vs.2.2.2.2.2.1.dataAddr + 44#64)
    (hnon : nonceBs.length = 12) (hwGe : (if isSeed then 236 else 44) ≤ workBs.length)
    (hkeyCond : !isSeed = true → keyBs.length = 32)
    (hknMidL : knMid.length = 44) (hkBound : isSeed = true → keyBs.length ≤ 2305843009213693951)
    (htake32 : knMid.take 32 = (if isSeed then sha256Digest keyBs else keyBs))
    (hsubW0 : subW0 = (if isSeed then List.replicate 192 0 ++ workBs.drop 236 else workBs.drop 44))
    (hmK : aeadPre5R Fbase vs out0 keyBs nonceBs aadBs dataBs (EA(knMid, kn.dataAddr) ⋆
      EA(subW0, subWork.dataAddr) ⋆ R) mK)
    (hQok : aeadAfterPreQ isSeed isSeal Fbase vs out0 keyBs nonceBs aadBs dataBs workBs R Q) :
    HWp(hareCryptoRes) [fun K m' => HWp [] (fun _ m'' => K m'') neverPost A (hareZeroExpr kn 44#64)
        m'] (fun v m' => HWp [] (fun _ m'' => Q v m'') neverPost A (hareZeroExpr kn 44#64) m') Q A
      (.let_ (hareCopyExpr kn vs.2.2.1 32#64 0#64 12#64) fun _ => .call (aeadCoreSpec isSeal)
        (.cons (.var kn) (.cons (.var vs.1) (.cons (.var vs.2.2.2.1) (.cons (.var vs.2.2.2.2.1)
          (.cons (.var subWork) .nil)))))) mK := by
  dsimp only [aeadPre5R] at hmK
  have hsw0L : subW0.length = workBs.length - 44 := by
    rw [hsubW0]; cases isSeed
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_drop]
    · simp only [↓reduceIte] at hwGe; simp only [↓reduceIte, List.length_append,
        List.length_replicate, List.length_drop]; omega
  rw [hare_wp_let]; refine hareCopy0_wp 32 12 (dstBs := knMid) (srcBs := nonceBs)
    (R := Fbase ⋆ EA(out0, vs.1.dataAddr) ⋆ EA(keyBs, vs.2.1.dataAddr) ⋆
      EA(aadBs, vs.2.2.2.1.dataAddr) ⋆ EA(dataBs, vs.2.2.2.2.1.dataAddr) ⋆
      EA(subW0, subWork.dataAddr) ⋆ R) (by simpa [hknMidL] using hknv) hnv
    (by omega) (by omega) (by sep_ac hmK) fun m1 hm1 => ?_
  rw [List.take_of_length_le (l := nonceBs) (by omega), List.drop_of_length_le (l := knMid) (by
    omega), List.append_nil, htake32] at hm1
  let effKey := if isSeed then sha256Digest keyBs else keyBs; have heffL : effKey.length = 32 := by
    cases isSeed; exact hkeyCond rfl; simp [effKey, sha256Digest_length]
  let kn44 := effKey ++ nonceBs; have hkn44L : kn44.length = 44 := by simp [kn44, heffL, hnon]
  have hkn44T : kn44.take 32 = effKey := by simp [kn44, heffL]
  have hkn44D : kn44.drop 32 = nonceBs := by simp [kn44, heffL]
  dsimp only [Frontend.Hare.Expr.Wp, ExprList.Wp, unwindIfNever]
  refine ⟨_, A, ⟨kn44, out0, aadBs, dataBs, subW0, Fbase ⋆ EA(keyBs, vs.2.1.dataAddr) ⋆
    EA(nonceBs, vs.2.2.1.dataAddr) ⋆ R, by simpa [hkn44L] using hknv, hov, hav, hdv,
    by simpa [hsw0L] using hswv, by simpa [hsw0L] using hswnw, sep_ac hm1, fun m2 out' sw' => ?_⟩,
    fun rv m2 hrv => hrv, fun _ _ h => h⟩
  have hwipeKn : ∀ (m2 : Mem 64) (rv : HVal hareCryptoRes) (out' sw' : Bytes),
      sw'.length = workBs.length - 44 →
      (EA(kn44, kn.dataAddr) ⋆ EA(out', vs.1.dataAddr) ⋆ EA(aadBs, vs.2.2.2.1.dataAddr) ⋆
        EA(dataBs, vs.2.2.2.2.1.dataAddr) ⋆ EA(sw', subWork.dataAddr) ⋆ Fbase ⋆
        EA(keyBs, vs.2.1.dataAddr) ⋆ EA(nonceBs, vs.2.2.1.dataAddr) ⋆ R) m2 →
      (∀ m3, aeadFullSlotsR Fbase vs out' keyBs nonceBs aadBs dataBs
          (List.replicate 44 0 ++ sw') R m3 → Q rv m3) →
      HWp [] (fun _ m'' => Q rv m'') neverPost A (hareZeroExpr kn 44#64) m2 := by
    intro m2 rv out' sw' hsw'L hm2 hQ3
    exact hare_wipeKn_at (Rmid := Fbase ⋆ EA(out', vs.1.dataAddr) ⋆ EA(keyBs, vs.2.1.dataAddr) ⋆
      EA(nonceBs, vs.2.2.1.dataAddr) ⋆ EA(aadBs, vs.2.2.2.1.dataAddr) ⋆
      EA(dataBs, vs.2.2.2.2.1.dataAddr) ⋆ R) hwv hknv hkn44L hsw'L hknA' hswA (by sep_ac hm2)
      fun m3 hm3 => hQ3 m3 (by dsimp only [aeadFullSlotsR, aeadPre5R]; exact sep_ac hm3)
  have hSeedF : (isSeed && decide (2305843009213693951 < keyBs.length)) = false := by
    cases isSeed; rfl; simp only [Bool.true_and, decide_eq_false_iff_not]
    exact Nat.not_lt.mpr (hkBound rfl)
  have hPreW : List.replicate 44 0 ++ subW0 = List.replicate (if isSeed then 236 else 44) 0 ++
      workBs.drop (if isSeed then 236 else 44) := by
    rw [hsubW0]; cases isSeed; rfl; simp only [↓reduceIte]; rw [← List.append_assoc, ← rep_add]
  have hknNeF : (kn44.length != 44) = false := by simp [hkn44L]
  have hShift44 : aeadBodyErr? isSeal out0.length dataBs.length (workBs.length - 44) 0 =
      aeadBodyErr? isSeal out0.length dataBs.length workBs.length 44 := by
    simp only [aeadBodyErr?, aeadWorkNeed, Nat.zero_add]; congr 4; exact propext (by omega)
  dsimp only; simp only [hknNeF, Bool.false_eq_true, ↓reduceIte, hsw0L, hShift44]
  rcases herr : aeadBodyErr? isSeal out0.length dataBs.length workBs.length 44 with _ | e
  · intro h1 h2 hm2
    have hWorkGe := aeadBodyErr_none_work herr
    have hsw'L : sw'.length = workBs.length - 44 := by rw [h2]; simp [hsw0L]; omega
    refine hwipeKn m2 _ out' sw' hsw'L (by sep_ac hm2) fun m3 hm3 => ?_
    have hWrep : List.replicate 44 0 ++ sw' = List.replicate (max (if isSeed then 236 else 44)
        (44 + aeadWorkNeed isSeal dataBs.length)) 0 ++ workBs.drop
        (max (if isSeed then 236 else 44) (44 + aeadWorkNeed isSeal dataBs.length)) := by
      rw [h2, hsubW0]; cases isSeed
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← List.append_assoc, ← rep_add, List.drop_drop, Nat.max_eq_right (Nat.le_add_right _ _)]
      · simp only [↓reduceIte]; exact aead_wrep_seed (aeadWorkNeed isSeal dataBs.length) workBs
    have hQ3 := hQok m3 out' (List.replicate 44 0 ++ sw')
    simp only [hSeedF, Bool.false_eq_true, ↓reduceIte, herr] at hQ3
    rw [hkn44T, hkn44D] at h1 ⊢; exact hQ3 h1 hWrep hm3
  · refine hwipeKn m1 (retErrVal e) out0 subW0 hsw0L (by sep_ac hm1) fun m3 hm3 => ?_
    have hQ3 := hQok m3 out0 (List.replicate 44 0 ++ subW0)
    simp only [hSeedF, Bool.false_eq_true, ↓reduceIte, herr] at hQ3; exact hQ3 trivial hPreW hm3
private theorem mkAeadOrSeed_wp (isSeed isSeal : Bool) : ∀ args m Q A,
    aeadOrSeedSliceSpec isSeed isSeal args m Q A →
    HWp(hareCryptoRes) [] Q Q A (mkAeadOrSeedBody (if isSeed then some sha256CoreSpec else none)
      (aeadCoreSpec isSeal) args.1) m := by
  rintro ⟨p, ⟨⟩⟩ m Q A ⟨vs, out0, keyBs, nonceBs, aadBs, dataBs, workBs, R, hov, hkv, hknw, hnv,
    hav, hdv, hwv, hwnw, hm, hQ⟩
  dsimp only [aeadFullSlotsR, aeadPre5R, cryptoSA] at hm
  dsimp only [mkAeadOrSeedBody]; refine withReqSlices_wp hareCryptoRes hareCryptoRes "crypto_req"
    ["out", "key", "nonce", "aad", "data", "work"] (p := p) (vs := vs) (m := m) (R := EA(out0,
      vs.1.dataAddr) ⋆ EA(keyBs, vs.2.1.dataAddr) ⋆ EA(nonceBs, vs.2.2.1.dataAddr) ⋆
      EA(aadBs, vs.2.2.2.1.dataAddr) ⋆ EA(dataBs, vs.2.2.2.2.1.dataAddr) ⋆
      EA(workBs, vs.2.2.2.2.2.1.dataAddr) ⋆ R) (by sep_ac hm) _ ?_
  unslice
  refine hare_slice_ne_err errInvalidLen _ hnv (by decide)
    (fun h => by simpa [h, unwind_nil] using hQ) fun hnon => ?_
  have doWork : (!isSeed = true → keyBs.length = 32) → HWp(hareCryptoRes) [] Q Q A
      (aeadOrSeedTail (if isSeed then some sha256CoreSpec else none) (aeadCoreSpec isSeal)
        vs.1 vs.2.1 vs.2.2.1 vs.2.2.2.1 vs.2.2.2.2.1 vs.2.2.2.2.2.1) m := by
    intro hkeyCond; dsimp only [aeadOrSeedTail]
    have hPreK : (!isSeed && (keyBs.length != 32)) = false := by
      cases isSeed; simp [hkeyCond rfl]; rfl
    have hisSome : (if isSeed then some sha256CoreSpec else none).isSome = isSeed := by
      cases isSeed <;> rfl
    simp only [hisSome]
    refine hare_slice_lt_err errSmallBuf _ hwv (by cases isSeed <;> decide) (fun h => by
      simpa [hnon, hPreK, h, unwind_nil] using hQ) fun hwGe => ?_
    have hQok := hQ; simp only [errOr, hnon, bne_self_eq_false, hPreK, Bool.false_eq_true,
      show ¬ workBs.length < (if isSeed then 236 else 44) by omega, ↓reduceIte] at hQok
    have hw44 : 44 ≤ workBs.length := by cases isSeed <;> simp at hwGe <;> omega
    let preR : MPred → MPred := aeadPre5R (cryptoSA p vs) vs out0 keyBs nonceBs aadBs dataBs
    repeat rw [hare_wp_let_pure _ rfl2]
    rw [hare_wp_let]; refine subslice_prefix_wp (preR R) 44 rfl2 rfl2 hwv hwnw hw44 (by decide)
      (by dsimp only [preR, aeadPre5R, cryptoSA]; sep_ac hm) fun kn hknv hknnw hknA' hmkn0 => ?_
    rw [hare_wp_let]; refine subslice_wp rfl2 rfl2 hwv hwnw (by
      rw [bv64_ofNat_toNat (by decide), hwv.1.symm]; exact hw44) (by rw [hwv.1.symm]; omega)
      fun subWork hswv hswnw hswA => ?_
    rw [show (44#64 : B64).toNat = 44 from rfl, hwv.1.symm] at hswv hswnw hswA
    have hmkn : preR (EA(workBs.take 44, kn.dataAddr) ⋆
        EA(workBs.drop 44, subWork.dataAddr) ⋆ R) m := by
      dsimp only [preR, aeadPre5R, cryptoSA] at hmkn0 ⊢
      by_cases hgt : 44 < workBs.length
      · rw [show b64 44 = (44#64 : B64) from rfl, ← hswA (by omega)] at hmkn0; exact sep_ac hmkn0
      · have hnil : workBs.drop 44 = [] := List.drop_eq_nil_of_le (by omega)
        simp only [hnil, eq_nil_At] at hmkn0 ⊢; exact sep_ac hmkn0
    refine hare_wp_defer ?_; cases isSeed
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hare_wp_let]
      refine hareCopy0_wp 0 32 (dstBs := workBs.take 44) (srcBs := keyBs) (R := cryptoSA p vs ⋆
        EA(out0, vs.1.dataAddr) ⋆ EA(nonceBs, vs.2.2.1.dataAddr) ⋆ EA(aadBs, vs.2.2.2.1.dataAddr)
        ⋆ EA(dataBs, vs.2.2.2.2.1.dataAddr) ⋆ EA(workBs.drop 44, subWork.dataAddr) ⋆ R)
        (by simpa [List.length_take_of_le hw44] using hknv) hkv
        (by rw [List.length_take_of_le hw44]; omega) (by rw [hkeyCond rfl]; omega)
        (by dsimp only [preR, aeadPre5R] at hmkn; sep_ac hmkn) fun mK hmK => ?_
      rw [List.take_zero, List.nil_append, Nat.zero_add,
        List.take_of_length_le (by rw [hkeyCond rfl]; omega)] at hmK
      exact mkAeadAfterKey_wp false isSeal vs kn subWork out0 keyBs nonceBs aadBs dataBs workBs
        (cryptoSA p vs) R mK (keyBs ++ (workBs.take 44).drop 32) (workBs.drop 44) Q A hov hkv hnv
        hav hdv hwv hknv hswv hswnw hknA' (fun h => hswA (by omega)) hnon hwGe hkeyCond
        (by simp [hkeyCond rfl, hw44]) (fun h => absurd h Bool.false_ne_true)
        (by simp [hkeyCond rfl]) rfl (by dsimp only [aeadPre5R]; exact sep_ac hmK) hQok
    · simp only [↓reduceIte]; rw [hare_wp_let]
      have hw44L : (workBs.take 44).length = 44 := List.length_take_of_le hw44
      refine subslice_prefix_wp (preR (EA(workBs.drop 44, subWork.dataAddr) ⋆ R)) 32 rfl2 rfl2
        (bs := workBs.take 44) (by simpa [hw44L] using hknv) (by simpa [hw44L] using hknnw)
        (by simp [hw44L]) (by decide) (by dsimp only [preR, aeadPre5R] at hmkn ⊢; sep_ac hmkn)
        fun knKey hkkv _ hkkA' hmkn' => ?_
      dsimp only [preR, aeadPre5R] at hmkn'; rw [hare_wp_let, wp_tryProp cryptoResPart]
      dsimp only [Frontend.Hare.Expr.Wp, ExprList.Wp, unwindIfNever]
      let Psha : HVal hareCryptoRes → Mem 64 → Prop := fun rv m1 =>
        if 2305843009213693951 < keyBs.length then
          rv = retErrVal errMsgTooLong ∧ preR (EA((workBs.take 44).take 32, knKey.dataAddr) ⋆
            EA((workBs.take 44).drop 32, kn.dataAddr + 32#64) ⋆ EA(workBs.drop 44,
              subWork.dataAddr) ⋆ R) m1
        else
          rv = retOkVal ∧ preR (EA(sha256Digest keyBs, knKey.dataAddr) ⋆
            EA((workBs.take 44).drop 32, kn.dataAddr + 32#64) ⋆
            EA(List.replicate 192 0 ++ workBs.drop 236, subWork.dataAddr) ⋆ R) m1
      have h236 : 236 ≤ workBs.length := by simpa using hwGe
      refine ⟨Psha, A, ⟨(workBs.take 44).take 32, keyBs, workBs.drop 44, cryptoSA p vs ⋆ EA(out0,
        vs.1.dataAddr) ⋆ EA(nonceBs, vs.2.2.1.dataAddr) ⋆ EA(aadBs, vs.2.2.2.1.dataAddr) ⋆
        EA(dataBs, vs.2.2.2.2.1.dataAddr) ⋆ EA((workBs.take 44).drop 32, kn.dataAddr + 32#64) ⋆ R,
          by simpa [List.length_take_of_le (by omega : 32 ≤ (workBs.take 44).length)] using hkkv,
        hkv, hknw, by simpa using hswv, by simpa using hswnw, sep_ac hmkn', fun m1 out' sw' => ?_⟩,
        fun rv m1 hrv => ?_, fun _ _ h => h⟩
      · have hsw192 : ¬ (workBs.drop 44).length < 192 := by simp; omega
        have hkk32L : ((workBs.take 44).take 32).length = 32 := by simp [hw44L]
        have hkk32 : ¬ ((workBs.take 44).take 32).length < 32 := by omega
        by_cases hkBig : 2305843009213693951 < keyBs.length
        · simp only [errOr, hsw192, hkk32, hkBig, ↓reduceIte, Psha]
          exact ⟨trivial, by dsimp only [preR, aeadPre5R]; exact sep_ac hmkn'⟩
        · simp only [errOr, hsw192, hkk32, hkBig, ↓reduceIte, Psha]
          rintro rfl rfl hm1
          rw [List.drop_of_length_le (by omega), List.append_nil, List.drop_drop,
            show 44 + 192 = 236 from rfl] at hm1
          exact ⟨trivial, by dsimp only [preR, aeadPre5R]; exact sep_ac hm1⟩
      · dsimp only [Psha] at hrv; by_cases hkBig : 2305843009213693951 < keyBs.length
        · simp only [hkBig, ↓reduceIte] at hrv; rcases hrv with ⟨rfl, hm1⟩
          dsimp only [cryptoResPart, ErrPartition.split, ErrInject.apply, retErrVal, List.length]
          rw [unwind_one]
          refine hare_wipeKn_at (Rmid := preR R) hwv (by simpa [hw44L] using hknv) hw44L
            (by rw [List.length_drop]) hknA' (fun h => hswA (by omega)) ?_ fun m3 hm3 => ?_
          · have hknSp := split_prefix_At kn.dataAddr (workBs.take 44) (by omega : 32 ≤ (workBs.take
              44).length) (by simp; have := hwv.2.2.1; omega)
            dsimp only [preR, aeadPre5R] at hm1 ⊢
            rw [hknSp, show EA((workBs.take 44).take 32, kn.dataAddr) = EA((workBs.take 44).take 32,
              knKey.dataAddr) from hkkA' ▸ rfl]; exact sep_ac hm1
          · have hQ2 := hQok m3 out0 (List.replicate 44 0 ++ workBs.drop 44)
            simp only [hkBig, ↓reduceIte] at hQ2
            exact hQ2 trivial trivial (by dsimp only [preR, aeadPre5R, aeadFullSlotsR] at hm3 ⊢
                                          exact sep_ac hm3)
        · simp only [hkBig, ↓reduceIte] at hrv; rcases hrv with ⟨rfl, hm1⟩
          dsimp only [cryptoResPart, ErrPartition.split, ValTagged.unwrap]
          let knMid := sha256Digest keyBs ++ (workBs.take 44).drop 32; rw [hkkA'] at hm1
          have hm1' : preR (EA(knMid, kn.dataAddr) ⋆
              EA(List.replicate 192 0 ++ workBs.drop 236, subWork.dataAddr) ⋆ R) m1 := by
            rw [eq_append_At kn.dataAddr (sha256Digest keyBs) ((workBs.take 44).drop 32) (by
              simp [sha256Digest_length]; omega), sha256Digest_length, show b64 32 = 32#64 from rfl]
            dsimp only [preR, aeadPre5R] at hm1 ⊢; exact sep_ac hm1
          dsimp only [preR, aeadPre5R] at hm1'
          exact mkAeadAfterKey_wp true isSeal vs kn subWork out0 keyBs nonceBs aadBs dataBs
            workBs (cryptoSA p vs) R m1 knMid (List.replicate 192 0 ++ workBs.drop 236) Q A hov hkv
            hnv hav hdv hwv hknv hswv hswnw hknA' (fun h => hswA (by omega)) hnon hwGe hkeyCond
            (by simp [knMid, sha256Digest_length, hw44L]) (fun _ => Nat.not_lt.mp hkBig)
            (by simp [knMid, sha256Digest_length]) rfl
            (by dsimp only [aeadPre5R]; exact sep_ac hm1') hQok
  cases isSeed
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine hare_slice_ne_err errInvalidLen _ hkv (by decide) (fun h => by
      simpa [hnon, h, unwind_nil] using hQ) fun hk => doWork (fun _ => hk)
  · simp only [↓reduceIte]; exact doWork (fun h => absurd h Bool.false_ne_true)
local macro "gfmem" : tactic => `(tactic| ((try dsimp only [Tup.zip]); repeat
  (first | exact List.mem_cons_self | refine List.mem_cons_of_mem _ ?_)))
@[expose] public def sha256Exts : List ExtDecl := [sha256CompressDecl]
@[expose] public def chachaExts : List ExtDecl := [poly1305Decl, aeadSealDecl, aeadOpenDecl]
@[expose] public def edExts : List ExtDecl := [edDerivePubkeyDecl, edScalarReduceDecl]
@[expose] public def suiteExts : List ExtDecl :=
  [sha256CompressDecl, poly1305Decl, aeadSealDecl, aeadOpenDecl, edDerivePubkeyDecl,
    edScalarReduceDecl]
public abbrev hsig (t : HareTy) : Frontend.Hare.FnSig := ([t.ptr], hareCryptoRes)
@[expose] public def hareSha256Mod : HareExtModule sha256Exts [hsig sha256ReqTy] where
  build _ _ _ f :=
    .letFn (as := shaCoreSig) "hare_sha256_core" (fun (o, m, w, ()) => sha256CoreExpr f.1 o m w)
      fun sc => .letFn (as := [(sha256ReqTy).ptr]) "hare_sha256" (fun (p, ()) => mkSha256Body true
        sc p) fun hs => .export_ (hs, ())
@[expose] public def hareChaChaMod :
    HareExtModule chachaExts [hsig polyReqTy, hsig cryptoReqTy, hsig cryptoReqTy] where
  build _ _ _ f :=
    .letFn (as := aeadCoreSig) "hare_aead_seal_core" (fun (kn, o, a, d, w, ()) =>
      aeadCoreExpr true f.2.1 kn o a d w) fun acS =>
    .letFn (as := aeadCoreSig) "hare_aead_open_core" (fun (kn, o, a, d, w, ()) =>
      aeadCoreExpr false f.2.2.1 kn o a d w) fun acO =>
    .letFn (as := [(polyReqTy).ptr]) "hare_poly1305" (fun (p, ()) => harePoly1305Body f.1 p)
      fun fp =>
    .letFn (as := [(cryptoReqTy).ptr]) "hare_aead_seal" (fun (p, ()) => mkAeadOrSeedBody none acS
      p) fun fs => .letFn (as := [(cryptoReqTy).ptr]) "hare_aead_open" (fun (p, ()) =>
      mkAeadOrSeedBody none acO p) fun fo => .export_ (fp, fs, fo, ())
@[expose] public def hareEd25519Mod :
    HareExtModule edExts [hsig edReqTy, hsig edReqTy] where
  build _ _ _ f :=
    .letFn (as := [(edReqTy).ptr]) "hare_ed25519_pubkey" (fun (p, ()) => mkEdBytesBody true f.1 p)
      fun pk => .letFn (as := [(edReqTy).ptr]) "hare_ed25519_scalar_reduce" (fun (p, ()) =>
      mkEdBytesBody false f.2.1 p) fun sr => .export_ (pk, sr, ())
@[expose] public def hareCryptoSuiteMod : HareExtModule suiteExts [hsig sha256ReqTy,
    hsig sha256ReqTy, hsig polyReqTy, hsig cryptoReqTy, hsig cryptoReqTy, hsig cryptoReqTy,
    hsig cryptoReqTy, hsig edReqTy, hsig edReqTy] where
  build _ _ _ f :=
    let (fCmp, fPoly, fSeal, fOpen, fPub, fRed, ()) := f
    .letFn (as := shaCoreSig) "hare_sha256_core" (fun (o, m, w, ()) => sha256CoreExpr fCmp o m w)
      fun sc =>
    .letFn (as := aeadCoreSig) "hare_aead_seal_core" (fun (kn, o, a, d, w, ()) =>
      aeadCoreExpr true fSeal kn o a d w) fun acS =>
    .letFn (as := aeadCoreSig) "hare_aead_open_core" (fun (kn, o, a, d, w, ()) =>
      aeadCoreExpr false fOpen kn o a d w) fun acO =>
    .letFn (as := [(sha256ReqTy).ptr]) "hare_sha256" (fun (p, ()) => mkSha256Body true sc p)
      fun s1 => .letFn (as := [(sha256ReqTy).ptr]) "hare_sha256_prefix" (fun (p, ()) =>
      mkSha256Body false sc p) fun s2 => .letFn (as := [(polyReqTy).ptr]) "hare_poly1305"
      (fun (p, ()) => harePoly1305Body fPoly p) fun fp => .letFn (as := [(cryptoReqTy).ptr])
      "hare_aead_seal" (fun (p, ()) => mkAeadOrSeedBody none acS p) fun aS => .letFn
      (as := [(cryptoReqTy).ptr]) "hare_aead_open" (fun (p, ()) => mkAeadOrSeedBody none acO p)
      fun aO => .letFn (as := [(cryptoReqTy).ptr]) "hare_seed_aead_seal" (fun (p, ()) =>
      mkAeadOrSeedBody (some sc) acS p) fun ss => .letFn (as := [(cryptoReqTy).ptr])
      "hare_seed_aead_open" (fun (p, ()) => mkAeadOrSeedBody (some sc) acO p) fun so =>
    .letFn (as := [(edReqTy).ptr]) "hare_ed25519_pubkey" (fun (p, ()) => mkEdBytesBody true fPub p)
      fun pk => .letFn (as := [(edReqTy).ptr]) "hare_ed25519_scalar_reduce" (fun (p, ()) =>
      mkEdBytesBody false fRed p) fun sr => .export_ (s1, s2, fp, aS, aO, ss, so, pk, sr, ())
local macro "wf1" t:term : tactic => `(tactic| refine .letFn _ (fun xs₁ xs₂ => by
  rcases xs₁ with ⟨_, ⟨⟩⟩; rcases xs₂ with ⟨_, ⟨⟩⟩; refine $t ?_ ?_ <;> gfmem) fun _ _ => ?_)
local macro "wf3" t:term : tactic => `(tactic| refine .letFn _ (fun xs₁ xs₂ => by
  rcases xs₁ with ⟨_, _, _, ⟨⟩⟩; rcases xs₂ with ⟨_, _, _, ⟨⟩⟩
  refine $t ?_ ?_ ?_ ?_ <;> gfmem) fun _ _ => ?_)
local macro "wf5" t:term : tactic => `(tactic| refine .letFn _ (fun xs₁ xs₂ => by
  rcases xs₁ with ⟨_, _, _, _, _, ⟨⟩⟩; rcases xs₂ with ⟨_, _, _, _, _, ⟨⟩⟩
  refine $t ?_ ?_ ?_ ?_ ?_ ?_ <;> gfmem) fun _ _ => ?_)
private theorem trC {α : Type} {f g : α → Type} {R : (a : α) → f a → g a → Prop} {a : α}
    {as : List α} {xs : Tup f (a :: as)} {ys : Tup g (a :: as)} (h : R a xs.1 ys.1)
    (hr : TRel R xs.2 ys.2) : TRel R xs ys := TRel.cons h hr
local macro "gfcons" : tactic =>
  `(tactic| (refine .export_ ?_; repeat (first | exact .nil | refine trC (by gfmem) ?_)))
private theorem hareSha256Mod_wf : hareSha256Mod.Wf := by
  intro _ _ _ _ _ _ _ _; wf3 sha256CoreExpr_wf; wf1 (mkSha256Body_wf true); gfcons
private theorem hareChaChaMod_wf : hareChaChaMod.Wf := by
  intro _ _ _ _ _ _ _ _
  wf5 (aeadCoreExpr_wf true); wf5 (aeadCoreExpr_wf false); wf1 harePoly1305Body_wf
  wf1 (mkAeadOrSeedBody_wf none none (Or.inl ⟨rfl, rfl⟩))
  wf1 (mkAeadOrSeedBody_wf none none (Or.inl ⟨rfl, rfl⟩)); gfcons
private theorem hareEd25519Mod_wf : hareEd25519Mod.Wf := by
  intro _ _ _ _ _ _ _ _; wf1 (mkEdBytesBody_wf true); wf1 (mkEdBytesBody_wf false); gfcons
private theorem hareCryptoSuiteMod_wf : hareCryptoSuiteMod.Wf := by
  rintro _ _ _ _ _ _ ⟨_, _, _, _, _, _, ⟨⟩⟩ ⟨_, _, _, _, _, _, ⟨⟩⟩
  wf3 sha256CoreExpr_wf; wf5 (aeadCoreExpr_wf true); wf5 (aeadCoreExpr_wf false)
  wf1 (mkSha256Body_wf true); wf1 (mkSha256Body_wf false); wf1 harePoly1305Body_wf
  wf1 (mkAeadOrSeedBody_wf none none (Or.inl ⟨rfl, rfl⟩))
  wf1 (mkAeadOrSeedBody_wf none none (Or.inl ⟨rfl, rfl⟩))
  wf1 (mkAeadOrSeedBody_wf (some _) (some _) (Or.inr ⟨_, _, rfl, rfl, by gfmem⟩))
  wf1 (mkAeadOrSeedBody_wf (some _) (some _) (Or.inr ⟨_, _, rfl, rfl, by gfmem⟩))
  wf1 (mkEdBytesBody_wf true); wf1 (mkEdBytesBody_wf false); gfcons
@[expose] public def hareSha256Fs : List AnyHareSpec :=
  [⟨"hare_sha256_core", shaCoreSig, hareCryptoRes, sha256CoreSpec⟩,
   ⟨"hare_sha256", [(sha256ReqTy).ptr], hareCryptoRes, sha256SliceSpec true⟩]
@[expose] public def hareChaChaFs : List AnyHareSpec :=
  [⟨"hare_aead_seal_core", aeadCoreSig, hareCryptoRes, aeadCoreSpec true⟩,
   ⟨"hare_aead_open_core", aeadCoreSig, hareCryptoRes, aeadCoreSpec false⟩,
   ⟨"hare_poly1305", [(polyReqTy).ptr], hareCryptoRes, poly1305SliceSpec⟩,
   ⟨"hare_aead_seal", [(cryptoReqTy).ptr], hareCryptoRes, aeadOrSeedSliceSpec false true⟩,
   ⟨"hare_aead_open", [(cryptoReqTy).ptr], hareCryptoRes, aeadOrSeedSliceSpec false false⟩]
@[expose] public def hareEd25519Fs : List AnyHareSpec :=
  [⟨"hare_ed25519_pubkey", [(edReqTy).ptr], hareCryptoRes, edBytesSliceSpec true⟩,
   ⟨"hare_ed25519_scalar_reduce", [(edReqTy).ptr], hareCryptoRes, edBytesSliceSpec false⟩]
@[expose] public def hareCryptoSuiteFs : List AnyHareSpec :=
  [⟨"hare_sha256_core", shaCoreSig, hareCryptoRes, sha256CoreSpec⟩,
   ⟨"hare_aead_seal_core", aeadCoreSig, hareCryptoRes, aeadCoreSpec true⟩,
   ⟨"hare_aead_open_core", aeadCoreSig, hareCryptoRes, aeadCoreSpec false⟩,
   ⟨"hare_sha256", [(sha256ReqTy).ptr], hareCryptoRes, sha256SliceSpec true⟩,
   ⟨"hare_sha256_prefix", [(sha256ReqTy).ptr], hareCryptoRes, sha256SliceSpec false⟩,
   ⟨"hare_poly1305", [(polyReqTy).ptr], hareCryptoRes, poly1305SliceSpec⟩,
   ⟨"hare_aead_seal", [(cryptoReqTy).ptr], hareCryptoRes, aeadOrSeedSliceSpec false true⟩,
   ⟨"hare_aead_open", [(cryptoReqTy).ptr], hareCryptoRes, aeadOrSeedSliceSpec false false⟩,
   ⟨"hare_seed_aead_seal", [(cryptoReqTy).ptr], hareCryptoRes, aeadOrSeedSliceSpec true true⟩,
   ⟨"hare_seed_aead_open", [(cryptoReqTy).ptr], hareCryptoRes, aeadOrSeedSliceSpec true false⟩,
   ⟨"hare_ed25519_pubkey", [(edReqTy).ptr], hareCryptoRes, edBytesSliceSpec true⟩,
   ⟨"hare_ed25519_scalar_reduce", [(edReqTy).ptr], hareCryptoRes, edBytesSliceSpec false⟩]
private theorem hare_trel_id : ∀ {xs : List Frontend.Hare.FnSig}
    (fs : Tup (fun s : Frontend.Hare.FnSig => FnSpec s.1 s.2) xs),
    TRel (fun _ f g => ∀ args m P E, f args m P E → g args m P E) fs fs
  | [], () => .nil
  | _ :: _, (_, fs) => .cons (fun _ _ _ _ h => h) (hare_trel_id fs)
public abbrev hareLinkedSpec {exts outs} (M : HareExtModule exts outs) (fs : List AnyHareSpec)
    (specs : Tup (fun s : Frontend.Hare.FnSig => FnSpec s.1 s.2) outs) : Prop :=
  ModuleOk (Env.linkUnion cryptoCMod cryptoCEnv M.toT (hareExtEnv exts cryptoCEnv fs))
    (cryptoCMod.linkExits M.toT) ∧
  TRel (fun sig spec sym => FnOk (hareExtEnv exts cryptoCEnv fs) sig.1 sig.2 spec sym) specs
    M.exportSyms
public theorem hareSha256Mod_linked_ok :
    hareLinkedSpec hareSha256Mod hareSha256Fs (sha256SliceSpec true, ()) :=
  hareSha256Mod.linkCrypto_ok cryptoCMod cryptoCEnv cryptoCMod_ok hareSha256Fs hareSha256Mod_wf
    (extSpecs := (sha256CompressHSpec, ())) ⟨sha256CompressHSpec_ok, trivial⟩ (by t_kernel_rfl)
    ⟨sha256CoreSpec, rfl, sha256Core_wp, sha256SliceSpec true, rfl, mkSha256_wp true,
      hare_trel_id _⟩ (by decide) (by decide)
public theorem hareChaChaMod_linked_ok :
    hareLinkedSpec hareChaChaMod hareChaChaFs
      (poly1305SliceSpec, aeadOrSeedSliceSpec false true, aeadOrSeedSliceSpec false false, ()) :=
  hareChaChaMod.linkCrypto_ok cryptoCMod cryptoCEnv cryptoCMod_ok hareChaChaFs hareChaChaMod_wf
    (extSpecs := (poly1305HSpec, aeadSealHSpec, aeadOpenHSpec, ()))
    ⟨poly1305HSpec_ok, aeadSealHSpec_ok, aeadOpenHSpec_ok, trivial⟩ (by t_kernel_rfl)
    ⟨aeadCoreSpec true, rfl, aeadCore_wp true, aeadCoreSpec false, rfl, aeadCore_wp false,
      poly1305SliceSpec, rfl, harePoly1305_wp, aeadOrSeedSliceSpec false true, rfl,
      mkAeadOrSeed_wp false true, aeadOrSeedSliceSpec false false, rfl,
      mkAeadOrSeed_wp false false, hare_trel_id _⟩ (by decide) (by decide)
public theorem hareEd25519Mod_linked_ok :
    hareLinkedSpec hareEd25519Mod hareEd25519Fs
      (edBytesSliceSpec true, edBytesSliceSpec false, ()) :=
  hareEd25519Mod.linkCrypto_ok cryptoCMod cryptoCEnv cryptoCMod_ok hareEd25519Fs hareEd25519Mod_wf
    (extSpecs := (edDerivePubkeyHSpec, edScalarReduceHSpec, ()))
    ⟨edDerivePubkeyHSpec_ok, edScalarReduceHSpec_ok, trivial⟩ (by t_kernel_rfl)
    ⟨edBytesSliceSpec true, rfl, mkEdBytes_wp true, edBytesSliceSpec false, rfl, mkEdBytes_wp false,
      hare_trel_id _⟩ (by decide) (by decide)
public theorem hareCryptoSuiteMod_linked_ok :
    hareLinkedSpec hareCryptoSuiteMod hareCryptoSuiteFs
      (sha256SliceSpec true, sha256SliceSpec false, poly1305SliceSpec,
        aeadOrSeedSliceSpec false true, aeadOrSeedSliceSpec false false,
        aeadOrSeedSliceSpec true true, aeadOrSeedSliceSpec true false,
        edBytesSliceSpec true, edBytesSliceSpec false, ()) :=
  hareCryptoSuiteMod.linkCrypto_ok cryptoCMod cryptoCEnv cryptoCMod_ok hareCryptoSuiteFs
    hareCryptoSuiteMod_wf (extSpecs := (sha256CompressHSpec, poly1305HSpec, aeadSealHSpec,
      aeadOpenHSpec, edDerivePubkeyHSpec, edScalarReduceHSpec, ()))
    ⟨sha256CompressHSpec_ok, poly1305HSpec_ok, aeadSealHSpec_ok, aeadOpenHSpec_ok,
      edDerivePubkeyHSpec_ok, edScalarReduceHSpec_ok, trivial⟩ (by t_kernel_rfl)
    ⟨sha256CoreSpec, rfl, sha256Core_wp, aeadCoreSpec true, rfl, aeadCore_wp true,
      aeadCoreSpec false, rfl, aeadCore_wp false, sha256SliceSpec true, rfl, mkSha256_wp true,
      sha256SliceSpec false, rfl, mkSha256_wp false, poly1305SliceSpec, rfl, harePoly1305_wp,
      aeadOrSeedSliceSpec false true, rfl, mkAeadOrSeed_wp false true,
      aeadOrSeedSliceSpec false false, rfl, mkAeadOrSeed_wp false false,
      aeadOrSeedSliceSpec true true, rfl, mkAeadOrSeed_wp true true,
      aeadOrSeedSliceSpec true false, rfl, mkAeadOrSeed_wp true false,
      edBytesSliceSpec true, rfl, mkEdBytes_wp true, edBytesSliceSpec false, rfl,
      mkEdBytes_wp false, hare_trel_id _⟩ (by decide) (by decide)
@[expose] public def hareCryptoSuiteUnit : QbeUnit where
  mod := cryptoCMod.linkExits hareCryptoSuiteMod.toT
  env := Env.linkUnion cryptoCMod cryptoCEnv hareCryptoSuiteMod.toT
    (hareExtEnv suiteExts cryptoCEnv hareCryptoSuiteFs)
  modOk := hareCryptoSuiteMod_linked_ok.1

#assert_std3 hareSha256Mod_linked_ok
#assert_std3 hareChaChaMod_linked_ok
#assert_std3 hareEd25519Mod_linked_ok
#assert_std3 hareCryptoSuiteMod_linked_ok
#assert_std3 hareCryptoSuiteUnit
end LeanQbe.T.Examples.HareCrypto
