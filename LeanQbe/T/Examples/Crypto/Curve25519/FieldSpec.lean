/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.WfLemmas
public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.Native.NatBytes
public import LeanQbe.T.Examples.Crypto.X25519.Program
public import LeanQbe.T.Examples.Crypto.CtKit
public import LeanQbe.T.Examples.FiatCrypto.Kit.LimbMem
public import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.LimbGrind
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.Native.Curve25519Limbs

/-!
# Shared Curve25519 Field Arithmetic Specs, Byte Bridges, & `ObsSem.ct` Proofs

Factors the shared byte-to-`array64` representation bridge, `ObsSem.ct` leakage trace specs,
generic `CtPureStep` / bignum combinator proofs, and the 7 core `fe_*` constant-time contracts
reused by both `LeanQbe.T.Examples.Crypto.X25519` and `LeanQbe.T.Examples.Crypto.Ed25519`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.Curve25519

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.SemExt LeanQbe.T.ProofUtil LeanQbe.T.Native
open LeanQbe.T.Examples.Native.Curve25519Limbs LeanQbe.T.Examples.Bignum
open LeanQbe.T.Examples.Crypto.X25519

/-! ## 1. Byte-to-`array64` Representation Bridge -/

private theorem toBytes_ofInt64_eq (x : Int) :
    Int.toBytes 8 (BitVec.ofInt 64 x).toInt = Int.toBytes 8 x := by
  rw [← Int.toBytes_emod 8, ← Int.toBytes_emod 8 x]
  congr 1
  simp only [Int.take, BitVec.toInt_eq_msb_cond]
  have hpos : (0 : Int) < 2 ^ 64 := Int.pow_pos (by decide)
  have hx : ((BitVec.ofInt 64 x).toNat : Int) = x % (2 ^ 64 : Int) := by
    rw [BitVec.toNat_ofInt]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt hpos))
  rw [hx]
  cases (BitVec.ofInt 64 x).msb
  · simp
  · simp only [↓reduceIte]
    rw [show (2 : Int) ^ 64 = ((2 ^ 64 : Nat) : Int) from rfl, Int.sub_emod_right, Int.emod_emod]

public theorem bytes_to_words64 :
    ∀ (m : Nat) (bs : List UInt8),
      bs.length = 8 * m → ∃ xs : List (BitVec 64), xs.length = m ∧ bytes64 xs = bs
  | 0, bs, hlen => by
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil; exact ⟨[], rfl, rfl⟩
  | m + 1, bs, hlen => by
    have h8 : 8 ≤ bs.length := by omega
    let bs1 := bs.take 8
    let bs2 := bs.drop 8
    have hlen1 : bs1.length = 8 := List.length_take_of_le h8
    have hlen2 : bs2.length = 8 * m := by dsimp only [bs2]; rw [List.length_drop, hlen]; omega
    obtain ⟨xs, hxs, hbx⟩ := bytes_to_words64 m bs2 hlen2
    let w : BitVec 64 := BitVec.ofInt 64 (Int.ofBytes bs1)
    refine ⟨w :: xs, by simp [hxs], ?_⟩
    change Int.toBytes 8 w.toInt ++ bytes64 xs = bs
    rw [hbx, show Int.toBytes 8 w.toInt = bs1 from by
      dsimp only [w]; rw [toBytes_ofInt64_eq]
      have htb := Int.toBytes_ofBytes_all bs1; rwa [hlen1] at htb]
    exact List.take_append_drop 8 bs

private theorem bytesOf_i64_eq_bytes64 (xs : List (BitVec 64)) :
    bytesOf (t := i64) xs = bytes64 xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    change Int.toBytes 8 ((toBits i64 x).setWidth 64).toInt ++ bytesOf (t := i64) rest =
      Int.toBytes 8 x.toInt ++ bytes64 rest
    rw [ih]; rfl

public theorem array64_eq_bytes_pred (p : BitVec 64) (xs : List (BitVec 64))
    (hfit : 8 * xs.length ≤ 2 ^ 64) :
    array64 p xs = Eq ((bytes64 xs).At p) := by
  funext m; apply propext; constructor
  · intro hm
    rw [array64_eq_array] at hm
    exact ((array_eq_bytesOf (t := i64) p xs hfit hm).trans
      (congrArg (·.At p) (bytesOf_i64_eq_bytes64 xs))).symm
  · intro hm; rw [← hm]; exact array64_bytes p xs hfit

public theorem eq_At_to_array64_littleEndian {p : BitVec 64} {bs : List UInt8} (k : Nat)
    (hk : 8 * k ≤ 2 ^ 64) (hlen : bs.length = 8 * k) :
    ∃ xs : List (BitVec 64),
      xs.length = k ∧ limbsVal xs = littleEndian bs ∧ Eq (bs.At p) = array64 p xs := by
  obtain ⟨xs, hxs, hbx⟩ := bytes_to_words64 k bs hlen
  refine ⟨xs, hxs, ?_, ?_⟩
  · rw [← hbx, littleEndian_bytes64]
  · rw [array64_eq_bytes_pred p xs (hxs ▸ hk), hbx]

/-! ## 2. Shared Curve25519 Field Leakage Traces & Contracts -/

@[expose] public section

abbrev load4Leak := FiatCrypto.Kit.load4Leak
abbrev store4Leak := FiatCrypto.Kit.store4Leak

def feSqrBodyLeak : LeakTrace := [.call "fe_reduce5"]
def feSqrCallLeak : LeakTrace := .call "fe_sqr" :: feSqrBodyLeak

def feSqrNBodyLeak : Nat → LeakTrace
  | 0 => []
  | k + 1 =>
    match k with
    | 0 => feSqrCallLeak ++ [.branch false]
    | _ => feSqrCallLeak ++ [.branch true] ++ feSqrNBodyLeak k

def feSqrNCallLeak (n : Nat) : LeakTrace :=
  .call "fe_sqr_n" :: feSqrNBodyLeak n

def feMulPtBodyLeak (pa : BitVec 64) : LeakTrace :=
  load4Leak pa ++ [.call "fe_reduce5"]

def feBinCallLeak (callee : Sym) (tmp : BitVec 64) (bodyLeak : BitVec 64 → LeakTrace) :
    LeakTrace :=
  store4Leak tmp ++ [.call callee] ++ bodyLeak tmp

def callFeMulLeak (tmp : BitVec 64) : LeakTrace :=
  feBinCallLeak "fe_mul_pt" tmp feMulPtBodyLeak

def callFeAddLeak (tmp : BitVec 64) : LeakTrace :=
  feBinCallLeak "fe_add_pt" tmp load4Leak

def callFeSubLeak (tmp : BitVec 64) : LeakTrace :=
  feBinCallLeak "fe_sub_pt" tmp load4Leak

def feInvBodyLeak (tmp : BitVec 64) : LeakTrace :=
  feSqrCallLeak ++ feSqrNCallLeak 2 ++ callFeMulLeak tmp ++ callFeMulLeak tmp ++
  feSqrCallLeak ++ callFeMulLeak tmp ++ feSqrNCallLeak 5 ++ callFeMulLeak tmp ++
  feSqrNCallLeak 10 ++ callFeMulLeak tmp ++ feSqrNCallLeak 20 ++ callFeMulLeak tmp ++
  feSqrNCallLeak 10 ++ callFeMulLeak tmp ++ feSqrNCallLeak 50 ++ callFeMulLeak tmp ++
  feSqrNCallLeak 100 ++ callFeMulLeak tmp ++ feSqrNCallLeak 50 ++ callFeMulLeak tmp ++
  feSqrNCallLeak 5 ++ callFeMulLeak tmp

def feInvCallLeak (tmp : BitVec 64) : LeakTrace :=
  .call "fe_inv" :: feInvBodyLeak tmp

def fePure4CtSpec (leak : LeakTrace) : SpecG LeakTrace [i64, i64, i64, i64] [i64, i64, i64, i64] :=
  fun _ m tr Q _ => ∀ r0 r1 r2 r3, Q (r0, r1, r2, r3, ()) m (tr ++ leak)

def fePure5CtSpec (leak : LeakTrace) :
    SpecG LeakTrace [i64, i64, i64, i64, i64] [i64, i64, i64, i64] :=
  fun _ m tr Q _ => ∀ r0 r1 r2 r3, Q (r0, r1, r2, r3, ()) m (tr ++ leak)

def feSqrNCtSpec : SpecG LeakTrace [i64, i64, i64, i64, i64] [i64, i64, i64, i64] :=
  fun (_, _, _, _, n, ()) m tr Q _ =>
    1 ≤ n.toNat ∧ ∀ r0 r1 r2 r3, Q (r0, r1, r2, r3, ()) m (tr ++ feSqrNBodyLeak n.toNat)

def feReadPtCtSpec (leak : BitVec 64 → LeakTrace) :
    SpecG LeakTrace [i64, i64, i64, i64, i64] [i64, i64, i64, i64] :=
  fun (pa, _, _, _, _, ()) m tr Q _ =>
    ∃ (as : List (BitVec 64)) (R : Mem 64 → Prop),
      as.length = 4 ∧ (array64 pa as ⋆ R) m ∧
      ∀ r0 r1 r2 r3, Q (r0, r1, r2, r3, ()) m (tr ++ leak pa)

def feInvCtSpec : SpecG LeakTrace [i64, i64, i64, i64, i64] [i64, i64, i64, i64] :=
  fun (tmp, _, _, _, _, ()) m tr Q _ =>
    ∃ (tmp0 : List (BitVec 64)) (R : Mem 64 → Prop),
      tmp0.length = 4 ∧ (array64 tmp tmp0 ⋆ R) m ∧
      ∀ (r0 r1 r2 r3 : BitVec 64) (tmp1 : List (BitVec 64)) m',
        tmp1.length = 4 → (array64 tmp tmp1 ⋆ R) m' →
        Q (r0, r1, r2, r3, ()) m' (tr ++ feInvBodyLeak tmp)

/-- Callee contracts required from a `WpEnvG LeakTrace` for Curve25519 field operations. -/
structure FieldCtEnv (Γ : WpEnvG LeakTrace) : Prop where
  reduce5 : ∀ args m tr Q X, fePure5CtSpec [] args m tr Q X →
    Γ.call "fe_reduce5" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m tr Q X
  sqr : ∀ args m tr Q X, fePure4CtSpec feSqrBodyLeak args m tr Q X →
    Γ.call "fe_sqr" [i64, i64, i64, i64] [i64, i64, i64, i64] args m tr Q X
  sqrN : ∀ args m tr Q X, feSqrNCtSpec args m tr Q X →
    Γ.call "fe_sqr_n" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m tr Q X
  mulPt : ∀ args m tr Q X, feReadPtCtSpec feMulPtBodyLeak args m tr Q X →
    Γ.call "fe_mul_pt" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m tr Q X
  addPt : ∀ args m tr Q X, feReadPtCtSpec load4Leak args m tr Q X →
    Γ.call "fe_add_pt" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m tr Q X
  subPt : ∀ args m tr Q X, feReadPtCtSpec load4Leak args m tr Q X →
    Γ.call "fe_sub_pt" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m tr Q X

end

public theorem feSqrNBodyLeak_one : feSqrNBodyLeak 1 = feSqrCallLeak ++ [.branch false] := rfl

public theorem feSqrNBodyLeak_add2 (k : Nat) :
    feSqrNBodyLeak (k + 2) = feSqrCallLeak ++ [.branch true] ++ feSqrNBodyLeak (k + 1) := rfl

/-! ## 3. Shared `ObsSem.ct` Pure Stepping, Load/Store, & Bignum Combinators -/

section CtHelpers
public section

theorem wpGen_ct_umulw {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (a b : Arg Val i64) (k : (BitVec 64 × BitVec 64 × Unit) → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ lo hi, wpGen ObsSem.ct Γ Q X (k (lo, hi, ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.let_ ⟨.umulw 64, (a, b, ())⟩ k) m tr := ⟨rfl, hk _ _⟩

theorem wpGen_ct_addc {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (a b : Arg Val i64) (c : Arg Val .bool)
    (k : (BitVec 64 × Bool × Unit) → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ s cout, wpGen ObsSem.ct Γ Q X (k (s, cout, ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.let_ ⟨.addc 64, (a, b, c, ())⟩ k) m tr := ⟨rfl, hk _ _⟩

theorem wpGen_ct_subb {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (a b : Arg Val i64) (c : Arg Val .bool)
    (k : (BitVec 64 × Bool × Unit) → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ d bout, wpGen ObsSem.ct Γ Q X (k (d, bout, ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.let_ ⟨.subb 64, (a, b, c, ())⟩ k) m tr := ⟨rfl, hk _ _⟩

theorem wpGen_ct_eq {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (a b : Arg Val i64) (k : (Bool × Unit) → Expr Val (ContG LeakTrace) rs)
    (hk : wpGen ObsSem.ct Γ Q X (k (decide (a.val = b.val), ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.let_ ⟨OpCode.eq i64, (a, b, ())⟩ k) m tr := by
  refine ⟨rfl, ?_⟩
  have hev : CmpOp.evalBits CmpOp.eq a.val b.val = decide (a.val = b.val) := by
    by_cases h : a.val = b.val <;> simp [CmpOp.evalBits, h]
  change wpGen ObsSem.ct Γ Q X (k (CmpOp.evalBits CmpOp.eq a.val b.val, ())) m tr
  rwa [hev]

theorem wpGen_ct_ne {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (a b : Arg Val i64) (k : (Bool × Unit) → Expr Val (ContG LeakTrace) rs)
    (hk : wpGen ObsSem.ct Γ Q X (k (decide (a.val ≠ b.val), ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.let_ ⟨OpCode.ne i64, (a, b, ())⟩ k) m tr := by
  refine ⟨rfl, ?_⟩
  have hev : CmpOp.evalBits CmpOp.ne a.val b.val = decide (a.val ≠ b.val) := by
    by_cases h : a.val = b.val <;> simp [CmpOp.evalBits, h]
  change wpGen ObsSem.ct Γ Q X (k (CmpOp.evalBits CmpOp.ne a.val b.val, ())) m tr
  rwa [hev]

class CtPureStep {Γ : WpEnvG LeakTrace} {rs : List Ty}
    (Q : PostG LeakTrace rs) (X : XPostG LeakTrace)
    (e : Expr Val (ContG LeakTrace) rs) (m : Mem 64) (tr : LeakTrace)
    (goal : outParam Prop) : Prop where
  step : goal → wpGen ObsSem.ct Γ Q X e m tr

instance {Γ rs Q X m tr} {a b : Arg Val i64} {k} :
    CtPureStep (Γ := Γ) (rs := rs) Q X (.let_ ⟨.add i64, (a, b, ())⟩ k) m tr
      (wpGen ObsSem.ct Γ Q X (k (a.val + b.val, ())) m tr) := ⟨fun h => ⟨rfl, h⟩⟩

instance {Γ rs Q X m tr} {a b : Arg Val i64} {k} :
    CtPureStep (Γ := Γ) (rs := rs) Q X (.let_ ⟨.sub i64, (a, b, ())⟩ k) m tr
      (wpGen ObsSem.ct Γ Q X (k (a.val - b.val, ())) m tr) := ⟨fun h => ⟨rfl, h⟩⟩

instance {Γ rs Q X m tr} {a b : Arg Val i64} {k} :
    CtPureStep (Γ := Γ) (rs := rs) Q X (.let_ ⟨.mul i64, (a, b, ())⟩ k) m tr
      (wpGen ObsSem.ct Γ Q X (k (a.val * b.val, ())) m tr) := ⟨fun h => ⟨rfl, h⟩⟩

instance {Γ rs Q X m tr} {a b : Arg Val i64} {k} :
    CtPureStep (Γ := Γ) (rs := rs) Q X (.let_ ⟨.and i64, (a, b, ())⟩ k) m tr
      (wpGen ObsSem.ct Γ Q X (k (a.val &&& b.val, ())) m tr) := ⟨fun h => ⟨rfl, h⟩⟩

instance {Γ rs Q X m tr} {a b : Arg Val i64} {k} :
    CtPureStep (Γ := Γ) (rs := rs) Q X (.let_ ⟨.or i64, (a, b, ())⟩ k) m tr
      (wpGen ObsSem.ct Γ Q X (k (a.val ||| b.val, ())) m tr) := ⟨fun h => ⟨rfl, h⟩⟩

instance {Γ rs Q X m tr} {a b : Arg Val i64} {k} :
    CtPureStep (Γ := Γ) (rs := rs) Q X (.let_ ⟨.xor i64, (a, b, ())⟩ k) m tr
      (wpGen ObsSem.ct Γ Q X (k (a.val ^^^ b.val, ())) m tr) := ⟨fun h => ⟨rfl, h⟩⟩

instance {Γ rs Q X m tr} {a : Arg Val i64} {k} :
    CtPureStep (Γ := Γ) (rs := rs) Q X (.let_ ⟨.not i64, (a, ())⟩ k) m tr
      (wpGen ObsSem.ct Γ Q X (k (~~~a.val, ())) m tr) := ⟨fun h => ⟨rfl, h⟩⟩

instance {Γ rs Q X m tr} {a b : Arg Val i64} {k} :
    CtPureStep (Γ := Γ) (rs := rs) Q X (.let_ ⟨.shl i64, (a, b, ())⟩ k) m tr
      (wpGen ObsSem.ct Γ Q X (k (a.val <<< (b.val.toNat % 64), ())) m tr) := ⟨fun h => ⟨rfl, h⟩⟩

instance {Γ rs Q X m tr} {a b : Arg Val i64} {k} :
    CtPureStep (Γ := Γ) (rs := rs) Q X (.let_ ⟨.lshr i64, (a, b, ())⟩ k) m tr
      (wpGen ObsSem.ct Γ Q X (k (a.val >>> (b.val.toNat % 64), ())) m tr) := ⟨fun h => ⟨rfl, h⟩⟩

instance {Γ rs Q X m tr} {c : Arg Val .bool} {a b : Arg Val i64} {k} :
    CtPureStep (Γ := Γ) (rs := rs) Q X (.let_ ⟨.select i64, (c, a, b, ())⟩ k) m tr
      (wpGen ObsSem.ct Γ Q X (k (if c.val then a.val else b.val, ())) m tr) := ⟨fun h => ⟨rfl, h⟩⟩

instance {Γ rs Q X m tr} {a : Arg Val i64} {k} :
    CtPureStep (Γ := Γ) (rs := rs) Q X (.let_ ⟨.copy i64, (a, ())⟩ k) m tr
      (wpGen ObsSem.ct Γ Q X (k (a.val, ())) m tr) := ⟨fun h => ⟨rfl, h⟩⟩

instance {Γ rs Q X m tr} {a b : Arg Val .bool} {k} :
    CtPureStep (Γ := Γ) (rs := rs) Q X (.let_ ⟨.and .bool, (a, b, ())⟩ k) m tr
      (wpGen ObsSem.ct Γ Q X (k (a.val && b.val, ())) m tr) := ⟨fun h => ⟨rfl, h⟩⟩

instance {Γ rs Q X m tr} {a b : Arg Val .bool} {k} :
    CtPureStep (Γ := Γ) (rs := rs) Q X (.let_ ⟨.or .bool, (a, b, ())⟩ k) m tr
      (wpGen ObsSem.ct Γ Q X (k (a.val || b.val, ())) m tr) := ⟨fun h => ⟨rfl, h⟩⟩

instance {Γ rs Q X m tr} {a b : Arg Val .bool} {k} :
    CtPureStep (Γ := Γ) (rs := rs) Q X (.let_ ⟨.xor .bool, (a, b, ())⟩ k) m tr
      (wpGen ObsSem.ct Γ Q X (k (xor a.val b.val, ())) m tr) := ⟨fun h => ⟨rfl, h⟩⟩

instance {Γ rs Q X m tr} {a : Arg Val .bool} {k} :
    CtPureStep (Γ := Γ) (rs := rs) Q X (.let_ ⟨.not .bool, (a, ())⟩ k) m tr
      (wpGen ObsSem.ct Γ Q X (k (!a.val, ())) m tr) := ⟨fun h => ⟨rfl, h⟩⟩

instance {Γ rs Q X m tr} {a b : Arg Val i64} {k} :
    CtPureStep (Γ := Γ) (rs := rs) Q X (.let_ ⟨OpCode.eq i64, (a, b, ())⟩ k) m tr
      (wpGen ObsSem.ct Γ Q X (k (decide (a.val = b.val), ())) m tr) := ⟨wpGen_ct_eq a b k⟩

instance {Γ rs Q X m tr} {a b : Arg Val i64} {k} :
    CtPureStep (Γ := Γ) (rs := rs) Q X (.let_ ⟨OpCode.ne i64, (a, b, ())⟩ k) m tr
      (wpGen ObsSem.ct Γ Q X (k (decide (a.val ≠ b.val), ())) m tr) := ⟨wpGen_ct_ne a b k⟩

instance {Γ rs Q X m tr} {a b : Arg Val i64} {k} :
    CtPureStep (Γ := Γ) (rs := rs) Q X (.let_ ⟨.umulw 64, (a, b, ())⟩ k) m tr
      (∀ lo hi, wpGen ObsSem.ct Γ Q X (k (lo, hi, ())) m tr) := ⟨wpGen_ct_umulw a b k⟩

instance {Γ rs Q X m tr} {a b : Arg Val i64} {c : Arg Val .bool} {k} :
    CtPureStep (Γ := Γ) (rs := rs) Q X (.let_ ⟨.addc 64, (a, b, c, ())⟩ k) m tr
      (∀ s cout, wpGen ObsSem.ct Γ Q X (k (s, cout, ())) m tr) := ⟨wpGen_ct_addc a b c k⟩

instance {Γ rs Q X m tr} {a b : Arg Val i64} {c : Arg Val .bool} {k} :
    CtPureStep (Γ := Γ) (rs := rs) Q X (.let_ ⟨.subb 64, (a, b, c, ())⟩ k) m tr
      (∀ d bout, wpGen ObsSem.ct Γ Q X (k (d, bout, ())) m tr) := ⟨wpGen_ct_subb a b c k⟩

theorem wpGen_ct_add_off {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    {x : BitVec 64} (c : BitVec 64) {k : (BitVec 64 × Unit) → Expr Val (ContG LeakTrace) rs}
    (hk : wpGen ObsSem.ct Γ Q X (k (x + c, ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.let_ ⟨.add i64, (Arg.var x, Arg.imm c, ())⟩ k) m tr :=
  ⟨rfl, hk⟩

theorem wpGen_ct_jnz {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (c : Arg Val .bool) (t e : Expr Val (ContG LeakTrace) rs)
    (ht : c.val = true → wpGen ObsSem.ct Γ Q X t m (tr ++ [.branch true]))
    (he : c.val = false → wpGen ObsSem.ct Γ Q X e m (tr ++ [.branch false])) :
    wpGen ObsSem.ct Γ Q X (.jnz c t e) m tr := by
  dsimp only [wpGen]
  cases hc : c.val
  · exact ⟨fun h => absurd h Bool.false_ne_true, fun _ => he hc⟩
  · exact ⟨fun _ => ht hc, fun h => Bool.noConfusion h⟩

theorem load4K_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    {p : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs}
    (hxs : xs.length = 4) (hm : (array64 p xs ⋆ R) m)
    (hk : ∀ x0 x1 x2 x3, wpGen ObsSem.ct Γ Q X (k x0 x1 x2 x3) m (tr ++ load4Leak p)) :
    wpGen ObsSem.ct Γ Q X (load4K p k) m tr := by
  obtain ⟨x0, x1, x2, x3, rfl⟩ := LimbGrind.list4_bv_eq hxs
  exact FiatCrypto.Kit.load4K_ct hm (hk x0 x1 x2 x3)

theorem select4K_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (c : Bool) (x0 x1 x2 x3 y0 y1 y2 y3 : BitVec 64) {k}
    (hk : ∀ r0 r1 r2 r3, wpGen ObsSem.ct Γ Q X (k r0 r1 r2 r3) m tr) :
    wpGen ObsSem.ct Γ Q X (select4K c x0 x1 x2 x3 y0 y1 y2 y3 k) m tr := by
  unfold select4K; repeat refine CtPureStep.step ?_
  exact hk _ _ _ _

theorem condSubPK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (x0 x1 x2 x3 : BitVec 64) {k}
    (hk : ∀ r0 r1 r2 r3, wpGen ObsSem.ct Γ Q X (k r0 r1 r2 r3) m tr) :
    wpGen ObsSem.ct Γ Q X (condSubPK x0 x1 x2 x3 k) m tr := by
  unfold condSubPK; repeat (first | refine CtPureStep.step ?_ | intro)
  exact select4K_ct _ _ _ _ _ _ _ _ _ hk

theorem canon256K_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (x0 x1 x2 x3 : BitVec 64) {k}
    (hk : ∀ r0 r1 r2 r3, wpGen ObsSem.ct Γ Q X (k r0 r1 r2 r3) m tr) :
    wpGen ObsSem.ct Γ Q X (canon256K x0 x1 x2 x3 k) m tr :=
  condSubPK_ct x0 x1 x2 x3 fun y0 y1 y2 y3 => condSubPK_ct y0 y1 y2 y3 hk

theorem add4K_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) {k}
    (hk : ∀ s0 s1 s2 s3 c3, wpGen ObsSem.ct Γ Q X (k s0 s1 s2 s3 c3) m tr) :
    wpGen ObsSem.ct Γ Q X (add4K a0 a1 a2 a3 b0 b1 b2 b3 k) m tr := by
  unfold add4K; repeat (first | refine CtPureStep.step ?_ | intro)
  exact hk _ _ _ _ _

theorem sub4K_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) {k}
    (hk : ∀ d0 d1 d2 d3 w3, wpGen ObsSem.ct Γ Q X (k d0 d1 d2 d3 w3) m tr) :
    wpGen ObsSem.ct Γ Q X (sub4K a0 a1 a2 a3 b0 b1 b2 b3 k) m tr := by
  unfold sub4K; repeat (first | refine CtPureStep.step ?_ | intro)
  exact hk _ _ _ _ _

theorem addImm4K_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (d0 d1 d2 d3 q0 q1 q2 q3 : BitVec 64) {k}
    (hk : ∀ s0 s1 s2 s3 c3, wpGen ObsSem.ct Γ Q X (k s0 s1 s2 s3 c3) m tr) :
    wpGen ObsSem.ct Γ Q X (addImm4K d0 d1 d2 d3 q0 q1 q2 q3 k) m tr := by
  unfold addImm4K; repeat (first | refine CtPureStep.step ?_ | intro)
  exact hk _ _ _ _ _

theorem mulRow0K_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (a0 a1 a2 a3 b0 : BitVec 64) {k}
    (hk : ∀ r0 r1 r2 r3 r4, wpGen ObsSem.ct Γ Q X (k r0 r1 r2 r3 r4) m tr) :
    wpGen ObsSem.ct Γ Q X (mulRow0K a0 a1 a2 a3 b0 k) m tr := by
  unfold mulRow0K; repeat (first | refine CtPureStep.step ?_ | intro)
  exact hk _ _ _ _ _

theorem mulRowAccK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (a0 a1 a2 a3 bj acc0 acc1 acc2 acc3 : BitVec 64) {k}
    (hk : ∀ o0 o1 o2 o3 o4, wpGen ObsSem.ct Γ Q X (k o0 o1 o2 o3 o4) m tr) :
    wpGen ObsSem.ct Γ Q X (mulRowAccK a0 a1 a2 a3 bj acc0 acc1 acc2 acc3 k) m tr := by
  unfold mulRowAccK; repeat (first | refine CtPureStep.step ?_ | intro)
  exact hk _ _ _ _ _

theorem sqr4x4RegK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (a0 a1 a2 a3 : BitVec 64) {k}
    (hk : ∀ r0 r1 r2 r3 r4 r5 r6 r7, wpGen ObsSem.ct Γ Q X (k r0 r1 r2 r3 r4 r5 r6 r7) m tr) :
    wpGen ObsSem.ct Γ Q X (sqr4x4RegK a0 a1 a2 a3 k) m tr := by
  unfold sqr4x4RegK; repeat (first | refine CtPureStep.step ?_ | intro)
  exact hk _ _ _ _ _ _ _ _

theorem mul4x4RegK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) {k}
    (hk : ∀ r0 r1 r2 r3 r4 r5 r6 r7, wpGen ObsSem.ct Γ Q X (k r0 r1 r2 r3 r4 r5 r6 r7) m tr) :
    wpGen ObsSem.ct Γ Q X (mul4x4RegK a0 a1 a2 a3 b0 b1 b2 b3 k) m tr := by
  unfold mul4x4RegK
  exact mulRow0K_ct a0 a1 a2 a3 b0 fun _ _ _ _ _ =>
    mulRowAccK_ct _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ =>
    mulRowAccK_ct _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ =>
    mulRowAccK_ct _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ => hk _ _ _ _ _ _ _ _

theorem clampScalar4K_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (s0 s1 s2 s3 : BitVec 64) {k}
    (hk : ∀ k0 k1 k2 k3, wpGen ObsSem.ct Γ Q X (k k0 k1 k2 k3) m tr) :
    wpGen ObsSem.ct Γ Q X (clampScalar4K s0 s1 s2 s3 k) m tr := by
  unfold clampScalar4K; repeat refine CtPureStep.step ?_
  exact hk _ _ _ _

theorem extractBit4K_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (k0 k1 k2 k3 bitIdx : BitVec 64) {k}
    (hk : ∀ kt, wpGen ObsSem.ct Γ Q X (k kt) m tr) :
    wpGen ObsSem.ct Γ Q X (extractBit4K k0 k1 k2 k3 bitIdx k) m tr := by
  unfold extractBit4K; repeat refine CtPureStep.step ?_
  exact hk _

theorem decodeU4K_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (u0 u1 u2 u3 : BitVec 64) {k}
    (hk : ∀ x0 x1 x2 x3, wpGen ObsSem.ct Γ Q X (k x0 x1 x2 x3) m tr) :
    wpGen ObsSem.ct Γ Q X (decodeU4K u0 u1 u2 u3 k) m tr := by
  unfold decodeU4K; refine CtPureStep.step ?_; exact condSubPK_ct _ _ _ _ hk

theorem ct_countdown_jnz {Ptrue Pfalse : LeakTrace → Prop} {tr : LeakTrace} {k : Nat}
    (hk1 : 1 ≤ k) (hk64 : k < 2 ^ 64)
    (hDone : k = 1 → Pfalse (tr ++ [.branch false]))
    (hCont : ∀ k', k = k' + 2 → Ptrue (tr ++ [.branch true])) :
    let cond := decide (¬ BitVec.ofNat 64 k - (1 : BitVec 64) = (0 : BitVec 64))
    ObsSem.ct.onJnz cond tr fun tr' => (cond = true → Ptrue tr') ∧ (cond = false → Pfalse tr') := by
  dsimp only
  have hsub : BitVec.ofNat 64 k - (1 : BitVec 64) = BitVec.ofNat 64 (k - 1) := by
    cases k with
    | zero => omega
    | succ k' => rw [Nat.succ_sub_one, BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
  rw [hsub]
  by_cases hk1_eq : k = 1
  · subst hk1_eq
    have hf : decide (¬ BitVec.ofNat 64 (1 - 1) = (0 : BitVec 64)) = false := by decide
    rw [hf]; exact ⟨fun h => absurd h Bool.false_ne_true, fun _ => hDone rfl⟩
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    have ht : decide (¬ BitVec.ofNat 64 (k' + 1) = (0 : BitVec 64)) = true := by
      rw [decide_eq_true_eq]; intro heq; have h := congrArg BitVec.toNat heq
      simp [Nat.mod_eq_of_lt (by omega : k' + 1 < 2 ^ 64)] at h
    rw [show k' + 2 - 1 = k' + 1 by omega, ht]
    exact ⟨fun _ => hCont k' rfl, fun h => Bool.noConfusion h⟩

class PosBv64 (n : BitVec 64) : Prop where
  pos : 1 ≤ n.toNat

instance : PosBv64 2 := ⟨by decide⟩
instance : PosBv64 5 := ⟨by decide⟩
instance : PosBv64 10 := ⟨by decide⟩
instance : PosBv64 20 := ⟨by decide⟩
instance : PosBv64 50 := ⟨by decide⟩
instance : PosBv64 100 := ⟨by decide⟩

/-! ## 4. Generic Call Helpers & Core `fe_*` Constant-Time Proofs -/

theorem callPure4_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (callee : Sym) (bodyLeak : LeakTrace)
    (hEnv : ∀ args m tr Q X, fePure4CtSpec bodyLeak args m tr Q X →
      Γ.call callee [i64, i64, i64, i64] [i64, i64, i64, i64] args m tr Q X)
    (a0 a1 a2 a3 : BitVec 64)
    (k : (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × Unit) → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ r0 r1 r2 r3,
      wpGen ObsSem.ct Γ Q X (k (r0, r1, r2, r3, ())) m (tr ++ (.call callee :: bodyLeak))) :
    wpGen ObsSem.ct Γ Q X
      (.call callee (as := [i64, i64, i64, i64]) (bs := [i64, i64, i64, i64])
        (Arg.var a0, Arg.var a1, Arg.var a2, Arg.var a3, ()) k) m tr := by
  dsimp only [wpGen, vals, Arg.val]
  let P : PostG LeakTrace [i64, i64, i64, i64] := fun _ m' tr' =>
    m' = m ∧ tr' = (tr ++ [.call callee]) ++ bodyLeak
  exact ⟨P, fun _ _ _ _ _ => False,
    hEnv (a0, a1, a2, a3, ()) m (tr ++ [.call callee]) P _ (fun _ _ _ _ => ⟨rfl, rfl⟩),
    fun ⟨r0, r1, r2, r3, ⟨⟩⟩ _ _ hP => by
      rw [hP.1, hP.2, List.append_assoc]; exact hk r0 r1 r2 r3,
    fun _ _ _ _ _ hx => nomatch hx⟩

theorem callPure5_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (callee : Sym)
    (hEnv : ∀ args m tr Q X, fePure5CtSpec [] args m tr Q X →
      Γ.call callee [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m tr Q X)
    (x0 x1 x2 x3 x4 : BitVec 64)
    (k : (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × Unit) → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ r0 r1 r2 r3,
      wpGen ObsSem.ct Γ Q X (k (r0, r1, r2, r3, ())) m (tr ++ [.call callee])) :
    wpGen ObsSem.ct Γ Q X
      (.call callee (as := [i64, i64, i64, i64, i64]) (bs := [i64, i64, i64, i64])
        (Arg.var x0, Arg.var x1, Arg.var x2, Arg.var x3, Arg.var x4, ()) k) m tr := by
  dsimp only [wpGen, vals, Arg.val]
  let P : PostG LeakTrace [i64, i64, i64, i64] := fun _ m' tr' =>
    m' = m ∧ tr' = (tr ++ [.call callee]) ++ []
  exact ⟨P, fun _ _ _ _ _ => False,
    hEnv (x0, x1, x2, x3, x4, ()) m (tr ++ [.call callee]) P _ (fun _ _ _ _ => ⟨rfl, rfl⟩),
    fun ⟨r0, r1, r2, r3, ⟨⟩⟩ _ _ hP => by
      rw [hP.1, hP.2, List.append_nil]; exact hk r0 r1 r2 r3,
    fun _ _ _ _ _ hx => nomatch hx⟩

theorem callReduce512K_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (hRed5 : ∀ args m tr Q X, fePure5CtSpec [] args m tr Q X →
      Γ.call "fe_reduce5" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m tr Q X)
    (r0 r1 r2 r3 r4 r5 r6 r7 : BitVec 64) {k}
    (hk : ∀ z0 z1 z2 z3,
      wpGen ObsSem.ct Γ Q X (k z0 z1 z2 z3) m (tr ++ [.call "fe_reduce5"])) :
    wpGen ObsSem.ct Γ Q X (callReduce512K r0 r1 r2 r3 r4 r5 r6 r7 k) m tr := by
  unfold callReduce512K; refine CtPureStep.step ?_
  exact mulRowAccK_ct r4 r5 r6 r7 _ r0 r1 r2 r3 fun u0 u1 u2 u3 u4 =>
    callPure5_ct "fe_reduce5" hRed5 u0 u1 u2 u3 u4 _ hk

theorem callFeBinPtK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (callee : Sym) (bodyLeak : BitVec 64 → LeakTrace)
    (hEnv : ∀ args m tr Q X, feReadPtCtSpec bodyLeak args m tr Q X →
      Γ.call callee [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m tr Q X)
    {tmp : BitVec 64} {tmp0 : List (BitVec 64)} {R : Mem 64 → Prop}
    (htmp0 : tmp0.length = 4) (hm : (array64 tmp tmp0 ⋆ R) m)
    (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ r0 r1 r2 r3 m', (array64 tmp [a0, a1, a2, a3] ⋆ R) m' →
      wpGen ObsSem.ct Γ Q X (k r0 r1 r2 r3) m' (tr ++ feBinCallLeak callee tmp bodyLeak)) :
    wpGen ObsSem.ct Γ Q X (callFeBinPtK callee tmp a0 a1 a2 a3 b0 b1 b2 b3 k) m tr := by
  unfold callFeBinPtK
  refine FiatCrypto.Kit.store4K_ct htmp0 hm fun m' hm' => ?_
  dsimp only [wpGen, vals, Arg.val]
  let P : PostG LeakTrace [i64, i64, i64, i64] := fun _ m'' tr' =>
    m'' = m' ∧ tr' = ((tr ++ store4Leak tmp) ++ [.call callee]) ++ bodyLeak tmp
  exact ⟨P, fun _ _ _ _ _ => False,
    hEnv (tmp, b0, b1, b2, b3, ()) m' _ P _ ⟨[a0, a1, a2, a3], R, rfl, hm',
      fun _ _ _ _ => ⟨rfl, rfl⟩⟩,
    fun ⟨r0, r1, r2, r3, ⟨⟩⟩ _ _ hP => by
      rw [hP.1, hP.2]
      have h := hk r0 r1 r2 r3 m' hm'
      dsimp only [feBinCallLeak] at h
      simpa only [List.append_assoc] using h,
    fun _ _ _ _ _ hx => nomatch hx⟩

theorem callFeSqrN_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (hSqrN : ∀ args m tr Q X, feSqrNCtSpec args m tr Q X →
      Γ.call "fe_sqr_n" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m tr Q X)
    (a0 a1 a2 a3 n : BitVec 64) (hn : 1 ≤ n.toNat)
    (k : (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × Unit) → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ r0 r1 r2 r3,
      wpGen ObsSem.ct Γ Q X (k (r0, r1, r2, r3, ())) m (tr ++ feSqrNCallLeak n.toNat)) :
    wpGen ObsSem.ct Γ Q X
      (.call "fe_sqr_n" (as := [i64, i64, i64, i64, i64]) (bs := [i64, i64, i64, i64])
        (Arg.var a0, Arg.var a1, Arg.var a2, Arg.var a3, Arg.imm n, ()) k) m tr := by
  dsimp only [wpGen, vals, Arg.val]
  let P : PostG LeakTrace [i64, i64, i64, i64] := fun _ m' tr' =>
    m' = m ∧ tr' = (tr ++ [.call "fe_sqr_n"]) ++ feSqrNBodyLeak n.toNat
  exact ⟨P, fun _ _ _ _ _ => False,
    hSqrN _ _ _ _ _ ⟨hn, fun _ _ _ _ => ⟨rfl, rfl⟩⟩,
    fun ⟨r0, r1, r2, r3, ⟨⟩⟩ _ _ hP => by
      rw [hP.1, hP.2]
      simpa only [feSqrNCallLeak, List.append_assoc, List.cons_append, List.nil_append]
        using hk r0 r1 r2 r3,
    fun _ _ _ _ _ hx => nomatch hx⟩

theorem callFeTmp4_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (callee : Sym) (bodyLeak : BitVec 64 → LeakTrace)
    {tmp : BitVec 64} {R : Mem 64 → Prop} (z0 z1 z2 z3 : BitVec 64)
    (hEnv : Γ.call callee [i64, i64, i64, i64, i64] [i64, i64, i64, i64]
      (tmp, z0, z1, z2, z3, ()) m (tr ++ [.call callee])
      (fun _ m' tr' => (∃ tmp1 : List (BitVec 64), tmp1.length = 4 ∧ (array64 tmp tmp1 ⋆ R) m')
        ∧ tr' = (tr ++ [.call callee]) ++ bodyLeak tmp) (fun _ _ _ _ _ => False))
    (k : (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × Unit) → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ (r0 r1 r2 r3 : BitVec 64) (tmp1 : List (BitVec 64)) m',
      tmp1.length = 4 → (array64 tmp tmp1 ⋆ R) m' →
      wpGen ObsSem.ct Γ Q X (k (r0, r1, r2, r3, ())) m' (tr ++ (.call callee :: bodyLeak tmp))) :
    wpGen ObsSem.ct Γ Q X
      (.call callee (as := [i64, i64, i64, i64, i64]) (bs := [i64, i64, i64, i64])
        (Arg.var tmp, Arg.var z0, Arg.var z1, Arg.var z2, Arg.var z3, ()) k) m tr := by
  dsimp only [wpGen, vals, Arg.val]
  exact ⟨_, fun _ _ _ _ _ => False, hEnv,
    fun ⟨r0, r1, r2, r3, ⟨⟩⟩ m' _ ⟨⟨tmp1, hl, hm'⟩, htr⟩ => by
      rw [htr, List.append_assoc, List.singleton_append]
      exact hk r0 r1 r2 r3 tmp1 m' hl hm',
    fun _ _ _ _ _ hx => nomatch hx⟩

theorem callFeInv_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (hInv : ∀ args m tr Q X, feInvCtSpec args m tr Q X →
      Γ.call "fe_inv" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m tr Q X)
    {tmp : BitVec 64} {tmp0 : List (BitVec 64)} {R : Mem 64 → Prop}
    (htmp0 : tmp0.length = 4) (hm : (array64 tmp tmp0 ⋆ R) m)
    (z0 z1 z2 z3 : BitVec 64)
    (k : (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × Unit) → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ (r0 r1 r2 r3 : BitVec 64) (tmp1 : List (BitVec 64)) m',
      tmp1.length = 4 → (array64 tmp tmp1 ⋆ R) m' →
      wpGen ObsSem.ct Γ Q X (k (r0, r1, r2, r3, ())) m' (tr ++ feInvCallLeak tmp)) :
    wpGen ObsSem.ct Γ Q X
      (.call "fe_inv" (as := [i64, i64, i64, i64, i64]) (bs := [i64, i64, i64, i64])
        (Arg.var tmp, Arg.var z0, Arg.var z1, Arg.var z2, Arg.var z3, ()) k) m tr :=
  callFeTmp4_ct "fe_inv" feInvBodyLeak z0 z1 z2 z3
    (hInv _ _ _ _ _ ⟨tmp0, R, htmp0, hm, fun _ _ _ _ tmp1 _m' hl hm' => ⟨⟨tmp1, hl, hm'⟩, rfl⟩⟩)
    k hk

theorem feReduce5_ct_gen (Γ : WpEnvG LeakTrace) :
    ∀ args m tr Q X, fePure5CtSpec [] args m tr Q X →
      feReduce5Prog.wpGen ObsSem.ct Γ args m tr Q X := by
  rintro ⟨u0, u1, u2, u3, u4, ⟨⟩⟩ m tr Q X hQ
  dsimp only [Func.wpGen, feReduce5Prog]
  refine CtPureStep.step (CtPureStep.step ?_)
  refine add4K_ct u0 u1 u2 u3 _ _ _ _ fun v0 v1 v2 v3 _ => CtPureStep.step ?_
  refine add4K_ct v0 v1 v2 v3 _ _ _ _ fun w0 w1 w2 w3 _ =>
    canon256K_ct w0 w1 w2 w3 fun r0 r1 r2 r3 => by
      dsimp only [wpGen, vals, Arg.val]; simpa using hQ r0 r1 r2 r3

theorem feSqr_ct_gen {Γ : WpEnvG LeakTrace}
    (hRed5 : ∀ args m tr Q X, fePure5CtSpec [] args m tr Q X →
      Γ.call "fe_reduce5" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m tr Q X) :
    ∀ args m tr Q X, fePure4CtSpec feSqrBodyLeak args m tr Q X →
      feSqrProg.wpGen ObsSem.ct Γ args m tr Q X := by
  rintro ⟨a0, a1, a2, a3, ⟨⟩⟩ m tr Q X hQ
  dsimp only [Func.wpGen, feSqrProg]
  exact sqr4x4RegK_ct a0 a1 a2 a3 fun p0 p1 p2 p3 p4 p5 p6 p7 =>
    callReduce512K_ct hRed5 p0 p1 p2 p3 p4 p5 p6 p7 fun r0 r1 r2 r3 => hQ r0 r1 r2 r3

theorem feSqrN_ct_gen {Γ : WpEnvG LeakTrace}
    (hSqr : ∀ args m tr Q X, fePure4CtSpec feSqrBodyLeak args m tr Q X →
      Γ.call "fe_sqr" [i64, i64, i64, i64] [i64, i64, i64, i64] args m tr Q X) :
    ∀ args m tr Q X, feSqrNCtSpec args m tr Q X →
      feSqrNProg.wpGen ObsSem.ct Γ args m tr Q X := by
  rintro ⟨a0, a1, a2, a3, n, ⟨⟩⟩ m tr₀ Q X hspec
  dsimp only [feSqrNCtSpec] at hspec; rcases hspec with ⟨hn1, hQ⟩
  dsimp only [Func.wpGen, feSqrNProg]
  let targetTr := tr₀ ++ feSqrNBodyLeak n.toNat
  refine CtKit.wpGen_ct_loop_break_group (fun _ m' tr' => m' = m ∧ tr' = targetTr)
    (fun k (_, _, _, _, cnt, ()) m' tr' =>
      m' = m ∧ 1 ≤ k ∧ k < 2 ^ 64 ∧ cnt = BitVec.ofNat 64 k ∧ tr' ++ feSqrNBodyLeak k = targetTr)
    ?_ ?_ ?_
  · intro _ ⟨r0, r1, r2, r3, ⟨⟩⟩ m' tr' ⟨hm', htr'⟩
    subst hm' htr'; dsimp only [Blocks.get_here, wpGen, vals, Arg.val]; exact hQ r0 r1 r2 r3
  · intro B L k ⟨x0, x1, x2, x3, cnt, ⟨⟩⟩ m' tr' hB hL ⟨hm', hk1, hk64, hcnt, htr⟩
    subst hcnt; dsimp only [Blocks.get_here]
    refine callPure4_ct "fe_sqr" feSqrBodyLeak hSqr x0 x1 x2 x3 _ fun y0 y1 y2 y3 => ?_
    refine CtPureStep.step (CtPureStep.step ?_); dsimp only [wpGen, Arg.val]
    refine ct_countdown_jnz hk1 hk64 (fun hk => ?_) (fun k' hk => ?_)
    · subst hk; dsimp only [wpGen, vals, Arg.val]
      refine hB _ m' _ ⟨hm', ?_⟩
      dsimp only [feSqrNBodyLeak] at htr
      simpa only [feSqrCallLeak, List.append_assoc, List.cons_append] using htr
    · subst hk; dsimp only [wpGen, vals, Arg.val]
      refine hL (k' + 1) _ m' _ (by omega) ⟨hm', by omega, by omega,
        by rw [show BitVec.ofNat 64 (k' + 2) - 1 = BitVec.ofNat 64 (k' + 1) by
          rw [show k' + 2 = k' + 1 + 1 by omega, BitVec.ofNat_add]
          exact BitVec.add_sub_cancel _ _],
        ?_⟩
      rw [feSqrNBodyLeak_add2] at htr
      simpa only [feSqrCallLeak, List.append_assoc, List.cons_append] using htr
  · intro _ L _ hL; dsimp only [wpGen, vals, Arg.val]
    exact hL n.toNat _ m tr₀ ⟨rfl, hn1, n.isLt, (BitVec.eq_of_toNat_eq (by simp)).symm, rfl⟩

theorem feMulPt_ct_gen {Γ : WpEnvG LeakTrace}
    (hRed5 : ∀ args m tr Q X, fePure5CtSpec [] args m tr Q X →
      Γ.call "fe_reduce5" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m tr Q X) :
    ∀ args m tr Q X, feReadPtCtSpec feMulPtBodyLeak args m tr Q X →
      feMulPtProg.wpGen ObsSem.ct Γ args m tr Q X := by
  rintro ⟨pa, b0, b1, b2, b3, ⟨⟩⟩ m tr Q X hspec
  dsimp only [feReadPtCtSpec] at hspec; rcases hspec with ⟨as, R, has, hm, hQ⟩
  dsimp only [Func.wpGen, feMulPtProg]
  exact load4K_ct has hm fun a0 a1 a2 a3 => mul4x4RegK_ct a0 a1 a2 a3 b0 b1 b2 b3
    fun r0 r1 r2 r3 r4 r5 r6 r7 => callReduce512K_ct hRed5 r0 r1 r2 r3 r4 r5 r6 r7
      fun z0 z1 z2 z3 => by
        dsimp only [wpGen, vals, Arg.val]
        have h := hQ z0 z1 z2 z3; dsimp only [feMulPtBodyLeak] at h
        simpa only [List.append_assoc] using h

theorem feAddPt_ct_gen (Γ : WpEnvG LeakTrace) :
    ∀ args m tr Q X, feReadPtCtSpec load4Leak args m tr Q X →
      feAddPtProg.wpGen ObsSem.ct Γ args m tr Q X := by
  rintro ⟨pa, b0, b1, b2, b3, ⟨⟩⟩ m tr Q X hspec
  dsimp only [feReadPtCtSpec] at hspec; rcases hspec with ⟨as, R, has, hm, hQ⟩
  dsimp only [Func.wpGen, feAddPtProg]
  exact load4K_ct has hm fun a0 a1 a2 a3 => add4K_ct a0 a1 a2 a3 b0 b1 b2 b3 fun s0 s1 s2 s3 _ =>
    condSubPK_ct s0 s1 s2 s3 fun r0 r1 r2 r3 => hQ r0 r1 r2 r3

theorem feSubPt_ct_gen (Γ : WpEnvG LeakTrace) :
    ∀ args m tr Q X, feReadPtCtSpec load4Leak args m tr Q X →
      feSubPtProg.wpGen ObsSem.ct Γ args m tr Q X := by
  rintro ⟨pa, b0, b1, b2, b3, ⟨⟩⟩ m tr Q X hspec
  dsimp only [feReadPtCtSpec] at hspec; rcases hspec with ⟨as, R, has, hm, hQ⟩
  dsimp only [Func.wpGen, feSubPtProg]
  exact load4K_ct has hm fun a0 a1 a2 a3 => sub4K_ct a0 a1 a2 a3 b0 b1 b2 b3 fun d0 d1 d2 d3 w3 =>
    addImm4K_ct d0 d1 d2 d3 p0 p1 p2 p3 fun s0 s1 s2 s3 _ =>
    select4K_ct w3 s0 s1 s2 s3 d0 d1 d2 d3 fun r0 r1 r2 r3 => hQ r0 r1 r2 r3

theorem feInv_ct_gen {Γ : WpEnvG LeakTrace} (hEnv : FieldCtEnv Γ) :
    ∀ args m tr Q X, feInvCtSpec args m tr Q X →
      feInvProg.wpGen ObsSem.ct Γ args m tr Q X := by
  rintro ⟨tmp, z0, z1, z2, z3, ⟨⟩⟩ m tr Q X hspec
  dsimp only [feInvCtSpec] at hspec; rcases hspec with ⟨tmp0, R, htmp0, hm, hQ⟩
  dsimp only [Func.wpGen, feInvProg]; unfold callFeMulK
  refine callPure4_ct "fe_sqr" feSqrBodyLeak hEnv.sqr _ _ _ _ _ fun _ _ _ _ => ?_
  refine callFeSqrN_ct hEnv.sqrN _ _ _ _ _ (by decide) _ fun _ _ _ _ => ?_
  refine callFeBinPtK_ct "fe_mul_pt" feMulPtBodyLeak hEnv.mulPt htmp0 hm
    _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ _ => ?_
  repeat (first
    | refine callFeBinPtK_ct "fe_mul_pt" feMulPtBodyLeak hEnv.mulPt rfl (by assumption)
        _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ _ => ?_
    | refine callPure4_ct "fe_sqr" feSqrBodyLeak hEnv.sqr _ _ _ _ _ fun _ _ _ _ => ?_
    | refine callFeSqrN_ct hEnv.sqrN _ _ _ _ _ (by decide) _ fun _ _ _ _ => ?_
    | intro)
  rename_i r0 r1 r2 r3 mF hmF
  dsimp only [wpGen, vals, Arg.val]
  have hgoal := hQ r0 r1 r2 r3 _ mF rfl hmF
  dsimp only [feInvBodyLeak, callFeMulLeak] at hgoal
  simpa only [feSqrCallLeak, show (2 : BitVec 64).toNat = 2 from rfl,
    show (5 : BitVec 64).toNat = 5 from rfl, show (10 : BitVec 64).toNat = 10 from rfl,
    show (20 : BitVec 64).toNat = 20 from rfl, show (50 : BitVec 64).toNat = 50 from rfl,
    show (100 : BitVec 64).toNat = 100 from rfl, List.append_assoc,
    List.cons_append, List.nil_append] using hgoal

end
end CtHelpers

end LeanQbe.T.Examples.Crypto.Curve25519
