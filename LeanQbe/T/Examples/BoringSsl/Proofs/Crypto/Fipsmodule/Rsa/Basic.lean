/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.Rodata
public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.Logic.SpecTable
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Crypto.Sha512.CtxProofs
public import LeanQbe.T.Examples.BoringSsl.Ref.RsaPss
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ref.RsaPss
public import LeanQbe.T.Examples.BoringSsl.Spec.Core
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Digest.Digests
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Rsa.RsaPss
public import LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Digest.Digests.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared FrameCalc V2.9 Helpers for `Proofs.Crypto.Fipsmodule.Rsa` (`Rsa.Basic`)

Shared SLRO (`wpRoInd`), `array64` load/store/region, `cell64`/`cell32`, `BitVec 64` ↔ `UInt64`
limb bridge, and `BsslSha512CtxMem` / `BsslRsaPubKeyMem` helpers (`<= std3`, zero `public section`,
`framecalc.check true`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.BoringSsl.Ref.RsaPss
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Digest.Digests
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Rsa.RsaPss
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Digest.Digests
open scoped LeanQbe.T.FC

/-! ## 1. `wpRoInd` Call, Join, & Loop Combinators -/

public theorem rsa_wpRoInd_call_has {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as bs rs : List Ty} {hint : InlineHint} {f : Sym} {S : Spec as bs} (hS : Γ.Has f S)
    {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64} {Q : Post rs}
    {X : XPost} (P : Post bs)
    (hpre : S (vals args) m P X)
    (hk : ∀ r m', P r m' → wpRoInd ro Γ Ψ Q X (k r) m') :
    wpRoInd ro Γ Ψ Q X (.call f (hint := hint) args k) m :=
  ⟨P, X, hS _ _ _ _ hpre, hk, fun _ _ _ _ hx => hx⟩

public theorem rsa_wpRoInd_loop_inv {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (Inv : Tup Val ts → Mem 64 → Prop) (μ : Tup Val ts → Mem 64 → Nat)
    (hentry : ∀ J : Cont ts, (∀ xs ml, Inv xs ml → J xs ml) →
      wpRoInd ro Γ Ψ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) xs ml, Inv xs ml →
      (∀ ys ml', μ ys ml' < μ xs ml → Inv ys ml' → J ys ml') →
      wpRoInd ro Γ Ψ Q X (Blocks.get (bodies (J, ())) .here xs) ml) :
    wpRoInd ro Γ Ψ Q X (.group (sig := [ts]) bodies entry) m := by
  dsimp only [wpRoInd]; rintro ⟨J, ⟨⟩⟩ hc
  have hc1 : ∀ xs ml, wpRoInd ro Γ Ψ Q X (Blocks.get (bodies (J, ())) .here xs) ml → J xs ml := by
    generalize hb : bodies (J, ()) = bs at hc ⊢
    cases bs with | cons _ _ => exact hc.1
  have hP : ∀ n xs ml, μ xs ml = n → Inv xs ml → J xs ml := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      intro xs ml hμ hi
      exact hc1 xs ml (hbody J xs ml hi fun ys ml' hlt hi' =>
        ih (μ ys ml') (hμ ▸ hlt) ys ml' rfl hi')
  exact hentry J fun xs ml hi => hP (μ xs ml) xs ml rfl hi

public theorem rsa_wpRoInd_join_group {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (Inv : Tup Val ts → Mem 64 → Prop)
    (hbody : ∀ (J : Cont ts) xs ml, Inv xs ml →
      wpRoInd ro Γ Ψ Q X (Blocks.get (bodies (J, ())) .here xs) ml)
    (hentry : ∀ J : Cont ts, (∀ xs ml, Inv xs ml → J xs ml) →
      wpRoInd ro Γ Ψ Q X (entry (J, ())) m) :
    wpRoInd ro Γ Ψ Q X (.group (sig := [ts]) bodies entry) m := by
  dsimp only [wpRoInd]; rintro ⟨J, ⟨⟩⟩ hc
  have hc1 : ∀ xs ml, wpRoInd ro Γ Ψ Q X (Blocks.get (bodies (J, ())) .here xs) ml → J xs ml := by
    generalize hb : bodies (J, ()) = bs at hc ⊢
    cases bs with | cons _ _ => exact hc.1
  exact hentry J fun xs ml hi => hc1 xs ml (hbody J xs ml hi)

/-! ## 2. `cell64`, `cell32`, & `array64` Load / Store / Region Lemmas -/

public theorem store_region_cell64 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (v : BitVec 64) (hm : (region p 8 ⋆ R) m) :
    storeOk m i64 p ∧ (cell64 p v ⋆ R) (storeMem m i64 p v) := by
  obtain ⟨old, hm'⟩ := sep_ex_l.mp (sep_mono (fun _ h => region_to_cell_bits (b := 8) h) hm)
  have hcell : (cell64 p old ⋆ R) m := by simpa only [← cell64_eq_cell] using hm'
  exact store_cell64 v hcell

public theorem store_region_cell32 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (v : BitVec 32) (hm : (region p 4 ⋆ R) m) :
    storeOk m i32 p ∧ (cell (t := i32) p v ⋆ R) (storeMem m i32 p v) := by
  obtain ⟨old, hm'⟩ := sep_ex_l.mp (sep_mono (fun _ h => region_to_cell_bits (b := 4) h) hm)
  exact store_cell (t := i32) v (by decide) hm'

public theorem load_cell64_ro {ro : RoState} {p : BitVec 64} {v : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (cell64 p v ⋆ R) m) :
    loadVal (roLoadMem ro.mem m) i64 p = some v :=
  loadVal_roLoadMem_of_mem (loadVal_cell64 hm)

public theorem load_cell32_ro {ro : RoState} {p : BitVec 64} {v : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (cell (t := i32) p v ⋆ R) m) :
    loadVal (roLoadMem ro.mem m) i32 p = some v :=
  loadVal_roLoadMem_of_mem (loadVal_cell (t := i32) (by decide) hm)

public theorem array64_append {p : BitVec 64} (xs ys : List (BitVec 64)) :
    array64 p (xs ++ ys) =
      (array64 p xs ⋆ array64 (p + BitVec.ofNat 64 (8 * xs.length)) ys) := by
  induction xs generalizing p with
  | nil => simp [array64, emp_sep]
  | cons x rest ih =>
    simp only [List.cons_append, array64, List.length_cons, ih, sep_assoc]
    congr 1; congr 1
    have haddr : p + (8 : BitVec 64) + BitVec.ofNat 64 (8 * rest.length) =
        p + BitVec.ofNat 64 (8 * (rest.length + 1)) := by
      rw [BitVec.add_assoc, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
        ← BitVec.ofNat_add, show 8 + 8 * rest.length = 8 * (rest.length + 1) by omega]
    rw [haddr]

public theorem array64_split_at (p : BitVec 64) (xs : List (BitVec 64)) (i : Nat)
    (hi : i < xs.length) :
    array64 p xs =
      (array64 p (xs.take i) ⋆ cell64 (p + BitVec.ofNat 64 (8 * i)) (xs[i]'hi) ⋆
        array64 (p + BitVec.ofNat 64 (8 * (i + 1))) (xs.drop (i + 1))) := by
  have hsp : xs = xs.take i ++ (xs[i]'hi :: xs.drop (i + 1)) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have hl : array64 p xs = array64 p (xs.take i ++ (xs[i]'hi :: xs.drop (i + 1))) :=
    congrArg (array64 p) hsp
  rw [hl, array64_append, List.length_take_of_le (Nat.le_of_lt hi)]
  simp only [array64, sep_assoc]
  congr 1; congr 1
  have haddr : p + BitVec.ofNat 64 (8 * i) + (8 : BitVec 64) =
      p + BitVec.ofNat 64 (8 * (i + 1)) := by
    rw [BitVec.add_assoc, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      ← BitVec.ofNat_add, show 8 * i + 8 = 8 * (i + 1) by omega]
  rw [haddr]

public theorem load_u64_array64_ro {ro : RoState} {p : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (i : Nat) (hi : i < xs.length)
    (hm : (array64 p xs ⋆ R) m) :
    loadVal (roLoadMem ro.mem m) i64 (p + BitVec.ofNat 64 (8 * i)) = some (xs[i]'hi) := by
  rw [array64_split_at p xs i hi] at hm
  exact load_cell64_ro (by fperm hm)

public theorem load_u64_readable_ro {ro : RoState} {p : BitVec 64} {xs : List (BitVec 64)}
    {m : Mem 64} (i : Nat) (hi : i < xs.length) (hr : Limbs64Readable m p xs) :
    loadVal (roLoadMem ro.mem m) i64 (p + BitVec.ofNat 64 (8 * i)) = some (xs[i]'hi) := by
  obtain ⟨R, hm⟩ := hr
  exact load_u64_array64_ro i hi hm

public theorem load_u64_frame_ro {ro : RoState} {P R : Mem 64 → Prop} {m : Mem 64}
    {p : BitVec 64} {xs : List (BitVec 64)} (i : Nat) (hi : i < xs.length)
    (hm : (P ⋆ R) m) (hr : FrameLimbs64Readable R p xs) :
    loadVal (roLoadMem ro.mem m) i64 (p + BitVec.ofNat 64 (8 * i)) = some (xs[i]'hi) := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, hP, hR⟩
  obtain ⟨R', hm2⟩ := hr m2 hR
  have hall : (array64 p xs ⋆ (R' ⋆ Eq m1)) m := by
    have h1 : (Eq m1 ⋆ (array64 p xs ⋆ R')) m := sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hm2⟩
    fperm h1
  exact load_u64_array64_ro i hi hall

private theorem list_set_split_bv64 : ∀ (xs : List (BitVec 64)) (i : Nat) (v : BitVec 64),
    i < xs.length → xs.set i v = xs.take i ++ (v :: xs.drop (i + 1))
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => rfl
  | x :: rest, i + 1, v, hi => by
    simp only [List.set_cons_succ, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
    exact congrArg (x :: ·) (list_set_split_bv64 rest i v (Nat.lt_of_succ_lt_succ hi))

public theorem store_u64_array64 {p : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {m : Mem 64} (i : Nat) (hi : i < xs.length) (v : BitVec 64)
    (hm : (array64 p xs ⋆ R) m) :
    storeOk m i64 (p + BitVec.ofNat 64 (8 * i)) ∧
    (array64 p (xs.set i v) ⋆ R) (storeMem m i64 (p + BitVec.ofNat 64 (8 * i)) v) := by
  rw [array64_split_at p xs i hi] at hm
  have hcell : (cell64 (p + BitVec.ofNat 64 (8 * i)) (xs[i]'hi) ⋆
      (array64 p (xs.take i) ⋆ array64 (p + BitVec.ofNat 64 (8 * (i + 1))) (xs.drop (i + 1)) ⋆
        R)) m := by fperm hm
  obtain ⟨hok, hst⟩ := store_cell64 v hcell
  refine ⟨hok, ?_⟩
  rw [list_set_split_bv64 xs i v hi, array64_append, List.length_take_of_le (Nat.le_of_lt hi)]
  simp only [array64, sep_assoc]
  have haddr : p + BitVec.ofNat 64 (8 * i) + (8 : BitVec 64) =
      p + BitVec.ofNat 64 (8 * (i + 1)) := by
    rw [BitVec.add_assoc, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      ← BitVec.ofNat_add, show 8 * i + 8 = 8 * (i + 1) by omega]
  rw [haddr]; fperm hst

public theorem region_to_array64 : ∀ (k : Nat) (p : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64),
    8 * k ≤ 2 ^ 64 → (region p (8 * k) ⋆ R) m →
    ∃ xs : List (BitVec 64), xs.length = k ∧ (array64 p xs ⋆ R) m
  | 0, p, R, m, _, hm => ⟨[], rfl, by simpa [array64, region_zero] using hm⟩
  | k + 1, p, R, m, hfit, hm => by
    rw [show 8 * (k + 1) = 8 + 8 * k by omega,
      region_split (a := p) (n1 := 8) (n2 := 8 * k) (by omega)] at hm
    obtain ⟨x, hx⟩ := sep_ex_l.mp (sep_mono (fun _ h => region_to_cell_bits (b := 8) h)
      (by fperm hm : (region p 8 ⋆ (region (p + 8#64) (8 * k) ⋆ R)) m))
    have hx' : (region (p + 8#64) (8 * k) ⋆ (cell64 p x ⋆ R)) m := by
      rw [← cell64_eq_cell] at hx; fperm hx
    obtain ⟨xs, hlen, hxs⟩ := region_to_array64 k (p + 8#64) (cell64 p x ⋆ R) m (by omega) hx'
    refine ⟨x :: xs, by simp [hlen], ?_⟩
    simp only [array64]; fperm hxs

public theorem array64_to_region : ∀ (xs : List (BitVec 64)) (p : BitVec 64)
    (R : Mem 64 → Prop) (m : Mem 64),
    8 * xs.length ≤ 2 ^ 64 → (array64 p xs ⋆ R) m → (region p (8 * xs.length) ⋆ R) m
  | [], p, R, m, _, hm => by simpa [array64, region_zero] using hm
  | x :: rest, p, R, m, hfit, hm => by
    simp only [List.length_cons] at hfit
    simp only [array64, List.length_cons] at hm ⊢
    have h1 := sep_mono (fun _ h => cell_to_region (b := 8) ((cell64_eq_cell p x) ▸ h))
      (by fperm hm : (cell64 p x ⋆ (array64 (p + (8 : BitVec 64)) rest ⋆ R)) m)
    have h2 := array64_to_region rest (p + 8#64) (region p 8 ⋆ R) m (by omega) (by fperm h1)
    rw [show 8 * (rest.length + 1) = 8 + 8 * rest.length by omega,
      region_split (a := p) (n1 := 8) (n2 := 8 * rest.length) (by omega)]
    fperm h2

/-! ## 3. Pure `BitVec 64` ↔ `UInt64` & Limb List Lemmas -/

public theorem u64_ofBitVec_toBitVec (x : BitVec 64) : (UInt64.ofBitVec x).toBitVec = x := rfl

public theorem bvLimbsToU64_length (xs : List (BitVec 64)) :
    (bvLimbsToU64 xs).length = xs.length := List.length_map _

public theorem u64LimbsToBv_length (xs : List UInt64) :
    (u64LimbsToBv xs).length = xs.length := List.length_map _

public theorem u64LimbsToBv_bvLimbsToU64 (xs : List (BitVec 64)) :
    u64LimbsToBv (bvLimbsToU64 xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    change (UInt64.ofBitVec x).toBitVec :: u64LimbsToBv (bvLimbsToU64 rest) = x :: rest
    rw [ih]

public theorem bvLimbsToU64_u64LimbsToBv (xs : List UInt64) :
    bvLimbsToU64 (u64LimbsToBv xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    change UInt64.ofBitVec x.toBitVec :: bvLimbsToU64 (u64LimbsToBv rest) = x :: rest
    rw [ih]

public theorem bv64_shl3_eq_mul8 (i : BitVec 64) (hi : i.toNat < 2 ^ 61) :
    (i <<< 3) = BitVec.ofNat 64 (8 * i.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : i.toNat * 2 ^ 3 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 8 * i.toNat < 2 ^ 64)]
  omega

public theorem bv64_mul8_eq_ofNat (i : BitVec 64) (hi : i.toNat < 2 ^ 61) :
    i * 8#64 = BitVec.ofNat 64 (8 * i.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : i.toNat * 8 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 8 * i.toNat < 2 ^ 64)]
  omega

#assert_std3 rsa_wpRoInd_call_has
#assert_std3 rsa_wpRoInd_loop_inv
#assert_std3 rsa_wpRoInd_join_group
#assert_std3 store_region_cell64
#assert_std3 store_region_cell32
#assert_std3 load_u64_array64_ro
#assert_std3 store_u64_array64
#assert_std3 region_to_array64
#assert_std3 array64_to_region

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa
