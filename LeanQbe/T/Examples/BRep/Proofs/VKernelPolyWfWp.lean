/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelPoly
public import LeanQbe.T.Examples.BRep.Spec.VKernelPoly
public import LeanQbe.T.Examples.BRep.Proofs.VKernelPolyMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelPolyCoreWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 Shell Watertightness Validator WP Proofs (`9a`–`9d`, `9`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`) WP proofs for:
* `9a`: `brep_vk_check_shell_hv_wp`
* `9b`: `brep_vk_check_shell_surfs_wp`
* `9c`: `brep_vk_check_shell_fl_wp`
* `9d`: `brep_vk_check_shell_he_wp`
* `9`:  `brep_vk_check_shell_wf_wp`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelPoly
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC

private theorem wf_i64_c {c : Int} (h1 : -(2 ^ 63 : Int) ≤ c := by decide)
    (h2 : c < 2 ^ 63 := by decide) : vkPolyInI64 c := ⟨h1, h2⟩

private theorem wf_sub_toNat {n a : Nat} (hn : n < 2 ^ 64) (ha : a < 2 ^ 64) (hle : a ≤ n) :
    (BitVec.ofNat 64 n - BitVec.ofNat 64 a).toNat = n - a := by
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, vkPoly_bv64_ofNat_toNat ha,
        vkPoly_bv64_ofNat_toNat hn]; exact hle),
      vkPoly_bv64_ofNat_toNat hn, vkPoly_bv64_ofNat_toNat ha]

private theorem wf_ne0 {n : Nat} (hn : n < 2 ^ 64) (h : BitVec.ofNat 64 n ≠ 0#64) : 1 ≤ n := by
  have hne : n ≠ 0 := fun hz => h ((vkPoly_bv64_nat_eq_iff hn (by decide)).mpr hz); omega

private theorem wf_le_nlt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : ¬ (BitVec.ofNat 64 b).toNat < (BitVec.ofNat 64 a).toNat) : a ≤ b := by
  rw [vkPoly_bv64_ofNat_toNat ha, vkPoly_bv64_ofNat_toNat hb] at h; omega

private theorem wf_lt_nle {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : ¬ (BitVec.ofNat 64 b).toNat ≤ (BitVec.ofNat 64 a).toNat) : a < b := by
  rw [vkPoly_bv64_ofNat_toNat ha, vkPoly_bv64_ofNat_toNat hb] at h; omega

private theorem wf_lt_idx {i : BitVec 64} {n : Nat} (hn : n < 2 ^ 64)
    (h : i.toNat < (BitVec.ofNat 64 n).toNat) : i.toNat < n := by
  rwa [vkPoly_bv64_ofNat_toNat hn] at h

private theorem wf_eq_idx_end {i : BitVec 64} {n : Nat} (hn : n < 2 ^ 64) (hle : i.toNat ≤ n)
    (h : ¬ i.toNat < (BitVec.ofNat 64 n).toNat) : i.toNat = n := by
  rw [vkPoly_bv64_ofNat_toNat hn] at h; omega

private theorem wf_bv_ne_idx {n : Nat} {i : BitVec 64} (hn : n < 2 ^ 64)
    (h : BitVec.ofNat 64 n ≠ i) : n ≠ i.toNat := fun heq =>
  h (BitVec.eq_of_toNat_eq (by rw [vkPoly_bv64_ofNat_toNat hn]; exact heq))

private theorem wf_bv_eq_idx {n : Nat} {i : BitVec 64} (hn : n < 2 ^ 64)
    (h : BitVec.ofNat 64 n = i) : n = i.toNat := by
  have ht := congrArg BitVec.toNat h; rwa [vkPoly_bv64_ofNat_toNat hn] at ht

private theorem wf_inc_dec {i : BitVec 64} {n : Nat} (hi : i.toNat < n) (hn : n < 2 ^ 64) :
    n - (i + 1).toNat < n - i.toNat := by
  have := vkPoly_bv64_add1_toNat (x := i) (by omega); omega

private theorem wf_inc_le {i : BitVec 64} {n : Nat} (hi : i.toNat < n) (hn : n < 2 ^ 64) :
    (i + 1).toNat ≤ n := by
  have := vkPoly_bv64_add1_toNat (x := i) (by omega); omega

private theorem wf_step_fin {n : Nat} {i : BitVec 64} {P : (k : Nat) → k < n → Prop}
    (hi : i.toNat < n) (hn : n < 2 ^ 64)
    (hPrev : ∀ k (hk : k < n), k < i.toNat → P k hk) (hCur : P i.toNat hi) :
    ∀ k (hk : k < n), k < (i + 1).toNat → P k hk := by
  have hInc := vkPoly_bv64_add1_toNat (x := i) (by omega)
  intro k hk hlt1
  by_cases hlt : k < i.toNat
  · exact hPrev k hk hlt
  · have hEq : k = i.toNat := by omega
    subst hEq; exact hCur

private theorem wf_step_nat {n : Nat} {i : BitVec 64} {P : Nat → Prop}
    (hi : i.toNat < n) (hn : n < 2 ^ 64)
    (hPrev : ∀ k, k < i.toNat → P k) (hCur : P i.toNat) :
    ∀ k, k < (i + 1).toNat → P k := by
  have hInc := vkPoly_bv64_add1_toNat (x := i) (by omega)
  intro k hk
  by_cases hlt : k < i.toNat
  · exact hPrev k hlt
  · have hEq : k = i.toNat := by omega
    subst hEq; exact hCur

private theorem wf_ld0 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {base i : BitVec 64} {s : Nat} {v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (hs : s < 2 ^ 64)
    (h : loadVal m i64 (base + BitVec.ofNat 64 (s * i.toNat)) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var (base + i * BitVec.ofNat 64 s)) k) m := by
  rw [vkPoly_bv64_mul_stride base i s hs]; exact ⟨v, h, hk⟩

private theorem wf_ld {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {base i : BitVec 64} {s off : Nat} {v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (hs : s < 2 ^ 64)
    (h : loadVal m i64 (base + BitVec.ofNat 64 (s * i.toNat) + BitVec.ofNat 64 off) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64
      (Arg.var (base + i * BitVec.ofNat 64 s + BitVec.ofNat 64 off)) k) m := by
  rw [vkPoly_bv64_mul_stride base i s hs]; exact ⟨v, h, hk⟩

private theorem wf_ld_nat {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {idx s off : Nat} {v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (hs : s < 2 ^ 64) (hidx : idx < 2 ^ 64)
    (h : loadVal m i64 (base + BitVec.ofNat 64 (s * idx) + BitVec.ofNat 64 off) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64
      (Arg.var (base + BitVec.ofNat 64 idx * BitVec.ofNat 64 s + BitVec.ofNat 64 off)) k) m := by
  rw [vkPoly_bv64_mul_stride base (BitVec.ofNat 64 idx) s hs, vkPoly_bv64_ofNat_toNat hidx]
  exact ⟨v, h, hk⟩

private theorem wf_ld_nat0 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {idx s : Nat} {v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (hs : s < 2 ^ 64) (hidx : idx < 2 ^ 64)
    (h : loadVal m i64 (base + BitVec.ofNat 64 (s * idx)) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64
      (Arg.var (base + BitVec.ofNat 64 idx * BitVec.ofNat 64 s)) k) m := by
  rw [vkPoly_bv64_mul_stride base (BitVec.ofNat 64 idx) s hs, vkPoly_bv64_ofNat_toNat hidx]
  exact ⟨v, h, hk⟩

private theorem wf_ld_add0 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {base kBv : BitVec 64} {a s : Nat} {v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (hs : s < 2 ^ 64) (ha : a < 2 ^ 64) (hab : a + kBv.toNat < 2 ^ 64)
    (h : loadVal m i64 (base + BitVec.ofNat 64 (s * (a + kBv.toNat))) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64
      (Arg.var (base + (BitVec.ofNat 64 a + kBv) * BitVec.ofNat 64 s)) k) m := by
  rw [vkPoly_bv64_add_mul_stride base (BitVec.ofNat 64 a) kBv s hs
        (by rw [vkPoly_bv64_ofNat_toNat ha]; exact hab),
      vkPoly_bv64_ofNat_toNat ha]
  exact ⟨v, h, hk⟩

private theorem wf_ld_add {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {base kBv : BitVec 64} {a s off : Nat} {v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (hs : s < 2 ^ 64) (ha : a < 2 ^ 64) (hab : a + kBv.toNat < 2 ^ 64)
    (h : loadVal m i64
      (base + BitVec.ofNat 64 (s * (a + kBv.toNat)) + BitVec.ofNat 64 off) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var
      (base + (BitVec.ofNat 64 a + kBv) * BitVec.ofNat 64 s + BitVec.ofNat 64 off)) k) m := by
  rw [vkPoly_bv64_add_mul_stride base (BitVec.ofNat 64 a) kBv s hs
        (by rw [vkPoly_bv64_ofNat_toNat ha]; exact hab),
      vkPoly_bv64_ofNat_toNat ha]
  exact ⟨v, h, hk⟩

private theorem wf_or3_nz {a b c : Int} (ha : vkPolyInI64 a) (hb : vkPolyInI64 b)
    (hc : vkPolyInI64 c)
    (h : ((BitVec.ofInt 64 a ||| BitVec.ofInt 64 b) ||| BitVec.ofInt 64 c) ≠ 0#64) :
    a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by
  by_cases h0 : a = 0
  · by_cases h1 : b = 0
    · by_cases h2 : c = 0
      · exfalso; exact h ((vkPoly_bv64_or3_zero_iff _ _ _).mpr
          ⟨(vkPoly_bv64_ofInt_eq_zero_iff ha).mpr h0,
           (vkPoly_bv64_ofInt_eq_zero_iff hb).mpr h1,
           (vkPoly_bv64_ofInt_eq_zero_iff hc).mpr h2⟩)
      · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl h1)
  · exact Or.inl h0

private theorem wf_fail_n0 {P : Prop} {n : Nat} (hn : n < 2 ^ 64)
    (heq : BitVec.ofNat 64 n = 0#64) (hPos : P → 1 ≤ n) : ¬ P := fun h => by
  have := (vkPoly_bv64_nat_eq_iff hn (by decide)).mp heq; have := hPos h; omega

private theorem wf_fail_gt {P : Prop} {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (hlt : (BitVec.ofNat 64 b).toNat < (BitVec.ofNat 64 a).toNat) (hle : P → a ≤ b) : ¬ P :=
  fun h => by have := (vkPoly_bv64_nat_lt_iff hb ha).mp hlt; have := hle h; omega

private theorem wf_fail_ge {P : Prop} {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (hle : (BitVec.ofNat 64 b).toNat ≤ (BitVec.ofNat 64 a).toNat) (hlt : P → a < b) : ¬ P :=
  fun h => by
    rw [vkPoly_bv64_ofNat_toNat ha, vkPoly_bv64_ofNat_toNat hb] at hle; have := hlt h; omega

private theorem wf_fail_lt {P : Prop} {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (hlt : (BitVec.ofNat 64 a).toNat < (BitVec.ofNat 64 b).toNat) (hge : P → b ≤ a) : ¬ P :=
  fun h => by have := (vkPoly_bv64_nat_lt_iff ha hb).mp hlt; have := hge h; omega

private theorem wf_fail_slt {P : Prop} {v c : Int} (hv : vkPolyInI64 v) (hc : vkPolyInI64 c)
    (hlt : (BitVec.ofInt 64 v).slt (BitVec.ofInt 64 c) = true) (hge : P → c ≤ v) : ¬ P :=
  fun h => by have := (vkPoly_bv64_slt_int hv hc).mp hlt; have := hge h; omega

private theorem wf_fbH {P : Prop} {v : Int} (hv : vkPolyInI64 v)
    (h : BitVec.toNat (2147483648 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (1073741824 : BitVec 64)) % 2 ^ 64)
    (hb : P → -vkPolyHomBound ≤ v ∧ v ≤ vkPolyHomBound) : ¬ P :=
  fun hp => vkPoly_bv64_bound_fail hv (B := 1073741824) (by decide) h (hb hp)

private theorem wf_fbC {P : Prop} {v : Int} (hv : vkPolyInI64 v)
    (h : BitVec.toNat (524288 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64)
    (hb : P → -vkPolyCoordBound ≤ v ∧ v ≤ vkPolyCoordBound) : ¬ P :=
  fun hp => vkPoly_bv64_bound_fail hv (B := 262144) (by decide) h (hb hp)

private theorem wf_fbD {P : Prop} {v : Int} (hv : vkPolyInI64 v)
    (h : BitVec.toNat (549755813888 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (274877906944 : BitVec 64)) % 2 ^ 64)
    (hb : P → -vkPolyPlaneDBound ≤ v ∧ v ≤ vkPolyPlaneDBound) : ¬ P :=
  fun hp => vkPoly_bv64_bound_fail hv (B := 274877906944) (by decide) h (hb hp)

private theorem wf_boH {v : Int} (hv : vkPolyInI64 v)
    (h : ¬ BitVec.toNat (2147483648 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (1073741824 : BitVec 64)) % 2 ^ 64) :
    -vkPolyHomBound ≤ v ∧ v ≤ vkPolyHomBound :=
  vkPoly_bv64_bound_ok hv (B := 1073741824) (by decide) h

private theorem wf_boC {v : Int} (hv : vkPolyInI64 v)
    (h : ¬ BitVec.toNat (524288 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64) :
    -vkPolyCoordBound ≤ v ∧ v ≤ vkPolyCoordBound :=
  vkPoly_bv64_bound_ok hv (B := 262144) (by decide) h

private theorem wf_boD {v : Int} (hv : vkPolyInI64 v)
    (h : ¬ BitVec.toNat (549755813888 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (274877906944 : BitVec 64)) % 2 ^ 64) :
    -vkPolyPlaneDBound ≤ v ∧ v ≤ vkPolyPlaneDBound :=
  vkPoly_bv64_bound_ok hv (B := 274877906944) (by decide) h

private theorem wf_fail_sub {P : Prop} {n a c : Nat} (hn : n < 2 ^ 64) (ha : a < 2 ^ 64)
    (hc : c < 2 ^ 64) (hle : a ≤ n)
    (hlt : (2 ^ 64 - a % 2 ^ 64 + n) % 2 ^ 64 < c % 2 ^ 64)
    (hOk : P → c ≤ n - a) : ¬ P := fun h => by
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] at hlt
  have hsub : (2 ^ 64 - a + n) % 2 ^ 64 = n - a := by
    have h1 : 2 ^ 64 - a + n = 2 ^ 64 + (n - a) := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [hsub] at hlt; have := hOk h; omega

private theorem wf_fail_getD_idx {P : Prop} {α : Type} [Inhabited α] (xs : List α) {k : Nat}
    (hk : k < xs.length) (f : α → Nat) {i : BitVec 64}
    (hf : f (xs[k]'hk) < 2 ^ 64) (hne : BitVec.ofNat 64 (f (xs[k]'hk)) ≠ i)
    (hEq : P → f (xs.getD k default) = i.toNat) : ¬ P := fun h =>
  hne (BitVec.eq_of_toNat_eq (by
    rw [vkPoly_bv64_ofNat_toNat hf]; have h0 := hEq h; rwa [vkPoly_getD_eq xs hk] at h0))

private theorem wf_fail_getD_nat {P : Prop} {α : Type} [Inhabited α] (xs : List α) {k b : Nat}
    (hk : k < xs.length) (f : α → Nat) (hf : f (xs[k]'hk) < 2 ^ 64) (hb : b < 2 ^ 64)
    (hne : BitVec.ofNat 64 (f (xs[k]'hk)) ≠ BitVec.ofNat 64 b)
    (hEq : P → f (xs.getD k default) = b) : ¬ P := fun h =>
  hne ((vkPoly_bv64_nat_eq_iff hf hb).mpr (by have h0 := hEq h; rwa [vkPoly_getD_eq xs hk] at h0))

private theorem wf_fail_or3 {P : Prop} {a b c : Int} (ha : vkPolyInI64 a) (hb : vkPolyInI64 b)
    (hc : vkPolyInI64 c)
    (hz : ((BitVec.ofInt 64 a ||| BitVec.ofInt 64 b) ||| BitVec.ofInt 64 c) = 0#64)
    (hNz : P → a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) : ¬ P := fun h => by
  have ⟨h0, h1, h2⟩ := (vkPoly_bv64_or3_zero_iff _ _ _).mp hz
  rcases hNz h with hn | hn | hn
  · exact hn ((vkPoly_bv64_ofInt_eq_zero_iff ha).mp h0)
  · exact hn ((vkPoly_bv64_ofInt_eq_zero_iff hb).mp h1)
  · exact hn ((vkPoly_bv64_ofInt_eq_zero_iff hc).mp h2)

private theorem wf_fail_ori {P : Prop} {ori : Int} (ho : vkPolyInI64 ori)
    (h1 : BitVec.ofInt 64 ori ≠ 1#64) (h2 : BitVec.ofInt 64 ori ≠ 0#64 - 1#64)
    (hOk : P → ori = 1 ∨ ori = -1) : ¬ P := fun h => by
  rcases hOk h with hp | hn
  · exact h1 ((vkPoly_bv64_int_eq_iff ho wf_i64_c).mpr hp)
  · exact h2 ((vkPoly_bv64_int_eq_iff ho wf_i64_c).mpr hn)

private theorem wf_getD_eq_idx {α : Type} [Inhabited α] (xs : List α) {k : Nat}
    (hk : k < xs.length) (f : α → Nat) {i : BitVec 64}
    (hf : f (xs[k]'hk) < 2 ^ 64) (h : BitVec.ofNat 64 (f (xs[k]'hk)) = i) :
    f (xs.getD k default) = i.toNat := by
  rw [vkPoly_getD_eq xs hk]; exact wf_bv_eq_idx hf h

private theorem wf_getD_eq_nat {α : Type} [Inhabited α] (xs : List α) {k b : Nat}
    (hk : k < xs.length) (f : α → Nat) (hf : f (xs[k]'hk) < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : BitVec.ofNat 64 (f (xs[k]'hk)) = BitVec.ofNat 64 b) :
    f (xs.getD k default) = b := by
  rw [vkPoly_getD_eq xs hk]; exact (vkPoly_bv64_nat_eq_iff hf hb).mp h

private theorem wf_le_sub {n a c : Nat} (hn : n < 2 ^ 64) (ha : a < 2 ^ 64) (hc : c < 2 ^ 64)
    (hle : a ≤ n)
    (h : ¬ (2 ^ 64 - a % 2 ^ 64 + n) % 2 ^ 64 < c % 2 ^ 64) :
    c ≤ n - a := by
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] at h
  have hsub : (2 ^ 64 - a + n) % 2 ^ 64 = n - a := by
    have h1 : 2 ^ 64 - a + n = 2 ^ 64 + (n - a) := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [hsub] at h; omega

/-! ## 1. `9a`: `brep_vk_check_shell_hv_wp` -/

public theorem brep_vk_check_shell_hv_wp (Γ : Env) :
    ∀ xs m Q X, brepVkCheckShellHvSpec xs m Q X →
      Func.wp Γ brep_vk_check_shell_hv.body xs m Q X := by
  dsimp only [brep_vk_check_shell_hv]
  rintro ⟨hdrPtr, bufsPtr, ⟨⟩⟩ m Q X ⟨sh, caps, hRo, hQ⟩
  rcases hRo with ⟨vPtr, sPtr, fPtr, lPtr, hPtr, hHdr, hVC, hSC, hFC, hLC, hHC,
    lbv, lbvc, lbs, lbsc, lbf, lbfc, lbl, lblc, lbh, lbhc,
    hVLen, hSLen, hFLen, hLLen, hHLen, hVRo, _, _, _, _⟩
  rcases hHdr with ⟨hnv64, hns64, hnf64, hnl64, hnh64, hsdI, hnsh64, hfl64,
    lh0, lh1, lh2, lh3, lh4, lh5, lh6, lh7⟩
  have hF : ¬ VkPolyShellHvWf sh caps → Q (6#64, ()) m := fun hN =>
    hQ 6#64 (Or.inr rfl) ⟨fun h => absurd h (by decide), fun h => absurd h hN⟩
  have hOk : VkPolyShellHvWf sh caps → Q (1#64, ()) m := fun hG =>
    hQ 1#64 (Or.inl rfl) ⟨fun _ => hG, fun _ => rfl⟩
  dsimp only [Func.wp, brep_vk_check_shell_hv_body]
  sym =>
  fsteps_nogrp; ftactic => apply vkPoly_wp_load64 lh0
  fsteps_nogrp; ftactic => apply vkPoly_wp_load64 lh1
  fsteps_nogrp; ftactic => apply vkPoly_wp_load64 lh2
  fsteps_nogrp; ftactic => apply vkPoly_wp_load64 lh3
  fsteps_nogrp; ftactic => apply vkPoly_wp_load64 lh4
  fsteps_nogrp; ftactic => apply vkPoly_wp_load64 lh5
  fsteps_nogrp; ftactic => apply vkPoly_wp_load64 lh6
  fsteps_nogrp; ftactic => apply vkPoly_wp_load64 lh7
  fsteps_nogrp
  · ftactic => exact hF (wf_fail_n0 hnv64 (by assumption) fun h => h.2.2.2.2.2.1)
  · ftactic => exact hF (wf_fail_gt hnv64 (by decide) (by assumption) fun h => h.2.2.2.2.2.2.1)
  ftactic => apply vkPoly_wp_load64 lbvc
  fsteps_nogrp
  · ftactic => exact hF (wf_fail_gt hnv64 hVC (by assumption) fun h => h.2.2.2.2.2.2.2.1)
  · ftactic => exact hF (wf_fail_n0 hns64 (by assumption) fun h => h.2.2.2.2.2.2.2.2.1)
  · ftactic =>
      exact hF (wf_fail_gt hns64 (by decide) (by assumption) fun h => h.2.2.2.2.2.2.2.2.2.1)
  ftactic => apply vkPoly_wp_load64 lbsc
  fsteps_nogrp
  · ftactic => exact hF (wf_fail_gt hns64 hSC (by assumption) fun h => h.2.2.2.2.2.2.2.2.2.2.1)
  · ftactic => exact hF (wf_fail_n0 hnf64 (by assumption) fun h => h.2.2.2.2.2.2.2.2.2.2.2.1)
  · ftactic =>
      exact hF (wf_fail_gt hnf64 (by decide) (by assumption)
        fun h => h.2.2.2.2.2.2.2.2.2.2.2.2.1)
  ftactic => apply vkPoly_wp_load64 lbfc
  fsteps_nogrp
  · ftactic =>
      exact hF (wf_fail_gt hnf64 hFC (by assumption) fun h => h.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  · ftactic =>
      exact hF (wf_fail_n0 hnl64 (by assumption) fun h => h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  · ftactic =>
      exact hF (wf_fail_gt hnl64 (by decide) (by assumption)
        fun h => h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  ftactic => apply vkPoly_wp_load64 lblc
  fsteps_nogrp
  · ftactic =>
      exact hF (wf_fail_gt hnl64 hLC (by assumption) fun h => h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  · ftactic =>
      exact hF (wf_fail_n0 hnh64 (by assumption)
        fun h => h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  · ftactic =>
      exact hF (wf_fail_gt hnh64 (by decide) (by assumption)
        fun h => h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  ftactic => apply vkPoly_wp_load64 lbhc
  fsteps_nogrp
  · ftactic =>
      exact hF (wf_fail_gt hnh64 hHC (by assumption)
        fun h => h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  · ftactic =>
      exact hF (wf_fail_slt hsdI wf_i64_c (by assumption)
        fun h => h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  · ftactic =>
      exact hF (wf_fail_slt wf_i64_c hsdI (by assumption)
        fun h => h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  · ftactic =>
      exact hF (wf_fail_n0 hnsh64 (by assumption)
        fun h => h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  · ftactic =>
      exact hF (wf_fail_gt hnsh64 hnf64 (by assumption)
        fun h => h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  · ftactic =>
      exact hF (wf_fail_gt hfl64 (by decide) (by assumption)
        fun h => h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  ftactic =>
  have hnvPos := wf_ne0 hnv64 (by assumption); have hnvCap := wf_le_nlt hnv64 hVC (by assumption)
  have hnvMax : sh.hdr.nVerts ≤ vkPolyMaxCount := wf_le_nlt hnv64 (by decide) (by assumption)
  have hnsPos := wf_ne0 hns64 (by assumption); have hnsCap := wf_le_nlt hns64 hSC (by assumption)
  have hnsMax : sh.hdr.nSurfs ≤ vkPolyMaxCount := wf_le_nlt hns64 (by decide) (by assumption)
  have hnfPos := wf_ne0 hnf64 (by assumption); have hnfCap := wf_le_nlt hnf64 hFC (by assumption)
  have hnfMax : sh.hdr.nFaces ≤ vkPolyMaxCount := wf_le_nlt hnf64 (by decide) (by assumption)
  have hnlPos := wf_ne0 hnl64 (by assumption); have hnlCap := wf_le_nlt hnl64 hLC (by assumption)
  have hnlMax : sh.hdr.nLoops ≤ vkPolyMaxCount := wf_le_nlt hnl64 (by decide) (by assumption)
  have hnhPos := wf_ne0 hnh64 (by assumption); have hnhCap := wf_le_nlt hnh64 hHC (by assumption)
  have hnhMax : sh.hdr.nHes ≤ vkPolyMaxHes := wf_le_nlt hnh64 (by decide) (by assumption)
  have hsdGe1 : 1 ≤ sh.hdr.scaleDen := vkPoly_bv64_not_slt_int hsdI wf_i64_c (by assumption)
  have hsdLe : sh.hdr.scaleDen ≤ vkPolyCoordBound :=
    vkPoly_bv64_not_slt_int wf_i64_c hsdI (by assumption)
  have hnshPos := wf_ne0 hnsh64 (by assumption)
  have hnshLe := wf_le_nlt hnsh64 hnf64 (by assumption)
  have hflLe : sh.hdr.flags ≤ 1 := wf_le_nlt hfl64 (by decide) (by assumption)
  apply vkPoly_wp_load64 lbv
  floop_inv
    (inv := fun (i, ()) ml => m = ml ∧ i.toNat ≤ sh.hdr.nVerts ∧
      ∀ k (hk : k < sh.verts.length), k < i.toNat → (sh.verts[k]'hk).Wf)
    (μ := fun (i, ()) => sh.hdr.nVerts - i.toNat)
  · fjump; exact ⟨rfl, Nat.zero_le _, fun _ _ hk => False.elim (Nat.not_lt_zero _ hk)⟩
  rename_i ihV hiLeV hVPrev
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hiLt := wf_lt_idx hnv64 (by assumption)
      have hiVL : i.toNat < sh.verts.length := by omega
      have ⟨vxI, vyI, vzI, vwI, lx, ly, lz, lw⟩ := hVRo i.toNat hiVL
      have hvAcc : ∀ h : VkPolyShellHvWf sh caps, (sh.verts[i.toNat]'hiVL).Wf :=
        fun h => h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i.toNat hiVL
      sym =>
      ftactic => apply wf_ld0 (by decide) lx
      fsteps_nogrp
      · ftactic => exact hF (wf_fbH vxI (by assumption) fun h => ⟨(hvAcc h).1, (hvAcc h).2.1⟩)
      ftactic => apply wf_ld (by decide) ly
      fsteps_nogrp
      · ftactic =>
          exact hF (wf_fbH vyI (by assumption) fun h => ⟨(hvAcc h).2.2.1, (hvAcc h).2.2.2.1⟩)
      ftactic => apply wf_ld (by decide) lz
      fsteps_nogrp
      · ftactic =>
          exact hF (wf_fbH vzI (by assumption) fun h =>
            ⟨(hvAcc h).2.2.2.2.1, (hvAcc h).2.2.2.2.2.1⟩)
      ftactic => apply wf_ld (by decide) lw
      fsteps_nogrp
      · ftactic =>
          exact hF (wf_fail_slt vwI wf_i64_c (by assumption) fun h => (hvAcc h).2.2.2.2.2.2.1)
      ftactic => apply wf_ld (by decide) lw
      fsteps_nogrp
      · ftactic =>
          exact hF (wf_fail_slt wf_i64_c vwI (by assumption) fun h => (hvAcc h).2.2.2.2.2.2.2)
      · ftactic => exact wf_inc_dec hiLt hnv64
      ftactic =>
      rename_i hcX hcY hcZ hcW1
      have hxOk := wf_boH vxI hcX; have hyOk := wf_boH vyI hcY; have hzOk := wf_boH vzI hcZ
      exact ⟨rfl, wf_inc_le hiLt hnv64, wf_step_fin hiVL (hVLen ▸ hnv64) hVPrev
        ⟨hxOk.1, hxOk.2, hyOk.1, hyOk.2, hzOk.1, hzOk.2,
          vkPoly_bv64_not_slt_int vwI wf_i64_c hcW1,
          vkPoly_bv64_not_slt_int wf_i64_c vwI hc⟩⟩
  ftactic =>
  have hiEqV := wf_eq_idx_end hnv64 hiLeV (by assumption)
  exact hOk ⟨hVLen, hSLen, hFLen, hLLen, hHLen, hnvPos, hnvMax, hnvCap, hnsPos, hnsMax, hnsCap,
    hnfPos, hnfMax, hnfCap, hnlPos, hnlMax, hnlCap, hnhPos, hnhMax, hnhCap,
    hsdGe1, hsdLe, hnshPos, hnshLe, hflLe, fun k hk => hVPrev k hk (by omega)⟩

/-! ## 2. `9b`: `brep_vk_check_shell_surfs_wp` -/

public theorem brep_vk_check_shell_surfs_wp (Γ : Env) :
    ∀ xs m Q X, brepVkCheckShellSurfsSpec xs m Q X →
      Func.wp Γ brep_vk_check_shell_surfs.body xs m Q X := by
  dsimp only [brep_vk_check_shell_surfs]
  rintro ⟨hdrPtr, bufsPtr, ⟨⟩⟩ m Q X ⟨sh, caps, hRo, _, hQ⟩
  rcases hRo with ⟨_, sPtr, _, _, _, hHdr, _, _, _, _, _,
    _, _, lbs, _, _, _, _, _, _, _, _, hSLen, _, _, _, _, hSRo, _, _, _⟩
  rcases hHdr with ⟨_, hns64, _, _, _, _, hnsh64, _, _, lh1, _, _, _, _, lh6, _⟩
  have hF : ¬ VkPolyShellSurfsWf sh → Q (6#64, ()) m := fun hN =>
    hQ 6#64 (Or.inr rfl) ⟨fun h => absurd h (by decide), fun h => absurd h hN⟩
  have hOk : VkPolyShellSurfsWf sh → Q (1#64, ()) m := fun hG =>
    hQ 1#64 (Or.inl rfl) ⟨fun _ => hG, fun _ => rfl⟩
  dsimp only [Func.wp, brep_vk_check_shell_surfs_body]
  sym =>
  fsteps_nogrp; ftactic => apply vkPoly_wp_load64 lh1
  fsteps_nogrp; ftactic => apply vkPoly_wp_load64 lh6
  fsteps_nogrp; ftactic => apply vkPoly_wp_load64 lbs
  ftactic =>
  floop_inv
    (inv := fun (i, ()) ml => m = ml ∧ i.toNat ≤ sh.hdr.nSurfs ∧
      ∀ k (hk : k < sh.surfs.length), k < i.toNat → (sh.surfs[k]'hk).Wf sh.hdr.nShells)
    (μ := fun (i, ()) => sh.hdr.nSurfs - i.toNat)
  · fjump; exact ⟨rfl, Nat.zero_le _, fun _ _ hk => False.elim (Nat.not_lt_zero _ hk)⟩
  rename_i ihS hiLeS hSPrev
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hiLt := wf_lt_idx hns64 (by assumption)
      have hiSL : i.toNat < sh.surfs.length := by omega
      have ⟨sk64, p0I, p1I, p2I, p3I, oriI, t064, t164,
            lsk, lp0, lp1, lp2, lp3, lori, lt0, _⟩ := hSRo i.toNat hiSL
      sym =>
      ftactic => apply wf_ld0 (by decide) lsk
      fsteps_nogrp; ftactic => apply wf_ld (by decide) lori
      fsteps_nogrp
      · ftactic =>
          exact hF (wf_fail_gt sk64 (by decide) (by assumption) fun h => (h i.toNat hiSL).1)
      ftactic =>
      have hSkLe4 : (sh.surfs[i.toNat]'hiSL).kind ≤ 4 := wf_le_nlt sk64 (by decide) (by assumption)
      apply wp_join_group (ts := [])
        (P := fun () ml' => m = ml' ∧
          ((sh.surfs[i.toNat]'hiSL).orient = 1 ∨ (sh.surfs[i.toNat]'hiSL).orient = -1))
      · rintro _Jo ⟨⟩ ml' ⟨rfl, hOriOk⟩
        apply wp_join_group (ts := [])
          (P := fun () ml1 => m = ml1 ∧
            (sh.hdr.nShells > 1 → (sh.surfs[i.toNat]'hiSL).tag0 < sh.hdr.nShells))
        · rintro _Jt ⟨⟩ ml1 ⟨rfl, hTagOk⟩
          apply wp_join_group (ts := [])
            (P := fun () ml2 => m = ml2 ∧ (sh.surfs[i.toNat]'hiSL).Wf sh.hdr.nShells)
          · rintro _Jp ⟨⟩ ml2 ⟨rfl, hSfWf⟩
            sym =>
            fsteps_nogrp
            · ftactic => exact wf_inc_dec hiLt hns64
            ftactic =>
              exact ⟨rfl, wf_inc_le hiLt hns64, wf_step_fin hiSL (hSLen ▸ hns64) hSPrev hSfWf⟩
          · intro Jp hJp
            sym =>
            fsteps_nogrp
            · ftactic =>
                have hPl : (sh.surfs[i.toNat]'hiSL).kind = vkPolySurfPlane :=
                  (vkPoly_bv64_nat_eq_iff sk64 (by decide)).mp (by assumption)
                sym =>
                ftactic => apply wf_ld (by decide) lp0
                fsteps_nogrp; ftactic => apply wf_ld (by decide) lp1
                fsteps_nogrp; ftactic => apply wf_ld (by decide) lp2
                fsteps_nogrp; ftactic => apply wf_ld (by decide) lp3
                fsteps_nogrp
                · ftactic =>
                    exact hF (wf_fbC p0I (by assumption) fun h =>
                      ⟨((h i.toNat hiSL).2.2.2.2.2 hPl).1, ((h i.toNat hiSL).2.2.2.2.2 hPl).2.1⟩)
                · ftactic =>
                    exact hF (wf_fbC p1I (by assumption) fun h =>
                      ⟨((h i.toNat hiSL).2.2.2.2.2 hPl).2.2.1,
                       ((h i.toNat hiSL).2.2.2.2.2 hPl).2.2.2.1⟩)
                · ftactic =>
                    exact hF (wf_fbC p2I (by assumption) fun h =>
                      ⟨((h i.toNat hiSL).2.2.2.2.2 hPl).2.2.2.2.1,
                       ((h i.toNat hiSL).2.2.2.2.2 hPl).2.2.2.2.2.1⟩)
                · ftactic =>
                    exact hF (wf_fail_or3 p0I p1I p2I (by assumption)
                      fun h => ((h i.toNat hiSL).2.2.2.2.2 hPl).2.2.2.2.2.2.1)
                · ftactic =>
                    exact hF (wf_fbD p3I (by assumption) fun h =>
                      ⟨((h i.toNat hiSL).2.2.2.2.2 hPl).2.2.2.2.2.2.2.1,
                       ((h i.toNat hiSL).2.2.2.2.2 hPl).2.2.2.2.2.2.2.2⟩)
                ftactic =>
                rename_i hc0 hc1 hc2 hcNz
                have h0 := wf_boC p0I hc0; have h1 := wf_boC p1I hc1
                have h2 := wf_boC p2I hc2; have h3 := wf_boD p3I hc
                exact ⟨rfl, hSkLe4, hOriOk, t064, t164, hTagOk, fun _ =>
                  ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2,
                    wf_or3_nz p0I p1I p2I hcNz, h3.1, h3.2⟩⟩
            · ftactic =>
                have hNe : (sh.surfs[i.toNat]'hiSL).kind ≠ vkPolySurfPlane := fun h =>
                  (by assumption : BitVec.ofNat 64 (sh.surfs[i.toNat]'hiSL).kind ≠ 0#64)
                    ((vkPoly_bv64_nat_eq_iff sk64 (by decide)).mpr h)
                exact ⟨rfl, hSkLe4, hOriOk, t064, t164, hTagOk, fun h => absurd h hNe⟩
        · intro Jt hJt
          sym =>
          fsteps_nogrp
          · ftactic =>
              sym =>
              ftactic => apply wf_ld (by decide) lt0
              fsteps_nogrp
              · ftactic =>
                  exact hF (wf_fail_ge t064 hnsh64 (by assumption) fun h =>
                    (h i.toNat hiSL).2.2.2.2.1
                      ((vkPoly_bv64_nat_lt_iff (by decide) hnsh64).mp (by assumption)))
              ftactic => exact ⟨rfl, fun _ => wf_lt_nle t064 hnsh64 (by assumption)⟩
          · ftactic =>
              have hle1 : sh.hdr.nShells ≤ 1 := wf_le_nlt hnsh64 (by decide) (by assumption)
              exact ⟨rfl, fun hgt => by omega⟩
      · intro Jo hJo
        sym =>
        fsteps_nogrp
        · ftactic =>
            exact hF (wf_fail_ori oriI (by assumption) (by assumption) fun h =>
              (h i.toNat hiSL).2.1)
        · ftactic =>
            exact ⟨rfl, Or.inr ((vkPoly_bv64_int_eq_iff oriI wf_i64_c).mp (by assumption))⟩
        · ftactic =>
            exact ⟨rfl, Or.inl ((vkPoly_bv64_int_eq_iff oriI wf_i64_c).mp (by assumption))⟩
  ftactic =>
  have hiEqS := wf_eq_idx_end hns64 hiLeS (by assumption)
  exact hOk fun k hk => hSPrev k hk (by omega)

/-! ## 3. `9c`: `brep_vk_check_shell_fl_wp` -/

private theorem wf_foldl_take_succ {α : Type} (f : α → Nat) (xs : List α) {i : Nat}
    (hi : i < xs.length) :
    (xs.take (i + 1)).foldl (fun acc x => acc + f x) 0 =
      (xs.take i).foldl (fun acc x => acc + f x) 0 + f (xs[i]'hi) := by
  rw [List.take_succ_eq_append_getElem hi, List.foldl_append]; rfl

private theorem wf_foldl_take_le {α : Type} (f : α → Nat) (xs : List α) (n : Nat) :
    (xs.take n).foldl (fun acc x => acc + f x) 0 ≤ xs.foldl (fun acc x => acc + f x) 0 := by
  have h0 :
      (xs.drop n).foldl (fun acc x => acc + f x)
        ((xs.take n).foldl (fun acc x => acc + f x) 0) =
      xs.foldl (fun acc x => acc + f x) 0 := by
    rw [← List.foldl_append, List.take_append_drop]
  rw [← h0]
  generalize (xs.take n).foldl (fun acc x => acc + f x) 0 = init
  induction xs.drop n generalizing init with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_add_right init (f y)) (ih (init + f y))

private theorem wf_fail_sub_bv {P : Prop} {n c : Nat} {s : BitVec 64}
    (hn : n < 2 ^ 64) (hc : c < 2 ^ 64) (hle : s.toNat ≤ n)
    (hlt : (2 ^ 64 - s.toNat + n) % 2 ^ 64 < c % 2 ^ 64)
    (hOk : P → c ≤ n - s.toNat) : ¬ P := fun h => by
  rw [Nat.mod_eq_of_lt hc] at hlt
  have hsub : (2 ^ 64 - s.toNat + n) % 2 ^ 64 = n - s.toNat := by
    have h1 : 2 ^ 64 - s.toNat + n = 2 ^ 64 + (n - s.toNat) := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [hsub] at hlt; have := hOk h; omega

private theorem wf_le_sub_bv {n c : Nat} {s : BitVec 64}
    (hn : n < 2 ^ 64) (hc : c < 2 ^ 64) (hle : s.toNat ≤ n)
    (h : ¬ (2 ^ 64 - s.toNat + n) % 2 ^ 64 < c % 2 ^ 64) : s.toNat + c ≤ n := by
  rw [Nat.mod_eq_of_lt hc] at h
  have hsub : (2 ^ 64 - s.toNat + n) % 2 ^ 64 = n - s.toNat := by
    have h1 : 2 ^ 64 - s.toNat + n = 2 ^ 64 + (n - s.toNat) := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [hsub] at h; omega

private theorem wf_add_bv_toNat {s : BitVec 64} {c : Nat} (hc : c < 2 ^ 64)
    (hsum : s.toNat + c < 2 ^ 64) :
    (s + BitVec.ofNat 64 c).toNat = s.toNat + c := by
  rw [BitVec.toNat_add, vkPoly_bv64_ofNat_toNat hc, Nat.mod_eq_of_lt hsum]

private theorem wf_cmp_jnz {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {op : CmpOp} {a b : BitVec 64} {t e : Expr Val Cont rs}
    (ht : liftCmp (fun {_n} => op.evalBits) op.evalBool i64 a b = true → wp Γ Q X t m)
    (he : liftCmp (fun {_n} => op.evalBits) op.evalBool i64 a b = false → wp Γ Q X e m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.cmp op i64) (Arg.var a, Arg.imm b, ()))
      (fun c => Expr.jnz (Arg.var c.fst) t e)) m := ⟨ht, he⟩

private theorem wf_cmp_vv_jnz {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {op : CmpOp} {a b : BitVec 64} {t e : Expr Val Cont rs}
    (ht : liftCmp (fun {_n} => op.evalBits) op.evalBool i64 a b = true → wp Γ Q X t m)
    (he : liftCmp (fun {_n} => op.evalBits) op.evalBool i64 a b = false → wp Γ Q X e m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.cmp op i64) (Arg.var a, Arg.var b, ()))
      (fun c => Expr.jnz (Arg.var c.fst) t e)) m := ⟨ht, he⟩

private theorem wf_ld_next_step {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {hPtr curH : BitVec 64} {v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 (hPtr + BitVec.ofNat 64 (48 * curH.toNat) + 24#64) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X
      (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var curH, Arg.imm 48#64, ())) fun p1 =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hPtr, Arg.var p1.fst, ())) fun p2 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p2.fst, Arg.imm 24#64, ())) fun p3 =>
            Expr.load i64 (Arg.var p3.fst) k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, lift2, vals, Arg.val]
  rw [vkPoly_bv64_mul_stride hPtr curH 48 (by decide)]
  exact ⟨v, h, hk⟩

public theorem brep_vk_check_shell_fl_wp (Γ : Env) :
    ∀ xs m Q X, brepVkCheckShellFlSpec xs m Q X →
      Func.wp Γ brep_vk_check_shell_fl.body xs m Q X := by
  dsimp only [brep_vk_check_shell_fl]
  rintro ⟨hdrPtr, bufsPtr, ⟨⟩⟩ m Q X ⟨sh, caps, hRo, _, hQ⟩
  rcases hRo with ⟨_, _, fPtr, lPtr, hPtr, hHdr, _, _, _, _, _,
    _, _, _, _, lbf, _, lbl, _, lbh, _,
    _, _, hFLen, hLLen, hHLen, _, _, hFRo, hLRo, hHRo⟩
  rcases hHdr with ⟨_, hns64, hnf64, hnl64, hnh64, _, _, _, _, lh1, lh2, lh3, lh4, _, _, _⟩
  have hF : ¬ VkPolyShellFlWf sh → Q (6#64, ()) m := fun hN =>
    hQ 6#64 (Or.inr rfl) ⟨fun h => absurd h (by decide), fun h => absurd h hN⟩
  have hOk : VkPolyShellFlWf sh → Q (1#64, ()) m := fun hG =>
    hQ 1#64 (Or.inl rfl) ⟨fun _ => hG, fun _ => rfl⟩
  dsimp only [Func.wp, brep_vk_check_shell_fl_body]
  sym =>
  fsteps_nogrp; ftactic => apply vkPoly_wp_load64 lh1
  fsteps_nogrp; ftactic => apply vkPoly_wp_load64 lh2
  fsteps_nogrp; ftactic => apply vkPoly_wp_load64 lh3
  fsteps_nogrp; ftactic => apply vkPoly_wp_load64 lh4
  fsteps_nogrp; ftactic => apply vkPoly_wp_load64 lbf
  fsteps_nogrp; ftactic => apply vkPoly_wp_load64 lbl
  fsteps_nogrp; ftactic => apply vkPoly_wp_load64 lbh
  ftactic =>
  clear lh1 lh2 lh3 lh4 lbf lbl lbh
  floop_inv
    (inv := fun (sumL, i, ()) ml => m = ml ∧ i.toNat ≤ sh.hdr.nFaces ∧
      sumL.toNat ≤ sh.hdr.nLoops ∧
      sumL.toNat = (sh.faces.take i.toNat).foldl (fun acc fc => acc + fc.nLoops) 0 ∧
      ∀ f (hf : f < sh.faces.length), f < i.toNat →
        let fc := sh.faces[f]'hf
        fc.surfId < sh.hdr.nSurfs ∧ 1 ≤ fc.nLoops ∧ fc.firstLoop ≤ sh.hdr.nLoops ∧
        fc.nLoops ≤ sh.hdr.nLoops - fc.firstLoop ∧ fc.topoTag < 2 ^ 64 ∧
        (sh.loops.getD fc.firstLoop default).isHole = 0 ∧
        ∀ k, k < fc.nLoops → (sh.loops.getD (fc.firstLoop + k) default).faceId = f)
    (μ := fun (_, i, ()) => sh.hdr.nFaces - i.toNat)
  · fjump; exact ⟨rfl, Nat.zero_le _, Nat.zero_le _, rfl,
      fun _ _ hf => False.elim (Nat.not_lt_zero _ hf)⟩
  rename_i ihF hiLeF hSumLLe hSumLEq hFPrev
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hiLt := wf_lt_idx hnf64 (by assumption)
      have hiFL : i.toNat < sh.faces.length := by omega
      have ⟨sid64, flp64, nlc64, tag64, lsid, lflp, lnlc, _⟩ := hFRo i.toNat hiFL
      sym =>
      ftactic => apply wf_ld0 (by decide) lsid
      fsteps_nogrp; ftactic => apply wf_ld (by decide) lflp
      fsteps_nogrp; ftactic => apply wf_ld (by decide) lnlc
      fsteps_nogrp
      · ftactic => exact hF (wf_fail_ge sid64 hns64 (by assumption) fun h => (h.1 i.toNat hiFL).1)
      · ftactic => exact hF (wf_fail_n0 nlc64 (by assumption) fun h => (h.1 i.toNat hiFL).2.1)
      · ftactic =>
          exact hF (wf_fail_gt flp64 hnl64 (by assumption) fun h => (h.1 i.toNat hiFL).2.2.1)
      · ftactic =>
          exact hF (wf_fail_sub hnl64 flp64 nlc64 (wf_le_nlt flp64 hnl64 (by assumption))
            (by assumption) fun h => (h.1 i.toNat hiFL).2.2.2.1)
      · ftactic =>
          exact hF (wf_fail_sub_bv hnl64 nlc64 hSumLLe (by assumption) fun hFl => by
            have hTakeLe := wf_foldl_take_le (fun fc : VkPolyFaceModel => fc.nLoops)
              sh.faces (i.toNat + 1)
            rw [wf_foldl_take_succ (fun fc : VkPolyFaceModel => fc.nLoops) sh.faces hiFL,
                ← hSumLEq] at hTakeLe
            have hSumEq : vkPolySumFaceLoops sh.faces = sh.hdr.nLoops := hFl.2.1
            unfold vkPolySumFaceLoops at hSumEq; omega)
      ftactic =>
      have hSidLt := wf_lt_nle sid64 hns64 (by assumption)
      have hNlcPos := wf_ne0 nlc64 (by assumption)
      have hFlpLe := wf_le_nlt flp64 hnl64 (by assumption)
      have hNlcLe := wf_le_sub hnl64 flp64 nlc64 hFlpLe (by assumption)
      have hSumLNextLe := wf_le_sub_bv hnl64 nlc64 hSumLLe (by assumption)
      have ⟨_, _, _, ish64, _, _, _, lish⟩ := hLRo (sh.faces[i.toNat]'hiFL).firstLoop (by omega)
      apply wf_ld_nat (by decide) flp64 lish
      sym =>
      fsteps_nogrp
      · ftactic =>
          exact hF (wf_fail_getD_nat sh.loops (b := 0) (by omega) (·.isHole) ish64 (by decide)
            (by assumption) fun h => (h.1 i.toNat hiFL).2.2.2.2.2.1)
      ftactic =>
      have hFirstOuter :=
        wf_getD_eq_nat sh.loops (b := 0) (by omega) (·.isHole) ish64 (by decide) (by assumption)
      floop_inv
        (inv := fun (k, ()) ml => m = ml ∧ k.toNat ≤ (sh.faces[i.toNat]'hiFL).nLoops ∧
          ∀ r, r < k.toNat →
            (sh.loops.getD ((sh.faces[i.toNat]'hiFL).firstLoop + r) default).faceId = i.toNat)
        (μ := fun (k, ()) => (sh.faces[i.toNat]'hiFL).nLoops - k.toNat)
      · fjump; exact ⟨rfl, Nat.zero_le _, fun _ hr => False.elim (Nat.not_lt_zero _ hr)⟩
      rename_i ihFk hkLe hFkPrev
      sym =>
      fsteps_nogrp
      · ftactic =>
          have hkLt := wf_lt_idx nlc64 (by assumption)
          have ⟨lfid64, _, _, _, llfid, _, _, _⟩ :=
            hLRo ((sh.faces[i.toNat]'hiFL).firstLoop + k.toNat) (by omega)
          sym =>
          ftactic => apply wf_ld_add0 (by decide) flp64 (by omega) llfid
          fsteps_nogrp
          · ftactic =>
              exact hF (wf_fail_getD_idx sh.loops (by omega) (·.faceId) lfid64 (by assumption)
                fun h => (h.1 i.toNat hiFL).2.2.2.2.2.2 k.toNat hkLt)
          · ftactic => exact wf_inc_dec hkLt nlc64
          ftactic => exact ⟨rfl, wf_inc_le hkLt nlc64, wf_step_nat hkLt nlc64 hFkPrev
            (wf_getD_eq_idx sh.loops (by omega) (·.faceId) lfid64 (by assumption))⟩
      · ftactic => exact wf_inc_dec hiLt hnf64
      ftactic =>
      have hkEq := wf_eq_idx_end nlc64 hkLe (by assumption)
      have hAddSumL := wf_add_bv_toNat (s := sumL) nlc64 (by omega)
      have hIncI := vkPoly_bv64_add1_toNat (x := i) (by omega)
      exact ⟨rfl, wf_inc_le hiLt hnf64, by rw [hAddSumL]; exact hSumLNextLe,
        by rw [hAddSumL, hIncI, wf_foldl_take_succ (fun fc : VkPolyFaceModel => fc.nLoops)
             sh.faces hiFL, ← hSumLEq],
        wf_step_fin hiFL (hFLen ▸ hnf64) hFPrev
          ⟨hSidLt, hNlcPos, hFlpLe, hNlcLe, tag64, hFirstOuter, fun r hr => hFkPrev r (hkEq ▸ hr)⟩⟩
  · ftactic =>
      have hiEqF := wf_eq_idx_end hnf64 hiLeF (by assumption)
      have hSumFTot : sumL.toNat = vkPolySumFaceLoops sh.faces := by
        unfold vkPolySumFaceLoops
        rw [hSumLEq, hiEqF, ← hFLen, List.take_length]
      apply hF; intro hFl
      have hNe : sumL ≠ BitVec.ofNat 64 sh.hdr.nLoops := by assumption
      exact hNe (BitVec.eq_of_toNat_eq (by
        rw [vkPoly_bv64_ofNat_toNat hnl64, hSumFTot]; exact hFl.2.1))
  ftactic =>
  have hiEqF := wf_eq_idx_end hnf64 hiLeF (by assumption)
  have hSumFTot : sumL.toNat = vkPolySumFaceLoops sh.faces := by
    unfold vkPolySumFaceLoops
    rw [hSumLEq, hiEqF, ← hFLen, List.take_length]
  have hSumFOk : vkPolySumFaceLoops sh.faces = sh.hdr.nLoops := by
    have hEq : sumL = BitVec.ofNat 64 sh.hdr.nLoops := by assumption
    have ht := congrArg BitVec.toNat hEq
    rwa [vkPoly_bv64_ofNat_toNat hnl64, hSumFTot] at ht
  clear fPtr hFRo hns64 hSumFTot ihF hiLeF hSumLLe hSumLEq
  floop_inv
    (inv := fun (i, sumH, ()) ml => m = ml ∧ i.toNat ≤ sh.hdr.nLoops ∧
      sumH.toNat ≤ sh.hdr.nHes ∧
      sumH.toNat = (sh.loops.take i.toNat).foldl (fun acc lp => acc + lp.nHes) 0 ∧
      ∀ l (hl : l < sh.loops.length), l < i.toNat →
        let lp := sh.loops[l]'hl
        lp.faceId < sh.hdr.nFaces ∧ 2 ≤ lp.nHes ∧ lp.firstHe ≤ sh.hdr.nHes ∧
        lp.nHes ≤ sh.hdr.nHes - lp.firstHe ∧ lp.isHole ≤ 1 ∧
        (∀ k, k < lp.nHes → (sh.hes.getD (lp.firstHe + k) default).loopId = l) ∧
        VkPolyLoopSingleCycle sh.hes sh.hdr.nHes lp.firstHe lp.nHes)
    (μ := fun (i, _, ()) => sh.hdr.nLoops - i.toNat)
  · fjump; exact ⟨rfl, Nat.zero_le _, Nat.zero_le _, rfl,
      fun _ _ hl => False.elim (Nat.not_lt_zero _ hl)⟩
  rename_i ihL hiLeL hSumHLe hSumHEq hLPrev
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hiLt := wf_lt_idx hnl64 (by assumption)
      have hiLL : i.toNat < sh.loops.length := by omega
      have ⟨fid64, fhe64, nhc64, ish64, lfid, lfhe, lnhc, lish⟩ := hLRo i.toNat hiLL
      sym =>
      ftactic => apply wf_ld0 (by decide) lfid
      fsteps_nogrp; ftactic => apply wf_ld (by decide) lfhe
      fsteps_nogrp; ftactic => apply wf_ld (by decide) lnhc
      fsteps_nogrp; ftactic => apply wf_ld (by decide) lish
      fsteps_nogrp
      · ftactic =>
          exact hF (wf_fail_ge fid64 hnf64 (by assumption) fun h => (h.2.2.1 i.toNat hiLL).1)
      · ftactic =>
          exact hF (wf_fail_lt nhc64 (by decide) (by assumption)
            fun h => (h.2.2.1 i.toNat hiLL).2.1)
      · ftactic =>
          exact hF (wf_fail_gt fhe64 hnh64 (by assumption) fun h => (h.2.2.1 i.toNat hiLL).2.2.1)
      · ftactic =>
          exact hF (wf_fail_sub hnh64 fhe64 nhc64 (wf_le_nlt fhe64 hnh64 (by assumption))
            (by assumption) fun h => (h.2.2.1 i.toNat hiLL).2.2.2.1)
      · ftactic =>
          exact hF (wf_fail_gt ish64 (by decide) (by assumption) fun h =>
            (h.2.2.1 i.toNat hiLL).2.2.2.2.1)
      · ftactic =>
          exact hF (wf_fail_sub_bv hnh64 nhc64 hSumHLe (by assumption) fun hFl => by
            have hTakeLe := wf_foldl_take_le (fun lp : VkPolyLoopModel => lp.nHes)
              sh.loops (i.toNat + 1)
            rw [wf_foldl_take_succ (fun lp : VkPolyLoopModel => lp.nHes) sh.loops hiLL,
                ← hSumHEq] at hTakeLe
            have hSumEq : vkPolySumLoopHes sh.loops = sh.hdr.nHes := hFl.2.2.2
            unfold vkPolySumLoopHes at hSumEq; omega)
      ftactic =>
      have hFidLt := wf_lt_nle fid64 hnf64 (by assumption)
      have hNhcGe2 : 2 ≤ (sh.loops[i.toNat]'hiLL).nHes :=
        wf_le_nlt (by decide) nhc64 (by assumption)
      have hFheLe := wf_le_nlt fhe64 hnh64 (by assumption)
      have hNhcLe := wf_le_sub hnh64 fhe64 nhc64 hFheLe (by assumption)
      have hIshLe1 : (sh.loops[i.toNat]'hiLL).isHole ≤ 1 :=
        wf_le_nlt ish64 (by decide) (by assumption)
      have hSumHNextLe := wf_le_sub_bv hnh64 nhc64 hSumHLe (by assumption)
      floop_inv
        (inv := fun (k, ()) ml => m = ml ∧ k.toNat ≤ (sh.loops[i.toNat]'hiLL).nHes ∧
          ∀ r, r < k.toNat →
            (sh.hes.getD ((sh.loops[i.toNat]'hiLL).firstHe + r) default).loopId = i.toNat)
        (μ := fun (k, ()) => (sh.loops[i.toNat]'hiLL).nHes - k.toNat)
      · fjump; exact ⟨rfl, Nat.zero_le _, fun _ hr => False.elim (Nat.not_lt_zero _ hr)⟩
      rename_i ihLk hkLe hLkPrev
      sym =>
      fsteps_nogrp
      · ftactic =>
          have hkLt := wf_lt_idx nhc64 (by assumption)
          have ⟨_, _, _, _, _, hlid64, _, _, _, _, _, llid⟩ :=
            hHRo ((sh.loops[i.toNat]'hiLL).firstHe + k.toNat) (by omega)
          sym =>
          ftactic => apply wf_ld_add (by decide) fhe64 (by omega) llid
          fsteps_nogrp
          · ftactic =>
              exact hF (wf_fail_getD_idx sh.hes (by omega) (·.loopId) hlid64 (by assumption)
                fun h => (h.2.2.1 i.toNat hiLL).2.2.2.2.2.1 k.toNat hkLt)
          · ftactic => exact wf_inc_dec hkLt nhc64
          ftactic => exact ⟨rfl, wf_inc_le hkLt nhc64, wf_step_nat hkLt nhc64 hLkPrev
            (wf_getD_eq_idx sh.hes (by omega) (·.loopId) hlid64 (by assumption))⟩
      ftactic =>
      have hkEq := wf_eq_idx_end nhc64 hkLe (by assumption)
      floop_inv
        (inv := fun (k, curH, ()) ml => m = ml ∧ k.toNat ≤ (sh.loops[i.toNat]'hiLL).nHes ∧
          curH.toNat = vkPolyHeWalk sh.hes (sh.loops[i.toNat]'hiLL).firstHe k.toNat ∧
          curH.toNat < sh.hdr.nHes ∧
          ∀ r, r < k.toNat →
            let cur := vkPolyHeWalk sh.hes (sh.loops[i.toNat]'hiLL).firstHe r
            (0 < r → cur ≠ (sh.loops[i.toNat]'hiLL).firstHe) ∧
            (sh.hes.getD cur default).next < sh.hdr.nHes)
        (μ := fun (k, _, ()) => (sh.loops[i.toNat]'hiLL).nHes - k.toNat)
      · fjump
        have hFheTN : (BitVec.ofNat 64 (sh.loops[i.toNat]'hiLL).firstHe).toNat =
            (sh.loops[i.toNat]'hiLL).firstHe := vkPoly_bv64_ofNat_toNat fhe64
        exact ⟨rfl, Nat.zero_le _, hFheTN, by rw [hFheTN]; omega,
          fun _ hr => False.elim (Nat.not_lt_zero _ hr)⟩
      rename_i ihLc hkLeC hCurEq hCurLt hLcPrev
      sym =>
      fsteps_nogrp
      · ftactic =>
          have hkLtC := wf_lt_idx nhc64 (by assumption)
          intro Js ⟨hJs, _⟩
          suffices hCont : (0 < k.toNat →
              vkPolyHeWalk sh.hes (sh.loops[i.toNat]'hiLL).firstHe k.toNat ≠
                (sh.loops[i.toNat]'hiLL).firstHe) → Js.1 () m by
            apply wf_cmp_jnz
            · intro hcKPos
              have hkPos : 0 < k.toNat := by
                have h1 : (0#64 : BitVec 64).toNat < k.toNat := by
                  simpa [liftCmp, CmpOp.evalBits, BitVec.ult] using hcKPos
                simpa using h1
              apply wf_cmp_vv_jnz
              · intro hcEqF
                have hEqF : curH = BitVec.ofNat 64 (sh.loops[i.toNat]'hiLL).firstHe := by
                  simpa [liftCmp, CmpOp.evalBits] using hcEqF
                apply hF; intro hFl
                have hSc := (hFl.2.2.1 i.toNat hiLL).2.2.2.2.2.2.1 k.toNat hkLtC
                have hEqN : curH.toNat = (sh.loops[i.toNat]'hiLL).firstHe := by
                  have ht := congrArg BitVec.toNat hEqF
                  rwa [vkPoly_bv64_ofNat_toNat fhe64] at ht
                exact hSc.1 hkPos (hCurEq.symm.trans hEqN)
              · intro hcNeF
                have hNeF : curH ≠ BitVec.ofNat 64 (sh.loops[i.toNat]'hiLL).firstHe := by
                  simpa [liftCmp, CmpOp.evalBits] using hcNeF
                apply hCont; intro _ hEqW
                exact hNeF (BitVec.eq_of_toNat_eq (by
                  rw [vkPoly_bv64_ofNat_toNat fhe64, hCurEq, hEqW]))
            · intro hcK0
              have hk0 : k.toNat = 0 := by
                have h1 : ¬ (0#64 : BitVec 64).toNat < k.toNat := by
                  simpa [liftCmp, CmpOp.evalBits, BitVec.ult] using hcK0
                have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
                omega
              apply hCont; intro hkPos _; omega
          intro hNoPrem
          apply hJs; dsimp only
          have hCurHL : curH.toNat < sh.hes.length := by omega
          have ⟨_, _, _, nx64, _, _, _, _, _, lnx, _, _⟩ := hHRo curH.toNat hCurHL
          apply wf_ld_next_step lnx
          apply wf_cmp_vv_jnz
          · intro hcGe
            have hGe : sh.hdr.nHes ≤ (sh.hes[curH.toNat]'hCurHL).next := by
              have h1 : (BitVec.ofNat 64 sh.hdr.nHes).toNat ≤
                  (BitVec.ofNat 64 (sh.hes[curH.toNat]'hCurHL).next).toNat := by
                simpa [liftCmp, CmpOp.evalBits, BitVec.ule] using hcGe
              rw [vkPoly_bv64_ofNat_toNat nx64, vkPoly_bv64_ofNat_toNat hnh64] at h1; omega
            apply hF; intro hFl
            have hSc := ((hFl.2.2.1 i.toNat hiLL).2.2.2.2.2.2.1 k.toNat hkLtC).2
            rw [← hCurEq, vkPoly_getD_eq sh.hes hCurHL] at hSc; omega
          · intro hcLt
            have hNxLt : (sh.hes[curH.toNat]'hCurHL).next < sh.hdr.nHes := by
              have h1 : ¬ (BitVec.ofNat 64 sh.hdr.nHes).toNat ≤
                  (BitVec.ofNat 64 (sh.hes[curH.toNat]'hCurHL).next).toNat := by
                simpa [liftCmp, CmpOp.evalBits, BitVec.ule] using hcLt
              rw [vkPoly_bv64_ofNat_toNat nx64, vkPoly_bv64_ofNat_toNat hnh64] at h1; omega
            have hNxTN : (BitVec.ofNat 64 (sh.hes[curH.toNat]'hCurHL).next).toNat =
                (sh.hes[curH.toNat]'hCurHL).next := vkPoly_bv64_ofNat_toNat nx64
            have hIncK := vkPoly_bv64_add1_toNat (x := k) (by omega)
            have hWalkNext : vkPolyHeWalk sh.hes (sh.loops[i.toNat]'hiLL).firstHe (k + 1).toNat =
                (sh.hes[curH.toNat]'hCurHL).next := by
              rw [hIncK]; simp only [vkPolyHeWalk, ← hCurEq, vkPoly_getD_eq sh.hes hCurHL]
            dsimp only [wp, Op.wp, OpCode.wp, lift2, vals, Arg.val]
            exact ihLc (k + 1, BitVec.ofNat 64 (sh.hes[curH.toNat]'hCurHL).next, ()) m
              (wf_inc_dec hkLtC nhc64)
              ⟨rfl, wf_inc_le hkLtC nhc64, by rw [hNxTN, hWalkNext], by rw [hNxTN]; exact hNxLt,
                wf_step_nat hkLtC nhc64 hLcPrev
                  ⟨hNoPrem, by rw [← hCurEq, vkPoly_getD_eq sh.hes hCurHL]; exact hNxLt⟩⟩
      · ftactic =>
          have hkEqC := wf_eq_idx_end nhc64 hkLeC (by assumption)
          apply hF; intro hFl
          have hEnd := (hFl.2.2.1 i.toNat hiLL).2.2.2.2.2.2.2
          have hNe : curH ≠ BitVec.ofNat 64 (sh.loops[i.toNat]'hiLL).firstHe := by assumption
          exact hNe (BitVec.eq_of_toNat_eq (by
            rw [vkPoly_bv64_ofNat_toNat fhe64, hCurEq, hkEqC]; exact hEnd))
      · ftactic => exact wf_inc_dec hiLt hnl64
      ftactic =>
      have hkEqC := wf_eq_idx_end nhc64 hkLeC (by assumption)
      have hEndOk : vkPolyHeWalk sh.hes (sh.loops[i.toNat]'hiLL).firstHe
          (sh.loops[i.toNat]'hiLL).nHes = (sh.loops[i.toNat]'hiLL).firstHe := by
        have hEq : curH = BitVec.ofNat 64 (sh.loops[i.toNat]'hiLL).firstHe := by assumption
        have ht := congrArg BitVec.toNat hEq
        rw [vkPoly_bv64_ofNat_toNat fhe64, hCurEq, hkEqC] at ht; exact ht
      have hAddSumH := wf_add_bv_toNat (s := sumH) nhc64 (by omega)
      have hIncI := vkPoly_bv64_add1_toNat (x := i) (by omega)
      exact ⟨rfl, wf_inc_le hiLt hnl64, by rw [hAddSumH]; exact hSumHNextLe,
        by rw [hAddSumH, hIncI, wf_foldl_take_succ (fun lp : VkPolyLoopModel => lp.nHes)
             sh.loops hiLL, ← hSumHEq],
        wf_step_fin hiLL (hLLen ▸ hnl64) hLPrev
          ⟨hFidLt, hNhcGe2, hFheLe, hNhcLe, hIshLe1, fun r hr => hLkPrev r (hkEq ▸ hr),
           ⟨fun r hr => hLcPrev r (hkEqC ▸ hr), hEndOk⟩⟩⟩
  · ftactic =>
      have hiEqL := wf_eq_idx_end hnl64 hiLeL (by assumption)
      have hSumHTot : sumH.toNat = vkPolySumLoopHes sh.loops := by
        unfold vkPolySumLoopHes
        rw [hSumHEq, hiEqL, ← hLLen, List.take_length]
      apply hF; intro hFl
      have hNe : sumH ≠ BitVec.ofNat 64 sh.hdr.nHes := by assumption
      exact hNe (BitVec.eq_of_toNat_eq (by
        rw [vkPoly_bv64_ofNat_toNat hnh64, hSumHTot]; exact hFl.2.2.2))
  ftactic =>
  have hiEqL := wf_eq_idx_end hnl64 hiLeL (by assumption)
  have hSumHTot : sumH.toNat = vkPolySumLoopHes sh.loops := by
    unfold vkPolySumLoopHes
    rw [hSumHEq, hiEqL, ← hLLen, List.take_length]
  have hSumHOk : vkPolySumLoopHes sh.loops = sh.hdr.nHes := by
    have hEq : sumH = BitVec.ofNat 64 sh.hdr.nHes := by assumption
    have ht := congrArg BitVec.toNat hEq
    rwa [vkPoly_bv64_ofNat_toNat hnh64, hSumHTot] at ht
  exact hOk ⟨fun f hf => hFPrev f hf (by omega), hSumFOk,
             fun l hl => hLPrev l hl (by omega), hSumHOk⟩

/-! ## 4. `9d`: `brep_vk_check_shell_he_wp` -/

private def VkHeOkAt (sh : VkPolyShellModel) (h : Nat) (hh : h < sh.hes.length) : Prop :=
  let he := sh.hes[h]'hh
  he.v0 < sh.hdr.nVerts ∧ he.v1 < sh.hdr.nVerts ∧ he.v0 ≠ he.v1 ∧
  he.loopId < sh.hdr.nLoops ∧ he.twin < sh.hdr.nHes ∧ he.twin ≠ h ∧
  he.next < sh.hdr.nHes ∧ he.next ≠ h ∧ he.prev < sh.hdr.nHes ∧ he.prev ≠ h ∧
  let tw := sh.hes.getD he.twin default
  let nx := sh.hes.getD he.next default
  let pv := sh.hes.getD he.prev default
  tw.twin = h ∧ tw.v0 = he.v1 ∧ tw.v1 = he.v0 ∧
  nx.prev = h ∧ pv.next = h ∧ nx.v0 = he.v1 ∧ nx.loopId = he.loopId

public theorem brep_vk_check_shell_he_wp (Γ : Env) :
    ∀ xs m Q X, brepVkCheckShellHeSpec xs m Q X →
      Func.wp Γ brep_vk_check_shell_he.body xs m Q X := by
  dsimp only [brep_vk_check_shell_he]
  rintro ⟨hdrPtr, bufsPtr, ⟨⟩⟩ m Q X ⟨sh, caps, hRo, _, hQ⟩
  rcases hRo with ⟨_, _, _, _, hPtr, hHdr, _, _, _, _, _,
    _, _, _, _, _, _, _, _, lbh, _, _, _, _, _, hHLen, _, _, _, _, hHRo⟩
  rcases hHdr with ⟨hnv64, _, _, hnl64, hnh64, _, _, _, lh0, _, _, lh3, lh4, _, _, _⟩
  have hF : ¬ VkPolyShellHeWf sh → Q (6#64, ()) m := fun hN =>
    hQ 6#64 (Or.inr rfl) ⟨fun h => absurd h (by decide), fun h => absurd h hN⟩
  have hOk : VkPolyShellHeWf sh → Q (1#64, ()) m := fun hG =>
    hQ 1#64 (Or.inl rfl) ⟨fun _ => hG, fun _ => rfl⟩
  dsimp only [Func.wp, brep_vk_check_shell_he_body]
  sym =>
  fsteps_nogrp; ftactic => apply vkPoly_wp_load64 lh0
  fsteps_nogrp; ftactic => apply vkPoly_wp_load64 lh3
  fsteps_nogrp; ftactic => apply vkPoly_wp_load64 lh4
  fsteps_nogrp; ftactic => apply vkPoly_wp_load64 lbh
  ftactic =>
  clear lh0 lh3 lh4 lbh
  floop_inv
    (inv := fun (i, ()) ml => m = ml ∧ i.toNat ≤ sh.hdr.nHes ∧
      ∀ h (hh : h < sh.hes.length), h < i.toNat → VkHeOkAt sh h hh)
    (μ := fun (i, ()) => sh.hdr.nHes - i.toNat)
  · fjump; exact ⟨rfl, Nat.zero_le _, fun _ _ hh => False.elim (Nat.not_lt_zero _ hh)⟩
  rename_i ihH hiLeH hHPrev
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hiLt := wf_lt_idx hnh64 (by assumption)
      have hiHL : i.toNat < sh.hes.length := by omega
      have ⟨v064, v164, tw64, nx64, pv64, lid64, lv0, lv1, ltw, lnx, lpv, llid⟩ :=
        hHRo i.toNat hiHL
      sym =>
      ftactic => apply wf_ld0 (by decide) lv0
      fsteps_nogrp; ftactic => apply wf_ld (by decide) lv1
      fsteps_nogrp; ftactic => apply wf_ld (by decide) ltw
      fsteps_nogrp; ftactic => apply wf_ld (by decide) lnx
      fsteps_nogrp; ftactic => apply wf_ld (by decide) lpv
      fsteps_nogrp; ftactic => apply wf_ld (by decide) llid
      fsteps_nogrp
      · ftactic => exact hF (wf_fail_ge v064 hnv64 (by assumption) fun h => (h i.toNat hiHL).1)
      · ftactic => exact hF (wf_fail_ge v164 hnv64 (by assumption) fun h => (h i.toNat hiHL).2.1)
      · ftactic =>
          exact hF fun h =>
            (h i.toNat hiHL).2.2.1 ((vkPoly_bv64_nat_eq_iff v064 v164).mp (by assumption))
      · ftactic =>
          exact hF (wf_fail_ge lid64 hnl64 (by assumption) fun h => (h i.toNat hiHL).2.2.2.1)
      · ftactic =>
          exact hF (wf_fail_ge tw64 hnh64 (by assumption) fun h => (h i.toNat hiHL).2.2.2.2.1)
      · ftactic =>
          exact hF fun h => (h i.toNat hiHL).2.2.2.2.2.1 (wf_bv_eq_idx tw64 (by assumption))
      · ftactic =>
          exact hF (wf_fail_ge nx64 hnh64 (by assumption) fun h => (h i.toNat hiHL).2.2.2.2.2.2.1)
      · ftactic =>
          exact hF fun h => (h i.toNat hiHL).2.2.2.2.2.2.2.1 (wf_bv_eq_idx nx64 (by assumption))
      · ftactic =>
          exact hF (wf_fail_ge pv64 hnh64 (by assumption)
            fun h => (h i.toNat hiHL).2.2.2.2.2.2.2.2.1)
      · ftactic =>
          exact hF fun h => (h i.toNat hiHL).2.2.2.2.2.2.2.2.2.1 (wf_bv_eq_idx pv64 (by assumption))
      ftactic =>
      rename_i hcV0 hcV1 hcNeV hcLid hcTwLt hcTwNe hcNxLt hcNxNe hcPvLt
      have hv0Lt := wf_lt_nle v064 hnv64 hcV0
      have hv1Lt := wf_lt_nle v164 hnv64 hcV1
      have hv0Ne1 : (sh.hes[i.toNat]'hiHL).v0 ≠ (sh.hes[i.toNat]'hiHL).v1 := fun h =>
        hcNeV ((vkPoly_bv64_nat_eq_iff v064 v164).mpr h)
      have hlidLt := wf_lt_nle lid64 hnl64 hcLid
      have htwLt := wf_lt_nle tw64 hnh64 hcTwLt
      have hnxLt := wf_lt_nle nx64 hnh64 hcNxLt
      have hpvLt := wf_lt_nle pv64 hnh64 hcPvLt
      have htwNe := wf_bv_ne_idx tw64 hcTwNe
      have hnxNe := wf_bv_ne_idx nx64 hcNxNe
      have hpvNe := wf_bv_ne_idx pv64 hc
      have ⟨twV064, twV164, twTw64, _, _, _, ltwV0, ltwV1, ltwTw, _, _, _⟩ :=
        hHRo (sh.hes[i.toNat]'hiHL).twin (by omega)
      have ⟨nxV064, _, _, _, nxPv64, nxLid64, lnxV0, _, _, _, lnxPv, lnxLid⟩ :=
        hHRo (sh.hes[i.toNat]'hiHL).next (by omega)
      have ⟨_, _, _, pvNx64, _, _, _, _, _, lpvNx, _, _⟩ :=
        hHRo (sh.hes[i.toNat]'hiHL).prev (by omega)
      clear hcV0 hcV1 hcNeV hcLid hcTwLt hcTwNe hcNxLt hcNxNe hcPvLt hc lv0 lv1 ltw lnx lpv llid
      sym =>
      ftactic => apply wf_ld_nat (by decide) tw64 ltwTw
      fsteps_nogrp
      · ftactic =>
          exact hF (wf_fail_getD_idx sh.hes (by omega) (·.twin) twTw64 (by assumption)
            fun h => (h i.toNat hiHL).2.2.2.2.2.2.2.2.2.2.1)
      ftactic => apply wf_ld_nat0 (by decide) tw64 ltwV0
      fsteps_nogrp
      · ftactic =>
          exact hF (wf_fail_getD_nat sh.hes (by omega) (·.v0) twV064 v164 (by assumption)
            fun h => (h i.toNat hiHL).2.2.2.2.2.2.2.2.2.2.2.1)
      ftactic => apply wf_ld_nat (by decide) tw64 ltwV1
      fsteps_nogrp
      · ftactic =>
          exact hF (wf_fail_getD_nat sh.hes (by omega) (·.v1) twV164 v064 (by assumption)
            fun h => (h i.toNat hiHL).2.2.2.2.2.2.2.2.2.2.2.2.1)
      ftactic => apply wf_ld_nat (by decide) nx64 lnxPv
      fsteps_nogrp
      · ftactic =>
          exact hF (wf_fail_getD_idx sh.hes (by omega) (·.prev) nxPv64 (by assumption)
            fun h => (h i.toNat hiHL).2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      ftactic => apply wf_ld_nat (by decide) pv64 lpvNx
      fsteps_nogrp
      · ftactic =>
          exact hF (wf_fail_getD_idx sh.hes (by omega) (·.next) pvNx64 (by assumption)
            fun h => (h i.toNat hiHL).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      ftactic => apply wf_ld_nat0 (by decide) nx64 lnxV0
      fsteps_nogrp
      · ftactic =>
          exact hF (wf_fail_getD_nat sh.hes (by omega) (·.v0) nxV064 v164 (by assumption)
            fun h => (h i.toNat hiHL).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      ftactic => apply wf_ld_nat (by decide) nx64 lnxLid
      fsteps_nogrp
      · ftactic =>
          exact hF (wf_fail_getD_nat sh.hes (by omega) (·.loopId) nxLid64 lid64 (by assumption)
            fun h => (h i.toNat hiHL).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
      · ftactic => exact wf_inc_dec hiLt hnh64
      ftactic =>
      rename_i hcTwTw hcTwV0 hcTwV1 hcNxPv hcPvNx hcNxV0
      exact ⟨rfl, wf_inc_le hiLt hnh64, wf_step_fin hiHL (hHLen ▸ hnh64) hHPrev
        ⟨hv0Lt, hv1Lt, hv0Ne1, hlidLt, htwLt, htwNe, hnxLt, hnxNe, hpvLt, hpvNe,
          wf_getD_eq_idx sh.hes (by omega) (·.twin) twTw64 hcTwTw,
          wf_getD_eq_nat sh.hes (by omega) (·.v0) twV064 v164 hcTwV0,
          wf_getD_eq_nat sh.hes (by omega) (·.v1) twV164 v064 hcTwV1,
          wf_getD_eq_idx sh.hes (by omega) (·.prev) nxPv64 hcNxPv,
          wf_getD_eq_idx sh.hes (by omega) (·.next) pvNx64 hcPvNx,
          wf_getD_eq_nat sh.hes (by omega) (·.v0) nxV064 v164 hcNxV0,
          wf_getD_eq_nat sh.hes (by omega) (·.loopId) nxLid64 lid64 hc⟩⟩
  ftactic =>
  have hiEqH := wf_eq_idx_end hnh64 hiLeH (by assumption)
  exact hOk fun h hh => hHPrev h hh (by omega)

/-! ## 5. `9`: `brep_vk_check_shell_wf_wp` -/

private theorem wf_combine_parts {sh : VkPolyShellModel} {caps : VkPolyCaps} :
    (VkPolyShellHvWf sh caps ∧ VkPolyShellSurfsWf sh ∧
     VkPolyShellFlWf sh ∧ VkPolyShellHeWf sh) ↔
    (VkPolyShellWf sh ∧
     sh.hdr.nVerts ≤ caps.vCap ∧ sh.hdr.nSurfs ≤ caps.sCap ∧
     sh.hdr.nFaces ≤ caps.fCap ∧ sh.hdr.nLoops ≤ caps.lCap ∧ sh.hdr.nHes ≤ caps.heCap) := by
  constructor
  · rintro ⟨⟨a1, a2, a3, a4, a5, b1, b2, c1, b3, b4, c2, b5, b6, c3, b7, b8, c4, b9, b10, c5,
      d1, d2, e1, e2, f1, hv⟩, hs, ⟨hf, hsf, hl, hsl⟩, hh⟩
    exact ⟨⟨a1, a2, a3, a4, a5, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10,
      d1, d2, e1, e2, f1, hv, hs, hf, hl, hh, hsf, hsl⟩, c1, c2, c3, c4, c5⟩
  · rintro ⟨⟨a1, a2, a3, a4, a5, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10,
      d1, d2, e1, e2, f1, hv, hs, hf, hl, hh, hsf, hsl⟩, c1, c2, c3, c4, c5⟩
    exact ⟨⟨a1, a2, a3, a4, a5, b1, b2, c1, b3, b4, c2, b5, b6, c3, b7, b8, c4, b9, b10, c5,
      d1, d2, e1, e2, f1, hv⟩, hs, ⟨hf, hsf, hl, hsl⟩, hh⟩

public theorem brep_vk_check_shell_wf_wp (Γ : Env)
    (hHv : Γ.Has "brep_vk_check_shell_hv" brepVkCheckShellHvSpec)
    (hSu : Γ.Has "brep_vk_check_shell_surfs" brepVkCheckShellSurfsSpec)
    (hFl : Γ.Has "brep_vk_check_shell_fl" brepVkCheckShellFlSpec)
    (hHe : Γ.Has "brep_vk_check_shell_he" brepVkCheckShellHeSpec) :
    ∀ xs m Q X, brepVkCheckShellWfSpec xs m Q X →
      Func.wp Γ brep_vk_check_shell_wf.body xs m Q X := by
  dsimp only [brep_vk_check_shell_wf]
  rintro ⟨hdrPtr, bufsPtr, ⟨⟩⟩ m Q X ⟨sh, caps, hRo, hQ⟩
  have hFail : ¬ (VkPolyShellHvWf sh caps ∧ VkPolyShellSurfsWf sh ∧
      VkPolyShellFlWf sh ∧ VkPolyShellHeWf sh) → Q (6#64, ()) m := fun hN =>
    hQ 6#64 (Or.inr rfl)
      ⟨fun h => absurd h (by decide), fun h => False.elim (hN (wf_combine_parts.mpr h))⟩
  dsimp only [Func.wp, brep_vk_check_shell_wf_body]
  apply wp_call_of_spec; apply hHv
  refine ⟨sh, caps, hRo, fun rc1 hrc1 hIff1 => ?_⟩
  sym =>
  fsteps_nogrp
  · ftactic => exact hFail fun h => (by assumption : rc1 ≠ 1#64) (hIff1.mpr h.1)
  ftactic =>
  have hHvOk : VkPolyShellHvWf sh caps := hIff1.mp (by assumption)
  apply wp_call_of_spec; apply hSu
  refine ⟨sh, caps, hRo, hHvOk, fun rc2 hrc2 hIff2 => ?_⟩
  sym =>
  fsteps_nogrp
  · ftactic => exact hFail fun h => (by assumption : rc2 ≠ 1#64) (hIff2.mpr h.2.1)
  ftactic =>
  have hSuOk : VkPolyShellSurfsWf sh := hIff2.mp (by assumption)
  apply wp_call_of_spec; apply hFl
  refine ⟨sh, caps, hRo, hHvOk, fun rc3 hrc3 hIff3 => ?_⟩
  sym =>
  fsteps_nogrp
  · ftactic => exact hFail fun h => (by assumption : rc3 ≠ 1#64) (hIff3.mpr h.2.2.1)
  ftactic =>
  have hFlOk : VkPolyShellFlWf sh := hIff3.mp (by assumption)
  apply wp_call_of_spec; apply hHe
  refine ⟨sh, caps, hRo, hHvOk, fun rc4 hrc4 hIff4 => ?_⟩
  sym =>
  fsteps_nogrp
  ftactic =>
  apply hQ rc4 hrc4
  rw [← wf_combine_parts, hIff4]
  exact ⟨fun h4 => ⟨hHvOk, hSuOk, hFlOk, h4⟩, fun h => h.2.2.2⟩

#assert_std3 brep_vk_check_shell_hv_wp
#assert_std3 brep_vk_check_shell_surfs_wp
#assert_std3 brep_vk_check_shell_fl_wp
#assert_std3 brep_vk_check_shell_he_wp
#assert_std3 brep_vk_check_shell_wf_wp

end LeanQbe.T.Examples.BRep.Proofs
