/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.ShellExport
public import LeanQbe.T.Examples.BRep.Spec.ShellExport
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2 WP Proofs & Watertight Mesh Theorems for Stage 2b `ShellExport`
  (`BRep/Proofs/ShellExportWp.lean`)

Verifies all `3` pure-GPR dual-arch Stage-2b export guard functions in `BRep/Src/ShellExport.lean`
(`<= std3`, `0 sorry`, `#assert_std3`):
* `triMeshWatertight_zero_naked_edges`: every directed edge `(u, v)` has a unique
  oppositely-directed twin `(v, u)` in a fixed-point-free involution (zero naked edges!).
* `brep_check_export_loops_wp` (`1`)
* `brep_check_mesh_watertight_wp` (`2`)
* `brep_check_uv_tris_jacobian_wp` (`3`)
* `brepShellExportSegCert : SegCert brepTier0Specs brepShellExport_fns brepShellExportSpecs`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.ShellExport
open LeanQbe.T.Examples.BRep.Spec

/-! ## 1. Pure Topological Corollary: Zero Naked Edges (`<= std3`) -/

/-- A `TriMeshWatertight` mesh has **0 naked edges**: every directed half-edge `e` pairs with
a distinct oppositely-directed half-edge `tw ≠ e` in a different triangle whose own twin is `e`
with distinct opposite vertices (excluding 2-triangle pancakes), and every triangle has 3 distinct
in-bounds vertices (`0` degenerate triangles). -/
public theorem triMeshWatertight_zero_naked_edges {nVerts : Nat}
    {tris : List TriIdxModel} {twins : List Nat}
    (hW : TriMeshWatertight nVerts tris twins) :
    ∀ (e : Nat), e < 3 * tris.length →
      ∃ tw : Nat, tw < 3 * tris.length ∧ tw ≠ e ∧ twins.getD tw 0 = e ∧
        triHeSrc (tris.getD (tw / 3) default) (tw % 3) =
          triHeDst (tris.getD (e / 3) default) (e % 3) ∧
        triHeDst (tris.getD (tw / 3) default) (tw % 3) =
          triHeSrc (tris.getD (e / 3) default) (e % 3) := by
  intro e he
  obtain ⟨hLt, hNe, _, hInv, hSD, hDS, _⟩ := hW.2.2.2.2.2 e he
  exact ⟨twins.getD e 0, hLt, hNe, hInv, hSD, hDS⟩

#assert_std3 triMeshWatertight_zero_naked_edges

/-! ## 2. Private Load, Loop, Join & BitVec Helpers -/

private theorem wp_load32_se {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 32} {k : BitVec 32 → Expr Val Cont rs}
    (h : loadVal m i32 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i32 (Arg.var a) k) m := ⟨v, h, hk⟩

private theorem wp_load64_se {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a) k) m := ⟨v, h, hk⟩

private theorem wp_loop_i64_pure {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [[i64]] → Blocks Val Cont rs [[i64]]}
    {entry : Tup Cont [[i64]] → Expr Val Cont rs}
    (n : Nat) (Inv : BitVec 64 → Prop)
    (hentry : ∀ J : Cont [i64], (∀ i, Inv i → J (i, ()) m) →
      wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont [i64]) (i : BitVec 64), Inv i →
      (∀ i', n - i'.toNat < n - i.toNat → Inv i' → J (i', ()) m) →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (i, ())) m) :
    wp Γ Q X (.group (sig := [[i64]]) bodies entry) m :=
  wp_while_record_pure (ts := [i64]) (α := BitVec 64) (fun i => (i, ()))
    (fun i => n - i.toNat) Inv hentry hbody

private theorem wp_join_pure0 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [[]] → Blocks Val Cont rs [[]]}
    {entry : Tup Cont [[]] → Expr Val Cont rs}
    (P : Prop)
    (hbody : ∀ (J : Cont []), P → wp Γ Q X (Blocks.get (bodies (J, ())) .here ()) m)
    (hentry : ∀ (J : Cont []), (P → J () m) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[]]) bodies entry) m :=
  wp_join_state_pure (α := Unit) (fun _ => ()) (fun _ => P)
    (fun J _ hP => hbody J hP) (fun J hJ => hentry J fun hP => hJ () hP)

private theorem wp_join_pure3 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [[i64, i64, i64]] → Blocks Val Cont rs [[i64, i64, i64]]}
    {entry : Tup Cont [[i64, i64, i64]] → Expr Val Cont rs}
    (P : BitVec 64 → BitVec 64 → BitVec 64 → Prop)
    (hbody : ∀ (J : Cont [i64, i64, i64]) (a b c : BitVec 64), P a b c →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (a, b, c, ())) m)
    (hentry : ∀ (J : Cont [i64, i64, i64]), (∀ a b c, P a b c → J (a, b, c, ()) m) →
      wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[i64, i64, i64]]) bodies entry) m :=
  wp_join_state_pure (α := BitVec 64 × BitVec 64 × BitVec 64)
    (fun (a, b, c) => (a, b, c, ())) (fun (a, b, c) => P a b c)
    (fun J (a, b, c) hP => hbody J a b c hP)
    (fun J hJ => hentry J fun a b c hP => hJ (a, b, c) hP)

private theorem wp_jnz_ult64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {e1 e2 : Expr Val Cont rs}
    (ht : a.toNat < b.toNat → wp Γ Q X e1 m)
    (hf : b.toNat ≤ a.toNat → wp Γ Q X e2 m) :
    wp Γ Q X (.jnz (.var (a.ult b)) e1 e2) m :=
  ⟨fun h => ht (BitVec.ult_iff_toNat_lt.mp h),
   fun h => hf (Nat.le_of_not_lt fun hlt =>
     Bool.noConfusion (h.symm.trans (BitVec.ult_iff_toNat_lt.mpr hlt)))⟩

private theorem wp_jnz_eq64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {e1 e2 : Expr Val Cont rs}
    (ht : a = b → wp Γ Q X e1 m) (hf : a ≠ b → wp Γ Q X e2 m) :
    wp Γ Q X (.jnz (.var (a == b)) e1 e2) m :=
  ⟨fun h => ht (beq_iff_eq.mp h), fun h => hf (beq_eq_false_iff_ne.mp h)⟩

private theorem wp_jnz_ne64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {e1 e2 : Expr Val Cont rs}
    (ht : a ≠ b → wp Γ Q X e1 m) (hf : a = b → wp Γ Q X e2 m) :
    wp Γ Q X (.jnz (.var (a != b)) e1 e2) m :=
  ⟨fun h => ht (bne_iff_ne.mp h), fun h => hf (bne_eq_false_iff_eq.mp h)⟩

private theorem bv64_ofNat_toNat_se (n : Nat) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

private theorem bv32_zext64_toNat_se (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = n := by
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (Nat.lt_trans hn (by decide))]

private theorem bv64_mul_eq (base i : BitVec 64) (c : Nat) :
    base + i * BitVec.ofNat 64 c = base + BitVec.ofNat 64 (c * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mul_comm,
    Nat.mod_mul_mod]

private theorem bv64_mul16_eq (base i : BitVec 64) :
    base + i * (16 : BitVec 64) = base + BitVec.ofNat 64 (16 * i.toNat) :=
  bv64_mul_eq base i 16

private theorem bv64_mul4_eq (base i : BitVec 64) :
    base + i * (4 : BitVec 64) = base + BitVec.ofNat 64 (4 * i.toNat) :=
  bv64_mul_eq base i 4

private theorem bv64_mul48_eq (base i : BitVec 64) :
    base + i * (48 : BitVec 64) = base + BitVec.ofNat 64 (48 * i.toNat) :=
  bv64_mul_eq base i 48

private theorem bv64_add1_toNat_se (i : BitVec 64) {n : Nat}
    (hi : i.toNat < n) (hn : n < 2 ^ 64) : (i + 1#64).toNat = i.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hi hn)]

private theorem nat_sub_step_se {n : Nat} {i : BitVec 64}
    (hi : i.toNat < n) (hn : n < 2 ^ 64) : n - (i + 1#64).toNat < n - i.toNat := by
  rw [bv64_add1_toNat_se i hi hn]
  exact Nat.sub_lt_sub_left hi (Nat.lt_succ_self _)

private theorem nat_le_succ_of_lt_se {n : Nat} {i : BitVec 64}
    (hi : i.toNat < n) (hn : n < 2 ^ 64) : (i + 1#64).toNat ≤ n := by
  rw [bv64_add1_toNat_se i hi hn]; exact hi

private theorem nat_pos_of_bv64_ne0 {n : Nat} (h : BitVec.ofNat 64 n ≠ 0#64) : 0 < n :=
  Nat.pos_of_ne_zero fun h0 => h (by subst h0; rfl)

private theorem prev_extend_se {P : Nat → Prop} {i : BitVec 64} {n : Nat}
    (hi : i.toNat < n) (hn : n < 2 ^ 64)
    (hPrev : ∀ k < i.toNat, P k) (hCur : P i.toNat) :
    ∀ k < (i + 1#64).toNat, P k := by
  intro k hk
  rw [bv64_add1_toNat_se i hi hn] at hk
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
  · exact hPrev k hlt
  · exact hCur

private theorem prev_extend_off_se {P : Nat → Prop} {base : Nat} {k : BitVec 64} {bound : Nat}
    (hk : k.toNat < bound) (hb : bound < 2 ^ 64)
    (hPrev : ∀ e < base + k.toNat, P e) (hCur : P (base + k.toNat)) :
    ∀ e < base + (k + 1#64).toNat, P e := by
  intro e he
  rw [bv64_add1_toNat_se k hk hb, ← Nat.add_assoc] at he
  rcases Nat.lt_succ_iff_lt_or_eq.mp he with hlt | rfl
  · exact hPrev e hlt
  · exact hCur

private theorem zext32_eq_nat_se {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 64)
    (h : BitVec.zeroExtend 64 (BitVec.ofNat 32 a) = BitVec.ofNat 64 b) : a = b := by
  have h1 := congrArg BitVec.toNat h
  rw [bv32_zext64_toNat_se a ha, bv64_ofNat_toNat_se b hb] at h1; exact h1

private theorem zext32_ne_nat_se {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 64)
    (h : BitVec.zeroExtend 64 (BitVec.ofNat 32 a) ≠ BitVec.ofNat 64 b) : a ≠ b :=
  fun heq => h (BitVec.eq_of_toNat_eq (by
    rw [bv32_zext64_toNat_se a ha, bv64_ofNat_toNat_se b hb, heq]))

private theorem zext32_ne_to_nat_se {a b : Nat}
    (h : BitVec.zeroExtend 64 (BitVec.ofNat 32 a) ≠
      BitVec.zeroExtend 64 (BitVec.ofNat 32 b)) : a ≠ b :=
  fun he => h (by subst he; rfl)

private theorem bv64_ne_toNat_se {a b : BitVec 64} (h : a ≠ b) : a.toNat ≠ b.toNat :=
  fun heq => h (BitVec.eq_of_toNat_eq heq)

private theorem getD_eq_getElem_se {α : Type} [Inhabited α] (xs : List α) (i : Nat)
    (hi : i < xs.length) : xs.getD i default = xs[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

private theorem bv64_mul3_toNat_se (t : BitVec 64) (ht : t.toNat < 2 ^ 62) :
    (t * 3#64).toNat = 3 * t.toNat := by
  have hlt : t.toNat * 3 < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ht (by decide)) (by decide)
  rw [BitVec.toNat_mul, show (3#64 : BitVec 64).toNat = 3 from rfl,
    Nat.mod_eq_of_lt hlt, Nat.mul_comm]

private theorem bv64_mul3_add_bv_toNat_se (t k : BitVec 64) (ht : t.toNat < 2 ^ 61)
    (hk : k.toNat < 3) : (t * 3#64 + k).toNat = 3 * t.toNat + k.toNat := by
  have hlt : 3 * t.toNat + k.toNat < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add (Nat.mul_lt_mul_of_pos_left ht (by decide)) hk)
      (by decide)
  rw [BitVec.toNat_add, bv64_mul3_toNat_se t (Nat.lt_trans ht (by decide)), Nat.mod_eq_of_lt hlt]

private theorem bv64_mul3_add_toNat_se (t : BitVec 64) (c : Nat) (ht : t.toNat < 2 ^ 61)
    (hc : c < 3) : (t * 3#64 + BitVec.ofNat 64 c).toNat = 3 * t.toNat + c := by
  have hc64 : (BitVec.ofNat 64 c).toNat = c := bv64_ofNat_toNat_se c (Nat.lt_trans hc (by decide))
  rw [bv64_mul3_add_bv_toNat_se t (BitVec.ofNat 64 c) ht (hc64.symm ▸ hc), hc64]

private theorem mul3_succ_eq_se (t : BitVec 64) {n : Nat}
    (ht : t.toNat < n) (hn : n < 2 ^ 64) : 3 * (t + 1#64).toNat = 3 * t.toNat + 3 := by
  rw [bv64_add1_toNat_se t ht hn, Nat.mul_succ]

private theorem mul3_add_lt_se {t n k : Nat} (ht : t < n) (hk : k < 3) :
    3 * t + k < 3 * n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk (3 * t))
    (Nat.mul_succ 3 t ▸ Nat.mul_le_mul_left 3 ht)

private theorem nat_eq0_of_lt3_ne12 {k : BitVec 64} {n : Nat}
    (hNat : k.toNat = n) (hlt : n < 3) (h1 : k ≠ 1#64) (h2 : k ≠ 2#64) : n = 0 := by
  have hne1 : n ≠ 1 := hNat ▸ bv64_ne_toNat_se h1
  have hne2 : n ≠ 2 := hNat ▸ bv64_ne_toNat_se h2
  match n, hlt, hne1, hne2 with
  | 0, _, _, _ => rfl
  | 1, _, h1, _ => exact absurd rfl h1
  | 2, _, _, h2 => exact absurd rfl h2
  | _ + 3, hlt, _, _ => exact absurd hlt (Nat.not_lt.mpr (Nat.le_add_left 3 _))

private theorem bv64_ofInt_toInt_i64 (x : Int) (hxLo : -(2 ^ 63 : Int) ≤ x) (hxHi : x < 2 ^ 63) :
    (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (Int.le_trans (by decide) hxLo) (Int.lt_of_lt_of_le hxHi (by decide))

private theorem bv64_ofInt_toInt_se (x : Int) (hx : x.natAbs < 2 ^ 60) :
    (BitVec.ofInt 64 x).toInt = x := by
  match x, hx with
  | Int.ofNat n, hn =>
    exact bv64_ofInt_toInt_i64 n (Int.le_trans (by decide) (Int.natCast_nonneg n))
      (Int.ofNat_lt.mpr (Nat.lt_trans hn (by decide)))
  | Int.negSucc n, hn =>
    refine bv64_ofInt_toInt_i64 (Int.negSucc n) ?_
      (Int.lt_trans (Int.negSucc_lt_zero n) (by decide))
    rw [Int.negSucc_eq]
    exact Int.le_trans (by decide) (Int.neg_le_neg (Int.ofNat_le.mpr (Nat.le_of_lt hn)))

private theorem bv64_ofInt_sub_natAbs_lt {a b : Int}
    (ha : a.natAbs < 2 ^ 60) (hb : b.natAbs < 2 ^ 60) :
    ((BitVec.ofInt 64 b).toInt - (BitVec.ofInt 64 a).toInt).natAbs < 2 ^ 61 := by
  rw [bv64_ofInt_toInt_se b hb, bv64_ofInt_toInt_se a ha]
  exact Nat.lt_of_le_of_lt (Int.natAbs_sub_le b a)
    (Nat.lt_of_lt_of_le (Nat.add_lt_add hb ha) (by decide))

private theorem bv64_natAbs_lt_2_60 (x : Int) (hxLo : -(2 ^ 63 : Int) ≤ x) (hxHi : x < 2 ^ 63)
    (hGuard : (BitVec.ofInt 64 x + 1152921504606846975#64).toNat ≤ 2305843009213693950) :
    x.natAbs < 2 ^ 60 := by
  rw [BitVec.toNat_add, show (1152921504606846975#64 : BitVec 64).toNat =
    1152921504606846975 from rfl, BitVec.toNat_ofInt] at hGuard
  match x, hxLo, hxHi, hGuard with
  | Int.ofNat n, _, hxHi, hGuard =>
    have hn63 : n < 2 ^ 63 := Int.ofNat_lt.mp hxHi
    have hMod : (Int.ofNat n % ((2 ^ 64 : Nat) : Int)).toNat = n := by
      change (((n : Int) % ((2 ^ 64 : Nat) : Int))).toNat = n
      rw [← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt (Nat.lt_trans hn63 (by decide))]
    rw [hMod, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_right hn63 _) (by decide))]
      at hGuard
    exact Nat.lt_of_le_of_lt (Nat.le_of_add_le_add_right hGuard) (by decide)
  | Int.negSucc n, hxLo, _, hGuard =>
    have hnLe63 : n + 1 ≤ 2 ^ 63 := by
      rw [Int.negSucc_eq] at hxLo
      have h1 : -(((2 ^ 63 : Nat) : Int)) ≤ -(((n + 1 : Nat) : Int)) := by
        rw [Int.natCast_add]; exact hxLo
      exact Int.ofNat_le.mp (Int.le_of_neg_le_neg h1)
    have hnLe64 : n + 1 ≤ 2 ^ 64 := Nat.le_trans hnLe63 (by decide)
    have hMod : (Int.negSucc n % ((2 ^ 64 : Nat) : Int)).toNat = 2 ^ 64 - (n + 1) := by
      have hAdd : Int.negSucc n + ((2 ^ 64 : Nat) : Int) = ((2 ^ 64 - (n + 1) : Nat) : Int) := by
        rw [Int.negSucc_eq, Int.ofNat_sub hnLe64, Int.add_comm, Int.sub_eq_add_neg, Int.natCast_add]
        rfl
      rw [← Int.add_emod_right, hAdd, ← Int.natCast_emod, Int.toNat_natCast,
        Nat.mod_eq_of_lt (Nat.sub_lt (by decide) (Nat.succ_pos n))]
    rw [hMod] at hGuard
    by_cases hlt : n + 1 < 2 ^ 60
    · exact hlt
    · have hge : 2 ^ 60 ≤ n + 1 := Nat.le_of_not_lt hlt
      have hSumLt : 2 ^ 64 - (n + 1) + 1152921504606846975 < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.sub_le_sub_left hge (2 ^ 64)) _) (by decide)
      rw [Nat.mod_eq_of_lt hSumLt] at hGuard
      have hLo : 2 ^ 64 - 2 ^ 63 + 1152921504606846975 ≤
          2 ^ 64 - (n + 1) + 1152921504606846975 :=
        Nat.add_le_add_right (Nat.sub_le_sub_left hnLe63 (2 ^ 64)) _
      exact absurd (Nat.le_trans hLo hGuard) (by decide)

private theorem bv64_toInt_eq_one_or_neg_one (w : BitVec 64)
    (h : w = 1#64 ∨ w = BitVec.ofInt 64 (-1)) :
    w.toInt = 1 ∨ w.toInt = -1 := by
  rcases h with rfl | rfl
  · exact Or.inl (by decide)
  · exact Or.inr (by decide)

private theorem intSign_eq_of_bv64 {d : Int} {w : BitVec 64}
    (h : BitVec.ofInt 64 (intSign d) = w) : intSign d = w.toInt := by
  have hAbs : (intSign d).natAbs < 2 ^ 60 := by
    unfold intSign; split
    · decide
    · split <;> decide
  rw [← bv64_ofInt_toInt_se _ hAbs, h]

/-! ## 3. `brep_check_export_loops_wp` (`1`) -/

public theorem brep_check_export_loops_wp (Γ : Env) :
    ∀ xs m Q X, brepCheckExportLoopsSpec xs m Q X →
      Func.wp Γ brep_check_export_loops.body xs m Q X := by
  dsimp [brep_check_export_loops]
  rintro ⟨loopsPtr, nBv, ⟨⟩⟩ m Q X ⟨loops, rfl, ⟨hLen, hArr⟩, hQ⟩
  have hLen64Lt : loops.length < 2 ^ 64 := Nat.lt_trans hLen (by decide)
  have hLen64 : (BitVec.ofNat 64 loops.length).toNat = loops.length :=
    bv64_ofNat_toNat_se loops.length hLen64Lt
  have hFail : Q (6#64, ()) m := hQ 6#64 (Or.inr rfl) (fun h => absurd h (by decide))
  unfold Func.wp brep_check_export_loops_body
  fguard_ok hFail => hNe0
  have hLoopsPos : 0 < loops.length := nat_pos_of_bv64_ne0 hNe0
  refine wp_loop_i64_pure loops.length
    (fun i => i.toNat ≤ loops.length ∧
      ∀ k, k < i.toNat → ∀ hk : k < loops.length, exportLoopValid (loops[k]'hk))
    (fun J hJ => ?_) (fun J i ⟨hiLe, hPrev⟩ ih => ?_)
  · fsteps_straight; exact hJ 0#64 ⟨Nat.zero_le _, fun _ hk _ => absurd hk (Nat.not_lt_zero _)⟩
  · dsimp only [Blocks.get_here]; fsteps_straight
    refine wp_jnz_ult64 (fun hiLtBv => ?_) (fun hiGeBv => ?_)
    · have hiLt : i.toNat < loops.length := hLen64 ▸ hiLtBv
      have hLp := hArr i.toNat hiLt
      rw [← bv64_mul16_eq] at hLp
      rcases hLp with ⟨hSk, hNs, hIo, _, lSk, lNs, lIo, _⟩
      fsteps_straight; apply wp_load32_se lSk
      fsteps_straight; apply wp_load32_se lNs
      fsteps_straight; apply wp_load32_se lIo
      fguard_ok hFail => hIoLeBv
      fguard_ok hFail => hSkNe0Bv
      have hIoLe1 : (loops[i.toNat]'hiLt).isOuter ≤ 1 := by
        rwa [bv32_zext64_toNat_se _ hIo] at hIoLeBv
      have hSkNe0 : (loops[i.toNat]'hiLt).surfKind ≠ 0 :=
        zext32_ne_nat_se hSk (by decide) hSkNe0Bv
      fsteps_straight
      refine wp_join_pure0 (exportLoopValid (loops[i.toNat]'hiLt))
        (fun _ hCur => ?_) (fun J0 hJ0 => ?_)
      · dsimp only [Blocks.get_here]; fsteps_straight
        exact ih (i + 1#64) (nat_sub_step_se hiLt hLen64Lt)
          ⟨nat_le_succ_of_lt_se hiLt hLen64Lt,
            prev_extend_se hiLt hLen64Lt hPrev (fun _ => hCur)⟩
      · fsteps_straight
        refine wp_jnz_eq64 (fun hSk1Bv => ?_) (fun hSkNe1Bv => ?_)
        · fguard_ok hFail => hNsGe3Bv
          have hSk1 : (loops[i.toNat]'hiLt).surfKind = 1 :=
            zext32_eq_nat_se hSk (by decide) hSk1Bv
          have hNs3 : 3 ≤ (loops[i.toNat]'hiLt).nSegs := by
            rwa [bv32_zext64_toNat_se _ hNs] at hNsGe3Bv
          fsteps_straight
          exact hJ0 ⟨hIoLe1, hSkNe0, ite_eq_left hSk1 ▸ hNs3⟩
        · fguard_ok hFail => hNsGe2Bv
          have hSkNe1 : (loops[i.toNat]'hiLt).surfKind ≠ 1 :=
            zext32_ne_nat_se hSk (by decide) hSkNe1Bv
          have hNs2 : 2 ≤ (loops[i.toNat]'hiLt).nSegs := by
            rwa [bv32_zext64_toNat_se _ hNs] at hNsGe2Bv
          fsteps_straight
          exact hJ0 ⟨hIoLe1, hSkNe0, ite_eq_right hSkNe1 ▸ hNs2⟩
    · fsteps_straight
      have hEnd : i.toNat = loops.length := Nat.le_antisymm hiLe (hLen64 ▸ hiGeBv)
      exact hQ 1#64 (Or.inl rfl) (fun _ => ⟨hLoopsPos, fun k hk => hPrev k (hEnd ▸ hk) hk⟩)

#assert_std3 brep_check_export_loops_wp

/-! ## 4. `brep_check_mesh_watertight_wp` (`2`) -/

private abbrev TriVertsOk (nVerts : Nat) (tr : TriIdxModel) : Prop :=
  tr.v0 < nVerts ∧ tr.v1 < nVerts ∧ tr.v2 < nVerts ∧
  tr.v0 ≠ tr.v1 ∧ tr.v1 ≠ tr.v2 ∧ tr.v2 ≠ tr.v0

private def MeshEdgeOk (tris : List TriIdxModel) (twins : List Nat) (e : Nat) : Prop :=
  let tw := twins.getD e 0
  tw < 3 * tris.length ∧ tw ≠ e ∧ tw / 3 ≠ e / 3 ∧ twins.getD tw 0 = e ∧
  triHeSrc (tris.getD (tw / 3) default) (tw % 3) =
    triHeDst (tris.getD (e / 3) default) (e % 3) ∧
  triHeDst (tris.getD (tw / 3) default) (tw % 3) =
    triHeSrc (tris.getD (e / 3) default) (e % 3) ∧
  triHeOther (tris.getD (tw / 3) default) (tw % 3) ≠
    triHeOther (tris.getD (e / 3) default) (e % 3) ∧
  (∀ (j : Nat), j < 3 * tris.length → j ≠ e →
    ¬ (triHeSrc (tris.getD (j / 3) default) (j % 3) =
         triHeSrc (tris.getD (e / 3) default) (e % 3) ∧
       triHeDst (tris.getD (j / 3) default) (j % 3) =
         triHeDst (tris.getD (e / 3) default) (e % 3)))

private theorem bv64_udiv3_toNat (x : BitVec 64) :
    (x / (3 : BitVec 64)).toNat = x.toNat / 3 := by
  rw [BitVec.toNat_udiv]; rfl

private theorem mesh_edge_uniq_step {tris : List TriIdxModel} {jt e src dst : Nat}
    (hjtLt : jt < tris.length)
    (hPrev : ∀ j : Nat, j < 3 * jt → j ≠ e →
      ¬ (triHeSrc (tris.getD (j / 3) default) (j % 3) = src ∧
         triHeDst (tris.getD (j / 3) default) (j % 3) = dst))
    (h0 : 3 * jt ≠ e → ¬ ((tris[jt]'hjtLt).v0 = src ∧ (tris[jt]'hjtLt).v1 = dst))
    (h1 : 3 * jt + 1 ≠ e → ¬ ((tris[jt]'hjtLt).v1 = src ∧ (tris[jt]'hjtLt).v2 = dst))
    (h2 : 3 * jt + 2 ≠ e → ¬ ((tris[jt]'hjtLt).v2 = src ∧ (tris[jt]'hjtLt).v0 = dst)) :
    ∀ j : Nat, j < 3 * (jt + 1) → j ≠ e →
      ¬ (triHeSrc (tris.getD (j / 3) default) (j % 3) = src ∧
         triHeDst (tris.getD (j / 3) default) (j % 3) = dst) := by
  intro j hj hjNe
  by_cases hlt : j < 3 * jt
  · exact hPrev j hlt hjNe
  · have hge : 3 * jt ≤ j := Nat.le_of_not_lt hlt
    have hrLt : j - 3 * jt < 3 := by
      rw [Nat.mul_succ] at hj
      exact Nat.sub_lt_left_of_lt_add hge hj
    have hjEq : j = 3 * jt + (j - 3 * jt) := (Nat.add_sub_of_le hge).symm
    generalize hr : j - 3 * jt = r at hrLt hjEq
    subst hjEq
    rw [Nat.mul_add_div (by decide : 0 < 3), Nat.div_eq_of_lt hrLt, Nat.add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hrLt, getD_eq_getElem_se tris jt hjtLt]
    match r, hrLt, hjNe with
    | 0, _, hne => exact h0 hne
    | 1, _, hne => exact h1 hne
    | 2, _, hne => exact h2 hne
    | _ + 3, hlt', _ => exact absurd hlt' (Nat.not_lt.mpr (Nat.le_add_left 3 _))

private theorem meshEdgeOk_step {tris : List TriIdxModel} {twins : List Nat}
    {t2 k twVal : Nat} (ht2Lt : t2 < tris.length) (hkLt : k < 3)
    (h3tLt : 3 * t2 + k < twins.length) (hTwVal : twVal = twins[3 * t2 + k]'h3tLt)
    (hTwLt : twVal < 3 * tris.length) (hTwNe : twVal ≠ 3 * t2 + k)
    (hTwTNe : twVal / 3 ≠ t2) (hTwLtTw : twVal < twins.length)
    (hTwInv : twins[twVal]'hTwLtTw = 3 * t2 + k)
    (hTwTLt : twVal / 3 < tris.length)
    (hSrcDst : triHeSrc (tris[twVal / 3]'hTwTLt) (twVal % 3) =
      triHeDst (tris[t2]'ht2Lt) k)
    (hDstSrc : triHeDst (tris[twVal / 3]'hTwTLt) (twVal % 3) =
      triHeSrc (tris[t2]'ht2Lt) k)
    (hOthDiff : triHeOther (tris[twVal / 3]'hTwTLt) (twVal % 3) ≠
      triHeOther (tris[t2]'ht2Lt) k)
    (hUniq : ∀ j : Nat, j < 3 * tris.length → j ≠ 3 * t2 + k →
      ¬ (triHeSrc (tris.getD (j / 3) default) (j % 3) = triHeSrc (tris[t2]'ht2Lt) k ∧
         triHeDst (tris.getD (j / 3) default) (j % 3) = triHeDst (tris[t2]'ht2Lt) k)) :
    MeshEdgeOk tris twins (3 * t2 + k) := by
  have hTwGetD : twins.getD (3 * t2 + k) 0 = twVal := by
    rw [hTwVal]; exact getD_eq_getElem_se twins (3 * t2 + k) h3tLt
  have hTwInvGetD : twins.getD twVal 0 = 3 * t2 + k := by
    rw [← hTwInv]; exact getD_eq_getElem_se twins twVal hTwLtTw
  have heDiv : (3 * t2 + k) / 3 = t2 := by
    rw [Nat.mul_add_div (by decide : 0 < 3), Nat.div_eq_of_lt hkLt, Nat.add_zero]
  have heMod : (3 * t2 + k) % 3 = k := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hkLt]
  unfold MeshEdgeOk
  dsimp only
  rw [hTwGetD, hTwInvGetD, heDiv, heMod,
    getD_eq_getElem_se tris (twVal / 3) hTwTLt, getD_eq_getElem_se tris t2 ht2Lt]
  exact ⟨hTwLt, hTwNe, hTwTNe, rfl, hSrcDst, hDstSrc, hOthDiff, hUniq⟩

private theorem tri_sel_eq1 {tr : TriIdxModel} {k : Nat} (hv0 : tr.v0 < 2 ^ 32)
    (hv1 : tr.v1 < 2 ^ 32) (hv2 : tr.v2 < 2 ^ 32) (hk : k = 1) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 tr.v1)).toNat = triHeSrc tr k ∧
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 tr.v2)).toNat = triHeDst tr k ∧
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 tr.v0)).toNat = triHeOther tr k :=
  hk ▸ ⟨bv32_zext64_toNat_se _ hv1, bv32_zext64_toNat_se _ hv2, bv32_zext64_toNat_se _ hv0⟩

private theorem tri_sel_eq2 {tr : TriIdxModel} {k : Nat} (hv0 : tr.v0 < 2 ^ 32)
    (hv1 : tr.v1 < 2 ^ 32) (hv2 : tr.v2 < 2 ^ 32) (hk : k = 2) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 tr.v2)).toNat = triHeSrc tr k ∧
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 tr.v0)).toNat = triHeDst tr k ∧
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 tr.v1)).toNat = triHeOther tr k :=
  hk ▸ ⟨bv32_zext64_toNat_se _ hv2, bv32_zext64_toNat_se _ hv0, bv32_zext64_toNat_se _ hv1⟩

private theorem tri_sel_eq0 {tr : TriIdxModel} {k : Nat} (hv0 : tr.v0 < 2 ^ 32)
    (hv1 : tr.v1 < 2 ^ 32) (hv2 : tr.v2 < 2 ^ 32) (hk : k = 0) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 tr.v0)).toNat = triHeSrc tr k ∧
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 tr.v1)).toNat = triHeDst tr k ∧
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 tr.v2)).toNat = triHeOther tr k :=
  hk ▸ ⟨bv32_zext64_toNat_se _ hv0, bv32_zext64_toNat_se _ hv1, bv32_zext64_toNat_se _ hv2⟩

private theorem edge_chk_eq {n u v src dst : Nat} {idxBv eBv : BitVec 64}
    (hIdx : idxBv.toNat = n) (hEq : idxBv = eBv) :
    n ≠ eBv.toNat → ¬ (u = src ∧ v = dst) :=
  fun hNe _ => hNe (hIdx ▸ congrArg BitVec.toNat hEq)

private theorem edge_chk_ne1 {n u v src dst eNat : Nat} {srcBv : BitVec 64}
    (hu : u < 2 ^ 32) (hSrc : srcBv.toNat = src)
    (hNe : BitVec.zeroExtend 64 (BitVec.ofNat 32 u) ≠ srcBv) :
    n ≠ eNat → ¬ (u = src ∧ v = dst) :=
  fun _ ⟨hU, _⟩ => hNe (BitVec.eq_of_toNat_eq (by rw [bv32_zext64_toNat_se _ hu, hSrc, hU]))

private theorem edge_chk_ne2 {n u v src dst eNat : Nat} {dstBv : BitVec 64}
    (hv : v < 2 ^ 32) (hDst : dstBv.toNat = dst)
    (hNe : BitVec.zeroExtend 64 (BitVec.ofNat 32 v) ≠ dstBv) :
    n ≠ eNat → ¬ (u = src ∧ v = dst) :=
  fun _ ⟨_, hV⟩ => hNe (BitVec.eq_of_toNat_eq (by rw [bv32_zext64_toNat_se _ hv, hDst, hV]))

private theorem twin_rem3_toNat {twBv : BitVec 64} {twVal : Nat} (hBv : twBv.toNat = twVal)
    (hLt : twVal < 2 ^ 32) :
    (twBv / (3 : BitVec 64)).toNat = twVal / 3 ∧
    (twBv - (twBv / (3 : BitVec 64)) * (3 : BitVec 64)).toNat = twVal % 3 := by
  have hDiv : (twBv / (3 : BitVec 64)).toNat = twVal / 3 := by rw [bv64_udiv3_toNat, hBv]
  have hLe : 3 * (twVal / 3) ≤ twVal := Nat.mul_div_le twVal 3
  have h3tLt : (twVal / 3) * 3 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_comm (twVal / 3) 3 ▸ hLe) (Nat.lt_trans hLt (by decide))
  have h3t : ((twBv / (3 : BitVec 64)) * (3 : BitVec 64)).toNat = 3 * (twVal / 3) := by
    rw [BitVec.toNat_mul, hDiv, show (3 : BitVec 64).toNat = 3 from rfl,
      Nat.mod_eq_of_lt h3tLt, Nat.mul_comm]
  refine ⟨hDiv, ?_⟩
  have hSub : twVal - 3 * (twVal / 3) = twVal % 3 :=
    Nat.sub_eq_of_eq_add' (Nat.div_add_mod twVal 3).symm
  have h3tLe64 : 3 * (twVal / 3) ≤ 2 ^ 64 :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt hLe (Nat.lt_trans hLt (by decide)))
  rw [BitVec.toNat_sub, hBv, h3t, ← Nat.sub_add_comm h3tLe64, Nat.add_sub_assoc hLe,
    Nat.add_mod_left, hSub,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt twVal (by decide)) (by decide))]

public theorem brep_check_mesh_watertight_wp (Γ : Env) :
    ∀ xs m Q X, brepCheckMeshWatertightSpec xs m Q X →
      Func.wp Γ brep_check_mesh_watertight.body xs m Q X := by
  dsimp [brep_check_mesh_watertight]
  rintro ⟨trisPtr, twinsPtr, nTrisBv, nVertsBv, ⟨⟩⟩ m Q X
    ⟨tris, twins, rfl, hTwLen, ⟨hTriLen, hTriArr⟩, ⟨_hTwLen58, hTwArr⟩, hQ⟩
  have hTri64 : tris.length < 2 ^ 64 := Nat.lt_trans hTriLen (by decide)
  have hTriLen64 : (BitVec.ofNat 64 tris.length).toNat = tris.length :=
    bv64_ofNat_toNat_se tris.length hTri64
  have hFail : Q (6#64, ()) m := hQ 6#64 (Or.inr rfl) (fun h => absurd h (by decide))
  unfold Func.wp brep_check_mesh_watertight_body
  fguard_ok hFail => hTrisNe0
  fguard_ok hFail => hTrisMaxBv
  fguard_ok hFail => hVertsGe3
  have hTrisPos : 0 < tris.length := nat_pos_of_bv64_ne0 hTrisNe0
  have hTrisMax : tris.length ≤ 0x15555555 := hTriLen64 ▸ hTrisMaxBv
  have hNheNat : (BitVec.ofNat 64 tris.length * 3#64).toNat = 3 * tris.length := by
    have h62 : (BitVec.ofNat 64 tris.length).toNat < 2 ^ 62 :=
      hTriLen64.symm ▸ Nat.lt_trans hTriLen (by decide)
    rw [bv64_mul3_toNat_se _ h62, hTriLen64]
  clear hTrisNe0 hTrisMaxBv
  -- Pass 1: verify all triangles have in-bounds distinct vertices
  refine wp_loop_i64_pure tris.length
    (fun t => t.toNat ≤ tris.length ∧
      ∀ j, j < t.toNat → ∀ hj : j < tris.length, TriVertsOk nVertsBv.toNat (tris[j]'hj))
    (fun J hJ => ?_) (fun J t ⟨htLe1, hTrisOk1⟩ ih1 => ?_)
  · fsteps_straight; exact hJ 0#64 ⟨Nat.zero_le _, fun _ hj _ => absurd hj (Nat.not_lt_zero _)⟩
  · dsimp only [Blocks.get_here]; fsteps_straight
    refine wp_jnz_ult64 (fun htLtBv => ?_) (fun htGeBv => ?_)
    · have htLt : t.toNat < tris.length := hTriLen64 ▸ htLtBv
      have hTr := hTriArr t.toNat htLt
      rw [← bv64_mul16_eq] at hTr
      rcases hTr with ⟨hv0, hv1, hv2, lv0, lv1, lv2⟩
      fsteps_straight; apply wp_load32_se lv0
      fsteps_straight; apply wp_load32_se lv1
      fsteps_straight; apply wp_load32_se lv2
      fguard_ok hFail => hv0Lt; fguard_ok hFail => hv1Lt; fguard_ok hFail => hv2Lt
      fguard_ok hFail => h01; fguard_ok hFail => h12; fguard_ok hFail => h20
      fsteps_straight
      have hCur : TriVertsOk nVertsBv.toNat (tris[t.toNat]'htLt) :=
        ⟨bv32_zext64_toNat_se _ hv0 ▸ hv0Lt, bv32_zext64_toNat_se _ hv1 ▸ hv1Lt,
         bv32_zext64_toNat_se _ hv2 ▸ hv2Lt,
         zext32_ne_to_nat_se h01, zext32_ne_to_nat_se h12, zext32_ne_to_nat_se h20⟩
      exact ih1 (t + 1#64) (nat_sub_step_se htLt hTri64)
        ⟨nat_le_succ_of_lt_se htLt hTri64, prev_extend_se htLt hTri64 hTrisOk1 (fun _ => hCur)⟩
    · have htEnd : t.toNat = tris.length := Nat.le_antisymm htLe1 (hTriLen64 ▸ htGeBv)
      have hAllTrisOk : ∀ (j : Nat) (hj : j < tris.length),
          TriVertsOk nVertsBv.toNat (tris[j]'hj) :=
        fun j hj => hTrisOk1 j (htEnd ▸ hj) hj
      clear htLe1 hTrisOk1 htEnd htGeBv ih1 J
      fsteps_straight
      -- Pass 2: verify twin involution, opposite orientation, and unique directed half-edges
      refine wp_loop_i64_pure tris.length
        (fun t2 => t2.toNat ≤ tris.length ∧
          ∀ e, e < 3 * t2.toNat → MeshEdgeOk tris twins e)
        (fun J2 hJ2 => ?_) (fun J2 t2 ⟨htLe2, hEdgesOk2⟩ ih2 => ?_)
      · fsteps_straight
        exact hJ2 0#64 ⟨Nat.zero_le _, fun _ he => absurd he (Nat.not_lt_zero _)⟩
      · dsimp only [Blocks.get_here]; fsteps_straight
        refine wp_jnz_ult64 (fun ht2LtBv => ?_) (fun ht2GeBv => ?_)
        · have ht2Lt : t2.toNat < tris.length := hTriLen64 ▸ ht2LtBv
          have ht2_61 : t2.toNat < 2 ^ 61 := Nat.lt_trans ht2Lt (Nat.lt_trans hTriLen (by decide))
          have hTr := hTriArr t2.toNat ht2Lt
          rw [← bv64_mul16_eq] at hTr
          rcases hTr with ⟨hv0, hv1, hv2, lv0, lv1, lv2⟩
          fsteps_straight; apply wp_load32_se lv0
          fsteps_straight; apply wp_load32_se lv1
          fsteps_straight; apply wp_load32_se lv2
          fsteps_straight
          refine wp_loop_i64_pure 3
            (fun k => k.toNat ≤ 3 ∧ ∀ e, e < 3 * t2.toNat + k.toNat → MeshEdgeOk tris twins e)
            (fun Jk hJk => ?_) (fun Jk k ⟨hkLe, hEdgesOkK⟩ ihK => ?_)
          · fsteps_straight; exact hJk 0#64 ⟨Nat.zero_le _, fun e he => hEdgesOk2 e he⟩
          · dsimp only [Blocks.get_here]; fsteps_straight
            refine wp_jnz_ult64 (fun hkLt => ?_) (fun hkGe => ?_)
            · let eBv : BitVec 64 := t2 * 3#64 + k
              have heNat : eBv.toNat = 3 * t2.toNat + k.toNat :=
                bv64_mul3_add_bv_toNat_se t2 k ht2_61 hkLt
              have heLt : eBv.toNat < 3 * tris.length := heNat ▸ mul3_add_lt_se ht2Lt hkLt
              fsteps_straight
              -- Join 1: select `(src, dst, cur_other)` for `k ∈ {0, 1, 2}`
              refine wp_join_pure3
                (fun s d o =>
                  s.toNat = triHeSrc (tris[t2.toNat]'ht2Lt) k.toNat ∧
                  d.toNat = triHeDst (tris[t2.toNat]'ht2Lt) k.toNat ∧
                  o.toNat = triHeOther (tris[t2.toNat]'ht2Lt) k.toNat)
                (fun _ srcBv dstBv othBv ⟨hSrcEq, hDstEq, hOthEq⟩ => ?_)
                (fun J1 hJ1 => ?_)
              · dsimp only [Blocks.get_here]
                have hTwE := hTwArr eBv.toNat (hTwLen ▸ heLt)
                rw [← bv64_mul4_eq] at hTwE
                rcases hTwE with ⟨hTwE32, lTwE⟩
                fsteps_straight; apply wp_load32_se lTwE
                fguard_ok hFail => hTwLtBv
                fguard_ok hFail => hTwNeBv
                let twVal : Nat := twins[eBv.toNat]'(hTwLen ▸ heLt)
                let twBv : BitVec 64 := BitVec.zeroExtend 64 (BitVec.ofNat 32 twVal)
                have hTwBvNat : twBv.toNat = twVal := bv32_zext64_toNat_se _ hTwE32
                have hTwLt : twVal < 3 * tris.length := hTwBvNat ▸ hNheNat ▸ hTwLtBv
                have hTwNe : twVal ≠ eBv.toNat := hTwBvNat ▸ bv64_ne_toNat_se hTwNeBv
                have hTwTw := hTwArr twVal (hTwLen ▸ hTwLt)
                have lTwTw : loadVal m i32 (twinsPtr + twBv * (4 : BitVec 64)) =
                    some (BitVec.ofNat 32 (twins[twVal]'(hTwLen ▸ hTwLt))) := by
                  rw [bv64_mul4_eq, hTwBvNat]; exact hTwTw.2
                fsteps_straight; apply wp_load32_se lTwTw
                fguard_ok hFail => hTwInvBv
                have hTwInv : twins[twVal]'(hTwLen ▸ hTwLt) = eBv.toNat := by
                  have h1 := congrArg BitVec.toNat hTwInvBv
                  rwa [bv32_zext64_toNat_se _ hTwTw.1] at h1
                fguard_ok hFail => hTwTNeBv
                let twTBv : BitVec 64 := twBv / (3 : BitVec 64)
                obtain ⟨hTwTNat, hTwKNat⟩ := twin_rem3_toNat hTwBvNat hTwE32
                have hTwTNe : twVal / 3 ≠ t2.toNat := hTwTNat ▸ bv64_ne_toNat_se hTwTNeBv
                have hTwTLt : twVal / 3 < tris.length := Nat.div_lt_of_lt_mul hTwLt
                have hTwTr := hTriArr (twVal / 3) hTwTLt
                have hTwTrPtr : trisPtr + twTBv * (16 : BitVec 64) =
                    trisPtr + BitVec.ofNat 64 (16 * (twVal / 3)) := by
                  rw [bv64_mul16_eq, show twTBv.toNat = twVal / 3 from hTwTNat]
                rw [← hTwTrPtr] at hTwTr
                rcases hTwTr with ⟨htv0, htv1, htv2, ltv0, ltv1, ltv2⟩
                fsteps_straight; apply wp_load32_se ltv0
                fsteps_straight; apply wp_load32_se ltv1
                fsteps_straight; apply wp_load32_se ltv2
                fsteps_straight
                -- Join 2: select `(tw_src, tw_dst, tw_other)` for `tw_k ∈ {0, 1, 2}`
                refine wp_join_pure3
                  (fun s d o =>
                    s.toNat = triHeSrc (tris[twVal / 3]'hTwTLt) (twVal % 3) ∧
                    d.toNat = triHeDst (tris[twVal / 3]'hTwTLt) (twVal % 3) ∧
                    o.toNat = triHeOther (tris[twVal / 3]'hTwTLt) (twVal % 3))
                  (fun _ twSrcBv twDstBv twOthBv ⟨hTwSrcEq, hTwDstEq, hTwOthEq⟩ => ?_)
                  (fun Jtw hJtw => ?_)
                · dsimp only [Blocks.get_here]
                  fguard_ok hFail => hMatch1
                  fguard_ok hFail => hMatch2
                  fguard_ok hFail => hOthNe
                  have hSrcDst : triHeSrc (tris[twVal / 3]'hTwTLt) (twVal % 3) =
                      triHeDst (tris[t2.toNat]'ht2Lt) k.toNat := by
                    rw [← hTwSrcEq, ← hDstEq, hMatch1]
                  have hDstSrc : triHeDst (tris[twVal / 3]'hTwTLt) (twVal % 3) =
                      triHeSrc (tris[t2.toNat]'ht2Lt) k.toNat := by
                    rw [← hTwDstEq, ← hSrcEq, hMatch2]
                  have hOthDiff : triHeOther (tris[twVal / 3]'hTwTLt) (twVal % 3) ≠
                      triHeOther (tris[t2.toNat]'ht2Lt) k.toNat :=
                    fun h => hOthNe (BitVec.eq_of_toNat_eq (by rw [hTwOthEq, hOthEq, h]))
                  fsteps_straight
                  -- Inner uniqueness scan over all triangles `jt < n_tris`
                  refine wp_loop_i64_pure tris.length
                    (fun jt => jt.toNat ≤ tris.length ∧
                      ∀ j, j < 3 * jt.toNat → j ≠ eBv.toNat →
                        ¬ (triHeSrc (tris.getD (j / 3) default) (j % 3) =
                             triHeSrc (tris[t2.toNat]'ht2Lt) k.toNat ∧
                           triHeDst (tris.getD (j / 3) default) (j % 3) =
                             triHeDst (tris[t2.toNat]'ht2Lt) k.toNat))
                    (fun Jjt hJjt => ?_) (fun Jjt jt ⟨hjtLe, hUniqCur⟩ ihJt => ?_)
                  · fsteps_straight
                    exact hJjt 0#64 ⟨Nat.zero_le _, fun _ hj _ => absurd hj (Nat.not_lt_zero _)⟩
                  · dsimp only [Blocks.get_here]; fsteps_straight
                    refine wp_jnz_ult64 (fun hjtLtBv => ?_) (fun hjtGeBv => ?_)
                    · have hjtLt : jt.toNat < tris.length := hTriLen64 ▸ hjtLtBv
                      have hjt61 : jt.toNat < 2 ^ 61 :=
                        Nat.lt_trans hjtLt (Nat.lt_trans hTriLen (by decide))
                      have hJbE := bv64_mul3_toNat_se jt (Nat.lt_trans hjt61 (by decide))
                      have hJb1 := bv64_mul3_add_toNat_se jt 1 hjt61 (by decide)
                      have hJb2 := bv64_mul3_add_toNat_se jt 2 hjt61 (by decide)
                      have hJTr := hTriArr jt.toNat hjtLt
                      rw [← bv64_mul16_eq] at hJTr
                      rcases hJTr with ⟨hjv0, hjv1, hjv2, ljv0, ljv1, ljv2⟩
                      fsteps_straight; apply wp_load32_se ljv0
                      fsteps_straight; apply wp_load32_se ljv1
                      fsteps_straight; apply wp_load32_se ljv2
                      fsteps_straight
                      let trJ := tris[jt.toNat]'hjtLt
                      let curTr := tris[t2.toNat]'ht2Lt
                      -- Edge 0 check: `(jb_e, ja, jb)`
                      refine wp_join_pure0 (3 * jt.toNat ≠ eBv.toNat →
                          ¬ (trJ.v0 = triHeSrc curTr k.toNat ∧ trJ.v1 = triHeDst curTr k.toNat))
                        (fun _ hChk0 => ?_) (fun Ja hJa => ?_)
                      · dsimp only [Blocks.get_here]; fsteps_straight
                        -- Edge 1 check: `(jb_e + 1, jb, jc)`
                        refine wp_join_pure0 (3 * jt.toNat + 1 ≠ eBv.toNat →
                            ¬ (trJ.v1 = triHeSrc curTr k.toNat ∧ trJ.v2 = triHeDst curTr k.toNat))
                          (fun _ hChk1 => ?_) (fun Jb hJb => ?_)
                        · dsimp only [Blocks.get_here]; fsteps_straight
                          -- Edge 2 check: `(jb_e + 2, jc, ja)`
                          refine wp_join_pure0 (3 * jt.toNat + 2 ≠ eBv.toNat →
                              ¬ (trJ.v2 = triHeSrc curTr k.toNat ∧ trJ.v0 = triHeDst curTr k.toNat))
                            (fun _ hChk2 => ?_) (fun Jc hJc => ?_)
                          · dsimp only [Blocks.get_here]; fsteps_straight
                            exact ihJt (jt + 1#64) (nat_sub_step_se hjtLt hTri64)
                              ⟨nat_le_succ_of_lt_se hjtLt hTri64, by
                                rw [bv64_add1_toNat_se jt hjtLt hTri64]
                                exact mesh_edge_uniq_step hjtLt hUniqCur hChk0 hChk1 hChk2⟩
                          · fsteps_straight
                            refine wp_jnz_ne64 (fun _ => ?_)
                              (fun heq => by fsteps_straight; exact hJc (edge_chk_eq hJb2 heq))
                            fsteps_straight
                            refine wp_jnz_eq64 (fun _ => ?_)
                              (fun hneU => by
                                fsteps_straight; exact hJc (edge_chk_ne1 hjv2 hSrcEq hneU))
                            fsteps_straight
                            refine wp_jnz_eq64 (fun _ => by fsteps_straight; exact hFail)
                              (fun hneV => by
                                fsteps_straight; exact hJc (edge_chk_ne2 hjv0 hDstEq hneV))
                        · fsteps_straight
                          refine wp_jnz_ne64 (fun _ => ?_)
                            (fun heq => by fsteps_straight; exact hJb (edge_chk_eq hJb1 heq))
                          fsteps_straight
                          refine wp_jnz_eq64 (fun _ => ?_)
                            (fun hneU => by
                              fsteps_straight; exact hJb (edge_chk_ne1 hjv1 hSrcEq hneU))
                          fsteps_straight
                          refine wp_jnz_eq64 (fun _ => by fsteps_straight; exact hFail)
                            (fun hneV => by
                              fsteps_straight; exact hJb (edge_chk_ne2 hjv2 hDstEq hneV))
                      · fsteps_straight
                        refine wp_jnz_ne64 (fun _ => ?_)
                          (fun heq => by fsteps_straight; exact hJa (edge_chk_eq hJbE heq))
                        fsteps_straight
                        refine wp_jnz_eq64 (fun _ => ?_)
                          (fun hneU => by
                            fsteps_straight; exact hJa (edge_chk_ne1 hjv0 hSrcEq hneU))
                        fsteps_straight
                        refine wp_jnz_eq64 (fun _ => by fsteps_straight; exact hFail)
                          (fun hneV => by
                            fsteps_straight; exact hJa (edge_chk_ne2 hjv1 hDstEq hneV))
                    · fsteps_straight
                      have hjtEnd : jt.toNat = tris.length :=
                        Nat.le_antisymm hjtLe (hTriLen64 ▸ hjtGeBv)
                      have hCurEdge : MeshEdgeOk tris twins (3 * t2.toNat + k.toNat) :=
                        meshEdgeOk_step ht2Lt hkLt (hTwLen ▸ mul3_add_lt_se ht2Lt hkLt)
                          (by dsimp only [twVal]; simp only [heNat]) hTwLt
                          (heNat ▸ hTwNe) hTwTNe (hTwLen ▸ hTwLt) (heNat ▸ hTwInv) hTwTLt
                          hSrcDst hDstSrc hOthDiff
                          (fun j hj hjNe => hUniqCur j (hjtEnd ▸ hj) (heNat ▸ hjNe))
                      exact ihK (k + 1#64) (nat_sub_step_se hkLt (by decide))
                        ⟨nat_le_succ_of_lt_se hkLt (by decide),
                          prev_extend_off_se hkLt (by decide) hEdgesOkK hCurEdge⟩
                · fsteps_straight
                  refine wp_jnz_eq64
                    (fun htw1 => by
                      fsteps_straight
                      exact hJtw _ _ _ (tri_sel_eq1 htv0 htv1 htv2
                        (hTwKNat.symm.trans (congrArg BitVec.toNat htw1))))
                    (fun htwNe1 => ?_)
                  fsteps_straight
                  refine wp_join_group (P := Jtw)
                    (fun _ _ _ h => by dsimp only [Blocks.get_here]; fsteps_straight; exact h)
                    (fun _ hJtw' => ?_)
                  fsteps_straight
                  refine wp_jnz_eq64
                    (fun htw2 => by
                      fsteps_straight
                      exact hJtw' _ _ (hJtw _ _ _ (tri_sel_eq2 htv0 htv1 htv2
                        (hTwKNat.symm.trans (congrArg BitVec.toNat htw2)))))
                    (fun htwNe2 => by
                      fsteps_straight
                      exact hJtw' _ _ (hJtw _ _ _ (tri_sel_eq0 htv0 htv1 htv2
                        (nat_eq0_of_lt3_ne12 hTwKNat (Nat.mod_lt twVal (by decide))
                          htwNe1 htwNe2))))
              · fsteps_straight
                refine wp_jnz_eq64
                  (fun hk1 => by
                    fsteps_straight
                    exact hJ1 _ _ _ (tri_sel_eq1 hv0 hv1 hv2 (congrArg BitVec.toNat hk1)))
                  (fun hne1 => ?_)
                fsteps_straight
                refine wp_join_group (P := J1)
                  (fun _ _ _ h => by dsimp only [Blocks.get_here]; fsteps_straight; exact h)
                  (fun _ hJ1' => ?_)
                fsteps_straight
                refine wp_jnz_eq64
                  (fun hk2 => by
                    fsteps_straight
                    exact hJ1' _ _ (hJ1 _ _ _
                      (tri_sel_eq2 hv0 hv1 hv2 (congrArg BitVec.toNat hk2))))
                  (fun hne2 => by
                    fsteps_straight
                    exact hJ1' _ _ (hJ1 _ _ _ (tri_sel_eq0 hv0 hv1 hv2
                      (nat_eq0_of_lt3_ne12 rfl hkLt hne1 hne2))))
            · fsteps_straight
              have hk3 : k.toNat = 3 := Nat.le_antisymm hkLe hkGe
              rw [hk3] at hEdgesOkK
              exact ih2 (t2 + 1#64) (nat_sub_step_se ht2Lt hTri64)
                ⟨nat_le_succ_of_lt_se ht2Lt hTri64, fun e he =>
                  hEdgesOkK e (mul3_succ_eq_se t2 ht2Lt hTri64 ▸ he)⟩
        · fsteps_straight
          have ht2End : t2.toNat = tris.length := Nat.le_antisymm htLe2 (hTriLen64 ▸ ht2GeBv)
          exact hQ 1#64 (Or.inl rfl) (fun _ =>
            ⟨hTrisPos, hTrisMax, hVertsGe3, hTwLen, hAllTrisOk,
              fun e he => hEdgesOk2 e (ht2End ▸ he)⟩)

#assert_std3 brep_check_mesh_watertight_wp

/-! ## 5. `brep_check_uv_tris_jacobian_wp` (`3`) -/

private abbrev UvTriOk (wantSign : Int) (ut : UvTriModel) : Prop :=
  Int.natAbs ut.u0 < 2 ^ 60 ∧ Int.natAbs ut.v0 < 2 ^ 60 ∧
  Int.natAbs ut.u1 < 2 ^ 60 ∧ Int.natAbs ut.v1 < 2 ^ 60 ∧
  Int.natAbs ut.u2 < 2 ^ 60 ∧ Int.natAbs ut.v2 < 2 ^ 60 ∧
  intSign (orient2dDetInt ut.u0 ut.v0 ut.u1 ut.v1 ut.u2 ut.v2) = wantSign

public theorem brep_check_uv_tris_jacobian_wp (Γ : Env)
    (hOrient : Γ.Has "brep_orient2d_i128" brepOrient2dI128Spec) :
    ∀ xs m Q X, brepCheckUvTrisJacobianSpec xs m Q X →
      Func.wp Γ brep_check_uv_tris_jacobian.body xs m Q X := by
  dsimp [brep_check_uv_tris_jacobian]
  rintro ⟨uvPtr, nBv, wantBv, ⟨⟩⟩ m Q X ⟨uvTris, rfl, ⟨hLen, hArr⟩, hQ⟩
  have hLen64Lt : uvTris.length < 2 ^ 64 := Nat.lt_trans hLen (by decide)
  have hLen64 : (BitVec.ofNat 64 uvTris.length).toNat = uvTris.length :=
    bv64_ofNat_toNat_se uvTris.length hLen64Lt
  have hFail : Q (6#64, ()) m := hQ 6#64 (Or.inr rfl) (fun h => absurd h (by decide))
  unfold Func.wp brep_check_uv_tris_jacobian_body
  fguard_ok hFail => hNe0
  have hTrisPos : 0 < uvTris.length := nat_pos_of_bv64_ne0 hNe0
  fsteps_straight
  refine wp_join_pure0 (wantBv = 1#64 ∨ wantBv = BitVec.ofInt 64 (-1))
    (fun _ hWantBits => ?_) (fun Jw hJw => ?_)
  · dsimp only [Blocks.get_here]
    have hWantInt : wantBv.toInt = 1 ∨ wantBv.toInt = -1 :=
      bv64_toInt_eq_one_or_neg_one wantBv hWantBits
    fsteps_straight
    refine wp_loop_i64_pure uvTris.length
      (fun i => i.toNat ≤ uvTris.length ∧
        ∀ k, k < i.toNat → ∀ hk : k < uvTris.length, UvTriOk wantBv.toInt (uvTris[k]'hk))
      (fun J hJ => ?_) (fun J i ⟨hiLe, hPrev⟩ ih => ?_)
    · fsteps_straight; exact hJ 0#64 ⟨Nat.zero_le _, fun _ hk _ => absurd hk (Nat.not_lt_zero _)⟩
    · dsimp only [Blocks.get_here]; fsteps_straight
      refine wp_jnz_ult64 (fun hiLtBv => ?_) (fun hiGeBv => ?_)
      · have hiLt : i.toNat < uvTris.length := hLen64 ▸ hiLtBv
        have hUt := hArr i.toNat hiLt
        rw [← bv64_mul48_eq] at hUt
        rcases hUt with ⟨hu0L, hu0H, hv0L, hv0H, hu1L, hu1H, hv1L, hv1H,
          hu2L, hu2H, hv2L, hv2H, lu0, lv0, lu1, lv1, lu2, lv2⟩
        let ut := uvTris[i.toNat]'hiLt
        fsteps_straight; apply wp_load64_se lu0
        fsteps_straight; apply wp_load64_se lv0
        fsteps_straight; apply wp_load64_se lu1
        fsteps_straight; apply wp_load64_se lv1
        fsteps_straight; apply wp_load64_se lu2
        fsteps_straight; apply wp_load64_se lv2
        fguard_ok hFail => hcU0; fguard_ok hFail => hcV0
        fguard_ok hFail => hcU1; fguard_ok hFail => hcV1
        fguard_ok hFail => hcU2; fguard_ok hFail => hcV2
        have hu0 := bv64_natAbs_lt_2_60 _ hu0L hu0H hcU0
        have hv0 := bv64_natAbs_lt_2_60 _ hv0L hv0H hcV0
        have hu1 := bv64_natAbs_lt_2_60 _ hu1L hu1H hcU1
        have hv1 := bv64_natAbs_lt_2_60 _ hv1L hv1H hcV1
        have hu2 := bv64_natAbs_lt_2_60 _ hu2L hu2H hcU2
        have hv2 := bv64_natAbs_lt_2_60 _ hv2L hv2H hcV2
        fsteps_straight
        apply wp_call_of_spec; apply hOrient; dsimp only [vals, Arg.val]
        refine ⟨bv64_ofInt_sub_natAbs_lt hu0 hu1, bv64_ofInt_sub_natAbs_lt hv0 hv1,
                bv64_ofInt_sub_natAbs_lt hu0 hu2, bv64_ofInt_sub_natAbs_lt hv0 hv2, ?_⟩
        rw [bv64_ofInt_toInt_se ut.u0 hu0, bv64_ofInt_toInt_se ut.v0 hv0,
            bv64_ofInt_toInt_se ut.u1 hu1, bv64_ofInt_toInt_se ut.v1 hv1,
            bv64_ofInt_toInt_se ut.u2 hu2, bv64_ofInt_toInt_se ut.v2 hv2]
        fguard_ok hFail => hEqBv
        fsteps_straight
        exact ih (i + 1#64) (nat_sub_step_se hiLt hLen64Lt)
          ⟨nat_le_succ_of_lt_se hiLt hLen64Lt,
            prev_extend_se hiLt hLen64Lt hPrev
              (fun _ => ⟨hu0, hv0, hu1, hv1, hu2, hv2, intSign_eq_of_bv64 hEqBv⟩)⟩
      · fsteps_straight
        have hEnd : i.toNat = uvTris.length := Nat.le_antisymm hiLe (hLen64 ▸ hiGeBv)
        exact hQ 1#64 (Or.inl rfl) (fun _ =>
          ⟨hTrisPos, hWantInt, fun k hk => hPrev k (hEnd ▸ hk) hk⟩)
  · fsteps_straight
    refine wp_jnz_ne64 (fun _ => ?_) (fun hOne => by fsteps_straight; exact hJw (Or.inl hOne))
    fguard_ok hFail => hNeg
    fsteps_straight; exact hJw (Or.inr hNeg)

#assert_std3 brep_check_uv_tris_jacobian_wp

/-! ## 6. Reusable `SegCert` for All `3` Stage-2b Shell Export Guards -/

public theorem brepShellExport_allFns_wf : AllFns Fn.Wf brepShellExport_fns :=
  ⟨brep_check_export_loops_wf, brep_check_mesh_watertight_wf,
    brep_check_uv_tris_jacobian_wf, trivial⟩

public theorem brepShellExportSpecs_sigs :
    brepShellExportSpecs.map SpecEntry.sig = brepShellExport_fns.map Fn.sig := rfl

public theorem brepShellExportSegCert :
    SegCert brepTier0Specs brepShellExport_fns brepShellExportSpecs := by
  intro Γ hDeps _
  have hOrient : Γ.Has "brep_orient2d_i128" brepOrient2dI128Spec :=
    hDeps.has (e := ⟨"brep_orient2d_i128", [i64, i64, i64, i64, i64, i64], [i64],
      brepOrient2dI128Spec, false⟩) (by simp [brepTier0Specs]) (by xfree)
  exact ⟨
    ⟨⟨rfl, rfl, rfl⟩, brep_check_export_loops_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_check_mesh_watertight_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_check_uv_tris_jacobian_wp Γ hOrient⟩,
    trivial⟩

#assert_std3 brepShellExport_allFns_wf
#assert_std3 brepShellExportSpecs_sigs
#assert_std3 brepShellExportSegCert

end LeanQbe.T.Examples.BRep.Proofs
