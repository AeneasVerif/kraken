/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelPoly
public import LeanQbe.T.Examples.BRep.Spec.VKernelPoly
public import LeanQbe.T.Examples.BRep.Proofs.VKernelPolyMath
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
# FrameCalc V2.10 Core WP Proofs (`1`–`8`) for Stage V1a Polyhedral VKernel
  (`BRep/Proofs/VKernelPolyCoreWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`) WP proofs for functions `1`–`8` of
`BRep/Src/VKernelPoly.lean` plus reusable `array64` / BitVec / separation-logic helpers:
1. `brep_vk_gcd_u64_wp`
2. `brep_vk_umul64_hi_wp`
3. `brep_vk_mul128_hi_wp`
4. `brep_vk_mul_u64_i64_hi_wp`
5. `brep_vk_hom_pt_eq_wp`
6. `brep_vk_orient2d_wp`
7. `brep_vk_proj_uv_wp`
8. `brep_vk_pair_twins_wp`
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

/-! ## 1. Reusable Load/Store, `array64`, & BitVec Helpers (all `vkPoly*` prefixed) -/

public theorem vkPoly_wp_load64 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a) k) m := ⟨v, h, hk⟩

public theorem vkPoly_wp_store64 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v a : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i64 a) (hk : wp Γ Q X k (storeMem m i64 a v)) :
    wp Γ Q X (Expr.store (t := i64) (Arg.var v) (Arg.var a) k) m := ⟨hok, hk⟩

public theorem vkPoly_wp_load32 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 32} {k : BitVec 32 → Expr Val Cont rs}
    (h : loadVal m i32 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i32 (Arg.var a) k) m := ⟨v, h, hk⟩

public theorem vkPoly_wp_store32 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v : BitVec 32} {a : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i32 a) (hk : wp Γ Q X k (storeMem m i32 a v)) :
    wp Γ Q X (Expr.store (t := i32) (Arg.var v) (Arg.var a) k) m := ⟨hok, hk⟩

public theorem vkPoly_bv64_ofNat_toNat {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

public theorem vkPoly_bv64_add1_toNat {x : BitVec 64} (hx : x.toNat + 1 < 2 ^ 64) :
    (x + (1 : BitVec 64)).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show BitVec.toNat (1 : BitVec 64) = 1 from rfl, Nat.mod_eq_of_lt hx]

public theorem vkPoly_bv64_ofInt_toInt {v : Int} (hv : vkPolyInI64 v) :
    (BitVec.ofInt 64 v).toInt = v :=
  BitVec.toInt_ofInt_eq_self (by decide) hv.1 hv.2

public theorem vkPoly_bv64_toInt_inRange (x : BitVec 64) : vkPolyInI64 x.toInt :=
  ⟨x.le_toInt, x.toInt_lt⟩

public theorem vkPoly_bv64_mul_stride (base i : BitVec 64) (s : Nat) (hs : s < 2 ^ 64) :
    base + i * BitVec.ofNat 64 s = base + BitVec.ofNat 64 (s * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, vkPoly_bv64_ofNat_toNat hs, BitVec.toNat_ofNat, Nat.mul_comm]

public theorem vkPoly_bv64_add_mul_stride (base a b : BitVec 64) (s : Nat)
    (hs : s < 2 ^ 64) (hab : a.toNat + b.toNat < 2 ^ 64) :
    base + (a + b) * BitVec.ofNat 64 s = base + BitVec.ofNat 64 (s * (a.toNat + b.toNat)) := by
  rw [vkPoly_bv64_mul_stride base (a + b) s hs, BitVec.toNat_add, Nat.mod_eq_of_lt hab]

public theorem vkPoly_bv64_shift_le_iff {v : Int} (hv : vkPolyInI64 v)
    {B : Nat} (hB : B < 2 ^ 60) :
    ((BitVec.ofInt 64 v).toNat + B) % 2 ^ 64 ≤ 2 * B ↔ (-(B : Int) ≤ v ∧ v ≤ (B : Int)) := by
  have htoInt : (BitVec.ofInt 64 v).toInt = v := vkPoly_bv64_ofInt_toInt hv
  rw [BitVec.toInt_eq_toNat_cond] at htoInt
  generalize hn : (BitVec.ofInt 64 v).toNat = n at htoInt ⊢
  have hlt64 : n < 2 ^ 64 := hn ▸ (BitVec.ofInt 64 v).isLt
  split at htoInt <;> subst htoInt
  · omega
  · omega

public theorem vkPoly_bv64_bound_ok {v : Int} (hv : vkPolyInI64 v) {B : Nat} (hB : B < 2 ^ 60)
    (h : ¬ BitVec.toNat (BitVec.ofNat 64 (2 * B)) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (BitVec.ofNat 64 B)) % 2 ^ 64) :
    -(B : Int) ≤ v ∧ v ≤ (B : Int) := by
  rw [vkPoly_bv64_ofNat_toNat (by omega), vkPoly_bv64_ofNat_toNat (by omega)] at h
  exact (vkPoly_bv64_shift_le_iff hv hB).mp (Nat.le_of_not_lt h)

public theorem vkPoly_bv64_bound_fail {v : Int} (hv : vkPolyInI64 v) {B : Nat} (hB : B < 2 ^ 60)
    (h : BitVec.toNat (BitVec.ofNat 64 (2 * B)) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (BitVec.ofNat 64 B)) % 2 ^ 64) :
    ¬ (-(B : Int) ≤ v ∧ v ≤ (B : Int)) := by
  rw [vkPoly_bv64_ofNat_toNat (by omega), vkPoly_bv64_ofNat_toNat (by omega)] at h
  exact fun hb => Nat.not_lt.mpr ((vkPoly_bv64_shift_le_iff hv hB).mpr hb) h

public theorem vkPoly_bv64_or3_zero_iff (x y z : BitVec 64) :
    ((x ||| y) ||| z) = 0#64 ↔ x = 0#64 ∧ y = 0#64 ∧ z = 0#64 := by
  have h2 : ∀ a b : BitVec 64, (a ||| b) = 0#64 ↔ a = 0#64 ∧ b = 0#64 := fun a b =>
    ⟨fun h => ⟨BitVec.eq_of_getElem_eq fun k hk => by
        have h1 := congrArg (fun u : BitVec 64 => u[k]'hk) h
        simp only [BitVec.getElem_or, BitVec.getElem_zero, Bool.or_eq_false_iff] at h1 ⊢
        exact h1.1,
      BitVec.eq_of_getElem_eq fun k hk => by
        have h1 := congrArg (fun u : BitVec 64 => u[k]'hk) h
        simp only [BitVec.getElem_or, BitVec.getElem_zero, Bool.or_eq_false_iff] at h1 ⊢
        exact h1.2⟩,
     fun ⟨ha, hb⟩ => by rw [ha, hb]; rfl⟩
  rw [h2, h2, and_assoc]

public theorem vkPoly_bv64_ofInt_eq_zero_iff {v : Int} (hv : vkPolyInI64 v) :
    BitVec.ofInt 64 v = 0#64 ↔ v = 0 :=
  ⟨fun h => by have hi := congrArg BitVec.toInt h; rwa [vkPoly_bv64_ofInt_toInt hv] at hi,
   fun h => by subst h; rfl⟩

public theorem vkPoly_array64_load {base : BitVec 64} {ws : List (BitVec 64)} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (array64 base ws ⋆ R) m) {idx : Nat} (hi : idx < ws.length) :
    loadVal m i64 (base + BitVec.ofNat 64 (8 * idx)) = some (ws[idx]'hi) := by
  have h := loadVal_array64 (a := base) (xs := ws) (i := idx) hi hm
  simpa [show (BitVec.ofNat 64 idx) * 8#64 = BitVec.ofNat 64 (8 * idx) by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, Nat.mul_comm]] using h

public theorem vkPoly_array64_store {base : BitVec 64} {ws : List (BitVec 64)} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (array64 base ws ⋆ R) m) {idx : Nat} (hi : idx < ws.length)
    (v : BitVec 64) :
    storeOk m i64 (base + BitVec.ofNat 64 (8 * idx)) ∧
    (array64 base (ws.set idx v) ⋆ R) (storeMem m i64 (base + BitVec.ofNat 64 (8 * idx)) v) := by
  have h := store_array64 (a := base) (xs := ws) (i := idx) v hi hm
  simpa [show (BitVec.ofNat 64 idx) * 8#64 = BitVec.ofNat 64 (8 * idx) by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, Nat.mul_comm]] using h

public theorem vkPoly_array64_load_off {base : BitVec 64} {ws : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (array64 base ws ⋆ R) m)
    {stride i off : Nat} (hi : stride * i + off < ws.length) :
    loadVal m i64 (base + BitVec.ofNat 64 (8 * stride * i) + BitVec.ofNat 64 (8 * off)) =
      some (ws[stride * i + off]'hi) := by
  have hAddr : base + BitVec.ofNat 64 (8 * stride * i) + BitVec.ofNat 64 (8 * off) =
      base + BitVec.ofNat 64 (8 * (stride * i + off)) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hE : 8 * stride * i + 8 * off = 8 * (stride * i + off) := by
      rw [Nat.mul_assoc, ← Nat.mul_add]
    rw [← Nat.add_mod, hE]
  rw [hAddr]; exact vkPoly_array64_load hm hi

public theorem vkPoly_array64_store_off {base : BitVec 64} {ws : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (array64 base ws ⋆ R) m)
    {stride i off : Nat} (hi : stride * i + off < ws.length) (v : BitVec 64) :
    storeOk m i64 (base + BitVec.ofNat 64 (8 * stride * i) + BitVec.ofNat 64 (8 * off)) ∧
    (array64 base (ws.set (stride * i + off) v) ⋆ R)
      (storeMem m i64 (base + BitVec.ofNat 64 (8 * stride * i) + BitVec.ofNat 64 (8 * off)) v) := by
  have hAddr : base + BitVec.ofNat 64 (8 * stride * i) + BitVec.ofNat 64 (8 * off) =
      base + BitVec.ofNat 64 (8 * (stride * i + off)) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hE : 8 * stride * i + 8 * off = 8 * (stride * i + off) := by
      rw [Nat.mul_assoc, ← Nat.mul_add]
    rw [← Nat.add_mod, hE]
  rw [hAddr]; exact vkPoly_array64_store hm hi v

public theorem vkPoly_fail6_iff {P : Prop} (hN : ¬ P) : (6#64 : BitVec 64) = 1#64 ↔ P :=
  ⟨fun h => absurd h (by decide), fun hp => False.elim (hN hp)⟩

public theorem vkPoly_loop_exit_eq {i len : BitVec 64} {n : Nat}
    (hle : i.toNat ≤ n) (hlen : len.toNat = n) (hge : ¬ i.toNat < len.toNat) :
    i.toNat = n := by omega

public theorem vkPoly_loop_step_inv {P : Nat → Prop} {i n : Nat} (hi : i < n)
    (hPrev : ∀ k, k < i → P k) (hCur : P i) :
    ∀ k, k < i + 1 → P k := by
  intro k hk; by_cases hEq : k = i
  · subst hEq; exact hCur
  · exact hPrev k (by omega)

/-- Convert an owned `VkPolyShellOutAt` heap region into read-only `VkPolyShellRoAt` (for
self-certifying tail calls to `brep_vk_check_shell_wf`). -/
public theorem vkPoly_shellOutAt_to_ro {bufsPtr hdrPtr : BitVec 64} {caps : VkPolyCaps}
    {sh : VkPolyShellModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkPolyShellOutAt bufsPtr hdrPtr caps sh ⋆ R) m)
    (hV : sh.hdr.nVerts ≤ caps.vCap) (hS : sh.hdr.nSurfs ≤ caps.sCap)
    (hF : sh.hdr.nFaces ≤ caps.fCap) (hL : sh.hdr.nLoops ≤ caps.lCap)
    (hH : sh.hdr.nHes ≤ caps.heCap) :
    VkPolyShellRoAt hdrPtr bufsPtr sh caps m := by
  obtain ⟨m1, m2, hunion, hdisj, hOut, hR⟩ := sep_iff.mp hm
  rcases hOut with ⟨vPtr, sPtr, fPtr, lPtr, hPtr, hWs, vWs, sWs, fWs, lWs, heWs,
    hVC, hSC, hFC, hLC, hHC, hHL, hVL, hSL, hFL, hLL, hHeL, hShEq, hSep⟩
  let bWs : List (BitVec 64) :=
    [ vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap
    , fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap
    , hPtr, BitVec.ofNat 64 caps.heCap ]
  have hmFull : (array64 bufsPtr bWs ⋆
      (array64 hdrPtr hWs ⋆ array64 vPtr vWs ⋆ array64 sPtr sWs ⋆
      array64 fPtr fWs ⋆ array64 lPtr lWs ⋆ array64 hPtr heWs ⋆ R)) m := by
    have h1 : ((array64 bufsPtr bWs ⋆
      array64 hdrPtr hWs ⋆ array64 vPtr vWs ⋆ array64 sPtr sWs ⋆
      array64 fPtr fWs ⋆ array64 lPtr lWs ⋆ array64 hPtr heWs) ⋆ R) m :=
      sep_iff.mpr ⟨m1, m2, hunion, hdisj, hSep, hR⟩
    fperm h1
  have hBufLoad : ∀ k (hk : k < 10),
      loadVal m i64 (bufsPtr + BitVec.ofNat 64 (8 * k)) =
        some (bWs[k]'(by simp [bWs]; omega)) := fun k hk =>
    vkPoly_array64_load hmFull (by simp [bWs]; omega)
  have hHdrM : (array64 hdrPtr hWs ⋆ (array64 bufsPtr bWs ⋆ array64 vPtr vWs ⋆ array64 sPtr sWs ⋆
      array64 fPtr fWs ⋆ array64 lPtr lWs ⋆ array64 hPtr heWs ⋆ R)) m := by fperm hmFull
  have hVM : (array64 vPtr vWs ⋆ (array64 bufsPtr bWs ⋆ array64 hdrPtr hWs ⋆ array64 sPtr sWs ⋆
      array64 fPtr fWs ⋆ array64 lPtr lWs ⋆ array64 hPtr heWs ⋆ R)) m := by fperm hmFull
  have hSM : (array64 sPtr sWs ⋆ (array64 bufsPtr bWs ⋆ array64 hdrPtr hWs ⋆ array64 vPtr vWs ⋆
      array64 fPtr fWs ⋆ array64 lPtr lWs ⋆ array64 hPtr heWs ⋆ R)) m := by fperm hmFull
  have hFM : (array64 fPtr fWs ⋆ (array64 bufsPtr bWs ⋆ array64 hdrPtr hWs ⋆ array64 vPtr vWs ⋆
      array64 sPtr sWs ⋆ array64 lPtr lWs ⋆ array64 hPtr heWs ⋆ R)) m := by fperm hmFull
  have hLM : (array64 lPtr lWs ⋆ (array64 bufsPtr bWs ⋆ array64 hdrPtr hWs ⋆ array64 vPtr vWs ⋆
      array64 sPtr sWs ⋆ array64 fPtr fWs ⋆ array64 hPtr heWs ⋆ R)) m := by fperm hmFull
  have hHeM : (array64 hPtr heWs ⋆ (array64 bufsPtr bWs ⋆ array64 hdrPtr hWs ⋆ array64 vPtr vWs ⋆
      array64 sPtr sWs ⋆ array64 fPtr fWs ⋆ array64 lPtr lWs ⋆ R)) m := by fperm hmFull
  have hGetD : ∀ (ws : List (BitVec 64)) (k : Nat) (hk : k < ws.length),
      ws[k]?.getD 0#64 = ws[k]'hk := fun ws k hk => by
    rw [List.getElem?_eq_getElem hk, Option.getD_some]
  have hGetD' : ∀ (ws : List (BitVec 64)) (k : Nat) (hk : k < ws.length),
      ws.getD k 0#64 = ws[k]'hk := fun ws k hk => by
    rw [List.getD_eq_getElem?_getD, hGetD ws k hk]
  subst hShEq
  dsimp only [vkPolyDecShell, vkPolyDecHdr] at hV hS hF hL hH ⊢
  refine ⟨vPtr, sPtr, fPtr, lPtr, hPtr, ?_, by omega, by omega, by omega, by omega, by omega,
    by simpa [bWs, BitVec.add_zero] using hBufLoad 0 (by decide),
    by simpa [bWs] using hBufLoad 1 (by decide),
    by simpa [bWs] using hBufLoad 2 (by decide),
    by simpa [bWs] using hBufLoad 3 (by decide),
    by simpa [bWs] using hBufLoad 4 (by decide),
    by simpa [bWs] using hBufLoad 5 (by decide),
    by simpa [bWs] using hBufLoad 6 (by decide),
    by simpa [bWs] using hBufLoad 7 (by decide),
    by simpa [bWs] using hBufLoad 8 (by decide),
    by simpa [bWs] using hBufLoad 9 (by decide),
    by simp, by simp, by simp, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨(hWs.getD 0 0#64).isLt, (hWs.getD 1 0#64).isLt, (hWs.getD 2 0#64).isLt,
      (hWs.getD 3 0#64).isLt, (hWs.getD 4 0#64).isLt,
      vkPoly_bv64_toInt_inRange _, (hWs.getD 6 0#64).isLt, (hWs.getD 7 0#64).isLt,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h0 := vkPoly_array64_load hHdrM (idx := 0) (by omega)
      simpa [hGetD hWs 0 (by omega)] using h0
    · have h1 := vkPoly_array64_load hHdrM (idx := 1) (by omega)
      simpa [hGetD hWs 1 (by omega)] using h1
    · have h2 := vkPoly_array64_load hHdrM (idx := 2) (by omega)
      simpa [hGetD hWs 2 (by omega)] using h2
    · have h3 := vkPoly_array64_load hHdrM (idx := 3) (by omega)
      simpa [hGetD hWs 3 (by omega)] using h3
    · have h4 := vkPoly_array64_load hHdrM (idx := 4) (by omega)
      simpa [hGetD hWs 4 (by omega)] using h4
    · have h5 := vkPoly_array64_load hHdrM (idx := 5) (by omega)
      simpa [hGetD hWs 5 (by omega), BitVec.ofInt_toInt] using h5
    · have h6 := vkPoly_array64_load hHdrM (idx := 6) (by omega)
      simpa [hGetD hWs 6 (by omega)] using h6
    · have h7 := vkPoly_array64_load hHdrM (idx := 7) (by omega)
      simpa [hGetD hWs 7 (by omega)] using h7
  · intro i hi
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range, VkPolyVertRoAt, vkPolyDecVert]
    refine ⟨vkPoly_bv64_toInt_inRange _, vkPoly_bv64_toInt_inRange _,
      vkPoly_bv64_toInt_inRange _, vkPoly_bv64_toInt_inRange _, ?_, ?_, ?_, ?_⟩
    · simpa [hGetD vWs (4 * i) (by omega), BitVec.ofInt_toInt] using
        vkPoly_array64_load_off hVM (stride := 4) (i := i) (off := 0) (by omega)
    · simpa [hGetD vWs (4 * i + 1) (by omega), BitVec.ofInt_toInt] using
        vkPoly_array64_load_off hVM (stride := 4) (i := i) (off := 1) (by omega)
    · simpa [hGetD vWs (4 * i + 2) (by omega), BitVec.ofInt_toInt] using
        vkPoly_array64_load_off hVM (stride := 4) (i := i) (off := 2) (by omega)
    · simpa [hGetD vWs (4 * i + 3) (by omega), BitVec.ofInt_toInt] using
        vkPoly_array64_load_off hVM (stride := 4) (i := i) (off := 3) (by omega)
  · intro i hi
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range, VkPolySurfRoAt, vkPolyDecSurf]
    refine ⟨(sWs.getD (8 * i) 0#64).isLt, vkPoly_bv64_toInt_inRange _,
      vkPoly_bv64_toInt_inRange _, vkPoly_bv64_toInt_inRange _,
      vkPoly_bv64_toInt_inRange _, vkPoly_bv64_toInt_inRange _,
      (sWs.getD (8 * i + 6) 0#64).isLt, (sWs.getD (8 * i + 7) 0#64).isLt,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [hGetD sWs (8 * i) (by omega)] using
        vkPoly_array64_load_off hSM (stride := 8) (i := i) (off := 0) (by omega)
    · simpa [hGetD sWs (8 * i + 1) (by omega), BitVec.ofInt_toInt] using
        vkPoly_array64_load_off hSM (stride := 8) (i := i) (off := 1) (by omega)
    · simpa [hGetD sWs (8 * i + 2) (by omega), BitVec.ofInt_toInt] using
        vkPoly_array64_load_off hSM (stride := 8) (i := i) (off := 2) (by omega)
    · simpa [hGetD sWs (8 * i + 3) (by omega), BitVec.ofInt_toInt] using
        vkPoly_array64_load_off hSM (stride := 8) (i := i) (off := 3) (by omega)
    · simpa [hGetD sWs (8 * i + 4) (by omega), BitVec.ofInt_toInt] using
        vkPoly_array64_load_off hSM (stride := 8) (i := i) (off := 4) (by omega)
    · simpa [hGetD sWs (8 * i + 5) (by omega), BitVec.ofInt_toInt] using
        vkPoly_array64_load_off hSM (stride := 8) (i := i) (off := 5) (by omega)
    · simpa [hGetD sWs (8 * i + 6) (by omega)] using
        vkPoly_array64_load_off hSM (stride := 8) (i := i) (off := 6) (by omega)
    · simpa [hGetD sWs (8 * i + 7) (by omega)] using
        vkPoly_array64_load_off hSM (stride := 8) (i := i) (off := 7) (by omega)
  · intro i hi
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range, VkPolyFaceRoAt, vkPolyDecFace]
    refine ⟨(fWs.getD (4 * i) 0#64).isLt, (fWs.getD (4 * i + 1) 0#64).isLt,
      (fWs.getD (4 * i + 2) 0#64).isLt, (fWs.getD (4 * i + 3) 0#64).isLt, ?_, ?_, ?_, ?_⟩
    · simpa [hGetD fWs (4 * i) (by omega)] using
        vkPoly_array64_load_off hFM (stride := 4) (i := i) (off := 0) (by omega)
    · simpa [hGetD fWs (4 * i + 1) (by omega)] using
        vkPoly_array64_load_off hFM (stride := 4) (i := i) (off := 1) (by omega)
    · simpa [hGetD fWs (4 * i + 2) (by omega)] using
        vkPoly_array64_load_off hFM (stride := 4) (i := i) (off := 2) (by omega)
    · simpa [hGetD fWs (4 * i + 3) (by omega)] using
        vkPoly_array64_load_off hFM (stride := 4) (i := i) (off := 3) (by omega)
  · intro i hi
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range, VkPolyLoopRoAt, vkPolyDecLoop]
    refine ⟨(lWs.getD (4 * i) 0#64).isLt, (lWs.getD (4 * i + 1) 0#64).isLt,
      (lWs.getD (4 * i + 2) 0#64).isLt, (lWs.getD (4 * i + 3) 0#64).isLt, ?_, ?_, ?_, ?_⟩
    · simpa [hGetD lWs (4 * i) (by omega)] using
        vkPoly_array64_load_off hLM (stride := 4) (i := i) (off := 0) (by omega)
    · simpa [hGetD lWs (4 * i + 1) (by omega)] using
        vkPoly_array64_load_off hLM (stride := 4) (i := i) (off := 1) (by omega)
    · simpa [hGetD lWs (4 * i + 2) (by omega)] using
        vkPoly_array64_load_off hLM (stride := 4) (i := i) (off := 2) (by omega)
    · simpa [hGetD lWs (4 * i + 3) (by omega)] using
        vkPoly_array64_load_off hLM (stride := 4) (i := i) (off := 3) (by omega)
  · intro i hi
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range, VkPolyHeRoAt, vkPolyDecHe]
    refine ⟨(heWs.getD (6 * i) 0#64).isLt, (heWs.getD (6 * i + 1) 0#64).isLt,
      (heWs.getD (6 * i + 2) 0#64).isLt, (heWs.getD (6 * i + 3) 0#64).isLt,
      (heWs.getD (6 * i + 4) 0#64).isLt, (heWs.getD (6 * i + 5) 0#64).isLt,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [hGetD heWs (6 * i) (by omega)] using
        vkPoly_array64_load_off hHeM (stride := 6) (i := i) (off := 0) (by omega)
    · simpa [hGetD heWs (6 * i + 1) (by omega)] using
        vkPoly_array64_load_off hHeM (stride := 6) (i := i) (off := 1) (by omega)
    · simpa [hGetD heWs (6 * i + 2) (by omega)] using
        vkPoly_array64_load_off hHeM (stride := 6) (i := i) (off := 2) (by omega)
    · simpa [hGetD heWs (6 * i + 3) (by omega)] using
        vkPoly_array64_load_off hHeM (stride := 6) (i := i) (off := 3) (by omega)
    · simpa [hGetD heWs (6 * i + 4) (by omega)] using
        vkPoly_array64_load_off hHeM (stride := 6) (i := i) (off := 4) (by omega)
    · simpa [hGetD heWs (6 * i + 5) (by omega)] using
        vkPoly_array64_load_off hHeM (stride := 6) (i := i) (off := 5) (by omega)

/-! ## 2. Functions `1`–`7` (Pure-GPR Arithmetic & 2D/3D Primitives) -/

public theorem brep_vk_gcd_u64_wp (Γ : Env) :
    ∀ xs m Q X, brepVkGcdU64Spec xs m Q X →
      Func.wp Γ brep_vk_gcd_u64.body xs m Q X := by
  dsimp only [brep_vk_gcd_u64]
  rintro ⟨a0, b0, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, brep_vk_gcd_u64_body]
  floop_inv
    (inv := fun (a, b, ()) ml =>
      ml = m ∧ Nat.gcd a.toNat b.toNat = Nat.gcd a0.toNat b0.toNat)
    (μ := fun (_, b, ()) => b.toNat)
  · fjump; exact ⟨rfl, rfl⟩
  rename_i hIH hGcd
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hbPos : 0 < b.toNat := by
        cases Nat.eq_zero_or_pos b.toNat with
        | inl hz => exfalso; exact (by assumption : b ≠ 0#64) (BitVec.eq_of_toNat_eq hz)
        | inr hp => exact hp
      have hrEq : (a - (a / b) * b).toNat = a.toNat % b.toNat := by
        have hq : (a / b).toNat = a.toNat / b.toNat := BitVec.toNat_udiv
        have hqb : (a.toNat / b.toNat) * b.toNat ≤ a.toNat := Nat.div_mul_le_self _ _
        have hmul : ((a / b) * b).toNat = (a.toNat / b.toNat) * b.toNat := by
          rw [BitVec.toNat_mul, hq, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hqb a.isLt)]
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (hmul ▸ hqb)), hmul, Nat.mul_comm]
        have hdm := Nat.div_add_mod a.toNat b.toNat; omega
      exact hrEq ▸ Nat.mod_lt a.toNat hbPos
  · ftactic =>
      have hbPos : 0 < b.toNat := by
        cases Nat.eq_zero_or_pos b.toNat with
        | inl hz => exfalso; exact (by assumption : b ≠ 0#64) (BitVec.eq_of_toNat_eq hz)
        | inr hp => exact hp
      have hrEq : (a - (a / b) * b).toNat = a.toNat % b.toNat := by
        have hq : (a / b).toNat = a.toNat / b.toNat := BitVec.toNat_udiv
        have hqb : (a.toNat / b.toNat) * b.toNat ≤ a.toNat := Nat.div_mul_le_self _ _
        have hmul : ((a / b) * b).toNat = (a.toNat / b.toNat) * b.toNat := by
          rw [BitVec.toNat_mul, hq, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hqb a.isLt)]
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (hmul ▸ hqb)), hmul, Nat.mul_comm]
        have hdm := Nat.div_add_mod a.toNat b.toNat; omega
      refine ⟨rfl, ?_⟩
      rw [hrEq, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]; exact hGcd
  ftactic =>
  have hb0 : b = 0#64 := by assumption
  subst hb0
  have hEq : a = BitVec.ofNat 64 (vkPolyGcdNat a0.toNat b0.toNat) := by
    unfold vkPolyGcdNat
    rw [← hGcd, show (0#64).toNat = 0 from rfl, Nat.gcd_zero_right]
    simp [BitVec.ofNat_toNat]
  rw [hEq]; exact hQ

public theorem brep_vk_umul64_hi_wp (Γ : Env) :
    ∀ xs m Q X, brepVkUmul64HiSpec xs m Q X →
      Func.wp Γ brep_vk_umul64_hi.body xs m Q X := by
  dsimp only [brep_vk_umul64_hi]
  rintro ⟨ua, ub, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, brep_vk_umul64_hi_body]
  sym =>
  fsteps_nogrp
  ftactic =>
  have hMask : ∀ x : BitVec 64, (x &&& 0xFFFFFFFF#64).toNat = x.toNat % 2 ^ 32 := fun x => by
    rw [BitVec.toNat_and, show (0xFFFFFFFF#64).toNat = 2 ^ 32 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
  have hShr : ∀ x : BitVec 64, (x >>> (32 : Nat)).toNat = x.toNat / 2 ^ 32 := fun x => by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have ⟨hEx, hLt⟩ := vkPoly_umul64_hi_exact ua.toNat ub.toNat ua.isLt ub.isLt
  have ha0 : ua.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have ha1 : ua.toNat / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (by have := ua.isLt; omega)
  have hb0 : ub.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hb1 : ub.toNat / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (by have := ub.isLt; omega)
  have hPow64 : 2 ^ 32 * 2 ^ 32 = 2 ^ 64 := rfl
  have hp00 : (ua.toNat % 2 ^ 32) * (ub.toNat % 2 ^ 32) < 2 ^ 64 :=
    hPow64 ▸ Nat.mul_lt_mul'' ha0 hb0
  have hp01 : (ua.toNat % 2 ^ 32) * (ub.toNat / 2 ^ 32) < 2 ^ 64 :=
    hPow64 ▸ Nat.mul_lt_mul'' ha0 hb1
  have hp10 : (ua.toNat / 2 ^ 32) * (ub.toNat % 2 ^ 32) < 2 ^ 64 :=
    hPow64 ▸ Nat.mul_lt_mul'' ha1 hb0
  have hp11 : (ua.toNat / 2 ^ 32) * (ub.toNat / 2 ^ 32) < 2 ^ 64 :=
    hPow64 ▸ Nat.mul_lt_mul'' ha1 hb1
  have hRes :
      (ua >>> (32 : Nat)) * (ub >>> (32 : Nat)) +
      (((ua &&& 0xFFFFFFFF#64) * (ub >>> (32 : Nat))) >>> (32 : Nat)) +
      (((ua >>> (32 : Nat)) * (ub &&& 0xFFFFFFFF#64)) >>> (32 : Nat)) +
      ((((ua &&& 0xFFFFFFFF#64) * (ub &&& 0xFFFFFFFF#64)) >>> (32 : Nat) +
        (((ua &&& 0xFFFFFFFF#64) * (ub >>> (32 : Nat))) &&& 0xFFFFFFFF#64) +
        (((ua >>> (32 : Nat)) * (ub &&& 0xFFFFFFFF#64)) &&& 0xFFFFFFFF#64)) >>> (32 : Nat)) =
      BitVec.ofNat 64 (vkPolyUmul64Hi ua.toNat ub.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [vkPoly_bv64_ofNat_toNat hLt, ← hEx]
    have hM00 : ((ua &&& 0xFFFFFFFF#64) * (ub &&& 0xFFFFFFFF#64)).toNat =
        (ua.toNat % 2 ^ 32) * (ub.toNat % 2 ^ 32) := by
      rw [BitVec.toNat_mul, hMask, hMask, Nat.mod_eq_of_lt hp00]
    have hM01 : ((ua &&& 0xFFFFFFFF#64) * (ub >>> (32 : Nat))).toNat =
        (ua.toNat % 2 ^ 32) * (ub.toNat / 2 ^ 32) := by
      rw [BitVec.toNat_mul, hMask, hShr, Nat.mod_eq_of_lt hp01]
    have hM10 : ((ua >>> (32 : Nat)) * (ub &&& 0xFFFFFFFF#64)).toNat =
        (ua.toNat / 2 ^ 32) * (ub.toNat % 2 ^ 32) := by
      rw [BitVec.toNat_mul, hShr, hMask, Nat.mod_eq_of_lt hp10]
    have hM11 : ((ua >>> (32 : Nat)) * (ub >>> (32 : Nat))).toNat =
        (ua.toNat / 2 ^ 32) * (ub.toNat / 2 ^ 32) := by
      rw [BitVec.toNat_mul, hShr, hShr, Nat.mod_eq_of_lt hp11]
    have hMidLt : (ua.toNat % 2 ^ 32) * (ub.toNat % 2 ^ 32) / 2 ^ 32 +
        (ua.toNat % 2 ^ 32) * (ub.toNat / 2 ^ 32) % 2 ^ 32 +
        (ua.toNat / 2 ^ 32) * (ub.toNat % 2 ^ 32) % 2 ^ 32 < 2 ^ 64 := by
      have h1 : (ua.toNat % 2 ^ 32) * (ub.toNat % 2 ^ 32) / 2 ^ 32 < 2 ^ 32 :=
        Nat.div_lt_of_lt_mul (by omega)
      have h2 := Nat.mod_lt ((ua.toNat % 2 ^ 32) * (ub.toNat / 2 ^ 32)) (by decide : 0 < 2 ^ 32)
      have h3 := Nat.mod_lt ((ua.toNat / 2 ^ 32) * (ub.toNat % 2 ^ 32)) (by decide : 0 < 2 ^ 32)
      omega
    have hMidToNat :
        ((((ua &&& 0xFFFFFFFF#64) * (ub &&& 0xFFFFFFFF#64)) >>> (32 : Nat)) +
         (((ua &&& 0xFFFFFFFF#64) * (ub >>> (32 : Nat))) &&& 0xFFFFFFFF#64) +
         (((ua >>> (32 : Nat)) * (ub &&& 0xFFFFFFFF#64)) &&& 0xFFFFFFFF#64)).toNat =
        (ua.toNat % 2 ^ 32) * (ub.toNat % 2 ^ 32) / 2 ^ 32 +
        (ua.toNat % 2 ^ 32) * (ub.toNat / 2 ^ 32) % 2 ^ 32 +
        (ua.toNat / 2 ^ 32) * (ub.toNat % 2 ^ 32) % 2 ^ 32 := by
      rw [BitVec.toNat_add, BitVec.toNat_add, hShr, hMask, hMask, hM00, hM01, hM10]; omega
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
        hM11, hShr, hShr, hShr, hM01, hM10, hMidToNat]
    omega
  have hMaskN : (4294967295 : BitVec 64) = 0xFFFFFFFF#64 := rfl
  rw [hMaskN, hRes]; exact hQ

public theorem brep_vk_mul128_hi_wp (Γ : Env)
    (hUmul : Γ.Has "brep_vk_umul64_hi" brepVkUmul64HiSpec) :
    ∀ xs m Q X, brepVkMul128HiSpec xs m Q X →
      Func.wp Γ brep_vk_mul128_hi.body xs m Q X := by
  dsimp only [brep_vk_mul128_hi]
  rintro ⟨a, b, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, brep_vk_mul128_hi_body]
  apply wp_call_of_spec; apply hUmul
  dsimp only [vals, Arg.val, brepVkUmul64HiSpec]
  have hHD := vkPoly_mul128_hi_hackers_delight a b
  dsimp only at hHD
  sym =>
  fsteps
  · ftactic =>
      have haS : a.slt 0#64 = true := by assumption
      have hbS : b.slt 0#64 = true := by assumption
      simp only [haS, hbS, ↓reduceIte] at hHD; rwa [hHD]
  · ftactic =>
      have haS : a.slt 0#64 = true := by assumption
      have hbS : b.slt 0#64 = false := by assumption
      simp only [haS, hbS, Bool.false_eq_true, ↓reduceIte] at hHD; rwa [hHD]
  · ftactic =>
      have haS : a.slt 0#64 = false := by assumption
      have hbS : b.slt 0#64 = true := by assumption
      simp only [haS, hbS, Bool.false_eq_true, ↓reduceIte] at hHD; rwa [hHD]
  · ftactic =>
      have haS : a.slt 0#64 = false := by assumption
      have hbS : b.slt 0#64 = false := by assumption
      simp only [haS, hbS, Bool.false_eq_true, ↓reduceIte] at hHD; rwa [hHD]

public theorem brep_vk_mul_u64_i64_hi_wp (Γ : Env)
    (hUmul : Γ.Has "brep_vk_umul64_hi" brepVkUmul64HiSpec) :
    ∀ xs m Q X, brepVkMulU64I64HiSpec xs m Q X →
      Func.wp Γ brep_vk_mul_u64_i64_hi.body xs m Q X := by
  dsimp only [brep_vk_mul_u64_i64_hi]
  rintro ⟨ux, c, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, brep_vk_mul_u64_i64_hi_body]
  apply wp_call_of_spec; apply hUmul
  dsimp only [vals, Arg.val, brepVkUmul64HiSpec]
  have hHD := vkPoly_mul_u64_i64_hi_hackers_delight ux c
  dsimp only at hHD
  sym =>
  fsteps
  · ftactic =>
      have hcS : c.slt 0#64 = true := by assumption
      simp only [hcS, ↓reduceIte] at hHD; rwa [hHD]
  · ftactic =>
      have hcS : c.slt 0#64 = false := by assumption
      simp only [hcS, Bool.false_eq_true, ↓reduceIte] at hHD; rwa [hHD]

private theorem vkPoly_mul128_eq_iff {x1 y1 x2 y2 : Int}
    (hx1 : vkPolyInI64 x1) (hy1 : vkPolyInI64 y1) (hx2 : vkPolyInI64 x2) (hy2 : vkPolyInI64 y2) :
    (BitVec.ofInt 64 x1 * BitVec.ofInt 64 y1 = BitVec.ofInt 64 x2 * BitVec.ofInt 64 y2 ∧
     BitVec.ofInt 64 (vkPolyMul128Hi x1 y1) = BitVec.ofInt 64 (vkPolyMul128Hi x2 y2)) ↔
    x1 * y1 = x2 * y2 := by
  have hR1 := vkPoly_mul128_reconstruct (BitVec.ofInt 64 x1) (BitVec.ofInt 64 y1)
  have hR2 := vkPoly_mul128_reconstruct (BitVec.ofInt 64 x2) (BitVec.ofInt 64 y2)
  rw [vkPoly_bv64_ofInt_toInt hx1, vkPoly_bv64_ofInt_toInt hy1] at hR1
  rw [vkPoly_bv64_ofInt_toInt hx2, vkPoly_bv64_ofInt_toInt hy2] at hR2
  have hHiIn : ∀ a b : Int, vkPolyInI64 a → vkPolyInI64 b →
      vkPolyInI64 (vkPolyMul128Hi a b) := by
    intro a b ha hb
    unfold vkPolyInI64 vkPolyMul128Hi at *
    have hP : -(2 ^ 126 : Int) ≤ a * b ∧ a * b ≤ 2 ^ 126 := by
      have ha' : -(2 ^ 63 : Int) ≤ a ∧ a ≤ 2 ^ 63 := by omega
      have hb' : -(2 ^ 63 : Int) ≤ b ∧ b ≤ 2 ^ 63 := by omega
      have hNat : a.natAbs ≤ 2 ^ 63 ∧ b.natAbs ≤ 2 ^ 63 := by omega
      have hMul : a.natAbs * b.natAbs ≤ 2 ^ 63 * 2 ^ 63 := Nat.mul_le_mul hNat.1 hNat.2
      rw [← Int.natAbs_mul] at hMul; omega
    have hf : (a * b).fdiv (2 ^ 64 : Int) = (a * b) / (2 ^ 64 : Int) := by
      rw [Int.fdiv_eq_ediv]; simp
    rw [hf]; omega
  constructor
  · intro ⟨hLo, hHi⟩
    have hHiEq : vkPolyMul128Hi x1 y1 = vkPolyMul128Hi x2 y2 := by
      have hi := congrArg BitVec.toInt hHi
      rwa [vkPoly_bv64_ofInt_toInt (hHiIn x1 y1 hx1 hy1),
           vkPoly_bv64_ofInt_toInt (hHiIn x2 y2 hx2 hy2)] at hi
    rw [← hR1, ← hR2, hLo, hHiEq]
  · intro hEq
    refine ⟨?_, by rw [vkPolyMul128Hi, vkPolyMul128Hi, hEq]⟩
    apply BitVec.eq_of_toNat_eq
    have h1 := congrArg (fun z : Int => z % (2 ^ 64 : Int)) hEq
    rw [← hR1, ← hR2] at h1
    have hlt1 := (BitVec.ofInt 64 x1 * BitVec.ofInt 64 y1).isLt
    have hlt2 := (BitVec.ofInt 64 x2 * BitVec.ofInt 64 y2).isLt
    omega

public theorem brep_vk_hom_pt_eq_wp (Γ : Env)
    (hMulHi : Γ.Has "brep_vk_mul128_hi" brepVkMul128HiSpec) :
    ∀ xs m Q X, brepVkHomPtEqSpec xs m Q X →
      Func.wp Γ brep_vk_hom_pt_eq.body xs m Q X := by
  dsimp only [brep_vk_hom_pt_eq]
  rintro ⟨aPtr, bPtr, ⟨⟩⟩ m Q X ⟨va, vb, hVa, hVb, hQ⟩
  rcases hVa with ⟨axR, ayR, azR, awR, lax, lay, laz, law⟩
  rcases hVb with ⟨bxR, byR, bzR, bwR, lbx, lby, lbz, lbw⟩
  have hRet0 : ¬ (0 < va.w ∧ 0 < vb.w ∧ homPtEq va.toHomPt3 vb.toHomPt3 = true) →
      Q (0#64, ()) m := by
    intro hN
    have hF : (decide (0 < va.w ∧ 0 < vb.w) && homPtEq va.toHomPt3 vb.toHomPt3) = false := by
      cases hd : decide (0 < va.w ∧ 0 < vb.w) <;> cases he : homPtEq va.toHomPt3 vb.toHomPt3
      · rfl
      · rfl
      · rfl
      · exfalso; exact hN ⟨(of_decide_eq_true hd).1, (of_decide_eq_true hd).2, he⟩
    dsimp only at hQ; rw [hF] at hQ; exact hQ
  have hRet1 : 0 < va.w → 0 < vb.w → homPtEq va.toHomPt3 vb.toHomPt3 = true →
      Q (1#64, ()) m := by
    intro h1 h2 h3
    have hT : (decide (0 < va.w ∧ 0 < vb.w) && homPtEq va.toHomPt3 vb.toHomPt3) = true := by
      simp [h1, h2, h3]
    dsimp only at hQ; rw [hT] at hQ; exact hQ
  dsimp only [Func.wp, brep_vk_hom_pt_eq_body]
  sym =>
  fsteps_nogrp; ftactic => apply vkPoly_wp_load64 law
  fsteps_nogrp; ftactic => apply vkPoly_wp_load64 lbw
  fsteps_nogrp
  · ftactic =>
      have haw : va.w ≤ 0 := by
        have h := BitVec.sle_iff_toInt_le.mp (by assumption)
        rwa [vkPoly_bv64_ofInt_toInt awR] at h
      exact hRet0 fun h => by omega
  · ftactic =>
      have hbw : vb.w ≤ 0 := by
        have h := BitVec.sle_iff_toInt_le.mp (by assumption)
        rwa [vkPoly_bv64_ofInt_toInt bwR] at h
      exact hRet0 fun h => by omega
  ftactic =>
  have hawPos : 0 < va.w := by
    have hF : (BitVec.ofInt 64 va.w).sle 0#64 = false := by assumption
    have h : ¬ (BitVec.ofInt 64 va.w).toInt ≤ 0 := fun hle => by
      rw [BitVec.sle_iff_toInt_le.mpr hle] at hF; exact Bool.noConfusion hF
    rw [vkPoly_bv64_ofInt_toInt awR] at h; omega
  have hbwPos : 0 < vb.w := by
    have hF : (BitVec.ofInt 64 vb.w).sle 0#64 = false := by assumption
    have h : ¬ (BitVec.ofInt 64 vb.w).toInt ≤ 0 := fun hle => by
      rw [BitVec.sle_iff_toInt_le.mpr hle] at hF; exact Bool.noConfusion hF
    rw [vkPoly_bv64_ofInt_toInt bwR] at h; omega
  apply vkPoly_wp_load64 lax
  sym =>
  fsteps_nogrp; ftactic => apply vkPoly_wp_load64 lbx
  fsteps_nogrp
  · ftactic =>
      exact hRet0 fun ⟨_, _, heq⟩ => by
        unfold homPtEq VkPolyVertModel.toHomPt3 at heq
        simp only [Bool.and_eq_true, beq_iff_eq] at heq
        exact absurd ((vkPoly_mul128_eq_iff axR bwR bxR awR).mpr heq.1.1).1 (by assumption)
  ftactic =>
  have hXlo : BitVec.ofInt 64 va.x * BitVec.ofInt 64 vb.w =
      BitVec.ofInt 64 vb.x * BitVec.ofInt 64 va.w := by assumption
  apply vkPoly_wp_load64 lax
  apply wp_call_of_spec; apply hMulHi; dsimp only [vals, Arg.val, brepVkMul128HiSpec]
  rw [vkPoly_bv64_ofInt_toInt axR, vkPoly_bv64_ofInt_toInt bwR]
  apply vkPoly_wp_load64 lbx
  apply wp_call_of_spec; apply hMulHi; dsimp only [vals, Arg.val, brepVkMul128HiSpec]
  rw [vkPoly_bv64_ofInt_toInt bxR, vkPoly_bv64_ofInt_toInt awR]
  sym =>
  fsteps_nogrp
  · ftactic =>
      exact hRet0 fun ⟨_, _, heq⟩ => by
        unfold homPtEq VkPolyVertModel.toHomPt3 at heq
        simp only [Bool.and_eq_true, beq_iff_eq] at heq
        exact absurd ((vkPoly_mul128_eq_iff axR bwR bxR awR).mpr heq.1.1).2 (by assumption)
  ftactic =>
  have hXEq : va.x * vb.w = vb.x * va.w :=
    (vkPoly_mul128_eq_iff axR bwR bxR awR).mp ⟨hXlo, by assumption⟩
  sym =>
  fsteps_nogrp; ftactic => apply vkPoly_wp_load64 lay
  fsteps_nogrp; ftactic => apply vkPoly_wp_load64 lby
  fsteps_nogrp
  · ftactic =>
      exact hRet0 fun ⟨_, _, heq⟩ => by
        unfold homPtEq VkPolyVertModel.toHomPt3 at heq
        simp only [Bool.and_eq_true, beq_iff_eq] at heq
        exact absurd ((vkPoly_mul128_eq_iff ayR bwR byR awR).mpr heq.1.2).1 (by assumption)
  ftactic =>
  have hYlo : BitVec.ofInt 64 va.y * BitVec.ofInt 64 vb.w =
      BitVec.ofInt 64 vb.y * BitVec.ofInt 64 va.w := by assumption
  sym =>
  fsteps_nogrp; ftactic => apply vkPoly_wp_load64 lay
  ftactic =>
  apply wp_call_of_spec; apply hMulHi; dsimp only [vals, Arg.val, brepVkMul128HiSpec]
  rw [vkPoly_bv64_ofInt_toInt ayR, vkPoly_bv64_ofInt_toInt bwR]
  sym =>
  fsteps_nogrp; ftactic => apply vkPoly_wp_load64 lby
  ftactic =>
  apply wp_call_of_spec; apply hMulHi; dsimp only [vals, Arg.val, brepVkMul128HiSpec]
  rw [vkPoly_bv64_ofInt_toInt byR, vkPoly_bv64_ofInt_toInt awR]
  sym =>
  fsteps_nogrp
  · ftactic =>
      exact hRet0 fun ⟨_, _, heq⟩ => by
        unfold homPtEq VkPolyVertModel.toHomPt3 at heq
        simp only [Bool.and_eq_true, beq_iff_eq] at heq
        exact absurd ((vkPoly_mul128_eq_iff ayR bwR byR awR).mpr heq.1.2).2 (by assumption)
  ftactic =>
  have hYEq : va.y * vb.w = vb.y * va.w :=
    (vkPoly_mul128_eq_iff ayR bwR byR awR).mp ⟨hYlo, by assumption⟩
  sym =>
  fsteps_nogrp; ftactic => apply vkPoly_wp_load64 laz
  fsteps_nogrp; ftactic => apply vkPoly_wp_load64 lbz
  fsteps_nogrp
  · ftactic =>
      exact hRet0 fun ⟨_, _, heq⟩ => by
        unfold homPtEq VkPolyVertModel.toHomPt3 at heq
        simp only [Bool.and_eq_true, beq_iff_eq] at heq
        exact absurd ((vkPoly_mul128_eq_iff azR bwR bzR awR).mpr heq.2).1 (by assumption)
  ftactic =>
  have hZlo : BitVec.ofInt 64 va.z * BitVec.ofInt 64 vb.w =
      BitVec.ofInt 64 vb.z * BitVec.ofInt 64 va.w := by assumption
  sym =>
  fsteps_nogrp; ftactic => apply vkPoly_wp_load64 laz
  ftactic =>
  apply wp_call_of_spec; apply hMulHi; dsimp only [vals, Arg.val, brepVkMul128HiSpec]
  rw [vkPoly_bv64_ofInt_toInt azR, vkPoly_bv64_ofInt_toInt bwR]
  sym =>
  fsteps_nogrp; ftactic => apply vkPoly_wp_load64 lbz
  ftactic =>
  apply wp_call_of_spec; apply hMulHi; dsimp only [vals, Arg.val, brepVkMul128HiSpec]
  rw [vkPoly_bv64_ofInt_toInt bzR, vkPoly_bv64_ofInt_toInt awR]
  sym =>
  fsteps_nogrp
  · ftactic =>
      exact hRet0 fun ⟨_, _, heq⟩ => by
        unfold homPtEq VkPolyVertModel.toHomPt3 at heq
        simp only [Bool.and_eq_true, beq_iff_eq] at heq
        exact absurd ((vkPoly_mul128_eq_iff azR bwR bzR awR).mpr heq.2).2 (by assumption)
  ftactic =>
  have hZEq : va.z * vb.w = vb.z * va.w :=
    (vkPoly_mul128_eq_iff azR bwR bzR awR).mp ⟨hZlo, by assumption⟩
  exact hRet1 hawPos hbwPos (by unfold homPtEq VkPolyVertModel.toHomPt3; simp [hXEq, hYEq, hZEq])

public theorem brep_vk_orient2d_wp (Γ : Env) :
    ∀ xs m Q X, brepVkOrient2dSpec xs m Q X →
      Func.wp Γ brep_vk_orient2d.body xs m Q X := by
  dsimp only [brep_vk_orient2d]
  rintro ⟨au, av, bu, bv, cu, cv, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, brep_vk_orient2d_body]
  sym =>
  fsteps_nogrp
  ftactic =>
  have hSub : ∀ x y : BitVec 64, x - y = BitVec.ofInt 64 (x.toInt - y.toInt) := fun x y => by
    rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg,
        BitVec.ofInt_toInt, BitVec.ofInt_toInt, ← BitVec.sub_eq_add_neg]
  have hMul : ∀ x y : Int, BitVec.ofInt 64 x * BitVec.ofInt 64 y = BitVec.ofInt 64 (x * y) :=
    fun x y => (BitVec.ofInt_mul (n := 64) (x := x) (y := y)).symm
  have hSubI : ∀ x y : Int, BitVec.ofInt 64 x - BitVec.ofInt 64 y = BitVec.ofInt 64 (x - y) :=
    fun x y => by rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]
  have hEq : (bu - au) * (cv - av) - (bv - av) * (cu - au) =
      BitVec.ofInt 64 (vkPolyOrient2d ⟨au.toInt, av.toInt⟩ ⟨bu.toInt, bv.toInt⟩
        ⟨cu.toInt, cv.toInt⟩) := by
    unfold vkPolyOrient2d; dsimp only
    rw [hSub bu au, hSub cv av, hSub bv av, hSub cu au, hMul, hMul, hSubI]
  rw [hEq]; exact hQ

public theorem brep_vk_proj_uv_wp (Γ : Env) :
    ∀ xs m Q X, brepVkProjUvSpec xs m Q X →
      Func.wp Γ brep_vk_proj_uv.body xs m Q X := by
  dsimp only [brep_vk_proj_uv]
  rintro ⟨vPtr, projBv, axisBv, ⟨⟩⟩ m Q X ⟨v, ⟨_, _, _, _, lx, ly, lz, _⟩, hQ⟩
  dsimp only [Func.wp, brep_vk_proj_uv_body]
  have hEqNat : ∀ (x : BitVec 64) (k : Nat), k < 2 ^ 64 → (x = BitVec.ofNat 64 k ↔ x.toNat = k) :=
    fun x k hk =>
      ⟨fun h => by rw [h, vkPoly_bv64_ofNat_toNat hk],
       fun h => BitVec.eq_of_toNat_eq (by rw [vkPoly_bv64_ofNat_toNat hk]; exact h)⟩
  sym =>
  fsteps_nogrp
  · ftactic => apply vkPoly_wp_load64 lx; sym => fsteps_nogrp; ftactic =>
      have hp : projBv.toNat = 0 := (hEqNat projBv 0 (by decide)).mp (by assumption)
      have ha : axisBv.toNat = 0 := (hEqNat axisBv 0 (by decide)).mp (by assumption)
      simpa [vkPolyProjUV, hp, ha] using hQ
  · ftactic => apply vkPoly_wp_load64 ly; sym => fsteps_nogrp; ftactic =>
      have hp : projBv.toNat = 0 := (hEqNat projBv 0 (by decide)).mp (by assumption)
      have ha : axisBv.toNat ≠ 0 := fun h =>
        (by assumption : axisBv ≠ 0#64) ((hEqNat axisBv 0 (by decide)).mpr h)
      simpa [vkPolyProjUV, hp, ha] using hQ
  · ftactic => apply vkPoly_wp_load64 ly; sym => fsteps_nogrp; ftactic =>
      have hp : projBv.toNat = 1 := (hEqNat projBv 1 (by decide)).mp (by assumption)
      have ha : axisBv.toNat = 0 := (hEqNat axisBv 0 (by decide)).mp (by assumption)
      simpa [vkPolyProjUV, hp, ha] using hQ
  · ftactic => apply vkPoly_wp_load64 lx; sym => fsteps_nogrp; ftactic =>
      have hp : projBv.toNat = 1 := (hEqNat projBv 1 (by decide)).mp (by assumption)
      have ha : axisBv.toNat ≠ 0 := fun h =>
        (by assumption : axisBv ≠ 0#64) ((hEqNat axisBv 0 (by decide)).mpr h)
      simpa [vkPolyProjUV, hp, ha] using hQ
  · ftactic => apply vkPoly_wp_load64 lz; sym => fsteps_nogrp; ftactic =>
      have hp : projBv.toNat = 2 := (hEqNat projBv 2 (by decide)).mp (by assumption)
      have ha : axisBv.toNat = 0 := (hEqNat axisBv 0 (by decide)).mp (by assumption)
      simpa [vkPolyProjUV, hp, ha] using hQ
  · ftactic => apply vkPoly_wp_load64 lx; sym => fsteps_nogrp; ftactic =>
      have hp : projBv.toNat = 2 := (hEqNat projBv 2 (by decide)).mp (by assumption)
      have ha : axisBv.toNat ≠ 0 := fun h =>
        (by assumption : axisBv ≠ 0#64) ((hEqNat axisBv 0 (by decide)).mpr h)
      simpa [vkPolyProjUV, hp, ha] using hQ
  · ftactic => apply vkPoly_wp_load64 lx; sym => fsteps_nogrp; ftactic =>
      have hp : projBv.toNat = 3 := (hEqNat projBv 3 (by decide)).mp (by assumption)
      have ha : axisBv.toNat = 0 := (hEqNat axisBv 0 (by decide)).mp (by assumption)
      simpa [vkPolyProjUV, hp, ha] using hQ
  · ftactic => apply vkPoly_wp_load64 lz; sym => fsteps_nogrp; ftactic =>
      have hp : projBv.toNat = 3 := (hEqNat projBv 3 (by decide)).mp (by assumption)
      have ha : axisBv.toNat ≠ 0 := fun h =>
        (by assumption : axisBv ≠ 0#64) ((hEqNat axisBv 0 (by decide)).mpr h)
      simpa [vkPolyProjUV, hp, ha] using hQ
  · ftactic => apply vkPoly_wp_load64 ly; sym => fsteps_nogrp; ftactic =>
      have hp : projBv.toNat = 4 := (hEqNat projBv 4 (by decide)).mp (by assumption)
      have ha : axisBv.toNat = 0 := (hEqNat axisBv 0 (by decide)).mp (by assumption)
      simpa [vkPolyProjUV, hp, ha] using hQ
  · ftactic => apply vkPoly_wp_load64 lz; sym => fsteps_nogrp; ftactic =>
      have hp : projBv.toNat = 4 := (hEqNat projBv 4 (by decide)).mp (by assumption)
      have ha : axisBv.toNat ≠ 0 := fun h =>
        (by assumption : axisBv ≠ 0#64) ((hEqNat axisBv 0 (by decide)).mpr h)
      simpa [vkPolyProjUV, hp, ha] using hQ
  · ftactic => apply vkPoly_wp_load64 lz; sym => fsteps_nogrp; ftactic =>
      have hp0 : projBv.toNat ≠ 0 := fun h =>
        (by assumption : projBv ≠ 0#64) ((hEqNat projBv 0 (by decide)).mpr h)
      have hp1 : projBv.toNat ≠ 1 := fun h =>
        (by assumption : projBv ≠ 1#64) ((hEqNat projBv 1 (by decide)).mpr h)
      have hp2 : projBv.toNat ≠ 2 := fun h =>
        (by assumption : projBv ≠ 2#64) ((hEqNat projBv 2 (by decide)).mpr h)
      have hp3 : projBv.toNat ≠ 3 := fun h =>
        (by assumption : projBv ≠ 3#64) ((hEqNat projBv 3 (by decide)).mpr h)
      have hp4 : projBv.toNat ≠ 4 := fun h =>
        (by assumption : projBv ≠ 4#64) ((hEqNat projBv 4 (by decide)).mpr h)
      have ha : axisBv.toNat = 0 := (hEqNat axisBv 0 (by decide)).mp (by assumption)
      simpa [vkPolyProjUV, hp0, hp1, hp2, hp3, hp4, ha] using hQ
  · ftactic => apply vkPoly_wp_load64 ly; sym => fsteps_nogrp; ftactic =>
      have hp0 : projBv.toNat ≠ 0 := fun h =>
        (by assumption : projBv ≠ 0#64) ((hEqNat projBv 0 (by decide)).mpr h)
      have hp1 : projBv.toNat ≠ 1 := fun h =>
        (by assumption : projBv ≠ 1#64) ((hEqNat projBv 1 (by decide)).mpr h)
      have hp2 : projBv.toNat ≠ 2 := fun h =>
        (by assumption : projBv ≠ 2#64) ((hEqNat projBv 2 (by decide)).mpr h)
      have hp3 : projBv.toNat ≠ 3 := fun h =>
        (by assumption : projBv ≠ 3#64) ((hEqNat projBv 3 (by decide)).mpr h)
      have hp4 : projBv.toNat ≠ 4 := fun h =>
        (by assumption : projBv ≠ 4#64) ((hEqNat projBv 4 (by decide)).mpr h)
      have ha : axisBv.toNat ≠ 0 := fun h =>
        (by assumption : axisBv ≠ 0#64) ((hEqNat axisBv 0 (by decide)).mpr h)
      simpa [vkPolyProjUV, hp0, hp1, hp2, hp3, hp4, ha] using hQ

/-! ## 3. Function `8`: `brep_vk_pair_twins_wp` -/

public theorem brep_vk_pair_twins_wp (Γ : Env) :
    ∀ xs m Q X, brepVkPairTwinsSpec xs m Q X →
      Func.wp Γ brep_vk_pair_twins.body xs m Q X := by
  dsimp only [brep_vk_pair_twins]
  rintro ⟨hesPtr, nhBv, ⟨⟩⟩ m Q X ⟨ws0, R, hWsLen0, hNhLt56, hm0, hQ⟩
  let nh := nhBv.toNat
  have hFail3 : ∀ ws' m', ws'.length = 6 * nh → (array64 hesPtr ws' ⋆ R) m' → Q (3#64, ()) m' :=
    fun ws' m' hl hm' => hQ 3#64 ws' m' (Or.inr rfl) hl hm' (fun h => absurd h (by decide))
  dsimp only [Func.wp, brep_vk_pair_twins_body]
  sym =>
  fsteps_nogrp
  · ftactic => exact hFail3 ws0 m hWsLen0 hm0
  · ftactic => exact hFail3 ws0 m hWsLen0 hm0
  ftactic =>
  have hNhPos : 1 ≤ nh := by
    cases Nat.eq_zero_or_pos nh with
    | inl hz => exfalso; exact (by assumption : nhBv ≠ 0#64) (BitVec.eq_of_toNat_eq hz)
    | inr hp => exact hp
  have hNhMax : nh ≤ vkPolyMaxHes := by
    have h := Nat.le_of_not_lt (by assumption : ¬ BitVec.toNat 2097152#64 < nhBv.toNat)
    simpa [vkPolyMaxHes] using h
  floop_inv
    (inv := fun (i, ()) ml =>
      i.toNat ≤ nh ∧ ∃ ws : List (BitVec 64), ws.length = 6 * nh ∧ (array64 hesPtr ws ⋆ R) ml)
    (μ := fun (i, ()) => nh - i.toNat)
  · fjump; exact ⟨Nat.zero_le _, ws0, hWsLen0, hm0⟩
  rename_i ih1 hiLe1 ws hWL hml
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hiLt : i.toNat < nh := by assumption
      have hInc := vkPoly_bv64_add1_toNat (x := i) (by omega); omega
  · ftactic =>
      have hiLt : i.toNat < nh := by assumption
      have hInc := vkPoly_bv64_add1_toNat (x := i) (by omega)
      rename_i pk1 _ hpk1L hm1
      exact ⟨by omega, pk1, by omega, hm1⟩
  ftactic =>
  floop_inv
    (inv := fun (i, ()) ml =>
      i.toNat ≤ nh ∧
      ∃ ws : List (BitVec 64), ws.length = 6 * nh ∧ (array64 hesPtr ws ⋆ R) ml ∧
      ∀ k, k < i.toNat →
        let hk := vkPolyDecHe ws k
        hk.v0 ≠ hk.v1 ∧ hk.twin < nh ∧ hk.twin ≠ k ∧
        let ht := vkPolyDecHe ws hk.twin
        ht.v0 = hk.v1 ∧ ht.v1 = hk.v0)
    (μ := fun (i, ()) => nh - i.toNat)
  · fjump; exact ⟨Nat.zero_le _, ws, hWL, hml, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  rename_i ml2 ih2 hiLe2 ws2 hWL2 hml2 hPrev
  sym =>
  fsteps_nogrp
  · ftactic => exact hFail3 ws2 ml2 hWL2 hml2
  · ftactic =>
      have hiLt : i.toNat < nh := by assumption
      have hMul48Raw : ∀ x : BitVec 64, x.toNat < nh →
          x.toNat * (48 % 2 ^ 64) % 2 ^ 64 / 8 = 6 * x.toNat ∧
          (x.toNat * (48 % 2 ^ 64) % 2 ^ 64 + 8) / 8 = 6 * x.toNat + 1 ∧
          (x.toNat * (48 % 2 ^ 64) % 2 ^ 64 + 16) / 8 = 6 * x.toNat + 2 := fun x hx => by
        have h48 : 48 % 2 ^ 64 = 48 := rfl
        rw [h48, Nat.mod_eq_of_lt (by omega)]; omega
      have hIdxI := hMul48Raw i hiLt
      have habNe : (vkPolyDecHe ws2 i.toNat).v0 ≠ (vkPolyDecHe ws2 i.toNat).v1 := by
        intro hEq; unfold vkPolyDecHe at hEq
        have h0 : ws2.getD (6 * i.toNat) 0#64 = ws2[6 * i.toNat]'(by omega) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        have h1 : ws2.getD (6 * i.toNat + 1) 0#64 = ws2[6 * i.toNat + 1]'(by omega) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        rw [h0, h1] at hEq
        have hNeBv : ws2[i.toNat * (48 % 2 ^ 64) % 2 ^ 64 / 8]'(by omega) ≠
            ws2[(i.toNat * (48 % 2 ^ 64) % 2 ^ 64 + 8) / 8]'(by omega) := by assumption
        simp only [hIdxI.1, hIdxI.2.1] at hNeBv
        exact hNeBv (BitVec.eq_of_toNat_eq hEq)
      floop_inv
        (inv := fun (found, cnt, j, ()) mlj =>
          mlj = ml2 ∧ j.toNat ≤ nh ∧
          (cnt ≠ 0#64 →
            found.toNat < nh ∧ found.toNat ≠ i.toNat ∧
            (vkPolyDecHe ws2 found.toNat).v0 = (vkPolyDecHe ws2 i.toNat).v1 ∧
            (vkPolyDecHe ws2 found.toNat).v1 = (vkPolyDecHe ws2 i.toNat).v0))
        (μ := fun (_, _, j, ()) => nh - j.toNat)
      · fjump; exact ⟨rfl, Nat.zero_le _, fun h => absurd rfl h⟩
      rename_i ih3 hjLe hFnd
      sym =>
      fsteps_nogrp
      · ftactic =>
          have hjLt : j.toNat < nh := by assumption
          apply wp_join_group (ts := [i64, i64])
            (P := fun (found', cnt', ()) mj =>
              mj = ml2 ∧
              (cnt' ≠ 0#64 →
                found'.toNat < nh ∧ found'.toNat ≠ i.toNat ∧
                (vkPolyDecHe ws2 found'.toNat).v0 = (vkPolyDecHe ws2 i.toNat).v1 ∧
                (vkPolyDecHe ws2 found'.toNat).v1 = (vkPolyDecHe ws2 i.toNat).v0))
          · rintro _J ⟨found', cnt', ⟨⟩⟩ mj ⟨rfl, hFnd'⟩
            sym =>
            fsteps_nogrp
            · ftactic =>
                have hInc := vkPoly_bv64_add1_toNat (x := j) (by omega); omega
            ftactic =>
            have hInc := vkPoly_bv64_add1_toNat (x := j) (by omega)
            exact ⟨rfl, by omega, hFnd'⟩
          · intro J hJ
            sym =>
            fsteps_nogrp
            · ftactic =>
                have hjNe : j.toNat ≠ i.toNat :=
                  fun h => (by assumption : j ≠ i) (BitVec.eq_of_toNat_eq h)
                have hIdxJ := hMul48Raw j hjLt
                have hEq0 : ws2[j.toNat * (48 % 2 ^ 64) % 2 ^ 64 / 8]'(by omega) =
                    ws2[(i.toNat * (48 % 2 ^ 64) % 2 ^ 64 + 8) / 8]'(by omega) := by assumption
                have hEq1 : ws2[(j.toNat * (48 % 2 ^ 64) % 2 ^ 64 + 8) / 8]'(by omega) =
                    ws2[i.toNat * (48 % 2 ^ 64) % 2 ^ 64 / 8]'(by omega) := by assumption
                simp only [hIdxI.1, hIdxI.2.1, hIdxJ.1, hIdxJ.2.1] at hEq0 hEq1
                refine ⟨rfl, fun _ => ⟨hjLt, hjNe, ?_, ?_⟩⟩
                · unfold vkPolyDecHe
                  simp only [List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem (show 6 * j.toNat < ws2.length by omega),
                    List.getElem?_eq_getElem (show 6 * i.toNat + 1 < ws2.length by omega),
                    Option.getD_some]
                  exact congrArg BitVec.toNat hEq0
                · unfold vkPolyDecHe
                  simp only [List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem (show 6 * j.toNat + 1 < ws2.length by omega),
                    List.getElem?_eq_getElem (show 6 * i.toNat < ws2.length by omega),
                    Option.getD_some]
                  exact congrArg BitVec.toNat hEq1
            · ftactic => exact ⟨rfl, hFnd⟩
            · ftactic => exact ⟨rfl, hFnd⟩
            · ftactic => exact ⟨rfl, hFnd⟩
      · ftactic => exact hFail3 ws2 ml2 hWL2 hml2
      · ftactic =>
          have hInc := vkPoly_bv64_add1_toNat (x := i) (by omega); omega
      ftactic =>
      have hCnt1 : cnt = 1#64 := by assumption
      have ⟨hfLt, hfNe, hfV0, hfV1⟩ := hFnd (by rw [hCnt1]; decide)
      have hInc := vkPoly_bv64_add1_toNat (x := i) (by omega)
      rename_i pk hPkEq hPkLen hPkM
      have hPkEq' : pk = ws2.set (6 * i.toNat + 2) found := by
        have hM48 : (i * 48#64).toNat = i.toNat * (48 % 2 ^ 64) % 2 ^ 64 := by
          rw [BitVec.toNat_mul, BitVec.toNat_ofNat]
        rw [hPkEq, hM48, hIdxI.2.2]
      have hDecOther : ∀ r, r < nh →
          (vkPolyDecHe pk r).v0 = (vkPolyDecHe ws2 r).v0 ∧
          (vkPolyDecHe pk r).v1 = (vkPolyDecHe ws2 r).v1 ∧
          (r ≠ i.toNat → (vkPolyDecHe pk r).twin = (vkPolyDecHe ws2 r).twin) := by
        intro r hr
        unfold vkPolyDecHe
        simp only [hPkEq', List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (show 6 * r < (ws2.set _ _).length by simp [hWL2]; omega),
          List.getElem?_eq_getElem (show 6 * r + 1 < (ws2.set _ _).length by simp [hWL2]; omega),
          List.getElem?_eq_getElem (show 6 * r + 2 < (ws2.set _ _).length by simp [hWL2]; omega),
          List.getElem?_eq_getElem (show 6 * r < ws2.length by omega),
          List.getElem?_eq_getElem (show 6 * r + 1 < ws2.length by omega),
          List.getElem?_eq_getElem (show 6 * r + 2 < ws2.length by omega),
          Option.getD_some]
        refine ⟨by rw [List.getElem_set_ne (by omega)],
                by rw [List.getElem_set_ne (by omega)],
                fun hne => by rw [List.getElem_set_ne (by omega)]⟩
      have hDecSelf : (vkPolyDecHe pk i.toNat).twin = found.toNat := by
        unfold vkPolyDecHe; dsimp only
        rw [hPkEq', List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem
              (show 6 * i.toNat + 2 < (ws2.set _ _).length by simp [hWL2]; omega),
            Option.getD_some]
        simp [List.getElem_set_self]
      refine ⟨by omega, pk, by rw [hPkLen, hWL2], hPkM, fun k hk => ?_⟩
      by_cases hlt : k < i.toNat
      · have hp := hPrev k hlt
        have ⟨hv0, hv1, htw⟩ := hDecOther k (by omega)
        have ⟨htv0, htv1, _⟩ := hDecOther (vkPolyDecHe ws2 k).twin hp.2.1
        rw [hv0, hv1, htw (by omega), htv0, htv1]
        exact hp
      · have hkEq : k = i.toNat := by omega
        subst hkEq
        have ⟨hv0, hv1, _⟩ := hDecOther i.toNat hiLt
        have ⟨htv0, htv1, _⟩ := hDecOther found.toNat hfLt
        rw [hv0, hv1, hDecSelf, htv0, htv1]
        exact ⟨habNe, hfLt, hfNe, hfV0, hfV1⟩
  ftactic =>
  have hiEq : i.toNat = nh := by omega
  apply hQ 1#64 ws2 ml2 (Or.inl rfl) hWL2 hml2
  intro _; exact ⟨hNhPos, hNhMax, fun k hk => hPrev k (hiEq ▸ hk)⟩

public theorem vkPoly_bv64_slt_int {v c : Int} (hv : vkPolyInI64 v) (hc : vkPolyInI64 c) :
    (BitVec.ofInt 64 v).slt (BitVec.ofInt 64 c) = true ↔ v < c := by
  rw [BitVec.slt_iff_toInt_lt, vkPoly_bv64_ofInt_toInt hv, vkPoly_bv64_ofInt_toInt hc]

public theorem vkPoly_bv64_not_slt_int {v c : Int} (hv : vkPolyInI64 v) (hc : vkPolyInI64 c)
    (h : (BitVec.ofInt 64 v).slt (BitVec.ofInt 64 c) = false) : c ≤ v := by
  have hN : ¬ v < c := fun hlt => by
    rw [(vkPoly_bv64_slt_int hv hc).mpr hlt] at h; exact Bool.noConfusion h
  omega

public theorem vkPoly_bv64_nat_lt_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).toNat < (BitVec.ofNat 64 b).toNat ↔ a < b := by
  rw [vkPoly_bv64_ofNat_toNat ha, vkPoly_bv64_ofNat_toNat hb]

public theorem vkPoly_bv64_nat_eq_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b :=
  ⟨fun h => by
    have ht := congrArg BitVec.toNat h
    rwa [vkPoly_bv64_ofNat_toNat ha, vkPoly_bv64_ofNat_toNat hb] at ht,
   fun h => by subst h; rfl⟩

public theorem vkPoly_bv64_int_eq_iff {a b : Int} (ha : vkPolyInI64 a) (hb : vkPolyInI64 b) :
    BitVec.ofInt 64 a = BitVec.ofInt 64 b ↔ a = b :=
  ⟨fun h => by
    have ht := congrArg BitVec.toInt h
    rwa [vkPoly_bv64_ofInt_toInt ha, vkPoly_bv64_ofInt_toInt hb] at ht,
   fun h => by subst h; rfl⟩

public theorem vkPoly_getD_eq {α : Type} [Inhabited α] (xs : List α) {k : Nat}
    (hk : k < xs.length) :
    xs.getD k default = xs[k]'hk := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]


#assert_std3 vkPoly_wp_load64
#assert_std3 vkPoly_wp_store64
#assert_std3 vkPoly_wp_load32
#assert_std3 vkPoly_wp_store32
#assert_std3 vkPoly_bv64_ofNat_toNat
#assert_std3 vkPoly_bv64_add1_toNat
#assert_std3 vkPoly_bv64_ofInt_toInt
#assert_std3 vkPoly_bv64_toInt_inRange
#assert_std3 vkPoly_bv64_mul_stride
#assert_std3 vkPoly_bv64_add_mul_stride
#assert_std3 vkPoly_bv64_shift_le_iff
#assert_std3 vkPoly_bv64_bound_ok
#assert_std3 vkPoly_bv64_bound_fail
#assert_std3 vkPoly_bv64_or3_zero_iff
#assert_std3 vkPoly_bv64_ofInt_eq_zero_iff
#assert_std3 vkPoly_array64_load
#assert_std3 vkPoly_array64_store
#assert_std3 vkPoly_array64_load_off
#assert_std3 vkPoly_array64_store_off
#assert_std3 vkPoly_fail6_iff
#assert_std3 vkPoly_loop_exit_eq
#assert_std3 vkPoly_loop_step_inv
#assert_std3 vkPoly_shellOutAt_to_ro
#assert_std3 brep_vk_gcd_u64_wp
#assert_std3 brep_vk_umul64_hi_wp
#assert_std3 brep_vk_mul128_hi_wp
#assert_std3 brep_vk_mul_u64_i64_hi_wp
#assert_std3 brep_vk_hom_pt_eq_wp
#assert_std3 brep_vk_orient2d_wp
#assert_std3 brep_vk_proj_uv_wp
#assert_std3 brep_vk_pair_twins_wp
#assert_std3 vkPoly_bv64_slt_int
#assert_std3 vkPoly_bv64_not_slt_int
#assert_std3 vkPoly_bv64_nat_lt_iff
#assert_std3 vkPoly_bv64_nat_eq_iff
#assert_std3 vkPoly_bv64_int_eq_iff
#assert_std3 vkPoly_getD_eq

end LeanQbe.T.Examples.BRep.Proofs
