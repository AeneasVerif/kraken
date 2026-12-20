/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelPoly
public import LeanQbe.T.Examples.BRep.Spec.VKernelPoly
public import LeanQbe.T.Examples.BRep.Proofs.VKernelPolyMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelPolyCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelPolyWfWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelPolyFrameKit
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
# FrameCalc V2.10 ProfileProd Bridge WP Proofs (`14`–`16`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`) WP proofs for functions `14`–`16`:
* `14`: `brep_vk_prof_copy_vs_wp`
* `15`: `brep_vk_prof_fill_topo_wp`
* `16`: `brep_vk_from_profile_prod_wp`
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

private theorem cv_ld_eq0 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {A : Mem 64 → Prop}
    {mR m : Mem 64} {base i : BitVec 64} {s : Nat} {v : BitVec 64}
    {k : BitVec 64 → Expr Val Cont rs}
    (hs : s < 2 ^ 64) (hm : (A ⋆ Eq mR) m)
    (h : loadVal mR i64 (base + BitVec.ofNat 64 (s * i.toNat)) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var (base + i * BitVec.ofNat 64 s)) k) m := by
  rw [vkPoly_bv64_mul_stride base i s hs]; exact ⟨v, vkPoly_load_eq hm h, hk⟩

private theorem cv_ld_eq {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {A : Mem 64 → Prop}
    {mR m : Mem 64} {base i : BitVec 64} {s off : Nat} {v : BitVec 64}
    {k : BitVec 64 → Expr Val Cont rs}
    (hs : s < 2 ^ 64) (hm : (A ⋆ Eq mR) m)
    (h : loadVal mR i64 (base + BitVec.ofNat 64 (s * i.toNat) + BitVec.ofNat 64 off) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64
      (Arg.var (base + i * BitVec.ofNat 64 s + BitVec.ofNat 64 off)) k) m := by
  rw [vkPoly_bv64_mul_stride base i s hs]; exact ⟨v, vkPoly_load_eq hm h, hk⟩

private theorem cv_ld_raw {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {A : Mem 64 → Prop}
    {mR m : Mem 64} {a v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (hm : (A ⋆ Eq mR) m) (h : loadVal mR i64 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a) k) m := ⟨v, vkPoly_load_eq hm h, hk⟩

private theorem cv_stride4 (i : BitVec 64) {cap : Nat} (hi : i.toNat < cap) (hcap : cap < 2 ^ 56) :
    (i * 32#64).toNat / 8 = 4 * i.toNat ∧
    ((i * 32#64).toNat + 8) / 8 = 4 * i.toNat + 1 ∧
    ((i * 32#64).toNat + 16) / 8 = 4 * i.toNat + 2 ∧
    ((i * 32#64).toNat + 24) / 8 = 4 * i.toNat + 3 := by
  have hm : (i * 32#64).toNat = 32 * i.toNat := by
    rw [BitVec.toNat_mul, show (32#64 : BitVec 64).toNat = 32 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
  rw [hm]; omega

private theorem cv_stride6 (i : BitVec 64) {cap : Nat} (hi : i.toNat < cap) (hcap : cap < 2 ^ 56) :
    (i * 48#64).toNat / 8 = 6 * i.toNat ∧
    ((i * 48#64).toNat + 8) / 8 = 6 * i.toNat + 1 ∧
    ((i * 48#64).toNat + 16) / 8 = 6 * i.toNat + 2 ∧
    ((i * 48#64).toNat + 24) / 8 = 6 * i.toNat + 3 ∧
    ((i * 48#64).toNat + 32) / 8 = 6 * i.toNat + 4 ∧
    ((i * 48#64).toNat + 40) / 8 = 6 * i.toNat + 5 := by
  have hm : (i * 48#64).toNat = 48 * i.toNat := by
    rw [BitVec.toNat_mul, show (48#64 : BitVec 64).toNat = 48 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
  rw [hm]; omega

private theorem cv_stride8 (i : BitVec 64) {cap : Nat} (hi : i.toNat < cap) (hcap : cap < 2 ^ 56) :
    (i * 64#64).toNat / 8 = 8 * i.toNat ∧
    ((i * 64#64).toNat + 8) / 8 = 8 * i.toNat + 1 ∧
    ((i * 64#64).toNat + 16) / 8 = 8 * i.toNat + 2 ∧
    ((i * 64#64).toNat + 24) / 8 = 8 * i.toNat + 3 ∧
    ((i * 64#64).toNat + 32) / 8 = 8 * i.toNat + 4 ∧
    ((i * 64#64).toNat + 40) / 8 = 8 * i.toNat + 5 ∧
    ((i * 64#64).toNat + 48) / 8 = 8 * i.toNat + 6 ∧
    ((i * 64#64).toNat + 56) / 8 = 8 * i.toNat + 7 := by
  have hm : (i * 64#64).toNat = 64 * i.toNat := by
    rw [BitVec.toNat_mul, show (64#64 : BitVec 64).toNat = 64 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
  rw [hm]; omega

private theorem cv_inc_dec {i : BitVec 64} {n : Nat} (hi : i.toNat < n) (hn : n < 2 ^ 64) :
    n - (i + 1).toNat < n - i.toNat := by
  have := vkPoly_bv64_add1_toNat (x := i) (by omega); omega

private theorem cv_inc_le {i : BitVec 64} {n : Nat} (hi : i.toNat < n) (hn : n < 2 ^ 64) :
    (i + 1).toNat ≤ n := by
  have := vkPoly_bv64_add1_toNat (x := i) (by omega); omega

/-! ## 2. `14`: `brep_vk_prof_copy_vs_wp` -/

public theorem brep_vk_prof_copy_vs_wp (Γ : Env) :
    ∀ xs m Q X, brepVkProfCopyVsSpec xs m Q X →
      Func.wp Γ brep_vk_prof_copy_vs.body xs m Q X := by
  dsimp only [brep_vk_prof_copy_vs]
  rintro ⟨pbufsPtr, outBufsPtr, nvBv, nsBv, ⟨⟩⟩ m Q X
    ⟨inpPtr, pcntPtr, vPtr, sPtr, fPtr, lPtr, hPtr, loops, mSegs,
     verts, surfs, faces, hes, cnts, caps, vWs0, sWs0, R,
     hnvEq, hnsEq, hnvCap, hnsCap, hVC, hSC, hFC, hLC, hHC,
     hvLen0, hsLen0, hm0, hRoR, hQ⟩
  let outBufsA : Mem 64 → Prop := array64 outBufsPtr
    [ vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap
    , fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap
    , hPtr, BitVec.ofNat 64 caps.heCap ]
  have hmV0 : (array64 vPtr vWs0 ⋆ (outBufsA ⋆ array64 sPtr sWs0 ⋆ R)) m := by fperm hm0
  obtain ⟨mV0, mR1, hu1, hdj1, hV0, hR1⟩ := sep_iff.mp hmV0
  have hmV1 : (array64 vPtr vWs0 ⋆ Eq mR1) m := sep_iff.mpr ⟨mV0, mR1, hu1, hdj1, hV0, rfl⟩
  have hOutV1 : loadVal mR1 i64 outBufsPtr = some vPtr := by
    have hR1' : (outBufsA ⋆ (array64 sPtr sWs0 ⋆ R)) mR1 := by fperm hR1
    have h0 := vkPoly_array64_load hR1' (idx := 0) (by simp)
    simpa [BitVec.add_zero] using h0
  have hRo1 : VkPolyProfBundleRoAt inpPtr pbufsPtr pcntPtr loops mSegs
      verts surfs faces hes cnts mR1 := by
    obtain ⟨mB1, mR0, huR, hdjR, hB1, hRm0⟩ := sep_iff.mp (by fperm hR1 :
      ((outBufsA ⋆ array64 sPtr sWs0) ⋆ R) mR1)
    exact vkPoly_profBundle_frame (sep_iff.mpr ⟨mB1, mR0, huR, hdjR, hB1, rfl⟩) (hRoR mR0 hRm0)
  rcases hRo1 with ⟨_, _, pvPtr, psPtr, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    lpv, _, lps, _, _, _, _, _, _, _, _, _, _, hPVRo, hPSRo, _, _⟩
  clear hm0 hmV0
  dsimp only [Func.wp, brep_vk_prof_copy_vs_body]
  floop_inv
    (inv := fun (i, ()) ml =>
      i.toNat ≤ nvBv.toNat ∧
      ∃ vWs : List (BitVec 64), vWs.length = 4 * caps.vCap ∧
        (array64 vPtr vWs ⋆ Eq mR1) ml ∧
        ∀ k (hk : k < verts.length), k < i.toNat → vkPolyDecVert vWs k = verts[k]'hk)
    (μ := fun (i, ()) => nvBv.toNat - i.toNat)
  · fjump; exact ⟨Nat.zero_le _, vWs0, hvLen0, hmV1, fun _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
  rename_i mlV ihV hiLeV vWs hvLen hmlV hVPrev
  constructor
  · intro hcLt
    have hiLt : i.toNat < nvBv.toNat := vkPoly_ult_true hcLt
    have hiVL : i.toNat < verts.length := by omega
    have ⟨vxI, vyI, vzI, vwI, lx, ly, lz, lw⟩ := hPVRo i.toNat hiVL
    dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, liftCmp, CmpOp.evalBits, vals, Arg.val]
    have ⟨hOk1, hm1⟩ := vkPoly_st0 i 4 (BitVec.ofInt 64 (verts[i.toNat]'hiVL).x)
      (by decide) (by omega) hmlV
    have ⟨hOk2, hm2⟩ := vkPoly_stOff i 4 1 (BitVec.ofInt 64 (verts[i.toNat]'hiVL).y)
      (by decide) (by simp; omega) hm1
    have ⟨hOk3, hm3⟩ := vkPoly_stOff i 4 2 (BitVec.ofInt 64 (verts[i.toNat]'hiVL).z)
      (by decide) (by simp; omega) hm2
    have ⟨hOk4, hm4⟩ := vkPoly_stOff i 4 3 (BitVec.ofInt 64 (verts[i.toNat]'hiVL).w)
      (by decide) (by simp; omega) hm3
    refine ⟨_, vkPoly_load_eq hmlV hOutV1, _, vkPoly_load_eq hmlV lpv,
      _, vkPoly_load_eq0 (by decide) hmlV lx, hOk1,
      _, vkPoly_load_eq hm1 hOutV1, _, vkPoly_load_eq hm1 lpv,
      _, vkPoly_load_eq_off (by decide) hm1 ly, hOk2,
      _, vkPoly_load_eq hm2 hOutV1, _, vkPoly_load_eq hm2 lpv,
      _, vkPoly_load_eq_off (by decide) hm2 lz, hOk3,
      _, vkPoly_load_eq hm3 hOutV1, _, vkPoly_load_eq hm3 lpv,
      _, vkPoly_load_eq_off (by decide) hm3 lw, hOk4, ?_⟩
    apply ihV (i + 1, ()) _ (cv_inc_dec hiLt (by omega))
    dsimp only
    have ⟨hSelf, hOth⟩ := vkPoly_decVert_set4 vWs (i := i.toNat) (by omega)
      (BitVec.ofInt 64 (verts[i.toNat]'hiVL).x) (BitVec.ofInt 64 (verts[i.toNat]'hiVL).y)
      (BitVec.ofInt 64 (verts[i.toNat]'hiVL).z) (BitVec.ofInt 64 (verts[i.toNat]'hiVL).w)
    have hInc := vkPoly_bv64_add1_toNat (x := i) (by omega)
    refine ⟨cv_inc_le hiLt (by omega), _, by simp [hvLen], hm4, fun k hk hlt1 => ?_⟩
    by_cases hlt : k < i.toNat
    · rw [hOth k (by omega)]; exact hVPrev k hk hlt
    · have hkEq : k = i.toNat := by omega
      subst hkEq; rw [hSelf, vkPoly_bv64_ofInt_toInt vxI, vkPoly_bv64_ofInt_toInt vyI,
        vkPoly_bv64_ofInt_toInt vzI, vkPoly_bv64_ofInt_toInt vwI]
  intro hcGe
  dsimp only [Arg.val] at hcGe
  have hiEqV : i.toNat = nvBv.toNat := by have := vkPoly_ult_false hcGe; omega
  have hVertsDone : ∀ k (hk : k < verts.length), vkPolyDecVert vWs k = verts[k]'hk :=
    fun k hk => hVPrev k hk (by omega)
  have hFull1 : (array64 sPtr sWs0 ⋆ (outBufsA ⋆ array64 vPtr vWs ⋆ R)) mlV := by
    have := vkPoly_sep_eq_weaken hR1 hmlV; fperm this
  obtain ⟨mS0, mR2, hu2, hdj2, hS0, hR2⟩ := sep_iff.mp hFull1
  have hmS1 : (array64 sPtr sWs0 ⋆ Eq mR2) mlV := sep_iff.mpr ⟨mS0, mR2, hu2, hdj2, hS0, rfl⟩
  have hOutS2 : loadVal mR2 i64 (outBufsPtr + 16#64) = some sPtr := by
    have hR2' : (outBufsA ⋆ (array64 vPtr vWs ⋆ R)) mR2 := by fperm hR2
    have h2 := vkPoly_array64_load hR2' (idx := 2) (by simp); simpa using h2
  have hRo2 : VkPolyProfBundleRoAt inpPtr pbufsPtr pcntPtr loops mSegs
      verts surfs faces hes cnts mR2 := by
    obtain ⟨mB2, mR0, huR, hdjR, hB2, hRm0⟩ := sep_iff.mp (by fperm hR2 :
      ((outBufsA ⋆ array64 vPtr vWs) ⋆ R) mR2)
    exact vkPoly_profBundle_frame (sep_iff.mpr ⟨mB2, mR0, huR, hdjR, hB2, rfl⟩) (hRoR mR0 hRm0)
  rcases hRo2 with ⟨_, _, _, psPtr2, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, lps2, _, _, _, _, _, _, _, _, _, _, _, hPSRo2, _, _⟩
  clear ihV hiLeV hVPrev hPVRo hPSRo lpv lps hmlV hR1 hOutV1 hFull1 hmV1
  floop_inv
    (inv := fun (i, ()) ml =>
      i.toNat ≤ nsBv.toNat ∧
      ∃ sWs : List (BitVec 64), sWs.length = 8 * caps.sCap ∧
        (array64 sPtr sWs ⋆ Eq mR2) ml ∧
        ∀ k (hk : k < surfs.length), k < i.toNat →
          let sf := surfs[k]'hk
          vkPolyDecSurf sWs k =
            ⟨sf.kind - 1, sf.p0, sf.p1, sf.p2, sf.p3, sf.orient, sf.tag0, sf.tag1⟩)
    (μ := fun (i, ()) => nsBv.toNat - i.toNat)
  · fjump; exact ⟨Nat.zero_le _, sWs0, hsLen0, hmS1, fun _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
  rename_i mlS ihS hiLeS sWs hsLen hmlS hSPrev
  constructor
  · intro hcLt
    have hiLt : i.toNat < nsBv.toNat := vkPoly_ult_true hcLt
    have hiSL : i.toNat < surfs.length := by omega
    have ⟨sk64, p0I, p1I, p2I, p3I, oriI, t064, t164,
          lsk, lp0, lp1, lp2, lp3, lori, lt0, lt1⟩ := hPSRo2 i.toNat hiSL
    dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, liftCmp, CmpOp.evalBits, vals, Arg.val]
    refine ⟨_, vkPoly_load_eq hmlS lps2, _, vkPoly_load_eq0 (by decide) hmlS lsk, ?_, ?_⟩
    · intro _
      exact hQ 6#64 vWs sWs mlS (Or.inr rfl) hvLen hsLen
        (by have := vkPoly_sep_eq_weaken hR2 hmlS; fperm this) (fun h => absurd h (by decide))
    intro hNe0
    constructor
    · intro _
      exact hQ 6#64 vWs sWs mlS (Or.inr rfl) hvLen hsLen
        (by have := vkPoly_sep_eq_weaken hR2 hmlS; fperm this) (fun h => absurd h (by decide))
    intro _
    have hpkPos : 1 ≤ (surfs[i.toNat]'hiSL).kind := by
      have hne : BitVec.ofNat 64 (surfs[i.toNat]'hiSL).kind ≠ 0#64 := by simpa using hNe0
      have hnz : (surfs[i.toNat]'hiSL).kind ≠ 0 := fun h =>
        hne ((vkPoly_bv64_nat_eq_iff sk64 (by decide)).mpr h)
      omega
    have hpkSub : (BitVec.ofNat 64 (surfs[i.toNat]'hiSL).kind - 1#64).toNat =
        (surfs[i.toNat]'hiSL).kind - 1 := by
      rw [BitVec.toNat_sub_of_le
            (by rw [BitVec.le_def, vkPoly_bv64_ofNat_toNat sk64]; exact hpkPos),
          vkPoly_bv64_ofNat_toNat sk64]; rfl
    have ⟨hOk1, hm1⟩ := vkPoly_st0 i 8 (BitVec.ofNat 64 (surfs[i.toNat]'hiSL).kind - 1#64)
      (by decide) (by omega) hmlS
    have ⟨hOk2, hm2⟩ := vkPoly_stOff i 8 1 (BitVec.ofInt 64 (surfs[i.toNat]'hiSL).p0)
      (by decide) (by simp; omega) hm1
    have ⟨hOk3, hm3⟩ := vkPoly_stOff i 8 2 (BitVec.ofInt 64 (surfs[i.toNat]'hiSL).p1)
      (by decide) (by simp; omega) hm2
    have ⟨hOk4, hm4⟩ := vkPoly_stOff i 8 3 (BitVec.ofInt 64 (surfs[i.toNat]'hiSL).p2)
      (by decide) (by simp; omega) hm3
    have ⟨hOk5, hm5⟩ := vkPoly_stOff i 8 4 (BitVec.ofInt 64 (surfs[i.toNat]'hiSL).p3)
      (by decide) (by simp; omega) hm4
    have ⟨hOk6, hm6⟩ := vkPoly_stOff i 8 5 (BitVec.ofInt 64 (surfs[i.toNat]'hiSL).orient)
      (by decide) (by simp; omega) hm5
    have ⟨hOk7, hm7⟩ := vkPoly_stOff i 8 6 (BitVec.ofNat 64 (surfs[i.toNat]'hiSL).tag0)
      (by decide) (by simp; omega) hm6
    have ⟨hOk8, hm8⟩ := vkPoly_stOff i 8 7 (BitVec.ofNat 64 (surfs[i.toNat]'hiSL).tag1)
      (by decide) (by simp; omega) hm7
    refine ⟨_, vkPoly_load_eq hmlS hOutS2, hOk1,
      _, vkPoly_load_eq hm1 hOutS2, _, vkPoly_load_eq hm1 lps2,
      _, vkPoly_load_eq_off (by decide) hm1 lp0, hOk2,
      _, vkPoly_load_eq hm2 hOutS2, _, vkPoly_load_eq hm2 lps2,
      _, vkPoly_load_eq_off (by decide) hm2 lp1, hOk3,
      _, vkPoly_load_eq hm3 hOutS2, _, vkPoly_load_eq hm3 lps2,
      _, vkPoly_load_eq_off (by decide) hm3 lp2, hOk4,
      _, vkPoly_load_eq hm4 hOutS2, _, vkPoly_load_eq hm4 lps2,
      _, vkPoly_load_eq_off (by decide) hm4 lp3, hOk5,
      _, vkPoly_load_eq hm5 hOutS2, _, vkPoly_load_eq hm5 lps2,
      _, vkPoly_load_eq_off (by decide) hm5 lori, hOk6,
      _, vkPoly_load_eq hm6 hOutS2, _, vkPoly_load_eq hm6 lps2,
      _, vkPoly_load_eq_off (by decide) hm6 lt0, hOk7,
      _, vkPoly_load_eq hm7 hOutS2, _, vkPoly_load_eq hm7 lps2,
      _, vkPoly_load_eq_off (by decide) hm7 lt1, hOk8, ?_⟩
    apply ihS (i + 1, ()) _ (cv_inc_dec hiLt (by omega))
    dsimp only
    have ⟨hSelf, hOth⟩ := vkPoly_decSurf_set8 sWs (i := i.toNat) (by omega)
      (BitVec.ofNat 64 (surfs[i.toNat]'hiSL).kind - 1#64)
      (BitVec.ofInt 64 (surfs[i.toNat]'hiSL).p0) (BitVec.ofInt 64 (surfs[i.toNat]'hiSL).p1)
      (BitVec.ofInt 64 (surfs[i.toNat]'hiSL).p2) (BitVec.ofInt 64 (surfs[i.toNat]'hiSL).p3)
      (BitVec.ofInt 64 (surfs[i.toNat]'hiSL).orient)
      (BitVec.ofNat 64 (surfs[i.toNat]'hiSL).tag0)
      (BitVec.ofNat 64 (surfs[i.toNat]'hiSL).tag1)
    have hInc := vkPoly_bv64_add1_toNat (x := i) (by omega)
    refine ⟨cv_inc_le hiLt (by omega), _, by simp [hsLen], hm8, fun k hk hlt1 => ?_⟩
    by_cases hlt : k < i.toNat
    · rw [hOth k (by omega)]; exact hSPrev k hk hlt
    · have hkEq : k = i.toNat := by omega
      subst hkEq
      rw [hSelf, hpkSub, vkPoly_bv64_ofInt_toInt p0I, vkPoly_bv64_ofInt_toInt p1I,
        vkPoly_bv64_ofInt_toInt p2I, vkPoly_bv64_ofInt_toInt p3I,
        vkPoly_bv64_ofInt_toInt oriI, vkPoly_bv64_ofNat_toNat t064,
        vkPoly_bv64_ofNat_toNat t164]
  intro hcGe
  dsimp only [Arg.val] at hcGe
  have hiEqS : i.toNat = nsBv.toNat := by have := vkPoly_ult_false hcGe; omega
  exact hQ 1#64 vWs sWs mlS (Or.inl rfl) hvLen hsLen
    (by have := vkPoly_sep_eq_weaken hR2 hmlS; fperm this)
    (fun _ => ⟨hVertsDone, fun k hk => hSPrev k hk (by omega)⟩)

/-! ## 3. `15`: `brep_vk_prof_fill_topo_wp` -/

private theorem cv_add_vv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a, Arg.var b, ())) k) m := h

private theorem cv_add_vi {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a, Arg.imm b, ())) k) m := h

private theorem cv_add_iv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.add i64) (Arg.imm a, Arg.var b, ())) k) m := h

private theorem cv_mul_vi {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a * b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var a, Arg.imm b, ())) k) m := h

private theorem cv_mul_iv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a * b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.imm a, Arg.var b, ())) k) m := h

private theorem cv_copy_v {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.copy i64) (Arg.var a, ())) k) m := h

private theorem cv_copy_i {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.copy i64) (Arg.imm a, ())) k) m := h

private theorem cv_sext32_0 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (0#64, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 0#32, ())) k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, lift1, vals, Arg.val]
  have heq : (0#32 : BitVec 32).signExtend 64 = 0#64 := by decide
  rw [heq]; exact h

private theorem cv_sext32_1 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (1#64, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1#32, ())) k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, lift1, vals, Arg.val]
  have heq : (1#32 : BitVec 32).signExtend 64 = 1#64 := by decide
  rw [heq]; exact h

private theorem cv_prof_cap_dec (fWs0 : List (BitVec 64)) {fCap nl t0 t1 : Nat}
    (hfLen0 : fWs0.length = 4 * fCap) (hFCap : 2 ≤ fCap)
    (hNl64 : nl < 2 ^ 64) (ht0 : t0 < 2 ^ 64) (ht1 : t1 < 2 ^ 64) :
    let fWs1 := (((((((fWs0.set (4 * (0#64 : BitVec 64).toNat) 0#64).set
      (4 * (0#64 : BitVec 64).toNat + 1) 0#64).set
      (4 * (0#64 : BitVec 64).toNat + 2) (BitVec.ofNat 64 nl)).set
      (4 * (0#64 : BitVec 64).toNat + 3) (BitVec.ofNat 64 t0)).set
      (4 * (1#64 : BitVec 64).toNat) 1#64).set
      (4 * (1#64 : BitVec 64).toNat + 1) (BitVec.ofNat 64 nl)).set
      (4 * (1#64 : BitVec 64).toNat + 2) (BitVec.ofNat 64 nl)).set
      (4 * (1#64 : BitVec 64).toNat + 3) (BitVec.ofNat 64 t1)
    fWs1.length = 4 * fCap ∧
    vkPolyDecFace fWs1 0 = ⟨0, 0, nl, t0⟩ ∧
    vkPolyDecFace fWs1 1 = ⟨1, nl, nl, t1⟩ := by
  have hNlBv := vkPoly_bv64_ofNat_toNat hNl64
  have ⟨hS0, _⟩ := vkPoly_decFace_set4 fWs0 (i := 0) (by omega)
    0#64 0#64 (BitVec.ofNat 64 nl) (BitVec.ofNat 64 t0)
  have ⟨hS1, hO1⟩ := vkPoly_decFace_set4
    ((((fWs0.set (4 * 0) 0#64).set (4 * 0 + 1) 0#64).set (4 * 0 + 2) (BitVec.ofNat 64 nl)).set
      (4 * 0 + 3) (BitVec.ofNat 64 t0))
    (i := 1) (by simp; omega)
    1#64 (BitVec.ofNat 64 nl) (BitVec.ofNat 64 nl) (BitVec.ofNat 64 t1)
  refine ⟨by simp [hfLen0], ?_, ?_⟩
  · change vkPolyDecFace
      ((((((((fWs0.set (4 * 0) 0#64).set (4 * 0 + 1) 0#64).set (4 * 0 + 2)
        (BitVec.ofNat 64 nl)).set (4 * 0 + 3) (BitVec.ofNat 64 t0)).set
        (4 * 1) 1#64).set (4 * 1 + 1) (BitVec.ofNat 64 nl)).set
        (4 * 1 + 2) (BitVec.ofNat 64 nl)).set (4 * 1 + 3) (BitVec.ofNat 64 t1)) 0 = _
    rw [hO1 0 (by omega), hS0, hNlBv, vkPoly_bv64_ofNat_toNat ht0]; rfl
  · change vkPolyDecFace
      ((((((((fWs0.set (4 * 0) 0#64).set (4 * 0 + 1) 0#64).set (4 * 0 + 2)
        (BitVec.ofNat 64 nl)).set (4 * 0 + 3) (BitVec.ofNat 64 t0)).set
        (4 * 1) 1#64).set (4 * 1 + 1) (BitVec.ofNat 64 nl)).set
        (4 * 1 + 2) (BitVec.ofNat 64 nl)).set (4 * 1 + 3) (BitVec.ofNat 64 t1)) 1 = _
    rw [hS1, hNlBv, vkPoly_bv64_ofNat_toNat ht1]; rfl

private theorem cv_prof_loop1_dec {lWs : List (BitVec 64)} {loops : List VkPolyProfLoopModel}
    {m lCap : Nat} {l mBv : BitVec 64}
    (hlLen : lWs.length = 4 * lCap) (hLCap : 2 * loops.length + m ≤ lCap) (hL56 : lCap < 2 ^ 56)
    (hlLt : l.toNat < loops.length) (hmEq : mBv.toNat = m) (hNl64 : loops.length < 2 ^ 64)
    (hSegLe : (loops[l.toNat]'hlLt).segStart ≤ m)
    (ss64 : (loops[l.toNat]'hlLt).segStart < 2 ^ 64)
    (sc64 : (loops[l.toNat]'hlLt).segCount < 2 ^ 64)
    (ish64 : (loops[l.toNat]'hlLt).isHole < 2 ^ 64)
    (hBotPrev : ∀ k (hk : k < loops.length), k < l.toNat →
      vkPolyDecLoop lWs k = ⟨0, (loops[k]'hk).segStart, (loops[k]'hk).segCount,
        (loops[k]'hk).isHole⟩)
    (hTopPrev : ∀ k (hk : k < loops.length), k < l.toNat →
      vkPolyDecLoop lWs (loops.length + k) =
        ⟨1, m + (loops[k]'hk).segStart, (loops[k]'hk).segCount, (loops[k]'hk).isHole⟩) :
    let topIdx := (BitVec.ofNat 64 loops.length + l).toNat
    let lWs' := (((((((lWs.set (4 * l.toNat) 0#64).set (4 * l.toNat + 1)
      (BitVec.ofNat 64 (loops[l.toNat]'hlLt).segStart)).set (4 * l.toNat + 2)
      (BitVec.ofNat 64 (loops[l.toNat]'hlLt).segCount)).set (4 * l.toNat + 3)
      (BitVec.ofNat 64 (loops[l.toNat]'hlLt).isHole)).set (4 * topIdx) 1#64).set
      (4 * topIdx + 1) (mBv + BitVec.ofNat 64 (loops[l.toNat]'hlLt).segStart)).set
      (4 * topIdx + 2) (BitVec.ofNat 64 (loops[l.toNat]'hlLt).segCount)).set
      (4 * topIdx + 3) (BitVec.ofNat 64 (loops[l.toNat]'hlLt).isHole)
    lWs'.length = 4 * lCap ∧
    (∀ k (hk : k < loops.length), k < (l + 1).toNat →
      vkPolyDecLoop lWs' k = ⟨0, (loops[k]'hk).segStart, (loops[k]'hk).segCount,
        (loops[k]'hk).isHole⟩) ∧
    (∀ k (hk : k < loops.length), k < (l + 1).toNat →
      vkPolyDecLoop lWs' (loops.length + k) =
        ⟨1, m + (loops[k]'hk).segStart, (loops[k]'hk).segCount, (loops[k]'hk).isHole⟩) := by
  have hNlBv := vkPoly_bv64_ofNat_toNat hNl64
  have hTopIdx : (BitVec.ofNat 64 loops.length + l).toNat = loops.length + l.toNat := by
    rw [vkPoly_bv64_add_toNat (by rw [hNlBv]; omega), hNlBv]
  have hMSeg : (mBv + BitVec.ofNat 64 (loops[l.toNat]'hlLt).segStart).toNat =
      m + (loops[l.toNat]'hlLt).segStart := by
    rw [vkPoly_bv64_add_toNat (by rw [vkPoly_bv64_ofNat_toNat ss64]; omega),
        vkPoly_bv64_ofNat_toNat ss64, hmEq]
  have ⟨hSBot, hOBot⟩ := vkPoly_decLoop_set4 lWs (i := l.toNat) (by omega)
    0#64 (BitVec.ofNat 64 (loops[l.toNat]'hlLt).segStart)
    (BitVec.ofNat 64 (loops[l.toNat]'hlLt).segCount)
    (BitVec.ofNat 64 (loops[l.toNat]'hlLt).isHole)
  have ⟨hSTop, hOTop⟩ := vkPoly_decLoop_set4
    ((((lWs.set (4 * l.toNat) 0#64).set (4 * l.toNat + 1)
      (BitVec.ofNat 64 (loops[l.toNat]'hlLt).segStart)).set (4 * l.toNat + 2)
      (BitVec.ofNat 64 (loops[l.toNat]'hlLt).segCount)).set (4 * l.toNat + 3)
      (BitVec.ofNat 64 (loops[l.toNat]'hlLt).isHole))
    (i := (BitVec.ofNat 64 loops.length + l).toNat) (by simp [hTopIdx]; omega)
    1#64 (mBv + BitVec.ofNat 64 (loops[l.toNat]'hlLt).segStart)
    (BitVec.ofNat 64 (loops[l.toNat]'hlLt).segCount)
    (BitVec.ofNat 64 (loops[l.toNat]'hlLt).isHole)
  have hInc := vkPoly_bv64_add1_toNat (x := l) (by omega)
  refine ⟨by simp [hlLen], ?_, ?_⟩
  · intro k hk hlt1
    rw [hOTop k (by omega)]
    by_cases hlt : k < l.toNat
    · rw [hOBot k (by omega)]; exact hBotPrev k hk hlt
    · have hkEq : k = l.toNat := by omega
      subst hkEq; rw [hSBot, vkPoly_bv64_ofNat_toNat ss64,
        vkPoly_bv64_ofNat_toNat sc64, vkPoly_bv64_ofNat_toNat ish64]; rfl
  · intro k hk hlt1
    by_cases hlt : k < l.toNat
    · rw [hOTop _ (by omega), hOBot _ (by omega)]; exact hTopPrev k hk hlt
    · have hkEq : k = l.toNat := by omega
      subst hkEq; rw [← hTopIdx, hSTop, hMSeg,
        vkPoly_bv64_ofNat_toNat sc64, vkPoly_bv64_ofNat_toNat ish64]; rfl

private theorem cv_prof_loop2_dec {fWs lWs : List (BitVec 64)}
    {loops : List VkPolyProfLoopModel} {faces : List VkPolyProfFaceModel}
    {fCap lCap : Nat} {s mBv : BitVec 64}
    (hfLen : fWs.length = 4 * fCap) (hlLen : lWs.length = 4 * lCap)
    (hFCap : 2 + mBv.toNat ≤ fCap) (hLCap : 2 * loops.length + mBv.toNat ≤ lCap)
    (hFLe : 2 + mBv.toNat ≤ faces.length)
    (hmLe : mBv.toNat ≤ 32760) (hNlMax : 2 * loops.length + mBv.toNat ≤ vkPolyMaxCount)
    (hsLt : s.toNat < mBv.toNat) (hFiLtF : (2#64 + s).toNat < faces.length)
    (ft64 : (faces[(2#64 + s).toNat]'hFiLtF).originTag < 2 ^ 64)
    (hF0 : vkPolyDecFace fWs 0 = ⟨0, 0, loops.length, (faces[0]'(by omega)).originTag⟩)
    (hF1 : vkPolyDecFace fWs 1 = ⟨1, loops.length, loops.length, (faces[1]'(by omega)).originTag⟩)
    (hFSide : ∀ k, k < s.toNat →
      vkPolyDecFace fWs (2 + k) =
        ⟨2 + k, 2 * loops.length + k, 1, (faces.getD (2 + k) default).originTag⟩)
    (hLBot : ∀ k (hk : k < loops.length),
      vkPolyDecLoop lWs k = ⟨0, (loops[k]'hk).segStart, (loops[k]'hk).segCount,
        (loops[k]'hk).isHole⟩)
    (hLTop : ∀ k (hk : k < loops.length),
      vkPolyDecLoop lWs (loops.length + k) =
        ⟨1, mBv.toNat + (loops[k]'hk).segStart, (loops[k]'hk).segCount, (loops[k]'hk).isHole⟩)
    (hLSide : ∀ k, k < s.toNat →
      vkPolyDecLoop lWs (2 * loops.length + k) = ⟨2 + k, 2 * mBv.toNat + 4 * k, 4, 0⟩) :
    let fi := 2#64 + s
    let lid := 2#64 * BitVec.ofNat 64 loops.length + s
    let fWs' := (((fWs.set (4 * fi.toNat) fi).set (4 * fi.toNat + 1) lid).set
      (4 * fi.toNat + 2) 1#64).set (4 * fi.toNat + 3)
      (BitVec.ofNat 64 (faces[fi.toNat]'hFiLtF).originTag)
    let lWs' := (((lWs.set (4 * lid.toNat) fi).set (4 * lid.toNat + 1)
      (2#64 * mBv + 4#64 * s)).set (4 * lid.toNat + 2) 4#64).set (4 * lid.toNat + 3) 0#64
    fWs'.length = 4 * fCap ∧ lWs'.length = 4 * lCap ∧
    vkPolyDecFace fWs' 0 = ⟨0, 0, loops.length, (faces[0]'(by omega)).originTag⟩ ∧
    vkPolyDecFace fWs' 1 = ⟨1, loops.length, loops.length, (faces[1]'(by omega)).originTag⟩ ∧
    (∀ k, k < (s + 1).toNat →
      vkPolyDecFace fWs' (2 + k) =
        ⟨2 + k, 2 * loops.length + k, 1, (faces.getD (2 + k) default).originTag⟩) ∧
    (∀ k (hk : k < loops.length),
      vkPolyDecLoop lWs' k = ⟨0, (loops[k]'hk).segStart, (loops[k]'hk).segCount,
        (loops[k]'hk).isHole⟩) ∧
    (∀ k (hk : k < loops.length),
      vkPolyDecLoop lWs' (loops.length + k) =
        ⟨1, mBv.toNat + (loops[k]'hk).segStart, (loops[k]'hk).segCount, (loops[k]'hk).isHole⟩) ∧
    (∀ k, k < (s + 1).toNat →
      vkPolyDecLoop lWs' (2 * loops.length + k) = ⟨2 + k, 2 * mBv.toNat + 4 * k, 4, 0⟩) := by
  have hNlLe : 2 * loops.length + mBv.toNat ≤ 65536 := hNlMax
  have hNl64 : loops.length < 2 ^ 64 := by omega
  have hNlBv := vkPoly_bv64_ofNat_toNat hNl64
  have hFiToNat : (2#64 + s).toNat = 2 + s.toNat := by
    rw [vkPoly_bv64_add_toNat (by rw [show (2#64 : BitVec 64).toNat = 2 from rfl]; omega)]; rfl
  have h2Nl : (2#64 * BitVec.ofNat 64 loops.length).toNat = 2 * loops.length := by
    rw [vkPoly_bv64_mul_toNat
      (by rw [show (2#64 : BitVec 64).toNat = 2 from rfl, hNlBv]; omega), hNlBv]; rfl
  have hLidToNat : (2#64 * BitVec.ofNat 64 loops.length + s).toNat =
      2 * loops.length + s.toNat := by
    rw [vkPoly_bv64_add_toNat (by rw [h2Nl]; omega), h2Nl]
  have hFheToNat : (2#64 * mBv + 4#64 * s).toNat = 2 * mBv.toNat + 4 * s.toNat := by
    have h2m : (2#64 * mBv).toNat = 2 * mBv.toNat := by
      rw [vkPoly_bv64_mul_toNat (by rw [show (2#64 : BitVec 64).toNat = 2 from rfl]; omega)]; rfl
    have h4s : (4#64 * s).toNat = 4 * s.toNat := by
      rw [vkPoly_bv64_mul_toNat (by rw [show (4#64 : BitVec 64).toNat = 4 from rfl]; omega)]; rfl
    rw [vkPoly_bv64_add_toNat (by rw [h2m, h4s]; omega), h2m, h4s]
  have ⟨hSF, hOF⟩ := vkPoly_decFace_set4 fWs (i := (2#64 + s).toNat) (by omega)
    (2#64 + s) (2#64 * BitVec.ofNat 64 loops.length + s) 1#64
    (BitVec.ofNat 64 (faces[(2#64 + s).toNat]'hFiLtF).originTag)
  have ⟨hSL, hOL⟩ := vkPoly_decLoop_set4 lWs
    (i := (2#64 * BitVec.ofNat 64 loops.length + s).toNat) (by omega)
    (2#64 + s) (2#64 * mBv + 4#64 * s) 4#64 0#64
  have hOrigEq : (faces[(2#64 + s).toNat]'hFiLtF).originTag =
      (faces.getD (2 + s.toNat) default).originTag := by
    rw [vkPoly_getD_eq faces (by omega)]; congr 1; simp [hFiToNat]
  have hInc := vkPoly_bv64_add1_toNat (x := s) (by omega)
  refine ⟨by simp [hfLen], by simp [hlLen],
    by rw [hOF 0 (by omega)]; exact hF0, by rw [hOF 1 (by omega)]; exact hF1, ?_,
    fun k hk => by rw [hOL k (by omega)]; exact hLBot k hk,
    fun k hk => by rw [hOL _ (by omega)]; exact hLTop k hk, ?_⟩
  · intro k hlt1
    by_cases hlt : k < s.toNat
    · rw [hOF (2 + k) (by omega)]; exact hFSide k hlt
    · have hkEq : k = s.toNat := by omega
      subst hkEq; rw [← hFiToNat, hSF, vkPoly_bv64_ofNat_toNat ft64, hOrigEq, hFiToNat, hLidToNat]
      rfl
  · intro k hlt1
    by_cases hlt : k < s.toNat
    · rw [hOL (2 * loops.length + k) (by omega)]; exact hLSide k hlt
    · have hkEq : k = s.toNat := by omega
      subst hkEq; rw [← hLidToNat, hSL, hFiToNat, hFheToNat]; rfl

private theorem cv_prof_loop3_dec {heWs : List (BitVec 64)} {hes : List VkPolyProfHeModel}
    {nl m heCap : Nat} {i lid : BitVec 64}
    (hheLen : heWs.length = 6 * heCap) (hHeCap : 6 * m ≤ heCap)
    (hiLt : i.toNat < 6 * m) (hmLe : m ≤ 32760) (hiHL : i.toNat < hes.length)
    (v064 : (hes[i.toNat]'hiHL).v0 < 2 ^ 64) (v164 : (hes[i.toNat]'hiHL).v1 < 2 ^ 64)
    (tw64 : (hes[i.toNat]'hiHL).twin < 2 ^ 64) (nx64 : (hes[i.toNat]'hiHL).next < 2 ^ 64)
    (pv64 : (hes[i.toNat]'hiHL).prev < 2 ^ 64)
    (hLidEq : lid.toNat =
      if i.toNat < m then (hes[i.toNat]'hiHL).loop
      else if i.toNat < 2 * m then nl + (hes[i.toNat]'hiHL).loop
      else 2 * nl + (i.toNat - 2 * m) / 4)
    (hPrev : ∀ k, k < i.toNat →
      let ph := hes.getD k default
      let l0 := if k < m then ph.loop else if k < 2 * m then nl + ph.loop
        else 2 * nl + (k - 2 * m) / 4
      vkPolyDecHe heWs k = ⟨ph.v0, ph.v1, ph.twin, ph.next, ph.prev, l0⟩) :
    let heWs' := (((((heWs.set (6 * i.toNat) (BitVec.ofNat 64 (hes[i.toNat]'hiHL).v0)).set
      (6 * i.toNat + 1) (BitVec.ofNat 64 (hes[i.toNat]'hiHL).v1)).set
      (6 * i.toNat + 2) (BitVec.ofNat 64 (hes[i.toNat]'hiHL).twin)).set
      (6 * i.toNat + 3) (BitVec.ofNat 64 (hes[i.toNat]'hiHL).next)).set
      (6 * i.toNat + 4) (BitVec.ofNat 64 (hes[i.toNat]'hiHL).prev)).set
      (6 * i.toNat + 5) lid
    heWs'.length = 6 * heCap ∧
    ∀ k, k < (i + 1).toNat →
      let ph := hes.getD k default
      let l0 := if k < m then ph.loop else if k < 2 * m then nl + ph.loop
        else 2 * nl + (k - 2 * m) / 4
      vkPolyDecHe heWs' k = ⟨ph.v0, ph.v1, ph.twin, ph.next, ph.prev, l0⟩ := by
  have ⟨hSHe, hOHe⟩ := vkPoly_decHe_set6 heWs (i := i.toNat) (by omega)
    (BitVec.ofNat 64 (hes[i.toNat]'hiHL).v0) (BitVec.ofNat 64 (hes[i.toNat]'hiHL).v1)
    (BitVec.ofNat 64 (hes[i.toNat]'hiHL).twin) (BitVec.ofNat 64 (hes[i.toNat]'hiHL).next)
    (BitVec.ofNat 64 (hes[i.toNat]'hiHL).prev) lid
  have hInc := vkPoly_bv64_add1_toNat (x := i) (by omega)
  refine ⟨by simp [hheLen], fun k hlt1 => ?_⟩
  by_cases hlt : k < i.toNat
  · rw [hOHe k (by omega)]; exact hPrev k hlt
  · have hkEq : k = i.toNat := by omega
    subst hkEq
    rw [hSHe, hLidEq, vkPoly_bv64_ofNat_toNat v064, vkPoly_bv64_ofNat_toNat v164,
      vkPoly_bv64_ofNat_toNat tw64, vkPoly_bv64_ofNat_toNat nx64,
      vkPoly_bv64_ofNat_toNat pv64, vkPoly_getD_eq hes hiHL]

private theorem cv_prof_faces_eq {faces : List VkPolyProfFaceModel} {nl m : Nat}
    {fWs : List (BitVec 64)} (hFLe : 2 + m ≤ faces.length)
    (hF0 : vkPolyDecFace fWs 0 = ⟨0, 0, nl, (faces[0]'(by omega)).originTag⟩)
    (hF1 : vkPolyDecFace fWs 1 = ⟨1, nl, nl, (faces[1]'(by omega)).originTag⟩)
    (hSide : ∀ k, k < m →
      vkPolyDecFace fWs (2 + k) =
        ⟨2 + k, 2 * nl + k, 1, (faces.getD (2 + k) default).originTag⟩) :
    (List.range (2 + m)).map (vkPolyDecFace fWs) =
      (List.range (2 + m)).map (fun fi =>
        let pf := faces.getD fi default
        if fi = 0 then ⟨0, 0, nl, pf.originTag⟩
        else if fi = 1 then ⟨1, nl, nl, pf.originTag⟩
        else ⟨fi, 2 * nl + (fi - 2), 1, pf.originTag⟩) := by
  apply List.ext_getElem
  · simp
  intro k hk1 hk2
  simp only [List.length_map, List.length_range] at hk1
  simp only [List.getElem_map, List.getElem_range]
  have h0lt : 0 < faces.length := by omega
  have h1lt : 1 < faces.length := by omega
  by_cases h0 : k = 0
  · subst h0; rw [hF0, vkPoly_getD_eq faces h0lt]; rfl
  · by_cases h1 : k = 1
    · subst h1; rw [hF1, vkPoly_getD_eq faces h1lt]; rfl
    · simp only [h0, h1, ↓reduceIte]
      have h := hSide (k - 2) (by omega)
      rwa [show 2 + (k - 2) = k by omega] at h

private theorem cv_prof_reframe_arr {outBufsPtr inpPtr pbufsPtr pcntPtr
    vPtr sPtr fPtr lPtr hPtr : BitVec 64}
    {loops : List VkPolyProfLoopModel} {mSegs : Nat}
    {verts : List VkPolyVertModel} {surfs : List VkPolyProfSurfModel}
    {faces : List VkPolyProfFaceModel} {hes : List VkPolyProfHeModel}
    {cnts : VkPolyProfCountsModel} {caps : VkPolyCaps}
    {fWs lWs heWs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 outBufsPtr
        [ vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap
        , fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap
        , hPtr, BitVec.ofNat 64 caps.heCap ] ⋆
       array64 fPtr fWs ⋆ array64 lPtr lWs ⋆ array64 hPtr heWs ⋆ R) m)
    (hRoR : ∀ mR, R mR → VkPolyProfBundleRoAt inpPtr pbufsPtr pcntPtr loops mSegs
      verts surfs faces hes cnts mR) :
    (∃ mR, (array64 fPtr fWs ⋆ Eq mR) m ∧
      loadVal mR i64 (outBufsPtr + 32#64) = some fPtr ∧
      VkPolyProfBundleRoAt inpPtr pbufsPtr pcntPtr loops mSegs verts surfs faces hes cnts mR ∧
      ∀ fWs' m', (array64 fPtr fWs' ⋆ Eq mR) m' →
        (array64 outBufsPtr
          [ vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap
          , fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap
          , hPtr, BitVec.ofNat 64 caps.heCap ] ⋆
         array64 fPtr fWs' ⋆ array64 lPtr lWs ⋆ array64 hPtr heWs ⋆ R) m') ∧
    (∃ mR, (array64 lPtr lWs ⋆ Eq mR) m ∧
      loadVal mR i64 (outBufsPtr + 48#64) = some lPtr ∧
      VkPolyProfBundleRoAt inpPtr pbufsPtr pcntPtr loops mSegs verts surfs faces hes cnts mR ∧
      ∀ lWs' m', (array64 lPtr lWs' ⋆ Eq mR) m' →
        (array64 outBufsPtr
          [ vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap
          , fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap
          , hPtr, BitVec.ofNat 64 caps.heCap ] ⋆
         array64 fPtr fWs ⋆ array64 lPtr lWs' ⋆ array64 hPtr heWs ⋆ R) m') ∧
    (∃ mR, (array64 fPtr fWs ⋆ (array64 lPtr lWs ⋆ Eq mR)) m ∧
      loadVal mR i64 (outBufsPtr + 32#64) = some fPtr ∧
      loadVal mR i64 (outBufsPtr + 48#64) = some lPtr ∧
      VkPolyProfBundleRoAt inpPtr pbufsPtr pcntPtr loops mSegs verts surfs faces hes cnts mR ∧
      ∀ fWs' lWs' m', (array64 fPtr fWs' ⋆ (array64 lPtr lWs' ⋆ Eq mR)) m' →
        (array64 outBufsPtr
          [ vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap
          , fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap
          , hPtr, BitVec.ofNat 64 caps.heCap ] ⋆
         array64 fPtr fWs' ⋆ array64 lPtr lWs' ⋆ array64 hPtr heWs ⋆ R) m') ∧
    (∃ mR, (array64 hPtr heWs ⋆ Eq mR) m ∧
      loadVal mR i64 (outBufsPtr + 64#64) = some hPtr ∧
      VkPolyProfBundleRoAt inpPtr pbufsPtr pcntPtr loops mSegs verts surfs faces hes cnts mR ∧
      ∀ heWs' m', (array64 hPtr heWs' ⋆ Eq mR) m' →
        (array64 outBufsPtr
          [ vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap
          , fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap
          , hPtr, BitVec.ofNat 64 caps.heCap ] ⋆
         array64 fPtr fWs ⋆ array64 lPtr lWs ⋆ array64 hPtr heWs' ⋆ R) m') := by
  let ob := array64 outBufsPtr
    [ vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap
    , fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap
    , hPtr, BitVec.ofNat 64 caps.heCap ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨mA, mR, hu, hdj, hA, hR⟩ := sep_iff.mp (by fperm hm :
      (array64 fPtr fWs ⋆ (ob ⋆ array64 lPtr lWs ⋆ array64 hPtr heWs ⋆ R)) m)
    obtain ⟨mB, mR0, huR, hdjR, hB, hRm0⟩ := sep_iff.mp (by fperm hR :
      ((ob ⋆ array64 lPtr lWs ⋆ array64 hPtr heWs) ⋆ R) mR)
    exact ⟨mR, sep_iff.mpr ⟨mA, mR, hu, hdj, hA, rfl⟩,
      by have h1 : (ob ⋆ (array64 lPtr lWs ⋆ array64 hPtr heWs ⋆ R)) mR := by fperm hR
         simpa using vkPoly_array64_load h1 (idx := 4) (by simp),
      vkPoly_profBundle_frame (sep_iff.mpr ⟨mB, mR0, huR, hdjR, hB, rfl⟩) (hRoR mR0 hRm0),
      fun _ _ h' => by have := vkPoly_sep_eq_weaken hR h'; fperm this⟩
  · obtain ⟨mA, mR, hu, hdj, hA, hR⟩ := sep_iff.mp (by fperm hm :
      (array64 lPtr lWs ⋆ (ob ⋆ array64 fPtr fWs ⋆ array64 hPtr heWs ⋆ R)) m)
    obtain ⟨mB, mR0, huR, hdjR, hB, hRm0⟩ := sep_iff.mp (by fperm hR :
      ((ob ⋆ array64 fPtr fWs ⋆ array64 hPtr heWs) ⋆ R) mR)
    exact ⟨mR, sep_iff.mpr ⟨mA, mR, hu, hdj, hA, rfl⟩,
      by have h1 : (ob ⋆ (array64 fPtr fWs ⋆ array64 hPtr heWs ⋆ R)) mR := by fperm hR
         simpa using vkPoly_array64_load h1 (idx := 6) (by simp),
      vkPoly_profBundle_frame (sep_iff.mpr ⟨mB, mR0, huR, hdjR, hB, rfl⟩) (hRoR mR0 hRm0),
      fun _ _ h' => by have := vkPoly_sep_eq_weaken hR h'; fperm this⟩
  · obtain ⟨mA, mR, hu, hdj, hA, hR⟩ := sep_iff.mp (by fperm hm :
      ((array64 fPtr fWs ⋆ array64 lPtr lWs) ⋆ (ob ⋆ array64 hPtr heWs ⋆ R)) m)
    obtain ⟨mB, mR0, huR, hdjR, hB, hRm0⟩ := sep_iff.mp (by fperm hR :
      ((ob ⋆ array64 hPtr heWs) ⋆ R) mR)
    have h1 : (ob ⋆ (array64 hPtr heWs ⋆ R)) mR := by fperm hR
    exact ⟨mR, by have := sep_iff.mpr ⟨mA, mR, hu, hdj, hA, rfl⟩; fperm this,
      by simpa using vkPoly_array64_load h1 (idx := 4) (by simp),
      by simpa using vkPoly_array64_load h1 (idx := 6) (by simp),
      vkPoly_profBundle_frame (sep_iff.mpr ⟨mB, mR0, huR, hdjR, hB, rfl⟩) (hRoR mR0 hRm0),
      fun _ _ _ h' => by have := vkPoly_sep_eq_weaken hR (by fperm h'); fperm this⟩
  · obtain ⟨mA, mR, hu, hdj, hA, hR⟩ := sep_iff.mp (by fperm hm :
      (array64 hPtr heWs ⋆ (ob ⋆ array64 fPtr fWs ⋆ array64 lPtr lWs ⋆ R)) m)
    obtain ⟨mB, mR0, huR, hdjR, hB, hRm0⟩ := sep_iff.mp (by fperm hR :
      ((ob ⋆ array64 fPtr fWs ⋆ array64 lPtr lWs) ⋆ R) mR)
    exact ⟨mR, sep_iff.mpr ⟨mA, mR, hu, hdj, hA, rfl⟩,
      by have h1 : (ob ⋆ (array64 fPtr fWs ⋆ array64 lPtr lWs ⋆ R)) mR := by fperm hR
         simpa using vkPoly_array64_load h1 (idx := 8) (by simp),
      vkPoly_profBundle_frame (sep_iff.mpr ⟨mB, mR0, huR, hdjR, hB, rfl⟩) (hRoR mR0 hRm0),
      fun _ _ h' => by have := vkPoly_sep_eq_weaken hR h'; fperm this⟩

private theorem cv_prof_loops_eq {loops : List VkPolyProfLoopModel} {m : Nat}
    {lWs : List (BitVec 64)}
    (hBot : ∀ k (hk : k < loops.length),
      vkPolyDecLoop lWs k = ⟨0, (loops[k]'hk).segStart, (loops[k]'hk).segCount,
        (loops[k]'hk).isHole⟩)
    (hTop : ∀ k (hk : k < loops.length),
      vkPolyDecLoop lWs (loops.length + k) =
        ⟨1, m + (loops[k]'hk).segStart, (loops[k]'hk).segCount, (loops[k]'hk).isHole⟩)
    (hSide : ∀ s, s < m →
      vkPolyDecLoop lWs (2 * loops.length + s) = ⟨2 + s, 2 * m + 4 * s, 4, 0⟩) :
    (List.range (2 * loops.length + m)).map (vkPolyDecLoop lWs) =
      loops.map (fun lp => ⟨0, lp.segStart, lp.segCount, lp.isHole⟩) ++
      loops.map (fun lp => ⟨1, m + lp.segStart, lp.segCount, lp.isHole⟩) ++
      (List.range m).map (fun s => ⟨2 + s, 2 * m + 4 * s, 4, 0⟩) := by
  apply List.ext_getElem
  · simp; omega
  intro k hk1 hk2
  simp only [List.length_map, List.length_range] at hk1
  simp only [List.getElem_map, List.getElem_range]
  by_cases h1 : k < loops.length
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_map]; exact hBot k h1
  · by_cases h2 : k < 2 * loops.length
    · rw [List.getElem_append_left (by simp; omega),
          List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, List.getElem_map]
      have h := hTop (k - loops.length) (by omega)
      rwa [show loops.length + (k - loops.length) = k by omega] at h
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_append, List.length_map, List.getElem_map, List.getElem_range]
      have h := hSide (k - (loops.length + loops.length)) (by omega)
      rwa [show 2 * loops.length + (k - (loops.length + loops.length)) = k by omega] at h

public theorem brep_vk_prof_fill_topo_wp (Γ : Env) :
    ∀ xs m Q X, brepVkProfFillTopoSpec xs m Q X →
      Func.wp Γ brep_vk_prof_fill_topo.body xs m Q X := by
  dsimp only [brep_vk_prof_fill_topo]
  rintro ⟨inpPtr, pbufsPtr, outBufsPtr, mBv, ⟨⟩⟩ m Q X
    ⟨pcntPtr, vPtr, sPtr, fPtr, lPtr, hPtr, loops, verts, surfs, faces, hes, cnts, caps,
     fWs0, lWs0, heWs0, R,
     hmGe2, hmLe, hLpPos, hNlMax, hSegStartLe, hFLe, hHeLe,
     hFCap, hLCap, hHeCap, hVC, hSC, hFC, hLC, hHC,
     hfLen0, hlLen0, hheLen0, hm0, hRoR, hQ⟩
  have hNl64 : loops.length < 2 ^ 64 := by unfold vkPolyMaxCount at hNlMax; omega
  have hNlBv : (BitVec.ofNat 64 loops.length).toNat = loops.length :=
    vkPoly_bv64_ofNat_toNat hNl64
  have hNhBv : ((6 : BitVec 64) * mBv).toNat = 6 * mBv.toNat := by
    rw [vkPoly_bv64_mul_toNat (by rw [show (6 : BitVec 64).toNat = 6 from rfl]; omega)]; rfl
  obtain ⟨mR1, hmF1, hOutF1, hRo1, hBack1⟩ := (cv_prof_reframe_arr hm0 hRoR).1
  rcases hRo1 with ⟨lpPtr, _, _, _, pfPtr, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    linpLp, linpNl, _, _, _, _, _, _, lpf, _, _, _, _, _, _, _,
    _, _, _, hPfRo, _⟩
  have ⟨_, _, _, ft064, _, _, _, lft0⟩ := hPfRo 0 (by omega)
  have ⟨_, _, _, ft164, _, _, _, lft1⟩ := hPfRo 1 (by omega)
  clear hm0
  dsimp only [Func.wp, brep_vk_prof_fill_topo_body]
  apply cv_add_vi; dsimp only; apply vkPoly_ld_sep hmF1 linpNl
  apply cv_mul_iv; dsimp only; apply vkPoly_ld_sep hmF1 linpLp
  have ⟨hOkF0, hmF2⟩ := vkPoly_st0 0#64 4 0#64 (by decide) (by simp; omega) hmF1
  have ⟨hOkF1, hmF3⟩ := vkPoly_stOff 0#64 4 1 0#64 (by decide) (by simp; omega) hmF2
  have ⟨hOkF2, hmF4⟩ := vkPoly_stOff 0#64 4 2 (BitVec.ofNat 64 loops.length)
    (by decide) (by simp; omega) hmF3
  have ⟨hOkF3, hmF5⟩ := vkPoly_stOff 0#64 4 3 (BitVec.ofNat 64 (faces[0]'(by omega)).originTag)
    (by decide) (by simp; omega) hmF4
  have ⟨hOkF4, hmF6⟩ := vkPoly_st0 1#64 4 1#64 (by decide) (by simp; omega) hmF5
  have ⟨hOkF5, hmF7⟩ := vkPoly_stOff 1#64 4 1 (BitVec.ofNat 64 loops.length)
    (by decide) (by simp; omega) hmF6
  have ⟨hOkF6, hmF8⟩ := vkPoly_stOff 1#64 4 2 (BitVec.ofNat 64 loops.length)
    (by decide) (by simp; omega) hmF7
  have ⟨hOkF7, hmF9⟩ := vkPoly_stOff 1#64 4 3 (BitVec.ofNat 64 (faces[1]'(by omega)).originTag)
    (by decide) (by simp; omega) hmF8
  apply cv_add_vi; dsimp only; apply vkPoly_ld_sep hmF1 hOutF1
  apply cv_sext32_0; dsimp only; apply cv_mul_vi; dsimp only; apply cv_add_vv; dsimp only
  apply vkPoly_wp_st hOkF0
  apply cv_add_vi; dsimp only; apply vkPoly_ld_sep hmF2 hOutF1
  apply cv_sext32_0; dsimp only; apply cv_mul_vi; dsimp only; apply cv_add_vv; dsimp only
  apply cv_add_vi; dsimp only; apply vkPoly_wp_st hOkF1
  apply cv_add_vi; dsimp only; apply vkPoly_ld_sep hmF3 hOutF1
  apply cv_sext32_0; dsimp only; apply cv_mul_vi; dsimp only; apply cv_add_vv; dsimp only
  apply cv_add_vi; dsimp only; apply vkPoly_wp_st hOkF2
  apply cv_add_vi; dsimp only; apply vkPoly_ld_sep hmF4 hOutF1
  apply cv_sext32_0; dsimp only; apply cv_mul_vi; dsimp only; apply cv_add_vv; dsimp only
  apply cv_add_vi; dsimp only; apply vkPoly_ld_sep hmF4 lpf
  apply cv_sext32_0; dsimp only; apply cv_mul_vi; dsimp only; apply cv_add_vv; dsimp only
  apply cv_add_vi; dsimp only; apply vkPoly_ld_sep hmF4 lft0
  apply cv_add_vi; dsimp only; apply vkPoly_wp_st hOkF3
  apply cv_add_vi; dsimp only; apply vkPoly_ld_sep hmF5 hOutF1
  apply cv_sext32_1; dsimp only; apply cv_mul_vi; dsimp only; apply cv_add_vv; dsimp only
  apply vkPoly_wp_st hOkF4
  apply cv_add_vi; dsimp only; apply vkPoly_ld_sep hmF6 hOutF1
  apply cv_sext32_1; dsimp only; apply cv_mul_vi; dsimp only; apply cv_add_vv; dsimp only
  apply cv_add_vi; dsimp only; apply vkPoly_wp_st hOkF5
  apply cv_add_vi; dsimp only; apply vkPoly_ld_sep hmF7 hOutF1
  apply cv_sext32_1; dsimp only; apply cv_mul_vi; dsimp only; apply cv_add_vv; dsimp only
  apply cv_add_vi; dsimp only; apply vkPoly_wp_st hOkF6
  apply cv_add_vi; dsimp only; apply vkPoly_ld_sep hmF8 hOutF1
  apply cv_sext32_1; dsimp only; apply cv_mul_vi; dsimp only; apply cv_add_vv; dsimp only
  apply cv_add_vi; dsimp only; apply vkPoly_ld_sep hmF8 lpf
  apply cv_sext32_1; dsimp only; apply cv_mul_vi; dsimp only; apply cv_add_vv; dsimp only
  apply cv_add_vi; dsimp only; apply vkPoly_ld_sep hmF8 lft1
  apply cv_add_vi; dsimp only; apply vkPoly_wp_st hOkF7
  have ⟨hfLen1, hDecF0, hDecF1⟩ := cv_prof_cap_dec fWs0 hfLen0 (by omega) hNl64 ft064 ft164
  generalize hfWs1 : (((((((fWs0.set (4 * (0#64 : BitVec 64).toNat) 0#64).set
    (4 * (0#64 : BitVec 64).toNat + 1) 0#64).set
    (4 * (0#64 : BitVec 64).toNat + 2) (BitVec.ofNat 64 loops.length)).set
    (4 * (0#64 : BitVec 64).toNat + 3) (BitVec.ofNat 64 (faces[0]'(by omega)).originTag)).set
    (4 * (1#64 : BitVec 64).toNat) 1#64).set
    (4 * (1#64 : BitVec 64).toNat + 1) (BitVec.ofNat 64 loops.length)).set
    (4 * (1#64 : BitVec 64).toNat + 2) (BitVec.ofNat 64 loops.length)).set
    (4 * (1#64 : BitVec 64).toNat + 3) (BitVec.ofNat 64 (faces[1]'(by omega)).originTag) = fWs1
      at hmF9 hfLen1 hDecF0 hDecF1
  clear hfWs1
  obtain ⟨mR2, hmL1, hOutL2, hRo2, hBack2⟩ := (cv_prof_reframe_arr (hBack1 fWs1 _ hmF9) hRoR).2.1
  rcases hRo2 with ⟨lpPtr2, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    linpLp2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hLpRo2, _, _, _, _⟩
  have hLpPtrEq : lpPtr2 = lpPtr := by
    have h1 := vkPoly_load_eq hmL1 linpLp2; have h2 := vkPoly_load_eq hmF9 linpLp
    rw [h1] at h2; exact Option.some.inj h2
  subst hLpPtrEq
  clear hmF1 hmF2 hmF3 hmF4 hmF5 hmF6 hmF7 hmF8 hmF9 hOutF1 hBack1
    hOkF0 hOkF1 hOkF2 hOkF3 hOkF4 hOkF5 hOkF6 hOkF7 hPfRo lft0 lft1 lpf linpLp linpNl linpLp2
  floop_inv
    (inv := fun (l, ()) ml =>
      l.toNat ≤ loops.length ∧
      ∃ lWs : List (BitVec 64), lWs.length = 4 * caps.lCap ∧
        (array64 lPtr lWs ⋆ Eq mR2) ml ∧
        (∀ k (hk : k < loops.length), k < l.toNat →
          vkPolyDecLoop lWs k = ⟨0, (loops[k]'hk).segStart, (loops[k]'hk).segCount,
            (loops[k]'hk).isHole⟩) ∧
        (∀ k (hk : k < loops.length), k < l.toNat →
          vkPolyDecLoop lWs (loops.length + k) =
            ⟨1, mBv.toNat + (loops[k]'hk).segStart, (loops[k]'hk).segCount,
              (loops[k]'hk).isHole⟩))
    (μ := fun (l, ()) => loops.length - l.toNat)
  · fjump; exact ⟨Nat.zero_le _, lWs0, hlLen0, hmL1,
      fun _ _ h => False.elim (Nat.not_lt_zero _ h),
      fun _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
  rename_i mlL ihL hlLe lWs hlLen hmlL hBotPrev hTopPrev
  constructor
  · intro hcLt
    dsimp only [Arg.val] at hcLt
    have hlLt : l.toNat < loops.length := by
      have := vkPoly_ult_true hcLt; rw [hNlBv] at this; exact this
    have ⟨ss64, sc64, ish64, _, lss, lsc, lish, _⟩ := hLpRo2 l.toNat hlLt
    have hTopIdx : (BitVec.ofNat 64 loops.length + l).toNat = loops.length + l.toNat := by
      rw [vkPoly_bv64_add_toNat (by rw [hNlBv]; omega), hNlBv]
    dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    have ⟨hO1, hm1⟩ := vkPoly_st0 l 4 0#64 (by decide) (by omega) hmlL
    have ⟨hO2, hm2⟩ := vkPoly_stOff l 4 1 (BitVec.ofNat 64 (loops[l.toNat]'hlLt).segStart)
      (by decide) (by simp; omega) hm1
    have ⟨hO3, hm3⟩ := vkPoly_stOff l 4 2 (BitVec.ofNat 64 (loops[l.toNat]'hlLt).segCount)
      (by decide) (by simp; omega) hm2
    have ⟨hO4, hm4⟩ := vkPoly_stOff l 4 3 (BitVec.ofNat 64 (loops[l.toNat]'hlLt).isHole)
      (by decide) (by simp; omega) hm3
    have ⟨hO5, hm5⟩ := vkPoly_st0 (BitVec.ofNat 64 loops.length + l) 4 1#64
      (by decide) (by simp [hTopIdx]; omega) hm4
    have ⟨hO6, hm6⟩ := vkPoly_stOff (BitVec.ofNat 64 loops.length + l) 4 1
      (mBv + BitVec.ofNat 64 (loops[l.toNat]'hlLt).segStart)
      (by decide) (by simp [hTopIdx]; omega) hm5
    have ⟨hO7, hm7⟩ := vkPoly_stOff (BitVec.ofNat 64 loops.length + l) 4 2
      (BitVec.ofNat 64 (loops[l.toNat]'hlLt).segCount)
      (by decide) (by simp [hTopIdx]; omega) hm6
    have ⟨hO8, hm8⟩ := vkPoly_stOff (BitVec.ofNat 64 loops.length + l) 4 3
      (BitVec.ofNat 64 (loops[l.toNat]'hlLt).isHole)
      (by decide) (by simp [hTopIdx]; omega) hm7
    refine ⟨_, vkPoly_load_eq hmlL hOutL2, hO1,
      _, vkPoly_load_eq hm1 hOutL2, _, vkPoly_load_eq0 (by decide) hm1 lss, hO2,
      _, vkPoly_load_eq hm2 hOutL2, _, vkPoly_load_eq_off (by decide) hm2 lsc, hO3,
      _, vkPoly_load_eq hm3 hOutL2, _, vkPoly_load_eq_off (by decide) hm3 lish, hO4,
      _, vkPoly_load_eq hm4 hOutL2, hO5,
      _, vkPoly_load_eq hm5 hOutL2, _, vkPoly_load_eq0 (by decide) hm5 lss, hO6,
      _, vkPoly_load_eq hm6 hOutL2, _, vkPoly_load_eq_off (by decide) hm6 lsc, hO7,
      _, vkPoly_load_eq hm7 hOutL2, _, vkPoly_load_eq_off (by decide) hm7 lish, hO8, ?_⟩
    apply ihL (l + 1, ()) _ (cv_inc_dec hlLt (by omega))
    dsimp only
    have ⟨hlL', hB', hT'⟩ := cv_prof_loop1_dec hlLen hLCap hLC hlLt rfl hNl64
      (hSegStartLe l.toNat hlLt) ss64 sc64 ish64 hBotPrev hTopPrev
    exact ⟨cv_inc_le hlLt (by omega), _, hlL', hm8, hB', hT'⟩
  intro hcGe
  dsimp only [Arg.val] at hcGe
  have hlEq : l.toNat = loops.length := by
    have := vkPoly_ult_false hcGe; rw [hNlBv] at this; omega
  have hBotDone : ∀ k (hk : k < loops.length),
      vkPolyDecLoop lWs k = ⟨0, (loops[k]'hk).segStart, (loops[k]'hk).segCount,
        (loops[k]'hk).isHole⟩ := fun k hk => hBotPrev k hk (by omega)
  have hTopDone : ∀ k (hk : k < loops.length),
      vkPolyDecLoop lWs (loops.length + k) =
        ⟨1, mBv.toNat + (loops[k]'hk).segStart, (loops[k]'hk).segCount,
          (loops[k]'hk).isHole⟩ := fun k hk => hTopPrev k hk (by omega)
  obtain ⟨mR3, hmFL1, hOutF3, hOutL3, hRo3, hBack3⟩ :=
    (cv_prof_reframe_arr (hBack2 lWs mlL hmlL) hRoR).2.2.1
  rcases hRo3 with ⟨_, _, _, _, pfPtr3, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, lpf3, _, _, _, _, _, _, _, _, _, _, hPfRo3, _⟩
  clear ihL hlLe hBotPrev hTopPrev hmlL hOutL2 hBack2 hmL1 hLpRo2
  floop_inv
    (inv := fun (s, ()) ml =>
      s.toNat ≤ mBv.toNat ∧
      ∃ (fWs lWs' : List (BitVec 64)),
        fWs.length = 4 * caps.fCap ∧ lWs'.length = 4 * caps.lCap ∧
        (array64 fPtr fWs ⋆ (array64 lPtr lWs' ⋆ Eq mR3)) ml ∧
        vkPolyDecFace fWs 0 = ⟨0, 0, loops.length, (faces[0]'(by omega)).originTag⟩ ∧
        vkPolyDecFace fWs 1 = ⟨1, loops.length, loops.length, (faces[1]'(by omega)).originTag⟩ ∧
        (∀ k, k < s.toNat →
          vkPolyDecFace fWs (2 + k) =
            ⟨2 + k, 2 * loops.length + k, 1, (faces.getD (2 + k) default).originTag⟩) ∧
        (∀ k (hk : k < loops.length),
          vkPolyDecLoop lWs' k = ⟨0, (loops[k]'hk).segStart, (loops[k]'hk).segCount,
            (loops[k]'hk).isHole⟩) ∧
        (∀ k (hk : k < loops.length),
          vkPolyDecLoop lWs' (loops.length + k) =
            ⟨1, mBv.toNat + (loops[k]'hk).segStart, (loops[k]'hk).segCount,
              (loops[k]'hk).isHole⟩) ∧
        (∀ k, k < s.toNat →
          vkPolyDecLoop lWs' (2 * loops.length + k) = ⟨2 + k, 2 * mBv.toNat + 4 * k, 4, 0⟩))
    (μ := fun (s, ()) => mBv.toNat - s.toNat)
  · fjump; exact ⟨Nat.zero_le _, fWs1, lWs, hfLen1, hlLen, hmFL1, hDecF0, hDecF1,
      fun _ h => False.elim (Nat.not_lt_zero _ h), hBotDone, hTopDone,
      fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  rename_i mlS ihS hsLe fWs lWs' hfLen hlLen' hmlFL hF0S hF1S hFSide hLBotS hLTopS hLSide
  constructor
  · intro hcLt
    dsimp only [Arg.val] at hcLt
    have hsLt : s.toNat < mBv.toNat := vkPoly_ult_true hcLt
    have hFiToNat : (2#64 + s).toNat = 2 + s.toNat := by
      rw [vkPoly_bv64_add_toNat (by rw [show (2#64 : BitVec 64).toNat = 2 from rfl]; omega)]; rfl
    have h2Nl : (2#64 * BitVec.ofNat 64 loops.length).toNat = 2 * loops.length := by
      rw [vkPoly_bv64_mul_toNat
        (by rw [show (2#64 : BitVec 64).toNat = 2 from rfl, hNlBv]; omega), hNlBv]; rfl
    have hLidToNat : (2#64 * BitVec.ofNat 64 loops.length + s).toNat =
        2 * loops.length + s.toNat := by
      rw [vkPoly_bv64_add_toNat (by rw [h2Nl]; omega), h2Nl]
    have hFiLtF : (2#64 + s).toNat < faces.length := by omega
    have ⟨_, _, _, ft64, _, _, _, lft⟩ := hPfRo3 (2#64 + s).toNat hFiLtF
    dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    have ⟨hO1, hm1⟩ := vkPoly_st0 (2#64 + s) 4 (2#64 + s) (by decide) (by omega) hmlFL
    have ⟨hO2, hm2⟩ := vkPoly_stOff (2#64 + s) 4 1 (2#64 * BitVec.ofNat 64 loops.length + s)
      (by decide) (by simp; omega) hm1
    have ⟨hO3, hm3⟩ := vkPoly_stOff (2#64 + s) 4 2 1#64 (by decide) (by simp; omega) hm2
    have ⟨hO4, hm4⟩ := vkPoly_stOff (2#64 + s) 4 3
      (BitVec.ofNat 64 (faces[(2#64 + s).toNat]'hFiLtF).originTag)
      (by decide) (by simp; omega) hm3
    have hm4' := vkPoly_sep_swap hm4
    have ⟨hO5, hm5⟩ := vkPoly_st0 (2#64 * BitVec.ofNat 64 loops.length + s) 4 (2#64 + s)
      (by decide) (by simp [hLidToNat]; omega) hm4'
    have ⟨hO6, hm6⟩ := vkPoly_stOff (2#64 * BitVec.ofNat 64 loops.length + s) 4 1
      (2#64 * mBv + 4#64 * s) (by decide) (by simp [hLidToNat]; omega) hm5
    have ⟨hO7, hm7⟩ := vkPoly_stOff (2#64 * BitVec.ofNat 64 loops.length + s) 4 2 4#64
      (by decide) (by simp [hLidToNat]; omega) hm6
    have ⟨hO8, hm8⟩ := vkPoly_stOff (2#64 * BitVec.ofNat 64 loops.length + s) 4 3 0#64
      (by decide) (by simp [hLidToNat]; omega) hm7
    refine ⟨_, vkPoly_load_eq2 hmlFL hOutF3, hO1,
      _, vkPoly_load_eq2 hm1 hOutF3, hO2,
      _, vkPoly_load_eq2 hm2 hOutF3, hO3,
      _, vkPoly_load_eq2 hm3 hOutF3, _, vkPoly_load_eq2 hm3 lpf3,
      _, vkPoly_load_eq2_off (by decide) hm3 lft, hO4,
      _, vkPoly_load_eq2 hm4 hOutL3, hO5,
      _, vkPoly_load_eq2 (vkPoly_sep_swap hm5) hOutL3, hO6,
      _, vkPoly_load_eq2 (vkPoly_sep_swap hm6) hOutL3, hO7,
      _, vkPoly_load_eq2 (vkPoly_sep_swap hm7) hOutL3, hO8, ?_⟩
    apply ihS (s + 1, ()) _ (cv_inc_dec hsLt (by omega))
    dsimp only
    have ⟨hfL', hlL', hF0', hF1', hFS', hLB', hLT', hLS'⟩ :=
      cv_prof_loop2_dec hfLen hlLen' hFCap hLCap hFLe hmLe hNlMax hsLt hFiLtF ft64
        hF0S hF1S hFSide hLBotS hLTopS hLSide
    exact ⟨cv_inc_le hsLt (by omega), _, _, hfL', hlL', vkPoly_sep_swap hm8,
      hF0', hF1', hFS', hLB', hLT', hLS'⟩
  intro hcGe
  dsimp only [Arg.val] at hcGe
  have hsEq : s.toNat = mBv.toNat := by have := vkPoly_ult_false hcGe; omega
  have hFacesDone : (List.range (2 + mBv.toNat)).map (vkPolyDecFace fWs) =
      (vkPolyOfProfExtrude loops mBv.toNat verts surfs faces hes).faces :=
    cv_prof_faces_eq hFLe hF0S hF1S (fun k hk => hFSide k (by omega))
  have hLoopsDone : (List.range (2 * loops.length + mBv.toNat)).map (vkPolyDecLoop lWs') =
      (vkPolyOfProfExtrude loops mBv.toNat verts surfs faces hes).loops :=
    cv_prof_loops_eq hLBotS hLTopS (fun k hk => hLSide k (by omega))
  obtain ⟨mR4, hmH1, hOutH4, hRo4, hBack4⟩ :=
    (cv_prof_reframe_arr (hBack3 fWs lWs' mlS hmlFL) hRoR).2.2.2
  rcases hRo4 with ⟨_, _, _, _, _, phPtr4, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, lph4, _, _, _, _, _, _, _, _, _, hPhRo4⟩
  clear ihS hsLe hF0S hF1S hFSide hLBotS hLTopS hLSide hmlFL hOutF3 hOutL3 hBack3 hmFL1 hPfRo3 lpf3
  floop_inv
    (inv := fun (i, ()) ml =>
      i.toNat ≤ 6 * mBv.toNat ∧
      ∃ heWs : List (BitVec 64), heWs.length = 6 * caps.heCap ∧
        (array64 hPtr heWs ⋆ Eq mR4) ml ∧
        ∀ k, k < i.toNat →
          let ph := hes.getD k default
          let lid :=
            if k < mBv.toNat then ph.loop
            else if k < 2 * mBv.toNat then loops.length + ph.loop
            else 2 * loops.length + (k - 2 * mBv.toNat) / 4
          vkPolyDecHe heWs k = ⟨ph.v0, ph.v1, ph.twin, ph.next, ph.prev, lid⟩)
    (μ := fun (i, ()) => 6 * mBv.toNat - i.toNat)
  · fjump; exact ⟨Nat.zero_le _, heWs0, hheLen0, hmH1, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  rename_i mlH ihH hiLeH heWs hheLen hmlH hHePrev
  constructor
  · intro hcLt
    dsimp only [Arg.val] at hcLt
    have hiLt : i.toNat < 6 * mBv.toNat := by
      have := vkPoly_ult_true hcLt; rw [hNhBv] at this; exact this
    have hiHL : i.toNat < hes.length := by omega
    have ⟨v064, v164, tw64, nx64, pv64, _, lp58, _, lv0, lv1, ltw, lnx, lpv, _, llp, _⟩ :=
      hPhRo4 i.toNat hiHL
    repeat (first | apply cv_copy_v | apply cv_copy_i; dsimp only)
    apply wp_join_group (ts := [i64])
      (P := fun (lid, ()) ml' =>
        ml' = mlH ∧
        lid.toNat =
          if i.toNat < mBv.toNat then (hes[i.toNat]'hiHL).loop
          else if i.toNat < 2 * mBv.toNat then loops.length + (hes[i.toNat]'hiHL).loop
          else 2 * loops.length + (i.toNat - 2 * mBv.toNat) / 4)
    · rintro _Jlid ⟨lid, ⟨⟩⟩ ml' ⟨rfl, hLidEq⟩
      dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      have ⟨hO1, hm1⟩ := vkPoly_st0 i 6 (BitVec.ofNat 64 (hes[i.toNat]'hiHL).v0)
        (by decide) (by omega) hmlH
      have ⟨hO2, hm2⟩ := vkPoly_stOff i 6 1 (BitVec.ofNat 64 (hes[i.toNat]'hiHL).v1)
        (by decide) (by simp; omega) hm1
      have ⟨hO3, hm3⟩ := vkPoly_stOff i 6 2 (BitVec.ofNat 64 (hes[i.toNat]'hiHL).twin)
        (by decide) (by simp; omega) hm2
      have ⟨hO4, hm4⟩ := vkPoly_stOff i 6 3 (BitVec.ofNat 64 (hes[i.toNat]'hiHL).next)
        (by decide) (by simp; omega) hm3
      have ⟨hO5, hm5⟩ := vkPoly_stOff i 6 4 (BitVec.ofNat 64 (hes[i.toNat]'hiHL).prev)
        (by decide) (by simp; omega) hm4
      have ⟨hO6, hm6⟩ := vkPoly_stOff i 6 5 lid (by decide) (by simp; omega) hm5
      refine ⟨_, vkPoly_load_eq hmlH hOutH4, _, vkPoly_load_eq hmlH lph4,
        _, vkPoly_load_eq0 (by decide) hmlH lv0, hO1,
        _, vkPoly_load_eq hm1 hOutH4, _, vkPoly_load_eq hm1 lph4,
        _, vkPoly_load_eq_off (by decide) hm1 lv1, hO2,
        _, vkPoly_load_eq hm2 hOutH4, _, vkPoly_load_eq hm2 lph4,
        _, vkPoly_load_eq_off (by decide) hm2 ltw, hO3,
        _, vkPoly_load_eq hm3 hOutH4, _, vkPoly_load_eq hm3 lph4,
        _, vkPoly_load_eq_off (by decide) hm3 lnx, hO4,
        _, vkPoly_load_eq hm4 hOutH4, _, vkPoly_load_eq hm4 lph4,
        _, vkPoly_load_eq_off (by decide) hm4 lpv, hO5,
        _, vkPoly_load_eq hm5 hOutH4, hO6, ?_⟩
      apply ihH (i + 1, ()) _ (cv_inc_dec hiLt (by omega))
      dsimp only
      have ⟨hheL', hH'⟩ := cv_prof_loop3_dec hheLen hHeCap hiLt hmLe hiHL
        v064 v164 tw64 nx64 pv64 hLidEq hHePrev
      exact ⟨cv_inc_le hiLt (by omega), _, hheL', hm6, hH'⟩
    · intro Jlid hJlid
      dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      constructor
      · intro hLt1
        have hiM : i.toNat < mBv.toNat := vkPoly_ult_true hLt1
        refine ⟨_, vkPoly_load_eq hmlH lph4, _, vkPoly_load_eq_off (by decide) hmlH llp,
          hJlid _ mlH ⟨rfl, ?_⟩⟩
        simp only [hiM, ↓reduceIte,
          vkPoly_bv64_ofNat_toNat (show (hes[i.toNat]'hiHL).loop < 2 ^ 64 by omega)]
      intro hGe1
      have hNiM : ¬ i.toNat < mBv.toNat := vkPoly_ult_false hGe1
      have h2m : ((2 : BitVec 64) * mBv).toNat = 2 * mBv.toNat := by
        rw [vkPoly_bv64_mul_toNat (by rw [show (2 : BitVec 64).toNat = 2 from rfl]; omega)]; rfl
      intro Js ⟨hJs, _⟩
      constructor
      · intro hLt2
        have hi2M : i.toNat < 2 * mBv.toNat := by
          have := vkPoly_ult_true hLt2; rw [h2m] at this; exact this
        refine ⟨_, vkPoly_load_eq hmlH lph4, _, vkPoly_load_eq_off (by decide) hmlH llp,
          hJs _ mlH (hJlid _ mlH ⟨rfl, ?_⟩)⟩
        dsimp only [Arg.val]
        simp only [hNiM, hi2M, ↓reduceIte]
        have hLp64 : (hes[i.toNat]'hiHL).loop < 2 ^ 64 := by omega
        rw [vkPoly_bv64_add_toNat (by rw [hNlBv, vkPoly_bv64_ofNat_toNat hLp64]; omega),
          hNlBv, vkPoly_bv64_ofNat_toNat hLp64]
      intro hGe2
      have hNi2M : ¬ i.toNat < 2 * mBv.toNat := by
        have := vkPoly_ult_false hGe2; rw [h2m] at this; exact this
      apply hJs _ mlH (hJlid _ mlH ⟨rfl, ?_⟩)
      dsimp only [Arg.val]
      simp only [hNiM, hNi2M, ↓reduceIte]
      have h2Nl : ((2 : BitVec 64) * BitVec.ofNat 64 loops.length).toNat = 2 * loops.length := by
        rw [vkPoly_bv64_mul_toNat
          (by rw [show (2 : BitVec 64).toNat = 2 from rfl, hNlBv]; omega), hNlBv]; rfl
      have hSub : (i - (2 : BitVec 64) * mBv).toNat = i.toNat - 2 * mBv.toNat := by
        rw [vkPoly_bv64_sub_toNat (by omega), h2m]
      have hShr : ((i - (2 : BitVec 64) * mBv) >>> ((2 : BitVec 64).toNat % 64)).toNat =
          (i.toNat - 2 * mBv.toNat) / 4 := by
        have hMod : (2 : BitVec 64).toNat % 64 = (2#64 : BitVec 64).toNat := rfl
        rw [hMod, vkPoly_bv64_shr2_toNat, hSub]
      rw [vkPoly_bv64_add_toNat (by rw [h2Nl, hShr]; omega), h2Nl, hShr]
  intro hcGe
  dsimp only [Arg.val] at hcGe
  have hiEqH : i.toNat = 6 * mBv.toNat := by
    have := vkPoly_ult_false hcGe; rw [hNhBv] at this; omega
  have hHesDone : (List.range (6 * mBv.toNat)).map (vkPolyDecHe heWs) =
      (vkPolyOfProfExtrude loops mBv.toNat verts surfs faces hes).hes := by
    unfold vkPolyOfProfExtrude
    apply List.ext_getElem
    · simp
    intro k hk1 hk2
    simp only [List.length_map, List.length_range] at hk1
    simp only [List.getElem_map, List.getElem_range]
    exact hHePrev k (by omega)
  exact hQ fWs lWs' heWs mlH hfLen hlLen' hheLen (hBack4 heWs mlH hmlH)
    ⟨hFacesDone, hLoopsDone, hHesDone⟩

/-! ## 4. `16`: `brep_vk_from_profile_prod_wp` -/

private theorem cv_from_prof_shell_eq {loops : List VkPolyProfLoopModel} {mSegs : Nat}
    {verts : List VkPolyVertModel} {surfs : List VkPolyProfSurfModel}
    {faces : List VkPolyProfFaceModel} {hes : List VkPolyProfHeModel}
    {hWs vWs sWs fWs lWs heWs : List (BitVec 64)}
    (hVLen : verts.length = 2 * mSegs) (hSLen : surfs.length = 2 + mSegs)
    (hHdr : vkPolyDecHdr hWs =
      ⟨2 * mSegs, 2 + mSegs, 2 + mSegs, 2 * loops.length + mSegs, 6 * mSegs, 1, 1, 0⟩)
    (hV : ∀ i (hi : i < verts.length), vkPolyDecVert vWs i = verts[i]'hi)
    (hS : ∀ i (hi : i < surfs.length),
      let sf := surfs[i]'hi
      vkPolyDecSurf sWs i =
        ⟨sf.kind - 1, sf.p0, sf.p1, sf.p2, sf.p3, sf.orient, sf.tag0, sf.tag1⟩)
    (hF : (List.range (2 + mSegs)).map (vkPolyDecFace fWs) =
      (vkPolyOfProfExtrude loops mSegs verts surfs faces hes).faces)
    (hL : (List.range (2 * loops.length + mSegs)).map (vkPolyDecLoop lWs) =
      (vkPolyOfProfExtrude loops mSegs verts surfs faces hes).loops)
    (hH : (List.range (6 * mSegs)).map (vkPolyDecHe heWs) =
      (vkPolyOfProfExtrude loops mSegs verts surfs faces hes).hes) :
    vkPolyDecShell hWs vWs sWs fWs lWs heWs =
      vkPolyOfProfExtrude loops mSegs verts surfs faces hes := by
  unfold vkPolyDecShell
  simp only [hHdr]
  have hvEq : (List.range (2 * mSegs)).map (vkPolyDecVert vWs) = verts := by
    apply List.ext_getElem
    · simp [hVLen]
    intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range]
    exact hV i hi2
  have hsEq : (List.range (2 + mSegs)).map (vkPolyDecSurf sWs) =
      surfs.map (fun s => ⟨s.kind - 1, s.p0, s.p1, s.p2, s.p3, s.orient, s.tag0, s.tag1⟩) := by
    apply List.ext_getElem
    · simp [hSLen]
    intro i hi1 hi2
    simp only [List.length_map] at hi2
    simp only [List.getElem_map, List.getElem_range]
    exact hS i hi2
  rw [hvEq, hsEq, hF, hL, hH]
  rfl

private theorem cv_from_prof_pack_out {outBufsPtr outHdrPtr vPtr sPtr fPtr lPtr hPtr : BitVec 64}
    {caps : VkPolyCaps} {hWs vWs sWs fWs lWs heWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hVC : caps.vCap < 2 ^ 56) (hSC : caps.sCap < 2 ^ 56) (hFC : caps.fCap < 2 ^ 56)
    (hLC : caps.lCap < 2 ^ 56) (hHC : caps.heCap < 2 ^ 56)
    (hhL : hWs.length = 8) (hvL : vWs.length = 4 * caps.vCap) (hsL : sWs.length = 8 * caps.sCap)
    (hfL : fWs.length = 4 * caps.fCap) (hlL : lWs.length = 4 * caps.lCap)
    (hheL : heWs.length = 6 * caps.heCap)
    (hm : (array64 outBufsPtr
      [ vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap
      , fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap
      , hPtr, BitVec.ofNat 64 caps.heCap ] ⋆
      array64 outHdrPtr hWs ⋆ array64 vPtr vWs ⋆ array64 sPtr sWs ⋆
      array64 fPtr fWs ⋆ array64 lPtr lWs ⋆ array64 hPtr heWs ⋆ R) m) :
    (VkPolyShellOutAt outBufsPtr outHdrPtr caps
      (vkPolyDecShell hWs vWs sWs fWs lWs heWs) ⋆ R) m := by
  obtain ⟨mS, mR, hu, hdj, hS, hR⟩ := sep_iff.mp (by fperm hm :
    ((array64 outBufsPtr
      [ vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap
      , fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap
      , hPtr, BitVec.ofNat 64 caps.heCap ] ⋆
      array64 outHdrPtr hWs ⋆ array64 vPtr vWs ⋆ array64 sPtr sWs ⋆
      array64 fPtr fWs ⋆ array64 lPtr lWs ⋆ array64 hPtr heWs) ⋆ R) m)
  exact sep_iff.mpr ⟨mS, mR, hu, hdj,
    ⟨vPtr, sPtr, fPtr, lPtr, hPtr, hWs, vWs, sWs, fWs, lWs, heWs,
     hVC, hSC, hFC, hLC, hHC, hhL, hvL, hsL, hfL, hlL, hheL, rfl, hS⟩, hR⟩

public theorem brep_vk_from_profile_prod_wp (Γ : Env)
    (hCopy : Γ.Has "brep_vk_prof_copy_vs" brepVkProfCopyVsSpec)
    (hFill : Γ.Has "brep_vk_prof_fill_topo" brepVkProfFillTopoSpec)
    (hWf : Γ.Has "brep_vk_check_shell_wf" brepVkCheckShellWfSpec) :
    ∀ xs m Q X, brepVkFromProfileProdSpec xs m Q X →
      Func.wp Γ brep_vk_from_profile_prod.body xs m Q X := by
  dsimp only [brep_vk_from_profile_prod]
  rintro ⟨inpPtr, pbufsPtr, pcntPtr, outBufsPtr, outHdrPtr, ⟨⟩⟩ m Q X
    ⟨loops, mSegs, verts, surfs, faces, hes, cnts, caps, R,
     hmSlots, hRoR, hvLenEq, hsLenEq, hfLenEq, hheLenEq, hQ⟩
  obtain ⟨mSl, mR0, hu0, hdj0, ⟨sh0, hOut0⟩, hRm0⟩ := sep_iff.mp hmSlots
  have hRoM : VkPolyProfBundleRoAt inpPtr pbufsPtr pcntPtr loops mSegs
      verts surfs faces hes cnts m :=
    vkPoly_profBundle_frame (A := Eq mSl) (sep_iff.mpr ⟨mSl, mR0, hu0, hdj0, rfl, rfl⟩)
      (hRoR mR0 hRm0)
  have hFail6 : Q (6#64, ()) m :=
    hQ 6#64 sh0 m (Or.inr (Or.inr rfl)) (sep_iff.mpr ⟨mSl, mR0, hu0, hdj0, hOut0, hRm0⟩)
      (fun h => absurd h (by decide))
  have hFail5 : Q (5#64, ()) m :=
    hQ 5#64 sh0 m (Or.inr (Or.inl rfl)) (sep_iff.mpr ⟨mSl, mR0, hu0, hdj0, hOut0, hRm0⟩)
      (fun h => absurd h (by decide))
  rcases hOut0 with ⟨vPtr, sPtr, fPtr, lPtr, hPtr, hWs0, vWs0, sWs0, fWs0, lWs0, heWs0,
    hVC, hSC, hFC, hLC, hHC, hhL0, hvL0, hsL0, hfL0, hlL0, hheL0, _, hOutSep0⟩
  let ob := array64 outBufsPtr
    [ vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap
    , fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap
    , hPtr, BitVec.ofNat 64 caps.heCap ]
  have hmFlat : (ob ⋆ array64 outHdrPtr hWs0 ⋆ array64 vPtr vWs0 ⋆ array64 sPtr sWs0 ⋆
      array64 fPtr fWs0 ⋆ array64 lPtr lWs0 ⋆ array64 hPtr heWs0 ⋆ R) m := by
    have h1 : ((ob ⋆ array64 outHdrPtr hWs0 ⋆ array64 vPtr vWs0 ⋆ array64 sPtr sWs0 ⋆
        array64 fPtr fWs0 ⋆ array64 lPtr lWs0 ⋆ array64 hPtr heWs0) ⋆ R) m :=
      sep_iff.mpr ⟨mSl, mR0, hu0, hdj0, hOutSep0, hRm0⟩
    fperm h1
  have hObAt : (ob ⋆ (array64 outHdrPtr hWs0 ⋆ array64 vPtr vWs0 ⋆ array64 sPtr sWs0 ⋆
      array64 fPtr fWs0 ⋆ array64 lPtr lWs0 ⋆ array64 hPtr heWs0 ⋆ R)) m := by fperm hmFlat
  have hLvCap : loadVal m i64 (outBufsPtr + 8#64) = some (BitVec.ofNat 64 caps.vCap) := by
    simpa using vkPoly_array64_load hObAt (idx := 1) (by simp)
  have hLsCap : loadVal m i64 (outBufsPtr + 24#64) = some (BitVec.ofNat 64 caps.sCap) := by
    simpa using vkPoly_array64_load hObAt (idx := 3) (by simp)
  have hLfCap : loadVal m i64 (outBufsPtr + 40#64) = some (BitVec.ofNat 64 caps.fCap) := by
    simpa using vkPoly_array64_load hObAt (idx := 5) (by simp)
  have hLlCap : loadVal m i64 (outBufsPtr + 56#64) = some (BitVec.ofNat 64 caps.lCap) := by
    simpa using vkPoly_array64_load hObAt (idx := 7) (by simp)
  have hLhCap : loadVal m i64 (outBufsPtr + 72#64) = some (BitVec.ofNat 64 caps.heCap) := by
    simpa using vkPoly_array64_load hObAt (idx := 9) (by simp)
  rcases hRoM with ⟨lpPtr, _, _, _, _, _, _, _, _, _,
    hLp58, hm58, _, _, _, _, _, _, _, _, hcv64, hcs64, hcf64, hch64,
    linpLp, linpNl, _, linpMs, _, _, _, _, _, _, _, _,
    lpcV, lpcS, lpcF, lpcH, hLpRo, _, _, _, _⟩
  clear hObAt hmSlots hOutSep0
  dsimp only [Func.wp, brep_vk_from_profile_prod_body]
  apply cv_add_vi; dsimp only; apply vkPoly_wp_load64 linpNl
  apply cv_add_vi; dsimp only; apply vkPoly_wp_load64 linpMs
  -- Check `n_lp == 0 || n_lp > MAX || m < 2 || m > 32760`
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz; · (intro _; exact hFail6)
  intro hcNlNe0
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz; · (intro _; exact hFail6)
  intro hcNlLeMax
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz; · (intro _; exact hFail6)
  intro hcMGe2
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz; · (intro _; exact hFail6)
  intro hcMLe
  have hLp64 : loops.length < 2 ^ 64 := by omega
  have hm64 : mSegs < 2 ^ 64 := by omega
  have hNlPos : 1 ≤ loops.length := by
    have hne := vkPoly_eq_false hcNlNe0
    have hnz : loops.length ≠ 0 := fun h => hne ((vkPoly_bv64_nat_eq_iff hLp64 (by decide)).mpr h)
    omega
  have hNlLeMax : loops.length ≤ 65536 := by
    have h := vkPoly_ugt_false hcNlLeMax
    rw [vkPoly_bv64_ofNat_toNat hLp64, show (65536 : BitVec 64).toNat = 65536 from rfl] at h
    exact Nat.le_of_not_lt h
  have hmGe2 : 2 ≤ mSegs := by
    have h := vkPoly_ult_false hcMGe2
    rw [vkPoly_bv64_ofNat_toNat hm64, show (2 : BitVec 64).toNat = 2 from rfl] at h
    exact Nat.le_of_not_lt h
  have hmLe : mSegs ≤ 32760 := by
    have h := vkPoly_ugt_false hcMLe
    rw [vkPoly_bv64_ofNat_toNat hm64, show (32760 : BitVec 64).toNat = 32760 from rfl] at h
    exact Nat.le_of_not_lt h
  -- Compute nv, ns, nf, nl, nh
  apply cv_mul_iv; dsimp only; apply cv_add_iv; dsimp only
  apply cv_add_iv; dsimp only; apply cv_mul_iv; dsimp only
  apply cv_add_vv; dsimp only; apply cv_mul_iv; dsimp only
  have hNvBv : ((2 : BitVec 64) * BitVec.ofNat 64 mSegs).toNat = 2 * mSegs := by
    rw [vkPoly_bv64_mul_toNat
      (by rw [show (2 : BitVec 64).toNat = 2 from rfl, vkPoly_bv64_ofNat_toNat hm64]; omega),
      vkPoly_bv64_ofNat_toNat hm64]; rfl
  have hNsBv : ((2 : BitVec 64) + BitVec.ofNat 64 mSegs).toNat = 2 + mSegs := by
    rw [vkPoly_bv64_add_toNat
      (by rw [show (2 : BitVec 64).toNat = 2 from rfl, vkPoly_bv64_ofNat_toNat hm64]; omega),
      vkPoly_bv64_ofNat_toNat hm64]; rfl
  have hNl2Bv : ((2 : BitVec 64) * BitVec.ofNat 64 loops.length + BitVec.ofNat 64 mSegs).toNat =
      2 * loops.length + mSegs := by
    have h2l : ((2 : BitVec 64) * BitVec.ofNat 64 loops.length).toNat = 2 * loops.length := by
      rw [vkPoly_bv64_mul_toNat
        (by rw [show (2 : BitVec 64).toNat = 2 from rfl, vkPoly_bv64_ofNat_toNat hLp64]; omega),
        vkPoly_bv64_ofNat_toNat hLp64]; rfl
    rw [vkPoly_bv64_add_toNat (by rw [h2l, vkPoly_bv64_ofNat_toNat hm64]; omega),
      h2l, vkPoly_bv64_ofNat_toNat hm64]
  have hNhBv : ((6 : BitVec 64) * BitVec.ofNat 64 mSegs).toNat = 6 * mSegs := by
    rw [vkPoly_bv64_mul_toNat
      (by rw [show (6 : BitVec 64).toNat = 6 from rfl, vkPoly_bv64_ofNat_toNat hm64]; omega),
      vkPoly_bv64_ofNat_toNat hm64]; rfl
  -- Check `nl > VKPOLY_MAX_COUNT`
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz; · (intro _; exact hFail6)
  intro hcNlMax
  have hNlMax : 2 * loops.length + mSegs ≤ vkPolyMaxCount := by
    have h := vkPoly_ugt_false hcNlMax
    rw [hNl2Bv, show (65536 : BitVec 64).toNat = 65536 from rfl] at h
    unfold vkPolyMaxCount; omega
  -- Check pcnt counts
  apply vkPoly_wp_load64 lpcV
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz; · (intro _; exact hFail6)
  intro hcPcV
  apply cv_add_vi; dsimp only; apply vkPoly_wp_load64 lpcS
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz; · (intro _; exact hFail6)
  intro hcPcS
  apply cv_add_vi; dsimp only; apply vkPoly_wp_load64 lpcF
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz; · (intro _; exact hFail6)
  intro hcPcF
  apply cv_add_vi; dsimp only; apply vkPoly_wp_load64 lpcH
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz; · (intro _; exact hFail6)
  intro hcPcH
  have hCntV : cnts.nVerts = 2 * mSegs := by
    have := congrArg BitVec.toNat (vkPoly_ne_false hcPcV)
    rw [vkPoly_bv64_ofNat_toNat hcv64, hNvBv] at this; exact this
  have hCntS : cnts.nSurfs = 2 + mSegs := by
    have := congrArg BitVec.toNat (vkPoly_ne_false hcPcS)
    rw [vkPoly_bv64_ofNat_toNat hcs64, hNsBv] at this; exact this
  have hCntF : cnts.nFaces = 2 + mSegs := by
    have := congrArg BitVec.toNat (vkPoly_ne_false hcPcF)
    rw [vkPoly_bv64_ofNat_toNat hcf64, hNsBv] at this; exact this
  have hCntH : cnts.nHes = 6 * mSegs := by
    have := congrArg BitVec.toNat (vkPoly_ne_false hcPcH)
    rw [vkPoly_bv64_ofNat_toNat hch64, hNhBv] at this; exact this
  -- Check output buffer capacities
  apply cv_add_vi; dsimp only; apply vkPoly_wp_load64 hLvCap
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz; · (intro _; exact hFail5)
  intro hcVCap
  apply cv_add_vi; dsimp only; apply vkPoly_wp_load64 hLsCap
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz; · (intro _; exact hFail5)
  intro hcSCap
  apply cv_add_vi; dsimp only; apply vkPoly_wp_load64 hLfCap
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz; · (intro _; exact hFail5)
  intro hcFCap
  apply cv_add_vi; dsimp only; apply vkPoly_wp_load64 hLlCap
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz; · (intro _; exact hFail5)
  intro hcLCap
  apply cv_add_vi; dsimp only; apply vkPoly_wp_load64 hLhCap
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz; · (intro _; exact hFail5)
  intro hcHCap
  have hVCapOk : 2 * mSegs ≤ caps.vCap := by
    have h := vkPoly_ult_false hcVCap; rw [vkPoly_bv64_ofNat_toNat (by omega), hNvBv] at h; omega
  have hSCapOk : 2 + mSegs ≤ caps.sCap := by
    have h := vkPoly_ult_false hcSCap; rw [vkPoly_bv64_ofNat_toNat (by omega), hNsBv] at h; omega
  have hFCapOk : 2 + mSegs ≤ caps.fCap := by
    have h := vkPoly_ult_false hcFCap; rw [vkPoly_bv64_ofNat_toNat (by omega), hNsBv] at h; omega
  have hLCapOk : 2 * loops.length + mSegs ≤ caps.lCap := by
    have h := vkPoly_ult_false hcLCap; rw [vkPoly_bv64_ofNat_toNat (by omega), hNl2Bv] at h; omega
  have hHCapOk : 6 * mSegs ≤ caps.heCap := by
    have h := vkPoly_ult_false hcHCap; rw [vkPoly_bv64_ofNat_toNat (by omega), hNhBv] at h; omega
  -- Load `plps = inp->loops` and validate loops
  apply vkPoly_wp_load64 linpLp
  floop_inv
    (inv := fun (cur, l, ()) ml =>
      m = ml ∧ l.toNat ≤ loops.length ∧ cur.toNat ≤ mSegs ∧
      ∀ k (hk : k < loops.length), k < l.toNat → (loops[k]'hk).segStart ≤ mSegs)
    (μ := fun (_, l, ()) => loops.length - l.toNat)
  · fjump; exact ⟨rfl, Nat.zero_le _, Nat.zero_le _, fun _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
  rename_i ihLp hlLe hCurLe hSegPrev
  constructor
  · intro hcLt
    dsimp only [Arg.val] at hcLt
    have hlLt : l.toNat < loops.length := by
      have := vkPoly_ult_true hcLt; rw [vkPoly_bv64_ofNat_toNat hLp64] at this; exact this
    have ⟨ss64, sc64, ish64, _, lss, lsc, lish, _⟩ := hLpRo l.toNat hlLt
    dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    have hL0 : loadVal m i64 (lpPtr + l * 32) =
        some (BitVec.ofNat 64 (loops[l.toNat]'hlLt).segStart) := by
      change loadVal m i64 (lpPtr + l * 32#64) = _
      rw [vkPoly_bv64_mul_stride lpPtr l 32 (by decide)]; exact lss
    have hL1 : loadVal m i64 (lpPtr + l * 32 + 8) =
        some (BitVec.ofNat 64 (loops[l.toNat]'hlLt).segCount) := by
      change loadVal m i64 (lpPtr + l * 32#64 + 8#64) = _
      rw [vkPoly_bv64_mul_stride lpPtr l 32 (by decide)]; exact lsc
    have hL2 : loadVal m i64 (lpPtr + l * 32 + 16) =
        some (BitVec.ofNat 64 (loops[l.toNat]'hlLt).isHole) := by
      change loadVal m i64 (lpPtr + l * 32#64 + 16#64) = _
      rw [vkPoly_bv64_mul_stride lpPtr l 32 (by decide)]; exact lish
    refine ⟨_, hL0, _, hL1, _, hL2, fun _ => hFail6, fun hStEq =>
      ⟨fun _ => hFail6, fun _ => ⟨fun _ => hFail6, fun hCntLe =>
        ⟨fun _ => hFail6, fun _ => fun Js ⟨hJs, _⟩ =>
          ⟨fun _ => ⟨fun _ => hFail6, fun _ => hJs () m ?_⟩, fun _ => hJs () m ?_⟩⟩⟩⟩⟩
    all_goals
      dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      have hStVal : (loops[l.toNat]'hlLt).segStart = cur.toNat := by
        have := congrArg BitVec.toNat (vkPoly_ne_false hStEq)
        rwa [vkPoly_bv64_ofNat_toNat ss64] at this
      have hSubM : (BitVec.ofNat 64 mSegs - cur).toNat = mSegs - cur.toNat := by
        rw [vkPoly_bv64_sub_toNat (by rw [vkPoly_bv64_ofNat_toNat hm64]; omega),
          vkPoly_bv64_ofNat_toNat hm64]
      have hCntBound : (loops[l.toNat]'hlLt).segCount ≤ mSegs - cur.toNat := by
        have := vkPoly_ugt_false hCntLe
        rw [vkPoly_bv64_ofNat_toNat sc64, hSubM] at this; omega
      have hCurAdd : (cur + BitVec.ofNat 64 (loops[l.toNat]'hlLt).segCount).toNat =
          cur.toNat + (loops[l.toNat]'hlLt).segCount := by
        rw [vkPoly_bv64_add_toNat (by rw [vkPoly_bv64_ofNat_toNat sc64]; omega),
          vkPoly_bv64_ofNat_toNat sc64]
      apply ihLp (cur + BitVec.ofNat 64 (loops[l.toNat]'hlLt).segCount, l + 1, ()) m
        (cv_inc_dec hlLt (by omega))
      dsimp only
      have hInc := vkPoly_bv64_add1_toNat (x := l) (by omega)
      refine ⟨rfl, cv_inc_le hlLt (by omega), by omega, fun k hk hlt1 => ?_⟩
      by_cases hlt : k < l.toNat
      · exact hSegPrev k hk hlt
      · have hkEq : k = l.toNat := by omega
        subst hkEq; omega
  intro hcGe
  dsimp only [Arg.val] at hcGe
  have hlEq : l.toNat = loops.length := by
    have := vkPoly_ult_false hcGe; rw [vkPoly_bv64_ofNat_toNat hLp64] at this; omega
  have hSegAll : ∀ k (hk : k < loops.length), (loops[k]'hk).segStart ≤ mSegs :=
    fun k hk => hSegPrev k hk (by omega)
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz; · (intro _; exact hFail6)
  intro _
  -- Call `brep_vk_prof_copy_vs(pbufs, out_bufs, nv, ns)`
  apply wp_call_of_spec; apply hCopy; dsimp only [vals, Arg.val]
  refine ⟨inpPtr, pcntPtr, vPtr, sPtr, fPtr, lPtr, hPtr, loops, mSegs,
    verts, surfs, faces, hes, cnts, caps, vWs0, sWs0,
    (array64 outHdrPtr hWs0 ⋆ array64 fPtr fWs0 ⋆ array64 lPtr lWs0 ⋆ array64 hPtr heWs0 ⋆ R),
    by omega, by omega, by omega, by omega, hVC, hSC, hFC, hLC, hHC, hvL0, hsL0,
    by fperm hmFlat, ?_, fun rc1 vWs1 sWs1 m1 hrc1 hvL1 hsL1 hm1 hOk1 => ?_⟩
  · intro mR hRm
    obtain ⟨mB, mR', hu, hdj, hB, hR'⟩ := sep_iff.mp (by fperm hRm :
      ((array64 outHdrPtr hWs0 ⋆ array64 fPtr fWs0 ⋆ array64 lPtr lWs0 ⋆
        array64 hPtr heWs0) ⋆ R) mR)
    exact vkPoly_profBundle_frame (sep_iff.mpr ⟨mB, mR', hu, hdj, hB, rfl⟩) (hRoR mR' hR')
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz
  · intro _
    exact hQ 6#64 (vkPolyDecShell hWs0 vWs1 sWs1 fWs0 lWs0 heWs0) m1 (Or.inr (Or.inr rfl))
      (cv_from_prof_pack_out hVC hSC hFC hLC hHC hhL0 hvL1 hsL1 hfL0 hlL0 hheL0 (by fperm hm1))
      (fun h => absurd h (by decide))
  intro hcRc1Eq
  have ⟨hVOk, hSOk⟩ := hOk1 (vkPoly_ne_false hcRc1Eq)
  -- Call `brep_vk_prof_fill_topo(inp, pbufs, out_bufs, m)`
  apply wp_call_of_spec; apply hFill; dsimp only [vals, Arg.val]
  refine ⟨pcntPtr, vPtr, sPtr, fPtr, lPtr, hPtr, loops, verts, surfs, faces, hes, cnts, caps,
    fWs0, lWs0, heWs0,
    (array64 outHdrPtr hWs0 ⋆ array64 vPtr vWs1 ⋆ array64 sPtr sWs1 ⋆ R),
    by rw [vkPoly_bv64_ofNat_toNat hm64]; exact hmGe2,
    by rw [vkPoly_bv64_ofNat_toNat hm64]; exact hmLe,
    hNlPos, by rw [vkPoly_bv64_ofNat_toNat hm64]; exact hNlMax,
    by rw [vkPoly_bv64_ofNat_toNat hm64]; exact hSegAll,
    by rw [vkPoly_bv64_ofNat_toNat hm64]; omega,
    by rw [vkPoly_bv64_ofNat_toNat hm64]; omega,
    by rw [vkPoly_bv64_ofNat_toNat hm64]; exact hFCapOk,
    by rw [vkPoly_bv64_ofNat_toNat hm64]; exact hLCapOk,
    by rw [vkPoly_bv64_ofNat_toNat hm64]; exact hHCapOk,
    hVC, hSC, hFC, hLC, hHC, hfL0, hlL0, hheL0, by fperm hm1, ?_,
    fun fWs1 lWs1 heWs1 m2 hfL1 hlL1 hheL1 hm2 ⟨hFOk, hLOk, hHOk⟩ => ?_⟩
  · intro mR hRm
    obtain ⟨mB, mR', hu, hdj, hB, hR'⟩ := sep_iff.mp (by fperm hRm :
      ((array64 outHdrPtr hWs0 ⋆ array64 vPtr vWs1 ⋆ array64 sPtr sWs1) ⋆ R) mR)
    rw [vkPoly_bv64_ofNat_toNat hm64]
    exact vkPoly_profBundle_frame (sep_iff.mpr ⟨mB, mR', hu, hdj, hB, rfl⟩) (hRoR mR' hR')
  -- Write `out_hdr` (8 words)
  have hmHdr0 : (array64 outHdrPtr hWs0 ⋆
      (ob ⋆ array64 vPtr vWs1 ⋆ array64 sPtr sWs1 ⋆ array64 fPtr fWs1 ⋆
       array64 lPtr lWs1 ⋆ array64 hPtr heWs1 ⋆ R)) m2 := by fperm hm2
  have ⟨hH0, hmH1⟩ := vkPoly_stBase ((2 : BitVec 64) * BitVec.ofNat 64 mSegs) (by omega) hmHdr0
  have ⟨hH1, hmH2⟩ := vkPoly_stIdx 1 ((2 : BitVec 64) + BitVec.ofNat 64 mSegs) (by simp; omega) hmH1
  have ⟨hH2, hmH3⟩ := vkPoly_stIdx 2 ((2 : BitVec 64) + BitVec.ofNat 64 mSegs) (by simp; omega) hmH2
  have ⟨hH3, hmH4⟩ := vkPoly_stIdx 3 ((2 : BitVec 64) * BitVec.ofNat 64 loops.length +
    BitVec.ofNat 64 mSegs) (by simp; omega) hmH3
  have ⟨hH4, hmH5⟩ := vkPoly_stIdx 4 ((6 : BitVec 64) * BitVec.ofNat 64 mSegs) (by simp; omega) hmH4
  have ⟨hH5, hmH6⟩ := vkPoly_stIdx 5 1#64 (by simp; omega) hmH5
  have ⟨hH6, hmH7⟩ := vkPoly_stIdx 6 1#64 (by simp; omega) hmH6
  have ⟨hH7, hmH8⟩ := vkPoly_stIdx 7 0#64 (by simp; omega) hmH7
  apply vkPoly_wp_st hH0
  apply cv_add_vi; dsimp only; apply vkPoly_wp_st hH1
  apply cv_add_vi; dsimp only; apply vkPoly_wp_st hH2
  apply cv_add_vi; dsimp only; apply vkPoly_wp_st hH3
  apply cv_add_vi; dsimp only; apply vkPoly_wp_st hH4
  apply cv_add_vi; dsimp only; apply vkPoly_wp_st hH5
  apply cv_add_vi; dsimp only; apply vkPoly_wp_st hH6
  apply cv_add_vi; dsimp only; apply vkPoly_wp_st hH7
  have hDecH : vkPolyDecHdr ((((((((hWs0.set 0 ((2 : BitVec 64) * BitVec.ofNat 64 mSegs)).set
      1 ((2 : BitVec 64) + BitVec.ofNat 64 mSegs)).set
      2 ((2 : BitVec 64) + BitVec.ofNat 64 mSegs)).set
      3 ((2 : BitVec 64) * BitVec.ofNat 64 loops.length + BitVec.ofNat 64 mSegs)).set
      4 ((6 : BitVec 64) * BitVec.ofNat 64 mSegs)).set 5 1#64).set 6 1#64).set 7 0#64) =
      ⟨2 * mSegs, 2 + mSegs, 2 + mSegs, 2 * loops.length + mSegs, 6 * mSegs, 1, 1, 0⟩ := by
    rw [vkPoly_decHdr_set8 hWs0 hhL0, hNvBv, hNsBv, hNl2Bv, hNhBv]; rfl
  generalize hhWs1 : ((((((((hWs0.set 0 ((2 : BitVec 64) * BitVec.ofNat 64 mSegs)).set
      1 ((2 : BitVec 64) + BitVec.ofNat 64 mSegs)).set
      2 ((2 : BitVec 64) + BitVec.ofNat 64 mSegs)).set
      3 ((2 : BitVec 64) * BitVec.ofNat 64 loops.length + BitVec.ofNat 64 mSegs)).set
      4 ((6 : BitVec 64) * BitVec.ofNat 64 mSegs)).set 5 1#64).set 6 1#64).set 7 0#64) = hWs1
      at hmH8 hDecH
  have hhL1 : hWs1.length = 8 := by subst hhWs1; simp [hhL0]
  have hOutAt : (VkPolyShellOutAt outBufsPtr outHdrPtr caps
      (vkPolyDecShell hWs1 vWs1 sWs1 fWs1 lWs1 heWs1) ⋆ R) _ :=
    cv_from_prof_pack_out hVC hSC hFC hLC hHC hhL1 hvL1 hsL1 hfL1 hlL1 hheL1 (by fperm hmH8)
  have hShEq : vkPolyDecShell hWs1 vWs1 sWs1 fWs1 lWs1 heWs1 =
      vkPolyOfProfExtrude loops mSegs verts surfs faces hes := by
    rw [vkPoly_bv64_ofNat_toNat hm64] at hFOk hLOk hHOk
    exact cv_from_prof_shell_eq (by omega) (by omega) hDecH hVOk hSOk hFOk hLOk hHOk
  have hShRo : VkPolyShellRoAt outHdrPtr outBufsPtr
      (vkPolyDecShell hWs1 vWs1 sWs1 fWs1 lWs1 heWs1) caps _ :=
    vkPoly_shellOutAt_to_ro hOutAt
      (by simp [vkPolyDecShell, hDecH]; exact hVCapOk)
      (by simp [vkPolyDecShell, hDecH]; exact hSCapOk)
      (by simp [vkPolyDecShell, hDecH]; exact hFCapOk)
      (by simp [vkPolyDecShell, hDecH]; exact hLCapOk)
      (by simp [vkPolyDecShell, hDecH]; exact hHCapOk)
  -- Final call `brep_vk_check_shell_wf(out_hdr, out_bufs)`
  apply wp_call_of_spec; apply hWf; dsimp only [vals, Arg.val]
  refine ⟨vkPolyDecShell hWs1 vWs1 sWs1 fWs1 lWs1 heWs1, caps, hShRo, fun rc hrc hIff => ?_⟩
  exact hQ rc _ _ (by rcases hrc with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl))
    hOutAt (fun h1 => ⟨(hIff.mp h1).1, hShEq⟩)

#assert_std3 brep_vk_prof_copy_vs_wp
#assert_std3 brep_vk_prof_fill_topo_wp
#assert_std3 brep_vk_from_profile_prod_wp

end LeanQbe.T.Examples.BRep.Proofs
