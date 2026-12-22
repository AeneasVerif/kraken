/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelCurvedSsi
public import LeanQbe.T.Examples.BRep.Spec.VKernelCurvedSsi
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiWpBase
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiDecompWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiPoly2Wp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiDcelWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

/-!
# Stage V3 Layer 4 Final DCEL Producer WP Proofs (`VKernelCurvedSsiDcel2Wp`, `4` Fns)

Proves the final four Stage V3 WP specifications (completing all `30 / 30` functions):
- `brep_vkssi_dcel_extract_cycles_wp` (fn 22b)
- `brep_vkssi_dcel_ray_climb_cw_wp` (fn 23a)
- `brep_vkssi_dcel_bind_holes_wp` (fn 23b, EXPORT)
- `brep_vkssi_arrange_uv_dcel_wp` (fn 24, EXPORT)
-/

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelCurvedSsi
open LeanQbe.T.Examples.BRep.Spec

/-! ## 1. Helper Lemmas -/

private theorem vkSsi_dcel2_ro_lift {base : BitVec 64} {n : Nat} {mR m : Mem 64}
    {F : Mem 64 → Prop} (hm : (Eq mR ⋆ F) m) (hRo : VkSsiRoWordsAt base n mR) :
    VkSsiRoWordsAt base n m :=
  ⟨hRo.1, fun i hi => let ⟨v, hv⟩ := hRo.2 i hi; ⟨v, loadVal_frame hm hv⟩⟩

private theorem vkSsi_dcel_eu_get0 {euWs : List (BitVec 64)} {nv : Nat}
    (hlen : euWs.length = 8) (h0 : euWs.getD 0 0#64 = BitVec.ofNat 64 nv) :
    euWs[0]'(by omega) = BitVec.ofNat 64 nv := by
  match euWs, hlen, h0 with | _ :: _, _, h => exact h

private theorem vkSsi_dcel_arr8_load_all {p : BitVec 64} {ws : List (BitVec 64)}
    {F : Mem 64 → Prop} {m : Mem 64} (hlen : ws.length = 8) (hm : (array64 p ws ⋆ F) m) :
    loadVal m i64 p = some (ws[0]'(by omega)) ∧
    loadVal m i64 (p + (24 : BitVec 64)) = some (ws[3]'(by omega)) ∧
    loadVal m i64 (p + (32 : BitVec 64)) = some (ws[4]'(by omega)) ∧
    loadVal m i64 (p + (40 : BitVec 64)) = some (ws[5]'(by omega)) :=
  ⟨by simpa using vkSsi_dcel_arr8_load (i := 0) (by omega) hm,
   vkSsi_dcel_arr8_load (i := 3) (by omega) hm,
   vkSsi_dcel_arr8_load (i := 4) (by omega) hm,
   vkSsi_dcel_arr8_load (i := 5) (by omega) hm⟩

/-! ## 2. `brep_vkssi_dcel_extract_cycles` WP Proof (fn 22b) -/

/-- 22b. [Tier 2] `brep_vkssi_dcel_extract_cycles` canonical cycle walk & CCW/CW test WP. -/
public theorem brep_vkssi_dcel_extract_cycles_wp (Γ : Env)
    (hRat : Γ.Has "brep_vkssi_rat_lt_i64" brepVkSsiRatLtI64Spec)
    (hCcw : Γ.Has "brep_vkssi_dcel_cycle_is_ccw" brepVkSsiDcelCycleIsCcwSpec) :
    ∀ xs m Q X, brepVkSsiDcelExtractCyclesSpec xs m Q X →
      Func.wp Γ brep_vkssi_dcel_extract_cycles.body xs m Q X := by
  dsimp [brep_vkssi_dcel_extract_cycles]
  rintro ⟨vPtr, aPtr, nheBv, outPtr, scrPtr, nccwPtr, ⟨⟩⟩ m Q X
    ⟨euPtr, hesPtr, cycPtr, starsPtr, facPtr, degPtr, offPtr, hcPtr, ufPtr, cmPtr, surfBv,
     nv, na, heCap, cycCap, faceCap, vCap, hCap, euWs, R,
     hnccwEq, hnvLo, hnvLe, hnvHi, hnaLo, hnaHi, hnheEq, hHeLe, hHLe, hEu0, hm0, hRoR, hQ⟩
  subst hnccwEq
  obtain ⟨mA, mR, hu, hdj, hA, hRm⟩ := sep_iff.mp hm0
  have hmEq : (VkSsiArrangeOutEUAt outPtr euPtr hesPtr cycPtr starsPtr facPtr
      heCap cycCap faceCap euWs ⋆
      (VkSsiArrangeScrPtrsAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆ Eq mR)) m :=
    fperm% (sep_iff.mpr ⟨mA, mR, hu, hdj, hA, rfl⟩ : ((_ ⋆ _) ⋆ Eq mR) m)
  obtain ⟨hHeCap, hCycCap, hFacCap, hEuLen, hmO⟩ := vkSsi_dcel_outEU_open hmEq
  obtain ⟨hVCap, hHCap, hmS⟩ := vkSsi_dcel_scrPtrs_open
    (fperm% hmO : (VkSsiArrangeScrPtrsAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆
      _) m)
  obtain ⟨hRoV, hRoA⟩ := hRoR mR hRm
  have hFail : ∀ rc ml, vkSsiStatusOk rc →
      (VkSsiDcelOpen outPtr euPtr hesPtr cycPtr starsPtr facPtr
        scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv heCap cycCap faceCap vCap hCap euWs ⋆
        Eq mR) ml → Q (rc, ()) ml := by
    intro rc ml hrc hI
    have hC1 := vkSsi_dcel_scrPtrs_close (scrPtr := scrPtr) (degPtr := degPtr) (offPtr := offPtr)
      (hcPtr := hcPtr) (ufPtr := ufPtr) (cmPtr := cmPtr) (surfBv := surfBv) hVCap hHCap
      (fperm% [VkSsiDcelOpen] hI)
    have hC2 := vkSsi_dcel_outEU_close (outPtr := outPtr) (euPtr := euPtr) (hesPtr := hesPtr)
      (cycPtr := cycPtr) (starsPtr := starsPtr) (facPtr := facPtr) (euWs := euWs)
      hHeCap hCycCap hFacCap hEuLen (fperm% hC1)
    exact hQ rc euWs ml hrc (vkSsi_sep_eq_to_pred hRm (fperm% hC2))
  have hBndV : 8 * (8 * nv) < 2 ^ 64 := by unfold vkSsiMaxVerts at *; omega
  have hNv64 : (BitVec.ofNat 64 nv).toNat = nv :=
    vkSsi_bv64_ofNat_toNat (by unfold vkSsiMaxVerts at *; omega)
  unfold Func.wp brep_vkssi_dcel_extract_cycles_body
  -- Loop 1: e = 0 .. n_he - 1: he_cyc[e] = n_he
  floop_inv
    (inv := fun (eBv, ()) ml =>
      eBv.toNat ≤ nheBv.toNat ∧
      (VkSsiDcelOpen outPtr euPtr hesPtr cycPtr starsPtr facPtr
        scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv heCap cycCap faceCap vCap hCap euWs ⋆
        Eq mR) ml)
    (μ := fun (eBv, ()) => nheBv.toNat - eBv.toNat)
  · fjump; exact ⟨Nat.zero_le _, fperm% [VkSsiDcelOpen] hmS⟩
  rename_i eBv mlE ihE heLe hInvE
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro heLt
    have he : eBv.toNat < nheBv.toNat := by
      simp only [CmpOp.evalBits, Arg.val] at heLt; exact vkSsi_ult_true heLt
    have heH : eBv.toNat < hCap := by omega
    have hE1 := vkSsi_bv64_add1_toNat (x := eBv) (by unfold vkAlgMaxCount at *; omega)
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 (vkSsi_dcel_open_loads hInvE).2.2.1
    apply vkSsi_wp_store_slot64_idx hcPtr heH hHCap (fperm% [VkSsiDcelOpen] hInvE); intro m1 h1
    apply vkSsi_wp_add64; apply vkSsi_wp_jump
    exact ihE (eBv + 1#64, ()) m1 (by dsimp only; omega)
      ⟨by dsimp only; omega, fperm% [VkSsiDcelOpen] h1⟩
  intro _
  have hLdE := vkSsi_dcel_open_loads hInvE
  have hEuArr : (array64 euPtr euWs ⋆ _) mlE := fperm% [VkSsiDcelOpen] hInvE
  have hLdNv : loadVal mlE i64 euPtr = some (BitVec.ofNat 64 nv) := by
    rw [← vkSsi_dcel_eu_get0 hEuLen hEu0]; exact (vkSsi_dcel_arr8_load_all hEuLen hEuArr).1
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdE.2.2.2.2.2.2.2.1
  apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdE.2.2.2.2.2.2.2.2.1
  apply vkSsi_wp_load64 hLdE.2.2.2.2.2.2.1; apply vkSsi_wp_load64 hLdNv
  -- Loop 2: start = 0 .. n_he - 1
  floop_inv
    (inv := fun (ncycBv, nccwBv, sumBv, stBv, ()) ml =>
      stBv.toNat ≤ nheBv.toNat ∧
      (VkSsiDcelOpen outPtr euPtr hesPtr cycPtr starsPtr facPtr
        scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv heCap cycCap faceCap vCap hCap euWs ⋆
        Eq mR) ml)
    (μ := fun (_, _, _, stBv, ()) => nheBv.toNat - stBv.toNat)
  · fjump; exact ⟨Nat.zero_le _, hInvE⟩
  rename_i mlS ihS hstLe hInvS
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hstLt
    have hst : stBv.toNat < nheBv.toNat := by
      simp only [CmpOp.evalBits, Arg.val] at hstLt; exact vkSsi_ult_true hstLt
    have hstH : stBv.toNat < hCap := by omega
    have hstHe : stBv.toNat < heCap := by omega
    have hSt1 := vkSsi_bv64_add1_toNat (x := stBv) (by unfold vkAlgMaxCount at *; omega)
    have hLdS := vkSsi_dcel_open_loads hInvS
    apply wp_join_group (ts := [i64, i64, i64])
      (P := fun _ ml =>
        (VkSsiDcelOpen outPtr euPtr hesPtr cycPtr starsPtr facPtr
          scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv heCap cycCap faceCap vCap hCap euWs ⋆
          Eq mR) ml)
    · rintro _ ⟨nc', nccw', sum', ⟨⟩⟩ ml' hInv'; apply vkSsi_wp_blk
      apply vkSsi_wp_add64; apply vkSsi_wp_jump
      exact ihS (nc', nccw', sum', stBv + 1#64, ()) ml' (by dsimp only; omega)
        ⟨by dsimp only; omega, hInv'⟩
    · intro Jst hJst
      apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdS.2.2.1
      apply vkSsi_wp_load_slot64_idx hcPtr hstH hHCap (fperm% [VkSsiDcelOpen] hInvS); intro _
      apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
      · intro _
        apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdS.2.2.2.2.2.2.2.2.2.2.2
        apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
        · intro _; apply vkSsi_wp_ret1; exact hFail 5#64 mlS (Or.inr (Or.inr (Or.inl rfl))) hInvS
        intro hncGe
        have hncLt : ncycBv.toNat < cycCap := by
          simp only [CmpOp.evalBits, Arg.val] at hncGe
          have := of_decide_eq_false hncGe
          rw [vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxCount at *; omega)] at this; omega
        apply vkSsi_wp_load_rec32_0 hesPtr hstHe hHeCap (fperm% [VkSsiDcelOpen] hInvS); intro vm0
        apply vkSsi_wp_zext32; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
        · intro _; apply vkSsi_wp_ret1; exact hFail 3#64 mlS (Or.inr (Or.inl rfl)) hInvS
        intro hvm0Ge
        have hvm0Lt : (BitVec.setWidth 64 vm0).toNat < nv := by
          simp only [CmpOp.evalBits, Arg.val] at hvm0Ge
          have := of_decide_eq_false hvm0Ge; rw [hNv64] at this; omega
        -- Inner cycle-walk loop: while (clen < n_he && done == 0)
        floop_inv
          (inv := fun (curBv, clBv, hcBv, vmBv, dnBv, ()) ml =>
            clBv.toNat ≤ nheBv.toNat ∧ vmBv.toNat < nv ∧
            (VkSsiDcelOpen outPtr euPtr hesPtr cycPtr starsPtr facPtr
              scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv heCap cycCap faceCap vCap hCap euWs ⋆
              Eq mR) ml)
          (μ := fun (_, clBv, _, _, dnBv, ()) =>
            (nheBv.toNat - clBv.toNat) + if dnBv = 0#64 then 1 else 0)
        · fjump; exact ⟨Nat.zero_le _, hvm0Lt, hInvS⟩
        rename_i mlW ihW hclLe hvmLt hInvW
        apply wp_join_group (ts := [])
          (P := fun () ml =>
            clBv.toNat ≤ nheBv.toNat ∧ vmBv.toNat < nv ∧
            (VkSsiDcelOpen outPtr euPtr hesPtr cycPtr starsPtr facPtr
              scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv heCap cycCap faceCap vCap hCap euWs ⋆
              Eq mR) ml)
        · rintro _ ⟨⟩ mlW' ⟨hclLe', hvmLt', hInvW'⟩; apply vkSsi_wp_blk
          apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
          · intro _; apply vkSsi_wp_ret1; exact hFail 3#64 mlW' (Or.inr (Or.inl rfl)) hInvW'
          intro _; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
          · intro _; apply vkSsi_wp_ret1; exact hFail 3#64 mlW' (Or.inr (Or.inl rfl)) hInvW'
          intro _
          apply wp_join_group (ts := []) (P := fun () ml => ml = mlW')
          · rintro _ ⟨⟩ mlW' rfl; apply vkSsi_wp_blk
            -- Call brep_vkssi_dcel_cycle_is_ccw
            apply wp_call_of_spec; apply hCcw
            dsimp only [vals, Arg.val, brepVkSsiDcelCycleIsCcwSpec]
            refine ⟨na, heCap, _, hnaLo, hnaHi, hnheEq, hHeLe, hHeCap,
              fperm% [VkSsiDcelOpen] hInvW', fun _ hF => vkSsi_dcel2_ro_lift (fperm% hF) hRoA,
              fun ccwRet hccwRet => ?_⟩
            apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
            · intro _; apply vkSsi_wp_ret1; exact hFail 3#64 mlW' (Or.inr (Or.inl rfl)) hInvW'
            intro _
            apply wp_join_group (ts := [i64, i64]) (P := fun _ ml => ml = mlW')
            · rintro _ ⟨nccw1, fidBv, ⟨⟩⟩ mlW' rfl; apply vkSsi_wp_blk
              -- Write 8 u32 fields of cycles[n_cyc]
              apply vkSsi_wp_addr_rec32_0 hncLt hCycCap; apply vkSsi_wp_trunc64
              apply vkSsi_wp_store_u32_at cycPtr (by omega) (fperm% [VkSsiDcelOpen] hInvW')
              intro m1 h1
              apply vkSsi_wp_addr_rec32_0 hncLt hCycCap; apply vkSsi_wp_trunc64
              apply vkSsi_wp_store_rec32_fld cycPtr (fld := 1) rfl (by decide) hncLt hCycCap h1
              intro m2 h2
              apply vkSsi_wp_addr_rec32_0 hncLt hCycCap; apply vkSsi_wp_trunc64
              apply vkSsi_wp_store_rec32_fld cycPtr (fld := 2) rfl (by decide) hncLt hCycCap h2
              intro m3 h3
              apply vkSsi_wp_addr_rec32_0 hncLt hCycCap; apply vkSsi_wp_trunc64
              apply vkSsi_wp_store_rec32_fld cycPtr (fld := 3) rfl (by decide) hncLt hCycCap h3
              intro m4 h4
              apply vkSsi_wp_addr_rec32_0 hncLt hCycCap; apply vkSsi_wp_trunc64
              apply vkSsi_wp_store_rec32_fld cycPtr (fld := 4) rfl (by decide) hncLt hCycCap h4
              intro m5 h5
              apply vkSsi_wp_addr_rec32_0 hncLt hCycCap
              apply wp_join_group (ts := [i32]) (P := fun _ ml => ml = m5)
              · rintro _ ⟨cfl32, ⟨⟩⟩ m5 rfl; apply vkSsi_wp_blk
                apply vkSsi_wp_store_rec32_fld cycPtr (fld := 5) rfl (by decide) hncLt hCycCap h5
                intro m6 h6
                apply vkSsi_wp_addr_rec32_0 hncLt hCycCap; apply vkSsi_wp_trunc64
                apply vkSsi_wp_store_rec32_fld cycPtr (fld := 6) rfl (by decide) hncLt hCycCap h6
                intro m7 h7
                have hvmV : vmBv.toNat < vCap := by omega
                have hLd7 := vkSsi_dcel_open_loads (fperm% [VkSsiDcelOpen] h7)
                apply vkSsi_wp_addr_rec32_0 hncLt hCycCap
                apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLd7.2.2.2.2.1
                apply vkSsi_wp_load_slot64_idx cmPtr hvmV hVCap (fperm% h7); intro _
                apply vkSsi_wp_trunc64
                apply vkSsi_wp_store_rec32_fld cycPtr (fld := 7) rfl (by decide) hncLt hCycCap h7
                intro m8 h8
                -- if (is_ccw == 1) { paint hes[cur].face_id & OUTER_CYCLE }
                apply wp_join_group (ts := [i64]) (P := fun _ ml =>
                  (VkSsiDcelOpen outPtr euPtr hesPtr cycPtr starsPtr facPtr
                    scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv heCap cycCap faceCap vCap hCap
                    euWs ⋆ Eq mR) ml)
                · rintro _ ⟨_, ⟨⟩⟩ m9 h9; apply vkSsi_wp_blk
                  apply vkSsi_wp_add64; apply vkSsi_wp_add64; apply vkSsi_wp_jump
                  exact hJst (_, _, _, ()) m9 h9
                · intro Jp hJp
                  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
                  · intro _
                    floop_inv
                      (inv := fun (c2Bv, s2Bv, ()) ml =>
                        s2Bv.toNat ≤ clBv.toNat ∧
                        (VkSsiDcelOpen outPtr euPtr hesPtr cycPtr starsPtr facPtr
                          scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv heCap cycCap faceCap vCap
                          hCap euWs ⋆ Eq mR) ml)
                      (μ := fun (_, s2Bv, ()) => clBv.toNat - s2Bv.toNat)
                    · fjump; exact ⟨Nat.zero_le _, fperm% [VkSsiDcelOpen] h8⟩
                    rename_i mlP ihP hs2Le hInvP
                    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
                    · intro hs2Lt
                      have hs2 : s2Bv.toNat < clBv.toNat := by
                        simp only [CmpOp.evalBits, Arg.val] at hs2Lt; exact vkSsi_ult_true hs2Lt
                      have hS2_1 := vkSsi_bv64_add1_toNat (x := s2Bv)
                        (by unfold vkAlgMaxCount at *; omega)
                      apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
                      · intro _; apply vkSsi_wp_ret1
                        exact hFail 3#64 mlP (Or.inr (Or.inl rfl)) hInvP
                      intro hc2Ge
                      have hc2He : c2Bv.toNat < heCap := by
                        simp only [CmpOp.evalBits, Arg.val] at hc2Ge
                        have := of_decide_eq_false hc2Ge; omega
                      apply vkSsi_wp_addr_rec32_0 hc2He hHeCap; apply vkSsi_wp_trunc64
                      apply vkSsi_wp_store_rec32_fld hesPtr (fld := 5) rfl (by decide) hc2He hHeCap
                        (fperm% [VkSsiDcelOpen] hInvP); intro mP1 hP1
                      apply vkSsi_wp_addr_rec32_0 hc2He hHeCap
                      apply vkSsi_wp_load_rec32 hesPtr (fld := 7) rfl (by decide) hc2He hHeCap hP1
                      intro _; apply vkSsi_wp_or32
                      apply vkSsi_wp_store_rec32_fld hesPtr (fld := 7) rfl (by decide) hc2He hHeCap
                        hP1; intro mP2 hP2
                      apply vkSsi_wp_load_rec32 hesPtr (fld := 3) rfl (by decide) hc2He hHeCap hP2
                      intro _; apply vkSsi_wp_zext32; apply vkSsi_wp_add64; apply vkSsi_wp_jump
                      exact ihP (_, s2Bv + 1#64, ()) mP2 (by dsimp only; omega)
                        ⟨by dsimp only; omega, fperm% [VkSsiDcelOpen] hP2⟩
                    · intro _; apply vkSsi_wp_jump; exact hJp _ mlP hInvP
                  · intro _; apply vkSsi_wp_jump; exact hJp _ m8 (fperm% [VkSsiDcelOpen] h8)
              · intro Jcf hJcf
                apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
                · intro _; apply vkSsi_wp_jump; exact hJcf _ m5 rfl
                · intro _; apply vkSsi_wp_jump; exact hJcf _ m5 rfl
            · intro Jf hJf
              apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
              · intro _; apply vkSsi_wp_add64; apply vkSsi_wp_jump; exact hJf _ mlW' rfl
              · intro _; apply vkSsi_wp_jump; exact hJf _ mlW' rfl
          · intro Jcl2 hJcl2
            apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
            · intro _
              apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
              · intro _; apply vkSsi_wp_ret1; exact hFail 3#64 mlW' (Or.inr (Or.inl rfl)) hInvW'
              · intro _; apply vkSsi_wp_jump; exact hJcl2 () mlW' rfl
            · intro _; apply vkSsi_wp_jump; exact hJcl2 () mlW' rfl
        · intro Jex hJex
          apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
          · intro hclLt
            have hcl : clBv.toNat < nheBv.toNat := by
              simp only [CmpOp.evalBits, Arg.val] at hclLt; exact vkSsi_ult_true hclLt
            have hCl1 := vkSsi_bv64_add1_toNat (x := clBv) (by unfold vkAlgMaxCount at *; omega)
            apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
            · intro hdn0
              have hdnEq : dnBv = 0#64 := by
                simp only [CmpOp.evalBits, Arg.val] at hdn0; exact of_decide_eq_true hdn0
              have hLdW := vkSsi_dcel_open_loads hInvW
              apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
              · intro _; apply vkSsi_wp_ret1; exact hFail 3#64 mlW (Or.inr (Or.inl rfl)) hInvW
              intro hcurGe
              have hcurH : curBv.toNat < hCap := by
                simp only [CmpOp.evalBits, Arg.val] at hcurGe
                have := of_decide_eq_false hcurGe; omega
              have hcurHe : curBv.toNat < heCap := by
                simp only [CmpOp.evalBits, Arg.val] at hcurGe
                have := of_decide_eq_false hcurGe; omega
              apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdW.2.2.1
              apply vkSsi_wp_load_slot64_idx hcPtr hcurH hHCap (fperm% [VkSsiDcelOpen] hInvW)
              intro _; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
              · intro _; apply vkSsi_wp_ret1; exact hFail 3#64 mlW (Or.inr (Or.inl rfl)) hInvW
              intro _
              apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdW.2.2.1
              apply vkSsi_wp_store_slot64_idx hcPtr hcurH hHCap (fperm% [VkSsiDcelOpen] hInvW)
              intro mW1 hW1
              apply wp_join_group (ts := [i64]) (P := fun _ ml => ml = mW1)
              · rintro _ ⟨hcBv', ⟨⟩⟩ mW1 rfl; apply vkSsi_wp_blk
                apply vkSsi_wp_load_rec32_0 hesPtr hcurHe hHeCap (fperm% hW1); intro vc32
                apply vkSsi_wp_zext32; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
                · intro _; apply vkSsi_wp_ret1
                  exact hFail 3#64 mW1 (Or.inr (Or.inl rfl)) (fperm% [VkSsiDcelOpen] hW1)
                intro hvcGe
                have hvcLt : (BitVec.setWidth 64 vc32).toNat < nv := by
                  simp only [CmpOp.evalBits, Arg.val] at hvcGe
                  have := of_decide_eq_false hvcGe; rw [hNv64] at this; omega
                apply wp_join_group (ts := [i64])
                  (P := fun (vm', ()) ml => ml = mW1 ∧ vm'.toNat < nv)
                · rintro _ ⟨vm', ⟨⟩⟩ mW1 ⟨rfl, hvm'Lt⟩; apply vkSsi_wp_blk
                  apply vkSsi_wp_load_rec32 hesPtr (fld := 3) rfl (by decide) hcurHe hHeCap
                    (fperm% hW1)
                  intro nxt32; apply vkSsi_wp_zext32; apply vkSsi_wp_add64
                  apply wp_join_group (ts := [i64]) (P := fun _ ml => ml = mW1)
                  · rintro _ ⟨dn', ⟨⟩⟩ mW1 rfl; apply vkSsi_wp_blk; apply vkSsi_wp_jump
                    exact ihW (_, clBv + 1#64, hcBv', vm', dn', ()) mW1
                      (by dsimp only; rw [hdnEq]; simp; split <;> omega)
                      ⟨by dsimp only; omega, hvm'Lt, fperm% [VkSsiDcelOpen] hW1⟩
                  · intro Jdn hJdn
                    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
                    · intro _; apply vkSsi_wp_jump; exact hJdn _ mW1 rfl
                    · intro _; apply vkSsi_wp_jump; exact hJdn _ mW1 rfl
                · intro Jvm hJvm
                  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
                  · intro _
                    have hEqW1 : (Eq mR ⋆ _) mW1 := fperm% hW1
                    apply vkSsi_wp_load_ro64 (recW := 8) (fld := 2) rfl rfl (by decide) hvcLt hBndV
                      hRoV hEqW1; intro _
                    apply vkSsi_wp_load_ro64 (recW := 8) (fld := 3) rfl rfl (by decide) hvcLt hBndV
                      hRoV hEqW1; intro _
                    apply vkSsi_wp_load_ro64 (recW := 8) (fld := 2) rfl rfl (by decide) hvmLt hBndV
                      hRoV hEqW1; intro _
                    apply vkSsi_wp_load_ro64 (recW := 8) (fld := 3) rfl rfl (by decide) hvmLt hBndV
                      hRoV hEqW1; intro _
                    apply wp_join_group (ts := [i64])
                      (P := fun (vm', ()) ml => ml = mW1 ∧ vm'.toNat < nv)
                    · rintro _ ⟨vm', ⟨⟩⟩ mW1 ⟨rfl, hvm'Lt⟩; apply vkSsi_wp_blk
                      apply vkSsi_wp_jump; exact hJvm (vm', ()) mW1 ⟨rfl, hvm'Lt⟩
                    · intro Jvm1 hJvm1
                      apply vkSsi_wp_call_rat_lt hRat; intro _
                      apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
                      · intro _; apply vkSsi_wp_jump; exact hJvm1 _ mW1 ⟨rfl, hvcLt⟩
                      intro _
                      apply wp_join_group (ts := [i64])
                        (P := fun (vm', ()) ml => ml = mW1 ∧ vm'.toNat < nv)
                      · rintro _ ⟨vm', ⟨⟩⟩ mW1 ⟨rfl, hvm'Lt⟩; apply vkSsi_wp_blk
                        apply vkSsi_wp_jump; exact hJvm1 (vm', ()) mW1 ⟨rfl, hvm'Lt⟩
                      · intro Jvm2 hJvm2
                        apply vkSsi_wp_mul64; apply vkSsi_wp_mul64; apply vkSsi_wp_cmp64
                        apply vkSsi_wp_jnz
                        · intro _
                          apply vkSsi_wp_load_ro64 (recW := 8) (fld := 4) rfl rfl (by decide) hvcLt
                            hBndV hRoV hEqW1; intro _
                          apply vkSsi_wp_load_ro64 (recW := 8) (fld := 5) rfl rfl (by decide) hvcLt
                            hBndV hRoV hEqW1; intro _
                          apply vkSsi_wp_load_ro64 (recW := 8) (fld := 4) rfl rfl (by decide) hvmLt
                            hBndV hRoV hEqW1; intro _
                          apply vkSsi_wp_load_ro64 (recW := 8) (fld := 5) rfl rfl (by decide) hvmLt
                            hBndV hRoV hEqW1; intro _
                          apply vkSsi_wp_call_rat_lt hRat; intro _
                          apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
                          · intro _; apply vkSsi_wp_jump; exact hJvm2 _ mW1 ⟨rfl, hvcLt⟩
                          · intro _; apply vkSsi_wp_jump; exact hJvm2 _ mW1 ⟨rfl, hvmLt⟩
                        · intro _; apply vkSsi_wp_jump; exact hJvm2 _ mW1 ⟨rfl, hvmLt⟩
                  · intro _; apply vkSsi_wp_jump; exact hJvm _ mW1 ⟨rfl, hvmLt⟩
              · intro Jhc hJhc
                apply vkSsi_wp_load_rec32 hesPtr (fld := 7) rfl (by decide) hcurHe hHeCap
                  (fperm% hW1)
                intro _; apply vkSsi_wp_and32; apply vkSsi_wp_cmp32; apply vkSsi_wp_jnz
                · intro _; apply vkSsi_wp_jump; exact hJhc _ mW1 rfl
                · intro _; apply vkSsi_wp_jump; exact hJhc _ mW1 rfl
            · intro _; apply vkSsi_wp_jump; exact hJex () mlW ⟨hclLe, hvmLt, hInvW⟩
          · intro _; apply vkSsi_wp_jump; exact hJex () mlW ⟨hclLe, hvmLt, hInvW⟩
      · intro _; apply vkSsi_wp_jump; exact hJst _ mlS hInvS
  -- Exit start loop: checks + store n_cycles and *out_n_ccw
  intro _
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro _; apply vkSsi_wp_ret1; exact hFail 3#64 mlS (Or.inr (Or.inl rfl)) hInvS
  intro _; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro _; apply vkSsi_wp_ret1; exact hFail 3#64 mlS (Or.inr (Or.inl rfl)) hInvS
  intro _
  apply vkSsi_wp_load64 (vkSsi_dcel_open_loads hInvS).2.2.2.2.2.2.1; apply vkSsi_wp_add64
  apply vkSsi_wp_store_arr_idx euPtr (i := 3) (off := 24#64) (by omega) (by decide)
    (fperm% [VkSsiDcelOpen] hInvS); intro m1 h1
  apply vkSsi_wp_store_arr_idx euPtr (i := 5) (off := 40#64) (by simp [hEuLen]) (by decide) h1
  intro m2 h2
  have hC1 := vkSsi_dcel_scrPtrs_close (scrPtr := scrPtr) (degPtr := degPtr) (offPtr := offPtr)
    (hcPtr := hcPtr) (ufPtr := ufPtr) (cmPtr := cmPtr) (surfBv := surfBv) hVCap hHCap (fperm% h2)
  have hC2 := vkSsi_dcel_outEU_close (outPtr := outPtr) (euPtr := euPtr) (hesPtr := hesPtr)
    (cycPtr := cycPtr) (starsPtr := starsPtr) (facPtr := facPtr) hHeCap hCycCap hFacCap
    (by simp [hEuLen]) (fperm% hC1)
  apply vkSsi_wp_ret1
  exact hQ 1#64 _ m2 (Or.inl rfl) (vkSsi_sep_eq_to_pred hRm (fperm% hC2))

/-! ## 3. `brep_vkssi_dcel_ray_climb_cw` WP Proof (fn 23a) -/

/-- 23a. [Tier 2] `brep_vkssi_dcel_ray_climb_cw` exact vertical-ray upward climb WP. -/
public theorem brep_vkssi_dcel_ray_climb_cw_wp (Γ : Env)
    (hRat : Γ.Has "brep_vkssi_rat_lt_i64" brepVkSsiRatLtI64Spec) :
    ∀ xs m Q X, brepVkSsiDcelRayClimbCwSpec xs m Q X →
      Func.wp Γ brep_vkssi_dcel_ray_climb_cw.body xs m Q X := by
  dsimp [brep_vkssi_dcel_ray_climb_cw]
  rintro ⟨aPtr, naBv, cBv, ncycBv, cycPtr, hcPtr, ⟨⟩⟩ m Q X
    ⟨cycCap, hCap, R, hnaLo, hnaHi, hncLe, hCycCap, h2naLe, hHCap, hm0, hRoR, hQ⟩
  obtain ⟨mA, mR, hu, hdj, hA, hRm⟩ := sep_iff.mp hm0
  have hmEq : (VkSsiU32Slots cycPtr (8 * cycCap) ⋆ VkSsiWordSlots hcPtr hCap ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mA, mR, hu, hdj, hA, rfl⟩ : ((_ ⋆ _) ⋆ Eq mR) m)
  have hRoA := hRoR mR hRm
  have hBndA : 8 * (16 * naBv.toNat) < 2 ^ 64 := by unfold vkSsiMaxArcs at *; omega
  have hEqM : (Eq mR ⋆ _) m := fperm% hmEq
  unfold Func.wp brep_vkssi_dcel_ray_climb_cw_body
  -- Loop 1: find seed_a
  floop_inv
    (inv := fun (saBv, aBv, ()) ml => ml = m ∧ saBv.toNat ≤ naBv.toNat ∧ aBv.toNat ≤ naBv.toNat)
    (μ := fun (saBv, aBv, ()) => (naBv.toNat - aBv.toNat) + if saBv = naBv then 1 else 0)
  · fjump; exact ⟨rfl, Nat.le_refl _, Nat.zero_le _⟩
  rename_i ih1 hsaLe haLe
  apply wp_join_group (ts := []) (P := fun () ml => ml = m ∧ saBv.toNat ≤ naBv.toNat)
  · rintro _ ⟨⟩ m ⟨rfl, hsaLe'⟩; apply vkSsi_wp_blk
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hQ _
    intro hsaNe
    have hsaLt : saBv.toNat < naBv.toNat := by
      simp only [CmpOp.evalBits, Arg.val] at hsaNe
      have hne := of_decide_eq_false hsaNe
      have : saBv.toNat ≠ naBv.toNat := fun heq => hne (BitVec.eq_of_toNat_eq heq)
      omega
    apply vkSsi_wp_load_ro64 (recW := 16) (fld := 1) rfl rfl (by decide) hsaLt hBndA hRoA hEqM
    intro _
    apply vkSsi_wp_load_ro64 (recW := 16) (fld := 13) rfl rfl (by decide) hsaLt hBndA hRoA hEqM
    intro _
    apply vkSsi_wp_load_ro64 (recW := 16) (fld := 14) rfl rfl (by decide) hsaLt hBndA hRoA hEqM
    intro _
    -- Loop 2: max/min v_mid on cycle c in slab (a, cur_a, cur_vn, cur_vd, min_a, min_vn, min_vd)
    floop_inv (inv := fun (aBv2, curA2, curVn, curVd, minA2, minVn, minVd, ()) ml =>
        ml = m ∧ aBv2.toNat ≤ naBv.toNat)
      (μ := fun (aBv2, _, _, _, _, _, _, ()) => naBv.toNat - aBv2.toNat)
    · fjump; exact ⟨rfl, Nat.zero_le _⟩
    rename_i ih2 haLe2
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro haLt
      have ha : aBv2.toNat < naBv.toNat := by
        simp only [CmpOp.evalBits, Arg.val] at haLt; exact vkSsi_ult_true haLt
      have hA1 := vkSsi_bv64_add1_toNat (x := aBv2) (by unfold vkSsiMaxArcs at *; omega)
      obtain ⟨hHf, hHb⟩ :=
        vkSsi_dcel_mul2_toNat (by unfold vkSsiMaxArcs at *; omega : aBv2.toNat < vkSsiMaxArcs)
      have hHfH : (aBv2 * (2 : BitVec 64)).toNat < hCap := by omega
      have hHbH : (aBv2 * (2 : BitVec 64) + (1 : BitVec 64)).toNat < hCap := by omega
      apply wp_join_group (ts := [i64, i64, i64, i64, i64, i64]) (P := fun _ ml => ml = m)
      · rintro _ ⟨ca', vn', vd', ma', mvn', mvd', ⟨⟩⟩ m rfl; apply vkSsi_wp_blk
        apply vkSsi_wp_add64; apply vkSsi_wp_jump
        exact ih2 (aBv2 + 1#64, ca', vn', vd', ma', mvn', mvd', ()) m
          (by dsimp only; omega) ⟨rfl, by dsimp only; omega⟩
      · intro J2 hJ2
        apply vkSsi_wp_load_ro64 (recW := 16) (fld := 1) rfl rfl (by decide) ha hBndA hRoA hEqM
        intro _; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
        · intro _
          apply vkSsi_wp_load_ro64 (recW := 16) (fld := 2) rfl rfl (by decide) ha hBndA hRoA hEqM
          intro _; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
          · intro _
            apply wp_join_group (ts := []) (P := fun () ml => ml = m)
            · rintro _ ⟨⟩ m rfl; apply vkSsi_wp_blk
              apply wp_join_group (ts := [i64, i64, i64]) (P := fun _ ml => ml = m)
              · rintro _ ⟨_, _, _, ⟨⟩⟩ m rfl; apply vkSsi_wp_blk
                apply wp_join_group (ts := [i64, i64, i64]) (P := fun _ ml => ml = m)
                · rintro _ ⟨_, _, _, ⟨⟩⟩ m rfl; apply vkSsi_wp_blk
                  apply vkSsi_wp_jump; exact hJ2 _ m rfl
                · intro J2c hJ2c
                  apply vkSsi_wp_load_ro64 (recW := 16) (fld := 13) rfl rfl (by decide) ha hBndA
                    hRoA hEqM; intro _
                  apply vkSsi_wp_load_ro64 (recW := 16) (fld := 14) rfl rfl (by decide) ha hBndA
                    hRoA hEqM; intro _
                  apply vkSsi_wp_call_rat_lt hRat; intro _; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
                  · intro _
                    apply vkSsi_wp_load_ro64 (recW := 16) (fld := 13) rfl rfl (by decide) ha hBndA
                      hRoA hEqM; intro _
                    apply vkSsi_wp_load_ro64 (recW := 16) (fld := 14) rfl rfl (by decide) ha hBndA
                      hRoA hEqM; intro _
                    apply vkSsi_wp_jump; exact hJ2c _ m rfl
                  · intro _; apply vkSsi_wp_jump; exact hJ2c _ m rfl
              · intro J2b hJ2b
                apply vkSsi_wp_load_ro64 (recW := 16) (fld := 13) rfl rfl (by decide) ha hBndA hRoA
                  hEqM; intro _
                apply vkSsi_wp_load_ro64 (recW := 16) (fld := 14) rfl rfl (by decide) ha hBndA hRoA
                  hEqM; intro _
                apply vkSsi_wp_call_rat_lt hRat; intro _; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
                · intro _
                  apply vkSsi_wp_load_ro64 (recW := 16) (fld := 13) rfl rfl (by decide) ha hBndA
                    hRoA hEqM; intro _
                  apply vkSsi_wp_load_ro64 (recW := 16) (fld := 14) rfl rfl (by decide) ha hBndA
                    hRoA hEqM; intro _
                  apply vkSsi_wp_jump; exact hJ2b _ m rfl
                · intro _; apply vkSsi_wp_jump; exact hJ2b _ m rfl
            · intro Jc hJc
              apply vkSsi_wp_mul64
              apply vkSsi_wp_load_slot64_idx hcPtr hHfH hHCap (fperm% hmEq); intro _
              apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
              · intro _; apply vkSsi_wp_jump; exact hJc () m rfl
              intro _; apply vkSsi_wp_mul64; apply vkSsi_wp_add64
              apply vkSsi_wp_load_slot64_idx hcPtr hHbH hHCap (fperm% hmEq); intro _
              apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
              · intro _; apply vkSsi_wp_jump; exact hJc () m rfl
              · intro _; apply vkSsi_wp_jump; exact hJ2 _ m rfl
          · intro _; apply vkSsi_wp_jump; exact hJ2 _ m rfl
        · intro _; apply vkSsi_wp_jump; exact hJ2 _ m rfl
    -- Exit loop 2 -> Loop 3: step = 0 .. n_arcs - 1 (a, cur_a, cur_vn, cur_vd, step)
    intro _
    floop_inv (inv := fun (aOut3, curA3, curVn3, curVd3, stBv, ()) ml =>
        ml = m ∧ stBv.toNat ≤ naBv.toNat)
      (μ := fun (_, _, _, _, stBv, ()) => naBv.toNat - stBv.toNat)
    · fjump; exact ⟨rfl, Nat.zero_le _⟩
    rename_i ih3 hstLe
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro hstLt
      have hst : stBv.toNat < naBv.toNat := by
        simp only [CmpOp.evalBits, Arg.val] at hstLt; exact vkSsi_ult_true hstLt
      have hSt1 := vkSsi_bv64_add1_toNat (x := stBv) (by unfold vkSsiMaxArcs at *; omega)
      -- Inner loop 3a: find best_a strictly above cur_v & reject equal-v_mid overlaps
      floop_inv (inv := fun (aBv3, baBv, ()) ml =>
          ml = m ∧ baBv.toNat ≤ naBv.toNat ∧ aBv3.toNat ≤ naBv.toNat)
        (μ := fun (aBv3, _, ()) => naBv.toNat - aBv3.toNat)
      · fjump; exact ⟨rfl, Nat.le_refl _, Nat.zero_le _⟩
      rename_i ih3a hbaLe haLe3
      apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
      · intro haLt
        have ha : aBv3.toNat < naBv.toNat := by
          simp only [CmpOp.evalBits, Arg.val] at haLt; exact vkSsi_ult_true haLt
        have hA1 := vkSsi_bv64_add1_toNat (x := aBv3) (by unfold vkSsiMaxArcs at *; omega)
        apply wp_join_group (ts := [i64]) (P := fun (ba', ()) ml => ml = m ∧ ba'.toNat ≤ naBv.toNat)
        · rintro _ ⟨ba', ⟨⟩⟩ m ⟨rfl, hba'Le⟩; apply vkSsi_wp_blk
          apply vkSsi_wp_add64; apply vkSsi_wp_jump
          exact ih3a (aBv3 + 1#64, ba', ()) m (by dsimp only; omega)
            ⟨rfl, hba'Le, by dsimp only; omega⟩
        · intro Jba hJba
          apply vkSsi_wp_load_ro64 (recW := 16) (fld := 1) rfl rfl (by decide) ha hBndA hRoA hEqM
          intro _; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
          · intro _
            apply vkSsi_wp_load_ro64 (recW := 16) (fld := 2) rfl rfl (by decide) ha hBndA hRoA hEqM
            intro _; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
            · intro _
              apply vkSsi_wp_load_ro64 (recW := 16) (fld := 13) rfl rfl (by decide) ha hBndA hRoA
                hEqM; intro _
              apply vkSsi_wp_load_ro64 (recW := 16) (fld := 14) rfl rfl (by decide) ha hBndA hRoA
                hEqM; intro _
              apply vkSsi_wp_call_rat_lt hRat; intro _
              apply wp_join_group (ts := [i64])
                (P := fun (ba', ()) ml => ml = m ∧ ba'.toNat ≤ naBv.toNat)
              · rintro _ ⟨ba', ⟨⟩⟩ m ⟨rfl, hba'Le⟩; apply vkSsi_wp_blk
                -- Equal-min_v guard: a != min_a && !lt(a, min) && !lt(min, a) -> ret sentinel
                apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
                · intro _
                  apply vkSsi_wp_load_ro64 (recW := 16) (fld := 13) rfl rfl (by decide) ha hBndA
                    hRoA hEqM; intro _
                  apply vkSsi_wp_load_ro64 (recW := 16) (fld := 14) rfl rfl (by decide) ha hBndA
                    hRoA hEqM; intro _
                  apply vkSsi_wp_call_rat_lt hRat; intro _
                  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
                  · intro _
                    apply vkSsi_wp_load_ro64 (recW := 16) (fld := 13) rfl rfl (by decide) ha
                      hBndA hRoA hEqM; intro _
                    apply vkSsi_wp_load_ro64 (recW := 16) (fld := 14) rfl rfl (by decide) ha
                      hBndA hRoA hEqM; intro _
                    apply vkSsi_wp_call_rat_lt hRat; intro _
                    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
                    · intro _; apply vkSsi_wp_ret1; exact hQ _
                    · intro _; apply vkSsi_wp_jump; exact hJba (ba', ()) m ⟨rfl, hba'Le⟩
                  · intro _; apply vkSsi_wp_jump; exact hJba (ba', ()) m ⟨rfl, hba'Le⟩
                · intro _; apply vkSsi_wp_jump; exact hJba (ba', ()) m ⟨rfl, hba'Le⟩
              · intro Jgt hJgt
                apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
                · intro _
                  apply wp_join_group (ts := [i64])
                    (P := fun (ba', ()) ml => ml = m ∧ ba'.toNat ≤ naBv.toNat)
                  · rintro _ ⟨ba', ⟨⟩⟩ m ⟨rfl, hba'Le⟩; apply vkSsi_wp_blk
                    apply vkSsi_wp_jump; exact hJgt (ba', ()) m ⟨rfl, hba'Le⟩
                  · intro Jset1 hJset1
                    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
                    · intro _; apply vkSsi_wp_jump
                      exact hJset1 (aBv3, ()) m ⟨rfl, Nat.le_of_lt ha⟩
                    intro hbaNe
                    have hbaLt : baBv.toNat < naBv.toNat := by
                      simp only [CmpOp.evalBits, Arg.val] at hbaNe
                      have hne := of_decide_eq_false hbaNe
                      have : baBv.toNat ≠ naBv.toNat := fun heq => hne (BitVec.eq_of_toNat_eq heq)
                      omega
                    apply wp_join_group (ts := [i64])
                      (P := fun (ba', ()) ml => ml = m ∧ ba'.toNat ≤ naBv.toNat)
                    · rintro _ ⟨ba', ⟨⟩⟩ m ⟨rfl, hba'Le⟩; apply vkSsi_wp_blk
                      apply vkSsi_wp_jump; exact hJset1 (ba', ()) m ⟨rfl, hba'Le⟩
                    · intro Jset2 hJset2
                      apply vkSsi_wp_load_ro64 (recW := 16) (fld := 13) rfl rfl (by decide) ha
                        hBndA hRoA hEqM; intro _
                      apply vkSsi_wp_load_ro64 (recW := 16) (fld := 14) rfl rfl (by decide) ha
                        hBndA hRoA hEqM; intro _
                      apply vkSsi_wp_load_ro64 (recW := 16) (fld := 13) rfl rfl (by decide) hbaLt
                        hBndA hRoA hEqM; intro _
                      apply vkSsi_wp_load_ro64 (recW := 16) (fld := 14) rfl rfl (by decide) hbaLt
                        hBndA hRoA hEqM; intro _
                      apply vkSsi_wp_call_rat_lt hRat; intro _
                      apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
                      · intro _; apply vkSsi_wp_jump
                        exact hJset2 (aBv3, ()) m ⟨rfl, Nat.le_of_lt ha⟩
                      intro _
                      apply vkSsi_wp_load_ro64 (recW := 16) (fld := 13) rfl rfl (by decide) hbaLt
                        hBndA hRoA hEqM; intro _
                      apply vkSsi_wp_load_ro64 (recW := 16) (fld := 14) rfl rfl (by decide) hbaLt
                        hBndA hRoA hEqM; intro _
                      apply vkSsi_wp_load_ro64 (recW := 16) (fld := 13) rfl rfl (by decide) ha
                        hBndA hRoA hEqM; intro _
                      apply vkSsi_wp_load_ro64 (recW := 16) (fld := 14) rfl rfl (by decide) ha
                        hBndA hRoA hEqM; intro _
                      apply vkSsi_wp_call_rat_lt hRat; intro _
                      apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
                      · intro _; apply vkSsi_wp_ret1; exact hQ _
                      · intro _; apply vkSsi_wp_jump; exact hJset2 (baBv, ()) m ⟨rfl, hbaLe⟩
                · intro _
                  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
                  · intro _
                    apply vkSsi_wp_load_ro64 (recW := 16) (fld := 13) rfl rfl (by decide) ha hBndA
                      hRoA hEqM; intro _
                    apply vkSsi_wp_load_ro64 (recW := 16) (fld := 14) rfl rfl (by decide) ha hBndA
                      hRoA hEqM; intro _
                    apply vkSsi_wp_call_rat_lt hRat; intro _
                    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
                    · intro _; apply vkSsi_wp_ret1; exact hQ _
                    · intro _; apply vkSsi_wp_jump; exact hJgt (baBv, ()) m ⟨rfl, hbaLe⟩
                  · intro _; apply vkSsi_wp_jump; exact hJgt (baBv, ()) m ⟨rfl, hbaLe⟩
            · intro _; apply vkSsi_wp_jump; exact hJba (baBv, ()) m ⟨rfl, hbaLe⟩
          · intro _; apply vkSsi_wp_jump; exact hJba (baBv, ()) m ⟨rfl, hbaLe⟩
      -- Exit loop 3a: check best_a and cycles[c_up]
      intro _
      apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hQ _
      intro hbaNe
      have hbaLt : baBv.toNat < naBv.toNat := by
        simp only [CmpOp.evalBits, Arg.val] at hbaNe
        have hne := of_decide_eq_false hbaNe
        have : baBv.toNat ≠ naBv.toNat := fun heq => hne (BitVec.eq_of_toNat_eq heq)
        omega
      obtain ⟨_, hBaHb⟩ :=
        vkSsi_dcel_mul2_toNat (by unfold vkSsiMaxArcs at *; omega : baBv.toNat < vkSsiMaxArcs)
      have hBaH : (baBv * (2 : BitVec 64) + (1 : BitVec 64)).toNat < hCap := by omega
      apply vkSsi_wp_mul64; apply vkSsi_wp_add64
      apply vkSsi_wp_load_slot64_idx hcPtr hBaH hHCap (fperm% hmEq); intro cupBv
      apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hQ _
      intro hcupGe
      have hcupLt : cupBv.toNat < cycCap := by
        simp only [CmpOp.evalBits, Arg.val] at hcupGe; have := of_decide_eq_false hcupGe; omega
      apply vkSsi_wp_load_rec32 cycPtr (fld := 3) rfl (by decide) hcupLt hCycCap (fperm% hmEq)
      intro _; apply vkSsi_wp_cmp32; apply vkSsi_wp_jnz
      · intro _
        apply vkSsi_wp_load_rec32_0 cycPtr hcupLt hCycCap (fperm% hmEq); intro _
        apply vkSsi_wp_zext32; apply vkSsi_wp_ret1; exact hQ _
      intro _
      apply vkSsi_wp_load_ro64 (recW := 16) (fld := 13) rfl rfl (by decide) hbaLt hBndA hRoA hEqM
      intro _
      apply vkSsi_wp_load_ro64 (recW := 16) (fld := 14) rfl rfl (by decide) hbaLt hBndA hRoA hEqM
      intro _
      -- Inner loop 3b: climb to top of c_up (a, cur_a, cur_vn, cur_vd)
      floop_inv (inv := fun (aBv4, curA4, vn4, vd4, ()) ml => ml = m ∧ aBv4.toNat ≤ naBv.toNat)
        (μ := fun (aBv4, _, _, _, ()) => naBv.toNat - aBv4.toNat)
      · fjump; exact ⟨rfl, Nat.zero_le _⟩
      rename_i ih3b haLe4
      apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
      · intro haLt
        have ha : aBv4.toNat < naBv.toNat := by
          simp only [CmpOp.evalBits, Arg.val] at haLt; exact vkSsi_ult_true haLt
        have hA1 := vkSsi_bv64_add1_toNat (x := aBv4) (by unfold vkSsiMaxArcs at *; omega)
        obtain ⟨hHf, hHb⟩ :=
          vkSsi_dcel_mul2_toNat (by unfold vkSsiMaxArcs at *; omega : aBv4.toNat < vkSsiMaxArcs)
        have hHfH : (aBv4 * (2 : BitVec 64)).toNat < hCap := by omega
        have hHbH : (aBv4 * (2 : BitVec 64) + (1 : BitVec 64)).toNat < hCap := by omega
        apply wp_join_group (ts := [i64, i64, i64]) (P := fun _ ml => ml = m)
        · rintro _ ⟨ca', vn', vd', ⟨⟩⟩ m rfl; apply vkSsi_wp_blk
          apply vkSsi_wp_add64; apply vkSsi_wp_jump
          exact ih3b (aBv4 + 1#64, ca', vn', vd', ()) m (by dsimp only; omega)
            ⟨rfl, by dsimp only; omega⟩
        · intro J4 hJ4
          apply vkSsi_wp_load_ro64 (recW := 16) (fld := 1) rfl rfl (by decide) ha hBndA hRoA hEqM
          intro _; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
          · intro _
            apply vkSsi_wp_load_ro64 (recW := 16) (fld := 2) rfl rfl (by decide) ha hBndA hRoA hEqM
            intro _; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
            · intro _
              apply wp_join_group (ts := []) (P := fun () ml => ml = m)
              · rintro _ ⟨⟩ m rfl; apply vkSsi_wp_blk
                apply wp_join_group (ts := [i64, i64, i64]) (P := fun _ ml => ml = m)
                · rintro _ ⟨_, _, _, ⟨⟩⟩ m rfl; apply vkSsi_wp_blk
                  apply vkSsi_wp_jump; exact hJ4 _ m rfl
                · intro J4b hJ4b
                  apply vkSsi_wp_load_ro64 (recW := 16) (fld := 13) rfl rfl (by decide) ha hBndA
                    hRoA hEqM; intro _
                  apply vkSsi_wp_load_ro64 (recW := 16) (fld := 14) rfl rfl (by decide) ha hBndA
                    hRoA hEqM; intro _
                  apply vkSsi_wp_call_rat_lt hRat; intro _
                  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
                  · intro _
                    apply vkSsi_wp_load_ro64 (recW := 16) (fld := 13) rfl rfl (by decide) ha hBndA
                      hRoA hEqM; intro _
                    apply vkSsi_wp_load_ro64 (recW := 16) (fld := 14) rfl rfl (by decide) ha hBndA
                      hRoA hEqM; intro _
                    apply vkSsi_wp_jump; exact hJ4b _ m rfl
                  · intro _; apply vkSsi_wp_jump; exact hJ4b _ m rfl
              · intro Jc hJc
                apply vkSsi_wp_mul64
                apply vkSsi_wp_load_slot64_idx hcPtr hHfH hHCap (fperm% hmEq); intro _
                apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
                · intro _; apply vkSsi_wp_jump; exact hJc () m rfl
                intro _; apply vkSsi_wp_mul64; apply vkSsi_wp_add64
                apply vkSsi_wp_load_slot64_idx hcPtr hHbH hHCap (fperm% hmEq); intro _
                apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
                · intro _; apply vkSsi_wp_jump; exact hJc () m rfl
                · intro _; apply vkSsi_wp_jump; exact hJ4 _ m rfl
            · intro _; apply vkSsi_wp_jump; exact hJ4 _ m rfl
          · intro _; apply vkSsi_wp_jump; exact hJ4 _ m rfl
      intro _; apply vkSsi_wp_add64; apply vkSsi_wp_jump
      exact ih3 (aBv4, curA4, vn4, vd4, stBv + 1#64, ()) m (by dsimp only; omega)
        ⟨rfl, by dsimp only; omega⟩
    intro _; apply vkSsi_wp_ret1; exact hQ _
  · intro J1ex hJ1ex
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro haLt
      have ha : aBv.toNat < naBv.toNat := by
        simp only [CmpOp.evalBits, Arg.val] at haLt; exact vkSsi_ult_true haLt
      have hA1 := vkSsi_bv64_add1_toNat (x := aBv) (by unfold vkSsiMaxArcs at *; omega)
      obtain ⟨hHf, hHb⟩ :=
        vkSsi_dcel_mul2_toNat (by unfold vkSsiMaxArcs at *; omega : aBv.toNat < vkSsiMaxArcs)
      have hHfH : (aBv * (2 : BitVec 64)).toNat < hCap := by omega
      have hHbH : (aBv * (2 : BitVec 64) + (1 : BitVec 64)).toNat < hCap := by omega
      apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
      · intro hsaEq
        have hsaE : saBv = naBv := by
          simp only [CmpOp.evalBits, Arg.val] at hsaEq; exact of_decide_eq_true hsaEq
        apply wp_join_group (ts := [i64]) (P := fun (sa', ()) ml => ml = m ∧ sa'.toNat ≤ naBv.toNat)
        · rintro _ ⟨sa', ⟨⟩⟩ m ⟨rfl, hsa'Le⟩; apply vkSsi_wp_blk
          apply vkSsi_wp_add64; apply vkSsi_wp_jump
          exact ih1 (sa', aBv + 1#64, ()) m (by dsimp only; rw [hsaE]; simp; split <;> omega)
            ⟨rfl, hsa'Le, by dsimp only; omega⟩
        · intro Jsd hJsd
          apply vkSsi_wp_load_ro64 (recW := 16) (fld := 1) rfl rfl (by decide) ha hBndA hRoA hEqM
          intro _
          apply vkSsi_wp_load_ro64 (recW := 16) (fld := 2) rfl rfl (by decide) ha hBndA hRoA hEqM
          intro _; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
          · intro _
            apply vkSsi_wp_mul64
            apply vkSsi_wp_load_slot64_idx hcPtr hHfH hHCap (fperm% hmEq); intro _
            apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
            · intro _; apply vkSsi_wp_jump; exact hJsd (aBv, ()) m ⟨rfl, Nat.le_of_lt ha⟩
            intro _; apply vkSsi_wp_mul64; apply vkSsi_wp_add64
            apply vkSsi_wp_load_slot64_idx hcPtr hHbH hHCap (fperm% hmEq); intro _
            apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
            · intro _; apply vkSsi_wp_jump; exact hJsd (aBv, ()) m ⟨rfl, Nat.le_of_lt ha⟩
            · intro _; apply vkSsi_wp_jump; exact hJsd (saBv, ()) m ⟨rfl, hsaLe⟩
          · intro _; apply vkSsi_wp_jump; exact hJsd (saBv, ()) m ⟨rfl, hsaLe⟩
      · intro _; apply vkSsi_wp_jump; exact hJ1ex () m ⟨rfl, hsaLe⟩
    · intro _; apply vkSsi_wp_jump; exact hJ1ex () m ⟨rfl, hsaLe⟩

/-! ## 4. `brep_vkssi_dcel_bind_holes` WP Proof (fn 23b, EXPORT) -/

/-- 23b. [Tier 2, EXPORT] `brep_vkssi_dcel_bind_holes` hole binding & Euler finalizer WP. -/
public theorem brep_vkssi_dcel_bind_holes_wp (Γ : Env)
    (hClimb : Γ.Has "brep_vkssi_dcel_ray_climb_cw" brepVkSsiDcelRayClimbCwSpec) :
    ∀ xs m Q X, brepVkSsiDcelBindHolesSpec xs m Q X →
      Func.wp Γ brep_vkssi_dcel_bind_holes.body xs m Q X := by
  dsimp [brep_vkssi_dcel_bind_holes]
  rintro ⟨aPtr, naBv, nheBv, nccwBv, outPtr, scrPtr, ⟨⟩⟩ m Q X
    (⟨hNull, hQ3⟩ | ⟨_, _, _, euPtr, hesPtr, cycPtr, starsPtr, facPtr,
      degPtr, offPtr, hcPtr, ufPtr, cmPtr, surfBv,
      heCap, cycCap, faceCap, vCap, hCap, euWs, R, _, _, _, _, _, hm0, hRoR, hQ⟩)
  · unfold Func.wp brep_vkssi_dcel_bind_holes_body
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hQ3
    intro h1; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hQ3
    intro h2; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hQ3
    intro h3; exfalso; simp only [CmpOp.evalBits, Arg.val] at h1 h2 h3
    rcases hNull with rfl | rfl | rfl <;>
      first | exact of_decide_eq_false h1 rfl | exact of_decide_eq_false h2 rfl
            | exact of_decide_eq_false h3 rfl
  · obtain ⟨mA, mR, hu, hdj, hA, hRm⟩ := sep_iff.mp hm0
    have hmEq : (VkSsiArrangeOutEUAt outPtr euPtr hesPtr cycPtr starsPtr facPtr
        heCap cycCap faceCap euWs ⋆
        (VkSsiArrangeScrPtrsAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆ Eq mR))
        m := fperm% (sep_iff.mpr ⟨mA, mR, hu, hdj, hA, rfl⟩ : ((_ ⋆ _) ⋆ Eq mR) m)
    obtain ⟨hHeCap, hCycCap, hFacCap, hEuLen, hmO⟩ := vkSsi_dcel_outEU_open hmEq
    obtain ⟨hVCap, hHCap, hmS⟩ := vkSsi_dcel_scrPtrs_open
      (fperm% hmO : (VkSsiArrangeScrPtrsAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap
        hCap ⋆ _) m)
    have hOpen0 : (VkSsiDcelOpen outPtr euPtr hesPtr cycPtr starsPtr facPtr
        scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv heCap cycCap faceCap vCap hCap euWs ⋆
        Eq mR) m := fperm% [VkSsiDcelOpen] hmS
    have hFail : ∀ rc ml, vkSsiStatusOk rc →
        (VkSsiDcelOpen outPtr euPtr hesPtr cycPtr starsPtr facPtr
          scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv heCap cycCap faceCap vCap hCap euWs ⋆
          Eq mR) ml → Q (rc, ()) ml := by
      intro rc ml hrc hI
      have hC1 := vkSsi_dcel_scrPtrs_close (scrPtr := scrPtr) (degPtr := degPtr) (offPtr := offPtr)
        (hcPtr := hcPtr) (ufPtr := ufPtr) (cmPtr := cmPtr) (surfBv := surfBv) hVCap hHCap
        (fperm% [VkSsiDcelOpen] hI)
      have hC2 := vkSsi_dcel_outEU_close (outPtr := outPtr) (euPtr := euPtr) (hesPtr := hesPtr)
        (cycPtr := cycPtr) (starsPtr := starsPtr) (facPtr := facPtr) (euWs := euWs)
        hHeCap hCycCap hFacCap hEuLen (fperm% hC1)
      exact hQ rc euWs ml hrc (vkSsi_sep_eq_to_pred hRm (fperm% hC2))
    have hLd0 := vkSsi_dcel_open_loads hOpen0
    have hOArr : (array64 outPtr [euPtr, hesPtr, cycPtr, starsPtr, facPtr,
        BitVec.ofNat 64 heCap, BitVec.ofNat 64 cycCap, BitVec.ofNat 64 faceCap] ⋆ _) m :=
      fperm% [VkSsiDcelOpen] hOpen0
    have hSArr : (array64 scrPtr [degPtr, offPtr, hcPtr, ufPtr, cmPtr,
        BitVec.ofNat 64 vCap, BitVec.ofNat 64 hCap, surfBv] ⋆ _) m :=
      fperm% [VkSsiDcelOpen] hOpen0
    have hEuLoads := vkSsi_dcel_arr8_load_all hEuLen
      (fperm% [VkSsiDcelOpen] hOpen0 : (array64 euPtr euWs ⋆ _) m)
    have hFail30 : Q (3#64, ()) m := hFail 3#64 m (Or.inr (Or.inl rfl)) hOpen0
    have hFail50 : Q (5#64, ()) m := hFail 5#64 m (Or.inr (Or.inr (Or.inl rfl))) hOpen0
    unfold Func.wp brep_vkssi_dcel_bind_holes_body
    -- 8 null checks + 3 bounds checks
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail30
    intro _; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail30
    intro _; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail30
    intro _; apply vkSsi_wp_load64 hLd0.2.2.2.2.2.2.1
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail30
    intro _; apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLd0.2.2.2.2.2.2.2.1
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail30
    intro _; apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLd0.2.2.2.2.2.2.2.2.1
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail30
    intro _; apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLd0.2.2.2.2.2.2.2.2.2.2.1
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail30
    intro _; apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLd0.2.2.1
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail30
    intro _; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail30
    intro hna0
    have hnaPos : 1 ≤ naBv.toNat := by
      simp only [CmpOp.evalBits, Arg.val] at hna0
      have hne := of_decide_eq_false hna0
      cases h : naBv.toNat with
      | zero => exact absurd (BitVec.eq_of_toNat_eq h) hne
      | succ _ => omega
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail30
    intro hnaMax
    have hnaHi : naBv.toNat ≤ vkSsiMaxArcs := by
      simp only [CmpOp.evalBits, Arg.val] at hnaMax
      have h := vkSsi_ugt_false hnaMax; rw [show (8192 : BitVec 64).toNat = 8192 from rfl] at h
      exact h
    have hRoA := hRoR mR hRm hnaHi
    apply vkSsi_wp_mul64; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro _; apply vkSsi_wp_ret1; exact hFail30
    intro hnheNe
    have hnheEq : nheBv.toNat = 2 * naBv.toNat := by
      simp only [CmpOp.evalBits, Arg.val] at hnheNe
      have h := congrArg BitVec.toNat (Classical.byContradiction (of_decide_eq_false hnheNe))
      rw [BitVec.toNat_mul, show (2 : BitVec 64).toNat = 2 from rfl,
        Nat.mod_eq_of_lt (by unfold vkSsiMaxArcs at *; omega)] at h; omega
    -- Load n_cyc, n_verts, n_comp from out->eu
    apply vkSsi_wp_load64 hLd0.2.2.2.2.2.2.1; apply vkSsi_wp_add64
    apply vkSsi_wp_load64 hEuLoads.2.1
    apply vkSsi_wp_load64 hLd0.2.2.2.2.2.2.1; apply vkSsi_wp_load64 hEuLoads.1
    apply vkSsi_wp_load64 hLd0.2.2.2.2.2.2.1; apply vkSsi_wp_add64
    apply vkSsi_wp_load64 hEuLoads.2.2.1
    -- 4 capacity checks
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 (vkSsi_dcel_arr8_load (i := 5) (by simp) hOArr)
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail50
    intro hheCapOk
    have hHeLe : nheBv.toNat ≤ heCap := by
      simp only [CmpOp.evalBits, Arg.val] at hheCapOk
      have h := vkSsi_ugt_false hheCapOk
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h
      rwa [vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxCount at *; omega)] at h
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 (vkSsi_dcel_arr8_load (i := 6) (by simp) hSArr)
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail50
    intro hhCapOk
    have hHLe : nheBv.toNat ≤ hCap := by
      simp only [CmpOp.evalBits, Arg.val] at hhCapOk
      have h := vkSsi_ugt_false hhCapOk
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h
      rwa [vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxCount at *; omega)] at h
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 (vkSsi_dcel_arr8_load (i := 6) (by simp) hOArr)
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail50
    intro hcycCapOk
    have hCycLe : (euWs[3]'(by omega)).toNat ≤ cycCap := by
      simp only [CmpOp.evalBits, Arg.val] at hcycCapOk
      have h := vkSsi_ugt_false hcycCapOk
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h
      rwa [vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxCount at *; omega)] at h
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 (vkSsi_dcel_arr8_load (i := 7) (by simp) hOArr)
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail50
    intro hfacCapOk
    have hFacLe : nccwBv.toNat + 1 ≤ faceCap := by
      simp only [CmpOp.evalBits, Arg.val] at hfacCapOk
      have := of_decide_eq_false hfacCapOk
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at this
      rw [vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxCount at *; omega)] at this; omega
    have hNfac : (nccwBv + (1 : BitVec 64)).toNat = nccwBv.toNat + 1 :=
      vkSsi_bv64_add1_toNat (x := nccwBv) (by unfold vkAlgMaxCount at *; omega)
    apply vkSsi_wp_add64
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLd0.2.2.2.2.2.2.2.1
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLd0.2.2.2.2.2.2.2.2.1
    -- Loop 1: c = 0 .. n_cyc - 1
    floop_inv
      (inv := fun (ncwBv, nunbBv, cBv, ()) ml =>
        cBv.toNat ≤ (euWs[3]'(by omega)).toNat ∧
        (VkSsiDcelOpen outPtr euPtr hesPtr cycPtr starsPtr facPtr
          scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv heCap cycCap faceCap vCap hCap euWs ⋆
          Eq mR) ml)
      (μ := fun (_, _, cBv, ()) => (euWs[3]'(by omega)).toNat - cBv.toNat)
    · fjump; exact ⟨Nat.zero_le _, hOpen0⟩
    rename_i mlC ihC hcLe hInvC
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro hcLt
      have hc : cBv.toNat < (euWs[3]'(by omega)).toNat := by
        simp only [CmpOp.evalBits, Arg.val] at hcLt; exact vkSsi_ult_true hcLt
      have hcCap : cBv.toNat < cycCap := by omega
      have hC1 := vkSsi_bv64_add1_toNat (x := cBv) (by unfold vkAlgMaxCount at *; omega)
      apply wp_join_group (ts := [i64, i64])
        (P := fun _ ml =>
          (VkSsiDcelOpen outPtr euPtr hesPtr cycPtr starsPtr facPtr
            scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv heCap cycCap faceCap vCap hCap euWs ⋆
            Eq mR) ml)
      · rintro _ ⟨ncw', nunb', ⟨⟩⟩ ml' hInv'; apply vkSsi_wp_blk
        apply vkSsi_wp_add64; apply vkSsi_wp_jump
        exact ihC (ncw', nunb', cBv + 1#64, ()) ml' (by dsimp only; omega)
          ⟨by dsimp only; omega, hInv'⟩
      · intro Jc hJc
        apply vkSsi_wp_load_rec32 cycPtr (fld := 3) rfl (by decide) hcCap hCycCap
          (fperm% [VkSsiDcelOpen] hInvC); intro _
        apply vkSsi_wp_cmp32; apply vkSsi_wp_jnz
        · intro _
          apply vkSsi_wp_add64
          apply vkSsi_wp_add64; apply vkSsi_wp_load64 (vkSsi_dcel_open_loads hInvC).2.2.1
          -- Call brep_vkssi_dcel_ray_climb_cw
          apply wp_call_of_spec; apply hClimb
          dsimp only [vals, Arg.val, brepVkSsiDcelRayClimbCwSpec]
          refine ⟨cycCap, hCap, _, hnaPos, hnaHi, hCycLe, hCycCap, by omega, hHCap,
            fperm% [VkSsiDcelOpen] hInvC, fun _ hF => vkSsi_dcel2_ro_lift (fperm% hF) hRoA,
            fun bfid => ?_⟩
          apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
          · intro _; apply vkSsi_wp_ret1; exact hFail 3#64 mlC (Or.inr (Or.inl rfl)) hInvC
          intro _
          apply wp_join_group (ts := [i64]) (P := fun _ ml =>
            (VkSsiDcelOpen outPtr euPtr hesPtr cycPtr starsPtr facPtr
              scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv heCap cycCap faceCap vCap hCap euWs ⋆
              Eq mR) ml)
          · rintro _ ⟨nunb1, ⟨⟩⟩ mC1 hInvC1; apply vkSsi_wp_blk
            apply vkSsi_wp_load_rec32 cycPtr (fld := 1) rfl (by decide) hcCap hCycCap
              (fperm% [VkSsiDcelOpen] hInvC1); intro _; apply vkSsi_wp_zext32
            apply vkSsi_wp_load_rec32 cycPtr (fld := 2) rfl (by decide) hcCap hCycCap
              (fperm% [VkSsiDcelOpen] hInvC1); intro clen32; apply vkSsi_wp_zext32
            apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
            · intro _; apply vkSsi_wp_ret1; exact hFail 3#64 mC1 (Or.inr (Or.inl rfl)) hInvC1
            intro hclHi
            have hclLe : (BitVec.setWidth 64 clen32).toNat ≤ nheBv.toNat := by
              simp only [CmpOp.evalBits, Arg.val] at hclHi; exact vkSsi_ugt_false hclHi
            floop_inv
              (inv := fun (curBv, s2Bv, ()) ml =>
                s2Bv.toNat ≤ (BitVec.setWidth 64 clen32).toNat ∧
                (VkSsiDcelOpen outPtr euPtr hesPtr cycPtr starsPtr facPtr
                  scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv heCap cycCap faceCap vCap hCap
                  euWs ⋆ Eq mR) ml)
              (μ := fun (_, s2Bv, ()) => (BitVec.setWidth 64 clen32).toNat - s2Bv.toNat)
            · fjump; exact ⟨Nat.zero_le _, hInvC1⟩
            rename_i mlP ihP hs2Le hInvP
            apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
            · intro hs2Lt
              have hs2 : s2Bv.toNat < (BitVec.setWidth 64 clen32).toNat := by
                simp only [CmpOp.evalBits, Arg.val] at hs2Lt; exact vkSsi_ult_true hs2Lt
              have hS2_1 := vkSsi_bv64_add1_toNat (x := s2Bv)
                (by unfold vkAlgMaxCount at *; omega)
              apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
              · intro _; apply vkSsi_wp_ret1; exact hFail 3#64 mlP (Or.inr (Or.inl rfl)) hInvP
              intro hcurGe
              have hcurHe : curBv.toNat < heCap := by
                simp only [CmpOp.evalBits, Arg.val] at hcurGe
                have := of_decide_eq_false hcurGe; omega
              apply vkSsi_wp_addr_rec32_0 hcurHe hHeCap
              apply vkSsi_wp_load_rec32_0 cycPtr hcCap hCycCap (fperm% [VkSsiDcelOpen] hInvP)
              intro _
              apply vkSsi_wp_store_rec32_fld hesPtr (fld := 5) rfl (by decide) hcurHe hHeCap
                (fperm% [VkSsiDcelOpen] hInvP); intro mP1 hP1
              apply vkSsi_wp_load_rec32 hesPtr (fld := 3) rfl (by decide) hcurHe hHeCap hP1
              intro _; apply vkSsi_wp_zext32; apply vkSsi_wp_add64; apply vkSsi_wp_jump
              exact ihP (_, s2Bv + 1#64, ()) mP1 (by dsimp only; omega)
                ⟨by dsimp only; omega, fperm% [VkSsiDcelOpen] hP1⟩
            · intro _; apply vkSsi_wp_jump; exact hJc (_, nunb1, ()) mlP hInvP
          · intro Jbf hJbf
            apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
            · intro _
              apply vkSsi_wp_addr_rec32_0 hcCap hCycCap
              apply vkSsi_wp_store_u32_at cycPtr (by omega) (fperm% [VkSsiDcelOpen] hInvC)
              intro m1 h1
              apply vkSsi_wp_store_rec32 cycPtr (fld := 4) rfl (by decide) hcCap hCycCap h1
              intro m2 h2
              apply vkSsi_wp_addr_rec32_0 hcCap hCycCap
              apply vkSsi_wp_load_rec32 cycPtr (fld := 5) rfl (by decide) hcCap hCycCap h2
              intro _; apply vkSsi_wp_or32
              apply vkSsi_wp_store_rec32_fld cycPtr (fld := 5) rfl (by decide) hcCap hCycCap h2
              intro m3 h3; apply vkSsi_wp_add64; apply vkSsi_wp_jump
              exact hJbf _ m3 (fperm% [VkSsiDcelOpen] h3)
            · intro _
              apply vkSsi_wp_load_rec32 cycPtr (fld := 1) rfl (by decide) hcCap hCycCap
                (fperm% [VkSsiDcelOpen] hInvC); intro rep32; apply vkSsi_wp_zext32
              apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
              · intro _; apply vkSsi_wp_ret1; exact hFail 3#64 mlC (Or.inr (Or.inl rfl)) hInvC
              intro hrepGe
              have hrepHe : (BitVec.setWidth 64 rep32).toNat < heCap := by
                simp only [CmpOp.evalBits, Arg.val] at hrepGe
                have := of_decide_eq_false hrepGe; omega
              apply vkSsi_wp_load_rec32 hesPtr (fld := 2) rfl (by decide) hrepHe hHeCap
                (fperm% [VkSsiDcelOpen] hInvC); intro tw32; apply vkSsi_wp_zext32
              apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
              · intro _; apply vkSsi_wp_ret1; exact hFail 3#64 mlC (Or.inr (Or.inl rfl)) hInvC
              intro htwGe
              have htwHe : (BitVec.setWidth 64 tw32).toNat < heCap := by
                simp only [CmpOp.evalBits, Arg.val] at htwGe
                have := of_decide_eq_false htwGe; omega
              apply vkSsi_wp_load_rec32 hesPtr (fld := 5) rfl (by decide) htwHe hHeCap
                (fperm% [VkSsiDcelOpen] hInvC); intro _; apply vkSsi_wp_zext32
              apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
              · intro _; apply vkSsi_wp_ret1; exact hFail 3#64 mlC (Or.inr (Or.inl rfl)) hInvC
              intro _; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
              · intro _; apply vkSsi_wp_ret1; exact hFail 3#64 mlC (Or.inr (Or.inl rfl)) hInvC
              intro _; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
              · intro _; apply vkSsi_wp_ret1; exact hFail 3#64 mlC (Or.inr (Or.inl rfl)) hInvC
              intro _
              apply vkSsi_wp_addr_rec32_0 hcCap hCycCap; apply vkSsi_wp_trunc64
              apply vkSsi_wp_store_u32_at cycPtr (by omega) (fperm% [VkSsiDcelOpen] hInvC)
              intro m1 h1
              apply vkSsi_wp_addr_rec32_0 hcCap hCycCap; apply vkSsi_wp_trunc64
              apply vkSsi_wp_store_rec32_fld cycPtr (fld := 4) rfl (by decide) hcCap hCycCap h1
              intro m2 h2; apply vkSsi_wp_jump; exact hJbf _ m2 (fperm% [VkSsiDcelOpen] h2)
        · intro _; apply vkSsi_wp_jump; exact hJc _ mlC hInvC
    -- Exit cycle loop: Euler checks + store n_faces + write faces[0..n_faces-1]
    intro _
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro _; apply vkSsi_wp_ret1; exact hFail 3#64 mlC (Or.inr (Or.inl rfl)) hInvC
    intro _; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro _; apply vkSsi_wp_ret1; exact hFail 3#64 mlC (Or.inr (Or.inl rfl)) hInvC
    intro _; apply vkSsi_wp_add64; apply vkSsi_wp_add64; apply vkSsi_wp_add64
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro _; apply vkSsi_wp_ret1; exact hFail 3#64 mlC (Or.inr (Or.inl rfl)) hInvC
    intro _; apply vkSsi_wp_sub64; apply vkSsi_wp_add64; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro _; apply vkSsi_wp_ret1; exact hFail 3#64 mlC (Or.inr (Or.inl rfl)) hInvC
    intro _
    have hLdC := vkSsi_dcel_open_loads hInvC
    apply vkSsi_wp_load64 hLdC.2.2.2.2.2.2.1; apply vkSsi_wp_add64
    apply vkSsi_wp_store_arr_idx euPtr (i := 2) (off := 16#64) (by omega) (by decide)
      (fperm% [VkSsiDcelOpen] hInvC); intro mF0 hF0
    dsimp only [Arg.val] at hF0
    have hLdF0 := vkSsi_dcel_open_loads (fperm% [VkSsiDcelOpen] hF0)
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdF0.2.2.2.2.2.2.2.2.2.2.1
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdF0.2.2.2.2.2.1; apply vkSsi_wp_trunc64
    floop_inv
      (inv := fun (fBv, ()) ml =>
        fBv.toNat ≤ nccwBv.toNat + 1 ∧
        (VkSsiDcelOpen outPtr euPtr hesPtr cycPtr starsPtr facPtr
          scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv heCap cycCap faceCap vCap hCap
          (euWs.set 2 (nccwBv + (1 : BitVec 64))) ⋆ Eq mR) ml)
      (μ := fun (fBv, ()) => (nccwBv.toNat + 1) - fBv.toNat)
    · fjump; exact ⟨Nat.zero_le _, fperm% [VkSsiDcelOpen] hF0⟩
    rename_i mlF ihF hfLe hInvF
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro hfLt
      have hf : fBv.toNat < nccwBv.toNat + 1 := by
        simp only [CmpOp.evalBits, Arg.val] at hfLt
        have h := vkSsi_ult_true hfLt; rwa [hNfac] at h
      have hfCap : fBv.toNat < faceCap := by omega
      have hF1 := vkSsi_bv64_add1_toNat (x := fBv) (by unfold vkAlgMaxCount at *; omega)
      apply vkSsi_wp_addr_rec32_0 hfCap hFacCap; apply vkSsi_wp_trunc64
      apply vkSsi_wp_store_u32_at facPtr (by omega) (fperm% [VkSsiDcelOpen] hInvF); intro m1 h1
      apply vkSsi_wp_addr_rec32_0 hfCap hFacCap
      apply wp_join_group (ts := [i32]) (P := fun _ ml => ml = m1)
      · rintro _ ⟨_, ⟨⟩⟩ m1 rfl; apply vkSsi_wp_blk
        apply vkSsi_wp_store_rec32_fld facPtr (fld := 1) rfl (by decide) hfCap hFacCap h1
        intro m2 h2
        apply vkSsi_wp_store_rec32 facPtr (fld := 2) rfl (by decide) hfCap hFacCap h2; intro m3 h3
        apply vkSsi_wp_addr_rec32_0 hfCap hFacCap
        apply wp_join_group (ts := [i32]) (P := fun _ ml => ml = m3)
        · rintro _ ⟨_, ⟨⟩⟩ m3 rfl; apply vkSsi_wp_blk
          apply vkSsi_wp_store_rec32_fld facPtr (fld := 3) rfl (by decide) hfCap hFacCap h3
          intro m4 h4
          apply vkSsi_wp_addr_rec32_0 hfCap hFacCap; apply vkSsi_wp_trunc64
          apply vkSsi_wp_store_rec32_fld facPtr (fld := 4) rfl (by decide) hfCap hFacCap h4
          intro m5 h5
          apply vkSsi_wp_addr_rec32_0 hfCap hFacCap
          apply wp_join_group (ts := [i32]) (P := fun _ ml => ml = m5)
          · rintro _ ⟨_, ⟨⟩⟩ m5 rfl; apply vkSsi_wp_blk
            apply vkSsi_wp_store_rec32_fld facPtr (fld := 5) rfl (by decide) hfCap hFacCap h5
            intro m6 h6
            apply vkSsi_wp_store_rec32 facPtr (fld := 6) rfl (by decide) hfCap hFacCap h6
            intro m7 h7
            apply vkSsi_wp_store_rec32 facPtr (fld := 7) rfl (by decide) hfCap hFacCap h7
            intro m8 h8
            apply vkSsi_wp_add64; apply vkSsi_wp_jump
            exact ihF (fBv + 1#64, ()) m8 (by dsimp only; omega)
              ⟨by dsimp only; omega, fperm% [VkSsiDcelOpen] h8⟩
          · intro J5 hJ5; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
            · intro _; apply vkSsi_wp_jump; exact hJ5 _ m5 rfl
            · intro _; apply vkSsi_wp_jump; exact hJ5 _ m5 rfl
        · intro J3 hJ3; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
          · intro _; apply vkSsi_wp_jump; exact hJ3 _ m3 rfl
          · intro _; apply vkSsi_wp_jump; exact hJ3 _ m3 rfl
      · intro J1 hJ1; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
        · intro _; apply vkSsi_wp_jump; exact hJ1 _ m1 rfl
        · intro _; apply vkSsi_wp_jump; exact hJ1 _ m1 rfl
    intro _
    have hC1 := vkSsi_dcel_scrPtrs_close (scrPtr := scrPtr) (degPtr := degPtr) (offPtr := offPtr)
      (hcPtr := hcPtr) (ufPtr := ufPtr) (cmPtr := cmPtr) (surfBv := surfBv) hVCap hHCap
      (fperm% [VkSsiDcelOpen] hInvF)
    have hC2 := vkSsi_dcel_outEU_close (outPtr := outPtr) (euPtr := euPtr) (hesPtr := hesPtr)
      (cycPtr := cycPtr) (starsPtr := starsPtr) (facPtr := facPtr) hHeCap hCycCap hFacCap
      (by simp [hEuLen]) (fperm% hC1)
    apply vkSsi_wp_ret1
    exact hQ 1#64 _ mlF (Or.inl rfl) (vkSsi_sep_eq_to_pred hRm (fperm% hC2))

/-! ## 5. `brep_vkssi_arrange_uv_dcel` WP Proof (fn 24, EXPORT) -/

/-- 24. [Tier 2, EXPORT] `brep_vkssi_arrange_uv_dcel` top-level 2D algebraic DCEL producer WP. -/
public theorem brep_vkssi_arrange_uv_dcel_wp (Γ : Env)
    (hBuild : Γ.Has "brep_vkssi_dcel_build_twins_stars" brepVkSsiDcelBuildTwinsStarsSpec)
    (hSort : Γ.Has "brep_vkssi_dcel_sort_wire_stars" brepVkSsiDcelSortWireStarsSpec)
    (hExt : Γ.Has "brep_vkssi_dcel_extract_cycles" brepVkSsiDcelExtractCyclesSpec)
    (hBind : Γ.Has "brep_vkssi_dcel_bind_holes" brepVkSsiDcelBindHolesSpec) :
    ∀ xs m Q X, brepVkSsiArrangeUvDcelSpec xs m Q X →
      Func.wp Γ brep_vkssi_arrange_uv_dcel.body xs m Q X := by
  dsimp [brep_vkssi_arrange_uv_dcel]
  rintro ⟨vPtr, nvBv, aPtr, naBv, outPtr, scrPtr, ⟨⟩⟩ m Q X
    (⟨hNull, hQ3⟩ | ⟨hvNe, haNe, houtNe, hscrNe, euPtr, hesPtr, cycPtr, starsPtr, facPtr,
      degPtr, offPtr, hcPtr, ufPtr, cmPtr, surfBv, heCap, cycCap, faceCap, vCap, hCap, euWs, R,
      heuNe, hhesNe, hcycNe, hstNe, hfacNe, hdegNe, hoffNe, hhcNe, hufNe, hcmNe, hm0, hRoR, hQ⟩)
  · unfold Func.wp brep_vkssi_arrange_uv_dcel_body
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hQ3
    intro h1; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hQ3
    intro h2; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hQ3
    intro h3; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hQ3
    intro h4; exfalso; simp only [CmpOp.evalBits, Arg.val] at h1 h2 h3 h4
    rcases hNull with rfl | rfl | rfl | rfl <;>
      first | exact of_decide_eq_false h1 rfl | exact of_decide_eq_false h2 rfl
            | exact of_decide_eq_false h3 rfl | exact of_decide_eq_false h4 rfl
  · obtain ⟨mA, mR, hu, hdj, hA, hRm⟩ := sep_iff.mp hm0
    have hmEq : (VkSsiArrangeOutEUAt outPtr euPtr hesPtr cycPtr starsPtr facPtr
        heCap cycCap faceCap euWs ⋆
        (VkSsiArrangeScrPtrsAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆ Eq mR))
        m := fperm% (sep_iff.mpr ⟨mA, mR, hu, hdj, hA, rfl⟩ : ((_ ⋆ _) ⋆ Eq mR) m)
    obtain ⟨hHeCap, hCycCap, hFacCap, hEuLen, hmO⟩ := vkSsi_dcel_outEU_open hmEq
    obtain ⟨hVCap, hHCap, hmS⟩ := vkSsi_dcel_scrPtrs_open
      (fperm% hmO : (VkSsiArrangeScrPtrsAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap
        hCap ⋆ _) m)
    have hOpen0 : (VkSsiDcelOpen outPtr euPtr hesPtr cycPtr starsPtr facPtr
        scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv heCap cycCap faceCap vCap hCap euWs ⋆
        Eq mR) m := fperm% [VkSsiDcelOpen] hmS
    have hLd0 := vkSsi_dcel_open_loads hOpen0
    have hOArr : (array64 outPtr [euPtr, hesPtr, cycPtr, starsPtr, facPtr,
        BitVec.ofNat 64 heCap, BitVec.ofNat 64 cycCap, BitVec.ofNat 64 faceCap] ⋆ _) m :=
      fperm% [VkSsiDcelOpen] hOpen0
    have hSArr : (array64 scrPtr [degPtr, offPtr, hcPtr, ufPtr, cmPtr,
        BitVec.ofNat 64 vCap, BitVec.ofNat 64 hCap, surfBv] ⋆ _) m :=
      fperm% [VkSsiDcelOpen] hOpen0
    have hFail3 : Q (3#64, ()) m := hQ 3#64 euWs m (Or.inr (Or.inl rfl)) hm0
    have hFail5 : Q (5#64, ()) m := hQ 5#64 euWs m (Or.inr (Or.inr (Or.inl rfl))) hm0
    unfold Func.wp brep_vkssi_arrange_uv_dcel_body
    -- 14 null checks
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail3
    intro _; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail3
    intro _; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail3
    intro _; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail3
    intro _; apply vkSsi_wp_load64 hLd0.2.2.2.2.2.2.1
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail3
    intro _; apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLd0.2.2.2.2.2.2.2.1
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail3
    intro _; apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLd0.2.2.2.2.2.2.2.2.1
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail3
    intro _; apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLd0.2.2.2.2.2.2.2.2.2.1
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail3
    intro _; apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLd0.2.2.2.2.2.2.2.2.2.2.1
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail3
    intro _; apply vkSsi_wp_load64 hLd0.1
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail3
    intro _; apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLd0.2.1
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail3
    intro _; apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLd0.2.2.1
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail3
    intro _; apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLd0.2.2.2.1
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail3
    intro _; apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLd0.2.2.2.2.1
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail3
    -- 4 bounds checks: 2 <= nv <= MAX_VERTS, 2 <= na <= MAX_ARCS
    intro _; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail3
    intro hnv2
    have hnvLo : 2 ≤ nvBv.toNat := by
      simp only [CmpOp.evalBits, Arg.val] at hnv2
      have := vkSsi_ult_false hnv2; rw [show (2 : BitVec 64).toNat = 2 from rfl] at this; exact this
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail3
    intro hnvMax
    have hnvHi : nvBv.toNat ≤ vkSsiMaxVerts := by
      simp only [CmpOp.evalBits, Arg.val] at hnvMax
      have := vkSsi_ugt_false hnvMax
      rw [show (4096 : BitVec 64).toNat = 4096 from rfl] at this; exact this
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail3
    intro hna2
    have hnaLo : 2 ≤ naBv.toNat := by
      simp only [CmpOp.evalBits, Arg.val] at hna2
      have := vkSsi_ult_false hna2; rw [show (2 : BitVec 64).toNat = 2 from rfl] at this; exact this
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail3
    intro hnaMax
    have hnaHi : naBv.toNat ≤ vkSsiMaxArcs := by
      simp only [CmpOp.evalBits, Arg.val] at hnaMax
      have := vkSsi_ugt_false hnaMax
      rw [show (8192 : BitVec 64).toNat = 8192 from rfl] at this; exact this
    have hNheEq : (naBv * (2 : BitVec 64)).toNat = 2 * naBv.toNat := by
      rw [BitVec.toNat_mul, show (2 : BitVec 64).toNat = 2 from rfl,
        Nat.mod_eq_of_lt (by unfold vkSsiMaxArcs at *; omega)]; omega
    apply vkSsi_wp_mul64
    -- 5 capacity checks
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 (vkSsi_dcel_arr8_load (i := 5) (by simp) hOArr)
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail5
    intro hHeOk
    have hHeLe : 2 * naBv.toNat ≤ heCap := by
      simp only [CmpOp.evalBits, Arg.val] at hHeOk
      have := vkSsi_ult_false hHeOk
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at this
      rw [vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxCount at *; omega), hNheEq] at this; exact this
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 (vkSsi_dcel_arr8_load (i := 6) (by simp) hSArr)
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail5
    intro hHOk
    have hHLe : 2 * naBv.toNat ≤ hCap := by
      simp only [CmpOp.evalBits, Arg.val] at hHOk
      have := vkSsi_ult_false hHOk
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at this
      rw [vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxCount at *; omega), hNheEq] at this; exact this
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 (vkSsi_dcel_arr8_load (i := 5) (by simp) hSArr)
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail5
    intro hVOk
    have hVLe : nvBv.toNat ≤ vCap := by
      simp only [CmpOp.evalBits, Arg.val] at hVOk
      have := vkSsi_ult_false hVOk
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at this
      rwa [vkSsi_bv64_ofNat_toNat (by unfold vkAlgMaxCount at *; omega)] at this
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 (vkSsi_dcel_arr8_load (i := 6) (by simp) hOArr)
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail5
    intro _; apply vkSsi_wp_add64
    apply vkSsi_wp_load64 (vkSsi_dcel_arr8_load (i := 7) (by simp) hOArr)
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; apply vkSsi_wp_ret1; exact hFail5
    intro _
    -- Stage 1: dcel_build_twins_stars
    apply wp_call_of_spec; apply hBuild
    dsimp only [vals, Arg.val, brepVkSsiDcelBuildTwinsStarsSpec]
    refine ⟨euPtr, hesPtr, cycPtr, starsPtr, facPtr, degPtr, offPtr, hcPtr, ufPtr, cmPtr, surfBv,
      heCap, cycCap, faceCap, vCap, hCap, euWs, R,
      hnvLo, hnvHi, hnaLo, hnaHi, hHeLe, hHLe, hVLe, hm0,
      fun mR' hR' => ⟨(hRoR mR' hR').1 hnvHi, (hRoR mR' hR').2 hnaHi⟩,
      fun rc1 euWs1 m1 hrc1 hEu1 hm1 => ?_⟩
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro _; apply vkSsi_wp_ret1; exact hQ rc1 euWs1 m1 hrc1 hm1
    intro hrc1Eq
    have hrc1Ok : rc1 = 1#64 := by
      simp only [CmpOp.evalBits, Arg.val] at hrc1Eq
      exact Classical.byContradiction (of_decide_eq_false hrc1Eq)
    obtain ⟨hEu1_0, _⟩ := hEu1 hrc1Ok
    -- Stage 2: dcel_sort_wire_stars
    obtain ⟨mA1, mR1, hu1, hdj1, hA1, hR1⟩ := sep_iff.mp hm1
    have hm1Eq : (VkSsiArrangeOutEUAt outPtr euPtr hesPtr cycPtr starsPtr facPtr
        heCap cycCap faceCap euWs1 ⋆
        (VkSsiArrangeScrPtrsAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆
         Eq mR1)) m1 :=
      fperm% (sep_iff.mpr ⟨mA1, mR1, hu1, hdj1, hA1, rfl⟩ : ((_ ⋆ _) ⋆ Eq mR1) m1)
    obtain ⟨_, _, _, hEuLen1, hmO1⟩ := vkSsi_dcel_outEU_open hm1Eq
    obtain ⟨_, _, hmS1⟩ := vkSsi_dcel_scrPtrs_open
      (fperm% hmO1 : (VkSsiArrangeScrPtrsAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap
        hCap ⋆ _) m1)
    have hOpen1 : (VkSsiDcelOpen outPtr euPtr hesPtr cycPtr starsPtr facPtr
        scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv heCap cycCap faceCap vCap hCap euWs1 ⋆
        Eq mR1) m1 := fperm% [VkSsiDcelOpen] hmS1
    have hLd1 := vkSsi_dcel_open_loads hOpen1
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLd1.2.2.2.2.2.2.2.1
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLd1.2.2.2.2.2.2.2.2.2.1
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLd1.2.1
    apply vkSsi_wp_load64 hLd1.1
    apply wp_call_of_spec; apply hSort
    dsimp only [vals, Arg.val, brepVkSsiDcelSortWireStarsSpec]
    refine ⟨heCap, vCap, _, hnvLo, hVLe, hVCap, by omega, by omega, hHeCap,
      fperm% [VkSsiDcelOpen] hOpen1, fun rc2 m2 hrc2 hm2 => ?_⟩
    have hC2_1 := vkSsi_dcel_scrPtrs_close (scrPtr := scrPtr) (degPtr := degPtr) (offPtr := offPtr)
      (hcPtr := hcPtr) (ufPtr := ufPtr) (cmPtr := cmPtr) (surfBv := surfBv) hVCap hHCap (fperm% hm2)
    have hC2_2 := vkSsi_dcel_outEU_close (outPtr := outPtr) (euPtr := euPtr) (hesPtr := hesPtr)
      (cycPtr := cycPtr) (starsPtr := starsPtr) (facPtr := facPtr) (euWs := euWs1)
      hHeCap hCycCap hFacCap hEuLen1 (fperm% hC2_1)
    have hm2Full : (VkSsiArrangeOutEUAt outPtr euPtr hesPtr cycPtr starsPtr facPtr
        heCap cycCap faceCap euWs1 ⋆
        VkSsiArrangeScrPtrsAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆ R) m2 :=
      vkSsi_sep_eq_to_pred hR1 (fperm% hC2_2)
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro _; apply vkSsi_wp_ret1; exact hQ rc2 euWs1 m2 hrc2 hm2Full
    intro _
    -- Stage 3: dcel_extract_cycles
    have hLd2 := vkSsi_dcel_open_loads (fperm% [VkSsiDcelOpen] hm2)
    apply vkSsi_wp_load64 hLd2.2.2.2.2.2.2.1; apply vkSsi_wp_add64
    apply wp_call_of_spec; apply hExt
    dsimp only [vals, Arg.val, brepVkSsiDcelExtractCyclesSpec]
    refine ⟨euPtr, hesPtr, cycPtr, starsPtr, facPtr, degPtr, offPtr, hcPtr, ufPtr, cmPtr, surfBv,
      nvBv.toNat, naBv.toNat, heCap, cycCap, faceCap, vCap, hCap, euWs1, R,
      rfl, hnvLo, hVLe, hnvHi, hnaLo, hnaHi, hNheEq, hHeLe, hHLe, by simpa using hEu1_0,
      hm2Full, fun mR' hR' => ⟨(hRoR mR' hR').1 hnvHi, (hRoR mR' hR').2 hnaHi⟩,
      fun rc3 euWs3 m3 hrc3 hm3 => ?_⟩
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro _; apply vkSsi_wp_ret1; exact hQ rc3 euWs3 m3 hrc3 hm3
    intro _
    -- Load n_ccw = out->eu->pad0, clear out->eu->pad0 = 0, tail-call dcel_bind_holes
    obtain ⟨mA3, mR3, hu3, hdj3, hA3, hR3⟩ := sep_iff.mp hm3
    have hm3Eq : (VkSsiArrangeOutEUAt outPtr euPtr hesPtr cycPtr starsPtr facPtr
        heCap cycCap faceCap euWs3 ⋆
        (VkSsiArrangeScrPtrsAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆
         Eq mR3)) m3 :=
      fperm% (sep_iff.mpr ⟨mA3, mR3, hu3, hdj3, hA3, rfl⟩ : ((_ ⋆ _) ⋆ Eq mR3) m3)
    obtain ⟨_, _, _, hEuLen3, hmO3⟩ := vkSsi_dcel_outEU_open hm3Eq
    obtain ⟨_, _, hmS3⟩ := vkSsi_dcel_scrPtrs_open
      (fperm% hmO3 : (VkSsiArrangeScrPtrsAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap
        hCap ⋆ _) m3)
    have hOpen3 : (VkSsiDcelOpen outPtr euPtr hesPtr cycPtr starsPtr facPtr
        scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv heCap cycCap faceCap vCap hCap euWs3 ⋆
        Eq mR3) m3 := fperm% [VkSsiDcelOpen] hmS3
    have hLd3 := vkSsi_dcel_open_loads hOpen3
    have hEuL3 := vkSsi_dcel_arr8_load_all hEuLen3
      (fperm% [VkSsiDcelOpen] hOpen3 : (array64 euPtr euWs3 ⋆ _) m3)
    apply vkSsi_wp_load64 hLd3.2.2.2.2.2.2.1; apply vkSsi_wp_add64
    apply vkSsi_wp_load64 hEuL3.2.2.2
    apply vkSsi_wp_load64 hLd3.2.2.2.2.2.2.1; apply vkSsi_wp_add64
    apply vkSsi_wp_store_arr_idx euPtr (i := 5) (off := 40#64) (by omega) (by decide)
      (fperm% [VkSsiDcelOpen] hOpen3); intro m4 h4
    have hC4_1 := vkSsi_dcel_scrPtrs_close (scrPtr := scrPtr) (degPtr := degPtr) (offPtr := offPtr)
      (hcPtr := hcPtr) (ufPtr := ufPtr) (cmPtr := cmPtr) (surfBv := surfBv) hVCap hHCap (fperm% h4)
    have hC4_2 := vkSsi_dcel_outEU_close (outPtr := outPtr) (euPtr := euPtr) (hesPtr := hesPtr)
      (cycPtr := cycPtr) (starsPtr := starsPtr) (facPtr := facPtr) hHeCap hCycCap hFacCap
      (by simp [hEuLen3]) (fperm% hC4_1)
    have hm4Full : (VkSsiArrangeOutEUAt outPtr euPtr hesPtr cycPtr starsPtr facPtr
        heCap cycCap faceCap (euWs3.set 5 0#64) ⋆
        VkSsiArrangeScrPtrsAt scrPtr degPtr offPtr hcPtr ufPtr cmPtr surfBv vCap hCap ⋆ R) m4 :=
      vkSsi_sep_eq_to_pred hR3 (fperm% hC4_2)
    apply wp_call_of_spec; apply hBind
    dsimp only [vals, Arg.val, brepVkSsiDcelBindHolesSpec]
    exact Or.inr ⟨haNe, houtNe, hscrNe, euPtr, hesPtr, cycPtr, starsPtr, facPtr,
      degPtr, offPtr, hcPtr, ufPtr, cmPtr, surfBv, heCap, cycCap, faceCap, vCap, hCap,
      euWs3.set 5 0#64, R, heuNe, hhesNe, hcycNe, hfacNe, hhcNe, hm4Full,
      fun mR' hR' hna => (hRoR mR' hR').2 hna,
      fun rc4 euWs4 m5 hrc4 hm5 => hQ rc4 euWs4 m5 hrc4 hm5⟩

#assert_std3 brep_vkssi_dcel_extract_cycles_wp
#assert_std3 brep_vkssi_dcel_ray_climb_cw_wp
#assert_std3 brep_vkssi_dcel_bind_holes_wp
#assert_std3 brep_vkssi_arrange_uv_dcel_wp

end LeanQbe.T.Examples.BRep.Proofs
