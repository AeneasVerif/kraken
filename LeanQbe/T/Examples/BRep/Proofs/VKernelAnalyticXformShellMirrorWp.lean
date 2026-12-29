/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelAnalyticXform
public import LeanQbe.T.Examples.BRep.Spec.VKernelAnalyticXform
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformSurfCsgWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformShellHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 Read-Only Mirror & Pcurve Classifier WP Proofs (`10b`–`10c`)
  (`BRep/Proofs/VKernelAnalyticXformShellMirrorWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`, all decls `<= 450` lines):
* `vkax_pcurve_pt_kind_wp` (`brep_vkax_pcurve_pt_kind`, P0-3 curved-surface mirror pcurves)
* `vkax_mirror_he_idx_wp` (`brep_vkax_mirror_he_idx`, P1-1 `StepV3` loop-slice reversal involution)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelAnalyticXform
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

private theorem vkax_wp_zext32_64_m {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {a : Arg Val i32} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (BitVec.zeroExtend 64 a.val, ())) m) :
    wp Γ Q X (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (a, ()) } k) m := hk

private theorem vkax_pcurvePtKindAux_drop_step (sh : VkabShellModel) (ptIdx : Nat)
    {p : Nat} (hp : p < sh.pcurves.length) :
    vkaxPcurvePtKindAux sh ptIdx (sh.pcurves.drop p) =
      let pc := sh.pcurves[p]'hp
      if pc.ptStart ≤ ptIdx ∧ ptIdx - pc.ptStart < pc.ptCnt then
        if pc.faceId < sh.hdr.nFaces then
          let sid := (sh.faces.getD pc.faceId default).surfId
          if sid < sh.hdr.nSurfs then
            if (sh.surfs.getD sid default).kind ≠ 0 then 1 else 0
          else 2
        else 2
      else vkaxPcurvePtKindAux sh ptIdx (sh.pcurves.drop (p + 1)) := by
  rw [List.drop_eq_getElem_cons hp]; rfl

/-- `10b`. `brep_vkax_pcurve_pt_kind`: exact read-only surface-kind classifier WP proof. -/
public theorem vkax_pcurve_pt_kind_wp (Γ : Env) :
    ∀ xs m Q X, vkaxPcurvePtKindSpec xs m Q X →
      Func.wp Γ brep_vkax_pcurve_pt_kind.body xs m Q X := by
  dsimp only [brep_vkax_pcurve_pt_kind, vkaxPcurvePtKindSpec]
  rintro ⟨hdrPtr, inBPtr, ptIdx, ⟨⟩⟩ m Q X ⟨sh, inP, inC, hHdrOk, hHdrRo, hInBRo, hInArr, hQ⟩
  dsimp only at hQ
  have hHold : VkaxHoldPost (Q (BitVec.ofNat 64 (vkaxPcurvePtKind sh ptIdx.toNat), ()) m) := ⟨hQ⟩
  clear hQ
  rcases hHdrOk with ⟨_, _, _, _, hnsuMax, hnsuLen, _, _, _, _, _, _, hnpcMax, hnpcLen,
    _, _, _, _, _, _, _, _, _, _, hnfMax, hnfLen, _⟩
  rcases hHdrRo with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, lhNSu, _, _, _, lhNPc, _, _, _, lhNF, _⟩
  rcases hInBRo with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, liSu, _, _, _, _, _, _, _, liPc, _, _, _, _, _, _, _, liF, _⟩
  rcases hInArr with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, hiSu, _, _, _, hiPc, _, _, _, hiF, _⟩
  have hnsu64 : sh.hdr.nSurfs < 2 ^ 64 := by unfold vkabMaxCount at hnsuMax; omega
  have hnpc64 : sh.hdr.nPcurves < 2 ^ 64 := by unfold vkabMaxCount at hnpcMax; omega
  have hnf64 : sh.hdr.nFaces < 2 ^ 64 := by unfold vkabMaxCount at hnfMax; omega
  unfold Func.wp brep_vkax_pcurve_pt_kind_body
  floop_inv
    (inv := fun (p, ()) ml => m = ml ∧ p.toNat ≤ sh.pcurves.length ∧
      vkaxPcurvePtKind sh ptIdx.toNat =
        vkaxPcurvePtKindAux sh ptIdx.toNat (sh.pcurves.drop p.toNat))
    (μ := fun (p, ()) => sh.pcurves.length - p.toNat)
  · fjump
    have h0n : (0 : BitVec 64).toNat = 0 := rfl
    exact ⟨rfl, by rw [h0n]; exact Nat.zero_le _, by rw [h0n, List.drop_zero]; rfl⟩
  rename_i hIH hpLe hPkEq
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (hdrPtr + 40 : BitVec 64) = hdrPtr + 40#64 from rfl]
  apply vkax_wp_load64 lhNPc
  apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
  rw [BitVec.ult_eq_decide, vkax_bv64_ofNat_toNat hnpc64, wp_jnz]
  refine ⟨fun hLt => ?_, fun hGe => ?_⟩
  · dsimp only [Arg.val] at hLt; rw [decide_eq_true_iff] at hLt
    have hpLt : p.toNat < sh.pcurves.length := hnpcLen.symm ▸ hLt
    have hpM := vkax_bv64_mul_stride_var p 32 (by decide)
    let pc := sh.pcurves[p.toNat]'hpLt
    rcases hiPc p.toNat hpLt with ⟨hfid32, _, hpst32, hpcnt32, _, _, lfid, _, lpst, lpcnt, _, _⟩
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (inBPtr + 80 : BitVec 64) = inBPtr + 80#64 from rfl]
    apply vkax_wp_load64 liPc
    apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (p * 32 : BitVec 64) = p * 32#64 from rfl, hpM,
        show (inP.pcurves + BitVec.ofNat 64 (32 * p.toNat) + 8 : BitVec 64) =
          inP.pcurves + BitVec.ofNat 64 (32 * p.toNat) + 8#64 from rfl]
    apply vkax_wp_load32 lpst; apply vkax_wp_zext32_64_m
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (inBPtr + 80 : BitVec 64) = inBPtr + 80#64 from rfl]
    apply vkax_wp_load64 liPc
    apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (p * 32 : BitVec 64) = p * 32#64 from rfl, hpM,
        show (inP.pcurves + BitVec.ofNat 64 (32 * p.toNat) + 12 : BitVec 64) =
          inP.pcurves + BitVec.ofNat 64 (32 * p.toNat) + 12#64 from rfl]
    apply vkax_wp_load32 lpcnt; apply vkax_wp_zext32_64_m
    have hPstZ := vkax_bv32_zext64_toNat pc.ptStart hpst32
    have hPcntZ := vkax_bv32_zext64_toNat pc.ptCnt hpcnt32
    have hStep := vkax_pcurvePtKindAux_drop_step sh ptIdx.toNat hpLt
    apply wp_join_group (ts := [])
      (P := fun () mN => m = mN ∧
        ¬ (pc.ptStart ≤ ptIdx.toNat ∧ ptIdx.toNat - pc.ptStart < pc.ptCnt))
    · rintro _Jn ⟨⟩ _ ⟨rfl, hNotIn⟩
      apply vkax_wp_add64; dsimp only [Arg.val]
      have hp1 : (p + 1 : BitVec 64).toNat = p.toNat + 1 := by
        rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by unfold vkabMaxCount at hnpcMax; omega)]
      rw [wp_jump]; apply hIH (p + 1, ()) m (by rw [hp1]; omega)
      refine ⟨rfl, by rw [hp1]; omega, ?_⟩
      rw [hPkEq, hStep, hp1]; dsimp only [pc] at hNotIn ⊢; simp only [hNotIn, ite_false]
    · intro _Jn _hJn
      apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
      rw [BitVec.ule_eq_decide, hPstZ, wp_jnz]
      refine ⟨fun hGePst => ?_, fun hLtPst => ?_⟩
      · dsimp only [Arg.val] at hGePst; rw [decide_eq_true_iff] at hGePst
        apply vkax_wp_sub64; apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
        have hSubTN : (ptIdx - BitVec.zeroExtend 64 (BitVec.ofNat 32 pc.ptStart)).toNat =
            ptIdx.toNat - pc.ptStart := by
          rw [BitVec.toNat_sub, hPstZ]; omega
        rw [BitVec.ult_eq_decide, hSubTN, hPcntZ, wp_jnz]
        refine ⟨fun hInCnt => ?_, fun hOutCnt => ?_⟩
        · dsimp only [Arg.val] at hInCnt; rw [decide_eq_true_iff] at hInCnt
          have hMatch : pc.ptStart ≤ ptIdx.toNat ∧ ptIdx.toNat - pc.ptStart < pc.ptCnt :=
            ⟨hGePst, hInCnt⟩
          apply vkax_wp_add64; dsimp only [Arg.val]
          rw [show (inBPtr + 80 : BitVec 64) = inBPtr + 80#64 from rfl]
          apply vkax_wp_load64 liPc
          apply vkax_wp_mul64; apply vkax_wp_add64; dsimp only [Arg.val]
          rw [show (p * 32 : BitVec 64) = p * 32#64 from rfl, hpM]
          apply vkax_wp_load32 lfid; apply vkax_wp_zext32_64_m
          have hFidZ := vkax_bv32_zext64_toNat pc.faceId hfid32
          apply vkax_wp_add64; dsimp only [Arg.val]
          rw [show (hdrPtr + 72 : BitVec 64) = hdrPtr + 72#64 from rfl]
          apply vkax_wp_load64 lhNF
          apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
          rw [BitVec.ule_eq_decide, vkax_bv64_ofNat_toNat hnf64, hFidZ, wp_jnz]
          refine ⟨fun hFidBad => ?_, fun hFidOk => ?_⟩
          · dsimp only [Arg.val] at hFidBad; rw [decide_eq_true_iff] at hFidBad
            have hPk2 : vkaxPcurvePtKind sh ptIdx.toNat = 2 := by
              rw [hPkEq, hStep]
              have hFBad : ¬ pc.faceId < sh.hdr.nFaces := by dsimp only [pc] at hFidBad ⊢; omega
              rw [ite_eq_left hMatch, ite_eq_right hFBad]
            rw [hPk2] at hHold; exact hHold.val
          · dsimp only [Arg.val] at hFidOk; rw [decide_eq_false_iff_not] at hFidOk
            have hFidLt : pc.faceId < sh.faces.length := by omega
            have hFidM : BitVec.zeroExtend 64 (BitVec.ofNat 32 pc.faceId) * 64#64 =
                BitVec.ofNat 64 (64 * pc.faceId) := by
              rw [vkax_bv64_mul_stride_var _ 64 (by decide), hFidZ]
            rcases hiF pc.faceId hFidLt with ⟨_, _, hsid64, _, _, _, _, _, _, _, lsid, _⟩
            apply vkax_wp_add64; dsimp only [Arg.val]
            rw [show (inBPtr + 144 : BitVec 64) = inBPtr + 144#64 from rfl]
            apply vkax_wp_load64 liF
            apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
            rw [show (BitVec.zeroExtend 64 (BitVec.ofNat 32 pc.faceId) * 64 : BitVec 64) =
                  BitVec.ofNat 64 (64 * pc.faceId) from hFidM,
                show (inP.faces + BitVec.ofNat 64 (64 * pc.faceId) + 16 : BitVec 64) =
                  inP.faces + BitVec.ofNat 64 (64 * pc.faceId) + 16#64 from rfl]
            apply vkax_wp_load64 lsid
            apply vkax_wp_add64; dsimp only [Arg.val]
            rw [show (hdrPtr + 8 : BitVec 64) = hdrPtr + 8#64 from rfl]
            apply vkax_wp_load64 lhNSu
            apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
            rw [BitVec.ule_eq_decide, vkax_bv64_ofNat_toNat hnsu64,
                vkax_bv64_ofNat_toNat hsid64, wp_jnz]
            have hGetF : sh.faces.getD pc.faceId default = sh.faces[pc.faceId]'hFidLt := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hFidLt]
            refine ⟨fun hSidBad => ?_, fun hSidOk => ?_⟩
            · dsimp only [Arg.val] at hSidBad; rw [decide_eq_true_iff] at hSidBad
              have hPk2 : vkaxPcurvePtKind sh ptIdx.toNat = 2 := by
                rw [hPkEq, hStep]
                have hFOk : pc.faceId < sh.hdr.nFaces := by dsimp only [pc] at hFidOk ⊢; omega
                have hSBad : ¬ (sh.faces[pc.faceId]'hFidLt).surfId < sh.hdr.nSurfs := by
                  dsimp only [pc] at hSidBad ⊢; omega
                rw [ite_eq_left hMatch, ite_eq_left hFOk, hGetF, ite_eq_right hSBad]
              rw [hPk2] at hHold; exact hHold.val
            · dsimp only [Arg.val] at hSidOk; rw [decide_eq_false_iff_not] at hSidOk
              let sid := (sh.faces[pc.faceId]'hFidLt).surfId
              have hSidLt : sid < sh.surfs.length := by omega
              have hSidM : BitVec.ofNat 64 sid * 128#64 = BitVec.ofNat 64 (128 * sid) := by
                rw [vkax_bv64_mul_stride_var _ 128 (by decide), vkax_bv64_ofNat_toNat hsid64]
              rcases (hiSu sid hSidLt).2 with ⟨hSRng, _, lsk, _⟩
              have hsk32 : (sh.surfs[sid]'hSidLt).kind < 2 ^ 32 := hSRng.2.1
              have hGetS : sh.surfs.getD sid default = sh.surfs[sid]'hSidLt := by
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hSidLt]
              apply vkax_wp_add64; dsimp only [Arg.val]
              rw [show (inBPtr + 16 : BitVec 64) = inBPtr + 16#64 from rfl]
              apply vkax_wp_load64 liSu
              apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
              rw [show (BitVec.ofNat 64 sid * 128 : BitVec 64) =
                    BitVec.ofNat 64 (128 * sid) from hSidM,
                  show (inP.surfs + BitVec.ofNat 64 (128 * sid) + 4 : BitVec 64) =
                    inP.surfs + BitVec.ofNat 64 (128 * sid) + 4#64 from rfl]
              apply vkax_wp_load32 lsk; apply vkax_wp_zext32_64_m
              have hSkZ := vkax_bv32_zext64_toNat (sh.surfs[sid]'hSidLt).kind hsk32
              apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
              refine ⟨fun hNz => ?_, fun hZ => ?_⟩
              · dsimp only [Arg.val] at hNz; rw [decide_eq_true_iff] at hNz
                have hSkNz : (sh.surfs[sid]'hSidLt).kind ≠ 0 := fun h0 =>
                  hNz (by apply BitVec.eq_of_toNat_eq; rw [hSkZ, h0]; rfl)
                have hPk1 : vkaxPcurvePtKind sh ptIdx.toNat = 1 := by
                  rw [hPkEq, hStep]
                  have hFOk : pc.faceId < sh.hdr.nFaces := by dsimp only [pc] at hFidOk ⊢; omega
                  have hSOk : (sh.faces[pc.faceId]'hFidLt).surfId < sh.hdr.nSurfs := by
                    dsimp only [pc] at hSidOk ⊢; omega
                  rw [ite_eq_left hMatch, ite_eq_left hFOk, hGetF, ite_eq_left hSOk, hGetS,
                      ite_eq_left hSkNz]
                rw [hPk1] at hHold; exact hHold.val
              · dsimp only [Arg.val] at hZ; rw [decide_eq_false_iff_not, Classical.not_not] at hZ
                have hSkZ0 : (sh.surfs[sid]'hSidLt).kind = 0 := by
                  have := congrArg BitVec.toNat hZ; rw [hSkZ] at this; exact this
                have hPk0 : vkaxPcurvePtKind sh ptIdx.toNat = 0 := by
                  rw [hPkEq, hStep]
                  have hFOk : pc.faceId < sh.hdr.nFaces := by dsimp only [pc] at hFidOk ⊢; omega
                  have hSOk : (sh.faces[pc.faceId]'hFidLt).surfId < sh.hdr.nSurfs := by
                    dsimp only [pc] at hSidOk ⊢; omega
                  rw [ite_eq_left hMatch, ite_eq_left hFOk, hGetF, ite_eq_left hSOk, hGetS,
                      ite_eq_right (by omega)]
                rw [hPk0] at hHold; exact hHold.val
        · dsimp only [Arg.val] at hOutCnt; rw [decide_eq_false_iff_not] at hOutCnt
          rw [wp_jump]; exact _hJn () m ⟨rfl, fun h => hOutCnt h.2⟩
      · dsimp only [Arg.val] at hLtPst; rw [decide_eq_false_iff_not] at hLtPst
        rw [wp_jump]; exact _hJn () m ⟨rfl, fun h => hLtPst h.1⟩
  · dsimp only [Arg.val] at hGe; rw [decide_eq_false_iff_not] at hGe
    have hpEq : p.toNat = sh.pcurves.length := by omega
    have hPk0 : vkaxPcurvePtKind sh ptIdx.toNat = 0 := by
      rw [hPkEq, hpEq, List.drop_length]; rfl
    rw [hPk0] at hHold; exact hHold.val

/-- `10c`. `brep_vkax_mirror_he_idx`: exact read-only loop-slice reversal involution `π(h)`. -/
public theorem vkax_mirror_he_idx_wp (Γ : Env) :
    ∀ xs m Q X, vkaxMirrorHeIdxSpec xs m Q X →
      Func.wp Γ brep_vkax_mirror_he_idx.body xs m Q X := by
  dsimp only [brep_vkax_mirror_he_idx, vkaxMirrorHeIdxSpec]
  rintro ⟨hdrPtr, inBPtr, h, ⟨⟩⟩ m Q X ⟨sh, inP, inC, hHdrOk, hHdrRo, hInBRo, hInArr, hQ⟩
  dsimp only at hQ
  have hHold : VkaxHoldPost (Q (match vkaxMirrorHeIdx? sh h.toNat with
      | some idx => BitVec.ofNat 64 idx
      | none => 0#64 - 1#64, ()) m) := ⟨hQ⟩
  clear hQ
  rcases hHdrOk with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, hnheMax, hnheLen, _, hnlMax, hnlLen, _⟩
  rcases hHdrRo with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, lhNHe, lhNL, _⟩
  rcases hInBRo with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, liHe, _, liL, _⟩
  rcases hInArr with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, hiHe, hiL, _⟩
  have hnhe64 : sh.hdr.nHes < 2 ^ 64 := by unfold vkabMaxCount at hnheMax; omega
  have hnl64 : sh.hdr.nLoops < 2 ^ 64 := by unfold vkabMaxCount at hnlMax; omega
  have hFailNone : vkaxMirrorHeIdx? sh h.toNat = none →
      wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                            args := (Arg.imm 0, Arg.imm 1, ()) } fun r =>
                Expr.ret (Arg.var r.fst, ())) m := fun hN => by
    apply vkax_wp_sub64; dsimp only [Arg.val]; rw [hN] at hHold; exact hHold.val
  unfold Func.wp brep_vkax_mirror_he_idx_body
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (hdrPtr + 56 : BitVec 64) = hdrPtr + 56#64 from rfl]
  apply vkax_wp_load64 lhNHe
  apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
  rw [BitVec.ule_eq_decide, vkax_bv64_ofNat_toNat hnhe64, wp_jnz]
  refine ⟨fun hHBad => ?_, fun hHOk => ?_⟩
  · dsimp only [Arg.val] at hHBad; rw [decide_eq_true_iff] at hHBad
    exact hFailNone (by unfold vkaxMirrorHeIdx?; simp [show ¬ h.toNat < sh.hdr.nHes by omega])
  · dsimp only [Arg.val] at hHOk; rw [decide_eq_false_iff_not] at hHOk
    have hhLt : h.toNat < sh.hes.length := by omega
    have hhM := vkax_bv64_mul_stride_var h 32 (by decide)
    let he := sh.hes[h.toNat]'hhLt
    have hGetH : sh.hes.getD h.toNat default = he := by
      simp [he, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hhLt]
    rcases hiHe h.toNat hhLt with ⟨_, _, hlid32, _, _, _, _, _, _, llid, _⟩
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (inBPtr + 112 : BitVec 64) = inBPtr + 112#64 from rfl]
    apply vkax_wp_load64 liHe
    apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (h * 32 : BitVec 64) = h * 32#64 from rfl, hhM,
        show (inP.hes + BitVec.ofNat 64 (32 * h.toNat) + 8 : BitVec 64) =
          inP.hes + BitVec.ofNat 64 (32 * h.toNat) + 8#64 from rfl]
    apply vkax_wp_load32 llid; apply vkax_wp_zext32_64_m
    have hLidZ := vkax_bv32_zext64_toNat he.loopId hlid32
    apply vkax_wp_add64; dsimp only [Arg.val]
    rw [show (hdrPtr + 64 : BitVec 64) = hdrPtr + 64#64 from rfl]
    apply vkax_wp_load64 lhNL
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
    rw [BitVec.ule_eq_decide, vkax_bv64_ofNat_toNat hnl64, hLidZ, wp_jnz]
    refine ⟨fun hLBad => ?_, fun hLOk => ?_⟩
    · dsimp only [Arg.val] at hLBad; rw [decide_eq_true_iff] at hLBad
      exact hFailNone (by
        unfold vkaxMirrorHeIdx?; dsimp only
        rw [ite_eq_left (by omega), hGetH, ite_eq_right (by omega)])
    · dsimp only [Arg.val] at hLOk; rw [decide_eq_false_iff_not] at hLOk
      have hLidLt : he.loopId < sh.loops.length := by omega
      have hLidM : BitVec.zeroExtend 64 (BitVec.ofNat 32 he.loopId) * 16#64 =
          BitVec.ofNat 64 (16 * he.loopId) := by
        rw [vkax_bv64_mul_stride_var _ 16 (by decide), hLidZ]
      let lp := sh.loops[he.loopId]'hLidLt
      have hGetL : sh.loops.getD he.loopId default = lp := by
        simp [lp, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hLidLt]
      rcases hiL he.loopId hLidLt with ⟨hst32, hcnt32, _, _, lst, lcnt, _, _⟩
      apply vkax_wp_add64; dsimp only [Arg.val]
      rw [show (inBPtr + 128 : BitVec 64) = inBPtr + 128#64 from rfl]
      apply vkax_wp_load64 liL
      apply vkax_wp_mul64; apply vkax_wp_add64; dsimp only [Arg.val]
      rw [show (BitVec.zeroExtend 64 (BitVec.ofNat 32 he.loopId) * 16 : BitVec 64) =
            BitVec.ofNat 64 (16 * he.loopId) from hLidM]
      apply vkax_wp_load32 lst; apply vkax_wp_zext32_64_m
      apply vkax_wp_add64; dsimp only [Arg.val]
      rw [show (inBPtr + 128 : BitVec 64) = inBPtr + 128#64 from rfl]
      apply vkax_wp_load64 liL
      apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
      rw [show (BitVec.zeroExtend 64 (BitVec.ofNat 32 he.loopId) * 16 : BitVec 64) =
            BitVec.ofNat 64 (16 * he.loopId) from hLidM,
          show (inP.loops + BitVec.ofNat 64 (16 * he.loopId) + 4 : BitVec 64) =
            inP.loops + BitVec.ofNat 64 (16 * he.loopId) + 4#64 from rfl]
      apply vkax_wp_load32 lcnt; apply vkax_wp_zext32_64_m
      have hStZ := vkax_bv32_zext64_toNat lp.heStart hst32
      have hCntZ := vkax_bv32_zext64_toNat lp.heCnt hcnt32
      have hNoneIf : ¬ (0 < lp.heCnt ∧ lp.heStart ≤ sh.hdr.nHes ∧
          lp.heCnt ≤ sh.hdr.nHes - lp.heStart ∧ lp.heStart ≤ h.toNat ∧
          h.toNat < lp.heStart + lp.heCnt) → vkaxMirrorHeIdx? sh h.toNat = none := fun hNot => by
        unfold vkaxMirrorHeIdx?; dsimp only
        rw [ite_eq_left (by omega), hGetH, ite_eq_left (by omega), hGetL, ite_eq_right hNot]
      apply wp_join_group (ts := []) (P := fun () m0 => m = m0 ∧ vkaxMirrorHeIdx? sh h.toNat = none)
      · rintro _Jbad ⟨⟩ _ ⟨rfl, hNone⟩; exact hFailNone hNone
      · intro _Jbad _hJbad
        apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
        refine ⟨fun hCnt0 => ?_, fun hCntPos => ?_⟩
        · dsimp only [Arg.val] at hCnt0; rw [decide_eq_true_iff] at hCnt0
          have hc0 : lp.heCnt = 0 := by
            have := congrArg BitVec.toNat hCnt0; rw [hCntZ] at this; exact this
          rw [wp_jump]; exact _hJbad () m ⟨rfl, hNoneIf fun h => by omega⟩
        · dsimp only [Arg.val] at hCntPos; rw [decide_eq_false_iff_not] at hCntPos
          have hcPos : 0 < lp.heCnt := Classical.byContradiction fun hc0 =>
            hCntPos (by
              apply BitVec.eq_of_toNat_eq
              rw [hCntZ, show (0 : BitVec 64).toNat = 0 from rfl]; omega)
          apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
          rw [BitVec.ult_eq_decide, vkax_bv64_ofNat_toNat hnhe64, hStZ, wp_jnz]
          refine ⟨fun hStGt => ?_, fun hStLe => ?_⟩
          · dsimp only [Arg.val] at hStGt; rw [decide_eq_true_iff] at hStGt
            rw [wp_jump]; exact _hJbad () m ⟨rfl, hNoneIf fun h => by omega⟩
          · dsimp only [Arg.val] at hStLe; rw [decide_eq_false_iff_not] at hStLe
            apply vkax_wp_sub64; apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
            have hRemTN : (BitVec.ofNat 64 sh.hdr.nHes -
                BitVec.zeroExtend 64 (BitVec.ofNat 32 lp.heStart)).toNat =
                sh.hdr.nHes - lp.heStart := by
              rw [BitVec.toNat_sub, vkax_bv64_ofNat_toNat hnhe64, hStZ]; omega
            rw [BitVec.ult_eq_decide, hRemTN, hCntZ, wp_jnz]
            refine ⟨fun hCntGt => ?_, fun hCntLe => ?_⟩
            · dsimp only [Arg.val] at hCntGt; rw [decide_eq_true_iff] at hCntGt
              rw [wp_jump]; exact _hJbad () m ⟨rfl, hNoneIf fun h => by omega⟩
            · dsimp only [Arg.val] at hCntLe; rw [decide_eq_false_iff_not] at hCntLe
              apply wp_join_group (ts := [])
                (P := fun () m0 => m = m0 ∧ vkaxMirrorHeIdx? sh h.toNat = none)
              · rintro _Jb2 ⟨⟩ _ ⟨rfl, hNone⟩; exact hFailNone hNone
              · intro _Jb2 _hJb2
                apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
                rw [BitVec.ult_eq_decide, hStZ, wp_jnz]
                refine ⟨fun hHLt => ?_, fun hHGe => ?_⟩
                · dsimp only [Arg.val] at hHLt; rw [decide_eq_true_iff] at hHLt
                  rw [wp_jump]; exact _hJb2 () m ⟨rfl, hNoneIf fun h => by omega⟩
                · dsimp only [Arg.val] at hHGe; rw [decide_eq_false_iff_not] at hHGe
                  apply vkax_wp_add64; apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
                  have hEndTN : (BitVec.zeroExtend 64 (BitVec.ofNat 32 lp.heStart) +
                      BitVec.zeroExtend 64 (BitVec.ofNat 32 lp.heCnt)).toNat =
                      lp.heStart + lp.heCnt := by
                    rw [BitVec.toNat_add, hStZ, hCntZ, Nat.mod_eq_of_lt (by omega)]
                  rw [BitVec.ule_eq_decide, hEndTN, wp_jnz]
                  refine ⟨fun hHGeEnd => ?_, fun hHLtEnd => ?_⟩
                  · dsimp only [Arg.val] at hHGeEnd; rw [decide_eq_true_iff] at hHGeEnd
                    rw [wp_jump]; exact _hJb2 () m ⟨rfl, hNoneIf fun h => by omega⟩
                  · dsimp only [Arg.val] at hHLtEnd; rw [decide_eq_false_iff_not] at hHLtEnd
                    apply vkax_wp_add64; apply vkax_wp_sub64; apply vkax_wp_sub64
                    apply vkax_wp_add64; dsimp only [Arg.val]
                    have hSome : vkaxMirrorHeIdx? sh h.toNat =
                        some (lp.heStart + (lp.heStart + lp.heCnt - 1 - h.toNat)) := by
                      unfold vkaxMirrorHeIdx?; dsimp only
                      rw [ite_eq_left (by omega), hGetH, ite_eq_left (by omega), hGetL,
                          ite_eq_left ⟨hcPos, by omega, by omega, by omega, by omega⟩]
                    have hValEq : BitVec.zeroExtend 64 (BitVec.ofNat 32 lp.heStart) +
                        (BitVec.zeroExtend 64 (BitVec.ofNat 32 lp.heStart) +
                         BitVec.zeroExtend 64 (BitVec.ofNat 32 lp.heCnt) - 1#64 - h) =
                        BitVec.ofNat 64 (lp.heStart + (lp.heStart + lp.heCnt - 1 - h.toNat)) := by
                      apply BitVec.eq_of_toNat_eq
                      have h1 : (BitVec.zeroExtend 64 (BitVec.ofNat 32 lp.heStart) +
                          BitVec.zeroExtend 64 (BitVec.ofNat 32 lp.heCnt) - 1#64).toNat =
                          lp.heStart + lp.heCnt - 1 := by
                        rw [BitVec.toNat_sub, hEndTN, show (1#64 : BitVec 64).toNat = 1 from rfl]
                        omega
                      have h2 : (BitVec.zeroExtend 64 (BitVec.ofNat 32 lp.heStart) +
                          BitVec.zeroExtend 64 (BitVec.ofNat 32 lp.heCnt) - 1#64 - h).toNat =
                          lp.heStart + lp.heCnt - 1 - h.toNat := by
                        rw [BitVec.toNat_sub, h1]; omega
                      rw [BitVec.toNat_add, hStZ, h2, vkax_bv64_ofNat_toNat (by omega),
                          Nat.mod_eq_of_lt (by omega)]
                    rw [hSome] at hHold; dsimp only at hHold
                    rw [show (1 : BitVec 64) = 1#64 from rfl, hValEq]; exact hHold.val

/-! ## Axiom Guards (`100% #assert_std3`) -/

#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_pcurve_pt_kind_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_mirror_he_idx_wp

end LeanQbe.T.Examples.BRep.Proofs
