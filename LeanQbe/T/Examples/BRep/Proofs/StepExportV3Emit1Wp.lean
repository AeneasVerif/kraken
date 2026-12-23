/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.StepExportV3
public import LeanQbe.T.Examples.BRep.Spec.StepExportV3
public import LeanQbe.T.Examples.BRep.Proofs.StepExportV3Math
public import LeanQbe.T.Examples.BRep.Proofs.StepExportV3CoreWp
import LeanQbe.T.Examples.BRep.Proofs.StepExportV3Validate2Wp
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
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 WP Proofs — Tiers 1–4 Entity Emitters (`StepExportV3Emit1Wp.lean`)

Verifies functions `23`–`24` of `BRep/Src/StepExportV3.lean` (`<= std3`, `0 sorry`, `#assert_std3`)
plus shared 10-tier ID arithmetic, call combinators, and ASCII chunk identities:
* `brep_stepv3_emit_verts_pts_wp` (`23`): Tiers 1–3 (`CARTESIAN_POINT`, `VERTEX_POINT`, ctrl, pt2)
* `brep_stepv3_emit_pcurves_wp` (`24`): Tier 4 (2D `B_SPLINE`, `DEFINITIONAL_REPRESENTATION`,
  `PCURVE`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Src.StepExportV3
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Reusable Shared Helpers, 10-Tier `BitVec 64` ID Tower & Call Combinators -/

public theorem stepV3_scale3_bv_eq {flags : Nat} (hFl : flags ≤ stepV3MaxFlags) :
    decide (((BitVec.ofNat 64 flags >>> (1 : BitVec 64)) &&& (1 : BitVec 64)).toNat ≠ 0) =
      stepV3IsScale3 flags := by
  have hM : stepV3MaxFlags = 3 := rfl
  rcases (by omega : flags = 0 ∨ flags = 1 ∨ flags = 2 ∨ flags = 3) with rfl | rfl | rfl | rfl <;>
    decide

public theorem stepV3_scale3_bv_eq_not {flags : Nat} (hFl : flags ≤ stepV3MaxFlags) :
    decide (¬ ((BitVec.ofNat 64 flags >>> (1 : BitVec 64)) &&& (1 : BitVec 64)).toNat = 0) =
      stepV3IsScale3 flags :=
  stepV3_scale3_bv_eq hFl

public theorem stepV3_scale3_nat_eq {flags : Nat} (hFl : flags ≤ stepV3MaxFlags) :
    decide (((BitVec.ofNat 64 flags >>> (1 : Nat)) &&& (1 : BitVec 64)).toNat ≠ 0) =
      stepV3IsScale3 flags := by
  have hM : stepV3MaxFlags = 3 := rfl
  rcases (by omega : flags = 0 ∨ flags = 1 ∨ flags = 2 ∨ flags = 3) with rfl | rfl | rfl | rfl <;>
    decide

public theorem stepV3_wp_call_put_fixed_fr {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aCap aPos aV aS3 : Arg Val i64} {buf cap pos : BitVec 64} {flags : Nat}
    {emitted : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv3_put_fixed" brepStepV3PutFixedSpec)
    (hFl : flags ≤ stepV3MaxFlags)
    (hm : (StepV3BufState buf cap.toNat pos emitted ⋆ R) m)
    (hBuf : aBuf.val = buf := by rfl) (hCap : aCap.val = cap := by rfl)
    (hPos : aPos.val = pos := by rfl)
    (hS3 : aS3.val = (BitVec.ofNat 64 flags >>> (1 : Nat)) &&& (1 : BitVec 64) := by rfl)
    (hk : ∀ (pos' : BitVec 64) (m' : Mem 64),
      (StepV3BufState buf cap.toNat pos'
        (emitted ++ stepV3FixedI64Bytes (stepV3IsScale3 flags) aV.val.toInt) ⋆ R) m' →
      wp Γ Q X (k (pos', PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_stepv3_put_fixed" (aBuf, aCap, aPos, aV, aS3, PUnit.unit) k) m := by
  refine stepV3_wp_call_put_fixed hHas hm hBuf hCap hPos hS3 fun p' m' h' => ?_
  have hEq : decide (((BitVec.ofNat 64 flags >>> (1 : Nat)) &&& (1 : BitVec 64)).toNat ≠ 0) =
      stepV3IsScale3 flags := stepV3_scale3_nat_eq hFl
  rw [hEq] at h'; exact hk p' m' h'

public theorem stepV3_wp_call_put_u64_fixed_fr {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aCap aPos aMag aS3 : Arg Val i64} {buf cap pos : BitVec 64} {flags : Nat}
    {emitted : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv3_put_u64_fixed" brepStepV3PutU64FixedSpec)
    (hFl : flags ≤ stepV3MaxFlags)
    (hm : (StepV3BufState buf cap.toNat pos emitted ⋆ R) m)
    (hBuf : aBuf.val = buf := by rfl) (hCap : aCap.val = cap := by rfl)
    (hPos : aPos.val = pos := by rfl)
    (hS3 : aS3.val = (BitVec.ofNat 64 flags >>> (1 : Nat)) &&& (1 : BitVec 64) := by rfl)
    (hk : ∀ (pos' : BitVec 64) (m' : Mem 64),
      (StepV3BufState buf cap.toNat pos'
        (emitted ++ stepV3FixedU64Bytes (stepV3IsScale3 flags) aMag.val.toNat) ⋆ R) m' →
      wp Γ Q X (k (pos', PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_stepv3_put_u64_fixed" (aBuf, aCap, aPos, aMag, aS3, PUnit.unit) k) m := by
  refine stepV3_wp_call_put_u64_fixed hHas hm hBuf hCap hPos hS3 fun p' m' h' => ?_
  have hEq : decide (((BitVec.ofNat 64 flags >>> (1 : Nat)) &&& (1 : BitVec 64)).toNat ≠ 0) =
      stepV3IsScale3 flags := stepV3_scale3_nat_eq hFl
  rw [hEq] at h'; exact hk p' m' h'

public theorem stepV3_ovf_range_fr {bufPtr : BitVec 64} {cap i n : Nat}
    {emitted : List UInt8} {f : Nat → List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hle : i ≤ n)
    (hm : (StepV3BufState bufPtr cap stepV3Ovf (emitted ++ stepV3RangeBytes i f) ⋆ R) m) :
    (StepV3BufState bufPtr cap stepV3Ovf (emitted ++ stepV3RangeBytes n f) ⋆ R) m := by
  obtain ⟨rest, hEq⟩ := stepV3RangeBytes_prefix_exists hle f
  rw [hEq, ← List.append_assoc]
  exact stepV3BufState_ovf_append (xs := rest) hm

public theorem stepV3_chunk_comma :
    stepV3ChunkBytesLE (44 : BitVec 64).toNat (1 : BitVec 64).toNat = stepV3AsciiBytes "," := by
  decide

public theorem stepV3_wp_put_opt_comma {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {hCmp : Ty.bool = i64.mask} {buf cap pos k : BitVec 64}
    {em : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {kCont : Tup Val [i64] → Expr Val Cont rs}
    (hChunk : Γ.Has "brep_stepv3_put_chunk" brepStepV3PutChunkSpec)
    (hm : (StepV3BufState buf cap.toNat pos em ⋆ R) m)
    (hk : ∀ (posJ : BitVec 64) (mJ : Mem 64),
      (StepV3BufState buf cap.toNat posJ
        (em ++ (if k.toNat = 0 then [] else stepV3AsciiBytes ",")) ⋆ R) mJ →
      wp Γ Q X (kCont (posJ, PUnit.unit)) mJ) :
    wp Γ Q X
      (.group (sig := [[i64]]) (fun _ => Blocks.cons kCont Blocks.nil)
        fun Js =>
        .let_ (Op.mk (sig := [i64, i64]) (.cmp .ne i64 .bool hCmp)
          (Arg.var k, Arg.imm 0, ())) fun p =>
        .jnz (Arg.var p.1)
          (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_chunk"
            (Arg.var buf, Arg.var cap, Arg.var pos, Arg.imm 44, Arg.imm 1, ()) fun p =>
            .jump Js.1 (Arg.var p.1, ()))
          (.jump Js.1 (Arg.var pos, ()))) m := by
  refine wp_join_state1 (fun x : BitVec 64 => x) (fun posJ mJ =>
    (StepV3BufState buf cap.toNat posJ
      (em ++ (if k.toNat = 0 then [] else stepV3AsciiBytes ",")) ⋆ R) mJ) ?_ ?_
  · intro _ posJ mJ hJ; exact hk posJ mJ hJ
  · intro _ hJ
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hNe : k ≠ 0 := by assumption
          have hNeN : k.toNat ≠ 0 := fun h => hNe (BitVec.eq_of_toNat_eq h)
          apply stepV3_wp_call_put_chunk hChunk hm; intro pC mC hC
          apply hJ pC mC; dsimp only [Arg.val] at hC
          rw [ite_eq_right hNeN, ← stepV3_chunk_comma]; exact hC
      · ftactic =>
          have hEq : k = 0 := by assumption
          have hEqN : k.toNat = 0 := by rw [hEq]; rfl
          rw [ite_eq_left hEqN, List.append_nil]; exact hm

public theorem stepV3_wp_call_put_vec3_fr {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aCap aPos aVec aS3 : Arg Val i64} {buf cap pos vecPtr : BitVec 64} {flags : Nat}
    {v : StepV3Vec3Model} {emitted : List UInt8} {mSc m : Mem 64} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv3_put_vec3" brepStepV3PutVec3Spec)
    (hFl : flags ≤ stepV3MaxFlags)
    (hV : StepV3Vec3At vecPtr v mSc)
    (hm : (StepV3BufState buf cap.toNat pos emitted ⋆ (Eq mSc ⋆ R)) m)
    (hBuf : aBuf.val = buf := by rfl) (hCap : aCap.val = cap := by rfl)
    (hPos : aPos.val = pos := by rfl) (hVec : aVec.val = vecPtr := by rfl)
    (hS3 : aS3.val = (BitVec.ofNat 64 flags >>> (1 : Nat)) &&& (1 : BitVec 64) := by rfl)
    (hk : ∀ (pos' : BitVec 64) (m' : Mem 64),
      (StepV3BufState buf cap.toNat pos' (emitted ++ stepV3Vec3Bytes (stepV3IsScale3 flags) v) ⋆
        (Eq mSc ⋆ R)) m' →
      wp Γ Q X (k (pos', PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_stepv3_put_vec3" (aBuf, aCap, aPos, aVec, aS3, PUnit.unit) k) m := by
  have hm' : (StepV3BufState buf cap.toNat pos emitted ⋆ Eq mSc ⋆ R) m := by fperm hm
  refine stepV3_wp_call_put_vec3 hHas (P := Eq mSc) (fun _ heq => heq ▸ hV) hm'
    hBuf hCap hPos hVec hS3 fun p' m' h' => ?_
  have hEq : decide (((BitVec.ofNat 64 flags >>> (1 : Nat)) &&& (1 : BitVec 64)).toNat ≠ 0) =
      stepV3IsScale3 flags := stepV3_scale3_nat_eq hFl
  rw [hEq] at h'; exact hk p' m' (by fperm h')

public theorem stepV3_wp_call_emit_ax2_fr {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aCap aPos aBase aFr aS3 : Arg Val i64} {buf cap pos baseId frPtr : BitVec 64}
    {flags : Nat} {fr : StepV3FrameModel} {emitted : List UInt8} {mSc m : Mem 64}
    {R : Mem 64 → Prop} {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv3_emit_ax2" brepStepV3EmitAx2Spec)
    (hFl : flags ≤ stepV3MaxFlags) (hBaseFit : baseId.toNat + 3 < 2 ^ 64)
    (hFrAt : StepV3FrameAt frPtr fr mSc)
    (hm : (StepV3BufState buf cap.toNat pos emitted ⋆ (Eq mSc ⋆ R)) m)
    (hBuf : aBuf.val = buf := by rfl) (hCap : aCap.val = cap := by rfl)
    (hPos : aPos.val = pos := by rfl) (hBase : aBase.val = baseId := by rfl)
    (hFr : aFr.val = frPtr := by rfl)
    (hS3 : aS3.val = (BitVec.ofNat 64 flags >>> (1 : Nat)) &&& (1 : BitVec 64) := by rfl)
    (hk : ∀ (pos' : BitVec 64) (m' : Mem 64),
      (StepV3BufState buf cap.toNat pos'
        (emitted ++ stepV3Ax2Bytes (stepV3IsScale3 flags) baseId.toNat fr) ⋆ (Eq mSc ⋆ R)) m' →
      wp Γ Q X (k (pos', PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_stepv3_emit_ax2" (aBuf, aCap, aPos, aBase, aFr, aS3, PUnit.unit) k) m := by
  have hm' : (StepV3BufState buf cap.toNat pos emitted ⋆ Eq mSc ⋆ R) m := by fperm hm
  refine stepV3_wp_call_emit_ax2 hHas hBaseFit (P := Eq mSc) (fun _ heq => heq ▸ hFrAt) hm'
    hBuf hCap hPos hBase hFr hS3 fun p' m' h' => ?_
  have hEq : decide (((BitVec.ofNat 64 flags >>> (1 : Nat)) &&& (1 : BitVec 64)).toNat ≠ 0) =
      stepV3IsScale3 flags := stepV3_scale3_nat_eq hFl
  rw [hEq] at h'; exact hk p' m' (by fperm h')

public theorem stepV3_buf_ovf_append_mid {bufPtr : BitVec 64} {cap : Nat}
    {bs xs : List UInt8} {P R : Mem 64 → Prop} {m : Mem 64}
    (hm : (StepV3BufState bufPtr cap stepV3Ovf bs ⋆ P ⋆ R) m) :
    (StepV3BufState bufPtr cap stepV3Ovf (bs ++ xs) ⋆ P ⋆ R) m := by
  have h1 : (StepV3BufState bufPtr cap stepV3Ovf bs ⋆ (P ⋆ R)) m := by fperm hm
  have h2 := stepV3BufState_ovf_append (xs := xs) h1
  fperm h2

public theorem stepV3_range_append_step (em : List UInt8) (k : Nat) (f : Nat → List UInt8) :
    em ++ stepV3RangeBytes k f ++ f k = em ++ stepV3RangeBytes (k + 1) f := by
  rw [List.append_assoc, ← stepV3RangeBytes_succ]

public theorem stepV3_bv64_mul_const_toNat {a : BitVec 64} {c : Nat}
    (h : a.toNat * c < 2 ^ 64) (hc : c < 2 ^ 64) :
    (a * BitVec.ofNat 64 c).toNat = a.toNat * c := by
  rw [BitVec.toNat_mul, stepV3_bv64_ofNat_toNat hc, Nat.mod_eq_of_lt h]

public theorem stepV3_bv64_cpId {v : BitVec 64} (hv : v.toNat ≤ stepV3MaxCount) :
    ((20 : BitVec 64) + v * (2 : BitVec 64)).toNat = stepV3CpId v.toNat := by
  have hM : stepV3MaxCount = 0x03FFFFFF := rfl
  have h2 : (v * (2 : BitVec 64)).toNat = v.toNat * 2 :=
    stepV3_bv64_mul_const_toNat (c := 2) (by omega) (by decide)
  unfold stepV3CpId
  rw [stepV3_bv64_add_toNat (by rw [show (20 : BitVec 64).toNat = 20 from rfl, h2]; omega),
    show (20 : BitVec 64).toNat = 20 from rfl, h2]; omega

public theorem stepV3_bv64_vpId {v : BitVec 64} (hv : v.toNat ≤ stepV3MaxCount) :
    ((20 : BitVec 64) + v * (2 : BitVec 64) + (1 : BitVec 64)).toNat = stepV3VpId v.toNat := by
  have hM : stepV3MaxCount = 0x03FFFFFF := rfl
  have hCp := stepV3_bv64_cpId hv
  unfold stepV3VpId
  rw [stepV3_bv64_add_toNat (by
      rw [hCp, show (1 : BitVec 64).toNat = 1 from rfl]; unfold stepV3CpId; omega),
    hCp, show (1 : BitVec 64).toNat = 1 from rfl]; rfl

public theorem stepV3_bv64_ctrlBase {nv : Nat} (hnv : nv ≤ stepV3MaxCount) :
    ((20 : BitVec 64) + BitVec.ofNat 64 nv * (2 : BitVec 64)).toNat = stepV3CtrlBase nv := by
  have hM : stepV3MaxCount = 0x03FFFFFF := rfl
  have hNv : (BitVec.ofNat 64 nv).toNat = nv := stepV3_bv64_ofNat_toNat (by omega)
  simpa [hNv, stepV3CpId, stepV3CtrlBase] using
    stepV3_bv64_cpId (v := BitVec.ofNat 64 nv) (by omega)

public theorem stepV3_bv64_pcPtBase {nv nc : Nat}
    (hnv : nv ≤ stepV3MaxCount) (hnc : nc ≤ stepV3MaxCount) :
    ((20 : BitVec 64) + BitVec.ofNat 64 nv * (2 : BitVec 64) + BitVec.ofNat 64 nc).toNat =
      stepV3PcPtBase nv nc := by
  have hM : stepV3MaxCount = 0x03FFFFFF := rfl
  have hC := stepV3_bv64_ctrlBase hnv
  have hNc : (BitVec.ofNat 64 nc).toNat = nc := stepV3_bv64_ofNat_toNat (by omega)
  unfold stepV3PcPtBase
  rw [stepV3_bv64_add_toNat (by rw [hC, hNc]; unfold stepV3CtrlBase; omega), hC, hNc]

public theorem stepV3_bv64_pcBase {nv nc np2 : Nat}
    (hnv : nv ≤ stepV3MaxCount) (hnc : nc ≤ stepV3MaxCount) (hnp2 : np2 ≤ stepV3MaxCount) :
    ((20 : BitVec 64) + BitVec.ofNat 64 nv * (2 : BitVec 64) + BitVec.ofNat 64 nc +
      BitVec.ofNat 64 np2).toNat = stepV3PcBase nv nc np2 := by
  have hM : stepV3MaxCount = 0x03FFFFFF := rfl
  have hP2 := stepV3_bv64_pcPtBase hnv hnc
  have hNp2 : (BitVec.ofNat 64 np2).toNat = np2 := stepV3_bv64_ofNat_toNat (by omega)
  unfold stepV3PcBase
  rw [stepV3_bv64_add_toNat (by rw [hP2, hNp2]; unfold stepV3PcPtBase stepV3CtrlBase; omega),
    hP2, hNp2]

public theorem stepV3_bv64_edgeBase {nv nc np2 npc : Nat}
    (hnv : nv ≤ stepV3MaxCount) (hnc : nc ≤ stepV3MaxCount) (hnp2 : np2 ≤ stepV3MaxCount)
    (hnpc : npc ≤ stepV3MaxCount) :
    ((20 : BitVec 64) + BitVec.ofNat 64 nv * (2 : BitVec 64) + BitVec.ofNat 64 nc +
      BitVec.ofNat 64 np2 + BitVec.ofNat 64 npc * (3 : BitVec 64)).toNat =
      stepV3EdgeBase nv nc np2 npc := by
  have hM : stepV3MaxCount = 0x03FFFFFF := rfl
  have hPc := stepV3_bv64_pcBase hnv hnc hnp2
  have h3 : (BitVec.ofNat 64 npc * (3 : BitVec 64)).toNat = npc * 3 := by
    rw [BitVec.toNat_mul, stepV3_bv64_ofNat_toNat (by omega),
      show (3 : BitVec 64).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega)]
  unfold stepV3EdgeBase
  rw [stepV3_bv64_add_toNat (by
      rw [hPc, h3]; unfold stepV3PcBase stepV3PcPtBase stepV3CtrlBase; omega),
    hPc, h3]; omega

public theorem stepV3_bv64_heBase {nv nc np2 npc ne : Nat}
    (hnv : nv ≤ stepV3MaxCount) (hnc : nc ≤ stepV3MaxCount) (hnp2 : np2 ≤ stepV3MaxCount)
    (hnpc : npc ≤ stepV3MaxCount) (hne : ne ≤ stepV3MaxCount) :
    ((20 : BitVec 64) + BitVec.ofNat 64 nv * (2 : BitVec 64) + BitVec.ofNat 64 nc +
      BitVec.ofNat 64 np2 + BitVec.ofNat 64 npc * (3 : BitVec 64) +
      BitVec.ofNat 64 ne * (7 : BitVec 64)).toNat = stepV3HeBase nv nc np2 npc ne := by
  have hM : stepV3MaxCount = 0x03FFFFFF := rfl
  have hE := stepV3_bv64_edgeBase hnv hnc hnp2 hnpc
  have h7 : (BitVec.ofNat 64 ne * (7 : BitVec 64)).toNat = ne * 7 := by
    rw [BitVec.toNat_mul, stepV3_bv64_ofNat_toNat (by omega),
      show (7 : BitVec 64).toNat = 7 from rfl, Nat.mod_eq_of_lt (by omega)]
  unfold stepV3HeBase
  rw [stepV3_bv64_add_toNat (by
      rw [hE, h7]; unfold stepV3EdgeBase stepV3PcBase stepV3PcPtBase stepV3CtrlBase; omega),
    hE, h7]; omega

public theorem stepV3_bv64_loopBase {nv nc np2 npc ne nh : Nat}
    (hnv : nv ≤ stepV3MaxCount) (hnc : nc ≤ stepV3MaxCount) (hnp2 : np2 ≤ stepV3MaxCount)
    (hnpc : npc ≤ stepV3MaxCount) (hne : ne ≤ stepV3MaxCount) (hnh : nh ≤ stepV3MaxCount) :
    ((20 : BitVec 64) + BitVec.ofNat 64 nv * (2 : BitVec 64) + BitVec.ofNat 64 nc +
      BitVec.ofNat 64 np2 + BitVec.ofNat 64 npc * (3 : BitVec 64) +
      BitVec.ofNat 64 ne * (7 : BitVec 64) + BitVec.ofNat 64 nh).toNat =
      stepV3LoopBase nv nc np2 npc ne nh := by
  have hM : stepV3MaxCount = 0x03FFFFFF := rfl
  have hH := stepV3_bv64_heBase hnv hnc hnp2 hnpc hne
  have hNh : (BitVec.ofNat 64 nh).toNat = nh := stepV3_bv64_ofNat_toNat (by omega)
  unfold stepV3LoopBase
  rw [stepV3_bv64_add_toNat (by
      rw [hH, hNh]
      unfold stepV3HeBase stepV3EdgeBase stepV3PcBase stepV3PcPtBase stepV3CtrlBase; omega),
    hH, hNh]

public theorem stepV3_bv64_faceBase {nv nc np2 npc ne nh nl : Nat}
    (hnv : nv ≤ stepV3MaxCount) (hnc : nc ≤ stepV3MaxCount) (hnp2 : np2 ≤ stepV3MaxCount)
    (hnpc : npc ≤ stepV3MaxCount) (hne : ne ≤ stepV3MaxCount) (hnh : nh ≤ stepV3MaxCount)
    (hnl : nl ≤ stepV3MaxCount) :
    ((20 : BitVec 64) + BitVec.ofNat 64 nv * (2 : BitVec 64) + BitVec.ofNat 64 nc +
      BitVec.ofNat 64 np2 + BitVec.ofNat 64 npc * (3 : BitVec 64) +
      BitVec.ofNat 64 ne * (7 : BitVec 64) + BitVec.ofNat 64 nh +
      BitVec.ofNat 64 nl * (2 : BitVec 64)).toNat =
      stepV3FaceBase nv nc np2 npc ne nh nl := by
  have hM : stepV3MaxCount = 0x03FFFFFF := rfl
  have hL := stepV3_bv64_loopBase hnv hnc hnp2 hnpc hne hnh
  have h2 : (BitVec.ofNat 64 nl * (2 : BitVec 64)).toNat = nl * 2 := by
    rw [BitVec.toNat_mul, stepV3_bv64_ofNat_toNat (by omega),
      show (2 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
  unfold stepV3FaceBase
  rw [stepV3_bv64_add_toNat (by
      rw [hL, h2]
      unfold stepV3LoopBase stepV3HeBase stepV3EdgeBase stepV3PcBase stepV3PcPtBase stepV3CtrlBase
      omega),
    hL, h2]; omega

public theorem stepV3_bv64_shellBase {nv nc np2 npc ne nh nl nf : Nat}
    (hnv : nv ≤ stepV3MaxCount) (hnc : nc ≤ stepV3MaxCount) (hnp2 : np2 ≤ stepV3MaxCount)
    (hnpc : npc ≤ stepV3MaxCount) (hne : ne ≤ stepV3MaxCount) (hnh : nh ≤ stepV3MaxCount)
    (hnl : nl ≤ stepV3MaxCount) (hnf : nf ≤ stepV3MaxCount) :
    ((20 : BitVec 64) + BitVec.ofNat 64 nv * (2 : BitVec 64) + BitVec.ofNat 64 nc +
      BitVec.ofNat 64 np2 + BitVec.ofNat 64 npc * (3 : BitVec 64) +
      BitVec.ofNat 64 ne * (7 : BitVec 64) + BitVec.ofNat 64 nh +
      BitVec.ofNat 64 nl * (2 : BitVec 64) + BitVec.ofNat 64 nf * (6 : BitVec 64)).toNat =
      stepV3ShellBase nv nc np2 npc ne nh nl nf := by
  have hM : stepV3MaxCount = 0x03FFFFFF := rfl
  have hF := stepV3_bv64_faceBase hnv hnc hnp2 hnpc hne hnh hnl
  have h6 : (BitVec.ofNat 64 nf * (6 : BitVec 64)).toNat = nf * 6 := by
    rw [BitVec.toNat_mul, stepV3_bv64_ofNat_toNat (by omega),
      show (6 : BitVec 64).toNat = 6 from rfl, Nat.mod_eq_of_lt (by omega)]
  unfold stepV3ShellBase
  rw [stepV3_bv64_add_toNat (by
      rw [hF, h6]
      unfold stepV3FaceBase stepV3LoopBase stepV3HeBase stepV3EdgeBase
        stepV3PcBase stepV3PcPtBase stepV3CtrlBase
      omega),
    hF, h6]; omega

public theorem stepV3_bv64_solidBase {nv nc np2 npc ne nh nl nf nsh : Nat}
    (hnv : nv ≤ stepV3MaxCount) (hnc : nc ≤ stepV3MaxCount) (hnp2 : np2 ≤ stepV3MaxCount)
    (hnpc : npc ≤ stepV3MaxCount) (hne : ne ≤ stepV3MaxCount) (hnh : nh ≤ stepV3MaxCount)
    (hnl : nl ≤ stepV3MaxCount) (hnf : nf ≤ stepV3MaxCount) (hnsh : nsh ≤ stepV3MaxCount) :
    ((20 : BitVec 64) + BitVec.ofNat 64 nv * (2 : BitVec 64) + BitVec.ofNat 64 nc +
      BitVec.ofNat 64 np2 + BitVec.ofNat 64 npc * (3 : BitVec 64) +
      BitVec.ofNat 64 ne * (7 : BitVec 64) + BitVec.ofNat 64 nh +
      BitVec.ofNat 64 nl * (2 : BitVec 64) + BitVec.ofNat 64 nf * (6 : BitVec 64) +
      BitVec.ofNat 64 nsh * (2 : BitVec 64)).toNat =
      stepV3SolidBase nv nc np2 npc ne nh nl nf nsh := by
  have hM : stepV3MaxCount = 0x03FFFFFF := rfl
  have hSh := stepV3_bv64_shellBase hnv hnc hnp2 hnpc hne hnh hnl hnf
  have h2 : (BitVec.ofNat 64 nsh * (2 : BitVec 64)).toNat = nsh * 2 := by
    rw [BitVec.toNat_mul, stepV3_bv64_ofNat_toNat (by omega),
      show (2 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
  unfold stepV3SolidBase
  rw [stepV3_bv64_add_toNat (by
      rw [hSh, h2]
      unfold stepV3ShellBase stepV3FaceBase stepV3LoopBase stepV3HeBase stepV3EdgeBase
        stepV3PcBase stepV3PcPtBase stepV3CtrlBase
      omega),
    hSh, h2]; omega

public theorem stepV3_wp_call_emit_verts_pts {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aDesc aBuf aCap aPos : Arg Val i64} {descPtr buf cap pos : BitVec 64}
    {sc : StepV3SceneModel} {emitted : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv3_emit_verts_pts" brepStepV3EmitVertsPtsSpec)
    (hValid : StepV3SceneValid sc)
    (hm : (StepV3BufState buf cap.toNat pos emitted ⋆ StepV3SceneLiveAt descPtr sc ⋆ R) m)
    (hDesc : aDesc.val = descPtr := by rfl) (hBuf : aBuf.val = buf := by rfl)
    (hCap : aCap.val = cap := by rfl) (hPos : aPos.val = pos := by rfl)
    (hk : ∀ (pos' : BitVec 64) (m' : Mem 64),
      (StepV3BufState buf cap.toNat pos' (emitted ++ stepV3VertsPtsBytes sc) ⋆
        StepV3SceneLiveAt descPtr sc ⋆ R) m' →
      wp Γ Q X (k (pos', PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
      "brep_stepv3_emit_verts_pts" (aDesc, aBuf, aCap, aPos, PUnit.unit) k) m := by
  refine ⟨fun (pos', _) m' => (StepV3BufState buf cap.toNat pos'
      (emitted ++ stepV3VertsPtsBytes sc) ⋆ StepV3SceneLiveAt descPtr sc ⋆ R) m', X, ?_,
    fun (pos', _) m' h' => hk pos' m' h', fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X; dsimp only [brepStepV3EmitVertsPtsSpec, vals]
  rw [hDesc, hBuf, hCap, hPos]; exact ⟨sc, emitted, R, hValid, hm, fun _ _ h' => h'⟩

public theorem stepV3_wp_call_emit_pcurves {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aDesc aBuf aCap aPos : Arg Val i64} {descPtr buf cap pos : BitVec 64}
    {sc : StepV3SceneModel} {emitted : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv3_emit_pcurves" brepStepV3EmitPcurvesSpec)
    (hValid : StepV3SceneValid sc)
    (hm : (StepV3BufState buf cap.toNat pos emitted ⋆ StepV3SceneLiveAt descPtr sc ⋆ R) m)
    (hDesc : aDesc.val = descPtr := by rfl) (hBuf : aBuf.val = buf := by rfl)
    (hCap : aCap.val = cap := by rfl) (hPos : aPos.val = pos := by rfl)
    (hk : ∀ (pos' : BitVec 64) (m' : Mem 64),
      (StepV3BufState buf cap.toNat pos' (emitted ++ stepV3PcurvesBytes sc) ⋆
        StepV3SceneLiveAt descPtr sc ⋆ R) m' →
      wp Γ Q X (k (pos', PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
      "brep_stepv3_emit_pcurves" (aDesc, aBuf, aCap, aPos, PUnit.unit) k) m := by
  refine ⟨fun (pos', _) m' => (StepV3BufState buf cap.toNat pos'
      (emitted ++ stepV3PcurvesBytes sc) ⋆ StepV3SceneLiveAt descPtr sc ⋆ R) m', X, ?_,
    fun (pos', _) m' h' => hk pos' m' h', fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X; dsimp only [brepStepV3EmitPcurvesSpec, vals]
  rw [hDesc, hBuf, hCap, hPos]; exact ⟨sc, emitted, R, hValid, hm, fun _ _ h' => h'⟩

public theorem stepV3_wp_call_emit_edge_bspline {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aDesc aEi aBuf aCap aPos : Arg Val i64} {descPtr eiBv buf cap pos : BitVec 64}
    {sc : StepV3SceneModel} {emitted : List UInt8} {mSc m : Mem 64} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv3_emit_edge_bspline" brepStepV3EmitEdgeBSplineSpec)
    (hValid : StepV3SceneValid sc) (hEi : eiBv.toNat < sc.edges.length)
    (hKind : (sc.edges.getD eiBv.toNat default).curveKind = stepV3CurveBSpline)
    (hmSc : StepV3SceneLiveAt descPtr sc mSc)
    (hm : (StepV3BufState buf cap.toNat pos emitted ⋆ (Eq mSc ⋆ R)) m)
    (hDesc : aDesc.val = descPtr := by rfl) (hEiEq : aEi.val = eiBv := by rfl)
    (hBuf : aBuf.val = buf := by rfl) (hCap : aCap.val = cap := by rfl)
    (hPos : aPos.val = pos := by rfl)
    (hk : ∀ (pos' : BitVec 64) (m' : Mem 64),
      (StepV3BufState buf cap.toNat pos' (emitted ++ stepV3EdgeBSplineBytes sc eiBv.toNat) ⋆
        (Eq mSc ⋆ R)) m' →
      wp Γ Q X (k (pos', PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_stepv3_emit_edge_bspline" (aDesc, aEi, aBuf, aCap, aPos, PUnit.unit) k) m := by
  refine ⟨fun (pos', _) m' => (StepV3BufState buf cap.toNat pos'
      (emitted ++ stepV3EdgeBSplineBytes sc eiBv.toNat) ⋆ (Eq mSc ⋆ R)) m',
    X, ?_, fun (pos', _) m' h' => hk pos' m' h', fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X; dsimp only [brepStepV3EmitEdgeBSplineSpec, vals]
  rw [hDesc, hEiEq, hBuf, hCap, hPos]
  exact ⟨sc, emitted, Eq mSc, R, hValid, hEi, hKind, fun _ heq => heq ▸ hmSc,
    by fperm hm, fun _ _ h' => by fperm h'⟩

public theorem stepV3_wp_call_emit_edge_rat_bspline {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : XPost} {aDesc aEi aBuf aCap aPos : Arg Val i64} {descPtr eiBv buf cap pos : BitVec 64}
    {sc : StepV3SceneModel} {emitted : List UInt8} {mSc m : Mem 64} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv3_emit_edge_rat_bspline" brepStepV3EmitEdgeRatBSplineSpec)
    (hValid : StepV3SceneValid sc) (hEi : eiBv.toNat < sc.edges.length)
    (hKind : (sc.edges.getD eiBv.toNat default).curveKind = stepV3CurveRatBSpline)
    (hmSc : StepV3SceneLiveAt descPtr sc mSc)
    (hm : (StepV3BufState buf cap.toNat pos emitted ⋆ (Eq mSc ⋆ R)) m)
    (hDesc : aDesc.val = descPtr := by rfl) (hEiEq : aEi.val = eiBv := by rfl)
    (hBuf : aBuf.val = buf := by rfl) (hCap : aCap.val = cap := by rfl)
    (hPos : aPos.val = pos := by rfl)
    (hk : ∀ (pos' : BitVec 64) (m' : Mem 64),
      (StepV3BufState buf cap.toNat pos' (emitted ++ stepV3EdgeRatBSplineBytes sc eiBv.toNat) ⋆
        (Eq mSc ⋆ R)) m' →
      wp Γ Q X (k (pos', PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_stepv3_emit_edge_rat_bspline" (aDesc, aEi, aBuf, aCap, aPos, PUnit.unit) k) m := by
  refine ⟨fun (pos', _) m' => (StepV3BufState buf cap.toNat pos'
      (emitted ++ stepV3EdgeRatBSplineBytes sc eiBv.toNat) ⋆ (Eq mSc ⋆ R)) m',
    X, ?_, fun (pos', _) m' h' => hk pos' m' h', fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X; dsimp only [brepStepV3EmitEdgeRatBSplineSpec, vals]
  rw [hDesc, hEiEq, hBuf, hCap, hPos]
  exact ⟨sc, emitted, Eq mSc, R, hValid, hEi, hKind, fun _ heq => heq ▸ hmSc,
    by fperm hm, fun _ _ h' => by fperm h'⟩

public theorem stepV3_wp_call_emit_edge_one {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aDesc aEi aBuf aCap aPos : Arg Val i64} {descPtr eiBv buf cap pos : BitVec 64}
    {sc : StepV3SceneModel} {emitted : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv3_emit_edge_one" brepStepV3EmitEdgeOneSpec)
    (hValid : StepV3SceneValid sc) (hEi : eiBv.toNat < sc.edges.length)
    (hm : (StepV3BufState buf cap.toNat pos emitted ⋆ StepV3SceneLiveAt descPtr sc ⋆ R) m)
    (hDesc : aDesc.val = descPtr := by rfl) (hEiEq : aEi.val = eiBv := by rfl)
    (hBuf : aBuf.val = buf := by rfl) (hCap : aCap.val = cap := by rfl)
    (hPos : aPos.val = pos := by rfl)
    (hk : ∀ (pos' : BitVec 64) (m' : Mem 64),
      (StepV3BufState buf cap.toNat pos' (emitted ++ stepV3EdgeOneBytes sc eiBv.toNat) ⋆
        StepV3SceneLiveAt descPtr sc ⋆ R) m' →
      wp Γ Q X (k (pos', PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_stepv3_emit_edge_one" (aDesc, aEi, aBuf, aCap, aPos, PUnit.unit) k) m := by
  refine ⟨fun (pos', _) m' => (StepV3BufState buf cap.toNat pos'
      (emitted ++ stepV3EdgeOneBytes sc eiBv.toNat) ⋆ StepV3SceneLiveAt descPtr sc ⋆ R) m',
    X, ?_, fun (pos', _) m' h' => hk pos' m' h', fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X; dsimp only [brepStepV3EmitEdgeOneSpec, vals]
  rw [hDesc, hEiEq, hBuf, hCap, hPos]; exact ⟨sc, emitted, R, hValid, hEi, hm, fun _ _ h' => h'⟩

public theorem stepV3_wp_call_emit_edges_hes_loops {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : XPost} {aDesc aBuf aCap aPos : Arg Val i64} {descPtr buf cap pos : BitVec 64}
    {sc : StepV3SceneModel} {emitted : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv3_emit_edges_hes_loops" brepStepV3EmitEdgesHesLoopsSpec)
    (hValid : StepV3SceneValid sc)
    (hm : (StepV3BufState buf cap.toNat pos emitted ⋆ StepV3SceneLiveAt descPtr sc ⋆ R) m)
    (hDesc : aDesc.val = descPtr := by rfl) (hBuf : aBuf.val = buf := by rfl)
    (hCap : aCap.val = cap := by rfl) (hPos : aPos.val = pos := by rfl)
    (hk : ∀ (pos' : BitVec 64) (m' : Mem 64),
      (StepV3BufState buf cap.toNat pos' (emitted ++ stepV3EdgesHesLoopsBytes sc) ⋆
        StepV3SceneLiveAt descPtr sc ⋆ R) m' →
      wp Γ Q X (k (pos', PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
      "brep_stepv3_emit_edges_hes_loops" (aDesc, aBuf, aCap, aPos, PUnit.unit) k) m := by
  refine ⟨fun (pos', _) m' => (StepV3BufState buf cap.toNat pos'
      (emitted ++ stepV3EdgesHesLoopsBytes sc) ⋆ StepV3SceneLiveAt descPtr sc ⋆ R) m',
    X, ?_, fun (pos', _) m' h' => hk pos' m' h', fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X; dsimp only [brepStepV3EmitEdgesHesLoopsSpec, vals]
  rw [hDesc, hBuf, hCap, hPos]; exact ⟨sc, emitted, R, hValid, hm, fun _ _ h' => h'⟩

/-! ## 2. Packed ASCII Chunk Identities -/

private theorem stepV3_c_cp_gv (tl : List UInt8) :
    stepV3ChunkBytesLE (0x495345545241433D : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x544E494F505F4E41 : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x0000005F76672728 : BitVec 64).toNat (5 : BitVec 64).toNat ++ tl)) =
    stepV3AsciiBytes "=CARTESIAN_POINT('gv_" ++ tl := by
  rw [← List.append_assoc, ← List.append_assoc]; rfl

private theorem stepV3_c_vp (tl : List UInt8) :
    stepV3ChunkBytesLE (0x5F5845545245563D : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x762728544E494F50 : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x0000000000005F70 : BitVec 64).toNat (2 : BitVec 64).toNat ++ tl)) =
    stepV3AsciiBytes "=VERTEX_POINT('vp_" ++ tl := by
  rw [← List.append_assoc, ← List.append_assoc]; rfl

private theorem stepV3_c_cp_empty (tl : List UInt8) :
    stepV3ChunkBytesLE (0x495345545241433D : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x544E494F505F4E41 : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x000000002C272728 : BitVec 64).toNat (4 : BitVec 64).toNat ++ tl)) =
    stepV3AsciiBytes "=CARTESIAN_POINT(''," ++ tl := by
  rw [← List.append_assoc, ← List.append_assoc]; rfl

private theorem stepV3_c_cp_2d (tl : List UInt8) :
    stepV3ChunkBytesLE (0x495345545241433D : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x544E494F505F4E41 : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x000000282C272728 : BitVec 64).toNat (5 : BitVec 64).toNat ++ tl)) =
    stepV3AsciiBytes "=CARTESIAN_POINT('',(" ++ tl := by
  rw [← List.append_assoc, ← List.append_assoc]; rfl

public theorem stepV3_c_qc :
    stepV3ChunkBytesLE (0x0000000000002C27 : BitVec 64).toNat (2 : BitVec 64).toNat =
    stepV3AsciiBytes "'," := by decide

public theorem stepV3_c_end1 :
    stepV3ChunkBytesLE (0x00000000000A3B29 : BitVec 64).toNat (3 : BitVec 64).toNat =
    stepV3AsciiBytes ");\n" := by decide

public theorem stepV3_c_end2 :
    stepV3ChunkBytesLE (0x000000000A3B2929 : BitVec 64).toNat (4 : BitVec 64).toNat =
    stepV3AsciiBytes "));\n" := by decide

private theorem stepV3_c_bs_empty (tl : List UInt8) :
    stepV3ChunkBytesLE (0x4E494C50535F423D : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x5F45565255435F45 : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x4F4E4B5F48544957 : BitVec 64).toNat (8 : BitVec 64).toNat ++
    (stepV3ChunkBytesLE (0x00002C2727285354 : BitVec 64).toNat (6 : BitVec 64).toNat ++ tl))) =
    stepV3AsciiBytes "=B_SPLINE_CURVE_WITH_KNOTS(''," ++ tl := by
  rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc]; rfl

public theorem stepV3_c_bs_gc (tl : List UInt8) :
    stepV3ChunkBytesLE (0x4E494C50535F423D : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x5F45565255435F45 : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x4F4E4B5F48544957 : BitVec 64).toNat (8 : BitVec 64).toNat ++
    (stepV3ChunkBytesLE (0x005F636727285354 : BitVec 64).toNat (7 : BitVec 64).toNat ++ tl))) =
    stepV3AsciiBytes "=B_SPLINE_CURVE_WITH_KNOTS('gc_" ++ tl := by
  rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc]; rfl

public theorem stepV3_c_cparen :
    stepV3ChunkBytesLE (0x000000000000282C : BitVec 64).toNat (2 : BitVec 64).toNat =
    stepV3AsciiBytes ",(" := by decide

public theorem stepV3_c_bs_mid :
    stepV3ChunkBytesLE (0x4550534E552E2C29 : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x2C2E444549464943 : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x2C2E462E2C2E462E : BitVec 64).toNat (8 : BitVec 64).toNat ++
    stepV3ChunkBytesLE (0x0000000000000028 : BitVec 64).toNat (1 : BitVec 64).toNat)) =
    stepV3AsciiBytes "),.UNSPECIFIED.,.F.,.F.,(" := by decide

public theorem stepV3_c_pcp :
    stepV3ChunkBytesLE (0x0000000000282C29 : BitVec 64).toNat (3 : BitVec 64).toNat =
    stepV3AsciiBytes "),(" := by decide

public theorem stepV3_c_bs_tail (tl : List UInt8) :
    stepV3ChunkBytesLE (0x4550534E552E2C29 : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x292E444549464943 : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x0000000000000A3B : BitVec 64).toNat (2 : BitVec 64).toNat ++ tl)) =
    stepV3AsciiBytes "),.UNSPECIFIED.);\n" ++ tl := by
  rw [← List.append_assoc, ← List.append_assoc]; rfl

private theorem stepV3_c_dr_hdr (tl : List UInt8) :
    stepV3ChunkBytesLE (0x54494E494645443D : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x45525F4C414E4F49 : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x41544E4553455250 : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x2C2727284E4F4954 : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (40 : BitVec 64).toNat (1 : BitVec 64).toNat ++ tl)))) =
    stepV3AsciiBytes "=DEFINITIONAL_REPRESENTATION('',(" ++ tl := by
  rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc]; rfl

private theorem stepV3_c_dr_tail :
    stepV3ChunkBytesLE (0x0A3B293831232C29 : BitVec 64).toNat (8 : BitVec 64).toNat =
    stepV3AsciiBytes "),#18);\n" := by decide

private theorem stepV3_c_pc_hdr (tl : List UInt8) :
    stepV3ChunkBytesLE (0x284556525543503D : BitVec 64).toNat (8 : BitVec 64).toNat ++
    (stepV3ChunkBytesLE (0x00000000002C2727 : BitVec 64).toNat (3 : BitVec 64).toNat ++ tl) =
    stepV3AsciiBytes "=PCURVE(''," ++ tl := by
  rw [← List.append_assoc]; rfl

public theorem stepV3_c_rat_hdr (tl : List UInt8) :
    stepV3ChunkBytesLE (0x45444E554F42283D : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x2845565255435F44 : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x4E494C50535F4229 : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x2845565255435F45 : BitVec 64).toNat 8 ++ tl))) =
    stepV3AsciiBytes "=(BOUNDED_CURVE()B_SPLINE_CURVE(" ++ tl := by
  rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc]; rfl

public theorem stepV3_c_rat_mid1 :
    stepV3ChunkBytesLE (0x4550534E552E2C29 : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x2C2E444549464943 : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x292E462E2C2E462E : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x454E494C50535F42 : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x575F45565255435F : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x544F4E4B5F485449 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x0000000000282853 : BitVec 64).toNat (3 : BitVec 64).toNat))))) =
    stepV3AsciiBytes "),.UNSPECIFIED.,.F.,.F.)B_SPLINE_CURVE_WITH_KNOTS((" := by decide

public theorem stepV3_c_rat_mid2 :
    stepV3ChunkBytesLE (0x4550534E552E2C29 : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x292E444549464943 : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x4729284556525543 : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x43495254454D4F45 : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x455345525045525F : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x5F4E4F495441544E : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x415229284D455449 : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x425F4C414E4F4954 : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x5F454E494C50535F : BitVec 64).toNat (8 : BitVec 64).toNat ++
    stepV3ChunkBytesLE (0x0028284556525543 : BitVec 64).toNat (7 : BitVec 64).toNat)))))))) =
    stepV3AsciiBytes
      "),.UNSPECIFIED.)CURVE()GEOMETRIC_REPRESENTATION_ITEM()RATIONAL_B_SPLINE_CURVE((" := by
  decide

public theorem stepV3_c_rat_tail1 (tl : List UInt8) :
    stepV3ChunkBytesLE (0x5345525045522929 : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x4E4F495441544E45 : BitVec 64).toNat 8 ++
    (stepV3ChunkBytesLE (0x6727284D4554495F : BitVec 64).toNat (8 : BitVec 64).toNat ++
    (stepV3ChunkBytesLE (0x0000000000005F63 : BitVec 64).toNat (2 : BitVec 64).toNat ++ tl))) =
    stepV3AsciiBytes "))REPRESENTATION_ITEM('gc_" ++ tl := by
  rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc]; rfl

public theorem stepV3_c_rat_tail2 :
    stepV3ChunkBytesLE (0x0000000A3B292927 : BitVec 64).toNat (5 : BitVec 64).toNat =
    stepV3AsciiBytes "'));\n" := by decide

/-! ## 3. Function `23`: `brep_stepv3_emit_verts_pts_wp` -/

/-- 23. `brep_stepv3_emit_verts_pts_wp` (Tiers 1..3). -/
public theorem brep_stepv3_emit_verts_pts_wp (Γ : Env)
    (hChunk : Γ.Has "brep_stepv3_put_chunk" brepStepV3PutChunkSpec)
    (hStr16 : Γ.Has "brep_stepv3_put_str16" brepStepV3PutStr16Spec)
    (hU64 : Γ.Has "brep_stepv3_put_u64" brepStepV3PutU64Spec)
    (hFix : Γ.Has "brep_stepv3_put_fixed" brepStepV3PutFixedSpec)
    (hRef : Γ.Has "brep_stepv3_put_ref" brepStepV3PutRefSpec)
    (hVec3 : Γ.Has "brep_stepv3_put_vec3" brepStepV3PutVec3Spec) :
    ∀ xs m Q X, brepStepV3EmitVertsPtsSpec xs m Q X →
      Func.wp Γ brep_stepv3_emit_verts_pts.body xs m Q X := by
  dsimp [brep_stepv3_emit_verts_pts]
  rintro ⟨descPtr, bufPtr, capBv, posBv, ⟨⟩⟩ m Q X ⟨sc, emitted, R, hValid, hm, hQ⟩
  obtain ⟨mSc, hmSc, hmF⟩ := stepV3Scene_freeze hm
  have hCnts := hValid.1.1.1
  have hFlMax : sc.flags ≤ stepV3MaxFlags := hCnts.1
  have hNvMax : sc.verts.length ≤ stepV3MaxCount := hCnts.2.2.1
  have hNcMax : sc.ctrlPts.length ≤ stepV3MaxCount := hCnts.2.2.2.1
  have hNp2Max : sc.pcurvePts.length ≤ stepV3MaxCount := hCnts.2.2.2.2.2.1
  have hnv64 := stepV3_lt64_of_le_max hNvMax
  have hnc64 := stepV3_lt64_of_le_max hNcMax
  have hnp264 := stepV3_lt64_of_le_max hNp2Max
  have hM : stepV3MaxCount = 0x03FFFFFF := rfl
  rcases hmSc.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _,
    vP, cP, _, p2P, _, _, _, _, _, _, _,
    lvP, lnv, lcP, lnc, _, _, lp2P, lnp2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, lfl,
    hVaF, hCaF, _, hP2aF, _, _, _, _, _, _, _⟩
  rcases hmSc.2 with ⟨vP', cP', _, p2P', _, _, _, _, _, _, _,
    lvP', hvNz, lcP', hcNz, _, _, lp2P', hp2Nz, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have hVP : vP' = vP := Option.some.inj (lvP'.symm.trans lvP); subst vP'
  have hCP : cP' = cP := Option.some.inj (lcP'.symm.trans lcP); subst cP'
  have hP2P : p2P' = p2P := Option.some.inj (lp2P'.symm.trans lp2P); subst p2P'
  have hVa := hVaF hvNz
  clear hCnts hValid hvNz lvP' lcP' lp2P' hVaF
  let s3 := stepV3IsScale3 sc.flags
  let fV : Nat → List UInt8 := fun i => stepV3VertOneBytes s3 i (sc.verts.getD i default)
  let fC : Nat → List UInt8 := fun c =>
    stepV3RefBytes (stepV3CtrlCpId sc.verts.length c) ++ stepV3AsciiBytes "=CARTESIAN_POINT(''," ++
      stepV3Vec3Bytes s3 (sc.ctrlPts.getD c default).pt ++ stepV3AsciiBytes ");\n"
  let fP2 : Nat → List UInt8 := fun q =>
    let p2 := sc.pcurvePts.getD q default
    stepV3RefBytes (stepV3PcPtId sc.verts.length sc.ctrlPts.length q) ++
      stepV3AsciiBytes "=CARTESIAN_POINT('',(" ++ stepV3FixedI64Bytes s3 p2.uS ++
      stepV3AsciiBytes "," ++ stepV3FixedI64Bytes s3 p2.vS ++ stepV3AsciiBytes "));\n"
  dsimp only [Func.wp, brep_stepv3_emit_verts_pts_body]
  sym =>
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lfl)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lvP)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lnv)
    fsteps_nogrp
    ftactic =>
      clear lfl lvP lnv
      floop_inv
        (inv := fun (pos, i, ()) ml => i.toNat ≤ sc.verts.length ∧
          (StepV3BufState bufPtr capBv.toNat pos (emitted ++ stepV3RangeBytes i.toNat fV) ⋆
            (Eq mSc ⋆ R)) ml)
        (μ := fun (_, i, ()) => sc.verts.length - i.toNat)
      · fjump; refine ⟨Nat.zero_le _, ?_⟩; simpa [stepV3RangeBytes] using hmF
      · rename_i ml ihI hiLe hmL
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hiLt := stepV3_bv_lt_ofNat (by assumption) hnv64
              have hV := hVa.2 i.toNat hiLt; rw [← stepV3_bv64_mul_eq vP i 32] at hV
              have hCp := stepV3_bv64_cpId (v := i) (by omega)
              have hVp := stepV3_bv64_vpId (v := i) (by omega)
              apply stepV3_wp_call_put_ref hRef hmL; intro p1 m1 h1
              apply stepV3_wp_call_put_str16 hStr16 h1; intro p2 m2 h2
              apply stepV3_wp_call_put_chunk hChunk h2; intro p3 m3 h3
              apply stepV3_wp_call_put_u64 hU64 h3; intro p4 m4 h4
              apply stepV3_wp_call_put_chunk hChunk h4; intro p5 m5 h5
              sym =>
                fsteps_nogrp
                ftactic =>
                  apply stepV3_wp_call_put_vec3_fr hVec3 hFlMax hV.2.2 h5; intro p6 m6 h6
                  apply stepV3_wp_call_put_chunk hChunk h6; intro p7 m7 h7
                  apply stepV3_wp_call_put_ref hRef h7; intro p8 m8 h8
                  apply stepV3_wp_call_put_str16 hStr16 h8; intro p9 m9 h9
                  apply stepV3_wp_call_put_chunk hChunk h9; intro p10 m10 h10
                  apply stepV3_wp_call_put_u64 hU64 h10; intro p11 m11 h11
                  apply stepV3_wp_call_put_chunk hChunk h11; intro p12 m12 h12
                  apply stepV3_wp_call_put_ref hRef h12; intro p13 m13 h13
                  apply stepV3_wp_call_put_chunk hChunk h13; intro p14 m14 h14
                  have h14' : (StepV3BufState bufPtr capBv.toNat p14
                      (emitted ++ stepV3RangeBytes (i.toNat + 1) fV) ⋆ (Eq mSc ⋆ R)) m14 := by
                    dsimp only [Arg.val] at h14
                    rw [hCp, hVp] at h14
                    rw [← stepV3_range_append_step]
                    have hOne : fV i.toNat =
                        stepV3RefBytes (stepV3CpId i.toNat) ++
                        stepV3AsciiBytes "=CARTESIAN_POINT('gv_" ++ stepV3DecNatBytes i.toNat ++
                        stepV3AsciiBytes "'," ++
                        stepV3Vec3Bytes (stepV3IsScale3 sc.flags) (sc.verts[i.toNat]'hiLt).pt ++
                        stepV3AsciiBytes ");\n" ++
                        stepV3RefBytes (stepV3VpId i.toNat) ++
                        stepV3AsciiBytes "=VERTEX_POINT('vp_" ++ stepV3DecNatBytes i.toNat ++
                        stepV3AsciiBytes "'," ++ stepV3RefBytes (stepV3CpId i.toNat) ++
                        stepV3AsciiBytes ");\n" := by
                      dsimp only [fV, s3]; rw [stepV3GetD_eq_getElem sc.verts i.toNat hiLt]
                      unfold stepV3VertOneBytes; rfl
                    rw [hOne]
                    simpa only [List.append_assoc, stepV3_c_cp_gv, stepV3_c_vp, stepV3_c_qc,
                      stepV3_c_end1] using h14
                  clear h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
                  have hi1 := stepV3_bv64_succ_lt hnv64 hiLt
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hOvf : p14 = stepV3Ovf := by assumption
                        subst hOvf; refine stepV3Scene_thaw hmSc ?_
                        have hA := stepV3_ovf_range_fr (by omega : i.toNat + 1 ≤ sc.verts.length)
                          h14'
                        have hB := stepV3BufState_ovf_append (xs := stepV3RangeBytes
                          sc.ctrlPts.length fC ++ stepV3RangeBytes sc.pcurvePts.length fP2) hA
                        dsimp only [fV, fC, fP2, s3] at hB
                        unfold stepV3VertsPtsBytes; dsimp only
                        rw [← show stepV3Ovf = (18446744073709551615 : BitVec 64) from rfl]
                        simpa only [List.append_assoc] using hB
                    · ftactic =>
                        change sc.verts.length - (i + 1).toNat < sc.verts.length - i.toNat
                        rw [hi1]; exact stepV3_meas_step hiLt
                    · ftactic =>
                        refine ⟨by rw [hi1]; exact hiLt, ?_⟩; rw [hi1]; exact h14'
          · ftactic =>
              have hiEnd := stepV3_bv_eq_of_not_lt hiLe (by assumption) hnv64
              rw [hiEnd] at hmL; clear hiLe hiEnd ihI hVa
              let emV := emitted ++ stepV3RangeBytes sc.verts.length fV
              sym =>
                fsteps_nogrp
                ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmL lcP)
                fsteps_nogrp
                ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmL lnc)
                fsteps_nogrp
                ftactic =>
                  clear lcP lnc
                  floop_inv
                    (inv := fun (pos, c, ()) ml2 => c.toNat ≤ sc.ctrlPts.length ∧
                      (StepV3BufState bufPtr capBv.toNat pos
                        (emV ++ stepV3RangeBytes c.toNat fC) ⋆ (Eq mSc ⋆ R)) ml2)
                    (μ := fun (_, c, ()) => sc.ctrlPts.length - c.toNat)
                  · fjump; refine ⟨Nat.zero_le _, ?_⟩
                    change (StepV3BufState bufPtr capBv.toNat _ (emV ++ []) ⋆ _) _
                    rw [List.append_nil]; exact hmL
                  · rename_i ml2 ihC hcLe hmC
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hcLt := stepV3_bv_lt_ofNat (by assumption) hnc64
                          have hCa := hCaF (hcNz (by omega))
                          have hC := hCa.2 c.toNat hcLt; rw [← stepV3_bv64_mul_eq cP c 32] at hC
                          have hId : ((20 : BitVec 64) + BitVec.ofNat 64 sc.verts.length *
                              (2 : BitVec 64) + c).toNat = stepV3CtrlCpId sc.verts.length c.toNat
                              := by
                            have hB := stepV3_bv64_ctrlBase hNvMax
                            unfold stepV3CtrlCpId
                            rw [stepV3_bv64_add_toNat (by
                              rw [hB]; unfold stepV3CtrlBase; omega), hB]
                          apply stepV3_wp_call_put_ref hRef hmC; intro p1 m1 h1
                          apply stepV3_wp_call_put_str16 hStr16 h1; intro p2 m2 h2
                          apply stepV3_wp_call_put_chunk hChunk h2; intro p3 m3 h3
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              apply stepV3_wp_call_put_vec3_fr hVec3 hFlMax hC.2.1 h3
                              intro p4 m4 h4
                              apply stepV3_wp_call_put_chunk hChunk h4; intro p5 m5 h5
                              have h5' : (StepV3BufState bufPtr capBv.toNat p5
                                  (emV ++ stepV3RangeBytes (c.toNat + 1) fC) ⋆
                                  (Eq mSc ⋆ R)) m5 := by
                                dsimp only [Arg.val] at h5
                                rw [hId] at h5
                                rw [← stepV3_range_append_step]
                                have hOne : fC c.toNat =
                                    stepV3RefBytes (stepV3CtrlCpId sc.verts.length c.toNat) ++
                                    stepV3AsciiBytes "=CARTESIAN_POINT(''," ++
                                    stepV3Vec3Bytes (stepV3IsScale3 sc.flags)
                                      (sc.ctrlPts[c.toNat]'hcLt).pt ++
                                    stepV3AsciiBytes ");\n" := by
                                  dsimp only [fC, s3]
                                  rw [stepV3GetD_eq_getElem sc.ctrlPts c.toNat hcLt]
                                rw [hOne]
                                simpa only [List.append_assoc, stepV3_c_cp_empty, stepV3_c_end1]
                                  using h5
                              clear h1 h2 h3 h4 h5
                              have hc1 := stepV3_bv64_succ_lt hnc64 hcLt
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hOvf : p5 = stepV3Ovf := by assumption
                                    subst hOvf; refine stepV3Scene_thaw hmSc ?_
                                    have hA := stepV3_ovf_range_fr
                                      (by omega : c.toNat + 1 ≤ sc.ctrlPts.length) h5'
                                    have hB := stepV3BufState_ovf_append
                                      (xs := stepV3RangeBytes sc.pcurvePts.length fP2) hA
                                    dsimp only [emV, fV, fC, fP2, s3] at hB
                                    unfold stepV3VertsPtsBytes; dsimp only
                                    rw [← show stepV3Ovf =
                                      (18446744073709551615 : BitVec 64) from rfl]
                                    simpa only [List.append_assoc] using hB
                                · ftactic =>
                                    change sc.ctrlPts.length - (c + 1).toNat <
                                      sc.ctrlPts.length - c.toNat
                                    rw [hc1]; exact stepV3_meas_step hcLt
                                · ftactic =>
                                    refine ⟨by rw [hc1]; exact hcLt, ?_⟩; rw [hc1]; exact h5'
                      · ftactic =>
                          have hcEnd := stepV3_bv_eq_of_not_lt hcLe (by assumption) hnc64
                          rw [hcEnd] at hmC; clear hcLe hcEnd ihC hCaF hcNz
                          let emVC := emV ++ stepV3RangeBytes sc.ctrlPts.length fC
                          sym =>
                            fsteps_nogrp
                            ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmC lp2P)
                            fsteps_nogrp
                            ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmC lnp2)
                            fsteps_nogrp
                            ftactic =>
                              clear lp2P lnp2
                              floop_inv
                                (inv := fun (pos, q, ()) ml3 => q.toNat ≤ sc.pcurvePts.length ∧
                                  (StepV3BufState bufPtr capBv.toNat pos
                                    (emVC ++ stepV3RangeBytes q.toNat fP2) ⋆ (Eq mSc ⋆ R)) ml3)
                                (μ := fun (_, q, ()) => sc.pcurvePts.length - q.toNat)
                              · fjump; refine ⟨Nat.zero_le _, ?_⟩
                                change (StepV3BufState bufPtr capBv.toNat _ (emVC ++ []) ⋆ _) _
                                rw [List.append_nil]; exact hmC
                              · rename_i ml3 ihQ hqLe hmQ
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hqLt := stepV3_bv_lt_ofNat (by assumption) hnp264
                                      have hP2a := hP2aF (hp2Nz (by omega))
                                      have hP2 := hP2a.2 q.toNat hqLt
                                      rw [← stepV3_bv64_mul_eq p2P q 16] at hP2
                                      rcases hP2 with ⟨hUb, hVb, lU, lV⟩
                                      have hId : ((20 : BitVec 64) +
                                          BitVec.ofNat 64 sc.verts.length * (2 : BitVec 64) +
                                          BitVec.ofNat 64 sc.ctrlPts.length + q).toNat =
                                          stepV3PcPtId sc.verts.length sc.ctrlPts.length q.toNat
                                          := by
                                        have hB := stepV3_bv64_pcPtBase hNvMax hNcMax
                                        unfold stepV3PcPtId
                                        rw [stepV3_bv64_add_toNat (by
                                          rw [hB]; unfold stepV3PcPtBase stepV3CtrlBase; omega),
                                          hB]
                                      apply stepV3_wp_call_put_ref hRef hmQ; intro p1 m1 h1
                                      apply stepV3_wp_call_put_str16 hStr16 h1; intro p2 m2 h2
                                      apply stepV3_wp_call_put_chunk hChunk h2; intro p3 m3 h3
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          apply stepV3_wp_load64 (stepV3_load_from_frozen h3 lU)
                                        fsteps_nogrp
                                        ftactic =>
                                          apply stepV3_wp_call_put_fixed_fr hFix hFlMax h3
                                          intro p4 m4 h4
                                          apply stepV3_wp_call_put_chunk hChunk h4; intro p5 m5 h5
                                          sym =>
                                            fsteps_nogrp
                                            ftactic =>
                                              apply stepV3_wp_load64
                                                (stepV3_load_from_frozen h5 lV)
                                            fsteps_nogrp
                                            ftactic =>
                                              apply stepV3_wp_call_put_fixed_fr hFix hFlMax h5
                                              intro p6 m6 h6
                                              apply stepV3_wp_call_put_chunk hChunk h6
                                              intro p7 m7 h7
                                              have h7' : (StepV3BufState bufPtr capBv.toNat p7
                                                  (emVC ++ stepV3RangeBytes (q.toNat + 1) fP2) ⋆
                                                  (Eq mSc ⋆ R)) m7 := by
                                                dsimp only [Arg.val] at h7
                                                rw [hId, stepV3_bv64_ofInt_toInt hUb,
                                                  stepV3_bv64_ofInt_toInt hVb] at h7
                                                rw [← stepV3_range_append_step]
                                                have hOne : fP2 q.toNat =
                                                    stepV3RefBytes (stepV3PcPtId sc.verts.length
                                                      sc.ctrlPts.length q.toNat) ++
                                                    stepV3AsciiBytes "=CARTESIAN_POINT('',(" ++
                                                    stepV3FixedI64Bytes (stepV3IsScale3 sc.flags)
                                                      (sc.pcurvePts[q.toNat]'hqLt).uS ++
                                                    stepV3AsciiBytes "," ++
                                                    stepV3FixedI64Bytes (stepV3IsScale3 sc.flags)
                                                      (sc.pcurvePts[q.toNat]'hqLt).vS ++
                                                    stepV3AsciiBytes "));\n" := by
                                                  dsimp only [fP2, s3]
                                                  rw [stepV3GetD_eq_getElem sc.pcurvePts q.toNat
                                                    hqLt]
                                                rw [hOne]
                                                simpa only [List.append_assoc, stepV3_c_cp_2d,
                                                  stepV3_chunk_comma, stepV3_c_end2] using h7
                                              clear h1 h2 h3 h4 h5 h6 h7
                                              have hq1 := stepV3_bv64_succ_lt hnp264 hqLt
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic =>
                                                    have hOvf : p7 = stepV3Ovf := by assumption
                                                    subst hOvf; refine stepV3Scene_thaw hmSc ?_
                                                    have hA := stepV3_ovf_range_fr
                                                      (by omega :
                                                        q.toNat + 1 ≤ sc.pcurvePts.length) h7'
                                                    dsimp only [emVC, emV, fV, fC, fP2, s3] at hA
                                                    unfold stepV3VertsPtsBytes; dsimp only
                                                    rw [← show stepV3Ovf =
                                                      (18446744073709551615 : BitVec 64) from rfl]
                                                    simpa only [List.append_assoc] using hA
                                                · ftactic =>
                                                    change sc.pcurvePts.length - (q + 1).toNat <
                                                      sc.pcurvePts.length - q.toNat
                                                    rw [hq1]; exact stepV3_meas_step hqLt
                                                · ftactic =>
                                                    refine ⟨by rw [hq1]; exact hqLt, ?_⟩
                                                    rw [hq1]; exact h7'
                                  · ftactic =>
                                      have hqEnd := stepV3_bv_eq_of_not_lt hqLe (by assumption)
                                        hnp264
                                      rw [hqEnd] at hmQ
                                      refine stepV3Scene_thaw hmSc ?_
                                      unfold stepV3VertsPtsBytes; dsimp only
                                      simpa only [List.append_assoc, emVC, emV, fV, fC, fP2, s3]
                                        using hmQ

/-! ## 4. Shared Inner-Loop Helpers for B-Spline / Pcurve / Weight Sequences -/

public theorem stepV3_bs_idseq_add {baseBv stBv k : BitVec 64} {base st : Nat}
    (hB : baseBv.toNat = base) (hS : stBv.toNat = st) (hFit : base + st + k.toNat < 2 ^ 64) :
    (baseBv + stBv + k).toNat = base + st + 1 * k.toNat := by
  have h1 : (baseBv + stBv).toNat = base + st := by
    rw [stepV3_bv64_add_toNat (by rw [hB, hS]; omega), hB, hS]
  rw [stepV3_bv64_add_toNat (by rw [h1]; omega), h1, Nat.one_mul]

public theorem stepV3_knot_idx_add {stBv j : BitVec 64} {st : Nat}
    (hS : stBv.toNat = st) (hFit : st + j.toNat < 2 ^ 64) :
    (stBv + j).toNat = st + j.toNat := by
  rw [stepV3_bv64_add_toNat (by rw [hS]; omega), hS]

public theorem stepV3_knot_at_bv {kP idx : BitVec 64} {ks : List StepV3KnotModel} {n : Nat}
    {m : Mem 64} (hIdx : idx.toNat = n) (hKa : StepV3KnotArrayAt kP ks m) (hn : n < ks.length) :
    stepV3InI64 (ks.getD n default).uS ∧ (ks.getD n default).mult < 2 ^ 64 ∧
    loadVal m i64 (kP + idx * 16#64) = some (BitVec.ofInt 64 (ks.getD n default).uS) ∧
    loadVal m i64 (kP + idx * 16#64 + 8#64) = some (BitVec.ofNat 64 (ks.getD n default).mult) := by
  have h := hKa.2 n hn
  rw [← stepV3GetD_eq_getElem ks n hn, ← hIdx, ← stepV3_bv64_mul_eq kP idx 16, hIdx] at h
  exact h

public theorem stepV3_ctrl_w_at_bv {cP idx : BitVec 64} {cs : List StepV3CtrlPtModel} {n : Nat}
    {m : Mem 64} (hIdx : idx.toNat = n) (hCa : StepV3CtrlPtArrayAt cP cs m) (hn : n < cs.length) :
    (cs.getD n default).wS < 2 ^ 64 ∧
    loadVal m i64 (cP + idx * 32#64 + 24#64) = some (BitVec.ofNat 64 (cs.getD n default).wS) := by
  have h := hCa.2 n hn
  rw [← stepV3GetD_eq_getElem cs n hn, ← hIdx, ← stepV3_bv64_mul_eq cP idx 32, hIdx] at h
  exact ⟨h.1, h.2.2⟩

private theorem stepV3_bv64_pcCrvId {nv nc np2 : Nat} {p : BitVec 64}
    (hnv : nv ≤ stepV3MaxCount) (hnc : nc ≤ stepV3MaxCount) (hnp2 : np2 ≤ stepV3MaxCount)
    (hp : p.toNat ≤ stepV3MaxCount) :
    ((20 : BitVec 64) + BitVec.ofNat 64 nv * (2 : BitVec 64) + BitVec.ofNat 64 nc +
      BitVec.ofNat 64 np2 + p * (3 : BitVec 64)).toNat = stepV3PcCrvId nv nc np2 p.toNat := by
  have hM : stepV3MaxCount = 0x03FFFFFF := rfl
  have hB := stepV3_bv64_pcBase hnv hnc hnp2
  have h3 : (p * (3 : BitVec 64)).toNat = p.toNat * 3 :=
    stepV3_bv64_mul_const_toNat (c := 3) (by omega) (by decide)
  unfold stepV3PcCrvId
  rw [stepV3_bv64_add_toNat (by
      rw [hB, h3]; unfold stepV3PcBase stepV3PcPtBase stepV3CtrlBase; omega), hB, h3]; omega

private theorem stepV3_bv64_pcDrId {nv nc np2 : Nat} {p : BitVec 64}
    (hnv : nv ≤ stepV3MaxCount) (hnc : nc ≤ stepV3MaxCount) (hnp2 : np2 ≤ stepV3MaxCount)
    (hp : p.toNat ≤ stepV3MaxCount) :
    ((20 : BitVec 64) + BitVec.ofNat 64 nv * (2 : BitVec 64) + BitVec.ofNat 64 nc +
      BitVec.ofNat 64 np2 + p * (3 : BitVec 64) + (1 : BitVec 64)).toNat =
      stepV3PcDrId nv nc np2 p.toNat := by
  have hM : stepV3MaxCount = 0x03FFFFFF := rfl
  have hC := stepV3_bv64_pcCrvId hnv hnc hnp2 hp
  unfold stepV3PcDrId
  rw [stepV3_bv64_add_toNat (by
      rw [hC, show (1 : BitVec 64).toNat = 1 from rfl]
      unfold stepV3PcCrvId stepV3PcBase stepV3PcPtBase stepV3CtrlBase; omega),
    hC, show (1 : BitVec 64).toNat = 1 from rfl]
  unfold stepV3PcCrvId; rfl

private theorem stepV3_bv64_pcEntId {nv nc np2 : Nat} {p : BitVec 64}
    (hnv : nv ≤ stepV3MaxCount) (hnc : nc ≤ stepV3MaxCount) (hnp2 : np2 ≤ stepV3MaxCount)
    (hp : p.toNat ≤ stepV3MaxCount) :
    ((20 : BitVec 64) + BitVec.ofNat 64 nv * (2 : BitVec 64) + BitVec.ofNat 64 nc +
      BitVec.ofNat 64 np2 + p * (3 : BitVec 64) + (2 : BitVec 64)).toNat =
      stepV3PcEntId nv nc np2 p.toNat := by
  have hM : stepV3MaxCount = 0x03FFFFFF := rfl
  have hC := stepV3_bv64_pcCrvId hnv hnc hnp2 hp
  unfold stepV3PcEntId
  rw [stepV3_bv64_add_toNat (by
      rw [hC, show (2 : BitVec 64).toNat = 2 from rfl]
      unfold stepV3PcCrvId stepV3PcBase stepV3PcPtBase stepV3CtrlBase; omega),
    hC, show (2 : BitVec 64).toNat = 2 from rfl]
  unfold stepV3PcCrvId; rfl

private theorem stepV3_bv64_faceSurfId_zext {nv nc np2 npc ne nh nl fid : Nat}
    (hnv : nv ≤ stepV3MaxCount) (hnc : nc ≤ stepV3MaxCount) (hnp2 : np2 ≤ stepV3MaxCount)
    (hnpc : npc ≤ stepV3MaxCount) (hne : ne ≤ stepV3MaxCount) (hnh : nh ≤ stepV3MaxCount)
    (hnl : nl ≤ stepV3MaxCount) (hfid : fid ≤ stepV3MaxCount) (hfid32 : fid < 2 ^ 32) :
    ((20 : BitVec 64) + BitVec.ofNat 64 nv * (2 : BitVec 64) + BitVec.ofNat 64 nc +
      BitVec.ofNat 64 np2 + BitVec.ofNat 64 npc * (3 : BitVec 64) +
      BitVec.ofNat 64 ne * (7 : BitVec 64) + BitVec.ofNat 64 nh +
      BitVec.ofNat 64 nl * (2 : BitVec 64) +
      BitVec.zeroExtend 64 (BitVec.ofNat 32 fid) * (6 : BitVec 64) + (4 : BitVec 64)).toNat =
      stepV3FaceSurfId nv nc np2 npc ne nh nl fid := by
  have hM : stepV3MaxCount = 0x03FFFFFF := rfl
  have hF := stepV3_bv64_faceBase hnv hnc hnp2 hnpc hne hnh hnl
  have hFz := stepV3_bv32_zext64_toNat fid hfid32
  have h6 : (BitVec.zeroExtend 64 (BitVec.ofNat 32 fid) * (6 : BitVec 64)).toNat = fid * 6 := by
    rw [BitVec.toNat_mul, hFz, show (6 : BitVec 64).toNat = 6 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hA : ((20 : BitVec 64) + BitVec.ofNat 64 nv * (2 : BitVec 64) + BitVec.ofNat 64 nc +
      BitVec.ofNat 64 np2 + BitVec.ofNat 64 npc * (3 : BitVec 64) +
      BitVec.ofNat 64 ne * (7 : BitVec 64) + BitVec.ofNat 64 nh +
      BitVec.ofNat 64 nl * (2 : BitVec 64) +
      BitVec.zeroExtend 64 (BitVec.ofNat 32 fid) * (6 : BitVec 64)).toNat =
      stepV3FaceBase nv nc np2 npc ne nh nl + 6 * fid := by
    rw [stepV3_bv64_add_toNat (by
      rw [hF, h6]; unfold stepV3FaceBase stepV3LoopBase stepV3HeBase stepV3EdgeBase
        stepV3PcBase stepV3PcPtBase stepV3CtrlBase; omega), hF, h6]; omega
  unfold stepV3FaceSurfId stepV3FaceSubId
  rw [stepV3_bv64_add_toNat (by
      rw [hA, show (4 : BitVec 64).toNat = 4 from rfl]
      unfold stepV3FaceBase stepV3LoopBase stepV3HeBase stepV3EdgeBase
        stepV3PcBase stepV3PcPtBase stepV3CtrlBase; omega),
    hA, show (4 : BitVec 64).toNat = 4 from rfl]

private theorem stepV3_pc_pt_fit {nv nc np2 st cnt k : Nat}
    (hnv : nv ≤ stepV3MaxCount) (hnc : nc ≤ stepV3MaxCount) (hnp2 : np2 ≤ stepV3MaxCount)
    (hRng : st + cnt ≤ np2) (hk : k < cnt) :
    stepV3PcPtBase nv nc + st + k < 2 ^ 64 := by
  have hM : stepV3MaxCount = 0x03FFFFFF := rfl
  unfold stepV3PcPtBase stepV3CtrlBase; omega

public theorem stepV3_add_lt64_of_le_max {st cnt k n : Nat}
    (hn : n ≤ stepV3MaxCount) (hRng : st + cnt ≤ n) (hk : k < cnt) :
    st + k < 2 ^ 64 := by
  have hM : stepV3MaxCount = 0x03FFFFFF := rfl; omega

public theorem stepV3_le_max_of_lt {a n : Nat} (h : a < n) (hn : n ≤ stepV3MaxCount) :
    a ≤ stepV3MaxCount := Nat.le_of_lt (Nat.lt_of_lt_of_le h hn)

private theorem stepV3_wp_pcurve_tail {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {hCmp : Ty.bool = i64.mask} {buf cap pos crvId drId pcId baseF fid p : BitVec 64}
    {J : Cont [i64, i64]} {em : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} {surfId : Nat}
    (hChunk : Γ.Has "brep_stepv3_put_chunk" brepStepV3PutChunkSpec)
    (hStr16 : Γ.Has "brep_stepv3_put_str16" brepStepV3PutStr16Spec)
    (hRef : Γ.Has "brep_stepv3_put_ref" brepStepV3PutRefSpec)
    (hm : (StepV3BufState buf cap.toNat pos em ⋆ R) m)
    (hSurf : (baseF + fid * (6 : BitVec 64) + (4 : BitVec 64)).toNat = surfId)
    (hOvf : ∀ m', (StepV3BufState buf cap.toNat stepV3Ovf
      (em ++ stepV3AsciiBytes "),.UNSPECIFIED.);\n" ++
        stepV3RefBytes drId.toNat ++ stepV3AsciiBytes "=DEFINITIONAL_REPRESENTATION('',(" ++
        stepV3RefBytes crvId.toNat ++ stepV3AsciiBytes "),#18);\n" ++
        stepV3RefBytes pcId.toNat ++ stepV3AsciiBytes "=PCURVE(''," ++
        stepV3RefBytes surfId ++ stepV3AsciiBytes "," ++
        stepV3RefBytes drId.toNat ++ stepV3AsciiBytes ");\n") ⋆ R) m' →
      Q (18446744073709551615, ()) m')
    (hOk : ∀ p' m', (StepV3BufState buf cap.toNat p'
      (em ++ stepV3AsciiBytes "),.UNSPECIFIED.);\n" ++
        stepV3RefBytes drId.toNat ++ stepV3AsciiBytes "=DEFINITIONAL_REPRESENTATION('',(" ++
        stepV3RefBytes crvId.toNat ++ stepV3AsciiBytes "),#18);\n" ++
        stepV3RefBytes pcId.toNat ++ stepV3AsciiBytes "=PCURVE(''," ++
        stepV3RefBytes surfId ++ stepV3AsciiBytes "," ++
        stepV3RefBytes drId.toNat ++ stepV3AsciiBytes ");\n") ⋆ R) m' →
      J (p', p + 1, ()) m') :
    wp Γ Q X
      (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_str16"
        (Arg.var buf, Arg.var cap, Arg.var pos, Arg.imm 4994583582655523881,
          Arg.imm 2967384268856510787, ()) fun p0 =>
       .call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_chunk"
        (Arg.var buf, Arg.var cap, Arg.var p0.1, Arg.imm 2619, Arg.imm 2, ()) fun p1 =>
       .call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_ref"
        (Arg.var buf, Arg.var cap, Arg.var p1.1, Arg.var drId, ()) fun p2 =>
       .call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_str16"
        (Arg.var buf, Arg.var cap, Arg.var p2.1, Arg.imm 6073471649104348221,
          Arg.imm 4995159717825105737, ()) fun p3 =>
       .call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_str16"
        (Arg.var buf, Arg.var cap, Arg.var p3.1, Arg.imm 4707473570165772880,
          Arg.imm 3181554715826538836, ()) fun p4 =>
       .call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_chunk"
        (Arg.var buf, Arg.var cap, Arg.var p4.1, Arg.imm 40, Arg.imm 1, ()) fun p5 =>
       .call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_ref"
        (Arg.var buf, Arg.var cap, Arg.var p5.1, Arg.var crvId, ()) fun p6 =>
       .call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_chunk"
        (Arg.var buf, Arg.var cap, Arg.var p6.1, Arg.imm 737228285324504105, Arg.imm 8, ())
        fun p7 =>
       .call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_ref"
        (Arg.var buf, Arg.var cap, Arg.var p7.1, Arg.var pcId, ()) fun p8 =>
       .call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_chunk"
        (Arg.var buf, Arg.var cap, Arg.var p8.1, Arg.imm 2901820446527934525, Arg.imm 8, ())
        fun p9 =>
       .call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_chunk"
        (Arg.var buf, Arg.var cap, Arg.var p9.1, Arg.imm 2893607, Arg.imm 3, ()) fun p10 =>
       .let_ (Op.mk (sig := [i64, i64]) (.mul i64) (Arg.var fid, Arg.imm 6, ())) fun p11 =>
       .let_ (Op.mk (sig := [i64, i64]) (.add i64) (Arg.var baseF, Arg.var p11.1, ())) fun p12 =>
       .let_ (Op.mk (sig := [i64, i64]) (.add i64) (Arg.var p12.1, Arg.imm 4, ())) fun p13 =>
       .call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_ref"
        (Arg.var buf, Arg.var cap, Arg.var p10.1, Arg.var p13.1, ()) fun p14 =>
       .call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_chunk"
        (Arg.var buf, Arg.var cap, Arg.var p14.1, Arg.imm 44, Arg.imm 1, ()) fun p15 =>
       .call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_ref"
        (Arg.var buf, Arg.var cap, Arg.var p15.1, Arg.var drId, ()) fun p16 =>
       .call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepv3_put_chunk"
        (Arg.var buf, Arg.var cap, Arg.var p16.1, Arg.imm 670505, Arg.imm 3, ()) fun p17 =>
       .let_ (Op.mk (sig := [i64, i64]) (.cmp .eq i64 .bool hCmp)
         (Arg.var p17.1, Arg.imm 18446744073709551615, ())) fun p18 =>
       .jnz (Arg.var p18.1) (.ret (Arg.imm 18446744073709551615, ()))
         (.let_ (Op.mk (sig := [i64, i64]) (.add i64) (Arg.var p, Arg.imm 1, ())) fun p19 =>
           .jump J (Arg.var p17.1, Arg.var p19.1, ()))) m := by
  apply stepV3_wp_call_put_str16 hStr16 hm; intro p0 m0 h0
  apply stepV3_wp_call_put_chunk hChunk h0; intro p1 m1 h1
  apply stepV3_wp_call_put_ref hRef h1; intro p2 m2 h2
  apply stepV3_wp_call_put_str16 hStr16 h2; intro p3 m3 h3
  apply stepV3_wp_call_put_str16 hStr16 h3; intro p4 m4 h4
  apply stepV3_wp_call_put_chunk hChunk h4; intro p5 m5 h5
  apply stepV3_wp_call_put_ref hRef h5; intro p6 m6 h6
  apply stepV3_wp_call_put_chunk hChunk h6; intro p7 m7 h7
  apply stepV3_wp_call_put_ref hRef h7; intro p8 m8 h8
  apply stepV3_wp_call_put_chunk hChunk h8; intro p9 m9 h9
  apply stepV3_wp_call_put_chunk hChunk h9; intro p10 m10 h10
  clear hm h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  sym =>
    fsteps_nogrp
    ftactic =>
      apply stepV3_wp_call_put_ref hRef h10; intro p14 m14 h14
      apply stepV3_wp_call_put_chunk hChunk h14; intro p15 m15 h15
      apply stepV3_wp_call_put_ref hRef h15; intro p16 m16 h16
      apply stepV3_wp_call_put_chunk hChunk h16; intro p17 m17 h17
      have h17' : (StepV3BufState buf cap.toNat p17
          (em ++ stepV3AsciiBytes "),.UNSPECIFIED.);\n" ++
            stepV3RefBytes drId.toNat ++ stepV3AsciiBytes "=DEFINITIONAL_REPRESENTATION('',(" ++
            stepV3RefBytes crvId.toNat ++ stepV3AsciiBytes "),#18);\n" ++
            stepV3RefBytes pcId.toNat ++ stepV3AsciiBytes "=PCURVE(''," ++
            stepV3RefBytes surfId ++ stepV3AsciiBytes "," ++
            stepV3RefBytes drId.toNat ++ stepV3AsciiBytes ");\n") ⋆ R) m17 := by
        dsimp only [Arg.val] at h17; rw [hSurf] at h17
        simpa only [List.append_assoc, stepV3_c_bs_tail, stepV3_c_dr_hdr, stepV3_c_dr_tail,
          stepV3_c_pc_hdr, stepV3_chunk_comma, stepV3_c_end1] using h17
      clear h10 h14 h15 h16 h17
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hEq : p17 = stepV3Ovf := by assumption
            subst hEq; exact h17'
        · ftactic => exact h17'

/-! ## 5. Function `24`: `brep_stepv3_emit_pcurves_wp` -/

/-- 24. `brep_stepv3_emit_pcurves_wp` (Tier 4). -/
public theorem brep_stepv3_emit_pcurves_wp (Γ : Env)
    (hChunk : Γ.Has "brep_stepv3_put_chunk" brepStepV3PutChunkSpec)
    (hStr16 : Γ.Has "brep_stepv3_put_str16" brepStepV3PutStr16Spec)
    (hU64 : Γ.Has "brep_stepv3_put_u64" brepStepV3PutU64Spec)
    (hFix : Γ.Has "brep_stepv3_put_fixed" brepStepV3PutFixedSpec)
    (hRef : Γ.Has "brep_stepv3_put_ref" brepStepV3PutRefSpec) :
    ∀ xs m Q X, brepStepV3EmitPcurvesSpec xs m Q X →
      Func.wp Γ brep_stepv3_emit_pcurves.body xs m Q X := by
  dsimp [brep_stepv3_emit_pcurves]
  rintro ⟨descPtr, bufPtr, capBv, posBv, ⟨⟩⟩ m Q X ⟨sc, emitted, R, hValid, hm, hQ⟩
  obtain ⟨mSc, hmSc, hmF⟩ := stepV3Scene_freeze hm
  have hCnts := hValid.1.1.1
  have hFlMax := hCnts.1
  have hNvMax := hCnts.2.2.1; have hNcMax := hCnts.2.2.2.1; have hNkMax := hCnts.2.2.2.2.1
  have hNp2Max := hCnts.2.2.2.2.2.1; have hNpcMax := hCnts.2.2.2.2.2.2.1
  have hNeMax := hCnts.2.2.2.2.2.2.2.2.1; have hNhMax := hCnts.2.2.2.2.2.2.2.2.2.2.1
  have hNlMax := hCnts.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hNfMax := hCnts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnpc64 := stepV3_lt64_of_le_max hNpcMax
  have hPcValid := hValid.1.1.2.2.2
  have hBaseP2 := stepV3_bv64_pcPtBase hNvMax hNcMax
  rcases hmSc.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _,
    _, _, kP, _, pcP, _, _, _, _, _, _,
    _, lnv, _, lnc, lkP, _, _, lnp2, lpcP, lnpc, _, lne, _, lnh, _, lnl, _, _, _, _, _, _, lfl,
    _, _, hKaF, _, hPcaF, _, _, _, _, _, _⟩
  rcases hmSc.2 with ⟨_, _, kP', _, pcP', _, _, _, _, _, _,
    _, _, _, _, lkP', hkNz, _, _, lpcP', hpcNz, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have hKP : kP' = kP := Option.some.inj (lkP'.symm.trans lkP); subst kP'
  have hPCP : pcP' = pcP := Option.some.inj (lpcP'.symm.trans lpcP); subst pcP'
  clear hCnts hValid lkP' lpcP'
  dsimp only [Func.wp, brep_stepv3_emit_pcurves_body]
  sym =>
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lfl)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lnv)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lnc)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lnp2)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lnpc)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lne)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lnh)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lnl)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lpcP)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lkP)
    fsteps_nogrp
    ftactic => apply stepV3_wp_load64 (stepV3_load_from_frozen hmF lnpc)
    fsteps_nogrp
    ftactic =>
      clear lfl lnv lnc lnp2 lnpc lne lnh lnl lpcP lkP
      floop_inv
        (inv := fun (pos, p, ()) ml => p.toNat ≤ sc.pcurves.length ∧
          (StepV3BufState bufPtr capBv.toNat pos
            (emitted ++ stepV3RangeBytes p.toNat (fun i => stepV3PcurveOneBytes sc i)) ⋆
            (Eq mSc ⋆ R)) ml)
        (μ := fun (_, p, ()) => sc.pcurves.length - p.toNat)
      · fjump; refine ⟨Nat.zero_le _, ?_⟩
        change (StepV3BufState bufPtr capBv.toNat _ (emitted ++ []) ⋆ _) _
        rw [List.append_nil]; exact hmF
      · rename_i ml ihP hpLe hmL
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hpLt := stepV3_bv_lt_ofNat (by assumption) hnpc64
              have hPca := hPcaF (hpcNz (stepV3_pos_of_lt hpLt))
              have hPc := hPca.2 p.toNat hpLt; rw [← stepV3_bv64_mul_eq pcP p 32] at hPc
              rcases hPc with ⟨hFid32, hDeg32, hPst32, hPcnt32, hKst32, hKcnt32,
                lFid, lDeg, lPst, lPcnt, lKst, lKcnt⟩
              have hPV := hPcValid p.toNat hpLt
              have hFidLt : (sc.pcurves[p.toNat]'hpLt).faceId < sc.faces.length := hPV.1
              have hPtRng : (sc.pcurves[p.toNat]'hpLt).ptStart +
                  (sc.pcurves[p.toNat]'hpLt).ptCnt ≤ sc.pcurvePts.length := hPV.2.2.2.2.1
              have hKnRng : (sc.pcurves[p.toNat]'hpLt).knotStart +
                  (sc.pcurves[p.toNat]'hpLt).knotCnt ≤ sc.knots.length := hPV.2.2.2.2.2.2.1
              clear hPV hPca
              let pc := sc.pcurves[p.toNat]'hpLt
              have hpMax := stepV3_le_max_of_lt hpLt hNpcMax
              have hCrvId := stepV3_bv64_pcCrvId hNvMax hNcMax hNp2Max hpMax
              have hDrId := stepV3_bv64_pcDrId hNvMax hNcMax hNp2Max hpMax
              have hPcId := stepV3_bv64_pcEntId hNvMax hNcMax hNp2Max hpMax
              have hSurfId := stepV3_bv64_faceSurfId_zext hNvMax hNcMax hNp2Max hNpcMax
                hNeMax hNhMax hNlMax (stepV3_le_max_of_lt hFidLt hNfMax) hFid32
              sym =>
                ftactic => apply stepV3_wp_load32 (stepV3_load_from_frozen hmL lFid)
                fsteps_nogrp
                ftactic => apply stepV3_wp_load32 (stepV3_load_from_frozen hmL lDeg)
                fsteps_nogrp
                ftactic => apply stepV3_wp_load32 (stepV3_load_from_frozen hmL lPst)
                fsteps_nogrp
                ftactic => apply stepV3_wp_load32 (stepV3_load_from_frozen hmL lPcnt)
                fsteps_nogrp
                ftactic => apply stepV3_wp_load32 (stepV3_load_from_frozen hmL lKst)
                fsteps_nogrp
                ftactic => apply stepV3_wp_load32 (stepV3_load_from_frozen hmL lKcnt)
                fsteps_nogrp
                ftactic =>
                  clear lFid lDeg lPst lPcnt lKst lKcnt hFidLt hpMax hFid32
                  apply stepV3_wp_call_put_ref hRef hmL; intro p1 m1 h1
                  apply stepV3_wp_call_put_str16 hStr16 h1; intro p2 m2 h2
                  apply stepV3_wp_call_put_chunk hChunk h2; intro p3 m3 h3
                  apply stepV3_wp_call_put_chunk hChunk h3; intro p4 m4 h4
                  apply stepV3_wp_call_put_u64 hU64 h4; intro p5 m5 h5
                  apply stepV3_wp_call_put_chunk hChunk h5; intro p6 m6 h6
                  let em0 := emitted ++
                    stepV3RangeBytes p.toNat (fun i => stepV3PcurveOneBytes sc i) ++
                    stepV3RefBytes (stepV3PcCrvId sc.verts.length sc.ctrlPts.length
                      sc.pcurvePts.length p.toNat) ++
                    stepV3AsciiBytes "=B_SPLINE_CURVE_WITH_KNOTS(''," ++
                    stepV3DecNatBytes pc.deg ++ stepV3AsciiBytes ",("
                  have h6' : (StepV3BufState bufPtr capBv.toNat p6 em0 ⋆ (Eq mSc ⋆ R)) m6 := by
                    dsimp only [Arg.val] at h6
                    rw [hCrvId, stepV3_bv32_zext64_toNat _ hDeg32] at h6
                    simpa only [em0, List.append_assoc, stepV3_c_bs_empty, stepV3_c_cparen] using h6
                  clear hmL h1 h2 h3 h4 h5 h6 hDeg32
                  let fPt : Nat → List UInt8 := fun k =>
                    (if k = 0 then [] else stepV3AsciiBytes ",") ++
                    stepV3RefBytes (stepV3PcPtBase sc.verts.length sc.ctrlPts.length +
                      pc.ptStart + 1 * k)
                  floop_inv
                    (inv := fun (posK, k, ()) mK => k.toNat ≤ pc.ptCnt ∧
                      (StepV3BufState bufPtr capBv.toNat posK
                        (em0 ++ stepV3RangeBytes k.toNat fPt) ⋆ (Eq mSc ⋆ R)) mK)
                    (μ := fun (_, k, ()) => pc.ptCnt - k.toNat)
                  · fjump; refine ⟨Nat.zero_le _, ?_⟩
                    change (StepV3BufState bufPtr capBv.toNat _ (em0 ++ []) ⋆ _) _
                    rw [List.append_nil]; exact h6'
                  · rename_i mK ihK hkLe hmK
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hkLt := stepV3_bv_lt_zext hPcnt32 (by assumption)
                          apply stepV3_wp_put_opt_comma hChunk hmK; intro posJ mJ hJ
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              apply stepV3_wp_call_put_ref hRef hJ; intro pR mR hR
                              have hId := stepV3_bs_idseq_add hBaseP2
                                (stepV3_bv32_zext64_toNat _ hPst32)
                                (stepV3_pc_pt_fit hNvMax hNcMax hNp2Max hPtRng hkLt)
                              have hR' : (StepV3BufState bufPtr capBv.toNat pR
                                  (em0 ++ stepV3RangeBytes (k.toNat + 1) fPt) ⋆ (Eq mSc ⋆ R)) mR
                                  := by
                                dsimp only [Arg.val] at hR; rw [hId] at hR
                                rw [← stepV3_range_append_step]; dsimp only [fPt]
                                simpa only [List.append_assoc] using hR
                              clear hJ hR hmK
                              have hk1 := stepV3_bv64_succ_lt (stepV3_lt64_of_lt32 hPcnt32) hkLt
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    change pc.ptCnt - (k + 1).toNat < pc.ptCnt - k.toNat
                                    rw [hk1]; exact stepV3_meas_step hkLt
                                · ftactic =>
                                    refine ⟨by rw [hk1]; exact hkLt, ?_⟩; rw [hk1]; exact hR'
                      · ftactic =>
                          have hkEnd := stepV3_bv_eq_zext hPcnt32 hkLe (by assumption)
                          rw [hkEnd] at hmK; clear hkLe hkEnd ihK h6' hPst32 hPcnt32 hPtRng
                          apply stepV3_wp_call_put_str16 hStr16 hmK; intro p7 m7 h7
                          apply stepV3_wp_call_put_chunk hChunk h7; intro p8 m8 h8
                          apply stepV3_wp_call_put_chunk hChunk h8; intro p9 m9 h9
                          let em1 := em0 ++
                            stepV3IdSeqBytes (stepV3PcPtId sc.verts.length sc.ctrlPts.length
                              pc.ptStart) 1 pc.ptCnt ++
                            stepV3AsciiBytes "),.UNSPECIFIED.,.F.,.F.,("
                          have h9' : (StepV3BufState bufPtr capBv.toNat p9 em1 ⋆ (Eq mSc ⋆ R)) m9
                              := by
                            dsimp only [Arg.val] at h9
                            dsimp only [em1, stepV3IdSeqBytes, stepV3PcPtId, fPt] at h9 ⊢
                            simpa only [List.append_assoc, stepV3_c_bs_mid] using h9
                          clear hmK h7 h8 h9
                          let fKM : Nat → List UInt8 := fun j =>
                            (if j = 0 then [] else stepV3AsciiBytes ",") ++
                            stepV3DecNatBytes (sc.knots.getD (pc.knotStart + j) default).mult
                          floop_inv
                            (inv := fun (posJ, j, ()) mJ => j.toNat ≤ pc.knotCnt ∧
                              (StepV3BufState bufPtr capBv.toNat posJ
                                (em1 ++ stepV3RangeBytes j.toNat fKM) ⋆ (Eq mSc ⋆ R)) mJ)
                            (μ := fun (_, j, ()) => pc.knotCnt - j.toNat)
                          · fjump; refine ⟨Nat.zero_le _, ?_⟩
                            change (StepV3BufState bufPtr capBv.toNat _ (em1 ++ []) ⋆ _) _
                            rw [List.append_nil]; exact h9'
                          · rename_i mJ ihJ hjLe hmJ
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hjLt := stepV3_bv_lt_zext hKcnt32 (by assumption)
                                  apply stepV3_wp_put_opt_comma hChunk hmJ; intro posC mC hC
                                  have hKLt := stepV3_add_lt_of_le hKnRng hjLt
                                  have hIdx := stepV3_knot_idx_add
                                    (stepV3_bv32_zext64_toNat _ hKst32)
                                    (stepV3_add_lt64_of_le_max hNkMax hKnRng hjLt)
                                  have hKa := hKaF (hkNz (stepV3_pos_of_lt hKLt))
                                  have ⟨_, hM64, _, lM⟩ := stepV3_knot_at_bv hIdx hKa hKLt
                                  clear hKa hKLt hIdx hmJ
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      apply stepV3_wp_load64 (stepV3_load_from_frozen hC lM)
                                    fsteps_nogrp
                                    ftactic =>
                                      apply stepV3_wp_call_put_u64 hU64 hC; intro pU mU hU
                                      have hU' : (StepV3BufState bufPtr capBv.toNat pU
                                          (em1 ++ stepV3RangeBytes (j.toNat + 1) fKM) ⋆
                                          (Eq mSc ⋆ R)) mU := by
                                        dsimp only [Arg.val] at hU
                                        rw [stepV3_bv64_ofNat_toNat hM64] at hU
                                        rw [← stepV3_range_append_step]; dsimp only [fKM]
                                        simpa only [List.append_assoc] using hU
                                      clear hC hU lM hM64
                                      have hj1 := stepV3_bv64_succ_lt
                                        (stepV3_lt64_of_lt32 hKcnt32) hjLt
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            change pc.knotCnt - (j + 1).toNat <
                                              pc.knotCnt - j.toNat
                                            rw [hj1]; exact stepV3_meas_step hjLt
                                        · ftactic =>
                                            refine ⟨by rw [hj1]; exact hjLt, ?_⟩
                                            rw [hj1]; exact hU'
                              · ftactic =>
                                  have hjEnd := stepV3_bv_eq_zext hKcnt32 hjLe (by assumption)
                                  rw [hjEnd] at hmJ; clear hjLe hjEnd ihJ h9'
                                  apply stepV3_wp_call_put_chunk hChunk hmJ; intro p10 m10 h10
                                  let em2 := em1 ++
                                    stepV3KnotMultsBytes sc.knots pc.knotStart pc.knotCnt ++
                                    stepV3AsciiBytes "),("
                                  have h10' : (StepV3BufState bufPtr capBv.toNat p10 em2 ⋆
                                      (Eq mSc ⋆ R)) m10 := by
                                    dsimp only [Arg.val] at h10
                                    dsimp only [em2, stepV3KnotMultsBytes, fKM] at h10 ⊢
                                    simpa only [List.append_assoc, stepV3_c_pcp] using h10
                                  clear hmJ h10
                                  let fKV : Nat → List UInt8 := fun j =>
                                    (if j = 0 then [] else stepV3AsciiBytes ",") ++
                                    stepV3FixedI64Bytes (stepV3IsScale3 sc.flags)
                                      (sc.knots.getD (pc.knotStart + j) default).uS
                                  floop_inv
                                    (inv := fun (posJ2, j2, ()) mJ2 => j2.toNat ≤ pc.knotCnt ∧
                                      (StepV3BufState bufPtr capBv.toNat posJ2
                                        (em2 ++ stepV3RangeBytes j2.toNat fKV) ⋆ (Eq mSc ⋆ R)) mJ2)
                                    (μ := fun (_, j2, ()) => pc.knotCnt - j2.toNat)
                                  · fjump; refine ⟨Nat.zero_le _, ?_⟩
                                    change (StepV3BufState bufPtr capBv.toNat _ (em2 ++ []) ⋆ _) _
                                    rw [List.append_nil]; exact h10'
                                  · rename_i mJ2 ihJ2 hj2Le hmJ2
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          have hj2Lt := stepV3_bv_lt_zext hKcnt32 (by assumption)
                                          apply stepV3_wp_put_opt_comma hChunk hmJ2
                                          intro posC mC hC
                                          have hKLt := stepV3_add_lt_of_le hKnRng hj2Lt
                                          have hIdx := stepV3_knot_idx_add
                                            (stepV3_bv32_zext64_toNat _ hKst32)
                                            (stepV3_add_lt64_of_le_max hNkMax hKnRng hj2Lt)
                                          have hKa := hKaF (hkNz (stepV3_pos_of_lt hKLt))
                                          have ⟨hUb, _, lU, _⟩ :=
                                            stepV3_knot_at_bv hIdx hKa hKLt
                                          clear hKa hKLt hIdx hmJ2
                                          sym =>
                                            fsteps_nogrp
                                            ftactic =>
                                              apply stepV3_wp_load64
                                                (stepV3_load_from_frozen hC lU)
                                            fsteps_nogrp
                                            ftactic =>
                                              apply stepV3_wp_call_put_fixed_fr hFix hFlMax hC
                                              intro pU mU hU
                                              have hU' : (StepV3BufState bufPtr capBv.toNat pU
                                                  (em2 ++ stepV3RangeBytes (j2.toNat + 1) fKV) ⋆
                                                  (Eq mSc ⋆ R)) mU := by
                                                dsimp only [Arg.val] at hU
                                                rw [stepV3_bv64_ofInt_toInt hUb] at hU
                                                rw [← stepV3_range_append_step]; dsimp only [fKV]
                                                simpa only [List.append_assoc] using hU
                                              clear hC hU lU hUb
                                              have hj21 := stepV3_bv64_succ_lt
                                                (stepV3_lt64_of_lt32 hKcnt32) hj2Lt
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic =>
                                                    change pc.knotCnt - (j2 + 1).toNat <
                                                      pc.knotCnt - j2.toNat
                                                    rw [hj21]; exact stepV3_meas_step hj2Lt
                                                · ftactic =>
                                                    refine ⟨by rw [hj21]; exact hj2Lt, ?_⟩
                                                    rw [hj21]; exact hU'
                                      · ftactic =>
                                          have hj2End := stepV3_bv_eq_zext hKcnt32 hj2Le
                                            (by assumption)
                                          rw [hj2End] at hmJ2
                                          clear hj2Le hj2End ihJ2 h10' hKst32 hKcnt32 hKnRng
                                          have hEqPc : em2 ++ stepV3RangeBytes pc.knotCnt fKV ++
                                              stepV3AsciiBytes "),.UNSPECIFIED.);\n" ++
                                              stepV3RefBytes ((20 : BitVec 64) +
                                                BitVec.ofNat 64 sc.verts.length * 2 +
                                                BitVec.ofNat 64 sc.ctrlPts.length +
                                                BitVec.ofNat 64 sc.pcurvePts.length +
                                                p * 3 + 1).toNat ++
                                              stepV3AsciiBytes "=DEFINITIONAL_REPRESENTATION('',("
                                                ++
                                              stepV3RefBytes ((20 : BitVec 64) +
                                                BitVec.ofNat 64 sc.verts.length * 2 +
                                                BitVec.ofNat 64 sc.ctrlPts.length +
                                                BitVec.ofNat 64 sc.pcurvePts.length +
                                                p * 3).toNat ++
                                              stepV3AsciiBytes "),#18);\n" ++
                                              stepV3RefBytes ((20 : BitVec 64) +
                                                BitVec.ofNat 64 sc.verts.length * 2 +
                                                BitVec.ofNat 64 sc.ctrlPts.length +
                                                BitVec.ofNat 64 sc.pcurvePts.length +
                                                p * 3 + 2).toNat ++
                                              stepV3AsciiBytes "=PCURVE(''," ++
                                              stepV3RefBytes (stepV3FaceSurfId sc.verts.length
                                                sc.ctrlPts.length sc.pcurvePts.length
                                                sc.pcurves.length sc.edges.length sc.hes.length
                                                sc.loops.length pc.faceId) ++
                                              stepV3AsciiBytes "," ++
                                              stepV3RefBytes ((20 : BitVec 64) +
                                                BitVec.ofNat 64 sc.verts.length * 2 +
                                                BitVec.ofNat 64 sc.ctrlPts.length +
                                                BitVec.ofNat 64 sc.pcurvePts.length +
                                                p * 3 + 1).toNat ++
                                              stepV3AsciiBytes ");\n" =
                                              emitted ++ stepV3RangeBytes (p.toNat + 1)
                                                (fun i => stepV3PcurveOneBytes sc i) := by
                                            rw [hCrvId, hDrId, hPcId, ← stepV3_range_append_step]
                                            dsimp only [em2, em1, em0, stepV3KnotValsBytes, fKV]
                                            have hOne : stepV3PcurveOneBytes sc p.toNat =
                                                stepV3RefBytes (stepV3PcCrvId sc.verts.length
                                                  sc.ctrlPts.length sc.pcurvePts.length p.toNat) ++
                                                stepV3AsciiBytes "=B_SPLINE_CURVE_WITH_KNOTS(''," ++
                                                stepV3DecNatBytes pc.deg ++
                                                stepV3AsciiBytes ",(" ++
                                                stepV3IdSeqBytes (stepV3PcPtId sc.verts.length
                                                  sc.ctrlPts.length pc.ptStart) 1 pc.ptCnt ++
                                                stepV3AsciiBytes "),.UNSPECIFIED.,.F.,.F.,(" ++
                                                stepV3KnotMultsBytes sc.knots pc.knotStart
                                                  pc.knotCnt ++
                                                stepV3AsciiBytes "),(" ++
                                                stepV3KnotValsBytes (stepV3IsScale3 sc.flags)
                                                  sc.knots pc.knotStart pc.knotCnt ++
                                                stepV3AsciiBytes "),.UNSPECIFIED.);\n" ++
                                                stepV3RefBytes (stepV3PcDrId sc.verts.length
                                                  sc.ctrlPts.length sc.pcurvePts.length p.toNat) ++
                                                stepV3AsciiBytes
                                                  "=DEFINITIONAL_REPRESENTATION('',(" ++
                                                stepV3RefBytes (stepV3PcCrvId sc.verts.length
                                                  sc.ctrlPts.length sc.pcurvePts.length p.toNat) ++
                                                stepV3AsciiBytes "),#18);\n" ++
                                                stepV3RefBytes (stepV3PcEntId sc.verts.length
                                                  sc.ctrlPts.length sc.pcurvePts.length p.toNat) ++
                                                stepV3AsciiBytes "=PCURVE(''," ++
                                                stepV3RefBytes (stepV3FaceSurfId sc.verts.length
                                                  sc.ctrlPts.length sc.pcurvePts.length
                                                  sc.pcurves.length sc.edges.length sc.hes.length
                                                  sc.loops.length pc.faceId) ++
                                                stepV3AsciiBytes "," ++
                                                stepV3RefBytes (stepV3PcDrId sc.verts.length
                                                  sc.ctrlPts.length sc.pcurvePts.length p.toNat) ++
                                                stepV3AsciiBytes ");\n" := by
                                              unfold stepV3PcurveOneBytes
                                              rw [stepV3GetD_eq_getElem sc.pcurves p.toNat hpLt]
                                            rw [hOne]; dsimp only [stepV3KnotValsBytes]
                                            simp only [List.append_assoc]
                                          apply stepV3_wp_pcurve_tail hChunk hStr16 hRef hmJ2
                                            hSurfId
                                          · intro m25 h25; rw [hEqPc] at h25
                                            apply hQ _ m25; refine stepV3Scene_thaw hmSc ?_
                                            unfold stepV3PcurvesBytes
                                            rw [← show stepV3Ovf =
                                              (18446744073709551615 : BitVec 64) from rfl]
                                            exact stepV3_ovf_range_fr hpLt h25
                                          · intro p25 m25 h25; rw [hEqPc] at h25
                                            have hp1 := stepV3_bv64_succ_lt hnpc64 hpLt
                                            apply ihP (p25, p + 1, ()) m25
                                            · change sc.pcurves.length - (p + 1).toNat <
                                                sc.pcurves.length - p.toNat
                                              rw [hp1]; exact stepV3_meas_step hpLt
                                            · refine ⟨by rw [hp1]; exact hpLt, ?_⟩
                                              rw [hp1]; exact h25
          · ftactic =>
              have hpEnd := stepV3_bv_eq_of_not_lt hpLe (by assumption) hnpc64
              rw [hpEnd] at hmL
              refine stepV3Scene_thaw hmSc ?_
              unfold stepV3PcurvesBytes; exact hmL

#assert_std3 stepV3_scale3_bv_eq
#assert_std3 stepV3_scale3_bv_eq_not
#assert_std3 stepV3_scale3_nat_eq
#assert_std3 stepV3_wp_call_put_fixed_fr
#assert_std3 stepV3_wp_call_put_u64_fixed_fr
#assert_std3 stepV3_ovf_range_fr
#assert_std3 stepV3_chunk_comma
#assert_std3 stepV3_wp_put_opt_comma
#assert_std3 stepV3_wp_call_put_vec3_fr
#assert_std3 stepV3_wp_call_emit_ax2_fr
#assert_std3 stepV3_buf_ovf_append_mid
#assert_std3 stepV3_range_append_step
#assert_std3 stepV3_bv64_mul_const_toNat
#assert_std3 stepV3_bv64_cpId
#assert_std3 stepV3_bv64_vpId
#assert_std3 stepV3_bv64_ctrlBase
#assert_std3 stepV3_bv64_pcPtBase
#assert_std3 stepV3_bv64_pcBase
#assert_std3 stepV3_bv64_edgeBase
#assert_std3 stepV3_bv64_heBase
#assert_std3 stepV3_bv64_loopBase
#assert_std3 stepV3_bv64_faceBase
#assert_std3 stepV3_bv64_shellBase
#assert_std3 stepV3_bv64_solidBase
#assert_std3 stepV3_wp_call_emit_verts_pts
#assert_std3 stepV3_wp_call_emit_pcurves
#assert_std3 stepV3_wp_call_emit_edge_bspline
#assert_std3 stepV3_wp_call_emit_edge_rat_bspline
#assert_std3 stepV3_wp_call_emit_edge_one
#assert_std3 stepV3_wp_call_emit_edges_hes_loops
#assert_std3 stepV3_c_qc
#assert_std3 stepV3_c_end1
#assert_std3 stepV3_c_end2
#assert_std3 stepV3_c_bs_gc
#assert_std3 stepV3_c_cparen
#assert_std3 stepV3_c_bs_mid
#assert_std3 stepV3_c_pcp
#assert_std3 stepV3_c_bs_tail
#assert_std3 stepV3_c_rat_hdr
#assert_std3 stepV3_c_rat_mid1
#assert_std3 stepV3_c_rat_mid2
#assert_std3 stepV3_c_rat_tail1
#assert_std3 stepV3_c_rat_tail2
#assert_std3 stepV3_bs_idseq_add
#assert_std3 stepV3_knot_idx_add
#assert_std3 stepV3_knot_at_bv
#assert_std3 stepV3_ctrl_w_at_bv
#assert_std3 stepV3_add_lt64_of_le_max
#assert_std3 stepV3_le_max_of_lt
#assert_std3 brep_stepv3_emit_verts_pts_wp
#assert_std3 brep_stepv3_emit_pcurves_wp

end LeanQbe.T.Examples.BRep.Proofs
