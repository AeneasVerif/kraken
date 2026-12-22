/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.StepExportV3
public import LeanQbe.T.Examples.BRep.Ref.StepExportV3
public import LeanQbe.T.Examples.BRep.Spec.StepExportV3
public import LeanQbe.T.Examples.BRep.Proofs.StepExportV3Math
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# FrameCalc V2.10 Core WP Proofs — Formatters, Vec3/Ax2 & Framing (`StepExportV3CoreWp.lean`)

Verifies functions `1`–`14` of `BRep/Src/StepExportV3.lean` (`<= std3`, `0 sorry`, `100%`
`#assert_std3`, FrameCalc V2.10 `framecalc.check true`, `framecalc.foldPk true`):
* `1`–`11`: `put_chunk`, `put_str16`, `dec_len`, `put_u64`, `put_u64_zpad`, `put_u64_fixed`,
  `put_fixed`, `put_ref`, `put_bool`, `put_vec3`, `emit_ax2`.
* `12`–`14`: `emit_roots_a`, `emit_roots_b`, `emit_header`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Src.StepExportV3
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Reusable `wp` Call Combinators (`1`–`14`) -/

public theorem stepV3_wp_call_put_chunk {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aCap aPos aPacked aLen : Arg Val i64} {buf cap pos : BitVec 64}
    {emitted : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv3_put_chunk" brepStepV3PutChunkSpec)
    (hm : (StepV3BufState buf cap.toNat pos emitted ⋆ R) m)
    (hLen : aLen.val.toNat ≤ 8 := by decide)
    (hBuf : aBuf.val = buf := by rfl) (hCap : aCap.val = cap := by rfl)
    (hPos : aPos.val = pos := by rfl)
    (hk : ∀ (pos' : BitVec 64) (m' : Mem 64),
      (StepV3BufState buf cap.toNat pos'
        (emitted ++ stepV3ChunkBytesLE aPacked.val.toNat aLen.val.toNat) ⋆ R) m' →
      wp Γ Q X (k (pos', PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_stepv3_put_chunk" (aBuf, aCap, aPos, aPacked, aLen, PUnit.unit) k) m := by
  refine ⟨fun (pos', _) m' => (StepV3BufState buf cap.toNat pos'
      (emitted ++ stepV3ChunkBytesLE aPacked.val.toNat aLen.val.toNat) ⋆ R) m', X, ?_,
    fun (pos', _) m' h' => hk pos' m' h', fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X
  dsimp only [brepStepV3PutChunkSpec, vals]; rw [hBuf, hCap, hPos]
  exact ⟨emitted, R, hLen, hm, fun _ _ h' => h'⟩

public theorem stepV3_wp_call_put_str16 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aCap aPos aW0 aW1 : Arg Val i64} {buf cap pos : BitVec 64}
    {emitted : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv3_put_str16" brepStepV3PutStr16Spec)
    (hm : (StepV3BufState buf cap.toNat pos emitted ⋆ R) m)
    (hBuf : aBuf.val = buf := by rfl) (hCap : aCap.val = cap := by rfl)
    (hPos : aPos.val = pos := by rfl)
    (hk : ∀ (pos' : BitVec 64) (m' : Mem 64),
      (StepV3BufState buf cap.toNat pos'
        (emitted ++ stepV3ChunkBytesLE aW0.val.toNat 8 ++
          stepV3ChunkBytesLE aW1.val.toNat 8) ⋆ R) m' →
      wp Γ Q X (k (pos', PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_stepv3_put_str16" (aBuf, aCap, aPos, aW0, aW1, PUnit.unit) k) m := by
  refine ⟨fun (pos', _) m' => (StepV3BufState buf cap.toNat pos'
      (emitted ++ stepV3ChunkBytesLE aW0.val.toNat 8 ++
        stepV3ChunkBytesLE aW1.val.toNat 8) ⋆ R) m', X, ?_,
    fun (pos', _) m' h' => hk pos' m' h', fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X
  dsimp only [brepStepV3PutStr16Spec, vals]; rw [hBuf, hCap, hPos]
  exact ⟨emitted, R, hm, fun _ _ h' => h'⟩

public theorem stepV3_wp_call_dec_len {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aV : Arg Val i64} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv3_dec_len" brepStepV3DecLenSpec)
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (stepV3DecNatLen aV.val.toNat), PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64]) (bs := [i64])
      "brep_stepv3_dec_len" (aV, PUnit.unit) k) m := by
  refine ⟨fun (r, _) m' => r = BitVec.ofNat 64 (stepV3DecNatLen aV.val.toNat) ∧ m' = m, X, ?_,
    fun (_, _) _ ⟨hr, hm'⟩ => hr ▸ hm' ▸ hk, fun _ _ _ _ hx => hx⟩
  exact hHas _ m _ X ⟨rfl, rfl⟩

public theorem stepV3_wp_call_put_u64 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aCap aPos aV : Arg Val i64} {buf cap pos : BitVec 64}
    {emitted : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv3_put_u64" brepStepV3PutU64Spec)
    (hm : (StepV3BufState buf cap.toNat pos emitted ⋆ R) m)
    (hBuf : aBuf.val = buf := by rfl) (hCap : aCap.val = cap := by rfl)
    (hPos : aPos.val = pos := by rfl)
    (hk : ∀ (pos' : BitVec 64) (m' : Mem 64),
      (StepV3BufState buf cap.toNat pos' (emitted ++ stepV3DecNatBytes aV.val.toNat) ⋆ R) m' →
      wp Γ Q X (k (pos', PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
      "brep_stepv3_put_u64" (aBuf, aCap, aPos, aV, PUnit.unit) k) m := by
  refine ⟨fun (pos', _) m' => (StepV3BufState buf cap.toNat pos'
      (emitted ++ stepV3DecNatBytes aV.val.toNat) ⋆ R) m', X, ?_,
    fun (pos', _) m' h' => hk pos' m' h', fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X
  dsimp only [brepStepV3PutU64Spec, vals]; rw [hBuf, hCap, hPos]
  exact ⟨emitted, R, hm, fun _ _ h' => h'⟩

public theorem stepV3_wp_call_put_u64_zpad {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aCap aPos aV aD : Arg Val i64} {buf cap pos : BitVec 64}
    {emitted : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv3_put_u64_zpad" brepStepV3PutU64ZpadSpec)
    (hm : (StepV3BufState buf cap.toNat pos emitted ⋆ R) m)
    (hD1 : 1 ≤ aD.val.toNat := by decide) (hD6 : aD.val.toNat ≤ 6 := by decide)
    (hBuf : aBuf.val = buf := by rfl) (hCap : aCap.val = cap := by rfl)
    (hPos : aPos.val = pos := by rfl)
    (hk : ∀ (pos' : BitVec 64) (m' : Mem 64),
      (StepV3BufState buf cap.toNat pos'
        (emitted ++ stepV3DecFixedBytes aD.val.toNat aV.val.toNat) ⋆ R) m' →
      wp Γ Q X (k (pos', PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_stepv3_put_u64_zpad" (aBuf, aCap, aPos, aV, aD, PUnit.unit) k) m := by
  refine ⟨fun (pos', _) m' => (StepV3BufState buf cap.toNat pos'
      (emitted ++ stepV3DecFixedBytes aD.val.toNat aV.val.toNat) ⋆ R) m', X, ?_,
    fun (pos', _) m' h' => hk pos' m' h', fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X
  dsimp only [brepStepV3PutU64ZpadSpec, vals]; rw [hBuf, hCap, hPos]
  exact ⟨emitted, R, hD1, hD6, hm, fun _ _ h' => h'⟩

public theorem stepV3_wp_call_put_u64_fixed {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aCap aPos aMag aS3 : Arg Val i64} {buf cap pos s3 : BitVec 64}
    {emitted : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv3_put_u64_fixed" brepStepV3PutU64FixedSpec)
    (hm : (StepV3BufState buf cap.toNat pos emitted ⋆ R) m)
    (hBuf : aBuf.val = buf := by rfl) (hCap : aCap.val = cap := by rfl)
    (hPos : aPos.val = pos := by rfl) (hS3 : aS3.val = s3 := by rfl)
    (hk : ∀ (pos' : BitVec 64) (m' : Mem 64),
      (StepV3BufState buf cap.toNat pos'
        (emitted ++ stepV3FixedU64Bytes (s3.toNat ≠ 0) aMag.val.toNat) ⋆ R) m' →
      wp Γ Q X (k (pos', PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_stepv3_put_u64_fixed" (aBuf, aCap, aPos, aMag, aS3, PUnit.unit) k) m := by
  refine ⟨fun (pos', _) m' => (StepV3BufState buf cap.toNat pos'
      (emitted ++ stepV3FixedU64Bytes (s3.toNat ≠ 0) aMag.val.toNat) ⋆ R) m', X, ?_,
    fun (pos', _) m' h' => hk pos' m' h', fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X
  dsimp only [brepStepV3PutU64FixedSpec, vals]; rw [hBuf, hCap, hPos, hS3]
  exact ⟨emitted, R, hm, fun _ _ h' => h'⟩

public theorem stepV3_wp_call_put_fixed {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aCap aPos aV aS3 : Arg Val i64} {buf cap pos s3 : BitVec 64}
    {emitted : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv3_put_fixed" brepStepV3PutFixedSpec)
    (hm : (StepV3BufState buf cap.toNat pos emitted ⋆ R) m)
    (hBuf : aBuf.val = buf := by rfl) (hCap : aCap.val = cap := by rfl)
    (hPos : aPos.val = pos := by rfl) (hS3 : aS3.val = s3 := by rfl)
    (hk : ∀ (pos' : BitVec 64) (m' : Mem 64),
      (StepV3BufState buf cap.toNat pos'
        (emitted ++ stepV3FixedI64Bytes (s3.toNat ≠ 0) aV.val.toInt) ⋆ R) m' →
      wp Γ Q X (k (pos', PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_stepv3_put_fixed" (aBuf, aCap, aPos, aV, aS3, PUnit.unit) k) m := by
  refine ⟨fun (pos', _) m' => (StepV3BufState buf cap.toNat pos'
      (emitted ++ stepV3FixedI64Bytes (s3.toNat ≠ 0) aV.val.toInt) ⋆ R) m', X, ?_,
    fun (pos', _) m' h' => hk pos' m' h', fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X
  dsimp only [brepStepV3PutFixedSpec, vals]; rw [hBuf, hCap, hPos, hS3]
  exact ⟨emitted, R, hm, fun _ _ h' => h'⟩

public theorem stepV3_wp_call_put_ref {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aCap aPos aId : Arg Val i64} {buf cap pos : BitVec 64}
    {emitted : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv3_put_ref" brepStepV3PutRefSpec)
    (hm : (StepV3BufState buf cap.toNat pos emitted ⋆ R) m)
    (hBuf : aBuf.val = buf := by rfl) (hCap : aCap.val = cap := by rfl)
    (hPos : aPos.val = pos := by rfl)
    (hk : ∀ (pos' : BitVec 64) (m' : Mem 64),
      (StepV3BufState buf cap.toNat pos' (emitted ++ stepV3RefBytes aId.val.toNat) ⋆ R) m' →
      wp Γ Q X (k (pos', PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
      "brep_stepv3_put_ref" (aBuf, aCap, aPos, aId, PUnit.unit) k) m := by
  refine ⟨fun (pos', _) m' => (StepV3BufState buf cap.toNat pos'
      (emitted ++ stepV3RefBytes aId.val.toNat) ⋆ R) m', X, ?_,
    fun (pos', _) m' h' => hk pos' m' h', fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X
  dsimp only [brepStepV3PutRefSpec, vals]; rw [hBuf, hCap, hPos]
  exact ⟨emitted, R, hm, fun _ _ h' => h'⟩

public theorem stepV3_wp_call_put_bool {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aCap aPos aB : Arg Val i64} {buf cap pos : BitVec 64}
    {emitted : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv3_put_bool" brepStepV3PutBoolSpec)
    (hm : (StepV3BufState buf cap.toNat pos emitted ⋆ R) m)
    (hBuf : aBuf.val = buf := by rfl) (hCap : aCap.val = cap := by rfl)
    (hPos : aPos.val = pos := by rfl)
    (hk : ∀ (pos' : BitVec 64) (m' : Mem 64),
      (StepV3BufState buf cap.toNat pos' (emitted ++ stepV3BoolBytes aB.val.toNat) ⋆ R) m' →
      wp Γ Q X (k (pos', PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
      "brep_stepv3_put_bool" (aBuf, aCap, aPos, aB, PUnit.unit) k) m := by
  refine ⟨fun (pos', _) m' => (StepV3BufState buf cap.toNat pos'
      (emitted ++ stepV3BoolBytes aB.val.toNat) ⋆ R) m', X, ?_,
    fun (pos', _) m' h' => hk pos' m' h', fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X
  dsimp only [brepStepV3PutBoolSpec, vals]; rw [hBuf, hCap, hPos]
  exact ⟨emitted, R, hm, fun _ _ h' => h'⟩

public theorem stepV3_wp_call_put_vec3 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aCap aPos aVec aS3 : Arg Val i64} {buf cap pos vecPtr s3 : BitVec 64}
    {v : StepV3Vec3Model} {emitted : List UInt8} {P R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv3_put_vec3" brepStepV3PutVec3Spec)
    (hP : ∀ m0, P m0 → StepV3Vec3At vecPtr v m0)
    (hm : (StepV3BufState buf cap.toNat pos emitted ⋆ P ⋆ R) m)
    (hBuf : aBuf.val = buf := by rfl) (hCap : aCap.val = cap := by rfl)
    (hPos : aPos.val = pos := by rfl) (hVec : aVec.val = vecPtr := by rfl)
    (hS3 : aS3.val = s3 := by rfl)
    (hk : ∀ (pos' : BitVec 64) (m' : Mem 64),
      (StepV3BufState buf cap.toNat pos' (emitted ++ stepV3Vec3Bytes (s3.toNat ≠ 0) v) ⋆
        P ⋆ R) m' →
      wp Γ Q X (k (pos', PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_stepv3_put_vec3" (aBuf, aCap, aPos, aVec, aS3, PUnit.unit) k) m := by
  refine ⟨fun (pos', _) m' => (StepV3BufState buf cap.toNat pos'
      (emitted ++ stepV3Vec3Bytes (s3.toNat ≠ 0) v) ⋆ P ⋆ R) m', X, ?_,
    fun (pos', _) m' h' => hk pos' m' h', fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X
  dsimp only [brepStepV3PutVec3Spec, vals]; rw [hBuf, hCap, hPos, hVec, hS3]
  exact ⟨v, emitted, P, R, hP, hm, fun _ _ h' => h'⟩

public theorem stepV3_wp_call_emit_ax2 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aCap aPos aBase aFr aS3 : Arg Val i64} {buf cap pos baseId frPtr s3 : BitVec 64}
    {fr : StepV3FrameModel} {emitted : List UInt8} {P R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv3_emit_ax2" brepStepV3EmitAx2Spec)
    (hBaseFit : baseId.toNat + 3 < 2 ^ 64)
    (hP : ∀ m0, P m0 → StepV3FrameAt frPtr fr m0)
    (hm : (StepV3BufState buf cap.toNat pos emitted ⋆ P ⋆ R) m)
    (hBuf : aBuf.val = buf := by rfl) (hCap : aCap.val = cap := by rfl)
    (hPos : aPos.val = pos := by rfl) (hBase : aBase.val = baseId := by rfl)
    (hFr : aFr.val = frPtr := by rfl) (hS3 : aS3.val = s3 := by rfl)
    (hk : ∀ (pos' : BitVec 64) (m' : Mem 64),
      (StepV3BufState buf cap.toNat pos'
        (emitted ++ stepV3Ax2Bytes (s3.toNat ≠ 0) baseId.toNat fr) ⋆ P ⋆ R) m' →
      wp Γ Q X (k (pos', PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_stepv3_emit_ax2" (aBuf, aCap, aPos, aBase, aFr, aS3, PUnit.unit) k) m := by
  refine ⟨fun (pos', _) m' => (StepV3BufState buf cap.toNat pos'
      (emitted ++ stepV3Ax2Bytes (s3.toNat ≠ 0) baseId.toNat fr) ⋆ P ⋆ R) m', X, ?_,
    fun (pos', _) m' h' => hk pos' m' h', fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X
  dsimp only [brepStepV3EmitAx2Spec, vals]; rw [hBuf, hCap, hPos, hBase, hFr, hS3]
  exact ⟨fr, emitted, P, R, hBaseFit, hP, hm, fun _ _ h' => h'⟩

public theorem stepV3_wp_call_emit_roots_a {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aCap aPos : Arg Val i64} {buf cap pos : BitVec 64}
    {emitted : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv3_emit_roots_a" brepStepV3EmitRootsASpec)
    (hm : (StepV3BufState buf cap.toNat pos emitted ⋆ R) m)
    (hBuf : aBuf.val = buf := by rfl) (hCap : aCap.val = cap := by rfl)
    (hPos : aPos.val = pos := by rfl)
    (hk : ∀ (pos' : BitVec 64) (m' : Mem 64),
      (StepV3BufState buf cap.toNat pos' (emitted ++ stepV3RootsABytes) ⋆ R) m' →
      wp Γ Q X (k (pos', PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64])
      "brep_stepv3_emit_roots_a" (aBuf, aCap, aPos, PUnit.unit) k) m := by
  refine ⟨fun (pos', _) m' => (StepV3BufState buf cap.toNat pos'
      (emitted ++ stepV3RootsABytes) ⋆ R) m', X, ?_,
    fun (pos', _) m' h' => hk pos' m' h', fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X
  dsimp only [brepStepV3EmitRootsASpec, vals]; rw [hBuf, hCap, hPos]
  exact ⟨emitted, R, hm, fun _ _ h' => h'⟩

public theorem stepV3_wp_call_emit_roots_b {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aCap aPos aMode : Arg Val i64} {buf cap pos mode : BitVec 64}
    {emitted : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv3_emit_roots_b" brepStepV3EmitRootsBSpec)
    (hm : (StepV3BufState buf cap.toNat pos emitted ⋆ R) m)
    (hBuf : aBuf.val = buf := by rfl) (hCap : aCap.val = cap := by rfl)
    (hPos : aPos.val = pos := by rfl) (hMode : aMode.val = mode := by rfl)
    (hk : ∀ (pos' : BitVec 64) (m' : Mem 64),
      (StepV3BufState buf cap.toNat pos'
        (emitted ++ (if mode.toNat = 0 then stepV3RootsBBytes else stepV3FooterBytes)) ⋆
        R) m' →
      wp Γ Q X (k (pos', PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
      "brep_stepv3_emit_roots_b" (aBuf, aCap, aPos, aMode, PUnit.unit) k) m := by
  refine ⟨fun (pos', _) m' => (StepV3BufState buf cap.toNat pos'
      (emitted ++ (if mode.toNat = 0 then stepV3RootsBBytes else stepV3FooterBytes)) ⋆
      R) m', X, ?_,
    fun (pos', _) m' h' => hk pos' m' h', fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X
  dsimp only [brepStepV3EmitRootsBSpec, vals]; rw [hBuf, hCap, hPos, hMode]
  exact ⟨emitted, R, hm, fun _ _ h' => h'⟩

public theorem stepV3_wp_call_emit_header {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aCap aPos aAp242 : Arg Val i64} {buf cap pos ap : BitVec 64}
    {emitted : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv3_emit_header" brepStepV3EmitHeaderSpec)
    (hm : (StepV3BufState buf cap.toNat pos emitted ⋆ R) m)
    (hBuf : aBuf.val = buf := by rfl) (hCap : aCap.val = cap := by rfl)
    (hPos : aPos.val = pos := by rfl) (hAp : aAp242.val = ap := by rfl)
    (hk : ∀ (pos' : BitVec 64) (m' : Mem 64),
      (StepV3BufState buf cap.toNat pos'
        (emitted ++ stepV3HeaderBytes (ap.toNat ≠ 0)) ⋆ R) m' →
      wp Γ Q X (k (pos', PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
      "brep_stepv3_emit_header" (aBuf, aCap, aPos, aAp242, PUnit.unit) k) m := by
  refine ⟨fun (pos', _) m' => (StepV3BufState buf cap.toNat pos'
      (emitted ++ stepV3HeaderBytes (ap.toNat ≠ 0)) ⋆ R) m', X, ?_,
    fun (pos', _) m' h' => hk pos' m' h', fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X
  dsimp only [brepStepV3EmitHeaderSpec, vals]; rw [hBuf, hCap, hPos, hAp]
  exact ⟨emitted, R, hm, fun _ _ h' => h'⟩

/-! ## 2. Private Arithmetic & Byte-Store Helpers -/

private theorem stepV3MaxCap_lt_pow64 : stepV3MaxCap < 2 ^ 64 := by decide

private theorem stepV3_lt_pow64_of_le_cap {a cap : Nat}
    (ha : a ≤ cap) (hCap : cap ≤ stepV3MaxCap) : a < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_trans ha hCap) stepV3MaxCap_lt_pow64

private theorem stepV3_add_gt_of_sub_lt {cap len pos : BitVec 64} {em : Nat}
    (hNotLt : ¬ cap.toNat < len.toNat) (hSubLt : (cap - len).toNat < pos.toNat)
    (hPos : pos.toNat = em) : cap.toNat < em + len.toNat := by
  have hLe : len.toNat ≤ cap.toNat := Nat.le_of_not_lt hNotLt
  rw [stepV3_bv64_sub_toNat hLe, hPos] at hSubLt
  exact Nat.sub_add_cancel hLe ▸ Nat.add_lt_add_right hSubLt len.toNat

private theorem stepV3_add_le_of_not_sub_lt {cap len pos : BitVec 64} {em : Nat}
    (hNotLt : ¬ cap.toNat < len.toNat) (hNotSubLt : ¬ (cap - len).toNat < pos.toNat)
    (hPos : pos.toNat = em) : em + len.toNat ≤ cap.toNat := by
  have hLe : len.toNat ≤ cap.toNat := Nat.le_of_not_lt hNotLt
  have hPosLe : em ≤ cap.toNat - len.toNat := by
    rw [← hPos, ← stepV3_bv64_sub_toNat hLe]; exact Nat.le_of_not_lt hNotSubLt
  exact Nat.sub_add_cancel hLe ▸ Nat.add_le_add_right hPosLe len.toNat

private theorem stepV3_nat_add_sub_add_eq {em n cap : Nat} (hFit : em + n ≤ cap) :
    n + (cap - (em + n)) = cap - em := by omega

private theorem stepV3_nat_sub_pred_eq {a b : Nat} (hb : 0 < b) (hle : b ≤ a) :
    a - (b - 1) = (a - b) + 1 := by omega

private theorem stepV3_nat_sub_add_succ_eq {cap em k : Nat} (hFit : em + (k + 1) ≤ cap) :
    cap - (em + k) = cap - (em + (k + 1)) + 1 := by omega

private theorem stepV3_toBytes1_bv8_eq (b : BitVec 8) :
    Int.toBytes 1 b.toInt = [UInt8.ofNat b.toNat] := by
  have hlt : (b.toNat : Int) < (2 ^ 8 : Int) := Int.ofNat_lt.mpr b.isLt
  have hti := BitVec.toInt_eq_toNat_cond (x := b)
  simp only [Int.toBytes, Int.take]
  split at hti
  · rw [hti, Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt]; rfl
  · have hsub : ((b.toNat : Int) - (2 ^ 8 : Nat)) % (2 ^ 8 : Int) = (b.toNat : Int) := by
      rw [Int.sub_eq_add_neg, show -((2 ^ 8 : Nat) : Int) = (-1) * (2 ^ 8 : Int) from rfl,
        Int.add_mul_emod_self_right, Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt]
    rw [hti, hsub]; rfl

private theorem stepV3_bytes_append_eq (a : BitVec 64) (xs ys : List UInt8)
    (hFit : xs.length + ys.length ≤ 2 ^ 64) :
    bytes a (xs ++ ys) = (bytes a xs ⋆ bytes (a + BitVec.ofNat 64 xs.length) ys) :=
  eq_append_At a xs ys hFit

private theorem stepV3_bytes_append_frame {a : BitVec 64} {xs ys : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hFit : xs.length + ys.length ≤ 2 ^ 64)
    (hm : (bytes a xs ⋆ bytes (a + BitVec.ofNat 64 xs.length) ys ⋆ R) m) :
    (bytes a (xs ++ ys) ⋆ R) m := by
  have h1 : ((bytes a xs ⋆ bytes (a + BitVec.ofNat 64 xs.length) ys) ⋆ R) m := by fperm hm
  rwa [← stepV3_bytes_append_eq a xs ys hFit] at h1

private theorem stepV3_bytes_cons_frame {a : BitVec 64} {b : UInt8} {ys : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hFit : 1 + ys.length ≤ 2 ^ 64)
    (hm : (bytes a [b] ⋆ bytes (a + 1#64) ys ⋆ R) m) :
    (bytes a (b :: ys) ⋆ R) m :=
  stepV3_bytes_append_frame (xs := [b]) (ys := ys) (by simpa using hFit) hm

private theorem stepV3_bytes_store_front_step {base : BitVec 64} {pre bs pk : List UInt8}
    {bv : BitVec 8} {b : UInt8} {R : Mem 64 → Prop} {m' : Mem 64} {rem : Nat}
    (hBs : bs.length = rem + 1) (hFit : pre.length + rem + 1 ≤ 2 ^ 64)
    (hPk : pk = Int.toBytes 1 bv.toInt ++ bs.drop 1) (hB : UInt8.ofNat bv.toNat = b)
    (hm : (bytes base pre ⋆ (bytes (base + BitVec.ofNat 64 pre.length) pk ⋆ R)) m') :
    (bytes base (pre ++ [b]) ⋆
      region (base + BitVec.ofNat 64 (pre.length + 1)) rem ⋆ R) m' := by
  rw [hPk, stepV3_toBytes1_bv8_eq, hB] at hm
  have hDropLen : (bs.drop 1).length = rem := by simp [hBs]
  have h1Rem : [b].length + (bs.drop 1).length ≤ 2 ^ 64 := by
    rw [List.length_singleton, hDropLen]; omega
  rw [stepV3_bytes_append_eq (base + BitVec.ofNat 64 pre.length) [b] (bs.drop 1) h1Rem,
    List.length_singleton, ptr_add_ofNat_assoc] at hm
  have hm1 : (bytes base pre ⋆ bytes (base + BitVec.ofNat 64 pre.length) [b] ⋆
      (bytes (base + BitVec.ofNat 64 (pre.length + 1)) (bs.drop 1) ⋆ R)) m' := by fperm hm
  have hm2 := stepV3_bytes_append_frame (by rw [List.length_singleton]; omega) hm1
  have hm3 : (bytes (base + BitVec.ofNat 64 (pre.length + 1)) (bs.drop 1) ⋆
      (bytes base (pre ++ [b]) ⋆ R)) m' := by fperm hm2
  have hm4 : (region (base + BitVec.ofNat 64 (pre.length + 1)) rem ⋆
      (bytes base (pre ++ [b]) ⋆ R)) m' :=
    sep_mono (fun _ hx => hDropLen ▸ bytes_to_region hx) hm3
  fperm hm4

private theorem stepV3_bytes_store_back_step {a : BitVec 64} {bs pk suf : List UInt8}
    {bv : BitVec 8} {b : UInt8} {R : Mem 64 → Prop} {m' : Mem 64} {rem : Nat}
    (hBs : bs.length = rem + 1) (hFit : rem + 1 + suf.length ≤ 2 ^ 64)
    (hPk : pk = bs.take rem ++ Int.toBytes 1 bv.toInt ++ bs.drop (rem + 1))
    (hB : UInt8.ofNat bv.toNat = b)
    (hm : (bytes a pk ⋆ (bytes (a + BitVec.ofNat 64 (rem + 1)) suf ⋆ R)) m') :
    (region a rem ⋆ bytes (a + BitVec.ofNat 64 rem) (b :: suf) ⋆ R) m' := by
  have hDropNil : bs.drop (rem + 1) = [] := List.drop_eq_nil_of_le (Nat.le_of_eq hBs)
  have hTakeLen : (bs.take rem).length = rem :=
    List.length_take_of_le (hBs ▸ Nat.le_succ rem)
  rw [hPk, hDropNil, List.append_nil, stepV3_toBytes1_bv8_eq, hB] at hm
  have hTake1 : (bs.take rem).length + [b].length ≤ 2 ^ 64 := by
    rw [hTakeLen, List.length_singleton]; omega
  rw [stepV3_bytes_append_eq a (bs.take rem) [b] hTake1, hTakeLen] at hm
  have hm1 : (bytes (a + BitVec.ofNat 64 rem) [b] ⋆
      bytes (a + BitVec.ofNat 64 rem + 1#64) suf ⋆
      (bytes a (bs.take rem) ⋆ R)) m' := by rw [ptr_add_ofNat_assoc]; fperm hm
  have hm2 := stepV3_bytes_cons_frame (by omega) hm1
  have hm3 : (bytes a (bs.take rem) ⋆
      (bytes (a + BitVec.ofNat 64 rem) (b :: suf) ⋆ R)) m' := by fperm hm2
  have hm4 : (region a rem ⋆ (bytes (a + BitVec.ofNat 64 rem) (b :: suf) ⋆ R)) m' :=
    sep_mono (fun _ hx => hTakeLen ▸ bytes_to_region hx) hm3
  fperm hm4

/-! ## 3. Tier A/B Byte, Decimal, Vec3 & Ax2 WP Proofs (`1`–`11`) -/

/-- 1. `brep_stepv3_put_chunk_wp`. -/
public theorem brep_stepv3_put_chunk_wp (Γ : Env) :
    ∀ xs m Q X, brepStepV3PutChunkSpec xs m Q X →
      Func.wp Γ brep_stepv3_put_chunk.body xs m Q X := by
  dsimp [brep_stepv3_put_chunk]
  rintro ⟨bufPtr, capBv, posBv, packedBv, lenBv, ⟨⟩⟩ m Q X ⟨emitted, R, hLen8, hm, hQ⟩
  dsimp only [Func.wp, brep_stepv3_put_chunk_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hEq : posBv = stepV3Ovf := by assumption
        subst hEq; exact stepV3BufState_ovf_append hm
    · ftactic =>
        have hgt : capBv.toNat < lenBv.toNat := by assumption
        refine stepV3BufState_to_ovf ?_ hm
        rw [List.length_append, stepV3ChunkBytesLE_length]; omega
    · ftactic =>
        have hNe : posBv ≠ stepV3Ovf := by assumption
        obtain ⟨hCap, hEmLe, hPosEq, _⟩ := stepV3BufState_active_elim hNe hm
        have hPosNat : posBv.toNat = emitted.length := by
          rw [hPosEq, stepV3_bv64_ofNat_toNat (stepV3_lt_pow64_of_le_cap hEmLe hCap)]
        refine stepV3BufState_to_ovf ?_ hm
        rw [List.length_append, stepV3ChunkBytesLE_length]
        exact stepV3_add_gt_of_sub_lt (by assumption) (by assumption) hPosNat
    · ftactic =>
        have hNe : posBv ≠ stepV3Ovf := by assumption
        obtain ⟨hCap, hEmLe, hPosEq, hmAct⟩ := stepV3BufState_active_elim hNe hm
        have hPosNat : posBv.toNat = emitted.length := by
          rw [hPosEq, stepV3_bv64_ofNat_toNat (stepV3_lt_pow64_of_le_cap hEmLe hCap)]
        have hFit : emitted.length + lenBv.toNat ≤ capBv.toNat :=
          stepV3_add_le_of_not_sub_lt (by assumption) (by assumption) hPosNat
        floop_inv
          (inv := fun (v, k, ()) ml =>
            k.toNat ≤ lenBv.toNat ∧
            v.toNat = packedBv.toNat / 256 ^ k.toNat ∧
            (bytes bufPtr (emitted ++ stepV3ChunkBytesLE packedBv.toNat k.toNat) ⋆
              region (bufPtr + BitVec.ofNat 64 (emitted.length + k.toNat))
                (capBv.toNat - (emitted.length + k.toNat)) ⋆ R) ml)
          (μ := fun (_, k, ()) => lenBv.toNat - k.toNat)
        · fjump
          refine ⟨Nat.zero_le _, by simp, ?_⟩
          simpa [stepV3ChunkBytesLE] using hmAct
        · rename_i ml ih hkLe hvEq hmL
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hkLt : k.toNat < lenBv.toNat := by assumption
                have hk1 : (k + 1).toNat = k.toNat + 1 :=
                  stepV3_bv64_add_toNat (by change k.toNat + 1 < 2 ^ 64; omega)
                change lenBv.toNat - (k + 1).toNat < lenBv.toNat - k.toNat
                rw [hk1]; omega
            · ftactic =>
                rename_i bs hbs pk hpk _ hm'
                have hkLt : k.toNat < lenBv.toNat := by assumption
                have hk1 : (k + 1).toNat = k.toNat + 1 :=
                  stepV3_bv64_add_toNat (by change k.toNat + 1 < 2 ^ 64; omega)
                have hFit1 : emitted.length + (k.toNat + 1) ≤ capBv.toNat := by omega
                refine ⟨by omega, ?_, ?_⟩
                · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
                    show 2 ^ 8 = 256 from rfl, hvEq, hk1, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
                · rw [hk1, stepV3ChunkBytesLE_succ_right, ← List.append_assoc]
                  have hPreLen : (emitted ++ stepV3ChunkBytesLE packedBv.toNat k.toNat).length =
                      emitted.length + k.toNat := by
                    rw [List.length_append, stepV3ChunkBytesLE_length]
                  have hB : UInt8.ofNat (BitVec.setWidth 8 (v &&& 255#64)).toNat =
                      UInt8.ofNat ((packedBv.toNat / 256 ^ k.toNat) % 256) := by
                    rw [stepV3_bv64_and_ff_setWidth8, hvEq, UInt8.toNat_toBitVec, UInt8.ofNat_toNat]
                  have hStepFit : (emitted ++ stepV3ChunkBytesLE packedBv.toNat k.toNat).length +
                      (capBv.toNat - (emitted.length + (k.toNat + 1))) + 1 ≤ 2 ^ 64 := by
                    rw [hPreLen]; have := stepV3MaxCap_lt_pow64; omega
                  have hStep := stepV3_bytes_store_front_step
                    (rem := capBv.toNat - (emitted.length + (k.toNat + 1)))
                    (bs.1.trans (stepV3_nat_sub_add_succ_eq hFit1)) hStepFit hpk hB
                    (by rw [hPreLen]; exact hm')
                  rw [hPreLen, Nat.add_assoc] at hStep; exact hStep
            · ftactic =>
                have hkEq : k.toNat = lenBv.toNat := by omega
                rw [hkEq] at hmL
                have hLenEq : (emitted ++ stepV3ChunkBytesLE packedBv.toNat lenBv.toNat).length =
                    emitted.length + lenBv.toNat := by
                  rw [List.length_append, stepV3ChunkBytesLE_length]
                have hFitLt : emitted.length + lenBv.toNat < 2 ^ 64 :=
                  stepV3_lt_pow64_of_le_cap hFit hCap
                have hEndEq : posBv + lenBv =
                    BitVec.ofNat 64
                      (emitted ++ stepV3ChunkBytesLE packedBv.toNat lenBv.toNat).length := by
                  rw [hLenEq]; apply BitVec.eq_of_toNat_eq
                  rw [stepV3_bv64_add_toNat (hPosNat ▸ hFitLt), hPosNat,
                    stepV3_bv64_ofNat_toNat hFitLt]
                rw [hEndEq]
                refine stepV3BufState_active_intro hCap (hLenEq ▸ hFit) ?_
                rw [hLenEq]; exact hmL

/-- 2. `brep_stepv3_put_str16_wp`. -/
public theorem brep_stepv3_put_str16_wp (Γ : Env)
    (hChunk : Γ.Has "brep_stepv3_put_chunk" brepStepV3PutChunkSpec) :
    ∀ xs m Q X, brepStepV3PutStr16Spec xs m Q X →
      Func.wp Γ brep_stepv3_put_str16.body xs m Q X := by
  dsimp [brep_stepv3_put_str16]
  rintro ⟨bufPtr, capBv, posBv, w0Bv, w1Bv, ⟨⟩⟩ m Q X ⟨emitted, R, hm, hQ⟩
  dsimp only [Func.wp, brep_stepv3_put_str16_body]
  apply stepV3_wp_call_put_chunk hChunk hm; intro p1 m1 h1
  apply stepV3_wp_call_put_chunk hChunk h1; intro p2 m2 h2
  exact hQ p2 m2 h2

/-- 3. `brep_stepv3_dec_len_wp`. -/
public theorem brep_stepv3_dec_len_wp (Γ : Env) :
    ∀ xs m Q X, brepStepV3DecLenSpec xs m Q X →
      Func.wp Γ brep_stepv3_dec_len.body xs m Q X := by
  dsimp [brep_stepv3_dec_len]
  rintro ⟨vBv, ⟨⟩⟩ m Q X hQ
  dsimp only [brepStepV3DecLenSpec] at hQ
  dsimp only [Func.wp, brep_stepv3_dec_len_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hlt : vBv.toNat < 10 := by assumption
        have hdl : stepV3DecNatLen vBv.toNat = 1 := by unfold stepV3DecNatLen; rw [ite_eq_left hlt]
        rw [hdl] at hQ; exact hQ
    · ftactic =>
        have hge : ¬ vBv.toNat < 10 := by assumption
        have hdl : stepV3DecNatLen vBv.toNat = stepV3DecNatLenAux 21 vBv.toNat := by
          unfold stepV3DecNatLen; rw [ite_eq_right hge]
        floop_inv
          (inv := fun (v, n, ()) ml =>
            ml = m ∧ n.toNat ≤ 20 ∧
            n.toNat + stepV3DecNatLenAux 21 v.toNat = stepV3DecNatLen vBv.toNat)
          (μ := fun (v, _, ()) => v.toNat)
        · fjump; exact ⟨rfl, Nat.zero_le _, by simp [hdl]⟩
        · rename_i ml ih hnLe hSum
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hvPos : 0 < v.toNat := by assumption
                have hDiv : (v / (10 : BitVec 64)).toNat = v.toNat / 10 :=
                  (stepV3_bv64_div_rem_toNat v 10 (by decide)).1
                change (v / (10 : BitVec 64)).toNat < v.toNat; rw [hDiv]; omega
            · ftactic =>
                have hvPos : 0 < v.toNat := by assumption
                have hStep := stepV3DecNatLenAux_step hvPos v.isLt
                have hDiv : (v / (10 : BitVec 64)).toNat = v.toNat / 10 :=
                  (stepV3_bv64_div_rem_toNat v 10 (by decide)).1
                have hdlLe : stepV3DecNatLen vBv.toNat ≤ 20 := (stepV3DecNatLen_bounds vBv.isLt).2.1
                have hn1 : (n + 1).toNat = n.toNat + 1 :=
                  stepV3_bv64_add_toNat (by change n.toNat + 1 < 2 ^ 64; omega)
                rw [hStep, ← Nat.add_assoc] at hSum
                exact ⟨rfl, by rw [hn1]; omega, by rw [hn1, hDiv]; exact hSum⟩
            · ftactic =>
                have hv0 : v.toNat = 0 :=
                  Nat.eq_zero_of_le_zero (Nat.le_of_not_lt (by assumption))
                have hAux0 : stepV3DecNatLenAux 21 0 = 0 := rfl
                rw [hv0, hAux0, Nat.add_zero] at hSum
                have hnEq : n = BitVec.ofNat 64 (stepV3DecNatLen vBv.toNat) := by
                  apply BitVec.eq_of_toNat_eq
                  rw [hSum, stepV3_bv64_ofNat_toNat
                    (Nat.lt_of_le_of_lt (stepV3DecNatLen_bounds vBv.isLt).2.1 (by decide))]
                rw [hnEq]; exact hQ

/-- 4. `brep_stepv3_put_u64_wp`. -/
public theorem brep_stepv3_put_u64_wp (Γ : Env)
    (hDecLen : Γ.Has "brep_stepv3_dec_len" brepStepV3DecLenSpec) :
    ∀ xs m Q X, brepStepV3PutU64Spec xs m Q X →
      Func.wp Γ brep_stepv3_put_u64.body xs m Q X := by
  dsimp [brep_stepv3_put_u64]
  rintro ⟨bufPtr, capBv, posBv, vBv, ⟨⟩⟩ m Q X ⟨emitted, R, hm, hQ⟩
  dsimp only [Func.wp, brep_stepv3_put_u64_body]
  apply stepV3_wp_call_dec_len hDecLen
  dsimp only [Arg.val]
  have ⟨hDlPos, hDlLe20, hDlPow⟩ := stepV3DecNatLen_bounds vBv.isLt
  have hDlNat : (BitVec.ofNat 64 (stepV3DecNatLen vBv.toNat)).toNat = stepV3DecNatLen vBv.toNat :=
    stepV3_bv64_ofNat_toNat (Nat.lt_of_le_of_lt hDlLe20 (by decide))
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hEq : posBv = stepV3Ovf := by assumption
        subst hEq; exact stepV3BufState_ovf_append hm
    · ftactic =>
        have hgt : capBv.toNat < (BitVec.ofNat 64 (stepV3DecNatLen vBv.toNat)).toNat := by
          assumption
        rw [hDlNat] at hgt
        refine stepV3BufState_to_ovf ?_ hm
        rw [List.length_append, stepV3DecNatBytes_length]; omega
    · ftactic =>
        have hNe : posBv ≠ stepV3Ovf := by assumption
        obtain ⟨hCap, hEmLe, hPosEq, _⟩ := stepV3BufState_active_elim hNe hm
        have hPosNat : posBv.toNat = emitted.length := by
          rw [hPosEq, stepV3_bv64_ofNat_toNat (stepV3_lt_pow64_of_le_cap hEmLe hCap)]
        refine stepV3BufState_to_ovf ?_ hm
        rw [List.length_append, stepV3DecNatBytes_length, ← hDlNat]
        exact stepV3_add_gt_of_sub_lt (by assumption) (by assumption) hPosNat
    · ftactic =>
        have hNe : posBv ≠ stepV3Ovf := by assumption
        obtain ⟨hCap, hEmLe, hPosEq, hmAct⟩ := stepV3BufState_active_elim hNe hm
        have hPosNat : posBv.toNat = emitted.length := by
          rw [hPosEq, stepV3_bv64_ofNat_toNat (stepV3_lt_pow64_of_le_cap hEmLe hCap)]
        have hFit : emitted.length + stepV3DecNatLen vBv.toNat ≤ capBv.toNat :=
          hDlNat ▸ stepV3_add_le_of_not_sub_lt (by assumption) (by assumption) hPosNat
        have hFitLt : emitted.length + stepV3DecNatLen vBv.toNat < 2 ^ 64 :=
          stepV3_lt_pow64_of_le_cap hFit hCap
        have hEndEq : posBv + BitVec.ofNat 64 (stepV3DecNatLen vBv.toNat) =
            BitVec.ofNat 64 (emitted.length + stepV3DecNatLen vBv.toNat) := by
          apply BitVec.eq_of_toNat_eq
          rw [stepV3_bv64_add_toNat (by rw [hPosNat, hDlNat]; exact hFitLt), hPosNat, hDlNat,
            stepV3_bv64_ofNat_toNat hFitLt]
        have hv0 : vBv = 0 := by assumption
        have hv0Nat : vBv.toNat = 0 := by rw [hv0]; rfl
        have hdl1 : stepV3DecNatLen vBv.toNat = 1 := by rw [hv0Nat]; rfl
        have hFit1 : emitted.length + 1 ≤ capBv.toNat := hdl1 ▸ hFit
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i bs hbs pk hpk _ hm'
            have h0 := stepV3_nat_sub_add_succ_eq (k := 0) (em := emitted.length) hFit1
            rw [Nat.add_zero] at h0
            have hStepFit : emitted.length + (capBv.toNat - (emitted.length + 1)) + 1 ≤ 2 ^ 64 := by
              have := stepV3MaxCap_lt_pow64; omega
            have hStep := stepV3_bytes_store_front_step (rem := capBv.toNat - (emitted.length + 1))
              (b := UInt8.ofNat 48) (bs.1.trans h0) hStepFit hpk (by decide) hm'
            have hLenEq : (emitted ++ [UInt8.ofNat 48]).length = emitted.length + 1 := by simp
            rw [hEndEq, hv0Nat, stepV3DecNatBytes_zero, show stepV3DecNatLen 0 = 1 from rfl,
              ← hLenEq]
            refine stepV3BufState_active_intro hCap (hLenEq ▸ hFit1) ?_
            rw [hLenEq]; exact hStep
    · ftactic =>
        have hNe : posBv ≠ stepV3Ovf := by assumption
        obtain ⟨hCap, hEmLe, hPosEq, hmAct⟩ := stepV3BufState_active_elim hNe hm
        have hPosNat : posBv.toNat = emitted.length := by
          rw [hPosEq, stepV3_bv64_ofNat_toNat (stepV3_lt_pow64_of_le_cap hEmLe hCap)]
        have hFit : emitted.length + stepV3DecNatLen vBv.toNat ≤ capBv.toNat :=
          hDlNat ▸ stepV3_add_le_of_not_sub_lt (by assumption) (by assumption) hPosNat
        have hFitLt : emitted.length + stepV3DecNatLen vBv.toNat < 2 ^ 64 :=
          stepV3_lt_pow64_of_le_cap hFit hCap
        have hEndEq : posBv + BitVec.ofNat 64 (stepV3DecNatLen vBv.toNat) =
            BitVec.ofNat 64 (emitted.length + stepV3DecNatLen vBv.toNat) := by
          apply BitVec.eq_of_toNat_eq
          rw [stepV3_bv64_add_toNat (by rw [hPosNat, hDlNat]; exact hFitLt), hPosNat, hDlNat,
            stepV3_bv64_ofNat_toNat hFitLt]
        have hvNe0 : vBv ≠ 0 := by assumption
        have hvPos : 0 < vBv.toNat := Nat.pos_of_ne_zero fun h0 => hvNe0 (BitVec.eq_of_toNat_eq h0)
        obtain ⟨hPowLo, hPowHi⟩ := hDlPow hvPos
        have hTailSplit : (region (bufPtr + BitVec.ofNat 64 emitted.length)
            (stepV3DecNatLen vBv.toNat) ⋆
            region (bufPtr + BitVec.ofNat 64 (emitted.length + stepV3DecNatLen vBv.toNat))
              (capBv.toNat - (emitted.length + stepV3DecNatLen vBv.toNat)) ⋆
            (bytes bufPtr emitted ⋆ R)) m := by
          have hSumEq := stepV3_nat_add_sub_add_eq hFit
          have hSplitFit : stepV3DecNatLen vBv.toNat +
              (capBv.toNat - (emitted.length + stepV3DecNatLen vBv.toNat)) ≤ 2 ^ 64 := by
            rw [hSumEq]; have := stepV3MaxCap_lt_pow64; omega
          have hs := region_split (a := bufPtr + BitVec.ofNat 64 emitted.length)
            (n1 := stepV3DecNatLen vBv.toNat)
            (n2 := capBv.toNat - (emitted.length + stepV3DecNatLen vBv.toNat)) hSplitFit
          rw [ptr_add_ofNat_assoc, hSumEq] at hs
          rw [hs] at hmAct; fperm hmAct
        let Rtail : Mem 64 → Prop :=
          region (bufPtr + BitVec.ofNat 64 (emitted.length + stepV3DecNatLen vBv.toNat))
            (capBv.toNat - (emitted.length + stepV3DecNatLen vBv.toNat)) ⋆
          (bytes bufPtr emitted ⋆ R)
        floop_inv
          (inv := fun (v, cur, ()) ml =>
            ∃ rem : Nat, rem ≤ stepV3DecNatLen vBv.toNat ∧
              cur = BitVec.ofNat 64 (emitted.length + rem) ∧
              v.toNat = vBv.toNat / 10 ^ (stepV3DecNatLen vBv.toNat - rem) ∧
              (region (bufPtr + BitVec.ofNat 64 emitted.length) rem ⋆
                bytes (bufPtr + BitVec.ofNat 64 (emitted.length + rem))
                  (stepV3DecFixedBytes (stepV3DecNatLen vBv.toNat - rem) vBv.toNat) ⋆ Rtail) ml)
          (μ := fun (_, cur, ()) => cur.toNat)
        · fjump
          refine ⟨stepV3DecNatLen vBv.toNat, Nat.le_refl _, hEndEq, by simp, ?_⟩
          simp only [Nat.sub_self, stepV3DecFixedBytes]
          have hnil : bytes (bufPtr + BitVec.ofNat 64 (emitted.length + stepV3DecNatLen vBv.toNat))
              [] = emp := by
            rw [← byteArr_eq_bytes _ [] (by decide), byteArr_nil]
          rw [hnil]; fperm hTailSplit
        · rename_i ml ih rem hRemLe hCurEq hvEq hmL
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hvPosL : 0 < v.toNat := by assumption
                have hRemPos : 0 < rem := Nat.pos_of_ne_zero fun hrz => by
                  rw [hrz, Nat.sub_zero, Nat.div_eq_of_lt hPowHi] at hvEq; omega
                obtain ⟨hDiv10, hRem10⟩ := stepV3_bv64_div_rem_toNat v 10 (by decide)
                have hDiv10' : (v / (10 : BitVec 64)).toNat = v.toNat / 10 := hDiv10
                have hCurLt : emitted.length + rem < 2 ^ 64 := by omega
                have hCurNat : cur.toNat = emitted.length + rem := by
                  rw [hCurEq, stepV3_bv64_ofNat_toNat hCurLt]
                have hCur1Nat : (cur - (1 : BitVec 64)).toNat = emitted.length + (rem - 1) := by
                  rw [stepV3_bv64_sub_toNat (by rw [hCurNat]; change 1 ≤ _; omega), hCurNat]
                  change emitted.length + rem - 1 = _; omega
                have hCur1 : cur - (1 : BitVec 64) =
                    BitVec.ofNat 64 (emitted.length + (rem - 1)) := by
                  apply BitVec.eq_of_toNat_eq
                  rw [hCur1Nat, stepV3_bv64_ofNat_toNat (by omega)]
                have hRegPos : region (bufPtr + BitVec.ofNat 64 emitted.length) rem =
                    region (bufPtr + BitVec.ofNat 64 emitted.length) ((rem - 1) + 1) := by
                  rw [Nat.sub_add_cancel hRemPos]
                rw [hRegPos] at hmL
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      change (cur - (1 : BitVec 64)).toNat < cur.toNat
                      rw [hCur1Nat, hCurNat]; omega
                  · ftactic =>
                      rename_i bs hbs pk hpk _ hm'
                      have hSub1 := stepV3_nat_sub_pred_eq hRemPos hRemLe
                      refine ⟨rem - 1, by omega, hCur1, ?_, ?_⟩
                      · rw [hDiv10', hvEq, hSub1, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
                      · rw [hSub1, stepV3DecFixedBytes_succ_left]
                        have hOffEq : (cur - 1#64).toNat - emitted.length = rem - 1 := by
                          change (cur - (1 : BitVec 64)).toNat - emitted.length = rem - 1
                          rw [hCur1Nat]; omega
                        rw [hOffEq] at hpk
                        have hB : UInt8.ofNat (BitVec.setWidth 8
                            (48#64 + (v - v / 10#64 * 10#64))).toNat =
                            UInt8.ofNat (48 +
                              (vBv.toNat / 10 ^ (stepV3DecNatLen vBv.toNat - rem)) % 10) := by
                          have h48 : (48#64 : BitVec 64).toNat = 48 := rfl
                          have hModLt : v.toNat % 10 < 10 := Nat.mod_lt _ (by decide)
                          rw [BitVec.toNat_setWidth,
                            stepV3_bv64_add_toNat (by rw [h48, hRem10]; omega),
                            h48, hRem10, Nat.mod_eq_of_lt (by omega), hvEq]
                        have hBackFit : rem - 1 + 1 +
                            (stepV3DecFixedBytes (stepV3DecNatLen vBv.toNat - rem) vBv.toNat).length
                            ≤ 2 ^ 64 := by
                          rw [stepV3DecFixedBytes_length]; omega
                        have hStep := stepV3_bytes_store_back_step (rem := rem - 1)
                          (a := bufPtr + BitVec.ofNat 64 emitted.length)
                          (suf := stepV3DecFixedBytes (stepV3DecNatLen vBv.toNat - rem) vBv.toNat)
                          bs.1 hBackFit hpk hB
                          (by rw [ptr_add_ofNat_assoc, Nat.sub_add_cancel hRemPos]; exact hm')
                        rw [ptr_add_ofNat_assoc] at hStep; exact hStep
            · ftactic =>
                have hv0 : v.toNat = 0 :=
                  Nat.eq_zero_of_le_zero (Nat.le_of_not_lt (by assumption))
                have hRem0 : rem = 0 := Classical.byContradiction fun hne => by
                  have hPowLe : 10 ^ (stepV3DecNatLen vBv.toNat - rem) ≤
                      10 ^ (stepV3DecNatLen vBv.toNat - 1) :=
                    Nat.pow_le_pow_right (by decide) (by omega)
                  have hPos := Nat.div_pos (Nat.le_trans hPowLe hPowLo) (Nat.pow_pos (by decide))
                  omega
                rw [hRem0, Nat.add_zero, Nat.sub_zero, region_zero] at hmL
                have hm1 : (bytes bufPtr emitted ⋆
                    bytes (bufPtr + BitVec.ofNat 64 emitted.length) (stepV3DecNatBytes vBv.toNat) ⋆
                    (region (bufPtr + BitVec.ofNat 64 (emitted.length + stepV3DecNatLen vBv.toNat))
                      (capBv.toNat - (emitted.length + stepV3DecNatLen vBv.toNat)) ⋆ R)) ml := by
                  dsimp only [Rtail] at hmL; unfold stepV3DecNatBytes; fperm hmL
                have hm2 := stepV3_bytes_append_frame (by rw [stepV3DecNatBytes_length]; omega) hm1
                have hLenEq : (emitted ++ stepV3DecNatBytes vBv.toNat).length =
                    emitted.length + stepV3DecNatLen vBv.toNat := by
                  rw [List.length_append, stepV3DecNatBytes_length]
                rw [hEndEq, ← hLenEq]
                refine stepV3BufState_active_intro hCap (hLenEq ▸ hFit) ?_
                rw [hLenEq]; fperm hm2

/-- 5. `brep_stepv3_put_u64_zpad_wp` (`1 ≤ digits ≤ 6`). -/
public theorem brep_stepv3_put_u64_zpad_wp (Γ : Env) :
    ∀ xs m Q X, brepStepV3PutU64ZpadSpec xs m Q X →
      Func.wp Γ brep_stepv3_put_u64_zpad.body xs m Q X := by
  dsimp [brep_stepv3_put_u64_zpad]
  rintro ⟨bufPtr, capBv, posBv, vBv, dBv, ⟨⟩⟩ m Q X ⟨emitted, R, hD1, hD6, hm, hQ⟩
  dsimp only [Func.wp, brep_stepv3_put_u64_zpad_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hEq : posBv = stepV3Ovf := by assumption
        subst hEq; exact stepV3BufState_ovf_append hm
    · ftactic =>
        have hgt : capBv.toNat < dBv.toNat := by assumption
        refine stepV3BufState_to_ovf ?_ hm
        rw [List.length_append, stepV3DecFixedBytes_length]; omega
    · ftactic =>
        have hNe : posBv ≠ stepV3Ovf := by assumption
        obtain ⟨hCap, hEmLe, hPosEq, _⟩ := stepV3BufState_active_elim hNe hm
        have hPosNat : posBv.toNat = emitted.length := by
          rw [hPosEq, stepV3_bv64_ofNat_toNat (stepV3_lt_pow64_of_le_cap hEmLe hCap)]
        refine stepV3BufState_to_ovf ?_ hm
        rw [List.length_append, stepV3DecFixedBytes_length]
        exact stepV3_add_gt_of_sub_lt (by assumption) (by assumption) hPosNat
    · ftactic =>
        have hNe : posBv ≠ stepV3Ovf := by assumption
        obtain ⟨hCap, hEmLe, hPosEq, hmAct⟩ := stepV3BufState_active_elim hNe hm
        have hPosNat : posBv.toNat = emitted.length := by
          rw [hPosEq, stepV3_bv64_ofNat_toNat (stepV3_lt_pow64_of_le_cap hEmLe hCap)]
        have hFit : emitted.length + dBv.toNat ≤ capBv.toNat :=
          stepV3_add_le_of_not_sub_lt (by assumption) (by assumption) hPosNat
        have hFitLt : emitted.length + dBv.toNat < 2 ^ 64 := stepV3_lt_pow64_of_le_cap hFit hCap
        have hEndEq : posBv + dBv = BitVec.ofNat 64 (emitted.length + dBv.toNat) := by
          apply BitVec.eq_of_toNat_eq
          rw [stepV3_bv64_add_toNat (hPosNat ▸ hFitLt), hPosNat, stepV3_bv64_ofNat_toNat hFitLt]
        have hTailSplit : (region (bufPtr + BitVec.ofNat 64 emitted.length) dBv.toNat ⋆
            region (bufPtr + BitVec.ofNat 64 (emitted.length + dBv.toNat))
              (capBv.toNat - (emitted.length + dBv.toNat)) ⋆
            (bytes bufPtr emitted ⋆ R)) m := by
          have hSumEq := stepV3_nat_add_sub_add_eq hFit
          have hSplitFit : dBv.toNat + (capBv.toNat - (emitted.length + dBv.toNat)) ≤ 2 ^ 64 := by
            rw [hSumEq]; have := stepV3MaxCap_lt_pow64; omega
          have hs := region_split (a := bufPtr + BitVec.ofNat 64 emitted.length)
            (n1 := dBv.toNat) (n2 := capBv.toNat - (emitted.length + dBv.toNat)) hSplitFit
          rw [ptr_add_ofNat_assoc, hSumEq] at hs
          rw [hs] at hmAct; fperm hmAct
        let Rtail : Mem 64 → Prop :=
          region (bufPtr + BitVec.ofNat 64 (emitted.length + dBv.toNat))
            (capBv.toNat - (emitted.length + dBv.toNat)) ⋆
          (bytes bufPtr emitted ⋆ R)
        floop_inv
          (inv := fun (v, cur, k, ()) ml =>
            k.toNat ≤ dBv.toNat ∧
            cur = BitVec.ofNat 64 (emitted.length + (dBv.toNat - k.toNat)) ∧
            v.toNat = vBv.toNat / 10 ^ k.toNat ∧
            (region (bufPtr + BitVec.ofNat 64 emitted.length) (dBv.toNat - k.toNat) ⋆
              bytes (bufPtr + BitVec.ofNat 64 (emitted.length + (dBv.toNat - k.toNat)))
                (stepV3DecFixedBytes k.toNat vBv.toNat) ⋆ Rtail) ml)
          (μ := fun (_, _, k, ()) => dBv.toNat - k.toNat)
        · fjump
          refine ⟨Nat.zero_le _, by simpa using hEndEq, by simp, ?_⟩
          have h0 : (0 : BitVec 64).toNat = 0 := rfl
          rw [h0, Nat.sub_zero]
          have hnil : bytes (bufPtr + BitVec.ofNat 64 (emitted.length + dBv.toNat)) [] = emp := by
            rw [← byteArr_eq_bytes _ [] (by decide), byteArr_nil]
          simp only [stepV3DecFixedBytes, hnil]; fperm hTailSplit
        · rename_i ml ih hkLe hCurEq hvEq hmL
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hkLt : k.toNat < dBv.toNat := by assumption
                have hk1 : (k + 1).toNat = k.toNat + 1 :=
                  stepV3_bv64_add_toNat (by change k.toNat + 1 < 2 ^ 64; omega)
                change dBv.toNat - (k + 1).toNat < dBv.toNat - k.toNat; rw [hk1]; omega
            · ftactic =>
                rename_i bs hbs pk hpk _ hm'
                have hkLt : k.toNat < dBv.toNat := by assumption
                obtain ⟨hDiv10, hRem10⟩ := stepV3_bv64_div_rem_toNat v 10 (by decide)
                have hDiv10' : (v / (10 : BitVec 64)).toNat = v.toNat / 10 := hDiv10
                have hRemPos : 0 < dBv.toNat - k.toNat := by omega
                have hSubStep : dBv.toNat - (k.toNat + 1) + 1 = dBv.toNat - k.toNat := by omega
                have hCurLt : emitted.length + (dBv.toNat - k.toNat) < 2 ^ 64 := by omega
                have hCurNat : cur.toNat = emitted.length + (dBv.toNat - k.toNat) := by
                  rw [hCurEq, stepV3_bv64_ofNat_toNat hCurLt]
                have hCur1Nat : (cur - 1).toNat = emitted.length + (dBv.toNat - (k.toNat + 1)) := by
                  rw [stepV3_bv64_sub_toNat (by rw [hCurNat]; change 1 ≤ _; omega), hCurNat]
                  change emitted.length + (dBv.toNat - k.toNat) - 1 = _; omega
                have hCur1 : cur - 1 =
                    BitVec.ofNat 64 (emitted.length + (dBv.toNat - (k.toNat + 1))) := by
                  apply BitVec.eq_of_toNat_eq
                  rw [hCur1Nat, stepV3_bv64_ofNat_toNat (by omega)]
                have hk1 : (k + 1).toNat = k.toNat + 1 :=
                  stepV3_bv64_add_toNat (by change k.toNat + 1 < 2 ^ 64; omega)
                refine ⟨by omega, by rw [hk1]; exact hCur1, ?_, ?_⟩
                · rw [hk1, hDiv10', hvEq, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
                · rw [hk1, stepV3DecFixedBytes_succ_left]
                  have hOffEq : (cur - 1#64).toNat - emitted.length =
                      dBv.toNat - (k.toNat + 1) := by
                    change (cur - 1).toNat - emitted.length = _; rw [hCur1Nat]; omega
                  rw [hOffEq] at hpk
                  have hB : UInt8.ofNat (BitVec.setWidth 8
                      (48#64 + (v - v / 10#64 * 10#64))).toNat =
                      UInt8.ofNat (48 + (vBv.toNat / 10 ^ k.toNat) % 10) := by
                    have h48 : (48#64 : BitVec 64).toNat = 48 := rfl
                    have hModLt : v.toNat % 10 < 10 := Nat.mod_lt _ (by decide)
                    rw [BitVec.toNat_setWidth,
                      stepV3_bv64_add_toNat (by rw [h48, hRem10]; omega),
                      h48, hRem10, Nat.mod_eq_of_lt (by omega), hvEq]
                  have hBackFit : dBv.toNat - (k.toNat + 1) + 1 +
                      (stepV3DecFixedBytes k.toNat vBv.toNat).length ≤ 2 ^ 64 := by
                    rw [stepV3DecFixedBytes_length]; omega
                  have hStep := stepV3_bytes_store_back_step
                    (rem := dBv.toNat - (k.toNat + 1))
                    (a := bufPtr + BitVec.ofNat 64 emitted.length)
                    (suf := stepV3DecFixedBytes k.toNat vBv.toNat)
                    (bs.1.trans hSubStep.symm) hBackFit hpk hB
                    (by rw [ptr_add_ofNat_assoc, hSubStep]; exact hm')
                  rw [ptr_add_ofNat_assoc] at hStep; exact hStep
            · ftactic =>
                have hkEq : k.toNat = dBv.toNat :=
                  Nat.le_antisymm hkLe (Nat.le_of_not_lt (by assumption))
                rw [hkEq, Nat.sub_self, Nat.add_zero, region_zero] at hmL
                have hm1 : (bytes bufPtr emitted ⋆
                    bytes (bufPtr + BitVec.ofNat 64 emitted.length)
                      (stepV3DecFixedBytes dBv.toNat vBv.toNat) ⋆
                    (region (bufPtr + BitVec.ofNat 64 (emitted.length + dBv.toNat))
                      (capBv.toNat - (emitted.length + dBv.toNat)) ⋆ R)) ml := by
                  dsimp only [Rtail] at hmL; fperm hmL
                have hm2 := stepV3_bytes_append_frame
                  (by rw [stepV3DecFixedBytes_length]; omega) hm1
                have hLenEq : (emitted ++ stepV3DecFixedBytes dBv.toNat vBv.toNat).length =
                    emitted.length + dBv.toNat := by
                  rw [List.length_append, stepV3DecFixedBytes_length]
                rw [hEndEq, ← hLenEq]
                refine stepV3BufState_active_intro hCap (hLenEq ▸ hFit) ?_
                rw [hLenEq]; fperm hm2

/-- 6. `brep_stepv3_put_u64_fixed_wp`. -/
public theorem brep_stepv3_put_u64_fixed_wp (Γ : Env)
    (hChunk : Γ.Has "brep_stepv3_put_chunk" brepStepV3PutChunkSpec)
    (hU64 : Γ.Has "brep_stepv3_put_u64" brepStepV3PutU64Spec)
    (hZpad : Γ.Has "brep_stepv3_put_u64_zpad" brepStepV3PutU64ZpadSpec) :
    ∀ xs m Q X, brepStepV3PutU64FixedSpec xs m Q X →
      Func.wp Γ brep_stepv3_put_u64_fixed.body xs m Q X := by
  dsimp [brep_stepv3_put_u64_fixed]
  rintro ⟨bufPtr, capBv, posBv, magBv, s3Bv, ⟨⟩⟩ m Q X ⟨emitted, R, hm, hQ⟩
  dsimp only [Func.wp, brep_stepv3_put_u64_fixed_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have h0 : magBv = 0 := by assumption
        have h0n : magBv.toNat = 0 := by rw [h0]; rfl
        apply stepV3_wp_call_put_chunk hChunk hm; intro p1 m1 h1
        apply hQ p1 m1
        unfold stepV3FixedU64Bytes; rw [h0n, ite_eq_left rfl]
        have hZeroDot : stepV3ChunkBytesLE (0x2E30 : BitVec 64).toNat (2 : BitVec 64).toNat =
            stepV3AsciiBytes "0." := by decide +kernel
        dsimp only [Arg.val] at h1; rw [hZeroDot] at h1; exact h1
    · ftactic =>
        have hNe0 : magBv ≠ 0 := by assumption
        have hMagNe : magBv.toNat ≠ 0 := fun h => hNe0 (BitVec.eq_of_toNat_eq h)
        have hS3 : s3Bv ≠ 0 := by assumption
        have hS3Ne : s3Bv.toNat ≠ 0 := fun h => hS3 (BitVec.eq_of_toNat_eq h)
        obtain ⟨hDiv, hRem⟩ := stepV3_bv64_div_rem_toNat magBv 1000 (by decide)
        have hDiv' : (magBv / (1000 : BitVec 64)).toNat = magBv.toNat / 1000 := hDiv
        have hRem' : (magBv - magBv / (1000 : BitVec 64) * (1000 : BitVec 64)).toNat =
            magBv.toNat % 1000 := hRem
        apply stepV3_wp_call_put_u64 hU64 hm; intro p1 m1 h1
        apply stepV3_wp_call_put_chunk hChunk h1; intro p2 m2 h2
        apply stepV3_wp_call_put_u64_zpad hZpad h2; intro p3 m3 h3
        apply hQ p3 m3
        dsimp only [Arg.val] at h3
        unfold stepV3FixedU64Bytes
        have hDot : stepV3ChunkBytesLE (46 : BitVec 64).toNat (1 : BitVec 64).toNat =
            stepV3AsciiBytes "." := by decide
        have h3n : (3 : BitVec 64).toNat = 3 := rfl
        rw [ite_eq_right hMagNe, decide_eq_true hS3Ne, ite_eq_left rfl]
        rw [hDiv', hRem', hDot, h3n] at h3
        simpa only [List.append_assoc] using h3
    · ftactic =>
        have hNe0 : magBv ≠ 0 := by assumption
        have hMagNe : magBv.toNat ≠ 0 := fun h => hNe0 (BitVec.eq_of_toNat_eq h)
        have hS3 : s3Bv = 0 := by assumption
        have hS3Eq : s3Bv.toNat = 0 := by rw [hS3]; rfl
        obtain ⟨hDiv, hRem⟩ := stepV3_bv64_div_rem_toNat magBv 1000000 (by decide)
        have hDiv' : (magBv / (1000000 : BitVec 64)).toNat = magBv.toNat / 1000000 := hDiv
        have hRem' : (magBv - magBv / (1000000 : BitVec 64) * (1000000 : BitVec 64)).toNat =
            magBv.toNat % 1000000 := hRem
        apply stepV3_wp_call_put_u64 hU64 hm; intro p1 m1 h1
        apply stepV3_wp_call_put_chunk hChunk h1; intro p2 m2 h2
        apply stepV3_wp_call_put_u64_zpad hZpad h2; intro p3 m3 h3
        apply hQ p3 m3
        dsimp only [Arg.val] at h3
        unfold stepV3FixedU64Bytes
        have hDot : stepV3ChunkBytesLE (46 : BitVec 64).toNat (1 : BitVec 64).toNat =
            stepV3AsciiBytes "." := by decide
        have h6n : (6 : BitVec 64).toNat = 6 := rfl
        have hFalse : decide (s3Bv.toNat ≠ 0) = false := by simp [hS3Eq]
        rw [ite_eq_right hMagNe, hFalse, ite_eq_right (by decide)]
        rw [hDiv', hRem', hDot, h6n] at h3
        simpa only [List.append_assoc] using h3

/-- 7. `brep_stepv3_put_fixed_wp`. -/
public theorem brep_stepv3_put_fixed_wp (Γ : Env)
    (hChunk : Γ.Has "brep_stepv3_put_chunk" brepStepV3PutChunkSpec)
    (hU64Fix : Γ.Has "brep_stepv3_put_u64_fixed" brepStepV3PutU64FixedSpec) :
    ∀ xs m Q X, brepStepV3PutFixedSpec xs m Q X →
      Func.wp Γ brep_stepv3_put_fixed.body xs m Q X := by
  dsimp [brep_stepv3_put_fixed]
  rintro ⟨bufPtr, capBv, posBv, vBv, s3Bv, ⟨⟩⟩ m Q X ⟨emitted, R, hm, hQ⟩
  dsimp only [Func.wp, brep_stepv3_put_fixed_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hNeg : vBv.toInt < 0 := by
          have hc : vBv.slt 0#64 = true := by assumption
          exact BitVec.slt_iff_toInt_lt.mp hc
        apply stepV3_wp_call_put_chunk hChunk hm; intro p1 m1 h1
        sym =>
          fsteps_nogrp
          ftactic =>
            apply stepV3_wp_call_put_u64_fixed hU64Fix h1 (s3 := s3Bv); intro p2 m2 h2
            apply hQ p2 m2
            dsimp only [Arg.val] at h2
            have hDash : stepV3ChunkBytesLE (45 : BitVec 64).toNat (1 : BitVec 64).toNat =
                stepV3AsciiBytes "-" := by decide
            have hAbs : (0 - vBv).toNat = vBv.toInt.natAbs :=
              stepV3_bv64_neg_toNat_eq_natAbs hNeg
            unfold stepV3FixedI64Bytes
            rw [ite_eq_left hNeg]
            rw [hDash, hAbs] at h2
            have hEq : emitted ++ stepV3AsciiBytes "-" ++
                stepV3FixedU64Bytes (decide (s3Bv.toNat ≠ 0)) vBv.toInt.natAbs =
                emitted ++ (stepV3AsciiBytes "-" ++
                  stepV3FixedU64Bytes (decide (s3Bv.toNat ≠ 0)) vBv.toInt.natAbs) :=
              List.append_assoc _ _ _
            rwa [hEq] at h2
    · ftactic =>
        have hNn : ¬ vBv.toInt < 0 := by
          have hc : vBv.slt 0#64 = false := by assumption
          intro hlt; exact Bool.false_ne_true (hc.symm.trans (BitVec.slt_iff_toInt_lt.mpr hlt))
        apply stepV3_wp_call_put_u64_fixed hU64Fix hm; intro p1 m1 h1
        apply hQ p1 m1
        dsimp only [Arg.val] at h1
        unfold stepV3FixedI64Bytes
        rw [ite_eq_right hNn, ← stepV3_bv64_nonneg_toNat_eq_natAbs hNn]
        exact h1

/-- 8. `brep_stepv3_put_ref_wp`. -/
public theorem brep_stepv3_put_ref_wp (Γ : Env)
    (hChunk : Γ.Has "brep_stepv3_put_chunk" brepStepV3PutChunkSpec)
    (hU64 : Γ.Has "brep_stepv3_put_u64" brepStepV3PutU64Spec) :
    ∀ xs m Q X, brepStepV3PutRefSpec xs m Q X →
      Func.wp Γ brep_stepv3_put_ref.body xs m Q X := by
  dsimp [brep_stepv3_put_ref]
  rintro ⟨bufPtr, capBv, posBv, idBv, ⟨⟩⟩ m Q X ⟨emitted, R, hm, hQ⟩
  dsimp only [Func.wp, brep_stepv3_put_ref_body]
  apply stepV3_wp_call_put_chunk hChunk hm; intro p1 m1 h1
  apply stepV3_wp_call_put_u64 hU64 h1; intro p2 m2 h2
  apply hQ p2 m2
  dsimp only [Arg.val] at h2
  have hHash : stepV3ChunkBytesLE (35 : BitVec 64).toNat (1 : BitVec 64).toNat =
      stepV3AsciiBytes "#" := by decide
  unfold stepV3RefBytes; rw [hHash] at h2
  simpa only [List.append_assoc] using h2

/-- 9. `brep_stepv3_put_bool_wp`. -/
public theorem brep_stepv3_put_bool_wp (Γ : Env)
    (hChunk : Γ.Has "brep_stepv3_put_chunk" brepStepV3PutChunkSpec) :
    ∀ xs m Q X, brepStepV3PutBoolSpec xs m Q X →
      Func.wp Γ brep_stepv3_put_bool.body xs m Q X := by
  dsimp [brep_stepv3_put_bool]
  rintro ⟨bufPtr, capBv, posBv, bBv, ⟨⟩⟩ m Q X ⟨emitted, R, hm, hQ⟩
  dsimp only [Func.wp, brep_stepv3_put_bool_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hNe : bBv ≠ 0 := by assumption
        have hNeN : bBv.toNat ≠ 0 := fun h => hNe (BitVec.eq_of_toNat_eq h)
        apply stepV3_wp_call_put_chunk hChunk hm; intro p1 m1 h1
        apply hQ p1 m1
        dsimp only [Arg.val] at h1
        have hT : stepV3ChunkBytesLE (0x2E542E : BitVec 64).toNat (3 : BitVec 64).toNat =
            stepV3AsciiBytes ".T." := by decide
        unfold stepV3BoolBytes; rw [ite_eq_left hNeN, ← hT]; exact h1
    · ftactic =>
        have hEq : bBv = 0 := by assumption
        have hEqN : bBv.toNat = 0 := by rw [hEq]; rfl
        apply stepV3_wp_call_put_chunk hChunk hm; intro p1 m1 h1
        apply hQ p1 m1
        dsimp only [Arg.val] at h1
        have hF : stepV3ChunkBytesLE (0x2E462E : BitVec 64).toNat (3 : BitVec 64).toNat =
            stepV3AsciiBytes ".F." := by decide
        unfold stepV3BoolBytes; rw [ite_eq_right (by omega), ← hF]; exact h1

/-- 10. `brep_stepv3_put_vec3_wp`. -/
public theorem brep_stepv3_put_vec3_wp (Γ : Env)
    (hChunk : Γ.Has "brep_stepv3_put_chunk" brepStepV3PutChunkSpec)
    (hFix : Γ.Has "brep_stepv3_put_fixed" brepStepV3PutFixedSpec) :
    ∀ xs m Q X, brepStepV3PutVec3Spec xs m Q X →
      Func.wp Γ brep_stepv3_put_vec3.body xs m Q X := by
  dsimp [brep_stepv3_put_vec3]
  rintro ⟨bufPtr, capBv, posBv, vecPtr, s3Bv, ⟨⟩⟩ m Q X ⟨v, emitted, P, R, hP, hm, hQ⟩
  dsimp only [Func.wp, brep_stepv3_put_vec3_body]
  have hm0 : (StepV3BufState bufPtr capBv.toNat posBv emitted ⋆ (P ⋆ R)) m := by fperm hm
  have hV : StepV3Vec3At vecPtr v m := by
    have hmP : (P ⋆ (StepV3BufState bufPtr capBv.toNat posBv emitted ⋆ R)) m := by fperm hm
    have h1 := stepV3_loadVal_in_frame hmP (fun m0 h0 => (hP m0 h0).2.2.2.1)
    have h2 := stepV3_loadVal_in_frame hmP (fun m0 h0 => (hP m0 h0).2.2.2.2.1)
    have h3 := stepV3_loadVal_in_frame hmP (fun m0 h0 => (hP m0 h0).2.2.2.2.2)
    rcases sep_iff.mp hmP with ⟨m1, _, _, _, hm1, _⟩
    have hv1 := hP m1 hm1
    exact ⟨hv1.1, hv1.2.1, hv1.2.2.1, h1, h2, h3⟩
  apply stepV3_wp_call_put_chunk hChunk hm0; intro p1 m1 h1
  have hlx : loadVal m1 i64 vecPtr = some (BitVec.ofInt 64 v.xS) :=
    stepV3_loadVal_in_frame (by fperm h1 : (P ⋆ (StepV3BufState _ _ _ _ ⋆ R)) m1)
      (fun m0 h0 => (hP m0 h0).2.2.2.1)
  apply stepV3_wp_load64 hlx
  apply stepV3_wp_call_put_fixed hFix h1 (s3 := s3Bv); intro p2 m2 h2
  apply stepV3_wp_call_put_chunk hChunk h2; intro p3 m3 h3
  sym =>
    fsteps_nogrp
    ftactic =>
      have hly : loadVal m3 i64 (vecPtr + 8#64) = some (BitVec.ofInt 64 v.yS) :=
        stepV3_loadVal_in_frame (by fperm h3 : (P ⋆ (StepV3BufState _ _ _ _ ⋆ R)) m3)
          (fun m0 h0 => (hP m0 h0).2.2.2.2.1)
      apply stepV3_wp_load64 hly
      apply stepV3_wp_call_put_fixed hFix h3 (s3 := s3Bv); intro p4 m4 h4
      apply stepV3_wp_call_put_chunk hChunk h4; intro p5 m5 h5
      sym =>
        fsteps_nogrp
        ftactic =>
          have hlz : loadVal m5 i64 (vecPtr + 16#64) = some (BitVec.ofInt 64 v.zS) :=
            stepV3_loadVal_in_frame (by fperm h5 : (P ⋆ (StepV3BufState _ _ _ _ ⋆ R)) m5)
              (fun m0 h0 => (hP m0 h0).2.2.2.2.2)
          apply stepV3_wp_load64 hlz
          apply stepV3_wp_call_put_fixed hFix h5 (s3 := s3Bv); intro p6 m6 h6
          apply stepV3_wp_call_put_chunk hChunk h6; intro p7 m7 h7
          apply hQ p7 m7
          dsimp only [Arg.val] at h7
          have hLp : stepV3ChunkBytesLE (40 : BitVec 64).toNat (1 : BitVec 64).toNat =
              stepV3AsciiBytes "(" := by decide
          have hCm : stepV3ChunkBytesLE (44 : BitVec 64).toNat (1 : BitVec 64).toNat =
              stepV3AsciiBytes "," := by decide
          have hRp : stepV3ChunkBytesLE (41 : BitVec 64).toNat (1 : BitVec 64).toNat =
              stepV3AsciiBytes ")" := by decide
          rw [hLp, hCm, hRp, stepV3_bv64_ofInt_toInt hV.1, stepV3_bv64_ofInt_toInt hV.2.1,
            stepV3_bv64_ofInt_toInt hV.2.2.1] at h7
          have h7' : (StepV3BufState bufPtr capBv.toNat p7
              (emitted ++ stepV3Vec3Bytes (decide (s3Bv.toNat ≠ 0)) v) ⋆ (P ⋆ R)) m7 := by
            have hEq : emitted ++ stepV3AsciiBytes "(" ++
                stepV3FixedI64Bytes (decide (s3Bv.toNat ≠ 0)) v.xS ++
                stepV3AsciiBytes "," ++ stepV3FixedI64Bytes (decide (s3Bv.toNat ≠ 0)) v.yS ++
                stepV3AsciiBytes "," ++ stepV3FixedI64Bytes (decide (s3Bv.toNat ≠ 0)) v.zS ++
                stepV3AsciiBytes ")" =
                emitted ++ stepV3Vec3Bytes (decide (s3Bv.toNat ≠ 0)) v := by
              unfold stepV3Vec3Bytes; simp only [List.append_assoc]
            rwa [hEq] at h7
          fperm h7'

/-- 11. `brep_stepv3_emit_ax2_wp`. -/
public theorem brep_stepv3_emit_ax2_wp (Γ : Env)
    (hChunk : Γ.Has "brep_stepv3_put_chunk" brepStepV3PutChunkSpec)
    (hStr16 : Γ.Has "brep_stepv3_put_str16" brepStepV3PutStr16Spec)
    (hRef : Γ.Has "brep_stepv3_put_ref" brepStepV3PutRefSpec)
    (hVec3 : Γ.Has "brep_stepv3_put_vec3" brepStepV3PutVec3Spec) :
    ∀ xs m Q X, brepStepV3EmitAx2Spec xs m Q X →
      Func.wp Γ brep_stepv3_emit_ax2.body xs m Q X := by
  dsimp [brep_stepv3_emit_ax2]
  rintro ⟨bufPtr, capBv, posBv, baseIdBv, frPtr, s3Bv, ⟨⟩⟩ m Q X
    ⟨fr, emitted, P, R, hFit, hP, hm, hQ⟩
  dsimp only [Func.wp, brep_stepv3_emit_ax2_body]
  have hm0 : (StepV3BufState bufPtr capBv.toNat posBv emitted ⋆ (P ⋆ R)) m := by fperm hm
  have hB1 : (baseIdBv + (1 : BitVec 64)).toNat = baseIdBv.toNat + 1 :=
    stepV3_bv64_add_toNat (by change baseIdBv.toNat + 1 < 2 ^ 64; omega)
  have hB2 : (baseIdBv + (2 : BitVec 64)).toNat = baseIdBv.toNat + 2 :=
    stepV3_bv64_add_toNat (by change baseIdBv.toNat + 2 < 2 ^ 64; omega)
  have hB3 : (baseIdBv + (3 : BitVec 64)).toNat = baseIdBv.toNat + 3 :=
    stepV3_bv64_add_toNat (by change baseIdBv.toNat + 3 < 2 ^ 64; omega)
  apply stepV3_wp_call_put_ref hRef hm0; intro p1 m1 h1
  apply stepV3_wp_call_put_str16 hStr16 h1; intro p2 m2 h2
  apply stepV3_wp_call_put_chunk hChunk h2; intro p3 m3 h3
  apply stepV3_wp_call_put_vec3 hVec3 (fun m0 h0 => (hP m0 h0).1) (by fperm h3) (s3 := s3Bv)
  intro p4 m4 h4
  apply stepV3_wp_call_put_chunk hChunk (by fperm h4); intro p5 m5 h5
  sym =>
    fsteps_nogrp
    ftactic =>
      apply stepV3_wp_call_put_ref hRef h5; intro p6 m6 h6
      apply stepV3_wp_call_put_chunk hChunk h6; intro p7 m7 h7
      apply stepV3_wp_call_put_chunk hChunk h7; intro p8 m8 h8
      sym =>
        fsteps_nogrp
        ftactic =>
          apply stepV3_wp_call_put_vec3 hVec3 (fun m0 h0 => (hP m0 h0).2.1) (by fperm h8)
            (s3 := s3Bv)
          intro p9 m9 h9
          apply stepV3_wp_call_put_chunk hChunk (by fperm h9); intro p10 m10 h10
          sym =>
            fsteps_nogrp
            ftactic =>
              apply stepV3_wp_call_put_ref hRef h10; intro p11 m11 h11
              apply stepV3_wp_call_put_chunk hChunk h11; intro p12 m12 h12
              apply stepV3_wp_call_put_chunk hChunk h12; intro p13 m13 h13
              sym =>
                fsteps_nogrp
                ftactic =>
                  apply stepV3_wp_call_put_vec3 hVec3 (fun m0 h0 => (hP m0 h0).2.2) (by fperm h13)
                    (s3 := s3Bv)
                  intro p14 m14 h14
                  apply stepV3_wp_call_put_chunk hChunk (by fperm h14); intro p15 m15 h15
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      apply stepV3_wp_call_put_ref hRef h15; intro p16 m16 h16
                      apply stepV3_wp_call_put_str16 hStr16 h16; intro p17 m17 h17
                      apply stepV3_wp_call_put_chunk hChunk h17; intro p18 m18 h18
                      apply stepV3_wp_call_put_ref hRef h18; intro p19 m19 h19
                      apply stepV3_wp_call_put_chunk hChunk h19; intro p20 m20 h20
                      apply stepV3_wp_call_put_ref hRef h20; intro p21 m21 h21
                      apply stepV3_wp_call_put_chunk hChunk h21; intro p22 m22 h22
                      apply stepV3_wp_call_put_ref hRef h22; intro p23 m23 h23
                      apply stepV3_wp_call_put_chunk hChunk h23; intro p24 m24 h24
                      apply hQ p24 m24
                      dsimp only [Arg.val, lift2] at h24
                      have hCp :
                          stepV3ChunkBytesLE (0x495345545241433D : BitVec 64).toNat 8 ++
                          stepV3ChunkBytesLE (0x544E494F505F4E41 : BitVec 64).toNat 8 ++
                          stepV3ChunkBytesLE (0x2C272728 : BitVec 64).toNat
                            (4 : BitVec 64).toNat =
                          stepV3AsciiBytes "=CARTESIAN_POINT(''," := by decide +kernel
                      have hDir :
                          stepV3ChunkBytesLE (0x495443455249443D : BitVec 64).toNat
                            (8 : BitVec 64).toNat ++
                          stepV3ChunkBytesLE (0x2C2727284E4F : BitVec 64).toNat
                            (6 : BitVec 64).toNat =
                          stepV3AsciiBytes "=DIRECTION(''," := by decide +kernel
                      have hAx2 :
                          stepV3ChunkBytesLE (0x505F32534958413D : BitVec 64).toNat 8 ++
                          stepV3ChunkBytesLE (0x544E454D4543414C : BitVec 64).toNat 8 ++
                          stepV3ChunkBytesLE (0x2C27272844335F : BitVec 64).toNat
                            (7 : BitVec 64).toNat =
                          stepV3AsciiBytes "=AXIS2_PLACEMENT_3D(''," := by decide +kernel
                      have hEnd : stepV3ChunkBytesLE (0x0A3B29 : BitVec 64).toNat
                          (3 : BitVec 64).toNat = stepV3AsciiBytes ");\n" := by decide
                      have hCm : stepV3ChunkBytesLE (44 : BitVec 64).toNat
                          (1 : BitVec 64).toNat = stepV3AsciiBytes "," := by decide
                      rw [hB1, hB2, hB3, hEnd, hCm] at h24
                      have h24' : (StepV3BufState bufPtr capBv.toNat p24
                          (emitted ++ stepV3Ax2Bytes (decide (s3Bv.toNat ≠ 0)) baseIdBv.toNat fr) ⋆
                          (P ⋆ R)) m24 := by
                        have hEq :
                            emitted ++ stepV3RefBytes baseIdBv.toNat ++
                              stepV3ChunkBytesLE (0x495345545241433D : BitVec 64).toNat 8 ++
                              stepV3ChunkBytesLE (0x544E494F505F4E41 : BitVec 64).toNat 8 ++
                              stepV3ChunkBytesLE (0x2C272728 : BitVec 64).toNat
                                (4 : BitVec 64).toNat ++
                              stepV3Vec3Bytes (decide (s3Bv.toNat ≠ 0)) fr.orig ++
                              stepV3AsciiBytes ");\n" ++
                              stepV3RefBytes (baseIdBv.toNat + 1) ++
                              stepV3ChunkBytesLE (0x495443455249443D : BitVec 64).toNat
                                (8 : BitVec 64).toNat ++
                              stepV3ChunkBytesLE (0x2C2727284E4F : BitVec 64).toNat
                                (6 : BitVec 64).toNat ++
                              stepV3Vec3Bytes (decide (s3Bv.toNat ≠ 0)) fr.ax ++
                              stepV3AsciiBytes ");\n" ++
                              stepV3RefBytes (baseIdBv.toNat + 2) ++
                              stepV3ChunkBytesLE (0x495443455249443D : BitVec 64).toNat
                                (8 : BitVec 64).toNat ++
                              stepV3ChunkBytesLE (0x2C2727284E4F : BitVec 64).toNat
                                (6 : BitVec 64).toNat ++
                              stepV3Vec3Bytes (decide (s3Bv.toNat ≠ 0)) fr.ref ++
                              stepV3AsciiBytes ");\n" ++
                              stepV3RefBytes (baseIdBv.toNat + 3) ++
                              stepV3ChunkBytesLE (0x505F32534958413D : BitVec 64).toNat 8 ++
                              stepV3ChunkBytesLE (0x544E454D4543414C : BitVec 64).toNat 8 ++
                              stepV3ChunkBytesLE (0x2C27272844335F : BitVec 64).toNat
                                (7 : BitVec 64).toNat ++
                              stepV3RefBytes baseIdBv.toNat ++ stepV3AsciiBytes "," ++
                              stepV3RefBytes (baseIdBv.toNat + 1) ++ stepV3AsciiBytes "," ++
                              stepV3RefBytes (baseIdBv.toNat + 2) ++ stepV3AsciiBytes ");\n" =
                            emitted ++ stepV3Ax2Bytes (decide (s3Bv.toNat ≠ 0))
                              baseIdBv.toNat fr := by
                          unfold stepV3Ax2Bytes
                          rw [← hCp, ← hDir, ← hAx2]
                          simp only [List.append_assoc]
                        rwa [hEq] at h24
                      fperm h24'

/-! ## 4. Tier C Header / Root / Footer WP Proofs (`12`–`14`) -/

private theorem stepV3RootsAChunks_eq :
    stepV3ChunkBytesLE (0x55444F52503D3323 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x45544E4F435F5443 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x31232C2727285458 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x6E616863656D272C : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x0A3B29276C616369 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x55444F52503D3423 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x7065726227285443 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x2770657262272C27 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x293323282C27272C : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x52503D35230A3B29 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x45445F544355444F : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x4E4F4954494E4946 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x4954414D524F465F : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x27272C2727284E4F : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x36230A3B2934232C : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x544355444F52503D : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x54494E494645445F : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x544E4F435F4E4F49 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x7261702728545845 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x696E696665642074 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x31232C276E6F6974 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x6E6769736564272C : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x503D37230A3B2927 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x445F544355444F52 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x4F4954494E494645 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x676973656427284E : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x35232C27272C276E : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x38230A3B2936232C : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x544355444F52503D : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x54494E494645445F : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x504148535F4E4F49 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x2C27272C27272845 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x3D39230A3B293723 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x5F4854474E454C28 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x414E292854494E55 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x54494E555F44454D : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x4E555F4953292A28 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x4C4C494D2E285449 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x5254454D2E2C2E49 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x31230A3B29292E45 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x44454D414E283D30 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x292A2854494E555F : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x4E415F454E414C50 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x54494E555F454C47 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x494E555F49532928 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x4441522E2C242854 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x0A3B29292E4E4149 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x4D414E283D313123 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x2854494E555F4445 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x494E555F4953292A : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x4554532E2C242854 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x292E4E4149444152 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x4E415F44494C4F53 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x54494E555F454C47 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x0000000A3B292928 : BitVec 64).toNat 5 =
    stepV3RootsABytes := by decide +kernel

private theorem stepV3RootsBChunks_eq :
    stepV3ChunkBytesLE (0x45434E553D323123 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x5F59544E49415452 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x5F4552555341454D : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x494E555F48544957 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x4854474E454C2854 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x4552555341454D5F : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x2937302D452E3128 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x736964272C39232C : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x63615F65636E6174 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x765F796361727563 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x63272C2765756C61 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x6E6F697375666E6F : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x6361727563636120 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x3331230A3B292779 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x54454D4F4547283D : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x525045525F434952 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x495441544E455345 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x45544E4F435F4E4F : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x4F4C472933285458 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x45434E555F4C4142 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x5F59544E49415452 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x44454E4749535341 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x545845544E4F435F : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x4729293231232828 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x4E555F4C41424F4C : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x47495353415F5449 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x544E4F435F44454E : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x2C39232828545845 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x293131232C303123 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x4553455250455229 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x5F4E4F495441544E : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x28545845544E4F43 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x747865746E6F4327 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x4433272C27312320 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x747865746E6F4320 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x3431230A3B292927 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x495345545241433D : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x544E494F505F4E41 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x2C2E30282C272728 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x3B29292E302C2E30 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x5249443D3531230A : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x27284E4F49544345 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x2E302C2E30282C27 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x230A3B29292E312C : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x43455249443D3631 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x2C2727284E4F4954 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x302C2E302C2E3128 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x3731230A3B29292E : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x505F32534958413D : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x544E454D4543414C : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x232C27272844335F : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x232C3531232C3431 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x3831230A3B293631 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x54454D4F4547283D : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x525045525F434952 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x495441544E455345 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x45544E4F435F4E4F : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x5241502932285458 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x5F43495254454D41 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x4E45534552504552 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x435F4E4F49544154 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x2928545845544E4F : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x4E45534552504552 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x435F4E4F49544154 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x2728545845544E4F : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x4543415053204432 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x0A3B292927272C27 : BitVec 64).toNat 8 =
    stepV3RootsBBytes := by decide +kernel

private theorem stepV3FooterChunks_eq :
    stepV3ChunkBytesLE (0x0A3B434553444E45 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x2D4F53492D444E45 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x31322D3330333031 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x0000000000000A3B : BitVec 64).toNat 2 =
    stepV3FooterBytes := by decide +kernel

private theorem stepV3HdrAp214Chunks_eq :
    stepV3ChunkBytesLE (0x303330312D4F5349 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x45480A3B31322D33 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x49460A3B52454441 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x52435345445F454C : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x28284E4F49545049 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x6562516E61654C27 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x3356207065524220 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x2927343132504120 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x3B2927313B32272C : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x414E5F454C49460A : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x706572622728454D : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x32272C277074732E : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x322D32312D363230 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x3A30303A30305430 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x726227282C273030 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x2727282C29277065 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x2C27272C27272C29 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x4C49460A3B292727 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x414D454843535F45 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x4D4F545541272828 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x45445F455649544F : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x31207B204E474953 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x3330333031203020 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x3120332034313220 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x3B2929277D203120 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x3B434553444E450A : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x230A3B415441440A : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x43494C5050413D31 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x4F435F4E4F495441 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x612728545845544E : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x7669746F6D6F7475 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x6E67697365642065 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x413D32230A3B2927 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x49544143494C5050 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x4F544F52505F4E4F : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x494645445F4C4F43 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x27284E4F4954494E : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x74616E7265746E69 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x7473206C616E6F69 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x2C27647261646E61 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x746F6D6F74756127 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x697365645F657669 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x303130322C276E67 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x00000A3B2931232C : BitVec 64).toNat 6 =
    stepV3HeaderAp214PrefixBytes := by decide +kernel

private theorem stepV3HdrAp242Chunks_eq :
    stepV3ChunkBytesLE (0x303330312D4F5349 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x45480A3B31322D33 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x49460A3B52454441 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x52435345445F454C : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x28284E4F49545049 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x6562516E61654C27 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x3356207065524220 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x2927323432504120 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x3B2927313B32272C : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x414E5F454C49460A : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x706572622728454D : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x32272C277074732E : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x322D32312D363230 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x3A30303A30305430 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x726227282C273030 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x2727282C29277065 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x2C27272C27272C29 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x4C49460A3B292727 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x414D454843535F45 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x3234325041272828 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x444547414E414D5F : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x425F4C45444F4D5F : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x5F44335F44455341 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x5245454E49474E45 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x5F4D494D5F474E49 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x302031207B20464C : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x3420333033303120 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x3420312031203234 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x450A3B2929277D20 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x440A3B434553444E : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x3D31230A3B415441 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x544143494C505041 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x544E4F435F4E4F49 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x6E616D2728545845 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x646F6D2064656761 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x6465736162206C65 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x69676E6520643320 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x27676E697265656E : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x50413D32230A3B29 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x4F49544143494C50 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x434F544F52505F4E : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x4E494645445F4C4F : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x6927284E4F495449 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x6974616E7265746E : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x617473206C616E6F : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x272C27647261646E : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x616D5F3234327061 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x6F6D5F646567616E : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x657361625F6C6564 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x676E655F64335F64 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x676E697265656E69 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x232C333130322C27 : BitVec 64).toNat 8 ++
    stepV3ChunkBytesLE (0x000000000A3B2931 : BitVec 64).toNat 4 =
    stepV3HeaderAp242PrefixBytes := by decide +kernel

/-- 12. `brep_stepv3_emit_roots_a_wp` (`#3..#11`). -/
public theorem brep_stepv3_emit_roots_a_wp (Γ : Env)
    (hChunk : Γ.Has "brep_stepv3_put_chunk" brepStepV3PutChunkSpec)
    (hStr16 : Γ.Has "brep_stepv3_put_str16" brepStepV3PutStr16Spec) :
    ∀ xs m Q X, brepStepV3EmitRootsASpec xs m Q X →
      Func.wp Γ brep_stepv3_emit_roots_a.body xs m Q X := by
  dsimp [brep_stepv3_emit_roots_a]
  rintro ⟨bufPtr, capBv, posBv, ⟨⟩⟩ m Q X ⟨emitted, R, hm, hQ⟩
  dsimp only [Func.wp, brep_stepv3_emit_roots_a_body]
  apply stepV3_wp_call_put_str16 hStr16 hm; intro p1 m1 h1
  apply stepV3_wp_call_put_str16 hStr16 h1; intro p2 m2 h2
  apply stepV3_wp_call_put_str16 hStr16 h2; intro p3 m3 h3
  apply stepV3_wp_call_put_str16 hStr16 h3; intro p4 m4 h4
  apply stepV3_wp_call_put_str16 hStr16 h4; intro p5 m5 h5
  apply stepV3_wp_call_put_str16 hStr16 h5; intro p6 m6 h6
  apply stepV3_wp_call_put_str16 hStr16 h6; intro p7 m7 h7
  apply stepV3_wp_call_put_str16 hStr16 h7; intro p8 m8 h8
  apply stepV3_wp_call_put_str16 hStr16 h8; intro p9 m9 h9
  apply stepV3_wp_call_put_str16 hStr16 h9; intro p10 m10 h10
  apply stepV3_wp_call_put_str16 hStr16 h10; intro p11 m11 h11
  apply stepV3_wp_call_put_str16 hStr16 h11; intro p12 m12 h12
  apply stepV3_wp_call_put_str16 hStr16 h12; intro p13 m13 h13
  apply stepV3_wp_call_put_str16 hStr16 h13; intro p14 m14 h14
  apply stepV3_wp_call_put_str16 hStr16 h14; intro p15 m15 h15
  apply stepV3_wp_call_put_str16 hStr16 h15; intro p16 m16 h16
  apply stepV3_wp_call_put_str16 hStr16 h16; intro p17 m17 h17
  apply stepV3_wp_call_put_str16 hStr16 h17; intro p18 m18 h18
  apply stepV3_wp_call_put_str16 hStr16 h18; intro p19 m19 h19
  apply stepV3_wp_call_put_str16 hStr16 h19; intro p20 m20 h20
  apply stepV3_wp_call_put_str16 hStr16 h20; intro p21 m21 h21
  apply stepV3_wp_call_put_str16 hStr16 h21; intro p22 m22 h22
  apply stepV3_wp_call_put_str16 hStr16 h22; intro p23 m23 h23
  apply stepV3_wp_call_put_str16 hStr16 h23; intro p24 m24 h24
  apply stepV3_wp_call_put_str16 hStr16 h24; intro p25 m25 h25
  apply stepV3_wp_call_put_str16 hStr16 h25; intro p26 m26 h26
  apply stepV3_wp_call_put_str16 hStr16 h26; intro p27 m27 h27
  apply stepV3_wp_call_put_chunk hChunk h27; intro p28 m28 h28
  apply hQ p28 m28; dsimp only [Arg.val] at h28
  have h5n : (5 : BitVec 64).toNat = 5 := rfl
  rw [h5n] at h28
  rw [← stepV3RootsAChunks_eq]; simpa only [List.append_assoc] using h28

/-- 13. `brep_stepv3_emit_roots_b_wp` (`#12..#18` or footer). -/
public theorem brep_stepv3_emit_roots_b_wp (Γ : Env)
    (hChunk : Γ.Has "brep_stepv3_put_chunk" brepStepV3PutChunkSpec)
    (hStr16 : Γ.Has "brep_stepv3_put_str16" brepStepV3PutStr16Spec) :
    ∀ xs m Q X, brepStepV3EmitRootsBSpec xs m Q X →
      Func.wp Γ brep_stepv3_emit_roots_b.body xs m Q X := by
  dsimp [brep_stepv3_emit_roots_b]
  rintro ⟨bufPtr, capBv, posBv, modeBv, ⟨⟩⟩ m Q X ⟨emitted, R, hm, hQ⟩
  dsimp only [Func.wp, brep_stepv3_emit_roots_b_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hNe : modeBv ≠ 0 := by assumption
        have hNeN : modeBv.toNat ≠ 0 := fun h => hNe (BitVec.eq_of_toNat_eq h)
        apply stepV3_wp_call_put_str16 hStr16 hm; intro p1 m1 h1
        apply stepV3_wp_call_put_chunk hChunk h1; intro p2 m2 h2
        apply stepV3_wp_call_put_chunk hChunk h2; intro p3 m3 h3
        apply hQ p3 m3; dsimp only [Arg.val] at h3
        have h8n : (8 : BitVec 64).toNat = 8 := rfl
        have h2n : (2 : BitVec 64).toNat = 2 := rfl
        rw [h8n, h2n] at h3
        rw [ite_eq_right hNeN, ← stepV3FooterChunks_eq]
        simpa only [List.append_assoc] using h3
    · ftactic =>
        have hEq : modeBv = 0 := by assumption
        have hEqN : modeBv.toNat = 0 := by rw [hEq]; rfl
        apply stepV3_wp_call_put_str16 hStr16 hm; intro p1 m1 h1
        apply stepV3_wp_call_put_str16 hStr16 h1; intro p2 m2 h2
        apply stepV3_wp_call_put_str16 hStr16 h2; intro p3 m3 h3
        apply stepV3_wp_call_put_str16 hStr16 h3; intro p4 m4 h4
        apply stepV3_wp_call_put_str16 hStr16 h4; intro p5 m5 h5
        apply stepV3_wp_call_put_str16 hStr16 h5; intro p6 m6 h6
        apply stepV3_wp_call_put_str16 hStr16 h6; intro p7 m7 h7
        apply stepV3_wp_call_put_str16 hStr16 h7; intro p8 m8 h8
        apply stepV3_wp_call_put_str16 hStr16 h8; intro p9 m9 h9
        apply stepV3_wp_call_put_str16 hStr16 h9; intro p10 m10 h10
        apply stepV3_wp_call_put_str16 hStr16 h10; intro p11 m11 h11
        apply stepV3_wp_call_put_str16 hStr16 h11; intro p12 m12 h12
        apply stepV3_wp_call_put_str16 hStr16 h12; intro p13 m13 h13
        apply stepV3_wp_call_put_str16 hStr16 h13; intro p14 m14 h14
        apply stepV3_wp_call_put_str16 hStr16 h14; intro p15 m15 h15
        apply stepV3_wp_call_put_str16 hStr16 h15; intro p16 m16 h16
        apply stepV3_wp_call_put_str16 hStr16 h16; intro p17 m17 h17
        apply stepV3_wp_call_put_str16 hStr16 h17; intro p18 m18 h18
        apply stepV3_wp_call_put_str16 hStr16 h18; intro p19 m19 h19
        apply stepV3_wp_call_put_str16 hStr16 h19; intro p20 m20 h20
        apply stepV3_wp_call_put_str16 hStr16 h20; intro p21 m21 h21
        apply stepV3_wp_call_put_str16 hStr16 h21; intro p22 m22 h22
        apply stepV3_wp_call_put_str16 hStr16 h22; intro p23 m23 h23
        apply stepV3_wp_call_put_str16 hStr16 h23; intro p24 m24 h24
        apply stepV3_wp_call_put_str16 hStr16 h24; intro p25 m25 h25
        apply stepV3_wp_call_put_str16 hStr16 h25; intro p26 m26 h26
        apply stepV3_wp_call_put_str16 hStr16 h26; intro p27 m27 h27
        apply stepV3_wp_call_put_str16 hStr16 h27; intro p28 m28 h28
        apply stepV3_wp_call_put_str16 hStr16 h28; intro p29 m29 h29
        apply stepV3_wp_call_put_str16 hStr16 h29; intro p30 m30 h30
        apply stepV3_wp_call_put_str16 hStr16 h30; intro p31 m31 h31
        apply stepV3_wp_call_put_str16 hStr16 h31; intro p32 m32 h32
        apply stepV3_wp_call_put_str16 hStr16 h32; intro p33 m33 h33
        apply stepV3_wp_call_put_chunk hChunk h33; intro p34 m34 h34
        apply hQ p34 m34; dsimp only [Arg.val] at h34
        have h8n : (8 : BitVec 64).toNat = 8 := rfl
        rw [h8n] at h34
        rw [ite_eq_left hEqN, ← stepV3RootsBChunks_eq]
        simpa only [List.append_assoc] using h34

/-- 14. `brep_stepv3_emit_header_wp` (AP214 Ed.3 or AP242 + `#1..#18`). -/
public theorem brep_stepv3_emit_header_wp (Γ : Env)
    (hChunk : Γ.Has "brep_stepv3_put_chunk" brepStepV3PutChunkSpec)
    (hStr16 : Γ.Has "brep_stepv3_put_str16" brepStepV3PutStr16Spec)
    (hRootsA : Γ.Has "brep_stepv3_emit_roots_a" brepStepV3EmitRootsASpec)
    (hRootsB : Γ.Has "brep_stepv3_emit_roots_b" brepStepV3EmitRootsBSpec) :
    ∀ xs m Q X, brepStepV3EmitHeaderSpec xs m Q X →
      Func.wp Γ brep_stepv3_emit_header.body xs m Q X := by
  dsimp [brep_stepv3_emit_header]
  rintro ⟨bufPtr, capBv, posBv, apBv, ⟨⟩⟩ m Q X ⟨emitted, R, hm, hQ⟩
  dsimp only [Func.wp, brep_stepv3_emit_header_body]
  let pfx := if apBv.toNat ≠ 0 then stepV3HeaderAp242PrefixBytes else stepV3HeaderAp214PrefixBytes
  apply wp_join_state1 (fun p : BitVec 64 => p)
    (fun p mJ => (StepV3BufState bufPtr capBv.toNat p (emitted ++ pfx) ⋆ R) mJ)
  · intro _ pJ mJ hJ
    apply stepV3_wp_call_emit_roots_a hRootsA hJ; intro pA mA hA
    apply stepV3_wp_call_emit_roots_b hRootsB hA (mode := 0#64); intro pB mB hB
    apply hQ pB mB
    have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
    rw [ite_eq_left h0] at hB
    unfold stepV3HeaderBytes
    by_cases hap : apBv.toNat ≠ 0
    · have ht : decide (apBv.toNat ≠ 0) = true := decide_eq_true hap
      dsimp only [pfx] at hB; rw [ite_eq_left hap] at hB
      rw [ht, ite_eq_left rfl]; simpa only [List.append_assoc] using hB
    · have hf : decide (apBv.toNat ≠ 0) = false := decide_eq_false hap
      dsimp only [pfx] at hB; rw [ite_eq_right hap] at hB
      rw [hf, ite_eq_right (by decide)]; simpa only [List.append_assoc] using hB
  · intro J hJ
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hNe : apBv ≠ 0 := by assumption
          have hNeN : apBv.toNat ≠ 0 := fun h => hNe (BitVec.eq_of_toNat_eq h)
          apply stepV3_wp_call_put_str16 hStr16 hm; intro p1 m1 h1
          apply stepV3_wp_call_put_str16 hStr16 h1; intro p2 m2 h2
          apply stepV3_wp_call_put_str16 hStr16 h2; intro p3 m3 h3
          apply stepV3_wp_call_put_str16 hStr16 h3; intro p4 m4 h4
          apply stepV3_wp_call_put_str16 hStr16 h4; intro p5 m5 h5
          apply stepV3_wp_call_put_str16 hStr16 h5; intro p6 m6 h6
          apply stepV3_wp_call_put_str16 hStr16 h6; intro p7 m7 h7
          apply stepV3_wp_call_put_str16 hStr16 h7; intro p8 m8 h8
          apply stepV3_wp_call_put_str16 hStr16 h8; intro p9 m9 h9
          apply stepV3_wp_call_put_str16 hStr16 h9; intro p10 m10 h10
          apply stepV3_wp_call_put_str16 hStr16 h10; intro p11 m11 h11
          apply stepV3_wp_call_put_str16 hStr16 h11; intro p12 m12 h12
          apply stepV3_wp_call_put_str16 hStr16 h12; intro p13 m13 h13
          apply stepV3_wp_call_put_str16 hStr16 h13; intro p14 m14 h14
          apply stepV3_wp_call_put_str16 hStr16 h14; intro p15 m15 h15
          apply stepV3_wp_call_put_str16 hStr16 h15; intro p16 m16 h16
          apply stepV3_wp_call_put_str16 hStr16 h16; intro p17 m17 h17
          apply stepV3_wp_call_put_str16 hStr16 h17; intro p18 m18 h18
          apply stepV3_wp_call_put_str16 hStr16 h18; intro p19 m19 h19
          apply stepV3_wp_call_put_str16 hStr16 h19; intro p20 m20 h20
          apply stepV3_wp_call_put_str16 hStr16 h20; intro p21 m21 h21
          apply stepV3_wp_call_put_str16 hStr16 h21; intro p22 m22 h22
          apply stepV3_wp_call_put_str16 hStr16 h22; intro p23 m23 h23
          apply stepV3_wp_call_put_str16 hStr16 h23; intro p24 m24 h24
          apply stepV3_wp_call_put_str16 hStr16 h24; intro p25 m25 h25
          apply stepV3_wp_call_put_str16 hStr16 h25; intro p26 m26 h26
          apply stepV3_wp_call_put_chunk hChunk h26; intro p27 m27 h27
          apply hJ p27 m27
          dsimp only [Arg.val, pfx] at h27 ⊢
          have h4n : (4 : BitVec 64).toNat = 4 := rfl
          rw [h4n] at h27
          rw [ite_eq_left hNeN, ← stepV3HdrAp242Chunks_eq]
          simpa only [List.append_assoc] using h27
      · ftactic =>
          have hEq : apBv = 0 := by assumption
          have hEqN : apBv.toNat = 0 := by rw [hEq]; rfl
          apply stepV3_wp_call_put_str16 hStr16 hm; intro p1 m1 h1
          apply stepV3_wp_call_put_str16 hStr16 h1; intro p2 m2 h2
          apply stepV3_wp_call_put_str16 hStr16 h2; intro p3 m3 h3
          apply stepV3_wp_call_put_str16 hStr16 h3; intro p4 m4 h4
          apply stepV3_wp_call_put_str16 hStr16 h4; intro p5 m5 h5
          apply stepV3_wp_call_put_str16 hStr16 h5; intro p6 m6 h6
          apply stepV3_wp_call_put_str16 hStr16 h6; intro p7 m7 h7
          apply stepV3_wp_call_put_str16 hStr16 h7; intro p8 m8 h8
          apply stepV3_wp_call_put_str16 hStr16 h8; intro p9 m9 h9
          apply stepV3_wp_call_put_str16 hStr16 h9; intro p10 m10 h10
          apply stepV3_wp_call_put_str16 hStr16 h10; intro p11 m11 h11
          apply stepV3_wp_call_put_str16 hStr16 h11; intro p12 m12 h12
          apply stepV3_wp_call_put_str16 hStr16 h12; intro p13 m13 h13
          apply stepV3_wp_call_put_str16 hStr16 h13; intro p14 m14 h14
          apply stepV3_wp_call_put_str16 hStr16 h14; intro p15 m15 h15
          apply stepV3_wp_call_put_str16 hStr16 h15; intro p16 m16 h16
          apply stepV3_wp_call_put_str16 hStr16 h16; intro p17 m17 h17
          apply stepV3_wp_call_put_str16 hStr16 h17; intro p18 m18 h18
          apply stepV3_wp_call_put_str16 hStr16 h18; intro p19 m19 h19
          apply stepV3_wp_call_put_str16 hStr16 h19; intro p20 m20 h20
          apply stepV3_wp_call_put_str16 hStr16 h20; intro p21 m21 h21
          apply stepV3_wp_call_put_chunk hChunk h21; intro p22 m22 h22
          apply stepV3_wp_call_put_chunk hChunk h22; intro p23 m23 h23
          apply hJ p23 m23
          dsimp only [Arg.val, pfx] at h23 ⊢
          have h8n : (8 : BitVec 64).toNat = 8 := rfl
          have h6n : (6 : BitVec 64).toNat = 6 := rfl
          rw [h8n, h6n] at h23
          rw [ite_eq_right (by omega), ← stepV3HdrAp214Chunks_eq]
          simpa only [List.append_assoc] using h23

#assert_std3 stepV3_wp_call_put_chunk
#assert_std3 stepV3_wp_call_put_str16
#assert_std3 stepV3_wp_call_dec_len
#assert_std3 stepV3_wp_call_put_u64
#assert_std3 stepV3_wp_call_put_u64_zpad
#assert_std3 stepV3_wp_call_put_u64_fixed
#assert_std3 stepV3_wp_call_put_fixed
#assert_std3 stepV3_wp_call_put_ref
#assert_std3 stepV3_wp_call_put_bool
#assert_std3 stepV3_wp_call_put_vec3
#assert_std3 stepV3_wp_call_emit_ax2
#assert_std3 stepV3_wp_call_emit_roots_a
#assert_std3 stepV3_wp_call_emit_roots_b
#assert_std3 stepV3_wp_call_emit_header
#assert_std3 brep_stepv3_put_chunk_wp
#assert_std3 brep_stepv3_put_str16_wp
#assert_std3 brep_stepv3_dec_len_wp
#assert_std3 brep_stepv3_put_u64_wp
#assert_std3 brep_stepv3_put_u64_zpad_wp
#assert_std3 brep_stepv3_put_u64_fixed_wp
#assert_std3 brep_stepv3_put_fixed_wp
#assert_std3 brep_stepv3_put_ref_wp
#assert_std3 brep_stepv3_put_bool_wp
#assert_std3 brep_stepv3_put_vec3_wp
#assert_std3 brep_stepv3_emit_ax2_wp
#assert_std3 brep_stepv3_emit_roots_a_wp
#assert_std3 brep_stepv3_emit_roots_b_wp
#assert_std3 brep_stepv3_emit_header_wp

end LeanQbe.T.Examples.BRep.Proofs
