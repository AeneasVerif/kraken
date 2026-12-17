/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.StepExport
public import LeanQbe.T.Examples.BRep.Spec.StepExport
public import LeanQbe.T.Examples.BRep.Proofs.StepExportMath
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
# FrameCalc V2.8 WP Proofs — Core Primitives & Framing (`StepExportCoreWp.lean`)

Verifies functions `1`–`12` of `BRep/Src/StepExport.lean` (`<= std3`, `0 sorry`, `#assert_std3`,
FrameCalc V2.8 — zero `bv_omega`, zero `sep_ac`):
* Tier A/B byte & fixed-point decimal primitives (`1`–`10`):
  `brep_step_put_chunk`, `brep_step_put_str16`, `brep_step_dec_len`, `brep_step_put_u64`,
  `brep_step_put_u64_zpad6`, `brep_step_put_u64_fixed6`, `brep_step_put_fixed6`,
  `brep_step_put_ref`, `brep_step_put_fixed6_sep`, `brep_step_put_bool`.
* Tier C ISO-10303-21 framing emitters (`11`–`12`):
  `brep_step_emit_header`, `brep_step_emit_footer`.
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
open LeanQbe.T.Examples.BRep.Src.StepExport
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Reusable `wp` Call Combinators & FrameCalc Auto-Store Bridges -/

public theorem wp_call_put_chunk {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aCap aPos aPacked aLen : Arg Val i64} {buf cap pos : BitVec 64}
    {emitted : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_step_put_chunk" brepStepPutChunkSpec)
    (hm : (StepBufState buf cap.toNat pos emitted ⋆ R) m)
    (hLen : aLen.val.toNat ≤ 8 := by decide)
    (hBuf : aBuf.val = buf := by rfl) (hCap : aCap.val = cap := by rfl)
    (hPos : aPos.val = pos := by rfl)
    (hk : ∀ (pos' : BitVec 64) (m' : Mem 64),
      (StepBufState buf cap.toNat pos'
        (emitted ++ chunkBytesLE aPacked.val.toNat aLen.val.toNat) ⋆ R) m' →
      wp Γ Q X (k (pos', PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_step_put_chunk" (aBuf, aCap, aPos, aPacked, aLen, PUnit.unit) k) m := by
  refine ⟨fun (pos', _) m' => (StepBufState buf cap.toNat pos'
      (emitted ++ chunkBytesLE aPacked.val.toNat aLen.val.toNat) ⋆ R) m', X, ?_,
    fun (pos', _) m' h' => hk pos' m' h', fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X
  dsimp only [brepStepPutChunkSpec, vals]
  rw [hBuf, hCap, hPos]
  exact ⟨emitted, R, hLen, hm, fun _ _ h' => h'⟩

public theorem wp_call_put_str16 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aCap aPos aW0 aW1 : Arg Val i64} {buf cap pos : BitVec 64}
    {emitted : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_step_put_str16" brepStepPutStr16Spec)
    (hm : (StepBufState buf cap.toNat pos emitted ⋆ R) m)
    (hBuf : aBuf.val = buf := by rfl) (hCap : aCap.val = cap := by rfl)
    (hPos : aPos.val = pos := by rfl)
    (hk : ∀ (pos' : BitVec 64) (m' : Mem 64),
      (StepBufState buf cap.toNat pos'
        (emitted ++ chunkBytesLE aW0.val.toNat 8 ++ chunkBytesLE aW1.val.toNat 8) ⋆ R) m' →
      wp Γ Q X (k (pos', PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_step_put_str16" (aBuf, aCap, aPos, aW0, aW1, PUnit.unit) k) m := by
  refine ⟨fun (pos', _) m' => (StepBufState buf cap.toNat pos'
      (emitted ++ chunkBytesLE aW0.val.toNat 8 ++ chunkBytesLE aW1.val.toNat 8) ⋆ R) m', X, ?_,
    fun (pos', _) m' h' => hk pos' m' h', fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X
  dsimp only [brepStepPutStr16Spec, vals]
  rw [hBuf, hCap, hPos]
  exact ⟨emitted, R, hm, fun _ _ h' => h'⟩

public theorem wp_call_dec_len {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aV : Arg Val i64} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_step_dec_len" brepStepDecLenSpec)
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (decNatLen aV.val.toNat), PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64]) (bs := [i64]) "brep_step_dec_len" (aV, PUnit.unit) k) m := by
  refine ⟨fun (r, _) m' => r = BitVec.ofNat 64 (decNatLen aV.val.toNat) ∧ m' = m, X, ?_,
    fun (_, _) _ ⟨hr, hm'⟩ => hr ▸ hm' ▸ hk, fun _ _ _ _ hx => hx⟩
  exact hHas _ m _ X ⟨rfl, rfl⟩

public theorem wp_call_put_u64 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aCap aPos aV : Arg Val i64} {buf cap pos : BitVec 64}
    {emitted : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_step_put_u64" brepStepPutU64Spec)
    (hm : (StepBufState buf cap.toNat pos emitted ⋆ R) m)
    (hBuf : aBuf.val = buf := by rfl) (hCap : aCap.val = cap := by rfl)
    (hPos : aPos.val = pos := by rfl)
    (hk : ∀ (pos' : BitVec 64) (m' : Mem 64),
      (StepBufState buf cap.toNat pos' (emitted ++ decNatBytes aV.val.toNat) ⋆ R) m' →
      wp Γ Q X (k (pos', PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
      "brep_step_put_u64" (aBuf, aCap, aPos, aV, PUnit.unit) k) m := by
  refine ⟨fun (pos', _) m' => (StepBufState buf cap.toNat pos'
      (emitted ++ decNatBytes aV.val.toNat) ⋆ R) m', X, ?_,
    fun (pos', _) m' h' => hk pos' m' h', fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X
  dsimp only [brepStepPutU64Spec, vals]
  rw [hBuf, hCap, hPos]
  exact ⟨emitted, R, hm, fun _ _ h' => h'⟩

public theorem wp_call_put_u64_zpad6 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aCap aPos aV : Arg Val i64} {buf cap pos : BitVec 64}
    {emitted : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_step_put_u64_zpad6" brepStepPutU64Zpad6Spec)
    (hm : (StepBufState buf cap.toNat pos emitted ⋆ R) m)
    (hBuf : aBuf.val = buf := by rfl) (hCap : aCap.val = cap := by rfl)
    (hPos : aPos.val = pos := by rfl)
    (hk : ∀ (pos' : BitVec 64) (m' : Mem 64),
      (StepBufState buf cap.toNat pos' (emitted ++ decFixedBytes 6 aV.val.toNat) ⋆ R) m' →
      wp Γ Q X (k (pos', PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
      "brep_step_put_u64_zpad6" (aBuf, aCap, aPos, aV, PUnit.unit) k) m := by
  refine ⟨fun (pos', _) m' => (StepBufState buf cap.toNat pos'
      (emitted ++ decFixedBytes 6 aV.val.toNat) ⋆ R) m', X, ?_,
    fun (pos', _) m' h' => hk pos' m' h', fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X
  dsimp only [brepStepPutU64Zpad6Spec, vals]
  rw [hBuf, hCap, hPos]
  exact ⟨emitted, R, hm, fun _ _ h' => h'⟩

public theorem wp_call_put_u64_fixed6 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aCap aPos aMag : Arg Val i64} {buf cap pos : BitVec 64}
    {emitted : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_step_put_u64_fixed6" brepStepPutU64Fixed6Spec)
    (hm : (StepBufState buf cap.toNat pos emitted ⋆ R) m)
    (hBuf : aBuf.val = buf := by rfl) (hCap : aCap.val = cap := by rfl)
    (hPos : aPos.val = pos := by rfl)
    (hk : ∀ (pos' : BitVec 64) (m' : Mem 64),
      (StepBufState buf cap.toNat pos' (emitted ++ fixed6U64Bytes aMag.val.toNat) ⋆ R) m' →
      wp Γ Q X (k (pos', PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
      "brep_step_put_u64_fixed6" (aBuf, aCap, aPos, aMag, PUnit.unit) k) m := by
  refine ⟨fun (pos', _) m' => (StepBufState buf cap.toNat pos'
      (emitted ++ fixed6U64Bytes aMag.val.toNat) ⋆ R) m', X, ?_,
    fun (pos', _) m' h' => hk pos' m' h', fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X
  dsimp only [brepStepPutU64Fixed6Spec, vals]
  rw [hBuf, hCap, hPos]
  exact ⟨emitted, R, hm, fun _ _ h' => h'⟩

public theorem wp_call_put_fixed6 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aCap aPos aV : Arg Val i64} {buf cap pos : BitVec 64}
    {emitted : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_step_put_fixed6" brepStepPutFixed6Spec)
    (hm : (StepBufState buf cap.toNat pos emitted ⋆ R) m)
    (hBuf : aBuf.val = buf := by rfl) (hCap : aCap.val = cap := by rfl)
    (hPos : aPos.val = pos := by rfl)
    (hk : ∀ (pos' : BitVec 64) (m' : Mem 64),
      (StepBufState buf cap.toNat pos' (emitted ++ fixed6I64Bytes aV.val.toInt) ⋆ R) m' →
      wp Γ Q X (k (pos', PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
      "brep_step_put_fixed6" (aBuf, aCap, aPos, aV, PUnit.unit) k) m := by
  refine ⟨fun (pos', _) m' => (StepBufState buf cap.toNat pos'
      (emitted ++ fixed6I64Bytes aV.val.toInt) ⋆ R) m', X, ?_,
    fun (pos', _) m' h' => hk pos' m' h', fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X
  dsimp only [brepStepPutFixed6Spec, vals]
  rw [hBuf, hCap, hPos]
  exact ⟨emitted, R, hm, fun _ _ h' => h'⟩

public theorem wp_call_put_ref {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aCap aPos aId : Arg Val i64} {buf cap pos : BitVec 64}
    {emitted : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_step_put_ref" brepStepPutRefSpec)
    (hm : (StepBufState buf cap.toNat pos emitted ⋆ R) m)
    (hBuf : aBuf.val = buf := by rfl) (hCap : aCap.val = cap := by rfl)
    (hPos : aPos.val = pos := by rfl)
    (hk : ∀ (pos' : BitVec 64) (m' : Mem 64),
      (StepBufState buf cap.toNat pos' (emitted ++ stepRefBytes aId.val.toNat) ⋆ R) m' →
      wp Γ Q X (k (pos', PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
      "brep_step_put_ref" (aBuf, aCap, aPos, aId, PUnit.unit) k) m := by
  refine ⟨fun (pos', _) m' => (StepBufState buf cap.toNat pos'
      (emitted ++ stepRefBytes aId.val.toNat) ⋆ R) m', X, ?_,
    fun (pos', _) m' h' => hk pos' m' h', fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X
  dsimp only [brepStepPutRefSpec, vals]
  rw [hBuf, hCap, hPos]
  exact ⟨emitted, R, hm, fun _ _ h' => h'⟩

public theorem wp_call_put_fixed6_sep {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aCap aPos aV aSep : Arg Val i64} {buf cap pos : BitVec 64}
    {emitted : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_step_put_fixed6_sep" brepStepPutFixed6SepSpec)
    (hm : (StepBufState buf cap.toNat pos emitted ⋆ R) m)
    (hBuf : aBuf.val = buf := by rfl) (hCap : aCap.val = cap := by rfl)
    (hPos : aPos.val = pos := by rfl)
    (hk : ∀ (pos' : BitVec 64) (m' : Mem 64),
      (StepBufState buf cap.toNat pos'
        (emitted ++ chunkBytesLE aSep.val.toNat 1 ++ fixed6I64Bytes aV.val.toInt) ⋆ R) m' →
      wp Γ Q X (k (pos', PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_step_put_fixed6_sep" (aBuf, aCap, aPos, aV, aSep, PUnit.unit) k) m := by
  refine ⟨fun (pos', _) m' => (StepBufState buf cap.toNat pos'
      (emitted ++ chunkBytesLE aSep.val.toNat 1 ++ fixed6I64Bytes aV.val.toInt) ⋆ R) m', X, ?_,
    fun (pos', _) m' h' => hk pos' m' h', fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X
  dsimp only [brepStepPutFixed6SepSpec, vals]
  rw [hBuf, hCap, hPos]
  exact ⟨emitted, R, hm, fun _ _ h' => h'⟩

public theorem wp_call_put_bool {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aCap aPos aB : Arg Val i64} {buf cap pos : BitVec 64}
    {emitted : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_step_put_bool" brepStepPutBoolSpec)
    (hm : (StepBufState buf cap.toNat pos emitted ⋆ R) m)
    (hBuf : aBuf.val = buf := by rfl) (hCap : aCap.val = cap := by rfl)
    (hPos : aPos.val = pos := by rfl)
    (hk : ∀ (pos' : BitVec 64) (m' : Mem 64),
      (StepBufState buf cap.toNat pos' (emitted ++ stepBoolBytes aB.val.toNat) ⋆ R) m' →
      wp Γ Q X (k (pos', PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
      "brep_step_put_bool" (aBuf, aCap, aPos, aB, PUnit.unit) k) m := by
  refine ⟨fun (pos', _) m' => (StepBufState buf cap.toNat pos'
      (emitted ++ stepBoolBytes aB.val.toNat) ⋆ R) m', X, ?_,
    fun (pos', _) m' h' => hk pos' m' h', fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X
  dsimp only [brepStepPutBoolSpec, vals]
  rw [hBuf, hCap, hPos]
  exact ⟨emitted, R, hm, fun _ _ h' => h'⟩

private theorem stepMaxCap_lt_pow64 : stepMaxCap < 2 ^ 64 := by decide

private theorem step_lt_pow64_of_le_cap {a cap : Nat}
    (ha : a ≤ cap) (hCap : cap ≤ stepMaxCap) : a < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_trans ha hCap) stepMaxCap_lt_pow64

private theorem step_add_gt_of_sub_lt {cap len pos : BitVec 64} {em : Nat}
    (hNotLt : ¬ cap.toNat < len.toNat) (hSubLt : (cap - len).toNat < pos.toNat)
    (hPos : pos.toNat = em) : cap.toNat < em + len.toNat := by
  have hLe : len.toNat ≤ cap.toNat := Nat.le_of_not_lt hNotLt
  rw [bv64_sub_toNat_st hLe, hPos] at hSubLt
  exact Nat.sub_add_cancel hLe ▸ Nat.add_lt_add_right hSubLt len.toNat

private theorem step_add_le_of_not_sub_lt {cap len pos : BitVec 64} {em : Nat}
    (hNotLt : ¬ cap.toNat < len.toNat) (hNotSubLt : ¬ (cap - len).toNat < pos.toNat)
    (hPos : pos.toNat = em) : em + len.toNat ≤ cap.toNat := by
  have hLe : len.toNat ≤ cap.toNat := Nat.le_of_not_lt hNotLt
  have hPosLe : em ≤ cap.toNat - len.toNat := by
    rw [← hPos, ← bv64_sub_toNat_st hLe]
    exact Nat.le_of_not_lt hNotSubLt
  exact Nat.sub_add_cancel hLe ▸ Nat.add_le_add_right hPosLe len.toNat

private theorem nat_add_sub_add_eq {em n cap : Nat} (hFit : em + n ≤ cap) :
    n + (cap - (em + n)) = cap - em := by
  have h1 : em + (n + (cap - (em + n))) = em + (cap - em) := by
    rw [← Nat.add_assoc, Nat.add_sub_of_le hFit,
      Nat.add_sub_of_le (Nat.le_trans (Nat.le_add_right em n) hFit)]
  exact Nat.add_left_cancel h1

private theorem nat_sub_pred_eq {a b : Nat} (hb : 0 < b) (hle : b ≤ a) :
    a - (b - 1) = (a - b) + 1 := by
  have h1 : (b - 1) + (a - (b - 1)) = (b - 1) + ((a - b) + 1) := by
    rw [Nat.add_sub_of_le (Nat.le_trans (Nat.sub_le b 1) hle),
      ← Nat.add_assoc, Nat.add_comm (b - 1) (a - b), Nat.add_assoc,
      Nat.sub_add_cancel hb, Nat.add_comm, Nat.add_sub_of_le hle]
  exact Nat.add_left_cancel h1

private theorem nat_sub_add_succ_eq {cap em k : Nat} (hFit : em + (k + 1) ≤ cap) :
    cap - (em + k) = cap - (em + (k + 1)) + 1 := by
  have h1 : (em + (k + 1)) + (cap - (em + (k + 1)) + 1) =
      (em + (k + 1)) + (cap - (em + k)) := by
    have hle : em + k ≤ cap :=
      Nat.le_trans (Nat.add_le_add_left (Nat.le_succ k) em) hFit
    rw [← Nat.add_assoc, Nat.add_sub_of_le hFit, ← Nat.add_assoc, Nat.add_comm (em + k) 1,
      Nat.add_assoc, Nat.add_sub_of_le hle, Nat.add_comm]
  exact (Nat.add_left_cancel h1).symm

private theorem toBytes1_bv8_eq (b : BitVec 8) :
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

private theorem bytes_append_eq (a : BitVec 64) (xs ys : List UInt8)
    (hFit : xs.length + ys.length ≤ 2 ^ 64) :
    bytes a (xs ++ ys) = (bytes a xs ⋆ bytes (a + BitVec.ofNat 64 xs.length) ys) :=
  eq_append_At a xs ys hFit

private theorem bytes_store_front_step {base : BitVec 64} {pre bs pk : List UInt8}
    {bv : BitVec 8} {b : UInt8} {R : Mem 64 → Prop} {m' : Mem 64} {rem : Nat}
    (hBs : bs.length = rem + 1) (hFit : pre.length + rem + 1 ≤ 2 ^ 64)
    (hPk : pk = Int.toBytes 1 bv.toInt ++ bs.drop 1)
    (hB : UInt8.ofNat bv.toNat = b)
    (hm : (bytes base pre ⋆ (bytes (base + BitVec.ofNat 64 pre.length) pk ⋆ R)) m') :
    (bytes base (pre ++ [b]) ⋆
      region (base + BitVec.ofNat 64 (pre.length + 1)) rem ⋆ R) m' := by
  rw [hPk, toBytes1_bv8_eq, hB] at hm
  have hDropLen : (bs.drop 1).length = rem := by simp [hBs]
  have h1Rem : [b].length + (bs.drop 1).length ≤ 2 ^ 64 := by
    rw [List.length_singleton, hDropLen, Nat.add_comm]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.le_add_left rem pre.length) 1) hFit
  rw [bytes_append_eq (base + BitVec.ofNat 64 pre.length) [b] (bs.drop 1) h1Rem,
    List.length_singleton, ptr_add_ofNat_assoc] at hm
  have hm1 : (bytes base pre ⋆ bytes (base + BitVec.ofNat 64 pre.length) [b] ⋆
      (bytes (base + BitVec.ofNat 64 (pre.length + 1)) (bs.drop 1) ⋆ R)) m' := by fperm hm
  have hPre1 : pre.length + [b].length ≤ 2 ^ 64 := by
    rw [List.length_singleton]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right pre.length rem) 1) hFit
  have hm2 := bytes_append_frame hPre1 hm1
  have hm3 : (bytes (base + BitVec.ofNat 64 (pre.length + 1)) (bs.drop 1) ⋆
      (bytes base (pre ++ [b]) ⋆ R)) m' := by fperm hm2
  have hm4 : (region (base + BitVec.ofNat 64 (pre.length + 1)) rem ⋆
      (bytes base (pre ++ [b]) ⋆ R)) m' :=
    sep_mono (fun _ hx => hDropLen ▸ bytes_to_region hx) hm3
  fperm hm4

private theorem bytes_store_back_step {a : BitVec 64} {bs pk suf : List UInt8}
    {bv : BitVec 8} {b : UInt8} {R : Mem 64 → Prop} {m' : Mem 64} {rem : Nat}
    (hBs : bs.length = rem + 1) (hFit : rem + 1 + suf.length ≤ 2 ^ 64)
    (hPk : pk = bs.take rem ++ Int.toBytes 1 bv.toInt ++ bs.drop (rem + 1))
    (hB : UInt8.ofNat bv.toNat = b)
    (hm : (bytes a pk ⋆ (bytes (a + BitVec.ofNat 64 (rem + 1)) suf ⋆ R)) m') :
    (region a rem ⋆ bytes (a + BitVec.ofNat 64 rem) (b :: suf) ⋆ R) m' := by
  have hDropNil : bs.drop (rem + 1) = [] := List.drop_eq_nil_of_le (Nat.le_of_eq hBs)
  have hTakeLen : (bs.take rem).length = rem :=
    List.length_take_of_le (hBs ▸ Nat.le_succ rem)
  rw [hPk, hDropNil, List.append_nil, toBytes1_bv8_eq, hB] at hm
  have hTake1 : (bs.take rem).length + [b].length ≤ 2 ^ 64 := by
    rw [hTakeLen, List.length_singleton]
    exact Nat.le_trans (Nat.le_add_right (rem + 1) suf.length) hFit
  rw [bytes_append_eq a (bs.take rem) [b] hTake1, hTakeLen] at hm
  have hm1 : (bytes (a + BitVec.ofNat 64 rem) [b] ⋆
      bytes (a + BitVec.ofNat 64 rem + 1#64) suf ⋆
      (bytes a (bs.take rem) ⋆ R)) m' := by
    rw [ptr_add_ofNat_assoc]; fperm hm
  have hSuf1 : 1 + suf.length ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.add_le_add_right (Nat.le_add_left 1 rem) suf.length) hFit
  have hm2 := bytes_cons_frame hSuf1 hm1
  have hm3 : (bytes a (bs.take rem) ⋆
      (bytes (a + BitVec.ofNat 64 rem) (b :: suf) ⋆ R)) m' := by fperm hm2
  have hm4 : (region a rem ⋆ (bytes (a + BitVec.ofNat 64 rem) (b :: suf) ⋆ R)) m' :=
    sep_mono (fun _ hx => hTakeLen ▸ bytes_to_region hx) hm3
  fperm hm4

/-! ## 2. Tier A/B Byte & Decimal Primitives WP (`1`–`10`) -/

/-- 1. `brep_step_put_chunk_wp`. -/
public theorem brep_step_put_chunk_wp (Γ : Env) :
    ∀ xs m Q X, brepStepPutChunkSpec xs m Q X →
      Func.wp Γ brep_step_put_chunk.body xs m Q X := by
  dsimp [brep_step_put_chunk]
  rintro ⟨bufPtr, capBv, posBv, packedBv, lenBv, ⟨⟩⟩ m Q X ⟨emitted, R, hLen8, hm, hQ⟩
  dsimp only [Func.wp, brep_step_put_chunk_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hEq : posBv = stepOvf := by assumption
        subst hEq
        exact stepBufState_ovf_append hm
    · ftactic =>
        have hgt : capBv.toNat < lenBv.toNat := by assumption
        refine stepBufState_to_ovf ?_ hm
        rw [List.length_append, chunkBytesLE_length]
        exact Nat.lt_of_lt_of_le hgt (Nat.le_add_left _ _)
    · ftactic =>
        have hNe : posBv ≠ stepOvf := by assumption
        obtain ⟨hCap, hEmLe, hPosEq, _⟩ := stepBufState_active_elim hNe hm
        have hPosNat : posBv.toNat = emitted.length := by
          rw [hPosEq, bv64_ofNat_toNat_st (step_lt_pow64_of_le_cap hEmLe hCap)]
        refine stepBufState_to_ovf ?_ hm
        rw [List.length_append, chunkBytesLE_length]
        exact step_add_gt_of_sub_lt (by assumption) (by assumption) hPosNat
    · ftactic =>
        have hNe : posBv ≠ stepOvf := by assumption
        obtain ⟨hCap, hEmLe, hPosEq, hmAct⟩ := stepBufState_active_elim hNe hm
        have hPosNat : posBv.toNat = emitted.length := by
          rw [hPosEq, bv64_ofNat_toNat_st (step_lt_pow64_of_le_cap hEmLe hCap)]
        have hFit : emitted.length + lenBv.toNat ≤ capBv.toNat :=
          step_add_le_of_not_sub_lt (by assumption) (by assumption) hPosNat
        floop_inv
          (inv := fun (v, k, ()) ml =>
            k.toNat ≤ lenBv.toNat ∧
            v.toNat = packedBv.toNat / 256 ^ k.toNat ∧
            (bytes bufPtr (emitted ++ chunkBytesLE packedBv.toNat k.toNat) ⋆
              region (bufPtr + BitVec.ofNat 64 (emitted.length + k.toNat))
                (capBv.toNat - (emitted.length + k.toNat)) ⋆ R) ml)
          (μ := fun (_, k, ()) => lenBv.toNat - k.toNat)
        · fjump
          refine ⟨Nat.zero_le _, by simp, ?_⟩
          simpa [chunkBytesLE] using hmAct
        · rename_i ml ih hkLe hvEq hmL
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hkLt : k.toNat < lenBv.toNat := by assumption
                have hk1 : (k + 1).toNat = k.toNat + 1 :=
                  bv64_add_toNat_st (Nat.lt_of_le_of_lt (Nat.add_le_add_right
                    (Nat.le_trans (Nat.le_of_lt hkLt) hLen8) 1) (by decide))
                change lenBv.toNat - (k + 1).toNat < lenBv.toNat - k.toNat
                rw [hk1]
                exact Nat.sub_lt_sub_left hkLt (Nat.lt_succ_self _)
            · ftactic =>
                rename_i bs hbs pk hpk _ hm'
                have hkLt : k.toNat < lenBv.toNat := by assumption
                have hk1 : (k + 1).toNat = k.toNat + 1 :=
                  bv64_add_toNat_st (Nat.lt_of_le_of_lt (Nat.add_le_add_right
                    (Nat.le_trans (Nat.le_of_lt hkLt) hLen8) 1) (by decide))
                have hk1Le : k.toNat + 1 ≤ lenBv.toNat := Nat.succ_le_of_lt hkLt
                have hFit1 : emitted.length + (k.toNat + 1) ≤ capBv.toNat :=
                  Nat.le_trans (Nat.add_le_add_left hk1Le emitted.length) hFit
                refine ⟨hk1 ▸ hk1Le, ?_, ?_⟩
                · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
                    show 2 ^ 8 = 256 from rfl, hvEq, hk1, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
                · rw [hk1, chunkBytesLE_succ_right, ← List.append_assoc]
                  have hPreLen : (emitted ++ chunkBytesLE packedBv.toNat k.toNat).length =
                      emitted.length + k.toNat := by
                    rw [List.length_append, chunkBytesLE_length]
                  have hB : UInt8.ofNat (BitVec.setWidth 8 (v &&& 255#64)).toNat =
                      UInt8.ofNat ((packedBv.toNat / 256 ^ k.toNat) % 256) := by
                    rw [bv64_and_ff_setWidth8, hvEq, UInt8.toNat_toBitVec, UInt8.ofNat_toNat]
                  have hStepFit : (emitted ++ chunkBytesLE packedBv.toNat k.toNat).length +
                      (capBv.toNat - (emitted.length + (k.toNat + 1))) + 1 ≤ 2 ^ 64 := by
                    rw [hPreLen, Nat.add_assoc, ← nat_sub_add_succ_eq hFit1,
                      Nat.add_sub_of_le (Nat.le_trans
                        (Nat.add_le_add_left (Nat.le_of_lt hkLt) emitted.length) hFit)]
                    exact Nat.le_of_lt (step_lt_pow64_of_le_cap (Nat.le_refl _) hCap)
                  have hStep := bytes_store_front_step
                    (rem := capBv.toNat - (emitted.length + (k.toNat + 1)))
                    (bs.1.trans (nat_sub_add_succ_eq hFit1)) hStepFit hpk hB
                    (by rw [hPreLen]; exact hm')
                  rw [hPreLen, Nat.add_assoc] at hStep
                  exact hStep
            · ftactic =>
                have hkEq : k.toNat = lenBv.toNat :=
                  Nat.le_antisymm hkLe (Nat.le_of_not_lt (by assumption))
                rw [hkEq] at hmL
                have hLenEq : (emitted ++ chunkBytesLE packedBv.toNat lenBv.toNat).length =
                    emitted.length + lenBv.toNat := by
                  rw [List.length_append, chunkBytesLE_length]
                have hFitLt : emitted.length + lenBv.toNat < 2 ^ 64 :=
                  step_lt_pow64_of_le_cap hFit hCap
                have hEndEq : posBv + lenBv =
                    BitVec.ofNat 64
                      (emitted ++ chunkBytesLE packedBv.toNat lenBv.toNat).length := by
                  rw [hLenEq]
                  apply BitVec.eq_of_toNat_eq
                  rw [bv64_add_toNat_st (hPosNat ▸ hFitLt), hPosNat, bv64_ofNat_toNat_st hFitLt]
                rw [hEndEq]
                refine stepBufState_active_intro hCap (hLenEq ▸ hFit) ?_
                rw [hLenEq]; exact hmL

#assert_std3 brep_step_put_chunk_wp

/-- 2. `brep_step_put_str16_wp`. -/
public theorem brep_step_put_str16_wp (Γ : Env)
    (hChunk : Γ.Has "brep_step_put_chunk" brepStepPutChunkSpec) :
    ∀ xs m Q X, brepStepPutStr16Spec xs m Q X →
      Func.wp Γ brep_step_put_str16.body xs m Q X := by
  dsimp [brep_step_put_str16]
  rintro ⟨bufPtr, capBv, posBv, w0Bv, w1Bv, ⟨⟩⟩ m Q X ⟨emitted, R, hm, hQ⟩
  dsimp only [Func.wp, brep_step_put_str16_body]
  apply wp_call_put_chunk hChunk hm; intro pos1 m1 hm1
  apply wp_call_put_chunk hChunk hm1; intro pos2 m2 hm2
  exact hQ pos2 m2 hm2

#assert_std3 brep_step_put_str16_wp

/-- 3. `brep_step_dec_len_wp`. -/
public theorem brep_step_dec_len_wp (Γ : Env) :
    ∀ xs m Q X, brepStepDecLenSpec xs m Q X →
      Func.wp Γ brep_step_dec_len.body xs m Q X := by
  dsimp [brep_step_dec_len]
  rintro ⟨vBv, ⟨⟩⟩ m Q X hQ
  dsimp only [brepStepDecLenSpec] at hQ
  dsimp only [Func.wp, brep_step_dec_len_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hlt : vBv.toNat < 10 := by assumption
        have hdl : decNatLen vBv.toNat = 1 := by unfold decNatLen; rw [ite_eq_left hlt]
        rw [hdl] at hQ; exact hQ
    · ftactic =>
        have hge : ¬ vBv.toNat < 10 := by assumption
        have hdl : decNatLen vBv.toNat = decNatLenAux 21 vBv.toNat := by
          unfold decNatLen; rw [ite_eq_right hge]
        floop_inv
          (inv := fun (v, n, ()) ml =>
            ml = m ∧ n.toNat ≤ 20 ∧
            n.toNat + decNatLenAux 21 v.toNat = decNatLen vBv.toNat)
          (μ := fun (v, _, ()) => v.toNat)
        · fjump
          exact ⟨rfl, Nat.zero_le _, by simp [hdl]⟩
        · rename_i ml ih hnLe hSum
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hvPos : 0 < v.toNat := by assumption
                have hDiv : (v / (10 : BitVec 64)).toNat = v.toNat / 10 :=
                  (bv64_div_rem_toNat v 10 (by decide)).1
                change (v / (10 : BitVec 64)).toNat < v.toNat
                rw [hDiv]
                exact Nat.div_lt_self hvPos (by decide)
            · ftactic =>
                have hvPos : 0 < v.toNat := by assumption
                have hStep := decNatLenAux_step hvPos v.isLt
                have hDiv : (v / (10 : BitVec 64)).toNat = v.toNat / 10 :=
                  (bv64_div_rem_toNat v 10 (by decide)).1
                have hdlLe : decNatLen vBv.toNat ≤ 20 := (decNatLen_bounds vBv.isLt).2.1
                have hn1 : (n + 1).toNat = n.toNat + 1 :=
                  bv64_add_toNat_st (Nat.lt_of_le_of_lt (Nat.add_le_add_right hnLe 1) (by decide))
                rw [hStep, ← Nat.add_assoc] at hSum
                refine ⟨rfl, ?_, ?_⟩
                · rw [hn1]
                  exact Nat.le_trans (Nat.le_add_right _ _) (hSum ▸ hdlLe)
                · rw [hn1, hDiv]; exact hSum
            · ftactic =>
                have hv0 : v.toNat = 0 :=
                  Nat.eq_zero_of_le_zero (Nat.le_of_not_lt (by assumption))
                have hAux0 : decNatLenAux 21 0 = 0 := rfl
                rw [hv0, hAux0, Nat.add_zero] at hSum
                have hnEq : n = BitVec.ofNat 64 (decNatLen vBv.toNat) := by
                  apply BitVec.eq_of_toNat_eq
                  rw [hSum, bv64_ofNat_toNat_st
                    (Nat.lt_of_le_of_lt (decNatLen_bounds vBv.isLt).2.1 (by decide))]
                rw [hnEq]; exact hQ

#assert_std3 brep_step_dec_len_wp

/-- 4. `brep_step_put_u64_wp`. -/
public theorem brep_step_put_u64_wp (Γ : Env)
    (hDecLen : Γ.Has "brep_step_dec_len" brepStepDecLenSpec) :
    ∀ xs m Q X, brepStepPutU64Spec xs m Q X →
      Func.wp Γ brep_step_put_u64.body xs m Q X := by
  dsimp [brep_step_put_u64]
  rintro ⟨bufPtr, capBv, posBv, vBv, ⟨⟩⟩ m Q X ⟨emitted, R, hm, hQ⟩
  dsimp only [Func.wp, brep_step_put_u64_body]
  apply wp_call_dec_len hDecLen
  dsimp only [Arg.val]
  have ⟨hDlPos, hDlLe20, hDlPow⟩ := decNatLen_bounds vBv.isLt
  have hDlNat : (BitVec.ofNat 64 (decNatLen vBv.toNat)).toNat = decNatLen vBv.toNat :=
    bv64_ofNat_toNat_st (Nat.lt_of_le_of_lt hDlLe20 (by decide))
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hEq : posBv = stepOvf := by assumption
        subst hEq
        exact stepBufState_ovf_append hm
    · ftactic =>
        have hgt : capBv.toNat < (BitVec.ofNat 64 (decNatLen vBv.toNat)).toNat := by assumption
        rw [hDlNat] at hgt
        refine stepBufState_to_ovf ?_ hm
        rw [List.length_append, decNatBytes_length]
        exact Nat.lt_of_lt_of_le hgt (Nat.le_add_left _ _)
    · ftactic =>
        have hNe : posBv ≠ stepOvf := by assumption
        obtain ⟨hCap, hEmLe, hPosEq, _⟩ := stepBufState_active_elim hNe hm
        have hPosNat : posBv.toNat = emitted.length := by
          rw [hPosEq, bv64_ofNat_toNat_st (step_lt_pow64_of_le_cap hEmLe hCap)]
        refine stepBufState_to_ovf ?_ hm
        rw [List.length_append, decNatBytes_length, ← hDlNat]
        exact step_add_gt_of_sub_lt (by assumption) (by assumption) hPosNat
    · ftactic =>
        have hNe : posBv ≠ stepOvf := by assumption
        obtain ⟨hCap, hEmLe, hPosEq, hmAct⟩ := stepBufState_active_elim hNe hm
        have hPosNat : posBv.toNat = emitted.length := by
          rw [hPosEq, bv64_ofNat_toNat_st (step_lt_pow64_of_le_cap hEmLe hCap)]
        have hFit : emitted.length + decNatLen vBv.toNat ≤ capBv.toNat :=
          hDlNat ▸ step_add_le_of_not_sub_lt (by assumption) (by assumption) hPosNat
        have hFitLt : emitted.length + decNatLen vBv.toNat < 2 ^ 64 :=
          step_lt_pow64_of_le_cap hFit hCap
        have hEndEq : posBv + BitVec.ofNat 64 (decNatLen vBv.toNat) =
            BitVec.ofNat 64 (emitted.length + decNatLen vBv.toNat) := by
          apply BitVec.eq_of_toNat_eq
          rw [bv64_add_toNat_st (by rw [hPosNat, hDlNat]; exact hFitLt), hPosNat, hDlNat,
            bv64_ofNat_toNat_st hFitLt]
        have hv0 : vBv = 0 := by assumption
        have hv0Nat : vBv.toNat = 0 := by rw [hv0]; rfl
        have hdl1 : decNatLen vBv.toNat = 1 := by rw [hv0Nat]; rfl
        have hFit1 : emitted.length + 1 ≤ capBv.toNat := hdl1 ▸ hFit
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i bs hbs pk hpk _ hm'
            have h0 := nat_sub_add_succ_eq (k := 0) (em := emitted.length) hFit1
            rw [Nat.add_zero] at h0
            have hStepFit : emitted.length + (capBv.toNat - (emitted.length + 1)) + 1 ≤ 2 ^ 64 := by
              rw [Nat.add_assoc, ← h0, Nat.add_sub_of_le hEmLe]
              exact Nat.le_of_lt (step_lt_pow64_of_le_cap (Nat.le_refl _) hCap)
            have hStep := bytes_store_front_step (rem := capBv.toNat - (emitted.length + 1))
              (b := UInt8.ofNat 48) (bs.1.trans h0) hStepFit hpk (by decide) hm'
            have hLenEq : (emitted ++ [UInt8.ofNat 48]).length = emitted.length + 1 := by simp
            rw [hEndEq, hv0Nat, decNatBytes_zero, show decNatLen 0 = 1 from rfl, ← hLenEq]
            refine stepBufState_active_intro hCap (hLenEq ▸ hFit1) ?_
            rw [hLenEq]; exact hStep
    · ftactic =>
        have hNe : posBv ≠ stepOvf := by assumption
        obtain ⟨hCap, hEmLe, hPosEq, hmAct⟩ := stepBufState_active_elim hNe hm
        have hPosNat : posBv.toNat = emitted.length := by
          rw [hPosEq, bv64_ofNat_toNat_st (step_lt_pow64_of_le_cap hEmLe hCap)]
        have hFit : emitted.length + decNatLen vBv.toNat ≤ capBv.toNat :=
          hDlNat ▸ step_add_le_of_not_sub_lt (by assumption) (by assumption) hPosNat
        have hFitLt : emitted.length + decNatLen vBv.toNat < 2 ^ 64 :=
          step_lt_pow64_of_le_cap hFit hCap
        have hEndEq : posBv + BitVec.ofNat 64 (decNatLen vBv.toNat) =
            BitVec.ofNat 64 (emitted.length + decNatLen vBv.toNat) := by
          apply BitVec.eq_of_toNat_eq
          rw [bv64_add_toNat_st (by rw [hPosNat, hDlNat]; exact hFitLt), hPosNat, hDlNat,
            bv64_ofNat_toNat_st hFitLt]
        have hvNe0 : vBv ≠ 0 := by assumption
        have hvPos : 0 < vBv.toNat :=
          Nat.pos_of_ne_zero fun h0 => hvNe0 (BitVec.eq_of_toNat_eq h0)
        obtain ⟨hPowLo, hPowHi⟩ := hDlPow hvPos
        have hTailSplit : (region (bufPtr + BitVec.ofNat 64 emitted.length)
            (decNatLen vBv.toNat) ⋆
            region (bufPtr + BitVec.ofNat 64 (emitted.length + decNatLen vBv.toNat))
              (capBv.toNat - (emitted.length + decNatLen vBv.toNat)) ⋆
            (bytes bufPtr emitted ⋆ R)) m := by
          have hRegEq : region (bufPtr + BitVec.ofNat 64 emitted.length)
              (capBv.toNat - emitted.length) =
              (region (bufPtr + BitVec.ofNat 64 emitted.length) (decNatLen vBv.toNat) ⋆
               region (bufPtr + BitVec.ofNat 64 (emitted.length + decNatLen vBv.toNat))
                 (capBv.toNat - (emitted.length + decNatLen vBv.toNat))) := by
            have hSumEq := nat_add_sub_add_eq hFit
            have hSplitFit : decNatLen vBv.toNat +
                (capBv.toNat - (emitted.length + decNatLen vBv.toNat)) ≤ 2 ^ 64 := by
              rw [hSumEq]
              exact Nat.le_of_lt
                (step_lt_pow64_of_le_cap (Nat.sub_le capBv.toNat emitted.length) hCap)
            have hs := region_split (a := bufPtr + BitVec.ofNat 64 emitted.length)
              (n1 := decNatLen vBv.toNat)
              (n2 := capBv.toNat - (emitted.length + decNatLen vBv.toNat)) hSplitFit
            rw [ptr_add_ofNat_assoc, hSumEq] at hs
            exact hs
          rw [hRegEq] at hmAct
          fperm hmAct
        let Rtail : Mem 64 → Prop :=
          region (bufPtr + BitVec.ofNat 64 (emitted.length + decNatLen vBv.toNat))
            (capBv.toNat - (emitted.length + decNatLen vBv.toNat)) ⋆
          (bytes bufPtr emitted ⋆ R)
        floop_inv
          (inv := fun (v, cur, ()) ml =>
            ∃ rem : Nat, rem ≤ decNatLen vBv.toNat ∧
              cur = BitVec.ofNat 64 (emitted.length + rem) ∧
              v.toNat = vBv.toNat / 10 ^ (decNatLen vBv.toNat - rem) ∧
              (region (bufPtr + BitVec.ofNat 64 emitted.length) rem ⋆
                bytes (bufPtr + BitVec.ofNat 64 (emitted.length + rem))
                  (decFixedBytes (decNatLen vBv.toNat - rem) vBv.toNat) ⋆ Rtail) ml)
          (μ := fun (_, cur, ()) => cur.toNat)
        · fjump
          refine ⟨decNatLen vBv.toNat, Nat.le_refl _, hEndEq, by simp, ?_⟩
          simp only [Nat.sub_self, decFixedBytes]
          have hnil : bytes (bufPtr + BitVec.ofNat 64 (emitted.length + decNatLen vBv.toNat))
              [] = emp := by
            rw [← byteArr_eq_bytes _ [] (by decide), byteArr_nil]
          rw [hnil]; fperm hTailSplit
        · rename_i ml ih rem hRemLe hCurEq hvEq hmL
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hvPosL : 0 < v.toNat := by assumption
                have hRemPos : 0 < rem := Nat.pos_of_ne_zero fun hrz => by
                  rw [hrz, Nat.sub_zero, div_pow10_eq_zero_of_lt hPowHi] at hvEq
                  exact Nat.ne_of_gt hvPosL hvEq
                obtain ⟨hDiv10, hRem10⟩ := bv64_div_rem_toNat v 10 (by decide)
                have hDiv10' : (v / (10 : BitVec 64)).toNat = v.toNat / 10 := hDiv10
                have hCurLt : emitted.length + rem < 2 ^ 64 :=
                  Nat.lt_of_le_of_lt (Nat.add_le_add_left hRemLe emitted.length) hFitLt
                have hCurNat : cur.toNat = emitted.length + rem := by
                  rw [hCurEq, bv64_ofNat_toNat_st hCurLt]
                have hCur1Ge : (1 : BitVec 64).toNat ≤ cur.toNat := by
                  rw [hCurNat]
                  exact Nat.le_trans hRemPos (Nat.le_add_left rem emitted.length)
                have hCur1Nat : (cur - (1 : BitVec 64)).toNat = emitted.length + (rem - 1) := by
                  rw [bv64_sub_toNat_st hCur1Ge, hCurNat]
                  exact Nat.add_sub_assoc hRemPos emitted.length
                have hCur1 : cur - (1 : BitVec 64) =
                    BitVec.ofNat 64 (emitted.length + (rem - 1)) := by
                  apply BitVec.eq_of_toNat_eq
                  rw [hCur1Nat, bv64_ofNat_toNat_st
                    (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.sub_le rem 1) _) hCurLt)]
                have hRegPos : region (bufPtr + BitVec.ofNat 64 emitted.length) rem =
                    region (bufPtr + BitVec.ofNat 64 emitted.length) ((rem - 1) + 1) := by
                  rw [Nat.sub_add_cancel hRemPos]
                rw [hRegPos] at hmL
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      change (cur - (1 : BitVec 64)).toNat < cur.toNat
                      rw [hCur1Nat, hCurNat]
                      exact Nat.add_lt_add_left (Nat.sub_lt hRemPos Nat.zero_lt_one) _
                  · ftactic =>
                      rename_i bs hbs pk hpk _ hm'
                      have hSub1 : decNatLen vBv.toNat - (rem - 1) =
                          (decNatLen vBv.toNat - rem) + 1 :=
                        nat_sub_pred_eq hRemPos hRemLe
                      refine ⟨rem - 1, Nat.le_trans (Nat.sub_le rem 1) hRemLe, hCur1, ?_, ?_⟩
                      · rw [hDiv10', hvEq, hSub1, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
                      · rw [hSub1, decFixedBytes_succ_left]
                        have hOffEq : (cur - 1#64).toNat - emitted.length = rem - 1 := by
                          change (cur - (1 : BitVec 64)).toNat - emitted.length = rem - 1
                          rw [hCur1Nat, Nat.add_sub_cancel_left]
                        rw [hOffEq] at hpk
                        have hB : UInt8.ofNat (BitVec.setWidth 8
                            (48#64 + (v - v / 10#64 * 10#64))).toNat =
                            UInt8.ofNat (48 +
                              (vBv.toNat / 10 ^ (decNatLen vBv.toNat - rem)) % 10) := by
                          have h48 : (48#64 : BitVec 64).toNat = 48 := rfl
                          have hModLt : v.toNat % 10 < 10 := Nat.mod_lt _ (by decide)
                          have h48Mod : 48 + v.toNat % 10 < 2 ^ 8 :=
                            Nat.lt_trans (Nat.add_lt_add_left hModLt 48) (by decide)
                          rw [BitVec.toNat_setWidth,
                            bv64_add_toNat_st (by
                              rw [h48, hRem10]; exact Nat.lt_trans h48Mod (by decide)),
                            h48, hRem10, Nat.mod_eq_of_lt h48Mod, hvEq]
                        have hBackFit : rem - 1 + 1 +
                            (decFixedBytes (decNatLen vBv.toNat - rem) vBv.toNat).length ≤
                            2 ^ 64 := by
                          rw [decFixedBytes_length, Nat.sub_add_cancel hRemPos,
                            Nat.add_sub_of_le hRemLe]
                          exact Nat.le_trans hDlLe20 (by decide)
                        have hStep := bytes_store_back_step (rem := rem - 1)
                          (a := bufPtr + BitVec.ofNat 64 emitted.length)
                          (suf := decFixedBytes (decNatLen vBv.toNat - rem) vBv.toNat)
                          bs.1 hBackFit hpk hB
                          (by rw [ptr_add_ofNat_assoc, Nat.sub_add_cancel hRemPos]; exact hm')
                        rw [ptr_add_ofNat_assoc] at hStep
                        exact hStep
            · ftactic =>
                have hv0 : v.toNat = 0 :=
                  Nat.eq_zero_of_le_zero (Nat.le_of_not_lt (by assumption))
                have hRem0 : rem = 0 := Classical.byContradiction fun hne => by
                  have hPowLe : 10 ^ (decNatLen vBv.toNat - rem) ≤
                      10 ^ (decNatLen vBv.toNat - 1) :=
                    Nat.pow_le_pow_right (by decide)
                      (Nat.sub_le_sub_left (Nat.pos_of_ne_zero hne) _)
                  have hPos := div_pow10_pos_of_le (Nat.le_trans hPowLe hPowLo)
                  exact Nat.ne_of_gt hPos (hvEq.symm.trans hv0)
                rw [hRem0, Nat.add_zero, Nat.sub_zero, region_zero] at hmL
                have hm1 : (bytes bufPtr emitted ⋆
                    bytes (bufPtr + BitVec.ofNat 64 emitted.length)
                      (decNatBytes vBv.toNat) ⋆
                    (region (bufPtr + BitVec.ofNat 64
                        (emitted.length + decNatLen vBv.toNat))
                      (capBv.toNat - (emitted.length + decNatLen vBv.toNat)) ⋆ R)) ml := by
                  dsimp only [Rtail] at hmL
                  unfold decNatBytes
                  fperm hmL
                have hAppFit : emitted.length + (decNatBytes vBv.toNat).length ≤ 2 ^ 64 := by
                  rw [decNatBytes_length]; exact Nat.le_of_lt hFitLt
                have hm2 := bytes_append_frame hAppFit hm1
                have hLenEq : (emitted ++ decNatBytes vBv.toNat).length =
                    emitted.length + decNatLen vBv.toNat := by
                  rw [List.length_append, decNatBytes_length]
                rw [hEndEq, ← hLenEq]
                refine stepBufState_active_intro hCap (hLenEq ▸ hFit) ?_
                rw [hLenEq]; fperm hm2

#assert_std3 brep_step_put_u64_wp

/-- 5. `brep_step_put_u64_zpad6_wp`. -/
public theorem brep_step_put_u64_zpad6_wp (Γ : Env) :
    ∀ xs m Q X, brepStepPutU64Zpad6Spec xs m Q X →
      Func.wp Γ brep_step_put_u64_zpad6.body xs m Q X := by
  dsimp [brep_step_put_u64_zpad6]
  rintro ⟨bufPtr, capBv, posBv, vBv, ⟨⟩⟩ m Q X ⟨emitted, R, hm, hQ⟩
  dsimp only [Func.wp, brep_step_put_u64_zpad6_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hEq : posBv = stepOvf := by assumption
        subst hEq
        exact stepBufState_ovf_append hm
    · ftactic =>
        have hgt : capBv.toNat < 6 := by assumption
        refine stepBufState_to_ovf ?_ hm
        rw [List.length_append, decFixedBytes_length]
        exact Nat.lt_of_lt_of_le hgt (Nat.le_add_left _ _)
    · ftactic =>
        have hNe : posBv ≠ stepOvf := by assumption
        obtain ⟨hCap, hEmLe, hPosEq, _⟩ := stepBufState_active_elim hNe hm
        have hPosNat : posBv.toNat = emitted.length := by
          rw [hPosEq, bv64_ofNat_toNat_st (step_lt_pow64_of_le_cap hEmLe hCap)]
        refine stepBufState_to_ovf ?_ hm
        rw [List.length_append, decFixedBytes_length]
        exact step_add_gt_of_sub_lt (len := 6#64) (by assumption) (by assumption) hPosNat
    · ftactic =>
        have hNe : posBv ≠ stepOvf := by assumption
        obtain ⟨hCap, hEmLe, hPosEq, hmAct⟩ := stepBufState_active_elim hNe hm
        have hPosNat : posBv.toNat = emitted.length := by
          rw [hPosEq, bv64_ofNat_toNat_st (step_lt_pow64_of_le_cap hEmLe hCap)]
        have hFit : emitted.length + 6 ≤ capBv.toNat :=
          step_add_le_of_not_sub_lt (len := 6#64) (by assumption) (by assumption) hPosNat
        have hFitLt : emitted.length + 6 < 2 ^ 64 := step_lt_pow64_of_le_cap hFit hCap
        have hEndEq : posBv + (6 : BitVec 64) = BitVec.ofNat 64 (emitted.length + 6) := by
          apply BitVec.eq_of_toNat_eq
          rw [bv64_add_toNat_st (hPosNat ▸ hFitLt), hPosNat,
            show (6 : BitVec 64).toNat = 6 from rfl, bv64_ofNat_toNat_st hFitLt]
        have hTailSplit : (region (bufPtr + BitVec.ofNat 64 emitted.length) 6 ⋆
            region (bufPtr + BitVec.ofNat 64 (emitted.length + 6))
              (capBv.toNat - (emitted.length + 6)) ⋆
            (bytes bufPtr emitted ⋆ R)) m := by
          have hRegEq : region (bufPtr + BitVec.ofNat 64 emitted.length)
              (capBv.toNat - emitted.length) =
              (region (bufPtr + BitVec.ofNat 64 emitted.length) 6 ⋆
               region (bufPtr + BitVec.ofNat 64 (emitted.length + 6))
                 (capBv.toNat - (emitted.length + 6))) := by
            have hSumEq := nat_add_sub_add_eq hFit
            have hSplitFit : 6 + (capBv.toNat - (emitted.length + 6)) ≤ 2 ^ 64 := by
              rw [hSumEq]
              exact Nat.le_of_lt
                (step_lt_pow64_of_le_cap (Nat.sub_le capBv.toNat emitted.length) hCap)
            have hs := region_split (a := bufPtr + BitVec.ofNat 64 emitted.length)
              (n1 := 6) (n2 := capBv.toNat - (emitted.length + 6)) hSplitFit
            rw [ptr_add_ofNat_assoc, hSumEq] at hs
            exact hs
          rw [hRegEq] at hmAct
          fperm hmAct
        let Rtail : Mem 64 → Prop :=
          region (bufPtr + BitVec.ofNat 64 (emitted.length + 6))
            (capBv.toNat - (emitted.length + 6)) ⋆
          (bytes bufPtr emitted ⋆ R)
        floop_inv
          (inv := fun (v, cur, k, ()) ml =>
            k.toNat ≤ 6 ∧
            cur = BitVec.ofNat 64 (emitted.length + (6 - k.toNat)) ∧
            v.toNat = vBv.toNat / 10 ^ k.toNat ∧
            (region (bufPtr + BitVec.ofNat 64 emitted.length) (6 - k.toNat) ⋆
              bytes (bufPtr + BitVec.ofNat 64 (emitted.length + (6 - k.toNat)))
                (decFixedBytes k.toNat vBv.toNat) ⋆ Rtail) ml)
          (μ := fun (_, _, k, ()) => 6 - k.toNat)
        · fjump
          refine ⟨Nat.zero_le _, by simpa using hEndEq, by simp, ?_⟩
          have h0 : (0 : BitVec 64).toNat = 0 := rfl
          rw [h0, Nat.sub_zero]
          have hnil : bytes (bufPtr + BitVec.ofNat 64 (emitted.length + 6)) [] = emp := by
            rw [← byteArr_eq_bytes _ [] (by decide), byteArr_nil]
          simp only [decFixedBytes, hnil]
          fperm hTailSplit
        · rename_i ml ih hkLe hCurEq hvEq hmL
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hkLt : k.toNat < 6 := by assumption
                have hk1 : (k + 1).toNat = k.toNat + 1 :=
                  bv64_add_toNat_st (Nat.lt_trans (Nat.add_lt_add_right hkLt 1) (by decide))
                change 6 - (k + 1).toNat < 6 - k.toNat
                rw [hk1]
                exact Nat.sub_lt_sub_left hkLt (Nat.lt_succ_self _)
            · ftactic =>
                rename_i bs hbs pk hpk _ hm'
                have hkLt : k.toNat < 6 := by assumption
                obtain ⟨hDiv10, hRem10⟩ := bv64_div_rem_toNat v 10 (by decide)
                have hDiv10' : (v / (10 : BitVec 64)).toNat = v.toNat / 10 := hDiv10
                have hRemPos : 0 < 6 - k.toNat := Nat.sub_pos_of_lt hkLt
                have hSubStep : 6 - (k.toNat + 1) + 1 = 6 - k.toNat := by
                  rw [← Nat.sub_sub, Nat.sub_add_cancel hRemPos]
                have hCurLt : emitted.length + (6 - k.toNat) < 2 ^ 64 :=
                  Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.sub_le 6 k.toNat) _) hFitLt
                have hCurNat : cur.toNat = emitted.length + (6 - k.toNat) := by
                  rw [hCurEq, bv64_ofNat_toNat_st hCurLt]
                have hCur1Ge : (1 : BitVec 64).toNat ≤ cur.toNat := by
                  rw [hCurNat]
                  exact Nat.le_trans hRemPos (Nat.le_add_left _ _)
                have hCur1Nat : (cur - 1).toNat = emitted.length + (6 - (k.toNat + 1)) := by
                  rw [bv64_sub_toNat_st hCur1Ge, hCurNat]
                  change emitted.length + (6 - k.toNat) - 1 =
                    emitted.length + (6 - (k.toNat + 1))
                  rw [Nat.add_sub_assoc hRemPos, Nat.sub_sub]
                have hCur1 : cur - 1 = BitVec.ofNat 64 (emitted.length + (6 - (k.toNat + 1))) := by
                  apply BitVec.eq_of_toNat_eq
                  rw [hCur1Nat, bv64_ofNat_toNat_st
                    (Nat.lt_of_le_of_lt
                      (Nat.add_le_add_left (Nat.sub_le 6 (k.toNat + 1)) _) hFitLt)]
                have hk1 : (k + 1).toNat = k.toNat + 1 :=
                  bv64_add_toNat_st (Nat.lt_trans (Nat.add_lt_add_right hkLt 1) (by decide))
                refine ⟨hk1 ▸ Nat.succ_le_of_lt hkLt, by rw [hk1]; exact hCur1, ?_, ?_⟩
                · rw [hk1, hDiv10', hvEq, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
                · rw [hk1, decFixedBytes_succ_left]
                  have hOffEq : (cur - 1#64).toNat - emitted.length = 6 - (k.toNat + 1) := by
                    change (cur - 1).toNat - emitted.length = 6 - (k.toNat + 1)
                    rw [hCur1Nat, Nat.add_sub_cancel_left]
                  rw [hOffEq] at hpk
                  have hB : UInt8.ofNat (BitVec.setWidth 8
                      (48#64 + (v - v / 10#64 * 10#64))).toNat =
                      UInt8.ofNat (48 + (vBv.toNat / 10 ^ k.toNat) % 10) := by
                    have h48 : (48#64 : BitVec 64).toNat = 48 := rfl
                    have hModLt : v.toNat % 10 < 10 := Nat.mod_lt _ (by decide)
                    have h48Mod : 48 + v.toNat % 10 < 2 ^ 8 :=
                      Nat.lt_trans (Nat.add_lt_add_left hModLt 48) (by decide)
                    rw [BitVec.toNat_setWidth,
                      bv64_add_toNat_st (by
                        rw [h48, hRem10]; exact Nat.lt_trans h48Mod (by decide)),
                      h48, hRem10, Nat.mod_eq_of_lt h48Mod, hvEq]
                  have hBackFit : 6 - (k.toNat + 1) + 1 +
                      (decFixedBytes k.toNat vBv.toNat).length ≤ 2 ^ 64 := by
                    rw [decFixedBytes_length, hSubStep, Nat.sub_add_cancel hkLe]; decide
                  have hStep := bytes_store_back_step (rem := 6 - (k.toNat + 1))
                    (a := bufPtr + BitVec.ofNat 64 emitted.length)
                    (suf := decFixedBytes k.toNat vBv.toNat)
                    (bs.1.trans hSubStep.symm) hBackFit hpk hB
                    (by rw [ptr_add_ofNat_assoc, hSubStep]; exact hm')
                  rw [ptr_add_ofNat_assoc] at hStep
                  exact hStep
            · ftactic =>
                have hk6 : k.toNat = 6 :=
                  Nat.le_antisymm hkLe (Nat.le_of_not_lt (by assumption))
                rw [hk6, Nat.sub_self, Nat.add_zero, region_zero] at hmL
                have hm1 : (bytes bufPtr emitted ⋆
                    bytes (bufPtr + BitVec.ofNat 64 emitted.length)
                      (decFixedBytes 6 vBv.toNat) ⋆
                    (region (bufPtr + BitVec.ofNat 64 (emitted.length + 6))
                      (capBv.toNat - (emitted.length + 6)) ⋆ R)) ml := by
                  dsimp only [Rtail] at hmL; fperm hmL
                have hAppFit : emitted.length + (decFixedBytes 6 vBv.toNat).length ≤ 2 ^ 64 := by
                  rw [decFixedBytes_length]; exact Nat.le_of_lt hFitLt
                have hm2 := bytes_append_frame hAppFit hm1
                have hLenEq : (emitted ++ decFixedBytes 6 vBv.toNat).length =
                    emitted.length + 6 := by
                  rw [List.length_append, decFixedBytes_length]
                rw [hEndEq, ← hLenEq]
                refine stepBufState_active_intro hCap (hLenEq ▸ hFit) ?_
                rw [hLenEq]; fperm hm2

#assert_std3 brep_step_put_u64_zpad6_wp

/-- 6. `brep_step_put_u64_fixed6_wp`. -/
public theorem brep_step_put_u64_fixed6_wp (Γ : Env)
    (hChunk : Γ.Has "brep_step_put_chunk" brepStepPutChunkSpec)
    (hU64 : Γ.Has "brep_step_put_u64" brepStepPutU64Spec)
    (hZpad : Γ.Has "brep_step_put_u64_zpad6" brepStepPutU64Zpad6Spec) :
    ∀ xs m Q X, brepStepPutU64Fixed6Spec xs m Q X →
      Func.wp Γ brep_step_put_u64_fixed6.body xs m Q X := by
  dsimp [brep_step_put_u64_fixed6]
  rintro ⟨bufPtr, capBv, posBv, magBv, ⟨⟩⟩ m Q X ⟨emitted, R, hm, hQ⟩
  dsimp only [Func.wp, brep_step_put_u64_fixed6_body]
  obtain ⟨hWhole, hFrac⟩ := bv64_div_rem_toNat magBv 1000000 (by decide)
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_put_u64 hU64 hm; intro pos1 m1 hm1
      apply wp_call_put_chunk hChunk hm1; intro pos2 m2 hm2
      apply wp_call_put_u64_zpad6 hZpad hm2; intro pos3 m3 hm3
      apply hQ pos3 m3
      dsimp only [Arg.val] at hm3
      have hWhole' : (magBv / (1000000 : BitVec 64)).toNat = magBv.toNat / 1000000 := hWhole
      have hFrac' : (magBv - magBv / (1000000 : BitVec 64) * (1000000 : BitVec 64)).toNat =
          magBv.toNat % 1000000 := hFrac
      rw [hWhole', hFrac', show (46 : BitVec 64).toNat = 46 from rfl,
        show (1 : BitVec 64).toNat = 1 from rfl, chunk_dot_eq] at hm3
      unfold fixed6U64Bytes
      simpa only [List.append_assoc] using hm3

#assert_std3 brep_step_put_u64_fixed6_wp

/-- 7. `brep_step_put_fixed6_wp`. -/
public theorem brep_step_put_fixed6_wp (Γ : Env)
    (hChunk : Γ.Has "brep_step_put_chunk" brepStepPutChunkSpec)
    (hU64Fix : Γ.Has "brep_step_put_u64_fixed6" brepStepPutU64Fixed6Spec) :
    ∀ xs m Q X, brepStepPutFixed6Spec xs m Q X →
      Func.wp Γ brep_step_put_fixed6.body xs m Q X := by
  dsimp [brep_step_put_fixed6]
  rintro ⟨bufPtr, capBv, posBv, vBv, ⟨⟩⟩ m Q X ⟨emitted, R, hm, hQ⟩
  dsimp only [Func.wp, brep_step_put_fixed6_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hNeg : vBv.toInt < 0 := by
          have hc : BitVec.slt vBv 0 = true := by assumption
          exact (BitVec.slt_iff_toInt_lt).mp hc
        apply wp_call_put_chunk hChunk hm; intro pos1 m1 hm1
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_put_u64_fixed6 hU64Fix hm1; intro pos2 m2 hm2
            apply hQ pos2 m2
            dsimp only [Arg.val] at hm2
            have hNegMag : ((0 : BitVec 64) - vBv).toNat = vBv.toInt.natAbs :=
              bv64_neg_toNat_eq_natAbs hNeg
            rw [hNegMag, show (45 : BitVec 64).toNat = 45 from rfl,
              show (1 : BitVec 64).toNat = 1 from rfl, chunk_minus_eq] at hm2
            unfold fixed6I64Bytes
            rw [ite_eq_left hNeg]
            simpa only [List.append_assoc] using hm2
    · ftactic =>
        have hNn : ¬ vBv.toInt < 0 := by
          have hc : BitVec.slt vBv 0 = false := by assumption
          intro hlt
          have ht : BitVec.slt vBv 0 = true := (BitVec.slt_iff_toInt_lt).mpr hlt
          rw [ht] at hc; cases hc
        apply wp_call_put_u64_fixed6 hU64Fix hm; intro pos1 m1 hm1
        apply hQ pos1 m1
        dsimp only [Arg.val] at hm1
        rw [bv64_nonneg_toNat_eq_natAbs hNn] at hm1
        unfold fixed6I64Bytes
        rw [ite_eq_right hNn]
        exact hm1

#assert_std3 brep_step_put_fixed6_wp

/-- 8. `brep_step_put_ref_wp`. -/
public theorem brep_step_put_ref_wp (Γ : Env)
    (hChunk : Γ.Has "brep_step_put_chunk" brepStepPutChunkSpec)
    (hU64 : Γ.Has "brep_step_put_u64" brepStepPutU64Spec) :
    ∀ xs m Q X, brepStepPutRefSpec xs m Q X →
      Func.wp Γ brep_step_put_ref.body xs m Q X := by
  dsimp [brep_step_put_ref]
  rintro ⟨bufPtr, capBv, posBv, idBv, ⟨⟩⟩ m Q X ⟨emitted, R, hm, hQ⟩
  dsimp only [Func.wp, brep_step_put_ref_body]
  apply wp_call_put_chunk hChunk hm; intro pos1 m1 hm1
  apply wp_call_put_u64 hU64 hm1; intro pos2 m2 hm2
  apply hQ pos2 m2
  dsimp only [Arg.val] at hm2
  rw [show (35 : BitVec 64).toNat = 35 from rfl,
    show (1 : BitVec 64).toNat = 1 from rfl, chunk_hash_eq] at hm2
  unfold stepRefBytes
  simpa only [List.append_assoc] using hm2

#assert_std3 brep_step_put_ref_wp

/-- 9. `brep_step_put_fixed6_sep_wp`. -/
public theorem brep_step_put_fixed6_sep_wp (Γ : Env)
    (hChunk : Γ.Has "brep_step_put_chunk" brepStepPutChunkSpec)
    (hFix : Γ.Has "brep_step_put_fixed6" brepStepPutFixed6Spec) :
    ∀ xs m Q X, brepStepPutFixed6SepSpec xs m Q X →
      Func.wp Γ brep_step_put_fixed6_sep.body xs m Q X := by
  dsimp [brep_step_put_fixed6_sep]
  rintro ⟨bufPtr, capBv, posBv, vBv, sepBv, ⟨⟩⟩ m Q X ⟨emitted, R, hm, hQ⟩
  dsimp only [Func.wp, brep_step_put_fixed6_sep_body]
  apply wp_call_put_chunk hChunk hm; intro pos1 m1 hm1
  apply wp_call_put_fixed6 hFix hm1; intro pos2 m2 hm2
  apply hQ pos2 m2
  dsimp only [Arg.val] at hm2
  simpa only [show (1 : BitVec 64).toNat = 1 from rfl] using hm2

#assert_std3 brep_step_put_fixed6_sep_wp

/-- 10. `brep_step_put_bool_wp`. -/
public theorem brep_step_put_bool_wp (Γ : Env)
    (hChunk : Γ.Has "brep_step_put_chunk" brepStepPutChunkSpec) :
    ∀ xs m Q X, brepStepPutBoolSpec xs m Q X →
      Func.wp Γ brep_step_put_bool.body xs m Q X := by
  dsimp [brep_step_put_bool]
  rintro ⟨bufPtr, capBv, posBv, bBv, ⟨⟩⟩ m Q X ⟨emitted, R, hm, hQ⟩
  dsimp only [Func.wp, brep_step_put_bool_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hNe : bBv.toNat ≠ 0 := by
          have hc : bBv ≠ 0 := by assumption
          intro h0; exact hc (BitVec.eq_of_toNat_eq (by simpa using h0))
        apply wp_call_put_chunk hChunk hm; intro pos1 m1 hm1
        apply hQ pos1 m1
        dsimp only [Arg.val] at hm1
        rw [show (0x00000000002E542E : BitVec 64).toNat = 0x2E542E from rfl,
          show (3 : BitVec 64).toNat = 3 from rfl, chunk_true_eq] at hm1
        unfold stepBoolBytes; rw [ite_eq_left hNe]; exact hm1
    · ftactic =>
        have hEq0 : bBv.toNat = 0 := by
          have hc : bBv = 0 := by assumption
          rw [hc]; rfl
        apply wp_call_put_chunk hChunk hm; intro pos1 m1 hm1
        apply hQ pos1 m1
        dsimp only [Arg.val] at hm1
        rw [show (0x00000000002E462E : BitVec 64).toNat = 0x2E462E from rfl,
          show (3 : BitVec 64).toNat = 3 from rfl, chunk_false_eq] at hm1
        unfold stepBoolBytes; rw [ite_eq_right (fun h => h hEq0)]; exact hm1

#assert_std3 brep_step_put_bool_wp

/-! ## 3. Tier C Root-Context, Header (AP214 Ed.3 & AP242) & Footer Emitters (`11a`–`12`) -/

private theorem wp_call_emit_bytes3 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {nm : String} {chunk : List UInt8}
    {aBuf aCap aPos : Arg Val i64} {buf cap pos : BitVec 64}
    {emitted : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has nm (fun (b, c, p, ()) m0 Q0 _ =>
      ∃ (em0 : List UInt8) (R0 : Mem 64 → Prop),
        (StepBufState b c.toNat p em0 ⋆ R0) m0 ∧
        ∀ (p' : BitVec 64) (m' : Mem 64),
          (StepBufState b c.toNat p' (em0 ++ chunk) ⋆ R0) m' → Q0 (p', ()) m'
      : Spec [i64, i64, i64] [i64]))
    (hm : (StepBufState buf cap.toNat pos emitted ⋆ R) m)
    (hBuf : aBuf.val = buf := by rfl) (hCap : aCap.val = cap := by rfl)
    (hPos : aPos.val = pos := by rfl)
    (hk : ∀ (pos' : BitVec 64) (m' : Mem 64),
      (StepBufState buf cap.toNat pos' (emitted ++ chunk) ⋆ R) m' →
      wp Γ Q X (k (pos', PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64])
      nm (aBuf, aCap, aPos, PUnit.unit) k) m := by
  refine ⟨fun (pos', _) m' =>
      (StepBufState buf cap.toNat pos' (emitted ++ chunk) ⋆ R) m', X, ?_,
    fun (pos', _) m' h' => hk pos' m' h', fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X
  dsimp only [vals]
  rw [hBuf, hCap, hPos]
  exact ⟨emitted, R, hm, fun _ _ h' => h'⟩

/-- 11a. `brep_step_emit_root_prod_wp`. -/
public theorem brep_step_emit_root_prod_wp (Γ : Env)
    (hChunk : Γ.Has "brep_step_put_chunk" brepStepPutChunkSpec)
    (hStr16 : Γ.Has "brep_step_put_str16" brepStepPutStr16Spec) :
    ∀ xs m Q X, brepStepEmitRootProdSpec xs m Q X →
      Func.wp Γ brep_step_emit_root_prod.body xs m Q X := by
  dsimp [brep_step_emit_root_prod]
  rintro ⟨bufPtr, capBv, posBv, ⟨⟩⟩ m Q X ⟨emitted, R, hm, hQ⟩
  dsimp only [Func.wp, brep_step_emit_root_prod_body]
  apply wp_call_put_str16 hStr16 hm; intro p1 m1 h1
  apply wp_call_put_str16 hStr16 h1; intro p2 m2 h2
  apply wp_call_put_str16 hStr16 h2; intro p3 m3 h3
  apply wp_call_put_str16 hStr16 h3; intro p4 m4 h4
  apply wp_call_put_str16 hStr16 h4; intro p5 m5 h5
  apply wp_call_put_str16 hStr16 h5; intro p6 m6 h6
  apply wp_call_put_str16 hStr16 h6; intro p7 m7 h7
  apply wp_call_put_str16 hStr16 h7; intro p8 m8 h8
  apply wp_call_put_str16 hStr16 h8; intro p9 m9 h9
  apply wp_call_put_str16 hStr16 h9; intro p10 m10 h10
  apply wp_call_put_str16 hStr16 h10; intro p11 m11 h11
  apply wp_call_put_str16 hStr16 h11; intro p12 m12 h12
  apply wp_call_put_str16 hStr16 h12; intro p13 m13 h13
  apply wp_call_put_str16 hStr16 h13; intro p14 m14 h14
  apply wp_call_put_str16 hStr16 h14; intro p15 m15 h15
  apply wp_call_put_str16 hStr16 h15; intro p16 m16 h16
  apply wp_call_put_chunk hChunk h16; intro p17 m17 h17
  apply hQ p17 m17
  dsimp only [Arg.val] at h17
  rw [← stepRootProdChunks_eq]
  simpa only [List.append_assoc] using h17

/-- 11b. `brep_step_emit_root_units_wp`. -/
public theorem brep_step_emit_root_units_wp (Γ : Env)
    (hChunk : Γ.Has "brep_step_put_chunk" brepStepPutChunkSpec)
    (hStr16 : Γ.Has "brep_step_put_str16" brepStepPutStr16Spec) :
    ∀ xs m Q X, brepStepEmitRootUnitsSpec xs m Q X →
      Func.wp Γ brep_step_emit_root_units.body xs m Q X := by
  dsimp [brep_step_emit_root_units]
  rintro ⟨bufPtr, capBv, posBv, ⟨⟩⟩ m Q X ⟨emitted, R, hm, hQ⟩
  dsimp only [Func.wp, brep_step_emit_root_units_body]
  apply wp_call_put_str16 hStr16 hm; intro p1 m1 h1
  apply wp_call_put_str16 hStr16 h1; intro p2 m2 h2
  apply wp_call_put_str16 hStr16 h2; intro p3 m3 h3
  apply wp_call_put_str16 hStr16 h3; intro p4 m4 h4
  apply wp_call_put_str16 hStr16 h4; intro p5 m5 h5
  apply wp_call_put_str16 hStr16 h5; intro p6 m6 h6
  apply wp_call_put_str16 hStr16 h6; intro p7 m7 h7
  apply wp_call_put_str16 hStr16 h7; intro p8 m8 h8
  apply wp_call_put_str16 hStr16 h8; intro p9 m9 h9
  apply wp_call_put_str16 hStr16 h9; intro p10 m10 h10
  apply wp_call_put_str16 hStr16 h10; intro p11 m11 h11
  apply wp_call_put_str16 hStr16 h11; intro p12 m12 h12
  apply wp_call_put_str16 hStr16 h12; intro p13 m13 h13
  apply wp_call_put_str16 hStr16 h13; intro p14 m14 h14
  apply wp_call_put_str16 hStr16 h14; intro p15 m15 h15
  apply wp_call_put_str16 hStr16 h15; intro p16 m16 h16
  apply wp_call_put_str16 hStr16 h16; intro p17 m17 h17
  apply wp_call_put_chunk hChunk h17; intro p18 m18 h18
  apply wp_call_put_chunk hChunk h18; intro p19 m19 h19
  apply hQ p19 m19
  dsimp only [Arg.val] at h19
  rw [← stepRootUnitsChunks_eq]
  simpa only [List.append_assoc] using h19

/-- 11c. `brep_step_emit_root_origin_wp`. -/
public theorem brep_step_emit_root_origin_wp (Γ : Env)
    (hChunk : Γ.Has "brep_step_put_chunk" brepStepPutChunkSpec)
    (hStr16 : Γ.Has "brep_step_put_str16" brepStepPutStr16Spec) :
    ∀ xs m Q X, brepStepEmitRootOriginSpec xs m Q X →
      Func.wp Γ brep_step_emit_root_origin.body xs m Q X := by
  dsimp [brep_step_emit_root_origin]
  rintro ⟨bufPtr, capBv, posBv, ⟨⟩⟩ m Q X ⟨emitted, R, hm, hQ⟩
  dsimp only [Func.wp, brep_step_emit_root_origin_body]
  apply wp_call_put_str16 hStr16 hm; intro p1 m1 h1
  apply wp_call_put_str16 hStr16 h1; intro p2 m2 h2
  apply wp_call_put_str16 hStr16 h2; intro p3 m3 h3
  apply wp_call_put_str16 hStr16 h3; intro p4 m4 h4
  apply wp_call_put_str16 hStr16 h4; intro p5 m5 h5
  apply wp_call_put_str16 hStr16 h5; intro p6 m6 h6
  apply wp_call_put_str16 hStr16 h6; intro p7 m7 h7
  apply wp_call_put_str16 hStr16 h7; intro p8 m8 h8
  apply wp_call_put_str16 hStr16 h8; intro p9 m9 h9
  apply wp_call_put_str16 hStr16 h9; intro p10 m10 h10
  apply wp_call_put_str16 hStr16 h10; intro p11 m11 h11
  apply wp_call_put_str16 hStr16 h11; intro p12 m12 h12
  apply wp_call_put_str16 hStr16 h12; intro p13 m13 h13
  apply wp_call_put_str16 hStr16 h13; intro p14 m14 h14
  apply wp_call_put_str16 hStr16 h14; intro p15 m15 h15
  apply wp_call_put_str16 hStr16 h15; intro p16 m16 h16
  apply wp_call_put_str16 hStr16 h16; intro p17 m17 h17
  apply wp_call_put_str16 hStr16 h17; intro p18 m18 h18
  apply wp_call_put_str16 hStr16 h18; intro p19 m19 h19
  apply wp_call_put_chunk hChunk h19; intro p20 m20 h20
  apply hQ p20 m20
  dsimp only [Arg.val] at h20
  rw [← stepRootOriginChunks_eq]
  simpa only [List.append_assoc] using h20

/-- 11. `brep_step_emit_header_wp` (AP214 Ed.3 + `#1..#17` context). -/
public theorem brep_step_emit_header_wp (Γ : Env)
    (hChunk : Γ.Has "brep_step_put_chunk" brepStepPutChunkSpec)
    (hStr16 : Γ.Has "brep_step_put_str16" brepStepPutStr16Spec)
    (hProd : Γ.Has "brep_step_emit_root_prod" brepStepEmitRootProdSpec)
    (hUnits : Γ.Has "brep_step_emit_root_units" brepStepEmitRootUnitsSpec)
    (hOrigin : Γ.Has "brep_step_emit_root_origin" brepStepEmitRootOriginSpec) :
    ∀ xs m Q X, brepStepEmitHeaderSpec xs m Q X →
      Func.wp Γ brep_step_emit_header.body xs m Q X := by
  dsimp [brep_step_emit_header]
  rintro ⟨bufPtr, capBv, posBv, ⟨⟩⟩ m Q X ⟨emitted, R, hm, hQ⟩
  dsimp only [Func.wp, brep_step_emit_header_body]
  apply wp_call_put_str16 hStr16 hm; intro p1 m1 h1
  apply wp_call_put_str16 hStr16 h1; intro p2 m2 h2
  apply wp_call_put_str16 hStr16 h2; intro p3 m3 h3
  apply wp_call_put_str16 hStr16 h3; intro p4 m4 h4
  apply wp_call_put_str16 hStr16 h4; intro p5 m5 h5
  apply wp_call_put_str16 hStr16 h5; intro p6 m6 h6
  apply wp_call_put_str16 hStr16 h6; intro p7 m7 h7
  apply wp_call_put_str16 hStr16 h7; intro p8 m8 h8
  apply wp_call_put_str16 hStr16 h8; intro p9 m9 h9
  apply wp_call_put_str16 hStr16 h9; intro p10 m10 h10
  apply wp_call_put_str16 hStr16 h10; intro p11 m11 h11
  apply wp_call_put_str16 hStr16 h11; intro p12 m12 h12
  apply wp_call_put_str16 hStr16 h12; intro p13 m13 h13
  apply wp_call_put_str16 hStr16 h13; intro p14 m14 h14
  apply wp_call_put_str16 hStr16 h14; intro p15 m15 h15
  apply wp_call_put_str16 hStr16 h15; intro p16 m16 h16
  apply wp_call_put_str16 hStr16 h16; intro p17 m17 h17
  apply wp_call_put_str16 hStr16 h17; intro p18 m18 h18
  apply wp_call_put_str16 hStr16 h18; intro p19 m19 h19
  apply wp_call_put_str16 hStr16 h19; intro p20 m20 h20
  apply wp_call_put_str16 hStr16 h20; intro p21 m21 h21
  apply wp_call_put_chunk hChunk h21; intro p22 m22 h22
  apply wp_call_put_chunk hChunk h22; intro p23 m23 h23
  have h23' : (StepBufState bufPtr capBv.toNat p23
      (emitted ++ stepHeaderAp214PrefixBytes) ⋆ R) m23 := by
    dsimp only [Arg.val] at h23
    rw [← stepHeaderAp214PrefixChunks_eq]
    simpa only [List.append_assoc] using h23
  apply wp_call_emit_bytes3 hProd h23'; intro p24 m24 h24
  apply wp_call_emit_bytes3 hUnits h24; intro p25 m25 h25
  apply wp_call_emit_bytes3 hOrigin h25; intro p26 m26 h26
  apply hQ p26 m26
  unfold stepHeaderBytes
  simpa only [List.append_assoc] using h26

/-- 11d. `brep_step_emit_header_ap242_wp` (AP242 + `#1..#17` context). -/
public theorem brep_step_emit_header_ap242_wp (Γ : Env)
    (hChunk : Γ.Has "brep_step_put_chunk" brepStepPutChunkSpec)
    (hStr16 : Γ.Has "brep_step_put_str16" brepStepPutStr16Spec)
    (hProd : Γ.Has "brep_step_emit_root_prod" brepStepEmitRootProdSpec)
    (hUnits : Γ.Has "brep_step_emit_root_units" brepStepEmitRootUnitsSpec)
    (hOrigin : Γ.Has "brep_step_emit_root_origin" brepStepEmitRootOriginSpec) :
    ∀ xs m Q X, brepStepEmitHeaderAp242Spec xs m Q X →
      Func.wp Γ brep_step_emit_header_ap242.body xs m Q X := by
  dsimp [brep_step_emit_header_ap242]
  rintro ⟨bufPtr, capBv, posBv, ⟨⟩⟩ m Q X ⟨emitted, R, hm, hQ⟩
  dsimp only [Func.wp, brep_step_emit_header_ap242_body]
  apply wp_call_put_str16 hStr16 hm; intro p1 m1 h1
  apply wp_call_put_str16 hStr16 h1; intro p2 m2 h2
  apply wp_call_put_str16 hStr16 h2; intro p3 m3 h3
  apply wp_call_put_str16 hStr16 h3; intro p4 m4 h4
  apply wp_call_put_str16 hStr16 h4; intro p5 m5 h5
  apply wp_call_put_str16 hStr16 h5; intro p6 m6 h6
  apply wp_call_put_str16 hStr16 h6; intro p7 m7 h7
  apply wp_call_put_str16 hStr16 h7; intro p8 m8 h8
  apply wp_call_put_str16 hStr16 h8; intro p9 m9 h9
  apply wp_call_put_str16 hStr16 h9; intro p10 m10 h10
  apply wp_call_put_str16 hStr16 h10; intro p11 m11 h11
  apply wp_call_put_str16 hStr16 h11; intro p12 m12 h12
  apply wp_call_put_str16 hStr16 h12; intro p13 m13 h13
  apply wp_call_put_str16 hStr16 h13; intro p14 m14 h14
  apply wp_call_put_str16 hStr16 h14; intro p15 m15 h15
  apply wp_call_put_str16 hStr16 h15; intro p16 m16 h16
  apply wp_call_put_str16 hStr16 h16; intro p17 m17 h17
  apply wp_call_put_str16 hStr16 h17; intro p18 m18 h18
  apply wp_call_put_str16 hStr16 h18; intro p19 m19 h19
  apply wp_call_put_str16 hStr16 h19; intro p20 m20 h20
  apply wp_call_put_str16 hStr16 h20; intro p21 m21 h21
  apply wp_call_put_str16 hStr16 h21; intro p22 m22 h22
  apply wp_call_put_str16 hStr16 h22; intro p23 m23 h23
  apply wp_call_put_str16 hStr16 h23; intro p24 m24 h24
  apply wp_call_put_str16 hStr16 h24; intro p25 m25 h25
  apply wp_call_put_str16 hStr16 h25; intro p26 m26 h26
  apply wp_call_put_chunk hChunk h26; intro p27 m27 h27
  have h27' : (StepBufState bufPtr capBv.toNat p27
      (emitted ++ stepHeaderAp242PrefixBytes) ⋆ R) m27 := by
    dsimp only [Arg.val] at h27
    rw [← stepHeaderAp242PrefixChunks_eq]
    simpa only [List.append_assoc] using h27
  apply wp_call_emit_bytes3 hProd h27'; intro p28 m28 h28
  apply wp_call_emit_bytes3 hUnits h28; intro p29 m29 h29
  apply wp_call_emit_bytes3 hOrigin h29; intro p30 m30 h30
  apply hQ p30 m30
  unfold stepHeaderAp242Bytes
  simpa only [List.append_assoc] using h30

#assert_std3 brep_step_emit_root_prod_wp
#assert_std3 brep_step_emit_root_units_wp
#assert_std3 brep_step_emit_root_origin_wp
#assert_std3 brep_step_emit_header_wp
#assert_std3 brep_step_emit_header_ap242_wp

/-- 12. `brep_step_emit_footer_wp`. -/
public theorem brep_step_emit_footer_wp (Γ : Env)
    (hChunk : Γ.Has "brep_step_put_chunk" brepStepPutChunkSpec)
    (hStr16 : Γ.Has "brep_step_put_str16" brepStepPutStr16Spec) :
    ∀ xs m Q X, brepStepEmitFooterSpec xs m Q X →
      Func.wp Γ brep_step_emit_footer.body xs m Q X := by
  dsimp [brep_step_emit_footer]
  rintro ⟨bufPtr, capBv, posBv, ⟨⟩⟩ m Q X ⟨emitted, R, hm, hQ⟩
  dsimp only [Func.wp, brep_step_emit_footer_body]
  apply wp_call_put_str16 hStr16 hm; intro p1 m1 h1
  apply wp_call_put_chunk hChunk h1; intro p2 m2 h2
  apply wp_call_put_chunk hChunk h2; intro p3 m3 h3
  apply hQ p3 m3
  dsimp only [Arg.val] at h3
  have hEq :
      chunkBytesLE (0x0A3B434553444E45 : BitVec 64).toNat 8 ++
      (chunkBytesLE (0x2D4F53492D444E45 : BitVec 64).toNat 8 ++
      (chunkBytesLE (0x31322D3330333031 : BitVec 64).toNat (8 : BitVec 64).toNat ++
      chunkBytesLE (0x0000000000000A3B : BitVec 64).toNat (2 : BitVec 64).toNat)) =
      stepFooterBytes := by decide
  rw [← hEq]
  simpa only [List.append_assoc] using h3

#assert_std3 brep_step_emit_footer_wp
#assert_std3 wp_call_put_chunk
#assert_std3 wp_call_put_str16
#assert_std3 wp_call_dec_len
#assert_std3 wp_call_put_u64
#assert_std3 wp_call_put_u64_zpad6
#assert_std3 wp_call_put_u64_fixed6
#assert_std3 wp_call_put_fixed6
#assert_std3 wp_call_put_ref
#assert_std3 wp_call_put_fixed6_sep
#assert_std3 wp_call_put_bool

end LeanQbe.T.Examples.BRep.Proofs
