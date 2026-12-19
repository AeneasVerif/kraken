/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsBnDiv
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude

/-!
# Mode 1 WP Proof: `lia_dvdtight_bn` (`GrindCheckers.Cutsat.ProofsBnDvdTight`)
FrameCalc WP soundness proof for Mode 1 (`LcnfC0BigNum`) `OP_DVD_TIGHT` (`dvd_le_tight_mod`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.Cutsat

open Std Std.ExtHashMap
open Int.Internal.Linear (Context)
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0 LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC

/-! ## 1. Expression Abbreviations, Direct `O(1)` Steppers, & `DivCfg` Bounds -/

private noncomputable abbrev opXor (a b : Arg Val i64) : Op Val [i64] :=
  { sig := [i64, i64], code := OpCode.xor i64, args := (a, b, ()) }
private abbrev S10 (mPtr facts acc tmp0 tmp1 tP gP remP oneP : BitVec 64)
    (ms fs as t0 t1 tXs gXs rm oneXs : List (BitVec 64)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 mPtr ms ⋆ array64 facts fs ⋆ array64 acc as ⋆ array64 tmp0 t0 ⋆ array64 tmp1 t1 ⋆
    array64 tP tXs ⋆ array64 gP gXs ⋆ array64 remP rm ⋆ array64 oneP oneXs ⋆ R
private abbrev S9 (acc oneP tP gP remP tmp0 tmp1 s2P s1P : BitVec 64)
    (as oneXs tNeg gXs rm t0 t1 s2Sl s1Sl : List (BitVec 64)) (R : Mem 64 → Prop) :
    Mem 64 → Prop :=
  array64 acc as ⋆ array64 oneP oneXs ⋆ array64 tP tNeg ⋆ array64 gP gXs ⋆
    array64 remP rm ⋆ array64 tmp0 t0 ⋆ array64 tmp1 t1 ⋆ array64 s2P s2Sl ⋆ array64 s1P s1Sl ⋆ R

private noncomputable abbrev eLd (p i : BitVec 64) (k : BitVec 64 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] := eIdx p i fun a => Expr.load i64 (.var a) k
private noncomputable abbrev eCopySlot (src dst : BitVec 64) (k : Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  eIdx dst 0#64 fun d0 => eLd src 0#64 fun s0 => Expr.store (t := i64) (.var s0) (.var d0) <|
  eIdx dst 1#64 fun d1 => eLd src 1#64 fun s1 => Expr.store (t := i64) (.var s1) (.var d1) <|
  eIdx dst 2#64 fun d2 => eIdx src 2#64 fun s2 => eLd src 1#64 fun s1' =>
  Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy" (.var d2, .var s2, .var s1', ()) fun _ => k
private noncomputable abbrev eZeroAcc (acc capBv : BitVec 64) (k : Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  eStoreAt acc (.imm 0) (.imm 0) <| Expr.let_ (opAdd (.var capBv) (.imm 1)) fun c1 =>
  eStoreAt acc (.var c1.fst) (.imm 0) k

section
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
private theorem wp_eMul_tup {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (h : wp Γ Q X (k (a * b, ())) m) : wp Γ Q X (Expr.let_ (opMul (.var a) (.var b)) k) m := h
private theorem wp_eAdd_imm_tup {a c : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (h : wp Γ Q X (k (a + c, ())) m) : wp Γ Q X (Expr.let_ (opAdd (.var a) (.imm c)) k) m := h
private theorem wp_eXor_imm_tup {a c : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (h : wp Γ Q X (k (a ^^^ c, ())) m) : wp Γ Q X (Expr.let_ (opXor (.var a) (.imm c)) k) m := h
private theorem wp_eIdx_tup {p i : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (h : wp Γ Q X (k (p + i * 8#64, ())) m) :
    wp Γ Q X (Expr.let_ (opMul (.imm i) (.imm 8)) fun p1 =>
      Expr.let_ (opAdd (.var p) (.var p1.fst)) k) m := h
private theorem wp_eIdx {p i : BitVec 64} {k : BitVec 64 → Expr Val Cont [i64]}
    (h : wp Γ Q X (k (p + i * 8#64)) m) : wp Γ Q X (eIdx p i k) m := h
private theorem wp_eSlotC_loc {facts baseBv ssBv : BitVec 64} {k : BitVec 64 → Expr Val Cont [i64]}
    (h : wp Γ Q X (k (facts + baseBv * 8#64 + 1#64 * 8#64 + ssBv * 8#64)) m) :
    wp Γ Q X (eSlotC facts baseBv ssBv k) m := h
private theorem wp_uge_jnz {a b : BitVec 64} {t e : Expr Val Cont [i64]}
    (ht : b.toNat ≤ a.toNat → wp Γ Q X t m) (hf : a.toNat < b.toNat → wp Γ Q X e m) :
    wp Γ Q X (Expr.let_ (opCmp .uge (.var a) (.var b)) fun c => Expr.jnz (.var c.fst) t e) m :=
  ⟨fun h => ht (of_decide_eq_true h), fun h => hf (Nat.lt_of_not_le (of_decide_eq_false h))⟩
private theorem wp_ugt_jnz {a b : BitVec 64} {t e : Expr Val Cont [i64]}
    (ht : b.toNat < a.toNat → wp Γ Q X t m) (hf : a.toNat ≤ b.toNat → wp Γ Q X e m) :
    wp Γ Q X (Expr.let_ (opCmp .ugt (.var a) (.var b)) fun c => Expr.jnz (.var c.fst) t e) m :=
  ⟨fun h => ht (of_decide_eq_true h), fun h => hf (Nat.le_of_not_lt (of_decide_eq_false h))⟩
private theorem wp_load_idx {p idxBv : BitVec 64} {xs : List (BitVec 64)} {idx : Nat}
    {R : Mem 64 → Prop} {k : BitVec 64 → Expr Val Cont [i64]} (hidx : idxBv.toNat = idx)
    (hlt : idx < xs.length) (hm : (array64 p xs ⋆ R) m) (hK : wp Γ Q X (k (xs.getD idx 0#64)) m) :
    wp Γ Q X (eLd p idxBv k) m :=
  wp_load_array64 (i := idx) (Common.addr_mul8 p idxBv idx hidx) hlt hm
    (getD0_eq_getElem xs idx hlt ▸ hK)
private theorem wp_ld_meta8 {b : BitVec 64} {ms : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 →
      Expr Val Cont [i64]} (hm : (array64 b ms ⋆ R) m) (hml : ms.length = 16)
    (hk : wp Γ Q X (k (ms.getD 0 0#64) (ms.getD 1 0#64) (ms.getD 2 0#64) (ms.getD 5 0#64)
      (ms.getD 6 0#64) (ms.getD 7 0#64) (ms.getD 8 0#64) (ms.getD 10 0#64)) m) :
    wp Γ Q X (eLd b 0#64 fun v0 => eLd b 1#64 fun v1 => eLd b 2#64 fun v2 => eLd b 5#64 fun v5 =>
      eLd b 6#64 fun v6 => eLd b 7#64 fun v7 => eLd b 8#64 fun v8 => eLd b 10#64 fun v10 =>
      k v0 v1 v2 v5 v6 v7 v8 v10) m :=
  have h := hml.symm
  wp_load_idx rfl (h ▸ by decide) hm <| wp_load_idx rfl (h ▸ by decide) hm <|
  wp_load_idx rfl (h ▸ by decide) hm <| wp_load_idx rfl (h ▸ by decide) hm <|
  wp_load_idx rfl (h ▸ by decide) hm <| wp_load_idx rfl (h ▸ by decide) hm <|
  wp_load_idx rfl (h ▸ by decide) hm <| wp_load_idx rfl (h ▸ by decide) hm hk
private theorem wp_load_var_idx {p idxBv : BitVec 64} {xs : List (BitVec 64)} {idx : Nat}
    {R : Mem 64 → Prop} {k : BitVec 64 → Expr Val Cont [i64]} (hidx : idxBv.toNat = idx)
    (hlt : idx < xs.length) (hm : (array64 p xs ⋆ R) m) (hK : wp Γ Q X (k (xs.getD idx 0#64)) m) :
    wp Γ Q X (Expr.let_ (opMul (.var idxBv) (.imm 8)) fun p1 =>
      Expr.let_ (opAdd (.var p) (.var p1.fst)) fun p2 => Expr.load i64 (.var p2.fst) k) m :=
  wp_load_array64 (i := idx) (Common.addr_mul8 p idxBv idx hidx) hlt hm
    (getD0_eq_getElem xs idx hlt ▸ hK)
private theorem wp_store_at {p : BitVec 64} {i v : Arg Val i64} {xs : List (BitVec 64)} {idx : Nat}
    {R : Mem 64 → Prop} {k : Expr Val Cont [i64]} (hidx : i.val.toNat = idx) (hlt : idx < xs.length)
    (hm : (array64 p xs ⋆ R) m) (hK : ∀ m', (array64 p (xs.set idx v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (eStoreAt p i v k) m :=
  wp_store_array64 (i := idx) (Common.addr_mul8 p i.val idx hidx) hlt hm hK
private theorem wp_sbn_read (hRead : Γ.Has "sbn_read" sbnReadSpec)
    {cert cwords mPtr dst maxLimbsBv : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (h : sbnReadSpec (cert, cwords, mPtr, dst, maxLimbsBv, ()) m
      (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "sbn_read"
      (.var cert, .var cwords, .var mPtr, .var dst, .var maxLimbsBv, ()) k) m :=
  wp_call_of_spec _ _ (hRead _ _ _ _ h)
end

section
variable {A B C D E F G H I J K R C1 C2 D1 D2 T : Mem 64 → Prop} {m : Mem 64}
private theorem p_swap2 (h : (A ⋆ (B ⋆ R)) m) : (B ⋆ (A ⋆ R)) m := by fperm h
private theorem p_swap2_l (h : (A ⋆ (B ⋆ R)) m) : (A ⋆ B ⋆ R) m := by fperm h
private theorem p_m10_2 (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ I ⋆ J) m) :
    (B ⋆ (A ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ I ⋆ J)) m := by fperm h
private theorem p_m10_3 (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ I ⋆ J) m) :
    (C ⋆ (A ⋆ B ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ I ⋆ J)) m := by fperm h
private theorem p_m10_5 : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ I ⋆ J) m ↔
    (F ⋆ (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ G ⋆ H ⋆ I ⋆ J)) m := ⟨fun h => by fperm h, fun h => by fperm h⟩
private theorem p_m10_6 (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ I ⋆ J) m) :
    (G ⋆ (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ H ⋆ I ⋆ J)) m := by fperm h
private theorem p_m10_7 (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ I ⋆ J) m) :
    (H ⋆ (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ I ⋆ J)) m := by fperm h
private theorem p_m10_8 : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ I ⋆ J) m ↔
    (I ⋆ (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ J)) m := ⟨fun h => by fperm h, fun h => by fperm h⟩
private theorem p_m10_rot6 : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ I ⋆ J) m ↔
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ I ⋆ F ⋆ G ⋆ H ⋆ J) m := ⟨fun h => by fperm h, fun h => by fperm h⟩
private theorem p_sbn_rd1 (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ I ⋆ (J ⋆ K)) m) :
    (J ⋆ A ⋆ F ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ G ⋆ H ⋆ I ⋆ K)) m := by fperm h
private theorem p_sbn_rd12 (h : (J ⋆ A ⋆ F ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ G ⋆ H ⋆ I ⋆ K)) m) :
    (J ⋆ A ⋆ G ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ H ⋆ I ⋆ K)) m := by fperm h
private theorem p_sbn_rd2_out (h : (J ⋆ A ⋆ G ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ H ⋆ I ⋆ K)) m) :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ I ⋆ (J ⋆ K)) m := by fperm h
private theorem p_rejoin_in (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ I ⋆ (J ⋆ K)) m) :
    (D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ I ⋆ (J ⋆ A ⋆ B ⋆ C ⋆ K)) m := by fperm h
private theorem p_rejoin_out (h : (T ⋆ (J ⋆ A ⋆ B ⋆ C ⋆ K)) m) :
    (J ⋆ A ⋆ B ⋆ C ⋆ T ⋆ K) m := by fperm h
private theorem p_mul1 : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ I ⋆ R) m ↔
    (A ⋆ B ⋆ H ⋆ F ⋆ G ⋆ (C ⋆ D ⋆ E ⋆ I ⋆ R)) m := ⟨fun h => by fperm h, fun h => by fperm h⟩
private theorem p_mul12 (h : (A ⋆ B ⋆ H ⋆ F ⋆ G ⋆ (C ⋆ D ⋆ E ⋆ I ⋆ R)) m) :
    (A ⋆ C ⋆ I ⋆ F ⋆ G ⋆ (B ⋆ D ⋆ E ⋆ H ⋆ R)) m := by fperm h
private theorem p_mul2_out (h : (A ⋆ C ⋆ I ⋆ F ⋆ G ⋆ (B ⋆ D ⋆ E ⋆ H ⋆ R)) m) :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ I ⋆ R) m := by fperm h
private theorem p_mul23 (h : (A ⋆ C ⋆ I ⋆ F ⋆ G ⋆ (B ⋆ D ⋆ E ⋆ H ⋆ R)) m) :
    (A ⋆ D ⋆ E ⋆ F ⋆ G ⋆ (B ⋆ C ⋆ H ⋆ I ⋆ R)) m := by fperm h
private theorem p_mul3_out (h : (A ⋆ D ⋆ E ⋆ F ⋆ G ⋆ (B ⋆ C ⋆ H ⋆ I ⋆ R)) m) :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ I ⋆ R) m := by fperm h
private theorem p_acc_in (h : (C ⋆ (A ⋆ (H ⋆ I ⋆ J) ⋆ D ⋆ E ⋆ F ⋆ G ⋆ K ⋆ B ⋆ R)) m) :
    (C ⋆ F ⋆ G ⋆ K ⋆ B ⋆ D ⋆ E ⋆ H ⋆ I ⋆ (A ⋆ J ⋆ R)) m := by fperm h
private theorem p_acc_out (h : (C ⋆ F ⋆ G ⋆ K ⋆ B ⋆ D ⋆ E ⋆ H ⋆ I ⋆ (A ⋆ J ⋆ R)) m) :
    (A ⋆ (H ⋆ I ⋆ J) ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ K ⋆ B ⋆ R) m := by fperm h
private theorem p_acc_out2 (h : (C ⋆ F ⋆ G ⋆ K ⋆ B ⋆ D ⋆ E ⋆ H ⋆ I ⋆ (A ⋆ J ⋆ R)) m) :
    ((H ⋆ I ⋆ J) ⋆ (A ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ K ⋆ B ⋆ R)) m := by fperm h
private theorem p_acc_v_in (h : (C ⋆ (A ⋆ (H ⋆ I ⋆ J) ⋆ D ⋆ E ⋆ F ⋆ G ⋆ K ⋆ B ⋆ R)) m) :
    (C ⋆ B ⋆ F ⋆ G ⋆ K ⋆ D ⋆ E ⋆ H ⋆ I ⋆ (A ⋆ J ⋆ R)) m := by fperm h
private theorem p_acc_v_out (h : (C ⋆ B ⋆ F ⋆ G ⋆ K ⋆ D ⋆ E ⋆ H ⋆ I ⋆ (A ⋆ J ⋆ R)) m) :
    (A ⋆ (H ⋆ I ⋆ J) ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ K ⋆ B ⋆ R) m := by fperm h
private theorem p_oc_rm (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ R) m) :
    (D ⋆ (A ⋆ B ⋆ C ⋆ E ⋆ F ⋆ R)) m := by fperm h
private theorem p_oc_cp : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ R) m ↔
    (A ⋆ B ⋆ (C ⋆ D ⋆ E ⋆ F ⋆ R)) m := ⟨fun h => by fperm h, fun h => by fperm h⟩
private theorem p_oc_cp_out (h : (B ⋆ A ⋆ (C ⋆ D ⋆ E ⋆ F ⋆ R)) m) :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ R) m := by fperm h
private theorem p_oc_sub_in (h : (A ⋆ B ⋆ (C1 ⋆ C2) ⋆ (D1 ⋆ D2) ⋆ E ⋆ F ⋆ R) m) :
    (C2 ⋆ D2 ⋆ F ⋆ (C1 ⋆ D1 ⋆ A ⋆ B ⋆ E ⋆ R)) m := by fperm h
private theorem p_oc_sub_out (h : (C2 ⋆ D2 ⋆ F ⋆ (C1 ⋆ D1 ⋆ A ⋆ B ⋆ E ⋆ R)) m) :
    ((D1 ⋆ D2) ⋆ (A ⋆ B ⋆ (C1 ⋆ C2) ⋆ E ⋆ F ⋆ R)) m := by fperm h
private theorem p_oc_add_in (h : (D ⋆ F ⋆ (A ⋆ B ⋆ C ⋆ E ⋆ R)) m) :
    (A ⋆ D ⋆ B ⋆ E ⋆ (C ⋆ F ⋆ R)) m := by fperm h
private theorem p_oc_add_out (h : (A ⋆ D ⋆ B ⋆ E ⋆ (C ⋆ F ⋆ R)) m) :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ R) m := by fperm h
end

private theorem wp_copy_slot_hdr2 {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "bn_copy" bnCopySpec) {srcP dstP : BitVec 64} {srcSl dstSl : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont [i64]}
    (hs2 : 2 ≤ srcSl.length) (hd2 : 2 ≤ dstSl.length)
    (hsnS : (srcSl.getD 1 0#64).toNat ≤ (srcSl.drop 2).length)
    (hsnD : (srcSl.getD 1 0#64).toNat ≤ (dstSl.drop 2).length)
    (hm : (array64 srcP srcSl ⋆ array64 dstP dstSl ⋆ R) m)
    (hK : ∀ m', (array64 dstP (srcSl.getD 0 0#64 :: srcSl.getD 1 0#64 ::
        ((srcSl.drop 2).take (srcSl.getD 1 0#64).toNat ++
          (dstSl.drop 2).drop (srcSl.getD 1 0#64).toNat)) ⋆ array64 srcP srcSl ⋆ R) m' →
      wp Γ Q X k m') : wp Γ Q X (eCopySlot srcP dstP k) m := by
  have hs0 : 0 < srcSl.length := Nat.lt_of_lt_of_le (by decide) hs2
  have hs1 : 1 < srcSl.length := Nat.lt_of_lt_of_le (by decide) hs2
  refine wp_eIdx (wp_load_idx rfl hs0 (sep2_1 hm) <| wp_store_array64 (i := 0)
    (addr_mul8_imm dstP 0) (Nat.lt_of_lt_of_le (by decide) hd2) (sep2_2 hm) fun m1 hm1 =>
    wp_eIdx (wp_load_idx rfl hs1 (p_swap2 hm1) <| wp_store_array64 (i := 1) (addr_mul8_imm dstP 1)
      (set_lt (Nat.lt_of_lt_of_le (by decide) hd2)) hm1 fun m2 hm2 => ?_))
  rw [list_set01_eq dstSl _ _ hd2] at hm2
  refine wp_eIdx (wp_eIdx (wp_load_idx rfl hs1 (p_swap2 hm2) ?_))
  exact bn_copy_slot_to_slot_wp (ng := srcSl.getD 0 0#64) (body := dstSl.drop 2) (srcSl := srcSl)
    (R := R) hCopy hsnD (Nat.add_comm _ 2 ▸ Nat.add_le_of_le_sub hs2 (List.length_drop ▸ hsnS))
    (p_swap2_l hm2) fun m3 hm3 => hK m3 hm3

private theorem wp_zero_acc {Γ : Env} {Q : Post [i64]} {X : XPost} {acc capBv : BitVec 64}
    {as0 : List (BitVec 64)} {cap : Nat} {R : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont [i64]}
    (hcapBv : capBv.toNat = cap) (hcapLe : cap ≤ 130) (h2c : 2 * (cap + 1) ≤ as0.length)
    (hm : (array64 acc as0 ⋆ R) m)
    (hK : ∀ a2 m', a2.length = as0.length → accBnWf a2 0 cap → accBnVal a2 0 cap = 0 →
      (array64 acc a2 ⋆ R) m' → wp Γ Q X k m') : wp Γ Q X (eZeroAcc acc capBv k) m := by
  have h0lt : 0 < as0.length := Nat.lt_of_lt_of_le (Nat.mul_pos (by decide) (Nat.succ_pos cap)) h2c
  have hc1Lt : cap + 1 < as0.length :=
    Nat.lt_of_lt_of_le (by rw [Nat.two_mul]; exact Nat.lt_add_of_pos_right (Nat.succ_pos cap)) h2c
  have hc1Eq : (capBv + 1#64).toNat = cap + 1 := hcapBv ▸ bv64_add1_toNat capBv
    (hcapBv ▸ Nat.lt_of_le_of_lt (Nat.succ_le_succ hcapLe) (by decide))
  refine wp_store_at (idx := 0) rfl h0lt hm fun m1 hm1 =>
    wp_eAdd_imm_tup (wp_store_at (idx := cap + 1) hc1Eq (set_lt hc1Lt) hm1 fun m2 hm2 => ?_)
  have ⟨hl, hwf, hv⟩ := accBn_zero_write as0 cap h2c; exact hK _ m2 hl hwf hv hm2

private theorem divCfg_2_le_ss (c : DivCfg) : 2 ≤ c.ss := c.hss.symm ▸ Nat.le_add_left 2 c.maxLimbs
private theorem divCfg_3_le_tstr (c : DivCfg) : 3 ≤ c.tstr :=
  Nat.le_trans (Nat.add_le_add_right c.hml1 2) c.hmlTstr
private theorem divCfg_tstr_lt58 (c : DivCfg) : c.tstr < 2 ^ 58 :=
  Nat.lt_of_le_of_lt c.htstrLe (by decide)
private theorem divCfg_ss_lt58 (c : DivCfg) : c.ss < 2 ^ 58 :=
  Nat.lt_of_le_of_lt c.hssLe (by decide)
private theorem divCfg_as_lt58 (c : DivCfg) : (c.nVars + 1) * c.astr < 2 ^ 58 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.add_le_add_right c.hnv 1)
    (c.hastr.symm ▸ Nat.mul_le_mul_left 2 (Nat.add_le_add_right c.hcapLe 1))) (by decide)
private theorem divCfg_2cap_le_as (c : DivCfg) : 2 * (c.cap + 1) ≤ (c.nVars + 1) * c.astr :=
  c.hastr.symm ▸ Nat.le_mul_of_pos_left c.astr (Nat.succ_pos c.nVars)
private theorem divCfg_fact_bnd (c : DivCfg) {id : Nat} (hid : id < c.maxFacts) :
    id * c.fstr + c.fstr ≤ c.maxFacts * c.fstr := mul_step_le (k := c.fstr) hid
private theorem divCfg_fact_lt40 (c : DivCfg) {id : Nat} (hid : id < c.maxFacts) :
    id * c.fstr < 2 ^ 40 :=
  Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ c.fstr) (divCfg_fact_bnd c hid)) c.hmfFstr
private theorem divCfg_slot_c_in_fstr (c : DivCfg) : 1 + c.ss + c.ss ≤ c.fstr := by
  rw [Nat.add_assoc, ← Nat.two_mul]; exact c.h2ssLe
private theorem divCfg_slot_v_in_fstr (c : DivCfg) {v : Nat} (hv : v < c.nVars) :
    1 + (2 + v) * c.ss + c.ss ≤ c.fstr := by
  rw [Nat.add_assoc, c.hfstr]
  exact Nat.add_le_add_left (mul_step_le (k := c.ss) (Nat.add_comm 2 c.nVars ▸
    Nat.add_lt_add_left hv 2)) 1
private theorem divCfg_slot_c_bnd (c : DivCfg) {id : Nat} (hid : id < c.maxFacts) :
    id * c.fstr + 1 + c.ss + c.ss ≤ c.maxFacts * c.fstr := by
  rw [Nat.add_assoc, Nat.add_assoc, ← Nat.add_assoc 1]
  exact Nat.le_trans (Nat.add_le_add_left (divCfg_slot_c_in_fstr c) _) (divCfg_fact_bnd c hid)
private theorem divCfg_slot_v_bnd (c : DivCfg) {id v : Nat} (hid : id < c.maxFacts)
    (hv : v < c.nVars) : id * c.fstr + 1 + (2 + v) * c.ss + c.ss ≤ c.maxFacts * c.fstr := by
  rw [Nat.add_assoc, Nat.add_assoc, ← Nat.add_assoc 1]
  exact Nat.le_trans (Nat.add_le_add_left (divCfg_slot_v_in_fstr c hv) _) (divCfg_fact_bnd c hid)
private theorem divCfg_slot_d_bnd (c : DivCfg) {id : Nat} (hid : id < c.maxFacts) :
    id * c.fstr + 1 + c.ss ≤ c.maxFacts * c.fstr :=
  Nat.le_trans (Nat.le_add_right _ c.ss) (divCfg_slot_c_bnd c hid)
private theorem divCfg_copy_len {srcSl dstSl : List (BitVec 64)} {n s : Nat}
    (hs : srcSl.length = s) (hd : dstSl.length = s) (h2 : 2 ≤ s) (hn : n ≤ s - 2) :
    (srcSl.getD 0 0#64 :: srcSl.getD 1 0#64 ::
      ((srcSl.drop 2).take n ++ (dstSl.drop 2).drop n)).length = s := by
  have h1 : n ≤ (srcSl.drop 2).length := by rw [List.length_drop, hs]; exact hn
  simp only [List.length_cons, List.length_append, List.length_drop, hd,
    List.length_take_of_le h1, Nat.add_sub_of_le hn]; exact Nat.sub_add_cancel h2
private theorem divCfg_disj_v_lt (c : DivCfg) {id u v : Nat} (huv : u < v) :
    id * c.fstr + 1 + (2 + u) * c.ss + c.maxLimbs + 2 ≤ id * c.fstr + 1 + (2 + v) * c.ss := by
  rw [Nat.add_assoc _ c.maxLimbs 2, ← c.hss, Nat.add_assoc (id * c.fstr + 1)]
  exact Nat.add_le_add_left (mul_step_le (k := c.ss) (Nat.add_lt_add_left huv 2)) _
private theorem divCfg_disj_div_c (c : DivCfg) (id : Nat) :
    id * c.fstr + 1 + c.maxLimbs + 2 ≤ id * c.fstr + 1 + c.ss := by
  rw [Nat.add_assoc _ c.maxLimbs 2, ← c.hss]; exact Nat.le_refl _
private theorem divCfg_disj_div_v (c : DivCfg) (id v : Nat) :
    id * c.fstr + 1 + c.maxLimbs + 2 ≤ id * c.fstr + 1 + (2 + v) * c.ss := by
  rw [Nat.add_assoc _ c.maxLimbs 2, ← c.hss]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_left c.ss (Nat.add_pos_left (by decide) v)) _
private theorem divCfg_disj_oc_v (c : DivCfg) (id v : Nat) :
    id * c.fstr + 1 + c.ss + c.maxLimbs + 2 ≤ id * c.fstr + 1 + (2 + v) * c.ss := by
  rw [Nat.add_assoc _ c.maxLimbs 2, ← c.hss, Nat.add_assoc (id * c.fstr + 1), ← Nat.two_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right c.ss (Nat.le_add_right 2 v)) _
private theorem divCfg_lt_dst_c (c : DivCfg) {id : Nat} (hid : id < c.nFacts) :
    id * c.fstr + 1 + c.ss + c.ss ≤ c.nFacts * c.fstr := by
  rw [Nat.add_assoc, Nat.add_assoc, ← Nat.add_assoc 1]
  exact Nat.le_trans (Nat.add_le_add_left (divCfg_slot_c_in_fstr c) _) (mul_step_le hid)
private theorem divCfg_lt_dst_v (c : DivCfg) {id v : Nat} (hid : id < c.nFacts) (hv : v < c.nVars) :
    id * c.fstr + 1 + (2 + v) * c.ss + c.ss ≤ c.nFacts * c.fstr := by
  rw [Nat.add_assoc, Nat.add_assoc, ← Nat.add_assoc 1]
  exact Nat.le_trans (Nat.add_le_add_left (divCfg_slot_v_in_fstr c hv) _) (mul_step_le hid)
private theorem int_neg_ofNat_not_nonneg {n : Nat} {v : Int} (hp : 0 < n)
    (heq : -Int.ofNat n = v) (h0 : 0 ≤ v) : False := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp) with ⟨k, rfl⟩
  rw [← heq] at h0; exact Int.not_le.mpr (Int.negSucc_lt_zero k) h0

private def DvdOkMeta (c : DivCfg) (ms0 ms3 ms4 fs fsE : List (BitVec 64)) : Prop :=
  ms4.length = 16 ∧ fsE.length = fs.length ∧ BnMetaSameCfg ms0 ms4 ∧
  ms4.getD 3 0#64 = ms0.getD 3 0#64 ∧ (ms4.getD 1 0#64).toNat = (ms0.getD 1 0#64).toNat + 1 ∧
  ms4.getD 10 0#64 = ms3.getD 10 0#64 ∧
  (∀ i, i < c.nFacts → decodeBnFact fsE c.nVars c.ss c.fstr i =
    decodeBnFact fs c.nVars c.ss c.fstr i) ∧
  (∀ i, i < c.nFacts + 1 → bnFactSlotsWf fsE c.nVars c.maxLimbs c.ss c.fstr i) ∧
  (∀ ctx, (∀ i, i < c.nFacts → (decodeBnFact fs c.nVars c.ss c.fstr i).holds ctx) →
    (decodeBnFact fsE c.nVars c.ss c.fstr c.nFacts).holds ctx)

private noncomputable abbrev eOcTail (c2P ocP gP remP tmp0 tmp1 gnBv maxLimbsBv : BitVec 64)
    (exitExpr : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => exitExpr) Blocks.nil) fun Jif =>
  eLd remP 1#64 fun r1 => Expr.let_ (opCmp .eq (.var r1) (.imm 0)) fun pEq =>
  Expr.jnz (.var pEq.fst) (eCopySlot c2P ocP (Expr.jump Jif.fst ()))
    (eIdx gP 2#64 fun g2 => eIdx remP 2#64 fun rm2 => eLd remP 1#64 fun r1' =>
     Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bn_sub"
       (.var g2, .var gnBv, .var rm2, .var r1', .var tmp1, ()) fun dlen =>
     eStoreAt remP (.imm 0) (.imm 0) <| eStoreAt remP (.imm 1) (.var dlen.fst) <|
     eIdx remP 2#64 fun rm2' => Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
       (.var rm2', .var tmp1, .var dlen.fst, ()) fun _ =>
     Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "sbn_add_signed"
       (.var c2P, .var remP, .var ocP, .var tmp0, .var maxLimbsBv, ()) fun okA =>
     eJnz0 okA.fst (Expr.jump Jif.fst ()))

private noncomputable abbrev ePostV (mPtr facts acc tmp0 tmp1 oneP tP gP remP
    nVarsBv nfBv maxLimbsBv ssBv fstrBv capBv bdvdBv bleBv gnBv : BitVec 64) :
    Expr Val Cont [i64] :=
  eZeroAcc acc capBv <| eSlotC facts bleBv ssBv fun c2P => eSlotC facts bdvdBv ssBv fun c1P =>
  eAccModPair acc oneP tP gP remP tmp0 tmp1 capBv c2P c1P
    (Expr.let_ (opMul (.var nfBv) (.var fstrBv)) fun dstP =>
     eStoreAt facts (.var dstP.fst) (.imm 0) <|
     Expr.let_ (opAdd (.var dstP.fst) (.imm 1)) fun d1a => eStoreAt facts (.var d1a.fst) (.imm 0) <|
     Expr.let_ (opAdd (.var dstP.fst) (.imm 2)) fun d2a => eStoreAt facts (.var d2a.fst) (.imm 0) <|
     eSlotC facts dstP.fst ssBv fun ocP => eOcTail c2P ocP gP remP tmp0 tmp1 gnBv maxLimbsBv
       (Expr.group (sig := [[i64]]) (fun Jv => Blocks.cons (fun pv =>
         Expr.let_ (opCmp .ult (.var pv.fst) (.var nVarsBv)) fun pLt => Expr.jnz (.var pLt.fst)
           (eSlotV facts bleBv ssBv pv.fst fun srcV => eSlotV facts dstP.fst ssBv pv.fst fun dstV =>
            eCopySlot srcV dstV (Expr.let_ (opAdd (.var pv.fst) (.imm 1)) fun pv1 =>
              Expr.jump Jv.fst (.var pv1.fst, ())))
           (eIdx mPtr 1#64 fun m1 => Expr.let_ (opAdd (.var nfBv) (.imm 1)) fun nf1 =>
             Expr.store (t := i64) (.var nf1.fst) (.var m1) (Expr.ret (.imm (t := i64) 1, ()))))
         Blocks.nil) fun Jv => Expr.jump Jv.fst (.imm 0, ())))

private noncomputable abbrev eAfterKind (mPtr facts acc tmp0 tmp1 oneP tP gP remP
    nVarsBv nfBv maxLimbsBv ssBv fstrBv capBv bdvdBv bleBv gnBv : BitVec 64) :
    Expr Val Cont [i64] :=
  eSlotD facts bdvdBv fun dSlot => eLd dSlot 0#64 fun d0 => eJnzNe0 d0 <|
  eLd dSlot 1#64 fun d1 => eJnz0 d1 <| eIdx dSlot 2#64 fun d2 => eLd dSlot 1#64 fun dn =>
  eIdx gP 2#64 fun g2 => Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := []) "bn_divmod"
    (.var d2, .var dn, .var g2, .var gnBv, .var tmp0, .var tmp1, ()) fun _ =>
  Expr.call (as := [i64, i64]) (bs := [i64]) "bn_trim" (.var tmp1, .var gnBv, ()) fun rRem =>
  eJnzNe0 rRem.fst <| Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
    eStoreAt oneP (.imm 0) (.imm 0) <| eStoreAt oneP (.imm 1) (.imm 1) <|
    eStoreAt oneP (.imm 2) (.imm 1) <|
    Expr.group (sig := [[i64]]) (fun Jv => Blocks.cons (fun pv =>
      Expr.let_ (opCmp .ult (.var pv.fst) (.var nVarsBv)) fun pLt => Expr.jnz (.var pLt.fst)
        (eZeroAcc acc capBv <|
         eSlotV facts bleBv ssBv pv.fst fun a2P => eSlotV facts bdvdBv ssBv pv.fst fun a1P =>
         eAccModPair acc oneP tP gP remP tmp0 tmp1 capBv a2P a1P
           (eLd remP 1#64 fun r1 => eJnzNe0 r1
             (Expr.let_ (opAdd (.var pv.fst) (.imm 1)) fun pv1 =>
               Expr.jump Jv.fst (.var pv1.fst, ()))))
        (ePostV mPtr facts acc tmp0 tmp1 oneP tP gP remP
          nVarsBv nfBv maxLimbsBv ssBv fstrBv capBv bdvdBv bleBv gnBv))
      Blocks.nil) fun Jv => Expr.jump Jv.fst (.imm 0, ())) Blocks.nil) fun Jneg =>
    eLd tP 1#64 fun tn => Expr.let_ (opCmp .ugt (.var tn) (.imm 0)) fun pGt =>
    Expr.jnz (.var pGt.fst)
      (eIdx tP 0#64 fun t0A => eLd tP 0#64 fun tv0 =>
       Expr.let_ (opXor (.var tv0) (.imm 1)) fun tv1 =>
       Expr.store (t := i64) (.var tv1.fst) (.var t0A) (Expr.jump Jneg.fst ()))
      (Expr.jump Jneg.fst ())

/-! ## 2. Stage Helpers (`acc_mod_pair`, `oc_tail`, `copy_loop`, `post_v`) -/

private theorem lia_dvdtight_bn_acc_mod_pair {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hMulAcc : Γ.Has "sbn_mul_acc" sbnMulAccSpec)
    (hFinMod : Γ.Has "sbn_finish_mod" sbnFinishModSpec) (c : DivCfg)
    {acc oneP tP gP remP tmp0 tmp1 capBv s2P s1P : BitVec 64}
    {as0 oneXs tNeg gXs remXs t0 t1 s2Sl s1Sl : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {tVal : Int} {exitExpr : Expr Val Cont [i64]}
    (hcapBv : capBv.toNat = c.cap) (hasL : as0.length = (c.nVars + 1) * c.astr)
    (haccWf : accBnWf as0 0 c.cap) (hacc0 : accBnVal as0 0 c.cap = 0)
    (honeL : oneXs.length = c.tstr) (htL : tNeg.length = c.tstr) (hgL : gXs.length = c.tstr)
    (hremL : remXs.length = c.tstr) (ht0L : t0.length = c.tstr) (ht1L : t1.length = c.tstr)
    (hs2L : s2Sl.length = c.ss) (hs1L : s1Sl.length = c.ss)
    (honeWf : sbnSlotWf oneXs 0 c.maxLimbs) (honeV : decodeSbnAt oneXs 0 = 1)
    (htWf : sbnSlotWf tNeg 0 c.maxLimbs) (htV : decodeSbnAt tNeg 0 = -tVal)
    (hgWf : sbnSlotWf gXs 0 c.maxLimbs) (hs2Wf : sbnSlotWf s2Sl 0 c.maxLimbs)
    (hs1Wf : sbnSlotWf s1Sl 0 c.maxLimbs)
    (hm : S9 acc oneP tP gP remP tmp0 tmp1 s2P s1P as0 oneXs tNeg gXs remXs t0 t1 s2Sl s1Sl R m)
    (hFail : ∀ (as' rem' t0' t1' : List (BitVec 64)) (m' : Mem 64),
      as'.length = as0.length → rem'.length = c.tstr → t0'.length = c.tstr → t1'.length = c.tstr →
      S9 acc oneP tP gP remP tmp0 tmp1 s2P s1P as' oneXs tNeg gXs rem' t0' t1' s2Sl s1Sl R m' →
      Q (0#64, ()) m')
    (hDone : ∀ (as' rem' t0' t1' : List (BitVec 64)) (m' : Mem 64),
      as'.length = as0.length → rem'.length = c.tstr → t0'.length = c.tstr → t1'.length = c.tstr →
      sbnSlotWf rem' 0 c.maxLimbs →
      decodeSbnAt rem' 0 =
        (decodeSbnAt s2Sl 0 - tVal * decodeSbnAt s1Sl 0).emod (decodeSbnAt gXs 0) →
      S9 acc oneP tP gP remP tmp0 tmp1 s2P s1P as' oneXs tNeg gXs rem' t0' t1' s2Sl s1Sl R m' →
      wp Γ Q X exitExpr m') :
    wp Γ Q X (eAccModPair acc oneP tP gP remP tmp0 tmp1 capBv s2P s1P exitExpr) m := by
  have hasLt58 : as0.length < 2 ^ 58 := hasL.symm ▸ divCfg_as_lt58 c
  have hcapEq : capBv.toNat = 2 * c.maxLimbs + 2 := hcapBv.trans c.hcap
  have hcap2t : capBv.toNat + 2 ≤ c.tstr := hcapBv.symm ▸ c.htstr.symm ▸ Nat.le_refl _
  have htstr58 := divCfg_tstr_lt58 c; have hss58 := divCfg_ss_lt58 c
  dsimp only [eAccModPair, eJnz0]; apply wp_call_of_spec; apply hMulAcc
  dsimp only [sbnMulAccSpec, vals, Tup.map, Arg.val]
  refine ⟨as0, oneXs, s2Sl, t0, t1, c.maxLimbs, array64 tP tNeg ⋆ array64 gP gXs ⋆
      array64 remP remXs ⋆ array64 s1P s1Sl ⋆ R, c.hml1, c.hml64, hcapEq, hcapBv.symm ▸ haccWf,
    honeWf, hs2Wf, ht0L.symm ▸ hcap2t, ht1L.symm ▸ hcap2t, hasLt58, honeL.symm ▸ htstr58,
    hs2L.symm ▸ hss58, ht0L.symm ▸ htstr58, ht1L.symm ▸ htstr58, p_mul1.mp hm, ?_⟩
  intro r1 as1 t01 t11 m1 hr1 has1L ht01L ht11L hm1 hok1; clear hm
  have ht01C := ht01L.trans ht0L; have ht11C := ht11L.trans ht1L
  refine wp_eq_imm_jnz (fun _ => hFail as1 remXs t01 t11 m1 has1L hremL ht01C ht11C
    (p_mul1.mpr hm1)) fun hr1Ne => ?_
  have ⟨hacc1Wf, hacc1V⟩ := hok1 (bv64_eq1 hr1 hr1Ne)
  rw [hcapBv, hacc0, honeV, Int.one_mul, Int.zero_add] at hacc1V
  apply wp_call_of_spec; apply hMulAcc; dsimp only [sbnMulAccSpec, vals, Tup.map, Arg.val]
  refine ⟨as1, tNeg, s1Sl, t01, t11, c.maxLimbs, array64 oneP oneXs ⋆ array64 gP gXs ⋆
      array64 remP remXs ⋆ array64 s2P s2Sl ⋆ R, c.hml1, c.hml64, hcapEq, hacc1Wf, htWf, hs1Wf,
    ht01C.symm ▸ hcap2t, ht11C.symm ▸ hcap2t, has1L.symm ▸ hasLt58, htL.symm ▸ htstr58,
    hs1L.symm ▸ hss58, ht01C.symm ▸ htstr58, ht11C.symm ▸ htstr58, p_mul12 hm1, ?_⟩
  intro r2 as2 t02 t12 m2 hr2 has2L ht02L ht12L hm2 hok2; clear hm1
  have has2C := has2L.trans has1L; have ht02C := ht02L.trans ht01C; have ht12C := ht12L.trans ht11C
  refine wp_eq_imm_jnz (fun _ => hFail as2 remXs t02 t12 m2 has2C hremL ht02C ht12C
    (p_mul2_out hm2)) fun hr2Ne => ?_
  have ⟨hacc2Wf, hacc2V⟩ := hok2 (bv64_eq1 hr2 hr2Ne)
  rw [hcapBv, hacc1V, htV, Int.neg_mul] at hacc2V
  apply wp_call_of_spec; apply hFinMod; dsimp only [sbnFinishModSpec, vals, Tup.map, Arg.val]
  refine ⟨as2, gXs, remXs, t02, t12, c.maxLimbs, array64 oneP oneXs ⋆ array64 tP tNeg ⋆
      array64 s2P s2Sl ⋆ array64 s1P s1Sl ⋆ R, c.hml1, c.hml64, hcapEq, hacc2Wf, hgWf,
    hremL.symm ▸ c.hmlTstr, ht02C.symm ▸ hcap2t, ht12C.symm ▸ hcap2t, has2C.symm ▸ hasLt58,
    hgL.symm ▸ htstr58, hremL.symm ▸ htstr58, ht02C.symm ▸ htstr58, ht12C.symm ▸ htstr58,
    p_mul23 hm2, ?_⟩
  intro r3 rem' t03 t13 m3 hr3 hrem'L ht03L ht13L hm3 hok3; clear hm2
  refine wp_eq_imm_jnz (fun _ => hFail as2 rem' t03 t13 m3 has2C (hrem'L.trans hremL)
      (ht03L.trans ht02C) (ht13L.trans ht12C) (p_mul3_out hm3)) fun hr3Ne => ?_
  have ⟨_, hremWf, hremV⟩ := hok3 (bv64_eq1 hr3 hr3Ne); rw [hcapBv, hacc2V] at hremV
  exact hDone as2 rem' t03 t13 m3 has2C (hrem'L.trans hremL) (ht03L.trans ht02C)
    (ht13L.trans ht12C) hremWf (by rw [hremV, Int.sub_eq_add_neg]) (p_mul3_out hm3)

private theorem lia_dvdtight_bn_oc_tail {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "bn_copy" bnCopySpec) (hSub : Γ.Has "bn_sub" bnSubSpec)
    (hAddS : Γ.Has "sbn_add_signed" sbnAddSignedSpec) (c : DivCfg)
    {c2P ocP gP remP tmp0 tmp1 gnBv maxLimbsBv : BitVec 64}
    {c2Sl3 ocSl gXs remC t0C t1C : List (BitVec 64)}
    {R1 : Mem 64 → Prop} {m12 : Mem 64} {rVal : Int} {exitExpr : Expr Val Cont [i64]}
    (hmlBv : maxLimbsBv.toNat = c.maxLimbs) (hgnBv : gnBv = gXs.getD 1 0#64)
    (hc23L : c2Sl3.length = c.ss) (hocSlL : ocSl.length = c.ss)
    (hgL : gXs.length = c.tstr) (hremCL : remC.length = c.tstr)
    (ht0CL : t0C.length = c.tstr) (ht1CL : t1C.length = c.tstr)
    (hc23Wf : sbnSlotWf c2Sl3 0 c.maxLimbs) (hgWf : sbnSlotWf gXs 0 c.maxLimbs)
    (hg0 : gXs.getD 0 0#64 = 0#64)
    (hremCWf : sbnSlotWf remC 0 c.maxLimbs) (hremCV : decodeSbnAt remC 0 = rVal)
    (hr0 : 0 ≤ rVal) (hrLt : rVal < decodeSbnAt gXs 0)
    (hmOc0 : (array64 c2P c2Sl3 ⋆ array64 ocP ocSl ⋆ array64 gP gXs ⋆ array64 remP remC ⋆
      array64 tmp0 t0C ⋆ array64 tmp1 t1C ⋆ R1) m12)
    (hFail : ∀ (oc' t0' t1' rm' : List (BitVec 64)) (m' : Mem 64),
      oc'.length = c.ss → t0'.length = c.tstr → t1'.length = c.tstr → rm'.length = c.tstr →
      (array64 c2P c2Sl3 ⋆ array64 ocP oc' ⋆ array64 gP gXs ⋆ array64 remP rm' ⋆
        array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆ R1) m' → Q (0#64, ()) m')
    (hDone : ∀ (oc' rem' t0' t1' : List (BitVec 64)) (m' : Mem 64),
      oc'.length = c.ss → rem'.length = c.tstr → t0'.length = c.tstr → t1'.length = c.tstr →
      sbnSlotWf oc' 0 c.maxLimbs →
      decodeSbnAt oc' 0 =
        decodeSbnAt c2Sl3 0 + (if rVal = 0 then 0 else decodeSbnAt gXs 0 - rVal) →
      (array64 c2P c2Sl3 ⋆ array64 ocP oc' ⋆ array64 gP gXs ⋆ array64 remP rem' ⋆
        array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆ R1) m' → wp Γ Q X exitExpr m') :
    wp Γ Q X (eOcTail c2P ocP gP remP tmp0 tmp1 gnBv maxLimbsBv exitExpr) m12 := by
  have h2ss := divCfg_2_le_ss c; have h3t := divCfg_3_le_tstr c
  have h2t : 2 ≤ c.tstr := Nat.le_trans (by decide) h3t
  have h1rm : 1 < remC.length := hremCL.symm ▸ Nat.lt_of_lt_of_le (by decide) h2t
  refine wp_join_unit _ _ (fun mJ => ∃ oc' rem' t0' t1' : List (BitVec 64),
    oc'.length = c.ss ∧ rem'.length = c.tstr ∧ t0'.length = c.tstr ∧ t1'.length = c.tstr ∧
    sbnSlotWf oc' 0 c.maxLimbs ∧
    decodeSbnAt oc' 0 = decodeSbnAt c2Sl3 0 + (if rVal = 0 then 0 else decodeSbnAt gXs 0 - rVal) ∧
    (array64 c2P c2Sl3 ⋆ array64 ocP oc' ⋆ array64 gP gXs ⋆ array64 remP rem' ⋆
      array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆ R1) mJ)
    (fun mJ h => by
      rcases h with ⟨oc', rem', t0', t1', hl1, hl2, hl3, hl4, hwf, hdec, hmJ⟩
      exact hDone oc' rem' t0' t1' mJ hl1 hl2 hl3 hl4 hwf hdec hmJ) fun Jif hJif =>
    wp_load_idx (idx := 1) rfl h1rm (p_oc_rm hmOc0)
      (wp_eq_imm_jnz (fun hrm0 => ?_) (fun hrmNe0 => ?_))
  · have hrVal0 : rVal = 0 := hremCV ▸ sbnSlot_zero_dec remC c.maxLimbs hremCWf (by rw [hrm0]; rfl)
    have hc2nLe : (c2Sl3.getD 1 0#64).toNat ≤ c.maxLimbs := by
      simpa only [Nat.zero_add] using hc23Wf.2.2.1
    have hssSub : c.maxLimbs ≤ c.ss - 2 := Nat.le_sub_of_add_le (Nat.le_of_eq c.hss.symm)
    refine wp_copy_slot_hdr2 hCopy (hc23L.symm ▸ h2ss) (hocSlL.symm ▸ h2ss)
      (by rw [List.length_drop, hc23L]; exact Nat.le_trans hc2nLe hssSub)
      (by rw [List.length_drop, hocSlL]; exact Nat.le_trans hc2nLe hssSub)
      (p_oc_cp.mp hmOc0) fun m3 hm3 => ?_
    have ⟨_, hwf', hdec'⟩ := sbn_slot_copy_wf c2Sl3 ocSl c.maxLimbs c.hml64 hc23Wf
      (hocSlL.symm ▸ c.hss.symm ▸ Nat.le_refl _)
    rw [wp_jump]; exact hJif m3 ⟨_, remC, t0C, t1C,
      divCfg_copy_len hc23L hocSlL h2ss (Nat.le_trans hc2nLe hssSub), hremCL, ht0CL, ht1CL, hwf',
      by rw [hdec', hrVal0]; simp only [↓reduceIte, Int.add_zero], p_oc_cp_out hm3⟩
  · have hrnPos : 0 < (remC.getD 1 0#64).toNat := bv64_pos_of_ne0 hrmNe0
    have ⟨_, hgnLe, _, _, _, hgDec0⟩ := decodeSbnAt_eq_of_wf gXs c.maxLimbs hgWf
    have ⟨hrNeg01, hrnLe, _, _, _, hrDec0⟩ := decodeSbnAt_eq_of_wf remC c.maxLimbs hremCWf
    let gMag := limbsVal ((gXs.drop 2).take gnBv.toNat)
    let rMag := limbsVal ((remC.drop 2).take (remC.getD 1 0#64).toNat)
    have hgVal : decodeSbnAt gXs 0 = Int.ofNat gMag := by
      rw [hgDec0]; have h0n : (gXs.getD 0 0#64).toNat = 0 := by rw [hg0]; rfl
      simp only [h0n, ↓reduceIte, gMag, hgnBv]
    have hrNeg0 : (remC.getD 0 0#64).toNat = 0 := hrNeg01.elim id fun h1 => by
      exfalso; rw [hrDec0] at hremCV
      simp only [h1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hremCV
      exact int_neg_ofNat_not_nonneg (sbnSlot_msb_nz remC c.maxLimbs hremCWf hrnPos).2.1 hremCV hr0
    have hrValEq : rVal = Int.ofNat rMag := by
      rw [← hremCV, hrDec0]; simp only [hrNeg0, ↓reduceIte, rMag]
    have hrNe0 : rVal ≠ 0 := by
      have ⟨_, hmp, _⟩ := sbnSlot_msb_nz remC c.maxLimbs hremCWf hrnPos
      rw [hrValEq]; exact Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hmp)
    have hrgLe : rMag ≤ gMag := Nat.le_of_lt (Int.ofNat_lt.mp
      (show Int.ofNat rMag < Int.ofNat gMag by rw [← hrValEq, ← hgVal]; exact hrLt))
    have htSub : c.maxLimbs ≤ c.tstr - 2 := Nat.le_sub_of_add_le c.hmlTstr
    have hgnTstr : gnBv.toNat ≤ c.tstr - 2 := Nat.le_trans (hgnBv.symm ▸ hgnLe) htSub
    have hrnTstr : (remC.getD 1 0#64).toNat ≤ c.tstr - 2 := Nat.le_trans hrnLe htSub
    refine wp_eIdx (wp_eIdx (wp_load_idx (idx := 1) rfl h1rm (p_oc_rm hmOc0) ?_))
    have h16 : (2#64 : BitVec 64) * 8#64 = 16#64 := rfl
    apply wp_call_of_spec; apply hSub; dsimp only [bnSubSpec, vals, Tup.map, Arg.val]
    refine ⟨gXs.drop 2, remC.drop 2, t1C, array64 gP (gXs.take 2) ⋆ array64 remP (remC.take 2) ⋆
        array64 c2P c2Sl3 ⋆ array64 ocP ocSl ⋆ array64 tmp0 t0C ⋆ R1,
      by rw [List.length_drop, hgL]; exact hgnTstr, by rw [List.length_drop, hremCL]; exact hrnTstr,
      ht1CL.symm ▸ Nat.le_trans (hgnBv.symm ▸ hgnLe)
        (Nat.le_trans (Nat.le_add_right _ 2) c.hmlTstr),
      hrgLe, by
        rw [sbnSlot_split2 gP gXs (hgL.symm ▸ h2t), sbnSlot_split2 remP remC (hremCL.symm ▸ h2t)]
          at hmOc0
        exact h16.symm ▸ p_oc_sub_in hmOc0, ?_⟩
    intro t1' m1 ht1' htnLe hdiffVal hm1; have ht1'L : t1'.length = c.tstr := ht1'.trans ht1CL
    have hm1Re : (array64 remP remC ⋆ (array64 c2P c2Sl3 ⋆ array64 ocP ocSl ⋆ array64 gP gXs ⋆
        array64 tmp0 t0C ⋆ array64 tmp1 t1' ⋆ R1)) m1 := by
      rw [sbnSlot_split2 gP gXs (hgL.symm ▸ h2t), sbnSlot_split2 remP remC (hremCL.symm ▸ h2t)]
      exact p_oc_sub_out (h16 ▸ hm1)
    let tn := limbLenNat (gMag - rMag)
    have htnMl : tn ≤ c.maxLimbs := by
      have hlt := limbsVal_lt_pow ((gXs.drop 2).take gnBv.toNat)
      rw [List.length_take_of_le (by rw [List.length_drop, hgL]; exact hgnTstr)] at hlt
      exact limbLenNat_le_of_lt_pow_lia (Nat.lt_of_le_of_lt (Nat.sub_le gMag rMag)
        (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide)
          (Nat.mul_le_mul_left 64 (hgnBv.symm ▸ hgnLe)))))
    have htnBv : (BitVec.ofNat 64 tn).toNat = tn :=
      Common.toNat_ofNat_lt64 (Nat.lt_of_le_of_lt (Nat.le_trans htnMl c.hml64) (by decide))
    have h0rm : 0 < remC.length := Nat.lt_of_lt_of_le (by decide) (hremCL.symm ▸ h2t)
    have htnLeTstr : tn ≤ c.tstr :=
      Nat.le_trans htnMl (Nat.le_trans (Nat.le_add_right _ 2) c.hmlTstr)
    clear hmOc0 hm1
    refine wp_store_at (idx := 0) rfl h0rm hm1Re fun m2 hm2 =>
      wp_store_at (idx := 1) rfl (set_lt h1rm) hm2 fun m3 hm3 => ?_
    change (array64 remP ((remC.set 0 0#64).set 1 _) ⋆ _) m3 at hm3
    rw [list_set01_eq remC 0#64 _ (hremCL.symm ▸ h2t)] at hm3
    have htnTstr : tn ≤ c.tstr - 2 := Nat.le_trans htnMl htSub
    refine wp_eIdx (bn_copy_into_slot_wp (ng := 0#64) (body := remC.drop 2) (srcXs := t1')
      (R := array64 c2P c2Sl3 ⋆ array64 ocP ocSl ⋆ array64 gP gXs ⋆ array64 tmp0 t0C ⋆ R1) hCopy
      (by rw [List.length_drop, hremCL, htnBv]; exact htnTstr)
      (by rw [ht1'L, htnBv]; exact htnLeTstr) (by fperm hm3) fun m4 hm4 => ?_)
    rw [htnBv] at hm4
    let rem' := 0#64 :: BitVec.ofNat 64 tn :: (t1'.take tn ++ (remC.drop 2).drop tn)
    have hrem'L : rem'.length = c.tstr := by
      have hlen : (t1'.take tn ++ (remC.drop 2).drop tn).length = c.tstr - 2 := by
        rw [List.length_append, List.length_take_of_le (ht1'L.symm ▸ htnLeTstr), List.length_drop,
          List.length_drop, hremCL, Nat.add_sub_of_le htnTstr]
      simp only [rem', List.length_cons, hlen]; exact Nat.sub_add_cancel h2t
    have ⟨hrem'Wf, hrem'Dec⟩ := sbnSlotWf_of_trimmed_copy 0#64 t1' (remC.drop 2) c.maxLimbs tn
      c.hml64 htnMl (ht1'L.symm ▸ htnLeTstr)
      (by rw [List.length_drop, hremCL]; exact htSub) (Or.inl rfl) (fun _ => rfl) (by rw [hdiffVal])
    rw [hdiffVal] at hrem'Dec; simp only [↓reduceIte] at hrem'Dec
    apply wp_call_of_spec; apply hAddS; dsimp only [sbnAddSignedSpec, vals, Tup.map, Arg.val]
    refine ⟨c2Sl3, rem', ocSl, t0C, array64 gP gXs ⋆ array64 tmp1 t1' ⋆ R1,
      hmlBv.symm ▸ c.hml1, hmlBv.symm ▸ c.hml64, hmlBv.symm ▸ hc23Wf, hmlBv.symm ▸ hrem'Wf,
      hmlBv.symm ▸ hocSlL.symm ▸ c.hss.symm ▸ Nat.le_refl _,
      hmlBv.symm ▸ ht0CL.symm ▸ Nat.le_trans (Nat.add_le_add_left (by decide) _) c.hmlTstr,
      hc23L.symm ▸ divCfg_ss_lt58 c, hrem'L.symm ▸ divCfg_tstr_lt58 c,
      hocSlL.symm ▸ divCfg_ss_lt58 c, ht0CL.symm ▸ divCfg_tstr_lt58 c, p_oc_add_in hm4, ?_⟩
    intro ok oc' t0' m5 hok hoc'L ht0'L hm5 hokPost; clear hm4
    have hoc'C := hoc'L.trans hocSlL; have ht0'C := ht0'L.trans ht0CL
    refine wp_eq_imm_jnz (fun _ => hFail oc' t0' t1' rem' m5 hoc'C ht0'C ht1'L hrem'L
        (p_oc_add_out hm5)) fun hokNe => ?_
    have ⟨hoc'Wf, hoc'Dec⟩ := hokPost (bv64_eq1 hok hokNe); rw [hmlBv] at hoc'Wf; rw [wp_jump]
    refine hJif m5 ⟨oc', rem', t0', t1', hoc'C, hrem'L, ht0'C, ht1'L, hoc'Wf, ?_, p_oc_add_out hm5⟩
    simp only [hrNe0, ↓reduceIte]; rw [hoc'Dec, hrem'Dec, hgVal, hrValEq]
    exact congrArg (decodeSbnAt c2Sl3 0 + ·) (Int.ofNat_sub hrgLe)

private def copyLoopInv (c : DivCfg) (mPtr facts : BitVec 64)
    (ms3 fs fs4 : List (BitVec 64)) (Rc : Mem 64 → Prop) (idLe : Nat)
    (v : BitVec 64) (mC : Mem 64) : Prop :=
  let ocOff := c.nFacts * c.fstr + 1 + c.ss
  ∃ fsV : List (BitVec 64), v.toNat ≤ c.nVars ∧ fsV.length = fs.length ∧
    (array64 mPtr ms3 ⋆ array64 facts fsV ⋆ Rc) mC ∧
    (∀ k, k < c.nFacts * c.fstr → fsV.getD k 0#64 = fs.getD k 0#64) ∧
    fsV.getD (c.nFacts * c.fstr) 0#64 = 0#64 ∧
    sbnSlotWf fsV (c.nFacts * c.fstr + 1) c.maxLimbs ∧
    sbnSlotWf fsV ocOff c.maxLimbs ∧ decodeSbnAt fsV ocOff = decodeSbnAt fs4 ocOff ∧
    (∀ u, u < v.toNat → sbnSlotWf fsV (c.nFacts * c.fstr + 1 + (2 + u) * c.ss) c.maxLimbs ∧
      decodeSbnAt fsV (c.nFacts * c.fstr + 1 + (2 + u) * c.ss) =
        decodeSbnAt fs (idLe * c.fstr + 1 + (2 + u) * c.ss))

private theorem lia_dvdtight_bn_post_v {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "bn_copy" bnCopySpec) (hSub : Γ.Has "bn_sub" bnSubSpec)
    (hAddS : Γ.Has "sbn_add_signed" sbnAddSignedSpec)
    (hMulAcc : Γ.Has "sbn_mul_acc" sbnMulAccSpec)
    (hFinMod : Γ.Has "sbn_finish_mod" sbnFinishModSpec) (c : DivCfg)
    {mPtr facts acc tmp0 tmp1 oneP tP gP remP nVarsBv nfBv maxLimbsBv ssBv fstrBv capBv
      bdvdBv bleBv gnBv : BitVec 64}
    {ms0 ms3 fs asV t0V t1V oneXs tNeg gXs remV : List (BitVec 64)}
    {R : Mem 64 → Prop} {mV : Mem 64} {idDvd idLe : Nat} {tVal : Int}
    (hnvBv : nVarsBv.toNat = c.nVars) (hnfBv : nfBv = ms0.getD 1 0#64)
    (hnfEq : (ms0.getD 1 0#64).toNat = c.nFacts)
    (hmlBv : maxLimbsBv.toNat = c.maxLimbs) (hssBv : ssBv.toNat = c.ss)
    (hfstrBv : fstrBv.toNat = c.fstr) (hcapBv : capBv.toNat = c.cap)
    (hbdBv : bdvdBv.toNat = idDvd * c.fstr) (hblBv : bleBv.toNat = idLe * c.fstr)
    (hgnBv : gnBv = gXs.getD 1 0#64) (hidDvdLt : idDvd < c.nFacts) (hidLeLt : idLe < c.nFacts)
    (hidNe : idDvd ≠ idLe) (hnfLt : c.nFacts < c.maxFacts) (hms0L : ms0.length = 16)
    (hms3L : ms3.length = 16) (hms3Pres : ∀ k, k < 16 → k ≠ 10 → ms3.getD k 0#64 = ms0.getD k 0#64)
    (hfsL : fs.length = c.maxFacts * c.fstr) (hasVL : asV.length = (c.nVars + 1) * c.astr)
    (ht0VL : t0V.length = c.tstr) (ht1VL : t1V.length = c.tstr) (honeL : oneXs.length = c.tstr)
    (htNegL : tNeg.length = c.tstr) (hgL : gXs.length = c.tstr) (hremVL : remV.length = c.tstr)
    (honeWf : sbnSlotWf oneXs 0 c.maxLimbs) (honeV : decodeSbnAt oneXs 0 = 1)
    (htNegWf : sbnSlotWf tNeg 0 c.maxLimbs) (htNegV : decodeSbnAt tNeg 0 = -tVal)
    (hgWf : sbnSlotWf gXs 0 c.maxLimbs) (hg0 : gXs.getD 0 0#64 = 0#64)
    (hgIntPos : (0 : Int) < decodeSbnAt gXs 0)
    (hkDvd : fs.getD (idDvd * c.fstr) 0#64 = 2#64) (hkLe : fs.getD (idLe * c.fstr) 0#64 = 0#64)
    (hgdDvd : decodeSbnAt gXs 0 ∣ decodeSbnAt fs (idDvd * c.fstr + 1))
    (hfWfAll : ∀ i, i < c.nFacts → bnFactSlotsWf fs c.nVars c.maxLimbs c.ss c.fstr i)
    (hDvdV : ∀ u, u < c.nVars → decodeSbnAt gXs 0 ∣
      (decodeSbnAt fs (idLe * c.fstr + 1 + (2 + u) * c.ss) -
        tVal * decodeSbnAt fs (idDvd * c.fstr + 1 + (2 + u) * c.ss)))
    (hmV : S10 mPtr facts acc tmp0 tmp1 oneP tP gP remP ms3 fs asV t0V t1V oneXs tNeg gXs remV R mV)
    (hFail : ∀ (fs' as' t0' t1' rm' : List (BitVec 64)) (m' : Mem 64),
      fs'.length = fs.length → as'.length = asV.length → t0'.length = c.tstr →
      t1'.length = c.tstr → rm'.length = c.tstr →
      S10 mPtr facts acc tmp0 tmp1 oneP tP gP remP ms3 fs' as' t0' t1' oneXs tNeg gXs rm' R m' →
      Q (0#64, ()) m')
    (hOk : ∀ (ms4 fsE asC t0' t1' rm' : List (BitVec 64)) (mF : Mem 64),
      asC.length = asV.length → t0'.length = c.tstr → t1'.length = c.tstr → rm'.length = c.tstr →
      S10 mPtr facts acc tmp0 tmp1 oneP tP gP remP ms4 fsE asC t0' t1' oneXs tNeg gXs rm' R mF →
      DvdOkMeta c ms0 ms3 ms4 fs fsE → Q (1#64, ()) mF) :
    wp Γ Q X (ePostV mPtr facts acc tmp0 tmp1 oneP tP gP remP
      nVarsBv nfBv maxLimbsBv ssBv fstrBv capBv bdvdBv bleBv gnBv) mV := by
  have h2ss := divCfg_2_le_ss c; have h1LtMf : idDvd < c.maxFacts := Nat.lt_trans hidDvdLt hnfLt
  have hssSub : c.maxLimbs ≤ c.ss - 2 := Nat.le_sub_of_add_le (Nat.le_of_eq c.hss.symm)
  have h2LtMf : idLe < c.maxFacts := Nat.lt_trans hidLeLt hnfLt
  dsimp only [ePostV]
  refine wp_zero_acc hcapBv c.hcapLe (hasVL.symm ▸ divCfg_2cap_le_as c) (p_m10_3 hmV)
    fun a2 m9 ha2L' haccWf hacc0 hm9 => ?_
  apply wp_eSlotC_loc; apply wp_eSlotC_loc
  let c2Off := idLe * c.fstr + 1 + c.ss; let c1Off := idDvd * c.fstr + 1 + c.ss
  let c2P := facts + bleBv * 8#64 + 1#64 * 8#64 + ssBv * 8#64
  let c1P := facts + bdvdBv * 8#64 + 1#64 * 8#64 + ssBv * 8#64
  have hc2Eq := addr_slot_c facts bleBv ssBv (idLe * c.fstr) c.ss hblBv hssBv
    (divCfg_fact_lt40 c h2LtMf) c.hssLe
  have hc2Bnd : c2Off + c.ss ≤ fs.length := hfsL.symm ▸ divCfg_slot_c_bnd c h2LtMf
  have hc1Bnd : c1Off + c.ss ≤ fs.length := hfsL.symm ▸ divCfg_slot_c_bnd c h1LtMf
  obtain ⟨Gc, hCOut⟩ := bn_slice2_ne_ex facts c2P c1P fs c2Off c1Off c.ss (by
    simpa only [c1Off, c2Off, Nat.add_assoc] using bn_disj_fact_slots idDvd idLe c.fstr (1 + c.ss)
      c.ss hidNe (Nat.add_assoc 1 c.ss c.ss ▸ divCfg_slot_c_in_fstr c)) hc2Bnd hc1Bnd hc2Eq
    (addr_slot_c facts bdvdBv ssBv (idDvd * c.fstr) c.ss hbdBv hssBv (divCfg_fact_lt40 c h1LtMf)
      c.hssLe)
  have h1lt2n : 1 < c.nVars + 2 := Nat.succ_lt_succ (Nat.succ_pos c.nVars)
  have ⟨hc2L, hc2Wf, hc2Dec⟩ := bn_slot_slice_wf_dec fs c2Off c.maxLimbs c.ss c.hss hc2Bnd
    (by simpa only [c2Off, Nat.one_mul] using hfWfAll idLe hidLeLt 1 h1lt2n)
  have ⟨hc1L, hc1Wf, hc1Dec⟩ := bn_slot_slice_wf_dec fs c1Off c.maxLimbs c.ss c.hss hc1Bnd
    (by simpa only [c1Off, Nat.one_mul] using hfWfAll idDvd hidDvdLt 1 h1lt2n)
  clear hmV
  refine lia_dvdtight_bn_acc_mod_pair hMulAcc hFinMod c (R := array64 mPtr ms3 ⋆ Gc ⋆ R) hcapBv
    (ha2L'.trans hasVL) haccWf hacc0 honeL htNegL hgL hremVL ht0VL ht1VL hc2L hc1L
    honeWf honeV htNegWf htNegV hgWf hc2Wf hc1Wf (p_acc_in (hCOut ▸ hm9))
    (fun as' rm' t0' t1' m' hal hrm h0 h1 hm' => hFail fs as' t0' t1' rm' m' rfl (hal.trans ha2L')
      h0 h1 hrm (by dsimp only [S10]; exact hCOut.symm ▸ p_acc_out hm')) ?_
  intro asC remC t0C t1C mC hasCL hremCL ht0CL ht1CL hremCWf hremCV hmC
  have hasC_V : asC.length = asV.length := hasCL.trans ha2L'
  have hmCRe : (array64 facts fs ⋆ (array64 mPtr ms3 ⋆ array64 acc asC ⋆ array64 tmp0 t0C ⋆
      array64 tmp1 t1C ⋆ array64 oneP oneXs ⋆ array64 tP tNeg ⋆ array64 gP gXs ⋆
      array64 remP remC ⋆ R)) mC := hCOut.symm ▸ p_acc_out2 hmC
  have hnfNat : nfBv.toNat = c.nFacts := hnfBv.symm ▸ hnfEq
  have ⟨hdstBv, hdstLt, hdstBnd⟩ := bn_fact_base_bounds nfBv fstrBv c fs.length hfstrBv
    (hnfNat.symm ▸ hnfLt) hfsL
  rw [hnfNat] at hdstBv hdstLt hdstBnd; clear hm9 hmC
  have h3leF : 3 ≤ c.fstr := Nat.le_trans (by decide : 3 ≤ 1 + 2 * 2)
    (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 h2ss) 1) c.h2ssLe)
  have hd0Lt : c.nFacts * c.fstr < fs.length :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (by decide) h3leF)) hdstBnd
  have hd1Lt : c.nFacts * c.fstr + 1 < fs.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (by decide) h3leF) _) hdstBnd
  have hd2Lt : c.nFacts * c.fstr + 2 < fs.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (by decide) h3leF) _) hdstBnd
  have hd1Eq : (nfBv * fstrBv + 1#64).toNat = c.nFacts * c.fstr + 1 :=
    hdstBv ▸ bv64_add1_toNat _ (hdstBv ▸ Nat.lt_trans (Nat.succ_lt_succ hdstLt) (by decide))
  have hd2Eq : (nfBv * fstrBv + 2#64).toNat = c.nFacts * c.fstr + 2 := by
    rw [BitVec.toNat_add, hdstBv, show (2#64 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_right hdstLt 2) (by decide))]
  refine wp_eMul_tup (wp_store_at hdstBv hd0Lt hmCRe fun m10 hm10 =>
    wp_eAdd_imm_tup (wp_store_at hd1Eq (set_lt hd1Lt) hm10 fun m11 hm11 =>
    wp_eAdd_imm_tup (wp_store_at hd2Eq (set_lt (set_lt hd2Lt)) hm11 fun m12 hm12 =>
    wp_eSlotC_loc ?_)))
  let fs3 := ((fs.set (c.nFacts * c.fstr) 0#64).set (c.nFacts * c.fstr + 1) 0#64).set
    (c.nFacts * c.fstr + 2) 0#64
  have ⟨h3L, h3Lt, _, h3K, h3Div⟩ := bnFact_set_kind_div0 c fs 0#64 hdstBnd
  let dstBv := nfBv * fstrBv; let ocOff := c.nFacts * c.fstr + 1 + c.ss
  let ocP := facts + dstBv * 8#64 + 1#64 * 8#64 + ssBv * 8#64
  have hocBnd : ocOff + c.ss ≤ fs3.length := h3L.symm ▸ hfsL.symm ▸ divCfg_slot_c_bnd c hnfLt
  obtain ⟨Go, hOOut, hOIn⟩ := bn_slice2_ex facts c2P ocP fs3 c2Off ocOff c.ss
    (Nat.le_trans (divCfg_lt_dst_c c hidLeLt) (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _)))
    hocBnd hc2Eq (addr_slot_c facts dstBv ssBv (c.nFacts * c.fstr) c.ss hdstBv hssBv hdstLt c.hssLe)
  let c2Sl3 := (fs3.drop c2Off).take c.ss; let ocSl := (fs3.drop ocOff).take c.ss
  have hocSlL : ocSl.length = c.ss :=
    List.length_take_of_le (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hocBnd)
  have ⟨hc23L, hc23Wf, hc23Dec⟩ := bn_slot_of_lt_dst fs fs3 c2Off c.maxLimbs c.ss
    (c.nFacts * c.fstr) c.hss (divCfg_lt_dst_c c hidLeLt)
    (h3L.symm ▸ hfsL.symm ▸ le_of_add_le_left (divCfg_fact_bnd c hnfLt)) h3Lt
    (by simpa only [c2Off, Nat.one_mul] using hfWfAll idLe hidLeLt 1 h1lt2n)
  rw [hc2Dec, hc1Dec] at hremCV
  let rVal := (decodeSbnAt fs c2Off - tVal * decodeSbnAt fs c1Off).emod (decodeSbnAt gXs 0)
  have hr0 := Int.emod_nonneg (decodeSbnAt fs c2Off - tVal * decodeSbnAt fs c1Off)
    (Int.ne_of_gt hgIntPos)
  have hrLt := Int.emod_lt_of_pos (decodeSbnAt fs c2Off - tVal * decodeSbnAt fs c1Off) hgIntPos
  let R1 : Mem 64 → Prop := array64 mPtr ms3 ⋆ array64 acc asC ⋆ array64 oneP oneXs ⋆
    array64 tP tNeg ⋆ Go ⋆ R
  have hmOc0 : (array64 c2P c2Sl3 ⋆ array64 ocP ocSl ⋆ array64 gP gXs ⋆ array64 remP remC ⋆
      array64 tmp0 t0C ⋆ array64 tmp1 t1C ⋆ R1) m12 := by
    change (array64 facts fs3 ⋆ _) m12 at hm12
    rw [hOOut] at hm12; dsimp only [R1]; clear hm10 hm11 hmCRe; fperm hm12
  clear hm10 hm11 hm12 hmCRe
  refine lia_dvdtight_bn_oc_tail hCopy hSub hAddS c hmlBv hgnBv hc23L hocSlL hgL hremCL ht0CL ht1CL
    hc23Wf hgWf hg0 hremCWf hremCV hr0 hrLt hmOc0
    (fun oc' t0' t1' rm' m' hoc' ht0' ht1' hrm' hm' =>
      hFail (fs3.take ocOff ++ oc' ++ fs3.drop (ocOff + c.ss)) asC t0' t1' rm' m'
        (by rw [list_splice_length fs3 oc' ocOff c.ss hocBnd hoc', h3L]) hasC_V ht0' ht1' hrm'
        (by dsimp only [R1] at hm'; dsimp only [S10]; rw [← hOIn oc' hoc']; fperm hm')) ?_
  intro oc' rem' t0' t1' m13 hoc'L hrem'L ht0'L ht1'L hoc'Wf hoc'Dec hm13
  let fs4 := fs3.take ocOff ++ oc' ++ fs3.drop (ocOff + c.ss)
  have hnfLtOc : c.nFacts * c.fstr < ocOff :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)
  have hfs4L : fs4.length = fs.length :=
    (list_splice_length fs3 oc' ocOff c.ss hocBnd hoc'L).trans h3L
  have hfs4Lt : ∀ k, k < c.nFacts * c.fstr → fs4.getD k 0#64 = fs.getD k 0#64 := fun k hk =>
    (list_splice_getD_lt fs3 oc' ocOff c.ss k hocBnd (Nat.lt_trans hk hnfLtOc)).trans (h3Lt k hk)
  have hfs4K : fs4.getD (c.nFacts * c.fstr) 0#64 = 0#64 :=
    (list_splice_getD_lt fs3 oc' ocOff c.ss _ hocBnd hnfLtOc).trans h3K
  have hfs4Div := sbnSlotWf_splice_disjoint fs3 oc' ocOff c.ss _ c.maxLimbs hocBnd hoc'L
    (Or.inl (divCfg_disj_div_c c c.nFacts)) h3Div
  have hfs4Oc := sbnSlotWf_splice_self fs3 oc' ocOff c.maxLimbs c.ss c.hss hocBnd hoc'L hoc'Wf
  have hfs4OcDec : decodeSbnAt fs4 ocOff =
      decodeSbnAt fs c2Off + (if rVal = 0 then 0 else decodeSbnAt gXs 0 - rVal) := by
    rw [decodeSbnAt_splice_self fs3 oc' ocOff c.maxLimbs c.ss c.hss hocBnd hoc'L hoc'Wf,
      hoc'Dec, hc23Dec]
  let Rc : Mem 64 → Prop := array64 acc asC ⋆ array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆
    array64 oneP oneXs ⋆ array64 tP tNeg ⋆ array64 gP gXs ⋆ array64 remP rem' ⋆ R
  have hm4Re : (array64 mPtr ms3 ⋆ array64 facts fs4 ⋆ Rc) m13 := by
    dsimp only [fs4, Rc]; dsimp only [R1] at hm13; rw [← hOIn oc' hoc'L]; fperm hm13
  clear hm13 hmOc0; have hblLt40 := divCfg_fact_lt40 c h2LtMf
  refine wp_loop_tup _ _ (fun x mC => copyLoopInv c mPtr facts ms3 fs fs4 Rc idLe x.1 mC)
    (fun ⟨v, ()⟩ => c.nVars - v.toNat) ?_ ?_
  · rintro ⟨v, ⟨⟩⟩ mC ⟨fsV, hvLe, hfsVL, hmC, hLtV, hKV, hDivV, hOcV, hOcDecV, hDoneV⟩
    intro Jv hJv; refine wp_ult_jnz (fun hvLt' => ?_) (fun hvGe => ?_)
    · have hvLt : v.toNat < c.nVars := hnvBv ▸ hvLt'
      let sOff := idLe * c.fstr + 1 + (2 + v.toNat) * c.ss
      let dOff := c.nFacts * c.fstr + 1 + (2 + v.toNat) * c.ss
      have hsDst := divCfg_lt_dst_v c hidLeLt hvLt
      have hdB : dOff + c.ss ≤ fsV.length := hfsVL.symm ▸ hfsL.symm ▸ divCfg_slot_v_bnd c hnfLt hvLt
      have hv4096 : v.toNat ≤ 4096 := Nat.le_trans (Nat.le_of_lt hvLt) c.hnv
      let srcP := facts + bleBv * 8#64 + 1#64 * 8#64 + (2#64 + v) * ssBv * 8#64
      let dstP := facts + dstBv * 8#64 + 1#64 * 8#64 + (2#64 + v) * ssBv * 8#64
      let srcSl := (fsV.drop sOff).take c.ss; let dstSl := (fsV.drop dOff).take c.ss
      have hnfLeFsV : c.nFacts * c.fstr ≤ fsV.length :=
        hfsVL.symm ▸ hfsL.symm ▸ le_of_add_le_left (divCfg_fact_bnd c hnfLt)
      have ⟨hsL, hsWf, hsDec⟩ := bn_slot_of_lt_dst fs fsV sOff c.maxLimbs c.ss
        (c.nFacts * c.fstr) c.hss hsDst hnfLeFsV hLtV
        (hfWfAll idLe hidLeLt (2 + v.toNat) (Nat.add_comm 2 c.nVars ▸ Nat.add_lt_add_left hvLt 2))
      have hdL : dstSl.length = c.ss :=
        List.length_take_of_le (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hdB)
      obtain ⟨Gf, hOut, hIn⟩ := bn_slice2_ex facts srcP dstP fsV sOff dOff c.ss
        (Nat.le_trans hsDst (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _))) hdB
        (addr_slot_v facts bleBv ssBv v _ c.ss hblBv hssBv hblLt40 c.hssLe hv4096)
        (addr_slot_v facts dstBv ssBv v _ c.ss hdstBv hssBv hdstLt c.hssLe hv4096)
      have hmSl : (array64 srcP srcSl ⋆ array64 dstP dstSl ⋆ (Gf ⋆ (array64 mPtr ms3 ⋆ Rc))) mC :=
        by rw [hOut] at hmC; fperm hmC
      clear hmC; apply wp_eSlotV; apply wp_eSlotV
      have hsnLe : (srcSl.getD 1 0#64).toNat ≤ c.maxLimbs := by
        simpa only [Nat.zero_add] using hsWf.2.2.1
      refine wp_copy_slot_hdr2 hCopy (hsL.symm ▸ h2ss) (hdL.symm ▸ h2ss)
        (by rw [List.length_drop, hsL]; exact Nat.le_trans hsnLe hssSub)
        (by rw [List.length_drop, hdL]; exact Nat.le_trans hsnLe hssSub) hmSl fun m3 hm3 => ?_
      have ⟨_, hd'Wf, hd'Dec⟩ := sbn_slot_copy_wf srcSl dstSl c.maxLimbs c.hml64 hsWf
        (hdL.symm ▸ c.hss.symm ▸ Nat.le_refl _)
      let sn := (srcSl.getD 1 0#64).toNat
      let dst' := srcSl.getD 0 0#64 :: srcSl.getD 1 0#64 ::
        ((srcSl.drop 2).take sn ++ (dstSl.drop 2).drop sn)
      have hd'L : dst'.length = c.ss := divCfg_copy_len hsL hdL h2ss (Nat.le_trans hsnLe hssSub)
      let fs' := fsV.take dOff ++ dst' ++ fsV.drop (dOff + c.ss)
      have hv1 : (v + 1#64).toNat = v.toNat + 1 :=
        bv64_add1_toNat v (Nat.lt_of_le_of_lt (Nat.succ_le_succ hv4096) (by decide))
      refine wp_eAdd_imm_tup ?_; rw [wp_jump]; dsimp only [vals, Arg.val]
      have hnfLeD : c.nFacts * c.fstr < dOff :=
        Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)
      refine hJv (v + 1#64, ()) m3 ⟨fs', hv1 ▸ hvLt,
        by rw [list_splice_length fsV dst' dOff c.ss hdB hd'L, hfsVL],
        by dsimp only [fs']; rw [← hIn dst' hd'L]; fperm hm3, fun k hk =>
          (list_splice_getD_lt fsV dst' dOff c.ss k hdB (Nat.lt_trans hk hnfLeD)).trans (hLtV k hk),
        (list_splice_getD_lt fsV dst' dOff c.ss _ hdB hnfLeD).trans hKV,
        sbnSlotWf_splice_disjoint fsV dst' dOff c.ss _ c.maxLimbs hdB hd'L
          (Or.inl (divCfg_disj_div_v c c.nFacts v.toNat)) hDivV,
        sbnSlotWf_splice_disjoint fsV dst' dOff c.ss _ c.maxLimbs hdB hd'L
          (Or.inl (divCfg_disj_oc_v c c.nFacts v.toNat)) hOcV,
        by rw [decodeSbnAt_splice_disjoint fsV dst' dOff c.ss _ c.maxLimbs hdB hd'L
            (Or.inl (divCfg_disj_oc_v c c.nFacts v.toNat)) hOcV, hOcDecV],
        fun u hu => ?_⟩ (Nat.sub_lt_sub_left hvLt (hv1 ▸ Nat.lt_succ_self _))
      rw [hv1] at hu
      by_cases huv : u < v.toNat
      · have ⟨hwu, hdu⟩ := hDoneV u huv; have hdisj := divCfg_disj_v_lt c (id := c.nFacts) huv
        exact ⟨sbnSlotWf_splice_disjoint fsV dst' dOff c.ss _ c.maxLimbs hdB hd'L (Or.inl hdisj)
            hwu,
          by rw [decodeSbnAt_splice_disjoint fsV dst' dOff c.ss _ c.maxLimbs hdB hd'L (Or.inl hdisj)
              hwu]; exact hdu⟩
      · rw [eq_of_lt_succ_not_lt hu huv]
        exact ⟨sbnSlotWf_splice_self fsV dst' dOff c.maxLimbs c.ss c.hss hdB hd'L hd'Wf,
          by rw [decodeSbnAt_splice_self fsV dst' dOff c.maxLimbs c.ss c.hss hdB hd'L hd'Wf,
            hd'Dec, hsDec]⟩
    · have hvGe' : c.nVars ≤ v.toNat := hnvBv ▸ hvGe
      have hEWf : bnFactSlotsWf fsV c.nVars c.maxLimbs c.ss c.fstr c.nFacts := fun k hk => by
        match k with
        | 0 => simpa only [Nat.zero_mul, Nat.add_zero] using hDivV
        | 1 => simpa only [Nat.one_mul] using hOcV
        | u + 2 =>
          rw [Nat.add_comm u 2]
          exact (hDoneV u (Nat.lt_of_lt_of_le (Nat.lt_of_add_lt_add_right hk) hvGe')).1
      refine wp_eIdx (wp_eAdd_imm_tup (wp_store_array64 (i := 1) (addr_mul8_imm mPtr 1)
        (hms3L.symm ▸ by decide) (sep2_1 hmC) fun mF hmF => ?_))
      rw [wp_ret]; rw [hnfBv] at hmF
      have ⟨hms4L', hSame, hSp, hNf, hOff4⟩ := bn_meta_finish_set1 ms0 ms3 hms0L hms3L
        (hnfEq.symm ▸ Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_of_lt_of_le hnfLt c.hmf)) (by decide))
        hms3Pres
      have ⟨hPresDec, hPresWf⟩ := bnFact_pres_of_lt_dst c fs fsV hfsVL
        (hfsL.symm ▸ le_of_add_le_left (divCfg_fact_bnd c hnfLt)) hLtV hfWfAll
      refine hOk _ fsV asC t0' t1' rem' mF hasC_V ht0'L ht1'L hrem'L
        (by dsimp only [Rc] at hmF; fperm hmF)
        ⟨hms4L', hfsVL, hSame, hSp, hNf, hOff4, hPresDec, fun i hi => by
          by_cases hlt : i < c.nFacts; · exact hPresWf i hlt
          · rw [eq_of_lt_succ_not_lt hi hlt]; exact hEWf,
        fun ctx hAll => (GrindScalarCoeff.bigNum c.nVars c.maxFacts 0 c.maxLimbs c.ss c.fstr
          c.cap c.astr).dvdtight_rule_holds ctx fs fsV idDvd idLe c.nFacts tVal (decodeSbnAt gXs 0)
          hgIntPos (by dsimp only [GrindScalarCoeff.bigNum, decodeBnFact]; rw [hkDvd]; rfl)
          (by dsimp only [GrindScalarCoeff.bigNum, decodeBnFact]; rw [hkLe]; rfl)
          (by dsimp only [GrindScalarCoeff.bigNum, decodeBnFact]; rw [hKV]; rfl)
          (hAll idDvd hidDvdLt) (hAll idLe hidLeLt) hgdDvd
          (fun u hu => by
            have hu' : u < c.nVars := hu; dsimp only [GrindScalarCoeff.bigNum, decodeBnFact]
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_map, List.getElem?_range hu']
            exact (hDoneV u (Nat.lt_of_lt_of_le hu' hvGe')).2)
          (fun u hu => by
            have hu' : u < c.nVars := hu; dsimp only [GrindScalarCoeff.bigNum, decodeBnFact]
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_map, List.getElem?_range hu']; exact hDvdV u hu')
          (by dsimp only [GrindScalarCoeff.bigNum, decodeBnFact]; rw [hOcDecV, hfs4OcDec])⟩
  · intro Jv hJv; rw [wp_jump]; dsimp only [vals, Arg.val]
    exact hJv (0#64, ()) m13 ⟨fs4, Nat.zero_le _, hfs4L, hm4Re, hfs4Lt, hfs4K, hfs4Div, hfs4Oc,
      rfl, fun _ hu => absurd hu (Nat.not_lt_zero _)⟩

/-! ## 3. Variable Loop, Divisibility Check & Top-Level `lia_dvdtight_bn_wp` -/

private def vLoopInv (c : DivCfg) (mPtr facts acc tmp0 tmp1 oneP tP gP remP : BitVec 64)
    (ms3 fs as0 oneXs tNeg gXs : List (BitVec 64)) (R : Mem 64 → Prop)
    (idDvd idLe : Nat) (tVal : Int) (v : BitVec 64) (mV : Mem 64) : Prop :=
  ∃ asV t0V t1V remV : List (BitVec 64), v.toNat ≤ c.nVars ∧ asV.length = as0.length ∧
    t0V.length = c.tstr ∧ t1V.length = c.tstr ∧ remV.length = c.tstr ∧
    S10 mPtr facts acc tmp0 tmp1 tP gP remP oneP ms3 fs asV t0V t1V tNeg gXs remV oneXs R mV ∧
    (∀ u, u < v.toNat → decodeSbnAt gXs 0 ∣
      (decodeSbnAt fs (idLe * c.fstr + 1 + (2 + u) * c.ss) -
        tVal * decodeSbnAt fs (idDvd * c.fstr + 1 + (2 + u) * c.ss)))

private theorem lia_dvdtight_bn_after_kind {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hTrim : Γ.Has "bn_trim" bnTrimSpec) (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hSub : Γ.Has "bn_sub" bnSubSpec) (hDivMod : Γ.Has "bn_divmod" bnDivModSpec)
    (hAddS : Γ.Has "sbn_add_signed" sbnAddSignedSpec)
    (hMulAcc : Γ.Has "sbn_mul_acc" sbnMulAccSpec)
    (hFinMod : Γ.Has "sbn_finish_mod" sbnFinishModSpec) (c : DivCfg)
    {mPtr facts acc tmp0 tmp1 oneP tP gP remP nVarsBv nfBv maxLimbsBv ssBv fstrBv capBv
      bdvdBv bleBv gnBv : BitVec 64}
    {ms0 ms3 fs as0 t0 t1 tXs gXs t4 t5 : List (BitVec 64)}
    {R : Mem 64 → Prop} {m3 : Mem 64} {idDvd idLe : Nat}
    (hnvBv : nVarsBv.toNat = c.nVars) (hnfBv : nfBv = ms0.getD 1 0#64)
    (hnfEq : (ms0.getD 1 0#64).toNat = c.nFacts)
    (hmlBv : maxLimbsBv.toNat = c.maxLimbs) (hssBv : ssBv.toNat = c.ss)
    (hfstrBv : fstrBv.toNat = c.fstr) (hcapBv : capBv.toNat = c.cap)
    (hbdBv : bdvdBv.toNat = idDvd * c.fstr) (hblBv : bleBv.toNat = idLe * c.fstr)
    (hgnBv : gnBv = gXs.getD 1 0#64) (hidDvdLt : idDvd < c.nFacts) (hidLeLt : idLe < c.nFacts)
    (hidNe : idDvd ≠ idLe) (hnfLt : c.nFacts < c.maxFacts) (hms0L : ms0.length = 16)
    (hms3L : ms3.length = 16) (hms3Pres : ∀ k, k < 16 → k ≠ 10 → ms3.getD k 0#64 = ms0.getD k 0#64)
    (hfsL : fs.length = c.maxFacts * c.fstr) (has0L : as0.length = (c.nVars + 1) * c.astr)
    (ht0L : t0.length = c.tstr) (ht1L : t1.length = c.tstr) (htXsL : tXs.length = c.tstr)
    (hgL : gXs.length = c.tstr) (ht4L : t4.length = c.tstr) (ht5L : t5.length = c.tstr)
    (htWf : sbnSlotWf tXs 0 c.maxLimbs) (hgWf : sbnSlotWf gXs 0 c.maxLimbs)
    (hg0 : gXs.getD 0 0#64 = 0#64) (hgnPos : 0 < gnBv.toNat)
    (hkDvd : fs.getD (idDvd * c.fstr) 0#64 = 2#64) (hkLe : fs.getD (idLe * c.fstr) 0#64 = 0#64)
    (hfWfAll : ∀ i, i < c.nFacts → bnFactSlotsWf fs c.nVars c.maxLimbs c.ss c.fstr i)
    (hm3 : S10 mPtr facts acc tmp0 tmp1 tP gP remP oneP ms3 fs as0 t0 t1 tXs gXs t4 t5 R m3)
    (hFail : ∀ (fs' as' t0' t1' t' rm' o' : List (BitVec 64)) (m' : Mem 64),
      fs'.length = fs.length → as'.length = as0.length → t0'.length = c.tstr →
      t1'.length = c.tstr → t'.length = c.tstr → rm'.length = c.tstr → o'.length = c.tstr →
      S10 mPtr facts acc tmp0 tmp1 tP gP remP oneP ms3 fs' as' t0' t1' t' gXs rm' o' R m' →
      Q (0#64, ()) m')
    (hOk : ∀ (ms4 fsE asC t0' t1' t' rm' o' : List (BitVec 64)) (mF : Mem 64),
      asC.length = as0.length → t0'.length = c.tstr → t1'.length = c.tstr → t'.length = c.tstr →
      rm'.length = c.tstr → o'.length = c.tstr →
      S10 mPtr facts acc tmp0 tmp1 tP gP remP oneP ms4 fsE asC t0' t1' t' gXs rm' o' R mF →
      DvdOkMeta c ms0 ms3 ms4 fs fsE → Q (1#64, ()) mF) :
    wp Γ Q X (eAfterKind mPtr facts acc tmp0 tmp1 oneP tP gP remP
      nVarsBv nfBv maxLimbsBv ssBv fstrBv capBv bdvdBv bleBv gnBv) m3 := by
  have h2ss := divCfg_2_le_ss c; have h3t := divCfg_3_le_tstr c
  have h1LtMf : idDvd < c.maxFacts := Nat.lt_trans hidDvdLt hnfLt
  have h2LtMf : idLe < c.maxFacts := Nat.lt_trans hidLeLt hnfLt
  have ⟨_, hgnLe, _, _, _, hgDec0⟩ := decodeSbnAt_eq_of_wf gXs c.maxLimbs hgWf
  have hgnLe' : gnBv.toNat ≤ c.maxLimbs := hgnBv.symm ▸ hgnLe
  have ⟨hgMsb, hgMagPos, _⟩ := sbnSlot_msb_nz gXs c.maxLimbs hgWf (hgnBv ▸ hgnPos)
  let gMag := limbsVal ((gXs.drop 2).take gnBv.toNat)
  have hgVal : decodeSbnAt gXs 0 = Int.ofNat gMag := by
    rw [hgDec0]; have h0n : (gXs.getD 0 0#64).toNat = 0 := by rw [hg0]; rfl
    simp only [h0n, ↓reduceIte, gMag, hgnBv]
  have hgIntPos : (0 : Int) < decodeSbnAt gXs 0 :=
    hgVal.symm ▸ Int.ofNat_lt.mpr (by dsimp only [gMag]; rw [hgnBv]; exact hgMagPos)
  have fail3 : Q (0#64, ()) m3 :=
    hFail fs as0 t0 t1 tXs t4 t5 m3 rfl rfl ht0L ht1L htXsL ht4L ht5L hm3
  let dOff := idDvd * c.fstr + 1; let dSlotP := facts + bdvdBv * 8#64 + 1#64 * 8#64
  let dSl := (fs.drop dOff).take c.ss
  have hdBnd : dOff + c.ss ≤ fs.length := hfsL.symm ▸ divCfg_slot_d_bnd c h1LtMf
  have ⟨hdSlL, hdSlWf, hdSlDec⟩ := bn_slot_slice_wf_dec fs dOff c.maxLimbs c.ss c.hss hdBnd
    (by simpa only [dOff, Nat.zero_mul, Nat.add_zero] using
      hfWfAll idDvd hidDvdLt 0 (Nat.add_pos_right c.nVars (by decide)))
  obtain ⟨Gd, hDOut, _⟩ := bn_slice1_ex facts dSlotP fs dOff c.ss hdBnd
    (addr_slot_d facts bdvdBv _ hbdBv (divCfg_fact_lt40 c h1LtMf))
  let RD : Mem 64 → Prop := array64 gP gXs ⋆ array64 tmp0 t0 ⋆ array64 tmp1 t1 ⋆
    (array64 mPtr ms3 ⋆ array64 acc as0 ⋆ array64 tP tXs ⋆ array64 remP t4 ⋆
      array64 oneP t5 ⋆ Gd ⋆ R)
  have hmD : (array64 dSlotP dSl ⋆ array64 gP gXs ⋆ array64 tmp0 t0 ⋆ array64 tmp1 t1 ⋆
      (array64 mPtr ms3 ⋆ array64 acc as0 ⋆ array64 tP tXs ⋆ array64 remP t4 ⋆
      array64 oneP t5 ⋆ Gd ⋆ R)) m3 := by dsimp only [S10] at hm3; rw [hDOut] at hm3; fperm hm3
  clear hm3; dsimp only [eAfterKind]; apply wp_eSlotD
  have hd0 : 0 < dSl.length := hdSlL.symm ▸ Nat.lt_of_lt_of_le (by decide) h2ss
  have hd1 : 1 < dSl.length := hdSlL.symm ▸ Nat.lt_of_lt_of_le (by decide) h2ss
  refine wp_load_idx (xs := dSl) (R := RD) (idx := 0) rfl hd0 (by fperm hmD) <|
    wp_ne_imm_jnz (fun _ => fail3) fun hdNeg0 =>
    wp_load_idx (xs := dSl) (R := RD) (idx := 1) rfl hd1 (by fperm hmD) <|
    wp_eq_imm_jnz (fun _ => fail3) fun hdnNe =>
    wp_eIdx_tup (wp_load_idx (xs := dSl) (R := RD) (idx := 1) rfl hd1 (by fperm hmD) ?_)
  have ⟨_, hdnLe, _, _, _, hdDec0⟩ := decodeSbnAt_eq_of_wf dSl c.maxLimbs hdSlWf
  let dMag := limbsVal ((dSl.drop 2).take (dSl.getD 1 0#64).toNat)
  have hgnTstr : gnBv.toNat ≤ c.tstr :=
    Nat.le_trans hgnLe' (Nat.le_trans (Nat.le_add_right _ 2) c.hmlTstr)
  have hdnTstr : (dSl.getD 1 0#64).toNat ≤ c.tstr :=
    Nat.le_trans hdnLe (Nat.le_trans (Nat.le_add_right _ 2) c.hmlTstr)
  refine bn_divmod_slots_wp hDivMod (bv64_pos_of_ne0 hdnNe) hgnPos
    (hdSlL.symm ▸ c.hss.symm ▸ Nat.add_comm 2 c.maxLimbs ▸ Nat.add_le_add_left hdnLe 2)
    (hgL.symm ▸ Nat.le_trans (Nat.add_comm 2 gnBv.toNat ▸ Nat.add_le_add_right hgnLe' 2) c.hmlTstr)
    (ht0L.symm ▸ hdnTstr) (ht1L.symm ▸ hgnTstr) (hgnBv.symm ▸ hgMsb) hmD
    fun t01 t11 m4 ht01 ht11 _ hrV hm4 => ?_
  have ht01C := ht01.trans ht0L; have ht11C := ht11.trans ht1L
  have hm4Re : S10 mPtr facts acc tmp0 tmp1 tP gP remP oneP ms3 fs as0 t01 t11 tXs gXs t4 t5 R m4 :=
    by dsimp only [S10]; simp only [arg_val_var] at hm4; rw [hDOut]; fperm hm4
  clear hmD hm4
  apply bn_trim_wp hTrim (xs := t11) (R := array64 mPtr ms3 ⋆ array64 facts fs ⋆ array64 acc as0 ⋆
      array64 tmp0 t01 ⋆ array64 tP tXs ⋆ array64 gP gXs ⋆ array64 remP t4 ⋆ array64 oneP t5 ⋆ R)
    (ht11C.symm ▸ hgnTstr) (by fperm hm4Re)
  refine wp_ne_imm_jnz (fun _ => hFail fs as0 t01 t11 tXs t4 t5 m4 rfl rfl ht01C ht11C
    htXsL ht4L ht5L hm4Re) fun hTrim0 => ?_
  have hdRem0 := mod_eq0_of_trim0 t11 gnBv.toNat dMag gMag
    (Nat.le_trans hgnLe' c.hml64) (ht11C.symm ▸ hgnTstr) hrV hTrim0
  have hgdDvd : decodeSbnAt gXs 0 ∣ decodeSbnAt fs dOff := by
    have h0d : (dSl.getD 0 0#64).toNat = 0 := by rw [hdNeg0]; rfl
    rw [hgVal, ← hdSlDec, hdDec0]; simp only [h0d, ↓reduceIte]
    refine ⟨Int.ofNat (dMag / gMag), ?_⟩
    have hdm : gMag * (dMag / gMag) = dMag := by
      have h1 := Nat.div_add_mod dMag gMag; rw [hdRem0, Nat.add_zero] at h1; exact h1
    change (dMag : Int) = (gMag : Int) * ((dMag / gMag : Nat) : Int); rw [← Int.natCast_mul, hdm]
  let tVal := decodeSbnAt tXs 0
  refine wp_join_unit _ _ (fun mN => ∃ tNeg : List (BitVec 64), tNeg.length = c.tstr ∧
    sbnSlotWf tNeg 0 c.maxLimbs ∧ decodeSbnAt tNeg 0 = -tVal ∧
    S10 mPtr facts acc tmp0 tmp1 tP gP remP oneP ms3 fs as0 t01 t11 tNeg gXs t4 t5 R mN) ?_ ?_
  · rintro mN ⟨tNeg, htNegL, htNegWf, htNegV, hmN⟩
    have hbdLt40 := divCfg_fact_lt40 c h1LtMf; have hblLt40 := divCfg_fact_lt40 c h2LtMf
    refine wp_store_at (idx := 0) rfl (ht5L.symm ▸ Nat.lt_of_lt_of_le (by decide) h3t)
      (p_m10_8.mp hmN) fun m5 hm5 =>
      wp_store_at (idx := 1) rfl (set_lt (ht5L.symm ▸ Nat.lt_of_lt_of_le (by decide) h3t)) hm5
      fun m6 hm6 => wp_store_at (idx := 2) rfl
        (set_lt (set_lt (ht5L.symm ▸ Nat.lt_of_lt_of_le (by decide) h3t))) hm6 fun m7 hm7 => ?_
    let oneXs := ((t5.set 0 0#64).set 1 1#64).set 2 1#64
    have honeL : oneXs.length = c.tstr := len_set (len_set (len_set ht5L))
    have ⟨honeWf, honeV⟩ := sbnSlotWf_u64_pos t5 1#64 c.maxLimbs c.hml1 (ht5L.symm ▸ c.hmlTstr)
      (by decide)
    clear hm5 hm6 hmN
    refine wp_loop_tup _ _ (fun x mV => vLoopInv c mPtr facts acc tmp0 tmp1 oneP tP gP remP ms3 fs
      as0 oneXs tNeg gXs R idDvd idLe tVal x.1 mV) (fun ⟨v, ()⟩ => c.nVars - v.toNat) ?_ ?_
    · rintro ⟨v, ⟨⟩⟩ mV ⟨asV, t0V, t1V, remV, hvLe, hasVL, ht0VL, ht1VL, hremVL, hmV, hDvdV⟩
      intro Jv hJv; refine wp_ult_jnz (fun hvLt' => ?_) (fun hvGe => ?_)
      · have hvLt : v.toNat < c.nVars := hnvBv ▸ hvLt'
        have hv4096 : v.toNat ≤ 4096 := Nat.le_trans (Nat.le_of_lt hvLt) c.hnv
        refine wp_zero_acc hcapBv c.hcapLe (hasVL.symm ▸ has0L.symm ▸ divCfg_2cap_le_as c)
          (p_m10_3 hmV) fun a2 m9 ha2L' haccWf hacc0 hm9 => ?_
        apply wp_eSlotV; apply wp_eSlotV
        let off2 := idLe * c.fstr + 1 + (2 + v.toNat) * c.ss
        let off1 := idDvd * c.fstr + 1 + (2 + v.toNat) * c.ss
        have hdisj : off2 + c.ss ≤ off1 ∨ off1 + c.ss ≤ off2 := by
          simpa only [off1, off2, Nat.add_assoc] using bn_disj_fact_slots idDvd idLe c.fstr
            (1 + (2 + v.toNat) * c.ss) c.ss hidNe
            (Nat.add_assoc 1 _ c.ss ▸ divCfg_slot_v_in_fstr c hvLt)
        let a2P := facts + bleBv * 8#64 + 1#64 * 8#64 + (2#64 + v) * ssBv * 8#64
        let a1P := facts + bdvdBv * 8#64 + 1#64 * 8#64 + (2#64 + v) * ssBv * 8#64
        have h2Bnd : off2 + c.ss ≤ fs.length := hfsL.symm ▸ divCfg_slot_v_bnd c h2LtMf hvLt
        have h1Bnd : off1 + c.ss ≤ fs.length := hfsL.symm ▸ divCfg_slot_v_bnd c h1LtMf hvLt
        obtain ⟨Gf, hOut⟩ := bn_slice2_ne_ex facts a2P a1P fs off2 off1 c.ss hdisj h2Bnd h1Bnd
          (addr_slot_v facts bleBv ssBv v _ c.ss hblBv hssBv hblLt40 c.hssLe hv4096)
          (addr_slot_v facts bdvdBv ssBv v _ c.ss hbdBv hssBv hbdLt40 c.hssLe hv4096)
        have hv2Lt : 2 + v.toNat < c.nVars + 2 :=
          Nat.add_comm 2 c.nVars ▸ Nat.add_lt_add_left hvLt 2
        have ⟨hs2L, hs2Wf, hs2Dec⟩ := bn_slot_slice_wf_dec fs off2 c.maxLimbs c.ss c.hss h2Bnd
          (hfWfAll idLe hidLeLt (2 + v.toNat) hv2Lt)
        have ⟨hs1L, hs1Wf, hs1Dec⟩ := bn_slot_slice_wf_dec fs off1 c.maxLimbs c.ss c.hss h1Bnd
          (hfWfAll idDvd hidDvdLt (2 + v.toNat) hv2Lt)
        clear hmV
        refine lia_dvdtight_bn_acc_mod_pair hMulAcc hFinMod c (R := array64 mPtr ms3 ⋆ Gf ⋆ R)
          hcapBv ((ha2L'.trans hasVL).trans has0L) haccWf hacc0 honeL htNegL hgL hremVL ht0VL ht1VL
          hs2L hs1L honeWf honeV htNegWf htNegV hgWf hs2Wf hs1Wf (p_acc_v_in (hOut ▸ hm9))
          (fun as' rm' t0' t1' m' hal hrm h0 h1 hm' => hFail fs as' t0' t1' tNeg rm' oneXs m' rfl
            ((hal.trans ha2L').trans hasVL) h0 h1 htNegL hrm honeL
            (by dsimp only [S10]; exact hOut.symm ▸ p_acc_v_out hm')) ?_
        intro as' rem' t0' t1' m10 has'L hrem'L ht0'L ht1'L hrem'Wf hrem'V hm10
        have has'_0 : as'.length = as0.length := (has'L.trans ha2L').trans hasVL
        have hm10Re : S10 mPtr facts acc tmp0 tmp1 tP gP remP oneP ms3 fs as' t0' t1' tNeg gXs rem'
            oneXs R m10 := by dsimp only [S10]; exact hOut.symm ▸ p_acc_v_out hm10
        clear hm9 hm10
        refine wp_load_idx (idx := 1) rfl (hrem'L.symm ▸ Nat.lt_of_lt_of_le (by decide) h3t)
          (p_m10_7 hm10Re) <| wp_ne_imm_jnz (fun _ => hFail fs as' t0' t1' tNeg rem' oneXs m10 rfl
            has'_0 ht0'L ht1'L htNegL hrem'L honeL hm10Re) fun hr0Bv => ?_
        have hmod0 : (decodeSbnAt fs off2 - tVal * decodeSbnAt fs off1).emod
            (decodeSbnAt gXs 0) = 0 := by
          rw [← hs2Dec, ← hs1Dec, ← hrem'V]
          exact sbnSlot_zero_dec rem' c.maxLimbs hrem'Wf (by rw [hr0Bv]; rfl)
        have hv1 : (v + 1#64).toNat = v.toNat + 1 :=
          bv64_add1_toNat v (Nat.lt_of_le_of_lt (Nat.succ_le_succ hv4096) (by decide))
        refine wp_eAdd_imm_tup ?_; rw [wp_jump]; dsimp only [vals, Arg.val]
        refine hJv (v + 1#64, ()) m10 ⟨as', t0', t1', rem', hv1 ▸ hvLt, has'_0, ht0'L, ht1'L,
          hrem'L, hm10Re, fun u hu => ?_⟩ (Nat.sub_lt_sub_left hvLt (hv1 ▸ Nat.lt_succ_self _))
        rw [hv1] at hu
        by_cases huv : u < v.toNat; · exact hDvdV u huv
        · rw [eq_of_lt_succ_not_lt hu huv]; exact dvd_of_emod_zero hmod0
      · clear hm7; have hvGe' : c.nVars ≤ v.toNat := hnvBv ▸ hvGe
        exact lia_dvdtight_bn_post_v hCopy hSub hAddS hMulAcc hFinMod c
          (asV := asV) (t0V := t0V) (t1V := t1V) (remV := remV) (R := R) hnvBv hnfBv hnfEq hmlBv
          hssBv hfstrBv hcapBv hbdBv hblBv hgnBv hidDvdLt hidLeLt hidNe hnfLt hms0L hms3L hms3Pres
          hfsL (hasVL.trans has0L) ht0VL ht1VL honeL htNegL hgL hremVL honeWf honeV htNegWf htNegV
          hgWf hg0 hgIntPos hkDvd hkLe hgdDvd hfWfAll
          (fun u hu => hDvdV u (Nat.lt_of_lt_of_le hu hvGe')) (p_m10_rot6.mp hmV)
          (fun fs' as' t0' t1' rm' m' hfl hal h0 h1 hrm hm' => hFail fs' as' t0' t1' tNeg rm' oneXs
            m' hfl (hal.trans hasVL) h0 h1 htNegL hrm honeL (p_m10_rot6.mpr hm'))
          (fun ms4 fsE asC t0' t1' rm' mF hasCL ht0' ht1' hrm' hmF hok => hOk ms4 fsE asC t0' t1'
            tNeg rm' oneXs mF (hasCL.trans hasVL) ht0' ht1' htNegL hrm' honeL
            (p_m10_rot6.mpr hmF) hok)
    · intro Jv hJv; rw [wp_jump]; dsimp only [vals, Arg.val]
      exact hJv (0#64, ()) m7 ⟨as0, t01, t11, t4, Nat.zero_le _, rfl, ht01C, ht11C, ht4L,
        p_m10_8.mpr hm7, fun _ hu => absurd hu (Nat.not_lt_zero _)⟩
  · intro Jneg hJneg
    have ht0Lt : 0 < tXs.length := htXsL.symm ▸ Nat.lt_of_lt_of_le (by decide) h3t
    have ht1Lt : 1 < tXs.length := htXsL.symm ▸ Nat.lt_of_lt_of_le (by decide) h3t
    refine wp_load_idx (idx := 1) rfl ht1Lt (p_m10_5.mp hm4Re) (wp_jnz_ugt (fun htPos => ?_)
      (fun htLe0 => ?_))
    · dsimp only [Arg.val] at htPos
      refine wp_eIdx (wp_load_idx (idx := 0) rfl ht0Lt (p_m10_5.mp hm4Re) <|
        wp_eXor_imm_tup (wp_store_array64 (i := 0) (addr_mul8_imm tP 0) ht0Lt (p_m10_5.mp hm4Re)
          fun m5 hm5 => ?_))
      rw [wp_jump]; have ⟨hl, hwf, hdec⟩ := sbn_slot_neg_xor1 tXs c.maxLimbs htWf htPos
      exact hJneg m5 ⟨_, hl.trans htXsL, hwf, hdec, p_m10_5.mpr hm5⟩
    · dsimp only [Arg.val] at htLe0; rw [wp_jump]
      have htv0 : tVal = 0 := sbnSlot_zero_dec tXs c.maxLimbs htWf (Nat.eq_zero_of_le_zero htLe0)
      exact hJneg m4 ⟨tXs, htXsL, htWf, by change tVal = -tVal; rw [htv0]; rfl, hm4Re⟩

private theorem lia_dvdtight_bn_after_hdr {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hTrim : Γ.Has "bn_trim" bnTrimSpec) (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hSub : Γ.Has "bn_sub" bnSubSpec) (hDivMod : Γ.Has "bn_divmod" bnDivModSpec)
    (hRead : Γ.Has "sbn_read" sbnReadSpec) (hAddS : Γ.Has "sbn_add_signed" sbnAddSignedSpec)
    (hMulAcc : Γ.Has "sbn_mul_acc" sbnMulAccSpec)
    (hFinMod : Γ.Has "sbn_finish_mod" sbnFinishModSpec) (c : DivCfg)
    {cert cwords mPtr facts acc tmp tmp1P tSlot gSlot remSlot oneSlot idDvdBv idLeBv : BitVec 64}
    {cs ms ms1 fs as t0 t1 t2 t3 t4 t5 : List (BitVec 64)} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hcw : cwords.toNat = cs.length) (hcsLt : cs.length < 2 ^ 58)
    (hcnv : (ms.getD 0 0#64).toNat = c.nVars) (hcnf : (ms.getD 1 0#64).toNat = c.nFacts)
    (hcml : (ms.getD 5 0#64).toNat = c.maxLimbs) (hcss : (ms.getD 6 0#64).toNat = c.ss)
    (hcfstr : (ms.getD 7 0#64).toNat = c.fstr) (hccap : (ms.getD 8 0#64).toNat = c.cap)
    (hnfLt : c.nFacts < c.maxFacts) (hidDvdLt : idDvdBv.toNat < c.nFacts)
    (hidLeLt : idLeBv.toNat < c.nFacts) (hmsL : ms.length = 16) (hms1L : ms1.length = 16)
    (hms1Pres : ∀ k, k < 16 → k ≠ 10 → ms1.getD k 0#64 = ms.getD k 0#64)
    (hms1Off : (ms1.getD 10 0#64).toNat = (ms.getD 10 0#64).toNat + 2)
    (hoff2Le : (ms.getD 10 0#64).toNat + 2 ≤ cs.length)
    (hfsLC : fs.length = c.maxFacts * c.fstr) (hasLC : as.length = (c.nVars + 1) * c.astr)
    (ht0L : t0.length = c.tstr) (ht1L : t1.length = c.tstr) (ht2L : t2.length = c.tstr)
    (ht3L : t3.length = c.tstr) (ht4L : t4.length = c.tstr) (ht5L : t5.length = c.tstr)
    (hfWfC : ∀ i, i < c.nFacts → bnFactSlotsWf fs c.nVars c.maxLimbs c.ss c.fstr i)
    (hm1Sp : S10 mPtr facts acc tmp tmp1P tSlot gSlot remSlot oneSlot ms1 fs as t0 t1 t2 t3 t4 t5
      (array64 cert cs ⋆ R) m1)
    (hFailT : ∀ (ms' fs' as' a0 a1 a2 a3 a4 a5 : List (BitVec 64)) (m' : Mem 64),
      ms'.length = 16 → fs'.length = fs.length → as'.length = as.length → a0.length = c.tstr →
      a1.length = c.tstr → a2.length = c.tstr → a3.length = c.tstr → a4.length = c.tstr →
      a5.length = c.tstr → S10 mPtr facts acc tmp tmp1P tSlot gSlot remSlot oneSlot ms' fs' as'
        a0 a1 a2 a3 a4 a5 (array64 cert cs ⋆ R) m' → Q (0#64, ()) m')
    (hDone : ∀ (ms4 fsE asC t0' t1' t' g' rm' o' : List (BitVec 64)) (mF : Mem 64),
      asC.length = as.length → t0'.length = c.tstr → t1'.length = c.tstr → t'.length = c.tstr →
      g'.length = c.tstr → rm'.length = c.tstr → o'.length = c.tstr →
      (ms.getD 10 0#64).toNat ≤ (ms4.getD 10 0#64).toNat → (ms4.getD 10 0#64).toNat ≤ cs.length →
      S10 mPtr facts acc tmp tmp1P tSlot gSlot remSlot oneSlot ms4 fsE asC t0' t1' t' g' rm' o'
        (array64 cert cs ⋆ R) mF → DvdOkMeta c ms ms4 ms4 fs fsE → Q (1#64, ()) mF) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "sbn_read"
      (.var cert, .var cwords, .var mPtr, .var tSlot, .var (ms.getD 5 0#64), ()) fun r1 =>
      eJnz0 r1.fst <| Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "sbn_read"
        (.var cert, .var cwords, .var mPtr, .var gSlot, .var (ms.getD 5 0#64), ()) fun r2 =>
      eJnz0 r2.fst <| eLd gSlot 1#64 fun gn => eLd gSlot 0#64 fun g0 => eJnzNe0 g0 <| eJnz0 gn <|
      Expr.let_ (opMul (.var idDvdBv) (.var (ms.getD 7 0#64))) fun bdvd =>
      Expr.let_ (opMul (.var idLeBv) (.var (ms.getD 7 0#64))) fun ble =>
      Expr.let_ (opMul (.var bdvd.fst) (.imm 8)) fun p1 =>
      Expr.let_ (opAdd (.var facts) (.var p1.fst)) fun p2 =>
      Expr.load i64 (.var p2.fst) fun kd => Expr.let_ (opCmp .ne (.var kd) (.imm 2)) fun pkd =>
      Expr.jnz (.var pkd.fst) eDivRet0 <|
      Expr.let_ (opMul (.var ble.fst) (.imm 8)) fun p3 =>
      Expr.let_ (opAdd (.var facts) (.var p3.fst)) fun p4 =>
      Expr.load i64 (.var p4.fst) fun kl => eJnzNe0 kl <|
      eAfterKind mPtr facts acc tmp tmp1P oneSlot tSlot gSlot remSlot (ms.getD 0 0#64)
        (ms.getD 1 0#64) (ms.getD 5 0#64) (ms.getD 6 0#64) (ms.getD 7 0#64) (ms.getD 8 0#64)
        bdvd.fst ble.fst gn) m1 := by
  have htstr58 := divCfg_tstr_lt58 c; have h3t := divCfg_3_le_tstr c
  refine wp_sbn_read hRead ⟨cs, ms1, t2, array64 facts fs ⋆ array64 acc as ⋆ array64 tmp t0 ⋆
      array64 tmp1P t1 ⋆ array64 gSlot t3 ⋆ array64 remSlot t4 ⋆ array64 oneSlot t5 ⋆ R,
    hcw, hcsLt, hms1L, hms1Off.symm ▸ hoff2Le, hcml.symm ▸ c.hml1, hcml.symm ▸ c.hml64,
    hcml.symm ▸ ht2L.symm ▸ c.hmlTstr, ht2L.symm ▸ htstr58, p_sbn_rd1 hm1Sp, ?_⟩
  clear hm1Sp; intro r1 ms2 tXs m2 hr1 hms2L htXsL hm2 hRd1; have htXsLC := htXsL.trans ht2L
  refine wp_eq_imm_jnz (fun _ => hFailT ms2 fs as t0 t1 tXs t3 t4 t5 m2 hms2L rfl rfl ht0L ht1L
    htXsLC ht3L ht4L ht5L (p_sbn_rd2_out (p_sbn_rd12 hm2))) fun hr1Ne => ?_
  have ⟨hms2P1, hoff2Gt, hoff2Le', htWf⟩ := hRd1 (bv64_eq1 hr1 hr1Ne); rw [hcml] at htWf
  refine wp_sbn_read hRead ⟨cs, ms2, t3, array64 facts fs ⋆ array64 acc as ⋆ array64 tmp t0 ⋆
      array64 tmp1P t1 ⋆ array64 tSlot tXs ⋆ array64 remSlot t4 ⋆ array64 oneSlot t5 ⋆ R,
    hcw, hcsLt, hms2L, hoff2Le', hcml.symm ▸ c.hml1, hcml.symm ▸ c.hml64,
    hcml.symm ▸ ht3L.symm ▸ c.hmlTstr, ht3L.symm ▸ htstr58, p_sbn_rd12 hm2, ?_⟩
  clear hm2; intro r2 ms3 gXs m3 hr2 hms3L hgXsL hm3 hRd2; have hgXsLC := hgXsL.trans ht3L
  have hm3Re : S10 mPtr facts acc tmp tmp1P tSlot gSlot remSlot oneSlot ms3 fs as t0 t1 tXs gXs t4
      t5 (array64 cert cs ⋆ R) m3 := p_sbn_rd2_out hm3
  have fail3 : Q (0#64, ()) m3 := hFailT ms3 fs as t0 t1 tXs gXs t4 t5 m3 hms3L rfl rfl ht0L ht1L
    htXsLC hgXsLC ht4L ht5L hm3Re
  clear hm3; refine wp_eq_imm_jnz (fun _ => fail3) fun hr2Ne => ?_
  have ⟨hms3P2, hoff3Gt, hoff3Le, hgWf⟩ := hRd2 (bv64_eq1 hr2 hr2Ne); rw [hcml] at hgWf
  have hms3Pres : ∀ k, k < 16 → k ≠ 10 → ms3.getD k 0#64 = ms.getD k 0#64 :=
    fun k hk h10 => ((hms3P2 k hk h10).trans (hms2P1 k hk h10)).trans (hms1Pres k hk h10)
  refine wp_load_idx (idx := 1) rfl (hgXsLC.symm ▸ Nat.lt_of_lt_of_le (by decide) h3t)
    (p_m10_6 hm3Re) <| wp_load_idx (idx := 0) rfl (hgXsLC.symm ▸ Nat.lt_of_lt_of_le (by decide) h3t)
    (p_m10_6 hm3Re) <| wp_ne_imm_jnz (fun _ => fail3) fun hgNeg0 =>
    wp_eq_imm_jnz (fun _ => fail3) fun hgnNe => ?_
  have ⟨hbdBv, _, hbdBnd⟩ := bn_fact_base_bounds idDvdBv (ms.getD 7 0#64) c fs.length
    hcfstr (Nat.lt_trans hidDvdLt hnfLt) hfsLC
  have ⟨hblBv, _, hblBnd⟩ := bn_fact_base_bounds idLeBv (ms.getD 7 0#64) c fs.length
    hcfstr (Nat.lt_trans hidLeLt hnfLt) hfsLC
  have hfstrPos : 0 < c.fstr := c.hfstr.symm ▸ Nat.add_pos_left (by decide) _
  refine wp_eMul_tup (wp_eMul_tup (wp_load_var_idx (idx := idDvdBv.toNat * c.fstr) hbdBv
    (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hfstrPos) hbdBnd) (p_m10_2 hm3Re) <|
    wp_ne_imm_jnz (fun _ => fail3) fun hkDvd =>
    wp_load_var_idx (idx := idLeBv.toNat * c.fstr) hblBv
      (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hfstrPos) hblBnd) (p_m10_2 hm3Re) <|
    wp_ne_imm_jnz (fun _ => fail3) fun hkLe => ?_))
  have hidNe : idDvdBv.toNat ≠ idLeBv.toNat := fun heq => by
    rw [heq, hkLe] at hkDvd; exact absurd hkDvd (by decide)
  have hoff1Le3 : (ms.getD 10 0#64).toNat ≤ (ms3.getD 10 0#64).toNat :=
    Nat.le_trans (Nat.le_add_right _ 2)
      (hms1Off ▸ Nat.le_trans (Nat.le_of_lt hoff2Gt) (Nat.le_of_lt hoff3Gt))
  exact lia_dvdtight_bn_after_kind hTrim hCopy hSub hDivMod hAddS hMulAcc hFinMod c
    (R := array64 cert cs ⋆ R) hcnv rfl hcnf hcml hcss hcfstr hccap
    hbdBv hblBv rfl hidDvdLt hidLeLt hidNe hnfLt hmsL hms3L hms3Pres hfsLC hasLC ht0L ht1L htXsLC
    hgXsLC ht4L ht5L htWf hgWf hgNeg0 (bv64_pos_of_ne0 hgnNe) hkDvd hkLe hfWfC hm3Re
    (fun fs' as' t0' t1' t' rm' o' m' hfl hal h0 h1 ht' hrm ho hm' =>
      hFailT ms3 fs' as' t0' t1' t' gXs rm' o' m' hms3L hfl hal h0 h1 ht' hgXsLC hrm ho hm')
    (fun ms4 fsE asC t0' t1' t' rm' o' mF hasCL ht0' ht1' ht' hrm' ho' hmF hok =>
      hDone ms4 fsE asC t0' t1' t' gXs rm' o' mF hasCL ht0' ht1' ht' hgXsLC hrm' ho'
        (hok.2.2.2.2.2.1.symm ▸ hoff1Le3) (hok.2.2.2.2.2.1.symm ▸ hoff3Le) hmF
        ⟨hok.1, hok.2.1, hok.2.2.1, hok.2.2.2.1, hok.2.2.2.2.1, rfl, hok.2.2.2.2.2.2⟩)

/-- WP soundness of `lia_dvdtight_bn(cert, cwords, meta, facts, acc, tmp)`. -/
public theorem lia_dvdtight_bn_wp (Γ : Env)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec) (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hSub : Γ.Has "bn_sub" bnSubSpec) (hDivMod : Γ.Has "bn_divmod" bnDivModSpec)
    (hRead : Γ.Has "sbn_read" sbnReadSpec) (hAddS : Γ.Has "sbn_add_signed" sbnAddSignedSpec)
    (hMulAcc : Γ.Has "sbn_mul_acc" sbnMulAccSpec)
    (hFinMod : Γ.Has "sbn_finish_mod" sbnFinishModSpec) :
    ∀ xs m Q X, liaStepBnAccSpec xs m Q X → Func.wp Γ lia_dvdtight_bn_body xs m Q X := by
  rintro ⟨cert, cwords, mPtr, facts, acc, tmp, ⟨⟩⟩ m Q X
    ⟨cs, ms, fs, as, ts, R, hcw, hcsLt, hCfg, hnfLe, hoffLe, hfsL, hasL, htsL, hfWfAll, hm, hQ⟩
  have hmsL : ms.length = 16 := hCfg.1
  obtain ⟨c, hcnv, hcnf, hcmf, hcml, hcss, hcfstr, hccap, hcastr⟩ := exists_divCfg ms hCfg
  have hFail0 : ∀ (ms' fs' as' ts' : List (BitVec 64)) (m' : Mem 64), ms'.length = 16 →
      fs'.length = fs.length → as'.length = as.length → ts'.length = ts.length →
      (array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fs' ⋆ array64 acc as' ⋆
        array64 tmp ts' ⋆ R) m' → Q (0#64, ()) m' := fun ms' fs' as' ts' m' hml hfl hal htl hm' =>
    hQ 0#64 ms' fs' as' ts' m' (Or.inl rfl) hml hfl hal htl hm' (fun h => absurd h (by decide))
  dsimp only [Func.wp, lia_dvdtight_bn_body]
  have hmsM : (array64 mPtr ms ⋆ (array64 cert cs ⋆ array64 facts fs ⋆ array64 acc as ⋆
      array64 tmp ts ⋆ R)) m := sep5_2 hm
  refine wp_ld_meta8 hmsM hmsL <|
    wp_uge_jnz (fun _ => hFail0 ms fs as ts m hmsL rfl rfl rfl hm) fun hnfLt0 => ?_
  have hnfLt : c.nFacts < c.maxFacts := hcnf ▸ hcmf ▸ hnfLt0
  have hoffLt58 : (ms.getD 10 0#64).toNat < 2 ^ 58 := Nat.lt_of_le_of_lt hoffLe hcsLt
  have hoff2Eq : (ms.getD 10 0#64 + 2#64).toNat = (ms.getD 10 0#64).toNat + 2 := by
    rw [BitVec.toNat_add, show (2#64 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_right hoffLt58 2) (by decide))]
  refine wp_eAdd_imm_tup (wp_ugt_jnz (fun _ => hFail0 ms fs as ts m hmsL rfl rfl rfl hm)
    fun hoff2Le0 => ?_)
  have hoff2Le : (ms.getD 10 0#64).toNat + 2 ≤ cs.length := hcw ▸ hoff2Eq ▸ hoff2Le0
  refine wp_load_var_idx rfl (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      (Nat.le_succ _)) hoff2Le) (sep5_1 hm) <| wp_eAdd_imm_tup (wp_load_var_idx
      (bv64_add1_toNat _ (Nat.lt_trans (Nat.succ_lt_succ hoffLt58) (by decide))) hoff2Le
      (sep5_1 hm) <| wp_eIdx_tup (wp_eAdd_imm_tup (wp_store_array64 (i := 10)
      (addr_mul8_imm mPtr 10) (hmsL.symm ▸ by decide) hmsM fun m1 hm1 => ?_)))
  have hfail1 : Q (0#64, ()) m1 := hFail0 _ fs as ts m1 (len_set hmsL) rfl rfl rfl (by fperm hm1)
  refine wp_uge_jnz (fun _ => hfail1) fun hidDvdLt0 =>
    wp_uge_jnz (fun _ => hfail1) fun hidLeLt0 => ?_
  have ⟨hms1Pres, hms1Off⟩ := meta_set10_props ms 2 (by decide) hmsL
    (Nat.lt_trans (Nat.add_lt_add_right hoffLt58 2) (by decide))
  let capBv := ms.getD 8 0#64
  obtain ⟨t0, t1, t2, t3, t4, t5, ht0L', ht1L', ht2L', ht3L', ht4L', ht5L', hTmpSp⟩ :=
    bn_tmp_split6_ptrs tmp capBv ts c.cap hccap.symm c.hcapLe (by rw [htsL, ← hccap])
  have hRejoin : ∀ {P : Prop} (ms' fs' as' a0 a1 a2 a3 a4 a5 : List (BitVec 64)) (m' : Mem 64),
      a0.length = c.tstr → a1.length = c.tstr → a2.length = c.tstr → a3.length = c.tstr →
      a4.length = c.tstr → a5.length = c.tstr →
      S10 mPtr facts acc tmp (tmp + (capBv + 2#64) * 8#64) (tmp + (2#64 * (capBv + 2#64)) * 8#64)
        (tmp + (3#64 * (capBv + 2#64)) * 8#64) (tmp + (4#64 * (capBv + 2#64)) * 8#64)
        (tmp + (5#64 * (capBv + 2#64)) * 8#64) ms' fs' as' a0 a1 a2 a3 a4 a5
        (array64 cert cs ⋆ R) m' →
      (∀ ts' : List (BitVec 64), ts'.length = ts.length → (array64 cert cs ⋆ array64 mPtr ms' ⋆
        array64 facts fs' ⋆ array64 acc as' ⋆ array64 tmp ts' ⋆ R) m' → P) → P :=
    fun ms' fs' as' a0 a1 a2 a3 a4 a5 m' h0 h1 h2 h3 h4 h5 hm' k => by
    obtain ⟨ts', hts', hm''⟩ := bn_tmp_rejoin6_ptrs tmp capBv a0 a1 a2 a3 a4 a5 c.cap ts.length
      (m := m') hccap.symm c.hcapLe (by rw [htsL, ← hccap]) (h0.trans c.htstr) (h1.trans c.htstr)
      (h2.trans c.htstr) (h3.trans c.htstr) (h4.trans c.htstr) (h5.trans c.htstr)
      (F := array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fs' ⋆ array64 acc as' ⋆ R)
      (p_rejoin_in hm')
    exact k ts' hts' (p_rejoin_out hm'')
  have hm1Sp : S10 mPtr facts acc tmp (tmp + (capBv + 2#64) * 8#64)
      (tmp + (2#64 * (capBv + 2#64)) * 8#64) (tmp + (3#64 * (capBv + 2#64)) * 8#64)
      (tmp + (4#64 * (capBv + 2#64)) * 8#64) (tmp + (5#64 * (capBv + 2#64)) * 8#64)
      (ms.set 10 (ms.getD 10 0#64 + 2#64)) fs as t0 t1 t2 t3 t4 t5 (array64 cert cs ⋆ R) m1 := by
    rw [hTmpSp] at hm1; dsimp only [S10]; clear hm hmsM hfail1; fperm hm1
  clear hm hmsM hm1 hfail1 hTmpSp
  exact lia_dvdtight_bn_after_hdr hTrim hCopy hSub hDivMod hRead hAddS hMulAcc hFinMod c
    hcw hcsLt hcnv.symm hcnf.symm hcml.symm hcss.symm hcfstr.symm hccap.symm
    hnfLt (hcnf ▸ hidDvdLt0) (hcnf ▸ hidLeLt0) hmsL (len_set hmsL) hms1Pres hms1Off hoff2Le
    (by rw [hfsL, ← hcmf, ← hcfstr]) (by rw [hasL, ← hcnv, ← hcastr]) (ht0L'.trans c.htstr.symm)
    (ht1L'.trans c.htstr.symm) (ht2L'.trans c.htstr.symm) (ht3L'.trans c.htstr.symm)
    (ht4L'.trans c.htstr.symm) (ht5L'.trans c.htstr.symm)
    (by rw [hcnv, hcnf, hcml, hcss, hcfstr]; exact hfWfAll) hm1Sp
    (fun ms' fs' as' a0 a1 a2 a3 a4 a5 m' hml hfl hal h0 h1 h2 h3 h4 h5 hm' =>
      hRejoin ms' fs' as' a0 a1 a2 a3 a4 a5 m' h0 h1 h2 h3 h4 h5 hm' fun ts' hts' hm'' =>
        hFail0 ms' fs' as' ts' m' hml hfl hal hts' hm'')
    (fun ms4 fsE asC t0' t1' t' g' rm' o' mF hasCL ht0' ht1' ht' hg' hrm' ho' hge hle hmF hok =>
      hRejoin ms4 fsE asC t0' t1' t' g' rm' o' mF ht0' ht1' ht' hg' hrm' ho' hmF
        fun ts' hts' hmF' =>
        hQ 1#64 ms4 fsE asC ts' mF (Or.inr rfl) hok.1 hok.2.1 hasCL hts' hmF' fun _ =>
          ⟨hok.2.2.1, hok.2.2.2.1, hok.2.2.2.2.1, by rw [← hcnf, ← hcmf]; exact hnfLt, hge, hle,
            by rw [← hcnv, ← hcnf, ← hcss, ← hcfstr]; exact hok.2.2.2.2.2.2.1,
            by rw [← hcnv, ← hcnf, ← hcml, ← hcss, ← hcfstr]; exact hok.2.2.2.2.2.2.2.1,
            by rw [← hcnv, ← hcnf, ← hcss, ← hcfstr]; exact hok.2.2.2.2.2.2.2.2⟩)

end LeanQbe.T.Examples.GrindCheckers.Cutsat
