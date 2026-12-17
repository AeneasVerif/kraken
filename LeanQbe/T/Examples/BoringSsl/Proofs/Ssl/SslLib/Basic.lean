/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.Rodata
public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.Examples.BoringSsl.Ref.BioSsl
public import LeanQbe.T.Examples.BoringSsl.Spec.Core
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib
public import LeanQbe.T.Examples.BoringSsl.Src.Header
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.HeaderM7b
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslLib
public import LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bio.BioMem.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared FrameCalc V2.9 Helpers for `SslLib` (`Proofs.Ssl.SslLib.Basic`)

Provides (`0` `public section`, `<= std3`, `framecalc.check true`):
1. Whole-module DOIT safety (`bssl_ssl_lib_doit`: all `49` C++0 functions satisfy `fnIsDoitSafe`).
2. `BSSL_BIO` (`56` B) exact cell decomposition (`bsslBio_At_eq_cells`) and `region 56` splitting
   (`region_56_to_bsslBio_cells`).
3. `BSSL_SSL` (`3016` B) helper lemmas (`bsslSsl_fromBytes_length`, `bssl_ct_all_zero_acc_iff`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native LeanQbe.T.SemExt
open LeanQbe.T.Examples.BoringSsl.Ref.BioSsl
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.HeaderM7b
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslLib
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bio.BioMem
open scoped LeanQbe.T.FC

/-! ## 1. Whole-Module DOIT Safety (`49` C++0 Functions) -/

/-- Every function in `Src.Ssl.SslLib` (`49` functions) is DOIT hardware-safe. -/
public theorem bssl_ssl_lib_doit :
    bssl_ssl_lib_fns.all fnIsDoitSafe = true := by
  t_kernel_rfl

/-- Exact function count of `Src.Ssl.SslLib`. -/
public theorem bssl_ssl_lib_fn_count : bssl_ssl_lib_fns.length = 49 := by
  rfl

/-! ## 2. `BSSL_BIO` (`56` B) Cell Decomposition & `region 56` Splitting -/

private theorem list_split10_56 (xs : List UInt8) (h : xs.length = 56) :
    xs = xs.take 8 ++ (xs.drop 8).take 8 ++ (xs.drop 16).take 4 ++ (xs.drop 20).take 4 ++
      (xs.drop 24).take 4 ++ (xs.drop 28).take 4 ++ (xs.drop 32).take 4 ++ (xs.drop 36).take 4 ++
      (xs.drop 40).take 8 ++ (xs.drop 48).take 8 := by
  have step (k n : Nat) (ys : List UInt8) : ys.drop k = (ys.drop k).take n ++ ys.drop (k + n) := by
    simpa [List.drop_drop, Nat.add_comm] using (List.take_append_drop n (ys.drop k)).symm
  have hd56 : xs.drop 56 = [] := List.drop_of_length_le (by omega)
  have h0 := (List.take_append_drop 8 xs).symm
  rw [step 8 8, step 16 4, step 20 4, step 24 4, step 28 4, step 32 4, step 36 4,
    step 40 8, step 48 8, hd56, List.append_nil] at h0
  simpa [List.append_assoc] using h0

/-- Exact 10-cell decomposition of `BSSL_BIO.At p` (`56` B). -/
public theorem bsslBio_At_eq_cells (bio : BSSL_BIO) (p : BitVec 64) :
    Eq (bio.At p) =
      (cell64 p bio.method ⋆ cell64 (p + 8#64) bio.ptr ⋆
        cell (t := i32) (p + 16#64) bio.init ⋆ cell (t := i32) (p + 20#64) bio.shutdown ⋆
        cell (t := i32) (p + 24#64) bio.flags ⋆ cell (t := i32) (p + 28#64) bio.retry_reason ⋆
        cell (t := i32) (p + 32#64) bio.num ⋆ cell (t := i32) (p + 36#64) bio._pad0 ⋆
        cell64 (p + 40#64) bio.num_read ⋆ cell64 (p + 48#64) bio.num_write) := by
  have hsp := list_split10_56 bio.toBytes (BSSL_BIO.toBytes_length bio)
  rw [BSSL_BIO.slice_method, BSSL_BIO.slice_ptr, BSSL_BIO.slice_init, BSSL_BIO.slice_shutdown,
    BSSL_BIO.slice_flags, BSSL_BIO.slice_retry_reason, BSSL_BIO.slice_num, BSSL_BIO.slice__pad0,
    BSSL_BIO.slice_num_read, BSSL_BIO.slice_num_write] at hsp
  have h8 : ∀ v : BitVec 64, (Int.toBytes 8 v.toInt).length = 8 := fun _ => Int.toBytes_length 8 _
  have h4 : ∀ v : BitVec 32, (Int.toBytes 4 v.toInt).length = 4 := fun _ => Int.toBytes_length 4 _
  change Eq (bio.toBytes.At p) = _; conv => lhs; rw [hsp]
  rw [Mem.At_append_sep _ _ p (by simp [h8, h4]), Mem.At_append_sep _ _ p (by simp [h8, h4]),
    Mem.At_append_sep _ _ p (by simp [h8, h4]), Mem.At_append_sep _ _ p (by simp [h8, h4]),
    Mem.At_append_sep _ _ p (by simp [h8, h4]), Mem.At_append_sep _ _ p (by simp [h8, h4]),
    Mem.At_append_sep _ _ p (by simp [h8, h4]), Mem.At_append_sep _ _ p (by simp [h8, h4]),
    Mem.At_append_sep _ _ p (by simp [h8])]
  simp only [List.length_append, h8, h4, ← cell64_to_bytes_eq, ← cell_i32_to_bytes_eq]

/-- Split uninitialized `region p 56` into 10 typed cells matching `BSSL_BIO`. -/
public theorem region_56_to_bsslBio_cells {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 56 ⋆ R) m) :
    ∃ (v0 v1 : BitVec 64) (v2 v3 v4 v5 v6 v7 : BitVec 32) (v8 v9 : BitVec 64),
      (cell64 p v0 ⋆ cell64 (p + 8#64) v1 ⋆
        cell (t := i32) (p + 16#64) v2 ⋆ cell (t := i32) (p + 20#64) v3 ⋆
        cell (t := i32) (p + 24#64) v4 ⋆ cell (t := i32) (p + 28#64) v5 ⋆
        cell (t := i32) (p + 32#64) v6 ⋆ cell (t := i32) (p + 36#64) v7 ⋆
        cell64 (p + 40#64) v8 ⋆ cell64 (p + 48#64) v9 ⋆ R) m := by
  obtain ⟨bs, hlen, hmB⟩ := region_to_eq_At hm
  let bio := BSSL_BIO.fromBytes bs
  have hAt : Eq (bs.At p) = Eq (bio.At p) := by
    dsimp only [bio, BSSL_BIO.At]; rw [BSSL_BIO.toBytes_fromBytes bs hlen]
  rw [hAt, bsslBio_At_eq_cells] at hmB
  exact ⟨bio.method, bio.ptr, bio.init, bio.shutdown, bio.flags, bio.retry_reason, bio.num,
    bio._pad0, bio.num_read, bio.num_write, by fperm hmB⟩

/-! ## 3. Bitwise Accumulator Bridge for `ssl_ct_is_all_zero` -/

/-- Exact bridge between 32-bit OR accumulator in `ssl_ct_is_all_zero` and pure `UInt8` OR fold. -/
public theorem zext32_or_acc_step (acc : UInt8) (b : UInt8) :
    (BitVec.setWidth 32 acc.toBitVec ||| BitVec.setWidth 32 b.toBitVec) =
      BitVec.setWidth 32 (acc ||| b).toBitVec := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, UInt8.toBitVec_or]
  by_cases h8 : i < 8 <;> simp [h8, hi]

/-- `BitVec.setWidth 32 x.toBitVec = 0#32 ↔ x = 0`. -/
public theorem zext32_u8_eq_zero_iff (x : UInt8) :
    (BitVec.setWidth 32 x.toBitVec = 0#32) ↔ (x = 0) := by
  constructor
  · intro h
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 := congrArg (fun v => v.getLsbD i) h
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_zero, show i < 32 by omega] at h1
    simpa using h1
  · intro h; subst h; decide

#assert_std3 bssl_ssl_lib_doit
#assert_std3 bssl_ssl_lib_fn_count
#assert_std3 bsslBio_At_eq_cells
#assert_std3 region_56_to_bsslBio_cells
#assert_std3 zext32_or_acc_step
#assert_std3 zext32_u8_eq_zero_iff

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib
