/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Header
public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Inv
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Common
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Header
public import LeanQbe.T.Examples.Cec.FrontDoor19.Src.CheckReset
public import LeanQbe.T.Examples.Cec.FrontDoor19.Spec.Header
public import LeanQbe.T.Examples.Cec.FrontDoor19.Spec.Inv
public import LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.Common
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.Arith

/-!
# WP Proof for `fd19_init_ctx` (`Cec/FrontDoor19/Proofs/InitCtx.lean`)

Proves `fd19_init_ctx_wp` (`set_option framecalc.check true`, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.FrontDoor19.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofKit
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor.Proofs
open LeanQbe.T.Examples.Cec.FrontDoor19.Src.CheckReset
open LeanQbe.T.Examples.Cec.FrontDoor19.Spec

/-! ## 1. Separation & Region Helpers -/

private theorem bytes_singleton_cell_i8 (a : BitVec 64) (b : UInt8) :
    cell (t := i8) a b.toBitVec = Eq ([b].At a) := by
  have hbv : BitVec.ofInt 8 (Int.ofBytes [b]) = b.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    simp [Int.ofBytes]
  funext m; apply propext; constructor
  · intro hm
    rw [← hbv, cell_i8_eq_bytes] at hm
    change bytes a (Int.toBytes 1 (BitVec.ofInt 8 (Int.ofBytes [b])).toInt) m at hm
    rw [toBytes_ofInt_ofBytes 8 1 rfl (bs := [b]) rfl] at hm
    exact hm
  · intro hm
    rw [← hbv]
    exact cell_i8_of_bytes a [b] rfl m hm

private theorem bytesMem_eq_At (a : BitVec 64) (bs : List UInt8)
    (hlen : bs.length ≤ 2 ^ 64) :
    bytesMem a bs = Eq (bs.At a) := by
  induction bs generalizing a with
  | nil =>
    rw [bytesMem_nil, list_At_nil_eq_empty, eq_empty_eq_emp]
  | cons b bs ih =>
    have hlen' : bs.length ≤ 2 ^ 64 := by simp only [List.length_cons] at hlen; omega
    have h1n : ([b] : List UInt8).length + bs.length ≤ 2 ^ 64 := by
      simp only [List.length_cons, List.length_nil] at hlen ⊢; omega
    have hsep := Mem.At_append_sep [b] bs a h1n
    rw [bytesMem_cons, ih (a + 1#64) hlen', bytes_singleton_cell_i8]
    funext m
    have := congrFun hsep m
    simpa [List.length_singleton] using this.symm

private theorem bytesMem_append {a : BitVec 64} {bs1 bs2 : List UInt8} {m : Mem 64}
    (h : (bytesMem a bs1 ⋆ bytesMem (a + BitVec.ofNat 64 bs1.length) bs2) m) :
    bytesMem a (bs1 ++ bs2) m := by
  have hSp := bytesMem_split a (bs1 ++ bs2) (by simp : bs1.length ≤ (bs1 ++ bs2).length)
  rw [List.take_left, List.drop_left] at hSp
  rw [hSp]; exact h

private theorem bytesMem_to_region {a : BitVec 64} {bs : List UInt8} {m : Mem 64}
    (hlen : bs.length ≤ 2 ^ 64) (h : bytesMem a bs m) :
    region a bs.length m := by
  rw [bytesMem_eq_At a bs hlen] at h
  exact ⟨bs, rfl, h.symm⟩

private theorem region_to_bytesMem {a : BitVec 64} {n : Nat} {m : Mem 64}
    (hn : n ≤ 2 ^ 64) (h : region a n m) :
    ∃ bs : List UInt8, bs.length = n ∧ bytesMem a bs m := by
  obtain ⟨bs, hlen, rfl⟩ := h
  refine ⟨bs, hlen, ?_⟩
  rw [bytesMem_eq_At a bs (by omega)]

private theorem region_append {a : BitVec 64} {n1 n2 : Nat} {m : Mem 64}
    (h12 : n1 + n2 ≤ 2 ^ 64)
    (h : (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2) m) :
    region a (n1 + n2) m := by
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp h
  obtain ⟨bs1, hl1, hm1'⟩ := region_to_bytesMem (by omega) hm1
  obtain ⟨bs2, hl2, hm2'⟩ := region_to_bytesMem (by omega) hm2
  have hb : bytesMem a (bs1 ++ bs2) m := by
    apply bytesMem_append
    rw [hl1]
    exact sep_iff.mpr ⟨m1, m2, hu, hd, hm1', hm2'⟩
  have hreg := bytesMem_to_region (by simp [hl1, hl2]; exact h12) hb
  simpa [hl1, hl2] using hreg

private theorem region_to_array32 {a : BitVec 64} (k : Nat) (hk : 4 * k ≤ 2 ^ 64)
    {m : Mem 64} (hm : region a (4 * k) m) :
    ∃ xs : List (BitVec 32), xs.length = k ∧ array (t := i32) a xs m := by
  induction k generalizing a m with
  | zero =>
    obtain ⟨bs, hlen, rfl⟩ := hm
    have hbs : bs = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
    subst hbs
    refine ⟨[], rfl, ?_⟩
    rw [array_nil, emp_iff, list_At_nil_eq_empty]
  | succ k ih =>
    obtain ⟨bs, hlen, rfl⟩ := hm
    let bs1 := bs.take 4
    let bs2 := bs.drop 4
    have h1 : bs1.length = 4 := List.length_take_of_le (by omega)
    have h2 : bs2.length = 4 * k := by simp [bs2, hlen]; omega
    have hlen12 : bs1.length + bs2.length ≤ 2 ^ 64 := by omega
    have hsplit : bs = bs1 ++ bs2 := (List.take_append_drop 4 bs).symm
    have hsep := Mem.At_append_sep bs1 bs2 a hlen12
    rw [← hsplit] at hsep
    have hm' : (Eq (bs1.At a) ⋆ Eq (bs2.At (a + BitVec.ofNat 64 4))) (bs.At a) := by
      have hm0 := (congrFun hsep (bs.At a)).mp rfl
      rwa [h1] at hm0
    obtain ⟨m1, m2, hu, hd, rfl, rfl⟩ := sep_iff.mp hm'
    let v : BitVec 32 := BitVec.ofInt 32 (Int.ofBytes bs1)
    have hcell : cell (t := i32) a v (bs1.At a) :=
      cell_i32_of_bytes a bs1 h1 (bs1.At a) rfl
    obtain ⟨xs, hxs_len, hxs_arr⟩ := ih (a := a + 4#64) (by omega) ⟨bs2, h2, rfl⟩
    refine ⟨v :: xs, by simp [hxs_len], ?_⟩
    rw [array_i32_cons]
    exact sep_iff.mpr ⟨bs1.At a, bs2.At (a + 4#64), hu, hd, hcell, hxs_arr⟩

private theorem workBytes_split_fdCtx_arrays (wPtr cx : BitVec 64) (workBs : List UInt8)
    (hLo : wPtr.toNat ≤ cx.toNat)
    (hHi : cx.toNat + fdCtxBytesNat ≤ wPtr.toNat + workBs.length)
    (hNw : wPtr.toNat + workBs.length < 2 ^ 64) (m : Mem 64)
    (hm : bytesMem wPtr workBs m) :
    ∃ (u64s : List (BitVec 64)) (u32s : List (BitVec 32)),
      u64s.length = 17 ∧ u32s.length = 16 ∧
      (bytesMem wPtr (workBs.take (cx.toNat - wPtr.toNat)) ⋆
        array64 cx u64s ⋆ array (t := i32) (cx + 136#64) u32s ⋆
        bytesMem (cx + 200#64) (workBs.drop (cx.toNat - wPtr.toNat + 200))) m := by
  let off := cx.toNat - wPtr.toNat
  have hFd : fdCtxBytesNat = 200 := rfl
  have hOff200 : off + 200 ≤ workBs.length := by omega
  have hSp1 := bytesMem_split wPtr workBs (by omega : off ≤ workBs.length)
  have hPtrCx : wPtr + BitVec.ofNat 64 off = cx := by
    apply BitVec.eq_of_toNat_eq
    have hOf : (BitVec.ofNat 64 off).toNat = off := Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_add, hOf, Nat.mod_eq_of_lt (by omega)]
    omega
  have hSp2 := bytesMem_split cx (workBs.drop off) (by simp; omega : 200 ≤ (workBs.drop off).length)
  have hPtr200 : cx + BitVec.ofNat 64 200 = cx + 200#64 := rfl
  have hDrop : (workBs.drop off).drop 200 = workBs.drop (off + 200) := by
    rw [List.drop_drop, Nat.add_comm]
  have hMidLen : ((workBs.drop off).take 200).length = 200 := by simp; omega
  have hSp3 := bytesMem_split cx ((workBs.drop off).take 200)
    (by omega : 136 ≤ ((workBs.drop off).take 200).length)
  have h136 : cx + BitVec.ofNat 64 136 = cx + 136#64 := rfl
  rw [hSp1, hPtrCx, hSp2, hPtr200, hDrop, hSp3, h136] at hm
  obtain ⟨mPre, mRest, hu1, hd1, hmPre, hmRest⟩ := sep_iff.mp hm
  obtain ⟨mMid, mPost, hu2, hd2, hmMid, hmPost⟩ := sep_iff.mp hmRest
  obtain ⟨m64, m32, hu3, hd3, hm64, hm32⟩ := sep_iff.mp hmMid
  have hl64 : (((workBs.drop off).take 200).take 136).length = 8 * 17 := by simp; omega
  have hreg64 := bytesMem_to_region (by omega) hm64
  rw [hl64] at hreg64
  obtain ⟨u64s, hu64, hmU64⟩ := region_to_array64 17 (by decide) hreg64
  have hl32 : (((workBs.drop off).take 200).drop 136).length = 4 * 16 := by simp; omega
  have hreg32 := bytesMem_to_region (by omega) hm32
  rw [hl32] at hreg32
  obtain ⟨u32s, hu32, hmU32⟩ := region_to_array32 16 (by decide) hreg32
  have hmArr : (bytesMem wPtr (workBs.take off) ⋆
      ((array64 cx u64s ⋆ array (t := i32) (cx + 136#64) u32s) ⋆
        bytesMem (cx + 200#64) (workBs.drop (off + 200)))) m :=
    sep_iff.mpr ⟨mPre, mRest, hu1, hd1, hmPre,
      sep_iff.mpr ⟨mMid, mPost, hu2, hd2,
        sep_iff.mpr ⟨m64, m32, hu3, hd3, hmU64, hmU32⟩, hmPost⟩⟩
  refine ⟨u64s, u32s, hu64, hu32, ?_⟩
  framecalc using hmArr

private theorem list17_unpack {α : Type _} (xs : List α) (h : xs.length = 17) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 : α,
      xs = [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16] := by
  refine ⟨xs[0], xs[1], xs[2], xs[3], xs[4], xs[5], xs[6], xs[7], xs[8],
    xs[9], xs[10], xs[11], xs[12], xs[13], xs[14], xs[15], xs[16], ?_⟩
  apply List.ext_getElem (by simpa using h)
  intro i hi _
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  all_goals first | rfl | omega

private theorem list16_unpack {α : Type _} (xs : List α) (h : xs.length = 16) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : α,
      xs = [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15] := by
  refine ⟨xs[0], xs[1], xs[2], xs[3], xs[4], xs[5], xs[6], xs[7],
    xs[8], xs[9], xs[10], xs[11], xs[12], xs[13], xs[14], xs[15], ?_⟩
  apply List.ext_getElem (by simpa using h)
  intro i hi _
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  all_goals first | rfl | omega

private theorem fdCtxMem_unfold_u32 (cx : BitVec 64) (s : FdCtxState) :
    fdCtxMem cx s = (array (t := i32) (cx + 136#64)
        [s.M0, s.I0, s.L0, s.O0, s.A0, s.M1, s.I1, s.L1, s.O1, s.A1,
         s.n_free, s.n_mapped, s.n_pi_const, s.n_pi_m, s.n_gates_m, s.n_out_m] ⋆
      array64 cx s.u64s) :=
  sep_comm _ _

private theorem fdCtxMem_region_glue_workBytes (wPtr cx : BitVec 64) (wCap : BitVec 64)
    (workPre : List UInt8) (s : FdCtxState)
    (hLo : wPtr.toNat ≤ cx.toNat)
    (hHi : cx.toNat + fdCtxBytesNat ≤ wPtr.toNat + wCap.toNat)
    (hNw : wPtr.toNat + wCap.toNat < 2 ^ 64)
    (hPreLen : workPre.length = cx.toNat - wPtr.toNat)
    (m : Mem 64)
    (hm : (bytesMem wPtr workPre ⋆ fdCtxMem cx s ⋆
      region (cx + 200#64) (wPtr.toNat + wCap.toNat - (cx.toNat + fdCtxBytesNat))) m) :
    ∃ workBs' : List UInt8, workBs'.length = wCap.toNat ∧ bytesMem wPtr workBs' m := by
  have hFd : fdCtxBytesNat = 200 := rfl
  have hPtrCx : wPtr + BitVec.ofNat 64 workPre.length = cx := by
    apply BitVec.eq_of_toNat_eq
    have hOf : (BitVec.ofNat 64 workPre.length).toNat = workPre.length :=
      Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_add, hOf, hPreLen, Nat.mod_eq_of_lt (by omega)]
    omega
  have hRegPre : ∀ m1, bytesMem wPtr workPre m1 → region wPtr workPre.length m1 :=
    fun _ h => bytesMem_to_region (by omega) h
  have hRegCtx : ∀ m2, fdCtxMem cx s m2 → region cx fdCtxBytesNat m2 := by
    intro m2 h2
    rw [fdCtxMem_eq_At] at h2
    have hLen : (toFdCtx s).toBytes.length = fdCtxBytesNat := by
      simp [toFdCtx, fdCtxBytesNat, FdCtx.toBytes]
    exact ⟨(toFdCtx s).toBytes, hLen, h2.symm⟩
  have hm1 : ((region wPtr workPre.length ⋆
      region (wPtr + BitVec.ofNat 64 workPre.length) fdCtxBytesNat) ⋆
      region (cx + 200#64) (wPtr.toNat + wCap.toNat - (cx.toNat + fdCtxBytesNat))) m := by
    rw [hPtrCx]
    exact sep_mono (sep_mono2 hRegPre hRegCtx) hm
  have hm2 : (region wPtr (workPre.length + fdCtxBytesNat) ⋆
      region (cx + 200#64) (wPtr.toNat + wCap.toNat - (cx.toNat + fdCtxBytesNat))) m :=
    sep_mono (fun _ h => region_append (by omega) h) hm1
  have hPtrEnd : wPtr + BitVec.ofNat 64 (workPre.length + fdCtxBytesNat) = cx + 200#64 := by
    apply BitVec.eq_of_toNat_eq
    have hOf : (BitVec.ofNat 64 (workPre.length + fdCtxBytesNat)).toNat =
        workPre.length + fdCtxBytesNat := Nat.mod_eq_of_lt (by omega)
    have h200 : (cx + 200#64).toNat = cx.toNat + 200 := by c0_bv_omega
    rw [BitVec.toNat_add, hOf, h200, hPreLen, hFd, Nat.mod_eq_of_lt (by omega)]
    omega
  have hm2' : (region wPtr (workPre.length + fdCtxBytesNat) ⋆
      region (wPtr + BitVec.ofNat 64 (workPre.length + fdCtxBytesNat))
        (wPtr.toNat + wCap.toNat - (cx.toNat + fdCtxBytesNat))) m := by
    rw [hPtrEnd]
    exact hm2
  have hRegAll : region wPtr wCap.toNat m := by
    have hAdd : workPre.length + fdCtxBytesNat +
        (wPtr.toNat + wCap.toNat - (cx.toNat + fdCtxBytesNat)) = wCap.toNat := by omega
    have h := region_append (by omega) hm2'
    rwa [hAdd] at h
  exact region_to_bytesMem (by omega) hRegAll

private theorem fdCtxMem_glue_workBytes (wPtr cx : BitVec 64) (wCap : BitVec 64)
    (workPre workPost : List UInt8) (s : FdCtxState)
    (hLo : wPtr.toNat ≤ cx.toNat)
    (hHi : cx.toNat + fdCtxBytesNat ≤ wPtr.toNat + wCap.toNat)
    (hNw : wPtr.toNat + wCap.toNat < 2 ^ 64)
    (hPreLen : workPre.length = cx.toNat - wPtr.toNat)
    (hPostLen : workPost.length = wPtr.toNat + wCap.toNat - (cx.toNat + fdCtxBytesNat))
    (m : Mem 64)
    (hm : (bytesMem wPtr workPre ⋆ fdCtxMem cx s ⋆ bytesMem (cx + 200#64) workPost) m) :
    ∃ workBs' : List UInt8, workBs'.length = wCap.toNat ∧ bytesMem wPtr workBs' m := by
  have hm' : (bytesMem wPtr workPre ⋆ fdCtxMem cx s ⋆
      region (cx + 200#64) (wPtr.toNat + wCap.toNat - (cx.toNat + fdCtxBytesNat))) m := by
    refine sep_mono_r (fun _ h => ?_) hm
    rw [← hPostLen]
    exact bytesMem_to_region (by omega) h
  exact fdCtxMem_region_glue_workBytes wPtr cx wCap workPre s hLo hHi hNw hPreLen m hm'

private theorem fdCtxMem_failGlue
    (descPtr cx : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs workPre workPost : List UInt8)
    (R : Mem 64 → Prop)
    (Q : BitVec 64 × PUnit → Mem 64 → Prop)
    (s : FdCtxState) (mF : Mem 64)
    (hCxLo : d.work_ptr.toNat ≤ cx.toNat)
    (hCxHi : cx.toNat + fdCtxBytesNat ≤ d.work_ptr.toNat + d.work_cap.toNat)
    (hWNw : d.work_ptr.toNat + d.work_cap.toNat < 2 ^ 64)
    (hPreLen : workPre.length = cx.toNat - d.work_ptr.toNat)
    (hPostLen : workPost.length = d.work_ptr.toNat + d.work_cap.toNat - (cx.toNat + fdCtxBytesNat))
    (hFail : ∀ workBs' : List UInt8, ∀ m',
      workBs'.length = d.work_cap.toNat →
      (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆ bytesMem d.aig1_ptr aig1Bs ⋆
        bytesMem d.rmap_ptr rmapBs ⋆ bytesMem d.work_ptr workBs' ⋆ R) m' →
      Q (0#64, PUnit.unit) m')
    (hmF : (fdCtxMem cx s ⋆
      bytesMem d.work_ptr workPre ⋆ bytesMem (cx + 200#64) workPost ⋆
      cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
      bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R) mF) :
    Q (0#64, PUnit.unit) mF := by
  have hInner : ∀ mW, (bytesMem d.work_ptr workPre ⋆ fdCtxMem cx s ⋆
      bytesMem (cx + 200#64) workPost) mW →
      ∃ workBs', workBs'.length = d.work_cap.toNat ∧ bytesMem d.work_ptr workBs' mW :=
    fun _ hW => fdCtxMem_glue_workBytes d.work_ptr cx d.work_cap workPre workPost
      s hCxLo hCxHi hWNw hPreLen hPostLen _ hW
  have hmF' : ((bytesMem d.work_ptr workPre ⋆ fdCtxMem cx s ⋆
      bytesMem (cx + 200#64) workPost) ⋆
      (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
      bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R)) mF := by
    framecalc using hmF
  have hEx := sep_mono hInner hmF'
  simp only [sep_ex_l, sep_pure_l] at hEx
  obtain ⟨wBs', hwLen, hwMem⟩ := hEx
  exact hFail wBs' mF hwLen (by framecalc using hwMem)

private theorem le_align8Nat (n : Nat) : n ≤ align8Nat n := by
  unfold align8Nat; omega

private theorem countFree_foldl_le (l : List RMapEntry) (init : Nat) :
    l.foldl (fun acc e => match e with | .free => acc + 1 | _ => acc) init ≤
      init + l.length := by
  induction l generalizing init with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.length_cons]
    cases hd <;> dsimp only
    · exact Nat.le_trans (ih _) (by omega)
    · exact Nat.le_trans (ih _) (by omega)
    · exact Nat.le_trans (ih _) (by omega)

private theorem countFreeBefore_le (entries : Array RMapEntry) (k : Nat) :
    countFreeBefore entries k ≤ k := by
  unfold countFreeBefore
  have h := countFree_foldl_le (entries.toList.take k) 0
  have hLen : 0 + (entries.toList.take k).length ≤ k := by
    rw [Nat.zero_add, List.length_take]
    exact Nat.min_le_left _ _
  exact Nat.le_trans h hLen

private theorem pairwise_lt_bound_le (lo hi : Nat) (xs : List Nat)
    (hp : List.Pairwise (· < ·) xs)
    (hl : ∀ x ∈ xs, lo ≤ x) (hu : ∀ x ∈ xs, x < hi) :
    xs.length ≤ hi - lo := by
  induction xs generalizing lo with
  | nil => simp
  | cons a tl ih =>
    simp only [List.pairwise_cons] at hp
    have haLo : lo ≤ a := hl a (by simp)
    have haHi : a < hi := hu a (by simp)
    have hTl := ih (a + 1) hp.2 (fun x hx => by have := hp.1 x hx; omega)
      (fun x hx => hu x (by simp [hx]))
    simp only [List.length_cons]; omega

private theorem region_append_eq {a b : BitVec 64} {n1 n2 : Nat} {m : Mem 64}
    (hb : b = a + BitVec.ofNat 64 n1) (h12 : n1 + n2 ≤ 2 ^ 64)
    (h : (region a n1 ⋆ region b n2) m) : region a (n1 + n2) m := by
  subst hb; exact region_append h12 h

private theorem bytesMem_region_glue {p : BitVec 64} {bs : List UInt8} {sz : Nat} {m : Mem 64}
    (hLen : bs.length ≤ sz) (hNw : p.toNat + sz < 2 ^ 64)
    (hm : (bytesMem p bs ⋆ region (p + BitVec.ofNat 64 bs.length) (sz - bs.length)) m) :
    region p sz m := by
  have hm1 : (region p bs.length ⋆ region (p + BitVec.ofNat 64 bs.length) (sz - bs.length)) m :=
    sep_mono (fun _ h => bytesMem_to_region (by omega) h) hm
  have hApp := region_append (by omega) hm1
  rwa [Nat.add_sub_of_le hLen] at hApp

private theorem array32_region_glue {p : BitVec 64} {xs : List (BitVec 32)} {sz : Nat}
    {m : Mem 64} (hLen : 4 * xs.length ≤ sz) (hNw : p.toNat + sz < 2 ^ 64)
    (hm : (array (t := i32) p xs ⋆
      region (p + BitVec.ofNat 64 (4 * xs.length)) (sz - 4 * xs.length)) m) :
    region p sz m := by
  have hBytes : (i32 : Ty).bytes = 4 := rfl
  have hm1 : (region p (4 * xs.length) ⋆
      region (p + BitVec.ofNat 64 (4 * xs.length)) (sz - 4 * xs.length)) m :=
    sep_mono (fun _ h => by
      have hr := array_to_region (t := i32) (by rw [hBytes]; omega) h
      rwa [hBytes] at hr) hm
  have hApp := region_append (by omega) hm1
  rwa [Nat.add_sub_of_le hLen] at hApp

private theorem bv64_add_eq {a : BitVec 64} {n : Nat} {b : BitVec 64}
    (hb : b = a + BitVec.ofNat 64 n) : b = a + BitVec.ofNat 64 n := hb

private theorem fd_sep_mono_r {A R R' : Mem 64 → Prop} {m : Mem 64}
    (hR : ∀ m2, R m2 → R' m2) (h : (A ⋆ R) m) : (A ⋆ R') m := by
  have h1 : (R ⋆ A) m := by framecalc using h
  have h2 := sep_mono hR h1
  framecalc using h2

private theorem fd_sep_merge_head {A B C R : Mem 64 → Prop} {m : Mem 64}
    (f : ∀ m1, (A ⋆ B) m1 → C m1) (h : (A ⋆ (B ⋆ R)) m) : (C ⋆ R) m := by
  have h1 : ((A ⋆ B) ⋆ R) m := by framecalc using h
  exact sep_mono f h1

private theorem fd_sep_merge_mid {H A B AB R : Mem 64 → Prop} {m : Mem 64}
    (f : ∀ m1, (A ⋆ B) m1 → AB m1) (h : (H ⋆ (A ⋆ (B ⋆ R))) m) : (H ⋆ (AB ⋆ R)) m :=
  fd_sep_mono_r (fun _ h' => fd_sep_merge_head f h') h

private theorem bv64_chain_eq {a b : BitVec 64} {n1 n2 : Nat}
    (hb : b = a + BitVec.ofNat 64 n1) (hNw : a.toNat + (n1 + n2) < 2 ^ 64) :
    b + BitVec.ofNat 64 n2 = a + BitVec.ofNat 64 (n1 + n2) := by
  subst hb; apply BitVec.eq_of_toNat_eq; c0_bv_omega [hNw]

private theorem bv64_ofNat_add {a : BitVec 64} {n : Nat}
    (hNw : a.toNat + n < 2 ^ 64) :
    BitVec.ofNat 64 (a.toNat + n) = a + BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; c0_bv_omega [hNw]

private theorem bv64_sub_add_eq {a cx : BitVec 64}
    (hLo : a.toNat ≤ cx.toNat) (hNw : cx.toNat < 2 ^ 64) :
    cx = a + BitVec.ofNat 64 (cx.toNat - a.toNat) := by
  apply BitVec.eq_of_toNat_eq; c0_bv_omega [hLo, hNw]

private theorem bv64_toNat_add_of {a b : BitVec 64} {n : Nat}
    (hb : b = a + BitVec.ofNat 64 n) (hNw : a.toNat + n < 2 ^ 64) :
    b.toNat = a.toNat + n := by
  subst hb
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

private theorem bv64_sub_add2_eq {a cx : BitVec 64} {k : Nat}
    (hLo : a.toNat ≤ cx.toNat) (hNw : cx.toNat + k < 2 ^ 64) :
    cx + BitVec.ofNat 64 k = a + BitVec.ofNat 64 ((cx.toNat - a.toNat) + k) := by
  apply BitVec.eq_of_toNat_eq; c0_bv_omega [hLo, hNw]

private theorem fdArenaMem_to_workBytes (s : FdCtxState) (cx : BitVec 64)
    (cec2Bs : List UInt8) (piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32))
    (hCec : cec2Bs.length = s.cec2_len.toNat)
    (hPi : piVal.length = s.I0.toNat)
    (hR1 : r1Latch.length = s.L1.toNat)
    (hLn0 : lnxt0.length = s.L0.toNat)
    (hOut0 : out0.length = s.O0.toNat)
    (hLn1 : lnxt1.length = s.L1.toNat)
    (hOut1 : out1.length = s.O1.toNat)
    (hOeq : s.O0 = s.O1)
    (hPtrs : FdArenaPtrs s cx)
    (hHi : cx.toNat + fdCtxBytesNat ≤ s.work_ptr.toNat + s.work_cap.toNat)
    (hNw : s.work_ptr.toNat + s.work_cap.toNat < 2 ^ 64)
    (m : Mem 64) (hm : fdArenaMem s cx cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 m) :
    ∃ workBs' : List UInt8, workBs'.length = s.work_cap.toNat ∧
      bytesMem s.work_ptr workBs' m := by
  unfold fdArenaMem at hm
  rcases hPtrs with ⟨hpPi, hpR1, hpLn0, hpOut0, hpLn1, hpOut1, hpEnd⟩
  let off := align8Nat s.cec2_len.toNat
  let szPi := align8Nat (4 * s.I0.toNat)
  let szR1 := align8Nat (4 * s.L1.toNat)
  let szL0 := align8Nat (4 * s.L0.toNat)
  let szO0 := align8Nat (4 * s.O0.toNat)
  let scrEnd := s.work_ptr.toNat + off + szPi + szR1 + szL0 + szO0 + szR1 + szO0
  have hScrLe : s.work_ptr.toNat + off + szPi + szR1 + szL0 + szO0 + szR1 + szO0 ≤ cx.toNat :=
    hpEnd
  have hScrNw :
      s.work_ptr.toNat + off + szPi + szR1 + szL0 + szO0 + szR1 + szO0 < 2 ^ 64 := by
    omega
  have h0 : cec2Bs.length ≤ off := by rw [hCec]; exact le_align8Nat _
  have h1 : 4 * piVal.length ≤ szPi := by rw [hPi]; exact le_align8Nat _
  have h2 : 4 * r1Latch.length ≤ szR1 := by rw [hR1]; exact le_align8Nat _
  have h3 : 4 * lnxt0.length ≤ szL0 := by rw [hLn0]; exact le_align8Nat _
  have h4 : 4 * out0.length ≤ szO0 := by rw [hOut0]; exact le_align8Nat _
  have h5 : 4 * lnxt1.length ≤ szR1 := by rw [hLn1]; exact le_align8Nat _
  have h6 : 4 * out1.length ≤ szO0 := by rw [hOut1, ← hOeq]; exact le_align8Nat _
  have hpR1' : s.remap1_latch = s.work_ptr + BitVec.ofNat 64 (off + szPi) := by
    rw [hpR1]; exact bv64_chain_eq hpPi (by omega)
  have hpLn0' : s.lnxt0 = s.work_ptr + BitVec.ofNat 64 (off + szPi + szR1) := by
    rw [hpLn0]; exact bv64_chain_eq hpR1' (by omega)
  have hpOut0' : s.out0 = s.work_ptr + BitVec.ofNat 64 (off + szPi + szR1 + szL0) := by
    rw [hpOut0]; exact bv64_chain_eq hpLn0' (by omega)
  have hpLn1' : s.lnxt1 = s.work_ptr + BitVec.ofNat 64 (off + szPi + szR1 + szL0 + szO0) := by
    rw [hpLn1]; exact bv64_chain_eq hpOut0' (by omega)
  have hpOut1' :
      s.out1 = s.work_ptr + BitVec.ofNat 64 (off + szPi + szR1 + szL0 + szO0 + szR1) := by
    rw [hpOut1]; exact bv64_chain_eq hpLn1' (by omega)
  have hPiN := bv64_toNat_add_of hpPi (by omega)
  have hR1N := bv64_toNat_add_of hpR1' (by omega)
  have hLn0N := bv64_toNat_add_of hpLn0' (by omega)
  have hOut0N := bv64_toNat_add_of hpOut0' (by omega)
  have hLn1N := bv64_toNat_add_of hpLn1' (by omega)
  have hOut1N := bv64_toNat_add_of hpOut1' (by omega)
  have hm0 : (bytesMem s.work_ptr cec2Bs ⋆
      (region (s.work_ptr + BitVec.ofNat 64 cec2Bs.length) (off - cec2Bs.length) ⋆
      (array (t := i32) s.pi_val piVal ⋆
      (region (s.pi_val + BitVec.ofNat 64 (4 * s.I0.toNat)) (szPi - 4 * s.I0.toNat) ⋆
      (array (t := i32) s.remap1_latch r1Latch ⋆
      (region (s.remap1_latch + BitVec.ofNat 64 (4 * s.L1.toNat)) (szR1 - 4 * s.L1.toNat) ⋆
      (array (t := i32) s.lnxt0 lnxt0 ⋆
      (region (s.lnxt0 + BitVec.ofNat 64 (4 * s.L0.toNat)) (szL0 - 4 * s.L0.toNat) ⋆
      (array (t := i32) s.out0 out0 ⋆
      (region (s.out0 + BitVec.ofNat 64 (4 * s.O0.toNat)) (szO0 - 4 * s.O0.toNat) ⋆
      (array (t := i32) s.lnxt1 lnxt1 ⋆
      (region (s.lnxt1 + BitVec.ofNat 64 (4 * s.L1.toNat)) (szR1 - 4 * s.L1.toNat) ⋆
      (array (t := i32) s.out1 out1 ⋆
      (region (s.out1 + BitVec.ofNat 64 (4 * s.O1.toNat)) (szO0 - 4 * s.O1.toNat) ⋆
      (region (BitVec.ofNat 64 scrEnd) (cx.toNat - scrEnd) ⋆
      (fdCtxMem cx s ⋆
      region (cx + BitVec.ofNat 64 fdCtxBytesNat)
        (s.work_ptr.toNat + s.work_cap.toNat - (cx.toNat + fdCtxBytesNat)))))))))))))))))) m := by
    framecalc using hm
  have hm0' := fd_sep_merge_head (fun _ h => bytesMem_region_glue h0 (by omega) h) hm0
  have hm1' := fd_sep_merge_mid (fun _ h => by
    rw [← hPi] at h; exact array32_region_glue h1 (by omega) h) hm0'
  have hm12 := fd_sep_merge_head (fun _ h => region_append_eq hpPi (by omega) h) hm1'
  have hm2' := fd_sep_merge_mid (fun _ h => by
    rw [← hR1] at h; exact array32_region_glue h2 (by omega) h) hm12
  have hm23 := fd_sep_merge_head (fun _ h => region_append_eq hpR1' (by omega) h) hm2'
  have hm3' := fd_sep_merge_mid (fun _ h => by
    rw [← hLn0] at h; exact array32_region_glue h3 (by omega) h) hm23
  have hm34 := fd_sep_merge_head (fun _ h => region_append_eq hpLn0' (by omega) h) hm3'
  have hm4' := fd_sep_merge_mid (fun _ h => by
    rw [← hOut0] at h; exact array32_region_glue h4 (by omega) h) hm34
  have hm45 := fd_sep_merge_head (fun _ h => region_append_eq hpOut0' (by omega) h) hm4'
  have hm5' := fd_sep_merge_mid (fun _ h => by
    rw [← hLn1] at h; exact array32_region_glue h5 (by omega) h) hm45
  have hm56 := fd_sep_merge_head (fun _ h => region_append_eq hpLn1' (by omega) h) hm5'
  have hm6' := fd_sep_merge_mid (fun _ h => by
    rw [← hOut1] at h; exact array32_region_glue h6 (by omega) h) hm56
  have hm67 := fd_sep_merge_head (fun _ h => region_append_eq hpOut1' (by omega) h) hm6'
  have hScrEq : BitVec.ofNat 64 scrEnd = s.work_ptr +
      BitVec.ofNat 64 (off + szPi + szR1 + szL0 + szO0 + szR1 + szO0) := by
    rw [show scrEnd = s.work_ptr.toNat + (off + szPi + szR1 + szL0 + szO0 + szR1 + szO0) by
      dsimp only [scrEnd]; omega]
    exact bv64_ofNat_add (by omega)
  have hm7 := fd_sep_merge_head (fun _ h => region_append_eq hScrEq (by omega) h) hm67
  have hPreSz : off + szPi + szR1 + szL0 + szO0 + szR1 + szO0 + (cx.toNat - scrEnd) =
      cx.toNat - s.work_ptr.toNat := by dsimp only [scrEnd] at *; omega
  rw [hPreSz] at hm7
  have hRegCtx : ∀ m2, fdCtxMem cx s m2 → region cx fdCtxBytesNat m2 := by
    intro m2 h2
    rw [fdCtxMem_eq_At] at h2
    have hLen : (toFdCtx s).toBytes.length = fdCtxBytesNat := by
      simp [toFdCtx, fdCtxBytesNat, FdCtx.toBytes]
    exact ⟨(toFdCtx s).toBytes, hLen, h2.symm⟩
  have hm8 := fd_sep_mono_r (fun _ hx => sep_mono hRegCtx hx) hm7
  have hPtrCx : cx = s.work_ptr + BitVec.ofNat 64 (cx.toNat - s.work_ptr.toNat) :=
    bv64_sub_add_eq (by omega) (by omega)
  have hm9 := fd_sep_merge_head (fun _ h => region_append_eq hPtrCx (by omega) h) hm8
  have hPtrEnd : cx + BitVec.ofNat 64 fdCtxBytesNat =
      s.work_ptr + BitVec.ofNat 64 ((cx.toNat - s.work_ptr.toNat) + fdCtxBytesNat) :=
    bv64_sub_add2_eq (by omega) (by omega)
  have hm10 := region_append_eq hPtrEnd (by omega) hm9
  have hCapSz : (cx.toNat - s.work_ptr.toNat) + fdCtxBytesNat +
      (s.work_ptr.toNat + s.work_cap.toNat - (cx.toNat + fdCtxBytesNat)) = s.work_cap.toNat := by
    omega
  rw [hCapSz] at hm10
  exact region_to_bytesMem (by omega) hm10

private def fd19_init_ctx_tail_expr (cx : BitVec 64) : Expr Val Cont [Ty.bits 64] :=
  Expr.call (as := [Ty.bits 64]) (bs := [Ty.bool]) "fd_scan_rmap"
    (Arg.var cx, PUnit.unit) fun p =>
    Expr.jnz (Arg.var p.fst)
      (Expr.call (as := [Ty.bits 64]) (bs := [Ty.bool]) "fd_setup_layout"
        (Arg.var cx, PUnit.unit) fun p =>
        Expr.jnz (Arg.var p.fst)
          (Expr.call (as := [Ty.bits 64]) (bs := [Ty.bool]) "fd19_check_resets"
            (Arg.var cx, PUnit.unit) fun p =>
            Expr.jnz (Arg.var p.fst)
              (Expr.ret (Arg.var cx, PUnit.unit))
              (Expr.ret (Arg.imm 0, PUnit.unit)))
          (Expr.ret (Arg.imm 0, PUnit.unit)))
      (Expr.ret (Arg.imm 0, PUnit.unit))

private theorem fd19_init_ctx_tail_wp (Γ : Env)
    (hScanRmap : Γ.Has "fd_scan_rmap" fdScanRmapSpec)
    (hSetupLayout : Γ.Has "fd_setup_layout" fdSetupLayoutSpec)
    (hCheckResets : Γ.Has "fd19_check_resets" fd19CheckResetsSpec)
    (descPtr cx : BitVec 64) (Q : BitVec 64 × PUnit → Mem 64 → Prop)
    (X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop)
    (d : CecPairDescState) (aig0Bs aig1Bs rmapBs workPre workPost : List UInt8)
    (R : Mem 64 → Prop) (s3 : FdCtxState) (hdr0 hdr1 : AigerHdr19)
    (hA0Len : aig0Bs.length = d.aig0_len.toNat)
    (hA1Len : aig1Bs.length = d.aig1_len.toNat)
    (hRmLen : rmapBs.length = d.rmap_len.toNat)
    (hCxNe0 : cx ≠ 0#64)
    (hCxLo : d.work_ptr.toNat ≤ cx.toNat)
    (hCxHi : cx.toNat + fdCtxBytesNat ≤ d.work_ptr.toNat + d.work_cap.toNat)
    (hWNe0 : d.work_ptr ≠ 0#64)
    (hWAlign : d.work_ptr.toNat % 8 = 0)
    (hWNw : d.work_ptr.toNat + d.work_cap.toNat < 2 ^ 64)
    (hPreLen : workPre.length = cx.toNat - d.work_ptr.toNat)
    (hPostLen : workPost.length = d.work_ptr.toNat + d.work_cap.toNat - (cx.toNat + fdCtxBytesNat))
    (hA0Ne0 : d.aig0_ptr ≠ 0#64)
    (hA0Nw : d.aig0_ptr.toNat + d.aig0_len.toNat < 2 ^ 64)
    (hA1Ne0 : d.aig1_ptr ≠ 0#64)
    (hA1Nw : d.aig1_ptr.toNat + d.aig1_len.toNat < 2 ^ 64)
    (hRmOk : d.rmap_len ≠ 0#64 → d.rmap_ptr ≠ 0#64 ∧ d.rmap_ptr.toNat + d.rmap_len.toNat < 2 ^ 64)
    (hHdr0 : parseAigerHdr19 aig0Bs = some (hdr0, s3.pos0.toNat))
    (hHdr1 : parseAigerHdr19 aig1Bs = some (hdr1, s3.pos1.toNat))
    (hC0 : hdr0.C = 0) (hC1 : hdr1.C = 0)
    (hS3Ptrs : s3.work_ptr = d.work_ptr ∧ s3.work_cap = d.work_cap ∧
      s3.aig0_ptr = d.aig0_ptr ∧ s3.aig0_len = d.aig0_len ∧
      s3.aig1_ptr = d.aig1_ptr ∧ s3.aig1_len = d.aig1_len ∧
      s3.rmap_ptr = d.rmap_ptr ∧ s3.rmap_len = d.rmap_len)
    (hS3Hdr0 : s3.M0 = BitVec.ofNat 32 hdr0.M ∧ s3.I0 = BitVec.ofNat 32 hdr0.I ∧
      s3.L0 = BitVec.ofNat 32 hdr0.L ∧ s3.O0 = BitVec.ofNat 32 hdr0.O ∧
      s3.A0 = BitVec.ofNat 32 hdr0.A)
    (hS3Hdr1 : s3.M1 = BitVec.ofNat 32 hdr1.M ∧ s3.I1 = BitVec.ofNat 32 hdr1.I ∧
      s3.L1 = BitVec.ofNat 32 hdr1.L ∧ s3.O1 = BitVec.ofNat 32 hdr1.O ∧
      s3.A1 = BitVec.ofNat 32 hdr1.A)
    (hIeq : s3.I0 = s3.I1) (hOeq : s3.O0 = s3.O1) (hOBnd : s3.O0.toNat ≤ 65536)
    (hFail : ∀ workBs' : List UInt8, ∀ m',
      workBs'.length = d.work_cap.toNat →
      (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆ bytesMem d.aig1_ptr aig1Bs ⋆
        bytesMem d.rmap_ptr rmapBs ⋆ bytesMem d.work_ptr workBs' ⋆ R) m' →
      Q (0#64, PUnit.unit) m')
    (hOk : ∀ cxPtr s cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 hdr0 hdr1 rm
        ln0 lr0 p20 ln1 lr1 p21 m',
      cxPtr ≠ 0#64 →
      Fd19InitOk s cxPtr aig0Bs aig1Bs rmapBs cec2Bs piVal r1Latch
        lnxt0 out0 lnxt1 out1 hdr0 hdr1 rm →
      parseAigerHdr19 aig0Bs = some (hdr0, s.pos0.toNat) →
      parseAigerHdr19 aig1Bs = some (hdr1, s.pos1.toNat) →
      parseLatchesAux aig0Bs hdr0.I hdr0.M hdr0.L 0 s.pos0.toNat { toList := [] } { toList := [] } =
        some (ln0, lr0, p20) →
      parseLatchesAux aig1Bs hdr1.I hdr1.M hdr1.L 0 s.pos1.toNat { toList := [] } { toList := [] } =
        some (ln1, lr1, p21) →
      Fd19ResetCompatArrays lr0 lr1 rm hdr1.L →
      s.work_ptr = d.work_ptr → s.work_cap = d.work_cap →
      s.aig0_ptr = d.aig0_ptr → s.aig1_ptr = d.aig1_ptr → s.rmap_ptr = d.rmap_ptr →
      (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆ bytesMem d.aig1_ptr aig1Bs ⋆
        bytesMem d.rmap_ptr rmapBs ⋆
        fdArenaMem s cxPtr cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆ R) m' →
      Q (cxPtr, PUnit.unit) m')
    (m3 : Mem 64)
    (hm3 : (fdCtxMem cx s3 ⋆
      bytesMem d.work_ptr workPre ⋆ bytesMem (cx + 200#64) workPost ⋆
      cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
      bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R) m3) :
    wp Γ Q X (fd19_init_ctx_tail_expr cx) m3 := by
  unfold fd19_init_ctx_tail_expr
  sym =>
    fcall hScanRmap
    tactic =>
      rename_i okR s4 m4 hPostR
      sym =>
        fsteps_nogrp
        · tactic =>
            obtain ⟨rm, hRmap, rfl⟩ := hPostR ‹okR = true›
            clear hPostR hm
            rename_i hm4
            let s4 : FdCtxState :=
              { s3 with
                n_free := BitVec.ofNat 32 rm.nFree,
                n_mapped := BitVec.ofNat 32 (fdNMapped rm),
                n_pi_const := BitVec.ofNat 32 rm.piConsts.length }
            have hPostReg : ∀ mP, bytesMem (cx + 200#64) workPost mP →
                region (cx + BitVec.ofNat 64 fdCtxBytesNat)
                  (d.work_ptr.toNat + d.work_cap.toNat - (cx.toNat + fdCtxBytesNat)) mP := by
              intro _ h
              rw [← hPostLen, show cx + BitVec.ofNat 64 fdCtxBytesNat = cx + 200#64 from rfl]
              exact bytesMem_to_region (by omega) h
            have hm4' : (bytesMem (cx + 200#64) workPost ⋆
                (fdCtxMem cx s4 ⋆ bytesMem d.work_ptr workPre ⋆
                cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
                bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R)) m4 := by
              framecalc using hm4
            have hm4'' := sep_mono hPostReg hm4'
            have hS4Wp : s4.work_ptr = d.work_ptr := hS3Ptrs.1
            have hS4Wc : s4.work_cap = d.work_cap := hS3Ptrs.2.1
            have hOeq4 : s4.O1 = s4.O0 := hOeq.symm
            have hO0Max : s4.O0.toNat ≤ fdCecMaxOutNat := by unfold fdCecMaxOutNat; exact hOBnd
            rcases parseAigerHdr19_props hHdr0 with
              ⟨hM0Bd, hM0Sum, hO0Lt, _hB0, _hC0, _hJ0, _hF0, hPos0Le, _hT0⟩
            rcases parseAigerHdr19_props hHdr1 with
              ⟨hM1Bd, hM1Sum, hO1Lt, _hB1, _hC1, _hJ1, _hF1, hPos1Le, _hT1⟩
            have hMaxMLt : aigerMaxM < 2 ^ 32 := by decide
            have hI0 : s4.I0.toNat = hdr0.I := by
              dsimp only [s4]; rw [hS3Hdr0.2.1, BitVec.toNat_ofNat]
              exact Nat.mod_eq_of_lt (by omega)
            have hL0 : s4.L0.toNat = hdr0.L := by
              dsimp only [s4]; rw [hS3Hdr0.2.2.1, BitVec.toNat_ofNat]
              exact Nat.mod_eq_of_lt (by omega)
            have hO0 : s4.O0.toNat = hdr0.O := by
              dsimp only [s4]; rw [hS3Hdr0.2.2.2.1, BitVec.toNat_ofNat]
              exact Nat.mod_eq_of_lt (by omega)
            have hA0 : s4.A0.toNat = hdr0.A := by
              dsimp only [s4]; rw [hS3Hdr0.2.2.2.2, BitVec.toNat_ofNat]
              exact Nat.mod_eq_of_lt (by omega)
            have hM0 : s4.M0.toNat = hdr0.M := by
              dsimp only [s4]; rw [hS3Hdr0.1, BitVec.toNat_ofNat]
              exact Nat.mod_eq_of_lt (by omega)
            have hI1 : s4.I1.toNat = hdr1.I := by
              dsimp only [s4]; rw [hS3Hdr1.2.1, BitVec.toNat_ofNat]
              exact Nat.mod_eq_of_lt (by omega)
            have hL1 : s4.L1.toNat = hdr1.L := by
              dsimp only [s4]; rw [hS3Hdr1.2.2.1, BitVec.toNat_ofNat]
              exact Nat.mod_eq_of_lt (by omega)
            have hO1 : s4.O1.toNat = hdr1.O := by
              dsimp only [s4]; rw [hS3Hdr1.2.2.2.1, BitVec.toNat_ofNat]
              exact Nat.mod_eq_of_lt (by omega)
            have hA1 : s4.A1.toNat = hdr1.A := by
              dsimp only [s4]; rw [hS3Hdr1.2.2.2.2, BitVec.toNat_ofNat]
              exact Nat.mod_eq_of_lt (by omega)
            have hM1 : s4.M1.toNat = hdr1.M := by
              dsimp only [s4]; rw [hS3Hdr1.1, BitVec.toNat_ofNat]
              exact Nat.mod_eq_of_lt (by omega)
            have hI01 : hdr0.I = hdr1.I := by
              rw [← hI0, ← hI1]; change s3.I0.toNat = s3.I1.toNat; rw [hIeq]
            have hO01 : hdr0.O = hdr1.O := by
              rw [← hO0, ← hO1]; change s3.O0.toNat = s3.O1.toNat; rw [hOeq]
            have hOBnd0 : hdr0.O ≤ fdCecMaxOutNat := by
              rw [← hO0]; exact hOBnd
            have hRmap' : parseRMap rmapBs hdr0.I hdr0.L hdr1.L = some rm := by
              rwa [← hI0, ← hL0, ← hL1]
            have hRmWf := parseRMap_wf hRmap'
            have hL1Lt : hdr1.L < 2 ^ 32 := by unfold aigerMaxM at hM1Bd; omega
            have hI0Lt : hdr0.I < 2 ^ 32 := by unfold aigerMaxM at hM0Bd; omega
            have hNFreeLe : rm.nFree ≤ hdr1.L := by
              have hCf : rm.nFree = countFreeBefore rm.entries rm.entries.size := rfl
              rw [hCf]
              exact Nat.le_trans (countFreeBefore_le rm.entries rm.entries.size)
                (Nat.le_of_eq hRmWf.entries_sz)
            have hNFreeLt : rm.nFree < 2 ^ 32 := by omega
            have hNMappedLe : fdNMapped rm ≤ hdr1.L := by
              unfold fdNMapped; rw [hRmWf.entries_sz]; exact Nat.sub_le _ _
            have hNMappedLt : fdNMapped rm < 2 ^ 32 := by omega
            have hPiCLt : rm.piConsts.length < 2 ^ 32 := by
              have hMapLen : (rm.piConsts.map Prod.fst).length = rm.piConsts.length := by simp
              have hLe := pairwise_lt_bound_le 0 hdr0.I (rm.piConsts.map Prod.fst)
                hRmWf.pi_sorted (fun _ _ => Nat.zero_le _) (fun x hx => by
                  rw [List.mem_map] at hx
                  rcases hx with ⟨p, hp, rfl⟩
                  exact hRmWf.pi_bd p hp)
              rw [hMapLen] at hLe; omega
            have hNF4 : s4.n_free.toNat = rm.nFree := by
              dsimp only [s4]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNFreeLt]
            have hNM4 : s4.n_mapped.toNat = fdNMapped rm := by
              dsimp only [s4]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNMappedLt]
            have hNP4 : s4.n_pi_const.toNat = rm.piConsts.length := by
              dsimp only [s4]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hPiCLt]
            have hI0Max : s4.I0.toNat ≤ fdAigerMaxMNat := by
              unfold fdAigerMaxMNat aigerMaxM at *; omega
            have hL0Max : s4.L0.toNat ≤ fdAigerMaxMNat := by
              unfold fdAigerMaxMNat aigerMaxM at *; omega
            have hA0Max : s4.A0.toNat ≤ fdAigerMaxMNat := by
              unfold fdAigerMaxMNat aigerMaxM at *; omega
            have hL1Max : s4.L1.toNat ≤ fdAigerMaxMNat := by
              unfold fdAigerMaxMNat aigerMaxM at *; omega
            have hA1Max : s4.A1.toNat ≤ fdAigerMaxMNat := by
              unfold fdAigerMaxMNat aigerMaxM at *; omega
            have hNFLe : s4.n_free.toNat ≤ s4.L1.toNat := by omega
            have hNMLe : s4.n_mapped.toNat ≤ s4.L1.toNat := by omega
            clear hm4 hm4'
            sym =>
              fcall hSetupLayout
              tactic =>
                rename_i okS s5 cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 m5 hSOk hSFail
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      have ⟨hNPiM, hNGM, hNOM, hNOutBnd, hMaxN, hCecLen, hCecBsLen,
                          hPiLen, hR1Len, hLn0Len, hOut0Len, hLn1Len, hOut1Len,
                          hm5, hPres, hArenaPtrs⟩ := hSOk ‹okS = true›
                      clear hSOk hSFail hm4''
                      rcases hPres with
                        ⟨hP_a0p, hP_a0l, hP_p0, hP_a1p, hP_a1l, hP_p1, hP_rmp, hP_rml,
                         hP_wp, hP_wc, hP_M0, hP_I0, hP_L0, hP_O0, hP_A0,
                         hP_M1, hP_I1, hP_L1, hP_O1, hP_A1, hP_nf, hP_nm, hP_np⟩
                      have hP_a0p' : s5.aig0_ptr = d.aig0_ptr := hP_a0p.trans hS3Ptrs.2.2.1
                      have hP_a0l' : s5.aig0_len = d.aig0_len := hP_a0l.trans hS3Ptrs.2.2.2.1
                      have hP_a1p' : s5.aig1_ptr = d.aig1_ptr := hP_a1p.trans hS3Ptrs.2.2.2.2.1
                      have hP_a1l' : s5.aig1_len = d.aig1_len := hP_a1l.trans hS3Ptrs.2.2.2.2.2.1
                      have hP_rmp' : s5.rmap_ptr = d.rmap_ptr :=
                        hP_rmp.trans hS3Ptrs.2.2.2.2.2.2.1
                      have hP_rml' : s5.rmap_len = d.rmap_len :=
                        hP_rml.trans hS3Ptrs.2.2.2.2.2.2.2
                      have hP_wp' : s5.work_ptr = d.work_ptr := hP_wp.trans hS3Ptrs.1
                      have hP_wc' : s5.work_cap = d.work_cap := hP_wc.trans hS3Ptrs.2.1
                      have hLay : FdLayoutWf s5 cx aig0Bs aig1Bs rmapBs := by
                        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hArenaPtrs⟩
                        · rw [hP_a0l']; exact hA0Len.symm
                        · rw [hP_a1l']; exact hA1Len.symm
                        · rw [hP_rml']; exact hRmLen.symm
                        · rw [hP_a0p']; exact hA0Ne0
                        · rw [hP_a1p']; exact hA1Ne0
                        · rw [hP_a0p', hP_a0l']; exact hA0Nw
                        · rw [hP_a1p', hP_a1l']; exact hA1Nw
                        · rw [hP_rml', hP_rmp']; exact hRmOk
                        · rw [hP_wp']; exact hWNe0
                        · rw [hP_wp']; exact hWAlign
                        · rw [hP_wp', hP_wc']; exact hWNw
                        · rw [hP_wp']; exact hCxLo
                        · rw [hP_wp', hP_wc']; exact hCxHi
                      have hInit : Fd19InitOk s5 cx aig0Bs aig1Bs rmapBs cec2Bs piVal r1Latch
                          lnxt0 out0 lnxt1 out1 hdr0 hdr1 rm := by
                        refine ⟨⟨_, hHdr0⟩, ⟨_, hHdr1⟩, hC0, hC1, hRmap', hI01, hO01, hOBnd0,
                          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
                          ?_, ?_, ?_, hNOutBnd, hMaxN, hCecLen, hCecBsLen,
                          ?_, ?_, ?_, ?_, ?_, ?_, hLay⟩
                        · rw [hP_M0, hM0]
                        · rw [hP_I0, hI0]
                        · rw [hP_L0, hL0]
                        · rw [hP_O0, hO0]
                        · rw [hP_A0, hA0]
                        · rw [hP_M1, hM1]
                        · rw [hP_I1, hI1]
                        · rw [hP_L1, hL1]
                        · rw [hP_O1, hO1]
                        · rw [hP_A1, hA1]
                        · rw [hP_nf, hNF4]
                        · rw [hP_nm, hNM4]
                        · rw [hP_np, hNP4]
                        · rw [hNPiM, hI0, hL0, hNF4]
                        · rw [hNGM, hA0, hA1]
                        · rw [hNOM, hO0, hNM4]
                        · rw [hPiLen, hI0]
                        · rw [hR1Len, hL1]
                        · rw [hLn0Len, hL0]
                        · rw [hOut0Len, hO0]
                        · rw [hLn1Len, hL1]
                        · rw [hOut1Len, hO1, ← hO01]
                      have hm5' : (bytesMem s5.aig0_ptr aig0Bs ⋆ bytesMem s5.aig1_ptr aig1Bs ⋆
                          bytesMem s5.rmap_ptr rmapBs ⋆
                          fdArenaMem s5 cx cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆
                          (cecPairDescMem descPtr d ⋆ R)) m5 := by
                        rw [hP_a0p', hP_a1p', hP_rmp']
                        framecalc using hm5
                      clear hm5
                      sym =>
                        fcall hCheckResets using hm5'
                        tactic =>
                          rename_i okC lnxt0' m6 hLn0' hCOk
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                obtain ⟨ln0, lr0, p20, ln1, lr1, p21, hLat0, hLat1, hReset⟩ :=
                                  hCOk ‹okC = true›
                                have hInit' : Fd19InitOk s5 cx aig0Bs aig1Bs rmapBs cec2Bs
                                    piVal r1Latch lnxt0' out0 lnxt1 out1 hdr0 hdr1 rm := by
                                  rcases hInit with
                                    ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13,
                                     x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24,
                                     x25, x26, x27, x28, x29, x30, _, x32, x33, x34, x35⟩
                                  exact ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13,
                                    x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24,
                                    x25, x26, x27, x28, x29, x30, hLn0', x32, x33, x34, x35⟩
                                have hHm : (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
                                    bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
                                    fdArenaMem s5 cx cec2Bs piVal r1Latch lnxt0' out0 lnxt1 out1 ⋆
                                    R) m6 := by
                                  rw [hP_a0p', hP_a1p', hP_rmp'] at hm
                                  framecalc using hm
                                exact hOk cx s5 cec2Bs piVal r1Latch lnxt0' out0 lnxt1 out1
                                  hdr0 hdr1 rm ln0 lr0 p20 ln1 lr1 p21 m6 hCxNe0 hInit'
                                  (by rw [hP_p0]; dsimp only [s4]; exact hHdr0)
                                  (by rw [hP_p1]; dsimp only [s4]; exact hHdr1)
                                  hLat0
                                  hLat1
                                  hReset hP_wp' hP_wc' hP_a0p' hP_a1p' hP_rmp' hHm
                            · ftactic =>
                                clear hCOk hInit hm5'
                                have hPi5 : piVal.length = s5.I0.toNat := by
                                  rw [hP_I0]; exact hPiLen
                                have hR15 : r1Latch.length = s5.L1.toNat := by
                                  rw [hP_L1]; exact hR1Len
                                have hLn05 : lnxt0'.length = s5.L0.toNat := by
                                  rw [hP_L0, hL0]; exact hLn0'
                                have hOut05 : out0.length = s5.O0.toNat := by
                                  rw [hP_O0]; exact hOut0Len
                                have hLn15 : lnxt1.length = s5.L1.toNat := by
                                  rw [hP_L1]; exact hLn1Len
                                have hOut15 : out1.length = s5.O1.toNat := by
                                  rw [hP_O1]; exact hOut1Len
                                have hOeq5 : s5.O0 = s5.O1 := by
                                  rw [hP_O0, hP_O1]; dsimp only [s4]; exact hOeq
                                have hHi5 : cx.toNat + fdCtxBytesNat ≤
                                    s5.work_ptr.toNat + s5.work_cap.toNat := by
                                  rw [hP_wp', hP_wc']; exact hCxHi
                                have hNw5 : s5.work_ptr.toNat + s5.work_cap.toNat < 2 ^ 64 := by
                                  rw [hP_wp', hP_wc']; exact hWNw
                                have hmF0 : (fdArenaMem s5 cx cec2Bs piVal r1Latch lnxt0' out0
                                    lnxt1 out1 ⋆ (cecPairDescMem descPtr d ⋆
                                    bytesMem d.aig0_ptr aig0Bs ⋆ bytesMem d.aig1_ptr aig1Bs ⋆
                                    bytesMem d.rmap_ptr rmapBs ⋆ R)) m6 := by
                                  rw [hP_a0p', hP_a1p', hP_rmp'] at hm
                                  framecalc using hm
                                have hmF1 : ((fun mA =>
                                    ∃ x : {bs : List UInt8 // bs.length = s5.work_cap.toNat},
                                      bytesMem s5.work_ptr x.1 mA) ⋆
                                    (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
                                    bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
                                    R)) m6 :=
                                  sep_mono (fun mA hA => by
                                    obtain ⟨wBs', hWLen', hmW'⟩ := fdArenaMem_to_workBytes s5 cx
                                      cec2Bs piVal r1Latch lnxt0' out0 lnxt1 out1 hCecBsLen hPi5
                                      hR15 hLn05 hOut05 hLn15 hOut15 hOeq5 hArenaPtrs hHi5 hNw5
                                      mA hA
                                    exact ⟨⟨wBs', hWLen'⟩, hmW'⟩) hmF0
                                obtain ⟨⟨workBs', hWLen'⟩, hmF2⟩ := sep_ex_l.mp hmF1
                                rw [hP_wp'] at hmF2
                                rw [hP_wc'] at hWLen'
                                exact hFail workBs' m6 hWLen' (by framecalc using hmF2)
                  · ftactic =>
                      have hmS := hSFail ‹okS = false›
                      clear hSOk hSFail hm4''
                      rw [show s4.work_ptr = d.work_ptr from hS3Ptrs.1,
                        show s4.work_cap = d.work_cap from hS3Ptrs.2.1] at hmS
                      have hmS0 : (region (cx + 200#64)
                          (d.work_ptr.toNat + d.work_cap.toNat - (cx.toNat + fdCtxBytesNat)) ⋆
                          (fdCtxMem cx s5 ⋆ bytesMem d.work_ptr workPre ⋆
                          cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
                          bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R)) m5 := by
                        rw [show cx + 200#64 = cx + BitVec.ofNat 64 fdCtxBytesNat from rfl]
                        framecalc using hmS
                      have hmS0' : ((fun mP =>
                          ∃ x : {bs : List UInt8 //
                            bs.length = d.work_ptr.toNat + d.work_cap.toNat -
                              (cx.toNat + fdCtxBytesNat)},
                            bytesMem (cx + 200#64) x.1 mP) ⋆
                          (fdCtxMem cx s5 ⋆ bytesMem d.work_ptr workPre ⋆
                          cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
                          bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R)) m5 :=
                        sep_mono (fun _ hR => by
                          obtain ⟨bs', hl', hm'⟩ := region_to_bytesMem (by omega) hR
                          exact ⟨⟨bs', hl'⟩, hm'⟩) hmS0
                      obtain ⟨⟨postBs', hPostLen'⟩, hmS1⟩ := sep_ex_l.mp hmS0'
                      exact fdCtxMem_failGlue descPtr cx d aig0Bs aig1Bs rmapBs workPre postBs'
                        R Q s5 m5 hCxLo hCxHi hWNw hPreLen hPostLen' hFail
                        (by framecalc using hmS1)
        · ftactic =>
            exact fdCtxMem_failGlue descPtr cx d aig0Bs aig1Bs rmapBs workPre workPost
              R Q s4 _ hCxLo hCxHi hWNw hPreLen hPostLen hFail (by framecalc using hm)

private def fd19_init_ctx_mid_expr (cx : BitVec 64) : Expr Val Cont [Ty.bits 64] :=
  Expr.call (as := [Ty.bits 64, Ty.bits 32]) (bs := [Ty.bool]) "fd19_parse_hdr"
    (Arg.var cx, Arg.imm 1, PUnit.unit) fun p =>
    Expr.jnz (Arg.var p.fst)
      (Expr.let_
        { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
          args := (Arg.var cx, Arg.imm 140, PUnit.unit) } fun p =>
        Expr.load (Ty.bits 32) (Arg.var p.fst) fun ld =>
          Expr.let_
            { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
              args := (Arg.var cx, Arg.imm 160, PUnit.unit) } fun p =>
            Expr.load (Ty.bits 32) (Arg.var p.fst) fun ld_1 =>
              Expr.let_
                { sig := [Ty.bits 32, Ty.bits 32],
                  code := OpCode.cmp CmpOp.ne (Ty.bits 32) Ty.bool,
                  args := (Arg.var ld, Arg.var ld_1, PUnit.unit) } fun p =>
                Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0, PUnit.unit))
                  (Expr.let_
                    { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                      args := (Arg.var cx, Arg.imm 148, PUnit.unit) } fun p =>
                    Expr.load (Ty.bits 32) (Arg.var p.fst) fun ld =>
                      Expr.let_
                        { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                          args := (Arg.var cx, Arg.imm 168, PUnit.unit) } fun p =>
                        Expr.load (Ty.bits 32) (Arg.var p.fst) fun ld_2 =>
                          Expr.let_
                            { sig := [Ty.bits 32, Ty.bits 32],
                              code := OpCode.cmp CmpOp.ne (Ty.bits 32) Ty.bool,
                              args := (Arg.var ld, Arg.var ld_2, PUnit.unit) } fun p =>
                            Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0, PUnit.unit))
                              (Expr.let_
                                { sig := [Ty.bits 64, Ty.bits 64],
                                  code := OpCode.add (Ty.bits 64),
                                  args := (Arg.var cx, Arg.imm 148, PUnit.unit) } fun p =>
                                Expr.load (Ty.bits 32) (Arg.var p.fst) fun ld =>
                                  Expr.let_
                                    { sig := [Ty.bits 32, Ty.bits 32],
                                      code := OpCode.cmp CmpOp.ugt (Ty.bits 32) Ty.bool,
                                      args := (Arg.var ld, Arg.imm 65536, PUnit.unit) } fun p =>
                                    Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0, PUnit.unit))
                                      (fd19_init_ctx_tail_expr cx))))
      (Expr.ret (Arg.imm 0, PUnit.unit))

private theorem fd19_init_ctx_mid_wp (Γ : Env)
    (hParseHdr : Γ.Has "fd19_parse_hdr" fd19ParseHdrSpec)
    (hScanRmap : Γ.Has "fd_scan_rmap" fdScanRmapSpec)
    (hSetupLayout : Γ.Has "fd_setup_layout" fdSetupLayoutSpec)
    (hCheckResets : Γ.Has "fd19_check_resets" fd19CheckResetsSpec)
    (descPtr cx : BitVec 64) (Q : BitVec 64 × PUnit → Mem 64 → Prop)
    (X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop)
    (d : CecPairDescState) (aig0Bs aig1Bs rmapBs workPre workPost : List UInt8)
    (R : Mem 64 → Prop) (s2 : FdCtxState) (hdr0 : AigerHdr19)
    (hA0Len : aig0Bs.length = d.aig0_len.toNat)
    (hA1Len : aig1Bs.length = d.aig1_len.toNat)
    (hRmLen : rmapBs.length = d.rmap_len.toNat)
    (hCxNe0 : cx ≠ 0#64)
    (hCxLo : d.work_ptr.toNat ≤ cx.toNat)
    (hCxHi : cx.toNat + fdCtxBytesNat ≤ d.work_ptr.toNat + d.work_cap.toNat)
    (hWNe0 : d.work_ptr ≠ 0#64)
    (hWAlign : d.work_ptr.toNat % 8 = 0)
    (hWNw : d.work_ptr.toNat + d.work_cap.toNat < 2 ^ 64)
    (hPreLen : workPre.length = cx.toNat - d.work_ptr.toNat)
    (hPostLen : workPost.length = d.work_ptr.toNat + d.work_cap.toNat - (cx.toNat + fdCtxBytesNat))
    (hRmOk : d.rmap_len ≠ 0#64 → d.rmap_ptr ≠ 0#64 ∧ d.rmap_ptr.toNat + d.rmap_len.toNat < 2 ^ 64)
    (hA0Ne0 : d.aig0_ptr ≠ 0#64)
    (hA0Nw : d.aig0_ptr.toNat + d.aig0_len.toNat < 2 ^ 64)
    (hA1Ne0 : d.aig1_ptr ≠ 0#64)
    (hA1Nw : d.aig1_ptr.toNat + d.aig1_len.toNat < 2 ^ 64)
    (hHdr0 : parseAigerHdr19 aig0Bs = some (hdr0, s2.pos0.toNat))
    (hC0 : hdr0.C = 0)
    (hS2Ptrs : s2.work_ptr = d.work_ptr ∧ s2.work_cap = d.work_cap ∧
      s2.aig0_ptr = d.aig0_ptr ∧ s2.aig0_len = d.aig0_len ∧
      s2.aig1_ptr = d.aig1_ptr ∧ s2.aig1_len = d.aig1_len ∧
      s2.rmap_ptr = d.rmap_ptr ∧ s2.rmap_len = d.rmap_len)
    (hS2Hdr0 : s2.M0 = BitVec.ofNat 32 hdr0.M ∧ s2.I0 = BitVec.ofNat 32 hdr0.I ∧
      s2.L0 = BitVec.ofNat 32 hdr0.L ∧ s2.O0 = BitVec.ofNat 32 hdr0.O ∧
      s2.A0 = BitVec.ofNat 32 hdr0.A)
    (hFail : ∀ workBs' : List UInt8, ∀ m',
      workBs'.length = d.work_cap.toNat →
      (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆ bytesMem d.aig1_ptr aig1Bs ⋆
        bytesMem d.rmap_ptr rmapBs ⋆ bytesMem d.work_ptr workBs' ⋆ R) m' →
      Q (0#64, PUnit.unit) m')
    (hOk : ∀ cxPtr s cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 hdr0 hdr1 rm
        ln0 lr0 p20 ln1 lr1 p21 m',
      cxPtr ≠ 0#64 →
      Fd19InitOk s cxPtr aig0Bs aig1Bs rmapBs cec2Bs piVal r1Latch
        lnxt0 out0 lnxt1 out1 hdr0 hdr1 rm →
      parseAigerHdr19 aig0Bs = some (hdr0, s.pos0.toNat) →
      parseAigerHdr19 aig1Bs = some (hdr1, s.pos1.toNat) →
      parseLatchesAux aig0Bs hdr0.I hdr0.M hdr0.L 0 s.pos0.toNat { toList := [] } { toList := [] } =
        some (ln0, lr0, p20) →
      parseLatchesAux aig1Bs hdr1.I hdr1.M hdr1.L 0 s.pos1.toNat { toList := [] } { toList := [] } =
        some (ln1, lr1, p21) →
      Fd19ResetCompatArrays lr0 lr1 rm hdr1.L →
      s.work_ptr = d.work_ptr → s.work_cap = d.work_cap →
      s.aig0_ptr = d.aig0_ptr → s.aig1_ptr = d.aig1_ptr → s.rmap_ptr = d.rmap_ptr →
      (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆ bytesMem d.aig1_ptr aig1Bs ⋆
        bytesMem d.rmap_ptr rmapBs ⋆
        fdArenaMem s cxPtr cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆ R) m' →
      Q (cxPtr, PUnit.unit) m')
    (m2 : Mem 64)
    (hm2 : (fdCtxMem cx s2 ⋆
      bytesMem d.work_ptr workPre ⋆ bytesMem (cx + 200#64) workPost ⋆
      cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
      bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R) m2) :
    wp Γ Q X (fd19_init_ctx_mid_expr cx) m2 := by
  unfold fd19_init_ctx_mid_expr
  have failGlue : ∀ (s : FdCtxState) (mF : Mem 64),
      (fdCtxMem cx s ⋆ bytesMem d.work_ptr workPre ⋆ bytesMem (cx + 200#64) workPost ⋆
        cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
        bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R) mF →
      Q (0#64, PUnit.unit) mF := fun s mF hmF =>
    fdCtxMem_failGlue descPtr cx d aig0Bs aig1Bs rmapBs workPre workPost
      R Q s mF hCxLo hCxHi hWNw hPreLen hPostLen hFail hmF
  have hb1 : (1 == 0#32) = false := rfl
  have hA1NwS : s2.aig1_ptr.toNat + s2.aig1_len.toNat < 2 ^ 64 := by
    rw [hS2Ptrs.2.2.2.2.1, hS2Ptrs.2.2.2.2.2.1]; exact hA1Nw
  have hA1Ne0S : s2.aig1_ptr ≠ 0#64 := by rw [hS2Ptrs.2.2.2.2.1]; exact hA1Ne0
  have hA1LenS : aig1Bs.length = s2.aig1_len.toNat := by
    rw [hS2Ptrs.2.2.2.2.2.1]; exact hA1Len
  sym =>
    fcall hParseHdr
    tactic =>
      rename_i ok1 s3 m3 hPost1
      simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hPost1 hm
      sym =>
        fsteps_nogrp
        · tactic =>
            obtain ⟨hdr1, pos1, hHdr1, hC1, rfl⟩ := hPost1 ‹ok1 = true›
            clear hPost1 hm
            rename_i hm3
            simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hm3
            let s3 : FdCtxState :=
              { s2 with
                pos1 := BitVec.ofNat 64 pos1,
                M1 := BitVec.ofNat 32 hdr1.M, I1 := BitVec.ofNat 32 hdr1.I,
                L1 := BitVec.ofNat 32 hdr1.L, O1 := BitVec.ofNat 32 hdr1.O,
                A1 := BitVec.ofNat 32 hdr1.A }
            rw [hS2Ptrs.2.2.2.2.1] at hm3
            rw [fdCtxMem_unfold_u32] at hm3
            sym =>
              fsteps_nogrp
              · ftactic =>
                  rw [← fdCtxMem_unfold_u32] at hm3
                  exact failGlue _ _ (by framecalc using hm3)
              · ftactic =>
                  rw [← fdCtxMem_unfold_u32] at hm3
                  exact failGlue _ _ (by framecalc using hm3)
              · ftactic =>
                  rw [← fdCtxMem_unfold_u32] at hm3
                  exact failGlue _ _ (by framecalc using hm3)
              · tactic =>
                  rw [← fdCtxMem_unfold_u32] at hm3
                  have hm3' : (fdCtxMem cx s3 ⋆ bytesMem d.work_ptr workPre ⋆
                      bytesMem (cx + 200#64) workPost ⋆ cecPairDescMem descPtr d ⋆
                      bytesMem d.aig0_ptr aig0Bs ⋆ bytesMem d.aig1_ptr aig1Bs ⋆
                      bytesMem d.rmap_ptr rmapBs ⋆ R) m3 := by
                    framecalc using hm3
                  clear hm3
                  rename_i hI01 hO01
                  have hIeq : s3.I0 = s3.I1 := hI01
                  have hOeq : s3.O0 = s3.O1 := hO01
                  have hOBnd : s3.O0.toNat ≤ 65536 := Nat.not_lt.mp hc
                  have ⟨_, _, _, _, _, _, _, hPos1Le, _⟩ := parseAigerHdr19_props hHdr1
                  have hPos1 : s3.pos1.toNat = pos1 := by
                    change (BitVec.ofNat 64 pos1).toNat = pos1
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                  exact fd19_init_ctx_tail_wp Γ hScanRmap hSetupLayout hCheckResets
                    descPtr cx Q X d aig0Bs aig1Bs rmapBs workPre workPost R s3 hdr0 hdr1
                    hA0Len hA1Len hRmLen hCxNe0 hCxLo hCxHi hWNe0 hWAlign hWNw hPreLen hPostLen
                    hA0Ne0 hA0Nw hA1Ne0 hA1Nw hRmOk hHdr0 (by rwa [hPos1]) hC0 hC1
                    hS2Ptrs hS2Hdr0 ⟨rfl, rfl, rfl, rfl, rfl⟩
                    hIeq hOeq hOBnd hFail hOk m3 hm3'
        · ftactic =>
            rw [hS2Ptrs.2.2.2.2.1] at hm
            exact failGlue s3 _ (by framecalc using hm)

/-- FrameCalc V2 WP soundness for `fd19_init_ctx`. -/
public theorem fd19_init_ctx_wp (Γ : Env)
    (hParseHdr : Γ.Has "fd19_parse_hdr" fd19ParseHdrSpec)
    (hScanRmap : Γ.Has "fd_scan_rmap" fdScanRmapSpec)
    (hSetupLayout : Γ.Has "fd_setup_layout" fdSetupLayoutSpec)
    (hCheckResets : Γ.Has "fd19_check_resets" fd19CheckResetsSpec) :
    ∀ xs m Q X, fd19InitCtxSpec xs m Q X → Func.wp Γ fd19_init_ctx_body xs m Q X := by
  rintro ⟨descPtr, ⟨⟩⟩ m Q X
    ⟨d, aig0Bs, aig1Bs, rmapBs, workBs, R,
      hDescNe0, hA0Len, hA1Len, hRmLen, hWCap, hm, hFail, hOk⟩
  have hDescMemEq : cecPairDescMem descPtr d = (array64 descPtr
      [d.aig0_ptr, d.aig0_len, d.aig1_ptr, d.aig1_len,
       d.rmap_ptr, d.rmap_len, d.work_ptr, d.work_cap]) := by
    unfold cecPairDescMem; rfl
  rw [hDescMemEq] at hm
  sym =>
    fsteps_nogrp
    · ftactic => exact hFail workBs m hWCap (by rw [hDescMemEq]; exact hm)
    · ftactic => exact hFail workBs m hWCap (by rw [hDescMemEq]; exact hm)
    · ftactic => exact hFail workBs m hWCap (by rw [hDescMemEq]; exact hm)
    · ftactic => exact hFail workBs m hWCap (by rw [hDescMemEq]; exact hm)
    · ftactic => exact hFail workBs m hWCap (by rw [hDescMemEq]; exact hm)
    · ftactic => exact hFail workBs m hWCap (by rw [hDescMemEq]; exact hm)
    · ftactic => exact hFail workBs m hWCap (by rw [hDescMemEq]; exact hm)
    · ftactic => exact hFail workBs m hWCap (by rw [hDescMemEq]; exact hm)
    · ftactic => exact hFail workBs m hWCap (by rw [hDescMemEq]; exact hm)
    · tactic =>
        let P_rm : PUnit → Mem 64 → Prop := fun () m' =>
          m' = m ∧ (d.rmap_len ≠ 0#64 → d.rmap_ptr ≠ 0#64 ∧
            d.rmap_ptr.toNat + d.rmap_len.toNat < 2 ^ 64)
        refine wp_join_group (ts := []) P_rm ?_ (fun _ _ => by
          sym =>
            fsteps_nogrp
            · ftactic => exact hFail workBs m hWCap (by rw [hDescMemEq]; exact hm)
            · ftactic => exact hFail workBs m hWCap (by rw [hDescMemEq]; exact hm)
            · ftactic =>
                refine ⟨rfl, fun hRm => ⟨‹¬ d.rmap_ptr = 0#64›, ?_⟩⟩
                have := ‹¬ d.rmap_ptr + d.rmap_len < d.rmap_ptr›
                c0_bv_omega [hRm]
            · ftactic => exact ⟨rfl, fun hRm => absurd ‹d.rmap_len = 0#64› hRm⟩)
        rintro _ ⟨⟩ m0 ⟨hmEq, hRmOk⟩
        subst hmEq
        let wEnd := d.work_ptr + d.work_cap
        let alignedEnd := wEnd &&& 0xFFFFFFFFFFFFFFF8#64
        let cx := alignedEnd - 200#64
        have hWCapGe : 200 ≤ d.work_cap.toNat := by
          have h : ¬ d.work_cap.toNat < BitVec.toNat (200#64 : BitVec 64) :=
            ‹¬ d.work_cap.toNat < BitVec.toNat 200›
          rw [show BitVec.toNat (200#64 : BitVec 64) = 200 from rfl] at h
          omega
        have hWNw : d.work_ptr.toNat + d.work_cap.toNat < 2 ^ 64 := by
          have := ‹¬ (d.work_ptr.toNat + d.work_cap.toNat) % 2 ^ 64 < d.work_ptr.toNat›
          c0_bv_omega
        have hW200 : (d.work_ptr.toNat + BitVec.toNat (200#64 : BitVec 64)) % 2 ^ 64 =
            d.work_ptr.toNat + 200 := by
          have : (BitVec.toNat (200#64 : BitVec 64)) = 200 := rfl
          rw [this, Nat.mod_eq_of_lt (by omega)]
        have hAlGe : d.work_ptr.toNat + 200 ≤ alignedEnd.toNat := by
          have h1 := ‹¬ (d.work_ptr + d.work_cap &&& 18446744073709551608).toNat <
            (d.work_ptr.toNat + BitVec.toNat 200) % 2 ^ 64›
          change
            ¬ alignedEnd.toNat < (d.work_ptr.toNat + BitVec.toNat (200#64 : BitVec 64)) % 2 ^ 64
            at h1
          rw [hW200] at h1
          omega
        have hAlLe : alignedEnd.toNat ≤ d.work_ptr.toNat + d.work_cap.toNat := by
          have hAnd : (wEnd &&& 0xFFFFFFFFFFFFFFF8#64).toNat ≤ wEnd.toNat := by
            rw [BitVec.toNat_and]; exact Nat.and_le_left
          have hWE : wEnd.toNat = d.work_ptr.toNat + d.work_cap.toNat := by
            dsimp only [wEnd]; c0_bv_omega [hWNw]
          dsimp only [alignedEnd]; omega
        have hCxEq : cx.toNat = alignedEnd.toNat - 200 := by
          dsimp only [cx]
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]
          rfl
        have hCxLo : d.work_ptr.toNat ≤ cx.toNat := by omega
        have hCxHi : cx.toNat + fdCtxBytesNat ≤ d.work_ptr.toNat + workBs.length := by
          have hFd : fdCtxBytesNat = 200 := rfl
          rw [hWCap, hFd]; omega
        have hWLenNw : d.work_ptr.toNat + workBs.length < 2 ^ 64 := by omega
        have hWorkSplit : ∀ mW, bytesMem d.work_ptr workBs mW →
            ∃ (u64s : List (BitVec 64)) (u32s : List (BitVec 32)),
              u64s.length = 17 ∧ u32s.length = 16 ∧
              (bytesMem d.work_ptr (workBs.take (cx.toNat - d.work_ptr.toNat)) ⋆
                array64 cx u64s ⋆ array (t := i32) (cx + 136#64) u32s ⋆
                bytesMem (cx + 200#64) (workBs.drop (cx.toNat - d.work_ptr.toNat + 200))) mW :=
          fun mW hmW => workBytes_split_fdCtx_arrays d.work_ptr cx workBs hCxLo hCxHi hWLenNw mW hmW
        have hmWork : (bytesMem d.work_ptr workBs ⋆
            (array64 descPtr [d.aig0_ptr, d.aig0_len, d.aig1_ptr, d.aig1_len,
                d.rmap_ptr, d.rmap_len, d.work_ptr, d.work_cap] ⋆
              bytesMem d.aig0_ptr aig0Bs ⋆ bytesMem d.aig1_ptr aig1Bs ⋆
              bytesMem d.rmap_ptr rmapBs ⋆ R)) m0 := by
          framecalc using hm
        have hmEx := sep_mono hWorkSplit hmWork
        simp only [sep_ex_l, sep_pure_l] at hmEx
        rcases hmEx with ⟨u64s, u32s, hu64, hu32, hmSplit⟩
        clear hmWork hm
        obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, rfl⟩ :=
          list17_unpack u64s hu64
        obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, rfl⟩ :=
          list16_unpack u32s hu32
        sym =>
          fsteps_nogrp
          · tactic =>
              let s1 : FdCtxState :=
                { aig0_ptr := d.aig0_ptr, aig0_len := d.aig0_len, pos0 := 0#64,
                  aig1_ptr := d.aig1_ptr, aig1_len := d.aig1_len, pos1 := 0#64,
                  rmap_ptr := d.rmap_ptr, rmap_len := d.rmap_len,
                  work_ptr := d.work_ptr, work_cap := d.work_cap,
                  cec2_len := u10, pi_val := u11, remap1_latch := u12,
                  lnxt0 := u13, out0 := u14, lnxt1 := u15, out1 := u16,
                  M0 := v0, I0 := v1, L0 := v2, O0 := v3, A0 := v4,
                  M1 := v5, I1 := v6, L1 := v7, O1 := v8, A1 := v9,
                  n_free := v10, n_mapped := v11, n_pi_const := v12,
                  n_pi_m := v13, n_gates_m := v14, n_out_m := v15 }
              have hA0Nw : s1.aig0_ptr.toNat + s1.aig0_len.toNat < 2 ^ 64 := by
                have := ‹¬ (d.aig0_ptr.toNat + d.aig0_len.toNat) % 2 ^ 64 < d.aig0_ptr.toNat›
                dsimp only [s1]; c0_bv_omega
              have hA1Nw : s1.aig1_ptr.toNat + s1.aig1_len.toNat < 2 ^ 64 := by
                have := ‹¬ (d.aig1_ptr.toNat + d.aig1_len.toNat) % 2 ^ 64 < d.aig1_ptr.toNat›
                dsimp only [s1]; c0_bv_omega
              have hPreLen : (workBs.take (cx.toNat - d.work_ptr.toNat)).length =
                  cx.toNat - d.work_ptr.toNat := by simp; omega
              have hPostLen : (workBs.drop (cx.toNat - d.work_ptr.toNat + 200)).length =
                  d.work_ptr.toNat + d.work_cap.toNat - (cx.toNat + fdCtxBytesNat) := by
                have hFd : fdCtxBytesNat = 200 := rfl
                simp [hWCap, hFd]; omega
              rename_i dm9 dhm8 dm8 dhm7 dm7 dhm6 dm6 dhm5 dm5 dhm4 dm4 dhm3 dm3
                dhm2 dm2 dhm1 dm1 dhm0 mCur hmCur
              have hmS1 : (fdCtxMem cx s1 ⋆
                  bytesMem d.work_ptr (workBs.take (cx.toNat - d.work_ptr.toNat)) ⋆
                  bytesMem (cx + 200#64) (workBs.drop (cx.toNat - d.work_ptr.toNat + 200)) ⋆
                  cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
                  bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R) mCur := by
                rw [hDescMemEq]
                unfold fdCtxMem FdCtxState.u64s FdCtxState.u32s
                dsimp only [s1]
                framecalc using hmCur
              clear hmCur hmSplit hWorkSplit
              clear_value mCur
              clear dm9 dhm8 dm8 dhm7 dm7 dhm6 dm6 dhm5 dm5 dhm4 dm4 dhm3 dm3
                dhm2 dm2 dhm1 dm1 dhm0
              have hCxHi' : cx.toNat + fdCtxBytesNat ≤ d.work_ptr.toNat + d.work_cap.toNat := by
                rw [← hWCap]; exact hCxHi
              have hCxNe0 : cx ≠ 0#64 := by
                intro h
                have hw0 := ‹¬ d.work_ptr = 0#64›
                apply hw0; apply BitVec.eq_of_toNat_eq
                have hcx0 : cx.toNat = 0 := by rw [h]; rfl
                change d.work_ptr.toNat = 0; omega
              have failGlue : ∀ (s : FdCtxState) (mF : Mem 64),
                  (fdCtxMem cx s ⋆
                    bytesMem d.work_ptr (workBs.take (cx.toNat - d.work_ptr.toNat)) ⋆
                    bytesMem (cx + 200#64) (workBs.drop (cx.toNat - d.work_ptr.toNat + 200)) ⋆
                    cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
                    bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R) mF →
                  Q (0#64, PUnit.unit) mF := fun s mF hmF =>
                fdCtxMem_failGlue descPtr cx d aig0Bs aig1Bs rmapBs
                  (workBs.take (cx.toNat - d.work_ptr.toNat))
                  (workBs.drop (cx.toNat - d.work_ptr.toNat + 200))
                  R Q s mF hCxLo hCxHi' hWNw hPreLen hPostLen hFail hmF
              sym =>
                fcall hParseHdr
                tactic =>
                  rename_i ok0 s2 m2 hPost0
                  have hb0 : (0 == 0#32) = true := rfl
                  simp only [hb0, ↓reduceIte] at hPost0 hm
                  dsimp only [s1] at hPost0 hm
                  sym =>
                    fsteps_nogrp
                    · tactic =>
                        obtain ⟨hdr0, pos0, hHdr0, hC0, rfl⟩ := hPost0 ‹ok0 = true›
                        clear hPost0 hm
                        rename_i hm2
                        simp only [hb0, ↓reduceIte] at hm2
                        dsimp only [s1] at hm2
                        let s2 : FdCtxState :=
                          { aig0_ptr := d.aig0_ptr, aig0_len := d.aig0_len,
                            pos0 := BitVec.ofNat 64 pos0,
                            aig1_ptr := d.aig1_ptr, aig1_len := d.aig1_len, pos1 := 0#64,
                            rmap_ptr := d.rmap_ptr, rmap_len := d.rmap_len,
                            work_ptr := d.work_ptr, work_cap := d.work_cap,
                            cec2_len := u10, pi_val := u11, remap1_latch := u12,
                            lnxt0 := u13, out0 := u14, lnxt1 := u15, out1 := u16,
                            M0 := BitVec.ofNat 32 hdr0.M, I0 := BitVec.ofNat 32 hdr0.I,
                            L0 := BitVec.ofNat 32 hdr0.L, O0 := BitVec.ofNat 32 hdr0.O,
                            A0 := BitVec.ofNat 32 hdr0.A, M1 := v5, I1 := v6,
                            L1 := v7, O1 := v8, A1 := v9, n_free := v10, n_mapped := v11,
                            n_pi_const := v12, n_pi_m := v13, n_gates_m := v14, n_out_m := v15 }
                        have hm2' : (fdCtxMem cx s2 ⋆
                            bytesMem d.work_ptr (workBs.take (cx.toNat - d.work_ptr.toNat)) ⋆
                            bytesMem (cx + 200#64)
                              (workBs.drop (cx.toNat - d.work_ptr.toNat + 200)) ⋆
                            cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
                            bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R) m2 := by
                          framecalc using hm2
                        clear hm2
                        have hWNe0 : d.work_ptr ≠ 0#64 := ‹¬ d.work_ptr = 0#64›
                        have hWAlign : d.work_ptr.toNat % 8 = 0 := by
                          have h : d.work_ptr &&& 7#64 = 0#64 := ‹_›
                          have hn : (d.work_ptr &&& 7#64).toNat = 0 := by rw [h]; rfl
                          rw [BitVec.toNat_and,
                            show (7#64 : BitVec 64).toNat = 2 ^ 3 - 1 from rfl,
                            Nat.and_two_pow_sub_one_eq_mod] at hn
                          exact hn
                        have hA0Ne0 : d.aig0_ptr ≠ 0#64 := ‹¬ d.aig0_ptr = 0#64›
                        have hA0Nw' : d.aig0_ptr.toNat + d.aig0_len.toNat < 2 ^ 64 := hA0Nw
                        have hA1Ne0 : d.aig1_ptr ≠ 0#64 := ‹¬ d.aig1_ptr = 0#64›
                        have hA1Nw' : d.aig1_ptr.toNat + d.aig1_len.toNat < 2 ^ 64 := hA1Nw
                        have ⟨_, _, _, _, _, _, _, hPos0Le, _⟩ := parseAigerHdr19_props hHdr0
                        have hPos0 : s2.pos0.toNat = pos0 := by
                          dsimp only [s2]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                        exact fd19_init_ctx_mid_wp Γ hParseHdr hScanRmap hSetupLayout hCheckResets
                          descPtr cx Q X d aig0Bs aig1Bs rmapBs _ _ R s2 hdr0
                          hA0Len hA1Len hRmLen hCxNe0 hCxLo hCxHi' hWNe0 hWAlign hWNw
                          hPreLen hPostLen hRmOk hA0Ne0 hA0Nw' hA1Ne0 hA1Nw'
                          (by rwa [hPos0]) hC0
                          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                          ⟨rfl, rfl, rfl, rfl, rfl⟩ hFail hOk m2 hm2'
                    · ftactic =>
                        exact failGlue _ _ (by framecalc using hm)

end LeanQbe.T.Examples.Cec.FrontDoor19.Proofs
