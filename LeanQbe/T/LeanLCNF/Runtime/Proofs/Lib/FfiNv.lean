/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Ffi
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Core
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtState
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Ffi
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.Cells
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# Concrete `Mem 64` FFI Non-Vacuity (`Runtime.Proofs.Lib.FfiNv`)

Concrete `34,264B` FFI test slab `nvFfiMem` at `0x100000#64` (`nvFfiRtSt`, `nvFfiScrLimbs`),
`rtMpzNatCanon_iff_bnMpzNatCanon` bridge, `nvFfiMem_ok`, and `Γ`-parametric non-vacuity
(`XPost := False`) theorems (`nv_ffi_*_of`).

Zero legacy `LcnfC0*Proof/Spec` imports, zero `public section`, zero hub imports,
`framecalc.check = true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi

/-- Bridge between FFI `RtMpzNatCanon` and BigNum `mpzNatCanon` (definitional `maxLimbs`). -/
public theorem rtMpzNatCanon_iff_bnMpzNatCanon {obj : LcnfObj} {n : Nat} :
    RtMpzNatCanon obj n ↔ mpzNatCanon obj n := by
  unfold RtMpzNatCanon mpzNatCanon
  simp only [ffiMpzMaxLimbs, mpzMaxLimbs]

/-- Concrete base address of the FFI test slab (`0x100000`, 8-byte aligned). -/
@[expose] public def nvFfiBase : BitVec 64 := 0x100000#64
/-- Concrete worklist capacity (`8` words). -/
@[expose] public def nvFfiWorkCap : Nat := 8
/-- Concrete bump arena capacity (`256` bytes). -/
@[expose] public def nvFfiRem : Nat := 256
/-- Concrete BigNum scratch limb capacity (`32` limbs = `256` bytes). -/
@[expose] public def nvFfiScrCap : Nat := 32
/-- Concrete scratch buffer address immediately following the `256B` bump arena. -/
@[expose] public def nvFfiScr : BitVec 64 := nvFfiBase + 34008#64
/-- Concrete initial zeroed `32`-limb scratch buffer. -/
@[expose] public def nvFfiScrLimbs : List (BitVec 64) := List.replicate nvFfiScrCap 0#64

/-- Concrete `LcnfC0Rt` header (`256B` arena `[+33752, +34008)`). -/
@[expose] public def nvFfiHdr : LcnfC0Rt :=
  { s_large_free := 0#64
    s_ba_empty := 0#64
    s_cur := nvFfiBase + 33752#64
    s_end := nvFfiBase + 34008#64
    s_work := nvFfiBase + 33688#64
    s_work_cap := BitVec.ofNat 64 nvFfiWorkCap
    s_chunks := 0#64
    s_nchunks := 0#64
    s_chunks_cap := 0#64
    s_st_allocs := 0#64
    s_st_frees := 0#64
    s_st_live := 0#64
    s_st_peak_live := 0#64
    s_st_persistent := 0#64
    s_st_reused := 0#64
    s_st_cold_decs := 0#64
    s_st_bytes := 0#64 }

/-- Concrete transparent `RtC0State` (`rem = 256`, zeroed pools). -/
@[expose] public def nvFfiRtSt : RtC0State where
  extraArgs := List.replicate rtExtraSlots 0#64
  globals := List.replicate rtGlobalSlots 0#64
  freeList := List.replicate rtNumClasses 0#64
  hdr := nvFfiHdr
  workBuf := List.replicate nvFfiWorkCap 0#64
  smallPools := fun _ => []
  largeNodes := []
  extraLen := List.length_replicate
  globalsLen := List.length_replicate
  freeListLen := List.length_replicate
  workLen := by decide
  curLeEnd := by decide
  arenaAlign := by decide
  curNz := by decide

/-- Serialized 17 header words (`136` bytes) of `LcnfC0Rt`. -/
@[expose] public def nvFfiHdrWords (h : LcnfC0Rt) : List (BitVec 64) :=
  [h.s_large_free, h.s_ba_empty, h.s_cur, h.s_end, h.s_work, h.s_work_cap,
   h.s_chunks, h.s_nchunks, h.s_chunks_cap, h.s_st_allocs, h.s_st_frees,
   h.s_st_live, h.s_st_peak_live, h.s_st_persistent, h.s_st_reused,
   h.s_st_cold_decs, h.s_st_bytes]

/-- Concrete byte image (`34264` bytes) packing `LcnfC0FullRt` + `workBuf` + `256B` arena +
`256B` scratch buffer. -/
@[expose] public def nvFfiRtBytes : List UInt8 :=
  List.replicate 256 0 ++ List.replicate 32768 0 ++ List.replicate 512 0 ++
  bytesN 8 (nvFfiHdrWords nvFfiHdr) ++ bytesN 8 [nvFfiScr, BitVec.ofNat 64 nvFfiScrCap] ++
  List.replicate 64 0 ++ List.replicate nvFfiRem 0 ++ List.replicate 256 0

/-- Concrete `Mem 64` slab at `nvFfiBase` satisfying `rtC0Inv` and BigNum scratch cells. -/
@[expose] public def nvFfiMem : Mem 64 := nvFfiRtBytes.At nvFfiBase

private theorem bytesN8_replicate_zero (k : Nat) :
    bytesN 8 (List.replicate k (0#64 : BitVec 64)) = List.replicate (8 * k) (0 : UInt8) := by
  have hrep : ∀ a b : Nat,
      List.replicate a (0 : UInt8) ++ List.replicate b 0 = List.replicate (a + b) 0 := by
    intro a b; induction a with
    | zero => simp
    | succ m ih => rw [List.replicate_succ, List.cons_append, ih, Nat.succ_add, List.replicate_succ]
  induction k with
  | zero => rfl
  | succ k ih =>
    have hz : Int.toBytes 8 (0#64 : BitVec 64).toNat = List.replicate 8 (0 : UInt8) := by decide
    have hsum : List.replicate 8 (0 : UInt8) ++ List.replicate (8 * k) 0 =
        List.replicate (8 * (k + 1)) 0 := by rw [hrep, show 8 + 8 * k = 8 * (k + 1) by omega]
    rw [List.replicate_succ, bytesN, List.flatMap_cons, ← bytesN, ih, hz, hsum]

@[local framecalc] private theorem fc_lcnfHeap_nil : lcnfHeap [] = emp := rfl

@[local framecalc] private theorem fc_lcnfHeap_cons (o : LcnfObj) (os : List LcnfObj) :
    lcnfHeap (o :: os) = (lcnfObjMem o ⋆ lcnfHeap os) := rfl

@[local framecalc] private theorem fc_bytes_take_replicate (a : BitVec 64) (n m : Nat)
    (x : UInt8) (h : n ≤ m) :
    bytes a ((List.replicate m x).take n) = bytes a (List.replicate n x) := by
  rw [List.take_replicate, Nat.min_eq_left h]

private theorem nvFfi_array64_zero_eq {a : BitVec 64} {n : Nat} (hle : 8 * n ≤ 2 ^ 64) :
    array64 a (List.replicate n (0#64 : BitVec 64)) = bytes a (List.replicate (8 * n) 0) := by
  rw [array64_eq_bytesN8 a (List.replicate n 0#64) (by rw [List.length_replicate]; exact hle),
    bytesN8_replicate_zero]

private theorem nvFfiHdr_of_bytes {a : BitVec 64} (ha : a = nvFfiBase + 33536#64) (m : Mem 64)
    (h : bytes a (bytesN 8 (nvFfiHdrWords nvFfiHdr)) m) :
    LcnfC0Rt.At nvFfiBase nvFfiHdr m := by
  subst ha
  have ha' : array64 (nvFfiBase + 33536#64) (nvFfiHdrWords nvFfiHdr) m := by
    rw [array64_eq_bytesN8 _ _ (by decide)]; exact h
  simp only [nvFfiHdrWords, array64, sep_emp] at ha'
  unfold LcnfC0Rt.At
  framecalc [-FC.cell64_eq_bytes]

public theorem nvFfiMem_ok :
    (rtC0Inv nvFfiBase nvFfiRtSt ⋆
      bytes nvFfiScr (List.replicate 256 0) ⋆
      cell64 (nvFfiBase + 33672#64) nvFfiScr ⋆
      cell64 (nvFfiBase + 33680#64) (BitVec.ofNat 64 nvFfiScrLimbs.length)) nvFfiMem := by
  have hm1 := bytesSeq_of_bytes nvFfiBase _ (by
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append,
      List.length_replicate, bytesN_length, nvFfiHdrWords, List.length_cons, List.length_nil,
      nvFfiRem]; decide)
    (by dsimp only [nvFfiMem, nvFfiRtBytes, bytes]
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] :
      bytes nvFfiBase
        [List.replicate 256 0, List.replicate 32768 0, List.replicate 512 0,
         bytesN 8 (nvFfiHdrWords nvFfiHdr),
         bytesN 8 [nvFfiScr, BitVec.ofNat 64 nvFfiScrCap],
         List.replicate 64 0, List.replicate nvFfiRem 0, List.replicate 256 0].flatten
        nvFfiMem)
  dsimp only [bytesSeq] at hm1
  have hhl : (bytesN 8 (nvFfiHdrWords nvFfiHdr)).length = 136 := by rw [bytesN_length]; decide
  have hml : (bytesN 8 [nvFfiScr, BitVec.ofNat 64 nvFfiScrCap]).length = 16 := by
    rw [bytesN_length]; decide
  rw [hhl, hml, ← array64_eq_bytesN8 _ [nvFfiScr, BitVec.ofNat 64 nvFfiScrCap] (by decide)] at hm1
  have hlg : largeFreeList nvFfiHdr.s_large_free [] = emp := by
    funext m'; simp [largeFreeList, largeSeg, nvFfiHdr]
  unfold rtC0Inv
  rw [show nvFfiRtSt.rem = 256 from by decide,
    show nvFfiScrLimbs.length = nvFfiScrCap from List.length_replicate]
  dsimp only [nvFfiRtSt]
  rw [initSmallPools_emp rtNumClasses, hlg, show nvFfiHdr.s_work = nvFfiBase + 33688#64 from rfl,
    show nvFfiHdr.s_cur = nvFfiBase + 33752#64 from rfl]
  dsimp only [rtGlobalsOff, rtExtraSlots, rtGlobalSlots, rtNumClasses,
    nvFfiScrCap, nvFfiWorkCap, nvFfiScr, nvFfiRem] at hm1 ⊢
  simp only [List.length_replicate] at hm1
  rw [nvFfi_array64_zero_eq (n := 32) (by decide),
    nvFfi_array64_zero_eq (n := 4096) (by decide),
    nvFfi_array64_zero_eq (n := 64) (by decide),
    nvFfi_array64_zero_eq (n := 8) (by decide)]
  rw [show (8 : Nat) * 32 = 256 by decide, show (8 : Nat) * 4096 = 32768 by decide,
    show (8 : Nat) * 64 = 512 by decide, show (8 : Nat) * 8 = 64 by decide]
  framecalc [→ nvFfiHdr_of_bytes, -FC.cell64_eq_bytes]

private theorem nvFfi_region256_to_array64 {a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region a 256 ⋆ R) m) :
    ∃ xs : List (BitVec 64), xs.length = 32 ∧ (array64 a xs ⋆ R) m := by
  obtain ⟨bs, hlen, hm⟩ := region_sep_elim h
  have hconv := bytes_eq_array64_of_len_mul8 (a := a) (k := 32) hlen (by decide)
  exact ⟨_, hconv.1, hconv.2.2.2 ▸ hm⟩

/-- `Γ`-parametric NV 1 (`XPost := False`): Top-down `64B` scratch carve (`s_end`: `256 -> 192`),
`3B` `ByteArray` `FfiRes.ok` allocation inside carved `rtC0Inv`, and `100%` scratch reclaim. -/
public theorem nv_ffi_carve_ba_reclaim_of {Γ : Env}
    (hCarve : ∀ xs m Q X,
      ffiCarveScratchSpec xs m Q X → Func.wp Γ lcnf_ffi_carve_scratch.body xs m Q X)
    (hBaWrap : ∀ xs m Q X,
      ffiBaWrapOkSpec xs m Q X → Func.wp Γ lcnf_ffi_ba_wrap_ok.body xs m Q X)
    (hRestore : ∀ xs m Q X,
      ffiRestoreScratchSpec xs m Q X → Func.wp Γ lcnf_ffi_restore_scratch.body xs m Q X) :
    Func.wp Γ lcnf_ffi_carve_scratch.body (nvFfiBase, 64#64, ()) nvFfiMem
      (fun (wptr, _) m1 =>
        wptr ≠ 0#64 ∧ wptr.toNat % 8 = 0 ∧
        ∃ bs : List UInt8, bs.length = 3 ∧
        Func.wp Γ lcnf_ffi_ba_wrap_ok.body (nvFfiBase, wptr, 3#64, ()) m1
          (fun (okP, _) m2 =>
            okP ≠ 0#64 ∧ okP.toNat % 8 = 0 ∧
            Func.wp Γ lcnf_ffi_restore_scratch.body
              (nvFfiBase, nvFfiRtSt.hdr.s_end, ()) m2
              (fun () m3 =>
                ∃ st3 ba, st3.PreservesMeta nvFfiRtSt ∧
                  st3.hdr.s_end = nvFfiRtSt.hdr.s_end ∧
                  256 - baAllocBytes 3 - 16 ≤ st3.rem ∧ st3.rem ≤ 256 ∧
                  BaCanon ba ∧ ba.scalarData = bs ∧
                  (rtC0Inv nvFfiBase st3 ⋆ lcnfObjMem (mkFfiResOkObj okP ba.addr) ⋆
                    lcnfObjMem ba ⋆ bytes nvFfiScr (List.replicate 256 0) ⋆
                    cell64 (nvFfiBase + 33672#64) nvFfiScr ⋆
                    cell64 (nvFfiBase + 33680#64) (BitVec.ofNat 64 nvFfiScrLimbs.length)) m3)
              (fun _ _ _ _ => False))
          (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) := by
  have hmem := nvFfiMem_ok
  apply hCarve
  refine ⟨nvFfiRtSt, _, fperm!% hmem, ?_⟩
  rw [dite_eq_left (by decide : ffiCarveOk nvFfiRtSt 64#64)]
  intro wend wcap wptr _ stCarved tailPad m1 hw0 hw8 _ hpr1 hs1end hm1
  have hwptrEq : wptr = nvFfiRtSt.hdr.s_end - 64#64 := by
    change ffiCarveWptr nvFfiRtSt 64#64 = nvFfiRtSt.hdr.s_end - 64#64; decide
  have hwcap64 : wcap = 64 := by change ffiCarveWcap 64#64 = 64; decide
  have hpad0 : tailPad = 0 := by
    change nvFfiRtSt.hdr.s_end.toNat - (ffiCarveWend nvFfiRtSt.hdr.s_end).toNat = 0; decide
  rw [hwcap64, hpad0] at hm1
  have hreg_split : ∀ {a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}, (region a 64 ⋆ R) m →
      ∃ bs rest : List UInt8, bs.length = 3 ∧ rest.length = 61 ∧
        (bytes a bs ⋆ bytes (a + 3#64) rest ⋆ R) m := fun {a R m} hr => by
    rw [← region_merge_eq (a := a) (n1 := 3) (n2 := 61) rfl (by decide)] at hr
    obtain ⟨m1, mR, rfl, hdR, h1, hR⟩ := sep_iff.mp hr
    obtain ⟨m1a, m1b, rfl, hd1, ⟨b1, hb1, rfl⟩, ⟨b2, hb2, rfl⟩⟩ := sep_iff.mp h1
    exact ⟨b1, b2, hb1, hb2, sep_iff.mpr ⟨_, mR, rfl, hdR,
      sep_iff.mpr ⟨_, _, rfl, hd1, rfl, rfl⟩, hR⟩⟩
  have hm1e := sep_mono (P' := emp)
    (fun _ h => FC.region_len0 (ffiCarveWend nvFfiRtSt.hdr.s_end) 0 rfl _ h)
    (fperm!% hm1 : (region (ffiCarveWend nvFfiRtSt.hdr.s_end) 0 ⋆ _) m1)
  obtain ⟨bs3, bs61, hbs3Len, hbs61Len, hm1split⟩ :=
    hreg_split (fperm!% hm1e : (region wptr 64 ⋆ _) m1)
  refine ⟨hw0, hw8, bs3, hbs3Len, ?_⟩
  apply hBaWrap
  refine ⟨stCarved, bs3, _, hbs3Len.trans (by decide), fperm!% hm1split, ?_⟩
  have hrem1 : stCarved.rem = 192 := by
    have h1 : stCarved.rem =
        (ffiCarveWptr nvFfiRtSt 64#64).toNat - nvFfiRtSt.hdr.s_cur.toNat := rfl
    rw [h1]; decide
  have hfit2 : (3#64 : BitVec 64).toNat ≤ ffiBaMaxCap ∧
      baAllocBytes (3#64 : BitVec 64).toNat + 16 ≤ stCarved.rem := by rw [hrem1]; decide
  rw [ite_eq_left hfit2]
  intro okP baAddr st2 m2 hok0 hok8 _ _ hpr2 hrem2Le hrem2Lo baObj okObj hbaCan _ hm2
  refine ⟨hok0, hok8, ?_⟩
  apply hRestore
  refine ⟨st2, wptr, nvFfiRtSt.hdr.s_end, 64, 0,
    lcnfObjMem (mkFfiResOkObj okP baAddr) ⋆ lcnfObjMem baObj ⋆
      bytes nvFfiScr (List.replicate 256 0) ⋆ cell64 (nvFfiBase + 33672#64) nvFfiScr ⋆
      cell64 (nvFfiBase + 33680#64) (BitVec.ofNat 64 nvFfiScrLimbs.length),
    hpr2.2.2.2.1.symm.trans hs1end, by rw [hwptrEq]; decide, by rw [hwptrEq]; decide, by decide,
    by
      dsimp only [okObj] at hm2
      have h2m : ((bytes wptr bs3 ⋆ bytes (wptr + 3#64) bs61) ⋆
          (rtC0Inv nvFfiBase st2 ⋆ lcnfObjMem (mkFfiResOkObj okP baAddr) ⋆ lcnfObjMem baObj ⋆
            bytes nvFfiScr (List.replicate 256 0) ⋆ cell64 (nvFfiBase + 33672#64) nvFfiScr ⋆
            cell64 (nvFfiBase + 33680#64) (BitVec.ofNat 64 nvFfiScrLimbs.length))) m2 :=
        fperm!% hm2
      have h2r := sep_mono (fun _ h => by
        obtain ⟨m1, m2', rfl, hd, h1, h2'⟩ := sep_iff.mp h
        have hr : (region wptr 3 ⋆ region (wptr + 3#64) 61) (m1.union m2') :=
          sep_iff.mpr ⟨m1, m2', rfl, hd, hbs3Len ▸ bytes_to_region h1,
            hbs61Len ▸ bytes_to_region h2'⟩
        rwa [region_merge_eq (a := wptr) (n1 := 3) (n2 := 61) (n := 64) rfl (by decide)] at hr) h2m
      have h2d := sep_mono (fun _ h => FC.region_zero_of_emp nvFfiRtSt.hdr.s_end 0 rfl _ h)
        (fperm!% h2r : (emp ⋆ _) m2)
      fperm! h2d, ?_⟩
  intro st3 m3 hpr3 hs3end hrem3 hm3
  have hbaAddr : baObj.addr = baAddr := rfl
  have h3 : (3#64 : BitVec 64).toNat = 3 := rfl
  have hfitB : baAllocBytes 3 + 16 ≤ 192 := by
    have h := hfit2.2; rwa [hrem1, h3] at h
  rw [hrem1] at hrem2Le
  rw [hrem1, h3] at hrem2Lo
  refine ⟨st3, baObj, RtC0State.preservesMeta_of_exceptEnd
    (hpr1.trans (hpr2.toExceptEnd.trans hpr3)) hs3end, hs3end,
    by rw [hrem3]; omega, by rw [hrem3]; omega, hbaCan, rfl, ?_⟩
  rw [hbaAddr]; fperm! hm3

private theorem nvFfiMem_split_scr (k : Nat) (hk : k ≤ 256) :
    (rtC0Inv nvFfiBase nvFfiRtSt ⋆ bytes nvFfiScr (List.replicate k 0) ⋆
      (bytes (nvFfiScr + BitVec.ofNat 64 k) (List.replicate (256 - k) 0) ⋆
        cell64 (nvFfiBase + 33672#64) nvFfiScr ⋆
        cell64 (nvFfiBase + 33680#64) (BitVec.ofNat 64 nvFfiScrLimbs.length))) nvFfiMem := by
  have hmem := nvFfiMem_ok
  have hrep : ∀ a b : Nat, List.replicate (a + b) (0 : UInt8) =
      List.replicate a 0 ++ List.replicate b 0 := fun a b => by
    induction a with
    | zero => simp
    | succ n ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]
  have hfit256 : (List.replicate k (0 : UInt8)).length +
      (List.replicate (256 - k) (0 : UInt8)).length ≤ 2 ^ 64 := by
    simp only [List.length_replicate]; rw [Nat.add_sub_of_le hk]; decide
  rw [show List.replicate 256 (0 : UInt8) = List.replicate k 0 ++ List.replicate (256 - k) 0 by
      rw [← hrep k (256 - k), Nat.add_sub_of_le hk],
    bytes_append nvFfiScr _ _ hfit256, List.length_replicate] at hmem
  fperm! hmem

/-- `Γ`-parametric NV 2 (`XPost := False`): Non-aborting OOM on `lcnf_ffi_carve_scratch` (`0#64`)
and `lcnf_ffi_ba_wrap_ok` (`5#64 = ffiResOomWord`). -/
public theorem nv_ffi_oom_no_abort_of {Γ : Env}
    (hCarve : ∀ xs m Q X,
      ffiCarveScratchSpec xs m Q X → Func.wp Γ lcnf_ffi_carve_scratch.body xs m Q X)
    (hBaWrap : ∀ xs m Q X,
      ffiBaWrapOkSpec xs m Q X → Func.wp Γ lcnf_ffi_ba_wrap_ok.body xs m Q X) :
    Func.wp Γ lcnf_ffi_carve_scratch.body (nvFfiBase, 512#64, ()) nvFfiMem
      (fun (w, _) m' => w = 0#64 ∧ m' = nvFfiMem) (fun _ _ _ _ => False) ∧
    Func.wp Γ lcnf_ffi_ba_wrap_ok.body (nvFfiBase, nvFfiScr, 248#64, ()) nvFfiMem
      (fun (w, _) m' => w = ffiResOomWord ∧ m' = nvFfiMem) (fun _ _ _ _ => False) := by
  have hmem := nvFfiMem_ok
  refine ⟨?_, ?_⟩
  · apply hCarve
    refine ⟨nvFfiRtSt, _, fperm!% hmem, ?_⟩
    rw [dite_eq_right (by decide : ¬ ffiCarveOk nvFfiRtSt 512#64)]
    exact ⟨rfl, rfl⟩
  · apply hBaWrap
    refine ⟨nvFfiRtSt, List.replicate 248 0, _, List.length_replicate,
      nvFfiMem_split_scr 248 (by decide), ?_⟩
    have hnot : ¬ ((248#64 : BitVec 64).toNat ≤ ffiBaMaxCap ∧
        baAllocBytes (248#64).toNat + 16 ≤ nvFfiRtSt.rem) := by decide
    rw [ite_eq_right hnot]
    exact ⟨rfl, rfl⟩

/-- `Γ`-parametric NV 3 (`XPost := False`): Sentineled `Nat` marshaling (`L=7` tagged vs `L=8`
zero-copy boxed `MPZ`) on `nvFfiMem`. -/
public theorem nv_ffi_nat_tagged_and_boxed_of {Γ : Env}
    (hNatOf : ∀ xs m Q X,
      ffiNatOfBytesSpec xs m Q X → Func.wp Γ lcnf_ffi_nat_of_bytes.body xs m Q X)
    (hNatLen : ∀ xs m Q X,
      ffiNatBytesLenSpec xs m Q X → Func.wp Γ lcnf_ffi_nat_bytes_len.body xs m Q X) :
    Func.wp Γ lcnf_ffi_nat_of_bytes.body (nvFfiBase, nvFfiScr, 7#64, ()) nvFfiMem
      (fun (w, _) m' =>
        w = BitVec.ofNat 64 (2 * (2 ^ 56) + 1) ∧ m' = nvFfiMem)
      (fun _ _ _ _ => False) ∧
    Func.wp Γ lcnf_ffi_nat_of_bytes.body (nvFfiBase, nvFfiScr, 8#64, ()) nvFfiMem
      (fun (p, _) m1 =>
        ∃ (_st1 : RtC0State) (obj : LcnfObj),
          p ≠ 0#64 ∧ p.toNat % 8 = 0 ∧ (p &&& 1#64) = 0#64 ∧
          obj.addr = p ∧ RtMpzNatCanon obj (2 ^ 64) ∧
          mpzNatCanon obj (2 ^ 64) ∧
          Func.wp Γ lcnf_ffi_nat_bytes_len.body (p, ()) m1
            (fun (len, _) m2 => len = 8#64 ∧ m2 = m1) (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) := by
  refine ⟨?_, ?_⟩
  · apply hNatOf
    refine ⟨nvFfiRtSt, List.replicate 7 0, _, by decide, nvFfiMem_split_scr 7 (by decide), ?_⟩
    rw [ite_eq_left (by decide), show natOfBytesS (List.replicate 7 0) = 2 ^ 56 from by decide]
    exact ⟨rfl, rfl⟩
  · apply hNatOf
    refine ⟨nvFfiRtSt, List.replicate 8 0, _, by decide, nvFfiMem_split_scr 8 (by decide), ?_⟩
    rw [ite_eq_right (by decide), ite_eq_left (by decide)]
    intro p st1 obj m1 hp0 hp8 hpEven _ _ _ haddr hrtCan _ hm1
    have hnat : natOfBytesS (List.replicate 8 0) = 2 ^ 64 := by decide
    rw [hnat] at hrtCan
    refine ⟨st1, obj, hp0, hp8, hpEven, haddr, hrtCan,
      rtMpzNatCanon_iff_bnMpzNatCanon.mp hrtCan, ?_⟩
    refine hNatLen _ _ _ _ ?_
    refine ⟨2 ^ 64, [obj], _, ?_, fperm!% [lcnfHeap] hm1, ?_⟩
    · rw [RtNatRep, ite_eq_right (by decide)]
      exact ⟨hpEven, obj, List.mem_singleton_self _, haddr, hrtCan⟩
    · rw [show bytesOfNatS (2 ^ 64) = some (List.replicate 8 0) from by decide]
      exact ⟨rfl, rfl⟩

/-- `Γ`-parametric NV 4 (`XPost := False`): Bidirectional `ByteArray ↔ Sentineled Nat`
round-trip (`8B`) on `nvFfiMem`. -/
public theorem nv_ffi_ba_to_nat_to_ba_of {Γ : Env}
    (hBaOf : ∀ xs m Q X,
      ffiBaOfBytesSpec xs m Q X → Func.wp Γ lcnf_ffi_ba_of_bytes.body xs m Q X)
    (hBaToNat : ∀ xs m Q X,
      ffiBaToNatSSpec xs m Q X → Func.wp Γ lcnf_ffi_ba_to_nat_s.body xs m Q X)
    (hNatToBa : ∀ xs m Q X,
      ffiNatSToBaSpec xs m Q X → Func.wp Γ lcnf_ffi_nat_s_to_ba.body xs m Q X) :
    Func.wp Γ lcnf_ffi_ba_of_bytes.body (nvFfiBase, nvFfiScr, 8#64, ()) nvFfiMem
      (fun (ba1, _) m1 =>
        Func.wp Γ lcnf_ffi_ba_to_nat_s.body (nvFfiBase, ba1, ()) m1
          (fun (ok1, _) m2 =>
            ∃ okObj1 natP natObj, okObj1 = mkFfiResOkObj ok1 natP ∧
              RtMpzNatCanon natObj (2 ^ 64) ∧
              Func.wp Γ lcnf_ffi_nat_s_to_ba.body (nvFfiBase, natP, ()) m2
                (fun (ok2, _) _m3 =>
                  ∃ okObj2 ba2Obj, okObj2 = mkFfiResOkObj ok2 ba2Obj.addr ∧
                    BaCanon ba2Obj ∧ ba2Obj.scalarData = List.replicate 8 0)
                (fun _ _ _ _ => False))
          (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) := by
  apply hBaOf
  refine ⟨nvFfiRtSt, List.replicate 8 0, _, by decide, nvFfiMem_split_scr 8 (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  intro ba1 st1 m1 _ _ _ _ hrem1Lo ba1Obj hbaCan hm1
  have hrem1 : 224 ≤ st1.rem := by
    have : nvFfiRtSt.rem = 256 := by decide
    have : baAllocBytes (8#64 : BitVec 64).toNat = 32 := by decide
    omega
  apply hBaToNat
  refine ⟨st1, ba1Obj, _, rfl, hbaCan, fperm!% hm1, ?_⟩
  have hlenBa : ba1Obj.scalarData.length = 8 := rfl
  have hgt7 : ¬ ba1Obj.scalarData.length ≤ 7 := by rw [hlenBa]; decide
  have hfit1 : natSAllocBytes ba1Obj.scalarData.length + 16 ≤ st1.rem := by
    have hsz : natSAllocBytes 8 + 16 = 48 := by decide
    rw [hlenBa]; omega
  rw [ite_eq_right hgt7, ite_eq_left hfit1]
  intro ok1 natP st2 natObj m2 _ _ _ _ hnatEven _ _ hrem2Lo hnatAddr hnatCan _ _ hm2
  have hnatVal : natOfBytesS ba1Obj.scalarData = 2 ^ 64 := by
    rw [show ba1Obj.scalarData = List.replicate 8 0 from rfl]; decide
  rw [hnatVal] at hnatCan
  refine ⟨mkFfiResOkObj ok1 natP, natP, natObj, rfl, hnatCan, ?_⟩
  have hrem2 : 176 ≤ st2.rem := by
    have hsz : natSAllocBytes 8 + 16 = 48 := by decide
    rw [hlenBa] at hrem2Lo; omega
  apply hNatToBa
  have hscrReg : (region nvFfiScr 256 ⋆
      (rtC0Inv nvFfiBase st2 ⋆ cell64 (nvFfiBase + 33672#64) nvFfiScr ⋆
        cell64 (nvFfiBase + 33680#64) (BitVec.ofNat 64 nvFfiScrLimbs.length) ⋆
        lcnfHeap [natObj] ⋆ lcnfObjMem (mkFfiResOkObj ok1 natP) ⋆ lcnfObjMem ba1Obj)) m2 := by
    have h2a : ((bytes nvFfiScr (List.replicate 8 0) ⋆
        bytes (nvFfiScr + BitVec.ofNat 64 (List.replicate 8 (0 : UInt8)).length)
          (List.replicate (256 - 8) 0)) ⋆
        (rtC0Inv nvFfiBase st2 ⋆ cell64 (nvFfiBase + 33672#64) nvFfiScr ⋆
          cell64 (nvFfiBase + 33680#64) (BitVec.ofNat 64 nvFfiScrLimbs.length) ⋆
          lcnfHeap [natObj] ⋆ lcnfObjMem (mkFfiResOkObj ok1 natP) ⋆ lcnfObjMem ba1Obj)) m2 :=
      fperm!% [lcnfHeap] hm2
    have hlen256 : (List.replicate 8 (0 : UInt8) ++ List.replicate (256 - 8) 0).length = 256 := by
      simp only [List.length_append, List.length_replicate]
    rw [← bytes_append nvFfiScr _ _ (by simp only [List.length_replicate]; decide)] at h2a
    exact sep_mono (fun _ h => hlen256 ▸ bytes_to_region h) h2a
  obtain ⟨scrLimbs, hscrLen, hm2'⟩ := nvFfi_region256_to_array64 hscrReg
  refine ⟨st2, nvFfiScr, scrLimbs, 2 ^ 64, [natObj], _, by omega, ?_,
    by rw [show nvFfiScrLimbs.length = 32 from List.length_replicate, ← hscrLen] at hm2'
       fperm! hm2', ?_⟩
  · rw [RtNatRep, ite_eq_right (by decide)]
    exact ⟨hnatEven, natObj, List.mem_singleton_self _, hnatAddr, hnatCan⟩
  · have hnatDec : bytesOfNatS (2 ^ 64) = some (List.replicate 8 0) := by decide
    rw [hnatDec]
    dsimp only
    have hnot7 : ¬ ((List.replicate 8 (0 : UInt8)).length ≤ 7 ∧
        (nvFfiScr = 0#64 ∨ scrLimbs.length = 0)) := by
      intro h; exact absurd h.1 (by decide)
    have hfit2 : (List.replicate 8 (0 : UInt8)).length ≤ ffiBaMaxCap ∧
        baAllocBytes (List.replicate 8 (0 : UInt8)).length + 16 ≤ st2.rem := by
      have hm1' : (List.replicate 8 (0 : UInt8)).length ≤ ffiBaMaxCap := by decide
      have hsz : baAllocBytes (List.replicate 8 (0 : UInt8)).length + 16 = 48 := by decide
      omega
    rw [ite_eq_right hnot7, ite_eq_left hfit2]
    intro ok2 ba2 _ _ _ _ _ _ _ _ _ hba2Can _ _
    exact ⟨mkFfiResOkObj ok2 ba2, mkBaObj ba2 1#32 8 (List.replicate 8 0), rfl, hba2Can, rfl⟩

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
