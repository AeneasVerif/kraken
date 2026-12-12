/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Bmc.Spec.Core
public import LeanQbe.T.Examples.Cec.Bmc.Spec.Stages
public import LeanQbe.T.Examples.Cec.Witness.Proofs.Common
public import LeanQbe.T.Examples.Cec.Bmc.Proofs.Common
public import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas

/-!
# `bmc_build` Final Heap Collapse (`Cec/Bmc/Proofs/BuildAux.lean`)

Provides `bmcPads` (the alignment padding regions of the reused witness arena) and
`bmc_final_collapse`: after a successful unrolling, the whole work buffer splits into
`bytesMem work_ptr pre ⋆ bytesMem cec2 (encodeCecProbOf p) ⋆ bytesMem (cec2 + len) post`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Bmc.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.FrontDoor.Spec (align8Nat)
open LeanQbe.T.Examples.Cec.Witness.Spec
open LeanQbe.T.Examples.Cec.Witness.Proofs
open LeanQbe.T.Examples.Cec.Bmc.Spec

/-- Alignment padding regions of the reused witness arena (`[len, align8 len)` per array). -/
public abbrev bmcPads (s : WcCtxState) : Mem 64 → Prop := wcArenaPads s

/-! ## 1. `i32` Word Arrays as `CEC2` Little-Endian Bytes -/

private theorem bmc_encode_eq {g : Aiger19} {i k : Nat} {p : CecProb} (hwf : g.Wf)
    (hp : bmcProb g i k = some p) :
    encodeCecProbOf p =
      u32sLE ((bmcHdrWords (Bmc.nPi g k) ((k + 1) * Bmc.blk g) (k + 1)).map BitVec.toNat) ++
      u32sLE ((bmcPairsFlat (Bmc.gates g i k)).map BitVec.toNat) ++
      u32sLE ((bmcPairsFlat (Bmc.outs g k)).map BitVec.toNat) := by
  obtain ⟨hok, rfl⟩ := Bmc.bmcProb_eq hp
  obtain ⟨_, hOut, hNodes⟩ := Bmc.ok_iff.mp hok
  have hGL : (Bmc.gates g i k).length = (k + 1) * Bmc.blk g := Bmc.gates_length hwf i k
  have hOL : (Bmc.outs g k).length = k + 1 := by simp [Bmc.outs]
  unfold cecMaxNodes at hNodes
  unfold cecMaxOut at hOut
  simp only [encodeCecProbOf, encodeCecProb, Bmc.aig, bmcHdrWords, wcCec2HdrWords,
    List.map_cons, List.map_nil, List.toList_toArray, List.length_map, hGL, hOL,
    wcPairsFlat_map_toNat]
  congr 3
  simp only [cec2Magic, cec2Version, BitVec.toNat_ofNat, List.cons.injEq]
  refine ⟨rfl, rfl, ?_, ?_, ?_, trivial⟩ <;> (symm; apply Nat.mod_eq_of_lt; omega)

/-! ## 2. BmcCtx, Latch Maps, CEC2 Buffer & Rest -/

private theorem sep_lcomm' {A B C : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ (B ⋆ C)) m) :
    (B ⋆ (A ⋆ C)) m := by
  rw [← sep_assoc, sep_comm A B, sep_assoc] at h; exact h

private theorem bmc_tail_pre_collapse {s : WcCtxState} {b : BmcCtxState}
    {X Y : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hPtrs : WcArenaPtrs s) (hTail : BmcTailPtrs s b)
    (hFit : s.work_ptr.toNat + s.work_cap.toNat < 2 ^ 64)
    (hX : X.length = s.L.toNat) (hY : Y.length = s.L.toNat)
    (hm : (region s.work_ptr (wcNeedBytes s) ⋆ (bmcCtxMem (bmcTail s) b ⋆
      (array (t := i32) b.lm0 X ⋆ (array (t := i32) b.lm1 Y ⋆ R)))) m) :
    ∃ pre : List UInt8, pre.length = wcNeedBytes s + bmcCtxBytesNat + 8 * s.L.toNat ∧
      (bytesMem s.work_ptr pre ⋆ R) m := by
  obtain ⟨hlm0, hlm1, -, -, hBound⟩ := hTail
  have hNeed := hPtrs.2.2.2.2.2.2.2
  have hTailN : (bmcTail s).toNat = s.work_ptr.toNat + wcNeedBytes s := by
    unfold bmcTail wcArenaTail; rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := s.work_ptr.isLt; have := s.work_cap.isLt; omega
  have hTotLe : wcNeedBytes s + bmcCtxBytesNat + 8 * s.L.toNat ≤ 2 ^ 64 := by
    have := s.work_ptr.isLt; have := s.work_cap.isLt; rw [hTailN] at hBound; omega
  have h4LLe : 4 * s.L.toNat ≤ 2 ^ 64 := by omega
  have hCtxR : ∀ m1, bmcCtxMem (bmcTail s) b m1 → region (bmcTail s) bmcCtxBytesNat m1 := by
    rw [bmcCtxMem_eq_At]; exact fun _ h => toBmcCtx_toBytes_len b ▸ bytes_to_region h
  have hXR : ∀ m1, array (t := i32) b.lm0 X m1 → region b.lm0 (4 * s.L.toNat) m1 :=
    fun _ h => array_i32_to_region_len hX h4LLe h
  have hYR : ∀ m1, array (t := i32) b.lm1 Y m1 → region b.lm1 (4 * s.L.toNat) m1 :=
    fun _ h => array_i32_to_region_len hY h4LLe h
  have hT : bmcTail s = s.work_ptr + BitVec.ofNat 64 (wcNeedBytes s) := rfl
  have hlm0' : b.lm0 = s.work_ptr + BitVec.ofNat 64 (wcNeedBytes s + bmcCtxBytesNat) := by
    rw [hlm0, hT, ptr_add_ofNat_assoc]
  have hlm1' : b.lm1 =
      s.work_ptr + BitVec.ofNat 64 (wcNeedBytes s + bmcCtxBytesNat + 4 * s.L.toNat) := by
    rw [hlm1, hlm0', ptr_add_ofNat_assoc]
  have hR1 := sep_mono_r (sep_mono2 hCtxR (sep_mono2 hXR (sep_mono2 hYR fun _ => id))) hm
  rw [hT, hlm0', hlm1'] at hR1
  rw [← sep_assoc, region_merge_of_sum rfl rfl (by omega),
    ← sep_assoc, region_merge_of_sum rfl rfl (by omega),
    ← sep_assoc, region_merge_of_sum rfl
      (by omega : wcNeedBytes s + bmcCtxBytesNat + 4 * s.L.toNat + 4 * s.L.toNat =
        wcNeedBytes s + bmcCtxBytesNat + 8 * s.L.toNat) hTotLe] at hR1
  exact region_to_bytesMem_frame hTotLe hR1

private theorem bmc_cec2_collapse {g : Aiger19} {i k : Nat} {p : CecProb} {b : BmcCtxState}
    {P R : Mem 64 → Prop} {m : Mem 64}
    (hwf : g.Wf) (hp : bmcProb g i k = some p) (hCM : BmcCtxMatch b g i k)
    (hOut : b.out0 = b.gate0 + BitVec.ofNat 64 (8 * ((b.k.toNat + 1) * b.blk.toNat)))
    (hFitG : 8 * ((k + 1) * Bmc.blk g) ≤ 2 ^ 64) (hFitO : 8 * (k + 1) ≤ 2 ^ 64)
    (hm : (P ⋆ (array (t := i32) (b.gate0 - 20#64)
        (bmcHdrWords b.n_pi.toNat ((k + 1) * b.blk.toNat) (k + 1)) ⋆
      (array (t := i32) b.gate0 (bmcPairsFlat (Bmc.gates g i k)) ⋆
      (array (t := i32) b.out0 (bmcPairsFlat (Bmc.outs g k)) ⋆ R)))) m) :
    (P ⋆ (bytesMem (b.gate0 - 20#64) (encodeCecProbOf p) ⋆ R)) m := by
  obtain ⟨hnpi, hblk, -, hk, -⟩ := hCM
  rw [hnpi, hblk] at hm
  rw [hk, hblk] at hOut
  have hGL : (Bmc.gates g i k).length = (k + 1) * Bmc.blk g := Bmc.gates_length hwf i k
  have hOL : (Bmc.outs g k).length = k + 1 := by simp [Bmc.outs]
  have hG : b.gate0 - 20#64 + BitVec.ofNat 64 (u32sLE ((bmcHdrWords (Bmc.nPi g k)
      ((k + 1) * Bmc.blk g) (k + 1)).map BitVec.toNat)).length = b.gate0 := by
    rw [u32sLE_map_toNat_len]
    simp only [bmcHdrWords, wcCec2HdrWords, List.length_cons, List.length_nil]
    exact BitVec.sub_add_cancel _ _
  have hO : b.gate0 - 20#64 + BitVec.ofNat 64 (u32sLE ((bmcHdrWords (Bmc.nPi g k)
      ((k + 1) * Bmc.blk g) (k + 1)).map BitVec.toNat) ++
      u32sLE ((bmcPairsFlat (Bmc.gates g i k)).map BitVec.toNat)).length = b.out0 := by
    rw [List.length_append, u32sLE_map_toNat_len, u32sLE_map_toNat_len, wcPairsFlat_length,
      hGL, hOut, BitVec.ofNat_add, ← BitVec.add_assoc]
    simp only [bmcHdrWords, wcCec2HdrWords, List.length_cons, List.length_nil]
    rw [show (BitVec.ofNat 64 (4 * (0 + 1 + 1 + 1 + 1 + 1)) : BitVec 64) = 20#64 from rfl,
      BitVec.sub_add_cancel]
    congr 2; omega
  have hA1 : array (t := i32) (b.gate0 - 20#64)
      (bmcHdrWords (Bmc.nPi g k) ((k + 1) * Bmc.blk g) (k + 1)) =
      bytesMem (b.gate0 - 20#64)
        (u32sLE ((bmcHdrWords (Bmc.nPi g k) ((k + 1) * Bmc.blk g) (k + 1)).map BitVec.toNat)) :=
    array_i32_eq_bytesMem_u32sLE _ _ (by simp [bmcHdrWords, wcCec2HdrWords])
  have hA2 : array (t := i32) b.gate0 (bmcPairsFlat (Bmc.gates g i k)) =
      bytesMem b.gate0 (u32sLE ((bmcPairsFlat (Bmc.gates g i k)).map BitVec.toNat)) :=
    array_i32_eq_bytesMem_u32sLE _ _ (by rw [wcPairsFlat_length, hGL]; omega)
  have hA3 : array (t := i32) b.out0 (bmcPairsFlat (Bmc.outs g k)) =
      bytesMem b.out0 (u32sLE ((bmcPairsFlat (Bmc.outs g k)).map BitVec.toNat)) :=
    array_i32_eq_bytesMem_u32sLE _ _ (by rw [wcPairsFlat_length, hOL]; omega)
  rw [bmc_encode_eq hwf hp, bytesMem_append, bytesMem_append, hG, hO, ← hA1, ← hA2, ← hA3]
  simp only [sep_assoc] at hm ⊢
  exact hm

private theorem bmc_enc_length {g : Aiger19} {i k : Nat} {p : CecProb} (hwf : g.Wf)
    (hp : bmcProb g i k = some p) :
    (encodeCecProbOf p).length = 20 + 8 * ((k + 1) * Bmc.blk g) + 8 * (k + 1) := by
  rw [bmc_encode_eq hwf hp]
  simp only [List.length_append, u32sLE_map_toNat_len, wcPairsFlat_length,
    Bmc.gates_length hwf i k, bmcHdrWords, wcCec2HdrWords, List.length_cons, List.length_nil]
  simp [Bmc.outs]
  omega

/-! ## 3. `bmc_final_collapse` -/

/-- Final heap collapse of `bmc_build`: the whole work buffer is `pre ++ cec2 ++ post`. -/
public theorem bmc_final_collapse {s : WcCtxState} {b : BmcCtxState} {g : Aiger19} {i k : Nat}
    {p : CecProb} {X Y : List (BitVec 32)} {val st : List UInt8} {pl : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hwf : g.Wf) (hp : bmcProb g i k = some p) (hWM : Bmc.Spec.WcModelMatch s g)
    (hCM : BmcCtxMatch b g i k) (hPtrs : WcArenaPtrs s) (hTail : BmcTailPtrs s b)
    (hFit : s.work_ptr.toNat + s.work_cap.toNat < 2 ^ 64)
    (hX : X.length = s.L.toNat) (hY : Y.length = s.L.toNat)
    (hVal : val.length = s.M.toNat + 1) (hSt : st.length = s.L.toNat)
    (hpl : pl.toNat = 20 + 8 * ((k + 1) * Bmc.blk g) + 8 * (k + 1))
    (hm : (wcCtxMem s.work_ptr s ⋆ bmcModelMem s g ⋆ bytesMem s.val val ⋆
      bytesMem s.state st ⋆ bmcPads s ⋆ bmcCtxMem (bmcTail s) b ⋆
      array (t := i32) b.lm0 X ⋆ array (t := i32) b.lm1 Y ⋆
      array (t := i32) (b.gate0 - 20#64)
        (bmcHdrWords b.n_pi.toNat ((k + 1) * b.blk.toNat) (k + 1)) ⋆
      array (t := i32) b.gate0 (bmcPairsFlat (Bmc.gates g i k)) ⋆
      array (t := i32) b.out0 (bmcPairsFlat (Bmc.outs g k)) ⋆
      region (b.out0 + BitVec.ofNat 64 (8 * (k + 1))) (bmcRestBytes s b) ⋆ R) m) :
    ∃ pre post : List UInt8,
      b.gate0 - 20#64 = s.work_ptr + BitVec.ofNat 64 pre.length ∧
      pl.toNat = (encodeCecProbOf p).length ∧
      pre.length + (encodeCecProbOf p).length + post.length = s.work_cap.toNat ∧
      (bytesMem s.work_ptr pre ⋆ bytesMem (b.gate0 - 20#64) (encodeCecProbOf p) ⋆
        bytesMem (b.gate0 - 20#64 + pl) post ⋆ R) m := by
  obtain ⟨hGI, hGL, hGA, hGM, hGNb, hGC, hMle⟩ := hWM
  have hBwf := hwf.base_wf
  have hm0 : (wcCtxMem s.work_ptr s ⋆ array (t := i32) s.lnxt (wcU32List g.base.latchNext) ⋆
      bytesMem s.lrst (wcRstBytes g.base.latchReset) ⋆
      array (t := i32) s.bad (wcU32List g.badLits) ⋆
      array (t := i32) s.cons (wcU32List g.cons) ⋆
      array (t := i32) s.ands (wcAndsFlat g.base.ands) ⋆
      bytesMem s.val val ⋆ bytesMem s.state st ⋆ wcArenaPads s ⋆
      (bmcCtxMem (bmcTail s) b ⋆ (array (t := i32) b.lm0 X ⋆ (array (t := i32) b.lm1 Y ⋆
        (array (t := i32) (b.gate0 - 20#64)
          (bmcHdrWords b.n_pi.toNat ((k + 1) * b.blk.toNat) (k + 1)) ⋆
        (array (t := i32) b.gate0 (bmcPairsFlat (Bmc.gates g i k)) ⋆
        (array (t := i32) b.out0 (bmcPairsFlat (Bmc.outs g k)) ⋆
        (region (b.out0 + BitVec.ofNat 64 (8 * (k + 1))) (bmcRestBytes s b) ⋆ R)))))))) m := by
    unfold bmcModelMem wcModelMem at hm
    rw [show bmcPads s = wcArenaPads s from rfl] at hm
    framecalc using hm
  have hReg := wcArenaPre_to_region hPtrs
    (by simp [hBwf.latchNext_sz, hGL]) (by simp [hBwf.latchReset_sz, hGL])
    (by simp [hGNb]) (by simp [hGC]) (by simp [hBwf.ands_sz, hGA]) hVal hSt hm0
  obtain ⟨pre, hpre, h2⟩ := bmc_tail_pre_collapse hPtrs hTail hFit hX hY hReg
  have hTailN0 : (bmcTail s).toNat = s.work_ptr.toNat + wcNeedBytes s := by
    have hNeed : wcNeedBytes s ≤ s.work_cap.toNat := hPtrs.2.2.2.2.2.2.2
    unfold bmcTail wcArenaTail; rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := s.work_ptr.isLt; have := s.work_cap.isLt; omega
  have hB0 : s.work_ptr.toNat + wcNeedBytes s + 48 + 8 * s.L.toNat +
      (20 + 8 * ((k + 1) * Bmc.blk g) + 8 * (k + 1)) < 2 ^ 64 := by
    have hBnd := hTail.2.2.2.2
    rw [hCM.2.2.2.1, hCM.2.1, hTailN0] at hBnd
    simp only [bmcCtxBytesNat] at hBnd; omega
  have h3 := bmc_cec2_collapse hwf hp hCM hTail.2.2.2.1 (by omega) (by omega) h2
  have h4 := sep_lcomm' (sep_mono_r (fun _ h => sep_lcomm' h) h3)
  obtain ⟨hlm0, hlm1, hg0, ho0, hBound⟩ := hTail
  obtain ⟨hnpi, hblk, -, hk, -⟩ := hCM
  have hNeed : wcNeedBytes s ≤ s.work_cap.toNat := hPtrs.2.2.2.2.2.2.2
  simp only [bmcCtxBytesNat, hk, hblk] at hBound ho0
  have bv64_add_toNat : ∀ {p : BitVec 64} {a : Nat},
      p.toNat + a < 2 ^ 64 → (p + BitVec.ofNat 64 a).toNat = p.toNat + a := fun {p a} h => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (a := a) (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h),
      Nat.mod_eq_of_lt h]
  have hTailN : (bmcTail s).toNat = s.work_ptr.toNat + wcNeedBytes s :=
    bv64_add_toNat (Nat.lt_of_le_of_lt (Nat.add_le_add_left hNeed _) hFit)
  have hB : s.work_ptr.toNat + wcNeedBytes s + 48 + 8 * s.L.toNat +
      (20 + 8 * ((k + 1) * Bmc.blk g) + 8 * (k + 1)) < 2 ^ 64 := by
    rw [← hTailN]; exact Nat.lt_of_le_of_lt hBound hFit
  have hLm0N : b.lm0.toNat = s.work_ptr.toNat + wcNeedBytes s + 48 := by
    rw [hlm0, bv64_add_toNat (by
      rw [hTailN]; simp only [bmcCtxBytesNat]
      exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hB),
      hTailN]; rfl
  have hLm1N : b.lm1.toNat = s.work_ptr.toNat + wcNeedBytes s + 48 + 4 * s.L.toNat := by
    rw [hlm1, bv64_add_toNat (by
      rw [hLm0N]
      have h4le8 : 4 * s.L.toNat ≤ 8 * s.L.toNat := Nat.mul_le_mul_right _ (by decide)
      exact Nat.lt_of_le_of_lt
        (Nat.le_trans (Nat.add_le_add_left h4le8 _) (Nat.le_add_right _ _)) hB), hLm0N]
  have hG0N : b.gate0.toNat =
      s.work_ptr.toNat + wcNeedBytes s + 48 + 8 * s.L.toNat + 20 := by
    have h44 : ∀ a l : Nat, a + 4 * l + (4 * l + 20) = a + 8 * l + 20 := fun a l => by omega
    rw [hg0, bv64_add_toNat (by
      rw [hLm1N, h44]
      exact Nat.lt_of_le_of_lt
        (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) _)
        hB), hLm1N, h44]
  have hO0N : b.out0.toNat = s.work_ptr.toNat + wcNeedBytes s + 48 + 8 * s.L.toNat + 20 +
      8 * ((k + 1) * Bmc.blk g) := by
    rw [ho0, bv64_add_toNat (by
      rw [hG0N]
      exact Nat.lt_of_le_of_lt (by
        rw [Nat.add_assoc (s.work_ptr.toNat + wcNeedBytes s + 48 + 8 * s.L.toNat)]
        exact Nat.add_le_add_left (Nat.le_add_right _ _) _) hB), hG0N]
  have hRestLe : bmcRestBytes s b ≤ 2 ^ 64 := by
    unfold bmcRestBytes
    exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_of_lt hFit)
  obtain ⟨post, hpost, h5⟩ := region_to_bytesMem_frame hRestLe h4
  have hEncL := bmc_enc_length hwf hp
  have hPre : b.gate0 - 20#64 = s.work_ptr + BitVec.ofNat 64 pre.length := by
    rw [hg0, hlm1, hlm0, hpre]
    unfold bmcTail wcArenaTail
    simp only [ptr_add_ofNat_assoc, bmcCtxBytesNat]
    have h44 : ∀ a l : Nat, a + 4 * l + (4 * l + 20) = a + 8 * l + 20 := fun a l => by omega
    rw [h44, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact BitVec.add_sub_cancel _ 20#64
  have hRest : b.gate0 - 20#64 + pl = b.out0 + BitVec.ofNat 64 (8 * (k + 1)) := by
    rw [show pl = BitVec.ofNat 64 pl.toNat from (BitVec.ofNat_toNat 64 pl).symm, hpl, ho0]
    rw [Nat.add_assoc 20, BitVec.ofNat_add, ← BitVec.add_assoc,
      show BitVec.ofNat 64 20 = 20#64 from rfl,
      BitVec.sub_add_cancel, BitVec.ofNat_add, BitVec.add_assoc]
  refine ⟨pre, post, hPre, by rw [hpl, hEncL], ?_, ?_⟩
  · rw [hpre, hEncL, hpost]
    unfold bmcRestBytes
    rw [hO0N, hk]
    simp only [bmcCtxBytesNat]
    have hEq : ∀ wp wc w b c d : Nat,
        wp + w + 48 + b + (20 + c + d) ≤ wp + wc →
        w + 48 + b + (20 + c + d) + (wp + wc - (wp + w + 48 + b + 20 + c + d)) = wc :=
      fun _ _ _ _ _ _ h => by omega
    rw [hTailN] at hBound
    exact hEq s.work_ptr.toNat s.work_cap.toNat (wcNeedBytes s) (8 * s.L.toNat)
      (8 * ((k + 1) * Bmc.blk g)) (8 * (k + 1)) hBound
  · rw [hRest]
    simp only [sep_assoc]
    exact sep_mono_r (fun _ h => sep_lcomm' h) (sep_lcomm' h5)

end LeanQbe.T.Examples.Cec.Bmc.Proofs
