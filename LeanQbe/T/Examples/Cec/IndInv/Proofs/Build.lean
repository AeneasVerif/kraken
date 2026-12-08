/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Cec.IndInv.Src.Module
public import LeanQbe.T.Examples.Cec.IndInv.Spec.Core
public import LeanQbe.T.Examples.Cec.IndInv.Spec.Stages
public import LeanQbe.T.Examples.Cec.Witness.Spec.Stages
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.SliceCarve
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.Arith
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.Witness.Proofs.Common
import LeanQbe.T.Examples.Cec.IndInv.Proofs.Common
import LeanQbe.T.Examples.Cec.IndInv.Proofs.Scan
import LeanQbe.T.Examples.Cec.IndInv.Proofs.Emit

/-!
# `ii_build` Composition & Final Heap Collapse (`Cec/IndInv/Proofs/Build.lean`)

Proves `ii_build_wp`: FrameCalc V2 WP soundness for `ii_build` against `iiBuildSpec`
(`set_option framecalc.check true`, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.IndInv.Proofs

open Std.ExtHashMap
open LeanQbe.T
open scoped LeanQbe.T.C0Grind
open LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.FrontDoor.Spec (align8Nat)
open LeanQbe.T.Examples.Cec.Witness.Spec
open LeanQbe.T.Examples.Cec.Witness.Proofs
open LeanQbe.T.Examples.Cec.IndInv
open LeanQbe.T.Examples.Cec.IndInv.Spec
open LeanQbe.T.Examples.Cec.IndInv.Src.IndInv

/-! ## 1. Witness-Arena Unpack, Collapse & `CEC2` Encoding Collapse -/

private def iiPads (s : WcCtxState) : Mem 64 → Prop :=
  region (s.lnxt + BitVec.ofNat 64 (4 * s.L.toNat)) (align8Nat (4 * s.L.toNat) - 4 * s.L.toNat) ⋆
  region (s.lrst + BitVec.ofNat 64 s.L.toNat) (align8Nat s.L.toNat - s.L.toNat) ⋆
  region (s.bad + BitVec.ofNat 64 (4 * s.n_bad.toNat))
    (align8Nat (4 * s.n_bad.toNat) - 4 * s.n_bad.toNat) ⋆
  region (s.cons + BitVec.ofNat 64 (4 * s.C.toNat)) (align8Nat (4 * s.C.toNat) - 4 * s.C.toNat) ⋆
  region (s.val + BitVec.ofNat 64 (s.M.toNat + 1)) (align8Nat (s.M.toNat + 1) - (s.M.toNat + 1)) ⋆
  region (s.state + BitVec.ofNat 64 s.L.toNat) (align8Nat s.L.toNat - s.L.toNat)

private theorem ii_arena_unpack {s : WcCtxState}
    {lnxt : List (BitVec 32)} {lrst : List UInt8}
    {bad cons ands : List (BitVec 32)} {val st : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (wcArenaMem s lnxt lrst bad cons ands val st ⋆ R) m) :
    (wcCtxMem s.work_ptr s ⋆ array (t := i32) s.lnxt lnxt ⋆ bytesMem s.lrst lrst ⋆
      array (t := i32) s.bad bad ⋆ array (t := i32) s.cons cons ⋆
      array (t := i32) s.ands ands ⋆ bytesMem s.val val ⋆ bytesMem s.state st ⋆
      iiPads s ⋆ region (iiTail s) (s.work_cap.toNat - wcNeedBytes s) ⋆ R) m := by
  unfold wcArenaMem at hm
  unfold iiPads iiTail
  dsimp only at hm ⊢
  framecalc using hm

private theorem bytesOf_i32_eq_u32sLE (ws : List (BitVec 32)) :
    bytesOf (t := i32) ws = u32sLE (ws.map BitVec.toNat) := by
  unfold bytesOf u32sLE; rw [List.flatMap_map]
  congr 1; funext x
  rw [RegionBytes.toInt_i32_setWidth, show i32.bytes = 4 from rfl, BytesU32.toBytes4_bv32]
  simp only [u32LE, show (0xFF : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

private theorem u32sLE_map_toNat_len (ws : List (BitVec 32)) :
    (u32sLE (ws.map BitVec.toNat)).length = 4 * ws.length := by
  rw [← bytesOf_i32_eq_u32sLE, FC.bytesOf_i32_length]

private theorem array_i32_eq_bytesMem_u32sLE (a : BitVec 64) (ws : List (BitVec 32))
    (hfit : 4 * ws.length ≤ 2 ^ 64) :
    array (t := i32) a ws = bytesMem a (u32sLE (ws.map BitVec.toNat)) := by
  rw [RegionBytes.array_i32_eq_bytes a ws hfit,
    ← bytesMem_eq_bytes a _ (by rw [FC.bytesOf_i32_length]; exact hfit), bytesOf_i32_eq_u32sLE]

private theorem iiPairsFlat_map_toNat (ps : List (UInt32 × UInt32)) :
    (iiPairsFlat ps).map BitVec.toNat =
      (ps.map fun q => (q.1.toNat, q.2.toNat)).flatMap fun q => [q.1, q.2] := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [iiPairsFlat, List.flatMap_cons, List.map_append, List.map_cons, List.map_nil,
      UInt32.toNat_toBitVec] at ih ⊢
    rw [ih]

private theorem ii_encode_eq {g : Aiger19} {ci : IndInv} {p : CecProb} (hwf : g.Wf)
    (hp : indInvProb g ci = some p) :
    encodeCecProbOf p =
      u32sLE ((iiHdrWords (IndInv.nPi g) (IndInv.nGates g ci) (IndInv.nOut ci)).map BitVec.toNat) ++
      u32sLE ((iiPairsFlat (IndInv.gates g ci)).map BitVec.toNat) ++
      u32sLE ((iiPairsFlat (IndInv.outs g ci)).map BitVec.toNat) := by
  obtain ⟨hok, rfl⟩ := IndInv.indInvProb_eq hp
  obtain ⟨_, hOut, hNodes, _⟩ := IndInv.ok_iff.mp hok
  have hGL : (IndInv.gates g ci).length = IndInv.nGates g ci := IndInv.gates_length hwf ci
  have hOL : (IndInv.outs g ci).length = IndInv.nOut ci := IndInv.outs_length g ci
  unfold cecMaxNodes at hNodes; unfold cecMaxOut at hOut
  simp only [encodeCecProbOf, encodeCecProb, IndInv.aig, iiHdrWords, List.map_cons,
    List.map_nil, List.toList_toArray, List.length_map, hGL, hOL, iiPairsFlat_map_toNat]
  congr 3
  simp only [cec2Magic, cec2Version, BitVec.toNat_ofNat, List.cons.injEq]
  refine ⟨rfl, rfl, ?_, ?_, ?_, trivial⟩ <;> (symm; apply Nat.mod_eq_of_lt; omega)

private theorem ii_enc_length {g : Aiger19} {ci : IndInv} {p : CecProb} (hwf : g.Wf)
    (hp : indInvProb g ci = some p) :
    (encodeCecProbOf p).length = 20 + 8 * IndInv.nGates g ci + 8 * IndInv.nOut ci := by
  rw [ii_encode_eq hwf hp]
  simp only [List.length_append, u32sLE_map_toNat_len, iiPairsFlat_length,
    IndInv.gates_length hwf ci, IndInv.outs_length g ci, iiHdrWords, List.length_cons,
    List.length_nil]
  omega

private theorem arr32_pad_to_region {p : BitVec 64} {ws : List (BitVec 32)} {k : Nat}
    (hl : ws.length = k) (hf : align8Nat (4 * k) ≤ 2 ^ 64) {m : Mem 64}
    (hm : (array (t := i32) p ws ⋆
      region (p + BitVec.ofNat 64 (4 * k)) (align8Nat (4 * k) - 4 * k)) m) :
    region p (align8Nat (4 * k)) m := by
  have : 4 * k ≤ align8Nat (4 * k) := by unfold align8Nat; omega
  rw [← region_merge_of_sum (a := p) (n1 := 4 * k) (n2 := align8Nat (4 * k) - 4 * k)
    rfl (by omega) hf]
  exact sep_mono (fun _ => array_i32_to_region_len hl (by omega)) hm

private theorem bytes_pad_to_region {p : BitVec 64} {bs : List UInt8} {k : Nat}
    (hl : bs.length = k) (hf : align8Nat k ≤ 2 ^ 64) {m : Mem 64}
    (hm : (bytesMem p bs ⋆ region (p + BitVec.ofNat 64 k) (align8Nat k - k)) m) :
    region p (align8Nat k) m := by
  have : k ≤ align8Nat k := by unfold align8Nat; omega
  rw [← region_merge_of_sum (a := p) (n1 := k) (n2 := align8Nat k - k) rfl (by omega) hf]
  exact sep_mono (fun _ => bytesMem_to_region_len hl (by omega)) hm

private theorem ii_arenaPre_to_region {s : WcCtxState}
    {lnxt : List (BitVec 32)} {lrst : List UInt8}
    {bad cons ands : List (BitVec 32)} {val st : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hPtrs : WcArenaPtrs s)
    (hLn : lnxt.length = s.L.toNat) (hLr : lrst.length = s.L.toNat)
    (hBd : bad.length = s.n_bad.toNat) (hCn : cons.length = s.C.toNat)
    (hAn : ands.length = 2 * s.A.toNat) (hVl : val.length = s.M.toNat + 1)
    (hSt : st.length = s.L.toNat)
    (hm0 : (wcCtxMem s.work_ptr s ⋆ array (t := i32) s.lnxt lnxt ⋆ bytesMem s.lrst lrst ⋆
      array (t := i32) s.bad bad ⋆ array (t := i32) s.cons cons ⋆
      array (t := i32) s.ands ands ⋆ bytesMem s.val val ⋆ bytesMem s.state st ⋆
      iiPads s ⋆ R) m) :
    (region s.work_ptr (wcNeedBytes s) ⋆ R) m := by
  rcases hPtrs with ⟨hLnxt, hLrst, hBad, hCons, hAnds, hVal, hStP, hNeed⟩
  have hCapLt := s.work_cap.isLt
  unfold wcNeedBytes at hNeed
  have hm : ((wcCtxMem s.work_ptr s ⋆
      ((array (t := i32) s.lnxt lnxt ⋆
        region (s.lnxt + BitVec.ofNat 64 (4 * s.L.toNat))
          (align8Nat (4 * s.L.toNat) - 4 * s.L.toNat)) ⋆
      ((bytesMem s.lrst lrst ⋆
        region (s.lrst + BitVec.ofNat 64 s.L.toNat) (align8Nat s.L.toNat - s.L.toNat)) ⋆
      ((array (t := i32) s.bad bad ⋆
        region (s.bad + BitVec.ofNat 64 (4 * s.n_bad.toNat))
          (align8Nat (4 * s.n_bad.toNat) - 4 * s.n_bad.toNat)) ⋆
      ((array (t := i32) s.cons cons ⋆
        region (s.cons + BitVec.ofNat 64 (4 * s.C.toNat))
          (align8Nat (4 * s.C.toNat) - 4 * s.C.toNat)) ⋆
      (array (t := i32) s.ands ands ⋆
      ((bytesMem s.val val ⋆
        region (s.val + BitVec.ofNat 64 (s.M.toNat + 1))
          (align8Nat (s.M.toNat + 1) - (s.M.toNat + 1))) ⋆
      ((bytesMem s.state st ⋆
        region (s.state + BitVec.ofNat 64 s.L.toNat) (align8Nat s.L.toNat - s.L.toNat)) ⋆
      emp)))))))) ⋆ R) m := by
    rw [sep_emp]; unfold iiPads at hm0; framecalc using hm0
  have hCtxR : ∀ m1, wcCtxMem s.work_ptr s m1 → region s.work_ptr wcCtxBytesNat m1 := by
    rw [wcCtxMem_eq_At]; exact fun _ h => toWcCtx_toBytes_len s ▸ bytes_to_region h
  have hAndsR : ∀ m1, array (t := i32) s.ands ands m1 → region s.ands (8 * s.A.toNat) m1 :=
    fun _ h => (show 4 * (2 * s.A.toNat) = 8 * s.A.toNat by omega) ▸
      array_i32_to_region_len hAn (by omega) h
  have hSeq : (SliceCarve.regionSeq
      [ (s.work_ptr, wcCtxBytesNat)
      , (s.lnxt, align8Nat (4 * s.L.toNat))
      , (s.lrst, align8Nat s.L.toNat)
      , (s.bad, align8Nat (4 * s.n_bad.toNat))
      , (s.cons, align8Nat (4 * s.C.toNat))
      , (s.ands, 8 * s.A.toNat)
      , (s.val, align8Nat (s.M.toNat + 1))
      , (s.state, align8Nat s.L.toNat) ] ⋆ R) m :=
    sep_mono (sep_mono2 hCtxR <| sep_mono2 (fun _ => arr32_pad_to_region hLn (by omega)) <|
      sep_mono2 (fun _ => bytes_pad_to_region hLr (by omega)) <|
      sep_mono2 (fun _ => arr32_pad_to_region hBd (by omega)) <|
      sep_mono2 (fun _ => arr32_pad_to_region hCn (by omega)) <|
      sep_mono2 hAndsR <| sep_mono2 (fun _ => bytes_pad_to_region hVl (by omega)) <|
      sep_mono2 (fun _ => bytes_pad_to_region hSt (by omega)) fun _ => id) hm
  refine SliceCarve.region_merge_many ?_ (by simp [wcNeedBytes]; omega)
    (by unfold wcNeedBytes; omega) hSeq
  exact ⟨rfl, hLnxt, hLrst, hBad, hCons, hAnds, hVal, hStP, trivial⟩

private theorem ii_cec2_collapse {g : Aiger19} {ci : IndInv} {p : CecProb} {ix : IndInvCtxState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hwf : g.Wf) (hp : indInvProb g ci = some p) (hCM : IndInvCtxMatch ix g ci)
    (hOut : ix.out0 = ix.gate0 + BitVec.ofNat 64 (8 * ix.n_gates.toNat))
    (hm : (array (t := i32) (ix.gate0 - 20#64)
        (iiHdrWords ix.n_pi.toNat ix.n_gates.toNat ix.n_out.toNat) ⋆
      array (t := i32) ix.gate0 (iiPairsFlat (IndInv.gates g ci)) ⋆
      array (t := i32) ix.out0 (iiPairsFlat (IndInv.outs g ci)) ⋆ R) m) :
    (bytesMem (ix.gate0 - 20#64) (encodeCecProbOf p) ⋆ R) m := by
  obtain ⟨hok, _⟩ := IndInv.indInvProb_eq hp
  obtain ⟨_, hOutMax, hNodesMax, _⟩ := IndInv.ok_iff.mp hok
  unfold cecMaxNodes at hNodesMax; unfold cecMaxOut at hOutMax
  obtain ⟨_, _, _, hNpi, hNg, hNo, _⟩ := hCM
  have hGL : (IndInv.gates g ci).length = IndInv.nGates g ci := IndInv.gates_length hwf ci
  have hOL : (IndInv.outs g ci).length = IndInv.nOut ci := IndInv.outs_length g ci
  rw [hNpi, hNg, hNo] at hm
  rw [hNg] at hOut
  rw [array_i32_eq_bytesMem_u32sLE _ _ (by simp [iiHdrWords]),
    array_i32_eq_bytesMem_u32sLE _ _ (by rw [iiPairsFlat_length, hGL]; omega),
    array_i32_eq_bytesMem_u32sLE _ _ (by rw [iiPairsFlat_length, hOL]; omega)] at hm
  have hG : ix.gate0 - 20#64 + BitVec.ofNat 64 (u32sLE ((iiHdrWords (IndInv.nPi g)
      (IndInv.nGates g ci) (IndInv.nOut ci)).map BitVec.toNat)).length = ix.gate0 := by
    rw [u32sLE_map_toNat_len]; simp only [iiHdrWords, List.length_cons, List.length_nil]
    exact BitVec.sub_add_cancel _ _
  have hO : ix.gate0 - 20#64 + BitVec.ofNat 64 (u32sLE ((iiHdrWords (IndInv.nPi g)
      (IndInv.nGates g ci) (IndInv.nOut ci)).map BitVec.toNat) ++
      u32sLE ((iiPairsFlat (IndInv.gates g ci)).map BitVec.toNat)).length = ix.out0 := by
    rw [List.length_append, u32sLE_map_toNat_len, u32sLE_map_toNat_len, iiPairsFlat_length, hGL,
      hOut, BitVec.ofNat_add, ← BitVec.add_assoc]
    simp only [iiHdrWords, List.length_cons, List.length_nil]
    rw [show (BitVec.ofNat 64 (4 * (0 + 1 + 1 + 1 + 1 + 1)) : BitVec 64) = 20#64 from rfl,
      BitVec.sub_add_cancel]
    congr 2; omega
  rw [ii_encode_eq hwf hp, bytesMem_append, bytesMem_append, hG, hO]
  framecalc using hm

private theorem ii_final_collapse {s : WcCtxState} {ix : IndInvCtxState} {g : Aiger19}
    {ci : IndInv} {p : CecProb} {val st : List UInt8} {pl : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hwf : g.Wf) (hp : indInvProb g ci = some p) (hWM : IiModelMatch s g)
    (hCM : IndInvCtxMatch ix g ci) (hPtrs : WcArenaPtrs s) (hTail : IndInvTailPtrs s ix)
    (hFit : s.work_ptr.toNat + s.work_cap.toNat < 2 ^ 64)
    (hVal : val.length = s.M.toNat + 1) (hSt : st.length = s.L.toNat)
    (hpl : pl.toNat = 20 + 8 * IndInv.nGates g ci + 8 * IndInv.nOut ci)
    (hm : (wcCtxMem s.work_ptr s ⋆ iiModelMem s g ⋆ bytesMem s.val val ⋆
      bytesMem s.state st ⋆ iiPads s ⋆ indInvCtxMem (iiTail s) ix ⋆
      array (t := i32) (ix.gate0 - 20#64)
        (iiHdrWords ix.n_pi.toNat ix.n_gates.toNat ix.n_out.toNat) ⋆
      array (t := i32) ix.gate0 (iiPairsFlat (IndInv.gates g ci)) ⋆
      array (t := i32) ix.out0 (iiPairsFlat (IndInv.outs g ci)) ⋆
      region (ix.out0 + BitVec.ofNat 64 (8 * ix.n_out.toNat)) (iiRestBytes s ix) ⋆ R) m) :
    ∃ pre post : List UInt8,
      ix.gate0 - 20#64 = s.work_ptr + BitVec.ofNat 64 pre.length ∧
      pl.toNat = (encodeCecProbOf p).length ∧
      pre.length + (encodeCecProbOf p).length + post.length = s.work_cap.toNat ∧
      (bytesMem s.work_ptr pre ⋆ bytesMem (ix.gate0 - 20#64) (encodeCecProbOf p) ⋆
        bytesMem (ix.gate0 - 20#64 + pl) post ⋆ R) m := by
  obtain ⟨hGI, hGL, hGA, hGM, hGNb, hGC, _⟩ := hWM
  obtain ⟨hg0, ho0, hBound⟩ := hTail
  have ⟨_, _, _, _, hNg, hNo, _⟩ := hCM
  have hBwf := hwf.base_wf
  have hNeed : wcNeedBytes s ≤ s.work_cap.toNat := hPtrs.2.2.2.2.2.2.2
  have hTailN : (iiTail s).toNat = s.work_ptr.toNat + wcNeedBytes s := by
    unfold iiTail; wnf_omega
  rw [hTailN, hNg, hNo] at hBound
  simp only [indInvCtxBytesNat] at hBound
  let restCec2 : Mem 64 → Prop :=
    array (t := i32) (ix.gate0 - 20#64)
      (iiHdrWords ix.n_pi.toNat ix.n_gates.toNat ix.n_out.toNat) ⋆
    array (t := i32) ix.gate0 (iiPairsFlat (IndInv.gates g ci)) ⋆
    array (t := i32) ix.out0 (iiPairsFlat (IndInv.outs g ci)) ⋆
    region (ix.out0 + BitVec.ofNat 64 (8 * ix.n_out.toNat)) (iiRestBytes s ix) ⋆ R
  have h1 : (region s.work_ptr (wcNeedBytes s) ⋆ (indInvCtxMem (iiTail s) ix ⋆ restCec2)) m := by
    refine ii_arenaPre_to_region hPtrs ?_ ?_ ?_ ?_ ?_ hVal hSt
      (by unfold iiModelMem at hm; dsimp only [restCec2]; framecalc using hm)
    · simp [hBwf.latchNext_sz, hGL]
    · simp [hBwf.latchReset_sz, hGL]
    · simp [hGNb]
    · simp [hGC]
    · simp [hBwf.ands_sz, hGA]
  have hIxR : ∀ m1, indInvCtxMem (iiTail s) ix m1 → region (iiTail s) indInvCtxBytesNat m1 := by
    rw [indInvCtxMem_eq_At]; exact fun _ h => toIndInvCtx_toBytes_len ix ▸ bytes_to_region h
  rw [← sep_assoc] at h1
  have h1m := sep_mono (fun _ h => sep_mono_r hIxR h) h1
  rw [region_merge_of_sum (p := iiTail s) rfl rfl (by simp [indInvCtxBytesNat]; omega)] at h1m
  obtain ⟨pre, hpre, h2⟩ :=
    region_to_bytesMem_frame (by simp [indInvCtxBytesNat]; omega) h1m
  dsimp only [restCec2] at h2
  have h3 := ii_cec2_collapse (m := m)
    (R := region (ix.out0 + BitVec.ofNat 64 (8 * ix.n_out.toNat)) (iiRestBytes s ix) ⋆
      bytesMem s.work_ptr pre ⋆ R)
    hwf hp hCM ho0 (by framecalc using h2)
  have hG0N : ix.gate0.toNat = s.work_ptr.toNat + wcNeedBytes s + 40 + 20 := by
    rw [hg0]; simp only [indInvCtxBytesNat]; c0_grind
  have hO0N : ix.out0.toNat =
      s.work_ptr.toNat + wcNeedBytes s + 40 + 20 + 8 * IndInv.nGates g ci := by
    rw [ho0, hNg]; c0_grind
  obtain ⟨post, hpost, h4⟩ := region_to_bytesMem_frame
    (a := ix.out0 + BitVec.ofNat 64 (8 * ix.n_out.toNat)) (n := iiRestBytes s ix) (m := m)
    (R := bytesMem (ix.gate0 - 20#64) (encodeCecProbOf p) ⋆ bytesMem s.work_ptr pre ⋆ R)
    (by unfold iiRestBytes; omega) (by framecalc using h3)
  have hEncL := ii_enc_length hwf hp
  have hPre : ix.gate0 - 20#64 = s.work_ptr + BitVec.ofNat 64 pre.length := by
    simp only [indInvCtxBytesNat] at hpre; c0_grind
  have hRest : ix.gate0 - 20#64 + pl = ix.out0 + BitVec.ofNat 64 (8 * ix.n_out.toNat) := by
    c0_grind
  refine ⟨pre, post, hPre, by rw [hpl, hEncL], ?_, by rw [hRest]; framecalc using h4⟩
  rw [hpre, hEncL, hpost]; unfold iiRestBytes
  rw [hO0N, hNo]; simp only [indInvCtxBytesNat]; omega

/-! ## 2. Gate/Output Slice Split & Rejoin Helper for the 4 Emitter Stages -/

private theorem array_i32_join4 {a : BitVec 64} {l1 l2 l3 l4 : List (BitVec 32)} :
    (array (t := i32) a l1 ⋆
      array (t := i32) (a + BitVec.ofNat 64 (4 * l1.length)) l2 ⋆
      array (t := i32) (a + BitVec.ofNat 64 (4 * (l1.length + l2.length))) l3 ⋆
      array (t := i32) (a + BitVec.ofNat 64 (4 * (l1.length + l2.length + l3.length))) l4) =
    array (t := i32) a (l1 ++ l2 ++ l3 ++ l4) := by
  rw [array_i32_join rfl, array_i32_join (by simp), array_i32_join (by simp; congr 2; omega)]

private theorem array_i32_split4 {a : BitVec 64} {xs : List (BitVec 32)} {n1 n2 n3 : Nat}
    (h : n1 + n2 + n3 ≤ xs.length) :
    ∃ l1 l2 l3 l4 : List (BitVec 32),
      l1.length = n1 ∧ l2.length = n2 ∧ l3.length = n3 ∧ l4.length = xs.length - (n1 + n2 + n3) ∧
      array (t := i32) a xs =
        (array (t := i32) a l1 ⋆
         array (t := i32) (a + BitVec.ofNat 64 (4 * n1)) l2 ⋆
         array (t := i32) (a + BitVec.ofNat 64 (4 * (n1 + n2))) l3 ⋆
         array (t := i32) (a + BitVec.ofNat 64 (4 * (n1 + n2 + n3))) l4) := by
  let l1 := xs.take n1
  let l2 := (xs.drop n1).take n2
  let l3 := (xs.drop (n1 + n2)).take n3
  let l4 := xs.drop (n1 + n2 + n3)
  have h1 : l1.length = n1 := by simp [l1]; omega
  have h2 : l2.length = n2 := by simp [l2]; omega
  have h3 : l3.length = n3 := by simp [l3]; omega
  have h4 : l4.length = xs.length - (n1 + n2 + n3) := by simp [l4]
  have hEq : l1 ++ l2 ++ l3 ++ l4 = xs := by
    have hd3 : l4 = (xs.drop (n1 + n2)).drop n3 := by simp only [l4, List.drop_drop]
    have ha : l3 ++ l4 = xs.drop (n1 + n2) := by
      rw [hd3]; exact List.take_append_drop n3 _
    have hd2 : xs.drop (n1 + n2) = (xs.drop n1).drop n2 := by rw [List.drop_drop]
    have hb : l2 ++ (l3 ++ l4) = xs.drop n1 := by
      rw [ha, hd2]; exact List.take_append_drop n2 _
    rw [List.append_assoc, List.append_assoc, hb]; exact List.take_append_drop n1 xs
  refine ⟨l1, l2, l3, l4, h1, h2, h3, h4, ?_⟩
  rw [← hEq, ← array_i32_join4, h1, h2, h3]

private theorem parseIndInv_clauses_aux {bs : List UInt8} {L : Nat} {ci : IndInv}
    (h : parseIndInv bs L = some ci) :
    parseInvClausesAux bs L ci.clauses.length 16 [] = some (ci.clauses, bs.length) := by
  have hrd {p p' : Nat} {v : UInt32} (hr : rd32LE bs p = some (v, p')) : p' = p + 4 := by
    unfold rd32LE at hr; split at hr <;> simp_all
  unfold parseIndInv at h
  rcases h4 : rd32List bs 4 0 #[] with _ | ⟨hdr, pos0⟩
  · simp [h4] at h
  simp only [h4] at h
  have hp0 : pos0 = 16 := by
    unfold rd32List at h4; rcases hr0 : rd32LE bs 0 with _ | ⟨_, p1⟩ <;> simp [hr0] at h4
    rcases hrd hr0 with rfl; unfold rd32List at h4
    rcases hr1 : rd32LE bs 4 with _ | ⟨_, p2⟩ <;> simp [hr1] at h4
    rcases hrd hr1 with rfl; unfold rd32List at h4
    rcases hr2 : rd32LE bs 8 with _ | ⟨_, p3⟩ <;> simp [hr2] at h4
    rcases hrd hr2 with rfl; unfold rd32List at h4
    rcases hr3 : rd32LE bs 12 with _ | ⟨_, p4⟩ <;> simp [hr3] at h4
    rcases hrd hr3 with rfl; unfold rd32List at h4; simp_all
  subst hp0
  split at h
  · rcases hc : parseInvClausesAux bs L (hdr.getD 3 0).toNat 16 [] with _ | ⟨cls, posEnd⟩
    · rw [hc] at h; cases h
    rw [hc] at h
    by_cases hEnd : posEnd = bs.length
    · have hBeq : (posEnd == bs.length) = true := beq_iff_eq.mpr hEnd
      simp only [hBeq, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hLen := parseInvClausesAux_length _ _ _ _ hc
      dsimp only; rw [hLen, ← hEnd]; exact hc
    · have hBeq : (posEnd == bs.length) = false := beq_false_of_ne hEnd
      simp only [hBeq, Bool.false_eq_true, ↓reduceIte] at h
      cases h
  · cases h

/-! ## 3. `ii_build` Post-Setup Emitter Sequence -/

private theorem ii_emit_all_finish {s : WcCtxState} {ix : IndInvCtxState} {g : Aiger19}
    {ci : IndInv} {workPtr workCap : BitVec 64} {workBs aigBs invBs val st : List UInt8}
    {pl : BitVec 64} {R : Mem 64 → Prop} {mF : Mem 64}
    (hParseG : parseAiger19 aigBs = some g) (hwf : g.Wf)
    (hParseCi : parseIndInv invBs g.base.L = some ci)
    (hWM : IiModelMatch s g) (hCM : IndInvCtxMatch ix g ci)
    (hPtrs : WcArenaPtrs s) (hTail : IndInvTailPtrs s ix)
    (hPad : iiPad64 workPtr ≤ workCap.toNat)
    (hWorkLen : workBs.length = workCap.toNat)
    (hWp : s.work_ptr = workPtr + BitVec.ofNat 64 (iiPad64 workPtr))
    (hWc : s.work_cap.toNat = workCap.toNat - iiPad64 workPtr)
    (hFitAll : workPtr.toNat + workCap.toNat < 2 ^ 64)
    (hVal : val.length = s.M.toNat + 1) (hSt : st.length = s.L.toNat)
    (hpl : pl.toNat = 20 + 8 * IndInv.nGates g ci + 8 * IndInv.nOut ci)
    (hmF : (wcCtxMem s.work_ptr s ⋆ iiModelMem s g ⋆ bytesMem s.val val ⋆
      bytesMem s.state st ⋆ iiPads s ⋆ indInvCtxMem (iiTail s) ix ⋆
      array (t := i32) (ix.gate0 - 20#64)
        (iiHdrWords ix.n_pi.toNat ix.n_gates.toNat ix.n_out.toNat) ⋆
      array (t := i32) ix.gate0 (iiPairsFlat (IndInv.gates g ci)) ⋆
      array (t := i32) ix.out0 (iiPairsFlat (IndInv.outs g ci)) ⋆
      region (ix.out0 + BitVec.ofNat 64 (8 * ix.n_out.toNat)) (iiRestBytes s ix) ⋆
      (bytesMem workPtr (workBs.take (iiPad64 workPtr)) ⋆
        bytesMem s.aig_ptr aigBs ⋆ bytesMem s.wit_ptr invBs ⋆ R)) mF) :
    ∃ (g : Aiger19) (ci : IndInv) (p : CecProb) (pre post : List UInt8),
      parseAiger19 aigBs = some g ∧
      parseIndInv invBs g.base.L = some ci ∧
      indInvProb g ci = some p ∧
      pl.toNat = (encodeCecProbOf p).length ∧
      ix.gate0 - 20#64 = workPtr + BitVec.ofNat 64 pre.length ∧
      pre.length + (encodeCecProbOf p).length + post.length = workCap.toNat ∧
      workPtr.toNat + workCap.toNat < 2 ^ 64 ∧
      (bytesMem s.aig_ptr aigBs ⋆ bytesMem s.wit_ptr invBs ⋆ bytesMem workPtr pre ⋆
        bytesMem (ix.gate0 - 20#64) (encodeCecProbOf p) ⋆
        bytesMem (ix.gate0 - 20#64 + pl) post ⋆ R) mF := by
  obtain ⟨p, hp⟩ : ∃ p, indInvProb g ci = some p := by
    unfold indInvProb; simp only [hCM.2.2.2.2.2.2, ↓reduceIte]; exact ⟨_, rfl⟩
  have hSFit : s.work_ptr.toNat + s.work_cap.toNat < 2 ^ 64 := by rw [hWp, hWc]; wnf_omega
  obtain ⟨pre1, post, hpp1, hplL, hSum1, hm1⟩ :=
    ii_final_collapse hwf hp hWM hCM hPtrs hTail hSFit hVal hSt hpl hmF
  have hTakeLen : (workBs.take (iiPad64 workPtr)).length = iiPad64 workPtr := by
    simp only [List.length_take, hWorkLen]; omega
  let preAll := workBs.take (iiPad64 workPtr) ++ pre1
  have hPreLen : preAll.length = iiPad64 workPtr + pre1.length := by
    simp only [preAll, List.length_append, hTakeLen]
  have hPreJoin : (bytesMem workPtr (workBs.take (iiPad64 workPtr)) ⋆ bytesMem s.work_ptr pre1) =
      bytesMem workPtr preAll := by
    rw [bytesMem_append, hTakeLen, hWp]
  have hppAll : ix.gate0 - 20#64 = workPtr + BitVec.ofNat 64 preAll.length := by
    rw [hpp1, hWp, ptr_add_ofNat_assoc, hPreLen]
  have hm2 : (bytesMem s.aig_ptr aigBs ⋆ bytesMem s.wit_ptr invBs ⋆
      (bytesMem workPtr (workBs.take (iiPad64 workPtr)) ⋆ bytesMem s.work_ptr pre1) ⋆
      bytesMem (ix.gate0 - 20#64) (encodeCecProbOf p) ⋆
      bytesMem (ix.gate0 - 20#64 + pl) post ⋆ R) mF := by
    framecalc using hm1
  rw [hPreJoin] at hm2
  exact ⟨g, ci, p, preAll, post, hParseG, hParseCi, hp, hplL, hppAll, by omega, hFitAll, hm2⟩

private theorem ii_gates_outs_rejoin {s3 : WcCtxState} {ix : IndInvCtxState} {g : Aiger19}
    {ci : IndInv} {curRes : List (UInt32 × UInt32) × UInt32 × Nat} {RF : Mem 64 → Prop}
    {m8 : Mem 64}
    (hwfG : g.Wf) (hGA3 : g.base.A = s3.A.toNat) (hGCons3 : g.cons.size = s3.C.toNat)
    (hIxProp : ix.prop.toNat = ci.prop)
    (hCurEq : curRes = IndInv.curInvAux g.base.I (IndInv.nPi g + 1 + g.base.A) 1 ci.clauses)
    (hGA1 : ix.gate0 + BitVec.ofNat 64 (4 * (2 * s3.A.toNat)) =
      iiGateAddr ix (IndInv.nPi g + 1 + g.base.A))
    (hGA2 : ix.gate0 + BitVec.ofNat 64 (4 * (2 * s3.A.toNat +
      2 * (ci.clauses.length + IndInv.totalLitsList ci.clauses))) =
      iiGateAddr ix curRes.2.2)
    (hGA3' : ix.gate0 + BitVec.ofNat 64 (4 * (2 * s3.A.toNat +
      2 * (ci.clauses.length + IndInv.totalLitsList ci.clauses) + 2 * (s3.C.toNat + 1))) =
      iiGateAddr ix (curRes.2.2 + g.cons.size + 1))
    (hm8 : (array (t := i32) ix.gate0 (iiPairsFlat g.base.ands.toList) ⋆
      array (t := i32) (iiGateAddr ix (IndInv.nPi g + 1 + g.base.A)) (iiPairsFlat curRes.1) ⋆
      array (t := i32) (iiGateAddr ix curRes.2.2)
        (iiPairsFlat (IndInv.consGates curRes.2.2 curRes.2.1 g.cons ++
          [IndInv.badGate curRes.2.2 curRes.2.1 g.cons (g.badLits.getD ix.prop.toNat 0)])) ⋆
      array (t := i32) (iiGateAddr ix (curRes.2.2 + g.cons.size + 1))
        (iiPairsFlat (IndInv.nxtInvAux g.base.latchNext (curRes.2.2 + g.cons.size + 1)
          (IndInv.consChainEnd curRes.2.2 curRes.2.1 g.cons.size) ci.clauses).1) ⋆
      array (t := i32) ix.out0
        (iiPairsFlat [(UInt32.ofNat (2 * (curRes.2.2 + g.cons.size)), 0)]) ⋆
      array (t := i32) (ix.out0 + 8#64)
        (iiPairsFlat (IndInv.nxtInvAux g.base.latchNext (curRes.2.2 + g.cons.size + 1)
          (IndInv.consChainEnd curRes.2.2 curRes.2.1 g.cons.size) ci.clauses).2) ⋆ RF) m8) :
    (array (t := i32) ix.gate0 (iiPairsFlat (IndInv.gates g ci)) ⋆
      array (t := i32) ix.out0 (iiPairsFlat (IndInv.outs g ci)) ⋆ RF) m8 := by
  subst hCurEq
  let cr := IndInv.curInvAux g.base.I (IndInv.nPi g + 1 + g.base.A) 1 ci.clauses
  have hCurM := IndInv.curInvAux_meta g.base.I ci.clauses (IndInv.nPi g + 1 + g.base.A) 1
  have hGatesJoin :
      (array (t := i32) ix.gate0 (iiPairsFlat g.base.ands.toList) ⋆
       array (t := i32) (iiGateAddr ix (IndInv.nPi g + 1 + g.base.A)) (iiPairsFlat cr.1) ⋆
       array (t := i32) (iiGateAddr ix cr.2.2)
         (iiPairsFlat (IndInv.consGates cr.2.2 cr.2.1 g.cons ++
           [IndInv.badGate cr.2.2 cr.2.1 g.cons (g.badLits.getD ci.prop 0)])) ⋆
       array (t := i32) (iiGateAddr ix (cr.2.2 + g.cons.size + 1))
         (iiPairsFlat (IndInv.nxtInvAux g.base.latchNext (cr.2.2 + g.cons.size + 1)
           (IndInv.consChainEnd cr.2.2 cr.2.1 g.cons.size) ci.clauses).1)) =
      array (t := i32) ix.gate0 (iiPairsFlat (IndInv.gates g ci)) := by
    rw [← hGA1, ← hGA2, ← hGA3',
      show 2 * s3.A.toNat = (iiPairsFlat g.base.ands.toList).length by
        rw [iiPairsFlat_length, Array.length_toList, hwfG.base_wf.ands_sz, hGA3],
      show 2 * (ci.clauses.length + IndInv.totalLitsList ci.clauses) =
        (iiPairsFlat cr.1).length by rw [iiPairsFlat_length, hCurM.1],
      show 2 * (s3.C.toNat + 1) = (iiPairsFlat (IndInv.consGates cr.2.2 cr.2.1 g.cons ++
        [IndInv.badGate cr.2.2 cr.2.1 g.cons (g.badLits.getD ci.prop 0)])).length by
        rw [iiPairsFlat_length, List.length_append, IndInv.consGates, List.length_map,
          List.length_range, List.length_singleton, hGCons3],
      array_i32_join4]
    congr 1; simp only [IndInv.gates, IndInv.miterParts, iiPairsFlat_append, List.append_assoc, cr]
  have hOutsJoin :
      (array (t := i32) ix.out0 (iiPairsFlat [(UInt32.ofNat (2 * (cr.2.2 + g.cons.size)), 0)]) ⋆
       array (t := i32) (ix.out0 + 8#64)
         (iiPairsFlat (IndInv.nxtInvAux g.base.latchNext (cr.2.2 + g.cons.size + 1)
           (IndInv.consChainEnd cr.2.2 cr.2.1 g.cons.size) ci.clauses).2)) =
      array (t := i32) ix.out0 (iiPairsFlat (IndInv.outs g ci)) := by
    rw [array_i32_join (p := ix.out0 + 8#64) rfl, ← iiPairsFlat_append]; rfl
  rw [hIxProp] at hm8
  dsimp only [cr] at hGatesJoin hOutsJoin
  rw [← hGatesJoin, ← hOutsJoin]
  framecalc using hm8

private theorem ii_setup_ctx_match {s3 : WcCtxState} {ix : IndInvCtxState}
    {g : Aiger19} {ci : IndInv}
    (hGI3 : g.base.I = s3.I.toNat) (hGL3 : g.base.L = s3.L.toNat)
    (hGA3 : g.base.A = s3.A.toNat) (hGBad3 : g.badLits.size = s3.n_bad.toNat)
    (hGCons3 : g.cons.size = s3.C.toNat)
    (hCiProp : ci.prop < s3.n_bad.toNat)
    (hCiSat : ci.clauses.all (clauseSatInit g.base.latchReset) = true)
    (hIxProp : ix.prop.toNat = ci.prop) (hIxNcl : ix.n_clauses.toNat = ci.clauses.length)
    (hIxNlit : ix.n_lits.toNat = ci.totalLits)
    (hIxNpi : ix.n_pi.toNat = s3.I.toNat + s3.L.toNat)
    (hIxNg : ix.n_gates.toNat = s3.A.toNat + s3.C.toNat + 1 + ci.clauses.length + 2 * ci.totalLits)
    (hIxNo : ix.n_out.toNat = 1 + ci.clauses.length)
    (hNoMax : ix.n_out.toNat ≤ cecMaxOut)
    (hNodesMax : ix.n_pi.toNat + 1 + ix.n_gates.toNat < cecMaxNodes) :
    IndInvCtxMatch ix g ci := by
  have hOkCi : IndInv.ok g ci = true := by
    rw [IndInv.ok_iff]
    refine ⟨by rw [hGBad3]; exact hCiProp,
      by unfold IndInv.nOut; rw [← hIxNo]; exact hNoMax,
      by unfold IndInv.nPi IndInv.nGates
         rw [hGI3, hGL3, hGA3, hGCons3, ← hIxNpi, ← hIxNg]; exact hNodesMax,
      hCiSat⟩
  exact ⟨hIxProp, hIxNcl, hIxNlit,
    by unfold IndInv.nPi; rw [hGI3, hGL3]; exact hIxNpi,
    by unfold IndInv.nGates; rw [hGA3, hGCons3]; exact hIxNg,
    hIxNo, hOkCi⟩

private theorem ii_build_emit_3calls (Γ : Env)
    (hCurInv : Γ.Has "ii_emit_cur_inv" iiEmitCurInvSpec)
    (hConsBad : Γ.Has "ii_emit_cons_bad" iiEmitConsBadSpec)
    (hNxtInv : Γ.Has "ii_emit_nxt_inv" iiEmitNxtInvSpec)
    {s3 : WcCtxState} {ix : IndInvCtxState} {g : Aiger19} {ci : IndInv}
    {ctxAddr : BitVec 64} {nd0 : BitVec 32} {invBs : List UInt8}
    {g2 g3 g4 o0 o1 : List (BitVec 32)} {RRest : Mem 64 → Prop} {m5 : Mem 64}
    {Q : Post [.bool, i64, i64]} {X : XPost} {k : Expr Val Cont [.bool, i64, i64]}
    (hwfG : g.Wf) (hWM : IiModelMatch s3 g) (hCM : IndInvCtxMatch ix g ci)
    (hInvLen : invBs.length = s3.wit_len.toNat)
    (hInvFit : s3.wit_ptr.toNat + invBs.length < 2 ^ 64)
    (hClAux : parseInvClausesAux invBs s3.L.toNat ix.n_clauses.toNat 16 [] =
      some (ci.clauses, invBs.length))
    (hNd0 : nd0.toNat = IndInv.nPi g + 1 + g.base.A)
    (hCiProp : ci.prop < s3.n_bad.toNat)
    (hNoMax : ix.n_out.toNat ≤ cecMaxOut)
    (hNodesMax : ix.n_pi.toNat + 1 + ix.n_gates.toNat < cecMaxNodes)
    (hg2L : g2.length = 2 * (ci.clauses.length + IndInv.totalLitsList ci.clauses))
    (hg3L : g3.length = 2 * (s3.C.toNat + 1))
    (hg4L : g4.length = 2 * IndInv.totalLitsList ci.clauses)
    (ho0L : o0.length = 2) (ho1L : o1.length = 2 * ci.clauses.length)
    (hGA1 : ix.gate0 + BitVec.ofNat 64 (4 * (2 * s3.A.toNat)) =
      iiGateAddr ix (IndInv.nPi g + 1 + g.base.A))
    (hGA2 : ix.gate0 + BitVec.ofNat 64 (4 * (2 * s3.A.toNat +
      2 * (ci.clauses.length + IndInv.totalLitsList ci.clauses))) =
      iiGateAddr ix (IndInv.curInvAux g.base.I (IndInv.nPi g + 1 + g.base.A) 1 ci.clauses).2.2)
    (hGA3' : ix.gate0 + BitVec.ofNat 64 (4 * (2 * s3.A.toNat +
      2 * (ci.clauses.length + IndInv.totalLitsList ci.clauses) + 2 * (s3.C.toNat + 1))) =
      iiGateAddr ix
        ((IndInv.curInvAux g.base.I (IndInv.nPi g + 1 + g.base.A) 1 ci.clauses).2.2 +
          g.cons.size + 1))
    (hm5 : (wcCtxMem ctxAddr s3 ⋆ indInvCtxMem (iiTail s3) ix ⋆
      array (t := i32) s3.ands (wcAndsFlat g.base.ands) ⋆
      array (t := i32) ix.gate0 (iiPairsFlat g.base.ands.toList) ⋆
      (bytesMem s3.wit_ptr invBs ⋆ bytesMem s3.lrst (wcRstBytes g.base.latchReset) ⋆
       array (t := i32) s3.lnxt (wcU32List g.base.latchNext) ⋆
       array (t := i32) s3.bad (wcU32List g.badLits) ⋆
       array (t := i32) s3.cons (wcU32List g.cons) ⋆
       array (t := i32) (iiGateAddr ix (IndInv.nPi g + 1 + g.base.A)) g2 ⋆
       array (t := i32)
         (iiGateAddr ix (IndInv.curInvAux g.base.I (IndInv.nPi g + 1 + g.base.A) 1 ci.clauses).2.2)
         g3 ⋆
       array (t := i32)
         (iiGateAddr ix
           ((IndInv.curInvAux g.base.I (IndInv.nPi g + 1 + g.base.A) 1 ci.clauses).2.2 +
             g.cons.size + 1)) g4 ⋆
       array (t := i32) ix.out0 o0 ⋆ array (t := i32) (ix.out0 + 8#64) o1 ⋆ RRest)) m5)
    (hk : ∀ m8,
      (array (t := i32) ix.gate0 (iiPairsFlat (IndInv.gates g ci)) ⋆
       array (t := i32) ix.out0 (iiPairsFlat (IndInv.outs g ci)) ⋆
       (wcCtxMem ctxAddr s3 ⋆ indInvCtxMem (iiTail s3) ix ⋆
        bytesMem s3.wit_ptr invBs ⋆ iiModelMem s3 g ⋆ RRest)) m8 →
      wp Γ Q X k m8) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i32]) (bs := [i32, i32]) "ii_emit_cur_inv"
          (Arg.var ctxAddr, Arg.var (iiTail s3), Arg.var nd0, ()) fun p =>
        Expr.call (as := [i64, i64, i32, i32]) (bs := [i32, i32]) "ii_emit_cons_bad"
          (Arg.var ctxAddr, Arg.var (iiTail s3), Arg.var p.1, Arg.var p.2.1, ()) fun p =>
        Expr.call (as := [i64, i64, i32, i32]) (bs := []) "ii_emit_nxt_inv"
          (Arg.var ctxAddr, Arg.var (iiTail s3), Arg.var p.1, Arg.var p.2.1, ()) fun _ => k)
      m5 := by
  obtain ⟨hGI3, hGL3, hGA3, _, hGBad3, hGCons3, _⟩ := hWM
  obtain ⟨hIxProp, hIxNcl, hIxNlit, hIxNpi, hIxNg, hIxNo, _⟩ := hCM
  let curRes := IndInv.curInvAux g.base.I (IndInv.nPi g + 1 + g.base.A) 1 ci.clauses
  have hCurM := IndInv.curInvAux_meta g.base.I ci.clauses (IndInv.nPi g + 1 + g.base.A) 1
  have hMaxN : cecMaxNodes = 0x04000000 := rfl
  let RFixed : Mem 64 → Prop :=
    bytesMem s3.lrst (wcRstBytes g.base.latchReset) ⋆
    array (t := i32) s3.ands (wcAndsFlat g.base.ands) ⋆ RRest
  apply wp_call_of_spec; apply hCurInv
  dsimp only [vals, Arg.val]
  refine ⟨s3, ix, invBs, ci.clauses, g2,
    array (t := i32) ix.gate0 (iiPairsFlat g.base.ands.toList) ⋆
    array (t := i32) s3.lnxt (wcU32List g.base.latchNext) ⋆
    array (t := i32) s3.bad (wcU32List g.badLits) ⋆
    array (t := i32) s3.cons (wcU32List g.cons) ⋆
    array (t := i32) (iiGateAddr ix curRes.2.2) g3 ⋆
    array (t := i32) (iiGateAddr ix (curRes.2.2 + g.cons.size + 1)) g4 ⋆
    array (t := i32) ix.out0 o0 ⋆ array (t := i32) (ix.out0 + 8#64) o1 ⋆ RFixed,
    hInvLen, hInvFit, hClAux, by rw [hNd0, hIxNpi]; omega,
    by unfold IndInv.nPi at hIxNpi; omega,
    by rw [hNd0]; unfold IndInv.nPi IndInv.nGates IndInv.totalLits at *; omega,
    hg2L, by rw [hNd0]; dsimp only [RFixed]; framecalc using hm5, ?_⟩
  intro m6 hm6
  rw [hNd0, ← hGI3] at hm6 ⊢
  have hCurNd32 : (BitVec.ofNat 32 curRes.2.2).toNat = curRes.2.2 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
      rw [hCurM.2]; unfold IndInv.nPi IndInv.nGates IndInv.totalLits at *; omega)]
  apply wp_call_of_spec; apply hConsBad
  dsimp only [vals, Arg.val]
  refine ⟨s3, ix, g.cons, g.badLits, g3, o0,
    bytesMem s3.wit_ptr invBs ⋆
    array (t := i32) ix.gate0 (iiPairsFlat g.base.ands.toList) ⋆
    array (t := i32) (iiGateAddr ix (IndInv.nPi g + 1 + g.base.A)) (iiPairsFlat curRes.1) ⋆
    array (t := i32) s3.lnxt (wcU32List g.base.latchNext) ⋆
    array (t := i32) (iiGateAddr ix (curRes.2.2 + g.cons.size + 1)) g4 ⋆
    array (t := i32) (ix.out0 + 8#64) o1 ⋆ RFixed,
    hGCons3, by rw [hGBad3, hIxProp]; exact hCiProp,
    by rw [hCurNd32, hCurM.2, hIxNpi]; omega,
    by rw [hCurNd32, hCurM.2]; unfold IndInv.nPi IndInv.nGates IndInv.totalLits at *; omega,
    hg3L, ho0L, by rw [hCurNd32]; framecalc using hm6, ?_⟩
  intro m7 hm7
  rw [hCurNd32, ← hGCons3] at hm7 ⊢
  have hConsNd32 : (BitVec.ofNat 32 (curRes.2.2 + g.cons.size + 1)).toNat =
      curRes.2.2 + g.cons.size + 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
      rw [hCurM.2]; unfold IndInv.nPi IndInv.nGates IndInv.totalLits at *; omega)]
  apply wp_call_of_spec; apply hNxtInv
  dsimp only [vals, Arg.val]
  refine ⟨s3, ix, invBs, g.base.latchNext, ci.clauses, g4, o1,
    array (t := i32) ix.gate0 (iiPairsFlat g.base.ands.toList) ⋆
    array (t := i32) (iiGateAddr ix (IndInv.nPi g + 1 + g.base.A)) (iiPairsFlat curRes.1) ⋆
    array (t := i32) (iiGateAddr ix curRes.2.2)
      (iiPairsFlat (IndInv.consGates curRes.2.2 curRes.2.1 g.cons ++
        [IndInv.badGate curRes.2.2 curRes.2.1 g.cons (g.badLits.getD ix.prop.toNat 0)])) ⋆
    array (t := i32) ix.out0 (iiPairsFlat [(UInt32.ofNat (2 * (curRes.2.2 + g.cons.size)), 0)]) ⋆
    array (t := i32) s3.bad (wcU32List g.badLits) ⋆
    array (t := i32) s3.cons (wcU32List g.cons) ⋆ RFixed,
    hInvLen, hInvFit, by rw [hwfG.base_wf.latchNext_sz, hGL3], hClAux,
    by rw [hConsNd32, hCurM.2, hIxNpi]; omega,
    by rw [hConsNd32, hCurM.2]; unfold IndInv.nPi IndInv.nGates IndInv.totalLits at *; omega,
    by unfold IndInv.nOut at hIxNo; unfold cecMaxOut at hNoMax; omega, hg4L, ho1L,
    by rw [hConsNd32]; framecalc using hm7, ?_⟩
  intro m8 hm8
  have hE1 : ({ toBitVec := (IndInv.curInvAux g.base.I (IndInv.nPi g + 1 + g.base.A) 1
      ci.clauses).2.1.toBitVec } : UInt32) = curRes.2.1 := rfl
  have hE2 : ({ toBitVec := (IndInv.consChainEnd curRes.2.2 curRes.2.1
      g.cons.size).toBitVec } : UInt32) =
      IndInv.consChainEnd curRes.2.2 curRes.2.1 g.cons.size := rfl
  rw [hConsNd32, hE1, hE2] at hm8
  exact hk m8 (ii_gates_outs_rejoin hwfG hGA3 hGCons3 hIxProp (curRes := curRes) rfl
    hGA1 hGA2 hGA3'
    (RF := wcCtxMem ctxAddr s3 ⋆ indInvCtxMem (iiTail s3) ix ⋆
      bytesMem s3.wit_ptr invBs ⋆ iiModelMem s3 g ⋆ RRest)
    (m8 := m8) (by unfold iiModelMem; dsimp only [RFixed] at hm8; framecalc using hm8))

/-! ## 4. `ii_build_wp` -/

/-- FrameCalc V2 WP soundness for `ii_build`. -/
public theorem ii_build_wp (Γ : Env)
    (hInit : Γ.Has "ii_init" iiInitSpec)
    (hHdr : Γ.Has "wc_parse_hdr" wcParseHdrSpec)
    (hLayout : Γ.Has "wc_layout" wcLayoutSpec)
    (hLoad : Γ.Has "wc_load_aiger" wcLoadAigerSpec)
    (hSetup : Γ.Has "ii_setup" iiSetupSpec)
    (hCopy : Γ.Has "ii_copy_ands" iiCopyAndsSpec)
    (hCurInv : Γ.Has "ii_emit_cur_inv" iiEmitCurInvSpec)
    (hConsBad : Γ.Has "ii_emit_cons_bad" iiEmitConsBadSpec)
    (hNxtInv : Γ.Has "ii_emit_nxt_inv" iiEmitNxtInvSpec) :
    ∀ xs m Q X, iiBuildSpec xs m Q X → Func.wp Γ ii_build_body xs m Q X := by
  rintro ⟨aigPtr, aigLen, invPtr, invLen, workPtr, workCap, ⟨⟩⟩ m Q X
    ⟨aigBs, invBs, workBs, R, hAigLen, hInvLen, hWorkLen, hm, hQ⟩
  let QRej : Mem 64 → Prop := fun m' =>
    ∃ workBs' : List UInt8, workBs'.length = workCap.toNat ∧
      (bytesMem aigPtr aigBs ⋆ bytesMem invPtr invBs ⋆ bytesMem workPtr workBs' ⋆ R) m'
  have hFinishRej : ∀ m', QRej m' → Q (false, 0#64, 0#64, ()) m' := fun m' hRej =>
    hQ false 0#64 0#64 m' (fun _ => hRej) (fun h => by cases h)
  have hJoinPad : ∀ {pad : Nat} {w : BitVec 64} {tail : List UInt8} {m' : Mem 64},
      pad ≤ workCap.toNat → w = workPtr + BitVec.ofNat 64 pad →
      tail.length = workCap.toNat - pad →
      (bytesMem workPtr (workBs.take pad) ⋆ bytesMem w tail ⋆
        bytesMem aigPtr aigBs ⋆ bytesMem invPtr invBs ⋆ R) m' →
      QRej m' := by
    intro pad w tail m' hPadLe hW hTailLen hm'
    have hTakeL : (workBs.take pad).length = pad := by simp [List.length_take, hWorkLen]; omega
    have hW' : w = workPtr + BitVec.ofNat 64 (workBs.take pad).length := by rw [hTakeL]; exact hW
    refine ⟨workBs.take pad ++ tail, by simp [hTakeL, hTailLen]; omega, ?_⟩
    have hm1 : ((bytesMem workPtr (workBs.take pad) ⋆ bytesMem w tail) ⋆
        (bytesMem aigPtr aigBs ⋆ bytesMem invPtr invBs ⋆ R)) m' := by framecalc using hm'
    rw [hW', ← bytesMem_append] at hm1
    framecalc using hm1
  sym =>
    fsteps_nogrp
    fcall hInit
    rename_i ctxAddr m0 hInit0 hInitNz
    fsteps_nogrp
    · ftactic =>
        obtain ⟨workBs', hLen, hm0'⟩ := hInit0 ‹ctxAddr = 0#64›
        exact hFinishRej m0 ⟨workBs', hLen, by framecalc using hm0'⟩
    · ftactic =>
        obtain ⟨hPadCap, hCtxEq, _, hAigFit, hInvFit, hWorkFit,
          s0, hs0Ap, hs0Al, _, hs0Wp, hs0Wl, _, hs0Work, hs0Cap, hm0⟩ :=
          hInitNz ‹ctxAddr ≠ 0#64›
        let pad := iiPad64 workPtr
        have hPadLe : pad ≤ workCap.toNat := by omega
        have hWcapN : s0.work_cap.toNat = workCap.toNat - pad := by rw [hs0Cap]; wnf_omega
        have hSFit0 : s0.work_ptr.toNat + s0.work_cap.toNat < 2 ^ 64 := by
          rw [hs0Work, hCtxEq, hWcapN]; wnf_omega
        let RPre : Mem 64 → Prop :=
          bytesMem workPtr (workBs.take pad) ⋆ bytesMem invPtr invBs ⋆ R
        have hRejCtx : ∀ {s : WcCtxState} {m' : Mem 64},
            (wcCtxMem s.work_ptr s ⋆
              region (s.work_ptr + BitVec.ofNat 64 wcCtxBytesNat)
                (s.work_cap.toNat - wcCtxBytesNat) ⋆
              (bytesMem aigPtr aigBs ⋆ RPre)) m' →
            s.work_ptr = ctxAddr → s.work_cap.toNat = workCap.toNat - pad →
            Q (false, 0#64, 0#64, ()) m' := by
          intro s m' hm' hsW hsC
          obtain ⟨tail', hTailL, hmW'⟩ := wcCtx_region_to_bytesMem (by omega) hm'
          rw [hsC] at hTailL; rw [hsW] at hmW'; dsimp only [RPre] at hmW'
          exact hFinishRej m' (hJoinPad hPadLe hCtxEq hTailL (by framecalc using hmW'))
        have hRejArena : ∀ {s : WcCtxState} {lnxt : List (BitVec 32)} {lrst : List UInt8}
            {bad cons ands : List (BitVec 32)} {val st : List UInt8} {m' : Mem 64},
            (wcArenaMem s lnxt lrst bad cons ands val st ⋆ (bytesMem aigPtr aigBs ⋆ RPre)) m' →
            s.work_ptr = ctxAddr → s.work_cap.toNat = workCap.toNat - pad →
            WcArenaPtrs s →
            lnxt.length = s.L.toNat → lrst.length = s.L.toNat →
            bad.length = s.n_bad.toNat → cons.length = s.C.toNat →
            ands.length = 2 * s.A.toNat → val.length = s.M.toNat + 1 →
            st.length = s.L.toNat →
            Q (false, 0#64, 0#64, ()) m' := by
          intro s _ _ _ _ _ _ _ m' hm' hsW hsC hP h1 h2 h3 h4 h5 h6 h7
          obtain ⟨tail', hTailL, hmW'⟩ := wcArenaMem_to_bytesMem hP h1 h2 h3 h4 h5 h6 h7 hm'
          rw [hsC] at hTailL; rw [hsW] at hmW'; dsimp only [RPre] at hmW'
          exact hFinishRej m' (hJoinPad hPadLe hCtxEq hTailL (by framecalc using hmW'))
        have hm0' : (wcCtxMem ctxAddr s0 ⋆ bytesMem s0.aig_ptr aigBs ⋆
            (region (s0.work_ptr + BitVec.ofNat 64 wcCtxBytesNat)
              (s0.work_cap.toNat - wcCtxBytesNat) ⋆ RPre)) m0 := by
          rw [hs0Ap, hs0Work, hWcapN]; dsimp only [RPre]; framecalc using hm0
        clear hm0
        apply wp_call_of_spec; apply hHdr
        dsimp only [vals, Arg.val]
        refine ⟨s0, aigBs, region (s0.work_ptr + BitVec.ofNat 64 wcCtxBytesNat)
          (s0.work_cap.toNat - wcCtxBytesNat) ⋆ RPre,
          by rw [hs0Al, hAigLen], by rw [hs0Ap, hs0Al]; exact hAigFit, hm0', ?_⟩
        intro okH s1 m1 hHT hHF hm1
        cases okH
        · sym =>
            fsteps_nogrp
            ftactic =>
              rw [hHF rfl] at hm1
              exact hRejCtx (by rw [hs0Ap, hs0Work] at hm1; framecalc using hm1) hs0Work hWcapN
        · obtain ⟨hdr, p1, hHdrP, hs1Eq, hMatch, hs1Pos⟩ := hHT rfl
          have hs1W : s1.work_ptr = ctxAddr := by rw [hs1Eq]; exact hs0Work
          have hs1C : s1.work_cap = s0.work_cap := by rw [hs1Eq]
          have hS1MBd : s1.M.toNat ≤ wcAigerMaxMNat :=
            hMatch.1.symm ▸ hMatch.2.2.2.2.2.2.2.2.2.2.1
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec; apply hLayout
              dsimp only [vals, Arg.val]
              refine ⟨s1, bytesMem aigPtr aigBs ⋆ RPre, hs1W.symm,
                by rw [hs1C, hWcapN]; omega, by rw [hs1W, hs1C, ← hs0Work]; exact hSFit0, hS1MBd,
                by rw [hs0Work, hs0Ap] at hm1; rw [hs1W, hs1C]; framecalc using hm1, ?_⟩
              intro okL m2 hLT hLF
              cases okL
              · sym =>
                  fsteps_nogrp
                  ftactic =>
                    exact hRejCtx (hLF rfl) hs1W (by rw [hs1C, hWcapN])
              · obtain ⟨s2, ln0, lr0, bd0, cn0, an0, vl0, st0, hPres, hPtrs2,
                  hLn0, hLr0, hBd0, hCn0, hAn0, hVl0, hSt0, hm2⟩ := hLT rfl
                rcases hPres with ⟨hpAp, hpAl, hpPos, hpWp, hpWl, _, hpWork, hpCap,
                  hpM, hpI, hpL, hpO, hpA, hpB, hpC, hpJ, hpF, hpNb⟩
                have hs2W : s2.work_ptr = ctxAddr := hpWork.trans hs1W
                have hs2C : s2.work_cap.toNat = workCap.toNat - pad := by
                  rw [hpCap, hs1C, hWcapN]
                have hs2Ap : s2.aig_ptr = aigPtr := by rw [hpAp, hs1Eq, hs0Ap]
                have hs2Al : s2.aig_len = aigLen := by rw [hpAl, hs1Eq, hs0Al]
                have hs2Wp : s2.wit_ptr = invPtr := by rw [hpWp, hs1Eq, hs0Wp]
                have hs2Wl : s2.wit_len = invLen := by rw [hpWl, hs1Eq, hs0Wl]
                have hVl2 : vl0.length = s2.M.toNat + 1 := hpM ▸ hVl0
                have hSt2 : st0.length = s2.L.toNat := hpL ▸ hSt0
                have hMatch2 : WcHdrMatch s2 hdr := by
                  rcases hMatch with ⟨mM, mI, mL, mO, mA, mB, mC, mJ, mF, mNb, mBd, mSum⟩
                  exact ⟨hpM.symm ▸ mM, hpI.symm ▸ mI, hpL.symm ▸ mL, hpO.symm ▸ mO,
                    hpA.symm ▸ mA, hpB.symm ▸ mB, hpC.symm ▸ mC, hpJ.symm ▸ mJ, hpF.symm ▸ mF,
                    hpNb.symm ▸ mNb, mBd, mSum⟩
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    apply wp_call_of_spec; apply hLoad
                    dsimp only [vals, Arg.val]
                    refine ⟨s2, hdr, aigBs, ln0, lr0, bd0, cn0, an0, vl0, st0, RPre,
                      hs2W.symm, by rw [hs2Al, hAigLen], by rw [hs2Ap, hs2Al]; exact hAigFit,
                      by rw [hpPos, hs1Pos]; exact hHdrP, hMatch2,
                      hpL ▸ hLn0, hpL ▸ hLr0, hpNb ▸ hBd0, hpC ▸ hCn0, hpA ▸ hAn0, hVl2, hSt2,
                      by rw [hs2Ap]; framecalc using hm2, ?_⟩
                    intro okA s3 ln1 lr1 bd1 cn1 an1 m3 hLn1 hLr1 hBd1 hCn1 hAn1
                      ⟨pA, hs3Eq⟩ hAT hm3
                    rw [hs2Ap] at hm3
                    cases okA
                    · sym =>
                        fsteps_nogrp
                        ftactic =>
                          exact hRejArena (s := s3) (by framecalc using hm3)
                            (by rw [hs3Eq]; exact hs2W) (by rw [hs3Eq]; exact hs2C)
                            (by rw [hs3Eq]; exact hPtrs2)
                            (by rw [hs3Eq]; exact hLn1) (by rw [hs3Eq]; exact hLr1)
                            (by rw [hs3Eq]; exact hBd1) (by rw [hs3Eq]; exact hCn1)
                            (by rw [hs3Eq]; exact hAn1) (by rw [hs3Eq]; exact hVl2)
                            (by rw [hs3Eq]; exact hSt2)
                    · obtain ⟨g, hParseG, hGI, hGL, _, hGA, hGM, hGBad, hGCons,
                        hLn1Eq, hLr1Eq, hBd1Eq, hCn1Eq, hAn1Eq⟩ := hAT rfl
                      have hwfG : g.Wf := parseAiger19_wf hParseG
                      have hs3W : s3.work_ptr = ctxAddr := hs3Eq ▸ hs2W
                      have hs3C : s3.work_cap.toNat = workCap.toNat - pad := hs3Eq ▸ hs2C
                      have hs3Ap : s3.aig_ptr = aigPtr := hs3Eq ▸ hs2Ap
                      have hs3Wp : s3.wit_ptr = invPtr := hs3Eq ▸ hs2Wp
                      have hs3Wl : s3.wit_len = invLen := hs3Eq ▸ hs2Wl
                      have hPtrs3 : WcArenaPtrs s3 := hs3Eq ▸ hPtrs2
                      have hGI3 : g.base.I = s3.I.toNat := hs3Eq ▸ hGI
                      have hGL3 : g.base.L = s3.L.toNat := hs3Eq ▸ hGL
                      have hGA3 : g.base.A = s3.A.toNat := hs3Eq ▸ hGA
                      have hGM3 : g.base.M = s3.M.toNat := hs3Eq ▸ hGM
                      have hGBad3 : g.badLits.size = s3.n_bad.toNat := hs3Eq ▸ hGBad
                      have hGCons3 : g.cons.size = s3.C.toNat := hs3Eq ▸ hGCons
                      have hVl3 : vl0.length = s3.M.toNat + 1 := hs3Eq ▸ hVl2
                      have hSt3 : st0.length = s3.L.toNat := hs3Eq ▸ hSt2
                      have hMBd3 : s3.M.toNat ≤ wcAigerMaxMNat :=
                        hs3Eq ▸ hMatch2.1.symm ▸ hMatch2.2.2.2.2.2.2.2.2.2.2.1
                      have hMSum3 : s3.M.toNat = s3.I.toNat + s3.L.toNat + s3.A.toNat := by
                        rw [hs3Eq]; dsimp only
                        rcases hMatch2 with ⟨mM, mI, mL, _, mA, _, _, _, _, _, _, mSum⟩; omega
                      have hWFit3 : s3.work_ptr.toNat + s3.work_cap.toNat < 2 ^ 64 := by
                        rw [hs3W, hs3C, hCtxEq]; wnf_omega
                      have hm3u := ii_arena_unpack
                        (by framecalc using hm3 :
                          (wcArenaMem s3 ln1 lr1 bd1 cn1 an1 vl0 st0 ⋆
                            (bytesMem aigPtr aigBs ⋆ RPre)) m3)
                      rw [hLn1Eq, hLr1Eq, hBd1Eq, hCn1Eq, hAn1Eq, hs3W] at hm3u
                      let RArena : Mem 64 → Prop :=
                        array (t := i32) s3.lnxt (wcU32List g.base.latchNext) ⋆
                        array (t := i32) s3.bad (wcU32List g.badLits) ⋆
                        array (t := i32) s3.cons (wcU32List g.cons) ⋆
                        array (t := i32) s3.ands (wcAndsFlat g.base.ands) ⋆
                        bytesMem s3.val vl0 ⋆ bytesMem s3.state st0 ⋆ iiPads s3 ⋆
                        bytesMem workPtr (workBs.take pad) ⋆ bytesMem aigPtr aigBs ⋆ R
                      have hm3b : (wcCtxMem ctxAddr s3 ⋆ bytesMem s3.wit_ptr invBs ⋆
                          bytesMem s3.lrst (wcRstBytes g.base.latchReset) ⋆
                          region (iiTail s3) (s3.work_cap.toNat - wcNeedBytes s3) ⋆
                          RArena) m3 := by
                        rw [hs3Wp]; dsimp only [RArena, RPre] at hm3u ⊢; framecalc using hm3u
                      clear hm3u hm3
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          apply wp_call_of_spec; apply hSetup
                          dsimp only [vals, Arg.val]
                          refine ⟨s3, invBs, g.base.latchReset, RArena, hs3W.symm,
                            hPtrs3, hWFit3, hMBd3, hMSum3,
                            by rw [hs3Wl, hInvLen], by rw [hs3Wp, hInvLen]; exact hInvFit,
                            by rw [hwfG.base_wf.latchReset_sz, hGL3], hm3b, ?_⟩
                          intro ixAddr m4 hSF hST
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hm4 := hSF ‹ixAddr = 0#64›
                                dsimp only [RArena] at hm4
                                rw [← hs3W, hs3Wp] at hm4
                                exact hRejArena (s := s3)
                                  (by unfold wcArenaMem; unfold iiPads iiTail at hm4
                                      dsimp only [RPre]; framecalc using hm4)
                                  hs3W hs3C hPtrs3
                                  (by rw [wcU32List_length, hwfG.base_wf.latchNext_sz, hGL3])
                                  (by rw [wcRstBytes_length, hwfG.base_wf.latchReset_sz, hGL3])
                                  (by rw [wcU32List_length, hGBad3])
                                  (by rw [wcU32List_length, hGCons3])
                                  (by rw [wcAndsFlat_length, hwfG.base_wf.ands_sz, hGA3])
                                  hVl3 hSt3
                            · ftactic =>
                                obtain ⟨hIxEq, ci, ix, gJ, oJ, hParseCi, hCiProp, hCiSat,
                                  hIxProp, hIxNcl, hIxNlit, hIxNpi, hIxNg, hIxNo,
                                  hNoMax, hNodesMax, hTail, hGJL, hOJL, hm4⟩ :=
                                  hST ‹ixAddr ≠ 0#64›
                                subst hIxEq
                                have hParseCiG : parseIndInv invBs g.base.L = some ci :=
                                  hGL3 ▸ hParseCi
                                have hWM : IiModelMatch s3 g :=
                                  ⟨hGI3, hGL3, hGA3, hGM3, hGBad3, hGCons3, hMBd3⟩
                                have hCM : IndInvCtxMatch ix g ci := ii_setup_ctx_match
                                  hGI3 hGL3 hGA3 hGBad3 hGCons3 hCiProp hCiSat hIxProp hIxNcl
                                  hIxNlit hIxNpi hIxNg hIxNo hNoMax hNodesMax
                                have hClAux : parseInvClausesAux invBs s3.L.toNat
                                    ix.n_clauses.toNat 16 [] =
                                    some (ci.clauses, invBs.length) :=
                                  hIxNcl ▸ parseIndInv_clauses_aux hParseCi
                                have hN1 : 2 * s3.A.toNat + 2 * (ci.clauses.length +
                                    IndInv.totalLitsList ci.clauses) + 2 * (s3.C.toNat + 1) ≤
                                    gJ.length := by
                                  rw [hGJL, hIxNg]; unfold IndInv.totalLits; omega
                                obtain ⟨g1, g2, g3, g4, hg1L, hg2L, hg3L, hg4L, hSplitG⟩ :=
                                  array_i32_split4 (a := ix.gate0) hN1
                                have hO2 : 2 ≤ oJ.length := by rw [hOJL, hIxNo]; omega
                                rw [hSplitG, array_i32_split ix.out0 oJ hO2] at hm4
                                have hMaxN : cecMaxNodes = 0x04000000 := rfl
                                have hNd0Val : (ix.n_pi + 1 + s3.A).toNat =
                                    IndInv.nPi g + 1 + g.base.A := by
                                  unfold IndInv.nPi at *; wnf_omega
                                have hGA1 : ix.gate0 + BitVec.ofNat 64 (4 * (2 * s3.A.toNat)) =
                                    iiGateAddr ix (IndInv.nPi g + 1 + g.base.A) := by
                                  unfold iiGateAddr; rw [hCM.2.2.2.1, hGA3]; congr 2; omega
                                let curRes := IndInv.curInvAux g.base.I
                                  (IndInv.nPi g + 1 + g.base.A) 1 ci.clauses
                                have hCurM := IndInv.curInvAux_meta g.base.I ci.clauses
                                  (IndInv.nPi g + 1 + g.base.A) 1
                                have hGA2 : ix.gate0 + BitVec.ofNat 64 (4 * (2 * s3.A.toNat +
                                    2 * (ci.clauses.length +
                                      IndInv.totalLitsList ci.clauses))) =
                                    iiGateAddr ix curRes.2.2 := by
                                  unfold iiGateAddr; rw [hCurM.2, hCM.2.2.2.1, hGA3]; congr 2; omega
                                have hGA3' : ix.gate0 + BitVec.ofNat 64 (4 * (2 * s3.A.toNat +
                                    2 * (ci.clauses.length +
                                      IndInv.totalLitsList ci.clauses) +
                                    2 * (s3.C.toNat + 1))) =
                                    iiGateAddr ix (curRes.2.2 + g.cons.size + 1) := by
                                  unfold iiGateAddr; rw [hCurM.2, hCM.2.2.2.1, hGA3, hGCons3]
                                  congr 2; omega
                                rw [hGA1, hGA2, hGA3',
                                  show BitVec.ofNat 64 (4 * 2) = 8#64 from rfl] at hm4
                                dsimp only [RArena] at hm4
                                let RRest : Mem 64 → Prop :=
                                  array (t := i32) (ix.gate0 - 20#64)
                                    (iiHdrWords ix.n_pi.toNat ix.n_gates.toNat ix.n_out.toNat) ⋆
                                  region (ix.out0 + BitVec.ofNat 64 (8 * ix.n_out.toNat))
                                    (iiRestBytes s3 ix) ⋆
                                  bytesMem s3.val vl0 ⋆ bytesMem s3.state st0 ⋆ iiPads s3 ⋆
                                  bytesMem workPtr (workBs.take pad) ⋆ bytesMem aigPtr aigBs ⋆ R
                                have hm4r : (wcCtxMem ctxAddr s3 ⋆ indInvCtxMem (iiTail s3) ix ⋆
                                    array (t := i32) s3.ands (wcAndsFlat g.base.ands) ⋆
                                    array (t := i32) ix.gate0 g1 ⋆
                                    (bytesMem s3.wit_ptr invBs ⋆
                                     bytesMem s3.lrst (wcRstBytes g.base.latchReset) ⋆
                                     array (t := i32) s3.lnxt (wcU32List g.base.latchNext) ⋆
                                     array (t := i32) s3.bad (wcU32List g.badLits) ⋆
                                     array (t := i32) s3.cons (wcU32List g.cons) ⋆
                                     array (t := i32)
                                       (iiGateAddr ix (IndInv.nPi g + 1 + g.base.A)) g2 ⋆
                                     array (t := i32) (iiGateAddr ix curRes.2.2) g3 ⋆
                                     array (t := i32)
                                       (iiGateAddr ix (curRes.2.2 + g.cons.size + 1)) g4 ⋆
                                     array (t := i32) ix.out0 (oJ.take 2) ⋆
                                     array (t := i32) (ix.out0 + 8#64) (oJ.drop 2) ⋆
                                     RRest)) m4 := by
                                  dsimp only [RRest]; framecalc using hm4
                                clear hm4
                                apply wp_call_of_spec; apply hCopy
                                dsimp only [vals, Arg.val]
                                refine ⟨s3, ix, g.base.ands, g1, _,
                                  by rw [hwfG.base_wf.ands_sz, hGA3],
                                  by unfold wcAigerMaxMNat at hMBd3; omega,
                                  hg1L, hm4r, ?_⟩
                                intro m5 hm5
                                rw [wcCtxMem_eq_At, indInvCtxMem_eq_At] at hm5
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    rw [← wcCtxMem_eq_At, ← indInvCtxMem_eq_At] at hm5
                                    refine ii_build_emit_3calls Γ hCurInv hConsBad hNxtInv
                                      hwfG hWM hCM (by rw [hs3Wl, hInvLen])
                                      (by rw [hs3Wp, hInvLen]; exact hInvFit)
                                      hClAux hNd0Val hCiProp hNoMax hNodesMax hg2L hg3L
                                      (by rw [hg4L, hGJL, hIxNg]; unfold IndInv.totalLits; omega)
                                      (by simp [List.length_take]; omega)
                                      (by simp [List.length_drop, hOJL, hIxNo]; omega)
                                      hGA1 hGA2 hGA3' hm5 ?_
                                    intro m8 hm8J
                                    rw [indInvCtxMem_eq_At] at hm8J
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        rw [← indInvCtxMem_eq_At] at hm8J
                                        have hplN : (20#64 +
                                            8#64 * BitVec.setWidth 64 ix.n_gates +
                                            8#64 * BitVec.setWidth 64 ix.n_out).toNat =
                                            20 + 8 * IndInv.nGates g ci +
                                              8 * IndInv.nOut ci := by
                                          rw [← hCM.2.2.2.2.1, ← hCM.2.2.2.2.2.1]; wnf_omega
                                        have hFin := ii_emit_all_finish hParseG hwfG hParseCiG
                                          hWM hCM hPtrs3 hTail hPadLe hWorkLen
                                          (by rw [hs3W, hCtxEq]) hs3C hWorkFit hVl3 hSt3 hplN
                                          (mF := m8) (by rw [hs3W, hs3Ap]
                                                         dsimp only [RRest] at hm8J
                                                         framecalc using hm8J)
                                        rw [hs3Ap, hs3Wp] at hFin
                                        exact hQ true (ix.gate0 - 20#64) _ m8
                                          (fun h => absurd h (by decide)) (fun _ => hFin)

end LeanQbe.T.Examples.Cec.IndInv.Proofs
