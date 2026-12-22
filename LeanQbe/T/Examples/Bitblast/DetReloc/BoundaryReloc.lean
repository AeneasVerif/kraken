/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.DetReloc.PhaseReloc
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Arena
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Bvp1
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Validate0
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.DriverHelpers
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.SpecsLemmas
import LeanQbe.T.Det.BoundaryKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import Kraken.Separation
import Kraken.Mem

/-!
# Bitblast Boundary Phase Relocation (`Bitblast.DetReloc.BoundaryReloc`)

Header-move relocation & `CalleeBoundaryReloc` proofs for `bv_eval_program` (`bvPreMarkCfg`),
`bv_coi_mark` (`bvPostMarkCfg`), and `bv_dimacs_write` (`root ≠ 0#32`, `bvPostMarkCfg`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.DetReloc

open Std Std.ExtHashMap Std.Internal.Sat Std.Tactic.BVDecide LeanQbe.T LeanQbe.T.Det.BoundaryKit
open LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.LratBytes LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Src.Full LeanQbe.T.Examples.Bitblast.Src.Split
open LeanQbe.T.Examples.Bitblast.Spec LeanQbe.T.Examples.Bitblast.Spec.Tseitin
open LeanQbe.T.Examples.Bitblast.Spec.Driver LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Proofs.Driver LeanQbe.T.Examples.Bitblast.Proofs.Tseitin

/-! ## 0. Pure `Nat`, `BitVec` & Separation Micro-Helpers -/

private theorem vp_fit_lt {cfg : RelocCfg} {ρ : Placement} (hV : ValidPlacement cfg ρ)
    {r : RegionId} (hr : r < cfg.numRegions) : (ρ.base r).toNat + ρ.size r < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hV.fits r hr)

private theorem bvHdrPtr_valRel_base1 {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {hp₂ : BitVec 64}
    (h : ValRel cfg ρ₁ ρ₂ bvHdrPtr i64 (ρ₁.base 1) hp₂) : hp₂ = ρ₂.base 1 :=
  valRel_regionBase_eq h

private theorem bvHdrPtr_base1_valRel {cfg : RelocCfg} (h1 : 1 < cfg.numRegions)
    (ρ₁ ρ₂ : Placement) : ValRel cfg ρ₁ ρ₂ bvHdrPtr i64 (ρ₁.base 1) (ρ₂.base 1) :=
  valRel_regionBase_mk h1 ρ₁ ρ₂

private theorem nat_sub_eq_sub_of_add_eq {a b c d : Nat} (h : a + b = c + d) (hle : c ≤ a) :
    a - c = d - b :=
  Nat.eq_sub_of_add_eq <| Nat.add_left_cancel (n := c) (by
    rw [← Nat.add_assoc, Nat.add_sub_of_le hle, h])

private theorem nat_le_of_add_eq_ge {a b c d : Nat} (h : a + b = c + d) (hle : c ≤ a) : b ≤ d := by
  have h1 : (a - c) + b = d := Nat.add_left_cancel (n := c) (by
    rw [← Nat.add_assoc, Nat.add_sub_of_le hle, h])
  exact h1 ▸ Nat.le_add_left b (a - c)

private theorem bv64_eq_base_add_sub {b x : BitVec 64} {n : Nat}
    (hle : b.toNat ≤ x.toNat) (hlt : x.toNat < 2 ^ 64) (hsum : x.toNat - b.toNat = n) :
    x = b + BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [← hsum, bv64_add_ofNat_toNat_local (by rw [Nat.add_sub_of_le hle]; exact hlt),
    Nat.add_sub_of_le hle]

private theorem sep_coi_focus (P H R1 A M R2 : Mem 64 → Prop) :
    (P ⋆ (H ⋆ R1 ⋆ A ⋆ M ⋆ R2)) = (H ⋆ A ⋆ M ⋆ (P ⋆ R1 ⋆ R2)) := by
  simp only [sep_assoc]
  rw [sep_comm_l P H, sep_comm_l P R1, sep_comm_l P A, sep_comm_l P M,
    sep_comm_l R1 A, sep_comm_l R1 M, sep_comm_l R1 P]

private theorem sep_coi_pull_r1 (P H R1 A M R2 : Mem 64 → Prop) :
    (P ⋆ (H ⋆ R1 ⋆ A ⋆ M ⋆ R2)) = (R1 ⋆ (P ⋆ H ⋆ A ⋆ M ⋆ R2)) := by
  simp only [sep_assoc]
  rw [sep_comm_l H R1, sep_comm_l P R1]

private theorem sep_coi_pull_r2 (B1 P H A M R2 : Mem 64 → Prop) :
    (B1 ⋆ (P ⋆ H ⋆ A ⋆ M ⋆ R2)) = (R2 ⋆ (P ⋆ H ⋆ B1 ⋆ A ⋆ M)) := by
  simp only [sep_assoc]
  rw [sep_comm M R2, sep_comm_l A R2, sep_comm_l H R2, sep_comm_l P R2, sep_comm_l B1 R2,
    sep_comm_l B1 P, sep_comm_l B1 H]

private theorem sep_coi_pack_b2 (B2 P H B1 A M : Mem 64 → Prop) :
    (B2 ⋆ (P ⋆ H ⋆ B1 ⋆ A ⋆ M)) = (P ⋆ H ⋆ B1 ⋆ A ⋆ M ⋆ B2) := by
  simp only [sep_assoc]
  rw [sep_comm_l B2 P, sep_comm_l B2 H, sep_comm_l B2 B1, sep_comm_l B2 A, sep_comm B2 M]

private theorem sep_pull_2of6 (P H B1 A M B2 : Mem 64 → Prop) :
    (P ⋆ H ⋆ B1 ⋆ A ⋆ M ⋆ B2) = (H ⋆ (P ⋆ B1 ⋆ A ⋆ M ⋆ B2)) := by
  simp only [sep_assoc]
  rw [sep_comm_l P H]

private theorem sep_rot_l6 (A B C D E F : Mem 64 → Prop) :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F) = (B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ A) := by
  simp only [sep_assoc]
  rw [sep_comm_l A B, sep_comm_l A C, sep_comm_l A D, sep_comm_l A E, sep_comm A F]

private theorem sep_rot_l7 (A B C D E F G : Mem 64 → Prop) :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G) = (B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ A) := by
  simp only [sep_assoc]
  rw [sep_comm_l A B, sep_comm_l A C, sep_comm_l A D, sep_comm_l A E, sep_comm_l A F, sep_comm A G]

private theorem bv_dimacs_join4 {b2 ap mp : BitVec 64} {preBs marks tailSlice : List UInt8}
    {aigUsed : List (BitVec 64)} {P H R : Mem 64 → Prop} {m : Mem 64}
    (hap : ap = b2 + BitVec.ofNat 64 preBs.length)
    (hmp : mp = ap + BitVec.ofNat 64 (8 * aigUsed.length))
    (hfit : preBs.length + 8 * aigUsed.length + marks.length + tailSlice.length ≤ 2 ^ 64)
    (hm : (P ⋆ H ⋆ bytes b2 preBs ⋆ array64 ap aigUsed ⋆ bytes mp marks ⋆
      bytes (mp + BitVec.ofNat 64 marks.length) tailSlice ⋆ R) m) :
    (P ⋆ H ⋆ bytes b2 (preBs ++ bytesOf (t := i64) aigUsed ++ marks ++ tailSlice) ⋆ R) m := by
  have hb64 : (bytesOf (t := i64) aigUsed).length = 8 * aigUsed.length :=
    bytesOf_length (t := i64) aigUsed
  have h01 : preBs.length + 8 * aigUsed.length ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hfit)
  have h8 : 8 * aigUsed.length ≤ 2 ^ 64 := Nat.le_trans (Nat.le_add_left _ _) h01
  have h012 : preBs.length + 8 * aigUsed.length + marks.length ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.le_add_right _ _) hfit
  have h1 : (((P ⋆ H) ⋆ (bytes b2 preBs ⋆ array64 ap aigUsed ⋆ bytes mp marks ⋆
      bytes (mp + BitVec.ofNat 64 marks.length) tailSlice)) ⋆ R) m := by
    rw [sep_assoc (P ⋆ H), sep_assoc (P ⋆ H), sep_assoc (P ⋆ H)] at hm; exact hm
  have h2 : (((P ⋆ H) ⋆ (bytes b2 preBs ⋆ bytes ap (bytesOf (t := i64) aigUsed) ⋆
      bytes mp marks ⋆ bytes (mp + BitVec.ofNat 64 marks.length) tailSlice)) ⋆ R) m :=
    sep_mono (fun _ => sep_mono_r (fun _ => sep_mono (fun _ => sep_mono (fun _ => sep_mono_r
      (fun _ ha => (array_eq_bytesOf (t := i64) ap aigUsed h8
        (array64_eq_array ap aigUsed ▸ ha)).symm))))) h1
  have he1 : bytes b2 preBs ⋆ bytes ap (bytesOf (t := i64) aigUsed) =
      bytes b2 (preBs ++ bytesOf (t := i64) aigUsed) := by
    rw [hap]; exact (Mem.At_append_sep preBs (bytesOf (t := i64) aigUsed) b2 (hb64.symm ▸ h01)).symm
  have hmp_b2 : mp = b2 + BitVec.ofNat 64 (preBs ++ bytesOf (t := i64) aigUsed).length := by
    rw [List.length_append, hb64, hmp, hap, BitVec.add_assoc, ← BitVec.ofNat_add]
  have he2 : bytes b2 (preBs ++ bytesOf (t := i64) aigUsed) ⋆ bytes mp marks =
      bytes b2 (preBs ++ bytesOf (t := i64) aigUsed ++ marks) := by
    rw [hmp_b2]
    exact (Mem.At_append_sep _ marks b2 (by rw [List.length_append, hb64]; exact h012)).symm
  have htl_b2 : mp + BitVec.ofNat 64 marks.length =
      b2 + BitVec.ofNat 64 (preBs ++ bytesOf (t := i64) aigUsed ++ marks).length := by
    rw [List.length_append, hmp_b2, BitVec.add_assoc, ← BitVec.ofNat_add]
  have he3 : bytes b2 (preBs ++ bytesOf (t := i64) aigUsed ++ marks) ⋆
      bytes (mp + BitVec.ofNat 64 marks.length) tailSlice =
      bytes b2 (preBs ++ bytesOf (t := i64) aigUsed ++ marks ++ tailSlice) := by
    rw [htl_b2]
    exact (Mem.At_append_sep _ tailSlice b2 (by
      rw [List.length_append, List.length_append, hb64]; exact hfit)).symm
  rw [he1, he2, he3] at h2
  exact h2

private theorem bv_dimacs_mk_memRel {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair bvPostMarkCfg ρ₁ ρ₂) (hsz1 : ρ₁.size 1 = 128)
    {progBytes fullData : List UInt8} {hdr₁ hdr₂ : BVHdrState} {m₁ m₂ : Mem 64}
    (hp_len : progBytes.length ≤ ρ₁.size 0) (hd_len : fullData.length = ρ₁.size 2)
    (hhdr2 : hdr₂ = relocateBVHdr hdr₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1) (ρ₁.delta ρ₂ 2))
    (hptrs : BVHdrPtrsValid (.ptr 2 true) ρ₁ hdr₁)
    (hm1 : (bytes (ρ₁.base 0) progBytes ⋆ bvHdrMem (ρ₁.base 1) hdr₁ ⋆
      bytes (ρ₁.base 2) fullData) m₁)
    (hm2 : (bytes (ρ₂.base 0) progBytes ⋆ bvHdrMem (ρ₂.base 1) hdr₂ ⋆
      bytes (ρ₂.base 2) fullData) m₂) :
    MemRel bvPostMarkCfg ρ₁ ρ₂ m₁ m₂ := by
  have hN : bvPostMarkCfg.numRegions = 3 := rfl
  have hr0 : 0 < bvPostMarkCfg.numRegions := by rw [hN]; decide
  have hr1 : 1 < bvPostMarkCfg.numRegions := by rw [hN]; decide
  have hr2 : 2 < bvPostMarkCfg.numRegions := by rw [hN]; decide
  have hsz0 : ρ₂.size 0 = ρ₁.size 0 := (hvp.sameSize 0 hr0).symm
  have hsz1_2 : ρ₂.size 1 = 128 := (hvp.sameSize 1 hr1).symm.trans hsz1
  have hsz2 : ρ₂.size 2 = ρ₁.size 2 := (hvp.sameSize 2 hr2).symm
  have hfit1_0 := vp_fit_lt hvp.valid₁ hr0
  have hfit1_2 := vp_fit_lt hvp.valid₁ hr2
  have hsp1 := regionPart_3way_eq hvp.valid₁ hN
    (fun _ h p hp => bytes_subset_inRegion ⟨0, by simpa using hp_len, by simp⟩ h p hp)
    (fun _ h p hp => bvHdrMem_subset_inRegion (Nat.le_of_eq hsz1.symm) h p hp)
    (fun _ h p hp => bytes_subset_inRegion
      ⟨0, by rw [Nat.zero_add]; exact Nat.le_of_eq hd_len, by simp⟩ h p hp) hm1
  have hsp2 := regionPart_3way_eq hvp.valid₂ hN
    (fun _ h p hp => bytes_subset_inRegion
      ⟨0, by rw [Nat.zero_add, hsz0]; exact hp_len, by simp⟩ h p hp)
    (fun _ h p hp => bvHdrMem_subset_inRegion (Nat.le_of_eq hsz1_2.symm) h p hp)
    (fun _ h p hp => bytes_subset_inRegion
      ⟨0, by rw [Nat.zero_add, hsz2]; exact Nat.le_of_eq hd_len, by simp⟩ h p hp) hm2
  obtain ⟨hP1, hH1, hD1, hm1_u, hm1_d0, hm1_d12⟩ := hsp1
  obtain ⟨hP2, hH2, hD2, hm2_u, hm2_d0, hm2_d12⟩ := hsp2
  refine memRel_mk_3region (Or.inr rfl) hvp hsz1
    (fun p hp => (mem_regionPart_iff hvp.valid₁ hr0).mp hp |>.1)
    (fun p hp => (mem_regionPart_iff hvp.valid₂ hr0).mp hp |>.1)
    (fun p hp => (mem_regionPart_iff hvp.valid₁ hr2).mp hp |>.1)
    (fun p hp => (mem_regionPart_iff hvp.valid₂ hr2).mp hp |>.1)
    ?_ ?_ hptrs
    (mem_sep_assoc_3 hm1_u hm1_d0 hm1_d12 rfl hH1 rfl)
    (mem_sep_assoc_3 hm2_u hm2_d0 hm2_d12 rfl (hhdr2 ▸ hH2) rfl)
  · rw [← hP1, ← hP2]
    exact memShift_bytes_same
      (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans hp_len (Nat.le_add_left _ _)) hfit1_0))
  · rw [← hD1, ← hD2]
    exact memShift_bytes_same
      (Nat.le_of_lt (Nat.lt_of_le_of_lt (hd_len.symm ▸ Nat.le_add_left _ _) hfit1_2))

/-! ## 1. Boundary Environment & `bv_eval_program` Relocation -/

/-- Region-aligned specification environment for `CalleeBoundaryReloc` proofs of `bv_eval_program`,
`bv_coi_mark`, and `bv_dimacs_write`. -/
@[expose] public def bbBoundaryEnv (ρ : Placement) : Env :=
  fun g as bs xs m Q X =>
    bbCoreAtEnv g as bs xs m Q X ∧
    match g, as, bs, xs, Q with
    | "bv_eval_program", [.bits 64], [.bool], xs, Q =>
      ∃ (cfg : BVWorkspaceCfg) (progBytes : List UInt8)
        (vars : BinTree VarEntry) (cwords : BinTree Nat) (nodes : BinTree ProgNode)
        (prog : BVLogicalExpr) (hdr : BVHdrState) (gAig : Aig)
        (ab so : List (BitVec 32)) (aw : List (BitVec 64)) (ht lp : List (BitVec 32)),
        xs = (ρ.base 1, ()) ∧
        progBytes.length ≤ ρ.size 0 ∧
        cfg.work_base + 128#64 = ρ.base 2 ∧
        128 ≤ cfg.avail ∧
        cfg.avail - 128 ≤ ρ.size 2 ∧
        hdr.oom = 0#32 ∧
        BlastEvalInvGen false cfg (ρ.base 0) progBytes vars cwords nodes prog hdr gAig
          ab so aw ht lp 0 ∧
        (bytes (ρ.base 0) progBytes ⋆
          bvBlastMemAt (ρ.base 1) cfg hdr ab so aw ht lp) m ∧
        (∀ (ret : Bool) (hdr' : BVHdrState) (g' : Aig) (so' : List (BitVec 32))
          (aw' : List (BitVec 64)) (ht' lp' : List (BitVec 32)) (m' : Mem 64),
          BVWorkspaceOkGen false cfg hdr' ab so' aw' ht' lp' →
          AigInv hdr' g' aw' ht' →
          gAig ≤ g' →
          hdr'.root_node = hdr.root_node →
          (ret = true →
            hdr'.oom = 0#32 ∧
            BlastEvalInvGen false cfg (ρ.base 0) progBytes vars cwords nodes prog hdr' g'
              ab so' aw' ht' lp' cfg.n_nodes) →
          (bytes (ρ.base 0) progBytes ⋆
            bvBlastMemAt (ρ.base 1) cfg hdr' ab so' aw' ht' lp') m' →
          Q (ret, ()) m')
    | "bv_coi_mark", [.bits 64, .bits 32], [], xs, Q =>
      ∃ (progBytes marks0 : List UInt8) (aigPtr marksPtr : BitVec 64) (hdr : BVHdrState)
        (gAig : Aig) (aigUsed : List (BitVec 64)) (root : BitVec 32),
        xs = (ρ.base 1, root, ()) ∧
        progBytes.length ≤ ρ.size 0 ∧
        (ρ.base 2).toNat ≤ aigPtr.toNat ∧
        marksPtr = aigPtr + BitVec.ofNat 64 (8 * aigUsed.length) ∧
        aigPtr.toNat + 8 * aigUsed.length + marks0.length ≤ (ρ.base 2).toNat + ρ.size 2 ∧
        hdr.aig_ptr = aigPtr ∧ hdr.marks_ptr = marksPtr ∧
        gAig.Wf ∧ hdr.num_atoms.toNat = gAig.A ∧
        hdr.aig_len.toNat = gAig.A + 1 + gAig.nodes.size ∧
        hdr.aig_len.toNat < bvDimacsBound ∧
        AigWordsMatch gAig aigUsed ∧ aigUsed.length = hdr.aig_len.toNat ∧
        marks0.length = hdr.aig_len.toNat ∧ marksPtr ≠ 0#64 ∧
        (bytes (ρ.base 0) progBytes ⋆
          bvCoiMemDataAt (ρ.base 1) (ρ.base 2) aigPtr marksPtr (ρ.size 2) hdr aigUsed marks0) m ∧
        (∀ (marks1 : List UInt8) (m' : Mem 64),
          marks1.length = hdr.aig_len.toNat →
          marksToBool marks1 = Ref.Tseitin.coiMark gAig (UInt32.ofBitVec root) →
          (bytes (ρ.base 0) progBytes ⋆
            bvCoiMemDataAt (ρ.base 1) (ρ.base 2) aigPtr marksPtr (ρ.size 2) hdr aigUsed marks1) m' →
          Q () m')
    | "bv_dimacs_write", [.bits 64, .bits 32], [.bool], xs, Q =>
      ∃ (progBytes marks : List UInt8) (aigPtr marksPtr : BitVec 64) (hdr : BVHdrState)
        (gAig : Aig) (aigUsed : List (BitVec 64)) (root : BitVec 32),
        xs = (ρ.base 1, root, ()) ∧
        root ≠ 0#32 ∧
        progBytes.length ≤ ρ.size 0 ∧
        hdr.work_end = ρ.base 2 + BitVec.ofNat 64 (ρ.size 2) ∧
        hdr.aig_ptr = aigPtr ∧ hdr.marks_ptr = marksPtr ∧
        (ρ.base 2).toNat ≤ aigPtr.toNat ∧
        marksPtr = aigPtr + BitVec.ofNat 64 (8 * aigUsed.length) ∧
        aigPtr.toNat + 8 * aigUsed.length + marks.length ≤ (ρ.base 2).toNat + ρ.size 2 ∧
        gAig.Wf ∧ hdr.num_atoms.toNat = gAig.A ∧
        hdr.aig_len.toNat = gAig.A + 1 + gAig.nodes.size ∧
        hdr.aig_len.toNat < bvDimacsBound ∧
        AigWordsMatch gAig aigUsed ∧ aigUsed.length = hdr.aig_len.toNat ∧
        marks.length = hdr.aig_len.toNat ∧ (root >>> 1).toNat < hdr.aig_len.toNat ∧
        marksPtr ≠ 0#64 ∧
        (bytes (ρ.base 0) progBytes ⋆
          bvCoiMemDataAt (ρ.base 1) (ρ.base 2) aigPtr marksPtr (ρ.size 2) hdr aigUsed marks) m ∧
        let cnf := Ref.Tseitin.tseitin gAig (marksToBool marks) (UInt32.ofBitVec root)
        let dbs := encodeDimacs cnf
        ∀ (ret : Bool) (hdr' : BVHdrState) (m' : Mem 64),
          (ret = true →
            ValidDimacsCnf cnf ∧
            hdr'.dimacs_start.toNat + dbs.length = (ρ.base 2).toNat + ρ.size 2 ∧
            hdr'.dimacs_len.toNat = dbs.length ∧
            (ρ.base 2).toNat ≤ hdr'.dimacs_start.toNat ∧
            (bytes (ρ.base 0) progBytes ⋆ bvHdrMem (ρ.base 1) hdr' ⋆
              region (ρ.base 2) (hdr'.dimacs_start.toNat - (ρ.base 2).toNat) ⋆
              bytes hdr'.dimacs_start dbs) m' →
            Q (true, ()) m') ∧
          (ret = false →
            (bytes (ρ.base 0) progBytes ⋆ bvHdrMem (ρ.base 1) hdr' ⋆
              region (ρ.base 2) (ρ.size 2)) m' →
            Q (false, ()) m')
    | _, _, _, _, _ => True

@[expose] public def bvEvalProgramFn : Fn :=
  ⟨"bv_eval_program", [i64], [.bool], Driver.bv_eval_program_body⟩

public theorem bvEvalProgramFn_eq : Driver.fns[4] = bvEvalProgramFn := rfl

/-- **`bv_eval_program` Header-Move Relocation (`bvPreMarkCfg`):**
Synchronizes `bv_eval_program` across any two valid placements `ρ₁, ρ₂`, returning identical
`ret : Bool` and `MemRel bvPreMarkCfg ρ₁ ρ₂ m₁' m₂'`, plus transferred `BVWorkspaceOkGen` and
(`ret = true`) `BlastEvalInvGen`. -/
public theorem bv_eval_program_reloc {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair bvPreMarkCfg ρ₁ ρ₂) (hsz1 : ρ₁.size 1 = 128)
    (hfit : RelocMidFit bvPreMarkCfg ρ₁)
    {m₁ m₂ : Mem 64} (hm : MemRel bvPreMarkCfg ρ₁ ρ₂ m₁ m₂)
    {cfg₁ : BVWorkspaceCfg} {progBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat} {nodes : BinTree ProgNode}
    {prog : BVLogicalExpr} {hdr₁ : BVHdrState} {g : Aig}
    {ab so : List (BitVec 32)} {aw : List (BitVec 64)} {ht lp : List (BitVec 32)}
    (hp_len : progBytes.length ≤ ρ₁.size 0)
    (hc1_wb : cfg₁.work_base + 128#64 = ρ₁.base 2) (hc1_av : 128 ≤ cfg₁.avail)
    (hc1_le : cfg₁.avail - 128 ≤ ρ₁.size 2)
    (hoom1 : hdr₁.oom = 0#32)
    (hinv1 : BlastEvalInvGen false cfg₁ (ρ₁.base 0) progBytes vars cwords nodes prog hdr₁ g
      ab so aw ht lp 0)
    (hm1 : (bytes (ρ₁.base 0) progBytes ⋆
      bvBlastMemAt (ρ₁.base 1) cfg₁ hdr₁ ab so aw ht lp) m₁) :
    let δ₀ := ρ₁.delta ρ₂ 0; let δ₁ := ρ₁.delta ρ₂ 1; let δ₂ := ρ₁.delta ρ₂ 2
    let cfg₂ := relocateBVWorkspaceCfg cfg₁ δ₂
    ∃ (fuel : Nat) (ret : Bool) (m₁' m₂' : Mem 64),
      interpFn bbCoreModule fuel bvEvalProgramFn ⟨ρ₁.base 1, ()⟩ m₁ = .ok (ret, ()) m₁' ∧
      interpFn bbCoreModule fuel bvEvalProgramFn ⟨ρ₂.base 1, ()⟩ m₂ = .ok (ret, ()) m₂' ∧
      MemRel bvPreMarkCfg ρ₁ ρ₂ m₁' m₂' ∧
      ∃ (hdr₁' : BVHdrState) (g' : Aig) (so' : List (BitVec 32))
        (aw' : List (BitVec 64)) (ht' lp' : List (BitVec 32)),
        let hdr₂' := relocateBVHdr hdr₁' δ₀ δ₁ δ₂
        BVWorkspaceOkGen false cfg₁ hdr₁' ab so' aw' ht' lp' ∧
        BVWorkspaceOkGen false cfg₂ hdr₂' ab so' aw' ht' lp' ∧
        AigInv hdr₁' g' aw' ht' ∧ AigInv hdr₂' g' aw' ht' ∧
        g ≤ g' ∧ hdr₁'.root_node = hdr₁.root_node ∧
        (ret = true →
          hdr₁'.oom = 0#32 ∧ hdr₂'.oom = 0#32 ∧
          BlastEvalInvGen false cfg₁ (ρ₁.base 0) progBytes vars cwords nodes prog hdr₁' g'
            ab so' aw' ht' lp' cfg₁.n_nodes ∧
          BlastEvalInvGen false cfg₂ (ρ₂.base 0) progBytes vars cwords nodes prog hdr₂' g'
            ab so' aw' ht' lp' cfg₂.n_nodes) ∧
        (bytes (ρ₁.base 0) progBytes ⋆
          bvBlastMemAt (ρ₁.base 1) cfg₁ hdr₁' ab so' aw' ht' lp') m₁' ∧
        (bytes (ρ₂.base 0) progBytes ⋆
          bvBlastMemAt (ρ₂.base 1) cfg₂ hdr₂' ab so' aw' ht' lp') m₂' := by
  have hfn : bvEvalProgramFn ∈ bbCoreModule.fns := bvEvalProgramFn_eq ▸ mem_bbCore_evalProgram
  have hsig : bvPreMarkTbl.lookup bvEvalProgramFn.name = some (bvHdrScalSig 0 1) := by decide
  have hlock := bbPreMark_fnRelocLockstep hfn hsig
  have htr : ([bvHdrPtr] : List RKind).all RKind.isTransitive = true := rfl
  have htr_r : ([bvScal] : List RKind).all RKind.isTransitive = true := rfl
  have hrow := env_ofModule_bbCore_has_row
    (e := ⟨"bv_eval_program", [i64], [.bool], bvEvalProgramAtSpec, true⟩)
    (by simp [bbCoreSpecTable, bbDriverAtSpecs]) (fun _ _ _ _ _ h => h)
  have hspec_at : ∀ (ρ : Placement) (args : Tup Val [i64]) (m : Mem 64),
      ValidPlacement bvPreMarkCfg ρ →
      (∀ r < bvPreMarkCfg.numRegions, ρ₁.size r = ρ.size r) →
      TupValRel bvPreMarkCfg ρ₁ ρ [bvHdrPtr] [i64] ⟨ρ₁.base 1, ()⟩ args →
      MemRel bvPreMarkCfg ρ₁ ρ m₁ m →
      ∃ Q, bbCoreAtEnv "bv_eval_program" [i64] [.bool] args m Q (fun _ _ _ _ => False) := by
    intro ρ ⟨hp, ⟨⟩⟩ m hV hsz' ⟨hrel_hp, _⟩ hm_r
    have hhp_eq : hp = ρ.base 1 := bvHdrPtr_valRel_base1 hrel_hp
    subst hhp_eq
    obtain ⟨hinv_r, hm_r'⟩ := memRel_bvBlast_transfer (Or.inl rfl) ⟨hvp.valid₁, hV, hsz'⟩ hsz1
      hm_r hp_len hc1_wb hc1_av hc1_le hinv1 hm1
    let cfg_ρ := relocateBVWorkspaceCfg cfg₁ (ρ₁.delta ρ 2)
    let hdr_ρ := relocateBVHdr hdr₁ (ρ₁.delta ρ 0) (ρ₁.delta ρ 1) (ρ₁.delta ρ 2)
    exact ⟨_, (hrow ⟨ρ.base 1, ()⟩ m (fun _ _ => True) _
      ⟨cfg_ρ, ρ.base 0, progBytes, vars, cwords, nodes, prog, hdr_ρ, g, ab, so, aw, ht, lp, emp,
        trivial, hoom1, hinv_r, by rw [sep_emp]; exact hm_r',
        fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩).2⟩
  let P1 : Post [.bool] := fun r m' =>
    ∃ hdr₁' g' so' aw' ht' lp',
      BVWorkspaceOkGen false cfg₁ hdr₁' ab so' aw' ht' lp' ∧
      AigInv hdr₁' g' aw' ht' ∧ g ≤ g' ∧ hdr₁'.root_node = hdr₁.root_node ∧
      (r.1 = true →
        hdr₁'.oom = 0#32 ∧
        BlastEvalInvGen false cfg₁ (ρ₁.base 0) progBytes vars cwords nodes prog hdr₁' g'
          ab so' aw' ht' lp' cfg₁.n_nodes) ∧
      (bytes (ρ₁.base 0) progBytes ⋆
        bvBlastMemAt (ρ₁.base 1) cfg₁ hdr₁' ab so' aw' ht' lp') m'
  have hQ₁ : bbCoreAtEnv "bv_eval_program" [i64] [.bool] ⟨ρ₁.base 1, ()⟩ m₁ P1
      (fun _ _ _ _ => False) :=
    (hrow ⟨ρ₁.base 1, ()⟩ m₁ P1 _ ⟨cfg₁, ρ₁.base 0, progBytes, vars, cwords, nodes, prog, hdr₁, g,
      ab, so, aw, ht, lp, emp, trivial, hoom1, hinv1, by rw [sep_emp]; exact hm1,
      fun ret hdr' g' so' aw' ht' lp' m' hok haig hg hrt hret _ hm' =>
        ⟨hdr', g', so', aw', ht', lp', hok, haig, hg, hrt, hret, by rwa [sep_emp] at hm'⟩⟩).2
  obtain ⟨hQ_spec, fuel, hr₁⟩ := detOutcome_spec bbCoreAt_moduleOk rfl hfn hQ₁
  have hargs12 : TupValRel bvPreMarkCfg ρ₁ ρ₂ [bvHdrPtr] [i64] ⟨ρ₁.base 1, ()⟩ ⟨ρ₂.base 1, ()⟩ :=
    ⟨bvHdrPtr_base1_valRel (by decide) ρ₁ ρ₂, trivial⟩
  obtain ⟨r₂, m₂', hr₂, heq1, _, hret_rel, hm'_rel⟩ :=
    Fn.detOutcome_reloc_any_valid hlock hvp.valid₁ hvp.valid₂ hvp.sameSize hfit rfl
      htr htr_r hargs12 hm hr₁ (fun ρ args m hV hsz' ha' hm_r => by
        obtain ⟨Q, hQ⟩ := hspec_at ρ args m hV hsz' ha' hm_r
        exact bbCoreAt_moduleOk.interpFn_not_ub rfl hfn hQ fuel)
  rw [heq1] at hQ_spec
  obtain ⟨hdr₁', g', so', aw', ht', lp', hok1', haig1', hg_le, hrt_eq, hret_t, hm1'⟩ := hQ_spec
  rcases r₂ with ⟨ret₂, ⟨⟩⟩
  have hret_eq : (detOutcome bbCoreModule bvEvalProgramFn ⟨ρ₁.base 1, ()⟩ m₁).1.1 = ret₂ :=
    hret_rel.1.1
  let ret := (detOutcome bbCoreModule bvEvalProgramFn ⟨ρ₁.base 1, ()⟩ m₁).1.1
  let m₁' := (detOutcome bbCoreModule bvEvalProgramFn ⟨ρ₁.base 1, ()⟩ m₁).2
  have hr₁' : interpFn bbCoreModule fuel bvEvalProgramFn ⟨ρ₁.base 1, ()⟩ m₁ =
      .ok (ret, ()) m₁' := by
    rcases (detOutcome bbCoreModule bvEvalProgramFn ⟨ρ₁.base 1, ()⟩ m₁).1 with ⟨rb, ⟨⟩⟩
    exact hr₁
  rw [← hret_eq] at hr₂
  obtain ⟨hok2', hm2'⟩ := memRel_bvBlastMemAt_transfer (Or.inl rfl) hvp hsz1 hm'_rel hp_len
    hc1_wb hc1_av hc1_le hok1' hm1'
  refine ⟨fuel, ret, m₁', m₂', hr₁', hr₂, hm'_rel, hdr₁', g', so', aw', ht', lp',
    hok1', hok2', haig1', { haig1' with }, hg_le, hrt_eq, fun hrt => ?_, hm1', hm2'⟩
  obtain ⟨hoom1', hinv1'⟩ := hret_t hrt
  obtain ⟨hinv2', _⟩ := memRel_bvBlast_transfer (Or.inl rfl) hvp hsz1 hm'_rel hp_len
    hc1_wb hc1_av hc1_le hinv1' hm1'
  exact ⟨hoom1', hoom1', hinv1', hinv2'⟩

private theorem bv_eval_program_calleeBoundary_aux {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair bvPreMarkCfg ρ₁ ρ₂) (hsz1 : ρ₁.size 1 = 128)
    (hfit : RelocMidFit bvPreMarkCfg ρ₁)
    (fn : Fn) (hfn : fn = bvEvalProgramFn) :
    ∀ xs₁ xs₂ m₁ m₂ Q₁ X₁,
      bbBoundaryEnv ρ₁ fn.name fn.as fn.rs xs₁ m₁ Q₁ X₁ →
      TupValRel bvPreMarkCfg ρ₁ ρ₂ [bvHdrPtr] fn.as xs₁ xs₂ →
      MemRel bvPreMarkCfg ρ₁ ρ₂ m₁ m₂ →
      ∀ fuel₁ r₁ m₁', interpFn bbCoreModule fuel₁ fn xs₁ m₁ = .ok r₁ m₁' →
      ∃ fuel₂ r₂ m₂', interpFn bbCoreModule fuel₂ fn xs₂ m₂ = .ok r₂ m₂' ∧
        TupValRel bvPreMarkCfg ρ₁ ρ₂ [bvScal] fn.rs r₁ r₂ ∧ MemRel bvPreMarkCfg ρ₁ ρ₂ m₁' m₂' := by
  intro xs₁ xs₂ m₁ m₂ Q₁ X₁ hΓ hargs hm₁₂ fuel₁ r₁ m₁' hr₁
  subst hfn
  dsimp only [bvEvalProgramFn, bbBoundaryEnv] at hΓ
  obtain ⟨cfg₁, progBytes, vars, cwords, nodes, prog, hdr₁, gAig, ab, so, aw, ht, lp,
    hxs1, hp_len, hc1_wb, hc1_av, hc1_le, hoom1, hinv1, hm1_b, _⟩ := hΓ.2
  rcases xs₁ with ⟨hp₁, ⟨⟩⟩; cases hxs1
  rcases xs₂ with ⟨hp₂, ⟨⟩⟩
  have hhp2 : hp₂ = ρ₂.base 1 := bvHdrPtr_valRel_base1 hargs.1
  subst hhp2
  obtain ⟨f, ret, m₁_d, m₂_d, hr₁_d, hr₂_d, hm_d, _⟩ :=
    bv_eval_program_reloc hvp hsz1 hfit hm₁₂ hp_len hc1_wb hc1_av hc1_le hoom1 hinv1 hm1_b
  obtain ⟨rfl, rfl⟩ := interpFn_ok_eq hr₁ hr₁_d
  exact ⟨f, (ret, ()), m₂_d, hr₂_d, ⟨⟨rfl, trivial⟩, trivial⟩, hm_d⟩

/-- `CalleeBoundaryReloc` wrapper for `bv_eval_program` under `bvPreMarkCfg`. -/
public theorem bv_eval_program_calleeBoundary {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair bvPreMarkCfg ρ₁ ρ₂) (hsz1 : ρ₁.size 1 = 128)
    (hfit : RelocMidFit bvPreMarkCfg ρ₁) :
    CalleeBoundaryReloc bvPreMarkCfg ρ₁ ρ₂ (bbBoundaryEnv ρ₁) bbCoreModule
      (fun g => if g == "bv_eval_program" then some ⟨[bvHdrPtr], [bvScal]⟩ else none) :=
  calleeBoundary_of_fn bbCoreAt_moduleOk.nodup mem_bbCore_evalProgram
    (fun xs₁ xs₂ m₁ m₂ Q₁ hΓ hargs hm₁₂ fuel₁ r₁ m₁' hr₁ =>
      bv_eval_program_calleeBoundary_aux hvp hsz1 hfit _ bvEvalProgramFn_eq
        xs₁ xs₂ m₁ m₂ Q₁ _ hΓ hargs hm₁₂ fuel₁ r₁ m₁' hr₁)

/-! ## 2. `bv_coi_mark` Relocation -/

/-- **`bv_coi_mark` Header-Move Relocation (`bvPostMarkCfg`):**
Synchronizes `bv_coi_mark` across any two valid placements `ρ₁, ρ₂`, returning identical
`marks1` (`marksToBool marks1 = coiMark g (UInt32.ofBitVec root)`), `MemRel bvPostMarkCfg`, and
relocated `bvCoiMemDataAt`. -/
public theorem bv_coi_mark_reloc {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair bvPostMarkCfg ρ₁ ρ₂) (hsz1 : ρ₁.size 1 = 128)
    (hfit : RelocMidFit bvPostMarkCfg ρ₁)
    {m₁ m₂ : Mem 64} (hm : MemRel bvPostMarkCfg ρ₁ ρ₂ m₁ m₂)
    {progBytes marks0 : List UInt8} {aigPtr₁ marksPtr₁ : BitVec 64} {hdr₁ : BVHdrState}
    {g : Aig} {aigUsed : List (BitVec 64)} {root : BitVec 32}
    (hp_len : progBytes.length ≤ ρ₁.size 0)
    (haig_ge : (ρ₁.base 2).toNat ≤ aigPtr₁.toNat)
    (hmptr : marksPtr₁ = aigPtr₁ + BitVec.ofNat 64 (8 * aigUsed.length))
    (haig_end : aigPtr₁.toNat + 8 * aigUsed.length + marks0.length ≤ (ρ₁.base 2).toNat + ρ₁.size 2)
    (hap : hdr₁.aig_ptr = aigPtr₁) (hmp : hdr₁.marks_ptr = marksPtr₁)
    (hwf : g.Wf) (hnum : hdr₁.num_atoms.toNat = g.A)
    (hlen : hdr₁.aig_len.toNat = g.A + 1 + g.nodes.size)
    (hbd : hdr₁.aig_len.toNat < bvDimacsBound)
    (haig_w : AigWordsMatch g aigUsed) (haig_l : aigUsed.length = hdr₁.aig_len.toNat)
    (hms_l : marks0.length = hdr₁.aig_len.toNat)
    (hmptr_ne : marksPtr₁ ≠ 0#64)
    (hm1 : (bytes (ρ₁.base 0) progBytes ⋆
      bvCoiMemDataAt (ρ₁.base 1) (ρ₁.base 2) aigPtr₁ marksPtr₁ (ρ₁.size 2)
        hdr₁ aigUsed marks0) m₁) :
    let δ₀ := ρ₁.delta ρ₂ 0; let δ₁ := ρ₁.delta ρ₂ 1; let δ₂ := ρ₁.delta ρ₂ 2
    let hdr₂ := relocateBVHdr hdr₁ δ₀ δ₁ δ₂
    ∃ (fuel : Nat) (m₁' m₂' : Mem 64) (marks1 : List UInt8),
      interpFn bbCoreModule fuel (Tseitin.fns[0]) ⟨ρ₁.base 1, root, ()⟩ m₁ = .ok () m₁' ∧
      interpFn bbCoreModule fuel (Tseitin.fns[0]) ⟨ρ₂.base 1, root, ()⟩ m₂ = .ok () m₂' ∧
      MemRel bvPostMarkCfg ρ₁ ρ₂ m₁' m₂' ∧
      marks1.length = hdr₁.aig_len.toNat ∧
      marksToBool marks1 = Ref.Tseitin.coiMark g (UInt32.ofBitVec root) ∧
      (bytes (ρ₁.base 0) progBytes ⋆
        bvCoiMemDataAt (ρ₁.base 1) (ρ₁.base 2) aigPtr₁ marksPtr₁ (ρ₁.size 2)
          hdr₁ aigUsed marks1) m₁' ∧
      (bytes (ρ₂.base 0) progBytes ⋆
        bvCoiMemDataAt (ρ₂.base 1) (ρ₂.base 2) (aigPtr₁ + δ₂) (marksPtr₁ + δ₂) (ρ₂.size 2)
          hdr₂ aigUsed marks1) m₂' := by
  have hfn : Tseitin.fns[0] ∈ bbCoreModule.fns := mem_bbCore_coiMark
  have hsig : bbPostMarkHelperTbl.lookup (Tseitin.fns[0]).name = some (bvHdrScalSig 1 0) := by
    decide
  have hlock := bbPostMark_fnRelocLockstep hfn hsig
  have hN : bvPostMarkCfg.numRegions = 3 := rfl
  have hr2 : 2 < bvPostMarkCfg.numRegions := by rw [hN]; decide
  have htr : ([bvHdrPtr, bvScal] : List RKind).all RKind.isTransitive = true := rfl
  have htr_r : ([] : List RKind).all RKind.isTransitive = true := rfl
  have hrow := env_ofModule_bbCore_has_row
    (e := ⟨"bv_coi_mark", [i64, i32], [], bvCoiMarkSpec, true⟩)
    (by simp [bbCoreSpecTable, bbTseitinAtSpecs, Spec.Tseitin.specs]) (fun _ _ _ _ _ h => h)
  let oA := aigPtr₁.toNat - (ρ₁.base 2).toNat
  let oM := oA + 8 * aigUsed.length
  have hfit1_2 := vp_fit_lt hvp.valid₁ hr2
  have hoM_end : oM + marks0.length ≤ ρ₁.size 2 :=
    Nat.le_of_add_le_add_left (a := (ρ₁.base 2).toNat) <| by
      simpa only [oM, oA, ← Nat.add_assoc, Nat.add_sub_of_le haig_ge] using haig_end
  have hoM_le : oM ≤ ρ₁.size 2 := Nat.le_trans (Nat.le_add_right _ _) hoM_end
  have haig1_eq : aigPtr₁ = ρ₁.base 2 + BitVec.ofNat 64 oA :=
    bv64_eq_base_add_sub haig_ge aigPtr₁.isLt rfl
  have hmptr1_eq : marksPtr₁ = ρ₁.base 2 + BitVec.ofNat 64 oM := by
    rw [hmptr, haig1_eq, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hspec_at : ∀ (ρ : Placement) (args : Tup Val [i64, i32]) (m : Mem 64),
      ValidPlacement bvPostMarkCfg ρ →
      (∀ r < bvPostMarkCfg.numRegions, ρ₁.size r = ρ.size r) →
      TupValRel bvPostMarkCfg ρ₁ ρ [bvHdrPtr, bvScal] [i64, i32] ⟨ρ₁.base 1, root, ()⟩ args →
      MemRel bvPostMarkCfg ρ₁ ρ m₁ m →
      ∃ Q, bbCoreAtEnv "bv_coi_mark" [i64, i32] [] args m Q (fun _ _ _ _ => False) := by
    intro ρ ⟨hp, rt, ⟨⟩⟩ m hV hsz' ⟨hrel_hp, hrel_rt, _⟩ hm_r
    have hhp_eq : hp = ρ.base 1 := bvHdrPtr_valRel_base1 hrel_hp
    have hrt_eq : root = rt := hrel_rt.1
    subst hhp_eq; subst hrt_eq
    have htr_m := memRel_bvCoi_transfer (Or.inr rfl) ⟨hvp.valid₁, hV, hsz'⟩ hsz1 hm_r hp_len
      haig_ge hmptr haig_end hm1
    dsimp only at htr_m
    let hdr_ρ := relocateBVHdr hdr₁ (ρ₁.delta ρ 0) (ρ₁.delta ρ 1) (ρ₁.delta ρ 2)
    have hsz_r2 : ρ.size 2 = ρ₁.size 2 := (hsz' 2 hr2).symm
    have hoM_r : oM ≤ ρ.size 2 + relocSlack :=
      Nat.le_trans (hsz_r2.symm ▸ hoM_le) (Nat.le_add_right _ _)
    have hmptr_ρ : marksPtr₁ + ρ₁.delta ρ 2 = ρ.base 2 + BitVec.ofNat 64 oM := by
      rw [hmptr1_eq, bv64_add_right_comm, Placement.base_add_delta]
    have hap_ρ : hdr_ρ.aig_ptr = aigPtr₁ + ρ₁.delta ρ 2 := by
      dsimp only [hdr_ρ, relocateBVHdr]; rw [hap]
    have hmp_ρ : hdr_ρ.marks_ptr = marksPtr₁ + ρ₁.delta ρ 2 := by
      dsimp only [hdr_ρ, relocateBVHdr]; rw [hmp, beq_false_of_ne hmptr_ne]; rfl
    have hmp_ρ_ne : hdr_ρ.marks_ptr ≠ 0#64 := by
      rw [hmp_ρ, hmptr_ρ]; exact hV.add_ofNat_ne_zero hr2 hoM_r
    have hmp_ρ_fit : hdr_ρ.marks_ptr.toNat + marks0.length < 2 ^ 64 := by
      rw [hmp_ρ, hmptr_ρ, hV.add_ofNat_toNat hr2 hoM_r, Nat.add_assoc]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (hsz_r2.symm ▸ hoM_end) _) (vp_fit_lt hV hr2)
    have hm_split : (bvHdrMem (ρ.base 1) hdr_ρ ⋆ array64 hdr_ρ.aig_ptr aigUsed ⋆
        bytes hdr_ρ.marks_ptr marks0 ⋆
        (bytes (ρ.base 0) progBytes ⋆
         region (ρ.base 2) ((aigPtr₁ + ρ₁.delta ρ 2).toNat - (ρ.base 2).toNat) ⋆
         region ((marksPtr₁ + ρ₁.delta ρ 2) + BitVec.ofNat 64 marks0.length)
           ((ρ.base 2).toNat + ρ.size 2 -
             ((marksPtr₁ + ρ₁.delta ρ 2).toNat + marks0.length)))) m := by
      unfold bvCoiMemDataAt at htr_m; rw [hap_ρ, hmp_ρ]
      rwa [sep_coi_focus] at htr_m
    exact ⟨_, (hrow ⟨ρ.base 1, root, ()⟩ m (fun _ _ => True) _ ⟨hdr_ρ, g, aigUsed, marks0, _,
      hwf, hnum, hlen, hbd, haig_w, haig_l, hms_l, hmp_ρ_ne, hmp_ρ_fit, hm_split,
      fun _ _ _ _ _ => trivial⟩).2⟩
  let P1 : Post [] := fun _ m' =>
    ∃ marks1 : List UInt8,
      marks1.length = hdr₁.aig_len.toNat ∧
      marksToBool marks1 = Ref.Tseitin.coiMark g (UInt32.ofBitVec root) ∧
      (bytes (ρ₁.base 0) progBytes ⋆
        bvCoiMemDataAt (ρ₁.base 1) (ρ₁.base 2) aigPtr₁ marksPtr₁ (ρ₁.size 2)
          hdr₁ aigUsed marks1) m'
  have hm1_split : (bvHdrMem (ρ₁.base 1) hdr₁ ⋆ array64 hdr₁.aig_ptr aigUsed ⋆
      bytes hdr₁.marks_ptr marks0 ⋆
      (bytes (ρ₁.base 0) progBytes ⋆
       region (ρ₁.base 2) (aigPtr₁.toNat - (ρ₁.base 2).toNat) ⋆
       region (marksPtr₁ + BitVec.ofNat 64 marks0.length)
         ((ρ₁.base 2).toNat + ρ₁.size 2 - (marksPtr₁.toNat + marks0.length)))) m₁ := by
    unfold bvCoiMemDataAt at hm1; rw [hap, hmp]
    rwa [sep_coi_focus] at hm1
  have hmptr1_fit : hdr₁.marks_ptr.toNat + marks0.length < 2 ^ 64 := by
    rw [hmp, hmptr1_eq,
      hvp.valid₁.add_ofNat_toNat hr2 (Nat.le_trans hoM_le (Nat.le_add_right _ _)), Nat.add_assoc]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hoM_end _) hfit1_2
  have hQ₁ : bbCoreAtEnv "bv_coi_mark" [i64, i32] [] ⟨ρ₁.base 1, root, ()⟩ m₁ P1
      (fun _ _ _ _ => False) :=
    (hrow ⟨ρ₁.base 1, root, ()⟩ m₁ P1 _ ⟨hdr₁, g, aigUsed, marks0, _,
      hwf, hnum, hlen, hbd, haig_w, haig_l, hms_l, hmp ▸ hmptr_ne, hmptr1_fit, hm1_split,
      fun marks1 m' hm1_len hm1_bool hm' => by
        refine ⟨marks1, hm1_len, hm1_bool, ?_⟩
        unfold bvCoiMemDataAt; rw [hap, hmp] at hm'; rw [hm1_len, ← hms_l]
        rwa [← sep_coi_focus] at hm'⟩).2
  obtain ⟨hQ_spec, fuel, hr₁⟩ := detOutcome_spec bbCoreAt_moduleOk rfl hfn hQ₁
  have hargs12 : TupValRel bvPostMarkCfg ρ₁ ρ₂ [bvHdrPtr, bvScal] [i64, i32]
      ⟨ρ₁.base 1, root, ()⟩ ⟨ρ₂.base 1, root, ()⟩ :=
    ⟨bvHdrPtr_base1_valRel (by decide) ρ₁ ρ₂, ⟨rfl, trivial⟩, trivial⟩
  obtain ⟨r₂, m₂', hr₂, heq1, _, _, hm'_rel⟩ :=
    Fn.detOutcome_reloc_any_valid hlock hvp.valid₁ hvp.valid₂ hvp.sameSize hfit rfl
      htr htr_r hargs12 hm hr₁ (fun ρ args m hV hsz' ha' hm_r => by
        obtain ⟨Q, hQ⟩ := hspec_at ρ args m hV hsz' ha' hm_r
        exact bbCoreAt_moduleOk.interpFn_not_ub rfl hfn hQ fuel)
  rw [heq1] at hQ_spec
  obtain ⟨marks1, hm1_len, hm1_bool, hm1'⟩ := hQ_spec
  rcases r₂ with ⟨⟩
  let m₁' := (detOutcome bbCoreModule Tseitin.fns[0] ⟨ρ₁.base 1, root, ()⟩ m₁).2
  have hr₁' : interpFn bbCoreModule fuel Tseitin.fns[0] ⟨ρ₁.base 1, root, ()⟩ m₁ = .ok () m₁' := hr₁
  have hm2' := memRel_bvCoi_transfer (Or.inr rfl) hvp hsz1 hm'_rel hp_len haig_ge hmptr
    (by rw [hm1_len, ← hms_l]; exact haig_end) hm1'
  dsimp only at hm2'
  exact ⟨fuel, m₁', m₂', marks1, hr₁', hr₂, hm'_rel, hm1_len, hm1_bool, hm1', hm2'⟩

/-- `CalleeBoundaryReloc` wrapper for `bv_coi_mark` under `bvPostMarkCfg`. -/
public theorem bv_coi_mark_calleeBoundary {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair bvPostMarkCfg ρ₁ ρ₂) (hsz1 : ρ₁.size 1 = 128)
    (hfit : RelocMidFit bvPostMarkCfg ρ₁) :
    CalleeBoundaryReloc bvPostMarkCfg ρ₁ ρ₂ (bbBoundaryEnv ρ₁) bbCoreModule
      (fun g => if g == "bv_coi_mark" then some (bvHdrScalSig 1 0) else none) := by
  refine calleeBoundary_of_fn bbCoreAt_moduleOk.nodup mem_bbCore_coiMark ?_
  intro xs₁ xs₂ m₁ m₂ Q₁ hΓ hargs hm₁₂ fuel₁ r₁ m₁' hr₁
  dsimp only [bbBoundaryEnv] at hΓ
  obtain ⟨progBytes, marks0, aigPtr₁, marksPtr₁, hdr₁, gAig, aigUsed, root,
    hxs1, hp_len, haig_ge, hmptr, haig_end, hap, hmp, hwf, hnum, hlen, hbd, haig_w, haig_l,
    hms_l, hmptr_ne, hm1_b, _⟩ := hΓ.2
  rcases xs₁ with ⟨hp₁, rt₁, ⟨⟩⟩; cases hxs1
  rcases xs₂ with ⟨hp₂, rt₂, ⟨⟩⟩
  obtain ⟨hrel_hp, hrel_rt, _⟩ := hargs
  have hhp2 : hp₂ = ρ₂.base 1 := bvHdrPtr_valRel_base1 hrel_hp
  have hrt2 : root = rt₂ := hrel_rt.1
  subst hhp2; subst hrt2
  obtain ⟨f, m₁_d, m₂_d, _, hr₁_d, hr₂_d, hm_d, _⟩ :=
    bv_coi_mark_reloc hvp hsz1 hfit hm₁₂ hp_len haig_ge hmptr haig_end hap hmp hwf hnum hlen hbd
      haig_w haig_l hms_l hmptr_ne hm1_b
  obtain ⟨rfl, rfl⟩ := interpFn_ok_eq hr₁ hr₁_d
  exact ⟨f, (), m₂_d, hr₂_d, trivial, hm_d⟩

/-! ## 3. `bv_dimacs_write` Relocation -/

private theorem bvHdrPtrsValid_dimacs_post {ρ₁ : Placement}
    {hdr₁ hdr₁' : BVHdrState} (hptrs : BVHdrPtrsValid (.ptr 2 true) ρ₁ hdr₁)
    (heq :
      hdr₁' = { hdr₁ with dimacs_start := hdr₁'.dimacs_start, dimacs_len := hdr₁'.dimacs_len } ∨
      hdr₁' = { hdr₁ with oom := 1#32, dimacs_start := 0#64, dimacs_len := 0#32 })
    (hds : hdr₁'.dimacs_start = 0#64 ∨
      ∃ o ≤ ρ₁.size 2, hdr₁'.dimacs_start = ρ₁.base 2 + BitVec.ofNat 64 o) :
    BVHdrPtrsValid (.ptr 2 true) ρ₁ hdr₁' := by
  rcases heq with h1 | h1 <;> rw [h1]
  · exact { hptrs with ds := h1 ▸ hds }
  · exact { hptrs with ds := Or.inl rfl }

private theorem bv_dimacs_write_run_one {ρ : Placement}
    {progBytes marks preBs tailBs : List UInt8}
    {aigPtr marksPtr : BitVec 64} {hdr : BVHdrState}
    {g : Aig} {aigUsed : List (BitVec 64)} {root : BitVec 32} {m : Mem 64}
    (hrt0 : root ≠ 0#32) (hfit : (ρ.base 2).toNat + ρ.size 2 < 2 ^ 64)
    (hwe : hdr.work_end = ρ.base 2 + BitVec.ofNat 64 (ρ.size 2))
    (hap : hdr.aig_ptr = aigPtr) (hmp : hdr.marks_ptr = marksPtr)
    (haig_ge : (ρ.base 2).toNat ≤ aigPtr.toNat)
    (hmptr : marksPtr = aigPtr + BitVec.ofNat 64 (8 * aigUsed.length))
    (haig_end : aigPtr.toNat + 8 * aigUsed.length + marks.length ≤ (ρ.base 2).toNat + ρ.size 2)
    (hwf : g.Wf) (hnum : hdr.num_atoms.toNat = g.A)
    (hlen : hdr.aig_len.toNat = g.A + 1 + g.nodes.size)
    (hbd : hdr.aig_len.toNat < bvDimacsBound)
    (haig_w : AigWordsMatch g aigUsed) (haig_l : aigUsed.length = hdr.aig_len.toNat)
    (hms_l : marks.length = hdr.aig_len.toNat)
    (hroot_lt : (root >>> 1).toNat < hdr.aig_len.toNat)
    (hmptr_ne : marksPtr ≠ 0#64)
    (hpre_len : preBs.length = aigPtr.toNat - (ρ.base 2).toNat)
    (htail_len : tailBs.length = (ρ.base 2).toNat + ρ.size 2 - (marksPtr.toNat + marks.length))
    (hm : (bytes (ρ.base 0) progBytes ⋆ bvHdrMem (ρ.base 1) hdr ⋆ bytes (ρ.base 2) preBs ⋆
      array64 aigPtr aigUsed ⋆ bytes marksPtr marks ⋆
      bytes (marksPtr + BitVec.ofNat 64 marks.length) tailBs) m) :
    let cnf := Ref.Tseitin.tseitin g (marksToBool marks) (UInt32.ofBitVec root)
    let dbs := encodeDimacs cnf
    ∃ (f : Nat) (ret : Bool) (hdr' : BVHdrState) (m' : Mem 64),
      interpFn bbCoreModule f Tseitin.fns[7] ⟨ρ.base 1, root, ()⟩ m = .ok (ret, ()) m' ∧
      (ret = true →
        bvDimacsFits g marks root tailBs.length ∧
        ValidDimacsCnf cnf ∧
        hdr'.dimacs_start.toNat + dbs.length = (ρ.base 2).toNat + ρ.size 2 ∧
        hdr'.dimacs_len.toNat = dbs.length ∧
        marksPtr.toNat + marks.length ≤ hdr'.dimacs_start.toNat ∧
        (ρ.base 2).toNat ≤ hdr'.dimacs_start.toNat ∧
        hdr' = { hdr with dimacs_start := hdr'.dimacs_start, dimacs_len := hdr'.dimacs_len } ∧
        (bytes (ρ.base 0) progBytes ⋆ bvHdrMem (ρ.base 1) hdr' ⋆ bytes (ρ.base 2) preBs ⋆
          array64 aigPtr aigUsed ⋆ bytes marksPtr marks ⋆
          bytes (marksPtr + BitVec.ofNat 64 marks.length)
            (tailBs.take (hdr'.dimacs_start.toNat - (marksPtr.toNat + marks.length))) ⋆
          bytes hdr'.dimacs_start dbs) m') ∧
      (ret = false →
        ¬ bvDimacsFits g marks root tailBs.length ∧
        hdr' = { hdr with oom := 1#32, dimacs_start := 0#64, dimacs_len := 0#32 } ∧
        (bytes (ρ.base 0) progBytes ⋆ bvHdrMem (ρ.base 1) hdr' ⋆ bytes (ρ.base 2) preBs ⋆
          array64 aigPtr aigUsed ⋆ bytes marksPtr marks ⋆
          bytes (marksPtr + BitVec.ofNat 64 marks.length) tailBs) m') := by
  intro cnf dbs
  have hDecLen := env_ofModule_bbCore_has_row
    (e := ⟨"bv_dec_len", [i32], [i64], bvDecLenSpec, true⟩)
    (by simp [bbCoreSpecTable, bbTseitinAtSpecs, Spec.Tseitin.specs]) (fun _ _ _ _ _ h => h)
  have hLitBytes := env_ofModule_bbCore_has_row
    (e := ⟨"bv_lit_bytes", [i32], [i64], bvLitBytesSpec, true⟩)
    (by simp [bbCoreSpecTable, bbTseitinAtSpecs, Spec.Tseitin.specs]) (fun _ _ _ _ _ h => h)
  have hWriteLit := env_ofModule_bbCore_has_row
    (e := ⟨"bv_write_lit", [i64, i32], [i64], bvWriteLitSpec, true⟩)
    (by simp [bbCoreSpecTable, bbTseitinAtSpecs, Spec.Tseitin.specs]) (fun _ _ _ _ _ h => h)
  have hWriteHdr := env_ofModule_bbCore_has_row
    (e := ⟨"bv_write_dimacs_hdr", [i64, i32, i32], [i64], bvWriteDimacsHdrSpec, true⟩)
    (by simp [bbCoreSpecTable, bbTseitinAtSpecs, Spec.Tseitin.specs]) (fun _ _ _ _ _ h => h)
  have hWriteEnd := env_ofModule_bbCore_has_row
    (e := ⟨"bv_write_clause_end", [i64], [i64], bvWriteClauseEndSpec, true⟩)
    (by simp [bbCoreSpecTable, bbTseitinAtSpecs, Spec.Tseitin.specs]) (fun _ _ _ _ _ h => h)
  let Q : Post [.bool] := fun ret m' =>
    ∃ hdr' : BVHdrState,
      (ret.1 = true →
        bvDimacsFits g marks root tailBs.length ∧
        ValidDimacsCnf cnf ∧
        hdr'.dimacs_start.toNat + dbs.length = (ρ.base 2).toNat + ρ.size 2 ∧
        hdr'.dimacs_len.toNat = dbs.length ∧
        marksPtr.toNat + marks.length ≤ hdr'.dimacs_start.toNat ∧
        (ρ.base 2).toNat ≤ hdr'.dimacs_start.toNat ∧
        hdr' = { hdr with dimacs_start := hdr'.dimacs_start, dimacs_len := hdr'.dimacs_len } ∧
        (bytes (ρ.base 0) progBytes ⋆ bvHdrMem (ρ.base 1) hdr' ⋆ bytes (ρ.base 2) preBs ⋆
          array64 aigPtr aigUsed ⋆ bytes marksPtr marks ⋆
          bytes (marksPtr + BitVec.ofNat 64 marks.length)
            (tailBs.take (hdr'.dimacs_start.toNat - (marksPtr.toNat + marks.length))) ⋆
          bytes hdr'.dimacs_start dbs) m') ∧
      (ret.1 = false →
        ¬ bvDimacsFits g marks root tailBs.length ∧
        hdr' = { hdr with oom := 1#32, dimacs_start := 0#64, dimacs_len := 0#32 } ∧
        (bytes (ρ.base 0) progBytes ⋆ bvHdrMem (ρ.base 1) hdr' ⋆ bytes (ρ.base 2) preBs ⋆
          array64 aigPtr aigUsed ⋆ bytes marksPtr marks ⋆
          bytes (marksPtr + BitVec.ofNat 64 marks.length) tailBs) m')
  have hwp := bv_dimacs_write_bytes_at_wp (Env.ofModule bbCoreModule bbCoreAtEnv)
    hDecLen hLitBytes hWriteLit hWriteHdr hWriteEnd
    (ρ.base 1) (ρ.base 2) aigPtr marksPtr (ρ.size 2) hdr g aigUsed marks preBs tailBs
    root (bytes (ρ.base 0) progBytes) m Q (fun _ _ _ _ => False) hrt0 hfit hwe hap hmp
    haig_ge hmptr haig_end hwf hnum hlen hbd haig_w haig_l hms_l hroot_lt hmptr_ne hpre_len
    htail_len (by rwa [sep_rot_l6] at hm) fun ret hdr' m' =>
      ⟨fun hok hfits ⟨hv, hds, hdl, hds_m, hds_d, hhdr, hm'⟩ => by
        subst hok
        refine ⟨hdr', fun _ => ⟨hfits, hv, hds, hdl, hds_m, hds_d, hhdr,
          by rwa [← sep_rot_l7] at hm'⟩, fun hf => by cases hf⟩,
       fun hf hnf hhdr hm' => by
        cases hf
        exact ⟨hdr', (fun ht => by cases ht), fun _ => ⟨hnf, hhdr, by rwa [← sep_rot_l6] at hm'⟩⟩⟩
  obtain ⟨f, ⟨ret, ⟨⟩⟩, m', hr, hdr', ht, hf⟩ :=
    env_ofModule_bbCore_interpFn mem_bbCore_dimacsWrite hwp
  exact ⟨f, ret, hdr', m', hr, ht, hf⟩

private theorem bv_dimacs_write_reloc_true {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair bvPostMarkCfg ρ₁ ρ₂) (hsz1 : ρ₁.size 1 = 128)
    {progBytes marks preBs tailBs : List UInt8}
    {aigPtr₁ marksPtr₁ : BitVec 64} {hdr₁ hdr₁' hdr₂' : BVHdrState}
    {aigUsed : List (BitVec 64)} {cnf : CNF Nat} {dbs : List UInt8}
    {m₁' m₂' : Mem 64}
    (hptrs : BVHdrPtrsValid (.ptr 2 true) ρ₁ hdr₁)
    (hp_len : progBytes.length ≤ ρ₁.size 0)
    (hmp : hdr₁.marks_ptr = marksPtr₁)
    (hmptr : marksPtr₁ = aigPtr₁ + BitVec.ofNat 64 (8 * aigUsed.length))
    (hmptr_ne : marksPtr₁ ≠ 0#64)
    (haig1_eq : aigPtr₁ = ρ₁.base 2 + BitVec.ofNat 64 (aigPtr₁.toNat - (ρ₁.base 2).toNat))
    (haig2_eq :
      aigPtr₁ + ρ₁.delta ρ₂ 2 = ρ₂.base 2 + BitVec.ofNat 64 (aigPtr₁.toNat - (ρ₁.base 2).toNat))
    (hmptr2_eq :
      marksPtr₁ + ρ₁.delta ρ₂ 2 =
        (aigPtr₁ + ρ₁.delta ρ₂ 2) + BitVec.ofNat 64 (8 * aigUsed.length))
    (hmptr1_nat :
      marksPtr₁.toNat =
        (ρ₁.base 2).toNat + (aigPtr₁.toNat - (ρ₁.base 2).toNat + 8 * aigUsed.length))
    (hmptr2_nat :
      (marksPtr₁ + ρ₁.delta ρ₂ 2).toNat =
        (ρ₂.base 2).toNat + (aigPtr₁.toNat - (ρ₁.base 2).toNat + 8 * aigUsed.length))
    (hpre2_oA : preBs.length = aigPtr₁.toNat - (ρ₁.base 2).toNat)
    (htail1_oM :
      tailBs.length =
        ρ₁.size 2 - (aigPtr₁.toNat - (ρ₁.base 2).toNat + 8 * aigUsed.length + marks.length))
    (hvalid : ValidDimacsCnf cnf)
    (hds1 : hdr₁'.dimacs_start.toNat + dbs.length = (ρ₁.base 2).toNat + ρ₁.size 2)
    (hdl1 : hdr₁'.dimacs_len.toNat = dbs.length)
    (hdsm1 : marksPtr₁.toNat + marks.length ≤ hdr₁'.dimacs_start.toNat)
    (hdsd1 : (ρ₁.base 2).toNat ≤ hdr₁'.dimacs_start.toNat)
    (hhdr1 : hdr₁' =
      { hdr₁ with dimacs_start := hdr₁'.dimacs_start, dimacs_len := hdr₁'.dimacs_len })
    (hm1' : (bytes (ρ₁.base 0) progBytes ⋆ bvHdrMem (ρ₁.base 1) hdr₁' ⋆ bytes (ρ₁.base 2) preBs ⋆
      array64 aigPtr₁ aigUsed ⋆ bytes marksPtr₁ marks ⋆
      bytes (marksPtr₁ + BitVec.ofNat 64 marks.length)
        (tailBs.take (hdr₁'.dimacs_start.toNat - (marksPtr₁.toNat + marks.length))) ⋆
      bytes hdr₁'.dimacs_start dbs) m₁')
    (hds2 : hdr₂'.dimacs_start.toNat + dbs.length = (ρ₂.base 2).toNat + ρ₂.size 2)
    (hdl2 : hdr₂'.dimacs_len.toNat = dbs.length)
    (hdsd2 : (ρ₂.base 2).toNat ≤ hdr₂'.dimacs_start.toNat)
    (hhdr2 : hdr₂' = { relocateBVHdr hdr₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1) (ρ₁.delta ρ₂ 2) with
      dimacs_start := hdr₂'.dimacs_start, dimacs_len := hdr₂'.dimacs_len })
    (hm2' : (bytes (ρ₂.base 0) progBytes ⋆ bvHdrMem (ρ₂.base 1) hdr₂' ⋆ bytes (ρ₂.base 2) preBs ⋆
      array64 (aigPtr₁ + ρ₁.delta ρ₂ 2) aigUsed ⋆ bytes (marksPtr₁ + ρ₁.delta ρ₂ 2) marks ⋆
      bytes (marksPtr₁ + ρ₁.delta ρ₂ 2 + BitVec.ofNat 64 marks.length)
        (tailBs.take
          (hdr₂'.dimacs_start.toNat - ((marksPtr₁ + ρ₁.delta ρ₂ 2).toNat + marks.length))) ⋆
      bytes hdr₂'.dimacs_start dbs) m₂') :
    let δ₀ := ρ₁.delta ρ₂ 0; let δ₁ := ρ₁.delta ρ₂ 1; let δ₂ := ρ₁.delta ρ₂ 2
    let hdr₂'' := relocateBVHdr hdr₁' δ₀ δ₁ δ₂
    hdr₂' = hdr₂'' ∧
    MemRel bvPostMarkCfg ρ₁ ρ₂ m₁' m₂' ∧
    ∃ preData : List UInt8,
      ValidDimacsCnf cnf ∧
      hdr₁'.dimacs_start.toNat + dbs.length = (ρ₁.base 2).toNat + ρ₁.size 2 ∧
      hdr₂''.dimacs_start.toNat + dbs.length = (ρ₂.base 2).toNat + ρ₂.size 2 ∧
      hdr₁'.dimacs_len.toNat = dbs.length ∧
      hdr₂''.dimacs_len.toNat = dbs.length ∧
      (ρ₁.base 2).toNat ≤ hdr₁'.dimacs_start.toNat ∧
      (ρ₂.base 2).toNat ≤ hdr₂''.dimacs_start.toNat ∧
      preData.length = hdr₁'.dimacs_start.toNat - (ρ₁.base 2).toNat ∧
      preData.length = hdr₂''.dimacs_start.toNat - (ρ₂.base 2).toNat ∧
      (bytes (ρ₁.base 0) progBytes ⋆ bvHdrMem (ρ₁.base 1) hdr₁' ⋆
        bytes (ρ₁.base 2) preData ⋆ bytes hdr₁'.dimacs_start dbs) m₁' ∧
      (bytes (ρ₂.base 0) progBytes ⋆ bvHdrMem (ρ₂.base 1) hdr₂'' ⋆
        bytes (ρ₂.base 2) preData ⋆ bytes hdr₂''.dimacs_start dbs) m₂' := by
  intro δ₀ δ₁ δ₂ hdr₂
  let oA := aigPtr₁.toNat - (ρ₁.base 2).toNat
  let oM := oA + 8 * aigUsed.length
  let marksPtr₂ := marksPtr₁ + δ₂
  have hN : bvPostMarkCfg.numRegions = 3 := rfl
  have hr2 : 2 < bvPostMarkCfg.numRegions := by rw [hN]; decide
  have hfit1_2 := vp_fit_lt hvp.valid₁ hr2
  have hsz2 : ρ₂.size 2 = ρ₁.size 2 := (hvp.sameSize 2 hr2).symm
  have hsz2_64 : ρ₁.size 2 ≤ 2 ^ 64 :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hfit1_2)
  have hds_off_eq : hdr₁'.dimacs_start.toNat - (ρ₁.base 2).toNat = ρ₁.size 2 - dbs.length :=
    nat_sub_eq_sub_of_add_eq hds1 hdsd1
  have hds2_off_eq : hdr₂'.dimacs_start.toNat - (ρ₂.base 2).toNat = ρ₁.size 2 - dbs.length :=
    hsz2 ▸ nat_sub_eq_sub_of_add_eq hds2 hdsd2
  have hds1_bv : hdr₁'.dimacs_start = ρ₁.base 2 + BitVec.ofNat 64 (ρ₁.size 2 - dbs.length) :=
    bv64_eq_base_add_sub hdsd1 hdr₁'.dimacs_start.isLt hds_off_eq
  have hds2_bv : hdr₂'.dimacs_start = ρ₂.base 2 + BitVec.ofNat 64 (ρ₁.size 2 - dbs.length) :=
    bv64_eq_base_add_sub hdsd2 hdr₂'.dimacs_start.isLt hds2_off_eq
  have hds2_eq : hdr₂'.dimacs_start = hdr₁'.dimacs_start + δ₂ := by
    rw [hds2_bv, hds1_bv, bv64_add_right_comm, show (δ₂ : BitVec 64) = ρ₁.delta ρ₂ 2 from rfl,
      Placement.base_add_delta]
  have hdl_eq : hdr₂'.dimacs_len = hdr₁'.dimacs_len :=
    BitVec.eq_of_toNat_eq (hdl2.trans hdl1.symm)
  have hhdr2_eq : hdr₂' = hdr₂ := by
    have hds1_ne : hdr₁'.dimacs_start ≠ 0#64 := by
      rw [hds1_bv]
      exact hvp.valid₁.add_ofNat_ne_zero hr2 (Nat.le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _))
    rw [hhdr2]; dsimp only [hdr₂, relocateBVHdr]; rw [hhdr1]; dsimp only
    rw [beq_false_of_ne hds1_ne, hmp, beq_false_of_ne hmptr_ne, hds2_eq, hdl_eq]
    simp only [Bool.false_eq_true, ↓reduceIte]; rfl
  let kTail := hdr₁'.dimacs_start.toNat - (marksPtr₁.toNat + marks.length)
  have hkTail_eq : kTail = (ρ₁.size 2 - dbs.length) - (oM + marks.length) := by
    dsimp only [kTail]
    rw [hmptr1_nat, Nat.add_assoc, Nat.sub_add_eq, hds_off_eq]
  have hkTail2 : hdr₂'.dimacs_start.toNat - (marksPtr₂.toNat + marks.length) = kTail := by
    rw [hkTail_eq, hmptr2_nat, Nat.add_assoc, Nat.sub_add_eq, hds2_off_eq]
  have hkTail_le : kTail ≤ tailBs.length := by
    rw [hkTail_eq, htail1_oM]; exact Nat.sub_le_sub_right (Nat.sub_le _ _) _
  let preData := preBs ++ bytesOf (t := i64) aigUsed ++ marks ++ tailBs.take kTail
  have hoM_le_ds : oM + marks.length ≤ ρ₁.size 2 - dbs.length := by
    rw [← hds_off_eq]
    exact Nat.le_sub_of_add_le' (by rw [← Nat.add_assoc, ← hmptr1_nat]; exact hdsm1)
  have hpreData_len1 : preData.length = hdr₁'.dimacs_start.toNat - (ρ₁.base 2).toNat := by
    have hb64 : (bytesOf (t := i64) aigUsed).length = 8 * aigUsed.length :=
    bytesOf_length (t := i64) aigUsed
    dsimp only [preData]
    rw [List.length_append, List.length_append, List.length_append, hb64, hpre2_oA,
      List.length_take_of_le hkTail_le, hkTail_eq, hds_off_eq]
    exact Nat.add_sub_of_le hoM_le_ds
  have hpreData_len2 : preData.length = hdr₂'.dimacs_start.toNat - (ρ₂.base 2).toNat :=
    hpreData_len1.trans (hds_off_eq.trans hds2_off_eq.symm)
  have hfit_pre : preBs.length + 8 * aigUsed.length + marks.length +
      (tailBs.take kTail).length ≤ 2 ^ 64 := by
    have hpre_eq : preBs.length + 8 * aigUsed.length + marks.length + (tailBs.take kTail).length =
        ρ₁.size 2 - dbs.length := by
      rw [hpre2_oA, List.length_take_of_le hkTail_le, hkTail_eq]
      exact Nat.add_sub_of_le hoM_le_ds
    rw [hpre_eq]; exact Nat.le_trans (Nat.sub_le _ _) hsz2_64
  have hb1 : (bytes (ρ₁.base 0) progBytes ⋆ bvHdrMem (ρ₁.base 1) hdr₁' ⋆
      bytes (ρ₁.base 2) preData ⋆ bytes hdr₁'.dimacs_start dbs) m₁' :=
    bv_dimacs_join4 (hpre2_oA.symm ▸ haig1_eq) hmptr hfit_pre hm1'
  have hb2 : (bytes (ρ₂.base 0) progBytes ⋆ bvHdrMem (ρ₂.base 1) hdr₂' ⋆
      bytes (ρ₂.base 2) preData ⋆ bytes hdr₂'.dimacs_start dbs) m₂' := by
    rw [hkTail2] at hm2'
    exact bv_dimacs_join4 (hpre2_oA.symm ▸ haig2_eq) hmptr2_eq hfit_pre hm2'
  have hall_len : (preData ++ dbs).length = ρ₁.size 2 := by
    rw [List.length_append, hpreData_len1, hds_off_eq]
    exact Nat.sub_add_cancel (nat_le_of_add_eq_ge hds1 hdsd1)
  have hall_fit : preData.length + dbs.length ≤ 2 ^ 64 := by
    rw [← List.length_append, hall_len]; exact hsz2_64
  have hall1 : (bytes (ρ₁.base 0) progBytes ⋆ bvHdrMem (ρ₁.base 1) hdr₁' ⋆
      bytes (ρ₁.base 2) (preData ++ dbs)) m₁' := by
    have hds_e : hdr₁'.dimacs_start = ρ₁.base 2 + BitVec.ofNat 64 preData.length := by
      rw [hpreData_len1, hds_off_eq]; exact hds1_bv
    rw [hds_e, sep_assoc (bytes (ρ₁.base 0) progBytes ⋆ bvHdrMem (ρ₁.base 1) hdr₁')] at hb1
    dsimp only [bytes] at hb1 ⊢
    rwa [← Mem.At_append_sep preData dbs (ρ₁.base 2) hall_fit] at hb1
  have hall2 : (bytes (ρ₂.base 0) progBytes ⋆ bvHdrMem (ρ₂.base 1) hdr₂' ⋆
      bytes (ρ₂.base 2) (preData ++ dbs)) m₂' := by
    have hds_e : hdr₂'.dimacs_start = ρ₂.base 2 + BitVec.ofNat 64 preData.length := by
      rw [hpreData_len2, hds2_off_eq]; exact hds2_bv
    rw [hds_e, sep_assoc (bytes (ρ₂.base 0) progBytes ⋆ bvHdrMem (ρ₂.base 1) hdr₂')] at hb2
    dsimp only [bytes] at hb2 ⊢
    rwa [← Mem.At_append_sep preData dbs (ρ₂.base 2) hall_fit] at hb2
  have hptrs' := bvHdrPtrsValid_dimacs_post hptrs (Or.inl hhdr1)
    (Or.inr ⟨ρ₁.size 2 - dbs.length, Nat.sub_le _ _, hds1_bv⟩)
  have hm_rel' := bv_dimacs_mk_memRel hvp hsz1 hp_len hall_len hhdr2_eq hptrs' hall1 hall2
  exact ⟨hhdr2_eq, hm_rel', preData, hvalid, hds1, hhdr2_eq ▸ hds2, hdl1, hhdr2_eq ▸ hdl2,
    hdsd1, hhdr2_eq ▸ hdsd2, hpreData_len1, hhdr2_eq ▸ hpreData_len2, hb1, hhdr2_eq ▸ hb2⟩

/-- **`bv_dimacs_write` (`root ≠ 0#32`) Header-Move Relocation (`bvPostMarkCfg`):**
Executes `bv_dimacs_write_bytes_at_wp` on both placements, returning identical `ret : Bool`,
`MemRel bvPostMarkCfg ρ₁ ρ₂ m₁' m₂'`, and on `ret = true` identical DIMACS bytes `dbs`, identical
buffer offset `(hdr_i'.dimacs_start - ρ_i.base 2).toNat`, and byte-identical `[work_base+128,
dimacs_start)` scalar prefix bytes. -/
public theorem bv_dimacs_write_reloc {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair bvPostMarkCfg ρ₁ ρ₂) (hsz1 : ρ₁.size 1 = 128)
    {m₁ m₂ : Mem 64} (hm : MemRel bvPostMarkCfg ρ₁ ρ₂ m₁ m₂)
    {progBytes marks : List UInt8} {aigPtr₁ marksPtr₁ : BitVec 64} {hdr₁ : BVHdrState}
    {g : Aig} {aigUsed : List (BitVec 64)} {root : BitVec 32}
    (hrt0 : root ≠ 0#32)
    (hp_len : progBytes.length ≤ ρ₁.size 0)
    (hwe : hdr₁.work_end = ρ₁.base 2 + BitVec.ofNat 64 (ρ₁.size 2))
    (hap : hdr₁.aig_ptr = aigPtr₁) (hmp : hdr₁.marks_ptr = marksPtr₁)
    (haig_ge : (ρ₁.base 2).toNat ≤ aigPtr₁.toNat)
    (hmptr : marksPtr₁ = aigPtr₁ + BitVec.ofNat 64 (8 * aigUsed.length))
    (haig_end : aigPtr₁.toNat + 8 * aigUsed.length + marks.length ≤ (ρ₁.base 2).toNat + ρ₁.size 2)
    (hwf : g.Wf) (hnum : hdr₁.num_atoms.toNat = g.A)
    (hlen : hdr₁.aig_len.toNat = g.A + 1 + g.nodes.size)
    (hbd : hdr₁.aig_len.toNat < bvDimacsBound)
    (haig_w : AigWordsMatch g aigUsed) (haig_l : aigUsed.length = hdr₁.aig_len.toNat)
    (hms_l : marks.length = hdr₁.aig_len.toNat)
    (hroot_lt : (root >>> 1).toNat < hdr₁.aig_len.toNat)
    (hmptr_ne : marksPtr₁ ≠ 0#64)
    (hm1 : (bytes (ρ₁.base 0) progBytes ⋆
      bvCoiMemDataAt (ρ₁.base 1) (ρ₁.base 2) aigPtr₁ marksPtr₁ (ρ₁.size 2)
        hdr₁ aigUsed marks) m₁) :
    let δ₀ := ρ₁.delta ρ₂ 0; let δ₁ := ρ₁.delta ρ₂ 1; let δ₂ := ρ₁.delta ρ₂ 2
    let cnf := Ref.Tseitin.tseitin g (marksToBool marks) (UInt32.ofBitVec root)
    let dbs := encodeDimacs cnf
    ∃ (fuel₁ : Nat) (fuel₂ : Nat) (ret : Bool) (m₁' m₂' : Mem 64) (hdr₁' : BVHdrState),
      let hdr₂' := relocateBVHdr hdr₁' δ₀ δ₁ δ₂
      interpFn bbCoreModule fuel₁ (Tseitin.fns[7]) ⟨ρ₁.base 1, root, ()⟩ m₁ = .ok (ret, ()) m₁' ∧
      interpFn bbCoreModule fuel₂ (Tseitin.fns[7]) ⟨ρ₂.base 1, root, ()⟩ m₂ = .ok (ret, ()) m₂' ∧
      MemRel bvPostMarkCfg ρ₁ ρ₂ m₁' m₂' ∧
      (ret = true →
        ∃ preData : List UInt8,
          ValidDimacsCnf cnf ∧
          hdr₁'.dimacs_start.toNat + dbs.length = (ρ₁.base 2).toNat + ρ₁.size 2 ∧
          hdr₂'.dimacs_start.toNat + dbs.length = (ρ₂.base 2).toNat + ρ₂.size 2 ∧
          hdr₁'.dimacs_len.toNat = dbs.length ∧
          hdr₂'.dimacs_len.toNat = dbs.length ∧
          (ρ₁.base 2).toNat ≤ hdr₁'.dimacs_start.toNat ∧
          (ρ₂.base 2).toNat ≤ hdr₂'.dimacs_start.toNat ∧
          preData.length = hdr₁'.dimacs_start.toNat - (ρ₁.base 2).toNat ∧
          preData.length = hdr₂'.dimacs_start.toNat - (ρ₂.base 2).toNat ∧
          (bytes (ρ₁.base 0) progBytes ⋆ bvHdrMem (ρ₁.base 1) hdr₁' ⋆
            bytes (ρ₁.base 2) preData ⋆ bytes hdr₁'.dimacs_start dbs) m₁' ∧
          (bytes (ρ₂.base 0) progBytes ⋆ bvHdrMem (ρ₂.base 1) hdr₂' ⋆
            bytes (ρ₂.base 2) preData ⋆ bytes hdr₂'.dimacs_start dbs) m₂') ∧
      (ret = false →
        (bytes (ρ₁.base 0) progBytes ⋆ bvHdrMem (ρ₁.base 1) hdr₁' ⋆
          region (ρ₁.base 2) (ρ₁.size 2)) m₁' ∧
        (bytes (ρ₂.base 0) progBytes ⋆ bvHdrMem (ρ₂.base 1) hdr₂' ⋆
          region (ρ₂.base 2) (ρ₂.size 2)) m₂') := by
  intro δ₀ δ₁ δ₂ cnf dbs
  have hN : bvPostMarkCfg.numRegions = 3 := rfl
  have hr2 : 2 < bvPostMarkCfg.numRegions := by rw [hN]; decide
  have hfit1_2 := vp_fit_lt hvp.valid₁ hr2
  have hfit2_2 := vp_fit_lt hvp.valid₂ hr2
  have hsz2 : ρ₂.size 2 = ρ₁.size 2 := (hvp.sameSize 2 hr2).symm
  have hsz2_64 : ρ₁.size 2 ≤ 2 ^ 64 :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hfit1_2)
  have hm1_sep : (region (ρ₁.base 2) (aigPtr₁.toNat - (ρ₁.base 2).toNat) ⋆
      (bytes (ρ₁.base 0) progBytes ⋆ bvHdrMem (ρ₁.base 1) hdr₁ ⋆ array64 aigPtr₁ aigUsed ⋆
       bytes marksPtr₁ marks ⋆
       region (marksPtr₁ + BitVec.ofNat 64 marks.length)
         ((ρ₁.base 2).toNat + ρ₁.size 2 - (marksPtr₁.toNat + marks.length)))) m₁ := by
    unfold bvCoiMemDataAt at hm1; rwa [sep_coi_pull_r1] at hm1
  obtain ⟨preBs, hpre_len, hm1_2⟩ := region_sep_elim hm1_sep
  have hm1_3 : (region (marksPtr₁ + BitVec.ofNat 64 marks.length)
        ((ρ₁.base 2).toNat + ρ₁.size 2 - (marksPtr₁.toNat + marks.length)) ⋆
      (bytes (ρ₁.base 0) progBytes ⋆ bvHdrMem (ρ₁.base 1) hdr₁ ⋆ bytes (ρ₁.base 2) preBs ⋆
       array64 aigPtr₁ aigUsed ⋆ bytes marksPtr₁ marks)) m₁ := by
    dsimp only [bytes] at hm1_2 ⊢; rwa [sep_coi_pull_r2] at hm1_2
  obtain ⟨tailBs, htail_len, hm1_bytes⟩ := region_sep_elim hm1_3
  have hm1_pack : (bytes (ρ₁.base 0) progBytes ⋆ bvHdrMem (ρ₁.base 1) hdr₁ ⋆
      bytes (ρ₁.base 2) preBs ⋆ array64 aigPtr₁ aigUsed ⋆
      bytes marksPtr₁ marks ⋆ bytes (marksPtr₁ + BitVec.ofNat 64 marks.length) tailBs) m₁ := by
    dsimp only [bytes] at hm1_bytes ⊢; rwa [sep_coi_pack_b2] at hm1_bytes
  have hm2_pack := memRel_bvCoiBytes_transfer (Or.inr rfl) hvp hsz1 hm hp_len hpre_len haig_ge
    hmptr htail_len haig_end hm1_pack
  dsimp only at hm2_pack
  let hdr₂ := relocateBVHdr hdr₁ δ₀ δ₁ δ₂
  let aigPtr₂ := aigPtr₁ + δ₂
  let marksPtr₂ := marksPtr₁ + δ₂
  obtain ⟨hptrs, _, _⟩ := memRel_bvHdr_extract (Or.inr rfl) hvp hsz1 hm
    (by rwa [sep_pull_2of6] at hm1_pack)
  obtain ⟨f₁, ret₁, hdr₁', m₁', hr₁, ht₁, hf₁⟩ := bv_dimacs_write_run_one hrt0 hfit1_2 hwe hap hmp
    haig_ge hmptr haig_end hwf hnum hlen hbd haig_w haig_l hms_l hroot_lt hmptr_ne hpre_len
    htail_len hm1_pack
  let oA := aigPtr₁.toNat - (ρ₁.base 2).toNat
  let oM := oA + 8 * aigUsed.length
  have hoM_end : oM + marks.length ≤ ρ₁.size 2 :=
    Nat.le_of_add_le_add_left (a := (ρ₁.base 2).toNat) <| by
      simpa only [oM, oA, ← Nat.add_assoc, Nat.add_sub_of_le haig_ge] using haig_end
  have hoM_le : oM ≤ ρ₁.size 2 := Nat.le_trans (Nat.le_add_right _ _) hoM_end
  have hoA_le : oA ≤ ρ₁.size 2 := Nat.le_trans (Nat.le_add_right _ _) hoM_le
  have haig1_eq : aigPtr₁ = ρ₁.base 2 + BitVec.ofNat 64 oA :=
    bv64_eq_base_add_sub haig_ge aigPtr₁.isLt rfl
  have haig2_eq : aigPtr₂ = ρ₂.base 2 + BitVec.ofNat 64 oA := by
    dsimp only [aigPtr₂]
    rw [haig1_eq, bv64_add_right_comm, show (δ₂ : BitVec 64) = ρ₁.delta ρ₂ 2 from rfl,
      Placement.base_add_delta]
  have haig2_nat : aigPtr₂.toNat = (ρ₂.base 2).toNat + oA := by
    rw [haig2_eq, bv64_add_ofNat_toNat_local
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left (hsz2.symm ▸ hoA_le) _) hfit2_2)]
  have haig2_ge : (ρ₂.base 2).toNat ≤ aigPtr₂.toNat := haig2_nat ▸ Nat.le_add_right _ _
  have hmptr2_eq : marksPtr₂ = aigPtr₂ + BitVec.ofNat 64 (8 * aigUsed.length) := by
    dsimp only [marksPtr₂, aigPtr₂]; rw [hmptr, bv64_add_right_comm]
  have hmptr2_base : marksPtr₂ = ρ₂.base 2 + BitVec.ofNat 64 oM := by
    rw [hmptr2_eq, haig2_eq, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hmptr1_nat : marksPtr₁.toNat = (ρ₁.base 2).toNat + oM := by
    rw [hmptr, haig1_eq, BitVec.add_assoc, ← BitVec.ofNat_add,
      bv64_add_ofNat_toNat_local (Nat.lt_of_le_of_lt (Nat.add_le_add_left hoM_le _) hfit1_2)]
  have hmptr2_nat : marksPtr₂.toNat = (ρ₂.base 2).toNat + oM := by
    rw [hmptr2_base, bv64_add_ofNat_toNat_local
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left (hsz2.symm ▸ hoM_le) _) hfit2_2)]
  have haig2_end : aigPtr₂.toNat + 8 * aigUsed.length + marks.length ≤
      (ρ₂.base 2).toNat + ρ₂.size 2 := by
    rw [haig2_nat, Nat.add_assoc (ρ₂.base 2).toNat, Nat.add_assoc (ρ₂.base 2).toNat]
    exact Nat.add_le_add_left (hsz2.symm ▸ hoM_end) _
  have hpre2_len : preBs.length = aigPtr₂.toNat - (ρ₂.base 2).toNat := by
    rw [hpre_len, haig2_nat, Nat.add_sub_cancel_left]
  have htail1_oM : tailBs.length = ρ₁.size 2 - (oM + marks.length) := by
    rw [htail_len, hmptr1_nat, Nat.add_assoc, Nat.add_sub_add_left]
  have htail2_len : tailBs.length =
      (ρ₂.base 2).toNat + ρ₂.size 2 - (marksPtr₂.toNat + marks.length) := by
    rw [htail1_oM, ← hsz2, hmptr2_nat, Nat.add_assoc (ρ₂.base 2).toNat, Nat.add_sub_add_left]
  have hwe2 : hdr₂.work_end = ρ₂.base 2 + BitVec.ofNat 64 (ρ₂.size 2) := by
    dsimp only [hdr₂, relocateBVHdr]
    rw [hwe, hsz2, bv64_add_right_comm, show (δ₂ : BitVec 64) = ρ₁.delta ρ₂ 2 from rfl,
      Placement.base_add_delta]
  have hap2 : hdr₂.aig_ptr = aigPtr₂ := by dsimp only [hdr₂, relocateBVHdr]; rw [hap]
  have hmp2 : hdr₂.marks_ptr = marksPtr₂ := by
    dsimp only [hdr₂, relocateBVHdr]; rw [hmp, beq_false_of_ne hmptr_ne]; rfl
  have hmptr2_ne : marksPtr₂ ≠ 0#64 := by
    rw [hmptr2_base]
    exact hvp.valid₂.add_ofNat_ne_zero hr2
      (Nat.le_trans (hsz2.symm ▸ hoM_le) (Nat.le_add_right _ _))
  obtain ⟨f₂, ret₂, hdr₂', m₂', hr₂, ht₂, hf₂⟩ := bv_dimacs_write_run_one hrt0 hfit2_2 hwe2
    hap2 hmp2 haig2_ge hmptr2_eq haig2_end hwf hnum hlen hbd haig_w haig_l hms_l hroot_lt
    hmptr2_ne hpre2_len htail2_len hm2_pack
  have hret_eq : ret₁ = ret₂ := by
    cases ret₁ <;> cases ret₂
    · rfl
    · exact False.elim ((hf₁ rfl).1 (ht₂ rfl).1)
    · exact False.elim ((hf₂ rfl).1 (ht₁ rfl).1)
    · rfl
  subst hret_eq
  cases ret₁
  · obtain ⟨_, hhdr1, hm1'⟩ := hf₁ rfl
    obtain ⟨_, hhdr2, hm2'⟩ := hf₂ rfl
    have hhdr2_eq : hdr₂' = relocateBVHdr hdr₁' δ₀ δ₁ δ₂ := by
      rw [hhdr2, hhdr1]; dsimp only [hdr₂, relocateBVHdr]; rw [hmp, beq_false_of_ne hmptr_ne]; rfl
    have hsum_full : preBs.length + 8 * aigUsed.length + marks.length + tailBs.length =
        ρ₁.size 2 := by
      rw [hpre_len, htail1_oM]; exact Nat.add_sub_of_le hoM_end
    have hfit_full : preBs.length + 8 * aigUsed.length + marks.length + tailBs.length ≤ 2 ^ 64 :=
      hsum_full.symm ▸ hsz2_64
    let fullData := preBs ++ bytesOf (t := i64) aigUsed ++ marks ++ tailBs
    have hfull_len : fullData.length = ρ₁.size 2 := by
      have hb64 : (bytesOf (t := i64) aigUsed).length = 8 * aigUsed.length :=
    bytesOf_length (t := i64) aigUsed
      dsimp only [fullData]
      rw [List.length_append, List.length_append, List.length_append, hb64]
      exact hsum_full
    have hb1 : (bytes (ρ₁.base 0) progBytes ⋆ bvHdrMem (ρ₁.base 1) hdr₁' ⋆
        bytes (ρ₁.base 2) fullData) m₁' := by
      have h' := bv_dimacs_join4 (R := emp) (by rw [hpre_len]; exact haig1_eq) hmptr hfit_full
        (by rw [sep_emp]; exact hm1')
      rwa [sep_emp] at h'
    have hb2 : (bytes (ρ₂.base 0) progBytes ⋆ bvHdrMem (ρ₂.base 1) hdr₂' ⋆
        bytes (ρ₂.base 2) fullData) m₂' := by
      have h' := bv_dimacs_join4 (R := emp) (by rw [hpre_len]; exact haig2_eq) hmptr2_eq hfit_full
        (by rw [sep_emp]; exact hm2')
      rwa [sep_emp] at h'
    have hptrs' := bvHdrPtrsValid_dimacs_post hptrs (Or.inr hhdr1) (Or.inl (by rw [hhdr1]))
    have hm_rel' := bv_dimacs_mk_memRel hvp hsz1 hp_len hfull_len hhdr2_eq hptrs' hb1 hb2
    refine ⟨f₁, f₂, false, m₁', m₂', hdr₁', hr₁, hr₂, hm_rel',
      (fun (ht : false = true) => False.elim (by cases ht)), fun _ => ?_⟩
    exact ⟨sep_mono_r (fun _ h => hfull_len ▸ bytes_to_region h) hb1,
      by rw [← hhdr2_eq]; exact sep_mono_r (fun _ h =>
        (hsz2 ▸ hfull_len) ▸ bytes_to_region h) hb2⟩
  · obtain ⟨_, hvalid, hds1, hdl1, hdsm1, hdsd1, hhdr1, hm1'⟩ := ht₁ rfl
    obtain ⟨_, _, hds2, hdl2, _, hdsd2, hhdr2, hm2'⟩ := ht₂ rfl
    obtain ⟨hhdr2_eq, hm_rel', preData, hvalid', hds1', hds2', hdl1', hdl2', hdsd1', hdsd2',
        hpre1', hpre2', hb1', hb2'⟩ :=
      bv_dimacs_write_reloc_true hvp hsz1 hptrs hp_len hmp hmptr hmptr_ne
        haig1_eq haig2_eq hmptr2_eq hmptr1_nat hmptr2_nat hpre_len htail1_oM
        hvalid hds1 hdl1 hdsm1 hdsd1 hhdr1 hm1' hds2 hdl2 hdsd2 hhdr2 hm2'
    exact ⟨f₁, f₂, true, m₁', m₂', hdr₁', hr₁, hr₂, hm_rel',
      fun _ => ⟨preData, hvalid', hds1', hds2', hdl1', hdl2', hdsd1', hdsd2',
        hpre1', hpre2', hb1', hb2'⟩,
      fun hf => by cases hf⟩

/-- `CalleeBoundaryReloc` wrapper for `bv_dimacs_write` (`root ≠ 0#32`) under `bvPostMarkCfg`. -/
public theorem bv_dimacs_write_calleeBoundary {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair bvPostMarkCfg ρ₁ ρ₂) (hsz1 : ρ₁.size 1 = 128) :
    CalleeBoundaryReloc bvPostMarkCfg ρ₁ ρ₂ (bbBoundaryEnv ρ₁) bbCoreModule
      (fun g => if g == "bv_dimacs_write"
        then some ⟨[bvHdrPtr, .scal (.range 1 4294967295 1)], [bvScal]⟩ else none) := by
  refine calleeBoundary_of_fn bbCoreAt_moduleOk.nodup mem_bbCore_dimacsWrite ?_
  intro xs₁ xs₂ m₁ m₂ Q₁ hΓ hargs hm₁₂ fuel₁ r₁ m₁' hr₁
  dsimp only [bbBoundaryEnv] at hΓ
  obtain ⟨progBytes, marks, aigPtr₁, marksPtr₁, hdr₁, gAig, aigUsed, root,
    hxs1, hrt0, hp_len, hwe, hap, hmp, haig_ge, hmptr, haig_end, hwf, hnum, hlen, hbd, haig_w,
    haig_l, hms_l, hrt_lt, hmptr_ne, hm1_b, _⟩ := hΓ.2
  rcases xs₁ with ⟨hp₁, rt₁, ⟨⟩⟩; cases hxs1
  rcases xs₂ with ⟨hp₂, rt₂, ⟨⟩⟩
  obtain ⟨hrel_hp, hrel_rt, _⟩ := hargs
  have hhp2 : hp₂ = ρ₂.base 1 := bvHdrPtr_valRel_base1 hrel_hp
  have hrt2 : root = rt₂ := hrel_rt.1
  subst hhp2; subst hrt2
  obtain ⟨f₁, f₂, ret, m₁_d, m₂_d, _, hr₁_d, hr₂_d, hm_d, _⟩ :=
    bv_dimacs_write_reloc hvp hsz1 hm₁₂ hrt0 hp_len hwe hap hmp haig_ge hmptr haig_end
      hwf hnum hlen hbd haig_w haig_l hms_l hrt_lt hmptr_ne hm1_b
  obtain ⟨rfl, rfl⟩ := interpFn_ok_eq hr₁ hr₁_d
  exact ⟨f₂, (ret, ()), m₂_d, hr₂_d, ⟨⟨rfl, trivial⟩, trivial⟩, hm_d⟩

end LeanQbe.T.Examples.Bitblast.DetReloc
