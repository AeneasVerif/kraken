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
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Arith

/-!
# WP Proof for `fd19_init_ctx` (`Cec/FrontDoor19/Proofs/InitCtx.lean`)

Proves `fd19_init_ctx_wp` (`set_option framecalc.check true`, `<= std3`) using `RegionBytes`
workspace carving/gluing and `c0_header_record_bytes!` (`CecPairDesc.At` / `FdCtx.At`) lenses.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.FrontDoor19.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor.Proofs
open LeanQbe.T.Examples.Cec.FrontDoor19.Src.CheckReset
open LeanQbe.T.Examples.Cec.FrontDoor19.Spec

/-! ## 1. Pure Helpers & Fail-Path Gluing -/

private theorem fdCtxMem_failGlue
    (descPtr cx : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs workPre : List UInt8)
    (R : Mem 64 → Prop)
    (Q : BitVec 64 × PUnit → Mem 64 → Prop)
    (s : FdCtxState) (mF : Mem 64)
    (hCxLo : d.work_ptr.toNat ≤ cx.toNat)
    (hCxHi : cx.toNat + fdCtxBytesNat ≤ d.work_ptr.toNat + d.work_cap.toNat)
    (hWNw : d.work_ptr.toNat + d.work_cap.toNat < 2 ^ 64)
    (hPreLen : workPre.length = cx.toNat - d.work_ptr.toNat)
    (hFail : ∀ workBs' : List UInt8, ∀ m',
      workBs'.length = d.work_cap.toNat →
      (Eq ((toPairDesc d).At descPtr) ⋆ bytesMem d.aig0_ptr aig0Bs ⋆ bytesMem d.aig1_ptr aig1Bs ⋆
        bytesMem d.rmap_ptr rmapBs ⋆ bytesMem d.work_ptr workBs' ⋆ R) m' →
      Q (0#64, PUnit.unit) m')
    (hmF : (fdCtxMem cx s ⋆
      bytesMem d.work_ptr workPre ⋆
      region (cx + BitVec.ofNat 64 fdCtxBytesNat)
        (d.work_ptr.toNat + d.work_cap.toNat - (cx.toNat + fdCtxBytesNat)) ⋆
      Eq ((toPairDesc d).At descPtr) ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
      bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R) mF) :
    Q (0#64, PUnit.unit) mF := by
  have hmReg : (region cx fdCtxBytesNat ⋆
      (bytesMem d.work_ptr workPre ⋆
      region (cx + BitVec.ofNat 64 fdCtxBytesNat)
        (d.work_ptr.toNat + d.work_cap.toNat - (cx.toNat + fdCtxBytesNat)) ⋆
      Eq ((toPairDesc d).At descPtr) ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
      bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R)) mF :=
    sep_mono (P := fdCtxMem cx s) (fun _ h => fdCtxMem_to_region h) (by framecalc using hmF)
  obtain ⟨wBs', hwLen, hwMem⟩ := bytesMem_glue_region_frame
    (wPtr := d.work_ptr) (cx := cx) (sz := fdCtxBytesNat) (wCap := d.work_cap.toNat)
    (workPre := workPre) (m := mF)
    (R := Eq ((toPairDesc d).At descPtr) ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
      bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R)
    hCxLo hCxHi hWNw hPreLen (by framecalc using hmReg)
  exact hFail wBs' mF hwLen (by framecalc using hwMem)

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

/-! ## 2. Stage Sub-Expressions & WP Proofs -/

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
    (d : CecPairDescState) (aig0Bs aig1Bs rmapBs workPre : List UInt8)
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
      (Eq ((toPairDesc d).At descPtr) ⋆ bytesMem d.aig0_ptr aig0Bs ⋆ bytesMem d.aig1_ptr aig1Bs ⋆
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
      (Eq ((toPairDesc d).At descPtr) ⋆ bytesMem d.aig0_ptr aig0Bs ⋆ bytesMem d.aig1_ptr aig1Bs ⋆
        bytesMem d.rmap_ptr rmapBs ⋆
        fdArenaMem s cxPtr cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆ R) m' →
      Q (cxPtr, PUnit.unit) m')
    (m3 : Mem 64)
    (hm3 : (fdCtxMem cx s3 ⋆
      bytesMem d.work_ptr workPre ⋆
      region (cx + BitVec.ofNat 64 fdCtxBytesNat)
        (d.work_ptr.toNat + d.work_cap.toNat - (cx.toNat + fdCtxBytesNat)) ⋆
      Eq ((toPairDesc d).At descPtr) ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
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
            have hOBnd0 : hdr0.O ≤ fdCecMaxOutNat := by rw [← hO0]; exact hOBnd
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
            sym =>
              fcall hSetupLayout using hm4
              tactic =>
                rename_i okS s5 cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 m5 hSOk hSFail
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      have ⟨hNPiM, hNGM, hNOM, hNOutBnd, hMaxN, hCecLen, hCecBsLen,
                          hPiLen, hR1Len, hLn0Len, hOut0Len, hLn1Len, hOut1Len,
                          hm5, hPres, hArenaPtrs⟩ := hSOk ‹okS = true›
                      clear hSOk hSFail hm4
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
                          (Eq ((toPairDesc d).At descPtr) ⋆ R)) m5 := by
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
                                have hHm : (Eq ((toPairDesc d).At descPtr) ⋆
                                    bytesMem d.aig0_ptr aig0Bs ⋆ bytesMem d.aig1_ptr aig1Bs ⋆
                                    bytesMem d.rmap_ptr rmapBs ⋆
                                    fdArenaMem s5 cx cec2Bs piVal r1Latch lnxt0' out0 lnxt1 out1 ⋆
                                    R) m6 := by
                                  rw [hP_a0p', hP_a1p', hP_rmp'] at hm
                                  framecalc using hm
                                exact hOk cx s5 cec2Bs piVal r1Latch lnxt0' out0 lnxt1 out1
                                  hdr0 hdr1 rm ln0 lr0 p20 ln1 lr1 p21 m6 hCxNe0 hInit'
                                  (by rw [hP_p0]; dsimp only [s4]; exact hHdr0)
                                  (by rw [hP_p1]; dsimp only [s4]; exact hHdr1)
                                  hLat0 hLat1 hReset
                                  hP_wp' hP_wc' hP_a0p' hP_a1p' hP_rmp' hHm
                            · ftactic =>
                                clear hCOk hInit hm5'
                                rcases hArenaPtrs with
                                  ⟨hpPi, hpR1, hpLn0, hpOut0, hpLn1, hpOut1, hpEnd⟩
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
                                rw [hP_a0p', hP_a1p', hP_rmp'] at hm
                                obtain ⟨workBs', hWLen', _, hmF2⟩ := fdArenaMem_to_bytesMem
                                  (m := m6)
                                  hCecBsLen hPi5 hR15 hLn05 hOut05 hLn15 hOut15
                                  hpPi hpR1 hpLn0 hpOut0 hpLn1 hpOut1 hpEnd
                                  hHi5 hNw5 hOeq5
                                  (R := Eq ((toPairDesc d).At descPtr) ⋆
                                    bytesMem d.aig0_ptr aig0Bs ⋆ bytesMem d.aig1_ptr aig1Bs ⋆
                                    bytesMem d.rmap_ptr rmapBs ⋆ R)
                                  (by framecalc using hm)
                                rw [hP_wp'] at hmF2
                                rw [hP_wc'] at hWLen'
                                exact hFail workBs' m6 hWLen' (by framecalc using hmF2)
                  · ftactic =>
                      have hmS := hSFail ‹okS = false›
                      clear hSOk hSFail hm4
                      rw [show s4.work_ptr = d.work_ptr from hS3Ptrs.1,
                        show s4.work_cap = d.work_cap from hS3Ptrs.2.1] at hmS
                      exact fdCtxMem_failGlue descPtr cx d aig0Bs aig1Bs rmapBs workPre
                        R Q s5 m5 hCxLo hCxHi hWNw hPreLen hFail (by framecalc using hmS)
        · ftactic =>
            exact fdCtxMem_failGlue descPtr cx d aig0Bs aig1Bs rmapBs workPre
              R Q s4 _ hCxLo hCxHi hWNw hPreLen hFail (by framecalc using hm)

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
    (d : CecPairDescState) (aig0Bs aig1Bs rmapBs workPre : List UInt8)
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
      (Eq ((toPairDesc d).At descPtr) ⋆ bytesMem d.aig0_ptr aig0Bs ⋆ bytesMem d.aig1_ptr aig1Bs ⋆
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
      (Eq ((toPairDesc d).At descPtr) ⋆ bytesMem d.aig0_ptr aig0Bs ⋆ bytesMem d.aig1_ptr aig1Bs ⋆
        bytesMem d.rmap_ptr rmapBs ⋆
        fdArenaMem s cxPtr cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆ R) m' →
      Q (cxPtr, PUnit.unit) m')
    (m2 : Mem 64)
    (hm2 : (fdCtxMem cx s2 ⋆
      bytesMem d.work_ptr workPre ⋆
      region (cx + BitVec.ofNat 64 fdCtxBytesNat)
        (d.work_ptr.toNat + d.work_cap.toNat - (cx.toNat + fdCtxBytesNat)) ⋆
      Eq ((toPairDesc d).At descPtr) ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
      bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R) m2) :
    wp Γ Q X (fd19_init_ctx_mid_expr cx) m2 := by
  unfold fd19_init_ctx_mid_expr
  have failGlue : ∀ (s : FdCtxState) (mF : Mem 64),
      (fdCtxMem cx s ⋆ bytesMem d.work_ptr workPre ⋆
        region (cx + BitVec.ofNat 64 fdCtxBytesNat)
          (d.work_ptr.toNat + d.work_cap.toNat - (cx.toNat + fdCtxBytesNat)) ⋆
        Eq ((toPairDesc d).At descPtr) ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
        bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R) mF →
      Q (0#64, PUnit.unit) mF := fun s mF hmF =>
    fdCtxMem_failGlue descPtr cx d aig0Bs aig1Bs rmapBs workPre
      R Q s mF hCxLo hCxHi hWNw hPreLen hFail hmF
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
            rw [hS2Ptrs.2.2.2.2.1, fdCtxMem_eq_At] at hm3
            sym =>
              fsteps_nogrp
              all_goals try (ftactic =>
                rw [← fdCtxMem_eq_At] at hm3
                exact failGlue _ _ (by framecalc using hm3))
              tactic =>
                rw [← fdCtxMem_eq_At] at hm3
                have hm3' : (fdCtxMem cx s3 ⋆ bytesMem d.work_ptr workPre ⋆
                    region (cx + BitVec.ofNat 64 fdCtxBytesNat)
                      (d.work_ptr.toNat + d.work_cap.toNat - (cx.toNat + fdCtxBytesNat)) ⋆
                    Eq ((toPairDesc d).At descPtr) ⋆
                    bytesMem d.aig0_ptr aig0Bs ⋆ bytesMem d.aig1_ptr aig1Bs ⋆
                    bytesMem d.rmap_ptr rmapBs ⋆ R) m3 := by
                  framecalc using hm3
                clear hm3
                have hIeq : s3.I0 = s3.I1 := ‹_›
                have hOeq : s3.O0 = s3.O1 := ‹_›
                have hOBnd : s3.O0.toNat ≤ 65536 := by
                  have hNlt : ¬ (65536#32 : BitVec 32) < s3.O0 := ‹_›
                  rw [BitVec.lt_def, show (65536#32 : BitVec 32).toNat = 65536 from rfl] at hNlt
                  omega
                have ⟨_, _, _, _, _, _, _, hPos1Le, _⟩ := parseAigerHdr19_props hHdr1
                have hPos1 : s3.pos1.toNat = pos1 := by
                  change (BitVec.ofNat 64 pos1).toNat = pos1
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                exact fd19_init_ctx_tail_wp Γ hScanRmap hSetupLayout hCheckResets
                  descPtr cx Q X d aig0Bs aig1Bs rmapBs workPre R s3 hdr0 hdr1
                  hA0Len hA1Len hRmLen hCxNe0 hCxLo hCxHi hWNe0 hWAlign hWNw hPreLen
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
  simp only [cecPairDescMem_eq_At] at hm hFail hOk
  sym =>
    fsteps_nogrp
    all_goals try (ftactic => exact hFail workBs m hWCap hm)
    tactic =>
      have hWNe0 : d.work_ptr ≠ 0#64 := ‹_›
      have hWAlign : d.work_ptr.toNat % 8 = 0 := bv64_mod8_zero_of_and7 ‹_›
      have hWCapGe : 200 ≤ d.work_cap.toNat := by
        have h : ¬ d.work_cap < 200#64 := ‹_›
        rw [BitVec.lt_def, show (200#64 : BitVec 64).toNat = 200 from rfl] at h
        omega
      have hWNw : d.work_ptr.toNat + d.work_cap.toNat < 2 ^ 64 :=
        bv64_no_wrap_of_not_lt ‹_›
      let wEnd := d.work_ptr + d.work_cap
      let alignedEnd := wEnd &&& 0xFFFFFFFFFFFFFFF8#64
      let cx := alignedEnd - 200#64
      have hWEndEq : wEnd.toNat = d.work_ptr.toNat + d.work_cap.toNat := by
        dsimp only [wEnd]; rw [BitVec.toNat_add, Nat.mod_eq_of_lt hWNw]
      have hAlLe : alignedEnd.toNat ≤ d.work_ptr.toNat + d.work_cap.toNat := by
        rw [← hWEndEq]; exact bv64_and_f8_le _
      have hW200 : (d.work_ptr + 200#64).toNat = d.work_ptr.toNat + 200 := by
        rw [BitVec.toNat_add, show (200#64 : BitVec 64).toNat = 200 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hAlGe : d.work_ptr.toNat + 200 ≤ alignedEnd.toNat := by
        have h1 : ¬ alignedEnd < d.work_ptr + 200#64 := ‹_›
        rw [BitVec.lt_def, hW200] at h1; omega
      have hCxEq : cx.toNat = alignedEnd.toNat - 200 := by
        dsimp only [cx]
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
          rw [show (200#64 : BitVec 64).toNat = 200 from rfl]; omega))]
        rfl
      have hCxLo : d.work_ptr.toNat ≤ cx.toNat := by omega
      have hCxHi : cx.toNat + fdCtxBytesNat ≤ d.work_ptr.toNat + d.work_cap.toNat := by
        unfold fdCtxBytesNat; omega
      have hA0Ne0 : d.aig0_ptr ≠ 0#64 := ‹_›
      have hA1Ne0 : d.aig1_ptr ≠ 0#64 := ‹_›
      have hA0Nw : d.aig0_ptr.toNat + d.aig0_len.toNat < 2 ^ 64 :=
        bv64_no_wrap_of_not_lt ‹_›
      have hA1Nw : d.aig1_ptr.toNat + d.aig1_len.toNat < 2 ^ 64 :=
        bv64_no_wrap_of_not_lt ‹_›
      have hCxNe0 : cx ≠ 0#64 := by
        intro h; apply hWNe0; apply BitVec.eq_of_toNat_eq
        have hcx0 : cx.toNat = 0 := by rw [h]; rfl
        change d.work_ptr.toNat = 0; omega
      let P_rm : PUnit → Mem 64 → Prop := fun () m' =>
        m' = m ∧ (d.rmap_len ≠ 0#64 → d.rmap_ptr ≠ 0#64 ∧
          d.rmap_ptr.toNat + d.rmap_len.toNat < 2 ^ 64)
      refine wp_join_group (ts := []) P_rm ?_ (fun _ _ => by
        sym =>
          fsteps_nogrp
          all_goals try (ftactic => exact hFail workBs m hWCap hm)
          · ftactic =>
              exact ⟨rfl, fun _ => ⟨‹¬ d.rmap_ptr = 0#64›, bv64_no_wrap_of_not_lt ‹_›⟩⟩
          · ftactic => exact ⟨rfl, fun hRm => absurd ‹d.rmap_len = 0#64› hRm⟩)
      rintro _ ⟨⟩ m0 ⟨hmEq, hRmOk⟩
      subst hmEq
      let preLen := cx.toNat - d.work_ptr.toNat
      let workPre := workBs.take preLen
      have hPreLen : workPre.length = preLen := by simp [workPre, preLen]; omega
      have hPostLen : (workBs.drop (preLen + fdCtxBytesNat)).length =
          d.work_ptr.toNat + d.work_cap.toNat - (cx.toNat + fdCtxBytesNat) := by
        simp [preLen, hWCap]; omega
      have hmCarve := bytesMem_carve_region_frame (wPtr := d.work_ptr) (cx := cx)
        (workBs := workBs) (sz := fdCtxBytesNat) (m := m0)
        (R := Eq ((toPairDesc d).At descPtr) ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
          bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R)
        hCxLo (by omega) (by omega) (by framecalc using hm)
      have hmTailReg : (region cx fdCtxBytesNat ⋆
          (bytesMem d.work_ptr workPre ⋆
          region (cx + BitVec.ofNat 64 fdCtxBytesNat)
            (d.work_ptr.toNat + d.work_cap.toNat - (cx.toNat + fdCtxBytesNat)) ⋆
          Eq ((toPairDesc d).At descPtr) ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
          bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R)) m0 := by
        have hmSwap : (bytesMem (cx + BitVec.ofNat 64 fdCtxBytesNat)
            (workBs.drop (preLen + fdCtxBytesNat)) ⋆
            (region cx fdCtxBytesNat ⋆ bytesMem d.work_ptr workPre ⋆
            Eq ((toPairDesc d).At descPtr) ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
            bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R)) m0 := by
          framecalc using hmCarve
        have hmR : (region (cx + BitVec.ofNat 64 fdCtxBytesNat)
              (d.work_ptr.toNat + d.work_cap.toNat - (cx.toNat + fdCtxBytesNat)) ⋆
            (region cx fdCtxBytesNat ⋆ bytesMem d.work_ptr workPre ⋆
            Eq ((toPairDesc d).At descPtr) ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
            bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R)) m0 :=
          sep_mono (fun _ h => bytesMem_to_region_len hPostLen (by omega) h) hmSwap
        framecalc using hmR
      obtain ⟨s0, hmCx⟩ := region_to_fdCtxMem_frame hmTailReg
      clear hm hmCarve hmTailReg
      rw [fdCtxMem_eq_At] at hmCx
      let s1 : FdCtxState :=
        { s0 with
          aig0_ptr := d.aig0_ptr, aig0_len := d.aig0_len, pos0 := 0#64,
          aig1_ptr := d.aig1_ptr, aig1_len := d.aig1_len, pos1 := 0#64,
          rmap_ptr := d.rmap_ptr, rmap_len := d.rmap_len,
          work_ptr := d.work_ptr, work_cap := d.work_cap }
      sym =>
        fsteps_nogrp
        tactic =>
          rename_i m10 hm10
          have hEq1 :
              ((((((((((toFdCtx s0).set_aig0_ptr d.aig0_ptr).set_aig0_len
                d.aig0_len).set_pos0 0#64).set_aig1_ptr d.aig1_ptr).set_aig1_len
                  d.aig1_len).set_pos1 0#64).set_rmap_ptr d.rmap_ptr).set_rmap_len
                    d.rmap_len).set_work_ptr d.work_ptr).set_work_cap d.work_cap =
              toFdCtx s1 := rfl
          rw [hEq1] at hm10
          have hmS1 : (fdCtxMem cx s1 ⋆
              bytesMem d.work_ptr workPre ⋆
              region (cx + BitVec.ofNat 64 fdCtxBytesNat)
                (d.work_ptr.toNat + d.work_cap.toNat - (cx.toNat + fdCtxBytesNat)) ⋆
              Eq ((toPairDesc d).At descPtr) ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
              bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R) m10 := by
            rw [fdCtxMem_eq_At]; framecalc using hm10
          clear hm10 hmCx
          sym =>
            fcall hParseHdr using hmS1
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
                      { s1 with
                        pos0 := BitVec.ofNat 64 pos0,
                        M0 := BitVec.ofNat 32 hdr0.M, I0 := BitVec.ofNat 32 hdr0.I,
                        L0 := BitVec.ofNat 32 hdr0.L, O0 := BitVec.ofNat 32 hdr0.O,
                        A0 := BitVec.ofNat 32 hdr0.A }
                    have hm2' : (fdCtxMem cx s2 ⋆
                        bytesMem d.work_ptr workPre ⋆
                        region (cx + BitVec.ofNat 64 fdCtxBytesNat)
                          (d.work_ptr.toNat + d.work_cap.toNat - (cx.toNat + fdCtxBytesNat)) ⋆
                        Eq ((toPairDesc d).At descPtr) ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
                        bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆ R) m2 := by
                      framecalc using hm2
                    clear hm2
                    have ⟨_, _, _, _, _, _, _, hPos0Le, _⟩ := parseAigerHdr19_props hHdr0
                    have hPos0 : s2.pos0.toNat = pos0 := by
                      change (BitVec.ofNat 64 pos0).toNat = pos0
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                    exact fd19_init_ctx_mid_wp Γ hParseHdr hScanRmap hSetupLayout hCheckResets
                      descPtr cx Q X d aig0Bs aig1Bs rmapBs workPre R s2 hdr0
                      hA0Len hA1Len hRmLen hCxNe0 hCxLo hCxHi hWNe0 hWAlign hWNw
                      hPreLen hRmOk hA0Ne0 hA0Nw hA1Ne0 hA1Nw
                      (by rwa [hPos0]) hC0
                      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                      ⟨rfl, rfl, rfl, rfl, rfl⟩ hFail hOk m2 hm2'
                · ftactic =>
                    exact fdCtxMem_failGlue descPtr cx d aig0Bs aig1Bs rmapBs workPre
                      R Q s2 _ hCxLo hCxHi hWNw hPreLen hFail (by framecalc using hm)

end LeanQbe.T.Examples.Cec.FrontDoor19.Proofs
