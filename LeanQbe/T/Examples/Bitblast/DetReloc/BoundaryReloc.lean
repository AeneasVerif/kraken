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
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import Kraken.Separation
import Kraken.Mem

/-!
# Bitblast Boundary Phase Relocation (`Bitblast.DetReloc.BoundaryReloc`)

Header-move relocation & `CalleeBoundaryReloc` proofs for `bv_eval_program` (`bvPreMarkCfg`),
`bv_coi_mark` (`bvPostMarkCfg`), and `bv_dimacs_write` (`root ≠ 0#32`, `bvPostMarkCfg`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.DetReloc

open Std Std.ExtHashMap Std.Sat Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.ProofKit
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Src.Full
open LeanQbe.T.Examples.Bitblast.Src.Split
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Tseitin
open LeanQbe.T.Examples.Bitblast.Spec.Driver
open LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Proofs.Driver
open LeanQbe.T.Examples.Bitblast.Proofs.Tseitin

public section

private theorem bvHdrPtr_valRel_base1 {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {hp₂ : BitVec 64}
    (h : ValRel cfg ρ₁ ρ₂ bvHdrPtr i64 (ρ₁.base 1) hp₂) : hp₂ = ρ₂.base 1 := by
  simp only [bvHdrPtr, ValRel] at h
  obtain ⟨_, off, _, hle0, _, _, h1, h2⟩ := h
  have hoff0 : off = 0 := Nat.le_zero.mp hle0
  subst hoff0
  have h0 : ρ₁.base 1 + BitVec.ofNat 64 0 = ρ₁.base 1 := by simp
  rw [h0] at h1
  have hd : hp₂ = ρ₁.base 1 + ρ₁.delta ρ₂ 1 := by
    rw [h2, ← h1, BitVec.add_zero, Placement.base_add_delta]
  rw [hd, Placement.base_add_delta]

private theorem bvHdrPtr_base1_valRel {cfg : RelocCfg} (h1 : 1 < cfg.numRegions)
    (ρ₁ ρ₂ : Placement) : ValRel cfg ρ₁ ρ₂ bvHdrPtr i64 (ρ₁.base 1) (ρ₂.base 1) := by
  simp only [bvHdrPtr, ValRel]
  refine ⟨h1, 0, Nat.le_refl 0, Nat.le_refl 0, ⟨0, rfl⟩, by omega, ?_, ?_⟩ <;> simp

/-- Region-aligned specification environment for `CalleeBoundaryReloc` proofs of `bv_eval_program`,
`bv_coi_mark`, and `bv_dimacs_write`. -/
@[expose] def bbBoundaryEnv (ρ : Placement) : Env :=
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

@[expose] def bvEvalProgramFn : Fn :=
  ⟨"bv_eval_program", [i64], [.bool], Driver.bv_eval_program_body⟩

theorem bvEvalProgramFn_eq : Driver.fns[4] = bvEvalProgramFn := rfl

/-- **`bv_eval_program` Header-Move Relocation (`bvPreMarkCfg`):**
Synchronizes `bv_eval_program` across any two valid placements `ρ₁, ρ₂`, returning identical
`ret : Bool` and `MemRel bvPreMarkCfg ρ₁ ρ₂ m₁' m₂'`, plus transferred `BVWorkspaceOkGen` and
(`ret = true`) `BlastEvalInvGen`. -/
theorem bv_eval_program_reloc {ρ₁ ρ₂ : Placement}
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
  have hN : bvPreMarkCfg.numRegions = 3 := rfl
  have htr : ([bvHdrPtr] : List RKind).all RKind.isTransitive = true := rfl
  have htr_r : ([bvScal] : List RKind).all RKind.isTransitive = true := rfl
  have hspec_at : ∀ (ρ : Placement) (args : Tup Val [i64]) (m : Mem 64),
      ValidPlacement bvPreMarkCfg ρ →
      (∀ r < bvPreMarkCfg.numRegions, ρ₁.size r = ρ.size r) →
      TupValRel bvPreMarkCfg ρ₁ ρ [bvHdrPtr] [i64] ⟨ρ₁.base 1, ()⟩ args →
      MemRel bvPreMarkCfg ρ₁ ρ m₁ m →
      ∃ Q, bbCoreAtEnv "bv_eval_program" [i64] [.bool] args m Q (fun _ _ _ _ => False) := by
    intro ρ ⟨hp, ⟨⟩⟩ m hV hsz' ⟨hrel_hp, _⟩ hm_r
    have hvp_r : ValidPair bvPreMarkCfg ρ₁ ρ := ⟨hvp.valid₁, hV, hsz'⟩
    have hhp_eq : hp = ρ.base 1 := bvHdrPtr_valRel_base1 hrel_hp
    subst hhp_eq
    obtain ⟨hinv_r, hm_r'⟩ := memRel_bvBlast_transfer (Or.inl rfl) hvp_r hsz1 hm_r hp_len
      hc1_wb hc1_av hc1_le hinv1 hm1
    let cfg_ρ := relocateBVWorkspaceCfg cfg₁ (ρ₁.delta ρ 2)
    let hdr_ρ := relocateBVHdr hdr₁ (ρ₁.delta ρ 0) (ρ₁.delta ρ 1) (ρ₁.delta ρ 2)
    have hoom_ρ : hdr_ρ.oom = 0#32 := hoom1
    refine ⟨_, (env_ofModule_bbCore_has_row
      (e := ⟨"bv_eval_program", [i64], [.bool], bvEvalProgramAtSpec, true⟩)
      (by simp [bbCoreSpecTable, bbDriverAtSpecs]) bvEvalProgramAtSpec_xfree
      ⟨ρ.base 1, ()⟩ m (fun _ _ => True) _ ⟨cfg_ρ, ρ.base 0, progBytes, vars, cwords, nodes, prog,
        hdr_ρ, g, ab, so, aw, ht, lp, emp, trivial, hoom_ρ, hinv_r, by framecalc using hm_r',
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
    (env_ofModule_bbCore_has_row
      (e := ⟨"bv_eval_program", [i64], [.bool], bvEvalProgramAtSpec, true⟩)
      (by simp [bbCoreSpecTable, bbDriverAtSpecs]) bvEvalProgramAtSpec_xfree
      ⟨ρ₁.base 1, ()⟩ m₁ P1 _ ⟨cfg₁, ρ₁.base 0, progBytes, vars, cwords, nodes, prog, hdr₁, g,
        ab, so, aw, ht, lp, emp, trivial, hoom1, hinv1, by framecalc using hm1,
        fun ret hdr' g' so' aw' ht' lp' m' hok haig hg hrt hret _ hm' =>
          ⟨hdr', g', so', aw', ht', lp', hok, haig, hg, hrt, hret, by framecalc using hm'⟩⟩).2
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
  have haig2' : AigInv (relocateBVHdr hdr₁' (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1) (ρ₁.delta ρ₂ 2))
      g' aw' ht' :=
    { haig1' with }
  refine ⟨fuel, ret, m₁', m₂', hr₁', hr₂, hm'_rel, hdr₁', g', so', aw', ht', lp',
    hok1', hok2', haig1', haig2', hg_le, hrt_eq, ?_, hm1', hm2'⟩
  intro hrt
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
  rcases xs₁ with ⟨hp₁, ⟨⟩⟩
  cases hxs1
  rcases xs₂ with ⟨hp₂, ⟨⟩⟩
  obtain ⟨hrel_hp, _⟩ := hargs
  have hhp2 : hp₂ = ρ₂.base 1 := bvHdrPtr_valRel_base1 hrel_hp
  subst hhp2
  obtain ⟨f, ret, m₁_d, m₂_d, hr₁_d, hr₂_d, hm_d, _⟩ :=
    bv_eval_program_reloc hvp hsz1 hfit hm₁₂ hp_len hc1_wb hc1_av hc1_le hoom1 hinv1 hm1_b
  obtain ⟨rfl, rfl⟩ := interpFn_ok_eq hr₁ hr₁_d
  refine ⟨f, (ret, ()), m₂_d, hr₂_d, ?_, hm_d⟩
  exact ⟨⟨rfl, trivial⟩, trivial⟩

/-- `CalleeBoundaryReloc` wrapper for `bv_eval_program` under `bvPreMarkCfg`. -/
theorem bv_eval_program_calleeBoundary {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair bvPreMarkCfg ρ₁ ρ₂) (hsz1 : ρ₁.size 1 = 128)
    (hfit : RelocMidFit bvPreMarkCfg ρ₁) :
    CalleeBoundaryReloc bvPreMarkCfg ρ₁ ρ₂ (bbBoundaryEnv ρ₁) bbCoreModule
      (fun g => if g == "bv_eval_program" then some ⟨[bvHdrPtr], [bvScal]⟩ else none) :=
  calleeBoundary_of_fn bbCoreAt_moduleOk.nodup mem_bbCore_evalProgram
    (fun xs₁ xs₂ m₁ m₂ Q₁ hΓ hargs hm₁₂ fuel₁ r₁ m₁' hr₁ =>
      bv_eval_program_calleeBoundary_aux hvp hsz1 hfit _ bvEvalProgramFn_eq
        xs₁ xs₂ m₁ m₂ Q₁ _ hΓ hargs hm₁₂ fuel₁ r₁ m₁' hr₁)

/-- **`bv_coi_mark` Header-Move Relocation (`bvPostMarkCfg`):**
Synchronizes `bv_coi_mark` across any two valid placements `ρ₁, ρ₂`, returning identical
`marks1` (`marksToBool marks1 = coiMark g (UInt32.ofBitVec root)`), `MemRel bvPostMarkCfg`, and
relocated `bvCoiMemDataAt`. -/
theorem bv_coi_mark_reloc {ρ₁ ρ₂ : Placement}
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
  let oA := aigPtr₁.toNat - (ρ₁.base 2).toNat
  have hfit1_2 := hvp.valid₁.fits 2 hr2
  have haig1_eq : aigPtr₁ = ρ₁.base 2 + BitVec.ofNat 64 oA := by
    apply BitVec.eq_of_toNat_eq
    rw [bv64_add_ofNat_toNat_local (by omega)]; omega
  let oM := oA + 8 * aigUsed.length
  have hmptr1_eq : marksPtr₁ = ρ₁.base 2 + BitVec.ofNat 64 oM := by
    rw [hmptr, haig1_eq, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hspec_at : ∀ (ρ : Placement) (args : Tup Val [i64, i32]) (m : Mem 64),
      ValidPlacement bvPostMarkCfg ρ →
      (∀ r < bvPostMarkCfg.numRegions, ρ₁.size r = ρ.size r) →
      TupValRel bvPostMarkCfg ρ₁ ρ [bvHdrPtr, bvScal] [i64, i32] ⟨ρ₁.base 1, root, ()⟩ args →
      MemRel bvPostMarkCfg ρ₁ ρ m₁ m →
      ∃ Q, bbCoreAtEnv "bv_coi_mark" [i64, i32] [] args m Q (fun _ _ _ _ => False) := by
    intro ρ ⟨hp, rt, ⟨⟩⟩ m hV hsz' ⟨hrel_hp, hrel_rt, _⟩ hm_r
    have hvp_r : ValidPair bvPostMarkCfg ρ₁ ρ := ⟨hvp.valid₁, hV, hsz'⟩
    have hhp_eq : hp = ρ.base 1 := bvHdrPtr_valRel_base1 hrel_hp
    have hrt_eq : root = rt := by simp only [ValRel] at hrel_rt; exact hrel_rt.1
    subst hhp_eq; subst hrt_eq
    have htr_m := memRel_bvCoi_transfer (Or.inr rfl) hvp_r hsz1 hm_r hp_len haig_ge hmptr
      haig_end hm1
    dsimp only at htr_m
    let hdr_ρ := relocateBVHdr hdr₁ (ρ₁.delta ρ 0) (ρ₁.delta ρ 1) (ρ₁.delta ρ 2)
    have hsz_r2 : ρ.size 2 = ρ₁.size 2 := (hsz' 2 hr2).symm
    have hmptr_ρ : marksPtr₁ + ρ₁.delta ρ 2 = ρ.base 2 + BitVec.ofNat 64 oM := by
      rw [hmptr1_eq, bv64_add_right_comm, Placement.base_add_delta]
    have hmp_ρ_ne : hdr_ρ.marks_ptr ≠ 0#64 := by
      have : hdr_ρ.marks_ptr = marksPtr₁ + ρ₁.delta ρ 2 := by
        dsimp only [hdr_ρ, relocateBVHdr]; rw [hmp, beq_false_of_ne hmptr_ne]; rfl
      rw [this, hmptr_ρ]
      exact hV.add_ofNat_ne_zero (r := 2) hr2 (by omega)
    have hmp_ρ_fit : hdr_ρ.marks_ptr.toNat + marks0.length < 2 ^ 64 := by
      have : hdr_ρ.marks_ptr = marksPtr₁ + ρ₁.delta ρ 2 := by
        dsimp only [hdr_ρ, relocateBVHdr]; rw [hmp, beq_false_of_ne hmptr_ne]; rfl
      rw [this, hmptr_ρ, hV.add_ofNat_toNat (r := 2) hr2 (by omega)]
      have hf2 := hV.fits 2 hr2; omega
    have hap_ρ : hdr_ρ.aig_ptr = aigPtr₁ + ρ₁.delta ρ 2 := by
      dsimp only [hdr_ρ, relocateBVHdr]; rw [hap]
    have hmp_ρ : hdr_ρ.marks_ptr = marksPtr₁ + ρ₁.delta ρ 2 := by
      dsimp only [hdr_ρ, relocateBVHdr]; rw [hmp, beq_false_of_ne hmptr_ne]; rfl
    have hm_split : (bvHdrMem (ρ.base 1) hdr_ρ ⋆ array64 hdr_ρ.aig_ptr aigUsed ⋆
        bytes hdr_ρ.marks_ptr marks0 ⋆
        (bytes (ρ.base 0) progBytes ⋆
         region (ρ.base 2) ((aigPtr₁ + ρ₁.delta ρ 2).toNat - (ρ.base 2).toNat) ⋆
         region ((marksPtr₁ + ρ₁.delta ρ 2) + BitVec.ofNat 64 marks0.length)
           ((ρ.base 2).toNat + ρ.size 2 -
             ((marksPtr₁ + ρ₁.delta ρ 2).toNat + marks0.length)))) m := by
      unfold bvCoiMemDataAt at htr_m
      rw [hap_ρ, hmp_ρ]
      framecalc using htr_m
    refine ⟨_, (env_ofModule_bbCore_has_row
      (e := ⟨"bv_coi_mark", [i64, i32], [], bvCoiMarkSpec, true⟩)
      (by simp [bbCoreSpecTable, bbTseitinAtSpecs, Spec.Tseitin.specs]) bvCoiMarkSpec_xfree
      ⟨ρ.base 1, root, ()⟩ m (fun _ _ => True) _ ⟨hdr_ρ, g, aigUsed, marks0, _,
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
    unfold bvCoiMemDataAt at hm1; rw [hap, hmp]; framecalc using hm1
  have hmptr1_fit : hdr₁.marks_ptr.toNat + marks0.length < 2 ^ 64 := by
    rw [hmp, hmptr1_eq, hvp.valid₁.add_ofNat_toNat (r := 2) hr2 (by omega)]; omega
  have hQ₁ : bbCoreAtEnv "bv_coi_mark" [i64, i32] [] ⟨ρ₁.base 1, root, ()⟩ m₁ P1
      (fun _ _ _ _ => False) :=
    (env_ofModule_bbCore_has_row
      (e := ⟨"bv_coi_mark", [i64, i32], [], bvCoiMarkSpec, true⟩)
      (by simp [bbCoreSpecTable, bbTseitinAtSpecs, Spec.Tseitin.specs]) bvCoiMarkSpec_xfree
      ⟨ρ₁.base 1, root, ()⟩ m₁ P1 _ ⟨hdr₁, g, aigUsed, marks0, _,
        hwf, hnum, hlen, hbd, haig_w, haig_l, hms_l, hmp ▸ hmptr_ne, hmptr1_fit, hm1_split,
        fun marks1 m' hm1_len hm1_bool hm' => by
          refine ⟨marks1, hm1_len, hm1_bool, ?_⟩
          unfold bvCoiMemDataAt
          rw [hap, hmp] at hm'
          rw [hm1_len, ← hms_l]
          framecalc using hm'⟩).2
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
  have hr₁' : interpFn bbCoreModule fuel Tseitin.fns[0] ⟨ρ₁.base 1, root, ()⟩ m₁ = .ok () m₁' :=
    hr₁
  have hm2' := memRel_bvCoi_transfer (Or.inr rfl) hvp hsz1 hm'_rel hp_len haig_ge hmptr
    (by omega) hm1'
  dsimp only at hm2'
  exact ⟨fuel, m₁', m₂', marks1, hr₁', hr₂, hm'_rel, hm1_len, hm1_bool, hm1', hm2'⟩

/-- `CalleeBoundaryReloc` wrapper for `bv_coi_mark` under `bvPostMarkCfg`. -/
theorem bv_coi_mark_calleeBoundary {ρ₁ ρ₂ : Placement}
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
  rcases xs₁ with ⟨hp₁, rt₁, ⟨⟩⟩
  cases hxs1
  rcases xs₂ with ⟨hp₂, rt₂, ⟨⟩⟩
  obtain ⟨hrel_hp, hrel_rt, _⟩ := hargs
  have hhp2 : hp₂ = ρ₂.base 1 := bvHdrPtr_valRel_base1 hrel_hp
  have hrt2 : root = rt₂ := by simp only [ValRel] at hrel_rt; exact hrel_rt.1
  subst hhp2; subst hrt2
  obtain ⟨f, m₁_d, m₂_d, _, hr₁_d, hr₂_d, hm_d, _⟩ :=
    bv_coi_mark_reloc hvp hsz1 hfit hm₁₂ hp_len haig_ge hmptr haig_end hap hmp hwf hnum hlen hbd
      haig_w haig_l hms_l hmptr_ne hm1_b
  obtain ⟨rfl, rfl⟩ := interpFn_ok_eq hr₁ hr₁_d
  exact ⟨f, (), m₂_d, hr₂_d, trivial, hm_d⟩

private theorem bvHdrPtrsValid_dimacs_post {ρ₁ : Placement}
    {hdr₁ hdr₁' : BVHdrState} (hptrs : BVHdrPtrsValid (.ptr 2 true) ρ₁ hdr₁)
    (heq :
      hdr₁' = { hdr₁ with dimacs_start := hdr₁'.dimacs_start, dimacs_len := hdr₁'.dimacs_len } ∨
      hdr₁' = { hdr₁ with oom := 1#32, dimacs_start := 0#64, dimacs_len := 0#32 })
    (hds : hdr₁'.dimacs_start = 0#64 ∨
      ∃ o ≤ ρ₁.size 2, hdr₁'.dimacs_start = ρ₁.base 2 + BitVec.ofNat 64 o) :
    BVHdrPtrsValid (.ptr 2 true) ρ₁ hdr₁' := by
  rcases heq with h1 | h1 <;> rw [h1]
  · exact {
      wb := hptrs.wb, we := hptrs.we, pp := hptrs.pp, aig := hptrs.aig,
      ht := hptrs.ht, ab := hptrs.ab, so := hptrs.so, lp := hptrs.lp,
      mp := hptrs.mp, ds := h1 ▸ hds }
  · exact {
      wb := hptrs.wb, we := hptrs.we, pp := hptrs.pp, aig := hptrs.aig,
      ht := hptrs.ht, ab := hptrs.ab, so := hptrs.so, lp := hptrs.lp,
      mp := hptrs.mp, ds := Or.inl rfl }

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
    (haig_end : aigPtr₁.toNat + 8 * aigUsed.length + marks.length ≤ (ρ₁.base 2).toNat + ρ₁.size 2)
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
    (hdsm2 : (marksPtr₁ + ρ₁.delta ρ₂ 2).toNat + marks.length ≤ hdr₂'.dimacs_start.toNat)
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
  have hfit1_0 := hvp.valid₁.fits 0 (by rw [hN]; decide)
  have hfit1_2 := hvp.valid₁.fits 2 hr2
  have hfit2_0 := hvp.valid₂.fits 0 (by rw [hN]; decide)
  have hfit2_2 := hvp.valid₂.fits 2 hr2
  have hsz0 : ρ₂.size 0 = ρ₁.size 0 := (hvp.sameSize 0 (by rw [hN]; omega)).symm
  have hsz1_2 : ρ₂.size 1 = 128 := (hvp.sameSize 1 (by rw [hN]; decide)).symm.trans hsz1
  have hsz2 : ρ₂.size 2 = ρ₁.size 2 := (hvp.sameSize 2 hr2).symm
  have hds_off_eq : hdr₁'.dimacs_start.toNat - (ρ₁.base 2).toNat = ρ₁.size 2 - dbs.length := by
    omega
  have hds2_off_eq : hdr₂'.dimacs_start.toNat - (ρ₂.base 2).toNat = ρ₂.size 2 - dbs.length := by
    omega
  have hds2_eq : hdr₂'.dimacs_start = hdr₁'.dimacs_start + δ₂ := by
    have h1 : hdr₁'.dimacs_start = ρ₁.base 2 + BitVec.ofNat 64 (ρ₁.size 2 - dbs.length) := by
      apply BitVec.eq_of_toNat_eq
      rw [bv64_add_ofNat_toNat_local (by omega)]; omega
    have h2 : hdr₂'.dimacs_start = ρ₂.base 2 + BitVec.ofNat 64 (ρ₂.size 2 - dbs.length) := by
      apply BitVec.eq_of_toNat_eq
      rw [bv64_add_ofNat_toNat_local (by omega)]; omega
    rw [h2, hsz2, h1, bv64_add_right_comm, show (δ₂ : BitVec 64) = ρ₁.delta ρ₂ 2 from rfl,
      Placement.base_add_delta]
  have hdl_eq : hdr₂'.dimacs_len = hdr₁'.dimacs_len := by
    apply BitVec.eq_of_toNat_eq; rw [hdl1, hdl2]
  have hhdr2_eq : hdr₂' = hdr₂ := by
    have hds1_ne : hdr₁'.dimacs_start ≠ 0#64 := by
      have h1 : hdr₁'.dimacs_start = ρ₁.base 2 + BitVec.ofNat 64 (ρ₁.size 2 - dbs.length) := by
        apply BitVec.eq_of_toNat_eq
        rw [bv64_add_ofNat_toNat_local (by omega)]; omega
      rw [h1]; exact hvp.valid₁.add_ofNat_ne_zero (r := 2) hr2 (by omega)
    rw [hhdr2]
    dsimp only [hdr₂, relocateBVHdr]
    rw [hhdr1]
    dsimp only
    rw [beq_false_of_ne hds1_ne, hmp, beq_false_of_ne hmptr_ne, hds2_eq, hdl_eq]
    simp only [Bool.false_eq_true, ↓reduceIte]; rfl
  let kTail := hdr₁'.dimacs_start.toNat - (marksPtr₁.toNat + marks.length)
  have hkTail1 : kTail = hdr₁'.dimacs_start.toNat - ((ρ₁.base 2).toNat + oM + marks.length) := by
    dsimp only [kTail]; rw [hmptr1_nat]
  have hkTail2 : hdr₂'.dimacs_start.toNat - (marksPtr₂.toNat + marks.length) = kTail := by
    dsimp only [kTail]; rw [hmptr1_nat, hmptr2_nat]; omega
  let preData := preBs ++ bytesOf (t := i64) aigUsed ++ marks ++ tailBs.take kTail
  have hkTail_le : kTail ≤ tailBs.length := by rw [htail1_oM]; omega
  have hpreData_len1 : preData.length = hdr₁'.dimacs_start.toNat - (ρ₁.base 2).toNat := by
    have hb64 : i64.bytes = 8 := rfl
    dsimp only [preData]
    simp only [List.length_append, bytesOf_length, List.length_take_of_le hkTail_le, hb64]
    rw [hpre2_oA, hkTail1]; omega
  have hpreData_len2 : preData.length = hdr₂'.dimacs_start.toNat - (ρ₂.base 2).toNat := by
    rw [hpreData_len1]; omega
  have hjoin_true : ∀ {ρ : Placement} {ap mp ds : BitVec 64} {hdr' : BVHdrState} {m' : Mem 64},
      ap = ρ.base 2 + BitVec.ofNat 64 oA → mp = ap + BitVec.ofNat 64 (8 * aigUsed.length) →
      preBs.length = oA → ds.toNat - (mp.toNat + marks.length) = kTail →
      kTail ≤ tailBs.length → mp.toNat + marks.length ≤ ds.toNat →
      ds.toNat + dbs.length = (ρ.base 2).toNat + ρ.size 2 →
      8 * aigUsed.length ≤ 2 ^ 64 → ρ.size 2 ≤ 2 ^ 64 →
      (bytes (ρ.base 0) progBytes ⋆ bvHdrMem (ρ.base 1) hdr' ⋆ bytes (ρ.base 2) preBs ⋆
        array64 ap aigUsed ⋆ bytes mp marks ⋆
        bytes (mp + BitVec.ofNat 64 marks.length)
          (tailBs.take (ds.toNat - (mp.toNat + marks.length))) ⋆
        bytes ds dbs) m' →
      (bytes (ρ.base 0) progBytes ⋆ bvHdrMem (ρ.base 1) hdr' ⋆
        bytes (ρ.base 2) preData ⋆ bytes ds dbs) m' := by
    intro ρ ap mp ds hdr' m' hap_e hmp_e hpl hk_eq hk_le hmp_ds hds_end h8 hsz_64 hm'
    rw [hk_eq] at hm'
    have hm_a : (array64 ap aigUsed ⋆ (bytes (ρ.base 0) progBytes ⋆ bvHdrMem (ρ.base 1) hdr' ⋆
        bytes (ρ.base 2) preBs ⋆ bytes mp marks ⋆
        bytes (mp + BitVec.ofNat 64 marks.length) (tailBs.take kTail) ⋆
        bytes ds dbs)) m' := by framecalc using hm'
    have ha : (bytes ap (bytesOf (t := i64) aigUsed) ⋆ (bytes (ρ.base 0) progBytes ⋆
        bvHdrMem (ρ.base 1) hdr' ⋆ bytes (ρ.base 2) preBs ⋆ bytes mp marks ⋆
        bytes (mp + BitVec.ofNat 64 marks.length) (tailBs.take kTail) ⋆
        bytes ds dbs)) m' :=
      sep_mono (fun _ h => (array_eq_bytesOf (t := i64) ap aigUsed h8
        (array64_eq_array ap aigUsed ▸ h)).symm) hm_a
    have ha3 : (bytes mp marks ⋆ bytes (mp + BitVec.ofNat 64 marks.length) (tailBs.take kTail) ⋆
        (bytes (ρ.base 0) progBytes ⋆ bvHdrMem (ρ.base 1) hdr' ⋆ bytes (ρ.base 2) preBs ⋆
          bytes ap (bytesOf (t := i64) aigUsed) ⋆ bytes ds dbs)) m' := by framecalc using ha
    have hj3 := bytes_append_join (a := mp) (xs := marks) (ys := tailBs.take kTail)
      (by rw [List.length_take_of_le hk_le]; omega) ha3
    have hb64 : i64.bytes = 8 := rfl
    have ha2 : (bytes ap (bytesOf (t := i64) aigUsed) ⋆
        bytes (ap + BitVec.ofNat 64 (bytesOf (t := i64) aigUsed).length)
          (marks ++ tailBs.take kTail) ⋆
        (bytes (ρ.base 0) progBytes ⋆ bvHdrMem (ρ.base 1) hdr' ⋆ bytes (ρ.base 2) preBs ⋆
          bytes ds dbs)) m' := by
      rw [bytesOf_length, hb64, ← hmp_e]; framecalc using hj3
    have hj2 := bytes_append_join (a := ap)
      (xs := bytesOf (t := i64) aigUsed) (ys := marks ++ tailBs.take kTail)
      (by rw [bytesOf_length, hb64, List.length_append, List.length_take_of_le hk_le]; omega) ha2
    have ha1 : (bytes (ρ.base 2) preBs ⋆
        bytes (ρ.base 2 + BitVec.ofNat 64 preBs.length)
          (bytesOf (t := i64) aigUsed ++ (marks ++ tailBs.take kTail)) ⋆
        (bytes (ρ.base 0) progBytes ⋆ bvHdrMem (ρ.base 1) hdr' ⋆ bytes ds dbs)) m' := by
      rw [hpl, ← hap_e]; framecalc using hj2
    have hj1 := bytes_append_join (a := ρ.base 2)
      (xs := preBs) (ys := bytesOf (t := i64) aigUsed ++ (marks ++ tailBs.take kTail))
      (by simp [bytesOf_length, hb64, List.length_take_of_le hk_le]; omega) ha1
    dsimp only [preData]; simp only [List.append_assoc] at hj1 ⊢
    framecalc using hj1
  have hb1 := hjoin_true haig1_eq hmptr hpre2_oA rfl hkTail_le hdsm1 hds1
    (by omega) (by omega) hm1'
  have hb2 := hjoin_true haig2_eq hmptr2_eq hpre2_oA hkTail2 hkTail_le hdsm2 hds2
    (by omega) (by omega) hm2'
  have hjoin_all : ∀ {ρ : Placement} {ds : BitVec 64} {hdr' : BVHdrState} {m' : Mem 64},
      ds = ρ.base 2 + BitVec.ofNat 64 preData.length →
      preData.length + dbs.length = ρ.size 2 → ρ.size 2 ≤ 2 ^ 64 →
      (bytes (ρ.base 0) progBytes ⋆ bvHdrMem (ρ.base 1) hdr' ⋆
        bytes (ρ.base 2) preData ⋆ bytes ds dbs) m' →
      (bytes (ρ.base 0) progBytes ⋆ bvHdrMem (ρ.base 1) hdr' ⋆
        bytes (ρ.base 2) (preData ++ dbs)) m' := by
    intro ρ ds hdr' m' hds_e hsl h64 hm'
    have ha0 : (bytes (ρ.base 2) preData ⋆
        bytes (ρ.base 2 + BitVec.ofNat 64 preData.length) dbs ⋆
        (bytes (ρ.base 0) progBytes ⋆ bvHdrMem (ρ.base 1) hdr')) m' := by
      rw [← hds_e]; framecalc using hm'
    have hj := bytes_append_join (a := ρ.base 2) (xs := preData) (ys := dbs) (by omega) ha0
    framecalc using hj
  have hall1 := hjoin_all (by
    apply BitVec.eq_of_toNat_eq; rw [bv64_add_ofNat_toNat_local (by omega), hpreData_len1]; omega)
    (by rw [hpreData_len1]; omega) (by omega) hb1
  have hall2 := hjoin_all (by
    apply BitVec.eq_of_toNat_eq; rw [bv64_add_ofNat_toNat_local (by omega), hpreData_len2]; omega)
    (by rw [hpreData_len2]; omega) (by omega) hb2
  have hall_len : (preData ++ dbs).length = ρ₁.size 2 := by
    rw [List.length_append, hpreData_len1]; omega
  have hptrs' := bvHdrPtrsValid_dimacs_post hptrs (Or.inl hhdr1)
    (Or.inr ⟨ρ₁.size 2 - dbs.length, by omega, by
      apply BitVec.eq_of_toNat_eq; rw [bv64_add_ofNat_toNat_local (by omega)]; omega⟩)
  have hsp1 := regionPart_3way_eq hvp.valid₁ hN
    (fun _ h p hp => bytes_subset_inRegion ⟨0, by simpa using hp_len, by simp⟩ h p hp)
    (fun _ h p hp => bvHdrMem_subset_inRegion (by omega) h p hp)
    (fun _ h p hp => bytes_subset_inRegion ⟨0, by rw [hall_len]; omega, by simp⟩ h p hp) hall1
  have hsp2 := regionPart_3way_eq hvp.valid₂ hN
    (fun _ h p hp => bytes_subset_inRegion ⟨0, by omega, by simp⟩ h p hp)
    (fun _ h p hp => bvHdrMem_subset_inRegion (Nat.le_of_eq hsz1_2.symm) h p hp)
    (fun _ h p hp => bytes_subset_inRegion ⟨0, by rw [hsz2, hall_len]; omega, by simp⟩ h p hp)
    hall2
  obtain ⟨hP1, hH1, hD1, hm1_u, hm1_d0, hm1_d12⟩ := hsp1
  obtain ⟨hP2, hH2, hD2, hm2_u, hm2_d0, hm2_d12⟩ := hsp2
  have hhdr2_rw : hdr₂' = relocateBVHdr hdr₁' δ₀ δ₁ δ₂ := hhdr2_eq
  have hm_rel' : MemRel bvPostMarkCfg ρ₁ ρ₂ m₁' m₂' := by
    refine memRel_mk_3region (Or.inr rfl) hvp hsz1
      (fun p hp => (mem_regionPart_iff hvp.valid₁ (by rw [hN]; decide)).mp hp |>.1)
      (fun p hp => (mem_regionPart_iff hvp.valid₂ (by rw [hN]; decide)).mp hp |>.1)
      (fun p hp => (mem_regionPart_iff hvp.valid₁ (by rw [hN]; decide)).mp hp |>.1)
      (fun p hp => (mem_regionPart_iff hvp.valid₂ (by rw [hN]; decide)).mp hp |>.1)
      ?_ ?_ hptrs'
      (mem_sep_assoc_3 hm1_u hm1_d0 hm1_d12 rfl hH1 rfl)
      (mem_sep_assoc_3 hm2_u hm2_d0 hm2_d12 rfl (hhdr2_rw ▸ hH2) rfl)
    · rw [← hP1, ← hP2]; exact memShift_bytes_same (by omega)
    · rw [← hD1, ← hD2]; exact memShift_bytes_same (by rw [hall_len]; omega)
  refine ⟨hhdr2_eq, hm_rel', preData, hvalid, hds1, ?_, hdl1, ?_, hdsd1, ?_, hpreData_len1, ?_,
    hb1, ?_⟩
  · rw [← hhdr2_eq]; exact hds2
  · rw [← hhdr2_eq]; exact hdl2
  · rw [← hhdr2_eq]; exact hdsd2
  · rw [← hhdr2_eq]; exact hpreData_len2
  · rw [← hhdr2_eq]; exact hb2

/-- **`bv_dimacs_write` (`root ≠ 0#32`) Header-Move Relocation (`bvPostMarkCfg`):**
Executes `bv_dimacs_write_bytes_at_wp` on both placements, returning identical `ret : Bool`,
`MemRel bvPostMarkCfg ρ₁ ρ₂ m₁' m₂'`, and on `ret = true` identical DIMACS bytes `dbs`, identical
buffer offset `(hdr_i'.dimacs_start - ρ_i.base 2).toNat`, and byte-identical `[work_base+128,
dimacs_start)` scalar prefix bytes. -/
theorem bv_dimacs_write_reloc {ρ₁ ρ₂ : Placement}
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
  have hfit1_0 := hvp.valid₁.fits 0 (by rw [hN]; decide)
  have hfit1_2 := hvp.valid₁.fits 2 hr2
  have hfit2_2 := hvp.valid₂.fits 2 hr2
  have hsz0 : ρ₂.size 0 = ρ₁.size 0 := (hvp.sameSize 0 (by rw [hN]; omega)).symm
  have hsz1_2 : ρ₂.size 1 = 128 := by rw [← hvp.sameSize 1 (by rw [hN]; decide), hsz1]
  have hsz2 : ρ₂.size 2 = ρ₁.size 2 := (hvp.sameSize 2 hr2).symm
  have hm1_sep : (region (ρ₁.base 2) (aigPtr₁.toNat - (ρ₁.base 2).toNat) ⋆
      (bytes (ρ₁.base 0) progBytes ⋆ bvHdrMem (ρ₁.base 1) hdr₁ ⋆ array64 aigPtr₁ aigUsed ⋆
       bytes marksPtr₁ marks ⋆
       region (marksPtr₁ + BitVec.ofNat 64 marks.length)
         ((ρ₁.base 2).toNat + ρ₁.size 2 - (marksPtr₁.toNat + marks.length)))) m₁ := by
    unfold bvCoiMemDataAt at hm1; framecalc using hm1
  obtain ⟨preBs, hpre_len, hm1_2⟩ := region_sep_elim hm1_sep
  have hm1_3 : (region (marksPtr₁ + BitVec.ofNat 64 marks.length)
        ((ρ₁.base 2).toNat + ρ₁.size 2 - (marksPtr₁.toNat + marks.length)) ⋆
      (bytes (ρ₁.base 0) progBytes ⋆ bvHdrMem (ρ₁.base 1) hdr₁ ⋆ bytes (ρ₁.base 2) preBs ⋆
       array64 aigPtr₁ aigUsed ⋆ bytes marksPtr₁ marks)) m₁ := by
    framecalc using hm1_2
  obtain ⟨tailBs, htail_len, hm1_bytes⟩ := region_sep_elim hm1_3
  have hm1_pack : (bytes (ρ₁.base 0) progBytes ⋆ bvHdrMem (ρ₁.base 1) hdr₁ ⋆
      bytes (ρ₁.base 2) preBs ⋆ array64 aigPtr₁ aigUsed ⋆
      bytes marksPtr₁ marks ⋆ bytes (marksPtr₁ + BitVec.ofNat 64 marks.length) tailBs) m₁ := by
    framecalc using hm1_bytes
  have hm2_pack := memRel_bvCoiBytes_transfer (Or.inr rfl) hvp hsz1 hm hp_len hpre_len haig_ge
    hmptr htail_len haig_end hm1_pack
  dsimp only at hm2_pack
  let hdr₂ := relocateBVHdr hdr₁ δ₀ δ₁ δ₂
  let aigPtr₂ := aigPtr₁ + δ₂
  let marksPtr₂ := marksPtr₁ + δ₂
  have hm1_hdr : (bvHdrMem (ρ₁.base 1) hdr₁ ⋆
      (bytes (ρ₁.base 0) progBytes ⋆ bytes (ρ₁.base 2) preBs ⋆ array64 aigPtr₁ aigUsed ⋆
       bytes marksPtr₁ marks ⋆ bytes (marksPtr₁ + BitVec.ofNat 64 marks.length) tailBs)) m₁ := by
    framecalc using hm1_pack
  obtain ⟨hptrs, _, _⟩ := memRel_bvHdr_extract (Or.inr rfl) hvp hsz1 hm hm1_hdr
  have hDecLen := env_ofModule_bbCore_has_row
    (e := ⟨"bv_dec_len", [i32], [i64], bvDecLenSpec, true⟩)
    (by simp [bbCoreSpecTable, bbTseitinAtSpecs, Spec.Tseitin.specs]) bvDecLenSpec_xfree
  have hLitBytes := env_ofModule_bbCore_has_row
    (e := ⟨"bv_lit_bytes", [i32], [i64], bvLitBytesSpec, true⟩)
    (by simp [bbCoreSpecTable, bbTseitinAtSpecs, Spec.Tseitin.specs]) bvLitBytesSpec_xfree
  have hWriteLit := env_ofModule_bbCore_has_row
    (e := ⟨"bv_write_lit", [i64, i32], [i64], bvWriteLitSpec, true⟩)
    (by simp [bbCoreSpecTable, bbTseitinAtSpecs, Spec.Tseitin.specs]) bvWriteLitSpec_xfree
  have hWriteHdr := env_ofModule_bbCore_has_row
    (e := ⟨"bv_write_dimacs_hdr", [i64, i32, i32], [i64], bvWriteDimacsHdrSpec, true⟩)
    (by simp [bbCoreSpecTable, bbTseitinAtSpecs, Spec.Tseitin.specs]) bvWriteDimacsHdrSpec_xfree
  have hWriteEnd := env_ofModule_bbCore_has_row
    (e := ⟨"bv_write_clause_end", [i64], [i64], bvWriteClauseEndSpec, true⟩)
    (by simp [bbCoreSpecTable, bbTseitinAtSpecs, Spec.Tseitin.specs]) bvWriteClauseEndSpec_xfree
  have hrun1 : ∃ (f₁ : Nat) (ret₁ : Bool) (hdr₁' : BVHdrState) (m₁' : Mem 64),
      interpFn bbCoreModule f₁ Tseitin.fns[7] ⟨ρ₁.base 1, root, ()⟩ m₁ = .ok (ret₁, ()) m₁' ∧
      (ret₁ = true →
        bvDimacsFits g marks root tailBs.length ∧
        ValidDimacsCnf cnf ∧
        hdr₁'.dimacs_start.toNat + dbs.length = (ρ₁.base 2).toNat + ρ₁.size 2 ∧
        hdr₁'.dimacs_len.toNat = dbs.length ∧
        marksPtr₁.toNat + marks.length ≤ hdr₁'.dimacs_start.toNat ∧
        (ρ₁.base 2).toNat ≤ hdr₁'.dimacs_start.toNat ∧
        hdr₁' = { hdr₁ with dimacs_start := hdr₁'.dimacs_start, dimacs_len := hdr₁'.dimacs_len } ∧
        (bytes (ρ₁.base 0) progBytes ⋆ bvHdrMem (ρ₁.base 1) hdr₁' ⋆ bytes (ρ₁.base 2) preBs ⋆
          array64 aigPtr₁ aigUsed ⋆ bytes marksPtr₁ marks ⋆
          bytes (marksPtr₁ + BitVec.ofNat 64 marks.length)
            (tailBs.take (hdr₁'.dimacs_start.toNat - (marksPtr₁.toNat + marks.length))) ⋆
          bytes hdr₁'.dimacs_start dbs) m₁') ∧
      (ret₁ = false →
        ¬ bvDimacsFits g marks root tailBs.length ∧
        hdr₁' = { hdr₁ with oom := 1#32, dimacs_start := 0#64, dimacs_len := 0#32 } ∧
        (bytes (ρ₁.base 0) progBytes ⋆ bvHdrMem (ρ₁.base 1) hdr₁' ⋆ bytes (ρ₁.base 2) preBs ⋆
          array64 aigPtr₁ aigUsed ⋆ bytes marksPtr₁ marks ⋆
          bytes (marksPtr₁ + BitVec.ofNat 64 marks.length) tailBs) m₁') := by
    let Q1 : Post [.bool] := fun ret m' =>
      ∃ hdr₁' : BVHdrState,
        (ret.1 = true →
          bvDimacsFits g marks root tailBs.length ∧
          ValidDimacsCnf cnf ∧
          hdr₁'.dimacs_start.toNat + dbs.length = (ρ₁.base 2).toNat + ρ₁.size 2 ∧
          hdr₁'.dimacs_len.toNat = dbs.length ∧
          marksPtr₁.toNat + marks.length ≤ hdr₁'.dimacs_start.toNat ∧
          (ρ₁.base 2).toNat ≤ hdr₁'.dimacs_start.toNat ∧
          hdr₁' = { hdr₁ with dimacs_start := hdr₁'.dimacs_start, dimacs_len := hdr₁'.dimacs_len } ∧
          (bytes (ρ₁.base 0) progBytes ⋆ bvHdrMem (ρ₁.base 1) hdr₁' ⋆ bytes (ρ₁.base 2) preBs ⋆
            array64 aigPtr₁ aigUsed ⋆ bytes marksPtr₁ marks ⋆
            bytes (marksPtr₁ + BitVec.ofNat 64 marks.length)
              (tailBs.take (hdr₁'.dimacs_start.toNat - (marksPtr₁.toNat + marks.length))) ⋆
            bytes hdr₁'.dimacs_start dbs) m') ∧
        (ret.1 = false →
          ¬ bvDimacsFits g marks root tailBs.length ∧
          hdr₁' = { hdr₁ with oom := 1#32, dimacs_start := 0#64, dimacs_len := 0#32 } ∧
          (bytes (ρ₁.base 0) progBytes ⋆ bvHdrMem (ρ₁.base 1) hdr₁' ⋆ bytes (ρ₁.base 2) preBs ⋆
            array64 aigPtr₁ aigUsed ⋆ bytes marksPtr₁ marks ⋆
            bytes (marksPtr₁ + BitVec.ofNat 64 marks.length) tailBs) m')
    have hwp1 := bv_dimacs_write_bytes_at_wp (Env.ofModule bbCoreModule bbCoreAtEnv)
      hDecLen hLitBytes hWriteLit hWriteHdr hWriteEnd
      (ρ₁.base 1) (ρ₁.base 2) aigPtr₁ marksPtr₁ (ρ₁.size 2) hdr₁ g aigUsed marks preBs tailBs
      root (bytes (ρ₁.base 0) progBytes) m₁ Q1 (fun _ _ _ _ => False) hrt0 (by omega) hwe hap hmp
      haig_ge hmptr haig_end hwf hnum hlen hbd haig_w haig_l hms_l hroot_lt hmptr_ne hpre_len
      htail_len (by framecalc using hm1_pack) fun ret hdr' m' =>
        ⟨fun hok hfits ⟨hv, hds, hdl, hds_m, hds_d, hhdr, hm'⟩ => by
          subst hok; refine ⟨hdr', fun _ => ⟨hfits, hv, hds, hdl, hds_m, hds_d, hhdr, ?_⟩,
            fun hf => by cases hf⟩
          framecalc using hm',
         fun hf hnf hhdr hm' => by
          cases hf
          have hfalse : ¬ (false : Bool) = true := by decide
          exact ⟨hdr', fun ht => absurd ht hfalse, fun _ => ⟨hnf, hhdr, by framecalc using hm'⟩⟩⟩
    obtain ⟨f₁, ⟨ret₁, ⟨⟩⟩, m₁', hr₁, hdr₁', ht₁, hf₁⟩ :=
      env_ofModule_bbCore_interpFn mem_bbCore_dimacsWrite hwp1
    exact ⟨f₁, ret₁, hdr₁', m₁', hr₁, ht₁, hf₁⟩
  let oA := aigPtr₁.toNat - (ρ₁.base 2).toNat
  have haig1_eq : aigPtr₁ = ρ₁.base 2 + BitVec.ofNat 64 oA := by
    apply BitVec.eq_of_toNat_eq; rw [bv64_add_ofNat_toNat_local (by omega)]; omega
  have haig2_eq : aigPtr₂ = ρ₂.base 2 + BitVec.ofNat 64 oA := by
    dsimp only [aigPtr₂]
    rw [haig1_eq, bv64_add_right_comm, show (δ₂ : BitVec 64) = ρ₁.delta ρ₂ 2 from rfl,
      Placement.base_add_delta]
  have haig2_ge : (ρ₂.base 2).toNat ≤ aigPtr₂.toNat := by
    rw [haig2_eq, bv64_add_ofNat_toNat_local (by omega)]; omega
  have hmptr2_eq : marksPtr₂ = aigPtr₂ + BitVec.ofNat 64 (8 * aigUsed.length) := by
    dsimp only [marksPtr₂, aigPtr₂]; rw [hmptr, bv64_add_right_comm]
  let oM := oA + 8 * aigUsed.length
  have hmptr2_base : marksPtr₂ = ρ₂.base 2 + BitVec.ofNat 64 oM := by
    rw [hmptr2_eq, haig2_eq, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hmptr2_nat : marksPtr₂.toNat = (ρ₂.base 2).toNat + oM := by
    rw [hmptr2_base, bv64_add_ofNat_toNat_local (by omega)]
  have hmptr1_nat : marksPtr₁.toNat = (ρ₁.base 2).toNat + oM := by
    rw [hmptr, haig1_eq, BitVec.add_assoc, ← BitVec.ofNat_add,
      bv64_add_ofNat_toNat_local (by omega)]
  have haig2_end : aigPtr₂.toNat + 8 * aigUsed.length + marks.length ≤
      (ρ₂.base 2).toNat + ρ₂.size 2 := by
    have haig2_nat : aigPtr₂.toNat = (ρ₂.base 2).toNat + oA := by
      rw [haig2_eq, bv64_add_ofNat_toNat_local (by omega)]
    omega
  have hpre2_len : preBs.length = aigPtr₂.toNat - (ρ₂.base 2).toNat := by
    have haig2_nat : aigPtr₂.toNat = (ρ₂.base 2).toNat + oA := by
      rw [haig2_eq, bv64_add_ofNat_toNat_local (by omega)]
    omega
  have htail2_len : tailBs.length =
      (ρ₂.base 2).toNat + ρ₂.size 2 - (marksPtr₂.toNat + marks.length) := by omega
  have hwe2 : hdr₂.work_end = ρ₂.base 2 + BitVec.ofNat 64 (ρ₂.size 2) := by
    dsimp only [hdr₂, relocateBVHdr]
    rw [hwe, hsz2, bv64_add_right_comm, show (δ₂ : BitVec 64) = ρ₁.delta ρ₂ 2 from rfl,
      Placement.base_add_delta]
  have hap2 : hdr₂.aig_ptr = aigPtr₂ := by dsimp only [hdr₂, relocateBVHdr]; rw [hap]
  have hmp2 : hdr₂.marks_ptr = marksPtr₂ := by
    dsimp only [hdr₂, relocateBVHdr]; rw [hmp, beq_false_of_ne hmptr_ne]; rfl
  have hmptr2_ne : marksPtr₂ ≠ 0#64 := by
    rw [hmptr2_base]; exact hvp.valid₂.add_ofNat_ne_zero (r := 2) hr2 (by omega)
  have hrun2 : ∃ (f₂ : Nat) (ret₂ : Bool) (hdr₂' : BVHdrState) (m₂' : Mem 64),
      interpFn bbCoreModule f₂ Tseitin.fns[7] ⟨ρ₂.base 1, root, ()⟩ m₂ = .ok (ret₂, ()) m₂' ∧
      (ret₂ = true →
        bvDimacsFits g marks root tailBs.length ∧
        ValidDimacsCnf cnf ∧
        hdr₂'.dimacs_start.toNat + dbs.length = (ρ₂.base 2).toNat + ρ₂.size 2 ∧
        hdr₂'.dimacs_len.toNat = dbs.length ∧
        marksPtr₂.toNat + marks.length ≤ hdr₂'.dimacs_start.toNat ∧
        (ρ₂.base 2).toNat ≤ hdr₂'.dimacs_start.toNat ∧
        hdr₂' = { hdr₂ with dimacs_start := hdr₂'.dimacs_start, dimacs_len := hdr₂'.dimacs_len } ∧
        (bytes (ρ₂.base 0) progBytes ⋆ bvHdrMem (ρ₂.base 1) hdr₂' ⋆ bytes (ρ₂.base 2) preBs ⋆
          array64 aigPtr₂ aigUsed ⋆ bytes marksPtr₂ marks ⋆
          bytes (marksPtr₂ + BitVec.ofNat 64 marks.length)
            (tailBs.take (hdr₂'.dimacs_start.toNat - (marksPtr₂.toNat + marks.length))) ⋆
          bytes hdr₂'.dimacs_start dbs) m₂') ∧
      (ret₂ = false →
        ¬ bvDimacsFits g marks root tailBs.length ∧
        hdr₂' = { hdr₂ with oom := 1#32, dimacs_start := 0#64, dimacs_len := 0#32 } ∧
        (bytes (ρ₂.base 0) progBytes ⋆ bvHdrMem (ρ₂.base 1) hdr₂' ⋆ bytes (ρ₂.base 2) preBs ⋆
          array64 aigPtr₂ aigUsed ⋆ bytes marksPtr₂ marks ⋆
          bytes (marksPtr₂ + BitVec.ofNat 64 marks.length) tailBs) m₂') := by
    let Q2 : Post [.bool] := fun ret m' =>
      ∃ hdr₂' : BVHdrState,
        (ret.1 = true →
          bvDimacsFits g marks root tailBs.length ∧
          ValidDimacsCnf cnf ∧
          hdr₂'.dimacs_start.toNat + dbs.length = (ρ₂.base 2).toNat + ρ₂.size 2 ∧
          hdr₂'.dimacs_len.toNat = dbs.length ∧
          marksPtr₂.toNat + marks.length ≤ hdr₂'.dimacs_start.toNat ∧
          (ρ₂.base 2).toNat ≤ hdr₂'.dimacs_start.toNat ∧
          hdr₂' = { hdr₂ with dimacs_start := hdr₂'.dimacs_start, dimacs_len := hdr₂'.dimacs_len } ∧
          (bytes (ρ₂.base 0) progBytes ⋆ bvHdrMem (ρ₂.base 1) hdr₂' ⋆ bytes (ρ₂.base 2) preBs ⋆
            array64 aigPtr₂ aigUsed ⋆ bytes marksPtr₂ marks ⋆
            bytes (marksPtr₂ + BitVec.ofNat 64 marks.length)
              (tailBs.take (hdr₂'.dimacs_start.toNat - (marksPtr₂.toNat + marks.length))) ⋆
            bytes hdr₂'.dimacs_start dbs) m') ∧
        (ret.1 = false →
          ¬ bvDimacsFits g marks root tailBs.length ∧
          hdr₂' = { hdr₂ with oom := 1#32, dimacs_start := 0#64, dimacs_len := 0#32 } ∧
          (bytes (ρ₂.base 0) progBytes ⋆ bvHdrMem (ρ₂.base 1) hdr₂' ⋆ bytes (ρ₂.base 2) preBs ⋆
            array64 aigPtr₂ aigUsed ⋆ bytes marksPtr₂ marks ⋆
            bytes (marksPtr₂ + BitVec.ofNat 64 marks.length) tailBs) m')
    have hwp2 := bv_dimacs_write_bytes_at_wp (Env.ofModule bbCoreModule bbCoreAtEnv)
      hDecLen hLitBytes hWriteLit hWriteHdr hWriteEnd
      (ρ₂.base 1) (ρ₂.base 2) aigPtr₂ marksPtr₂ (ρ₂.size 2) hdr₂ g aigUsed marks preBs tailBs
      root (bytes (ρ₂.base 0) progBytes) m₂ Q2 (fun _ _ _ _ => False) hrt0 (by omega) hwe2 hap2 hmp2
      haig2_ge hmptr2_eq haig2_end hwf hnum hlen hbd haig_w haig_l hms_l hroot_lt hmptr2_ne
      hpre2_len htail2_len (by framecalc using hm2_pack) fun ret hdr' m' =>
        ⟨fun hok hfits ⟨hv, hds, hdl, hds_m, hds_d, hhdr, hm'⟩ => by
          subst hok; refine ⟨hdr', fun _ => ⟨hfits, hv, hds, hdl, hds_m, hds_d, hhdr, ?_⟩,
            fun hf => by cases hf⟩
          framecalc using hm',
         fun hf hnf hhdr hm' => by
          cases hf
          have hfalse : ¬ (false : Bool) = true := by decide
          exact ⟨hdr', fun ht => absurd ht hfalse, fun _ => ⟨hnf, hhdr, by framecalc using hm'⟩⟩⟩
    obtain ⟨f₂, ⟨ret₂, ⟨⟩⟩, m₂', hr₂, hdr₂', ht₂, hf₂⟩ :=
      env_ofModule_bbCore_interpFn mem_bbCore_dimacsWrite hwp2
    exact ⟨f₂, ret₂, hdr₂', m₂', hr₂, ht₂, hf₂⟩
  obtain ⟨f₁, ret₁, hdr₁', m₁', hr₁, ht₁, hf₁⟩ := hrun1
  obtain ⟨f₂, ret₂, hdr₂', m₂', hr₂, ht₂, hf₂⟩ := hrun2
  have hret_eq : ret₁ = ret₂ := by
    cases ret₁ <;> cases ret₂
    · rfl
    · exact False.elim ((hf₁ rfl).1 (ht₂ rfl).1)
    · exact False.elim ((hf₂ rfl).1 (ht₁ rfl).1)
    · rfl
  subst hret_eq
  have hjoin_false : ∀ {ρ : Placement} {ap mp : BitVec 64} {hdr' : BVHdrState} {m' : Mem 64},
      ap = ρ.base 2 + BitVec.ofNat 64 oA → mp = ap + BitVec.ofNat 64 (8 * aigUsed.length) →
      preBs.length = oA → tailBs.length = ρ.size 2 - (oM + marks.length) →
      oM + marks.length ≤ ρ.size 2 → 8 * aigUsed.length ≤ 2 ^ 64 → ρ.size 2 ≤ 2 ^ 64 →
      (bytes (ρ.base 0) progBytes ⋆ bvHdrMem (ρ.base 1) hdr' ⋆ bytes (ρ.base 2) preBs ⋆
        array64 ap aigUsed ⋆ bytes mp marks ⋆
        bytes (mp + BitVec.ofNat 64 marks.length) tailBs) m' →
      (bytes (ρ.base 0) progBytes ⋆ bvHdrMem (ρ.base 1) hdr' ⋆
        bytes (ρ.base 2) (preBs ++ bytesOf (t := i64) aigUsed ++ marks ++ tailBs)) m' := by
    intro ρ ap mp hdr' m' hap_e hmp_e hpl htl hoM h8 hsz_64 hm'
    have hm_a : (array64 ap aigUsed ⋆ (bytes (ρ.base 0) progBytes ⋆ bvHdrMem (ρ.base 1) hdr' ⋆
        bytes (ρ.base 2) preBs ⋆ bytes mp marks ⋆
        bytes (mp + BitVec.ofNat 64 marks.length) tailBs)) m' := by framecalc using hm'
    have ha : (bytes ap (bytesOf (t := i64) aigUsed) ⋆ (bytes (ρ.base 0) progBytes ⋆
        bvHdrMem (ρ.base 1) hdr' ⋆ bytes (ρ.base 2) preBs ⋆ bytes mp marks ⋆
        bytes (mp + BitVec.ofNat 64 marks.length) tailBs)) m' :=
      sep_mono (fun _ h => (array_eq_bytesOf (t := i64) ap aigUsed h8
        (array64_eq_array ap aigUsed ▸ h)).symm) hm_a
    have ha3 : (bytes mp marks ⋆ bytes (mp + BitVec.ofNat 64 marks.length) tailBs ⋆
        (bytes (ρ.base 0) progBytes ⋆ bvHdrMem (ρ.base 1) hdr' ⋆ bytes (ρ.base 2) preBs ⋆
          bytes ap (bytesOf (t := i64) aigUsed))) m' := by framecalc using ha
    have hj3 := bytes_append_join (a := mp) (xs := marks) (ys := tailBs) (by omega) ha3
    have hb64 : i64.bytes = 8 := rfl
    have ha2 : (bytes ap (bytesOf (t := i64) aigUsed) ⋆
        bytes (ap + BitVec.ofNat 64 (bytesOf (t := i64) aigUsed).length) (marks ++ tailBs) ⋆
        (bytes (ρ.base 0) progBytes ⋆ bvHdrMem (ρ.base 1) hdr' ⋆ bytes (ρ.base 2) preBs)) m' := by
      rw [bytesOf_length, hb64, ← hmp_e]; framecalc using hj3
    have hj2 := bytes_append_join (a := ap)
      (xs := bytesOf (t := i64) aigUsed) (ys := marks ++ tailBs)
      (by rw [bytesOf_length, hb64, List.length_append]; omega) ha2
    have ha1 : (bytes (ρ.base 2) preBs ⋆
        bytes (ρ.base 2 + BitVec.ofNat 64 preBs.length)
          (bytesOf (t := i64) aigUsed ++ (marks ++ tailBs)) ⋆
        (bytes (ρ.base 0) progBytes ⋆ bvHdrMem (ρ.base 1) hdr')) m' := by
      rw [hpl, ← hap_e]; framecalc using hj2
    have hj1 := bytes_append_join (a := ρ.base 2)
      (xs := preBs) (ys := bytesOf (t := i64) aigUsed ++ (marks ++ tailBs))
      (by simp [bytesOf_length, hb64]; omega) ha1
    simp only [List.append_assoc] at hj1 ⊢; framecalc using hj1
  have haig1_nat : aigPtr₁.toNat = (ρ₁.base 2).toNat + oA := by
    rw [haig1_eq, bv64_add_ofNat_toNat_local (by omega)]
  have hpre2_oA : preBs.length = oA := hpre_len.trans (by rw [haig1_nat]; omega)
  have htail1_oM : tailBs.length = ρ₁.size 2 - (oM + marks.length) := by
    rw [htail_len, hmptr1_nat]; omega
  have htail2_oM : tailBs.length = ρ₂.size 2 - (oM + marks.length) := by
    rw [htail2_len, hmptr2_nat]; omega
  cases ret₁
  · obtain ⟨_, hhdr1, hm1'⟩ := hf₁ rfl
    obtain ⟨_, hhdr2, hm2'⟩ := hf₂ rfl
    have hhdr2_eq : hdr₂' = relocateBVHdr hdr₁' δ₀ δ₁ δ₂ := by
      rw [hhdr2, hhdr1]; dsimp only [hdr₂, relocateBVHdr]; rw [hmp, beq_false_of_ne hmptr_ne]; rfl
    have hb1 := hjoin_false haig1_eq hmptr hpre2_oA htail1_oM (by omega) (by omega) (by omega) hm1'
    have hb2 := hjoin_false haig2_eq hmptr2_eq hpre2_oA htail2_oM
      (by omega) (by omega) (by omega) hm2'
    let fullData := preBs ++ bytesOf (t := i64) aigUsed ++ marks ++ tailBs
    have hfull_len : fullData.length = ρ₁.size 2 := by
      have hb64 : i64.bytes = 8 := rfl
      dsimp only [fullData]; simp [List.length_append, bytesOf_length, hb64]
      rw [hpre2_oA, htail1_oM]; omega
    have hptrs' := bvHdrPtrsValid_dimacs_post hptrs (Or.inr hhdr1) (Or.inl (by rw [hhdr1]))
    have hsp1 := regionPart_3way_eq hvp.valid₁ hN
      (fun _ h p hp => bytes_subset_inRegion ⟨0, by simpa using hp_len, by simp⟩ h p hp)
      (fun _ h p hp => bvHdrMem_subset_inRegion (by omega) h p hp)
      (fun _ h p hp => bytes_subset_inRegion
        ⟨0, by dsimp only [fullData] at hfull_len; rw [hfull_len]; omega, by simp⟩ h p hp) hb1
    have hsp2 := regionPart_3way_eq hvp.valid₂ hN
      (fun _ h p hp => bytes_subset_inRegion ⟨0, by omega, by simp⟩ h p hp)
      (fun _ h p hp => bvHdrMem_subset_inRegion (by omega) h p hp)
      (fun _ h p hp => bytes_subset_inRegion
        ⟨0, by dsimp only [fullData] at hfull_len; rw [hsz2, hfull_len]; omega, by simp⟩ h p hp) hb2
    obtain ⟨hP1, hH1, hD1, hm1_u, hm1_d0, hm1_d12⟩ := hsp1
    obtain ⟨hP2, hH2, hD2, hm2_u, hm2_d0, hm2_d12⟩ := hsp2
    have hm_rel' : MemRel bvPostMarkCfg ρ₁ ρ₂ m₁' m₂' := by
      refine memRel_mk_3region (Or.inr rfl) hvp hsz1
        (fun p hp => (mem_regionPart_iff hvp.valid₁ (by rw [hN]; decide)).mp hp |>.1)
        (fun p hp => (mem_regionPart_iff hvp.valid₂ (by rw [hN]; decide)).mp hp |>.1)
        (fun p hp => (mem_regionPart_iff hvp.valid₁ (by rw [hN]; decide)).mp hp |>.1)
        (fun p hp => (mem_regionPart_iff hvp.valid₂ (by rw [hN]; decide)).mp hp |>.1)
        ?_ ?_ hptrs'
        (mem_sep_assoc_3 hm1_u hm1_d0 hm1_d12 rfl hH1 rfl)
        (mem_sep_assoc_3 hm2_u hm2_d0 hm2_d12 rfl (hhdr2_eq ▸ hH2) rfl)
      · rw [← hP1, ← hP2]; exact memShift_bytes_same (by omega)
      · rw [← hD1, ← hD2]
        exact memShift_bytes_same (by dsimp only [fullData] at hfull_len; rw [hfull_len]; omega)
    refine ⟨f₁, f₂, false, m₁', m₂', hdr₁', hr₁, hr₂, hm_rel',
      (fun (ht : false = true) => False.elim (by cases ht)), fun _ => ?_⟩
    exact ⟨sep_mono_r (fun _ h => hfull_len ▸ bytes_to_region h) hb1,
      by rw [← hhdr2_eq]; exact sep_mono_r (fun _ h =>
        (hsz2 ▸ hfull_len) ▸ bytes_to_region h) hb2⟩
  · obtain ⟨_, hvalid, hds1, hdl1, hdsm1, hdsd1, hhdr1, hm1'⟩ := ht₁ rfl
    obtain ⟨_, _, hds2, hdl2, hdsm2, hdsd2, hhdr2, hm2'⟩ := ht₂ rfl
    obtain ⟨hhdr2_eq, hm_rel', preData, hvalid', hds1', hds2', hdl1', hdl2', hdsd1', hdsd2',
        hpre1', hpre2', hb1', hb2'⟩ :=
      bv_dimacs_write_reloc_true hvp hsz1 hptrs hp_len hmp hmptr haig_end hmptr_ne
        haig1_eq haig2_eq hmptr2_eq hmptr1_nat hmptr2_nat hpre2_oA htail1_oM
        hvalid hds1 hdl1 hdsm1 hdsd1 hhdr1 hm1' hds2 hdl2 hdsm2 hdsd2 hhdr2 hm2'
    exact ⟨f₁, f₂, true, m₁', m₂', hdr₁', hr₁, hr₂, hm_rel',
      fun _ => ⟨preData, hvalid', hds1', hds2', hdl1', hdl2', hdsd1', hdsd2',
        hpre1', hpre2', hb1', hb2'⟩,
      fun hf => by cases hf⟩

/-- `CalleeBoundaryReloc` wrapper for `bv_dimacs_write` (`root ≠ 0#32`) under `bvPostMarkCfg`. -/
theorem bv_dimacs_write_calleeBoundary {ρ₁ ρ₂ : Placement}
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
  rcases xs₁ with ⟨hp₁, rt₁, ⟨⟩⟩
  cases hxs1
  rcases xs₂ with ⟨hp₂, rt₂, ⟨⟩⟩
  obtain ⟨hrel_hp, hrel_rt, _⟩ := hargs
  have hhp2 : hp₂ = ρ₂.base 1 := bvHdrPtr_valRel_base1 hrel_hp
  have hrt2 : root = rt₂ := hrel_rt.1
  subst hhp2; subst hrt2
  obtain ⟨f₁, f₂, ret, m₁_d, m₂_d, _, hr₁_d, hr₂_d, hm_d, _⟩ :=
    bv_dimacs_write_reloc hvp hsz1 hm₁₂ hrt0 hp_len hwe hap hmp haig_ge hmptr haig_end
      hwf hnum hlen hbd haig_w haig_l hms_l hrt_lt hmptr_ne hm1_b
  obtain ⟨rfl, rfl⟩ := interpFn_ok_eq hr₁ hr₁_d
  refine ⟨f₂, (ret, ()), m₂_d, hr₂_d, ?_, hm_d⟩
  exact ⟨⟨rfl, trivial⟩, trivial⟩

end

end LeanQbe.T.Examples.Bitblast.DetReloc
