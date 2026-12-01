module

import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbeTest.T.FrameCalc.Budget
import LeanQbe.T.Examples.Bitblast.Src.OpsCore
import LeanQbe.T.Examples.Bitblast.Spec.OpsCore
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsCoreHelpers
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.DriverHelpers
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStepGuard
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

/-!
# End-to-End C0 `wp` Program Proofs Using `framecalc` and `C0Bridges`

Ports the two v1 C0 `wp` program proofs (`bv_blast_get_lsb_d_wp_with_framecalc` and
`silly1_wp_correct`) onto `C0Stepper` and `C0Bridges`. Only the Bitblast header struct rule
`bvHdrMem_eq` remains local; typed `i32`/`i64` cells and arrays come from `C0Bridges`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace FCV1C0ProgTest

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Src.OpsCore
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.OpsCore
open LeanQbe.T.Examples.Bitblast.Proofs.Lib

/-! ## Local bridges (library gaps) -/

-- Missing library/struct rule: unfolding `bvHdrMem` to its 22 field cells as `bytes`
@[framecalc] theorem bvHdrMem_eq (h : BitVec 64) (s : BVHdrState) :
    bvHdrMem h s =
      (bytes h (Int.toBytes 8 s.work_base.toInt) ⋆
       bytes (h + 8) (Int.toBytes 8 s.work_end.toInt) ⋆
       bytes (h + 16) (Int.toBytes 8 s.prog_ptr.toInt) ⋆
       bytes (h + 24) (Int.toBytes 8 s.aig_ptr.toInt) ⋆
       bytes (h + 32) (Int.toBytes 8 s.ht_ptr.toInt) ⋆
       bytes (h + 40) (Int.toBytes 8 s.atom_base_ptr.toInt) ⋆
       bytes (h + 48) (Int.toBytes 8 s.slice_off_ptr.toInt) ⋆
       bytes (h + 56) (Int.toBytes 8 s.lits_ptr.toInt) ⋆
       bytes (h + 64) (Int.toBytes 8 s.marks_ptr.toInt) ⋆
       bytes (h + 72) (Int.toBytes 8 s.dimacs_start.toInt) ⋆
       bytes (h + 80) (Int.toBytes 4 s.n_vars.toInt) ⋆
       bytes (h + 84) (Int.toBytes 4 s.n_nodes.toInt) ⋆
       bytes (h + 88) (Int.toBytes 4 s.n_cwords.toInt) ⋆
       bytes (h + 92) (Int.toBytes 4 s.root_node.toInt) ⋆
       bytes (h + 96) (Int.toBytes 4 s.num_atoms.toInt) ⋆
       bytes (h + 100) (Int.toBytes 4 s.aig_len.toInt) ⋆
       bytes (h + 104) (Int.toBytes 4 s.aig_cap.toInt) ⋆
       bytes (h + 108) (Int.toBytes 4 s.ht_mask.toInt) ⋆
       bytes (h + 112) (Int.toBytes 4 s.lits_len.toInt) ⋆
       bytes (h + 116) (Int.toBytes 4 s.lits_cap.toInt) ⋆
       bytes (h + 120) (Int.toBytes 4 s.oom.toInt) ⋆
       bytes (h + 124) (Int.toBytes 4 s.dimacs_len.toInt)) := by
  unfold bvHdrMem BVHdrState.u64s BVHdrState.u32s
  have hb4 : i32.bytes = 4 := rfl
  have hw4 : ∀ v : BitVec 32, BitVec.setWidth (8 * i32.bytes) (toBits i32 v) = v :=
    BitVec.setWidth_eq
  simp only [array64, array, cell64, cell, bytes, sep_emp, sep_assoc,
    BitVec.add_assoc, hw4, hb4]
  repeat' (congr 1; try (congr 2; bv_omega))
  all_goals try (congr 2; bv_omega)

fc_budget 230000 in
-- BRIDGE: bvHdrMem_eq
theorem bv_blast_get_lsb_d_wp_with_framecalc (Γ : Env)
    (hSliceOk : ∀ xs m Q X, bvSliceOkSpec xs m Q X →
      Γ "bv_slice_ok" [i64, i32, i32] [.bool] xs m Q X) :
    ∀ xs m Q X, bvBlastGetLsbDSpec xs m Q X →
      Func.wp Γ bv_blast_get_lsb_d_body xs m Q X := by
  rintro ⟨h, a_off, aw, idx, ⟨⟩⟩ m Q X ⟨hdr, litsPool, R, hm, hlen, hQ⟩
  sym =>
  fsteps
  · ftactic =>
      let hdr' : BVHdrState := { hdr with oom := 1#32 }
      have hfr : hdr.AigFrame hdr' := Modifies.set_oom _ hdr 1#32
      refine hQ 0#32 hdr' _ hfr rfl (fun _ => by simp [hdr'])
        (fun h0 _ => absurd h0 hc)
        (fun h0 => by simp [hdr'] at h0) (fun _ => rfl) ?_
    framecalc
  · ftactic =>
      c0_hcall hSliceOk; simp only [bvSliceOkSpec]
      apply Exists.intro; apply Exists.intro; apply And.intro
    framecalc
    fstep
    · fstep; fstep
      · fsteps
        ftactic =>
          rename_i hoom_eq hsok
          -- GAP: unpacks Bitblast `sliceBoundsOk` so `arraySlice` bounds guard discharges
          obtain ⟨hs_cap, hs_ptr, hs_sum⟩ := sliceBoundsOk_sum hsok
        fsteps
        ftactic =>
          have hfr : hdr.AigFrame hdr := Modifies.refl _ hdr
          have hidx_lt : idx < aw := hc
          have hidx_eq : (a_off + idx).toNat = a_off.toNat + idx.toNat := by
            have := hdr.lits_len.isLt; bv_omega
          have hlt : a_off.toNat + idx.toNat < litsPool.length := by omega
          refine hQ _ hdr m hfr rfl (fun hne => absurd hoom_eq hne) (fun _ _ => hoom_eq) ?_
            (fun hne => absurd hoom_eq hne) hm
          intro _; refine ⟨hoom_eq, hsok, ?_⟩
          simp only [hidx_lt, ↓reduceIte, hidx_eq]
          exact list_getD_eq_getElem litsPool 0#32 hlt
      · fsteps
        ftactic =>
          rename_i hoom_eq hsok
          have hfr : hdr.AigFrame hdr := Modifies.refl _ hdr
          have hge : ¬ (idx < aw) := hc
          refine hQ 0#32 hdr m hfr rfl (fun hne => absurd hoom_eq hne) (fun _ _ => hoom_eq) ?_
            (fun hne => absurd hoom_eq hne) hm
          intro _; refine ⟨hoom_eq, hsok, ?_⟩; simp [hge]
    · fsteps
      ftactic =>
        let hdr' : BVHdrState := { hdr with oom := 1#32 }
        have hfr : hdr.AigFrame hdr' := Modifies.set_oom _ hdr 1#32
        refine hQ 0#32 hdr' _ hfr rfl (fun _ => by simp [hdr'])
          (fun _ hs => by simp [hc] at hs)
          (fun h0 => by simp [hdr'] at h0) (fun _ => rfl) ?_
      framecalc

/-- Actual C0 `Expr` for Bedrock2's `silly1`:
`x := load i32 (a + 16); store i32 (a + 14) v; y := load i32 (a + 16); ret (x, y)` -/
def silly1_expr (a : BitVec 64) (v : BitVec 32) : LeanQbe.T.Expr Val Cont [i32, i32] :=
  .load i32 (.var (a + 16#64)) fun x =>
  .store (t := i32) (.var v) (.var (a + 14#64)) <|
  .load i32 (.var (a + 16#64)) fun y =>
  .ret (.var x, .var y, ())

fc_budget 1200 in
theorem silly1_wp_correct (Γ : Env) (X : XPost) (a : BitVec 64) (v : BitVec 32)
    (bs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hlen : bs.length = 64)
    (hm : (bytes a bs ⋆ R) m) :
    wp Γ (fun (r : Tup Val [i32, i32]) m' =>
      r.1 = BitVec.ofInt 32 (Int.ofBytes ((bs.drop 16).take 4)) ∧
      ∃ bs', bs'.length = 64 ∧ (bytes a bs' ⋆ R) m' ∧
        r.2.1 = BitVec.ofInt 32 (Int.ofBytes ((bs'.drop 16).take 4))) X
      (silly1_expr a v) m := by
  sym =>
  ftactic => unfold silly1_expr
  fsteps
  ftactic => refine ⟨rfl, _, ?_, ?_, rfl⟩
  · framecalc
  · framecalc

#eval Lean.collectAxioms ``bv_blast_get_lsb_d_wp_with_framecalc
#eval Lean.collectAxioms ``silly1_wp_correct

end FCV1C0ProgTest
