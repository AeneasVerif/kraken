/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.UnsatPkg
public import LeanQbe.T.Examples.Kissat.Spec.Dimacs.kissat_parse_header
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_fixed_bytes
public import LeanQbe.T.Examples.Vibesat.Spec.Search.vibesat_solve_bytes_wasm
public import LeanQbe.T.Examples.Vibesat.Src.Search
import LeanQbe.T.Examples.Vibesat.Proofs.Search.Basic
import LeanQbe.T.Examples.Vibesat.Proofs.Search.CarveStages
import LeanQbe.T.Examples.Kissat.Proofs.Search.Callees
import LeanQbe.T.Examples.Kissat.Proofs.Search.SolveBytesHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.MemLemmas

/-!
# FrameCalc WP Soundness Proof for `vibesat_solve_bytes`
(`Vibesat.Proofs.Search.vibesat_solve_bytes`)

Verifies `vibesat_solve_bytes_body` against `Kissat.Spec.Solver.solveBytesDualSpec`
(`I-1` dual SAT+UNSAT + deterministic `UnitUnsatForced → r = 20#64` + workspace restore,
for arbitrary `X`), composing `vibesat_solve_bytes_carve_wp` and
`vibesatSolveBytesWasmSpec` (`set_option framecalc.check true`, `0` legacy `Kissat` Proof imports,
`0` hub imports, `0` `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Vibesat.Proofs.Search

open Std Std.Sat Std.ExtHashMap Kraken.Bedrock2.Test
open LeanQbe.T
open LeanQbe.T.Wasm
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dimacs
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Spec.Solver
open LeanQbe.T.Examples.Kissat.Spec.Lib
open LeanQbe.T.Examples.Kissat.Proofs.Search
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.Search
open LeanQbe.T.Examples.Vibesat.Src.Search

/-- FrameCalc WP soundness proof for `vibesat_solve_bytes` against
`Kissat.Spec.Solver.solveBytesDualSpec`. -/
public theorem vibesat_solve_bytes_wp (Γ : Env)
    (hParseHdr : Γ.Has "kissat_parse_header" kissatParseHeaderSpec)
    (hFixed : Γ.Has "kissat_fixed_bytes" kissatFixedBytesSpec)
    (hWasm : Γ.Has "vibesat_solve_bytes_wasm" vibesatSolveBytesWasmSpec) :
    ∀ xs m Q X, Solver.solveBytesDualSpec xs m Q X →
      Func.wp Γ vibesat_solve_bytes_body xs m Q X := by
  rintro ⟨cnf_ptr, cnf_len, work_ptr, work_len, fuel, ⟨⟩⟩ m Q X hs
  unfold Solver.solveBytesDualSpec FnContract.toSpec at hs
  obtain ⟨⟨cnfBytes, wlen⟩, R, ⟨rfl, rfl, hfit_cnf, hfit_w⟩, hm0, hk_raw⟩ := hs
  dsimp only [Solver.solveBytesMem] at hm0
  have hk_done : ∀ r m',
      Solver.SolveBytesPostDual cnfBytes cnf_ptr work_ptr fuel wlen r →
      (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m' → Q (r, ()) m' :=
    fun r m' hpost hm' => hk_raw (r, ()) () m' hpost hm'
  have hret0 : (Solver.UnitUnsatForced cnfBytes cnf_ptr work_ptr fuel wlen → False) →
      Q (0#64, ()) m := fun hno =>
    hk_done 0#64 m
      ⟨⟨.inl rfl, fun h => absurd h (by decide), fun h => False.elim (hno h)⟩,
        fun h => absurd h (by decide)⟩
      hm0
  have hwlen : wlen ≤ 2 ^ 64 := by omega
  have hw_lt : wlen < 2 ^ 64 := by omega
  have hc_lt : cnfBytes.length < 2 ^ 64 := by omega
  have hpad_lt : alignPad work_ptr < 8 := alignPad_lt8 work_ptr
  unfold Func.wp vibesat_solve_bytes_body
  clear hk_raw
  dsimp only
  rw [wp_let_cmp_eq, wp_jnz]
  refine ⟨fun hc => ?_, fun _ => ?_⟩
  · rw [wp_ret]; dsimp only [vals, Arg.val]
    change (fuel == 0#64) = true at hc; rw [beq_iff_eq] at hc
    exact hret0 (fun ⟨_, _, _, _, _, hf, _⟩ => by rw [hc] at hf; simp at hf)
  rw [wp_let_cmp_eq, wp_jnz]
  refine ⟨fun hc => ?_, fun _ => ?_⟩
  · rw [wp_ret]; dsimp only [vals, Arg.val]
    change (cnf_ptr == 0#64) = true at hc; rw [beq_iff_eq] at hc
    exact hret0 (fun ⟨_, _, _, hc0, _⟩ => hc0 hc)
  rw [wp_let_cmp_eq, wp_jnz]
  refine ⟨fun hc => ?_, fun _ => ?_⟩
  · rw [wp_ret]; dsimp only [vals, Arg.val]
    change (work_ptr == 0#64) = true at hc; rw [beq_iff_eq] at hc
    exact hret0 (fun ⟨_, _, _, _, hw0, _⟩ => hw0 hc)
  rw [wp_let_not_eq, wp_let_sub_eq, wp_let_cmp_eq, wp_jnz]
  refine ⟨fun hc => ?_, fun _ => ?_⟩
  · exfalso
    change ((~~~0#64 - cnf_ptr).ult (BitVec.ofNat 64 cnfBytes.length)) = true at hc
    rw [BitVec.ult_iff_lt] at hc; revert hc; bv_omega
  rw [wp_let_not_eq, wp_let_sub_eq, wp_let_cmp_eq, wp_jnz]
  refine ⟨fun hc => ?_, fun _ => ?_⟩
  · exfalso
    change ((~~~0#64 - work_ptr).ult (BitVec.ofNat 64 wlen)) = true at hc
    rw [BitVec.ult_iff_lt] at hc; revert hc; bv_omega
  rw [wp_let_and_eq, wp_let_sub_eq, wp_let_and_eq, wp_let_add_eq, wp_let_cmp_eq, wp_jnz]
  dsimp only [vals, Arg.val, lift2, liftCmp, OpCode.ult, evalBits_ult_eq, Ty.hasFloat, ite_false]
  rw [align_pad_bv_eq work_ptr]
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · rw [wp_ret]; dsimp only [vals, Arg.val]
    change ((BitVec.ofNat 64 wlen).ult
      (BitVec.ofNat 64 (alignPad work_ptr) + 3456#64)) = true at hc
    rw [BitVec.ult_iff_lt] at hc
    have hlt : wlen < alignPad work_ptr + 3456 := by bv_omega
    exact hret0 (fun ⟨mv, _, _, _, _, _, hneed, _⟩ => by
      have hfx := fullFixedBytes_ge_1472 mv
      have hext : fullM6ExtBytes = 2304 := rfl
      omega)
  change ((BitVec.ofNat 64 wlen).ult
    (BitVec.ofNat 64 (alignPad work_ptr) + 3456#64)) = false at hc
  rw [Bool.eq_false_iff, ne_eq, BitVec.ult_iff_lt] at hc
  have hge : alignPad work_ptr + 3456 ≤ wlen := by bv_omega
  have hsub_eq : BitVec.ofNat 64 wlen - BitVec.ofNat 64 (alignPad work_ptr) =
      BitVec.ofNat 64 (wlen - alignPad work_ptr) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have hm6 : m6HdrTotalBytes = 3456 := rfl
  have hfit_hdr : alignPad work_ptr + m6HdrTotalBytes ≤ wlen := by omega
  have hm_split : (bytes cnf_ptr cnfBytes ⋆
      region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)) (wlen - alignPad work_ptr) ⋆
      region work_ptr (alignPad work_ptr) ⋆ R) m := by
    have hsum : alignPad work_ptr + (wlen - alignPad work_ptr) = wlen := by omega
    have hreg := region_split (a := work_ptr) (n1 := alignPad work_ptr)
      (n2 := wlen - alignPad work_ptr) (by omega)
    rw [hsum] at hreg
    rw [hreg] at hm0
    framecalc using hm0
  rw [wp_let_add_eq]
  dsimp only [Ty.hasFloat, ite_false, vals, Arg.val, lift2]
  rw [wp_let_sub_eq]
  dsimp only [Ty.hasFloat, ite_false, vals, Arg.val, lift2]
  rw [hsub_eq]
  refine wp_join_group
    (fun xs m' => CarveInv cnf_ptr work_ptr cnfBytes wlen R xs.1 xs.2.1 m') ?_ ?_
  · intro _u xs m' hinv
    rcases xs with ⟨avail', vm', ⟨⟩⟩
    dsimp only at hinv
    by_cases hvm0 : vm' = 0#64
    · subst hvm0
      unfold CarveInv at hinv; simp only [↓reduceIte] at hinv
      rcases hinv with ⟨rfl, _, hbase_fit, hm'⟩
      have hb_false : ((0#64 : BitVec 64) != 0#64) = false := rfl
      refine wp_call_of_spec _ _ (hWasm
        (cnf_ptr, BitVec.ofNat 64 cnfBytes.length,
          work_ptr + BitVec.ofNat 64 (alignPad work_ptr),
          BitVec.ofNat 64 (wlen - alignPad work_ptr), fuel, 0#64, ()) m' _ X
        ⟨cnfBytes, wlen - alignPad work_ptr, 0#64, 0#64, 0#64,
          region work_ptr (alignPad work_ptr) ⋆ R,
          ⟨rfl, rfl, hfit_cnf, hbase_fit⟩, ?_, ?_⟩)
      · rw [hb_false]; dsimp only [WasmMemInv]
        simp only [Bool.false_eq_true, ↓reduceIte]
        dsimp only [Solver.solveBytesMem]
        framecalc using hm'
      · intro r memLen' m'' _ hpost hm''
        rw [hb_false] at hm''; dsimp only [WasmMemInv] at hm''
        simp only [Bool.false_eq_true, ↓reduceIte] at hm''
        dsimp only [Solver.solveBytesMem] at hm''
        have hm_out : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m'' := by
          have hsum : alignPad work_ptr + (wlen - alignPad work_ptr) = wlen := by omega
          have h1 : ((region work_ptr (alignPad work_ptr) ⋆
              region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr))
                (wlen - alignPad work_ptr)) ⋆
              (bytes cnf_ptr cnfBytes ⋆ R)) m'' := by framecalc using hm''
          rw [region_merge_eq hsum hwlen] at h1
          framecalc using h1
        rcases hpost with ⟨hr, h20, h10, huf⟩
        refine hk_done r m''
          ⟨⟨hr, h20, fun ⟨mv, nc, i0, hcn, hwn, hfn, hneed, hi0, hph, hut⟩ => ?_⟩, h10⟩
          hm_out
        apply huf
        have hbn0 : work_ptr + BitVec.ofNat 64 (alignPad work_ptr) ≠ 0#64 := by
          intro hz
          have hlt0 : 0 < (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)).toNat := by
            have hwpos : 0 < work_ptr.toNat :=
              Nat.pos_of_ne_zero (fun h0 => hwn (BitVec.eq_of_toNat_eq (by simp [h0])))
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          rw [hz] at hlt0; simp at hlt0
        have hmod :
            (8 - (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)).toNat % 8) % 8 = 0 := by
          rw [base_mod8_eq0 hfit_hdr hfit_w]
        exact ⟨mv, nc, i0, hcn, hbn0, hfn, by rw [hmod]; omega, hi0, hph, hut⟩
    · unfold CarveInv at hinv; simp only [hvm0, ↓reduceIte] at hinv
      rcases hinv with ⟨memBase, memLen, gap1, tailRem, hbm8, hbfit, hsum, hmb_eq, hvm_eq,
        hav3456, hhdr_ok, hwm⟩
      have hb_true : (vm' != 0#64) = true := bne_iff_ne.mpr hvm0
      have hav'_eq : avail' = BitVec.ofNat 64 avail'.toNat := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]
        exact (Nat.mod_eq_of_lt avail'.isLt).symm
      refine wp_call_of_spec _ _ (hWasm
        (cnf_ptr, BitVec.ofNat 64 cnfBytes.length,
          work_ptr + BitVec.ofNat 64 (alignPad work_ptr), avail', fuel, vm', ()) m' _ X
        ⟨cnfBytes, avail'.toNat, memBase, memLen, memLen,
          region work_ptr (alignPad work_ptr) ⋆ region (memBase + memLen) gap1 ⋆
            region ((memBase + memLen + BitVec.ofNat 64 gap1) + 24#64) tailRem ⋆ R,
          ⟨rfl, hav'_eq, hfit_cnf, hbfit⟩, ?_, ?_⟩)
      · rw [hb_true]
        dsimp only [Solver.solveBytesMem]
        simpa only [← hvm_eq] using hwm
      · intro r memLen' m'' _ hpost hm''
        rw [hb_true] at hm''; dsimp only [WasmMemInv] at hm''
        simp only [↓reduceIte] at hm''
        rcases hm'' with ⟨_, hm_cells⟩
        rw [hvm_eq] at hm_cells
        have hm_cells0 : (cell64 (memBase + memLen + BitVec.ofNat 64 gap1) memBase ⋆
            cell64 (memBase + memLen + BitVec.ofNat 64 gap1 + 8#64) memLen' ⋆
            cell64 (memBase + memLen + BitVec.ofNat 64 gap1 + 16#64) memLen ⋆
            region memBase memLen.toNat ⋆
            (bytes cnf_ptr cnfBytes ⋆
              region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)) avail'.toNat ⋆
              (region work_ptr (alignPad work_ptr) ⋆ region (memBase + memLen) gap1 ⋆
                region ((memBase + memLen + BitVec.ofNat 64 gap1) + 24#64) tailRem ⋆ R)))
            m'' :=
          hm_cells
        have hm_cells' : ((cell64 (memBase + memLen + BitVec.ofNat 64 gap1) memBase ⋆
            cell64 (memBase + memLen + BitVec.ofNat 64 gap1 + 8#64) memLen' ⋆
            cell64 (memBase + memLen + BitVec.ofNat 64 gap1 + 16#64) memLen) ⋆
            (region memBase memLen.toNat ⋆ bytes cnf_ptr cnfBytes ⋆
              region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)) avail'.toNat ⋆
              region work_ptr (alignPad work_ptr) ⋆ region (memBase + memLen) gap1 ⋆
              region ((memBase + memLen + BitVec.ofNat 64 gap1) + 24#64) tailRem ⋆ R))
            m'' := by
          framecalc using hm_cells0
        have hm_r24 : (region (memBase + memLen + BitVec.ofNat 64 gap1) 24 ⋆
            (region memBase memLen.toNat ⋆ bytes cnf_ptr cnfBytes ⋆
              region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)) avail'.toNat ⋆
              region work_ptr (alignPad work_ptr) ⋆ region (memBase + memLen) gap1 ⋆
              region ((memBase + memLen + BitVec.ofNat 64 gap1) + 24#64) tailRem ⋆ R))
            m'' :=
          sep_mono (fun _ h => cells3_to_region24 h) hm_cells'
        have hm_out : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m'' := by
          let b1 := work_ptr + BitVec.ofNat 64 (alignPad work_ptr)
          let b2 := memBase
          let b3 := b2 + memLen
          let vm := b3 + BitVec.ofNat 64 gap1
          have h1 := region_split (a := vm) (n1 := 24) (n2 := tailRem) (by omega)
          have h2 := region_split (a := b3) (n1 := gap1) (n2 := 24 + tailRem) (by omega)
          have h3 := region_split (a := b2) (n1 := memLen.toNat) (n2 := gap1 + (24 + tailRem))
            (by omega)
          have h4 := region_split (a := b1) (n1 := avail'.toNat)
            (n2 := memLen.toNat + (gap1 + (24 + tailRem))) (by omega)
          have h5 := region_split (a := work_ptr) (n1 := alignPad work_ptr)
            (n2 := wlen - alignPad work_ptr) (by omega)
          have hb3_eq : b2 + BitVec.ofNat 64 memLen.toNat = b3 :=
            congrArg (b2 + ·) (BitVec.eq_of_toNat_eq
              (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt memLen.isLt))
          have hb2_eq : b1 + BitVec.ofNat 64 avail'.toNat = b2 :=
            (congrArg (b1 + ·) (BitVec.eq_of_toNat_eq (by simp))).trans hmb_eq.symm
          have hw_eq : wlen = alignPad work_ptr + (wlen - alignPad work_ptr) := by omega
          have hwp_eq : wlen - alignPad work_ptr =
              avail'.toNat + (memLen.toNat + (gap1 + (24 + tailRem))) := by omega
          have ht : (bytes cnf_ptr cnfBytes ⋆
              (region work_ptr (alignPad work_ptr) ⋆
                (region b1 avail'.toNat ⋆
                  (region b2 memLen.toNat ⋆
                    (region b3 gap1 ⋆
                      (region vm 24 ⋆ region (vm + 24#64) tailRem))))) ⋆ R) m'' := by
            dsimp only [b1, b2, b3, vm]
            framecalc using hm_r24
          rw [← h1, ← h2, ← hb3_eq, ← h3, ← hb2_eq, ← h4, ← hwp_eq] at ht
          dsimp only [b1] at ht
          rw [← h5, ← hw_eq] at ht
          framecalc using ht
        have hfit_pad : work_ptr.toNat + alignPad work_ptr < 2 ^ 64 := by omega
        exact hk_done r m'' (solve_bytes_dual_satisfies_post hfit_pad hbm8 hhdr_ok hpost)
          hm_out
  · intro Jpar hJpar
    exact vibesat_solve_bytes_carve_wp hParseHdr hFixed hfit_cnf hfit_w hfit_hdr rfl
      hm_split hJpar

end LeanQbe.T.Examples.Vibesat.Proofs.Search
