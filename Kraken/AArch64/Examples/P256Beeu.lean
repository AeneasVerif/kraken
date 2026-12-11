module

public import Kraken.AArch64.AAPCS64
public import Kraken.AArch64.Examples.P256Beeu.Program
public import Kraken.AArch64.OmniSemantics
public import Kraken.ToBytes
import Kraken.AArch64.Examples.P256Beeu.Proof

/-!
# Verification of BoringSSL's `beeu_mod_inverse_vartime`

Top-level AAPCS64 procedure specification for BoringSSL's AArch64 binary extended Euclidean
modular inverse (`beeu_mod_inverse_vartime`).

* Assembly source: `Kraken/AArch64/Examples/P256Beeu/Program.lean`
* Internal proof: `Kraken/AArch64/Examples/P256Beeu/Proof.lean`
-/

open Kraken (WellFormedLayout)
open Kraken.AArch64
open Kraken.AArch64.Stack
open Kraken.AArch64.AAPCS64
open Std.ExtHashMap

public section

namespace Examples.P256Beeu

/-- End-to-end functional correctness of BoringSSL's `beeu_mod_inverse_vartime` under AAPCS64.

Given a valid AAPCS64 call with 112 bytes of reserved stack, pointers in `x0`, `x1`, `x2` to
disjoint 32-byte little-endian buffers `out_bs`, `a_bs`, `n_bs` with `n` positive and odd and
`0 ≤ a ≤ n`, the procedure terminates and returns to `ra` with `sp` and `x19`–`x29` restored:
- if `gcd a n = 1`, it returns `x0 = 1` and overwrites `out_ptr` with a 32-byte little-endian
  value `out` (`0 < out ≤ n`) satisfying `(a * out) % n = 1 % n`;
- otherwise, it returns `x0 = 0` and leaves `out_ptr` unchanged.
In both cases, `a_bs`, `n_bs`, and the caller's frame `R` are preserved. -/
theorem beeu_mod_inverse_vartime_correct [WellFormedLayout beeu_mod_inverse_vartime]
    (out_ptr a_ptr n_ptr : BitVec 64)
    (out_bs a_bs n_bs : List UInt8)
    (R : Mem 64 → Prop) (ra : Int64)
    (h_out_len : out_bs.length = 32)
    (h_a_len : a_bs.length = 32)
    (h_n_len : n_bs.length = 32)
    (h_a_le : Int.ofBytes a_bs ≤ Int.ofBytes n_bs)
    (h_n_pos : 0 < Int.ofBytes n_bs)
    (h_n_odd : Int.ofBytes n_bs % 2 = 1) :
    CallSpec beeu_mod_inverse_vartime ra
      (fun t =>
        AAPCS64.Call 112
          (Eq (out_bs.At out_ptr) ⋆ Eq (a_bs.At a_ptr) ⋆ Eq (n_bs.At n_ptr) ⋆ R) ra t ∧
        t.regs.X0.toBitVec = out_ptr ∧
        t.regs.X1.toBitVec = a_ptr ∧
        t.regs.X2.toBitVec = n_ptr)
      (fun t s =>
        let a := Int.ofBytes a_bs
        let n := Int.ofBytes n_bs
        if Int.gcd a n = 1 then
          RetU64 s 1 ∧
          ∃ out_bs' : List UInt8,
            out_bs'.length = 32 ∧
            0 < Int.ofBytes out_bs' ∧
            Int.ofBytes out_bs' ≤ n ∧
            (a * Int.ofBytes out_bs') % n = 1 % n ∧
            AAPCS64.Ret 112
              (Eq (out_bs'.At out_ptr) ⋆ Eq (a_bs.At a_ptr) ⋆ Eq (n_bs.At n_ptr) ⋆ R) ra t s
        else
          RetU64 s 0 ∧
          AAPCS64.Ret 112
            (Eq (out_bs.At out_ptr) ⋆ Eq (a_bs.At a_ptr) ⋆ Eq (n_bs.At n_ptr) ⋆ R) ra t s)
      (entry := some "beeu_mod_inverse_vartime") := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨⟨h_align, h_lr, h_mem⟩, h_x0, h_x1, h_x2⟩
  obtain ⟨stack, h_stack_len, h_mem⟩ := Owned.elim h_mem
  let sp' := t.regs.SP.toBitVec + 18446744073709551504#64
  have h_sp_eq : t.regs.SP.toBitVec - BitVec.ofNat 64 112 = sp' := by dsimp [sp']; bv_omega
  rw [h_sp_eq] at h_mem
  have h_sp_align : t.regs.SP.toBitVec % 16#64 = 0#64 := by
    dsimp only [EntryAligned] at h_align; bv_omega
  let o0 := UInt64.ofBytes out_bs
  let o1 := UInt64.ofBytes (out_bs.drop 8)
  let o2 := UInt64.ofBytes (out_bs.drop 16)
  let o3 := UInt64.ofBytes (out_bs.drop 24)
  have h_out_eq : Eq (out_bs.At out_ptr) = Words256At o0 o1 o2 o3 out_ptr :=
    bytes32_eq_words256 out_bs out_ptr h_out_len
  rw [h_out_eq, ← h_x0, ← h_x1, ← h_x2] at h_mem
  have h_mem_pro : t.dmem =⋆
      Eq (stack.At sp') ⋆
      Eq (a_bs.At t.regs.X1.toBitVec) ⋆
      Eq (n_bs.At t.regs.X2.toBitVec) ⋆
      (Words256At o0 o1 o2 o3 t.regs.X0.toBitVec ⋆ R) := by
    have heq :
        (Eq (stack.At sp') ⋆
          (Words256At o0 o1 o2 o3 t.regs.X0.toBitVec ⋆
            Eq (a_bs.At t.regs.X1.toBitVec) ⋆
            Eq (n_bs.At t.regs.X2.toBitVec) ⋆ R)) =
        (Eq (stack.At sp') ⋆
          Eq (a_bs.At t.regs.X1.toBitVec) ⋆
          Eq (n_bs.At t.regs.X2.toBitVec) ⋆
          (Words256At o0 o1 o2 o3 t.regs.X0.toBitVec ⋆ R)) := by ac_rfl
    exact heq ▸ h_mem
  -- Phase 1: Prologue (save 112-byte stack frame, load `a` and `n`, initialize `B, A, X, Y`).
  refine eventually_trans _ _ _ _
    (beeu_prologue_correct t stack a_bs n_bs
      (Words256At o0 o1 o2 o3 t.regs.X0.toBitVec ⋆ R)
      h_sp_align h_stack_len h_a_len h_n_len h_mem_pro) ?_
  rintro ⟨st1, pc1⟩ ⟨hpc1, h1_sp, h1_x29, h1_B, h1_A, h1_N, h1_X, h1_Y, h1_mem⟩
  dsimp only at hpc1 h1_sp h1_x29 h1_B h1_A h1_N h1_X h1_Y h1_mem
  subst hpc1
  -- Phase 2: Main binary extended Euclidean loop (until `B = 0`).
  refine eventually_trans _ _ _ _
    (beeu_loop_correct st1 (Int.ofBytes a_bs) (Int.ofBytes n_bs)
      (Int.ofBytes_ge_zero a_bs) h_a_le h_n_pos h_n_odd h1_B h1_A h1_N h1_X h1_Y) ?_
  rintro ⟨st2, pc2⟩ ⟨hpc2, h2_dmem, h2_core, _, _, h2_Y_inv, h2_gcd⟩
  dsimp only at hpc2 h2_dmem h2_core h2_Y_inv h2_gcd
  subst hpc2
  have h2_N := beeuN_of_core h2_core
  rw [h1_N] at h2_gcd
  let R_in : DataMem → Prop :=
    Eq (a_bs.At t.regs.X1.toBitVec) ⋆ Eq (n_bs.At t.regs.X2.toBitVec) ⋆ R
  have h2_mem : st2.dmem =⋆
      BeeuStackFrame t.regs sp' ⋆
      Words256At o0 o1 o2 o3 t.regs.X0.toBitVec ⋆ R_in := by
    rw [h2_dmem]
    dsimp only [R_in]
    have heq :
        (BeeuStackFrame t.regs sp' ⋆
          Eq (a_bs.At t.regs.X1.toBitVec) ⋆ Eq (n_bs.At t.regs.X2.toBitVec) ⋆
          (Words256At o0 o1 o2 o3 t.regs.X0.toBitVec ⋆ R)) =
        (BeeuStackFrame t.regs sp' ⋆
          Words256At o0 o1 o2 o3 t.regs.X0.toBitVec ⋆
          (Eq (a_bs.At t.regs.X1.toBitVec) ⋆ Eq (n_bs.At t.regs.X2.toBitVec) ⋆ R)) := by ac_rfl
    exact heq ▸ h1_mem
  -- Phase 3: Modular reduction, store result (or error path), restore frame, and `ret`.
  refine eventually_weaken _ _ _ _ ?_
    (beeu_loop_end_to_return_correct st2 t.regs o0 o1 o2 o3 R_in
      h_sp_align
      (UInt64.eq_of_toBitVec_eq (by rw [h2_core.1]; exact h1_sp))
      (UInt64.eq_of_toBitVec_eq (by rw [h2_core.2.1]; exact h1_x29))
      (by rw [h2_N, h1_N]; exact h_n_pos)
      h2_mem)
  rintro fin ⟨hpc_fin, h_fin_sp, _, h_fin_cs, h_fin_branch⟩
  have h_pc_ra : fin.pc = ra := by
    rw [hpc_fin, h_lr]
    exact Int64.toBitVec_inj.mp (by simp [Int64.ofInt])
  have h_sp_bv : fin.data.regs.SP.toBitVec = t.regs.SP.toBitVec := congrArg UInt64.toBitVec h_fin_sp
  refine ⟨h_pc_ra, ?_⟩
  by_cases hg : Int.gcd (Int.ofBytes a_bs) (Int.ofBytes n_bs) = 1
  · simp only [hg, ↓reduceIte]
    have hA1 : beeuA st2.regs = 1 := h2_gcd.mpr hg
    simp only [hA1, ↓reduceIte] at h_fin_branch
    rcases h_fin_branch with ⟨h_x0_ret, w0, w1, w2, w3, h_val, h_mem'⟩
    have ⟨out_bs', h_out'_len, h_out'_val, h_out'_eq⟩ := words256_to_bytes32 w0 w1 w2 w3 out_ptr
    have ⟨h_out_pos, h_out_le, h_out_inv⟩ :=
      mod_inv_of_beeu_end (Int.ofBytes a_bs) (beeuY st2.regs) (Int.ofBytes out_bs')
        (Int.ofBytes n_bs) h_n_pos (by rw [hA1, h1_N] at h2_Y_inv; exact h2_Y_inv)
        (by rw [h_out'_val, h_val, h2_N, h1_N])
    refine ⟨congrArg UInt64.toBitVec h_x0_ret,
      out_bs', h_out'_len, h_out_pos, h_out_le, h_out_inv,
      h_sp_bv, h_fin_cs, ?_⟩
    rw [h_x0, h_out'_eq] at h_mem'
    dsimp only [R_in] at h_mem'
    rw [h_x1, h_x2] at h_mem'
    have heq :
        (BeeuStackFrame t.regs sp' ⋆ Eq (out_bs'.At out_ptr) ⋆
          (Eq (a_bs.At a_ptr) ⋆ Eq (n_bs.At n_ptr) ⋆ R)) =
        (BeeuStackFrame t.regs sp' ⋆
          (Eq (out_bs'.At out_ptr) ⋆ Eq (a_bs.At a_ptr) ⋆ Eq (n_bs.At n_ptr) ⋆ R)) := by ac_rfl
    exact beeustackframe_to_reserve (heq ▸ h_mem')
  · simp only [hg, ↓reduceIte]
    have hA1 : ¬ beeuA st2.regs = 1 := fun h => hg (h2_gcd.mp h)
    simp only [hA1, ↓reduceIte] at h_fin_branch
    rcases h_fin_branch with ⟨h_x0_ret, h_mem'⟩
    refine ⟨congrArg UInt64.toBitVec h_x0_ret, h_sp_bv, h_fin_cs, ?_⟩
    rw [h_x0, ← h_out_eq] at h_mem'
    dsimp only [R_in] at h_mem'
    rw [h_x1, h_x2] at h_mem'
    have heq :
        (BeeuStackFrame t.regs sp' ⋆ Eq (out_bs.At out_ptr) ⋆
          (Eq (a_bs.At a_ptr) ⋆ Eq (n_bs.At n_ptr) ⋆ R)) =
        (BeeuStackFrame t.regs sp' ⋆
          (Eq (out_bs.At out_ptr) ⋆ Eq (a_bs.At a_ptr) ⋆ Eq (n_bs.At n_ptr) ⋆ R)) := by ac_rfl
    exact beeustackframe_to_reserve (heq ▸ h_mem')

end Examples.P256Beeu
