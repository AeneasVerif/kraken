module

public import Kraken.AArch64.AAPCS64
public import Kraken.AArch64.Examples.P256Beeu.Program
public import Kraken.AArch64.OmniSemantics
public import Kraken.ToBytes
import Kraken.AArch64.Examples.P256Beeu.Proof
import Kraken.SeparationTactics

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

public section

namespace Examples.P256Beeu

variable [PACFunction] [SymbolResolver]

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
    CallSpec beeu_mod_inverse_vartime (some "beeu_mod_inverse_vartime") ra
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
            (Eq (out_bs.At out_ptr) ⋆ Eq (a_bs.At a_ptr) ⋆ Eq (n_bs.At n_ptr) ⋆ R) ra t s) := by
  refine Kraken.CallSpec.with_entry ?_
  refine (show ∀ {Pre Post},
      (∀ t, Pre t → CallSpec beeu_mod_inverse_vartime none ra (· = t) Post) →
      CallSpec beeu_mod_inverse_vartime none ra Pre Post from fun h t ht => h t ht t rfl) ?_
  rintro t ⟨⟨h_align, h_lr, h_mem⟩, rfl, rfl, rfl⟩
  have h_sp_align : t.regs.SP.toBitVec % 16#64 = 0#64 := by
    dsimp only [EntryAligned] at h_align; grind
  refine CallSpec.of_slice <| CallSpec.cons_label (lbl := "beeu_mod_inverse_vartime") <|
    CallSpec.append
      (FragmentSpec.append
        (FragmentSpec.append
          (prologue_correct a_bs n_bs (Eq (out_bs.At t.regs.X0.toBitVec) ⋆ R) h_a_len h_n_len)
          (mainLoop_correct (Int.ofBytes a_bs) (Int.ofBytes n_bs)
            (Int.ofBytes_ge_zero a_bs) h_a_le h_n_pos h_n_odd)
          (Pre := (· = t))
          (hpre := by rintro _ rfl; exact ⟨h_sp_align, by ecancel⟩))
        (postLoop_correct t.regs out_bs
          (Eq (a_bs.At t.regs.X1.toBitVec) ⋆ Eq (n_bs.At t.regs.X2.toBitVec) ⋆ R)
          h_sp_align h_out_len)
        (hmid := by
          rintro _ s₂ rfl ⟨s₁, ⟨hsp1, _, _, _, hN1, _, _, hm1⟩, hc2, _, _⟩
          exact ⟨by rw [hc2.sp, hsp1], by rwa [hc2.n, hN1], by rw [hc2.dmem]; ecancel⟩))
      (finish_correct t ra h_sp_align h_lr)
      (hmid := by
        rintro _ s₃ rfl ⟨s₂, ⟨s₁, ⟨_, hx29_1, _, _, _, _, _, hm1⟩, hc2, _, _⟩, hx29_3, hbr⟩
        refine ⟨by rw [hx29_3, hc2.x29, hx29_1], ?_⟩
        split at hbr
        · rcases hbr with ⟨_, out_bs', _, _, hm3⟩
          exact ⟨_, by ecancel⟩
        · rcases hbr with ⟨_, hd3⟩
          exact ⟨_, by rw [hd3, hc2.dmem]; ecancel⟩)
      (hpost := by
        rintro _ s₃ s₄ rfl
          ⟨s₂, ⟨s₁, ⟨_, _, _, _, hN1, _, _, hm1⟩, hc2, hY_inv, hgcd⟩, _, hbr⟩
          ⟨hd4, hx0_4, hsp4, hsaved⟩
        dsimp only
        split
        · next hg =>
          rw [ite_eq_left (hgcd.mpr hg)] at hbr
          rcases hbr with ⟨hx0_3, out_bs', hlen, hval, hm3⟩
          rw [hc2.n, hN1] at hval
          obtain ⟨hpos, hle, hinv⟩ := mod_inv_of_beeu_end h_n_pos (hgcd.mpr hg ▸ hY_inv) hval
          refine ⟨hx0_4.trans hx0_3, out_bs', hlen, hpos, hle, hinv, hsp4, hsaved, ?_⟩
          apply stackFrame_to_reserve
          rw [hd4]
          ecancel
        · next hg =>
          rw [ite_eq_right (mt hgcd.mp hg)] at hbr
          rcases hbr with ⟨hx0_3, hd3⟩
          refine ⟨hx0_4.trans hx0_3, hsp4, hsaved, ?_⟩
          apply stackFrame_to_reserve
          rw [hd4, hd3, hc2.dmem]
          ecancel)

end Examples.P256Beeu
