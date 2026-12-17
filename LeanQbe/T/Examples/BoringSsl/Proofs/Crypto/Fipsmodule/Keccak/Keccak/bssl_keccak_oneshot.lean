/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Keccak.Keccak
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Keccak.Keccak
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 Functional Proof for `bssl_keccak_oneshot`

Proves exact end-to-end equivalence of `bssl_keccak_oneshot` (stack-allocated `BSSL_KECCAK_CTX`,
`init` -> `absorb` -> `squeeze` -> `bssl_memzero_u8` 200-byte state scrub) against FIPS 202
`Ref.MlKem768.keccakSponge` (`bsslKeccakOneshotSpec`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.BoringSsl.Proofs.Ref.MlKem768
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Keccak.Keccak
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Keccak.Keccak
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem
open scoped LeanQbe.T.FC

private theorem wpRoInd_let_1 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs ts : List Ty}
    {op : Op Val ts} {k : Tup Val ts → Expr Val Cont rs} {res : Tup Val ts}
    {Q : Post rs} {X : XPost} {m : Mem 64}
    (hop : ∀ (P : Tup Val ts → Prop), P res → op.wp P)
    (hk : wpRoInd ro Γ Ψ Q X (k res) m) :
    wpRoInd ro Γ Ψ Q X (.let_ op k) m :=
  hop (fun r => wpRoInd ro Γ Ψ Q X (k r) m) hk

private theorem wpRoInd_load_1 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {t : Ty} {a : BitVec 64} {v : Val t} {k : Val t → Expr Val Cont rs}
    {Q : Post rs} {X : XPost} {m : Mem 64}
    (hld : loadVal (roLoadMem ro.mem m) t a = some v)
    (hk : wpRoInd ro Γ Ψ Q X (k v) m) :
    wpRoInd ro Γ Ψ Q X (.load t (.var a) k) m := ⟨v, hld, hk⟩

private theorem wpRoInd_store_1 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {t : Ty} {v : Arg Val t} {a : BitVec 64} {k : Expr Val Cont rs}
    {Q : Post rs} {X : XPost} {m : Mem 64}
    (hst : storeOk m t a) (hk : wpRoInd ro Γ Ψ Q X k (storeMem m t a v.val)) :
    wpRoInd ro Γ Ψ Q X (.store v (.var a) k) m := ⟨hst, hk⟩

private theorem wpRoInd_jnz_1 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {c : Arg Val Ty.bool} {t e : Expr Val Cont rs} {Q : Post rs} {X : XPost} {m : Mem 64}
    (ht : c.val = true → wpRoInd ro Γ Ψ Q X t m)
    (hf : c.val = false → wpRoInd ro Γ Ψ Q X e m) :
    wpRoInd ro Γ Ψ Q X (.jnz c t e) m := ⟨ht, hf⟩

private theorem ctx_state0_ptr (p : BitVec 64) :
    p + BitVec.signExtend 64 (0 : BitVec 32) * (8 : BitVec 64) = p := by
  have h : BitVec.signExtend 64 (0 : BitVec 32) * (8 : BitVec 64) = 0#64 := by decide
  rw [h, BitVec.add_zero]

private theorem wpRoInd_zero_slot {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {ctxPtr : BitVec 64} {st : List (BitVec 64)} {R : Mem 64 → Prop} {ms : Mem 64}
    {Q : Post rs} {X : XPost} {k : Expr Val Cont rs}
    (idx : Nat) (hidx : idx < 30) (hL : st.length = 30) (hm : (array64 ctxPtr st ⋆ R) ms)
    (hk : ∀ st' ms', st'.length = 30 → (array64 ctxPtr st' ⋆ R) ms' → wpRoInd ro Γ Ψ Q X k ms') :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i64, i64], code := .add i64,
               args := (.var ctxPtr, .imm (BitVec.ofNat 64 (8 * idx)), ()) }
        fun p => .store (t := i64) (.imm 0#64) (.var p.1) k) ms := by
  obtain ⟨hst, hm'⟩ := store_array64_at idx 0#64 (by omega) hm
  exact ⟨hst, hk _ _ (by simp [hL]) hm'⟩

private theorem store_zero_array64_0 {p : BitVec 64} {st : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hk : 0 < st.length)
    (hm : (array64 p st ⋆ R) m) :
    storeOk m i64 p ∧ (array64 p (st.set 0 0#64) ⋆ R) (storeMem m i64 p 0#64) := by
  have h := store_array64_at 0 0#64 hk hm
  simpa [BitVec.add_zero] using h

private theorem keccak_scrub_to_region240 (p : BitVec 64) (cfg ph : BitVec 32)
    (req rt ab sq : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq ((List.replicate 200 (0 : UInt8)).At p) ⋆
      cell (t := i32) (p + 200#64) cfg ⋆ cell (t := i32) (p + 204#64) ph ⋆
      cell64 (p + 208#64) req ⋆ cell64 (p + 216#64) rt ⋆ cell64 (p + 224#64) ab ⋆
      cell64 (p + 232#64) sq ⋆ R) m) :
    (region p bsslKeccakCtxBytes ⋆ R) m := by
  have h0 : (region p 200 ⋆ (cell (t := i32) (p + 200#64) cfg ⋆ cell (t := i32) (p + 204#64) ph ⋆
      cell64 (p + 208#64) req ⋆ cell64 (p + 216#64) rt ⋆ cell64 (p + 224#64) ab ⋆
      cell64 (p + 232#64) sq ⋆ R)) m :=
    sep_mono (fun _ (h : Eq ((List.replicate 200 (0 : UInt8)).At p) _) =>
      ⟨List.replicate 200 0, List.length_replicate, h.symm⟩) (by fperm hm)
  have hc64 : ∀ a v m0, cell64 a v m0 → region a 8 m0 := fun _ _ _ h =>
    cell_to_region (b := 8) h
  have h2a : (region (p + 200#64) 4 ⋆ (region p 200 ⋆ cell (t := i32) (p + 204#64) ph ⋆
      cell64 (p + 208#64) req ⋆ cell64 (p + 216#64) rt ⋆ cell64 (p + 224#64) ab ⋆
      cell64 (p + 232#64) sq ⋆ R)) m :=
    sep_mono (fun _ (h : cell (t := .bits 32) (p + 200#64) cfg _) => cell_to_region (b := 4) h)
      (by fperm h0)
  have h2b : (region (p + 204#64) 4 ⋆ (region p 200 ⋆ region (p + 200#64) 4 ⋆
      cell64 (p + 208#64) req ⋆ cell64 (p + 216#64) rt ⋆ cell64 (p + 224#64) ab ⋆
      cell64 (p + 232#64) sq ⋆ R)) m :=
    sep_mono (fun _ (h : cell (t := .bits 32) (p + 204#64) ph _) => cell_to_region (b := 4) h)
      (by fperm h2a)
  have h2c : (region (p + 208#64) 8 ⋆ (region p 200 ⋆ region (p + 200#64) 4 ⋆
      region (p + 204#64) 4 ⋆ cell64 (p + 216#64) rt ⋆ cell64 (p + 224#64) ab ⋆
      cell64 (p + 232#64) sq ⋆ R)) m :=
    sep_mono (hc64 (p + 208#64) req) (by fperm h2b)
  have h2d : (region (p + 216#64) 8 ⋆ (region p 200 ⋆ region (p + 200#64) 4 ⋆
      region (p + 204#64) 4 ⋆ region (p + 208#64) 8 ⋆ cell64 (p + 224#64) ab ⋆
      cell64 (p + 232#64) sq ⋆ R)) m :=
    sep_mono (hc64 (p + 216#64) rt) (by fperm h2c)
  have h2e : (region (p + 224#64) 8 ⋆ (region p 200 ⋆ region (p + 200#64) 4 ⋆
      region (p + 204#64) 4 ⋆ region (p + 208#64) 8 ⋆ region (p + 216#64) 8 ⋆
      cell64 (p + 232#64) sq ⋆ R)) m :=
    sep_mono (hc64 (p + 224#64) ab) (by fperm h2d)
  have h2f : (region (p + 232#64) 8 ⋆ (region p 200 ⋆ region (p + 200#64) 4 ⋆
      region (p + 204#64) 4 ⋆ region (p + 208#64) 8 ⋆ region (p + 216#64) 8 ⋆
      region (p + 224#64) 8 ⋆ R)) m :=
    sep_mono (hc64 (p + 232#64) sq) (by fperm h2e)
  have hsp : region p bsslKeccakCtxBytes =
      (region p 200 ⋆ region (p + 200#64) 4 ⋆ region (p + 204#64) 4 ⋆
        region (p + 208#64) 8 ⋆ region (p + 216#64) 8 ⋆
        region (p + 224#64) 8 ⋆ region (p + 232#64) 8) := by
    dsimp only [bsslKeccakCtxBytes]
    rw [show (240 : Nat) = 200 + (4 + (4 + (8 + (8 + (8 + 8))))) from rfl,
      region_split (by decide), region_split (by decide), region_split (by decide),
      region_split (by decide), region_split (by decide), region_split (by decide)]
    simp only [BitVec.add_assoc]
    rw [show (200#64 : BitVec 64) + 4#64 = 204#64 from rfl,
      show (200#64 : BitVec 64) + (4#64 + 4#64) = 208#64 from rfl,
      show (200#64 : BitVec 64) + (4#64 + (4#64 + 8#64)) = 216#64 from rfl,
      show (200#64 : BitVec 64) + (4#64 + (4#64 + (8#64 + 8#64))) = 224#64 from rfl,
      show (200#64 : BitVec 64) + (4#64 + (4#64 + (8#64 + (8#64 + 8#64)))) = 232#64 from rfl]
    simp only [sep_assoc]
  rw [hsp]; fperm h2f

/-- WP soundness proof for `bssl_keccak_oneshot` against `bsslKeccakOneshotSpec`. -/
public theorem bssl_keccak_oneshot_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hInit : Γ.Has "bssl_keccak_init" bsslKeccakInitSpec)
    (hAbs : Γ.Has "bssl_keccak_absorb" (bsslKeccakAbsorbSpec ro))
    (hSqz : Γ.Has "bssl_keccak_squeeze" (bsslKeccakSqueezeSpec ro))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ xs m Q X, bsslKeccakOneshotSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_keccak_oneshot_body xs m Q X := by
  rintro ⟨outPtr, outLen, inPtr, inLen, cfg, ⟨⟩⟩ m Q X hpre
  unfold bsslKeccakOneshotSpec at hpre
  unfold Func.wpRoInd bssl_keccak_oneshot_body
  dsimp only at hpre ⊢
  refine FC.Head.head_wpRoInd_stackalloc_direct (by simp [StackAllocOk]) fun ctxPtr bs _ hbsL
    hbsDisj m_all hm_all done hDone => ?_
  -- Step 1: Convert bytes ctxPtr bs (240 bytes) to array64 of 30 u64s and step all 30 zero stores
  have hm_reg0 : (region ctxPtr 240 ⋆ Eq m) m_all := by
    have h1 : (bytes ctxPtr bs ⋆ Eq m) m_all := by fperm hm_all
    have h2 : (region ctxPtr bs.length ⋆ Eq m) m_all :=
      sep_mono (fun _ h => bytes_to_region h) h1
    rwa [hbsL] at h2
  obtain ⟨st30, hm_a30'⟩ := sep_ex_l.mp (sep_mono (fun _ h =>
    region_to_array64_len 30 (by decide) h) hm_reg0)
  obtain ⟨hst30L, hm_a30⟩ := sep_pure_l.mp hm_a30'
  obtain ⟨hs0, hma⟩ := store_zero_array64_0 (by omega) hm_a30
  refine wpRoInd_store_1 hs0 ?_
  -- Step remaining 29 zero stores (offsets 8, 16, ..., 232) via constant-depth wpRoInd_zero_slot
  refine wpRoInd_zero_slot 1 (by decide) (by simp [hst30L]) hma fun _ _ hL hma => ?_
  refine wpRoInd_zero_slot 2 (by decide) hL hma fun _ _ hL hma => ?_
  refine wpRoInd_zero_slot 3 (by decide) hL hma fun _ _ hL hma => ?_
  refine wpRoInd_zero_slot 4 (by decide) hL hma fun _ _ hL hma => ?_
  refine wpRoInd_zero_slot 5 (by decide) hL hma fun _ _ hL hma => ?_
  refine wpRoInd_zero_slot 6 (by decide) hL hma fun _ _ hL hma => ?_
  refine wpRoInd_zero_slot 7 (by decide) hL hma fun _ _ hL hma => ?_
  refine wpRoInd_zero_slot 8 (by decide) hL hma fun _ _ hL hma => ?_
  refine wpRoInd_zero_slot 9 (by decide) hL hma fun _ _ hL hma => ?_
  refine wpRoInd_zero_slot 10 (by decide) hL hma fun _ _ hL hma => ?_
  refine wpRoInd_zero_slot 11 (by decide) hL hma fun _ _ hL hma => ?_
  refine wpRoInd_zero_slot 12 (by decide) hL hma fun _ _ hL hma => ?_
  refine wpRoInd_zero_slot 13 (by decide) hL hma fun _ _ hL hma => ?_
  refine wpRoInd_zero_slot 14 (by decide) hL hma fun _ _ hL hma => ?_
  refine wpRoInd_zero_slot 15 (by decide) hL hma fun _ _ hL hma => ?_
  refine wpRoInd_zero_slot 16 (by decide) hL hma fun _ _ hL hma => ?_
  refine wpRoInd_zero_slot 17 (by decide) hL hma fun _ _ hL hma => ?_
  refine wpRoInd_zero_slot 18 (by decide) hL hma fun _ _ hL hma => ?_
  refine wpRoInd_zero_slot 19 (by decide) hL hma fun _ _ hL hma => ?_
  refine wpRoInd_zero_slot 20 (by decide) hL hma fun _ _ hL hma => ?_
  refine wpRoInd_zero_slot 21 (by decide) hL hma fun _ _ hL hma => ?_
  refine wpRoInd_zero_slot 22 (by decide) hL hma fun _ _ hL hma => ?_
  refine wpRoInd_zero_slot 23 (by decide) hL hma fun _ _ hL hma => ?_
  refine wpRoInd_zero_slot 24 (by decide) hL hma fun _ _ hL hma => ?_
  refine wpRoInd_zero_slot 25 (by decide) hL hma fun _ _ hL hma => ?_
  refine wpRoInd_zero_slot 26 (by decide) hL hma fun _ _ hL hma => ?_
  refine wpRoInd_zero_slot 27 (by decide) hL hma fun _ _ hL hma => ?_
  refine wpRoInd_zero_slot 28 (by decide) hL hma fun _ _ hL hma => ?_
  refine wpRoInd_zero_slot 29 (by decide) hL hma fun _ _ hL hma => ?_
  have hm_ctx : (region ctxPtr bsslKeccakCtxBytes ⋆ Eq m) _ :=
    sep_mono (fun _ h => by
      have hr := array64_to_region (by rw [hL]; decide) h
      rwa [hL] at hr) hma
  -- Step 2: Call bssl_keccak_init(&ctx, cfg)
  by_cases hcfg : keccakConfigValid cfg.toNat = true
  · refine wpRoInd_call_m hInit ?_
    dsimp only [bsslKeccakInitSpec, vals, Arg.val]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hcfg]))]
    refine ⟨Eq m, hm_ctx, fun m1 hm1 => ?_⟩
    refine wpRoInd_let_1 (fun P hp => by
      dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i32]; exact hp) ?_
    refine wpRoInd_jnz_1 (fun _ => ?_) (fun hf => by dsimp only [Arg.val] at hf; cases hf)
    -- Check ctx.required_out_len != 0 && out_len != ctx.required_out_len
    by_cases hbadLen : keccakReqOutLen cfg.toNat ≠ 0 ∧ outLen.toNat ≠ keccakReqOutLen cfg.toNat
    · have hcond : ¬ keccakConfigValid cfg.toNat = true ∨
          (keccakReqOutLen cfg.toNat ≠ 0 ∧ outLen.toNat ≠ keccakReqOutLen cfg.toNat) :=
        Or.inr hbadLen
      rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)] at hpre
      dsimp only [BsslKeccakAbsorbCtxMem, BsslKeccakCtxRawMem] at hm1
      refine wpRoInd_group1 (ts := []) (fun _ _ => False) (fun _ _ => ?_)
        (fun _ _ _ hf => False.elim hf)
      refine wpRoInd_let_1 (fun P hp => by
    dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, i64]; exact hp) ?_
      refine wpRoInd_load_1 (load_cell64_ro ro (by fperm hm1)) ?_
      refine wpRoInd_let_1 (fun P hp => by
        dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
        exact hp) ?_
      have hne0 : decide (BitVec.ofNat 64 (keccakReqOutLen cfg.toNat) ≠ (0 : BitVec 64)) = true :=
        by
        rw [decide_eq_true_eq]
        intro h0
        have := congrArg BitVec.toNat h0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
          have := (keccakConfigValid_props hcfg).2.2.2; omega : keccakReqOutLen cfg.toNat < 2 ^ 64)]
          at this
        exact hbadLen.1 this
      refine wpRoInd_jnz_1 (fun _ => ?_)
        (fun hf => by dsimp only [Arg.val] at hf; rw [hne0] at hf; cases hf)
      refine wpRoInd_let_1 (fun P hp => by
    dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, i64]; exact hp) ?_
      refine wpRoInd_load_1 (load_cell64_ro ro (by fperm hm1)) ?_
      refine wpRoInd_let_1 (fun P hp => by
        dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
        exact hp) ?_
      have hneL : decide (outLen ≠ BitVec.ofNat 64 (keccakReqOutLen cfg.toNat)) = true := by
        rw [decide_eq_true_eq]
        intro hEq
        have := congrArg BitVec.toNat hEq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
          have := (keccakConfigValid_props hcfg).2.2.2; omega : keccakReqOutLen cfg.toNat < 2 ^ 64)]
          at this
        exact hbadLen.2 this
      refine wpRoInd_jnz_1 (fun _ => ?_)
        (fun hf => by dsimp only [Arg.val] at hf; rw [hneL] at hf; cases hf)
      dsimp only [wpRoInd, vals, Arg.val]
      have hst0 : (keccakStreamAbsorbState (keccakRateBytes cfg.toNat) []).length = 25 := by
        simp [keccakStreamAbsorbState, keccakAbsorbBlocksAux, keccakXorBytes_nil]
      have hrecl : (region ctxPtr bsslKeccakCtxBytes ⋆ Eq m) m1 :=
        keccak_ctx_raw_to_region240 ctxPtr _ _ _ _ _ _ _ hst0
          (by dsimp only [BsslKeccakCtxRawMem]; exact hm1)
      exact hDone (0#32, ()) m1 ⟨m, by fperm hrecl, hpre⟩
    · -- Valid config and valid out_len: run absorb -> squeeze -> memzero(200) -> reclaim!
      have hcond : ¬ (¬ keccakConfigValid cfg.toNat = true ∨
          (keccakReqOutLen cfg.toNat ≠ 0 ∧ outLen.toNat ≠ keccakReqOutLen cfg.toNat)) := by
        simp [hcfg, hbadLen]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)] at hpre
      rcases hpre with ⟨inBs, R, hro, hd0, hinBsL, hm0, hread, hQ⟩
      have hreqOk : keccakReqOutLen cfg.toNat = 0 ∨ outLen.toNat = keccakReqOutLen cfg.toNat := by
        by_cases h0 : keccakReqOutLen cfg.toNat = 0
        · exact Or.inl h0
        · exact Or.inr (Classical.byContradiction fun hne => hbadLen ⟨h0, hne⟩)
      -- Establish m1.inter ro.mem = ∅ (ctxPtr region is disjoint from ro.mem, and m is disjoint)
      have hd1 : m1.inter ro.mem = ∅ := by
        have hreg1 : (region ctxPtr 240 ⋆ Eq m) m1 :=
          keccak_ctx_raw_to_region240 ctxPtr _ _ _ _ _ _ _
            (by simp [keccakStreamAbsorbState, keccakAbsorbBlocksAux, keccakXorBytes_nil]) hm1
        rw [sep_iff] at hreg1
        obtain ⟨mc, mm, rfl, hdj, ⟨bs1, hbs1L, rfl⟩, rfl⟩ := hreg1
        have hcd : (bs1.At ctxPtr).inter ro.mem = ∅ :=
          At_inter_empty_of_len hbsDisj (by omega)
        exact (sep_inter_empty_join
          (P := Eq (bs1.At ctxPtr)) (Q := Eq m)
          (sep_iff.mpr ⟨bs1.At ctxPtr, m, rfl, hdj, ⟨rfl, hcd⟩, ⟨rfl, hd0⟩⟩)).2
      have hm1_sep : (BsslKeccakAbsorbCtxMem cfg.toNat [] ctxPtr ⋆
          (region outPtr outLen.toNat ⋆ R)) m1 := by
        rw [sep_iff] at hm1 ⊢
        obtain ⟨m1a, m1b, rfl, hdj, ha, rfl⟩ := hm1
        exact ⟨m1a, m, rfl, hdj, ha, hm0⟩
      -- Pass the required_out_len check join group
      refine wpRoInd_group1 (ts := []) (fun () mj => mj = m1) (fun Jc hJc => ?_)
        (fun _ xs mj hIj => ?_)
      · dsimp only [BsslKeccakAbsorbCtxMem, BsslKeccakCtxRawMem] at hm1
        refine wpRoInd_let_1 (fun P hp => by
          dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, i64]; exact hp) ?_
        refine wpRoInd_load_1 (load_cell64_ro ro (by fperm hm1)) ?_
        refine wpRoInd_let_1 (fun P hp => by
          dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
          exact hp) ?_
        refine wpRoInd_jnz_1 (fun hne0 => ?_) (fun _ => by
          dsimp only [wpRoInd, vals, Arg.val]; exact hJc () m1 rfl)
        have hreqNe : keccakReqOutLen cfg.toNat ≠ 0 := by
          dsimp only [Arg.val] at hne0
          intro h0; exact of_decide_eq_true hne0 (by simp [h0])
        have houtEq : outLen.toNat = keccakReqOutLen cfg.toNat := hreqOk.resolve_left hreqNe
        refine wpRoInd_let_1 (fun P hp => by
          dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, i64]; exact hp) ?_
        refine wpRoInd_load_1 (load_cell64_ro ro (by fperm hm1)) ?_
        refine wpRoInd_let_1 (fun P hp => by
          dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
          exact hp) ?_
        have houtBv : outLen = BitVec.ofNat 64 (keccakReqOutLen cfg.toNat) := by
          apply BitVec.eq_of_toNat_eq
          rw [houtEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
            have := (keccakConfigValid_props hcfg).2.2.2; omega :
              keccakReqOutLen cfg.toNat < 2 ^ 64)]
        refine wpRoInd_jnz_1 (fun ht => by
          dsimp only [Arg.val] at ht; rw [houtBv] at ht; simp at ht) (fun _ => by
          dsimp only [wpRoInd, vals, Arg.val]; exact hJc () m1 rfl)
      · rcases xs with ⟨⟩; subst hIj
        -- Call bssl_keccak_absorb(&ctx, inPtr, inLen)
        have hreadFrame : inLen = 0#64 ∨
            (∀ mr, (region outPtr outLen.toNat ⋆ R) mr → ∃ R', (Eq (inBs.At inPtr) ⋆ R') mr) ∨
            (∃ R_ro, (Eq (inBs.At inPtr) ⋆ R_ro) ro.mem) := by
          rcases hread with h0 | hram | hroR
          · exact Or.inl h0
          · refine Or.inr (Or.inl fun mr hmr => ?_)
            rw [sep_iff] at hmr
            obtain ⟨m_out, m_r, rfl, hdj, _, hR⟩ := hmr
            obtain ⟨R', h'⟩ := hram m_r hR
            rw [sep_iff] at h'
            obtain ⟨m_in, m_r', rfl, hdj2, hm_in, hR'⟩ := h'
            have hsub : (Eq m_out ⋆ (Eq (inBs.At inPtr) ⋆ R')) (m_out.union (m_in.union m_r')) :=
              sep_iff.mpr ⟨m_out, m_in.union m_r', rfl, hdj, rfl,
                sep_iff.mpr ⟨m_in, m_r', rfl, hdj2, hm_in, hR'⟩⟩
            exact ⟨R' ⋆ Eq m_out, by fperm hsub⟩
          · exact Or.inr (Or.inr hroR)
        refine wpRoInd_call_m hAbs ⟨cfg.toNat, [], inBs, region outPtr outLen.toNat ⋆ R,
          hcfg, hro, hd1, hinBsL, hm1_sep, hreadFrame, fun m2 hm2 hd2 => ?_⟩
        rw [List.nil_append] at hm2
        -- Join group for `if (ok != 0) ok = bssl_keccak_squeeze(...)`
        let InvSq : Tup Val [i32] → Mem 64 → Prop := fun (ok, ()) m3 =>
          ok = 1#32 ∧ m3.inter ro.mem = ∅ ∧
          (Eq ((keccakSqueezeStream cfg.toNat inBs outLen.toNat).At outPtr) ⋆
            BsslKeccakSqueezeCtxMem cfg.toNat inBs outLen.toNat ctxPtr ⋆ R) m3
        refine wpRoInd_group1 (ts := [i32]) InvSq (fun Js hJs => ?_)
          (fun _ xs m3 hIs => ?_)
        · refine wpRoInd_let_1 (fun P hp => by
            dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i32]
            exact hp) ?_
          refine wpRoInd_jnz_1 (fun _ => ?_) (fun hf => by dsimp only [Arg.val] at hf; cases hf)
          refine wpRoInd_call_m hSqz (Or.inl ⟨cfg.toNat, inBs, R, hcfg, hro, hd2, hreqOk,
            by fperm hm2, fun m3 hm3 hd3 => ?_⟩)
          dsimp only [wpRoInd, vals, Arg.val]
          exact hJs (1#32, ()) m3 ⟨rfl, hd3, hm3⟩
        · rcases xs with ⟨ok, ⟨⟩⟩; rcases hIs with ⟨rfl, hd3, hm3⟩
          repeat (refine wpRoInd_let_1 (fun P hp => by
            dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
            exact hp) ?_)
          dsimp only [BsslKeccakSqueezeCtxMem, BsslKeccakCtxRawMem] at hm3
          have hstL : (keccakIterF1600 (keccakSqueezePerms (keccakRateBytes cfg.toNat) outLen.toNat)
              (keccakFinalizeState cfg.toNat inBs)).length = 25 := by
            have hgo : ∀ (k : Nat) (st : List (BitVec 64)), st.length = 25 →
                (keccakIterF1600 k st).length = 25 := by
              intro k; induction k with
              | zero => intro _ h; exact h
              | succ k ih =>
                intro st h
                refine ih _ ?_
                simp only [keccakF1600Bv, u64ToBv64List, List.length_map]
                exact keccakF1600_length _ (by simp [bv64ToU64List, h])
            refine hgo _ _ ?_
            simp only [keccakFinalizeState, keccakF1600Bv, u64ToBv64List, List.length_map]
            refine keccakF1600_length _ ?_
            simp only [bv64ToU64List, List.length_map]
            have hxor1 : ∀ (s : List (BitVec 64)) (p : Nat) (b : UInt8),
                (keccakXorByteAt s p b).length = s.length := fun s p b => by
              unfold keccakXorByteAt; simp
            rw [hxor1, hxor1]; unfold keccakStreamAbsorbState; rw [keccakXorBytes_length]
            have hgb : ∀ (k : Nat) (st : List (BitVec 64)) (bs : List UInt8), st.length = 25 →
                (keccakAbsorbBlocksAux (keccakRateBytes cfg.toNat) k st bs).length = 25 := by
              intro k; induction k with
              | zero => intro _ _ h; exact h
              | succ k ih =>
                intro st bs h; dsimp only [keccakAbsorbBlocksAux]; split
                · exact h
                · refine ih _ _ ?_
                  simp only [keccakF1600Bv, u64ToBv64List, List.length_map]
                  exact keccakF1600_length _ (by simp [bv64ToU64List, keccakXorBytes_length, h])
            exact hgb _ _ _ (by simp)
          let MetaOut : Mem 64 → Prop :=
            Eq ((keccakSqueezeStream cfg.toNat inBs outLen.toNat).At outPtr) ⋆
            cell (t := i32) (ctxPtr + 200#64) (BitVec.ofNat 32 cfg.toNat) ⋆
            cell (t := i32) (ctxPtr + 204#64) 1#32 ⋆
            cell64 (ctxPtr + 208#64) (BitVec.ofNat 64 (keccakReqOutLen cfg.toNat)) ⋆
            cell64 (ctxPtr + 216#64) (BitVec.ofNat 64 (keccakRateBytes cfg.toNat)) ⋆
            cell64 (ctxPtr + 224#64) (BitVec.ofNat 64 (inBs.length % keccakRateBytes cfg.toNat)) ⋆
            cell64 (ctxPtr + 232#64) (BitVec.ofNat 64 (keccakSqueezeOff (keccakRateBytes cfg.toNat)
              outLen.toNat)) ⋆ R
          have hm3_reg : (region ctxPtr 200 ⋆ MetaOut) m3 :=
            sep_mono (fun _ (h : array64 ctxPtr _ _) => by
              have hr := array64_to_region (by rw [hstL]; decide) h
              rwa [hstL] at hr) (by dsimp only [MetaOut]; fperm hm3)
          have hsp3 := sep_inter_empty_split hm3_reg hd3
          have hm3_z : (region ctxPtr 200 ⋆ (fun mf => MetaOut mf ∧ mf.inter ro.mem = ∅)) m3 :=
            sep_mono (fun _ h => h.1) hsp3
          refine wpRoInd_call_m hZero ⟨fun mf => MetaOut mf ∧ mf.inter ro.mem = ∅,
            by dsimp only [Arg.val]; rw [ctx_state0_ptr]; exact hm3_z, fun m4 hm4 => ?_⟩
          dsimp only [Arg.val] at hm4; rw [ctx_state0_ptr] at hm4
          obtain ⟨hm4_plain, hd4⟩ := region_to_At_preserve_inter hm3_reg hd3
            (by rw [List.length_replicate]; rfl :
              (List.replicate (200 : BitVec 64).toNat (0 : UInt8)).length = 200) hm4
          dsimp only [MetaOut] at hm4_plain
          have hm4_rec : (region ctxPtr bsslKeccakCtxBytes ⋆
              (Eq ((keccakSqueezeStream cfg.toNat inBs outLen.toNat).At outPtr) ⋆ R)) m4 :=
            keccak_scrub_to_region240 ctxPtr _ _ _ _ _ _ (by fperm hm4_plain)
          dsimp only [wpRoInd, vals, Arg.val]
          have hsp4 := sep_inter_empty_split hm4_rec hd4
          rw [sep_iff] at hsp4
          obtain ⟨m_ctx, m_out, rfl, hdj, ⟨hreg, _⟩, ⟨houtM, hd_out⟩⟩ := hsp4
          have hrec_sw : (region ctxPtr 240 ⋆ Eq m_out) (m_ctx.union m_out) :=
            sep_iff.mpr ⟨m_ctx, m_out, rfl, hdj, hreg, rfl⟩
          refine hDone (1#32, ()) (m_ctx.union m_out) ⟨m_out, by fperm hrec_sw, ?_⟩
          rw [keccakSqueezeStream_eq_keccakSponge hcfg inBs outLen.toNat] at houtM
          exact hQ m_out houtM hd_out
  · -- Invalid config: bssl_keccak_init returns 0, reclaim region ctxPtr 240 immediately!
    have hcond : ¬ keccakConfigValid cfg.toNat = true ∨
        (keccakReqOutLen cfg.toNat ≠ 0 ∧ outLen.toNat ≠ keccakReqOutLen cfg.toNat) := Or.inl hcfg
    rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)] at hpre
    refine wpRoInd_call_m hInit ?_
    dsimp only [bsslKeccakInitSpec, vals, Arg.val]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hcfg)]
    refine wpRoInd_let_1 (fun P hp => by
      dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i32]; exact hp) ?_
    refine wpRoInd_jnz_1 (fun ht => by dsimp only [Arg.val] at ht; cases ht) (fun _ => ?_)
    dsimp only [wpRoInd, vals, Arg.val]
    exact hDone (0#32, ()) _ ⟨m, by fperm hm_ctx, hpre⟩

#assert_std3 bssl_keccak_oneshot_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak
