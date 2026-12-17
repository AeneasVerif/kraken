/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Digest.Digests
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc WP Proof for `ecdsa_sha256_one_shot`

Proves `ecdsa_sha256_one_shot_wp` against `ecdsaSha256OneShotSpec` via
`bssl_md_sha256_{init,update,final}`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Digest.Digests
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open scoped LeanQbe.T.FC

private theorem wp_zeroU64From {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {p : BitVec 64} {sz : Nat} {R : Mem 64 → Prop} {k : Expr Val Cont rs} :
    ∀ {off cnt : Nat} {m : Mem 64},
      (region p sz ⋆ R) m → off + 8 * cnt ≤ sz → sz ≤ 2 ^ 64 →
      (∀ m', (region p sz ⋆ R) m' → wp Γ Q X k m') →
      wp Γ Q X (ecdsaZeroU64From p off cnt k) m
  | _, 0, _, hm, _, _, hk => hk _ hm
  | off, cnt + 1, _, hm, hfit, hsz, hk => by
    dsimp only [ecdsaZeroU64From, wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, i64]
    have hst := store_region_off_u64 (off := off) (by omega) hsz 0#64 hm
    exact ⟨hst.1, wp_zeroU64From hst.2 (by omega) hsz hk⟩

/-- Canonical FrameCalc V2.9 WP proof for `ecdsa_sha256_one_shot`. -/
public theorem ecdsa_sha256_one_shot_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hInit : Γ.Has "bssl_md_sha256_init" bsslMdSha256InitSpec)
    (hUpd : Γ.Has "bssl_md_sha256_update" (bsslMdSha256UpdateSpec ro))
    (hFin : Γ.Has "bssl_md_sha256_final" bsslMdSha256FinalSpec) :
    ∀ a m Q X, ecdsaSha256OneShotSpec a m Q X →
      Func.wpRoInd ro Γ Ψ ecdsa_sha256_one_shot_body a m Q X := by
  rintro ⟨out32, msgPtr, msgLen, ⟨⟩⟩ m Q X ⟨msgBs, R, hlen, hbits, hm0, hmsgR, hQ⟩
  refine Base.wp_to_wpRoInd ?_
  unfold Func.wp ecdsa_sha256_one_shot_body
  refine ⟨⟨by decide, ⟨16, rfl⟩, by decide⟩, fun pCtx bs _ hbsL mA hmA done hdone => ?_⟩
  have hmReg0 : (region pCtx bsslSha256CtxBytes ⋆ Eq m) mA :=
    bytes_to_region_sep hbsL (by fperm hmA)
  have hst0 := store_region_off_u64 (off := 0) (by decide) (by decide) 0#64 hmReg0
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hst0
  refine ⟨hst0.1, wp_zeroU64From (cnt := 13) (off := 8) hst0.2 (by decide) (by decide)
    fun mZ hmReg => ?_⟩
  have hse0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
  dsimp only [wp, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
  rw [hse0, BitVec.add_zero]
  refine ⟨fun _ m1 => (BsslSha256CtxMem [] pCtx ⋆ Eq m) m1,
    fun g cs xs m3 => (X g cs xs ⋆ region pCtx 112) m3,
    hInit _ _ _ _ ⟨Eq m, hmReg, fun _ h => h⟩, fun ⟨⟩ m1 hm1 => ?_, fun _ _ _ _ hx => hx⟩
  dsimp only [wp, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
    CmpOp.evalBits, i32, i64]
  intro ⟨J, ⟨⟩⟩ hJ
  have hCont : ∀ m2, (BsslSha256CtxMem msgBs pCtx ⋆ Eq m) m2 → J () m2 := fun m2 hm2 => by
    apply hJ.1
    dsimp only [wp, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
    rw [hse0, BitVec.add_zero]
    have hm2' : (region out32 32 ⋆ BsslSha256CtxMem msgBs pCtx ⋆ R) m2 := by
      have h := sep_subst_eq_l (by fperm hm2 : (Eq m ⋆ BsslSha256CtxMem msgBs pCtx) m2) hm0
      fperm h
    refine ⟨fun _ m3 => (Eq ((Sha256.sha256Digest msgBs).At out32) ⋆
        Eq ((List.replicate bsslSha256CtxBytes (0 : UInt8)).At pCtx) ⋆ R) m3,
      fun g cs xs m3 => (X g cs xs ⋆ region pCtx 112) m3,
      hFin _ _ _ _ ⟨msgBs, R, hbits, hm2', fun _ h => h⟩,
      fun ⟨⟩ m3 hm3 => ?_, fun _ _ _ _ hx => hx⟩
    dsimp only at hm3
    have hreg : ((Eq ((Sha256.sha256Digest msgBs).At out32) ⋆ R) ⋆ region pCtx 112) m3 := by
      have h1 := eq_At_to_region_sep (bs := List.replicate bsslSha256CtxBytes 0) (n := 112)
        (by decide)
        (by fperm hm3 : (Eq ((List.replicate bsslSha256CtxBytes (0 : UInt8)).At pCtx) ⋆
          (Eq ((Sha256.sha256Digest msgBs).At out32) ⋆ R)) m3)
      fperm h1
    obtain ⟨m4, hm4, hpost⟩ := sep_exists_split hreg
    exact hdone () m3 ⟨m4, hm4, hQ m4 hpost⟩
  by_cases h0 : msgLen = 0#64
  · subst h0
    have hnil : msgBs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    exact ⟨fun ht => absurd ht (by decide), fun _ => hCont m1 hm1⟩
  · have hpos : (0#64 : BitVec 64).ult msgLen = true := by
      simp only [BitVec.ult, show (0#64 : BitVec 64).toNat = 0 from rfl, decide_eq_true_eq]
      exact Nat.pos_of_ne_zero fun hz => h0 (BitVec.eq_of_toNat_eq hz)
    refine ⟨fun _ => ?_, fun hf => absurd (hpos.symm.trans hf) (by decide)⟩
    dsimp only [wp, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
    have hfr : DigestFrameBytesReadable (Eq m) msgPtr msgBs := by
      intro mr hmr; subst hmr; exact hmsgR h0
    refine ⟨fun _ m2 => (BsslSha256CtxMem ([] ++ msgBs) pCtx ⋆ Eq m) m2,
      fun g cs xs m2 => (X g cs xs ⋆ region pCtx 112) m2,
      hUpd _ _ _ _ (by
        dsimp only [bsslMdSha256UpdateSpec, vals, Arg.val]
        rw [ite_eq_right h0]
        exact ⟨[], msgBs, Eq m, hlen, by simpa using hbits, hm1, hfr, fun _ h => h⟩),
      fun ⟨⟩ m2 hm2 => by rw [List.nil_append] at hm2; exact hCont m2 hm2,
      fun _ _ _ _ hx => hx⟩

#assert_std3 ecdsa_sha256_one_shot_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa
