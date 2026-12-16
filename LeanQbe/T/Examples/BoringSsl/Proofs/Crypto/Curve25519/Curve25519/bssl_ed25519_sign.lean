/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Curve25519.Curve25519
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Curve25519.Curve25519
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Curve25519.Curve25519.Basic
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
# FrameCalc WP Proof for `bssl_ed25519_sign`

Proves `bssl_ed25519_sign_wp` against `bsslEd25519SignSpec ro`, bridging directly to RFC 8032 §5.1.6
`Spec.ed25519SignSpec` with unconditional 10-buffer secret stack zeroization.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Curve25519.Curve25519

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Crypto.Sha512.Spec
open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Curve25519.Curve25519
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Curve25519.Curve25519
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open scoped LeanQbe.T.FC

local macro "step_addr" : tactic => `(tactic| (
  repeat (first
    | refine wp_sext0 ?_
    | refine wp_sext1 ?_
    | refine wp_sext2 ?_
    | refine wp_sext31 ?_
    | refine wp_sext32 ?_
    | refine wp_mul_0_8 ?_
    | refine wp_mul_0_16 ?_
    | refine wp_mul_1_16 ?_
    | refine wp_mul_2_16 ?_
    | refine wp_let_add_0 rfl ?_
    | refine wp_let_add_var ?_
    | refine wp_let_add_imm ?_)))

private theorem ed25519SignSpec_eq_some {seedBs msgBs sigBs : List UInt8}
    (hseed : seedBs.length = 32) (hsign : ed25519SignSpec seedBs msgBs = some sigBs) :
    let az := sha512 seedBs
    let az0 := az.take 32
    let az1 := az.drop 32
    let aBs := clampScalarBytes az0
    let pubBs := edDerivePubkeySpec az0
    let rBs := edScalarReduceBytes (sha512 (az1 ++ msgBs))
    let sigR := edScalarmultBaseSpec rBs
    let kBs := edScalarReduceBytes (sha512 (sigR ++ pubBs ++ msgBs))
    let sigS := edScalarMulAddBytes kBs aBs rBs
    sigBs = sigR ++ sigS := by
  dsimp only
  unfold ed25519SignSpec at hsign
  simp only [hseed, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsign
  have haz0L : ((sha512 seedBs).take 32).length = 32 := by simp [sha512_length]
  rw [← clampScalarBytes_eq_natToLEBytes_clamp haz0L] at hsign
  exact hsign.symm

/-- Canonical FrameCalc V2.9 WP proof for `bssl_ed25519_sign` (`Spec.ed25519SignSpec` + 10-buffer
stack zeroization). -/
public theorem bssl_ed25519_sign_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hSha : Γ.Has "asym_sha512_3part" (asymSha5123PartSpec ro))
    (hDer : Γ.Has "ed25519_derive_pubkey_bytes" ed25519DerivePubkeyBytesSpec)
    (hRed : Γ.Has "ed25519_scalar_reduce_bytes" ed25519ScalarReduceBytesSpec)
    (hSmB : Γ.Has "ed25519_scalarmult_base_bytes" ed25519ScalarmultBaseBytesSpec)
    (hMul : Γ.Has "ed25519_scalar_muladd_bytes" ed25519ScalarMuladdBytesSpec)
    (hCpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ a m Q X, bsslEd25519SignSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_ed25519_sign_body a m Q X := by
  rintro ⟨seedPtr, msgPtr, msgLen, outPtr, ⟨⟩⟩ m Q X hspec
  refine Base.wp_to_wpRoInd ?_; dsimp only [Func.wp, bssl_ed25519_sign_body]
  dsimp only [bsslEd25519SignSpec] at hspec
  by_cases hNull : seedPtr = 0#64 ∨ outPtr = 0#64 ∨ (msgLen ≠ 0#64 ∧ msgPtr = 0#64)
  · rw [ite_eq_left hNull] at hspec
    by_cases hs0 : seedPtr = 0#64
    · subst hs0; exact wp_jnz_eq0_zero hspec
    · refine wp_jnz_eq0_ne hs0 ?_
      by_cases ho0 : outPtr = 0#64
      · subst ho0; exact wp_jnz_eq0_zero hspec
      · refine wp_jnz_eq0_ne ho0 ?_
        have ⟨hml, hmp⟩ : msgLen ≠ 0#64 ∧ msgPtr = 0#64 := by
          rcases hNull with h | h | h
          · exact absurd h hs0
          · exact absurd h ho0
          · exact h
        subst hmp
        refine wp_join_group (fun () _ => False) (fun _ _ _ h => False.elim h) fun _ _ =>
          wp_jnz_ugt0_pos hml (wp_jnz_eq0_zero hspec)
  · rw [ite_eq_right hNull] at hspec
    obtain ⟨seedBs, msgBs, sigBs, R, hseedL, hmsgL, hSignEq, hmOut, hseedM, hmsgM, hQOk⟩ := hspec
    have hsNe : seedPtr ≠ 0#64 := fun h => hNull (Or.inl h)
    have hoNe : outPtr ≠ 0#64 := fun h => hNull (Or.inr (Or.inl h))
    have hmOk : msgLen = 0#64 ∨ msgPtr ≠ 0#64 := by
      by_cases h0 : msgLen = 0#64
      · exact Or.inl h0
      · exact Or.inr fun h => hNull (Or.inr (Or.inr ⟨h0, h⟩))
    have hmsgLt : msgBs.length < 2 ^ 64 := hmsgL ▸ msgLen.isLt
    have hmsgBv : BitVec.ofNat 64 msgBs.length = msgLen := by rw [hmsgL]; simp
    have hmsgM' : msgBs.length > 0 → MemBytesReadable m msgPtr msgBs := fun hpos =>
      hmsgM (fun hz => by
        have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
        rw [hz, h0] at hmsgL; omega)
    refine wp_jnz_eq0_ne hsNe (wp_jnz_eq0_ne hoNe ?_)
    refine wp_join_group (fun () m1 => m1 = m) (fun _ () m1 hm1 => ?_) fun _ hJ => by
      dsimp only [wp, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i64]
      exact ⟨fun hgt => ⟨fun heq => by
          rcases hmOk with rfl | hne
          · exact absurd hgt (by decide)
          · exact absurd (beq_iff_eq.mp heq) hne,
        fun _ => hJ () m rfl⟩, fun _ => hJ () m rfl⟩
    subst m1; have hm0 : Eq m m := rfl
    refine wp_sa_z1 64 7 hm0 fun pAz _ h1 dAz hdAz => wp_sa_z1 32 3 h1 fun pA32 _ h2 dA32 hdA32 =>
      wp_sa_z1 32 3 h2 fun pPub _ h3 dPub hdPub => wp_sa_z1 64 7 h3 fun pRH _ h4 dRH hdRH =>
      wp_sa_z1 32 3 h4 fun pR32 _ h5 dR32 hdR32 => wp_sa_z1 64 7 h5 fun pKH _ h6 dKH hdKH =>
      wp_sa_z1 64 7 h6 fun pBc _ h7 dBc hdBc => wp_sa_z1 32 3 h7 fun pK32 _ h8 dK32 hdK32 =>
      wp_sa_z1 32 3 h8 fun pSigR _ h9 dSigR hdSigR =>
      wp_sa_z1 32 3 h9 fun pSigS _ h10 dSigS hdSigS => ?_
    refine wp_sa_region h10 ⟨by decide, ⟨16, rfl⟩, by decide⟩ fun pDum _ hmD dDum hdDum => ?_
    refine wp_zero_u8_0 hmD (by decide) (by decide) fun _ hmD0 => ?_
    refine wp_sa_z8 48 5 hmD0 fun pAzv mS0 hmS0 dAzv hdAzv => ?_
    refine wp_fill_ivec3 pAzv seedPtr 32#64 pDum 0#64 pDum 0#64
      rfl rfl rfl rfl rfl rfl hmS0 fun mS1 hmS1 => ?_
    obtain ⟨azBs, hazBs⟩ : ∃ x, x = sha512 seedBs := ⟨_, rfl⟩
    obtain ⟨az0, haz0⟩ : ∃ x, x = azBs.take 32 := ⟨_, rfl⟩
    obtain ⟨az1, haz1⟩ : ∃ x, x = azBs.drop 32 := ⟨_, rfl⟩
    obtain ⟨aBs, haBs⟩ : ∃ x, x = clampScalarBytes az0 := ⟨_, rfl⟩
    obtain ⟨pubBs, hpubBs⟩ : ∃ x, x = edDerivePubkeySpec az0 := ⟨_, rfl⟩
    obtain ⟨rHash, hrHash⟩ : ∃ x, x = sha512 (az1 ++ msgBs) := ⟨_, rfl⟩
    obtain ⟨rBs, hrBs⟩ : ∃ x, x = edScalarReduceBytes rHash := ⟨_, rfl⟩
    obtain ⟨sigR, hsigR⟩ : ∃ x, x = edScalarmultBaseSpec rBs := ⟨_, rfl⟩
    obtain ⟨kHash, hkHash⟩ : ∃ x, x = sha512 (sigR ++ pubBs ++ msgBs) := ⟨_, rfl⟩
    obtain ⟨kBs, hkBs⟩ : ∃ x, x = edScalarReduceBytes kHash := ⟨_, rfl⟩
    obtain ⟨sigS, hsigS⟩ : ∃ x, x = edScalarMulAddBytes kBs aBs rBs := ⟨_, rfl⟩
    have hSpecEq : sigBs = sigR ++ sigS := by
      have h := ed25519SignSpec_eq_some hseedL hSignEq
      dsimp only at h
      rw [← hazBs, ← haz0, ← haz1, ← haBs, ← hpubBs, ← hrHash, ← hrBs, ← hsigR,
        ← hkHash, ← hkBs, ← hsigS] at h
      exact h
    have hazL : azBs.length = 64 := hazBs ▸ sha512_length _
    have haz0L : az0.length = 32 := by rw [haz0]; simp [hazL]
    have haz1L : az1.length = 32 := by rw [haz1]; simp [hazL]
    have haL : aBs.length = 32 := haBs ▸ clampScalarBytes_length32 haz0L
    have hpubL : pubBs.length = 32 := hpubBs ▸ edDerivePubkeySpec_length _
    have hrHL : rHash.length = 64 := hrHash ▸ sha512_length _
    have hrL : rBs.length = 32 := hrBs ▸ edScalarReduceBytes_length _
    have hsRL : sigR.length = 32 := hsigR ▸ edScalarmultBaseSpec_length _
    have hkHL : kHash.length = 64 := hkHash ▸ sha512_length _
    have hkL : kBs.length = 32 := hkBs ▸ edScalarReduceBytes_length _
    have hsSL : sigS.length = 32 := hsigS ▸ edScalarMulAddBytes_length _ _ _
    let F0 : Mem 64 → Prop :=
      region pDum 1 ⋆ Ivec3Mem pAzv seedPtr 32#64 pDum 0#64 pDum 0#64
    let RRest : Mem 64 → Prop :=
      region pRH 64 ⋆ region pR32 32 ⋆ region pKH 64 ⋆ region pBc 64 ⋆
      region pK32 32 ⋆ region pSigR 32 ⋆ region pSigS 32
    let FAz : Mem 64 → Prop :=
      bytes pAz az0 ⋆ bytes (pAz + 32#64) az1 ⋆ bytes pA32 aBs ⋆ bytes pPub pubBs
    let FR : Mem 64 → Prop :=
      bytes pRH rHash ⋆ bytes pR32 rBs ⋆ bytes pSigR sigR
    let FK : Mem 64 → Prop :=
      bytes pKH kHash ⋆ bytes pBc (aBs ++ rBs) ⋆ bytes pK32 kBs ⋆ bytes pSigS sigS
    refine wp_abs_qx fun Q' X' _ _ => ?_
    refine wp_join_group (fun (ok, ()) m1 => ok = 1#32 ∧
        (bytes pAz azBs ⋆ region pA32 32 ⋆ region pPub 32 ⋆ RRest ⋆ F0 ⋆ Eq m) m1) ?_ ?_
    · rintro _ ⟨ok1, ⟨⟩⟩ m1 ⟨hok1, hm1⟩; subst hok1
      refine wp_join_group (fun (ok, ()) m2 => ok = 1#32 ∧ (FAz ⋆ RRest ⋆ F0 ⋆ Eq m) m2) ?_ ?_
      · rintro _ ⟨ok2, ⟨⟩⟩ m2 ⟨hok2, hm2⟩; subst hok2
        refine wp_join_group (fun (ok, ()) m3 => ok = 1#32 ∧
            (FAz ⋆ FR ⋆ region pKH 64 ⋆ region pBc 64 ⋆ region pK32 32 ⋆
              region pSigS 32 ⋆ F0 ⋆ Eq m) m3) ?_ ?_
        · rintro _ ⟨ok3, ⟨⟩⟩ m3 ⟨hok3, hm3⟩; subst hok3
          refine wp_join_group (fun (ok, ()) m4 => ok = 1#32 ∧
              (FAz ⋆ FR ⋆ bytes pKH kHash ⋆ region pBc 64 ⋆ region pK32 32 ⋆
                region pSigS 32 ⋆ F0 ⋆ Eq m) m4) ?_ ?_
          · rintro _ ⟨ok4, ⟨⟩⟩ m4 ⟨hok4, hm4⟩; subst hok4
            refine wp_join_group (fun (ok, ()) m5 => ok = 1#32 ∧ (FAz ⋆ FR ⋆ FK ⋆ F0 ⋆ Eq m) m5)
              ?_ ?_
            · rintro _ ⟨ok5, ⟨⟩⟩ m5 ⟨hok5, hm5⟩; subst hok5
              refine wp_join_group (fun () m6 =>
                  (region pSigR 32 ⋆ region pSigS 32 ⋆ region pAz 64 ⋆ region pA32 32 ⋆
                    region pPub 32 ⋆ region pRH 64 ⋆ region pR32 32 ⋆ region pKH 64 ⋆
                    region pBc 64 ⋆ region pK32 32 ⋆ (region pDum 1 ⋆ region pAzv 48 ⋆
                    bytes outPtr sigBs ⋆ R)) m6) ?_ ?_
              · rintro _ ⟨⟩ m6 hm6
                refine wp_memzero_0 pSigR hZero (by decide) (by fperm hm6) fun _ z1 => ?_
                refine wp_memzero_0 pSigS hZero (by decide) (by fperm z1) fun _ z2 => ?_
                refine wp_memzero_0 pAz hZero (by decide) (by fperm z2) fun _ z3 => ?_
                refine wp_memzero_0 pA32 hZero (by decide) (by fperm z3) fun _ z4 => ?_
                refine wp_memzero_0 pPub hZero (by decide) (by fperm z4) fun _ z5 => ?_
                refine wp_memzero_0 pRH hZero (by decide) (by fperm z5) fun _ z6 => ?_
                refine wp_memzero_0 pR32 hZero (by decide) (by fperm z6) fun _ z7 => ?_
                refine wp_memzero_0 pKH hZero (by decide) (by fperm z7) fun _ z8 => ?_
                refine wp_memzero_0 pBc hZero (by decide) (by fperm z8) fun _ z9 => ?_
                refine wp_memzero_0 pK32 hZero (by decide) (by fperm z9) fun mZ hmZ => ?_
                have hReg : ((bytes outPtr sigBs ⋆ R) ⋆ region pAz 64 ⋆
                    region pA32 32 ⋆ region pPub 32 ⋆ region pRH 64 ⋆ region pR32 32 ⋆
                    region pKH 64 ⋆ region pBc 64 ⋆ region pK32 32 ⋆ region pSigR 32 ⋆
                    region pSigS 32 ⋆ region pDum 1 ⋆ region pAzv 48) mZ := by fperm hmZ
                exact hdAzv (1#32, ()) mZ _ hReg fun _ u1 =>
                  hdDum (1#32, ()) _ _ u1 fun _ u2 => hdSigS (1#32, ()) _ _ u2 fun _ u3 =>
                  hdSigR (1#32, ()) _ _ u3 fun _ u4 => hdK32 (1#32, ()) _ _ u4 fun _ u5 =>
                  hdBc (1#32, ()) _ _ u5 fun _ u6 => hdKH (1#32, ()) _ _ u6 fun _ u7 =>
                  hdR32 (1#32, ()) _ _ u7 fun _ u8 => hdRH (1#32, ()) _ _ u8 fun _ u9 =>
                  hdPub (1#32, ()) _ _ u9 fun _ u10 => hdA32 (1#32, ()) _ _ u10 fun _ u11 =>
                  hdAz (1#32, ()) _ _ u11 hQOk
              · intro J6 hJ6; refine wp_jnz_ne0_1 ?_
                have hmOut' := sep_subst_eq_l (by fperm hm5) hmOut
                have hOutSp := region_split_sep (p := outPtr) (a := 32) (b := 32) (by decide)
                  (by fperm hmOut')
                step_addr
                refine wp_call_memcpy_disj outPtr pSigR hCpy rfl rfl hsRL (by decide)
                  (by fperm hOutSp)
                  (R_src := region (outPtr + 32#64) 32 ⋆ R ⋆ FAz ⋆
                    bytes pRH rHash ⋆ bytes pR32 rBs ⋆ FK ⋆ F0)
                  (fun _ hmr => by dsimp only [FR] at hmr; fperm hmr)
                  fun _ hc1 => ?_
                step_addr
                refine wp_call_memcpy_disj (outPtr + 32#64) pSigS hCpy rfl rfl hsSL (by decide)
                  (by fperm hc1)
                  (R_src := bytes outPtr sigR ⋆ R ⋆ FAz ⋆ FR ⋆
                    bytes pKH kHash ⋆ bytes pBc (aBs ++ rBs) ⋆ bytes pK32 kBs ⋆ F0)
                  (fun _ hmr => by dsimp only [FK] at hmr; fperm hmr)
                  fun _ hc2 => ?_
                have hOutM := bytes_append_sep (p := outPtr) (a := sigR) (b := sigS)
                  (by omega) (by rw [hsRL]; fperm hc2)
                rw [← hSpecEq] at hOutM
                dsimp only [FAz, FR, FK, F0] at hOutM
                have hAzM := bytes_append_sep (p := pAz) (a := az0) (b := az1)
                  (by omega) (by rw [haz0L]; fperm hOutM)
                have hAzEq : az0 ++ az1 = azBs := by rw [haz0, haz1, List.take_append_drop]
                rw [hAzEq] at hAzM
                have g1 := bytes_to_region_sep (p := pSigR) hsRL (by fperm hAzM)
                have g2 := bytes_to_region_sep (p := pSigS) hsSL (by fperm g1)
                have g3 := bytes_to_region_sep (p := pAz) hazL (by fperm g2)
                have g4 := bytes_to_region_sep (p := pA32) haL (by fperm g3)
                have g5 := bytes_to_region_sep (p := pPub) hpubL (by fperm g4)
                have g6 := bytes_to_region_sep (p := pRH) hrHL (by fperm g5)
                have g7 := bytes_to_region_sep (p := pR32) hrL (by fperm g6)
                have g8 := bytes_to_region_sep (p := pKH) hkHL (by fperm g7)
                have g9 := bytes_to_region_sep (p := pBc)
                  (show (aBs ++ rBs).length = 64 by rw [List.length_append, haL, hrL])
                  (by fperm g8)
                have g10 := bytes_to_region_sep (p := pK32) hkL (by fperm g9)
                have g11 := ivec3Mem_to_region (by fperm g10)
                exact hJ6 () _ (by fperm g11)
            · intro J5 hJ5; refine wp_jnz_ne0_1 ?_
              have hBcSp := region_split_sep (p := pBc) (a := 32) (b := 32) (by decide)
                (by fperm hm4)
              step_addr
              refine wp_call_memcpy_disj pBc pA32 hCpy rfl rfl haL (by decide)
                (by fperm hBcSp)
                (R_src := region (pBc + 32#64) 32 ⋆ bytes pAz az0 ⋆ bytes (pAz + 32#64) az1 ⋆
                  bytes pPub pubBs ⋆ FR ⋆ bytes pKH kHash ⋆ region pK32 32 ⋆ region pSigS 32 ⋆
                  F0 ⋆ Eq m)
                (fun _ hmr => by dsimp only [FAz] at hmr; fperm hmr)
                fun _ hbc1 => ?_
              step_addr
              refine wp_call_memcpy_disj (pBc + 32#64) pR32 hCpy rfl rfl hrL (by decide)
                (by fperm hbc1)
                (R_src := bytes pBc aBs ⋆ FAz ⋆ bytes pRH rHash ⋆ bytes pSigR sigR ⋆
                  bytes pKH kHash ⋆ region pK32 32 ⋆ region pSigS 32 ⋆ F0 ⋆ Eq m)
                (fun _ hmr => by dsimp only [FR] at hmr; fperm hmr)
                fun _ hbc2 => ?_
              have hBcM := bytes_append_sep (p := pBc) (a := aBs) (b := rBs)
                (by omega) (by rw [haL]; fperm hbc2)
              refine wp_join_group (fun (ok, ()) m5 => ok = 1#32 ∧ (FAz ⋆ FR ⋆ FK ⋆ F0 ⋆ Eq m) m5)
                (fun _ xs m5 h5 => hJ5 xs m5 h5) fun J5i hJ5i => ?_
              step_addr
              refine wp_call_bytes6_1in pKH pK32 hRed rfl rfl hkHL (by decide) (by decide)
                trivial (by fperm hBcM) fun _ hmK32 => ?_
              rw [← hkBs] at hmK32; refine wp_jnz_ne1_ok ?_; step_addr
              have hBcL : (aBs ++ rBs).length = 64 := by rw [List.length_append, haL, hrL]
              refine wp_call_bytes6_2in pK32 pBc pSigS (in1Bs := aBs ++ rBs) hMul rfl rfl rfl
                hkL hBcL (by decide) (by decide) (by decide) trivial
                (by fperm hmK32) fun _ hmSS => ?_
              rw [List.take_left' haL, List.drop_left' haL, ← hsigS] at hmSS
              refine wp_jnz_ne1_ok ?_
              exact hJ5i (1#32, ()) _ ⟨rfl, by dsimp only [FK]; fperm hmSS⟩
          · intro J4 hJ4; refine wp_jnz_ne0_1 ?_
            refine wp_sa_z8 48 5 hm3 fun pKv mK0 hmK0 dKv hdKv => ?_
            obtain ⟨_, _, _, _, _, _, hKv0⟩ := region_to_ivec3Mem hmK0
            have ha1 : pKv + 24#64 = pKv + 16#64 + 8#64 := by bv_omega
            have ha2 : pKv + 40#64 = pKv + 32#64 + 8#64 := by bv_omega
            unfold Ivec3Mem at hKv0; rw [ha1, ha2] at hKv0
            step_addr; refine wp_store_cell64_at pKv pSigR rfl rfl (by fperm hKv0) fun _ hKv1 => ?_
            refine wp_ivec_len pKv pKv (by simp [Base.bv64_signExtend_zero]) (l := 32#64) rfl
              (by fperm hKv1) fun _ hKv2 => ?_
            step_addr
            refine wp_store_cell64_at (pKv + 16#64) pPub rfl rfl (by fperm hKv2) fun _ hKv3 => ?_
            refine wp_ivec_len pKv (pKv + 16#64) (by simp [Base.bv64_signExtend_one]) (l := 32#64)
              rfl (by fperm hKv3) fun _ hKv4 => ?_
            refine wp_ivec_slot pKv (pKv + 32#64)
              (by rw [Base.bv64_signExtend_two, bv_m2_16]) (d := msgPtr) (l := msgLen)
              rfl rfl (by fperm hKv4) fun mK1 hmK1 => ?_
            refine wp_join_group (fun (ok, ()) m4 => ok = 1#32 ∧
                (FAz ⋆ FR ⋆ bytes pKH kHash ⋆ region pBc 64 ⋆ region pK32 32 ⋆
                  region pSigS 32 ⋆ F0 ⋆ region pKv 48 ⋆ Eq m) m4)
              (fun _ ⟨ok4, ⟨⟩⟩ m4 ⟨hok4, hm4⟩ => by
                subst hok4
                exact hdKv (1#32, ()) m4 _ (by fperm hm4) fun _ hu =>
                  hJ4 (1#32, ()) _ ⟨rfl, by fperm hu⟩)
              fun J4i hJ4i => ?_
            step_addr
            have hKvM : ∃ Rv, (Ivec3Mem pKv pSigR 32#64 pPub 32#64 msgPtr msgLen ⋆ Rv) mK1 :=
              ⟨_, by unfold Ivec3Mem; rw [ha1, ha2]; fperm hmK1⟩
            have hmK1' : (region pKH 64 ⋆
                (Ivec3Mem pKv pSigR 32#64 pPub 32#64 msgPtr msgLen ⋆ FAz ⋆ FR ⋆
                  region pBc 64 ⋆ region pK32 32 ⋆ region pSigS 32 ⋆ F0 ⋆ Eq m)) mK1 := by
              unfold Ivec3Mem; rw [ha1, ha2]; fperm hmK1
            have hLift4 : (Eq m ⋆ (region pKH 64 ⋆
                Ivec3Mem pKv pSigR 32#64 pPub 32#64 msgPtr msgLen ⋆ FAz ⋆ FR ⋆
                region pBc 64 ⋆ region pK32 32 ⋆ region pSigS 32 ⋆ F0)) mK1 := by fperm hmK1'
            have hSigRM : MemBytesReadable mK1 pSigR sigR :=
              ⟨_, by dsimp only [FR] at hmK1'; unfold bytes at hmK1'; fperm hmK1'⟩
            have hPubM : MemBytesReadable mK1 pPub pubBs :=
              ⟨_, by dsimp only [FAz] at hmK1'; unfold bytes at hmK1'; fperm hmK1'⟩
            refine wp_call_has hSha (fun r m4 => r.1 = 1#32 ∧ (bytes pKH kHash ⋆
                Ivec3Mem pKv pSigR 32#64 pPub 32#64 msgPtr msgLen ⋆ FAz ⋆ FR ⋆
                region pBc 64 ⋆ region pK32 32 ⋆ region pSigS 32 ⋆ F0 ⋆ Eq m) m4)
              (by dsimp only [asymSha5123PartSpec, vals, Arg.val]
                  exact ⟨pSigR, pPub, msgPtr, sigR, pubBs, msgBs, _, by omega, by omega, hmsgLt,
                    hmK1', by rw [hsRL, hpubL, hmsgBv]; exact hKvM,
                    fun _ => hSigRM, fun _ => hPubM,
                    fun h => memBytesReadable_lift hLift4 (hmsgM' h),
                    fun _ h => ⟨rfl, by rw [← hkHash] at h; unfold bytes; fperm h⟩⟩)
              fun ⟨rk, ⟨⟩⟩ m4 ⟨hrk, hm4⟩ => ?_
            subst hrk; refine wp_jnz_eq0_1 ?_
            have hKvR := ivec3Mem_to_region (by fperm hm4)
            exact hJ4i (1#32, ()) _ ⟨rfl, by fperm hKvR⟩
        · intro J3 hJ3; refine wp_jnz_ne0_1 ?_
          refine wp_sa_z8 48 5 hm2 fun pRv mR0 hmR0 dRv hdRv => ?_
          obtain ⟨_, _, _, _, _, _, hRv0⟩ := region_to_ivec3Mem hmR0
          have ha1 : pRv + 24#64 = pRv + 16#64 + 8#64 := by bv_omega
          have ha2 : pRv + 40#64 = pRv + 32#64 + 8#64 := by bv_omega
          unfold Ivec3Mem at hRv0; rw [ha1, ha2] at hRv0
          step_addr
          refine wp_store_cell64_at pRv (pAz + 32#64) rfl rfl (by fperm hRv0) fun _ hRv1 => ?_
          refine wp_ivec_len pRv pRv (by simp [Base.bv64_signExtend_zero]) (l := 32#64) rfl
            (by fperm hRv1) fun _ hRv2 => ?_
          refine wp_ivec_slot pRv (pRv + 16#64) (by simp [Base.bv64_signExtend_one])
            (d := msgPtr) (l := msgLen) rfl rfl (by fperm hRv2) fun _ hRv3 => ?_
          refine wp_ivec_slot pRv (pRv + 32#64)
            (by rw [Base.bv64_signExtend_two, bv_m2_16]) (d := pDum) (l := 0#64)
            rfl rfl (by fperm hRv3) fun mR1 hmR1 => ?_
          refine wp_join_group (fun (ok, ()) m3 => ok = 1#32 ∧
              (FAz ⋆ FR ⋆ region pKH 64 ⋆ region pBc 64 ⋆ region pK32 32 ⋆
                region pSigS 32 ⋆ F0 ⋆ region pRv 48 ⋆ Eq m) m3)
            (fun _ ⟨ok3, ⟨⟩⟩ m3 ⟨hok3, hm3⟩ => by
              subst hok3
              exact hdRv (1#32, ()) m3 _ (by fperm hm3) fun _ hu =>
                hJ3 (1#32, ()) _ ⟨rfl, by fperm hu⟩)
            fun J3i hJ3i => ?_
          step_addr
          have hRvM : ∃ Rv, (Ivec3Mem pRv (pAz + 32#64) 32#64 msgPtr msgLen pDum 0#64 ⋆ Rv) mR1 :=
            ⟨_, by unfold Ivec3Mem; rw [ha1, ha2]; fperm hmR1⟩
          have hmR1' : (region pRH 64 ⋆
              (Ivec3Mem pRv (pAz + 32#64) 32#64 msgPtr msgLen pDum 0#64 ⋆ FAz ⋆
                region pR32 32 ⋆ region pKH 64 ⋆ region pBc 64 ⋆ region pK32 32 ⋆
                region pSigR 32 ⋆ region pSigS 32 ⋆ F0 ⋆ Eq m)) mR1 := by
            unfold Ivec3Mem RRest at *; rw [ha1, ha2]; fperm hmR1
          have hLift3 : (Eq m ⋆ (region pRH 64 ⋆
              Ivec3Mem pRv (pAz + 32#64) 32#64 msgPtr msgLen pDum 0#64 ⋆ FAz ⋆
              region pR32 32 ⋆ region pKH 64 ⋆ region pBc 64 ⋆ region pK32 32 ⋆
              region pSigR 32 ⋆ region pSigS 32 ⋆ F0)) mR1 := by fperm hmR1'
          have hAz1M : MemBytesReadable mR1 (pAz + 32#64) az1 :=
            ⟨_, by dsimp only [FAz] at hmR1'; unfold bytes at hmR1'; fperm hmR1'⟩
          refine wp_call_has hSha (fun r m3 => r.1 = 1#32 ∧ (bytes pRH rHash ⋆
              Ivec3Mem pRv (pAz + 32#64) 32#64 msgPtr msgLen pDum 0#64 ⋆ FAz ⋆
              region pR32 32 ⋆ region pKH 64 ⋆ region pBc 64 ⋆ region pK32 32 ⋆
              region pSigR 32 ⋆ region pSigS 32 ⋆ F0 ⋆ Eq m) m3)
            (by dsimp only [asymSha5123PartSpec, vals, Arg.val]
                exact ⟨pAz + 32#64, msgPtr, pDum, az1, msgBs, [], _, by omega, hmsgLt, by decide,
                  hmR1', by rw [haz1L, hmsgBv]; exact hRvM,
                  fun _ => hAz1M, fun h => memBytesReadable_lift hLift3 (hmsgM' h),
                  (fun h => nomatch h),
                  fun _ h => ⟨rfl, by simp only [List.append_nil, ← hrHash] at h
                                      unfold bytes; fperm h⟩⟩)
            fun ⟨rr, ⟨⟩⟩ m3 ⟨hrr, hm3⟩ => ?_
          subst hrr; refine wp_jnz_eq0_1 ?_; step_addr
          refine wp_call_bytes6_1in pRH pR32 hRed rfl rfl hrHL (by decide) (by decide)
            trivial (by fperm hm3) fun _ hmR32 => ?_
          rw [← hrBs] at hmR32; refine wp_jnz_ne1_ok ?_; step_addr
          refine wp_call_bytes6_1in pR32 pSigR hSmB rfl rfl hrL (by decide) (by decide)
            trivial (by fperm hmR32) fun _ hmSR => ?_
          rw [← hsigR] at hmSR; refine wp_jnz_ne1_ok ?_
          have hRvR := ivec3Mem_to_region (by fperm hmSR)
          exact hJ3i (1#32, ()) _ ⟨rfl, by dsimp only [FR]; fperm hRvR⟩
      · intro J2 hJ2; refine wp_jnz_ne0_1 ?_
        have hAzSp := bytes_split_sep (p := pAz) (bs := azBs) (k := 32)
          (by omega) (by omega) (by fperm hm1)
        rw [← haz0, ← haz1] at hAzSp; step_addr
        refine wp_call_memcpy_disj pA32 pAz hCpy rfl rfl haz0L (by decide)
          (by fperm hAzSp)
          (R_src := bytes (pAz + 32#64) az1 ⋆ region pPub 32 ⋆ RRest ⋆ F0 ⋆ Eq m)
          (fun _ hmr => by fperm hmr) fun _ hmC1 => ?_
        step_addr
        have hld0 := load_byte_of_memBytesReadable
          (memBytesReadable_of_sep (by unfold bytes at hmC1; exact hmC1))
          (i := 0) (by omega) (by omega)
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hld0
        refine ⟨(az0[0]'(by omega)).toBitVec, hld0, ?_⟩
        refine wp_let_eval (wp_let_eval (wp_let_eval ?_))
        dsimp only [op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i32, i64]
        have hst0 := store_byte_in_bytes (p := pA32) (bs := az0) 0
          ((BitVec.setWidth 32 (az0[0]'(by omega)).toBitVec &&& 248#32).setWidth 8)
          (by omega) (by omega) hmC1
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hst0
        refine ⟨hst0.1, ?_⟩
        have hmC2 := hst0.2; rw [bv_u8_clamp0] at hmC2
        let az0' := az0.set 0 ((az0[0]'(by omega)) &&& 0xf8)
        have haz0'L : az0'.length = 32 := by simp [az0', haz0L]
        have haz0'31 : az0'[31]'(by omega) = az0[31]'(by omega) := by simp [az0']
        change (bytes pA32 az0' ⋆ _) _ at hmC2; step_addr
        have hld31 := load_byte_of_memBytesReadable
          (memBytesReadable_of_sep (by unfold bytes at hmC2; exact hmC2))
          (i := 31) (by omega) (by omega)
        refine ⟨(az0'[31]'(by omega)).toBitVec, hld31, ?_⟩
        refine wp_let_eval (wp_let_eval (wp_let_eval (wp_let_eval ?_)))
        dsimp only [op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i32, i64]
        have hst31 := store_byte_in_bytes (p := pA32) (bs := az0') 31
          (((BitVec.setWidth 32 (az0'[31]'(by omega)).toBitVec &&& 127#32) ||| 64#32).setWidth 8)
          (by omega) (by omega) hmC2
        have hset31 : az0'.set 31 (UInt8.ofBitVec
            (((BitVec.setWidth 32 (az0'[31]'(by omega)).toBitVec &&& 127#32) |||
              64#32).setWidth 8)) = aBs := by
          rw [bv_u8_clamp31, haz0'31]; dsimp only [az0']
          rw [clampScalarBytes_eq_set az0 haz0L, ← haBs]
        refine ⟨hst31.1, ?_⟩; dsimp only [lift1, lift2, Arg.val]
        have hmC3 := hst31.2; rw [hset31] at hmC3
        refine wp_join_group (fun (ok, ()) m2 => ok = 1#32 ∧ (FAz ⋆ RRest ⋆ F0 ⋆ Eq m) m2)
          (fun _ xs m2 h2 => hJ2 xs m2 h2) fun J2i hJ2i => ?_
        step_addr
        refine wp_call_bytes6_1in pAz pPub hDer rfl rfl haz0L (by decide) (by decide)
          trivial (by fperm hmC3) fun _ hmPub => ?_
        rw [← hpubBs] at hmPub
        refine wp_jnz_ne1_ok ?_; exact hJ2i (1#32, ()) _ ⟨rfl, by dsimp only [FAz]; fperm hmPub⟩
    · intro J1 hJ1; step_addr
      have hAzvM : ∃ Rv, (Ivec3Mem pAzv seedPtr 32#64 pDum 0#64 pDum 0#64 ⋆ Rv) mS1 :=
        ⟨_, by fperm hmS1⟩
      have hmS1' : (region pAz 64 ⋆
          (region pA32 32 ⋆ region pPub 32 ⋆ RRest ⋆ F0 ⋆ Eq m)) mS1 := by
        dsimp only [RRest, F0]; fperm hmS1
      have hLift1 : (Eq m ⋆ (region pAz 64 ⋆ region pA32 32 ⋆ region pPub 32 ⋆ RRest ⋆ F0)) mS1 :=
        by fperm hmS1'
      refine wp_call_has hSha (fun r m1 => r.1 = 1#32 ∧
          (bytes pAz azBs ⋆ region pA32 32 ⋆ region pPub 32 ⋆ RRest ⋆ F0 ⋆ Eq m) m1)
        (by dsimp only [asymSha5123PartSpec, vals, Arg.val]
            exact ⟨seedPtr, pDum, pDum, seedBs, [], [], _, by omega, by decide, by decide,
              hmS1', by rw [hseedL]; exact hAzvM,
              fun _ => memBytesReadable_lift hLift1 hseedM, (fun h => nomatch h),
              (fun h => nomatch h),
              fun _ h => ⟨rfl, by simp only [List.append_nil, ← hazBs] at h
                                  unfold bytes; fperm h⟩⟩)
        fun ⟨r1, ⟨⟩⟩ m1 ⟨hr1, hm1⟩ => ?_
      subst hr1; refine wp_jnz_eq0_1 ?_; exact hJ1 (1#32, ()) _ ⟨rfl, hm1⟩

#assert_std3 bssl_ed25519_sign_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Curve25519.Curve25519
