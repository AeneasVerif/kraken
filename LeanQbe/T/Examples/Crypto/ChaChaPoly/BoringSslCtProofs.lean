/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.ChaChaPoly.BoringSslProofs
public import LeanQbe.T.Examples.Crypto.ChaChaPoly.Proofs
public import LeanQbe.T.Examples.Crypto.CtKit
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.WPGenConjLemmas
import LeanQbe.T.WfLemmas
import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# BoringSSL-Fidelity ChaCha20-Poly1305 Constant-Time (`ObsSem.ct`) Proofs (`BoringSslCtProofs.lean`)

Proves (`<= std3`, `0` sorry, `0` ISA imports) exact microarchitectural DOIT constant-time
noninterference (`ObsSem.ct`) for all `21` functions in `chaChaPolyBsslMod`:
1. Exact `LeakTrace` definitions (`chachaCheckAliasLeak`, `chachaCopyBytesLeak`,
   `aeadChaChaBsslSealWorkLeak`, `aeadChaChaBsslOpenWorkLeak`, `aeadChaChaInplaceOpenEntryLeak`).
2. `chaChaPolyBsslCtEnv : WpEnvG LeakTrace` extending `chaChaPolyCtEnv` with:
   - `chacha20XorCoreBsslCtSpec` (disjoint ∨ exact in-place `out = inp`),
   - `chachaCheckAliasCtSpec` & `chachaCopyBytesCtSpec`,
   - stack-parametric `ObsSem.ct` specs for `aead_chacha20_poly1305_bssl_seal`,
     `aead_chacha20_poly1305_bssl_open` (disjoint & in-place), and
     `aead_chacha20_poly1305_bssl_open_inplace_entry`.
3. `chachaCheckAlias_isCT`, `chachaCheckAlias_noninterference`, `chacha20XorCore_inplace_ct`,
   and closed `chaChaPolyBsslMod_ct_ok : ModuleOkG ObsSem.ct chaChaPolyBsslCtEnv chaChaPolyBsslMod`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.ChaChaPoly

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.SemExt
open LeanQbe.T.Examples.Crypto.CtKit
open scoped LeanQbe.T.FC

/-! ## 1. Local CT Step Helpers -/

private theorem ct_evalBits_ugt_eq {n : Nat} (a b : BitVec n) :
    CmpOp.ugt.evalBits a b = b.ult a := rfl

local macro "ct_step_pure" : tactic => `(tactic|
  repeat (
    rw [wpGen_ct_let_eq]
    dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, lift3, liftCmp,
      Ty.hasFloat, Ty.isFloatTree]
    try simp only [Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, cast_eq,
      show (8 : Nat) ≤ 64 ↔ True by decide, show (16 : Nat) ≤ 64 ↔ True by decide,
      show (32 : Nat) ≤ 64 ↔ True by decide, true_and,
      evalBits_eq_beq, evalBits_ne_bne, evalBits_ult_eq, evalBits_ule_eq, ct_evalBits_ugt_eq]
    refine ⟨by first | rfl | decide, ?_⟩))

private theorem sep_eq_m_region {P : Mem 64 → Prop} {p : BitVec 64} {bs : List UInt8} {sz : Nat}
    {m m_all : Mem 64} (hbs : bs.length = sz) (hm : P m) (hall : (Eq m ⋆ bytes p bs) m_all) :
    (P ⋆ region p sz) m_all := by
  rw [bytes_eq_eq_At, sep_iff] at hall; rw [sep_iff]
  obtain ⟨m1, m2, hu, hd, rfl, h2⟩ := hall
  exact ⟨m, m2, hu, hd, hm, ⟨bs, hbs, h2.symm⟩⟩

private theorem bv64_cugtl_maxPt_ct {x : Nat} (hx : x < 2 ^ 64) :
    ((274877906880 : BitVec 64).ult (BitVec.ofNat 64 x)) = decide (aeadMaxPtLen < x) := by
  simpa only [show (274877906880 : BitVec 64) = BitVec.ofNat 64 aeadMaxPtLen from rfl] using
    bv64_ult_const_iff aeadMaxPtLen x (by unfold aeadMaxPtLen; omega) hx

/-! ## 2. Exact Microarchitectural `LeakTrace` Definitions & `chaChaPolyBsslCtEnv` -/

/-- Exact CT leakage trace of `chacha_check_alias`: `0` loads, `0` stores, `0` branches. -/
@[expose] public noncomputable def chachaCheckAliasLeak : LeakTrace := []

/-- Exact CT leakage trace of the byte-copy loop in `chacha_copy_bytes`. -/
@[expose] public noncomputable def chachaCopyBytesLoopLeak (dst src : BitVec 64) (total : Nat) :
    Nat → LeakTrace
  | 0 => []
  | rem + 1 =>
    let k := total - (rem + 1)
    [ .load i8 (src + BitVec.ofNat 64 k)
    , .store i8 (dst + BitVec.ofNat 64 k)
    , .branch (decide (k + 1 < total)) ] ++
      chachaCopyBytesLoopLeak dst src total rem

/-- Exact CT leakage trace of `chacha_copy_bytes(dst, src, n)`. -/
@[expose] public noncomputable def chachaCopyBytesLeak
    (dst src : BitVec 64) (n : Nat) : LeakTrace :=
  if n == 0 then [.branch true]
  else [.branch false] ++ chachaCopyBytesLoopLeak dst src n n

/-- Exact stack-parametric CT leakage trace of `aead_chacha20_poly1305_bssl_seal` on valid
disjoint or in-place (`out = pt`) inputs with private stack workspace `ws72`. -/
@[expose] public noncomputable def aeadChaChaBsslSealWorkLeak
    (out cfg60 aad : BitVec 64) (aadLen : Nat) (pt : BitVec 64) (ptLen : Nat)
    (ws72 : BitVec 64) : LeakTrace :=
  [ .load i64 (cfg60 + 44#64), .load i64 (cfg60 + 52#64)
  , .call "chacha_check_alias"
  , .branch false, .branch false, .branch false, .branch false
  , .call "chacha20_xor_core" ] ++
  chacha20XorCoreLeak out ws72 pt ptLen cfg60 ++
  [.call "chacha20_block"] ++ chacha20BlockLeak ws72 cfg60 (cfg60 + 32#64) ++
  [.call "poly1305_aead_mac"] ++
  poly1305AeadMacLeak (out + BitVec.ofNat 64 ptLen) ws72 aad aadLen out ptLen ++
  [.call "memzero_bytes"] ++ memzeroBytesLeak ws72 88

/-- Exact stack-parametric CT leakage trace of `aead_chacha20_poly1305_bssl_open` on valid
disjoint or in-place (`out = ct_tag`) inputs with private stack workspace `ws72`. -/
@[expose] public noncomputable def aeadChaChaBsslOpenWorkLeak
    (out cfg60 : BitVec 64) (maxOutLen : Nat) (aad : BitVec 64) (aadLen : Nat)
    (ct_tag : BitVec 64) (ctLen : Nat) (ws72 : BitVec 64) : LeakTrace :=
  [ .load i64 (cfg60 + 44#64), .load i64 (cfg60 + 52#64)
  , .call "chacha_check_alias"
  , .branch false, .branch false, .branch false, .branch false, .branch false
  , .call "chacha20_block" ] ++
  chacha20BlockLeak ws72 cfg60 (cfg60 + 32#64) ++
  [.call "poly1305_aead_mac"] ++
  poly1305AeadMacLeak (ws72 + 72#64) ws72 aad aadLen ct_tag ctLen ++
  [.call "ct_eq16"] ++ ctEq16Leak (ct_tag + BitVec.ofNat 64 ctLen) (ws72 + 72#64) ++
  [.call "chacha20_xor_core"] ++ chacha20XorCoreLeak out ws72 ct_tag ctLen cfg60 ++
  [.call "ct_mask_bytes"] ++ ctMaskBytesLeak out maxOutLen ++
  [.call "memzero_bytes"] ++ memzeroBytesLeak ws72 88

/-- Exact stack-parametric CT leakage trace of `aead_chacha20_poly1305_bssl_open_inplace_entry`. -/
@[expose] public noncomputable def aeadChaChaInplaceOpenEntryLeak
    (buf cfg60 : BitVec 64) (maxOutLen : Nat) (aad : BitVec 64) (aadLen : Nat)
    (src_ct_tag : BitVec 64) (ctLen : Nat) (ws72 : BitVec 64) : LeakTrace :=
  [.call "chacha_copy_bytes"] ++ chachaCopyBytesLeak buf src_ct_tag (ctLen + 16) ++
  [.call "aead_chacha20_poly1305_bssl_open"] ++
  aeadChaChaBsslOpenWorkLeak buf cfg60 maxOutLen aad aadLen buf ctLen ws72

/-- Exact in-place (`out = inp`) CT specification for `chacha20_xor_core`. -/
@[expose] public noncomputable def chacha20XorCoreInplaceCtSpec :
    SpecG LeakTrace [i64, i64, i64, i64, i64, i32] [] :=
  fun (out, ks64, inp, len, kn44, _, ()) m tr Q _ =>
    out = inp ∧
    ∃ (n : Nat) (R : Mem 64 → Prop), n < 2 ^ 64 ∧ len = BitVec.ofNat 64 n ∧
      (region out n ⋆ region ks64 64 ⋆ region kn44 44 ⋆ R) m ∧
      ∀ m', (region out n ⋆ region ks64 64 ⋆ region kn44 44 ⋆ R) m' →
        Q () m' (tr ++ chacha20XorCoreLeak out ks64 out n kn44)

/-- Disjunctive CT specification for `chacha20_xor_core` (disjoint ∨ exact in-place `out = inp`). -/
@[expose] public noncomputable def chacha20XorCoreBsslCtSpec :
    SpecG LeakTrace [i64, i64, i64, i64, i64, i32] [] :=
  fun args m tr Q X =>
    chaChaPolyCtEnv.call "chacha20_xor_core" [i64, i64, i64, i64, i64, i32] [] args m tr Q X ∨
      chacha20XorCoreInplaceCtSpec args m tr Q X

/-- CT specification for branchless `chacha_check_alias` (`0` branches, `0` memory events). -/
@[expose] public noncomputable def chachaCheckAliasCtSpec :
    SpecG LeakTrace [i64, i64, i64, i64] [i64] :=
  fun (in_p, in_len, out_p, out_len, ()) m tr Q _ =>
    Q (if chachaCheckAliasB in_p in_len out_p out_len then 1#64 else 0#64, ()) m tr

/-- CT specification for `chacha_copy_bytes`. -/
@[expose] public noncomputable def chachaCopyBytesCtSpec : SpecG LeakTrace [i64, i64, i64] [] :=
  fun (dst, src, len, ()) m tr Q _ =>
    ∃ (n : Nat) (R : Mem 64 → Prop), n < 2 ^ 64 ∧ len = BitVec.ofNat 64 n ∧
      (region dst n ⋆ region src n ⋆ R) m ∧
      ∀ m', (region dst n ⋆ region src n ⋆ R) m' →
        Q () m' (tr ++ chachaCopyBytesLeak dst src n)

/-- Stack-parametric CT specification for `aead_chacha20_poly1305_bssl_seal` covering BOTH
disjoint AND exact in-place (`out = pt`) valid calls (independent of all secret bytes). -/
@[expose] public noncomputable def aeadChaChaBsslSealCtSpec :
    SpecG LeakTrace [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (out, cfg60, aad, aad_len, pt, pt_len, ()) m tr Q _ =>
    ∃ (aadLen ptLen maxOutLen : Nat) (R : Mem 64 → Prop),
      aadLen < 2 ^ 64 ∧ ptLen ≤ aeadMaxPtLen ∧ ptLen + 16 ≤ maxOutLen ∧ maxOutLen < 2 ^ 64 ∧
      aad_len = BitVec.ofNat 64 aadLen ∧ pt_len = BitVec.ofNat 64 ptLen ∧
      ( -- Disjoint valid seal
        (chachaCheckAliasB pt pt_len out (BitVec.ofNat 64 maxOutLen) = true ∧
          (region out maxOutLen ⋆ region cfg60 44 ⋆
            array64 (cfg60 + 44#64) [12#64] ⋆
            array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
            region aad aadLen ⋆ region pt ptLen ⋆ R) m ∧
          ∀ (rc : BitVec 64) (ws72 : BitVec 64) m',
            (region out maxOutLen ⋆ region cfg60 44 ⋆
              array64 (cfg60 + 44#64) [12#64] ⋆
              array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
              region aad aadLen ⋆ region pt ptLen ⋆ R) m' →
            Q (rc, ()) m' (tr ++ aeadChaChaBsslSealWorkLeak out cfg60 aad aadLen pt ptLen ws72)) ∨
        -- Exact in-place (out = pt) valid seal
        (out = pt ∧
          (region out maxOutLen ⋆ region cfg60 44 ⋆
            array64 (cfg60 + 44#64) [12#64] ⋆
            array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
            region aad aadLen ⋆ R) m ∧
          ∀ (rc : BitVec 64) (ws72 : BitVec 64) m',
            (region out maxOutLen ⋆ region cfg60 44 ⋆
              array64 (cfg60 + 44#64) [12#64] ⋆
              array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
              region aad aadLen ⋆ R) m' →
            Q (rc, ()) m'
              (tr ++ aeadChaChaBsslSealWorkLeak out cfg60 aad aadLen out ptLen ws72)) )

/-- Stack-parametric CT specification for `aead_chacha20_poly1305_bssl_open` covering BOTH
disjoint AND exact in-place (`out = ct_tag`) valid calls (valid vs forged tags produce identical
microarchitectural traces). -/
@[expose] public noncomputable def aeadChaChaBsslOpenCtSpec :
    SpecG LeakTrace [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (out, cfg60, aad, aad_len, ct_tag, ct_tag_len, ()) m tr Q _ =>
    ∃ (aadLen ctLen maxOutLen : Nat) (R : Mem 64 → Prop),
      aadLen < 2 ^ 64 ∧ ctLen ≤ aeadMaxPtLen ∧ ctLen ≤ maxOutLen ∧ maxOutLen < 2 ^ 64 ∧
      aad_len = BitVec.ofNat 64 aadLen ∧ ct_tag_len = BitVec.ofNat 64 (ctLen + 16) ∧
      ( -- Disjoint valid open
        (chachaCheckAliasB ct_tag ct_tag_len out (BitVec.ofNat 64 maxOutLen) = true ∧
          (region out maxOutLen ⋆ region cfg60 44 ⋆
            array64 (cfg60 + 44#64) [12#64] ⋆
            array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
            region aad aadLen ⋆ region ct_tag (ctLen + 16) ⋆ R) m ∧
          ∀ (rc : BitVec 64) (ws72 : BitVec 64) m',
            (region out maxOutLen ⋆ region cfg60 44 ⋆
              array64 (cfg60 + 44#64) [12#64] ⋆
              array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
              region aad aadLen ⋆ region ct_tag (ctLen + 16) ⋆ R) m' →
            Q (rc, ()) m'
              (tr ++ aeadChaChaBsslOpenWorkLeak out cfg60 maxOutLen aad aadLen ct_tag ctLen ws72)) ∨
        -- Exact in-place (out = ct_tag) valid open
        (out = ct_tag ∧
          ∃ bufLen : Nat, ctLen + 16 ≤ bufLen ∧ maxOutLen ≤ bufLen ∧ bufLen ≤ 2 ^ 64 ∧
          (region out bufLen ⋆ region cfg60 44 ⋆
            array64 (cfg60 + 44#64) [12#64] ⋆
            array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
            region aad aadLen ⋆ R) m ∧
          ∀ (rc : BitVec 64) (ws72 : BitVec 64) m',
            (region out bufLen ⋆ region cfg60 44 ⋆
              array64 (cfg60 + 44#64) [12#64] ⋆
              array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
              region aad aadLen ⋆ R) m' →
            Q (rc, ()) m'
              (tr ++ aeadChaChaBsslOpenWorkLeak out cfg60 maxOutLen aad aadLen out ctLen ws72)) )

/-- Stack-parametric CT specification for `aead_chacha20_poly1305_bssl_open_inplace_entry`. -/
@[expose] public noncomputable def aeadChaChaInplaceOpenEntryCtSpec :
    SpecG LeakTrace [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (buf, cfg60, aad, aad_len, src_ct_tag, ct_tag_len, ()) m tr Q _ =>
    ∃ (aadLen ctLen maxOutLen : Nat) (R : Mem 64 → Prop),
      aadLen < 2 ^ 64 ∧ ctLen ≤ aeadMaxPtLen ∧ ctLen ≤ maxOutLen ∧ maxOutLen ≤ ctLen + 16 ∧
      aad_len = BitVec.ofNat 64 aadLen ∧ ct_tag_len = BitVec.ofNat 64 (ctLen + 16) ∧
      (region buf (ctLen + 16) ⋆ region cfg60 44 ⋆
        array64 (cfg60 + 44#64) [12#64] ⋆
        array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
        region aad aadLen ⋆ region src_ct_tag (ctLen + 16) ⋆ R) m ∧
      ∀ (rc : BitVec 64) (ws72 : BitVec 64) m',
        (region buf (ctLen + 16) ⋆ region cfg60 44 ⋆
          array64 (cfg60 + 44#64) [12#64] ⋆
          array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
          region aad aadLen ⋆ region src_ct_tag (ctLen + 16) ⋆ R) m' →
        Q (rc, ()) m'
          (tr ++ aeadChaChaInplaceOpenEntryLeak buf cfg60 maxOutLen aad aadLen
            src_ct_tag ctLen ws72)

/-- Complete 21-function BoringSSL-fidelity CT environment extending `chaChaPolyCtEnv`. -/
@[expose] public noncomputable def chaChaPolyBsslCtEnv : WpEnvG LeakTrace where
  call f as rs :=
    if f == "chacha20_xor_core" then
      ctEnvEntry [i64, i64, i64, i64, i64, i32] [] chacha20XorCoreBsslCtSpec as rs
    else if f == "chacha_check_alias" then
      ctEnvEntry [i64, i64, i64, i64] [i64] chachaCheckAliasCtSpec as rs
    else if f == "chacha_copy_bytes" then
      ctEnvEntry [i64, i64, i64] [] chachaCopyBytesCtSpec as rs
    else if f == "aead_chacha20_poly1305_bssl_seal" then
      ctEnvEntry [i64, i64, i64, i64, i64, i64] [i64] aeadChaChaBsslSealCtSpec as rs
    else if f == "aead_chacha20_poly1305_bssl_open" then
      ctEnvEntry [i64, i64, i64, i64, i64, i64] [i64] aeadChaChaBsslOpenCtSpec as rs
    else if f == "aead_chacha20_poly1305_bssl_open_inplace_entry" then
      ctEnvEntry [i64, i64, i64, i64, i64, i64] [i64] aeadChaChaInplaceOpenEntryCtSpec as rs
    else chaChaPolyCtEnv.call f as rs

private theorem bsslCtEnv_check_alias :
    chaChaPolyBsslCtEnv.call "chacha_check_alias" [i64, i64, i64, i64] [i64] =
      chachaCheckAliasCtSpec := by
  dsimp only [chaChaPolyBsslCtEnv, ctEnvEntry]
  rw [ite_eq_right (by decide), ite_eq_left (by decide), dite_eq_left ⟨rfl, rfl⟩]

private theorem chaChaPolyCtEnv_refines_bsslCtEnv :
    chaChaPolyCtEnv.Refines chaChaPolyBsslCtEnv := by
  intro f as bs args m tr Q X h
  dsimp only [chaChaPolyBsslCtEnv]
  cases h1 : (f == "chacha20_xor_core")
  · cases h2 : (f == "chacha_check_alias")
    · cases h3 : (f == "chacha_copy_bytes")
      · cases h4 : (f == "aead_chacha20_poly1305_bssl_seal")
        · cases h5 : (f == "aead_chacha20_poly1305_bssl_open")
          · cases h6 : (f == "aead_chacha20_poly1305_bssl_open_inplace_entry")
            · exact h
            · rw [eq_of_beq h6] at h; exact False.elim h
          · rw [eq_of_beq h5] at h; exact False.elim h
        · rw [eq_of_beq h4] at h; exact False.elim h
      · rw [eq_of_beq h3] at h; exact False.elim h
    · rw [eq_of_beq h2] at h; exact False.elim h
  · rw [eq_of_beq h1] at h ⊢
    rw [show chaChaPolyCtEnv.call "chacha20_xor_core" as bs =
      ctEnvEntry [i64, i64, i64, i64, i64, i32] [] _ as bs from rfl] at h
    simp only [↓reduceIte, ctEnvEntry] at h ⊢
    by_cases hty : as = [i64, i64, i64, i64, i64, i32] ∧ bs = []
    · rw [dite_eq_left hty] at h ⊢; rcases hty with ⟨rfl, rfl⟩; exact Or.inl h
    · rw [dite_eq_right hty] at h; exact False.elim h

/-! ## 3. Helper CT Proofs (`chacha_check_alias`, `chacha_copy_bytes`, `chacha20_xor_core`) -/

/-- CT soundness of `chacha_check_alias`: `0` branches, `0` memory events, exact return value. -/
private theorem chachaCheckAlias_ct_sound (Γ : WpEnvG LeakTrace) :
    ∀ args m tr Q X, chachaCheckAliasCtSpec args m tr Q X →
      Func.wpGen ObsSem.ct Γ chachaCheckAliasBody args m tr Q X := by
  rintro ⟨in_p, in_len, out_p, out_len, ⟨⟩⟩ m tr Q X hQ
  dsimp only [Func.wpGen, chachaCheckAliasBody]; t_ct_unfold
  simp only [CmpOp.evalBits, decide_eq_true_eq]
  exact chachaCheckAlias_eval_eq in_p in_len out_p out_len ▸ hQ

/-- `chacha_check_alias` satisfies SmoothCT `Func.IsCT` with empty leakage trace `[]`. -/
public theorem chachaCheckAlias_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT (Pub := Unit) (Sec := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × Mem 64)
      Γ chachaCheckAliasBody
      (fun () (in_p, in_len, out_p, out_len, _) => (in_p, in_len, out_p, out_len, ()))
      (fun () (_, _, _, _, m) => m)
      (fun () _ => True)
      (fun () => chachaCheckAliasLeak) := by
  rintro ⟨⟩ ⟨in_p, in_len, out_p, out_len, m⟩ tr₀ _
  exact chachaCheckAlias_ct_sound Γ (in_p, in_len, out_p, out_len, ()) m tr₀ _ _
    (by simp [chachaCheckAliasCtSpec, chachaCheckAliasLeak])

/-- Two-run noninterference for `chacha_check_alias` (`0` branches, identical empty trace). -/
public theorem chachaCheckAlias_noninterference (Γ : WpEnvG LeakTrace)
    (s₁ s₂ : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × Mem 64) :
    ∃ L : LeakTrace,
      chachaCheckAliasBody.wpGen ObsSem.ct Γ (s₁.1, s₁.2.1, s₁.2.2.1, s₁.2.2.2.1, ()) s₁.2.2.2.2 []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      chachaCheckAliasBody.wpGen ObsSem.ct Γ (s₂.1, s₂.2.1, s₂.2.2.1, s₂.2.2.2.1, ()) s₂.2.2.2.2 []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference (pub := ()) (chachaCheckAlias_isCT Γ) trivial trivial

/-- CT soundness of `chacha_copy_bytes`. -/
private theorem chachaCopyBytes_ct_sound (Γ : WpEnvG LeakTrace) :
    ∀ args m tr Q X, chachaCopyBytesCtSpec args m tr Q X →
      Func.wpGen ObsSem.ct Γ chachaCopyBytesBody args m tr Q X := by
  rintro ⟨dst, src, len, ⟨⟩⟩ m tr₀ Q X ⟨n, R, hnLt, rfl, hm, hQ⟩
  dsimp only [Func.wpGen, chachaCopyBytesBody]
  ct_step_pure
  rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
    dsimp only [wpGen]
    simpa [chachaCopyBytesLeak, List.append_assoc] using hQ m hm
  · have hne0 : (BitVec.ofNat 64 n == (0 : BitVec 64)) = false := by
      rw [show (0 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
        bv64_beq_const_iff n 0 hnLt (by decide)]
      simp [Nat.ne_of_gt hpos]
    rw [hne0]
    refine ⟨fun h => False.elim (Bool.false_ne_true h), fun _ => ?_⟩
    have hnB0 : (n == 0) = false := by simp [Nat.ne_of_gt hpos]
    refine wpGen_loop_break_group
      (fun () m' tr' => (region dst n ⋆ region src n ⋆ R) m' ∧
        tr' = tr₀ ++ chachaCopyBytesLeak dst src n)
      (fun rem (i, ()) m1 tr1 => ∃ k : Nat, k < n ∧ rem = n - 1 - k ∧
        i = BitVec.ofNat 64 k ∧ (region dst n ⋆ region src n ⋆ R) m1 ∧
        tr1 ++ chachaCopyBytesLoopLeak dst src n (n - k) = tr₀ ++ chachaCopyBytesLeak dst src n)
      (fun _ () m' tr' ⟨hm', htr⟩ => by
        simp only [Blocks.get_here]; dsimp only [wpGen]; exact htr ▸ hQ m' hm')
      (fun B L rem ⟨i, ⟨⟩⟩ m1 tr1 hB hL ⟨k, hk, _, hi, hm1, htr1⟩ => ?_)
      (fun B L _ hL => by
        dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
        refine hL (n - 1) (0#64, ()) m (tr₀ ++ [.branch false])
          ⟨0, hpos, by omega, rfl, hm, by simp [chachaCopyBytesLeak, hnB0, List.append_assoc]⟩)
    subst hi; simp only [Blocks.get_here]; ct_step_pure
    have hi8 : i8.bytes = 1 := rfl
    have hm1S : (region src n ⋆ (region dst n ⋆ R)) m1 := by fperm hm1
    have hm1D : (region dst n ⋆ (region src n ⋆ R)) m1 := by fperm hm1
    refine wpGen_ct_load_region (Or.inl rfl) hm1S (off := k) rfl (by rw [hi8]; omega)
      (Nat.le_of_lt hnLt) fun _ => ?_
    refine wpGen_ct_store_region (Or.inl rfl) hm1D (off := k) rfl (by rw [hi8]; omega)
      (Nat.le_of_lt hnLt) fun m2 hm2 => ?_
    ct_step_pure; rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]
    obtain ⟨hi1, hult⟩ := bv64_cultl_decide1 hnLt hk
    rw [show BitVec.ofNat 64 k + (1 : BitVec 64) = BitVec.ofNat 64 (k + 1) from hi1,
      show (BitVec.ofNat 64 (k + 1)).ult (BitVec.ofNat 64 n) = decide (k + 1 < n) from hult]
    have hloopUnf : chachaCopyBytesLoopLeak dst src n (n - k) =
        [.load i8 (src + BitVec.ofNat 64 k), .store i8 (dst + BitVec.ofNat 64 k),
          .branch (decide (k + 1 < n))] ++
          chachaCopyBytesLoopLeak dst src n (n - (k + 1)) := by
      have hnk : n - k = (n - (k + 1)) + 1 := by omega
      have hsub : n - (n - (k + 1) + 1) = k := by omega
      conv => lhs; rw [hnk, chachaCopyBytesLoopLeak, hsub]
    rw [hloopUnf, ← List.append_assoc] at htr1
    refine ⟨fun hmore => ?_, fun hdone => ?_⟩
    · have hk1 : k + 1 < n := of_decide_eq_true hmore
      dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
      refine hL (n - 1 - (k + 1)) (BitVec.ofNat 64 (k + 1), ()) m2 _ (by omega)
        ⟨k + 1, hk1, by omega, rfl, by fperm hm2, ?_⟩
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using htr1
    · have hsub0 : n - (k + 1) = 0 := by have := of_decide_eq_false hdone; omega
      dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
      refine hB () m2 _ ⟨by fperm hm2, ?_⟩
      rw [hsub0, chachaCopyBytesLoopLeak, List.append_nil] at htr1
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using htr1

/-- Exact in-place (`out = inp`) CT soundness theorem for `chacha20_xor_core`. -/
public theorem chacha20XorCore_inplace_ct :
    ∀ args m tr Q X, chacha20XorCoreInplaceCtSpec args m tr Q X →
      Func.wpGen ObsSem.ct chaChaPolyBsslCtEnv chacha20XorCoreBody args m tr Q X := by
  rintro ⟨out, ks64, inp, len, kn44, ctr0, ⟨⟩⟩ m tr₀ Q X ⟨rfl, n, R, hnLt, rfl, hm, hQ⟩
  exact chacha20XorCore_gen_ct
    (fun args m tr Q X h => chaChaPolyCtEnv_refines_bsslCtEnv "chacha20_block"
      [i64, i64, i32, i64] [] args m tr Q X h)
    (inReg := emp) (R := R) (fun {F _} h => ⟨emp ⋆ F, by fperm h⟩) hnLt
    (by fperm hm) (fun m' hm' => hQ m' (by fperm hm'))

/-- Disjunctive (disjoint ∨ exact in-place) CT soundness theorem for `chacha20_xor_core`. -/
private theorem chacha20XorCoreBssl_ct_sound :
    ∀ args m tr Q X, chacha20XorCoreBsslCtSpec args m tr Q X →
      Func.wpGen ObsSem.ct chaChaPolyBsslCtEnv chacha20XorCoreBody args m tr Q X := by
  intro args m tr Q X h
  rcases h with hdisj | hinp
  · exact Func.wpGen_env_mono ObsSem.ct_mono chaChaPolyCtEnv_refines_bsslCtEnv
      chacha20XorCoreBody_wf (chacha20XorCore_ct_sound args m tr Q X hdisj)
  · exact chacha20XorCore_inplace_ct args m tr Q X hinp

/-! ## 4. Stack-Parametric BoringSSL AEAD CT Soundness (`seal`, `open`, `open_inplace_entry`) -/

private theorem region96_split (p : BitVec 64) :
    region p 96 =
      (region p 64 ⋆ region (p + 64#64) 8 ⋆ region (p + 72#64) 16 ⋆ region (p + 88#64) 8) := by
  rw [show (96 : Nat) = 64 + 32 from rfl, region_split (le_pow64_of_le128 (by decide)),
    show (32 : Nat) = 8 + 24 from rfl, region_split (le_pow64_of_le128 (by decide)),
    show (24 : Nat) = 16 + 8 from rfl, region_split (le_pow64_of_le128 (by decide))]
  have h1 : p + 64#64 + 8#64 = p + 72#64 := by rw [BitVec.add_assoc]; rfl
  have h2 : p + 72#64 + 16#64 = p + 88#64 := by rw [BitVec.add_assoc]; rfl
  rw [h1, h2]; sep_perm

private theorem region96_of_88_8 (p : BitVec 64) :
    region p 96 = (region p 88 ⋆ region (p + 88#64) 8) := by
  rw [show (96 : Nat) = 88 + 8 from rfl, region_split (le_pow64_of_le128 (by decide))]

private theorem region88_of_72_16 (p : BitVec 64) :
    region p 88 = (region p 72 ⋆ region (p + 72#64) 16) := by
  rw [show (88 : Nat) = 72 + 16 from rfl, region_split (le_pow64_of_le128 (by decide))]

private theorem region72_of_64_8 (p : BitVec 64) :
    region p 72 = (region p 64 ⋆ region (p + 64#64) 8) := by
  rw [show (72 : Nat) = 64 + 8 from rfl, region_split (le_pow64_of_le128 (by decide))]

private theorem region44_of_32_12 (p : BitVec 64) :
    region p 44 = (region p 32 ⋆ region (p + 32#64) 12) := by
  rw [show (44 : Nat) = 32 + 12 from rfl, region_split (le_pow64_of_le128 (by decide))]

private theorem aeadChaChaBsslSealWork_gen_ct {Q : PostG LeakTrace [i64]} {X : XPostG LeakTrace}
    {out cfg60 aad pt : BitVec 64} {aadLen ptLen maxOutLen : Nat}
    {ptReg R : Mem 64 → Prop} {m : Mem 64} {tr0 : LeakTrace}
    (haadLt : aadLen < 2 ^ 64) (hptLt : ptLen < 2 ^ 64)
    (hneed : ptLen + 16 ≤ maxOutLen) (hmo : maxOutLen < 2 ^ 64)
    (hmode : (pt = out ∧ ptReg = emp) ∨ ptReg = region pt ptLen)
    (hm : (region out maxOutLen ⋆ region cfg60 44 ⋆
      array64 (cfg60 + 44#64) [12#64] ⋆ array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
      region aad aadLen ⋆ ptReg ⋆ R) m)
    (hQ : ∀ (ws72 : BitVec 64) m',
      (region out maxOutLen ⋆ region cfg60 44 ⋆
        array64 (cfg60 + 44#64) [12#64] ⋆ array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
        region aad aadLen ⋆ ptReg ⋆ R) m' →
      Q (1#64, ()) m' (tr0 ++
        [.call "chacha20_xor_core"] ++ chacha20XorCoreLeak out ws72 pt ptLen cfg60 ++
        [.call "chacha20_block"] ++ chacha20BlockLeak ws72 cfg60 (cfg60 + 32#64) ++
        [.call "poly1305_aead_mac"] ++
        poly1305AeadMacLeak (out + BitVec.ofNat 64 ptLen) ws72 aad aadLen out ptLen ++
        [.call "memzero_bytes"] ++ memzeroBytesLeak ws72 88)) :
    wpGen ObsSem.ct chaChaPolyBsslCtEnv Q X
      (aeadChaChaBsslSealWorkK out cfg60 aad (BitVec.ofNat 64 aadLen) pt
        (BitVec.ofNat 64 ptLen)) m tr0 := by
  have hregOut : region out maxOutLen =
      (region out ptLen ⋆ region (out + BitVec.ofNat 64 ptLen) 16 ⋆
        region (out + BitVec.ofNat 64 ptLen + 16#64) (maxOutLen - ptLen - 16)) := by
    have h1 := region_split (a := out) (n1 := ptLen) (n2 := 16 + (maxOutLen - ptLen - 16))
      (by omega)
    rw [show ptLen + (16 + (maxOutLen - ptLen - 16)) = maxOutLen by omega] at h1
    rw [h1, region_split (by omega), show (BitVec.ofNat 64 16 : BitVec 64) = 16#64 from rfl]
    sep_perm
  dsimp only [aeadChaChaBsslSealWorkK]
  refine ⟨⟨by decide, by decide, by decide⟩, fun ws72 bs _ hbs m_all hm_all done hdone => ?_⟩
  have hmAll := sep_eq_m_region hbs hm hm_all
  ct_step_pure
  let Fxor := region (out + BitVec.ofNat 64 ptLen) 16 ⋆
    region (out + BitVec.ofNat 64 ptLen + 16#64) (maxOutLen - ptLen - 16) ⋆
    array64 (cfg60 + 44#64) [12#64] ⋆ array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
    region aad aadLen ⋆ region (ws72 + 64#64) 8 ⋆ region (ws72 + 72#64) 16 ⋆
    region (ws72 + 88#64) 8 ⋆ R
  refine wpGen_ct_call_has (fun () m1 tr1 =>
      (region out ptLen ⋆ region ws72 64 ⋆ ptReg ⋆ region cfg60 44 ⋆ Fxor) m1 ∧
      tr1 = tr0 ++ [.call "chacha20_xor_core"] ++ chacha20XorCoreLeak out ws72 pt ptLen cfg60)
    ?_ (fun () m1 tr1 ⟨hm1, htr1⟩ => ?_)
  · dsimp only [vals, Arg.val]; try simp only [BitVec.ofNat_eq_ofNat]
    rw [region96_split ws72, hregOut] at hmAll
    rcases hmode with ⟨hpt, hptR⟩ | hptR
    · subst hpt hptR
      refine Or.inr ⟨rfl, ptLen, Fxor, hptLt, rfl,
        by dsimp only [Fxor]; fperm hmAll,
        fun m1 hm1 => ⟨by dsimp only [Fxor] at hm1 ⊢; fperm hm1, by simp [List.append_assoc]⟩⟩
    · subst hptR
      refine Or.inl ⟨ptLen, Fxor, hptLt, rfl,
        by dsimp only [Fxor]; fperm hmAll,
        fun m1 hm1 => ⟨by dsimp only [Fxor] at hm1 ⊢; fperm hm1, by simp [List.append_assoc]⟩⟩
  · subst htr1; dsimp only [Fxor] at hm1
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]; try simp only [BitVec.ofNat_eq_ofNat]
    refine ⟨region out ptLen ⋆ region (out + BitVec.ofNat 64 ptLen) 16 ⋆
        region (out + BitVec.ofNat 64 ptLen + 16#64) (maxOutLen - ptLen - 16) ⋆
        array64 (cfg60 + 44#64) [12#64] ⋆ array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
        region aad aadLen ⋆ ptReg ⋆ region (ws72 + 64#64) 8 ⋆ region (ws72 + 72#64) 16 ⋆
        region (ws72 + 88#64) 8 ⋆ R,
      by rw [region44_of_32_12 cfg60] at hm1; fperm hm1, fun m2 hm2 => ?_⟩
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]; try simp only [BitVec.ofNat_eq_ofNat]
    refine ⟨aadLen, ptLen,
      region (out + BitVec.ofNat 64 ptLen + 16#64) (maxOutLen - ptLen - 16) ⋆
        region cfg60 44 ⋆ array64 (cfg60 + 44#64) [12#64] ⋆
        array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
        ptReg ⋆ region (ws72 + 72#64) 16 ⋆ region (ws72 + 88#64) 8 ⋆ R,
      haadLt, hptLt, rfl, rfl,
      by have hm2' : ((region ws72 64 ⋆ region (ws72 + 64#64) 8) ⋆
           ((region cfg60 32 ⋆ region (cfg60 + 32#64) 12) ⋆
            region (out + BitVec.ofNat 64 ptLen) 16 ⋆ region aad aadLen ⋆ region out ptLen ⋆
            region (out + BitVec.ofNat 64 ptLen + 16#64) (maxOutLen - ptLen - 16) ⋆
            array64 (cfg60 + 44#64) [12#64] ⋆ array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
            ptReg ⋆ region (ws72 + 72#64) 16 ⋆ region (ws72 + 88#64) 8 ⋆ R)) m2 := by fperm hm2
         rw [← region72_of_64_8 ws72, ← region44_of_32_12 cfg60] at hm2'; fperm hm2',
      fun m3 hm3 => ?_⟩
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]; try simp only [BitVec.ofNat_eq_ofNat]
    refine ⟨88,
      region out maxOutLen ⋆ region cfg60 44 ⋆ array64 (cfg60 + 44#64) [12#64] ⋆
        array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
        region aad aadLen ⋆ ptReg ⋆ region (ws72 + 88#64) 8 ⋆ R,
      le_pow64_of_le128 (by decide), rfl,
      by have hm3' : ((region ws72 72 ⋆ region (ws72 + 72#64) 16) ⋆
           ((region out ptLen ⋆ region (out + BitVec.ofNat 64 ptLen) 16 ⋆
             region (out + BitVec.ofNat 64 ptLen + 16#64) (maxOutLen - ptLen - 16)) ⋆
            region cfg60 44 ⋆ array64 (cfg60 + 44#64) [12#64] ⋆
            array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
            region aad aadLen ⋆ ptReg ⋆ region (ws72 + 88#64) 8 ⋆ R)) m3 := by fperm hm3
         rw [← region88_of_72_16 ws72, ← hregOut] at hm3'; fperm hm3',
      fun m4 hm4 => ?_⟩
    dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
    have hm4Reg : ((region out maxOutLen ⋆ region cfg60 44 ⋆
        array64 (cfg60 + 44#64) [12#64] ⋆ array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
        region aad aadLen ⋆ ptReg ⋆ R) ⋆ region ws72 96) m4 := by
      rw [region96_of_88_8 ws72]; fperm hm4
    obtain ⟨m', hsep, hm'⟩ := sep_region_reclaim hm4Reg
    refine hdone (1#64, ()) m4 _ ⟨m', hsep, ?_⟩
    dsimp only [wpGen, vals, Arg.val]
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hQ ws72 m' hm'

/-- Stack-parametric CT soundness of `aead_chacha20_poly1305_bssl_seal` (disjoint & in-place). -/
public theorem aeadChaChaBsslSeal_ct_sound :
    ∀ args m tr Q X, aeadChaChaBsslSealCtSpec args m tr Q X →
      Func.wpGen ObsSem.ct chaChaPolyBsslCtEnv aeadChaChaBsslSealBody args m tr Q X := by
  rintro ⟨out, cfg60, aad, aad_len, pt, pt_len, ⟨⟩⟩ m tr₀ Q X
    ⟨aadLen, ptLen, maxOutLen, R, haadLt, hptMax, hneed, hmo, rfl, rfl, hmode⟩
  have hptLt : ptLen < 2 ^ 64 := by dsimp [aeadMaxPtLen] at hptMax; omega
  have hnotLong : ((274877906880#64).ult (BitVec.ofNat 64 ptLen)) = false := by
    rw [show (274877906880#64 : BitVec 64) = (274877906880 : BitVec 64) from rfl,
      bv64_cugtl_maxPt_ct hptLt]
    exact decide_eq_false (Nat.not_lt_of_ge hptMax)
  have hnotShort :
      ((BitVec.ofNat 64 maxOutLen).ult (BitVec.ofNat 64 ptLen + 16#64)) = false := by
    rw [show BitVec.ofNat 64 ptLen + 16#64 = BitVec.ofNat 64 (ptLen + 16) from
        bv64_add_ofNat_nat ptLen 16,
      bv64_ult_const_iff maxOutLen (ptLen + 16) hmo (by omega)]
    exact decide_eq_false (by omega)
  have hgen : ∀ (ptReg : Mem 64 → Prop),
      ((pt = out ∧ ptReg = emp) ∨ ptReg = region pt ptLen) →
      chachaCheckAliasB pt (BitVec.ofNat 64 ptLen) out (BitVec.ofNat 64 maxOutLen) = true →
      (region out maxOutLen ⋆ region cfg60 44 ⋆
        array64 (cfg60 + 44#64) [12#64] ⋆ array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
        region aad aadLen ⋆ ptReg ⋆ R) m →
      (∀ (rc ws72 : BitVec 64) m',
        (region out maxOutLen ⋆ region cfg60 44 ⋆
          array64 (cfg60 + 44#64) [12#64] ⋆ array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
          region aad aadLen ⋆ ptReg ⋆ R) m' →
        Q (rc, ()) m' (tr₀ ++ aeadChaChaBsslSealWorkLeak out cfg60 aad aadLen pt ptLen ws72)) →
      Func.wpGen ObsSem.ct chaChaPolyBsslCtEnv aeadChaChaBsslSealBody
        (out, cfg60, aad, BitVec.ofNat 64 aadLen, pt, BitVec.ofNat 64 ptLen, ()) m tr₀ Q X := by
    intro ptReg hptMode halias hm hQ
    dsimp only [Func.wpGen, aeadChaChaBsslSealBody]; ct_step_pure
    have hmN : (array64 (cfg60 + 44#64) [12#64] ⋆
        (region out maxOutLen ⋆ region cfg60 44 ⋆
          array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
          region aad aadLen ⋆ ptReg ⋆ R)) m := by fperm hm
    have hmM : (array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
        (region out maxOutLen ⋆ region cfg60 44 ⋆ array64 (cfg60 + 44#64) [12#64] ⋆
          region aad aadLen ⋆ ptReg ⋆ R)) m := by fperm hm
    refine ⟨12#64, by simpa using loadVal_array64 (i := 0) (by simp) hmN, ?_⟩
    dsimp only; ct_step_pure
    refine ⟨BitVec.ofNat 64 maxOutLen, by simpa using loadVal_array64 (i := 0) (by simp) hmM, ?_⟩
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]; try simp only [BitVec.ofNat_eq_ofNat]
    rw [bsslCtEnv_check_alias]; dsimp only [chachaCheckAliasCtSpec]
    rw [halias]; simp only [↓reduceIte]
    ct_step_pure; rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]
    refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    refine wpGen_join_group (fun () _ _ => False) (fun _ _ _ _ hf => False.elim hf) fun _ _ => ?_
    ct_step_pure; rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]
    refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    ct_step_pure; rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]; rw [hnotLong]
    refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    ct_step_pure; rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]; rw [hnotShort]
    refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    refine aeadChaChaBsslSealWork_gen_ct haadLt hptLt hneed hmo hptMode hm fun ws72 m' hm' => ?_
    simpa only [aeadChaChaBsslSealWorkLeak, List.append_assoc, List.cons_append,
      List.nil_append, show (1#64 == 0#64) = false by decide,
      show (12#64 != 12#64) = false by decide] using hQ 1#64 ws72 m' hm'
  rcases hmode with ⟨halias, hm, hQ⟩ | ⟨rfl, hm, hQ⟩
  · exact hgen (region pt ptLen) (Or.inr rfl) halias hm hQ
  · exact hgen emp (Or.inl ⟨rfl, rfl⟩) (chachaCheckAliasB_same _ _ _)
      (by fperm hm) (fun rc ws72 m' hm' => hQ rc ws72 m' (by fperm hm'))

private theorem aeadChaChaBsslOpenWork_ct {Q : PostG LeakTrace [i64]} {X : XPostG LeakTrace}
    {out cfg60 aad ct_tag : BitVec 64} {aadLen ctLen maxOutLen : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} {tr0 : LeakTrace}
    (haadLt : aadLen < 2 ^ 64) (hctLt : ctLen < 2 ^ 64) (hctTagLt : ctLen + 16 < 2 ^ 64)
    (hctLeMax : ctLen ≤ maxOutLen) (hmo : maxOutLen < 2 ^ 64)
    (hmode : (ct_tag = out ∧
      ∃ bufLen : Nat, ctLen + 16 ≤ bufLen ∧ maxOutLen ≤ bufLen ∧ bufLen ≤ 2 ^ 64 ∧
      (region out bufLen ⋆ region cfg60 44 ⋆
        array64 (cfg60 + 44#64) [12#64] ⋆ array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
        region aad aadLen ⋆ R) m ∧
      ∀ (rc ws72 : BitVec 64) m',
        (region out bufLen ⋆ region cfg60 44 ⋆
          array64 (cfg60 + 44#64) [12#64] ⋆ array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
          region aad aadLen ⋆ R) m' →
        Q (rc, ()) m' (tr0 ++
          [.call "chacha20_block"] ++ chacha20BlockLeak ws72 cfg60 (cfg60 + 32#64) ++
          [.call "poly1305_aead_mac"] ++
          poly1305AeadMacLeak (ws72 + 72#64) ws72 aad aadLen out ctLen ++
          [.call "ct_eq16"] ++ ctEq16Leak (out + BitVec.ofNat 64 ctLen) (ws72 + 72#64) ++
          [.call "chacha20_xor_core"] ++ chacha20XorCoreLeak out ws72 out ctLen cfg60 ++
          [.call "ct_mask_bytes"] ++ ctMaskBytesLeak out maxOutLen ++
          [.call "memzero_bytes"] ++ memzeroBytesLeak ws72 88)) ∨
      ((region out maxOutLen ⋆ region cfg60 44 ⋆
        array64 (cfg60 + 44#64) [12#64] ⋆ array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
        region aad aadLen ⋆ region ct_tag (ctLen + 16) ⋆ R) m ∧
      ∀ (rc ws72 : BitVec 64) m',
        (region out maxOutLen ⋆ region cfg60 44 ⋆
          array64 (cfg60 + 44#64) [12#64] ⋆ array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
          region aad aadLen ⋆ region ct_tag (ctLen + 16) ⋆ R) m' →
        Q (rc, ()) m' (tr0 ++
          [.call "chacha20_block"] ++ chacha20BlockLeak ws72 cfg60 (cfg60 + 32#64) ++
          [.call "poly1305_aead_mac"] ++
          poly1305AeadMacLeak (ws72 + 72#64) ws72 aad aadLen ct_tag ctLen ++
          [.call "ct_eq16"] ++ ctEq16Leak (ct_tag + BitVec.ofNat 64 ctLen) (ws72 + 72#64) ++
          [.call "chacha20_xor_core"] ++ chacha20XorCoreLeak out ws72 ct_tag ctLen cfg60 ++
          [.call "ct_mask_bytes"] ++ ctMaskBytesLeak out maxOutLen ++
          [.call "memzero_bytes"] ++ memzeroBytesLeak ws72 88))) :
    wpGen ObsSem.ct chaChaPolyBsslCtEnv Q X
      (aeadChaChaBsslOpenWorkK out cfg60 (BitVec.ofNat 64 maxOutLen) aad
        (BitVec.ofNat 64 aadLen) ct_tag (BitVec.ofNat 64 ctLen)) m tr0 := by
  dsimp only [aeadChaChaBsslOpenWorkK]
  refine ⟨⟨by decide, by decide, by decide⟩, fun ws72 bs _ hbs m_all hm_all done hdone => ?_⟩
  rcases hmode with ⟨hctEq, bufLen, hct16Buf, hmaxBuf, hbufLe64, hm, hQ⟩ | ⟨hm, hQ⟩
  · -- Exact in-place (ct_tag = out)
    subst ct_tag
    have hregBufCt : region out bufLen =
        (region out ctLen ⋆ region (out + BitVec.ofNat 64 ctLen) 16 ⋆
          region (out + BitVec.ofNat 64 ctLen + 16#64) (bufLen - ctLen - 16)) := by
      have h1 := region_split (a := out) (n1 := ctLen) (n2 := 16 + (bufLen - ctLen - 16))
        (by omega)
      rw [show ctLen + (16 + (bufLen - ctLen - 16)) = bufLen by omega] at h1
      rw [h1, region_split (by omega), show (BitVec.ofNat 64 16 : BitVec 64) = 16#64 from rfl]
      sep_perm
    have hregBufMax : region out bufLen =
        (region out maxOutLen ⋆ region (out + BitVec.ofNat 64 maxOutLen) (bufLen - maxOutLen)) := by
      have h1 := region_split (a := out) (n1 := maxOutLen) (n2 := bufLen - maxOutLen) (by omega)
      rwa [show maxOutLen + (bufLen - maxOutLen) = bufLen by omega] at h1
    have hmAll := sep_eq_m_region hbs hm hm_all
    ct_step_pure
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine ⟨region out bufLen ⋆ array64 (cfg60 + 44#64) [12#64] ⋆
        array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆ region aad aadLen ⋆
        region (ws72 + 64#64) 8 ⋆ region (ws72 + 72#64) 16 ⋆ region (ws72 + 88#64) 8 ⋆ R,
      by rw [region96_split ws72, region44_of_32_12 cfg60] at hmAll; fperm hmAll,
      fun m1 hm1 => ?_⟩
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine ⟨aadLen, ctLen,
      region (out + BitVec.ofNat 64 ctLen) 16 ⋆
        region (out + BitVec.ofNat 64 ctLen + 16#64) (bufLen - ctLen - 16) ⋆
        region cfg60 44 ⋆ array64 (cfg60 + 44#64) [12#64] ⋆
        array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆ region (ws72 + 88#64) 8 ⋆ R,
      haadLt, hctLt, rfl, rfl,
      by have hm1' : ((region ws72 64 ⋆ region (ws72 + 64#64) 8) ⋆
           ((region cfg60 32 ⋆ region (cfg60 + 32#64) 12) ⋆
            region out bufLen ⋆ array64 (cfg60 + 44#64) [12#64] ⋆
            array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆ region aad aadLen ⋆
            region (ws72 + 72#64) 16 ⋆ region (ws72 + 88#64) 8 ⋆ R)) m1 := by fperm hm1
         rw [← region72_of_64_8 ws72, ← region44_of_32_12 cfg60, hregBufCt] at hm1'
         fperm hm1',
      fun m2 hm2 => ?_⟩
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine ⟨region out ctLen ⋆
        region (out + BitVec.ofNat 64 ctLen + 16#64) (bufLen - ctLen - 16) ⋆
        region ws72 72 ⋆ region aad aadLen ⋆ region cfg60 44 ⋆
        array64 (cfg60 + 44#64) [12#64] ⋆ array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
        region (ws72 + 88#64) 8 ⋆ R, by fperm hm2, fun rc m3 hm3 => ?_⟩
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine Or.inr ⟨rfl, ctLen,
      region (out + BitVec.ofNat 64 ctLen) 16 ⋆
        region (out + BitVec.ofNat 64 ctLen + 16#64) (bufLen - ctLen - 16) ⋆
        region (ws72 + 64#64) 8 ⋆ region (ws72 + 72#64) 16 ⋆ region aad aadLen ⋆
        array64 (cfg60 + 44#64) [12#64] ⋆ array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
        region (ws72 + 88#64) 8 ⋆ R,
      hctLt, rfl,
      by rw [region72_of_64_8 ws72] at hm3; fperm hm3,
      fun m4 hm4 => ?_⟩
    dsimp only; ct_step_pure
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine ⟨maxOutLen,
      region (out + BitVec.ofNat 64 maxOutLen) (bufLen - maxOutLen) ⋆
        region ws72 88 ⋆ region cfg60 44 ⋆ array64 (cfg60 + 44#64) [12#64] ⋆
        array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
        region aad aadLen ⋆ region (ws72 + 88#64) 8 ⋆ R,
      hmo, rfl,
      by have hm4' : ((region out ctLen ⋆ region (out + BitVec.ofNat 64 ctLen) 16 ⋆
           region (out + BitVec.ofNat 64 ctLen + 16#64) (bufLen - ctLen - 16)) ⋆
           ((region ws72 64 ⋆ region (ws72 + 64#64) 8) ⋆ region (ws72 + 72#64) 16) ⋆
           (region cfg60 44 ⋆ array64 (cfg60 + 44#64) [12#64] ⋆
            array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
            region aad aadLen ⋆ region (ws72 + 88#64) 8 ⋆ R)) m4 := by fperm hm4
         rw [← hregBufCt, hregBufMax, ← region72_of_64_8 ws72, ← region88_of_72_16 ws72] at hm4'
         fperm hm4',
      fun m5 hm5 => ?_⟩
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine ⟨88,
      region out bufLen ⋆ region cfg60 44 ⋆ array64 (cfg60 + 44#64) [12#64] ⋆
        array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
        region aad aadLen ⋆ region (ws72 + 88#64) 8 ⋆ R,
      le_pow64_of_le128 (by decide), rfl,
      by have hm5' : ((region out maxOutLen ⋆
           region (out + BitVec.ofNat 64 maxOutLen) (bufLen - maxOutLen)) ⋆
           (region ws72 88 ⋆ region cfg60 44 ⋆ array64 (cfg60 + 44#64) [12#64] ⋆
            array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
            region aad aadLen ⋆ region (ws72 + 88#64) 8 ⋆ R)) m5 := by fperm hm5
         rw [← hregBufMax] at hm5'; fperm hm5',
      fun m6 hm6 => ?_⟩
    dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
    have hm6Reg : ((region out bufLen ⋆ region cfg60 44 ⋆
        array64 (cfg60 + 44#64) [12#64] ⋆ array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
        region aad aadLen ⋆ R) ⋆ region ws72 96) m6 := by
      rw [region96_of_88_8 ws72]; fperm hm6
    obtain ⟨m', hsep, hm'⟩ := sep_region_reclaim hm6Reg
    refine hdone (rc, ()) m6 _ ⟨m', hsep, ?_⟩
    dsimp only [wpGen, vals, Arg.val]
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hQ rc ws72 m' hm'
  · -- Disjoint
    have hregCt : region ct_tag (ctLen + 16) =
        (region ct_tag ctLen ⋆ region (ct_tag + BitVec.ofNat 64 ctLen) 16) :=
      region_split (by omega)
    have hregOut : region out maxOutLen =
        (region out ctLen ⋆ region (out + BitVec.ofNat 64 ctLen) (maxOutLen - ctLen)) := by
      have h1 := region_split (a := out) (n1 := ctLen) (n2 := maxOutLen - ctLen) (by omega)
      rwa [show ctLen + (maxOutLen - ctLen) = maxOutLen by omega] at h1
    have hmAll := sep_eq_m_region hbs hm hm_all
    ct_step_pure
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine ⟨region out maxOutLen ⋆ array64 (cfg60 + 44#64) [12#64] ⋆
        array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆ region aad aadLen ⋆
        region ct_tag (ctLen + 16) ⋆ region (ws72 + 64#64) 8 ⋆ region (ws72 + 72#64) 16 ⋆
        region (ws72 + 88#64) 8 ⋆ R,
      by rw [region96_split ws72, region44_of_32_12 cfg60] at hmAll; fperm hmAll,
      fun m1 hm1 => ?_⟩
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine ⟨aadLen, ctLen,
      region out maxOutLen ⋆ region (ct_tag + BitVec.ofNat 64 ctLen) 16 ⋆
        region cfg60 44 ⋆ array64 (cfg60 + 44#64) [12#64] ⋆
        array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆ region (ws72 + 88#64) 8 ⋆ R,
      haadLt, hctLt, rfl, rfl,
      by have hm1' : ((region ws72 64 ⋆ region (ws72 + 64#64) 8) ⋆
           ((region cfg60 32 ⋆ region (cfg60 + 32#64) 12) ⋆
            region out maxOutLen ⋆ array64 (cfg60 + 44#64) [12#64] ⋆
            array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆ region aad aadLen ⋆
            region ct_tag (ctLen + 16) ⋆ region (ws72 + 72#64) 16 ⋆
            region (ws72 + 88#64) 8 ⋆ R)) m1 := by fperm hm1
         rw [← region72_of_64_8 ws72, ← region44_of_32_12 cfg60, hregCt] at hm1'
         fperm hm1',
      fun m2 hm2 => ?_⟩
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine ⟨region out maxOutLen ⋆ region ct_tag ctLen ⋆
        region ws72 72 ⋆ region aad aadLen ⋆ region cfg60 44 ⋆
        array64 (cfg60 + 44#64) [12#64] ⋆ array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
        region (ws72 + 88#64) 8 ⋆ R, by fperm hm2, fun rc m3 hm3 => ?_⟩
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine Or.inl ⟨ctLen,
      region (out + BitVec.ofNat 64 ctLen) (maxOutLen - ctLen) ⋆
        region (ct_tag + BitVec.ofNat 64 ctLen) 16 ⋆
        region (ws72 + 64#64) 8 ⋆ region (ws72 + 72#64) 16 ⋆ region aad aadLen ⋆
        array64 (cfg60 + 44#64) [12#64] ⋆ array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
        region (ws72 + 88#64) 8 ⋆ R,
      hctLt, rfl,
      by rw [region72_of_64_8 ws72, hregOut] at hm3; fperm hm3,
      fun m4 hm4 => ?_⟩
    dsimp only; ct_step_pure
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine ⟨maxOutLen,
      region ws72 88 ⋆ region cfg60 44 ⋆ array64 (cfg60 + 44#64) [12#64] ⋆
        array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
        region aad aadLen ⋆ region ct_tag (ctLen + 16) ⋆ region (ws72 + 88#64) 8 ⋆ R,
      hmo, rfl,
      by have hm4' : ((region out ctLen ⋆
           region (out + BitVec.ofNat 64 ctLen) (maxOutLen - ctLen)) ⋆
           (region ct_tag ctLen ⋆ region (ct_tag + BitVec.ofNat 64 ctLen) 16) ⋆
           ((region ws72 64 ⋆ region (ws72 + 64#64) 8) ⋆ region (ws72 + 72#64) 16) ⋆
           (region cfg60 44 ⋆ array64 (cfg60 + 44#64) [12#64] ⋆
            array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
            region aad aadLen ⋆ region (ws72 + 88#64) 8 ⋆ R)) m4 := by fperm hm4
         rw [← hregOut, ← hregCt, ← region72_of_64_8 ws72, ← region88_of_72_16 ws72] at hm4'
         fperm hm4',
      fun m5 hm5 => ?_⟩
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine ⟨88,
      region out maxOutLen ⋆ region cfg60 44 ⋆ array64 (cfg60 + 44#64) [12#64] ⋆
        array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
        region aad aadLen ⋆ region ct_tag (ctLen + 16) ⋆ region (ws72 + 88#64) 8 ⋆ R,
      le_pow64_of_le128 (by decide), rfl, by fperm hm5,
      fun m6 hm6 => ?_⟩
    dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
    have hm6Reg : ((region out maxOutLen ⋆ region cfg60 44 ⋆
        array64 (cfg60 + 44#64) [12#64] ⋆ array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
        region aad aadLen ⋆ region ct_tag (ctLen + 16) ⋆ R) ⋆ region ws72 96) m6 := by
      rw [region96_of_88_8 ws72]; fperm hm6
    obtain ⟨m', hsep, hm'⟩ := sep_region_reclaim hm6Reg
    refine hdone (rc, ()) m6 _ ⟨m', hsep, ?_⟩
    dsimp only [wpGen, vals, Arg.val]
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hQ rc ws72 m' hm'

/-- Stack-parametric CT soundness of `aead_chacha20_poly1305_bssl_open` (disjoint & in-place). -/
public theorem aeadChaChaBsslOpen_ct_sound :
    ∀ args m tr Q X, aeadChaChaBsslOpenCtSpec args m tr Q X →
      Func.wpGen ObsSem.ct chaChaPolyBsslCtEnv aeadChaChaBsslOpenBody args m tr Q X := by
  rintro ⟨out, cfg60, aad, aad_len, ct_tag, ct_tag_len, ⟨⟩⟩ m tr₀ Q X
    ⟨aadLen, ctLen, maxOutLen, R, haadLt, hctMax, hctLeMax, hmo, rfl, rfl, hmode⟩
  have hctLt : ctLen < 2 ^ 64 := by dsimp [aeadMaxPtLen] at hctMax; omega
  have hctTagLt : ctLen + 16 < 2 ^ 64 := by dsimp [aeadMaxPtLen] at hctMax; omega
  have hnotShort : ((BitVec.ofNat 64 (ctLen + 16)).ult 16#64) = false := by
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
      bv64_ult_const_iff (ctLen + 16) 16 hctTagLt (by decide)]
    exact decide_eq_false (by omega)
  have hsub16 : BitVec.ofNat 64 (ctLen + 16) - 16#64 = BitVec.ofNat 64 ctLen := by
    rw [← bv64_add_ofNat_nat, show BitVec.ofNat 64 16 = 16#64 from rfl, BitVec.add_sub_cancel]
  have hnotLong : ((274877906880#64).ult (BitVec.ofNat 64 ctLen)) = false := by
    rw [show (274877906880#64 : BitVec 64) = (274877906880 : BitVec 64) from rfl,
      bv64_cugtl_maxPt_ct hctLt]
    exact decide_eq_false (Nat.not_lt_of_ge hctMax)
  have hnotShortOut : ((BitVec.ofNat 64 maxOutLen).ult (BitVec.ofNat 64 ctLen)) = false := by
    rw [bv64_ult_const_iff maxOutLen ctLen hmo hctLt]; exact decide_eq_false (by omega)
  dsimp only [Func.wpGen, aeadChaChaBsslOpenBody]
  ct_step_pure
  rcases hmode with ⟨halias, hm, hQ⟩ | ⟨rfl, bufLen, hct16Buf, hmaxBuf, hbufLe64, hm, hQ⟩
  · have hmN : (array64 (cfg60 + 44#64) [12#64] ⋆
        (region out maxOutLen ⋆ region cfg60 44 ⋆
          array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
          region aad aadLen ⋆ region ct_tag (ctLen + 16) ⋆ R)) m := by fperm hm
    have hmM : (array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
        (region out maxOutLen ⋆ region cfg60 44 ⋆ array64 (cfg60 + 44#64) [12#64] ⋆
          region aad aadLen ⋆ region ct_tag (ctLen + 16) ⋆ R)) m := by fperm hm
    refine ⟨12#64, by simpa using loadVal_array64 (i := 0) (by simp) hmN, ?_⟩
    dsimp only; ct_step_pure
    refine ⟨BitVec.ofNat 64 maxOutLen, by simpa using loadVal_array64 (i := 0) (by simp) hmM, ?_⟩
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    rw [bsslCtEnv_check_alias]
    dsimp only [chachaCheckAliasCtSpec]
    rw [halias]; simp only [↓reduceIte]
    ct_step_pure; rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]
    refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    refine wpGen_join_group (fun () _ _ => False) (fun _ _ _ _ hf => False.elim hf) fun _ _ => ?_
    ct_step_pure; rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]
    refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    ct_step_pure; rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]; rw [hnotShort]
    refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    ct_step_pure; rw [hsub16, wpGen_ct_jnz_eq]; dsimp only [Arg.val]; rw [hnotLong]
    refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    ct_step_pure; rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]; rw [hnotShortOut]
    refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    refine aeadChaChaBsslOpenWork_ct haadLt hctLt hctTagLt hctLeMax hmo
      (Or.inr ⟨hm, fun rc ws72 m' hm' => ?_⟩)
    simpa only [aeadChaChaBsslOpenWorkLeak, List.append_assoc, List.cons_append,
      List.nil_append, show (1#64 == 0#64) = false by decide,
      show (12#64 != 12#64) = false by decide] using hQ rc ws72 m' hm'
  · have hmN : (array64 (cfg60 + 44#64) [12#64] ⋆
        (region out bufLen ⋆ region cfg60 44 ⋆
          array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
          region aad aadLen ⋆ R)) m := by fperm hm
    have hmM : (array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
        (region out bufLen ⋆ region cfg60 44 ⋆ array64 (cfg60 + 44#64) [12#64] ⋆
          region aad aadLen ⋆ R)) m := by fperm hm
    refine ⟨12#64, by simpa using loadVal_array64 (i := 0) (by simp) hmN, ?_⟩
    dsimp only; ct_step_pure
    refine ⟨BitVec.ofNat 64 maxOutLen, by simpa using loadVal_array64 (i := 0) (by simp) hmM, ?_⟩
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    rw [bsslCtEnv_check_alias]
    dsimp only [chachaCheckAliasCtSpec]
    rw [chachaCheckAliasB_same]; simp only [↓reduceIte]
    ct_step_pure; rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]
    refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    refine wpGen_join_group (fun () _ _ => False) (fun _ _ _ _ hf => False.elim hf) fun _ _ => ?_
    ct_step_pure; rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]
    refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    ct_step_pure; rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]; rw [hnotShort]
    refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    ct_step_pure; rw [hsub16, wpGen_ct_jnz_eq]; dsimp only [Arg.val]; rw [hnotLong]
    refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    ct_step_pure; rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]; rw [hnotShortOut]
    refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    refine aeadChaChaBsslOpenWork_ct haadLt hctLt hctTagLt hctLeMax hmo
      (Or.inl ⟨rfl, bufLen, hct16Buf, hmaxBuf, hbufLe64, hm, fun rc ws72 m' hm' => ?_⟩)
    simpa only [aeadChaChaBsslOpenWorkLeak, List.append_assoc, List.cons_append,
      List.nil_append, show (1#64 == 0#64) = false by decide,
      show (12#64 != 12#64) = false by decide] using hQ rc ws72 m' hm'

/-- Stack-parametric CT soundness of `aead_chacha20_poly1305_bssl_open_inplace_entry`. -/
public theorem aeadChaChaInplaceOpenEntry_ct_sound :
    ∀ args m tr Q X, aeadChaChaInplaceOpenEntryCtSpec args m tr Q X →
      Func.wpGen ObsSem.ct chaChaPolyBsslCtEnv aeadChaChaInplaceOpenEntryBody args m tr Q X := by
  rintro ⟨buf, cfg60, aad, aad_len, src_ct_tag, ct_tag_len, ⟨⟩⟩ m tr₀ Q X
    ⟨aadLen, ctLen, maxOutLen, R, haadLt, hctMax, hctLeMax, hmaxLeCt, rfl, rfl, hm, hQ⟩
  have hctTagLt : ctLen + 16 < 2 ^ 64 := by dsimp [aeadMaxPtLen] at hctMax; omega
  dsimp only [Func.wpGen, aeadChaChaInplaceOpenEntryBody]
  apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
  refine ⟨ctLen + 16,
    region cfg60 44 ⋆ array64 (cfg60 + 44#64) [12#64] ⋆
      array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆ region aad aadLen ⋆ R,
    hctTagLt, rfl, by fperm hm, fun m1 hm1 => ?_⟩
  apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
  refine ⟨aadLen, ctLen, maxOutLen, region src_ct_tag (ctLen + 16) ⋆ R,
    haadLt, hctMax, hctLeMax, by omega, rfl, rfl,
    Or.inr ⟨rfl, ctLen + 16, Nat.le_refl _, hmaxLeCt, Nat.le_of_lt hctTagLt, by fperm hm1,
      fun rc ws72 m2 hm2 => ?_⟩⟩
  dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
  simpa only [aeadChaChaInplaceOpenEntryLeak, List.append_assoc, List.cons_append,
    List.nil_append] using hQ rc ws72 m2 (by fperm hm2)

/-! ## 5. Closed 21-Function `ModuleOkG` CT Certificate (`chaChaPolyBsslMod_ct_ok`) -/

/-- Closed `ModuleOkG ObsSem.ct chaChaPolyBsslCtEnv chaChaPolyBsslMod` certificate covering all
`21/21` functions in the BoringSSL-fidelity ChaCha20-Poly1305 AEAD module. -/
public theorem chaChaPolyBsslMod_ct_ok :
    ModuleOkG ObsSem.ct chaChaPolyBsslCtEnv chaChaPolyBsslMod :=
  moduleOkG_of_checkAcyclic chaChaPolyBsslMod_checkAcyclic chaChaPolyBsslMod_allWf
    (fun _ h xs m tr Q X hc => by
      simp only [chaChaPolyBsslMod, chaChaPolyBsslFns, chaChaPolyFns,
        List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl
      · exact ctEq16_ct_sound chaChaPolyBsslCtEnv xs m tr Q X hc
      · exact memzeroBytes_ct_sound chaChaPolyBsslCtEnv xs m tr Q X hc
      · exact ctMaskBytes_ct_sound chaChaPolyBsslCtEnv xs m tr Q X hc
      · exact poly1305Blocks_ct_sound chaChaPolyBsslCtEnv xs m tr Q X hc
      · exact poly1305StepBlock_ct_sound chaChaPolyBsslCtEnv xs m tr Q X hc
      · exact poly1305HornerTail_ct_sound chaChaPolyBsslCtEnv xs m tr Q X hc
      · exact poly1305Finish_ct_sound chaChaPolyBsslCtEnv xs m tr Q X hc
      · exact Func.wpGen_env_mono ObsSem.ct_mono chaChaPolyCtEnv_refines_bsslCtEnv
          poly1305FeedPaddedBody_wf (poly1305FeedPadded_ct_sound xs m tr Q X hc)
      · exact Func.wpGen_env_mono ObsSem.ct_mono chaChaPolyCtEnv_refines_bsslCtEnv
          poly1305AeadMacBody_wf (poly1305AeadMac_ct_sound xs m tr Q X hc)
      · exact chachaQrMem_ct_sound chaChaPolyBsslCtEnv xs m tr Q X hc
      · exact Func.wpGen_env_mono ObsSem.ct_mono chaChaPolyCtEnv_refines_bsslCtEnv
          chacha20BlockBody_wf (chacha20Block_ct_sound xs m tr Q X hc)
      · exact chacha20XorCoreBssl_ct_sound xs m tr Q X hc
      · exact Func.wpGen_env_mono ObsSem.ct_mono chaChaPolyCtEnv_refines_bsslCtEnv
          poly1305MacBody_wf (poly1305Mac_ct_sound xs m tr Q X hc)
      · exact Func.wpGen_env_mono ObsSem.ct_mono chaChaPolyCtEnv_refines_bsslCtEnv
          chacha20XorBody_wf (chacha20Xor_ct_sound xs m tr Q X hc)
      · exact Func.wpGen_env_mono ObsSem.ct_mono chaChaPolyCtEnv_refines_bsslCtEnv
          aeadSealBody_wf (aeadSeal_ct_sound xs m tr Q X hc)
      · exact Func.wpGen_env_mono ObsSem.ct_mono chaChaPolyCtEnv_refines_bsslCtEnv
          aeadOpenBody_wf (aeadOpen_ct_sound xs m tr Q X hc)
      · exact chachaCheckAlias_ct_sound chaChaPolyBsslCtEnv xs m tr Q X hc
      · exact chachaCopyBytes_ct_sound chaChaPolyBsslCtEnv xs m tr Q X hc
      · exact aeadChaChaBsslSeal_ct_sound xs m tr Q X hc
      · exact aeadChaChaBsslOpen_ct_sound xs m tr Q X hc
      · exact aeadChaChaInplaceOpenEntry_ct_sound xs m tr Q X hc)

end LeanQbe.T.Examples.Crypto.ChaChaPoly
