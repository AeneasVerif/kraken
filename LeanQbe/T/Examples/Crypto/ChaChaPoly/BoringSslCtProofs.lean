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

private theorem wpGen_ct_store_region {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    {base : BitVec 64} {len off : Nat} {t : Ty} {v : Arg Val t} {a : Arg Val i64}
    {R : Mem 64 → Prop} {k : Expr Val (ContG LeakTrace) rs}
    (ht : t = i8 ∨ t = i32 ∨ t = i64)
    (hm : (region base len ⋆ R) m)
    (ha : a.val = base + BitVec.ofNat 64 off)
    (hoff : off + t.bytes ≤ len) (hlen : len ≤ 2 ^ 64)
    (hk : ∀ m', (region base len ⋆ R) m' → wpGen ObsSem.ct Γ Q X k m' (tr ++ [.store t a.val])) :
    wpGen ObsSem.ct Γ Q X (.store v a k) m tr := by
  obtain ⟨hok, hm'⟩ := store_region_bits v.val ht hoff hlen hm
  exact ⟨ha ▸ hok, hk _ (ha ▸ hm')⟩

private theorem bytes_eq_eq_At_ct (p : BitVec 64) (bs : List UInt8) :
    bytes p bs = Eq (bs.At p) := by
  funext m; apply propext; simp [bytes, eq_comm]

private theorem sep_eq_m_region {P : Mem 64 → Prop} {p : BitVec 64} {bs : List UInt8} {sz : Nat}
    {m m_all : Mem 64} (hbs : bs.length = sz) (hm : P m) (hall : (Eq m ⋆ bytes p bs) m_all) :
    (P ⋆ region p sz) m_all := by
  rw [bytes_eq_eq_At_ct] at hall
  rw [sep_iff] at hall ⊢
  obtain ⟨m1, m2, hu, hd, rfl, h2⟩ := hall
  exact ⟨m, m2, hu, hd, hm, ⟨bs, hbs, h2.symm⟩⟩

private theorem sep_region_reclaim_ct {P : Mem 64 → Prop} {p : BitVec 64} {sz : Nat}
    {m_out : Mem 64} (h : (P ⋆ region p sz) m_out) :
    ∃ m', (Eq m' ⋆ region p sz) m_out ∧ P m' := by
  rw [sep_iff] at h
  obtain ⟨m1, m2, hu, hd, hP, hR⟩ := h
  exact ⟨m1, sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hR⟩, hP⟩

private theorem bv64_cultl_decide_ct {k step n : Nat} (hstep : 0 < step) (hn : step * n < 2 ^ 64)
    (hk : k < n) :
    BitVec.ofNat 64 (step * k) + BitVec.ofNat 64 step = BitVec.ofNat 64 (step * (k + 1)) ∧
    ((BitVec.ofNat 64 (step * (k + 1))).ult (BitVec.ofNat 64 (step * n)) =
      decide (k + 1 < n)) := by
  have hadd : BitVec.ofNat 64 (step * k) + BitVec.ofNat 64 step =
      BitVec.ofNat 64 (step * (k + 1)) := by rw [bv64_add_ofNat_nat, Nat.mul_succ]
  have hlt1 : step * (k + 1) < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left step hk) hn
  refine ⟨hadd, Bool.eq_iff_iff.mpr ?_⟩
  rw [bv64_ofNat_ult_iff hlt1 hn, decide_eq_true_eq]
  exact ⟨Nat.lt_of_mul_lt_mul_left, fun h => Nat.mul_lt_mul_of_pos_left h hstep⟩

private theorem bv64_cultl_decide1_ct {k n : Nat} (hn : n < 2 ^ 64) (hk : k < n) :
    BitVec.ofNat 64 k + BitVec.ofNat 64 1 = BitVec.ofNat 64 (k + 1) ∧
    ((BitVec.ofNat 64 (k + 1)).ult (BitVec.ofNat 64 n) = decide (k + 1 < n)) := by
  simpa using bv64_cultl_decide_ct (k := k) (step := 1) (n := n) (by decide) (by simpa using hn) hk

private theorem bv64_cugtl_maxPt_ct {x : Nat} (hx : x < 2 ^ 64) :
    ((274877906880 : BitVec 64).ult (BitVec.ofNat 64 x)) = decide (aeadMaxPtLen < x) := by
  simpa only [show (274877906880 : BitVec 64) = BitVec.ofNat 64 aeadMaxPtLen from rfl] using
    bv64_ult_const_iff aeadMaxPtLen x (by unfold aeadMaxPtLen; omega) hx

private theorem checkAlias_or_bool_ct (b1 b2 b3 b4 b5 b6 : Bool) :
    ((((if b1 = true then (1#64 : BitVec 64) else 0#64) |||
       (if b2 = true then 1#64 else 0#64)) |||
      (if b3 = true then 1#64 else 0#64)) |||
     (if b4 = true then (if b5 = true then 1#64 else 0#64)
      else (if b6 = true then 1#64 else 0#64))) =
    if (if b1 || b2 || b3 then true else if b4 then b5 else b6) then 1#64 else 0#64 := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> decide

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
public theorem chachaCheckAlias_ct_sound (Γ : WpEnvG LeakTrace) :
    ∀ args m tr Q X, chachaCheckAliasCtSpec args m tr Q X →
      Func.wpGen ObsSem.ct Γ chachaCheckAliasBody args m tr Q X := by
  rintro ⟨in_p, in_len, out_p, out_len, ⟨⟩⟩ m tr Q X hQ
  dsimp only [Func.wpGen, chachaCheckAliasBody]
  t_ct_unfold
  dsimp only [chachaCheckAliasCtSpec] at hQ
  have h := checkAlias_or_bool_ct (in_p == out_p) (in_len == 0#64) (out_len == 0#64)
    (in_p.ult out_p) (in_len.ule (out_p - in_p)) (out_len.ule (in_p - out_p))
  have h' : ((((if in_p = out_p then (1#64 : BitVec 64) else 0#64) |||
       (if in_len = 0#64 then 1#64 else 0#64)) |||
      (if out_len = 0#64 then 1#64 else 0#64)) |||
     (if in_p.ult out_p = true then (if in_len.ule (out_p - in_p) = true then 1#64 else 0#64)
      else (if out_len.ule (in_p - out_p) = true then 1#64 else 0#64))) =
      if chachaCheckAliasB in_p in_len out_p out_len then 1#64 else 0#64 := by
    unfold chachaCheckAliasB
    have h1 : (in_p == out_p) = decide (in_p = out_p) := by
      cases hh : (in_p == out_p) <;> simp_all
    have h2 : (in_len == 0#64) = decide (in_len = 0#64) := by
      cases hh : (in_len == 0#64) <;> simp_all
    have h3 : (out_len == 0#64) = decide (out_len = 0#64) := by
      cases hh : (out_len == 0#64) <;> simp_all
    rw [h1, h2, h3] at h ⊢
    simpa only [decide_eq_true_eq] using h
  simp only [CmpOp.evalBits, decide_eq_true_eq]
  exact h' ▸ hQ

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
public theorem chachaCopyBytes_ct_sound (Γ : WpEnvG LeakTrace) :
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
    have hm1S : (region src n ⋆ (region dst n ⋆ R)) m1 := sep_ac hm1
    have hm1D : (region dst n ⋆ (region src n ⋆ R)) m1 := sep_ac hm1
    refine wpGen_ct_load_region (Or.inl rfl) hm1S (off := k) rfl (by rw [hi8]; omega)
      (Nat.le_of_lt hnLt) fun _ => ?_
    refine wpGen_ct_store_region (Or.inl rfl) hm1D (off := k) rfl (by rw [hi8]; omega)
      (Nat.le_of_lt hnLt) fun m2 hm2 => ?_
    ct_step_pure; rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]
    obtain ⟨hi1, hult⟩ := bv64_cultl_decide1_ct hnLt hk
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
        ⟨k + 1, hk1, by omega, rfl, sep_ac hm2, ?_⟩
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using htr1
    · have hsub0 : n - (k + 1) = 0 := by have := of_decide_eq_false hdone; omega
      dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
      refine hB () m2 _ ⟨sep_ac hm2, ?_⟩
      rw [hsub0, chachaCopyBytesLoopLeak, List.append_nil] at htr1
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using htr1

private theorem chacha20XorCore_inplace_tail_ct {Q : PostG LeakTrace []} {X : XPostG LeakTrace}
    {out ks64 kn44 : BitVec 64} {n nb rem : Nat} {rctr : BitVec 32}
    {R : Mem 64 → Prop} {mT : Mem 64} {trT : LeakTrace}
    (hnLt : n < 2 ^ 64) (hremLt : rem < 64) (hnEq : 64 * nb + rem = n)
    (hmT : (region out n ⋆ region ks64 64 ⋆ region kn44 44 ⋆ R) mT)
    (hQ : ∀ m', (region out n ⋆ region ks64 64 ⋆ region kn44 44 ⋆ R) m' →
      Q () m' (trT ++ chacha20XorTailLeak (out + BitVec.ofNat 64 (64 * nb)) ks64
        (out + BitVec.ofNat 64 (64 * nb)) rem kn44)) :
    wpGen ObsSem.ct chaChaPolyBsslCtEnv Q X
      (chacha20XorTailK (out + BitVec.ofNat 64 (64 * nb)) (out + BitVec.ofNat 64 (64 * nb))
        (BitVec.ofNat 64 rem) rctr ks64 kn44 (kn44 + 32)) mT trT := by
  let bOff := BitVec.ofNat 64 (64 * nb)
  have h64 : 64 ≤ 2 ^ 64 := le_pow64_of_le64 (by decide)
  have hregKn : region kn44 44 = (region kn44 32 ⋆ region (kn44 + 32) 12) := by
    rw [show (44 : Nat) = 32 + 12 from rfl, region_split (le_pow64_of_le64 (by decide))]
    simp only [BitVec.ofNat_eq_ofNat]
  unfold chacha20XorTailK; ct_step_pure
  rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]
  have hremNeEq : (BitVec.ofNat 64 rem != 0) = decide (rem ≠ 0) := bv64_bne_zero rem (by omega)
  rw [hremNeEq]
  refine ⟨fun hhas => ?_, fun hzero => ?_⟩
  · have hremNe : rem ≠ 0 := of_decide_eq_true hhas
    have hremPos : 0 < rem := Nat.pos_of_ne_zero hremNe
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    refine ⟨region out n ⋆ R, by rw [hregKn] at hmT; exact sep_ac hmT, fun m1 hm1 => ?_⟩
    refine wpGen_loop_break_group
      (fun () m' tr' =>
        (region out n ⋆ region ks64 64 ⋆ region kn44 44 ⋆ R) m' ∧
        tr' = trT ++ chacha20XorTailLeak (out + bOff) ks64 (out + bOff) rem kn44)
      (fun r (i, ()) ml trl => ∃ k : Nat, k < rem ∧ r = rem - 1 - k ∧
        i = BitVec.ofNat 64 k ∧
        (region out n ⋆ region ks64 64 ⋆ region kn44 44 ⋆ R) ml ∧
        trl ++ chacha20XorTailLoopLeak (out + bOff) ks64 (out + bOff) rem (rem - k) =
          trT ++ chacha20XorTailLeak (out + bOff) ks64 (out + bOff) rem kn44)
      (fun _ () m' tr' ⟨hm', htr'⟩ => by
        simp only [Blocks.get_here]; dsimp only [wpGen]; exact htr' ▸ hQ m' hm')
      (fun B L r ⟨i, ⟨⟩⟩ ml trl hB hL ⟨k, hk, _, hi, hml, htrl⟩ => ?_)
      (fun B L _ hL => by
        dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
        have hm1' : (region out n ⋆ region ks64 64 ⋆ region kn44 44 ⋆ R) m1 := by
          have h1 : ((region ks64 64 ⋆ (region kn44 32 ⋆ region (kn44 + 32) 12)) ⋆
              region out n ⋆ R) m1 := sep_ac hm1
          rw [← hregKn] at h1; exact sep_ac h1
        refine hL (rem - 1) (0#64, ()) m1 _ ⟨0, hremPos, by omega, rfl, hm1', ?_⟩
        simp [chacha20XorTailLeak, hremNe, List.append_assoc])
    subst hi; simp only [Blocks.get_here]; ct_step_pure
    have hi8 : i8.bytes = 1 := rfl
    have hmlO : (region out n ⋆ (region ks64 64 ⋆ region kn44 44 ⋆ R)) ml := sep_ac hml
    have hmlK : (region ks64 64 ⋆ (region out n ⋆ region kn44 44 ⋆ R)) ml := sep_ac hml
    refine wpGen_ct_load_region (Or.inl rfl) hmlO (off := 64 * nb + k)
      (by exact bv_add_ofNat_ofNat out (64 * nb) k) (by rw [hi8]; omega)
      (Nat.le_of_lt hnLt) fun _ => ?_
    refine wpGen_ct_load_region (Or.inl rfl) hmlK (off := k) rfl (by rw [hi8]; omega) h64
      fun _ => ?_
    ct_step_pure
    refine wpGen_ct_store_region (Or.inl rfl) hmlO (off := 64 * nb + k)
      (by exact bv_add_ofNat_ofNat out (64 * nb) k) (by rw [hi8]; omega)
      (Nat.le_of_lt hnLt) fun m2 hm2 => ?_
    ct_step_pure; rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]
    obtain ⟨hi1, hult⟩ := bv64_cultl_decide1_ct (by omega : rem < 2 ^ 64) hk
    rw [show BitVec.ofNat 64 k + 1 = BitVec.ofNat 64 (k + 1) from hi1,
      show (BitVec.ofNat 64 (k + 1)).ult (BitVec.ofNat 64 rem) = decide (k + 1 < rem) from hult]
    have hunf : chacha20XorTailLoopLeak (out + bOff) ks64 (out + bOff) rem (rem - k) =
        [ .load i8 (out + bOff + BitVec.ofNat 64 k), .load i8 (ks64 + BitVec.ofNat 64 k),
          .store i8 (out + bOff + BitVec.ofNat 64 k), .branch (decide (k + 1 < rem)) ] ++
          chacha20XorTailLoopLeak (out + bOff) ks64 (out + bOff) rem (rem - (k + 1)) := by
      have hrk : rem - k = (rem - (k + 1)) + 1 := by omega
      have hsub : rem - (rem - (k + 1) + 1) = k := by omega
      conv => lhs; rw [hrk, chacha20XorTailLoopLeak, hsub]
    simp only [hunf] at htrl
    refine ⟨fun hmore => ?_, fun hdone => ?_⟩
    · have hk1 : k + 1 < rem := of_decide_eq_true hmore
      dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
      refine hL (rem - 1 - (k + 1)) (BitVec.ofNat 64 (k + 1), ()) m2 _ (by omega)
        ⟨k + 1, hk1, by omega, rfl, sep_ac hm2, ?_⟩
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using htrl
    · have hsub0 : rem - (k + 1) = 0 := by have := of_decide_eq_false hdone; omega
      dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
      refine hB () m2 _ ⟨sep_ac hm2, ?_⟩
      rw [hsub0, chacha20XorTailLoopLeak, List.append_nil] at htrl
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using htrl
  · have hrem0 : ¬ (rem ≠ 0) := of_decide_eq_false hzero
    dsimp only [wpGen, vals, Arg.val]
    simpa [chacha20XorTailLeak, hrem0, List.append_assoc] using hQ mT hmT

private theorem chacha20XorCore_inplace_block64_ct {Q : PostG LeakTrace []} {X : XPostG LeakTrace}
    {out ks64 kn44 : BitVec 64} {n blk : Nat} {cctr : BitVec 32}
    {R : Mem 64 → Prop} {mb : Mem 64} {trb : LeakTrace} {after : Expr Val (ContG LeakTrace) []}
    (hnLt : n < 2 ^ 64) (hblkBound : 64 * blk + 64 ≤ n)
    (hmb : (region out n ⋆ region ks64 64 ⋆ region kn44 44 ⋆ R) mb)
    (hcont : ∀ m',
      (region out n ⋆ region ks64 64 ⋆ region kn44 44 ⋆ R) m' →
      wpGen ObsSem.ct chaChaPolyBsslCtEnv Q X after m'
        (trb ++ [.call "chacha20_block"] ++ chacha20BlockLeak ks64 kn44 (kn44 + 32) ++
          chacha20XorWordLoopLeak (out + BitVec.ofNat 64 (64 * blk)) ks64
            (out + BitVec.ofNat 64 (64 * blk)) 8)) :
    wpGen ObsSem.ct chaChaPolyBsslCtEnv Q X
      (chacha20XorBlock64K (out + BitVec.ofNat 64 (64 * blk)) ks64
        (out + BitVec.ofNat 64 (64 * blk)) kn44 (kn44 + 32) cctr after) mb trb := by
  have h64 : 64 ≤ 2 ^ 64 := le_pow64_of_le64 (by decide)
  have hregKn : region kn44 44 = (region kn44 32 ⋆ region (kn44 + 32) 12) := by
    rw [show (44 : Nat) = 32 + 12 from rfl, region_split (le_pow64_of_le64 (by decide))]
    simp only [BitVec.ofNat_eq_ofNat]
  unfold chacha20XorBlock64K
  apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
  refine ⟨region out n ⋆ R, by rw [hregKn] at hmb; exact sep_ac hmb, fun m1 hm1 => ?_⟩
  have hm1Full : (region out n ⋆ region ks64 64 ⋆ region kn44 44 ⋆ R) m1 := by
    have h1 : ((region ks64 64 ⋆ (region kn44 32 ⋆ region (kn44 + 32) 12)) ⋆
        region out n ⋆ R) m1 := sep_ac hm1
    rw [← hregKn] at h1; exact sep_ac h1
  let trBlkStart := trb ++ [.call "chacha20_block"] ++ chacha20BlockLeak ks64 kn44 (kn44 + 32)
  refine wpGen_loop_break_group
    (fun () mw trw =>
      (region out n ⋆ region ks64 64 ⋆ region kn44 44 ⋆ R) mw ∧
      trw = trBlkStart ++ chacha20XorWordLoopLeak (out + BitVec.ofNat 64 (64 * blk)) ks64
        (out + BitVec.ofNat 64 (64 * blk)) 8)
    (fun r (j, ()) mw trw => ∃ w : Nat, w < 8 ∧ r = 7 - w ∧ j = BitVec.ofNat 64 (8 * w) ∧
      (region out n ⋆ region ks64 64 ⋆ region kn44 44 ⋆ R) mw ∧
      trw ++ chacha20XorWordLoopLeak (out + BitVec.ofNat 64 (64 * blk)) ks64
        (out + BitVec.ofNat 64 (64 * blk)) (8 - w) =
        trBlkStart ++ chacha20XorWordLoopLeak (out + BitVec.ofNat 64 (64 * blk)) ks64
          (out + BitVec.ofNat 64 (64 * blk)) 8)
    (fun _ () mw trw ⟨hmw, htrw⟩ => by simp only [Blocks.get_here]; exact htrw ▸ hcont mw hmw)
    (fun BW LW r ⟨j, ⟨⟩⟩ mw trw hBW hLW ⟨w, hw, _, hj, hmw, htrw⟩ => ?_)
    (fun BW LW _ hLW => by
      dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
      refine hLW 7 (0#64, ()) m1 trBlkStart ⟨0, by decide, by omega, rfl, hm1Full, ?_⟩
      simp [trBlkStart, List.append_assoc])
  subst hj; simp only [Blocks.get_here]; ct_step_pure
  have hi64 : i64.bytes = 8 := rfl
  have hmwO : (region out n ⋆ (region ks64 64 ⋆ region kn44 44 ⋆ R)) mw := sep_ac hmw
  have hmwK : (region ks64 64 ⋆ (region out n ⋆ region kn44 44 ⋆ R)) mw := sep_ac hmw
  refine wpGen_ct_load_region (Or.inr (Or.inr rfl)) hmwO (off := 64 * blk + 8 * w)
    (by exact bv_add_ofNat_ofNat out (64 * blk) (8 * w)) (by rw [hi64]; omega)
    (Nat.le_of_lt hnLt) fun _ => ?_
  refine wpGen_ct_load_region (Or.inr (Or.inr rfl)) hmwK (off := 8 * w) rfl
    (by rw [hi64]; omega) h64 fun _ => ?_
  ct_step_pure
  refine wpGen_ct_store_region (Or.inr (Or.inr rfl)) hmwO (off := 64 * blk + 8 * w)
    (by exact bv_add_ofNat_ofNat out (64 * blk) (8 * w)) (by rw [hi64]; omega)
    (Nat.le_of_lt hnLt) fun m2 hm2 => ?_
  ct_step_pure; rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]
  obtain ⟨hj1, hult⟩ := bv64_cultl_decide_ct (by decide : 0 < 8) (by decide : 8 * 8 < 2 ^ 64) hw
  rw [show BitVec.ofNat 64 (8 * w) + 8 = BitVec.ofNat 64 (8 * (w + 1)) from hj1,
    show (BitVec.ofNat 64 (8 * (w + 1))).ult 64 = decide (w + 1 < 8) from hult]
  have hunf : chacha20XorWordLoopLeak (out + BitVec.ofNat 64 (64 * blk)) ks64
      (out + BitVec.ofNat 64 (64 * blk)) (8 - w) =
      [ .load i64 (out + BitVec.ofNat 64 (64 * blk) + BitVec.ofNat 64 (8 * w)),
        .load i64 (ks64 + BitVec.ofNat 64 (8 * w)),
        .store i64 (out + BitVec.ofNat 64 (64 * blk) + BitVec.ofNat 64 (8 * w)),
        .branch (decide (w + 1 < 8)) ] ++
        chacha20XorWordLoopLeak (out + BitVec.ofNat 64 (64 * blk)) ks64
          (out + BitVec.ofNat 64 (64 * blk)) (8 - (w + 1)) := by
    have h8w : 8 - w = (8 - (w + 1)) + 1 := by omega
    have hsub : 8 - (8 - (w + 1) + 1) = w := by omega
    conv => lhs; rw [h8w, chacha20XorWordLoopLeak, hsub]
  simp only [hunf] at htrw
  refine ⟨fun hmore => ?_, fun hdone => ?_⟩
  · have hw1 : w + 1 < 8 := of_decide_eq_true hmore
    dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
    refine hLW (7 - (w + 1)) (BitVec.ofNat 64 (8 * (w + 1)), ()) m2 _ (by omega)
      ⟨w + 1, hw1, by omega, rfl, sep_ac hm2, ?_⟩
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using htrw
  · have hsub0 : 8 - (w + 1) = 0 := by have := of_decide_eq_false hdone; omega
    dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
    refine hBW () m2 _ ⟨sep_ac hm2, ?_⟩
    rw [hsub0, chacha20XorWordLoopLeak, List.append_nil] at htrw
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using htrw

/-- Exact in-place (`out = inp`) CT soundness theorem for `chacha20_xor_core`. -/
public theorem chacha20XorCore_inplace_ct :
    ∀ args m tr Q X, chacha20XorCoreInplaceCtSpec args m tr Q X →
      Func.wpGen ObsSem.ct chaChaPolyBsslCtEnv chacha20XorCoreBody args m tr Q X := by
  rintro ⟨out, ks64, inp, len, kn44, ctr0, ⟨⟩⟩ m tr₀ Q X ⟨rfl, n, R, hnLt, rfl, hm, hQ⟩
  let nb := n / 64
  let rem := n % 64
  let bOff := BitVec.ofNat 64 (64 * nb)
  dsimp only [Func.wpGen, chacha20XorCoreBody]
  ct_step_pure
  refine wpGen_join_group
    (fun (rop, rip, rlen, _, ()) mT trT =>
      rop = out + bOff ∧ rip = out + bOff ∧ rlen = BitVec.ofNat 64 rem ∧
      (region out n ⋆ region ks64 64 ⋆ region kn44 44 ⋆ R) mT ∧
      trT = tr₀ ++ [.branch (decide (64 ≤ n))] ++ chacha20XorBlocksLoopLeak out ks64 out kn44 nb nb)
    (fun T ⟨rop, rip, rlen, rctr, ⟨⟩⟩ mT trT ⟨hrop, hrip, hrlen, hmT, htrT⟩ => ?_)
    (fun T hT => ?_)
  · subst hrop hrip hrlen; simp only [Blocks.get_here]
    refine chacha20XorCore_inplace_tail_ct hnLt (Nat.mod_lt n (by decide)) (Nat.div_add_mod n 64)
      hmT fun m' hm' => ?_
    simpa only [htrT, chacha20XorCoreLeak, nb, rem, bOff, List.append_assoc] using hQ m' hm'
  · ct_step_pure; rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]
    have h64Eq : ((64 : BitVec 64).ule (BitVec.ofNat 64 n)) = decide (64 ≤ n) := by
      rw [Bool.eq_iff_iff, BitVec.ule_iff_toNat_le, decide_eq_true_eq, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hnLt]; rfl
    rw [h64Eq]
    refine ⟨fun h64True => ?_, fun h64False => ?_⟩
    · have h64Le : 64 ≤ n := of_decide_eq_true h64True
      have hnbPos : 0 < nb := Nat.div_pos h64Le (by decide)
      refine wpGen_loop_break_group
        (fun (nop, nip, nlen, nctr, ()) mb trb =>
          nop = out + bOff ∧ nip = out + bOff ∧ nlen = BitVec.ofNat 64 rem ∧
          (region out n ⋆ region ks64 64 ⋆ region kn44 44 ⋆ R) mb ∧
          trb = tr₀ ++ [.branch (decide (64 ≤ n))] ++
            chacha20XorBlocksLoopLeak out ks64 out kn44 nb nb)
        (fun r (cop, cip, clen, cctr, ()) mb trb => ∃ blk : Nat, blk < nb ∧ r = nb - 1 - blk ∧
          cop = out + BitVec.ofNat 64 (64 * blk) ∧ cip = out + BitVec.ofNat 64 (64 * blk) ∧
          clen = BitVec.ofNat 64 (n - 64 * blk) ∧
          (region out n ⋆ region ks64 64 ⋆ region kn44 44 ⋆ R) mb ∧
          trb ++ chacha20XorBlocksLoopLeak out ks64 out kn44 nb (nb - blk) =
            tr₀ ++ [.branch (decide (64 ≤ n))] ++
              chacha20XorBlocksLoopLeak out ks64 out kn44 nb nb)
        (fun _ ⟨nop, nip, nlen, nctr, ⟨⟩⟩ mb trb ⟨hnop, hnip, hnlen, hmb, htrb⟩ => by
          simp only [Blocks.get_here]; dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
          exact hT (nop, nip, nlen, nctr, ()) mb trb ⟨hnop, hnip, hnlen, hmb, htrb⟩)
        (fun B L r ⟨cop, cip, clen, cctr, ⟨⟩⟩ mb trb hB hL
          ⟨blk, hblk, _, hcop, hcip, hclen, hmb, htrb⟩ => ?_)
        (fun B L _ hL => by
          dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
          exact hL (nb - 1) (out, out, BitVec.ofNat 64 n, ctr0, ()) m
            (tr₀ ++ [.branch (decide (64 ≤ n))])
            ⟨0, hnbPos, by omega, by simp, by simp, by simp, hm, by simp [List.append_assoc]⟩)
      subst hcop hcip hclen; simp only [Blocks.get_here]
      have hblkBound : 64 * blk + 64 ≤ n := by
        have := Nat.mul_le_mul_left 64 (by omega : blk + 1 ≤ nb)
        have := Nat.mul_div_le n 64; omega
      refine chacha20XorCore_inplace_block64_ct hnLt hblkBound hmb fun mw hmw => ?_
      ct_step_pure; rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]
      have hcop1 : out + BitVec.ofNat 64 (64 * blk) + 64 =
          out + BitVec.ofNat 64 (64 * (blk + 1)) := by
        simpa [Nat.mul_add] using bv_add_ofNat_ofNat out (64 * blk) 64
      have hclen1 : BitVec.ofNat 64 (n - 64 * blk) - 64 =
          BitVec.ofNat 64 (n - 64 * (blk + 1)) := by
        rw [show n - 64 * blk = (n - 64 * (blk + 1)) + 64 by omega, ← bv64_add_ofNat_nat,
          show BitVec.ofNat 64 64 = (64 : BitVec 64) from rfl, BitVec.add_sub_cancel]
      have hmoreEq :
          ((64 : BitVec 64).ule (BitVec.ofNat 64 (n - 64 * (blk + 1)))) =
            decide (blk + 1 < nb) := by
        rw [Bool.eq_iff_iff, BitVec.ule_iff_toNat_le, decide_eq_true_eq,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n - 64 * (blk + 1) < 2 ^ 64)]
        show 64 ≤ n - 64 * (blk + 1) ↔ blk + 1 < nb
        constructor
        · intro hle
          exact Nat.lt_of_not_ge fun hge => by
            have : (blk + 2) * 64 ≤ n := by
              have := Nat.mul_div_le n 64
              have : 64 * (blk + 1) ≤ 64 * nb := Nat.mul_le_mul_left 64 (by omega)
              omega
            have := (Nat.le_div_iff_mul_le (by decide : 0 < 64)).mpr this
            change blk + 2 ≤ nb at this; omega
        · intro hlt
          have := Nat.mul_le_mul_left 64 (by omega : blk + 2 ≤ nb)
          have := Nat.mul_div_le n 64; omega
      rw [hcop1, hclen1, hmoreEq]
      have hunf : chacha20XorBlocksLoopLeak out ks64 out kn44 nb (nb - blk) =
          [.call "chacha20_block"] ++ chacha20BlockLeak ks64 kn44 (kn44 + 32) ++
          chacha20XorWordLoopLeak (out + BitVec.ofNat 64 (64 * blk)) ks64
            (out + BitVec.ofNat 64 (64 * blk)) 8 ++
          [.branch (decide (blk + 1 < nb))] ++
            chacha20XorBlocksLoopLeak out ks64 out kn44 nb (nb - (blk + 1)) := by
        have hnbk : nb - blk = (nb - (blk + 1)) + 1 := by omega
        have hsub : nb - (nb - (blk + 1) + 1) = blk := by omega
        conv => lhs; rw [hnbk, chacha20XorBlocksLoopLeak, hsub]
      rw [hunf, ← List.append_assoc, ← List.append_assoc] at htrb
      refine ⟨fun hmore => ?_, fun hdone => ?_⟩
      · have hblk1 : blk + 1 < nb := of_decide_eq_true hmore
        dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
        refine hL (nb - 1 - (blk + 1)) _ mw _ (by omega)
          ⟨blk + 1, hblk1, by omega, rfl, rfl, rfl, hmw, ?_⟩
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using htrb
      · have hsub0 : nb - (blk + 1) = 0 := by have := of_decide_eq_false hdone; omega
        have hblk1Eq : blk + 1 = nb := by omega
        have hremEq : n - 64 * (blk + 1) = rem := by rw [hblk1Eq]; dsimp [nb, rem]; omega
        dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
        refine hB _ mw _ ⟨by rw [hblk1Eq], by rw [hblk1Eq], by rw [hremEq], hmw, ?_⟩
        rw [hsub0, chacha20XorBlocksLoopLeak, List.append_nil] at htrb
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using htrb
    · have hn64 : n < 64 := Nat.lt_of_not_le (of_decide_eq_false h64False)
      have hnb0 : nb = 0 := Nat.div_eq_of_lt hn64
      dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
      refine hT (out, out, BitVec.ofNat 64 n, ctr0, ()) m _
        ⟨by simp [bOff, hnb0], by simp [bOff, hnb0], by simp [rem, Nat.mod_eq_of_lt hn64], hm, ?_⟩
      simp [nb, hnb0, chacha20XorBlocksLoopLeak]

/-- Disjunctive (disjoint ∨ exact in-place) CT soundness theorem for `chacha20_xor_core`. -/
public theorem chacha20XorCoreBssl_ct_sound :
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
  rw [h1, h2]; ac_rfl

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

private theorem aeadChaChaBsslSealWork_ct {Q : PostG LeakTrace [i64]} {X : XPostG LeakTrace}
    {out cfg60 aad pt : BitVec 64} {aadLen ptLen maxOutLen : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} {tr0 : LeakTrace}
    (haadLt : aadLen < 2 ^ 64) (hptLt : ptLen < 2 ^ 64)
    (hneed : ptLen + 16 ≤ maxOutLen) (hmo : maxOutLen < 2 ^ 64)
    (hmode : (pt = out ∧
      (region out maxOutLen ⋆ region cfg60 44 ⋆
        array64 (cfg60 + 44#64) [12#64] ⋆ array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
        region aad aadLen ⋆ R) m ∧
      ∀ (ws72 : BitVec 64) m',
        (region out maxOutLen ⋆ region cfg60 44 ⋆
          array64 (cfg60 + 44#64) [12#64] ⋆ array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
          region aad aadLen ⋆ R) m' →
        Q (1#64, ()) m' (tr0 ++
          [.call "chacha20_xor_core"] ++ chacha20XorCoreLeak out ws72 out ptLen cfg60 ++
          [.call "chacha20_block"] ++ chacha20BlockLeak ws72 cfg60 (cfg60 + 32#64) ++
          [.call "poly1305_aead_mac"] ++
          poly1305AeadMacLeak (out + BitVec.ofNat 64 ptLen) ws72 aad aadLen out ptLen ++
          [.call "memzero_bytes"] ++ memzeroBytesLeak ws72 88)) ∨
      ((region out maxOutLen ⋆ region cfg60 44 ⋆
        array64 (cfg60 + 44#64) [12#64] ⋆ array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
        region aad aadLen ⋆ region pt ptLen ⋆ R) m ∧
      ∀ (ws72 : BitVec 64) m',
        (region out maxOutLen ⋆ region cfg60 44 ⋆
          array64 (cfg60 + 44#64) [12#64] ⋆ array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
          region aad aadLen ⋆ region pt ptLen ⋆ R) m' →
        Q (1#64, ()) m' (tr0 ++
          [.call "chacha20_xor_core"] ++ chacha20XorCoreLeak out ws72 pt ptLen cfg60 ++
          [.call "chacha20_block"] ++ chacha20BlockLeak ws72 cfg60 (cfg60 + 32#64) ++
          [.call "poly1305_aead_mac"] ++
          poly1305AeadMacLeak (out + BitVec.ofNat 64 ptLen) ws72 aad aadLen out ptLen ++
          [.call "memzero_bytes"] ++ memzeroBytesLeak ws72 88))) :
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
    ac_rfl
  dsimp only [aeadChaChaBsslSealWorkK]
  refine ⟨⟨by decide, by decide, by decide⟩, fun ws72 bs _ hbs m_all hm_all done hdone => ?_⟩
  rcases hmode with ⟨hptEq, hm, hQ⟩ | ⟨hm, hQ⟩
  · -- Exact in-place (pt = out)
    subst pt
    have hmAll := sep_eq_m_region hbs hm hm_all
    ct_step_pure
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine Or.inr ⟨rfl, ptLen,
      region (out + BitVec.ofNat 64 ptLen) 16 ⋆
        region (out + BitVec.ofNat 64 ptLen + 16#64) (maxOutLen - ptLen - 16) ⋆
        array64 (cfg60 + 44#64) [12#64] ⋆ array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
        region aad aadLen ⋆ region (ws72 + 64#64) 8 ⋆ region (ws72 + 72#64) 16 ⋆
        region (ws72 + 88#64) 8 ⋆ R,
      hptLt, rfl,
      by rw [region96_split ws72, hregOut] at hmAll; exact sep_ac hmAll,
      fun m1 hm1 => ?_⟩
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine ⟨region out ptLen ⋆ region (out + BitVec.ofNat 64 ptLen) 16 ⋆
        region (out + BitVec.ofNat 64 ptLen + 16#64) (maxOutLen - ptLen - 16) ⋆
        array64 (cfg60 + 44#64) [12#64] ⋆ array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
        region aad aadLen ⋆ region (ws72 + 64#64) 8 ⋆ region (ws72 + 72#64) 16 ⋆
        region (ws72 + 88#64) 8 ⋆ R,
      by rw [region44_of_32_12 cfg60] at hm1; exact sep_ac hm1,
      fun m2 hm2 => ?_⟩
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine ⟨aadLen, ptLen,
      region (out + BitVec.ofNat 64 ptLen + 16#64) (maxOutLen - ptLen - 16) ⋆
        region cfg60 44 ⋆ array64 (cfg60 + 44#64) [12#64] ⋆
        array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
        region (ws72 + 72#64) 16 ⋆ region (ws72 + 88#64) 8 ⋆ R,
      haadLt, hptLt, rfl, rfl,
      by have hm2' : ((region ws72 64 ⋆ region (ws72 + 64#64) 8) ⋆
           ((region cfg60 32 ⋆ region (cfg60 + 32#64) 12) ⋆
            region (out + BitVec.ofNat 64 ptLen) 16 ⋆ region aad aadLen ⋆ region out ptLen ⋆
            region (out + BitVec.ofNat 64 ptLen + 16#64) (maxOutLen - ptLen - 16) ⋆
            array64 (cfg60 + 44#64) [12#64] ⋆ array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
            region (ws72 + 72#64) 16 ⋆ region (ws72 + 88#64) 8 ⋆ R)) m2 := sep_ac hm2
         rw [← region72_of_64_8 ws72, ← region44_of_32_12 cfg60] at hm2'
         exact sep_ac hm2',
      fun m3 hm3 => ?_⟩
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine ⟨88,
      region out maxOutLen ⋆ region cfg60 44 ⋆ array64 (cfg60 + 44#64) [12#64] ⋆
        array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
        region aad aadLen ⋆ region (ws72 + 88#64) 8 ⋆ R,
      le_pow64_of_le128 (by decide), rfl,
      by have hm3' : ((region ws72 72 ⋆ region (ws72 + 72#64) 16) ⋆
           ((region out ptLen ⋆ region (out + BitVec.ofNat 64 ptLen) 16 ⋆
             region (out + BitVec.ofNat 64 ptLen + 16#64) (maxOutLen - ptLen - 16)) ⋆
            region cfg60 44 ⋆ array64 (cfg60 + 44#64) [12#64] ⋆
            array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
            region aad aadLen ⋆ region (ws72 + 88#64) 8 ⋆ R)) m3 := sep_ac hm3
         rw [← region88_of_72_16 ws72, ← hregOut] at hm3'; exact sep_ac hm3',
      fun m4 hm4 => ?_⟩
    dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
    have hm4Reg : ((region out maxOutLen ⋆ region cfg60 44 ⋆
        array64 (cfg60 + 44#64) [12#64] ⋆ array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
        region aad aadLen ⋆ R) ⋆ region ws72 96) m4 := by
      rw [region96_of_88_8 ws72]; exact sep_ac hm4
    obtain ⟨m', hsep, hm'⟩ := sep_region_reclaim_ct hm4Reg
    refine hdone (1#64, ()) m4 _ ⟨m', hsep, ?_⟩
    dsimp only [wpGen, vals, Arg.val]
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hQ ws72 m' hm'
  · -- Disjoint
    have hmAll := sep_eq_m_region hbs hm hm_all
    ct_step_pure
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine Or.inl ⟨ptLen,
      region (out + BitVec.ofNat 64 ptLen) 16 ⋆
        region (out + BitVec.ofNat 64 ptLen + 16#64) (maxOutLen - ptLen - 16) ⋆
        array64 (cfg60 + 44#64) [12#64] ⋆ array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
        region aad aadLen ⋆ region (ws72 + 64#64) 8 ⋆ region (ws72 + 72#64) 16 ⋆
        region (ws72 + 88#64) 8 ⋆ R,
      hptLt, rfl,
      by rw [region96_split ws72, hregOut] at hmAll; exact sep_ac hmAll,
      fun m1 hm1 => ?_⟩
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine ⟨region out ptLen ⋆ region (out + BitVec.ofNat 64 ptLen) 16 ⋆
        region (out + BitVec.ofNat 64 ptLen + 16#64) (maxOutLen - ptLen - 16) ⋆
        array64 (cfg60 + 44#64) [12#64] ⋆ array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
        region aad aadLen ⋆ region pt ptLen ⋆ region (ws72 + 64#64) 8 ⋆
        region (ws72 + 72#64) 16 ⋆ region (ws72 + 88#64) 8 ⋆ R,
      by rw [region44_of_32_12 cfg60] at hm1; exact sep_ac hm1,
      fun m2 hm2 => ?_⟩
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine ⟨aadLen, ptLen,
      region (out + BitVec.ofNat 64 ptLen + 16#64) (maxOutLen - ptLen - 16) ⋆
        region cfg60 44 ⋆ array64 (cfg60 + 44#64) [12#64] ⋆
        array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
        region pt ptLen ⋆ region (ws72 + 72#64) 16 ⋆ region (ws72 + 88#64) 8 ⋆ R,
      haadLt, hptLt, rfl, rfl,
      by have hm2' : ((region ws72 64 ⋆ region (ws72 + 64#64) 8) ⋆
           ((region cfg60 32 ⋆ region (cfg60 + 32#64) 12) ⋆
            region (out + BitVec.ofNat 64 ptLen) 16 ⋆ region aad aadLen ⋆ region out ptLen ⋆
            region (out + BitVec.ofNat 64 ptLen + 16#64) (maxOutLen - ptLen - 16) ⋆
            array64 (cfg60 + 44#64) [12#64] ⋆ array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
            region pt ptLen ⋆ region (ws72 + 72#64) 16 ⋆ region (ws72 + 88#64) 8 ⋆ R)) m2 :=
           sep_ac hm2
         rw [← region72_of_64_8 ws72, ← region44_of_32_12 cfg60] at hm2'
         exact sep_ac hm2',
      fun m3 hm3 => ?_⟩
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine ⟨88,
      region out maxOutLen ⋆ region cfg60 44 ⋆ array64 (cfg60 + 44#64) [12#64] ⋆
        array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
        region aad aadLen ⋆ region pt ptLen ⋆ region (ws72 + 88#64) 8 ⋆ R,
      le_pow64_of_le128 (by decide), rfl,
      by have hm3' : ((region ws72 72 ⋆ region (ws72 + 72#64) 16) ⋆
           ((region out ptLen ⋆ region (out + BitVec.ofNat 64 ptLen) 16 ⋆
             region (out + BitVec.ofNat 64 ptLen + 16#64) (maxOutLen - ptLen - 16)) ⋆
            region cfg60 44 ⋆ array64 (cfg60 + 44#64) [12#64] ⋆
            array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
            region aad aadLen ⋆ region pt ptLen ⋆ region (ws72 + 88#64) 8 ⋆ R)) m3 := sep_ac hm3
         rw [← region88_of_72_16 ws72, ← hregOut] at hm3'; exact sep_ac hm3',
      fun m4 hm4 => ?_⟩
    dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
    have hm4Reg : ((region out maxOutLen ⋆ region cfg60 44 ⋆
        array64 (cfg60 + 44#64) [12#64] ⋆ array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
        region aad aadLen ⋆ region pt ptLen ⋆ R) ⋆ region ws72 96) m4 := by
      rw [region96_of_88_8 ws72]; exact sep_ac hm4
    obtain ⟨m', hsep, hm'⟩ := sep_region_reclaim_ct hm4Reg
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
  dsimp only [Func.wpGen, aeadChaChaBsslSealBody]
  ct_step_pure
  rcases hmode with ⟨halias, hm, hQ⟩ | ⟨rfl, hm, hQ⟩
  · have hmN : (array64 (cfg60 + 44#64) [12#64] ⋆
        (region out maxOutLen ⋆ region cfg60 44 ⋆
          array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
          region aad aadLen ⋆ region pt ptLen ⋆ R)) m := sep_ac hm
    have hmM : (array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
        (region out maxOutLen ⋆ region cfg60 44 ⋆ array64 (cfg60 + 44#64) [12#64] ⋆
          region aad aadLen ⋆ region pt ptLen ⋆ R)) m := sep_ac hm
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
    ct_step_pure; rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]; rw [hnotLong]
    refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    ct_step_pure; rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]; rw [hnotShort]
    refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    refine aeadChaChaBsslSealWork_ct haadLt hptLt hneed hmo (Or.inr ⟨hm, fun ws72 m' hm' => ?_⟩)
    simpa only [aeadChaChaBsslSealWorkLeak, List.append_assoc, List.cons_append,
      List.nil_append, show (1#64 == 0#64) = false by decide,
      show (12#64 != 12#64) = false by decide] using hQ 1#64 ws72 m' hm'
  · have hmN : (array64 (cfg60 + 44#64) [12#64] ⋆
        (region out maxOutLen ⋆ region cfg60 44 ⋆
          array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
          region aad aadLen ⋆ R)) m := sep_ac hm
    have hmM : (array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
        (region out maxOutLen ⋆ region cfg60 44 ⋆ array64 (cfg60 + 44#64) [12#64] ⋆
          region aad aadLen ⋆ R)) m := sep_ac hm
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
    ct_step_pure; rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]; rw [hnotLong]
    refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    ct_step_pure; rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]; rw [hnotShort]
    refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    refine aeadChaChaBsslSealWork_ct haadLt hptLt hneed hmo
      (Or.inl ⟨rfl, hm, fun ws72 m' hm' => ?_⟩)
    simpa only [aeadChaChaBsslSealWorkLeak, List.append_assoc, List.cons_append,
      List.nil_append, show (1#64 == 0#64) = false by decide,
      show (12#64 != 12#64) = false by decide] using hQ 1#64 ws72 m' hm'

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
      ac_rfl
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
      by rw [region96_split ws72, region44_of_32_12 cfg60] at hmAll; exact sep_ac hmAll,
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
            region (ws72 + 72#64) 16 ⋆ region (ws72 + 88#64) 8 ⋆ R)) m1 := sep_ac hm1
         rw [← region72_of_64_8 ws72, ← region44_of_32_12 cfg60, hregBufCt] at hm1'
         exact sep_ac hm1',
      fun m2 hm2 => ?_⟩
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine ⟨region out ctLen ⋆
        region (out + BitVec.ofNat 64 ctLen + 16#64) (bufLen - ctLen - 16) ⋆
        region ws72 72 ⋆ region aad aadLen ⋆ region cfg60 44 ⋆
        array64 (cfg60 + 44#64) [12#64] ⋆ array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
        region (ws72 + 88#64) 8 ⋆ R,
      sep_ac hm2, fun rc m3 hm3 => ?_⟩
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine Or.inr ⟨rfl, ctLen,
      region (out + BitVec.ofNat 64 ctLen) 16 ⋆
        region (out + BitVec.ofNat 64 ctLen + 16#64) (bufLen - ctLen - 16) ⋆
        region (ws72 + 64#64) 8 ⋆ region (ws72 + 72#64) 16 ⋆ region aad aadLen ⋆
        array64 (cfg60 + 44#64) [12#64] ⋆ array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
        region (ws72 + 88#64) 8 ⋆ R,
      hctLt, rfl,
      by rw [region72_of_64_8 ws72] at hm3; exact sep_ac hm3,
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
            region aad aadLen ⋆ region (ws72 + 88#64) 8 ⋆ R)) m4 := sep_ac hm4
         rw [← hregBufCt, hregBufMax, ← region72_of_64_8 ws72, ← region88_of_72_16 ws72] at hm4'
         exact sep_ac hm4',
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
            region aad aadLen ⋆ region (ws72 + 88#64) 8 ⋆ R)) m5 := sep_ac hm5
         rw [← hregBufMax] at hm5'; exact sep_ac hm5',
      fun m6 hm6 => ?_⟩
    dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
    have hm6Reg : ((region out bufLen ⋆ region cfg60 44 ⋆
        array64 (cfg60 + 44#64) [12#64] ⋆ array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
        region aad aadLen ⋆ R) ⋆ region ws72 96) m6 := by
      rw [region96_of_88_8 ws72]; exact sep_ac hm6
    obtain ⟨m', hsep, hm'⟩ := sep_region_reclaim_ct hm6Reg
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
      by rw [region96_split ws72, region44_of_32_12 cfg60] at hmAll; exact sep_ac hmAll,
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
            region (ws72 + 88#64) 8 ⋆ R)) m1 := sep_ac hm1
         rw [← region72_of_64_8 ws72, ← region44_of_32_12 cfg60, hregCt] at hm1'
         exact sep_ac hm1',
      fun m2 hm2 => ?_⟩
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine ⟨region out maxOutLen ⋆ region ct_tag ctLen ⋆
        region ws72 72 ⋆ region aad aadLen ⋆ region cfg60 44 ⋆
        array64 (cfg60 + 44#64) [12#64] ⋆ array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
        region (ws72 + 88#64) 8 ⋆ R,
      sep_ac hm2, fun rc m3 hm3 => ?_⟩
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine Or.inl ⟨ctLen,
      region (out + BitVec.ofNat 64 ctLen) (maxOutLen - ctLen) ⋆
        region (ct_tag + BitVec.ofNat 64 ctLen) 16 ⋆
        region (ws72 + 64#64) 8 ⋆ region (ws72 + 72#64) 16 ⋆ region aad aadLen ⋆
        array64 (cfg60 + 44#64) [12#64] ⋆ array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
        region (ws72 + 88#64) 8 ⋆ R,
      hctLt, rfl,
      by rw [region72_of_64_8 ws72, hregOut] at hm3; exact sep_ac hm3,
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
            region aad aadLen ⋆ region (ws72 + 88#64) 8 ⋆ R)) m4 := sep_ac hm4
         rw [← hregOut, ← hregCt, ← region72_of_64_8 ws72, ← region88_of_72_16 ws72] at hm4'
         exact sep_ac hm4',
      fun m5 hm5 => ?_⟩
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine ⟨88,
      region out maxOutLen ⋆ region cfg60 44 ⋆ array64 (cfg60 + 44#64) [12#64] ⋆
        array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
        region aad aadLen ⋆ region ct_tag (ctLen + 16) ⋆ region (ws72 + 88#64) 8 ⋆ R,
      le_pow64_of_le128 (by decide), rfl, sep_ac hm5,
      fun m6 hm6 => ?_⟩
    dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
    have hm6Reg : ((region out maxOutLen ⋆ region cfg60 44 ⋆
        array64 (cfg60 + 44#64) [12#64] ⋆ array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
        region aad aadLen ⋆ region ct_tag (ctLen + 16) ⋆ R) ⋆ region ws72 96) m6 := by
      rw [region96_of_88_8 ws72]; exact sep_ac hm6
    obtain ⟨m', hsep, hm'⟩ := sep_region_reclaim_ct hm6Reg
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
          region aad aadLen ⋆ region ct_tag (ctLen + 16) ⋆ R)) m := sep_ac hm
    have hmM : (array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
        (region out maxOutLen ⋆ region cfg60 44 ⋆ array64 (cfg60 + 44#64) [12#64] ⋆
          region aad aadLen ⋆ region ct_tag (ctLen + 16) ⋆ R)) m := sep_ac hm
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
          region aad aadLen ⋆ R)) m := sep_ac hm
    have hmM : (array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
        (region out bufLen ⋆ region cfg60 44 ⋆ array64 (cfg60 + 44#64) [12#64] ⋆
          region aad aadLen ⋆ R)) m := sep_ac hm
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
    hctTagLt, rfl, sep_ac hm, fun m1 hm1 => ?_⟩
  apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
  refine ⟨aadLen, ctLen, maxOutLen, region src_ct_tag (ctLen + 16) ⋆ R,
    haadLt, hctMax, hctLeMax, by omega, rfl, rfl,
    Or.inr ⟨rfl, ctLen + 16, Nat.le_refl _, hmaxLeCt, Nat.le_of_lt hctTagLt, sep_ac hm1,
      fun rc ws72 m2 hm2 => ?_⟩⟩
  dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
  simpa only [aeadChaChaInplaceOpenEntryLeak, List.append_assoc, List.cons_append,
    List.nil_append] using hQ rc ws72 m2 (sep_ac hm2)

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
