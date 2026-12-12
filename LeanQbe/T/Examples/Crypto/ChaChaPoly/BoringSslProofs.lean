/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.ChaChaPoly.BoringSslProgram
public import LeanQbe.T.Examples.Crypto.ChaChaPoly.Proofs
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.WPGenConjLemmas
import LeanQbe.T.WfLemmas
import LeanQbe.T.FlatLemmas

/-!
# BoringSSL-Fidelity In-Place-Safe ChaCha20-Poly1305 Functional WP Proofs (`BoringSslProofs.lean`)

Proves (`<= std3`, `0` sorry, `0` ISA imports) complete functional correctness for all `21`
functions in `chaChaPolyBsslMod`:
1. 60-byte config marshaling (`chachaBsslCfg_split`) and 96-byte private stack workspace
   split/merge helpers (`stack96_split`, `stack96_merge_to_region`).
2. Exact in-place (`out = inp`) `chacha20XorCoreInplaceSpec` & `chacha20XorCore_inplace_wp`, and
   disjunctive `chacha20XorCoreBsslSpec := Spec.or chacha20XorCoreSpec chacha20XorCoreInplaceSpec`.
3. Helper WP proofs: `chachaCheckAlias_wp` and `chachaCopyBytes_wp`.
4. 4-case BoringSSL AEAD WP specs & proofs:
   - `aeadChaChaBsslSeal_wp`: partial overlap, early-error zeroize, disjoint seal, exact in-place.
   - `aeadChaChaBsslOpen_wp`: partial overlap, early-error zeroize, disjoint open, exact in-place
     (proving the P0 tag-clobber bug is eliminated by `Expr.stackalloc 96 16`).
   - `aeadChaChaInplaceOpenEntry_wp`: 6-arg in-place entry wrapper.
5. Closed `chaChaPolyBsslMod_ok : ModuleOk chaChaPolyBsslEnv chaChaPolyBsslMod`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.ChaChaPoly

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.SemExt

local macro "step_call" : tactic => `(tactic| (
  apply wp_call_direct
  simp only [vals_cons, vals_nil, Arg.val_var, Arg.val_imm]))

/-! ## 1. Config Marshaling & 96-Byte Stack Workspace Helpers -/

private theorem bytes_eq_eq_At (p : BitVec 64) (bs : List UInt8) :
    bytes p bs = Eq (bs.At p) := by
  funext m; apply propext; simp [bytes, eq_comm]

private theorem sep_eq_m_elim {P : Mem 64 → Prop} {p : BitVec 64} {bs : List UInt8}
    {m m_all : Mem 64} (hm : P m) (hall : (Eq m ⋆ bytes p bs) m_all) :
    (P ⋆ Eq (bs.At p)) m_all := by
  rw [bytes_eq_eq_At] at hall
  rw [sep_iff] at hall ⊢
  obtain ⟨m1, m2, hu, hd, rfl, h2⟩ := hall
  exact ⟨m, m2, hu, hd, hm, h2⟩

private theorem sep_region_reclaim {P : Mem 64 → Prop} {p : BitVec 64} {sz : Nat}
    {m_out : Mem 64} (h : (P ⋆ region p sz) m_out) :
    ∃ m', (Eq m' ⋆ region p sz) m_out ∧ P m' := by
  rw [sep_iff] at h
  obtain ⟨m1, m2, hu, hd, hP, hR⟩ := h
  exact ⟨m1, sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hR⟩, hP⟩

private theorem natToLEBytes_8_eq_array64 (p : BitVec 64) {n : Nat} (hn : n < 2 ^ 64) :
    Eq ((natToLEBytes 8 n).At p) = array64 p [BitVec.ofNat 64 n] := by
  rw [array64_eq_At p [BitVec.ofNat 64 n] (le_pow64_of_le64 (by simp))]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, u64ToLE,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

/-- Splits the 60-byte BoringSSL config buffer `chachaBsslCfg key32 nonce12 nonceLen maxOutLen`
into `key32`, `nonce12`, `le64(nonceLen)`, and `le64(maxOutLen)`. -/
public theorem chachaBsslCfg_split (cfg60 : BitVec 64) {key32 nonce12 : List UInt8}
    {nonceLen maxOutLen : Nat} (hk : key32.length = 32) (hn : nonce12.length = 12)
    (hnl : nonceLen < 2 ^ 64) (hmo : maxOutLen < 2 ^ 64) :
    Eq ((chachaBsslCfg key32 nonce12 nonceLen maxOutLen).At cfg60) =
      (Eq (key32.At cfg60) ⋆ Eq (nonce12.At (cfg60 + 32)) ⋆
        array64 (cfg60 + 44#64) [BitVec.ofNat 64 nonceLen] ⋆
        array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen]) := by
  dsimp only [chachaBsslCfg]
  rw [eq_append_At cfg60 _ _ (le_pow64_of_le64 (by simp [hk, hn, natToLEBytes_length])),
    eq_append_At cfg60 _ _ (le_pow64_of_le64 (by simp [hk, hn, natToLEBytes_length])),
    eq_append_At cfg60 _ _ (le_pow64_of_le64 (by simp [hk, hn]))]
  simp only [List.length_append, hk, hn, natToLEBytes_length, Nat.reduceAdd,
    natToLEBytes_8_eq_array64 _ hnl, natToLEBytes_8_eq_array64 _ hmo]
  rfl

private theorem stack96_split (p : BitVec 64) {bs : List UInt8} (hlen : bs.length = 96) :
    ∃ (ks64 ws8 calc16 pad8 : List UInt8),
      ks64.length = 64 ∧ ws8.length = 8 ∧ calc16.length = 16 ∧ pad8.length = 8 ∧
      Eq (bs.At p) =
        (Eq (ks64.At p) ⋆ Eq (ws8.At (p + 64#64)) ⋆
          Eq (calc16.At (p + 72#64)) ⋆ Eq (pad8.At (p + 88#64))) := by
  refine ⟨bs.take 64, (bs.drop 64).take 8, (bs.drop 72).take 16, bs.drop 88,
    List.length_take_of_le (by omega),
    List.length_take_of_le (by rw [List.length_drop]; omega),
    List.length_take_of_le (by rw [List.length_drop]; omega),
    by rw [List.length_drop]; omega, ?_⟩
  have h1 : (bs.take 64).length = 64 := List.length_take_of_le (by omega)
  have h2 : ((bs.drop 64).take 8).length = 8 :=
    List.length_take_of_le (by rw [List.length_drop]; omega)
  have h3 : ((bs.drop 72).take 16).length = 16 :=
    List.length_take_of_le (by rw [List.length_drop]; omega)
  have h4 : (bs.drop 88).length = 8 := by rw [List.length_drop]; omega
  conv => lhs; rw [← List.take_append_drop 64 bs,
    ← List.take_append_drop 8 (bs.drop 64), List.drop_drop,
    ← List.take_append_drop 16 (bs.drop 72), List.drop_drop]
  rw [eq_append_At p _ _ (le_pow64_of_le128 (by simp [h1, h2, h3, h4])), h1,
    eq_append_At (p + 64#64) _ _ (le_pow64_of_le128 (by simp [h2, h3, h4])), h2,
    eq_append_At (p + 64#64 + 8#64) _ _ (le_pow64_of_le128 (by simp [h3, h4])), h3]
  have ha1 : p + 64#64 + 8#64 = p + 72#64 := by rw [BitVec.add_assoc]; rfl
  have ha2 : p + 72#64 + 16#64 = p + 88#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha1, ha2]
  ac_rfl

private theorem stack96_merge_to_region (p : BitVec 64) {ws88 pad8 : List UInt8}
    (h88 : ws88.length = 88) (h8 : pad8.length = 8) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (ws88.At p) ⋆ Eq (pad8.At (p + 88#64)) ⋆ R) m) :
    (R ⋆ region p 96) m := by
  have hm1 : (Eq ((ws88 ++ pad8).At p) ⋆ R) m := by
    rw [eq_append_At p ws88 pad8 (le_pow64_of_le128 (by omega)), h88]
    exact sep_ac hm
  have hm2 : (region p 96 ⋆ R) m := eq_At_to_region (by rw [List.length_append, h88, h8]) hm1
  exact sep_ac hm2

private theorem bssl_ws72_otk_eq (ws72 : BitVec 64) (keyBs nonceBs ws8 : List UInt8)
    (hws8L : ws8.length = 8) :
    (aeadPoly1305Key keyBs nonceBs).length = 32 ∧
    ((chacha20BlockBytes keyBs 0#32 nonceBs).drop 32 ++ ws8).length = 40 ∧
    (Eq ((chacha20BlockBytes keyBs 0#32 nonceBs).At ws72) ⋆ Eq (ws8.At (ws72 + 64#64))) =
      (Eq ((aeadPoly1305Key keyBs nonceBs).At ws72) ⋆
        Eq (((chacha20BlockBytes keyBs 0#32 nonceBs).drop 32 ++ ws8).At (ws72 + 32#64))) := by
  let blk0 := chacha20BlockBytes keyBs 0#32 nonceBs
  let otk := aeadPoly1305Key keyBs nonceBs
  have hblk0L : blk0.length = 64 := chacha20BlockBytes_length _ _ _
  have hotkL : otk.length = 32 := List.length_take_of_le (by rw [hblk0L]; decide)
  refine ⟨hotkL, by rw [List.length_append, List.length_drop, hblk0L, hws8L], ?_⟩
  change (Eq (blk0.At ws72) ⋆ Eq (ws8.At (ws72 + 64#64))) =
    (Eq (otk.At ws72) ⋆ Eq ((blk0.drop 32 ++ ws8).At (ws72 + 32#64)))
  conv => lhs; rw [(List.take_append_drop 32 blk0).symm]
  change (Eq ((otk ++ blk0.drop 32).At ws72) ⋆ Eq (ws8.At (ws72 + 64#64))) =
    (Eq (otk.At ws72) ⋆ Eq ((blk0.drop 32 ++ ws8).At (ws72 + 32#64)))
  rw [eq_append_At ws72 otk (blk0.drop 32)
        (le_pow64_of_le128 (by rw [hotkL, List.length_drop, hblk0L]; decide)), hotkL]
  conv => rhs; rw [eq_append_At (ws72 + 32#64) (blk0.drop 32) ws8
      (le_pow64_of_le128 (by rw [List.length_drop, hblk0L, hws8L]; decide)),
    show (blk0.drop 32).length = 32 by simp [hblk0L]]
  have ha : ws72 + 32#64 + 32#64 = ws72 + 64#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha]; ac_rfl

private theorem bssl_ws72_to_64_8 (ws72 : BitVec 64) (otk scr40 : List UInt8)
    (hotk : otk.length = 32) (hscr : scr40.length = 40) :
    (otk ++ scr40.take 32).length = 64 ∧ (scr40.drop 32).length = 8 ∧
    (Eq (otk.At ws72) ⋆ Eq (scr40.At (ws72 + 32#64))) =
      (Eq ((otk ++ scr40.take 32).At ws72) ⋆ Eq ((scr40.drop 32).At (ws72 + 64#64))) := by
  have htk : (scr40.take 32).length = 32 := List.length_take_of_le (by omega)
  have hdr : (scr40.drop 32).length = 8 := by rw [List.length_drop, hscr]
  refine ⟨by rw [List.length_append, hotk, htk], hdr, ?_⟩
  conv => rhs; rw [eq_append_At ws72 otk (scr40.take 32)
    (le_pow64_of_le128 (by rw [hotk, htk]; decide)), hotk]
  conv => lhs; rw [(List.take_append_drop 32 scr40).symm,
    eq_append_At (ws72 + 32#64) (scr40.take 32) (scr40.drop 32)
      (le_pow64_of_le128 (by rw [htk, hdr]; decide)), htk]
  have ha : ws72 + 32#64 + 32#64 = ws72 + 64#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha]; ac_rfl

private theorem bssl_ws88_of_otk_scr_calc (ws72 : BitVec 64) (otk scr40 calc16 : List UInt8)
    (hotk : otk.length = 32) (hscr : scr40.length = 40) (hcalc : calc16.length = 16) :
    (otk ++ scr40 ++ calc16).length = 88 ∧
    Eq ((otk ++ scr40 ++ calc16).At ws72) =
      (Eq (otk.At ws72) ⋆ Eq (scr40.At (ws72 + 32#64)) ⋆ Eq (calc16.At (ws72 + 72#64))) := by
  refine ⟨by simp [hotk, hscr, hcalc], ?_⟩
  rw [eq_append_At ws72 (otk ++ scr40) calc16 (le_pow64_of_le128 (by simp [hotk, hscr, hcalc])),
    eq_append_At ws72 otk scr40 (le_pow64_of_le128 (by simp [hotk, hscr])),
    List.length_append, hotk, hscr]

private theorem bssl_ws88_of_64_8_16 (ws72 : BitVec 64) (a64 b8 c16 : List UInt8)
    (ha : a64.length = 64) (hb : b8.length = 8) (hc : c16.length = 16) :
    (a64 ++ b8 ++ c16).length = 88 ∧
    Eq ((a64 ++ b8 ++ c16).At ws72) =
      (Eq (a64.At ws72) ⋆ Eq (b8.At (ws72 + 64#64)) ⋆ Eq (c16.At (ws72 + 72#64))) := by
  refine ⟨by simp [ha, hb, hc], ?_⟩
  rw [eq_append_At ws72 (a64 ++ b8) c16 (le_pow64_of_le128 (by simp [ha, hb, hc])),
    eq_append_At ws72 a64 b8 (le_pow64_of_le128 (by simp [ha, hb])),
    List.length_append, ha, hb]

/-! ## 2. BoringSSL-Fidelity Specifications & `chaChaPolyBsslEnv` -/

/-- Exact in-place (`out = inp`) specification for `chacha20_xor_core`. -/
@[expose] public def chacha20XorCoreInplaceSpec : Spec [i64, i64, i64, i64, i64, i32] [] :=
  fun (out, ks64, inp, len, kn44, ctr0, ()) m Q _ =>
    out = inp ∧
    ∃ (oldKs inBs keyBs nonceBs : List UInt8) (R : Mem 64 → Prop),
      oldKs.length = 64 ∧ keyBs.length = 32 ∧ nonceBs.length = 12 ∧
      inBs.length < 2 ^ 64 ∧ len = BitVec.ofNat 64 inBs.length ∧
      (Eq (inBs.At out) ⋆ Eq (oldKs.At ks64) ⋆
        Eq (keyBs.At kn44) ⋆ Eq (nonceBs.At (kn44 + 32)) ⋆ R) m ∧
      ∀ (ks' : List UInt8) m',
        ks'.length = 64 →
        (Eq ((chacha20_xor keyBs ctr0 nonceBs inBs).At out) ⋆
          Eq (ks'.At ks64) ⋆
          Eq (keyBs.At kn44) ⋆ Eq (nonceBs.At (kn44 + 32)) ⋆ R) m' →
        Q () m'

/-- Disjunctive specification for `chacha20_xor_core`: supports BOTH disjoint AND exact in-place. -/
@[expose] public def chacha20XorCoreBsslSpec : Spec [i64, i64, i64, i64, i64, i32] [] :=
  Spec.or chacha20XorCoreSpec chacha20XorCoreInplaceSpec

/-- Pure specification for `chacha_check_alias(in_p, in_len, out_p, out_len) -> rc`. -/
@[expose] public def chachaCheckAliasSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (in_p, in_len, out_p, out_len, ()) m Q _ =>
    Q (if chachaCheckAliasB in_p in_len out_p out_len then 1#64 else 0#64, ()) m

/-- Specification for `chacha_copy_bytes(dst, src, len)`. -/
@[expose] public def chachaCopyBytesSpec : Spec [i64, i64, i64] [] :=
  fun (dst, src, len, ()) m Q _ =>
    ∃ (oldDst srcBs : List UInt8) (R : Mem 64 → Prop),
      oldDst.length = srcBs.length ∧ srcBs.length < 2 ^ 64 ∧
      len = BitVec.ofNat 64 srcBs.length ∧
      (Eq (oldDst.At dst) ⋆ Eq (srcBs.At src) ⋆ R) m ∧
      ∀ m', (Eq (srcBs.At dst) ⋆ Eq (srcBs.At src) ⋆ R) m' → Q () m'

/-- Early-error argument predicate for BoringSSL ChaCha20-Poly1305 seal. -/
@[expose] public def chachaBsslSealBadArgs (nonceLen ptLen maxOutLen : Nat) : Prop :=
  nonceLen ≠ 12 ∨ aeadMaxPtLen < ptLen ∨ maxOutLen < ptLen + 16

/-- Early-error argument predicate for BoringSSL ChaCha20-Poly1305 open. -/
@[expose] public def chachaBsslOpenBadArgs (nonceLen ctTagLen maxOutLen : Nat) : Prop :=
  nonceLen ≠ 12 ∨ ctTagLen < 16 ∨ aeadMaxPtLen < ctTagLen - 16 ∨ maxOutLen < ctTagLen - 16

/-- 4-case BoringSSL-fidelity WP specification for `aead_chacha20_poly1305_bssl_seal`:
1. Partial overlap (`chachaCheckAliasB = false`) → returns `0`, memory unchanged.
2. Valid alias + bad args → zeroizes `out[0..maxOutLen)`, returns `0`.
3. Disjoint valid seal → writes `aeadSealCombined` + preserves tail, returns `1`.
4. Exact in-place (`out = pt`) valid seal → encrypts in-place + appends 16B tag, returns `1`. -/
@[expose] public def aeadChaChaBsslSealSpec_wp :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (out, cfg60, aad, aad_len, pt, pt_len, ()) m Q _ =>
    ∃ (key32 nonce12 : List UInt8) (nonceLen maxOutLen : Nat) (Rcfg : Mem 64 → Prop),
      let cfgBs := chachaBsslCfg key32 nonce12 nonceLen maxOutLen
      key32.length = 32 ∧ nonce12.length = 12 ∧
      nonceLen < 2 ^ 64 ∧ maxOutLen < 2 ^ 64 ∧
      (Eq (cfgBs.At cfg60) ⋆ Rcfg) m ∧
      ( -- Case 1: partial overlap -> fail-closed without touching memory
        (chachaCheckAliasB pt pt_len out (BitVec.ofNat 64 maxOutLen) = false ∧ Q (0#64, ()) m) ∨
        -- Case 2: valid alias + early error -> zeroize out[0..maxOutLen), return 0
        (chachaCheckAliasB pt pt_len out (BitVec.ofNat 64 maxOutLen) = true ∧
          chachaBsslSealBadArgs nonceLen pt_len.toNat maxOutLen ∧
          ∃ (oldOut : List UInt8) (R : Mem 64 → Prop),
            oldOut.length = maxOutLen ∧
            (Eq (oldOut.At out) ⋆ Eq (cfgBs.At cfg60) ⋆ R) m ∧
            ∀ m', (Eq ((List.replicate maxOutLen 0).At out) ⋆ Eq (cfgBs.At cfg60) ⋆ R) m' →
              Q (0#64, ()) m') ∨
        -- Case 3: disjoint valid seal
        (chachaCheckAliasB pt pt_len out (BitVec.ofNat 64 maxOutLen) = true ∧
          nonceLen = 12 ∧
          ∃ (oldOut aadBs ptBs : List UInt8) (R : Mem 64 → Prop),
            oldOut.length = maxOutLen ∧ ptBs.length + 16 ≤ maxOutLen ∧
            aadBs.length < 2 ^ 64 ∧ ptBs.length ≤ aeadMaxPtLen ∧
            aad_len = BitVec.ofNat 64 aadBs.length ∧ pt_len = BitVec.ofNat 64 ptBs.length ∧
            (Eq (oldOut.At out) ⋆ Eq (cfgBs.At cfg60) ⋆ Eq (aadBs.At aad) ⋆ Eq (ptBs.At pt) ⋆ R) m ∧
            ∀ m',
              let sealed := aeadSealCombined key32 nonce12 aadBs ptBs
              let outBs := sealed ++ oldOut.drop (ptBs.length + 16)
              (Eq (outBs.At out) ⋆ Eq (cfgBs.At cfg60) ⋆ Eq (aadBs.At aad) ⋆
                Eq (ptBs.At pt) ⋆ R) m' →
              Q (1#64, ()) m') ∨
        -- Case 4: exact in-place (out = pt) valid seal
        (out = pt ∧ nonceLen = 12 ∧
          ∃ (ptBs tailOut aadBs : List UInt8) (R : Mem 64 → Prop),
            ptBs.length + tailOut.length = maxOutLen ∧ 16 ≤ tailOut.length ∧
            aadBs.length < 2 ^ 64 ∧ ptBs.length ≤ aeadMaxPtLen ∧
            aad_len = BitVec.ofNat 64 aadBs.length ∧ pt_len = BitVec.ofNat 64 ptBs.length ∧
            (Eq ((ptBs ++ tailOut).At out) ⋆ Eq (cfgBs.At cfg60) ⋆ Eq (aadBs.At aad) ⋆ R) m ∧
            ∀ m',
              let sealed := aeadSealCombined key32 nonce12 aadBs ptBs
              let outBs := sealed ++ tailOut.drop 16
              (Eq (outBs.At out) ⋆ Eq (cfgBs.At cfg60) ⋆ Eq (aadBs.At aad) ⋆ R) m' →
              Q (1#64, ()) m') )

/-- 4-case BoringSSL-fidelity WP specification for `aead_chacha20_poly1305_bssl_open`:
1. Partial overlap (`chachaCheckAliasB = false`) → returns `0`, memory unchanged.
2. Valid alias + bad args → zeroizes `out[0..maxOutLen)`, returns `0`.
3. Disjoint valid open → returns `1` with plaintext in `out[0..ctLen)` iff tag matches,
   else `0` with `out[0..maxOutLen)` zeroized.
4. Exact in-place (`out = ct_tag`) valid open → verifies unclobbered tag against stack `calc_tag`,
   returns `1` with plaintext in `out[0..ctLen)` iff tag matches, else `0` with `out[0..maxOutLen)`
   zeroized. -/
@[expose] public def aeadChaChaBsslOpenSpec_wp :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (out, cfg60, aad, aad_len, ct_tag, ct_tag_len, ()) m Q _ =>
    ∃ (key32 nonce12 : List UInt8) (nonceLen maxOutLen : Nat) (Rcfg : Mem 64 → Prop),
      let cfgBs := chachaBsslCfg key32 nonce12 nonceLen maxOutLen
      key32.length = 32 ∧ nonce12.length = 12 ∧
      nonceLen < 2 ^ 64 ∧ maxOutLen < 2 ^ 64 ∧
      (Eq (cfgBs.At cfg60) ⋆ Rcfg) m ∧
      ( -- Case 1: partial overlap -> fail-closed without touching memory
        (chachaCheckAliasB ct_tag ct_tag_len out (BitVec.ofNat 64 maxOutLen) = false ∧
          Q (0#64, ()) m) ∨
        -- Case 2: valid alias + early error -> zeroize out[0..maxOutLen), return 0
        (chachaCheckAliasB ct_tag ct_tag_len out (BitVec.ofNat 64 maxOutLen) = true ∧
          chachaBsslOpenBadArgs nonceLen ct_tag_len.toNat maxOutLen ∧
          ∃ (oldOut : List UInt8) (R : Mem 64 → Prop),
            oldOut.length = maxOutLen ∧
            (Eq (oldOut.At out) ⋆ Eq (cfgBs.At cfg60) ⋆ R) m ∧
            ∀ m', (Eq ((List.replicate maxOutLen 0).At out) ⋆ Eq (cfgBs.At cfg60) ⋆ R) m' →
              Q (0#64, ()) m') ∨
        -- Case 3: disjoint valid open
        (chachaCheckAliasB ct_tag ct_tag_len out (BitVec.ofNat 64 maxOutLen) = true ∧
          nonceLen = 12 ∧
          ∃ (oldOut aadBs ctTagBs : List UInt8) (ctLen : Nat) (R : Mem 64 → Prop),
            ctTagBs.length = ctLen + 16 ∧ oldOut.length = maxOutLen ∧
            ctLen ≤ maxOutLen ∧ aadBs.length < 2 ^ 64 ∧ ctLen ≤ aeadMaxPtLen ∧
            aad_len = BitVec.ofNat 64 aadBs.length ∧
            ct_tag_len = BitVec.ofNat 64 (ctLen + 16) ∧
            (Eq (oldOut.At out) ⋆ Eq (cfgBs.At cfg60) ⋆ Eq (aadBs.At aad) ⋆
              Eq (ctTagBs.At ct_tag) ⋆ R) m ∧
            ∀ m',
              let opened := aead_chacha20_poly1305_open key32 nonce12 aadBs
                (ctTagBs.take ctLen) (ctTagBs.drop ctLen)
              let rc : BitVec 64 := if opened.isSome then 1#64 else 0#64
              let outBs := match opened with
                | some pt => pt ++ oldOut.drop ctLen
                | none => List.replicate maxOutLen 0
              (Eq (outBs.At out) ⋆ Eq (cfgBs.At cfg60) ⋆ Eq (aadBs.At aad) ⋆
                Eq (ctTagBs.At ct_tag) ⋆ R) m' → Q (rc, ()) m') ∨
        -- Case 4: exact in-place (out = ct_tag) valid open (P0 tag-clobber eliminated!)
        (out = ct_tag ∧ nonceLen = 12 ∧
          ∃ (ctTagBs extraOut aadBs : List UInt8) (ctLen : Nat) (R : Mem 64 → Prop),
            ctTagBs.length = ctLen + 16 ∧
            ctLen ≤ maxOutLen ∧ maxOutLen ≤ ctLen + 16 + extraOut.length ∧
            ctLen + 16 + extraOut.length ≤ 2 ^ 64 ∧
            aadBs.length < 2 ^ 64 ∧ ctLen ≤ aeadMaxPtLen ∧
            aad_len = BitVec.ofNat 64 aadBs.length ∧
            ct_tag_len = BitVec.ofNat 64 (ctLen + 16) ∧
            (Eq ((ctTagBs ++ extraOut).At out) ⋆ Eq (cfgBs.At cfg60) ⋆ Eq (aadBs.At aad) ⋆ R) m ∧
            ∀ m',
              let opened := aead_chacha20_poly1305_open key32 nonce12 aadBs
                (ctTagBs.take ctLen) (ctTagBs.drop ctLen)
              let rc : BitVec 64 := if opened.isSome then 1#64 else 0#64
              let fullAfter := match opened with
                | some pt => pt ++ ctTagBs.drop ctLen ++ extraOut
                | none => List.replicate maxOutLen 0 ++ (ctTagBs ++ extraOut).drop maxOutLen
              (Eq (fullAfter.At out) ⋆ Eq (cfgBs.At cfg60) ⋆ Eq (aadBs.At aad) ⋆ R) m' →
              Q (rc, ()) m') )

/-- WP specification for `aead_chacha20_poly1305_bssl_open_inplace_entry`. -/
@[expose] public def aeadChaChaInplaceOpenEntrySpec_wp :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (buf, cfg60, aad, aad_len, src_ct_tag, ct_tag_len, ()) m Q _ =>
    ∃ (oldBuf key32 nonce12 aadBs ctTagBs : List UInt8) (ctLen maxOutLen : Nat)
      (R : Mem 64 → Prop),
      let cfgBs := chachaBsslCfg key32 nonce12 12 maxOutLen
      key32.length = 32 ∧ nonce12.length = 12 ∧
      ctTagBs.length = ctLen + 16 ∧ oldBuf.length = ctLen + 16 ∧
      ctLen ≤ maxOutLen ∧ maxOutLen ≤ ctLen + 16 ∧
      aadBs.length < 2 ^ 64 ∧ ctLen ≤ aeadMaxPtLen ∧
      aad_len = BitVec.ofNat 64 aadBs.length ∧
      ct_tag_len = BitVec.ofNat 64 (ctLen + 16) ∧
      (Eq (oldBuf.At buf) ⋆ Eq (cfgBs.At cfg60) ⋆ Eq (aadBs.At aad) ⋆
        Eq (ctTagBs.At src_ct_tag) ⋆ R) m ∧
      ∀ m',
        let opened := aead_chacha20_poly1305_open key32 nonce12 aadBs
          (ctTagBs.take ctLen) (ctTagBs.drop ctLen)
        let rc : BitVec 64 := if opened.isSome then 1#64 else 0#64
        let bufAfter := match opened with
          | some pt => pt ++ ctTagBs.drop ctLen
          | none => List.replicate maxOutLen 0 ++ ctTagBs.drop maxOutLen
        (Eq (bufAfter.At buf) ⋆ Eq (cfgBs.At cfg60) ⋆ Eq (aadBs.At aad) ⋆
          Eq (ctTagBs.At src_ct_tag) ⋆ R) m' → Q (rc, ()) m'

/-- Complete 21-function BoringSSL-fidelity specification environment for `chaChaPolyBsslMod`. -/
@[expose] public def chaChaPolyBsslEnv : Env
  | "chacha20_xor_core", as, rs =>
      envEntry [i64, i64, i64, i64, i64, i32] [] chacha20XorCoreBsslSpec as rs
  | "chacha_check_alias", as, rs =>
      envEntry [i64, i64, i64, i64] [i64] chachaCheckAliasSpec as rs
  | "chacha_copy_bytes", as, rs =>
      envEntry [i64, i64, i64] [] chachaCopyBytesSpec as rs
  | "aead_chacha20_poly1305_bssl_seal", as, rs =>
      envEntry [i64, i64, i64, i64, i64, i64] [i64] aeadChaChaBsslSealSpec_wp as rs
  | "aead_chacha20_poly1305_bssl_open", as, rs =>
      envEntry [i64, i64, i64, i64, i64, i64] [i64] aeadChaChaBsslOpenSpec_wp as rs
  | "aead_chacha20_poly1305_bssl_open_inplace_entry", as, rs =>
      envEntry [i64, i64, i64, i64, i64, i64] [i64] aeadChaChaInplaceOpenEntrySpec_wp as rs
  | f, as, rs => chaChaPolyEnv f as rs

private theorem chaChaPolyEnv_le_bsslEnv :
    ∀ g as bs xs m P E, chaChaPolyEnv g as bs xs m P E → chaChaPolyBsslEnv g as bs xs m P E := by
  intro g as bs xs m P E h
  by_cases h1 : g = "chacha20_xor_core"
  · subst h1
    simp only [chaChaPolyEnv, chaChaPolyBsslEnv, envEntry] at h ⊢
    by_cases hty : as = [i64, i64, i64, i64, i64, i32] ∧ bs = []
    · rw [dite_eq_left hty] at h ⊢
      rcases hty with ⟨rfl, rfl⟩
      exact Or.inl h
    · rw [dite_eq_right hty] at h
      exact False.elim h
  · by_cases h2 : g = "chacha_check_alias"
    · subst h2; exact False.elim h
    · by_cases h3 : g = "chacha_copy_bytes"
      · subst h3; exact False.elim h
      · by_cases h4 : g = "aead_chacha20_poly1305_bssl_seal"
        · subst h4; exact False.elim h
        · by_cases h5 : g = "aead_chacha20_poly1305_bssl_open"
          · subst h5; exact False.elim h
          · by_cases h6 : g = "aead_chacha20_poly1305_bssl_open_inplace_entry"
            · subst h6; exact False.elim h
            · unfold chaChaPolyBsslEnv
              simpa [h1, h2, h3, h4, h5, h6] using h

/-! ## 3. In-Place (`out = inp`) & Disjunctive `chacha20_xor_core` WP Proofs -/

private def xcoreInplaceState (out ks64 kn44 : BitVec 64) (ctr0 : BitVec 32)
    (inBs keyBs nonceBs preOut ksCur : List UInt8) (R : Mem 64 → Prop)
    (rop rip rlen : BitVec 64) (rctr : BitVec 32) (m1 : Mem 64) : Prop :=
  let off := preOut.length; let remIn := inBs.drop off
  off ≤ inBs.length ∧ ksCur.length = 64 ∧
  rlen = BitVec.ofNat 64 remIn.length ∧
  rop = out + BitVec.ofNat 64 off ∧ rip = out + BitVec.ofNat 64 off ∧
  preOut ++ chacha20_xor keyBs rctr nonceBs remIn = chacha20_xor keyBs ctr0 nonceBs inBs ∧
  (Eq (preOut.At out) ⋆ Eq (remIn.At rop) ⋆ Eq (ksCur.At ks64) ⋆
    Eq (keyBs.At kn44) ⋆ Eq (nonceBs.At (kn44 + 32)) ⋆ R) m1

private theorem chacha20XorCore_inplace_tail_wp {Q : Post []} {X : XPost}
    {out ks64 kn44 rop rip rlen : BitVec 64} {ctr0 rctr : BitVec 32}
    {inBs keyBs nonceBs preOut ksCur : List UInt8}
    {R : Mem 64 → Prop} {m1 : Mem 64}
    (hkeyL : keyBs.length = 32) (hnonceL : nonceBs.length = 12) (hinLt : inBs.length < 2 ^ 64)
    (hremLt64 : (inBs.drop preOut.length).length < 64)
    (hstate : xcoreInplaceState out ks64 kn44 ctr0 inBs keyBs nonceBs preOut ksCur R
      rop rip rlen rctr m1)
    (hQ : ∀ (ks' : List UInt8) m', ks'.length = 64 →
      (Eq ((chacha20_xor keyBs ctr0 nonceBs inBs).At out) ⋆
        Eq (ks'.At ks64) ⋆
        Eq (keyBs.At kn44) ⋆ Eq (nonceBs.At (kn44 + 32)) ⋆ R) m' →
      Q () m') :
    wp chaChaPolyBsslEnv Q X (chacha20XorTailK rop rip rlen rctr ks64 kn44 (kn44 + 32)) m1 := by
  obtain ⟨hoffLe, hksCurL, hrlen, hrop, hrip, hstreamEq, hm1⟩ := hstate
  subst hrlen hrop hrip
  unfold chacha20XorTailK; wp_unfold
  let off := preOut.length; let remIn := inBs.drop off
  have hremInDef : inBs.drop preOut.length = remIn := rfl
  rw [hremInDef] at hremLt64 hstreamEq
  have hremInL : remIn.length = inBs.length - off := List.length_drop
  refine ⟨fun hhasRem => ?_, fun hnoRem => ?_⟩
  · have hremPos : 1 ≤ remIn.length := by
      rcases Nat.eq_zero_or_pos remIn.length with h0' | hp
      · exact False.elim (hhasRem (by rw [h0']; rfl))
      · exact hp
    step_call
    refine ⟨ksCur, keyBs, nonceBs,
      Eq (preOut.At out) ⋆ Eq (remIn.At (out + BitVec.ofNat 64 off)) ⋆ R,
      hksCurL, hkeyL, hnonceL, sep_ac hm1, fun m2 hm2 => ?_⟩
    let ksBlk := chacha20BlockBytes keyBs rctr nonceBs
    have hksBlkL : ksBlk.length = 64 := chacha20BlockBytes_length keyBs rctr nonceBs
    let xTail := xorBytes remIn ksBlk
    have hxTailL : xTail.length = remIn.length := xorBytes_length_left remIn ksBlk (by omega)
    refine wp_loop_break_group
      (fun () m3 => (Eq (xTail.At (out + BitVec.ofNat 64 off)) ⋆
        (Eq (ksBlk.At ks64) ⋆ Eq (keyBs.At kn44) ⋆ Eq (nonceBs.At (kn44 + 32)) ⋆
          Eq (preOut.At out) ⋆ R)) m3)
      (fun n (i, ()) mT => ∃ k : Nat, k < remIn.length ∧ n = remIn.length - 1 - k ∧
        i = BitVec.ofNat 64 k ∧
        (Eq ((xTail.take k ++ remIn.drop k).At (out + BitVec.ofNat 64 off)) ⋆
          (Eq (ksBlk.At ks64) ⋆ Eq (keyBs.At kn44) ⋆ Eq (nonceBs.At (kn44 + 32)) ⋆
            Eq (preOut.At out) ⋆ R)) mT)
      (fun _ () m3 hm3 => ?_)
      (fun B L n ⟨i, ⟨⟩⟩ mT hB hL ⟨k, hk, hn, hi, hmT⟩ => ?_)
      (fun B L _ hL => by
        wp_unfold; exact hL (remIn.length - 1) (0#64, ()) m2
          ⟨0, hremPos, by omega, rfl, by simpa using (sep_ac hm2)⟩)
    · wp_unfold
      have hxorEq : chacha20_xor keyBs rctr nonceBs remIn = xTail := by
        have hne : remIn ≠ [] := fun hn => by rw [hn] at hremPos; simp at hremPos
        rw [chacha20_xor_chunk keyBs rctr nonceBs remIn hne,
          List.take_of_length_le (by omega), List.drop_eq_nil_of_le (by omega),
          chacha20_xor_nil, List.append_nil]
      rw [hxorEq] at hstreamEq
      have hmerge : (Eq (preOut.At out) ⋆ Eq (xTail.At (out + BitVec.ofNat 64 off))) =
          Eq ((chacha20_xor keyBs ctr0 nonceBs inBs).At out) := by
        rw [← hstreamEq, eq_append_At out preOut xTail
          (by rw [hxTailL]; dsimp [remIn, off]; rw [List.length_drop]; omega)]
      have hm3' : ((Eq (preOut.At out) ⋆ Eq (xTail.At (out + BitVec.ofNat 64 off))) ⋆
          (Eq (ksBlk.At ks64) ⋆ Eq (keyBs.At kn44) ⋆ Eq (nonceBs.At (kn44 + 32)) ⋆ R)) m3 :=
        sep_ac hm3
      rw [hmerge] at hm3'
      exact hQ ksBlk m3 hksBlkL (sep_ac hm3')
    · subst hi; wp_unfold
      have hcurL : (xTail.take k ++ remIn.drop k).length = remIn.length := by
        rw [List.length_append, List.length_take_of_le (by omega), List.length_drop]; omega
      have hcurAt : (xTail.take k ++ remIn.drop k)[k]'(by omega) = remIn[k] := by
        have htk : (xTail.take k).length = k := List.length_take_of_le (by omega)
        have hle : (xTail.take k).length ≤ k := Nat.le_of_eq htk
        rw [List.getElem_append_right hle]
        simp only [htk, Nat.sub_self, List.getElem_drop, Nat.add_zero]
      have hlIn := loadu8_At (i := k) (by omega : k < (xTail.take k ++ remIn.drop k).length)
        (le_pow64_of_le64 (by rw [hcurL]; omega)) hmT
      rw [hcurAt] at hlIn
      have hmKs : (Eq (ksBlk.At ks64) ⋆
          (Eq ((xTail.take k ++ remIn.drop k).At (out + BitVec.ofNat 64 off)) ⋆
            Eq (keyBs.At kn44) ⋆ Eq (nonceBs.At (kn44 + 32)) ⋆
            Eq (preOut.At out) ⋆ R)) mT := sep_ac hmT
      have hlKs := loadu8_At (i := k) (by omega : k < ksBlk.length)
        (le_pow64_of_le64 (Nat.le_of_eq hksBlkL)) hmKs
      obtain ⟨okSt, hmT1⟩ := storeu8_At (i := k)
        (BitVec.ofNat 8 remIn[k].toNat ^^^ BitVec.ofNat 8 ksBlk[k].toNat)
        (by omega : k < (xTail.take k ++ remIn.drop k).length)
        (le_pow64_of_le64 (by rw [hcurL]; omega)) hmT
      refine ⟨BitVec.ofNat 8 remIn[k].toNat, hlIn,
        BitVec.ofNat 8 ksBlk[k].toNat, hlKs, okSt, ?_⟩
      have hxElem : UInt8.ofNat
          ((BitVec.ofNat 8 remIn[k].toNat ^^^ BitVec.ofNat 8 ksBlk[k].toNat).toNat) =
          xTail[k]'(by omega) := by
        rw [uint8_bv8_xor]
        exact (xorBytes_getElem remIn ksBlk k hk (by omega)).symm
      rw [hxElem, take_append_drop_set xTail remIn k (by omega) hxTailL] at hmT1
      have hr64 : remIn.length < 2 ^ 64 :=
        Nat.lt_of_lt_of_le hremLt64 (le_pow64_of_le64 (by decide))
      obtain ⟨hi1, hlt1, heq1⟩ := bv64_cultl_step1 hr64 hk
      refine ⟨fun hmore => ?_, fun hdone => ?_⟩
      · have hk1 : k + 1 < remIn.length := hlt1 hmore
        exact hi1 ▸ hL (remIn.length - 1 - (k + 1)) (BitVec.ofNat 64 (k + 1), ()) _ (by omega)
          ⟨k + 1, hk1, by omega, rfl, hmT1⟩
      · have hk1 := heq1 hdone
        rw [hk1, List.take_of_length_le (by omega), List.drop_eq_nil_of_le (by omega),
          List.append_nil] at hmT1
        exact hB () _ hmT1
  · have hrem0 : remIn.length = 0 := by
      have h0' : (BitVec.ofNat 64 remIn.length).toNat = 0 := by rw [hnoRem]; rfl
      have hr64 := Nat.lt_of_lt_of_le hremLt64 (le_pow64_of_le64 (by decide))
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr64] at h0'
    have hremInNil : remIn = [] := List.eq_nil_of_length_eq_zero hrem0
    rw [hremInNil, chacha20_xor_nil, List.append_nil] at hstreamEq
    rw [hremInDef, hremInNil, ← eq_nil_At _, hstreamEq] at hm1
    have hm1' : (emp ⋆ (Eq ((chacha20_xor keyBs ctr0 nonceBs inBs).At out) ⋆
        Eq (ksCur.At ks64) ⋆
        Eq (keyBs.At kn44) ⋆ Eq (nonceBs.At (kn44 + 32)) ⋆ R)) m1 := sep_ac hm1
    rw [emp_sep] at hm1'
    exact hQ ksCur m1 hksCurL hm1'

private theorem chacha20XorCore_inplace_block64_wp {Q : Post []} {X : XPost}
    {out ks64 kn44 cop cip clen : BitVec 64} {ctr0 cctr : BitVec 32}
    {inBs keyBs nonceBs preOut ksCur : List UInt8}
    {R : Mem 64 → Prop} {mB : Mem 64} {after : Expr Val Cont []}
    (hkeyL : keyBs.length = 32) (hnonceL : nonceBs.length = 12) (hinLt : inBs.length < 2 ^ 64)
    (hremGe64 : 64 ≤ (inBs.drop preOut.length).length)
    (hstate : xcoreInplaceState out ks64 kn44 ctr0 inBs keyBs nonceBs preOut ksCur R
      cop cip clen cctr mB)
    (hcont : ∀ (ksBlk x64 : List UInt8) (mW : Mem 64),
      x64.length = 64 →
      xcoreInplaceState out ks64 kn44 ctr0 inBs keyBs nonceBs (preOut ++ x64) ksBlk R
        (cop + 64) (cip + 64) (clen - 64) (cctr + 1#32) mW →
      wp chaChaPolyBsslEnv Q X after mW) :
    wp chaChaPolyBsslEnv Q X
      (chacha20XorBlock64K cop ks64 cip kn44 (kn44 + 32) cctr after) mB := by
  obtain ⟨hoffLe, hksCurL, hclen, hcop, hcip, hstreamEq, hmB⟩ := hstate
  subst hclen hcop hcip
  unfold chacha20XorBlock64K
  let off := preOut.length; let remIn := inBs.drop off
  have hremInDef : inBs.drop preOut.length = remIn := rfl
  rw [hremInDef] at hremGe64 hstreamEq
  have hremInL : remIn.length = inBs.length - off := List.length_drop
  step_call
  refine ⟨ksCur, keyBs, nonceBs,
    Eq (preOut.At out) ⋆ Eq (remIn.At (out + BitVec.ofNat 64 off)) ⋆ R,
    hksCurL, hkeyL, hnonceL, sep_ac hmB, fun mC hmC => ?_⟩
  let ksBlk := chacha20BlockBytes keyBs cctr nonceBs
  have hksBlkL : ksBlk.length = 64 := chacha20BlockBytes_length keyBs cctr nonceBs
  obtain ⟨hKsWL, hfKsW⟩ := bytesToWords64_spec 8 ksBlk (by omega)
  obtain ⟨hInWL, hfInW⟩ := bytesToWords64_spec 8 (remIn.take 64)
    (by rw [List.length_take_of_le hremGe64])
  let ksWs := bytesToWords64 8 ksBlk
  let inWs := bytesToWords64 8 (remIn.take 64)
  have hKsWL : ksWs.length = 8 := hKsWL
  have hInWL : inWs.length = 8 := hInWL
  have hAtKs : Eq (ksBlk.At ks64) = array64 ks64 ksWs := by
    rw [array64_eq_At ks64 ksWs (le_pow64_of_le64 (by simp [ksWs, hKsWL])), hfKsW]
  have hAtRemIn : Eq (remIn.At (out + BitVec.ofNat 64 off)) =
      (array64 (out + BitVec.ofNat 64 off) inWs ⋆
        Eq ((remIn.drop 64).At (out + BitVec.ofNat 64 off + 64))) := by
    conv => lhs; rw [← List.take_append_drop 64 remIn]
    have htk64 : (remIn.take 64).length = 64 := List.length_take_of_le hremGe64
    rw [eq_append_At (out + BitVec.ofNat 64 off) (remIn.take 64) (remIn.drop 64)
          (by rw [← List.length_append, List.take_append_drop]
              exact Nat.le_trans (by omega) (Nat.le_of_lt hinLt)),
        htk64, array64_eq_At (out + BitVec.ofNat 64 off) inWs
          (le_pow64_of_le64 (by simp [inWs, hInWL])), hfInW]; rfl
  let zWs := List.zipWith (· ^^^ ·) inWs ksWs
  have hzWL : zWs.length = 8 := by simp [zWs, hInWL, hKsWL]
  let FrameW := array64 ks64 ksWs ⋆
    Eq ((remIn.drop 64).At (out + BitVec.ofNat 64 off + 64)) ⋆ Eq (preOut.At out) ⋆
    Eq (keyBs.At kn44) ⋆ Eq (nonceBs.At (kn44 + 32)) ⋆ R
  have hmC0 : (array64 (out + BitVec.ofNat 64 off) inWs ⋆ FrameW) mC := by
    dsimp [FrameW]; rw [hAtKs, hAtRemIn] at hmC; exact sep_ac hmC
  refine wp_loop_break_group
    (fun () mW => (array64 (out + BitVec.ofNat 64 off) zWs ⋆ FrameW) mW)
    (fun nw (j, ()) mW => ∃ k : Nat, k < 8 ∧ nw = 7 - k ∧ j = BitVec.ofNat 64 (8 * k) ∧
      (array64 (out + BitVec.ofNat 64 off) (zWs.take k ++ inWs.drop k) ⋆ FrameW) mW)
    (fun _ () mW hmW => ?_)
    (fun BW LW nw ⟨j, ⟨⟩⟩ mW hBW hLW ⟨k, hk, hnw, hj, hmW⟩ => ?_)
    (fun BW LW _ hLW => by
      wp_unfold; exact hLW 7 (0#64, ()) mC ⟨0, by decide, rfl, rfl, by simpa using hmC0⟩)
  · wp_unfold
    have hAtZ : array64 (out + BitVec.ofNat 64 off) zWs =
        Eq ((xorBytes (remIn.take 64) ksBlk).At (out + BitVec.ofNat 64 off)) := by
      rw [array64_eq_At (out + BitVec.ofNat 64 off) zWs (le_pow64_of_le64 (by simp [hzWL]))]
      dsimp [zWs]; rw [flatMap_u64ToLE_zipWith_xor inWs ksWs (by omega), hfInW, hfKsW]
    let x64 := xorBytes (remIn.take 64) ksBlk
    have hx64L : x64.length = 64 := by
      dsimp [x64]
      rw [xorBytes_length_left _ _ (by rw [hksBlkL]; exact List.length_take_le 64 remIn),
        List.length_take_of_le hremGe64]
    let preOut1 := preOut ++ x64
    have hpreOut1L : preOut1.length = off + 64 := by simp [preOut1, off, hx64L]
    have hmergeOut : (Eq (preOut.At out) ⋆ Eq (x64.At (out + BitVec.ofNat 64 off))) =
        Eq (preOut1.At out) := by
      have hx64Bound : preOut.length + x64.length ≤ 2 ^ 64 := by
        rw [hx64L]; dsimp [remIn] at hremGe64; rw [List.length_drop] at hremGe64; omega
      dsimp [preOut1]
      rw [eq_append_At out preOut x64 hx64Bound]
    have hoff64Lt : off + 64 ≤ inBs.length := by omega
    have haddrOut :
        out + BitVec.ofNat 64 off + (64 : BitVec 64) = out + BitVec.ofNat 64 (off + 64) := by
      rw [BitVec.add_assoc, show (64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, bv64_add_ofNat_nat]
    have hclenSub : BitVec.ofNat 64 remIn.length - (64 : BitVec 64) =
        BitVec.ofNat 64 (inBs.drop (off + 64)).length := by
      rw [show remIn.length = (inBs.drop (off + 64)).length + 64 by
          rw [hremInL, List.length_drop]; omega,
        ← bv64_add_ofNat_nat, show BitVec.ofNat 64 64 = (64 : BitVec 64) from rfl,
        BitVec.add_sub_cancel]
    have hdrop64 : remIn.drop 64 = inBs.drop (off + 64) := by
      dsimp [remIn]; rw [List.drop_drop, Nat.add_comm]
    have hstreamNext :
        preOut1 ++ chacha20_xor keyBs (cctr + 1#32) nonceBs (inBs.drop (off + 64)) =
          chacha20_xor keyBs ctr0 nonceBs inBs := by
      have hne : remIn ≠ [] := fun hn => by rw [hn] at hremGe64; simp at hremGe64
      dsimp [preOut1, x64]
      rw [List.append_assoc, ← hdrop64,
        ← chacha20_xor_chunk keyBs cctr nonceBs remIn hne, hstreamEq]
    have hmNext :
        (Eq (preOut1.At out) ⋆ Eq ((inBs.drop (off + 64)).At (out + BitVec.ofNat 64 (off + 64))) ⋆
          Eq (ksBlk.At ks64) ⋆ Eq (keyBs.At kn44) ⋆ Eq (nonceBs.At (kn44 + 32)) ⋆ R) mW := by
      dsimp [FrameW] at hmW; rw [hAtZ] at hmW
      have hmW1 : ((Eq (preOut.At out) ⋆ Eq (x64.At (out + BitVec.ofNat 64 off))) ⋆
          (Eq ((remIn.drop 64).At (out + BitVec.ofNat 64 off + 64)) ⋆
            array64 ks64 ksWs ⋆ Eq (keyBs.At kn44) ⋆ Eq (nonceBs.At (kn44 + 32)) ⋆ R)) mW :=
        sep_ac hmW
      rw [hmergeOut, ← hAtKs, haddrOut, hdrop64] at hmW1
      exact sep_ac hmW1
    exact hcont ksBlk x64 mW hx64L ⟨by rw [hpreOut1L]; exact hoff64Lt, hksBlkL,
      by rw [hpreOut1L]; exact hclenSub, by rw [hpreOut1L]; exact haddrOut,
      by rw [hpreOut1L]; exact haddrOut, by rw [hpreOut1L]; exact hstreamNext,
      by rw [hpreOut1L, haddrOut]; exact hmNext⟩
  · subst hj; wp_unfold
    have hcurWL : (zWs.take k ++ inWs.drop k).length = 8 := by
      rw [List.length_append, List.length_take_of_le (by omega), List.length_drop, hInWL]; omega
    have hcurAtW : (zWs.take k ++ inWs.drop k)[k]'(by omega) = inWs[k]'(by omega) := by
      have htk : (zWs.take k).length = k := List.length_take_of_le (by omega)
      have hle : (zWs.take k).length ≤ k := Nat.le_of_eq htk
      rw [List.getElem_append_right hle]
      simp only [htk, Nat.sub_self, List.getElem_drop, Nat.add_zero]
    have hlInW := loadVal_array64 (i := k) (by omega : k < (zWs.take k ++ inWs.drop k).length) hmW
    rw [hcurAtW] at hlInW
    have hmKsW : (array64 ks64 ksWs ⋆
        (array64 (out + BitVec.ofNat 64 off) (zWs.take k ++ inWs.drop k) ⋆
          Eq ((remIn.drop 64).At (out + BitVec.ofNat 64 off + 64)) ⋆
          Eq (preOut.At out) ⋆ Eq (keyBs.At kn44) ⋆ Eq (nonceBs.At (kn44 + 32)) ⋆ R)) mW := by
      dsimp [FrameW] at hmW; exact sep_ac hmW
    have hlKsW := loadVal_array64 (i := k) (by omega : k < ksWs.length) hmKsW
    obtain ⟨okStW, hmW1⟩ := store_array64 (i := k)
      (inWs[k]'(by omega) ^^^ ksWs[k]'(by omega))
      (by omega : k < (zWs.take k ++ inWs.drop k).length) hmW
    refine ⟨inWs[k]'(by omega), hlInW, ksWs[k]'(by omega), hlKsW, okStW, ?_⟩
    have hsetW : (zWs.take k ++ inWs.drop k).set k (inWs[k]'(by omega) ^^^ ksWs[k]'(by omega)) =
        zWs.take (k + 1) ++ inWs.drop (k + 1) := by
      rw [show inWs[k]'(by omega) ^^^ ksWs[k]'(by omega) = zWs[k]'(by omega) by simp [zWs]]
      exact take_append_drop_set zWs inWs k (by omega) (by omega)
    rw [hsetW] at hmW1
    obtain ⟨hj1, hlt1, heq1⟩ := bv64_cultl_step (k := k) (step := 8) (n := 8)
      (by decide) (by decide) hk
    refine ⟨fun hmoreW => ?_, fun hdoneW => ?_⟩
    · have hk1 : k + 1 < 8 := hlt1 hmoreW
      exact hj1 ▸ hLW (7 - (k + 1)) (BitVec.ofNat 64 (8 * (k + 1)), ()) _ (by omega)
        ⟨k + 1, hk1, rfl, rfl, hmW1⟩
    · rw [heq1 hdoneW, List.take_of_length_le (by omega), List.drop_eq_nil_of_le (by omega),
        List.append_nil] at hmW1
      exact hBW () _ hmW1

/-- Exact in-place (`out = inp`) functional WP theorem for `chacha20_xor_core`. -/
public theorem chacha20XorCore_inplace_wp :
    ∀ args m Q X, chacha20XorCoreInplaceSpec args m Q X →
      Func.wp chaChaPolyBsslEnv chacha20XorCoreBody args m Q X := by
  rintro ⟨out, ks64, inp, len, kn44, ctr0, ⟨⟩⟩ m Q X
    ⟨rfl, oldKs, inBs, keyBs, nonceBs, R, hksL, hkeyL, hnonceL, hinLt, rfl, hm, hQ⟩
  dsimp only [Func.wp, chacha20XorCoreBody]; wp_unfold
  refine wp_join_group
    (fun (rop, rip, rlen, rctr, ()) m1 =>
      ∃ preOut ksCur, (inBs.drop preOut.length).length < 64 ∧
        xcoreInplaceState out ks64 kn44 ctr0 inBs keyBs nonceBs preOut ksCur R
          rop rip rlen rctr m1)
    (fun _ ⟨rop, rip, rlen, rctr, ⟨⟩⟩ m1 ⟨preOut, ksCur, hremLt64, hst⟩ => by
      wp_unfold; exact chacha20XorCore_inplace_tail_wp hkeyL hnonceL hinLt hremLt64 hst hQ)
    (fun JTail hTail => ?_)
  wp_unfold
  have hinitState : xcoreInplaceState out ks64 kn44 ctr0 inBs keyBs nonceBs [] oldKs R
      out out (BitVec.ofNat 64 inBs.length) ctr0 m := by
    refine ⟨Nat.zero_le _, hksL, rfl, by simp, by simp, by simp, ?_⟩
    rw [← eq_nil_At out]
    have hm'' : (emp ⋆ (Eq (inBs.At (out + 0)) ⋆ Eq (oldKs.At ks64) ⋆
        (Eq (keyBs.At kn44) ⋆ Eq (nonceBs.At (kn44 + 32)) ⋆ R))) m := by
      rw [emp_sep]; simpa using (sep_ac hm)
    simpa using (sep_ac hm'')
  refine ⟨fun hge64 => ?_, fun hlt64 => ?_⟩
  · have hinGe64 : 64 ≤ inBs.length := by
      simpa [BitVec.ule_iff_toNat_le, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hinLt] using hge64
    refine wp_loop_break_group
      (fun (nop, nip, nlen, nctr, ()) mB =>
        ∃ preOut ksCur, (inBs.drop preOut.length).length < 64 ∧
          xcoreInplaceState out ks64 kn44 ctr0 inBs keyBs nonceBs preOut ksCur R
            nop nip nlen nctr mB)
      (fun n (cop, cip, clen, cctr, ()) mB =>
        ∃ preOut ksCur, 64 ≤ (inBs.drop preOut.length).length ∧
          n = (inBs.drop preOut.length).length / 64 - 1 ∧
          xcoreInplaceState out ks64 kn44 ctr0 inBs keyBs nonceBs preOut ksCur R
            cop cip clen cctr mB)
      (fun _ ⟨nop, nip, nlen, nctr, ⟨⟩⟩ mB hpost => by
        wp_unfold; exact hTail (nop, nip, nlen, nctr, ()) mB hpost)
      (fun B L n ⟨cop, cip, clen, cctr, ⟨⟩⟩ mB hB hL
        ⟨preOut, ksCur, hremGe64, hn, hst⟩ => ?_)
      (fun B L _ hL => by
        wp_unfold
        exact hL (inBs.length / 64 - 1) (out, out, BitVec.ofNat 64 inBs.length, ctr0, ()) m
          ⟨[], oldKs, by simpa using hinGe64, by simp, hinitState⟩)
    refine chacha20XorCore_inplace_block64_wp hkeyL hnonceL hinLt hremGe64 hst
      fun ksBlk x64 mW hxL hst1 => ?_
    wp_unfold
    have hclenEq := hst1.2.2.1
    have hdLen : (inBs.drop (preOut ++ x64).length).length =
        (inBs.drop preOut.length).length - 64 := by
      rw [List.length_drop, List.length_drop, List.length_append, hxL]; omega
    have hdLt : (inBs.drop (preOut ++ x64).length).length < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (by rw [List.length_drop]; omega) hinLt
    refine ⟨fun hmoreB => ?_, fun hdoneB => ?_⟩
    · have hge64' : 64 ≤ (inBs.drop (preOut ++ x64).length).length := by
        rw [hclenEq, BitVec.ule_iff_toNat_le, show (64 : BitVec 64).toNat = 64 from rfl,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdLt] at hmoreB; omega
      have hdivLt : (inBs.drop (preOut ++ x64).length).length / 64 - 1 <
          (inBs.drop preOut.length).length / 64 - 1 := by
        rw [hdLen] at hge64' ⊢; omega
      exact hL ((inBs.drop (preOut ++ x64).length).length / 64 - 1) _ mW (by rw [hn]; exact hdivLt)
        ⟨preOut ++ x64, ksBlk, hge64', rfl, hst1⟩
    · have hlt64' : (inBs.drop (preOut ++ x64).length).length < 64 := by
        rw [hclenEq] at hdoneB
        have hnot : ¬ ((64 : BitVec 64).ule
            (BitVec.ofNat 64 (inBs.drop (preOut ++ x64).length).length) = true) :=
          Bool.eq_false_iff.mp hdoneB
        rw [BitVec.ule_iff_toNat_le, show (64 : BitVec 64).toNat = 64 from rfl,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdLt] at hnot; omega
      exact hB _ mW ⟨preOut ++ x64, ksBlk, hlt64', hst1⟩
  · have hinLt64 : inBs.length < 64 := by
      have hnot0 : ¬ ((64 : BitVec 64).ule (BitVec.ofNat 64 inBs.length) = true) :=
        Bool.eq_false_iff.mp hlt64
      have hnot : ¬ (64 ≤ inBs.length) := by
        simpa [BitVec.ule_iff_toNat_le, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hinLt] using hnot0
      omega
    exact hTail (out, out, BitVec.ofNat 64 inBs.length, ctr0, ()) m
      ⟨[], oldKs, by simpa using hinLt64, hinitState⟩

/-- Disjunctive (disjoint ∨ exact in-place) WP theorem for `chacha20_xor_core`. -/
public theorem chacha20XorCoreBssl_wp :
    ∀ args m Q X, chacha20XorCoreBsslSpec args m Q X →
      Func.wp chaChaPolyBsslEnv chacha20XorCoreBody args m Q X :=
  Spec.impl_or
    (fun args m Q X h =>
      Func.spec_env_mono chaChaPolyEnv_le_bsslEnv (chacha20XorCore_wp args m Q X h))
    chacha20XorCore_inplace_wp

/-! ## 4. Helper Function WP Proofs (`chacha_check_alias`, `chacha_copy_bytes`) -/

private theorem checkAlias_or_bool (b1 b2 b3 b4 b5 b6 : Bool) :
    ((((if b1 = true then (1#64 : BitVec 64) else 0#64) |||
       (if b2 = true then 1#64 else 0#64)) |||
      (if b3 = true then 1#64 else 0#64)) |||
     (if b4 = true then (if b5 = true then 1#64 else 0#64)
      else (if b6 = true then 1#64 else 0#64))) =
    if (if b1 || b2 || b3 then true else if b4 then b5 else b6) then 1#64 else 0#64 := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> decide

/-- Functional correctness of branchless `chacha_check_alias`. -/
public theorem chachaCheckAlias_wp (Γ : Env) :
    ∀ args m Q X, chachaCheckAliasSpec args m Q X →
      Func.wp Γ chachaCheckAliasBody args m Q X := by
  rintro ⟨in_p, in_len, out_p, out_len, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, chachaCheckAliasBody]
  wp_unfold
  dsimp only [chachaCheckAliasSpec] at hQ
  have h := checkAlias_or_bool (in_p == out_p) (in_len == 0#64) (out_len == 0#64)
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
  exact h' ▸ hQ

/-- Functional correctness of `chacha_copy_bytes`. -/
public theorem chachaCopyBytes_wp (Γ : Env) :
    ∀ args m Q X, chachaCopyBytesSpec args m Q X →
      Func.wp Γ chachaCopyBytesBody args m Q X := by
  rintro ⟨dst, src, len, ⟨⟩⟩ m Q X ⟨oldDst, srcBs, R, hlenEq, hlenLt, rfl, hm, hQ⟩
  dsimp only [Func.wp, chachaCopyBytesBody]; wp_unfold
  rcases Nat.eq_zero_or_pos srcBs.length with h0 | hpos
  · have hd : oldDst = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hs : srcBs = [] := List.eq_nil_of_length_eq_zero h0
    subst hd hs
    refine ⟨fun _ => hQ m hm, fun h => absurd rfl h⟩
  · have hne0 : BitVec.ofNat 64 srcBs.length ≠ 0#64 := fun heq => by
      have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlenLt,
        show (0#64 : BitVec 64).toNat = 0 from rfl] at this
      omega
    refine ⟨fun h => absurd h hne0, fun _ => ?_⟩
    refine wp_loop_break_group
      (fun () m' => (Eq (srcBs.At dst) ⋆ Eq (srcBs.At src) ⋆ R) m')
      (fun rem (i, ()) m' =>
        ∃ k : Nat, k < srcBs.length ∧ rem = srcBs.length - 1 - k ∧
          i = BitVec.ofNat 64 k ∧
          (Eq ((srcBs.take k ++ oldDst.drop k).At dst) ⋆ Eq (srcBs.At src) ⋆ R) m')
      (fun _ () m' hm' => by wp_unfold; exact hQ m' hm')
      (fun B L rem ⟨i, ⟨⟩⟩ m' hB hL ⟨k, hk, _, hi, hm'⟩ => ?_)
      (fun B L _ hL => by
        wp_unfold
        exact hL (srcBs.length - 1) (0#64, ()) m ⟨0, hpos, by omega, rfl, by simpa using hm⟩)
    subst hi; wp_unfold
    have hl := loadu8_At (i := k) hk (Nat.le_of_lt hlenLt)
      (sep_ac hm' : (Eq (srcBs.At src) ⋆ (Eq ((srcBs.take k ++ oldDst.drop k).At dst) ⋆ R)) m')
    have hcurL : (srcBs.take k ++ oldDst.drop k).length = srcBs.length := by
      rw [List.length_append, List.length_take_of_le (by omega), List.length_drop]; omega
    obtain ⟨okSt, hm1⟩ := storeu8_At (bs := srcBs.take k ++ oldDst.drop k) (i := k)
      (BitVec.ofNat 8 (srcBs[k]'hk).toNat) (by omega) (by omega)
      (sep_ac hm' : (Eq ((srcBs.take k ++ oldDst.drop k).At dst) ⋆ (Eq (srcBs.At src) ⋆ R)) m')
    have hu8 : UInt8.ofNat (BitVec.ofNat 8 (srcBs[k]'hk).toNat).toNat = srcBs[k]'hk := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (srcBs[k]'hk).toNat_lt, UInt8.ofNat_toNat]
    rw [hu8, take_append_drop_set srcBs oldDst k hk hlenEq.symm] at hm1
    refine ⟨BitVec.ofNat 8 (srcBs[k]'hk).toNat, hl, okSt, ?_⟩
    obtain ⟨hi1, hlt1, heq1⟩ := bv64_cultl_step1 hlenLt hk
    refine ⟨fun hmore => ?_, fun hdone => ?_⟩
    · have hk1 : k + 1 < srcBs.length := hlt1 hmore
      exact hi1 ▸ hL (srcBs.length - 1 - (k + 1)) (BitVec.ofNat 64 (k + 1), ()) _ (by omega)
        ⟨k + 1, hk1, by omega, rfl, sep_ac hm1⟩
    · rw [heq1 hdone, List.take_of_length_le (Nat.le_refl _),
        List.drop_eq_nil_of_le (by omega), List.append_nil] at hm1
      exact hB () _ (sep_ac hm1)

/-! ## 5. 4-Case BoringSSL AEAD WP Proofs (`seal`, `open`, `open_inplace_entry`) -/

private theorem aeadChaChaBsslSealWork_disjoint_wp {Q : Post [i64]} {X : XPost}
    {out cfg60 aad pt : BitVec 64} {key32 nonce12 oldOut aadBs ptBs : List UInt8}
    {maxOutLen : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hk : key32.length = 32) (hn : nonce12.length = 12) (hmo : maxOutLen < 2 ^ 64)
    (houtL : oldOut.length = maxOutLen) (hneed : ptBs.length + 16 ≤ maxOutLen)
    (haadLt : aadBs.length < 2 ^ 64) (hptMax : ptBs.length ≤ aeadMaxPtLen)
    (hm : (Eq (oldOut.At out) ⋆ Eq ((chachaBsslCfg key32 nonce12 12 maxOutLen).At cfg60) ⋆
      Eq (aadBs.At aad) ⋆ Eq (ptBs.At pt) ⋆ R) m)
    (hQ : ∀ m',
      let outBs := aeadSealCombined key32 nonce12 aadBs ptBs ++ oldOut.drop (ptBs.length + 16)
      (Eq (outBs.At out) ⋆ Eq ((chachaBsslCfg key32 nonce12 12 maxOutLen).At cfg60) ⋆
        Eq (aadBs.At aad) ⋆ Eq (ptBs.At pt) ⋆ R) m' →
      Q (1#64, ()) m') :
    wp chaChaPolyBsslEnv Q X
      (aeadChaChaBsslSealWorkK out cfg60 aad (BitVec.ofNat 64 aadBs.length) pt
        (BitVec.ofNat 64 ptBs.length)) m := by
  have hptLt : ptBs.length < 2 ^ 64 := by dsimp [aeadMaxPtLen] at hptMax; omega
  have hcfgSp := chachaBsslCfg_split cfg60 hk hn (nonceLen := 12) (by decide) hmo
  let outPt := oldOut.take ptBs.length
  let outTag := (oldOut.drop ptBs.length).take 16
  let outRem := oldOut.drop (ptBs.length + 16)
  have houtPtL : outPt.length = ptBs.length := List.length_take_of_le (by omega)
  have houtTagL : outTag.length = 16 :=
    List.length_take_of_le (by rw [List.length_drop]; omega)
  have hAtOldOut : Eq (oldOut.At out) =
      (Eq (outPt.At out) ⋆ Eq (outTag.At (out + BitVec.ofNat 64 ptBs.length)) ⋆
        Eq (outRem.At (out + BitVec.ofNat 64 ptBs.length + 16#64))) := by
    have hsp : oldOut = outPt ++ (outTag ++ outRem) := by
      dsimp [outPt, outTag, outRem]
      rw [show oldOut.drop (ptBs.length + 16) = (oldOut.drop ptBs.length).drop 16 by
            rw [List.drop_drop, Nat.add_comm],
          List.take_append_drop, List.take_append_drop]
    conv => lhs; rw [hsp]
    rw [eq_append_At out outPt (outTag ++ outRem)
          (by rw [← List.length_append, ← hsp]; omega),
        houtPtL,
        eq_append_At (out + BitVec.ofNat 64 ptBs.length) outTag outRem
          (by rw [houtTagL, List.length_drop]; omega),
        houtTagL]
    ac_rfl
  dsimp only [aeadChaChaBsslSealWorkK]
  refine ⟨⟨by decide, by decide, by decide⟩, fun ws72 bs _ hbs m_all hm_all done hdone => ?_⟩
  obtain ⟨ks0, ws8, calc0, pad8, hks0L, hws8L, hcalc0L, hpad8L, hAtStack⟩ := stack96_split ws72 hbs
  have hmAll := sep_eq_m_elim hm hm_all
  rw [hAtStack, hAtOldOut, hcfgSp] at hmAll
  wp_unfold
  step_call
  refine Or.inl ⟨outPt, ks0, ptBs, key32, nonce12,
    Eq (outTag.At (out + BitVec.ofNat 64 ptBs.length)) ⋆
      Eq (outRem.At (out + BitVec.ofNat 64 ptBs.length + 16#64)) ⋆
      array64 (cfg60 + 44#64) [BitVec.ofNat 64 12] ⋆
      array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
      Eq (aadBs.At aad) ⋆ Eq (ws8.At (ws72 + 64#64)) ⋆
      Eq (calc0.At (ws72 + 72#64)) ⋆ Eq (pad8.At (ws72 + 88#64)) ⋆ R,
    houtPtL, hks0L, hk, hn, hptLt, rfl, sep_ac hmAll, fun ks1 m1 hks1L hm1 => ?_⟩
  let ctBs := chacha20_xor key32 1#32 nonce12 ptBs
  have hctL : ctBs.length = ptBs.length := chacha20_xor_length _ _ _ _
  step_call
  refine ⟨ks1, key32, nonce12,
    Eq (ctBs.At out) ⋆ Eq (outTag.At (out + BitVec.ofNat 64 ptBs.length)) ⋆
      Eq (outRem.At (out + BitVec.ofNat 64 ptBs.length + 16#64)) ⋆
      array64 (cfg60 + 44#64) [BitVec.ofNat 64 12] ⋆
      array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
      Eq (aadBs.At aad) ⋆ Eq (ptBs.At pt) ⋆ Eq (ws8.At (ws72 + 64#64)) ⋆
      Eq (calc0.At (ws72 + 72#64)) ⋆ Eq (pad8.At (ws72 + 88#64)) ⋆ R,
    hks1L, hk, hn, sep_ac hm1, fun m2 hm2 => ?_⟩
  let otk := aeadPoly1305Key key32 nonce12
  let scr40 := (chacha20BlockBytes key32 0#32 nonce12).drop 32 ++ ws8
  obtain ⟨hotkL, hscr40L, hAtWs72⟩ := bssl_ws72_otk_eq ws72 key32 nonce12 ws8 hws8L
  step_call
  refine ⟨outTag, otk, scr40, aadBs, ctBs,
    Eq (outRem.At (out + BitVec.ofNat 64 ptBs.length + 16#64)) ⋆
      Eq (key32.At cfg60) ⋆ Eq (nonce12.At (cfg60 + 32)) ⋆
      array64 (cfg60 + 44#64) [BitVec.ofNat 64 12] ⋆
      array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
      Eq (ptBs.At pt) ⋆ Eq (calc0.At (ws72 + 72#64)) ⋆ Eq (pad8.At (ws72 + 88#64)) ⋆ R,
    houtTagL, hotkL, hscr40L, haadLt, by rw [hctL]; exact hptLt, rfl, by rw [hctL],
    by have hm2' : ((Eq ((chacha20BlockBytes key32 0#32 nonce12).At ws72) ⋆
           Eq (ws8.At (ws72 + 64#64))) ⋆
           (Eq (outTag.At (out + BitVec.ofNat 64 ptBs.length)) ⋆ Eq (aadBs.At aad) ⋆
            Eq (ctBs.At out) ⋆ Eq (outRem.At (out + BitVec.ofNat 64 ptBs.length + 16#64)) ⋆
            Eq (key32.At cfg60) ⋆ Eq (nonce12.At (cfg60 + 32)) ⋆
            array64 (cfg60 + 44#64) [BitVec.ofNat 64 12] ⋆
            array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
            Eq (ptBs.At pt) ⋆ Eq (calc0.At (ws72 + 72#64)) ⋆ Eq (pad8.At (ws72 + 88#64)) ⋆ R)) m2 :=
         sep_ac hm2
       rw [hAtWs72] at hm2'; exact sep_ac hm2',
    fun scr40' m3 hscr40'L hm3 => ?_⟩
  obtain ⟨hws88L, hAtWs88⟩ := bssl_ws88_of_otk_scr_calc ws72 otk scr40' calc0 hotkL hscr40'L hcalc0L
  let tagBs := poly1305_mac otk (aeadMacData aadBs ctBs)
  have htagL : tagBs.length = 16 := poly1305_mac_length _ _
  step_call
  refine ⟨otk ++ scr40' ++ calc0,
    Eq (ctBs.At out) ⋆ Eq (tagBs.At (out + BitVec.ofNat 64 ptBs.length)) ⋆
      Eq (outRem.At (out + BitVec.ofNat 64 ptBs.length + 16#64)) ⋆
      Eq ((chachaBsslCfg key32 nonce12 12 maxOutLen).At cfg60) ⋆
      Eq (aadBs.At aad) ⋆ Eq (ptBs.At pt) ⋆ Eq (pad8.At (ws72 + 88#64)) ⋆ R,
    le_pow64_of_le128 (by omega), by rw [hws88L]; rfl,
    by rw [hAtWs88, hcfgSp]; exact sep_ac hm3,
    fun m4 hm4 => ?_⟩
  wp_unfold
  rw [hws88L] at hm4
  have hAtOutFin :
      Eq ((aeadSealCombined key32 nonce12 aadBs ptBs ++ outRem).At out) =
        (Eq (ctBs.At out) ⋆ Eq (tagBs.At (out + BitVec.ofNat 64 ptBs.length)) ⋆
          Eq (outRem.At (out + BitVec.ofNat 64 ptBs.length + 16#64))) := by
    have hcomb : aeadSealCombined key32 nonce12 aadBs ptBs = ctBs ++ tagBs := rfl
    rw [hcomb, List.append_assoc,
      eq_append_At out ctBs (tagBs ++ outRem)
        (by rw [hctL, List.length_append, htagL, List.length_drop]; omega),
      hctL,
      eq_append_At (out + BitVec.ofNat 64 ptBs.length) tagBs outRem
        (by rw [htagL, List.length_drop]; omega),
      htagL]
    ac_rfl
  have hmReg := stack96_merge_to_region ws72 (List.length_replicate) hpad8L
    (sep_ac hm4 : (Eq ((List.replicate 88 0).At ws72) ⋆ Eq (pad8.At (ws72 + 88#64)) ⋆
      ((Eq (ctBs.At out) ⋆ Eq (tagBs.At (out + BitVec.ofNat 64 ptBs.length)) ⋆
        Eq (outRem.At (out + BitVec.ofNat 64 ptBs.length + 16#64))) ⋆
        Eq ((chachaBsslCfg key32 nonce12 12 maxOutLen).At cfg60) ⋆
        Eq (aadBs.At aad) ⋆ Eq (ptBs.At pt) ⋆ R)) m4)
  obtain ⟨m', hsep, hm'⟩ := sep_region_reclaim hmReg
  rw [← hAtOutFin] at hm'
  exact hdone (1#64, ()) m4 ⟨m', hsep, hQ m' (sep_ac hm')⟩

private theorem aeadChaChaBsslSealWork_inplace_wp {Q : Post [i64]} {X : XPost}
    {out cfg60 aad : BitVec 64} {key32 nonce12 ptBs tailOut aadBs : List UInt8}
    {maxOutLen : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hk : key32.length = 32) (hn : nonce12.length = 12) (hmo : maxOutLen < 2 ^ 64)
    (htot : ptBs.length + tailOut.length = maxOutLen) (htail16 : 16 ≤ tailOut.length)
    (haadLt : aadBs.length < 2 ^ 64) (hptMax : ptBs.length ≤ aeadMaxPtLen)
    (hm : (Eq ((ptBs ++ tailOut).At out) ⋆
      Eq ((chachaBsslCfg key32 nonce12 12 maxOutLen).At cfg60) ⋆
      Eq (aadBs.At aad) ⋆ R) m)
    (hQ : ∀ m',
      let outBs := aeadSealCombined key32 nonce12 aadBs ptBs ++ tailOut.drop 16
      (Eq (outBs.At out) ⋆ Eq ((chachaBsslCfg key32 nonce12 12 maxOutLen).At cfg60) ⋆
        Eq (aadBs.At aad) ⋆ R) m' →
      Q (1#64, ()) m') :
    wp chaChaPolyBsslEnv Q X
      (aeadChaChaBsslSealWorkK out cfg60 aad (BitVec.ofNat 64 aadBs.length) out
        (BitVec.ofNat 64 ptBs.length)) m := by
  have hptLt : ptBs.length < 2 ^ 64 := by dsimp [aeadMaxPtLen] at hptMax; omega
  have hcfgSp := chachaBsslCfg_split cfg60 hk hn (nonceLen := 12) (by decide) hmo
  let outTag := tailOut.take 16
  let outRem := tailOut.drop 16
  have houtTagL : outTag.length = 16 := List.length_take_of_le htail16
  have hAtInOut : Eq ((ptBs ++ tailOut).At out) =
      (Eq (ptBs.At out) ⋆ Eq (outTag.At (out + BitVec.ofNat 64 ptBs.length)) ⋆
        Eq (outRem.At (out + BitVec.ofNat 64 ptBs.length + 16#64))) := by
    rw [eq_append_At out ptBs tailOut (by omega),
      show tailOut = outTag ++ outRem from (List.take_append_drop 16 tailOut).symm,
      eq_append_At (out + BitVec.ofNat 64 ptBs.length) outTag outRem
        (by rw [houtTagL, List.length_drop]; omega),
      houtTagL]
    ac_rfl
  dsimp only [aeadChaChaBsslSealWorkK]
  refine ⟨⟨by decide, by decide, by decide⟩, fun ws72 bs _ hbs m_all hm_all done hdone => ?_⟩
  obtain ⟨ks0, ws8, calc0, pad8, hks0L, hws8L, hcalc0L, hpad8L, hAtStack⟩ := stack96_split ws72 hbs
  have hmAll := sep_eq_m_elim hm hm_all
  rw [hAtStack, hAtInOut, hcfgSp] at hmAll
  wp_unfold
  step_call
  refine Or.inr ⟨rfl, ks0, ptBs, key32, nonce12,
    Eq (outTag.At (out + BitVec.ofNat 64 ptBs.length)) ⋆
      Eq (outRem.At (out + BitVec.ofNat 64 ptBs.length + 16#64)) ⋆
      array64 (cfg60 + 44#64) [BitVec.ofNat 64 12] ⋆
      array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
      Eq (aadBs.At aad) ⋆ Eq (ws8.At (ws72 + 64#64)) ⋆
      Eq (calc0.At (ws72 + 72#64)) ⋆ Eq (pad8.At (ws72 + 88#64)) ⋆ R,
    hks0L, hk, hn, hptLt, rfl, sep_ac hmAll, fun ks1 m1 hks1L hm1 => ?_⟩
  let ctBs := chacha20_xor key32 1#32 nonce12 ptBs
  have hctL : ctBs.length = ptBs.length := chacha20_xor_length _ _ _ _
  step_call
  refine ⟨ks1, key32, nonce12,
    Eq (ctBs.At out) ⋆ Eq (outTag.At (out + BitVec.ofNat 64 ptBs.length)) ⋆
      Eq (outRem.At (out + BitVec.ofNat 64 ptBs.length + 16#64)) ⋆
      array64 (cfg60 + 44#64) [BitVec.ofNat 64 12] ⋆
      array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
      Eq (aadBs.At aad) ⋆ Eq (ws8.At (ws72 + 64#64)) ⋆
      Eq (calc0.At (ws72 + 72#64)) ⋆ Eq (pad8.At (ws72 + 88#64)) ⋆ R,
    hks1L, hk, hn, sep_ac hm1, fun m2 hm2 => ?_⟩
  let otk := aeadPoly1305Key key32 nonce12
  let scr40 := (chacha20BlockBytes key32 0#32 nonce12).drop 32 ++ ws8
  obtain ⟨hotkL, hscr40L, hAtWs72⟩ := bssl_ws72_otk_eq ws72 key32 nonce12 ws8 hws8L
  step_call
  refine ⟨outTag, otk, scr40, aadBs, ctBs,
    Eq (outRem.At (out + BitVec.ofNat 64 ptBs.length + 16#64)) ⋆
      Eq (key32.At cfg60) ⋆ Eq (nonce12.At (cfg60 + 32)) ⋆
      array64 (cfg60 + 44#64) [BitVec.ofNat 64 12] ⋆
      array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
      Eq (calc0.At (ws72 + 72#64)) ⋆ Eq (pad8.At (ws72 + 88#64)) ⋆ R,
    houtTagL, hotkL, hscr40L, haadLt, by rw [hctL]; exact hptLt, rfl, by rw [hctL],
    by have hm2' : ((Eq ((chacha20BlockBytes key32 0#32 nonce12).At ws72) ⋆
           Eq (ws8.At (ws72 + 64#64))) ⋆
           (Eq (outTag.At (out + BitVec.ofNat 64 ptBs.length)) ⋆ Eq (aadBs.At aad) ⋆
            Eq (ctBs.At out) ⋆ Eq (outRem.At (out + BitVec.ofNat 64 ptBs.length + 16#64)) ⋆
            Eq (key32.At cfg60) ⋆ Eq (nonce12.At (cfg60 + 32)) ⋆
            array64 (cfg60 + 44#64) [BitVec.ofNat 64 12] ⋆
            array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
            Eq (calc0.At (ws72 + 72#64)) ⋆ Eq (pad8.At (ws72 + 88#64)) ⋆ R)) m2 :=
         sep_ac hm2
       rw [hAtWs72] at hm2'; exact sep_ac hm2',
    fun scr40' m3 hscr40'L hm3 => ?_⟩
  obtain ⟨hws88L, hAtWs88⟩ := bssl_ws88_of_otk_scr_calc ws72 otk scr40' calc0 hotkL hscr40'L hcalc0L
  let tagBs := poly1305_mac otk (aeadMacData aadBs ctBs)
  have htagL : tagBs.length = 16 := poly1305_mac_length _ _
  step_call
  refine ⟨otk ++ scr40' ++ calc0,
    Eq (ctBs.At out) ⋆ Eq (tagBs.At (out + BitVec.ofNat 64 ptBs.length)) ⋆
      Eq (outRem.At (out + BitVec.ofNat 64 ptBs.length + 16#64)) ⋆
      Eq ((chachaBsslCfg key32 nonce12 12 maxOutLen).At cfg60) ⋆
      Eq (aadBs.At aad) ⋆ Eq (pad8.At (ws72 + 88#64)) ⋆ R,
    le_pow64_of_le128 (by omega), by rw [hws88L]; rfl,
    by rw [hAtWs88, hcfgSp]; exact sep_ac hm3,
    fun m4 hm4 => ?_⟩
  wp_unfold
  rw [hws88L] at hm4
  have hAtOutFin :
      Eq ((aeadSealCombined key32 nonce12 aadBs ptBs ++ outRem).At out) =
        (Eq (ctBs.At out) ⋆ Eq (tagBs.At (out + BitVec.ofNat 64 ptBs.length)) ⋆
          Eq (outRem.At (out + BitVec.ofNat 64 ptBs.length + 16#64))) := by
    have hcomb : aeadSealCombined key32 nonce12 aadBs ptBs = ctBs ++ tagBs := rfl
    rw [hcomb, List.append_assoc,
      eq_append_At out ctBs (tagBs ++ outRem)
        (by rw [hctL, List.length_append, htagL, List.length_drop]; omega),
      hctL,
      eq_append_At (out + BitVec.ofNat 64 ptBs.length) tagBs outRem
        (by rw [htagL, List.length_drop]; omega),
      htagL]
    ac_rfl
  have hmReg := stack96_merge_to_region ws72 (List.length_replicate) hpad8L
    (sep_ac hm4 : (Eq ((List.replicate 88 0).At ws72) ⋆ Eq (pad8.At (ws72 + 88#64)) ⋆
      ((Eq (ctBs.At out) ⋆ Eq (tagBs.At (out + BitVec.ofNat 64 ptBs.length)) ⋆
        Eq (outRem.At (out + BitVec.ofNat 64 ptBs.length + 16#64))) ⋆
        Eq ((chachaBsslCfg key32 nonce12 12 maxOutLen).At cfg60) ⋆
        Eq (aadBs.At aad) ⋆ R)) m4)
  obtain ⟨m', hsep, hm'⟩ := sep_region_reclaim hmReg
  rw [← hAtOutFin] at hm'
  exact hdone (1#64, ()) m4 ⟨m', hsep, hQ m' (sep_ac hm')⟩

/-- 4-case functional correctness of `aead_chacha20_poly1305_bssl_seal`. -/
public theorem aeadChaChaBsslSeal_wp :
    ∀ args m Q X, aeadChaChaBsslSealSpec_wp args m Q X →
      Func.wp chaChaPolyBsslEnv aeadChaChaBsslSealBody args m Q X := by
  rintro ⟨out, cfg60, aad, aad_len, pt, pt_len, ⟨⟩⟩ m Q X
    ⟨key32, nonce12, nonceLen, maxOutLen, Rcfg, hk, hn, hnl, hmo, hmCfg, hcases⟩
  have hcfgSp := chachaBsslCfg_split cfg60 hk hn hnl hmo
  have hmN : (array64 (cfg60 + 44#64) [BitVec.ofNat 64 nonceLen] ⋆
      (Eq (key32.At cfg60) ⋆ Eq (nonce12.At (cfg60 + 32)) ⋆
        array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆ Rcfg)) m := by
    rw [hcfgSp] at hmCfg; exact sep_ac hmCfg
  have hmM : (array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
      (Eq (key32.At cfg60) ⋆ Eq (nonce12.At (cfg60 + 32)) ⋆
        array64 (cfg60 + 44#64) [BitVec.ofNat 64 nonceLen] ⋆ Rcfg)) m := by
    rw [hcfgSp] at hmCfg; exact sep_ac hmCfg
  dsimp only [Func.wp, aeadChaChaBsslSealBody]; wp_unfold
  refine ⟨BitVec.ofNat 64 nonceLen, by simpa using loadVal_array64 (i := 0) (by simp) hmN,
    BitVec.ofNat 64 maxOutLen, by simpa using loadVal_array64 (i := 0) (by simp) hmM, ?_⟩
  step_call
  simp only [chaChaPolyBsslEnv, envEntry]
  rw [dite_eq_left ⟨trivial, trivial⟩]
  dsimp only [chachaCheckAliasSpec]
  wp_unfold
  rcases hcases with ⟨halias, hQ⟩ | ⟨halias, hbad, oldOut, R, houtL, hm, hQ⟩ |
    ⟨halias, rfl, oldOut, aadBs, ptBs, R, houtL, hneed, haadLt, hptMax, rfl, rfl, hm, hQ⟩ |
    ⟨rfl, rfl, ptBs, tailOut, aadBs, R, htot, htail16, haadLt, hptMax, rfl, rfl, hm, hQ⟩
  · -- Case 1: partial overlap
    rw [halias]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun _ => hQ, fun h => absurd rfl h⟩
  · -- Case 2: valid alias + bad args -> zeroize out[0..maxOutLen), return 0
    rw [halias]; simp only [↓reduceIte]
    refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    refine wp_join_group (fun () m' => m' = m)
      (fun _ () m' hm' => by
        subst hm'; wp_unfold; step_call
        refine ⟨oldOut, Eq ((chachaBsslCfg key32 nonce12 nonceLen maxOutLen).At cfg60) ⋆ R,
          by omega, by rw [houtL], sep_ac hm,
          fun m1 hm1 => by rw [houtL] at hm1; exact hQ m1 (sep_ac hm1)⟩)
      (fun JFail hFail => ?_)
    wp_unfold
    refine ⟨fun _ => hFail () m rfl, fun hnlOk => ?_⟩
    have hnl12 : nonceLen = 12 := by
      have h1 := congrArg BitVec.toNat hnlOk
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnl] using h1
    refine ⟨fun _ => hFail () m rfl, fun hptOk => ?_⟩
    have hptLe : pt_len.toNat ≤ aeadMaxPtLen := by
      rw [Bool.eq_false_iff, ne_eq, BitVec.ult_iff_toNat_lt] at hptOk
      have hmax : (274877906880 : BitVec 64).toNat = aeadMaxPtLen := rfl
      omega
    refine ⟨fun _ => hFail () m rfl, fun hmoOk => ?_⟩
    exfalso
    rw [Bool.eq_false_iff, ne_eq, BitVec.ult_iff_toNat_lt] at hmoOk
    have haddToNat : (pt_len + (16 : BitVec 64)).toNat = pt_len.toNat + 16 := by
      rw [BitVec.toNat_add, show (16 : BitVec 64).toNat = 16 from rfl,
        Nat.mod_eq_of_lt (by dsimp [aeadMaxPtLen] at hptLe; omega)]
    rw [haddToNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmo] at hmoOk
    rcases hbad with h1 | h2 | h3 <;> omega
  · -- Case 3: disjoint valid seal
    rw [halias]; simp only [↓reduceIte]
    refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    refine wp_join_group (fun () _ => False) (fun _ _ _ hf => False.elim hf) fun _ _ => ?_
    wp_unfold
    have hptLt : ptBs.length < 2 ^ 64 := by dsimp [aeadMaxPtLen] at hptMax; omega
    refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    refine ⟨fun hgt => ?_, fun _ => ?_⟩
    · exfalso
      rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hptLt,
        show (274877906880 : BitVec 64).toNat = aeadMaxPtLen from rfl] at hgt; omega
    refine ⟨fun hshort => ?_, fun _ => ?_⟩
    · exfalso
      rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        show (16 : BitVec 64).toNat = 16 from rfl, Nat.mod_eq_of_lt hptLt,
        Nat.mod_eq_of_lt hmo, Nat.mod_eq_of_lt (by omega : ptBs.length + 16 < 2 ^ 64)] at hshort
      omega
    exact aeadChaChaBsslSealWork_disjoint_wp hk hn hmo houtL hneed haadLt hptMax hm hQ
  · -- Case 4: exact in-place (out = pt) valid seal
    rw [chachaCheckAliasB_same]; simp only [↓reduceIte]
    refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    refine wp_join_group (fun () _ => False) (fun _ _ _ hf => False.elim hf) fun _ _ => ?_
    wp_unfold
    have hptLt : ptBs.length < 2 ^ 64 := by dsimp [aeadMaxPtLen] at hptMax; omega
    refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    refine ⟨fun hgt => ?_, fun _ => ?_⟩
    · exfalso
      rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hptLt,
        show (274877906880 : BitVec 64).toNat = aeadMaxPtLen from rfl] at hgt; omega
    refine ⟨fun hshort => ?_, fun _ => ?_⟩
    · exfalso
      rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        show (16 : BitVec 64).toNat = 16 from rfl, Nat.mod_eq_of_lt hptLt,
        Nat.mod_eq_of_lt hmo, Nat.mod_eq_of_lt (by omega : ptBs.length + 16 < 2 ^ 64)] at hshort
      omega
    exact aeadChaChaBsslSealWork_inplace_wp hk hn hmo htot htail16 haadLt hptMax hm hQ

private theorem aeadChaChaBsslOpenWork_disjoint_wp {Q : Post [i64]} {X : XPost}
    {out cfg60 aad ct_tag : BitVec 64} {key32 nonce12 oldOut aadBs ctTagBs : List UInt8}
    {ctLen maxOutLen : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hk : key32.length = 32) (hn : nonce12.length = 12) (hmo : maxOutLen < 2 ^ 64)
    (hctTagL : ctTagBs.length = ctLen + 16) (houtL : oldOut.length = maxOutLen)
    (hctLeMax : ctLen ≤ maxOutLen) (haadLt : aadBs.length < 2 ^ 64)
    (hctMax : ctLen ≤ aeadMaxPtLen)
    (hm : (Eq (oldOut.At out) ⋆ Eq ((chachaBsslCfg key32 nonce12 12 maxOutLen).At cfg60) ⋆
      Eq (aadBs.At aad) ⋆ Eq (ctTagBs.At ct_tag) ⋆ R) m)
    (hQ : ∀ m',
      let opened := aead_chacha20_poly1305_open key32 nonce12 aadBs
        (ctTagBs.take ctLen) (ctTagBs.drop ctLen)
      let rc : BitVec 64 := if opened.isSome then 1#64 else 0#64
      let outBs := match opened with
        | some pt => pt ++ oldOut.drop ctLen
        | none => List.replicate maxOutLen 0
      (Eq (outBs.At out) ⋆ Eq ((chachaBsslCfg key32 nonce12 12 maxOutLen).At cfg60) ⋆
        Eq (aadBs.At aad) ⋆ Eq (ctTagBs.At ct_tag) ⋆ R) m' → Q (rc, ()) m') :
    wp chaChaPolyBsslEnv Q X
      (aeadChaChaBsslOpenWorkK out cfg60 (BitVec.ofNat 64 maxOutLen) aad
        (BitVec.ofNat 64 aadBs.length) ct_tag (BitVec.ofNat 64 ctLen)) m := by
  have hctLt : ctLen < 2 ^ 64 := by dsimp [aeadMaxPtLen] at hctMax; omega
  have hctTagLt : ctTagBs.length < 2 ^ 64 := by dsimp [aeadMaxPtLen] at hctMax; omega
  have hcfgSp := chachaBsslCfg_split cfg60 hk hn (nonceLen := 12) (by decide) hmo
  let ctBs := ctTagBs.take ctLen
  let tagIn := ctTagBs.drop ctLen
  have hctBsL : ctBs.length = ctLen := List.length_take_of_le (by omega)
  have htagInL : tagIn.length = 16 := by simp [tagIn, hctTagL]
  have hAtCtTag : Eq (ctTagBs.At ct_tag) =
      (Eq (ctBs.At ct_tag) ⋆ Eq (tagIn.At (ct_tag + BitVec.ofNat 64 ctLen))) := by
    conv => lhs; rw [← List.take_append_drop ctLen ctTagBs]
    rw [eq_append_At ct_tag ctBs tagIn (by rw [hctBsL, htagInL]; omega), hctBsL]
  let outCt := oldOut.take ctLen
  let outRem := oldOut.drop ctLen
  have houtCtL : outCt.length = ctLen := List.length_take_of_le (by omega)
  have hAtOldOut : Eq (oldOut.At out) =
      (Eq (outCt.At out) ⋆ Eq (outRem.At (out + BitVec.ofNat 64 ctLen))) := by
    conv => lhs; rw [← List.take_append_drop ctLen oldOut]
    rw [eq_append_At out outCt outRem (by rw [houtCtL, List.length_drop]; omega), houtCtL]
  dsimp only [aeadChaChaBsslOpenWorkK]
  refine ⟨⟨by decide, by decide, by decide⟩, fun ws72 bs _ hbs m_all hm_all done hdone => ?_⟩
  obtain ⟨ks0, ws8, calc0, pad8, hks0L, hws8L, hcalc0L, hpad8L, hAtStack⟩ := stack96_split ws72 hbs
  have hmAll := sep_eq_m_elim hm hm_all
  rw [hAtStack, hAtOldOut, hAtCtTag, hcfgSp] at hmAll
  wp_unfold
  step_call
  refine ⟨ks0, key32, nonce12,
    Eq (outCt.At out) ⋆ Eq (outRem.At (out + BitVec.ofNat 64 ctLen)) ⋆
      array64 (cfg60 + 44#64) [BitVec.ofNat 64 12] ⋆
      array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
      Eq (aadBs.At aad) ⋆ Eq (ctBs.At ct_tag) ⋆ Eq (tagIn.At (ct_tag + BitVec.ofNat 64 ctLen)) ⋆
      Eq (ws8.At (ws72 + 64#64)) ⋆ Eq (calc0.At (ws72 + 72#64)) ⋆
      Eq (pad8.At (ws72 + 88#64)) ⋆ R,
    hks0L, hk, hn, sep_ac hmAll, fun m1 hm1 => ?_⟩
  let otk := aeadPoly1305Key key32 nonce12
  let scr40 := (chacha20BlockBytes key32 0#32 nonce12).drop 32 ++ ws8
  obtain ⟨hotkL, hscr40L, hAtWs72⟩ := bssl_ws72_otk_eq ws72 key32 nonce12 ws8 hws8L
  step_call
  refine ⟨calc0, otk, scr40, aadBs, ctBs,
    Eq (outCt.At out) ⋆ Eq (outRem.At (out + BitVec.ofNat 64 ctLen)) ⋆
      Eq (key32.At cfg60) ⋆ Eq (nonce12.At (cfg60 + 32)) ⋆
      array64 (cfg60 + 44#64) [BitVec.ofNat 64 12] ⋆
      array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
      Eq (tagIn.At (ct_tag + BitVec.ofNat 64 ctLen)) ⋆ Eq (pad8.At (ws72 + 88#64)) ⋆ R,
    hcalc0L, hotkL, hscr40L, haadLt, by rw [hctBsL]; exact hctLt, rfl, by rw [hctBsL],
    by have hm1' : ((Eq ((chacha20BlockBytes key32 0#32 nonce12).At ws72) ⋆
           Eq (ws8.At (ws72 + 64#64))) ⋆
           (Eq (calc0.At (ws72 + 72#64)) ⋆ Eq (aadBs.At aad) ⋆ Eq (ctBs.At ct_tag) ⋆
            Eq (outCt.At out) ⋆ Eq (outRem.At (out + BitVec.ofNat 64 ctLen)) ⋆
            Eq (key32.At cfg60) ⋆ Eq (nonce12.At (cfg60 + 32)) ⋆
            array64 (cfg60 + 44#64) [BitVec.ofNat 64 12] ⋆
            array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
            Eq (tagIn.At (ct_tag + BitVec.ofNat 64 ctLen)) ⋆ Eq (pad8.At (ws72 + 88#64)) ⋆ R)) m1 :=
         sep_ac hm1
       rw [hAtWs72] at hm1'; exact sep_ac hm1',
    fun scr40' m2 hscr40'L hm2 => ?_⟩
  let expTag := poly1305_mac otk (aeadMacData aadBs ctBs)
  have hexpTagL : expTag.length = 16 := poly1305_mac_length _ _
  step_call
  refine ⟨tagIn, expTag,
    Eq (outCt.At out) ⋆ Eq (outRem.At (out + BitVec.ofNat 64 ctLen)) ⋆
      Eq (otk.At ws72) ⋆ Eq (scr40'.At (ws72 + 32#64)) ⋆
      Eq (aadBs.At aad) ⋆ Eq (ctBs.At ct_tag) ⋆
      Eq (key32.At cfg60) ⋆ Eq (nonce12.At (cfg60 + 32)) ⋆
      array64 (cfg60 + 44#64) [BitVec.ofNat 64 12] ⋆
      array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
      Eq (pad8.At (ws72 + 88#64)) ⋆ R,
    htagInL, hexpTagL, sep_ac hm2, fun m3 hm3 => ?_⟩
  obtain ⟨hks1L, htail8L, hAtKs1⟩ := bssl_ws72_to_64_8 ws72 otk scr40' hotkL hscr40'L
  step_call
  refine Or.inl ⟨outCt, otk ++ scr40'.take 32, ctBs, key32, nonce12,
    Eq (outRem.At (out + BitVec.ofNat 64 ctLen)) ⋆ Eq ((scr40'.drop 32).At (ws72 + 64#64)) ⋆
      Eq (expTag.At (ws72 + 72#64)) ⋆ Eq (tagIn.At (ct_tag + BitVec.ofNat 64 ctLen)) ⋆
      array64 (cfg60 + 44#64) [BitVec.ofNat 64 12] ⋆
      array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
      Eq (aadBs.At aad) ⋆ Eq (pad8.At (ws72 + 88#64)) ⋆ R,
    houtCtL.trans hctBsL.symm, hks1L, hk, hn, by rw [hctBsL]; exact hctLt, by rw [hctBsL],
    by have hm3' : ((Eq (otk.At ws72) ⋆ Eq (scr40'.At (ws72 + 32#64))) ⋆
           (Eq (outCt.At out) ⋆ Eq (ctBs.At ct_tag) ⋆ Eq (key32.At cfg60) ⋆
            Eq (nonce12.At (cfg60 + 32)) ⋆ Eq (outRem.At (out + BitVec.ofNat 64 ctLen)) ⋆
            Eq (expTag.At (ws72 + 72#64)) ⋆ Eq (tagIn.At (ct_tag + BitVec.ofNat 64 ctLen)) ⋆
            array64 (cfg60 + 44#64) [BitVec.ofNat 64 12] ⋆
            array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
            Eq (aadBs.At aad) ⋆ Eq (pad8.At (ws72 + 88#64)) ⋆ R)) m3 := sep_ac hm3
       rw [hAtKs1] at hm3'; exact sep_ac hm3',
    fun ks2 m4 hks2L hm4 => ?_⟩
  wp_unfold
  let ptRaw := chacha20_xor key32 1#32 nonce12 ctBs
  have hptRawL : ptRaw.length = ctLen := (chacha20_xor_length _ _ _ _).trans hctBsL
  let okBool := ctEq16 tagIn expTag
  have hkeepEq : (((if okBool then 1#64 else 0#64) : Val i64) == (1 : Val i64)) = okBool := by
    cases okBool <;> decide
  have hcurOutL : (ptRaw ++ outRem).length = maxOutLen := by
    rw [List.length_append, hptRawL, List.length_drop, houtL]; omega
  have hAtCurOut : Eq ((ptRaw ++ outRem).At out) =
      (Eq (ptRaw.At out) ⋆ Eq (outRem.At (out + BitVec.ofNat 64 ctLen))) := by
    rw [eq_append_At out ptRaw outRem (by rw [hptRawL, List.length_drop, houtL]; omega), hptRawL]
  step_call
  refine ⟨ptRaw ++ outRem,
    Eq (ks2.At ws72) ⋆ Eq ((scr40'.drop 32).At (ws72 + 64#64)) ⋆
      Eq (expTag.At (ws72 + 72#64)) ⋆
      Eq ((chachaBsslCfg key32 nonce12 12 maxOutLen).At cfg60) ⋆
      Eq (aadBs.At aad) ⋆ Eq (ctTagBs.At ct_tag) ⋆ Eq (pad8.At (ws72 + 88#64)) ⋆ R,
    by omega, by rw [hcurOutL],
    by rw [hAtCurOut, hcfgSp, hAtCtTag]; dsimp only [ptRaw]; exact sep_ac hm4,
    fun m5 hm5 => ?_⟩
  rw [hkeepEq, hcurOutL] at hm5
  obtain ⟨hws88L, hAtWs88⟩ := bssl_ws88_of_64_8_16 ws72 ks2 (scr40'.drop 32) expTag
    hks2L htail8L hexpTagL
  step_call
  refine ⟨ks2 ++ scr40'.drop 32 ++ expTag,
    Eq ((if okBool then ptRaw ++ outRem else List.replicate maxOutLen 0).At out) ⋆
      Eq ((chachaBsslCfg key32 nonce12 12 maxOutLen).At cfg60) ⋆
      Eq (aadBs.At aad) ⋆ Eq (ctTagBs.At ct_tag) ⋆ Eq (pad8.At (ws72 + 88#64)) ⋆ R,
    le_pow64_of_le128 (by omega), by rw [hws88L]; rfl,
    by rw [hAtWs88]; exact sep_ac hm5,
    fun m6 hm6 => ?_⟩
  wp_unfold
  rw [hws88L] at hm6
  have hmReg := stack96_merge_to_region ws72 List.length_replicate hpad8L
    (sep_ac hm6 : (Eq ((List.replicate 88 0).At ws72) ⋆ Eq (pad8.At (ws72 + 88#64)) ⋆
      (Eq ((if okBool then ptRaw ++ outRem else List.replicate maxOutLen 0).At out) ⋆
        Eq ((chachaBsslCfg key32 nonce12 12 maxOutLen).At cfg60) ⋆
        Eq (aadBs.At aad) ⋆ Eq (ctTagBs.At ct_tag) ⋆ R)) m6)
  obtain ⟨m', hsep, hm'⟩ := sep_region_reclaim hmReg
  have hopened : aead_chacha20_poly1305_open key32 nonce12 aadBs ctBs tagIn =
      if okBool then some ptRaw else none := by
    dsimp only [aead_chacha20_poly1305_open, okBool, ptRaw, expTag, otk]
    rw [hctBsL, decide_eq_true hctMax]; rfl
  have hQ' := hQ m'
  dsimp only at hQ'
  rw [hopened] at hQ'
  change done (if okBool then 1#64 else 0#64, ()) m6
  cases hok : okBool
  · rw [hok] at hQ' hm'; simp only [Bool.false_eq_true, ↓reduceIte] at hQ' hm' ⊢
    exact hdone (0#64, ()) m6 ⟨m', hsep, hQ' hm'⟩
  · rw [hok] at hQ' hm'; simp only [↓reduceIte] at hQ' hm' ⊢
    exact hdone (1#64, ()) m6 ⟨m', hsep, hQ' hm'⟩

private theorem aeadChaChaBsslOpenWork_inplace_wp {Q : Post [i64]} {X : XPost}
    {out cfg60 aad : BitVec 64} {key32 nonce12 ctTagBs extraOut aadBs : List UInt8}
    {ctLen maxOutLen : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hk : key32.length = 32) (hn : nonce12.length = 12) (hmo : maxOutLen < 2 ^ 64)
    (hctTagL : ctTagBs.length = ctLen + 16)
    (hctLeMax : ctLen ≤ maxOutLen) (hmaxLeTot : maxOutLen ≤ ctLen + 16 + extraOut.length)
    (htotLe64 : ctLen + 16 + extraOut.length ≤ 2 ^ 64)
    (haadLt : aadBs.length < 2 ^ 64) (hctMax : ctLen ≤ aeadMaxPtLen)
    (hm : (Eq ((ctTagBs ++ extraOut).At out) ⋆
      Eq ((chachaBsslCfg key32 nonce12 12 maxOutLen).At cfg60) ⋆ Eq (aadBs.At aad) ⋆ R) m)
    (hQ : ∀ m',
      let opened := aead_chacha20_poly1305_open key32 nonce12 aadBs
        (ctTagBs.take ctLen) (ctTagBs.drop ctLen)
      let rc : BitVec 64 := if opened.isSome then 1#64 else 0#64
      let fullAfter := match opened with
        | some pt => pt ++ ctTagBs.drop ctLen ++ extraOut
        | none => List.replicate maxOutLen 0 ++ (ctTagBs ++ extraOut).drop maxOutLen
      (Eq (fullAfter.At out) ⋆ Eq ((chachaBsslCfg key32 nonce12 12 maxOutLen).At cfg60) ⋆
        Eq (aadBs.At aad) ⋆ R) m' → Q (rc, ()) m') :
    wp chaChaPolyBsslEnv Q X
      (aeadChaChaBsslOpenWorkK out cfg60 (BitVec.ofNat 64 maxOutLen) aad
        (BitVec.ofNat 64 aadBs.length) out (BitVec.ofNat 64 ctLen)) m := by
  have hctLt : ctLen < 2 ^ 64 := by dsimp [aeadMaxPtLen] at hctMax; omega
  have hcfgSp := chachaBsslCfg_split cfg60 hk hn (nonceLen := 12) (by decide) hmo
  let ctBs := ctTagBs.take ctLen
  let tagIn := ctTagBs.drop ctLen
  have hctBsL : ctBs.length = ctLen := List.length_take_of_le (by omega)
  have htagInL : tagIn.length = 16 := by simp [tagIn, hctTagL]
  have hAtBuf : Eq ((ctTagBs ++ extraOut).At out) =
      (Eq (ctBs.At out) ⋆ Eq (tagIn.At (out + BitVec.ofNat 64 ctLen)) ⋆
        Eq (extraOut.At (out + BitVec.ofNat 64 ctLen + 16#64))) := by
    rw [show ctTagBs = ctBs ++ tagIn from (List.take_append_drop ctLen ctTagBs).symm,
      List.append_assoc,
      eq_append_At out ctBs (tagIn ++ extraOut)
        (by rw [hctBsL, List.length_append, htagInL]; omega),
      hctBsL,
      eq_append_At (out + BitVec.ofNat 64 ctLen) tagIn extraOut (by rw [htagInL]; omega),
      htagInL]
    ac_rfl
  dsimp only [aeadChaChaBsslOpenWorkK]
  refine ⟨⟨by decide, by decide, by decide⟩, fun ws72 bs _ hbs m_all hm_all done hdone => ?_⟩
  obtain ⟨ks0, ws8, calc0, pad8, hks0L, hws8L, hcalc0L, hpad8L, hAtStack⟩ := stack96_split ws72 hbs
  have hmAll := sep_eq_m_elim hm hm_all
  rw [hAtStack, hAtBuf, hcfgSp] at hmAll
  wp_unfold
  step_call
  refine ⟨ks0, key32, nonce12,
    Eq (ctBs.At out) ⋆ Eq (tagIn.At (out + BitVec.ofNat 64 ctLen)) ⋆
      Eq (extraOut.At (out + BitVec.ofNat 64 ctLen + 16#64)) ⋆
      array64 (cfg60 + 44#64) [BitVec.ofNat 64 12] ⋆
      array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
      Eq (aadBs.At aad) ⋆ Eq (ws8.At (ws72 + 64#64)) ⋆
      Eq (calc0.At (ws72 + 72#64)) ⋆ Eq (pad8.At (ws72 + 88#64)) ⋆ R,
    hks0L, hk, hn, sep_ac hmAll, fun m1 hm1 => ?_⟩
  let otk := aeadPoly1305Key key32 nonce12
  let scr40 := (chacha20BlockBytes key32 0#32 nonce12).drop 32 ++ ws8
  obtain ⟨hotkL, hscr40L, hAtWs72⟩ := bssl_ws72_otk_eq ws72 key32 nonce12 ws8 hws8L
  step_call
  refine ⟨calc0, otk, scr40, aadBs, ctBs,
    Eq (tagIn.At (out + BitVec.ofNat 64 ctLen)) ⋆
      Eq (extraOut.At (out + BitVec.ofNat 64 ctLen + 16#64)) ⋆
      Eq (key32.At cfg60) ⋆ Eq (nonce12.At (cfg60 + 32)) ⋆
      array64 (cfg60 + 44#64) [BitVec.ofNat 64 12] ⋆
      array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
      Eq (pad8.At (ws72 + 88#64)) ⋆ R,
    hcalc0L, hotkL, hscr40L, haadLt, by rw [hctBsL]; exact hctLt, rfl, by rw [hctBsL],
    by have hm1' : ((Eq ((chacha20BlockBytes key32 0#32 nonce12).At ws72) ⋆
           Eq (ws8.At (ws72 + 64#64))) ⋆
           (Eq (calc0.At (ws72 + 72#64)) ⋆ Eq (aadBs.At aad) ⋆ Eq (ctBs.At out) ⋆
            Eq (tagIn.At (out + BitVec.ofNat 64 ctLen)) ⋆
            Eq (extraOut.At (out + BitVec.ofNat 64 ctLen + 16#64)) ⋆
            Eq (key32.At cfg60) ⋆ Eq (nonce12.At (cfg60 + 32)) ⋆
            array64 (cfg60 + 44#64) [BitVec.ofNat 64 12] ⋆
            array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
            Eq (pad8.At (ws72 + 88#64)) ⋆ R)) m1 := sep_ac hm1
       rw [hAtWs72] at hm1'; exact sep_ac hm1',
    fun scr40' m2 hscr40'L hm2 => ?_⟩
  let expTag := poly1305_mac otk (aeadMacData aadBs ctBs)
  have hexpTagL : expTag.length = 16 := poly1305_mac_length _ _
  step_call
  refine ⟨tagIn, expTag,
    Eq (ctBs.At out) ⋆ Eq (extraOut.At (out + BitVec.ofNat 64 ctLen + 16#64)) ⋆
      Eq (otk.At ws72) ⋆ Eq (scr40'.At (ws72 + 32#64)) ⋆
      Eq (aadBs.At aad) ⋆ Eq (key32.At cfg60) ⋆ Eq (nonce12.At (cfg60 + 32)) ⋆
      array64 (cfg60 + 44#64) [BitVec.ofNat 64 12] ⋆
      array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
      Eq (pad8.At (ws72 + 88#64)) ⋆ R,
    htagInL, hexpTagL, sep_ac hm2, fun m3 hm3 => ?_⟩
  obtain ⟨hks1L, htail8L, hAtKs1⟩ := bssl_ws72_to_64_8 ws72 otk scr40' hotkL hscr40'L
  step_call
  refine Or.inr ⟨rfl, otk ++ scr40'.take 32, ctBs, key32, nonce12,
    Eq (tagIn.At (out + BitVec.ofNat 64 ctLen)) ⋆
      Eq (extraOut.At (out + BitVec.ofNat 64 ctLen + 16#64)) ⋆
      Eq ((scr40'.drop 32).At (ws72 + 64#64)) ⋆ Eq (expTag.At (ws72 + 72#64)) ⋆
      array64 (cfg60 + 44#64) [BitVec.ofNat 64 12] ⋆
      array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
      Eq (aadBs.At aad) ⋆ Eq (pad8.At (ws72 + 88#64)) ⋆ R,
    hks1L, hk, hn, by rw [hctBsL]; exact hctLt, by rw [hctBsL],
    by have hm3' : ((Eq (otk.At ws72) ⋆ Eq (scr40'.At (ws72 + 32#64))) ⋆
           (Eq (ctBs.At out) ⋆ Eq (key32.At cfg60) ⋆ Eq (nonce12.At (cfg60 + 32)) ⋆
            Eq (tagIn.At (out + BitVec.ofNat 64 ctLen)) ⋆
            Eq (extraOut.At (out + BitVec.ofNat 64 ctLen + 16#64)) ⋆
            Eq (expTag.At (ws72 + 72#64)) ⋆
            array64 (cfg60 + 44#64) [BitVec.ofNat 64 12] ⋆
            array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
            Eq (aadBs.At aad) ⋆ Eq (pad8.At (ws72 + 88#64)) ⋆ R)) m3 := sep_ac hm3
       rw [hAtKs1] at hm3'; exact sep_ac hm3',
    fun ks2 m4 hks2L hm4 => ?_⟩
  wp_unfold
  let ptRaw := chacha20_xor key32 1#32 nonce12 ctBs
  have hptRawL : ptRaw.length = ctLen := (chacha20_xor_length _ _ _ _).trans hctBsL
  let okBool := ctEq16 tagIn expTag
  have hkeepEq : (((if okBool then 1#64 else 0#64) : Val i64) == (1 : Val i64)) = okBool := by
    cases okBool <;> decide
  let fullDec := ptRaw ++ tagIn ++ extraOut
  have hfullDecL : fullDec.length = ctLen + 16 + extraOut.length := by
    simp [fullDec, hptRawL, htagInL]; omega
  let curMax := fullDec.take maxOutLen
  let remAfter := fullDec.drop maxOutLen
  have hcurMaxL : curMax.length = maxOutLen := List.length_take_of_le (by rw [hfullDecL]; omega)
  have hAtFullDec :
      (Eq (ptRaw.At out) ⋆ Eq (tagIn.At (out + BitVec.ofNat 64 ctLen)) ⋆
        Eq (extraOut.At (out + BitVec.ofNat 64 ctLen + 16#64))) =
      (Eq (curMax.At out) ⋆ Eq (remAfter.At (out + BitVec.ofNat 64 maxOutLen))) := by
    have h1 : Eq (fullDec.At out) =
        (Eq (ptRaw.At out) ⋆ Eq (tagIn.At (out + BitVec.ofNat 64 ctLen)) ⋆
          Eq (extraOut.At (out + BitVec.ofNat 64 ctLen + 16#64))) := by
      dsimp only [fullDec]
      rw [List.append_assoc,
        eq_append_At out ptRaw (tagIn ++ extraOut)
          (by rw [hptRawL, List.length_append, htagInL]; omega),
        hptRawL,
        eq_append_At (out + BitVec.ofNat 64 ctLen) tagIn extraOut (by rw [htagInL]; omega),
        htagInL]
      ac_rfl
    have h2 : Eq (fullDec.At out) =
        (Eq (curMax.At out) ⋆ Eq (remAfter.At (out + BitVec.ofNat 64 maxOutLen))) := by
      conv => lhs; rw [← List.take_append_drop maxOutLen fullDec]
      rw [eq_append_At out curMax remAfter (by rw [hcurMaxL, List.length_drop]; omega), hcurMaxL]
    rw [← h1, h2]
  step_call
  refine ⟨curMax,
    Eq (remAfter.At (out + BitVec.ofNat 64 maxOutLen)) ⋆
      Eq (ks2.At ws72) ⋆ Eq ((scr40'.drop 32).At (ws72 + 64#64)) ⋆
      Eq (expTag.At (ws72 + 72#64)) ⋆
      Eq ((chachaBsslCfg key32 nonce12 12 maxOutLen).At cfg60) ⋆
      Eq (aadBs.At aad) ⋆ Eq (pad8.At (ws72 + 88#64)) ⋆ R,
    by omega, by rw [hcurMaxL],
    by have hm4' : ((Eq (ptRaw.At out) ⋆ Eq (tagIn.At (out + BitVec.ofNat 64 ctLen)) ⋆
           Eq (extraOut.At (out + BitVec.ofNat 64 ctLen + 16#64))) ⋆
           (Eq (ks2.At ws72) ⋆ Eq ((scr40'.drop 32).At (ws72 + 64#64)) ⋆
            Eq (expTag.At (ws72 + 72#64)) ⋆ Eq (key32.At cfg60) ⋆ Eq (nonce12.At (cfg60 + 32)) ⋆
            array64 (cfg60 + 44#64) [BitVec.ofNat 64 12] ⋆
            array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
            Eq (aadBs.At aad) ⋆ Eq (pad8.At (ws72 + 88#64)) ⋆ R)) m4 := by
         dsimp only [ptRaw]; exact sep_ac hm4
       rw [hAtFullDec] at hm4'; rw [hcfgSp]; exact sep_ac hm4',
    fun m5 hm5 => ?_⟩
  rw [hkeepEq, hcurMaxL] at hm5
  obtain ⟨hws88L, hAtWs88⟩ := bssl_ws88_of_64_8_16 ws72 ks2 (scr40'.drop 32) expTag
    hks2L htail8L hexpTagL
  step_call
  refine ⟨ks2 ++ scr40'.drop 32 ++ expTag,
    Eq ((if okBool then curMax else List.replicate maxOutLen 0).At out) ⋆
      Eq (remAfter.At (out + BitVec.ofNat 64 maxOutLen)) ⋆
      Eq ((chachaBsslCfg key32 nonce12 12 maxOutLen).At cfg60) ⋆
      Eq (aadBs.At aad) ⋆ Eq (pad8.At (ws72 + 88#64)) ⋆ R,
    le_pow64_of_le128 (by omega), by rw [hws88L]; rfl,
    by rw [hAtWs88]; exact sep_ac hm5,
    fun m6 hm6 => ?_⟩
  wp_unfold
  rw [hws88L] at hm6
  have hremEq : remAfter = (ctTagBs ++ extraOut).drop maxOutLen := by
    dsimp only [remAfter, fullDec]
    rw [show ctTagBs = ctBs ++ tagIn from (List.take_append_drop ctLen ctTagBs).symm,
      List.append_assoc, List.append_assoc]
    simp only [List.drop_append, hptRawL, hctBsL,
      List.drop_eq_nil_of_le (by rw [hptRawL]; exact hctLeMax),
      List.drop_eq_nil_of_le (by rw [hctBsL]; exact hctLeMax), List.nil_append]
  have hAtFin :
      (Eq ((if okBool then curMax else List.replicate maxOutLen 0).At out) ⋆
        Eq (remAfter.At (out + BitVec.ofNat 64 maxOutLen))) =
      Eq (((if okBool then fullDec
            else List.replicate maxOutLen 0 ++ (ctTagBs ++ extraOut).drop maxOutLen)).At out) := by
    cases okBool
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [eq_append_At out (List.replicate maxOutLen 0) ((ctTagBs ++ extraOut).drop maxOutLen)
            (by rw [List.length_replicate, List.length_drop, List.length_append, hctTagL]; omega),
          List.length_replicate, hremEq]
    · simp only [↓reduceIte]
      conv => rhs; rw [← List.take_append_drop maxOutLen fullDec]
      rw [eq_append_At out curMax remAfter
        (by rw [hcurMaxL, List.length_drop, hfullDecL]; omega), hcurMaxL]
  have hmReg := stack96_merge_to_region ws72 List.length_replicate hpad8L
    (sep_ac hm6 : (Eq ((List.replicate 88 0).At ws72) ⋆ Eq (pad8.At (ws72 + 88#64)) ⋆
      ((Eq ((if okBool then curMax else List.replicate maxOutLen 0).At out) ⋆
        Eq (remAfter.At (out + BitVec.ofNat 64 maxOutLen))) ⋆
        Eq ((chachaBsslCfg key32 nonce12 12 maxOutLen).At cfg60) ⋆ Eq (aadBs.At aad) ⋆ R)) m6)
  obtain ⟨m', hsep, hm'⟩ := sep_region_reclaim hmReg
  rw [hAtFin] at hm'
  have hopened : aead_chacha20_poly1305_open key32 nonce12 aadBs ctBs tagIn =
      if okBool then some ptRaw else none := by
    dsimp only [aead_chacha20_poly1305_open, okBool, ptRaw, expTag, otk]
    rw [hctBsL, decide_eq_true hctMax]; rfl
  have hQ' := hQ m'
  dsimp only at hQ'
  rw [hopened] at hQ'
  change done (if okBool then 1#64 else 0#64, ()) m6
  cases hok : okBool
  · rw [hok] at hQ' hm'; simp only [Bool.false_eq_true, ↓reduceIte] at hQ' hm' ⊢
    exact hdone (0#64, ()) m6 ⟨m', hsep, hQ' (sep_ac hm')⟩
  · rw [hok] at hQ' hm'; simp only [↓reduceIte] at hQ' hm' ⊢
    dsimp only [fullDec, tagIn] at hm'
    exact hdone (1#64, ()) m6 ⟨m', hsep, hQ' (sep_ac hm')⟩

/-- 4-case functional correctness of `aead_chacha20_poly1305_bssl_open`. -/
public theorem aeadChaChaBsslOpen_wp :
    ∀ args m Q X, aeadChaChaBsslOpenSpec_wp args m Q X →
      Func.wp chaChaPolyBsslEnv aeadChaChaBsslOpenBody args m Q X := by
  rintro ⟨out, cfg60, aad, aad_len, ct_tag, ct_tag_len, ⟨⟩⟩ m Q X
    ⟨key32, nonce12, nonceLen, maxOutLen, Rcfg, hk, hn, hnl, hmo, hmCfg, hcases⟩
  have hcfgSp := chachaBsslCfg_split cfg60 hk hn hnl hmo
  have hmN : (array64 (cfg60 + 44#64) [BitVec.ofNat 64 nonceLen] ⋆
      (Eq (key32.At cfg60) ⋆ Eq (nonce12.At (cfg60 + 32)) ⋆
        array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆ Rcfg)) m := by
    rw [hcfgSp] at hmCfg; exact sep_ac hmCfg
  have hmM : (array64 (cfg60 + 52#64) [BitVec.ofNat 64 maxOutLen] ⋆
      (Eq (key32.At cfg60) ⋆ Eq (nonce12.At (cfg60 + 32)) ⋆
        array64 (cfg60 + 44#64) [BitVec.ofNat 64 nonceLen] ⋆ Rcfg)) m := by
    rw [hcfgSp] at hmCfg; exact sep_ac hmCfg
  dsimp only [Func.wp, aeadChaChaBsslOpenBody]; wp_unfold
  refine ⟨BitVec.ofNat 64 nonceLen, by simpa using loadVal_array64 (i := 0) (by simp) hmN,
    BitVec.ofNat 64 maxOutLen, by simpa using loadVal_array64 (i := 0) (by simp) hmM, ?_⟩
  step_call
  simp only [chaChaPolyBsslEnv, envEntry]
  rw [dite_eq_left ⟨trivial, trivial⟩]
  dsimp only [chachaCheckAliasSpec]
  wp_unfold
  rcases hcases with ⟨halias, hQ⟩ | ⟨halias, hbad, oldOut, R, houtL, hm, hQ⟩ |
    ⟨halias, rfl, oldOut, aadBs, ctTagBs, ctLen, R, hctTagL, houtL, hctLeMax, haadLt, hctMax,
      rfl, rfl, hm, hQ⟩ |
    ⟨rfl, rfl, ctTagBs, extraOut, aadBs, ctLen, R, hctTagL, hctLeMax, hmaxLeTot, htotLe64,
      haadLt, hctMax, rfl, rfl, hm, hQ⟩
  · -- Case 1: partial overlap
    rw [halias]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun _ => hQ, fun h => absurd rfl h⟩
  · -- Case 2: valid alias + bad args -> zeroize out[0..maxOutLen), return 0
    rw [halias]; simp only [↓reduceIte]
    refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    refine wp_join_group (fun () m' => m' = m)
      (fun _ () m' hm' => by
        subst hm'; wp_unfold; step_call
        refine ⟨oldOut, Eq ((chachaBsslCfg key32 nonce12 nonceLen maxOutLen).At cfg60) ⋆ R,
          by omega, by rw [houtL], sep_ac hm,
          fun m1 hm1 => by rw [houtL] at hm1; exact hQ m1 (sep_ac hm1)⟩)
      (fun JFail hFail => ?_)
    wp_unfold
    refine ⟨fun _ => hFail () m rfl, fun hnlOk => ?_⟩
    have hnl12 : nonceLen = 12 := by
      have h1 := congrArg BitVec.toNat hnlOk
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnl] using h1
    refine ⟨fun _ => hFail () m rfl, fun hge16 => ?_⟩
    have hctGe16 : 16 ≤ ct_tag_len.toNat := by
      rw [Bool.eq_false_iff, ne_eq, BitVec.ult_iff_toNat_lt] at hge16
      have h16 : (16 : BitVec 64).toNat = 16 := rfl; omega
    have hsubToNat : (ct_tag_len - (16 : BitVec 64)).toNat = ct_tag_len.toNat - 16 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simpa using hctGe16))]; rfl
    refine ⟨fun _ => hFail () m rfl, fun hlongOk => ?_⟩
    have hctLe : ct_tag_len.toNat - 16 ≤ aeadMaxPtLen := by
      rw [Bool.eq_false_iff, ne_eq, BitVec.ult_iff_toNat_lt, hsubToNat] at hlongOk
      have hmax : (274877906880 : BitVec 64).toNat = aeadMaxPtLen := rfl; omega
    refine ⟨fun _ => hFail () m rfl, fun hmoOk => ?_⟩
    exfalso
    rw [Bool.eq_false_iff, ne_eq, BitVec.ult_iff_toNat_lt, hsubToNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hmo] at hmoOk
    rcases hbad with h1 | h2 | h3 | h4 <;> omega
  · -- Case 3: disjoint valid open
    rw [halias]; simp only [↓reduceIte]
    refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    refine wp_join_group (fun () _ => False) (fun _ _ _ hf => False.elim hf) fun _ _ => ?_
    wp_unfold
    have hctLt : ctLen < 2 ^ 64 := by dsimp [aeadMaxPtLen] at hctMax; omega
    have hctTagLt : ctLen + 16 < 2 ^ 64 := by dsimp [aeadMaxPtLen] at hctMax; omega
    have hsub16 : BitVec.ofNat 64 (ctLen + 16) - (16 : BitVec 64) = BitVec.ofNat 64 ctLen := by
      rw [← bv64_add_ofNat_nat, show BitVec.ofNat 64 16 = (16 : BitVec 64) from rfl,
        BitVec.add_sub_cancel]
    refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    refine ⟨fun hshort => ?_, fun _ => ?_⟩
    · exfalso
      rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hctTagLt,
        show (16 : BitVec 64).toNat = 16 from rfl] at hshort; omega
    rw [hsub16]
    refine ⟨fun hlong => ?_, fun _ => ?_⟩
    · exfalso
      rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hctLt,
        show (274877906880 : BitVec 64).toNat = aeadMaxPtLen from rfl] at hlong; omega
    refine ⟨fun hshortOut => ?_, fun _ => ?_⟩
    · exfalso
      rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hctLt, Nat.mod_eq_of_lt hmo] at hshortOut; omega
    exact aeadChaChaBsslOpenWork_disjoint_wp hk hn hmo hctTagL houtL hctLeMax haadLt hctMax hm hQ
  · -- Case 4: exact in-place (out = ct_tag) valid open
    rw [chachaCheckAliasB_same]; simp only [↓reduceIte]
    refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    refine wp_join_group (fun () _ => False) (fun _ _ _ hf => False.elim hf) fun _ _ => ?_
    wp_unfold
    have hctLt : ctLen < 2 ^ 64 := by dsimp [aeadMaxPtLen] at hctMax; omega
    have hctTagLt : ctLen + 16 < 2 ^ 64 := by dsimp [aeadMaxPtLen] at hctMax; omega
    have hsub16 : BitVec.ofNat 64 (ctLen + 16) - (16 : BitVec 64) = BitVec.ofNat 64 ctLen := by
      rw [← bv64_add_ofNat_nat, show BitVec.ofNat 64 16 = (16 : BitVec 64) from rfl,
        BitVec.add_sub_cancel]
    refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    refine ⟨fun hshort => ?_, fun _ => ?_⟩
    · exfalso
      rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hctTagLt,
        show (16 : BitVec 64).toNat = 16 from rfl] at hshort; omega
    rw [hsub16]
    refine ⟨fun hlong => ?_, fun _ => ?_⟩
    · exfalso
      rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hctLt,
        show (274877906880 : BitVec 64).toNat = aeadMaxPtLen from rfl] at hlong; omega
    refine ⟨fun hshortOut => ?_, fun _ => ?_⟩
    · exfalso
      rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hctLt, Nat.mod_eq_of_lt hmo] at hshortOut; omega
    exact aeadChaChaBsslOpenWork_inplace_wp hk hn hmo hctTagL hctLeMax hmaxLeTot htotLe64
      haadLt hctMax hm hQ

/-- Functional correctness of 6-arg `aead_chacha20_poly1305_bssl_open_inplace_entry`. -/
public theorem aeadChaChaInplaceOpenEntry_wp :
    ∀ args m Q X, aeadChaChaInplaceOpenEntrySpec_wp args m Q X →
      Func.wp chaChaPolyBsslEnv aeadChaChaInplaceOpenEntryBody args m Q X := by
  rintro ⟨buf, cfg60, aad, aad_len, src_ct_tag, ct_tag_len, ⟨⟩⟩ m Q X
    ⟨oldBuf, key32, nonce12, aadBs, ctTagBs, ctLen, maxOutLen, R,
      hk, hn, hctTagL, holdL, hctLeMax, hmaxLeCt, haadLt, hctMax, rfl, rfl, hm, hQ⟩
  have hctTagLt : ctLen + 16 < 2 ^ 64 := by dsimp [aeadMaxPtLen] at hctMax; omega
  dsimp only [Func.wp, aeadChaChaInplaceOpenEntryBody]
  step_call
  refine ⟨oldBuf, ctTagBs,
    Eq ((chachaBsslCfg key32 nonce12 12 maxOutLen).At cfg60) ⋆ Eq (aadBs.At aad) ⋆ R,
    holdL.trans hctTagL.symm, by omega, by rw [hctTagL], sep_ac hm, fun m1 hm1 => ?_⟩
  step_call
  refine ⟨key32, nonce12, 12, maxOutLen,
    Eq (ctTagBs.At buf) ⋆ Eq (aadBs.At aad) ⋆ Eq (ctTagBs.At src_ct_tag) ⋆ R,
    hk, hn, by decide, by omega, sep_ac hm1,
    Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ctTagBs, [], aadBs, ctLen,
      Eq (ctTagBs.At src_ct_tag) ⋆ R, hctTagL, hctLeMax, by simpa using hmaxLeCt,
      by simp; omega, haadLt, hctMax, rfl, rfl,
      by simpa using (sep_ac hm1), fun m2 hm2 => ?_⟩))⟩
  wp_unfold
  have hQ' := hQ m2
  dsimp only at hQ' hm2
  cases h : aead_chacha20_poly1305_open key32 nonce12 aadBs
      (ctTagBs.take ctLen) (ctTagBs.drop ctLen) <;>
    rw [h] at hQ' hm2 <;> simpa [List.append_nil] using hQ' (sep_ac hm2)

/-! ## 6. Closed `ModuleOk` Certificate (`chaChaPolyBsslMod_ok`) -/

public theorem chaChaPolyBsslMod_allWf : ∀ fn ∈ chaChaPolyBsslMod.fns, fn.Wf := by
  intro _ h
  simp only [chaChaPolyBsslMod, chaChaPolyBsslFns, chaChaPolyFns,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · exact ctEq16Body_wf
  · exact memzeroBytesBody_wf
  · exact ctMaskBytesBody_wf
  · exact poly1305BlocksBody_wf
  · exact poly1305StepBlockBody_wf
  · exact poly1305HornerTailBody_wf
  · exact poly1305FinishBody_wf
  · exact poly1305FeedPaddedBody_wf
  · exact poly1305AeadMacBody_wf
  · exact chachaQrMemBody_wf
  · exact chacha20BlockBody_wf
  · exact chacha20XorCoreBody_wf
  · exact poly1305MacBody_wf
  · exact chacha20XorBody_wf
  · exact aeadSealBody_wf
  · exact aeadOpenBody_wf
  · exact chachaCheckAliasBody_wf
  · exact chachaCopyBytesBody_wf
  · exact aeadChaChaBsslSealBody_wf
  · exact aeadChaChaBsslOpenBody_wf
  · exact aeadChaChaInplaceOpenEntryBody_wf

/-- Closed `ModuleOk` functional certificate covering all `21` functions in `chaChaPolyBsslMod`. -/
public theorem chaChaPolyBsslMod_ok : ModuleOk chaChaPolyBsslEnv chaChaPolyBsslMod :=
  Module.moduleOk_of_checkAcyclic chaChaPolyBsslMod_checkAcyclic chaChaPolyBsslMod_allWf
    (fun _ h xs m Q X hc => by
      simp only [chaChaPolyBsslMod, chaChaPolyBsslFns, chaChaPolyFns,
        List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl
      · exact ctEq16_wp chaChaPolyBsslEnv xs m Q X hc
      · exact memzeroBytes_wp chaChaPolyBsslEnv xs m Q X hc
      · exact ctMaskBytes_wp chaChaPolyBsslEnv xs m Q X hc
      · exact poly1305Blocks_wp chaChaPolyBsslEnv xs m Q X hc
      · exact poly1305StepBlock_wp chaChaPolyBsslEnv xs m Q X hc
      · exact poly1305HornerTail_wp chaChaPolyBsslEnv xs m Q X hc
      · exact poly1305Finish_wp chaChaPolyBsslEnv xs m Q X hc
      · exact Func.spec_env_mono chaChaPolyEnv_le_bsslEnv (poly1305FeedPadded_wp xs m Q X hc)
      · exact Func.spec_env_mono chaChaPolyEnv_le_bsslEnv (poly1305AeadMac_wp xs m Q X hc)
      · exact chachaQrMem_wp chaChaPolyBsslEnv xs m Q X hc
      · exact Func.spec_env_mono chaChaPolyEnv_le_bsslEnv (chacha20Block_wp xs m Q X hc)
      · exact chacha20XorCoreBssl_wp xs m Q X hc
      · exact Func.spec_env_mono chaChaPolyEnv_le_bsslEnv (poly1305Mac_wp xs m Q X hc)
      · exact Func.spec_env_mono chaChaPolyEnv_le_bsslEnv (chacha20Xor_wp xs m Q X hc)
      · exact Func.spec_env_mono chaChaPolyEnv_le_bsslEnv (aeadSeal_wp xs m Q X hc)
      · exact Func.spec_env_mono chaChaPolyEnv_le_bsslEnv (aeadOpen_wp xs m Q X hc)
      · exact chachaCheckAlias_wp chaChaPolyBsslEnv xs m Q X hc
      · exact chachaCopyBytes_wp chaChaPolyBsslEnv xs m Q X hc
      · exact aeadChaChaBsslSeal_wp xs m Q X hc
      · exact aeadChaChaBsslOpen_wp xs m Q X hc
      · exact aeadChaChaInplaceOpenEntry_wp xs m Q X hc)

end LeanQbe.T.Examples.Crypto.ChaChaPoly
