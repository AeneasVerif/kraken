/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.WPGen
public import LeanQbe.T.Rodata
public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.CT.SmoothCTAlloc
public import LeanQbe.T.Examples.Crypto.Tls13.Spec
public import LeanQbe.T.Examples.BoringSsl.Spec.Core
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Cipher.EAes
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Cipher.EChaCha20Poly1305
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
public import LeanQbe.T.Examples.BoringSsl.Src.Header
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslAeadCtx
public import LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.WnfSyntax
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.WnfSyntax
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared Infrastructure for `Proofs.Ssl.SslAeadCtx` (`Basic`)

FrameCalc V2.9 helpers (`0` `public section`, `<= std3`) shared across `SslAeadCtx` and `TlsRecord`:
1. `EvpAeadDispatch` & `EvpAeadCleanupDispatch`: `.data.rel.ro` `EVP_AEAD` vtable & indirect-call
   dispatch bundles tying `Ψ` to canonical `EAes` / `EChaCha20Poly1305` contracts.
2. `SSL_AEAD_CTX` key-state serialization (`aeadStateMem_eq_bytes`, `c0ArrToBytes_aeadStateWords`,
   `ssl_aead_ctx_split_state`), `recBuffersAlias` / `aeadCheckAliasB` disjointness bridges,
   `encodeU64BE_eq_u64ToBEBytes`, and `rec_build_nonce` XOR / CT helpers.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslAeadCtx

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native LeanQbe.T.SemExt
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Cipher.EAes
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Cipher.EChaCha20Poly1305
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

/-! ## 1. `EVP_AEAD` Indirect-Call Dispatch Bundles -/

/-- `.data.rel.ro` `EVP_AEAD` vtable & `Ψ` dispatch bundle for all `3` TLS 1.3 cipher suites
(`AES-128-GCM`, `AES-256-GCM`, `ChaCha20-Poly1305`) against canonical `EAes` /
`EChaCha20Poly1305` contracts. -/
@[expose] public def EvpAeadDispatch (ro : RoState) (Ψ : CodeSpecEnv) : Prop :=
  (∃ (p : BitVec 64) (v : EVP_AEAD) (R_ro : Mem 64 → Prop),
    ro.addr (evpAeadSym .aes128GcmSha256) = some p ∧ p ≠ 0#64 ∧
    (Eq (v.At p) ⋆ R_ro) ro.mem ∧
    (∀ xs m Q X, bsslAeadAes128InitSpec ro xs m Q X →
      Ψ v.init [i64, i64, i64, i64] [i32] xs m Q X) ∧
    (∀ xs m Q X, bsslAeadAes128SealvSpec ro xs m Q X →
      Ψ v.sealv [i64, i64, i64, i64, i64, i64] [i32] xs m Q X) ∧
    (∀ xs m Q X, bsslAeadAes128OpenvSpec ro xs m Q X →
      Ψ v.openv [i64, i64, i64, i64, i64, i64] [i32] xs m Q X)) ∧
  (∃ (p : BitVec 64) (v : EVP_AEAD) (R_ro : Mem 64 → Prop),
    ro.addr (evpAeadSym .aes256GcmSha384) = some p ∧ p ≠ 0#64 ∧
    (Eq (v.At p) ⋆ R_ro) ro.mem ∧
    (∀ xs m Q X, bsslAeadAes256InitSpec ro xs m Q X →
      Ψ v.init [i64, i64, i64, i64] [i32] xs m Q X) ∧
    (∀ xs m Q X, bsslAeadAes256SealvSpec ro xs m Q X →
      Ψ v.sealv [i64, i64, i64, i64, i64, i64] [i32] xs m Q X) ∧
    (∀ xs m Q X, bsslAeadAes256OpenvSpec ro xs m Q X →
      Ψ v.openv [i64, i64, i64, i64, i64, i64] [i32] xs m Q X)) ∧
  (∃ (p : BitVec 64) (v : EVP_AEAD) (R_ro : Mem 64 → Prop),
    ro.addr (evpAeadSym .chacha20Poly1305Sha256) = some p ∧ p ≠ 0#64 ∧
    (Eq (v.At p) ⋆ R_ro) ro.mem ∧
    (∀ xs m Q X, bsslAeadChachaInitSpec ro xs m Q X →
      Ψ v.init [i64, i64, i64, i64] [i32] xs m Q X) ∧
    (∀ xs m Q X, bsslAeadChachaSealvSpec ro xs m Q X →
      Ψ v.sealv [i64, i64, i64, i64, i64, i64] [i32] xs m Q X) ∧
    (∀ xs m Q X, bsslAeadChachaOpenvSpec ro xs m Q X →
      Ψ v.openv [i64, i64, i64, i64, i64, i64] [i32] xs m Q X))

/-- `Ψ` dispatch contract for any non-null `EVP_AEAD::cleanup` pointer in `ro.mem`. -/
@[expose] public def EvpAeadCleanupDispatch (ro : RoState) (Ψ : CodeSpecEnv) : Prop :=
  ∀ (aeadPtr : BitVec 64) (aead : EVP_AEAD) (R_ro : Mem 64 → Prop),
    (Eq (aead.At aeadPtr) ⋆ R_ro) ro.mem →
    aead.cleanup ≠ 0#64 →
    ∀ xs m Q X, bsslAeadCleanupSpec xs m Q X → Ψ aead.cleanup [i64] [] xs m Q X

/-! ## 2. Arithmetic, Array, & `SSL_AEAD_CTX` Layout Helpers -/

public theorem sext0_mul8_add (k : Nat) :
    (BitVec.signExtend 64 (0 : BitVec 32) * (8 : BitVec 64)).toNat + k = k := by simp

public theorem sext0_add (k : Nat) :
    (BitVec.signExtend 64 (0 : BitVec 32)).toNat + k = k := by simp

public theorem replicate_8n_eq_c0Arr_u64 (n : Nat) :
    List.replicate (8 * n) (0 : UInt8) = c0ArrToBytes (c0ScalarToBytes 8 64) (zeroArrU64 n) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have h8 : 8 * (k + 1) = 8 * k + 8 := by omega
    rw [h8]
    simp only [zeroArrU64, c0ArrToBytes, List.replicate_succ, List.flatMap_cons] at ih ⊢
    rw [← ih]; rfl

public theorem replicate_n_eq_c0Arr_u8 (n : Nat) :
    List.replicate n (0 : UInt8) = c0ArrToBytes (c0ScalarToBytes 1 8) (c0ArrZero n) :=
  (c0ArrToBytes_c0ArrZero n).symm

public theorem c0ScalarToBytes_1_8_eq (b : BitVec 8) :
    c0ScalarToBytes 1 8 b = [UInt8.ofBitVec b] := by
  revert b; decide

public theorem aeadStateBytes_length {key : List UInt8} (hle : key.length ≤ 32) :
    (aeadStateBytes key).length = 560 := by
  simp only [aeadStateBytes, List.length_append, List.length_replicate, Int.toBytes_length]; omega

public theorem aeadStateMem_eq_bytes {key : List UInt8} (hle : key.length ≤ 32) (p : BitVec 64) :
    Spec.Crypto.Fipsmodule.Cipher.EAes.AeadStateMem key p = Eq ((aeadStateBytes key).At p) := by
  dsimp only [Spec.Crypto.Fipsmodule.Cipher.EAes.AeadStateMem, aeadStateBytes]
  have h8 : ∀ v : BitVec 64, (Int.toBytes 8 v.toInt).length = 8 := fun _ => Int.toBytes_length 8 _
  have h1 : (List.replicate (32 - key.length) (0 : UInt8)).length = 32 - key.length :=
    List.length_replicate
  have h512 : (List.replicate 512 (0 : UInt8)).length = 512 := List.length_replicate
  symm
  rw [Mem.At_append_sep _ _ p (by simp only [List.length_append, h1, h8, h512]; omega),
    Mem.At_append_sep _ _ p (by simp only [List.length_append, h1, h8]; omega),
    Mem.At_append_sep _ _ p (by simp only [List.length_append, h1, h8]; omega),
    Mem.At_append_sep _ _ p (by simp only [h1]; omega)]
  simp only [List.length_append, h1, h8]
  have ha1 : p + BitVec.ofNat 64 (key.length + (32 - key.length)) = p + 32#64 := by
    rw [show key.length + (32 - key.length) = 32 by omega]
  have ha2 : p + BitVec.ofNat 64 (key.length + (32 - key.length) + 8) = p + 40#64 := by
    rw [show key.length + (32 - key.length) + 8 = 40 by omega]
  have ha3 : p + BitVec.ofNat 64 (key.length + (32 - key.length) + 8 + 8) = p + 48#64 := by
    rw [show key.length + (32 - key.length) + 8 + 8 = 48 by omega]
  rw [ha1, ha2, ha3]
  have h64 : ∀ (q v : BitVec 64), Eq ((Int.toBytes 8 v.toInt).At q) = cell64 q v := fun _ _ => rfl
  simp only [h64]

public theorem c0ArrToBytes_aeadStateWords {key : List UInt8} (hle : key.length ≤ 32) :
    c0ArrToBytes (c0ScalarToBytes 8 64) (aeadStateWords key) = aeadStateBytes key := by
  dsimp only [aeadStateWords]
  have hL := aeadStateBytes_length hle
  have hsc : ∀ bs : List UInt8, bs.length = 8 →
      c0ScalarToBytes 8 64 (c0ScalarFromBytes 64 bs) = bs := fun bs hbs =>
    FC.toBytes_ofInt_ofBytes 64 8 rfl hbs
  exact c0ArrToBytes_fromBytes 8 70 (c0ScalarToBytes 8 64) (c0ScalarFromBytes 64)
    (fun _ => Int.toBytes_length 8 _) hsc (aeadStateBytes key) (by rw [hL])

public theorem ssl_aead_ctx_split_state (actx : SSL_AEAD_CTX) (p : BitVec 64) :
    Eq (actx.At p) =
      (bytes p (actx.toBytes.take 24) ⋆
        (bytes (p + 24#64) (c0ArrToBytes (c0ScalarToBytes 8 64) actx.ctx.state) ⋆
          bytes (p + 584#64) (actx.toBytes.drop 584))) := by
  have hlen := SSL_AEAD_CTX.toBytes_length actx
  have hst := SSL_AEAD_CTX.slice_ctx_state actx
  have hstL : (c0ArrToBytes (c0ScalarToBytes 8 64) actx.ctx.state).length = 560 := by
    rw [← hst]; simp [hlen]
  have h1 : bytes p (actx.toBytes.take 24 ++ actx.toBytes.drop 24) =
      (bytes p (actx.toBytes.take 24) ⋆
        bytes (p + BitVec.ofNat 64 (actx.toBytes.take 24).length) (actx.toBytes.drop 24)) :=
    Mem.At_append_sep _ _ p (by simp [hlen])
  have h2 : bytes (p + 24#64)
      (c0ArrToBytes (c0ScalarToBytes 8 64) actx.ctx.state ++ actx.toBytes.drop 584) =
      (bytes (p + 24#64) (c0ArrToBytes (c0ScalarToBytes 8 64) actx.ctx.state) ⋆
        bytes (p + 24#64 + BitVec.ofNat 64 560) (actx.toBytes.drop 584)) := by
    have ha := Mem.At_append_sep (c0ArrToBytes (c0ScalarToBytes 8 64) actx.ctx.state)
      (actx.toBytes.drop 584) (p + 24#64) (by simp [hstL, hlen])
    rwa [hstL] at ha
  have hadd : p + 24#64 + BitVec.ofNat 64 560 = p + 584#64 :=
    BitVec.eq_of_toNat_eq (by wnf; omega)
  have hdrop : c0ArrToBytes (c0ScalarToBytes 8 64) actx.ctx.state ++ actx.toBytes.drop 584 =
      actx.toBytes.drop 24 := by
    rw [← hst]; simpa [List.drop_drop, show 24 + 560 = 584 from rfl] using
      List.take_append_drop 560 (actx.toBytes.drop 24)
  rw [hadd, hdrop] at h2
  rw [show (actx.toBytes.take 24).length = 24 by simp [hlen], h2] at h1
  simpa [bytes, SSL_AEAD_CTX.At, List.take_append_drop] using h1

/-! ## 3. Separation-Logic, `.rodata` Disjointness, & Frame Lifting Helpers -/

public theorem aead_wpRoInd_call_m {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as bs rs : List Ty} {hint : InlineHint} {f : Sym} {S : Spec as bs} (hS : Γ.Has f S)
    {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64} {Q : Post rs}
    {X : XPost} (hpre : S (vals args) m (fun r m' => wpRoInd ro Γ Ψ Q X (k r) m') X) :
    wpRoInd ro Γ Ψ Q X (.call f (hint := hint) args k) m :=
  ⟨_, _, hS _ _ _ _ hpre, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩

public theorem aead_wpRoInd_callInd_m {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as bs rs : List Ty} {fn : Arg Val i64} {args : Tup (Arg Val) as}
    {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64} {Q : Post rs} {X : XPost} {Q' : Post bs}
    (hpre : Ψ fn.val as bs (vals args) m Q' (fun _ _ _ _ => False))
    (hcont : ∀ r m', Q' r m' → wpRoInd ro Γ Ψ Q X (k r) m') :
    wpRoInd ro Γ Ψ Q X (.callInd fn args k) m :=
  ⟨Q', _, hpre, hcont, fun _ _ _ _ hf => False.elim hf⟩

public theorem aead_sep_carry_ro_disj {P R : Mem 64 → Prop} {roMem m : Mem 64}
    (hdisj : m.inter roMem = ∅) (hm : (P ⋆ R) m) :
    (P ⋆ (fun mr => R mr ∧ mr.inter roMem = ∅)) m := by
  obtain ⟨ml, mr, hu, hd, hml, hmr⟩ := sep_iff.mp hm
  have hmrD : mr.inter roMem = ∅ := by
    rw [← hu] at hdisj
    rw [eq_empty_iff_forall_not_mem] at hdisj ⊢
    intro k hk; rw [inter_eq, mem_inter_iff] at hk
    exact hdisj k (by
      rw [inter_eq, mem_inter_iff, union_eq, mem_union_iff]; exact ⟨Or.inr hk.1, hk.2⟩)
  exact sep_iff.mpr ⟨ml, mr, hu, hd, hml, ⟨hmr, hmrD⟩⟩

public theorem aead_bytes_inter_ro_of_same_len {p : BitVec 64} {bs1 bs2 : List UInt8}
    {R : Mem 64 → Prop} {roMem m1 m2 : Mem 64}
    (hlen : bs1.length = bs2.length)
    (h1 : (bytes p bs1 ⋆ R) m1) (hd1 : m1.inter roMem = ∅)
    (h2 : (bytes p bs2 ⋆ (fun mr => R mr ∧ mr.inter roMem = ∅)) m2) :
    m2.inter roMem = ∅ ∧ (bytes p bs2 ⋆ R) m2 := by
  obtain ⟨ml1, _, hu1, _, hml1, _⟩ := sep_iff.mp h1
  obtain ⟨ml2, mr2, hu2, hd2, hml2, hmr2, hmr2D⟩ := sep_iff.mp h2
  dsimp only [bytes] at hml1 hml2
  have hd : m2.inter roMem = ∅ := by
    rw [← hu1, ← hml1] at hd1; rw [← hu2, ← hml2]
    rw [eq_empty_iff_forall_not_mem] at hd1 hmr2D ⊢
    intro k hk; rw [inter_eq, mem_inter_iff, union_eq, mem_union_iff] at hk
    rcases hk.1 with hkl | hkr
    · have hk1 : k ∈ bs1.At p := by rwa [mem_At_iff, ← hlen, ← mem_At_iff] at hkl
      exact hd1 k
        (by rw [inter_eq, mem_inter_iff, union_eq, mem_union_iff]; exact ⟨Or.inl hk1, hk.2⟩)
    · exact hmr2D k (by rw [inter_eq, mem_inter_iff]; exact ⟨hkr, hk.2⟩)
  exact ⟨hd, sep_iff.mpr ⟨ml2, mr2, hu2, hd2, hml2, hmr2⟩⟩

public theorem frameBytesReadable_lift {ro : RoState} {m m' : Mem 64} {P R : Mem 64 → Prop}
    {p : BitVec 64} {bs : List UInt8} (hdisj' : m'.inter ro.mem = ∅)
    (h : FrameBytesReadable ro m R p bs) :
    ((∀ mr, (P ⋆ R) mr → ∃ R', (Eq (bs.At p) ⋆ R') mr) ∨
     (m'.inter ro.mem = ∅ ∧ ∃ R_ro, (Eq (bs.At p) ⋆ R_ro) ro.mem)) := by
  rcases h with hR | ⟨_, hRo⟩
  · left; intro mr hmr
    rcases sep_iff.mp hmr with ⟨m1, m2, hu, hd, hP, hR2⟩
    obtain ⟨R', hbs⟩ := hR m2 hR2
    have hcomb : (P ⋆ (Eq (bs.At p) ⋆ R')) mr := sep_iff.mpr ⟨m1, m2, hu, hd, hP, hbs⟩
    exact ⟨P ⋆ R', by fperm hcomb⟩
  · exact Or.inr ⟨hdisj', hRo⟩

public theorem frameBytesReadable_lift_same {ro : RoState} {m : Mem 64} {P R : Mem 64 → Prop}
    {p : BitVec 64} {bs : List UInt8} (h : FrameBytesReadable ro m R p bs) :
    ((∀ mr, (P ⋆ R) mr → ∃ R', (Eq (bs.At p) ⋆ R') mr) ∨
     (m.inter ro.mem = ∅ ∧ ∃ R_ro, (Eq (bs.At p) ⋆ R_ro) ro.mem)) := by
  rcases h with hR | hRo
  · left; intro mr hmr
    rcases sep_iff.mp hmr with ⟨m1, m2, hu, hd, hP, hR2⟩
    obtain ⟨R', hbs⟩ := hR m2 hR2
    have hcomb : (P ⋆ (Eq (bs.At p) ⋆ R')) mr := sep_iff.mpr ⟨m1, m2, hu, hd, hP, hbs⟩
    exact ⟨P ⋆ R', by fperm hcomb⟩
  · exact Or.inr hRo

/-! ## 4. `recBuffersAlias` & `aeadCheckAliasB` Disjointness Lemmas -/

public theorem recBuffersAlias_iff_overlap (a aLen b bLen : BitVec 64)
    (ha : a.toNat + aLen.toNat ≤ 2 ^ 64) (hb : b.toNat + bLen.toNat ≤ 2 ^ 64) :
    recBuffersAlias a aLen b bLen = true ↔
      (0 < aLen.toNat ∧ 0 < bLen.toNat ∧
        a.toNat < b.toNat + bLen.toNat ∧ b.toNat < a.toNat + aLen.toNat) := by
  dsimp only [recBuffersAlias]
  by_cases haz : aLen == 0#64
  · simp [haz]; intro h; have : aLen = 0#64 := eq_of_beq haz; subst this; simp at h
  · by_cases hbz : bLen == 0#64
    · simp [haz, hbz]; intro _ h; have : bLen = 0#64 := eq_of_beq hbz; subst this; simp at h
    · have haPos : 0 < aLen.toNat := Nat.pos_of_ne_zero fun h =>
        haz (beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (by simpa using h)))
      have hbPos : 0 < bLen.toNat := Nat.pos_of_ne_zero fun h =>
        hbz (beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (by simpa using h)))
      simp only [haz, hbz, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      by_cases hab : a == b
      · have heq : a = b := eq_of_beq hab; subst heq; simp; omega
      · have hne : a.toNat ≠ b.toNat := fun h => hab (beq_iff_eq.mpr (BitVec.eq_of_toNat_eq h))
        simp only [hab, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : a.ult b
        · have hltN : a.toNat < b.toNat := by simpa [BitVec.ult] using hlt
          rw [ite_eq_left hlt]; simp only [BitVec.ult, decide_eq_true_eq]
          have hsub : (b - a).toNat = b.toNat - a.toNat :=
            BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_lt hltN))
          rw [hsub]; omega
        · have hgtN : b.toNat < a.toNat := by
            simp only [BitVec.ult, decide_eq_true_eq] at hlt; omega
          rw [ite_eq_right hlt]; simp only [BitVec.ult, decide_eq_true_eq]
          have hsub : (a - b).toNat = a.toNat - b.toNat :=
            BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_lt hgtN))
          rw [hsub]; omega

public theorem recBuffersAlias_false_of_sep {a aLen b bLen : BitVec 64}
    {aBs bBs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (haL : aBs.length = aLen.toNat) (hbL : bBs.length = bLen.toNat)
    (hm : (bytes a aBs ⋆ bytes b bBs ⋆ R) m) :
    recBuffersAlias a aLen b bLen = false := by
  dsimp only [recBuffersAlias]
  by_cases haz : aLen == 0#64
  · simp [haz]
  · by_cases hbz : bLen == 0#64
    · simp [haz, hbz]
    · have haPos : 0 < aLen.toNat := Nat.pos_of_ne_zero fun h =>
        haz (beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (by simpa using h)))
      have hbPos : 0 < bLen.toNat := Nat.pos_of_ne_zero fun h =>
        hbz (beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (by simpa using h)))
      obtain ⟨mab, _, _, _, hmab, _⟩ := sep_iff.mp hm
      obtain ⟨ma, mb, _, hdisjAB, hma, hmb⟩ := sep_iff.mp hmab
      dsimp only [bytes] at hma hmb
      have noOverlap : ∀ k, k ∈ aBs.At a → k ∈ bBs.At b → False := fun k hka hkb => by
        rw [← hma, ← hmb] at hdisjAB; rw [eq_empty_iff_forall_not_mem] at hdisjAB
        exact hdisjAB k (by rw [inter_eq, mem_inter_iff]; exact ⟨hka, hkb⟩)
      have hself : ∀ {p : BitVec 64} {xs : List UInt8}, 0 < xs.length → p ∈ xs.At p :=
        fun h => by rw [mem_At_iff]; exact ⟨0, h, by simp⟩
      have hdiff : ∀ {p q : BitVec 64} {xs : List UInt8},
          (q - p).toNat < xs.length → q ∈ xs.At p := fun {p q xs} h => by
        rw [mem_At_iff]; refine ⟨(q - p).toNat, h, ?_⟩
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; apply BitVec.eq_of_toNat_eq; wnf; omega
      simp only [haz, hbz, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      by_cases hab : a == b
      · have heq : a = b := eq_of_beq hab
        exact False.elim (noOverlap a (hself (by omega)) (heq ▸ hself (by omega)))
      · simp only [hab, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : a.ult b
        · simp only [hlt, ↓reduceIte]
          cases hsubB : (b - a).ult aLen with
          | false => rfl
          | true =>
            have hsub : (b - a).toNat < aLen.toNat := by simpa [BitVec.ult] using hsubB
            exact False.elim (noOverlap b (hdiff (by omega)) (hself (by omega)))
        · simp only [hlt, Bool.false_eq_true, ↓reduceIte]
          cases hsubB : (a - b).ult bLen with
          | false => rfl
          | true =>
            have hsub : (a - b).toNat < bLen.toNat := by simpa [BitVec.ult] using hsubB
            exact False.elim (noOverlap a (hself (by omega)) (hdiff (by omega)))

/-- Disjoint separation-logic buffers always satisfy `aeadCheckAliasB = true`. -/
public theorem aeadCheckAliasB_true_of_sep {inPtr inLen outPtr outLen : BitVec 64}
    {inBs outBs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hinL : inBs.length = inLen.toNat) (houtL : outBs.length = outLen.toNat)
    (hm : (bytes inPtr inBs ⋆ bytes outPtr outBs ⋆ R) m) :
    aeadCheckAliasB inPtr inLen outPtr outLen = true := by
  have hrec := recBuffersAlias_false_of_sep hinL houtL hm
  dsimp only [recBuffersAlias] at hrec
  dsimp only [aeadCheckAliasB]
  by_cases h1 : inPtr == outPtr
  · simp [h1]
  · by_cases h2 : inLen == 0#64
    · simp [h2]
    · by_cases h3 : outLen == 0#64
      · simp [h3]
      · simp only [h1, h2, h3, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hrec ⊢
        by_cases hlt : inPtr.ult outPtr
        · simp only [hlt, ↓reduceIte] at hrec ⊢
          simp only [BitVec.ult, decide_eq_false_iff_not] at hrec
          simp only [BitVec.ule, decide_eq_true_eq]; omega
        · simp only [hlt, Bool.false_eq_true, ↓reduceIte] at hrec ⊢
          simp only [BitVec.ult, decide_eq_false_iff_not] at hrec
          simp only [BitVec.ule, decide_eq_true_eq]; omega

/-! ## 5. Uniform `EvpAeadDispatch` Lookup Bridges (`init`, `sealv`, `openv`) -/

public theorem evpAeadDispatch_lookup {ro : RoState} {Ψ : CodeSpecEnv}
    (hAead : EvpAeadDispatch ro Ψ) (c : Tls13Cipher) :
    ∃ (p : BitVec 64) (v : EVP_AEAD) (R_ro : Mem 64 → Prop),
      ro.addr (evpAeadSym c) = some p ∧ p ≠ 0#64 ∧
      (Eq (v.At p) ⋆ R_ro) ro.mem ∧
      (∀ xs m Q X,
        aeadKeyInitSpec ro (xs.1, xs.2.1, xs.2.2.1, BitVec.ofNat 64 c.keyLen, xs.2.2.2.1, ())
          m Q X →
        Ψ v.init [i64, i64, i64, i64] [i32] xs m Q X) ∧
      (∀ (rawCtx iovs noncePtr ad outPtr ptPtr ptLen aadPtr aadLen : BitVec 64)
          (key nonce aadBs ptBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
          (Q : Post [i32]) (X : XPost),
        key.length = c.keyLen → nonce.length = 12 →
        aadBs.length = aadLen.toNat → ptBs.length = ptLen.toNat →
        aadBs.length ≤ AesGcm.gcmMaxAadBytes →
        ptBs.length ≤ 16385 →
        aeadCheckAliasB ptPtr ptLen outPtr (ptLen + 16#64) = true →
        (region outPtr (ptBs.length + 16) ⋆ Eq (aadBs.At aadPtr) ⋆ Eq (ptBs.At ptPtr) ⋆ R) m →
        FramePred R (IovecMem iovs outPtr ptPtr ptLen) →
        FramePred R (IvecMem ad aadPtr aadLen) →
        AeadFrameBytesReadable ro m R rawCtx key →
        AeadFrameBytesReadable ro m R noncePtr nonce →
        (∀ m', (Eq ((Tls13.tls13AeadSeal c key nonce aadBs ptBs).At outPtr) ⋆
            Eq (aadBs.At aadPtr) ⋆ Eq (ptBs.At ptPtr) ⋆ R) m' → Q (1#32, ()) m') →
        Ψ v.sealv [i64, i64, i64, i64, i64, i64] [i32]
          (rawCtx, iovs, 1#64, noncePtr, ad, 1#64, ()) m Q X) ∧
      (∀ (rawCtx iovs noncePtr ad outPtr ctPtr iovLen aadPtr aadLen : BitVec 64)
          (key nonce aadBs ctTag : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
          (Q : Post [i32]) (X : XPost),
        key.length = c.keyLen → nonce.length = 12 →
        16 ≤ iovLen.toNat →
        aadBs.length = aadLen.toNat → ctTag.length = iovLen.toNat →
        aadBs.length ≤ AesGcm.gcmMaxAadBytes →
        iovLen.toNat - 16 ≤ 16688 →
        aeadCheckAliasB ctPtr iovLen outPtr (iovLen - 16#64) = true →
        (region outPtr (iovLen.toNat - 16) ⋆ Eq (aadBs.At aadPtr) ⋆ Eq (ctTag.At ctPtr) ⋆ R) m →
        FramePred R (IovecMem iovs outPtr ctPtr iovLen) →
        FramePred R (IvecMem ad aadPtr aadLen) →
        AeadFrameBytesReadable ro m R rawCtx key →
        AeadFrameBytesReadable ro m R noncePtr nonce →
        (∀ m',
          let op := Tls13.tls13AeadOpen c key nonce aadBs ctTag
          let outBs := match op with
            | some pt => pt
            | none => List.replicate (iovLen.toNat - 16) 0
          (Eq (outBs.At outPtr) ⋆ Eq (aadBs.At aadPtr) ⋆ Eq (ctTag.At ctPtr) ⋆ R) m' →
          Q (if op.isSome then 1#32 else 0#32, ()) m') →
        Ψ v.openv [i64, i64, i64, i64, i64, i64] [i32]
          (rawCtx, iovs, 1#64, noncePtr, ad, 1#64, ()) m Q X) := by
  cases c with
  | aes128GcmSha256 =>
    obtain ⟨⟨p, v, R_ro, hp, hpNe, hro, hInit, hSeal, hOpen⟩, _, _⟩ := hAead
    refine ⟨p, v, R_ro, hp, hpNe, hro, ?_, ?_, ?_⟩
    · rintro ⟨rc, kp, kl, tl, ⟨⟩⟩ m Q X hpre
      exact hInit _ m Q X (by dsimp only [bsslAeadAes128InitSpec]; exact hpre)
    · intro rawCtx iovs noncePtr ad outPtr ptPtr ptLen aadPtr aadLen key nonce aadBs ptBs
        R m Q X hkL hnL haL hpL haMax hpMax hal hm hIov hAd hKey hNonce hQ
      apply hSeal; dsimp only [bsslAeadAes128SealvSpec, aeadGcmSealvSpec]
      rw [ite_eq_right (by decide)]
      refine ⟨outPtr, ptPtr, ptLen, aadPtr, aadLen, key, nonce, hkL, hnL,
        Or.inr (Or.inr (Or.inl ⟨hal, aadBs, ptBs, R, haL, hpL, haMax,
          by unfold AesGcm.gcmMaxPtBytes; omega, hm, hIov, hAd, hKey, hNonce, ?_⟩))⟩
      intro m' hm'; apply hQ m'
      have hEq : aesGcmSealBytes false key nonce aadBs ptBs =
          Tls13.tls13AeadSeal .aes128GcmSha256 key nonce aadBs ptBs := by
        simp [aesGcmSealBytes, AesGcm.aes128GcmSealBytes, Tls13.tls13AeadSeal]
      rwa [← hEq]
    · intro rawCtx iovs noncePtr ad outPtr ctPtr iovLen aadPtr aadLen key nonce aadBs ctTag
        R m Q X hkL hnL hge16 haL hcL haMax hctMax hal hm hIov hAd hKey hNonce hQ
      apply hOpen; dsimp only [bsslAeadAes128OpenvSpec, aeadGcmOpenvSpec]
      rw [ite_eq_right (by decide)]
      have hIovM : ∃ R0, (IovecMem iovs outPtr ctPtr iovLen ⋆ R0) m := by
        rcases sep_iff.mp (by fperm hm :
          (R ⋆ (region outPtr (iovLen.toNat - 16) ⋆ Eq (aadBs.At aadPtr) ⋆ Eq (ctTag.At ctPtr))) m)
          with ⟨mr, mrest, hu, hd, hR, hrest⟩
        obtain ⟨R', hI⟩ := hIov mr hR
        have hcomb : ((IovecMem iovs outPtr ctPtr iovLen ⋆ R') ⋆
            (region outPtr (iovLen.toNat - 16) ⋆ Eq (aadBs.At aadPtr) ⋆ Eq (ctTag.At ctPtr))) m :=
          sep_iff.mpr ⟨mr, mrest, hu, hd, hI, hrest⟩
        exact ⟨_, by fperm hcomb⟩
      obtain ⟨R0, hmIov0⟩ := hIovM
      refine ⟨outPtr, ctPtr, iovLen, R0, hmIov0, ?_⟩
      rw [ite_eq_right (by omega)]
      refine ⟨aadPtr, aadLen, key, nonce, hkL, hnL,
        Or.inr (Or.inr (Or.inl ⟨hal, aadBs, ctTag, R, haL, hcL, haMax,
          by unfold AesGcm.gcmMaxPtBytes; omega, hm, hIov, hAd, hKey, hNonce, ?_⟩))⟩
      intro m' hm'
      have hOpEq : aesGcmOpenBytes false key nonce aadBs (ctTag.take (iovLen.toNat - 16))
            (ctTag.drop (iovLen.toNat - 16)) =
          Tls13.tls13AeadOpen .aes128GcmSha256 key nonce aadBs ctTag := by
        simp [aesGcmOpenBytes, Tls13.tls13AeadOpen, hcL, show ¬ (iovLen.toNat < 16) by omega]
      rw [hOpEq] at hm' ⊢; exact hQ m' hm'
  | aes256GcmSha384 =>
    obtain ⟨_, ⟨p, v, R_ro, hp, hpNe, hro, hInit, hSeal, hOpen⟩, _⟩ := hAead
    refine ⟨p, v, R_ro, hp, hpNe, hro, ?_, ?_, ?_⟩
    · rintro ⟨rc, kp, kl, tl, ⟨⟩⟩ m Q X hpre
      exact hInit _ m Q X (by dsimp only [bsslAeadAes256InitSpec]; exact hpre)
    · intro rawCtx iovs noncePtr ad outPtr ptPtr ptLen aadPtr aadLen key nonce aadBs ptBs
        R m Q X hkL hnL haL hpL haMax hpMax hal hm hIov hAd hKey hNonce hQ
      apply hSeal; dsimp only [bsslAeadAes256SealvSpec, aeadGcmSealvSpec]
      rw [ite_eq_right (by decide)]
      refine ⟨outPtr, ptPtr, ptLen, aadPtr, aadLen, key, nonce, hkL, hnL,
        Or.inr (Or.inr (Or.inl ⟨hal, aadBs, ptBs, R, haL, hpL, haMax,
          by unfold AesGcm.gcmMaxPtBytes; omega, hm, hIov, hAd, hKey, hNonce, ?_⟩))⟩
      intro m' hm'; apply hQ m'
      have hEq : aesGcmSealBytes true key nonce aadBs ptBs =
          Tls13.tls13AeadSeal .aes256GcmSha384 key nonce aadBs ptBs := by
        simp [aesGcmSealBytes, AesGcm.aes256GcmSealBytes, Tls13.tls13AeadSeal]
      rwa [← hEq]
    · intro rawCtx iovs noncePtr ad outPtr ctPtr iovLen aadPtr aadLen key nonce aadBs ctTag
        R m Q X hkL hnL hge16 haL hcL haMax hctMax hal hm hIov hAd hKey hNonce hQ
      apply hOpen; dsimp only [bsslAeadAes256OpenvSpec, aeadGcmOpenvSpec]
      rw [ite_eq_right (by decide)]
      have hIovM : ∃ R0, (IovecMem iovs outPtr ctPtr iovLen ⋆ R0) m := by
        rcases sep_iff.mp (by fperm hm :
          (R ⋆ (region outPtr (iovLen.toNat - 16) ⋆ Eq (aadBs.At aadPtr) ⋆ Eq (ctTag.At ctPtr))) m)
          with ⟨mr, mrest, hu, hd, hR, hrest⟩
        obtain ⟨R', hI⟩ := hIov mr hR
        have hcomb : ((IovecMem iovs outPtr ctPtr iovLen ⋆ R') ⋆
            (region outPtr (iovLen.toNat - 16) ⋆ Eq (aadBs.At aadPtr) ⋆ Eq (ctTag.At ctPtr))) m :=
          sep_iff.mpr ⟨mr, mrest, hu, hd, hI, hrest⟩
        exact ⟨_, by fperm hcomb⟩
      obtain ⟨R0, hmIov0⟩ := hIovM
      refine ⟨outPtr, ctPtr, iovLen, R0, hmIov0, ?_⟩
      rw [ite_eq_right (by omega)]
      refine ⟨aadPtr, aadLen, key, nonce, hkL, hnL,
        Or.inr (Or.inr (Or.inl ⟨hal, aadBs, ctTag, R, haL, hcL, haMax,
          by unfold AesGcm.gcmMaxPtBytes; omega, hm, hIov, hAd, hKey, hNonce, ?_⟩))⟩
      intro m' hm'
      have hOpEq : aesGcmOpenBytes true key nonce aadBs (ctTag.take (iovLen.toNat - 16))
            (ctTag.drop (iovLen.toNat - 16)) =
          Tls13.tls13AeadOpen .aes256GcmSha384 key nonce aadBs ctTag := by
        simp [aesGcmOpenBytes, Tls13.tls13AeadOpen, hcL, show ¬ (iovLen.toNat < 16) by omega]
      rw [hOpEq] at hm' ⊢; exact hQ m' hm'
  | chacha20Poly1305Sha256 =>
    obtain ⟨_, _, ⟨p, v, R_ro, hp, hpNe, hro, hInit, hSeal, hOpen⟩⟩ := hAead
    refine ⟨p, v, R_ro, hp, hpNe, hro, ?_, ?_, ?_⟩
    · rintro ⟨rc, kp, kl, tl, ⟨⟩⟩ m Q X hpre
      exact hInit _ m Q X (by dsimp only [bsslAeadChachaInitSpec]; exact hpre)
    · intro rawCtx iovs noncePtr ad outPtr ptPtr ptLen aadPtr aadLen key nonce aadBs ptBs
        R m Q X hkL hnL haL hpL _ hpMax hal hm hIov hAd hKey hNonce hQ
      apply hSeal; dsimp only [bsslAeadChachaSealvSpec]
      rw [ite_eq_right (by decide)]
      refine ⟨outPtr, ptPtr, ptLen, aadPtr, aadLen, key, nonce, hkL, hnL,
        Or.inr (Or.inr (Or.inl ⟨hal, aadBs, ptBs, R, haL, hpL,
          by unfold ChaChaPoly.aeadMaxPtLen; omega, hm, hIov, hAd, hKey, hNonce, ?_⟩))⟩
      intro m' hm'; exact hQ m' hm'
    · intro rawCtx iovs noncePtr ad outPtr ctPtr iovLen aadPtr aadLen key nonce aadBs ctTag
        R m Q X hkL hnL hge16 haL hcL _ hctMax hal hm hIov hAd hKey hNonce hQ
      apply hOpen; dsimp only [bsslAeadChachaOpenvSpec]
      rw [ite_eq_right (by decide)]
      have hIovM : ∃ R0, (IovecMem iovs outPtr ctPtr iovLen ⋆ R0) m := by
        rcases sep_iff.mp (by fperm hm :
          (R ⋆ (region outPtr (iovLen.toNat - 16) ⋆ Eq (aadBs.At aadPtr) ⋆ Eq (ctTag.At ctPtr))) m)
          with ⟨mr, mrest, hu, hd, hR, hrest⟩
        obtain ⟨R', hI⟩ := hIov mr hR
        have hcomb : ((IovecMem iovs outPtr ctPtr iovLen ⋆ R') ⋆
            (region outPtr (iovLen.toNat - 16) ⋆ Eq (aadBs.At aadPtr) ⋆ Eq (ctTag.At ctPtr))) m :=
          sep_iff.mpr ⟨mr, mrest, hu, hd, hI, hrest⟩
        exact ⟨_, by fperm hcomb⟩
      obtain ⟨R0, hmIov0⟩ := hIovM
      refine ⟨outPtr, ctPtr, iovLen, R0, hmIov0, ?_⟩
      rw [ite_eq_right (by omega)]
      refine ⟨aadPtr, aadLen, key, nonce, hkL, hnL,
        Or.inr (Or.inr (Or.inl ⟨hal, aadBs, ctTag, R, haL, hcL,
          by unfold ChaChaPoly.aeadMaxPtLen; omega, hm, hIov, hAd, hKey, hNonce, ?_⟩))⟩
      intro m' hm'
      have hOpEq : ChaChaPoly.aead_chacha20_poly1305_open key nonce aadBs
            (ctTag.take (iovLen.toNat - 16)) (ctTag.drop (iovLen.toNat - 16)) =
          Tls13.tls13AeadOpen .chacha20Poly1305Sha256 key nonce aadBs ctTag := by
        simp [Tls13.tls13AeadOpen, hcL, show ¬ (iovLen.toNat < 16) by omega]
      rw [hOpEq] at hm' ⊢; exact hQ m' hm'

/-! ## 6. Byte-Access, Nonce XOR, & Loop Helpers (`rec_build_nonce` + CT) -/

public theorem encodeU64BE_eq_u64ToBEBytes (seq : BitVec 64) :
    encodeU64BE seq.toNat = Tls13.u64ToBEBytes (UInt64.ofBitVec seq) := by
  dsimp only [encodeU64BE, Tls13.u64ToBEBytes, UInt64.toNat]
  simp only [Nat.shiftRight_eq_div_pow]

public theorem list_getD_eq_getElem {α : Type} (xs : List α) (i : Nat) (d : α)
    (hi : i < xs.length) : xs.getD i d = xs[i]'hi := by
  simp [List.getD, List.getElem?_eq_getElem hi]

public theorem xorBytes_getElem : ∀ (xs ys : List UInt8) (i : Nat)
    (h1 : i < xs.length) (h2 : i < ys.length) (h3 : i < (ChaChaPoly.xorBytes xs ys).length),
    (ChaChaPoly.xorBytes xs ys)[i]'h3 = xs[i]'h1 ^^^ ys[i]'h2
  | [], _, _, h1, _, _ => absurd h1 (by simp)
  | _, [], _, _, h2, _ => absurd h2 (by simp)
  | _ :: _, _ :: _, 0, _, _, _ => rfl
  | _ :: xs, _ :: ys, i + 1, h1, h2, h3 =>
    xorBytes_getElem xs ys i (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
      (Nat.lt_of_succ_lt_succ h3)

public theorem xor_byte_zext_trunc (a b : BitVec 8) :
    BitVec.setWidth 8 (BitVec.setWidth 32 a ^^^ BitVec.setWidth 32 b) = a ^^^ b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

public theorem list_split_at_idx (xs : List UInt8) (k : Nat) (hk : k < xs.length) :
    xs = xs.take k ++ [xs.getD k 0] ++ xs.drop (k + 1) := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons x tl ih =>
    cases k with
    | zero => rfl
    | succ j =>
      simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      have hj : j < tl.length := by simp only [List.length_cons] at hk; omega
      have hgd : (x :: tl).getD (j + 1) 0 = tl.getD j 0 := rfl
      rw [hgd]; exact congrArg (x :: ·) (ih j hj)

public theorem bytes_focus_u8 {p addr : BitVec 64} {bs : List UInt8} {k : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hk : k < bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (haddr : addr = p + BitVec.ofNat 64 k) (hm : (bytes p bs ⋆ R) m) :
    (cell (t := i8) addr (bs.getD k 0).toBitVec ⋆
      (bytes p (bs.take k) ⋆
       bytes (p + BitVec.ofNat 64 (k + 1)) (bs.drop (k + 1)) ⋆ R)) m := by
  subst haddr
  have hsp : bs = bs.take k ++ ([bs.getD k 0] ++ bs.drop (k + 1)) := by
    simpa [List.append_assoc] using list_split_at_idx bs k hk
  have htL : (bs.take k).length = k := List.length_take_of_le (by omega)
  have hdL : ([bs.getD k 0] ++ bs.drop (k + 1)).length = bs.length - k := by simp; omega
  have h1 : (Eq ((bs.take k).At p) ⋆
      Eq (([bs.getD k 0] ++ bs.drop (k + 1)).At (p + BitVec.ofNat 64 k)) ⋆ R) m := by
    have ha := Mem.At_append_sep (bs.take k) ([bs.getD k 0] ++ bs.drop (k + 1)) p (by omega)
    rw [htL] at ha
    have hm1 : (Eq ((bs.take k ++ ([bs.getD k 0] ++ bs.drop (k + 1))).At p) ⋆ R) m := by
      rw [← hsp]; exact hm
    rw [ha] at hm1; fperm hm1
  have h2 : (Eq ([bs.getD k 0].At (p + BitVec.ofNat 64 k)) ⋆
      Eq ((bs.drop (k + 1)).At (p + BitVec.ofNat 64 (k + 1))) ⋆
      (Eq ((bs.take k).At p) ⋆ R)) m := by
    have ha := Mem.At_append_sep [bs.getD k 0] (bs.drop (k + 1)) (p + BitVec.ofNat 64 k)
      (by simp; omega)
    have hadd : p + BitVec.ofNat 64 k + BitVec.ofNat 64 ([bs.getD k 0] : List UInt8).length =
        p + BitVec.ofNat 64 (k + 1) := by
      simp only [List.length_singleton]; apply BitVec.eq_of_toNat_eq; wnf; omega
    rw [hadd] at ha
    have h1' : (Eq (([bs.getD k 0] ++ bs.drop (k + 1)).At (p + BitVec.ofNat 64 k)) ⋆
        (Eq ((bs.take k).At p) ⋆ R)) m := by fperm h1
    rw [ha] at h1'; fperm h1'
  have hcell : Eq ([bs.getD k 0].At (p + BitVec.ofNat 64 k)) =
      cell (t := i8) (p + BitVec.ofNat 64 k) (bs.getD k 0).toBitVec := by
    rw [cell_i8_eq_bytes, toBytes_1_bv8, UInt8.toNat_toBitVec, UInt8.ofNat_toNat]; rfl
  rw [hcell] at h2
  change (cell (t := i8) (p + BitVec.ofNat 64 k) (bs.getD k 0).toBitVec ⋆
    (Eq ((bs.take k).At p) ⋆ Eq ((bs.drop (k + 1)).At (p + BitVec.ofNat 64 (k + 1))) ⋆ R)) m
  fperm h2

public theorem bytes_load_u8 {p addr : BitVec 64} {bs : List UInt8} {k : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hk : k < bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (haddr : addr = p + BitVec.ofNat 64 k) (hm : (bytes p bs ⋆ R) m) :
    loadVal m i8 addr = some (bs.getD k 0).toBitVec := by
  have hf := bytes_focus_u8 hk hfit haddr hm
  rw [cell_i8_eq_bytes] at hf
  have hv := loadVal_toBytes_bits (by decide : (Ty.bits 8).bytes ≤ 2 ^ 64) hf
  simpa [BitVec.ofInt_toInt] using hv

public theorem bytes_store_u8 {p addr : BitVec 64} {bs : List UInt8} {k : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (v : BitVec 8)
    (hk : k < bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (haddr : addr = p + BitVec.ofNat 64 k) (hm : (bytes p bs ⋆ R) m) :
    storeOk m i8 addr ∧
    (bytes p (bs.take k ++ [UInt8.ofBitVec v] ++ bs.drop (k + 1)) ⋆ R)
      (storeMem m i8 addr v) := by
  subst haddr
  have hf := bytes_focus_u8 hk hfit rfl hm
  obtain ⟨hst, hmSt⟩ := store_cell (t := i8) v (by decide) hf
  refine ⟨hst, ?_⟩
  rw [cell_i8_eq_bytes, toBytes_1_bv8] at hmSt
  have hofNat : UInt8.ofNat v.toNat = UInt8.ofBitVec v := by
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; simp
  rw [hofNat] at hmSt
  have h1 : (Eq (([UInt8.ofBitVec v] ++ bs.drop (k + 1)).At (p + BitVec.ofNat 64 k)) ⋆
      (Eq ((bs.take k).At p) ⋆ R)) (storeMem m i8 (p + BitVec.ofNat 64 k) v) := by
    have ha := Mem.At_append_sep [UInt8.ofBitVec v] (bs.drop (k + 1)) (p + BitVec.ofNat 64 k)
      (by simp; omega)
    have hadd : p + BitVec.ofNat 64 k + BitVec.ofNat 64 ([UInt8.ofBitVec v] : List UInt8).length =
        p + BitVec.ofNat 64 (k + 1) := by
      simp only [List.length_singleton]; apply BitVec.eq_of_toNat_eq; wnf; omega
    rw [hadd] at ha
    have hmSt' : ((Eq ([UInt8.ofBitVec v].At (p + BitVec.ofNat 64 k)) ⋆
        Eq ((bs.drop (k + 1)).At (p + BitVec.ofNat 64 (k + 1)))) ⋆
        (Eq ((bs.take k).At p) ⋆ R)) (storeMem m i8 (p + BitVec.ofNat 64 k) v) := by
      change (Eq ([UInt8.ofBitVec v].At (p + BitVec.ofNat 64 k)) ⋆
        (Eq ((bs.take k).At p) ⋆
          Eq ((bs.drop (k + 1)).At (p + BitVec.ofNat 64 (k + 1))) ⋆ R)) _ at hmSt
      fperm hmSt
    rw [← ha] at hmSt'; exact hmSt'
  have htL : (bs.take k).length = k := List.length_take_of_le (by omega)
  have ha := Mem.At_append_sep (bs.take k) ([UInt8.ofBitVec v] ++ bs.drop (k + 1)) p
    (by simp; omega)
  rw [htL] at ha
  have h1' : ((Eq ((bs.take k).At p) ⋆
      Eq (([UInt8.ofBitVec v] ++ bs.drop (k + 1)).At (p + BitVec.ofNat 64 k))) ⋆ R)
      (storeMem m i8 (p + BitVec.ofNat 64 k) v) := by fperm h1
  rw [← ha] at h1'; simpa [bytes, List.append_assoc] using h1'

public theorem nonce_xor_step (fixedBs seqBs : List UInt8) (k : Nat)
    (hf : fixedBs.length = 12) (_hs : seqBs.length = 8) (hk : k < 8) :
    let cur := fixedBs.take 4 ++
      (List.range k).map (fun j => fixedBs.getD (4 + j) 0 ^^^ seqBs.getD j 0) ++
      fixedBs.drop (4 + k)
    let next := fixedBs.take 4 ++
      (List.range (k + 1)).map (fun j => fixedBs.getD (4 + j) 0 ^^^ seqBs.getD j 0) ++
      fixedBs.drop (4 + (k + 1))
    cur.take (4 + k) ++ [cur.getD (4 + k) 0 ^^^ seqBs.getD k 0] ++ cur.drop (4 + k + 1) =
      next := by
  intro cur next
  have hprefLen : (fixedBs.take 4 ++
      (List.range k).map (fun j => fixedBs.getD (4 + j) 0 ^^^ seqBs.getD j 0)).length = 4 + k := by
    simp [hf]
  have hcurTake : cur.take (4 + k) =
      fixedBs.take 4 ++
      (List.range k).map (fun j => fixedBs.getD (4 + j) 0 ^^^ seqBs.getD j 0) := by
    dsimp only [cur]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hcurDrop : cur.drop (4 + k) = fixedBs.drop (4 + k) := by
    dsimp only [cur]
    rw [List.drop_append, hprefLen, Nat.sub_self, List.drop_zero,
      List.drop_of_length_le (by omega), List.nil_append]
  have hcurDrop1 : cur.drop (4 + k + 1) = fixedBs.drop (4 + (k + 1)) := by
    rw [show 4 + k + 1 = (4 + k) + 1 from rfl, ← List.drop_drop, hcurDrop, List.drop_drop,
      show 4 + k + 1 = 4 + (k + 1) by omega]
  have hcurAt : cur.getD (4 + k) 0 = fixedBs.getD (4 + k) 0 := by
    have hlt : 4 + k < cur.length := by dsimp only [cur]; simp [hf]; omega
    have hltf : 4 + k < fixedBs.length := by omega
    rw [list_getD_eq_getElem _ _ _ hlt, list_getD_eq_getElem _ _ _ hltf]
    have hhd : (cur.drop (4 + k))[0]'(by simp [hcurDrop, hf]; omega) = cur[4 + k]'hlt := by simp
    have hhd2 : (fixedBs.drop (4 + k))[0]'(by simp [hf]; omega) = fixedBs[4 + k]'hltf := by simp
    rw [← hhd, ← hhd2]; congr 1
  rw [hcurTake, hcurDrop1, hcurAt]
  dsimp only [next]; rw [List.range_succ, List.map_append, List.map_singleton]
  simp only [List.append_assoc]

public theorem nonce_xor_final (fixedBs : List UInt8) (seq : UInt64) (hf : fixedBs.length = 12) :
    fixedBs.take 4 ++
      (List.range 8).map (fun j => fixedBs.getD (4 + j) 0 ^^^ (Tls13.u64ToBEBytes seq).getD j 0) ++
      fixedBs.drop 12 =
    Tls13.tls13RecordNonce fixedBs seq := by
  have hdrop : fixedBs.drop 12 = [] := List.drop_eq_nil_of_le (by omega)
  rw [hdrop, List.append_nil]
  have hseqLen : (Tls13.u64ToBEBytes seq).length = 8 := rfl
  have hlenR : (Tls13.tls13RecordNonce fixedBs seq).length = 12 :=
    Tls13.tls13RecordNonce_length fixedBs seq hf
  have hlenL : (fixedBs.take 4 ++
      (List.range 8).map
        (fun j => fixedBs.getD (4 + j) 0 ^^^ (Tls13.u64ToBEBytes seq).getD j 0)).length = 12 := by
    simp [hf]
  apply List.ext_getElem (by omega)
  intro i hi1 hi2
  have hi12 : i < 12 := by omega
  have hpad : (List.replicate 4 (0 : UInt8) ++ Tls13.u64ToBEBytes seq).length = 12 := by
    simp [hseqLen]
  have hzip : (Tls13.tls13RecordNonce fixedBs seq)[i]'hi2 =
      fixedBs[i]'(by omega) ^^^
        (List.replicate 4 (0 : UInt8) ++ Tls13.u64ToBEBytes seq)[i]'(by omega) :=
    xorBytes_getElem fixedBs (List.replicate 4 0 ++ Tls13.u64ToBEBytes seq) i
      (by omega) (by omega) hi2
  rw [hzip]
  by_cases h4 : i < 4
  · rw [List.getElem_append_left (by simp [hf]; omega), List.getElem_take]
    rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
    exact UInt8.xor_zero.symm
  · have hi4 : 4 ≤ i := by omega
    have hidx : i - 4 < 8 := by omega
    rw [List.getElem_append_right (by simp [hf]; omega)]
    simp only [List.length_take, hf, show min 4 12 = 4 from rfl, List.getElem_map,
      List.getElem_range]
    rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_replicate]
    have h1 : fixedBs.getD (4 + (i - 4)) 0 = fixedBs[i]'(by omega) := by
      rw [show 4 + (i - 4) = i by omega, list_getD_eq_getElem _ _ _ (by omega)]
    have h2 : (Tls13.u64ToBEBytes seq).getD (i - 4) 0 =
        (Tls13.u64ToBEBytes seq)[i - 4]'(by omega) :=
      list_getD_eq_getElem _ _ _ (by omega)
    rw [h1, h2]

public theorem aead_wpRoInd_loop1 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs ts : List Ty} {Q : Post rs} {X : XPost}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs} {m : Mem 64}
    (Inv : Nat → Tup Val ts → Mem 64 → Prop)
    (hstep : ∀ (J : Cont ts) (n : Nat) (xs : Tup Val ts) (ml : Mem 64),
      (∀ n' xs' m', n' < n → Inv n' xs' m' → J xs' m') →
      Inv n xs ml → wpRoInd ro Γ Ψ Q X (Blocks.get (bodies (J, ())) .here xs) ml)
    (hentry : ∀ J : Cont ts,
      (∀ n xs ml, Inv n xs ml → J xs ml) → wpRoInd ro Γ Ψ Q X (entry (J, ())) m) :
    wpRoInd ro Γ Ψ Q X (.group (sig := [ts]) bodies entry) m := by
  dsimp only [wpRoInd]; intro ⟨J, ⟨⟩⟩ hc
  have hcb : ∀ xs ml, wpRoInd ro Γ Ψ Q X (Blocks.get (bodies (J, ())) .here xs) ml → J xs ml := by
    generalize hb : bodies (J, ()) = bs at hc ⊢
    cases bs with | cons _ _ => exact hc.1
  have hrec : ∀ n xs ml, Inv n xs ml → J xs ml := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      intro xs ml hi
      exact hcb xs ml (hstep J n xs ml (fun n' xs' m' hlt => ih n' hlt xs' m') hi)
  exact hentry J hrec

public theorem wpCtAlloc_loop_group {prof : CT.DoitProfile} {Γ : WpEnvG CT.AllocWorld}
    {rs ts : List Ty} {Q : PostG CT.AllocWorld rs} {X : XPostG CT.AllocWorld}
    {bodies : Tup (ContG CT.AllocWorld) [ts] → Blocks Val (ContG CT.AllocWorld) rs [ts]}
    {entry : Tup (ContG CT.AllocWorld) [ts] → Expr Val (ContG CT.AllocWorld) rs}
    {m : Mem 64} {w : CT.AllocWorld}
    (Inv : Nat → Tup Val ts → Mem 64 → CT.AllocWorld → Prop)
    (hstep : ∀ (J : ContG CT.AllocWorld ts) (n : Nat) (xs : Tup Val ts) (ml : Mem 64)
      (wl : CT.AllocWorld),
      (∀ n' xs' m' w', n' < n → Inv n' xs' m' w' → J xs' m' w') →
      Inv n xs ml wl →
      wpGen (ObsSem.ctAlloc prof) Γ Q X (Blocks.get (bodies (J, ())) .here xs) ml wl)
    (hentry : ∀ J : ContG CT.AllocWorld ts,
      (∀ n xs ml wl, Inv n xs ml wl → J xs ml wl) →
      wpGen (ObsSem.ctAlloc prof) Γ Q X (entry (J, ())) m w) :
    wpGen (ObsSem.ctAlloc prof) Γ Q X (.group (sig := [ts]) bodies entry) m w := by
  dsimp only [wpGen]; intro ⟨J, ⟨⟩⟩ hc
  have hcb : ∀ xs ml wl,
      wpGen (ObsSem.ctAlloc prof) Γ Q X (Blocks.get (bodies (J, ())) .here xs) ml wl →
      J xs ml wl := by
    generalize hb : bodies (J, ()) = bs at hc ⊢
    cases bs with | cons _ _ => exact hc.1
  have hrec : ∀ n xs ml wl, Inv n xs ml wl → J xs ml wl := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      intro xs ml wl hi
      exact hcb xs ml wl (hstep J n xs ml wl (fun n' xs' m' w' hlt => ih n' hlt xs' m' w') hi)
  exact hentry J hrec

#assert_std3 sext0_mul8_add
#assert_std3 sext0_add
#assert_std3 replicate_8n_eq_c0Arr_u64
#assert_std3 replicate_n_eq_c0Arr_u8
#assert_std3 c0ScalarToBytes_1_8_eq
#assert_std3 aeadStateBytes_length
#assert_std3 aeadStateMem_eq_bytes
#assert_std3 c0ArrToBytes_aeadStateWords
#assert_std3 ssl_aead_ctx_split_state
#assert_std3 aead_wpRoInd_call_m
#assert_std3 aead_wpRoInd_callInd_m
#assert_std3 aead_sep_carry_ro_disj
#assert_std3 aead_bytes_inter_ro_of_same_len
#assert_std3 frameBytesReadable_lift
#assert_std3 frameBytesReadable_lift_same
#assert_std3 recBuffersAlias_iff_overlap
#assert_std3 recBuffersAlias_false_of_sep
#assert_std3 aeadCheckAliasB_true_of_sep
#assert_std3 evpAeadDispatch_lookup
#assert_std3 encodeU64BE_eq_u64ToBEBytes
#assert_std3 list_getD_eq_getElem
#assert_std3 xorBytes_getElem
#assert_std3 xor_byte_zext_trunc
#assert_std3 list_split_at_idx
#assert_std3 bytes_focus_u8
#assert_std3 bytes_load_u8
#assert_std3 bytes_store_u8
#assert_std3 nonce_xor_step
#assert_std3 nonce_xor_final
#assert_std3 aead_wpRoInd_loop1
#assert_std3 wpCtAlloc_loop_group

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslAeadCtx
