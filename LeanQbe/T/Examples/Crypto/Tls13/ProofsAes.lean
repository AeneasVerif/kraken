/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Tls13.ProofsCore
public import LeanQbe.T.Examples.Crypto.Tls13.Aes256Record
public import LeanQbe.T.Examples.Crypto.AesGcm.Functional
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.WfLemmas
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.OpsLemmas

/-!
# Verified TLS 1.3 `AES-128-GCM` & `AES-256-GCM` Record-Layer Proofs (`Tls13.ProofsAes`)

Arch-free (`0` ISA imports, `<= std3`) verification of both AES-GCM TLS 1.3 record modules:
1. `Fn.Wf`, `checkAcyclic`, and static DOIT safety for `tls13RecordAes256Mod`.
2. Complete functional WP proofs (`tls13RecordSealAes128_wp`, `tls13RecordOpenAes128_wp`) and
   closed `ModuleOk tls13RecordAesEnv tls13RecordAesMod` (`25` functions).
3. Complete functional WP proofs (`tls13RecordSealAes256_wp`, `tls13RecordOpenAes256_wp`) and
   closed `ModuleOk tls13RecordAes256Env tls13RecordAes256Mod` (`25` functions).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.Tls13

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.SemExt
open LeanQbe.T.Examples.Crypto

/-! ## 1. `Aes256Record` Well-Formedness, Acyclicity, & Static DOIT Safety -/

public theorem tls13RecordSealAes256_wf : Fn.Wf tls13RecordSealAes256Fn := by t_wf_reify
public theorem tls13RecordOpenAes256_wf : Fn.Wf tls13RecordOpenAes256Fn := by t_wf_reify
public theorem tls13RecordAes256Mod_acyclic :
    tls13RecordAes256Mod.checkAcyclic = true := by t_kernel_rfl
public theorem tls13RecordAes256Mod_doitSafe :
    tls13RecordAes256Mod.fns.all fnIsDoitSafe = true := by t_kernel_rfl

/-! ## 2. Shared Memory, BitVec, & Combinator WP Helpers -/

private theorem list_split_mem {α : Type _} {x : α} :
    ∀ {xs : List α}, x ∈ xs → ∃ pre post, xs = pre ++ x :: post
  | [], h => nomatch h
  | y :: ys, h => match List.mem_cons.mp h with
    | Or.inl rfl => ⟨[], ys, rfl⟩
    | Or.inr hy =>
      let ⟨pre, post, heq⟩ := list_split_mem hy; ⟨y :: pre, post, congrArg (y :: ·) heq⟩
private theorem moduleOk_fn_wf {Γ : Env} {M : Module} (hM : ModuleOk Γ M)
    {fn : Fn} (hmem : fn ∈ M.fns) : fn.Wf := by
  obtain ⟨pre, post, hsplit⟩ := list_split_mem hmem; exact (hM.fnsOk pre fn post hsplit).1
private theorem moduleOk_fn_wp {Γ₀ Γ₁ : Env} {M : Module} (hM : ModuleOk Γ₀ M)
    (hΓ : ∀ g as bs xs m P E, Γ₀ g as bs xs m P E → Γ₁ g as bs xs m P E)
    {fn : Fn} (hmem : fn ∈ M.fns)
    (hEq : ∀ xs m Q X, Γ₁ fn.name fn.as fn.rs xs m Q X → Γ₀ fn.name fn.as fn.rs xs m Q X) :
    ∀ xs m Q X, Γ₁ fn.name fn.as fn.rs xs m Q X → Func.wp Γ₁ fn.body xs m Q X := by
  obtain ⟨pre, post, hsplit⟩ := list_split_mem hmem; intro xs m Q X hspec
  exact wp_env_mono hΓ _ m ((hM.fnsOk pre fn post hsplit).2.2 xs m Q X (hEq xs m Q X hspec))
private theorem bytes_to_reg {a : BitVec 64} {bs : List UInt8} {n : Nat}
    (hn : bs.length = n) : ∀ f, Eq (bs.At a) f → region a n f := fun _ hf => ⟨bs, hn, hf.symm⟩
private theorem rep0_to_reg {a : BitVec 64} {n : Nat} :
    ∀ f, Eq ((List.replicate n (0 : UInt8)).At a) f → region a n f :=
  bytes_to_reg List.length_replicate
private theorem eq_append_off {base : BitVec 64} {off : Nat} {a b : List UInt8}
    (ha : a.length = off) (hfit : a.length + b.length ≤ 2 ^ 64) :
    (Eq (a.At base) ⋆ Eq (b.At (base + BitVec.ofNat 64 off))) = Eq ((a ++ b).At base) := by
  rw [eq_append_At base a b hfit, ha]
private theorem bv64_setWidth8_eq (v : BitVec 64) :
    v.setWidth 8 = (UInt8.ofNat (v.toNat % 256)).toBitVec := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, UInt8.toNat_ofNat']
private theorem split_keyIv {key_iv : BitVec 64} {klen : Nat} {keyIvBs : List UInt8}
    (hkivL : keyIvBs.length = klen + 12) (hfit : klen + 12 ≤ 2 ^ 64) :
    Eq (keyIvBs.At key_iv) =
      (Eq ((keyIvBs.take klen).At key_iv) ⋆
        Eq ((keyIvBs.drop klen).At (key_iv + BitVec.ofNat 64 klen))) := by
  conv => lhs; rw [← List.take_append_drop klen keyIvBs]
  rw [eq_append_At key_iv (keyIvBs.take klen) (keyIvBs.drop klen)
    (by rw [List.length_take_of_le (by omega), List.length_drop, hkivL]; omega),
    List.length_take_of_le (by omega)]
private theorem copyAeadKeyK_false_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {dst src : BitVec 64} {keyBs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont rs} (hkey : keyBs.length = 16)
    (hm : (region dst 16 ⋆ Eq (keyBs.At src) ⋆ R) m)
    (hk : ∀ m', (Eq (keyBs.At dst) ⋆ Eq (keyBs.At src) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (copyAeadKeyK false dst src k) m := by
  obtain ⟨kws, hkL, hkBytes, hEqS⟩ := HmacHkdf.bs_to_array64 (p := src) (k := 2) (by decide) hkey
  rcases kws with _ | ⟨k0, _ | ⟨k1, _ | _⟩⟩ <;> simp at hkL; rw [hEqS] at hm
  have hmD := sep_mono (fun _ hf => region_to_array64 2 (by decide) hf)
    (sep_ac hm : (region dst 16 ⋆ (array64 src [k0, k1] ⋆ R)) m)
  rw [sep_ex_l] at hmD; obtain ⟨dws, hmD⟩ := hmD; rw [sep_pure_l] at hmD; obtain ⟨hdL, hm0⟩ := hmD
  rcases dws with _ | ⟨d0, _ | ⟨d1, _ | _⟩⟩ <;> simp at hdL
  have hmS : (array64 src [k0, k1] ⋆ (array64 dst [d0, d1] ⋆ R)) m := sep_ac hm0
  unfold copyAeadKeyK; t_wp_unfold
  obtain ⟨ok0, hm1⟩ := store_array64 (i := 0) k0 (by simp) hm0
  rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] at ok0 hm1
  obtain ⟨ok1, hm2⟩ := store_array64 (i := 1) k1 (by simp) hm1
  refine ⟨k0, by simpa using loadVal_array64 (i := 0) (by simp) hmS,
    k1, by simpa using loadVal_array64 (i := 1) (by simp) hmS, ok0, ok1, ?_⟩
  have hm2' : (array64 dst [k0, k1] ⋆ array64 src [k0, k1] ⋆ R) _ := sep_ac hm2
  rw [HmacHkdf.array64_eq_bytesOf_At dst _ (by simp), hkBytes, ← hEqS] at hm2'; exact hk _ hm2'
private theorem copyAeadKeyK_true_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {dst src : BitVec 64} {keyBs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont rs} (hkey : keyBs.length = 32)
    (hm : (region dst 32 ⋆ Eq (keyBs.At src) ⋆ R) m)
    (hk : ∀ m', (Eq (keyBs.At dst) ⋆ Eq (keyBs.At src) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (copyAeadKeyK true dst src k) m := by
  obtain ⟨kws, hkL, hkBytes, hEqS⟩ := HmacHkdf.bs_to_array64 (p := src) (k := 4) (by decide) hkey
  rcases kws with _ | ⟨k0, _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, _ | _⟩⟩⟩⟩ <;> simp at hkL; rw [hEqS] at hm
  have hmD := sep_mono (fun _ hf => region_to_array64 4 (by decide) hf)
    (sep_ac hm : (region dst 32 ⋆ (array64 src [k0, k1, k2, k3] ⋆ R)) m)
  rw [sep_ex_l] at hmD; obtain ⟨dws, hmD⟩ := hmD; rw [sep_pure_l] at hmD; obtain ⟨hdL, hm0⟩ := hmD
  rcases dws with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, _ | ⟨d3, _ | _⟩⟩⟩⟩ <;> simp at hdL
  have hmS : (array64 src [k0, k1, k2, k3] ⋆ (array64 dst [d0, d1, d2, d3] ⋆ R)) m := sep_ac hm0
  unfold copyAeadKeyK; t_wp_unfold
  obtain ⟨ok2, hm1⟩ := store_array64 (i := 2) k2 (by simp) hm0
  obtain ⟨ok3, hm2⟩ := store_array64 (i := 3) k3 (by simp) hm1
  have hmS2 : (array64 src [k0, k1, k2, k3] ⋆ (array64 dst [d0, d1, k2, k3] ⋆ R)) _ := sep_ac hm2
  obtain ⟨ok0, hm3⟩ := store_array64 (i := 0) k0 (by simp) hm2
  rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] at ok0 hm3
  obtain ⟨ok1, hm4⟩ := store_array64 (i := 1) k1 (by simp) hm3
  refine ⟨k2, by simpa using loadVal_array64 (i := 2) (by simp) hmS,
    k3, by simpa using loadVal_array64 (i := 3) (by simp) hmS, ok2, ok3,
    k0, by simpa using loadVal_array64 (i := 0) (by simp) hmS2,
    k1, by simpa using loadVal_array64 (i := 1) (by simp) hmS2, ok0, ok1, ?_⟩
  have hm4' : (array64 dst [k0, k1, k2, k3] ⋆ array64 src [k0, k1, k2, k3] ⋆ R) _ := sep_ac hm4
  rw [HmacHkdf.array64_eq_bytesOf_At dst _ (by simp), hkBytes, ← hEqS] at hm4'; exact hk _ hm4'
private theorem copyBytesInlineK_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {dst src len : BitVec 64} {sbs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont rs} (hle : len.toNat ≤ sbs.length) (hsFit : sbs.length ≤ 2 ^ 64)
    (hm : (region dst len.toNat ⋆ Eq (sbs.At src) ⋆ R) m)
    (hk : ∀ m', (Eq ((sbs.take len.toNat).At dst) ⋆ Eq (sbs.At src) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (copyBytesInlineK dst src len k) m := by
  have hlenFit : len.toNat ≤ 2 ^ 64 := Nat.le_of_lt len.isLt; unfold copyBytesInlineK
  refine wp_join_group
    (fun () mEnd => (Eq ((sbs.take len.toNat).At dst) ⋆ Eq (sbs.At src) ⋆ R) mEnd)
    (fun _ () mEnd hEnd => by dsimp only [Blocks.get_here]; exact hk mEnd hEnd)
    fun Jdone hJdone => ?_
  t_wp_unfold; by_cases h0 : len = 0#64
  · subst h0; refine ⟨fun hne => absurd rfl hne, fun _ => ?_⟩
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, region_zero] at hm; refine hJdone () m ?_
    rw [show (0#64).toNat = 0 from rfl, List.take_zero, ← eq_nil_At dst]; exact hm
  · have hpos : 0 < len.toNat := by
      have : len.toNat ≠ 0 := fun hz => h0 (BitVec.eq_of_toNat_eq (by simpa using hz)); omega
    obtain ⟨dbs0, hdbs0Len, hm0⟩ :=
      region_sep_elim (sep_ac hm : (region dst len.toNat ⋆ (Eq (sbs.At src) ⋆ R)) m)
    refine ⟨fun _ => ?_, fun heq => absurd heq h0⟩
    refine wp_loop_break_group
      (fun () mEnd => (Eq ((sbs.take len.toNat).At dst) ⋆ Eq (sbs.At src) ⋆ R) mEnd)
      (fun rem (iv, ()) mL => ∃ i : Nat, i < len.toNat ∧ rem = len.toNat - i ∧
        iv = BitVec.ofNat 64 i ∧ (Eq ((sbs.take i ++ dbs0.drop i).At dst) ⋆ Eq (sbs.At src) ⋆ R) mL)
      (fun _ () mEnd hEnd => by
        dsimp only [Blocks.get_here]; t_wp_unfold; exact hJdone () mEnd hEnd)
      ?_ (fun _ L _ hL => by
        t_wp_unfold; exact hL len.toNat (0#64, ()) m
          ⟨0, hpos, by omega, rfl, by simpa using (sep_ac hm0)⟩)
    rintro B L rem ⟨iv, ⟨⟩⟩ mL hB hL ⟨i, hilt, hrem, rfl, hmL⟩
    dsimp only [Blocks.get_here]; t_wp_unfold; have his : i < sbs.length := by omega
    have hmSrc : (Eq (sbs.At src) ⋆ (Eq ((sbs.take i ++ dbs0.drop i).At dst) ⋆ R)) mL := sep_ac hmL
    have hmDst : (Eq ((sbs.take i ++ dbs0.drop i).At dst) ⋆ (Eq (sbs.At src) ⋆ R)) mL := sep_ac hmL
    refine ⟨BitVec.ofNat 8 sbs[i].toNat, loadu8_At his hsFit hmSrc, ?_⟩
    have hcurLen : (sbs.take i ++ dbs0.drop i).length = len.toNat := by
      rw [List.length_append, List.length_take_of_le (Nat.le_of_lt his), List.length_drop,
        hdbs0Len]; omega
    obtain ⟨hok, hmNext0⟩ := HmacHkdf.store_u8_At (i := i) (BitVec.ofNat 8 sbs[i].toNat)
      (by rw [hcurLen]; exact hilt) (by rw [hcurLen]; exact hlenFit) hmDst
    have hmNext : (Eq (((sbs.take i ++ dbs0.drop i).set i
        (UInt8.ofBitVec (BitVec.ofNat 8 sbs[i].toNat))).At dst) ⋆ Eq (sbs.At src) ⋆ R) _ :=
      sep_ac hmNext0
    rw [show UInt8.ofBitVec (BitVec.ofNat 8 sbs[i].toNat) = sbs[i] from
        UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt sbs[i].toNat_lt)),
      HmacHkdf.copy_set_step dbs0 sbs i his (by omega)] at hmNext
    rw [HmacHkdf.add_u64_nat i (c := 1) 1 (by omega),
      HmacHkdf.bv64_ult_const_decide (i + 1) (k := len.toNat) len (by omega) rfl]
    refine ⟨hok, fun hlt => hL (len.toNat - (i + 1)) _ _ (by have := of_decide_eq_true hlt; omega)
        ⟨i + 1, of_decide_eq_true hlt, rfl, rfl, hmNext⟩, fun hge => ?_⟩
    have heq : i + 1 = len.toNat := by have := of_decide_eq_false hge; omega
    rw [heq, List.drop_of_length_le (by omega), List.append_nil] at hmNext; exact hB () _ hmNext
private theorem stepAad_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hAad : ∀ xs m Q X, tls13BuildRecordAadSpec xs m Q X →
      Γ "tls13_build_record_aad" [i64, i64] [] xs m Q X)
    {out5 : BitVec 64} {lenArg : Arg Val i64} {n : Nat} {R : Mem 64 → Prop}
    {k : Tup Val [] → Expr Val Cont rs}
    (hn : lenArg.val.toNat = n) (hm : (region out5 5 ⋆ R) m)
    (hk : ∀ m', (Eq ((tls13RecordAad n).At out5) ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "tls13_build_record_aad" (as := [i64, i64]) (bs := [])
      (.var out5, lenArg, ()) k) m :=
  HmacHkdf.stepCall (fun () m' => (Eq ((tls13RecordAad n).At out5) ⋆ R) m')
    (hAad _ m _ X ⟨R, hm, fun _ h => by rwa [hn] at h⟩) (fun () => hk)
private theorem stepNonce_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hNonce : ∀ xs m Q X, tls13MakeNonceSpec xs m Q X →
      Γ "tls13_make_nonce" [i64, i64, i64] [] xs m Q X)
    {out12 iv12 seq : BitVec 64} {ivBs : List UInt8} {R : Mem 64 → Prop}
    {k : Tup Val [] → Expr Val Cont rs}
    (hiv : ivBs.length = 12) (hm : (region out12 12 ⋆ Eq (ivBs.At iv12) ⋆ R) m)
    (hk : ∀ m', (Eq ((tls13RecordNonce ivBs (UInt64.ofBitVec seq)).At out12) ⋆
      Eq (ivBs.At iv12) ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "tls13_make_nonce" (as := [i64, i64, i64]) (bs := [])
      (.var out12, .var iv12, .var seq, ()) k) m :=
  HmacHkdf.stepCall (fun () m' => (Eq ((tls13RecordNonce ivBs (UInt64.ofBitVec seq)).At out12) ⋆
      Eq (ivBs.At iv12) ⋆ R) m') (hNonce _ m _ X ⟨ivBs, R, hiv, hm, fun _ h => h⟩) (fun () => hk)
private theorem stepGcmMemzero_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hZero : ∀ xs m Q X, AesGcm.gcmMemzeroSpec xs m Q X →
      Γ "gcm_memzero" [i64, i64] [] xs m Q X)
    {buf : BitVec 64} {lenArg : Arg Val i64} {bs : List UInt8} {n : Nat} {R : Mem 64 → Prop}
    {k : Tup Val [] → Expr Val Cont rs}
    (hfit : bs.length < 2 ^ 64) (hbl : bs.length = n) (hn : lenArg.val = BitVec.ofNat 64 n)
    (hm : (Eq (bs.At buf) ⋆ R) m)
    (hk : ∀ m', (Eq ((List.replicate n 0).At buf) ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "gcm_memzero" (as := [i64, i64]) (bs := []) (.var buf, lenArg, ()) k) m :=
  HmacHkdf.stepCall (fun () m' => (Eq ((List.replicate n 0).At buf) ⋆ R) m')
    (hZero _ m _ X ⟨bs, R, hfit, hbl ▸ hn, hm, fun _ h => by rwa [hbl] at h⟩) (fun () => hk)
private theorem bv8_or_eq_zero_iff (a b : BitVec 8) : (a ||| b) = 0#8 ↔ a = 0#8 ∧ b = 0#8 :=
  ⟨fun h => ⟨BitVec.eq_of_getLsbD_eq fun i _ => by
      have := congrArg (·.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this
      rw [BitVec.getLsbD_zero]; exact this.1,
    BitVec.eq_of_getLsbD_eq fun i _ => by
      have := congrArg (·.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this
      rw [BitVec.getLsbD_zero]; exact this.2⟩, fun ⟨h1, h2⟩ => by subst h1 h2; rfl⟩
private theorem bv8_xor_eq_zero_iff (a b : BitVec 8) : (a ^^^ b) = 0#8 ↔ a = b :=
  ⟨fun h => by simpa [BitVec.xor_assoc] using congrArg (· ^^^ b) h, fun h => h ▸ BitVec.xor_self⟩
private theorem bv8_or5_xor_eq_zero_iff {xs ys : List UInt8}
    (hx : xs.length = 5) (hy : ys.length = 5) :
    ((BitVec.ofNat 8 (xs[0]'(by omega)).toNat ^^^ BitVec.ofNat 8 (ys[0]'(by omega)).toNat) |||
     (BitVec.ofNat 8 (xs[1]'(by omega)).toNat ^^^ BitVec.ofNat 8 (ys[1]'(by omega)).toNat) |||
     ((BitVec.ofNat 8 (xs[2]'(by omega)).toNat ^^^ BitVec.ofNat 8 (ys[2]'(by omega)).toNat) |||
      (BitVec.ofNat 8 (xs[3]'(by omega)).toNat ^^^ BitVec.ofNat 8 (ys[3]'(by omega)).toNat)) |||
     (BitVec.ofNat 8 (xs[4]'(by omega)).toNat ^^^ BitVec.ofNat 8 (ys[4]'(by omega)).toNat)) = 0#8 ↔
    xs = ys := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | _⟩⟩⟩⟩⟩ <;> simp at hx
  rcases ys with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | _⟩⟩⟩⟩⟩ <;> simp at hy
  have hb : ∀ u : UInt8, BitVec.ofNat 8 u.toNat = u.toBitVec :=
    fun u => BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt u.toNat_lt)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, hb, bv8_or_eq_zero_iff,
    bv8_xor_eq_zero_iff, UInt8.toBitVec_inj, List.cons.injEq, and_true, and_assoc]
private theorem tls13UnpadInnerPlaintext_eq_none_iff :
    ∀ (bs : List UInt8), tls13UnpadInnerPlaintext bs = none → bs = List.replicate bs.length 0
  | [], _ => rfl
  | b :: rest, h => by
    dsimp only [tls13UnpadInnerPlaintext] at h; cases hr : tls13UnpadInnerPlaintext rest with
    | some _ => rw [hr] at h; cases h
    | none =>
      rw [hr] at h; cases hbeq : (b == 0) with
      | false => rw [hbeq] at h; cases h
      | true =>
        have hb0 := eq_of_beq hbeq; subst hb0
        exact congrArg (0 :: ·) (tls13UnpadInnerPlaintext_eq_none_iff rest hr)
private theorem tls13UnpadInnerPlaintext_eq_some_pack :
    ∀ (bs content : List UInt8) (ct : UInt8),
      tls13UnpadInnerPlaintext bs = some (content, ct) → content.length + 1 ≤ bs.length ∧
      bs = tls13PackInnerPlaintext content ct (bs.length - 1 - content.length)
  | [], _, _, h => by cases h
  | b :: rest, content, ct, h => by
    dsimp only [tls13UnpadInnerPlaintext] at h; cases hr : tls13UnpadInnerPlaintext rest with
    | some p =>
      rw [hr] at h; injection h with hp; injection hp with h1 h2; subst h1 h2
      obtain ⟨hle, heq⟩ := tls13UnpadInnerPlaintext_eq_some_pack rest p.1 p.2 hr
      refine ⟨by simp; omega, ?_⟩; dsimp only [tls13PackInnerPlaintext] at heq ⊢
      rw [show (b :: rest).length - 1 - (b :: p.1).length = rest.length - 1 - p.1.length by
        simp; omega]; simpa using congrArg (b :: ·) heq
    | none =>
      rw [hr] at h; cases hbeq : (b == 0) with
      | false =>
        rw [hbeq] at h; injection h with hp; injection hp with h1 h2; subst h1 h2
        refine ⟨by simp, ?_⟩; dsimp only [tls13PackInnerPlaintext]
        rw [show (b :: rest).length - 1 - ([] : List UInt8).length = rest.length by simp]
        simpa using congrArg (b :: ·) (tls13UnpadInnerPlaintext_eq_none_iff rest hr)
      | true => rw [hbeq] at h; cases h
private theorem gcmOpen_out_length (is256 : Bool) (key iv aad ct tag : List UInt8) :
    let opened := if is256 then AesGcm.aes256GcmOpen key iv aad ct tag
      else AesGcm.aes128GcmOpen key iv aad ct tag
    (opened.getD (List.replicate ct.length 0)).length = ct.length := by
  cases is256
  · dsimp only [AesGcm.aes128GcmOpen]
    by_cases h : (tag == AesGcm.gcmTagWithRks (AesBitsliced.expandKey128
        (AesBitsliced.AesBlock.ofBytes key)) iv aad ct) = true
    · rw [ite_eq_left h]; exact AesGcm.gctrWithRks_length _ _ _ _
    · rw [ite_eq_right h]; exact List.length_replicate
  · dsimp only [AesGcm.aes256GcmOpen]
    by_cases h : (tag == AesGcm.gcmTagWithRks (AesBitsliced.expandKey256
        ⟨AesBitsliced.AesBlock.ofBytes (key.take 16),
         AesBitsliced.AesBlock.ofBytes (key.drop 16)⟩) iv aad ct) = true
    · rw [ite_eq_left h]; exact AesGcm.gctrWithRks_length _ _ _ _
    · rw [ite_eq_right h]; exact List.length_replicate

/-! ## 3. Full `tls13RecordAesMod` (`AES-128-GCM`) WP & `ModuleOk` (`<= std3`) -/

/-- Functional contract for `tls13_record_seal_aes128`. -/
@[expose] public def tls13RecordSealAes128Spec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (out_ws, key_iv, seq_num, content, content_len, ctype_and_pad, ()) m Q _ =>
    if tls13SealValid content_len ctype_and_pad then
      let ctype8 : UInt8 := UInt8.ofNat (ctype_and_pad.toNat % 256)
      let pad : Nat := ctype_and_pad.toNat / 256
      let innerLen : Nat := content_len.toNat + 1 + pad; let encLen : Nat := innerLen + 16
      ∃ (keyIvBs contentBs : List UInt8) (R : Mem 64 → Prop),
        keyIvBs.length = 28 ∧ content_len.toNat = contentBs.length ∧
        (region out_ws (5 + encLen + innerLen + tls13RecordAesSealWorkBytes) ⋆
          Eq (keyIvBs.At key_iv) ⋆ Eq (contentBs.At content) ⋆ R) m ∧
        let keys : Tls13TrafficKeys := ⟨keyIvBs.take 16, keyIvBs.drop 16⟩
        let recBs := tls13RecordSeal .aes128GcmSha256 keys
          (UInt64.ofBitVec seq_num) contentBs ctype8 pad
        ∀ m', (Eq (recBs.At out_ws) ⋆
          Eq ((List.replicate (innerLen + tls13RecordAesSealWorkBytes) 0).At
            (out_ws + BitVec.ofNat 64 (5 + encLen))) ⋆
          Eq (keyIvBs.At key_iv) ⋆ Eq (contentBs.At content) ⋆ R) m' → Q (1#64, ()) m'
    else Q (0#64, ()) m

public theorem tls13RecordSealAes128_wp (Γ : Env)
    (hAad : ∀ xs m Q X, tls13BuildRecordAadSpec xs m Q X →
      Γ "tls13_build_record_aad" [i64, i64] [] xs m Q X)
    (hNonce : ∀ xs m Q X, tls13MakeNonceSpec xs m Q X →
      Γ "tls13_make_nonce" [i64, i64, i64] [] xs m Q X)
    (hZero : ∀ xs m Q X, AesGcm.gcmMemzeroSpec xs m Q X →
      Γ "gcm_memzero" [i64, i64] [] xs m Q X)
    (hSeal : ∀ xs m Q X, AesGcm.aes128GcmSealSpec xs m Q X →
      Γ "aes128_gcm_seal" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, tls13RecordSealAes128Spec xs m Q X →
      Func.wp Γ tls13RecordSealAes128Fn.body xs m Q X := by
  rintro ⟨(out_ws : BitVec 64), (key_iv : BitVec 64), (seq_num : BitVec 64),
    (content : BitVec 64), (content_len : BitVec 64), (ctype_and_pad : BitVec 64), ⟨⟩⟩
    m Q X hspec
  dsimp only [Func.wp, tls13RecordSealAes128Fn, tls13RecordSealBody, callRecordMemzeroK,
    callRecordAeadSealK]; t_wp_unfold; dsimp only [tls13RecordSealAes128Spec] at hspec
  have hctNat : (ctype_and_pad &&& (255 : BitVec 64)).toNat = ctype_and_pad.toNat % 256 :=
    bv_toNat_and_two_pow_sub_one (k := 8) ctype_and_pad
  have hpadNat : (ctype_and_pad >>> (8 : Nat)).toNat = ctype_and_pad.toNat / 256 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  by_cases hct : ctype_and_pad.toNat % 256 ≠ 0
  · refine ⟨fun _ => ?_, fun hz => False.elim (hct (by rw [← hctNat, hz]; rfl))⟩
    by_cases hcl : content_len.toNat ≤ 65535
    · rw [show content_len.ule 65535 = true by simp [BitVec.ule]; omega]
      refine ⟨fun _ => ?_, fun hf => Bool.noConfusion hf⟩
      by_cases hpd : ctype_and_pad.toNat / 256 ≤ 65535
      · rw [show (ctype_and_pad >>> (8 : Nat)).ule 65535 = true by
          simp [BitVec.ule, hpadNat]; omega]
        refine ⟨fun _ => ?_, fun hf => Bool.noConfusion hf⟩
        let ctype8 : UInt8 := UInt8.ofNat (ctype_and_pad.toNat % 256)
        let pad := ctype_and_pad.toNat / 256
        let innerLen := content_len.toNat + 1 + pad; let encLen := innerLen + 16
        have hinnerBv : content_len + 1 + (ctype_and_pad >>> (8 : Nat)) =
            BitVec.ofNat 64 innerLen := by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_add, hpadNat, innerLen, pad,
            Nat.mod_eq_of_lt (by omega : content_len.toNat + 1 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : content_len.toNat + 1 + pad < 2 ^ 64)]
        have hencEq : BitVec.ofNat 64 innerLen + 16 = BitVec.ofNat 64 encLen :=
          HmacHkdf.add_u64_nat innerLen 16 (by dsimp [encLen, innerLen]; omega) rfl
        rw [hinnerBv, hencEq]
        by_cases henc : encLen ≤ 65535
        · rw [show (BitVec.ofNat 64 encLen).ule 65535 = true by
            simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : encLen < 2 ^ 64)]; omega]
          refine ⟨fun _ => ?_, fun hf => Bool.noConfusion hf⟩
          rw [ite_eq_left ⟨hct, hcl, hpd, henc⟩] at hspec
          rcases hspec with ⟨keyIvBs, contentBs, R, hkivL, hclen, hm, hQ⟩
          obtain ⟨out5, aux, inner_pt, w944, hout5, hauxDef, hiptDef, hw944⟩ :
              ∃ a b c d, a = out_ws + 5#64 ∧ b = a + BitVec.ofNat 64 encLen + 928#64 ∧
                c = b + 28#64 ∧ d = innerLen + 944 := ⟨_, _, _, _, rfl, rfl, rfl, rfl⟩
          have hclBv : content_len = BitVec.ofNat 64 contentBs.length :=
            BitVec.eq_of_toNat_eq (by rw [hclen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
          have hKeySplit := split_keyIv (key_iv := key_iv) (klen := 16) hkivL (by decide)
          rw [show region out_ws (5 + encLen + innerLen + tls13RecordAesSealWorkBytes) =
              (region out_ws 5 ⋆ region out5 w944 ⋆ region aux 16 ⋆ region (aux + 16#64) 12 ⋆
                region inner_pt contentBs.length ⋆ region (inner_pt + content_len) 1 ⋆
                region (inner_pt + content_len + 1#64) pad) by
            rw [show 5 + encLen + innerLen + tls13RecordAesSealWorkBytes =
                5 + (w944 + (16 + (12 + (contentBs.length + (1 + pad))))) by
                  rw [hw944]; dsimp [encLen, innerLen, tls13RecordAesSealWorkBytes]; omega,
              region_split (by omega), region_split (by omega), region_split (by omega),
              region_split (by omega), region_split (by omega), region_split (by omega),
              show out_ws + 5#64 + BitVec.ofNat 64 w944 = aux by
                rw [hauxDef, hout5, hw944]; dsimp only [encLen]
                rw [show innerLen + 944 = innerLen + 16 + 928 by omega, ← bv_add_ofNat,
                  ← BitVec.add_assoc],
              HmacHkdf.bv_add_ofNat_add aux 16 12, show (16 + 12 : Nat) = 28 from rfl,
              ← hiptDef, ← hout5, ← hclBv]; simp only [sep_assoc], hKeySplit] at hm
          let aad := tls13RecordAad encLen
          let Rpad := region (inner_pt + content_len) 1 ⋆ region (inner_pt + content_len + 1#64) pad
          let Ra := region out5 w944 ⋆ region aux 16 ⋆ region (aux + 16#64) 12 ⋆
            region inner_pt contentBs.length ⋆ Rpad ⋆ Eq ((keyIvBs.take 16).At key_iv) ⋆
            Eq ((keyIvBs.drop 16).At (key_iv + 16#64)) ⋆ Eq (contentBs.At content) ⋆ R
          refine stepAad_wp hAad (n := encLen) (R := Ra)
            (by dsimp only [Arg.val]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
            (by dsimp only [Ra, Rpad]; exact sep_ac hm) fun m1 hm1 => ?_
          dsimp only [Ra] at hm1; t_wp_unfold
          rw [show out_ws + (5 : BitVec 64) = out5 from hout5.symm,
            show out5 + BitVec.ofNat 64 encLen + 928#64 = aux from hauxDef.symm]
          let Rk := Eq (aad.At out_ws) ⋆ region out5 w944 ⋆ region (aux + 16#64) 12 ⋆
            region inner_pt contentBs.length ⋆ Rpad ⋆
            Eq ((keyIvBs.drop 16).At (key_iv + 16#64)) ⋆ Eq (contentBs.At content) ⋆ R
          refine copyAeadKeyK_false_wp (keyBs := keyIvBs.take 16) (R := Rk)
            (List.length_take_of_le (by omega)) (by dsimp only [Rk]; exact sep_ac hm1)
            fun m2 hm2 => ?_
          dsimp only [Rk] at hm2; t_wp_unfold
          let nonce := tls13RecordNonce (keyIvBs.drop 16) (UInt64.ofBitVec seq_num)
          have hnonceL : nonce.length = 12 := tls13RecordNonce_length _ _ (by simp [hkivL])
          let Rn := Eq ((keyIvBs.take 16).At aux) ⋆ Eq ((keyIvBs.take 16).At key_iv) ⋆
            Eq (aad.At out_ws) ⋆ region out5 w944 ⋆ region inner_pt contentBs.length ⋆ Rpad ⋆
            Eq (contentBs.At content) ⋆ R
          refine stepNonce_wp hNonce (ivBs := keyIvBs.drop 16) (R := Rn) (by simp [hkivL])
            (by dsimp only [Rn]; exact sep_ac hm2) fun m3 hm3 => ?_
          dsimp only [Rn] at hm3; t_wp_unfold; rw [← hiptDef]
          let Rcp := Eq (nonce.At (aux + 16#64)) ⋆ Eq ((keyIvBs.drop 16).At (key_iv + 16#64)) ⋆
            Eq ((keyIvBs.take 16).At aux) ⋆ Eq ((keyIvBs.take 16).At key_iv) ⋆
            Eq (aad.At out_ws) ⋆ region out5 w944 ⋆ Rpad ⋆ R
          refine copyBytesInlineK_wp (sbs := contentBs) (R := Rcp) (by omega) (by omega)
            (by rw [hclen]; dsimp only [Rcp]; exact sep_ac hm3) fun m4 hm4 => ?_
          dsimp only [Rcp, Rpad] at hm4
          rw [hclen, List.take_of_length_le (Nat.le_refl _)] at hm4; t_wp_unfold
          rw [show (ctype_and_pad &&& (255 : BitVec 64)).setWidth 8 = ctype8.toBitVec by
            rw [bv64_setWidth8_eq, hctNat, Nat.mod_mod]]
          let Rp := Eq (contentBs.At inner_pt) ⋆ Eq (nonce.At (aux + 16#64)) ⋆
            Eq ((keyIvBs.drop 16).At (key_iv + 16#64)) ⋆ Eq ((keyIvBs.take 16).At aux) ⋆
            Eq ((keyIvBs.take 16).At key_iv) ⋆ Eq (aad.At out_ws) ⋆ region out5 w944 ⋆
            Eq (contentBs.At content) ⋆ R
          obtain ⟨hokCt, hm5⟩ := HmacHkdf.store_region1_u8 ctype8 (by
            dsimp only [Rp]; exact sep_ac hm4 : (region (inner_pt + content_len) 1 ⋆
              (region (inner_pt + content_len + 1#64) pad ⋆ Rp)) m4)
          refine ⟨hokCt, ?_⟩; let Rz0 := Eq ([ctype8].At (inner_pt + content_len)) ⋆ Rp
          obtain ⟨oldPad, holdPadL, hm5P⟩ := region_sep_elim (by
            dsimp only [Rz0]; exact sep_ac hm5 :
            (region (inner_pt + content_len + 1#64) pad ⋆ Rz0) _)
          refine stepGcmMemzero_wp hZero (n := pad) (R := Rz0) (by omega) holdPadL
            (BitVec.eq_of_toNat_eq (by
              dsimp only [Arg.val]; rw [hpadNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]))
            hm5P fun m6 hm6 => ?_
          dsimp only [Rz0, Rp] at hm6; t_wp_unfold; let knBs := keyIvBs.take 16 ++ nonce
          let inner := tls13PackInnerPlaintext contentBs ctype8 pad
          have hk16L : (keyIvBs.take 16).length = 16 := List.length_take_of_le (by omega)
          have hknL : knBs.length = 28 := by simp [knBs, hk16L, hnonceL]
          have hinnerL : inner.length = innerLen := by
            rw [tls13PackInnerPlaintext_length]; dsimp [innerLen]; omega
          have hEqKn : (Eq ((keyIvBs.take 16).At aux) ⋆ Eq (nonce.At (aux + 16#64))) =
              Eq (knBs.At aux) := eq_append_off hk16L (by rw [hk16L, hnonceL]; decide)
          have hEqInner : (Eq (contentBs.At inner_pt) ⋆ Eq ([ctype8].At (inner_pt + content_len)) ⋆
              Eq ((List.replicate pad 0).At (inner_pt + content_len + 1#64))) =
              Eq (inner.At inner_pt) := by
            dsimp only [inner, tls13PackInnerPlaintext]
            rw [hclBv, eq_append_At inner_pt (contentBs ++ [ctype8]) (List.replicate pad 0)
              (by simp; omega), eq_append_At inner_pt contentBs [ctype8] (by simp; omega),
              List.length_append, List.length_singleton, ← HmacHkdf.bv_add_ofNat_add]
          have hm6S : (region out5 w944 ⋆ (Eq (knBs.At aux) ⋆ Eq (inner.At inner_pt) ⋆
              Eq (aad.At out_ws) ⋆ Eq (keyIvBs.At key_iv) ⋆ Eq (contentBs.At content) ⋆ R)) m6 := by
            rw [← hEqKn, ← hEqInner, hKeySplit]; exact sep_ac hm6
          obtain ⟨ws0, hws0L, hm6W⟩ := region_sep_elim hm6S
          let ctTag := AesGcm.aes128GcmSealBytes (keyIvBs.take 16) nonce aad inner
          have hknTk : knBs.take 16 = keyIvBs.take 16 := by simp [knBs, hk16L]
          have hknDp : knBs.drop 16 = nonce := by simp [knBs, hk16L]
          let Rs := Eq (keyIvBs.At key_iv) ⋆ Eq (contentBs.At content) ⋆ R
          refine HmacHkdf.stepCall (fun (ok, ()) m7 => ok = 1#64 ∧
              (Eq ((ctTag ++ List.replicate AesGcm.aes128GcmWorkBytes 0).At out5) ⋆
                Eq (knBs.At aux) ⋆ Eq (aad.At out_ws) ⋆ Eq (inner.At inner_pt) ⋆ Rs) m7)
            (hSeal _ m6 _ X (Or.inr ⟨ws0, knBs, aad, inner, Rs,
              by rw [hws0L, hw944, hinnerL]
                 simp only [Bool.false_eq_true, ↓reduceIte, AesGcm.aes128GcmWorkBytes],
              hknL, by rw [tls13RecordAad_length]; decide,
              by rw [hinnerL]; dsimp [AesGcm.gcmMaxPtBytes, innerLen]; omega,
              by dsimp only [Arg.val]; rw [tls13RecordAad_length]; rfl,
              by dsimp only [Arg.val]; rw [hinnerL],
              by dsimp only [Rs, Arg.val]; exact sep_ac hm6W,
              fun _ h => ⟨rfl, by rwa [hknTk, hknDp] at h⟩⟩))
            fun ⟨ok, ⟨⟩⟩ m7 ⟨hok1, hm7⟩ => ?_
          subst hok1; t_wp_unfold
          let Rz1 := Eq ((ctTag ++ List.replicate AesGcm.aes128GcmWorkBytes 0).At out5) ⋆
            Eq (aad.At out_ws) ⋆ Rs
          refine stepGcmMemzero_wp hZero (bs := knBs ++ inner) (n := 28 + innerLen) (R := Rz1)
            (by rw [List.length_append, hknL, hinnerL]; omega)
            (by rw [List.length_append, hknL, hinnerL])
            (by dsimp only [Arg.val]; rw [Nat.add_comm]
                exact HmacHkdf.add_u64_nat innerLen 28#64 (by omega) rfl)
            (by dsimp only [Rz1]; rw [← eq_append_off hknL (by rw [hknL, hinnerL]; omega),
                  ← hiptDef]; exact sep_ac hm7) fun m8 hm8 => ?_
          dsimp only [Rz1, Rs] at hm8; t_wp_unfold
          have hctTagL : ctTag.length = encLen := by
            have h := AesGcm.aes128GcmSeal_lengths (keyIvBs.take 16) nonce aad inner
            dsimp only [ctTag, AesGcm.aes128GcmSealBytes]
            rw [List.length_append, h.1, h.2, hinnerL]
          rw [eq_append_At out5 ctTag (List.replicate AesGcm.aes128GcmWorkBytes 0)
            (by rw [hctTagL, List.length_replicate]; dsimp only [AesGcm.aes128GcmWorkBytes]; omega),
            hctTagL] at hm8
          refine hQ m8 ?_
          rw [show tls13RecordSeal .aes128GcmSha256 ⟨keyIvBs.take 16, keyIvBs.drop 16⟩
                (UInt64.ofBitVec seq_num) contentBs ctype8 pad = aad ++ ctTag by
              dsimp only [tls13RecordSeal, tls13AeadSeal, aad, ctTag,
                AesGcm.aes128GcmSealBytes, encLen, inner, nonce]; rw [hinnerL],
            ← eq_append_off (tls13RecordAad_length encLen)
              (by rw [tls13RecordAad_length, hctTagL]; omega), ← hout5,
            show Eq ((List.replicate (innerLen + tls13RecordAesSealWorkBytes) 0).At
                (out_ws + BitVec.ofNat 64 (5 + encLen))) =
                (Eq ((List.replicate AesGcm.aes128GcmWorkBytes 0).At
                    (out5 + BitVec.ofNat 64 encLen)) ⋆
                  Eq ((List.replicate (28 + innerLen) 0).At aux)) by
              rw [show innerLen + tls13RecordAesSealWorkBytes =
                  AesGcm.aes128GcmWorkBytes + (28 + innerLen) by
                    dsimp only [tls13RecordAesSealWorkBytes, AesGcm.aes128GcmWorkBytes]; omega,
                HmacHkdf.rep_add_u8 AesGcm.aes128GcmWorkBytes (28 + innerLen) 0,
                eq_append_At (out_ws + BitVec.ofNat 64 (5 + encLen)) _ _
                  (by rw [List.length_replicate, List.length_replicate]
                      dsimp only [AesGcm.aes128GcmWorkBytes]; omega),
                List.length_replicate, hauxDef,
                show out_ws + BitVec.ofNat 64 (5 + encLen) = out5 + BitVec.ofNat 64 encLen by
                  rw [hout5, HmacHkdf.bv_add_ofNat_add]]; rfl]
          dsimp only [aad] at hm8; exact sep_ac hm8
        · rw [ite_eq_right (fun hv => henc hv.2.2.2)] at hspec
          rw [show (BitVec.ofNat 64 encLen).ule 65535 = false by
            simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : encLen < 2 ^ 64)]; omega]
          exact ⟨fun hf => Bool.noConfusion hf, fun _ => hspec⟩
      · rw [ite_eq_right (fun hv => hpd hv.2.2.1)] at hspec
        rw [show (ctype_and_pad >>> (8 : Nat)).ule 65535 = false by
          simp [BitVec.ule, hpadNat]; omega]
        exact ⟨fun hf => Bool.noConfusion hf, fun _ => hspec⟩
    · rw [ite_eq_right (fun hv => hcl hv.2.1)] at hspec
      rw [show content_len.ule 65535 = false by simp [BitVec.ule]; omega]
      exact ⟨fun hf => Bool.noConfusion hf, fun _ => hspec⟩
  · rw [ite_eq_right (fun hv => hct hv.1)] at hspec
    exact ⟨fun hne => absurd (BitVec.eq_of_toNat_eq (by
      rw [hctNat]; exact Classical.not_not.mp hct)) hne, fun _ => hspec⟩

/-- Functional contract for `tls13_record_open_aes128`. -/
@[expose] public def tls13RecordOpenAes128Spec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (out_ws, key_iv, seq_num, rec, rec_len, ()) m Q _ =>
    if 21 ≤ rec_len.toNat ∧ rec_len.toNat < 65541 then
      let innerLen := rec_len.toNat - 21
      ∃ (keyIvBs recBs : List UInt8) (R : Mem 64 → Prop),
        keyIvBs.length = 28 ∧ rec_len.toNat = recBs.length ∧
        (region out_ws (16 + innerLen + tls13RecordAesOpenWorkBytes) ⋆
          Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At rec) ⋆ R) m ∧
        let keys : Tls13TrafficKeys := ⟨keyIvBs.take 16, keyIvBs.drop 16⟩
        match tls13RecordOpen .aes128GcmSha256 keys (UInt64.ofBitVec seq_num) recBs with
        | some (content, ct) =>
          ∀ m',
            let outBs := tls13UnpadMetaBytes content.length ct ++
              tls13PackInnerPlaintext content ct (innerLen - 1 - content.length)
            (Eq (outBs.At out_ws) ⋆
              Eq ((List.replicate tls13RecordAesOpenWorkBytes 0).At
                (out_ws + BitVec.ofNat 64 (16 + innerLen))) ⋆
              Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At rec) ⋆ R) m' → Q (1#64, ()) m'
        | none =>
          if recBs.take 5 = tls13RecordAad (recBs.length - 5) then
            ∀ m', (Eq ((List.replicate (16 + innerLen) 0).At out_ws) ⋆
              Eq ((List.replicate tls13RecordAesOpenWorkBytes 0).At
                (out_ws + BitVec.ofNat 64 (16 + innerLen))) ⋆
              Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At rec) ⋆ R) m' → Q (0#64, ()) m'
          else
            ∀ m', (region out_ws (16 + innerLen + tls13RecordAesOpenWorkBytes) ⋆
              Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At rec) ⋆ R) m' → Q (0#64, ()) m'
    else Q (0#64, ()) m

public theorem tls13RecordOpenAes128_wp (Γ : Env)
    (hAad : ∀ xs m Q X, tls13BuildRecordAadSpec xs m Q X →
      Γ "tls13_build_record_aad" [i64, i64] [] xs m Q X)
    (hNonce : ∀ xs m Q X, tls13MakeNonceSpec xs m Q X →
      Γ "tls13_make_nonce" [i64, i64, i64] [] xs m Q X)
    (hZero : ∀ xs m Q X, AesGcm.gcmMemzeroSpec xs m Q X →
      Γ "gcm_memzero" [i64, i64] [] xs m Q X)
    (hUnpad : ∀ xs m Q X, tls13UnpadInnerCtSpec xs m Q X →
      Γ "tls13_unpad_inner_ct" [i64, i64, i64] [i64] xs m Q X)
    (hOpen : ∀ xs m Q X, AesGcm.aes128GcmOpenSpec xs m Q X →
      Γ "aes128_gcm_open" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hMask : ∀ xs m Q X, AesGcm.gcmCtMaskBytesSpec xs m Q X →
      Γ "gcm_ct_mask_bytes" [i64, i64, .bool] [] xs m Q X) :
    ∀ xs m Q X, tls13RecordOpenAes128Spec xs m Q X →
      Func.wp Γ tls13RecordOpenAes128Fn.body xs m Q X := by
  rintro ⟨(out_ws : BitVec 64), (key_iv : BitVec 64), (seq_num : BitVec 64),
    (rec : BitVec 64), (rec_len : BitVec 64), ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, tls13RecordOpenAes128Fn, tls13RecordOpenBody, callRecordAeadOpenK,
    callRecordCtMaskK, callRecordMemzeroK]; t_wp_unfold
  dsimp only [tls13RecordOpenAes128Spec] at hspec
  by_cases hmin : 21 ≤ rec_len.toNat
  · rw [show (21 : BitVec 64).ule rec_len = true by simp [BitVec.ule]; omega]
    refine ⟨fun _ => ?_, fun hf => Bool.noConfusion hf⟩
    by_cases hmax : rec_len.toNat < 65541
    · rw [show rec_len.ult 65541 = true by simp [BitVec.ult]; omega]
      refine ⟨fun _ => ?_, fun hf => Bool.noConfusion hf⟩
      rw [ite_eq_left ⟨hmin, hmax⟩] at hspec
      rcases hspec with ⟨keyIvBs, recBs, R, hkivL, hrecL, hm, hQ⟩
      let encLen := rec_len.toNat - 5; let innerLen := rec_len.toNat - 21
      rw [show rec_len - 5 = BitVec.ofNat 64 encLen by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 5 ≤ rec_len.toNat; omega)),
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl,
        show BitVec.ofNat 64 encLen - (16 : BitVec 64) = BitVec.ofNat 64 innerLen by
          rw [show (16 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
            HmacHkdf.bv64_sub_nat encLen 16 (by omega) (by omega),
            show encLen - 16 = innerLen by omega]]
      obtain ⟨out_pt, aux, w944, hoptDef, hauxDef, hw944⟩ :
          ∃ a b c, a = out_ws + 16#64 ∧ b = a + BitVec.ofNat 64 innerLen + 944#64 ∧
            c = innerLen + 944 := ⟨_, _, _, rfl, rfl, rfl⟩
      have hspOut : region out_ws (16 + innerLen + tls13RecordAesOpenWorkBytes) =
          (region out_ws 16 ⋆ region out_pt w944 ⋆ region aux 5 ⋆
            region (aux + 5#64) 3 ⋆ region (aux + 8#64) 16 ⋆ region (aux + 24#64) 12) := by
        rw [show 16 + innerLen + tls13RecordAesOpenWorkBytes = 16 + (w944 + (5 + (3 + (16 + 12))))
              by rw [hw944]; dsimp [tls13RecordAesOpenWorkBytes]; omega,
          region_split (by omega), region_split (by omega), region_split (by omega),
          region_split (by omega), region_split (by omega),
          show out_ws + 16#64 + BitVec.ofNat 64 w944 = aux by
            rw [hauxDef, hoptDef, hw944, ← bv_add_ofNat, ← BitVec.add_assoc], ← hoptDef]
        simp only [HmacHkdf.bv_add_ofNat_add, Nat.reduceAdd, sep_assoc]
      rw [show out_ws + (16 : BitVec 64) = out_pt from hoptDef.symm,
        show out_pt + BitVec.ofNat 64 innerLen + 944#64 = aux from hauxDef.symm]
      have hmS := hm; rw [hspOut] at hmS; let aad := tls13RecordAad encLen
      have haadL : aad.length = 5 := tls13RecordAad_length encLen
      let Raux := region (aux + 5#64) 3 ⋆ region (aux + 8#64) 16 ⋆ region (aux + 24#64) 12
      let Ra := region out_ws 16 ⋆ region out_pt w944 ⋆ Raux ⋆
        Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At rec) ⋆ R
      refine stepAad_wp hAad (n := encLen) (R := Ra)
        (by dsimp only [Arg.val]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
        (by dsimp only [Ra, Raux]; exact sep_ac hmS) fun m1 hm1 => ?_
      dsimp only [Ra] at hm1; t_wp_unfold
      have hRec5 : (recBs.take 5).length = 5 := List.length_take_of_le (by omega)
      have hRecSplit : Eq (recBs.At rec) =
          (Eq ((recBs.take 5).At rec) ⋆ Eq ((recBs.drop 5).At (rec + 5#64))) := by
        conv => lhs; rw [← List.take_append_drop 5 recBs]
        rw [eq_append_At rec _ _ (by rw [hRec5, List.length_drop]; omega), hRec5]
      rw [hRecSplit] at hm1
      let Rrest1 := Eq ((recBs.drop 5).At (rec + 5#64)) ⋆ region out_ws 16 ⋆
        region out_pt w944 ⋆ Raux ⋆ Eq (keyIvBs.At key_iv) ⋆ R
      have hmRec : (Eq ((recBs.take 5).At rec) ⋆ (Eq (aad.At aux) ⋆ Rrest1)) m1 := by
        dsimp only [Rrest1]; exact sep_ac hm1
      have hmAad : (Eq (aad.At aux) ⋆ (Eq ((recBs.take 5).At rec) ⋆ Rrest1)) m1 := by
        dsimp only [Rrest1]; exact sep_ac hm1
      let lr := fun i (hi : i < 5) => loadu8_At (i := i) (by omega) (by rw [hRec5]; decide) hmRec
      let la := fun i (hi : i < 5) => loadu8_At (i := i) (by omega) (by rw [haadL]; decide) hmAad
      have hr0 := lr 0 (by decide); have ha0 := la 0 (by decide)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hr0 ha0
      refine ⟨_, hr0, _, ha0, _, lr 1 (by decide), _, la 1 (by decide), _, lr 2 (by decide),
        _, la 2 (by decide), _, lr 3 (by decide), _, la 3 (by decide),
        _, lr 4 (by decide), _, la 4 (by decide), ?_⟩
      have hhdrIff := bv8_or5_xor_eq_zero_iff hRec5 haadL
      have hopenBnd : ¬ (recBs.length < 5 + 16 ∨ 5 + 65536 ≤ recBs.length) := by omega
      have hencRec : recBs.length - 5 = encLen := by omega
      refine ⟨fun hEq => ?_, fun hNe => ?_⟩
      · have hhdr : recBs.take 5 = aad := hhdrIff.mp hEq
        have hk16L : (keyIvBs.take 16).length = 16 := List.length_take_of_le (by omega)
        have hKeySplit := split_keyIv (key_iv := key_iv) (klen := 16) hkivL (by decide)
        rw [hKeySplit] at hm1
        let Rk := Eq (aad.At aux) ⋆ region out_ws 16 ⋆ region out_pt w944 ⋆ region (aux + 5#64) 3 ⋆
          region (aux + 24#64) 12 ⋆ Eq ((keyIvBs.drop 16).At (key_iv + 16#64)) ⋆
          Eq ((recBs.take 5).At rec) ⋆ Eq ((recBs.drop 5).At (rec + 5#64)) ⋆ R
        rw [show aux + (8 : BitVec 64) = aux + 8#64 from rfl]
        refine copyAeadKeyK_false_wp (keyBs := keyIvBs.take 16) (R := Rk) hk16L
          (by dsimp only [Rk, Raux] at hm1 ⊢; exact sep_ac hm1) fun m2 hm2 => ?_
        dsimp only [Rk] at hm2; t_wp_unfold
        let nonce := tls13RecordNonce (keyIvBs.drop 16) (UInt64.ofBitVec seq_num)
        have hnonceL : nonce.length = 12 := tls13RecordNonce_length _ _ (by simp [hkivL])
        rw [show aux + 8#64 + 16#64 = aux + 24#64 by rw [BitVec.add_assoc]; rfl]
        let Rn := Eq ((keyIvBs.take 16).At (aux + 8#64)) ⋆ Eq ((keyIvBs.take 16).At key_iv) ⋆
          Eq (aad.At aux) ⋆ region out_ws 16 ⋆ region out_pt w944 ⋆ region (aux + 5#64) 3 ⋆
          Eq ((recBs.take 5).At rec) ⋆ Eq ((recBs.drop 5).At (rec + 5#64)) ⋆ R
        refine stepNonce_wp hNonce (ivBs := keyIvBs.drop 16) (R := Rn) (by simp [hkivL])
          (by dsimp only [Rn]; exact sep_ac hm2) fun m3 hm3 => ?_
        dsimp only [Rn] at hm3; t_wp_unfold; let knBs := keyIvBs.take 16 ++ nonce
        have hknL : knBs.length = 28 := by simp [knBs, hk16L, hnonceL]
        have hEqKn : (Eq ((keyIvBs.take 16).At (aux + 8#64)) ⋆ Eq (nonce.At (aux + 24#64))) =
            Eq (knBs.At (aux + 8#64)) := by
          rw [show aux + 24#64 = aux + 8#64 + 16#64 by rw [BitVec.add_assoc]; rfl]
          exact eq_append_off hk16L (by rw [hk16L, hnonceL]; decide)
        let Ro := Eq (aad.At aux) ⋆ region out_ws 16 ⋆ region (aux + 5#64) 3 ⋆
          Eq (keyIvBs.At key_iv) ⋆ R
        have hm3S : (region out_pt w944 ⋆ (Eq (knBs.At (aux + 8#64)) ⋆
            Eq ((recBs.take 5).At rec) ⋆ Eq ((recBs.drop 5).At (rec + 5#64)) ⋆ Ro)) m3 := by
          dsimp only [Ro]; rw [← hEqKn, hKeySplit]; exact sep_ac hm3
        obtain ⟨ws0, hws0L, hm3W⟩ := region_sep_elim hm3S; rw [hw944] at hws0L
        let ctTag := recBs.drop 5
        have hctTagL : ctTag.length = innerLen + 16 := by simp [ctTag, innerLen]; omega
        have hknTk : knBs.take 16 = keyIvBs.take 16 := by simp [knBs, hk16L]
        have hknDp : knBs.drop 16 = nonce := by simp [knBs, hk16L]
        let opened := AesGcm.aes128GcmOpen (keyIvBs.take 16) nonce aad
          (ctTag.take innerLen) (ctTag.drop innerLen)
        let ptOut := opened.getD (List.replicate innerLen 0)
        have hptOutL : ptOut.length = innerLen := by
          have h := gcmOpen_out_length false (keyIvBs.take 16) nonce aad
            (ctTag.take innerLen) (ctTag.drop innerLen)
          have htk : (ctTag.take innerLen).length = innerLen := List.length_take_of_le (by omega)
          simpa [ptOut, opened, htk] using h
        refine HmacHkdf.stepCall (fun (rcA, ()) m4 =>
            rcA = (if opened.isSome then 1#64 else 0#64) ∧
            (Eq ((ptOut ++ List.replicate AesGcm.aes128GcmOpenWorkBytes 0).At out_pt) ⋆
              Eq (knBs.At (aux + 8#64)) ⋆ Eq ((recBs.take 5).At rec) ⋆
              Eq (ctTag.At (rec + 5#64)) ⋆ Ro) m4)
          (hOpen _ m3 _ X (Or.inr ⟨ws0, knBs, recBs.take 5, ctTag, innerLen, Ro,
            hctTagL, hws0L, hknL, by rw [hRec5]; decide,
            by dsimp [AesGcm.gcmMaxPtBytes, innerLen]; omega,
            by dsimp only [Arg.val]; rw [hRec5]; rfl,
            by dsimp only [Arg.val]; rw [show innerLen + 16 = encLen by omega],
            by dsimp only [Arg.val]; exact sep_ac hm3W, fun _ h => by
              dsimp only [Arg.val] at h ⊢; rw [hknTk, hknDp, hhdr] at h ⊢; exact ⟨rfl, h⟩⟩))
          fun ⟨rcA, ⟨⟩⟩ m4 ⟨hrcA, hm4⟩ => ?_
        subst hrcA; dsimp only [Ro] at hm4
        rw [eq_append_At out_pt ptOut (List.replicate AesGcm.aes128GcmOpenWorkBytes 0)
          (by rw [hptOutL, List.length_replicate]
              dsimp only [AesGcm.aes128GcmOpenWorkBytes]; omega), hptOutL] at hm4
        let uSt := tls13UnpadRevLoop ptOut ptOut.length (false, 0, 0)
        let Ru := Eq ((List.replicate AesGcm.aes128GcmOpenWorkBytes 0).At
            (out_pt + BitVec.ofNat 64 innerLen)) ⋆ Eq (knBs.At (aux + 8#64)) ⋆
          Eq ((recBs.take 5).At rec) ⋆ Eq (ctTag.At (rec + 5#64)) ⋆
          Eq (aad.At aux) ⋆ region (aux + 5#64) 3 ⋆ Eq (keyIvBs.At key_iv) ⋆ R
        refine HmacHkdf.stepCall (fun (rcU, ()) m5 => rcU = (if uSt.1 then 1#64 else 0#64) ∧
            (Eq (ptOut.At out_pt) ⋆ Eq ((tls13UnpadMetaBytes uSt.2.1 uSt.2.2).At out_ws) ⋆ Ru) m5)
          (hUnpad _ m4 _ X ⟨ptOut, Ru, by
              dsimp only [Arg.val]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hptOutL],
            by dsimp only [Ru, Arg.val]; exact sep_ac hm4, fun _ h => ⟨rfl, h⟩⟩)
          fun ⟨rcU, ⟨⟩⟩ m5 ⟨hrcU, hm5⟩ => ?_
        subst hrcU; dsimp only [Ru] at hm5; t_wp_unfold
        rw [show ((if opened.isSome then (1#64 : BitVec 64) else 0#64) &&&
            (if uSt.1 then 1#64 else 0#64)) = if opened.isSome && uSt.1 then 1#64 else 0#64 by
              cases opened.isSome <;> cases uSt.1 <;> decide,
          show (((if opened.isSome && uSt.1 then (1#64 : BitVec 64) else 0#64) : BitVec 64) ==
            (1 : BitVec 64)) = (opened.isSome && uSt.1) by
              cases opened.isSome && uSt.1 <;> decide]
        let outComb := tls13UnpadMetaBytes uSt.2.1 uSt.2.2 ++ ptOut
        let maskedOut :=
          if opened.isSome && uSt.1 then outComb else List.replicate (16 + innerLen) 0
        have houtCombL : outComb.length = 16 + innerLen := by
          simp [outComb, tls13UnpadMetaBytes_length, hptOutL]
        have hOutMerge : (Eq ((tls13UnpadMetaBytes uSt.2.1 uSt.2.2).At out_ws) ⋆
            Eq (ptOut.At out_pt)) = Eq (outComb.At out_ws) := by
          rw [hoptDef]; exact eq_append_off (tls13UnpadMetaBytes_length _ _)
            (by rw [tls13UnpadMetaBytes_length, hptOutL]; omega)
        let Rm := Eq ((List.replicate AesGcm.aes128GcmOpenWorkBytes 0).At
            (out_pt + BitVec.ofNat 64 innerLen)) ⋆ Eq (knBs.At (aux + 8#64)) ⋆
          Eq (aad.At aux) ⋆ region (aux + 5#64) 3 ⋆ Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At rec) ⋆ R
        refine HmacHkdf.stepCall (fun () m6 => (Eq (maskedOut.At out_ws) ⋆ Rm) m6)
          (hMask _ m5 _ X ⟨outComb, Rm, by omega, by
              rw [houtCombL, BitVec.add_comm, Nat.add_comm 16 innerLen]
              exact HmacHkdf.add_u64_nat innerLen (c := 16) 16 (by omega),
            by dsimp only [Rm, Arg.val]; rw [← hOutMerge, hRecSplit]
               dsimp only [ctTag] at hm5; exact sep_ac hm5,
            fun _ h => by dsimp only [maskedOut]; rwa [houtCombL] at h⟩) fun () m6 hm6 => ?_
        dsimp only [Rm] at hm6
        let Rz := Eq (maskedOut.At out_ws) ⋆
          Eq ((List.replicate AesGcm.aes128GcmOpenWorkBytes 0).At
            (out_pt + BitVec.ofNat 64 innerLen)) ⋆
          Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At rec) ⋆ R
        obtain ⟨pad3, hpad3L, hm6P⟩ := region_sep_elim (by
          dsimp only [Rz]; exact sep_ac hm6 :
          (region (aux + 5#64) 3 ⋆ (Eq (aad.At aux) ⋆ Eq (knBs.At (aux + 8#64)) ⋆ Rz)) m6)
        let aux36 := aad ++ pad3 ++ knBs
        refine stepGcmMemzero_wp hZero (bs := aux36) (n := 36) (R := Rz)
          (by simp [aux36, haadL, hpad3L, hknL]) (by simp [aux36, haadL, hpad3L, hknL]) rfl
          (by rw [show Eq (aux36.At aux) =
                (Eq (aad.At aux) ⋆ Eq (pad3.At (aux + 5#64)) ⋆ Eq (knBs.At (aux + 8#64))) by
                dsimp only [aux36]
                rw [eq_append_At aux (aad ++ pad3) knBs (by simp [haadL, hpad3L, hknL]),
                  eq_append_At aux aad pad3 (by simp [haadL, hpad3L]), haadL, List.length_append,
                  haadL, hpad3L]]; exact sep_ac hm6P) fun m7 hm7 => ?_
        dsimp only [Rz] at hm7; t_wp_unfold
        have hm7' : (Eq (maskedOut.At out_ws) ⋆
            Eq ((List.replicate tls13RecordAesOpenWorkBytes 0).At
              (out_ws + BitVec.ofNat 64 (16 + innerLen))) ⋆
            Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At rec) ⋆ R) m7 := by
          rw [show Eq ((List.replicate tls13RecordAesOpenWorkBytes 0).At
                (out_ws + BitVec.ofNat 64 (16 + innerLen))) =
              (Eq ((List.replicate AesGcm.aes128GcmOpenWorkBytes 0).At
                  (out_pt + BitVec.ofNat 64 innerLen)) ⋆
                Eq ((List.replicate 36 0).At aux)) by
            rw [show tls13RecordAesOpenWorkBytes = AesGcm.aes128GcmOpenWorkBytes + 36 from rfl,
              HmacHkdf.rep_add_u8 AesGcm.aes128GcmOpenWorkBytes 36 0,
              eq_append_At (out_ws + BitVec.ofNat 64 (16 + innerLen)) _ _
                (by rw [List.length_replicate, List.length_replicate]; decide),
              List.length_replicate, hauxDef,
              show out_ws + BitVec.ofNat 64 (16 + innerLen) = out_pt + BitVec.ofNat 64 innerLen by
                rw [hoptDef, HmacHkdf.bv_add_ofNat_add]]; rfl]; exact sep_ac hm7
        rw [show tls13RecordOpen .aes128GcmSha256 ⟨keyIvBs.take 16, keyIvBs.drop 16⟩
              (UInt64.ofBitVec seq_num) recBs =
            Option.bind opened tls13UnpadInnerPlaintext by
          dsimp only [tls13RecordOpen, tls13AeadOpen]
          rw [ite_eq_right hopenBnd, hencRec, hhdr, beq_self_eq_true, ite_eq_left rfl,
            ite_eq_right (by change ¬ ctTag.length < 16; omega),
            show (recBs.drop 5).length - 16 = innerLen by
              change ctTag.length - 16 = innerLen; omega]
          dsimp only [Option.bind, opened, aad, ctTag, nonce]
          cases AesGcm.aes128GcmOpen (keyIvBs.take 16)
              (tls13RecordNonce (keyIvBs.drop 16) (UInt64.ofBitVec seq_num))
              (tls13RecordAad encLen) ((recBs.drop 5).take innerLen)
              ((recBs.drop 5).drop innerLen) <;> rfl] at hQ
        cases hOp : opened with
        | none =>
          rw [hOp] at hQ; dsimp only [Option.bind] at hQ; rw [hencRec, ite_eq_left hhdr] at hQ
          simpa [hOp, maskedOut] using hQ m7 (by simpa [hOp, maskedOut] using hm7')
        | some inner =>
          have hptEq : ptOut = inner := by dsimp only [ptOut]; rw [hOp]; rfl
          have hinnerL : inner.length = innerLen := hptEq ▸ hptOutL
          rw [hOp] at hQ; dsimp only [Option.bind] at hQ
          have huBridge := tls13UnpadInnerCt_spec_unpad inner; dsimp only at huBridge
          have huEq : uSt = tls13UnpadRevLoop inner inner.length (false, 0, 0) := by
            dsimp only [uSt]; rw [hptEq]
          cases hu : uSt.1 with
          | false =>
            rw [show tls13UnpadInnerPlaintext inner = none by
              rw [← huBridge.1]; rw [← huEq]; simp [hu]] at hQ
            dsimp only at hQ; rw [hencRec, ite_eq_left hhdr] at hQ
            simpa [hOp, hu, maskedOut] using hQ m7 (by simpa [hOp, hu, maskedOut] using hm7')
          | true =>
            have husome : tls13UnpadInnerPlaintext inner = some (inner.take uSt.2.1, uSt.2.2) := by
              rw [← huBridge.1]; rw [← huEq]; simp [hu]
            have htkL : (inner.take uSt.2.1).length = uSt.2.1 :=
              List.length_take_of_le (Nat.le_of_lt (huEq ▸ huBridge.2.1 (huEq ▸ hu)))
            have hpack := (tls13UnpadInnerPlaintext_eq_some_pack _ _ _ husome).2
            rw [hinnerL] at hpack; rw [husome] at hQ; dsimp only at hQ
            have houtEq : outComb = tls13UnpadMetaBytes (inner.take uSt.2.1).length uSt.2.2 ++
                tls13PackInnerPlaintext (inner.take uSt.2.1) uSt.2.2
                  (innerLen - 1 - (inner.take uSt.2.1).length) := by
              dsimp only [outComb]; rw [hptEq, ← hpack, htkL]
            simpa [hOp, hu, maskedOut] using
              hQ m7 (by simpa [hOp, hu, maskedOut, houtEq] using hm7')
      · have hneHdr : recBs.take 5 ≠ aad := fun he => hNe (hhdrIff.mpr he)
        refine stepGcmMemzero_wp hZero (bs := aad) (n := 5) (R := Ra)
          (by rw [haadL]; decide) haadL rfl
          (by dsimp only [Ra]; rw [← hRecSplit] at hm1; exact sep_ac hm1) fun m2 hm2 => ?_
        dsimp only [Ra, Raux] at hm2; t_wp_unfold
        rw [show tls13RecordOpen .aes128GcmSha256 ⟨keyIvBs.take 16, keyIvBs.drop 16⟩
              (UInt64.ofBitVec seq_num) recBs = none by
          dsimp only [tls13RecordOpen]; rw [ite_eq_right hopenBnd, hencRec]
          simp only [aad, show (recBs.take 5 == aad) = false from
            Bool.eq_false_iff.mpr fun h => hneHdr (eq_of_beq h), Bool.false_eq_true, ↓reduceIte]]
          at hQ; dsimp only at hQ; rw [hencRec, ite_eq_right hneHdr] at hQ
        have hm2' : (region out_ws (16 + innerLen + tls13RecordAesOpenWorkBytes) ⋆
            (Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At rec) ⋆ R)) m2 := by
          rw [hspOut]
          exact sep_mono (sep_mono2 (sep_mono2 (sep_mono2 (sep_mono2 (sep_mono2 (fun _ h => h)
            (fun _ h => h)) rep0_to_reg) (fun _ h => h)) (fun _ h => h)) (fun _ h => h))
            (sep_ac hm2)
        dsimp only [innerLen] at hm2'; exact hQ m2 (sep_ac hm2')
    · rw [ite_eq_right (fun hv => hmax hv.2)] at hspec
      rw [show rec_len.ult 65541 = false by simp [BitVec.ult]; omega]
      exact ⟨fun hf => Bool.noConfusion hf, fun _ => hspec⟩
  · rw [ite_eq_right (fun hv => hmin hv.1)] at hspec
    rw [show (21 : BitVec 64).ule rec_len = false by simp [BitVec.ule]; omega]
    exact ⟨fun hf => Bool.noConfusion hf, fun _ => hspec⟩

/-- Parametric functional contract environment for 25-function TLS 1.3 AES-GCM record modules. -/
@[expose] public def tls13RecordAesEnvOf (sealNm : Sym)
    (sealSpec : Spec [i64, i64, i64, i64, i64, i64] [i64]) (openNm : Sym)
    (openSpec : Spec [i64, i64, i64, i64, i64] [i64]) : Env := fun f as rs =>
  if f == "tls13_make_nonce" then
    match as, rs with
    | [.bits 64, .bits 64, .bits 64], [] => tls13MakeNonceSpec
    | a, r => AesGcm.aesGcmEnv f a r
  else if f == "tls13_build_record_aad" then
    match as, rs with
    | [.bits 64, .bits 64], [] => tls13BuildRecordAadSpec
    | a, r => AesGcm.aesGcmEnv f a r
  else if f == "tls13_unpad_inner_ct" then
    match as, rs with
    | [.bits 64, .bits 64, .bits 64], [.bits 64] => tls13UnpadInnerCtSpec
    | a, r => AesGcm.aesGcmEnv f a r
  else if f == sealNm then
    match as, rs with
    | [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => sealSpec
    | a, r => AesGcm.aesGcmEnv f a r
  else if f == openNm then
    match as, rs with
    | [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => openSpec
    | a, r => AesGcm.aesGcmEnv f a r
  else AesGcm.aesGcmEnv f as rs

/-- Complete functional contract environment for `tls13RecordAesMod` (`25` functions). -/
@[expose] public def tls13RecordAesEnv : Env :=
  tls13RecordAesEnvOf "tls13_record_seal_aes128" tls13RecordSealAes128Spec
    "tls13_record_open_aes128" tls13RecordOpenAes128Spec

private theorem aesGcmEnv_refines_recordAesOf {sealNm openNm : Sym}
    {sealSpec : Spec [i64, i64, i64, i64, i64, i64] [i64]}
    {openSpec : Spec [i64, i64, i64, i64, i64] [i64]}
    (hs : ∀ a r x m P E, ¬ AesGcm.aesGcmEnv sealNm a r x m P E)
    (ho : ∀ a r x m P E, ¬ AesGcm.aesGcmEnv openNm a r x m P E) :
    ∀ g as bs xs m P E, AesGcm.aesGcmEnv g as bs xs m P E →
      tls13RecordAesEnvOf sealNm sealSpec openNm openSpec g as bs xs m P E := by
  intro g as bs xs m P E h; dsimp only [tls13RecordAesEnvOf]
  cases h1 : (g == "tls13_make_nonce")
  · cases h2 : (g == "tls13_build_record_aad")
    · cases h3 : (g == "tls13_unpad_inner_ct")
      · cases h4 : (g == sealNm)
        · cases h5 : (g == openNm)
          · exact h
          · rw [eq_of_beq h5] at h; exact False.elim (ho _ _ _ _ _ _ h)
        · rw [eq_of_beq h4] at h; exact False.elim (hs _ _ _ _ _ _ h)
      · rw [eq_of_beq h3] at h; exact False.elim h
    · rw [eq_of_beq h2] at h; exact False.elim h
  · rw [eq_of_beq h1] at h; exact False.elim h

private theorem aesGcmEnv_refines_recordAes :
    ∀ g as bs xs m P E, AesGcm.aesGcmEnv g as bs xs m P E →
      tls13RecordAesEnv g as bs xs m P E :=
  aesGcmEnv_refines_recordAesOf (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)
private theorem tls13RecordAesMod_fn_wf : ∀ fn ∈ tls13RecordAesMod.fns, fn.Wf := by
  intro fn h; rcases List.mem_append.mp h with hA | hT
  · exact moduleOk_fn_wf AesGcm.aesGcmMod_ok hA
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl <;> first
      | exact tls13MakeNonce_wf | exact tls13BuildRecordAad_wf | exact tls13UnpadInnerCt_wf
      | exact tls13RecordSealAes128_wf | exact tls13RecordOpenAes128_wf
private theorem aes_env_lift {f : Sym} {as rs : List Ty} {S : Spec as rs}
    (hEq : AesGcm.aesGcmEnv f as rs = S) :
    ∀ xs m Q X, S xs m Q X → tls13RecordAesEnv f as rs xs m Q X :=
  fun xs m Q X h => aesGcmEnv_refines_recordAes f as rs xs m Q X (hEq.symm ▸ h)

/-- Closed `ModuleOk` certificate for all 25 functions in `tls13RecordAesMod` (`<= std3`). -/
public theorem tls13RecordAesMod_ok : ModuleOk tls13RecordAesEnv tls13RecordAesMod :=
  Module.moduleOk_of_checkAcyclic tls13RecordAesMod_acyclic tls13RecordAesMod_fn_wf
    fun fn h xs m Q X hc => by
      rcases List.mem_append.mp h with hA | hT
      · refine moduleOk_fn_wp AesGcm.aesGcmMod_ok aesGcmEnv_refines_recordAes hA ?_ xs m Q X hc
        intro _ _ _ _ hsp
        simp only [AesGcm.aesGcmFns, List.mem_cons, List.not_mem_nil, or_false] at hA
        rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hsp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
        rcases hT with rfl | rfl | rfl | rfl | rfl
        · exact tls13MakeNonce_wp tls13RecordAesEnv xs m Q X hc
        · exact tls13BuildRecordAad_wp tls13RecordAesEnv xs m Q X hc
        · exact tls13UnpadInnerCt_wp tls13RecordAesEnv xs m Q X hc
        · exact tls13RecordSealAes128_wp _ (fun _ _ _ _ hs => hs) (fun _ _ _ _ hs => hs)
            (aes_env_lift rfl) (aes_env_lift rfl) xs m Q X hc
        · exact tls13RecordOpenAes128_wp _ (fun _ _ _ _ hs => hs) (fun _ _ _ _ hs => hs)
            (aes_env_lift rfl) (fun _ _ _ _ hs => hs) (aes_env_lift rfl) (aes_env_lift rfl)
            xs m Q X hc

/-! ## 4. Full `tls13RecordAes256Mod` (`AES-256-GCM`) WP & `ModuleOk` (`<= std3`) -/

/-- Functional contract for `tls13_record_seal_aes256`. -/
@[expose] public def tls13RecordSealAes256Spec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (out_ws, key_iv, seq_num, content, content_len, ctype_and_pad, ()) m Q _ =>
    if tls13SealValid content_len ctype_and_pad then
      let ctype8 : UInt8 := UInt8.ofNat (ctype_and_pad.toNat % 256)
      let pad : Nat := ctype_and_pad.toNat / 256
      let innerLen : Nat := content_len.toNat + 1 + pad; let encLen : Nat := innerLen + 16
      ∃ (keyIvBs contentBs : List UInt8) (R : Mem 64 → Prop),
        keyIvBs.length = 44 ∧ content_len.toNat = contentBs.length ∧
        (region out_ws (5 + encLen + innerLen + tls13RecordAes256SealWorkBytes) ⋆
          Eq (keyIvBs.At key_iv) ⋆ Eq (contentBs.At content) ⋆ R) m ∧
        let keys : Tls13TrafficKeys := ⟨keyIvBs.take 32, keyIvBs.drop 32⟩
        let recBs := tls13RecordSeal .aes256GcmSha384 keys
          (UInt64.ofBitVec seq_num) contentBs ctype8 pad
        ∀ m', (Eq (recBs.At out_ws) ⋆
          Eq ((List.replicate (innerLen + tls13RecordAes256SealWorkBytes) 0).At
            (out_ws + BitVec.ofNat 64 (5 + encLen))) ⋆
          Eq (keyIvBs.At key_iv) ⋆ Eq (contentBs.At content) ⋆ R) m' → Q (1#64, ()) m'
    else Q (0#64, ()) m

public theorem tls13RecordSealAes256_wp (Γ : Env)
    (hAad : ∀ xs m Q X, tls13BuildRecordAadSpec xs m Q X →
      Γ "tls13_build_record_aad" [i64, i64] [] xs m Q X)
    (hNonce : ∀ xs m Q X, tls13MakeNonceSpec xs m Q X →
      Γ "tls13_make_nonce" [i64, i64, i64] [] xs m Q X)
    (hZero : ∀ xs m Q X, AesGcm.gcmMemzeroSpec xs m Q X →
      Γ "gcm_memzero" [i64, i64] [] xs m Q X)
    (hSeal : ∀ xs m Q X, AesGcm.aes256GcmSealSpec xs m Q X →
      Γ "aes256_gcm_seal" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, tls13RecordSealAes256Spec xs m Q X →
      Func.wp Γ tls13RecordSealAes256Fn.body xs m Q X := by
  rintro ⟨(out_ws : BitVec 64), (key_iv : BitVec 64), (seq_num : BitVec 64),
    (content : BitVec 64), (content_len : BitVec 64), (ctype_and_pad : BitVec 64), ⟨⟩⟩
    m Q X hspec
  dsimp only [Func.wp, tls13RecordSealAes256Fn, tls13RecordSealAes256Body]
  t_wp_unfold; dsimp only [tls13RecordSealAes256Spec] at hspec
  have hctNat : (ctype_and_pad &&& (255 : BitVec 64)).toNat = ctype_and_pad.toNat % 256 :=
    bv_toNat_and_two_pow_sub_one (k := 8) ctype_and_pad
  have hpadNat : (ctype_and_pad >>> (8 : Nat)).toNat = ctype_and_pad.toNat / 256 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  by_cases hct : ctype_and_pad.toNat % 256 ≠ 0
  · refine ⟨fun _ => ?_, fun hz => False.elim (hct (by rw [← hctNat, hz]; rfl))⟩
    by_cases hcl : content_len.toNat ≤ 65535
    · rw [show content_len.ule 65535 = true by simp [BitVec.ule]; omega]
      refine ⟨fun _ => ?_, fun hf => Bool.noConfusion hf⟩
      by_cases hpd : ctype_and_pad.toNat / 256 ≤ 65535
      · rw [show (ctype_and_pad >>> (8 : Nat)).ule 65535 = true by
          simp [BitVec.ule, hpadNat]; omega]
        refine ⟨fun _ => ?_, fun hf => Bool.noConfusion hf⟩
        let ctype8 : UInt8 := UInt8.ofNat (ctype_and_pad.toNat % 256)
        let pad := ctype_and_pad.toNat / 256
        let innerLen := content_len.toNat + 1 + pad; let encLen := innerLen + 16
        have hinnerBv : content_len + 1 + (ctype_and_pad >>> (8 : Nat)) =
            BitVec.ofNat 64 innerLen := by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_add, hpadNat, innerLen, pad,
            Nat.mod_eq_of_lt (by omega : content_len.toNat + 1 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : content_len.toNat + 1 + pad < 2 ^ 64)]
        have hencEq : BitVec.ofNat 64 innerLen + 16 = BitVec.ofNat 64 encLen :=
          HmacHkdf.add_u64_nat innerLen 16 (by dsimp [encLen, innerLen]; omega) rfl
        rw [hinnerBv, hencEq]
        by_cases henc : encLen ≤ 65535
        · rw [show (BitVec.ofNat 64 encLen).ule 65535 = true by
            simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : encLen < 2 ^ 64)]; omega]
          refine ⟨fun _ => ?_, fun hf => Bool.noConfusion hf⟩
          rw [ite_eq_left ⟨hct, hcl, hpd, henc⟩] at hspec
          rcases hspec with ⟨keyIvBs, contentBs, R, hkivL, hclen, hm, hQ⟩
          obtain ⟨out5, aux, inner_pt, w1200, hout5, hauxDef, hiptDef, hw1200⟩ :
              ∃ a b c d, a = out_ws + 5#64 ∧ b = a + BitVec.ofNat 64 encLen + 1184#64 ∧
                c = b + 44#64 ∧ d = innerLen + 1200 := ⟨_, _, _, _, rfl, rfl, rfl, rfl⟩
          have hclBv : content_len = BitVec.ofNat 64 contentBs.length :=
            BitVec.eq_of_toNat_eq (by rw [hclen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
          have hKeySplit := split_keyIv (key_iv := key_iv) (klen := 32) hkivL (by decide)
          rw [show region out_ws (5 + encLen + innerLen + tls13RecordAes256SealWorkBytes) =
              (region out_ws 5 ⋆ region out5 w1200 ⋆ region aux 32 ⋆ region (aux + 32#64) 12 ⋆
                region inner_pt contentBs.length ⋆ region (inner_pt + content_len) 1 ⋆
                region (inner_pt + content_len + 1#64) pad) by
            rw [show 5 + encLen + innerLen + tls13RecordAes256SealWorkBytes =
                5 + (w1200 + (32 + (12 + (contentBs.length + (1 + pad))))) by
                  rw [hw1200]; dsimp [encLen, innerLen, tls13RecordAes256SealWorkBytes,
                    AesGcm.aes256GcmWorkBytes, tls13RecordSealAes256AuxBytes]; omega,
              region_split (by omega), region_split (by omega), region_split (by omega),
              region_split (by omega), region_split (by omega), region_split (by omega),
              show out_ws + 5#64 + BitVec.ofNat 64 w1200 = aux by
                rw [hauxDef, hout5, hw1200]; dsimp only [encLen]
                rw [show innerLen + 1200 = innerLen + 16 + 1184 by omega, ← bv_add_ofNat,
                  ← BitVec.add_assoc],
              HmacHkdf.bv_add_ofNat_add aux 32 12, show (32 + 12 : Nat) = 44 from rfl,
              ← hiptDef, ← hout5, ← hclBv]; simp only [sep_assoc], hKeySplit] at hm
          let aad := tls13RecordAad encLen
          let Rpad := region (inner_pt + content_len) 1 ⋆ region (inner_pt + content_len + 1#64) pad
          let Ra := region out5 w1200 ⋆ region aux 32 ⋆ region (aux + 32#64) 12 ⋆
            region inner_pt contentBs.length ⋆ Rpad ⋆ Eq ((keyIvBs.take 32).At key_iv) ⋆
            Eq ((keyIvBs.drop 32).At (key_iv + 32#64)) ⋆ Eq (contentBs.At content) ⋆ R
          refine stepAad_wp hAad (n := encLen) (R := Ra)
            (by dsimp only [Arg.val]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
            (by dsimp only [Ra, Rpad]; exact sep_ac hm) fun m1 hm1 => ?_
          dsimp only [Ra] at hm1; t_wp_unfold
          rw [show out_ws + (5 : BitVec 64) = out5 from hout5.symm,
            show out5 + BitVec.ofNat 64 encLen + BitVec.ofNat 64 AesGcm.aes256GcmWorkBytes = aux
              from hauxDef.symm]
          let Rk := Eq (aad.At out_ws) ⋆ region out5 w1200 ⋆ region (aux + 32#64) 12 ⋆
            region inner_pt contentBs.length ⋆ Rpad ⋆
            Eq ((keyIvBs.drop 32).At (key_iv + 32#64)) ⋆ Eq (contentBs.At content) ⋆ R
          refine copyAeadKeyK_true_wp (keyBs := keyIvBs.take 32) (R := Rk)
            (List.length_take_of_le (by omega)) (by dsimp only [Rk]; exact sep_ac hm1)
            fun m2 hm2 => ?_
          dsimp only [Rk] at hm2; t_wp_unfold
          let nonce := tls13RecordNonce (keyIvBs.drop 32) (UInt64.ofBitVec seq_num)
          have hnonceL : nonce.length = 12 := tls13RecordNonce_length _ _ (by simp [hkivL])
          let Rn := Eq ((keyIvBs.take 32).At aux) ⋆ Eq ((keyIvBs.take 32).At key_iv) ⋆
            Eq (aad.At out_ws) ⋆ region out5 w1200 ⋆ region inner_pt contentBs.length ⋆ Rpad ⋆
            Eq (contentBs.At content) ⋆ R
          rw [show key_iv + (32 : BitVec 64) = key_iv + 32#64 from rfl,
            show aux + (32 : BitVec 64) = aux + 32#64 from rfl]
          refine stepNonce_wp hNonce (ivBs := keyIvBs.drop 32) (R := Rn) (by simp [hkivL])
            (by dsimp only [Rn]; exact sep_ac hm2) fun m3 hm3 => ?_
          dsimp only [Rn] at hm3; t_wp_unfold
          rw [show aux + BitVec.ofNat 64 tls13RecordSealAes256AuxBytes = inner_pt from hiptDef.symm]
          let Rcp := Eq (nonce.At (aux + 32#64)) ⋆ Eq ((keyIvBs.drop 32).At (key_iv + 32#64)) ⋆
            Eq ((keyIvBs.take 32).At aux) ⋆ Eq ((keyIvBs.take 32).At key_iv) ⋆
            Eq (aad.At out_ws) ⋆ region out5 w1200 ⋆ Rpad ⋆ R
          refine copyBytesInlineK_wp (sbs := contentBs) (R := Rcp) (by omega) (by omega)
            (by rw [hclen]; dsimp only [Rcp]; exact sep_ac hm3) fun m4 hm4 => ?_
          dsimp only [Rcp, Rpad] at hm4
          rw [hclen, List.take_of_length_le (Nat.le_refl _)] at hm4; t_wp_unfold
          rw [show (ctype_and_pad &&& (255 : BitVec 64)).setWidth 8 = ctype8.toBitVec by
            rw [bv64_setWidth8_eq, hctNat, Nat.mod_mod]]
          let Rp := Eq (contentBs.At inner_pt) ⋆ Eq (nonce.At (aux + 32#64)) ⋆
            Eq ((keyIvBs.drop 32).At (key_iv + 32#64)) ⋆ Eq ((keyIvBs.take 32).At aux) ⋆
            Eq ((keyIvBs.take 32).At key_iv) ⋆ Eq (aad.At out_ws) ⋆ region out5 w1200 ⋆
            Eq (contentBs.At content) ⋆ R
          obtain ⟨hokCt, hm5⟩ := HmacHkdf.store_region1_u8 ctype8 (by
            dsimp only [Rp]; exact sep_ac hm4 : (region (inner_pt + content_len) 1 ⋆
              (region (inner_pt + content_len + 1#64) pad ⋆ Rp)) m4)
          refine ⟨hokCt, ?_⟩; let Rz0 := Eq ([ctype8].At (inner_pt + content_len)) ⋆ Rp
          obtain ⟨oldPad, holdPadL, hm5P⟩ := region_sep_elim (by
            dsimp only [Rz0]; exact sep_ac hm5 :
            (region (inner_pt + content_len + 1#64) pad ⋆ Rz0) _)
          refine stepGcmMemzero_wp hZero (n := pad) (R := Rz0) (by omega) holdPadL
            (BitVec.eq_of_toNat_eq (by
              dsimp only [Arg.val]; rw [hpadNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]))
            hm5P fun m6 hm6 => ?_
          dsimp only [Rz0, Rp] at hm6; let knBs := keyIvBs.take 32 ++ nonce
          let inner := tls13PackInnerPlaintext contentBs ctype8 pad
          have hk32L : (keyIvBs.take 32).length = 32 := List.length_take_of_le (by omega)
          have hknL : knBs.length = 44 := by simp [knBs, hk32L, hnonceL]
          have hinnerL : inner.length = innerLen := by
            rw [tls13PackInnerPlaintext_length]; dsimp [innerLen]; omega
          have hEqKn : (Eq ((keyIvBs.take 32).At aux) ⋆ Eq (nonce.At (aux + 32#64))) =
              Eq (knBs.At aux) := eq_append_off hk32L (by rw [hk32L, hnonceL]; decide)
          have hEqInner : (Eq (contentBs.At inner_pt) ⋆ Eq ([ctype8].At (inner_pt + content_len)) ⋆
              Eq ((List.replicate pad 0).At (inner_pt + content_len + 1#64))) =
              Eq (inner.At inner_pt) := by
            dsimp only [inner, tls13PackInnerPlaintext]
            rw [hclBv, eq_append_At inner_pt (contentBs ++ [ctype8]) (List.replicate pad 0)
              (by simp; omega), eq_append_At inner_pt contentBs [ctype8] (by simp; omega),
              List.length_append, List.length_singleton, ← HmacHkdf.bv_add_ofNat_add]
          have hm6S : (region out5 w1200 ⋆ (Eq (knBs.At aux) ⋆ Eq (inner.At inner_pt) ⋆
              Eq (aad.At out_ws) ⋆ Eq (keyIvBs.At key_iv) ⋆ Eq (contentBs.At content) ⋆ R)) m6 := by
            rw [← hEqKn, ← hEqInner, hKeySplit]; exact sep_ac hm6
          obtain ⟨ws0, hws0L, hm6W⟩ := region_sep_elim hm6S
          let ctTag := AesGcm.aes256GcmSealBytes (keyIvBs.take 32) nonce aad inner
          have hknTk : knBs.take 32 = keyIvBs.take 32 := by simp [knBs, hk32L]
          have hknDp : knBs.drop 32 = nonce := by simp [knBs, hk32L]
          let Rs := Eq (keyIvBs.At key_iv) ⋆ Eq (contentBs.At content) ⋆ R
          refine HmacHkdf.stepCall (fun (ok, ()) m7 => ok = 1#64 ∧
              (Eq ((ctTag ++ List.replicate AesGcm.aes256GcmWorkBytes 0).At out5) ⋆
                Eq (knBs.At aux) ⋆ Eq (aad.At out_ws) ⋆ Eq (inner.At inner_pt) ⋆ Rs) m7)
            (hSeal _ m6 _ X (Or.inr ⟨ws0, knBs, aad, inner, Rs,
              by rw [hws0L, hw1200, hinnerL]
                 simp only [↓reduceIte, AesGcm.aes256GcmWorkBytes],
              hknL, by rw [tls13RecordAad_length]; decide,
              by rw [hinnerL]; dsimp [AesGcm.gcmMaxPtBytes, innerLen]; omega,
              by dsimp only [Arg.val]; rw [tls13RecordAad_length]; rfl,
              by dsimp only [Arg.val]; rw [hinnerL],
              by dsimp only [Rs, Arg.val]; exact sep_ac hm6W,
              fun _ h => ⟨rfl, by rwa [hknTk, hknDp] at h⟩⟩))
            fun ⟨ok, ⟨⟩⟩ m7 ⟨hok1, hm7⟩ => ?_
          subst hok1; t_wp_unfold
          let Rz1 := Eq ((ctTag ++ List.replicate AesGcm.aes256GcmWorkBytes 0).At out5) ⋆
            Eq (aad.At out_ws) ⋆ Rs
          refine stepGcmMemzero_wp hZero (bs := knBs ++ inner) (n := 44 + innerLen) (R := Rz1)
            (by rw [List.length_append, hknL, hinnerL]; omega)
            (by rw [List.length_append, hknL, hinnerL])
            (by dsimp only [Arg.val, tls13RecordSealAes256AuxBytes]; rw [Nat.add_comm]
                exact HmacHkdf.add_u64_nat innerLen 44#64 (by omega) rfl)
            (by dsimp only [Rz1]; rw [← eq_append_off hknL (by rw [hknL, hinnerL]; omega),
                  ← hiptDef]; exact sep_ac hm7) fun m8 hm8 => ?_
          dsimp only [Rz1, Rs] at hm8; t_wp_unfold
          have hctTagL : ctTag.length = encLen := by
            have h := AesGcm.aes256GcmSeal_lengths (keyIvBs.take 32) nonce aad inner
            dsimp only [ctTag, AesGcm.aes256GcmSealBytes]
            rw [List.length_append, h.1, h.2, hinnerL]
          rw [eq_append_At out5 ctTag (List.replicate AesGcm.aes256GcmWorkBytes 0)
            (by rw [hctTagL, List.length_replicate]; dsimp only [AesGcm.aes256GcmWorkBytes]; omega),
            hctTagL] at hm8
          refine hQ m8 ?_
          rw [show tls13RecordSeal .aes256GcmSha384 ⟨keyIvBs.take 32, keyIvBs.drop 32⟩
                (UInt64.ofBitVec seq_num) contentBs ctype8 pad = aad ++ ctTag by
              dsimp only [tls13RecordSeal, tls13AeadSeal, aad, ctTag,
                AesGcm.aes256GcmSealBytes, encLen, inner, nonce]; rw [hinnerL],
            ← eq_append_off (tls13RecordAad_length encLen)
              (by rw [tls13RecordAad_length, hctTagL]; omega), ← hout5,
            show Eq ((List.replicate (innerLen + tls13RecordAes256SealWorkBytes) 0).At
                (out_ws + BitVec.ofNat 64 (5 + encLen))) =
                (Eq ((List.replicate AesGcm.aes256GcmWorkBytes 0).At
                    (out5 + BitVec.ofNat 64 encLen)) ⋆
                  Eq ((List.replicate (44 + innerLen) 0).At aux)) by
              rw [show innerLen + tls13RecordAes256SealWorkBytes =
                  AesGcm.aes256GcmWorkBytes + (44 + innerLen) by
                    dsimp only [tls13RecordAes256SealWorkBytes, AesGcm.aes256GcmWorkBytes,
                      tls13RecordSealAes256AuxBytes]; omega,
                HmacHkdf.rep_add_u8 AesGcm.aes256GcmWorkBytes (44 + innerLen) 0,
                eq_append_At (out_ws + BitVec.ofNat 64 (5 + encLen)) _ _
                  (by rw [List.length_replicate, List.length_replicate]
                      dsimp only [AesGcm.aes256GcmWorkBytes]; omega),
                List.length_replicate, hauxDef,
                show out_ws + BitVec.ofNat 64 (5 + encLen) = out5 + BitVec.ofNat 64 encLen by
                  rw [hout5, HmacHkdf.bv_add_ofNat_add]]; rfl]
          dsimp only [aad] at hm8; exact sep_ac hm8
        · rw [ite_eq_right (fun hv => henc hv.2.2.2)] at hspec
          rw [show (BitVec.ofNat 64 encLen).ule 65535 = false by
            simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : encLen < 2 ^ 64)]; omega]
          exact ⟨fun hf => Bool.noConfusion hf, fun _ => hspec⟩
      · rw [ite_eq_right (fun hv => hpd hv.2.2.1)] at hspec
        rw [show (ctype_and_pad >>> (8 : Nat)).ule 65535 = false by
          simp [BitVec.ule, hpadNat]; omega]
        exact ⟨fun hf => Bool.noConfusion hf, fun _ => hspec⟩
    · rw [ite_eq_right (fun hv => hcl hv.2.1)] at hspec
      rw [show content_len.ule 65535 = false by simp [BitVec.ule]; omega]
      exact ⟨fun hf => Bool.noConfusion hf, fun _ => hspec⟩
  · rw [ite_eq_right (fun hv => hct hv.1)] at hspec
    exact ⟨fun hne => absurd (BitVec.eq_of_toNat_eq (by
      rw [hctNat]; exact Classical.not_not.mp hct)) hne, fun _ => hspec⟩

/-- Active wiped scratch size for `tls13_record_open_aes256` (`1200` GCM + `52` aux = `1252` B;
the trailing `12` bytes of the `64`-byte aux allocation remain untouched). -/
@[expose] public def tls13RecordAes256OpenWipeBytes : Nat :=
  AesGcm.aes256GcmOpenWorkBytes + 52

/-- Functional contract for `tls13_record_open_aes256`. -/
@[expose] public def tls13RecordOpenAes256Spec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (out_ws, key_iv, seq_num, rec, rec_len, ()) m Q _ =>
    if 21 ≤ rec_len.toNat ∧ rec_len.toNat < 65541 then
      let innerLen := rec_len.toNat - 21
      ∃ (keyIvBs recBs : List UInt8) (R : Mem 64 → Prop),
        keyIvBs.length = 44 ∧ rec_len.toNat = recBs.length ∧
        (region out_ws (16 + innerLen + tls13RecordAes256OpenWorkBytes) ⋆
          Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At rec) ⋆ R) m ∧
        let keys : Tls13TrafficKeys := ⟨keyIvBs.take 32, keyIvBs.drop 32⟩
        match tls13RecordOpen .aes256GcmSha384 keys (UInt64.ofBitVec seq_num) recBs with
        | some (content, ct) =>
          ∀ m',
            let outBs := tls13UnpadMetaBytes content.length ct ++
              tls13PackInnerPlaintext content ct (innerLen - 1 - content.length)
            (Eq (outBs.At out_ws) ⋆
              Eq ((List.replicate tls13RecordAes256OpenWipeBytes 0).At
                (out_ws + BitVec.ofNat 64 (16 + innerLen))) ⋆
              region (out_ws + BitVec.ofNat 64 (16 + innerLen + tls13RecordAes256OpenWipeBytes))
                12 ⋆ Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At rec) ⋆ R) m' → Q (1#64, ()) m'
        | none =>
          if recBs.take 5 = tls13RecordAad (recBs.length - 5) then
            ∀ m', (Eq ((List.replicate (16 + innerLen) 0).At out_ws) ⋆
              Eq ((List.replicate tls13RecordAes256OpenWipeBytes 0).At
                (out_ws + BitVec.ofNat 64 (16 + innerLen))) ⋆
              region (out_ws + BitVec.ofNat 64 (16 + innerLen + tls13RecordAes256OpenWipeBytes))
                12 ⋆ Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At rec) ⋆ R) m' → Q (0#64, ()) m'
          else
            ∀ m', (region out_ws (16 + innerLen + tls13RecordAes256OpenWorkBytes) ⋆
              Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At rec) ⋆ R) m' → Q (0#64, ()) m'
    else Q (0#64, ()) m

public theorem tls13RecordOpenAes256_wp (Γ : Env)
    (hAad : ∀ xs m Q X, tls13BuildRecordAadSpec xs m Q X →
      Γ "tls13_build_record_aad" [i64, i64] [] xs m Q X)
    (hNonce : ∀ xs m Q X, tls13MakeNonceSpec xs m Q X →
      Γ "tls13_make_nonce" [i64, i64, i64] [] xs m Q X)
    (hZero : ∀ xs m Q X, AesGcm.gcmMemzeroSpec xs m Q X →
      Γ "gcm_memzero" [i64, i64] [] xs m Q X)
    (hUnpad : ∀ xs m Q X, tls13UnpadInnerCtSpec xs m Q X →
      Γ "tls13_unpad_inner_ct" [i64, i64, i64] [i64] xs m Q X)
    (hOpen : ∀ xs m Q X, AesGcm.aes256GcmOpenSpec xs m Q X →
      Γ "aes256_gcm_open" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hMask : ∀ xs m Q X, AesGcm.gcmCtMaskBytesSpec xs m Q X →
      Γ "gcm_ct_mask_bytes" [i64, i64, .bool] [] xs m Q X) :
    ∀ xs m Q X, tls13RecordOpenAes256Spec xs m Q X →
      Func.wp Γ tls13RecordOpenAes256Fn.body xs m Q X := by
  rintro ⟨(out_ws : BitVec 64), (key_iv : BitVec 64), (seq_num : BitVec 64),
    (rec : BitVec 64), (rec_len : BitVec 64), ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, tls13RecordOpenAes256Fn, tls13RecordOpenAes256Body]
  t_wp_unfold; dsimp only [tls13RecordOpenAes256Spec] at hspec
  by_cases hmin : 21 ≤ rec_len.toNat
  · rw [show (21 : BitVec 64).ule rec_len = true by simp [BitVec.ule]; omega]
    refine ⟨fun _ => ?_, fun hf => Bool.noConfusion hf⟩
    by_cases hmax : rec_len.toNat < 65541
    · rw [show rec_len.ult 65541 = true by simp [BitVec.ult]; omega]
      refine ⟨fun _ => ?_, fun hf => Bool.noConfusion hf⟩
      rw [ite_eq_left ⟨hmin, hmax⟩] at hspec
      rcases hspec with ⟨keyIvBs, recBs, R, hkivL, hrecL, hm, hQ⟩
      let encLen := rec_len.toNat - 5; let innerLen := rec_len.toNat - 21
      rw [show rec_len - 5 = BitVec.ofNat 64 encLen by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 5 ≤ rec_len.toNat; omega)),
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl,
        show BitVec.ofNat 64 encLen - (16 : BitVec 64) = BitVec.ofNat 64 innerLen by
          rw [show (16 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
            HmacHkdf.bv64_sub_nat encLen 16 (by omega) (by omega),
            show encLen - 16 = innerLen by omega]]
      obtain ⟨out_pt, aux, w1200, hoptDef, hauxDef, hw1200⟩ :
          ∃ a b c, a = out_ws + 16#64 ∧ b = a + BitVec.ofNat 64 innerLen + 1200#64 ∧
            c = innerLen + 1200 := ⟨_, _, _, rfl, rfl, rfl⟩
      have hspOut : region out_ws (16 + innerLen + tls13RecordAes256OpenWorkBytes) =
          (region out_ws 16 ⋆ region out_pt w1200 ⋆ region aux 5 ⋆
            region (aux + 5#64) 3 ⋆ region (aux + 8#64) 32 ⋆ region (aux + 40#64) 12 ⋆
            region (aux + 52#64) 12) := by
        rw [show 16 + innerLen + tls13RecordAes256OpenWorkBytes =
              16 + (w1200 + (5 + (3 + (32 + (12 + 12))))) by
              rw [hw1200]; dsimp [tls13RecordAes256OpenWorkBytes,
                AesGcm.aes256GcmOpenWorkBytes, tls13RecordOpenAes256AuxBytes]; omega,
          region_split (by omega), region_split (by omega), region_split (by omega),
          region_split (by omega), region_split (by omega), region_split (by omega),
          show out_ws + 16#64 + BitVec.ofNat 64 w1200 = aux by
            rw [hauxDef, hoptDef, hw1200, ← bv_add_ofNat, ← BitVec.add_assoc], ← hoptDef]
        simp only [HmacHkdf.bv_add_ofNat_add, Nat.reduceAdd, sep_assoc]
      rw [show out_ws + (16 : BitVec 64) = out_pt from hoptDef.symm,
        show out_pt + BitVec.ofNat 64 innerLen + BitVec.ofNat 64 AesGcm.aes256GcmOpenWorkBytes = aux
          from hauxDef.symm]
      have hmS := hm; rw [hspOut] at hmS; let aad := tls13RecordAad encLen
      have haadL : aad.length = 5 := tls13RecordAad_length encLen
      let Raux := region (aux + 5#64) 3 ⋆ region (aux + 8#64) 32 ⋆ region (aux + 40#64) 12 ⋆
        region (aux + 52#64) 12
      let Ra := region out_ws 16 ⋆ region out_pt w1200 ⋆ Raux ⋆
        Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At rec) ⋆ R
      refine stepAad_wp hAad (n := encLen) (R := Ra)
        (by dsimp only [Arg.val]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
        (by dsimp only [Ra, Raux]; exact sep_ac hmS) fun m1 hm1 => ?_
      dsimp only [Ra] at hm1; t_wp_unfold
      have hRec5 : (recBs.take 5).length = 5 := List.length_take_of_le (by omega)
      have hRecSplit : Eq (recBs.At rec) =
          (Eq ((recBs.take 5).At rec) ⋆ Eq ((recBs.drop 5).At (rec + 5#64))) := by
        conv => lhs; rw [← List.take_append_drop 5 recBs]
        rw [eq_append_At rec _ _ (by rw [hRec5, List.length_drop]; omega), hRec5]
      rw [hRecSplit] at hm1
      let Rrest1 := Eq ((recBs.drop 5).At (rec + 5#64)) ⋆ region out_ws 16 ⋆
        region out_pt w1200 ⋆ Raux ⋆ Eq (keyIvBs.At key_iv) ⋆ R
      have hmRec : (Eq ((recBs.take 5).At rec) ⋆ (Eq (aad.At aux) ⋆ Rrest1)) m1 := by
        dsimp only [Rrest1]; exact sep_ac hm1
      have hmAad : (Eq (aad.At aux) ⋆ (Eq ((recBs.take 5).At rec) ⋆ Rrest1)) m1 := by
        dsimp only [Rrest1]; exact sep_ac hm1
      let lr := fun i (hi : i < 5) => loadu8_At (i := i) (by omega) (by rw [hRec5]; decide) hmRec
      let la := fun i (hi : i < 5) => loadu8_At (i := i) (by omega) (by rw [haadL]; decide) hmAad
      have hr0 := lr 0 (by decide); have ha0 := la 0 (by decide)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hr0 ha0
      refine ⟨_, hr0, _, ha0, _, lr 1 (by decide), _, la 1 (by decide), _, lr 2 (by decide),
        _, la 2 (by decide), _, lr 3 (by decide), _, la 3 (by decide),
        _, lr 4 (by decide), _, la 4 (by decide), ?_⟩
      have hhdrIff := bv8_or5_xor_eq_zero_iff hRec5 haadL
      have hopenBnd : ¬ (recBs.length < 5 + 16 ∨ 5 + 65536 ≤ recBs.length) := by omega
      have hencRec : recBs.length - 5 = encLen := by omega
      refine ⟨fun hEq => ?_, fun hNe => ?_⟩
      · have hhdr : recBs.take 5 = aad := hhdrIff.mp hEq
        have hk32L : (keyIvBs.take 32).length = 32 := List.length_take_of_le (by omega)
        have hKeySplit := split_keyIv (key_iv := key_iv) (klen := 32) hkivL (by decide)
        rw [hKeySplit] at hm1
        let Rk := Eq (aad.At aux) ⋆ region out_ws 16 ⋆ region out_pt w1200 ⋆ region (aux + 5#64) 3 ⋆
          region (aux + 40#64) 12 ⋆ region (aux + 52#64) 12 ⋆
          Eq ((keyIvBs.drop 32).At (key_iv + 32#64)) ⋆ Eq ((recBs.take 5).At rec) ⋆
          Eq ((recBs.drop 5).At (rec + 5#64)) ⋆ R
        rw [show aux + (8 : BitVec 64) = aux + 8#64 from rfl]
        refine copyAeadKeyK_true_wp (keyBs := keyIvBs.take 32) (R := Rk) hk32L
          (by dsimp only [Rk, Raux] at hm1 ⊢; exact sep_ac hm1) fun m2 hm2 => ?_
        dsimp only [Rk] at hm2; t_wp_unfold
        let nonce := tls13RecordNonce (keyIvBs.drop 32) (UInt64.ofBitVec seq_num)
        have hnonceL : nonce.length = 12 := tls13RecordNonce_length _ _ (by simp [hkivL])
        rw [show aux + 8#64 + (32 : BitVec 64) = aux + 40#64 by rw [BitVec.add_assoc]; rfl,
          show key_iv + (32 : BitVec 64) = key_iv + 32#64 from rfl]
        let Rn := Eq ((keyIvBs.take 32).At (aux + 8#64)) ⋆ Eq ((keyIvBs.take 32).At key_iv) ⋆
          Eq (aad.At aux) ⋆ region out_ws 16 ⋆ region out_pt w1200 ⋆ region (aux + 5#64) 3 ⋆
          region (aux + 52#64) 12 ⋆ Eq ((recBs.take 5).At rec) ⋆
          Eq ((recBs.drop 5).At (rec + 5#64)) ⋆ R
        refine stepNonce_wp hNonce (ivBs := keyIvBs.drop 32) (R := Rn) (by simp [hkivL])
          (by dsimp only [Rn]; exact sep_ac hm2) fun m3 hm3 => ?_
        dsimp only [Rn] at hm3; t_wp_unfold; let knBs := keyIvBs.take 32 ++ nonce
        have hknL : knBs.length = 44 := by simp [knBs, hk32L, hnonceL]
        have hEqKn : (Eq ((keyIvBs.take 32).At (aux + 8#64)) ⋆ Eq (nonce.At (aux + 40#64))) =
            Eq (knBs.At (aux + 8#64)) := by
          rw [show aux + 40#64 = aux + 8#64 + 32#64 by rw [BitVec.add_assoc]; rfl]
          exact eq_append_off hk32L (by rw [hk32L, hnonceL]; decide)
        let Ro := Eq (aad.At aux) ⋆ region out_ws 16 ⋆ region (aux + 5#64) 3 ⋆
          region (aux + 52#64) 12 ⋆ Eq (keyIvBs.At key_iv) ⋆ R
        have hm3S : (region out_pt w1200 ⋆ (Eq (knBs.At (aux + 8#64)) ⋆
            Eq ((recBs.take 5).At rec) ⋆ Eq ((recBs.drop 5).At (rec + 5#64)) ⋆ Ro)) m3 := by
          dsimp only [Ro]; rw [← hEqKn, hKeySplit]; exact sep_ac hm3
        obtain ⟨ws0, hws0L, hm3W⟩ := region_sep_elim hm3S; rw [hw1200] at hws0L
        let ctTag := recBs.drop 5
        have hctTagL : ctTag.length = innerLen + 16 := by simp [ctTag, innerLen]; omega
        have hknTk : knBs.take 32 = keyIvBs.take 32 := by simp [knBs, hk32L]
        have hknDp : knBs.drop 32 = nonce := by simp [knBs, hk32L]
        let opened := AesGcm.aes256GcmOpen (keyIvBs.take 32) nonce aad
          (ctTag.take innerLen) (ctTag.drop innerLen)
        let ptOut := opened.getD (List.replicate innerLen 0)
        have hptOutL : ptOut.length = innerLen := by
          have h := gcmOpen_out_length true (keyIvBs.take 32) nonce aad
            (ctTag.take innerLen) (ctTag.drop innerLen)
          have htk : (ctTag.take innerLen).length = innerLen := List.length_take_of_le (by omega)
          simpa [ptOut, opened, htk] using h
        refine HmacHkdf.stepCall (fun (rcA, ()) m4 =>
            rcA = (if opened.isSome then 1#64 else 0#64) ∧
            (Eq ((ptOut ++ List.replicate AesGcm.aes256GcmOpenWorkBytes 0).At out_pt) ⋆
              Eq (knBs.At (aux + 8#64)) ⋆ Eq ((recBs.take 5).At rec) ⋆
              Eq (ctTag.At (rec + 5#64)) ⋆ Ro) m4)
          (hOpen _ m3 _ X (Or.inr ⟨ws0, knBs, recBs.take 5, ctTag, innerLen, Ro,
            hctTagL, hws0L, hknL, by rw [hRec5]; decide,
            by dsimp [AesGcm.gcmMaxPtBytes, innerLen]; omega,
            by dsimp only [Arg.val]; rw [hRec5]; rfl,
            by dsimp only [Arg.val]; rw [show innerLen + 16 = encLen by omega],
            by dsimp only [Arg.val]; exact sep_ac hm3W, fun _ h => by
              dsimp only [Arg.val] at h ⊢; rw [hknTk, hknDp, hhdr] at h ⊢; exact ⟨rfl, h⟩⟩))
          fun ⟨rcA, ⟨⟩⟩ m4 ⟨hrcA, hm4⟩ => ?_
        subst hrcA; dsimp only [Ro] at hm4
        rw [eq_append_At out_pt ptOut (List.replicate AesGcm.aes256GcmOpenWorkBytes 0)
          (by rw [hptOutL, List.length_replicate]
              dsimp only [AesGcm.aes256GcmOpenWorkBytes]; omega), hptOutL] at hm4
        let uSt := tls13UnpadRevLoop ptOut ptOut.length (false, 0, 0)
        let Ru := Eq ((List.replicate AesGcm.aes256GcmOpenWorkBytes 0).At
            (out_pt + BitVec.ofNat 64 innerLen)) ⋆ Eq (knBs.At (aux + 8#64)) ⋆
          Eq ((recBs.take 5).At rec) ⋆ Eq (ctTag.At (rec + 5#64)) ⋆
          Eq (aad.At aux) ⋆ region (aux + 5#64) 3 ⋆ region (aux + 52#64) 12 ⋆
          Eq (keyIvBs.At key_iv) ⋆ R
        refine HmacHkdf.stepCall (fun (rcU, ()) m5 => rcU = (if uSt.1 then 1#64 else 0#64) ∧
            (Eq (ptOut.At out_pt) ⋆ Eq ((tls13UnpadMetaBytes uSt.2.1 uSt.2.2).At out_ws) ⋆ Ru) m5)
          (hUnpad _ m4 _ X ⟨ptOut, Ru, by
              dsimp only [Arg.val]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hptOutL],
            by dsimp only [Ru, Arg.val]; exact sep_ac hm4, fun _ h => ⟨rfl, h⟩⟩)
          fun ⟨rcU, ⟨⟩⟩ m5 ⟨hrcU, hm5⟩ => ?_
        subst hrcU; dsimp only [Ru] at hm5; t_wp_unfold
        rw [show ((if opened.isSome then (1#64 : BitVec 64) else 0#64) &&&
            (if uSt.1 then 1#64 else 0#64)) = if opened.isSome && uSt.1 then 1#64 else 0#64 by
              cases opened.isSome <;> cases uSt.1 <;> decide,
          show (((if opened.isSome && uSt.1 then (1#64 : BitVec 64) else 0#64) : BitVec 64) ==
            (1 : BitVec 64)) = (opened.isSome && uSt.1) by
              cases opened.isSome && uSt.1 <;> decide]
        let outComb := tls13UnpadMetaBytes uSt.2.1 uSt.2.2 ++ ptOut
        let maskedOut :=
          if opened.isSome && uSt.1 then outComb else List.replicate (16 + innerLen) 0
        have houtCombL : outComb.length = 16 + innerLen := by
          simp [outComb, tls13UnpadMetaBytes_length, hptOutL]
        have hOutMerge : (Eq ((tls13UnpadMetaBytes uSt.2.1 uSt.2.2).At out_ws) ⋆
            Eq (ptOut.At out_pt)) = Eq (outComb.At out_ws) := by
          rw [hoptDef]; exact eq_append_off (tls13UnpadMetaBytes_length _ _)
            (by rw [tls13UnpadMetaBytes_length, hptOutL]; omega)
        let Rm := Eq ((List.replicate AesGcm.aes256GcmOpenWorkBytes 0).At
            (out_pt + BitVec.ofNat 64 innerLen)) ⋆ Eq (knBs.At (aux + 8#64)) ⋆
          Eq (aad.At aux) ⋆ region (aux + 5#64) 3 ⋆ region (aux + 52#64) 12 ⋆
          Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At rec) ⋆ R
        refine HmacHkdf.stepCall (fun () m6 => (Eq (maskedOut.At out_ws) ⋆ Rm) m6)
          (hMask _ m5 _ X ⟨outComb, Rm, by omega, by
              rw [houtCombL, BitVec.add_comm, Nat.add_comm 16 innerLen]
              exact HmacHkdf.add_u64_nat innerLen (c := 16) 16 (by omega),
            by dsimp only [Rm, Arg.val]; rw [← hOutMerge, hRecSplit]
               dsimp only [ctTag] at hm5; exact sep_ac hm5,
            fun _ h => by dsimp only [maskedOut]; rwa [houtCombL] at h⟩) fun () m6 hm6 => ?_
        dsimp only [Rm] at hm6
        let Rz := Eq (maskedOut.At out_ws) ⋆
          Eq ((List.replicate AesGcm.aes256GcmOpenWorkBytes 0).At
            (out_pt + BitVec.ofNat 64 innerLen)) ⋆ region (aux + 52#64) 12 ⋆
          Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At rec) ⋆ R
        obtain ⟨pad3, hpad3L, hm6P⟩ := region_sep_elim (by
          dsimp only [Rz]; exact sep_ac hm6 :
          (region (aux + 5#64) 3 ⋆ (Eq (aad.At aux) ⋆ Eq (knBs.At (aux + 8#64)) ⋆ Rz)) m6)
        let aux52 := aad ++ pad3 ++ knBs
        refine stepGcmMemzero_wp hZero (bs := aux52) (n := 52) (R := Rz)
          (by simp [aux52, haadL, hpad3L, hknL]) (by simp [aux52, haadL, hpad3L, hknL]) rfl
          (by rw [show Eq (aux52.At aux) =
                (Eq (aad.At aux) ⋆ Eq (pad3.At (aux + 5#64)) ⋆ Eq (knBs.At (aux + 8#64))) by
                dsimp only [aux52]
                rw [eq_append_At aux (aad ++ pad3) knBs (by simp [haadL, hpad3L, hknL]),
                  eq_append_At aux aad pad3 (by simp [haadL, hpad3L]), haadL, List.length_append,
                  haadL, hpad3L]]; exact sep_ac hm6P) fun m7 hm7 => ?_
        dsimp only [Rz] at hm7; t_wp_unfold
        have hPad52 : aux + 52#64 =
            out_ws + BitVec.ofNat 64 (16 + innerLen + tls13RecordAes256OpenWipeBytes) := by
          rw [hauxDef, hoptDef]
          simp only [tls13RecordAes256OpenWipeBytes, AesGcm.aes256GcmOpenWorkBytes]
          rw [HmacHkdf.bv_add_ofNat_add, HmacHkdf.bv_add_ofNat_add, HmacHkdf.bv_add_ofNat_add,
            ← Nat.add_assoc]
        have hm7' : (Eq (maskedOut.At out_ws) ⋆
            Eq ((List.replicate tls13RecordAes256OpenWipeBytes 0).At
              (out_ws + BitVec.ofNat 64 (16 + innerLen))) ⋆
            region (out_ws + BitVec.ofNat 64 (16 + innerLen + tls13RecordAes256OpenWipeBytes)) 12 ⋆
            Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At rec) ⋆ R) m7 := by
          rw [← hPad52, show Eq ((List.replicate tls13RecordAes256OpenWipeBytes 0).At
                (out_ws + BitVec.ofNat 64 (16 + innerLen))) =
              (Eq ((List.replicate AesGcm.aes256GcmOpenWorkBytes 0).At
                  (out_pt + BitVec.ofNat 64 innerLen)) ⋆
                Eq ((List.replicate 52 0).At aux)) by
            rw [show tls13RecordAes256OpenWipeBytes = AesGcm.aes256GcmOpenWorkBytes + 52 from rfl,
              HmacHkdf.rep_add_u8 AesGcm.aes256GcmOpenWorkBytes 52 0,
              eq_append_At (out_ws + BitVec.ofNat 64 (16 + innerLen)) _ _
                (by rw [List.length_replicate, List.length_replicate]; decide),
              List.length_replicate, hauxDef,
              show out_ws + BitVec.ofNat 64 (16 + innerLen) = out_pt + BitVec.ofNat 64 innerLen by
                rw [hoptDef, HmacHkdf.bv_add_ofNat_add]]; rfl]; exact sep_ac hm7
        rw [show tls13RecordOpen .aes256GcmSha384 ⟨keyIvBs.take 32, keyIvBs.drop 32⟩
              (UInt64.ofBitVec seq_num) recBs =
            Option.bind opened tls13UnpadInnerPlaintext by
          dsimp only [tls13RecordOpen, tls13AeadOpen]
          rw [ite_eq_right hopenBnd, hencRec, hhdr, beq_self_eq_true, ite_eq_left rfl,
            ite_eq_right (by change ¬ ctTag.length < 16; omega),
            show (recBs.drop 5).length - 16 = innerLen by
              change ctTag.length - 16 = innerLen; omega]
          dsimp only [Option.bind, opened, aad, ctTag, nonce]
          cases AesGcm.aes256GcmOpen (keyIvBs.take 32)
              (tls13RecordNonce (keyIvBs.drop 32) (UInt64.ofBitVec seq_num))
              (tls13RecordAad encLen) ((recBs.drop 5).take innerLen)
              ((recBs.drop 5).drop innerLen) <;> rfl] at hQ
        cases hOp : opened with
        | none =>
          rw [hOp] at hQ; dsimp only [Option.bind] at hQ; rw [hencRec, ite_eq_left hhdr] at hQ
          simpa [hOp, maskedOut] using hQ m7 (by simpa [hOp, maskedOut] using hm7')
        | some inner =>
          have hptEq : ptOut = inner := by dsimp only [ptOut]; rw [hOp]; rfl
          have hinnerL : inner.length = innerLen := hptEq ▸ hptOutL
          rw [hOp] at hQ; dsimp only [Option.bind] at hQ
          have huBridge := tls13UnpadInnerCt_spec_unpad inner; dsimp only at huBridge
          have huEq : uSt = tls13UnpadRevLoop inner inner.length (false, 0, 0) := by
            dsimp only [uSt]; rw [hptEq]
          cases hu : uSt.1 with
          | false =>
            rw [show tls13UnpadInnerPlaintext inner = none by
              rw [← huBridge.1]; rw [← huEq]; simp [hu]] at hQ
            dsimp only at hQ; rw [hencRec, ite_eq_left hhdr] at hQ
            simpa [hOp, hu, maskedOut] using hQ m7 (by simpa [hOp, hu, maskedOut] using hm7')
          | true =>
            have husome : tls13UnpadInnerPlaintext inner = some (inner.take uSt.2.1, uSt.2.2) := by
              rw [← huBridge.1]; rw [← huEq]; simp [hu]
            have htkL : (inner.take uSt.2.1).length = uSt.2.1 :=
              List.length_take_of_le (Nat.le_of_lt (huEq ▸ huBridge.2.1 (huEq ▸ hu)))
            have hpack := (tls13UnpadInnerPlaintext_eq_some_pack _ _ _ husome).2
            rw [hinnerL] at hpack; rw [husome] at hQ; dsimp only at hQ
            have houtEq : outComb = tls13UnpadMetaBytes (inner.take uSt.2.1).length uSt.2.2 ++
                tls13PackInnerPlaintext (inner.take uSt.2.1) uSt.2.2
                  (innerLen - 1 - (inner.take uSt.2.1).length) := by
              dsimp only [outComb]; rw [hptEq, ← hpack, htkL]
            simpa [hOp, hu, maskedOut] using
              hQ m7 (by simpa [hOp, hu, maskedOut, houtEq] using hm7')
      · have hneHdr : recBs.take 5 ≠ aad := fun he => hNe (hhdrIff.mpr he)
        refine stepGcmMemzero_wp hZero (bs := aad) (n := 5) (R := Ra)
          (by rw [haadL]; decide) haadL rfl
          (by dsimp only [Ra]; rw [← hRecSplit] at hm1; exact sep_ac hm1) fun m2 hm2 => ?_
        dsimp only [Ra, Raux] at hm2; t_wp_unfold
        rw [show tls13RecordOpen .aes256GcmSha384 ⟨keyIvBs.take 32, keyIvBs.drop 32⟩
              (UInt64.ofBitVec seq_num) recBs = none by
          dsimp only [tls13RecordOpen]; rw [ite_eq_right hopenBnd, hencRec]
          simp only [aad, show (recBs.take 5 == aad) = false from
            Bool.eq_false_iff.mpr fun h => hneHdr (eq_of_beq h), Bool.false_eq_true, ↓reduceIte]]
          at hQ; dsimp only at hQ; rw [hencRec, ite_eq_right hneHdr] at hQ
        have hm2' : (region out_ws (16 + innerLen + tls13RecordAes256OpenWorkBytes) ⋆
            (Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At rec) ⋆ R)) m2 := by
          rw [hspOut]
          exact sep_mono (sep_mono2 (sep_mono2 (sep_mono2 (sep_mono2 (sep_mono2 (sep_mono2
            (fun _ h => h) (fun _ h => h)) rep0_to_reg) (fun _ h => h)) (fun _ h => h))
            (fun _ h => h)) (fun _ h => h)) (sep_ac hm2)
        dsimp only [innerLen] at hm2'; exact hQ m2 (sep_ac hm2')
    · rw [ite_eq_right (fun hv => hmax hv.2)] at hspec
      rw [show rec_len.ult 65541 = false by simp [BitVec.ult]; omega]
      exact ⟨fun hf => Bool.noConfusion hf, fun _ => hspec⟩
  · rw [ite_eq_right (fun hv => hmin hv.1)] at hspec
    rw [show (21 : BitVec 64).ule rec_len = false by simp [BitVec.ule]; omega]
    exact ⟨fun hf => Bool.noConfusion hf, fun _ => hspec⟩

/-- Complete functional contract environment for `tls13RecordAes256Mod` (`25` functions). -/
@[expose] public def tls13RecordAes256Env : Env :=
  tls13RecordAesEnvOf "tls13_record_seal_aes256" tls13RecordSealAes256Spec
    "tls13_record_open_aes256" tls13RecordOpenAes256Spec

private theorem aesGcmEnv_refines_recordAes256 :
    ∀ g as bs xs m P E, AesGcm.aesGcmEnv g as bs xs m P E →
      tls13RecordAes256Env g as bs xs m P E :=
  aesGcmEnv_refines_recordAesOf (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)
private theorem tls13RecordAes256Mod_fn_wf : ∀ fn ∈ tls13RecordAes256Mod.fns, fn.Wf := by
  intro fn h; rcases List.mem_append.mp h with hA | hT
  · exact moduleOk_fn_wf AesGcm.aesGcmMod_ok hA
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl <;> first
      | exact tls13MakeNonce_wf | exact tls13BuildRecordAad_wf | exact tls13UnpadInnerCt_wf
      | exact tls13RecordSealAes256_wf | exact tls13RecordOpenAes256_wf

/-- Closed `ModuleOk` certificate for all 25 functions in `tls13RecordAes256Mod` (`<= std3`). -/
public theorem tls13RecordAes256Mod_ok : ModuleOk tls13RecordAes256Env tls13RecordAes256Mod :=
  Module.moduleOk_of_checkAcyclic tls13RecordAes256Mod_acyclic tls13RecordAes256Mod_fn_wf
    fun fn h xs m Q X hc => by
      let lift256 {f : Sym} {as rs : List Ty} {S : Spec as rs}
          (hEq : AesGcm.aesGcmEnv f as rs = S) :
          ∀ xs m Q X, S xs m Q X → tls13RecordAes256Env f as rs xs m Q X :=
        fun xs m Q X h => aesGcmEnv_refines_recordAes256 f as rs xs m Q X (hEq.symm ▸ h)
      rcases List.mem_append.mp h with hA | hT
      · refine moduleOk_fn_wp AesGcm.aesGcmMod_ok aesGcmEnv_refines_recordAes256 hA ?_ xs m Q X hc
        intro _ _ _ _ hsp
        simp only [AesGcm.aesGcmFns, List.mem_cons, List.not_mem_nil, or_false] at hA
        rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hsp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
        rcases hT with rfl | rfl | rfl | rfl | rfl
        · exact tls13MakeNonce_wp tls13RecordAes256Env xs m Q X hc
        · exact tls13BuildRecordAad_wp tls13RecordAes256Env xs m Q X hc
        · exact tls13UnpadInnerCt_wp tls13RecordAes256Env xs m Q X hc
        · exact tls13RecordSealAes256_wp _ (fun _ _ _ _ hs => hs) (fun _ _ _ _ hs => hs)
            (lift256 rfl) (lift256 rfl) xs m Q X hc
        · exact tls13RecordOpenAes256_wp _ (fun _ _ _ _ hs => hs) (fun _ _ _ _ hs => hs)
            (lift256 rfl) (fun _ _ _ _ hs => hs) (lift256 rfl) (lift256 rfl) xs m Q X hc

end LeanQbe.T.Examples.Crypto.Tls13
