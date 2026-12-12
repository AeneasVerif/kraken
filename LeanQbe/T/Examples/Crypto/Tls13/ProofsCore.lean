/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Examples.Crypto.Tls13.Program
public import LeanQbe.T.Examples.Crypto.HmacHkdf.Cert
public import LeanQbe.T.Examples.Crypto.ChaChaPoly.Proofs
public import LeanQbe.T.Examples.Crypto.CtKit
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.WfLemmas
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.WPGenConjLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.OpsLemmas
/-!
# Core TLS 1.3 IR Well-Formedness, Helper WP/CT, `KeySched256`, & `RecordChaCha` (`ProofsCore`)
Arch-free (`0` ISA imports, `<= std3`) verification core for `Fn.Wf`, `checkAcyclic`, static DOIT
safety, shared helper WP/`ObsSem.ct`, `tls13KeySched256Mod`, and `tls13RecordChaChaMod`.
-/
set_option autoImplicit false
namespace LeanQbe.T.Examples.Crypto.Tls13
open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.SemExt
open LeanQbe.T.Examples.Crypto LeanQbe.T.Examples.Crypto.CtKit
/-! ## 1. `Fn.Wf`, Acyclicity, & Static DOIT Safety -/
public theorem tls13EncodeHkdfLabel_wf : Fn.Wf tls13EncodeHkdfLabelFn := by t_wf_reify
public theorem tls13DeriveSecret256_wf : Fn.Wf tls13DeriveSecret256Fn := by t_wf_reify
public theorem tls13DeriveKeyIv256_wf : Fn.Wf tls13DeriveKeyIv256Fn := by t_wf_reify
public theorem tls13KeySched256Entry_wf : Fn.Wf tls13KeySched256EntryFn := by t_wf_reify
public theorem tls13DeriveSecret384_wf : Fn.Wf tls13DeriveSecret384Fn := by t_wf_reify
public theorem tls13DeriveKeyIv384_wf : Fn.Wf tls13DeriveKeyIv384Fn := by t_wf_reify
public theorem tls13KeySched384Entry_wf : Fn.Wf tls13KeySched384EntryFn := by t_wf_reify
public theorem tls13MakeNonce_wf : Fn.Wf tls13MakeNonceFn := by t_wf_reify
public theorem tls13BuildRecordAad_wf : Fn.Wf tls13BuildRecordAadFn := by t_wf_reify
public theorem tls13UnpadInnerCt_wf : Fn.Wf tls13UnpadInnerCtFn := by t_wf_reify
public theorem tls13RecordSealAes128_wf : Fn.Wf tls13RecordSealAes128Fn := by t_wf_reify
public theorem tls13RecordOpenAes128_wf : Fn.Wf tls13RecordOpenAes128Fn := by t_wf_reify
public theorem tls13RecordSealChaCha20_wf : Fn.Wf tls13RecordSealChaCha20Fn := by t_wf_reify
public theorem tls13RecordOpenChaCha20_wf : Fn.Wf tls13RecordOpenChaCha20Fn := by t_wf_reify
public theorem tls13KeySched256Mod_acyclic : tls13KeySched256Mod.checkAcyclic = true := by
  t_kernel_rfl
public theorem tls13KeySched384Mod_acyclic : tls13KeySched384Mod.checkAcyclic = true := by
  t_kernel_rfl
public theorem tls13RecordAesMod_acyclic : tls13RecordAesMod.checkAcyclic = true := by t_kernel_rfl
public theorem tls13RecordChaChaMod_acyclic : tls13RecordChaChaMod.checkAcyclic = true := by
  t_kernel_rfl
public theorem tls13KeySched256Mod_doitSafe :
    tls13KeySched256Mod.fns.all fnIsDoitSafe = true := by t_kernel_rfl
public theorem tls13KeySched384Mod_doitSafe :
    tls13KeySched384Mod.fns.all fnIsDoitSafe = true := by t_kernel_rfl
public theorem tls13RecordAesMod_doitSafe : tls13RecordAesMod.fns.all fnIsDoitSafe = true := by
  t_kernel_rfl
public theorem tls13RecordChaChaMod_doitSafe :
    tls13RecordChaChaMod.fns.all fnIsDoitSafe = true := by t_kernel_rfl
/-! ## 2. Shared Helper Arithmetic, Memory, WP, & Constant-Time Proofs -/
private theorem list_split_mem {α : Type _} {x : α} :
    ∀ {xs : List α}, x ∈ xs → ∃ pre post, xs = pre ++ x :: post
  | [], h => nomatch h
  | y :: ys, h => match List.mem_cons.mp h with
    | Or.inl rfl => ⟨[], ys, rfl⟩
    | Or.inr hy => let ⟨p, q, heq⟩ := list_split_mem hy; ⟨y :: p, q, congrArg (y :: ·) heq⟩
private theorem moduleOk_fn_wf {Γ : Env} {M : Module} (hM : ModuleOk Γ M) {fn : Fn}
    (hmem : fn ∈ M.fns) : fn.Wf :=
  let ⟨pre, post, hsplit⟩ := list_split_mem hmem; (hM.fnsOk pre fn post hsplit).1
private theorem moduleOk_fn_wp {Γ₀ Γ₁ : Env} {M : Module} (hM : ModuleOk Γ₀ M)
    (hΓ : ∀ g as bs xs m P E, Γ₀ g as bs xs m P E → Γ₁ g as bs xs m P E) {fn : Fn}
    (hmem : fn ∈ M.fns)
    (hEq : ∀ xs m Q X, Γ₁ fn.name fn.as fn.rs xs m Q X → Γ₀ fn.name fn.as fn.rs xs m Q X) :
    ∀ xs m Q X, Γ₁ fn.name fn.as fn.rs xs m Q X → Func.wp Γ₁ fn.body xs m Q X :=
  let ⟨pre, post, hs⟩ := list_split_mem hmem
  fun xs m Q X h => wp_env_mono hΓ _ m ((hM.fnsOk pre fn post hs).2.2 xs m Q X (hEq xs m Q X h))
private theorem bytes_to_reg {a : BitVec 64} {bs : List UInt8} {n : Nat}
    (hn : bs.length = n) : ∀ f, Eq (bs.At a) f → region a n f := fun _ hf => ⟨bs, hn, hf.symm⟩
private theorem rep0_to_reg {a : BitVec 64} {n : Nat} :
    ∀ f, Eq ((List.replicate n (0 : UInt8)).At a) f → region a n f :=
  bytes_to_reg List.length_replicate
private theorem eq_append_off {base : BitVec 64} {off : Nat} {a b : List UInt8}
    (ha : a.length = off) (hfit : a.length + b.length ≤ 2 ^ 64) :
    (Eq (a.At base) ⋆ Eq (b.At (base + BitVec.ofNat 64 off))) = Eq ((a ++ b).At base) := by
  rw [eq_append_At base a b hfit, ha]
private theorem eq_append6_off {base : BitVec 64} {a b c d e f : List UInt8}
    {n0 n1 n2 n3 n4 n5 : Nat}
    (h0 : a.length = n0) (h1 : b.length = n1) (h2 : c.length = n2) (h3 : d.length = n3)
    (h4 : e.length = n4) (h5 : f.length = n5) (hfit : n0 + n1 + n2 + n3 + n4 + n5 ≤ 2 ^ 64) :
    Eq ((a ++ b ++ c ++ d ++ e ++ f).At base) =
      (Eq (a.At base) ⋆ Eq (b.At (base + BitVec.ofNat 64 n0)) ⋆
       Eq (c.At (base + BitVec.ofNat 64 (n0 + n1))) ⋆
       Eq (d.At (base + BitVec.ofNat 64 (n0 + n1 + n2))) ⋆
       Eq (e.At (base + BitVec.ofNat 64 (n0 + n1 + n2 + n3))) ⋆
       Eq (f.At (base + BitVec.ofNat 64 (n0 + n1 + n2 + n3 + n4)))) := by
  have l1 : (a ++ b).length = n0 + n1 := by rw [List.length_append, h0, h1]
  have l2 : (a ++ b ++ c).length = n0 + n1 + n2 := by rw [List.length_append, l1, h2]
  have l3 : (a ++ b ++ c ++ d).length = n0 + n1 + n2 + n3 := by rw [List.length_append, l2, h3]
  have l4 : (a ++ b ++ c ++ d ++ e).length = n0 + n1 + n2 + n3 + n4 := by
    rw [List.length_append, l3, h4]
  rw [← eq_append_off l4 (by omega), ← eq_append_off l3 (by omega), ← eq_append_off l2 (by omega),
    ← eq_append_off l1 (by omega), ← eq_append_off h0 (by omega)]
private theorem eq_append5_off {base : BitVec 64} {a b c d e : List UInt8} {n0 n1 n2 n3 n4 : Nat}
    (h0 : a.length = n0) (h1 : b.length = n1) (h2 : c.length = n2) (h3 : d.length = n3)
    (h4 : e.length = n4) (hfit : n0 + n1 + n2 + n3 + n4 ≤ 2 ^ 64) :
    Eq ((a ++ b ++ c ++ d ++ e).At base) =
      (Eq (a.At base) ⋆ Eq (b.At (base + BitVec.ofNat 64 n0)) ⋆
       Eq (c.At (base + BitVec.ofNat 64 (n0 + n1))) ⋆
       Eq (d.At (base + BitVec.ofNat 64 (n0 + n1 + n2))) ⋆
       Eq (e.At (base + BitVec.ofNat 64 (n0 + n1 + n2 + n3)))) := by
  simpa only [List.append_nil, ← eq_nil_At, sep_emp] using
    eq_append6_off h0 h1 h2 h3 h4 (f := []) (n5 := 0) rfl (by omega)
private theorem rpeel {base : BitVec 64} (off sz nextOff nextRem : Nat) {rem : Nat}
    (h1 : off + sz = nextOff) (h2 : sz + nextRem = rem) (h3 : rem ≤ 2 ^ 64) :
    region (base + BitVec.ofNat 64 off) rem =
      (region (base + BitVec.ofNat 64 off) sz ⋆
        region (base + BitVec.ofNat 64 nextOff) nextRem) := by
  subst h1 h2
  have h := region_split (a := base + BitVec.ofNat 64 off) (n1 := sz) (n2 := nextRem) h3
  rwa [HmacHkdf.bv_add_ofNat_add] at h
private theorem stepMemzeroArg_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hZero : ∀ xs m Q X, HmacHkdf.hmacMemzeroSpec xs m Q X →
      Γ "hmac_memzero" [i64, i64] [] xs m Q X)
    {buf : BitVec 64} {lenArg : Arg Val i64} {n : Nat} {R : Mem 64 → Prop}
    {k : Tup Val [] → Expr Val Cont rs}
    (hn : lenArg.val.toNat = n) (hm : (region buf n ⋆ R) m)
    (hk : ∀ m', (Eq ((List.replicate n 0).At buf) ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "hmac_memzero" (as := [i64, i64]) (bs := []) (.var buf, lenArg, ()) k) m :=
  HmacHkdf.stepCall (fun () m' => (Eq ((List.replicate n 0).At buf) ⋆ R) m')
    (hZero _ m _ X ⟨R, hn.symm ▸ hm, fun _ h => hn ▸ h⟩) (fun () => hk)
private theorem stepCopyArg_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hCopy : ∀ xs m Q X, HmacHkdf.hmacCopyBytesSpec xs m Q X →
      Γ "hmac_copy_bytes" [i64, i64, i64] [] xs m Q X)
    {dst src : BitVec 64} {lenArg : Arg Val i64} {n : Nat} {sbs : List UInt8}
    {R : Mem 64 → Prop} {k : Tup Val [] → Expr Val Cont rs}
    (hn : lenArg.val.toNat = n) (hle : n ≤ sbs.length) (hfit : sbs.length ≤ 2 ^ 64)
    (hm : (region dst n ⋆ Eq (sbs.At src) ⋆ R) m)
    (hk : ∀ m', (Eq ((sbs.take n).At dst) ⋆ Eq (sbs.At src) ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "hmac_copy_bytes" (as := [i64, i64, i64]) (bs := [])
      (.var dst, .var src, lenArg, ()) k) m :=
  HmacHkdf.stepCall (fun () m' => (Eq ((sbs.take n).At dst) ⋆ Eq (sbs.At src) ⋆ R) m')
    (hCopy _ m _ X ⟨sbs, R, hn.symm ▸ hle, hfit, hn.symm ▸ hm, fun _ h => hn ▸ h⟩) (fun () => hk)
private theorem bv64_setWidth8_eq (v : BitVec 64) :
    v.setWidth 8 = (UInt8.ofNat (v.toNat % 256)).toBitVec := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, UInt8.toNat_ofNat']
private theorem bv64_lshr8_setWidth8_eq (v : BitVec 64) :
    (v >>> (8 : Nat)).setWidth 8 = (UInt8.ofNat ((v.toNat / 256) % 256)).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    UInt8.toNat_ofNat']
private theorem int_toBytes8_bv64_eq_u64ToLE (w : BitVec 64) :
    Int.toBytes 8 w.toInt = ChaChaPoly.u64ToLE w := by
  have hmod : w.toInt % (2 : Int) ^ 64 = (w.toNat : Int) % (2 : Int) ^ 64 := by
    rw [BitVec.toInt_eq_msb_cond]; cases w.msb
    · rfl
    · simp only [↓reduceIte, show (2 : Int) ^ 64 = ((2 ^ 64 : Nat) : Int) from rfl,
        Int.sub_emod_right]
  rw [← Int.toBytes_emod 8 w.toInt]; change Int.toBytes 8 (w.toInt % (2 : Int) ^ 64) = _
  rw [hmod, show Int.toBytes 8 ((w.toNat : Int) % (2 : Int) ^ 64) = Int.toBytes 8 (w.toNat : Int)
    from Int.toBytes_emod 8 (w.toNat : Int), HmacHkdf.int_toBytes8_nat]
  dsimp only [ChaChaPoly.u64ToLE, ChaChaPoly.natToLEBytes]
  simp only [Nat.div_div_eq_div_mul, Nat.reduceMul, Nat.reducePow]
private theorem tls13_u64ToBEBytes_eq_hmac (w : BitVec 64) :
    u64ToBEBytes (UInt64.ofBitVec w) = HmacHkdf.u64ToBEBytes w.toNat := by
  have hnat : (UInt64.ofBitVec w).toNat = w.toNat := rfl
  simp only [u64ToBEBytes, HmacHkdf.u64ToBEBytes, hnat, Nat.shiftRight_eq_div_pow]
private theorem xorBytes_append_left :
    ∀ (a1 a2 b1 b2 : List UInt8), a1.length = b1.length →
      ChaChaPoly.xorBytes (a1 ++ a2) (b1 ++ b2) =
        ChaChaPoly.xorBytes a1 b1 ++ ChaChaPoly.xorBytes a2 b2
  | [], _, [], _, _ => rfl
  | _ :: _, _, [], _, h | [], _, _ :: _, _, h => by simp at h
  | _ :: xs, a2, _ :: ys, b2, h => by
    simp only [List.length_cons] at h
    simp only [List.cons_append, ChaChaPoly.xorBytes, xorBytes_append_left xs a2 ys b2 (by omega)]
private theorem xorBytes_zeros_right :
    ∀ (xs : List UInt8), ChaChaPoly.xorBytes xs (List.replicate xs.length 0) = xs
  | [] => rfl
  | _ :: xs => by
    simp only [List.length_cons, List.replicate_succ, ChaChaPoly.xorBytes,
      xorBytes_zeros_right xs, List.cons.injEq, and_true]
    exact UInt8.eq_of_toBitVec_eq BitVec.xor_zero
private theorem bv8_bne0_eq (b : UInt8) :
    (BitVec.ofNat 8 b.toNat != (0 : BitVec 8)) = (b != 0) := by
  have hbv : BitVec.ofNat 8 b.toNat = b.toBitVec :=
    BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt b.toNat_lt)
  rw [hbv]; by_cases h0 : b = 0
  · subst h0; decide
  · have hne : b.toBitVec ≠ (0 : BitVec 8) := fun h => h0 (UInt8.eq_of_toBitVec_eq h)
    have hb1 : (b == 0) = false := Bool.eq_false_iff.mpr fun h => h0 (eq_of_beq h)
    have hb2 : (b.toBitVec == (0 : BitVec 8)) = false :=
      Bool.eq_false_iff.mpr fun h => hne (eq_of_beq h)
    simp only [bne, hb1, hb2]
private theorem encodeHkdfLabel_length (outLen : Nat) (lbl ctx : List UInt8) :
    (CbsCbb.encodeHkdfLabel outLen lbl ctx).length = 10 + lbl.length + ctx.length := by
  have hpfx : (CbsCbb.asciiBytes "tls13 ").length = 6 := by decide
  simp [CbsCbb.encodeHkdfLabel, CbsCbb.encodeU16BE, hpfx]; omega
private theorem storeBytesAtK_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ptr : BitVec 64} {k : Expr Val Cont rs} :
    ∀ (off : Nat) (bs : List UInt8) {R : Mem 64 → Prop} {m : Mem 64},
      bs.length ≤ 2 ^ 64 → (region (ptr + BitVec.ofNat 64 off) bs.length ⋆ R) m →
      (∀ m', (Eq (bs.At (ptr + BitVec.ofNat 64 off)) ⋆ R) m' → wp Γ Q X k m') →
      wp Γ Q X (storeBytesAtK ptr off bs k) m
  | off, [], _, m, _, hm, hk => by
    dsimp only [storeBytesAtK]
    rw [List.length_nil, region_zero, eq_nil_At (ptr + BitVec.ofNat 64 off)] at hm; exact hk m hm
  | off, b :: rest, R, m, hfit, hm, hk => by
    rw [show region (ptr + BitVec.ofNat 64 off) (b :: rest).length =
        (region (ptr + BitVec.ofNat 64 off) 1 ⋆
          region (ptr + BitVec.ofNat 64 (off + 1)) rest.length) by
      rw [show (b :: rest).length = 1 + rest.length by simp; omega,
        region_split (by simp at hfit; omega), HmacHkdf.bv_add_ofNat_add]] at hm
    obtain ⟨hok, hm1⟩ := HmacHkdf.store_region1_u8 b (sep_ac hm :
      (region (ptr + BitVec.ofNat 64 off) 1 ⋆
        (region (ptr + BitVec.ofNat 64 (off + 1)) rest.length ⋆ R)) m)
    dsimp only [storeBytesAtK]; by_cases h0 : off = 0
    · subst h0; simp only [beq_self_eq_true, ↓reduceIte]; t_wp_unfold
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hok hm1
      refine ⟨hok, storeBytesAtK_wp 1 rest (R := Eq ([b].At ptr) ⋆ R) (by simp at hfit; omega)
        (sep_ac hm1) fun m' hm' => ?_⟩
      have hm'' : ((Eq ([b].At ptr) ⋆ Eq (rest.At (ptr + 1#64))) ⋆ R) m' := sep_ac hm'
      rw [eq_append_off (a := [b]) (off := 1) rfl (by simp at hfit ⊢; omega)] at hm''
      exact hk m' (by simpa using hm'')
    · have hbeq : (off == 0) = false := Bool.eq_false_iff.mpr fun h => h0 (eq_of_beq h)
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]; t_wp_unfold
      refine ⟨hok, storeBytesAtK_wp (off + 1) rest
        (R := Eq ([b].At (ptr + BitVec.ofNat 64 off)) ⋆ R) (by simp at hfit; omega)
        (sep_ac hm1) fun m' hm' => ?_⟩
      have hm'' : ((Eq ([b].At (ptr + BitVec.ofNat 64 off)) ⋆
          Eq (rest.At (ptr + BitVec.ofNat 64 (off + 1)))) ⋆ R) m' := sep_ac hm'
      rw [show (Eq ([b].At (ptr + BitVec.ofNat 64 off)) ⋆
            Eq (rest.At (ptr + BitVec.ofNat 64 (off + 1)))) =
            Eq ((b :: rest).At (ptr + BitVec.ofNat 64 off)) by
          simpa [List.singleton_append, HmacHkdf.bv_add_ofNat_add] using
            (eq_append_At (ptr + BitVec.ofNat 64 off) [b] rest (by simp at hfit ⊢; omega)).symm]
        at hm''
      exact hk m' hm''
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
/-! ### 2A. `tls13_encode_hkdf_label` -/
/-- Functional contract for `tls13_encode_hkdf_label`. -/
@[expose] public def tls13EncodeHkdfLabelSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (out_buf, out_len, label, label_len, ctx, ctx_len, ()) m Q _ =>
    if out_len.toNat ≤ 65535 ∧ label_len.toNat ≤ 249 ∧ ctx_len.toNat ≤ 255 then
      ∃ (lblBs ctxBs : List UInt8) (R : Mem 64 → Prop),
        label_len.toNat = lblBs.length ∧ ctx_len.toNat = ctxBs.length ∧
        (region out_buf (10 + lblBs.length + ctxBs.length) ⋆
          Eq (lblBs.At label) ⋆ Eq (ctxBs.At ctx) ⋆ R) m ∧
        ∀ m', (Eq ((CbsCbb.encodeHkdfLabel out_len.toNat lblBs ctxBs).At out_buf) ⋆
          Eq (lblBs.At label) ⋆ Eq (ctxBs.At ctx) ⋆ R) m' →
          Q (BitVec.ofNat 64 (10 + lblBs.length + ctxBs.length), ()) m'
    else Q (0#64, ()) m
private theorem split_hkdfLabel_region (out_buf : BitVec 64) {lL cL : Nat}
    (hl : lL ≤ 249) (hc : cL ≤ 255) :
    region out_buf (10 + lL + cL) =
      (region out_buf 1 ⋆ region (out_buf + 1#64) 1 ⋆ region (out_buf + 2#64) 1 ⋆
        region (out_buf + 3#64) 6 ⋆ region (out_buf + 9#64) lL ⋆
        region (out_buf + BitVec.ofNat 64 (9 + lL)) 1 ⋆
        region (out_buf + BitVec.ofNat 64 (10 + lL)) cL) := by
  rw [show 10 + lL + cL = 1 + (1 + (1 + (6 + (lL + (1 + cL))))) by omega,
    region_split (by omega), region_split (by omega), region_split (by omega),
    region_split (by omega), region_split (by omega), region_split (by omega),
    HmacHkdf.bv_add_ofNat_add, HmacHkdf.bv_add_ofNat_add, HmacHkdf.bv_add_ofNat_add,
    HmacHkdf.bv_add_ofNat_add, HmacHkdf.bv_add_ofNat_add]
  simp only [Nat.reduceAdd, show 9 + lL + 1 = 10 + lL by omega]; ac_rfl
public theorem tls13EncodeHkdfLabel_wp (Γ : Env) :
    ∀ xs m Q X, tls13EncodeHkdfLabelSpec xs m Q X →
      Func.wp Γ tls13EncodeHkdfLabelFn.body xs m Q X := by
  rintro ⟨(out_buf : BitVec 64), (out_len : BitVec 64), (label : BitVec 64),
    (label_len : BitVec 64), (ctx : BitVec 64), (ctx_len : BitVec 64), ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, tls13EncodeHkdfLabelFn]; t_wp_unfold
  dsimp only [tls13EncodeHkdfLabelSpec] at hspec
  by_cases h1 : out_len.toNat ≤ 65535
  · rw [show out_len.ule 65535 = true by simp [BitVec.ule]; omega]
    refine ⟨fun _ => ?_, fun hf => Bool.noConfusion hf⟩
    by_cases h2 : label_len.toNat ≤ 249
    · rw [show label_len.ule 249 = true by simp [BitVec.ule]; omega]
      refine ⟨fun _ => ?_, fun hf => Bool.noConfusion hf⟩
      by_cases h3 : ctx_len.toNat ≤ 255
      · rw [show ctx_len.ule 255 = true by simp [BitVec.ule]; omega]
        refine ⟨fun _ => ?_, fun hf => Bool.noConfusion hf⟩
        rw [ite_eq_left ⟨h1, h2, h3⟩] at hspec
        rcases hspec with ⟨lblBs, ctxBs, R, hllen, hclen, hm, hQ⟩
        let b0 : UInt8 := UInt8.ofNat ((out_len.toNat / 256) % 256)
        let b1 : UInt8 := UInt8.ofNat (out_len.toNat % 256)
        let b2 : UInt8 := UInt8.ofNat (6 + lblBs.length)
        let bCtx : UInt8 := UInt8.ofNat ctxBs.length
        let Ftail := region (out_buf + BitVec.ofNat 64 (9 + lblBs.length)) 1 ⋆
          region (out_buf + BitVec.ofNat 64 (10 + lblBs.length)) ctxBs.length ⋆
          Eq (lblBs.At label) ⋆ Eq (ctxBs.At ctx) ⋆ R
        rw [split_hkdfLabel_region out_buf (hllen ▸ h2) (hclen ▸ h3)] at hm
        rw [bv64_lshr8_setWidth8_eq out_len, bv64_setWidth8_eq out_len]
        obtain ⟨hok0, hm1⟩ := HmacHkdf.store_region1_u8 b0 (by
          dsimp only [Ftail]; exact sep_ac hm :
          (region out_buf 1 ⋆ (region (out_buf + 1#64) 1 ⋆ region (out_buf + 2#64) 1 ⋆
            region (out_buf + 3#64) 6 ⋆ region (out_buf + 9#64) lblBs.length ⋆ Ftail)) m)
        obtain ⟨hok1, hm2⟩ := HmacHkdf.store_region1_u8 b1 (sep_ac hm1 :
          (region (out_buf + 1#64) 1 ⋆ (Eq ([b0].At out_buf) ⋆ region (out_buf + 2#64) 1 ⋆
            region (out_buf + 3#64) 6 ⋆ region (out_buf + 9#64) lblBs.length ⋆ Ftail)) _)
        rw [show (label_len + 6).setWidth 8 = b2.toBitVec by
          rw [bv64_setWidth8_eq, BitVec.toNat_add, hllen, show (6 : BitVec 64).toNat = 6 from rfl,
            Nat.mod_eq_of_lt (by omega : lblBs.length + 6 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : lblBs.length + 6 < 256), Nat.add_comm]]
        obtain ⟨hok2, hm3⟩ := HmacHkdf.store_region1_u8 b2 (sep_ac hm2 :
          (region (out_buf + 2#64) 1 ⋆ (Eq ([b0].At out_buf) ⋆ Eq ([b1].At (out_buf + 1#64)) ⋆
            region (out_buf + 3#64) 6 ⋆ region (out_buf + 9#64) lblBs.length ⋆ Ftail)) _)
        refine ⟨hok0, hok1, hok2, ?_⟩
        have hpfxLen : (CbsCbb.asciiBytes "tls13 ").length = 6 := by decide
        let Fhdr := Eq ([b0].At out_buf) ⋆ Eq ([b1].At (out_buf + 1#64)) ⋆
          Eq ([b2].At (out_buf + 2#64))
        refine storeBytesAtK_wp 3 (CbsCbb.asciiBytes "tls13 ")
          (R := Fhdr ⋆ region (out_buf + 9#64) lblBs.length ⋆ Ftail) (by rw [hpfxLen]; decide)
          (by rw [hpfxLen]; dsimp only [Fhdr]; exact sep_ac hm3) fun m4 hm4 => ?_
        t_wp_unfold; let Fpfx := Fhdr ⋆ Eq ((CbsCbb.asciiBytes "tls13 ").At (out_buf + 3#64))
        refine copyBytesInlineK_wp (sbs := lblBs)
          (R := Fpfx ⋆ region (out_buf + BitVec.ofNat 64 (9 + lblBs.length)) 1 ⋆
            region (out_buf + BitVec.ofNat 64 (10 + lblBs.length)) ctxBs.length ⋆
            Eq (ctxBs.At ctx) ⋆ R) (by omega) (by omega)
          (by rw [hllen, show out_buf + (9 : BitVec 64) = out_buf + 9#64 from rfl]
              dsimp only [Fpfx, Ftail] at hm4 ⊢; exact sep_ac hm4) fun m5 hm5 => ?_
        rw [hllen, List.take_of_length_le (Nat.le_refl _)] at hm5; t_wp_unfold
        rw [show (9 : BitVec 64) + label_len = BitVec.ofNat 64 (9 + lblBs.length) by
            apply BitVec.eq_of_toNat_eq
            simp [BitVec.toNat_add, hllen, Nat.mod_eq_of_lt (by omega : 9 + lblBs.length < 2 ^ 64)],
          show ctx_len.setWidth 8 = bCtx.toBitVec by
            rw [bv64_setWidth8_eq, hclen, Nat.mod_eq_of_lt (by omega)]]
        obtain ⟨hokC, hm6⟩ := HmacHkdf.store_region1_u8 bCtx (sep_ac hm5 :
          (region (out_buf + BitVec.ofNat 64 (9 + lblBs.length)) 1 ⋆
            (Fpfx ⋆ Eq (lblBs.At (out_buf + 9#64)) ⋆
             region (out_buf + BitVec.ofNat 64 (10 + lblBs.length)) ctxBs.length ⋆
             Eq (lblBs.At label) ⋆ Eq (ctxBs.At ctx) ⋆ R)) m5); refine ⟨hokC, ?_⟩
        rw [show out_buf + BitVec.ofNat 64 (9 + lblBs.length) + 1 =
            out_buf + BitVec.ofNat 64 (10 + lblBs.length) by
          rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, HmacHkdf.bv_add_ofNat_add,
            show 9 + lblBs.length + 1 = 10 + lblBs.length by omega]]
        refine copyBytesInlineK_wp (sbs := ctxBs) (R := Fpfx ⋆ Eq (lblBs.At (out_buf + 9#64)) ⋆
            Eq ([bCtx].At (out_buf + BitVec.ofNat 64 (9 + lblBs.length))) ⋆ Eq (lblBs.At label) ⋆ R)
          (by omega) (by omega) (by rw [hclen]; exact sep_ac hm6) fun m7 hm7 => ?_
        rw [hclen, List.take_of_length_le (Nat.le_refl _)] at hm7; t_wp_unfold
        rw [show BitVec.ofNat 64 (9 + lblBs.length) + 1 + ctx_len =
            BitVec.ofNat 64 (10 + lblBs.length + ctxBs.length) by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_add, hclen, Nat.mod_eq_of_lt (by omega : 9 + lblBs.length < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 9 + lblBs.length + 1 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 10 + lblBs.length + ctxBs.length < 2 ^ 64)]; omega]
        refine hQ m7 ?_
        rw [show Eq ((CbsCbb.encodeHkdfLabel out_len.toNat lblBs ctxBs).At out_buf) =
            (Fpfx ⋆ Eq (lblBs.At (out_buf + 9#64)) ⋆
             Eq ([bCtx].At (out_buf + BitVec.ofNat 64 (9 + lblBs.length))) ⋆
             Eq (ctxBs.At (out_buf + BitVec.ofNat 64 (10 + lblBs.length)))) by
          rw [show CbsCbb.encodeHkdfLabel out_len.toNat lblBs ctxBs = [b0] ++ ([b1] ++ ([b2] ++
              (CbsCbb.asciiBytes "tls13 " ++ (lblBs ++ ([bCtx] ++ ctxBs))))) by
              simp [CbsCbb.encodeHkdfLabel, CbsCbb.encodeU16BE, b0, b1, b2, bCtx],
            ← eq_append_off (off := 1) rfl (by simp [hpfxLen]; omega),
            ← eq_append_off (off := 1) rfl (by simp [hpfxLen]; omega),
            ← eq_append_off (off := 1) rfl (by simp [hpfxLen]; omega),
            ← eq_append_off (off := 6) hpfxLen (by simp [hpfxLen]; omega),
            ← eq_append_off (off := lblBs.length) rfl (by simp; omega),
            ← eq_append_off (off := 1) rfl (by simp; omega)]
          simp only [HmacHkdf.bv_add_ofNat_add, Nat.reduceAdd, Fpfx, Fhdr,
            show 9 + lblBs.length + 1 = 10 + lblBs.length by omega]; ac_rfl]
        exact sep_ac hm7
      · rw [ite_eq_right (fun h => h3 h.2.2)] at hspec
        rw [show ctx_len.ule 255 = false by simp [BitVec.ule]; omega]
        exact ⟨fun hf => Bool.noConfusion hf, fun _ => hspec⟩
    · rw [ite_eq_right (fun h => h2 h.2.1)] at hspec
      rw [show label_len.ule 249 = false by simp [BitVec.ule]; omega]
      exact ⟨fun hf => Bool.noConfusion hf, fun _ => hspec⟩
  · rw [ite_eq_right (fun h => h1 h.1)] at hspec
    rw [show out_len.ule 65535 = false by simp [BitVec.ule]; omega]
    exact ⟨fun hf => Bool.noConfusion hf, fun _ => hspec⟩
/-! ### 2B. `tls13_make_nonce` (Functional WP & Constant-Time `Func.IsCT`) -/
/-- Functional contract for `tls13_make_nonce(out12, iv12, seq_num)`. -/
@[expose] public def tls13MakeNonceSpec : Spec [i64, i64, i64] [] :=
  fun (out12, iv12, seq_num, ()) m Q _ =>
    ∃ (ivBs : List UInt8) (R : Mem 64 → Prop),
      ivBs.length = 12 ∧ (region out12 12 ⋆ Eq (ivBs.At iv12) ⋆ R) m ∧
      ∀ m', (Eq ((tls13RecordNonce ivBs (UInt64.ofBitVec seq_num)).At out12) ⋆
        Eq (ivBs.At iv12) ⋆ R) m' → Q () m'
public theorem tls13MakeNonce_wp (Γ : Env) :
    ∀ xs m Q X, tls13MakeNonceSpec xs m Q X → Func.wp Γ tls13MakeNonceFn.body xs m Q X := by
  rintro ⟨(out12 : BitVec 64), (iv12 : BitVec 64), (seq_num : BitVec 64), ⟨⟩⟩
    m Q X ⟨ivBs, R, hivLen, hm, hQ⟩
  let ivLo := ivBs.take 4; let ivHi := ivBs.drop 4
  have hloLen : ivLo.length = 4 := List.length_take_of_le (by omega)
  have hhiLen : ivHi.length = 8 := by simp [ivHi, hivLen]
  have hIvSplit : Eq (ivBs.At iv12) = (Eq (ivLo.At iv12) ⋆ Eq (ivHi.At (iv12 + 4#64))) := by
    conv => lhs; rw [← List.take_append_drop 4 ivBs]
    rw [eq_append_At iv12 ivLo ivHi (by rw [hloLen, hhiLen]; decide), hloLen]
  let w0 : BitVec 32 := ChaChaPoly.u32FromLE ivLo
  have hArr4 : ∀ p : BitVec 64, Eq (ivLo.At p) = array (t := i32) p [w0] := fun p => by
    rw [ChaChaPoly.array32_eq_At p [w0] (by simp)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, w0,
      ChaChaPoly.u32ToLE_u32FromLE (by omega : 4 ≤ ivLo.length),
      List.take_of_length_le (by omega : ivLo.length ≤ 4)]
  have hLoArr := hArr4 iv12
  obtain ⟨wsHi, hwsHiLen, hwsHiBytes, hHiArr⟩ :=
    HmacHkdf.bs_to_array64 (p := iv12 + 4#64) (k := 1) (by decide) hhiLen
  rcases wsHi with _ | ⟨w1, _ | _⟩ <;> simp at hwsHiLen
  have hw1Bytes : Int.toBytes 8 w1.toInt = ivHi := by
    dsimp only [bytesOf, toBits, List.flatMap, Ty.bytes, Ty.size] at hwsHiBytes
    simpa [List.append_nil] using hwsHiBytes
  rw [region_split (a := out12) (n1 := 4) (n2 := 8) (by decide), hIvSplit, hLoArr, hHiArr] at hm
  dsimp only [Func.wp, tls13MakeNonceFn]; t_wp_unfold
  have hl0 : loadVal m i32 iv12 = some w0 := by
    simpa using loadVal_array (t := i32) (i := 0) (by decide) (by simp)
      (sep_ac hm : (array (t := i32) iv12 [w0] ⋆
        (region out12 4 ⋆ region (out12 + 4#64) 8 ⋆ array64 (iv12 + 4#64) [w1] ⋆ R)) m)
  have hmOut0 := sep_mono (fun _ hf => region_to_cell_bits (b := 4) hf)
    (sep_ac hm : (region out12 4 ⋆ (region (out12 + 4#64) 8 ⋆ array (t := i32) iv12 [w0] ⋆
      array64 (iv12 + 4#64) [w1] ⋆ R)) m)
  rw [sep_ex_l] at hmOut0; obtain ⟨_, hv0⟩ := hmOut0
  obtain ⟨hok0, hm1⟩ := store_cell (t := i32) w0 (by decide) hv0
  have hl1 : loadVal (storeMem m i32 out12 w0) i64 (iv12 + 4#64) = some w1 := by
    simpa using loadVal_array64 (i := 0) (by simp)
      (sep_ac hm1 : (array64 (iv12 + 4#64) [w1] ⋆ (cell (t := i32) out12 w0 ⋆
        region (out12 + 4#64) 8 ⋆ array (t := i32) iv12 [w0] ⋆ R)) _)
  let x := w1 ^^^ bswapBits seq_num
  obtain ⟨hok1, hm2⟩ := HmacHkdf.store_region_u64_bytes x (sep_ac hm1 :
    (region (out12 + 4#64) 8 ⋆ (cell (t := i32) out12 w0 ⋆
      array (t := i32) iv12 [w0] ⋆ array64 (iv12 + 4#64) [w1] ⋆ R)) _)
  refine ⟨w0, hl0, hok0, w1, hl1, hok1, hQ _ ?_⟩
  rw [show cell (t := i32) out12 w0 = Eq (ivLo.At out12) by
      rw [hArr4 out12, array_cons, array_nil, sep_emp], ← hLoArr, ← hHiArr] at hm2
  rw [show tls13RecordNonce ivBs (UInt64.ofBitVec seq_num) = ivLo ++ Int.toBytes 8 x.toInt by
    have hflat := ChaChaPoly.flatMap_u64ToLE_zipWith_xor [w1] [bswapBits seq_num] rfl
    simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.flatMap_cons,
      List.flatMap_nil, List.append_nil] at hflat
    rw [show Int.toBytes 8 x.toInt =
        ChaChaPoly.xorBytes ivHi (u64ToBEBytes (UInt64.ofBitVec seq_num)) by
      dsimp only [x]; rw [int_toBytes8_bv64_eq_u64ToLE, hflat, ← int_toBytes8_bv64_eq_u64ToLE w1,
        ← int_toBytes8_bv64_eq_u64ToLE (bswapBits seq_num), hw1Bytes,
        HmacHkdf.int_toBytes8_bswapBits, ← tls13_u64ToBEBytes_eq_hmac]]
    dsimp only [tls13RecordNonce]; conv => lhs; arg 1; rw [← List.take_append_drop 4 ivBs]
    rw [xorBytes_append_left ivLo ivHi (List.replicate 4 0) _ (by rw [hloLen]; rfl),
      show List.replicate 4 (0 : UInt8) = List.replicate ivLo.length 0 by rw [hloLen],
      xorBytes_zeros_right],
    ← eq_append_off hloLen (by rw [hloLen, Int.toBytes_length]; decide), hIvSplit]; exact sep_ac hm2
/-- Exact microarchitectural leakage trace of `tls13_make_nonce(out12, iv12, _)`. -/
@[expose] public def tls13MakeNonceLeak (out12 iv12 : BitVec 64) : LeakTrace :=
  [.load i32 iv12, .store i32 out12, .load i64 (iv12 + 4#64), .store i64 (out12 + 4#64)]
/-- Constant-time `ObsSem.ct` proof for `tls13_make_nonce` (`0` branches). -/
public theorem tls13MakeNonce_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT (Pub := BitVec 64 × BitVec 64) (Sec := BitVec 64 × Mem 64)
      Γ tls13MakeNonceFn.body (fun (out12, iv12) (seqNum, _) => (out12, iv12, seqNum, ()))
      (fun _ (_, m) => m)
      (fun (out12, iv12) (_, m) => ∃ R, (region out12 12 ⋆ region iv12 12 ⋆ R) m)
      (fun (out12, iv12) => tls13MakeNonceLeak out12 iv12) := by
  rintro ⟨out12, iv12⟩ ⟨seqNum, m⟩ tr₀ ⟨R, hm⟩
  dsimp only [Func.wpGen, tls13MakeNonceFn]; t_ct_unfold; have h12 : 12 ≤ 2 ^ 64 := by decide
  obtain ⟨v0, hv0⟩ := CtKit.load_region_bits (b := 4) (off := 0) (by decide) (by decide) h12
    (sep_ac hm : (region iv12 12 ⋆ (region out12 12 ⋆ R)) m)
  obtain ⟨hok0, hm1⟩ := CtKit.store_region_bits (b := 4) (off := 0) v0 (by decide) (by decide) h12
    (sep_ac hm : (region out12 12 ⋆ (region iv12 12 ⋆ R)) m)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hv0 hok0 hm1
  obtain ⟨v1, hv1⟩ := CtKit.load_region_bits (b := 8) (off := 4) (by decide) (by decide) h12
    (sep_ac hm1 : (region iv12 12 ⋆ (region out12 12 ⋆ R)) _)
  obtain ⟨hok1, _⟩ := CtKit.store_region_bits (b := 8) (off := 4) (v1 ^^^ bswapBits seqNum)
    (by decide) (by decide) h12 hm1
  exact ⟨v0, hv0, hok0, v1, hv1, hok1, by simp [tls13MakeNonceLeak, List.append_assoc]⟩
/-! ### 2C. `tls13_build_record_aad` (Functional WP & Constant-Time `Func.IsCT`) -/
/-- Functional contract for `tls13_build_record_aad(out5, enc_len)`. -/
@[expose] public def tls13BuildRecordAadSpec : Spec [i64, i64] [] :=
  fun (out5, enc_len, ()) m Q _ =>
    ∃ R, (region out5 5 ⋆ R) m ∧
      ∀ m', (Eq ((tls13RecordAad enc_len.toNat).At out5) ⋆ R) m' → Q () m'
public theorem tls13BuildRecordAad_wp (Γ : Env) :
    ∀ xs m Q X, tls13BuildRecordAadSpec xs m Q X →
      Func.wp Γ tls13BuildRecordAadFn.body xs m Q X := by
  rintro ⟨(out5 : BitVec 64), (enc_len : BitVec 64), ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  have hsp : region out5 5 = (region out5 1 ⋆ region (out5 + 1#64) 1 ⋆ region (out5 + 2#64) 1 ⋆
      region (out5 + 3#64) 1 ⋆ region (out5 + 4#64) 1) := by
    rw [show (5 : Nat) = 1 + (1 + (1 + (1 + 1))) from rfl, region_split (by decide),
      region_split (by decide), region_split (by decide), region_split (by decide),
      HmacHkdf.bv_add_ofNat_add, HmacHkdf.bv_add_ofNat_add, HmacHkdf.bv_add_ofNat_add]
    simp only [Nat.reduceAdd]; ac_rfl
  rw [hsp] at hm; dsimp only [Func.wp, tls13BuildRecordAadFn]; t_wp_unfold
  let hi : UInt8 := UInt8.ofNat ((enc_len.toNat / 256) % 256)
  let lo : UInt8 := UInt8.ofNat (enc_len.toNat % 256)
  obtain ⟨hok0, hm1⟩ := HmacHkdf.store_region1_u8 0x17 (sep_ac hm : (region out5 1 ⋆
    (region (out5 + 1#64) 1 ⋆ region (out5 + 2#64) 1 ⋆ region (out5 + 3#64) 1 ⋆
      region (out5 + 4#64) 1 ⋆ R)) m)
  obtain ⟨hok1, hm2⟩ := HmacHkdf.store_region1_u8 0x03 (sep_ac hm1 : (region (out5 + 1#64) 1 ⋆
    (Eq ([0x17].At out5) ⋆ region (out5 + 2#64) 1 ⋆ region (out5 + 3#64) 1 ⋆
      region (out5 + 4#64) 1 ⋆ R)) _)
  obtain ⟨hok2, hm3⟩ := HmacHkdf.store_region1_u8 0x03 (sep_ac hm2 : (region (out5 + 2#64) 1 ⋆
    (Eq ([0x17].At out5) ⋆ Eq ([0x03].At (out5 + 1#64)) ⋆ region (out5 + 3#64) 1 ⋆
      region (out5 + 4#64) 1 ⋆ R)) _)
  refine ⟨hok0, hok1, hok2, ?_⟩; rw [bv64_lshr8_setWidth8_eq enc_len, bv64_setWidth8_eq enc_len]
  obtain ⟨hok3, hm4⟩ := HmacHkdf.store_region1_u8 hi (sep_ac hm3 : (region (out5 + 3#64) 1 ⋆
    (Eq ([0x17].At out5) ⋆ Eq ([0x03].At (out5 + 1#64)) ⋆ Eq ([0x03].At (out5 + 2#64)) ⋆
      region (out5 + 4#64) 1 ⋆ R)) _)
  obtain ⟨hok4, hm5⟩ := HmacHkdf.store_region1_u8 lo (sep_ac hm4 : (region (out5 + 4#64) 1 ⋆
    (Eq ([0x17].At out5) ⋆ Eq ([0x03].At (out5 + 1#64)) ⋆ Eq ([0x03].At (out5 + 2#64)) ⋆
      Eq ([hi].At (out5 + 3#64)) ⋆ R)) _)
  refine ⟨hok3, hok4, hQ _ ?_⟩
  have hMerge : Eq ((tls13RecordAad enc_len.toNat).At out5) =
      (Eq ([0x17].At out5) ⋆ Eq ([0x03].At (out5 + 1#64)) ⋆ Eq ([0x03].At (out5 + 2#64)) ⋆
        Eq ([hi].At (out5 + 3#64)) ⋆ Eq ([lo].At (out5 + 4#64))) := by
    rw [show tls13RecordAad enc_len.toNat =
          [0x17] ++ ([0x03] ++ ([0x03] ++ ([hi] ++ [lo]))) from rfl,
      ← eq_append_off (off := 1) rfl (by simp), ← eq_append_off (off := 1) rfl (by simp),
      ← eq_append_off (off := 1) rfl (by simp), ← eq_append_off (off := 1) rfl (by simp)]
    simp only [HmacHkdf.bv_add_ofNat_add, Nat.reduceAdd]; ac_rfl
  rw [hMerge]; exact sep_ac hm5
/-- Exact microarchitectural leakage trace of `tls13_build_record_aad(out5, _)`. -/
@[expose] public def tls13BuildRecordAadLeak (out5 : BitVec 64) : LeakTrace :=
  [.store i8 out5, .store i8 (out5 + 1#64), .store i8 (out5 + 2#64),
   .store i8 (out5 + 3#64), .store i8 (out5 + 4#64)]
/-- Constant-time `ObsSem.ct` proof for `tls13_build_record_aad` (`0` branches). -/
public theorem tls13BuildRecordAad_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT (Pub := BitVec 64) (Sec := BitVec 64 × Mem 64) Γ tls13BuildRecordAadFn.body
      (fun out5 (encLen, _) => (out5, encLen, ())) (fun _ (_, m) => m)
      (fun out5 (_, m) => ∃ R, (region out5 5 ⋆ R) m) tls13BuildRecordAadLeak := by
  rintro out5 ⟨encLen, m⟩ tr₀ ⟨R, hm⟩
  dsimp only [Func.wpGen, tls13BuildRecordAadFn]; t_ct_unfold; have h5 : 5 ≤ 2 ^ 64 := by decide
  obtain ⟨hok0, hm1⟩ :=
    CtKit.store_region_bits (b := 1) (off := 0) (0x17 : BitVec 8) (by decide) (by decide) h5 hm
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hok0 hm1
  obtain ⟨hok1, hm2⟩ :=
    CtKit.store_region_bits (b := 1) (off := 1) (0x03 : BitVec 8) (by decide) (by decide) h5 hm1
  obtain ⟨hok2, hm3⟩ :=
    CtKit.store_region_bits (b := 1) (off := 2) (0x03 : BitVec 8) (by decide) (by decide) h5 hm2
  obtain ⟨hok3, hm4⟩ := CtKit.store_region_bits (b := 1) (off := 3)
    ((encLen >>> ((8 : BitVec 64).toNat % 64)).setWidth 8) (by decide) (by decide) h5 hm3
  obtain ⟨hok4, _⟩ :=
    CtKit.store_region_bits (b := 1) (off := 4) (encLen.setWidth 8) (by decide) (by decide) h5 hm4
  exact ⟨hok0, hok1, hok2, hok3, hok4, by simp [tls13BuildRecordAadLeak, List.append_assoc]⟩
/-! ### 2D. `tls13_unpad_inner_ct` (Functional WP, `tls13UnpadInnerPlaintext` Bridge, & CT) -/
/-- 16-byte metadata block written by `tls13_unpad_inner_ct`: `le64(pos) || [ct] || 0^7`. -/
@[expose] public def tls13UnpadMetaBytes (pos : Nat) (ct : UInt8) : List UInt8 :=
  ChaChaPoly.u64ToLE (BitVec.ofNat 64 pos) ++ [ct] ++ List.replicate 7 0
public theorem tls13UnpadMetaBytes_length (pos : Nat) (ct : UInt8) :
    (tls13UnpadMetaBytes pos ct).length = 16 := by
  simp [tls13UnpadMetaBytes, ChaChaPoly.u64ToLE, ChaChaPoly.natToLEBytes_length]
private theorem tls13UnpadRevLoop_bounds (inner : List UInt8) :
    ∀ rem st, rem ≤ inner.length → (st.1 = true → st.2.1 < inner.length) →
      (st.1 = false → st.2.1 = 0 ∧ st.2.2 = 0) →
      let r := tls13UnpadRevLoop inner rem st
      (r.1 = true → r.2.1 < inner.length) ∧ (r.1 = false → r.2.1 = 0 ∧ r.2.2 = 0)
  | 0, _, _, hT, hF => ⟨hT, hF⟩
  | rem + 1, st, hle, hT, hF => by
    dsimp only [tls13UnpadRevLoop]
    refine tls13UnpadRevLoop_bounds inner rem (tls13UnpadScanStep st rem (inner.getD rem 0))
      (by omega) (fun h1 => ?_) (fun h0 => ?_)
    · dsimp only [tls13UnpadScanStep] at h1 ⊢
      cases hs : st.1 <;> cases hnz : (inner.getD rem 0 != 0) <;>
        simp only [hs, hnz, Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and,
          Bool.false_or, Bool.true_or, ↓reduceIte, Bool.false_eq_true] at h1 ⊢ <;>
        first | omega | exact hT hs
    · dsimp only [tls13UnpadScanStep] at h0 ⊢
      cases hs : st.1 <;> cases hnz : (inner.getD rem 0 != 0) <;>
        simp only [hs, hnz, Bool.not_false, Bool.true_and, Bool.false_or, Bool.true_or,
          ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] at h0 ⊢
      exact hF hs
/-- Functional contract for `tls13_unpad_inner_ct(buf, len, out_meta16)`. -/
@[expose] public def tls13UnpadInnerCtSpec : Spec [i64, i64, i64] [i64] :=
  fun (buf, len, out_meta16, ()) m Q _ =>
    ∃ (inner : List UInt8) (R : Mem 64 → Prop),
      len.toNat = inner.length ∧ (Eq (inner.At buf) ⋆ region out_meta16 16 ⋆ R) m ∧
      let (found, pos, ct) := tls13UnpadRevLoop inner inner.length (false, 0, 0)
      ∀ m', (Eq (inner.At buf) ⋆ Eq ((tls13UnpadMetaBytes pos ct).At out_meta16) ⋆ R) m' →
        Q (if found then 1#64 else 0#64, ()) m'
public theorem tls13UnpadInnerCt_wp (Γ : Env) :
    ∀ xs m Q X, tls13UnpadInnerCtSpec xs m Q X → Func.wp Γ tls13UnpadInnerCtFn.body xs m Q X := by
  rintro ⟨(buf : BitVec 64), (len : BitVec 64), (out_meta16 : BitVec 64), ⟨⟩⟩
    m Q X ⟨inner, R, hlen, hm, hQ⟩
  have hlenLt : inner.length < 2 ^ 64 := hlen ▸ len.isLt
  have hReg16 : region out_meta16 16 = (region out_meta16 8 ⋆ region (out_meta16 + 8#64) 8) :=
    region_split (a := out_meta16) (n1 := 8) (n2 := 8) (by decide)
  dsimp only [Func.wp, tls13UnpadInnerCtFn]; t_wp_unfold; by_cases h0 : len = 0#64
  · subst h0; refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
    have hnil : inner = [] := List.eq_nil_of_length_eq_zero hlen.symm; subst hnil; rw [hReg16] at hm
    obtain ⟨hok0, hm1⟩ := HmacHkdf.store_region_u64_bytes 0#64 (sep_ac hm :
      (region out_meta16 8 ⋆ (region (out_meta16 + 8#64) 8 ⋆ Eq (([] : List UInt8).At buf) ⋆ R)) m)
    obtain ⟨hok1, hm2⟩ := HmacHkdf.store_region_u64_bytes 0#64 (sep_ac hm1 :
      (region (out_meta16 + 8#64) 8 ⋆ (Eq ((Int.toBytes 8 (0#64).toInt).At out_meta16) ⋆
        Eq (([] : List UInt8).At buf) ⋆ R)) _)
    refine ⟨hok0, hok1, hQ _ ?_⟩
    rw [show Eq ((tls13UnpadMetaBytes 0 0).At out_meta16) =
        (Eq ((Int.toBytes 8 (0#64).toInt).At out_meta16) ⋆
          Eq ((Int.toBytes 8 (0#64).toInt).At (out_meta16 + 8#64))) by
      rw [show Int.toBytes 8 (0#64).toInt = List.replicate 8 0 by decide,
        show tls13UnpadMetaBytes 0 0 = List.replicate 8 0 ++ List.replicate 8 0 by decide,
        eq_append_At out_meta16 _ _ (by decide), List.length_replicate]]; exact sep_ac hm2
  · have hpos : 0 < inner.length := by
      have : len.toNat ≠ 0 := fun hz => h0 (BitVec.eq_of_toNat_eq (by simpa using hz)); omega
    refine ⟨fun heq => absurd heq h0, fun _ => ?_⟩
    let finalSt := tls13UnpadRevLoop inner inner.length (false, 0, 0); refine wp_loop_break_group
      (fun (dfound, dpos, dct, ()) mEnd =>
        dfound = (if finalSt.1 then 1#64 else 0#64) ∧ dpos = BitVec.ofNat 64 finalSt.2.1 ∧
        dct = finalSt.2.2.toBitVec ∧ (Eq (inner.At buf) ⋆ region out_meta16 16 ⋆ R) mEnd)
      (fun n (remv, foundv, posv, ctv, ()) mL =>
        ∃ st : Bool × Nat × UInt8, 1 ≤ n ∧ n ≤ inner.length ∧ remv = BitVec.ofNat 64 n ∧
          foundv = (if st.1 then 1#64 else 0#64) ∧ posv = BitVec.ofNat 64 st.2.1 ∧
          ctv = st.2.2.toBitVec ∧ tls13UnpadRevLoop inner n st = finalSt ∧
          (Eq (inner.At buf) ⋆ region out_meta16 16 ⋆ R) mL) ?_ ?_ ?_
    · rintro _ ⟨dfound, dpos, dct, ⟨⟩⟩ mEnd ⟨rfl, rfl, rfl, hmEnd⟩
      dsimp only [Blocks.get_here]; t_wp_unfold; rw [hReg16] at hmEnd
      obtain ⟨hok0, hm1⟩ := HmacHkdf.store_region_u64_bytes (BitVec.ofNat 64 finalSt.2.1)
        (sep_ac hmEnd : (region out_meta16 8 ⋆
          (region (out_meta16 + 8#64) 8 ⋆ Eq (inner.At buf) ⋆ R)) mEnd)
      obtain ⟨hok1, hm2⟩ := HmacHkdf.store_region_u64_bytes 0#64 (sep_ac hm1 :
        (region (out_meta16 + 8#64) 8 ⋆
          (Eq ((Int.toBytes 8 (BitVec.ofNat 64 finalSt.2.1).toInt).At out_meta16) ⋆
           Eq (inner.At buf) ⋆ R)) _)
      rw [show Int.toBytes 8 (0#64).toInt = List.replicate 8 0 by decide] at hm2
      obtain ⟨hok2, hm3⟩ := HmacHkdf.store_u8_At (i := 0) finalSt.2.2.toBitVec
        (by decide) (by decide) hm2
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hok2 hm3
      refine ⟨hok0, hok1, hok2, hQ _ ?_⟩
      rw [show (List.replicate 8 (0 : UInt8)).set 0 (UInt8.ofBitVec finalSt.2.2.toBitVec) =
          [finalSt.2.2] ++ List.replicate 7 0 from rfl, int_toBytes8_bv64_eq_u64ToLE] at hm3
      rw [show Eq ((tls13UnpadMetaBytes finalSt.2.1 finalSt.2.2).At out_meta16) =
          (Eq ((ChaChaPoly.u64ToLE (BitVec.ofNat 64 finalSt.2.1)).At out_meta16) ⋆
            Eq (([finalSt.2.2] ++ List.replicate 7 0).At (out_meta16 + 8#64))) by
        dsimp only [tls13UnpadMetaBytes]
        rw [List.append_assoc, eq_append_At out_meta16 _ _
          (by simp [ChaChaPoly.u64ToLE, ChaChaPoly.natToLEBytes_length]),
          show (ChaChaPoly.u64ToLE (BitVec.ofNat 64 finalSt.2.1)).length = 8 by
            simp [ChaChaPoly.u64ToLE, ChaChaPoly.natToLEBytes_length]]]; exact sep_ac hm3
    · rintro B L n ⟨remv, foundv, posv, ctv, ⟨⟩⟩ mL hB hL
        ⟨st, hn1, hnLe, rfl, rfl, rfl, rfl, hloopEq, hmL⟩
      dsimp only [Blocks.get_here]; t_wp_unfold; let k := n - 1
      have hkLt : k < inner.length := by omega
      rw [show BitVec.ofNat 64 n - (1 : BitVec 64) = BitVec.ofNat 64 k from
        HmacHkdf.bv64_sub_nat n 1 hn1 (by omega)]
      refine ⟨BitVec.ofNat 8 inner[k].toNat, loadu8_At hkLt (Nat.le_of_lt hlenLt)
        (sep_ac hmL : (Eq (inner.At buf) ⋆ (region out_meta16 16 ⋆ R)) mL), ?_⟩
      have hget : inner.getD k 0 = inner[k] := by
        dsimp only [List.getD]; rw [List.getElem?_eq_getElem hkLt]; rfl
      have hstepEq : tls13UnpadRevLoop inner k (tls13UnpadScanStep st k inner[k]) = finalSt := by
        rw [← hget]; rw [show n = k + 1 by omega] at hloopEq; exact hloopEq
      let st' := tls13UnpadScanStep st k inner[k]; have hnzEq := bv8_bne0_eq inner[k]
      have htakeEq : ((BitVec.ofNat 8 inner[k].toNat != (0 : BitVec 8)) &&
          ((if st.1 then 1#64 else 0#64) == (0 : BitVec 64))) = ((!st.1) && (inner[k] != 0)) := by
        rw [hnzEq, show ((if st.1 then 1#64 else 0#64) == (0 : BitVec 64)) = !st.1 by
          cases st.1 <;> decide, Bool.and_comm]
      have hposStep : (if ((!st.1) && (inner[k] != 0)) then BitVec.ofNat 64 k
          else BitVec.ofNat 64 st.2.1) = BitVec.ofNat 64 st'.2.1 := by
        dsimp only [st', tls13UnpadScanStep]; cases ((!st.1) && (inner[k] != 0)) <;> rfl
      have hctStep : (if ((!st.1) && (inner[k] != 0)) then BitVec.ofNat 8 inner[k].toNat
          else st.2.2.toBitVec) = st'.2.2.toBitVec := by
        rw [show BitVec.ofNat 8 inner[k].toNat = inner[k].toBitVec from
          BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt inner[k].toNat_lt)]
        dsimp only [st', tls13UnpadScanStep]; cases ((!st.1) && (inner[k] != 0)) <;> rfl
      have hfdStep : (if ¬BitVec.ofNat 8 inner[k].toNat = (0 : BitVec 8) then (1 : BitVec 64)
          else if st.1 then 1#64 else 0#64) = (if st'.1 then 1#64 else 0#64) := by
        rw [ite_congr (propext (by rw [← hnzEq, bne_iff_ne] :
            (¬BitVec.ofNat 8 inner[k].toNat = (0 : BitVec 8)) ↔ (inner[k] != 0) = true))
          (fun _ => rfl) (fun _ => rfl)]
        cases hs1 : st.1 <;> cases hz1 : (inner[k] != 0) <;>
          simp [st', tls13UnpadScanStep, hs1, hz1]
      simp only [htakeEq, hposStep, hctStep, hfdStep]; refine ⟨fun hmore => ?_, fun hdone => ?_⟩
      · have hkNe0 : k ≠ 0 := fun hz => hmore ((bv_eq_zero_iff (by omega)).mpr hz)
        exact hL k _ mL (by omega) ⟨st', by omega, by omega, rfl, rfl, rfl, rfl, hstepEq, hmL⟩
      · have hk0 : k = 0 := (bv_eq_zero_iff (by omega)).mp hdone
        change tls13UnpadRevLoop inner k st' = finalSt at hstepEq
        rw [hk0] at hstepEq; dsimp only [tls13UnpadRevLoop] at hstepEq
        exact hB _ mL ⟨by rw [hstepEq], by rw [hstepEq], by rw [hstepEq], hmL⟩
    · intro _ L _ hL; t_wp_unfold
      rw [show len = BitVec.ofNat 64 inner.length from
        BitVec.eq_of_toNat_eq (by rw [hlen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlenLt])]
      exact hL inner.length _ m ⟨(false, 0, 0), hpos, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, hm⟩
/-- Bridge lemma connecting `tls13UnpadInnerCtSpec` directly to `tls13UnpadInnerPlaintext`. -/
public theorem tls13UnpadInnerCt_spec_unpad (inner : List UInt8) :
    let (found, pos, ct) := tls13UnpadRevLoop inner inner.length (false, 0, 0)
    (if found then some (inner.take pos, ct) else none) = tls13UnpadInnerPlaintext inner ∧
    (found = true → pos < inner.length) ∧ (found = false → pos = 0 ∧ ct = 0) :=
  ⟨tls13UnpadScanCT_eq_unpad inner,
   tls13UnpadRevLoop_bounds inner inner.length (false, 0, 0) (Nat.le_refl _)
     (fun h => Bool.noConfusion h) (fun _ => ⟨rfl, rfl⟩)⟩
/-- Exact microarchitectural leakage trace of `tls13_unpad_inner_ct(buf, len, out_meta16)`. -/
@[expose] public def tls13UnpadInnerCtLeak (buf len out_meta16 : BitVec 64) : LeakTrace :=
  if len = 0#64 then [.branch true, .store i64 out_meta16, .store i64 (out_meta16 + 8#64)]
  else [.branch false] ++
    doWhileLeak 0 len.toNat (fun i => [.load i8 (buf + BitVec.ofNat 64 (len.toNat - 1 - i))]) ++
    [.store i64 out_meta16, .store i64 (out_meta16 + 8#64), .store i8 (out_meta16 + 8#64)]
/-- Constant-time `ObsSem.ct` proof for `tls13_unpad_inner_ct`. -/
public theorem tls13UnpadInnerCt_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT (Pub := BitVec 64 × BitVec 64 × BitVec 64) (Sec := Mem 64)
      Γ tls13UnpadInnerCtFn.body
      (fun (buf, len, out_meta16) _ => (buf, len, out_meta16, ())) (fun _ m => m)
      (fun (buf, len, out_meta16) m => ∃ R, (region buf len.toNat ⋆ region out_meta16 16 ⋆ R) m)
      (fun (buf, len, out_meta16) => tls13UnpadInnerCtLeak buf len out_meta16) := by
  rintro ⟨buf, len, out_meta16⟩ m tr₀ ⟨R, hm⟩; have h16 : 16 ≤ 2 ^ 64 := by decide
  dsimp only [Func.wpGen, tls13UnpadInnerCtFn]; t_ct_unfold; dsimp only [CmpOp.evalBits]
  by_cases h0 : len = 0#64
  · rw [decide_eq_true h0]; refine ⟨fun _ => ?_, fun hf => Bool.noConfusion hf⟩
    obtain ⟨hok0, hm1⟩ := CtKit.store_region_bits (b := 8) (off := 0) 0#64 (by decide) (by decide)
      h16 (sep_ac hm : (region out_meta16 16 ⋆ (region buf len.toNat ⋆ R)) m)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hok0 hm1
    obtain ⟨hok1, _⟩ := CtKit.store_region_bits (b := 8) (off := 8) 0#64
      (by decide) (by decide) h16 hm1
    exact ⟨hok0, hok1, by simp [tls13UnpadInnerCtLeak, h0, List.append_assoc]⟩
  · rw [decide_eq_false h0]; refine ⟨fun hf => Bool.noConfusion hf, fun _ => ?_⟩
    have hpos : 0 < len.toNat := by
      have : len.toNat ≠ 0 := fun hz => h0 (BitVec.eq_of_toNat_eq (by simpa using hz)); omega
    let body : Nat → LeakTrace := fun i => [.load i8 (buf + BitVec.ofNat 64 (len.toNat - 1 - i))]
    let trPfx := tr₀ ++ [.branch false]
    refine wpGen_ct_loop_break_group
      (fun _ mEnd trEnd => (region buf len.toNat ⋆ region out_meta16 16 ⋆ R) mEnd ∧
        trEnd = trPfx ++ doWhileLeak 0 len.toNat body)
      (fun n (remv, _, _, _, ()) mL trL => 1 ≤ n ∧ n ≤ len.toNat ∧ remv = BitVec.ofNat 64 n ∧
        (region buf len.toNat ⋆ region out_meta16 16 ⋆ R) mL ∧
        trL = trPfx ++ iterLeak 0 (len.toNat - n) fun j =>
          body j ++ [.branch (decide (j + 1 < len.toNat))]) ?_ ?_ ?_
    · rintro _ ⟨_, dpos, dct, ⟨⟩⟩ mEnd trEnd ⟨hmE, htrE⟩
      dsimp only [Blocks.get_here]; t_ct_unfold
      obtain ⟨hok0, hm1⟩ := CtKit.store_region_bits (b := 8) (off := 0) dpos (by decide) (by decide)
        h16 (sep_ac hmE : (region out_meta16 16 ⋆ (region buf len.toNat ⋆ R)) mEnd)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hok0 hm1
      obtain ⟨hok1, hm2⟩ := CtKit.store_region_bits (b := 8) (off := 8) 0#64
        (by decide) (by decide) h16 hm1
      obtain ⟨hok2, _⟩ := CtKit.store_region_bits (b := 1) (off := 8) dct
        (by decide) (by decide) h16 hm2
      exact ⟨hok0, hok1, hok2, by
        rw [htrE]; simp [tls13UnpadInnerCtLeak, h0, trPfx, body, List.append_assoc]⟩
    · rintro B L n ⟨remv, foundv, posv, ctv, ⟨⟩⟩ mL trL hB hL ⟨hn1, hnLe, rfl, hmL, htrL⟩
      dsimp only [Blocks.get_here]; t_ct_unfold; let i := len.toNat - n
      have hsub : BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (len.toNat - 1 - i) := by
        rw [show len.toNat - 1 - i = n - 1 by omega]
        exact HmacHkdf.bv64_sub_nat n 1 hn1 (Nat.lt_of_le_of_lt hnLe len.isLt)
      rw [hsub]
      obtain ⟨bv, hbv⟩ := CtKit.load_region_bits (b := 1) (off := len.toNat - 1 - i)
        (by decide) (by omega) (Nat.le_of_lt len.isLt)
        (sep_ac hmL : (region buf len.toNat ⋆ (region out_meta16 16 ⋆ R)) mL)
      refine ⟨bv, hbv, ?_⟩; dsimp only [CmpOp.evalBits]
      have hneEq : decide (BitVec.ofNat 64 (len.toNat - 1 - i) ≠ 0#64) =
          decide (i + 1 < len.toNat) := by
        rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]; constructor
        · intro hne; have hz : len.toNat - 1 - i ≠ 0 :=
            fun h => hne ((bv_eq_zero_iff (Nat.lt_of_le_of_lt (by omega) len.isLt)).mpr h); omega
        · intro hlt heq
          have := (bv_eq_zero_iff (Nat.lt_of_le_of_lt (by omega) len.isLt)).mp heq; omega
      rw [hneEq]; refine ⟨fun hmore => ?_, fun hdone => ?_⟩
      · rw [hmore]; have hi1 : i + 1 < len.toNat := of_decide_eq_true hmore
        refine hL (len.toNat - (i + 1)) _ mL _ (by omega)
          ⟨by omega, by omega, by congr 1; omega, hmL, ?_⟩
        rw [show len.toNat - (len.toNat - (i + 1)) = i + 1 by omega, htrL]
        simpa [body, List.append_assoc] using doWhileLeak_step trPfx 0 i len.toNat body hi1
      · rw [hdone]; have hi1 : i + 1 = len.toNat := by have := of_decide_eq_false hdone; omega
        refine hB _ mL _ ⟨hmL, ?_⟩; rw [htrL]
        simpa [body, List.append_assoc] using doWhileLeak_last trPfx 0 i len.toNat body hi1
    · intro _ L _ hL; t_ct_unfold
      refine hL len.toNat _ m trPfx ⟨hpos, Nat.le_refl _,
        BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt len.isLt]), hm,
        by simp [Nat.sub_self, iterLeak]⟩
/-- Two-run noninterference for `tls13_unpad_inner_ct`: secret plaintext bytes, padding length,
and inner content type produce ZERO differences in the microarchitectural leakage trace! -/
public theorem tls13UnpadInnerCt_noninterference (Γ : WpEnvG LeakTrace)
    (buf len out_meta16 : BitVec 64) {m₁ m₂ : Mem 64}
    (hv₁ : ∃ R, (region buf len.toNat ⋆ region out_meta16 16 ⋆ R) m₁)
    (hv₂ : ∃ R, (region buf len.toNat ⋆ region out_meta16 16 ⋆ R) m₂) :
    ∃ L : LeakTrace,
      tls13UnpadInnerCtFn.body.wpGen ObsSem.ct Γ (buf, len, out_meta16, ()) m₁ []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      tls13UnpadInnerCtFn.body.wpGen ObsSem.ct Γ (buf, len, out_meta16, ()) m₂ []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference (pub := (buf, len, out_meta16)) (tls13UnpadInnerCt_isCT Γ) hv₁ hv₂

/-! ## 3. Full `tls13KeySched256Mod` WP & `ModuleOk` (`<= std3`) -/
private theorem split_work576_ks (work : BitVec 64) :
    region work HmacHkdf.hmacWorkBytes =
      (region work 256 ⋆ region (work + 256) 160 ⋆ region (work + 416) 64 ⋆
        region (work + 480) 64 ⋆ region (work + 544) 32) := by
  rw [show HmacHkdf.hmacWorkBytes = 256 + (160 + (64 + (64 + 32))) from rfl,
    region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide), HmacHkdf.bv_add_ofNat_add, HmacHkdf.bv_add_ofNat_add,
    HmacHkdf.bv_add_ofNat_add]
  simp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat, sep_assoc]
private theorem collapse_work576_ks {w : BitVec 64} {k0 op idg : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hk : k0.length = 64) (ho : op.length = 64) (hi : idg.length = 32)
    (hm : ((array (t := i32) w HmacHkdf.KList ⋆ region (w + 256) 160 ⋆
      Eq (k0.At (w + 416)) ⋆ Eq (op.At (w + 480)) ⋆ Eq (idg.At (w + 544))) ⋆ R) m) :
    (region w HmacHkdf.hmacWorkBytes ⋆ R) m := by
  rw [split_work576_ks w]; exact sep_mono (sep_mono2 (sep_mono2 (sep_mono2 (sep_mono2
    (fun _ hf => (show i32.bytes * HmacHkdf.KList.length = 256 by rw [HmacHkdf.KList_length]; rfl) ▸
      array_to_region (t := i32) (by rw [HmacHkdf.KList_length]; decide) hf)
    (fun _ h => h)) (bytes_to_reg hk)) (bytes_to_reg ho)) (bytes_to_reg hi)) hm
/-- Alias-tolerant extension of `HmacHkdf.hmacSha256Spec` permitting `key = msg`. -/
@[expose] public def hmacSha256AliasSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (out, key, klen, msg, mlen, work, ()) m Q X =>
    HmacHkdf.hmacSha256Spec (out, key, klen, msg, mlen, work, ()) m Q X ∨
    (key = msg ∧ klen = mlen ∧ klen.toNat < HmacHkdf.maxMsgBytes ∧
      ∃ (bs : List UInt8) (R : Mem 64 → Prop),
        klen.toNat = bs.length ∧
        (region out 32 ⋆ Eq (bs.At key) ⋆ region work HmacHkdf.hmacWorkBytes ⋆ R) m ∧
        ∀ m', (Eq ((HmacHkdf.hmacSha256 bs bs).At out) ⋆ Eq (bs.At key) ⋆
          Eq ((List.replicate HmacHkdf.hmacWorkBytes 0).At work) ⋆ R) m' → Q (1#64, ()) m')
/-- Alias-tolerant extension of `HmacHkdf.hkdfExtractSpec` permitting `salt = ikm`. -/
@[expose] public def hkdfExtractAliasSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (prk, salt, slen, ikm, ilen, work, ()) m Q X =>
    HmacHkdf.hkdfExtractSpec (prk, salt, slen, ikm, ilen, work, ()) m Q X ∨
    (salt = ikm ∧ slen = ilen ∧ slen.toNat < HmacHkdf.maxMsgBytes ∧
      ∃ (bs : List UInt8) (R : Mem 64 → Prop),
        slen.toNat = bs.length ∧
        (region prk 32 ⋆ Eq (bs.At salt) ⋆ region work HmacHkdf.hmacWorkBytes ⋆ R) m ∧
        ∀ m', (Eq ((HmacHkdf.hkdfExtract bs bs).At prk) ⋆ Eq (bs.At salt) ⋆
          Eq ((List.replicate HmacHkdf.hmacWorkBytes 0).At work) ⋆ R) m' → Q (1#64, ()) m')
private theorem hmacSha256Alias_wp (Γ : Env)
    (hInitK : ∀ xs m Q X, HmacHkdf.sha256InitKSpec xs m Q X →
      Γ "sha256_init_k" [i64] [] xs m Q X)
    (hInitIv : ∀ xs m Q X, HmacHkdf.sha256InitIvSpec xs m Q X →
      Γ "sha256_init_iv" [i64] [] xs m Q X)
    (hNormK : ∀ xs m Q X, HmacHkdf.hmacNormKeySpec xs m Q X →
      Γ "hmac_norm_key" [i64, i64, i64, i64, i64] [] xs m Q X)
    (hXor : ∀ xs m Q X, HmacHkdf.hmacXorPad64Spec xs m Q X →
      Γ "hmac_xor_pad64" [i64, i64, i64] [] xs m Q X)
    (hUpd : ∀ xs m Q X, HmacHkdf.sha256CtxUpdateSpec xs m Q X →
      Γ "sha256_ctx_update" [i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hFin : ∀ xs m Q X, HmacHkdf.sha256CtxFinalSpec xs m Q X →
      Γ "sha256_ctx_final" [i64, i64, i64, i64] [] xs m Q X)
    (hOuter : ∀ xs m Q X, HmacHkdf.hmacOuterHashSpec xs m Q X →
      Γ "hmac_outer_hash" [i64, i64, i64, i64, i64] [] xs m Q X)
    (hZero : ∀ xs m Q X, HmacHkdf.hmacMemzeroSpec xs m Q X →
      Γ "hmac_memzero" [i64, i64] [] xs m Q X) :
    ∀ xs m Q X, hmacSha256AliasSpec xs m Q X → Func.wp Γ HmacHkdf.hmacSha256Body xs m Q X := by
  rintro ⟨(out : BitVec 64), (key : BitVec 64), (klen : BitVec 64), (msg : BitVec 64),
    (mlen : BitVec 64), (work : BitVec 64), ⟨⟩⟩ m Q X
    (hdisj | ⟨rfl, rfl, hok, bs, R, hlen, hm, hQ⟩)
  · exact HmacHkdf.hmacSha256_wp Γ hInitK hInitIv hNormK hXor hUpd hFin hOuter hZero _ m Q X hdisj
  · dsimp only [Func.wp, HmacHkdf.hmacSha256Body]; t_wp_unfold
    rw [show (BitVec.ofNat 64 HmacHkdf.maxMsgBytes).ule klen = false by
      simp [BitVec.ule, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by decide : HmacHkdf.maxMsgBytes < 2 ^ 64)]; omega]
    refine ⟨fun hf => Bool.noConfusion hf, fun _ => ⟨fun hf => Bool.noConfusion hf, fun _ => ?_⟩⟩
    rw [split_work576_ks work] at hm
    let k0 := HmacHkdf.hmacNormalizeKey bs; let ipadBs := HmacHkdf.xorPad k0 0x36
    let opadBs := HmacHkdf.xorPad k0 0x5c; let idigBs := HmacHkdf.sha256Digest (ipadBs ++ bs)
    have hk0Len : k0.length = 64 := HmacHkdf.hmacNormalizeKey_length bs
    have hipadLen : ipadBs.length = 64 := by simp [ipadBs, HmacHkdf.xorPad_length, hk0Len]
    have hopadLen : opadBs.length = 64 := by simp [opadBs, HmacHkdf.xorPad_length, hk0Len]
    have hbsBound : bs.length < 2 ^ 60 := hlen ▸ hok
    let Rk := region (work + 256) 160 ⋆ region (work + 416) 64 ⋆
      region (work + 480) 64 ⋆ region (work + 544) 32 ⋆ region out 32 ⋆ Eq (bs.At key) ⋆ R
    refine HmacHkdf.stepCall (fun () m1 => (array (t := i32) work HmacHkdf.KList ⋆ Rk) m1)
      (hInitK _ m _ X ⟨Rk, by dsimp only [Rk, Arg.val]; exact sep_ac hm, fun _ h => h⟩)
      fun () m1 hm1 => ?_
    t_wp_unfold; dsimp only [Rk] at hm1
    let Rn := region (work + 480) 64 ⋆ region (work + 544) 32 ⋆ region out 32 ⋆ R
    refine HmacHkdf.stepCall (fun () m2 => (Eq (k0.At (work + 416)) ⋆ Eq (bs.At key) ⋆
        array (t := i32) work HmacHkdf.KList ⋆ region (work + 256) 160 ⋆ Rn) m2)
      (hNormK _ m1 _ X ⟨bs, Rn, hlen, Nat.lt_trans hbsBound (by decide : 2 ^ 60 < 2 ^ 61),
        by dsimp only [Rn, Arg.val]; exact sep_ac hm1, fun _ h => h⟩) fun () m2 hm2 => ?_
    dsimp only [Rn] at hm2
    let Rx1 := array (t := i32) work HmacHkdf.KList ⋆ region (work + 256) 160 ⋆
      region (work + 544) 32 ⋆ region out 32 ⋆ Eq (bs.At key) ⋆ R
    refine HmacHkdf.stepCall (fun () m3 => (Eq (ipadBs.At (work + 480)) ⋆
        Eq (k0.At (work + 416)) ⋆ Rx1) m3)
      (hXor _ m2 _ X ⟨k0, 0x36, Rx1, HmacHkdf.ipadWord64_eq_rep, hk0Len,
        by dsimp only [Rx1, Arg.val]; exact sep_ac hm2, fun _ h => h⟩) fun () m3 hm3 => ?_
    dsimp only [Rx1] at hm3
    let Rbase := Eq (k0.At (work + 416)) ⋆ region (work + 544) 32 ⋆ region out 32 ⋆ R
    refine HmacHkdf.stepInitCtx_wp hInitIv (Eq (ipadBs.At (work + 480)) ⋆ Eq (bs.At key) ⋆
        array (t := i32) work HmacHkdf.KList ⋆ Rbase)
      (by dsimp only [Rbase]; exact sep_ac hm3) fun m4 hm4 => ?_
    refine HmacHkdf.stepUpdate_wp hUpd [] ipadBs 64 (Eq (bs.At key) ⋆ Rbase) rfl rfl
      (by rw [hipadLen]; exact Nat.le_refl _) (by rw [hipadLen]; decide) (by decide)
      (sep_ac hm4) fun m5 hm5 => ?_
    rw [List.nil_append, List.take_of_length_le (by rw [hipadLen]; exact Nat.le_refl _)] at hm5
    refine HmacHkdf.stepUpdate_wp hUpd ipadBs bs bs.length (Eq (ipadBs.At (work + 480)) ⋆ Rbase)
      (by dsimp [Arg.val]; rw [hipadLen]) (by dsimp [Arg.val]; exact hlen) (Nat.le_refl _)
      (by omega) (by rw [hipadLen]; omega) (sep_ac hm5) fun m6 hm6 => ?_
    rw [List.take_of_length_le (Nat.le_refl _)] at hm6
    let Rf := Eq (ipadBs.At (work + 480)) ⋆ Eq (bs.At key) ⋆
      Eq (k0.At (work + 416)) ⋆ region out 32 ⋆ R
    refine HmacHkdf.stepFinal_wp hFin (ipadBs ++ bs) Rf
      (by dsimp [Arg.val]; rw [List.length_append, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by rw [hipadLen]; omega)]) (by rw [List.length_append, hipadLen]; omega)
      (by dsimp only [Rbase, Rf] at hm6 ⊢; exact sep_ac hm6) fun m7 hm7 => ?_
    dsimp only [Rf] at hm7
    have hm7R : (region (work + 480) 64 ⋆ (Eq (idigBs.At (work + 544)) ⋆
        region (work + 256) 160 ⋆ array (t := i32) work HmacHkdf.KList ⋆
        Eq (k0.At (work + 416)) ⋆ region out 32 ⋆ Eq (bs.At key) ⋆ R)) m7 :=
      sep_mono (bytes_to_reg hipadLen) (sep_ac hm7)
    let Rx2 := Eq (idigBs.At (work + 544)) ⋆ region (work + 256) 160 ⋆
      array (t := i32) work HmacHkdf.KList ⋆ region out 32 ⋆ Eq (bs.At key) ⋆ R
    refine HmacHkdf.stepCall (fun () m8 => (Eq (opadBs.At (work + 480)) ⋆
        Eq (k0.At (work + 416)) ⋆ Rx2) m8)
      (hXor _ m7 _ X ⟨k0, 0x5c, Rx2, HmacHkdf.opadWord64_eq_rep, hk0Len,
        by dsimp only [Rx2, Arg.val]; exact sep_ac hm7R, fun _ h => h⟩) fun () m8 hm8 => ?_
    dsimp only [Rx2] at hm8; let Ro := Eq (k0.At (work + 416)) ⋆ Eq (bs.At key) ⋆ R
    refine HmacHkdf.stepCall (fun () m9 => (Eq ((HmacHkdf.hmacSha256 bs bs).At out) ⋆
        Eq (opadBs.At (work + 480)) ⋆ Eq (idigBs.At (work + 544)) ⋆
        array (t := i32) work HmacHkdf.KList ⋆ region (work + 256) 160 ⋆ Ro) m9)
      (hOuter _ m8 _ X ⟨opadBs, idigBs, Ro, hopadLen, HmacHkdf.sha256Digest_length _,
        by dsimp only [Ro, Arg.val]; exact sep_ac hm8, fun _ h => h⟩) fun () m9 hm9 => ?_
    dsimp only [Ro] at hm9; refine HmacHkdf.stepMemzero_wp hZero (n := HmacHkdf.hmacWorkBytes) rfl
      (collapse_work576_ks (R := Eq ((HmacHkdf.hmacSha256 bs bs).At out) ⋆ Eq (bs.At key) ⋆ R)
        hk0Len hopadLen (HmacHkdf.sha256Digest_length _) (sep_ac hm9)) fun m10 hm10 => ?_
    t_wp_unfold; exact hQ m10 (sep_ac hm10)
private theorem hkdfExtractAlias_wp (Γ : Env)
    (hHmac : ∀ xs m Q X, hmacSha256AliasSpec xs m Q X →
      Γ "hmac_sha256" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, hkdfExtractAliasSpec xs m Q X → Func.wp Γ HmacHkdf.hkdfExtractBody xs m Q X := by
  rintro ⟨(prk : BitVec 64), (salt : BitVec 64), (slen : BitVec 64), (ikm : BitVec 64),
    (ilen : BitVec 64), (work : BitVec 64), ⟨⟩⟩ m Q X
    (hdisj | ⟨rfl, rfl, hok, bs, R, hlen, hm, hQ⟩)
  · exact HmacHkdf.hkdfExtract_wp Γ (fun xs m Q X h => hHmac xs m Q X (Or.inl h)) _ m Q X hdisj
  · dsimp only [Func.wp, HmacHkdf.hkdfExtractBody]
    refine HmacHkdf.stepCall Q (hHmac _ m Q X (Or.inr ⟨rfl, rfl, hok, bs, R, hlen, hm,
      fun m' hm' => hQ m' (by rwa [HmacHkdf.hkdfExtract_eq_hmacSha256])⟩))
      (fun ⟨_, ⟨⟩⟩ _ hm' => by t_wp_unfold; exact hm')
/-! ### 3A. `tls13_derive_secret_sha256` & `tls13_derive_key_iv_aes128` -/
/-- Functional contract for `tls13_derive_secret_sha256`. -/
@[expose] public def tls13DeriveSecret256Spec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (out_ws, secret, label, label_len, thash, thash_len, ()) m Q _ =>
    if label_len.toNat ≤ 249 ∧ thash_len.toNat ≤ 255 then
      ∃ (secBs lblBs thBs : List UInt8) (R : Mem 64 → Prop),
        secBs.length = 32 ∧ label_len.toNat = lblBs.length ∧ thash_len.toNat = thBs.length ∧
        (region out_ws tls13DeriveSecret256WorkBytes ⋆
          Eq (secBs.At secret) ⋆ Eq (lblBs.At label) ⋆ Eq (thBs.At thash) ⋆ R) m ∧
        ∀ m', (Eq ((deriveSecret .sha256 secBs lblBs thBs).At out_ws) ⋆
          region (out_ws + 32#64) (tls13DeriveSecret256WorkBytes - 32) ⋆
          Eq (secBs.At secret) ⋆ Eq (lblBs.At label) ⋆ Eq (thBs.At thash) ⋆ R) m' → Q (1#64, ()) m'
    else Q (0#64, ()) m
private theorem tls13DeriveSecret256_split520 (p : BitVec 64) {encLen : Nat} (hle : encLen ≤ 520) :
    region p 520 = (region p encLen ⋆ region (p + BitVec.ofNat 64 encLen) (520 - encLen)) := by
  have h := region_split (a := p) (n1 := encLen) (n2 := 520 - encLen) (by omega)
  rwa [show encLen + (520 - encLen) = 520 by omega] at h
public theorem tls13DeriveSecret256_wp (Γ : Env)
    (hEnc : ∀ xs m Q X, tls13EncodeHkdfLabelSpec xs m Q X →
      Γ "tls13_encode_hkdf_label" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hExp : ∀ xs m Q X, HmacHkdf.hkdfExpandSpec xs m Q X →
      Γ "hkdf_expand_sha256" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hZero : ∀ xs m Q X, HmacHkdf.hmacMemzeroSpec xs m Q X →
      Γ "hmac_memzero" [i64, i64] [] xs m Q X) :
    ∀ xs m Q X, tls13DeriveSecret256Spec xs m Q X →
      Func.wp Γ tls13DeriveSecret256Fn.body xs m Q X := by
  rintro ⟨(out_ws : BitVec 64), (secret : BitVec 64), (label : BitVec 64),
    (label_len : BitVec 64), (thash : BitVec 64), (thash_len : BitVec 64), ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, tls13DeriveSecret256Fn, tls13DeriveSecretBody, callHkdfExpandK,
    callHashMemzeroK]; t_wp_unfold; dsimp only [tls13DeriveSecret256Spec] at hspec
  by_cases hok : label_len.toNat ≤ 249 ∧ thash_len.toNat ≤ 255
  · rw [ite_eq_left hok] at hspec
    rcases hspec with ⟨secBs, lblBs, thBs, R, hsecLen, hllen, htlen, hm, hQ⟩
    let encLen := 10 + lblBs.length + thBs.length
    have hencLe : encLen ≤ 520 := by dsimp [encLen]; omega
    rw [show region out_ws tls13DeriveSecret256WorkBytes =
        (region out_ws 712 ⋆ region (out_ws + 712#64) encLen ⋆
          region (out_ws + 712#64 + BitVec.ofNat 64 encLen) (520 - encLen)) by
      change region out_ws (712 + 520) = _
      rw [region_split (by decide), tls13DeriveSecret256_split520 _ hencLe]; simp only [sep_assoc]]
      at hm
    let enc := CbsCbb.encodeHkdfLabel 32 lblBs thBs
    have hencL : enc.length = encLen := encodeHkdfLabel_length 32 lblBs thBs
    let Renc := region out_ws 712 ⋆
      region (out_ws + 712#64 + BitVec.ofNat 64 encLen) (520 - encLen) ⋆ Eq (secBs.At secret) ⋆ R
    refine HmacHkdf.stepCall (fun (r, ()) m1 => r = BitVec.ofNat 64 encLen ∧
        (Eq (enc.At (out_ws + 712#64)) ⋆ Eq (lblBs.At label) ⋆ Eq (thBs.At thash) ⋆ Renc) m1)
      (hEnc _ m _ X (by dsimp only [tls13EncodeHkdfLabelSpec, vals, Arg.val]
                        rw [ite_eq_left ⟨by decide, hok.1, hok.2⟩]
                        exact ⟨lblBs, thBs, Renc, hllen, htlen,
                          by dsimp only [Renc, encLen] at hm ⊢; exact sep_ac hm,
                          fun _ h => ⟨rfl, h⟩⟩)) fun ⟨r, ⟨⟩⟩ m1 ⟨hr, hm1⟩ => ?_
    subst hr; dsimp only [Renc] at hm1; t_wp_unfold
    refine ⟨fun _ => ?_, fun hz => by
      have := (bv_eq_zero_iff (by dsimp [encLen]; omega)).mp hz; dsimp [encLen] at this; omega⟩
    have hencToNat : (BitVec.ofNat 64 encLen).toNat = encLen := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [encLen]; omega)]
    let Rexp := region (out_ws + 712#64 + BitVec.ofNat 64 encLen) (520 - encLen) ⋆
      Eq (lblBs.At label) ⋆ Eq (thBs.At thash) ⋆ R
    refine HmacHkdf.stepCall (fun (ok, ()) m2 => ok = 1#64 ∧
        (Eq ((deriveSecret .sha256 secBs lblBs thBs).At out_ws) ⋆
          Eq ((List.replicate HmacHkdf.hkdfExpandWorkBytes 0).At (out_ws + 32#64)) ⋆
          Eq (secBs.At secret) ⋆ Eq (enc.At (out_ws + 712#64)) ⋆ Rexp) m2)
      (hExp _ m1 _ X (by
        dsimp only [HmacHkdf.hkdfExpandSpec, vals, Arg.val]
        rw [ite_eq_left ⟨by decide, by decide, by decide,
          by rw [hencToNat]; dsimp [HmacHkdf.maxMsgBytes, encLen]; omega⟩]
        exact ⟨secBs, enc, Rexp, hsecLen.symm, hencToNat.trans hencL.symm,
          by dsimp only [Rexp]; exact sep_ac hm1, fun _ h => ⟨rfl, h⟩⟩))
      fun ⟨ok, ⟨⟩⟩ m2 ⟨hok1, hm2⟩ => ?_
    subst hok1; dsimp only [Rexp] at hm2
    have hm2Z : (region (out_ws + 712#64) encLen ⋆
        (Eq ((deriveSecret .sha256 secBs lblBs thBs).At out_ws) ⋆
         Eq ((List.replicate HmacHkdf.hkdfExpandWorkBytes 0).At (out_ws + 32#64)) ⋆
         region (out_ws + 712#64 + BitVec.ofNat 64 encLen) (520 - encLen) ⋆
         Eq (secBs.At secret) ⋆ Eq (lblBs.At label) ⋆ Eq (thBs.At thash) ⋆ R)) m2 :=
      sep_mono (bytes_to_reg hencL) (sep_ac hm2)
    refine HmacHkdf.stepMemzero_wp hZero hencToNat hm2Z fun m3 hm3 => ?_; t_wp_unfold
    have hm3' : (region (out_ws + 32#64) (tls13DeriveSecret256WorkBytes - 32) ⋆
        (Eq ((deriveSecret .sha256 secBs lblBs thBs).At out_ws) ⋆
         Eq (secBs.At secret) ⋆ Eq (lblBs.At label) ⋆ Eq (thBs.At thash) ⋆ R)) m3 := by
      rw [show region (out_ws + 32#64) (tls13DeriveSecret256WorkBytes - 32) =
          (region (out_ws + 32#64) 680 ⋆ region (out_ws + 712#64) encLen ⋆
           region (out_ws + 712#64 + BitVec.ofNat 64 encLen) (520 - encLen)) by
        change region (out_ws + 32#64) (680 + 520) = _
        rw [region_split (by decide), show out_ws + 32#64 + 680#64 = out_ws + 712#64 by
            rw [BitVec.add_assoc]; rfl,
          tls13DeriveSecret256_split520 _ hencLe]; simp only [sep_assoc]]
      exact sep_mono (sep_mono2 (sep_mono2 rep0_to_reg rep0_to_reg) (fun _ h => h)) (sep_ac hm3)
    exact hQ m3 (sep_ac hm3')
  · rw [ite_eq_right hok] at hspec
    refine HmacHkdf.stepCall (fun (r, ()) m1 => r = 0#64 ∧ m1 = m)
      (hEnc _ m _ X (by dsimp only [tls13EncodeHkdfLabelSpec, vals, Arg.val]
                        rw [ite_eq_right (fun h => hok ⟨h.2.1, h.2.2⟩)]; exact ⟨rfl, rfl⟩))
      fun ⟨r, ⟨⟩⟩ m1 ⟨hr0, hm1⟩ => by
        subst hr0 hm1; t_wp_unfold; exact ⟨fun hne => absurd rfl hne, fun _ => hspec⟩
/-- Functional contract for `tls13_derive_key_iv_aes128`. -/
@[expose] public def tls13DeriveKeyIv256Spec : Spec [i64, i64] [i64] :=
  fun (out_ws, traffic, ()) m Q _ =>
    ∃ (trBs : List UInt8) (R : Mem 64 → Prop), trBs.length = 32 ∧
      (region out_ws tls13DeriveKeyIv256WorkBytes ⋆ Eq (trBs.At traffic) ⋆ R) m ∧
      let tk := deriveTrafficKeys .aes128GcmSha256 trBs
      ∀ m', (Eq ((tk.key ++ tk.iv).At out_ws) ⋆
        region (out_ws + 28#64) (tls13DeriveKeyIv256WorkBytes - 28) ⋆
        Eq (trBs.At traffic) ⋆ R) m' → Q (1#64, ()) m'
public theorem tls13DeriveKeyIv256_wp (Γ : Env)
    (hEnc : ∀ xs m Q X, tls13EncodeHkdfLabelSpec xs m Q X →
      Γ "tls13_encode_hkdf_label" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hExp : ∀ xs m Q X, HmacHkdf.hkdfExpandSpec xs m Q X →
      Γ "hkdf_expand_sha256" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hZero : ∀ xs m Q X, HmacHkdf.hmacMemzeroSpec xs m Q X →
      Γ "hmac_memzero" [i64, i64] [] xs m Q X) :
    ∀ xs m Q X, tls13DeriveKeyIv256Spec xs m Q X →
      Func.wp Γ tls13DeriveKeyIv256Fn.body xs m Q X := by
  rintro ⟨(out_ws : BitVec 64), (traffic : BitVec 64), ⟨⟩⟩ m Q X ⟨trBs, R, htrLen, hm, hQ⟩
  dsimp only [Func.wp, tls13DeriveKeyIv256Fn, tls13DeriveKeyIvBody, callHkdfExpandK,
    callHashMemzeroK]; t_wp_unfold
  obtain ⟨lbl_buf, hlblDef⟩ : ∃ x, x = out_ws + 720#64 := ⟨_, rfl⟩
  obtain ⟨str_buf, hstrDef⟩ : ∃ x, x = lbl_buf + 32#64 := ⟨_, rfl⟩
  rw [show region out_ws tls13DeriveKeyIv256WorkBytes =
      (region out_ws 720 ⋆ region lbl_buf 32 ⋆ region str_buf 8 ⋆ region (lbl_buf + 40#64) 8) by
    rw [show tls13DeriveKeyIv256WorkBytes = 720 + (32 + (8 + 8)) from rfl,
      region_split (by decide), region_split (by decide), region_split (by decide),
      hlblDef, hstrDef, hlblDef]; simp only [HmacHkdf.bv_add_ofNat_add, Nat.reduceAdd, sep_assoc]]
    at hm
  let Rtail := region (lbl_buf + 40#64) 8 ⋆ R
  have hm0 : (region out_ws 720 ⋆ region lbl_buf 32 ⋆ region str_buf 8 ⋆
      Eq (trBs.At traffic) ⋆ Rtail) m := by dsimp only [Rtail]; exact sep_ac hm
  have hlblDef3 : region lbl_buf 32 = (region lbl_buf 13 ⋆ region (lbl_buf + 13#64) 19) :=
    region_split (a := lbl_buf) (n1 := 13) (n2 := 19) (by decide)
  have hstr35 : region str_buf 8 = (region str_buf 3 ⋆ region (str_buf + 3#64) 5) :=
    region_split (a := str_buf) (n1 := 3) (n2 := 5) (by decide)
  have hlkLen : labelKey.length = 3 := by decide
  have hliLen : labelIv.length = 2 := by decide
  rw [show out_ws + 720#64 = lbl_buf from hlblDef.symm,
    show lbl_buf + (32 : BitVec 64) = str_buf from hstrDef.symm]; rw [hstr35] at hm0
  refine storeBytesAtK_wp 0 labelKey
    (R := region out_ws 720 ⋆ region lbl_buf 32 ⋆ region (str_buf + 3#64) 5 ⋆
      Eq (trBs.At traffic) ⋆ Rtail) (by rw [hlkLen]; decide)
    (by rw [hlkLen, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact sep_ac hm0)
    fun m1 hm1 => ?_
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hlblDef3] at hm1
  let encK := CbsCbb.encodeHkdfLabel 16 labelKey []
  have hencKL : encK.length = 13 := by rw [encodeHkdfLabel_length, hlkLen]; rfl
  let R1 := region out_ws 720 ⋆ region (lbl_buf + 13#64) 19 ⋆ region (str_buf + 3#64) 5 ⋆
    Eq (trBs.At traffic) ⋆ Rtail
  refine HmacHkdf.stepCall (fun (r, ()) m2 => r = 13#64 ∧
      (Eq (encK.At lbl_buf) ⋆ Eq (labelKey.At str_buf) ⋆ Eq (([] : List UInt8).At str_buf) ⋆ R1) m2)
    (hEnc _ m1 _ X (by dsimp only [tls13EncodeHkdfLabelSpec, vals, Arg.val]
                       rw [ite_eq_left (by decide)]
                       refine ⟨labelKey, [], R1, hlkLen.symm, rfl, ?_, fun _ h => ⟨rfl, h⟩⟩
                       rw [← eq_nil_At str_buf, hlkLen]; dsimp only [R1]; exact sep_ac hm1))
    fun ⟨r, ⟨⟩⟩ m2 ⟨hr13, hm2⟩ => ?_
  subst hr13; dsimp only [R1] at hm2
  rw [← eq_nil_At str_buf, region_split (a := out_ws) (n1 := 696) (n2 := 24) (by decide)] at hm2
  let tk := deriveTrafficKeys .aes128GcmSha256 trBs
  let R2 := region (out_ws + 696#64) 24 ⋆ region (lbl_buf + 13#64) 19 ⋆
    Eq (labelKey.At str_buf) ⋆ region (str_buf + 3#64) 5 ⋆ Rtail
  refine HmacHkdf.stepCall (fun (ok1, ()) m3 => ok1 = 1#64 ∧
      (Eq (tk.key.At out_ws) ⋆ Eq ((List.replicate 680 0).At (out_ws + 16#64)) ⋆
        Eq (trBs.At traffic) ⋆ Eq (encK.At lbl_buf) ⋆ R2) m3)
    (hExp _ m2 _ X (by dsimp only [HmacHkdf.hkdfExpandSpec, vals, Arg.val]
                       rw [ite_eq_left (by decide)]
                       exact ⟨trBs, encK, R2, htrLen.symm, by rw [hencKL]; rfl,
                         by dsimp only [R2]; exact sep_ac hm2, fun _ h => ⟨rfl, h⟩⟩))
    fun ⟨ok1, ⟨⟩⟩ m3 ⟨hok1, hm3⟩ => ?_
  subst hok1; dsimp only [R2] at hm3
  let R3a := Eq (tk.key.At out_ws) ⋆ Eq ((List.replicate 680 0).At (out_ws + 16#64)) ⋆
    Eq (trBs.At traffic) ⋆ region (out_ws + 696#64) 24 ⋆ Rtail
  have hm3S : (region str_buf 8 ⋆ (Eq (encK.At lbl_buf) ⋆
      region (lbl_buf + 13#64) 19 ⋆ R3a)) m3 := by
    rw [hstr35]; dsimp only [R3a]
    exact sep_mono (sep_mono2 (bytes_to_reg hlkLen) (fun _ h => h)) (sep_ac hm3)
  rw [region_split (a := str_buf) (n1 := 2) (n2 := 6) (by decide)] at hm3S
  refine storeBytesAtK_wp 0 labelIv
    (R := region (str_buf + 2#64) 6 ⋆ Eq (encK.At lbl_buf) ⋆ region (lbl_buf + 13#64) 19 ⋆ R3a)
    (by rw [hliLen]; decide)
    (by rw [hliLen, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact sep_ac hm3S)
    fun m4 hm4 => ?_
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hm4
  have hm4L32 : (region lbl_buf 32 ⋆ (Eq (labelIv.At str_buf) ⋆
      region (str_buf + 2#64) 6 ⋆ R3a)) m4 := by
    rw [hlblDef3]; exact sep_mono (sep_mono2 (bytes_to_reg hencKL) (fun _ h => h)) (sep_ac hm4)
  rw [region_split (a := lbl_buf) (n1 := 12) (n2 := 20) (by decide)] at hm4L32
  let encI := CbsCbb.encodeHkdfLabel 12 labelIv []
  have hencIL : encI.length = 12 := by rw [encodeHkdfLabel_length, hliLen]; rfl
  let R3 := region (lbl_buf + 12#64) 20 ⋆ region (str_buf + 2#64) 6 ⋆ R3a
  refine HmacHkdf.stepCall (fun (r, ()) m5 => r = 12#64 ∧
      (Eq (encI.At lbl_buf) ⋆ Eq (labelIv.At str_buf) ⋆ Eq (([] : List UInt8).At str_buf) ⋆ R3) m5)
    (hEnc _ m4 _ X (by dsimp only [tls13EncodeHkdfLabelSpec, vals, Arg.val]
                       rw [ite_eq_left (by decide)]
                       refine ⟨labelIv, [], R3, hliLen.symm, rfl, ?_, fun _ h => ⟨rfl, h⟩⟩
                       rw [← eq_nil_At str_buf, hliLen]; dsimp only [R3]; exact sep_ac hm4L32))
    fun ⟨r, ⟨⟩⟩ m5 ⟨hr12, hm5⟩ => ?_
  subst hr12; dsimp only [R3] at hm5; rw [← eq_nil_At str_buf] at hm5
  let R4a := Eq (labelIv.At str_buf) ⋆ region (lbl_buf + 12#64) 20 ⋆
    region (str_buf + 2#64) 6 ⋆ Eq (tk.key.At out_ws) ⋆ Rtail
  have hm5W704 : (region (out_ws + 16#64) 704 ⋆
      (Eq (encI.At lbl_buf) ⋆ Eq (trBs.At traffic) ⋆ R4a)) m5 := by
    rw [rpeel 16 680 696 24 rfl rfl (by decide)]; dsimp only [R3a] at hm5; dsimp only [R4a]
    exact sep_mono (sep_mono2 rep0_to_reg (fun _ h => h)) (sep_ac hm5)
  rw [rpeel 16 692 708 12 rfl rfl (by decide)] at hm5W704
  let R4 := region (out_ws + 708#64) 12 ⋆ R4a
  refine HmacHkdf.stepCall (fun (ok2, ()) m6 => ok2 = 1#64 ∧
      (Eq (tk.iv.At (out_ws + 16#64)) ⋆ Eq ((List.replicate 680 0).At (out_ws + 16#64 + 12#64)) ⋆
        Eq (trBs.At traffic) ⋆ Eq (encI.At lbl_buf) ⋆ R4) m6)
    (hExp _ m5 _ X (by dsimp only [HmacHkdf.hkdfExpandSpec, vals, Arg.val]
                       rw [ite_eq_left (by decide)]
                       exact ⟨trBs, encI, R4, htrLen.symm, by rw [hencIL]; rfl,
                         by dsimp only [R4]; exact sep_ac hm5W704, fun _ h => ⟨rfl, h⟩⟩))
    fun ⟨ok2, ⟨⟩⟩ m6 ⟨hok2, hm6⟩ => ?_
  subst hok2; dsimp only [R4, R4a] at hm6
  have hm6Z40 : (region lbl_buf 40 ⋆ (Eq (tk.iv.At (out_ws + 16#64)) ⋆
      Eq ((List.replicate 680 0).At (out_ws + 16#64 + 12#64)) ⋆ Eq (trBs.At traffic) ⋆
      region (out_ws + 708#64) 12 ⋆ Eq (tk.key.At out_ws) ⋆ Rtail)) m6 := by
    rw [show region lbl_buf 40 = (region lbl_buf 12 ⋆ region (lbl_buf + 12#64) 20 ⋆
        region str_buf 2 ⋆ region (str_buf + 2#64) 6) by
      rw [show (40 : Nat) = 12 + (20 + (2 + 6)) from rfl, region_split (by decide),
        region_split (by decide), region_split (by decide), hstrDef]
      simp only [HmacHkdf.bv_add_ofNat_add, Nat.reduceAdd, sep_assoc]]
    exact sep_mono (sep_mono2 (sep_mono2 (sep_mono2 (bytes_to_reg hencIL)
      (fun _ h => h)) (bytes_to_reg hliLen)) (fun _ h => h)) (sep_ac hm6)
  refine HmacHkdf.stepMemzero_wp hZero (n := 40) rfl hm6Z40 fun m7 hm7 => ?_
  t_wp_unfold; rw [show (1#64 : BitVec 64) &&& 1#64 = 1#64 from rfl]
  have hlen := deriveTrafficKeys_lengths .aes128GcmSha256 trBs
  have hm7' : (region (out_ws + 28#64) (tls13DeriveKeyIv256WorkBytes - 28) ⋆
      (Eq ((tk.key ++ tk.iv).At out_ws) ⋆ Eq (trBs.At traffic) ⋆ R)) m7 := by
    rw [show region (out_ws + 28#64) (tls13DeriveKeyIv256WorkBytes - 28) =
        (region (out_ws + 16#64 + 12#64) 680 ⋆ region (out_ws + 708#64) 12 ⋆
         region lbl_buf 40 ⋆ region (lbl_buf + 40#64) 8) by
      rw [show tls13DeriveKeyIv256WorkBytes - 28 = 680 + (12 + (40 + 8)) from rfl,
        region_split (by decide), region_split (by decide), region_split (by decide), hlblDef]
      simp only [HmacHkdf.bv_add_ofNat_add, Nat.reduceAdd, sep_assoc],
      ← eq_append_off hlen.1 (by rw [hlen.1, hlen.2]; decide)]
    dsimp only [Rtail] at hm7
    exact sep_mono (sep_mono2 (sep_mono2 (sep_mono2 rep0_to_reg (fun _ h => h)) rep0_to_reg)
      (fun _ h => h)) (sep_ac hm7)
  exact hQ m7 (sep_ac hm7')
/-! ### 3B. `tls13_key_schedule_sha256` Combinators, WP, & `tls13KeySched256Mod_ok` -/
/-- Exact 496-byte serialized output of `tls13_key_schedule_sha256` (`out_ws[0..496)`). -/
@[expose] public def tls13KeySched256Out (ecdhe32 chSh32 chSf32 : List UInt8) : List UInt8 :=
  let ks := computeKeySchedule .aes128GcmSha256 none ecdhe32 chSh32 chSf32
  ks.earlySecret ++ ks.derivedEarly ++ ks.handshakeSecret ++
  ks.clientHsTraffic ++ ks.serverHsTraffic ++
  (ks.clientHsKeys.key ++ ks.clientHsKeys.iv) ++ (ks.serverHsKeys.key ++ ks.serverHsKeys.iv) ++
  ks.clientFinishedKey ++ ks.serverFinishedKey ++ ks.derivedHs ++ ks.masterSecret ++
  ks.clientAppTraffic ++ ks.serverAppTraffic ++
  (ks.clientAppKeys.key ++ ks.clientAppKeys.iv) ++ (ks.serverAppKeys.key ++ ks.serverAppKeys.iv) ++
  tls13FinishedVerifyData .sha256 ks.clientFinishedKey chSf32
public theorem tls13KeySched256Out_length (ecdhe32 chSh32 chSf32 : List UInt8) :
    (tls13KeySched256Out ecdhe32 chSh32 chSf32).length = 496 := by
  rcases computeKeySchedule_lengths .aes128GcmSha256 none ecdhe32 chSh32 chSf32 with
    ⟨h0, h1, h2, h3, h4, h5k, h5i, h6k, h6i, h7, h8, h9, h10, h11, h12, h13k, h13i, h14k, h14i⟩
  have hv : (tls13FinishedVerifyData .sha256
      (computeKeySchedule .aes128GcmSha256 none ecdhe32 chSh32 chSf32).clientFinishedKey
      chSf32).length = 32 := Tls13Hash.hmac_length .sha256 _ _
  dsimp only [tls13KeySched256Out]
  simp only [List.length_append, h0, h1, h2, h3, h4, h5k, h5i, h6k, h6i, h7, h8, h9, h10, h11,
    h12, h13k, h13i, h14k, h14i, hv]; rfl
private theorem split_tmp1408_ext (tmpWork : BitVec 64) :
    region tmpWork 1408 = (region tmpWork 32 ⋆ region (tmpWork + 32#64) HmacHkdf.hmacWorkBytes ⋆
      region (tmpWork + 608#64) 800) := by
  rw [show (1408 : Nat) = 32 + (576 + 800) from rfl, region_split (by decide),
    region_split (by decide), HmacHkdf.bv_add_ofNat_add]; simp only [Nat.reduceAdd]; ac_rfl
private theorem collapse_tmp1408_ext {tmpWork : BitVec 64} {prkBs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hp : prkBs.length = 32)
    (hm : ((Eq (prkBs.At tmpWork) ⋆
      Eq ((List.replicate HmacHkdf.hmacWorkBytes 0).At (tmpWork + 32#64)) ⋆
      region (tmpWork + 608#64) 800) ⋆ R) m) : (region tmpWork 1408 ⋆ R) m := by
  rw [split_tmp1408_ext tmpWork]
  exact sep_mono (sep_mono2 (sep_mono2 (bytes_to_reg hp) rep0_to_reg) (fun _ h => h)) hm
private theorem extractSlotK256_core_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hExt : ∀ xs m Q X, hkdfExtractAliasSpec xs m Q X →
      Γ "hkdf_extract_sha256" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hCopy : ∀ xs m Q X, HmacHkdf.hmacCopyBytesSpec xs m Q X →
      Γ "hmac_copy_bytes" [i64, i64, i64] [] xs m Q X)
    {outBase tmpWork salt ikm : BitVec 64} {outOff : Nat} {prkBs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} {k : BitVec 64 → Expr Val Cont rs}
    (hprkLen : prkBs.length = 32)
    (hCall : ∀ R1, (region (outBase + BitVec.ofNat 64 outOff) 32 ⋆ region tmpWork 32 ⋆
        region (tmpWork + 32#64) HmacHkdf.hmacWorkBytes ⋆ region (tmpWork + 608#64) 800 ⋆ R) m →
      R1 = (region (outBase + BitVec.ofNat 64 outOff) 32 ⋆ region (tmpWork + 608#64) 800 ⋆ R) →
      hkdfExtractAliasSpec (tmpWork, salt, 32#64, ikm, 32#64, tmpWork + 32#64, ()) m
        (fun (r, ()) m1 => r = 1#64 ∧ (Eq (prkBs.At tmpWork) ⋆
          Eq ((List.replicate HmacHkdf.hmacWorkBytes 0).At (tmpWork + 32#64)) ⋆ R1) m1) X)
    (hm : (region (outBase + BitVec.ofNat 64 outOff) 32 ⋆ region tmpWork 1408 ⋆ R) m)
    (hk : ∀ m', (Eq (prkBs.At (outBase + BitVec.ofNat 64 outOff)) ⋆ region tmpWork 1408 ⋆ R) m' →
      wp Γ Q X (k 1#64) m') :
    wp Γ Q X (extractSlotK false outBase tmpWork salt ikm 1#64 outOff 32 k) m := by
  unfold extractSlotK callHkdfExtractK callHashCopyK; t_wp_unfold
  rw [split_tmp1408_ext tmpWork] at hm
  let R1 := region (outBase + BitVec.ofNat 64 outOff) 32 ⋆ region (tmpWork + 608#64) 800 ⋆ R
  refine HmacHkdf.stepCall (fun (r, ()) m1 => r = 1#64 ∧ (Eq (prkBs.At tmpWork) ⋆
      Eq ((List.replicate HmacHkdf.hmacWorkBytes 0).At (tmpWork + 32#64)) ⋆ R1) m1)
    (hExt _ m _ X (hCall R1 (sep_ac hm) rfl)) fun ⟨r, ⟨⟩⟩ m1 ⟨hr, hm1⟩ => ?_
  subst hr; dsimp only [R1] at hm1; t_wp_unfold
  let Rcp := Eq ((List.replicate HmacHkdf.hmacWorkBytes 0).At (tmpWork + 32#64)) ⋆
    region (tmpWork + 608#64) 800 ⋆ R
  refine HmacHkdf.stepCopy_wp hCopy (n := 32) (R := Rcp) rfl (by rw [hprkLen]; exact Nat.le_refl _)
    (by rw [hprkLen]; decide) (by dsimp only [Rcp]; exact sep_ac hm1) fun m2 hm2 => ?_
  rw [List.take_of_length_le (by rw [hprkLen]; exact Nat.le_refl _)] at hm2
  t_wp_unfold; rw [show (1#64 : BitVec 64) &&& 1#64 = 1#64 from rfl]; dsimp only [Rcp] at hm2
  exact hk m2 (sep_ac (collapse_tmp1408_ext (tmpWork := tmpWork)
    (R := Eq (prkBs.At (outBase + BitVec.ofNat 64 outOff)) ⋆ R) hprkLen (sep_ac hm2)))
private theorem extractSlotK256_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hExt : ∀ xs m Q X, hkdfExtractAliasSpec xs m Q X →
      Γ "hkdf_extract_sha256" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hCopy : ∀ xs m Q X, HmacHkdf.hmacCopyBytesSpec xs m Q X →
      Γ "hmac_copy_bytes" [i64, i64, i64] [] xs m Q X)
    {outBase tmpWork salt ikm : BitVec 64} {outOff : Nat} {sbs ibs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} {k : BitVec 64 → Expr Val Cont rs}
    (hsLen : sbs.length = 32) (hiLen : ibs.length = 32)
    (hm : (region (outBase + BitVec.ofNat 64 outOff) 32 ⋆ region tmpWork 1408 ⋆
      Eq (sbs.At salt) ⋆ Eq (ibs.At ikm) ⋆ R) m)
    (hk : ∀ m', (Eq ((HmacHkdf.hkdfExtract sbs ibs).At (outBase + BitVec.ofNat 64 outOff)) ⋆
      region tmpWork 1408 ⋆ Eq (sbs.At salt) ⋆ Eq (ibs.At ikm) ⋆ R) m' → wp Γ Q X (k 1#64) m') :
    wp Γ Q X (extractSlotK false outBase tmpWork salt ikm 1#64 outOff 32 k) m :=
  extractSlotK256_core_wp (R := Eq (sbs.At salt) ⋆ Eq (ibs.At ikm) ⋆ R)
    hExt hCopy (HmacHkdf.hkdfExtract_length sbs ibs)
    (fun R1 hm1 hR1 => Or.inl (by
      dsimp only [HmacHkdf.hkdfExtractSpec]; rw [ite_eq_left (by decide)]
      let Rext := region (outBase + BitVec.ofNat 64 outOff) 32 ⋆ region (tmpWork + 608#64) 800 ⋆ R
      exact ⟨sbs, ibs, Rext, hsLen.symm, hiLen.symm, by dsimp only [Rext]; exact sep_ac hm1,
        fun _ h => ⟨rfl, by rw [hR1]; dsimp only [Rext] at h; exact sep_ac h⟩⟩))
    (sep_ac hm) (fun m' hm' => hk m' (sep_ac hm'))
private theorem extractSlotK256_alias_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hExt : ∀ xs m Q X, hkdfExtractAliasSpec xs m Q X →
      Γ "hkdf_extract_sha256" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hCopy : ∀ xs m Q X, HmacHkdf.hmacCopyBytesSpec xs m Q X →
      Γ "hmac_copy_bytes" [i64, i64, i64] [] xs m Q X)
    {outBase tmpWork buf : BitVec 64} {outOff : Nat} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} {k : BitVec 64 → Expr Val Cont rs} (hLen : bs.length = 32)
    (hm : (region (outBase + BitVec.ofNat 64 outOff) 32 ⋆ region tmpWork 1408 ⋆
      Eq (bs.At buf) ⋆ R) m)
    (hk : ∀ m', (Eq ((HmacHkdf.hkdfExtract bs bs).At (outBase + BitVec.ofNat 64 outOff)) ⋆
      region tmpWork 1408 ⋆ Eq (bs.At buf) ⋆ R) m' → wp Γ Q X (k 1#64) m') :
    wp Γ Q X (extractSlotK false outBase tmpWork buf buf 1#64 outOff 32 k) m :=
  extractSlotK256_core_wp (R := Eq (bs.At buf) ⋆ R) hExt hCopy (HmacHkdf.hkdfExtract_length bs bs)
    (fun R1 hm1 hR1 => Or.inr (by
      let Rext := region (outBase + BitVec.ofNat 64 outOff) 32 ⋆ region (tmpWork + 608#64) 800 ⋆ R
      exact ⟨rfl, rfl, by decide, bs, Rext, hLen.symm, by dsimp only [Rext]; exact sep_ac hm1,
        fun _ h => ⟨rfl, by rw [hR1]; dsimp only [Rext] at h; exact sep_ac h⟩⟩))
    (sep_ac hm) (fun m' hm' => hk m' (sep_ac hm'))
private theorem deriveSecretSlotK256_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hDer : ∀ xs m Q X, tls13DeriveSecret256Spec xs m Q X →
      Γ "tls13_derive_secret_sha256" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hCopy : ∀ xs m Q X, HmacHkdf.hmacCopyBytesSpec xs m Q X →
      Γ "hmac_copy_bytes" [i64, i64, i64] [] xs m Q X)
    {outBase tmpWork lblStr secret thash : BitVec 64} {outOff thashLen : Nat}
    {label secBs thBs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : BitVec 64 → Expr Val Cont rs}
    (hLblLe : label.length ≤ 64) (hSecLen : secBs.length = 32)
    (hThLen : thBs.length = thashLen) (hThLe : thashLen ≤ 255)
    (hm : (region (outBase + BitVec.ofNat 64 outOff) 32 ⋆ region tmpWork 1408 ⋆
      region lblStr 64 ⋆ Eq (secBs.At secret) ⋆ Eq (thBs.At thash) ⋆ R) m)
    (hk : ∀ m',
      (Eq ((deriveSecret .sha256 secBs label thBs).At (outBase + BitVec.ofNat 64 outOff)) ⋆
        region tmpWork 1408 ⋆ region lblStr 64 ⋆ Eq (secBs.At secret) ⋆
        Eq (thBs.At thash) ⋆ R) m' → wp Γ Q X (k 1#64) m') :
    wp Γ Q X (deriveSecretSlotK false outBase tmpWork lblStr secret thash 1#64
      outOff label thashLen k) m := by
  unfold deriveSecretSlotK callDeriveSecretK callHashCopyK
  have hspLbl : region lblStr 64 = (region lblStr label.length ⋆
      region (lblStr + BitVec.ofNat 64 label.length) (64 - label.length)) := by
    have h := region_split (a := lblStr) (n1 := label.length) (n2 := 64 - label.length) (by omega)
    rwa [show label.length + (64 - label.length) = 64 by omega] at h
  rw [hspLbl, region_split (a := tmpWork) (n1 := 1232) (n2 := 176) (by decide)] at hm
  refine storeBytesAtK_wp 0 label
    (R := region (lblStr + BitVec.ofNat 64 label.length) (64 - label.length) ⋆
      region (outBase + BitVec.ofNat 64 outOff) 32 ⋆ region tmpWork tls13DeriveSecret256WorkBytes ⋆
      region (tmpWork + 1232#64) 176 ⋆ Eq (secBs.At secret) ⋆ Eq (thBs.At thash) ⋆ R) (by omega)
    (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact sep_ac hm)
    fun m1 hm1 => ?_
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hm1; t_wp_unfold
  let R1 := region (lblStr + BitVec.ofNat 64 label.length) (64 - label.length) ⋆
    region (outBase + BitVec.ofNat 64 outOff) 32 ⋆ region (tmpWork + 1232#64) 176 ⋆ R
  refine HmacHkdf.stepCall (fun (r, ()) m2 => r = 1#64 ∧
      (Eq ((deriveSecret .sha256 secBs label thBs).At tmpWork) ⋆
        region (tmpWork + 32#64) (tls13DeriveSecret256WorkBytes - 32) ⋆
        Eq (secBs.At secret) ⋆ Eq (label.At lblStr) ⋆ Eq (thBs.At thash) ⋆ R1) m2)
    (hDer _ m1 _ X (by
      dsimp only [tls13DeriveSecret256Spec, vals, Arg.val]
      have hlBv : (BitVec.ofNat 64 label.length).toNat = label.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have htBv : (BitVec.ofNat 64 thashLen).toNat = thashLen := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [ite_eq_left ⟨by omega, by omega⟩]
      exact ⟨secBs, label, thBs, R1, hSecLen, hlBv, htBv.trans hThLen.symm,
        by dsimp only [R1]; exact sep_ac hm1, fun _ h => ⟨rfl, h⟩⟩))
    fun ⟨r, ⟨⟩⟩ m2 ⟨hr, hm2⟩ => ?_
  subst hr; dsimp only [R1] at hm2; t_wp_unfold
  have hdsLen : (deriveSecret .sha256 secBs label thBs).length = 32 :=
    deriveSecret_length .sha256 secBs label thBs
  let Rcp := region (tmpWork + 32#64) (tls13DeriveSecret256WorkBytes - 32) ⋆
    Eq (secBs.At secret) ⋆ Eq (label.At lblStr) ⋆ Eq (thBs.At thash) ⋆
    region (lblStr + BitVec.ofNat 64 label.length) (64 - label.length) ⋆
    region (tmpWork + 1232#64) 176 ⋆ R
  refine HmacHkdf.stepCopy_wp hCopy (n := 32) (R := Rcp) rfl (by rw [hdsLen]; exact Nat.le_refl _)
    (by rw [hdsLen]; decide) (by dsimp only [Rcp]; exact sep_ac hm2) fun m3 hm3 => ?_
  dsimp only [Rcp] at hm3
  rw [List.take_of_length_le (by rw [hdsLen]; exact Nat.le_refl _)] at hm3
  t_wp_unfold; rw [show (1#64 : BitVec 64) &&& 1#64 = 1#64 from rfl]
  have hm3' : ((region tmpWork 1408 ⋆ region lblStr 64) ⋆
      (Eq ((deriveSecret .sha256 secBs label thBs).At (outBase + BitVec.ofNat 64 outOff)) ⋆
        Eq (secBs.At secret) ⋆ Eq (thBs.At thash) ⋆ R)) m3 := by
    rw [show region tmpWork 1408 =
        (region tmpWork 32 ⋆ region (tmpWork + 32#64) 1200 ⋆ region (tmpWork + 1232#64) 176) by
      rw [show (1408 : Nat) = 32 + (1200 + 176) from rfl, region_split (by decide),
        region_split (by decide), HmacHkdf.bv_add_ofNat_add]; simp only [Nat.reduceAdd]; ac_rfl,
      hspLbl]
    exact sep_mono (sep_mono2
      (sep_mono2 (sep_mono2 (bytes_to_reg hdsLen) (fun _ h => h)) (fun _ h => h))
      (sep_mono2 (bytes_to_reg rfl) (fun _ h => h))) (sep_ac hm3)
  exact hk m3 (sep_ac hm3')
private theorem deriveKeyIvSlotK256_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hKv : ∀ xs m Q X, tls13DeriveKeyIv256Spec xs m Q X →
      Γ "tls13_derive_key_iv_aes128" [i64, i64] [i64] xs m Q X)
    (hCopy : ∀ xs m Q X, HmacHkdf.hmacCopyBytesSpec xs m Q X →
      Γ "hmac_copy_bytes" [i64, i64, i64] [] xs m Q X)
    {outBase tmpWork : BitVec 64} {outOff trOff : Nat} {trBs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} {k : BitVec 64 → Expr Val Cont rs} (htrLen : trBs.length = 32)
    (hm : (region (outBase + BitVec.ofNat 64 outOff) 28 ⋆ region tmpWork 1408 ⋆
      Eq (trBs.At (outBase + BitVec.ofNat 64 trOff)) ⋆ R) m)
    (hk : let tk := deriveTrafficKeys .aes128GcmSha256 trBs
      ∀ m', (Eq ((tk.key ++ tk.iv).At (outBase + BitVec.ofNat 64 outOff)) ⋆
        region tmpWork 1408 ⋆ Eq (trBs.At (outBase + BitVec.ofNat 64 trOff)) ⋆ R) m' →
        wp Γ Q X (k 1#64) m') :
    wp Γ Q X (deriveKeyIvSlotK false outBase tmpWork 1#64 outOff trOff k) m := by
  unfold deriveKeyIvSlotK callDeriveKeyIvK callHashCopyK; t_wp_unfold
  rw [region_split (a := tmpWork) (n1 := 768) (n2 := 640) (by decide)] at hm
  let tk := deriveTrafficKeys .aes128GcmSha256 trBs
  have htkL : (tk.key ++ tk.iv).length = 28 := by
    have h := deriveTrafficKeys_lengths .aes128GcmSha256 trBs
    rw [List.length_append, h.1, h.2]; rfl
  let R1 := region (outBase + BitVec.ofNat 64 outOff) 28 ⋆ region (tmpWork + 768#64) 640 ⋆ R
  refine HmacHkdf.stepCall (fun (r, ()) m1 => r = 1#64 ∧
      (Eq ((tk.key ++ tk.iv).At tmpWork) ⋆
        region (tmpWork + 28#64) (tls13DeriveKeyIv256WorkBytes - 28) ⋆
        Eq (trBs.At (outBase + BitVec.ofNat 64 trOff)) ⋆ R1) m1)
    (hKv _ m _ X ⟨trBs, R1, htrLen, by dsimp only [R1, vals, Arg.val]; exact sep_ac hm,
      fun _ h => ⟨rfl, h⟩⟩) fun ⟨r, ⟨⟩⟩ m1 ⟨hr, hm1⟩ => ?_
  subst hr; dsimp only [R1] at hm1; t_wp_unfold
  let Rcp := region (tmpWork + 28#64) (tls13DeriveKeyIv256WorkBytes - 28) ⋆
    Eq (trBs.At (outBase + BitVec.ofNat 64 trOff)) ⋆ region (tmpWork + 768#64) 640 ⋆ R
  refine HmacHkdf.stepCopy_wp hCopy (n := 28) (R := Rcp) rfl (by rw [htkL]; exact Nat.le_refl _)
    (by rw [htkL]; decide) (by dsimp only [Rcp]; exact sep_ac hm1) fun m2 hm2 => ?_
  dsimp only [Rcp] at hm2; rw [List.take_of_length_le (by rw [htkL]; exact Nat.le_refl _)] at hm2
  t_wp_unfold; rw [show (1#64 : BitVec 64) &&& 1#64 = 1#64 from rfl]
  have hTmpRe : region tmpWork 1408 =
      (region tmpWork 28 ⋆ region (tmpWork + 28#64) 740 ⋆ region (tmpWork + 768#64) 640) := by
    rw [show (1408 : Nat) = 28 + (740 + 640) from rfl, region_split (by decide),
      region_split (by decide), HmacHkdf.bv_add_ofNat_add]; simp only [Nat.reduceAdd]; ac_rfl
  have hm2' : (region tmpWork 1408 ⋆ (Eq ((tk.key ++ tk.iv).At (outBase + BitVec.ofNat 64 outOff)) ⋆
      Eq (trBs.At (outBase + BitVec.ofNat 64 trOff)) ⋆ R)) m2 := by
    rw [hTmpRe]; exact sep_mono (sep_mono2 (sep_mono2 (bytes_to_reg htkL) (fun _ h => h))
      (fun _ h => h)) (sep_ac hm2)
  exact hk m2 (sep_ac hm2')
/-- Functional contract for `tls13_key_schedule_sha256`. -/
@[expose] public def tls13KeySched256EntrySpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (out_ws, ecdhe32, ch_sh32, ch_sf32, ()) m Q _ =>
    ∃ (ecdheBs chShBs chSfBs : List UInt8) (R : Mem 64 → Prop),
      ecdheBs.length = 32 ∧ chShBs.length = 32 ∧ chSfBs.length = 32 ∧
      (region out_ws tls13KeySched256WorkBytes ⋆
        Eq (ecdheBs.At ecdhe32) ⋆ Eq (chShBs.At ch_sh32) ⋆ Eq (chSfBs.At ch_sf32) ⋆ R) m ∧
      ∀ m', (Eq ((tls13KeySched256Out ecdheBs chShBs chSfBs).At out_ws) ⋆
        Eq ((List.replicate 16 0).At (out_ws + 496#64)) ⋆
        Eq ((List.replicate 1536 0).At (out_ws + 512#64)) ⋆
        Eq (ecdheBs.At ecdhe32) ⋆ Eq (chShBs.At ch_sh32) ⋆ Eq (chSfBs.At ch_sf32) ⋆ R) m' →
        Q (1#64, ()) m'
public theorem tls13KeySched256Entry_wp (Γ : Env)
    (hZero : ∀ xs m Q X, HmacHkdf.hmacMemzeroSpec xs m Q X →
      Γ "hmac_memzero" [i64, i64] [] xs m Q X)
    (hCopy : ∀ xs m Q X, HmacHkdf.hmacCopyBytesSpec xs m Q X →
      Γ "hmac_copy_bytes" [i64, i64, i64] [] xs m Q X)
    (hHash : ∀ xs m Q X, HmacHkdf.sha256HashSpec xs m Q X →
      Γ "sha256_hash" [i64, i64, i64, i64] [i64] xs m Q X)
    (hHmac : ∀ xs m Q X, hmacSha256AliasSpec xs m Q X →
      Γ "hmac_sha256" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hExt : ∀ xs m Q X, hkdfExtractAliasSpec xs m Q X →
      Γ "hkdf_extract_sha256" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hDer : ∀ xs m Q X, tls13DeriveSecret256Spec xs m Q X →
      Γ "tls13_derive_secret_sha256" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hKv : ∀ xs m Q X, tls13DeriveKeyIv256Spec xs m Q X →
      Γ "tls13_derive_key_iv_aes128" [i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, tls13KeySched256EntrySpec xs m Q X →
      Func.wp Γ tls13KeySched256EntryFn.body xs m Q X := by
  rintro ⟨(out_ws : BitVec 64), (ecdhe32 : BitVec 64), (ch_sh32 : BitVec 64),
    (ch_sf32 : BitVec 64), ⟨⟩⟩ m Q X
    ⟨ecdheBs, chShBs, chSfBs, R, hecdheL, hchShL, hchSfL, hm, hQ⟩
  obtain ⟨ks, hksDef⟩ :
      ∃ x, x = computeKeySchedule .aes128GcmSha256 none ecdheBs chShBs chSfBs := ⟨_, rfl⟩
  let z32 : List UInt8 := List.replicate 32 0
  have hksEqs : HmacHkdf.hkdfExtract z32 z32 = ks.earlySecret ∧
      deriveSecret .sha256 ks.earlySecret labelDerived Tls13Hash.sha256.emptyHash =
        ks.derivedEarly ∧ HmacHkdf.hkdfExtract ks.derivedEarly ecdheBs = ks.handshakeSecret ∧
      deriveSecret .sha256 ks.handshakeSecret labelClientHsTraffic chShBs = ks.clientHsTraffic ∧
      deriveSecret .sha256 ks.handshakeSecret labelServerHsTraffic chShBs = ks.serverHsTraffic ∧
      deriveTrafficKeys .aes128GcmSha256 ks.clientHsTraffic = ks.clientHsKeys ∧
      deriveTrafficKeys .aes128GcmSha256 ks.serverHsTraffic = ks.serverHsKeys ∧
      deriveSecret .sha256 ks.clientHsTraffic labelFinished [] = ks.clientFinishedKey ∧
      deriveSecret .sha256 ks.serverHsTraffic labelFinished [] = ks.serverFinishedKey ∧
      deriveSecret .sha256 ks.handshakeSecret labelDerived Tls13Hash.sha256.emptyHash =
        ks.derivedHs ∧ HmacHkdf.hkdfExtract ks.derivedHs z32 = ks.masterSecret ∧
      deriveSecret .sha256 ks.masterSecret labelClientAppTraffic chSfBs = ks.clientAppTraffic ∧
      deriveSecret .sha256 ks.masterSecret labelServerAppTraffic chSfBs = ks.serverAppTraffic ∧
      deriveTrafficKeys .aes128GcmSha256 ks.clientAppTraffic = ks.clientAppKeys ∧
      deriveTrafficKeys .aes128GcmSha256 ks.serverAppTraffic = ks.serverAppKeys := by
    subst hksDef; dsimp only [z32, computeKeySchedule, Tls13Cipher.hash, Tls13Hash.digestLen,
      Option.getD, Tls13Hash.hkdfExtract, deriveSecret]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases hksEqs with ⟨hks0, hks1, hks2, hks3, hks4, hks5, hks6, hks7, hks8, hks9, hks10,
    hks11, hks12, hks13, hks14⟩
  rcases hksDef ▸ computeKeySchedule_lengths .aes128GcmSha256 none ecdheBs chShBs chSfBs with
    ⟨hl0, hl1, hl2, hl3, hl4, hl5k, hl5i, hl6k, hl6i, hl7, hl8, hl9, hl10,
     hl11, hl12, hl13k, hl13i, hl14k, hl14i⟩
  dsimp only [Tls13Cipher.hash, Tls13Hash.digestLen, Tls13Cipher.keyLen, Tls13Cipher.ivLen]
    at hl0 hl1 hl2 hl3 hl4 hl5k hl5i hl6k hl6i hl7 hl8 hl9 hl10 hl11 hl12 hl13k hl13i hl14k hl14i
  obtain ⟨zero32, empty_h, lbl_str, tmp, hzDef, hehDef, hlsDef, htmpDef⟩ :
      ∃ a b c d, a = out_ws + 512#64 ∧ b = out_ws + 544#64 ∧ c = out_ws + 576#64 ∧
        d = out_ws + 640#64 := ⟨_, _, _, _, rfl, rfl, rfl, rfl⟩
  let Rext := region (out_ws + 496#64) 16 ⋆ Eq (ecdheBs.At ecdhe32) ⋆
    Eq (chShBs.At ch_sh32) ⋆ Eq (chSfBs.At ch_sf32) ⋆ R
  rw [show region out_ws tls13KeySched256WorkBytes =
      (region out_ws 496 ⋆ region (out_ws + 496#64) 16 ⋆ region zero32 1536) by
    rw [show tls13KeySched256WorkBytes = 496 + (16 + 1536) from rfl, region_split (by decide),
      region_split (by decide), hzDef]
    simp only [HmacHkdf.bv_add_ofNat_add, Nat.reduceAdd, sep_assoc],
    show region zero32 1536 =
      (region zero32 32 ⋆ region empty_h 32 ⋆ region lbl_str 64 ⋆ region tmp 1408) by
    rw [show (1536 : Nat) = 32 + (32 + (64 + 1408)) from rfl, region_split (by decide),
      region_split (by decide), region_split (by decide), hzDef, hehDef, hlsDef, htmpDef]
    simp only [HmacHkdf.bv_add_ofNat_add, Nat.reduceAdd, sep_assoc]] at hm
  have hmA : (region out_ws 496 ⋆ region zero32 32 ⋆ region empty_h 32 ⋆ region lbl_str 64 ⋆
      region tmp 1408 ⋆ Rext) m := by dsimp only [Rext]; exact sep_ac hm
  dsimp only [Func.wp, tls13KeySched256EntryFn]; t_wp_unfold
  rw [show out_ws + (512 : BitVec 64) = zero32 from hzDef.symm,
    show out_ws + (544 : BitVec 64) = empty_h from hehDef.symm,
    show out_ws + (576 : BitVec 64) = lbl_str from hlsDef.symm,
    show out_ws + (640 : BitVec 64) = tmp from htmpDef.symm]
  refine stepMemzeroArg_wp hZero (n := 32) rfl
    (R := region out_ws 496 ⋆ region empty_h 32 ⋆ region lbl_str 64 ⋆ region tmp 1408 ⋆ Rext)
    (sep_ac hmA) fun m0 hm0 => ?_
  have hspTmpH : region tmp 1408 =
      (region tmp HmacHkdf.sha256WorkBytes ⋆ region (tmp + 416#64) 992) :=
    region_split (a := tmp) (n1 := 416) (n2 := 992) (by decide)
  rw [hspTmpH] at hm0
  let Rh := region (tmp + 416#64) 992 ⋆ Eq (z32.At zero32) ⋆ region out_ws 496 ⋆
    region lbl_str 64 ⋆ Rext
  refine HmacHkdf.stepCall (fun (ok0, ()) m1 => ok0 = 1#64 ∧
      (Eq (Tls13Hash.sha256.emptyHash.At empty_h) ⋆ Eq (([] : List UInt8).At zero32) ⋆
        Eq ((List.replicate HmacHkdf.sha256WorkBytes 0).At tmp) ⋆ Rh) m1)
    (hHash _ m0 _ X (by dsimp only [HmacHkdf.sha256HashSpec, vals, Arg.val]
                        rw [ite_eq_left (by decide)]
                        refine ⟨[], Rh, rfl, ?_, fun _ h => ⟨rfl, h⟩⟩
                        rw [← eq_nil_At zero32]; dsimp only [Rh, z32]; exact sep_ac hm0))
    fun ⟨ok0, ⟨⟩⟩ m1 ⟨hok0, hm1⟩ => ?_
  subst hok0; dsimp only [Rh] at hm1; rw [← eq_nil_At zero32] at hm1
  have hm1M : (region tmp 1408 ⋆ (Eq (Tls13Hash.sha256.emptyHash.At empty_h) ⋆ Eq (z32.At zero32) ⋆
      region out_ws 496 ⋆ region lbl_str 64 ⋆ Rext)) m1 := by
    rw [hspTmpH]; exact sep_mono (sep_mono2 rep0_to_reg (fun _ h => h)) (sep_ac hm1)
  rw [show region out_ws 496 = region (out_ws + 0#64) 496 by simp,
    rpeel 0 32 32 464 rfl rfl (by decide)] at hm1M
  refine extractSlotK256_alias_wp hExt hCopy (outOff := 0) (bs := z32)
    (R := region (out_ws + 32#64) 464 ⋆ region lbl_str 64 ⋆
      Eq (Tls13Hash.sha256.emptyHash.At empty_h) ⋆ Rext)
    List.length_replicate (sep_ac hm1M) fun m2 hm2 => ?_
  rw [hks0, show out_ws + 0#64 = out_ws from BitVec.add_zero out_ws,
    rpeel 32 32 64 432 rfl rfl (by decide)] at hm2
  refine deriveSecretSlotK256_wp hDer hCopy (outOff := 32) (thashLen := 32)
    (R := region (out_ws + 64#64) 432 ⋆ Eq (z32.At zero32) ⋆ Rext)
    (by decide) hl0 (Tls13Hash.emptyHash_length .sha256) (by decide) (sep_ac hm2) fun m3 hm3 => ?_
  rw [hks1, rpeel 64 32 96 400 rfl rfl (by decide)] at hm3; t_wp_unfold
  rw [show out_ws + (32 : BitVec 64) = out_ws + 32#64 from rfl]
  let R_p1 := Eq ((ks.earlySecret ++ ks.derivedEarly).At out_ws) ⋆
    region (out_ws + 496#64) 16 ⋆ Eq (ecdheBs.At ecdhe32) ⋆ R
  refine extractSlotK256_wp hExt hCopy (outOff := 64) (sbs := ks.derivedEarly) (ibs := ecdheBs)
    (R := region (out_ws + 96#64) 400 ⋆ region lbl_str 64 ⋆ Eq (ks.earlySecret.At out_ws) ⋆
      Eq (Tls13Hash.sha256.emptyHash.At empty_h) ⋆ Eq (z32.At zero32) ⋆
      region (out_ws + 496#64) 16 ⋆ Eq (chShBs.At ch_sh32) ⋆ Eq (chSfBs.At ch_sf32) ⋆ R)
    hl1 hecdheL (by dsimp only [Rext] at hm3; exact sep_ac hm3) fun m4 hm4 => ?_
  rw [hks2] at hm4
  have hm4P : (Eq (ks.handshakeSecret.At (out_ws + 64#64)) ⋆ region (out_ws + 96#64) 400 ⋆
      region tmp 1408 ⋆ region lbl_str 64 ⋆ Eq (Tls13Hash.sha256.emptyHash.At empty_h) ⋆
      Eq (z32.At zero32) ⋆ Eq (chShBs.At ch_sh32) ⋆ Eq (chSfBs.At ch_sf32) ⋆ R_p1) m4 := by
    dsimp only [R_p1]; rw [← eq_append_off hl0 (by rw [hl0, hl1]; decide)]; exact sep_ac hm4
  rw [rpeel 96 32 128 368 rfl rfl (by decide)] at hm4P; t_wp_unfold
  rw [show out_ws + (64 : BitVec 64) = out_ws + 64#64 from rfl]
  let R_sh := Eq (Tls13Hash.sha256.emptyHash.At empty_h) ⋆ Eq (z32.At zero32) ⋆
    Eq (chSfBs.At ch_sf32) ⋆ R_p1
  refine deriveSecretSlotK256_wp hDer hCopy (outOff := 96) (thashLen := 32)
    (R := region (out_ws + 128#64) 368 ⋆ R_sh) (by decide) hl2 hchShL (by decide)
    (by dsimp only [R_sh]; exact sep_ac hm4P) fun m5 hm5 => ?_
  rw [hks3, rpeel 128 32 160 336 rfl rfl (by decide)] at hm5
  refine deriveSecretSlotK256_wp hDer hCopy (outOff := 128) (thashLen := 32)
    (R := region (out_ws + 160#64) 336 ⋆ Eq (ks.clientHsTraffic.At (out_ws + 96#64)) ⋆ R_sh)
    (by decide) hl2 hchShL (by decide) (sep_ac hm5) fun m6 hm6 => ?_
  rw [hks4, rpeel 160 28 188 308 rfl rfl (by decide)] at hm6
  let R_kv1 := region lbl_str 64 ⋆ Eq (ks.handshakeSecret.At (out_ws + 64#64)) ⋆
    Eq (chShBs.At ch_sh32) ⋆ R_sh
  refine deriveKeyIvSlotK256_wp hKv hCopy (outOff := 160) (trOff := 96)
    (R := region (out_ws + 188#64) 308 ⋆ Eq (ks.serverHsTraffic.At (out_ws + 128#64)) ⋆ R_kv1)
    hl3 (by dsimp only [R_kv1]; exact sep_ac hm6) fun m7 hm7 => ?_
  rw [hks5, rpeel 188 28 216 280 rfl rfl (by decide)] at hm7
  refine deriveKeyIvSlotK256_wp hKv hCopy (outOff := 188) (trOff := 128)
    (R := region (out_ws + 216#64) 280 ⋆ Eq (ks.clientHsTraffic.At (out_ws + 96#64)) ⋆
      Eq ((ks.clientHsKeys.key ++ ks.clientHsKeys.iv).At (out_ws + 160#64)) ⋆ R_kv1)
    hl4 (sep_ac hm7) fun m8 hm8 => ?_
  rw [hks6, rpeel 216 32 248 248 rfl rfl (by decide)] at hm8; t_wp_unfold
  rw [show out_ws + (96 : BitVec 64) = out_ws + 96#64 from rfl,
    show out_ws + (128 : BitVec 64) = out_ws + 128#64 from rfl]
  let R_khs := Eq ((ks.clientHsKeys.key ++ ks.clientHsKeys.iv).At (out_ws + 160#64)) ⋆
    Eq ((ks.serverHsKeys.key ++ ks.serverHsKeys.iv).At (out_ws + 188#64)) ⋆
    Eq (ks.handshakeSecret.At (out_ws + 64#64)) ⋆ Eq (chShBs.At ch_sh32) ⋆ R_sh
  refine deriveSecretSlotK256_wp hDer hCopy (outOff := 216) (thashLen := 0) (thBs := [])
    (R := region (out_ws + 248#64) 248 ⋆ Eq (ks.serverHsTraffic.At (out_ws + 128#64)) ⋆ R_khs)
    (by decide) hl3 rfl (by decide)
    (by dsimp only [R_khs, R_kv1] at hm8 ⊢; rw [← eq_nil_At zero32]; exact sep_ac hm8)
    fun m9 hm9 => ?_
  rw [hks7, ← eq_nil_At zero32, rpeel 248 32 280 216 rfl rfl (by decide)] at hm9
  refine deriveSecretSlotK256_wp hDer hCopy (outOff := 248) (thashLen := 0) (thBs := [])
    (R := region (out_ws + 280#64) 216 ⋆ Eq (ks.clientHsTraffic.At (out_ws + 96#64)) ⋆
      Eq (ks.clientFinishedKey.At (out_ws + 216#64)) ⋆ R_khs)
    (by decide) hl4 rfl (by decide) (by rw [← eq_nil_At zero32]; exact sep_ac hm9)
    fun m10 hm10 => ?_
  rw [hks8, ← eq_nil_At zero32, rpeel 280 32 312 184 rfl rfl (by decide)] at hm10
  let R_dhs := region (out_ws + 312#64) 184 ⋆ Eq (ks.clientHsTraffic.At (out_ws + 96#64)) ⋆
    Eq (ks.serverHsTraffic.At (out_ws + 128#64)) ⋆
    Eq ((ks.clientHsKeys.key ++ ks.clientHsKeys.iv).At (out_ws + 160#64)) ⋆
    Eq ((ks.serverHsKeys.key ++ ks.serverHsKeys.iv).At (out_ws + 188#64)) ⋆
    Eq (ks.clientFinishedKey.At (out_ws + 216#64)) ⋆
    Eq (ks.serverFinishedKey.At (out_ws + 248#64)) ⋆
    Eq (chShBs.At ch_sh32) ⋆ Eq (z32.At zero32) ⋆ Eq (chSfBs.At ch_sf32) ⋆ R_p1
  refine deriveSecretSlotK256_wp hDer hCopy (outOff := 280) (thashLen := 32) (R := R_dhs)
    (by decide) hl2 (Tls13Hash.emptyHash_length .sha256) (by decide)
    (by dsimp only [R_dhs, R_khs, R_sh] at hm10 ⊢; exact sep_ac hm10) fun m11 hm11 => ?_
  rw [hks9] at hm11; dsimp only [R_dhs] at hm11
  let pfx0_6 := ks.earlySecret ++ ks.derivedEarly ++ ks.handshakeSecret ++ ks.clientHsTraffic ++
    ks.serverHsTraffic ++ (ks.clientHsKeys.key ++ ks.clientHsKeys.iv) ++
    (ks.serverHsKeys.key ++ ks.serverHsKeys.iv)
  have hP0_6 : Eq (pfx0_6.At out_ws) = (Eq ((ks.earlySecret ++ ks.derivedEarly).At out_ws) ⋆
      Eq (ks.handshakeSecret.At (out_ws + 64#64)) ⋆ Eq (ks.clientHsTraffic.At (out_ws + 96#64)) ⋆
      Eq (ks.serverHsTraffic.At (out_ws + 128#64)) ⋆
      Eq ((ks.clientHsKeys.key ++ ks.clientHsKeys.iv).At (out_ws + 160#64)) ⋆
      Eq ((ks.serverHsKeys.key ++ ks.serverHsKeys.iv).At (out_ws + 188#64))) :=
    eq_append6_off (n0 := 64) (n4 := 28) (n5 := 28) (by rw [List.length_append, hl0, hl1])
      hl2 hl3 hl4 (by rw [List.length_append, hl5k, hl5i]) (by rw [List.length_append, hl6k, hl6i])
      (by decide)
  let R_p2 := Eq (pfx0_6.At out_ws) ⋆ Eq (ks.clientFinishedKey.At (out_ws + 216#64)) ⋆
    Eq (ks.serverFinishedKey.At (out_ws + 248#64)) ⋆ Eq (Tls13Hash.sha256.emptyHash.At empty_h) ⋆
    region (out_ws + 496#64) 16 ⋆ Eq (ecdheBs.At ecdhe32) ⋆ Eq (chShBs.At ch_sh32) ⋆ R
  have hm11P : (Eq (ks.derivedHs.At (out_ws + 280#64)) ⋆ region (out_ws + 312#64) 184 ⋆
      region tmp 1408 ⋆ region lbl_str 64 ⋆ Eq (z32.At zero32) ⋆ Eq (chSfBs.At ch_sf32) ⋆
      R_p2) m11 := by
    dsimp only [R_p2]; rw [hP0_6]; dsimp only [R_p1] at hm11; exact sep_ac hm11
  rw [rpeel 312 32 344 152 rfl rfl (by decide)] at hm11P; t_wp_unfold
  rw [show out_ws + (280 : BitVec 64) = out_ws + 280#64 from rfl]
  refine extractSlotK256_wp hExt hCopy (outOff := 312) (sbs := ks.derivedHs) (ibs := z32)
    (R := region (out_ws + 344#64) 152 ⋆ region lbl_str 64 ⋆ Eq (chSfBs.At ch_sf32) ⋆ R_p2)
    hl9 List.length_replicate (sep_ac hm11P) fun m12 hm12 => ?_
  rw [hks10, rpeel 344 32 376 120 rfl rfl (by decide)] at hm12; t_wp_unfold
  rw [show out_ws + (312 : BitVec 64) = out_ws + 312#64 from rfl]
  let R_sf := Eq (ks.derivedHs.At (out_ws + 280#64)) ⋆ Eq (z32.At zero32) ⋆ R_p2
  refine deriveSecretSlotK256_wp hDer hCopy (outOff := 344) (thashLen := 32)
    (R := region (out_ws + 376#64) 120 ⋆ R_sf) (by decide) hl10 hchSfL (by decide)
    (by dsimp only [R_sf]; exact sep_ac hm12) fun m13 hm13 => ?_
  rw [hks11, rpeel 376 32 408 88 rfl rfl (by decide)] at hm13
  refine deriveSecretSlotK256_wp hDer hCopy (outOff := 376) (thashLen := 32)
    (R := region (out_ws + 408#64) 88 ⋆ Eq (ks.clientAppTraffic.At (out_ws + 344#64)) ⋆ R_sf)
    (by decide) hl10 hchSfL (by decide) (sep_ac hm13) fun m14 hm14 => ?_
  rw [hks12, rpeel 408 28 436 60 rfl rfl (by decide)] at hm14
  let R_kv2 := region lbl_str 64 ⋆ Eq (ks.masterSecret.At (out_ws + 312#64)) ⋆
    Eq (chSfBs.At ch_sf32) ⋆ R_sf
  refine deriveKeyIvSlotK256_wp hKv hCopy (outOff := 408) (trOff := 344)
    (R := region (out_ws + 436#64) 60 ⋆ Eq (ks.serverAppTraffic.At (out_ws + 376#64)) ⋆ R_kv2)
    hl11 (by dsimp only [R_kv2]; exact sep_ac hm14) fun m15 hm15 => ?_
  rw [hks13, rpeel 436 28 464 32 rfl rfl (by decide)] at hm15
  refine deriveKeyIvSlotK256_wp hKv hCopy (outOff := 436) (trOff := 376)
    (R := region (out_ws + 464#64) 32 ⋆ Eq (ks.clientAppTraffic.At (out_ws + 344#64)) ⋆
      Eq ((ks.clientAppKeys.key ++ ks.clientAppKeys.iv).At (out_ws + 408#64)) ⋆ R_kv2)
    hl12 (sep_ac hm15) fun m16 hm16 => ?_
  rw [hks14] at hm16; dsimp only [R_kv2, R_sf] at hm16; t_wp_unfold
  let mid9_14 := ks.derivedHs ++ ks.masterSecret ++ ks.clientAppTraffic ++ ks.serverAppTraffic ++
    (ks.clientAppKeys.key ++ ks.clientAppKeys.iv) ++ (ks.serverAppKeys.key ++ ks.serverAppKeys.iv)
  have hM9_14 : Eq (mid9_14.At (out_ws + 280#64)) = (Eq (ks.derivedHs.At (out_ws + 280#64)) ⋆
      Eq (ks.masterSecret.At (out_ws + 312#64)) ⋆ Eq (ks.clientAppTraffic.At (out_ws + 344#64)) ⋆
      Eq (ks.serverAppTraffic.At (out_ws + 376#64)) ⋆
      Eq ((ks.clientAppKeys.key ++ ks.clientAppKeys.iv).At (out_ws + 408#64)) ⋆
      Eq ((ks.serverAppKeys.key ++ ks.serverAppKeys.iv).At (out_ws + 436#64))) := by
    have h := eq_append6_off (base := out_ws + 280#64)
      (e := ks.clientAppKeys.key ++ ks.clientAppKeys.iv)
      (f := ks.serverAppKeys.key ++ ks.serverAppKeys.iv) (n4 := 28) (n5 := 28) hl9 hl10 hl11 hl12
      (by rw [List.length_append, hl13k, hl13i]) (by rw [List.length_append, hl14k, hl14i])
      (by decide)
    simpa only [HmacHkdf.bv_add_ofNat_add, Nat.reduceAdd] using h
  have hm16M : (Eq (mid9_14.At (out_ws + 280#64)) ⋆ region (out_ws + 464#64) 32 ⋆
      region tmp 1408 ⋆ region lbl_str 64 ⋆ Eq (z32.At zero32) ⋆ Eq (chSfBs.At ch_sf32) ⋆
      R_p2) m16 := by rw [hM9_14]; exact sep_ac hm16
  rw [split_tmp1408_ext tmp] at hm16M
  let cvd := tls13FinishedVerifyData .sha256 ks.clientFinishedKey chSfBs
  have hcvdL : cvd.length = 32 := Tls13Hash.hmac_length .sha256 _ _
  let Rb18 := Eq (mid9_14.At (out_ws + 280#64)) ⋆ region (tmp + 608#64) 800 ⋆ region lbl_str 64 ⋆
    Eq (z32.At zero32) ⋆ Eq (pfx0_6.At out_ws) ⋆ Eq (ks.serverFinishedKey.At (out_ws + 248#64)) ⋆
    Eq (Tls13Hash.sha256.emptyHash.At empty_h) ⋆ Eq (ecdheBs.At ecdhe32) ⋆
    Eq (chShBs.At ch_sh32) ⋆ R
  let R18 := region (out_ws + 464#64) 32 ⋆ region (out_ws + 496#64) 16 ⋆ Rb18
  refine HmacHkdf.stepCall (fun (ok16, ()) m17 => ok16 = 1#64 ∧
      (Eq (cvd.At tmp) ⋆ Eq (ks.clientFinishedKey.At (out_ws + 216#64)) ⋆ Eq (chSfBs.At ch_sf32) ⋆
        Eq ((List.replicate HmacHkdf.hmacWorkBytes 0).At (tmp + 32#64)) ⋆ R18) m17)
    (hHmac _ m16 _ X (Or.inl (by
      dsimp only [HmacHkdf.hmacSha256Spec, vals, Arg.val]; rw [ite_eq_left (by decide)]
      exact ⟨ks.clientFinishedKey, chSfBs, R18, hl7.symm, hchSfL.symm,
        by dsimp only [R18, Rb18, R_p2] at hm16M ⊢
           rw [show out_ws + (216 : BitVec 64) = out_ws + 216#64 from rfl,
             show tmp + (32 : BitVec 64) = tmp + 32#64 from rfl]; exact sep_ac hm16M,
        fun _ h => ⟨rfl, h⟩⟩))) fun ⟨ok16, ⟨⟩⟩ m17 ⟨hok16, hm17⟩ => ?_
  subst hok16; dsimp only [R18] at hm17; t_wp_unfold
  let Rcp18 := Eq (ks.clientFinishedKey.At (out_ws + 216#64)) ⋆ Eq (chSfBs.At ch_sf32) ⋆
    Eq ((List.replicate HmacHkdf.hmacWorkBytes 0).At (tmp + 32#64)) ⋆
    region (out_ws + 496#64) 16 ⋆ Rb18
  refine stepCopyArg_wp hCopy (n := 32) (R := Rcp18) rfl (by rw [hcvdL]; exact Nat.le_refl _)
    (by rw [hcvdL]; decide)
    (by dsimp only [Rcp18]; rw [show out_ws + (464 : BitVec 64) = out_ws + 464#64 from rfl]
        exact sep_ac hm17) fun m18 hm18 => ?_
  dsimp only [Rcp18] at hm18
  rw [List.take_of_length_le (by rw [hcvdL]; exact Nat.le_refl _)] at hm18; t_wp_unfold
  let Rz16 := Eq (cvd.At (out_ws + 464#64)) ⋆ Eq (cvd.At tmp) ⋆
    Eq (ks.clientFinishedKey.At (out_ws + 216#64)) ⋆ Eq (chSfBs.At ch_sf32) ⋆
    Eq ((List.replicate HmacHkdf.hmacWorkBytes 0).At (tmp + 32#64)) ⋆ Rb18
  refine stepMemzeroArg_wp hZero (n := 16) (R := Rz16) rfl
    (by dsimp only [Rz16]; rw [show out_ws + (496 : BitVec 64) = out_ws + 496#64 from rfl]
        exact sep_ac hm18) fun m19 hm19 => ?_
  dsimp only [Rz16, Rb18] at hm19
  have hm19Scr : (region zero32 1536 ⋆ (Eq (pfx0_6.At out_ws) ⋆
      Eq (ks.clientFinishedKey.At (out_ws + 216#64)) ⋆
      Eq (ks.serverFinishedKey.At (out_ws + 248#64)) ⋆ Eq (mid9_14.At (out_ws + 280#64)) ⋆
      Eq (cvd.At (out_ws + 464#64)) ⋆ Eq ((List.replicate 16 0).At (out_ws + 496#64)) ⋆
      Eq (ecdheBs.At ecdhe32) ⋆ Eq (chShBs.At ch_sh32) ⋆ Eq (chSfBs.At ch_sf32) ⋆ R)) m19 := by
    rw [show region zero32 1536 = (region zero32 32 ⋆ region empty_h 32 ⋆ region lbl_str 64 ⋆
        region tmp 32 ⋆ region (tmp + 32#64) HmacHkdf.hmacWorkBytes ⋆ region (tmp + 608#64) 800) by
      rw [show (1536 : Nat) = 32 + (32 + (64 + (32 + (HmacHkdf.hmacWorkBytes + 800)))) from rfl,
        region_split (by decide), region_split (by decide), region_split (by decide),
        region_split (by decide), region_split (by decide), hzDef, hehDef, hlsDef, htmpDef]
      simp only [HmacHkdf.bv_add_ofNat_add, HmacHkdf.hmacWorkBytes, Nat.reduceAdd, sep_assoc]]
    dsimp only [z32] at hm19
    exact sep_mono (sep_mono2 (sep_mono2 (sep_mono2 (sep_mono2 (sep_mono2 rep0_to_reg
      (bytes_to_reg (Tls13Hash.emptyHash_length .sha256))) (fun _ h => h))
      (bytes_to_reg hcvdL)) rep0_to_reg) (fun _ h => h)) (sep_ac hm19)
  refine stepMemzeroArg_wp hZero (n := 1536) rfl hm19Scr fun m20 hm20 => ?_
  t_wp_unfold; rw [show (1#64 : BitVec 64) &&& 1#64 = 1#64 from rfl]; rw [hzDef] at hm20
  refine hQ m20 ?_
  rw [show Eq ((tls13KeySched256Out ecdheBs chShBs chSfBs).At out_ws) =
      (Eq (pfx0_6.At out_ws) ⋆ Eq (ks.clientFinishedKey.At (out_ws + 216#64)) ⋆
       Eq (ks.serverFinishedKey.At (out_ws + 248#64)) ⋆ Eq (mid9_14.At (out_ws + 280#64)) ⋆
       Eq (cvd.At (out_ws + 464#64))) by
    rw [show tls13KeySched256Out ecdheBs chShBs chSfBs =
          pfx0_6 ++ ks.clientFinishedKey ++ ks.serverFinishedKey ++ mid9_14 ++ cvd by
        dsimp only [tls13KeySched256Out, pfx0_6, mid9_14, cvd]
        rw [← hksDef]; simp only [List.append_assoc]]
    exact eq_append5_off (n0 := 216) (n1 := 32) (n2 := 32) (n3 := 184) (n4 := 32)
      (by simp [pfx0_6, hl0, hl1, hl2, hl3, hl4, hl5k, hl5i, hl6k, hl6i]) hl7 hl8
      (by simp [mid9_14, hl9, hl10, hl11, hl12, hl13k, hl13i, hl14k, hl14i]) hcvdL (by decide)]
  exact sep_ac hm20
/-- Complete functional contract environment for `tls13KeySched256Mod` (`23` functions). -/
@[expose] public def tls13KeySched256Env : Env := fun f as rs =>
  let fb := HmacHkdf.hmacHkdfEnv f
  if f == "hmac_sha256" then match as, rs with
    | [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        hmacSha256AliasSpec
    | a, r => fb a r
  else if f == "hkdf_extract_sha256" then match as, rs with
    | [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        hkdfExtractAliasSpec
    | a, r => fb a r
  else if f == "tls13_encode_hkdf_label" then match as, rs with
    | [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        tls13EncodeHkdfLabelSpec
    | a, r => fb a r
  else if f == "tls13_derive_secret_sha256" then match as, rs with
    | [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        tls13DeriveSecret256Spec
    | a, r => fb a r
  else if f == "tls13_derive_key_iv_aes128" then
    match as, rs with | [.bits 64, .bits 64], [.bits 64] => tls13DeriveKeyIv256Spec | a, r => fb a r
  else if f == "tls13_key_schedule_sha256" then match as, rs with
    | [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => tls13KeySched256EntrySpec
    | a, r => fb a r
  else fb as rs
private theorem hmacHkdfEnv_refines_ks256 :
    ∀ g as bs xs m P E, HmacHkdf.hmacHkdfEnv g as bs xs m P E →
      tls13KeySched256Env g as bs xs m P E := by
  intro g as bs xs m P E h; dsimp only [tls13KeySched256Env]
  cases h1 : (g == "hmac_sha256")
  case true =>
    rw [eq_of_beq h1] at h ⊢; simp only [↓reduceIte]; split <;> first | exact Or.inl h | exact h
  cases h2 : (g == "hkdf_extract_sha256")
  case true =>
    rw [eq_of_beq h2] at h ⊢; simp only [Bool.false_eq_true, ↓reduceIte]
    split <;> first | exact Or.inl h | exact h
  cases h3 : (g == "tls13_encode_hkdf_label"); case true => rw [eq_of_beq h3] at h; exact h.elim
  cases h4 : (g == "tls13_derive_secret_sha256"); case true => rw [eq_of_beq h4] at h; exact h.elim
  cases h5 : (g == "tls13_derive_key_iv_aes128"); case true => rw [eq_of_beq h5] at h; exact h.elim
  cases h6 : (g == "tls13_key_schedule_sha256"); case true => rw [eq_of_beq h6] at h; exact h.elim
  exact h
private theorem ks256_lift {g : Sym} {as bs : List Ty} {S : Spec as bs}
    (h : HmacHkdf.hmacHkdfEnv g as bs = S) :
    ∀ xs m P E, S xs m P E → tls13KeySched256Env g as bs xs m P E :=
  fun xs m P E hs => hmacHkdfEnv_refines_ks256 g as bs xs m P E (h.symm ▸ hs)
private theorem tls13KeySched256Mod_fn_wf : ∀ fn ∈ tls13KeySched256Mod.fns, fn.Wf := by
  intro fn h; rcases List.mem_append.mp h with hH | hT
  · exact HmacHkdf.hmacHkdfMod_fn_wf fn (List.mem_filter.mp hH).1
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl | rfl <;> first
      | exact tls13EncodeHkdfLabel_wf | exact tls13DeriveSecret256_wf
      | exact tls13DeriveKeyIv256_wf | exact tls13KeySched256Entry_wf
/-- Closed `ModuleOk` certificate for all 23 functions in `tls13KeySched256Mod` (`<= std3`). -/
public theorem tls13KeySched256Mod_ok : ModuleOk tls13KeySched256Env tls13KeySched256Mod :=
  Module.moduleOk_of_checkAcyclic tls13KeySched256Mod_acyclic tls13KeySched256Mod_fn_wf
    fun fn h xs m Q X hc => by
      rcases List.mem_append.mp h with hH | hT
      · have hmem : fn ∈ HmacHkdf.hmacHkdfMod.fns := (List.mem_filter.mp hH).1
        by_cases h1 : fn = HmacHkdf.hmacSha256Fn
        · subst h1; exact hmacSha256Alias_wp tls13KeySched256Env (ks256_lift rfl) (ks256_lift rfl)
            (ks256_lift rfl) (ks256_lift rfl) (ks256_lift rfl) (ks256_lift rfl) (ks256_lift rfl)
            (ks256_lift rfl) xs m Q X hc
        · by_cases h2 : fn = HmacHkdf.hkdfExtractFn
          · subst h2
            exact hkdfExtractAlias_wp tls13KeySched256Env (fun _ _ _ _ hs => hs) xs m Q X hc
          · refine moduleOk_fn_wp HmacHkdf.hmacHkdfMod_ok hmacHkdfEnv_refines_ks256 hmem ?_
              xs m Q X hc
            intro _ _ _ _ hsp; simp only [HmacHkdf.hmacHkdfMod, HmacHkdf.hmacHkdfFns, List.mem_cons,
              List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              first | exact absurd rfl h1 | exact absurd rfl h2 | exact hsp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
        rcases hT with rfl | rfl | rfl | rfl
        · exact tls13EncodeHkdfLabel_wp tls13KeySched256Env xs m Q X hc
        · exact tls13DeriveSecret256_wp _ (fun _ _ _ _ hs => hs) (ks256_lift rfl) (ks256_lift rfl)
            _ _ _ _ hc
        · exact tls13DeriveKeyIv256_wp _ (fun _ _ _ _ hs => hs) (ks256_lift rfl) (ks256_lift rfl)
            _ _ _ _ hc
        · exact tls13KeySched256Entry_wp _ (ks256_lift rfl) (ks256_lift rfl) (ks256_lift rfl)
            (fun _ _ _ _ hs => hs) (fun _ _ _ _ hs => hs) (fun _ _ _ _ hs => hs)
            (fun _ _ _ _ hs => hs) _ _ _ _ hc

/-! ## 4. Full `tls13RecordChaChaMod` WP & `ModuleOk` (`<= std3`) -/
private theorem split_keyIv44 {key_iv : BitVec 64} {keyIvBs : List UInt8}
    (hkivL : keyIvBs.length = 44) : Eq (keyIvBs.At key_iv) =
      (Eq ((keyIvBs.take 32).At key_iv) ⋆ Eq ((keyIvBs.drop 32).At (key_iv + 32#64))) := by
  conv => lhs; rw [← List.take_append_drop 32 keyIvBs]
  rw [eq_append_At key_iv (keyIvBs.take 32) (keyIvBs.drop 32)
    (by rw [List.length_take_of_le (by omega), List.length_drop, hkivL]; decide),
    List.length_take_of_le (by omega)]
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
private theorem stepMemzeroCC_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hZero : ∀ xs m Q X, ChaChaPoly.memzeroBytesSpec xs m Q X →
      Γ "memzero_bytes" [i64, i64] [] xs m Q X)
    {buf : BitVec 64} {lenArg : Arg Val i64} {bs : List UInt8} {n : Nat} {R : Mem 64 → Prop}
    {k : Tup Val [] → Expr Val Cont rs}
    (hfit : bs.length < 2 ^ 64) (hbl : bs.length = n) (hn : lenArg.val = BitVec.ofNat 64 n)
    (hm : (Eq (bs.At buf) ⋆ R) m)
    (hk : ∀ m', (Eq ((List.replicate n 0).At buf) ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "memzero_bytes" (as := [i64, i64]) (bs := []) (.var buf, lenArg, ()) k) m :=
  HmacHkdf.stepCall (fun () m' => (Eq ((List.replicate n 0).At buf) ⋆ R) m')
    (hZero _ m _ X ⟨bs, R, hfit, hbl ▸ hn, hm, fun _ h => by rwa [hbl] at h⟩) (fun () => hk)
/-- Valid input bounds for `tls13_record_seal_*`. -/
@[expose] public def tls13SealValid (content_len ctype_and_pad : BitVec 64) : Prop :=
  let ctype := ctype_and_pad.toNat % 256; let pad := ctype_and_pad.toNat / 256
  ctype ≠ 0 ∧ content_len.toNat ≤ 65535 ∧ pad ≤ 65535 ∧ content_len.toNat + 1 + pad + 16 ≤ 65535
public instance (a b : BitVec 64) : Decidable (tls13SealValid a b) := by
  unfold tls13SealValid; infer_instance
/-- Functional contract for `tls13_record_seal_chacha20`. -/
@[expose] public def tls13RecordSealChaCha20Spec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (out_ws, key_iv, seq_num, content, content_len, ctype_and_pad, ()) m Q _ =>
    if tls13SealValid content_len ctype_and_pad then
      let ctype8 : UInt8 := UInt8.ofNat (ctype_and_pad.toNat % 256)
      let pad : Nat := ctype_and_pad.toNat / 256
      let innerLen : Nat := content_len.toNat + 1 + pad; let encLen : Nat := innerLen + 16
      ∃ (keyIvBs contentBs : List UInt8) (R : Mem 64 → Prop),
        keyIvBs.length = 44 ∧ content_len.toNat = contentBs.length ∧
        (region out_ws (5 + encLen + innerLen + tls13RecordChaChaSealWorkBytes) ⋆
          Eq (keyIvBs.At key_iv) ⋆ Eq (contentBs.At content) ⋆ R) m ∧
        let keys : Tls13TrafficKeys := ⟨keyIvBs.take 32, keyIvBs.drop 32⟩
        let recBs := tls13RecordSeal .chacha20Poly1305Sha256 keys
          (UInt64.ofBitVec seq_num) contentBs ctype8 pad
        ∀ m', (Eq (recBs.At out_ws) ⋆
          Eq ((List.replicate (innerLen + tls13RecordChaChaSealWorkBytes) 0).At
            (out_ws + BitVec.ofNat 64 (5 + encLen))) ⋆
          Eq (keyIvBs.At key_iv) ⋆ Eq (contentBs.At content) ⋆ R) m' → Q (1#64, ()) m'
    else Q (0#64, ()) m
public theorem tls13RecordSealChaCha20_wp (Γ : Env)
    (hAad : ∀ xs m Q X, tls13BuildRecordAadSpec xs m Q X →
      Γ "tls13_build_record_aad" [i64, i64] [] xs m Q X)
    (hNonce : ∀ xs m Q X, tls13MakeNonceSpec xs m Q X →
      Γ "tls13_make_nonce" [i64, i64, i64] [] xs m Q X)
    (hZero : ∀ xs m Q X, ChaChaPoly.memzeroBytesSpec xs m Q X →
      Γ "memzero_bytes" [i64, i64] [] xs m Q X)
    (hSeal : ∀ xs m Q X, ChaChaPoly.aeadSealEnvSpec xs m Q X →
      Γ "aead_chacha20_poly1305_seal" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, tls13RecordSealChaCha20Spec xs m Q X →
      Func.wp Γ tls13RecordSealChaCha20Fn.body xs m Q X := by
  rintro ⟨(out_ws : BitVec 64), (key_iv : BitVec 64), (seq_num : BitVec 64),
    (content : BitVec 64), (content_len : BitVec 64), (ctype_and_pad : BitVec 64), ⟨⟩⟩
    m Q X hspec
  dsimp only [Func.wp, tls13RecordSealChaCha20Fn, tls13RecordSealBody, callRecordMemzeroK,
    callRecordAeadSealK]; t_wp_unfold; dsimp only [tls13RecordSealChaCha20Spec] at hspec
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
          obtain ⟨out5, aux, inner_pt, w88, hout5, hauxDef, hiptDef, hw88⟩ :
              ∃ a b c d, a = out_ws + 5#64 ∧ b = a + BitVec.ofNat 64 encLen + 72#64 ∧
                c = b + 44#64 ∧ d = innerLen + 88 := ⟨_, _, _, _, rfl, rfl, rfl, rfl⟩
          have hclBv : content_len = BitVec.ofNat 64 contentBs.length :=
            BitVec.eq_of_toNat_eq (by rw [hclen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
          have hKeySplit := split_keyIv44 (key_iv := key_iv) hkivL
          rw [show region out_ws (5 + encLen + innerLen + tls13RecordChaChaSealWorkBytes) =
              (region out_ws 5 ⋆ region out5 w88 ⋆ region aux 32 ⋆ region (aux + 32#64) 12 ⋆
                region inner_pt contentBs.length ⋆ region (inner_pt + content_len) 1 ⋆
                region (inner_pt + content_len + 1#64) pad) by
            rw [show 5 + encLen + innerLen + tls13RecordChaChaSealWorkBytes =
                5 + (w88 + (32 + (12 + (contentBs.length + (1 + pad))))) by
                  rw [hw88]; dsimp [encLen, innerLen, tls13RecordChaChaSealWorkBytes]; omega,
              region_split (by omega), region_split (by omega), region_split (by omega),
              region_split (by omega), region_split (by omega), region_split (by omega),
              show out_ws + 5#64 + BitVec.ofNat 64 w88 = aux by
                rw [hauxDef, hout5, hw88]; dsimp only [encLen]
                rw [show innerLen + 88 = innerLen + 16 + 72 by omega, ← bv_add_ofNat,
                  ← BitVec.add_assoc],
              HmacHkdf.bv_add_ofNat_add aux 32 12, show (32 + 12 : Nat) = 44 from rfl,
              ← hiptDef, ← hout5, ← hclBv]; simp only [sep_assoc], hKeySplit] at hm
          let aad := tls13RecordAad encLen
          let Rpad := region (inner_pt + content_len) 1 ⋆ region (inner_pt + content_len + 1#64) pad
          let Ra := region out5 w88 ⋆ region aux 32 ⋆ region (aux + 32#64) 12 ⋆
            region inner_pt contentBs.length ⋆ Rpad ⋆ Eq ((keyIvBs.take 32).At key_iv) ⋆
            Eq ((keyIvBs.drop 32).At (key_iv + 32#64)) ⋆ Eq (contentBs.At content) ⋆ R
          refine stepAad_wp hAad (n := encLen) (R := Ra)
            (by dsimp only [Arg.val]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
            (by dsimp only [Ra, Rpad]; exact sep_ac hm) fun m1 hm1 => ?_
          dsimp only [Ra] at hm1; t_wp_unfold
          rw [show out_ws + (5 : BitVec 64) = out5 from hout5.symm,
            show out5 + BitVec.ofNat 64 encLen + 72#64 = aux from hauxDef.symm]
          let Rk := Eq (aad.At out_ws) ⋆ region out5 w88 ⋆ region (aux + 32#64) 12 ⋆
            region inner_pt contentBs.length ⋆ Rpad ⋆
            Eq ((keyIvBs.drop 32).At (key_iv + 32#64)) ⋆ Eq (contentBs.At content) ⋆ R
          refine copyAeadKeyK_true_wp (keyBs := keyIvBs.take 32) (R := Rk)
            (List.length_take_of_le (by omega)) (by dsimp only [Rk]; exact sep_ac hm1)
            fun m2 hm2 => ?_
          dsimp only [Rk] at hm2; t_wp_unfold
          let nonce := tls13RecordNonce (keyIvBs.drop 32) (UInt64.ofBitVec seq_num)
          have hnonceL : nonce.length = 12 := tls13RecordNonce_length _ _ (by simp [hkivL])
          let Rn := Eq ((keyIvBs.take 32).At aux) ⋆ Eq ((keyIvBs.take 32).At key_iv) ⋆
            Eq (aad.At out_ws) ⋆ region out5 w88 ⋆ region inner_pt contentBs.length ⋆ Rpad ⋆
            Eq (contentBs.At content) ⋆ R
          refine stepNonce_wp hNonce (ivBs := keyIvBs.drop 32) (R := Rn) (by simp [hkivL])
            (by dsimp only [Rn]; exact sep_ac hm2) fun m3 hm3 => ?_
          dsimp only [Rn] at hm3; t_wp_unfold; rw [← hiptDef]
          let Rcp := Eq (nonce.At (aux + 32#64)) ⋆ Eq ((keyIvBs.drop 32).At (key_iv + 32#64)) ⋆
            Eq ((keyIvBs.take 32).At aux) ⋆ Eq ((keyIvBs.take 32).At key_iv) ⋆
            Eq (aad.At out_ws) ⋆ region out5 w88 ⋆ Rpad ⋆ R
          refine copyBytesInlineK_wp (sbs := contentBs) (R := Rcp) (by omega) (by omega)
            (by rw [hclen]; dsimp only [Rcp]; exact sep_ac hm3) fun m4 hm4 => ?_
          dsimp only [Rcp, Rpad] at hm4
          rw [hclen, List.take_of_length_le (Nat.le_refl _)] at hm4; t_wp_unfold
          rw [show (ctype_and_pad &&& (255 : BitVec 64)).setWidth 8 = ctype8.toBitVec by
            rw [bv64_setWidth8_eq, hctNat, Nat.mod_mod]]
          let Rp := Eq (contentBs.At inner_pt) ⋆ Eq (nonce.At (aux + 32#64)) ⋆
            Eq ((keyIvBs.drop 32).At (key_iv + 32#64)) ⋆ Eq ((keyIvBs.take 32).At aux) ⋆
            Eq ((keyIvBs.take 32).At key_iv) ⋆ Eq (aad.At out_ws) ⋆ region out5 w88 ⋆
            Eq (contentBs.At content) ⋆ R
          obtain ⟨hokCt, hm5⟩ := HmacHkdf.store_region1_u8 ctype8 (by
            dsimp only [Rp]; exact sep_ac hm4 : (region (inner_pt + content_len) 1 ⋆
              (region (inner_pt + content_len + 1#64) pad ⋆ Rp)) m4)
          refine ⟨hokCt, ?_⟩; let Rz0 := Eq ([ctype8].At (inner_pt + content_len)) ⋆ Rp
          obtain ⟨oldPad, holdPadL, hm5P⟩ := region_sep_elim (by
            dsimp only [Rz0]; exact sep_ac hm5 :
            (region (inner_pt + content_len + 1#64) pad ⋆ Rz0) _)
          refine stepMemzeroCC_wp hZero (n := pad) (R := Rz0) (by omega) holdPadL
            (BitVec.eq_of_toNat_eq (by
              dsimp only [Arg.val]; rw [hpadNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]))
            hm5P fun m6 hm6 => ?_
          dsimp only [Rz0, Rp] at hm6; t_wp_unfold; let knBs := keyIvBs.take 32 ++ nonce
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
          have hm6S : (region out5 w88 ⋆ (Eq (knBs.At aux) ⋆ Eq (inner.At inner_pt) ⋆
              Eq (aad.At out_ws) ⋆ Eq (keyIvBs.At key_iv) ⋆ Eq (contentBs.At content) ⋆ R)) m6 := by
            rw [← hEqKn, ← hEqInner, hKeySplit]; exact sep_ac hm6
          obtain ⟨ws0, hws0L, hm6W⟩ := region_sep_elim hm6S
          let ctTag := ChaChaPoly.aeadSealCombined (keyIvBs.take 32) nonce aad inner
          have hknTk : knBs.take 32 = keyIvBs.take 32 := by simp [knBs, hk32L]
          have hknDp : knBs.drop 32 = nonce := by simp [knBs, hk32L]
          let Rs := Eq (keyIvBs.At key_iv) ⋆ Eq (contentBs.At content) ⋆ R
          refine HmacHkdf.stepCall (fun (ok, ()) m7 => ok = 1#64 ∧
              (Eq ((ctTag ++ List.replicate 72 0).At out5) ⋆ Eq (knBs.At aux) ⋆ Eq (aad.At out_ws) ⋆
                Eq (inner.At inner_pt) ⋆ Rs) m7)
            (hSeal _ m6 _ X (Or.inr ⟨ws0, knBs, aad, inner, Rs,
              by rw [hws0L, hw88, hinnerL], hknL, by rw [tls13RecordAad_length]; decide,
              by rw [hinnerL]; dsimp [ChaChaPoly.aeadMaxPtLen, innerLen]; omega,
              by rw [hinnerL]; omega, by dsimp only [Arg.val]; rw [tls13RecordAad_length]; rfl,
              by dsimp only [Arg.val]; rw [hinnerL],
              by dsimp only [Rs, Arg.val]; exact sep_ac hm6W,
              fun _ h => ⟨rfl, by rwa [hknTk, hknDp] at h⟩⟩))
            fun ⟨ok, ⟨⟩⟩ m7 ⟨hok1, hm7⟩ => ?_
          subst hok1; t_wp_unfold
          let Rz1 := Eq ((ctTag ++ List.replicate 72 0).At out5) ⋆ Eq (aad.At out_ws) ⋆ Rs
          refine stepMemzeroCC_wp hZero (bs := knBs ++ inner) (n := 44 + innerLen) (R := Rz1)
            (by rw [List.length_append, hknL, hinnerL]; omega)
            (by rw [List.length_append, hknL, hinnerL])
            (by dsimp only [Arg.val]; rw [Nat.add_comm]
                exact HmacHkdf.add_u64_nat innerLen 44#64 (by omega) rfl)
            (by dsimp only [Rz1]; rw [← eq_append_off hknL (by rw [hknL, hinnerL]; omega),
                  ← hiptDef]; exact sep_ac hm7) fun m8 hm8 => ?_
          dsimp only [Rz1, Rs] at hm8; t_wp_unfold
          have hctTagL : ctTag.length = encLen := by
            rw [ChaChaPoly.aeadSealCombined_length, hinnerL]
          rw [eq_append_At out5 ctTag (List.replicate 72 0) (by rw [hctTagL]; simp; omega),
            hctTagL] at hm8
          refine hQ m8 ?_
          rw [show tls13RecordSeal .chacha20Poly1305Sha256 ⟨keyIvBs.take 32, keyIvBs.drop 32⟩
                (UInt64.ofBitVec seq_num) contentBs ctype8 pad = aad ++ ctTag by
              dsimp only [tls13RecordSeal, tls13AeadSeal, aad, ctTag, encLen, inner, nonce]
              rw [hinnerL],
            ← eq_append_off (tls13RecordAad_length encLen)
              (by rw [tls13RecordAad_length, hctTagL]; omega), ← hout5,
            show Eq ((List.replicate (innerLen + tls13RecordChaChaSealWorkBytes) 0).At
                (out_ws + BitVec.ofNat 64 (5 + encLen))) =
                (Eq ((List.replicate 72 0).At (out5 + BitVec.ofNat 64 encLen)) ⋆
                  Eq ((List.replicate (44 + innerLen) 0).At aux)) by
              rw [show innerLen + tls13RecordChaChaSealWorkBytes = 72 + (44 + innerLen) by
                  dsimp [tls13RecordChaChaSealWorkBytes]; omega,
                HmacHkdf.rep_add_u8 72 (44 + innerLen) 0,
                eq_append_At (out_ws + BitVec.ofNat 64 (5 + encLen)) _ _ (by simp; omega),
                List.length_replicate, hauxDef,
                show out_ws + BitVec.ofNat 64 (5 + encLen) = out5 + BitVec.ofNat 64 encLen by
                  rw [hout5, HmacHkdf.bv_add_ofNat_add]]]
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
private theorem bv8_or_eq_zero_iff (a b : BitVec 8) : (a ||| b) = 0#8 ↔ a = 0#8 ∧ b = 0#8 :=
  ⟨fun h => ⟨BitVec.eq_of_getLsbD_eq fun i _ => by
      have hi := congrArg (·.getLsbD i) h; simp at hi ⊢; exact hi.1,
    BitVec.eq_of_getLsbD_eq fun i _ => by
      have hi := congrArg (·.getLsbD i) h; simp at hi ⊢; exact hi.2⟩,
   fun ⟨ha, hb⟩ => by subst ha hb; rfl⟩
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
/-- Functional contract for `tls13_record_open_chacha20`. -/
@[expose] public def tls13RecordOpenChaCha20Spec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (out_ws, key_iv, seq_num, rec, rec_len, ()) m Q _ =>
    if 21 ≤ rec_len.toNat ∧ rec_len.toNat < 65541 then
      let innerLen := rec_len.toNat - 21
      ∃ (keyIvBs recBs : List UInt8) (R : Mem 64 → Prop),
        keyIvBs.length = 44 ∧ rec_len.toNat = recBs.length ∧
        (region out_ws (16 + innerLen + tls13RecordChaChaOpenWorkBytes) ⋆
          Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At rec) ⋆ R) m ∧
        let keys : Tls13TrafficKeys := ⟨keyIvBs.take 32, keyIvBs.drop 32⟩
        match tls13RecordOpen .chacha20Poly1305Sha256 keys (UInt64.ofBitVec seq_num) recBs with
        | some (content, ct) =>
          ∀ m',
            let outBs := tls13UnpadMetaBytes content.length ct ++
              tls13PackInnerPlaintext content ct (innerLen - 1 - content.length)
            (Eq (outBs.At out_ws) ⋆
              Eq ((List.replicate tls13RecordChaChaOpenWorkBytes 0).At
                (out_ws + BitVec.ofNat 64 (16 + innerLen))) ⋆
              Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At rec) ⋆ R) m' → Q (1#64, ()) m'
        | none =>
          if recBs.take 5 = tls13RecordAad (recBs.length - 5) then
            ∀ m', (Eq ((List.replicate (16 + innerLen) 0).At out_ws) ⋆
              Eq ((List.replicate tls13RecordChaChaOpenWorkBytes 0).At
                (out_ws + BitVec.ofNat 64 (16 + innerLen))) ⋆
              Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At rec) ⋆ R) m' → Q (0#64, ()) m'
          else
            ∀ m', (region out_ws (16 + innerLen + tls13RecordChaChaOpenWorkBytes) ⋆
              Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At rec) ⋆ R) m' → Q (0#64, ()) m'
    else Q (0#64, ()) m
public theorem tls13RecordOpenChaCha20_wp (Γ : Env)
    (hAad : ∀ xs m Q X, tls13BuildRecordAadSpec xs m Q X →
      Γ "tls13_build_record_aad" [i64, i64] [] xs m Q X)
    (hNonce : ∀ xs m Q X, tls13MakeNonceSpec xs m Q X →
      Γ "tls13_make_nonce" [i64, i64, i64] [] xs m Q X)
    (hOpen : ∀ xs m Q X, ChaChaPoly.aeadOpenEnvSpec xs m Q X →
      Γ "aead_chacha20_poly1305_open" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hUnpad : ∀ xs m Q X, tls13UnpadInnerCtSpec xs m Q X →
      Γ "tls13_unpad_inner_ct" [i64, i64, i64] [i64] xs m Q X)
    (hMask : ∀ xs m Q X, ChaChaPoly.ctMaskBytesSpec xs m Q X →
      Γ "ct_mask_bytes" [i64, i64, .bool] [] xs m Q X)
    (hZero : ∀ xs m Q X, ChaChaPoly.memzeroBytesSpec xs m Q X →
      Γ "memzero_bytes" [i64, i64] [] xs m Q X) :
    ∀ xs m Q X, tls13RecordOpenChaCha20Spec xs m Q X →
      Func.wp Γ tls13RecordOpenChaCha20Fn.body xs m Q X := by
  rintro ⟨(out_ws : BitVec 64), (key_iv : BitVec 64), (seq_num : BitVec 64),
    (rec : BitVec 64), (rec_len : BitVec 64), ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, tls13RecordOpenChaCha20Fn, tls13RecordOpenBody, callRecordAeadOpenK,
    callRecordCtMaskK, callRecordMemzeroK]; t_wp_unfold
  dsimp only [tls13RecordOpenChaCha20Spec] at hspec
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
      obtain ⟨out_pt, aux, w88, hoptDef, hauxDef, hw88⟩ :
          ∃ a b c, a = out_ws + 16#64 ∧ b = a + BitVec.ofNat 64 innerLen + 88#64 ∧
            c = innerLen + 88 := ⟨_, _, _, rfl, rfl, rfl⟩
      have hspOut : region out_ws (16 + innerLen + tls13RecordChaChaOpenWorkBytes) =
          (region out_ws 16 ⋆ region out_pt w88 ⋆ region aux 5 ⋆
            region (aux + 5#64) 3 ⋆ region (aux + 8#64) 32 ⋆ region (aux + 40#64) 12) := by
        rw [show 16 + innerLen + tls13RecordChaChaOpenWorkBytes = 16 + (w88 + (5 + (3 + (32 + 12))))
              by rw [hw88]; dsimp [tls13RecordChaChaOpenWorkBytes]; omega,
          region_split (by omega), region_split (by omega), region_split (by omega),
          region_split (by omega), region_split (by omega),
          show out_ws + 16#64 + BitVec.ofNat 64 w88 = aux by
            rw [hauxDef, hoptDef, hw88, ← bv_add_ofNat, ← BitVec.add_assoc], ← hoptDef]
        simp only [HmacHkdf.bv_add_ofNat_add, Nat.reduceAdd, sep_assoc]
      rw [show out_ws + (16 : BitVec 64) = out_pt from hoptDef.symm,
        show out_pt + BitVec.ofNat 64 innerLen + 88#64 = aux from hauxDef.symm]
      have hmS := hm; rw [hspOut] at hmS; let aad := tls13RecordAad encLen
      have haadL : aad.length = 5 := tls13RecordAad_length encLen
      let Raux := region (aux + 5#64) 3 ⋆ region (aux + 8#64) 32 ⋆ region (aux + 40#64) 12
      let Ra := region out_ws 16 ⋆ region out_pt w88 ⋆ Raux ⋆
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
        region out_pt w88 ⋆ Raux ⋆ Eq (keyIvBs.At key_iv) ⋆ R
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
        have hKeySplit := split_keyIv44 (key_iv := key_iv) hkivL; rw [hKeySplit] at hm1
        let Rk := Eq (aad.At aux) ⋆ region out_ws 16 ⋆ region out_pt w88 ⋆ region (aux + 5#64) 3 ⋆
          region (aux + 40#64) 12 ⋆ Eq ((keyIvBs.drop 32).At (key_iv + 32#64)) ⋆
          Eq ((recBs.take 5).At rec) ⋆ Eq ((recBs.drop 5).At (rec + 5#64)) ⋆ R
        rw [show aux + (8 : BitVec 64) = aux + 8#64 from rfl]
        refine copyAeadKeyK_true_wp (keyBs := keyIvBs.take 32) (R := Rk) hk32L
          (by dsimp only [Rk, Raux] at hm1 ⊢; exact sep_ac hm1) fun m2 hm2 => ?_
        dsimp only [Rk] at hm2; t_wp_unfold
        let nonce := tls13RecordNonce (keyIvBs.drop 32) (UInt64.ofBitVec seq_num)
        have hnonceL : nonce.length = 12 := tls13RecordNonce_length _ _ (by simp [hkivL])
        rw [show aux + 8#64 + 32#64 = aux + 40#64 by rw [BitVec.add_assoc]; rfl]
        let Rn := Eq ((keyIvBs.take 32).At (aux + 8#64)) ⋆ Eq ((keyIvBs.take 32).At key_iv) ⋆
          Eq (aad.At aux) ⋆ region out_ws 16 ⋆ region out_pt w88 ⋆ region (aux + 5#64) 3 ⋆
          Eq ((recBs.take 5).At rec) ⋆ Eq ((recBs.drop 5).At (rec + 5#64)) ⋆ R
        refine stepNonce_wp hNonce (ivBs := keyIvBs.drop 32) (R := Rn) (by simp [hkivL])
          (by dsimp only [Rn]; exact sep_ac hm2) fun m3 hm3 => ?_
        dsimp only [Rn] at hm3; t_wp_unfold; let knBs := keyIvBs.take 32 ++ nonce
        have hknL : knBs.length = 44 := by simp [knBs, hk32L, hnonceL]
        have hEqKn : (Eq ((keyIvBs.take 32).At (aux + 8#64)) ⋆ Eq (nonce.At (aux + 40#64))) =
            Eq (knBs.At (aux + 8#64)) := by
          rw [show aux + 40#64 = aux + 8#64 + 32#64 by rw [BitVec.add_assoc]; rfl]
          exact eq_append_off hk32L (by rw [hk32L, hnonceL]; decide)
        let Ro := Eq (aad.At aux) ⋆ region out_ws 16 ⋆ region (aux + 5#64) 3 ⋆
          Eq (keyIvBs.At key_iv) ⋆ R
        have hm3S : (region out_pt w88 ⋆ (Eq (knBs.At (aux + 8#64)) ⋆
            Eq ((recBs.take 5).At rec) ⋆ Eq ((recBs.drop 5).At (rec + 5#64)) ⋆ Ro)) m3 := by
          dsimp only [Ro]; rw [← hEqKn, hKeySplit]; exact sep_ac hm3
        obtain ⟨ws0, hws0L, hm3W⟩ := region_sep_elim hm3S; rw [hw88] at hws0L
        let ctTag := recBs.drop 5
        have hctTagL : ctTag.length = innerLen + 16 := by simp [ctTag, innerLen]; omega
        have hknTk : knBs.take 32 = keyIvBs.take 32 := by simp [knBs, hk32L]
        have hknDp : knBs.drop 32 = nonce := by simp [knBs, hk32L]
        let aRes := ChaChaPoly.aeadOpenCT (keyIvBs.take 32) nonce aad
          (ctTag.take innerLen) (ctTag.drop innerLen)
        have haSpec := ChaChaPoly.aeadOpenCT_spec (keyIvBs.take 32) nonce aad
          (ctTag.take innerLen) (ctTag.drop innerLen)
        have hptOutL : aRes.2.length = innerLen := by
          have := haSpec.1; rwa [List.length_take_of_le (by omega)] at this
        refine HmacHkdf.stepCall (fun (rcA, ()) m4 => rcA = (if aRes.1 then 1#64 else 0#64) ∧
            (Eq ((aRes.2 ++ List.replicate 88 0).At out_pt) ⋆ Eq (knBs.At (aux + 8#64)) ⋆
              Eq ((recBs.take 5).At rec) ⋆ Eq (ctTag.At (rec + 5#64)) ⋆ Ro) m4)
          (hOpen _ m3 _ X (Or.inr ⟨ws0, knBs, recBs.take 5, ctTag, innerLen, Ro,
            hctTagL, hws0L, hknL, by rw [hRec5]; decide,
            by dsimp [ChaChaPoly.aeadMaxPtLen, innerLen]; omega, by omega,
            by dsimp only [Arg.val]; rw [hRec5]; rfl,
            by dsimp only [Arg.val]; rw [hctTagL, show innerLen + 16 = encLen by omega],
            by dsimp only [Arg.val]; exact sep_ac hm3W, fun _ h => by
              dsimp only [Arg.val] at h ⊢; rw [hknTk, hknDp, hhdr] at h ⊢; exact ⟨rfl, h⟩⟩))
          fun ⟨rcA, ⟨⟩⟩ m4 ⟨hrcA, hm4⟩ => ?_
        subst hrcA; dsimp only [Ro] at hm4
        rw [eq_append_At out_pt aRes.2 (List.replicate 88 0) (by rw [hptOutL]; simp; omega),
          hptOutL] at hm4
        let uSt := tls13UnpadRevLoop aRes.2 aRes.2.length (false, 0, 0)
        let Ru := Eq ((List.replicate 88 0).At (out_pt + BitVec.ofNat 64 innerLen)) ⋆
          Eq (knBs.At (aux + 8#64)) ⋆ Eq ((recBs.take 5).At rec) ⋆ Eq (ctTag.At (rec + 5#64)) ⋆
          Eq (aad.At aux) ⋆ region (aux + 5#64) 3 ⋆ Eq (keyIvBs.At key_iv) ⋆ R
        refine HmacHkdf.stepCall (fun (rcU, ()) m5 => rcU = (if uSt.1 then 1#64 else 0#64) ∧
            (Eq (aRes.2.At out_pt) ⋆ Eq ((tls13UnpadMetaBytes uSt.2.1 uSt.2.2).At out_ws) ⋆ Ru) m5)
          (hUnpad _ m4 _ X ⟨aRes.2, Ru, by
              dsimp only [Arg.val]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hptOutL],
            by dsimp only [Ru, Arg.val]; exact sep_ac hm4, fun _ h => ⟨rfl, h⟩⟩)
          fun ⟨rcU, ⟨⟩⟩ m5 ⟨hrcU, hm5⟩ => ?_
        subst hrcU; dsimp only [Ru] at hm5; t_wp_unfold
        rw [show ((if aRes.1 then (1#64 : BitVec 64) else 0#64) &&&
            (if uSt.1 then 1#64 else 0#64)) = if aRes.1 && uSt.1 then 1#64 else 0#64 by
              cases aRes.1 <;> cases uSt.1 <;> decide,
          show (((if aRes.1 && uSt.1 then (1#64 : BitVec 64) else 0#64) : BitVec 64) ==
            (1 : BitVec 64)) = (aRes.1 && uSt.1) by cases aRes.1 && uSt.1 <;> decide]
        let outComb := tls13UnpadMetaBytes uSt.2.1 uSt.2.2 ++ aRes.2
        let maskedOut := if aRes.1 && uSt.1 then outComb else List.replicate (16 + innerLen) 0
        have houtCombL : outComb.length = 16 + innerLen := by
          simp [outComb, tls13UnpadMetaBytes_length, hptOutL]
        have hOutMerge : (Eq ((tls13UnpadMetaBytes uSt.2.1 uSt.2.2).At out_ws) ⋆
            Eq (aRes.2.At out_pt)) = Eq (outComb.At out_ws) := by
          rw [hoptDef]; exact eq_append_off (tls13UnpadMetaBytes_length _ _)
            (by rw [tls13UnpadMetaBytes_length, hptOutL]; omega)
        let Rm := Eq ((List.replicate 88 0).At (out_pt + BitVec.ofNat 64 innerLen)) ⋆
          Eq (knBs.At (aux + 8#64)) ⋆ Eq (aad.At aux) ⋆ region (aux + 5#64) 3 ⋆
          Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At rec) ⋆ R
        refine HmacHkdf.stepCall (fun () m6 => (Eq (maskedOut.At out_ws) ⋆ Rm) m6)
          (hMask _ m5 _ X ⟨outComb, Rm, by omega, by
              rw [houtCombL, BitVec.add_comm, Nat.add_comm 16 innerLen]
              exact HmacHkdf.add_u64_nat innerLen (c := 16) 16 (by omega),
            by dsimp only [Rm, Arg.val]; rw [← hOutMerge, hRecSplit]
               dsimp only [ctTag] at hm5; exact sep_ac hm5,
            fun _ h => by dsimp only [maskedOut]; rwa [houtCombL] at h⟩) fun () m6 hm6 => ?_
        dsimp only [Rm] at hm6; t_wp_unfold
        let Rz := Eq (maskedOut.At out_ws) ⋆
          Eq ((List.replicate 88 0).At (out_pt + BitVec.ofNat 64 innerLen)) ⋆
          Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At rec) ⋆ R
        obtain ⟨pad3, hpad3L, hm6P⟩ := region_sep_elim (by
          dsimp only [Rz]; exact sep_ac hm6 :
          (region (aux + 5#64) 3 ⋆ (Eq (aad.At aux) ⋆ Eq (knBs.At (aux + 8#64)) ⋆ Rz)) m6)
        let aux52 := aad ++ pad3 ++ knBs
        refine stepMemzeroCC_wp hZero (bs := aux52) (n := 52) (R := Rz)
          (by simp [aux52, haadL, hpad3L, hknL]) (by simp [aux52, haadL, hpad3L, hknL]) rfl
          (by rw [show Eq (aux52.At aux) =
                (Eq (aad.At aux) ⋆ Eq (pad3.At (aux + 5#64)) ⋆ Eq (knBs.At (aux + 8#64))) by
                dsimp only [aux52]
                rw [eq_append_At aux (aad ++ pad3) knBs (by simp [haadL, hpad3L, hknL]),
                  eq_append_At aux aad pad3 (by simp [haadL, hpad3L]), haadL, List.length_append,
                  haadL, hpad3L]]; exact sep_ac hm6P) fun m7 hm7 => ?_
        dsimp only [Rz] at hm7; t_wp_unfold
        have hm7' : (Eq (maskedOut.At out_ws) ⋆
            Eq ((List.replicate tls13RecordChaChaOpenWorkBytes 0).At
              (out_ws + BitVec.ofNat 64 (16 + innerLen))) ⋆
            Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At rec) ⋆ R) m7 := by
          rw [show Eq ((List.replicate tls13RecordChaChaOpenWorkBytes 0).At
                (out_ws + BitVec.ofNat 64 (16 + innerLen))) =
              (Eq ((List.replicate 88 0).At (out_pt + BitVec.ofNat 64 innerLen)) ⋆
                Eq ((List.replicate 52 0).At aux)) by
            rw [show tls13RecordChaChaOpenWorkBytes = 88 + 52 from rfl, HmacHkdf.rep_add_u8 88 52 0,
              eq_append_At (out_ws + BitVec.ofNat 64 (16 + innerLen)) _ _ (by decide),
              List.length_replicate, hauxDef,
              show out_ws + BitVec.ofNat 64 (16 + innerLen) = out_pt + BitVec.ofNat 64 innerLen by
                rw [hoptDef, HmacHkdf.bv_add_ofNat_add]]]; exact sep_ac hm7
        rw [show tls13RecordOpen .chacha20Poly1305Sha256 ⟨keyIvBs.take 32, keyIvBs.drop 32⟩
              (UInt64.ofBitVec seq_num) recBs =
            match ChaChaPoly.aead_chacha20_poly1305_open (keyIvBs.take 32) nonce aad
                (ctTag.take innerLen) (ctTag.drop innerLen) with
            | some inner => tls13UnpadInnerPlaintext inner | none => none by
          dsimp only [tls13RecordOpen, tls13AeadOpen]
          rw [ite_eq_right hopenBnd, hencRec, hhdr, beq_self_eq_true, ite_eq_left rfl,
            ite_eq_right (by change ¬ ctTag.length < 16; omega),
            show (recBs.drop 5).length - 16 = innerLen by
              change ctTag.length - 16 = innerLen; omega]
          rfl] at hQ
        cases ha : aRes.1 with
        | false =>
          rw [(haSpec.2.2 ha).1] at hQ; dsimp only at hQ; rw [hencRec, ite_eq_left hhdr] at hQ
          simpa [ha, maskedOut] using hQ m7 (by simpa [ha, maskedOut] using hm7')
        | true =>
          rw [haSpec.2.1 ha] at hQ; dsimp only at hQ
          have huBridge := tls13UnpadInnerCt_spec_unpad aRes.2; dsimp only at huBridge
          cases hu : uSt.1 with
          | false =>
            rw [show tls13UnpadInnerPlaintext aRes.2 = none by rw [← huBridge.1]; simp [uSt, hu]]
              at hQ; dsimp only at hQ; rw [hencRec, ite_eq_left hhdr] at hQ
            simpa [ha, hu, maskedOut] using hQ m7 (by simpa [ha, hu, maskedOut] using hm7')
          | true =>
            have husome : tls13UnpadInnerPlaintext aRes.2 =
                some (aRes.2.take uSt.2.1, uSt.2.2) := by rw [← huBridge.1]; simp [uSt, hu]
            have htkL : (aRes.2.take uSt.2.1).length = uSt.2.1 :=
              List.length_take_of_le (Nat.le_of_lt (huBridge.2.1 hu))
            have hpack := (tls13UnpadInnerPlaintext_eq_some_pack _ _ _ husome).2
            rw [hptOutL] at hpack; rw [husome] at hQ; dsimp only at hQ
            have houtEq : outComb = tls13UnpadMetaBytes (aRes.2.take uSt.2.1).length uSt.2.2 ++
                tls13PackInnerPlaintext (aRes.2.take uSt.2.1) uSt.2.2
                  (innerLen - 1 - (aRes.2.take uSt.2.1).length) := by
              dsimp only [outComb]; rw [← hpack, htkL]
            simpa [ha, hu, maskedOut] using hQ m7 (by simpa [ha, hu, maskedOut, houtEq] using hm7')
      · have hneHdr : recBs.take 5 ≠ aad := fun he => hNe (hhdrIff.mpr he)
        refine stepMemzeroCC_wp hZero (bs := aad) (n := 5) (R := Ra)
          (by rw [haadL]; decide) haadL rfl
          (by dsimp only [Ra]; rw [← hRecSplit] at hm1; exact sep_ac hm1) fun m2 hm2 => ?_
        dsimp only [Ra, Raux] at hm2; t_wp_unfold
        rw [show tls13RecordOpen .chacha20Poly1305Sha256 ⟨keyIvBs.take 32, keyIvBs.drop 32⟩
              (UInt64.ofBitVec seq_num) recBs = none by
          dsimp only [tls13RecordOpen]; rw [ite_eq_right hopenBnd, hencRec]
          simp only [aad, show (recBs.take 5 == aad) = false from
            Bool.eq_false_iff.mpr fun h => hneHdr (eq_of_beq h), Bool.false_eq_true, ↓reduceIte]]
          at hQ; dsimp only at hQ; rw [hencRec, ite_eq_right hneHdr] at hQ
        have hm2' : (region out_ws (16 + innerLen + tls13RecordChaChaOpenWorkBytes) ⋆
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
/-- Complete functional contract environment for `tls13RecordChaChaMod` (`21` functions). -/
@[expose] public def tls13RecordChaChaEnv : Env := fun f as rs =>
  let fb := ChaChaPoly.chaChaPolyEnv f
  if f == "tls13_make_nonce" then
    match as, rs with | [.bits 64, .bits 64, .bits 64], [] => tls13MakeNonceSpec | a, r => fb a r
  else if f == "tls13_build_record_aad" then
    match as, rs with | [.bits 64, .bits 64], [] => tls13BuildRecordAadSpec | a, r => fb a r
  else if f == "tls13_unpad_inner_ct" then match as, rs with
    | [.bits 64, .bits 64, .bits 64], [.bits 64] => tls13UnpadInnerCtSpec | a, r => fb a r
  else if f == "tls13_record_seal_chacha20" then match as, rs with
    | [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      tls13RecordSealChaCha20Spec | a, r => fb a r
  else if f == "tls13_record_open_chacha20" then match as, rs with
    | [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      tls13RecordOpenChaCha20Spec | a, r => fb a r
  else fb as rs
private theorem chaChaPolyEnv_refines_recordChaCha :
    ∀ g as bs xs m P E, ChaChaPoly.chaChaPolyEnv g as bs xs m P E →
      tls13RecordChaChaEnv g as bs xs m P E := by
  intro g as bs xs m P E h; dsimp only [tls13RecordChaChaEnv]
  cases h1 : (g == "tls13_make_nonce"); case true => rw [eq_of_beq h1] at h; exact h.elim
  cases h2 : (g == "tls13_build_record_aad"); case true => rw [eq_of_beq h2] at h; exact h.elim
  cases h3 : (g == "tls13_unpad_inner_ct"); case true => rw [eq_of_beq h3] at h; exact h.elim
  cases h4 : (g == "tls13_record_seal_chacha20"); case true => rw [eq_of_beq h4] at h; exact h.elim
  cases h5 : (g == "tls13_record_open_chacha20"); case true => rw [eq_of_beq h5] at h; exact h.elim
  exact h
private theorem tls13RecordChaChaMod_fn_wf : ∀ fn ∈ tls13RecordChaChaMod.fns, fn.Wf := by
  intro fn h; rcases List.mem_append.mp h with hC | hT
  · exact moduleOk_fn_wf ChaChaPoly.chaChaPolyMod_ok hC
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl <;> first
      | exact tls13MakeNonce_wf | exact tls13BuildRecordAad_wf | exact tls13UnpadInnerCt_wf
      | exact tls13RecordSealChaCha20_wf | exact tls13RecordOpenChaCha20_wf
private theorem envEntry_self {as rs : List Ty} (S : Spec as rs) :
    ChaChaPoly.envEntry as rs S as rs = S := dite_eq_left ⟨rfl, rfl⟩
private theorem chacha_env_lift {f : Sym} {as rs : List Ty} {S : Spec as rs}
    (hEq : ChaChaPoly.chaChaPolyEnv f as rs = S) :
    ∀ xs m Q X, S xs m Q X → tls13RecordChaChaEnv f as rs xs m Q X :=
  fun xs m Q X h => chaChaPolyEnv_refines_recordChaCha f as rs xs m Q X (hEq.symm ▸ h)
/-- Closed `ModuleOk` certificate for all 21 functions in `tls13RecordChaChaMod` (`<= std3`). -/
public theorem tls13RecordChaChaMod_ok : ModuleOk tls13RecordChaChaEnv tls13RecordChaChaMod :=
  Module.moduleOk_of_checkAcyclic tls13RecordChaChaMod_acyclic tls13RecordChaChaMod_fn_wf
    fun fn h xs m Q X hc => by
      rcases List.mem_append.mp h with hC | hT
      · refine moduleOk_fn_wp ChaChaPoly.chaChaPolyMod_ok chaChaPolyEnv_refines_recordChaCha hC ?_
          xs m Q X hc
        intro _ _ _ _ hsp
        simp only [ChaChaPoly.chaChaPolyFns, List.mem_cons, List.not_mem_nil, or_false] at hC
        rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hsp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
        rcases hT with rfl | rfl | rfl | rfl | rfl
        · exact tls13MakeNonce_wp tls13RecordChaChaEnv xs m Q X hc
        · exact tls13BuildRecordAad_wp tls13RecordChaChaEnv xs m Q X hc
        · exact tls13UnpadInnerCt_wp tls13RecordChaChaEnv xs m Q X hc
        · exact tls13RecordSealChaCha20_wp _ (fun _ _ _ _ hs => hs) (fun _ _ _ _ hs => hs)
            (chacha_env_lift (envEntry_self _)) (chacha_env_lift (envEntry_self _)) xs m Q X hc
        · exact tls13RecordOpenChaCha20_wp _ (fun _ _ _ _ hs => hs) (fun _ _ _ _ hs => hs)
            (chacha_env_lift (envEntry_self _)) (fun _ _ _ _ hs => hs)
            (chacha_env_lift (envEntry_self _)) (chacha_env_lift (envEntry_self _)) xs m Q X hc
end LeanQbe.T.Examples.Crypto.Tls13
