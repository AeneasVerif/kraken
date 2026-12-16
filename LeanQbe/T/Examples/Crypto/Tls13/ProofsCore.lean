/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Examples.Crypto.Tls13.Program
public import LeanQbe.T.Examples.Crypto.HmacHkdf.Cert
public import LeanQbe.T.Examples.Crypto.ChaChaPoly.Proofs
public import LeanQbe.T.Examples.Crypto.CtKit
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.WfLemmas
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.WPGenConjLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.BytesWord
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
/-! # Core TLS 1.3 IR Well-Formedness, Helper WP/CT, `KeySched256`, & `RecordChaCha` -/
set_option autoImplicit false
set_option backward.match.sparseCases false
namespace LeanQbe.T.Examples.Crypto.Tls13
open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.SemExt
open LeanQbe.T.Examples.Crypto LeanQbe.T.Examples.Crypto.CtKit
open scoped LeanQbe.T.FC
/-! ## 1. `Fn.Wf`, Acyclicity, & Static DOIT Safety -/
public theorem tls13EncodeHkdfLabel_wf : Fn.Wf tls13EncodeHkdfLabelFn := by t_wf_reify
private theorem tls13DeriveSecret256_wf : Fn.Wf tls13DeriveSecret256Fn := by t_wf_reify
private theorem tls13DeriveKeyIv256_wf : Fn.Wf tls13DeriveKeyIv256Fn := by t_wf_reify
private theorem tls13KeySched256Entry_wf : Fn.Wf tls13KeySched256EntryFn := by t_wf_reify
public theorem tls13DeriveSecret384_wf : Fn.Wf tls13DeriveSecret384Fn := by t_wf_reify
public theorem tls13DeriveKeyIv384_wf : Fn.Wf tls13DeriveKeyIv384Fn := by t_wf_reify
public theorem tls13KeySched384Entry_wf : Fn.Wf tls13KeySched384EntryFn := by t_wf_reify
public theorem tls13MakeNonce_wf : Fn.Wf tls13MakeNonceFn := by t_wf_reify
public theorem tls13BuildRecordAad_wf : Fn.Wf tls13BuildRecordAadFn := by t_wf_reify
public theorem tls13UnpadInnerCt_wf : Fn.Wf tls13UnpadInnerCtFn := by t_wf_reify
public theorem tls13RecordSealAes128_wf : Fn.Wf tls13RecordSealAes128Fn := by t_wf_reify
public theorem tls13RecordOpenAes128_wf : Fn.Wf tls13RecordOpenAes128Fn := by t_wf_reify
private theorem tls13RecordSealChaCha20_wf : Fn.Wf tls13RecordSealChaCha20Fn := by t_wf_reify
private theorem tls13RecordOpenChaCha20_wf : Fn.Wf tls13RecordOpenChaCha20Fn := by t_wf_reify
public theorem tls13KeySched256Mod_acyclic : tls13KeySched256Mod.checkAcyclic = true :=
  by t_kernel_rfl
public theorem tls13KeySched384Mod_acyclic : tls13KeySched384Mod.checkAcyclic = true :=
  by t_kernel_rfl
public theorem tls13RecordAesMod_acyclic : tls13RecordAesMod.checkAcyclic = true := by t_kernel_rfl
public theorem tls13RecordChaChaMod_acyclic : tls13RecordChaChaMod.checkAcyclic = true :=
  by t_kernel_rfl
public theorem tls13KeySched256Mod_doitSafe : tls13KeySched256Mod.fns.all fnIsDoitSafe = true :=
  by t_kernel_rfl
public theorem tls13KeySched384Mod_doitSafe : tls13KeySched384Mod.fns.all fnIsDoitSafe = true :=
  by t_kernel_rfl
public theorem tls13RecordAesMod_doitSafe : tls13RecordAesMod.fns.all fnIsDoitSafe = true :=
  by t_kernel_rfl
public theorem tls13RecordChaChaMod_doitSafe :
    tls13RecordChaChaMod.fns.all fnIsDoitSafe = true := by t_kernel_rfl
/-! ## 2. Shared Helper Arithmetic, Memory, WP, & Constant-Time Proofs -/
public theorem moduleOk_fn_wf {Γ : Env} {M : Module} (hM : ModuleOk Γ M) {fn : Fn}
    (hmem : fn ∈ M.fns) : fn.Wf :=
  let ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hmem; (hM.fnsOk pre fn post hsplit).1
public theorem moduleOk_fn_wp {Γ₀ Γ₁ : Env} {M : Module} (hM : ModuleOk Γ₀ M)
    (hΓ : ∀ g as bs xs m P E, Γ₀ g as bs xs m P E → Γ₁ g as bs xs m P E) {fn : Fn}
    (hmem : fn ∈ M.fns)
    (hEq : ∀ xs m Q X, Γ₁ fn.name fn.as fn.rs xs m Q X → Γ₀ fn.name fn.as fn.rs xs m Q X) :
    ∀ xs m Q X, Γ₁ fn.name fn.as fn.rs xs m Q X → Func.wp Γ₁ fn.body xs m Q X :=
  let ⟨pre, post, hs⟩ := List.mem_iff_append.mp hmem
  fun xs m Q X h => wp_env_mono hΓ _ m ((hM.fnsOk pre fn post hs).2.2 xs m Q X (hEq xs m Q X h))
public theorem bytes_to_reg {a : BitVec 64} {bs : List UInt8} {n : Nat} (hn : bs.length = n) :
    ∀ f, Eq (bs.At a) f → region a n f := fun _ hf => ⟨bs, hn, hf.symm⟩
public theorem rep0_to_reg {a : BitVec 64} {n : Nat} :
    ∀ f, Eq ((List.replicate n (0 : UInt8)).At a) f → region a n f :=
  bytes_to_reg List.length_replicate
public theorem eq_append_off {base : BitVec 64} {off : Nat} {a b : List UInt8}
    (ha : a.length = off) (hfit : a.length + b.length ≤ 2 ^ 64) :
    (Eq (a.At base) ⋆ Eq (b.At (base + BitVec.ofNat 64 off))) = Eq ((a ++ b).At base) := by
  rw [eq_append_At base a b hfit, ha]
private abbrev HasSpec (Γ : Env) (f : Sym) {as bs : List Ty} (S : Spec as bs) : Prop :=
  ∀ xs m Q X, S xs m Q X → Γ f as bs xs m Q X
private theorem add_ofNat0 (a : BitVec 64) : a + BitVec.ofNat 64 0 = a := BitVec.add_zero a
private theorem and11 : (1#64 : BitVec 64) &&& 1#64 = 1#64 := rfl
private theorem le64 {a b : Nat} (h1 : a ≤ b) (h2 : b ≤ 200000) : a ≤ 2 ^ 64 :=
  Nat.le_trans (Nat.le_trans h1 h2) (by decide)
private theorem lt64 {a b : Nat} (h1 : a ≤ b) (h2 : b ≤ 200000) : a < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) (by decide)
private theorem uleT {a b : BitVec 64} (h : a.toNat ≤ b.toNat) : a.ule b = true := by
  simpa [BitVec.ule] using decide_eq_true h
private theorem uleF {a b : BitVec 64} (h : ¬ a.toNat ≤ b.toNat) : a.ule b = false := by
  simpa [BitVec.ule] using decide_eq_false h
private theorem bv64_ofNat_toNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
private theorem wp_jnz_t {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Bool} {t e : Expr Val Cont rs} (hc : c = true) (ht : wp Γ Q X t m) :
    wp Γ Q X (.jnz (.var c) t e) m := ⟨fun _ => ht, fun h => Bool.noConfusion (hc.symm.trans h)⟩
private theorem wp_jnz_f {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Bool} {t e : Expr Val Cont rs} (hc : c = false) (he : wp Γ Q X e m) :
    wp Γ Q X (.jnz (.var c) t e) m := ⟨fun h => Bool.noConfusion (hc.symm.trans h), fun _ => he⟩
private theorem wp_step_copy {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {t : Ty} (a : Arg Val t) (k : Tup Val [t] → Expr Val Cont rs)
    (hk : wp Γ Q X (k (a.val, ())) m) :
    wp Γ Q X (.let_ (.mk (.copy t) (a, ())) k) m := by
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp_copy, vals]; exact hk
private theorem wp_step_add {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a b : Arg Val i64) (k : Tup Val [i64] → Expr Val Cont rs)
    (hk : wp Γ Q X (k (a.val + b.val, ())) m) :
    wp Γ Q X (.let_ (.mk (.add i64) (a, b, ())) k) m := by
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, lift2]; exact hk
private theorem wp_ule_jnz {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64} (a b : BitVec 64)
    {t : Expr Val Cont [i64]} (ht : a.toNat ≤ b.toNat → wp Γ Q X t m)
    (hf : ¬ a.toNat ≤ b.toNat → Q (0#64, ()) m) :
    wp Γ Q X (.let_ (.mk (.cmp .ule i64 .bool rfl) (.var a, .imm b, ())) fun r =>
      .jnz (.var r.1) t (.ret (.imm 0, ()))) m := by
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, CmpOp.evalBits, vals, Arg.val, liftCmp]
  by_cases h : a.toNat ≤ b.toNat
  · exact wp_jnz_t (uleT h) (ht h)
  · exact wp_jnz_f (uleF h) (by rw [wp_ret]; exact hf h)
private theorem eq_append6_off {base : BitVec 64} {a b c d e f : List UInt8}
    {n0 n1 n2 n3 n4 n5 : Nat} (h0 : a.length = n0) (h1 : b.length = n1) (h2 : c.length = n2)
    (h3 : d.length = n3) (h4 : e.length = n4) (h5 : f.length = n5)
    (hfit : n0 + n1 + n2 + n3 + n4 + n5 ≤ 2 ^ 64) :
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
  have hf4 := Nat.le_trans (Nat.le_add_right _ n5) hfit
  have hf3 := Nat.le_trans (Nat.le_add_right _ n4) hf4
  have hf2 := Nat.le_trans (Nat.le_add_right _ n3) hf3
  rw [← eq_append_off l4 (by rw [l4, h5]; exact hfit),
    ← eq_append_off l3 (by rw [l3, h4]; exact hf4), ← eq_append_off l2 (by rw [l2, h3]; exact hf3),
    ← eq_append_off l1 (by rw [l1, h2]; exact hf2),
    ← eq_append_off h0 (by rw [h0, h1]; exact Nat.le_trans (Nat.le_add_right _ n2) hf2)]
public theorem eq_append5_off {base : BitVec 64} {a b c d e : List UInt8} {n0 n1 n2 n3 n4 : Nat}
    (h0 : a.length = n0) (h1 : b.length = n1) (h2 : c.length = n2) (h3 : d.length = n3)
    (h4 : e.length = n4) (hfit : n0 + n1 + n2 + n3 + n4 ≤ 2 ^ 64) :
    Eq ((a ++ b ++ c ++ d ++ e).At base) =
      (Eq (a.At base) ⋆ Eq (b.At (base + BitVec.ofNat 64 n0)) ⋆
       Eq (c.At (base + BitVec.ofNat 64 (n0 + n1))) ⋆
       Eq (d.At (base + BitVec.ofNat 64 (n0 + n1 + n2))) ⋆
       Eq (e.At (base + BitVec.ofNat 64 (n0 + n1 + n2 + n3)))) := by
  simpa only [List.append_nil, ← eq_nil_At, sep_emp] using
    eq_append6_off h0 h1 h2 h3 h4 (f := []) (n5 := 0) rfl (by rw [Nat.add_zero]; exact hfit)
public theorem rpeel {base : BitVec 64} (off sz nextOff nextRem : Nat) {rem : Nat}
    (h1 : off + sz = nextOff) (h2 : sz + nextRem = rem) (h3 : rem ≤ 2 ^ 64) :
    region (base + BitVec.ofNat 64 off) rem =
      (region (base + BitVec.ofNat 64 off) sz ⋆
        region (base + BitVec.ofNat 64 nextOff) nextRem) := by
  subst h1 h2
  have h := region_split (a := base + BitVec.ofNat 64 off) (n1 := sz) (n2 := nextRem) h3
  rwa [HmacHkdf.bv_add_ofNat_add] at h
public theorem stepRegionMemzero_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (fn : Sym) {S : Spec [i64, i64] []}
    (hSpec : ∀ b l R m0 P E, (region b l.toNat ⋆ R) m0 →
      (∀ m', (Eq ((List.replicate l.toNat 0).At b) ⋆ R) m' → P () m') → S (b, l, ()) m0 P E)
    (hZero : ∀ xs m0 P E, S xs m0 P E → Γ fn [i64, i64] [] xs m0 P E)
    {buf : BitVec 64} {lenArg : Arg Val i64} {n : Nat} {R : Mem 64 → Prop}
    {k : Tup Val [] → Expr Val Cont rs} (hn : lenArg.val.toNat = n) (hm : (region buf n ⋆ R) m)
    (hk : ∀ m', (Eq ((List.replicate n 0).At buf) ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call fn (as := [i64, i64]) (bs := []) (.var buf, lenArg, ()) k) m :=
  HmacHkdf.stepCall (fun () m' => (Eq ((List.replicate n 0).At buf) ⋆ R) m')
    (hZero _ m _ X (hSpec buf lenArg.val R m _ X (hn.symm ▸ hm) fun _ h => hn ▸ h)) (fun () => hk)
public theorem stepCopyBytesArg_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (fn : Sym) {S : Spec [i64, i64, i64] []}
    (hSpec : ∀ (d s l : BitVec 64) (sbs : List UInt8) R m0 P E, l.toNat ≤ sbs.length →
      sbs.length ≤ 2 ^ 64 → (region d l.toNat ⋆ Eq (sbs.At s) ⋆ R) m0 →
      (∀ m', (Eq ((sbs.take l.toNat).At d) ⋆ Eq (sbs.At s) ⋆ R) m' → P () m') →
      S (d, s, l, ()) m0 P E)
    (hCopy : ∀ xs m0 P E, S xs m0 P E → Γ fn [i64, i64, i64] [] xs m0 P E)
    {dst src : BitVec 64} {lenArg : Arg Val i64} {n : Nat} {sbs : List UInt8} {R : Mem 64 → Prop}
    {k : Tup Val [] → Expr Val Cont rs} (hn : lenArg.val.toNat = n) (hle : n ≤ sbs.length)
    (hfit : sbs.length ≤ 2 ^ 64) (hm : (region dst n ⋆ Eq (sbs.At src) ⋆ R) m)
    (hk : ∀ m', (Eq ((sbs.take n).At dst) ⋆ Eq (sbs.At src) ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call fn (as := [i64, i64, i64]) (bs := []) (.var dst, .var src, lenArg, ()) k) m :=
  HmacHkdf.stepCall (fun () m' => (Eq ((sbs.take n).At dst) ⋆ Eq (sbs.At src) ⋆ R) m')
    (hCopy _ m _ X (hSpec dst src lenArg.val sbs R m _ X (hn.symm ▸ hle) hfit (hn.symm ▸ hm)
      fun _ h => hn ▸ h)) (fun () => hk)
public theorem stepBytesMemzero_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (fn : Sym) {S : Spec [i64, i64] []}
    (hSpec : ∀ (b l : BitVec 64) (bs : List UInt8) R m0 P E, bs.length < 2 ^ 64 →
      l = BitVec.ofNat 64 bs.length → (Eq (bs.At b) ⋆ R) m0 →
      (∀ m', (Eq ((List.replicate bs.length 0).At b) ⋆ R) m' → P () m') → S (b, l, ()) m0 P E)
    (hZero : ∀ xs m0 P E, S xs m0 P E → Γ fn [i64, i64] [] xs m0 P E)
    {buf : BitVec 64} {lenArg : Arg Val i64} {bs : List UInt8} {n : Nat} {R : Mem 64 → Prop}
    {k : Tup Val [] → Expr Val Cont rs} (hfit : bs.length < 2 ^ 64) (hbl : bs.length = n)
    (hn : lenArg.val = BitVec.ofNat 64 n) (hm : (Eq (bs.At buf) ⋆ R) m)
    (hk : ∀ m', (Eq ((List.replicate n 0).At buf) ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call fn (as := [i64, i64]) (bs := []) (.var buf, lenArg, ()) k) m :=
  HmacHkdf.stepCall (fun () m' => (Eq ((List.replicate n 0).At buf) ⋆ R) m')
    (hZero _ m _ X (hSpec _ _ bs R _ _ _ hfit (hbl ▸ hn) hm fun _ h => by rwa [hbl] at h))
    (fun () => hk)
public theorem int_toBytes1_bv8 (v : BitVec 8) : Int.toBytes 1 v.toInt = [UInt8.ofBitVec v] := by
  have heq : v.toInt % (2 : Int) ^ (8 * 1) = (v.toNat : Int) % (2 : Int) ^ (8 * 1) := by
    rw [BitVec.toInt_eq_msb_cond]; cases v.msb
    · rfl
    · simp only [↓reduceIte]; exact Int.sub_emod_right _ _
  rw [← toBytes_u8 (UInt8.ofBitVec v), ← Int.toBytes_emod 1 v.toInt,
    show ((UInt8.ofBitVec v).toNat : Int) = (v.toNat : Int) by simp [UInt8.toNat_ofBitVec],
    ← Int.toBytes_emod 1 (v.toNat : Int)]; exact congrArg (Int.toBytes 1) heq
public theorem bv64_setWidth8_eq (v : BitVec 64) :
    v.setWidth 8 = (UInt8.ofNat (v.toNat % 256)).toBitVec :=
  BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_setWidth, UInt8.toNat_ofNat'])
private theorem bv64_lshr8_setWidth8_eq (v : BitVec 64) :
    (v >>> (8 : Nat)).setWidth 8 = (UInt8.ofNat ((v.toNat / 256) % 256)).toBitVec :=
  BitVec.eq_of_toNat_eq (by
    simp [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      UInt8.toNat_ofNat'])
private theorem int_toBytes8_bv64_eq_u64ToLE (w : BitVec 64) :
    Int.toBytes 8 w.toInt = ChaChaPoly.u64ToLE w := by
  rw [BytesWord.int_toBytes8_eq_u64ToBytesLE]
  simp [BytesWord.u64ToBytesLE, BytesWord.byteOf_eq_ofNat, ChaChaPoly.u64ToLE,
    ChaChaPoly.natToLEBytes, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
private theorem tls13_u64ToBEBytes_eq_hmac (w : BitVec 64) :
    u64ToBEBytes (UInt64.ofBitVec w) = HmacHkdf.u64ToBEBytes w.toNat := by
  simp only [u64ToBEBytes, HmacHkdf.u64ToBEBytes, show (UInt64.ofBitVec w).toNat = w.toNat from rfl,
    Nat.shiftRight_eq_div_pow]
private theorem xorBytes_append_left : ∀ (a b c d : List UInt8), a.length = c.length →
    ChaChaPoly.xorBytes (a ++ b) (c ++ d) = ChaChaPoly.xorBytes a c ++ ChaChaPoly.xorBytes b d
  | [], _, [], _, _ => rfl
  | _ :: _, _, [], _, h | [], _, _ :: _, _, h => by simp at h
  | _ :: xs, a2, _ :: ys, b2, h => by
    simp only [List.cons_append, ChaChaPoly.xorBytes,
      xorBytes_append_left xs a2 ys b2 (Nat.succ.inj (by simpa using h))]
private theorem xorBytes_zeros_right :
    ∀ (xs : List UInt8), ChaChaPoly.xorBytes xs (List.replicate xs.length 0) = xs
  | [] => rfl
  | _ :: xs => by
    simp only [List.length_cons, List.replicate_succ, ChaChaPoly.xorBytes, xorBytes_zeros_right xs,
      List.cons.injEq, and_true]; exact UInt8.eq_of_toBitVec_eq BitVec.xor_zero
private theorem bv8_bne0_eq (b : UInt8) :
    (BitVec.ofNat 8 b.toNat != (0 : BitVec 8)) = (b != 0) := by
  rw [show BitVec.ofNat 8 b.toNat = b.toBitVec from
    BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt b.toNat_lt)]
  by_cases h0 : b = 0
  · subst h0; decide
  · have hb1 : (b.toBitVec == 0) = false :=
      Bool.eq_false_iff.mpr fun h => h0 (UInt8.eq_of_toBitVec_eq (eq_of_beq h))
    have hb2 : (b == 0) = false := Bool.eq_false_iff.mpr fun h => h0 (eq_of_beq h)
    simp only [bne, hb1, hb2]
public theorem encodeHkdfLabel_length (outLen : Nat) (lbl ctx : List UInt8) :
    (CbsCbb.encodeHkdfLabel outLen lbl ctx).length = 10 + lbl.length + ctx.length := by
  have hpfx : (CbsCbb.asciiBytes "tls13 ").length = 6 := by decide
  simp only [CbsCbb.encodeHkdfLabel, CbsCbb.encodeU16BE, List.length_append, List.length_cons,
    List.length_nil, hpfx, Nat.zero_add]
  rw [show 1 + 1 + 1 + 6 = 9 from rfl, Nat.add_assoc 9 lbl.length 1,
    Nat.add_comm lbl.length 1, ← Nat.add_assoc 9 1 lbl.length]
public theorem storeBytesAtK_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ptr : BitVec 64} {k : Expr Val Cont rs} (off : Nat) (bs : List UInt8) :
    ∀ {R : Mem 64 → Prop} {m : Mem 64},
      bs.length ≤ 2 ^ 64 → (region (ptr + BitVec.ofNat 64 off) bs.length ⋆ R) m →
      (∀ m', (Eq (bs.At (ptr + BitVec.ofNat 64 off)) ⋆ R) m' → wp Γ Q X k m') →
      wp Γ Q X (storeBytesAtK ptr off bs k) m := by
  induction bs generalizing off with
  | nil =>
    intro _ m _ hm hk; dsimp only [storeBytesAtK]
    rw [List.length_nil, region_zero, eq_nil_At (ptr + BitVec.ofNat 64 off)] at hm; exact hk m hm
  | cons b rest ih =>
    intro R m hfit hm hk
    have h1r : 1 + rest.length = (b :: rest).length := Nat.add_comm 1 rest.length
    have h1rLe : 1 + rest.length ≤ 2 ^ 64 := h1r.symm ▸ hfit
    have hrLe : rest.length ≤ 2 ^ 64 := Nat.le_trans (Nat.le_add_left _ 1) h1rLe
    rw [show region (ptr + BitVec.ofNat 64 off) (b :: rest).length =
        (region (ptr + BitVec.ofNat 64 off) 1 ⋆
          region (ptr + BitVec.ofNat 64 (off + 1)) rest.length)
        by rw [← h1r, region_split h1rLe, HmacHkdf.bv_add_ofNat_add]] at hm
    dsimp only [storeBytesAtK]; by_cases h0 : off = 0
    · subst h0; simp only [beq_self_eq_true, ↓reduceIte]
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hm
      sym =>
        fsteps_nogrp
        tactic =>
          rename_i m1 hm1; rw [int_toBytes1_bv8, UInt8.ofBitVec_toBitVec] at hm1
          refine ih 1 hrLe (by fperm [bytes] hm1) fun m' hm' => hk m' ?_
          rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
            show (b :: rest) = [b] ++ rest from rfl,
            ← eq_append_off (a := [b]) (off := 1) rfl h1rLe]; fperm [bytes] hm'
    · simp only [Bool.eq_false_iff.mpr fun h => h0 (eq_of_beq h), Bool.false_eq_true, ↓reduceIte]
      sym =>
        fsteps_nogrp
        tactic =>
          rename_i m1 hm1; rw [int_toBytes1_bv8, UInt8.ofBitVec_toBitVec] at hm1
          refine ih (off + 1) hrLe (by fperm [bytes] hm1) fun m' hm' => hk m' ?_
          rw [show Eq ((b :: rest).At (ptr + BitVec.ofNat 64 off)) =
              (Eq ([b].At (ptr + BitVec.ofNat 64 off)) ⋆
                Eq (rest.At (ptr + BitVec.ofNat 64 (off + 1))))
              by simpa [List.singleton_append, HmacHkdf.bv_add_ofNat_add] using
                eq_append_At (ptr + BitVec.ofNat 64 off) [b] rest h1rLe]; fperm [bytes] hm'
public theorem copyBytesInlineK_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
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
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, CmpOp.evalBits, vals, Arg.val, liftCmp]
  by_cases hc : len ≠ 0
  · refine wp_jnz_t (decide_eq_true hc) ?_
    have hpos : 0 < len.toNat := Nat.pos_of_ne_zero fun hz =>
      hc (BitVec.eq_of_toNat_eq (by simpa using hz))
    obtain ⟨dbs0, hdbs0Len, hm0⟩ :=
      region_sep_elim (by fperm [bytes] hm : (region dst len.toNat ⋆ (Eq (sbs.At src) ⋆ R)) m)
    refine wp_loop_break_group
      (fun () mEnd => (Eq ((sbs.take len.toNat).At dst) ⋆ Eq (sbs.At src) ⋆ R) mEnd)
      (fun rem (iv, ()) mL => ∃ i : Nat, i < len.toNat ∧ rem = len.toNat - i ∧
        iv = BitVec.ofNat 64 i ∧ (Eq ((sbs.take i ++ dbs0.drop i).At dst) ⋆ Eq (sbs.At src) ⋆ R) mL)
      (fun _ () mEnd hEnd => by
        dsimp only [Blocks.get_here]; rw [wp_jump]; exact hJdone () mEnd hEnd)
      ?_ (fun _ L _ hL => by
        rw [wp_jump]; exact hL len.toNat (0#64, ()) m
          ⟨0, hpos, (Nat.sub_zero _).symm, rfl, by simpa using (by fperm hm0 :
            (Eq (dbs0.At dst) ⋆ Eq (sbs.At src) ⋆ R) m)⟩)
    rintro B L rem ⟨iv, ⟨⟩⟩ mL hB hL ⟨i, hilt, hrem, rfl, hmL⟩; dsimp only [Blocks.get_here]
    have his : i < sbs.length := Nat.lt_of_lt_of_le hilt hle
    have hid : i < dbs0.length := hdbs0Len.symm ▸ hilt
    have hi1Lt : i + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt hilt len.isLt
    have hcurLen : (sbs.take i ++ dbs0.drop i).length = len.toNat := by
      rw [List.length_append, List.length_take_of_le (Nat.le_of_lt his), List.length_drop,
        hdbs0Len, Nat.add_sub_of_le (Nat.le_of_lt hilt)]
    rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2]
    rw [wp_load]; refine ⟨BitVec.ofNat 8 sbs[i].toNat, loadu8_At his hsFit (by fperm hmL), ?_⟩
    rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2]
    rw [wp_store]; dsimp only [Arg.val]
    obtain ⟨hok, hmNext⟩ := HmacHkdf.store_u8_At (i := i) (BitVec.ofNat 8 sbs[i].toNat)
      (by rw [hcurLen]; exact hilt) (by rw [hcurLen]; exact hlenFit) (by fperm hmL)
    rw [show UInt8.ofBitVec (BitVec.ofNat 8 sbs[i].toNat) = sbs[i] from
        UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt sbs[i].toNat_lt)),
      HmacHkdf.copy_set_step dbs0 sbs i his hid] at hmNext; refine ⟨hok, ?_⟩
    iterate 2 (rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, OpCode.wp, CmpOp.evalBits, vals,
      Arg.val, lift2, liftCmp])
    rw [HmacHkdf.add_u64_nat i (c := 1) 1 hi1Lt]; by_cases hlt : i + 1 < len.toNat
    · refine wp_jnz_t (by simpa [BitVec.ult, bv64_ofNat_toNat_lt hi1Lt] using decide_eq_true hlt) ?_
      rw [wp_jump]; exact hL (len.toNat - (i + 1)) _ _
        (hrem.symm ▸ Nat.sub_lt_sub_left hilt (Nat.lt_succ_self i))
        ⟨i + 1, hlt, rfl, rfl, by fperm hmNext⟩
    · refine wp_jnz_f
        (by simpa [BitVec.ult, bv64_ofNat_toNat_lt hi1Lt] using decide_eq_false hlt) ?_
      rw [wp_jump]; refine hB () _ ?_
      have heq : i + 1 = len.toNat := Nat.le_antisymm hilt (Nat.le_of_not_lt hlt)
      rw [heq, List.drop_of_length_le (hdbs0Len.symm ▸ Nat.le_refl _), List.append_nil] at hmNext
      fperm hmNext
  · refine wp_jnz_f (decide_eq_false hc) ?_; rw [wp_jump]; refine hJdone () m ?_
    have h0 : len = 0 := Classical.not_not.mp hc; subst h0
    rw [show (0 : BitVec 64).toNat = 0 from rfl, region_zero] at hm
    rw [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero, ← eq_nil_At dst]; fperm [bytes] hm
/-! ### 2A. `tls13_encode_hkdf_label` -/
/-- Functional contract for `tls13_encode_hkdf_label`. -/
@[expose] public def tls13EncodeHkdfLabelSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let out_buf := args.1; let out_len := args.2.1; let label := args.2.2.1
    let label_len := args.2.2.2.1; let ctx := args.2.2.2.2.1; let ctx_len := args.2.2.2.2.2.1
    if out_len.toNat ≤ 65535 ∧ label_len.toNat ≤ 249 ∧ ctx_len.toNat ≤ 255 then
      ∃ (lblBs ctxBs : List UInt8) (R : Mem 64 → Prop),
        label_len.toNat = lblBs.length ∧ ctx_len.toNat = ctxBs.length ∧
        (region out_buf (10 + lblBs.length + ctxBs.length) ⋆
          Eq (lblBs.At label) ⋆ Eq (ctxBs.At ctx) ⋆ R) m ∧
        ∀ m', (Eq ((CbsCbb.encodeHkdfLabel out_len.toNat lblBs ctxBs).At out_buf) ⋆
          Eq (lblBs.At label) ⋆ Eq (ctxBs.At ctx) ⋆ R) m' →
          Q (BitVec.ofNat 64 (10 + lblBs.length + ctxBs.length), ()) m'
    else Q (0#64, ()) m
private theorem add_le_r {a b c : Nat} (h : a + b ≤ c) : b ≤ c :=
  Nat.le_trans (Nat.le_add_left _ _) h
private theorem hkdfLabel_fit {lL cL : Nat} (hl : lL ≤ 249) (hc : cL ≤ 255) :
    1 + (1 + (1 + (6 + (lL + (1 + cL))))) ≤ 2 ^ 64 :=
  le64 (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.add_le_add_left (Nat.add_le_add hl (Nat.add_le_add_left hc 1)) 6) 1) 1) 1) (by decide)
private theorem add9_add1 (n : Nat) : 9 + n + 1 = 10 + n := by
  rw [Nat.add_assoc 9 n 1, Nat.add_comm n 1, ← Nat.add_assoc 9 1 n]
private theorem encodeHkdfLabel_At (out_buf : BitVec 64) (outLen : Nat)
    (lblBs ctxBs : List UInt8) (hl249 : lblBs.length ≤ 249) (hc255 : ctxBs.length ≤ 255) :
    let b0 := UInt8.ofNat ((outLen / 256) % 256); let b1 := UInt8.ofNat (outLen % 256)
    let b2 := UInt8.ofNat (6 + lblBs.length); let bCtx := UInt8.ofNat ctxBs.length
    Eq ((CbsCbb.encodeHkdfLabel outLen lblBs ctxBs).At out_buf) =
      (Eq ([b0].At out_buf) ⋆ Eq ([b1].At (out_buf + 1#64)) ⋆ Eq ([b2].At (out_buf + 2#64)) ⋆
       Eq ((CbsCbb.asciiBytes "tls13 ").At (out_buf + 3#64)) ⋆ Eq (lblBs.At (out_buf + 9#64)) ⋆
       Eq ([bCtx].At (out_buf + BitVec.ofNat 64 (9 + lblBs.length))) ⋆
       Eq (ctxBs.At (out_buf + BitVec.ofNat 64 (10 + lblBs.length)))) := by
  have hpfx : (CbsCbb.asciiBytes "tls13 ").length = 6 := by decide
  have h9 := hkdfLabel_fit hl249 hc255
  have hCat : CbsCbb.encodeHkdfLabel outLen lblBs ctxBs =
      [UInt8.ofNat ((outLen / 256) % 256)] ++ ([UInt8.ofNat (outLen % 256)] ++
        ([UInt8.ofNat (6 + lblBs.length)] ++ (CbsCbb.asciiBytes "tls13 " ++
          (lblBs ++ ([UInt8.ofNat ctxBs.length] ++ ctxBs))))) := by
    simp [CbsCbb.encodeHkdfLabel, CbsCbb.encodeU16BE]
  have hL : ∀ {a b : List UInt8}, (a ++ b).length = a.length + b.length := List.length_append
  have hS : ∀ {x : UInt8} {xs : List UInt8}, (x :: xs).length = xs.length + 1 := fun {_ _} => rfl
  have h8 := add_le_r h9; have h7 := add_le_r h8; have h6 := add_le_r h7
  have hlc := add_le_r h6; have h1c := add_le_r hlc
  rw [hCat, ← eq_append_off (off := 1) rfl (by simp only [hL, hS, List.length_nil, hpfx]; exact h9),
    ← eq_append_off (off := 1) rfl (by simp only [hL, hS, List.length_nil, hpfx]; exact h8),
    ← eq_append_off (off := 1) rfl (by simp only [hL, hS, List.length_nil, hpfx]; exact h7),
    ← eq_append_off (off := 6) hpfx (by simp only [hL, hS, List.length_nil, hpfx]; exact h6),
    ← eq_append_off (off := lblBs.length) rfl (by simp only [hL, hS, List.length_nil]; exact hlc),
    ← eq_append_off (off := 1) rfl (by simp only [hS, List.length_nil]; exact h1c)]
  simp only [HmacHkdf.bv_add_ofNat_add, Nat.reduceAdd, add9_add1]; sep_perm
public theorem tls13EncodeHkdfLabel_wp (Γ : Env) :
    ∀ xs m Q X, tls13EncodeHkdfLabelSpec xs m Q X →
      Func.wp Γ tls13EncodeHkdfLabelFn.body xs m Q X := by
  rintro ⟨(out_buf : BitVec 64), (out_len : BitVec 64), (label : BitVec 64),
    (label_len : BitVec 64), (ctx : BitVec 64), (ctx_len : BitVec 64), ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, tls13EncodeHkdfLabelFn, tls13EncodeHkdfLabelSpec] at hspec ⊢
  by_cases hv : out_len.toNat ≤ 65535 ∧ label_len.toNat ≤ 249 ∧ ctx_len.toNat ≤ 255
  · rw [ite_eq_left hv] at hspec; rcases hv with ⟨h1, h2, h3⟩
    rcases hspec with ⟨lblBs, ctxBs, R, hllen, hclen, hm, hQ⟩
    have hl249 : lblBs.length ≤ 249 := hllen ▸ h2; have hc255 : ctxBs.length ≤ 255 := hclen ▸ h3
    have hl6Lt256 : lblBs.length + 6 < 256 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_right hl249 6) (by decide)
    have h9lLt : 9 + lblBs.length < 2 ^ 64 := lt64 (Nat.add_le_add_left hl249 9) (by decide)
    have h10lLt : 10 + lblBs.length < 2 ^ 64 := lt64 (Nat.add_le_add_left hl249 10) (by decide)
    have h10lcLe : 10 + lblBs.length + ctxBs.length ≤ 514 :=
      Nat.add_le_add (Nat.add_le_add_left hl249 10) hc255
    let b0 := UInt8.ofNat ((out_len.toNat / 256) % 256); let b1 := UInt8.ofNat (out_len.toNat % 256)
    let b2 := UInt8.ofNat (6 + lblBs.length); let bCtx := UInt8.ofNat ctxBs.length
    have hpfxLen : (CbsCbb.asciiBytes "tls13 ").length = 6 := by decide
    have h9 := hkdfLabel_fit hl249 hc255
    rw [show 10 + lblBs.length + ctxBs.length =
          1 + (1 + (1 + (6 + (lblBs.length + (1 + ctxBs.length))))) by
        rw [← add9_add1 lblBs.length, Nat.add_assoc (9 + lblBs.length) 1,
          Nat.add_assoc 9 lblBs.length, show (9 : Nat) = 1 + (1 + (1 + 6)) from rfl,
          Nat.add_assoc 1, Nat.add_assoc 1, Nat.add_assoc 1],
      region_split h9, region_split (add_le_r h9), region_split (add_le_r (add_le_r h9)),
      region_split (add_le_r (add_le_r (add_le_r h9))),
      region_split (add_le_r (add_le_r (add_le_r (add_le_r h9)))),
      region_split (add_le_r (add_le_r (add_le_r (add_le_r (add_le_r h9))))),
      HmacHkdf.bv_add_ofNat_add, HmacHkdf.bv_add_ofNat_add, HmacHkdf.bv_add_ofNat_add,
      HmacHkdf.bv_add_ofNat_add, HmacHkdf.bv_add_ofNat_add] at hm
    simp only [Nat.reduceAdd, add9_add1] at hm
    sym =>
      fsteps_nogrp
      tactic =>
        rename_i m3 hm3; rw [int_toBytes1_bv8, int_toBytes1_bv8, int_toBytes1_bv8,
          show UInt8.ofBitVec ((out_len >>> 8).setWidth 8) = b0 from
            UInt8.toBitVec_inj.mp (bv64_lshr8_setWidth8_eq out_len),
          show UInt8.ofBitVec (out_len.setWidth 8) = b1 from
            UInt8.toBitVec_inj.mp (bv64_setWidth8_eq out_len),
          show UInt8.ofBitVec ((label_len + 6#64).setWidth 8) = b2 from UInt8.toBitVec_inj.mp (by
            change (label_len + 6#64).setWidth 8 = b2.toBitVec
            rw [bv64_setWidth8_eq, BitVec.toNat_add, hllen,
              show (6#64 : BitVec 64).toNat = 6 from rfl,
              Nat.mod_eq_of_lt (Nat.lt_trans hl6Lt256 (by decide)),
              Nat.mod_eq_of_lt hl6Lt256, Nat.add_comm])] at hm3
        refine storeBytesAtK_wp 3 (CbsCbb.asciiBytes "tls13 ") (by rw [hpfxLen]; decide)
          (by rw [hpfxLen]; fperm [bytes] hm3) fun m4 hm4 => ?_
        sym =>
          fsteps_nogrp
          tactic =>
            dsimp only; refine copyBytesInlineK_wp (sbs := lblBs) (hllen ▸ Nat.le_refl _)
              (le64 hl249 (by decide))
              (by rw [hllen, show out_buf + (9 : BitVec 64) = out_buf + 9#64 from rfl]
                  fperm [bytes] hm4) fun m5 hm5 => ?_
            rw [hllen, List.take_of_length_le (Nat.le_refl _)] at hm5
            have hoff9 : (9 : BitVec 64) + label_len = BitVec.ofNat 64 (9 + lblBs.length) :=
              BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_add, hllen, Nat.mod_eq_of_lt h9lLt])
            rw [← hoff9] at hm5
            sym =>
              fsteps_nogrp
              tactic =>
                rename_i m6 hm6; dsimp only; rw [int_toBytes1_bv8,
                  show UInt8.ofBitVec (ctx_len.setWidth 8) = bCtx from UInt8.toBitVec_inj.mp (by
                    change ctx_len.setWidth 8 = bCtx.toBitVec; rw [bv64_setWidth8_eq, hclen,
                      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hc255 (by decide))])] at hm6
                rw [hoff9] at hm6 ⊢
                rw [show out_buf + BitVec.ofNat 64 (9 + lblBs.length) + 1 =
                    out_buf + BitVec.ofNat 64 (10 + lblBs.length) by
                    rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
                      HmacHkdf.bv_add_ofNat_add, add9_add1]]
                refine copyBytesInlineK_wp (sbs := ctxBs) (hclen ▸ Nat.le_refl _)
                  (le64 hc255 (by decide)) (by rw [hclen]; fperm [bytes] hm6) fun m7 hm7 => ?_
                rw [hclen, List.take_of_length_le (Nat.le_refl _)] at hm7
                sym =>
                  fsteps
                  tactic =>
                    rw [show BitVec.ofNat 64 (9 + lblBs.length) + 1 + ctx_len =
                        BitVec.ofNat 64 (10 + lblBs.length + ctxBs.length) from
                      BitVec.eq_of_toNat_eq (by
                        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hclen,
                          show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt h9lLt,
                          add9_add1, Nat.mod_eq_of_lt h10lLt,
                          Nat.mod_eq_of_lt (lt64 h10lcLe (by decide))])]
                    refine hQ m7 ?_
                    rw [encodeHkdfLabel_At out_buf out_len.toNat lblBs ctxBs hl249 hc255]
                    fperm [bytes] hm7
  · rw [ite_eq_right hv] at hspec
    exact wp_ule_jnz out_len 65535 (fun h1 => wp_ule_jnz label_len 249 (fun h2 =>
      wp_ule_jnz ctx_len 255 (fun h3 => absurd ⟨h1, h2, h3⟩ hv) (fun _ => hspec)) (fun _ => hspec))
      (fun _ => hspec)
/-! ### 2B. `tls13_make_nonce` (Functional WP & Constant-Time `Func.IsCT`) -/
/-- Functional contract for `tls13_make_nonce(out12, iv12, seq_num)`. -/
@[expose] public def tls13MakeNonceSpec : Spec [i64, i64, i64] [] :=
  fun args m Q _ =>
    let out12 := args.1; let iv12 := args.2.1; let seq_num := args.2.2.1
    ∃ (ivBs : List UInt8) (R : Mem 64 → Prop),
      ivBs.length = 12 ∧ (region out12 12 ⋆ Eq (ivBs.At iv12) ⋆ R) m ∧
      ∀ m', (Eq ((tls13RecordNonce ivBs (UInt64.ofBitVec seq_num)).At out12) ⋆
        Eq (ivBs.At iv12) ⋆ R) m' → Q () m'
public theorem tls13MakeNonce_wp (Γ : Env) :
    ∀ xs m Q X, tls13MakeNonceSpec xs m Q X → Func.wp Γ tls13MakeNonceFn.body xs m Q X := by
  rintro ⟨(out12 : BitVec 64), (iv12 : BitVec 64), (seq_num : BitVec 64), ⟨⟩⟩
    m Q X ⟨ivBs, R, hivLen, hm, hQ⟩
  let ivLo := ivBs.take 4; let ivHi := ivBs.drop 4
  have hloLen : ivLo.length = 4 := List.length_take_of_le (hivLen ▸ (by decide : 4 ≤ 12))
  have hhiLen : ivHi.length = 8 := by rw [List.length_drop, hivLen]
  have hIvSplit : Eq (ivBs.At iv12) = (Eq (ivLo.At iv12) ⋆ Eq (ivHi.At (iv12 + 4#64))) := by
    conv => lhs; rw [← List.take_append_drop 4 ivBs]
    rw [eq_append_At iv12 ivLo ivHi (by rw [hloLen, hhiLen]; decide), hloLen]
  let w0 : BitVec 32 := ChaChaPoly.u32FromLE ivLo
  have hArr4 : ∀ p : BitVec 64, Eq (ivLo.At p) = array (t := i32) p [w0] := fun p => by
    rw [ChaChaPoly.array32_eq_At p [w0] (by simp)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, w0,
      ChaChaPoly.u32ToLE_u32FromLE (by rw [hloLen]; exact Nat.le_refl 4),
      List.take_of_length_le (by rw [hloLen]; exact Nat.le_refl 4)]
  have hLoArr := hArr4 iv12
  obtain ⟨wsHi, hwsHiLen, hwsHiBytes, hHiArr⟩ :=
    HmacHkdf.bs_to_array64 (p := iv12 + 4#64) (k := 1) (by decide) hhiLen
  rcases wsHi with _ | ⟨w1, _ | _⟩ <;> simp at hwsHiLen
  have hw1Bytes : Int.toBytes 8 w1.toInt = ivHi := by
    dsimp only [bytesOf, toBits, List.flatMap, Ty.bytes, Ty.size] at hwsHiBytes
    simpa [List.append_nil] using hwsHiBytes
  rw [region_split (a := out12) (n1 := 4) (n2 := 8) (by decide), hIvSplit, hLoArr, hHiArr] at hm
  dsimp only [Func.wp, tls13MakeNonceFn]
  have hmOut0 := sep_mono (fun _ hf => region_to_cell_bits (b := 4) hf) (by fperm hm :
    (region out12 4 ⋆ (region (out12 + 4#64) 8 ⋆ array (t := i32) iv12 [w0] ⋆
      array64 (iv12 + 4#64) [w1] ⋆ R)) m)
  rw [sep_ex_l] at hmOut0; obtain ⟨v0, hv0⟩ := hmOut0
  refine wp_load_array (t := i32) (base := iv12) (xs := [w0]) (i := 0) (by decide)
    (by simp [Arg.val]) (by simp) (by fperm hm)
    (wp_store_cell (t := i32) (v0 := v0) (by decide) hv0 fun m1 hm1 => ?_)
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2]
  refine wp_load_array64 (base := iv12 + 4#64) (xs := [w1]) (i := 0) (by simp [Arg.val]) (by simp)
    (by dsimp only [Arg.val] at hm1; fperm hm1) ?_
  simp only [wp_let_bswap_eq, Arg.val]
  iterate 2 (rw [wp_let]; dsimp only [Op.wp, OpCode.wp_xor, OpCode.wp_add, vals, Arg.val, lift2])
  let x := w1 ^^^ bswapBits seq_num
  obtain ⟨hok1, hm2⟩ := HmacHkdf.store_region_u64_bytes x (by
    dsimp only [Arg.val] at hm1; fperm hm1 : (region (out12 + 4#64) 8 ⋆
      (cell (t := i32) out12 w0 ⋆ array (t := i32) iv12 [w0] ⋆
        array64 (iv12 + 4#64) [w1] ⋆ R)) m1)
  rw [wp_store]; dsimp only [Arg.val, List.getElem_cons_zero]; refine ⟨hok1, ?_⟩
  rw [wp_ret]; dsimp only [vals, lift1]; rw [show out12 + (4 : BitVec 64) = out12 + 4#64 from rfl]
  generalize storeMem m1 i64 (out12 + 4#64) x = m2 at hm2 ⊢; refine hQ m2 ?_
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
    ← eq_append_off hloLen (by rw [hloLen, Int.toBytes_length]; decide), hIvSplit]; fperm hm2
/-- Exact microarchitectural leakage trace of `tls13_make_nonce(out12, iv12, _)`. -/
public def tls13MakeNonceLeak (out12 iv12 : BitVec 64) : LeakTrace :=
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
    (by fperm hm : (region iv12 12 ⋆ (region out12 12 ⋆ R)) m)
  obtain ⟨hok0, hm1⟩ := CtKit.store_region_bits (b := 4) (off := 0) v0 (by decide) (by decide) h12
    (by fperm hm : (region out12 12 ⋆ (region iv12 12 ⋆ R)) m)
  rw [add_ofNat0] at hv0 hok0 hm1; refine ⟨v0, hv0, hok0, ?_⟩
  change (region out12 12 ⋆ (region iv12 12 ⋆ R)) (storeMem m i32 out12 v0) at hm1
  generalize storeMem m i32 out12 v0 = m1 at hm1 ⊢
  obtain ⟨v1, hv1⟩ := CtKit.load_region_bits (b := 8) (off := 4) (by decide) (by decide) h12
    (by fperm hm1 : (region iv12 12 ⋆ (region out12 12 ⋆ R)) m1)
  obtain ⟨hok1, _⟩ := CtKit.store_region_bits (b := 8) (off := 4) (v1 ^^^ bswapBits seqNum)
    (by decide) (by decide) h12 hm1
  exact ⟨v1, hv1, hok1, by simp [tls13MakeNonceLeak, List.append_assoc]⟩
/-! ### 2C. `tls13_build_record_aad` (Functional WP & Constant-Time `Func.IsCT`) -/
/-- Functional contract for `tls13_build_record_aad(out5, enc_len)`. -/
@[expose] public def tls13BuildRecordAadSpec : Spec [i64, i64] [] :=
  fun args m Q _ =>
    let out5 := args.1; let enc_len := args.2.1
    ∃ R, (region out5 5 ⋆ R) m ∧
      ∀ m', (Eq ((tls13RecordAad enc_len.toNat).At out5) ⋆ R) m' → Q () m'
public theorem tls13BuildRecordAad_wp (Γ : Env) :
    ∀ xs m Q X, tls13BuildRecordAadSpec xs m Q X →
      Func.wp Γ tls13BuildRecordAadFn.body xs m Q X := by
  rintro ⟨(out5 : BitVec 64), (enc_len : BitVec 64), ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  rw [show region out5 5 = (region out5 1 ⋆ region (out5 + 1#64) 1 ⋆ region (out5 + 2#64) 1 ⋆
      region (out5 + 3#64) 1 ⋆ region (out5 + 4#64) 1) by
    rw [show (5 : Nat) = 1 + (1 + (1 + (1 + 1))) from rfl, region_split (by decide),
      region_split (by decide), region_split (by decide), region_split (by decide),
      HmacHkdf.bv_add_ofNat_add, HmacHkdf.bv_add_ofNat_add, HmacHkdf.bv_add_ofNat_add]
    simp only [Nat.reduceAdd]; sep_perm] at hm
  dsimp only [Func.wp, tls13BuildRecordAadFn]
  let hi : UInt8 := UInt8.ofNat ((enc_len.toNat / 256) % 256)
  let lo : UInt8 := UInt8.ofNat (enc_len.toNat % 256)
  sym =>
    fsteps
    tactic =>
      rename_i m5 hm5
      simp only [int_toBytes1_bv8] at hm5
      rw [show UInt8.ofBitVec ((enc_len >>> 8).setWidth 8) = hi from
          UInt8.toBitVec_inj.mp (bv64_lshr8_setWidth8_eq enc_len),
        show UInt8.ofBitVec (enc_len.setWidth 8) = lo from
          UInt8.toBitVec_inj.mp (bv64_setWidth8_eq enc_len)] at hm5
      rw [show Eq ((tls13RecordAad enc_len.toNat).At out5) =
          (Eq ([0x17].At out5) ⋆ Eq ([0x03].At (out5 + 1#64)) ⋆ Eq ([0x03].At (out5 + 2#64)) ⋆
            Eq ([hi].At (out5 + 3#64)) ⋆ Eq ([lo].At (out5 + 4#64))) by
        rw [show tls13RecordAad enc_len.toNat =
              [0x17] ++ ([0x03] ++ ([0x03] ++ ([hi] ++ [lo]))) from rfl,
          ← eq_append_off (off := 1) rfl (by simp), ← eq_append_off (off := 1) rfl (by simp),
          ← eq_append_off (off := 1) rfl (by simp), ← eq_append_off (off := 1) rfl (by simp)]
        simp only [HmacHkdf.bv_add_ofNat_add, Nat.reduceAdd]; sep_perm]
      fperm [bytes] hm5
/-- Exact microarchitectural leakage trace of `tls13_build_record_aad(out5, _)`. -/
public def tls13BuildRecordAadLeak (out5 : BitVec 64) : LeakTrace :=
  [.store i8 out5, .store i8 (out5 + 1#64), .store i8 (out5 + 2#64),
   .store i8 (out5 + 3#64), .store i8 (out5 + 4#64)]
/-- Constant-time `ObsSem.ct` proof for `tls13_build_record_aad` (`0` branches). -/
public theorem tls13BuildRecordAad_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT (Pub := BitVec 64) (Sec := BitVec 64 × Mem 64) Γ tls13BuildRecordAadFn.body
      (fun out5 (encLen, _) => (out5, encLen, ())) (fun _ (_, m) => m)
      (fun out5 (_, m) => ∃ R, (region out5 5 ⋆ R) m) tls13BuildRecordAadLeak := by
  rintro out5 ⟨encLen, m⟩ tr₀ ⟨R, hm⟩
  dsimp only [Func.wpGen, tls13BuildRecordAadFn]; t_ct_unfold; have h5 : 5 ≤ 2 ^ 64 := by decide
  have st (off : Nat) (v : BitVec 8) (ho : off + 1 ≤ 5) {m' : Mem 64}
      (hm' : (region out5 5 ⋆ R) m') :=
    CtKit.store_region_bits (b := 1) (off := off) v (by decide) ho h5 hm'
  obtain ⟨hok0, hm1⟩ := st 0 0x17 (by decide) hm; rw [add_ofNat0] at hok0 hm1
  obtain ⟨hok1, hm2⟩ := st 1 0x03 (by decide) hm1
  obtain ⟨hok2, hm3⟩ := st 2 0x03 (by decide) hm2
  obtain ⟨hok3, hm4⟩ := st 3 ((encLen >>> ((8 : BitVec 64).toNat % 64)).setWidth 8) (by decide) hm3
  obtain ⟨hok4, _⟩ := st 4 (encLen.setWidth 8) (by decide) hm4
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
      (Nat.le_of_succ_le hle) (fun h1 => ?_) (fun h0 => ?_)
    · dsimp only [tls13UnpadScanStep] at h1 ⊢
      cases hs : st.1 <;> cases hnz : (inner.getD rem 0 != 0) <;>
        simp only [hs, hnz, Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and,
          Bool.false_or, Bool.true_or, ↓reduceIte, Bool.false_eq_true] at h1 ⊢ <;>
        first | exact Nat.lt_of_succ_le hle | exact hT hs | cases h1
    · dsimp only [tls13UnpadScanStep] at h0 ⊢
      cases hs : st.1 <;> cases hnz : (inner.getD rem 0 != 0) <;>
        simp only [hs, hnz, Bool.not_false, Bool.true_and, Bool.false_or, Bool.true_or,
          ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] at h0 ⊢
      exact hF hs
/-- Functional contract for `tls13_unpad_inner_ct(buf, len, out_meta16)`. -/
@[expose] public def tls13UnpadInnerCtSpec : Spec [i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let buf := args.1; let len := args.2.1; let out_meta16 := args.2.2.1
    ∃ (inner : List UInt8) (R : Mem 64 → Prop),
      len.toNat = inner.length ∧ (Eq (inner.At buf) ⋆ region out_meta16 16 ⋆ R) m ∧
      let st := tls13UnpadRevLoop inner inner.length (false, 0, 0)
      ∀ m', (Eq (inner.At buf) ⋆ Eq ((tls13UnpadMetaBytes st.2.1 st.2.2).At out_meta16) ⋆ R) m' →
        Q (if st.1 then 1#64 else 0#64, ()) m'
public theorem tls13UnpadInnerCt_wp (Γ : Env) :
    ∀ xs m Q X, tls13UnpadInnerCtSpec xs m Q X → Func.wp Γ tls13UnpadInnerCtFn.body xs m Q X := by
  rintro ⟨(buf : BitVec 64), (len : BitVec 64), (out_meta16 : BitVec 64), ⟨⟩⟩
    m Q X ⟨inner, R, hlen, hm, hQ⟩
  have hlenLt : inner.length < 2 ^ 64 := hlen ▸ len.isLt
  have hReg16 : region out_meta16 16 = (region out_meta16 8 ⋆ region (out_meta16 + 8#64) 8) :=
    region_split (a := out_meta16) (n1 := 8) (n2 := 8) (by decide)
  dsimp only [Func.wp, tls13UnpadInnerCtFn]
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, CmpOp.evalBits, vals, Arg.val, liftCmp]
  by_cases hc : len = 0
  · refine wp_jnz_t (decide_eq_true hc) ?_; subst hc
    have hnil : inner = [] := List.eq_nil_of_length_eq_zero hlen.symm; subst hnil; rw [hReg16] at hm
    sym =>
      fsteps_nogrp
      tactic =>
        rename_i m2 hm2; dsimp only [tls13UnpadRevLoop, List.length_nil] at hQ ⊢
        rw [show Eq ((tls13UnpadMetaBytes 0 0).At out_meta16) =
            (Eq ((Int.toBytes 8 (0#64).toInt).At out_meta16) ⋆
              Eq ((Int.toBytes 8 (0#64).toInt).At (out_meta16 + 8#64))) by
          rw [show Int.toBytes 8 (0#64).toInt = List.replicate 8 0 by decide,
            show tls13UnpadMetaBytes 0 0 = List.replicate 8 0 ++ List.replicate 8 0 by decide,
            eq_append_At out_meta16 _ _ (by decide), List.length_replicate]]; fperm [bytes] hm2
  · refine wp_jnz_f (decide_eq_false hc) ?_
    have hpos : 0 < inner.length := Nat.pos_of_ne_zero fun hz =>
      hc (BitVec.eq_of_toNat_eq (by rw [hlen, hz]; rfl))
    let finalSt := tls13UnpadRevLoop inner inner.length (false, 0, 0)
    refine wp_loop_break_group
      (fun (dfound, dpos, dct, ()) mEnd => dfound = (if finalSt.1 then 1#64 else 0#64) ∧
        dpos = BitVec.ofNat 64 finalSt.2.1 ∧ dct = finalSt.2.2.toBitVec ∧
        (Eq (inner.At buf) ⋆ region out_meta16 16 ⋆ R) mEnd)
      (fun n (remv, foundv, posv, ctv, ()) mL =>
        ∃ st : Bool × Nat × UInt8, 1 ≤ n ∧ n ≤ inner.length ∧ remv = BitVec.ofNat 64 n ∧
          foundv = (if st.1 then 1#64 else 0#64) ∧ posv = BitVec.ofNat 64 st.2.1 ∧
          ctv = st.2.2.toBitVec ∧ tls13UnpadRevLoop inner n st = finalSt ∧
          (Eq (inner.At buf) ⋆ region out_meta16 16 ⋆ R) mL) ?_ ?_ ?_
    · rintro _ ⟨dfound, dpos, dct, ⟨⟩⟩ mEnd ⟨rfl, rfl, rfl, hmEnd⟩
      dsimp only [Blocks.get_here]; rw [hReg16] at hmEnd
      obtain ⟨hok0, hm1⟩ := HmacHkdf.store_region_u64_bytes (BitVec.ofNat 64 finalSt.2.1)
        (by fperm [bytes] hmEnd : (region out_meta16 8 ⋆
          (region (out_meta16 + 8#64) 8 ⋆ Eq (inner.At buf) ⋆ R)) mEnd)
      rw [wp_store]; dsimp only [Arg.val]; refine ⟨hok0, ?_⟩
      generalize storeMem _ _ _ _ = m1 at hm1 ⊢
      obtain ⟨hok1, hm2⟩ := HmacHkdf.store_region_u64_bytes 0#64 (by fperm hm1 :
        (region (out_meta16 + 8#64) 8 ⋆
          (Eq ((Int.toBytes 8 (BitVec.ofNat 64 finalSt.2.1).toInt).At out_meta16) ⋆
           Eq (inner.At buf) ⋆ R)) m1)
      rw [show Int.toBytes 8 (0#64).toInt = List.replicate 8 0 by decide] at hm2
      obtain ⟨hok2, hm3⟩ := HmacHkdf.store_u8_At (i := 0) finalSt.2.2.toBitVec
        (by decide) (by decide) hm2; rw [add_ofNat0] at hok2 hm3
      rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2]
      rw [wp_store]; dsimp only [Arg.val]; refine ⟨hok1, ?_⟩
      rw [wp_store]; dsimp only [Arg.val]; refine ⟨hok2, ?_⟩
      rw [wp_ret]; generalize storeMem _ _ _ _ = m3 at hm3 ⊢; refine hQ m3 ?_
      rw [show (List.replicate 8 (0 : UInt8)).set 0 (UInt8.ofBitVec finalSt.2.2.toBitVec) =
          [finalSt.2.2] ++ List.replicate 7 0 from rfl, int_toBytes8_bv64_eq_u64ToLE] at hm3
      rw [show Eq ((tls13UnpadMetaBytes finalSt.2.1 finalSt.2.2).At out_meta16) =
          (Eq ((ChaChaPoly.u64ToLE (BitVec.ofNat 64 finalSt.2.1)).At out_meta16) ⋆
            Eq (([finalSt.2.2] ++ List.replicate 7 0).At (out_meta16 + 8#64))) by
        dsimp only [tls13UnpadMetaBytes]; rw [List.append_assoc, eq_append_At out_meta16 _ _
          (by simp [ChaChaPoly.u64ToLE, ChaChaPoly.natToLEBytes_length]),
          show (ChaChaPoly.u64ToLE (BitVec.ofNat 64 finalSt.2.1)).length = 8 by
            simp [ChaChaPoly.u64ToLE, ChaChaPoly.natToLEBytes_length]]]; fperm hm3
    · rintro B L n ⟨remv, foundv, posv, ctv, ⟨⟩⟩ mL hB hL
        ⟨st, hn1, hnLe, rfl, rfl, rfl, rfl, hloopEq, hmL⟩
      dsimp only [Blocks.get_here]; let k := n - 1
      have hk1Eq : k + 1 = n := Nat.sub_add_cancel hn1
      have hkLtN : k < n := hk1Eq ▸ Nat.lt_succ_self k
      have hkLt : k < inner.length := Nat.lt_of_lt_of_le hkLtN hnLe
      have hkLt64 : k < 2 ^ 64 := Nat.lt_trans hkLt hlenLt
      rw [wp_let]; dsimp only [Op.wp, OpCode.wp_sub, vals, Arg.val, lift2]
      rw [show BitVec.ofNat 64 n - (1 : BitVec 64) = BitVec.ofNat 64 k from
        HmacHkdf.bv64_sub_nat n 1 hn1 (Nat.lt_of_le_of_lt hnLe hlenLt)]
      rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2]
      rw [wp_load]; refine ⟨BitVec.ofNat 8 inner[k].toNat, loadu8_At hkLt (Nat.le_of_lt hlenLt)
        (by fperm hmL : (Eq (inner.At buf) ⋆ (region out_meta16 16 ⋆ R)) mL), ?_⟩
      have hstep : tls13UnpadRevLoop inner k (tls13UnpadScanStep st k inner[k]) = finalSt := by
        rw [show inner[k] = inner.getD k 0 by simp [List.getD, List.getElem?_eq_getElem hkLt]]
        rw [← hk1Eq] at hloopEq; exact hloopEq
      let st' := tls13UnpadScanStep st k inner[k]
      have htakeEq : ((BitVec.ofNat 8 inner[k].toNat != 0) &&
          ((if st.1 then (1#64 : BitVec 64) else 0#64) == 0)) = ((!st.1) && (inner[k] != 0)) := by
        rw [bv8_bne0_eq, Bool.and_comm]; cases st.1 <;> rfl
      have hposStep : (if ((!st.1) && (inner[k] != 0)) then BitVec.ofNat 64 k
          else BitVec.ofNat 64 st.2.1) = BitVec.ofNat 64 st'.2.1 := by
        dsimp only [st', tls13UnpadScanStep]; cases ((!st.1) && (inner[k] != 0)) <;> rfl
      have hctStep : (if ((!st.1) && (inner[k] != 0)) then BitVec.ofNat 8 inner[k].toNat
          else st.2.2.toBitVec) = st'.2.2.toBitVec := by
        rw [show BitVec.ofNat 8 inner[k].toNat = inner[k].toBitVec from
          BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt inner[k].toNat_lt)]
        dsimp only [st', tls13UnpadScanStep]; cases ((!st.1) && (inner[k] != 0)) <;> rfl
      have hfdStep : (if (BitVec.ofNat 8 inner[k].toNat != 0) = true then (1 : BitVec 64)
          else if st.1 then 1#64 else 0#64) = (if st'.1 then 1#64 else 0#64) := by
        rw [bv8_bne0_eq]; cases hs1 : st.1 <;> cases hz1 : (inner[k] != 0) <;>
          simp [st', tls13UnpadScanStep, hs1, hz1]
      clear hc
      sym =>
        fsteps
        · tactic =>
            have hkNe0 : k ≠ 0 := fun hz => hc ((bv_eq_zero_iff hkLt64).mpr hz)
            simp only [htakeEq, hposStep, hctStep, hfdStep]; exact hL k _ mL hkLtN
              ⟨st', Nat.pos_of_ne_zero hkNe0, Nat.le_of_lt hkLt, rfl, rfl, rfl, rfl, hstep, hmL⟩
        · tactic =>
            have hk0 : k = 0 := (bv_eq_zero_iff hkLt64).mp hc
            change tls13UnpadRevLoop inner k st' = finalSt at hstep; rw [hk0] at hstep
            dsimp only [tls13UnpadRevLoop] at hstep; simp only [htakeEq, hposStep, hctStep, hfdStep]
            exact ⟨by rw [hstep], by rw [hstep], by rw [hstep], hmL⟩
    · intro _ L _ hL; rw [wp_jump]; dsimp only [vals, Arg.val]
      rw [show len = BitVec.ofNat 64 inner.length from
        BitVec.eq_of_toNat_eq (by rw [hlen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlenLt])]
      exact hL inner.length _ m
        ⟨(false, 0, 0), hpos, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, by fperm [bytes] hm⟩
private theorem tls13UnpadInnerCt_spec_unpad (inner : List UInt8) :
    let (found, pos, ct) := tls13UnpadRevLoop inner inner.length (false, 0, 0)
    (if found then some (inner.take pos, ct) else none) = tls13UnpadInnerPlaintext inner ∧
    (found = true → pos < inner.length) ∧ (found = false → pos = 0 ∧ ct = 0) :=
  ⟨tls13UnpadScanCT_eq_unpad inner,
   tls13UnpadRevLoop_bounds inner inner.length (false, 0, 0) (Nat.le_refl _)
     (fun h => Bool.noConfusion h) (fun _ => ⟨rfl, rfl⟩)⟩
/-- Exact microarchitectural leakage trace of `tls13_unpad_inner_ct(buf, len, out_meta16)`. -/
public def tls13UnpadInnerCtLeak (buf len out_meta16 : BitVec 64) : LeakTrace :=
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
      h16 (by fperm hm : (region out_meta16 16 ⋆ (region buf len.toNat ⋆ R)) m)
    rw [add_ofNat0] at hok0 hm1
    obtain ⟨hok1, _⟩ := CtKit.store_region_bits (b := 8) (off := 8) 0#64 (by decide) (by decide)
      h16 hm1; exact ⟨hok0, hok1, by simp [tls13UnpadInnerCtLeak, h0, List.append_assoc]⟩
  · rw [decide_eq_false h0]; refine ⟨fun hf => Bool.noConfusion hf, fun _ => ?_⟩
    have hpos : 0 < len.toNat := Nat.pos_of_ne_zero fun hz =>
      h0 (BitVec.eq_of_toNat_eq (by simpa using hz))
    let body : Nat → LeakTrace := fun i => [.load i8 (buf + BitVec.ofNat 64 (len.toNat - 1 - i))]
    let trPfx := tr₀ ++ [.branch false]; refine wpGen_ct_loop_break_group
      (fun _ mEnd trEnd => (region buf len.toNat ⋆ region out_meta16 16 ⋆ R) mEnd ∧
        trEnd = trPfx ++ doWhileLeak 0 len.toNat body)
      (fun n (remv, _, _, _, ()) mL trL => 1 ≤ n ∧ n ≤ len.toNat ∧ remv = BitVec.ofNat 64 n ∧
        (region buf len.toNat ⋆ region out_meta16 16 ⋆ R) mL ∧ trL = trPfx ++
          iterLeak 0 (len.toNat - n) fun j => body j ++ [.branch (decide (j + 1 < len.toNat))])
      ?_ ?_ (fun _ L _ hL => by
        t_ct_unfold; exact hL len.toNat _ m trPfx ⟨hpos, Nat.le_refl _,
          BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt len.isLt]), hm,
          by simp [Nat.sub_self, iterLeak]⟩)
    · rintro _ ⟨_, dpos, dct, ⟨⟩⟩ mEnd trEnd ⟨hmE, htrE⟩; dsimp only [Blocks.get_here]; t_ct_unfold
      obtain ⟨hok0, hm1⟩ := CtKit.store_region_bits (b := 8) (off := 0) dpos (by decide) (by decide)
        h16 (by fperm hmE : (region out_meta16 16 ⋆ (region buf len.toNat ⋆ R)) mEnd)
      rw [add_ofNat0] at hok0 hm1
      obtain ⟨hok1, hm2⟩ := CtKit.store_region_bits (b := 8) (off := 8) 0#64 (by decide) (by decide)
        h16 hm1
      obtain ⟨hok2, _⟩ := CtKit.store_region_bits (b := 1) (off := 8) dct (by decide) (by decide)
        h16 hm2
      exact ⟨hok0, hok1, hok2, by rw [htrE]; simp [tls13UnpadInnerCtLeak, h0, trPfx, body]⟩
    · rintro B L n ⟨remv, foundv, posv, ctv, ⟨⟩⟩ mL trL hB hL ⟨hn1, hnLe, rfl, hmL, htrL⟩
      dsimp only [Blocks.get_here]; t_ct_unfold; let i := len.toNat - n
      have hiAddN : i + n = len.toNat := Nat.sub_add_cancel hnLe
      have hsubEq : len.toNat - 1 - i = n - 1 := by rw [Nat.sub_right_comm, Nat.sub_sub_self hnLe]
      have hsubLt : len.toNat - 1 - i < len.toNat :=
        hsubEq ▸ Nat.lt_of_lt_of_le (Nat.sub_lt hn1 (by decide)) hnLe
      rw [show BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (len.toNat - 1 - i) by
        rw [hsubEq]; exact HmacHkdf.bv64_sub_nat n 1 hn1 (Nat.lt_of_le_of_lt hnLe len.isLt)]
      obtain ⟨bv, hbv⟩ := CtKit.load_region_bits (b := 1) (off := len.toNat - 1 - i)
        (by decide) hsubLt (Nat.le_of_lt len.isLt)
        (by fperm hmL : (region buf len.toNat ⋆ (region out_meta16 16 ⋆ R)) mL)
      refine ⟨bv, hbv, ?_⟩; dsimp only [CmpOp.evalBits]
      have hsubNeIff : len.toNat - 1 - i ≠ 0 ↔ i + 1 < len.toNat := by
        rw [hsubEq, ← hiAddN, Nat.add_lt_add_iff_left]
        exact ⟨fun h => Nat.lt_of_le_of_ne hn1 (fun e => h (e ▸ rfl)),
          fun h e => Nat.ne_of_gt h (Nat.le_antisymm (Nat.le_of_sub_eq_zero e) hn1)⟩
      rw [show decide (BitVec.ofNat 64 (len.toNat - 1 - i) ≠ 0#64) = decide (i + 1 < len.toNat) by
        rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, ← hsubNeIff]
        exact not_congr (bv_eq_zero_iff (Nat.lt_trans hsubLt len.isLt))]
      refine ⟨fun hmore => ?_, fun hdone => ?_⟩
      · rw [hmore]; have hi1 : i + 1 < len.toNat := of_decide_eq_true hmore
        have hremEq : len.toNat - (i + 1) = n - 1 := by
          rw [← hiAddN, Nat.add_comm i n, Nat.add_comm i 1, Nat.add_sub_add_right]
        refine hL (len.toNat - (i + 1)) _ mL _ (hremEq.symm ▸ Nat.sub_lt hn1 (by decide))
          ⟨Nat.le_sub_of_add_le' hi1, Nat.sub_le _ _, by rw [hsubEq, hremEq], hmL, ?_⟩
        rw [Nat.sub_sub_self (Nat.le_of_lt hi1), htrL]
        simpa [body, List.append_assoc] using doWhileLeak_step trPfx 0 i len.toNat body hi1
      · rw [hdone]; have hi1 : i + 1 = len.toNat :=
          Nat.le_antisymm (hiAddN ▸ Nat.add_le_add_left hn1 i)
            (Nat.le_of_not_lt (of_decide_eq_false hdone))
        refine hB _ mL _ ⟨hmL, ?_⟩; rw [htrL]
        simpa [body, List.append_assoc] using doWhileLeak_last trPfx 0 i len.toNat body hi1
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
    {R : Mem 64 → Prop} {m : Mem 64} (hk : k0.length = 64) (ho : op.length = 64)
    (hi : idg.length = 32) (hm : ((array (t := i32) w HmacHkdf.KList ⋆ region (w + 256) 160 ⋆
      Eq (k0.At (w + 416)) ⋆ Eq (op.At (w + 480)) ⋆ Eq (idg.At (w + 544))) ⋆ R) m) :
    (region w HmacHkdf.hmacWorkBytes ⋆ R) m := by
  have hK : ∀ f, array (t := i32) w HmacHkdf.KList f → region w 256 f := fun _ hf =>
    (show i32.bytes * HmacHkdf.KList.length = 256 by rw [HmacHkdf.KList_length]; rfl) ▸
      array_to_region (t := i32) (by rw [HmacHkdf.KList_length]; decide) hf
  rw [split_work576_ks]; sep_frame hm using [hK, bytes_to_reg hk, bytes_to_reg ho, bytes_to_reg hi]
/-- Alias-tolerant extension of `HmacHkdf.hmacSha256Spec` permitting `key = msg`. -/
public def hmacSha256AliasSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (out, key, klen, msg, mlen, work, ()) m Q X =>
    HmacHkdf.hmacSha256Spec (out, key, klen, msg, mlen, work, ()) m Q X ∨
    (key = msg ∧ klen = mlen ∧ klen.toNat < HmacHkdf.maxMsgBytes ∧
      ∃ (bs : List UInt8) (R : Mem 64 → Prop),
        klen.toNat = bs.length ∧
        (region out 32 ⋆ Eq (bs.At key) ⋆ region work HmacHkdf.hmacWorkBytes ⋆ R) m ∧
        ∀ m', (Eq ((HmacHkdf.hmacSha256 bs bs).At out) ⋆ Eq (bs.At key) ⋆
          Eq ((List.replicate HmacHkdf.hmacWorkBytes 0).At work) ⋆ R) m' → Q (1#64, ()) m')
/-- Alias-tolerant extension of `HmacHkdf.hkdfExtractSpec` permitting `salt = ikm`. -/
public def hkdfExtractAliasSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (prk, salt, slen, ikm, ilen, work, ()) m Q X =>
    HmacHkdf.hkdfExtractSpec (prk, salt, slen, ikm, ilen, work, ()) m Q X ∨
    (salt = ikm ∧ slen = ilen ∧ slen.toNat < HmacHkdf.maxMsgBytes ∧
      ∃ (bs : List UInt8) (R : Mem 64 → Prop),
        slen.toNat = bs.length ∧
        (region prk 32 ⋆ Eq (bs.At salt) ⋆ region work HmacHkdf.hmacWorkBytes ⋆ R) m ∧
        ∀ m', (Eq ((HmacHkdf.hkdfExtract bs bs).At prk) ⋆ Eq (bs.At salt) ⋆
          Eq ((List.replicate HmacHkdf.hmacWorkBytes 0).At work) ⋆ R) m' → Q (1#64, ()) m')
private theorem hmacSha256Alias_wp (Γ : Env)
    (hInitK : HasSpec Γ "sha256_init_k" HmacHkdf.sha256InitKSpec)
    (hInitIv : HasSpec Γ "sha256_init_iv" HmacHkdf.sha256InitIvSpec)
    (hNormK : HasSpec Γ "hmac_norm_key" HmacHkdf.hmacNormKeySpec)
    (hXor : HasSpec Γ "hmac_xor_pad64" HmacHkdf.hmacXorPad64Spec)
    (hUpd : HasSpec Γ "sha256_ctx_update" HmacHkdf.sha256CtxUpdateSpec)
    (hFin : HasSpec Γ "sha256_ctx_final" HmacHkdf.sha256CtxFinalSpec)
    (hOuter : HasSpec Γ "hmac_outer_hash" HmacHkdf.hmacOuterHashSpec)
    (hZero : HasSpec Γ "hmac_memzero" HmacHkdf.hmacMemzeroSpec) :
    ∀ xs m Q X, hmacSha256AliasSpec xs m Q X → Func.wp Γ HmacHkdf.hmacSha256Body xs m Q X := by
  rintro ⟨(out : BitVec 64), (key : BitVec 64), (klen : BitVec 64), (msg : BitVec 64),
    (mlen : BitVec 64), (work : BitVec 64), ⟨⟩⟩ m Q X (hdisj | ⟨rfl, rfl, hok, bs, R, hlen, hm, hQ⟩)
  · exact HmacHkdf.hmacSha256_wp Γ hInitK hInitIv hNormK hXor hUpd hFin hOuter hZero _ m Q X hdisj
  · dsimp only [Func.wp, HmacHkdf.hmacSha256Body]
    have hMaxLt : klen.toNat < (BitVec.ofNat 64 HmacHkdf.maxMsgBytes).toNat := by
      simpa [HmacHkdf.maxMsgBytes] using hok
    rw [split_work576_ks work] at hm
    let k0 := HmacHkdf.hmacNormalizeKey bs; let ipadBs := HmacHkdf.xorPad k0 0x36
    let opadBs := HmacHkdf.xorPad k0 0x5c; let idigBs := HmacHkdf.sha256Digest (ipadBs ++ bs)
    have hk0Len : k0.length = 64 := HmacHkdf.hmacNormalizeKey_length bs
    have hipadLen : ipadBs.length = 64 := by simp [ipadBs, HmacHkdf.xorPad_length, hk0Len]
    have hopadLen : opadBs.length = 64 := by simp [opadBs, HmacHkdf.xorPad_length, hk0Len]
    have hbsBound : bs.length < 2 ^ 60 := hlen ▸ hok
    let Rk := region (work + 256) 160 ⋆ region (work + 416) 64 ⋆ region (work + 480) 64 ⋆
      region (work + 544) 32 ⋆ region out 32 ⋆ Eq (bs.At key) ⋆ R
    sym =>
      fsteps_nogrp
      ftactic =>
        refine HmacHkdf.stepCall (fun () m1 => (array (t := i32) work HmacHkdf.KList ⋆ Rk) m1)
          (hInitK _ m _ X ⟨Rk, by dsimp only [Arg.val]; fperm [Rk] hm, fun _ h => h⟩)
          fun () m1 hm1 => ?_
      fsteps_nogrp
      tactic =>
        dsimp only; let Rn := region (work + 480) 64 ⋆ region (work + 544) 32 ⋆ region out 32 ⋆ R
        refine HmacHkdf.stepCall (fun () m2 => (Eq (k0.At (work + 416)) ⋆ Eq (bs.At key) ⋆
            array (t := i32) work HmacHkdf.KList ⋆ region (work + 256) 160 ⋆ Rn) m2)
          (hNormK _ m1 _ X ⟨bs, Rn, hlen, Nat.lt_trans hbsBound (by decide : 2 ^ 60 < 2 ^ 61),
            by dsimp only [Arg.val]; fperm [Rk, Rn] hm1, fun _ h => h⟩) fun () m2 hm2 => ?_
        let Rx1 := array (t := i32) work HmacHkdf.KList ⋆ region (work + 256) 160 ⋆
          region (work + 544) 32 ⋆ region out 32 ⋆ Eq (bs.At key) ⋆ R
        refine HmacHkdf.stepCall (fun () m3 =>
            (Eq (ipadBs.At (work + 480)) ⋆ Eq (k0.At (work + 416)) ⋆ Rx1) m3)
          (hXor _ m2 _ X ⟨k0, 0x36, Rx1, HmacHkdf.ipadWord64_eq_rep, hk0Len,
            by dsimp only [Arg.val]; fperm [Rn, Rx1] hm2, fun _ h => h⟩) fun () m3 hm3 => ?_
        let Rbase := Eq (k0.At (work + 416)) ⋆ region (work + 544) 32 ⋆ region out 32 ⋆ R
        refine HmacHkdf.stepInitCtx_wp hInitIv (Eq (ipadBs.At (work + 480)) ⋆ Eq (bs.At key) ⋆
            array (t := i32) work HmacHkdf.KList ⋆ Rbase) (by fperm [Rx1, Rbase] hm3)
          fun m4 hm4 => ?_
        refine HmacHkdf.stepUpdate_wp hUpd [] ipadBs 64 (Eq (bs.At key) ⋆ Rbase) rfl rfl
          (by rw [hipadLen]; exact Nat.le_refl _) (by rw [hipadLen]; decide) (by decide)
          (by fperm hm4) fun m5 hm5 => ?_
        rw [List.nil_append, List.take_of_length_le (by rw [hipadLen]; exact Nat.le_refl _)] at hm5
        have h64bs61 : 64 + bs.length < 2 ^ 61 :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left hbsBound 64) (by decide)
        refine HmacHkdf.stepUpdate_wp hUpd ipadBs bs bs.length (Eq (ipadBs.At (work + 480)) ⋆ Rbase)
          (by dsimp [Arg.val]; rw [hipadLen]) (by dsimp [Arg.val]; exact hlen) (Nat.le_refl _)
          (Nat.le_of_lt (Nat.lt_trans hbsBound (by decide))) (by rw [hipadLen]; exact h64bs61)
          (by fperm hm5) fun m6 hm6 => ?_; rw [List.take_of_length_le (Nat.le_refl _)] at hm6
        let Rf := Eq (ipadBs.At (work + 480)) ⋆ Eq (bs.At key) ⋆ Eq (k0.At (work + 416)) ⋆
          region out 32 ⋆ R
        refine HmacHkdf.stepFinal_wp hFin (ipadBs ++ bs) Rf
          (by dsimp [Arg.val]; rw [List.length_append, hipadLen, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (Nat.lt_trans h64bs61 (by decide))])
          (by rw [List.length_append, hipadLen]; exact h64bs61) (by fperm [Rbase, Rf] hm6)
          fun m7 hm7 => ?_
        let Rx2 := Eq (idigBs.At (work + 544)) ⋆ region (work + 256) 160 ⋆
          array (t := i32) work HmacHkdf.KList ⋆ region out 32 ⋆ Eq (bs.At key) ⋆ R
        refine HmacHkdf.stepCall (fun () m8 =>
            (Eq (opadBs.At (work + 480)) ⋆ Eq (k0.At (work + 416)) ⋆ Rx2) m8)
          (hXor _ m7 _ X ⟨k0, 0x5c, Rx2, HmacHkdf.opadWord64_eq_rep, hk0Len, by
            dsimp only [Arg.val]; sep_frame [Rf, Rx2] hm7 using [bytes_to_reg hipadLen],
            fun _ h => h⟩) fun () m8 hm8 => ?_
        let Ro := Eq (k0.At (work + 416)) ⋆ Eq (bs.At key) ⋆ R
        refine HmacHkdf.stepCall (fun () m9 => (Eq ((HmacHkdf.hmacSha256 bs bs).At out) ⋆
            Eq (opadBs.At (work + 480)) ⋆ Eq (idigBs.At (work + 544)) ⋆
            array (t := i32) work HmacHkdf.KList ⋆ region (work + 256) 160 ⋆ Ro) m9)
          (hOuter _ m8 _ X ⟨opadBs, idigBs, Ro, hopadLen, HmacHkdf.sha256Digest_length _,
            by dsimp only [Arg.val]; fperm [Rx2, Ro] hm8, fun _ h => h⟩) fun () m9 hm9 => ?_
        refine HmacHkdf.stepMemzero_wp hZero (n := HmacHkdf.hmacWorkBytes) rfl
          (collapse_work576_ks (R := Eq ((HmacHkdf.hmacSha256 bs bs).At out) ⋆ Eq (bs.At key) ⋆ R)
            hk0Len hopadLen (HmacHkdf.sha256Digest_length (ipadBs ++ bs)) (by fperm [Ro] hm9))
          fun m10 hm10 => ?_; rw [wp_ret]; exact hQ m10 (by fperm hm10)
private theorem hkdfExtractAlias_wp (Γ : Env)
    (hHmac : HasSpec Γ "hmac_sha256" hmacSha256AliasSpec) :
    ∀ xs m Q X, hkdfExtractAliasSpec xs m Q X → Func.wp Γ HmacHkdf.hkdfExtractBody xs m Q X := by
  rintro ⟨(prk : BitVec 64), (salt : BitVec 64), (slen : BitVec 64), (ikm : BitVec 64),
    (ilen : BitVec 64), (work : BitVec 64), ⟨⟩⟩ m Q X
    (hdisj | ⟨rfl, rfl, hok, bs, R, hlen, hm, hQ⟩)
  · exact HmacHkdf.hkdfExtract_wp Γ (fun xs m Q X h => hHmac xs m Q X (Or.inl h)) _ m Q X hdisj
  · dsimp only [Func.wp, HmacHkdf.hkdfExtractBody]
    refine HmacHkdf.stepCall Q (hHmac _ m Q X (Or.inr ⟨rfl, rfl, hok, bs, R, hlen, hm,
      fun m' hm' => hQ m' (by rwa [HmacHkdf.hkdfExtract_eq_hmacSha256])⟩))
      (fun ⟨_, ⟨⟩⟩ _ hm' => by rw [wp_ret]; exact hm')
/-! ### 3A. `tls13_derive_secret_sha256` & `tls13_derive_key_iv_aes128` -/
/-- Functional contract for `tls13_derive_secret_sha256`. -/
public def tls13DeriveSecret256Spec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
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
  have h := region_split (a := p) (n1 := encLen) (n2 := 520 - encLen)
    (by rw [Nat.add_sub_of_le hle]; decide)
  rwa [Nat.add_sub_of_le hle] at h
private theorem tls13DeriveSecret256_wp (Γ : Env)
    (hEnc : HasSpec Γ "tls13_encode_hkdf_label" tls13EncodeHkdfLabelSpec)
    (hExp : HasSpec Γ "hkdf_expand_sha256" HmacHkdf.hkdfExpandSpec)
    (hZero : HasSpec Γ "hmac_memzero" HmacHkdf.hmacMemzeroSpec) :
    ∀ xs m Q X, tls13DeriveSecret256Spec xs m Q X →
      Func.wp Γ tls13DeriveSecret256Fn.body xs m Q X := by
  rintro ⟨(out_ws : BitVec 64), (secret : BitVec 64), (label : BitVec 64),
    (label_len : BitVec 64), (thash : BitVec 64), (thash_len : BitVec 64), ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, tls13DeriveSecret256Fn, tls13DeriveSecretBody, callHkdfExpandK,
    callHashMemzeroK, tls13DeriveSecret256Spec] at hspec ⊢
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2]
  by_cases hok : label_len.toNat ≤ 249 ∧ thash_len.toNat ≤ 255
  · rw [ite_eq_left hok] at hspec
    rcases hspec with ⟨secBs, lblBs, thBs, R, hsecLen, hllen, htlen, hm, hQ⟩
    let encLen := 10 + lblBs.length + thBs.length
    have hencLe : encLen ≤ 520 := Nat.le_trans
      (Nat.add_le_add (Nat.add_le_add_left (hllen ▸ hok.1) 10) (htlen ▸ hok.2)) (by decide)
    have hencLt64 : encLen < 2 ^ 64 := lt64 hencLe (by decide)
    have hencNz : BitVec.ofNat 64 encLen ≠ 0#64 := fun hz =>
      Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 10)
        (Nat.le_trans (Nat.le_add_right 10 lblBs.length) (Nat.le_add_right _ thBs.length)))
        ((bv_eq_zero_iff hencLt64).mp hz)
    have hencToNat : (BitVec.ofNat 64 encLen).toNat = encLen := bv64_ofNat_toNat_lt hencLt64
    rw [show region out_ws tls13DeriveSecret256WorkBytes = (region out_ws 712 ⋆
        region (out_ws + 712#64) encLen ⋆ region (out_ws + 712#64 + BitVec.ofNat 64 encLen)
          (520 - encLen)) by
      change region out_ws (712 + 520) = _
      rw [region_split (by decide), tls13DeriveSecret256_split520 _ hencLe]
      simp only [sep_assoc]] at hm
    let enc := CbsCbb.encodeHkdfLabel 32 lblBs thBs
    have hencL : enc.length = encLen := encodeHkdfLabel_length 32 lblBs thBs
    let Renc := region out_ws 712 ⋆
      region (out_ws + 712#64 + BitVec.ofNat 64 encLen) (520 - encLen) ⋆ Eq (secBs.At secret) ⋆ R
    refine HmacHkdf.stepCall (fun (r, ()) m1 => r = BitVec.ofNat 64 encLen ∧
        (Eq (enc.At (out_ws + 712#64)) ⋆ Eq (lblBs.At label) ⋆ Eq (thBs.At thash) ⋆ Renc) m1)
      (hEnc _ m _ X (by dsimp only [tls13EncodeHkdfLabelSpec, vals, Arg.val]
                        rw [ite_eq_left ⟨by decide, hok.1, hok.2⟩]
                        exact ⟨lblBs, thBs, Renc, hllen, htlen,
                          by fperm [Renc, encLen, bytes] hm, fun _ h => ⟨rfl, h⟩⟩))
      fun ⟨r, ⟨⟩⟩ m1 ⟨hr, hm1⟩ => ?_; subst hr
    rw [wp_let]; dsimp only [Op.wp, OpCode.wp, CmpOp.evalBits, vals, Arg.val, liftCmp]
    refine wp_jnz_t (decide_eq_true hencNz) ?_
    let Rexp := region (out_ws + 712#64 + BitVec.ofNat 64 encLen) (520 - encLen) ⋆
      Eq (lblBs.At label) ⋆ Eq (thBs.At thash) ⋆ R
    refine HmacHkdf.stepCall (fun (ok, ()) m2 => ok = 1#64 ∧
        (Eq ((deriveSecret .sha256 secBs lblBs thBs).At out_ws) ⋆
          Eq ((List.replicate HmacHkdf.hkdfExpandWorkBytes 0).At (out_ws + 32#64)) ⋆
          Eq (secBs.At secret) ⋆ Eq (enc.At (out_ws + 712#64)) ⋆ Rexp) m2)
      (hExp _ m1 _ X (by
        dsimp only [HmacHkdf.hkdfExpandSpec, vals, Arg.val]
        rw [ite_eq_left ⟨by decide, by decide, by decide,
          by rw [hencToNat]; exact Nat.lt_of_le_of_lt hencLe (by decide)⟩]
        exact ⟨secBs, enc, Rexp, hsecLen.symm, hencToNat.trans hencL.symm,
          by rw [show (32#64 : BitVec 64).toNat + HmacHkdf.hkdfExpandWorkBytes = 712 from rfl]
             fperm [Renc, Rexp, bytes] hm1, fun _ h => ⟨rfl, h⟩⟩))
      fun ⟨ok, ⟨⟩⟩ m2 ⟨hok1, hm2⟩ => ?_; subst hok1
    refine HmacHkdf.stepMemzero_wp hZero hencToNat
      (sep_mono (bytes_to_reg hencL) (by fperm [Rexp] hm2 : (Eq (enc.At (out_ws + 712#64)) ⋆ _) m2))
      fun m3 hm3 => ?_; rw [wp_ret]; refine hQ m3 ?_
    dsimp only [lift2] at hm3
    rw [show region (out_ws + 32#64) (tls13DeriveSecret256WorkBytes - 32) =
        (region (out_ws + 32#64) 680 ⋆ region (out_ws + 712#64) encLen ⋆
         region (out_ws + 712#64 + BitVec.ofNat 64 encLen) (520 - encLen)) by
      change region (out_ws + 32#64) (680 + 520) = _
      rw [region_split (by decide), show out_ws + 32#64 + 680#64 = out_ws + 712#64 by
        rw [BitVec.add_assoc]; rfl, tls13DeriveSecret256_split520 _ hencLe]; simp only [sep_assoc]]
    sep_frame [HmacHkdf.hkdfExpandWorkBytes] hm3 using [rep0_to_reg, rep0_to_reg]
  · rw [ite_eq_right hok] at hspec
    refine HmacHkdf.stepCall (fun (r, ()) m1 => r = 0#64 ∧ m1 = m)
      (hEnc _ m _ X (by dsimp only [tls13EncodeHkdfLabelSpec, vals, Arg.val]
                        rw [ite_eq_right (fun h => hok ⟨h.2.1, h.2.2⟩)]; exact ⟨rfl, rfl⟩))
      fun ⟨r, ⟨⟩⟩ m1 ⟨hr0, hm1⟩ => by
        subst hr0 hm1
        rw [wp_let]; dsimp only [Op.wp, OpCode.wp, CmpOp.evalBits, vals, Arg.val, liftCmp]
        exact wp_jnz_f (by decide) (by rw [wp_ret]; exact hspec)
/-- Functional contract for `tls13_derive_key_iv_aes128`. -/
public def tls13DeriveKeyIv256Spec : Spec [i64, i64] [i64] :=
  fun (out_ws, traffic, ()) m Q _ =>
    ∃ (trBs : List UInt8) (R : Mem 64 → Prop), trBs.length = 32 ∧
      (region out_ws tls13DeriveKeyIv256WorkBytes ⋆ Eq (trBs.At traffic) ⋆ R) m ∧
      let tk := deriveTrafficKeys .aes128GcmSha256 trBs
      ∀ m', (Eq ((tk.key ++ tk.iv).At out_ws) ⋆
        region (out_ws + 28#64) (tls13DeriveKeyIv256WorkBytes - 28) ⋆
        Eq (trBs.At traffic) ⋆ R) m' → Q (1#64, ()) m'
private theorem tls13DeriveKeyIv256_wp (Γ : Env)
    (hEnc : HasSpec Γ "tls13_encode_hkdf_label" tls13EncodeHkdfLabelSpec)
    (hExp : HasSpec Γ "hkdf_expand_sha256" HmacHkdf.hkdfExpandSpec)
    (hZero : HasSpec Γ "hmac_memzero" HmacHkdf.hmacMemzeroSpec) :
    ∀ xs m Q X, tls13DeriveKeyIv256Spec xs m Q X →
      Func.wp Γ tls13DeriveKeyIv256Fn.body xs m Q X := by
  rintro ⟨(out_ws : BitVec 64), (traffic : BitVec 64), ⟨⟩⟩ m Q X ⟨trBs, R, htrLen, hm, hQ⟩
  dsimp only [Func.wp, tls13DeriveKeyIv256Fn, tls13DeriveKeyIvBody, callHkdfExpandK,
    callHashMemzeroK]; simp only [Bool.false_eq_true, ↓reduceIte]
  obtain ⟨lbl_buf, hlblDef⟩ : ∃ x, x = out_ws + 720#64 := ⟨_, rfl⟩
  obtain ⟨str_buf, hstrDef⟩ : ∃ x, x = lbl_buf + 32#64 := ⟨_, rfl⟩
  rw [show region out_ws tls13DeriveKeyIv256WorkBytes =
      (region out_ws 720 ⋆ region lbl_buf 32 ⋆ region str_buf 8 ⋆ region (lbl_buf + 40#64) 8) by
    rw [show tls13DeriveKeyIv256WorkBytes = 720 + (32 + (8 + 8)) from rfl,
      region_split (by decide), region_split (by decide), region_split (by decide),
      hlblDef, hstrDef, hlblDef]
    simp only [HmacHkdf.bv_add_ofNat_add, Nat.reduceAdd, sep_assoc]] at hm
  let Rtail := region (lbl_buf + 40#64) 8 ⋆ R
  have hlbl13 := region_split (a := lbl_buf) (n1 := 13) (n2 := 19) (by decide)
  have hstr35 := region_split (a := str_buf) (n1 := 3) (n2 := 5) (by decide)
  have hlkLen : labelKey.length = 3 := by decide
  have hliLen : labelIv.length = 2 := by decide
  rw [hstr35] at hm
  refine wp_step_copy _ _ (wp_step_copy _ _ (wp_step_add _ _ _ (wp_step_add _ _ _
    (wp_step_add _ _ _ (wp_step_copy _ _ (wp_step_copy _ _ (wp_step_copy _ _
      (wp_step_copy _ _ (wp_step_copy _ _ ?_)))))))))
  dsimp only [Arg.val]
  rw [show out_ws + 720#64 = lbl_buf from hlblDef.symm,
    show lbl_buf + (32 : BitVec 64) = str_buf from hstrDef.symm]
  refine storeBytesAtK_wp 0 labelKey (by rw [hlkLen]; decide)
    (by rw [hlkLen, add_ofNat0]; fperm [bytes] hm) fun m1 hm1 => ?_
  rw [add_ofNat0, hlbl13] at hm1
  let encK := CbsCbb.encodeHkdfLabel 16 labelKey []
  have hencKL : encK.length = 13 := by rw [encodeHkdfLabel_length, hlkLen]; rfl
  let R1 := region out_ws 720 ⋆ region (lbl_buf + 13#64) 19 ⋆ region (str_buf + 3#64) 5 ⋆
    Eq (trBs.At traffic) ⋆ Rtail
  refine HmacHkdf.stepCall (fun (r, ()) m2 => r = 13#64 ∧
      (Eq (encK.At lbl_buf) ⋆ Eq (labelKey.At str_buf) ⋆ Eq (([] : List UInt8).At str_buf) ⋆ R1) m2)
    (hEnc _ m1 _ X (by dsimp only [tls13EncodeHkdfLabelSpec, vals, Arg.val]
                       rw [ite_eq_left (by decide)]
                       refine ⟨labelKey, [], R1, hlkLen.symm, rfl, ?_, fun _ h => ⟨rfl, h⟩⟩
                       rw [← eq_nil_At str_buf, hlkLen]; fperm [R1, Rtail, bytes] hm1))
    fun ⟨r, ⟨⟩⟩ m2 ⟨hr, hm2⟩ => ?_; subst hr; rw [← eq_nil_At str_buf] at hm2
  let tk := deriveTrafficKeys .aes128GcmSha256 trBs
  let R2 := region (out_ws + 696#64) 24 ⋆ region (lbl_buf + 13#64) 19 ⋆
    Eq (labelKey.At str_buf) ⋆ region (str_buf + 3#64) 5 ⋆ Rtail
  refine HmacHkdf.stepCall (fun (ok1, ()) m3 => ok1 = 1#64 ∧ (Eq (tk.key.At out_ws) ⋆
      Eq ((List.replicate 680 0).At (out_ws + 16#64)) ⋆ Eq (trBs.At traffic) ⋆
      Eq (encK.At lbl_buf) ⋆ R2) m3)
    (hExp _ m2 _ X (by
      dsimp only [HmacHkdf.hkdfExpandSpec, vals, Arg.val]; rw [ite_eq_left (by decide)]
      refine ⟨trBs, encK, R2, htrLen.symm, by rw [hencKL]; rfl, ?_, fun _ h => ⟨rfl, h⟩⟩
      dsimp only [R1] at hm2
      rw [region_split (a := out_ws) (n1 := 696) (n2 := 24) (by decide)] at hm2; fperm [R2] hm2))
    fun ⟨ok1, ⟨⟩⟩ m3 ⟨hok1, hm3⟩ => ?_; subst hok1
  let R3a := Eq (tk.key.At out_ws) ⋆ Eq ((List.replicate 680 0).At (out_ws + 16#64)) ⋆
    Eq (trBs.At traffic) ⋆ region (out_ws + 696#64) 24 ⋆ Rtail
  have hm3S : (region str_buf 8 ⋆
      (Eq (encK.At lbl_buf) ⋆ region (lbl_buf + 13#64) 19 ⋆ R3a)) m3 := by
    rw [hstr35]; sep_frame [R2, R3a] hm3 using [bytes_to_reg hlkLen]
  rw [region_split (a := str_buf) (n1 := 2) (n2 := 6) (by decide)] at hm3S
  refine storeBytesAtK_wp 0 labelIv (by rw [hliLen]; decide)
    (by rw [hliLen, add_ofNat0]; fperm hm3S) fun m4 hm4 => ?_; rw [add_ofNat0] at hm4
  have hm4L32 : (region lbl_buf 32 ⋆ (Eq (labelIv.At str_buf) ⋆ region (str_buf + 2#64) 6 ⋆ R3a))
      m4 := by rw [hlbl13]; sep_frame hm4 using [bytes_to_reg hencKL]
  rw [region_split (a := lbl_buf) (n1 := 12) (n2 := 20) (by decide)] at hm4L32
  let encI := CbsCbb.encodeHkdfLabel 12 labelIv []
  have hencIL : encI.length = 12 := by rw [encodeHkdfLabel_length, hliLen]; rfl
  let R3 := region (lbl_buf + 12#64) 20 ⋆ region (str_buf + 2#64) 6 ⋆ R3a
  refine HmacHkdf.stepCall (fun (r, ()) m5 => r = 12#64 ∧
      (Eq (encI.At lbl_buf) ⋆ Eq (labelIv.At str_buf) ⋆ Eq (([] : List UInt8).At str_buf) ⋆ R3) m5)
    (hEnc _ m4 _ X (by dsimp only [tls13EncodeHkdfLabelSpec, vals, Arg.val]
                       rw [ite_eq_left (by decide)]
                       refine ⟨labelIv, [], R3, hliLen.symm, rfl, ?_, fun _ h => ⟨rfl, h⟩⟩
                       rw [← eq_nil_At str_buf, hliLen]; fperm [R3] hm4L32))
    fun ⟨r, ⟨⟩⟩ m5 ⟨hr, hm5⟩ => ?_; subst hr; rw [← eq_nil_At str_buf] at hm5
  let R4a := Eq (labelIv.At str_buf) ⋆ region (lbl_buf + 12#64) 20 ⋆ region (str_buf + 2#64) 6 ⋆
    Eq (tk.key.At out_ws) ⋆ Rtail
  have hm5W704 : (region (out_ws + 16#64) 704 ⋆
      (Eq (encI.At lbl_buf) ⋆ Eq (trBs.At traffic) ⋆ R4a)) m5 := by
    rw [rpeel 16 680 696 24 rfl rfl (by decide)]; sep_frame [R3, R3a, R4a] hm5 using [rep0_to_reg]
  rw [rpeel 16 692 708 12 rfl rfl (by decide)] at hm5W704
  let R4 := region (out_ws + 708#64) 12 ⋆ R4a
  refine HmacHkdf.stepCall (fun (ok2, ()) m6 => ok2 = 1#64 ∧ (Eq (tk.iv.At (out_ws + 16#64)) ⋆
      Eq ((List.replicate 680 0).At (out_ws + 16#64 + 12#64)) ⋆ Eq (trBs.At traffic) ⋆
      Eq (encI.At lbl_buf) ⋆ R4) m6)
    (hExp _ m5 _ X (by dsimp only [HmacHkdf.hkdfExpandSpec, vals, Arg.val]
                       rw [ite_eq_left (by decide)]
                       exact ⟨trBs, encI, R4, htrLen.symm, by rw [hencIL]; rfl,
                         by fperm [R4] hm5W704, fun _ h => ⟨rfl, h⟩⟩))
    fun ⟨ok2, ⟨⟩⟩ m6 ⟨hok2, hm6⟩ => ?_; subst hok2
  refine HmacHkdf.stepMemzero_wp hZero (n := 40) rfl (show (region lbl_buf 40 ⋆
      (Eq (tk.iv.At (out_ws + 16#64)) ⋆ Eq ((List.replicate 680 0).At (out_ws + 16#64 + 12#64)) ⋆
        Eq (trBs.At traffic) ⋆ region (out_ws + 708#64) 12 ⋆ Eq (tk.key.At out_ws) ⋆ Rtail)) m6 by
    rw [show region lbl_buf 40 = (region lbl_buf 12 ⋆ region (lbl_buf + 12#64) 20 ⋆
        region str_buf 2 ⋆ region (str_buf + 2#64) 6) by
      rw [show (40 : Nat) = 12 + (20 + (2 + 6)) from rfl, region_split (by decide),
        region_split (by decide), region_split (by decide), hstrDef]
      simp only [HmacHkdf.bv_add_ofNat_add, Nat.reduceAdd, sep_assoc]]
    sep_frame [R4, R4a] hm6 using [bytes_to_reg hencIL, bytes_to_reg hliLen]) fun m7 hm7 => ?_
  have hlen := deriveTrafficKeys_lengths .aes128GcmSha256 trBs
  dsimp only [Tls13Cipher.keyLen, Tls13Cipher.ivLen] at hlen
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp_and, vals, Arg.val, lift2]; rw [wp_ret, and11]
  refine hQ m7 ?_
  rw [show region (out_ws + 28#64) (tls13DeriveKeyIv256WorkBytes - 28) =
      (region (out_ws + 16#64 + 12#64) 680 ⋆ region (out_ws + 708#64) 12 ⋆ region lbl_buf 40 ⋆
       region (lbl_buf + 40#64) 8) by
    rw [show tls13DeriveKeyIv256WorkBytes - 28 = 680 + (12 + (40 + 8)) from rfl,
      region_split (by decide), region_split (by decide), region_split (by decide), hlblDef]
    simp only [HmacHkdf.bv_add_ofNat_add, Nat.reduceAdd, sep_assoc],
    ← eq_append_off hlen.1 (by rw [hlen.1, hlen.2]; decide)]
  sep_frame [Rtail, bytes] hm7 using [rep0_to_reg, rep0_to_reg]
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
    region_split (by decide), HmacHkdf.bv_add_ofNat_add]; simp only [Nat.reduceAdd]; sep_perm
private theorem collapse_tmp1408_ext {tmpWork : BitVec 64} {prkBs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hp : prkBs.length = 32)
    (hm : ((Eq (prkBs.At tmpWork) ⋆
      Eq ((List.replicate HmacHkdf.hmacWorkBytes 0).At (tmpWork + 32#64)) ⋆
      region (tmpWork + 608#64) 800) ⋆ R) m) : (region tmpWork 1408 ⋆ R) m := by
  rw [split_tmp1408_ext tmpWork]; sep_frame hm using [bytes_to_reg hp, rep0_to_reg]
private theorem extractSlotK256_core_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hExt : HasSpec Γ "hkdf_extract_sha256" hkdfExtractAliasSpec)
    (hCopy : HasSpec Γ "hmac_copy_bytes" HmacHkdf.hmacCopyBytesSpec)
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
  dsimp only [extractSlotK, callHkdfExtractK, callHashCopyK]
  simp only [Bool.false_eq_true, ↓reduceIte]; rw [split_tmp1408_ext tmpWork] at hm
  let R1 := region (outBase + BitVec.ofNat 64 outOff) 32 ⋆ region (tmpWork + 608#64) 800 ⋆ R
  refine wp_step_copy _ _ (wp_step_copy _ _ (wp_step_add _ _ _ ?_)); dsimp only [Arg.val]
  refine HmacHkdf.stepCall (fun (r, ()) m1 => r = 1#64 ∧ (Eq (prkBs.At tmpWork) ⋆
      Eq ((List.replicate HmacHkdf.hmacWorkBytes 0).At (tmpWork + 32#64)) ⋆ R1) m1)
    (hExt _ m _ X (hCall R1 (by fperm hm) rfl)) fun ⟨r, ⟨⟩⟩ m1 ⟨hr, hm1⟩ => ?_; subst hr
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2]
  refine HmacHkdf.stepCopy_wp hCopy (n := 32) rfl (by rw [hprkLen]; exact Nat.le_refl _)
    (by rw [hprkLen]; decide) (by fperm [R1] hm1) fun m2 hm2 => ?_
  rw [List.take_of_length_le (by rw [hprkLen]; exact Nat.le_refl _)] at hm2
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp_and, vals, Arg.val, lift2]
  rw [show (1#64 : BitVec 64) &&& 1#64 = 1#64 from rfl]
  exact hk m2 (by fperm [bytes] (collapse_tmp1408_ext (tmpWork := tmpWork)
    (R := Eq (prkBs.At (outBase + BitVec.ofNat 64 outOff)) ⋆ R) hprkLen (by fperm [bytes] hm2)))
private theorem extractSlotK256_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hExt : HasSpec Γ "hkdf_extract_sha256" hkdfExtractAliasSpec)
    (hCopy : HasSpec Γ "hmac_copy_bytes" HmacHkdf.hmacCopyBytesSpec)
    {outBase tmpWork salt ikm : BitVec 64} {outOff : Nat} {sbs ibs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} {k : BitVec 64 → Expr Val Cont rs}
    (hsLen : sbs.length = 32) (hiLen : ibs.length = 32)
    (hm : (region (outBase + BitVec.ofNat 64 outOff) 32 ⋆ region tmpWork 1408 ⋆
      Eq (sbs.At salt) ⋆ Eq (ibs.At ikm) ⋆ R) m)
    (hk : ∀ m', (Eq ((HmacHkdf.hkdfExtract sbs ibs).At (outBase + BitVec.ofNat 64 outOff)) ⋆
      region tmpWork 1408 ⋆ Eq (sbs.At salt) ⋆ Eq (ibs.At ikm) ⋆ R) m' → wp Γ Q X (k 1#64) m') :
    wp Γ Q X (extractSlotK false outBase tmpWork salt ikm 1#64 outOff 32 k) m :=
  extractSlotK256_core_wp (R := Eq (sbs.At salt) ⋆ Eq (ibs.At ikm) ⋆ R) hExt hCopy
    (HmacHkdf.hkdfExtract_length sbs ibs)
    (fun R1 hm1 hR1 => Or.inl (by
      dsimp only [HmacHkdf.hkdfExtractSpec]; rw [ite_eq_left (by decide)]
      let Rext := region (outBase + BitVec.ofNat 64 outOff) 32 ⋆ region (tmpWork + 608#64) 800 ⋆ R
      exact ⟨sbs, ibs, Rext, hsLen.symm, hiLen.symm, by fperm [Rext] hm1,
        fun _ h => ⟨rfl, by rw [hR1]; fperm [Rext] h⟩⟩))
    (by fperm hm) (fun m' hm' => hk m' (by fperm hm'))
private theorem deriveSecretSlotK256_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hDer : HasSpec Γ "tls13_derive_secret_sha256" tls13DeriveSecret256Spec)
    (hCopy : HasSpec Γ "hmac_copy_bytes" HmacHkdf.hmacCopyBytesSpec)
    {outBase tmpWork lblStr secret thash : BitVec 64} {outOff rem nextOff nextRem thashLen : Nat}
    {label secBs thBs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : BitVec 64 → Expr Val Cont rs}
    (ho : outOff + 32 = nextOff) (hr : 32 + nextRem = rem) (hfit : rem ≤ 2 ^ 64)
    (hLblLe : label.length ≤ 64) (hSecLen : secBs.length = 32)
    (hThLen : thBs.length = thashLen) (hThLe : thashLen ≤ 255)
    (hm : (region (outBase + BitVec.ofNat 64 outOff) rem ⋆ region tmpWork 1408 ⋆
      region lblStr 64 ⋆ Eq (secBs.At secret) ⋆ Eq (thBs.At thash) ⋆ R) m)
    (hk : ∀ m',
      (Eq ((deriveSecret .sha256 secBs label thBs).At (outBase + BitVec.ofNat 64 outOff)) ⋆
        region (outBase + BitVec.ofNat 64 nextOff) nextRem ⋆ region tmpWork 1408 ⋆
        region lblStr 64 ⋆ Eq (secBs.At secret) ⋆ Eq (thBs.At thash) ⋆ R) m' →
        wp Γ Q X (k 1#64) m') :
    wp Γ Q X (deriveSecretSlotK false outBase tmpWork lblStr secret thash 1#64
      outOff label thashLen k) m := by
  dsimp only [deriveSecretSlotK, callDeriveSecretK, callHashCopyK]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [rpeel outOff 32 nextOff nextRem ho hr hfit] at hm
  have hspLbl : region lblStr 64 = (region lblStr label.length ⋆
      region (lblStr + BitVec.ofNat 64 label.length) (64 - label.length)) := by
    have h := region_split (a := lblStr) (n1 := label.length) (n2 := 64 - label.length)
      (by rw [Nat.add_sub_of_le hLblLe]; decide)
    rwa [Nat.add_sub_of_le hLblLe] at h
  rw [hspLbl, region_split (a := tmpWork) (n1 := 1232) (n2 := 176) (by decide)] at hm
  refine storeBytesAtK_wp 0 label (le64 hLblLe (by decide))
    (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
        change (region lblStr label.length ⋆ _) m; fperm [tls13DeriveSecret256WorkBytes] hm)
    fun m1 hm1 => ?_; rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hm1
  let R1 := region (lblStr + BitVec.ofNat 64 label.length) (64 - label.length) ⋆
    region (outBase + BitVec.ofNat 64 outOff) 32 ⋆
    region (outBase + BitVec.ofNat 64 nextOff) nextRem ⋆ region (tmpWork + 1232#64) 176 ⋆ R
  have hdsLen := deriveSecret_length .sha256 secBs label thBs
  refine wp_step_copy _ _ (wp_step_copy _ _ (wp_step_copy _ _ ?_)); dsimp only [Arg.val]
  refine HmacHkdf.stepCall (fun (r, ()) m2 => r = 1#64 ∧
      (Eq ((deriveSecret .sha256 secBs label thBs).At tmpWork) ⋆
        region (tmpWork + 32#64) (tls13DeriveSecret256WorkBytes - 32) ⋆
        Eq (secBs.At secret) ⋆ Eq (label.At lblStr) ⋆ Eq (thBs.At thash) ⋆ R1) m2)
    (hDer _ m1 _ X (by
      dsimp only [tls13DeriveSecret256Spec, vals, Arg.val]
      have hlBv := bv64_ofNat_toNat_lt (lt64 hLblLe (by decide))
      have htBv := bv64_ofNat_toNat_lt (lt64 hThLe (by decide))
      rw [ite_eq_left ⟨hlBv.symm ▸ Nat.le_trans hLblLe (by decide), htBv.symm ▸ hThLe⟩]
      exact ⟨secBs, label, thBs, R1, hSecLen, hlBv, htBv.trans hThLen.symm,
        by fperm [R1, tls13DeriveSecret256WorkBytes] hm1, fun _ h => ⟨rfl, h⟩⟩))
    fun ⟨r, ⟨⟩⟩ m2 ⟨hr, hm2⟩ => ?_; subst hr
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2]
  refine HmacHkdf.stepCopy_wp hCopy (n := 32) rfl (by rw [hdsLen]; exact Nat.le_refl _)
    (by rw [hdsLen]; decide) (by fperm [R1] hm2) fun m3 hm3 => ?_
  rw [List.take_of_length_le (by rw [hdsLen]; exact Nat.le_refl _)] at hm3
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp_and, vals, Arg.val, lift2]
  rw [show (1#64 : BitVec 64) &&& 1#64 = 1#64 from rfl]; refine hk m3 ?_
  rw [show region tmpWork 1408 =
      (region tmpWork 32 ⋆ region (tmpWork + 32#64) 1200 ⋆ region (tmpWork + 1232#64) 176) by
    rw [show (1408 : Nat) = 32 + (1200 + 176) from rfl, region_split (by decide),
      region_split (by decide), HmacHkdf.bv_add_ofNat_add]; simp only [Nat.reduceAdd]; sep_perm,
    hspLbl]
  sep_frame [bytes, tls13DeriveSecret256WorkBytes] hm3 using
    [bytes_to_reg (n := 32) hdsLen, bytes_to_reg (rfl : label.length = label.length)]
private theorem deriveKeyIvSlotK256_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hKv : HasSpec Γ "tls13_derive_key_iv_aes128" tls13DeriveKeyIv256Spec)
    (hCopy : HasSpec Γ "hmac_copy_bytes" HmacHkdf.hmacCopyBytesSpec)
    {outBase tmpWork : BitVec 64} {outOff rem nextOff nextRem trOff : Nat} {trBs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} {k : BitVec 64 → Expr Val Cont rs}
    (ho : outOff + 28 = nextOff) (hr : 28 + nextRem = rem) (hfit : rem ≤ 2 ^ 64)
    (htrLen : trBs.length = 32)
    (hm : (region (outBase + BitVec.ofNat 64 outOff) rem ⋆ region tmpWork 1408 ⋆
      Eq (trBs.At (outBase + BitVec.ofNat 64 trOff)) ⋆ R) m)
    (hk : let tk := deriveTrafficKeys .aes128GcmSha256 trBs
      ∀ m', (Eq ((tk.key ++ tk.iv).At (outBase + BitVec.ofNat 64 outOff)) ⋆
        region (outBase + BitVec.ofNat 64 nextOff) nextRem ⋆ region tmpWork 1408 ⋆
        Eq (trBs.At (outBase + BitVec.ofNat 64 trOff)) ⋆ R) m' → wp Γ Q X (k 1#64) m') :
    wp Γ Q X (deriveKeyIvSlotK false outBase tmpWork 1#64 outOff trOff k) m := by
  dsimp only [deriveKeyIvSlotK, callDeriveKeyIvK, callHashCopyK]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [rpeel outOff 28 nextOff nextRem ho hr hfit,
    region_split (a := tmpWork) (n1 := 768) (n2 := 640) (by decide)] at hm
  let tk := deriveTrafficKeys .aes128GcmSha256 trBs
  have htkL : (tk.key ++ tk.iv).length = 28 := by
    rcases deriveTrafficKeys_lengths .aes128GcmSha256 trBs with ⟨h1, h2⟩
    dsimp only [tk]; rw [List.length_append, h1, h2]; rfl
  let R1 := region (outBase + BitVec.ofNat 64 outOff) 28 ⋆
    region (outBase + BitVec.ofNat 64 nextOff) nextRem ⋆ region (tmpWork + 768#64) 640 ⋆ R
  refine wp_step_copy _ _ (wp_step_add _ _ _ ?_); dsimp only [Arg.val]
  refine HmacHkdf.stepCall (fun (r, ()) m1 => r = 1#64 ∧ (Eq ((tk.key ++ tk.iv).At tmpWork) ⋆
      region (tmpWork + 28#64) (tls13DeriveKeyIv256WorkBytes - 28) ⋆
      Eq (trBs.At (outBase + BitVec.ofNat 64 trOff)) ⋆ R1) m1)
    (hKv _ m _ X ⟨trBs, R1, htrLen,
      by dsimp only [vals, Arg.val]; fperm [R1, tls13DeriveKeyIv256WorkBytes] hm,
      fun _ h => ⟨rfl, h⟩⟩) fun ⟨r, ⟨⟩⟩ m1 ⟨hr, hm1⟩ => ?_; subst hr
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2]
  refine HmacHkdf.stepCopy_wp hCopy (n := 28) rfl (by rw [htkL]; exact Nat.le_refl _)
    (by rw [htkL]; decide) (by fperm [R1] hm1) fun m2 hm2 => ?_
  rw [List.take_of_length_le (by rw [htkL]; exact Nat.le_refl _)] at hm2
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp_and, vals, Arg.val, lift2]
  rw [show (1#64 : BitVec 64) &&& 1#64 = 1#64 from rfl]; refine hk m2 ?_
  rw [show region tmpWork 1408 =
      (region tmpWork 28 ⋆ region (tmpWork + 28#64) 740 ⋆ region (tmpWork + 768#64) 640) by
    rw [show (1408 : Nat) = 28 + (740 + 640) from rfl, region_split (by decide),
      region_split (by decide), HmacHkdf.bv_add_ofNat_add]; simp only [Nat.reduceAdd]; sep_perm]
  sep_frame [bytes, tls13DeriveKeyIv256WorkBytes] hm2 using [bytes_to_reg htkL]
/-- Functional contract for `tls13_key_schedule_sha256`. -/
@[expose] public def tls13KeySched256EntrySpec : Spec [i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let out_ws := args.1; let ecdhe32 := args.2.1; let ch_sh32 := args.2.2.1
    let ch_sf32 := args.2.2.2.1
    ∃ (ecdheBs chShBs chSfBs : List UInt8) (R : Mem 64 → Prop),
      ecdheBs.length = 32 ∧ chShBs.length = 32 ∧ chSfBs.length = 32 ∧
      (region out_ws tls13KeySched256WorkBytes ⋆
        Eq (ecdheBs.At ecdhe32) ⋆ Eq (chShBs.At ch_sh32) ⋆ Eq (chSfBs.At ch_sf32) ⋆ R) m ∧
      ∀ m', (Eq ((tls13KeySched256Out ecdheBs chShBs chSfBs).At out_ws) ⋆
        Eq ((List.replicate 16 0).At (out_ws + 496#64)) ⋆
        Eq ((List.replicate 1536 0).At (out_ws + 512#64)) ⋆
        Eq (ecdheBs.At ecdhe32) ⋆ Eq (chShBs.At ch_sh32) ⋆ Eq (chSfBs.At ch_sf32) ⋆ R) m' →
        Q (1#64, ()) m'
private theorem tls13KeySched256Entry_wp (Γ : Env)
    (hZero : HasSpec Γ "hmac_memzero" HmacHkdf.hmacMemzeroSpec)
    (hCopy : HasSpec Γ "hmac_copy_bytes" HmacHkdf.hmacCopyBytesSpec)
    (hHash : HasSpec Γ "sha256_hash" HmacHkdf.sha256HashSpec)
    (hHmac : HasSpec Γ "hmac_sha256" hmacSha256AliasSpec)
    (hExt : HasSpec Γ "hkdf_extract_sha256" hkdfExtractAliasSpec)
    (hDer : HasSpec Γ "tls13_derive_secret_sha256" tls13DeriveSecret256Spec)
    (hKv : HasSpec Γ "tls13_derive_key_iv_aes128" tls13DeriveKeyIv256Spec) :
    ∀ xs m Q X, tls13KeySched256EntrySpec xs m Q X →
      Func.wp Γ tls13KeySched256EntryFn.body xs m Q X := by
  rintro ⟨(out_ws : BitVec 64), (ecdhe32 : BitVec 64), (ch_sh32 : BitVec 64),
    (ch_sf32 : BitVec 64), ⟨⟩⟩ m Q X ⟨ecdheBs, chShBs, chSfBs, R, hecdheL, hchShL, hchSfL, hm, hQ⟩
  obtain ⟨ks, hksDef⟩ :
      ∃ x, x = computeKeySchedule .aes128GcmSha256 none ecdheBs chShBs chSfBs := ⟨_, rfl⟩
  let z32 : List UInt8 := List.replicate 32 0
  have ⟨hks0, hks1, hks2, hks3, hks4, hks5, hks6, hks7, hks8, hks9, hks10, hks11, hks12, hks13,
      hks14⟩ : HmacHkdf.hkdfExtract z32 z32 = ks.earlySecret ∧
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
    subst hksDef; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases hksDef ▸ computeKeySchedule_lengths .aes128GcmSha256 none ecdheBs chShBs chSfBs with
    ⟨hl0, hl1, hl2, hl3, hl4, hl5k, hl5i, hl6k, hl6i, hl7, hl8, hl9, hl10,
     hl11, hl12, hl13k, hl13i, hl14k, hl14i⟩
  dsimp only [Tls13Cipher.hash, Tls13Hash.digestLen, Tls13Cipher.keyLen, Tls13Cipher.ivLen]
    at hl0 hl1 hl2 hl3 hl4 hl5k hl5i hl6k hl6i hl7 hl8 hl9 hl10 hl11 hl12 hl13k hl13i hl14k hl14i
  dsimp only [Func.wp, tls13KeySched256EntryFn]
  refine wp_add _ _ _ fun zero32 (hzDef : zero32 = out_ws + 512#64) =>
    wp_add _ _ _ fun empty_h (hehDef : empty_h = out_ws + 544#64) =>
    wp_add _ _ _ fun lbl_str (hlsDef : lbl_str = out_ws + 576#64) =>
    wp_add _ _ _ fun tmp (htmpDef : tmp = out_ws + 640#64) => ?_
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
  have hspTmpH := region_split (a := tmp) (n1 := 416) (n2 := 992) (by decide)
  have hds := @deriveSecretSlotK256_wp Γ [i64] Q X hDer hCopy out_ws tmp lbl_str
  have hkv := @deriveKeyIvSlotK256_wp Γ [i64] Q X hKv hCopy out_ws tmp
  have hex := @extractSlotK256_wp Γ [i64] Q X hExt hCopy out_ws tmp
  refine stepRegionMemzero_wp "hmac_memzero" (fun _ _ R _ _ _ hm hk => ⟨R, hm, hk⟩) hZero (n := 32)
    rfl (by fperm [Rext] hm : (region zero32 32 ⋆ (region out_ws 496 ⋆ region empty_h 32 ⋆
      region lbl_str 64 ⋆ region tmp 1408 ⋆ Rext)) m) fun m0 hm0 => ?_; rw [hspTmpH] at hm0
  let Rh := region (tmp + 416#64) 992 ⋆ Eq (z32.At zero32) ⋆ region out_ws 496 ⋆
    region lbl_str 64 ⋆ Rext
  refine HmacHkdf.stepCall (fun (ok0, ()) m1 => ok0 = 1#64 ∧
      (Eq (Tls13Hash.sha256.emptyHash.At empty_h) ⋆ Eq (([] : List UInt8).At zero32) ⋆
        Eq ((List.replicate HmacHkdf.sha256WorkBytes 0).At tmp) ⋆ Rh) m1)
    (hHash _ m0 _ X (by dsimp only [HmacHkdf.sha256HashSpec, vals, Arg.val]
                        rw [ite_eq_left (by decide)]; refine ⟨[], Rh, rfl, ?_, fun _ h => ⟨rfl, h⟩⟩
                        rw [← eq_nil_At zero32]; fperm [Rh, z32] hm0))
    fun ⟨ok0, ⟨⟩⟩ m1 ⟨hok0, hm1⟩ => ?_; subst hok0; rw [← eq_nil_At zero32] at hm1
  have hm1M : (region tmp 1408 ⋆ (Eq (Tls13Hash.sha256.emptyHash.At empty_h) ⋆ Eq (z32.At zero32) ⋆
      region out_ws 496 ⋆ region lbl_str 64 ⋆ Rext)) m1 := by
    rw [hspTmpH]; sep_frame [Rh, HmacHkdf.sha256WorkBytes] hm1 using [rep0_to_reg]
  rw [show region out_ws 496 = region (out_ws + 0#64) 496 by simp,
    rpeel 0 32 32 464 rfl rfl (by decide)] at hm1M
  let R0 := region (out_ws + 32#64) 464 ⋆ region lbl_str 64 ⋆
    Eq (Tls13Hash.sha256.emptyHash.At empty_h) ⋆ Rext
  refine extractSlotK256_core_wp (R := Eq (z32.At zero32) ⋆ R0) hExt hCopy
    (HmacHkdf.hkdfExtract_length z32 z32) (fun R1 hm1 hR1 => Or.inr (by
      let Rext0 := region (out_ws + 0#64) 32 ⋆ region (tmp + 608#64) 800 ⋆ R0
      exact ⟨rfl, rfl, by decide, z32, Rext0, List.length_replicate.symm,
        by fperm [Rext0] hm1, fun _ h => ⟨rfl, by rw [hR1]; fperm [Rext0] h⟩⟩))
    (by fperm [R0] hm1M) fun m2 hm2 => ?_
  dsimp only [R0] at hm2; rw [hks0, show out_ws + 0#64 = out_ws from BitVec.add_zero out_ws] at hm2
  refine hds (outOff := 32) (nextOff := 64) (nextRem := 432) (thashLen := 32) rfl rfl (by decide)
    (by decide) hl0 (Tls13Hash.emptyHash_length .sha256) (by decide) (by fperm hm2) fun m3 hm3 => ?_
  rw [hks1, rpeel 64 32 96 400 rfl rfl (by decide)] at hm3
  refine wp_add _ _ _ fun d_early hdE => ?_
  let R_p1 := Eq ((ks.earlySecret ++ ks.derivedEarly).At out_ws) ⋆ region (out_ws + 496#64) 16 ⋆
    Eq (ecdheBs.At ecdhe32) ⋆ R
  refine hex (outOff := 64) (sbs := ks.derivedEarly) (ibs := ecdheBs) hl1 hecdheL
    (by rw [hdE]; dsimp only [Arg.val]; fperm [Rext] hm3) fun m4 hm4 => ?_
  rw [hks2, hdE] at hm4; dsimp only [Arg.val] at hm4
  have hm4P : (Eq (ks.handshakeSecret.At (out_ws + 64#64)) ⋆ region (out_ws + 96#64) 400 ⋆
      region tmp 1408 ⋆ region lbl_str 64 ⋆ Eq (Tls13Hash.sha256.emptyHash.At empty_h) ⋆
      Eq (z32.At zero32) ⋆ Eq (chShBs.At ch_sh32) ⋆ Eq (chSfBs.At ch_sf32) ⋆ R_p1) m4 := by
    dsimp only [R_p1]; rw [← eq_append_off hl0 (by rw [hl0, hl1]; decide)]; fperm hm4
  refine wp_add _ _ _ fun hs_sec (hHs' : hs_sec = out_ws + 64#64) => ?_
  let R_sh := Eq (Tls13Hash.sha256.emptyHash.At empty_h) ⋆ Eq (z32.At zero32) ⋆
    Eq (chSfBs.At ch_sf32) ⋆ R_p1
  refine hds (outOff := 96) (nextOff := 128) (nextRem := 368) (thashLen := 32) (R := R_sh)
    rfl rfl (by decide) (by decide) hl2 hchShL (by decide) (by rw [hHs']; fperm [R_sh] hm4P)
    fun m5 hm5 => ?_; rw [hks3] at hm5
  refine hds (outOff := 128) (nextOff := 160) (nextRem := 336) (thashLen := 32)
    (R := Eq (ks.clientHsTraffic.At (out_ws + 96#64)) ⋆ R_sh) rfl rfl (by decide) (by decide)
    hl2 hchShL (by decide) (by rw [hHs'] at hm5 ⊢; fperm hm5) fun m6 hm6 => ?_
  rw [hks4, hHs'] at hm6
  let R_kv1 := region lbl_str 64 ⋆ Eq (ks.handshakeSecret.At (out_ws + 64#64)) ⋆
    Eq (chShBs.At ch_sh32) ⋆ R_sh
  refine hkv (outOff := 160) (nextOff := 188) (nextRem := 308) (trOff := 96)
    (R := Eq (ks.serverHsTraffic.At (out_ws + 128#64)) ⋆ R_kv1) rfl rfl (by decide) hl3
    (by fperm [R_kv1] hm6) fun m7 hm7 => ?_; rw [hks5] at hm7
  refine hkv (outOff := 188) (nextOff := 216) (nextRem := 280) (trOff := 128)
    (R := Eq (ks.clientHsTraffic.At (out_ws + 96#64)) ⋆
      Eq ((ks.clientHsKeys.key ++ ks.clientHsKeys.iv).At (out_ws + 160#64)) ⋆ R_kv1)
    rfl rfl (by decide) hl4 (by fperm hm7) fun m8 hm8 => ?_; rw [hks6] at hm8
  refine wp_add _ _ _ fun c_hs (hChs' : c_hs = out_ws + 96#64) =>
    wp_add _ _ _ fun s_hs (hShs' : s_hs = out_ws + 128#64) => ?_
  let R_khs := Eq ((ks.clientHsKeys.key ++ ks.clientHsKeys.iv).At (out_ws + 160#64)) ⋆
    Eq ((ks.serverHsKeys.key ++ ks.serverHsKeys.iv).At (out_ws + 188#64)) ⋆
    Eq (ks.handshakeSecret.At (out_ws + 64#64)) ⋆ Eq (chShBs.At ch_sh32) ⋆ R_sh
  refine hds (outOff := 216) (nextOff := 248) (nextRem := 248) (thashLen := 0) (thBs := [])
    (R := Eq (ks.serverHsTraffic.At (out_ws + 128#64)) ⋆ R_khs) rfl rfl (by decide) (by decide)
    hl3 rfl (by decide) (by rw [hChs', ← eq_nil_At zero32]; dsimp only [R_kv1, R_sh] at hm8
                            fperm [R_khs, R_sh] hm8) fun m9 hm9 => ?_
  rw [hks7, hChs', ← eq_nil_At zero32] at hm9
  refine hds (outOff := 248) (nextOff := 280) (nextRem := 216) (thashLen := 0) (thBs := [])
    (R := Eq (ks.clientHsTraffic.At (out_ws + 96#64)) ⋆
      Eq (ks.clientFinishedKey.At (out_ws + 216#64)) ⋆ R_khs) rfl rfl (by decide) (by decide)
    hl4 rfl (by decide) (by rw [hShs', ← eq_nil_At zero32]; fperm hm9) fun m10 hm10 => ?_
  rw [hks8, hShs', ← eq_nil_At zero32] at hm10; dsimp only [R_khs, R_sh] at hm10
  refine hds (outOff := 280) (nextOff := 312) (nextRem := 184) (thashLen := 32) rfl rfl (by decide)
    (by decide) hl2 (Tls13Hash.emptyHash_length .sha256) (by decide) (by rw [hHs']; fperm hm10)
    fun m11 hm11 => ?_; rw [hks9, hHs'] at hm11
  obtain ⟨pfx0_6, hpfxDef⟩ : ∃ x, x = ks.earlySecret ++ ks.derivedEarly ++ ks.handshakeSecret ++
    ks.clientHsTraffic ++ ks.serverHsTraffic ++ (ks.clientHsKeys.key ++ ks.clientHsKeys.iv) ++
    (ks.serverHsKeys.key ++ ks.serverHsKeys.iv) := ⟨_, rfl⟩
  have hpfxL : pfx0_6.length = 216 := by
    simp [hpfxDef, hl0, hl1, hl2, hl3, hl4, hl5k, hl5i, hl6k, hl6i]
  have hP0_6 : Eq (pfx0_6.At out_ws) = (Eq ((ks.earlySecret ++ ks.derivedEarly).At out_ws) ⋆
      Eq (ks.handshakeSecret.At (out_ws + 64#64)) ⋆ Eq (ks.clientHsTraffic.At (out_ws + 96#64)) ⋆
      Eq (ks.serverHsTraffic.At (out_ws + 128#64)) ⋆
      Eq ((ks.clientHsKeys.key ++ ks.clientHsKeys.iv).At (out_ws + 160#64)) ⋆
      Eq ((ks.serverHsKeys.key ++ ks.serverHsKeys.iv).At (out_ws + 188#64))) := by
    rw [hpfxDef]; exact eq_append6_off (n0 := 64) (n4 := 28) (n5 := 28)
      (by rw [List.length_append, hl0, hl1]) hl2 hl3 hl4 (by rw [List.length_append, hl5k, hl5i])
      (by rw [List.length_append, hl6k, hl6i]) (by decide)
  let R_p2 := Eq (pfx0_6.At out_ws) ⋆ Eq (ks.clientFinishedKey.At (out_ws + 216#64)) ⋆
    Eq (ks.serverFinishedKey.At (out_ws + 248#64)) ⋆ Eq (Tls13Hash.sha256.emptyHash.At empty_h) ⋆
    region (out_ws + 496#64) 16 ⋆ Eq (ecdheBs.At ecdhe32) ⋆ Eq (chShBs.At ch_sh32) ⋆ R
  have hm11P : (Eq (ks.derivedHs.At (out_ws + 280#64)) ⋆ region (out_ws + 312#64) 184 ⋆
      region tmp 1408 ⋆ region lbl_str 64 ⋆ Eq (z32.At zero32) ⋆ Eq (chSfBs.At ch_sf32) ⋆
      R_p2) m11 := by dsimp only [R_p2]; rw [hP0_6]; fperm [R_p1] hm11
  rw [rpeel 312 32 344 152 rfl rfl (by decide)] at hm11P
  refine wp_add _ _ _ fun d_hs (hDhs' : d_hs = out_ws + 280#64) => ?_
  refine hex (outOff := 312) (sbs := ks.derivedHs) (ibs := z32)
    (R := region (out_ws + 344#64) 152 ⋆ region lbl_str 64 ⋆ Eq (chSfBs.At ch_sf32) ⋆ R_p2)
    hl9 List.length_replicate (by rw [hDhs']; fperm hm11P) fun m12 hm12 => ?_
  rw [hks10, hDhs'] at hm12; refine wp_add _ _ _ fun m_sec (hMs' : m_sec = out_ws + 312#64) => ?_
  let R_sf := Eq (ks.derivedHs.At (out_ws + 280#64)) ⋆ Eq (z32.At zero32) ⋆ R_p2
  refine hds (outOff := 344) (nextOff := 376) (nextRem := 120) (thashLen := 32) (R := R_sf)
    rfl rfl (by decide) (by decide) hl10 hchSfL (by decide) (by rw [hMs']; fperm [R_sf] hm12)
    fun m13 hm13 => ?_; rw [hks11] at hm13
  refine hds (outOff := 376) (nextOff := 408) (nextRem := 88) (thashLen := 32)
    (R := Eq (ks.clientAppTraffic.At (out_ws + 344#64)) ⋆ R_sf) rfl rfl (by decide) (by decide)
    hl10 hchSfL (by decide) (by rw [hMs'] at hm13 ⊢; fperm hm13) fun m14 hm14 => ?_
  rw [hks12, hMs'] at hm14
  let R_kv2 := region lbl_str 64 ⋆ Eq (ks.masterSecret.At (out_ws + 312#64)) ⋆
    Eq (chSfBs.At ch_sf32) ⋆ R_sf
  refine hkv (outOff := 408) (nextOff := 436) (nextRem := 60) (trOff := 344)
    (R := Eq (ks.serverAppTraffic.At (out_ws + 376#64)) ⋆ R_kv2) rfl rfl (by decide) hl11
    (by fperm [R_kv2] hm14) fun m15 hm15 => ?_; rw [hks13] at hm15
  refine hkv (outOff := 436) (nextOff := 464) (nextRem := 32) (trOff := 376)
    (R := Eq (ks.clientAppTraffic.At (out_ws + 344#64)) ⋆
      Eq ((ks.clientAppKeys.key ++ ks.clientAppKeys.iv).At (out_ws + 408#64)) ⋆ R_kv2)
    rfl rfl (by decide) hl12 (by fperm hm15) fun m16 hm16 => ?_
  rw [hks14] at hm16; dsimp only [R_kv2, R_sf] at hm16
  obtain ⟨mid9_14, hmidDef⟩ : ∃ x, x = ks.derivedHs ++ ks.masterSecret ++ ks.clientAppTraffic ++
    ks.serverAppTraffic ++ (ks.clientAppKeys.key ++ ks.clientAppKeys.iv) ++
    (ks.serverAppKeys.key ++ ks.serverAppKeys.iv) := ⟨_, rfl⟩
  have hmidL : mid9_14.length = 184 := by
    simp [hmidDef, hl9, hl10, hl11, hl12, hl13k, hl13i, hl14k, hl14i]
  have hM9_14 : Eq (mid9_14.At (out_ws + 280#64)) = (Eq (ks.derivedHs.At (out_ws + 280#64)) ⋆
      Eq (ks.masterSecret.At (out_ws + 312#64)) ⋆ Eq (ks.clientAppTraffic.At (out_ws + 344#64)) ⋆
      Eq (ks.serverAppTraffic.At (out_ws + 376#64)) ⋆
      Eq ((ks.clientAppKeys.key ++ ks.clientAppKeys.iv).At (out_ws + 408#64)) ⋆
      Eq ((ks.serverAppKeys.key ++ ks.serverAppKeys.iv).At (out_ws + 436#64))) := by
    rw [hmidDef]; simpa only [HmacHkdf.bv_add_ofNat_add, Nat.reduceAdd] using
      eq_append6_off (base := out_ws + 280#64) (e := ks.clientAppKeys.key ++ ks.clientAppKeys.iv)
        (f := ks.serverAppKeys.key ++ ks.serverAppKeys.iv) (n4 := 28) (n5 := 28) hl9 hl10 hl11 hl12
        (by rw [List.length_append, hl13k, hl13i])
        (by rw [List.length_append, hl14k, hl14i]) (by decide)
  have hm16M : (Eq (mid9_14.At (out_ws + 280#64)) ⋆ region (out_ws + 464#64) 32 ⋆ region tmp 1408 ⋆
      region lbl_str 64 ⋆ Eq (z32.At zero32) ⋆ Eq (chSfBs.At ch_sf32) ⋆ R_p2) m16 := by
    rw [hM9_14]; fperm hm16
  rw [split_tmp1408_ext tmp] at hm16M
  obtain ⟨cvd, hcvdDef⟩ :
      ∃ x, x = tls13FinishedVerifyData .sha256 ks.clientFinishedKey chSfBs := ⟨_, rfl⟩
  have hcvdL : cvd.length = 32 := hcvdDef ▸ Tls13Hash.hmac_length .sha256 _ _
  let Rb18 := Eq (mid9_14.At (out_ws + 280#64)) ⋆ region (tmp + 608#64) 800 ⋆ region lbl_str 64 ⋆
    Eq (z32.At zero32) ⋆ Eq (pfx0_6.At out_ws) ⋆ Eq (ks.serverFinishedKey.At (out_ws + 248#64)) ⋆
    Eq (Tls13Hash.sha256.emptyHash.At empty_h) ⋆ Eq (ecdheBs.At ecdhe32) ⋆
    Eq (chShBs.At ch_sh32) ⋆ R
  let R18 := region (out_ws + 464#64) 32 ⋆ region (out_ws + 496#64) 16 ⋆ Rb18
  refine wp_add _ _ _ fun c_fink (hCf' : c_fink = out_ws + 216#64) =>
    wp_add _ _ _ fun hwork (hHw' : hwork = tmp + 32#64) => ?_
  refine HmacHkdf.stepCall (fun (ok16, ()) m17 => ok16 = 1#64 ∧
      (Eq (cvd.At tmp) ⋆ Eq (ks.clientFinishedKey.At (out_ws + 216#64)) ⋆ Eq (chSfBs.At ch_sf32) ⋆
        Eq ((List.replicate HmacHkdf.hmacWorkBytes 0).At (tmp + 32#64)) ⋆ R18) m17)
    (hHmac _ m16 _ X (Or.inl (by
      dsimp only [HmacHkdf.hmacSha256Spec, vals, Arg.val]; rw [ite_eq_left (by decide)]
      exact ⟨ks.clientFinishedKey, chSfBs, R18, hl7.symm, hchSfL.symm,
        by rw [hCf', hHw']; fperm [R18, Rb18, R_p2] hm16M,
        fun _ h => ⟨rfl, by rw [hCf', hHw'] at h; rw [hcvdDef]; exact h⟩⟩)))
    fun ⟨ok16, ⟨⟩⟩ m17 ⟨hok16, hm17⟩ => ?_; subst hok16
  refine wp_add _ _ _ fun c_vd (hCvd' : c_vd = out_ws + 464#64) => ?_
  refine stepCopyBytesArg_wp "hmac_copy_bytes"
    (fun _ _ _ sbs R _ _ _ h1 h2 hm hk => ⟨sbs, R, h1, h2, hm, hk⟩) hCopy (n := 32) (sbs := cvd) rfl
    (by rw [hcvdL]; exact Nat.le_refl _) (by rw [hcvdL]; decide) (by rw [hCvd']; fperm [R18] hm17)
    fun m18 hm18 => ?_
  rw [hCvd', List.take_of_length_le (by rw [hcvdL]; exact Nat.le_refl _)] at hm18
  refine wp_add _ _ _ fun pad_out (hPo' : pad_out = out_ws + 496#64) => ?_
  refine stepRegionMemzero_wp "hmac_memzero" (fun _ _ R _ _ _ hm hk => ⟨R, hm, hk⟩) hZero (n := 16)
    rfl (by rw [hPo']; fperm hm18) fun m19 hm19 => ?_; rw [hPo'] at hm19
  refine stepRegionMemzero_wp "hmac_memzero" (fun _ _ R _ _ _ hm hk => ⟨R, hm, hk⟩) hZero
    (n := 1536) rfl (show (region zero32 1536 ⋆ (Eq (pfx0_6.At out_ws) ⋆
      Eq (ks.clientFinishedKey.At (out_ws + 216#64)) ⋆
      Eq (ks.serverFinishedKey.At (out_ws + 248#64)) ⋆ Eq (mid9_14.At (out_ws + 280#64)) ⋆
      Eq (cvd.At (out_ws + 464#64)) ⋆ Eq ((List.replicate 16 0).At (out_ws + 496#64)) ⋆
      Eq (ecdheBs.At ecdhe32) ⋆ Eq (chShBs.At ch_sh32) ⋆ Eq (chSfBs.At ch_sf32) ⋆ R)) m19 by
    rw [show region zero32 1536 = (region zero32 32 ⋆ region empty_h 32 ⋆ region lbl_str 64 ⋆
        region tmp 32 ⋆ region (tmp + 32#64) HmacHkdf.hmacWorkBytes ⋆ region (tmp + 608#64) 800) by
      rw [show (1536 : Nat) = 32 + (32 + (64 + (32 + (HmacHkdf.hmacWorkBytes + 800)))) from rfl,
        region_split (by decide), region_split (by decide), region_split (by decide),
        region_split (by decide), region_split (by decide), hzDef, hehDef, hlsDef, htmpDef]
      simp only [HmacHkdf.bv_add_ofNat_add, HmacHkdf.hmacWorkBytes, Nat.reduceAdd, sep_assoc]]
    sep_frame [Rb18, z32] hm19 using [rep0_to_reg,
      bytes_to_reg (n := 32) (Tls13Hash.emptyHash_length .sha256), bytes_to_reg hcvdL, rep0_to_reg])
    fun m20 hm20 => ?_; rw [hzDef] at hm20
  refine wp_and _ _ _ fun ok hok => ?_; rw [wp_ret]; dsimp only [vals, Arg.val] at hok ⊢
  rw [hok, and11]; refine hQ m20 ?_
  rw [show Eq ((tls13KeySched256Out ecdheBs chShBs chSfBs).At out_ws) =
      (Eq (pfx0_6.At out_ws) ⋆ Eq (ks.clientFinishedKey.At (out_ws + 216#64)) ⋆
       Eq (ks.serverFinishedKey.At (out_ws + 248#64)) ⋆ Eq (mid9_14.At (out_ws + 280#64)) ⋆
       Eq (cvd.At (out_ws + 464#64))) by
    rw [show tls13KeySched256Out ecdheBs chShBs chSfBs =
          pfx0_6 ++ ks.clientFinishedKey ++ ks.serverFinishedKey ++ mid9_14 ++ cvd by
        dsimp only [tls13KeySched256Out]; rw [hpfxDef, hmidDef, hcvdDef, ← hksDef]
        simp only [List.append_assoc]]
    exact eq_append5_off (n0 := 216) (n1 := 32) (n2 := 32) (n3 := 184) (n4 := 32)
      hpfxL hl7 hl8 hmidL hcvdL (by decide)]; fperm hm20
/-- Complete functional contract environment for `tls13KeySched256Mod` (`23` functions). -/
@[expose] public def tls13KeySched256Env : Env := fun f as rs =>
  let fb := HmacHkdf.hmacHkdfEnv f
  let s6 : List Ty := [i64, i64, i64, i64, i64, i64]
  if f == "hmac_sha256" then
    if h : as = s6 ∧ rs = [i64] then h.1 ▸ h.2 ▸ hmacSha256AliasSpec else fb as rs
  else if f == "hkdf_extract_sha256" then
    if h : as = s6 ∧ rs = [i64] then h.1 ▸ h.2 ▸ hkdfExtractAliasSpec else fb as rs
  else if f == "tls13_encode_hkdf_label" then
    if h : as = s6 ∧ rs = [i64] then h.1 ▸ h.2 ▸ tls13EncodeHkdfLabelSpec else fb as rs
  else if f == "tls13_derive_secret_sha256" then
    if h : as = s6 ∧ rs = [i64] then h.1 ▸ h.2 ▸ tls13DeriveSecret256Spec else fb as rs
  else if f == "tls13_derive_key_iv_aes128" then
    if h : as = [i64, i64] ∧ rs = [i64] then h.1 ▸ h.2 ▸ tls13DeriveKeyIv256Spec else fb as rs
  else if f == "tls13_key_schedule_sha256" then
    if h : as = [i64, i64, i64, i64] ∧ rs = [i64] then h.1 ▸ h.2 ▸ tls13KeySched256EntrySpec
    else fb as rs
  else fb as rs
private theorem hmacHkdfEnv_refines_ks256 :
    ∀ g as bs xs m P E, HmacHkdf.hmacHkdfEnv g as bs xs m P E →
      tls13KeySched256Env g as bs xs m P E := by
  intro g as bs xs m P E h; dsimp only [tls13KeySched256Env]
  cases h1 : (g == "hmac_sha256"); case true =>
    rw [eq_of_beq h1] at h ⊢; simp only [↓reduceIte]
    by_cases hs : as = [i64, i64, i64, i64, i64, i64] ∧ bs = [i64]
    · rcases hs with ⟨rfl, rfl⟩; rw [dite_eq_left ⟨rfl, rfl⟩]; exact Or.inl h
    · rw [dite_eq_right hs]; exact h
  cases h2 : (g == "hkdf_extract_sha256"); case true =>
    rw [eq_of_beq h2] at h ⊢; simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hs : as = [i64, i64, i64, i64, i64, i64] ∧ bs = [i64]
    · rcases hs with ⟨rfl, rfl⟩; rw [dite_eq_left ⟨rfl, rfl⟩]; exact Or.inl h
    · rw [dite_eq_right hs]; exact h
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
          · subst h2; exact hkdfExtractAlias_wp _ (fun _ _ _ _ hs => hs) xs m Q X hc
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
        · exact tls13DeriveSecret256_wp _ (fun _ _ _ _ hs => hs) (ks256_lift rfl)
            (ks256_lift rfl) _ _ _ _ hc
        · exact tls13DeriveKeyIv256_wp _ (fun _ _ _ _ hs => hs) (ks256_lift rfl)
            (ks256_lift rfl) _ _ _ _ hc
        · exact tls13KeySched256Entry_wp _ (ks256_lift rfl) (ks256_lift rfl) (ks256_lift rfl)
            (fun _ _ _ _ hs => hs) (fun _ _ _ _ hs => hs) (fun _ _ _ _ hs => hs)
            (fun _ _ _ _ hs => hs) _ _ _ _ hc
/-! ## 4. Full `tls13RecordChaChaMod` WP & `ModuleOk` (`<= std3`) -/
private theorem split_keyIv44 {key_iv : BitVec 64} {keyIvBs : List UInt8}
    (hkivL : keyIvBs.length = 44) : Eq (keyIvBs.At key_iv) =
      (Eq ((keyIvBs.take 32).At key_iv) ⋆ Eq ((keyIvBs.drop 32).At (key_iv + 32#64))) := by
  have hle : 32 ≤ keyIvBs.length := hkivL ▸ (by decide : 32 ≤ 44)
  conv => lhs; rw [← List.take_append_drop 32 keyIvBs]
  rw [eq_append_At key_iv (keyIvBs.take 32) (keyIvBs.drop 32)
    (by rw [List.length_take_of_le hle, List.length_drop, hkivL]; decide),
    List.length_take_of_le hle]
public theorem copyAeadKeyK_true_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {dst src : BitVec 64} {keyBs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont rs} (hkey : keyBs.length = 32)
    (hm : (region dst 32 ⋆ Eq (keyBs.At src) ⋆ R) m)
    (hk : ∀ m', (Eq (keyBs.At dst) ⋆ Eq (keyBs.At src) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (copyAeadKeyK true dst src k) m := by
  obtain ⟨kws, hkL, hkBytes, hEqS⟩ := HmacHkdf.bs_to_array64 (p := src) (k := 4) (by decide) hkey
  rcases kws with _ | ⟨k0, _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, _ | _⟩⟩⟩⟩ <;> simp at hkL; rw [hEqS] at hm
  have hmD := sep_mono (fun _ hf => region_to_array64 4 (by decide) hf)
    (by fperm hm : (region dst 32 ⋆ (array64 src [k0, k1, k2, k3] ⋆ R)) m)
  rw [sep_ex_l] at hmD; obtain ⟨dws, hmD⟩ := hmD; rw [sep_pure_l] at hmD; obtain ⟨hdL, hm0⟩ := hmD
  rcases dws with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, _ | ⟨d3, _ | _⟩⟩⟩⟩ <;> simp at hdL
  have hmS : (array64 src [k0, k1, k2, k3] ⋆ (array64 dst [d0, d1, d2, d3] ⋆ R)) m := by fperm hm0
  unfold copyAeadKeyK; simp only [↓reduceIte]
  iterate 2 (rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2])
  refine wp_load_array64 (base := src) (xs := [k0, k1, k2, k3]) (i := 2) rfl (by simp) hmS ?_
  refine wp_load_array64 (base := src) (xs := [k0, k1, k2, k3]) (i := 3) rfl (by simp) hmS ?_
  iterate 2 (rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2])
  refine wp_store_array64 (i := 2) rfl (by simp) hm0 fun m1 hm1 => ?_
  refine wp_store_array64 (i := 3) rfl (by simp) hm1 fun m2 hm2 => ?_
  have hmS2 : (array64 src [k0, k1, k2, k3] ⋆ (array64 dst [d0, d1, k2, k3] ⋆ R)) m2 := by
    dsimp only [Arg.val, List.set_cons_zero, List.set_cons_succ, List.getElem_cons_zero,
      List.getElem_cons_succ] at hm2; fperm hm2
  refine wp_load_array64 (base := src) (xs := [k0, k1, k2, k3]) (i := 0)
    (by simp [Arg.val]) (by simp) hmS2 ?_
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2]
  refine wp_load_array64 (base := src) (xs := [k0, k1, k2, k3]) (i := 1) rfl (by simp) hmS2 ?_
  refine wp_store_array64 (i := 0) (by simp [Arg.val]) (by simp) hm2 fun m3 hm3 => ?_
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2]
  refine wp_store_array64 (i := 1) rfl (by simp) hm3 fun m4 hm4 => ?_; refine hk m4 ?_
  dsimp only [Arg.val, List.set_cons_zero, List.set_cons_succ, List.getElem_cons_zero,
    List.getElem_cons_succ] at hm4
  rw [hEqS, ← hkBytes, ← HmacHkdf.array64_eq_bytesOf_At dst [k0, k1, k2, k3] (by simp)]; fperm hm4
public theorem stepAad_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hAad : ∀ xs m Q X, tls13BuildRecordAadSpec xs m Q X →
      Γ "tls13_build_record_aad" [i64, i64] [] xs m Q X)
    {out5 : BitVec 64} {lenArg : Arg Val i64} {n : Nat} {R : Mem 64 → Prop}
    {k : Tup Val [] → Expr Val Cont rs}
    (hn : lenArg.val.toNat = n) (hm : (region out5 5 ⋆ R) m)
    (hk : ∀ m', (Eq ((tls13RecordAad n).At out5) ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "tls13_build_record_aad" (as := [i64, i64]) (bs := [])
      (.var out5, lenArg, ()) k) m :=
  HmacHkdf.stepCall (fun () m' => (Eq ((tls13RecordAad n).At out5) ⋆ R) m')
    (hAad _ m _ X ⟨R, hm, fun _ h => by dsimp only [vals] at h; rwa [hn] at h⟩) (fun () => hk)
public theorem stepNonce_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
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
/-- Valid input bounds for `tls13_record_seal_*`. -/
@[expose] public def tls13SealValid (content_len ctype_and_pad : BitVec 64) : Prop :=
  let ctype := ctype_and_pad.toNat % 256; let pad := ctype_and_pad.toNat / 256
  ctype ≠ 0 ∧ content_len.toNat ≤ 65535 ∧ pad ≤ 65535 ∧ content_len.toNat + 1 + pad + 16 ≤ 65535
public instance (a b : BitVec 64) : Decidable (tls13SealValid a b) := by
  unfold tls13SealValid; infer_instance
private theorem stepMemzero_cc {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hZero : HasSpec Γ "memzero_bytes" ChaChaPoly.memzeroBytesSpec)
    {buf : BitVec 64} {lenArg : Arg Val i64} {bs : List UInt8} {n : Nat} {R : Mem 64 → Prop}
    {k : Tup Val [] → Expr Val Cont rs} (hfit : bs.length < 2 ^ 64) (hbl : bs.length = n)
    (hn : lenArg.val = BitVec.ofNat 64 n) (hm : (Eq (bs.At buf) ⋆ R) m)
    (hk : ∀ m', (Eq ((List.replicate n 0).At buf) ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "memzero_bytes" (as := [i64, i64]) (bs := []) (.var buf, lenArg, ()) k) m :=
  stepBytesMemzero_wp "memzero_bytes" (fun _ _ bs R _ _ _ h1 h2 hm hk => ⟨bs, R, h1, h2, hm, hk⟩)
    hZero hfit hbl hn hm hk
private theorem split_seal_region_cc (out_ws : BitVec 64) (cl pd : Nat)
    (out5 aux inner_pt : BitVec 64) (hout5 : out5 = out_ws + 5#64)
    (haux : aux = out5 + BitVec.ofNat 64 (cl + 1 + pd + 16) + 72#64)
    (hipt : inner_pt = aux + 44#64) (henc : cl + 1 + pd + 16 ≤ 65535) :
    let innerLen := cl + 1 + pd; let encLen := innerLen + 16
    region out_ws (5 + encLen + innerLen + tls13RecordChaChaSealWorkBytes) =
      (region out_ws 5 ⋆ region out5 (innerLen + 88) ⋆ region aux 32 ⋆ region (aux + 32#64) 12 ⋆
        region inner_pt cl ⋆ region (inner_pt + BitVec.ofNat 64 cl) 1 ⋆
        region (inner_pt + BitVec.ofNat 64 cl + 1#64) pd) := by
  intro innerLen encLen
  have hin : innerLen ≤ 65535 := Nat.le_trans (Nat.le_add_right _ 16) henc
  have hcl1pd : cl + (1 + pd) = innerLen := (Nat.add_assoc cl 1 pd).symm
  have htot : 5 + ((innerLen + 88) + (32 + (12 + (cl + (1 + pd))))) ≤ 2 ^ 64 := by
    rw [hcl1pd]; exact le64 (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_right hin 88)
      (Nat.add_le_add_left (Nat.add_le_add_left hin 12) 32)) 5) (by decide)
  have hsum : 5 + encLen + innerLen + tls13RecordChaChaSealWorkBytes =
      5 + ((innerLen + 88) + (32 + (12 + (cl + (1 + pd))))) := by
    rw [hcl1pd]; dsimp only [encLen, tls13RecordChaChaSealWorkBytes]
    rw [Nat.add_assoc 5, Nat.add_assoc 5, Nat.add_assoc (innerLen + 16),
      show (116 : Nat) = 72 + 44 from rfl, ← Nat.add_assoc innerLen 72 44,
      Nat.add_comm innerLen 72, Nat.add_assoc 72 innerLen 44, ← Nat.add_assoc (innerLen + 16) 72,
      Nat.add_assoc innerLen 16 72, Nat.add_comm innerLen 44,
      show (44 : Nat) = 32 + 12 from rfl, Nat.add_assoc 32 12 innerLen]
  rw [hsum, region_split (n1 := 5) htot, region_split (n1 := innerLen + 88) (add_le_r htot),
    region_split (n1 := 32) (add_le_r (add_le_r htot)),
    region_split (n1 := 12) (add_le_r (add_le_r (add_le_r htot))),
    region_split (n1 := cl) (add_le_r (add_le_r (add_le_r (add_le_r htot)))),
    region_split (n1 := 1) (add_le_r (add_le_r (add_le_r (add_le_r (add_le_r htot))))),
    ← hout5, show out5 + BitVec.ofNat 64 (innerLen + 88) = aux by
      rw [haux, show innerLen + 88 = (innerLen + 16) + 72 from (Nat.add_assoc _ 16 72).symm,
        ← bv_add_ofNat, ← BitVec.add_assoc],
    HmacHkdf.bv_add_ofNat_add aux 32 12, show (32 + 12 : Nat) = 44 from rfl, ← hipt]
  simp only [sep_assoc]
/-- Functional contract for `tls13_record_seal_chacha20`. -/
@[expose] public def tls13RecordSealChaCha20Spec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let out_ws := args.1; let key_iv := args.2.1; let seq_num := args.2.2.1
    let content := args.2.2.2.1; let content_len := args.2.2.2.2.1
    let ctype_and_pad := args.2.2.2.2.2.1
    if tls13SealValid content_len ctype_and_pad then
      let ctype8 : UInt8 := UInt8.ofNat (ctype_and_pad.toNat % 256)
      let pad : Nat := ctype_and_pad.toNat / 256
      let innerLen : Nat := content_len.toNat + 1 + pad; let encLen : Nat := innerLen + 16
      ∃ (keyIvBs contentBs : List UInt8) (R : Mem 64 → Prop),
        keyIvBs.length = 44 ∧ content_len.toNat = contentBs.length ∧
        (region out_ws (5 + encLen + innerLen + tls13RecordChaChaSealWorkBytes) ⋆
          Eq (keyIvBs.At key_iv) ⋆ Eq (contentBs.At content) ⋆ R) m ∧
        let recBs := tls13RecordSeal .chacha20Poly1305Sha256 ⟨keyIvBs.take 32, keyIvBs.drop 32⟩
          (UInt64.ofBitVec seq_num) contentBs ctype8 pad
        ∀ m', (Eq (recBs.At out_ws) ⋆
          Eq ((List.replicate (innerLen + tls13RecordChaChaSealWorkBytes) 0).At
            (out_ws + BitVec.ofNat 64 (5 + encLen))) ⋆
          Eq (keyIvBs.At key_iv) ⋆ Eq (contentBs.At content) ⋆ R) m' → Q (1#64, ()) m'
    else Q (0#64, ()) m
private theorem setup_key_nonce_cc {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hNonce : HasSpec Γ "tls13_make_nonce" tls13MakeNonceSpec)
    {kDst key_iv seq_num : BitVec 64} {keyIvBs : List UInt8} {R : Mem 64 → Prop}
    {k : Expr Val Cont rs} (hkivL : keyIvBs.length = 44)
    (hm : (region kDst 32 ⋆ region (kDst + 32#64) 12 ⋆ Eq (keyIvBs.At key_iv) ⋆ R) m)
    (hk : let nonce := tls13RecordNonce (keyIvBs.drop 32) (UInt64.ofBitVec seq_num)
      let knBs := keyIvBs.take 32 ++ nonce
      knBs.length = 44 → knBs.take 32 = keyIvBs.take 32 → knBs.drop 32 = nonce →
      ∀ m', (Eq (knBs.At kDst) ⋆ Eq (keyIvBs.At key_iv) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (copyAeadKeyK true kDst key_iv
      (.let_ (.mk (.add i64) (.var key_iv, .imm 32#64, ())) fun r0 =>
       .let_ (.mk (.add i64) (.var kDst, .imm 32#64, ())) fun r1 =>
       .call "tls13_make_nonce" (as := [i64, i64, i64]) (bs := [])
         (.var r1.1, .var r0.1, .var seq_num, ()) fun _ => k)) m := by
  have hk32L : (keyIvBs.take 32).length = 32 :=
    List.length_take_of_le (hkivL ▸ (by decide : 32 ≤ 44))
  have hdropL : (keyIvBs.drop 32).length = 12 := by rw [List.length_drop, hkivL]
  have hKeySplit := split_keyIv44 (key_iv := key_iv) hkivL; rw [hKeySplit] at hm
  refine copyAeadKeyK_true_wp (keyBs := keyIvBs.take 32) hk32L (by fperm hm) fun m2 hm2 => ?_
  iterate 2 (rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2])
  let nonce := tls13RecordNonce (keyIvBs.drop 32) (UInt64.ofBitVec seq_num)
  have hnonceL : nonce.length = 12 := tls13RecordNonce_length _ _ hdropL
  refine stepNonce_wp hNonce (ivBs := keyIvBs.drop 32) hdropL (by fperm hm2) fun m3 hm3 => ?_
  let knBs := keyIvBs.take 32 ++ nonce
  refine hk (by rw [List.length_append, hk32L, hnonceL]) (by simp [hk32L])
    (by simp [hk32L]) m3 ?_
  rw [← eq_append_off hk32L (by rw [hk32L, hnonceL]; decide), hKeySplit]; fperm hm3
private theorem tls13RecordSealChaCha20_wp (Γ : Env)
    (hAad : HasSpec Γ "tls13_build_record_aad" tls13BuildRecordAadSpec)
    (hNonce : HasSpec Γ "tls13_make_nonce" tls13MakeNonceSpec)
    (hZero : HasSpec Γ "memzero_bytes" ChaChaPoly.memzeroBytesSpec)
    (hSeal : HasSpec Γ "aead_chacha20_poly1305_seal" ChaChaPoly.aeadSealEnvSpec) :
    ∀ xs m Q X, tls13RecordSealChaCha20Spec xs m Q X →
      Func.wp Γ tls13RecordSealChaCha20Fn.body xs m Q X := by
  rintro ⟨(out_ws : BitVec 64), (key_iv : BitVec 64), (seq_num : BitVec 64),
    (content : BitVec 64), (content_len : BitVec 64), (ctype_and_pad : BitVec 64), ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, tls13RecordSealChaCha20Fn, tls13RecordSealBody, callRecordMemzeroK,
    callRecordAeadSealK, tls13RecordSealChaCha20Spec] at hspec ⊢; simp only [↓reduceIte]
  have hctNat : (ctype_and_pad &&& (255 : BitVec 64)).toNat = ctype_and_pad.toNat % 256 :=
    bv_toNat_and_two_pow_sub_one (k := 8) ctype_and_pad
  have hpadNat : (ctype_and_pad >>> (8 : Nat)).toNat = ctype_and_pad.toNat / 256 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hInv : ¬ tls13SealValid content_len ctype_and_pad → Q (0#64, ()) m :=
    fun hnv => by rw [ite_eq_right hnv] at hspec; exact hspec
  iterate 3 (rw [wp_let]; dsimp only [Op.wp, OpCode.wp_and, OpCode.wp_lshr, OpCode.wp,
    CmpOp.evalBits, vals, Arg.val, lift2, liftCmp])
  rw [show ctype_and_pad >>> ((8 : BitVec 64).toNat % 64) = ctype_and_pad >>> (8 : Nat) from rfl]
  by_cases hct : ctype_and_pad.toNat % 256 ≠ 0
  · refine wp_jnz_t (decide_eq_true fun hz => hct (by rw [← hctNat, hz]; rfl))
      (wp_ule_jnz content_len 65535 (fun hcl => wp_ule_jnz (ctype_and_pad >>> (8 : Nat)) 65535
        (fun hpd0 => ?_) (fun hpd0 => hInv fun hv => hpd0 (hpadNat.symm ▸ hv.2.2.1)))
        (fun hcl => hInv fun hv => hcl hv.2.1))
    have hpd : ctype_and_pad.toNat / 256 ≤ 65535 := hpadNat ▸ hpd0
    iterate 3 (rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2])
    let ctype8 := UInt8.ofNat (ctype_and_pad.toNat % 256); let pad := ctype_and_pad.toNat / 256
    let innerLen := content_len.toNat + 1 + pad; let encLen := innerLen + 16
    have hcl1Le : content_len.toNat + 1 ≤ 65536 := Nat.add_le_add_right hcl 1
    have hinnerLe : innerLen ≤ 131071 := Nat.add_le_add hcl1Le hpd
    have hinnerBv : content_len + 1 + (ctype_and_pad >>> (8 : Nat)) =
        BitVec.ofNat 64 innerLen := BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add, BitVec.toNat_add, hpadNat, BitVec.toNat_ofNat]
      change ((content_len.toNat + 1) % 2 ^ 64 + pad) % 2 ^ 64 = _
      rw [Nat.mod_eq_of_lt (lt64 hcl1Le (by decide)), Nat.mod_eq_of_lt (lt64 hinnerLe (by decide))])
    have hencLt : encLen < 2 ^ 64 := lt64 (Nat.add_le_add_right hinnerLe 16) (by decide)
    rw [hinnerBv, HmacHkdf.add_u64_nat innerLen 16 hencLt rfl]
    refine wp_ule_jnz (BitVec.ofNat 64 encLen) 65535 (fun henc0 => ?_)
      (fun henc0 => hInv fun hv => henc0 ((bv64_ofNat_toNat_lt hencLt).symm ▸ hv.2.2.2))
    have henc : encLen ≤ 65535 := bv64_ofNat_toNat_lt hencLt ▸ henc0
    rw [ite_eq_left ⟨hct, hcl, hpd, henc⟩] at hspec
    rcases hspec with ⟨keyIvBs, contentBs, R, hkivL, hclen, hm, hQ⟩
    have hin65 : innerLen ≤ 65535 := Nat.le_trans (Nat.le_add_right _ 16) henc
    have hclLt : content_len.toNat < 2 ^ 64 := lt64 hcl (by decide)
    have hpdLt : pad < 2 ^ 64 := lt64 hpd (by decide)
    have h44inLt : 44 + innerLen < 2 ^ 64 := lt64 (Nat.add_le_add_left hin65 44) (by decide)
    obtain ⟨out5, aux, inner_pt, hout5, hauxDef, hiptDef⟩ :
        ∃ a b c, a = out_ws + 5#64 ∧ b = a + BitVec.ofNat 64 encLen + 72#64 ∧ c = b + 44#64 :=
      ⟨_, _, _, rfl, rfl, rfl⟩
    have hclBv : content_len = BitVec.ofNat 64 content_len.toNat :=
      BitVec.eq_of_toNat_eq (bv64_ofNat_toNat_lt hclLt).symm
    have hReg := split_seal_region_cc out_ws content_len.toNat pad out5 aux inner_pt
      hout5 hauxDef hiptDef henc
    dsimp only at hReg ⊢; rw [hReg, ← hclBv] at hm; let aad := tls13RecordAad encLen
    refine stepAad_wp hAad (n := encLen) (by dsimp only [Arg.val]; exact bv64_ofNat_toNat_lt hencLt)
      (by fperm hm) fun m1 hm1 => ?_
    iterate 3 (rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2])
    rw [show out_ws + (5 : BitVec 64) = out5 from hout5.symm,
      show out5 + BitVec.ofNat 64 encLen + 72#64 = aux from hauxDef.symm]
    refine setup_key_nonce_cc hNonce hkivL (by fperm hm1) fun hknL hknTk hknDp m3 hm3 => ?_
    let nonce := tls13RecordNonce (keyIvBs.drop 32) (UInt64.ofBitVec seq_num)
    let knBs := keyIvBs.take 32 ++ nonce; refine wp_step_add _ _ _ ?_; dsimp only [Arg.val]
    rw [show aux + 44#64 = inner_pt from hiptDef.symm]
    refine copyBytesInlineK_wp (sbs := contentBs) (hclen ▸ Nat.le_refl _)
      (hclen ▸ Nat.le_of_lt hclLt) (by fperm hm3) fun m4 hm4 => ?_
    rw [List.take_of_length_le (hclen ▸ Nat.le_refl _)] at hm4
    iterate 2 (rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, OpCode.wp_trunc, vals, Arg.val,
      lift1, lift2])
    obtain ⟨bs0, hbs0L, hm4c⟩ := region_sep_elim (by fperm hm4 :
      (region (inner_pt + content_len) 1 ⋆ _) m4)
    rcases bs0 with _ | ⟨b0, _ | _⟩ <;> try (simp at hbs0L)
    refine wp_store_cell (t := i8) (by decide) (by
      dsimp only [Arg.val]
      rwa [show cell (t := i8) (inner_pt + content_len) b0.toBitVec = Eq ([b0].At _) by
        change Eq ((Int.toBytes 1 b0.toBitVec.toInt).At _) = _
        rw [int_toBytes1_bv8, UInt8.ofBitVec_toBitVec]]) fun m5 hm5 => ?_
    have hct8 : UInt8.ofBitVec ((ctype_and_pad &&& (255 : BitVec 64)).setWidth 8) = ctype8 :=
      UInt8.toBitVec_inj.mp (by
        change (ctype_and_pad &&& (255 : BitVec 64)).setWidth 8 = _
        rw [bv64_setWidth8_eq, hctNat, Nat.mod_mod])
    change (Eq ((Int.toBytes 1 ((ctype_and_pad &&& (255 : BitVec 64)).setWidth 8).toInt).At _) ⋆
      _) m5 at hm5; rw [int_toBytes1_bv8, hct8] at hm5
    refine wp_step_add _ _ _ ?_; dsimp only [Arg.val]
    obtain ⟨oldPad, holdPadL, hm5P⟩ := region_sep_elim (by fperm hm5 :
      (region (inner_pt + content_len + 1#64) pad ⋆ _) m5)
    refine stepMemzero_cc hZero (n := pad) (holdPadL ▸ hpdLt) holdPadL (BitVec.eq_of_toNat_eq (by
      dsimp only [Arg.val]; rw [hpadNat, bv64_ofNat_toNat_lt hpdLt])) hm5P fun m6 hm6 => ?_
    refine wp_step_copy _ _ ?_; let inner := tls13PackInnerPlaintext contentBs ctype8 pad
    have hinnerL : inner.length = innerLen := by rw [tls13PackInnerPlaintext_length, ← hclen]
    have hEqInner : (Eq (contentBs.At inner_pt) ⋆ Eq ([ctype8].At (inner_pt + content_len)) ⋆
        Eq ((List.replicate pad 0).At (inner_pt + content_len + 1#64))) =
        Eq (inner.At inner_pt) := by
      dsimp only [inner, tls13PackInnerPlaintext]
      rw [show content_len = BitVec.ofNat 64 contentBs.length from hclen ▸ hclBv,
        eq_append_At inner_pt (contentBs ++ [ctype8]) (List.replicate pad 0) (by
          rw [List.length_append, List.length_singleton, List.length_replicate, ← hclen]
          exact le64 hin65 (by decide)),
        eq_append_At inner_pt contentBs [ctype8] (by
          rw [List.length_singleton, ← hclen]
          exact le64 (Nat.add_le_add_right hcl 1) (by decide)),
        List.length_append, List.length_singleton, ← HmacHkdf.bv_add_ofNat_add]
    obtain ⟨ws0, hws0L, hm6W⟩ := region_sep_elim (by rw [← hEqInner]; fperm [bytes] hm6 :
      (region out5 (innerLen + 88) ⋆ (Eq (knBs.At aux) ⋆ Eq (inner.At inner_pt) ⋆
        Eq (aad.At out_ws) ⋆ Eq (keyIvBs.At key_iv) ⋆ Eq (contentBs.At content) ⋆ R)) m6)
    let ctTag := ChaChaPoly.aeadSealCombined (keyIvBs.take 32) nonce aad inner
    let Rs := Eq (keyIvBs.At key_iv) ⋆ Eq (contentBs.At content) ⋆ R
    refine HmacHkdf.stepCall (fun (ok, ()) m7 => ok = 1#64 ∧
        (Eq ((ctTag ++ List.replicate 72 0).At out5) ⋆ Eq (knBs.At aux) ⋆ Eq (aad.At out_ws) ⋆
          Eq (inner.At inner_pt) ⋆ Rs) m7)
      (hSeal _ m6 _ X (Or.inr ⟨ws0, knBs, aad, inner, Rs, by rw [hws0L, hinnerL], hknL,
        by rw [tls13RecordAad_length]; decide,
        by rw [hinnerL]; exact Nat.le_trans hin65 (by decide),
        by rw [hinnerL]; exact le64 (Nat.add_le_add_right hin65 88) (by decide),
        by dsimp only [Arg.val]; rw [tls13RecordAad_length]; rfl,
        by dsimp only [Arg.val]; rw [hinnerL], by dsimp only [Arg.val]; fperm [Rs] hm6W,
        fun _ h => ⟨rfl, by rwa [hknTk, hknDp] at h⟩⟩))
      fun ⟨ok, ⟨⟩⟩ m7 ⟨hok1, hm7⟩ => ?_; subst hok1
    refine wp_step_add _ _ _ ?_; dsimp only [Arg.val]
    refine stepMemzero_cc hZero (bs := knBs ++ inner) (n := 44 + innerLen)
      (by rw [List.length_append, hknL, hinnerL]; exact h44inLt)
      (by rw [List.length_append, hknL, hinnerL])
      (by dsimp only [Arg.val]; rw [Nat.add_comm 44 innerLen]
          exact HmacHkdf.add_u64_nat innerLen 44#64 (Nat.add_comm 44 innerLen ▸ h44inLt) rfl)
      (by rw [← eq_append_off hknL (by rw [hknL, hinnerL]; exact Nat.le_of_lt h44inLt), ← hiptDef]
          fperm [Rs] hm7) fun m8 hm8 => ?_; rw [wp_ret]
    have hctTagL : ctTag.length = encLen := by rw [ChaChaPoly.aeadSealCombined_length, hinnerL]
    rw [eq_append_At out5 ctTag (List.replicate 72 0) (by
      rw [hctTagL, List.length_replicate]; exact le64 (Nat.add_le_add_right henc 72) (by decide)),
      hctTagL] at hm8; refine hQ m8 ?_
    rw [show tls13RecordSeal .chacha20Poly1305Sha256 ⟨keyIvBs.take 32, keyIvBs.drop 32⟩
          (UInt64.ofBitVec seq_num) contentBs ctype8 pad = aad ++ ctTag by
        dsimp only [tls13RecordSeal, tls13AeadSeal, aad, ctTag, encLen, inner, nonce]; rw [hinnerL],
      ← eq_append_off (tls13RecordAad_length encLen) (by
        rw [tls13RecordAad_length, hctTagL]; exact le64 (Nat.add_le_add_left henc 5) (by decide)),
      ← hout5, show Eq ((List.replicate (innerLen + tls13RecordChaChaSealWorkBytes) 0).At
          (out_ws + BitVec.ofNat 64 (5 + encLen))) = (Eq ((List.replicate 72 0).At
          (out5 + BitVec.ofNat 64 encLen)) ⋆ Eq ((List.replicate (44 + innerLen) 0).At aux)) by
        rw [show innerLen + tls13RecordChaChaSealWorkBytes = 72 + (44 + innerLen) from
            (Nat.add_comm innerLen (72 + 44)).trans (Nat.add_assoc 72 44 innerLen),
          HmacHkdf.rep_add_u8 72 (44 + innerLen) 0,
          eq_append_At (out_ws + BitVec.ofNat 64 (5 + encLen)) _ _ (by
            rw [List.length_replicate, List.length_replicate]
            exact le64 (Nat.add_le_add_left (Nat.add_le_add_left hin65 44) 72) (by decide)),
          List.length_replicate, hauxDef, show out_ws + BitVec.ofNat 64 (5 + encLen) =
            out5 + BitVec.ofNat 64 encLen by
            rw [hout5]; exact (HmacHkdf.bv_add_ofNat_add _ 5 _).symm]]
    fperm [Rs, aad] hm8
  · exact wp_jnz_f (decide_eq_false fun hne => hct fun hz =>
      hne (BitVec.eq_of_toNat_eq (by rw [hctNat, hz]; rfl)))
      (by rw [wp_ret]; exact hInv fun hv => hct hv.1)
private theorem bv8_or_eq_zero_iff (a b : BitVec 8) : (a ||| b) = 0#8 ↔ a = 0#8 ∧ b = 0#8 :=
  ⟨fun h => ⟨BitVec.eq_of_getLsbD_eq fun i _ => by
      have hi := congrArg (·.getLsbD i) h; simp at hi ⊢; exact hi.1,
    BitVec.eq_of_getLsbD_eq fun i _ => by
      have hi := congrArg (·.getLsbD i) h; simp at hi ⊢; exact hi.2⟩,
   fun ⟨ha, hb⟩ => by subst ha hb; rfl⟩
private theorem bv8_xor_eq_zero_iff (a b : BitVec 8) : (a ^^^ b) = 0#8 ↔ a = b :=
  ⟨fun h => by simpa [BitVec.xor_assoc] using congrArg (· ^^^ b) h, fun h => h ▸ BitVec.xor_self⟩
private theorem ofBytes_or5_xor_eq_zero_iff {xs ys : List UInt8}
    (hx : xs.length = 5) (hy : ys.length = 5) :
    ((BitVec.ofInt 8 (Int.ofBytes (xs.take 1)) ^^^ BitVec.ofInt 8 (Int.ofBytes (ys.take 1))) |||
     (BitVec.ofInt 8 (Int.ofBytes ((xs.drop 1).take 1)) ^^^
       BitVec.ofInt 8 (Int.ofBytes ((ys.drop 1).take 1))) |||
     ((BitVec.ofInt 8 (Int.ofBytes ((xs.drop 2).take 1)) ^^^
        BitVec.ofInt 8 (Int.ofBytes ((ys.drop 2).take 1))) |||
      (BitVec.ofInt 8 (Int.ofBytes ((xs.drop 3).take 1)) ^^^
        BitVec.ofInt 8 (Int.ofBytes ((ys.drop 3).take 1)))) |||
     (BitVec.ofInt 8 (Int.ofBytes ((xs.drop 4).take 1)) ^^^
       BitVec.ofInt 8 (Int.ofBytes ((ys.drop 4).take 1)))) = 0#8 ↔ xs = ys := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | _⟩⟩⟩⟩⟩ <;> simp at hx
  rcases ys with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | _⟩⟩⟩⟩⟩ <;> simp at hy
  have hb : ∀ u : UInt8, BitVec.ofInt 8 (Int.ofBytes [u]) = u.toBitVec := fun u =>
    BitVec.eq_of_toNat_eq (by simp [Int.ofBytes, Int.zero_mul, Int.zero_add])
  simp only [List.take, List.drop, hb, bv8_or_eq_zero_iff, bv8_xor_eq_zero_iff,
    UInt8.toBitVec_inj, List.cons.injEq, and_true, and_assoc]
public theorem wp_check_record_hdr5 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {rec aux : Val i64} {hdr5 aad : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [.bool] → Expr Val Cont rs} (hRec5 : hdr5.length = 5) (haadL : aad.length = 5)
    (hm : (Eq (hdr5.At rec) ⋆ Eq (aad.At aux) ⋆ R) m)
    (hk : wp Γ Q X (k (decide (hdr5 = aad), ())) m) :
    wp Γ Q X (tqbe {
      %r0:i8 = load %rec  %a0:i8 = load %aux  %d0:i8 = xor %r0, %a0
      %rp1:l = add %rec, 1  %ap1:l = add %aux, 1
      %r1:i8 = load %rp1  %a1:i8 = load %ap1  %d1:i8 = xor %r1, %a1
      %rp2:l = add %rec, 2  %ap2:l = add %aux, 2
      %r2:i8 = load %rp2  %a2:i8 = load %ap2  %d2:i8 = xor %r2, %a2
      %rp3:l = add %rec, 3  %ap3:l = add %aux, 3
      %r3:i8 = load %rp3  %a3:i8 = load %ap3  %d3:i8 = xor %r3, %a3
      %rp4:l = add %rec, 4  %ap4:l = add %aux, 4
      %r4:i8 = load %rp4  %a4:i8 = load %ap4  %d4:i8 = xor %r4, %a4
      %o01:i8 = or %d0, %d1  %o23:i8 = or %d2, %d3
      %o03:i8 = or %o01, %o23  %hdiff:i8 = or %o03, %d4
      ⟨Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i8 .bool rfl) (.var hdiff, .imm 0, ())) k⟩
    }) m := by
  sym =>
    fsteps_nogrp
    tactic =>
      exact (congrArg (fun b => wp Γ Q X (k (b, ())) m) (by
        rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
        exact ofBytes_or5_xor_eq_zero_iff hRec5 haadL)).mpr hk
private theorem tls13UnpadInnerPlaintext_eq_none_iff :
    ∀ bs : List UInt8, tls13UnpadInnerPlaintext bs = none → bs = List.replicate bs.length 0
  | [], _ => rfl
  | b :: rest, h => by
    dsimp only [tls13UnpadInnerPlaintext] at h
    cases hr : tls13UnpadInnerPlaintext rest <;> rw [hr] at h
    · cases hbeq : (b == 0) <;> rw [hbeq] at h
      · cases h
      · exact eq_of_beq hbeq ▸ congrArg (0 :: ·) (tls13UnpadInnerPlaintext_eq_none_iff rest hr)
    · cases h
private theorem tls13UnpadInnerPlaintext_eq_some_pack :
    ∀ (bs content : List UInt8) (ct : UInt8),
      tls13UnpadInnerPlaintext bs = some (content, ct) → content.length + 1 ≤ bs.length ∧
      bs = tls13PackInnerPlaintext content ct (bs.length - 1 - content.length)
  | [], _, _, h => by cases h
  | b :: rest, content, ct, h => by
    dsimp only [tls13UnpadInnerPlaintext] at h
    cases hr : tls13UnpadInnerPlaintext rest with
    | some p =>
      rw [hr] at h; injection h with hp; injection hp with h1 h2; subst h1 h2
      obtain ⟨hle', heq⟩ := tls13UnpadInnerPlaintext_eq_some_pack rest p.1 p.2 hr
      refine ⟨Nat.succ_le_succ hle', ?_⟩; dsimp only [tls13PackInnerPlaintext] at heq ⊢
      rw [show (b :: rest).length - 1 - (b :: p.1).length = rest.length - 1 - p.1.length by
        simp only [List.length_cons, Nat.add_sub_cancel, Nat.sub_sub, Nat.add_comm 1 p.1.length]]
      simpa using congrArg (b :: ·) heq
    | none =>
      rw [hr] at h; cases hbeq : (b == 0) <;> rw [hbeq] at h
      · injection h with hp; injection hp with h1 h2; subst h1 h2
        refine ⟨by simp, ?_⟩; dsimp only [tls13PackInnerPlaintext]
        rw [show (b :: rest).length - 1 - ([] : List UInt8).length = rest.length by simp]
        simpa using congrArg (b :: ·) (tls13UnpadInnerPlaintext_eq_none_iff rest hr)
      · cases h
public theorem recordOpen_finish {Q : Post [i64]} {m7 : Mem 64} {out_ws : BitVec 64}
    {Rpost : Mem 64 → Prop} {c : Tls13Cipher} {keys : Tls13TrafficKeys} {seq_num : BitVec 64}
    {recBs : List UInt8} {innerLen : Nat} {opened : Option (List UInt8)}
    {okAead : Bool} {ptOut : List UInt8}
    (hSome : ∀ content ct m',
      tls13RecordOpen c keys (UInt64.ofBitVec seq_num) recBs = some (content, ct) →
      (Eq ((tls13UnpadMetaBytes content.length ct ++
          tls13PackInnerPlaintext content ct (innerLen - 1 - content.length)).At out_ws) ⋆
        Rpost) m' → Q (1#64, ()) m')
    (hNone : ∀ m', tls13RecordOpen c keys (UInt64.ofBitVec seq_num) recBs = none →
      (Eq ((List.replicate (16 + innerLen) 0).At out_ws) ⋆ Rpost) m' → Q (0#64, ()) m')
    (hRecOpen : tls13RecordOpen c keys (UInt64.ofBitVec seq_num) recBs =
      match opened with | none => none | some x => tls13UnpadInnerPlaintext x)
    (hOkA : okAead = true → opened = some ptOut) (hFailA : okAead = false → opened = none)
    (hptOutL : ptOut.length = innerLen)
    (hm7' : (Eq ((if okAead && (tls13UnpadRevLoop ptOut ptOut.length (false, 0, 0)).1 then
        let uSt := tls13UnpadRevLoop ptOut ptOut.length (false, 0, 0)
        tls13UnpadMetaBytes uSt.2.1 uSt.2.2 ++ ptOut
      else List.replicate (16 + innerLen) 0).At out_ws) ⋆ Rpost) m7) :
    Q (if okAead && (tls13UnpadRevLoop ptOut ptOut.length (false, 0, 0)).1 then 1#64 else 0#64,
      ()) m7 := by
  cases ha : okAead with
  | false => rw [hFailA ha] at hRecOpen; exact hNone m7 hRecOpen (by simpa [ha] using hm7')
  | true =>
    rw [hOkA ha] at hRecOpen; dsimp only at hRecOpen
    have huBridge := tls13UnpadInnerCt_spec_unpad ptOut; dsimp only at huBridge
    let uSt := tls13UnpadRevLoop ptOut ptOut.length (false, 0, 0)
    by_cases hu : (tls13UnpadRevLoop ptOut ptOut.length (false, 0, 0)).1 = true
    · have husome : tls13UnpadInnerPlaintext ptOut = some (ptOut.take uSt.2.1, uSt.2.2) := by
        rw [← huBridge.1]; dsimp only [uSt]; simp [hu]
      have htkL : (ptOut.take uSt.2.1).length = uSt.2.1 :=
        List.length_take_of_le (Nat.le_of_lt (huBridge.2.1 hu))
      have hpack := (tls13UnpadInnerPlaintext_eq_some_pack _ _ _ husome).2
      rw [hptOutL, htkL] at hpack; simp only [ha, Bool.true_and, hu, ↓reduceIte] at hm7' ⊢
      exact hSome _ _ m7 (hRecOpen.trans husome)
        (by rw [htkL]; dsimp only [uSt] at hpack; rwa [← hpack])
    · have huf := Bool.eq_false_iff.mpr hu
      have hunone : tls13UnpadInnerPlaintext ptOut = none := by rw [← huBridge.1]; simp [huf]
      simp only [ha, Bool.true_and, huf, Bool.false_eq_true, ↓reduceIte] at hm7' ⊢
      exact hNone m7 (hRecOpen.trans hunone) hm7'
/-- Functional contract for `tls13_record_open_chacha20`. -/
@[expose] public def tls13RecordOpenChaCha20Spec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let out_ws := args.1; let key_iv := args.2.1; let seq_num := args.2.2.1
    let recP := args.2.2.2.1; let rec_len := args.2.2.2.2.1
    if 21 ≤ rec_len.toNat ∧ rec_len.toNat < 65541 then
      let innerLen := rec_len.toNat - 21
      ∃ (keyIvBs recBs : List UInt8) (R : Mem 64 → Prop),
        keyIvBs.length = 44 ∧ rec_len.toNat = recBs.length ∧
        (region out_ws (16 + innerLen + tls13RecordChaChaOpenWorkBytes) ⋆
          Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At recP) ⋆ R) m ∧
        let keys : Tls13TrafficKeys := ⟨keyIvBs.take 32, keyIvBs.drop 32⟩
        Option.casesOn
          (tls13RecordOpen .chacha20Poly1305Sha256 keys (UInt64.ofBitVec seq_num) recBs)
          (if recBs.take 5 = tls13RecordAad (recBs.length - 5) then
            ∀ m', (Eq ((List.replicate (16 + innerLen) 0).At out_ws) ⋆
              Eq ((List.replicate tls13RecordChaChaOpenWorkBytes 0).At
                (out_ws + BitVec.ofNat 64 (16 + innerLen))) ⋆
              Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At recP) ⋆ R) m' → Q (0#64, ()) m'
          else
            ∀ m', (region out_ws (16 + innerLen + tls13RecordChaChaOpenWorkBytes) ⋆
              Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At recP) ⋆ R) m' → Q (0#64, ()) m')
          (fun p =>
            ∀ m',
              let outBs := tls13UnpadMetaBytes p.1.length p.2 ++
                tls13PackInnerPlaintext p.1 p.2 (innerLen - 1 - p.1.length)
              (Eq (outBs.At out_ws) ⋆
                Eq ((List.replicate tls13RecordChaChaOpenWorkBytes 0).At
                  (out_ws + BitVec.ofNat 64 (16 + innerLen))) ⋆
                Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At recP) ⋆ R) m' → Q (1#64, ()) m')
    else Q (0#64, ()) m
private theorem tls13RecordOpenChaCha20_wp (Γ : Env)
    (hAad : HasSpec Γ "tls13_build_record_aad" tls13BuildRecordAadSpec)
    (hNonce : HasSpec Γ "tls13_make_nonce" tls13MakeNonceSpec)
    (hOpen : HasSpec Γ "aead_chacha20_poly1305_open" ChaChaPoly.aeadOpenEnvSpec)
    (hUnpad : HasSpec Γ "tls13_unpad_inner_ct" tls13UnpadInnerCtSpec)
    (hMask : HasSpec Γ "ct_mask_bytes" ChaChaPoly.ctMaskBytesSpec)
    (hZero : HasSpec Γ "memzero_bytes" ChaChaPoly.memzeroBytesSpec) :
    ∀ xs m Q X, tls13RecordOpenChaCha20Spec xs m Q X →
      Func.wp Γ tls13RecordOpenChaCha20Fn.body xs m Q X := by
  rintro ⟨(out_ws : BitVec 64), (key_iv : BitVec 64), (seq_num : BitVec 64),
    (rec : BitVec 64), (rec_len : BitVec 64), ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, tls13RecordOpenChaCha20Fn, tls13RecordOpenBody, callRecordAeadOpenK,
    callRecordCtMaskK, callRecordMemzeroK, tls13RecordOpenChaCha20Spec] at hspec ⊢
  simp only [↓reduceIte]
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, CmpOp.evalBits, vals, Arg.val, liftCmp]
  by_cases hmin : 21 ≤ rec_len.toNat
  · refine wp_jnz_t (uleT hmin) ?_
    rw [wp_let]; dsimp only [Op.wp, OpCode.wp, CmpOp.evalBits, vals, Arg.val, liftCmp]
    by_cases hmax : rec_len.toNat < 65541
    · refine wp_jnz_t (by simpa [BitVec.ult] using decide_eq_true hmax) ?_
      iterate 5 (rw [wp_let]; dsimp only [Op.wp, OpCode.wp_sub, OpCode.wp_add, vals, Arg.val,
        lift2])
      rw [ite_eq_left ⟨hmin, hmax⟩] at hspec
      rcases hspec with ⟨keyIvBs, recBs, R, hkivL, hrecL, hm, hQ⟩
      let encLen := rec_len.toNat - 5; let innerLen := rec_len.toNat - 21
      have hrlLe : rec_len.toNat ≤ 65540 := Nat.le_of_lt_succ hmax
      have h5Le : 5 ≤ rec_len.toNat := Nat.le_trans (by decide : 5 ≤ 21) hmin
      have h16Le : 16 ≤ encLen := Nat.le_sub_of_add_le (Nat.add_comm 16 5 ▸ hmin)
      have hencLe : encLen ≤ 65540 := Nat.le_trans (Nat.sub_le _ 5) hrlLe
      have hin65 : innerLen ≤ 65535 := Nat.le_trans (Nat.sub_le_sub_right hrlLe 21) (by decide)
      have hin16Eq : innerLen + 16 = encLen := by
        change rec_len.toNat - (5 + 16) + 16 = _; rw [← Nat.sub_sub, Nat.sub_add_cancel h16Le]
      have hencLt : encLen < 2 ^ 64 := lt64 hencLe (by decide)
      have hinLt : innerLen < 2 ^ 64 := lt64 hin65 (by decide)
      have h16inLt : 16 + innerLen < 2 ^ 64 := lt64 (Nat.add_le_add_left hin65 16) (by decide)
      rw [show rec_len - (5 : BitVec 64) = BitVec.ofNat 64 encLen from BitVec.eq_of_toNat_eq (by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (show (5 : BitVec 64).toNat ≤ _ from h5Le))]
          exact (bv64_ofNat_toNat_lt hencLt).symm),
        show BitVec.ofNat 64 encLen - (16 : BitVec 64) = BitVec.ofNat 64 innerLen by
          rw [show (16 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
            HmacHkdf.bv64_sub_nat encLen 16 h16Le hencLt, Nat.sub_sub]]
      obtain ⟨out_pt, aux, hoptDef, hauxDef⟩ :
          ∃ a b, a = out_ws + 16#64 ∧ b = a + BitVec.ofNat 64 innerLen + 88#64 := ⟨_, _, rfl, rfl⟩
      have hspOut : region out_ws (16 + innerLen + tls13RecordChaChaOpenWorkBytes) =
          (region out_ws 16 ⋆ region out_pt (innerLen + 88) ⋆ region aux 5 ⋆
            region (aux + 5#64) 3 ⋆ region (aux + 8#64) 32 ⋆ region (aux + 40#64) 12) := by
        have htot : 16 + ((innerLen + 88) + 52) ≤ 2 ^ 64 := le64 (Nat.add_le_add_left
          (Nat.add_le_add_right (Nat.add_le_add_right hin65 88) 52) 16) (by decide)
        rw [show 16 + innerLen + tls13RecordChaChaOpenWorkBytes = 16 + ((innerLen + 88) + 52) by
            dsimp only [tls13RecordChaChaOpenWorkBytes]
            rw [show (140 : Nat) = 88 + 52 from rfl, Nat.add_assoc 16, ← Nat.add_assoc innerLen 88],
          region_split (n1 := 16) htot, region_split (n1 := innerLen + 88) (add_le_r htot),
          show (52 : Nat) = 5 + (3 + (32 + 12)) from rfl, region_split (n1 := 5) (by decide),
          region_split (n1 := 3) (by decide), region_split (n1 := 32) (by decide), ← hoptDef,
          show out_pt + BitVec.ofNat 64 (innerLen + 88) = aux by
            rw [hauxDef, ← bv_add_ofNat, ← BitVec.add_assoc],
          HmacHkdf.bv_add_ofNat_add aux 5 3, show (5 + 3 : Nat) = 8 from rfl,
          HmacHkdf.bv_add_ofNat_add aux 8 32]; simp only [Nat.reduceAdd, sep_assoc]
      rw [show out_ws + (16 : BitVec 64) = out_pt from hoptDef.symm,
        show out_pt + BitVec.ofNat 64 innerLen + 88#64 = aux from hauxDef.symm]
      have hmS := hm; rw [hspOut] at hmS; let aad := tls13RecordAad encLen
      have haadL := tls13RecordAad_length encLen
      have hRec5 : (recBs.take 5).length = 5 := List.length_take_of_le (hrecL ▸ h5Le)
      have hRecSplit : Eq (recBs.At rec) =
          (Eq ((recBs.take 5).At rec) ⋆ Eq ((recBs.drop 5).At (rec + 5#64))) := by
        conv => lhs; rw [← List.take_append_drop 5 recBs]
        rw [eq_append_At rec _ _ (by rw [hRec5, List.length_drop, ← hrecL]
                                     exact le64 (Nat.add_le_add_left hencLe 5) (by decide)), hRec5]
      have hopenBnd : ¬ (recBs.length < 5 + 16 ∨ 5 + 65536 ≤ recBs.length) :=
        hrecL ▸ fun h => h.elim (Nat.not_lt_of_ge hmin) (Nat.not_le_of_gt hmax)
      have hencRec : recBs.length - 5 = encLen := hrecL ▸ rfl
      refine stepAad_wp hAad (n := encLen)
        (by dsimp only [Arg.val]; exact bv64_ofNat_toNat_lt hencLt) (by fperm hmS) fun m1 hm1 => ?_
      rw [hRecSplit] at hm1
      refine wp_check_record_hdr5 hRec5 haadL (by fperm hm1) (wp_step_copy _ _ ?_)
      dsimp only [Arg.val]; by_cases hhdr : recBs.take 5 = aad
      · refine wp_jnz_t (decide_eq_true hhdr) (wp_step_add _ _ _ ?_); dsimp only [Arg.val]
        rw [show aux + (8 : BitVec 64) = aux + 8#64 from rfl]
        rw [show aux + 40#64 = aux + 8#64 + 32#64 from
          (HmacHkdf.bv_add_ofNat_add aux 8 32).symm] at hm1
        refine setup_key_nonce_cc hNonce hkivL (by fperm hm1) fun hknL hknTk hknDp m3 hm3 => ?_
        refine wp_step_add _ _ _ ?_; dsimp only [Arg.val]
        let nonce := tls13RecordNonce (keyIvBs.drop 32) (UInt64.ofBitVec seq_num)
        let knBs := keyIvBs.take 32 ++ nonce; let ctTag := recBs.drop 5
        let Ro := Eq (aad.At aux) ⋆ region out_ws 16 ⋆ region (aux + 5#64) 3 ⋆
          Eq (keyIvBs.At key_iv) ⋆ R
        obtain ⟨ws0, hws0L, hm3W⟩ := region_sep_elim (by dsimp only [Ro]; fperm hm3 :
          (region out_pt (innerLen + 88) ⋆ (Eq (knBs.At (aux + 8#64)) ⋆ Eq ((recBs.take 5).At rec) ⋆
            Eq ((recBs.drop 5).At (rec + 5#64)) ⋆ Ro)) m3)
        have hctTagL : ctTag.length = innerLen + 16 := by
          rw [List.length_drop, ← hrecL]; exact hin16Eq.symm
        let aRes := ChaChaPoly.aeadOpenCT (keyIvBs.take 32) nonce aad
          (ctTag.take innerLen) (ctTag.drop innerLen)
        have haSpec := ChaChaPoly.aeadOpenCT_spec (keyIvBs.take 32) nonce aad
          (ctTag.take innerLen) (ctTag.drop innerLen)
        have hptOutL : aRes.2.length = innerLen := by
          have h := haSpec.1; rwa [List.length_take_of_le (hctTagL ▸ Nat.le_add_right _ 16)] at h
        refine HmacHkdf.stepCall (fun (rcA, ()) m4 => rcA = (if aRes.1 then 1#64 else 0#64) ∧
            (Eq ((aRes.2 ++ List.replicate 88 0).At out_pt) ⋆ Eq (knBs.At (aux + 8#64)) ⋆
              Eq ((recBs.take 5).At rec) ⋆ Eq (ctTag.At (rec + 5#64)) ⋆ Ro) m4)
          (hOpen _ m3 _ X (Or.inr ⟨ws0, knBs, recBs.take 5, ctTag, innerLen, Ro, hctTagL, hws0L,
            hknL, by rw [hRec5]; decide, Nat.le_trans hin65 (by decide),
            le64 (Nat.add_le_add_right hin65 88) (by decide),
            by dsimp only [Arg.val]; rw [hRec5]; rfl,
            by dsimp only [Arg.val]; rw [hctTagL, hin16Eq], by dsimp only [Arg.val]; fperm hm3W,
            fun _ h => by
              dsimp only [Arg.val] at h ⊢; rw [hknTk, hknDp, hhdr] at h ⊢; exact ⟨rfl, h⟩⟩))
          fun ⟨rcA, ⟨⟩⟩ m4 ⟨hrcA, hm4⟩ => ?_; subst hrcA
        rw [eq_append_At out_pt aRes.2 (List.replicate 88 0) (by
          rw [hptOutL, List.length_replicate]
          exact le64 (Nat.add_le_add_right hin65 88) (by decide)), hptOutL] at hm4
        let uSt := tls13UnpadRevLoop aRes.2 aRes.2.length (false, 0, 0)
        let Ru := Eq ((List.replicate 88 0).At (out_pt + BitVec.ofNat 64 innerLen)) ⋆
          Eq (knBs.At (aux + 8#64)) ⋆ Eq ((recBs.take 5).At rec) ⋆ Eq (ctTag.At (rec + 5#64)) ⋆
          Eq (aad.At aux) ⋆ region (aux + 5#64) 3 ⋆ Eq (keyIvBs.At key_iv) ⋆ R
        refine HmacHkdf.stepCall (fun (rcU, ()) m5 => rcU = (if uSt.1 then 1#64 else 0#64) ∧
            (Eq (aRes.2.At out_pt) ⋆ Eq ((tls13UnpadMetaBytes uSt.2.1 uSt.2.2).At out_ws) ⋆ Ru) m5)
          (hUnpad _ m4 _ X ⟨aRes.2, Ru,
            by dsimp only [vals, Arg.val]; rw [bv64_ofNat_toNat_lt hinLt, hptOutL],
            by dsimp only [vals, Arg.val]; fperm [Ro, Ru] hm4, fun _ h => ⟨rfl, h⟩⟩)
          fun ⟨rcU, ⟨⟩⟩ m5 ⟨hrcU, hm5⟩ => ?_; subst hrcU
        iterate 3 (rw [wp_let]; dsimp only [Op.wp, OpCode.wp_and, OpCode.wp_add, OpCode.wp,
          CmpOp.evalBits, vals, Arg.val, lift2, liftCmp])
        rw [show ((if aRes.1 then (1#64 : BitVec 64) else 0#64) &&&
              (if uSt.1 then 1#64 else 0#64)) =
              if aRes.1 && uSt.1 then 1#64 else 0#64 by cases aRes.1 <;> cases uSt.1 <;> decide,
          show decide ((if aRes.1 && uSt.1 then (1#64 : BitVec 64) else 0#64) = 1) =
              (aRes.1 && uSt.1) by cases aRes.1 && uSt.1 <;> decide]
        let outComb := tls13UnpadMetaBytes uSt.2.1 uSt.2.2 ++ aRes.2
        let maskedOut := if aRes.1 && uSt.1 then outComb else List.replicate (16 + innerLen) 0
        have houtCombL : outComb.length = 16 + innerLen := by
          rw [List.length_append, tls13UnpadMetaBytes_length, hptOutL]
        let Rm := Eq ((List.replicate 88 0).At (out_pt + BitVec.ofNat 64 innerLen)) ⋆
          Eq (knBs.At (aux + 8#64)) ⋆ Eq (aad.At aux) ⋆ region (aux + 5#64) 3 ⋆
          Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At rec) ⋆ R
        refine HmacHkdf.stepCall (fun () m6 => (Eq (maskedOut.At out_ws) ⋆ Rm) m6)
          (hMask _ m5 _ X ⟨outComb, Rm, houtCombL ▸ h16inLt, by
              rw [houtCombL, BitVec.add_comm, Nat.add_comm 16 innerLen]
              exact HmacHkdf.add_u64_nat innerLen (c := 16) 16 (Nat.add_comm 16 innerLen ▸ h16inLt),
            by dsimp only [Arg.val, Rm]
               rw [← eq_append_off (tls13UnpadMetaBytes_length _ _)
                 (by rw [tls13UnpadMetaBytes_length, hptOutL]; exact Nat.le_of_lt h16inLt),
                 ← hoptDef, hRecSplit]; fperm [Ru, ctTag] hm5,
            fun _ h => by dsimp only [maskedOut]; rwa [houtCombL] at h⟩) fun () m6 hm6 => ?_
        refine wp_step_copy _ _ ?_; dsimp only [Arg.val]
        let Rz := Eq (maskedOut.At out_ws) ⋆
          Eq ((List.replicate 88 0).At (out_pt + BitVec.ofNat 64 innerLen)) ⋆
          Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At rec) ⋆ R
        obtain ⟨pad3, hpad3L, hm6P⟩ := region_sep_elim (by fperm [Rm, Rz] hm6 :
          (region (aux + 5#64) 3 ⋆ (Eq (aad.At aux) ⋆ Eq (knBs.At (aux + 8#64)) ⋆ Rz)) m6)
        let aux52 := aad ++ pad3 ++ knBs
        refine stepMemzero_cc hZero (bs := aux52) (n := 52)
          (by rw [List.length_append, List.length_append, haadL, hpad3L, hknL]; decide)
          (by rw [List.length_append, List.length_append, haadL, hpad3L, hknL]) rfl
          (by rw [show Eq (aux52.At aux) = (Eq (aad.At aux) ⋆ Eq (pad3.At (aux + 5#64)) ⋆
                Eq (knBs.At (aux + 8#64))) by
                dsimp only [aux52]; rw [eq_append_At aux (aad ++ pad3) knBs
                  (by rw [List.length_append, haadL, hpad3L, hknL]; decide),
                  eq_append_At aux aad pad3 (by rw [haadL, hpad3L]; decide),
                  haadL, List.length_append, haadL, hpad3L]]
              fperm hm6P) fun m7 hm7 => ?_; rw [wp_ret]
        exact recordOpen_finish (c := .chacha20Poly1305Sha256)
          (keys := ⟨keyIvBs.take 32, keyIvBs.drop 32⟩)
          (opened := ChaChaPoly.aead_chacha20_poly1305_open (keyIvBs.take 32) nonce aad
            (ctTag.take innerLen) (ctTag.drop innerLen)) (okAead := aRes.1) (ptOut := aRes.2)
          (fun _ _ m' hEq hm' => by
            rw [hEq] at hQ; exact hQ m' (by simpa only [sep_assoc] using hm'))
          (fun m' hEq hm' => by
            rw [hEq, hencRec, ite_eq_left hhdr] at hQ
            exact hQ m' (by simpa only [sep_assoc] using hm'))
          (by dsimp only [tls13RecordOpen, tls13AeadOpen]
              rw [ite_eq_right hopenBnd, hencRec, hhdr, beq_self_eq_true, ite_eq_left rfl,
                ite_eq_right (hctTagL.symm ▸ Nat.not_lt_of_ge (Nat.le_add_left 16 _)),
                show (recBs.drop 5).length - 16 = innerLen from
                  hctTagL.symm ▸ Nat.add_sub_cancel _ 16]
              cases ChaChaPoly.aead_chacha20_poly1305_open (keyIvBs.take 32) nonce aad
                (ctTag.take innerLen) (ctTag.drop innerLen) <;> rfl)
          (fun h => haSpec.2.1 h) (fun h => (haSpec.2.2 h).1) hptOutL (by
            rw [show Eq ((List.replicate tls13RecordChaChaOpenWorkBytes 0).At
                (out_ws + BitVec.ofNat 64 (16 + innerLen))) = (Eq ((List.replicate 88 0).At
                (out_pt + BitVec.ofNat 64 innerLen)) ⋆ Eq ((List.replicate 52 0).At aux)) by
              rw [show tls13RecordChaChaOpenWorkBytes = 88 + 52 from rfl,
                HmacHkdf.rep_add_u8 88 52 0,
                eq_append_At (out_ws + BitVec.ofNat 64 (16 + innerLen)) _ _ (by decide),
                List.length_replicate, hauxDef, show out_ws + BitVec.ofNat 64 (16 + innerLen) =
                  out_pt + BitVec.ofNat 64 innerLen by
                  rw [hoptDef]; exact (HmacHkdf.bv_add_ofNat_add _ 16 _).symm]]
            fperm [Rz] hm7)
      · refine wp_jnz_f (decide_eq_false hhdr) ?_
        let Ra := region out_ws 16 ⋆ region out_pt (innerLen + 88) ⋆ region (aux + 5#64) 3 ⋆
          region (aux + 8#64) 32 ⋆ region (aux + 40#64) 12 ⋆ Eq (keyIvBs.At key_iv) ⋆
          Eq (recBs.At rec) ⋆ R
        refine stepMemzero_cc hZero (bs := aad) (n := 5) (R := Ra) (by rw [haadL]; decide) haadL rfl
          (by rw [← hRecSplit] at hm1; fperm [Ra] hm1) fun m2 hm2 => ?_; rw [wp_ret]
        rw [show tls13RecordOpen .chacha20Poly1305Sha256 ⟨keyIvBs.take 32, keyIvBs.drop 32⟩
              (UInt64.ofBitVec seq_num) recBs = none by
          dsimp only [tls13RecordOpen]; rw [ite_eq_right hopenBnd, hencRec]
          simp only [aad, Bool.eq_false_iff.mpr fun h => hhdr (eq_of_beq h),
            Bool.false_eq_true, ↓reduceIte]] at hQ
        dsimp only at hQ; rw [hencRec, ite_eq_right hhdr] at hQ
        refine hQ m2 ?_; rw [hspOut]; sep_frame [Ra] hm2 using [rep0_to_reg]
    · refine wp_jnz_f (by simpa [BitVec.ult] using decide_eq_false hmax) ?_
      rw [wp_ret]; rw [ite_eq_right fun hv => hmax hv.2] at hspec; exact hspec
  · refine wp_jnz_f (uleF hmin) ?_
    rw [wp_ret]; rw [ite_eq_right fun hv => hmin hv.1] at hspec; exact hspec
/-- Complete functional contract environment for `tls13RecordChaChaMod` (`21` functions). -/
@[expose] public def tls13RecordChaChaEnv : Env := fun f as rs =>
  let fb := ChaChaPoly.chaChaPolyEnv f
  if f == "tls13_make_nonce" then
    if h : as = [i64, i64, i64] ∧ rs = [] then h.1 ▸ h.2 ▸ tls13MakeNonceSpec else fb as rs
  else if f == "tls13_build_record_aad" then
    if h : as = [i64, i64] ∧ rs = [] then h.1 ▸ h.2 ▸ tls13BuildRecordAadSpec else fb as rs
  else if f == "tls13_unpad_inner_ct" then
    if h : as = [i64, i64, i64] ∧ rs = [i64] then h.1 ▸ h.2 ▸ tls13UnpadInnerCtSpec else fb as rs
  else if f == "tls13_record_seal_chacha20" then
    if h : as = [i64, i64, i64, i64, i64, i64] ∧ rs = [i64] then
      h.1 ▸ h.2 ▸ tls13RecordSealChaCha20Spec
    else fb as rs
  else if f == "tls13_record_open_chacha20" then
    if h : as = [i64, i64, i64, i64, i64] ∧ rs = [i64] then
      h.1 ▸ h.2 ▸ tls13RecordOpenChaCha20Spec
    else fb as rs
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
private theorem tls13RecordChaChaMod_fn_wf : ∀ f ∈ tls13RecordChaChaMod.fns, f.Wf := fun f h => by
  rcases List.mem_append.mp h with hC | hT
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
      · refine moduleOk_fn_wp ChaChaPoly.chaChaPolyMod_ok chaChaPolyEnv_refines_recordChaCha hC
          (fun _ _ _ _ hsp => by
            simp only [ChaChaPoly.chaChaPolyFns, List.mem_cons, List.not_mem_nil, or_false] at hC
            rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hsp) xs m Q X hc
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
