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
/-! # Core TLS 1.3 IR Well-Formedness, Shared Helpers, & `DeriveSecret256`/`DeriveKeyIv256` -/
set_option autoImplicit false
set_option backward.match.sparseCases false
namespace LeanQbe.T.Examples.Crypto.Tls13
open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.SemExt
open LeanQbe.T.Examples.Crypto LeanQbe.T.Examples.Crypto.CtKit
open scoped LeanQbe.T.FC
/-! ## 1. `Fn.Wf`, Acyclicity, & Static DOIT Safety -/
public theorem tls13EncodeHkdfLabel_wf : Fn.Wf tls13EncodeHkdfLabelFn := by t_wf_reify
public theorem tls13DeriveSecret384_wf : Fn.Wf tls13DeriveSecret384Fn := by t_wf_reify
public theorem tls13DeriveKeyIv384_wf : Fn.Wf tls13DeriveKeyIv384Fn := by t_wf_reify
public theorem tls13KeySched384Entry_wf : Fn.Wf tls13KeySched384EntryFn := by t_wf_reify
public theorem tls13MakeNonce_wf : Fn.Wf tls13MakeNonceFn := by t_wf_reify
public theorem tls13BuildRecordAad_wf : Fn.Wf tls13BuildRecordAadFn := by t_wf_reify
public theorem tls13UnpadInnerCt_wf : Fn.Wf tls13UnpadInnerCtFn := by t_wf_reify
public theorem tls13RecordSealAes128_wf : Fn.Wf tls13RecordSealAes128Fn := by t_wf_reify
public theorem tls13RecordOpenAes128_wf : Fn.Wf tls13RecordOpenAes128Fn := by t_wf_reify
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
public abbrev CoreAux.HasSpec (Γ : Env) (f : Sym) {as bs : List Ty}
    (S : Spec as bs) : Prop :=
  ∀ xs m Q X, S xs m Q X → Γ f as bs xs m Q X
open CoreAux
private theorem add_ofNat0 (a : BitVec 64) : a + BitVec.ofNat 64 0 = a := BitVec.add_zero a
public theorem CoreAux.and11 : (1#64 : BitVec 64) &&& 1#64 = 1#64 := rfl
public theorem CoreAux.le64 {a b : Nat} (h1 : a ≤ b) (h2 : b ≤ 200000) : a ≤ 2 ^ 64 :=
  Nat.le_trans (Nat.le_trans h1 h2) (by decide)
public theorem CoreAux.lt64 {a b : Nat} (h1 : a ≤ b) (h2 : b ≤ 200000) : a < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) (by decide)
public theorem CoreAux.uleT {a b : BitVec 64} (h : a.toNat ≤ b.toNat) : a.ule b = true := by
  simpa [BitVec.ule] using decide_eq_true h
public theorem CoreAux.uleF {a b : BitVec 64} (h : ¬ a.toNat ≤ b.toNat) : a.ule b = false := by
  simpa [BitVec.ule] using decide_eq_false h
public theorem CoreAux.bv64_ofNat_toNat_lt {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
public theorem CoreAux.wp_jnz_t {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Bool} {t e : Expr Val Cont rs} (hc : c = true) (ht : wp Γ Q X t m) :
    wp Γ Q X (.jnz (.var c) t e) m := ⟨fun _ => ht, fun h => Bool.noConfusion (hc.symm.trans h)⟩
public theorem CoreAux.wp_jnz_f {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Bool} {t e : Expr Val Cont rs} (hc : c = false) (he : wp Γ Q X e m) :
    wp Γ Q X (.jnz (.var c) t e) m := ⟨fun h => Bool.noConfusion (hc.symm.trans h), fun _ => he⟩
public theorem CoreAux.wp_step_copy {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {t : Ty} (a : Arg Val t) (k : Tup Val [t] → Expr Val Cont rs)
    (hk : wp Γ Q X (k (a.val, ())) m) :
    wp Γ Q X (.let_ (.mk (.copy t) (a, ())) k) m := by
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp_copy, vals]; exact hk
public theorem CoreAux.wp_step_add {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a b : Arg Val i64) (k : Tup Val [i64] → Expr Val Cont rs)
    (hk : wp Γ Q X (k (a.val + b.val, ())) m) :
    wp Γ Q X (.let_ (.mk (.add i64) (a, b, ())) k) m := by
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, lift2]; exact hk
public theorem CoreAux.wp_ule_jnz {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (a b : BitVec 64)
    {t : Expr Val Cont [i64]} (ht : a.toNat ≤ b.toNat → wp Γ Q X t m)
    (hf : ¬ a.toNat ≤ b.toNat → Q (0#64, ()) m) :
    wp Γ Q X (.let_ (.mk (.cmp .ule i64 .bool rfl) (.var a, .imm b, ())) fun r =>
      .jnz (.var r.1) t (.ret (.imm 0, ()))) m := by
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, CmpOp.evalBits, vals, Arg.val, liftCmp]
  by_cases h : a.toNat ≤ b.toNat
  · exact wp_jnz_t (uleT h) (ht h)
  · exact wp_jnz_f (uleF h) (by rw [wp_ret]; exact hf h)
public theorem CoreAux.eq_append6_off {base : BitVec 64} {a b c d e f : List UInt8}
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
public theorem CoreAux.add_le_r {a b c : Nat} (h : a + b ≤ c) : b ≤ c :=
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
public theorem CoreAux.tls13UnpadInnerCt_spec_unpad (inner : List UInt8) :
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
public theorem CoreAux.hmacSha256Alias_wp (Γ : Env)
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
public theorem CoreAux.hkdfExtractAlias_wp (Γ : Env)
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
  have h := region_split (a := p) (n1 := encLen) (n2 := 520 - encLen)
    (by rw [Nat.add_sub_of_le hle]; decide)
  rwa [Nat.add_sub_of_le hle] at h
public theorem CoreAux.tls13DeriveSecret256_wp (Γ : Env)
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
@[expose] public def tls13DeriveKeyIv256Spec : Spec [i64, i64] [i64] :=
  fun (out_ws, traffic, ()) m Q _ =>
    ∃ (trBs : List UInt8) (R : Mem 64 → Prop), trBs.length = 32 ∧
      (region out_ws tls13DeriveKeyIv256WorkBytes ⋆ Eq (trBs.At traffic) ⋆ R) m ∧
      let tk := deriveTrafficKeys .aes128GcmSha256 trBs
      ∀ m', (Eq ((tk.key ++ tk.iv).At out_ws) ⋆
        region (out_ws + 28#64) (tls13DeriveKeyIv256WorkBytes - 28) ⋆
        Eq (trBs.At traffic) ⋆ R) m' → Q (1#64, ()) m'
public theorem CoreAux.tls13DeriveKeyIv256_wp (Γ : Env)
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
end LeanQbe.T.Examples.Crypto.Tls13
