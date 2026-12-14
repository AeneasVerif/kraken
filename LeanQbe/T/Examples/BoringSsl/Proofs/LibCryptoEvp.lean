/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Proofs.Base
public import LeanQbe.T.Examples.BoringSsl.LibCrypto
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.ListSimp
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.ListSimp
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# BoringSSL `libcrypto` EVP, AEAD, BIO_MEM, HKDF-Expand-Label & Transcript Proofs (`LibCryptoEvp`)

FrameCalc V2.9 functional `Func.wpRoInd` verification of `bssl_lc_evp` in `LibCrypto.lean`,
refining `BoringSsl.Spec` and `Crypto.Tls13` (`<= std3`, `0` ISA imports, `0` `legacy-sep-ac`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.LibCryptoEvp

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.BoringSsl.Spec LeanQbe.T.Examples.BoringSsl.Types
open LeanQbe.T.Examples.BoringSsl.LibCrypto LeanQbe.T.Examples.BoringSsl.FullMod
open LeanQbe.T.Examples.BoringSsl.Proofs.Base
open scoped LeanQbe.T.FC
public section

/-! ## 0. Shared Callee Contracts (`bssl_lc_core` & `bsslCryptoBaseEnv`) & Helpers -/

@[expose] public def bsslMemcpySpec : Spec [i64, i64, i64] [] :=
  fun (dst, src, n, ()) m Q _ =>
    ∃ (dbs sbs : List UInt8) (R : Mem 64 → Prop),
      dbs.length = n.toNat ∧ sbs.length = n.toNat ∧ n.toNat < 2 ^ 64 ∧
      (Eq (dbs.At dst) ⋆ Eq (sbs.At src) ⋆ R) m ∧
      ∀ m', (Eq (sbs.At dst) ⋆ Eq (sbs.At src) ⋆ R) m' → Q () m'
@[expose] public def bsslMemzeroSpec : Spec [i64, i64] [] :=
  fun (dst, n, ()) m Q _ =>
    ∃ (dbs : List UInt8) (R : Mem 64 → Prop),
      dbs.length = n.toNat ∧ n.toNat < 2 ^ 64 ∧ (Eq (dbs.At dst) ⋆ R) m ∧
      ∀ m', (Eq ((List.replicate n.toNat 0).At dst) ⋆ R) m' → Q () m'
@[expose] public def bsslStoreU64BeSpec : Spec [i64, i64] [] :=
  fun (p, v, ()) m Q _ =>
    ∃ (old : List UInt8) (R : Mem 64 → Prop), old.length = 8 ∧ (Eq (old.At p) ⋆ R) m ∧
      ∀ m', (Eq ((HmacHkdf.u64ToBEBytes v.toNat).At p) ⋆ R) m' → Q () m'
@[expose] public def IovecMem (p outPtr inPtr len : BitVec 64) : Mem 64 → Prop :=
  cell64 p outPtr ⋆ cell64 (p + 8#64) inPtr ⋆ cell64 (p + 16#64) len
@[expose] public def IvecMem (p inPtr len : BitVec 64) : Mem 64 → Prop :=
  cell64 p inPtr ⋆ cell64 (p + 8#64) len
fc_unfold IovecMem
fc_unfold IvecMem
private theorem wpRoInd_call_m {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as bs rs : List Ty} {hint : InlineHint} {f : Sym} {S : Spec as bs} (hS : Γ.Has f S)
    {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64} {Q : Post rs}
    {X : XPost} (hpre : S (vals args) m (fun r m' => wpRoInd ro Γ Ψ Q X (k r) m') X) :
    wpRoInd ro Γ Ψ Q X (.call f (hint := hint) args k) m :=
  ⟨_, _, hS _ _ _ _ hpre, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
private theorem wpRoInd_call_memcpy {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {hint : InlineHint} (hS : Γ.Has "bssl_memcpy_u8" bsslMemcpySpec)
    {args : Tup (Arg Val) [i64, i64, i64]} {k : Tup Val [] → Expr Val Cont rs}
    {m : Mem 64} {Q : Post rs} {X : XPost}
    (hpre : bsslMemcpySpec (vals args) m (fun r m' => wpRoInd ro Γ Ψ Q X (k r) m') X) :
    wpRoInd ro Γ Ψ Q X (.call "bssl_memcpy_u8" (hint := hint) args k) m :=
  wpRoInd_call_m hS hpre
private theorem wpRoInd_call_memzero {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {hint : InlineHint} (hS : Γ.Has "bssl_memzero_u8" bsslMemzeroSpec)
    {args : Tup (Arg Val) [i64, i64]} {k : Tup Val [] → Expr Val Cont rs}
    {m : Mem 64} {Q : Post rs} {X : XPost}
    (hpre : bsslMemzeroSpec (vals args) m (fun r m' => wpRoInd ro Γ Ψ Q X (k r) m') X) :
    wpRoInd ro Γ Ψ Q X (.call "bssl_memzero_u8" (hint := hint) args k) m :=
  wpRoInd_call_m hS hpre
private theorem wpRoInd_group1 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs ts : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64}
    {b : Tup Cont [ts] → Tup Val ts → Expr Val Cont rs}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (Inv : Tup Val ts → Mem 64 → Prop)
    (hentry : ∀ J : Cont ts, (∀ xs m', Inv xs m' → J xs m') →
      wpRoInd ro Γ Ψ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) xs m', Inv xs m' →
      wpRoInd ro Γ Ψ Q X (b (J, ()) xs) m') :
    wpRoInd ro Γ Ψ Q X (.group (sig := [ts]) (fun Js => .cons (b Js) .nil) entry) m := by
  simp only [wpRoInd]; rintro ⟨J, ⟨⟩⟩ ⟨hJ, _⟩
  exact hentry J fun xs m' hi => hJ xs m' (hbody J xs m' hi)
private theorem wpRoInd_callInd_m {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as bs rs : List Ty} {fn : Arg Val i64} {args : Tup (Arg Val) as}
    {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64} {Q : Post rs} {X : XPost} {Q' : Post bs}
    (hpre : Ψ fn.val as bs (vals args) m Q' (fun _ _ _ _ => False))
    (hcont : ∀ r m', Q' r m' → wpRoInd ro Γ Ψ Q X (k r) m') :
    wpRoInd ro Γ Ψ Q X (.callInd fn args k) m :=
  ⟨Q', _, hpre, hcont, fun _ _ _ _ hf => False.elim hf⟩
private theorem wpRoInd_while_record_mem {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]} {entry : Tup Cont [ts] → Expr Val Cont rs}
    {α : Type _} (proj : α → Tup Val ts) (μ : α → Nat) (Inv : α → Mem 64 → Prop)
    (hentry : ∀ J : Cont ts, (∀ st ml, Inv st ml → J (proj st) ml) →
      wpRoInd ro Γ Ψ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) (st : α) (ml : Mem 64), Inv st ml →
      (∀ st' ml', μ st' < μ st → Inv st' ml' → J (proj st') ml') →
      wpRoInd ro Γ Ψ Q X (Blocks.get (bodies (J, ())) .here (proj st)) ml) :
    wpRoInd ro Γ Ψ Q X (.group (sig := [ts]) bodies entry) m := by
  simp only [wpRoInd]; rintro ⟨J, ⟨⟩⟩ hc
  cases hcons : bodies (J, ()) with
  | cons b _ =>
    have hc' : ∀ xs ml, wpRoInd ro Γ Ψ Q X (b xs) ml → J xs ml := by rw [hcons] at hc; exact hc.1
    have hP : ∀ n st ml, μ st = n → Inv st ml → J (proj st) ml := by
      intro n; induction n using Nat.strongRecOn with
      | _ n ih =>
        intro st ml hμ hi; refine hc' (proj st) ml ?_
        have hb := hbody J st ml hi fun st' ml' hlt hi' => ih (μ st') (hμ ▸ hlt) st' ml' rfl hi'
        simpa only [hcons, Blocks.get] using hb
    exact hentry J fun st ml hi => hP (μ st) st ml rfl hi
private theorem wpRoInd_zero_init_loop {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {p : BitVec 64} {n : Nat} {k : Expr Val Cont rs}
    {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hn : n < 2 ^ 64) (hlen : bs.length = n) (hm : (Eq (bs.At p) ⋆ R) m)
    (hk : ∀ m', (Eq ((List.replicate n 0).At p) ⋆ R) m' →
      (m.inter ro.mem = ∅ → m'.inter ro.mem = ∅) → wpRoInd ro Γ Ψ Q X k m') :
    wpRoInd ro Γ Ψ Q X (.group (sig := [[i64]]) (fun Js => .cons (fun idx =>
      .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool rfl,
              args := (.var idx.1, .imm (BitVec.ofNat 64 n), ()) } fun c =>
      .jnz (.var c.1)
        (.let_ { sig := [i64, i64], code := .add i64, args := (.var p, .var idx.1, ()) } fun a =>
         .store (t := i8) (.imm 0#8) (.var a.1)
           (.let_ { sig := [i64, i64], code := .add i64, args := (.var idx.1, .imm 1#64, ()) }
             fun i1 => .jump Js.1 (.var i1.1, ()))) k) .nil)
      (fun Js => .jump Js.1 (.imm 0#64, ()))) m := by
  refine wpRoInd_while_record_mem (α := Nat) (fun i => (BitVec.ofNat 64 i, ())) (fun i => n - i)
    (fun i ml => i ≤ n ∧ (Eq ((List.replicate i 0 ++ bs.drop i).At p) ⋆ R) ml ∧
      (m.inter ro.mem = ∅ → ml.inter ro.mem = ∅))
    (fun J hJ => hJ 0 m ⟨Nat.zero_le _, by simpa using hm, id⟩)
    (fun J i ml ⟨hi, hml, hdisj⟩ ih => ?_)
  dsimp only [Blocks.get, wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
    CmpOp.evalBits, i64, i8]
  constructor
  · intro hlt
    have hi_lt : i < n := by
      change BitVec.ult (BitVec.ofNat 64 i) (BitVec.ofNat 64 n) = true at hlt
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt hn, decide_eq_true_eq] at hlt; exact hlt
    have hcurL : (List.replicate i 0 ++ bs.drop i).length = n := by
      simp [List.length_drop, hlen]; omega
    obtain ⟨hst, hml'⟩ := store_byte_off p (List.replicate i 0 ++ bs.drop i) n i 0#8 R ml hcurL
      hi_lt hn hml
    have hset : (List.replicate i 0 ++ bs.drop i).set i (UInt8.ofNat (0#8).toNat) =
        List.replicate (i + 1) 0 ++ bs.drop (i + 1) := by
      rw [show UInt8.ofNat (0#8).toNat = (0 : UInt8) from rfl,
        List.set_append_right _ _ (by simp), List.length_replicate, Nat.sub_self,
        List.drop_eq_getElem_cons (by omega : i < bs.length), List.set_cons_zero,
        List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [hset] at hml'
    refine ⟨hst, ?_⟩
    dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift2, i64]
    rw [show BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) from BitVec.eq_of_toNat_eq
      (by simp [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)])]
    exact ih (i + 1) _ (by omega) ⟨by omega, hml', fun hd =>
      storeMem_inter_eq_empty_of_disjoint (hdisj hd) hst⟩
  · intro hge
    have hi_eq : i = n := by
      change BitVec.ult (BitVec.ofNat 64 i) (BitVec.ofNat 64 n) = false at hge
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt hn, decide_eq_false_iff_not] at hge; omega
    subst hi_eq; rw [← hlen, List.drop_length, List.append_nil, hlen] at hml
    exact hk ml hml hdisj
private theorem bytes_eq_eq_At (p : BitVec 64) (bs : List UInt8) :
    bytes p bs = Eq (bs.At p) := ChaChaPoly.bytes_eq_eq_At p bs
private theorem sep_eq_m_elim {P : Mem 64 → Prop} {p : BitVec 64} {bs : List UInt8}
    {m ma : Mem 64} (hm : P m) (hall : (Eq m ⋆ bytes p bs) ma) : (P ⋆ Eq (bs.At p)) ma := by
  rw [bytes_eq_eq_At] at hall; rcases sep_iff.mp hall with ⟨_, m2, hu, hd, rfl, h2⟩
  exact sep_iff.mpr ⟨m, m2, hu, hd, hm, h2⟩
private theorem sep_eq_m_elim2 {P : Mem 64 → Prop} {p1 p2 : BitVec 64} {b1 b2 : List UInt8}
    {m m1 m2 : Mem 64} (hm : P m) (h1 : (Eq m ⋆ bytes p1 b1) m1) (h2 : (Eq m1 ⋆ bytes p2 b2) m2) :
    (Eq (b1.At p1) ⋆ Eq (b2.At p2) ⋆ P) m2 := by
  have ha := sep_eq_m_elim hm h1; have hb := sep_eq_m_elim ha h2; fperm hb
private theorem sep_region_reclaim_l {p : BitVec 64} {sz : Nat} {P : Mem 64 → Prop}
    {mo : Mem 64} (h : (region p sz ⋆ P) mo) : ∃ m', (Eq m' ⋆ region p sz) mo ∧ P m' := by
  have h' : (P ⋆ region p sz) mo := by fperm h
  rcases sep_iff.mp h' with ⟨m1, m2, hu, hd, hP, hR⟩
  exact ⟨m1, sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hR⟩, hP⟩
private theorem region_to_eq_At {p : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p n ⋆ R) m) : ∃ bs : List UInt8, bs.length = n ∧ (Eq (bs.At p) ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨_, m2, hu, hd, ⟨bs, hl, rfl⟩, hR⟩
  exact ⟨bs, hl, sep_iff.mpr ⟨bs.At p, m2, hu, hd, rfl, hR⟩⟩
private theorem eq_At_to_region_sep {p : BitVec 64} {bs : List UInt8} {n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hl : bs.length = n) (hm : (Eq (bs.At p) ⋆ R) m) :
    (region p n ⋆ R) m := sep_mono (fun _ h => ⟨bs, hl, h.symm⟩) hm
private theorem sep_array32_to_eq_At {p : BitVec 64} {ws : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} (hfit : 4 * ws.length ≤ 2 ^ 64)
    (hm : (array (t := i32) p ws ⋆ R) m) :
    ∃ bs : List UInt8, bs.length = 4 * ws.length ∧ (Eq (bs.At p) ⋆ R) m :=
  region_to_eq_At (HmacHkdf.sep_array_to_region (t := i32) (n := 4 * ws.length) rfl hfit hm)
private theorem sep_array64_to_eq_At {p : BitVec 64} {ws : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hfit : 8 * ws.length ≤ 2 ^ 64)
    (hm : (array64 p ws ⋆ R) m) :
    ∃ bs : List UInt8, bs.length = 8 * ws.length ∧ (Eq (bs.At p) ⋆ R) m := by
  rw [HmacHkdf.array64_eq_bytesOf_At p ws hfit] at hm
  exact ⟨bytesOf (t := i64) ws,
    by simpa [Ty.bytes, Ty.size, i64] using bytesOf_length (t := i64) ws, hm⟩
private theorem cell_i32_to_bytes_eq (p : BitVec 64) (v : BitVec 32) :
    cell (t := i32) p v = Eq ((Int.toBytes 4 v.toInt).At p) := by
  rw [FC.cell_i32_eq_bytes, bytes_eq_eq_At]
private theorem cell64_to_bytes_eq (p : BitVec 64) (v : BitVec 64) :
    cell64 p v = Eq ((Int.toBytes 8 v.toInt).At p) := rfl
private theorem int_toBytes8_eq_u64ToLE (n : Nat) (hn : n < 2 ^ 64) :
    Int.toBytes 8 (BitVec.ofNat 64 n).toInt = AesGcm.u64ToLEBytes n := by
  have hmod : Int.toBytes 8 (BitVec.ofNat 64 n).toInt = Int.toBytes 8 (n : Int) := by
    rw [← Int.toBytes_emod, ← Int.toBytes_emod (x := (n : Int))]
    congr 1; simp only [Int.take, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hn]; split <;> omega
  rw [hmod]
  have hb (k : Nat) : UInt8.ofNat ((n >>> k) % 256) = UInt8.ofNat ((n / 2 ^ k) % 256) := by
    rw [Nat.shiftRight_eq_div_pow]
  have hdiv (m : Nat) : ((m : Int) / 256 : Int) = ((m / 256 : Nat) : Int) := rfl
  simp only [AesGcm.u64ToLEBytes, hb, Int.toBytes, hdiv, Nat.div_div_eq_div_mul]; rfl
private theorem int_toBytes8_eq_natToLE8 (n : Nat) (hn : n < 2 ^ 64) :
    Int.toBytes 8 (BitVec.ofNat 64 n).toInt = ChaChaPoly.natToLEBytes 8 n := by
  rw [int_toBytes8_eq_u64ToLE n hn]
  simp only [AesGcm.u64ToLEBytes, ChaChaPoly.natToLEBytes, Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul]
private theorem int_toBytes4_zero : Int.toBytes 4 (0#32).toInt = List.replicate 4 0 := by decide
private theorem sep_rep_split (p : BitVec 64) (a b : Nat) (x : UInt8) (hab : a + b ≤ 2 ^ 64) :
    Eq ((List.replicate (a + b) x).At p) =
      (Eq ((List.replicate a x).At p) ⋆ Eq ((List.replicate b x).At (p + BitVec.ofNat 64 a))) := by
  rw [HmacHkdf.rep_add_u8, Mem.At_append_sep _ _ p (by simp [hab]), List.length_replicate]
private theorem sep_bytes_merge {p : BitVec 64} {xs ys : List UInt8} {R : Mem 64 → Prop}
    {m : Mem 64} (hfit : xs.length + ys.length ≤ 2 ^ 64)
    (hm : (Eq (xs.At p) ⋆ Eq (ys.At (p + BitVec.ofNat 64 xs.length)) ⋆ R) m) :
    (Eq ((xs ++ ys).At p) ⋆ R) m := by rw [Mem.At_append_sep xs ys p hfit]; fperm hm
private theorem sep_bytes_split {p : BitVec 64} {xs ys : List UInt8} {R : Mem 64 → Prop}
    {m : Mem 64} (hfit : xs.length + ys.length ≤ 2 ^ 64) (hm : (Eq ((xs ++ ys).At p) ⋆ R) m) :
    (Eq (xs.At p) ⋆ Eq (ys.At (p + BitVec.ofNat 64 xs.length)) ⋆ R) m := by
  rw [Mem.At_append_sep xs ys p hfit] at hm; fperm hm
private theorem eq_nil_At_eq_emp (p : BitVec 64) : Eq (([] : List UInt8).At p) = emp := by
  rw [← bytes_eq_eq_At, FC.bytes_nil]
private theorem bv64_add_ofNat {a b : Nat} (hlt : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt hlt]
private theorem bv64_sub_ofNat {a b : Nat} (hle : b ≤ a) (hlt : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp [Nat.mod_eq_of_lt hlt,
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]; exact hle)]
  simp [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]

/-! ## 1. `.data.rel.ro` Vtable Getters (`RoConformsAt`) & AEAD Tag-Len Metadata -/

public theorem bssl_evp_sha256_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hconf : RoConformsAt bssl_lc_evp_module ro) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (hQ : ∀ p, ro.addr "k_evp_sha256__ro_bytes" = some p → Q (p, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_evp_sha256_body () m Q X := by
  obtain ⟨p, ha⟩ := roConformsAt_roAddr_byName (nm := "k_evp_sha256__ro_bytes") hconf (by decide)
  dsimp only [Func.wpRoInd, bssl_evp_sha256_body]; sym => fsteps_nogrp; tactic => exact ha
public theorem bssl_evp_sha384_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hconf : RoConformsAt bssl_lc_evp_module ro) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (hQ : ∀ p, ro.addr "k_evp_sha384__ro_bytes" = some p → Q (p, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_evp_sha384_body () m Q X := by
  obtain ⟨p, ha⟩ := roConformsAt_roAddr_byName (nm := "k_evp_sha384__ro_bytes") hconf (by decide)
  dsimp only [Func.wpRoInd, bssl_evp_sha384_body]; sym => fsteps_nogrp; tactic => exact ha
public theorem bssl_evp_aead_aes_128_gcm_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hconf : RoConformsAt bssl_lc_evp_module ro) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (hQ : ∀ p, ro.addr "k_aead_aes_128_gcm__ro_bytes" = some p → Q (p, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_evp_aead_aes128_gcm_body () m Q X := by
  obtain ⟨p, ha⟩ :=
    roConformsAt_roAddr_byName (nm := "k_aead_aes_128_gcm__ro_bytes") hconf (by decide)
  dsimp only [Func.wpRoInd, bssl_evp_aead_aes128_gcm_body]; sym => fsteps_nogrp; tactic => exact ha
public theorem bssl_evp_aead_aes_256_gcm_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hconf : RoConformsAt bssl_lc_evp_module ro) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (hQ : ∀ p, ro.addr "k_aead_aes_256_gcm__ro_bytes" = some p → Q (p, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_evp_aead_aes256_gcm_body () m Q X := by
  obtain ⟨p, ha⟩ :=
    roConformsAt_roAddr_byName (nm := "k_aead_aes_256_gcm__ro_bytes") hconf (by decide)
  dsimp only [Func.wpRoInd, bssl_evp_aead_aes256_gcm_body]; sym => fsteps_nogrp; tactic => exact ha
public theorem bssl_evp_aead_chacha20_poly1305_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hconf : RoConformsAt bssl_lc_evp_module ro) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (hQ : ∀ p, ro.addr "k_aead_chacha20_poly1305__ro_bytes" = some p → Q (p, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_evp_aead_chacha20_poly1305_body () m Q X := by
  obtain ⟨p, ha⟩ :=
    roConformsAt_roAddr_byName (nm := "k_aead_chacha20_poly1305__ro_bytes") hconf (by decide)
  dsimp only [Func.wpRoInd, bssl_evp_aead_chacha20_poly1305_body]
  sym => fsteps_nogrp; tactic => exact ha
public theorem bssl_bio_s_mem_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hconf : RoConformsAt bssl_lc_evp_module ro) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (hQ : ∀ p, ro.addr "k_bio_mem_method__ro_bytes" = some p → Q (p, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_bio_s_mem_body () m Q X := by
  obtain ⟨p, ha⟩ :=
    roConformsAt_roAddr_byName (nm := "k_bio_mem_method__ro_bytes") hconf (by decide)
  dsimp only [Func.wpRoInd, bssl_bio_s_mem_body]; sym => fsteps_nogrp; tactic => exact ha
/-- All three `.data.rel.ro` `EVP_AEAD` vtables (`72` B) encode `nonce_len = 12`, `overhead = 16`,
`max_tag_len = 16` (`tag_len` callback slot is `nullptr` in `LibCrypto`). -/
public theorem bssl_aead_tag_len_wp (ro : RoState) (hconf : RoConformsAt bssl_lc_evp_module ro) :
    ∀ nm ∈ (["k_aead_aes_128_gcm__ro_bytes", "k_aead_aes_256_gcm__ro_bytes",
      "k_aead_chacha20_poly1305__ro_bytes"] : List Sym),
      ∃ (p : BitVec 64) (bs : List UInt8) (R : Mem 64 → Prop),
        ro.addr nm = some p ∧ (Eq (bs.At p) ⋆ R) ro.mem ∧ bs.length = 72 ∧
        (bs.drop 1).take 3 = [12, 16, 16] := by
  intro nm hnm
  have hmem : ∃ d ∈ bssl_lc_evp_module.rodata, d.name = nm ∧ d.byteSize = 72 ∧
      ∃ initBs : ByteArray, d.items.head? = some (.bytes initBs) ∧
        (initBs.data.toList.drop 1).take 3 = [12, 16, 16] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hnm
    rcases hnm with rfl | rfl | rfl
    · exact ⟨bssl_lc_evp_rodata[2], by simp [bssl_lc_evp_module], rfl, by decide, _, rfl, by decide⟩
    · exact ⟨bssl_lc_evp_rodata[3], by simp [bssl_lc_evp_module], rfl, by decide, _, rfl, by decide⟩
    · exact ⟨bssl_lc_evp_rodata[4], by simp [bssl_lc_evp_module], rfl, by decide, _, rfl, by decide⟩
  obtain ⟨d, hd, rfl, hsz, initBs, hhd, h3⟩ := hmem
  obtain ⟨p, bs, R, ha, hev, _, _, _, hro⟩ := roConformsAt_roAddr hconf hd
  have hpre : bs.take initBs.data.toList.length = initBs.data.toList := by
    cases his : d.items with
    | nil => simp [his] at hhd
    | cons it rest =>
      simp only [his, List.head?_cons, Option.some.injEq] at hhd; subst hhd
      rw [RodataDef.evalBytesAt, his, RodataItem.listEvalBytesAt, RodataItem.evalBytesAt] at hev
      cases hrest : RodataItem.listEvalBytesAt ro.addr ro.codeAddr rest with
      | none => simp [hrest] at hev
      | some rbs => simp [hrest] at hev; rw [← hev]; exact List.take_left
  refine ⟨p, bs, R, ha, hro, by rw [← hsz]; exact RodataDef.evalBytesAt_length hev, ?_⟩
  have hlen4 : 4 ≤ initBs.data.toList.length := by
    have := congrArg List.length h3; simp only [List.length_take, List.length_drop,
      List.length_cons, List.length_nil] at this; omega
  have htk4 : bs.take 4 = initBs.data.toList.take 4 := by
    have h1 := congrArg (List.take 4) hpre
    rw [List.take_take, Nat.min_eq_left hlen4] at h1; exact h1
  have hdrop : ∀ xs : List UInt8, (xs.drop 1).take 3 = (xs.take 4).drop 1 := fun xs => by
    rw [List.drop_take]
  rw [hdrop bs, htk4, ← hdrop initBs.data.toList, h3]

/-! ## 2. `EVP_MD` (`SHA-256`/`SHA-384`) & `EVP_AEAD` Adapters -/

@[expose] public def BsslSha256CtxMem (acc : List UInt8) (ctx : BitVec 64) : Mem 64 → Prop :=
  let r := acc.length % 64; let bits := acc.length * 8
  array (t := i32) ctx (HmacHkdf.sha256Chain acc).toWords ⋆
  cell (t := i32) (ctx + 32#64) (BitVec.ofNat 32 bits) ⋆
  cell (t := i32) (ctx + 36#64) (BitVec.ofNat 32 (bits / 2 ^ 32)) ⋆
  Eq ((HmacHkdf.sha256Tail acc).At (ctx + 40#64)) ⋆
  region (ctx + 40#64 + BitVec.ofNat 64 r) (64 - r) ⋆
  cell (t := i32) (ctx + 104#64) (BitVec.ofNat 32 r) ⋆ cell (t := i32) (ctx + 108#64) 32#32
private theorem sha256_ctx_parts_to_bytes (ctx : BitVec 64) (st : HmacHkdf.State)
    (nl nh num md : BitVec 32) (blk : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hblk : blk.length = 64)
    (hm : (array (t := i32) ctx st.toWords ⋆ cell (t := i32) (ctx + 32#64) nl ⋆
      cell (t := i32) (ctx + 36#64) nh ⋆ Eq (blk.At (ctx + 40#64)) ⋆
      cell (t := i32) (ctx + 104#64) num ⋆ cell (t := i32) (ctx + 108#64) md ⋆ R) m) :
    ∃ bs : List UInt8, bs.length = 112 ∧ (Eq (bs.At ctx) ⋆ R) m := by
  obtain ⟨bs0, hl0, hm1⟩ := sep_array32_to_eq_At (ws := st.toWords)
    (by rw [HmacHkdf.State.toWords_length]; decide) (by fperm hm)
  rw [HmacHkdf.State.toWords_length] at hl0
  rw [cell_i32_to_bytes_eq, cell_i32_to_bytes_eq, cell_i32_to_bytes_eq, cell_i32_to_bytes_eq] at hm1
  let b1 := bs0 ++ Int.toBytes 4 nl.toInt; let b2 := b1 ++ Int.toBytes 4 nh.toInt
  let b3 := b2 ++ blk; let b4 := b3 ++ Int.toBytes 4 num.toInt
  have h1 := sep_bytes_merge (p := ctx) (xs := bs0) (ys := Int.toBytes 4 nl.toInt)
    (by rw [hl0, Int.toBytes_length]; decide) (by rw [hl0]; fperm hm1)
  have h2 := sep_bytes_merge (p := ctx) (xs := b1) (ys := Int.toBytes 4 nh.toInt)
    (by simp [b1, hl0, Int.toBytes_length])
    (by simp only [b1, List.length_append, hl0, Int.toBytes_length]; fperm h1)
  have h3 := sep_bytes_merge (p := ctx) (xs := b2) (ys := blk)
    (by simp [b2, b1, hl0, Int.toBytes_length, hblk])
    (by simp only [b2, b1, List.length_append, hl0, Int.toBytes_length]; fperm h2)
  have h4 := sep_bytes_merge (p := ctx) (xs := b3) (ys := Int.toBytes 4 num.toInt)
    (by simp [b3, b2, b1, hl0, Int.toBytes_length, hblk])
    (by simp only [b3, b2, b1, List.length_append, hl0, Int.toBytes_length, hblk]; fperm h3)
  have h5 := sep_bytes_merge (p := ctx) (xs := b4) (ys := Int.toBytes 4 md.toInt)
    (by simp [b4, b3, b2, b1, hl0, Int.toBytes_length, hblk])
    (by simp only [b4, b3, b2, b1, List.length_append, hl0, Int.toBytes_length, hblk]; fperm h4)
  exact ⟨b4 ++ Int.toBytes 4 md.toInt, by simp [b4, b3, b2, b1, hl0, Int.toBytes_length, hblk], h5⟩
public theorem bssl_md_sha256_init_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroSpec)
    (hIv : Γ.Has "sha256_init_iv" HmacHkdf.sha256InitIvSpec)
    (rawCtx : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (region rawCtx 112 ⋆ R) m) (Q : Post []) (X : XPost)
    (hQ : ∀ m', (BsslSha256CtxMem [] rawCtx ⋆ R) m' → Q () m') :
    Func.wpRoInd ro Γ Ψ bssl_md_sha256_init_body (rawCtx, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_md_sha256_init_body]
  obtain ⟨oldBs, hOldL, hm0⟩ := region_to_eq_At hm
  refine wpRoInd_call_m hZero ⟨oldBs, R, hOldL, by decide, hm0, fun m1 hm1 => ?_⟩
  dsimp only [Arg.val] at hm1
  have hsp : (Eq ((List.replicate 32 (0 : UInt8)).At rawCtx) ⋆
      cell (t := i32) (rawCtx + 32#64) 0#32 ⋆ cell (t := i32) (rawCtx + 36#64) 0#32 ⋆
      Eq ((List.replicate 64 (0 : UInt8)).At (rawCtx + 40#64)) ⋆
      cell (t := i32) (rawCtx + 104#64) 0#32 ⋆ cell (t := i32) (rawCtx + 108#64) 0#32 ⋆ R)
      m1 := by
    rw [show BitVec.toNat (112 : BitVec 64) = 32 + (4 + (4 + (64 + (4 + 4)))) from rfl,
      sep_rep_split _ 32 _ 0 (by decide), sep_rep_split _ 4 _ 0 (by decide),
      sep_rep_split _ 4 _ 0 (by decide), sep_rep_split _ 64 _ 0 (by decide),
      sep_rep_split _ 4 _ 0 (by decide)] at hm1
    simp only [BitVec.add_assoc] at hm1
    rw [show (32#64 : BitVec 64) + 4#64 = 36#64 from rfl,
      show (32#64 : BitVec 64) + (4#64 + 4#64) = 40#64 from rfl,
      show (32#64 : BitVec 64) + (4#64 + (4#64 + 64#64)) = 104#64 from rfl,
      show (32#64 : BitVec 64) + (4#64 + (4#64 + (64#64 + 4#64))) = 108#64 from rfl] at hm1
    rw [cell_i32_to_bytes_eq, cell_i32_to_bytes_eq, cell_i32_to_bytes_eq,
      cell_i32_to_bytes_eq, int_toBytes4_zero]; fperm hm1
  have hm1r := eq_At_to_region_sep (bs := List.replicate 32 0) (n := 32) rfl (by fperm hsp)
  refine wpRoInd_call_m hIv ⟨_, hm1r, fun m2 hm2 => ?_⟩
  dsimp only [Arg.val] at hm2
  sym => fsteps_nogrp; tactic =>
    rename_i hm_after; dsimp only [BsslSha256CtxMem, List.length_nil]
    have hreg := eq_At_to_region_sep (bs := List.replicate 64 0) (n := 64) rfl (by fperm hm_after)
    rw [show HmacHkdf.sha256Tail [] = [] from rfl, eq_nil_At_eq_emp,
      show (0 : Nat) * 8 = 0 from rfl, show (0 : Nat) / 2 ^ 32 = 0 from rfl,
      show (0 : Nat) % 64 = 0 from rfl, show (64 : Nat) - 0 = 64 from rfl,
      show BitVec.ofNat 64 0 = 0#64 from rfl, show BitVec.ofNat 32 0 = 0#32 from rfl,
      BitVec.add_zero]; fperm hreg
private theorem sha256_bits_join (a : Nat) (_h : a * 8 < 2 ^ 64) :
    (BitVec.setWidth 64 (BitVec.ofNat 32 (a * 8 / 2 ^ 32)) <<< 32 |||
      BitVec.setWidth 64 (BitVec.ofNat 32 (a * 8))) = BitVec.ofNat 64 (a * 8) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · simp [h32]
  · simp only [h32, decide_false, Bool.false_and, Bool.or_false, show i - 32 < 32 by omega,
      show i - 32 < 64 by omega, decide_true, Bool.true_and, Bool.not_false]
    rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, show 32 + (i - 32) = i by omega]
private theorem bind_sha256_kw {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {kptr wptr : BitVec 64} {m m_k m_w : Mem 64}
    {pk_k pk_w : List UInt8} {P : Mem 64 → Prop} {k : Tup Val [] → Expr Val Cont rs}
    (hInitK : Γ.Has "sha256_init_k" HmacHkdf.sha256InitKSpec)
    (hm : P m) (h1 : (Eq m ⋆ bytes kptr pk_k) m_k) (h2 : (Eq m_k ⋆ bytes wptr pk_w) m_w)
    (hl1 : pk_k.length = 256) (hl2 : pk_w.length = 256)
    (hcont : ∀ (kptr' wptr' : BitVec 64), kptr' = kptr → wptr' = wptr →
      ∀ m5, (array (t := i32) kptr' HmacHkdf.KList ⋆ region wptr' 256 ⋆ P) m5 →
      wpRoInd ro Γ Ψ Q X (k ()) m5) :
    wpRoInd ro Γ Ψ Q X (.call "sha256_init_k" (as := [i64]) (bs := []) (Arg.var kptr, ()) k)
      m_w := by
  have h0 := sep_eq_m_elim2 hm h1 h2
  have h1' := eq_At_to_region_sep (p := kptr) (n := 256) hl1 (by fperm h0)
  have h2' := eq_At_to_region_sep (p := wptr) (n := 256) hl2 (by fperm h1')
  exact wpRoInd_call_m hInitK ⟨_, by fperm h2', fun m5 hm5 =>
    hcont kptr wptr rfl rfl m5 (by fperm hm5)⟩
private theorem sha256_kw_cleanup {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post []} {X : XPost} {kptr wptr : BitVec 64} {P : Mem 64 → Prop}
    {done : Cont []} {m_zc : Mem 64}
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroSpec)
    (hm : (array (t := i32) kptr HmacHkdf.KList ⋆ region wptr 256 ⋆ P) m_zc)
    (hdone : ∀ m7, (region wptr 256 ⋆ region kptr 256 ⋆ P) m7 → done () m7) :
    wpRoInd ro Γ Ψ Q X
      (.call "bssl_memzero_u8" (as := [i64, i64]) (bs := []) (Arg.var kptr, Arg.imm 256, ())
        fun _ => .call "bssl_memzero_u8" (as := [i64, i64]) (bs := [])
          (Arg.var wptr, Arg.imm 256, ()) fun _ => .jump done ()) m_zc := by
  obtain ⟨kbs', hkL', hmk⟩ := sep_array32_to_eq_At (ws := HmacHkdf.KList)
    (by rw [HmacHkdf.KList_length]; decide) (by fperm hm)
  rw [HmacHkdf.KList_length] at hkL'
  refine wpRoInd_call_m hZero ⟨kbs', _, hkL', by decide, hmk, fun m6 hm6 => ?_⟩
  dsimp only [Arg.val] at hm6
  obtain ⟨wbs', hwL', hmw⟩ := region_to_eq_At (p := wptr) (n := 256) (by fperm hm6)
  refine wpRoInd_call_m hZero ⟨wbs', _, hwL', by decide, hmw, fun m7 hm7 => ?_⟩
  dsimp only [Arg.val] at hm7; rw [show (256 : BitVec 64).toNat = 256 from rfl] at hm7
  have hrW := eq_At_to_region_sep (p := wptr) (bs := List.replicate 256 0) (n := 256)
    (List.length_replicate ..) (by fperm hm7)
  have hrK := eq_At_to_region_sep (p := kptr) (bs := List.replicate 256 0) (n := 256)
    (List.length_replicate ..) (by fperm hrW)
  exact hdone m7 (by fperm hrK)
/-- `bssl_md_sha256_final(out32, raw_ctx)` writes `HmacHkdf.sha256Digest acc` to `out32`,
zeroes the `112` B context, and scrubs stack workspace (`256` B + `256` B). -/
public theorem bssl_md_sha256_final_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hInitK : Γ.Has "sha256_init_k" HmacHkdf.sha256InitKSpec)
    (hCompW : Γ.Has "sha256_compress_w" HmacHkdf.sha256CompressWSpec)
    (hStoreBe : Γ.Has "sha256_store_be" HmacHkdf.sha256StoreBeSpec)
    (hU64Be : Γ.Has "bssl_store_u64_be" bsslStoreU64BeSpec)
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroSpec)
    (out32 rawCtx : BitVec 64) (acc : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (h61 : acc.length * 8 < 2 ^ 64)
    (hm : (region out32 32 ⋆ BsslSha256CtxMem acc rawCtx ⋆ R) m) (Q : Post []) (X : XPost)
    (hQ : ∀ m', (Eq ((HmacHkdf.sha256Digest acc).At out32) ⋆
      Eq ((List.replicate 112 0).At rawCtx) ⋆ R) m' → Q () m') :
    Func.wpRoInd ro Γ Ψ bssl_md_sha256_final_body (out32, rawCtx, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_md_sha256_final_body]
  sym => fsteps_nogrp; tactic =>
    rename_i m_w pk_w _ _ hm_w
    refine bind_sha256_kw hInitK hm ‹(Eq m ⋆ bytes _ _) _› hm_w (by omega) (by omega)
      fun kptr wptr hkEq hwEq m5 hm5 => ?_
    subst hkEq hwEq; dsimp only [BsslSha256CtxMem] at hm5
    let r := acc.length % 64; have hrLt : r < 64 := Nat.mod_lt _ (by decide)
    have htl : (HmacHkdf.sha256Tail acc).length = r := HmacHkdf.sha256Tail_length acc
    have hr64 : BitVec.setWidth 64 (BitVec.ofNat 32 r) = BitVec.ofNat 64 r := by
      apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : r < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : r < 2 ^ 64)]
    have hadd1 : BitVec.ofNat 64 r + 1#64 = BitVec.ofNat 64 (r + 1) :=
      bv64_add_ofNat (a := r) (b := 1) (by omega)
    have hw256 : region wptr 256 = (region wptr 64 ⋆ region (wptr + 64#64) 192) := by
      rw [show (256 : Nat) = 64 + 192 from rfl, region_split (by decide)]
    have hsp1 : region (rawCtx + 40#64 + BitVec.ofNat 64 r) (64 - r) =
        (region (rawCtx + 40#64 + BitVec.ofNat 64 r) 1 ⋆
         region (rawCtx + 40#64 + BitVec.ofNat 64 r + 1#64) (63 - r)) := by
      rw [show 64 - r = 1 + (63 - r) by omega, region_split (by omega)]
    rw [hsp1] at hm5
    have hm5c := sep_mono (fun _ hf => region_to_cell_bits (b := 1) hf)
      (by fperm hm5 : (region (rawCtx + 40#64 + BitVec.ofNat 64 r) 1 ⋆ _) m5)
    rw [sep_ex_l] at hm5c; obtain ⟨b80, hm5c⟩ := hm5c
    change (cell (t := i8) (rawCtx + 40#64 + BitVec.ofNat 64 r) b80 ⋆ _) m5 at hm5c; clear hm5
    have hptr : rawCtx + 40 + (BitVec.setWidth 64 (BitVec.ofNat 32 r) + 1) =
        rawCtx + 40#64 + BitVec.ofNat 64 (r + 1) := by
      rw [hr64, show (1 : BitVec 64) = 1#64 from rfl, hadd1]; rfl
    sym =>
      fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
      tactic =>
        rename_i m_x80 hm_x80
        have hblk80 : (Eq ((HmacHkdf.sha256Tail acc ++ [0x80]).At (rawCtx + 40#64)) ⋆
            region (rawCtx + 40#64 + BitVec.ofNat 64 (r + 1)) (63 - r) ⋆
            array (t := i32) rawCtx (HmacHkdf.sha256Chain acc).toWords ⋆
            cell (t := i32) (rawCtx + 32#64) (BitVec.ofNat 32 (acc.length * 8)) ⋆
            cell (t := i32) (rawCtx + 36#64) (BitVec.ofNat 32 (acc.length * 8 / 2 ^ 32)) ⋆
            cell (t := i32) (rawCtx + 104#64) (BitVec.ofNat 32 r) ⋆
            cell (t := i32) (rawCtx + 108#64) 32#32 ⋆
            array (t := i32) kptr HmacHkdf.KList ⋆ region wptr 256 ⋆ region out32 32 ⋆ R)
            m_x80 := by
          have hx : (cell (t := i8) (rawCtx + 40#64 + BitVec.ofNat 64 r) 0x80#8 ⋆
              Eq ((HmacHkdf.sha256Tail acc).At (rawCtx + 40#64)) ⋆
              region (rawCtx + 40#64 + BitVec.ofNat 64 r + 1#64) (63 - r) ⋆
              array (t := i32) rawCtx (HmacHkdf.sha256Chain acc).toWords ⋆
              cell (t := i32) (rawCtx + 32#64) (BitVec.ofNat 32 (acc.length * 8)) ⋆
              cell (t := i32) (rawCtx + 36#64) (BitVec.ofNat 32 (acc.length * 8 / 2 ^ 32)) ⋆
              cell (t := i32) (rawCtx + 104#64) (BitVec.ofNat 32 r) ⋆
              cell (t := i32) (rawCtx + 108#64) 32#32 ⋆
              array (t := i32) kptr HmacHkdf.KList ⋆ region wptr 256 ⋆ region out32 32 ⋆ R)
              m_x80 := by fperm hm_x80
          rw [show cell (t := i8) (rawCtx + 40#64 + BitVec.ofNat 64 r) 0x80#8 =
            Eq ([(0x80 : UInt8)].At (rawCtx + 40#64 + BitVec.ofNat 64 r)) from
            (byte_At_eq_cell_i8 _ 0x80).symm] at hx
          have hm' := sep_bytes_merge (p := rawCtx + 40#64) (xs := HmacHkdf.sha256Tail acc)
            (ys := [0x80]) (by simp [htl]; omega) (by rw [htl]; fperm hx)
          rw [show rawCtx + 40#64 + BitVec.ofNat 64 (r + 1) =
            rawCtx + 40#64 + BitVec.ofNat 64 r + 1#64 from by
              rw [← hadd1, ← BitVec.add_assoc]]; fperm hm'
        let Inv : Tup Val [i64] → Mem 64 → Prop := fun xs ml =>
          ∃ (st : HmacHkdf.State) (pfx : List UInt8),
            xs = (BitVec.ofNat 64 pfx.length, ()) ∧ pfx.length ≤ 56 ∧
            HmacHkdf.sha256 acc = HmacHkdf.compressBytes st
              (pfx ++ List.replicate (56 - pfx.length) (0 : UInt8) ++
                HmacHkdf.u64ToBEBytes (acc.length * 8)) ∧
            (array (t := i32) rawCtx st.toWords ⋆ Eq (pfx.At (rawCtx + 40#64)) ⋆
              region (rawCtx + 40#64 + BitVec.ofNat 64 pfx.length) (56 - pfx.length) ⋆
              region (rawCtx + 96#64) 8 ⋆
              cell (t := i32) (rawCtx + 32#64) (BitVec.ofNat 32 (acc.length * 8)) ⋆
              cell (t := i32) (rawCtx + 36#64) (BitVec.ofNat 32 (acc.length * 8 / 2 ^ 32)) ⋆
              cell (t := i32) (rawCtx + 104#64) (BitVec.ofNat 32 r) ⋆
              cell (t := i32) (rawCtx + 108#64) 32#32 ⋆
              array (t := i32) kptr HmacHkdf.KList ⋆ region wptr 256 ⋆ region out32 32 ⋆ R) ml
        refine wpRoInd_group1 Inv (fun J hJ => ?_) (fun _ _ ml hInv => ?_)
        · sym =>
            fsteps_nogrp
            · tactic =>
                have h56 : ¬ (r < 56) := by
                  simp only [show (56 : BitVec 64).toNat = 56 from rfl,
                    show (1 : BitVec 64).toNat = 1 from rfl] at hc; omega
                obtain ⟨z1, hz1L, hm_z1⟩ := region_to_eq_At
                  (p := rawCtx + 40#64 + BitVec.ofNat 64 (r + 1)) (n := 63 - r) (by fperm hblk80)
                have hsub64 : (64 - (BitVec.setWidth 64 (BitVec.ofNat 32 r) + 1)) =
                    BitVec.ofNat 64 (63 - r) := by
                  rw [hr64, show (1 : BitVec 64) = 1#64 from rfl, hadd1,
                    show 63 - r = 64 - (r + 1) by omega]
                  exact bv64_sub_ofNat (a := 64) (b := r + 1) (by omega) (by decide)
                refine wpRoInd_call_m hZero ⟨z1, _,
                  (by dsimp only [Arg.val]; rw [hsub64, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega : 63 - r < 2 ^ 64)]; exact hz1L),
                  by dsimp only [Arg.val]; omega, by dsimp only [Arg.val]; rw [hptr]; exact hm_z1,
                  fun m_z2 hm_z2 => ?_⟩
                dsimp only [Arg.val] at hm_z2
                rw [hptr, hsub64, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : 63 - r < 2 ^ 64)] at hm_z2
                have hm_b1 := sep_bytes_merge (p := rawCtx + 40#64)
                  (xs := HmacHkdf.sha256Tail acc ++ [0x80]) (ys := List.replicate (63 - r) 0)
                  (by simp [htl]; omega)
                  (by simp only [List.length_append, List.length_singleton, htl]; fperm hm_z2)
                rw [hw256] at hm_b1
                sym => fsteps_nogrp; tactic =>
                  have hcw1 : (array (t := i32) rawCtx (HmacHkdf.sha256Chain acc).toWords ⋆
                      Eq ((HmacHkdf.sha256Tail acc ++ [0x80] ++ List.replicate (63 - r) 0).At
                        (rawCtx + 40#64)) ⋆ array (t := i32) kptr HmacHkdf.KList ⋆ region wptr 64 ⋆
                      (region (wptr + 64#64) 192 ⋆
                       cell (t := i32) (rawCtx + 32#64) (BitVec.ofNat 32 (acc.length * 8)) ⋆
                      cell (t := i32) (rawCtx + 36#64) (BitVec.ofNat 32 (acc.length * 8 / 2 ^ 32)) ⋆
                       cell (t := i32) (rawCtx + 104#64) (BitVec.ofNat 32 r) ⋆
                       cell (t := i32) (rawCtx + 108#64) 32#32 ⋆ region out32 32 ⋆ R)) m_z2 := by
                    fperm hm_b1
                  refine wpRoInd_call_m hCompW ⟨HmacHkdf.sha256Chain acc,
                    HmacHkdf.sha256Tail acc ++ [0x80] ++ List.replicate (63 - r) 0, _,
                    by simp [htl]; omega,
                    (by dsimp only [Arg.val]
                        rw [show rawCtx + BitVec.signExtend 64 0 * 4 = rawCtx from by simp,
                          show rawCtx + 40 + BitVec.signExtend 64 0 = rawCtx + 40#64 from by simp]
                        exact hcw1),
                    fun m_cw1 hm_cw1 => ?_⟩
                  dsimp only [Arg.val] at hm_cw1
                  rw [show rawCtx + BitVec.signExtend 64 0 * 4 = rawCtx from by simp,
                    show rawCtx + 40 + BitVec.signExtend 64 0 = rawCtx + 40#64 from by simp]
                    at hm_cw1
                  have hm_cw1w : (region wptr 64 ⋆ region (wptr + 64#64) 192 ⋆
                      (array (t := i32) rawCtx (HmacHkdf.compressBytes (HmacHkdf.sha256Chain acc)
                        (HmacHkdf.sha256Tail acc ++ [0x80] ++ List.replicate (63 - r) 0)).toWords ⋆
                       Eq ((HmacHkdf.sha256Tail acc ++ [0x80] ++ List.replicate (63 - r) 0).At
                         (rawCtx + 40#64)) ⋆ array (t := i32) kptr HmacHkdf.KList ⋆
                       cell (t := i32) (rawCtx + 32#64) (BitVec.ofNat 32 (acc.length * 8)) ⋆
                      cell (t := i32) (rawCtx + 36#64) (BitVec.ofNat 32 (acc.length * 8 / 2 ^ 32)) ⋆
                       cell (t := i32) (rawCtx + 104#64) (BitVec.ofNat 32 r) ⋆
                       cell (t := i32) (rawCtx + 108#64) 32#32 ⋆ region out32 32 ⋆ R)) m_cw1 := by
                    fperm hm_cw1
                  rw [← hw256] at hm_cw1w
                  have hr64' := eq_At_to_region_sep (p := rawCtx + 40#64)
                    (bs := HmacHkdf.sha256Tail acc ++ [0x80] ++ List.replicate (63 - r) 0) (n := 64)
                    (by simp [htl]; omega) (by fperm hm_cw1w)
                  rw [show region (rawCtx + 40#64) 64 =
                    (region (rawCtx + 40#64) 56 ⋆ region (rawCtx + 96#64) 8) from by
                      change region (rawCtx + 40#64) (56 + 8) = _
                      rw [region_split (by decide), BitVec.add_assoc]; rfl] at hr64'
                  have hf : HmacHkdf.sha256 acc = HmacHkdf.compressBytes
                      (HmacHkdf.compressBytes (HmacHkdf.sha256Chain acc)
                        (HmacHkdf.sha256Tail acc ++ [0x80] ++ List.replicate (63 - r) 0))
                      ([] ++ List.replicate (56 - ([] : List UInt8).length) (0 : UInt8) ++
                        HmacHkdf.u64ToBEBytes (acc.length * 8)) := by
                    have h := HmacHkdf.sha256_eq_stream_final acc
                    dsimp only at h; rw [htl, ite_eq_right h56] at h; simpa using h
                  sym => fsteps_nogrp; tactic =>
                    refine ⟨HmacHkdf.compressBytes (HmacHkdf.sha256Chain acc)
                      (HmacHkdf.sha256Tail acc ++ [0x80] ++ List.replicate (63 - r) 0),
                      [], rfl, by decide, hf, ?_⟩
                    simp only [List.length_nil, Nat.sub_zero, eq_nil_At_eq_emp, BitVec.add_zero]
                    fperm hr64'
            · tactic =>
                have h56 : r < 56 := by
                  simp only [show (56 : BitVec 64).toNat = 56 from rfl,
                    show (1 : BitVec 64).toNat = 1 from rfl] at hc; omega
                rw [show region (rawCtx + 40#64 + BitVec.ofNat 64 (r + 1)) (63 - r) =
                  (region (rawCtx + 40#64 + BitVec.ofNat 64 (r + 1)) (55 - r) ⋆
                   region (rawCtx + 96#64) 8) from by
                    rw [show 63 - r = (55 - r) + 8 by omega, region_split (by omega),
                      show rawCtx + 40#64 + BitVec.ofNat 64 (r + 1) + BitVec.ofNat 64 (55 - r) =
                        rawCtx + 96#64 from by
                        rw [BitVec.add_assoc, BitVec.add_assoc, bv64_add_ofNat (by omega),
                          show r + 1 + (55 - r) = 56 by omega]; rfl]] at hblk80
                have hpfxL : (HmacHkdf.sha256Tail acc ++ ([0x80] : List UInt8)).length = r + 1 := by
                  simp [htl]
                have hf : HmacHkdf.sha256 acc = HmacHkdf.compressBytes (HmacHkdf.sha256Chain acc)
                    ((HmacHkdf.sha256Tail acc ++ ([0x80] : List UInt8)) ++
                      List.replicate
                        (56 - (HmacHkdf.sha256Tail acc ++ ([0x80] : List UInt8)).length)
                        (0 : UInt8) ++ HmacHkdf.u64ToBEBytes (acc.length * 8)) := by
                  have h := HmacHkdf.sha256_eq_stream_final acc
                  dsimp only at h; rw [htl, ite_eq_left h56] at h
                  simpa [htl, show 56 - (r + 1) = 55 - r by omega, List.append_assoc] using h
                refine ⟨HmacHkdf.sha256Chain acc, HmacHkdf.sha256Tail acc ++ [0x80], ?_,
                  by omega, hf, ?_⟩
                · dsimp only [lift2]; rw [hpfxL, hr64, show (1 : BitVec 64) = 1#64 from rfl, hadd1]
                · simp only [hpfxL, show 56 - (r + 1) = 55 - r by omega]; fperm hblk80
        · rcases hInv with ⟨st, pfx, rfl, hpfxLe, hf, hst_m⟩
          have hsub56 : (56 : BitVec 64) - BitVec.ofNat 64 pfx.length =
              BitVec.ofNat 64 (56 - pfx.length) :=
            bv64_sub_ofNat (a := 56) (b := pfx.length) hpfxLe (by decide)
          sym => fsteps_nogrp; tactic =>
            obtain ⟨z0, hz0L, hm_z0⟩ := region_to_eq_At
              (p := rawCtx + 40#64 + BitVec.ofNat 64 pfx.length) (n := 56 - pfx.length)
              (by fperm hst_m)
            refine wpRoInd_call_m hZero ⟨z0, _,
              (by dsimp only [Arg.val]; rw [hsub56, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega)]; exact hz0L),
              (by dsimp only [Arg.val]; omega), (by dsimp only [Arg.val]; exact hm_z0),
              fun m_z1 hm_z1 => ?_⟩
            dsimp only [Arg.val] at hm_z1
            rw [hsub56, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hm_z1
            sym => fsteps_nogrp; tactic =>
              obtain ⟨b8, hb8L, hm_b8⟩ := region_to_eq_At (p := rawCtx + 96#64) (n := 8)
                (by fperm hm_z1)
              refine wpRoInd_call_m hU64Be ⟨b8, _, hb8L,
                (by dsimp only [Arg.val]
                    rw [show rawCtx + 40 + BitVec.signExtend 64 56 = rawCtx + 96#64 from by
                      rw [BitVec.add_assoc]; rfl]; exact hm_b8),
                fun m_be hm_be => ?_⟩
              dsimp only [Arg.val] at hm_be
              rw [show rawCtx + 40 + BitVec.signExtend 64 56 = rawCtx + 96#64 from by
                    rw [BitVec.add_assoc]; rfl,
                show (BitVec.signExtend 64 (32 : BitVec 32)).toNat % 64 = 32 from rfl,
                sha256_bits_join acc.length h61, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h61] at hm_be
              have hm_f1 := sep_bytes_merge (p := rawCtx + 40#64) (xs := pfx)
                (ys := List.replicate (56 - pfx.length) (0 : UInt8))
                (by simp only [List.length_replicate]; omega) (by fperm hm_be)
              have hlen56 : (pfx ++ List.replicate (56 - pfx.length) (0 : UInt8)).length = 56 := by
                simp only [List.length_append, List.length_replicate]; omega
              have hm_f2 := sep_bytes_merge (p := rawCtx + 40#64)
                (xs := pfx ++ List.replicate (56 - pfx.length) (0 : UInt8))
                (ys := HmacHkdf.u64ToBEBytes (acc.length * 8))
                (by rw [hlen56, HmacHkdf.u64ToBEBytes_length]; decide)
                (by rw [hlen56, show rawCtx + 40#64 + BitVec.ofNat 64 56 = rawCtx + 96#64 from by
                      rw [BitVec.add_assoc]; rfl]; fperm hm_f1)
              rw [hw256] at hm_f2
              sym => fsteps_nogrp; tactic =>
                have hcw_in : (array (t := i32) rawCtx st.toWords ⋆
                    Eq ((pfx ++ List.replicate (56 - pfx.length) (0 : UInt8) ++
                      HmacHkdf.u64ToBEBytes (acc.length * 8)).At (rawCtx + 40#64)) ⋆
                    array (t := i32) kptr HmacHkdf.KList ⋆ region wptr 64 ⋆
                    (region (wptr + 64#64) 192 ⋆
                     cell (t := i32) (rawCtx + 32#64) (BitVec.ofNat 32 (acc.length * 8)) ⋆
                     cell (t := i32) (rawCtx + 36#64) (BitVec.ofNat 32 (acc.length * 8 / 2 ^ 32)) ⋆
                     cell (t := i32) (rawCtx + 104#64) (BitVec.ofNat 32 r) ⋆
                     cell (t := i32) (rawCtx + 108#64) 32#32 ⋆ region out32 32 ⋆ R)) m_be := by
                  fperm hm_f2
                refine wpRoInd_call_m hCompW ⟨st,
                  pfx ++ List.replicate (56 - pfx.length) (0 : UInt8) ++
                    HmacHkdf.u64ToBEBytes (acc.length * 8), _,
                  (by rw [List.length_append, hlen56, HmacHkdf.u64ToBEBytes_length]),
                  (by dsimp only [Arg.val]
                      rw [show rawCtx + BitVec.signExtend 64 0 * 4 = rawCtx from by simp,
                        show rawCtx + 40 + BitVec.signExtend 64 0 = rawCtx + 40#64 from by simp]
                      exact hcw_in),
                  fun m_cw hm_cw => ?_⟩
                dsimp only [Arg.val] at hm_cw
                rw [show rawCtx + BitVec.signExtend 64 0 * 4 = rawCtx from by simp,
                  show rawCtx + 40 + BitVec.signExtend 64 0 = rawCtx + 40#64 from by simp,
                  ← hf] at hm_cw
                sym => fsteps_nogrp; tactic =>
                  have hsb_in : (region out32 32 ⋆
                      array (t := i32) rawCtx (HmacHkdf.sha256 acc).toWords ⋆
                      (Eq ((pfx ++ List.replicate (56 - pfx.length) (0 : UInt8) ++
                        HmacHkdf.u64ToBEBytes (acc.length * 8)).At (rawCtx + 40#64)) ⋆
                       array (t := i32) kptr HmacHkdf.KList ⋆ region wptr 64 ⋆
                       region (wptr + 64#64) 192 ⋆
                       cell (t := i32) (rawCtx + 32#64) (BitVec.ofNat 32 (acc.length * 8)) ⋆
                      cell (t := i32) (rawCtx + 36#64) (BitVec.ofNat 32 (acc.length * 8 / 2 ^ 32)) ⋆
                       cell (t := i32) (rawCtx + 104#64) (BitVec.ofNat 32 r) ⋆
                       cell (t := i32) (rawCtx + 108#64) 32#32 ⋆ R)) m_cw := by fperm hm_cw
                  refine wpRoInd_call_m hStoreBe ⟨HmacHkdf.sha256 acc, _,
                    (by dsimp only [Arg.val]
                        rw [show rawCtx + BitVec.signExtend 64 0 * 4 = rawCtx from by simp]
                        exact hsb_in),
                    fun m_sb hm_sb => ?_⟩
                  dsimp only [Arg.val] at hm_sb
                  rw [show rawCtx + BitVec.signExtend 64 0 * 4 = rawCtx from by simp] at hm_sb
                  have hm_sbw : (region wptr 64 ⋆ region (wptr + 64#64) 192 ⋆
                      (Eq ((HmacHkdf.sha256 acc).toBEBytes.At out32) ⋆
                       array (t := i32) rawCtx (HmacHkdf.sha256 acc).toWords ⋆
                       Eq ((pfx ++ List.replicate (56 - pfx.length) (0 : UInt8) ++
                         HmacHkdf.u64ToBEBytes (acc.length * 8)).At (rawCtx + 40#64)) ⋆
                       array (t := i32) kptr HmacHkdf.KList ⋆
                       cell (t := i32) (rawCtx + 32#64) (BitVec.ofNat 32 (acc.length * 8)) ⋆
                      cell (t := i32) (rawCtx + 36#64) (BitVec.ofNat 32 (acc.length * 8 / 2 ^ 32)) ⋆
                       cell (t := i32) (rawCtx + 104#64) (BitVec.ofNat 32 r) ⋆
                       cell (t := i32) (rawCtx + 108#64) 32#32 ⋆ R)) m_sb := by fperm hm_sb
                  rw [← hw256] at hm_sbw
                  obtain ⟨ctxBs, hctxL, hm_ctx⟩ := sha256_ctx_parts_to_bytes rawCtx
                    (HmacHkdf.sha256 acc) _ _ _ _
                    (pfx ++ List.replicate (56 - pfx.length) (0 : UInt8) ++
                      HmacHkdf.u64ToBEBytes (acc.length * 8)) _ m_sb
                    (by rw [List.length_append, hlen56, HmacHkdf.u64ToBEBytes_length])
                    (by fperm hm_sbw)
                  refine wpRoInd_call_m hZero ⟨ctxBs, _, hctxL, by decide, hm_ctx,
                    fun m_zc hm_zc => ?_⟩
                  dsimp only [Arg.val] at hm_zc
                  rw [show (112 : BitVec 64).toNat = 112 from rfl] at hm_zc
                  refine sha256_kw_cleanup hZero (by fperm hm_zc) fun m7 hm7 => ?_
                  obtain ⟨m8, hm8s, hm8p⟩ :=
                    sep_region_reclaim_l (p := wptr) (sz := 256) (by fperm hm7)
                  obtain ⟨m9, hm9s, hm9p⟩ :=
                    sep_region_reclaim_l (p := kptr) (sz := 256) (by fperm hm8p)
                  refine ‹∀ res m_out, (∃ m', (Eq m' ⋆ region wptr 256) m_out ∧ _) → _› () m7
                    ⟨m8, hm8s, ?_⟩
                  dsimp only [wpRoInd]
                  refine ‹∀ (res : PUnit) m_out, (∃ m', (Eq m' ⋆ region kptr 256) m_out ∧
                    wpRoInd ro Γ Ψ Q X (Expr.ret (rs := []) PUnit.unit) m') → _› () m8
                    ⟨m9, hm9s, ?_⟩
                  exact hQ m9 (by fperm hm9p)
public theorem bssl_md_sha384_init_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hInit : Γ.Has "bssl_sha384_init" Sha384.bsslSha384InitSpec)
    (rawCtx : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (region rawCtx Sha384.bsslSha512CtxBytes ⋆ R) m) (Q : Post []) (X : XPost)
    (hQ : ∀ m', (Sha384.BsslSha384CtxMem [] rawCtx ⋆ R) m' → Q () m') :
    Func.wpRoInd ro Γ Ψ bssl_md_sha384_init_body (rawCtx, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_md_sha384_init_body]
  refine wpRoInd_call_m hInit ⟨R, hm, fun m1 hm1 => by sym => fsteps_nogrp; tactic => exact hm1⟩
private theorem sha384_zero2_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {hint1 hint2 : InlineHint}
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroSpec) {kptr wptr : BitVec 64}
    {P : Mem 64 → Prop} {m5 : Mem 64} {k : Tup Val [] → Expr Val Cont rs}
    (hm5 : (array64 kptr Sha384.k512Words ⋆ region wptr 128 ⋆ P) m5)
    (hk : ∀ m7 m8 m9, (Eq m8 ⋆ region wptr 128) m7 → (Eq m9 ⋆ region kptr 640) m8 → P m9 →
      wpRoInd ro Γ Ψ Q X (k ()) m7) :
    wpRoInd ro Γ Ψ Q X
      (.call (as := [i64, i64]) (bs := []) "bssl_memzero_u8" (hint := hint1)
        (Arg.var kptr, Arg.imm 640#64, ()) fun _ =>
       .call (as := [i64, i64]) (bs := []) "bssl_memzero_u8" (hint := hint2)
        (Arg.var wptr, Arg.imm 128#64, ()) k) m5 := by
  obtain ⟨kbs', hkL', hm5k⟩ := sep_array64_to_eq_At
    (by rw [Sha384.k512Words_length]; decide) (by fperm hm5)
  rw [Sha384.k512Words_length] at hkL'
  refine wpRoInd_call_m hZero ⟨kbs', _, hkL', by decide, hm5k, fun m6 hm6 => ?_⟩
  dsimp only [Arg.val] at hm6
  obtain ⟨wbs', hwL', hm6w⟩ := region_to_eq_At (p := wptr) (n := 128) (by fperm hm6)
  refine wpRoInd_call_m hZero ⟨wbs', _, hwL', by decide, hm6w, fun m7 hm7 => ?_⟩
  dsimp only [Arg.val] at hm7
  rw [show (128#64 : BitVec 64).toNat = 128 from rfl,
    show (640#64 : BitVec 64).toNat = 640 from rfl] at hm7
  have hrK := eq_At_to_region_sep (p := kptr) (bs := List.replicate 640 0) (n := 640)
    (List.length_replicate ..) (by fperm (eq_At_to_region_sep (p := wptr)
      (bs := List.replicate 128 0) (n := 128) (List.length_replicate ..) (by fperm hm7)))
  obtain ⟨m8, hm8s, hm8p⟩ := sep_region_reclaim_l (p := wptr) (sz := 128) (by fperm hrK)
  obtain ⟨m9, hm9s, hm9p⟩ := sep_region_reclaim_l (p := kptr) (sz := 640) (by fperm hm8p)
  exact hk m7 m8 m9 hm8s hm9s hm9p
public theorem bssl_md_sha384_update_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hInitK : Γ.Has "sha512_init_k" Sha384.sha512InitKSpec)
    (hUpd : Γ.Has "bssl_sha384_update" Sha384.bsslSha384UpdateSpec)
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroSpec)
    (rawCtx dataPtr : BitVec 64) (acc dataBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (h96 : acc.length + dataBs.length < 2 ^ 96) (hdata : dataBs.length < 2 ^ 64)
    (hm : (Sha384.BsslSha384CtxMem acc rawCtx ⋆ Eq (dataBs.At dataPtr) ⋆ R) m)
    (Q : Post []) (X : XPost)
    (hQ : ∀ m', (Sha384.BsslSha384CtxMem (acc ++ dataBs) rawCtx ⋆ Eq (dataBs.At dataPtr) ⋆ R) m' →
      Q () m') :
    Func.wpRoInd ro Γ Ψ bssl_md_sha384_update_body
      (rawCtx, dataPtr, BitVec.ofNat 64 dataBs.length, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_md_sha384_update_body]
  by_cases h0 : dataBs.length = 0
  · obtain rfl := List.eq_nil_of_length_eq_zero h0
    sym => fsteps_nogrp; tactic => simpa using hm
  · have hne : BitVec.ofNat 64 dataBs.length ≠ 0#64 := fun heq => by
      have h := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdata] at h
      exact h0 h
    sym => fsteps_nogrp; tactic =>
      rename_i kptr kbs _ hkL _ m1 hm1 _ _
      refine wpRoInd_zero_init_loop (by decide) hkL (by fperm (sep_eq_m_elim hm hm1))
        fun m2 hm2 _ => ?_
      have hm2r := eq_At_to_region_sep (bs := List.replicate 640 0) (n := 640)
        (List.length_replicate ..) hm2; clear hm2
      sym => fstep; tactic =>
        rename_i wptr wbs _ hwL _ m3 hm3 _ _
        have hm3' : (bytes wptr wbs ⋆ (region kptr 640 ⋆
            Sha384.BsslSha384CtxMem acc rawCtx ⋆ Eq (dataBs.At dataPtr) ⋆ R)) m3 := by
          have h := sep_eq_m_elim hm2r hm3; rw [bytes_eq_eq_At]; fperm h
        clear hm3
        sym => fsteps_nogrp; tactic =>
          rename_i m_cur pk16 _ _ hm_w
          have hm_w' : (region kptr 640 ⋆ (region wptr 128 ⋆
              Sha384.BsslSha384CtxMem acc rawCtx ⋆ Eq (dataBs.At dataPtr) ⋆ R)) m_cur := by
            rw [bytes_eq_eq_At] at hm_w
            have hw := eq_At_to_region_sep (p := wptr) (bs := pk16) (n := 128) (by omega)
              (by fperm hm_w)
            fperm hw
          refine wpRoInd_call_m hInitK ⟨_, hm_w', fun m4 hm4 => ?_⟩
          dsimp only [Arg.val] at hm4
          refine wpRoInd_call_m hUpd ⟨acc, R, by omega, ?_⟩
          simp only [Arg.val, hne, ↓reduceIte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdata, h96]
          refine ⟨dataBs, Nat.le_refl _, by omega, by rw [bytes_eq_eq_At]; fperm hm4,
            fun m5 hm5 => ?_⟩
          rw [bytes_eq_eq_At, List.take_length] at hm5
          refine sha384_zero2_wp hZero (by fperm hm5) fun _ m8 m9 hm8s hm9s hm9p => by
            sym => fsteps_nogrp; tactic =>
              refine ⟨m8, hm8s, by sym => fsteps_nogrp; tactic =>
                exact ⟨m9, hm9s, by sym => fsteps_nogrp; tactic => fperm hm9p⟩⟩
public theorem bssl_md_sha384_final_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hInitK : Γ.Has "sha512_init_k" Sha384.sha512InitKSpec)
    (hFin : Γ.Has "bssl_sha384_final" Sha384.bsslSha384FinalSpec)
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroSpec)
    (out48 rawCtx : BitVec 64) (acc : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (h96 : acc.length < 2 ^ 96)
    (hm : (region out48 48 ⋆ Sha384.BsslSha384CtxMem acc rawCtx ⋆ R) m) (Q : Post []) (X : XPost)
    (hQ : ∀ m', (Eq ((Sha384.Spec.sha384 acc).At out48) ⋆
      Eq ((List.replicate Sha384.bsslSha512CtxBytes 0).At rawCtx) ⋆ R) m' → Q () m') :
    Func.wpRoInd ro Γ Ψ bssl_md_sha384_final_body (out48, rawCtx, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_md_sha384_final_body]
  sym => fsteps_nogrp; tactic =>
    rename_i kptr kbs _ hkL _ m1 hm1 _ _
    refine wpRoInd_zero_init_loop (by decide) hkL (by fperm (sep_eq_m_elim hm hm1))
      fun m2 hm2 _ => ?_
    have hm2r := eq_At_to_region_sep (bs := List.replicate 640 0) (n := 640)
      (List.length_replicate ..) hm2; clear hm2
    sym => fstep; tactic =>
      rename_i wptr wbs _ hwL _ m3 hm3 _ _
      have hm3' : (bytes wptr wbs ⋆ (region kptr 640 ⋆
          region out48 48 ⋆ Sha384.BsslSha384CtxMem acc rawCtx ⋆ R)) m3 := by
        have h := sep_eq_m_elim hm2r hm3; rw [bytes_eq_eq_At]; fperm h
      clear hm3
      sym => fsteps_nogrp; tactic =>
        rename_i m_cur pk16 _ _ hm_w
        have hm_w' : (region kptr 640 ⋆ (region wptr 128 ⋆
            region out48 48 ⋆ Sha384.BsslSha384CtxMem acc rawCtx ⋆ R)) m_cur := by
          rw [bytes_eq_eq_At] at hm_w
          have hw := eq_At_to_region_sep (p := wptr) (bs := pk16) (n := 128) (by omega)
            (by fperm hm_w)
          fperm hw
        refine wpRoInd_call_m hInitK ⟨_, hm_w', fun m4 hm4 => ?_⟩
        dsimp only [Arg.val] at hm4
        refine wpRoInd_call_m hFin ⟨acc, R, h96, by fperm hm4, fun m5 hm5 => ?_⟩
        rw [bytes_eq_eq_At, bytes_eq_eq_At] at hm5
        refine sha384_zero2_wp hZero (by fperm hm5) fun _ m8 m9 hm8s hm9s hm9p => by
          sym => fsteps_nogrp; tactic =>
            refine ⟨m8, hm8s, by sym => fsteps_nogrp; tactic =>
              exact ⟨m9, hm9s, by sym => fsteps_nogrp; tactic => fperm hm9p⟩⟩
public theorem bssl_aead_cleanup_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroSpec)
    (rawCtx : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (region rawCtx 560 ⋆ R) m) (Q : Post []) (X : XPost)
    (hQ : ∀ m', (Eq ((List.replicate 560 0).At rawCtx) ⋆ R) m' → Q () m') :
    Func.wpRoInd ro Γ Ψ bssl_aead_cleanup_body (rawCtx, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_aead_cleanup_body]
  obtain ⟨bs, hl, hm0⟩ := region_to_eq_At hm
  refine wpRoInd_call_m hZero ⟨bs, R, hl, by decide, hm0, fun m1 hm1 => ?_⟩
  dsimp only [Arg.val] at hm1; sym => fsteps_nogrp; tactic => exact hm1
@[expose] public def AeadStateMem (key : List UInt8) (rawCtx : BitVec 64) : Mem 64 → Prop :=
  Eq (key.At rawCtx) ⋆
  Eq ((List.replicate (32 - key.length) 0).At (rawCtx + BitVec.ofNat 64 key.length)) ⋆
  cell64 (rawCtx + 32#64) (BitVec.ofNat 64 key.length) ⋆ cell64 (rawCtx + 40#64) 16#64 ⋆
  Eq ((List.replicate 512 0).At (rawCtx + 48#64))
@[expose] public def aeadKeyInitSpec : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (rawCtx, keyPtr, keyLen, wantLen, tagLen, ()) m Q _ =>
    if keyLen ≠ wantLen ∨ tagLen ≠ 16#64 then Q (0#32, ()) m
    else ∃ (key : List UInt8) (R : Mem 64 → Prop),
      key.length = wantLen.toNat ∧ wantLen.toNat ≤ 32 ∧
      (region rawCtx 560 ⋆ Eq (key.At keyPtr) ⋆ R) m ∧
      ∀ m', (AeadStateMem key rawCtx ⋆ Eq (key.At keyPtr) ⋆ R) m' → Q (1#32, ()) m'
public theorem aead_key_init_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroSpec)
    (hCopy : Γ.Has "bssl_memcpy_u8" bsslMemcpySpec) :
    ∀ xs m Q X, aeadKeyInitSpec xs m Q X → Func.wpRoInd ro Γ Ψ aead_key_init_body xs m Q X := by
  rintro ⟨rawCtx, keyPtr, keyLen, wantLen, tagLen, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wpRoInd, aead_key_init_body, aeadKeyInitSpec] at hspec ⊢
  by_cases hbad : keyLen ≠ wantLen ∨ tagLen ≠ 16#64
  · rw [ite_eq_left hbad] at hspec; rcases hbad with hkn | htn
    · sym => fsteps_nogrp
    · by_cases hkeq : keyLen = wantLen
      · subst hkeq; sym => fsteps_nogrp
      · sym => fsteps_nogrp
  · rw [ite_eq_right hbad] at hspec
    rcases hspec with ⟨key, R, hkl, hle32, hm, hQ⟩
    have hkeq : keyLen = wantLen := Classical.byContradiction fun h => hbad (Or.inl h)
    have hteq : tagLen = 16#64 := Classical.byContradiction fun h => hbad (Or.inr h)
    subst hkeq hteq
    sym => fsteps_nogrp; tactic =>
      obtain ⟨oldBs, hOldL, hm0⟩ := region_to_eq_At (by fperm hm)
      refine wpRoInd_call_m hZero ⟨oldBs, _, hOldL, by decide, hm0, fun m1 hm1 => ?_⟩
      dsimp only [Arg.val] at hm1
      have hsp : (Eq ((List.replicate key.length 0).At rawCtx) ⋆
          Eq ((List.replicate (32 - key.length) 0).At (rawCtx + BitVec.ofNat 64 key.length)) ⋆
          cell64 (rawCtx + 32#64) 0#64 ⋆ cell64 (rawCtx + 40#64) 0#64 ⋆
          Eq ((List.replicate 512 0).At (rawCtx + 48#64)) ⋆ Eq (key.At keyPtr) ⋆ R) m1 := by
        rw [show BitVec.toNat (560 : BitVec 64) = 560 from rfl,
          show (560 : Nat) = key.length + ((32 - key.length) + (8 + (8 + 512))) by omega,
          sep_rep_split _ key.length _ 0 (by omega),
          sep_rep_split _ (32 - key.length) _ 0 (by omega),
          sep_rep_split _ 8 _ 0 (by decide), sep_rep_split _ 8 _ 0 (by decide)] at hm1
        rw [show rawCtx + BitVec.ofNat 64 key.length + BitVec.ofNat 64 (32 - key.length) =
              rawCtx + 32#64 from by
              rw [BitVec.add_assoc, ← BitVec.ofNat_add, show key.length + (32 - key.length) = 32
                by omega],
          show rawCtx + 32#64 + 8#64 = rawCtx + 40#64 from by rw [BitVec.add_assoc]; rfl,
          show rawCtx + 40#64 + 8#64 = rawCtx + 48#64 from by rw [BitVec.add_assoc]; rfl] at hm1
        rw [cell64_to_bytes_eq, cell64_to_bytes_eq,
          show Int.toBytes 8 (0#64).toInt = List.replicate 8 0 by decide]; fperm hm1
      refine wpRoInd_call_m hCopy ⟨List.replicate key.length 0, key, _,
        by simp [hkl], hkl, by omega, by fperm hsp, fun m2 hm2 => ?_⟩
      dsimp only [Arg.val] at hm2
      sym => fsteps_nogrp; tactic =>
        rename_i hm_after; dsimp only [AeadStateMem]
        rw [show BitVec.ofNat 64 key.length = keyLen by rw [hkl]; simp] at hm_after ⊢
        fperm hm_after
private theorem aead_init_aux {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    (hKey : Γ.Has "aead_key_init" aeadKeyInitSpec)
    {ctx keyPtr keyLen wlen tagLen : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hspec : aeadKeyInitSpec (ctx, keyPtr, keyLen, wlen, tagLen, ()) m Q X) :
    wpRoInd ro Γ Ψ Q X (.call "aead_key_init" (as := [i64, i64, i64, i64, i64]) (bs := [i32])
      (Arg.var ctx, Arg.var keyPtr, Arg.var keyLen, Arg.imm wlen, Arg.var tagLen, ())
      fun r => .ret (Arg.var r.1, ())) m := by
  refine wpRoInd_call_m hKey ?_
  dsimp only [vals, Arg.val, aeadKeyInitSpec] at hspec ⊢
  by_cases hb : keyLen ≠ wlen ∨ tagLen ≠ 16#64
  · rw [ite_eq_left hb] at hspec ⊢; sym => fsteps_nogrp
  · rw [ite_eq_right hb] at hspec ⊢; rcases hspec with ⟨k, R, hkl, hle, hm, hQ⟩
    exact ⟨k, R, hkl, hle, hm, fun m' hm' => by sym => fsteps_nogrp; tactic => exact hm'⟩
public theorem bssl_aead_aes128_init_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hKey : Γ.Has "aead_key_init" aeadKeyInitSpec)
    (ctx keyPtr keyLen tagLen : BitVec 64) (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (hspec : aeadKeyInitSpec (ctx, keyPtr, keyLen, 16#64, tagLen, ()) m Q X) :
    Func.wpRoInd ro Γ Ψ bssl_aead_aes128_init_body (ctx, keyPtr, keyLen, tagLen, ()) m Q X :=
  aead_init_aux hKey hspec
public theorem bssl_aead_aes256_init_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hKey : Γ.Has "aead_key_init" aeadKeyInitSpec)
    (ctx keyPtr keyLen tagLen : BitVec 64) (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (hspec : aeadKeyInitSpec (ctx, keyPtr, keyLen, 32#64, tagLen, ()) m Q X) :
    Func.wpRoInd ro Γ Ψ bssl_aead_aes256_init_body (ctx, keyPtr, keyLen, tagLen, ()) m Q X :=
  aead_init_aux hKey hspec
public theorem bssl_aead_chacha_init_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hKey : Γ.Has "aead_key_init" aeadKeyInitSpec)
    (ctx keyPtr keyLen tagLen : BitVec 64) (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (hspec : aeadKeyInitSpec (ctx, keyPtr, keyLen, 32#64, tagLen, ()) m Q X) :
    Func.wpRoInd ro Γ Ψ bssl_aead_chacha_init_body (ctx, keyPtr, keyLen, tagLen, ()) m Q X :=
  aead_init_aux hKey hspec
@[expose] public def fillCfgWordsSpec : Spec [i64, i64, i64, i64, i64, i32] [] :=
  fun (cfg, keyPtr, keyLen, noncePtr, maxOut, withTag, ()) m Q _ =>
    ∃ (key nonce : List UInt8) (R : Mem 64 → Prop), key.length = keyLen.toNat ∧ nonce.length = 12 ∧
      ((withTag ≠ 0#32 ∧ (keyLen = 16#64 ∨ keyLen = 32#64) ∧
        (region cfg (key.length + 36) ⋆ Eq (key.At keyPtr) ⋆ Eq (nonce.At noncePtr) ⋆ R) m ∧
        ∀ m',
          let cfgBs := if keyLen == 16#64 then AesGcm.aes128GcmBsslCfg key nonce 12 16 maxOut.toNat
                       else AesGcm.aes256GcmBsslCfg key nonce 12 16 maxOut.toNat
          (Eq (cfgBs.At cfg) ⋆ Eq (key.At keyPtr) ⋆ Eq (nonce.At noncePtr) ⋆ R) m' → Q () m') ∨
       (withTag = 0#32 ∧ keyLen = 32#64 ∧
        (region cfg 60 ⋆ Eq (key.At keyPtr) ⋆ Eq (nonce.At noncePtr) ⋆ R) m ∧
        ∀ m', (Eq ((ChaChaPoly.chachaBsslCfg key nonce 12 maxOut.toNat).At cfg) ⋆
           Eq (key.At keyPtr) ⋆ Eq (nonce.At noncePtr) ⋆ R) m' → Q () m'))
public theorem fill_cfg_words_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hCopy : Γ.Has "bssl_memcpy_u8" bsslMemcpySpec) :
    ∀ xs m Q X, fillCfgWordsSpec xs m Q X → Func.wpRoInd ro Γ Ψ fill_cfg_words_body xs m Q X := by
  rintro ⟨cfg, keyPtr, keyLen, noncePtr, maxOut, withTag, ⟨⟩⟩ m Q X ⟨key, nonce, R, hkl, hnl, hcase⟩
  dsimp only [Func.wpRoInd, fill_cfg_words_body]
  have hkeyOf : BitVec.ofNat 64 key.length = keyLen := by rw [hkl]; simp
  rcases hcase with ⟨hwt, hkl1632, hm, hQ⟩ | ⟨hwt, hkl32, hm, hQ⟩
  · have hklLe : key.length ≤ 32 := by rcases hkl1632 with rfl | rfl <;> rw [hkl] <;> decide
    rw [show key.length + 36 = key.length + (12 + (8 + (8 + 8))) by omega,
      region_split (by omega), region_split (by decide), region_split (by decide),
      region_split (by decide), show cfg + BitVec.ofNat 64 key.length + 12#64 + 8#64 + 8#64 =
        cfg + BitVec.ofNat 64 key.length + 12#64 + 16#64 from by rw [BitVec.add_assoc]; rfl] at hm
    obtain ⟨bK, hbKL, hmK⟩ := region_to_eq_At (p := cfg) (n := key.length) (by fperm hm)
    refine wpRoInd_call_m hCopy ⟨bK, key, _, by dsimp only [Arg.val]; omega, hkl,
      by dsimp only [Arg.val]; omega, by fperm hmK, fun m1 hm1 => ?_⟩
    dsimp only [Arg.val] at hm1
    sym => fsteps_nogrp; tactic =>
      obtain ⟨bN, hbNL, hmN⟩ := region_to_eq_At (p := cfg + BitVec.ofNat 64 key.length) (n := 12)
        (by fperm hm1)
      rw [hkeyOf] at hmN
      refine wpRoInd_call_m hCopy ⟨bN, nonce, _, hbNL, hnl, by decide, by fperm hmN,
        fun m2 hm2 => ?_⟩
      dsimp only [Arg.val] at hm2
      have hc0 := sep_mono (fun _ hf => region_to_cell_bits (b := 8) hf)
        (by fperm hm2 : (region (cfg + keyLen + 12#64) 8 ⋆ _) m2)
      rw [sep_ex_l] at hc0; obtain ⟨_, hc0⟩ := hc0
      have hc1 := sep_mono (fun _ hf => region_to_cell_bits (b := 8) hf)
        (by fperm hc0 : (region (cfg + keyLen + 12#64 + 8#64) 8 ⋆ _) m2)
      rw [sep_ex_l] at hc1; obtain ⟨_, hc1⟩ := hc1
      have hc2 := sep_mono (fun _ hf => region_to_cell_bits (b := 8) hf)
        (by fperm hc1 : (region (cfg + keyLen + 12#64 + 16#64) 8 ⋆ _) m2)
      rw [sep_ex_l] at hc2; obtain ⟨_, hc2⟩ := hc2
      sym => fsteps; tactic =>
        rename_i hm_end; have hmo := maxOut.isLt
        rw [FC.cell_i64_eq, FC.cell_i64_eq, FC.cell_i64_eq,
          show cell64 (cfg + keyLen + 12#64) 12#64 =
            Eq ((AesGcm.u64ToLEBytes 12).At (cfg + keyLen + 12#64)) from by
              rw [cell64_to_bytes_eq, ← int_toBytes8_eq_u64ToLE 12 (by decide)],
          show cell64 (cfg + keyLen + 12#64 + 8#64) 16#64 =
            Eq ((AesGcm.u64ToLEBytes 16).At (cfg + keyLen + 12#64 + 8#64)) from by
              rw [cell64_to_bytes_eq, ← int_toBytes8_eq_u64ToLE 16 (by decide)],
          show cell64 (cfg + keyLen + 12#64 + 16#64) maxOut =
            Eq ((AesGcm.u64ToLEBytes maxOut.toNat).At (cfg + keyLen + 12#64 + 16#64)) from by
              rw [cell64_to_bytes_eq, ← int_toBytes8_eq_u64ToLE maxOut.toNat hmo,
                BitVec.ofNat_toNat, BitVec.setWidth_eq]] at hm_end
        have hm1 := sep_bytes_merge (p := cfg) (xs := key) (ys := nonce) (by omega)
          (by rw [hkeyOf]; fperm hm_end)
        have hm2 := sep_bytes_merge (p := cfg) (xs := key ++ nonce)
          (ys := AesGcm.u64ToLEBytes 12) (by simp [hnl, AesGcm.u64ToLEBytes_length]; omega)
          (by simp only [List.length_append, hnl, BitVec.ofNat_add, hkeyOf, ← BitVec.add_assoc]
              fperm hm1)
        have hm3 := sep_bytes_merge (p := cfg)
          (xs := key ++ nonce ++ AesGcm.u64ToLEBytes 12) (ys := AesGcm.u64ToLEBytes 16)
          (by simp [hnl, AesGcm.u64ToLEBytes_length]; omega)
          (by simp only [List.length_append, hnl, AesGcm.u64ToLEBytes_length, BitVec.ofNat_add,
                hkeyOf, ← BitVec.add_assoc]; fperm hm2)
        have hm4 := sep_bytes_merge (p := cfg)
          (xs := key ++ nonce ++ AesGcm.u64ToLEBytes 12 ++ AesGcm.u64ToLEBytes 16)
          (ys := AesGcm.u64ToLEBytes maxOut.toNat)
          (by simp [hnl, AesGcm.u64ToLEBytes_length]; omega)
          (by simp only [List.length_append, hnl, AesGcm.u64ToLEBytes_length, BitVec.ofNat_add,
                hkeyOf, BitVec.add_assoc, show (12#64 : BitVec 64) + (8#64 + 8#64) = 12#64 + 16#64
                  from rfl] at hm3 ⊢; simp only [← BitVec.add_assoc] at hm3 ⊢; fperm hm3)
        rcases hkl1632 with rfl | rfl
        · simp only [beq_self_eq_true, ↓reduceIte, AesGcm.aes128GcmBsslCfg]; fperm hm4
        · simp only [show (32#64 == 16#64) = false by decide, Bool.false_eq_true, ↓reduceIte,
            AesGcm.aes256GcmBsslCfg]; fperm hm4
  · subst hwt hkl32; have hkl32n : key.length = 32 := by simpa using hkl
    rw [show (60 : Nat) = 32 + (12 + (8 + 8)) from rfl, region_split (by decide),
      region_split (by decide), region_split (by decide)] at hm
    obtain ⟨bK, hbKL, hmK⟩ := region_to_eq_At (p := cfg) (n := 32) (by fperm hm)
    refine wpRoInd_call_m hCopy ⟨bK, key, _, hbKL, hkl, by decide, by fperm hmK, fun m1 hm1 => ?_⟩
    dsimp only [Arg.val] at hm1
    sym => fsteps_nogrp; tactic =>
      obtain ⟨bN, hbNL, hmN⟩ := region_to_eq_At (p := cfg + 32#64) (n := 12) (by fperm hm1)
      refine wpRoInd_call_m hCopy ⟨bN, nonce, _, hbNL, hnl, by decide, by fperm hmN,
        fun m2 hm2 => ?_⟩
      dsimp only [Arg.val] at hm2
      have hc0 := sep_mono (fun _ hf => region_to_cell_bits (b := 8) hf)
        (by fperm hm2 : (region (cfg + 32#64 + 12#64) 8 ⋆ _) m2)
      rw [sep_ex_l] at hc0; obtain ⟨_, hc0⟩ := hc0
      have hc1 := sep_mono (fun _ hf => region_to_cell_bits (b := 8) hf)
        (by fperm hc0 : (region (cfg + 32#64 + 12#64 + 8#64) 8 ⋆ _) m2)
      rw [sep_ex_l] at hc1; obtain ⟨_, hc1⟩ := hc1
      sym => fsteps; tactic =>
        rename_i hm_end; have hmo := maxOut.isLt
        rw [FC.cell_i64_eq, FC.cell_i64_eq,
          show cell64 (cfg + 32#64 + 12#64) 12#64 =
            Eq ((ChaChaPoly.natToLEBytes 8 12).At (cfg + 32#64 + 12#64)) from by
              rw [cell64_to_bytes_eq, ← int_toBytes8_eq_natToLE8 12 (by decide)],
          show cell64 (cfg + 32#64 + 12#64 + 8#64) maxOut =
            Eq ((ChaChaPoly.natToLEBytes 8 maxOut.toNat).At (cfg + 32#64 + 12#64 + 8#64)) from by
              rw [cell64_to_bytes_eq, ← int_toBytes8_eq_natToLE8 maxOut.toNat hmo,
                BitVec.ofNat_toNat, BitVec.setWidth_eq]] at hm_end
        have hm1 := sep_bytes_merge (p := cfg) (xs := key) (ys := nonce) (by omega)
          (by rw [hkl32n]; fperm hm_end)
        have hm2 := sep_bytes_merge (p := cfg) (xs := key ++ nonce)
          (ys := ChaChaPoly.natToLEBytes 8 12)
          (by simp [hkl32n, hnl, ChaChaPoly.natToLEBytes_length])
          (by rw [show cfg + BitVec.ofNat 64 (key ++ nonce).length = cfg + 32#64 + 12#64 from by
                simp only [List.length_append, hkl32n, hnl]; rw [BitVec.add_assoc]; rfl]; fperm hm1)
        have hm3 := sep_bytes_merge (p := cfg)
          (xs := key ++ nonce ++ ChaChaPoly.natToLEBytes 8 12)
          (ys := ChaChaPoly.natToLEBytes 8 maxOut.toNat)
          (by simp [hkl32n, hnl, ChaChaPoly.natToLEBytes_length])
          (by rw [show cfg + BitVec.ofNat 64 (key ++ nonce ++ ChaChaPoly.natToLEBytes 8 12).length
                = cfg + 32#64 + 12#64 + 8#64 from by
                simp only [List.length_append, hkl32n, hnl, ChaChaPoly.natToLEBytes_length]
                rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]; fperm hm2)
        dsimp only [ChaChaPoly.chachaBsslCfg]; fperm hm3
@[expose] public def aeadGcmSealvSpec (is256 : Bool) : Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (rawCtx, iovs, numIovs, noncePtr, ad, numAd, ()) m Q _ =>
    if numIovs ≠ 1#64 ∨ numAd ≠ 1#64 then Q (0#32, ()) m
    else ∃ (outPtr ptPtr aadPtr : BitVec 64) (key nonce oldOut aadBs ptBs : List UInt8)
        (R : Mem 64 → Prop),
      key.length = (if is256 then 32 else 16) ∧ nonce.length = 12 ∧
      oldOut.length = ptBs.length + 16 ∧ aadBs.length ≤ AesGcm.gcmMaxAadBytes ∧
      ptBs.length ≤ AesGcm.gcmMaxPtBytes ∧
      AesGcm.gcmCheckAliasB ptPtr (BitVec.ofNat 64 ptBs.length) outPtr
        (BitVec.ofNat 64 (ptBs.length + 16)) = true ∧
      (Eq (key.At rawCtx) ⋆ IovecMem iovs outPtr ptPtr (BitVec.ofNat 64 ptBs.length) ⋆
       Eq (nonce.At noncePtr) ⋆ IvecMem ad aadPtr (BitVec.ofNat 64 aadBs.length) ⋆
       Eq (oldOut.At outPtr) ⋆ Eq (aadBs.At aadPtr) ⋆ Eq (ptBs.At ptPtr) ⋆ R) m ∧
      ∀ m', (Eq (key.At rawCtx) ⋆ IovecMem iovs outPtr ptPtr (BitVec.ofNat 64 ptBs.length) ⋆
       Eq (nonce.At noncePtr) ⋆ IvecMem ad aadPtr (BitVec.ofNat 64 aadBs.length) ⋆
       Eq ((AesGcm.aesGcmSealVarTag is256 key nonce aadBs ptBs 16).At outPtr) ⋆
       Eq (aadBs.At aadPtr) ⋆ Eq (ptBs.At ptPtr) ⋆ R) m' → Q (1#32, ()) m'
@[expose] public def aeadGcmOpenvSpec (is256 : Bool) : Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (rawCtx, iovs, numIovs, noncePtr, ad, numAd, ()) m Q _ =>
    if numIovs ≠ 1#64 ∨ numAd ≠ 1#64 then Q (0#32, ()) m
    else ∃ (outPtr ctPtr iovLen aadPtr : BitVec 64) (R0 : Mem 64 → Prop),
      (IovecMem iovs outPtr ctPtr iovLen ⋆ R0) m ∧
      if iovLen.toNat < 16 then Q (0#32, ()) m
      else ∃ (key nonce oldOut aadBs ctTag : List UInt8) (ctLen : Nat) (R : Mem 64 → Prop),
        key.length = (if is256 then 32 else 16) ∧ nonce.length = 12 ∧ ctTag.length = ctLen + 16 ∧
        oldOut.length = ctLen ∧ iovLen = BitVec.ofNat 64 (ctLen + 16) ∧
        aadBs.length ≤ AesGcm.gcmMaxAadBytes ∧ ctLen ≤ AesGcm.gcmMaxPtBytes ∧
        AesGcm.gcmCheckAliasB ctPtr (BitVec.ofNat 64 (ctLen + 16)) outPtr
          (BitVec.ofNat 64 ctLen) = true ∧
        (Eq (key.At rawCtx) ⋆ IovecMem iovs outPtr ctPtr (BitVec.ofNat 64 (ctLen + 16)) ⋆
         Eq (nonce.At noncePtr) ⋆ IvecMem ad aadPtr (BitVec.ofNat 64 aadBs.length) ⋆
         Eq (oldOut.At outPtr) ⋆ Eq (aadBs.At aadPtr) ⋆ Eq (ctTag.At ctPtr) ⋆ R) m ∧
        ∀ m',
          let op := AesGcm.aesGcmOpenVarTag is256 key nonce aadBs
            (ctTag.take ctLen) (ctTag.drop ctLen) 16
          (Eq (key.At rawCtx) ⋆ IovecMem iovs outPtr ctPtr (BitVec.ofNat 64 (ctLen + 16)) ⋆
           Eq (nonce.At noncePtr) ⋆ IvecMem ad aadPtr (BitVec.ofNat 64 aadBs.length) ⋆
           Eq ((match op with | some pt => pt | none => List.replicate ctLen 0).At outPtr) ⋆
           Eq (aadBs.At aadPtr) ⋆ Eq (ctTag.At ctPtr) ⋆ R) m' →
          Q (if op.isSome then 1#32 else 0#32, ()) m'
@[expose] public noncomputable def aeadChachaSealvSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (rawCtx, iovs, numIovs, noncePtr, ad, numAd, ()) m Q _ =>
    if numIovs ≠ 1#64 ∨ numAd ≠ 1#64 then Q (0#32, ()) m
    else ∃ (outPtr ptPtr aadPtr : BitVec 64) (key nonce oldOut aadBs ptBs : List UInt8)
        (R : Mem 64 → Prop),
      key.length = 32 ∧ nonce.length = 12 ∧ oldOut.length = ptBs.length + 16 ∧
      aadBs.length < 2 ^ 64 ∧ ptBs.length ≤ ChaChaPoly.aeadMaxPtLen ∧
      ChaChaPoly.chachaCheckAliasB ptPtr (BitVec.ofNat 64 ptBs.length) outPtr
        (BitVec.ofNat 64 (ptBs.length + 16)) = true ∧
      (Eq (key.At rawCtx) ⋆ IovecMem iovs outPtr ptPtr (BitVec.ofNat 64 ptBs.length) ⋆
       Eq (nonce.At noncePtr) ⋆ IvecMem ad aadPtr (BitVec.ofNat 64 aadBs.length) ⋆
       Eq (oldOut.At outPtr) ⋆ Eq (aadBs.At aadPtr) ⋆ Eq (ptBs.At ptPtr) ⋆ R) m ∧
      ∀ m', (Eq (key.At rawCtx) ⋆ IovecMem iovs outPtr ptPtr (BitVec.ofNat 64 ptBs.length) ⋆
       Eq (nonce.At noncePtr) ⋆ IvecMem ad aadPtr (BitVec.ofNat 64 aadBs.length) ⋆
       Eq ((ChaChaPoly.aeadSealCombined key nonce aadBs ptBs).At outPtr) ⋆
       Eq (aadBs.At aadPtr) ⋆ Eq (ptBs.At ptPtr) ⋆ R) m' → Q (1#32, ()) m'
@[expose] public noncomputable def aeadChachaOpenvSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (rawCtx, iovs, numIovs, noncePtr, ad, numAd, ()) m Q _ =>
    if numIovs ≠ 1#64 ∨ numAd ≠ 1#64 then Q (0#32, ()) m
    else ∃ (outPtr ctPtr iovLen aadPtr : BitVec 64) (R0 : Mem 64 → Prop),
      (IovecMem iovs outPtr ctPtr iovLen ⋆ R0) m ∧
      if iovLen.toNat < 16 then Q (0#32, ()) m
      else ∃ (key nonce oldOut aadBs ctTag : List UInt8) (ctLen : Nat) (R : Mem 64 → Prop),
        key.length = 32 ∧ nonce.length = 12 ∧ ctTag.length = ctLen + 16 ∧ oldOut.length = ctLen ∧
        iovLen = BitVec.ofNat 64 (ctLen + 16) ∧ aadBs.length < 2 ^ 64 ∧
        ctLen ≤ ChaChaPoly.aeadMaxPtLen ∧
        ChaChaPoly.chachaCheckAliasB ctPtr (BitVec.ofNat 64 (ctLen + 16)) outPtr
          (BitVec.ofNat 64 ctLen) = true ∧
        (Eq (key.At rawCtx) ⋆ IovecMem iovs outPtr ctPtr (BitVec.ofNat 64 (ctLen + 16)) ⋆
         Eq (nonce.At noncePtr) ⋆ IvecMem ad aadPtr (BitVec.ofNat 64 aadBs.length) ⋆
         Eq (oldOut.At outPtr) ⋆ Eq (aadBs.At aadPtr) ⋆ Eq (ctTag.At ctPtr) ⋆ R) m ∧
        ∀ m',
          let op := ChaChaPoly.aead_chacha20_poly1305_open key nonce aadBs
            (ctTag.take ctLen) (ctTag.drop ctLen)
          (Eq (key.At rawCtx) ⋆ IovecMem iovs outPtr ctPtr (BitVec.ofNat 64 (ctLen + 16)) ⋆
           Eq (nonce.At noncePtr) ⋆ IvecMem ad aadPtr (BitVec.ofNat 64 aadBs.length) ⋆
           Eq ((match op with | some pt => pt | none => List.replicate ctLen 0).At outPtr) ⋆
           Eq (aadBs.At aadPtr) ⋆ Eq (ctTag.At ctPtr) ⋆ R) m' →
          Q (if op.isSome then 1#32 else 0#32, ()) m'
private theorem aead_counts_ok {a b : BitVec 64} (h : ¬ (a ≠ 1#64 ∨ b ≠ 1#64)) :
    a = 1#64 ∧ b = 1#64 :=
  ⟨Classical.byContradiction fun h1 => h (Or.inl h1),
   Classical.byContradiction fun h2 => h (Or.inr h2)⟩
local macro "aead_counts_step" a:ident b:ident h:ident : tactic => `(tactic| (
  by_cases hbad : $a ≠ 1#64 ∨ $b ≠ 1#64
  · rw [ite_eq_left hbad] at $h:ident; rcases hbad with h1 | h2
    · sym => fsteps
    · by_cases h1 : $a = 1#64 <;> ((try subst h1); sym => fsteps)
  rw [ite_eq_right hbad] at $h:ident; obtain ⟨rfl, rfl⟩ := aead_counts_ok hbad))
private theorem aead_zero_reclaim_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {hint : InlineHint} (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroSpec)
    {cfgPtr : BitVec 64} {cfgBs : List UInt8} {cfgN : Nat} {P : Mem 64 → Prop} {m4 : Mem 64}
    {k : Tup Val [] → Expr Val Cont rs} (hcl : cfgBs.length = cfgN) (hfit : cfgN < 2 ^ 64)
    (hm4 : (Eq (cfgBs.At cfgPtr) ⋆ P) m4)
    (hk : ∀ m5 m6, (Eq m6 ⋆ region cfgPtr cfgN) m5 → P m6 → wpRoInd ro Γ Ψ Q X (k ()) m5) :
    wpRoInd ro Γ Ψ Q X (.call (as := [i64, i64]) (bs := []) "bssl_memzero_u8" (hint := hint)
      (Arg.var cfgPtr, Arg.imm (BitVec.ofNat 64 cfgN), ()) k) m4 := by
  refine wpRoInd_call_m hZero ⟨cfgBs, P, by
    dsimp only [Arg.val]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit]; exact hcl,
    by dsimp only [Arg.val]; exact BitVec.isLt _, hm4, fun m5 hm5 => ?_⟩
  dsimp only [Arg.val] at hm5; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit] at hm5
  obtain ⟨m6, hm6s, hm6p⟩ := sep_region_reclaim_l (eq_At_to_region_sep (bs := List.replicate cfgN 0)
    (n := cfgN) (List.length_replicate ..) (by fperm hm5))
  exact hk m5 m6 hm6s hm6p
private theorem aead_gcm_fill_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {hint : InlineHint} (is256 : Bool)
    (hFill : Γ.Has "fill_cfg_words" fillCfgWordsSpec)
    {cfgPtr rawCtx noncePtr outPtr aadPtr inPtr maxOutBv : BitVec 64}
    {key nonce pk oldOut aadBs inBs : List UInt8} {maxOut : Nat} {A B R : Mem 64 → Prop}
    {m2 : Mem 64} {k : Tup Val [] → Expr Val Cont rs} (hkl : key.length = if is256 then 32 else 16)
    (hnl : nonce.length = 12) (hpkL : pk.length = if is256 then 68 else 52)
    (hmaxEq : maxOutBv = BitVec.ofNat 64 maxOut) (hmaxLt : maxOut < 2 ^ 64)
    (hm2 : (Eq (key.At rawCtx) ⋆ A ⋆ Eq (nonce.At noncePtr) ⋆ B ⋆ Eq (oldOut.At outPtr) ⋆
      Eq (aadBs.At aadPtr) ⋆ Eq (inBs.At inPtr) ⋆ R ⋆ Eq (pk.At cfgPtr)) m2)
    (hk : ∀ m3, (Eq ((if is256 then AesGcm.aes256GcmBsslCfg key nonce 12 16 maxOut
        else AesGcm.aes128GcmBsslCfg key nonce 12 16 maxOut).At cfgPtr) ⋆
      Eq (key.At rawCtx) ⋆ A ⋆ Eq (nonce.At noncePtr) ⋆ B ⋆ Eq (oldOut.At outPtr) ⋆
      Eq (aadBs.At aadPtr) ⋆ Eq (inBs.At inPtr) ⋆ R) m3 → wpRoInd ro Γ Ψ Q X (k ()) m3) :
    wpRoInd ro Γ Ψ Q X (.call (as := [i64, i64, i64, i64, i64, i32]) (bs := []) "fill_cfg_words"
      (hint := hint) (Arg.var cfgPtr, Arg.var rawCtx, Arg.imm (if is256 then 32#64 else 16#64),
        Arg.var noncePtr, Arg.var maxOutBv, Arg.imm 1#32, ()) k) m2 := by
  let F := A ⋆ B ⋆ Eq (oldOut.At outPtr) ⋆ Eq (aadBs.At aadPtr) ⋆ Eq (inBs.At inPtr) ⋆ R
  have hcfgR := eq_At_to_region_sep (n := if is256 then 68 else 52) hpkL (by fperm hm2)
  refine wpRoInd_call_m hFill ⟨key, nonce, F,
    by dsimp only [Arg.val]; cases is256 <;> simpa using hkl, hnl,
    Or.inl ⟨by decide, by cases is256 <;> simp, by cases is256 <;> (rw [hkl]; fperm [F] hcfgR),
      fun m3 hm3 => ?_⟩⟩
  dsimp only [Arg.val] at hm3; rw [hmaxEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmaxLt] at hm3
  cases is256 <;> (simp only [Bool.false_eq_true, ↓reduceIte,
    show ((16#64 : BitVec 64) == 16#64) = true by decide,
    show ((32#64 : BitVec 64) == 16#64) = false by decide] at hm3 ⊢; exact hk m3 (by fperm [F] hm3))
private theorem aead_gcm_seal_zero_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {hint1 hint2 : InlineHint} (is256 : Bool) {sealFn : Sym}
    (hSeal : Γ.Has sealFn (AesGcm.aesGcmBsslSealSpec is256))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroSpec)
    {outPtr cfgPtr aadPtr ptPtr rawCtx noncePtr : BitVec 64}
    {key nonce oldOut aadBs ptBs : List UInt8} {A B R : Mem 64 → Prop} {m3 : Mem 64}
    {k : Tup Val [i64] → Tup Val [] → Expr Val Cont rs}
    (hkl : key.length = if is256 then 32 else 16) (hnl : nonce.length = 12)
    (hol : oldOut.length = ptBs.length + 16) (haadM : aadBs.length ≤ AesGcm.gcmMaxAadBytes)
    (hptM : ptBs.length ≤ AesGcm.gcmMaxPtBytes)
    (halias : AesGcm.gcmCheckAliasB ptPtr (BitVec.ofNat 64 ptBs.length) outPtr
      (BitVec.ofNat 64 (ptBs.length + 16)) = true) (hptLt : ptBs.length + 16 < 2 ^ 64)
    (hm3 : (Eq ((if is256 then AesGcm.aes256GcmBsslCfg key nonce 12 16 (ptBs.length + 16)
        else AesGcm.aes128GcmBsslCfg key nonce 12 16 (ptBs.length + 16)).At cfgPtr) ⋆
      Eq (key.At rawCtx) ⋆ A ⋆ Eq (nonce.At noncePtr) ⋆ B ⋆ Eq (oldOut.At outPtr) ⋆
      Eq (aadBs.At aadPtr) ⋆ Eq (ptBs.At ptPtr) ⋆ R) m3)
    (hk : ∀ m5 m6, (Eq m6 ⋆ region cfgPtr (if is256 then 68 else 52)) m5 →
      (Eq (key.At rawCtx) ⋆ A ⋆ Eq (nonce.At noncePtr) ⋆ B ⋆
       Eq ((AesGcm.aesGcmSealVarTag is256 key nonce aadBs ptBs 16).At outPtr) ⋆
       Eq (aadBs.At aadPtr) ⋆ Eq (ptBs.At ptPtr) ⋆ R) m6 →
      wpRoInd ro Γ Ψ Q X (k (1#64, ()) ()) m5) :
    wpRoInd ro Γ Ψ Q X
      (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) sealFn (hint := hint1)
        (Arg.var outPtr, Arg.var cfgPtr, Arg.var aadPtr, Arg.var (BitVec.ofNat 64 aadBs.length),
         Arg.var ptPtr, Arg.var (BitVec.ofNat 64 ptBs.length), ()) fun rc =>
       .call (as := [i64, i64]) (bs := []) "bssl_memzero_u8" (hint := hint2)
         (Arg.var cfgPtr, Arg.imm (BitVec.ofNat 64 (if is256 then 68 else 52)), ()) (k rc)) m3 := by
  let F := Eq (key.At rawCtx) ⋆ A ⋆ Eq (nonce.At noncePtr) ⋆ B ⋆ R
  refine wpRoInd_call_m hSeal ⟨key, nonce, 12, 16, ptBs.length + 16,
    Eq (oldOut.At outPtr) ⋆ Eq (aadBs.At aadPtr) ⋆ Eq (ptBs.At ptPtr) ⋆ F, hkl, hnl,
    by decide, by decide, hptLt, by cases is256 <;> fperm [F] hm3,
    Or.inr (Or.inr (Or.inl ⟨by simpa [vals, Arg.val] using halias, rfl, by decide, by decide,
      oldOut, aadBs, ptBs, F, hol, Nat.le_refl _, haadM, hptM, rfl, rfl,
      by cases is256 <;> fperm [F] hm3, fun m4 hm4 => ?_⟩))⟩
  dsimp only [Arg.val] at hm4
  rw [show oldOut.drop (ptBs.length + 16) = [] by simp [hol], List.append_nil] at hm4
  refine aead_zero_reclaim_wp hZero
    (cfgBs := if is256 then AesGcm.aes256GcmBsslCfg key nonce 12 16 (ptBs.length + 16)
      else AesGcm.aes128GcmBsslCfg key nonce 12 16 (ptBs.length + 16))
    (cfgN := if is256 then 68 else 52)
    (P := Eq ((AesGcm.aesGcmSealVarTag is256 key nonce aadBs ptBs 16).At outPtr) ⋆
      Eq (aadBs.At aadPtr) ⋆ Eq (ptBs.At ptPtr) ⋆ F)
    (by cases is256 <;> simp [AesGcm.aes128GcmBsslCfg, AesGcm.aes256GcmBsslCfg, hkl, hnl,
      AesGcm.u64ToLEBytes_length]) (by cases is256 <;> decide)
    (by cases is256 <;> fperm hm4) fun m5 m6 hm6s hm6p => hk m5 m6 hm6s (by fperm [F] hm6p)
private theorem aead_gcm_open_zero_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {hint1 hint2 : InlineHint} (is256 : Bool) {openFn : Sym}
    (hOpen : Γ.Has openFn (AesGcm.aesGcmBsslOpenSpec is256))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroSpec)
    {outPtr cfgPtr aadPtr ctPtr rawCtx noncePtr : BitVec 64}
    {key nonce oldOut aadBs ctTag : List UInt8} {ctLen : Nat} {A B R : Mem 64 → Prop} {m3 : Mem 64}
    {k : Tup Val [i64] → Tup Val [] → Expr Val Cont rs}
    (hkl : key.length = if is256 then 32 else 16) (hnl : nonce.length = 12)
    (hctl : ctTag.length = ctLen + 16) (hol : oldOut.length = ctLen)
    (haadM : aadBs.length ≤ AesGcm.gcmMaxAadBytes) (hctM : ctLen ≤ AesGcm.gcmMaxPtBytes)
    (halias : AesGcm.gcmCheckAliasB ctPtr (BitVec.ofNat 64 (ctLen + 16)) outPtr
      (BitVec.ofNat 64 ctLen) = true) (hctLt : ctLen + 16 < 2 ^ 64)
    (hm3 : (Eq ((if is256 then AesGcm.aes256GcmBsslCfg key nonce 12 16 ctLen
        else AesGcm.aes128GcmBsslCfg key nonce 12 16 ctLen).At cfgPtr) ⋆
      Eq (key.At rawCtx) ⋆ A ⋆ Eq (nonce.At noncePtr) ⋆ B ⋆ Eq (oldOut.At outPtr) ⋆
      Eq (aadBs.At aadPtr) ⋆ Eq (ctTag.At ctPtr) ⋆ R) m3)
    (hk : ∀ m5 m6, let op :=
        AesGcm.aesGcmOpenVarTag is256 key nonce aadBs (ctTag.take ctLen) (ctTag.drop ctLen) 16
      (Eq m6 ⋆ region cfgPtr (if is256 then 68 else 52)) m5 →
      (Eq (key.At rawCtx) ⋆ A ⋆ Eq (nonce.At noncePtr) ⋆ B ⋆
       Eq ((match op with | some pt => pt | none => List.replicate ctLen 0).At outPtr) ⋆
       Eq (aadBs.At aadPtr) ⋆ Eq (ctTag.At ctPtr) ⋆ R) m6 →
      wpRoInd ro Γ Ψ Q X (k (if op.isSome then 1#64 else 0#64, ()) ()) m5) :
    wpRoInd ro Γ Ψ Q X
      (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) openFn (hint := hint1)
        (Arg.var outPtr, Arg.var cfgPtr, Arg.var aadPtr, Arg.var (BitVec.ofNat 64 aadBs.length),
         Arg.var ctPtr, Arg.var (BitVec.ofNat 64 (ctLen + 16)), ()) fun rc =>
       .call (as := [i64, i64]) (bs := []) "bssl_memzero_u8" (hint := hint2)
         (Arg.var cfgPtr, Arg.imm (BitVec.ofNat 64 (if is256 then 68 else 52)), ()) (k rc)) m3 := by
  let F := Eq (key.At rawCtx) ⋆ A ⋆ Eq (nonce.At noncePtr) ⋆ B ⋆ R
  refine wpRoInd_call_m hOpen ⟨key, nonce, 12, 16, ctLen,
    Eq (oldOut.At outPtr) ⋆ Eq (aadBs.At aadPtr) ⋆ Eq (ctTag.At ctPtr) ⋆ F, hkl, hnl, by decide,
    by decide, by omega, by cases is256 <;> fperm [F] hm3,
    Or.inr (Or.inr (Or.inl ⟨by simpa [vals, Arg.val] using halias, rfl, by decide, by decide,
      oldOut, aadBs, ctTag, ctLen, F, hctl, hol, Nat.le_refl _, haadM, hctM, rfl, rfl,
      by cases is256 <;> fperm [F] hm3, fun m4 hm4 => ?_⟩))⟩
  dsimp only [Arg.val] at hm4
  refine aead_zero_reclaim_wp hZero
    (cfgBs := if is256 then AesGcm.aes256GcmBsslCfg key nonce 12 16 ctLen
      else AesGcm.aes128GcmBsslCfg key nonce 12 16 ctLen) (cfgN := if is256 then 68 else 52)
    (P := Eq ((match AesGcm.aesGcmOpenVarTag is256 key nonce aadBs (ctTag.take ctLen)
        (ctTag.drop ctLen) 16 with
      | some pt => pt ++ oldOut.drop ctLen | none => List.replicate ctLen 0).At outPtr) ⋆
      Eq (aadBs.At aadPtr) ⋆ Eq (ctTag.At ctPtr) ⋆ F)
    (by cases is256 <;> simp [AesGcm.aes128GcmBsslCfg, AesGcm.aes256GcmBsslCfg, hkl, hnl,
      AesGcm.u64ToLEBytes_length]) (by cases is256 <;> decide)
    (by cases is256 <;> fperm hm4) fun m5 m6 hm6s hm6p => ?_
  have hfin := hk m5 m6 hm6s
  cases hop : AesGcm.aesGcmOpenVarTag is256 key nonce aadBs (ctTag.take ctLen)
      (ctTag.drop ctLen) 16 with
  | none => simp only [hop, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hm6p hfin ⊢
            exact hfin (by fperm [F] hm6p)
  | some pt => simp only [hop, Option.isSome_some, ↓reduceIte,
                 show oldOut.drop ctLen = [] by simp [hol], List.append_nil] at hm6p hfin ⊢
               exact hfin (by fperm [F] hm6p)
private theorem bv64_sub16 {n : Nat} (hlt : n + 16 < 2 ^ 64) :
    BitVec.ofNat 64 (n + 16) - 16#64 = BitVec.ofNat 64 n := by
  simpa using bv64_sub_ofNat (a := n + 16) (b := 16) (by omega) hlt
private theorem aead_open_ret {α : Type} {op : Option α} {Q : Post [i32]} {m : Mem 64} {P : Prop}
    (hQ : P → Q (if op.isSome then 1#32 else 0#32, ()) m) (hp : P) :
    Q (BitVec.setWidth 32 (if op.isSome then 1#64 else 0#64), ()) m := by cases op <;> exact hQ hp
local macro "gcm_seal_go" b:term "," hm:ident : tactic => `(tactic| (sym => fsteps; tactic =>
  rename_i _ pk _ _ hm2; have hm2' := sep_eq_m_elim $hm hm2; clear hm2; sym => fsteps; tactic =>
    refine aead_gcm_fill_wp $b ‹_› ‹_› ‹_› (by dsimp; omega) (bv64_add_ofNat ‹_›) ‹_› hm2'
      fun _ hm3 => by sym => fsteps; tactic =>
        refine aead_gcm_seal_zero_wp $b ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› hm3 fun _ m6 s p => by
          sym => fsteps; tactic => exact ⟨m6, s, by sym => fsteps; tactic => exact p⟩))
local macro "gcm_open_go" b:term "," hm:ident "," hQ:ident : tactic => `(tactic| (
  sym => fsteps; tactic =>
    rename_i _ pk _ _ hm2; have hm2' := sep_eq_m_elim $hm hm2; clear hm2; sym => fsteps; tactic =>
      refine aead_gcm_fill_wp $b ‹_› ‹_› ‹_› (by dsimp; omega) (bv64_sub16 ‹_›) (by omega) hm2'
        fun _ hm3 => by sym => fsteps; tactic =>
          refine aead_gcm_open_zero_wp $b ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› hm3
            fun _ m6 s p => by sym => fsteps; tactic => exact ⟨m6, s, aead_open_ret ($hQ m6) p⟩))
public theorem bssl_aead_aes128_sealv_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hFill : Γ.Has "fill_cfg_words" fillCfgWordsSpec)
    (hSeal : Γ.Has "aes128_gcm_bssl_seal" (AesGcm.aesGcmBsslSealSpec false))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroSpec) :
    ∀ xs m Q X, aeadGcmSealvSpec false xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_aead_aes128_sealv_body xs m Q X := by
  rintro ⟨rawCtx, iovs, numIovs, noncePtr, ad, numAd, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wpRoInd, bssl_aead_aes128_sealv_body, aeadGcmSealvSpec] at hspec ⊢
  aead_counts_step numIovs numAd hspec
  rcases hspec with ⟨outPtr, ptPtr, aadPtr, key, nonce, oldOut, aadBs, ptBs, R,
    hkl, hnl, hol, haadM, hptM, halias, hm, hQ⟩
  have hptLt : ptBs.length + 16 < 2 ^ 64 := by unfold AesGcm.gcmMaxPtBytes at hptM; omega
  dsimp only [IovecMem, IvecMem] at hm hQ; gcm_seal_go false, hm
public theorem bssl_aead_aes128_openv_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hFill : Γ.Has "fill_cfg_words" fillCfgWordsSpec)
    (hOpen : Γ.Has "aes128_gcm_bssl_open" (AesGcm.aesGcmBsslOpenSpec false))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroSpec) :
    ∀ xs m Q X, aeadGcmOpenvSpec false xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_aead_aes128_openv_body xs m Q X := by
  rintro ⟨rawCtx, iovs, numIovs, noncePtr, ad, numAd, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wpRoInd, bssl_aead_aes128_openv_body, aeadGcmOpenvSpec] at hspec ⊢
  aead_counts_step numIovs numAd hspec
  rcases hspec with ⟨outPtr, ctPtr, iovLen, aadPtr, R0, hm0, hrest⟩; dsimp only [IovecMem] at hm0
  by_cases hsh : iovLen.toNat < 16
  · rw [ite_eq_left hsh] at hrest; sym => fsteps
  · rw [ite_eq_right hsh] at hrest
    rcases hrest with ⟨key, nonce, oldOut, aadBs, ctTag, ctLen, R, hkl, hnl, hctl, hol, hiov,
      haadM, hctM, halias, hm, hQ⟩
    subst hiov; have hctLt : ctLen + 16 < 2 ^ 64 := by unfold AesGcm.gcmMaxPtBytes at hctM; omega
    dsimp only [IovecMem, IvecMem] at hm hQ
    sym => fsteps; tactic => clear hm0; gcm_open_go false, hm, hQ
public theorem bssl_aead_aes256_sealv_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hFill : Γ.Has "fill_cfg_words" fillCfgWordsSpec)
    (hSeal : Γ.Has "aes256_gcm_bssl_seal" (AesGcm.aesGcmBsslSealSpec true))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroSpec) :
    ∀ xs m Q X, aeadGcmSealvSpec true xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_aead_aes256_sealv_body xs m Q X := by
  rintro ⟨rawCtx, iovs, numIovs, noncePtr, ad, numAd, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wpRoInd, bssl_aead_aes256_sealv_body, aeadGcmSealvSpec] at hspec ⊢
  aead_counts_step numIovs numAd hspec
  rcases hspec with ⟨outPtr, ptPtr, aadPtr, key, nonce, oldOut, aadBs, ptBs, R,
    hkl, hnl, hol, haadM, hptM, halias, hm, hQ⟩
  have hptLt : ptBs.length + 16 < 2 ^ 64 := by unfold AesGcm.gcmMaxPtBytes at hptM; omega
  dsimp only [IovecMem, IvecMem] at hm hQ; gcm_seal_go true, hm
public theorem bssl_aead_aes256_openv_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hFill : Γ.Has "fill_cfg_words" fillCfgWordsSpec)
    (hOpen : Γ.Has "aes256_gcm_bssl_open" (AesGcm.aesGcmBsslOpenSpec true))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroSpec) :
    ∀ xs m Q X, aeadGcmOpenvSpec true xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_aead_aes256_openv_body xs m Q X := by
  rintro ⟨rawCtx, iovs, numIovs, noncePtr, ad, numAd, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wpRoInd, bssl_aead_aes256_openv_body, aeadGcmOpenvSpec] at hspec ⊢
  aead_counts_step numIovs numAd hspec
  rcases hspec with ⟨outPtr, ctPtr, iovLen, aadPtr, R0, hm0, hrest⟩; dsimp only [IovecMem] at hm0
  by_cases hsh : iovLen.toNat < 16
  · rw [ite_eq_left hsh] at hrest; sym => fsteps
  · rw [ite_eq_right hsh] at hrest
    rcases hrest with ⟨key, nonce, oldOut, aadBs, ctTag, ctLen, R, hkl, hnl, hctl, hol, hiov,
      haadM, hctM, halias, hm, hQ⟩
    subst hiov; have hctLt : ctLen + 16 < 2 ^ 64 := by unfold AesGcm.gcmMaxPtBytes at hctM; omega
    dsimp only [IovecMem, IvecMem] at hm hQ
    sym => fsteps; tactic => clear hm0; gcm_open_go true, hm, hQ
public theorem bssl_aead_chacha_sealv_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hFill : Γ.Has "fill_cfg_words" fillCfgWordsSpec)
    (hSeal : Γ.Has "aead_chacha20_poly1305_bssl_seal" ChaChaPoly.aeadChaChaBsslSealSpec_wp)
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroSpec) :
    ∀ xs m Q X, aeadChachaSealvSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_aead_chacha_sealv_body xs m Q X := by
  rintro ⟨rawCtx, iovs, numIovs, noncePtr, ad, numAd, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wpRoInd, bssl_aead_chacha_sealv_body, aeadChachaSealvSpec] at hspec ⊢
  aead_counts_step numIovs numAd hspec
  rcases hspec with ⟨outPtr, ptPtr, aadPtr, key, nonce, oldOut, aadBs, ptBs, R,
    hkl, hnl, hol, haadM, hptM, halias, hm, hQ⟩
  have hptLt : ptBs.length + 16 < 2 ^ 64 := by unfold ChaChaPoly.aeadMaxPtLen at hptM; omega
  dsimp only [IovecMem, IvecMem] at hm hQ
  sym => fsteps; tactic =>
    rename_i m2 pk _ _ hm2; have hpkL : pk.length = 60 := by omega
    have hm2' := sep_eq_m_elim hm hm2; clear hm2
    sym => fsteps; tactic =>
      have hcfgR := eq_At_to_region_sep (n := 60) hpkL (by fperm hm2')
      refine wpRoInd_call_m hFill ⟨key, nonce, _, by dsimp only [Arg.val]; simpa using hkl,
        hnl, Or.inr ⟨rfl, rfl, by fperm hcfgR, fun m3 hm3 => ?_⟩⟩
      dsimp only [Arg.val] at hm3
      simp only [show (16 : BitVec 64) = 16#64 from rfl, bv64_add_ofNat hptLt,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hptLt] at hm3
      sym => fsteps; tactic =>
        refine wpRoInd_call_m hSeal ⟨key, nonce, 12, ptBs.length + 16, _, hkl, hnl,
          by decide, hptLt, by fperm hm3,
          Or.inr (Or.inr (Or.inl ⟨by simpa [vals, Arg.val] using halias, rfl,
            oldOut, aadBs, ptBs, _, hol, Nat.le_refl _, haadM, hptM, rfl, rfl,
            by fperm hm3, fun m4 hm4 => ?_⟩))⟩
        rw [show oldOut.drop (ptBs.length + 16) = [] by simp [hol], List.append_nil] at hm4
        refine aead_zero_reclaim_wp hZero (cfgN := 60)
          (ChaChaPoly.chachaBsslCfg_length hkl hnl 12 (ptBs.length + 16)) (by decide)
          (by fperm hm4) fun _ m6 hm6s hm6p => by
            sym => fsteps; tactic => exact ⟨m6, hm6s, by sym => fsteps; tactic => fperm hm6p⟩
public theorem bssl_aead_chacha_openv_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hFill : Γ.Has "fill_cfg_words" fillCfgWordsSpec)
    (hOpen : Γ.Has "aead_chacha20_poly1305_bssl_open" ChaChaPoly.aeadChaChaBsslOpenSpec_wp)
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroSpec) :
    ∀ xs m Q X, aeadChachaOpenvSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_aead_chacha_openv_body xs m Q X := by
  rintro ⟨rawCtx, iovs, numIovs, noncePtr, ad, numAd, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wpRoInd, bssl_aead_chacha_openv_body, aeadChachaOpenvSpec] at hspec ⊢
  aead_counts_step numIovs numAd hspec
  rcases hspec with ⟨outPtr, ctPtr, iovLen, aadPtr, R0, hm0, hrest⟩
  dsimp only [IovecMem] at hm0
  by_cases hsh : iovLen.toNat < 16
  · rw [ite_eq_left hsh] at hrest; sym => fsteps
  · rw [ite_eq_right hsh] at hrest
    rcases hrest with ⟨key, nonce, oldOut, aadBs, ctTag, ctLen, R,
      hkl, hnl, hctl, hol, hiov, haadM, hctM, halias, hm, hQ⟩
    subst hiov
    have hctLt : ctLen + 16 < 2 ^ 64 := by unfold ChaChaPoly.aeadMaxPtLen at hctM; omega
    dsimp only [IovecMem, IvecMem] at hm hQ
    sym => fsteps; tactic =>
      clear hm0; sym => fsteps; tactic =>
        rename_i m2 pk _ _ hm2; have hpkL : pk.length = 60 := by omega
        have hm2' := sep_eq_m_elim hm hm2; clear hm2
        sym => fsteps; tactic =>
          have hcfgR := eq_At_to_region_sep (n := 60) hpkL (by fperm hm2')
          refine wpRoInd_call_m hFill ⟨key, nonce, _,
            by dsimp only [Arg.val]; simpa using hkl, hnl,
            Or.inr ⟨rfl, rfl, by fperm hcfgR, fun m3 hm3 => ?_⟩⟩
          dsimp only [Arg.val] at hm3
          simp only [show (16 : BitVec 64) = 16#64 from rfl, bv64_sub16 hctLt,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ctLen < 2 ^ 64)] at hm3
          sym => fsteps; tactic =>
            refine wpRoInd_call_m hOpen ⟨key, nonce, 12, ctLen, _, hkl, hnl,
              by decide, by omega, by fperm hm3,
              Or.inr (Or.inr (Or.inl ⟨by simpa [vals, Arg.val] using halias, rfl,
                oldOut, aadBs, ctTag, ctLen, _, hctl, hol, Nat.le_refl _, haadM, hctM,
                rfl, rfl, by fperm hm3, fun m4 hm4 => ?_⟩))⟩
            refine aead_zero_reclaim_wp hZero (cfgN := 60)
              (ChaChaPoly.chachaBsslCfg_length hkl hnl 12 ctLen) (by decide) (by fperm hm4)
              fun _ m6 hm6s hm6p => by
                sym => fsteps; tactic =>
                  refine ⟨m6, hm6s, ?_⟩; dsimp only [wpRoInd, vals, Arg.val]
                  cases hop : ChaChaPoly.aead_chacha20_poly1305_open key nonce aadBs
                      (ctTag.take ctLen) (ctTag.drop ctLen) with
                  | none =>
                    simp only [hop, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
                      at hm6p hQ ⊢; exact hQ m6 (by fperm hm6p)
                  | some pt =>
                    simp only [hop, Option.isSome_some, ↓reduceIte,
                      show oldOut.drop ctLen = [] by simp [hol], List.append_nil]
                      at hm6p hQ ⊢; exact hQ m6 (by fperm hm6p)

/-! ## 3. `BSSL_BIO_MEM` (`crypto/bio/bio_mem.cc`, 72 B `BIO_METHOD` Exact ABI) -/

private theorem list_split6_40 (xs : List UInt8) (h : xs.length = 40) :
    xs = xs.take 8 ++ (xs.drop 8).take 8 ++ (xs.drop 16).take 8 ++ (xs.drop 24).take 8 ++
      (xs.drop 32).take 4 ++ (xs.drop 36).take 4 := by
  have step (k n : Nat) (ys : List UInt8) : ys.drop k = (ys.drop k).take n ++ ys.drop (k + n) := by
    simpa [List.drop_drop, Nat.add_comm] using (List.take_append_drop n (ys.drop k)).symm
  have hd40 : xs.drop 40 = [] := List.drop_of_length_le (by omega)
  have h0 := (List.take_append_drop 8 xs).symm
  rw [step 8 8, step 16 8, step 24 8, step 32 4, step 36 4, hd40, List.append_nil] at h0
  simpa [List.append_assoc] using h0
private theorem bioMem_At_eq_cells (bio : BSSL_BIO_MEM) (p : BitVec 64) :
    Eq (bio.At p) = (cell64 p bio.buf ⋆ cell64 (p + 8#64) bio.cap ⋆ cell64 (p + 16#64) bio.rd ⋆
      cell64 (p + 24#64) bio.wr ⋆ cell (t := i32) (p + 32#64) bio.flags ⋆
      cell (t := i32) (p + 36#64) bio.eof) := by
  have hsp := list_split6_40 bio.toBytes (BSSL_BIO_MEM.toBytes_length bio)
  rw [BSSL_BIO_MEM.slice_buf, BSSL_BIO_MEM.slice_cap, BSSL_BIO_MEM.slice_rd,
    BSSL_BIO_MEM.slice_wr, BSSL_BIO_MEM.slice_flags, BSSL_BIO_MEM.slice_eof] at hsp
  have h8 : ∀ v : BitVec 64, (Int.toBytes 8 v.toInt).length = 8 := fun _ => Int.toBytes_length 8 _
  have h4 : ∀ v : BitVec 32, (Int.toBytes 4 v.toInt).length = 4 := fun _ => Int.toBytes_length 4 _
  change Eq (bio.toBytes.At p) = _; conv => lhs; rw [hsp]
  rw [Mem.At_append_sep _ _ p (by simp [h8, h4]), Mem.At_append_sep _ _ p (by simp [h8, h4]),
    Mem.At_append_sep _ _ p (by simp [h8]), Mem.At_append_sep _ _ p (by simp [h8]),
    Mem.At_append_sep _ _ p (by simp [h8])]
  simp only [List.length_append, h8, h4, ← cell64_to_bytes_eq, ← cell_i32_to_bytes_eq]
public theorem bssl_bio_mem_create_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (b : BitVec 64) (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (hpre : if b = 0#64 then Q (0#32, ()) m
      else ∃ (old : BSSL_BIO_MEM) (R : Mem 64 → Prop), (Eq (old.At b) ⋆ R) m ∧
        ∀ m', (Eq ((BSSL_BIO_MEM.mk 0#64 0#64 0#64 0#64 1#32 0#32).At b) ⋆ R) m' →
          Q (1#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_bio_mem_create_body (b, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_bio_mem_create_body]
  by_cases h0 : b = 0#64
  · subst h0; rw [ite_eq_left rfl] at hpre; sym => fsteps_nogrp
  · rw [ite_eq_right h0] at hpre; rcases hpre with ⟨old, R, hm, hQ⟩
    rw [bioMem_At_eq_cells] at hm; sym => fsteps_nogrp; tactic =>
      rename_i m' hm'; rw [bioMem_At_eq_cells]; fperm hm'
public theorem bssl_bio_mem_destroy_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (b : BitVec 64) (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (hpre : if b = 0#64 then Q (1#32, ()) m
      else ∃ (bio : BSSL_BIO_MEM) (R : Mem 64 → Prop), (Eq (bio.At b) ⋆ R) m ∧
        ∀ m', (Eq (({ bio with rd := 0#64, wr := 0#64, flags := 0#32, eof := 0#32 }).At b) ⋆ R) m' →
          Q (1#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_bio_mem_destroy_body (b, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_bio_mem_destroy_body]
  by_cases h0 : b = 0#64
  · subst h0; rw [ite_eq_left rfl] at hpre; sym => fsteps_nogrp
  · rw [ite_eq_right h0] at hpre; rcases hpre with ⟨bio, R, hm, hQ⟩
    rw [bioMem_At_eq_cells] at hm; sym => fsteps_nogrp; tactic =>
      rename_i m' hm'; rw [bioMem_At_eq_cells]; fperm hm'
public theorem bssl_bio_mem_init_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (bioPtr bufPtr cap : BitVec 64) (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (hpre : if bioPtr = 0#64 ∨ bufPtr = 0#64 then Q (0#32, ()) m
      else ∃ (old : BSSL_BIO_MEM) (buf : List UInt8) (R : Mem 64 → Prop),
        cap = BitVec.ofNat 64 buf.length ∧ buf.length < 2 ^ 64 ∧
        (Eq (old.At bioPtr) ⋆ Eq (buf.At bufPtr) ⋆ R) m ∧
        let bio' := BSSL_BIO_MEM.mk bufPtr cap 0#64 0#64 1#32 0#32
        ∀ m', BioMemWf bio' buf → (BioMemState bioPtr bio' buf ⋆ R) m' → Q (1#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_bio_mem_init_body (bioPtr, bufPtr, cap, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_bio_mem_init_body]
  by_cases h0 : bioPtr = 0#64 ∨ bufPtr = 0#64
  · rw [ite_eq_left h0] at hpre; rcases h0 with rfl | rfl
    · sym => fsteps_nogrp
    · by_cases hb : bioPtr = 0#64
      · subst hb; sym => fsteps_nogrp
      · sym => fsteps_nogrp
  · rw [ite_eq_right h0] at hpre; rcases hpre with ⟨old, buf, R, hcap, hlt, hm, hQ⟩
    have hb1 : bioPtr ≠ 0#64 := fun h => h0 (Or.inl h)
    have hb2 : bufPtr ≠ 0#64 := fun h => h0 (Or.inr h)
    rw [bioMem_At_eq_cells] at hm
    sym =>
      fsteps_nogrp
      · tactic => exact ⟨hb2, hcap, Nat.le_refl _, Nat.zero_le _, hlt⟩
      · tactic => rename_i m' hm'; dsimp only [BioMemState]; rw [bioMem_At_eq_cells]; fperm hm'
private theorem bv32_sext64_pos {l : BitVec 32} (hl : l.toNat < 2 ^ 31) :
    BitVec.signExtend 64 l = BitVec.ofNat 64 l.toNat := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_signExtend]
  have hmsb : l.msb = false := by
    rw [BitVec.msb_eq_toInt]; simp only [BitVec.toInt_eq_toNat_cond,
      show 2 * l.toNat < 2 ^ 32 by omega, ↓reduceIte, decide_eq_false_iff_not]; omega
  simp [hmsb, Nat.mod_eq_of_lt (by omega : l.toNat < 2 ^ 64)]
@[expose] public def bsslBioMemBwriteSpec : Spec [i64, i64, i32] [i32] :=
  fun (b, d, l, ()) m Q _ =>
    if b = 0#64 ∨ d = 0#64 ∨ l.slt 0#32 then Q (-1#32, ()) m
    else if l = 0#32 then Q (0#32, ()) m
    else ∃ (bio : BSSL_BIO_MEM) (buf src : List UInt8) (R : Mem 64 → Prop),
      BioMemWf bio buf ∧ src.length = l.toNat ∧ l.toNat < 2 ^ 31 ∧
      (BioMemState b bio buf ⋆ Eq (src.At d) ⋆ R) m ∧
      let rd0 := if bio.rd = bio.wr then 0 else bio.rd.toNat
      let wr0 := if bio.rd = bio.wr then 0 else bio.wr.toNat
      if buf.length ≤ wr0 then
        ∀ m', (BioMemState b { bio with rd := BitVec.ofNat 64 rd0, wr := BitVec.ofNat 64 wr0 } buf ⋆
          Eq (src.At d) ⋆ R) m' → Q (-1#32, ()) m'
      else
        let n := min l.toNat (buf.length - wr0)
        let buf' := buf.take wr0 ++ src.take n ++ buf.drop (wr0 + n)
        let bio' := { bio with rd := BitVec.ofNat 64 rd0, wr := BitVec.ofNat 64 (wr0 + n) }
        ∀ m', BioMemWf bio' buf' → (BioMemState b bio' buf' ⋆ Eq (src.At d) ⋆ R) m' →
          Q (BitVec.ofNat 32 n, ()) m'
private theorem bsslBioMemBwriteSpec_mono {xs m Q1 Q2 X}
    (h : bsslBioMemBwriteSpec xs m Q1 X) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    bsslBioMemBwriteSpec xs m Q2 X := by
  rcases xs with ⟨b, d, l, ⟨⟩⟩; dsimp only [bsslBioMemBwriteSpec] at h ⊢
  by_cases h1 : b = 0#64 ∨ d = 0#64 ∨ l.slt 0#32
  · rw [ite_eq_left h1] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right h1] at h ⊢
    by_cases h2 : l = 0#32
    · rw [ite_eq_left h2] at h ⊢; exact himp _ _ h
    · rw [ite_eq_right h2] at h ⊢
      rcases h with ⟨bio, buf, src, R, hwf, hsl, hll, hm, hrest⟩
      refine ⟨bio, buf, src, R, hwf, hsl, hll, hm, ?_⟩
      by_cases h3 : buf.length ≤ if bio.rd = bio.wr then 0 else bio.wr.toNat
      · rw [ite_eq_left h3] at hrest ⊢; exact fun m' hm' => himp _ _ (hrest m' hm')
      · rw [ite_eq_right h3] at hrest ⊢; exact fun m' hwf' hm' => himp _ _ (hrest m' hwf' hm')
private theorem sep_bwrite_prep (bufPtr dstPtr : BitVec 64) (buf src : List UInt8)
    (off n : Nat) (R : Mem 64 → Prop) (m : Mem 64)
    (hle : off + n ≤ buf.length) (hnSrc : n ≤ src.length) (hbufLt : buf.length < 2 ^ 64)
    (hsrcLt : src.length < 2 ^ 64)
    (h : (Eq (buf.At bufPtr) ⋆ Eq (src.At dstPtr) ⋆ R) m) :
    (Eq (((buf.drop off).take n).At (bufPtr + BitVec.ofNat 64 off)) ⋆
      Eq ((src.take n).At dstPtr) ⋆
      (Eq ((buf.take off).At bufPtr) ⋆
       Eq ((buf.drop (off + n)).At (bufPtr + BitVec.ofNat 64 off + BitVec.ofNat 64 n)) ⋆
       Eq ((src.drop n).At (dstPtr + BitVec.ofNat 64 n)) ⋆ R)) m := by
  have h1 := sep_slice_focus bufPtr buf buf.length off n _ m rfl hle hbufLt (by fperm h)
  have h2 := sep_bytes_split (p := dstPtr) (xs := src.take n) (ys := src.drop n)
    (by simp; omega) (by rw [List.take_append_drop]; fperm h1)
  rw [List.length_take_of_le hnSrc] at h2; fperm h2
private theorem bio_bwrite_copy_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {hint : InlineHint} {Q : Post rs} {X : XPost} (hCopy : Γ.Has "bssl_memcpy_u8" bsslMemcpySpec)
    {bio : BSSL_BIO_MEM} {buf src : List UInt8} {d : BitVec 64} {rd0 wr0 n : Nat}
    {R_bio : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [] → Expr Val Cont rs}
    (hbufNe : bio.buf ≠ 0#64) (hcap : bio.cap = BitVec.ofNat 64 buf.length) (hrdLe : rd0 ≤ wr0)
    (hwr0 : wr0 ≤ buf.length) (hnLeRem : wr0 + n ≤ buf.length) (hnLeSrc : n ≤ src.length)
    (hbufLt : buf.length < 2 ^ 64) (hsrcLt : src.length < 2 ^ 64)
    (hm : (Eq (buf.At bio.buf) ⋆ Eq (src.At d) ⋆ R_bio) m)
    (hk : ∀ m1, let buf' := buf.take wr0 ++ src.take n ++ buf.drop (wr0 + n)
      BioMemWf { bio with rd := BitVec.ofNat 64 rd0, wr := BitVec.ofNat 64 (wr0 + n) } buf' →
      (Eq (buf'.At bio.buf) ⋆ Eq (src.At d) ⋆ R_bio) m1 → wpRoInd ro Γ Ψ Q X (k ()) m1) :
    wpRoInd ro Γ Ψ Q X (.call (as := [i64, i64, i64]) (bs := []) "bssl_memcpy_u8" (hint := hint)
      (Arg.var (bio.buf + BitVec.ofNat 64 wr0), Arg.var d, Arg.var (BitVec.ofNat 64 n), ()) k)
      m := by
  apply wpRoInd_call_memcpy hCopy
  refine ⟨(buf.drop wr0).take n, src.take n, _,
    by dsimp only [Arg.val]; rw [List.length_take_of_le (by simp; omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)],
    by dsimp only [Arg.val]; rw [List.length_take_of_le hnLeSrc, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)],
    by dsimp only [Arg.val]; omega,
    by dsimp only [Arg.val]; exact sep_bwrite_prep bio.buf d buf src wr0 n _ _ hnLeRem hnLeSrc
         hbufLt hsrcLt (by fperm hm), fun m1 hm1 => ?_⟩
  dsimp only [Arg.val] at hm1
  have hsrcM := sep_bytes_merge (p := d) (xs := src.take n) (ys := src.drop n)
    (by simp; omega) (by rw [List.length_take_of_le hnLeSrc]; fperm hm1)
  rw [List.take_append_drop] at hsrcM
  have hbm1 := sep_bytes_merge (p := bio.buf) (xs := buf.take wr0) (ys := src.take n)
    (by simp [List.length_take_of_le hnLeSrc]; omega)
    (by rw [List.length_take_of_le hwr0]; fperm hsrcM)
  have hbm2 := sep_bytes_merge (p := bio.buf) (xs := buf.take wr0 ++ src.take n)
    (ys := buf.drop (wr0 + n)) (by simp [List.length_take_of_le hnLeSrc]; omega)
    (by rw [show bio.buf + BitVec.ofNat 64 (buf.take wr0 ++ src.take n).length =
          bio.buf + BitVec.ofNat 64 wr0 + BitVec.ofNat 64 n from by
          simp only [List.length_append, List.length_take_of_le hwr0,
            List.length_take_of_le hnLeSrc]
          rw [← bv64_add_ofNat (by omega : wr0 + n < 2 ^ 64), BitVec.add_assoc]]; fperm hbm1)
  have hlen' : (buf.take wr0 ++ src.take n ++ buf.drop (wr0 + n)).length = buf.length := by
    simp [List.length_take_of_le hnLeSrc]; omega
  have hmod : (BitVec.ofNat 64 (wr0 + n)).toNat = wr0 + n := by
    simp [Nat.mod_eq_of_lt (by omega : wr0 + n < 2 ^ 64)]
  exact hk m1 ⟨hbufNe, (by rw [hlen']; exact hcap),
    (by simp [hmod, Nat.mod_eq_of_lt (by omega : rd0 < 2 ^ 64)]; omega),
    (by rw [hlen', hmod]; omega), (by rw [hlen']; exact hbufLt)⟩ (by fperm hbm2)
private theorem bv64_trunc32_ofNat {n : Nat} (h : n < 2 ^ 32) :
    BitVec.setWidth 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n :=
  BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt h])
private theorem bio_bwrite_sext_eq {l : BitVec 32} {n : Nat} (hl : l.toNat < 2 ^ 31)
    (h : l.toNat = n) : BitVec.signExtend 64 l = BitVec.ofNat 64 n := by rw [bv32_sext64_pos hl, h]
private theorem bio_bwrite_sub_eq {a b n : Nat} (hle : b ≤ a) (hlt : a < 2 ^ 64) (h : a - b = n) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 n := by rw [bv64_sub_ofNat hle hlt, h]
public theorem bssl_bio_mem_bwrite_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hCopy : Γ.Has "bssl_memcpy_u8" bsslMemcpySpec) :
    ∀ xs m Q X, bsslBioMemBwriteSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_bio_mem_bwrite_body xs m Q X := by
  rintro ⟨b, d, l, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wpRoInd, bssl_bio_mem_bwrite_body, bsslBioMemBwriteSpec] at hspec ⊢
  by_cases hbad : b = 0#64 ∨ d = 0#64 ∨ l.slt 0#32
  · rw [ite_eq_left hbad] at hspec; rcases hbad with rfl | rfl | hneg
    · sym => fsteps
    · by_cases hb : b = 0#64 <;> ((try subst hb); sym => fsteps)
    · by_cases hb : b = 0#64
      · subst hb; sym => fsteps
      · by_cases hd : d = 0#64 <;> ((try subst hd); sym => fsteps)
  · rw [ite_eq_right hbad] at hspec
    have hb : b ≠ 0#64 := (hbad <| .inl ·); have hd : d ≠ 0#64 := (hbad <| .inr <| .inl ·)
    have hnn : l.slt 0#32 = false := by
      cases h : l.slt 0#32; rfl; exact absurd h (fun hc => hbad (Or.inr (Or.inr hc)))
    by_cases hl0 : l = 0#32
    · subst hl0; rw [ite_eq_left rfl] at hspec; sym => fsteps
    · rw [ite_eq_right hl0] at hspec
      rcases hspec with ⟨bio, buf, src, R, ⟨hbufNe, hcap, hrdLe, hwrLe, hbufLt⟩, hsrcL, hlLt, hm,
        hrest⟩
      have hlPos : 0 < l.toNat := Nat.pos_of_ne_zero fun h => hl0 (BitVec.eq_of_toNat_eq h)
      have hsextN : (BitVec.signExtend 64 l).toNat = l.toNat := by
        rw [bv32_sext64_pos hlLt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      dsimp only [BioMemState] at hm; rw [bioMem_At_eq_cells, hcap] at hm
      by_cases heq : bio.rd = bio.wr
      · simp only [heq, ↓reduceIte] at hrest; by_cases hfull : buf.length ≤ 0
        · rw [ite_eq_left hfull] at hrest
          sym => fsteps; tactic => dsimp only [BioMemState]; rw [bioMem_At_eq_cells, hcap]; fperm
        · rw [ite_eq_right hfull] at hrest
          let n := min l.toNat (buf.length - 0); have hnPos : 0 < n := by omega
          have hrc := bv64_trunc32_ofNat (by omega : n < 2 ^ 32)
          sym => fsteps <;> tactic =>
            (try rw [bio_bwrite_sext_eq hlLt (by omega : l.toNat = n)])
            (try rw [bio_bwrite_sub_eq (Nat.zero_le _) hbufLt (by omega : buf.length - 0 = n)])
            refine bio_bwrite_copy_wp (src := src) hCopy hbufNe hcap (Nat.le_refl 0)
              (Nat.zero_le _) (by omega) (by omega) hbufLt (by omega) (by fperm) fun _ hwf' m1 => ?_
            generalize hbuf' : (buf.take 0 ++ src.take n ++ buf.drop (0 + n)) = buf' at m1
            sym => fsteps; tactic =>
              rw [hrc]; refine hrest _ hwf' ?_; dsimp only [BioMemState]
              rw [bioMem_At_eq_cells, hcap, hbuf', ← bv64_add_ofNat (by omega : 0 + n < 2 ^ 64)]
              fperm
      · simp only [heq, ↓reduceIte] at hrest
        rw [show bio.rd = BitVec.ofNat 64 bio.rd.toNat by simp,
          show bio.wr = BitVec.ofNat 64 bio.wr.toNat by simp] at hm
        by_cases hfull : buf.length ≤ bio.wr.toNat
        · rw [ite_eq_left hfull] at hrest
          sym => fsteps; tactic => dsimp only [BioMemState]; rw [bioMem_At_eq_cells, hcap]; fperm
        · rw [ite_eq_right hfull] at hrest
          let n := min l.toNat (buf.length - bio.wr.toNat); have hnPos : 0 < n := by omega
          have hrc := bv64_trunc32_ofNat (by omega : n < 2 ^ 32)
          sym => fsteps <;> tactic =>
            (try rw [bio_bwrite_sext_eq hlLt (by omega : l.toNat = n)])
            (try rw [bio_bwrite_sub_eq hwrLe hbufLt (by omega : buf.length - bio.wr.toNat = n)])
            refine bio_bwrite_copy_wp (src := src) hCopy hbufNe hcap hrdLe hwrLe (by omega)
              (by omega) hbufLt (by omega) (by fperm) fun _ hwf' m1 => ?_
            generalize hbuf' : (buf.take bio.wr.toNat ++ src.take n ++
              buf.drop (bio.wr.toNat + n)) = buf' at m1
            sym => fsteps; tactic =>
              rw [hrc]; refine hrest _ hwf' ?_; dsimp only [BioMemState]
              rw [bioMem_At_eq_cells, hcap, hbuf',
                ← bv64_add_ofNat (by omega : bio.wr.toNat + n < 2 ^ 64)]; fperm
public theorem bssl_bio_mem_bwrite_ex_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hBwrite : Γ.Has "bssl_bio_mem_bwrite" bsslBioMemBwriteSpec)
    (b inPtr inl wrPtr : BitVec 64) (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (hpre : (if wrPtr = 0#64 then
        if 2147483647 < inl.toNat then Q (0#32, ()) m
        else bsslBioMemBwriteSpec (b, inPtr, BitVec.setWidth 32 inl, ()) m
          (fun (rc, ()) m1 => Q (if rc.slt 0#32 then 0#32 else 1#32, ()) m1) X
      else ∃ (oldW : BitVec 64) (R0 : Mem 64 → Prop), (cell64 wrPtr oldW ⋆ R0) m ∧
        ∀ m0, (cell64 wrPtr 0#64 ⋆ R0) m0 →
          if 2147483647 < inl.toNat then Q (0#32, ()) m0
          else bsslBioMemBwriteSpec (b, inPtr, BitVec.setWidth 32 inl, ()) m0
            (fun (rc, ()) m1 =>
              if rc.slt 0#32 then Q (0#32, ()) m1
              else ∃ R1, (cell64 wrPtr 0#64 ⋆ R1) m1 ∧
                ∀ m2, (cell64 wrPtr (BitVec.signExtend 64 rc) ⋆ R1) m2 → Q (1#32, ()) m2) X)) :
    Func.wpRoInd ro Γ Ψ bssl_bio_mem_bwrite_ex_body (b, inPtr, inl, wrPtr, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_bio_mem_bwrite_ex_body]
  by_cases hw0 : wrPtr = 0#64
  · subst hw0; rw [ite_eq_left rfl] at hpre
    by_cases hbig : 2147483647 < inl.toNat
    · rw [ite_eq_left hbig] at hpre; sym => fsteps
    · rw [ite_eq_right hbig] at hpre; sym => fsteps; tactic =>
        refine wpRoInd_call_m hBwrite (bsslBioMemBwriteSpec_mono hpre fun ⟨rc, ⟨⟩⟩ m1 hq => ?_)
        dsimp only at hq
        by_cases hlt : rc.slt 0#32
        · rw [ite_eq_left hlt] at hq; sym => fsteps
        · rw [ite_eq_right hlt] at hq; sym => fsteps
  · rw [ite_eq_right hw0] at hpre; rcases hpre with ⟨oldW, R0, hm0, hcont⟩
    by_cases hbig : 2147483647 < inl.toNat
    · sym => fsteps; tactic =>
        rename_i m0 hm0'; have hc := hcont m0 (by fperm hm0'); rw [ite_eq_left hbig] at hc; exact hc
    · sym => fsteps; tactic =>
        rename_i m0 hm0'; have hc := hcont m0 (by fperm hm0'); rw [ite_eq_right hbig] at hc
        refine wpRoInd_call_m hBwrite (bsslBioMemBwriteSpec_mono hc fun ⟨rc, ⟨⟩⟩ m1 hq => ?_)
        dsimp only at hq
        by_cases hlt : rc.slt 0#32
        · rw [ite_eq_left hlt] at hq; sym => fsteps
        · rw [ite_eq_right hlt] at hq; rcases hq with ⟨R1, hm1, hQ2⟩
          sym => fsteps; tactic => rename_i m2 hm2; fperm hm2
public theorem bssl_bio_mem_bread_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hCopy : Γ.Has "bssl_memcpy_u8" bsslMemcpySpec)
    (b d : BitVec 64) (l : BitVec 32) (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (hpre : if b = 0#64 ∨ d = 0#64 ∨ l.slt 0#32 then Q (-1#32, ()) m
      else if l = 0#32 then Q (0#32, ()) m
      else ∃ (bio : BSSL_BIO_MEM) (buf dst : List UInt8) (R : Mem 64 → Prop),
        BioMemWf bio buf ∧ dst.length = l.toNat ∧ l.toNat < 2 ^ 31 ∧
        (BioMemState b bio buf ⋆ Eq (dst.At d) ⋆ R) m ∧
        let avail := bio.wr.toNat - bio.rd.toNat
        if avail = 0 then Q (if bio.eof ≠ 0#32 then 0#32 else -1#32, ()) m
        else
          let n := min l.toNat avail
          let dst' := (buf.drop bio.rd.toNat).take n ++ dst.drop n
          let bio' := if bio.rd.toNat + n = bio.wr.toNat
                      then { bio with rd := 0#64, wr := 0#64 }
                      else { bio with rd := BitVec.ofNat 64 (bio.rd.toNat + n) }
          ∀ m', BioMemWf bio' buf → (BioMemState b bio' buf ⋆ Eq (dst'.At d) ⋆ R) m' →
            Q (BitVec.ofNat 32 n, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_bio_mem_bread_body (b, d, l, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_bio_mem_bread_body]
  by_cases hbad : b = 0#64 ∨ d = 0#64 ∨ l.slt 0#32
  · rw [ite_eq_left hbad] at hpre; rcases hbad with rfl | rfl | hneg
    · sym => fsteps
    · by_cases hb : b = 0#64 <;> ((try subst hb); sym => fsteps)
    · by_cases hb : b = 0#64
      · subst hb; sym => fsteps
      · by_cases hd : d = 0#64 <;> ((try subst hd); sym => fsteps)
  · rw [ite_eq_right hbad] at hpre
    have hb : b ≠ 0#64 := fun h => hbad (Or.inl h)
    have hd : d ≠ 0#64 := fun h => hbad (Or.inr (Or.inl h))
    have hnn : l.slt 0#32 = false := by
      cases h : l.slt 0#32; rfl; exact absurd h (fun hc => hbad (Or.inr (Or.inr hc)))
    by_cases hl0 : l = 0#32
    · subst hl0; rw [ite_eq_left rfl] at hpre; sym => fsteps
    · rw [ite_eq_right hl0] at hpre
      rcases hpre with ⟨bio, buf, dst, R, ⟨hbufNe, hcap, hrdLe, hwrLe, hbufLt⟩, hdstL, hlLt, hm,
        hrest⟩
      have hlPos : 0 < l.toNat := by
        have : l.toNat ≠ 0 := fun h => hl0 (BitVec.eq_of_toNat_eq h); omega
      have hsext := bv32_sext64_pos hlLt
      dsimp only [BioMemState] at hm; rw [bioMem_At_eq_cells] at hm
      by_cases hav0 : bio.wr.toNat - bio.rd.toNat = 0
      · rw [ite_eq_left hav0] at hrest
        have heq : bio.wr = bio.rd := BitVec.eq_of_toNat_eq (by omega)
        by_cases heof : bio.eof = 0#32
        · simp only [heof, ne_eq, not_true_eq_false, ↓reduceIte] at hrest; sym => fsteps
        · simp only [heof, ne_eq, not_false_eq_true, ↓reduceIte] at hrest; sym => fsteps
      · rw [ite_eq_right hav0] at hrest
        let avail := bio.wr.toNat - bio.rd.toNat; let n := min l.toNat avail
        have hsub : bio.wr - bio.rd = BitVec.ofNat 64 avail := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hrdLe), BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : avail < 2 ^ 64)]
        have hsubN : (bio.wr - bio.rd).toNat = avail := by
          rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : avail < 2 ^ 64)]
        have hsextN : (BitVec.signExtend 64 l).toNat = l.toNat := by
          rw [hsext, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : l.toNat < 2 ^ 64)]
        have hrdAdd : bio.rd + BitVec.ofNat 64 n = BitVec.ofNat 64 (bio.rd.toNat + n) := by
          rw [← bv64_add_ofNat (by omega : bio.rd.toNat + n < 2 ^ 64)]; simp
        have hrc : BitVec.setWidth 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
          apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]
        sym => fsteps <;> tactic =>
          try rw [show BitVec.signExtend 64 l = BitVec.ofNat 64 n by rw [hsext]; congr 1; omega]
          try rw [show bio.wr - bio.rd = BitVec.ofNat 64 n by rw [hsub]; congr 1; omega]
          apply wpRoInd_call_memcpy hCopy
          refine ⟨dst.take n, (buf.drop bio.rd.toNat).take n, _,
            (by dsimp only [Arg.val]; rw [List.length_take_of_le (by omega : n ≤ dst.length),
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]),
            (by dsimp only [Arg.val]; rw [List.length_take_of_le (by simp; omega),
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]),
            (by dsimp only [Arg.val]; omega),
            (by dsimp only [Arg.val]
                have h := sep_bwrite_prep bio.buf d buf dst bio.rd.toNat n _ m (by omega)
                  (by omega) hbufLt (by omega) (by fperm hm)
                rw [show BitVec.ofNat 64 bio.rd.toNat = bio.rd by simp] at h; fperm h),
            fun m1 hm1 => ?_⟩
          dsimp only [Arg.val] at hm1
          have hdm := sep_bytes_merge (p := d) (xs := (buf.drop bio.rd.toNat).take n)
            (ys := dst.drop n)
            (by rw [List.length_take_of_le (by simp; omega), List.length_drop]; omega)
            (by rw [List.length_take_of_le (by simp; omega)]; fperm hm1)
          have hbm1 := sep_bytes_merge (p := bio.buf) (xs := buf.take bio.rd.toNat)
            (ys := (buf.drop bio.rd.toNat).take n)
            (by rw [List.length_take_of_le (by omega),
              List.length_take_of_le (by simp; omega)]; omega)
            (by rw [List.length_take_of_le (by omega),
              show BitVec.ofNat 64 bio.rd.toNat = bio.rd by simp]; fperm hdm)
          have hbm2 := sep_bytes_merge (p := bio.buf)
            (xs := buf.take bio.rd.toNat ++ (buf.drop bio.rd.toNat).take n)
            (ys := buf.drop (bio.rd.toNat + n))
            (by rw [List.length_append, List.length_take_of_le (by omega),
              List.length_take_of_le (by simp; omega), List.length_drop]; omega)
            (by rw [show bio.buf + BitVec.ofNat 64
                  (buf.take bio.rd.toNat ++ (buf.drop bio.rd.toNat).take n).length =
                  bio.buf + bio.rd + BitVec.ofNat 64 n from by
                  rw [List.length_append, List.length_take_of_le (by omega),
                    List.length_take_of_le (by simp; omega),
                    ← bv64_add_ofNat (by omega : bio.rd.toNat + n < 2 ^ 64),
                    show BitVec.ofNat 64 bio.rd.toNat = bio.rd by simp, BitVec.add_assoc]]
                fperm hbm1)
          have hre : buf.take bio.rd.toNat ++ (buf.drop bio.rd.toNat).take n ++
              buf.drop (bio.rd.toNat + n) = buf := by
            rw [List.append_assoc,
              show buf.drop (bio.rd.toNat + n) = (buf.drop bio.rd.toNat).drop n
                from by rw [List.drop_drop, Nat.add_comm],
              List.take_append_drop, List.take_append_drop]
          rw [hre] at hbm2; clear hm1 hdm hbm1
          generalize hdst' : ((buf.drop bio.rd.toNat).take n ++ dst.drop n) = dst' at hbm2
          by_cases hdrain : bio.rd.toNat + n = bio.wr.toNat
          · have hrest' := hrest; dsimp only [avail, n] at hrest'
            rw [ite_eq_left hdrain] at hrest'
            have heqW : BitVec.ofNat 64 (bio.rd.toNat + n) = bio.wr := by rw [hdrain]; simp
            sym => fsteps; tactic =>
              rw [hrc]; refine hrest' _ ⟨hbufNe, hcap, Nat.le_refl _, Nat.zero_le _, hbufLt⟩ ?_
              dsimp only [BioMemState]; rw [bioMem_At_eq_cells, hdst']; fperm
          · have hrest' := hrest; dsimp only [avail, n] at hrest'
            rw [ite_eq_right hdrain] at hrest'
            have hneW : BitVec.ofNat 64 (bio.rd.toNat + n) ≠ bio.wr := fun h => hdrain (by
              have := congrArg BitVec.toNat h
              rw [BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : bio.rd.toNat + n < 2 ^ 64)] at this
              exact this)
            sym => fsteps <;> tactic =>
              rw [hrc]; refine hrest' _ ⟨hbufNe, hcap, (by
                dsimp only; rw [BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : bio.rd.toNat + n < 2 ^ 64)]; omega),
                hwrLe, hbufLt⟩ ?_
              dsimp only [BioMemState]; rw [bioMem_At_eq_cells, ← hrdAdd, hdst']; fperm
public theorem bssl_bio_mem_ctrl_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (b : BitVec 64) (cmd : BitVec 32) (larg parg : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (hpre : if b = 0#64 then Q (0#64, ()) m
      else ∃ (bio : BSSL_BIO_MEM) (R : Mem 64 → Prop), (Eq (bio.At b) ⋆ R) m ∧
        if cmd = 1#32 then
          ∀ m', (Eq (({ bio with rd := 0#64, wr := 0#64, eof := 0#32 }).At b) ⋆ R) m' →
            Q (1#64, ()) m'
        else if cmd = 2#32 then Q (if bio.wr = bio.rd ∧ bio.eof ≠ 0#32 then 1#64 else 0#64, ()) m
        else if cmd = 9#32 then
          ∀ m', (Eq (({ bio with eof := BitVec.setWidth 32 larg }).At b) ⋆ R) m' → Q (1#64, ()) m'
        else if cmd = 10#32 then Q (if bio.wr.ult bio.rd then 0#64 else bio.wr - bio.rd, ()) m
        else if cmd = 11#32 then Q (1#64, ()) m
        else Q (0#64, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_bio_mem_ctrl_body (b, cmd, larg, parg, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_bio_mem_ctrl_body]
  by_cases hb : b = 0#64
  · subst hb; rw [ite_eq_left rfl] at hpre; sym => fsteps
  · rw [ite_eq_right hb] at hpre; rcases hpre with ⟨bio, R, hm, hrest⟩
    rw [bioMem_At_eq_cells] at hm
    by_cases h1 : cmd = 1#32
    · subst h1; rw [ite_eq_left rfl] at hrest; sym => fsteps; tactic =>
        rename_i m' hm'; rw [bioMem_At_eq_cells]; fperm hm'
    · rw [ite_eq_right h1] at hrest
      by_cases h2 : cmd = 2#32
      · subst h2; rw [ite_eq_left rfl] at hrest
        by_cases hw : bio.wr = bio.rd
        · by_cases he : bio.eof = 0#32
          · simp only [hw, he, ne_eq, not_true_eq_false, and_false, ↓reduceIte] at hrest
            sym => fsteps
          · simp only [hw, he, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hrest
            sym => fsteps
        · simp only [hw, false_and, ↓reduceIte] at hrest; sym => fsteps
      · rw [ite_eq_right h2] at hrest
        by_cases h9 : cmd = 9#32
        · subst h9; rw [ite_eq_left rfl] at hrest; sym => fsteps; tactic =>
            rename_i m' hm'; rw [bioMem_At_eq_cells]; fperm hm'
        · rw [ite_eq_right h9] at hrest
          by_cases h10 : cmd = 10#32
          · subst h10; rw [ite_eq_left rfl] at hrest
            by_cases hlt : bio.wr.ult bio.rd
            · rw [ite_eq_left hlt] at hrest; sym => fsteps
            · rw [ite_eq_right hlt] at hrest; sym => fsteps
          · rw [ite_eq_right h10] at hrest
            by_cases h11 : cmd = 11#32
            · subst h11; rw [ite_eq_left rfl] at hrest; sym => fsteps
            · rw [ite_eq_right h11] at hrest; sym => fsteps
public theorem bssl_bio_mem_callback_ctrl_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (b : BitVec 64) (cmd : BitVec 32) (fp : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (hQ : Q (0#64, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_bio_mem_callback_ctrl_body (b, cmd, fp, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_bio_mem_callback_ctrl_body]; sym => fsteps_nogrp

/-! ## 4. TLS 1.3 `HKDF-Expand-Label` (`ssl/tls13_enc.cc:100-138`) -/

/-- `bssl_tls13_hkdf_expand_label` rejects null pointers, invalid `md->md_size ∉ {32, 48}`,
`out_len > 255 * hlen`, `label.len > 249`, `hash.len > 255`, or null non-empty buffers with `0`
(and succeeds immediately with `1` when `out_len = 0` on valid inputs). -/
public theorem bssl_tls13_hkdf_expand_label_reject_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (out outLen md secret label hash : BitVec 64) (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (hpre :
      if md = 0#64 ∨ secret = 0#64 ∨ label = 0#64 ∨ hash = 0#64 ∨ (out = 0#64 ∧ outLen ≠ 0#64) then
        Q (0#32, ()) m
      else ∃ (mdSize : BitVec 32),
        loadVal (roLoadMem ro.mem m) i32 (md + 4#64) = some mdSize ∧
        if mdSize ≠ 32#32 ∧ mdSize ≠ 48#32 then Q (0#32, ()) m
        else ∃ (secIn secLen lblIn lblLen hshIn hshLen : BitVec 64) (R : Mem 64 → Prop),
          (IvecMem secret secIn secLen ⋆ IvecMem label lblIn lblLen ⋆
            IvecMem hash hshIn hshLen ⋆ R) m ∧
          let hlen : Nat := if mdSize = 32#32 then 32 else 48
          if 255 * hlen < outLen.toNat ∨ 249 < lblLen.toNat ∨ 255 < hshLen.toNat ∨
             (lblLen ≠ 0#64 ∧ lblIn = 0#64) ∨ (hshLen ≠ 0#64 ∧ hshIn = 0#64) ∨
             (secLen ≠ 0#64 ∧ secIn = 0#64) then Q (0#32, ()) m
          else outLen = 0#64 ∧ Q (1#32, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_hkdf_expand_label_body
      (out, outLen, md, secret, label, hash, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_tls13_hkdf_expand_label_body]
  by_cases h0 :
      md = 0#64 ∨ secret = 0#64 ∨ label = 0#64 ∨ hash = 0#64 ∨ (out = 0#64 ∧ outLen ≠ 0#64)
  · rw [ite_eq_left h0] at hpre
    by_cases hmd : md = 0#64
    · subst hmd; sym => fsteps
    · by_cases hs : secret = 0#64
      · subst hs; sym => fsteps
      · by_cases hl : label = 0#64
        · subst hl; sym => fsteps
        · by_cases hh : hash = 0#64
          · subst hh; sym => fsteps
          · have ⟨ho, hol⟩ : out = 0#64 ∧ outLen ≠ 0#64 :=
              h0.elim (absurd · hmd) (·.elim (absurd · hs)
                (·.elim (absurd · hl) (·.elim (absurd · hh) id)))
            subst ho
            sym => fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; tactic =>
              exact wpRoInd_group1 (fun _ _ => False) (fun _ _ => by sym => fsteps)
                (fun _ _ _ hf => False.elim hf)
  · rw [ite_eq_right h0] at hpre
    have hmd : md ≠ 0#64 := fun h => h0 (Or.inl h)
    have hs : secret ≠ 0#64 := fun h => h0 (Or.inr (Or.inl h))
    have hl : label ≠ 0#64 := fun h => h0 (Or.inr (Or.inr (Or.inl h)))
    have hh : hash ≠ 0#64 := fun h => h0 (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have hout : out ≠ 0#64 ∨ outLen = 0#64 := by
      by_cases h : out = 0#64
      · exact Or.inr (Classical.byContradiction fun hne =>
          h0 (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, hne⟩)))))
      · exact Or.inl h
    rcases hpre with ⟨mdSize, hldMd, hrest⟩
    sym => fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; tactic =>
      refine wpRoInd_group1 (fun _ m' => m = m') (fun _ _ => ?_) (fun _ _ _ hm' => ?_)
      · by_cases ho : out = 0#64
        · rcases hout with hne | rfl
          · exact absurd ho hne
          · subst ho; sym => fsteps; tactic => rfl
        · sym => fsteps; tactic => rfl
      · cases hm'; by_cases hbadMd : mdSize ≠ 32#32 ∧ mdSize ≠ 48#32
        · rw [ite_eq_left hbadMd] at hrest; rcases hbadMd with ⟨hn32, hn48⟩
          refine wpRoInd_group1 (fun _ _ => False) (fun _ _ => ?_) (fun _ _ _ hf => False.elim hf)
          sym => fstep; tactic =>
            refine ⟨mdSize, hldMd, ?_⟩; sym => fstep; fstep; fstep; tactic =>
              exact ⟨mdSize, hldMd, by sym => fsteps⟩
        · rw [ite_eq_right hbadMd] at hrest
          rcases hrest with ⟨secIn, secLen, lblIn, lblLen, hshIn, hshLen, R, hm, hrest2⟩
          have hmd3248 : mdSize = 32#32 ∨ mdSize = 48#32 := by
            by_cases h : mdSize = 32#32
            · exact Or.inl h
            · exact Or.inr (Classical.byContradiction fun h48 => hbadMd ⟨h, h48⟩)
          dsimp only [IvecMem] at hm; let hlen : Nat := if mdSize = 32#32 then 32 else 48
          refine wpRoInd_group1 (fun xs m' => xs = (BitVec.ofNat 64 hlen, ()) ∧ m = m')
            (fun _ _ => ?_) (fun _ _ _ hxs => ?_)
          · rcases hmd3248 with rfl | rfl
            · sym => fstep; tactic =>
                exact ⟨32#32, hldMd, by sym => fsteps; tactic => exact ⟨rfl, rfl⟩⟩
            · sym => fstep; tactic =>
                refine ⟨48#32, hldMd, ?_⟩; sym => fstep; fstep; fstep; tactic =>
                  exact ⟨48#32, hldMd, by sym => fsteps; tactic => exact ⟨rfl, rfl⟩⟩
          · rcases hxs with ⟨rfl, rfl⟩
            have hhlen : hlen = 32 ∨ hlen = 48 := by rcases hmd3248 with rfl | rfl <;> simp [hlen]
            have h255 : (255#64 * BitVec.ofNat 64 hlen).toNat = 255 * hlen := by
              rcases hhlen with hh | hh <;> simp [hh]
            by_cases hlenBad : 255 * hlen < outLen.toNat ∨ 249 < lblLen.toNat ∨ 255 < hshLen.toNat
            · rw [ite_eq_left (hlenBad.elim Or.inl fun h =>
                h.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inl))] at hrest2
              rcases hlenBad with h1 | h2 | h3
              · sym => fsteps
              · by_cases h1 : 255 * hlen < outLen.toNat <;> (sym => fsteps)
              · by_cases h1 : 255 * hlen < outLen.toNat
                · sym => fsteps
                · by_cases h2 : 249 < lblLen.toNat <;> (sym => fsteps)
            · have h1 : ¬ (255 * hlen < outLen.toNat) := fun h => hlenBad (Or.inl h)
              have h2 : ¬ (249 < lblLen.toNat) := fun h => hlenBad (Or.inr (Or.inl h))
              have h3 : ¬ (255 < hshLen.toNat) := fun h => hlenBad (Or.inr (Or.inr h))
              sym =>
                fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
                tactic =>
                  by_cases hlbl : lblLen ≠ 0#64 ∧ lblIn = 0#64
                  · rw [ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inl hlbl))))] at hrest2
                    exact wpRoInd_group1 (fun _ _ => False) (fun _ _ => by sym => fsteps)
                      (fun _ _ _ hf => False.elim hf)
                  · refine wpRoInd_group1 (fun _ m' => m = m') (fun _ _ => ?_) (fun _ _ _ h => ?_)
                    · by_cases h0 : lblLen = 0#64
                      · sym => fsteps; tactic => rfl
                      · have : lblIn ≠ 0#64 := fun h => hlbl ⟨h0, h⟩; sym => fsteps; tactic => rfl
                    · cases h; by_cases hhsh : hshLen ≠ 0#64 ∧ hshIn = 0#64
                      · rw [ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hhsh)))))] at hrest2
                        exact wpRoInd_group1 (fun _ _ => False) (fun _ _ => by sym => fsteps)
                          (fun _ _ _ hf => False.elim hf)
                      · refine wpRoInd_group1 (fun _ m' => m = m')
                          (fun _ _ => ?_) (fun _ _ _ h => ?_)
                        · by_cases h0 : hshLen = 0#64
                          · sym => fsteps; tactic => rfl
                          · have : hshIn ≠ 0#64 := fun h => hhsh ⟨h0, h⟩
                            sym => fsteps; tactic => rfl
                        · cases h; by_cases hsec : secLen ≠ 0#64 ∧ secIn = 0#64
                          · rw [ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hsec)))))]
                              at hrest2
                            exact wpRoInd_group1 (fun _ _ => False) (fun _ _ => by sym => fsteps)
                              (fun _ _ _ hf => False.elim hf)
                          · have hnb : ¬ (255 * hlen < outLen.toNat ∨ 249 < lblLen.toNat ∨
                                255 < hshLen.toNat ∨ (lblLen ≠ 0#64 ∧ lblIn = 0#64) ∨
                                (hshLen ≠ 0#64 ∧ hshIn = 0#64) ∨
                                (secLen ≠ 0#64 ∧ secIn = 0#64)) :=
                              fun h => h.elim h1 (·.elim h2 (·.elim h3
                                (·.elim hlbl (·.elim hhsh hsec))))
                            rw [ite_eq_right hnb] at hrest2; rcases hrest2 with ⟨rfl, hQ1⟩
                            refine wpRoInd_group1 (fun _ m' => m = m') (fun _ _ => ?_)
                              (fun _ _ _ h => by cases h; sym => fsteps)
                            by_cases h0 : secLen = 0#64
                            · sym => fsteps; tactic => rfl
                            · have : secIn ≠ 0#64 := fun h => hsec ⟨h0, h⟩
                              sym => fsteps; tactic => rfl

/-! ## 5. `SSL_TRANSCRIPT` (`ssl/ssl_transcript.cc`, Refining `Spec.BufferedTranscript`) -/

private theorem int_toBytes_zero : ∀ n : Nat, Int.toBytes n 0 = List.replicate n 0
  | 0 => rfl
  | n + 1 => by simp [Int.toBytes, List.replicate_succ, int_toBytes_zero n]
private theorem transcript_drop40_eq_of_hash_eq {a b : SSL_TRANSCRIPT} (h : a.hash = b.hash) :
    a.toBytes.drop 40 = b.toBytes.drop 40 := by
  have ha : (a.toBytes.drop 40).take 208 = a.toBytes.drop 40 :=
    List.take_of_length_le (by simp [List.length_drop, SSL_TRANSCRIPT.toBytes_length])
  have hb : (b.toBytes.drop 40).take 208 = b.toBytes.drop 40 :=
    List.take_of_length_le (by simp [List.length_drop, SSL_TRANSCRIPT.toBytes_length])
  rw [← ha, ← hb, SSL_TRANSCRIPT.slice_hash, SSL_TRANSCRIPT.slice_hash, h]
private theorem list_split7_248 (xs : List UInt8) (_h : xs.length = 248) :
    xs = xs.take 8 ++ (xs.drop 8).take 4 ++ (xs.drop 12).take 4 ++ (xs.drop 16).take 8 ++
      (xs.drop 24).take 8 ++ (xs.drop 32).take 8 ++ xs.drop 40 := by
  have step (k n : Nat) (ys : List UInt8) : ys.drop k = (ys.drop k).take n ++ ys.drop (k + n) := by
    simpa [List.drop_drop, Nat.add_comm] using (List.take_append_drop n (ys.drop k)).symm
  have h0 := (List.take_append_drop 8 xs).symm
  rw [step 8 4, step 12 4, step 16 8, step 24 8, step 32 8] at h0
  simpa [List.append_assoc] using h0
private theorem transcript_At_eq_cells (tr : SSL_TRANSCRIPT) (p : BitVec 64) :
    Eq (tr.At p) = (cell64 p tr.md ⋆ cell (t := i32) (p + 8#64) tr.active_hash_type ⋆
      cell (t := i32) (p + 12#64) tr.error ⋆ cell64 (p + 16#64) tr.buffer_len ⋆
      cell64 (p + 24#64) tr.buffer_cap ⋆ cell64 (p + 32#64) tr.buffer ⋆
      Eq ((tr.toBytes.drop 40).At (p + 40#64))) := by
  have hlen := SSL_TRANSCRIPT.toBytes_length tr
  have hsp := list_split7_248 tr.toBytes hlen
  rw [SSL_TRANSCRIPT.slice_md, SSL_TRANSCRIPT.slice_active_hash_type, SSL_TRANSCRIPT.slice_error,
    SSL_TRANSCRIPT.slice_buffer_len, SSL_TRANSCRIPT.slice_buffer_cap,
    SSL_TRANSCRIPT.slice_buffer] at hsp
  have h8 : ∀ v : BitVec 64, (Int.toBytes 8 v.toInt).length = 8 := fun _ => Int.toBytes_length 8 _
  have h4 : ∀ v : BitVec 32, (Int.toBytes 4 v.toInt).length = 4 := fun _ => Int.toBytes_length 4 _
  have hd : (tr.toBytes.drop 40).length = 208 := by simp [List.length_drop, hlen]
  change Eq (tr.toBytes.At p) = _; conv => lhs; rw [hsp]
  rw [Mem.At_append_sep _ _ p (by simp [h8, h4, hd]), Mem.At_append_sep _ _ p (by simp [h8, h4]),
    Mem.At_append_sep _ _ p (by simp [h8, h4]), Mem.At_append_sep _ _ p (by simp [h8, h4]),
    Mem.At_append_sep _ _ p (by simp [h8, h4]), Mem.At_append_sep _ _ p (by simp [h8, h4])]
  simp only [List.length_append, h8, h4, ← cell64_to_bytes_eq, ← cell_i32_to_bytes_eq]
/-- `bssl_transcript_init(tr, buf, cap)` initializes `SSL_TRANSCRIPT` (`248` B) and zeroes
`hash.raw` (`208` B), refining `Spec.BufferedTranscript.init cap.toNat`. -/
public theorem bssl_transcript_init_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroSpec)
    (trPtr bufPtr cap : BitVec 64) (old : SSL_TRANSCRIPT) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (old.At trPtr) ⋆ R) m) (Q : Post [i32]) (X : XPost)
    (hQ : ∀ m',
      let trNew := SSL_TRANSCRIPT.mk 0#64 0#32 0#32 0#64 cap bufPtr (bssl_hash_ctx_u.mk 0#1664)
      let bt := BufferedTranscript.init cap.toNat
      bt.md? = none ∧ bt.err = false ∧ bt.buffer = [] ∧ bt.hashedMsgs = [] →
      (Eq (trNew.At trPtr) ⋆ R) m' → Q (1#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_transcript_init_body (trPtr, bufPtr, cap, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_transcript_init_body]
  rw [transcript_At_eq_cells] at hm
  sym => fsteps_nogrp; tactic =>
    rename_i m1 hm1
    refine wpRoInd_call_m hZero ⟨old.toBytes.drop 40, _,
      (by dsimp only [Arg.val]; simp [List.length_drop, SSL_TRANSCRIPT.toBytes_length]),
      by decide,
      (by dsimp only [Arg.val]
          rw [show trPtr + 40 + BitVec.signExtend 64 0 = trPtr + 40#64 from by simp]
          fperm hm1),
      fun m2 hm2 => ?_⟩
    dsimp only [Arg.val] at hm2
    rw [show (208 : BitVec 64).toNat = 208 from rfl,
      show trPtr + 40 + BitVec.signExtend 64 0 = trPtr + 40#64 from by simp] at hm2
    sym =>
      fsteps_nogrp
      · tactic => exact ⟨rfl, rfl, rfl, rfl⟩
      · tactic =>
          let trNew := SSL_TRANSCRIPT.mk 0#64 0#32 0#32 0#64 cap bufPtr (bssl_hash_ctx_u.mk 0#1664)
          have hz : (bssl_hash_ctx_u.mk 0#1664).toBytes = List.replicate 208 0 := by
            change Int.toBytes 208 (0#1664).toInt = List.replicate 208 0
            rw [BitVec.toInt_zero, int_toBytes_zero]
          have hdrop : trNew.toBytes.drop 40 = List.replicate 208 0 := by
            have htk : (trNew.toBytes.drop 40).take 208 = trNew.toBytes.drop 40 :=
              List.take_of_length_le (by simp [List.length_drop, SSL_TRANSCRIPT.toBytes_length])
            rw [← htk, SSL_TRANSCRIPT.slice_hash, hz]
          rw [transcript_At_eq_cells, hdrop]; fperm hm2
/-- `bssl_transcript_update(tr, data, len)` handles sticky error, rolling `.callInd tr->md->update`
dispatch, overflow (`error := 1`), and buffered append, refining `BufferedTranscript.update`. -/
public theorem bssl_transcript_update_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hCopy : Γ.Has "bssl_memcpy_u8" bsslMemcpySpec)
    (trPtr dataPtr len : BitVec 64) (tr : SSL_TRANSCRIPT) (R : Mem 64 → Prop) (m : Mem 64)
    (Q : Post [i32]) (X : XPost)
    (hpre :
      if tr.error ≠ 0#32 then (Eq (tr.At trPtr) ⋆ R) m ∧ Q (0#32, ()) m
      else if tr.md ≠ 0#64 then
        ∃ (updPtr : BitVec 64) (P : Post []),
          (Eq (tr.At trPtr) ⋆ R) m ∧
          loadVal (roLoadMem ro.mem m) i64 (tr.md + 24#64) = some updPtr ∧
          Ψ updPtr [i64, i64, i64] [] (trPtr + 40#64, dataPtr, len, ()) m P (fun _ _ _ _ => False) ∧
          ∀ m', P () m' → Q (1#32, ()) m'
      else ∃ (buf dataBs : List UInt8),
        TranscriptMemWf tr buf ∧ dataBs.length = len.toNat ∧ len.toNat < 2 ^ 64 ∧
        (TranscriptMem trPtr tr buf ⋆ Eq (dataBs.At dataPtr) ⋆ R) m ∧
        if buf.length - tr.buffer_len.toNat < len.toNat then
          ∀ m', (TranscriptMem trPtr { tr with error := 1#32 } buf ⋆
            Eq (dataBs.At dataPtr) ⋆ R) m' → Q (0#32, ()) m'
        else
          let bl := tr.buffer_len.toNat
          let buf' := buf.take bl ++ dataBs ++ buf.drop (bl + len.toNat)
          let tr' := { tr with buffer_len := BitVec.ofNat 64 (bl + len.toNat) }
          ∀ m', TranscriptMemWf tr' buf' →
            (TranscriptMem trPtr tr' buf' ⋆ Eq (dataBs.At dataPtr) ⋆ R) m' → Q (1#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_transcript_update_body (trPtr, dataPtr, len, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_transcript_update_body]
  by_cases herr : tr.error ≠ 0#32
  · rw [ite_eq_left herr] at hpre; rcases hpre with ⟨hm, hQ⟩
    rw [transcript_At_eq_cells] at hm; sym => fsteps
  · rw [ite_eq_right herr] at hpre
    have he0 : tr.error = 0#32 := Classical.byContradiction herr
    by_cases hmd : tr.md ≠ 0#64
    · rw [ite_eq_left hmd] at hpre; rcases hpre with ⟨updPtr, P, hm, hldU, hcall, hQ⟩
      rw [transcript_At_eq_cells] at hm
      sym => fsteps; tactic =>
        refine ⟨updPtr, hldU, wpRoInd_callInd_m hcall fun () m1 hm1 => by sym => fsteps⟩
    · rw [ite_eq_right hmd] at hpre
      have hmd0 : tr.md = 0#64 := Classical.byContradiction hmd
      rcases hpre with ⟨buf, dataBs, ⟨hcap, hblLe, hbufLt⟩, hdl, hlenLt, hm, hrest⟩
      dsimp only [TranscriptMem] at hm; rw [transcript_At_eq_cells, hcap] at hm
      have hsub : BitVec.ofNat 64 buf.length - tr.buffer_len =
          BitVec.ofNat 64 (buf.length - tr.buffer_len.toNat) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (by
          rw [BitVec.le_def]; simp [Nat.mod_eq_of_lt hbufLt]; exact hblLe)]
        simp [Nat.mod_eq_of_lt hbufLt,
          Nat.mod_eq_of_lt (by omega : buf.length - tr.buffer_len.toNat < 2 ^ 64)]
      by_cases hovf : buf.length - tr.buffer_len.toNat < len.toNat
      · rw [ite_eq_left hovf] at hrest
        sym => fsteps; tactic =>
          rename_i m1 hm1
          have hd := transcript_drop40_eq_of_hash_eq (a := { tr with error := 1#32 }) (b := tr) rfl
          dsimp only [TranscriptMem]; rw [transcript_At_eq_cells, hd, hcap]; fperm hm1
      · rw [ite_eq_right hovf] at hrest
        let bl := tr.buffer_len.toNat
        sym => fsteps; tactic =>
          apply wpRoInd_call_memcpy hCopy
          refine ⟨(buf.drop bl).take len.toNat, dataBs, _,
            (by dsimp only [Arg.val]; rw [List.length_take_of_le (by simp [bl]; omega)]), hdl,
            hlenLt,
            (by dsimp only [Arg.val]
                have h := sep_slice_focus tr.buffer buf buf.length bl len.toNat _ m rfl (by omega)
                  hbufLt (by fperm hm)
                rw [show BitVec.ofNat 64 bl = tr.buffer_len by simp [bl]] at h; fperm h),
            fun m1 hm1 => ?_⟩
          dsimp only [Arg.val] at hm1
          have hbm1 := sep_bytes_merge (p := tr.buffer) (xs := buf.take bl) (ys := dataBs)
            (by rw [List.length_take_of_le hblLe, hdl]; omega)
            (by rw [List.length_take_of_le hblLe,
              show BitVec.ofNat 64 bl = tr.buffer_len by simp [bl]]; fperm hm1)
          have hbm2 := sep_bytes_merge (p := tr.buffer) (xs := buf.take bl ++ dataBs)
            (ys := buf.drop (bl + len.toNat))
            (by rw [List.length_append, List.length_take_of_le hblLe, hdl, List.length_drop]; omega)
            (by rw [show tr.buffer + BitVec.ofNat 64 (buf.take bl ++ dataBs).length =
                  tr.buffer + tr.buffer_len + BitVec.ofNat 64 len.toNat from by
                  rw [List.length_append, List.length_take_of_le hblLe, hdl,
                    ← bv64_add_ofNat (by omega : bl + len.toNat < 2 ^ 64),
                    show BitVec.ofNat 64 bl = tr.buffer_len by simp [bl], BitVec.add_assoc]]
                fperm hbm1)
          have hlen' : (buf.take bl ++ dataBs ++ buf.drop (bl + len.toNat)).length =
              buf.length := by simp [hdl]; omega
          clear hm1 hbm1
          have hadd : tr.buffer_len + len = BitVec.ofNat 64 (bl + len.toNat) := by
            rw [← bv64_add_ofNat (by omega : bl + len.toNat < 2 ^ 64)]; simp [bl]
          sym =>
            fsteps
            · tactic =>
                exact ⟨by rw [hlen']; exact hcap, by
                  rw [hlen', BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega : bl + len.toNat < 2 ^ 64)]
                  omega, by rw [hlen']; exact hbufLt⟩
            · tactic =>
                rename_i pk hpk _ hm2
                have hd := transcript_drop40_eq_of_hash_eq
                  (a := { tr with buffer_len := BitVec.ofNat 64 (bl + len.toNat) }) (b := tr) rfl
                dsimp only [TranscriptMem]; rw [transcript_At_eq_cells, hd, hcap]
                rw [hpk, hadd] at hm2; fperm hm2
/-- `bssl_transcript_get_hash(tr, out, out_len)` copies `tr->hash.raw` (`208` B) to a stack
temporary, calls `.callInd tr->md->final_md`, scrubs the temporary, and writes `*out_len`,
preserving the rolling transcript `tr` untouched. -/
public theorem bssl_transcript_get_hash_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hCopy : Γ.Has "bssl_memcpy_u8" bsslMemcpySpec)
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroSpec)
    (trPtr outPtr outLenPtr : BitVec 64) (tr : SSL_TRANSCRIPT) (R : Mem 64 → Prop) (m : Mem 64)
    (Q : Post [i32]) (X : XPost)
    (hpre :
      if tr.error ≠ 0#32 ∨ tr.md = 0#64 then (Eq (tr.At trPtr) ⋆ R) m ∧ Q (0#32, ()) m
      else ∃ (finPtr : BitVec 64) (mdSize : BitVec 32) (oldOutLen : BitVec 64) (R1 : Mem 64 → Prop),
        (Eq (tr.At trPtr) ⋆ cell64 outLenPtr oldOutLen ⋆ R1) m ∧
        (∀ m_tmp tmpPtr,
          (Eq ((tr.toBytes.drop 40).At tmpPtr) ⋆ Eq (tr.At trPtr) ⋆
            cell64 outLenPtr oldOutLen ⋆ R1) m_tmp →
          loadVal (roLoadMem ro.mem m_tmp) i64 (tr.md + 32#64) = some finPtr ∧
          ∃ (P : Post []),
            Ψ finPtr [i64, i64] [] (outPtr, tmpPtr, ()) m_tmp P (fun _ _ _ _ => False) ∧
            ∀ m_fin, P () m_fin →
              ∃ (tmpAfter : List UInt8) (R2 : Mem 64 → Prop),
                tmpAfter.length = 208 ∧
                (Eq (tmpAfter.At tmpPtr) ⋆ Eq (tr.At trPtr) ⋆
                  cell64 outLenPtr oldOutLen ⋆ R2) m_fin ∧
                ∀ m_z, (Eq ((List.replicate 208 0).At tmpPtr) ⋆ Eq (tr.At trPtr) ⋆
                    cell64 outLenPtr oldOutLen ⋆ R2) m_z →
                  loadVal (roLoadMem ro.mem m_z) i32 (tr.md + 4#64) = some mdSize ∧
                  ∀ m_end, (Eq (tr.At trPtr) ⋆
                      cell64 outLenPtr (BitVec.setWidth 64 mdSize) ⋆ R2) m_end →
                    Q (1#32, ()) m_end)) :
    Func.wpRoInd ro Γ Ψ bssl_transcript_get_hash_body (trPtr, outPtr, outLenPtr, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_transcript_get_hash_body]
  by_cases hbad : tr.error ≠ 0#32 ∨ tr.md = 0#64
  · rw [ite_eq_left hbad] at hpre; rcases hpre with ⟨hm, hQ⟩
    rw [transcript_At_eq_cells] at hm; rcases hbad with herr | hmd0
    · sym => fsteps
    · by_cases herr : tr.error = 0#32 <;> (sym => fsteps)
  · rw [ite_eq_right hbad] at hpre
    have he0 : tr.error = 0#32 := Classical.byContradiction fun h => hbad (Or.inl h)
    have hmdNe : tr.md ≠ 0#64 := fun h => hbad (Or.inr h)
    rcases hpre with ⟨finPtr, mdSize, oldOutLen, R1, hm, hstep⟩
    rw [transcript_At_eq_cells] at hm
    sym => fsteps; tactic =>
      rename_i m1 pk _ _ hm1; have htmpL : pk.length = 208 := by omega
      have hm1' := sep_eq_m_elim hm hm1; clear hm1
      apply wpRoInd_call_memcpy hCopy
      refine ⟨pk, tr.toBytes.drop 40, _,
        (by dsimp only [Arg.val]; rw [htmpL]; rfl),
        (by dsimp only [Arg.val]; simp [List.length_drop, SSL_TRANSCRIPT.toBytes_length]),
        by decide,
        (by dsimp only [Arg.val]
            (try rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 from rfl])
            (try simp only [BitVec.add_zero]); fperm hm1'), fun m2 hm2 => ?_⟩
      dsimp only [Arg.val] at hm2
      (try rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 from rfl] at hm2)
      (try simp only [BitVec.add_zero] at hm2)
      obtain ⟨hldFin, P, hcall, hP⟩ := hstep m2 _ (by rw [transcript_At_eq_cells]; fperm hm2)
      sym => fsteps; tactic =>
        refine ⟨finPtr, hldFin, wpRoInd_callInd_m (Q' := P)
          (by dsimp only [vals, Arg.val]
              (try rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 from rfl])
              (try simp only [BitVec.add_zero]); exact hcall) fun () m3 hm3 => ?_⟩
        obtain ⟨tmpAfter, R2, htaL, hm3', hZ⟩ := hP m3 hm3
        apply wpRoInd_call_memzero hZero
        refine ⟨tmpAfter, _, (by dsimp only [Arg.val]; rw [htaL]; rfl), by decide,
          (by dsimp only [Arg.val]
              (try rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 from rfl])
              (try simp only [BitVec.add_zero]); fperm hm3'), fun m4 hm4 => ?_⟩
        dsimp only [Arg.val] at hm4
        (try rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 from rfl] at hm4)
        (try simp only [BitVec.add_zero] at hm4)
        rw [show (208 : BitVec 64).toNat = 208 from rfl] at hm4
        obtain ⟨hldSz, hQend⟩ := hZ m4 (by fperm hm4); rw [transcript_At_eq_cells] at hm4
        sym => fsteps; tactic =>
          refine ⟨mdSize, hldSz, ?_⟩; sym => fsteps; tactic =>
            rename_i m5 hm5
            have hr5 := eq_At_to_region_sep (bs := List.replicate 208 0) (n := 208)
              (List.length_replicate ..) (by fperm hm5)
            obtain ⟨m6, hm6s, hm6p⟩ := sep_region_reclaim_l hr5
            exact ⟨m6, hm6s, by
              sym => fsteps; tactic => rw [transcript_At_eq_cells]; fperm hm6p⟩

/-! ## 6. Concrete Non-Vacuous Witnesses (Non-Empty Heaps & Inputs) -/

/-- Non-vacuous witness: `bssl_evp_sha256_wp` and `bssl_aead_tag_len_wp` fire on a concrete
`RoConformsAt bssl_lc_evp_module` state. -/
public theorem bssl_evp_ro_getters_nonvacuous (ro : RoState)
    (hconf : RoConformsAt bssl_lc_evp_module ro) (Γ : Env) (Ψ : CodeSpecEnv) :
    (∃ p, ro.addr "k_evp_sha256__ro_bytes" = some p ∧
      Func.wpRoInd ro Γ Ψ bssl_evp_sha256_body () ∅ (fun (r, ()) m' => r = p ∧ m' = ∅)
        (fun _ _ _ _ => False)) ∧
    (∃ (p : BitVec 64) (bs : List UInt8) (R : Mem 64 → Prop),
      ro.addr "k_aead_aes_128_gcm__ro_bytes" = some p ∧
      (Eq (bs.At p) ⋆ R) ro.mem ∧ bs.length = 72 ∧ (bs.drop 1).take 3 = [12, 16, 16]) := by
  obtain ⟨p, ha⟩ := roConformsAt_roAddr_byName (nm := "k_evp_sha256__ro_bytes") hconf (by decide)
  exact ⟨⟨p, ha, bssl_evp_sha256_wp ro Γ Ψ hconf ∅ _ _ fun q hq =>
    ⟨Option.some.inj (hq.symm.trans ha), rfl⟩⟩,
    bssl_aead_tag_len_wp ro hconf "k_aead_aes_128_gcm__ro_bytes" (by simp)⟩
/-- Non-vacuous witness: `bssl_bio_mem_init_wp` initializes a concrete `16`-byte buffer and
`bssl_bio_mem_ctrl_wp` (`PENDING`) reports `0` pending bytes on that exact heap. -/
public theorem bssl_bio_mem_init_ctrl_nonvacuous (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    let bioPtr : BitVec 64 := 0x1000#64
    let bufPtr : BitVec 64 := 0x2000#64
    let oldBio := BSSL_BIO_MEM.mk 0#64 0#64 0#64 0#64 0#32 0#32
    let buf : List UInt8 := List.replicate 16 0
    let m0 : Mem 64 := (oldBio.At bioPtr).union (buf.At bufPtr)
    (oldBio.At bioPtr).inter (buf.At bufPtr) = ∅ →
    Func.wpRoInd ro Γ Ψ bssl_bio_mem_init_body (bioPtr, bufPtr, 16#64, ()) m0
      (fun (rc, ()) m1 => rc = 1#32 ∧
        Func.wpRoInd ro Γ Ψ bssl_bio_mem_ctrl_body (bioPtr, 10#32, 0#64, 0#64, ()) m1
          (fun (pend, ()) _ => pend = 0#64) (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) := by
  intro bioPtr bufPtr oldBio buf m0 hdisj
  have hm0 : (Eq (oldBio.At bioPtr) ⋆ Eq (buf.At bufPtr) ⋆ emp) m0 := by
    have h1 : (Eq (oldBio.At bioPtr) ⋆ Eq (buf.At bufPtr)) m0 :=
      sep_iff.mpr ⟨oldBio.At bioPtr, buf.At bufPtr, rfl, hdisj, rfl, rfl⟩
    fperm h1
  refine bssl_bio_mem_init_wp ro Γ Ψ bioPtr bufPtr 16#64 m0 _ _ ?_
  rw [ite_eq_right (by decide)]
  refine ⟨oldBio, buf, emp, rfl, by decide, hm0, fun m1 hwf hm1 => ⟨rfl, ?_⟩⟩
  refine bssl_bio_mem_ctrl_wp ro Γ Ψ bioPtr 10#32 0#64 0#64 m1 _ _ ?_
  rw [ite_eq_right (by decide)]
  dsimp only [BioMemState] at hm1
  refine ⟨BSSL_BIO_MEM.mk bufPtr 16#64 0#64 0#64 1#32 0#32, _, by fperm hm1, ?_⟩
  dsimp only
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
  decide
/-- Non-vacuous witness: `bssl_tls13_hkdf_expand_label_reject_wp` rejects null `md` with `0#32`. -/
public theorem bssl_hkdf_expand_label_reject_nonvacuous (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_hkdf_expand_label_body
      (0x1000#64, 32#64, 0#64, 0x2000#64, 0x3000#64, 0x4000#64, ()) ∅
      (fun (rc, ()) m' => rc = 0#32 ∧ m' = ∅) (fun _ _ _ _ => False) :=
  bssl_tls13_hkdf_expand_label_reject_wp ro Γ Ψ 0x1000#64 32#64 0#64 0x2000#64 0x3000#64
    0x4000#64 ∅ _ _ (by rw [ite_eq_left (Or.inl rfl)]; exact ⟨rfl, rfl⟩)
/-- Non-vacuous witness: `bssl_transcript_init_wp` initializes a concrete `SSL_TRANSCRIPT`
refining `BufferedTranscript.init 64` and leaves `error = 0` (`md = 0`). -/
public theorem bssl_transcript_init_nonvacuous (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroSpec) :
    let trPtr : BitVec 64 := 0x4000#64
    let bufPtr : BitVec 64 := 0x5000#64
    let oldTr := SSL_TRANSCRIPT.mk 0#64 0#32 1#32 0#64 0#64 0#64 (bssl_hash_ctx_u.mk 0#1664)
    Func.wpRoInd ro Γ Ψ bssl_transcript_init_body (trPtr, bufPtr, 64#64, ()) (oldTr.At trPtr)
      (fun (rc, ()) m1 => rc = 1#32 ∧
        (Eq ((SSL_TRANSCRIPT.mk 0#64 0#32 0#32 0#64 64#64 bufPtr
          (bssl_hash_ctx_u.mk 0#1664)).At trPtr) ⋆ emp) m1) (fun _ _ _ _ => False) :=
  bssl_transcript_init_wp ro Γ Ψ hZero 0x4000#64 0x5000#64 64#64
    (SSL_TRANSCRIPT.mk 0#64 0#32 1#32 0#64 0#64 0#64 (bssl_hash_ctx_u.mk 0#1664)) emp _
    (by rw [Std.ExtHashMap.sep_emp]) _ _
    fun _ _ hm1 => ⟨rfl, hm1⟩

#assert_std3 bssl_evp_sha256_wp
#assert_std3 bssl_evp_sha384_wp
#assert_std3 bssl_evp_aead_aes_128_gcm_wp
#assert_std3 bssl_evp_aead_aes_256_gcm_wp
#assert_std3 bssl_evp_aead_chacha20_poly1305_wp
#assert_std3 bssl_bio_s_mem_wp
#assert_std3 bssl_aead_tag_len_wp
#assert_std3 bssl_md_sha256_init_wp
#assert_std3 bssl_md_sha256_final_wp
#assert_std3 bssl_md_sha384_init_wp
#assert_std3 bssl_md_sha384_update_wp
#assert_std3 bssl_md_sha384_final_wp
#assert_std3 bssl_aead_cleanup_wp
#assert_std3 aead_key_init_wp
#assert_std3 bssl_aead_aes128_init_wp
#assert_std3 bssl_aead_aes256_init_wp
#assert_std3 bssl_aead_chacha_init_wp
#assert_std3 fill_cfg_words_wp
#assert_std3 bssl_aead_aes128_sealv_wp
#assert_std3 bssl_aead_aes128_openv_wp
#assert_std3 bssl_aead_aes256_sealv_wp
#assert_std3 bssl_aead_aes256_openv_wp
#assert_std3 bssl_aead_chacha_sealv_wp
#assert_std3 bssl_aead_chacha_openv_wp
#assert_std3 bssl_bio_mem_create_wp
#assert_std3 bssl_bio_mem_destroy_wp
#assert_std3 bssl_bio_mem_init_wp
#assert_std3 bssl_bio_mem_bwrite_wp
#assert_std3 bssl_bio_mem_bwrite_ex_wp
#assert_std3 bssl_bio_mem_bread_wp
#assert_std3 bssl_bio_mem_ctrl_wp
#assert_std3 bssl_bio_mem_callback_ctrl_wp
#assert_std3 bssl_tls13_hkdf_expand_label_reject_wp
#assert_std3 bssl_transcript_init_wp
#assert_std3 bssl_transcript_update_wp
#assert_std3 bssl_transcript_get_hash_wp
#assert_std3 bssl_evp_ro_getters_nonvacuous
#assert_std3 bssl_bio_mem_init_ctrl_nonvacuous
#assert_std3 bssl_hkdf_expand_label_reject_nonvacuous
#assert_std3 bssl_transcript_init_nonvacuous

end

end LeanQbe.T.Examples.BoringSsl.Proofs.LibCryptoEvp
