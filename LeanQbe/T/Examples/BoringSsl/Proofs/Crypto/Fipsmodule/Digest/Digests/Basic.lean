/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Digest.Digests
public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Digest.Digests
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared FrameCalc V2.9 Helpers for `EVP_MD` Digests
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Digest.Digests

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Digest.Digests
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

public theorem wpRoInd_call_m {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as bs rs : List Ty} {hint : InlineHint} {f : Sym} {S : Spec as bs} (hS : Γ.Has f S)
    {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64} {Q : Post rs}
    {X : XPost} (hpre : S (vals args) m (fun r m' => wpRoInd ro Γ Ψ Q X (k r) m') X) :
    wpRoInd ro Γ Ψ Q X (.call f (hint := hint) args k) m :=
  ⟨_, _, hS _ _ _ _ hpre, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩

public theorem wpRoInd_group1 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs ts : List Ty}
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

public theorem wpRoInd_while_record_mem {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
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

public theorem wpRoInd_zero_init_loop {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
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

public theorem bytes_eq_eq_At (p : BitVec 64) (bs : List UInt8) :
    bytes p bs = Eq (bs.At p) := ChaChaPoly.bytes_eq_eq_At p bs

public theorem sep_eq_m_elim {P : Mem 64 → Prop} {p : BitVec 64} {bs : List UInt8}
    {m ma : Mem 64} (hm : P m) (hall : (Eq m ⋆ bytes p bs) ma) : (P ⋆ Eq (bs.At p)) ma := by
  rw [bytes_eq_eq_At] at hall; rcases sep_iff.mp hall with ⟨_, m2, hu, hd, rfl, h2⟩
  exact sep_iff.mpr ⟨m, m2, hu, hd, hm, h2⟩

public theorem sep_eq_m_elim2 {P : Mem 64 → Prop} {p1 p2 : BitVec 64} {b1 b2 : List UInt8}
    {m m1 m2 : Mem 64} (hm : P m) (h1 : (Eq m ⋆ bytes p1 b1) m1) (h2 : (Eq m1 ⋆ bytes p2 b2) m2) :
    (Eq (b1.At p1) ⋆ Eq (b2.At p2) ⋆ P) m2 := by
  have ha := sep_eq_m_elim hm h1; have hb := sep_eq_m_elim ha h2; fperm hb

public theorem sep_region_reclaim_l {p : BitVec 64} {sz : Nat} {P : Mem 64 → Prop}
    {mo : Mem 64} (h : (region p sz ⋆ P) mo) : ∃ m', (Eq m' ⋆ region p sz) mo ∧ P m' := by
  have h' : (P ⋆ region p sz) mo := by fperm h
  rcases sep_iff.mp h' with ⟨m1, m2, hu, hd, hP, hR⟩
  exact ⟨m1, sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hR⟩, hP⟩

public theorem region_to_eq_At {p : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p n ⋆ R) m) : ∃ bs : List UInt8, bs.length = n ∧ (Eq (bs.At p) ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨_, m2, hu, hd, ⟨bs, hl, rfl⟩, hR⟩
  exact ⟨bs, hl, sep_iff.mpr ⟨bs.At p, m2, hu, hd, rfl, hR⟩⟩

public theorem eq_At_to_region_sep {p : BitVec 64} {bs : List UInt8} {n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hl : bs.length = n) (hm : (Eq (bs.At p) ⋆ R) m) :
    (region p n ⋆ R) m := sep_mono (fun _ h => ⟨bs, hl, h.symm⟩) hm

public theorem sep_array32_to_eq_At {p : BitVec 64} {ws : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} (hfit : 4 * ws.length ≤ 2 ^ 64)
    (hm : (array (t := i32) p ws ⋆ R) m) :
    ∃ bs : List UInt8, bs.length = 4 * ws.length ∧ (Eq (bs.At p) ⋆ R) m :=
  region_to_eq_At (HmacHkdf.sep_array_to_region (t := i32) (n := 4 * ws.length) rfl hfit hm)

public theorem sep_array64_to_eq_At {p : BitVec 64} {ws : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hfit : 8 * ws.length ≤ 2 ^ 64)
    (hm : (array64 p ws ⋆ R) m) :
    ∃ bs : List UInt8, bs.length = 8 * ws.length ∧ (Eq (bs.At p) ⋆ R) m := by
  rw [HmacHkdf.array64_eq_bytesOf_At p ws hfit] at hm
  exact ⟨bytesOf (t := i64) ws,
    by simpa [Ty.bytes, Ty.size, i64] using bytesOf_length (t := i64) ws, hm⟩

public theorem cell_i32_to_bytes_eq (p : BitVec 64) (v : BitVec 32) :
    cell (t := i32) p v = Eq ((Int.toBytes 4 v.toInt).At p) := by
  rw [FC.cell_i32_eq_bytes, bytes_eq_eq_At]

public theorem int_toBytes4_zero : Int.toBytes 4 (0#32).toInt = List.replicate 4 0 := by decide

public theorem sep_rep_split (p : BitVec 64) (a b : Nat) (x : UInt8) (hab : a + b ≤ 2 ^ 64) :
    Eq ((List.replicate (a + b) x).At p) =
      (Eq ((List.replicate a x).At p) ⋆ Eq ((List.replicate b x).At (p + BitVec.ofNat 64 a))) := by
  rw [HmacHkdf.rep_add_u8, Mem.At_append_sep _ _ p (by simp [hab]), List.length_replicate]

public theorem sep_bytes_merge {p : BitVec 64} {xs ys : List UInt8} {R : Mem 64 → Prop}
    {m : Mem 64} (hfit : xs.length + ys.length ≤ 2 ^ 64)
    (hm : (Eq (xs.At p) ⋆ Eq (ys.At (p + BitVec.ofNat 64 xs.length)) ⋆ R) m) :
    (Eq ((xs ++ ys).At p) ⋆ R) m := by rw [Mem.At_append_sep xs ys p hfit]; fperm hm

public theorem sep_bytes_split {p : BitVec 64} {xs ys : List UInt8} {R : Mem 64 → Prop}
    {m : Mem 64} (hfit : xs.length + ys.length ≤ 2 ^ 64) (hm : (Eq ((xs ++ ys).At p) ⋆ R) m) :
    (Eq (xs.At p) ⋆ Eq (ys.At (p + BitVec.ofNat 64 xs.length)) ⋆ R) m := by
  rw [Mem.At_append_sep xs ys p hfit] at hm; fperm hm

public theorem eq_nil_At_eq_emp (p : BitVec 64) : Eq (([] : List UInt8).At p) = emp := by
  rw [← bytes_eq_eq_At, FC.bytes_nil]

public theorem bv64_add_ofNat {a b : Nat} (hlt : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt hlt]

public theorem bv64_sub_ofNat {a b : Nat} (hle : b ≤ a) (hlt : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp [Nat.mod_eq_of_lt hlt,
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]; exact hle)]
  simp [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]

/-- Extract a read-only byte slice from frame `R` into a singleton sub-frame `Eq m_rest`. -/
public theorem digest_frame_ram_extract {P R : Mem 64 → Prop} {p : BitVec 64} {bs : List UInt8}
    {m : Mem 64} (hm : (P ⋆ R) m) (hr : DigestFrameBytesReadable R p bs) :
    ∃ m_rest : Mem 64, (P ⋆ Eq (bs.At p) ⋆ Eq m_rest) m ∧
      ∀ (P' : Mem 64 → Prop) m', (P' ⋆ Eq (bs.At p) ⋆ Eq m_rest) m' → (P' ⋆ R) m' := by
  rcases sep_iff.mp hm with ⟨m1, mR, hu, hd, hP, hR⟩
  rcases hr mR hR with ⟨R', hsub⟩
  rcases sep_iff.mp hsub with ⟨_, m_rest, huR, hdR, rfl, _⟩
  refine ⟨m_rest, ?_, ?_⟩
  · have h1 : (Eq (bs.At p) ⋆ Eq m_rest) mR := sep_iff.mpr ⟨bs.At p, m_rest, huR, hdR, rfl, rfl⟩
    have h2 : (P ⋆ (Eq (bs.At p) ⋆ Eq m_rest)) m := sep_iff.mpr ⟨m1, mR, hu, hd, hP, h1⟩
    fperm h2
  · intro P' m' hm'
    have h' : (P' ⋆ (Eq (bs.At p) ⋆ Eq m_rest)) m' := by fperm hm'
    rcases sep_iff.mp h' with ⟨m1', mR', hu', hd', hP', hEq⟩
    rcases sep_iff.mp hEq with ⟨_, _, huR', _, rfl, rfl⟩
    have hmReq : mR' = mR := by rw [← huR', huR]
    exact sep_iff.mpr ⟨m1', mR', hu', hd', hP', hmReq ▸ hR⟩

public theorem bsslSha384CtxMem_eq_sha384 (acc : List UInt8) (ctx : BitVec 64) :
    BsslSha384CtxMem acc ctx = Sha384.BsslSha384CtxMem acc ctx := by
  dsimp only [BsslSha384CtxMem, Sha384.BsslSha384CtxMem]
  rw [bytes_eq_eq_At]
  rfl

public theorem encodeU64BE_eq_sha256_u64ToBEBytes (n : Nat) :
    encodeU64BE n = Sha256.u64ToBEBytes n := rfl

public theorem sha256_ctx_parts_to_bytes (ctx : BitVec 64) (st : HmacHkdf.State)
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

public theorem sha256_bits_join (a : Nat) (_h : a * 8 < 2 ^ 64) :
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

public theorem sha256_bits_add_nl_nh (a b : Nat) (h : (a + b) * 8 < 2 ^ 64) :
    let bits : BitVec 64 := BitVec.ofNat 64 b <<< 3
    let nl0 : BitVec 32 := BitVec.ofNat 32 (a * 8)
    let nh0 : BitVec 32 := BitVec.ofNat 32 (a * 8 / 2 ^ 32)
    let n_nl : BitVec 32 := nl0 + BitVec.setWidth 32 (bits &&& 0xffffffff#64)
    let carry : BitVec 32 := if n_nl.ult nl0 then 1#32 else 0#32
    n_nl = BitVec.ofNat 32 ((a + b) * 8) ∧
    nh0 + BitVec.setWidth 32 (bits >>> 32) + carry = BitVec.ofNat 32 ((a + b) * 8 / 2 ^ 32) := by
  have hb64 : b < 2 ^ 64 := by omega
  have hb8 : b * 8 < 2 ^ 64 := by omega
  have hbits : BitVec.ofNat 64 b <<< 3 = BitVec.ofNat 64 (b * 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb64,
      Nat.shiftLeft_eq, show 2 ^ 3 = 8 from rfl, Nat.mod_eq_of_lt hb8]
  have hlo : BitVec.setWidth 32 ((BitVec.ofNat 64 (b * 8)) &&& 0xffffffff#64) =
      BitVec.ofNat 32 (b * 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hb8, show (0xffffffff : Nat) % 2 ^ 64 = 2 ^ 32 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod, BitVec.toNat_ofNat]
  have hhi : BitVec.setWidth 32 (BitVec.ofNat 64 (b * 8) >>> 32) =
      BitVec.ofNat 32 (b * 8 / 2 ^ 32) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hb8, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  dsimp only
  rw [hbits, hlo, hhi]
  have hnl : BitVec.ofNat 32 (a * 8) + BitVec.ofNat 32 (b * 8) =
      BitVec.ofNat 32 ((a + b) * 8) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mul, Nat.add_mod_mod, Nat.mod_add_mod]
  refine ⟨hnl, ?_⟩
  rw [hnl]
  apply BitVec.eq_of_toNat_eq
  have hlt : (BitVec.ofNat 32 ((a + b) * 8)).ult (BitVec.ofNat 32 (a * 8)) =
      decide (a * 8 % 2 ^ 32 + b * 8 % 2 ^ 32 ≥ 2 ^ 32) := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.add_mul]
    have ha := Nat.mod_lt (a * 8) (by decide : 0 < 2 ^ 32)
    have hb := Nat.mod_lt (b * 8) (by decide : 0 < 2 ^ 32)
    by_cases hc : a * 8 % 2 ^ 32 + b * 8 % 2 ^ 32 ≥ 2 ^ 32
    · simp only [hc, decide_true, decide_eq_true_eq]
      have h1 : (a * 8 + b * 8) % 2 ^ 32 = a * 8 % 2 ^ 32 + b * 8 % 2 ^ 32 - 2 ^ 32 := by omega
      omega
    · simp only [hc, decide_false, decide_eq_false_iff_not]
      have h1 : (a * 8 + b * 8) % 2 ^ 32 = a * 8 % 2 ^ 32 + b * 8 % 2 ^ 32 := by omega
      omega
  rw [hlt]
  by_cases hc : a * 8 % 2 ^ 32 + b * 8 % 2 ^ 32 ≥ 2 ^ 32
  · simp only [hc, decide_true, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat]
    have hdiv : (a + b) * 8 / 2 ^ 32 = a * 8 / 2 ^ 32 + b * 8 / 2 ^ 32 + 1 := by omega
    rw [hdiv]; omega
  · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_add,
      BitVec.toNat_ofNat]
    have hdiv : (a + b) * 8 / 2 ^ 32 = a * 8 / 2 ^ 32 + b * 8 / 2 ^ 32 := by omega
    rw [hdiv]; omega

public theorem bind_sha256_kw {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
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

public theorem sha256_kw_cleanup {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post []} {X : XPost} {kptr wptr : BitVec 64} {P : Mem 64 → Prop}
    {done : Cont []} {m_zc : Mem 64}
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hm : (array (t := i32) kptr HmacHkdf.KList ⋆ region wptr 256 ⋆ P) m_zc)
    (hdone : ∀ m7, (region wptr 256 ⋆ region kptr 256 ⋆ P) m7 → done () m7) :
    wpRoInd ro Γ Ψ Q X
      (.call "bssl_memzero_u8" (as := [i64, i64]) (bs := []) (Arg.var kptr, Arg.imm 256, ())
        fun _ => .call "bssl_memzero_u8" (as := [i64, i64]) (bs := [])
          (Arg.var wptr, Arg.imm 256, ()) fun _ => .jump done ()) m_zc := by
  have hmk : (region kptr 256 ⋆ (region wptr 256 ⋆ P)) m_zc :=
    HmacHkdf.sep_array_to_region (t := i32) (n := 256)
      (by rw [HmacHkdf.KList_length]; rfl) (by decide) (by fperm hm)
  refine wpRoInd_call_m hZero ⟨region wptr 256 ⋆ P, by dsimp only [Arg.val]; exact hmk,
    fun m6 hm6 => ?_⟩
  dsimp only [Arg.val] at hm6
  refine wpRoInd_call_m hZero ⟨Eq ((List.replicate 256 0).At kptr) ⋆ P,
    by dsimp only [Arg.val]; fperm hm6, fun m7 hm7 => ?_⟩
  dsimp only [Arg.val] at hm7; rw [show (256 : BitVec 64).toNat = 256 from rfl] at hm7
  have hrW := eq_At_to_region_sep (p := wptr) (bs := List.replicate 256 0) (n := 256)
    (List.length_replicate ..) (by fperm hm7)
  have hrK := eq_At_to_region_sep (p := kptr) (bs := List.replicate 256 0) (n := 256)
    (List.length_replicate ..) (by fperm hrW)
  exact hdone m7 (by fperm hrK)

public theorem sha384_zero2_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {hint1 hint2 : InlineHint}
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) {kptr wptr : BitVec 64}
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
  have hm5r := eq_At_to_region_sep (p := kptr) (n := 640) hkL' hm5k
  refine wpRoInd_call_m hZero ⟨_, hm5r, fun m6 hm6 => ?_⟩
  dsimp only [Arg.val] at hm6
  refine wpRoInd_call_m hZero ⟨_, by fperm hm6, fun m7 hm7 => ?_⟩
  dsimp only [Arg.val] at hm7
  rw [show (128#64 : BitVec 64).toNat = 128 from rfl,
    show (640#64 : BitVec 64).toNat = 640 from rfl] at hm7
  have hrK := eq_At_to_region_sep (p := kptr) (bs := List.replicate 640 0) (n := 640)
    (List.length_replicate ..) (by fperm (eq_At_to_region_sep (p := wptr)
      (bs := List.replicate 128 0) (n := 128) (List.length_replicate ..) (by fperm hm7)))
  obtain ⟨m8, hm8s, hm8p⟩ := sep_region_reclaim_l (p := wptr) (sz := 128) (by fperm hrK)
  obtain ⟨m9, hm9s, hm9p⟩ := sep_region_reclaim_l (p := kptr) (sz := 640) (by fperm hm8p)
  exact hk m7 m8 m9 hm8s hm9s hm9p

#assert_std3 wpRoInd_call_m
#assert_std3 wpRoInd_group1
#assert_std3 wpRoInd_while_record_mem
#assert_std3 wpRoInd_zero_init_loop
#assert_std3 bytes_eq_eq_At
#assert_std3 sep_eq_m_elim
#assert_std3 sep_eq_m_elim2
#assert_std3 sep_region_reclaim_l
#assert_std3 region_to_eq_At
#assert_std3 eq_At_to_region_sep
#assert_std3 sep_array32_to_eq_At
#assert_std3 sep_array64_to_eq_At
#assert_std3 cell_i32_to_bytes_eq
#assert_std3 int_toBytes4_zero
#assert_std3 sep_rep_split
#assert_std3 sep_bytes_merge
#assert_std3 sep_bytes_split
#assert_std3 eq_nil_At_eq_emp
#assert_std3 bv64_add_ofNat
#assert_std3 bv64_sub_ofNat
#assert_std3 digest_frame_ram_extract
#assert_std3 bsslSha384CtxMem_eq_sha384
#assert_std3 encodeU64BE_eq_sha256_u64ToBEBytes
#assert_std3 sha256_ctx_parts_to_bytes
#assert_std3 sha256_bits_join
#assert_std3 sha256_bits_add_nl_nh
#assert_std3 bind_sha256_kw
#assert_std3 sha256_kw_cleanup
#assert_std3 sha384_zero2_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Digest.Digests
