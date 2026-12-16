/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Enc
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# WP Soundness Proof for `bssl_tls13_hkdf_expand_label`

Unified FrameCalc V2.9 `Func.wpRoInd` proof (`framecalc.check true`, `<= std3`) against
`bsslTls13HkdfExpandLabelSpec ro`:
- rejects null pointers, invalid `md->md_size ∉ {32, 48}`, oversized lengths, or null non-empty
  `CRYPTO_IVEC`s without touching memory (`0#32`);
- succeeds immediately on `out_len = 0` (`1#32`);
- on positive `0 < out_len ≤ 255 * hlen`: handles `BytesReadable` (RAM, `.rodata`, mutual aliasing,
  in-place `out` overlap) for `label`, `hash`, and `secret` (`≤ 128` B; `FrameBytesReadable` for
  `> 128` B), runs the iterative RFC 8446 §7.1 expansion loop over `hmac_sha256` / `hmac_sha384`,
  wipes all 4 stack workspaces, and writes exact `Tls13.hkdfExpandLabel`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.Crypto LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

/-! ## 1. Pure Loop State, `HkdfLabel` Framing, & Memory Helpers -/

private def tls13HkdfLoopState (h : Tls13Hash) (prk info : List UInt8) (outLen : Nat) :
    Nat → List UInt8 × List UInt8 :=
  match h with
  | .sha256 => HmacHkdf.hkdfExpandLoopState prk info outLen
  | .sha384 => Sha384.Spec.hkdfExpandLoopState384 prk info outLen

private theorem tls13HkdfLoopState_zero (h : Tls13Hash) (prk info : List UInt8) (outLen : Nat) :
    tls13HkdfLoopState h prk info outLen 0 = ([], []) := by
  cases h <;> rfl

private theorem tls13HkdfLoopState_succ (h : Tls13Hash) (prk info : List UInt8)
    (outLen idx : Nat) :
    let (acc, prevT) := tls13HkdfLoopState h prk info outLen idx
    let ti := h.hmac prk (prevT ++ info ++ [UInt8.ofNat (idx + 1)])
    let takeLen := min h.digestLen (outLen - h.digestLen * idx)
    tls13HkdfLoopState h prk info outLen (idx + 1) = (acc ++ ti.take takeLen, ti) := by
  cases h <;> rfl

private theorem tls13HkdfLoopState_fst_length (h : Tls13Hash) (prk info : List UInt8)
    (outLen idx : Nat) (hle : idx ≤ (outLen + h.digestLen - 1) / h.digestLen) :
    (tls13HkdfLoopState h prk info outLen idx).1.length = min (h.digestLen * idx) outLen := by
  cases h with
  | sha256 => exact HmacHkdf.hkdfExpandLoopState_fst_length prk info outLen idx hle
  | sha384 => exact Sha384.Spec.hkdfExpandLoopState384_fst_length prk info outLen idx hle

private theorem tls13HkdfLoopState_snd_length (h : Tls13Hash) (prk info : List UInt8)
    (outLen idx : Nat) :
    (tls13HkdfLoopState h prk info outLen idx).2.length = if idx = 0 then 0 else h.digestLen := by
  cases h with
  | sha256 => exact HmacHkdf.hkdfExpandLoopState_snd_length prk info outLen idx
  | sha384 => exact Sha384.Spec.hkdfExpandLoopState384_snd_length prk info outLen idx

private theorem tls13HkdfLoopState_eq_hkdfExpand (h : Tls13Hash) (prk info : List UInt8)
    (outLen : Nat) :
    (tls13HkdfLoopState h prk info outLen ((outLen + h.digestLen - 1) / h.digestLen)).1 =
      h.hkdfExpand prk info outLen := by
  cases h with
  | sha256 => exact HmacHkdf.hkdfExpandLoopState_eq_hkdfExpand prk info outLen
  | sha384 => exact Sha384.Spec.hkdfExpandLoopState384_eq_hkdfExpandSha384 prk info outLen

attribute [irreducible] tls13HkdfLoopState

private theorem hkdfLabel_framing_eq (outLen : Nat) (lbl hsh : List UInt8) :
    CbsCbb.encodeHkdfLabel outLen lbl hsh =
      encodeU16BE outLen ++ [UInt8.ofNat (6 + lbl.length)] ++
        [0x74, 0x6c, 0x73, 0x31, 0x33, 0x20] ++ lbl ++ [UInt8.ofNat hsh.length] ++ hsh ∧
    (CbsCbb.encodeHkdfLabel outLen lbl hsh).length = 10 + lbl.length + hsh.length := by
  have htls : CbsCbb.asciiBytes "tls13 " = [0x74, 0x6c, 0x73, 0x31, 0x33, 0x20] := by decide
  refine ⟨by simp [CbsCbb.encodeHkdfLabel, CbsCbb.encodeU16BE, encodeU16BE, htls], ?_⟩
  simp [CbsCbb.encodeHkdfLabel, CbsCbb.encodeU16BE, htls]; omega

private theorem ivec_At_eq_cells (v : CRYPTO_IVEC) (p : BitVec 64) :
    Eq (v.At p) = (cell64 p v.in ⋆ cell64 (p + 8#64) v.len) := by
  have hlen := CRYPTO_IVEC.toBytes_length v
  have hdrop : (v.toBytes.drop 8).take 8 = v.toBytes.drop 8 :=
    List.take_of_length_le (by rw [List.length_drop, hlen]; decide)
  have hsp : v.toBytes = Int.toBytes 8 v.in.toInt ++ Int.toBytes 8 v.len.toInt := by
    have h0 := (List.take_append_drop 8 v.toBytes).symm
    rw [← hdrop, CRYPTO_IVEC.slice_in v, CRYPTO_IVEC.slice_len v] at h0; exact h0
  change Eq (v.toBytes.At p) = _
  rw [hsp, Mem.At_append_sep _ _ p (by simp [Int.toBytes_length]), Int.toBytes_length]
  rfl

private theorem sep_bytes_merge {p : BitVec 64} {xs ys : List UInt8} {R : Mem 64 → Prop}
    {m : Mem 64} (hfit : xs.length + ys.length ≤ 2 ^ 64)
    (hm : (Eq (xs.At p) ⋆ Eq (ys.At (p + BitVec.ofNat 64 xs.length)) ⋆ R) m) :
    (Eq ((xs ++ ys).At p) ⋆ R) m := by
  rw [Mem.At_append_sep xs ys p hfit]; fperm hm

private theorem sep_bytes_split {p : BitVec 64} {xs ys : List UInt8} {R : Mem 64 → Prop}
    {m : Mem 64} (hfit : xs.length + ys.length ≤ 2 ^ 64) (hm : (Eq ((xs ++ ys).At p) ⋆ R) m) :
    (Eq (xs.At p) ⋆ Eq (ys.At (p + BitVec.ofNat 64 xs.length)) ⋆ R) m := by
  rw [Mem.At_append_sep xs ys p hfit] at hm; fperm hm

private theorem loadVal_cell64_of_eqm {ro : RoState} {p v : BitVec 64} {R_m R_x : Mem 64 → Prop}
    {m m_x : Mem 64} (hm : (cell64 p v ⋆ R_m) m) (hmx : (R_x ⋆ Eq m) m_x) :
    loadVal (roLoadMem ro.mem m_x) i64 p = some v := by
  have h1 := sep_mono_r (fun _ heq => heq ▸ hm) hmx
  exact loadVal_roLoadMem_of_mem (loadVal_cell64 (by fperm h1))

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
    (hk : ∀ m', (Eq ((List.replicate n 0).At p) ⋆ R) m' → wpRoInd ro Γ Ψ Q X k m') :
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
    (fun i ml => i ≤ n ∧ (Eq ((List.replicate i 0 ++ bs.drop i).At p) ⋆ R) ml)
    (fun J hJ => hJ 0 m ⟨Nat.zero_le _, by simpa using hm⟩)
    (fun J i ml ⟨hi, hml⟩ ih => ?_)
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
    exact ih (i + 1) _ (by omega) ⟨by omega, hml'⟩
  · intro hge
    have hi_eq : i = n := by
      change BitVec.ult (BitVec.ofNat 64 i) (BitVec.ofNat 64 n) = false at hge
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt hn, decide_eq_false_iff_not] at hge; omega
    subst hi_eq; rw [← hlen, List.drop_length, List.append_nil, hlen] at hml
    exact hk ml hml

private theorem wpRoInd_let_add {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    {m : Mem 64} (hk : wpRoInd ro Γ Ψ Q X (k (a.val + b.val, ())) m) :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i64, i64], code := .add i64, args := (a, b, ()) } k) m := hk

private theorem wpRoInd_load_cell64 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {p v : BitVec 64} {k : Val i64 → Expr Val Cont rs}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (cell64 p v ⋆ R) m)
    (hk : wpRoInd ro Γ Ψ Q X (k v) m) :
    wpRoInd ro Γ Ψ Q X (.load i64 (.var p) k) m :=
  FC.Head.head_wpRoInd_load_mem (loadVal_cell64 hm) hk

private theorem wpRoInd_zero_i64_at {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {p off : BitVec 64} {n : Nat} {k : Expr Val Cont rs}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region p n ⋆ R) m) (hfit : off.toNat + 8 ≤ n)
    (hn : n < 2 ^ 64) (hk : ∀ m', (region p n ⋆ R) m' → wpRoInd ro Γ Ψ Q X k m') :
    wpRoInd ro Γ Ψ Q X (.store (t := i64) (.imm 0#64) (.var (p + off)) k) m := by
  have hoff : BitVec.ofNat 64 off.toNat = off := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hsp : region p n =
      (region p off.toNat ⋆ (region (p + off) 8 ⋆
        region (p + off + 8#64) (n - (off.toNat + 8)))) := by
    have h1 : region p n = (region p off.toNat ⋆ region (p + off) (n - off.toNat)) := by
      simpa [show off.toNat + (n - off.toNat) = n by omega, hoff] using
        region_split (a := p) (n1 := off.toNat) (n2 := n - off.toNat) (by omega)
    have h2 : region (p + off) (n - off.toNat) =
        (region (p + off) 8 ⋆ region (p + off + 8#64) (n - (off.toNat + 8))) := by
      simpa [show 8 + (n - (off.toNat + 8)) = n - off.toNat by omega] using
        region_split (a := p + off) (n1 := 8) (n2 := n - (off.toNat + 8)) (by omega)
    rw [h1, h2]
  rw [hsp] at hm
  have hc := sep_mono (fun _ hf => region_to_cell_bits (b := 8) hf)
    (by fperm hm : (region (p + off) 8 ⋆ _) m)
  rw [sep_ex_l] at hc; obtain ⟨_, hc⟩ := hc
  obtain ⟨hst, hm'⟩ := store_cell (t := i64) 0#64 (by decide) hc
  refine ⟨hst, hk _ ?_⟩
  have hr8 : (region (p + off) 8 ⋆ _) (storeMem m i64 (p + off) 0#64) :=
    sep_mono (fun _ h => by
      rw [FC.cell_i64_eq] at h
      exact ⟨Int.toBytes 8 (0#64).toInt, Int.toBytes_length 8 _, h.symm⟩) hm'
  dsimp only [Arg.val]; rw [hsp]; fperm hr8

private theorem wpRoInd_zero_i64_at0 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {p : BitVec 64} {n : Nat} {k : Expr Val Cont rs}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region p n ⋆ R) m) (hfit : 8 ≤ n) (hn : n < 2 ^ 64)
    (hk : ∀ m', (region p n ⋆ R) m' → wpRoInd ro Γ Ψ Q X k m') :
    wpRoInd ro Γ Ψ Q X (.store (t := i64) (.imm 0#64) (.var p) k) m := by
  have h := wpRoInd_zero_i64_at (off := 0#64) hm (by simp; omega) hn hk
  simpa only [BitVec.add_zero] using h

private theorem hkdf_u8_hi (v : BitVec 64) :
    UInt8.ofNat (BitVec.setWidth 8 ((v >>> (8 : BitVec 64)) &&& 255#64)).toNat =
      UInt8.ofNat ((v.toNat / 256) % 256) := by
  congr 1
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and,
    show (255#64 : BitVec 64).toNat = 255 from rfl, show (2 : Nat) ^ 8 = 256 from rfl,
    show ∀ x : Nat, x &&& 255 = x % 256 from fun x => Nat.and_two_pow_sub_one_eq_mod x 8,
    Nat.mod_mod]
  change (v >>> (8 : Nat)).toNat % 256 = v.toNat / 256 % 256
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem hkdf_u8_lo (v : BitVec 64) :
    UInt8.ofNat (BitVec.setWidth 8 (v &&& 255#64)).toNat = UInt8.ofNat (v.toNat % 256) := by
  congr 1
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and,
    show (255#64 : BitVec 64).toNat = 255 from rfl,
    show ∀ x : Nat, x &&& 255 = x % 256 from fun x => Nat.and_two_pow_sub_one_eq_mod x 8,
    Nat.mod_mod]

private theorem hkdf_u8_add6 (v : BitVec 64) (hv : v.toNat ≤ 249) :
    UInt8.ofNat (BitVec.setWidth 8 (6#64 + v)).toNat = UInt8.ofNat (6 + v.toNat) := by
  congr 1
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, show (6#64 : BitVec 64).toNat = 6 from rfl,
    Nat.mod_eq_of_lt (by omega : 6 + v.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 6 + v.toNat < 2 ^ 8)]

private theorem hkdf_u8_ctr (k : Nat) (hk : k ≤ 255) :
    UInt8.ofNat (BitVec.setWidth 8 (BitVec.ofNat 32 k &&& 255#32)).toNat = UInt8.ofNat k := by
  congr 1
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat,
    show (255#32 : BitVec 32).toNat = 255 from rfl,
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 32),
    show ∀ x : Nat, x &&& 255 = x % 256 from fun x => Nat.and_two_pow_sub_one_eq_mod x 8,
    Nat.mod_eq_of_lt (by omega : k < 256)]

private theorem hkdf_prefix9_merge {p : BitVec 64} {outLen lblLen : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hlbl : lblLen.toNat ≤ 249)
    (hm : (cell (t := i8) (p + 48#64)
        (BitVec.setWidth 8 ((outLen >>> (8 : BitVec 64)) &&& 255#64)) ⋆
      cell (t := i8) (p + 49#64) (BitVec.setWidth 8 (outLen &&& 255#64)) ⋆
      cell (t := i8) (p + 50#64) (BitVec.setWidth 8 (6#64 + lblLen)) ⋆
      cell (t := i8) (p + 51#64) 0x74#8 ⋆ cell (t := i8) (p + 52#64) 0x6c#8 ⋆
      cell (t := i8) (p + 53#64) 0x73#8 ⋆ cell (t := i8) (p + 54#64) 0x31#8 ⋆
      cell (t := i8) (p + 55#64) 0x33#8 ⋆ cell (t := i8) (p + 56#64) 0x20#8 ⋆ R) m) :
    (Eq ((encodeU16BE outLen.toNat ++ [UInt8.ofNat (6 + lblLen.toNat)] ++
      [0x74, 0x6c, 0x73, 0x31, 0x33, 0x20]).At (p + 48#64)) ⋆ R) m := by
  have toB (q : BitVec 64) (v : BitVec 8) :
      cell (t := i8) q v = Eq ([UInt8.ofNat v.toNat].At q) := by
    rw [byte_At_eq_cell_i8]; congr 1; apply BitVec.eq_of_toNat_eq; simp
  rw [toB, toB, toB, toB, toB, toB, toB, toB, toB,
    hkdf_u8_hi outLen, hkdf_u8_lo outLen, hkdf_u8_add6 lblLen hlbl] at hm
  let b0 := UInt8.ofNat ((outLen.toNat / 256) % 256)
  let b1 := UInt8.ofNat (outLen.toNat % 256)
  let b2 := UInt8.ofNat (6 + lblLen.toNat)
  have m1 (xs : List UInt8) (b : UInt8) (R' : Mem 64 → Prop) (hfit : xs.length + 1 ≤ 2 ^ 64)
      (h : (Eq (xs.At (p + 48#64)) ⋆ Eq ([b].At (p + 48#64 + BitVec.ofNat 64 xs.length)) ⋆ R') m) :
      (Eq ((xs ++ [b]).At (p + 48#64)) ⋆ R') m := sep_bytes_merge hfit h
  have h0 := m1 [b0] b1 _ (by simp) (by simp only [List.length_singleton, BitVec.add_assoc,
    show (48#64 : BitVec 64) + 1#64 = 49#64 from rfl]; fperm hm)
  have h1 := m1 [b0, b1] b2 _ (by simp) (by simp only [List.length_cons, List.length_nil,
    BitVec.add_assoc, show (48#64 : BitVec 64) + 2#64 = 50#64 from rfl]; fperm h0)
  have h2 := m1 [b0, b1, b2] 0x74 _ (by simp) (by simp only [List.length_cons, List.length_nil,
    BitVec.add_assoc, show (48#64 : BitVec 64) + 3#64 = 51#64 from rfl]; fperm h1)
  have h3 := m1 [b0, b1, b2, 0x74] 0x6c _ (by simp) (by simp only [List.length_cons,
    List.length_nil, BitVec.add_assoc, show (48#64 : BitVec 64) + 4#64 = 52#64 from rfl]; fperm h2)
  have h4 := m1 [b0, b1, b2, 0x74, 0x6c] 0x73 _ (by simp) (by simp only [List.length_cons,
    List.length_nil, BitVec.add_assoc, show (48#64 : BitVec 64) + 5#64 = 53#64 from rfl]; fperm h3)
  have h5 := m1 [b0, b1, b2, 0x74, 0x6c, 0x73] 0x31 _ (by simp) (by simp only [List.length_cons,
    List.length_nil, BitVec.add_assoc, show (48#64 : BitVec 64) + 6#64 = 54#64 from rfl]; fperm h4)
  have h6 := m1 [b0, b1, b2, 0x74, 0x6c, 0x73, 0x31] 0x33 _ (by simp)
    (by simp only [List.length_cons, List.length_nil, BitVec.add_assoc,
      show (48#64 : BitVec 64) + 7#64 = 55#64 from rfl]; fperm h5)
  have h7 := m1 [b0, b1, b2, 0x74, 0x6c, 0x73, 0x31, 0x33] 0x20 _ (by simp)
    (by simp only [List.length_cons, List.length_nil, BitVec.add_assoc,
      show (48#64 : BitVec 64) + 8#64 = 56#64 from rfl]; fperm h6)
  simpa [encodeU16BE, b0, b1, b2] using h7

private theorem hkdf_split_mac576 {macPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq ((List.replicate 576 0).At macPtr) ⋆ R) m) :
    (region macPtr 48 ⋆ cell (t := i8) (macPtr + 48#64) 0#8 ⋆
      cell (t := i8) (macPtr + 49#64) 0#8 ⋆ cell (t := i8) (macPtr + 50#64) 0#8 ⋆
      cell (t := i8) (macPtr + 51#64) 0#8 ⋆ cell (t := i8) (macPtr + 52#64) 0#8 ⋆
      cell (t := i8) (macPtr + 53#64) 0#8 ⋆ cell (t := i8) (macPtr + 54#64) 0#8 ⋆
      cell (t := i8) (macPtr + 55#64) 0#8 ⋆ cell (t := i8) (macPtr + 56#64) 0#8 ⋆
      region (macPtr + 57#64) 519 ⋆ R) m := by
  have hrep : ∀ (q : BitVec 64) (a b : Nat), a + b ≤ 2 ^ 64 →
      Eq ((List.replicate (a + b) (0 : UInt8)).At q) =
        (Eq ((List.replicate a 0).At q) ⋆ Eq ((List.replicate b 0).At (q + BitVec.ofNat 64 a))) :=
    fun q a b hab => by
      rw [HmacHkdf.rep_add_u8, Mem.At_append_sep _ _ q (by simp [hab]), List.length_replicate]
  rw [show (576 : Nat) = 48 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 519))))))))) from rfl,
    hrep _ 48 _ (by decide), hrep _ 1 _ (by decide), hrep _ 1 _ (by decide), hrep _ 1 _ (by decide),
    hrep _ 1 _ (by decide), hrep _ 1 _ (by decide), hrep _ 1 _ (by decide), hrep _ 1 _ (by decide),
    hrep _ 1 _ (by decide), hrep _ 1 _ (by decide)] at hm
  simp only [BitVec.add_assoc] at hm
  rw [show (48#64 : BitVec 64) + 1#64 = 49#64 from rfl,
    show (48#64 : BitVec 64) + (1#64 + 1#64) = 50#64 from rfl,
    show (48#64 : BitVec 64) + (1#64 + (1#64 + 1#64)) = 51#64 from rfl,
    show (48#64 : BitVec 64) + (1#64 + (1#64 + (1#64 + 1#64))) = 52#64 from rfl,
    show (48#64 : BitVec 64) + (1#64 + (1#64 + (1#64 + (1#64 + 1#64)))) = 53#64 from rfl,
    show (48#64 : BitVec 64) + (1#64 + (1#64 + (1#64 + (1#64 + (1#64 + 1#64))))) = 54#64 from rfl,
    show (48#64 : BitVec 64) + (1#64 + (1#64 + (1#64 + (1#64 + (1#64 + (1#64 + 1#64)))))) =
      55#64 from rfl,
    show (48#64 : BitVec 64) + (1#64 + (1#64 + (1#64 + (1#64 + (1#64 + (1#64 + (1#64 + 1#64))))))) =
      56#64 from rfl,
    show (48#64 : BitVec 64) + (1#64 + (1#64 + (1#64 + (1#64 + (1#64 + (1#64 + (1#64 + (1#64 +
      1#64)))))))) = 57#64 from rfl] at hm
  have h1c (q : BitVec 64) : Eq ((List.replicate 1 (0 : UInt8)).At q) = cell (t := i8) q 0#8 :=
    byte_At_eq_cell_i8 q 0
  rw [h1c, h1c, h1c, h1c, h1c, h1c, h1c, h1c, h1c] at hm
  have hr48 := bytes_At_to_region (bs := List.replicate 48 0) (n := 48)
    (List.length_replicate ..) (by fperm hm)
  fperm (bytes_At_to_region (bs := List.replicate 519 0) (n := 519) (List.length_replicate ..)
    (by fperm hr48))

private theorem wpRoInd_memzero_arr {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {p : BitVec 64} {n : Nat} {k : Tup Val [] → Expr Val Cont rs}
    {R : Mem 64 → Prop} {m : Mem 64} (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hn : n < 2 ^ 64) (hm : (region p n ⋆ R) m)
    (hk : ∀ m', (region p n ⋆ R) m' → wpRoInd ro Γ Ψ Q X (k ()) m') :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i32], code := .sext 32 64, args := (.imm 0#32, ()) } fun p1 =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var p, .var p1.1, ()) } fun p2 =>
       .call "bssl_memzero_u8" (as := [i64, i64]) (bs := [])
         (.var p2.1, .imm (BitVec.ofNat 64 n), ()) k) m := by
  dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift2, i64, i32]
  rw [bv64_signExtend_zero, BitVec.add_zero]
  have htn : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  refine ⟨_, _, hZero _ _ _ _ ⟨R, by rw [htn]; exact hm, fun m' hm' => ?_⟩,
    fun _ _ h => h, fun _ _ _ _ hx => hx⟩
  rw [htn] at hm'
  exact hk m' (bytes_At_to_region (List.length_replicate ..) hm')

private theorem wpRoInd_memcpy_ram {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {dstA srcA lenA : Arg Val i64} {k : Tup Val [] → Expr Val Cont rs}
    {srcBs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hCopy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hlen : srcBs.length = lenA.val.toNat)
    (hm : (region dstA.val srcBs.length ⋆ Eq (srcBs.At srcA.val) ⋆ R) m)
    (hk : ∀ m', (Eq (srcBs.At dstA.val) ⋆ Eq (srcBs.At srcA.val) ⋆ R) m' →
      wpRoInd ro Γ Ψ Q X (k ()) m') :
    wpRoInd ro Γ Ψ Q X
      (.call "bssl_memcpy_u8" (as := [i64, i64, i64]) (bs := []) (dstA, srcA, lenA, ()) k) m := by
  refine FC.Head.head_wpRoInd_call rfl (hCopy _ _ _ _ ?_)
  dsimp only [bsslMemcpyU8Spec, vals]
  right; right
  refine ⟨srcBs, Eq (srcBs.At srcA.val) ⋆ R, hlen, by rw [← hlen]; fperm hm,
    Or.inl (fun _ hmr => ⟨R, hmr⟩), fun m' hm' => hk m' (by fperm hm')⟩

private theorem wpRoInd_memcpy_readable {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {dstA srcA lenA : Arg Val i64} {k : Tup Val [] → Expr Val Cont rs}
    {srcBs : List UInt8} {R_stk : Mem 64 → Prop} {m0 m_cur : Mem 64}
    (hCopy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hlen : srcBs.length = lenA.val.toNat)
    (hm : (region dstA.val srcBs.length ⋆ (Eq m0 ⋆ R_stk)) m_cur)
    (hr : BytesReadable ro m0 srcA.val srcBs)
    (hstk_ro : m0.inter ro.mem = ∅ → m_cur.inter ro.mem = ∅)
    (hk : ∀ m', (Eq (srcBs.At dstA.val) ⋆ (Eq m0 ⋆ R_stk)) m' →
      wpRoInd ro Γ Ψ Q X (k ()) m') :
    wpRoInd ro Γ Ψ Q X
      (.call "bssl_memcpy_u8" (as := [i64, i64, i64]) (bs := []) (dstA, srcA, lenA, ()) k)
      m_cur := by
  refine FC.Head.head_wpRoInd_call rfl (hCopy _ _ _ _ ?_)
  dsimp only [bsslMemcpyU8Spec, vals]
  right; right
  refine ⟨srcBs, Eq m0 ⋆ R_stk, hlen, by rw [← hlen]; exact hm, ?_, hk⟩
  rcases hr with ⟨R', hm0'⟩ | ⟨hdisj0, R_ro, hro⟩
  · left; intro mr hmr
    have h1 := sep_mono (fun _ heq => heq ▸ hm0') hmr
    exact ⟨R' ⋆ R_stk, by fperm h1⟩
  · right; exact ⟨hstk_ro hdisj0, R_ro, hro⟩

private theorem wpRoInd_hmac256_ro_call {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {outA keyA klenA msgA mlenA wsA : Arg Val i64}
    {k : Tup Val [i64] → Expr Val Cont rs} {keyBs msgBs : List UInt8} {R : Mem 64 → Prop}
    {m : Mem 64}
    (hHmac : Γ.Has "hmac_sha256" (hmacSha256RoSpec ro))
    (hkL : keyBs.length = klenA.val.toNat) (hmL : msgBs.length = mlenA.val.toNat)
    (hkMax : klenA.val.toNat < HmacHkdf.maxMsgBytes)
    (hmMax : mlenA.val.toNat < HmacHkdf.maxMsgBytes)
    (hm : (region outA.val 32 ⋆ Eq (msgBs.At msgA.val) ⋆ region wsA.val 1152 ⋆ R) m)
    (hkey : FrameBytesReadable ro m R keyA.val keyBs)
    (hk : ∀ m', (Eq ((HmacHkdf.hmacSha256 keyBs msgBs).At outA.val) ⋆
      Eq (msgBs.At msgA.val) ⋆ region wsA.val 1152 ⋆ R) m' →
      wpRoInd ro Γ Ψ Q X (k (1#64, ())) m') :
    wpRoInd ro Γ Ψ Q X (.call "hmac_sha256" (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      (outA, keyA, klenA, msgA, mlenA, wsA, ()) k) m := by
  have hspWs : region wsA.val 1152 =
      (region wsA.val HmacHkdf.hmacWorkBytes ⋆ region (wsA.val + 576#64) 576) := by
    simpa [HmacHkdf.hmacWorkBytes] using region_split_eq (n1 := 576) (n2 := 576) rfl (by decide)
  rw [hspWs] at hm
  refine FC.Head.head_wpRoInd_call rfl (hHmac _ _ _ _ ?_)
  dsimp only [hmacSha256RoSpec, vals]; rw [ite_eq_left ⟨hkMax, hmMax⟩]
  refine ⟨keyBs, msgBs, region (wsA.val + 576#64) 576 ⋆ R, hkL.symm, hmL.symm,
    by fperm hm, ?_, fun m' hm' => ?_⟩
  · rcases hkey with hram | hro
    · left; intro mr hmr
      obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hmr
      obtain ⟨R', hR'⟩ := hram m2 h2
      have hj : (region (wsA.val + 576#64) 576 ⋆ (Eq (keyBs.At keyA.val) ⋆ R')) mr :=
        sep_iff.mpr ⟨m1, m2, hu, hd, h1, hR'⟩
      exact ⟨R' ⋆ region (wsA.val + 576#64) 576, by fperm hj⟩
    · exact Or.inr hro
  · have hrW := bytes_At_to_region (bs := List.replicate HmacHkdf.hmacWorkBytes 0)
      (n := HmacHkdf.hmacWorkBytes) (List.length_replicate ..) (by fperm hm')
    exact hk m' (by rw [hspWs]; fperm hrW)

private theorem wpRoInd_hmac384_ro_call {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {outA keyA klenA msgA mlenA wsA : Arg Val i64}
    {k : Tup Val [i64] → Expr Val Cont rs} {keyBs msgBs : List UInt8} {R : Mem 64 → Prop}
    {m : Mem 64}
    (hHmac : Γ.Has "hmac_sha384" (hmacSha384RoSpec ro))
    (hkL : keyBs.length = klenA.val.toNat) (hmL : msgBs.length = mlenA.val.toNat)
    (hkMax : klenA.val.toNat < Sha512.maxMsgBytes)
    (hmMax : mlenA.val.toNat < Sha512.maxMsgBytes)
    (hm : (region outA.val 48 ⋆ Eq (msgBs.At msgA.val) ⋆ region wsA.val 1152 ⋆ R) m)
    (hkey : FrameBytesReadable ro m R keyA.val keyBs)
    (hk : ∀ m', (Eq ((Sha384.Spec.hmacSha384 keyBs msgBs).At outA.val) ⋆
      Eq (msgBs.At msgA.val) ⋆ region wsA.val 1152 ⋆ R) m' →
      wpRoInd ro Γ Ψ Q X (k (1#64, ())) m') :
    wpRoInd ro Γ Ψ Q X (.call "hmac_sha384" (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      (outA, keyA, klenA, msgA, mlenA, wsA, ()) k) m := by
  refine FC.Head.head_wpRoInd_call rfl (hHmac _ _ _ _ ?_)
  dsimp only [hmacSha384RoSpec, vals]; rw [ite_eq_left ⟨hkMax, hmMax⟩]
  refine ⟨keyBs, msgBs, R, hkL, hmL, by fperm hm, hkey, fun m' hm' => ?_⟩
  have hrW := bytes_At_to_region (bs := List.replicate Sha384.hmacSha384WorkBytes 0)
    (n := 1152) (List.length_replicate ..) (by fperm hm')
  exact hk m' (by fperm hrW)

/-! ## 2. Reject & Zero-Length Fast Paths -/

private theorem hkdf_expand_label_reject_or_zero_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (out outLen md secret label hash : BitVec 64) (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (hpre :
      if md = 0#64 ∨ secret = 0#64 ∨ label = 0#64 ∨ hash = 0#64 ∨
         (out = 0#64 ∧ outLen ≠ 0#64) then
        Q (0#32, ()) m
      else
        ∃ (mdSize : BitVec 32),
          loadVal (roLoadMem ro.mem m) i32 (md + 4#64) = some mdSize ∧
          if mdSize ≠ 32#32 ∧ mdSize ≠ 48#32 then Q (0#32, ()) m
          else
            let h : Tls13Hash := if mdSize = 32#32 then .sha256 else .sha384
            ∃ (secV lblV hshV : CRYPTO_IVEC) (R0 : Mem 64 → Prop),
              (Eq (secV.At secret) ⋆ Eq (lblV.At label) ⋆ Eq (hshV.At hash) ⋆ R0) m ∧
              if 255 * h.digestLen < outLen.toNat ∨ 249 < lblV.len.toNat ∨
                 255 < hshV.len.toNat ∨
                 (lblV.len ≠ 0#64 ∧ lblV.in = 0#64) ∨
                 (hshV.len ≠ 0#64 ∧ hshV.in = 0#64) ∨
                 (secV.len ≠ 0#64 ∧ secV.in = 0#64) then
                Q (0#32, ()) m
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
          rcases hrest with ⟨secV, lblV, hshV, R0, hm, hrest2⟩
          rw [ivec_At_eq_cells, ivec_At_eq_cells, ivec_At_eq_cells] at hm
          have hmd3248 : mdSize = 32#32 ∨ mdSize = 48#32 := by
            by_cases h : mdSize = 32#32
            · exact Or.inl h
            · exact Or.inr (Classical.byContradiction fun h48 => hbadMd ⟨h, h48⟩)
          let h : Tls13Hash := if mdSize = 32#32 then .sha256 else .sha384
          let hlen : Nat := h.digestLen
          have hlen_eq : hlen = if mdSize = 32#32 then 32 else 48 := by
            rcases hmd3248 with rfl | rfl <;> rfl
          refine wpRoInd_group1 (fun xs m' => xs = (BitVec.ofNat 64 hlen, ()) ∧ m = m')
            (fun _ _ => ?_) (fun _ _ _ hxs => ?_)
          · rcases hmd3248 with rfl | rfl
            · sym => fstep; tactic =>
                exact ⟨32#32, hldMd, by sym => fsteps; tactic => exact ⟨rfl, rfl⟩⟩
            · sym => fstep; tactic =>
                refine ⟨48#32, hldMd, ?_⟩; sym => fstep; fstep; fstep; tactic =>
                  exact ⟨48#32, hldMd, by sym => fsteps; tactic => exact ⟨rfl, rfl⟩⟩
          · rcases hxs with ⟨rfl, rfl⟩
            have hhlen : hlen = 32 ∨ hlen = 48 := by
              rw [hlen_eq]; rcases hmd3248 with rfl | rfl <;> simp
            have h255 : (255#64 * BitVec.ofNat 64 hlen).toNat = 255 * hlen := by
              rcases hhlen with hh | hh <;> simp [hh]
            by_cases hlenBad :
                255 * hlen < outLen.toNat ∨ 249 < lblV.len.toNat ∨ 255 < hshV.len.toNat
            · rw [ite_eq_left (hlenBad.elim Or.inl fun h =>
                h.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inl))] at hrest2
              rcases hlenBad with h1 | h2 | h3
              · sym => fsteps
              · by_cases h1 : 255 * hlen < outLen.toNat <;> (sym => fsteps)
              · by_cases h1 : 255 * hlen < outLen.toNat
                · sym => fsteps
                · by_cases h2 : 249 < lblV.len.toNat <;> (sym => fsteps)
            · have h1 : ¬ (255 * hlen < outLen.toNat) := fun h => hlenBad (Or.inl h)
              have h2 : ¬ (249 < lblV.len.toNat) := fun h => hlenBad (Or.inr (Or.inl h))
              have h3 : ¬ (255 < hshV.len.toNat) := fun h => hlenBad (Or.inr (Or.inr h))
              sym =>
                fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
                tactic =>
                  by_cases hlbl : lblV.len ≠ 0#64 ∧ lblV.in = 0#64
                  · rw [ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inl hlbl))))] at hrest2
                    exact wpRoInd_group1 (fun _ _ => False) (fun _ _ => by sym => fsteps)
                      (fun _ _ _ hf => False.elim hf)
                  · refine wpRoInd_group1 (fun _ m' => m = m') (fun _ _ => ?_) (fun _ _ _ h => ?_)
                    · by_cases h0 : lblV.len = 0#64
                      · sym => fsteps; tactic => rfl
                      · have : lblV.in ≠ 0#64 := fun h => hlbl ⟨h0, h⟩
                        sym => fsteps; tactic => rfl
                    · cases h; by_cases hhsh : hshV.len ≠ 0#64 ∧ hshV.in = 0#64
                      · rw [ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hhsh)))))] at hrest2
                        exact wpRoInd_group1 (fun _ _ => False) (fun _ _ => by sym => fsteps)
                          (fun _ _ _ hf => False.elim hf)
                      · refine wpRoInd_group1 (fun _ m' => m = m')
                          (fun _ _ => ?_) (fun _ _ _ h => ?_)
                        · by_cases h0 : hshV.len = 0#64
                          · sym => fsteps; tactic => rfl
                          · have : hshV.in ≠ 0#64 := fun h => hhsh ⟨h0, h⟩
                            sym => fsteps; tactic => rfl
                        · cases h; by_cases hsec : secV.len ≠ 0#64 ∧ secV.in = 0#64
                          · rw [ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hsec)))))]
                              at hrest2
                            exact wpRoInd_group1 (fun _ _ => False) (fun _ _ => by sym => fsteps)
                              (fun _ _ _ hf => False.elim hf)
                          · have hnb : ¬ (255 * hlen < outLen.toNat ∨ 249 < lblV.len.toNat ∨
                                255 < hshV.len.toNat ∨ (lblV.len ≠ 0#64 ∧ lblV.in = 0#64) ∨
                                (hshV.len ≠ 0#64 ∧ hshV.in = 0#64) ∨
                                (secV.len ≠ 0#64 ∧ secV.in = 0#64)) :=
                              fun h => h.elim h1 (·.elim h2 (·.elim h3
                                (·.elim hlbl (·.elim hhsh hsec))))
                            rw [ite_eq_right hnb] at hrest2; rcases hrest2 with ⟨rfl, hQ1⟩
                            refine wpRoInd_group1 (fun _ m' => m = m') (fun _ _ => ?_)
                              (fun _ _ _ h => by cases h; sym => fsteps)
                            by_cases h0 : secV.len = 0#64
                            · sym => fsteps; tactic => rfl
                            · have : secV.in ≠ 0#64 := fun h => hsec ⟨h0, h⟩
                              sym => fsteps; tactic => rfl

/-! ## 3. Iterative RFC 8446 §7.1 Expansion Loop -/

private theorem hkdf_mac_unsplit {macPtr : BitVec 64} {prevT info : List UInt8} {ctrB : UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hprev : prevT.length ≤ 48) (hinfo : info.length ≤ 514)
    (hm : (Eq ((prevT ++ info ++ [ctrB]).At (macPtr + BitVec.ofNat 64 (48 - prevT.length))) ⋆
      region macPtr (48 - prevT.length) ⋆
      region (macPtr + 48#64 + BitVec.ofNat 64 info.length + 1#64) (527 - info.length) ⋆ R) m) :
    (region macPtr 48 ⋆ Eq (info.At (macPtr + 48#64)) ⋆
      region (macPtr + 48#64 + BitVec.ofNat 64 info.length) (528 - info.length) ⋆ R) m := by
  let msgOff := 48 - prevT.length
  have hs1 := sep_bytes_split (p := macPtr + BitVec.ofNat 64 msgOff)
    (xs := prevT ++ info) (ys := [ctrB]) (by simp; omega) (by fperm hm)
  have hs2 := sep_bytes_split (p := macPtr + BitVec.ofNat 64 msgOff)
    (xs := prevT) (ys := info) (by omega) (by fperm hs1)
  have hrPrev := bytes_At_to_region (bs := prevT) rfl (by fperm hs2)
  have hrCtr := bytes_At_to_region (bs := [ctrB]) (n := 1) rfl
    (by fperm hrPrev : (Eq ([ctrB].At _) ⋆ _) m)
  have hr48 : region macPtr 48 =
      (region macPtr msgOff ⋆ region (macPtr + BitVec.ofNat 64 msgOff) prevT.length) := by
    simpa [show msgOff + prevT.length = 48 by omega] using
      region_split (a := macPtr) (n1 := msgOff) (n2 := prevT.length) (by omega)
  have hspCtr : region (macPtr + 48#64 + BitVec.ofNat 64 info.length) (528 - info.length) =
      (region (macPtr + 48#64 + BitVec.ofNat 64 info.length) 1 ⋆
        region (macPtr + 48#64 + BitVec.ofNat 64 info.length + 1#64) (527 - info.length)) := by
    simpa [show 1 + (527 - info.length) = 528 - info.length by omega] using
      region_split (a := macPtr + 48#64 + BitVec.ofNat 64 info.length)
        (n1 := 1) (n2 := 527 - info.length) (by omega)
  have hptrInfo : macPtr + BitVec.ofNat 64 msgOff + BitVec.ofNat 64 prevT.length =
      macPtr + 48#64 := by
    rw [BitVec.add_assoc, bv64_add_ofNat (by omega), show msgOff + prevT.length = 48 by omega]
  have hptrCtr : macPtr + BitVec.ofNat 64 msgOff + BitVec.ofNat 64 (prevT ++ info).length =
      macPtr + 48#64 + BitVec.ofNat 64 info.length := by
    rw [List.length_append, ← bv64_add_ofNat (by omega), ← BitVec.add_assoc, hptrInfo]
  rw [hptrInfo, hptrCtr] at hrCtr
  rw [hr48, hspCtr]; fperm hrCtr

private theorem hkdf_exit_reassemble {h : Tls13Hash} {macPtr tbufPtr wsPtr keyPtr out : BitVec 64}
    {secBs lblBs hshBs info : List UInt8} {outLen : BitVec 64} {nBlocks : Nat}
    {R_key R_rest : Mem 64 → Prop} {ml : Mem 64}
    (hinfo : info = CbsCbb.encodeHkdfLabel outLen.toNat lblBs hshBs)
    (hnBlocks : nBlocks = (outLen.toNat + h.digestLen - 1) / h.digestLen)
    (hlblMax : lblBs.length ≤ 249) (hhshMax : hshBs.length ≤ 255)
    (houtMax : outLen.toNat ≤ 255 * h.digestLen)
    (hkeyBack : ∀ mx, R_key mx → region keyPtr 128 mx)
    (hml :
      (Eq ((tls13HkdfLoopState h secBs info outLen.toNat nBlocks).1.At out) ⋆
        region (out + BitVec.ofNat 64
            (tls13HkdfLoopState h secBs info outLen.toNat nBlocks).1.length)
          (outLen.toNat - (tls13HkdfLoopState h secBs info outLen.toNat nBlocks).1.length) ⋆
        region macPtr 48 ⋆ Eq (info.At (macPtr + 48#64)) ⋆
        region (macPtr + 48#64 + BitVec.ofNat 64 info.length) (528 - info.length) ⋆
        (if nBlocks = 0 then region tbufPtr 48
         else Eq ((tls13HkdfLoopState h secBs info outLen.toNat nBlocks).2.At tbufPtr) ⋆
           region (tbufPtr + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen)) ⋆
        region wsPtr 1152 ⋆ R_key ⋆ R_rest) ml) :
    (Eq ((Tls13.hkdfExpandLabel h secBs lblBs hshBs outLen.toNat).At out) ⋆
      region keyPtr 128 ⋆ region tbufPtr 48 ⋆ region wsPtr 1152 ⋆ region macPtr 576 ⋆
      R_rest) ml := by
  have hinfoL : info.length = 10 + lblBs.length + hshBs.length := by
    rw [hinfo]; exact (hkdfLabel_framing_eq outLen.toNat lblBs hshBs).2
  have hst1Out : (tls13HkdfLoopState h secBs info outLen.toNat nBlocks).1 =
      Tls13.hkdfExpandLabel h secBs lblBs hshBs outLen.toNat := by
    rw [hinfo, hnBlocks]; exact tls13HkdfLoopState_eq_hkdfExpand h secBs _ outLen.toNat
  have hst1Eq : (tls13HkdfLoopState h secBs info outLen.toNat nBlocks).1.length = outLen.toNat := by
    rw [hst1Out]; exact Tls13.hkdfExpandLabel_length h secBs lblBs hshBs outLen.toNat houtMax
  have hst2L := tls13HkdfLoopState_snd_length h secBs info outLen.toNat nBlocks
  have hmac576 : region macPtr 576 =
      (region macPtr 48 ⋆ region (macPtr + 48#64) info.length ⋆
        region (macPtr + 48#64 + BitVec.ofNat 64 info.length) (528 - info.length)) := by
    have h1 := region_split (a := macPtr) (n1 := 48) (n2 := 528) (by decide)
    have h2 : region (macPtr + 48#64) 528 =
        (region (macPtr + 48#64) info.length ⋆
          region (macPtr + 48#64 + BitVec.ofNat 64 info.length) (528 - info.length)) := by
      simpa [show info.length + (528 - info.length) = 528 by omega] using
        region_split (a := macPtr + 48#64) (n1 := info.length) (n2 := 528 - info.length) (by omega)
    rw [show (576 : Nat) = 48 + 528 from rfl, h1, h2]
    funext mx; exact propext ⟨fun hx => by fperm hx, fun hx => by fperm hx⟩
  have htb48 : (region tbufPtr 48 ⋆
      (Eq ((tls13HkdfLoopState h secBs info outLen.toNat nBlocks).1.At out) ⋆
        region (out + BitVec.ofNat 64
            (tls13HkdfLoopState h secBs info outLen.toNat nBlocks).1.length)
          (outLen.toNat - (tls13HkdfLoopState h secBs info outLen.toNat nBlocks).1.length) ⋆
        region macPtr 48 ⋆ Eq (info.At (macPtr + 48#64)) ⋆
        region (macPtr + 48#64 + BitVec.ofNat 64 info.length) (528 - info.length) ⋆
        region wsPtr 1152 ⋆ R_key ⋆ R_rest)) ml := by
    by_cases hnb0 : nBlocks = 0
    · subst hnb0; simp only [↓reduceIte] at hml; fperm hml
    · simp only [hnb0, ↓reduceIte] at hml
      have h2d : (tls13HkdfLoopState h secBs info outLen.toNat nBlocks).2.length = h.digestLen := by
        simp [hnb0] at hst2L; exact hst2L
      have hr2 := bytes_At_to_region h2d
        (by fperm hml : (Eq ((tls13HkdfLoopState h secBs info outLen.toNat nBlocks).2.At tbufPtr) ⋆
          _) ml)
      have hsp48 : region tbufPtr 48 =
          (region tbufPtr h.digestLen ⋆
            region (tbufPtr + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen)) := by
        simpa [show h.digestLen + (48 - h.digestLen) = 48 by cases h <;> decide] using
          region_split (a := tbufPtr) (n1 := h.digestLen) (n2 := 48 - h.digestLen)
            (by cases h <;> decide)
      rw [hsp48]; fperm hr2
  have hinfoR := bytes_At_to_region (bs := info) rfl
    (by fperm htb48 : (Eq (info.At (macPtr + 48#64)) ⋆ _) ml)
  have hkeyM : (region keyPtr 128 ⋆
      (region macPtr 576 ⋆ region tbufPtr 48 ⋆ region wsPtr 1152 ⋆
        Eq ((Tls13.hkdfExpandLabel h secBs lblBs hshBs outLen.toNat).At out) ⋆ R_rest)) ml := by
    refine sep_mono hkeyBack ?_
    rw [hst1Eq, Nat.sub_self, region_zero_eq_emp, hst1Out] at hinfoR
    rw [hmac576]; fperm hinfoR
  fperm hkeyM

private theorem hkdf_nblocks_le_255 (h : Tls13Hash) (outLen : Nat)
    (hout : outLen ≤ 255 * h.digestLen) : (outLen + h.digestLen - 1) / h.digestLen ≤ 255 := by
  cases h <;> simp [Tls13Hash.digestLen] at hout ⊢ <;> omega

private theorem hkdf_idx_lt_nblocks (h : Tls13Hash) (outLen idx : Nat)
    (hlt : min (h.digestLen * idx) outLen < outLen) :
    idx < (outLen + h.digestLen - 1) / h.digestLen := by
  cases h <;> simp [Tls13Hash.digestLen] at hlt ⊢ <;> omega

private theorem hkdf_idx_eq_nblocks (h : Tls13Hash) (outLen idx : Nat)
    (hle : idx ≤ (outLen + h.digestLen - 1) / h.digestLen)
    (hge : ¬ min (h.digestLen * idx) outLen < outLen) :
    idx = (outLen + h.digestLen - 1) / h.digestLen := by
  cases h <;> simp [Tls13Hash.digestLen] at hle hge ⊢ <;> omega

private theorem hkdf_done_next (h : Tls13Hash) (outLen idx : Nat)
    (hlt : h.digestLen * idx < outLen) (hout : outLen < 2 ^ 64) :
    BitVec.ofNat 64 (min (h.digestLen * idx) outLen) +
      BitVec.ofNat 64 (min h.digestLen (outLen - h.digestLen * idx)) =
    BitVec.ofNat 64 (min (h.digestLen * (idx + 1)) outLen) := by
  rw [bv64_add_ofNat (by omega)]; congr 1
  cases h <;> simp [Tls13Hash.digestLen] at hlt ⊢ <;> omega

private theorem hkdf_ctr_next (idx : Nat) (h : idx ≤ 255) :
    BitVec.ofNat 32 (idx + 1) + (1 : BitVec 32) = BitVec.ofNat 32 (idx + 1 + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt (by omega : idx + 1 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : idx + 2 < 2 ^ 32)]

private theorem hkdf_step_reassemble {h : Tls13Hash} {out tbufPtr : BitVec 64}
    {secBs info : List UInt8} {outLen idx : Nat} {R_tail : Mem 64 → Prop} {m : Mem 64}
    (hle : idx ≤ (outLen + h.digestLen - 1) / h.digestLen)
    (hlt : h.digestLen * idx < outLen) (hout : outLen < 2 ^ 64)
    (hm :
      (Eq (((h.hmac secBs ((tls13HkdfLoopState h secBs info outLen idx).2 ++ info ++
            [UInt8.ofNat (idx + 1)])).take
          (min h.digestLen (outLen - (tls13HkdfLoopState h secBs info outLen idx).1.length))).At
          (out + BitVec.ofNat 64 (tls13HkdfLoopState h secBs info outLen idx).1.length)) ⋆
        Eq (((h.hmac secBs ((tls13HkdfLoopState h secBs info outLen idx).2 ++ info ++
            [UInt8.ofNat (idx + 1)])).take
          (min h.digestLen (outLen - (tls13HkdfLoopState h secBs info outLen idx).1.length))).At
          tbufPtr) ⋆
        Eq (((h.hmac secBs ((tls13HkdfLoopState h secBs info outLen idx).2 ++ info ++
            [UInt8.ofNat (idx + 1)])).drop
          (min h.digestLen (outLen - (tls13HkdfLoopState h secBs info outLen idx).1.length))).At
          (tbufPtr + BitVec.ofNat 64 ((h.hmac secBs ((tls13HkdfLoopState h secBs info outLen idx).2
            ++ info ++ [UInt8.ofNat (idx + 1)])).take (min h.digestLen
              (outLen - (tls13HkdfLoopState h secBs info outLen idx).1.length))).length)) ⋆
        Eq ((tls13HkdfLoopState h secBs info outLen idx).1.At out) ⋆
        region (out + BitVec.ofNat 64 ((tls13HkdfLoopState h secBs info outLen idx).1.length +
            min h.digestLen (outLen - (tls13HkdfLoopState h secBs info outLen idx).1.length)))
          (outLen - ((tls13HkdfLoopState h secBs info outLen idx).1.length +
            min h.digestLen (outLen - (tls13HkdfLoopState h secBs info outLen idx).1.length))) ⋆
        R_tail) m) :
    (Eq ((tls13HkdfLoopState h secBs info outLen (idx + 1)).1.At out) ⋆
      region (out + BitVec.ofNat 64 (tls13HkdfLoopState h secBs info outLen (idx + 1)).1.length)
        (outLen - (tls13HkdfLoopState h secBs info outLen (idx + 1)).1.length) ⋆
      Eq ((tls13HkdfLoopState h secBs info outLen (idx + 1)).2.At tbufPtr) ⋆ R_tail) m := by
  let st := tls13HkdfLoopState h secBs info outLen idx
  let ti := h.hmac secBs (st.2 ++ info ++ [UInt8.ofNat (idx + 1)])
  let takeN := min h.digestLen (outLen - st.1.length)
  have hst1L : st.1.length = h.digestLen * idx := by
    rw [tls13HkdfLoopState_fst_length h secBs info outLen idx hle, Nat.min_eq_left (by omega)]
  have htiL : ti.length = h.digestLen := h.hmac_length _ _
  have htkL : (ti.take takeN).length = takeN := List.length_take_of_le (by omega)
  have hm_ti := sep_bytes_merge (p := tbufPtr) (xs := ti.take takeN) (ys := ti.drop takeN)
    (by rw [htkL, List.length_drop, htiL]; cases h <;> simp [Tls13Hash.digestLen] <;> omega)
    (by fperm hm)
  rw [List.take_append_drop] at hm_ti
  have hm_out := sep_bytes_merge (p := out) (xs := st.1) (ys := ti.take takeN)
    (by rw [htkL]; omega) (by fperm hm_ti)
  have hstep := tls13HkdfLoopState_succ h secBs info outLen idx
  have hst1' : (tls13HkdfLoopState h secBs info outLen (idx + 1)).1 = st.1 ++ ti.take takeN := by
    rw [hstep]; dsimp only [st, ti, takeN]; rw [hst1L]
  have hst2' : (tls13HkdfLoopState h secBs info outLen (idx + 1)).2 = ti := by rw [hstep]
  rw [hst1', hst2', List.length_append, htkL]; fperm hm_out

private theorem hkdf_bv64_ult_true {a : Nat} {b : BitVec 64} (hlt : a < b.toNat) :
    BitVec.ult (BitVec.ofNat 64 a) b = true := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
    decide_eq_true_eq]; exact hlt

private theorem hkdf_bv64_ult_false {a : Nat} {b : BitVec 64} (hge : b.toNat ≤ a)
    (ha : a < 2 ^ 64) : BitVec.ult (BitVec.ofNat 64 a) b = false := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, decide_eq_false_iff_not]; omega

private theorem hkdf_take_branch {J : Cont [i64]} {m : Mem 64} {rem hlen : Nat}
    (hrem : rem < 2 ^ 64) (hh : hlen < 2 ^ 64)
    (hTk : ∀ xs m', xs = (BitVec.ofNat 64 (min hlen rem), ()) ∧ m' = m → J xs m') :
    (BitVec.ult (BitVec.ofNat 64 rem) (BitVec.ofNat 64 hlen) = true →
      J (BitVec.ofNat 64 rem, ()) m) ∧
    (BitVec.ult (BitVec.ofNat 64 rem) (BitVec.ofNat 64 hlen) = false →
      J (BitVec.ofNat 64 hlen, ()) m) := by
  by_cases hlt : rem < hlen
  · have hu : BitVec.ult (BitVec.ofNat 64 rem) (BitVec.ofNat 64 hlen) = true := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem, Nat.mod_eq_of_lt hh,
        decide_eq_true_eq]; exact hlt
    rw [hu]; exact ⟨fun _ => hTk _ _ ⟨by rw [Nat.min_eq_right (by omega)], rfl⟩,
      fun h0 => absurd h0 (by decide)⟩
  · have hu : BitVec.ult (BitVec.ofNat 64 rem) (BitVec.ofNat 64 hlen) = false := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem, Nat.mod_eq_of_lt hh,
        decide_eq_false_iff_not]; omega
    rw [hu]; exact ⟨fun h1 => absurd h1 (by decide),
      fun _ => hTk _ _ ⟨by rw [Nat.min_eq_left (by omega)], rfl⟩⟩

private theorem hkdf_ctr_merge {macPtr : BitVec 64} {prevT info : List UInt8} {ctr : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hp : prevT.length ≤ 48) (hi : info.length ≤ 514)
    (hc : ctr ≤ 255)
    (hm : (Eq ((prevT ++ info).At (macPtr + BitVec.ofNat 64 (48 - prevT.length))) ⋆
      cell (t := i8) (macPtr + (48#64 + BitVec.ofNat 64 info.length))
        (BitVec.setWidth 8 (BitVec.ofNat 32 ctr &&& 255#32)) ⋆ R) m) :
    (Eq ((prevT ++ info ++ [UInt8.ofNat ctr]).At
      (macPtr + BitVec.ofNat 64 (48 - prevT.length))) ⋆ R) m := by
  have hctrCell : cell (t := i8) (macPtr + (48#64 + BitVec.ofNat 64 info.length))
        (BitVec.setWidth 8 (BitVec.ofNat 32 ctr &&& 255#32)) =
      Eq ([UInt8.ofNat ctr].At (macPtr + 48#64 + BitVec.ofNat 64 info.length)) := by
    rw [BitVec.add_assoc, byte_At_eq_cell_i8]; congr 1
    rw [← hkdf_u8_ctr ctr hc]; apply BitVec.eq_of_toNat_eq; simp
  rw [hctrCell] at hm
  refine sep_bytes_merge (p := macPtr + BitVec.ofNat 64 (48 - prevT.length))
    (xs := prevT ++ info) (ys := [UInt8.ofNat ctr]) (by simp; omega) ?_
  rw [List.length_append, BitVec.add_assoc,
    show BitVec.ofNat 64 (48 - prevT.length) + BitVec.ofNat 64 (prevT.length + info.length) =
      48#64 + BitVec.ofNat 64 info.length from by
        rw [bv64_add_ofNat (by omega), show 48 - prevT.length + (prevT.length + info.length) =
          48 + info.length by omega, ← bv64_add_ofNat (by omega)],
    ← BitVec.add_assoc]
  fperm hm

private theorem hkdf_frame_of_secKey {ro : RoState}
    {macPtr tbufPtr wsPtr keyPtr out secPtr : BitVec 64}
    {hlen msgOff infoLen outLen st1Len : Nat} {secBs msgBs st1Bs : List UInt8}
    {R_key R_rest : Mem 64 → Prop} {m : Mem 64}
    (hh : hlen ≤ 48) (hmsg : msgOff + msgBs.length = 48 + infoLen + 1) (hi : infoLen ≤ 514)
    (hst1 : st1Bs.length = st1Len) (hst1Le : st1Len ≤ outLen) (hout : outLen < 2 ^ 64)
    (hkeyBack : ∀ mx, R_key mx → region keyPtr 128 mx)
    (hSecKey :
      (∀ mr, (R_key ⋆ R_rest) mr → ∃ R', (Eq (secBs.At secPtr) ⋆ R') mr) ∨
      ((∃ R_ro, (Eq (secBs.At secPtr) ⋆ R_ro) ro.mem) ∧
        ∀ ml, (region out outLen ⋆ region macPtr 576 ⋆ region tbufPtr 48 ⋆ region wsPtr 1152 ⋆
          region keyPtr 128 ⋆ R_rest) ml → ml.inter ro.mem = ∅))
    (hm : (region tbufPtr hlen ⋆ Eq (msgBs.At (macPtr + BitVec.ofNat 64 msgOff)) ⋆
      region wsPtr 1152 ⋆
      (region macPtr msgOff ⋆
        region (macPtr + 48#64 + BitVec.ofNat 64 infoLen + 1#64) (527 - infoLen) ⋆
        region (tbufPtr + BitVec.ofNat 64 hlen) (48 - hlen) ⋆
        Eq (st1Bs.At out) ⋆
        region (out + BitVec.ofNat 64 st1Len) (outLen - st1Len) ⋆
        (R_key ⋆ R_rest))) m) :
    FrameBytesReadable ro m
      (region macPtr msgOff ⋆
        region (macPtr + 48#64 + BitVec.ofNat 64 infoLen + 1#64) (527 - infoLen) ⋆
        region (tbufPtr + BitVec.ofNat 64 hlen) (48 - hlen) ⋆
        Eq (st1Bs.At out) ⋆
        region (out + BitVec.ofNat 64 st1Len) (outLen - st1Len) ⋆
        (R_key ⋆ R_rest)) secPtr secBs := by
  rcases hSecKey with hram | ⟨hro, hdisj⟩
  · left; intro mr hmr
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp
      (by fperm hmr : ((region macPtr msgOff ⋆
        region (macPtr + 48#64 + BitVec.ofNat 64 infoLen + 1#64) (527 - infoLen) ⋆
        region (tbufPtr + BitVec.ofNat 64 hlen) (48 - hlen) ⋆
        Eq (st1Bs.At out) ⋆
        region (out + BitVec.ofNat 64 st1Len) (outLen - st1Len)) ⋆ (R_key ⋆ R_rest)) mr)
    obtain ⟨R', hR'⟩ := hram m2 h2
    have hj := sep_iff.mpr ⟨m1, m2, hu, hd, h1, hR'⟩
    exact ⟨_, by fperm hj⟩
  · right; refine ⟨hdisj m ?_, hro⟩
    have hrOut : region out outLen =
        (region out st1Len ⋆ region (out + BitVec.ofNat 64 st1Len) (outLen - st1Len)) :=
      region_split_eq (by omega) (by omega)
    have hrTb : region tbufPtr 48 =
        (region tbufPtr hlen ⋆ region (tbufPtr + BitVec.ofNat 64 hlen) (48 - hlen)) :=
      region_split_eq (by omega) (by decide)
    have hrMac : region macPtr 576 =
        (region macPtr msgOff ⋆ region (macPtr + BitVec.ofNat 64 msgOff) msgBs.length ⋆
          region (macPtr + 48#64 + BitVec.ofNat 64 infoLen + 1#64) (527 - infoLen)) := by
      have h1 := region_split_eq (a := macPtr) (n := 576) (n1 := msgOff)
        (n2 := 576 - msgOff) (by omega) (by decide)
      have h2 := region_split_eq (a := macPtr + BitVec.ofNat 64 msgOff)
        (n := 576 - msgOff) (n1 := msgBs.length) (n2 := 527 - infoLen) (by omega) (by omega)
      have hptr : macPtr + BitVec.ofNat 64 msgOff + BitVec.ofNat 64 msgBs.length =
          macPtr + 48#64 + BitVec.ofNat 64 infoLen + 1#64 := by
        rw [BitVec.add_assoc, bv64_add_ofNat (by omega), hmsg,
          BitVec.add_assoc, BitVec.add_assoc, bv64_add_ofNat (by omega),
          bv64_add_ofNat (by omega)]
        congr 1
      rw [hptr] at h2; rw [h1, h2]
      funext mx; exact propext ⟨fun hx => by fperm hx, fun hx => by fperm hx⟩
    have h1 := bytes_At_to_region hst1 (by fperm hm : (Eq (st1Bs.At out) ⋆ _) m)
    have h2 := bytes_At_to_region (bs := msgBs) rfl
      (by fperm h1 : (Eq (msgBs.At (macPtr + BitVec.ofNat 64 msgOff)) ⋆ _) m)
    have h3 := sep_mono hkeyBack (by fperm h2 : (R_key ⋆ _) m)
    rw [hrOut, hrTb, hrMac]; fperm h3

private theorem bv64_sext0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := rfl

private c0_subexpr! hkdfLoopSub from bssl_tls13_hkdf_expand_label_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, body 0, to_group, body 0,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, body 0, to_group, body 0, to_group, body 0,
   to_jnz, jnzF,
   to_stackalloc, stackBody, to_group, body 0, to_jnz, jnzF,
   to_group, body 0, to_group, body 0,
   to_stackalloc, stackBody, to_group, body 0,
   to_stackalloc, stackBody, to_stackalloc, stackBody,
   to_group, body 0, to_jnz, jnzF]

private theorem hkdf_while_loop_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hCopy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hHmac256 : Γ.Has "hmac_sha256" (hmacSha256RoSpec ro))
    (hHmac384 : Γ.Has "hmac_sha384" (hmacSha384RoSpec ro))
    (h : Tls13Hash) (out outLen secret macPtr infoLen keyPtr secPtr tbufPtr wsPtr : BitVec 64)
    (secBs lblBs hshBs : List UInt8) (R_key R_tail : Mem 64 → Prop)
    (done_ws : Cont [i32]) (m_w0 : Mem 64) (Q : Post [i32]) (X : XPost)
    (houtMax : outLen.toNat ≤ 255 * h.digestLen)
    (hlblMax : lblBs.length ≤ 249) (hhshMax : hshBs.length ≤ 255)
    (hsecMax : secBs.length < maxHashMsgBytes h)
    (hinfoLen : infoLen = BitVec.ofNat 64 (CbsCbb.encodeHkdfLabel outLen.toNat lblBs hshBs).length)
    (hkeyBack : ∀ mx, R_key mx → region keyPtr 128 mx)
    (hSecKey :
      (∀ mr, (R_key ⋆ (cell64 (secret + 8#64) (BitVec.ofNat 64 secBs.length) ⋆ R_tail)) mr →
        ∃ R', (Eq (secBs.At secPtr) ⋆ R') mr) ∨
      ((∃ R_ro, (Eq (secBs.At secPtr) ⋆ R_ro) ro.mem) ∧
        ∀ ml, (region out outLen.toNat ⋆ region macPtr 576 ⋆ region tbufPtr 48 ⋆
          region wsPtr 1152 ⋆ region keyPtr 128 ⋆
          (cell64 (secret + 8#64) (BitVec.ofNat 64 secBs.length) ⋆ R_tail)) ml →
          ml.inter ro.mem = ∅))
    (hm_w0 :
      (region wsPtr 1152 ⋆ region tbufPtr 48 ⋆ R_key ⋆
        region macPtr 48 ⋆
        Eq ((CbsCbb.encodeHkdfLabel outLen.toNat lblBs hshBs).At (macPtr + 48#64)) ⋆
        region (macPtr + 48#64 + BitVec.ofNat 64
            (CbsCbb.encodeHkdfLabel outLen.toNat lblBs hshBs).length)
          (528 - (CbsCbb.encodeHkdfLabel outLen.toNat lblBs hshBs).length) ⋆
        region out outLen.toNat ⋆ cell64 (secret + 8#64) (BitVec.ofNat 64 secBs.length) ⋆ R_tail)
        m_w0)
    (hdone : ∀ m_z, (region wsPtr 1152 ⋆ (region tbufPtr 48 ⋆ (region keyPtr 128 ⋆
      (region macPtr 576 ⋆ (Eq ((Tls13.hkdfExpandLabel h secBs lblBs hshBs outLen.toNat).At out) ⋆
        cell64 (secret + 8#64) (BitVec.ofNat 64 secBs.length) ⋆ R_tail)))))
      m_z → done_ws (1#32, ()) m_z) :
    wpRoInd ro Γ Ψ Q X (hkdfLoopSub out outLen secret (BitVec.ofNat 64 h.digestLen) macPtr infoLen
      keyPtr secPtr tbufPtr wsPtr done_ws) m_w0 := by
  subst hinfoLen
  let info := CbsCbb.encodeHkdfLabel outLen.toNat lblBs hshBs
  have hinfoL : info.length = 10 + lblBs.length + hshBs.length :=
    (hkdfLabel_framing_eq outLen.toNat lblBs hshBs).2
  have hsecLt64 : secBs.length < 2 ^ 64 := by
    cases h <;> simp [maxHashMsgBytes, HmacHkdf.maxMsgBytes] at hsecMax <;> omega
  have hslN : (BitVec.ofNat 64 secBs.length).toNat = secBs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsecLt64]
  let R_rest : Mem 64 → Prop := cell64 (secret + 8#64) (BitVec.ofNat 64 secBs.length) ⋆ R_tail
  let R_loop : Mem 64 → Prop := R_key ⋆ R_rest
  dsimp only [hkdfLoopSub]
  refine wpRoInd_group1 (ts := [i64, i32, i32])
    (fun xs ml => xs.2.2.1 = 1#32 ∧
      (Eq ((Tls13.hkdfExpandLabel h secBs lblBs hshBs outLen.toNat).At out) ⋆
        region keyPtr 128 ⋆ region tbufPtr 48 ⋆ region wsPtr 1152 ⋆ region macPtr 576 ⋆
        R_rest) ml)
    (fun _ hAfter => ?_) (fun _ xs m_end ⟨hok1, hm_end⟩ => ?_)
  · let nBlocks := (outLen.toNat + h.digestLen - 1) / h.digestLen
    have hnBlocksMax := hkdf_nblocks_le_255 h outLen.toNat houtMax
    refine wpRoInd_while_record_mem (α := Nat)
      (fun idx => (BitVec.ofNat 64 (min (h.digestLen * idx) outLen.toNat),
        BitVec.ofNat 32 (idx + 1), ()))
      (fun idx => nBlocks - idx)
      (fun idx ml => idx ≤ nBlocks ∧
        let st := tls13HkdfLoopState h secBs info outLen.toNat idx
        (Eq (st.1.At out) ⋆
          region (out + BitVec.ofNat 64 st.1.length) (outLen.toNat - st.1.length) ⋆
          region macPtr 48 ⋆ Eq (info.At (macPtr + 48#64)) ⋆
          region (macPtr + 48#64 + BitVec.ofNat 64 info.length) (528 - info.length) ⋆
          (if idx = 0 then region tbufPtr 48
           else Eq (st.2.At tbufPtr) ⋆
             region (tbufPtr + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen)) ⋆
          region wsPtr 1152 ⋆ R_loop) ml)
      (fun _ hLoop => by
        refine hLoop 0 m_w0 ⟨Nat.zero_le _, ?_⟩
        simp only [tls13HkdfLoopState_zero, List.length_nil, Nat.sub_zero, eq_nil_At_eq_emp,
          BitVec.add_zero, ↓reduceIte]
        dsimp only [R_loop, R_rest]; fperm hm_w0)
      (fun _ idx ml ⟨hidxLe, hml⟩ ih => ?_)
    by_cases hdoneLt : min (h.digestLen * idx) outLen.toNat < outLen.toNat
    · let st := tls13HkdfLoopState h secBs info outLen.toNat idx
      have hst1L := tls13HkdfLoopState_fst_length h secBs info outLen.toNat idx hidxLe
      have hst2L := tls13HkdfLoopState_snd_length h secBs info outLen.toNat idx
      have hidxLt := hkdf_idx_lt_nblocks h outLen.toNat idx hdoneLt
      have hdoneEq : min (h.digestLen * idx) outLen.toNat = h.digestLen * idx :=
        Nat.min_eq_left (by omega)
      have hst1Eq : st.1.length = h.digestLen * idx := by rw [hst1L, hdoneEq]
      dsimp only [Blocks.get, wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
        CmpOp.evalBits, i64]
      refine ⟨fun _ => ?_, fun hge => by
        dsimp only [Arg.val, liftCmp, CmpOp.evalBits, i64] at hge
        exact absurd (hkdf_bv64_ult_true hdoneLt) (by rw [hge]; decide)⟩
      let msgOff := 48 - st.2.length
      let msgLen := st.2.length + info.length + 1
      refine wpRoInd_group1 (ts := [i64, i64])
        (fun xs m_m => xs = (macPtr + BitVec.ofNat 64 msgOff, BitVec.ofNat 64 msgLen, ()) ∧
          (region macPtr msgOff ⋆ Eq ((st.2 ++ info).At (macPtr + BitVec.ofNat 64 msgOff)) ⋆
            region (macPtr + 48#64 + BitVec.ofNat 64 info.length) (528 - info.length) ⋆
            region tbufPtr h.digestLen ⋆
            region (tbufPtr + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen) ⋆ Eq (st.1.At out) ⋆
            region (out + BitVec.ofNat 64 st.1.length) (outLen.toNat - st.1.length) ⋆
            region wsPtr 1152 ⋆ R_loop) m_m)
        (fun _ _ => ?_) (fun _ _ m_m ⟨hmsgXs, hm_m⟩ => ?_)
      · by_cases hi0 : idx = 0
        · subst hi0
          have hst2Nil : st.2 = [] := List.eq_nil_of_length_eq_zero (by simpa using hst2L)
          have hspTb := region_split_eq (a := tbufPtr) (n := 48) (n1 := h.digestLen)
            (n2 := 48 - h.digestLen) (by cases h <;> decide) (by decide)
          simp only [↓reduceIte, hspTb] at hml
          sym => fsteps_nogrp; tactic =>
            refine ⟨by dsimp only [lift2, msgOff, msgLen, info]
                       simp only [hst2Nil, List.length_nil, Nat.sub_zero, Nat.zero_add]
                       rw [show (1 : BitVec 64) = 1#64 from rfl,
                         bv64_add_ofNat
                           (a := (CbsCbb.encodeHkdfLabel outLen.toNat lblBs hshBs).length) (b := 1)
                           (by change info.length + 1 < 2 ^ 64; omega)]; rfl,
              by simp only [msgOff, hst2Nil, List.length_nil, Nat.sub_zero, List.nil_append]
                 fperm hml⟩
        · have hst2D : st.2.length = h.digestLen := by simp [hi0] at hst2L; exact hst2L
          simp only [hi0, ↓reduceIte] at hml
          have hspMac48 := region_split_eq (a := macPtr) (n := 48) (n1 := 48 - h.digestLen)
            (n2 := h.digestLen) (by cases h <;> decide) (by decide)
          rw [hspMac48] at hml
          have hltCtr : (1#32 : BitVec 32).ult (BitVec.ofNat 32 (idx + 1)) = true := by
            simp only [BitVec.ult, BitVec.toNat_ofNat, show (1#32 : BitVec 32).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega : idx + 1 < 2 ^ 32), decide_eq_true_eq]; omega
          sym => fsteps_nogrp; tactic =>
            have hsub48 : (48 : BitVec 64) - BitVec.ofNat 64 h.digestLen =
                BitVec.ofNat 64 (48 - h.digestLen) :=
              bv64_sub_ofNat (by cases h <;> decide) (by decide)
            refine wpRoInd_memcpy_ram (srcBs := st.2) hCopy
              (by dsimp [Arg.val]; rw [hst2D]; cases h <;> decide)
              (by dsimp only [Arg.val]; rw [hst2D, hsub48, bv64_sext0, BitVec.add_zero]; fperm hml)
              fun m_cp hm_cp => ?_
            dsimp only [Arg.val] at hm_cp; rw [hsub48, bv64_sext0, BitVec.add_zero] at hm_cp
            have hm_cm := sep_bytes_merge (p := macPtr + BitVec.ofNat 64 (48 - h.digestLen))
              (xs := st.2) (ys := info)
              (by rw [hst2D]; cases h <;> simp [Tls13Hash.digestLen] <;> omega)
              (by rw [hst2D, BitVec.add_assoc, bv64_add_ofNat (by cases h <;> decide),
                show 48 - h.digestLen + h.digestLen = 48 by cases h <;> decide]; fperm hm_cp)
            have hrTb := bytes_At_to_region hst2D
              (by fperm hm_cm : (Eq (st.2.At tbufPtr) ⋆ _) m_cp)
            sym => fsteps_nogrp; tactic =>
              refine ⟨by dsimp only [msgOff, msgLen, info]
                         rw [hst2D, hsub48, show (1 : BitVec 64) = 1#64 from rfl,
                           bv64_add_ofNat (a := h.digestLen)
                             (b := (CbsCbb.encodeHkdfLabel outLen.toNat lblBs hshBs).length)
                             (by change h.digestLen + info.length < 2 ^ 64
                                 cases h <;> simp [Tls13Hash.digestLen] <;> omega),
                           bv64_add_ofNat
                             (a := h.digestLen +
                               (CbsCbb.encodeHkdfLabel outLen.toNat lblBs hshBs).length) (b := 1)
                             (by change h.digestLen + info.length + 1 < 2 ^ 64
                                 cases h <;> simp [Tls13Hash.digestLen] <;> omega)],
                by simp only [msgOff, hst2D]; fperm hrTb⟩
      · cases hmsgXs
        have hspCtr := region_split_eq (a := macPtr + 48#64 + BitVec.ofNat 64 info.length)
          (n := 528 - info.length) (n1 := 1) (n2 := 527 - info.length) (by omega) (by omega)
        rw [hspCtr] at hm_m
        have hcC := sep_mono (fun _ hf => region_to_cell_bits (b := 1) hf)
          (by fperm hm_m : (region (macPtr + 48#64 + BitVec.ofNat 64 info.length) 1 ⋆ _) m_m)
        rw [sep_ex_l] at hcC; obtain ⟨_, hcC⟩ := hcC
        sym => fstep; fstep; fstep; fstep; fstep; tactic =>
          rename_i m_ct _ hm_ct
          have hst2Le48 : st.2.length ≤ 48 := by
            rw [hst2L]; by_cases h0 : idx = 0 <;> simp [h0] <;> cases h <;> decide
          have hm_msg := hkdf_ctr_merge (prevT := st.2) (info := info) (ctr := idx + 1)
            hst2Le48 (by omega) (by omega) (by rw [← BitVec.add_assoc]; fperm hm_ct)
          let msgBs := st.2 ++ info ++ [UInt8.ofNat (idx + 1)]
          have hmsgBsL : msgBs.length = msgLen := by simp [msgBs, msgLen]; omega
          let ti := h.hmac secBs msgBs
          have htiL : ti.length = h.digestLen := h.hmac_length _ _
          have hm_pre : (region tbufPtr h.digestLen ⋆
              Eq (msgBs.At (macPtr + BitVec.ofNat 64 msgOff)) ⋆ region wsPtr 1152 ⋆
              (region macPtr msgOff ⋆
                region (macPtr + 48#64 + BitVec.ofNat 64 info.length + 1#64) (527 - info.length) ⋆
                region (tbufPtr + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen) ⋆
                Eq (st.1.At out) ⋆
                region (out + BitVec.ofNat 64 st.1.length) (outLen.toNat - st.1.length) ⋆
                (R_key ⋆ R_rest))) m_ct := by dsimp only [R_loop] at hm_msg; fperm hm_msg
          have hKeyF := hkdf_frame_of_secKey (by cases h <;> decide)
            (by dsimp only [msgOff]; rw [hmsgBsL]; dsimp only [msgLen]; omega)
            (by omega) rfl (by omega) outLen.isLt hkeyBack hSecKey hm_pre
          refine wpRoInd_group1 (ts := [i64])
            (fun xs m_hm => xs = (1#64, ()) ∧
              (Eq (ti.At tbufPtr) ⋆
                region (tbufPtr + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen) ⋆
                Eq (msgBs.At (macPtr + BitVec.ofNat 64 msgOff)) ⋆ region macPtr msgOff ⋆
                region (macPtr + 48#64 + BitVec.ofNat 64 info.length + 1#64) (527 - info.length) ⋆
                region wsPtr 1152 ⋆ Eq (st.1.At out) ⋆
                region (out + BitVec.ofNat 64 st.1.length) (outLen.toNat - st.1.length) ⋆
                R_loop) m_hm)
            (fun _ hRc => ?_) (fun _ _ m_hm ⟨hrc1, hm_hm⟩ => ?_)
          · dsimp only [R_loop, R_rest] at hm_msg
            cases h with
            | sha256 =>
              dsimp only [Tls13Hash.digestLen, maxHashMsgBytes] at hm_msg hm_pre hKeyF hsecMax ⊢
              sym => fsteps_nogrp; tactic =>
                refine wpRoInd_hmac256_ro_call (keyBs := secBs) (msgBs := msgBs) hHmac256
                  (by dsimp [Arg.val]; omega)
                  (by dsimp [Arg.val]; rw [BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by dsimp [msgLen]; omega), hmsgBsL])
                  (by dsimp [Arg.val]; omega)
                  (by dsimp [Arg.val]; rw [BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by dsimp [msgLen]; omega)]
                      dsimp only [msgLen]; unfold HmacHkdf.maxMsgBytes; omega)
                  (by dsimp only [Arg.val]; rw [bv64_sext0, BitVec.add_zero, BitVec.add_zero]
                      exact hm_pre)
                  hKeyF fun m_h hm_h => ?_
                dsimp only [Arg.val] at hm_h
                rw [bv64_sext0, BitVec.add_zero, BitVec.add_zero] at hm_h
                exact hRc (1#64, ()) m_h ⟨rfl, by dsimp only [R_loop]; fperm hm_h⟩
            | sha384 =>
              dsimp only [Tls13Hash.digestLen, maxHashMsgBytes] at hm_msg hm_pre hKeyF hsecMax ⊢
              sym => fsteps_nogrp; tactic =>
                refine wpRoInd_hmac384_ro_call (keyBs := secBs) (msgBs := msgBs) hHmac384
                  (by dsimp [Arg.val]; omega)
                  (by dsimp [Arg.val]; rw [BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by dsimp [msgLen]; omega), hmsgBsL])
                  (by dsimp [Arg.val]; unfold Sha512.maxMsgBytes; omega)
                  (by dsimp [Arg.val]; rw [BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by dsimp [msgLen]; omega)]
                      dsimp only [msgLen]; unfold Sha512.maxMsgBytes; omega)
                  (by dsimp only [Arg.val]; rw [bv64_sext0, BitVec.add_zero, BitVec.add_zero]
                      exact hm_pre)
                  hKeyF fun m_h hm_h => ?_
                dsimp only [Arg.val] at hm_h
                rw [bv64_sext0, BitVec.add_zero, BitVec.add_zero] at hm_h
                exact hRc (1#64, ()) m_h ⟨rfl, by dsimp only [R_loop]; fperm hm_h⟩
          · cases hrc1
            let takeN := min h.digestLen (outLen.toNat - st.1.length)
            have hsubRem : outLen - BitVec.ofNat 64 (min (h.digestLen * idx) outLen.toNat) =
                BitVec.ofNat 64 (outLen.toNat - st.1.length) := by
              rw [hst1L]; apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_sub_of_le (by
                rw [BitVec.le_def]
                simp [Nat.mod_eq_of_lt (by omega : min (h.digestLen * idx) outLen.toNat < 2 ^ 64)]
                omega)]
              simp [Nat.mod_eq_of_lt (by omega : min (h.digestLen * idx) outLen.toNat < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega :
                  outLen.toNat - min (h.digestLen * idx) outLen.toNat < 2 ^ 64)]
            have hm_macBack := hkdf_mac_unsplit (macPtr := macPtr) (prevT := st.2) (info := info)
              (ctrB := UInt8.ofNat (idx + 1)) hst2Le48 (by omega) (by fperm hm_hm)
            sym => fstep; fstep; fstep; tactic =>
              refine wpRoInd_group1 (ts := [i64])
                (fun xs ml => xs = (BitVec.ofNat 64 takeN, ()) ∧ ml = m_hm)
                (fun _ hTk => by
                  dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
                    CmpOp.evalBits, i64]
                  rw [hsubRem]; exact hkdf_take_branch (by omega) (by cases h <;> decide) hTk)
                (fun _ _ _ ⟨htkEq, hmeq⟩ => ?_)
              cases htkEq; cases hmeq
              have hspOut := region_split_eq (a := out + BitVec.ofNat 64 st.1.length)
                (n := outLen.toNat - st.1.length) (n1 := takeN)
                (n2 := outLen.toNat - (st.1.length + takeN)) (by omega) (by omega)
              rw [BitVec.add_assoc, bv64_add_ofNat (by omega)] at hspOut; rw [hspOut] at hm_macBack
              have hm_tiSp := sep_bytes_split (p := tbufPtr) (xs := ti.take takeN)
                (ys := ti.drop takeN)
                (by rw [List.length_take_of_le (by omega), List.length_drop, htiL]
                    cases h <;> simp [Tls13Hash.digestLen] <;> omega)
                (by rw [List.take_append_drop]; fperm hm_macBack)
              sym => fsteps_nogrp; tactic =>
                refine wpRoInd_memcpy_ram (srcBs := ti.take takeN) hCopy
                  (by dsimp [Arg.val]; rw [List.length_take_of_le (by omega), BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega)])
                  (by dsimp only [Arg.val]
                      rw [List.length_take_of_le (by omega), ← hst1L, bv64_sext0, BitVec.add_zero]
                      fperm hm_tiSp)
                  fun m_nxt hm_nxt => ?_
                dsimp only [Arg.val] at hm_nxt; rw [← hst1L, bv64_sext0, BitVec.add_zero] at hm_nxt
                have hm_nxt' := hkdf_step_reassemble (out := out) (tbufPtr := tbufPtr)
                  (secBs := secBs) (info := info) hidxLe (by omega) outLen.isLt
                  (by dsimp only [takeN, ti, msgBs, st] at hm_nxt; fperm hm_nxt)
                have hdoneNxt : BitVec.ofNat 64 (min (h.digestLen * idx) outLen.toNat) +
                    BitVec.ofNat 64 takeN =
                    BitVec.ofNat 64 (min (h.digestLen * (idx + 1)) outLen.toNat) := by
                  dsimp only [takeN]; rw [hst1Eq]
                  exact hkdf_done_next h outLen.toNat idx (by omega) outLen.isLt
                have hctrNxt := hkdf_ctr_next idx (by omega)
                sym => fsteps_nogrp; tactic =>
                  rw [hdoneNxt, hctrNxt]
                  refine ih (idx + 1) m_nxt (by omega) ⟨by omega, ?_⟩
                  simp only [Nat.succ_ne_zero, ↓reduceIte]; fperm hm_nxt'
    · have hidxEq := hkdf_idx_eq_nblocks h outLen.toNat idx hidxLe hdoneLt
      subst hidxEq
      dsimp only [Blocks.get, wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
        CmpOp.evalBits, i64]
      refine ⟨fun ht => by
        dsimp only [Arg.val, liftCmp, CmpOp.evalBits, i64] at ht
        exact absurd ht (by rw [hkdf_bv64_ult_false (by omega) (by omega)]; decide),
        fun _ => hAfter _ ml ⟨rfl, hkdf_exit_reassemble rfl rfl hlblMax hhshMax houtMax hkeyBack
          (by dsimp only [R_loop] at hml; fperm hml)⟩⟩
  · refine wpRoInd_memzero_arr (n := 128) hZero (by decide) (by fperm hm_end) fun m1 hm1 => ?_
    refine wpRoInd_memzero_arr (n := 48) hZero (by decide) (by fperm hm1) fun m2 hm2 => ?_
    refine wpRoInd_memzero_arr (n := 1152) hZero (by decide) (by fperm hm2) fun m3 hm3 => ?_
    refine wpRoInd_memzero_arr (n := 576) hZero (by decide) (by fperm hm3) fun m_z hm_z => ?_
    rw [hok1]
    refine wpRoInd_group1 (fun _ ml => ml = m_z)
      (fun _ _ => by sym => fsteps_nogrp; tactic => rfl) (fun _ _ _ hm_eq => ?_)
    cases hm_eq; exact hdone m_z (by dsimp only [R_rest] at hm_z; fperm hm_z)

/-! ## 4. Positive Branch (`0 < out_len ≤ 255 * hlen`, `BytesReadable` Inputs) -/

private theorem hkdf_mac_ro_disj {ro : RoState} {macPtr : BitVec 64} {m m_cur : Mem 64}
    {P_mac : Mem 64 → Prop} (hmacRo : ∀ ma, region macPtr 576 ma → ma.inter ro.mem = ∅)
    (hP : ∀ ma, P_mac ma → region macPtr 576 ma) (hm : (P_mac ⋆ Eq m) m_cur)
    (hdisj0 : m.inter ro.mem = ∅) : m_cur.inter ro.mem = ∅ :=
  inter_ro_empty_of_sep hdisj0 (by fperm hm : (Eq m ⋆ P_mac) m_cur) fun ma hma =>
    hmacRo ma (hP ma hma)

private theorem hkdf_pfx_mac_to_576 {macPtr : BitVec 64} {pfx : List UInt8}
    (hp : pfx.length ≤ 528) :
    ∀ ma, (region macPtr 48 ⋆ Eq (pfx.At (macPtr + 48#64)) ⋆
      region (macPtr + BitVec.ofNat 64 (48 + pfx.length)) (528 - pfx.length)) ma →
      region macPtr 576 ma := by
  intro ma hma
  have h1 := bytes_At_to_region (bs := pfx) rfl
    (by fperm hma : (Eq (pfx.At (macPtr + 48#64)) ⋆ _) ma)
  have hsp2 : region (macPtr + 48#64) 528 =
      (region (macPtr + 48#64) pfx.length ⋆
        region (macPtr + BitVec.ofNat 64 (48 + pfx.length)) (528 - pfx.length)) := by
    have := region_split_eq (a := macPtr + 48#64) (n := 528) (n1 := pfx.length)
      (n2 := 528 - pfx.length) (by omega) (by decide)
    rwa [BitVec.add_assoc, bv64_add_ofNat (by omega)] at this
  have hsp1 := region_split_eq (a := macPtr) (n := 576) (n1 := 48) (n2 := 528) rfl (by decide)
  rw [hsp1, hsp2]; fperm h1

private theorem hkdf_disj_7 {roMem : Mem 64} {P1 P2 P3 P4 P5 P6 P7 : Mem 64 → Prop} {ml : Mem 64}
    (h1 : ∀ ma, P1 ma → ma.inter roMem = ∅) (h2 : ∀ ma, P2 ma → ma.inter roMem = ∅)
    (h3 : ∀ ma, P3 ma → ma.inter roMem = ∅) (h4 : ∀ ma, P4 ma → ma.inter roMem = ∅)
    (h5 : ∀ ma, P5 ma → ma.inter roMem = ∅) (h6 : ∀ ma, P6 ma → ma.inter roMem = ∅)
    (h7 : ∀ ma, P7 ma → ma.inter roMem = ∅)
    (hml : (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ (P6 ⋆ P7)) ml) : ml.inter roMem = ∅ := by
  have combine : ∀ {A B : Mem 64 → Prop}, (∀ ma, A ma → ma.inter roMem = ∅) →
      (∀ mb, B mb → mb.inter roMem = ∅) → ∀ mc, (A ⋆ B) mc → mc.inter roMem = ∅ := by
    intro A B hA hB mc hmc
    obtain ⟨ma, mb, hu, _, ha, hb⟩ := sep_iff.mp hmc
    exact mem_inter_empty_iff.mpr fun k hk => by
      rw [← hu] at hk
      rcases ExtHashMap.mem_union_iff.mp hk with hka | hkb
      · exact mem_inter_empty_iff.mp (hA ma ha) k hka
      · exact mem_inter_empty_iff.mp (hB mb hb) k hkb
  exact combine h1 (combine h2 (combine h3 (combine h4 (combine h5 (combine h6 h7))))) ml
    (by fperm hml)

private c0_subexpr! hkdfKeySub from bssl_tls13_hkdf_expand_label_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, body 0, to_group, body 0,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, body 0, to_group, body 0, to_group, body 0,
   to_jnz, jnzF,
   to_stackalloc, stackBody, to_group, body 0, to_jnz, jnzF,
   to_group, body 0, to_group, body 0]

private theorem hkdf_key_and_loop_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hCopy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hHmac256 : Γ.Has "hmac_sha256" (hmacSha256RoSpec ro))
    (hHmac384 : Γ.Has "hmac_sha384" (hmacSha384RoSpec ro))
    (h : Tls13Hash) (out outLen secret label hash macPtr : BitVec 64)
    (secV lblV hshV : CRYPTO_IVEC) (secBs lblBs hshBs : List UInt8)
    (R : Mem 64 → Prop) (done_mac : Cont [i32]) (m m_i : Mem 64) (Q : Post [i32]) (X : XPost)
    (hsecL : secBs.length = secV.len.toNat)
    (houtMax : outLen.toNat ≤ 255 * h.digestLen)
    (hlblMax : lblBs.length ≤ 249) (hhshMax : hshBs.length ≤ 255)
    (hsecMax : secBs.length < maxHashMsgBytes h)
    (hmCells : (cell64 secret secV.in ⋆ cell64 (secret + 8#64) secV.len ⋆
      cell64 label lblV.in ⋆ cell64 (label + 8#64) lblV.len ⋆
      cell64 hash hshV.in ⋆ cell64 (hash + 8#64) hshV.len ⋆
      region out outLen.toNat ⋆ R) m)
    (hrSec : if secBs.length ≤ 128 then BytesReadable ro m secV.in secBs
             else FrameBytesReadable ro m R secV.in secBs)
    (hmacRo : ∀ ma, region macPtr 576 ma → ma.inter ro.mem = ∅)
    (hm_i : (region macPtr 48 ⋆
      Eq ((CbsCbb.encodeHkdfLabel outLen.toNat lblBs hshBs).At (macPtr + 48#64)) ⋆
      region (macPtr + 48#64 +
          BitVec.ofNat 64 (CbsCbb.encodeHkdfLabel outLen.toNat lblBs hshBs).length)
        (528 - (CbsCbb.encodeHkdfLabel outLen.toNat lblBs hshBs).length) ⋆
      Eq m) m_i)
    (hdone_mac : ∀ r m_out,
      (∃ m', (Eq m' ⋆ region macPtr 576) m_out ∧
        wpRoInd ro Γ Ψ Q X (.ret (Arg.var r.fst, ())) m') →
      done_mac r m_out)
    (hQ : ∀ m', (Eq (secV.At secret) ⋆ Eq (lblV.At label) ⋆ Eq (hshV.At hash) ⋆
      Eq ((Tls13.hkdfExpandLabel h secBs lblBs hshBs outLen.toNat).At out) ⋆ R) m' →
      Q (1#32, ()) m') :
    wpRoInd ro Γ Ψ
      (fun r m_out => ∃ m', (Eq m' ⋆ region macPtr 576) m_out ∧ Q r m')
      (fun f cs xs => X f cs xs ⋆ region macPtr 576)
      (hkdfKeySub out outLen secret (BitVec.ofNat 64 h.digestLen) macPtr
        done_mac (BitVec.ofNat 64 (58 + lblBs.length + hshBs.length))) m_i := by
  let info := CbsCbb.encodeHkdfLabel outLen.toNat lblBs hshBs
  have hinfoL : info.length = 10 + lblBs.length + hshBs.length :=
    (hkdfLabel_framing_eq outLen.toNat lblBs hshBs).2
  have hsecLt64 : secBs.length < 2 ^ 64 := by
    cases h <;> simp [maxHashMsgBytes, HmacHkdf.maxMsgBytes] at hsecMax <;> omega
  have hsecLenBv : secV.len = BitVec.ofNat 64 secBs.length := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsecLt64, hsecL]
  have hinfoSub : BitVec.ofNat 64 (58 + lblBs.length + hshBs.length) - 48#64 =
      BitVec.ofNat 64 info.length := by
    rw [bv64_sub_ofNat (by omega) (by omega), hinfoL]; congr 1; omega
  have hmSecIn : (cell64 secret secV.in ⋆
      (cell64 (secret + 8#64) secV.len ⋆ cell64 label lblV.in ⋆ cell64 (label + 8#64) lblV.len ⋆
        cell64 hash hshV.in ⋆ cell64 (hash + 8#64) hshV.len ⋆ region out outLen.toNat ⋆ R)) m := by
    fperm hmCells
  have hmSecLen : (cell64 (secret + 8#64) secV.len ⋆
      (cell64 secret secV.in ⋆ cell64 label lblV.in ⋆ cell64 (label + 8#64) lblV.len ⋆
        cell64 hash hshV.in ⋆ cell64 (hash + 8#64) hshV.len ⋆ region out outLen.toNat ⋆ R)) m := by
    fperm hmCells
  have hldSecIn : ∀ {m_x R_x}, (R_x ⋆ Eq m) m_x →
      loadVal (roLoadMem ro.mem m_x) i64 secret = some secV.in :=
    fun hmx => loadVal_cell64_of_eqm hmSecIn hmx
  have hldSecLen : ∀ {m_x R_x}, (R_x ⋆ Eq m) m_x →
      loadVal (roLoadMem ro.mem m_x) i64 (secret + 8#64) = some secV.len :=
    fun hmx => loadVal_cell64_of_eqm hmSecLen hmx
  obtain ⟨m_rest_tail, hm_cells_split, hm_tail_spec⟩ := sep_eq_rem_intro
    (by fperm hmCells : ((region out outLen.toNat ⋆ cell64 (secret + 8#64) secV.len) ⋆
      (cell64 secret secV.in ⋆ cell64 label lblV.in ⋆ cell64 (label + 8#64) lblV.len ⋆
        cell64 hash hshV.in ⋆ cell64 (hash + 8#64) hshV.len ⋆ R)) m)
  dsimp only [hkdfKeySub]
  sym => fstep; fstep; tactic =>
    rename_i keyPtr keyBs _ hkeyL hroKey m_k hm_k done_k hdone_k
    have hkeyRo : ∀ ma, region keyPtr 128 ma → ma.inter ro.mem = ∅ := by
      rintro ma ⟨bs1, hl1, rfl⟩; exact bytes_inter_ro_same_len hroKey (by omega)
    have hm_k' : (region keyPtr 128 ⋆ (region macPtr 48 ⋆ Eq (info.At (macPtr + 48#64)) ⋆
        region (macPtr + 48#64 + BitVec.ofNat 64 info.length) (528 - info.length) ⋆
        Eq m)) m_k := by
      rw [ChaChaPoly.bytes_eq_eq_At] at hm_k
      have h0 := sep_mono (fun _ heq => heq ▸ hm_i) hm_k
      have h1 := bytes_At_to_region hkeyL (by fperm h0)
      fperm h1
    clear hm_k
    repeat (
      first
      | refine wpRoInd_let_add ?_
      | (refine wpRoInd_zero_i64_at0 hm_k' ?_ ?_ fun _ hm_k' => ?_
         · decide
         · decide)
      | (refine wpRoInd_zero_i64_at hm_k' ?_ ?_ fun _ hm_k' => ?_
         · decide
         · decide))
    rename_i m_kz
    let R_tail : Mem 64 → Prop := Eq m_rest_tail
    let R_rest : Mem 64 → Prop := cell64 (secret + 8#64) (BitVec.ofNat 64 secBs.length) ⋆ R_tail
    have hEqm_to_rest : ∀ mx, Eq m mx → (region out outLen.toNat ⋆ R_rest) mx := by
      rintro _ rfl; dsimp only [R_rest, R_tail]; rw [← hsecLenBv]; fperm hm_cells_split
    let SecPost : Tup Val [i64] → Mem 64 → Prop := fun xs ml =>
      ∃ (secPtr : BitVec 64) (R_key : Mem 64 → Prop), xs = (secPtr, ()) ∧
        (R_key ⋆ region macPtr 48 ⋆ Eq (info.At (macPtr + 48#64)) ⋆
          region (macPtr + 48#64 + BitVec.ofNat 64 info.length) (528 - info.length) ⋆
          region out outLen.toNat ⋆ R_rest) ml ∧
        (∀ mx, R_key mx → region keyPtr 128 mx) ∧
        ((∀ mr, (R_key ⋆ R_rest) mr → ∃ R', (Eq (secBs.At secPtr) ⋆ R') mr) ∨
          (m.inter ro.mem = ∅ ∧ ∃ R_ro, (Eq (secBs.At secPtr) ⋆ R_ro) ro.mem))
    refine FC.Head.head_wpRoInd_load rfl (hldSecIn (by fperm hm_k')) ?_
    refine wpRoInd_group1 (ts := [i64]) SecPost (fun _ hJ => ?_)
      (fun _ _ m_sec ⟨secPtr, R_key, hspEq, hm_sec, hkeyBack, hSecOr⟩ => ?_)
    · refine wpRoInd_let_add (FC.Head.head_wpRoInd_load rfl (hldSecLen (by fperm hm_k')) ?_)
      by_cases hs0 : secBs.length = 0
      · have hsn : secBs = [] := List.eq_nil_of_length_eq_zero hs0; subst hsn
        have hs0bv : secV.len = 0#64 := by rw [hsecLenBv]; rfl
        rw [hs0bv]; sym => fsteps_nogrp; tactic =>
          refine ⟨keyPtr, region keyPtr 128, by simp, ?_, fun _ h => h,
            Or.inl fun mr _ => ⟨Eq mr, by rw [eq_nil_At_eq_emp, emp_sep]⟩⟩
          have := sep_mono_r hEqm_to_rest
            (by fperm hm_k' : ((region keyPtr 128 ⋆ region macPtr 48 ⋆
              Eq (info.At (macPtr + 48#64)) ⋆
              region (macPtr + 48#64 + BitVec.ofNat 64 info.length) (528 - info.length)) ⋆
              Eq m) m_kz)
          fperm this
      · have hsNe : secV.len ≠ 0#64 := fun heq => by
          rw [hsecLenBv] at heq
          have h0 := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsecLt64,
            show (0#64 : BitVec 64).toNat = 0 from rfl] at h0; omega
        sym => fstep; fstep; tactic =>
          refine wpRoInd_group1 (ts := [i64]) SecPost (fun _ hJ2 => ?_)
            (fun _ _ _ hi => hJ _ _ hi)
          refine wpRoInd_let_add (FC.Head.head_wpRoInd_load rfl (hldSecLen (by fperm hm_k')) ?_)
          by_cases hs128 : secBs.length ≤ 128
          · rw [ite_eq_left hs128] at hrSec
            have hspK := region_split_eq (a := keyPtr) (n := 128)
              (n1 := secBs.length) (n2 := 128 - secBs.length) (by omega) (by decide)
            have hroK : m.inter ro.mem = ∅ → m_kz.inter ro.mem = ∅ := fun hd0 => by
              have h1 := hkdf_pfx_mac_to_576 (macPtr := macPtr) (pfx := info) (by omega)
              have hm_both : (Eq m ⋆ (region keyPtr 128 ⋆ region macPtr 576)) m_kz := by
                have ha : (region macPtr 576 ⋆ (region keyPtr 128 ⋆ Eq m)) m_kz := by
                  refine sep_mono h1 ?_
                  rw [← bv64_add_ofNat (by omega), ← BitVec.add_assoc]; fperm hm_k'
                fperm ha
              exact inter_ro_empty_of_sep hd0 hm_both fun ma hma => by
                obtain ⟨m1, m2, hu, _, h1a, h2a⟩ := sep_iff.mp hma
                exact mem_inter_empty_iff.mpr fun k hk => by
                  rw [← hu] at hk
                  rcases ExtHashMap.mem_union_iff.mp hk with hk1 | hk2
                  · exact mem_inter_empty_iff.mp (hkeyRo m1 h1a) k hk1
                  · exact mem_inter_empty_iff.mp (hmacRo m2 h2a) k hk2
            have hle128 : BitVec.ule secV.len (128 : BitVec 64) = true := by
              rw [BitVec.ule, decide_eq_true_eq, ← hsecL]; exact hs128
            sym => fstep; fstep; fstep; fstep; tactic =>
              refine FC.Head.head_wpRoInd_load rfl (hldSecIn (by fperm hm_k')) ?_
              refine wpRoInd_let_add (FC.Head.head_wpRoInd_load rfl
                (hldSecLen (by fperm hm_k')) ?_)
              refine wpRoInd_memcpy_readable (srcBs := secBs)
                (R_stk := region (keyPtr + BitVec.ofNat 64 secBs.length) (128 - secBs.length) ⋆
                  region macPtr 48 ⋆ Eq (info.At (macPtr + 48#64)) ⋆
                  region (macPtr + 48#64 + BitVec.ofNat 64 info.length) (528 - info.length))
                hCopy hsecL
                (by dsimp only [Arg.val] at hm_k' ⊢; rw [bv64_sext0, BitVec.add_zero]
                    rw [hspK] at hm_k'; fperm hm_k')
                hrSec hroK fun m_kc hm_kc => ?_
              dsimp only [Arg.val] at hm_kc; rw [bv64_sext0, BitVec.add_zero] at hm_kc
              dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift2, i64, i32]
              refine hJ2 _ _ ⟨keyPtr,
                Eq (secBs.At keyPtr) ⋆
                  region (keyPtr + BitVec.ofNat 64 secBs.length) (128 - secBs.length),
                by simp, ?_, ?_,
                Or.inl fun mr hmr =>
                  ⟨region (keyPtr + BitVec.ofNat 64 secBs.length) (128 - secBs.length) ⋆ R_rest,
                    by fperm hmr⟩⟩
              · have := sep_mono_r hEqm_to_rest
                  (by fperm hm_kc : ((Eq (secBs.At keyPtr) ⋆
                    region (keyPtr + BitVec.ofNat 64 secBs.length) (128 - secBs.length) ⋆
                    region macPtr 48 ⋆ Eq (info.At (macPtr + 48#64)) ⋆
                    region (macPtr + 48#64 + BitVec.ofNat 64 info.length) (528 - info.length)) ⋆
                    Eq m) m_kc)
                fperm this
              · intro mx hmx
                have h1 := bytes_At_to_region (bs := secBs) rfl hmx
                rw [hspK]; fperm h1
          · rw [ite_eq_right hs128] at hrSec
            dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
              CmpOp.evalBits, i64]
            have hgt : BitVec.ule secV.len (128 : BitVec 64) = false := by
              rw [BitVec.ule, decide_eq_false_iff_not, ← hsecL]; exact hs128
            refine ⟨fun ht => absurd ht (by rw [hgt]; decide), fun _ => ?_⟩
            refine hJ2 _ _ ⟨secV.in, region keyPtr 128, rfl, ?_, fun _ h => h, ?_⟩
            · have := sep_mono_r hEqm_to_rest
                (by fperm hm_k' : ((region keyPtr 128 ⋆ region macPtr 48 ⋆
                  Eq (info.At (macPtr + 48#64)) ⋆
                  region (macPtr + 48#64 + BitVec.ofNat 64 info.length) (528 - info.length)) ⋆
                  Eq m) m_kz)
              fperm this
            · rcases hrSec with hram | hro
              · left; intro mr hmr
                have hmr' := sep_mono_r (fun _ heq => heq ▸ hm_tail_spec)
                  (by dsimp only [R_rest, R_tail] at hmr
                      fperm hmr : ((region keyPtr 128 ⋆
                        cell64 (secret + 8#64) (BitVec.ofNat 64 secBs.length)) ⋆
                        Eq m_rest_tail) mr)
                obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp
                  (by fperm hmr' : ((region keyPtr 128 ⋆
                    cell64 (secret + 8#64) (BitVec.ofNat 64 secBs.length) ⋆
                    cell64 secret secV.in ⋆ cell64 label lblV.in ⋆ cell64 (label + 8#64) lblV.len ⋆
                    cell64 hash hshV.in ⋆ cell64 (hash + 8#64) hshV.len) ⋆ R) mr)
                obtain ⟨R', hR'⟩ := hram m2 h2
                have hj := sep_iff.mpr ⟨m1, m2, hu, hd, h1, hR'⟩
                exact ⟨_, by fperm hj⟩
              · exact Or.inr hro
    · cases hspEq
      refine FC.Head.head_wpRoInd_stackalloc hm_sec (checkStackAllocOk_iff.mp (by decide))
        fun tbufPtr tbufBs _ htbufL hroTb m_tb hm_tb done_tb hdone_tb => ?_
      have htbRo : ∀ ma, region tbufPtr 48 ma → ma.inter ro.mem = ∅ := by
        rintro ma ⟨bs1, hl1, rfl⟩; exact bytes_inter_ro_same_len hroTb (by omega)
      rw [ChaChaPoly.bytes_eq_eq_At] at hm_tb
      have hm_tb' := bytes_At_to_region htbufL (by fperm hm_tb); clear hm_tb
      repeat (
        first
        | refine wpRoInd_let_add ?_
        | (refine wpRoInd_zero_i64_at0 hm_tb' ?_ ?_ fun _ hm_tb' => ?_
           · decide
           · decide)
        | (refine wpRoInd_zero_i64_at hm_tb' ?_ ?_ fun _ hm_tb' => ?_
           · decide
           · decide))
      dsimp only [Arg.val] at hm_tb'
      refine FC.Head.head_wpRoInd_stackalloc hm_tb' (checkStackAllocOk_iff.mp (by decide))
        fun wsPtr wsBs _ hwsL hroWs m_ws hm_ws done_ws hdone_ws => ?_
      have hwsRo : ∀ ma, region wsPtr 1152 ma → ma.inter ro.mem = ∅ := by
        rintro ma ⟨bs1, hl1, rfl⟩; exact bytes_inter_ro_same_len hroWs (by omega)
      rw [ChaChaPoly.bytes_eq_eq_At] at hm_ws
      refine wpRoInd_zero_init_loop (by decide) hwsL (by fperm hm_ws) fun m_w0 hm_w0 => ?_
      have hm_w0r := bytes_At_to_region (bs := List.replicate 1152 0) (n := 1152)
        (List.length_replicate ..) hm_w0
      have hSecLoop :
          (∀ mr, (R_key ⋆ (cell64 (secret + 8#64) (BitVec.ofNat 64 secBs.length) ⋆ R_tail)) mr →
            ∃ R', (Eq (secBs.At secPtr) ⋆ R') mr) ∨
          ((∃ R_ro, (Eq (secBs.At secPtr) ⋆ R_ro) ro.mem) ∧
            ∀ ml, (region out outLen.toNat ⋆ region macPtr 576 ⋆ region tbufPtr 48 ⋆
              region wsPtr 1152 ⋆ region keyPtr 128 ⋆
              (cell64 (secret + 8#64) (BitVec.ofNat 64 secBs.length) ⋆ R_tail)) ml →
              ml.inter ro.mem = ∅) := by
        rcases hSecOr with hram | ⟨hdisj0, hro⟩
        · exact Or.inl hram
        · right; refine ⟨hro, fun ml hml => ?_⟩
          have hm_dom : (region out outLen.toNat ⋆ R_rest) m := hEqm_to_rest m rfl
          have houtRo := region_inter_ro_of_mem_disj hdisj0 hm_dom
          have hsl_ro : ∀ ma, cell64 (secret + 8#64) (BitVec.ofNat 64 secBs.length) ma →
              ma.inter ro.mem = ∅ := by
            intro ma hma
            obtain ⟨m1, m2, hu, _, h1, h2⟩ := sep_iff.mp
              (by fperm hm_cells_split :
                (cell64 (secret + 8#64) secV.len ⋆ (region out outLen.toNat ⋆ Eq m_rest_tail)) m)
            have : ma = m1 := hma.symm.trans (by rw [← hsecLenBv]; exact h1)
            subst this
            exact mem_inter_empty_iff.mpr fun k hk =>
              mem_inter_empty_iff.mp hdisj0 k (hu ▸ ExtHashMap.mem_union_iff.mpr (Or.inl hk))
          have htail_ro : ∀ ma, R_tail ma → ma.inter ro.mem = ∅ := by
            rintro ma rfl
            obtain ⟨_, _, hu, _, _, rfl⟩ := sep_iff.mp hm_cells_split
            exact mem_inter_empty_iff.mpr fun k hk =>
              mem_inter_empty_iff.mp hdisj0 k (hu ▸ ExtHashMap.mem_union_iff.mpr (Or.inr hk))
          exact hkdf_disj_7 houtRo hmacRo htbRo hwsRo hkeyRo hsl_ro htail_ro hml
      refine hkdf_while_loop_wp ro Γ Ψ hCopy hZero hHmac256 hHmac384 h out outLen
        secret macPtr _ keyPtr secPtr tbufPtr wsPtr secBs lblBs hshBs R_key R_tail done_ws
        m_w0 _ _ houtMax hlblMax hhshMax hsecMax hinfoSub hkeyBack hSecLoop
        (by dsimp only [R_rest] at hm_w0r; fperm hm_w0r) fun m_z hm_z => ?_
      obtain ⟨m1, h1s, h1p⟩ := pop_stack_1 hm_z
      refine hdone_ws (1#32, ()) m_z ⟨m1, h1s, ?_⟩
      obtain ⟨m2, h2s, h2p⟩ := pop_stack_1 h1p
      refine hdone_tb (1#32, ()) m1 ⟨m2, h2s, ?_⟩
      obtain ⟨m3, h3s, h3p⟩ := pop_stack_1 h2p
      refine hdone_k (1#32, ()) m2 ⟨m3, h3s, ?_⟩
      obtain ⟨m4, h4s, h4p⟩ := pop_stack_1 h3p
      refine hdone_mac (1#32, ()) m3 ⟨m4, h4s, ?_⟩
      sym => fsteps_nogrp; tactic =>
        have h4fin := sep_mono_r (fun _ heq => heq ▸ hm_tail_spec)
          (by dsimp only [R_tail] at h4p
              fperm h4p : ((Eq ((Tls13.hkdfExpandLabel h secBs lblBs hshBs outLen.toNat).At out) ⋆
                cell64 (secret + 8#64) (BitVec.ofNat 64 secBs.length)) ⋆ Eq m_rest_tail) m4)
        rw [ivec_At_eq_cells, ivec_At_eq_cells, ivec_At_eq_cells]
        rw [← hsecLenBv] at h4fin; fperm h4fin

private theorem hkdf_expand_label_pos_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hCopy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hHmac256 : Γ.Has "hmac_sha256" (hmacSha256RoSpec ro))
    (hHmac384 : Γ.Has "hmac_sha384" (hmacSha384RoSpec ro))
    (h : Tls13Hash) (out outLen md secret label hash : BitVec 64)
    (secV lblV hshV : CRYPTO_IVEC) (secBs lblBs hshBs : List UInt8)
    (R : Mem 64 → Prop) (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (hmdNe : md ≠ 0#64) (hsecNe : secret ≠ 0#64) (hlblNe : label ≠ 0#64) (hhshNe : hash ≠ 0#64)
    (houtNe : out ≠ 0#64) (holNe : outLen ≠ 0#64)
    (hsecL : secBs.length = secV.len.toNat) (hlblL : lblBs.length = lblV.len.toNat)
    (hhshL : hshBs.length = hshV.len.toNat)
    (hsecInNe : secV.len = 0#64 ∨ secV.in ≠ 0#64)
    (hlblInNe : lblV.len = 0#64 ∨ lblV.in ≠ 0#64)
    (hhshInNe : hshV.len = 0#64 ∨ hshV.in ≠ 0#64)
    (houtMax : outLen.toNat ≤ 255 * h.digestLen)
    (hlblMax : lblV.len.toNat ≤ 249) (hhshMax : hshV.len.toNat ≤ 255)
    (hsecMax : secBs.length < maxHashMsgBytes h)
    (hldMd : loadVal (roLoadMem ro.mem m) i32 (md + 4#64) = some (BitVec.ofNat 32 h.digestLen))
    (hm : (Eq (secV.At secret) ⋆ Eq (lblV.At label) ⋆ Eq (hshV.At hash) ⋆
      region out outLen.toNat ⋆ R) m)
    (hrSec : if secBs.length ≤ 128 then BytesReadable ro m secV.in secBs
             else FrameBytesReadable ro m R secV.in secBs)
    (hrLbl : BytesReadable ro m lblV.in lblBs)
    (hrHsh : BytesReadable ro m hshV.in hshBs)
    (hQ : ∀ m', (Eq (secV.At secret) ⋆ Eq (lblV.At label) ⋆ Eq (hshV.At hash) ⋆
      Eq ((Tls13.hkdfExpandLabel h secBs lblBs hshBs outLen.toNat).At out) ⋆ R) m' →
      Q (1#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_tls13_hkdf_expand_label_body
      (out, outLen, md, secret, label, hash, ()) m Q X := by
  have hlblLenBv : lblV.len = BitVec.ofNat 64 lblBs.length := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hlblL]
  have hhshLenBv : hshV.len = BitVec.ofNat 64 hshBs.length := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hhshL]
  have houtPos : 0 < outLen.toNat := Nat.pos_of_ne_zero fun h0 => holNe (BitVec.eq_of_toNat_eq h0)
  have h255 : (255#64 * BitVec.ofNat 64 h.digestLen).toNat = 255 * h.digestLen := by
    cases h <;> decide
  have hmCells : (cell64 secret secV.in ⋆ cell64 (secret + 8#64) secV.len ⋆
      cell64 label lblV.in ⋆ cell64 (label + 8#64) lblV.len ⋆
      cell64 hash hshV.in ⋆ cell64 (hash + 8#64) hshV.len ⋆
      region out outLen.toNat ⋆ R) m := by
    rw [ivec_At_eq_cells, ivec_At_eq_cells, ivec_At_eq_cells] at hm; fperm hm
  clear hm
  dsimp only [Func.wpRoInd, bssl_tls13_hkdf_expand_label_body]
  sym => fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; tactic =>
    refine wpRoInd_group1 (fun _ m' => m = m') (fun _ _ => by sym => fsteps; tactic => rfl)
      (fun _ _ _ hmEq => ?_); cases hmEq
    refine wpRoInd_group1 (ts := [i64])
      (fun xs m' => xs = (BitVec.ofNat 64 h.digestLen, ()) ∧ m = m')
      (fun _ _ => ?_) (fun _ _ _ hxs => ?_)
    · cases h with
      | sha256 => sym => fstep; tactic =>
          exact ⟨32#32, hldMd, by sym => fsteps; tactic => exact ⟨rfl, rfl⟩⟩
      | sha384 => sym => fstep; tactic =>
          refine ⟨48#32, hldMd, ?_⟩; sym => fstep; fstep; fstep; tactic =>
            exact ⟨48#32, hldMd, by sym => fsteps; tactic => exact ⟨rfl, rfl⟩⟩
    · rcases hxs with ⟨rfl, rfl⟩
      sym => fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; tactic =>
        refine wpRoInd_group1 (fun _ m' => m = m') (fun _ _ => by
          by_cases h0 : lblV.len = 0#64
          · sym => fsteps; tactic => rfl
          · have : lblV.in ≠ 0#64 := hlblInNe.elim (absurd · h0) id
            sym => fsteps; tactic => rfl) (fun _ _ _ h1 => ?_); cases h1
        refine wpRoInd_group1 (fun _ m' => m = m') (fun _ _ => by
          by_cases h0 : hshV.len = 0#64
          · sym => fsteps; tactic => rfl
          · have : hshV.in ≠ 0#64 := hhshInNe.elim (absurd · h0) id
            sym => fsteps; tactic => rfl) (fun _ _ _ h2 => ?_); cases h2
        refine wpRoInd_group1 (fun _ m' => m = m') (fun _ _ => by
          by_cases h0 : secV.len = 0#64
          · sym => fsteps; tactic => rfl
          · have : secV.in ≠ 0#64 := hsecInNe.elim (absurd · h0) id
            sym => fsteps; tactic => rfl) (fun _ _ _ h3 => ?_); cases h3
        sym => fsteps_nogrp; tactic =>
          rename_i macPtr macBs _ hmacL hroMac m_mac hm_mac done_mac hdone_mac
          have hmLblIn : (cell64 label lblV.in ⋆
              (cell64 secret secV.in ⋆ cell64 (secret + 8#64) secV.len ⋆
                cell64 (label + 8#64) lblV.len ⋆ cell64 hash hshV.in ⋆
                cell64 (hash + 8#64) hshV.len ⋆ region out outLen.toNat ⋆ R)) m := by fperm hmCells
          have hmLblLen : (cell64 (label + 8#64) lblV.len ⋆
              (cell64 secret secV.in ⋆ cell64 (secret + 8#64) secV.len ⋆ cell64 label lblV.in ⋆
                cell64 hash hshV.in ⋆ cell64 (hash + 8#64) hshV.len ⋆
                region out outLen.toNat ⋆ R)) m := by fperm hmCells
          have hmHshIn : (cell64 hash hshV.in ⋆
              (cell64 secret secV.in ⋆ cell64 (secret + 8#64) secV.len ⋆ cell64 label lblV.in ⋆
                cell64 (label + 8#64) lblV.len ⋆ cell64 (hash + 8#64) hshV.len ⋆
                region out outLen.toNat ⋆ R)) m := by fperm hmCells
          have hmHshLen : (cell64 (hash + 8#64) hshV.len ⋆
              (cell64 secret secV.in ⋆ cell64 (secret + 8#64) secV.len ⋆ cell64 label lblV.in ⋆
                cell64 (label + 8#64) lblV.len ⋆ cell64 hash hshV.in ⋆
                region out outLen.toNat ⋆ R)) m := by fperm hmCells
          have hldLblIn : ∀ {m_x R_x}, (R_x ⋆ Eq m) m_x →
              loadVal (roLoadMem ro.mem m_x) i64 label = some lblV.in :=
            fun hmx => loadVal_cell64_of_eqm hmLblIn hmx
          have hldLblLen : ∀ {m_x R_x}, (R_x ⋆ Eq m) m_x →
              loadVal (roLoadMem ro.mem m_x) i64 (label + 8#64) = some lblV.len :=
            fun hmx => loadVal_cell64_of_eqm hmLblLen hmx
          have hldHshIn : ∀ {m_x R_x}, (R_x ⋆ Eq m) m_x →
              loadVal (roLoadMem ro.mem m_x) i64 hash = some hshV.in :=
            fun hmx => loadVal_cell64_of_eqm hmHshIn hmx
          have hldHshLen : ∀ {m_x R_x}, (R_x ⋆ Eq m) m_x →
              loadVal (roLoadMem ro.mem m_x) i64 (hash + 8#64) = some hshV.len :=
            fun hmx => loadVal_cell64_of_eqm hmHshLen hmx
          have hmacRo : ∀ ma, region macPtr 576 ma → ma.inter ro.mem = ∅ := by
            rintro ma ⟨bs1, hl1, rfl⟩; exact bytes_inter_ro_same_len hroMac (by omega)
          have hm_mac' : (Eq (macBs.At macPtr) ⋆ Eq m) m_mac := by
            rw [ChaChaPoly.bytes_eq_eq_At] at hm_mac; fperm hm_mac
          clear hm_mac
          refine wpRoInd_zero_init_loop (by decide) hmacL hm_mac' fun m_mz hm_mz => ?_
          have hm_m9 := hkdf_split_mac576 hm_mz; clear hm_mz
          sym =>
            fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
            fstep; fstep; fstep; fstep
            tactic =>
              refine FC.Head.head_wpRoInd_load rfl (hldLblLen (by fperm ‹_›)) ?_
              sym =>
                fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
                fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
                fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
                tactic =>
                rename_i m_p9 hm_p9
                have hm_p9m := hkdf_prefix9_merge (p := macPtr) (outLen := outLen)
                  (lblLen := lblV.len) hlblMax (by fperm hm_p9)
                clear hm_p9; rw [← hlblL] at hm_p9m
                let pfx9 : List UInt8 := encodeU16BE outLen.toNat ++
                  [UInt8.ofNat (6 + lblBs.length)] ++ [0x74, 0x6c, 0x73, 0x31, 0x33, 0x20]
                have hpfx9L : pfx9.length = 9 := by simp [pfx9, encodeU16BE]
                refine wpRoInd_group1 (ts := [i64])
                  (fun xs ml => xs = (BitVec.ofNat 64 (57 + lblBs.length), ()) ∧
                    (region macPtr 48 ⋆ Eq ((pfx9 ++ lblBs).At (macPtr + 48#64)) ⋆
                      region (macPtr + BitVec.ofNat 64 (57 + lblBs.length)) (519 - lblBs.length) ⋆
                      Eq m) ml)
                  (fun _ hJ => ?_) (fun _ _ m_l ⟨hlPos, hm_l⟩ => ?_)
                · refine wpRoInd_let_add (FC.Head.head_wpRoInd_load rfl
                    (hldLblLen (by fperm hm_p9m)) ?_)
                  by_cases hl0 : lblBs.length = 0
                  · have hln : lblBs = [] := List.eq_nil_of_length_eq_zero hl0; subst hln
                    have hl0bv : lblV.len = 0#64 := by rw [hlblLenBv]; rfl
                    rw [hl0bv]; sym => fsteps_nogrp; tactic =>
                      refine ⟨rfl, ?_⟩; dsimp only [pfx9]; rw [List.append_nil]; fperm hm_p9m
                  · have hposL : (0#64 : BitVec 64).ult lblV.len = true := by
                      rw [BitVec.ult, decide_eq_true_eq, show (0#64 : BitVec 64).toNat = 0 from rfl]
                      omega
                    have hspLbl := region_split_eq (a := macPtr + 57#64) (n := 519)
                      (n1 := lblBs.length) (n2 := 519 - lblBs.length) (by omega) (by decide)
                    rw [BitVec.add_assoc, bv64_add_ofNat (by omega)] at hspLbl
                    have hm_p9s : (region (macPtr + 57#64) lblBs.length ⋆ (Eq m ⋆
                        (region macPtr 48 ⋆ Eq (pfx9.At (macPtr + 48#64)) ⋆
                          region (macPtr + BitVec.ofNat 64 (57 + lblBs.length))
                            (519 - lblBs.length)))) m_p9 := by
                      rw [hspLbl] at hm_p9m; fperm hm_p9m
                    have hro9 : m.inter ro.mem = ∅ → m_p9.inter ro.mem = ∅ := fun hd0 =>
                      hkdf_mac_ro_disj hmacRo (hkdf_pfx_mac_to_576 (pfx := pfx9) (by omega))
                        (by rw [hpfx9L]; fperm hm_p9m) hd0
                    sym => fstep; fstep; fstep; tactic =>
                      refine FC.Head.head_wpRoInd_load rfl (hldLblIn (by fperm hm_p9m)) ?_
                      refine wpRoInd_let_add (FC.Head.head_wpRoInd_load rfl
                        (hldLblLen (by fperm hm_p9m)) ?_)
                      refine wpRoInd_memcpy_readable (srcBs := lblBs) hCopy hlblL
                        (by dsimp only [Arg.val]; rw [show (48 : BitVec 64) + 9 = 57#64 from rfl]
                            exact hm_p9s)
                        hrLbl hro9 fun m_lc hm_lc => ?_
                      dsimp only [Arg.val] at hm_lc
                      rw [show (48 : BitVec 64) + 9 = 57#64 from rfl] at hm_lc
                      have hm_lm := sep_bytes_merge (p := macPtr + 48#64) (xs := pfx9) (ys := lblBs)
                        (by omega) (by rw [hpfx9L, BitVec.add_assoc,
                          show (48#64 : BitVec 64) + 9#64 = 57#64 from rfl]; fperm hm_lc)
                      refine wpRoInd_let_add (FC.Head.head_wpRoInd_load rfl
                        (hldLblLen (by fperm hm_lm)) (wpRoInd_let_add ?_))
                      exact hJ _ _ ⟨by apply Prod.ext
                                       · dsimp only [vals, Arg.val]; rw [hlblLenBv]
                                         apply BitVec.eq_of_toNat_eq
                                         simp [Nat.mod_eq_of_lt (by omega :
                                             57 + lblBs.length < 2 ^ 64),
                                           Nat.mod_eq_of_lt (by omega : lblBs.length < 2 ^ 64)]
                                       · rfl, by fperm hm_lm⟩
                · cases hlPos
                  have hspHlen := region_split_eq
                    (a := macPtr + BitVec.ofNat 64 (57 + lblBs.length))
                    (n := 519 - lblBs.length) (n1 := 1) (n2 := 518 - lblBs.length)
                    (by omega) (by omega)
                  rw [BitVec.add_assoc, bv64_add_ofNat (by omega),
                    show 57 + lblBs.length + 1 = 58 + lblBs.length by omega] at hspHlen
                  have hm_l1 := hm_l; rw [hspHlen] at hm_l1
                  have hcH := sep_mono (fun _ hf => region_to_cell_bits (b := 1) hf)
                    (by fperm hm_l1 : (region (macPtr + BitVec.ofNat 64 (57 + lblBs.length)) 1 ⋆
                      _) m_l)
                  rw [sep_ex_l] at hcH; obtain ⟨_, hcH⟩ := hcH
                  refine wpRoInd_let_add (FC.Head.head_wpRoInd_load rfl
                    (hldHshLen (by fperm hm_l)) ?_)
                  sym => fstep; fstep; fstep; fstep; tactic =>
                    refine focus_wp_mem fun m_hl hm_hl_eq => ?_
                    rename_i hm_hl
                    rw [← hm_hl_eq] at hm_hl
                    have hbyteH : cell (t := i8) (macPtr + BitVec.ofNat 64 (57 + lblBs.length))
                          (BitVec.setWidth 8 (hshV.len &&& 255#64)) =
                        Eq ([UInt8.ofNat hshBs.length].At
                          (macPtr + BitVec.ofNat 64 (57 + lblBs.length))) := by
                      rw [byte_At_eq_cell_i8]; congr 1
                      have h1 := hkdf_u8_lo hshV.len
                      rw [← hhshL, Nat.mod_eq_of_lt (by omega : hshBs.length < 256)] at h1
                      rw [← h1]; apply BitVec.eq_of_toNat_eq; simp
                    rw [hbyteH] at hm_hl
                    have hm_hlm := sep_bytes_merge (p := macPtr + 48#64) (xs := pfx9 ++ lblBs)
                      (ys := [UInt8.ofNat hshBs.length]) (by simp [hpfx9L]; omega)
                      (by simp only [List.length_append, hpfx9L, BitVec.add_assoc,
                        bv64_add_ofNat (a := 48) (b := 9 + lblBs.length) (by omega),
                        show 48 + (9 + lblBs.length) = 57 + lblBs.length by omega]; fperm hm_hl)
                    clear hm_hl
                    let info := CbsCbb.encodeHkdfLabel outLen.toNat lblBs hshBs
                    have hinfoEq : info = pfx9 ++ lblBs ++ [UInt8.ofNat hshBs.length] ++ hshBs :=
                      (hkdfLabel_framing_eq outLen.toNat lblBs hshBs).1
                    have hinfoL : info.length = 10 + lblBs.length + hshBs.length :=
                      (hkdfLabel_framing_eq outLen.toNat lblBs hshBs).2
                    refine wpRoInd_group1 (ts := [i64])
                      (fun xs ml => xs = (BitVec.ofNat 64 (58 + lblBs.length + hshBs.length), ()) ∧
                        (region macPtr 48 ⋆ Eq (info.At (macPtr + 48#64)) ⋆
                          region (macPtr + 48#64 + BitVec.ofNat 64 info.length)
                            (528 - info.length) ⋆ Eq m) ml)
                      (fun _ hJ => ?_) (fun _ _ m_i ⟨hiPos, hm_i⟩ => ?_)
                    · refine wpRoInd_let_add (FC.Head.head_wpRoInd_load rfl
                        (hldHshLen (by fperm hm_hlm)) ?_)
                      by_cases hh0 : hshBs.length = 0
                      · have hhn : hshBs = [] := List.eq_nil_of_length_eq_zero hh0; subst hhn
                        have hh0bv : hshV.len = 0#64 := by rw [hhshLenBv]; rfl
                        rw [hh0bv]; sym => fsteps_nogrp; tactic =>
                          refine ⟨by rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
                                       bv64_add_ofNat (by omega),
                                       show 57 + lblBs.length + 1 = 58 + lblBs.length + 0 by omega]
                                     rfl, ?_⟩
                          rw [hinfoL, hinfoEq, List.append_nil, List.length_nil,
                            show 10 + lblBs.length + 0 = 10 + lblBs.length by omega,
                            show 528 - (10 + lblBs.length) = 518 - lblBs.length by omega,
                            BitVec.add_assoc, bv64_add_ofNat (by omega),
                            show 48 + (10 + lblBs.length) = 58 + lblBs.length by omega]
                          fperm hm_hlm
                      · have hposH : (0#64 : BitVec 64).ult hshV.len = true := by
                          rw [BitVec.ult, decide_eq_true_eq,
                            show (0#64 : BitVec 64).toNat = 0 from rfl]; omega
                        have hspHsh : region (macPtr + BitVec.ofNat 64 (58 + lblBs.length))
                              (518 - lblBs.length) =
                            (region (macPtr + BitVec.ofNat 64 (58 + lblBs.length)) hshBs.length ⋆
                              region (macPtr + 48#64 + BitVec.ofNat 64 info.length)
                                (528 - info.length)) := by
                          simpa [hinfoL, BitVec.add_assoc,
                            bv64_add_ofNat (a := 58 + lblBs.length) (b := hshBs.length) (by omega),
                            bv64_add_ofNat (a := 48) (b := 10 + lblBs.length + hshBs.length)
                              (by omega),
                            show 48 + (10 + lblBs.length + hshBs.length) =
                              58 + lblBs.length + hshBs.length by omega] using
                            region_split_eq (a := macPtr + BitVec.ofNat 64 (58 + lblBs.length))
                              (n := 518 - lblBs.length) (n1 := hshBs.length)
                              (n2 := 528 - info.length) (by omega) (by omega)
                        have hroH : m.inter ro.mem = ∅ → m_hl.inter ro.mem = ∅ := fun hd0 =>
                          hkdf_mac_ro_disj hmacRo
                            (hkdf_pfx_mac_to_576
                              (pfx := pfx9 ++ lblBs ++ [UInt8.ofNat hshBs.length])
                              (by simp [hpfx9L]; omega))
                            (by simp only [List.length_append, List.length_singleton, hpfx9L,
                                  show 48 + (9 + lblBs.length + 1) = 58 + lblBs.length by omega,
                                  show 528 - (9 + lblBs.length + 1) = 518 - lblBs.length by omega]
                                fperm hm_hlm) hd0
                        have hpos58 : BitVec.ofNat 64 (57 + lblBs.length) + 1 =
                            BitVec.ofNat 64 (58 + lblBs.length) := by
                          rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
                            bv64_add_ofNat (a := 57 + lblBs.length) (b := 1) (by omega)]
                          congr 1; omega
                        sym => fstep; fstep; fstep; tactic =>
                          refine FC.Head.head_wpRoInd_load rfl (hldHshIn (by fperm hm_hlm)) ?_
                          refine wpRoInd_let_add (FC.Head.head_wpRoInd_load rfl
                            (hldHshLen (by fperm hm_hlm)) ?_)
                          refine wpRoInd_memcpy_readable (srcBs := hshBs)
                            (R_stk := Eq ((pfx9 ++ lblBs ++ [UInt8.ofNat hshBs.length]).At
                              (macPtr + 48#64)) ⋆ region macPtr 48 ⋆
                              region (macPtr + 48#64 + BitVec.ofNat 64 info.length)
                                (528 - info.length))
                            hCopy hhshL
                            (by dsimp only [Arg.val]; rw [hpos58]; rw [hspHsh] at hm_hlm
                                fperm hm_hlm)
                            hrHsh hroH fun m_hc hm_hc => ?_
                          dsimp only [Arg.val] at hm_hc; rw [hpos58] at hm_hc
                          have hm_hm := sep_bytes_merge (p := macPtr + 48#64)
                            (xs := pfx9 ++ lblBs ++ [UInt8.ofNat hshBs.length]) (ys := hshBs)
                            (by simp [hpfx9L]; omega)
                            (by simp only [List.length_append, List.length_singleton, hpfx9L,
                              BitVec.add_assoc, bv64_add_ofNat (a := 48) (b := 9 + lblBs.length + 1)
                                (by omega), show 48 + (9 + lblBs.length + 1) = 58 + lblBs.length
                                by omega]; fperm hm_hc)
                          refine wpRoInd_let_add (FC.Head.head_wpRoInd_load rfl
                            (hldHshLen (by fperm hm_hm)) (wpRoInd_let_add ?_))
                          exact hJ _ _ ⟨by apply Prod.ext
                                           · dsimp only [vals, Arg.val]; rw [hhshLenBv]
                                             apply BitVec.eq_of_toNat_eq
                                             simp [Nat.mod_eq_of_lt
                                                 (by omega : 57 + lblBs.length < 2 ^ 64),
                                               Nat.mod_eq_of_lt (by omega : hshBs.length < 2 ^ 64),
                                               Nat.mod_eq_of_lt (by omega :
                                                 58 + lblBs.length + hshBs.length < 2 ^ 64)]; omega
                                           · rfl, by rw [← hinfoEq] at hm_hm; fperm hm_hm⟩
                    · cases hiPos
                      exact hkdf_key_and_loop_wp ro Γ Ψ hCopy hZero hHmac256 hHmac384 h out outLen
                        secret label hash macPtr secV lblV hshV secBs lblBs hshBs R done_mac m m_i
                        Q X hsecL houtMax (by omega) (by omega) hsecMax hmCells hrSec hmacRo hm_i
                        hdone_mac hQ

/-! ## 5. Unified Exported Theorem (`bssl_tls13_hkdf_expand_label_wp`) -/

/-- Unified WP soundness proof for `bssl_tls13_hkdf_expand_label` against
`bsslTls13HkdfExpandLabelSpec ro` (combining reject, `out_len = 0`, and positive `0 < out_len ≤
255 * hlen` with `BytesReadable` / `FrameBytesReadable` inputs). -/
public theorem bssl_tls13_hkdf_expand_label_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hCopy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hHmac256 : Γ.Has "hmac_sha256" (hmacSha256RoSpec ro))
    (hHmac384 : Γ.Has "hmac_sha384" (hmacSha384RoSpec ro)) :
    ∀ a m Q X, bsslTls13HkdfExpandLabelSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_hkdf_expand_label_body a m Q X := by
  rintro ⟨out, outLen, md, secret, label, hash, ⟨⟩⟩ m Q X hspec
  dsimp only [bsslTls13HkdfExpandLabelSpec] at hspec
  by_cases h0 :
      md = 0#64 ∨ secret = 0#64 ∨ label = 0#64 ∨ hash = 0#64 ∨ (out = 0#64 ∧ outLen ≠ 0#64)
  · refine hkdf_expand_label_reject_or_zero_wp ro Γ Ψ out outLen md secret label hash m Q X ?_
    rw [ite_eq_left h0] at hspec ⊢; exact hspec
  rw [ite_eq_right h0] at hspec
  rcases hspec with ⟨mdSize, hldMd, hmdIte⟩
  by_cases hbadMd : mdSize ≠ 32#32 ∧ mdSize ≠ 48#32
  · refine hkdf_expand_label_reject_or_zero_wp ro Γ Ψ out outLen md secret label hash m Q X ?_
    rw [ite_eq_right h0]; refine ⟨mdSize, hldMd, ?_⟩
    rw [ite_eq_left hbadMd] at hmdIte ⊢; exact hmdIte
  rw [ite_eq_right hbadMd] at hmdIte
  let h : Tls13Hash := if mdSize = 32#32 then .sha256 else .sha384
  rcases hmdIte with ⟨secV, lblV, hshV, R0, hm0, hcondIte⟩
  by_cases hbadC :
      255 * h.digestLen < outLen.toNat ∨ 249 < lblV.len.toNat ∨ 255 < hshV.len.toNat ∨
      (lblV.len ≠ 0#64 ∧ lblV.in = 0#64) ∨ (hshV.len ≠ 0#64 ∧ hshV.in = 0#64) ∨
      (secV.len ≠ 0#64 ∧ secV.in = 0#64)
  · refine hkdf_expand_label_reject_or_zero_wp ro Γ Ψ out outLen md secret label hash m Q X ?_
    rw [ite_eq_right h0]; refine ⟨mdSize, hldMd, ?_⟩; rw [ite_eq_right hbadMd]
    refine ⟨secV, lblV, hshV, R0, hm0, ?_⟩
    rw [ite_eq_left hbadC] at hcondIte ⊢; exact hcondIte
  rw [ite_eq_right hbadC] at hcondIte
  by_cases hol0 : outLen = 0#64
  · refine hkdf_expand_label_reject_or_zero_wp ro Γ Ψ out outLen md secret label hash m Q X ?_
    rw [ite_eq_right h0]; refine ⟨mdSize, hldMd, ?_⟩; rw [ite_eq_right hbadMd]
    refine ⟨secV, lblV, hshV, R0, hm0, ?_⟩; rw [ite_eq_right hbadC]
    rw [ite_eq_left hol0] at hcondIte; exact ⟨hol0, hcondIte⟩
  rw [ite_eq_right hol0] at hcondIte
  rcases hcondIte with ⟨secBs, lblBs, hshBs, R, hsecL, hlblL, hhshL, hsecMax, hm,
    hrSec, hrLbl, hrHsh, hQ⟩
  have hmdSizeEq : mdSize = BitVec.ofNat 32 h.digestLen := by
    by_cases h32 : mdSize = 32#32
    · subst h32; rfl
    · have h48 : mdSize = 48#32 := Classical.byContradiction fun hn => hbadMd ⟨h32, hn⟩
      subst h48; rfl
  refine hkdf_expand_label_pos_wp ro Γ Ψ hCopy hZero hHmac256 hHmac384 h out outLen md secret
    label hash secV lblV hshV secBs lblBs hshBs R m Q X
    (fun he => h0 (Or.inl he))
    (fun he => h0 (Or.inr (Or.inl he)))
    (fun he => h0 (Or.inr (Or.inr (Or.inl he))))
    (fun he => h0 (Or.inr (Or.inr (Or.inr (Or.inl he)))))
    (fun he => h0 (Or.inr (Or.inr (Or.inr (Or.inr ⟨he, hol0⟩)))))
    hol0 hsecL hlblL hhshL
    (by by_cases hz : secV.len = 0#64
        · exact Or.inl hz
        · exact Or.inr fun hi => hbadC (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hz, hi⟩))))))
    (by by_cases hz : lblV.len = 0#64
        · exact Or.inl hz
        · exact Or.inr fun hi => hbadC (Or.inr (Or.inr (Or.inr (Or.inl ⟨hz, hi⟩)))))
    (by by_cases hz : hshV.len = 0#64
        · exact Or.inl hz
        · exact Or.inr fun hi => hbadC (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hz, hi⟩))))))
    (Nat.le_of_not_lt fun hg => hbadC (Or.inl hg))
    (Nat.le_of_not_lt fun hg => hbadC (Or.inr (Or.inl hg)))
    (Nat.le_of_not_lt fun hg => hbadC (Or.inr (Or.inr (Or.inl hg))))
    hsecMax (hmdSizeEq ▸ hldMd) hm hrSec hrLbl hrHsh hQ

#assert_std3 bssl_tls13_hkdf_expand_label_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc
