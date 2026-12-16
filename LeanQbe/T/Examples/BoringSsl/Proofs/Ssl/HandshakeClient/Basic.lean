/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Rodata
public import LeanQbe.T.WP
public import LeanQbe.T.WPLemmas
public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.BoringSsl.Spec.Core
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Client
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.HandshakeClient
public import LeanQbe.T.Examples.BoringSsl.Src.Header
public import LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared Helpers for `Proofs.Ssl.HandshakeClient` (`Proofs.Ssl.HandshakeClient.Basic`)

FrameCalc V2.9 loop/join combinators, slice/region/`SSL_HANDSHAKE` byte-view lemmas,
BitVec/endian/ALPN lemmas, `BytesReadableDisj` & `recBuffersAlias` helpers, and canonical
callee bridge lemmas shared across the `12` per-function leaf proofs (`0` `public section`,
`set_option framecalc.check true`, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.HandshakeClient

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.HandshakeClient
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

/-! ## 1. FrameCalc V2.9 Loop, Join, & Stackalloc Combinators -/

public theorem wpRoInd_loop_inv {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (Inv : Tup Val ts → Mem 64 → Prop) (μ : Tup Val ts → Mem 64 → Nat)
    (hentry : ∀ J : Cont ts, (∀ xs ml, Inv xs ml → J xs ml) →
      wpRoInd ro Γ Ψ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) xs ml, Inv xs ml →
      (∀ ys ml', μ ys ml' < μ xs ml → Inv ys ml' → J ys ml') →
      wpRoInd ro Γ Ψ Q X (Blocks.get (bodies (J, ())) .here xs) ml) :
    wpRoInd ro Γ Ψ Q X (.group (sig := [ts]) bodies entry) m := by
  dsimp only [wpRoInd]; rintro ⟨J, ⟨⟩⟩ hc
  have hc1 : ∀ xs ml, wpRoInd ro Γ Ψ Q X (Blocks.get (bodies (J, ())) .here xs) ml → J xs ml := by
    generalize hb : bodies (J, ()) = bs at hc ⊢; cases bs with | cons _ _ => exact hc.1
  refine hentry J fun xs ml hi => ?_
  have hRec : ∀ n ys ml', μ ys ml' = n → Inv ys ml' → J ys ml' := fun n => by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro ys ml' hμ hI
      exact hc1 ys ml' (hbody J ys ml' hI fun zs ml'' hlt hI' =>
        ih (μ zs ml'') (hμ ▸ hlt) zs ml'' rfl hI')
  exact hRec (μ xs ml) xs ml rfl hi

public theorem wpRoInd_loop_inv_idx {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (Inv : Nat → Tup Val ts → Mem 64 → Prop)
    (hentry : ∀ J : Cont ts, (∀ n xs ml, Inv n xs ml → J xs ml) →
      wpRoInd ro Γ Ψ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) n xs ml, Inv n xs ml →
      (∀ n' ys ml', n' < n → Inv n' ys ml' → J ys ml') →
      wpRoInd ro Γ Ψ Q X (Blocks.get (bodies (J, ())) .here xs) ml) :
    wpRoInd ro Γ Ψ Q X (.group (sig := [ts]) bodies entry) m := by
  dsimp only [wpRoInd]; rintro ⟨J, ⟨⟩⟩ hc
  have hc1 : ∀ xs ml, wpRoInd ro Γ Ψ Q X (Blocks.get (bodies (J, ())) .here xs) ml → J xs ml := by
    generalize hb : bodies (J, ()) = bs at hc ⊢; cases bs with | cons _ _ => exact hc.1
  have hRec : ∀ n ys ml', Inv n ys ml' → J ys ml' := fun n => by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro ys ml' hI
      exact hc1 ys ml' (hbody J n ys ml' hI fun n' zs ml'' hlt => ih n' hlt zs ml'')
  exact hentry J hRec

public theorem wpRoInd_join {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {b : Tup Val ts → Expr Val Cont rs}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (Inv : Tup Val ts → Mem 64 → Prop)
    (hentry : ∀ J : Cont ts, (∀ xs m', Inv xs m' → J xs m') →
      wpRoInd ro Γ Ψ Q X (entry (J, ())) m)
    (hjoin : ∀ xs m', Inv xs m' → wpRoInd ro Γ Ψ Q X (b xs) m') :
    wpRoInd ro Γ Ψ Q X (.group (fun _ => .cons b .nil) entry) m :=
  FC.Head.wpRoInd_unroll_group fun J hJ => hentry J fun xs m' hi => hJ xs m' (hjoin xs m' hi)

public theorem is_wpRoInd_group {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {sig : List (List Ty)}
    {bodies : Tup Cont sig → Blocks Val Cont rs sig} {entry : Tup Cont sig → Expr Val Cont rs}
    {m : Mem 64} (h : wpRoInd ro Γ Ψ Q X (.group (sig := sig) bodies entry) m) :
    wpRoInd ro Γ Ψ Q X (.group (sig := sig) bodies entry) m := h

public theorem is_wpRoInd_store {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {t : Ty} {v : Arg Val t} {p : Arg Val i64} {k : Expr Val Cont rs}
    {m : Mem 64} (h : wpRoInd ro Γ Ψ Q X (.store (t := t) v p k) m) :
    wpRoInd ro Γ Ψ Q X (.store (t := t) v p k) m := h

public theorem stackalloc_exit {p : BitVec 64} {sz : Nat} {bs : List UInt8}
    {P : Mem 64 → Prop} {m : Mem 64} (hl : bs.length = sz)
    (hm : (Eq (bs.At p) ⋆ P) m) : ∃ m', (Eq m' ⋆ region p sz) m ∧ P m' := by
  have hreg : (P ⋆ region p sz) m :=
    sep_mono_r (fun _ h => ⟨bs, hl, h.symm⟩) (by fperm hm : (P ⋆ Eq (bs.At p)) m)
  obtain ⟨m', m2, hu, hd, hp, hr⟩ := sep_iff.mp hreg
  exact ⟨m', sep_iff.mpr ⟨m', m2, hu, hd, rfl, hr⟩, hp⟩

public theorem stackalloc_exit_cell64 {p v : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p v ⋆ P) m) : ∃ m', (Eq m' ⋆ region p 8) m ∧ P m' :=
  stackalloc_exit (bs := Int.toBytes 8 v.toInt) (Int.toBytes_length _ _) hm

public theorem stackalloc_exit_u8 {p : BitVec 64} {v : BitVec 8} {P : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell (t := i8) p v ⋆ P) m) : ∃ m', (Eq m' ⋆ region p 1) m ∧ P m' :=
  stackalloc_exit (bs := Int.toBytes 1 v.toInt) (Int.toBytes_length _ _) hm

public theorem stackalloc2_merge {P A B : Mem 64 → Prop} {m0 m1 m2 : Mem 64}
    (h0 : P m0) (h1 : (Eq m0 ⋆ A) m1) (h2 : (Eq m1 ⋆ B) m2) : (P ⋆ A ⋆ B) m2 := by
  obtain ⟨_, mB, hu2, hd2, rfl, hB⟩ := sep_iff.mp h2
  obtain ⟨_, mA, hu1, hd1, rfl, hA⟩ := sep_iff.mp h1
  have h := sep_iff.mpr ⟨m1, mB, hu2, hd2, sep_iff.mpr ⟨m0, mA, hu1, hd1, h0, hA⟩, hB⟩
  fperm h

public theorem stackalloc2_exit {pB pC vB vC : BitVec 64} {P : Mem 64 → Prop}
    {mX : Mem 64} {rv : BitVec 32} {doneB : Cont [i32]} {Q : Post [i32]}
    (hdoneB : ∀ res mOut, (∃ m', (Eq m' ⋆ region pB 8) mOut ∧ Q res m') → doneB res mOut)
    (hmX : (cell64 pB vB ⋆ cell64 pC vC ⋆ P) mX) (hq : ∀ mF, P mF → Q (rv, ()) mF) :
    ∃ mC', (Eq mC' ⋆ region pC 8) mX ∧ doneB (rv, ()) mC' := by
  obtain ⟨mC', hRegC, hmC'⟩ := stackalloc_exit_cell64
    (by fperm hmX : (cell64 pC vC ⋆ (cell64 pB vB ⋆ P)) mX)
  obtain ⟨mB', hRegB, hmB'⟩ := stackalloc_exit_cell64 hmC'
  exact ⟨mC', hRegC, hdoneB (rv, ()) mC' ⟨mB', hRegB, hq mB' hmB'⟩⟩

/-! ## 2. Pure BitVec, Byte, & Endian Lemmas -/

public theorem bv64_ofNat_pos {n : Nat} (h0 : 0 < n) (hlt : n < 2 ^ 64) :
    0#64 < BitVec.ofNat 64 n := by
  rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega

public theorem bv64_ofNat_add_eq {a b : Nat} (h : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    Nat.mod_eq_of_lt h]

public theorem bv64_add_zext_eq {w : Nat} (k : Nat) (x : BitVec w) (hw : w ≤ 64)
    (hlt : k + x.toNat < 2 ^ 64) :
    BitVec.ofNat 64 k + x.setWidth 64 = BitVec.ofNat 64 (k + x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, bv_zext_toNat hw, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt hlt]

public theorem bv64_sext_0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := rfl
public theorem bv64_sext_1 : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := rfl
public theorem bv64_sext_5 : BitVec.signExtend 64 (5 : BitVec 32) = 5#64 := rfl

public theorem bv_zext8_eq_ofNat (x : BitVec 8) :
    BitVec.setWidth 64 x = BitVec.ofNat 64 x.toNat := by
  apply BitVec.eq_of_toNat_eq; simp [bv_zext_toNat (by decide : 8 ≤ 64)]

public theorem bv_zext16_eq_ofNat (x : BitVec 16) :
    BitVec.setWidth 64 x = BitVec.ofNat 64 x.toNat := by
  apply BitVec.eq_of_toNat_eq; simp [bv_zext_toNat (by decide : 16 ≤ 64)]

public theorem bv_u8_pos_zext32 {x : BitVec 8} (h : x ≠ 0#8) : 0#32 < x.setWidth 32 := by
  rw [BitVec.lt_def, bv_zext_toNat (by decide : 8 ≤ 32)]
  have : x.toNat ≠ 0 := fun hz => h (BitVec.eq_of_toNat_eq hz); simp; omega

public theorem bv_u8_add1_eq (x : BitVec 8) : (x.setWidth 32 + 1#32).setWidth 8 = x + 1#8 := by
  apply BitVec.eq_of_toNat_eq; have hx := x.isLt
  rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_add]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : x.toNat + 1 < 2 ^ 32)]

public theorem bv16_or_zext32_trunc16 (a b : BitVec 16) :
    (a.setWidth 32 ||| b.setWidth 32).setWidth 16 = a ||| b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

public theorem bv_byte_shr_and {w : Nat} (v : BitVec w) (s : Nat) (hw : 8 ≤ w) :
    (((v >>> s) &&& BitVec.ofNat w 0xff).setWidth 8).toNat = (v.toNat / 2 ^ s) % 256 := by
  have hlt : 255 < 2 ^ w :=
    Nat.lt_of_lt_of_le (by decide : 255 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) hw)
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hlt, show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow]; omega

public theorem bv16_shr8_and_ff (v : BitVec 16) :
    (((v.setWidth 32).sshiftRight 8 &&& 255#32).setWidth 8).toNat = (v.toNat / 256) % 256 := by
  have hsh : (v.setWidth 32).sshiftRight 8 = v.setWidth 32 >>> 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_sshiftRight, show ¬ 32 ≤ i by omega, decide_false,
      Bool.not_false, Bool.true_and, BitVec.getLsbD_ushiftRight]
    by_cases hlt : 8 + i < 32
    · simp [hlt]
    · simp only [hlt, ↓reduceIte, BitVec.getLsbD_of_ge (v.setWidth 32) (8 + i) (by omega),
        BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_setWidth]
      rw [BitVec.getLsbD_of_ge v (32 - 1) (by decide)]; rfl
  rw [hsh]
  simpa [bv_zext_toNat (by decide : 16 ≤ 32)] using bv_byte_shr_and (v.setWidth 32) 8 (by decide)

public theorem uint8_zext32_ne_imm {a : UInt8} {n : Nat} (hne : a.toNat ≠ n) (hn : n < 256) :
    BitVec.setWidth 32 a.toBitVec ≠ BitVec.ofNat 32 n := by
  intro h; apply hne; have := congrArg BitVec.toNat h
  rw [bv_zext_toNat (by decide : 8 ≤ 32), UInt8.toNat_toBitVec, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)] at this; exact this

public theorem uint8_ne_zext32 {a : UInt8} {n : Nat} (h : a ≠ UInt8.ofNat n) (hn : n < 256) :
    BitVec.setWidth 32 a.toBitVec ≠ BitVec.ofNat 32 n :=
  uint8_zext32_ne_imm (fun heq => h (by
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    rw [UInt8.toNat_toBitVec, UInt8.toNat_toBitVec, UInt8.toNat_ofNat',
      Nat.mod_eq_of_lt hn]; exact heq)) hn

public theorem cwReadU16Bv_toNat (b0 b1 : UInt8) :
    (cwReadU16Bv b0 b1).toNat = (decodeU16BE [b0, b1]).getD 0 := by
  have hb0 := b0.toNat_lt; have hb1 := b1.toNat_lt
  dsimp only [cwReadU16Bv, decodeU16BE, Option.getD]
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, bv_zext_toNat (by decide : 8 ≤ 16),
    bv_zext_toNat (by decide : 8 ≤ 16), UInt8.toNat_toBitVec, UInt8.toNat_toBitVec,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : b0.toNat * 2 ^ 8 < 2 ^ 16)]
  have h1 : b0.toNat * 2 ^ 8 ||| b1.toNat = b0.toNat * 2 ^ 8 + b1.toNat := by
    rw [← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]
  rw [h1]

public theorem cwReadU24Bv_toNat (b0 b1 b2 : UInt8) :
    (cwReadU24Bv b0 b1 b2).toNat = (decodeU24BE [b0, b1, b2]).getD 0 := by
  have hb0 := b0.toNat_lt; have hb1 := b1.toNat_lt; have hb2 := b2.toNat_lt
  dsimp only [cwReadU24Bv, decodeU24BE, Option.getD]
  rw [BitVec.toNat_or, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft,
    bv_zext_toNat (by decide : 8 ≤ 32), bv_zext_toNat (by decide : 8 ≤ 32),
    bv_zext_toNat (by decide : 8 ≤ 32), UInt8.toNat_toBitVec, UInt8.toNat_toBitVec,
    UInt8.toNat_toBitVec, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : b0.toNat * 2 ^ 16 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : b1.toNat * 2 ^ 8 < 2 ^ 32)]
  have h1 : b0.toNat * 2 ^ 16 ||| b1.toNat * 2 ^ 8 = (b0.toNat * 256 + b1.toNat) * 2 ^ 8 := by
    have hmul : b0.toNat * 2 ^ 16 = (b0.toNat * 256) * 2 ^ 8 := by omega
    rw [hmul, ← Nat.shiftLeft_eq (b0.toNat * 256) 8, ← Nat.shiftLeft_eq b1.toNat 8,
      ← Nat.shiftLeft_or_distrib]
    have hor : b0.toNat * 256 ||| b1.toNat = b0.toNat * 256 + b1.toNat := by
      have h256 : b0.toNat * 256 = b0.toNat <<< 8 := by rw [Nat.shiftLeft_eq]
      rw [h256, ← Nat.shiftLeft_add_eq_or_of_lt (by omega)]
    rw [hor, Nat.shiftLeft_eq]
  rw [h1]
  have h2 : (b0.toNat * 256 + b1.toNat) * 2 ^ 8 ||| b2.toNat =
      (b0.toNat * 256 + b1.toNat) * 2 ^ 8 + b2.toNat := by
    rw [← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by omega)]
  rw [h2]; omega

public theorem write_2_eq (buf : List UInt8) (pos : Nat) (b0 b1 : BitVec 8)
    (h : pos + 2 ≤ buf.length) :
    let pk1 := buf.take pos ++ Int.toBytes 1 b0.toInt ++ buf.drop (pos + 1)
    pk1.take (pos + 1) ++ Int.toBytes 1 b1.toInt ++ pk1.drop (pos + 2) =
      buf.take pos ++ [UInt8.ofNat b0.toNat, UInt8.ofNat b1.toNat] ++ buf.drop (pos + 2) := by
  intro pk1
  have hl1 : (buf.take pos ++ Int.toBytes 1 b0.toInt).length = pos + 1 := by
    rw [List.length_append, List.length_take_of_le (by omega), Int.toBytes_length]
  have hd : pk1.drop (pos + 2) = buf.drop (pos + 2) := by
    dsimp only [pk1]
    rw [show pos + 2 = (pos + 1) + 1 by omega, ← List.drop_drop, List.drop_left' hl1,
      List.drop_drop]
  rw [List.take_left' hl1, toBytes_1_bv8, toBytes_1_bv8, hd]; simp [List.append_assoc]

public theorem write_3_eq (buf : List UInt8) (pos : Nat) (b0 b1 b2 : BitVec 8)
    (h : pos + 3 ≤ buf.length) :
    let pk1 := buf.take pos ++ Int.toBytes 1 b0.toInt ++ buf.drop (pos + 1)
    let pk2 := pk1.take (pos + 1) ++ Int.toBytes 1 b1.toInt ++ pk1.drop (pos + 2)
    pk2.take (pos + 2) ++ Int.toBytes 1 b2.toInt ++ pk2.drop (pos + 3) =
      buf.take pos ++ [UInt8.ofNat b0.toNat, UInt8.ofNat b1.toNat, UInt8.ofNat b2.toNat] ++
        buf.drop (pos + 3) := by
  intro pk1 pk2
  have h2 : pk2 = buf.take pos ++ [UInt8.ofNat b0.toNat, UInt8.ofNat b1.toNat] ++
      buf.drop (pos + 2) := write_2_eq buf pos b0 b1 (by omega)
  have hl2 : (buf.take pos ++ [UInt8.ofNat b0.toNat, UInt8.ofNat b1.toNat]).length = pos + 2 := by
    rw [List.length_append, List.length_take_of_le (by omega)]; rfl
  have hd : pk2.drop (pos + 3) = buf.drop (pos + 3) := by
    rw [h2, show pos + 3 = (pos + 2) + 1 by omega, ← List.drop_drop, List.drop_left' hl2,
      List.drop_drop]
  rw [hd, h2, List.take_left' hl2, toBytes_1_bv8]; simp [List.append_assoc]

/-! ## 3. Slice, Region, `C0Arr`, & `SSL_HANDSHAKE` Helpers -/

public theorem sep_eq_target {p : BitVec 64} {bs₁ bs₂ : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (Eq (bs₁.At p) ⋆ R) m) (heq : bs₁ = bs₂) :
    (Eq (bs₂.At p) ⋆ R) m := heq ▸ hm

public theorem slice_unfocus (p : BitVec 64) (bs mid : List UInt8) (len off n : Nat)
    (R : Mem 64 → Prop) (m : Mem 64) (hlen : bs.length = len) (hmid : mid.length = n)
    (hfit : off + n ≤ len) (hmax : len < 2 ^ 64)
    (hm : (Eq (mid.At (p + BitVec.ofNat 64 off)) ⋆
      (Eq ((bs.drop (off + n)).At (p + BitVec.ofNat 64 off + BitVec.ofNat 64 n)) ⋆
        (Eq ((bs.take off).At p) ⋆ R))) m) :
    (Eq ((bs.take off ++ mid ++ bs.drop (off + n)).At p) ⋆ R) m := by
  have hpfl : (bs.take off).length = off := List.length_take_of_le (by omega)
  rw [List.append_assoc,
    Mem.At_append_sep _ _ p (by simp [hpfl, hmid, List.length_drop, hlen]; omega),
    hpfl, Mem.At_append_sep _ _ (p + BitVec.ofNat 64 off)
      (by simp [hmid, List.length_drop, hlen]; omega), hmid]
  fperm hm

public theorem slice_update_len (bs mid : List UInt8) (len off n : Nat)
    (hlen : bs.length = len) (hmid : mid.length = n) (hfit : off + n ≤ len) :
    (bs.take off ++ mid ++ bs.drop (off + n)).length = len := by
  simp only [List.length_append, List.length_take_of_le (by omega : off ≤ bs.length),
    hmid, List.length_drop, hlen]; omega

public theorem region_split_at (p : BitVec 64) (cap n : Nat) (hle : n ≤ cap) (hmax : cap ≤ 2 ^ 64) :
    region p cap = (region p n ⋆ region (p + BitVec.ofNat 64 n) (cap - n)) := by
  conv => lhs; rw [show cap = n + (cap - n) by omega]
  exact region_split (by omega)

public theorem reg_split_mid_eq (p : BitVec 64) (cap off n : Nat)
    (hfit : off + n ≤ cap) (hmax : cap ≤ 2 ^ 64) :
    region p cap = (region p off ⋆ (region (p + BitVec.ofNat 64 off) n ⋆
      region (p + BitVec.ofNat 64 off + BitVec.ofNat 64 n) (cap - (off + n)))) := by
  rw [region_split_at p cap off (by omega) hmax,
    region_split_at (p + BitVec.ofNat 64 off) (cap - off) n (by omega) (by omega)]
  have : cap - off - n = cap - (off + n) := by omega
  rw [this]

public theorem reg_split_mid (p : BitVec 64) (cap off n : Nat) (R : Mem 64 → Prop) (m : Mem 64)
    (hfit : off + n ≤ cap) (hmax : cap ≤ 2 ^ 64) (hm : (region p cap ⋆ R) m) :
    (region (p + BitVec.ofNat 64 off) n ⋆
      (region (p + BitVec.ofNat 64 off + BitVec.ofNat 64 n) (cap - (off + n)) ⋆
        (region p off ⋆ R))) m := by
  rw [reg_split_mid_eq p cap off n hfit hmax] at hm; fperm hm

public theorem reg_unsplit_mid (p : BitVec 64) (cap off n : Nat) (R : Mem 64 → Prop) (m : Mem 64)
    (hfit : off + n ≤ cap) (hmax : cap ≤ 2 ^ 64)
    (hm : (region (p + BitVec.ofNat 64 off) n ⋆
      (region (p + BitVec.ofNat 64 off + BitVec.ofNat 64 n) (cap - (off + n)) ⋆
        (region p off ⋆ R))) m) :
    (region p cap ⋆ R) m := by
  rw [reg_split_mid_eq p cap off n hfit hmax]; fperm hm

public theorem c0ArrToByteList_fromBytes (n : Nat) (bs : List UInt8) (h : bs.length = n) :
    c0ArrToByteList (c0ArrFromBytes (c0ScalarFromBytes 8) 1 n bs) = bs := by
  unfold c0ArrToByteList
  refine c0ArrToBytes_fromBytes 1 n (c0ScalarToBytes 1 8) (c0ScalarFromBytes 8)
    (fun _ => Int.toBytes_length _ _)
    (fun s hs => by
      rcases s with _ | ⟨b, _ | _⟩ <;> try (simp at hs)
      simp only [c0ScalarToBytes, c0ScalarFromBytes, FC.ofInt_ofBytes_singleton,
        toBytes_1_bv8, UInt8.toNat_toBitVec, UInt8.ofNat_toNat])
    bs (by omega)

public theorem c0ArrToByteList_setPrefix {n : Nat} (xs : C0Arr (BitVec 8) n) (bs : List UInt8)
    (hle : bs.length ≤ n) :
    c0ArrToByteList (Spec.Ssl.HandshakeClient.c0ArrSetPrefix xs bs) =
      bs ++ (c0ArrToByteList xs).drop bs.length := by
  unfold Spec.Ssl.HandshakeClient.c0ArrSetPrefix Spec.Ssl.Tls13Enc.c0ArrSetPrefix
  refine c0ArrToByteList_fromBytes n _ ?_
  rw [List.length_append, List.length_drop, c0ArrToByteList_length]; omega

public theorem c0ArrSetPrefix_overwrite {n : Nat} (xs : C0Arr (BitVec 8) n) (b1 b2 : List UInt8)
    (h1 : b1.length ≤ n) (h2 : b2.length = b1.length) :
    Spec.Ssl.HandshakeClient.c0ArrSetPrefix
      (Spec.Ssl.HandshakeClient.c0ArrSetPrefix xs b1) b2 =
      Spec.Ssl.HandshakeClient.c0ArrSetPrefix xs b2 := by
  unfold Spec.Ssl.HandshakeClient.c0ArrSetPrefix Spec.Ssl.Tls13Enc.c0ArrSetPrefix
  congr 1
  have hlen : (b1 ++ (c0ArrToByteList xs).drop b1.length).length = n := by
    rw [List.length_append, List.length_drop, c0ArrToByteList_length]; omega
  rw [c0ArrToByteList_fromBytes n _ hlen, h2, List.drop_left]

public theorem c0Arr_get0_of_bytes {n : Nat} (xs : C0Arr (BitVec 8) n) (hn : 0 < n) (b : UInt8)
    (h : (c0ArrToByteList xs).getD 0 0 = b) : xs.get 0 = b.toBitVec := by
  have hL : xs.toList.length = n := xs.length_toList
  rcases hxs : xs.toList with _ | ⟨x0, tl⟩
  · simp [hxs] at hL; omega
  · have hbyte : c0ArrToByteList xs = UInt8.ofNat x0.toNat ::
        tl.flatMap (c0ScalarToBytes 1 8) := by
      simp [c0ArrToByteList, c0ArrToBytes, hxs, c0ScalarToBytes, toBytes_1_bv8]
    rw [hbyte] at h; simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at h
    have hx : xs.get 0 = x0 := by simp [C0Arr.get, hxs]
    rw [hx, ← h]; apply BitVec.eq_of_toNat_eq; simp

public theorem hs_sub_focus (hsPtr : BitVec 64) (hs : SSL_HANDSHAKE) (off n : Nat)
    (sub : List UInt8) (R : Mem 64 → Prop) (m : Mem 64) (hfit : off + n ≤ 2752)
    (hsl : (hs.toBytes.drop off).take n = sub) (hm : (Eq (hs.At hsPtr) ⋆ R) m) :
    (Eq (sub.At (hsPtr + BitVec.ofNat 64 off)) ⋆
      (Eq ((hs.toBytes.drop (off + n)).At (hsPtr + BitVec.ofNat 64 off + BitVec.ofNat 64 n)) ⋆
        (Eq ((hs.toBytes.take off).At hsPtr) ⋆ R))) m := by
  have hf := sep_slice_focus hsPtr hs.toBytes 2752 off n R m
    (SSL_HANDSHAKE.toBytes_length hs) hfit (by decide) hm
  rwa [hsl] at hf

public theorem hs_sub_unfocus (hsPtr : BitVec 64) (hs hs' : SSL_HANDSHAKE) (off n : Nat)
    (sub' : List UInt8) (R : Mem 64 → Prop) (m : Mem 64) (hfit : off + n ≤ 2752)
    (hL : sub'.length = n)
    (hset : hs.toBytes.take off ++ sub' ++ hs.toBytes.drop (off + n) = hs'.toBytes)
    (hm : (Eq (sub'.At (hsPtr + BitVec.ofNat 64 off)) ⋆
      (Eq ((hs.toBytes.drop (off + n)).At (hsPtr + BitVec.ofNat 64 off + BitVec.ofNat 64 n)) ⋆
        (Eq ((hs.toBytes.take off).At hsPtr) ⋆ R))) m) :
    (Eq (hs'.At hsPtr) ⋆ R) m := by
  have hu := slice_unfocus hsPtr hs.toBytes sub' 2752 off n R m
    (SSL_HANDSHAKE.toBytes_length hs) hL hfit (by decide) hm
  rwa [hset] at hu

public theorem hs_arr_prefix_focus (hsPtr : BitVec 64) (hs : SSL_HANDSHAKE) (off cap n : Nat)
    (R : Mem 64 → Prop) (m : Mem 64) (hfit : off + cap ≤ 2752) (hle : n ≤ cap)
    (hm : (Eq (hs.At hsPtr) ⋆ R) m) :
    (region (hsPtr + BitVec.ofNat 64 off) n ⋆
      (Eq ((hs.toBytes.drop (off + n)).At (hsPtr + BitVec.ofNat 64 off + BitVec.ofNat 64 n)) ⋆
        (Eq ((hs.toBytes.take off).At hsPtr) ⋆ R))) m :=
  sep_mono (fun _ h => ⟨_, List.length_take_of_le
    (by rw [List.length_drop, SSL_HANDSHAKE.toBytes_length]; omega), h.symm⟩)
    (sep_slice_focus hsPtr hs.toBytes 2752 off n R m
      (SSL_HANDSHAKE.toBytes_length hs) (by omega) (by decide) hm)

public theorem hs_arr_prefix_unfocus {cap : Nat} (hsPtr : BitVec 64) (hs hs' : SSL_HANDSHAKE)
    (off : Nat) (arr : C0Arr (BitVec 8) cap) (bs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hfit : off + cap ≤ 2752) (hle : bs.length ≤ cap)
    (hslice : (hs.toBytes.drop off).take cap = c0ArrToByteList arr)
    (hset : hs.toBytes.take off ++
      c0ArrToByteList (Spec.Ssl.HandshakeClient.c0ArrSetPrefix arr bs) ++
      hs.toBytes.drop (off + cap) = hs'.toBytes)
    (hm : (Eq (bs.At (hsPtr + BitVec.ofNat 64 off)) ⋆
      (Eq ((hs.toBytes.drop (off + bs.length)).At
        (hsPtr + BitVec.ofNat 64 off + BitVec.ofNat 64 bs.length)) ⋆
        (Eq ((hs.toBytes.take off).At hsPtr) ⋆ R))) m) :
    (Eq (hs'.At hsPtr) ⋆ R) m := by
  have hu := slice_unfocus hsPtr hs.toBytes bs 2752 off bs.length R m
    (SSL_HANDSHAKE.toBytes_length hs) rfl (by omega) (by decide) hm
  have heq : hs.toBytes.take off ++ bs ++ hs.toBytes.drop (off + bs.length) = hs'.toBytes := by
    rw [← hset, c0ArrToByteList_setPrefix arr bs hle, ← hslice]
    have hdrop : ((hs.toBytes.drop off).take cap).drop bs.length ++ hs.toBytes.drop (off + cap) =
        hs.toBytes.drop (off + bs.length) := by
      have htkLen : ((hs.toBytes.drop off).take cap).length = cap :=
        List.length_take_of_le (by rw [List.length_drop, SSL_HANDSHAKE.toBytes_length]; omega)
      have h1 : hs.toBytes.drop off =
          (hs.toBytes.drop off).take cap ++ (hs.toBytes.drop off).drop cap :=
        (List.take_append_drop cap (hs.toBytes.drop off)).symm
      have h2 := congrArg (List.drop bs.length) h1
      rw [List.drop_drop, List.drop_append_of_le_length (by omega), List.drop_drop] at h2
      simpa [Nat.add_comm] using h2.symm
    simp only [List.append_assoc, hdrop]
  rwa [heq] at hu

/-! ## 4. `BytesReadableDisj`, `BytesReadable`, & `recBuffersAlias` Helpers -/

public theorem bytesReadableDisj_to_memcpy (ro : RoState) (R : Mem 64 → Prop) (m : Mem 64)
    (p : BitVec 64) (bs : List UInt8) (h : BytesReadableDisj ro R m p bs) :
    (∀ mr, R mr → ∃ R', (Eq (bs.At p) ⋆ R') mr) ∨
    (m.inter ro.mem = ∅ ∧ ∃ R_ro, (Eq (bs.At p) ⋆ R_ro) ro.mem) := h

public theorem bytesReadableDisj_frame_l (ro : RoState) (A R : Mem 64 → Prop) (m : Mem 64)
    (p : BitVec 64) (bs : List UInt8) (h : BytesReadableDisj ro R m p bs) :
    BytesReadableDisj ro (A ⋆ R) m p bs := by
  rcases h with hram | hro
  · left; intro mr hmr
    obtain ⟨mA, mR, hu, hd, hA, hR⟩ := sep_iff.mp hmr
    obtain ⟨R', hR'⟩ := hram mR hR
    have h1 : (A ⋆ (Eq (bs.At p) ⋆ R')) mr := sep_iff.mpr ⟨mA, mR, hu, hd, hA, hR'⟩
    exact ⟨A ⋆ R', by fperm h1⟩
  · exact Or.inr hro

public theorem bytesReadableDisj_frame_r (ro : RoState) (R B : Mem 64 → Prop) (m : Mem 64)
    (p : BitVec 64) (bs : List UInt8) (h : BytesReadableDisj ro R m p bs) :
    BytesReadableDisj ro (R ⋆ B) m p bs := by
  rcases h with hram | hro
  · left; intro mr hmr
    obtain ⟨mR, mB, hu, hd, hR, hB⟩ := sep_iff.mp hmr
    obtain ⟨R', hR'⟩ := hram mR hR
    have h1 : ((Eq (bs.At p) ⋆ R') ⋆ B) mr := sep_iff.mpr ⟨mR, mB, hu, hd, hR', hB⟩
    exact ⟨R' ⋆ B, by fperm h1⟩
  · exact Or.inr hro

public theorem bytesReadableDisj_to_bytesReadable (ro : RoState) (P R : Mem 64 → Prop)
    (m : Mem 64) (p : BitVec 64) (bs : List UInt8)
    (hm : (P ⋆ R) m) (h : BytesReadableDisj ro R m p bs) :
    BytesReadable ro m p bs := by
  rcases h with hram | hro
  · left
    obtain ⟨mP, mR, hu, hd, hP, hR⟩ := sep_iff.mp hm
    obtain ⟨R', hR'⟩ := hram mR hR
    have h1 : (P ⋆ (Eq (bs.At p) ⋆ R')) m := sep_iff.mpr ⟨mP, mR, hu, hd, hP, hR'⟩
    exact ⟨P ⋆ R', by fperm h1⟩
  · exact Or.inr hro

public theorem bytesReadableDisj_of_mem_eq (ro : RoState) (R : Mem 64 → Prop)
    (m1 m2 : Mem 64) (p : BitVec 64) (bs : List UInt8)
    (hd2 : m2.inter ro.mem = ∅) (h : BytesReadableDisj ro R m1 p bs) :
    BytesReadableDisj ro R m2 p bs := by
  rcases h with hram | ⟨_, hro⟩
  · exact Or.inl hram
  · exact Or.inr ⟨hd2, hro⟩

public theorem bytesReadableDisj_of_sep (ro : RoState) (R : Mem 64 → Prop) (m : Mem 64)
    (p : BitVec 64) (bs : List UInt8) :
    BytesReadableDisj ro (Eq (bs.At p) ⋆ R) m p bs :=
  Or.inl fun _ hmr => ⟨R, hmr⟩

public theorem bytesReadable_slice (ro : RoState) (m : Mem 64) (p : BitVec 64)
    (bs : List UInt8) (off n : Nat) (hfit : off + n ≤ bs.length) (hmax : bs.length < 2 ^ 64)
    (h : BytesReadable ro m p bs) :
    BytesReadable ro m (p + BitVec.ofNat 64 off) ((bs.drop off).take n) := by
  rcases h with ⟨R, hm⟩ | ⟨hdisj, R_ro, hro⟩
  · left
    have hf := sep_slice_focus p bs bs.length off n R m rfl hfit hmax hm
    exact ⟨_, hf⟩
  · right
    have hf := sep_slice_focus p bs bs.length off n R_ro ro.mem rfl hfit hmax hro
    exact ⟨hdisj, _, hf⟩

public theorem bytesReadableDisj_slice (ro : RoState) (R : Mem 64 → Prop) (m : Mem 64)
    (p : BitVec 64) (bs : List UInt8) (off n : Nat) (hfit : off + n ≤ bs.length)
    (hmax : bs.length < 2 ^ 64) (h : BytesReadableDisj ro R m p bs) :
    BytesReadableDisj ro R m (p + BitVec.ofNat 64 off) ((bs.drop off).take n) := by
  rcases h with hram | ⟨hdisj, R_ro, hro⟩
  · left; intro mr hmr
    obtain ⟨R', hR'⟩ := hram mr hmr
    have hf := sep_slice_focus p bs bs.length off n R' mr rfl hfit hmax hR'
    exact ⟨_, hf⟩
  · right
    have hf := sep_slice_focus p bs bs.length off n R_ro ro.mem rfl hfit hmax hro
    exact ⟨hdisj, _, hf⟩

public theorem bytesReadable_load_byte (ro : RoState) (m : Mem 64) (p : BitVec 64)
    (bs : List UInt8) (off : Nat) (hfit : off < bs.length) (hmax : bs.length < 2 ^ 64)
    (h : BytesReadable ro m p bs) :
    loadVal (roLoadMem ro.mem m) i8 (p + BitVec.ofNat 64 off) = some (bs[off]'hfit).toBitVec := by
  rcases h with ⟨R, hm⟩ | ⟨hdisj, R_ro, hro⟩
  · exact load_byte_off_ro ro p bs bs.length off R m rfl hfit hmax hm
  · exact load_byte_off_ro_mem ro p bs bs.length off R_ro m hdisj rfl hfit hmax hro

public theorem bytesReadable_load_byte0 (ro : RoState) (m : Mem 64) (p : BitVec 64)
    (bs : List UInt8) (hfit : 0 < bs.length) (hmax : bs.length < 2 ^ 64)
    (h : BytesReadable ro m p bs) :
    loadVal (roLoadMem ro.mem m) i8 p = some (bs[0]'hfit).toBitVec := by
  simpa [BitVec.add_zero] using bytesReadable_load_byte ro m p bs 0 hfit hmax h

private theorem sep_byte_conflict {p : BitVec 64} {b1 b2 : UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq ([b1].At p) ⋆ Eq ([b2].At p) ⋆ R) m) : False := by
  have hm0 : (cell (t := i8) p b1.toBitVec ⋆ (cell (t := i8) p b2.toBitVec ⋆ R)) m := by
    rw [byte_At_eq_cell_i8, byte_At_eq_cell_i8] at hm; fperm hm
  obtain ⟨_, hm'⟩ := store_cell (t := i8) (b2.toBitVec + 1#8) (by decide) hm0
  have h1 := loadVal_cell (t := i8) (by decide) hm'
  have h2 := loadVal_cell (t := i8) (by decide)
    (by fperm hm' : (cell (t := i8) p b2.toBitVec ⋆ (cell (t := i8) p (b2.toBitVec + 1#8) ⋆ R)) _)
  have heq : b2.toBitVec + 1#8 = b2.toBitVec := Option.some.inj (h1.symm.trans h2)
  have hnat := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add] at hnat
  have hlt := b2.toBitVec.isLt
  simp only [BitVec.toNat_ofNat] at hnat; omega

private theorem sep_bytes_no_overlap {a b : BitVec 64} {bsa bsb : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (haL : bsa.length < 2 ^ 64) (hbL : bsb.length < 2 ^ 64)
    (hm : (Eq (bsa.At a) ⋆ Eq (bsb.At b) ⋆ R) m) (ka kb : Nat)
    (hka : ka < bsa.length) (hkb : kb < bsb.length)
    (heq : a + BitVec.ofNat 64 ka = b + BitVec.ofNat 64 kb) : False := by
  have hfa := sep_slice_focus a bsa bsa.length ka 1 (Eq (bsb.At b) ⋆ R) m rfl (by omega) haL
    (by fperm hm)
  rw [List.drop_eq_getElem_cons hka, List.take_succ_cons, List.take_zero] at hfa
  have hfb := sep_slice_focus b bsb bsb.length kb 1
    (Eq ([bsa[ka]'hka].At (a + BitVec.ofNat 64 ka)) ⋆
      Eq ((bsa.drop (ka + 1)).At (a + BitVec.ofNat 64 ka + 1#64)) ⋆
      Eq ((bsa.take ka).At a) ⋆ R) m rfl (by omega) hbL (by fperm hfa)
  rw [List.drop_eq_getElem_cons hkb, List.take_succ_cons, List.take_zero, ← heq] at hfb
  exact sep_byte_conflict (p := a + BitVec.ofNat 64 ka) (b1 := bsb[kb]'hkb) (b2 := bsa[ka]'hka)
    (R := Eq ((bsb.drop (kb + 1)).At (a + BitVec.ofNat 64 ka + 1#64)) ⋆
      Eq ((bsb.take kb).At b) ⋆
      Eq ((bsa.drop (ka + 1)).At (a + BitVec.ofNat 64 ka + 1#64)) ⋆
      Eq ((bsa.take ka).At a) ⋆ R) (by fperm hfb)

public theorem recBuffersAlias_false_of_sep {a b : BitVec 64} {na nb : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hna : na < 2 ^ 64) (hnb : nb < 2 ^ 64)
    (hm : (region a na ⋆ region b nb ⋆ R) m) :
    recBuffersAlias a (BitVec.ofNat 64 na) b (BitVec.ofNat 64 nb) = false := by
  unfold recBuffersAlias
  by_cases h0 : na = 0 ∨ nb = 0
  · rcases h0 with rfl | rfl <;> simp
  · simp only [not_or] at h0; rcases h0 with ⟨hna0, hnb0⟩
    have hnaNz : (BitVec.ofNat 64 na == 0#64) = false := beq_false_of_ne (fun h => hna0 (by
      have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt hna] at this; exact this))
    have hnbNz : (BitVec.ofNat 64 nb == 0#64) = false := beq_false_of_ne (fun h => hnb0 (by
      have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt hnb] at this; exact this))
    simp only [hnaNz, hnbNz, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨bsa, hbaL, hm1⟩ := region_sep_elim (by fperm hm : (region a na ⋆ (region b nb ⋆ R)) m)
    obtain ⟨bsb, hbbL, hm2⟩ := region_sep_elim
      (by fperm hm1 : (region b nb ⋆ (Eq (bsa.At a) ⋆ R)) m)
    have hboth : (Eq (bsa.At a) ⋆ Eq (bsb.At b) ⋆ R) m := by fperm hm2
    have hne : a ≠ b := fun h => by
      subst h
      exact sep_bytes_no_overlap (by omega) (by omega) hboth 0 0 (by omega) (by omega) rfl
    simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : a.ult b = true
    · simp only [hlt, ↓reduceIte]
      cases hult : (b - a).ult (BitVec.ofNat 64 na) with
      | false => rfl
      | true =>
        exfalso
        have hk : (b - a).toNat < bsa.length := by
          have := bv_ult_true_lt hult
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hna] at this; omega
        have heq : a + BitVec.ofNat 64 (b - a).toNat = b + BitVec.ofNat 64 0 := by
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_zero]
          apply BitVec.eq_of_toNat_eq
          have hb := b.isLt; have hba := bv_ult_true_lt hlt
          rw [BitVec.toNat_add, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega),
            Nat.add_sub_cancel' (by omega), Nat.mod_eq_of_lt hb]
        exact sep_bytes_no_overlap (by omega) (by omega) hboth (b - a).toNat 0 hk (by omega) heq
    · simp only [hlt, Bool.false_eq_true, ↓reduceIte]
      cases hult : (a - b).ult (BitVec.ofNat 64 nb) with
      | false => rfl
      | true =>
        exfalso
        have hk : (a - b).toNat < bsb.length := by
          have := bv_ult_true_lt hult
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnb] at this; omega
        have hle : b.toNat ≤ a.toNat := by
          cases h : a.ult b with
          | true => exact absurd h hlt
          | false => exact bv_ult_false_le h
        have heq : a + BitVec.ofNat 64 0 = b + BitVec.ofNat 64 (a - b).toNat := by
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_zero]
          apply BitVec.eq_of_toNat_eq
          have ha := a.isLt
          rw [BitVec.toNat_add, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hle),
            Nat.add_sub_cancel' hle, Nat.mod_eq_of_lt ha]
        exact sep_bytes_no_overlap (by omega) (by omega) hboth 0 (a - b).toNat (by omega) hk heq

/-! ## 5. ALPN, Open-Outcome, & Transcript Bridge Lemmas -/

public theorem validAlpnListAux_mono (bs : List UInt8) (p f1 f2 : Nat)
    (hf1 : bs.length - p ≤ f1) (hf2 : bs.length - p ≤ f2) :
    validAlpnListAux bs p f1 = validAlpnListAux bs p f2 := by
  induction f1 generalizing p f2 with
  | zero =>
    cases f2 with
    | zero => rfl
    | succ _ => simp [validAlpnListAux, show ¬ (p < bs.length) by omega]
  | succ f1' ih =>
    cases f2 with
    | zero => simp [validAlpnListAux, show ¬ (p < bs.length) by omega]
    | succ f2' =>
      simp only [validAlpnListAux]; split
      · rename_i hlt; split
        · rfl
        · rename_i hok; simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hok
          exact ih (p + 1 + (bs[p]'hlt).toNat) f2' (by omega) (by omega)
      · rfl

public theorem bsslOpenOutcome_eq_tlsRecordOpenBsslWire (c : Tls13Cipher)
    (keys : Tls13TrafficKeys) (seq : UInt64) (b0 b1 b2 b3 b4 : UInt8) (rest : List UInt8)
    (hmatch : rest.length = b3.toNat * 256 + b4.toNat)
    (hb0 : b0 = ssl3RtApplicationData)
    (hlo : 16 ≤ b3.toNat * 256 + b4.toNat)
    (hhi : b3.toNat * 256 + b4.toNat - 16 ≤ tls13MaxInnerPlainLen) :
    bsslOpenOutcome c keys seq (b0 :: b1 :: b2 :: b3 :: b4 :: rest) =
      tlsRecordOpenBsslWire c keys seq (b0 :: b1 :: b2 :: b3 :: b4 :: rest) := by
  subst hb0
  unfold bsslOpenOutcome tlsRecordOpenBsslWire
  have h2 : ¬ (b3.toNat * 256 + b4.toNat > bsslMaxEncryptedLen) := by
    dsimp only [bsslMaxEncryptedLen, tls13MaxInnerPlainLen] at *; omega
  have h3 : ¬ (5 + (b3.toNat * 256 + b4.toNat) > tls13MaxWireCipherLen) := by
    dsimp only [tls13MaxWireCipherLen, tls13MaxInnerPlainLen] at *; omega
  have h4 : ¬ (b3.toNat * 256 + b4.toNat < 16) := by omega
  have h5 : ¬ (b3.toNat * 256 + b4.toNat - 16 > tls13MaxInnerPlainLen) := by omega
  simp only [hmatch, bne_self_eq_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
    h2, h3, h4, h5]
  by_cases hv : (b1 != 0x03 || b2 != 0x03) = true
  · simp [hv]
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    rfl

private theorem sep_bytes_concat {p : BitVec 64} {n1 n2 : Nat} {P1 P2 : Mem 64 → Prop}
    (h1 : ∀ m1, P1 m1 → ∃ bs1 : List UInt8, bs1.length = n1 ∧ m1 = bs1.At p)
    (h2 : ∀ m2, P2 m2 → ∃ bs2 : List UInt8, bs2.length = n2 ∧
      m2 = bs2.At (p + BitVec.ofNat 64 n1))
    (hmax : n1 + n2 ≤ 2 ^ 64) (m : Mem 64) (hm : (P1 ⋆ P2) m) :
    ∃ bs : List UInt8, bs.length = n1 + n2 ∧ m = bs.At p := by
  obtain ⟨m1, m2, hu, hd, hp1, hp2⟩ := sep_iff.mp hm
  obtain ⟨bs1, hl1, rfl⟩ := h1 m1 hp1
  obtain ⟨bs2, hl2, rfl⟩ := h2 m2 hp2
  have hsep : (Eq (bs1.At p) ⋆ Eq (bs2.At (p + BitVec.ofNat 64 n1))) m :=
    sep_iff.mpr ⟨bs1.At p, bs2.At (p + BitVec.ofNat 64 n1), hu, hd, rfl, rfl⟩
  rw [← hl1, ← Mem.At_append_sep bs1 bs2 p (by omega)] at hsep
  exact ⟨bs1 ++ bs2, by simp [hl1, hl2], hsep.symm⟩

private theorem cell_to_bytes {t : Ty} (q : BitVec 64) (v : Val t) (m0 : Mem 64)
    (hc : cell (t := t) q v m0) :
    ∃ bs : List UInt8, bs.length = t.bytes ∧ m0 = bs.At q :=
  ⟨Int.toBytes t.bytes (BitVec.setWidth (8 * t.bytes) (toBits t v)).toInt,
    Int.toBytes_length _ _, hc.symm⟩

private theorem transcriptHdrMem_to_bytes {p mdPtr : BitVec 64} {atp err : BitVec 32}
    {bl bc bp : BitVec 64} {m : Mem 64}
    (hm : TranscriptHdrMem p mdPtr atp err bl bc bp m) :
    ∃ bs : List UInt8, bs.length = 40 ∧ m = bs.At p := by
  unfold TranscriptHdrMem at hm
  simp only [cell64_eq_cell] at hm
  have h8 := sep_bytes_concat (p := p) (n1 := 8) (n2 := 4)
    (cell_to_bytes (t := i64) p mdPtr) (cell_to_bytes (t := i32) (p + 8#64) atp) (by decide)
  have h12 := sep_bytes_concat (p := p) (n1 := 12) (n2 := 4)
    h8 (cell_to_bytes (t := i32) (p + 12#64) err) (by decide)
  have h16 := sep_bytes_concat (p := p) (n1 := 16) (n2 := 8)
    h12 (cell_to_bytes (t := i64) (p + 16#64) bl) (by decide)
  have h24 := sep_bytes_concat (p := p) (n1 := 24) (n2 := 8)
    h16 (cell_to_bytes (t := i64) (p + 24#64) bc) (by decide)
  have h32 := sep_bytes_concat (p := p) (n1 := 32) (n2 := 8)
    h24 (cell_to_bytes (t := i64) (p + 32#64) bp) (by decide)
  exact h32 m (by fperm hm)

private theorem array_to_bytes {w b : Nat} (hbw : (Ty.bits w).bytes = b) :
    ∀ (p : BitVec 64) (xs : List (BitVec w)) (m : Mem 64),
      b * xs.length ≤ 2 ^ 64 → array (t := .bits w) p xs m →
      ∃ bs : List UInt8, bs.length = b * xs.length ∧ m = bs.At p
  | p, [], m, _, hm => by
    rw [array_nil, emp_iff] at hm
    have hnil : (([] : List UInt8).At p) = ∅ := by
      have hsp := Mem.At_append_sep ([] : List UInt8) [] p (by decide)
      simp only [List.length_nil, List.nil_append, BitVec.add_zero] at hsp
      have h2 : (Eq (([] : List UInt8).At p) ⋆ Eq (([] : List UInt8).At p))
          (([] : List UInt8).At p) := by rw [← hsp]
      obtain ⟨_, _, _, hd, rfl, hm2⟩ := sep_iff.mp h2
      rw [← hm2] at hd
      have hinter : (([] : List UInt8).At p).inter (([] : List UInt8).At p) =
          ([] : List UInt8).At p := by
        ext k a; simp [Std.ExtHashMap.getElem?_inter]
        intro h; exact Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [h])
      exact hinter.symm.trans hd
    exact ⟨[], rfl, hm.trans hnil.symm⟩
  | p, x :: xs, m, hmax, hm => by
    have hle : b * xs.length ≤ b * (xs.length + 1) := Nat.mul_le_mul_left b (Nat.le_succ _)
    have htail : ∀ m2, array (t := .bits w) (p + BitVec.ofNat 64 b) xs m2 →
        ∃ bs : List UInt8, bs.length = b * xs.length ∧ m2 = bs.At (p + BitVec.ofNat 64 b) :=
      fun m2 hm2 => array_to_bytes hbw (p + BitVec.ofNat 64 b) xs m2
        (by simp [List.length_cons] at hmax; omega) hm2
    have hhd : ∀ m1, cell (t := .bits w) p x m1 →
        ∃ bs : List UInt8, bs.length = b ∧ m1 = bs.At p :=
      fun m1 hc => by
        obtain ⟨bs, hl, heq⟩ := cell_to_bytes (t := .bits w) p x m1 hc
        exact ⟨bs, hl.trans hbw, heq⟩
    rw [array_cons, hbw] at hm
    obtain ⟨bs, hl, heq⟩ := sep_bytes_concat hhd htail
      (by simp [List.length_cons, Nat.mul_succ] at hmax ⊢; omega) m hm
    exact ⟨bs, by simp [List.length_cons, Nat.mul_succ]; omega, heq⟩

private theorem hashCtxMem_to_bytes {h : Tls13Hash} {acc : List UInt8} {p : BitVec 64} {m : Mem 64}
    (hm : HashCtxMem h acc p m) :
    ∃ bs : List UInt8, bs.length = 208 ∧ m = bs.At p := by
  cases h with
  | sha256 =>
    unfold HashCtxMem Sha256CtxMem at hm
    dsimp only at hm
    have htailL : (LeanQbe.T.Examples.Crypto.HmacHkdf.sha256Tail acc).length = acc.length % 64 := by
      simp [LeanQbe.T.Examples.Crypto.HmacHkdf.sha256Tail, List.length_drop]; omega
    have hmod : acc.length % 64 < 64 := Nat.mod_lt _ (by decide)
    have hchainL : (LeanQbe.T.Examples.Crypto.HmacHkdf.sha256Chain acc).toWords.length = 8 := rfl
    have h32' : ∀ m0, array (t := i32) p
        (LeanQbe.T.Examples.Crypto.HmacHkdf.sha256Chain acc).toWords m0 →
        ∃ bs : List UInt8, bs.length = 32 ∧ m0 = bs.At p := fun m0 h0 => by
      obtain ⟨bs, hl, heq⟩ := array_to_bytes (w := 32) (b := 4) rfl p _ m0
        (by rw [hchainL]; decide) h0
      exact ⟨bs, by rw [hchainL] at hl; exact hl, heq⟩
    have h36 := sep_bytes_concat (p := p) (n1 := 32) (n2 := 4) h32'
      (cell_to_bytes (t := i32) (p + 32#64) (BitVec.ofNat 32 (acc.length * 8))) (by decide)
    have h40 := sep_bytes_concat (p := p) (n1 := 36) (n2 := 4) h36
      (cell_to_bytes (t := i32) (p + 36#64) (BitVec.ofNat 32 (acc.length * 8 / 2 ^ 32)))
      (by decide)
    have h40r := sep_bytes_concat (p := p) (n1 := 40) (n2 := acc.length % 64) h40
      (fun _ (heq : (LeanQbe.T.Examples.Crypto.HmacHkdf.sha256Tail acc).At (p + 40#64) = _) =>
        ⟨_, htailL, heq.symm⟩) (by omega)
    have h104 := sep_bytes_concat (p := p) (n1 := 40 + acc.length % 64) (n2 := 64 - acc.length % 64)
      h40r
      (fun m2 (hreg : region (p + 40#64 + BitVec.ofNat 64 (acc.length % 64))
          (64 - acc.length % 64) m2) =>
        let ⟨bs, hl, heq⟩ := hreg
        ⟨bs, hl, by
          rw [heq, show p + BitVec.ofNat 64 (40 + acc.length % 64) =
            p + 40#64 + BitVec.ofNat 64 (acc.length % 64) by
            rw [BitVec.add_assoc, bv64_ofNat_add_eq (by omega)]]⟩) (by omega)
    have h104' : ∀ m0, (((array (t := i32) p _ ⋆ cell (t := i32) (p + 32#64) _ ⋆
        cell (t := i32) (p + 36#64) _) ⋆
        Eq ((LeanQbe.T.Examples.Crypto.HmacHkdf.sha256Tail acc).At (p + 40#64))) ⋆
        region (p + 40#64 + BitVec.ofNat 64 (acc.length % 64)) (64 - acc.length % 64)) m0 →
        ∃ bs : List UInt8, bs.length = 104 ∧ m0 = bs.At p := fun m0 hm0 => by
      obtain ⟨bs, hl, heq⟩ := h104 m0 hm0; exact ⟨bs, by omega, heq⟩
    have h108 := sep_bytes_concat (p := p) (n1 := 104) (n2 := 4) h104'
      (cell_to_bytes (t := i32) (p + 104#64) (BitVec.ofNat 32 (acc.length % 64))) (by decide)
    have h112 := sep_bytes_concat (p := p) (n1 := 108) (n2 := 4) h108
      (cell_to_bytes (t := i32) (p + 108#64) 32#32) (by decide)
    have h208 := sep_bytes_concat (p := p) (n1 := 112) (n2 := 96) h112
      (fun m2 (hreg : region (p + 112#64) 96 m2) =>
        let ⟨bs, hl, heq⟩ := hreg; ⟨bs, hl, heq⟩) (by decide)
    exact h208 m (by fperm hm)
  | sha384 =>
    unfold HashCtxMem Sha384CtxMem at hm
    dsimp only at hm
    have htailL : (sha384Tail acc).length = acc.length % 128 := by
      simp [sha384Tail, List.length_drop]; omega
    have hmod : acc.length % 128 < 128 := Nat.mod_lt _ (by decide)
    have hchainL : (sha384Chain acc).toList.length = 8 := rfl
    have h64 : ∀ m0, array64 p (sha384Chain acc).toList m0 →
        ∃ bs : List UInt8, bs.length = 64 ∧ m0 = bs.At p := fun m0 h0 => by
      rw [array64_eq_array] at h0
      obtain ⟨bs, hl, heq⟩ := array_to_bytes (w := 64) (b := 8) rfl p (sha384Chain acc).toList m0
        (by rw [hchainL]; decide) h0
      exact ⟨bs, by rw [hchainL] at hl; exact hl, heq⟩
    have h16 : ∀ m0, array64 (p + 64#64)
        [packSha512Meta (acc.length % 128) 48 (acc.length / 2 ^ 64),
          BitVec.ofNat 64 acc.length] m0 →
        ∃ bs : List UInt8, bs.length = 16 ∧ m0 = bs.At (p + 64#64) := fun m0 h0 => by
      rw [array64_eq_array] at h0
      obtain ⟨bs, hl, heq⟩ := array_to_bytes (w := 64) (b := 8) rfl (p + 64#64) _ m0
        (by simp) h0
      exact ⟨bs, hl, heq⟩
    have h80 := sep_bytes_concat (p := p) (n1 := 64) (n2 := 16) h64 h16 (by decide)
    have h80r := sep_bytes_concat (p := p) (n1 := 80) (n2 := acc.length % 128) h80
      (fun _ (heq : (sha384Tail acc).At (p + 80#64) = _) => ⟨_, htailL, heq.symm⟩) (by omega)
    have h208 := sep_bytes_concat (p := p) (n1 := 80 + acc.length % 128)
      (n2 := 128 - acc.length % 128) h80r
      (fun m2 (hreg : region (p + 80#64 + BitVec.ofNat 64 (acc.length % 128))
          (128 - acc.length % 128) m2) =>
        let ⟨bs, hl, heq⟩ := hreg
        ⟨bs, hl, by
          rw [heq, show p + BitVec.ofNat 64 (80 + acc.length % 128) =
            p + 80#64 + BitVec.ofNat 64 (acc.length % 128) by
            rw [BitVec.add_assoc, bv64_ofNat_add_eq (by omega)]]⟩) (by omega)
    obtain ⟨bs, hl, heq⟩ := h208 m (by fperm hm)
    exact ⟨bs, by omega, heq⟩

public theorem transcriptStructMem_to_struct {ro : RoState} {trPtr bufPtr : BitVec 64}
    {bt : BufferedTranscript} {cid? : Option Tls13Cipher} {m : Mem 64}
    (hm : TranscriptStructMem ro trPtr bt cid? bufPtr m) :
    ∃ tr : SSL_TRANSCRIPT, m = tr.At trPtr ∧ tr.buffer = bufPtr ∧
      tr.buffer_len = BitVec.ofNat 64 bt.buffer.length ∧
      tr.buffer_cap = BitVec.ofNat 64 bt.bufferCap := by
  have hfold : ∀ {mdPtr : BitVec 64} {atp err : BitVec 32} {P : Mem 64 → Prop},
      (∀ m2, P m2 → ∃ bs : List UInt8, bs.length = 208 ∧ m2 = bs.At (trPtr + 40#64)) →
      (TranscriptHdrMem trPtr mdPtr atp err (BitVec.ofNat 64 bt.buffer.length)
        (BitVec.ofNat 64 bt.bufferCap) bufPtr ⋆ P) m →
      ∃ tr : SSL_TRANSCRIPT, m = tr.At trPtr ∧ tr.buffer = bufPtr ∧
        tr.buffer_len = BitVec.ofNat 64 bt.buffer.length ∧
        tr.buffer_cap = BitVec.ofNat 64 bt.bufferCap := by
    intro mdPtr atp err P hP hm0
    obtain ⟨bs, hl, heq⟩ := sep_bytes_concat (p := trPtr) (n1 := 40) (n2 := 208)
      (fun _ => transcriptHdrMem_to_bytes) hP (by decide) m hm0
    let tr := SSL_TRANSCRIPT.fromBytes bs
    have htrBytes : tr.toBytes = bs := SSL_TRANSCRIPT.toBytes_fromBytes bs hl
    have hmEq : m = tr.At trPtr := by rw [heq, ← htrBytes]
    have hLoadEq : ∀ (off : Nat) (v1 v2 : BitVec 64),
        off + 8 ≤ 248 → (tr.toBytes.drop off).take 8 = Int.toBytes 8 v1.toInt →
        (cell64 (trPtr + BitVec.ofNat 64 off) v2 ⋆ fun _ => True) m → v1 = v2 := by
      intro off v1 v2 hfit hsl hc
      have h1 : loadVal m i64 (trPtr + BitVec.ofNat 64 off) = some v1 := by
        have hm0' : (Eq (tr.toBytes.At trPtr) ⋆ emp) m := by rw [sep_emp]; exact hmEq.symm
        have hf := sep_slice_focus trPtr tr.toBytes 248 off 8 emp m
          (SSL_TRANSCRIPT.toBytes_length tr) hfit (by decide) hm0'
        rw [hsl] at hf
        rw [loadVal_toBytes_bits (n := 64) (by decide) hf, BitVec.ofInt_toInt]
      have h2 : loadVal m i64 (trPtr + BitVec.ofNat 64 off) = some v2 :=
        loadVal_cell (t := i64) (by decide) hc
      exact Option.some.inj (h1.symm.trans h2)
    have hbuf : tr.buffer = bufPtr := hLoadEq 32 tr.buffer bufPtr (by decide)
      (SSL_TRANSCRIPT.slice_buffer tr) (by
        unfold TranscriptHdrMem at hm0
        have : (cell64 (trPtr + 32#64) bufPtr ⋆ (cell64 trPtr mdPtr ⋆
            cell (t := i32) (trPtr + 8#64) atp ⋆ cell (t := i32) (trPtr + 12#64) err ⋆
            cell64 (trPtr + 16#64) (BitVec.ofNat 64 bt.buffer.length) ⋆
            cell64 (trPtr + 24#64) (BitVec.ofNat 64 bt.bufferCap) ⋆ P)) m := by fperm hm0
        exact sep_mono_r (fun _ _ => trivial) this)
    have hbl : tr.buffer_len = BitVec.ofNat 64 bt.buffer.length := hLoadEq 16 tr.buffer_len _
      (by decide) (SSL_TRANSCRIPT.slice_buffer_len tr) (by
        unfold TranscriptHdrMem at hm0
        have : (cell64 (trPtr + 16#64) (BitVec.ofNat 64 bt.buffer.length) ⋆ (cell64 trPtr mdPtr ⋆
            cell (t := i32) (trPtr + 8#64) atp ⋆ cell (t := i32) (trPtr + 12#64) err ⋆
            cell64 (trPtr + 24#64) (BitVec.ofNat 64 bt.bufferCap) ⋆
            cell64 (trPtr + 32#64) bufPtr ⋆ P)) m := by fperm hm0
        exact sep_mono_r (fun _ _ => trivial) this)
    have hbc : tr.buffer_cap = BitVec.ofNat 64 bt.bufferCap := hLoadEq 24 tr.buffer_cap _
      (by decide) (SSL_TRANSCRIPT.slice_buffer_cap tr) (by
        unfold TranscriptHdrMem at hm0
        have : (cell64 (trPtr + 24#64) (BitVec.ofNat 64 bt.bufferCap) ⋆ (cell64 trPtr mdPtr ⋆
            cell (t := i32) (trPtr + 8#64) atp ⋆ cell (t := i32) (trPtr + 12#64) err ⋆
            cell64 (trPtr + 16#64) (BitVec.ofNat 64 bt.buffer.length) ⋆
            cell64 (trPtr + 32#64) bufPtr ⋆ P)) m := by fperm hm0
        exact sep_mono_r (fun _ _ => trivial) this)
    exact ⟨tr, hmEq, hbuf, hbl, hbc⟩
  unfold TranscriptStructMem at hm
  rcases hm with ⟨_, _, hm⟩
  cases hmd : bt.md? with
  | none =>
    rw [hmd] at hm; rcases hm with ⟨_, hm⟩
    by_cases herr : bt.err
    · simp only [herr, ↓reduceIte] at hm
      rcases hm with ⟨_, _, _, hm0⟩
      exact hfold (fun _ ⟨bs, hl, heq⟩ => ⟨bs, hl, heq⟩) hm0
    · simp only [herr, Bool.false_eq_true, ↓reduceIte] at hm
      exact hfold (fun _ ⟨bs, hl, heq⟩ => ⟨bs, hl, heq⟩) hm
  | some h =>
    rw [hmd] at hm; rcases hm with ⟨_, _, _, _, _, _, hm⟩
    by_cases herr : bt.err
    · simp only [herr, ↓reduceIte] at hm
      rcases hm with ⟨_, _, hm0⟩
      exact hfold (fun _ ⟨bs, hl, heq⟩ => ⟨bs, hl, heq⟩) hm0
    · simp only [herr, Bool.false_eq_true, ↓reduceIte] at hm
      exact hfold (fun _ => hashCtxMem_to_bytes) hm.2

public theorem transcriptStructMem_hdr {ro : RoState} {trPtr bufPtr : BitVec 64}
    {tr : SSL_TRANSCRIPT} {bt : BufferedTranscript} {cid? : Option Tls13Cipher}
    (hm : TranscriptStructMem ro trPtr bt cid? bufPtr (tr.At trPtr)) :
    tr.buffer = bufPtr ∧ tr.buffer_len = BitVec.ofNat 64 bt.buffer.length ∧
    tr.buffer_cap = BitVec.ofNat 64 bt.bufferCap ∧
    bt.bufferCap < 2 ^ 64 ∧ bt.buffer.length ≤ bt.bufferCap := by
  have hbounds : bt.bufferCap < 2 ^ 64 ∧ bt.buffer.length ≤ bt.bufferCap :=
    ⟨hm.1, hm.2.1⟩
  obtain ⟨tr', heq, hbuf, hbl, hbc⟩ := transcriptStructMem_to_struct hm
  have hbytes : tr.toBytes = tr'.toBytes := by
    have hlen : tr.toBytes.length = tr'.toBytes.length := by
      rw [SSL_TRANSCRIPT.toBytes_length, SSL_TRANSCRIPT.toBytes_length]
    apply List.ext_getElem hlen
    intro k hk1 hk2
    have h1 := load_byte_off_ro RoState.empty trPtr tr.toBytes 248 k emp (tr.toBytes.At trPtr)
      (SSL_TRANSCRIPT.toBytes_length tr) (by rw [SSL_TRANSCRIPT.toBytes_length] at hk1; exact hk1)
      (by decide) (by rw [sep_emp])
    have h2 := load_byte_off_ro RoState.empty trPtr tr'.toBytes 248 k emp (tr'.toBytes.At trPtr)
      (SSL_TRANSCRIPT.toBytes_length tr') (by rw [SSL_TRANSCRIPT.toBytes_length] at hk2; exact hk2)
      (by decide) (by rw [sep_emp])
    change (tr.toBytes.At trPtr) = (tr'.toBytes.At trPtr) at heq
    rw [heq] at h1
    exact UInt8.eq_of_toBitVec_eq (Option.some.inj (h1.symm.trans h2))
  have htrEq : tr = tr' := by
    have := congrArg SSL_TRANSCRIPT.fromBytes hbytes
    rwa [SSL_TRANSCRIPT.fromBytes_toBytes, SSL_TRANSCRIPT.fromBytes_toBytes] at this
  subst htrEq
  exact ⟨hbuf, hbl, hbc, hbounds.1, hbounds.2⟩

public theorem trBuf_to_transcriptBufMem {tr : SSL_TRANSCRIPT} {bt : BufferedTranscript}
    {trBuf : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hne : tr.buffer ≠ 0#64) (hwf : TrBufWf tr bt trBuf)
    (hle : bt.buffer.length ≤ bt.bufferCap) (hmax : bt.bufferCap < 2 ^ 64)
    (hm : (TrBufMem tr trBuf ⋆ R) m) :
    (TranscriptBufMem tr.buffer bt ⋆ R) m := by
  rcases hwf with ⟨h0, _⟩ | ⟨_, hlen, htake⟩
  · exact absurd h0 hne
  · simp only [TrBufMem, hne, ↓reduceIte] at hm
    have htkL : (trBuf.take bt.buffer.length).length = bt.buffer.length :=
      List.length_take_of_le (by omega)
    have hsp := Mem.At_append_sep (trBuf.take bt.buffer.length) (trBuf.drop bt.buffer.length)
      tr.buffer (by simp [htkL, List.length_drop, hlen]; omega)
    rw [List.take_append_drop, htkL, htake] at hsp
    rw [hsp] at hm
    have hm1 : (Eq ((trBuf.drop bt.buffer.length).At
        (tr.buffer + BitVec.ofNat 64 bt.buffer.length)) ⋆
        (Eq (bt.buffer.At tr.buffer) ⋆ R)) m := by fperm hm
    have hm2 := sep_mono (P' := region (tr.buffer + BitVec.ofNat 64 bt.buffer.length)
      (bt.bufferCap - bt.buffer.length))
      (fun _ hx => ⟨trBuf.drop bt.buffer.length, by simp [hlen], hx.symm⟩) hm1
    unfold TranscriptBufMem; fperm hm2

public theorem hsAeadVtablesRo_of_wireInv {ro : RoState} {hsPtr : BitVec 64}
    {hs : SSL_HANDSHAKE} {bt : BufferedTranscript} {cid? : Option Tls13Cipher}
    {rdAead? wrAead? : Option (Tls13Cipher × Tls13TrafficKeys)} {m : Mem 64}
    (hdisj : m.inter ro.mem = ∅)
    (hinv : HsWireInv ro hsPtr hs bt cid? rdAead? wrAead?) :
    HsAeadVtablesRo ro m hs := by
  have ⟨_, _, _, _, hrd, hwr, _⟩ := hinv
  refine ⟨fun hne => ⟨hdisj, ?_⟩, fun hne => ⟨hdisj, ?_⟩⟩
  · cases rdAead? with
    | none => exact absurd hrd hne
    | some _ => exact hrd.2
  · cases wrAead? with
    | none => exact absurd hwr hne
    | some _ => exact hwr.2

public theorem hsTrWipe_split {ro : RoState} {hsPtr : BitVec 64} {hs : SSL_HANDSHAKE}
    {bt : BufferedTranscript} {cid? : Option Tls13Cipher}
    {trBuf : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hTrStruct : TranscriptStructMem ro (hsPtr + 48#64) bt cid? hs.transcript.buffer
      (hs.transcript.At (hsPtr + 48#64)))
    (hwf : TrBufWf hs.transcript bt trBuf)
    (hm : (TrBufMem hs.transcript trBuf ⋆ R) m) :
    (HsTrWipePre hs ⋆
      (if hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64 then
        Eq ((trBuf.drop hs.transcript.buffer_len.toNat).At
          (hs.transcript.buffer + hs.transcript.buffer_len))
       else TrBufMem hs.transcript trBuf) ⋆ R) m := by
  have ⟨_, hbl, _, hcapLt, hle⟩ := transcriptStructMem_hdr hTrStruct
  by_cases hcond : hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64
  · rw [HsTrWipePre, ite_eq_left hcond, ite_eq_left hcond]
    rcases hwf with ⟨h0, _⟩ | ⟨hne, hlen, _⟩
    · exact absurd h0 hcond.1
    · simp only [TrBufMem, hne, ↓reduceIte] at hm
      have hblNat : hs.transcript.buffer_len.toNat = bt.buffer.length := by
        rw [hbl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have htkL : (trBuf.take hs.transcript.buffer_len.toNat).length =
          hs.transcript.buffer_len.toNat := List.length_take_of_le (by omega)
      have hsp := Mem.At_append_sep (trBuf.take hs.transcript.buffer_len.toNat)
        (trBuf.drop hs.transcript.buffer_len.toNat) hs.transcript.buffer
        (by simp [htkL, List.length_drop, hlen]; omega)
      rw [List.take_append_drop, htkL,
        show BitVec.ofNat 64 hs.transcript.buffer_len.toNat = hs.transcript.buffer_len from
          by apply BitVec.eq_of_toNat_eq; simp] at hsp
      rw [hsp] at hm
      have hm1 := sep_mono (P' := region hs.transcript.buffer hs.transcript.buffer_len.toNat)
        (fun _ hx => ⟨trBuf.take hs.transcript.buffer_len.toNat, htkL, hx.symm⟩)
        (by fperm hm : (Eq ((trBuf.take hs.transcript.buffer_len.toNat).At
          hs.transcript.buffer) ⋆ _) m)
      fperm hm1
  · rw [HsTrWipePre, ite_eq_right hcond, ite_eq_right hcond, emp_sep]; exact hm

public theorem hsTrWipe_merge {hs : SSL_HANDSHAKE} {trBuf : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hle : hs.transcript.buffer ≠ 0#64 → hs.transcript.buffer_len.toNat ≤ trBuf.length)
    (hmax : trBuf.length < 2 ^ 64)
    (hm : (HsTrWipePost hs ⋆
      (if hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64 then
        Eq ((trBuf.drop hs.transcript.buffer_len.toNat).At
          (hs.transcript.buffer + hs.transcript.buffer_len))
       else TrBufMem hs.transcript trBuf) ⋆ R) m) :
    let trBuf' :=
      if hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64 then
        List.replicate hs.transcript.buffer_len.toNat 0 ++ trBuf.drop hs.transcript.buffer_len.toNat
      else trBuf
    (TrBufMem hs.transcript trBuf' ⋆ R) m := by
  dsimp only
  by_cases hcond : hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64
  · rw [HsTrWipePost, ite_eq_left hcond, ite_eq_left hcond] at hm
    rw [ite_eq_left hcond, TrBufMem, ite_eq_right hcond.1]
    have hle' := hle hcond.1
    have hsp := Mem.At_append_sep (List.replicate hs.transcript.buffer_len.toNat 0)
      (trBuf.drop hs.transcript.buffer_len.toNat) hs.transcript.buffer
      (by simp [List.length_drop]; omega)
    rw [List.length_replicate,
      show BitVec.ofNat 64 hs.transcript.buffer_len.toNat = hs.transcript.buffer_len from
        by apply BitVec.eq_of_toNat_eq; simp] at hsp
    rw [hsp]; fperm hm
  · rw [HsTrWipePost, ite_eq_right hcond, ite_eq_right hcond, emp_sep] at hm
    rw [ite_eq_right hcond]; exact hm

public theorem hsFailClosed_wireInv {ro : RoState} {hsPtr : BitVec 64} {hs : SSL_HANDSHAKE}
    {bt : BufferedTranscript} {cid? : Option Tls13Cipher}
    {rdAead? wrAead? : Option (Tls13Cipher × Tls13TrafficKeys)} {alert : BitVec 32}
    (hinv : HsWireInv ro hsPtr hs bt cid? rdAead? wrAead?) :
    ∃ bt', HsWireInv ro hsPtr (Spec.Ssl.HandshakeClient.hsFailClosed hs alert) bt' none none none ∧
      (∀ trBuf, TrBufWf hs.transcript bt trBuf →
        let trBuf' :=
          if hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64 then
            List.replicate hs.transcript.buffer_len.toNat 0 ++
              trBuf.drop hs.transcript.buffer_len.toNat
          else trBuf
        TrBufWf (Spec.Ssl.HandshakeClient.hsFailClosed hs alert).transcript bt' trBuf') := by
  have ⟨hPtr, hMeth, hAead, hTr, _, _, hSid, hSni, hAlpn, hCk, hCcs, hHb⟩ := hinv
  have ⟨hbuf, hbl, hbc, hcapLt, hle⟩ := transcriptStructMem_hdr hTr
  let bt' : BufferedTranscript :=
    { md? := none, err := true, buffer := [], bufferCap := bt.bufferCap, hashedMsgs := [] }
  refine ⟨bt', ⟨hPtr, hMeth, hAead, ?_, rfl, rfl, hSid, hSni, hAlpn,
    by simp [Spec.Ssl.HandshakeClient.hsFailClosed, Spec.Ssl.Tls13Enc.hsFailClosed], hCcs, hHb⟩, ?_⟩
  · unfold TranscriptStructMem
    refine ⟨hcapLt, Nat.zero_le _, rfl, ?_⟩
    simp only [bt', ↓reduceIte]
    refine ⟨hs.transcript.active_hash_type, 1#32, by decide, ?_⟩
    let trF := (Spec.Ssl.HandshakeClient.hsFailClosed hs alert).transcript
    have htrF_eq : trF = { hs.transcript with
        hash := { _bytes := 0#1664 }, buffer_len := 0#64, md := 0#64, error := 1#32 } := rfl
    have h40 : trF.toBytes =
        Int.toBytes 8 (0#64 : BitVec 64).toInt ++
        Int.toBytes 4 hs.transcript.active_hash_type.toInt ++
        Int.toBytes 4 (1#32 : BitVec 32).toInt ++
        Int.toBytes 8 (0#64 : BitVec 64).toInt ++
        Int.toBytes 8 (BitVec.ofNat 64 bt.bufferCap).toInt ++
        Int.toBytes 8 hs.transcript.buffer.toInt ++
        trF.toBytes.drop 40 := by
      rw [← hbc]
      have h0 := SSL_TRANSCRIPT.slice_md trF
      have h8 := SSL_TRANSCRIPT.slice_active_hash_type trF
      have h12 := SSL_TRANSCRIPT.slice_error trF
      have h16 := SSL_TRANSCRIPT.slice_buffer_len trF
      have h24 := SSL_TRANSCRIPT.slice_buffer_cap trF
      have h32 := SSL_TRANSCRIPT.slice_buffer trF
      have hsplit : ∀ (xs : List UInt8) (a b : Nat),
          xs.drop a = (xs.drop a).take b ++ xs.drop (a + b) := fun xs a b => by
        have h := (List.take_append_drop b (xs.drop a)).symm
        rw [List.drop_drop] at h; exact h
      have hcat : trF.toBytes =
          (trF.toBytes.drop 0).take 8 ++
          ((trF.toBytes.drop 8).take 4 ++
          ((trF.toBytes.drop 12).take 4 ++
          ((trF.toBytes.drop 16).take 8 ++
          ((trF.toBytes.drop 24).take 8 ++
          ((trF.toBytes.drop 32).take 8 ++ trF.toBytes.drop 40))))) := by
        rw [← hsplit trF.toBytes 32 8, ← hsplit trF.toBytes 24 8, ← hsplit trF.toBytes 16 8,
          ← hsplit trF.toBytes 12 4, ← hsplit trF.toBytes 8 4, ← hsplit trF.toBytes 0 8,
          List.drop_zero]
      conv => lhs; rw [hcat, List.drop_zero, h0, h8, h12, h16, h24, h32]
      simp [htrF_eq, List.append_assoc]
    have hhdr : (TranscriptHdrMem (hsPtr + 48#64) 0#64 hs.transcript.active_hash_type 1#32
        (BitVec.ofNat 64 0) (BitVec.ofNat 64 bt.bufferCap) hs.transcript.buffer ⋆
        region (hsPtr + 48#64 + 40#64) 208) (trF.At (hsPtr + 48#64)) := by
      change (TranscriptHdrMem _ _ _ _ _ _ _ ⋆ _) (trF.toBytes.At (hsPtr + 48#64))
      rw [h40]
      have hAtCell64 : ∀ (q v : BitVec 64), Eq ((Int.toBytes 8 v.toInt).At q) = cell64 q v :=
        fun _ _ => rfl
      have hAtCell32 : ∀ (q : BitVec 64) (v : BitVec 32),
          Eq ((Int.toBytes 4 v.toInt).At q) = cell (t := i32) q v := fun _ _ => rfl
      have ha1 := Mem.At_append_sep (Int.toBytes 8 (0#64 : BitVec 64).toInt)
        (Int.toBytes 4 hs.transcript.active_hash_type.toInt ++
          (Int.toBytes 4 (1#32 : BitVec 32).toInt ++
          (Int.toBytes 8 (0#64 : BitVec 64).toInt ++
          (Int.toBytes 8 (BitVec.ofNat 64 bt.bufferCap).toInt ++
          (Int.toBytes 8 hs.transcript.buffer.toInt ++ trF.toBytes.drop 40)))))
        (hsPtr + 48#64) (by simp [Int.toBytes_length, List.length_drop,
          SSL_TRANSCRIPT.toBytes_length])
      have ha2 := Mem.At_append_sep (Int.toBytes 4 hs.transcript.active_hash_type.toInt)
        (Int.toBytes 4 (1#32 : BitVec 32).toInt ++
          (Int.toBytes 8 (0#64 : BitVec 64).toInt ++
          (Int.toBytes 8 (BitVec.ofNat 64 bt.bufferCap).toInt ++
          (Int.toBytes 8 hs.transcript.buffer.toInt ++ trF.toBytes.drop 40))))
        (hsPtr + 48#64 + 8#64) (by simp [Int.toBytes_length, List.length_drop,
          SSL_TRANSCRIPT.toBytes_length])
      have ha3 := Mem.At_append_sep (Int.toBytes 4 (1#32 : BitVec 32).toInt)
        (Int.toBytes 8 (0#64 : BitVec 64).toInt ++
          (Int.toBytes 8 (BitVec.ofNat 64 bt.bufferCap).toInt ++
          (Int.toBytes 8 hs.transcript.buffer.toInt ++ trF.toBytes.drop 40)))
        (hsPtr + 48#64 + 12#64) (by simp [Int.toBytes_length, List.length_drop,
          SSL_TRANSCRIPT.toBytes_length])
      have ha4 := Mem.At_append_sep (Int.toBytes 8 (0#64 : BitVec 64).toInt)
        (Int.toBytes 8 (BitVec.ofNat 64 bt.bufferCap).toInt ++
          (Int.toBytes 8 hs.transcript.buffer.toInt ++ trF.toBytes.drop 40))
        (hsPtr + 48#64 + 16#64) (by simp [Int.toBytes_length, List.length_drop,
          SSL_TRANSCRIPT.toBytes_length])
      have ha5 := Mem.At_append_sep (Int.toBytes 8 (BitVec.ofNat 64 bt.bufferCap).toInt)
        (Int.toBytes 8 hs.transcript.buffer.toInt ++ trF.toBytes.drop 40)
        (hsPtr + 48#64 + 24#64) (by simp [Int.toBytes_length, List.length_drop,
          SSL_TRANSCRIPT.toBytes_length])
      have ha6 := Mem.At_append_sep (Int.toBytes 8 hs.transcript.buffer.toInt)
        (trF.toBytes.drop 40)
        (hsPtr + 48#64 + 32#64) (by simp [Int.toBytes_length, List.length_drop,
          SSL_TRANSCRIPT.toBytes_length])
      have hmem : (cell64 (hsPtr + 48#64) 0#64 ⋆
          (cell (t := i32) (hsPtr + 48#64 + 8#64) hs.transcript.active_hash_type ⋆
          (cell (t := i32) (hsPtr + 48#64 + 12#64) 1#32 ⋆
          (cell64 (hsPtr + 48#64 + 16#64) 0#64 ⋆
          (cell64 (hsPtr + 48#64 + 24#64) (BitVec.ofNat 64 bt.bufferCap) ⋆
          (cell64 (hsPtr + 48#64 + 32#64) hs.transcript.buffer ⋆
          Eq ((trF.toBytes.drop 40).At (hsPtr + 48#64 + 40#64))))))))
          ((Int.toBytes 8 (0#64 : BitVec 64).toInt ++
            (Int.toBytes 4 hs.transcript.active_hash_type.toInt ++
            (Int.toBytes 4 (1#32 : BitVec 32).toInt ++
            (Int.toBytes 8 (0#64 : BitVec 64).toInt ++
            (Int.toBytes 8 (BitVec.ofNat 64 bt.bufferCap).toInt ++
            (Int.toBytes 8 hs.transcript.buffer.toInt ++
            trF.toBytes.drop 40)))))).At (hsPtr + 48#64)) := by
        rw [← hAtCell64, ← hAtCell32, ← hAtCell32, ← hAtCell64, ← hAtCell64, ← hAtCell64]
        have hEq := ha1
        rw [Int.toBytes_length, ha2, Int.toBytes_length,
          show hsPtr + 48#64 + 8#64 + 4#64 = hsPtr + 48#64 + 12#64 by
            rw [BitVec.add_assoc]; rfl,
          ha3, Int.toBytes_length,
          show hsPtr + 48#64 + 12#64 + 4#64 = hsPtr + 48#64 + 16#64 by
            rw [BitVec.add_assoc]; rfl,
          ha4, Int.toBytes_length,
          show hsPtr + 48#64 + 16#64 + 8#64 = hsPtr + 48#64 + 24#64 by
            rw [BitVec.add_assoc]; rfl,
          ha5, Int.toBytes_length,
          show hsPtr + 48#64 + 24#64 + 8#64 = hsPtr + 48#64 + 32#64 by
            rw [BitVec.add_assoc]; rfl,
          ha6, Int.toBytes_length,
          show hsPtr + 48#64 + 32#64 + 8#64 = hsPtr + 48#64 + 40#64 by
            rw [BitVec.add_assoc]; rfl] at hEq
        rw [← hEq]
      have hmem' : (Eq ((trF.toBytes.drop 40).At (hsPtr + 48#64 + 40#64)) ⋆
          TranscriptHdrMem (hsPtr + 48#64) 0#64 hs.transcript.active_hash_type 1#32
            (BitVec.ofNat 64 0) (BitVec.ofNat 64 bt.bufferCap) hs.transcript.buffer)
          ((Int.toBytes 8 (0#64 : BitVec 64).toInt ++
            Int.toBytes 4 hs.transcript.active_hash_type.toInt ++
            Int.toBytes 4 (1#32 : BitVec 32).toInt ++
            Int.toBytes 8 (0#64 : BitVec 64).toInt ++
            Int.toBytes 8 (BitVec.ofNat 64 bt.bufferCap).toInt ++
            Int.toBytes 8 hs.transcript.buffer.toInt ++
            trF.toBytes.drop 40).At (hsPtr + 48#64)) := by
        simp only [List.append_assoc]; unfold TranscriptHdrMem; fperm hmem
      have hreg := sep_mono (P' := region (hsPtr + 48#64 + 40#64) 208)
        (fun _ hx => ⟨trF.toBytes.drop 40,
          by simp [List.length_drop, SSL_TRANSCRIPT.toBytes_length], hx.symm⟩) hmem'
      fperm hreg
    exact hhdr
  · intro trBuf hwf
    rcases hwf with ⟨h0, _, _⟩ | ⟨hne, hlen, _⟩
    · left; refine ⟨h0, rfl, fun hf _ => by simp [bt'] at hf⟩
    · right
      refine ⟨hne, ?_, by simp [bt']⟩
      by_cases hcond : hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64
      · rw [ite_eq_left hcond]
        simp only [List.length_append, List.length_replicate, List.length_drop, hlen]
        have hblNat : hs.transcript.buffer_len.toNat = bt.buffer.length := by
          rw [hbl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        dsimp only [bt']; omega
      · rw [ite_eq_right hcond]; exact hlen

/-! ## 6. `#assert_std3` Kernel Axiom Audits -/

#assert_std3 wpRoInd_loop_inv
#assert_std3 wpRoInd_loop_inv_idx
#assert_std3 wpRoInd_join
#assert_std3 is_wpRoInd_group
#assert_std3 is_wpRoInd_store
#assert_std3 stackalloc_exit
#assert_std3 stackalloc_exit_cell64
#assert_std3 stackalloc_exit_u8
#assert_std3 stackalloc2_merge
#assert_std3 stackalloc2_exit
#assert_std3 bv64_ofNat_pos
#assert_std3 bv64_ofNat_add_eq
#assert_std3 bv64_add_zext_eq
#assert_std3 bv64_sext_0
#assert_std3 bv64_sext_1
#assert_std3 bv64_sext_5
#assert_std3 bv_zext8_eq_ofNat
#assert_std3 bv_zext16_eq_ofNat
#assert_std3 bv_u8_pos_zext32
#assert_std3 bv_u8_add1_eq
#assert_std3 bv16_or_zext32_trunc16
#assert_std3 bv_byte_shr_and
#assert_std3 bv16_shr8_and_ff
#assert_std3 uint8_zext32_ne_imm
#assert_std3 uint8_ne_zext32
#assert_std3 cwReadU16Bv_toNat
#assert_std3 cwReadU24Bv_toNat
#assert_std3 write_2_eq
#assert_std3 write_3_eq
#assert_std3 sep_eq_target
#assert_std3 slice_unfocus
#assert_std3 slice_update_len
#assert_std3 region_split_at
#assert_std3 reg_split_mid_eq
#assert_std3 reg_split_mid
#assert_std3 reg_unsplit_mid
#assert_std3 c0ArrToByteList_fromBytes
#assert_std3 c0ArrToByteList_setPrefix
#assert_std3 c0ArrSetPrefix_overwrite
#assert_std3 c0Arr_get0_of_bytes
#assert_std3 hs_sub_focus
#assert_std3 hs_sub_unfocus
#assert_std3 hs_arr_prefix_focus
#assert_std3 hs_arr_prefix_unfocus
#assert_std3 bytesReadableDisj_to_memcpy
#assert_std3 bytesReadableDisj_frame_l
#assert_std3 bytesReadableDisj_frame_r
#assert_std3 bytesReadableDisj_to_bytesReadable
#assert_std3 bytesReadableDisj_of_mem_eq
#assert_std3 bytesReadableDisj_of_sep
#assert_std3 bytesReadable_slice
#assert_std3 bytesReadableDisj_slice
#assert_std3 bytesReadable_load_byte
#assert_std3 bytesReadable_load_byte0
#assert_std3 recBuffersAlias_false_of_sep
#assert_std3 validAlpnListAux_mono
#assert_std3 bsslOpenOutcome_eq_tlsRecordOpenBsslWire
#assert_std3 transcriptStructMem_to_struct
#assert_std3 transcriptStructMem_hdr
#assert_std3 trBuf_to_transcriptBufMem
#assert_std3 hsAeadVtablesRo_of_wireInv
#assert_std3 hsTrWipe_split
#assert_std3 hsTrWipe_merge
#assert_std3 hsFailClosed_wireInv

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.HandshakeClient
