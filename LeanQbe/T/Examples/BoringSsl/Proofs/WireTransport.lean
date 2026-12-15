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
public import LeanQbe.T.Logic.SpecTable
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.BoringSsl.Spec
public import LeanQbe.T.Examples.BoringSsl.Types
public import LeanQbe.T.Examples.BoringSsl.LibCrypto
public import LeanQbe.T.Examples.BoringSsl.Record
public import LeanQbe.T.Examples.BoringSsl.KeySchedule
public import LeanQbe.T.Examples.BoringSsl.Handshake
public import LeanQbe.T.Examples.BoringSsl.WireTransport
public import LeanQbe.T.Examples.BoringSsl.FullMod
public import LeanQbe.T.Examples.BoringSsl.Proofs.Base
public import LeanQbe.T.Examples.BoringSsl.Proofs.LibCrypto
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
# FrameCalc V2.9 Verification of `BoringSsl.WireTransport` (Part 1: Config, Alerts & ClientHello)

Architecture-free (`0` ISA imports, `<= std3`, `framecalc.check true`) functional & security
proofs for `BoringSsl.WireTransport` explicitly refining `BoringSsl.Spec`:
1. Shared FrameCalc V2.9 loop, slice, stackalloc, AEAD, and BitVec helpers & callee specs.
2. Wire primitives, config (`bssl_tls13_set_sni`, `bssl_tls13_set_alpn`), and RFC 8446 alerts
   (`bssl_tls13_process_alert`, `bssl_tls13_close_notify`).
3. Flight-boundary security (`cw_run_hs_msgs_flight_boundary_wp`) and ClientHello framing
   (`bssl_tls13_build_client_hello_rec_wp`).
4. `#assert_std3` audits on every exported theorem. (Record receiver, streaming `feed_bytes`,
   post-handshake `app_{send,recv}_record`/`send_key_update`/`cw_handle_hs_ctrl`, and concrete
   `*_nonvacuous` witnesses live in `Proofs.WireApp`.)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.WireTransport

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Types
open LeanQbe.T.Examples.BoringSsl.LibCrypto
open LeanQbe.T.Examples.BoringSsl.Record
open LeanQbe.T.Examples.BoringSsl.KeySchedule
open LeanQbe.T.Examples.BoringSsl.Handshake
open LeanQbe.T.Examples.BoringSsl.WireTransport
open LeanQbe.T.Examples.BoringSsl.FullMod
open LeanQbe.T.Examples.BoringSsl.Proofs.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.LibCrypto
open scoped LeanQbe.T.FC

public section

/-! ## 0. Shared FrameCalc V2.9 Loop, Slice, Region, & BitVec Helpers -/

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

public theorem wpRoInd_join_group {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {b : Tup Val ts → Expr Val Cont rs}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (Inv : Tup Val ts → Mem 64 → Prop)
    (hjoin : ∀ xs m', Inv xs m' → wpRoInd ro Γ Ψ Q X (b xs) m')
    (hentry : ∀ J : Cont ts, (∀ xs m', Inv xs m' → J xs m') →
      wpRoInd ro Γ Ψ Q X (entry (J, ())) m) :
    wpRoInd ro Γ Ψ Q X (.group (fun _ => .cons b .nil) entry) m :=
  FC.Head.wpRoInd_unroll_group fun J hJ => hentry J fun xs m' hi => hJ xs m' (hjoin xs m' hi)

public theorem wpRoInd_join {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {b : Tup Val ts → Expr Val Cont rs}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (Inv : Tup Val ts → Mem 64 → Prop)
    (hentry : ∀ J : Cont ts, (∀ xs m', Inv xs m' → J xs m') →
      wpRoInd ro Γ Ψ Q X (entry (J, ())) m)
    (hjoin : ∀ xs m', Inv xs m' → wpRoInd ro Γ Ψ Q X (b xs) m') :
    wpRoInd ro Γ Ψ Q X (.group (fun _ => .cons b .nil) entry) m :=
  wpRoInd_join_group Inv hjoin hentry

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

public theorem slice_disjoint_preserved (bs mid : List UInt8) (len off n off2 n2 : Nat)
    (hlen : bs.length = len) (hmid : mid.length = n) (hfit : off + n ≤ len)
    (hdisj : off2 + n2 ≤ off ∨ off + n ≤ off2) :
    ((bs.take off ++ mid ++ bs.drop (off + n)).drop off2).take n2 = (bs.drop off2).take n2 := by
  have hpfl : (bs.take off).length = off := List.length_take_of_le (by omega)
  rcases hdisj with hle | hge
  · rw [List.append_assoc, List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by rw [List.length_drop, hpfl]; omega),
      List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  · have hpl : (bs.take off ++ mid).length = off + n := by rw [List.length_append, hpfl, hmid]
    rw [List.drop_append, List.drop_eq_nil_of_le (by rw [hpl]; omega), List.nil_append,
      hpl, List.drop_drop, show off + n + (off2 - (off + n)) = off2 by omega]

private noncomputable def hsSliceUpdate (hs : SSL_HANDSHAKE) (off n : Nat) (mid : List UInt8) :
    SSL_HANDSHAKE :=
  SSL_HANDSHAKE.fromBytes (hs.toBytes.take off ++ mid ++ hs.toBytes.drop (off + n))

private theorem hsSliceUpdate_toBytes (hs : SSL_HANDSHAKE) (off n : Nat) (mid : List UInt8)
    (hmid : mid.length = n) (hfit : off + n ≤ 2752) :
    (hsSliceUpdate hs off n mid).toBytes =
      hs.toBytes.take off ++ mid ++ hs.toBytes.drop (off + n) :=
  SSL_HANDSHAKE.toBytes_fromBytes _
    (slice_update_len hs.toBytes mid 2752 off n (SSL_HANDSHAKE.toBytes_length hs) hmid hfit)

private theorem bv_eq_of_toBytes_eq {w b : Nat} {x y : BitVec w} (hbw : w = 8 * b)
    (h : Int.toBytes b x.toInt = Int.toBytes b y.toInt) : x = y := by
  have hx := congrArg (fun bs => BitVec.ofInt w (Int.ofBytes bs)) h
  rwa [BitVec.ofInt_ofBytes_toBytes w b hbw, BitVec.ofInt_ofBytes_toBytes w b hbw] at hx

private theorem hs_slice_field_eq {hs : SSL_HANDSHAKE} {off n off2 b w : Nat} {mid : List UInt8}
    {v1 v2 : BitVec w} (hmid : mid.length = n) (hfit : off + n ≤ 2752)
    (hdisj : off2 + b ≤ off ∨ off + n ≤ off2) (hbw : w = 8 * b)
    (hs1 : ((hsSliceUpdate hs off n mid).toBytes.drop off2).take b = Int.toBytes b v1.toInt)
    (hs2 : (hs.toBytes.drop off2).take b = Int.toBytes b v2.toInt) : v1 = v2 := by
  rw [hsSliceUpdate_toBytes hs off n mid hmid hfit,
    slice_disjoint_preserved hs.toBytes mid 2752 off n off2 b
      (SSL_HANDSHAKE.toBytes_length hs) hmid hfit hdisj, hs2] at hs1
  exact bv_eq_of_toBytes_eq hbw hs1.symm

private theorem hs_slice_focus_region (hsPtr : BitVec 64) (hs : SSL_HANDSHAKE) (off n : Nat)
    (R : Mem 64 → Prop) (m : Mem 64) (hfit : off + n ≤ 2752) (hm : (Eq (hs.At hsPtr) ⋆ R) m) :
    (region (hsPtr + BitVec.ofNat 64 off) n ⋆
      (Eq ((hs.toBytes.drop (off + n)).At (hsPtr + BitVec.ofNat 64 off + BitVec.ofNat 64 n)) ⋆
        (Eq ((hs.toBytes.take off).At hsPtr) ⋆ R))) m :=
  sep_mono (fun _ h => ⟨_, List.length_take_of_le
    (by rw [List.length_drop, SSL_HANDSHAKE.toBytes_length]; omega), h.symm⟩)
    (sep_slice_focus hsPtr hs.toBytes 2752 off n R m
      (SSL_HANDSHAKE.toBytes_length hs) hfit (by decide) hm)

private theorem hs_slice_unfocus (hsPtr : BitVec 64) (hs : SSL_HANDSHAKE) (off n : Nat)
    (mid : List UInt8) (R : Mem 64 → Prop) (m : Mem 64) (hmid : mid.length = n)
    (hfit : off + n ≤ 2752)
    (hm : (Eq (mid.At (hsPtr + BitVec.ofNat 64 off)) ⋆
      (Eq ((hs.toBytes.drop (off + n)).At (hsPtr + BitVec.ofNat 64 off + BitVec.ofNat 64 n)) ⋆
        (Eq ((hs.toBytes.take off).At hsPtr) ⋆ R))) m) :
    (Eq ((hsSliceUpdate hs off n mid).At hsPtr) ⋆ R) m := by
  have hu := slice_unfocus hsPtr hs.toBytes mid 2752 off n R m
    (SSL_HANDSHAKE.toBytes_length hs) hmid hfit (by decide) hm
  rwa [← hsSliceUpdate_toBytes hs off n mid hmid hfit] at hu

private theorem hs_sub_focus (hsPtr : BitVec 64) (hs : SSL_HANDSHAKE) (off n : Nat)
    (sub : List UInt8)
    (R : Mem 64 → Prop) (m : Mem 64) (hfit : off + n ≤ 2752)
    (hsl : (hs.toBytes.drop off).take n = sub) (hm : (Eq (hs.At hsPtr) ⋆ R) m) :
    (Eq (sub.At (hsPtr + BitVec.ofNat 64 off)) ⋆
      (Eq ((hs.toBytes.drop (off + n)).At (hsPtr + BitVec.ofNat 64 off + BitVec.ofNat 64 n)) ⋆
        (Eq ((hs.toBytes.take off).At hsPtr) ⋆ R))) m := by
  have hf := sep_slice_focus hsPtr hs.toBytes 2752 off n R m (SSL_HANDSHAKE.toBytes_length hs) hfit
    (by decide) hm
  rwa [hsl] at hf

private theorem hs_sub_unfocus (hsPtr : BitVec 64) (hs hs' : SSL_HANDSHAKE) (off n : Nat)
    (sub' : List UInt8) (R : Mem 64 → Prop) (m : Mem 64) (hfit : off + n ≤ 2752)
    (hL : sub'.length = n)
    (hset : hs.toBytes.take off ++ sub' ++ hs.toBytes.drop (off + n) = hs'.toBytes)
    (hm : (Eq (sub'.At (hsPtr + BitVec.ofNat 64 off)) ⋆
      (Eq ((hs.toBytes.drop (off + n)).At (hsPtr + BitVec.ofNat 64 off + BitVec.ofNat 64 n)) ⋆
        (Eq ((hs.toBytes.take off).At hsPtr) ⋆ R))) m) :
    (Eq (hs'.At hsPtr) ⋆ R) m := by
  have hu := slice_unfocus hsPtr hs.toBytes sub' 2752 off n R m (SSL_HANDSHAKE.toBytes_length hs)
    hL hfit (by decide) hm
  rwa [hset] at hu

private theorem reg_split_mid_eq (p : BitVec 64) (cap off n : Nat)
    (hfit : off + n ≤ cap) (hmax : cap ≤ 2 ^ 64) :
    region p cap = (region p off ⋆ (region (p + BitVec.ofNat 64 off) n ⋆
      region (p + BitVec.ofNat 64 off + BitVec.ofNat 64 n) (cap - (off + n)))) := by
  have h1 : region p cap = (region p off ⋆ region (p + BitVec.ofNat 64 off) (cap - off)) := by
    conv => lhs; rw [show cap = off + (cap - off) by omega]
    exact region_split (by omega)
  have h2 : region (p + BitVec.ofNat 64 off) (cap - off) =
      (region (p + BitVec.ofNat 64 off) n ⋆
        region (p + BitVec.ofNat 64 off + BitVec.ofNat 64 n) (cap - (off + n))) := by
    conv => lhs; rw [show cap - off = n + (cap - (off + n)) by omega]
    exact region_split (by omega)
  rw [h1, h2]

private theorem reg_split_mid (p : BitVec 64) (cap off n : Nat) (R : Mem 64 → Prop) (m : Mem 64)
    (hfit : off + n ≤ cap) (hmax : cap ≤ 2 ^ 64) (hm : (region p cap ⋆ R) m) :
    (region (p + BitVec.ofNat 64 off) n ⋆
      (region (p + BitVec.ofNat 64 off + BitVec.ofNat 64 n) (cap - (off + n)) ⋆
        (region p off ⋆ R))) m := by
  rw [reg_split_mid_eq p cap off n hfit hmax] at hm; fperm hm

private theorem reg_unsplit_mid (p : BitVec 64) (cap off n : Nat) (R : Mem 64 → Prop) (m : Mem 64)
    (hfit : off + n ≤ cap) (hmax : cap ≤ 2 ^ 64)
    (hm : (region (p + BitVec.ofNat 64 off) n ⋆
      (region (p + BitVec.ofNat 64 off + BitVec.ofNat 64 n) (cap - (off + n)) ⋆
        (region p off ⋆ R))) m) :
    (region p cap ⋆ R) m := by
  rw [reg_split_mid_eq p cap off n hfit hmax]; fperm hm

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

public theorem bv64_ofNat_pos {n : Nat} (h0 : 0 < n) (hlt : n < 2 ^ 64) :
    0#64 < BitVec.ofNat 64 n := by
  rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega

public theorem bytes2_eq_cells (p : BitVec 64) (b0 b1 : UInt8) :
    Eq ([b0, b1].At p) =
      (cell (t := i8) p b0.toBitVec ⋆ cell (t := i8) (p + 1#64) b1.toBitVec) := by
  rw [show ([b0, b1] : List UInt8) = [b0] ++ [b1] from rfl, Mem.At_append_sep _ _ p (by simp),
    byte_At_eq_cell_i8, byte_At_eq_cell_i8]; rfl

private theorem bv_u8_shl_toNat (w : Nat) (b : UInt8) (k : Nat) (hk : 256 * 2 ^ k ≤ 2 ^ w) :
    (b.toBitVec.setWidth w <<< k).toNat = b.toNat * 2 ^ k := by
  have hb := b.toNat_lt; have hpos := Nat.two_pow_pos k
  have hmul : b.toNat * 2 ^ k < 2 ^ w := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hb hpos) hk
  have hbw : b.toNat < 2 ^ w := by
    have := Nat.mul_le_mul_left b.toNat (show 1 ≤ 2 ^ k from hpos); omega
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, UInt8.toNat_toBitVec,
    Nat.mod_eq_of_lt hbw, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hmul]

private theorem bv_or_u8_shl {w : Nat} {a : BitVec w} (b : UInt8) (k na : Nat)
    (ha : a.toNat = na * 2 ^ (k + 8)) (hk : 256 * 2 ^ k ≤ 2 ^ w) :
    (a ||| (b.toBitVec.setWidth w <<< k)).toNat = (na * 256 + b.toNat) * 2 ^ k := by
  have hlt : b.toNat * 2 ^ k < 2 ^ (k + 8) := by
    rw [Nat.pow_add, Nat.mul_comm (2 ^ k)]
    exact Nat.mul_lt_mul_of_pos_right b.toNat_lt (Nat.two_pow_pos k)
  have hor : (na * 2 ^ (k + 8)) ||| (b.toNat * 2 ^ k) = na * 2 ^ (k + 8) + b.toNat * 2 ^ k := by
    rw [← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt hlt, Nat.shiftLeft_eq]
  rw [BitVec.toNat_or, ha, bv_u8_shl_toNat w b k hk, hor, Nat.pow_add,
    Nat.mul_comm (2 ^ k) (2 ^ 8), ← Nat.mul_assoc, ← Nat.add_mul]

private theorem bv_byte_shr_and {w : Nat} (v : BitVec w) (s : Nat) (hw : 8 ≤ w) :
    (((v >>> s) &&& BitVec.ofNat w 0xff).setWidth 8).toNat = (v.toNat / 2 ^ s) % 256 := by
  have hlt : 255 < 2 ^ w :=
    Nat.lt_of_lt_of_le (by decide : 255 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) hw)
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hlt, show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow]; omega

private theorem bv16_shr8_and_ff (v : BitVec 16) :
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

private theorem bv16_or_zext32_trunc16 (a b : BitVec 16) :
    (a.setWidth 32 ||| b.setWidth 32).setWidth 16 = a ||| b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

public theorem bv_u8_add1_eq (x : BitVec 8) : (x.setWidth 32 + 1#32).setWidth 8 = x + 1#8 := by
  apply BitVec.eq_of_toNat_eq; have hx := x.isLt
  rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_add]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : x.toNat + 1 < 2 ^ 32)]

public theorem uint8_zext32_ne_imm {a : UInt8} {n : Nat} (hne : a.toNat ≠ n) (hn : n < 256) :
    BitVec.setWidth 32 a.toBitVec ≠ BitVec.ofNat 32 n := by
  intro h; apply hne; have := congrArg BitVec.toNat h
  rw [bv_zext_toNat (by decide : 8 ≤ 32), UInt8.toNat_toBitVec, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)] at this; exact this

public theorem uint8_zext32_ne_of_ne {a b : UInt8} (hne : a ≠ b) :
    BitVec.setWidth 32 a.toBitVec ≠ BitVec.setWidth 32 b.toBitVec := by
  intro h; apply hne; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  simpa [bv_zext_toNat (by decide : 8 ≤ 32)] using congrArg BitVec.toNat h

private theorem sep_eq_target {p : BitVec 64} {bs₁ bs₂ : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (Eq (bs₁.At p) ⋆ R) m) (heq : bs₁ = bs₂) :
    (Eq (bs₂.At p) ⋆ R) m := heq ▸ hm

private theorem write_2_eq (buf : List UInt8) (pos : Nat) (b0 b1 : BitVec 8)
    (h : pos + 2 ≤ buf.length) :
    let pk1 := buf.take pos ++ Int.toBytes 1 b0.toInt ++ buf.drop (pos + 1)
    pk1.take (pos + 1) ++ Int.toBytes 1 b1.toInt ++ pk1.drop (pos + 2) =
      buf.take pos ++ [UInt8.ofNat b0.toNat, UInt8.ofNat b1.toNat] ++ buf.drop (pos + 2) := by
  intro pk1
  have hl1 : (buf.take pos ++ Int.toBytes 1 b0.toInt).length = pos + 1 := by
    rw [List.length_append, List.length_take_of_le (by omega), Int.toBytes_length]
  have hd : pk1.drop (pos + 2) = buf.drop (pos + 2) := by
    dsimp only [pk1]
    rw [show pos + 2 = (pos + 1) + 1 by omega,
      ← List.drop_drop, List.drop_left' hl1, List.drop_drop]
  rw [List.take_left' hl1, toBytes_1_bv8, toBytes_1_bv8, hd]; simp [List.append_assoc]

private theorem write_3_eq (buf : List UInt8) (pos : Nat) (b0 b1 b2 : BitVec 8)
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
    rw [h2, show pos + 3 = (pos + 2) + 1 by omega,
      ← List.drop_drop, List.drop_left' hl2, List.drop_drop]
  rw [hd, h2, List.take_left' hl2, toBytes_1_bv8]; simp [List.append_assoc]

/-! ## Shared Refinement Predicates & Callee Specifications -/

/-- Pure RFC 7301 ALPN protocol-list validity (`bssl_tls13_set_alpn`). -/
@[expose] public def validAlpnListAux (bs : List UInt8) : Nat → Nat → Bool
  | _, 0 => true
  | p, fuel + 1 =>
    if h : p < bs.length then
      let n := (bs[p]'h).toNat
      if n == 0 || p + 1 + n > bs.length then false
      else validAlpnListAux bs (p + 1 + n) fuel
    else true

@[expose] public def validAlpnList (bs : List UInt8) : Bool := validAlpnListAux bs 0 bs.length

private theorem validAlpnListAux_mono (bs : List UInt8) (p f1 f2 : Nat)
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

/-- Post-handshake refinement linking `SSL_HANDSHAKE` state to `Spec.HandshakeSpecState`. -/
@[expose] public def PostHsRefines (hs : SSL_HANDSHAKE) (st : HandshakeSpecState) : Prop :=
  (st.hsState = .hsDead ↔ hs.dead ≠ 0#8 ∨ hs.state = 255#32) ∧
  (st.hsState = .done → hs.dead = 0#8 ∧ hs.state = 14#32) ∧
  hs.key_update_count.toNat = st.keyUpdateCount ∧
  (st.hsState = .hsDead → hs.last_alert.toNat = st.lastAlert.toNat)

@[expose] public def bsslFailClosedSpec : Spec [i64, i32] [] :=
  fun (hsPtr, alert, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop), (Eq (hs.At hsPtr) ⋆ R) m ∧
      ∀ (hs' : SSL_HANDSHAKE) m',
        hs'.state = 255#32 → hs'.wait = 0#32 → hs'.dead = 1#8 → hs'.last_alert = alert →
        hs'.peer_alert_received = hs.peer_alert_received → (Eq (hs'.At hsPtr) ⋆ R) m' → Q () m'

@[expose] public def bsslFailEmitSpec : Spec [i64, i32, i64, i64, i8] [i32] :=
  fun (hsPtr, alert, _outPtr, _outLenPtr, _allowPlain, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop), (Eq (hs.At hsPtr) ⋆ R) m ∧
      ∀ (hs' : SSL_HANDSHAKE) m',
        hs'.state = 255#32 → hs'.wait = 0#32 → hs'.dead = 1#8 → hs'.last_alert = alert →
        (Eq (hs'.At hsPtr) ⋆ R) m' → Q (-alert, ()) m'

@[expose] public def bsslSealRecordSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (actxPtr, _ctypePad, ptPtr, ptLen, outPtr, outLenPtr, ()) m Q _ =>
    ∃ (actx : SSL_AEAD_CTX) (ptBs : List UInt8) (outCap : Nat) (oldLen : BitVec 64)
      (R : Mem 64 → Prop), ptBs.length = ptLen.toNat ∧
      (Eq (actx.At actxPtr) ⋆ Eq (ptBs.At ptPtr) ⋆ region outPtr outCap ⋆
        cell64 outLenPtr oldLen ⋆ R) m ∧
      (∀ (rc : BitVec 64) (actx' : SSL_AEAD_CTX) (sealedLen : BitVec 64) m',
        (Eq (actx'.At actxPtr) ⋆ Eq (ptBs.At ptPtr) ⋆ region outPtr outCap ⋆
          cell64 outLenPtr sealedLen ⋆ R) m' → Q (rc, ()) m')

@[expose] public def bsslOpenRecordSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (actxPtr, recPtr, recLen, outPtPtr, outLenPtr, outTypePtr, ()) m Q _ =>
    ∃ (actx : SSL_AEAD_CTX) (recBs : List UInt8) (outCap : Nat) (oldLen : BitVec 64)
      (oldType : BitVec 8) (R : Mem 64 → Prop), recBs.length = recLen.toNat ∧
      (Eq (actx.At actxPtr) ⋆ Eq (recBs.At recPtr) ⋆ region outPtPtr outCap ⋆
        cell64 outLenPtr oldLen ⋆ cell (t := i8) outTypePtr oldType ⋆ R) m ∧
      (∀ (rc : BitVec 64) (actx' : SSL_AEAD_CTX) (ptBs : List UInt8) (tailCap : Nat)
          (ptLen : BitVec 64) (ctype : BitVec 8) m',
        ptBs.length = ptLen.toNat → ptBs.length + tailCap = outCap →
        (Eq (actx'.At actxPtr) ⋆ Eq (recBs.At recPtr) ⋆ Eq (ptBs.At outPtPtr) ⋆
          region (outPtPtr + ptLen) tailCap ⋆ cell64 outLenPtr ptLen ⋆
          cell (t := i8) outTypePtr ctype ⋆ R) m' → Q (rc, ()) m')

@[expose] public def bsslRotateTrafficKeySpec : Spec [i64, i32] [i32] :=
  fun (hsPtr, _isRead, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop), (Eq (hs.At hsPtr) ⋆ R) m ∧
      ∀ (ok : BitVec 32) (hs' : SSL_HANDSHAKE) m',
        hs'.state = hs.state → hs'.dead = hs.dead → hs'.is_server = hs.is_server →
        hs'.key_update_pending = hs.key_update_pending →
        (Eq (hs'.At hsPtr) ⋆ R) m' → Q (ok, ()) m'

@[expose] public def bsslTranscriptUpdateSpec : Spec [i64, i64, i64] [i32] :=
  fun (trPtr, dataPtr, dataLen, ()) m Q _ =>
    ∃ (tr : SSL_TRANSCRIPT) (dataBs : List UInt8) (R : Mem 64 → Prop),
      dataBs.length = dataLen.toNat ∧ (Eq (tr.At trPtr) ⋆ Eq (dataBs.At dataPtr) ⋆ R) m ∧
      ∀ (ok : BitVec 32) (tr' : SSL_TRANSCRIPT) m',
        (Eq (tr'.At trPtr) ⋆ Eq (dataBs.At dataPtr) ⋆ R) m' → Q (ok, ()) m'

public theorem wpRoInd_seal_write_aead {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {hsPtr outPtr outLenPtr ptPtr oldLen : BitVec 64}
    {hs : SSL_HANDSHAKE} {ptBs : List UInt8} {outCap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    {a_ctx a_ct a_pt a_len a_out a_olen : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hSeal : Γ.Has "bssl_tls_seal_record" bsslSealRecordSpec)
    (hptL : ptBs.length = (Arg.val a_len).toNat)
    (hctx : Arg.val a_ctx = hsPtr + 904#64) (hpt : Arg.val a_pt = ptPtr)
    (hout : Arg.val a_out = outPtr) (holen : Arg.val a_olen = outLenPtr)
    (hm : (Eq (hs.At hsPtr) ⋆ Eq (ptBs.At ptPtr) ⋆ region outPtr outCap ⋆
      cell64 outLenPtr oldLen ⋆ R) m)
    (hk : ∀ rc (aead' : SSL_AEAD_CTX) (sLen : BitVec 64) m',
      (Eq ((hs.set_write_aead aead').At hsPtr) ⋆ Eq (ptBs.At ptPtr) ⋆ region outPtr outCap ⋆
        cell64 outLenPtr sLen ⋆ R) m' → wpRoInd ro Γ Ψ Q X (k (rc, ())) m') :
    wpRoInd ro Γ Ψ Q X (.call "bssl_tls_seal_record" (as := [i64, i64, i64, i64, i64, i64])
      (bs := [i64]) (a_ctx, a_ct, a_pt, a_len, a_out, a_olen, ()) k) m := by
  have hwf := hs_sub_focus hsPtr hs 904 608 hs.write_aead.toBytes
    (Eq (ptBs.At ptPtr) ⋆ region outPtr outCap ⋆ cell64 outLenPtr oldLen ⋆ R)
    m (by decide) (SSL_HANDSHAKE.slice_write_aead hs) (by fperm hm)
  refine FC.Head.head_wpRoInd_call
    (vs := (hsPtr + 904#64, Arg.val a_ct, ptPtr, Arg.val a_len, outPtr, outLenPtr, ()))
    (by simp [vals, hctx, hpt, hout, holen])
    (hSeal _ m _ _ ⟨hs.write_aead, ptBs, outCap, oldLen, _, hptL, by fperm hwf,
      fun rc aead' sLen m' hm' => hk rc aead' sLen m' (by
        have hu := hs_sub_unfocus hsPtr hs (hs.set_write_aead aead') 904 608 aead'.toBytes
          (Eq (ptBs.At ptPtr) ⋆ region outPtr outCap ⋆ cell64 outLenPtr sLen ⋆ R) m' (by decide)
          (SSL_AEAD_CTX.toBytes_length aead') (SSL_HANDSHAKE.set_write_aead_toBytes hs aead')
          (by fperm hm')
        fperm hu)⟩)

public theorem wpRoInd_open_read_aead {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {hsPtr recPtr outPtPtr outLenPtr outTypePtr oldLen : BitVec 64}
    {oldType : BitVec 8} {hs : SSL_HANDSHAKE} {recBs : List UInt8} {outCap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    {a_ctx a_rec a_rlen a_pt a_olen a_ot : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hOpen : Γ.Has "bssl_tls_open_record" bsslOpenRecordSpec)
    (hrL : recBs.length = (Arg.val a_rlen).toNat)
    (hctx : Arg.val a_ctx = hsPtr + 296#64) (hrec : Arg.val a_rec = recPtr)
    (hpt : Arg.val a_pt = outPtPtr) (holen : Arg.val a_olen = outLenPtr)
    (hot : Arg.val a_ot = outTypePtr)
    (hm : (Eq (hs.At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ region outPtPtr outCap ⋆
      cell64 outLenPtr oldLen ⋆ cell (t := i8) outTypePtr oldType ⋆ R) m)
    (hk : ∀ rc (aead' : SSL_AEAD_CTX) (ptBs : List UInt8) (tailCap : Nat)
        (ptLen : BitVec 64) (ctype : BitVec 8) m',
      ptBs.length = ptLen.toNat → ptBs.length + tailCap = outCap →
      (Eq ((hs.set_read_aead aead').At hsPtr) ⋆ Eq (recBs.At recPtr) ⋆ Eq (ptBs.At outPtPtr) ⋆
        region (outPtPtr + ptLen) tailCap ⋆ cell64 outLenPtr ptLen ⋆
        cell (t := i8) outTypePtr ctype ⋆ R) m' → wpRoInd ro Γ Ψ Q X (k (rc, ())) m') :
    wpRoInd ro Γ Ψ Q X (.call "bssl_tls_open_record" (as := [i64, i64, i64, i64, i64, i64])
      (bs := [i64]) (a_ctx, a_rec, a_rlen, a_pt, a_olen, a_ot, ()) k) m := by
  have hrf := hs_sub_focus hsPtr hs 296 608 hs.read_aead.toBytes
    (Eq (recBs.At recPtr) ⋆ region outPtPtr outCap ⋆ cell64 outLenPtr oldLen ⋆
      cell (t := i8) outTypePtr oldType ⋆ R)
    m (by decide) (SSL_HANDSHAKE.slice_read_aead hs) (by fperm hm)
  refine FC.Head.head_wpRoInd_call
    (vs := (hsPtr + 296#64, recPtr, Arg.val a_rlen, outPtPtr, outLenPtr, outTypePtr, ()))
    (by simp [vals, hctx, hrec, hpt, holen, hot])
    (hOpen _ m _ _ ⟨hs.read_aead, recBs, outCap, oldLen, oldType, _, hrL, by fperm hrf,
      fun rc aead' ptBs tailCap ptLen ctype m' hpl hsum hm' =>
        hk rc aead' ptBs tailCap ptLen ctype m'
        hpl hsum (by
          have hu := hs_sub_unfocus hsPtr hs (hs.set_read_aead aead') 296 608 aead'.toBytes
            (Eq (recBs.At recPtr) ⋆ Eq (ptBs.At outPtPtr) ⋆ region (outPtPtr + ptLen) tailCap ⋆
              cell64 outLenPtr ptLen ⋆ cell (t := i8) outTypePtr ctype ⋆ R) m' (by decide)
            (SSL_AEAD_CTX.toBytes_length aead') (SSL_HANDSHAKE.set_read_aead_toBytes hs aead')
            (by fperm hm')
          fperm hu)⟩)

/-! ## 1. Wire Primitives, Config (`set_sni`, `set_alpn`), & Alert Helpers -/

@[expose] public def cwReadU16Spec : Spec [i64] [i16] :=
  fun (p, ()) m Q _ =>
    ∃ (b0 b1 : UInt8) (rest : List UInt8) (R : Mem 64 → Prop),
      (Eq ((b0 :: b1 :: rest).At p) ⋆ R) m ∧ 2 + rest.length ≤ 2 ^ 64 ∧
      Q (BitVec.ofNat 16 ((Spec.decodeU16BE [b0, b1]).getD 0), ()) m

public theorem cw_read_u16_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, cwReadU16Spec a m Q X → Func.wpRoInd ro Γ Ψ cw_read_u16_body a m Q X := by
  rintro ⟨p, ⟨⟩⟩ m Q X ⟨b0, b1, rest, R, hm, hfit, hQ⟩
  unfold Func.wpRoInd cw_read_u16_body
  sym => fsteps; tactic =>
    simp (config := { zetaDelta := true }) only [List.drop_zero, List.drop_succ_cons,
      List.take_succ_cons, List.take_zero, FC.ofInt_ofBytes_singleton] at *
    have h16 : (b0.toBitVec.setWidth 16 <<< 8 ||| b1.toBitVec.setWidth 16) =
        BitVec.ofNat 16 ((Spec.decodeU16BE [b0, b1]).getD 0) := by
      apply BitVec.eq_of_toNat_eq; have := b0.toNat_lt; have := b1.toNat_lt
      have h := bv_or_u8_shl b1 0 b0.toNat (bv_u8_shl_toNat 16 b0 8 (by decide)) (by decide)
      simp only [BitVec.shiftLeft_zero, Nat.pow_zero, Nat.mul_one] at h
      rw [h, BitVec.toNat_ofNat]; dsimp only [Spec.decodeU16BE, Option.getD]
      rw [Nat.mod_eq_of_lt (by omega)]
    simpa [h16] using hQ

@[expose] public def cwReadU24Spec : Spec [i64] [i32] :=
  fun (p, ()) m Q _ =>
    ∃ (b0 b1 b2 : UInt8) (rest : List UInt8) (R : Mem 64 → Prop),
      (Eq ((b0 :: b1 :: b2 :: rest).At p) ⋆ R) m ∧ 3 + rest.length ≤ 2 ^ 64 ∧
      Q (BitVec.ofNat 32 ((Spec.decodeU24BE [b0, b1, b2]).getD 0), ()) m

public theorem cw_read_u24_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, cwReadU24Spec a m Q X → Func.wpRoInd ro Γ Ψ cw_read_u24_body a m Q X := by
  rintro ⟨p, ⟨⟩⟩ m Q X ⟨b0, b1, b2, rest, R, hm, hfit, hQ⟩
  unfold Func.wpRoInd cw_read_u24_body
  sym => fsteps; tactic =>
    simp (config := { zetaDelta := true }) only [List.drop_zero, List.drop_succ_cons,
      List.take_succ_cons, List.take_zero, FC.ofInt_ofBytes_singleton] at *
    have h24 : ((b0.toBitVec.setWidth 32 <<< 16) ||| (b1.toBitVec.setWidth 32 <<< 8)) |||
        b2.toBitVec.setWidth 32 = BitVec.ofNat 32 ((Spec.decodeU24BE [b0, b1, b2]).getD 0) := by
      have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; apply BitVec.eq_of_toNat_eq
      have s1 := bv_or_u8_shl b1 8 b0.toNat (bv_u8_shl_toNat 32 b0 16 (by decide)) (by decide)
      have s2 := bv_or_u8_shl b2 0 _ s1 (by decide)
      simp only [BitVec.shiftLeft_zero, Nat.pow_zero, Nat.mul_one] at s2
      rw [s2, BitVec.toNat_ofNat]; dsimp only [Spec.decodeU24BE, Option.getD]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    simpa [h24] using hQ

@[expose] public def cwWriteU16BeSpec : Spec [i64, i16] [] :=
  fun (p, v, ()) m Q _ =>
    ∃ (R : Mem 64 → Prop), (region p 2 ⋆ R) m ∧
      ∀ m', (Eq ((Spec.encodeU16BE v.toNat).At p) ⋆ R) m' → Q () m'

public theorem cw_write_u16_be_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, cwWriteU16BeSpec a m Q X → Func.wpRoInd ro Γ Ψ cw_write_u16_be_body a m Q X := by
  rintro ⟨p, v, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  obtain ⟨bs, hbsL, hm0⟩ := region_sep_elim hm; clear hm
  unfold Func.wpRoInd cw_write_u16_be_body
  sym => fsteps; tactic =>
    refine sep_eq_target (by framecalc) ?_; fold_pk
    have h2 := write_2_eq bs 0 (((v.setWidth 32).sshiftRight 8 &&& 255#32).setWidth 8)
      ((v.setWidth 32 &&& 255#32).setWidth 8) (by omega)
    simp only [List.take_zero, List.nil_append, Nat.zero_add,
      List.drop_eq_nil_of_le (by omega : bs.length ≤ 2), List.append_nil] at h2
    have hlo : ((v.setWidth 32 &&& 255#32).setWidth 8).toNat = v.toNat % 256 := by
      simpa [BitVec.ushiftRight_zero, Nat.pow_zero, Nat.div_one,
        bv_zext_toNat (by decide : 16 ≤ 32)] using bv_byte_shr_and (v.setWidth 32) 0 (by decide)
    rw [h2, bv16_shr8_and_ff, hlo]; rfl

@[expose] public def cwWriteU24BeSpec : Spec [i64, i64] [] :=
  fun (p, v, ()) m Q _ =>
    ∃ (R : Mem 64 → Prop), (region p 3 ⋆ R) m ∧
      ∀ m', (Eq ((Spec.encodeU24BE v.toNat).At p) ⋆ R) m' → Q () m'

public theorem cw_write_u24_be_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, cwWriteU24BeSpec a m Q X → Func.wpRoInd ro Γ Ψ cw_write_u24_be_body a m Q X := by
  rintro ⟨p, v, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  obtain ⟨bs, hbsL, hm0⟩ := region_sep_elim hm; clear hm
  unfold Func.wpRoInd cw_write_u24_be_body
  sym => fsteps; tactic =>
    refine sep_eq_target (by framecalc) ?_; fold_pk
    have h3 := write_3_eq bs 0 (((v >>> 16) &&& 255#64).setWidth 8)
      (((v >>> 8) &&& 255#64).setWidth 8) ((v &&& 255#64).setWidth 8) (by omega)
    simp only [List.take_zero, List.nil_append, Nat.zero_add,
      List.drop_eq_nil_of_le (by omega : bs.length ≤ 3), List.append_nil] at h3
    have hlo : ((v &&& 255#64).setWidth 8).toNat = v.toNat % 256 := by
      simpa [BitVec.ushiftRight_zero, Nat.pow_zero, Nat.div_one] using
        bv_byte_shr_and v 0 (by decide)
    rw [h3, bv_byte_shr_and v 16 (by decide), bv_byte_shr_and v 8 (by decide), hlo]; rfl

@[expose] public def cwFailSpec : Spec [i64, i32] [i32] :=
  fun (hsPtr, alert, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop), (Eq (hs.At hsPtr) ⋆ R) m ∧
      ∀ (hs' : SSL_HANDSHAKE) m',
        hs'.state = 255#32 → hs'.wait = 0#32 → hs'.dead = 1#8 → hs'.last_alert = alert →
        hs'.peer_alert_received = hs.peer_alert_received →
        (Eq (hs'.At hsPtr) ⋆ R) m' → Q (-alert, ()) m'

public theorem cw_fail_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hFail : Γ.Has "bssl_tls13_fail_closed" bsslFailClosedSpec) :
    ∀ a m Q X, cwFailSpec a m Q X → Func.wpRoInd ro Γ Ψ cw_fail_body a m Q X := by
  rintro ⟨hsPtr, alert, ⟨⟩⟩ m Q X ⟨hs, R, hm, hQ⟩
  unfold Func.wpRoInd cw_fail_body
  sym => fsteps; fcall! hFail; fsteps; tactic =>
    exact hQ _ _ ‹_› ‹_› ‹_› ‹_› ‹_› (by framecalc)

@[expose] public def isFlightBoundary (p n : BitVec 32) : Bool :=
  ((p == 0#32 || p == 2#32) && (n == 3#32 || n == 2#32 || n == 1#32)) || (p == 7#32 && n == 14#32)

@[expose] public def cwIsFlightBoundarySpec : Spec [i32, i32] [i8] :=
  fun (p, n, ()) m Q _ => Q (if isFlightBoundary p n then 1#8 else 0#8, ()) m

public theorem cw_is_flight_boundary_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, cwIsFlightBoundarySpec a m Q X →
      Func.wpRoInd ro Γ Ψ cw_is_flight_boundary_body a m Q X := by
  rintro ⟨p, n, ⟨⟩⟩ m Q X hQ
  unfold Func.wpRoInd cw_is_flight_boundary_body
  dsimp only [cwIsFlightBoundarySpec, isFlightBoundary] at hQ
  sym => fsteps <;> tactic => simp_all [beq_iff_eq]

private theorem hs_slice_after_len_mask (hs hs1 : SSL_HANDSHAKE) (off lenOff : Nat)
    (srcBs : List UInt8) (lenV : BitVec 8) (maskV : BitVec 16)
    (hL : off + srcBs.length ≤ 2752) (hhs1 : hs1 = hsSliceUpdate hs off srcBs.length srcBs)
    (hlenDisj : lenOff + 1 ≤ off) (hmaskDisj : 2462 ≤ off)
    (hsLen : SSL_HANDSHAKE) (hlenEq : hsLen.toBytes = hs1.toBytes.take lenOff ++
      Int.toBytes 1 lenV.toInt ++ hs1.toBytes.drop (lenOff + 1)) :
    ((hsLen.set_ch_exts_sent_mask maskV).toBytes.drop off).take srcBs.length = srcBs := by
  have h1 : (hsLen.toBytes.drop off).take srcBs.length =
      (hs1.toBytes.drop off).take srcBs.length := by
    rw [hlenEq]
    exact slice_disjoint_preserved hs1.toBytes _ 2752 lenOff 1 off srcBs.length
      (SSL_HANDSHAKE.toBytes_length hs1) (Int.toBytes_length _ _) (by omega) (Or.inr (by omega))
  have h2 : ((hsLen.set_ch_exts_sent_mask maskV).toBytes.drop off).take srcBs.length =
      (hsLen.toBytes.drop off).take srcBs.length := by
    rw [← SSL_HANDSHAKE.set_ch_exts_sent_mask_toBytes]
    exact slice_disjoint_preserved hsLen.toBytes _ 2752 2460 2 off srcBs.length
      (SSL_HANDSHAKE.toBytes_length hsLen) (Int.toBytes_length _ _) (by decide) (Or.inr (by omega))
  rw [h2, h1, hhs1, hsSliceUpdate_toBytes hs off srcBs.length srcBs rfl (by omega),
    List.append_assoc, List.drop_left' (List.length_take_of_le
      (by rw [SSL_HANDSHAKE.toBytes_length]; omega)), List.take_left' rfl]

/-- `bssl_tls13_set_sni` validates `(hs, host, 1 ≤ host_len ≤ 64)`, copies `host` into
`hs->sni[0..host_len)`, updates `hs->sni_len` and `hs->ch_exts_sent_mask |= BSSL_EXT_BIT_SNI`. -/
public theorem bssl_tls13_set_sni_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" bsslMemcpyU8Spec)
    (hsPtr hostPtr hostLen : BitVec 64) (hs : SSL_HANDSHAKE) (hostBs : List UInt8)
    (R : Mem 64 → Prop) (m : Mem 64) (hhostL : hostBs.length = hostLen.toNat)
    (hm : (Eq (hs.At hsPtr) ⋆ Eq (hostBs.At hostPtr) ⋆ R) m)
    (Q : Post [i32]) (X : XPost)
    (hQ : if hsPtr = 0#64 ∨ hostPtr = 0#64 ∨ hostLen = 0#64 ∨ 64 < hostLen.toNat then
        Q (0#32, ()) m
      else ∀ (hs' : SSL_HANDSHAKE) m',
        hs'.sni_len = hostLen.setWidth 8 → hs'.ch_exts_sent_mask = hs.ch_exts_sent_mask ||| 1#16 →
        (hs'.toBytes.drop 2600).take hostLen.toNat = hostBs →
        (Eq (hs'.At hsPtr) ⋆ Eq (hostBs.At hostPtr) ⋆ R) m' → Q (1#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_tls13_set_sni_body (hsPtr, hostPtr, hostLen, ()) m Q X := by
  unfold Func.wpRoInd bssl_tls13_set_sni_body
  by_cases hbad : hsPtr = 0#64 ∨ hostPtr = 0#64 ∨ hostLen = 0#64 ∨ 64 < hostLen.toNat
  · rw [ite_eq_left hbad] at hQ
    rcases hbad with rfl | rfl | rfl | hgt
    · sym => fsteps
    · sym => fsteps
    · sym => fsteps
    · have : 64#64 < hostLen := by rw [BitVec.lt_def]; simp; omega
      sym => fsteps
  · rw [ite_eq_right hbad] at hQ; simp only [not_or, not_lt] at hbad
    rcases hbad with ⟨hnnHs, hnnHost, hnzLen, hle64⟩
    have hnotGt : ¬ (64#64 < hostLen) := by rw [BitVec.lt_def]; simp; omega
    have hfit : 2600 + hostLen.toNat ≤ 2752 := by omega
    have hmF := hs_slice_focus_region hsPtr hs 2600 hostLen.toNat (Eq (hostBs.At hostPtr) ⋆ R) m
      hfit (by fperm hm)
    sym =>
      fsteps; ftactic =>
        refine FC.Head.head_wpRoInd_call (vs := (hsPtr + 2600#64, hostPtr, hostLen, ()))
          (by simp [vals, Arg.val, bv64_signExtend_zero, BitVec.add_zero])
          (hMemcpy _ _ _ _ ⟨hostBs, _, hhostL, by fperm hmF, fun m1 hm1 => ?_⟩)
        obtain ⟨hs1, hhs1⟩ : ∃ hs1, hs1 = hsSliceUpdate hs 2600 hostLen.toNat hostBs := ⟨_, rfl⟩
        have hm1' : (Eq (hs1.At hsPtr) ⋆ Eq (hostBs.At hostPtr) ⋆ R) m1 := by
          rw [hhs1]; have hu := hs_slice_unfocus hsPtr hs 2600 hostLen.toNat hostBs
            (Eq (hostBs.At hostPtr) ⋆ R) m1 hhostL hfit (by fperm hm1); fperm hu
        clear hm1 hmF
        have hmask1 : hs1.ch_exts_sent_mask = hs.ch_exts_sent_mask := hhs1 ▸
          hs_slice_field_eq hhostL hfit (Or.inl (by decide)) rfl
            (SSL_HANDSHAKE.slice_ch_exts_sent_mask _) (SSL_HANDSHAKE.slice_ch_exts_sent_mask hs)
        sym => fsteps; tactic =>
          let hs2 := (hs1.set_sni_len (hostLen.setWidth 8)).set_ch_exts_sent_mask
            (hs.ch_exts_sent_mask ||| 1#16)
          have hmaskEq : BitVec.setWidth 16 (BitVec.setWidth 32 hs1.ch_exts_sent_mask ||| 1#32) =
              hs.ch_exts_sent_mask ||| 1#16 := by
            rw [hmask1, show (1#32 : BitVec 32) = (1#16).setWidth 32 from rfl,
              bv16_or_zext32_trunc16]
          have hsni2 : (hs2.toBytes.drop 2600).take hostLen.toNat = hostBs := by
            rw [← hhostL]
            exact hs_slice_after_len_mask hs hs1 2600 2454 hostBs (hostLen.setWidth 8)
              (hs.ch_exts_sent_mask ||| 1#16) (by omega) (hhostL ▸ hhs1) (by decide) (by decide)
              (hs1.set_sni_len (hostLen.setWidth 8)) (SSL_HANDSHAKE.set_sni_len_toBytes hs1 _).symm
          apply hQ hs2 _ rfl rfl hsni2; dsimp only [hs2]; rw [← hmaskEq]; framecalc

/-- `bssl_tls13_set_alpn` validates `(hs, protos, 2 ≤ len ≤ 32)` and RFC 7301 wire-list
framing (`validAlpnList`), copying into `hs->alpn`, setting `hs->alpn_len` and
`hs->ch_exts_sent_mask |= BSSL_EXT_BIT_ALPN`, or returning `0` without mutating `hs`. -/
public theorem bssl_tls13_set_alpn_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" bsslMemcpyU8Spec)
    (hsPtr protosPtr protosLen : BitVec 64) (hs : SSL_HANDSHAKE) (protosBs : List UInt8)
    (R : Mem 64 → Prop) (m : Mem 64) (hprotosL : protosBs.length = protosLen.toNat)
    (hm : (Eq (hs.At hsPtr) ⋆ Eq (protosBs.At protosPtr) ⋆ R) m)
    (Q : Post [i32]) (X : XPost)
    (hQ : if hsPtr = 0#64 ∨ protosPtr = 0#64 ∨ protosLen.toNat < 2 ∨ 32 < protosLen.toNat ∨
          validAlpnList protosBs = false then Q (0#32, ()) m
      else ∀ (hs' : SSL_HANDSHAKE) m',
        hs'.alpn_len = protosLen.setWidth 8 →
        hs'.ch_exts_sent_mask = hs.ch_exts_sent_mask ||| 8#16 →
        (hs'.toBytes.drop 2664).take protosLen.toNat = protosBs →
        (Eq (hs'.At hsPtr) ⋆ Eq (protosBs.At protosPtr) ⋆ R) m' → Q (1#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_tls13_set_alpn_body (hsPtr, protosPtr, protosLen, ()) m Q X := by
  unfold Func.wpRoInd bssl_tls13_set_alpn_body
  by_cases hguard : hsPtr = 0#64 ∨ protosPtr = 0#64 ∨ protosLen.toNat < 2 ∨ 32 < protosLen.toNat
  · have hcond : hsPtr = 0#64 ∨ protosPtr = 0#64 ∨ protosLen.toNat < 2 ∨ 32 < protosLen.toNat ∨
        validAlpnList protosBs = false := by
      rcases hguard with h | h | h | h <;> simp [h]
    rw [ite_eq_left hcond] at hQ
    rcases hguard with rfl | rfl | hlt2 | hgt32
    · sym => fsteps
    · sym => fsteps
    · have : protosLen < 2#64 := by rw [BitVec.lt_def]; simp; omega
      sym => fsteps
    · have : 32#64 < protosLen := by rw [BitVec.lt_def]; simp; omega
      sym => fsteps
  · simp only [not_or, not_lt] at hguard; rcases hguard with ⟨hnnHs, hnnP, hge2, hle32⟩
    have hnotLt2 : ¬ (protosLen < 2#64) := by rw [BitVec.lt_def]; simp; omega
    have hnotGt32 : ¬ (32#64 < protosLen) := by rw [BitVec.lt_def]; simp; omega
    have hfitP : protosBs.length ≤ 2 ^ 64 := by omega
    let Inv : Tup Val [i64] → Mem 64 → Prop := fun (p, ()) m' =>
      m' = m ∧ p.toNat ≤ protosLen.toNat ∧
      validAlpnListAux protosBs p.toNat (protosLen.toNat - p.toNat) = validAlpnList protosBs
    have hStepNat : ∀ (p : BitVec 64) (hplt : p.toNat < protosBs.length),
        (p + 1 + (protosBs[p.toNat]'hplt).toBitVec.setWidth 64).toNat =
          p.toNat + 1 + (protosBs[p.toNat]'hplt).toNat := fun p hplt => by
      have := (protosBs[p.toNat]'hplt).toNat_lt
      rw [BitVec.toNat_add, BitVec.toNat_add, bv_zext_toNat (by decide : 8 ≤ 64),
        UInt8.toNat_toBitVec, show (1 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hElem : ∀ (p : BitVec 64) (hplt : p.toNat < protosBs.length),
        BitVec.ofInt 8 (Int.ofBytes ((protosBs.drop p.toNat).take 1)) =
          (protosBs[p.toNat]'hplt).toBitVec := fun p hplt => by
      rw [List.drop_eq_getElem_cons hplt, List.take_succ_cons, List.take_zero,
        FC.ofInt_ofBytes_singleton]
    sym =>
      fsteps_nogrp; ftactic =>
        refine wpRoInd_loop_inv Inv (fun (p, ()) _ => protosLen.toNat - p.toNat)
          (fun J hJ => ?_) (fun J (p, ()) m' hInv ih => ?_)
      · fsteps; tactic => exact ⟨rfl, Nat.zero_le _, by simp [validAlpnList, hprotosL]⟩
      · ftactic => rename_i hmEq hple hval; subst hmEq
        fsteps
        · tactic =>
            have hplt : p.toNat < protosBs.length := by rw [BitVec.lt_def] at *; omega
            simp (config := { zetaDelta := true }) only [hElem p hplt] at *
            have hnz : (protosBs[p.toNat]'hplt).toNat = 0 := by
              have hbv0 := congrArg BitVec.toNat ‹BitVec.setWidth 64 _ = 0#64›
              rwa [bv_zext_toNat (by decide : 8 ≤ 64), UInt8.toNat_toBitVec] at hbv0
            have hfalse : validAlpnList protosBs = false := hval.symm.trans (by
              cases hf : protosLen.toNat - p.toNat with
              | zero => omega | succ f' => simp [validAlpnListAux, hplt, hnz])
            rw [ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr hfalse))))] at hQ; exact hQ
        · tactic =>
            have hplt : p.toNat < protosBs.length := by rw [BitVec.lt_def] at *; omega
            have := (protosBs[p.toNat]'hplt).toNat_lt
            simp (config := { zetaDelta := true }) only [hElem p hplt, BitVec.lt_def,
              UInt8.toNat_toBitVec, show (1 : BitVec 64).toNat = 1 from rfl] at *
            have hfalse : validAlpnList protosBs = false := hval.symm.trans (by
              cases hf : protosLen.toNat - p.toNat with
              | zero => omega
              | succ f' => simp [validAlpnListAux, hplt, show p.toNat + 1 +
                  (protosBs[p.toNat]'hplt).toNat > protosBs.length by omega])
            rw [ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr hfalse))))] at hQ; exact hQ
        · tactic =>
            have hplt : p.toNat < protosBs.length := by rw [BitVec.lt_def] at *; omega
            simp (config := { zetaDelta := true }) only [hElem p hplt] at *
            have hnNe0 : (protosBs[p.toNat]'hplt).toNat ≠ 0 := fun hz =>
              ‹¬ BitVec.setWidth 64 _ = 0#64› (BitVec.eq_of_toNat_eq
                (by rw [bv_zext_toNat (by decide : 8 ≤ 64), UInt8.toNat_toBitVec]; exact hz))
            rw [hStepNat p hplt]; omega
        · tactic =>
            have hplt : p.toNat < protosBs.length := by rw [BitVec.lt_def] at *; omega
            have := (protosBs[p.toNat]'hplt).toNat_lt
            simp (config := { zetaDelta := true }) only [hElem p hplt, BitVec.lt_def,
              UInt8.toNat_toBitVec, show (1 : BitVec 64).toNat = 1 from rfl] at *
            have hnNe0 : (protosBs[p.toNat]'hplt).toNat ≠ 0 := fun hz =>
              ‹¬ BitVec.setWidth 64 _ = 0#64› (BitVec.eq_of_toNat_eq
                (by rw [bv_zext_toNat (by decide : 8 ≤ 64), UInt8.toNat_toBitVec]; exact hz))
            rw [hStepNat p hplt]; refine ⟨trivial, by omega, ?_⟩
            cases hf : protosLen.toNat - p.toNat with
            | zero => omega
            | succ f' =>
              rw [hf] at hval; simp only [validAlpnListAux, hplt, ↓reduceDIte] at hval
              have hcond0 : ((protosBs[p.toNat]'hplt).toNat == 0 ||
                  decide (p.toNat + 1 + (protosBs[p.toNat]'hplt).toNat >
                    protosBs.length)) = false := by
                simp [hnNe0]; omega
              simp only [hcond0, Bool.false_eq_true, ↓reduceIte] at hval
              exact hval.symm ▸ validAlpnListAux_mono protosBs _ _ f' (by omega) (by omega)
        · ftactic =>
            have hpEq : p.toNat = protosLen.toNat := by rw [BitVec.lt_def] at *; omega
            have hvTrue : validAlpnList protosBs = true := by rw [← hval, hpEq, Nat.sub_self]; rfl
            rw [ite_eq_right (by simp [hnnHs, hnnP, hvTrue]; omega)] at hQ
            have hfit : 2664 + protosLen.toNat ≤ 2752 := by omega
            have hmF := hs_slice_focus_region hsPtr hs 2664 protosLen.toNat
              (Eq (protosBs.At protosPtr) ⋆ R) m' hfit (by fperm hm)
            refine FC.Head.head_wpRoInd_call (vs := (hsPtr + 2664#64, protosPtr, protosLen, ()))
              (by simp [vals, Arg.val, bv64_signExtend_zero, BitVec.add_zero])
              (hMemcpy _ _ _ _ ⟨protosBs, _, hprotosL, by fperm hmF, fun m1 hm1 => ?_⟩)
            obtain ⟨hs1, hhs1⟩ : ∃ hs1,
                hs1 = hsSliceUpdate hs 2664 protosLen.toNat protosBs := ⟨_, rfl⟩
            have hm1' : (Eq (hs1.At hsPtr) ⋆ Eq (protosBs.At protosPtr) ⋆ R) m1 := by
              rw [hhs1]; have hu := hs_slice_unfocus hsPtr hs 2664 protosLen.toNat protosBs
                (Eq (protosBs.At protosPtr) ⋆ R) m1 hprotosL hfit (by fperm hm1); fperm hu
            clear hm1 hmF
            have hmask1 : hs1.ch_exts_sent_mask = hs.ch_exts_sent_mask := hhs1 ▸
              hs_slice_field_eq hprotosL hfit (Or.inl (by decide)) rfl
                (SSL_HANDSHAKE.slice_ch_exts_sent_mask _) (SSL_HANDSHAKE.slice_ch_exts_sent_mask hs)
            sym => fsteps; tactic =>
              let hs2 := (hs1.set_alpn_len (protosLen.setWidth 8)).set_ch_exts_sent_mask
                (hs.ch_exts_sent_mask ||| 8#16)
              have hmaskEq :
                  BitVec.setWidth 16 (BitVec.setWidth 32 hs1.ch_exts_sent_mask ||| 8#32) =
                  hs.ch_exts_sent_mask ||| 8#16 := by
                rw [hmask1, show (8#32 : BitVec 32) = (8#16).setWidth 32 from rfl,
                  bv16_or_zext32_trunc16]
              have halpn2 : (hs2.toBytes.drop 2664).take protosLen.toNat = protosBs := by
                rw [← hprotosL]
                exact hs_slice_after_len_mask hs hs1 2664 2455 protosBs (protosLen.setWidth 8)
                  (hs.ch_exts_sent_mask ||| 8#16) (by omega) (hprotosL ▸ hhs1)
                  (by decide) (by decide)
                  (hs1.set_alpn_len (protosLen.setWidth 8))
                  (SSL_HANDSHAKE.set_alpn_len_toBytes hs1 _).symm
              apply hQ hs2 _ rfl rfl halpn2; dsimp only [hs2]; rw [← hmaskEq]; framecalc

/-- `bssl_tls13_process_alert` enforces RFC 8446 §6 alert handling: `len ≠ 2 → -50`,
warning `close_notify (1, 0) → 0`, `user_canceled (1, 90)` cap `4`, bad warning `→ -50`,
peer fatal `(2, desc)` sets `peer_alert_received` and fails closed WITHOUT echo, other `→ -47`. -/
@[expose] public def bsslProcessAlertSpec : Spec [i64, i64, i64, i64, i64, i8] [i32] :=
  fun (hsPtr, alertPtr, alertLen, _outPtr, outLenPtr, _allowPlain, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (alertBs : List UInt8) (oldOutLen : BitVec 64) (R : Mem 64 → Prop),
      alertBs.length = alertLen.toNat ∧
      let outLenMem := if outLenPtr = 0#64 then emp else cell64 outLenPtr oldOutLen
      let outLenZero := if outLenPtr = 0#64 then emp else cell64 outLenPtr 0#64
      (Eq (hs.At hsPtr) ⋆ Eq (alertBs.At alertPtr) ⋆ outLenMem ⋆ R) m ∧
      if hsPtr = 0#64 ∨ alertPtr = 0#64 then
        ∀ m', (Eq (hs.At hsPtr) ⋆ Eq (alertBs.At alertPtr) ⋆ outLenZero ⋆ R) m' → Q (-80#32, ()) m'
      else if alertLen ≠ 2#64 then
        ∀ (hs' : SSL_HANDSHAKE) m', hs'.state = 255#32 → hs'.dead = 1#8 → hs'.last_alert = 50#32 →
          (Eq (hs'.At hsPtr) ⋆ Eq (alertBs.At alertPtr) ⋆ outLenZero ⋆ R) m' → Q (-50#32, ()) m'
      else match alertBs with
      | [lvl, desc] =>
        if lvl = 1 then
          if desc = 0 then
            ∀ m', (Eq (hs.At hsPtr) ⋆ Eq (alertBs.At alertPtr) ⋆ outLenZero ⋆ R) m' →
              Q (0#32, ()) m'
          else if desc ≠ 90 then
            ∀ (hs' : SSL_HANDSHAKE) m', hs'.state = 255#32 → hs'.dead = 1#8 →
              hs'.last_alert = 50#32 →
              (Eq (hs'.At hsPtr) ⋆ Eq (alertBs.At alertPtr) ⋆ outLenZero ⋆ R) m' → Q (-50#32, ()) m'
          else
            let nextWarn := hs.warning_alert_count + 1#8
            if 4 < nextWarn.toNat then
              ∀ (hs' : SSL_HANDSHAKE) m', hs'.state = 255#32 → hs'.dead = 1#8 →
                hs'.last_alert = 10#32 →
                (Eq (hs'.At hsPtr) ⋆ Eq (alertBs.At alertPtr) ⋆ outLenZero ⋆ R) m' →
                  Q (-10#32, ()) m'
            else ∀ m', (Eq ((hs.set_warning_alert_count nextWarn).At hsPtr) ⋆
                Eq (alertBs.At alertPtr) ⋆ outLenZero ⋆ R) m' → Q (2#32, ()) m'
        else if lvl = 2 then
          let recPeer := if desc ≠ 0 then desc.toBitVec else 1#8
          let pad := if desc ≠ 0 then desc.toBitVec.setWidth 32 else 10#32
          ∀ (hs' : SSL_HANDSHAKE) m', hs'.state = 255#32 → hs'.wait = 0#32 → hs'.dead = 1#8 →
            hs'.last_alert = pad → hs'.peer_alert_received = recPeer →
            (Eq (hs'.At hsPtr) ⋆ Eq (alertBs.At alertPtr) ⋆ outLenZero ⋆ R) m' → Q (-pad, ()) m'
        else ∀ (hs' : SSL_HANDSHAKE) m', hs'.state = 255#32 → hs'.dead = 1#8 →
          hs'.last_alert = 47#32 →
          (Eq (hs'.At hsPtr) ⋆ Eq (alertBs.At alertPtr) ⋆ outLenZero ⋆ R) m' → Q (-47#32, ()) m'
      | _ => True

public theorem bssl_tls13_process_alert_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hFail : Γ.Has "bssl_tls13_fail_closed" bsslFailClosedSpec)
    (hEmit : Γ.Has "bssl_tls13_fail_emit" bsslFailEmitSpec) :
    ∀ a m Q X, bsslProcessAlertSpec a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_process_alert_body a m Q X := by
  rintro ⟨hsPtr, alertPtr, alertLen, outPtr, outLenPtr, allowPlain, ⟨⟩⟩ m Q X
    ⟨hs, alertBs, oldOutLen, R, hL, hm, hpost⟩
  unfold Func.wpRoInd bssl_tls13_process_alert_body
  refine wpRoInd_join_group (fun () m1 =>
    (Eq (hs.At hsPtr) ⋆ Eq (alertBs.At alertPtr) ⋆
      (if outLenPtr = 0#64 then emp else cell64 outLenPtr 0#64) ⋆ R) m1) ?_ ?_
  · intro ⟨⟩ m1 hm1
    by_cases hnull : hsPtr = 0#64 ∨ alertPtr = 0#64
    · rw [ite_eq_left hnull] at hpost; rcases hnull with rfl | rfl <;> (sym => fsteps <;> framecalc)
    · rw [ite_eq_right hnull] at hpost; simp only [not_or] at hnull
      rcases hnull with ⟨hnnHs, hnnAl⟩
      by_cases hlen2 : alertLen ≠ 2#64
      · rw [ite_eq_left hlen2] at hpost
        sym => fsteps; fcall! hEmit; fsteps; tactic => exact hpost _ _ ‹_› ‹_› ‹_› (by framecalc)
      · rw [ite_eq_right hlen2] at hpost; have h2 := Classical.not_not.mp hlen2; subst h2
        rcases alertBs with _ | ⟨lvl, _ | ⟨desc, _ | _⟩⟩ <;> try (simp at hL)
        dsimp only at hpost; rw [bytes2_eq_cells alertPtr lvl desc] at hm1 hpost
        by_cases hl1 : lvl = 1
        · rw [ite_eq_left hl1] at hpost; subst hl1
          by_cases hd0 : desc = 0
          · rw [ite_eq_left hd0] at hpost; subst hd0; sym => fsteps; framecalc
          · rw [ite_eq_right hd0] at hpost
            have hd0Bv := uint8_zext32_ne_of_ne hd0
            by_cases hd90 : desc ≠ 90
            · rw [ite_eq_left hd90] at hpost; have hd90Bv := uint8_zext32_ne_of_ne hd90
              sym => fsteps; fcall! hEmit; fsteps; tactic =>
                exact hpost _ _ ‹_› ‹_› ‹_› (by framecalc)
            · rw [ite_eq_right hd90] at hpost; have hdEq := Classical.not_not.mp hd90; subst hdEq
              by_cases hovf : 4 < (hs.warning_alert_count + 1#8).toNat
              · rw [ite_eq_left hovf] at hpost
                have hgt4 : 4#32 <
                    ((hs.warning_alert_count.setWidth 32 + 1#32).setWidth 8).setWidth 32 := by
                  rw [bv_u8_add1_eq, BitVec.lt_def, bv_zext_toNat (by decide : 8 ≤ 32)]
                  simp; exact hovf
                sym => fsteps; fcall! hEmit; fsteps; tactic =>
                  exact hpost _ _ ‹_› ‹_› ‹_› (by framecalc)
              · rw [ite_eq_right hovf] at hpost
                have hle4 : ¬ (4#32 <
                    ((hs.warning_alert_count.setWidth 32 + 1#32).setWidth 8).setWidth 32) := by
                  rw [bv_u8_add1_eq, BitVec.lt_def, bv_zext_toNat (by decide : 8 ≤ 32),
                    show (4#32 : BitVec 32).toNat = 4 from rfl]; exact hovf
                sym => fsteps; tactic => rw [bv_u8_add1_eq] at *; framecalc
        · rw [ite_eq_right hl1] at hpost; have hl1Bv := uint8_zext32_ne_of_ne hl1
          by_cases hl2 : lvl = 2
          · rw [ite_eq_left hl2] at hpost; subst hl2
            by_cases hd0 : desc ≠ 0
            · rw [ite_eq_left hd0, ite_eq_left hd0] at hpost
              have hd0Bv := uint8_zext32_ne_of_ne hd0
              sym => fsteps; fcall! hFail; fsteps; tactic =>
                apply hpost _ _ ‹_› ‹_› ‹_› ‹_›
                simp_all [SSL_HANDSHAKE.set_peer_alert_received]; framecalc
            · rw [ite_eq_right hd0, ite_eq_right hd0] at hpost
              have hdEq := Classical.not_not.mp hd0; subst hdEq
              sym => fsteps; fcall! hFail; fsteps; tactic =>
                apply hpost _ _ ‹_› ‹_› ‹_› ‹_›
                simp_all [SSL_HANDSHAKE.set_peer_alert_received]; framecalc
          · rw [ite_eq_right hl2] at hpost; have hl2Bv := uint8_zext32_ne_of_ne hl2
            sym => fsteps; fcall! hEmit; fsteps; tactic =>
              exact hpost _ _ ‹_› ‹_› ‹_› (by framecalc)
  · intro J hJ
    by_cases hOutNull : outLenPtr = 0#64
    · simp only [hOutNull, ↓reduceIte, sep_emp] at hm hJ ⊢; sym => fsteps; framecalc
    · simp only [hOutNull, ↓reduceIte] at hm hJ ⊢; sym => fsteps; framecalc

/-- `bssl_tls13_close_notify` requires live `hs` (`dead = 0`, active `write_aead`, e.g. `14`),
seals encrypted `Alert(1, 0)` (ctype `21`), or rejects invalid/dead state with `-80`. -/
public theorem bssl_tls13_close_notify_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hSeal : Γ.Has "bssl_tls_seal_record" bsslSealRecordSpec)
    (hCwFail : Γ.Has "cw_fail" cwFailSpec)
    (hsPtr outPtr outLenPtr oldOutLen : BitVec 64) (hs : SSL_HANDSHAKE) (outCap : Nat)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (hs.At hsPtr) ⋆ region outPtr outCap ⋆
      (if outLenPtr = 0#64 then emp else cell64 outLenPtr oldOutLen) ⋆ R) m)
    (Q : Post [i32]) (X : XPost)
    (hQ : let outLenZero := if outLenPtr = 0#64 then emp else cell64 outLenPtr 0#64
      if hsPtr = 0#64 ∨ hs.dead ≠ 0#8 ∨ outPtr = 0#64 ∨ outLenPtr = 0#64 ∨
          hs.write_aead.ctx.aead = 0#64 then
        ∀ m', (Eq (hs.At hsPtr) ⋆ region outPtr outCap ⋆ outLenZero ⋆ R) m' → Q (-80#32, ()) m'
      else ∀ (rc : BitVec 64) (aead' : SSL_AEAD_CTX) (sealedLen : BitVec 64) m',
        if rc.toInt < 0 then
          ∀ (hs' : SSL_HANDSHAKE) m'', hs'.state = 255#32 → hs'.wait = 0#32 → hs'.dead = 1#8 →
            hs'.last_alert = (-rc).setWidth 32 →
            (Eq (hs'.At hsPtr) ⋆ region outPtr outCap ⋆ cell64 outLenPtr sealedLen ⋆ R) m'' →
            Q (-((-rc).setWidth 32), ()) m''
        else (Eq ((hs.set_write_aead aead').At hsPtr) ⋆ region outPtr outCap ⋆
            cell64 outLenPtr sealedLen ⋆ R) m' → Q (1#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_tls13_close_notify_body (hsPtr, outPtr, outLenPtr, ()) m Q X := by
  unfold Func.wpRoInd bssl_tls13_close_notify_body
  refine wpRoInd_join_group (fun () m1 =>
    (Eq (hs.At hsPtr) ⋆ region outPtr outCap ⋆
      (if outLenPtr = 0#64 then emp else cell64 outLenPtr 0#64) ⋆ R) m1) ?_ ?_
  · intro ⟨⟩ m1 hm1
    by_cases hBad : hsPtr = 0#64 ∨ hs.dead ≠ 0#8 ∨ outPtr = 0#64 ∨ outLenPtr = 0#64 ∨
        hs.write_aead.ctx.aead = 0#64
    · rw [ite_eq_left hBad] at hQ
      rcases hBad with rfl | hdead | rfl | hnullOut | haead
      · sym => fsteps <;> framecalc
      · have := (bv8_zext32_ne_zero _).mpr hdead; sym => fsteps <;> framecalc
      · sym => fsteps <;> framecalc
      · sym => fsteps <;> framecalc
      · sym => fsteps <;> framecalc
    · rw [ite_eq_right hBad] at hQ; simp only [not_or, Classical.not_not] at hBad
      rcases hBad with ⟨hnnHs, hd0, hnnOut, hnnOutLen, hnnAead⟩
      simp only [hnnOutLen, ↓reduceIte] at hm1
      sym =>
        fsteps; ftactic =>
          rename_i cnPtr _ _ _ _ _ _ done hdone _ _ _ pk1 hpk1 _ _ mS pk2 hpk2 _ hmS
          have hpk2Eq : pk2 = [1, 0] := by subst hpk2 hpk1; decide
          rw [hpk2Eq] at hmS
          have hmS' : (Eq (hs.At hsPtr) ⋆ Eq (([1, 0] : List UInt8).At cnPtr) ⋆
              region outPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆ R) mS := by
            obtain ⟨_, mr, hu, hdj, rfl, hmr⟩ :=
              sep_iff.mp (hmS : (Eq m1 ⋆ Eq (([1, 0] : List UInt8).At cnPtr)) mS)
            have h2 : ((Eq (hs.At hsPtr) ⋆ region outPtr outCap ⋆ cell64 outLenPtr 0#64 ⋆ R) ⋆
                Eq (([1, 0] : List UInt8).At cnPtr)) mS := sep_iff.mpr ⟨m1, mr, hu, hdj, hm1, hmr⟩
            fperm h2
          refine wpRoInd_seal_write_aead hSeal rfl (by simp [Arg.val])
            (by simp [Arg.val, bv64_signExtend_zero, BitVec.add_zero]) rfl rfl hmS'
            fun rc aead' sealedLen m2 hm2' => ?_
          by_cases hneg : rc.toInt < 0
          · have hslt : BitVec.slt rc 0#64 = true := by simp [BitVec.slt, hneg]
            sym =>
              fsteps; fcall! hCwFail; fsteps; ftactic =>
                rename_i hs3 m3 hst3 hw3 hd3 hal3 _
                obtain ⟨mr, hmrReg, hmr⟩ := stackalloc_exit (bs := [1, 0]) rfl
                  (by fperm ‹_› : (Eq (([1, 0] : List UInt8).At cnPtr) ⋆
                    (Eq (hs3.At hsPtr) ⋆ region outPtr outCap ⋆ cell64 outLenPtr sealedLen ⋆ R)) m3)
                refine ⟨mr, hmrReg, ?_⟩
                sym => fsteps; tactic =>
                  have hq := hQ rc aead' sealedLen mr; rw [ite_eq_left hneg] at hq
                  exact hq hs3 mr hst3 hw3 hd3 hal3 hmr
          · have hslt : BitVec.slt rc 0#64 = false := by simp [BitVec.slt, hneg]
            sym =>
              fsteps; ftactic =>
                obtain ⟨mr, hmrReg, hmr⟩ := stackalloc_exit (bs := [1, 0]) rfl
                  (by fperm hm2' : (Eq (([1, 0] : List UInt8).At cnPtr) ⋆
                    (Eq ((hs.set_write_aead aead').At hsPtr) ⋆ region outPtr outCap ⋆
                      cell64 outLenPtr sealedLen ⋆ R)) m2)
                refine ⟨mr, hmrReg, ?_⟩
                sym => fsteps; tactic =>
                  have hq := hQ rc aead' sealedLen mr; rw [ite_eq_right hneg] at hq; exact hq hmr
  · intro J hJ
    by_cases hOutNull : outLenPtr = 0#64
    · simp only [hOutNull, ↓reduceIte, sep_emp] at hm hJ ⊢; sym => fsteps; framecalc
    · simp only [hOutNull, ↓reduceIte] at hm hJ ⊢; sym => fsteps; framecalc

/-! ## 2. Handshake Wire Codec & Flight-Boundary Security -/

@[expose] public def HsKeypairPreserved (hs hs' : SSL_HANDSHAKE) : Prop :=
  ∀ off n, off + n ≤ 2104 ∨ (2168 ≤ off ∧ off + n ≤ 2464) ∨ (2529 ≤ off ∧ off + n ≤ 2752) →
    (hs'.toBytes.drop off).take n = (hs.toBytes.drop off).take n

@[expose] public def cwGenKeypairSpec : Spec [i64, i16] [i32] :=
  fun (hsPtr, grp, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop), (Eq (hs.At hsPtr) ⋆ R) m ∧
      ∀ (ok : BitVec 32) (hs' : SSL_HANDSHAKE) m',
        (grp ≠ 0x0017#16 → ok = 1#32) → HsKeypairPreserved hs hs' →
        (Eq (hs'.At hsPtr) ⋆ R) m' → Q (ok, ()) m'

/-- **CRITICAL SECURITY PROOF**: `cw_run_hs_msgs` fails closed with `-10`
(`-BSSL_AD_UNEXPECTED_MESSAGE`) whenever `hs->method->do_handshake` crosses an encryption-level
flight boundary (`READ_SERVER_HELLO → {READ_ENCRYPTED_EXTENSIONS, SEND_SECOND_CLIENT_HELLO,
READ_SERVER_HELLO_AFTER_HRR}`, `READ_SERVER_HELLO_AFTER_HRR → READ_ENCRYPTED_EXTENSIONS`, or
`READ_SERVER_FINISHED → DONE`) with unprocessed trailing bytes (`4 + ml < hs_len`). -/
public theorem cw_run_hs_msgs_flight_boundary_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hReadU24 : Γ.Has "cw_read_u24" cwReadU24Spec)
    (hIsFb : Γ.Has "cw_is_flight_boundary" cwIsFlightBoundarySpec)
    (hEmit : Γ.Has "bssl_tls13_fail_emit" bsslFailEmitSpec)
    (hsPtr hsBytesPtr hsLen outPtr outLenPtr oldOutLen : BitVec 64)
    (hs : SSL_HANDSHAKE) (pm : SSL_PROTOCOL_METHOD)
    (mt b0 b1 b2 : UInt8) (rest : List UInt8) (R R_ro : Mem 64 → Prop) (m : Mem 64)
    (hDirect : hs.hs_buf = 0#64 ∨ hs.hs_buf_cap = 0#64) (hDisj : m.inter ro.mem = ∅)
    (hRo : (Eq (pm.At hs.method) ⋆ R_ro) ro.mem)
    (hLen : (mt :: b0 :: b1 :: b2 :: rest).length = hsLen.toNat)
    (hTrailing : 4 + (Spec.decodeU24BE [b0, b1, b2]).getD 0 < hsLen.toNat)
    (hm : (Eq (hs.At hsPtr) ⋆ Eq ((mt :: b0 :: b1 :: b2 :: rest).At hsBytesPtr) ⋆
      cell64 outLenPtr oldOutLen ⋆ R) m)
    (hDoHs : ∀ m0, (Eq (hs.At hsPtr) ⋆ Eq ((mt :: b0 :: b1 :: b2 :: rest).At hsBytesPtr) ⋆
        cell64 outLenPtr 0#64 ⋆ R) m0 →
      Ψ pm.do_handshake [i64, i64, i64, i64, i64] [i32]
        (hsPtr, hsBytesPtr, BitVec.ofNat 64 (4 + (Spec.decodeU24BE [b0, b1, b2]).getD 0),
          outPtr, outLenPtr, ()) m0
        (fun r m1 => r.1 = 1#32 ∧ ∃ (hs1 : SSL_HANDSHAKE) (outLen1 : BitVec 64),
          isFlightBoundary hs.state hs1.state = true ∧ hs1.method = hs.method ∧
          m1.inter ro.mem = ∅ ∧ (Eq (hs1.At hsPtr) ⋆
            Eq ((mt :: b0 :: b1 :: b2 :: rest).At hsBytesPtr) ⋆ cell64 outLenPtr outLen1 ⋆ R) m1)
        (fun _ _ _ _ => False))
    (hSetWr : ∀ (hs1 : SSL_HANDSHAKE) (outLen1 : BitVec 64) m1,
      hs.state = 7#32 →
      (Eq ((hs1.set_hs_has_unprocessed 1#8).At hsPtr) ⋆
        Eq ((mt :: b0 :: b1 :: b2 :: rest).At hsBytesPtr) ⋆ cell64 outLenPtr outLen1 ⋆ R) m1 →
      Ψ pm.set_write_state [i64, i64, i64] [i32]
        (hsPtr, hsPtr + 1608#64, hs1.hash_len.setWidth 64, ()) m1
        (fun _ m2 => ∃ hs2 : SSL_HANDSHAKE, (Eq (hs2.At hsPtr) ⋆
          Eq ((mt :: b0 :: b1 :: b2 :: rest).At hsBytesPtr) ⋆ cell64 outLenPtr outLen1 ⋆ R) m2)
        (fun _ _ _ _ => False))
    (Q : Post [i32]) (X : XPost)
    (hQ : ∀ (hs' : SSL_HANDSHAKE) (outLen1 : BitVec 64) m',
      hs'.state = 255#32 → hs'.dead = 1#8 → hs'.last_alert = 10#32 →
      (Eq (hs'.At hsPtr) ⋆ Eq ((mt :: b0 :: b1 :: b2 :: rest).At hsBytesPtr) ⋆
        cell64 outLenPtr outLen1 ⋆ R) m' → Q (-10#32, ()) m') :
    Func.wpRoInd ro Γ Ψ cw_run_hs_msgs_body
      (hsPtr, hsBytesPtr, hsLen, outPtr, outLenPtr, ()) m Q X := by
  let ml : Nat := (Spec.decodeU24BE [b0, b1, b2]).getD 0
  have hmlLt : ml < 2 ^ 24 := by
    dsimp only [ml, Spec.decodeU24BE, Option.getD]
    have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; omega
  have hLenArg : 4#64 + BitVec.setWidth 64 (BitVec.ofNat 32 ml) = BitVec.ofNat 64 (4 + ml) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv_zext_toNat (by decide : 32 ≤ 64), BitVec.toNat_ofNat,
      BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hposLt : 0#64 < hsLen := by rw [BitVec.lt_def]; simp; omega
  have h4le : ¬ (hsLen < 4#64) := by rw [BitVec.lt_def]; simp; omega
  have h4mlLt : BitVec.ofNat 64 (4 + ml) < hsLen := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hTrailing
  have h4mlLe : ¬ (hsLen < BitVec.ofNat 64 (4 + ml)) := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  unfold Func.wpRoInd cw_run_hs_msgs_body
  refine wpRoInd_join_group (fun () m0 => m0 = m) ?_ ?_
  · intro ⟨⟩ m0 hm0; subst m0
    sym =>
      fsteps_nogrp; ftactic =>
        refine wpRoInd_loop_inv (fun xs ml_ => xs = (0#64, 0#64, ()) ∧ ml_ = m) (fun _ _ => 0)
          (fun J hJ => ?_) (fun J xs ml_ hInv _ => ?_)
      · fsteps; tactic => exact ⟨rfl, rfl⟩
      · ftactic =>
          rename_i hxsEq hmEq; rcases xs with ⟨pos, finLen, ⟨⟩⟩
          injection hxsEq with hpos0 hfinEq; injection hfinEq with hfin0 _
          subst hpos0 hfin0; subst ml_
          sym =>
            fsteps; ftactic =>
              have hbsSplit : (Eq ((b0 :: b1 :: b2 :: rest).At (hsBytesPtr + 1#64)) ⋆
                  (cell (t := i8) hsBytesPtr mt.toBitVec ⋆
                    (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr oldOutLen ⋆ R))) m := by
                have hsp : Eq ((mt :: b0 :: b1 :: b2 :: rest).At hsBytesPtr) =
                    (cell (t := i8) hsBytesPtr mt.toBitVec ⋆
                      Eq ((b0 :: b1 :: b2 :: rest).At (hsBytesPtr + 1#64))) := by
                  rw [show mt :: b0 :: b1 :: b2 :: rest = [mt] ++ (b0 :: b1 :: b2 :: rest) from rfl,
                    Mem.At_append_sep _ _ hsBytesPtr (by simp [List.length_cons] at hLen ⊢; omega),
                    byte_At_eq_cell_i8]; rfl
                rw [hsp] at hm; fperm hm
              refine FC.Head.head_wpRoInd_call (vs := (hsBytesPtr + 1#64, ()))
                (by simp [vals, Arg.val, BitVec.add_zero])
                (hReadU24 _ m _ _ ⟨b0, b1, b2, rest, _, hbsSplit,
                  by simp [List.length_cons] at hLen ⊢; omega, ?_⟩)
              clear hbsSplit
              sym =>
                fsteps; ftactic =>
                  rename_i m0 hm0 _
                  have hDoCall := hDoHs m0 (by framecalc)
                  have hLenArg' : 4#64 + BitVec.setWidth 64
                      (BitVec.ofNat 32 ((Spec.decodeU24BE [b0, b1, b2]).getD 0)) =
                      BitVec.ofNat 64 (4 + (Spec.decodeU24BE [b0, b1, b2]).getD 0) := hLenArg
                  refine ⟨_, _, by simpa [vals, Arg.val, BitVec.add_zero, hLenArg'] using hDoCall,
                    ?_, fun _ _ _ _ h => False.elim h⟩
                  rintro ⟨rc, ⟨⟩⟩ m1 ⟨rfl, hs1, hfb, hmeth1, hdisj1, outLen1, hm1⟩
                  have hPosLt' : 0#64 + 4 + BitVec.setWidth 64
                      (BitVec.ofNat 32 ((Spec.decodeU24BE [b0, b1, b2]).getD 0)) < hsLen := by
                    simpa [BitVec.zero_add, hLenArg'] using h4mlLt
                  sym =>
                    fsteps <;> (fcall! hIsFb; (ftactic => rw [hfb] at *); fsteps)
                    all_goals
                      ftactic =>
                        first
                        | (have hst7 : hs.state = 7#32 := by assumption
                           have hRo1 : (Eq (pm.At hs1.method) ⋆ R_ro) ro.mem := hmeth1 ▸ hRo
                           sym =>
                             fsteps; ftactic =>
                               rename_i m1u _ _
                               have hSwCall := hSetWr hs1 outLen1 m1u hst7 (by framecalc)
                               refine ⟨_, _, by simpa [vals, Arg.val, bv64_signExtend_zero,
                                 BitVec.add_zero] using hSwCall, ?_, fun _ _ _ _ h => False.elim h⟩
                               rintro _ m2 ⟨hs2, hm2⟩
                               sym => fsteps <;> (fcall! hEmit; fsteps; tactic =>
                                 exact hQ _ outLen1 _ ‹_› ‹_› ‹_› (by framecalc)))
                        | (sym => fsteps <;> (fcall! hEmit; fsteps; tactic =>
                             exact hQ _ outLen1 _ ‹_› ‹_› ‹_› (by framecalc)))
  · intro J hJ
    rcases hDirect with hnull | hzero
    · sym => fsteps; tactic => rfl
    · sym => fsteps <;> tactic => rfl

/-- Pure `bssl_tls13_build_client_hello_rec` layout & extension bitmask helpers. -/
@[expose] public noncomputable def chRecEffSidLen (hs : SSL_HANDSHAKE) (sidLen : Nat) : Nat :=
  if hs.hrr_received = 0#8 then sidLen else hs.legacy_session_id_len.toNat

@[expose] public noncomputable def chRecGroup (hs : SSL_HANDSHAKE) : BitVec 16 :=
  if hs.selected_group = 0x0017#16 then 0x0017#16 else 0x001d#16

@[expose] public noncomputable def chRecMsgLen (hs : SSL_HANDSHAKE) (sidLen : Nat) : Nat :=
  let ksPub := if chRecGroup hs = 0x0017#16 then 65 else 32
  let sniExt := if hs.sni_len ≠ 0#8 then 9 + hs.sni_len.toNat else 0
  let alpnExt := if hs.alpn_len ≠ 0#8 then 6 + hs.alpn_len.toNat else 0
  let ckExt := if hs.hrr_received ≠ 0#8 ∧ hs.hrr_had_cookie ≠ 0#8 then
      6 + hs.hrr_cookie_len.toNat else 0
  4 + (47 + chRecEffSidLen hs sidLen + (35 + ksPub + sniExt + alpnExt + ckExt))

@[expose] public noncomputable def chRecExtMask (hs : SSL_HANDSHAKE) : BitVec 16 :=
  let m0 : BitVec 16 := 0x0056#16
  let m1 := if hs.sni_len ≠ 0#8 then m0 ||| 0x0001#16 else m0
  let m2 := if hs.alpn_len ≠ 0#8 then m1 ||| 0x0008#16 else m1
  if hs.hrr_received ≠ 0#8 ∧ hs.hrr_had_cookie ≠ 0#8 then m2 ||| 0x0020#16 else m2

private theorem wpRoInd_reg_u8 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {p : BitVec 64} {cap off : Nat} {a_v : Arg Val i8}
    {a_ptr : Arg Val i64} {R : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont rs}
    (hm : (region p cap ⋆ R) m) (hfit : off < cap) (hmax : cap ≤ 2 ^ 64)
    (haddr : Arg.val a_ptr = p + BitVec.ofNat 64 off)
    (hk : ∀ m', (region p cap ⋆ R) m' → wpRoInd ro Γ Ψ Q X k m') :
    wpRoInd ro Γ Ψ Q X (.store (t := i8) a_v a_ptr k) m := by
  have hs := reg_split_mid p cap off 1 R m (by omega) hmax hm
  obtain ⟨bs, hbsL, hm0⟩ := region_sep_elim hs
  obtain ⟨hst, hm1⟩ := store_byte_off (p + BitVec.ofNat 64 off) bs 1 0 (Arg.val a_v) _ m
    hbsL (by decide) (by decide) hm0
  rw [BitVec.add_zero] at hst hm1
  rw [← haddr] at hst
  refine ⟨hst, ?_⟩
  have hm1a : (Eq ((bs.set 0 (UInt8.ofNat (Arg.val a_v).toNat)).At (p + BitVec.ofNat 64 off)) ⋆
      (region (p + BitVec.ofNat 64 off + 1#64) (cap - (off + 1)) ⋆ (region p off ⋆ R)))
      (storeMem m i8 (Arg.val a_ptr) (Arg.val a_v)) := by rwa [haddr]
  have hm1' : (region (p + BitVec.ofNat 64 off) 1 ⋆
      (region (p + BitVec.ofNat 64 off + 1#64) (cap - (off + 1)) ⋆ (region p off ⋆ R)))
      (storeMem m i8 (Arg.val a_ptr) (Arg.val a_v)) :=
    sep_mono (fun _ hx => ⟨_, by simp [hbsL], hx.symm⟩) hm1a
  exact hk _ (reg_unsplit_mid p cap off 1 R _ (by omega) hmax hm1')

private theorem wpRoInd_reg_u16 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {p : BitVec 64} {cap off : Nat} {a_ptr : Arg Val i64}
    {a_v : Arg Val i16} {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [] → Expr Val Cont rs}
    (hW : Γ.Has "cw_write_u16_be" cwWriteU16BeSpec) (hm : (region p cap ⋆ R) m)
    (hfit : off + 2 ≤ cap) (hmax : cap ≤ 2 ^ 64) (haddr : Arg.val a_ptr = p + BitVec.ofNat 64 off)
    (hk : ∀ m', (region p cap ⋆ R) m' → wpRoInd ro Γ Ψ Q X (k ()) m') :
    wpRoInd ro Γ Ψ Q X
      (.call "cw_write_u16_be" (as := [i64, i16]) (bs := []) (a_ptr, a_v, ()) k) m := by
  have hs := reg_split_mid p cap off 2 R m hfit hmax hm
  refine FC.Head.head_wpRoInd_call (vs := (p + BitVec.ofNat 64 off, Arg.val a_v, ()))
    (by simp [vals, haddr]) (hW _ m _ _ ⟨_, hs, fun m' hm' =>
      hk m' (reg_unsplit_mid p cap off 2 R m' hfit hmax
        (sep_mono (fun _ h => ⟨_, rfl, h.symm⟩) hm'))⟩)

private theorem wpRoInd_reg_u24 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {p : BitVec 64} {cap off : Nat} {a_ptr a_v : Arg Val i64}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [] → Expr Val Cont rs}
    (hW : Γ.Has "cw_write_u24_be" cwWriteU24BeSpec) (hm : (region p cap ⋆ R) m)
    (hfit : off + 3 ≤ cap) (hmax : cap ≤ 2 ^ 64) (haddr : Arg.val a_ptr = p + BitVec.ofNat 64 off)
    (hk : ∀ m', (region p cap ⋆ R) m' → wpRoInd ro Γ Ψ Q X (k ()) m') :
    wpRoInd ro Γ Ψ Q X
      (.call "cw_write_u24_be" (as := [i64, i64]) (bs := []) (a_ptr, a_v, ()) k) m := by
  have hs := reg_split_mid p cap off 3 R m hfit hmax hm
  refine FC.Head.head_wpRoInd_call (vs := (p + BitVec.ofNat 64 off, Arg.val a_v, ()))
    (by simp [vals, haddr]) (hW _ m _ _ ⟨_, hs, fun m' hm' =>
      hk m' (reg_unsplit_mid p cap off 3 R m' hfit hmax
        (sep_mono (fun _ h => ⟨_, rfl, h.symm⟩) hm'))⟩)

private theorem wpRoInd_reg_copy_hs {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {p hsPtr : BitVec 64} {hs : SSL_HANDSHAKE}
    {cap off srcOff n : Nat} {a_dst a_src a_n : Arg Val i64} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont rs} (hM : Γ.Has "bssl_memcpy_u8" bsslMemcpyU8Spec)
    (hm : (region p cap ⋆ Eq (hs.At hsPtr) ⋆ R) m)
    (hfit : off + n ≤ cap) (hmax : cap ≤ 2 ^ 64) (hsFit : srcOff + n ≤ 2752)
    (hdst : Arg.val a_dst = p + BitVec.ofNat 64 off)
    (hsrc : Arg.val a_src = hsPtr + BitVec.ofNat 64 srcOff)
    (hn : Arg.val a_n = BitVec.ofNat 64 n)
    (hk : ∀ m', (region p cap ⋆ Eq (hs.At hsPtr) ⋆ R) m' → wpRoInd ro Γ Ψ Q X (k ()) m') :
    wpRoInd ro Γ Ψ Q X (.call "bssl_memcpy_u8" (as := [i64, i64, i64]) (bs := [])
      (a_dst, a_src, a_n, ()) k) m := by
  have hd := reg_split_mid p cap off n (Eq (hs.At hsPtr) ⋆ R) m hfit hmax (by fperm hm)
  have hf := sep_slice_focus hsPtr hs.toBytes 2752 srcOff n
    (region (p + BitVec.ofNat 64 off) n ⋆
      region (p + BitVec.ofNat 64 off + BitVec.ofNat 64 n) (cap - (off + n)) ⋆
      region p off ⋆ R) m (SSL_HANDSHAKE.toBytes_length hs) hsFit (by decide) (by fperm hd)
  let mid := (hs.toBytes.drop srcOff).take n
  have hml : mid.length = n :=
    List.length_take_of_le (by rw [List.length_drop, SSL_HANDSHAKE.toBytes_length]; omega)
  have hnt : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine FC.Head.head_wpRoInd_call
    (vs := (p + BitVec.ofNat 64 off, hsPtr + BitVec.ofNat 64 srcOff, BitVec.ofNat 64 n, ()))
    (by simp [vals, hdst, hsrc, hn])
    (hM _ m _ _ ⟨mid, _, hml.trans hnt.symm, by rw [hnt]; fperm hf, fun m' hm' => ?_⟩)
  have h1 : (Eq (mid.At (hsPtr + BitVec.ofNat 64 srcOff)) ⋆
      (Eq ((hs.toBytes.drop (srcOff + n)).At (hsPtr + BitVec.ofNat 64 srcOff + BitVec.ofNat 64 n)) ⋆
        (Eq ((hs.toBytes.take srcOff).At hsPtr) ⋆
          (region (p + BitVec.ofNat 64 off) n ⋆
            region (p + BitVec.ofNat 64 off + BitVec.ofNat 64 n) (cap - (off + n)) ⋆
            region p off ⋆ R)))) m' := by
    have hr : (region (p + BitVec.ofNat 64 off) n ⋆
        (Eq (mid.At (hsPtr + BitVec.ofNat 64 srcOff)) ⋆
        (Eq ((hs.toBytes.drop (srcOff + n)).At
          (hsPtr + BitVec.ofNat 64 srcOff + BitVec.ofNat 64 n)) ⋆
          (Eq ((hs.toBytes.take srcOff).At hsPtr) ⋆
            (region (p + BitVec.ofNat 64 off + BitVec.ofNat 64 n) (cap - (off + n)) ⋆
              region p off ⋆ R))))) m' :=
      sep_mono (fun _ h => ⟨mid, hml, h.symm⟩)
        (by fperm hm' : (Eq (mid.At (p + BitVec.ofNat 64 off)) ⋆
          (Eq (mid.At (hsPtr + BitVec.ofNat 64 srcOff)) ⋆
          (Eq ((hs.toBytes.drop (srcOff + n)).At
            (hsPtr + BitVec.ofNat 64 srcOff + BitVec.ofNat 64 n)) ⋆
            (Eq ((hs.toBytes.take srcOff).At hsPtr) ⋆
              (region (p + BitVec.ofNat 64 off + BitVec.ofNat 64 n) (cap - (off + n)) ⋆
                region p off ⋆ R))))) m')
    fperm hr
  have hu := slice_unfocus hsPtr hs.toBytes mid 2752 srcOff n _ m'
    (SSL_HANDSHAKE.toBytes_length hs) hml hsFit (by decide) h1
  have hsp : hs.toBytes.take srcOff ++ mid ++ hs.toBytes.drop (srcOff + n) = hs.toBytes := by
    dsimp only [mid]
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  rw [hsp] at hu
  have h2 := reg_unsplit_mid p cap off n (Eq (hs.At hsPtr) ⋆ R) m' hfit hmax (by fperm hu)
  exact hk m' (by fperm h2)

private theorem wpRoInd_reg_copy_bytes {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {p srcP : BitVec 64} {srcBs : List UInt8}
    {cap off n : Nat} {a_dst a_src a_n : Arg Val i64} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont rs} (hM : Γ.Has "bssl_memcpy_u8" bsslMemcpyU8Spec)
    (hfit : off + n ≤ cap) (hmax : cap ≤ 2 ^ 64) (hSL : srcBs.length = n) (hnLt : n < 2 ^ 64)
    (hdst : Arg.val a_dst = p + BitVec.ofNat 64 off) (hsrc : Arg.val a_src = srcP)
    (hn : Arg.val a_n = BitVec.ofNat 64 n) (hm : (region p cap ⋆ Eq (srcBs.At srcP) ⋆ R) m)
    (hk : ∀ m', (region p cap ⋆ Eq (srcBs.At srcP) ⋆ R) m' → wpRoInd ro Γ Ψ Q X (k ()) m') :
    wpRoInd ro Γ Ψ Q X (.call "bssl_memcpy_u8" (as := [i64, i64, i64]) (bs := [])
      (a_dst, a_src, a_n, ()) k) m := by
  have hd := reg_split_mid p cap off n (Eq (srcBs.At srcP) ⋆ R) m hfit hmax (by fperm hm)
  have hnt : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt]
  refine FC.Head.head_wpRoInd_call (vs := (p + BitVec.ofNat 64 off, srcP, BitVec.ofNat 64 n, ()))
    (by simp [vals, hdst, hsrc, hn])
    (hM _ m _ _ ⟨srcBs, _, hSL.trans hnt.symm, by rw [hnt]; fperm hd, fun m' hm' => ?_⟩)
  have hr : (region (p + BitVec.ofNat 64 off) n ⋆ (Eq (srcBs.At srcP) ⋆
      (region (p + BitVec.ofNat 64 off + BitVec.ofNat 64 n) (cap - (off + n)) ⋆
        (region p off ⋆ R)))) m' :=
    sep_mono (fun _ h => ⟨srcBs, hSL, h.symm⟩)
      (by fperm hm' : (Eq (srcBs.At (p + BitVec.ofNat 64 off)) ⋆ (Eq (srcBs.At srcP) ⋆
        (region (p + BitVec.ofNat 64 off + BitVec.ofNat 64 n) (cap - (off + n)) ⋆
          (region p off ⋆ R)))) m')
  have h2 := reg_unsplit_mid p cap off n (Eq (srcBs.At srcP) ⋆ R) m' hfit hmax (by fperm hr)
  exact hk m' (by fperm h2)

private theorem hsKeypairPreserved_field {hs hs' : SSL_HANDSHAKE} {off b w : Nat}
    {v1 v2 : BitVec w} (hpr : HsKeypairPreserved hs hs')
    (hr : off + b ≤ 2104 ∨ (2168 ≤ off ∧ off + b ≤ 2464) ∨ (2529 ≤ off ∧ off + b ≤ 2752))
    (hbw : w = 8 * b) (hs1 : (hs'.toBytes.drop off).take b = Int.toBytes b v1.toInt)
    (hs2 : (hs.toBytes.drop off).take b = Int.toBytes b v2.toInt) : v1 = v2 := by
  have heq := hpr off b hr; rw [hs1, hs2] at heq; exact bv_eq_of_toBytes_eq hbw heq

public theorem is_wpRoInd_group {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {sig : List (List Ty)}
    {bodies : Tup Cont sig → Blocks Val Cont rs sig} {entry : Tup Cont sig → Expr Val Cont rs}
    {m : Mem 64} (h : wpRoInd ro Γ Ψ Q X (.group (sig := sig) bodies entry) m) :
    wpRoInd ro Γ Ψ Q X (.group (sig := sig) bodies entry) m := h

private theorem is_wpRoInd_store {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {t : Ty} {v : Arg Val t} {p : Arg Val i64} {k : Expr Val Cont rs}
    {m : Mem 64} (h : wpRoInd ro Γ Ψ Q X (.store (t := t) v p k) m) :
    wpRoInd ro Γ Ψ Q X (.store (t := t) v p k) m := h

local macro "ro_step_grp" : grind =>
  `(grind| repeat ((ftactic => fail_if_success (with_reducible apply is_wpRoInd_group)); fstep))

local macro "ro_nogrp" : grind =>
  `(grind| repeat ((ftactic => fail_if_success (with_reducible apply is_wpRoInd_group));
                   (ftactic => fail_if_success (with_reducible apply is_wpRoInd_store)); fstep))

public theorem bv64_ofNat_add_eq {a b : Nat} (h : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    Nat.mod_eq_of_lt h]

public theorem bv64_sext_0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := rfl
private theorem bv64_sext_1 : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := rfl
public theorem bv64_sext_5 : BitVec.signExtend 64 (5 : BitVec 32) = 5#64 := rfl

private theorem bv64_add_eq {p a b : BitVec 64} (h : a.toNat = b.toNat) : p + a = p + b :=
  congrArg (p + ·) (BitVec.eq_of_toNat_eq h)

private theorem ch_let_add {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {w : Nat} {a b : Arg Val (.bits w)}
    {k : Tup Val [.bits w] → Expr Val Cont rs} {m : Mem 64}
    (hk : wpRoInd ro Γ Ψ Q X (k (Arg.val a + Arg.val b, ())) m) :
    wpRoInd ro Γ Ψ Q X (.let_
      { sig := [.bits w, .bits w], code := .add (.bits w), args := (a, b, ()) } k) m := hk

private theorem ch_let_trunc {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {w1 w2 : Nat} {a : Arg Val (.bits w1)}
    {k : Tup Val [.bits w2] → Expr Val Cont rs} {m : Mem 64}
    (hk : wpRoInd ro Γ Ψ Q X (k ((Arg.val a).setWidth w2, ())) m) :
    wpRoInd ro Γ Ψ Q X (.let_
      { sig := [.bits w1], code := .trunc w1 w2, args := (a, ()) } k) m := hk

private theorem ch_let_sext {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {w1 w2 : Nat} {a : Arg Val (.bits w1)}
    {k : Tup Val [.bits w2] → Expr Val Cont rs} {m : Mem 64}
    (hk : wpRoInd ro Γ Ψ Q X (k ((Arg.val a).signExtend w2, ())) m) :
    wpRoInd ro Γ Ψ Q X (.let_
      { sig := [.bits w1], code := .sext w1 w2, args := (a, ()) } k) m := hk

private theorem ch_let_zext {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {w1 w2 : Nat} {a : Arg Val (.bits w1)}
    {k : Tup Val [.bits w2] → Expr Val Cont rs} {m : Mem 64}
    (hk : wpRoInd ro Γ Ψ Q X (k ((Arg.val a).setWidth w2, ())) m) :
    wpRoInd ro Γ Ψ Q X (.let_
      { sig := [.bits w1], code := .zext w1 w2, args := (a, ()) } k) m := hk

private theorem ch_bv64_add5 {outPtr a b : BitVec 64} (h : a.toNat = b.toNat) :
    outPtr + (5#64 + a) = outPtr + (5#64 + b) := by rw [BitVec.eq_of_toNat_eq h]

private theorem ch_bv64_add5_ofNat {outPtr : BitVec 64} {a k : Nat} {c : BitVec 64}
    (hc : c = BitVec.ofNat 64 k) (h : a + k < 2 ^ 64) :
    outPtr + (5#64 + (BitVec.ofNat 64 a + c)) = outPtr + (5#64 + BitVec.ofNat 64 (a + k)) := by
  rw [hc, bv64_ofNat_add_eq h]

local macro "ch_lets" : tactic =>
  `(tactic| repeat
    first | apply ch_let_add | apply ch_let_trunc | apply ch_let_sext | apply ch_let_zext)

local macro "ch_step0 " h:ident "," off:term : tactic =>
  `(tactic| (ch_lets; rename_i hmOld
             refine $h (off := $off) hmOld (by omega) ?_ fun _ _ => ?_
             · simp only [Arg.val, bv64_sext_5, BitVec.add_assoc]; rfl
             clear hmOld))

local macro "ch_step " h:ident "," off:term : tactic =>
  `(tactic| (ch_lets; rename_i hmOld
             refine $h (off := $off) hmOld (by omega) ?_ fun _ _ => ?_
             · simp only [Arg.val, bv64_sext_5, BitVec.add_assoc]
               refine ch_bv64_add5_ofNat rfl ?_; omega
             clear hmOld))

local macro "ch_u16 " h:ident "," off:term : grind =>
  `(grind| ((ftactic =>
    refine $h (off := $off) (by assumption) (by omega) ?_ (fun _ _ => ?_)
    · simp only [Arg.val, bv64_signExtend_zero, bv64_sext_0, bv64_sext_1, bv64_sext_5,
        BitVec.add_assoc, BitVec.add_zero]
      all_goals
        first
        | (apply ch_bv64_add5; simp [BitVec.toNat_add]; try omega)
        | (apply bv64_add_eq; simp [BitVec.toNat_add]; try omega)); ro_nogrp))

local macro "ch_u8 " h:ident "," off:term : grind =>
  `(grind| ((ftactic =>
    refine $h (off := $off) (by assumption) (by omega) ?_ (fun _ _ => ?_)
    · simp only [Arg.val, bv64_signExtend_zero, bv64_sext_0, bv64_sext_1, bv64_sext_5,
        BitVec.add_assoc, BitVec.add_zero]
      all_goals
        first
        | (apply ch_bv64_add5; simp [BitVec.toNat_add]; try omega)
        | (apply bv64_add_eq; simp [BitVec.toNat_add]; try omega)); ro_nogrp))

private theorem bv_zext8_eq_ofNat (x : BitVec 8) :
    BitVec.setWidth 64 x = BitVec.ofNat 64 x.toNat := by
  apply BitVec.eq_of_toNat_eq; simp [bv_zext_toNat (by decide : 8 ≤ 64)]

private theorem bv_zext16_eq_ofNat (x : BitVec 16) :
    BitVec.setWidth 64 x = BitVec.ofNat 64 x.toNat := by
  apply BitVec.eq_of_toNat_eq; simp [bv_zext_toNat (by decide : 16 ≤ 64)]

local macro "ch_cpy_hs " h:ident "," off:term "," soff:term "," n:term : grind =>
  `(grind| ((ftactic =>
    refine $h (off := $off) (srcOff := $soff) (n := $n)
      (by assumption) (by omega) (by omega) ?_ ?_ ?_ (fun _ _ => ?_)
    · simp (config := { zetaDelta := true }) only
        [Arg.val, bv64_signExtend_zero, bv64_sext_0, bv64_sext_1, bv64_sext_5,
          BitVec.add_assoc, BitVec.add_zero]
      all_goals (apply bv64_add_eq; simp [BitVec.toNat_add]; try omega)
    · simp only [Arg.val, bv64_signExtend_zero, bv64_sext_0, BitVec.add_zero]; try rfl
    · simp only [Arg.val, bv_zext8_eq_ofNat, bv_zext16_eq_ofNat]; try rfl); ro_nogrp))

private def HsChMeta (hs hs' : SSL_HANDSHAKE) : Prop :=
  hs'.selected_group = hs.selected_group ∧ hs'.hrr_received = hs.hrr_received ∧
  hs'.hrr_had_cookie = hs.hrr_had_cookie ∧ hs'.hrr_cookie_len = hs.hrr_cookie_len ∧
  hs'.sni_len = hs.sni_len ∧ hs'.alpn_len = hs.alpn_len

private theorem HsChMeta.trans {a b c : SSL_HANDSHAKE} (h1 : HsChMeta a b) (h2 : HsChMeta b c) :
    HsChMeta a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
   h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
   h2.2.2.2.2.2.trans h1.2.2.2.2.2⟩

private theorem hsKeypairPreserved_chMeta {hs hs' : SSL_HANDSHAKE}
    (hpr : HsKeypairPreserved hs hs') : HsChMeta hs hs' :=
  ⟨hsKeypairPreserved_field hpr (Or.inr (Or.inl ⟨by decide, by decide⟩)) rfl
      (SSL_HANDSHAKE.slice_selected_group _) (SSL_HANDSHAKE.slice_selected_group _),
   hsKeypairPreserved_field hpr (Or.inl (by decide)) rfl
      (SSL_HANDSHAKE.slice_hrr_received _) (SSL_HANDSHAKE.slice_hrr_received _),
   hsKeypairPreserved_field hpr (Or.inr (Or.inl ⟨by decide, by decide⟩)) rfl
      (SSL_HANDSHAKE.slice_hrr_had_cookie _) (SSL_HANDSHAKE.slice_hrr_had_cookie _),
   hsKeypairPreserved_field hpr (Or.inr (Or.inl ⟨by decide, by decide⟩)) rfl
      (SSL_HANDSHAKE.slice_hrr_cookie_len _) (SSL_HANDSHAKE.slice_hrr_cookie_len _),
   hsKeypairPreserved_field hpr (Or.inr (Or.inl ⟨by decide, by decide⟩)) rfl
      (SSL_HANDSHAKE.slice_sni_len _) (SSL_HANDSHAKE.slice_sni_len _),
   hsKeypairPreserved_field hpr (Or.inr (Or.inl ⟨by decide, by decide⟩)) rfl
      (SSL_HANDSHAKE.slice_alpn_len _) (SSL_HANDSHAKE.slice_alpn_len _)⟩

private theorem hsSliceUpdate_sid_chMeta {hs : SSL_HANDSHAKE} {n : Nat} {bs : List UInt8}
    (hL : bs.length = n) (hn : n ≤ 32) : HsChMeta hs (hsSliceUpdate hs 2280 n bs) :=
  have hfit : 2280 + n ≤ 2752 := by omega
  ⟨hs_slice_field_eq hL hfit (Or.inr (by omega)) rfl
      (SSL_HANDSHAKE.slice_selected_group _) (SSL_HANDSHAKE.slice_selected_group _),
   hs_slice_field_eq hL hfit (Or.inl (by decide)) rfl
      (SSL_HANDSHAKE.slice_hrr_received _) (SSL_HANDSHAKE.slice_hrr_received _),
   hs_slice_field_eq hL hfit (Or.inr (by omega)) rfl
      (SSL_HANDSHAKE.slice_hrr_had_cookie _) (SSL_HANDSHAKE.slice_hrr_had_cookie _),
   hs_slice_field_eq hL hfit (Or.inr (by omega)) rfl
      (SSL_HANDSHAKE.slice_hrr_cookie_len _) (SSL_HANDSHAKE.slice_hrr_cookie_len _),
   hs_slice_field_eq hL hfit (Or.inr (by omega)) rfl
      (SSL_HANDSHAKE.slice_sni_len _) (SSL_HANDSHAKE.slice_sni_len _),
   hs_slice_field_eq hL hfit (Or.inr (by omega)) rfl
      (SSL_HANDSHAKE.slice_alpn_len _) (SSL_HANDSHAKE.slice_alpn_len _)⟩

private theorem bv64_add_zext_eq {w : Nat} (k : Nat) (x : BitVec w) (hw : w ≤ 64)
    (hlt : k + x.toNat < 2 ^ 64) :
    BitVec.ofNat 64 k + x.setWidth 64 = BitVec.ofNat 64 (k + x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, bv_zext_toNat hw, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt hlt]

private theorem bv_u8_pos_zext32 {x : BitVec 8} (h : x ≠ 0#8) : 0#32 < x.setWidth 32 := by
  rw [BitVec.lt_def, bv_zext_toNat (by decide : 8 ≤ 32)]
  have : x.toNat ≠ 0 := fun hz => h (BitVec.eq_of_toNat_eq hz); simp; omega


private theorem ch_out_split_3_2 (outPtr : BitVec 64) (cap : Nat) (h5 : 5 ≤ cap)
    (hmax : cap ≤ 2 ^ 64) :
    region outPtr cap =
      (region outPtr 3 ⋆ region (outPtr + 3#64) 2 ⋆ region (outPtr + 5#64) (cap - 5)) := by
  have h1 : region outPtr cap = (region outPtr 5 ⋆ region (outPtr + 5#64) (cap - 5)) := by
    conv => lhs; rw [show cap = 5 + (cap - 5) by omega]
    exact region_split (by omega)
  have h2 : region outPtr 5 = (region outPtr 3 ⋆ region (outPtr + 3#64) 2) :=
    region_split (by decide : 3 + 2 ≤ 2 ^ 64)
  rw [h1, h2, sep_assoc]

private theorem ch_hdr_merge (outPtr : BitVec 64) (msgLen : Nat) (bs3 : List UInt8)
    (R : Mem 64 → Prop) (mH : Mem 64) (hMsgLt : msgLen < 65536) (hbs3 : bs3 = [22, 3, 1])
    (hmH : (Eq (bs3.At outPtr) ⋆
      Eq ((Spec.encodeU16BE ((BitVec.ofNat 64 msgLen).setWidth 16).toNat).At
        (outPtr + 3#64)) ⋆ R) mH) :
    (Eq (([22, 3, 1] ++ Spec.encodeU16BE msgLen).At outPtr) ⋆ R) mH := by
  have hHdrBs : Eq (([22, 3, 1] ++ Spec.encodeU16BE msgLen).At outPtr) =
      (Eq (([22, 3, 1] : List UInt8).At outPtr) ⋆
        Eq ((Spec.encodeU16BE msgLen).At (outPtr + 3#64))) := by
    rw [Mem.At_append_sep _ _ outPtr (by simp [Spec.encodeU16BE])]; rfl
  have hMsg16 : ((BitVec.ofNat 64 msgLen).setWidth 16).toNat = msgLen := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : msgLen < 2 ^ 64), Nat.mod_eq_of_lt hMsgLt]
  rw [hHdrBs, ← hMsg16, ← hbs3]; fperm hmH

private theorem wpRoInd_tr_upd_reg {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {hsPtr mBase : BitVec 64} {hsM : SSL_HANDSHAKE}
    {mCap msgLen : Nat} {a_tr a_msg a_len : Arg Val i64} {R : Mem 64 → Prop} {mM : Mem 64}
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hTrUpd : Γ.Has "bssl_transcript_update" bsslTranscriptUpdateSpec)
    (hfit : msgLen ≤ mCap) (hmax : mCap < 2 ^ 64)
    (htr : Arg.val a_tr = hsPtr + 48#64) (hmsg : Arg.val a_msg = mBase)
    (hlen : Arg.val a_len = BitVec.ofNat 64 msgLen)
    (hmM : (region mBase mCap ⋆ Eq (hsM.At hsPtr) ⋆ R) mM)
    (hk : ∀ trOk (tr' : SSL_TRANSCRIPT) mT,
      (Eq ((hsM.set_transcript tr').At hsPtr) ⋆ region mBase mCap ⋆ R) mT →
      wpRoInd ro Γ Ψ Q X (k (trOk, ())) mT) :
    wpRoInd ro Γ Ψ Q X (.call "bssl_transcript_update" (as := [i64, i64, i64]) (bs := [i32])
      (a_tr, a_msg, a_len, ()) k) mM := by
  have h1 : region mBase mCap =
      (region mBase msgLen ⋆ region (mBase + BitVec.ofNat 64 msgLen) (mCap - msgLen)) := by
    conv => lhs; rw [show mCap = msgLen + (mCap - msgLen) by omega]
    exact region_split (by omega)
  have hmSp := hmM; rw [h1] at hmSp
  obtain ⟨msgBs, hMsgBsL, hmMsg⟩ := region_sep_elim (by fperm hmSp : (region mBase msgLen ⋆ _) mM)
  have hTrF := hs_sub_focus hsPtr hsM 48 248 hsM.transcript.toBytes
    (Eq (msgBs.At mBase) ⋆ region (mBase + BitVec.ofNat 64 msgLen) (mCap - msgLen) ⋆ R)
    mM (by decide) (SSL_HANDSHAKE.slice_transcript hsM) (by fperm hmMsg)
  refine FC.Head.head_wpRoInd_call (vs := (hsPtr + 48#64, mBase, BitVec.ofNat 64 msgLen, ()))
    (by simp [vals, htr, hmsg, hlen])
    (hTrUpd _ mM _ _ ⟨hsM.transcript, msgBs, _,
      by rw [hMsgBsL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)], by fperm hTrF,
      fun trOk tr' mT hmT => hk trOk tr' mT (by
        have hu := hs_sub_unfocus hsPtr hsM (hsM.set_transcript tr') 48 248 tr'.toBytes _ mT
          (by decide) (SSL_TRANSCRIPT.toBytes_length tr')
          (SSL_HANDSHAKE.set_transcript_toBytes hsM tr') (by fperm hmT)
        have hreg1 := sep_mono (P' := region mBase msgLen) (fun _ hx => ⟨msgBs, hMsgBsL, hx.symm⟩)
          (by fperm hu : (Eq (msgBs.At mBase) ⋆ _) mT)
        rw [h1]; fperm hreg1)⟩)

private theorem ch_merge_fail_region (outPtr : BitVec 64) (cap msgLen : Nat)
    (R : Mem 64 → Prop) (mT : Mem 64) (h5 : 5 ≤ cap) (hmax : cap ≤ 2 ^ 64)
    (hmT : (Eq (([22, 3, 1] ++ Spec.encodeU16BE msgLen).At outPtr) ⋆
      region (outPtr + 5#64) (cap - 5) ⋆ R) mT) :
    (region outPtr cap ⋆ R) mT := by
  have h5s : region outPtr cap = (region outPtr 5 ⋆ region (outPtr + 5#64) (cap - 5)) := by
    conv => lhs; rw [show cap = 5 + (cap - 5) by omega]
    exact region_split (by omega)
  rw [h5s]
  have h5m := sep_mono (P' := region outPtr 5) (fun _ hx => ⟨_, rfl, hx.symm⟩)
    (by fperm hmT : (Eq (([22, 3, 1] ++ Spec.encodeU16BE msgLen).At outPtr) ⋆ _) mT)
  fperm h5m

/-- `bssl_tls13_build_client_hello_rec` enforces null/sid_len/capacity/keygen guards,
frames TLSPlaintext + Handshake CH1/CH2 (X25519 + P-256, SNI/ALPN/cookie), computes
`hs->ch_exts_sent_mask`, updates `&hs->transcript`, and sets `hs->ch1_sent := 1`. -/
@[expose] public def bsslBuildChRecSpec : Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (hsPtr, sessIdPtr, sidLen, outPtr, outLenPtr, outCap, ()) m Q _ =>
    if hsPtr = 0#64 ∨ outPtr = 0#64 ∨ outLenPtr = 0#64 ∨ 32 < sidLen.toNat then Q (0#32, ()) m
    else ∃ (hs : SSL_HANDSHAKE) (sidBs : List UInt8) (oldOutLen : BitVec 64) (R : Mem 64 → Prop),
      hs.legacy_session_id_len.toNat ≤ 32 ∧ hs.sni_len.toNat ≤ 64 ∧ hs.alpn_len.toNat ≤ 32 ∧
      hs.hrr_cookie_len.toNat ≤ 126 ∧ sidBs.length = sidLen.toNat ∧ outCap.toNat < 2 ^ 64 ∧
      (hs.hrr_received = 0#8 → sidLen ≠ 0#64 → sessIdPtr ≠ 0#64) ∧ hsPtr + 2280#64 ≠ 0#64 ∧
      let sidMem := if hs.hrr_received ≠ 0#8 ∨ sessIdPtr = 0#64 then emp
        else Eq (sidBs.At sessIdPtr)
      (Eq (hs.At hsPtr) ⋆ sidMem ⋆ region outPtr outCap.toNat ⋆ cell64 outLenPtr oldOutLen ⋆ R) m ∧
      ∀ (hs' : SSL_HANDSHAKE) (outLen' : BitVec 64) m',
        ((hs'.selected_group = chRecGroup hs →
          (Eq (hs'.At hsPtr) ⋆ sidMem ⋆ region outPtr outCap.toNat ⋆
            cell64 outLenPtr outLen' ⋆ R) m' → Q (0#32, ()) m') ∧
         (5 + chRecMsgLen hs sidLen.toNat ≤ outCap.toNat →
          hs'.selected_group = chRecGroup hs → hs'.ch_exts_sent_mask = chRecExtMask hs →
          hs'.ch1_sent = 1#8 → outLen' = BitVec.ofNat 64 (5 + chRecMsgLen hs sidLen.toNat) →
          (Eq (hs'.At hsPtr) ⋆ sidMem ⋆
            Eq (([22, 3, 1] ++ Spec.encodeU16BE (chRecMsgLen hs sidLen.toNat)).At outPtr) ⋆
            region (outPtr + 5#64) (outCap.toNat - 5) ⋆ cell64 outLenPtr outLen' ⋆ R) m' →
          Q (1#32, ()) m'))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 780000 in
public theorem bssl_tls13_build_client_hello_rec_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" bsslMemcpyU8Spec)
    (hWriteU16 : Γ.Has "cw_write_u16_be" cwWriteU16BeSpec)
    (hWriteU24 : Γ.Has "cw_write_u24_be" cwWriteU24BeSpec)
    (hGenKp : Γ.Has "cw_gen_keypair" cwGenKeypairSpec)
    (hTrUpd : Γ.Has "bssl_transcript_update" bsslTranscriptUpdateSpec) :
    ∀ a m Q X, bsslBuildChRecSpec a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_build_client_hello_rec_body a m Q X := by
  rintro ⟨hsPtr, sessIdPtr, sidLen, outPtr, outLenPtr, outCap, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd bssl_tls13_build_client_hello_rec_body
  by_cases hguard : hsPtr = 0#64 ∨ outPtr = 0#64 ∨ outLenPtr = 0#64 ∨ 32 < sidLen.toNat
  · rw [bsslBuildChRecSpec, ite_eq_left hguard] at hspec
    rcases hguard with rfl | rfl | rfl | hgt
    · sym => fsteps
    · sym => fsteps
    · sym => fsteps
    · have : 32#64 < sidLen := by rw [BitVec.lt_def]; simp; omega
      sym => fsteps
  · rw [bsslBuildChRecSpec, ite_eq_right hguard] at hspec
    rcases hspec with ⟨hs, sidBs, oldOutLen, R, hSidHs, hSniL, hAlpnL, hCkL, hSidBsL, hCapMax,
      hSidNN, hPtrNN, hm, hQ⟩
    simp only [not_or, not_lt] at hguard; rcases hguard with ⟨hnnHs, hnnOut, hnnOutLen, hSidLe⟩
    have hNotGt32 : ¬ (32#64 < sidLen) := by rw [BitVec.lt_def]; simp; omega
    let sidMem : Mem 64 → Prop :=
      if hs.hrr_received ≠ 0#8 ∨ sessIdPtr = 0#64 then emp else Eq (sidBs.At sessIdPtr)
    let effSid := chRecEffSidLen hs sidLen.toNat
    have hEffLe : effSid ≤ 32 := by dsimp only [effSid, chRecEffSidLen]; split <;> omega
    let grp := chRecGroup hs
    let ksPub := if grp = 0x0017#16 then 65 else 32
    let sniExt := if hs.sni_len ≠ 0#8 then 9 + hs.sni_len.toNat else 0
    let alpnExt := if hs.alpn_len ≠ 0#8 then 6 + hs.alpn_len.toNat else 0
    let ckExt := if hs.hrr_received ≠ 0#8 ∧ hs.hrr_had_cookie ≠ 0#8 then
      6 + hs.hrr_cookie_len.toNat else 0
    let msgLen := chRecMsgLen hs sidLen.toNat
    have hMsgEq : msgLen = 39 + effSid + 47 + ksPub + sniExt + alpnExt + ckExt := by
      dsimp only [msgLen, chRecMsgLen, effSid, grp, ksPub, sniExt, alpnExt, ckExt]; omega
    have hKsLe : ksPub ≤ 65 := by dsimp only [ksPub]; split <;> omega
    have hSniExtLe : sniExt ≤ 73 := by dsimp only [sniExt]; split <;> omega
    have hAlpnExtLe : alpnExt ≤ 38 := by dsimp only [alpnExt]; split <;> omega
    have hCkExtLe : ckExt ≤ 132 := by dsimp only [ckExt]; split <;> omega
    have hMsgLt : msgLen < 65536 := by omega
    sym => ro_nogrp; ftactic =>
    refine wpRoInd_join (ts := [i64, i64])
      (fun (vSessPtr, vSidLen, ()) m1 =>
        vSidLen = BitVec.ofNat 64 effSid ∧
        (vSessPtr = sessIdPtr ∧ hs.hrr_received = 0#8 ∨
         vSessPtr = hsPtr + 2280#64 ∧ hs.hrr_received ≠ 0#8) ∧
        ∃ hs1 : SSL_HANDSHAKE, HsChMeta hs hs1 ∧
          (Eq (hs1.At hsPtr) ⋆ sidMem ⋆ region outPtr outCap.toNat ⋆
            cell64 outLenPtr oldOutLen ⋆ R) m1) ?_ ?_
    · intro J hJ
      by_cases hHrr0 : hs.hrr_received = 0#8
      · by_cases hCopySid : 0 < sidLen.toNat ∧ sessIdPtr ≠ 0#64
        · rcases hCopySid with ⟨hSidPos, hSidNN'⟩
          have hSidNZ : 0#64 < sidLen := by rw [BitVec.lt_def]; simp; exact hSidPos
          simp only [sidMem, hHrr0, hSidNN', ne_eq, not_true_eq_false, or_self, ↓reduceIte]
            at hm hJ ⊢
          have hfitSid : 2280 + sidLen.toNat ≤ 2752 := by omega
          sym =>
            fsteps; ftactic =>
              rename_i mS hmS _
              let hs1_0 := hs.set_legacy_session_id_len (sidLen.setWidth 8)
              have hmF := hs_slice_focus_region hsPtr hs1_0 2280 sidLen.toNat
                (Eq (sidBs.At sessIdPtr) ⋆ region outPtr outCap.toNat ⋆
                  cell64 outLenPtr oldOutLen ⋆ R) mS hfitSid (by framecalc)
              refine FC.Head.head_wpRoInd_call (vs := (hsPtr + 2280#64, sessIdPtr, sidLen, ()))
                (by simp [vals, Arg.val, bv64_signExtend_zero, BitVec.add_zero])
                (hMemcpy _ mS _ _ ⟨sidBs, _, hSidBsL, by fperm hmF, fun m1 hm1 => ?_⟩)
              obtain ⟨hs1, hhs1⟩ : ∃ hs1,
                  hs1 = hsSliceUpdate hs1_0 2280 sidLen.toNat sidBs := ⟨_, rfl⟩
              have hm1' : (Eq (hs1.At hsPtr) ⋆ Eq (sidBs.At sessIdPtr) ⋆
                  region outPtr outCap.toNat ⋆ cell64 outLenPtr oldOutLen ⋆ R) m1 := by
                rw [hhs1]; have hu := hs_slice_unfocus hsPtr hs1_0 2280 sidLen.toNat sidBs
                  (Eq (sidBs.At sessIdPtr) ⋆ region outPtr outCap.toNat ⋆
                    cell64 outLenPtr oldOutLen ⋆ R) m1 hSidBsL hfitSid (by fperm hm1); fperm hu
              clear hm1 hmF
              sym => fsteps; tactic =>
                have hm0 : HsChMeta hs hs1_0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                have hm1s : HsChMeta hs1_0 hs1 := hhs1 ▸ hsSliceUpdate_sid_chMeta hSidBsL hSidLe
                exact ⟨by simp [effSid, chRecEffSidLen, hHrr0], Or.inl ⟨rfl, trivial⟩, hs1,
                  hm0.trans hm1s, hm1'⟩
        · by_cases hSid0 : sidLen = 0#64
          · subst hSid0; sym => fsteps; tactic =>
              exact ⟨by simp [effSid, chRecEffSidLen, hHrr0], Or.inl ⟨rfl, hHrr0⟩,
                hs.set_legacy_session_id_len 0#8, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
                by dsimp only [sidMem]; framecalc⟩
          · have hNull : sessIdPtr = 0#64 := Classical.byContradiction fun hnn =>
              hCopySid ⟨by
                have : sidLen.toNat ≠ 0 := fun h => hSid0 (BitVec.eq_of_toNat_eq h); omega, hnn⟩
            exact absurd hNull (hSidNN hHrr0 hSid0)
      · have := (bv8_zext32_ne_zero _).mpr hHrr0
        sym => fsteps; tactic =>
          exact ⟨by simp [effSid, chRecEffSidLen, hHrr0],
            Or.inr ⟨by simp [bv64_signExtend_zero, BitVec.add_zero], hHrr0⟩,
            hs, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hm⟩
    rintro ⟨vSessPtr, vSidLen, ⟨⟩⟩ m1 ⟨rfl, hSessC, hs1, hMeta1, hm1⟩
    let hs2 := hs1.set_selected_group grp
    sym => ro_nogrp; ftactic =>
    refine wpRoInd_join (ts := [i32]) (fun (vG, ()) m_ => vG = grp.setWidth 32 ∧ m1 = m_) ?_ ?_
    · intro _ _
      by_cases hg : hs.selected_group = 0x0017#16
      · have : hs1.selected_group = 0x0017#16 := hMeta1.1.trans hg
        sym => fsteps; tactic => exact ⟨by simp [grp, chRecGroup, hg], rfl⟩
      · have : hs1.selected_group ≠ 0x0017#16 := fun h => hg (hMeta1.1.symm.trans h)
        sym => fsteps; tactic => exact ⟨by simp [grp, chRecGroup, hg], rfl⟩
    rintro ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
    sym => fsteps; ftactic =>
    have hGTrunc : BitVec.setWidth 16 (BitVec.setWidth 32 grp) = grp := by
      apply BitVec.eq_of_toNat_eq; simp
    refine FC.Head.head_wpRoInd_call (vs := (hsPtr, grp, ()))
      (by simp [vals, Arg.val, hGTrunc])
      (hGenKp _ _ _ _ ⟨hs2, sidMem ⋆ region outPtr outCap.toNat ⋆
        cell64 outLenPtr oldOutLen ⋆ R,
        by dsimp only [hs2]; rw [hGTrunc] at *; framecalc, fun okKp hs3 m2 _ hpr3 hm2 => ?_⟩)
    have hM3 := hsKeypairPreserved_chMeta hpr3
    have hGrp3 : hs3.selected_group = grp := hM3.1
    have hHrr3 : hs3.hrr_received = hs.hrr_received := hM3.2.1.trans hMeta1.2.1
    have hCkF3 : hs3.hrr_had_cookie = hs.hrr_had_cookie := hM3.2.2.1.trans hMeta1.2.2.1
    have hCkL3 : hs3.hrr_cookie_len = hs.hrr_cookie_len := hM3.2.2.2.1.trans hMeta1.2.2.2.1
    have hSni3 : hs3.sni_len = hs.sni_len := hM3.2.2.2.2.1.trans hMeta1.2.2.2.2.1
    have hAlpn3 : hs3.alpn_len = hs.alpn_len := hM3.2.2.2.2.2.trans hMeta1.2.2.2.2.2
    by_cases hKp0 : okKp = 0#32
    · subst hKp0; sym => fsteps; tactic => exact (hQ hs3 oldOutLen m2).1 hGrp3 (by fperm hm2)
    sym => ro_nogrp; ftactic =>
    refine wpRoInd_join (ts := [i64])
      (fun (vKs, ()) m_ => vKs = BitVec.ofNat 64 ksPub ∧ m2 = m_) ?_ ?_
    · intro _ _
      by_cases hgr : grp = 0x0017#16 <;>
        (sym => fsteps; tactic => exact ⟨by simp [ksPub, hgr], rfl⟩)
    rintro ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
    sym => ro_nogrp; ftactic =>
    refine wpRoInd_join (ts := [i64])
      (fun (vSni, ()) m_ => vSni = BitVec.ofNat 64 sniExt ∧ m2 = m_) ?_ ?_
    · intro _ _
      by_cases hsn : hs.sni_len ≠ 0#8
      · have := bv_u8_pos_zext32 (hSni3.symm ▸ hsn)
        sym => fsteps; tactic =>
          exact ⟨by
            simp only [sniExt, hsn, hSni3]
            exact bv64_add_zext_eq 9 hs.sni_len (by decide) (by omega), rfl⟩
      · have hsn0 : hs.sni_len = 0#8 := Classical.not_not.mp hsn
        have : hs3.sni_len = 0#8 := hSni3.trans hsn0
        sym => fsteps; tactic => exact ⟨by simp [sniExt, hsn0], rfl⟩
    rintro ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
    sym => ro_nogrp; ftactic =>
    refine wpRoInd_join (ts := [i64])
      (fun (vAlpn, ()) m_ => vAlpn = BitVec.ofNat 64 alpnExt ∧ m2 = m_) ?_ ?_
    · intro _ _
      by_cases hal : hs.alpn_len ≠ 0#8
      · have := bv_u8_pos_zext32 (hAlpn3.symm ▸ hal)
        sym => fsteps; tactic =>
          exact ⟨by
            simp only [alpnExt, hal, hAlpn3]
            exact bv64_add_zext_eq 6 hs.alpn_len (by decide) (by omega), rfl⟩
      · have hal0 : hs.alpn_len = 0#8 := Classical.not_not.mp hal
        have : hs3.alpn_len = 0#8 := hAlpn3.trans hal0
        sym => fsteps; tactic => exact ⟨by simp [alpnExt, hal0], rfl⟩
    rintro ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
    sym => ro_nogrp; ftactic =>
    refine wpRoInd_join (ts := [i64])
      (fun (vCk, ()) m_ => vCk = BitVec.ofNat 64 ckExt ∧ m2 = m_) ?_ ?_
    · intro _ _
      by_cases hck : hs.hrr_received ≠ 0#8 ∧ hs.hrr_had_cookie ≠ 0#8
      · have := (bv8_zext32_ne_zero _).mpr (hHrr3.symm ▸ hck.1)
        have := (bv8_zext32_ne_zero _).mpr (hCkF3.symm ▸ hck.2)
        sym => fsteps; tactic =>
          exact ⟨by
            simp only [ckExt, hck, hCkL3]
            exact bv64_add_zext_eq 6 hs.hrr_cookie_len (by decide) (by omega), rfl⟩
      · sym => fsteps <;> tactic =>
          first
          | exact ⟨by simp [ckExt, hck], rfl⟩
          | (have h1 : hs3.hrr_received ≠ 0#8 := (bv8_zext32_ne_zero _).mp (by assumption)
             have h2 : hs3.hrr_had_cookie ≠ 0#8 := (bv8_zext32_ne_zero _).mp (by assumption)
             exact absurd ⟨hHrr3 ▸ h1, hCkF3 ▸ h2⟩ hck)
    rintro ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
    have hMsgCalc : (4 : BitVec 64) + (2 + 32 + 1 + BitVec.ofNat 64 effSid +
        2 + 6 + 2 + 2 + (7 + 10 + 8 + (10 + BitVec.ofNat 64 ksPub) + BitVec.ofNat 64 sniExt +
        BitVec.ofNat 64 alpnExt + BitVec.ofNat 64 ckExt)) = BitVec.ofNat 64 msgLen := by
      apply BitVec.eq_of_toNat_eq; rw [hMsgEq]
      simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : effSid < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : ksPub < 2 ^ 64), Nat.mod_eq_of_lt (by omega : sniExt < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : alpnExt < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : ckExt < 2 ^ 64)]; omega
    have h5MsgNat : (5#64 + BitVec.ofNat 64 msgLen).toNat = 5 + msgLen := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    by_cases hCapBad : outCap.toNat < 5 + msgLen
    · have hOvf : outCap < 5#64 + BitVec.ofNat 64 msgLen := by
        rw [BitVec.lt_def, h5MsgNat]; exact hCapBad
      sym => fsteps; tactic => exact (hQ hs3 oldOutLen m2).1 hGrp3 (by fperm hm2)
    have hCapOk : 5 + msgLen ≤ outCap.toNat := by omega
    have hNotOvf : ¬ (outCap < 5#64 + BitVec.ofNat 64 msgLen) := by
      rw [BitVec.lt_def, h5MsgNat]; omega
    have hOutSp : (region outPtr 3 ⋆ region (outPtr + 3#64) 2 ⋆
        region (outPtr + 5#64) (outCap.toNat - 5) ⋆
        Eq (hs3.At hsPtr) ⋆ sidMem ⋆ cell64 outLenPtr oldOutLen ⋆ R) m2 := by
      rw [ch_out_split_3_2 outPtr outCap.toNat (by omega) (by omega)] at hm2; fperm hm2
    obtain ⟨h3Raw, h3L, hm2_3⟩ := region_sep_elim (by fperm hOutSp : (region outPtr 3 ⋆ _) m2)
    clear hm2 hOutSp
    sym => fsteps; fcall! hWriteU16; ftactic =>
    rename_i mH; revert hm; intro hmH
    have hmHdr : (Eq (([22, 3, 1] ++ Spec.encodeU16BE msgLen).At outPtr) ⋆
        region (outPtr + 5#64) (outCap.toNat - 5) ⋆ Eq (hs3.At hsPtr) ⋆
        sidMem ⋆ cell64 outLenPtr oldOutLen ⋆ R) mH := by
      dsimp only [bytes] at hmH; rw [hMsgCalc] at hmH
      have hM : (Eq (([22, 3, 1] ++ Spec.encodeU16BE msgLen).At outPtr) ⋆
          (region (outPtr + 5#64) (outCap.toNat - 5) ⋆
            (Eq (hs3.At hsPtr) ⋆ (sidMem ⋆ (cell64 outLenPtr oldOutLen ⋆ R))))) mH := by
        refine ch_hdr_merge outPtr msgLen _ _ mH hMsgLt ?_ (by framecalc)
        fold_pk; have h3 := write_3_eq h3Raw 0 22#8 3#8 1#8 (by omega)
        simpa [List.drop_eq_nil_of_le (by omega : h3Raw.length ≤ 3)] using h3
      fperm hM
    clear hmH hm2_3
    let hdrPred := Eq (([22, 3, 1] ++ Spec.encodeU16BE msgLen).At outPtr)
    let mBase := outPtr + 5#64; let mCap := outCap.toNat - 5
    let frame0 := hdrPred ⋆ Eq (hs3.At hsPtr) ⋆ sidMem ⋆ cell64 outLenPtr oldOutLen ⋆ R
    have hm0 : (region mBase mCap ⋆ frame0) mH := by fperm hmHdr
    have hU8 : ∀ {off a_v a_ptr m_} {k : Expr Val Cont [i32]}, (region mBase mCap ⋆ frame0) m_ →
        off < mCap → Arg.val a_ptr = outPtr + 5#64 + BitVec.ofNat 64 off →
        (∀ m', (region mBase mCap ⋆ frame0) m' → wpRoInd ro Γ Ψ Q X k m') →
        wpRoInd ro Γ Ψ Q X (.store (t := i8) a_v a_ptr k) m_ :=
      fun hm_ h1 h2 hk => wpRoInd_reg_u8 hm_ h1 (by omega) h2 hk
    have hU16 : ∀ {off a_ptr a_v m_} {k : Tup Val [] → Expr Val Cont [i32]},
        (region mBase mCap ⋆ frame0) m_ → off + 2 ≤ mCap →
        Arg.val a_ptr = outPtr + 5#64 + BitVec.ofNat 64 off →
        (∀ m', (region mBase mCap ⋆ frame0) m' → wpRoInd ro Γ Ψ Q X (k ()) m') →
        wpRoInd ro Γ Ψ Q X
          (.call "cw_write_u16_be" (as := [i64, i16]) (bs := []) (a_ptr, a_v, ()) k) m_ :=
      fun hm_ h1 h2 hk => wpRoInd_reg_u16 hWriteU16 hm_ h1 (by omega) h2 hk
    have hCpy : ∀ {off srcOff n a_dst a_src a_n m_} {k : Tup Val [] → Expr Val Cont [i32]},
        (region mBase mCap ⋆ frame0) m_ → off + n ≤ mCap → srcOff + n ≤ 2752 →
        Arg.val a_dst = mBase + BitVec.ofNat 64 off →
        Arg.val a_src = hsPtr + BitVec.ofNat 64 srcOff →
        Arg.val a_n = BitVec.ofNat 64 n →
        (∀ m', (region mBase mCap ⋆ frame0) m' → wpRoInd ro Γ Ψ Q X (k ()) m') →
        wpRoInd ro Γ Ψ Q X
          (.call "bssl_memcpy_u8" (as := [i64, i64, i64]) (bs := [])
            (a_dst, a_src, a_n, ()) k) m_ :=
      fun hm_ h1 h2 h3 h4 h5 hk => wpRoInd_reg_copy_hs (hs := hs3)
        (R := hdrPred ⋆ sidMem ⋆ cell64 outLenPtr oldOutLen ⋆ R) hMemcpy
        (by fperm hm_) h1 (by omega) h2 h3 h4 h5 (fun m' hm' => hk m' (by fperm hm'))
    sym =>
      ro_nogrp; ch_u8 hU8, 0
      ftactic =>
        refine wpRoInd_reg_u24 (off := 1) hWriteU24
          (by assumption) (by omega) (by omega) ?_ fun _ _ => ?_
        · simp [mBase, Arg.val]
      ro_nogrp; ch_u8 hU8, 4; ch_u8 hU8, 5; ch_cpy_hs hCpy, 6, 2040, 32; ch_u8 hU8, 38
      ftactic =>
    refine wpRoInd_join (ts := [i64]) (fun (vPos, ()) mS =>
      vPos = BitVec.ofNat 64 (39 + effSid) ∧ (region mBase mCap ⋆ frame0) mS) ?_ ?_
    · intro _ _
      by_cases hEff0 : effSid = 0
      · have : BitVec.ofNat 64 effSid = 0#64 := by rw [hEff0]
        sym => fsteps; tactic => exact ⟨by simp [hEff0], by assumption⟩
      · have hEffPos : 0#64 < BitVec.ofNat 64 effSid := by
          rw [BitVec.lt_def]; simp [Nat.mod_eq_of_lt (by omega : effSid < 2 ^ 64)]; omega
        have hPos39 : (4 : BitVec 64) + 2 + 32 + 1 + BitVec.ofNat 64 effSid =
            BitVec.ofNat 64 (39 + effSid) := by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : effSid < 2 ^ 64)]
        rcases hSessC with ⟨hSessEq, hHrr0⟩ | ⟨hSessEq, hHrrNz⟩
        · subst vSessPtr
          have hSidNN' : sessIdPtr ≠ 0#64 :=
            hSidNN hHrr0 (fun h => hEff0 (by simp [effSid, chRecEffSidLen, hHrr0, h]))
          have hEffEq : effSid = sidLen.toNat := by simp [effSid, chRecEffSidLen, hHrr0]
          sym =>
            ro_nogrp; ftactic =>
              refine wpRoInd_reg_copy_bytes (p := mBase) (cap := mCap) (off := 39) (n := effSid)
                (srcP := sessIdPtr) (srcBs := sidBs)
                (R := hdrPred ⋆ Eq (hs3.At hsPtr) ⋆ cell64 outLenPtr oldOutLen ⋆ R) hMemcpy
                ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ fun m1 hm1 => ?_
              · omega
              · omega
              · exact hSidBsL.trans hEffEq.symm
              · omega
              · simp only [mBase, Arg.val, bv64_sext_5, BitVec.add_assoc]; apply bv64_add_eq; rfl
              · rfl
              · rfl
              · dsimp only [frame0, sidMem] at *
                simp only [hHrr0, hSidNN', not_true_eq_false, or_self, ↓reduceIte] at *; framecalc
            fsteps; tactic =>
              refine ⟨hPos39, ?_⟩; dsimp only [frame0, sidMem]
              simp only [hHrr0, hSidNN', not_true_eq_false, or_self, ↓reduceIte]; fperm hm1
        · subst hSessEq
          sym => ro_nogrp; ch_cpy_hs hCpy, 39, 2280, effSid; fsteps; tactic =>
            exact ⟨hPos39, by assumption⟩
    rintro ⟨_, ⟨⟩⟩ mS ⟨rfl, hmS⟩
    clear hm0 hmHdr h3L hNotOvf h5MsgNat hNotGt32 hSidHs hSidBsL hSidNN hPtrNN hMeta1 hpr3 hM3
    let p0 := 39 + effSid
    have hp0Max : p0 + 47 ≤ mCap := by omega
    revert hmS; intro _
    ch_step0 hU16, p0; ch_step hU16, (p0 + 2); ch_step hU16, (p0 + 4)
    ch_step hU16, (p0 + 6); ch_step hU8, (p0 + 8); ch_step hU8, (p0 + 9)
    ch_step hU16, (p0 + 10); ch_step hU16, (p0 + 12); ch_step hU16, (p0 + 14)
    ch_step hU8, (p0 + 16); ch_step hU16, (p0 + 17); ch_step hU16, (p0 + 19)
    ch_step hU16, (p0 + 21); ch_step hU16, (p0 + 23); ch_step hU16, (p0 + 25)
    ch_step hU16, (p0 + 27); ch_step hU16, (p0 + 29); ch_step hU16, (p0 + 31)
    ch_step hU16, (p0 + 33); ch_step hU16, (p0 + 35); ch_step hU16, (p0 + 37)
    ch_step hU16, (p0 + 39); ch_step hU16, (p0 + 41); ch_step hU16, (p0 + 43)
    ch_step hU16, (p0 + 45); ch_lets
    refine wpRoInd_join (ts := []) (fun () mK => (region mBase mCap ⋆ frame0) mK) ?_ ?_
    · intro _ _
      by_cases hgr : grp = 0x0017#16
      · have hksEq : ksPub = 65 := ite_eq_left hgr
        sym => ro_nogrp; ch_cpy_hs hCpy, (p0 + 47), 2464, 65; fsteps; tactic => assumption
      · have hksEq : ksPub = 32 := ite_eq_right hgr
        sym => ro_nogrp; ch_cpy_hs hCpy, (p0 + 47), 2136, 32; fsteps; tactic => assumption
    intro ⟨⟩ mK hmK; let p1 := p0 + 47 + ksPub
    sym => ro_nogrp; ftactic =>
    refine wpRoInd_join (ts := [i64]) (fun (vP, ()) mN =>
      vP = BitVec.ofNat 64 (p1 + sniExt) ∧ (region mBase mCap ⋆ frame0) mN) ?_ ?_
    · intro _ _
      by_cases hsn : hs.sni_len ≠ 0#8
      · have hsnEq : sniExt = 9 + hs.sni_len.toNat := ite_eq_left hsn
        have hsn3N : hs3.sni_len.toNat = hs.sni_len.toNat := congrArg BitVec.toNat hSni3
        have hSnPos : 0#64 < BitVec.ofNat 64 sniExt := hsnEq ▸ bv64_ofNat_pos (by omega) (by omega)
        have hmKu := hmK; dsimp only [frame0] at hmKu
        sym => ro_nogrp; ch_u16 hU16, p1; ch_u16 hU16, (p1 + 2); ch_u16 hU16, (p1 + 4)
               ch_u8 hU8, (p1 + 6); ch_u16 hU16, (p1 + 7)
               ch_cpy_hs hCpy, (p1 + 9), 2600, hs3.sni_len.toNat
               fsteps; tactic =>
                 refine ⟨?_, by assumption⟩
                 apply BitVec.eq_of_toNat_eq; dsimp only [p1, p0]
                 simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : ksPub < 2 ^ 64),
                   Nat.mod_eq_of_lt (by omega : sniExt < 2 ^ 64)]; omega
      · have hsnEq : sniExt = 0 := ite_eq_right hsn
        have : BitVec.ofNat 64 sniExt = 0#64 := by rw [hsnEq]
        sym => fsteps; tactic =>
          refine ⟨?_, by assumption⟩
          apply BitVec.eq_of_toNat_eq; dsimp only [p1, p0]; rw [hsnEq]
          simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : ksPub < 2 ^ 64)]; omega
    rintro ⟨_, ⟨⟩⟩ mN ⟨rfl, hmN⟩; let p2 := p1 + sniExt
    sym => ro_nogrp; ftactic =>
    refine wpRoInd_join (ts := [i64]) (fun (vP, ()) mA =>
      vP = BitVec.ofNat 64 (p2 + alpnExt) ∧ (region mBase mCap ⋆ frame0) mA) ?_ ?_
    · intro _ _
      by_cases hal : hs.alpn_len ≠ 0#8
      · have halEq : alpnExt = 6 + hs.alpn_len.toNat := ite_eq_left hal
        have hal3N : hs3.alpn_len.toNat = hs.alpn_len.toNat := congrArg BitVec.toNat hAlpn3
        have hAlPos : 0#64 < BitVec.ofNat 64 alpnExt := halEq ▸ bv64_ofNat_pos (by omega) (by omega)
        have hmNu := hmN; dsimp only [frame0] at hmNu
        sym => ro_nogrp; ch_u16 hU16, p2; ch_u16 hU16, (p2 + 2); ch_u16 hU16, (p2 + 4)
               ch_cpy_hs hCpy, (p2 + 6), 2664, hs3.alpn_len.toNat
               fsteps; tactic => exact ⟨by rw [bv64_ofNat_add_eq (by omega)], by assumption⟩
      · have halEq : alpnExt = 0 := ite_eq_right hal
        have : BitVec.ofNat 64 alpnExt = 0#64 := by rw [halEq]
        sym => fsteps; tactic => exact ⟨by rw [halEq, Nat.add_zero], by assumption⟩
    rintro ⟨_, ⟨⟩⟩ mA ⟨rfl, hmA⟩; let p3 := p2 + alpnExt
    sym => ro_nogrp; ftactic =>
    refine wpRoInd_join (ts := []) (fun () mC => (region mBase mCap ⋆ frame0) mC) ?_ ?_
    · intro _ _
      by_cases hck : hs.hrr_received ≠ 0#8 ∧ hs.hrr_had_cookie ≠ 0#8
      · have hckEq : ckExt = 6 + hs.hrr_cookie_len.toNat := ite_eq_left hck
        have hck3N : hs3.hrr_cookie_len.toNat = hs.hrr_cookie_len.toNat :=
          congrArg BitVec.toNat hCkL3
        have hCkPos : 0#64 < BitVec.ofNat 64 ckExt := hckEq ▸ bv64_ofNat_pos (by omega) (by omega)
        have hmAu := hmA; dsimp only [frame0] at hmAu
        sym => ro_nogrp; ch_u16 hU16, p3; ch_u16 hU16, (p3 + 2); ch_u16 hU16, (p3 + 4)
               ch_cpy_hs hCpy, (p3 + 6), 2322, hs3.hrr_cookie_len.toNat
               fsteps; tactic => assumption
      · have : BitVec.ofNat 64 ckExt = 0#64 := by simp [ckExt, hck]
        sym => fsteps; tactic => assumption
    intro ⟨⟩ mC hmC
    sym => ro_nogrp; ftactic =>
    refine wpRoInd_join (ts := [i16]) (fun (mk1, ()) m_ =>
      mk1 = (if hs.sni_len ≠ 0#8 then 0x0057#16 else 0x0056#16) ∧ mC = m_) ?_ ?_
    · intro _ _
      by_cases hsn : hs.sni_len ≠ 0#8
      · have : 0#64 < BitVec.ofNat 64 sniExt := by
          dsimp only [sniExt]; rw [ite_eq_left hsn]; exact bv64_ofNat_pos (by omega) (by omega)
        sym => fsteps; tactic => exact ⟨by simp [hsn], rfl⟩
      · have : BitVec.ofNat 64 sniExt = 0#64 := by simp [sniExt, Classical.not_not.mp hsn]
        sym => fsteps; tactic => exact ⟨by simp [hsn], rfl⟩
    rintro ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
    sym => ro_nogrp; ftactic =>
    refine wpRoInd_join (ts := [i16]) (fun (mk2, ()) m_ =>
      mk2 = ((if hs.sni_len ≠ 0#8 then 0x0057#16 else 0x0056#16) |||
        (if hs.alpn_len ≠ 0#8 then 0x0008#16 else 0#16)) ∧ mC = m_) ?_ ?_
    · intro _ _
      by_cases hal : hs.alpn_len ≠ 0#8
      · have : 0#64 < BitVec.ofNat 64 alpnExt := by
          dsimp only [alpnExt]; rw [ite_eq_left hal]; exact bv64_ofNat_pos (by omega) (by omega)
        sym => fsteps; tactic =>
          refine ⟨?_, rfl⟩; by_cases hs0 : hs.sni_len ≠ 0#8 <;> simp [hal, hs0] <;> try decide
      · have : BitVec.ofNat 64 alpnExt = 0#64 := by simp [alpnExt, Classical.not_not.mp hal]
        sym => fsteps; tactic =>
          refine ⟨?_, rfl⟩; by_cases hs0 : hs.sni_len ≠ 0#8 <;> simp [hal, hs0] <;> try decide
    rintro ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
    sym => ro_nogrp; ftactic =>
    refine wpRoInd_join (ts := [i16]) (fun (mk3, ()) m_ => mk3 = chRecExtMask hs ∧ mC = m_) ?_ ?_
    · intro _ _
      by_cases hck : hs.hrr_received ≠ 0#8 ∧ hs.hrr_had_cookie ≠ 0#8
      · have : 0#64 < BitVec.ofNat 64 ckExt := by
          dsimp only [ckExt]; rw [ite_eq_left hck]; exact bv64_ofNat_pos (by omega) (by omega)
        sym => fsteps; tactic =>
          refine ⟨?_, rfl⟩; simp only [chRecExtMask]
          by_cases h1 : hs.sni_len ≠ 0#8 <;> by_cases h2 : hs.alpn_len ≠ 0#8 <;>
            simp [hck, h1, h2] <;> try decide
      · have : BitVec.ofNat 64 ckExt = 0#64 := by simp [ckExt, hck]
        sym => fsteps; tactic =>
          refine ⟨?_, rfl⟩; simp only [chRecExtMask]
          by_cases h1 : hs.sni_len ≠ 0#8 <;> by_cases h2 : hs.alpn_len ≠ 0#8 <;>
            simp [hck, h1, h2] <;> try decide
    rintro ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩
    dsimp only [frame0] at hmC
    sym => fsteps; ftactic =>
    rename_i mM hmM; let hsM := hs3.set_ch_exts_sent_mask (chRecExtMask hs)
    refine wpRoInd_tr_upd_reg (hsPtr := hsPtr) (mBase := mBase) (hsM := hsM) (mCap := mCap)
      (msgLen := msgLen) hTrUpd (by omega) (by omega) (by simp [Arg.val])
      (by simp [Arg.val, mBase]) (by simp only [Arg.val, hMsgCalc]) (by framecalc)
      fun trOk tr' mT hmT => ?_
    obtain ⟨hsT, hhsT⟩ : ∃ hsT, hsT = hsM.set_transcript tr' := ⟨_, rfl⟩
    have hmT' : (Eq (hsT.At hsPtr) ⋆ sidMem ⋆ hdrPred ⋆ region mBase mCap ⋆
        cell64 outLenPtr oldOutLen ⋆ R) mT := by rw [hhsT]; fperm hmT
    clear hmT hmM
    by_cases hTr0 : trOk = 0#32
    · subst hTr0; sym => fsteps; tactic =>
        have hTot := ch_merge_fail_region outPtr outCap.toNat msgLen _ mT (by omega) (by omega)
          (by dsimp only [hdrPred, mBase, mCap] at hmT'; fperm hmT')
        exact (hQ hsT oldOutLen mT).1 (by rw [hhsT]; exact hGrp3) (by fperm hTot)
    · sym => fsteps; tactic =>
        have h5msg : (5#64 + (4#64 + (35#64 + BitVec.ofNat 64 effSid + 2#64 + 6#64 + 2#64 + 2#64 +
            (25#64 + (10#64 + BitVec.ofNat 64 ksPub) + BitVec.ofNat 64 sniExt +
              BitVec.ofNat 64 alpnExt +
              BitVec.ofNat 64 ckExt)))) = BitVec.ofNat 64 (5 + msgLen) := by
          apply BitVec.eq_of_toNat_eq; rw [hMsgEq]
          simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : effSid < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : ksPub < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : sniExt < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : alpnExt < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : ckExt < 2 ^ 64)]; omega
        apply (hQ (hsT.set_ch1_sent 1#8) (BitVec.ofNat 64 (5 + msgLen)) _).2 hCapOk
          (by rw [hhsT]; exact hGrp3) (by rw [hhsT]; rfl) rfl rfl
        dsimp only [hdrPred, sidMem, mBase, mCap] at *; rw [h5msg] at *; framecalc

/-! ## 3. `#assert_std3` Kernel Axiom Audits -/

#assert_std3 wpRoInd_loop_inv
#assert_std3 wpRoInd_loop_inv_idx
#assert_std3 wpRoInd_join_group
#assert_std3 wpRoInd_join
#assert_std3 slice_unfocus
#assert_std3 slice_update_len
#assert_std3 slice_disjoint_preserved
#assert_std3 stackalloc_exit
#assert_std3 stackalloc_exit_cell64
#assert_std3 stackalloc_exit_u8
#assert_std3 bv64_ofNat_pos
#assert_std3 bytes2_eq_cells
#assert_std3 bv_u8_add1_eq
#assert_std3 uint8_zext32_ne_imm
#assert_std3 uint8_zext32_ne_of_ne
#assert_std3 wpRoInd_seal_write_aead
#assert_std3 wpRoInd_open_read_aead
#assert_std3 cw_read_u16_wp
#assert_std3 cw_read_u24_wp
#assert_std3 cw_write_u16_be_wp
#assert_std3 cw_write_u24_be_wp
#assert_std3 cw_fail_wp
#assert_std3 cw_is_flight_boundary_wp
#assert_std3 bssl_tls13_set_sni_wp
#assert_std3 bssl_tls13_set_alpn_wp
#assert_std3 bssl_tls13_process_alert_wp
#assert_std3 bssl_tls13_close_notify_wp
#assert_std3 cw_run_hs_msgs_flight_boundary_wp
#assert_std3 is_wpRoInd_group
#assert_std3 bv64_ofNat_add_eq
#assert_std3 bv64_sext_0
#assert_std3 bv64_sext_5
#assert_std3 bssl_tls13_build_client_hello_rec_wp

end

end LeanQbe.T.Examples.BoringSsl.Proofs.WireTransport
