/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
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
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# WP Soundness Proof for `bssl_tls13_rotate_traffic_key`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.Crypto LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

private theorem rot_ns_split {c : Tls13Cipher} {p_ns : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    (h : (region p_ns 48 ⋆ P) m) :
    (region p_ns c.hash.digestLen ⋆
      (region (p_ns + BitVec.ofNat 64 c.hash.digestLen) (48 - c.hash.digestLen) ⋆ P)) m := by
  have hle : c.hash.digestLen ≤ 48 := by cases c.hash <;> decide
  have h48 : (48 : Nat) = c.hash.digestLen + (48 - c.hash.digestLen) := by omega
  rw [h48, sep_region_split_eq (by omega)] at h; fperm h

private theorem rot_ns_merge {c : Tls13Cipher} {p_ns : BitVec 64} {bs : List UInt8}
    {P : Mem 64 → Prop} {m : Mem 64} (hbsL : bs.length = c.hash.digestLen)
    (h : (Eq (bs.At p_ns) ⋆
      (region (p_ns + BitVec.ofNat 64 c.hash.digestLen) (48 - c.hash.digestLen) ⋆ P)) m) :
    (region p_ns 48 ⋆ P) m := by
  have hle : c.hash.digestLen ≤ 48 := by cases c.hash <;> decide
  have h48 : (48 : Nat) = c.hash.digestLen + (48 - c.hash.digestLen) := by omega
  have h1 := bytes_At_to_region hbsL h
  have hsp0 := sep_region_split_eq (a := p_ns) (n1 := c.hash.digestLen)
    (n2 := 48 - c.hash.digestLen) (by omega)
  rw [← h48] at hsp0; rw [hsp0]; fperm h1

private theorem rot_after_expand_disj {ro : RoState} {hs hs0 : SSL_HANDSHAKE}
    {hsPtr p_ns : BitVec 64} {R : Mem 64 → Prop} {m m_rest m3 : Mem 64}
    (hdisj : m.inter ro.mem = ∅) (hm_hs : (Eq (hs.At hsPtr) ⋆ Eq m_rest) m) (hm_rest : R m_rest)
    (hns_ro : ∀ ma, region p_ns 48 ma → ma.inter ro.mem = ∅)
    (hm3 : (region p_ns 48 ⋆ (Eq (hs0.At hsPtr) ⋆ Eq m_rest)) m3) :
    m3.inter ro.mem = ∅ ∧ (Eq (hs0.At hsPtr) ⋆ (R ⋆ region p_ns 48)) m3 := by
  obtain ⟨m_ns, m_hs0, hu3, _, hns3, hhs3⟩ := sep_iff.mp hm3
  have hd_hs0 : m_hs0.inter ro.mem = ∅ := hs_replace_disj_ro hdisj hm_hs hhs3
  have hdisj3 : m3.inter ro.mem = ∅ := mem_inter_empty_iff.mpr fun k hk => by
    rw [← hu3] at hk
    rcases ExtHashMap.mem_union_iff.mp hk with h1 | h2
    · exact mem_inter_empty_iff.mp (hns_ro m_ns hns3) k h1
    · exact mem_inter_empty_iff.mp hd_hs0 k h2
  have hm3_cb : (Eq (hs0.At hsPtr) ⋆ (R ⋆ region p_ns 48)) m3 := by
    have h1 := sep_mono_r (fun _ heq => heq ▸ hm_rest)
      (by fperm hm3 : ((Eq (hs0.At hsPtr) ⋆ region p_ns 48) ⋆ Eq m_rest) m3)
    fperm h1
  exact ⟨hdisj3, hm3_cb⟩

private theorem bssl_rot_expand_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {c : Tls13Cipher} {hs : SSL_HANDSHAKE}
    {hsPtr p_ns p_lbl a_ns a_sec hlenBv : BitVec 64} {off : Nat} {arr : C0Arr (BitVec 8) 48}
    {m m_rest m_z : Mem 64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hExpand : Γ.Has "bssl_hs_expand_empty" (bsslHsExpandEmptySpec ro))
    (hcid : cipherIdToCipher? hs.cipher_id = some c)
    (hhl_to : hlenBv.toNat = c.hash.digestLen) (hhl_le : c.hash.digestLen ≤ 48)
    (hfit : off + 48 ≤ 2752) (hslice : (hs.toBytes.drop off).take 48 = c0ArrToByteList arr)
    (ha_ns : a_ns = p_ns) (ha_sec : a_sec = hsPtr + BitVec.ofNat 64 off)
    (hoff_nz : hsPtr + BitVec.ofNat 64 off ≠ 0#64) (hns_nz : p_ns ≠ 0#64) (hnz_lbl : p_lbl ≠ 0#64)
    (hdisj_z : m_z.inter ro.mem = ∅)
    (hm_hs : (Eq (hs.At hsPtr) ⋆ Eq m_rest) m) (hreg_ns : (region p_ns 48 ⋆ Eq m) m_z)
    (hro_lbl : (Eq (Spec.labelTrafficUpd.At p_lbl) ⋆ (fun _ => True)) ro.mem)
    (hns_ro : ∀ ma, region p_ns 48 ma → ma.inter ro.mem = ∅) {nextSec : List UInt8}
    (hnext_eq : nextSec = Spec.rotateTrafficSecret c.hash
      ((c0ArrToByteList arr).take c.hash.digestLen))
    (hk : ∀ m1, (Eq (hs.At hsPtr) ⋆ (Eq m_rest ⋆ Eq (nextSec.At p_ns) ⋆
      region (p_ns + BitVec.ofNat 64 c.hash.digestLen) (48 - c.hash.digestLen))) m1 →
      wpRoInd ro Γ Ψ Q X (k (1#32, ())) m1) :
    wpRoInd ro Γ Ψ Q X (.call (as := [i16, i64, i64, i64, i64, i64]) (bs := [i32])
      "bssl_hs_expand_empty" (Arg.var hs.cipher_id, Arg.var a_ns, Arg.var hlenBv, Arg.var a_sec,
        Arg.var p_lbl, Arg.imm 11#64, ()) k) m_z := by
  have hrOld := bytesReadable_sep_extend
    (hs_bytesReadable_prefix48 (ro := ro) (k := c.hash.digestLen) hfit hslice hm_hs)
    (by fperm hreg_ns) hns_ro
  have hhlNz : hlenBv ≠ 0#64 := fun h0 => by
    rw [h0] at hhl_to; cases hc : c.hash <;> simp [hc, Tls13Hash.digestLen] at hhl_to
  refine FC.Head.head_wpRoInd_call rfl (hExpand _ _ _ _ ?_)
  dsimp only [bsslHsExpandEmptySpec, vals, Arg.val]; rw [hcid]; dsimp only
  refine ⟨hdisj_z, ?_⟩
  rw [ite_eq_right (by
    intro hb; rcases hb with ⟨h1, _⟩ | h2 | h3 | ⟨_, h4⟩ | h5
    · exact hns_nz (by rwa [ha_ns] at h1)
    · rw [hhl_to] at h2; cases hc : c.hash <;> simp [hc, Tls13Hash.digestLen] at h2
    · simp at h3
    · exact hnz_lbl h4
    · exact hoff_nz (by rwa [ha_sec] at h5))]
  rw [ite_eq_right hhlNz]
  refine ⟨(c0ArrToByteList arr).take c.hash.digestLen, Spec.labelTrafficUpd, _,
    List.length_take_of_le (by rw [c0ArrToByteList_length]; exact hhl_le), by decide,
    by rw [ha_ns, hhl_to]; exact rot_ns_split hreg_ns, by rw [ha_sec]; exact hrOld,
    bytesReadable_of_ro hdisj_z hro_lbl, fun m1 hm1 => ?_⟩
  rw [ha_ns, hhl_to] at hm1
  change (Eq ((Spec.rotateTrafficSecret c.hash
    ((c0ArrToByteList arr).take c.hash.digestLen)).At p_ns) ⋆ _) m1 at hm1
  rw [← hnext_eq] at hm1
  have hm1_hs := sep_mono (fun _ heq => heq ▸ hm_hs) (by fperm hm1 : (Eq m ⋆
    (Eq (nextSec.At p_ns) ⋆ region (p_ns + BitVec.ofNat 64 c.hash.digestLen)
      (48 - c.hash.digestLen))) m1)
  exact hk m1 (by fperm hm1_hs)

private theorem bssl_rot_copy_wipe_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {c : Tls13Cipher} {hs hs0 : SSL_HANDSHAKE}
    {hsPtr p_ns p_ns' a_dst a_src hlenBv : BitVec 64} {off : Nat} {arr : C0Arr (BitVec 8) 48}
    {nextSec : List UInt8} {R : Mem 64 → Prop} {m m_rest m1 : Mem 64}
    {k : Tup Val [] → Expr Val Cont rs}
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hhl_to : hlenBv.toNat = c.hash.digestLen) (hhl_le : c.hash.digestLen ≤ 48)
    (hnextL : nextSec.length = c.hash.digestLen) (hfit : off + 48 ≤ 2752)
    (hslice : (hs.toBytes.drop off).take 48 = c0ArrToByteList arr)
    (hset : hs.toBytes.take off ++ c0ArrToByteList (c0ArrSetPrefix arr nextSec) ++
      hs.toBytes.drop (off + 48) = hs0.toBytes)
    (ha_dst : a_dst = hsPtr + BitVec.ofNat 64 off) (ha_src : a_src = p_ns) (hp : p_ns = p_ns')
    (hdisj : m.inter ro.mem = ∅) (hm_hs : (Eq (hs.At hsPtr) ⋆ Eq m_rest) m) (hm_rest : R m_rest)
    (hns_ro : ∀ ma, region p_ns 48 ma → ma.inter ro.mem = ∅)
    (hm1_hs : (Eq (hs.At hsPtr) ⋆ (Eq m_rest ⋆ Eq (nextSec.At p_ns) ⋆
      region (p_ns + BitVec.ofNat 64 c.hash.digestLen) (48 - c.hash.digestLen))) m1)
    (hk : ∀ m3, m3.inter ro.mem = ∅ →
      (Eq (hs0.At hsPtr) ⋆ (R ⋆ region p_ns 48)) m3 →
      wpRoInd ro Γ Ψ Q X (k ()) m3) :
    wpRoInd ro Γ Ψ Q X
      (.call (as := [i64, i64, i64]) (bs := []) "bssl_memcpy_u8"
        (Arg.var a_dst, Arg.var a_src, Arg.var hlenBv, ()) fun _ =>
        .let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0#32, ()) } fun s =>
        .let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p_ns', Arg.var s.fst, ()) } fun a =>
        .call (as := [i64, i64]) (bs := []) "bssl_memzero_u8"
          (Arg.var a.fst, Arg.imm 48#64, ()) k) m1 := by
  have hfoc := hs_focus_prefix48 (k := c.hash.digestLen) hhl_le hfit hslice hm1_hs
  refine FC.Head.head_wpRoInd_call rfl (hMemcpy _ _ _ _ ?_)
  dsimp only [bsslMemcpyU8Spec, vals, Arg.val]; right; right
  let R_cp : Mem 64 → Prop :=
    Eq (nextSec.At p_ns) ⋆
    Eq (((c0ArrToByteList arr).drop c.hash.digestLen).At
      (hsPtr + BitVec.ofNat 64 off + BitVec.ofNat 64 c.hash.digestLen)) ⋆
    hsFieldFrame hs hsPtr off 48
      (Eq m_rest ⋆ region (p_ns + BitVec.ofNat 64 c.hash.digestLen) (48 - c.hash.digestLen))
  refine ⟨nextSec, R_cp, by rw [hnextL, hhl_to],
    by rw [ha_dst, hhl_to]; dsimp only [R_cp]; fperm [hsFieldFrame] hfoc,
    Or.inl fun mr hmr => by rw [ha_src]; dsimp only [R_cp] at hmr; exact ⟨_, by fperm hmr⟩,
    fun m2 hm2 => ?_⟩
  rw [ha_dst] at hm2; dsimp only [R_cp] at hm2
  have hrep2 := hs_repack_prefix48 (hs' := hs0)
    (R := Eq m_rest ⋆ Eq (nextSec.At p_ns) ⋆
      region (p_ns + BitVec.ofNat 64 c.hash.digestLen) (48 - c.hash.digestLen))
    hnextL hhl_le hfit hset (by fperm [hsFieldFrame] hm2)
  refine FC.Head.head_wpRoInd_let ?_
  dsimp only [Op.wp, OpCode.wp, op1, vals, Arg.val, lift1, i32, i64]
  refine FC.Head.head_wpRoInd_let ?_; dsimp only [Op.wp, OpCode.wp, op2, vals, Arg.val, lift2, i64]
  refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
  dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
  refine ⟨_, by rw [bv64_signExtend_zero, BitVec.add_zero, ← hp]
                exact rot_ns_merge hnextL (by fperm hrep2), fun m3 hm3 => ?_⟩
  rw [bv64_signExtend_zero, BitVec.add_zero, ← hp] at hm3
  obtain ⟨hdisj3, hm3_cb⟩ := rot_after_expand_disj hdisj hm_hs hm_rest hns_ro
    (bytes_At_to_region (n := 48) List.length_replicate hm3)
  exact hk m3 hdisj3 hm3_cb

private theorem rot_fail_wipe_sec_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {hs1 hs2 : SSL_HANDSHAKE} {hsPtr p_ns a1 : BitVec 64} {off : Nat}
    {arr : C0Arr (BitVec 8) 48} {R : Mem 64 → Prop} {m4 : Mem 64}
    {k : Tup Val [] → Expr Val Cont rs}
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) (hfit : off + 48 ≤ 2752)
    (hslice : (hs1.toBytes.drop off).take 48 = c0ArrToByteList arr)
    (hset : hs1.toBytes.take off ++ c0ArrToByteList (c0ArrZero 48) ++
      hs1.toBytes.drop (off + 48) = hs2.toBytes)
    (ha1 : a1 = hsPtr + BitVec.ofNat 64 off)
    (hm4 : (Eq (hs1.At hsPtr) ⋆ (R ⋆ region p_ns 48)) m4)
    (hk : ∀ mf m5, (Eq mf ⋆ region p_ns 48) m5 → (Eq (hs2.At hsPtr) ⋆ R) mf →
      wpRoInd ro Γ Ψ Q X (k ()) m5) :
    wpRoInd ro Γ Ψ Q X
      (.call (as := [i64, i64]) (bs := []) "bssl_memzero_u8" (Arg.var a1, Arg.imm 48#64, ()) k)
      m4 := by
  have hfoc := hs_focus_field (off := off) (n := 48) hfit hslice hm4
  refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
  dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
  refine ⟨_, by rw [ha1]; exact bytes_At_to_region (n := 48) (c0ArrToByteList_length _) hfoc,
    fun m5 hm5 => ?_⟩
  rw [ha1, show (48#64 : BitVec 64).toNat = 48 from rfl,
    show List.replicate 48 (0 : UInt8) = c0ArrToByteList (c0ArrZero 48) from
      (c0ArrToBytes_c0ArrZero 48).symm] at hm5
  have hrep5 := hs_repack_field (hs' := hs2) (c0ArrToByteList_length _) hfit hset hm5
  obtain ⟨mf, hmf, hRes⟩ := pop_stack_1 (by fperm hrep5 : (region p_ns 48 ⋆ _) m5)
  exact hk mf m5 hmf (by fperm hRes)

private theorem rot_none_wipe_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {p_ns a1 : BitVec 64} {m m_z : Mem 64}
    {k : Tup Val [] → Expr Val Cont rs}
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) (ha1 : a1 = p_ns)
    (hreg_ns : (region p_ns 48 ⋆ Eq m) m_z)
    (hk : ∀ mf mw, (Eq mf ⋆ region p_ns 48) mw → mf = m → wpRoInd ro Γ Ψ Q X (k ()) mw) :
    wpRoInd ro Γ Ψ Q X
      (.call (as := [i64, i64]) (bs := []) "bssl_memzero_u8" (Arg.var a1, Arg.imm 48#64, ()) k)
      m_z := by
  refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
  dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
  refine ⟨Eq m, by rw [ha1]; exact hreg_ns, fun mw hmw => ?_⟩; rw [ha1] at hmw
  obtain ⟨mf, hmf, hRes⟩ := pop_stack_1 (bytes_At_to_region (n := 48) List.length_replicate hmw)
  exact hk mf mw hmf hRes.symm

private theorem rot_load_method_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {hs0 : SSL_HANDSHAKE} {meth : SSL_PROTOCOL_METHOD}
    {hsPtr mp fnPtr : BitVec 64} {off : Nat} {R_ro R_m : Mem 64 → Prop} {m3 : Mem 64}
    {k : Val i64 → Expr Val Cont rs}
    (hm_eq : hs0.method = mp) (hdisj3 : m3.inter ro.mem = ∅) (hfit : off + 8 ≤ 40)
    (hslice : (meth.toBytes.drop off).take 8 = Int.toBytes 8 fnPtr.toInt)
    (hm3 : (Eq (hs0.At hsPtr) ⋆ R_m) m3)
    (hmeth_ro : (Eq (meth.At mp) ⋆ R_ro) ro.mem) (hk : wpRoInd ro Γ Ψ Q X (k fnPtr) m3) :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var hsPtr, Arg.imm 32#64, ()) } fun p1 =>
       .load i64 (Arg.var p1.fst) fun mpv =>
       .let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var mpv, Arg.imm (BitVec.ofNat 64 off), ()) } fun p2 =>
       .load i64 (Arg.var p2.fst) k) m3 := by
  have hld_m : loadVal (roLoadMem ro.mem m3) i64 (hsPtr + 32#64) = some mp :=
    hm_eq ▸ loadVal_bits_mem_off ro hsPtr hs0.toBytes 2752 32 64 hs0.method _ m3
      (SSL_HANDSHAKE.toBytes_length hs0) (by decide) (by decide)
      (SSL_HANDSHAKE.slice_method hs0) hm3
  have hld_fn := roMethodField_load ro mp fnPtr meth.toBytes 40 off R_ro m3 hdisj3
    (SSL_PROTOCOL_METHOD.toBytes_length meth) hfit (by decide) hslice hmeth_ro
  rw [bv64_ofInt_eq_ofNat (by omega)] at hld_fn
  refine FC.Head.head_wpRoInd_let ?_; dsimp only [Op.wp, OpCode.wp, op2, vals, Arg.val, lift2, i64]
  refine FC.Head.head_wpRoInd_load rfl hld_m (FC.Head.head_wpRoInd_let ?_)
  dsimp only [Op.wp, OpCode.wp, op2, vals, Arg.val, lift2, i64]
  exact FC.Head.head_wpRoInd_load rfl hld_fn hk

private theorem focus_pop_mem {p : BitVec 64} {sz : Nat} {P : Mem 64 → Prop} {m : Mem 64}
    (h : ∀ m_c, m_c = m → ∃ mf, (Eq mf ⋆ region p sz) m_c ∧ P mf) :
    ∃ mf, (Eq mf ⋆ region p sz) m ∧ P mf := h m rfl

private theorem rot_set_state_call_args {ro : RoState} {c : Tls13Cipher} {hs hs0 : SSL_HANDSHAKE}
    {hsPtr p_ns : BitVec 64} {aeadOff dstOff : Nat} {isReadFlag : BitVec 32}
    {nextSec : List UInt8} {R : Mem 64 → Prop} {m3 : Mem 64}
    (hv : HsPtrValid hsPtr) (hcid : cipherIdToCipher? hs.cipher_id = some c)
    (hcid0 : hs0.cipher_id = hs.cipher_id) (_hkl0 : hs0.key_len = hs.key_len)
    (hhl_c : hs.hash_len = BitVec.ofNat 8 c.hash.digestLen)
    (_hdisj3 : m3.inter ro.mem = ∅) (hnextL : nextSec.length = c.hash.digestLen)
    (haeadOff : aeadOff = if isReadFlag ≠ 0#32 then 296 else 904)
    (hdstOff : dstOff = if isReadFlag ≠ 0#32 then 1896 else 1944)
    (hslice_dst : (hs0.toBytes.drop dstOff).take 48 =
      c0ArrToByteList (c0ArrSetPrefix (if isReadFlag ≠ 0#32 then hs.read_traffic_secret
        else hs.write_traffic_secret) nextSec))
    (hm3 : (Eq (hs0.At hsPtr) ⋆ (R ⋆ region p_ns 48)) m3) :
    hsPtr ≠ 0#64 ∧ hsPtr + BitVec.ofNat 64 dstOff ≠ 0#64 ∧
    (BitVec.setWidth 64 hs.hash_len).toNat = (if hs0.cipher_id = 0x1302#16 then 48 else 32) ∧
    BytesReadable ro m3 (hsPtr + BitVec.ofNat 64 dstOff) nextSec ∧
    recBuffersAlias (hsPtr + BitVec.ofNat 64 dstOff) (BitVec.setWidth 64 hs.hash_len)
      (hsPtr + BitVec.ofNat 64 aeadOff) 608#64 = false := by
  have hhl_le : c.hash.digestLen ≤ 48 := by cases c.hash <;> decide
  have hhl_to : (BitVec.setWidth 64 hs.hash_len).toNat = c.hash.digestLen := by
    rw [hhl_c, bv_zext_toNat (by decide), BitVec.toNat_ofNat]; cases c.hash <;> decide
  have hhl_bv : BitVec.setWidth 64 hs.hash_len = BitVec.ofNat 64 c.hash.digestLen := by
    apply BitVec.eq_of_toNat_eq; rw [hhl_to, BitVec.toNat_ofNat]; cases c.hash <;> decide
  have hlen_m : c.hash.digestLen = if hs0.cipher_id = 0x1302#16 then 48 else 32 := by
    rw [hcid0]; rcases cipherIdToCipher?_cases hcid with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
      simp [h1, Tls13Cipher.hash, Tls13Hash.digestLen]
  have hdst_fit : dstOff + 48 ≤ 2752 := by
    by_cases hf : isReadFlag ≠ 0#32 <;> simp [hdstOff, hf]
  have hhr : BytesReadable ro m3 (hsPtr + BitVec.ofNat 64 dstOff) nextSec := by
    have h1 := hs_bytesReadable_prefix48 (ro := ro) (k := c.hash.digestLen) hdst_fit hslice_dst hm3
    rwa [← hnextL, c0ArrToByteList_setPrefix_take _ _ (by omega)] at h1
  have hnoA : recBuffersAlias (hsPtr + BitVec.ofNat 64 dstOff) (BitVec.setWidth 64 hs.hash_len)
      (hsPtr + BitVec.ofNat 64 aeadOff) 608#64 = false := by
    rw [hhl_bv]; subst haeadOff; subst hdstOff
    by_cases hf : isReadFlag = 0#32 <;>
      simp only [hf, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte]
    · exact recBuffersAlias_hs_aead_ts_false hv (by decide : 904 + 608 ≤ 1944) (by omega)
    · exact recBuffersAlias_hs_aead_ts_false hv (by decide : 296 + 608 ≤ 1896) (by omega)
  exact ⟨hv.1, hsPtrValid_add_ne_null hv (by omega), hhl_to.trans hlen_m, hhr, hnoA⟩

private theorem rot_post_dispatch_read {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {c : Tls13Cipher} {hs : SSL_HANDSHAKE}
    {hsPtr p_ns p_ns' : BitVec 64} {meth : SSL_PROTOCOL_METHOD} {R_ro R : Mem 64 → Prop}
    {m3 : Mem 64} {J_ret : Cont [i32]}
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hSetRead : CodeHas Ψ meth.set_read_state (bsslTls13SetReadStateSpec ro))
    (hv : HsPtrValid hsPtr) (hcid : cipherIdToCipher? hs.cipher_id = some c)
    (hhl_c : hs.hash_len = BitVec.ofNat 8 c.hash.digestLen) (hp : p_ns = p_ns')
    (hdisj3 : m3.inter ro.mem = ∅) (hmeth_ro : (Eq (meth.At hs.method) ⋆ R_ro) ro.mem)
    (hm3_cb : (Eq ((hs.set_read_traffic_secret (c0ArrSetPrefix hs.read_traffic_secret
      (Spec.rotateTrafficSecret c.hash
        ((c0ArrToByteList hs.read_traffic_secret).take c.hash.digestLen)))).At hsPtr) ⋆
      (R ⋆ region p_ns 48)) m3)
    (hJ_ret : ∀ (r : BitVec 32) (m_out : Mem 64),
      (∃ m', (Eq m' ⋆ region p_ns' 48) m_out ∧ Q (r, ()) m') →
      wpRoInd ro Γ Ψ (fun r m_out => ∃ m', (Eq m' ⋆ region p_ns' 48) m_out ∧ Q r m')
        (fun f cs xs => X f cs xs ⋆ region p_ns' 48) (.jump J_ret (Arg.var r, ())) m_out)
    (hpost :
      let nextSec := Spec.rotateTrafficSecret c.hash
        ((c0ArrToByteList hs.read_traffic_secret).take c.hash.digestLen)
      if hs.key_len.toNat = c.keyLen then
        EvpAeadCipherRo ro c ∧
        ∀ (actx' : SSL_AEAD_CTX) (m' : Mem 64),
          SslAeadCtxInv ro actx' c (Tls13.deriveTrafficKeys c nextSec) 0 →
          actx'.ctx._pad0 = hs.read_aead.ctx._pad0 → actx'._pad0 = 0#32 →
          (Eq ((((hs.set_read_traffic_secret
            (c0ArrSetPrefix hs.read_traffic_secret nextSec)).set_read_aead
            actx').set_key_update_count (hs.key_update_count + 1#32)).At hsPtr) ⋆ R) m' →
          Q (1#32, ()) m'
      else if hs.key_len = 16#8 ∨ hs.key_len = 32#8 then
        EvpAeadCipherRo ro c ∧
        ∀ m', (Eq (((hs.set_read_aead
          (zeroSslAeadCtx hs.read_aead.ctx._pad0)).set_read_traffic_secret
          (c0ArrZero 48)).At hsPtr) ⋆ R) m' → Q (0#32, ()) m'
      else
        ∀ m', (Eq ((hs.set_read_traffic_secret (c0ArrZero 48)).At hsPtr) ⋆ R) m' →
          Q (0#32, ()) m') :
    wpRoInd ro Γ Ψ
      (fun r m_out => ∃ m', (Eq m' ⋆ region p_ns' 48) m_out ∧ Q r m')
      (fun f cs xs => X f cs xs ⋆ region p_ns' 48)
      (.let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var hsPtr, Arg.imm 32#64, ()) }
        fun p1 => .load i64 (Arg.var p1.fst) fun mp =>
       .let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var mp, Arg.imm 16#64, ()) }
        fun p2 => .load i64 (Arg.var p2.fst) fun fp =>
       .let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var hsPtr, Arg.imm 1896#64, ()) }
        fun p3 => .let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0#32, ()) }
        fun s0 => .let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var p3.fst, Arg.var s0.fst, ()) }
        fun p4 => .callInd (as := [i64, i64, i64]) (bs := [i32]) (Arg.var fp)
          (Arg.var hsPtr, Arg.var p4.fst, Arg.var (BitVec.setWidth 64 hs.hash_len), ()) fun ok =>
          .group (sig := [[]])
            (fun _ => Blocks.cons (fun _ => .jump J_ret (Arg.var ok.fst, ())) Blocks.nil)
            fun Js =>
            .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                    args := (Arg.var ok.fst, Arg.imm 0#32, ()) } fun eq0 =>
            .jnz (Arg.var eq0.fst)
              (.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var hsPtr, Arg.imm 1896#64, ()) } fun q1 =>
               .let_ { sig := [i32], code := OpCode.sext 32 64,
                       args := (Arg.imm 0#32, ()) } fun q2 =>
               .let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var q1.fst, Arg.var q2.fst, ()) } fun q3 =>
               .call "bssl_memzero_u8" (as := [i64, i64]) (bs := [])
                 (Arg.var q3.fst, Arg.imm 48#64, ()) fun _ => .jump Js.fst ())
              (.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var hsPtr, Arg.imm 24#64, ()) } fun k1 =>
               .load i32 (Arg.var k1.fst) fun ku =>
               .let_ { sig := [i32, i32], code := OpCode.add i32,
                       args := (Arg.var ku, Arg.imm 1#32, ()) } fun ku1 =>
               .let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var hsPtr, Arg.imm 24#64, ()) } fun k2 =>
               .store (t := i32) (Arg.var ku1.fst) (Arg.var k2.fst) (.jump Js.fst ()))) m3 := by
  let nextSec := Spec.rotateTrafficSecret c.hash
    ((c0ArrToByteList hs.read_traffic_secret).take c.hash.digestLen)
  let hs0 := hs.set_read_traffic_secret (c0ArrSetPrefix hs.read_traffic_secret nextSec)
  have hnextL : nextSec.length = c.hash.digestLen := by
    dsimp only [nextSec, Spec.rotateTrafficSecret]
    exact Tls13.hkdfExpandLabel_length _ _ _ _ _ (by cases c.hash <;> decide)
  have hhl_le : c.hash.digestLen ≤ 48 := by cases c.hash <;> decide
  obtain ⟨hhsNz, hrdNz, hlenEq, hrSec3, hnoAead⟩ := rot_set_state_call_args (hs0 := hs0)
    (isReadFlag := 1#32) hv hcid rfl rfl hhl_c hdisj3 hnextL rfl rfl
    (SSL_HANDSHAKE.slice_read_traffic_secret hs0) hm3_cb
  refine rot_load_method_wp (hs0 := hs0) rfl hdisj3 (by decide)
    (SSL_PROTOCOL_METHOD.slice_set_read_state meth) hm3_cb hmeth_ro ?_
  sym =>
    fsteps; ftactic =>
      refine FC.Head.head_wpRoInd_callInd rfl rfl (hSetRead _ _ _ _ ?_)
      dsimp only [bsslTls13SetReadStateSpec, bsslTls13SetTrafficKeySpec, vals, Arg.val]
      rw [bv64_signExtend_zero, BitVec.add_zero]
      rw [ite_eq_right (fun h => h.elim hhsNz hrdNz)]
      refine ⟨hs0, R ⋆ region p_ns 48, hv, hm3_cb, ?_⟩
      rw [ite_eq_right (fun h => h hlenEq)]
      rw [show hs0.key_len = hs.key_len from rfl]
      by_cases hkl1632 : hs.key_len ≠ 16#8 ∧ hs.key_len ≠ 32#8
      · rw [ite_eq_left hkl1632]
        have hnotEq : hs.key_len.toNat ≠ c.keyLen := by
          intro heq; rcases hkl1632 with ⟨h16, h32⟩
          cases c <;> simp [Tls13Cipher.keyLen] at heq
          · exact h16 (BitVec.eq_of_toNat_eq heq)
          · exact h32 (BitVec.eq_of_toNat_eq heq)
          · exact h32 (BitVec.eq_of_toNat_eq heq)
        have hnotOr : ¬ (hs.key_len = 16#8 ∨ hs.key_len = 32#8) :=
          fun h => h.elim hkl1632.1 hkl1632.2
        rw [ite_eq_right hnotEq, ite_eq_right hnotOr] at hpost
        sym => fsteps; ftactic =>
          refine rot_fail_wipe_sec_wp (hs2 := hs.set_read_traffic_secret (c0ArrZero 48))
            hMemzero (by decide) (SSL_HANDSHAKE.slice_read_traffic_secret hs0)
            (SSL_HANDSHAKE.set_read_traffic_secret_toBytes hs0 (c0ArrZero 48))
            (by rw [bv64_signExtend_zero, BitVec.add_zero]) hm3_cb fun mf _ hmf hRes => by
              sym => fsteps; tactic => exact hJ_ret _ _ ⟨mf, hp ▸ hmf, hpost mf hRes⟩
      · rw [ite_eq_right hkl1632]
        have hcid0 : cipherIdToCipher? hs0.cipher_id = some c := hcid
        rw [hcid0]; dsimp only
        have hor1632 : hs.key_len = 16#8 ∨ hs.key_len = 32#8 := by
          by_cases h16 : hs.key_len = 16#8
          · exact Or.inl h16
          · exact Or.inr (Classical.byContradiction fun h32 => hkl1632 ⟨h16, h32⟩)
        by_cases hklEq : hs.key_len.toNat = c.keyLen
        · rw [ite_eq_left hklEq] at hpost; rcases hpost with ⟨hEvp, hQok⟩
          refine ⟨hdisj3, hEvp, nextSec, hnextL, hrSec3, hnoAead, Or.inl rfl, ?_⟩
          rw [ite_eq_right (fun h => h hklEq)]
          intro actx' m4 hinv hpad hpad0 hm4
          have hidem : (hs0.set_read_aead actx').set_read_traffic_secret
              (c0ArrSetPrefix hs0.read_traffic_secret nextSec) = hs0.set_read_aead actx' := by
            dsimp only [hs0, SSL_HANDSHAKE.set_read_aead, SSL_HANDSHAKE.set_read_traffic_secret]
            rw [c0ArrSetPrefix_idempotent _ _ (by omega)]
          rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32), hidem] at hm4
          let hs1 := hs0.set_read_aead actx'
          sym =>
            fsteps; ftactic =>
              refine hJ_ret 1#32 _ ?_
              refine focus_pop_mem fun m_ku hm_ku_eq => ?_
              have hku_m : (Eq ((hs1.set_key_update_count (hs.key_update_count + 1#32)).At hsPtr) ⋆
                  (R ⋆ region p_ns 48)) m_ku := by
                rw [hm_ku_eq]; dsimp only [hs1]; framecalc
              obtain ⟨mf, hmf, hRes⟩ := pop_stack_1 (by fperm hku_m : (region p_ns 48 ⋆ _) m_ku)
              exact ⟨mf, hp ▸ hmf, hQok actx' mf hinv hpad hpad0 (by fperm hRes)⟩
        · rw [ite_eq_right hklEq, ite_eq_left hor1632] at hpost; rcases hpost with ⟨hEvp, hQfail⟩
          refine ⟨hdisj3, hEvp, nextSec, hnextL, hrSec3, hnoAead, Or.inl rfl, ?_⟩
          rw [ite_eq_left hklEq]
          intro m4 hm4
          rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)] at hm4
          let hs1 := hs0.set_read_aead (zeroSslAeadCtx hs.read_aead.ctx._pad0)
          sym => fsteps; ftactic =>
            refine rot_fail_wipe_sec_wp
              (hs2 := (hs.set_read_aead
                (zeroSslAeadCtx hs.read_aead.ctx._pad0)).set_read_traffic_secret
                (c0ArrZero 48))
              hMemzero (by decide) (SSL_HANDSHAKE.slice_read_traffic_secret hs1)
              (SSL_HANDSHAKE.set_read_traffic_secret_toBytes hs1 (c0ArrZero 48))
              (by rw [bv64_signExtend_zero, BitVec.add_zero]) hm4 fun mf _ hmf hRes => by
                sym => fsteps; tactic => exact hJ_ret _ _ ⟨mf, hp ▸ hmf, hQfail mf hRes⟩

private theorem rot_post_dispatch_write {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {c : Tls13Cipher} {hs : SSL_HANDSHAKE}
    {hsPtr p_ns p_ns' : BitVec 64} {meth : SSL_PROTOCOL_METHOD} {R_ro R : Mem 64 → Prop}
    {m3 : Mem 64} {J_ret : Cont [i32]}
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hSetWrite : CodeHas Ψ meth.set_write_state (bsslTls13SetWriteStateSpec ro))
    (hv : HsPtrValid hsPtr) (hcid : cipherIdToCipher? hs.cipher_id = some c)
    (hhl_c : hs.hash_len = BitVec.ofNat 8 c.hash.digestLen) (hp : p_ns = p_ns')
    (hdisj3 : m3.inter ro.mem = ∅) (hmeth_ro : (Eq (meth.At hs.method) ⋆ R_ro) ro.mem)
    (hm3_cb : (Eq ((hs.set_write_traffic_secret (c0ArrSetPrefix hs.write_traffic_secret
      (Spec.rotateTrafficSecret c.hash
        ((c0ArrToByteList hs.write_traffic_secret).take c.hash.digestLen)))).At hsPtr) ⋆
      (R ⋆ region p_ns 48)) m3)
    (hJ_ret : ∀ (r : BitVec 32) (m_out : Mem 64),
      (∃ m', (Eq m' ⋆ region p_ns' 48) m_out ∧ Q (r, ()) m') →
      wpRoInd ro Γ Ψ (fun r m_out => ∃ m', (Eq m' ⋆ region p_ns' 48) m_out ∧ Q r m')
        (fun f cs xs => X f cs xs ⋆ region p_ns' 48) (.jump J_ret (Arg.var r, ())) m_out)
    (hpost :
      let nextSec := Spec.rotateTrafficSecret c.hash
        ((c0ArrToByteList hs.write_traffic_secret).take c.hash.digestLen)
      if hs.key_len.toNat = c.keyLen then
        EvpAeadCipherRo ro c ∧
        ∀ (actx' : SSL_AEAD_CTX) (m' : Mem 64),
          SslAeadCtxInv ro actx' c (Tls13.deriveTrafficKeys c nextSec) 0 →
          actx'.ctx._pad0 = hs.write_aead.ctx._pad0 → actx'._pad0 = 0#32 →
          (Eq (((hs.set_write_traffic_secret
            (c0ArrSetPrefix hs.write_traffic_secret nextSec)).set_write_aead
            actx').At hsPtr) ⋆ R) m' →
          Q (1#32, ()) m'
      else if hs.key_len = 16#8 ∨ hs.key_len = 32#8 then
        EvpAeadCipherRo ro c ∧
        ∀ m', (Eq (((hs.set_write_aead
          (zeroSslAeadCtx hs.write_aead.ctx._pad0)).set_write_traffic_secret
          (c0ArrZero 48)).At hsPtr) ⋆ R) m' → Q (0#32, ()) m'
      else
        ∀ m', (Eq ((hs.set_write_traffic_secret (c0ArrZero 48)).At hsPtr) ⋆ R) m' →
          Q (0#32, ()) m') :
    wpRoInd ro Γ Ψ
      (fun r m_out => ∃ m', (Eq m' ⋆ region p_ns' 48) m_out ∧ Q r m')
      (fun f cs xs => X f cs xs ⋆ region p_ns' 48)
      (.let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var hsPtr, Arg.imm 32#64, ()) }
        fun p1 => .load i64 (Arg.var p1.fst) fun mp =>
       .let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var mp, Arg.imm 24#64, ()) }
        fun p2 => .load i64 (Arg.var p2.fst) fun fp =>
       .let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var hsPtr, Arg.imm 1944#64, ()) }
        fun p3 => .let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0#32, ()) }
        fun s0 => .let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var p3.fst, Arg.var s0.fst, ()) }
        fun p4 => .callInd (as := [i64, i64, i64]) (bs := [i32]) (Arg.var fp)
          (Arg.var hsPtr, Arg.var p4.fst, Arg.var (BitVec.setWidth 64 hs.hash_len), ()) fun ok =>
          .group (sig := [[]])
            (fun _ => Blocks.cons (fun _ => .jump J_ret (Arg.var ok.fst, ())) Blocks.nil)
            fun Js =>
            .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                    args := (Arg.var ok.fst, Arg.imm 0#32, ()) } fun eq0 =>
            .jnz (Arg.var eq0.fst)
              (.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var hsPtr, Arg.imm 1944#64, ()) } fun q1 =>
               .let_ { sig := [i32], code := OpCode.sext 32 64,
                       args := (Arg.imm 0#32, ()) } fun q2 =>
               .let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var q1.fst, Arg.var q2.fst, ()) } fun q3 =>
               .call "bssl_memzero_u8" (as := [i64, i64]) (bs := [])
                 (Arg.var q3.fst, Arg.imm 48#64, ()) fun _ => .jump Js.fst ())
              (.jump Js.fst ())) m3 := by
  let nextSec := Spec.rotateTrafficSecret c.hash
    ((c0ArrToByteList hs.write_traffic_secret).take c.hash.digestLen)
  let hs0 := hs.set_write_traffic_secret (c0ArrSetPrefix hs.write_traffic_secret nextSec)
  have hnextL : nextSec.length = c.hash.digestLen := by
    dsimp only [nextSec, Spec.rotateTrafficSecret]
    exact Tls13.hkdfExpandLabel_length _ _ _ _ _ (by cases c.hash <;> decide)
  have hhl_le : c.hash.digestLen ≤ 48 := by cases c.hash <;> decide
  obtain ⟨hhsNz, hwrNz, hlenEq, hrSec3, hnoAead⟩ := rot_set_state_call_args (hs0 := hs0)
    (isReadFlag := 0#32) hv hcid rfl rfl hhl_c hdisj3 hnextL rfl rfl
    (SSL_HANDSHAKE.slice_write_traffic_secret hs0) hm3_cb
  refine rot_load_method_wp (hs0 := hs0) rfl hdisj3 (by decide)
    (SSL_PROTOCOL_METHOD.slice_set_write_state meth) hm3_cb hmeth_ro ?_
  sym =>
    fsteps; ftactic =>
      refine FC.Head.head_wpRoInd_callInd rfl rfl (hSetWrite _ _ _ _ ?_)
      dsimp only [bsslTls13SetWriteStateSpec, bsslTls13SetTrafficKeySpec, vals, Arg.val]
      rw [bv64_signExtend_zero, BitVec.add_zero]
      rw [ite_eq_right (fun h => h.elim hhsNz hwrNz)]
      refine ⟨hs0, R ⋆ region p_ns 48, hv, hm3_cb, ?_⟩
      rw [ite_eq_right (fun h => h hlenEq)]
      rw [show hs0.key_len = hs.key_len from rfl]
      by_cases hkl1632 : hs.key_len ≠ 16#8 ∧ hs.key_len ≠ 32#8
      · rw [ite_eq_left hkl1632]
        have hnotEq : hs.key_len.toNat ≠ c.keyLen := by
          intro heq; rcases hkl1632 with ⟨h16, h32⟩
          cases c <;> simp [Tls13Cipher.keyLen] at heq
          · exact h16 (BitVec.eq_of_toNat_eq heq)
          · exact h32 (BitVec.eq_of_toNat_eq heq)
          · exact h32 (BitVec.eq_of_toNat_eq heq)
        have hnotOr : ¬ (hs.key_len = 16#8 ∨ hs.key_len = 32#8) :=
          fun h => h.elim hkl1632.1 hkl1632.2
        rw [ite_eq_right hnotEq, ite_eq_right hnotOr] at hpost
        sym => fsteps; ftactic =>
          refine rot_fail_wipe_sec_wp (hs2 := hs.set_write_traffic_secret (c0ArrZero 48))
            hMemzero (by decide) (SSL_HANDSHAKE.slice_write_traffic_secret hs0)
            (SSL_HANDSHAKE.set_write_traffic_secret_toBytes hs0 (c0ArrZero 48))
            (by rw [bv64_signExtend_zero, BitVec.add_zero]) hm3_cb fun mf _ hmf hRes => by
              sym => fsteps; tactic => exact hJ_ret _ _ ⟨mf, hp ▸ hmf, hpost mf hRes⟩
      · rw [ite_eq_right hkl1632]
        have hcid0 : cipherIdToCipher? hs0.cipher_id = some c := hcid
        rw [hcid0]; dsimp only
        have hor1632 : hs.key_len = 16#8 ∨ hs.key_len = 32#8 := by
          by_cases h16 : hs.key_len = 16#8
          · exact Or.inl h16
          · exact Or.inr (Classical.byContradiction fun h32 => hkl1632 ⟨h16, h32⟩)
        by_cases hklEq : hs.key_len.toNat = c.keyLen
        · rw [ite_eq_left hklEq] at hpost; rcases hpost with ⟨hEvp, hQok⟩
          refine ⟨hdisj3, hEvp, nextSec, hnextL, hrSec3, hnoAead, Or.inl rfl, ?_⟩
          rw [ite_eq_right (fun h => h hklEq)]
          intro actx' m4 hinv hpad hpad0 hm4
          have hidem : (hs0.set_write_aead actx').set_write_traffic_secret
              (c0ArrSetPrefix hs0.write_traffic_secret nextSec) = hs0.set_write_aead actx' := by
            dsimp only [hs0, SSL_HANDSHAKE.set_write_aead, SSL_HANDSHAKE.set_write_traffic_secret]
            rw [c0ArrSetPrefix_idempotent _ _ (by omega)]
          simp only [ne_eq, not_true_eq_false, ↓reduceIte, hidem] at hm4
          sym =>
            fsteps; ftactic =>
              obtain ⟨mf, hmf, hRes⟩ := pop_stack_1 (by fperm hm4 : (region p_ns 48 ⋆ _) m4)
              exact hJ_ret _ _ ⟨mf, hp ▸ hmf, hQok actx' mf hinv hpad hpad0 (by fperm hRes)⟩
        · rw [ite_eq_right hklEq, ite_eq_left hor1632] at hpost; rcases hpost with ⟨hEvp, hQfail⟩
          refine ⟨hdisj3, hEvp, nextSec, hnextL, hrSec3, hnoAead, Or.inl rfl, ?_⟩
          rw [ite_eq_left hklEq]
          intro m4 hm4
          simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hm4
          let hs1 := hs0.set_write_aead (zeroSslAeadCtx hs.write_aead.ctx._pad0)
          sym => fsteps; ftactic =>
            refine rot_fail_wipe_sec_wp
              (hs2 := (hs.set_write_aead
                (zeroSslAeadCtx hs.write_aead.ctx._pad0)).set_write_traffic_secret
                (c0ArrZero 48))
              hMemzero (by decide) (SSL_HANDSHAKE.slice_write_traffic_secret hs1)
              (SSL_HANDSHAKE.set_write_traffic_secret_toBytes hs1 (c0ArrZero 48))
              (by rw [bv64_signExtend_zero, BitVec.add_zero]) hm4 fun mf _ hmf hRes => by
                sym => fsteps; tactic => exact hJ_ret _ _ ⟨mf, hp ▸ hmf, hQfail mf hRes⟩

set_option maxHeartbeats 400000 in
/-- WP soundness proof for `bssl_tls13_rotate_traffic_key` against
`bsslTls13RotateTrafficKeySpec ro`. -/
public theorem bssl_tls13_rotate_traffic_key_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hNullRo : (0#64 : BitVec 64) ∈ ro.mem)
    (hRo : Tls13EncRo ro)
    (hExpand : Γ.Has "bssl_hs_expand_empty" (bsslHsExpandEmptySpec ro))
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hSetRead : ∀ (meth : SSL_PROTOCOL_METHOD) (mp : BitVec 64) (R_ro : Mem 64 → Prop),
      (Eq (meth.At mp) ⋆ R_ro) ro.mem →
      CodeHas Ψ meth.set_read_state (bsslTls13SetReadStateSpec ro))
    (hSetWrite : ∀ (meth : SSL_PROTOCOL_METHOD) (mp : BitVec 64) (R_ro : Mem 64 → Prop),
      (Eq (meth.At mp) ⋆ R_ro) ro.mem →
      CodeHas Ψ meth.set_write_state (bsslTls13SetWriteStateSpec ro)) :
    ∀ a m Q X, bsslTls13RotateTrafficKeySpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_rotate_traffic_key_body a m Q X := by
  rintro ⟨hsPtr, isRead, ⟨⟩⟩ m Q X hspec
  dsimp only [bsslTls13RotateTrafficKeySpec] at hspec
  unfold Func.wpRoInd bssl_tls13_rotate_traffic_key_body
  by_cases hnull : hsPtr = 0#64
  · subst hnull; rw [ite_eq_left rfl] at hspec; sym => fsteps
  rw [ite_eq_right hnull] at hspec
  rcases hspec with ⟨hs, R, hvalid, hm, hmeth_ite⟩
  by_cases hmeth0 : hs.method = 0#64
  · rw [ite_eq_left hmeth0] at hmeth_ite; sym => fsteps
  rw [ite_eq_right hmeth0] at hmeth_ite
  by_cases hcap : isRead ≠ 0#32 ∧ 32 ≤ hs.key_update_count.toNat
  · rw [ite_eq_left hcap] at hmeth_ite
    have hrd : isRead ≠ 0#32 := hcap.1
    have hge : ¬ (hs.key_update_count < 32#32) := by rw [BitVec.lt_def]; exact Nat.not_lt.mpr hcap.2
    sym => fsteps
  rw [ite_eq_right hcap] at hmeth_ite
  have hku_ok : isRead = 0#32 ∨ hs.key_update_count < 32#32 := by
    by_cases hrd : isRead = 0#32
    · exact Or.inl hrd
    · refine Or.inr (by rw [BitVec.lt_def]; exact Classical.byContradiction (fun h =>
        hcap ⟨hrd, Nat.le_of_not_lt h⟩))
  by_cases hbad_hl : hs.hash_len ≠ 32#8 ∧ hs.hash_len ≠ 48#8
  · rw [ite_eq_left hbad_hl] at hmeth_ite
    have h32 : BitVec.setWidth 64 hs.hash_len ≠ 32#64 := fun h => hbad_hl.1 (by
      have := congrArg (BitVec.setWidth 8) h; simpa using this)
    have h48 : BitVec.setWidth 64 hs.hash_len ≠ 48#64 := fun h => hbad_hl.2 (by
      have := congrArg (BitVec.setWidth 8) h; simpa using this)
    rcases hku_ok with hwr | hlt
    · subst hwr; sym => fsteps
    · by_cases hrd : isRead = 0#32
      · subst hrd; sym => fsteps
      · sym => fsteps
  rw [ite_eq_right hbad_hl] at hmeth_ite
  have hhl_ok : hs.hash_len = 32#8 ∨ hs.hash_len = 48#8 := by
    by_cases h32 : hs.hash_len = 32#8
    · exact Or.inl h32
    · exact Or.inr (Classical.byContradiction fun h48 => hbad_hl ⟨h32, h48⟩)
  have hrd_nz : hsPtr + 1896#64 ≠ 0#64 := hsPtrValid_add_ne_null hvalid (by decide)
  have hwr_nz : hsPtr + 1944#64 ≠ 0#64 := hsPtrValid_add_ne_null hvalid (by decide)
  have hld_meth : loadVal (roLoadMem ro.mem m) i64 (hsPtr + 32#64) = some hs.method :=
    loadVal_bits_mem_off ro hsPtr hs.toBytes 2752 32 64 hs.method _ m
      (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide)
      (SSL_HANDSHAKE.slice_method hs) hm
  have hld_hl : loadVal (roLoadMem ro.mem m) i8 (hsPtr + 14#64) = some hs.hash_len :=
    loadVal_bits_mem_off ro hsPtr hs.toBytes 2752 14 8 hs.hash_len _ m
      (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide)
      (SSL_HANDSHAKE.slice_hash_len hs) hm
  dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp, CmpOp.evalBits]
  refine ⟨fun h => absurd h (by simp [hnull]), fun _ => ⟨hs.method, hld_meth,
    fun h => absurd h (by simp [hmeth0]), fun _ => fun ⟨J1, ⟨⟩⟩ hc1 => ?_⟩⟩
  · have hJ1 : J1 () m := by
      apply hc1.1
      dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp, CmpOp.evalBits]
      refine ⟨hs.hash_len, hld_hl, fun ⟨J2, ⟨⟩⟩ hc2 => ?_⟩
      · have hJ2 : J2 () m := by
          obtain ⟨m_rest, hm_hs, hm_rest⟩ := sep_eq_rem_intro hm
          obtain ⟨p_lbl, ha_lbl, hnz_lbl, hro_lbl⟩ := roHasBytes_to_ro_sep hRo.lbl_upd
            (by decide : (Spec.labelTrafficUpd ++ [0]).take Spec.labelTrafficUpd.length =
              Spec.labelTrafficUpd) (by decide)
          apply hc2.1
          by_cases hrd : isRead ≠ 0#32
          · sym =>
              fsteps; ftactic =>
                refine focus_stack1 (rs := [i32]) (Q := Q) (X := X) fun p_ns m_z hp hm_eq => ?_
                have hreg_ns : (region p_ns 48 ⋆ Eq m) m_z := by rw [hp, hm_eq]; framecalc
                have hm_z_hs : (Eq (hs.At hsPtr) ⋆ Eq m_rest ⋆ region p_ns 48) m_z := by
                  have := sep_mono (fun _ heq => heq ▸ hm_hs)
                    (by fperm hreg_ns : (Eq m ⋆ region p_ns 48) m_z)
                  fperm this
                have hns_raw :
                    ∃ bs0 : List UInt8, bs0.length = 48 ∧ (bs0.At p_ns).inter ro.mem = ∅ :=
                  ⟨_, by assumption, by rw [hp]; assumption⟩
                have hns_ro : ∀ ma, region p_ns 48 ma → ma.inter ro.mem = ∅ := by
                  rintro ma ⟨bs1, hl1, rfl⟩
                  rcases hns_raw with ⟨bs0, hl0, hd0⟩
                  exact bytes_inter_ro_same_len hd0 (by omega)
                sym =>
                  fsteps; ftactic =>
                    cases hcid : cipherIdToCipher? hs.cipher_id with
                    | none =>
                      rw [hcid] at hmeth_ite; dsimp only at hmeth_ite
                      refine FC.Head.head_wpRoInd_call rfl (hExpand _ _ _ _ ?_)
                      dsimp only [bsslHsExpandEmptySpec, vals, Arg.val]; rw [hcid]; dsimp only
                      sym => fsteps; ftactic =>
                        refine rot_none_wipe_wp hMemzero (by rw [add_sext0, ← hp]) hreg_ns
                          fun mf _ hmf hRes => by
                            sym => fsteps; tactic => exact ⟨mf, hp ▸ hmf, hRes ▸ hmeth_ite⟩
                    | some c =>
                      rw [hcid] at hmeth_ite; dsimp only at hmeth_ite
                      rcases hmeth_ite with ⟨hdisj, hhl_c, meth, R_ro, hmeth_ro, hQ_post⟩
                      simp only [hrd, not_false_eq_true, ↓reduceIte] at hQ_post
                      have hdisj_z : m_z.inter ro.mem = ∅ :=
                        inter_ro_empty_of_sep hdisj (by fperm hreg_ns) hns_ro
                      have hns_nz : p_ns ≠ 0#64 :=
                        region_ne_null_of_nullRo (n := 48) hNullRo (by decide) hdisj_z
                          (sep_mono_r (fun _ _ => trivial) hreg_ns)
                      have hhl_le : c.hash.digestLen ≤ 48 := by cases c.hash <;> decide
                      have hhl_to : (BitVec.setWidth 64 hs.hash_len).toNat = c.hash.digestLen :=
                        by rw [hhl_c, bv_zext_toNat (by decide), BitVec.toNat_ofNat]
                           cases c.hash <;> decide
                      let oldSec := (c0ArrToByteList hs.read_traffic_secret).take c.hash.digestLen
                      let nextSec := Spec.rotateTrafficSecret c.hash oldSec
                      have hnextL : nextSec.length = c.hash.digestLen := by
                        dsimp only [nextSec, Spec.rotateTrafficSecret]
                        exact Tls13.hkdfExpandLabel_length _ _ _ _ _ (by cases c.hash <;> decide)
                      let hs0 := hs.set_read_traffic_secret
                        (c0ArrSetPrefix hs.read_traffic_secret nextSec)
                      refine bssl_rot_expand_wp hExpand hcid hhl_to hhl_le (by decide)
                        (SSL_HANDSHAKE.slice_read_traffic_secret hs) (by rw [add_sext0, ← hp])
                        (by rw [add_sext0]; rfl) hrd_nz hns_nz hnz_lbl hdisj_z hm_hs hreg_ns
                        hro_lbl hns_ro (nextSec := nextSec) rfl fun m1 hm1_hs => ?_
                      sym => fsteps; ftactic =>
                        refine bssl_rot_copy_wipe_wp (hs0 := hs0) hMemcpy hMemzero hhl_to hhl_le
                          hnextL (by decide) (SSL_HANDSHAKE.slice_read_traffic_secret hs)
                          (SSL_HANDSHAKE.set_read_traffic_secret_toBytes hs _)
                          (by rw [add_sext0]; rfl) (by rw [add_sext0, ← hp]) hp hdisj hm_hs
                          hm_rest hns_ro hm1_hs fun m3 hdisj3 hm3_cb => ?_
                        exact rot_post_dispatch_read hMemzero
                          (hSetRead meth hs.method R_ro hmeth_ro)
                          hvalid hcid hhl_c rfl hdisj3 hmeth_ro hm3_cb
                          (fun r m_out ⟨mf, hmf, hQr⟩ => by
                            sym => fsteps; tactic =>
                              exact ⟨mf, hp ▸ hmf,
                                by dsimp only [wpRoInd, vals, Arg.val]; exact hQr⟩)
                          hQ_post
          · have hwr : isRead = 0#32 := Classical.not_not.mp hrd
            subst hwr
            sym =>
              fsteps; ftactic =>
                refine focus_stack1 (rs := [i32]) (Q := Q) (X := X) fun p_ns m_z hp hm_eq => ?_
                have hreg_ns : (region p_ns 48 ⋆ Eq m) m_z := by rw [hp, hm_eq]; framecalc
                have hm_z_hs : (Eq (hs.At hsPtr) ⋆ Eq m_rest ⋆ region p_ns 48) m_z := by
                  have := sep_mono (fun _ heq => heq ▸ hm_hs)
                    (by fperm hreg_ns : (Eq m ⋆ region p_ns 48) m_z)
                  fperm this
                have hns_raw :
                    ∃ bs0 : List UInt8, bs0.length = 48 ∧ (bs0.At p_ns).inter ro.mem = ∅ :=
                  ⟨_, by assumption, by rw [hp]; assumption⟩
                have hns_ro : ∀ ma, region p_ns 48 ma → ma.inter ro.mem = ∅ := by
                  rintro ma ⟨bs1, hl1, rfl⟩
                  rcases hns_raw with ⟨bs0, hl0, hd0⟩
                  exact bytes_inter_ro_same_len hd0 (by omega)
                sym =>
                  fsteps; ftactic =>
                    cases hcid : cipherIdToCipher? hs.cipher_id with
                    | none =>
                      rw [hcid] at hmeth_ite; dsimp only at hmeth_ite
                      refine FC.Head.head_wpRoInd_call rfl (hExpand _ _ _ _ ?_)
                      dsimp only [bsslHsExpandEmptySpec, vals, Arg.val]; rw [hcid]; dsimp only
                      sym => fsteps; ftactic =>
                        refine rot_none_wipe_wp hMemzero (by rw [add_sext0, ← hp]) hreg_ns
                          fun mf _ hmf hRes => by
                            sym => fsteps; tactic => exact ⟨mf, hp ▸ hmf, hRes ▸ hmeth_ite⟩
                    | some c =>
                      rw [hcid] at hmeth_ite; dsimp only at hmeth_ite
                      rcases hmeth_ite with ⟨hdisj, hhl_c, meth, R_ro, hmeth_ro, hQ_post⟩
                      simp only [not_true_eq_false, ↓reduceIte] at hQ_post
                      have hdisj_z : m_z.inter ro.mem = ∅ :=
                        inter_ro_empty_of_sep hdisj (by fperm hreg_ns) hns_ro
                      have hns_nz : p_ns ≠ 0#64 :=
                        region_ne_null_of_nullRo (n := 48) hNullRo (by decide) hdisj_z
                          (sep_mono_r (fun _ _ => trivial) hreg_ns)
                      have hhl_le : c.hash.digestLen ≤ 48 := by cases c.hash <;> decide
                      have hhl_to : (BitVec.setWidth 64 hs.hash_len).toNat = c.hash.digestLen :=
                        by rw [hhl_c, bv_zext_toNat (by decide), BitVec.toNat_ofNat]
                           cases c.hash <;> decide
                      let oldSec := (c0ArrToByteList hs.write_traffic_secret).take c.hash.digestLen
                      let nextSec := Spec.rotateTrafficSecret c.hash oldSec
                      have hnextL : nextSec.length = c.hash.digestLen := by
                        dsimp only [nextSec, Spec.rotateTrafficSecret]
                        exact Tls13.hkdfExpandLabel_length _ _ _ _ _ (by cases c.hash <;> decide)
                      let hs0 := hs.set_write_traffic_secret
                        (c0ArrSetPrefix hs.write_traffic_secret nextSec)
                      refine bssl_rot_expand_wp hExpand hcid hhl_to hhl_le (by decide)
                        (SSL_HANDSHAKE.slice_write_traffic_secret hs) (by rw [add_sext0, ← hp])
                        (by rw [add_sext0]; rfl) hwr_nz hns_nz hnz_lbl hdisj_z hm_hs hreg_ns
                        hro_lbl hns_ro (nextSec := nextSec) rfl fun m1 hm1_hs => ?_
                      sym => fsteps; ftactic =>
                        refine bssl_rot_copy_wipe_wp (hs0 := hs0) hMemcpy hMemzero hhl_to hhl_le
                          hnextL (by decide) (SSL_HANDSHAKE.slice_write_traffic_secret hs)
                          (SSL_HANDSHAKE.set_write_traffic_secret_toBytes hs _)
                          (by rw [add_sext0]; rfl) (by rw [add_sext0, ← hp]) hp hdisj hm_hs
                          hm_rest hns_ro hm1_hs fun m3 hdisj3 hm3_cb => ?_
                        exact rot_post_dispatch_write hMemzero
                          (hSetWrite meth hs.method R_ro hmeth_ro)
                          hvalid hcid hhl_c rfl hdisj3 hmeth_ro hm3_cb
                          (fun r m_out ⟨mf, hmf, hQr⟩ => by
                            sym => fsteps; tactic =>
                              exact ⟨mf, hp ▸ hmf,
                                by dsimp only [wpRoInd, vals, Arg.val]; exact hQr⟩)
                          hQ_post
        rcases hhl_ok with hhl_v | hhl_v
        · rw [hhl_v]; exact ⟨fun h => absurd h (by decide), fun _ => hJ2⟩
        · rw [hhl_v]
          exact ⟨fun _ => ⟨fun h => absurd h (by decide), fun _ => hJ2⟩,
            fun h => absurd h (by decide)⟩
    rcases hku_ok with hwr | hlt
    · subst hwr; exact ⟨fun h => absurd h (by decide), fun _ => hJ1⟩
    · by_cases hrd : isRead = 0#32
      · subst hrd; exact ⟨fun h => absurd h (by decide), fun _ => hJ1⟩
      · refine ⟨fun _ => ?_, fun _ => hJ1⟩
        have hld : loadVal (roLoadMem ro.mem m) i32 (hsPtr + 24#64) = some hs.key_update_count :=
          loadVal_bits_mem_off ro hsPtr hs.toBytes 2752 24 32 hs.key_update_count R m
            (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide)
            (SSL_HANDSHAKE.slice_key_update_count hs) hm
        refine ⟨hs.key_update_count, hld, ?_⟩
        have hule_f : (32#32).ule hs.key_update_count = false := by
          simp only [BitVec.ule, decide_eq_false_iff_not]; rw [BitVec.lt_def] at hlt; omega
        exact ⟨fun h => absurd h (by simp [hule_f]), fun _ => hJ1⟩

#assert_std3 bssl_tls13_rotate_traffic_key_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc
