/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Server
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# WP Soundness Proof for `bssl_parse_tls13_ch_ctx`
(`Proofs.Ssl.Tls13Server.bssl_parse_tls13_ch_ctx`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Server
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

private theorem region72_split71_ctx (p : BitVec 64) :
    region p 72 = (region p 71 ⋆ region (p + 71#64) 1) :=
  region_split (n1 := 71) (n2 := 1) (by decide)

private theorem region71_of_p256_flags_ctx (p : BitVec 64)
    (b0 b1 b2 b3 b4 b5 : BitVec 8) {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 65 ⋆ cell (t := i8) (p + 65#64) b0 ⋆ cell (t := i8) (p + 66#64) b1 ⋆
      cell (t := i8) (p + 67#64) b2 ⋆ cell (t := i8) (p + 68#64) b3 ⋆
      cell (t := i8) (p + 69#64) b4 ⋆ cell (t := i8) (p + 70#64) b5 ⋆ F) m) :
    (region p 71 ⋆ F) m := by
  have h0 : (region p 65 ⋆ region (p + 65#64) 1 ⋆ region (p + 66#64) 1 ⋆ region (p + 67#64) 1 ⋆
      region (p + 68#64) 1 ⋆ region (p + 69#64) 1 ⋆ region (p + 70#64) 1 ⋆ F) m := by
    framecalc using hm
  rw [show (71 : Nat) = 65 + (1 + (1 + (1 + (1 + (1 + 1))))) from rfl,
      region_split (by decide), region_split (by decide), region_split (by decide),
      region_split (by decide), region_split (by decide), region_split (by decide)]
  framecalc using h0

private theorem hs_split_peer_pubkey (hsPtr : BitVec 64) (hs : SSL_HANDSHAKE)
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (Eq (hs.At hsPtr) ⋆ F) m) :
    (region (hsPtr + 2200#64) 32 ⋆
      Eq ((hs.toBytes.drop 2232).At (hsPtr + 2232#64)) ⋆
      Eq ((hs.toBytes.take 2200).At hsPtr) ⋆ F) m := by
  have hf := sep_slice_focus hsPtr hs.toBytes 2752 2200 32 F m
    (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide) hm
  rw [SSL_HANDSHAKE.slice_peer_pubkey hs] at hf
  have hl : (c0ArrToBytes (c0ScalarToBytes 1 8) hs.peer_pubkey).length = 32 :=
    c0ArrToByteList_length hs.peer_pubkey
  have hadd : (hsPtr + BitVec.ofNat 64 2200) + BitVec.ofNat 64 32 = hsPtr + 2232#64 := by
    simp only [BitVec.add_assoc]; rfl
  rw [hadd] at hf
  framecalc using hf

private theorem hs_repack_peer_pubkey (hsPtr : BitVec 64) (hs : SSL_HANDSHAKE)
    (pkBs : List UInt8) (hpk : pkBs.length = 32) {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (pkBs.At (hsPtr + 2200#64)) ⋆
      Eq ((hs.toBytes.drop 2232).At (hsPtr + 2232#64)) ⋆
      Eq ((hs.toBytes.take 2200).At hsPtr) ⋆ F) m) :
    (Eq ((hs.set_peer_pubkey (c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 pkBs)).At hsPtr) ⋆ F) m :=
  by
  have hrep := sep_slice_repack hsPtr hs.toBytes pkBs
    (hs.set_peer_pubkey (c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 pkBs)).toBytes
    2752 2200 32 F m (SSL_HANDSHAKE.toBytes_length hs) hpk (by decide) (by decide) ?_
    (by
      have hadd : (hsPtr + BitVec.ofNat 64 2200) + BitVec.ofNat 64 32 = hsPtr + 2232#64 := by
        simp only [BitVec.add_assoc]; rfl
      rw [hadd]; fperm hm)
  · exact hrep
  · rw [← SSL_HANDSHAKE.set_peer_pubkey_toBytes]
    have hc : c0ArrToBytes (c0ScalarToBytes 1 8)
        (c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 pkBs) = pkBs :=
      c0ArrToByteList_fromBytes 32 pkBs hpk
    rw [hc]

private theorem hs_split_peer_p256 (hsPtr : BitVec 64) (hs : SSL_HANDSHAKE)
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (Eq (hs.At hsPtr) ⋆ F) m) :
    (region (hsPtr + 2529#64) 65 ⋆
      Eq ((hs.toBytes.drop 2594).At (hsPtr + 2594#64)) ⋆
      Eq ((hs.toBytes.take 2529).At hsPtr) ⋆ F) m := by
  have hf := sep_slice_focus hsPtr hs.toBytes 2752 2529 65 F m
    (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide) hm
  rw [SSL_HANDSHAKE.slice_peer_ecdhe_p256 hs] at hf
  have hl : (c0ArrToBytes (c0ScalarToBytes 1 8) hs.peer_ecdhe_p256).length = 65 :=
    c0ArrToByteList_length hs.peer_ecdhe_p256
  have hadd : (hsPtr + BitVec.ofNat 64 2529) + BitVec.ofNat 64 65 = hsPtr + 2594#64 := by
    simp only [BitVec.add_assoc]; rfl
  rw [hadd] at hf
  framecalc using hf

private theorem hs_repack_peer_p256 (hsPtr : BitVec 64) (hs : SSL_HANDSHAKE)
    (pBs : List UInt8) (hp : pBs.length = 65) {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (pBs.At (hsPtr + 2529#64)) ⋆
      Eq ((hs.toBytes.drop 2594).At (hsPtr + 2594#64)) ⋆
      Eq ((hs.toBytes.take 2529).At hsPtr) ⋆ F) m) :
    (Eq ((hs.set_peer_ecdhe_p256 (c0ArrFromBytes (c0ScalarFromBytes 8) 1 65 pBs)).At hsPtr) ⋆
      F) m := by
  have hrep := sep_slice_repack hsPtr hs.toBytes pBs
    (hs.set_peer_ecdhe_p256 (c0ArrFromBytes (c0ScalarFromBytes 8) 1 65 pBs)).toBytes
    2752 2529 65 F m (SSL_HANDSHAKE.toBytes_length hs) hp (by decide) (by decide) ?_
    (by
      have hadd : (hsPtr + BitVec.ofNat 64 2529) + BitVec.ofNat 64 65 = hsPtr + 2594#64 := by
        simp only [BitVec.add_assoc]; rfl
      rw [hadd]; fperm hm)
  · exact hrep
  · rw [← SSL_HANDSHAKE.set_peer_ecdhe_p256_toBytes]
    have hc : c0ArrToBytes (c0ScalarToBytes 1 8)
        (c0ArrFromBytes (c0ScalarFromBytes 8) 1 65 pBs) = pBs :=
      c0ArrToByteList_fromBytes 65 pBs hp
    rw [hc]

private theorem finish_p256_copy (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    {hsPtr pBuf dst src : BitVec 64} {hsX : SSL_HANDSHAKE} {p : List UInt8}
    {f0 grpBits f2 f3 b4 : BitVec 8} {F : Mem 64 → Prop} {m2 : Mem 64}
    {Q : Post [i32]} {X : XPost} {done : Cont [i32]}
    (hdst : dst = hsPtr + 2529#64) (hsrc : src = pBuf)
    (hd : ∀ res m_out, (∃ m', (Eq m' ⋆ region pBuf 72) m_out ∧
      wpRoInd ro Γ Ψ Q X ((fun p => Expr.ret (Arg.var p.fst, ())) res) m') → done res m_out)
    (hpL : p.length = 65)
    (hm2 : (Eq (hsX.At hsPtr) ⋆ Eq (p.At pBuf) ⋆
      cell (t := i8) (pBuf + 65#64) f0 ⋆ cell (t := i8) (pBuf + 66#64) grpBits ⋆
      cell (t := i8) (pBuf + 67#64) f2 ⋆ cell (t := i8) (pBuf + 68#64) f3 ⋆
      cell (t := i8) (pBuf + 69#64) b4 ⋆ cell (t := i8) (pBuf + 70#64) 1#8 ⋆
      region (pBuf + 71#64) 1 ⋆ F) m2)
    (hQ : ∀ m', (Eq ((hsX.set_peer_ecdhe_p256
      (c0ArrFromBytes (c0ScalarFromBytes 8) 1 65 p)).At hsPtr) ⋆ F) m' → Q (1#32, ()) m') :
    wpRoInd ro Γ Ψ
      (fun r m_out => ∃ m', (Eq m' ⋆ region pBuf 72) m_out ∧ Q r m')
      (fun g cs xs m_out => (X g cs xs ⋆ region pBuf 72) m_out)
      (.call (as := [i64, i64, i64]) (bs := []) "bssl_memcpy_u8"
        (Arg.var dst, Arg.var src, Arg.imm 65#64, ())
        fun _ => .jump done (Arg.imm 1#32, ())) m2 := by
  rw [hdst, hsrc]
  have hSp := hs_split_peer_p256 hsPtr hsX
    (F := Eq (p.At pBuf) ⋆ cell (t := i8) (pBuf + 65#64) f0 ⋆
      cell (t := i8) (pBuf + 66#64) grpBits ⋆ cell (t := i8) (pBuf + 67#64) f2 ⋆
      cell (t := i8) (pBuf + 68#64) f3 ⋆ cell (t := i8) (pBuf + 69#64) b4 ⋆
      cell (t := i8) (pBuf + 70#64) 1#8 ⋆ region (pBuf + 71#64) 1 ⋆ F) (by fperm hm2)
  refine ⟨fun _ m3 =>
      (Eq (p.At (hsPtr + 2529#64)) ⋆
        Eq ((hsX.toBytes.drop 2594).At (hsPtr + 2594#64)) ⋆
        Eq ((hsX.toBytes.take 2529).At hsPtr) ⋆
        Eq (p.At pBuf) ⋆ cell (t := i8) (pBuf + 65#64) f0 ⋆
        cell (t := i8) (pBuf + 66#64) grpBits ⋆ cell (t := i8) (pBuf + 67#64) f2 ⋆
        cell (t := i8) (pBuf + 68#64) f3 ⋆ cell (t := i8) (pBuf + 69#64) b4 ⋆
        cell (t := i8) (pBuf + 70#64) 1#8 ⋆ region (pBuf + 71#64) 1 ⋆ F) m3, _,
    hMemcpy _ m2 _ _ ?_, fun ⟨⟩ m3 hm3 => ?_, fun _ _ _ _ h => h⟩
  · dsimp only [vals, Arg.val, bsslMemcpyU8Spec]; right; right
    refine ⟨p, Eq ((hsX.toBytes.drop 2594).At (hsPtr + 2594#64)) ⋆
      Eq ((hsX.toBytes.take 2529).At hsPtr) ⋆ Eq (p.At pBuf) ⋆
      cell (t := i8) (pBuf + 65#64) f0 ⋆ cell (t := i8) (pBuf + 66#64) grpBits ⋆
      cell (t := i8) (pBuf + 67#64) f2 ⋆ cell (t := i8) (pBuf + 68#64) f3 ⋆
      cell (t := i8) (pBuf + 69#64) b4 ⋆ cell (t := i8) (pBuf + 70#64) 1#8 ⋆
      region (pBuf + 71#64) 1 ⋆ F, by simpa using hpL, by framecalc using hSp,
      Or.inl (fun mr hmr => ⟨Eq ((hsX.toBytes.drop 2594).At (hsPtr + 2594#64)) ⋆
        Eq ((hsX.toBytes.take 2529).At hsPtr) ⋆ cell (t := i8) (pBuf + 65#64) f0 ⋆
        cell (t := i8) (pBuf + 66#64) grpBits ⋆ cell (t := i8) (pBuf + 67#64) f2 ⋆
        cell (t := i8) (pBuf + 68#64) f3 ⋆ cell (t := i8) (pBuf + 69#64) b4 ⋆
        cell (t := i8) (pBuf + 70#64) 1#8 ⋆ region (pBuf + 71#64) 1 ⋆ F,
        by fperm hmr⟩), fun m' hm' => by fperm hm'⟩
  · dsimp only at hm3
    have hRp := hs_repack_peer_p256 hsPtr hsX p hpL (m := m3)
      (F := Eq (p.At pBuf) ⋆ cell (t := i8) (pBuf + 65#64) f0 ⋆
        cell (t := i8) (pBuf + 66#64) grpBits ⋆ cell (t := i8) (pBuf + 67#64) f2 ⋆
        cell (t := i8) (pBuf + 68#64) f3 ⋆ cell (t := i8) (pBuf + 69#64) b4 ⋆
        cell (t := i8) (pBuf + 70#64) 1#8 ⋆ region (pBuf + 71#64) 1 ⋆ F)
      (by framecalc using hm3)
    have h71 := region71_of_p256_flags_ctx pBuf f0 grpBits f2 f3 b4 1#8
      (m := m3) (by framecalc using hRp)
    exact hd (1#32, ()) m3 (stackalloc_exit
      (H := Eq ((hsX.set_peer_ecdhe_p256
        (c0ArrFromBytes (c0ScalarFromBytes 8) 1 65 p)).At hsPtr) ⋆ F)
      (by rw [region72_split71_ctx pBuf]; framecalc using h71) hQ)

private theorem join_group_ctx {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {as : List Ty} {Q : Post rs} {X : XPost}
    {body : Tup Cont [as] → Tup Val as → Expr Val Cont rs}
    {entry : Tup Cont [as] → Expr Val Cont rs} {m : Mem 64}
    (P : Tup Val as → Mem 64 → Prop)
    (hbody : ∀ (Js : Tup Cont [as]) xs m', P xs m' → wpRoInd ro Γ Ψ Q X (body Js xs) m')
    (hentry : ∀ (Js : Tup Cont [as]), (∀ xs m', P xs m' → Js.fst xs m') →
      wpRoInd ro Γ Ψ Q X (entry Js) m) :
    wpRoInd ro Γ Ψ Q X (.group (fun Js => Blocks.cons (body Js) Blocks.nil) entry) m := by
  dsimp only [wpRoInd]; intro Js hc
  exact hentry Js fun xs m' hP => hc.1 xs m' (hbody Js xs m' hP)

private theorem step_jnz_false_ctx {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {b : Bool} {e1 e2 : Expr Val Cont rs} {m : Mem 64}
    (hb : b = false) (hk : wpRoInd ro Γ Ψ Q X e2 m) :
    wpRoInd ro Γ Ψ Q X (.jnz (Arg.var b) e1 e2) m := by
  rw [hb]; dsimp only [wpRoInd, Arg.val]; exact ⟨fun h => Bool.noConfusion h, fun _ => hk⟩

private theorem with_mem_ctx {P : Mem 64 → Prop} {m : Mem 64}
    (k : ∀ m', m' = m → P m') : P m := k m rfl

private theorem stackalloc_ne_null_ctx {ro : RoState} {m m_all : Mem 64} {p : BitVec 64}
    {bs : List UInt8} (hn : tlsBothNullReserved ro m) (hro : (bs.At p).inter ro.mem = ∅)
    (hmall : (Eq m ⋆ bytes p bs) m_all) (hpos : 0 < bs.length) : p ≠ 0#64 := by
  intro hp; subst hp
  have hmem : (0#64 : BitVec 64) ∈ bs.At 0#64 := (mem_At_iff bs 0#64 0#64).mpr ⟨0, hpos, by simp⟩
  rcases hn with hm0 | hro0
  · obtain ⟨m1, m2, _, hd, rfl, h2⟩ := sep_iff.mp hmall
    have hm2 : (0#64 : BitVec 64) ∈ m2 := h2 ▸ hmem
    have hbot := Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd 0#64
    rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hbot
    exact hbot ⟨hm0, hm2⟩
  · have hbot := Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hro 0#64
    rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hbot
    exact hbot ⟨hmem, hro0⟩

private theorem ch_ctx_mk_reg72 (hsPtr pBuf : BitVec 64) (hsX : SSL_HANDSHAKE)
    (f0 grpBits f2 f3 : BitVec 8) (ox op : Option (List UInt8))
    {FPost : Mem 64 → Prop} {mX : Mem 64}
    (hopLen : ∀ p, op = some p → p.length = 65)
    (hmX : (Eq (hsX.At hsPtr) ⋆
      (match (motive := Option (List UInt8) → Std.ExtHashMap (BitVec 64) UInt8 → Prop) op with
       | some p => Eq (p.At pBuf) | none => region pBuf 65) ⋆
      cell (t := i8) (pBuf + 65#64) f0 ⋆ cell (t := i8) (pBuf + 66#64) grpBits ⋆
      cell (t := i8) (pBuf + 67#64) f2 ⋆ cell (t := i8) (pBuf + 68#64) f3 ⋆
      cell (t := i8) (pBuf + 69#64) (if ox.isSome then 1#8 else 0#8) ⋆
      cell (t := i8) (pBuf + 70#64) (if op.isSome then 1#8 else 0#8) ⋆
      region (pBuf + 71#64) 1 ⋆ FPost) mX) :
    (Eq (hsX.At hsPtr) ⋆ FPost ⋆ region pBuf 72) mX := by
  have h71 : (region pBuf 71 ⋆ (Eq (hsX.At hsPtr) ⋆ region (pBuf + 71#64) 1 ⋆ FPost)) mX := by
    apply region71_of_p256_flags_ctx pBuf f0 grpBits f2 f3
      (if ox.isSome then 1#8 else 0#8) (if op.isSome then 1#8 else 0#8)
    cases op with
    | none => dsimp only at hmX; framecalc using hmX
    | some p => dsimp only at hmX; have hpL := hopLen p rfl; framecalc using hmX
  rw [region72_split71_ctx pBuf]; framecalc using h71

private theorem ch_ctx_fin_q_aux (hsPtr outSidPtr outSidLenPtr : BitVec 64)
    (hs hs1 hsMid : SSL_HANDSHAKE) (cipher : BitVec 16) (sid : List UInt8) (grpBits : BitVec 8)
    (ox op : Option (List UInt8)) (R : Mem 64 → Prop) (Q : Post [i32])
    (hhs1Eq : hs1 = match ox with
      | some x => hs.set_peer_pubkey (c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 x) | none => hs)
    (hhsMidEq : hsMid = if hs.hrr_received ≠ 0#8 then hs1 else
      ((((hs1.set_cipher_id cipher).set_hash_len
        (if cipher == 0x1302#16 then 48#8 else 32#8)).set_key_len
        (if cipher == 0x1301#16 then 16#8 else 32#8)).set_legacy_session_id_len
        (BitVec.ofNat 8 sid.length)).set_selected_group
        (if (grpBits &&& 2#8) ≠ 0#8 then 0x001d#16 else 0x0017#16))
    (hQ : let (rc, hs') := chCtxUpdate hs cipher sid grpBits ox op
      ∀ m', (Eq (hs'.At hsPtr) ⋆
        (if outSidPtr = 0#64 then emp else Eq (sid.At outSidPtr) ⋆
          region (outSidPtr + BitVec.ofNat 64 sid.length) (32 - sid.length)) ⋆
        cell64 outSidLenPtr (BitVec.ofNat 64 sid.length) ⋆ R) m' → Q (rc, ()) m')
    (hOk : hs.hrr_received ≠ 0#8 →
      ((cipher == hs.cipher_id) && (sid.length == hs.legacy_session_id_len.toNat) &&
       (sid.length == 0 || (sid == (c0ArrToByteList hs.legacy_session_id).take sid.length))) = true)
    (m' : Mem 64)
    (hm' : (Eq ((if hsMid.selected_group == 0x0017#16 then
      match (motive := Option (List UInt8) → SSL_HANDSHAKE) op with
      | some p => hsMid.set_peer_ecdhe_p256 (c0ArrFromBytes (c0ScalarFromBytes 8) 1 65 p)
      | none => hsMid
      else hsMid).At hsPtr) ⋆
      ((if outSidPtr = 0#64 then emp else Eq (sid.At outSidPtr) ⋆
          region (outSidPtr + BitVec.ofNat 64 sid.length) (32 - sid.length)) ⋆
        cell (t := i64) outSidLenPtr (BitVec.ofNat 64 sid.length) ⋆ R)) m') :
    Q (if hsMid.selected_group == 0x0017#16 then
         match (motive := Option (List UInt8) → BitVec 32) op with
         | some _ => 1#32 | none => 2#32
       else if ox.isSome then 1#32 else 2#32, ()) m' := by
  have hm'E : (Eq ((if hsMid.selected_group == 0x0017#16 then
      match (motive := Option (List UInt8) → SSL_HANDSHAKE) op with
      | some p => hsMid.set_peer_ecdhe_p256 (c0ArrFromBytes (c0ScalarFromBytes 8) 1 65 p)
      | none => hsMid
      else hsMid).At hsPtr) ⋆
      (if outSidPtr = 0#64 then emp else Eq (sid.At outSidPtr) ⋆
        region (outSidPtr + BitVec.ofNat 64 sid.length) (32 - sid.length)) ⋆
      cell64 outSidLenPtr (BitVec.ofNat 64 sid.length) ⋆ R) m' := by
    dsimp only [cell64]; framecalc using hm'
  have hhs1_grp : hs1.selected_group = hs.selected_group := by rw [hhs1Eq]; cases ox <;> rfl
  have hEq : chCtxUpdate hs cipher sid grpBits ox op =
      (if hsMid.selected_group == 0x0017#16 then
         match (motive := Option (List UInt8) → BitVec 32 × SSL_HANDSHAKE) op with
         | some p => (1#32, hsMid.set_peer_ecdhe_p256
             (c0ArrFromBytes (c0ScalarFromBytes 8) 1 65 p))
         | none => (2#32, hsMid)
       else (if ox.isSome then 1#32 else 2#32, hsMid)) := by
    unfold chCtxUpdate; dsimp only
    by_cases hhrr : hs.hrr_received ≠ 0#8
    · have hok := hOk hhrr
      have hM : hsMid = hs1 := by rw [hhsMidEq, ite_eq_left hhrr]
      rw [hM, ite_eq_left hhrr, hok]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [← hhs1_grp]; cases ox <;> cases op <;> rw [hhs1Eq]
    · have hM : hsMid = ((((hs1.set_cipher_id cipher).set_hash_len
          (if cipher == 0x1302#16 then 48#8 else 32#8)).set_key_len
          (if cipher == 0x1301#16 then 16#8 else 32#8)).set_legacy_session_id_len
          (BitVec.ofNat 8 sid.length)).set_selected_group
          (if (grpBits &&& 2#8) ≠ 0#8 then 0x001d#16 else 0x0017#16) := by
        rw [hhsMidEq, ite_eq_right hhrr]
      rw [hM, ite_eq_right hhrr]
      have hsg : (((((hs1.set_cipher_id cipher).set_hash_len
          (if cipher == 0x1302#16 then 48#8 else 32#8)).set_key_len
          (if cipher == 0x1301#16 then 16#8 else 32#8)).set_legacy_session_id_len
          (BitVec.ofNat 8 sid.length)).set_selected_group
          (if (grpBits &&& 2#8) ≠ 0#8 then 0x001d#16 else 0x0017#16)).selected_group =
          (if (grpBits &&& 2#8) ≠ 0#8 then 0x001d#16 else 0x0017#16) := rfl
      rw [hsg]; cases ox <;> cases op <;> rw [hhs1Eq]
  rw [hEq] at hQ
  by_cases hg : hsMid.selected_group = 0x0017#16
  · have hgB : (hsMid.selected_group == 0x0017#16) = true := beq_iff_eq.mpr hg
    simp only [hgB, ↓reduceIte] at hQ hm'E ⊢; cases op <;> exact hQ m' hm'E
  · have hgB : (hsMid.selected_group == 0x0017#16) = false := beq_false_of_ne hg
    simp only [hgB, Bool.false_eq_true, ↓reduceIte] at hQ hm'E ⊢; exact hQ m' hm'E

set_option maxHeartbeats 600000 in
public theorem bssl_parse_tls13_ch_ctx_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hCore : Γ.Has "chp_parse_ch_core" (chpParseChCoreSpec ro))
    (hMemeq : Γ.Has "bssl_ct_memeq" (bsslCtMemeqSpec ro))
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro)) :
    ∀ xs m Q X, bsslParseTls13ChCtxSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_parse_tls13_ch_ctx_body xs m Q X := by
  rintro ⟨hsPtr, bodyPtr, bodyLen, outSidPtr, outSidLenPtr, ⟨⟩⟩ m Q X hPre
  have h66 : BitVec.signExtend 64 ((65 : BitVec 32) + 1) = 66#64 := by decide
  have h69 : BitVec.signExtend 64 ((65 : BitVec 32) + 4) = 69#64 := by decide
  have h70 : BitVec.signExtend 64 ((65 : BitVec 32) + 5) = 70#64 := by decide
  have hSext0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
  dsimp only [bsslParseTls13ChCtxSpec] at hPre
  dsimp only [Func.wpRoInd, bssl_parse_tls13_ch_ctx_body]
  by_cases hlt : bodyLen.toNat < 42
  · rw [ite_eq_left hlt] at hPre
    refine ⟨⟨by decide, by decide, by decide⟩,
      fun pBuf bsBuf _ hlBuf _ m1 hm1Eq done hd => ?_⟩
    sym =>
      fsteps_nogrp
      ftactic =>
        refine ⟨fun r m2 => r = (-50#32, ()) ∧ (Eq m ⋆ region pBuf 72) m2, _, hCore _ _ _ _ ?_,
          fun ⟨rc, ⟨⟩⟩ m2 ⟨hrc, hm2⟩ => ?_, fun _ _ _ _ h => h⟩
        · dsimp only [vals, Arg.val, chpParseChCoreSpec]; rw [ite_eq_left hlt]
          exact ⟨rfl, by framecalc⟩
        · cases hrc
          sym =>
            fsteps_nogrp
            tactic =>
              refine stackalloc_exit (H := Eq m) hm2 (fun _ h => h ▸ hPre)
  · rw [ite_eq_right hlt] at hPre
    obtain ⟨hs, body, R, hHsV, hNullRes, hbl, hSidLeHrr, hm, hBr, hPost⟩ := hPre
    let sidReg := if outSidPtr = 0#64 then emp else region outSidPtr 32
    have hPkNN : hsPtr + 2200#64 ≠ 0#64 := ptr_add_ne_zero hHsV.1 hHsV.2 (by decide)
    have hProps := chpParseChCorePure_props body
    refine ⟨⟨by decide, by decide, by decide⟩,
      fun pBuf bsBuf _ hlBuf hBufRo m1 hm1Eq done hd => ?_⟩
    have hBufNN : pBuf ≠ 0#64 := stackalloc_ne_null_ctx hNullRes hBufRo hm1Eq (by omega)
    have hm1 : ((Eq (hs.At hsPtr) ⋆ sidReg ⋆ region outSidLenPtr 8 ⋆ R) ⋆
        bytes pBuf bsBuf) m1 := sep_of_eq_m hm hm1Eq
    sym =>
      fsteps_nogrp
      ftactic =>
        rename_i mZero pkRo _ hpkRoL hmRoZero pk0 _ hpk0L hmZero
        have hBuf72 : (Eq (hs.At hsPtr) ⋆ sidReg ⋆ region outSidLenPtr 8 ⋆ R ⋆
            region pBuf 71 ⋆ region (pBuf + 71#64) 1) mZero := by
          have h72 : (Eq (hs.At hsPtr) ⋆ sidReg ⋆ region outSidLenPtr 8 ⋆ R ⋆
              region pBuf 72) mZero := by
            have hpl : pk0.length = 72 := by omega
            framecalc using hmZero
          rw [region72_split71_ctx pBuf] at h72; framecalc using h72
        have hBr1 : ∀ (P : Mem 64 → Prop),
            BytesReadableDisj ro (P ⋆ region (pBuf + 71#64) 1 ⋆ R) mZero bodyPtr body := by
          intro P
          rcases hBr with hR | ⟨hdisj, R_ro, hro⟩
          · exact bytesReadableDisj_weaken_frame (ro := ro) (m := mZero)
              (P := P ⋆ region (pBuf + 71#64) 1) (Or.inl hR)
          · exact Or.inr ⟨inter_ro_empty_of_sep_bytes hdisj hmRoZero
              (at_inter_empty_of_len_eq (by omega) hBufRo), R_ro, hro⟩
        cases hres : chpParseChCorePure body with
        | err code =>
          rw [hres] at hPost hProps
          have hSlt : BitVec.slt code 0#32 = true := by rw [BitVec.slt]; exact decide_eq_true hProps
          have hSp := hs_split_peer_pubkey hsPtr hs
            (F := sidReg ⋆ region outSidLenPtr 8 ⋆ region pBuf 71 ⋆ region (pBuf + 71#64) 1 ⋆ R)
            (m := mZero) (by framecalc using hBuf72)
          refine ⟨fun r m2 => r = (code, ()) ∧
              (sidReg ⋆ region outSidLenPtr 8 ⋆ region (hsPtr + 2200#64) 32 ⋆ region pBuf 71 ⋆
                Eq ((hs.toBytes.drop 2232).At (hsPtr + 2232#64)) ⋆
                Eq ((hs.toBytes.take 2200).At hsPtr) ⋆ region (pBuf + 71#64) 1 ⋆ R) m2, _,
            hCore _ mZero _ _ ?_, fun ⟨rc, ⟨⟩⟩ m2 ⟨hrc, hm2⟩ => ?_, fun _ _ _ _ h => h⟩
          · dsimp only [vals, Arg.val, chpParseChCoreSpec]; rw [ite_eq_right hlt]
            simp only [hSext0, BitVec.add_zero]
            have hPkNN' : hsPtr + 2200 ≠ 0#64 := hPkNN
            refine ⟨body, Eq ((hs.toBytes.drop 2232).At (hsPtr + 2232#64)) ⋆
              Eq ((hs.toBytes.take 2200).At hsPtr) ⋆ region (pBuf + 71#64) 1 ⋆ R, hbl, ?_⟩
            rw [hres]
            refine ⟨?_, hBr1 _, fun m' hm' => ⟨rfl, ?_⟩⟩
            · rw [ite_eq_right hPkNN']; dsimp only [sidReg] at hSp; framecalc using hSp
            · rw [ite_eq_right hPkNN'] at hm'; dsimp only [sidReg]; framecalc using hm'
          · cases hrc
            obtain ⟨pkBs, hpkL, hm2'⟩ := region_sep_elim (by framecalc using hm2 :
              (region (hsPtr + 2200#64) 32 ⋆ _) m2)
            have hRp := hs_repack_peer_pubkey hsPtr hs pkBs hpkL (m := m2) (by framecalc using hm2')
            sym =>
              fsteps_nogrp
              tactic =>
                refine stackalloc_exit
                  (H := Eq ((hs.set_peer_pubkey
                    (c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 pkBs)).At hsPtr) ⋆
                    sidReg ⋆ region outSidLenPtr 8 ⋆ R)
                  (by rw [region72_split71_ctx pBuf]; dsimp only [sidReg]; framecalc using hRp)
                  (hPost _)
        | ok cipher sid grpBits ox op =>
          rw [hres] at hPost hProps
          obtain ⟨hSidNN, hQ⟩ := hPost
          obtain ⟨hCidOpts, hSidLe, hoxLen, hopLen⟩ := hProps
          have hPos := bv32_slt_zext16_false cipher
          have hTrunc := bv16_trunc_zext32 cipher
          have hCoreCall :
              ∃ (hs1 : SSL_HANDSHAKE),
                hs1 = (match (motive := Option (List UInt8) → SSL_HANDSHAKE) ox with
                  | some x => hs.set_peer_pubkey (c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 x)
                  | none => hs) ∧
                chpParseChCoreSpec ro
                  (bodyPtr, bodyLen, outSidPtr, outSidLenPtr, hsPtr + 2200#64, pBuf, ()) mZero
                  (fun r m2 => r = (cipher.setWidth 32, ()) ∧
                    ∃ (f0 f2 f3 : BitVec 8),
                      (Eq (hs1.At hsPtr) ⋆
                        (if outSidPtr = 0#64 then emp
                         else Eq (sid.At outSidPtr) ⋆
                           region (outSidPtr + BitVec.ofNat 64 sid.length) (32 - sid.length)) ⋆
                        cell64 outSidLenPtr (BitVec.ofNat 64 sid.length) ⋆
                        (match (motive := Option (List UInt8) →
                            Std.ExtHashMap (BitVec 64) UInt8 → Prop) op with
                         | some p => Eq (p.At pBuf) | none => region pBuf 65) ⋆
                        cell (t := i8) (pBuf + 65#64) f0 ⋆ cell (t := i8) (pBuf + 66#64) grpBits ⋆
                        cell (t := i8) (pBuf + 67#64) f2 ⋆ cell (t := i8) (pBuf + 68#64) f3 ⋆
                        cell (t := i8) (pBuf + 69#64) (if ox.isSome then 1#8 else 0#8) ⋆
                        cell (t := i8) (pBuf + 70#64) (if op.isSome then 1#8 else 0#8) ⋆
                        region (pBuf + 71#64) 1 ⋆ R) m2)
                  (fun g cs xs m_out => (X g cs xs ⋆ region pBuf 72) m_out) := by
            cases ox with
            | none =>
              refine ⟨hs, rfl, ?_⟩
              dsimp only [chpParseChCoreSpec]; rw [ite_eq_right hlt]
              refine ⟨body, Eq (hs.At hsPtr) ⋆ region (pBuf + 71#64) 1 ⋆ R, hbl, ?_⟩
              rw [hres]
              refine ⟨?_, hBr1 _, fun f0 f2 f3 m' hm' => ⟨rfl, f0, f2, f3, ?_⟩⟩
              · simp only [Option.isSome, Bool.not_false, or_true, ↓reduceIte]
                dsimp only [sidReg] at hBuf72; framecalc using hBuf72
              · rw [ite_eq_right hPkNN, ite_eq_right hBufNN] at hm'
                cases op <;> (dsimp only at hm' ⊢; framecalc using hm')
            | some x =>
              have hxL := hoxLen x rfl
              refine ⟨hs.set_peer_pubkey (c0ArrFromBytes (c0ScalarFromBytes 8) 1 32 x), rfl, ?_⟩
              have hSp := hs_split_peer_pubkey hsPtr hs
                (F := sidReg ⋆ region outSidLenPtr 8 ⋆ region pBuf 71 ⋆ region (pBuf + 71#64) 1 ⋆ R)
                (m := mZero) (by framecalc using hBuf72)
              dsimp only [chpParseChCoreSpec]; rw [ite_eq_right hlt]
              refine ⟨body, Eq ((hs.toBytes.drop 2232).At (hsPtr + 2232#64)) ⋆
                Eq ((hs.toBytes.take 2200).At hsPtr) ⋆ region (pBuf + 71#64) 1 ⋆ R, hbl, ?_⟩
              rw [hres]
              refine ⟨?_, hBr1 _, fun f0 f2 f3 m' hm' => ⟨rfl, f0, f2, f3, ?_⟩⟩
              · have hNotOr : ¬ (hsPtr + 2200#64 = 0#64 ∨ (!Option.isSome (some x)) = true) := by
                  simp [hPkNN]
                rw [ite_eq_right hNotOr]; dsimp only [sidReg] at hSp; framecalc using hSp
              · rw [ite_eq_right hPkNN, ite_eq_right hBufNN] at hm'; dsimp only at hm'
                have hRp := hs_repack_peer_pubkey hsPtr hs x hxL (m := m') (by framecalc using hm')
                cases op <;> (dsimp only at hRp ⊢; framecalc using hRp)
          obtain ⟨hs1, hhs1Eq, hCorePre⟩ := hCoreCall
          let sidPost : Mem 64 → Prop :=
            if outSidPtr = 0#64 then emp
            else Eq (sid.At outSidPtr) ⋆
              region (outSidPtr + BitVec.ofNat 64 sid.length) (32 - sid.length)
          let FPost : Mem 64 → Prop :=
            sidPost ⋆ cell (t := i64) outSidLenPtr (BitVec.ofNat 64 sid.length) ⋆ R
          have hhs1_hrr : hs1.hrr_received = hs.hrr_received := by rw [hhs1Eq]; cases ox <;> rfl
          have hhs1_cid : hs1.cipher_id = hs.cipher_id := by rw [hhs1Eq]; cases ox <;> rfl
          have hhs1_slen : hs1.legacy_session_id_len = hs.legacy_session_id_len := by
            rw [hhs1Eq]; cases ox <;> rfl
          have hhs1_sid : hs1.legacy_session_id = hs.legacy_session_id := by
            rw [hhs1Eq]; cases ox <;> rfl
          have hhs1_grp : hs1.selected_group = hs.selected_group := by
            rw [hhs1Eq]; cases ox <;> rfl
          refine ⟨fun r m2 => r = (cipher.setWidth 32, ()) ∧
              ∃ (f0 f2 f3 : BitVec 8),
                (Eq (hs1.At hsPtr) ⋆
                  (if outSidPtr = 0#64 then emp
                   else Eq (sid.At outSidPtr) ⋆
                     region (outSidPtr + BitVec.ofNat 64 sid.length) (32 - sid.length)) ⋆
                  cell64 outSidLenPtr (BitVec.ofNat 64 sid.length) ⋆
                  (match (motive := Option (List UInt8) →
                      Std.ExtHashMap (BitVec 64) UInt8 → Prop) op with
                   | some p => Eq (p.At pBuf) | none => region pBuf 65) ⋆
                  cell (t := i8) (pBuf + 65#64) f0 ⋆ cell (t := i8) (pBuf + 66#64) grpBits ⋆
                  cell (t := i8) (pBuf + 67#64) f2 ⋆ cell (t := i8) (pBuf + 68#64) f3 ⋆
                  cell (t := i8) (pBuf + 69#64) (if ox.isSome then 1#8 else 0#8) ⋆
                  cell (t := i8) (pBuf + 70#64) (if op.isSome then 1#8 else 0#8) ⋆
                  region (pBuf + 71#64) 1 ⋆ R) m2,
            fun g cs xs m_out => (X g cs xs ⋆ region pBuf 72) m_out,
            hCore _ mZero _ _ (by
              dsimp only [vals, Arg.val]; simp only [hSext0, BitVec.add_zero]; exact hCorePre),
            fun ⟨rc, ⟨⟩⟩ m2 ⟨hrc, f0, f2, f3, hm2⟩ => ?_, fun _ _ _ _ h => h⟩
          cases hrc
          have hF : (Eq (hs1.At hsPtr) ⋆
              (match (motive := Option (List UInt8) →
                  Std.ExtHashMap (BitVec 64) UInt8 → Prop) op with
               | some p => Eq (p.At pBuf) | none => region pBuf 65) ⋆
              cell (t := i8) (pBuf + 65#64) f0 ⋆ cell (t := i8) (pBuf + 66#64) grpBits ⋆
              cell (t := i8) (pBuf + 67#64) f2 ⋆ cell (t := i8) (pBuf + 68#64) f3 ⋆
              cell (t := i8) (pBuf + 69#64) (if ox.isSome then 1#8 else 0#8) ⋆
              cell (t := i8) (pBuf + 70#64) (if op.isSome then 1#8 else 0#8) ⋆
              region (pBuf + 71#64) 1 ⋆ sidPost ⋆
              cell (t := i64) outSidLenPtr (BitVec.ofNat 64 sid.length) ⋆ R) m2 := by
            cases op <;> (dsimp only [sidPost, cell64] at hm2 ⊢; framecalc using hm2)
          have mkReg72 : ∀ (hsX : SSL_HANDSHAKE) (mX : Mem 64),
              (Eq (hsX.At hsPtr) ⋆
                (match (motive := Option (List UInt8) →
                    Std.ExtHashMap (BitVec 64) UInt8 → Prop) op with
                 | some p => Eq (p.At pBuf) | none => region pBuf 65) ⋆
                cell (t := i8) (pBuf + 65#64) f0 ⋆ cell (t := i8) (pBuf + 66#64) grpBits ⋆
                cell (t := i8) (pBuf + 67#64) f2 ⋆ cell (t := i8) (pBuf + 68#64) f3 ⋆
                cell (t := i8) (pBuf + 69#64) (if ox.isSome then 1#8 else 0#8) ⋆
                cell (t := i8) (pBuf + 70#64) (if op.isSome then 1#8 else 0#8) ⋆
                region (pBuf + 71#64) 1 ⋆ sidPost ⋆
                cell (t := i64) outSidLenPtr (BitVec.ofNat 64 sid.length) ⋆ R) mX →
              (Eq (hsX.At hsPtr) ⋆ FPost ⋆ region pBuf 72) mX :=
            fun hsX mX hmX => ch_ctx_mk_reg72 hsPtr pBuf hsX f0 grpBits f2 f3 ox op hopLen
              (by dsimp only [FPost]; fperm hmX)
          -- Step 1: load `grp_bits` (`pBuf+66`), `has_x25519_ks` (`pBuf+69`),
          -- `has_p256_ks` (`pBuf+70`)!
          clear hm2
          let selGrp0 : BitVec 16 := if (grpBits &&& 2#8) ≠ 0#8 then 0x001d#16 else 0x0017#16
          let hLen0 : BitVec 8 := if cipher == 0x1302#16 then 48#8 else 32#8
          let kLen0 : BitVec 8 := if cipher == 0x1301#16 then 16#8 else 32#8
          let hsCh1 : SSL_HANDSHAKE :=
            ((((hs1.set_cipher_id cipher).set_hash_len hLen0).set_key_len
              kLen0).set_legacy_session_id_len
              (BitVec.ofNat 8 sid.length)).set_selected_group selGrp0
          let hsMid : SSL_HANDSHAKE := if hs.hrr_received ≠ 0#8 then hs1 else hsCh1
          have hFinQ := ch_ctx_fin_q_aux hsPtr outSidPtr outSidLenPtr hs hs1 hsMid cipher sid
            grpBits ox op R Q hhs1Eq rfl hQ
          have hL66 := loadVal_roLoadMem_of_mem (ro := ro.mem) (loadVal_cell (t := i8)
            (a := pBuf + 66#64) (v := grpBits) (by decide) (by fperm hF))
          have hL69 := loadVal_roLoadMem_of_mem (ro := ro.mem) (loadVal_cell (t := i8)
            (a := pBuf + 69#64) (v := if ox.isSome then 1#8 else 0#8) (by decide) (by fperm hF))
          have hL70 := loadVal_roLoadMem_of_mem (ro := ro.mem) (loadVal_cell (t := i8)
            (a := pBuf + 70#64) (v := if op.isSome then 1#8 else 0#8) (by decide) (by fperm hF))
          fsteps_straight
          refine step_jnz_false_ctx (by
            dsimp only [liftCmp, CmpOp.evalBits, Arg.val]; exact hPos) ?_
          fsteps_straight
          refine ⟨grpBits, by dsimp only [lift2, Arg.val]; simpa only [h66, roLoadMem] using hL66,
            ?_⟩
          fsteps_straight
          refine ⟨if ox.isSome then 1#8 else 0#8,
            by dsimp only [lift2, Arg.val]; simpa only [h69, roLoadMem] using hL69, ?_⟩
          fsteps_straight
          refine ⟨if op.isSome then 1#8 else 0#8,
            by dsimp only [lift2, Arg.val]; simpa only [h70, roLoadMem] using hL70, ?_⟩
          fsteps_straight
          refine join_group_ctx (as := [])
            (fun () mJ =>
              (hs.hrr_received ≠ 0#8 →
                ((cipher == hs.cipher_id) && (sid.length == hs.legacy_session_id_len.toNat) &&
                 (sid.length == 0 ||
                   (sid == (c0ArrToByteList hs.legacy_session_id).take sid.length))) = true) ∧
              (Eq (hsMid.At hsPtr) ⋆
                (match (motive := Option (List UInt8) →
                    Std.ExtHashMap (BitVec 64) UInt8 → Prop) op with
                 | some p => Eq (p.At pBuf) | none => region pBuf 65) ⋆
                cell (t := i8) (pBuf + 65#64) f0 ⋆ cell (t := i8) (pBuf + 66#64) grpBits ⋆
                cell (t := i8) (pBuf + 67#64) f2 ⋆ cell (t := i8) (pBuf + 68#64) f3 ⋆
                cell (t := i8) (pBuf + 69#64) (if ox.isSome then 1#8 else 0#8) ⋆
                cell (t := i8) (pBuf + 70#64) (if op.isSome then 1#8 else 0#8) ⋆
                region (pBuf + 71#64) 1 ⋆ sidPost ⋆
                cell (t := i64) outSidLenPtr (BitVec.ofNat 64 sid.length) ⋆ R) mJ) ?_ ?_
          · -- Shared tail: `if (hs->selected_group == 0x0017) { ... } else { ... }`!
            rintro _ ⟨⟩ mJ ⟨hOk, hmJ⟩
            have hQMid := hFinQ hOk
            by_cases hgrp : hsMid.selected_group = 0x0017#16
            · rw [hgrp, beq_self_eq_true, ite_eq_left rfl] at hQMid
              cases op with
              | some p =>
                simp only [Option.isSome, ↓reduceIte] at hmJ hQMid ⊢
                sym =>
                  fsteps
                  ftactic =>
                    exact finish_p256_copy ro Γ Ψ hMemcpy (by simp) (by simp)
                      hd (hopLen p rfl) (F := FPost)
                      (by dsimp only [FPost]; fperm hmJ) hQMid
              | none =>
                simp only [Option.isSome, Bool.false_eq_true, ↓reduceIte] at hmJ hQMid mkReg72 ⊢
                sym =>
                  fsteps
                  ftactic =>
                    exact stackalloc_exit (H := Eq (hsMid.At hsPtr) ⋆ FPost)
                      (mkReg72 hsMid mJ hmJ) hQMid
            · rw [beq_false_of_ne hgrp, ite_eq_right (by decide)] at hQMid
              cases ox <;>
                (simp only [Option.isSome, Bool.false_eq_true, ↓reduceIte]
                    at hmJ hQMid mkReg72 ⊢
                 sym =>
                  fsteps
                  ftactic =>
                    exact stackalloc_exit (H := Eq (hsMid.At hsPtr) ⋆ FPost)
                      (mkReg72 hsMid mJ hmJ) hQMid)
          · -- Entry: `if (hs->hrr_received != 0)` vs `else`!
            intro JsMid hJMid
            by_cases hhrr : hs.hrr_received ≠ 0#8
            · have hhrr1 : hs1.hrr_received ≠ 0#8 := hhs1_hrr ▸ hhrr
              have hMid1 : hsMid = hs1 := by simp [hsMid, hhrr]
              have hErr47 : ((cipher == hs.cipher_id) &&
                  (sid.length == hs.legacy_session_id_len.toNat) &&
                  (sid.length == 0 ||
                    (sid == (c0ArrToByteList hs.legacy_session_id).take sid.length))) =
                  false →
                  ∀ m', (Eq (hs1.At hsPtr) ⋆ FPost) m' → Q (-47#32, ()) m' := by
                intro hF47 m' hm'
                have hUp : chCtxUpdate hs cipher sid grpBits ox op = (-47#32, hs1) := by
                  unfold chCtxUpdate; rw [ite_eq_left hhrr]; dsimp only
                  rw [hF47]; simp only [Bool.not_false, ↓reduceIte]
                  cases ox <;> exact congrArg ((-47#32, ·)) hhs1Eq.symm
                rw [hUp] at hQ
                exact hQ m' (by dsimp only [FPost, sidPost, cell64] at hm' ⊢; framecalc using hm')
              by_cases hcid : cipher = hs.cipher_id
              · have hcid1 : cipher = hs1.cipher_id := hhs1_cid ▸ hcid
                by_cases hslen : sid.length = hs.legacy_session_id_len.toNat
                · have hslen1 : sid.length = hs1.legacy_session_id_len.toNat := hhs1_slen ▸ hslen
                  by_cases hs0 : sid.length = 0
                  · have hOk : ((cipher == hs.cipher_id) &&
                        (sid.length == hs.legacy_session_id_len.toNat) &&
                        (sid.length == 0 ||
                          (sid == (c0ArrToByteList hs.legacy_session_id).take
                            sid.length))) = true := by
                      rw [beq_iff_eq.mpr hcid, beq_iff_eq.mpr hslen, beq_iff_eq.mpr hs0]; rfl
                    sym =>
                      fsteps_nogrp
                      tactic => exact hJMid () m2 ⟨fun _ => hOk, hMid1 ▸ hF⟩
                  · have hSidPos : 0 < sid.length := Nat.pos_of_ne_zero hs0
                    have hOutSidNN : outSidPtr ≠ 0#64 := hSidNN hhrr hSidPos
                    have hMemeqPre : bsslCtMemeqSpec ro
                        (outSidPtr, hsPtr + 2280#64, BitVec.ofNat 64 sid.length, ()) m2
                        (fun r m' => r = (if sid = (c0ArrToByteList
                            hs.legacy_session_id).take sid.length then 1#64 else 0#64, ())
                          ∧ m' = m2)
                        (fun g cs xs m_out => (X g cs xs ⋆ region pBuf 72) m_out) := by
                      let refSid := (c0ArrToByteList hs.legacy_session_id).take sid.length
                      have hrefL : refSid.length = sid.length :=
                        List.length_take_of_le (by rw [c0ArrToByteList_length]; omega)
                      have hSn : (BitVec.ofNat 64 sid.length).toNat = sid.length := by
                        simp [Nat.mod_eq_of_lt (by omega : sid.length < 2 ^ 64)]
                      have hbrA : BytesReadable ro m2 outSidPtr sid := by
                        have hFsid := hF
                        dsimp only [sidPost] at hFsid; rw [ite_eq_right hOutSidNN] at hFsid
                        exact Or.inl ⟨_, by fperm hFsid⟩
                      have hbrB : BytesReadable ro m2 (hsPtr + 2280#64) refSid := by
                        have hf := sep_slice_focus hsPtr hs1.toBytes 2752 2280 sid.length
                          _ m2 (SSL_HANDSHAKE.toBytes_length hs1) (by omega) (by decide)
                          (by framecalc using hF)
                        have htk : (hs1.toBytes.drop 2280).take sid.length = refSid := by
                          have h2 : List.take sid.length (List.drop 2280 hs1.toBytes) =
                              List.take sid.length
                                (List.take 32 (List.drop 2280 hs1.toBytes)) := by
                            rw [List.take_take, Nat.min_eq_left hSidLe]
                          rw [h2, SSL_HANDSHAKE.slice_legacy_session_id hs1, hhs1_sid]; rfl
                        rw [htk] at hf; exact Or.inl ⟨_, hf⟩
                      exact ⟨sid, refSid, by rw [hSn], by rw [hSn, hrefL], hbrA, hbrB, ⟨rfl, rfl⟩⟩
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine ⟨fun r m' => r = (if sid = (c0ArrToByteList
                              hs.legacy_session_id).take sid.length then 1#64 else 0#64, ())
                              ∧ m' = m2,
                          fun g cs xs m_out => (X g cs xs ⋆ region pBuf 72) m_out,
                          hMemeq _ m2 _ _ (by
                            dsimp only [vals, Arg.val]
                            simp only [hSext0, BitVec.add_zero]; exact hMemeqPre),
                          fun ⟨mr, ⟨⟩⟩ m3 ⟨hmr, hm3⟩ => ?_, fun _ _ _ _ h => h⟩
                        cases hm3
                        by_cases hmeq :
                            sid = (c0ArrToByteList hs.legacy_session_id).take sid.length
                        · rw [ite_eq_left hmeq] at hmr; cases hmr
                          have hOk : ((cipher == hs.cipher_id) &&
                              (sid.length == hs.legacy_session_id_len.toNat) &&
                              (sid.length == 0 ||
                                (sid == (c0ArrToByteList hs.legacy_session_id).take
                                  sid.length))) = true := by
                            rw [beq_iff_eq.mpr hcid, beq_iff_eq.mpr hslen,
                              beq_iff_eq.mpr hmeq]; simp
                          sym =>
                            fsteps_nogrp
                            tactic => exact hJMid () m2 ⟨fun _ => hOk, hMid1 ▸ hF⟩
                        · rw [ite_eq_right hmeq] at hmr; cases hmr
                          have hF47 : ((cipher == hs.cipher_id) &&
                              (sid.length == hs.legacy_session_id_len.toNat) &&
                              (sid.length == 0 ||
                                (sid == (c0ArrToByteList hs.legacy_session_id).take
                                  sid.length))) = false := by
                            rw [beq_false_of_ne hs0, beq_false_of_ne hmeq]; simp
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              exact stackalloc_exit (H := Eq (hs1.At hsPtr) ⋆ FPost)
                                (mkReg72 hs1 m2 hF) (hErr47 hF47)
                · have hslen1 : sid.length ≠ hs1.legacy_session_id_len.toNat := hhs1_slen ▸ hslen
                  have hF47 : ((cipher == hs.cipher_id) &&
                      (sid.length == hs.legacy_session_id_len.toNat) &&
                      (sid.length == 0 ||
                        (sid == (c0ArrToByteList hs.legacy_session_id).take
                          sid.length))) = false := by
                    rw [beq_false_of_ne hslen]; simp
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      exact stackalloc_exit (H := Eq (hs1.At hsPtr) ⋆ FPost)
                        (mkReg72 hs1 m2 hF) (hErr47 hF47)
              · have hcid1 : cipher ≠ hs1.cipher_id := hhs1_cid ▸ hcid
                have hF47 : ((cipher == hs.cipher_id) &&
                    (sid.length == hs.legacy_session_id_len.toNat) &&
                    (sid.length == 0 ||
                      (sid == (c0ArrToByteList hs.legacy_session_id).take
                        sid.length))) = false := by
                  rw [beq_false_of_ne hcid]; simp
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    exact stackalloc_exit (H := Eq (hs1.At hsPtr) ⋆ FPost)
                      (mkReg72 hs1 m2 hF) (hErr47 hF47)
            · -- CH1 (`hs.hrr_received = 0`): write 5 header fields and jump to `JsMid ()`!
              have hhrr0 : hs.hrr_received = 0#8 := Classical.not_not.mp hhrr
              have hhrr1 : hs1.hrr_received = 0#8 := hhs1_hrr ▸ hhrr0
              have hMid2 : hsMid = hsCh1 := by simp [hsMid, hhrr]
              have hTruncSid : BitVec.setWidth 8 (BitVec.ofNat 64 sid.length) =
                  BitVec.ofNat 8 sid.length := by
                apply BitVec.eq_of_toNat_eq
                simp [Nat.mod_eq_of_lt (by omega : sid.length < 256)]
              by_cases hgb : (grpBits &&& 2#8) ≠ 0#8
              · have hgb32 : (BitVec.setWidth 32 grpBits &&& 2#32) ≠ 0#32 :=
                  (bv8_and2_zext32_ne grpBits).mpr hgb
                rcases hCidOpts with rfl | rfl | rfl <;>
                  (sym =>
                    fsteps
                    tactic =>
                      refine hJMid () _ ⟨fun h => absurd h hhrr, ?_⟩
                      rw [hMid2]; dsimp only [hsCh1, hLen0, kLen0, selGrp0]
                      simp only [hgb, not_false_eq_true, ↓reduceIte]
                      cases op <;> framecalc)
              · have hgb32 : (BitVec.setWidth 32 grpBits &&& 2#32) = 0#32 :=
                  Classical.not_not.mp fun h => hgb ((bv8_and2_zext32_ne grpBits).mp h)
                rcases hCidOpts with rfl | rfl | rfl <;>
                  (sym =>
                    fsteps
                    tactic =>
                      refine hJMid () _ ⟨fun h => absurd h hhrr, ?_⟩
                      rw [hMid2]; dsimp only [hsCh1, hLen0, kLen0, selGrp0]
                      simp only [hgb, ↓reduceIte]
                      cases op <;> framecalc)

#assert_std3 bssl_parse_tls13_ch_ctx_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server
