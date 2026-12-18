/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Ref.Rfc8446
public import LeanQbe.T.Examples.BoringSsl.Ref.PskMtls
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13PskMtls
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13PskMtls
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Both.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls.Helpers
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
# FrameCalc V2.9 WP Proof of `bssl_tls13_build_ch_psk_ext`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.Crypto LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Ref.Rfc8446
open LeanQbe.T.Examples.BoringSsl.Ref.PskMtls
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13PskMtls
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13PskMtls
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Both
open scoped LeanQbe.T.FC

/-! ## 1. Buffer-Overwrite, Append, & Disjointness Helpers -/

private theorem ch_buf_merge_reg {chBuf curLen chCap : BitVec 64} {ch : List UInt8}
    {F : Mem 64 → Prop} {m : Mem 64} (hl : ch.length = curLen.toNat)
    (hle : curLen.toNat ≤ chCap.toNat)
    (hm : (Eq (ch.At chBuf) ⋆ region (chBuf + curLen) (chCap.toNat - curLen.toNat) ⋆ F) m) :
    (region chBuf chCap.toNat ⋆ F) m := by
  have hcurEq : curLen = BitVec.ofNat 64 curLen.toNat := by
    apply BitVec.eq_of_toNat_eq; simp
  have hsp : region chBuf chCap.toNat =
      (region chBuf curLen.toNat ⋆ region (chBuf + curLen) (chCap.toNat - curLen.toNat)) := by
    have h0 := RegionBytes.region_split_eq (a := chBuf) (n := chCap.toNat) (n1 := curLen.toNat)
      (n2 := chCap.toNat - curLen.toNat) (by omega) (by have := chCap.isLt; omega)
    rwa [← hcurEq] at h0
  have h1 := bytes_At_to_region hl (by fperm hm : (Eq (ch.At chBuf) ⋆ _) m)
  rw [hsp]; fperm h1

private theorem ch_buf_disj_ro {ro : RoState} {chBuf len1 len2 chCap : BitVec 64}
    {ch1 ch2 : List UInt8} {m0 m1 m_rest : Mem 64}
    (hdisj0 : m0.inter ro.mem = ∅) (hl1 : ch1.length = len1.toNat)
    (hle1 : len1.toNat ≤ chCap.toNat) (hl2 : ch2.length = len2.toNat)
    (hle2 : len2.toNat ≤ chCap.toNat)
    (hm0 : (Eq (ch1.At chBuf) ⋆ region (chBuf + len1) (chCap.toNat - len1.toNat) ⋆ Eq m_rest) m0)
    (hm1 : (Eq (ch2.At chBuf) ⋆ region (chBuf + len2) (chCap.toNat - len2.toNat) ⋆ Eq m_rest) m1) :
    m1.inter ro.mem = ∅ := by
  have hreg0 := ch_buf_merge_reg hl1 hle1 hm0
  have hreg1 := ch_buf_merge_reg hl2 hle2 hm1
  have hroCap := region_inter_ro_of_mem_disj hdisj0 hreg0
  rcases sep_iff.mp hreg0 with ⟨_, _, hu0, _, _, rfl⟩
  have hroRest : m_rest.inter ro.mem = ∅ :=
    Tls13Enc.mem_inter_empty_iff.mpr fun k hk =>
      Tls13Enc.mem_inter_empty_iff.mp hdisj0 k (hu0 ▸ mem_union_iff.mpr (Or.inr hk))
  exact inter_ro_empty_of_sep hroRest (by fperm hreg1) hroCap

private theorem ch_overwrite_focus {base : BitVec 64} {bs : List UInt8} {off k : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} (hfit : off + k ≤ bs.length) (hmax : bs.length < 2 ^ 64)
    (hm : (Eq (bs.At base) ⋆ F) m) :
    (region (base + BitVec.ofNat 64 off) k ⋆
      (Eq ((bs.take off).At base) ⋆
        Eq ((bs.drop (off + k)).At (base + BitVec.ofNat 64 (off + k))) ⋆ F)) m := by
  have hf := bytes_slice_focus (p := base) (bs := bs) (len := bs.length) (off := off) (n := k)
    rfl hfit hmax hm
  have htl : ((bs.drop off).take k).length = k :=
    List.length_take_of_le (by rw [List.length_drop]; omega)
  have h1 := bytes_At_to_region htl hf
  have hadd : base + BitVec.ofNat 64 off + BitVec.ofNat 64 k =
      base + BitVec.ofNat 64 (off + k) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hadd] at h1; fperm h1

private theorem ch_overwrite_repack {base : BitVec 64} {bs seg : List UInt8} {off k : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} (hfit : off + k ≤ bs.length) (hmax : bs.length < 2 ^ 64)
    (hsegL : seg.length = k)
    (hm : (Eq (seg.At (base + BitVec.ofNat 64 off)) ⋆
      (Eq ((bs.take off).At base) ⋆
        Eq ((bs.drop (off + k)).At (base + BitVec.ofNat 64 (off + k))) ⋆ F)) m) :
    let bs' := bs.take off ++ seg ++ bs.drop (off + k)
    bs'.length = bs.length ∧ (Eq (bs'.At base) ⋆ F) m := by
  intro bs'
  have htkL : (bs.take off).length = off := List.length_take_of_le (by omega)
  have hlen : bs'.length = bs.length := by
    dsimp only [bs']; simp only [List.length_append, htkL, hsegL, List.length_drop]; omega
  refine ⟨hlen, ?_⟩
  have hAt : Eq (bs'.At base) =
      (Eq ((bs.take off).At base) ⋆ Eq (seg.At (base + BitVec.ofNat 64 off)) ⋆
        Eq ((bs.drop (off + k)).At (base + BitVec.ofNat 64 (off + k)))) := by
    dsimp only [bs']
    have hlen1 : (bs.take off).length + (seg ++ bs.drop (off + k)).length ≤ 2 ^ 64 := by
      simp only [List.length_append, htkL, hsegL, List.length_drop]; omega
    have hlen2 : seg.length + (bs.drop (off + k)).length ≤ 2 ^ 64 := by
      simp only [hsegL, List.length_drop]; omega
    rw [List.append_assoc, Mem.At_append_sep _ _ base hlen1, htkL,
      Mem.At_append_sep _ _ (base + BitVec.ofNat 64 off) hlen2, hsegL, BitVec.add_assoc,
      show BitVec.ofNat 64 off + BitVec.ofNat 64 k = BitVec.ofNat 64 (off + k) by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega,
      sep_assoc]
  rw [hAt]; fperm hm

private theorem ch_append_split {base : BitVec 64} {bs : List UInt8} {cur rem k : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} (_hl : bs.length = cur) (hk : k ≤ rem)
    (hcap : cur + rem < 2 ^ 64)
    (hm : (Eq (bs.At base) ⋆ region (base + BitVec.ofNat 64 cur) rem ⋆ F) m) :
    (region (base + BitVec.ofNat 64 cur) k ⋆
      (Eq (bs.At base) ⋆ region (base + BitVec.ofNat 64 (cur + k)) (rem - k) ⋆ F)) m := by
  have hsp : region (base + BitVec.ofNat 64 cur) rem =
      (region (base + BitVec.ofNat 64 cur) k ⋆
        region (base + BitVec.ofNat 64 (cur + k)) (rem - k)) := by
    have h1 := RegionBytes.region_split_eq (a := base + BitVec.ofNat 64 cur) (n := rem)
      (n1 := k) (n2 := rem - k) (by omega) (by omega)
    rw [BitVec.add_assoc,
      show BitVec.ofNat 64 cur + BitVec.ofNat 64 k = BitVec.ofNat 64 (cur + k) by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega] at h1
    exact h1
  rw [hsp] at hm; fperm hm

private theorem ch_append_repack {base : BitVec 64} {bs ext : List UInt8} {cur rem k : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} (hl : bs.length = cur) (hextL : ext.length = k)
    (hcap : cur + k < 2 ^ 64)
    (hm : (Eq (ext.At (base + BitVec.ofNat 64 cur)) ⋆
      (Eq (bs.At base) ⋆ region (base + BitVec.ofNat 64 (cur + k)) (rem - k) ⋆ F)) m) :
    (bs ++ ext).length = cur + k ∧
    (Eq ((bs ++ ext).At base) ⋆ region (base + BitVec.ofNat 64 (cur + k)) (rem - k) ⋆ F) m := by
  refine ⟨by rw [List.length_append, hl, hextL], ?_⟩
  have hAt : Eq ((bs ++ ext).At base) =
      (Eq (bs.At base) ⋆ Eq (ext.At (base + BitVec.ofNat 64 cur))) := by
    rw [Mem.At_append_sep _ _ base (by rw [hl, hextL]; omega), hl]
  rw [hAt]; fperm hm

private theorem call_ch_overwrite_u24 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {base : BitVec 64} {bs : List UInt8} {off : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} {ap av : Arg Val i64} {k : Tup Val [] → Expr Val Cont rs}
    (hW24 : Γ.Has "pm_write_u24" pmWriteU24Spec)
    (hfit : off + 3 ≤ bs.length) (hmax : bs.length < 2 ^ 64)
    (hap : ap.val = base + BitVec.ofNat 64 off)
    (hm : (Eq (bs.At base) ⋆ F) m)
    (hk : ∀ (bs' : List UInt8) (m' : Mem 64), bs'.length = bs.length → (Eq (bs'.At base) ⋆ F) m' →
      wpRoInd ro Γ Ψ Q X (k ()) m') :
    wpRoInd ro Γ Ψ Q X
      (.call "pm_write_u24" (as := [i64, i64]) (bs := []) (ap, av, ()) k) m := by
  refine FC.Head.head_wpRoInd_call rfl (hW24 _ _ _ _ ?_)
  dsimp only [pmWriteU24Spec, vals]; rw [hap]
  refine ⟨_, ch_overwrite_focus hfit hmax hm, fun m' hm' => ?_⟩
  obtain ⟨hl', hm'⟩ := ch_overwrite_repack hfit hmax
    (rfl : (pmWriteU24Bytes av.val).length = 3) hm'
  exact hk _ m' hl' hm'

private theorem call_ch_overwrite_u16 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {base : BitVec 64} {bs : List UInt8} {off : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} {ap : Arg Val i64} {av : Arg Val i16}
    {k : Tup Val [] → Expr Val Cont rs}
    (hW16 : Γ.Has "pm_write_u16" pmWriteU16Spec)
    (hfit : off + 2 ≤ bs.length) (hmax : bs.length < 2 ^ 64)
    (hap : ap.val = base + BitVec.ofNat 64 off)
    (hm : (Eq (bs.At base) ⋆ F) m)
    (hk : ∀ (bs' : List UInt8) (m' : Mem 64), bs'.length = bs.length → (Eq (bs'.At base) ⋆ F) m' →
      wpRoInd ro Γ Ψ Q X (k ()) m') :
    wpRoInd ro Γ Ψ Q X
      (.call "pm_write_u16" (as := [i64, i16]) (bs := []) (ap, av, ()) k) m := by
  refine FC.Head.head_wpRoInd_call rfl (hW16 _ _ _ _ ?_)
  dsimp only [pmWriteU16Spec, vals]; rw [hap]
  refine ⟨_, ch_overwrite_focus hfit hmax hm, fun m' hm' => ?_⟩
  obtain ⟨hl', hm'⟩ := ch_overwrite_repack hfit hmax
    (rfl : (pmWriteU16Bytes av.val).length = 2) hm'
  exact hk _ m' hl' hm'

private theorem call_ch_append_u16 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {base : BitVec 64} {bs : List UInt8} {cur rem : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} {ap : Arg Val i64} {av : Arg Val i16}
    {k : Tup Val [] → Expr Val Cont rs}
    (hW16 : Γ.Has "pm_write_u16" pmWriteU16Spec)
    (hl : bs.length = cur) (hrem : 2 ≤ rem) (hcap : cur + rem < 2 ^ 64)
    (hap : ap.val = base + BitVec.ofNat 64 cur)
    (hm : (Eq (bs.At base) ⋆ region (base + BitVec.ofNat 64 cur) rem ⋆ F) m)
    (hk : ∀ (bs' : List UInt8) (m' : Mem 64), bs'.length = cur + 2 →
      (Eq (bs'.At base) ⋆ region (base + BitVec.ofNat 64 (cur + 2)) (rem - 2) ⋆ F) m' →
      wpRoInd ro Γ Ψ Q X (k ()) m') :
    wpRoInd ro Γ Ψ Q X
      (.call "pm_write_u16" (as := [i64, i16]) (bs := []) (ap, av, ()) k) m := by
  refine FC.Head.head_wpRoInd_call rfl (hW16 _ _ _ _ ?_)
  dsimp only [pmWriteU16Spec, vals]; rw [hap]
  refine ⟨_, ch_append_split hl hrem hcap hm, fun m' hm' => ?_⟩
  obtain ⟨hl', hm'⟩ := ch_append_repack hl (k := 2) (rfl : (pmWriteU16Bytes av.val).length = 2)
    (by omega) hm'
  exact hk _ m' hl' hm'

private theorem call_ch_append_u32 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {base : BitVec 64} {bs : List UInt8} {cur rem : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} {ap : Arg Val i64} {av : Arg Val i32}
    {k : Tup Val [] → Expr Val Cont rs}
    (hW32 : Γ.Has "pm_write_u32" pmWriteU32Spec)
    (hl : bs.length = cur) (hrem : 4 ≤ rem) (hcap : cur + rem < 2 ^ 64)
    (hap : ap.val = base + BitVec.ofNat 64 cur)
    (hm : (Eq (bs.At base) ⋆ region (base + BitVec.ofNat 64 cur) rem ⋆ F) m)
    (hk : ∀ (bs' : List UInt8) (m' : Mem 64), bs'.length = cur + 4 →
      (Eq (bs'.At base) ⋆ region (base + BitVec.ofNat 64 (cur + 4)) (rem - 4) ⋆ F) m' →
      wpRoInd ro Γ Ψ Q X (k ()) m') :
    wpRoInd ro Γ Ψ Q X
      (.call "pm_write_u32" (as := [i64, i32]) (bs := []) (ap, av, ()) k) m := by
  refine FC.Head.head_wpRoInd_call rfl (hW32 _ _ _ _ ?_)
  dsimp only [pmWriteU32Spec, vals]; rw [hap]
  refine ⟨_, ch_append_split hl hrem hcap hm, fun m' hm' => ?_⟩
  obtain ⟨hl', hm'⟩ := ch_append_repack hl (k := 4) (rfl : (pmWriteU32Bytes av.val).length = 4)
    (by omega) hm'
  exact hk _ m' hl' hm'

private theorem call_ch_append_memcpy {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {base srcPtr : BitVec 64} {bs srcBs : List UInt8} {cur rem n : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} {ad as_ an : Arg Val i64}
    {k : Tup Val [] → Expr Val Cont rs}
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hl : bs.length = cur) (hsrcL : srcBs.length = n) (hrem : n ≤ rem) (hcap : cur + rem < 2 ^ 64)
    (had : ad.val = base + BitVec.ofNat 64 cur) (has : as_.val = srcPtr) (han : an.val.toNat = n)
    (hm : (Eq (bs.At base) ⋆ region (base + BitVec.ofNat 64 cur) rem ⋆ F) m)
    (hsrcF : ∀ mr, F mr → ∃ R', (Eq (srcBs.At srcPtr) ⋆ R') mr)
    (hk : ∀ (bs' : List UInt8) (m' : Mem 64), bs'.length = cur + n →
      (Eq (bs'.At base) ⋆ region (base + BitVec.ofNat 64 (cur + n)) (rem - n) ⋆ F) m' →
      wpRoInd ro Γ Ψ Q X (k ()) m') :
    wpRoInd ro Γ Ψ Q X
      (.call "bssl_memcpy_u8" (as := [i64, i64, i64]) (bs := []) (ad, as_, an, ()) k) m := by
  refine FC.Head.head_wpRoInd_call rfl (hMemcpy _ _ _ _ ?_)
  dsimp only [bsslMemcpyU8Spec, vals]; right; right
  rw [had, has, han]
  refine ⟨srcBs, Eq (bs.At base) ⋆ region (base + BitVec.ofNat 64 (cur + n)) (rem - n) ⋆ F,
    hsrcL, ch_append_split hl hrem hcap hm, Or.inl fun mr hmr => ?_, fun m' hm' => ?_⟩
  · rcases sep_iff.mp (by fperm hmr :
      ((Eq (bs.At base) ⋆ region (base + BitVec.ofNat 64 (cur + n)) (rem - n)) ⋆ F) mr) with
      ⟨mA, mF, hu, hd, _, hF⟩
    obtain ⟨R', hR'⟩ := hsrcF mF hF
    have h1 : (Eq mA ⋆ (Eq (srcBs.At srcPtr) ⋆ R')) mr := sep_iff.mpr ⟨mA, mF, hu, hd, rfl, hR'⟩
    exact ⟨Eq mA ⋆ R', by fperm h1⟩
  · obtain ⟨hl', hm'⟩ := ch_append_repack hl hsrcL (by omega) hm'
    exact hk _ m' hl' hm'

private theorem priorTrFrame_to_pre {ro : RoState} {R F : Mem 64 → Prop} {priorTrPtr : BitVec 64}
    {c : Tls13Cipher} {priorMsgs : List UInt8} {m : Mem 64}
    (hfr : PriorTranscriptFramePre ro R priorTrPtr c priorMsgs)
    (hm : (F ⋆ R) m) : PriorTranscriptPre ro m priorTrPtr c priorMsgs := by
  rcases hfr with h0 | ⟨hnz, tr, bt, cid?, hRtr, hst, hcase⟩
  · exact Or.inl h0
  · right; refine ⟨hnz, tr, bt, cid?, ?_⟩
    rcases sep_iff.mp hm with ⟨mF, mR, hu, hd, _, hR⟩
    obtain ⟨R_tr, htr⟩ := hRtr mR hR
    have h1 : (Eq mF ⋆ (Eq (tr.At priorTrPtr) ⋆ R_tr)) m := sep_iff.mpr ⟨mF, mR, hu, hd, rfl, htr⟩
    exact ⟨Eq mF ⋆ R_tr, by fperm h1, hst, hcase⟩

private theorem bv64_add_ofNat_eq {p a : BitVec 64} {k : Nat} :
    p + a + BitVec.ofNat 64 k = p + BitVec.ofNat 64 (a.toNat + k) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-! ## 2. Phase 3 Helper: Stackalloc Binder, Compute Binder, Append, Memzero, Finish -/

set_option maxHeartbeats 600000 in
private theorem build_ch_psk_bind_and_finish_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    (hNullRo : (0#64 : BitVec 64) ∈ ro.mem)
    (hW16 : Γ.Has "pm_write_u16" pmWriteU16Spec)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hBinder : Γ.Has "bssl_tls13_compute_psk_binder" (bsslTls13ComputePskBinderSpec ro))
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    {priorTrPtr sessPtr chBuf chLenPtr curLen chCap truncBv hlenBv
      oldBodyBv extsOffBv oldExtsBv bindersListLenBv : BitVec 64}
    {sess : BSSL_SSL_SESSION} {c : Tls13Cipher} {priorMsgs ch8 : List UInt8}
    {R : Mem 64 → Prop} {m8 m_rest : Mem 64} {Q : Post [i32]} {X : XPost}
    (hsessNz : sessPtr ≠ 0#64) (hchNz : chBuf ≠ 0#64)
    (hcid : cipherIdToCipher? sess.cipher_id = some c)
    (hsecEq : sess.secret_len.toNat = c.hash.digestLen)
    (hhlenBv : hlenBv = BitVec.ofNat 64 c.hash.digestLen)
    (hdisj8 : m8.inter ro.mem = ∅)
    (htruncGe4 : 4 ≤ truncBv.toNat)
    (hch8L : ch8.length = truncBv.toNat)
    (htruncFit : truncBv.toNat + 3 + c.hash.digestLen ≤ chCap.toNat)
    (_hcapMax : chCap.toNat < 2 ^ 64)
    (hmaxHash : priorMsgs.length + truncBv.toNat < maxHashMsgBytes c.hash)
    (hPriorFr : PriorTranscriptFramePre ro R priorTrPtr c priorMsgs)
    (hm8 : (Eq (ch8.At chBuf) ⋆
      region (chBuf + BitVec.ofNat 64 truncBv.toNat) (chCap.toNat - truncBv.toNat) ⋆
      Eq m_rest) m8)
    (hm0_R : (Eq (sess.At sessPtr) ⋆ cell64 chLenPtr curLen ⋆ R) m_rest)
    (hQ : ∀ (newLen : BitVec 64) (ch11 : List UInt8) (m' : Mem 64),
      newLen.toNat = truncBv.toNat + 3 + c.hash.digestLen →
      ch11.length = newLen.toNat →
      (Eq (sess.At sessPtr) ⋆ cell64 chLenPtr newLen ⋆
        Eq (ch11.At chBuf) ⋆ region (chBuf + newLen) (chCap.toNat - newLen.toNat) ⋆ R) m' →
      Q (1#32, ()) m') :
    wpRoInd ro Γ Ψ Q X
      (.stackalloc 48 1 (ts := [i32]) (fun pB dB =>
        .store (t := i64) (Arg.imm 0#64) (Arg.var pB)
      (.let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var pB, Arg.imm 8#64, ()) } fun s1 =>
         .store (t := i64) (Arg.imm 0#64) (Arg.var s1.fst)
      (.let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var pB, Arg.imm 16#64, ()) } fun s2 =>
          .store (t := i64) (Arg.imm 0#64) (Arg.var s2.fst)
      (.let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var pB, Arg.imm 24#64, ()) } fun s3 =>
           .store (t := i64) (Arg.imm 0#64) (Arg.var s3.fst)
      (.let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var pB, Arg.imm 32#64, ()) } fun s4 =>
            .store (t := i64) (Arg.imm 0#64) (Arg.var s4.fst)
      (.let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var pB, Arg.imm 40#64, ()) } fun s5 =>
             .store (t := i64) (Arg.imm 0#64) (Arg.var s5.fst)
             (.stackalloc 8 8 (ts := [i32]) (fun pBl dBl =>
               .store (t := i64) (Arg.imm 0#64) (Arg.var pBl)
      (.let_ { sig := [i32], code := OpCode.sext 32 64,
               args := (Arg.imm (0 : Val i32), ()) } fun z0 =>
      .let_ { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var pB, Arg.var z0.fst, ()) } fun pb0 =>
      .call "bssl_tls13_compute_psk_binder" (as := [i64, i64, i64, i64, i64, i64]) (bs := [i32])
        (Arg.var priorTrPtr, Arg.var sessPtr, Arg.var chBuf,
         Arg.var truncBv, Arg.var pb0.fst, Arg.var pBl, ())
        fun ok =>
                .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
      .let_ { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var chBuf, Arg.imm 1#64, ()) } fun r1 =>
      .call "pm_write_u24" (as := [i64, i64])
        (bs := []) (Arg.var r1.fst, Arg.var oldBodyBv, ()) fun _ =>
      .let_ { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var chBuf, Arg.var extsOffBv, ()) } fun r2 =>
      .let_ { sig := [i64], code := OpCode.trunc 64 16, args := (Arg.var oldExtsBv, ()) } fun r3 =>
      .call "pm_write_u16" (as := [i64, i16])
        (bs := []) (Arg.var r2.fst, Arg.var r3.fst, ()) fun _ =>
      .let_ { sig := [i32], code := OpCode.sext 32 64,
              args := (Arg.imm (0 : Val i32), ()) } fun r4 =>
      .let_ { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var pB, Arg.var r4.fst, ()) } fun r5 =>
      .call "bssl_memzero_u8" (as := [i64, i64])
        (bs := []) (Arg.var r5.fst, Arg.imm 48#64, ()) fun _ =>
                  .jump dBl (Arg.imm 0#32, ())) Blocks.nil) fun Jfail =>
      .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
              args := (Arg.var ok.fst, Arg.imm 1#32, ()) } fun c1 =>
                .jnz (Arg.var c1.fst) (.jump Jfail.fst ())
                  (.load i64 (Arg.var pBl) fun ldBl =>
      .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
              args := (Arg.var ldBl, Arg.var hlenBv, ()) } fun c2 =>
                   .jnz (Arg.var c2.fst) (.jump Jfail.fst ())
      (.let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var chBuf, Arg.var truncBv, ()) } fun w1 =>
      .let_ { sig := [i64], code := OpCode.trunc 64 16,
              args := (Arg.var bindersListLenBv, ()) } fun w2 =>
      .call "pm_write_u16" (as := [i64, i16])
        (bs := []) (Arg.var w1.fst, Arg.var w2.fst, ()) fun _ =>
      .let_ { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var truncBv, Arg.imm 2#64, ()) } fun w3 =>
      .let_ { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var chBuf, Arg.var w3.fst, ()) } fun w4 =>
      .let_ { sig := [i64], code := OpCode.trunc 64 8, args := (Arg.var hlenBv, ()) } fun w5 =>
                      .store (t := i8) (Arg.var w5.fst) (Arg.var w4.fst)
      (.let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var chBuf, Arg.var truncBv, ()) } fun w6 =>
      .let_ { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var w6.fst, Arg.imm 3#64, ()) } fun w7 =>
      .let_ { sig := [i32], code := OpCode.sext 32 64,
              args := (Arg.imm (0 : Val i32), ()) } fun w8 =>
      .let_ { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var pB, Arg.var w8.fst, ()) } fun w9 =>
      .call "bssl_memcpy_u8" (as := [i64, i64, i64])
        (bs := []) (Arg.var w7.fst, Arg.var w9.fst, Arg.var hlenBv, ()) fun _ =>
      .let_ { sig := [i32], code := OpCode.sext 32 64,
              args := (Arg.imm (0 : Val i32), ()) } fun w10 =>
      .let_ { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var pB, Arg.var w10.fst, ()) } fun w11 =>
      .call "bssl_memzero_u8" (as := [i64, i64])
        (bs := []) (Arg.var w11.fst, Arg.imm 48#64, ()) fun _ =>
      .let_ { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var truncBv, Arg.imm 3#64, ()) } fun w12 =>
      .let_ { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var w12.fst, Arg.var hlenBv, ()) } fun w13 =>
                       .store (t := i64) (Arg.var w13.fst) (Arg.var chLenPtr)
                       (.jump dBl (Arg.imm 1#32, ())))))))
               (fun r => .jump dB (Arg.var r.fst, ())))))))))
        (fun r => .ret (Arg.var r.fst, ()))) m8 := by
  subst hhlenBv
  let hlen := c.hash.digestLen
  let truncLen := truncBv.toNat
  have hdlTo : (BitVec.ofNat 64 hlen).toNat = hlen := by
    dsimp only [hlen]; cases c.hash <;> decide
  have htruncBv : truncBv = BitVec.ofNat 64 truncLen := by
    apply BitVec.eq_of_toNat_eq; simp [truncLen]
  sym =>
    fsteps_nogrp; ftactic =>
      rename_i pB bsB _ hbsB hBRo _ _ dB hdB _ _ _ _ hb0 _ _ _ _ _ hb1 _ _
        _ _ _ hb2 _ _ _ _ _ hb3 _ _ _ _ _ hb4 _ _ mB5 pkB5 _ hb5 hmB5 hdisjB5
        pBl bsBl _ hbsBl hBlRo _ _ dBl hdBl mS hmS hdisjS
      have hpBNz : pB ≠ 0#64 := stackalloc_ne_null_of_nullRo hNullRo (by omega) hBRo
      have hpBlNz : pBl ≠ 0#64 := stackalloc_ne_null_of_nullRo hNullRo (by omega) hBlRo
      have hregB5 : (region pB 48 ⋆ Eq m8) mB5 := by
        dsimp only [bytes] at hmB5
        have h1 := bytes_At_to_region (by omega : pkB5.length = 48)
          (by fperm hmB5 : (Eq (pkB5.At pB) ⋆ _) mB5)
        fperm h1
      have hroB := region_inter_ro_of_mem_disj hdisjB5 hregB5
      have hroBl : ∀ ma, region pBl 8 ma → ma.inter ro.mem = ∅ := by
        rintro ma ⟨b, hb, rfl⟩; exact bytes_inter_ro_same_len hBlRo (by omega)
      have hmS_reg : (region pBl 8 ⋆ (region pB 48 ⋆ Eq m8)) mS := by
        dsimp only [bytes] at hmS
        have h1 := bytes_At_to_region (n := 8)
          (by decide : (Int.toBytes 8 (0#64).toInt).length = 8)
          (by fperm hmS : (Eq ((Int.toBytes 8 (0#64).toInt).At pBl) ⋆ _) mS)
        have h2 := sep_mono_r (fun _ heq => heq ▸ hregB5) h1
        fperm h2
      -- 10. compute_psk_binder
      refine FC.Head.head_wpRoInd_call rfl (hBinder _ _ _ _ ?_)
      dsimp only [bsslTls13ComputePskBinderSpec, withZeroOutLen, vals, Arg.val]
      rw [add_sext0, ite_eq_right hpBlNz]
      refine ⟨region pB 48 ⋆ Eq m8, hmS_reg, fun m9 hm9 => ?_⟩
      rw [ite_eq_right (by
        intro h; rcases h with h1 | h1 | h1 | h1 | h1
        · exact hsessNz h1
        · exact hchNz h1
        · omega
        · exact hpBNz h1
        · exact hpBlNz h1)]
      have hsp48 : region pB 48 =
          (region pB hlen ⋆ region (pB + BitVec.ofNat 64 hlen) (48 - hlen)) := by
        dsimp only [hlen]
        cases c.hash <;> exact RegionBytes.region_split_eq (by decide) (by decide)
      have hm9_m8 : (Eq (sess.At sessPtr) ⋆ region pB hlen ⋆ cell64 pBl 0#64 ⋆
          (region (pB + BitVec.ofNat 64 hlen) (48 - hlen) ⋆ Eq (ch8.At chBuf) ⋆
            region (chBuf + BitVec.ofNat 64 truncLen) (chCap.toNat - truncLen) ⋆
            cell64 chLenPtr curLen ⋆ R)) m9 := by
        have h1 := sep_mono_r (fun _ heq => heq ▸ hm8) (by fperm hm9 : (_ ⋆ Eq m8) m9)
        have h2 := sep_mono_r (fun _ heq => heq ▸ hm0_R) (by fperm h1 : (_ ⋆ Eq m_rest) m9)
        rw [hsp48] at h2; fperm h2
      have hdisj9 : m9.inter ro.mem = ∅ := by
        have h1 := cell64_eq_region_8 hm9
        rcases sep_iff.mp h1 with ⟨ma, mb, rfl, _, hA, hB⟩
        rcases sep_iff.mp hB with ⟨mb1, _, rfl, _, hB1, rfl⟩
        refine Tls13Enc.mem_inter_empty_iff.mpr fun k hk => ?_
        rcases mem_union_iff.mp hk with h1 | h2
        · exact Tls13Enc.mem_inter_empty_iff.mp (hroBl ma hA) k h1
        · rcases mem_union_iff.mp h2 with h2a | h2b
          · exact Tls13Enc.mem_inter_empty_iff.mp (hroB mb1 hB1) k h2a
          · exact Tls13Enc.mem_inter_empty_iff.mp hdisj8 k h2b
      refine ⟨sess, _, by fperm hm9_m8, ?_⟩
      rw [hcid]; dsimp only
      rw [ite_eq_right (by intro h; exact h hsecEq)]
      refine ⟨priorMsgs, ch8,
        region (pB + BitVec.ofNat 64 hlen) (48 - hlen) ⋆ Eq (ch8.At chBuf) ⋆
          region (chBuf + BitVec.ofNat 64 truncLen) (chCap.toNat - truncLen) ⋆
          cell64 chLenPtr curLen ⋆ R,
        hdisj9, hch8L, by rw [hch8L]; exact hmaxHash, by fperm hm9_m8, ⟨_, by fperm hm9_m8⟩,
        priorTrFrame_to_pre hPriorFr (by fperm hm9_m8 : (_ ⋆ R) m9), fun m10 hm10 => ?_⟩
      clear hmS hmS_reg hm9 hm9_m8
      let bndBs := computePskBinder (pmKdf c.hash) priorMsgs
        ((c0ArrToByteList sess.secret).take hlen) ch8
      have hbndL : bndBs.length = hlen := by
        dsimp only [bndBs, computePskBinder, pmKdf]; exact c.hash.hmac_length _ _
      sym =>
        fsteps_nogrp; ftactic =>
          -- 12. Append binders_list_len (2B)
          refine call_ch_append_u16 hW16 (rem := chCap.toNat - truncLen) hch8L
            (by omega) (by omega) (by dsimp only [Arg.val]; rw [← htruncBv])
            (by fperm hm10) fun ch9 m11 hch9L hm11 => ?_
          -- 13. Store binder len (1B)
          have hm11_sp := ch_append_split hch9L (k := 1) (by omega) (by omega) hm11
          obtain ⟨oldB, hm11_c⟩ := region_to_cell_bits (w := 8) rfl rfl hm11_sp
          clear hm10 hm11 hm11_sp
          have htr2Bv : chBuf + (truncBv + (2 : BitVec 64)) =
              chBuf + BitVec.ofNat 64 (truncLen + 2) := by
            rw [htruncBv]; congr 1; apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
              show (2 : BitVec 64).toNat = 2 from rfl]; omega
          rw [← htr2Bv] at hm11_c
          sym =>
            fsteps_nogrp; ftactic =>
              rename_i m12 hm12
              have hstB : cell (t := i8) (chBuf + BitVec.ofNat 64 (truncLen + 2))
                  (BitVec.setWidth 8 (BitVec.ofNat 64 hlen)) =
                  Eq ([UInt8.ofBitVec (BitVec.setWidth 8 (BitVec.ofNat 64 hlen))].At
                    (chBuf + BitVec.ofNat 64 (truncLen + 2))) := cell8_eq_At_singleton _ _
              rw [htr2Bv, hstB] at hm12
              obtain ⟨hch10L, hm12_p⟩ := ch_append_repack hch9L (k := 1) rfl (by omega)
                (by fperm hm12)
              clear hm11_c hm12
              -- 14. Append binder[0..hlen)
              refine call_ch_append_memcpy hMemcpy (srcPtr := pB)
                (rem := chCap.toNat - truncLen - 2 - 1)
                hch10L hbndL (by omega) (by omega)
                (by dsimp only [Arg.val]; rw [htruncBv, BitVec.add_assoc]; congr 1)
                (by dsimp only [Arg.val]; exact add_sext0 pB)
                (by dsimp only [Arg.val]; exact hdlTo)
                hm12_p (fun mr hmr =>
                  ⟨Eq (sess.At sessPtr) ⋆ cell64 pBl (BitVec.ofNat 64 hlen) ⋆
                    region (pB + BitVec.ofNat 64 hlen) (48 - hlen) ⋆
                    cell64 chLenPtr curLen ⋆ R, by fperm hmr⟩)
                fun ch11 m13 hch11L hm13 => ?_
              -- 15. Memzero binder[48]
              have hm13_rB : (region pB 48 ⋆
                  (Eq (ch11.At chBuf) ⋆
                   region (chBuf + BitVec.ofNat 64 (truncLen + 2 + 1 + hlen))
                     (chCap.toNat - truncLen - 2 - 1 - hlen) ⋆
                   Eq (sess.At sessPtr) ⋆
                   cell64 pBl (BitVec.ofNat 64 hlen) ⋆
                   cell64 chLenPtr curLen ⋆ R)) m13 := by
                have h1 := bytes_At_to_region hbndL (by fperm hm13 : (Eq (bndBs.At pB) ⋆ _) m13)
                rw [hsp48]; fperm h1
              clear hm12_p hm13
              sym =>
                fsteps_nogrp; ftactic =>
                  refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
                  dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
                  rw [add_sext0]
                  refine ⟨_, hm13_rB, fun m14 hm14 => ?_⟩
                  -- 16. *ch_len = newLen, pop stacks
                  let newLen := truncBv + (3 : BitVec 64) + BitVec.ofNat 64 hlen
                  have hnewTo : newLen.toNat = truncLen + 3 + hlen := by
                    dsimp only [newLen]
                    simp only [BitVec.toNat_add, hdlTo,
                      show (3 : BitVec 64).toNat = 3 from rfl]; omega
                  have hnewBvEq : BitVec.ofNat 64 (truncLen + 2 + 1 + hlen) = newLen := by
                    apply BitVec.eq_of_toNat_eq
                    rw [hnewTo, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                  have hremEq : chCap.toNat - truncLen - 2 - 1 - hlen =
                      chCap.toNat - newLen.toNat := by rw [hnewTo]; omega
                  clear hm13_rB
                  sym =>
                    fsteps_nogrp; ftactic =>
                      rename_i m15 hm15
                      have hm15_r : (region pBl 8 ⋆
                          (region pB 48 ⋆
                            (Eq (sess.At sessPtr) ⋆ cell64 chLenPtr newLen ⋆
                             Eq (ch11.At chBuf) ⋆
                             region (chBuf + newLen) (chCap.toNat - newLen.toNat) ⋆ R))) m15 := by
                        have h1 := bytes_At_to_region (n := 48) List.length_replicate
                          (by fperm hm15 : (Eq ((List.replicate 48 0).At pB) ⋆ _) m15)
                        have h2 := cell64_eq_region_8
                          (by fperm h1 : (cell64 pBl (BitVec.ofNat 64 hlen) ⋆ _) m15)
                        rw [hnewBvEq, hremEq] at h2; fperm h2
                      obtain ⟨mfBl, hmfBl, hRBl⟩ := pop_stack_1 hm15_r
                      obtain ⟨mfB, hmfB, hRB⟩ := pop_stack_1 hRBl
                      sym => fsteps; tactic =>
                        exact ⟨mfBl, hmfBl, by
                          dsimp only [wpRoInd, vals, Arg.val]
                          exact hdB (1#32, ()) mfBl
                            ⟨mfB, hmfB,
                              hQ newLen ch11 mfB hnewTo (by rw [hch11L, hnewTo]) hRB⟩⟩

/-! ## 3. Main WP Theorem -/

set_option maxHeartbeats 600000 in
/-- WP soundness proof for `bssl_tls13_build_ch_psk_ext`. -/
public theorem bssl_tls13_build_ch_psk_ext_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hNullRo : (0#64 : BitVec 64) ∈ ro.mem)
    (hValid : Γ.Has "pm_valid_cipher" pmValidCipherSpec)
    (hU16 : Γ.Has "pm_read_u16" (pmReadU16Spec ro))
    (hU24 : Γ.Has "pm_read_u24" (pmReadU24Spec ro))
    (hW16 : Γ.Has "pm_write_u16" pmWriteU16Spec)
    (hW24 : Γ.Has "pm_write_u24" pmWriteU24Spec)
    (hW32 : Γ.Has "pm_write_u32" pmWriteU32Spec)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hBinder : Γ.Has "bssl_tls13_compute_psk_binder" (bsslTls13ComputePskBinderSpec ro))
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ a m Q X, bsslTls13BuildChPskExtSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_build_ch_psk_ext_body a m Q X := by
  rintro ⟨priorTrPtr, sessPtr, ageMs, chBuf, chLenPtr, chCap, ⟨⟩⟩ m Q X hPre
  dsimp only [bsslTls13BuildChPskExtSpec] at hPre
  unfold Func.wpRoInd bssl_tls13_build_ch_psk_ext_body
  by_cases hnull : sessPtr = 0#64 ∨ chBuf = 0#64 ∨ chLenPtr = 0#64
  · rw [ite_eq_left hnull] at hPre
    rcases hnull with rfl | rfl | rfl
    · sym => fsteps
    · by_cases h1 : sessPtr = 0#64 <;> (try subst h1) <;> sym => fsteps
    · by_cases h1 : sessPtr = 0#64 <;> (try subst h1) <;>
      by_cases h2 : chBuf = 0#64 <;> (try subst h2) <;> sym => fsteps
  · rw [ite_eq_right hnull] at hPre
    rcases not_or.mp hnull with ⟨hsessNz, hr1⟩
    rcases not_or.mp hr1 with ⟨hchNz, hlenNz⟩
    rcases hPre with ⟨sess, curLen, ch0, priorMsgs, R, hdisj, hch0L, hcurLe, hPriorAll, hm0, hQ⟩
    have hret0 : Q (0#32, ()) m :=
      hQ 0#32 curLen ch0 m (Or.inl rfl) hch0L hcurLe (fun h => by cases h) hm0
    have hmaxCh0 : ch0.length < 2 ^ 64 := hch0L ▸ curLen.isLt
    have hbrCh0 : BytesReadable ro m chBuf ch0 := Or.inl ⟨_, by fperm hm0⟩
    by_cases hres0 : sess.resumable = 0#8
    · sym =>
        fsteps_nogrp
        all_goals tactic =>
          first
          | exact hret0
          | exact absurd ‹_› hsessNz
          | exact absurd ‹_› hchNz
          | exact absurd ‹_› hlenNz
          | (exfalso; rw [hres0] at *; bv_omega)
    sym =>
      fsteps_nogrp
      all_goals (try (tactic =>
        first
        | exact absurd ‹_› hsessNz
        | exact absurd ‹_› hchNz
        | exact absurd ‹_› hlenNz
        | (exfalso; apply hres0; bv_omega)))
      ftactic =>
            refine FC.Head.head_wpRoInd_call rfl (hValid _ _ _ _ ?_)
            dsimp only [pmValidCipherSpec, vals, Arg.val]
            cases hcid : cipherIdToCipher? sess.cipher_id with
            | none =>
              rw [ite_eq_right (cipherIdToCipher?_none_ne hcid)]
              sym => fsteps; tactic => exact hret0
            | some c =>
              have hcases := cipherIdToCipher?_some_cases hcid
              have hval : sess.cipher_id = 0x1301#16 ∨ sess.cipher_id = 0x1302#16 ∨
                  sess.cipher_id = 0x1303#16 := by
                rcases hcases with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1]
              rw [ite_eq_left hval]
              obtain ⟨hPriorFr, hmaxHash⟩ := hPriorAll c hcid
              sym => fstep; fstep; fstep; fstep; fstep; ftactic =>
                  refine FC.Head.wpRoInd_join_group
                    (fun (xs : Tup Val [i64]) m_in =>
                      xs.fst = BitVec.ofNat 64 c.hash.digestLen ∧ m_in = m) ?_ ?_
                  · rintro _ ⟨hlenArg, ⟨⟩⟩ m' ⟨rfl, hmEq⟩
                    subst m'
                    let tlen := sess.ticket_len.toNat
                    let hlen := c.hash.digestLen
                    have htlenZ : (BitVec.setWidth 64 sess.ticket_len).toNat = tlen := by
                      rw [bv_zext_toNat (by decide : 16 ≤ 64)]
                    have hsecZ : (BitVec.setWidth 64 sess.secret_len).toNat =
                        sess.secret_len.toNat := by
                      rw [bv_zext_toNat (by decide : 8 ≤ 64)]
                    have hdlTo : (BitVec.ofNat 64 hlen).toNat = hlen := by
                      dsimp only [hlen]; cases c.hash <;> decide
                    by_cases hmetaBad : tlen = 0 ∨ tlen > 256 ∨ sess.secret_len.toNat ≠ hlen
                    · sym =>
                        fsteps_nogrp
                        all_goals tactic =>
                          first
                          | exact hret0
                          | (exfalso; rcases hmetaBad with h1 | h1 | h1
                             · simp only [htlenZ] at *; omega
                             · simp only [htlenZ, show (256 : BitVec 64).toNat = 256 from rfl] at *;
                                 omega
                             · have h2 := congrArg BitVec.toNat ‹_›
                               rw [hsecZ, hdlTo] at h2; exact h1 h2)
                    rcases not_or.mp hmetaBad with ⟨htNz, hr2⟩
                    rcases not_or.mp hr2 with ⟨htLe, hsecEq'⟩
                    have hsecEq : sess.secret_len.toNat = hlen := Classical.not_not.mp hsecEq'
                    by_cases hcur46 : curLen.toNat < 46
                    · sym => fsteps_nogrp; all_goals tactic =>
                        first
                        | exact hret0
                        | (exfalso; apply htNz; rw [← htlenZ, ‹_›]; rfl)
                        | (exfalso; simp only [htlenZ,
                            show (256 : BitVec 64).toNat = 256 from rfl] at *; omega)
                        | (exfalso; rename_i hc; apply hc; apply BitVec.eq_of_toNat_eq
                           rw [hsecZ, hdlTo]; exact hsecEq)
                        | (exfalso; simp only [show (46 : BitVec 64).toNat = 46 from rfl] at *
                           omega)
                    sym =>
                      fsteps_nogrp
                      all_goals (try (tactic =>
                        first
                        | exact hret0
                        | (exfalso; apply htNz; rw [← htlenZ, ‹_›]; rfl)
                        | (exfalso; simp only [htlenZ,
                            show (256 : BitVec 64).toNat = 256 from rfl] at *; omega)
                        | (exfalso; rename_i hc; apply hc; apply BitVec.eq_of_toNat_eq
                           rw [hsecZ, hdlTo]; exact hsecEq)
                        | (exfalso; simp only [show (46 : BitVec 64).toNat = 46 from rfl] at *
                           omega)))
                      ftactic =>
                        refine call_pm_read_u24 hU24 hbrCh0 (off := 1) (by omega)
                          hmaxCh0 (by dsimp only [Arg.val]; rfl) ?_
                        sym =>
                          fsteps_nogrp
                          all_goals (try (tactic => exact hret0))
                          ftactic =>
                            rename_i _hoblNe ldSid hsid32
                            have hp1Fit := hc
                            let sidLen := ldSid.toNat
                            have hsidZ : (BitVec.setWidth 64 ldSid).toNat = sidLen := by
                              rw [bv_zext_toNat (by decide : 8 ≤ 64)]
                            have hsidLt : sidLen < 256 := ldSid.isLt
                            have hsidLe32 : sidLen ≤ 32 := by
                              simp only [show (32 : BitVec 64).toNat = 32 from rfl] at hsid32
                              have : ldSid.toNat % 2 ^ 64 = sidLen :=
                                Nat.mod_eq_of_lt (by omega)
                              omega
                            let p1 := 39 + sidLen
                            have hp1Bv : (39 : BitVec 64) + BitVec.setWidth 64 ldSid =
                                BitVec.ofNat 64 p1 := by
                              apply BitVec.eq_of_toNat_eq
                              simp only [BitVec.toNat_add, hsidZ, BitVec.toNat_ofNat,
                                show (39 : BitVec 64).toNat = 39 from rfl]; omega
                            have hp1Fit' : p1 + 2 ≤ curLen.toNat := by
                              simp only [show (39 : BitVec 64).toNat = 39 from rfl,
                                show (2 : BitVec 64).toNat = 2 from rfl] at hp1Fit
                              rw [Nat.mod_eq_of_lt (by omega)] at hp1Fit
                              dsimp only [p1, sidLen] at *; omega
                            refine call_pm_read_u16 hU16 hbrCh0 (off := p1)
                              (by omega) hmaxCh0 (by dsimp only [Arg.val]; rw [hp1Bv]) ?_
                            obtain ⟨hcsZ, hcsLt⟩ := bv64_zext16_pmU16_lt ch0 p1
                            let csLen := cwReadU16Nat ch0 p1
                            let p2 := p1 + 2 + csLen
                            have hp2Bv : (39 : BitVec 64) + BitVec.setWidth 64 ldSid +
                                (2 : BitVec 64) + BitVec.setWidth 64 (pmReadU16Bv
                                  (ch0.getD p1 0) (ch0.getD (p1 + 1) 0)) =
                                BitVec.ofNat 64 p2 := by
                              apply BitVec.eq_of_toNat_eq
                              simp only [hp1Bv, BitVec.toNat_add, hcsZ, BitVec.toNat_ofNat,
                                show (2 : BitVec 64).toNat = 2 from rfl]; omega
                            sym =>
                              fsteps_nogrp
                              all_goals (try (tactic => exact hret0))
                              ftactic =>
                                rename_i _hp2Fit ldComp
                                have hp3Fit := hc
                                let compLen := ldComp.toNat
                                have hcompZ : (BitVec.setWidth 64 ldComp).toNat = compLen := by
                                  rw [bv_zext_toNat (by decide : 8 ≤ 64)]
                                have hcompLt : compLen < 256 := ldComp.isLt
                                have hp2To : ((39 : BitVec 64) +
                                    BitVec.setWidth 64 ldSid + (2 : BitVec 64) +
                                    BitVec.setWidth 64 (pmReadU16Bv (ch0.getD p1 0)
                                      (ch0.getD (p1 + 1) 0))).toNat = p2 := by
                                  rw [hp2Bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                let extsOff := p2 + 1 + compLen
                                have hextsOffBv : (39 : BitVec 64) +
                                    BitVec.setWidth 64 ldSid + (2 : BitVec 64) +
                                    BitVec.setWidth 64 (pmReadU16Bv (ch0.getD p1 0)
                                      (ch0.getD (p1 + 1) 0)) + (1 : BitVec 64) +
                                    BitVec.setWidth 64 ldComp = BitVec.ofNat 64 extsOff := by
                                  apply BitVec.eq_of_toNat_eq
                                  simp only [BitVec.toNat_add, hp2To, hcompZ, BitVec.toNat_ofNat,
                                    show (1 : BitVec 64).toNat = 1 from rfl]; omega
                                have hp3Fit' : extsOff + 2 ≤ curLen.toNat := by
                                  have hcsN : (pmReadU16Bv (ch0.getD p1 0)
                                      (ch0.getD (p1 + 1) 0)).toNat = csLen :=
                                    pmReadU16Bv_toNat _ _
                                  simp only [hcsN,
                                    show (39 : BitVec 64).toNat = 39 from rfl,
                                    show (2 : BitVec 64).toNat = 2 from rfl,
                                    show (1 : BitVec 64).toNat = 1 from rfl] at hp3Fit
                                  rw [Nat.mod_eq_of_lt (by omega)] at hp3Fit; omega
                                refine call_pm_read_u16 hU16 hbrCh0
                                  (off := extsOff) (by omega) hmaxCh0
                                  (by dsimp only [Arg.val]; rw [hextsOffBv]) ?_
                                obtain ⟨hoelZ, hoelLt⟩ := bv64_zext16_pmU16_lt ch0 extsOff
                                let oldExtsLen := cwReadU16Nat ch0 extsOff
                                let pskLen := 4 + 2 + (2 + tlen + 4) + 2 + (1 + hlen)
                                have hpskBounds : 48 ≤ pskLen ∧ pskLen ≤ 319 := by
                                  dsimp only [pskLen, hlen]
                                  cases c.hash <;> simp [Tls13Hash.digestLen] <;> omega
                                have hcapMax : chCap.toNat < 2 ^ 64 := chCap.isLt
                                have hcurBvEq : curLen = BitVec.ofNat 64 curLen.toNat := by
                                  apply BitVec.eq_of_toNat_eq; simp
                                obtain ⟨m_rest, hm0_eq, hm0_R⟩ := sep_eq_rem_intro
                                  (by fperm hm0 :
                                    ((Eq (ch0.At chBuf) ⋆
                                      region (chBuf + curLen) (chCap.toNat - curLen.toNat)) ⋆
                                      (Eq (sess.At sessPtr) ⋆
                                        cell64 chLenPtr curLen ⋆ R)) m)
                                have hm0_split : (Eq (ch0.At chBuf) ⋆
                                    region (chBuf + curLen) (chCap.toNat - curLen.toNat) ⋆
                                    Eq m_rest) m := by fperm hm0_eq
                                have hm0_c : (Eq (ch0.At chBuf) ⋆
                                    region (chBuf + BitVec.ofNat 64 curLen.toNat)
                                      (chCap.toNat - curLen.toNat) ⋆
                                    Eq m_rest) m := by rw [← hcurBvEq]; exact hm0_split
                                sym =>
                                  fsteps_nogrp
                                  all_goals (try (tactic => exact hret0))
                                  ftactic =>
                                    rename_i _hoelNe _hovf1
                                    have hovf2 := hc
                                    have hcapFit : curLen.toNat + pskLen ≤ chCap.toNat := by
                                      have hmaxB : maxHashMsgBytes c.hash ≤ 2 ^ 61 := by
                                        cases c.hash <;> decide
                                      have hnoW : curLen.toNat + pskLen < 2 ^ 64 := by omega
                                      simp only [show (4 : BitVec 64).toNat = 4 from rfl,
                                        show (2 : BitVec 64).toNat = 2 from rfl,
                                        show (1 : BitVec 64).toNat = 1 from rfl] at hovf2
                                      rw [Nat.mod_eq_of_lt
                                        (by dsimp only [pskLen, tlen, hlen] at hnoW; omega)]
                                        at hovf2
                                      dsimp only [pskLen, tlen, hlen] at *; omega
                                    -- 1. Overwrite Handshake.length (offset 1, 3B)
                                    refine call_ch_overwrite_u24 hW24
                                      (off := 1) (by omega) hmaxCh0
                                      (by dsimp only [Arg.val]; rfl)
                                      (by fperm hm0_c) fun ch1 m1 hch1L hm1 => ?_
                                    -- 2. Overwrite extensions.length (extsOff, 2B)
                                    sym => fsteps_nogrp; ftactic =>
                                      refine call_ch_overwrite_u16 hW16
                                        (off := extsOff) (by omega) (by omega)
                                        (by dsimp only [Arg.val]; rw [hextsOffBv])
                                        hm1 fun ch2 m2 hch2L hm2 => ?_
                                      -- 3-6. Append 4×u16 header fields
                                      sym => fsteps_nogrp; ftactic =>
                                        refine call_ch_append_u16 hW16
                                          (rem := chCap.toNat - curLen.toNat)
                                          (hch2L.trans (hch1L.trans hch0L))
                                          (by omega) (by omega)
                                          (by dsimp only [Arg.val]; rw [← hcurBvEq])
                                          (by fperm hm2) fun ch3 m3 hch3L hm3 => ?_
                                        sym => fsteps_nogrp; ftactic =>
                                          refine call_ch_append_u16 hW16
                                            (rem := chCap.toNat - curLen.toNat - 2)
                                            hch3L (by omega) (by omega)
                                            (by dsimp only [Arg.val]; exact bv64_add_ofNat_eq)
                                            hm3 fun ch4 m4 hch4L hm4 => ?_
                                          sym => fsteps_nogrp; ftactic =>
                                            refine call_ch_append_u16 hW16
                                              (rem := chCap.toNat - curLen.toNat - 2 - 2)
                                              hch4L (by omega) (by omega)
                                              (by dsimp only [Arg.val]; exact bv64_add_ofNat_eq)
                                              hm4 fun ch5 m5 hch5L hm5 => ?_
                                            sym => fsteps_nogrp; ftactic =>
                                              refine call_ch_append_u16 hW16
                                                (rem := chCap.toNat - curLen.toNat - 2 - 2 - 2)
                                                hch5L (by omega) (by omega)
                                                (by dsimp only [Arg.val]; exact bv64_add_ofNat_eq)
                                                hm5 fun ch6 m6 hch6L hm6 => ?_
                                              -- 7. Append ticket[0..tlen)
                                              let tkBs := (c0ArrToByteList sess.ticket).take tlen
                                              have htkL : tkBs.length = tlen :=
                                                List.length_take_of_le (by
                                                  rw [c0ArrToByteList_length]; omega)
                                              have htkF : ∀ mr, Eq m_rest mr →
                                                  ∃ R', (Eq (tkBs.At (sessPtr + 80#64)) ⋆ R')
                                                    mr := by
                                                intro mr hmr; subst hmr
                                                have hf := bytes_slice_focus (p := sessPtr)
                                                  (bs := sess.toBytes) (len := 336) (off := 80)
                                                  (n := tlen)
                                                  (BSSL_SSL_SESSION.toBytes_length sess)
                                                  (by omega) (by decide)
                                                  (by fperm hm0_R :
                                                    (Eq (sess.toBytes.At sessPtr) ⋆ _) m_rest)
                                                have htake : (sess.toBytes.drop 80).take tlen =
                                                    tkBs := by
                                                  have hsl := BSSL_SSL_SESSION.slice_ticket sess
                                                  have h1 := congrArg (List.take tlen) hsl
                                                  rw [List.take_take,
                                                    Nat.min_eq_left (by omega)] at h1
                                                  exact h1
                                                rw [htake] at hf; exact ⟨_, hf⟩
                                              sym => fsteps_nogrp; ftactic =>
                                                refine call_ch_append_memcpy hMemcpy
                                                  (rem := chCap.toNat - curLen.toNat -
                                                    2 - 2 - 2 - 2)
                                                  hch6L htkL (by omega) (by omega)
                                                  (by dsimp only [Arg.val]; exact bv64_add_ofNat_eq)
                                                  (by dsimp only [Arg.val]; rw [add_sext0]; rfl)
                                                  (by dsimp only [Arg.val]; exact htlenZ)
                                                  hm6 htkF fun ch7 m7 hch7L hm7 => ?_
                                                -- 8. Load ticket_age_add, write u32
                                                have hldAge : loadVal (roLoadMem ro.mem m7)
                                                    i32 (sessPtr + 12#64) =
                                                    some sess.ticket_age_add := by
                                                  have hm7s := sep_eq_rem_elim
                                                    (by fperm hm7 : (_ ⋆ Eq m_rest) m7) hm0_R
                                                  have h := loadVal_bits_mem_off ro sessPtr
                                                    sess.toBytes 336 12 32 sess.ticket_age_add _ m7
                                                    (BSSL_SSL_SESSION.toBytes_length sess)
                                                    (by decide) (by decide)
                                                    (BSSL_SSL_SESSION.slice_ticket_age_add sess)
                                                    (by fperm hm7s)
                                                  simpa using h
                                                sym => fsteps_nogrp; ftactic =>
                                                  refine FC.Head.head_wpRoInd_load rfl hldAge ?_
                                                  sym => fsteps_nogrp; ftactic =>
                                                    refine call_ch_append_u32 hW32 hch7L
                                                      (by omega) (by omega)
                                                      (by dsimp only [Arg.val]
                                                          rw [BitVec.add_assoc, BitVec.add_assoc]
                                                          congr 1; apply BitVec.eq_of_toNat_eq
                                                          simp only [BitVec.toNat_add, htlenZ,
                                                            BitVec.toNat_ofNat,
                                                            show (8 : BitVec 64).toNat = 8 from rfl]
                                                          omega)
                                                      hm7 fun ch8 m8 hch8L hm8 => ?_
                                                    -- 9. Stackalloc binder[48] + blen
                                                    let truncLen := curLen.toNat + 8 + tlen + 4
                                                    have hch8L' : ch8.length = truncLen := hch8L
                                                    have hm8' : (Eq (ch8.At chBuf) ⋆
                                                        region (chBuf + BitVec.ofNat 64 truncLen)
                                                          (chCap.toNat - truncLen) ⋆
                                                        Eq m_rest) m8 := by
                                                      rw [show chCap.toNat - curLen.toNat - 2 - 2 -
                                                          2 - 2 - tlen - 4 = chCap.toNat - truncLen
                                                          by dsimp only [truncLen]; omega] at hm8
                                                      exact hm8
                                                    have hdisj8 : m8.inter ro.mem = ∅ :=
                                                      ch_buf_disj_ro
                                                        (len2 := BitVec.ofNat 64 truncLen)
                                                        hdisj hch0L hcurLe
                                                        (by rw [hch8L', BitVec.toNat_ofNat,
                                                              Nat.mod_eq_of_lt (by omega)])
                                                        (by rw [BitVec.toNat_ofNat,
                                                              Nat.mod_eq_of_lt (by omega)]; omega)
                                                        hm0_split
                                                        (by rw [BitVec.toNat_ofNat,
                                                              Nat.mod_eq_of_lt (by omega)]
                                                            exact hm8')
                                                    clear hm0 hm0_eq hm0_split hm0_c hm1 hm2 hm3
                                                      hm4 hm5 hm6 hm7 hm8 hch8L
                                                    let truncBv := curLen + (8 : BitVec 64) +
                                                      BitVec.setWidth 64 sess.ticket_len +
                                                      (4 : BitVec 64)
                                                    have htruncTo : truncBv.toNat = truncLen := by
                                                      dsimp only [truncBv, truncLen]
                                                      simp only [BitVec.toNat_add, htlenZ,
                                                        show (8 : BitVec 64).toNat = 8 from rfl,
                                                        show (4 : BitVec 64).toNat = 4 from rfl]
                                                      omega
                                                    exact build_ch_psk_bind_and_finish_wp
                                                      (truncBv := truncBv)
                                                      hNullRo hW16 hMemcpy hBinder hMemzero
                                                      hsessNz hchNz hcid hsecEq rfl hdisj8
                                                      (by rw [htruncTo]; dsimp only [truncLen]
                                                          omega)
                                                      (by rw [hch8L', htruncTo])
                                                      (by rw [htruncTo]
                                                          dsimp only [truncLen, pskLen] at *; omega)
                                                      hcapMax
                                                      (by rw [htruncTo]; dsimp only [truncLen]
                                                          omega)
                                                      hPriorFr (by rw [htruncTo]; exact hm8') hm0_R
                                                      (fun newLen ch11 m' hnewTo hch11L hRB =>
                                                        hQ 1#32 newLen ch11 m' (Or.inr rfl) hch11L
                                                          (by rw [hnewTo, htruncTo]
                                                              dsimp only [truncLen, pskLen] at *
                                                              omega)
                                                          (fun _ => ⟨c, hcid, by
                                                            rw [hnewTo, htruncTo]
                                                            dsimp only [truncLen, pskLen]; omega⟩)
                                                          hRB)
                  · -- Entry of `hlen` ternary join
                    intro Jhl hJhl
                    rcases hcases with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
                      (sym => fsteps; tactic => (rw [h1] at *; exact ⟨rfl, rfl⟩))

#assert_std3 bssl_tls13_build_ch_psk_ext_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls
