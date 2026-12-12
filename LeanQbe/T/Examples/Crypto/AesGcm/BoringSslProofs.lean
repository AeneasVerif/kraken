/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.AesGcm.BoringSslCoreProofs
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.WPGenConjLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WfLemmas

/-!
# BoringSSL-Fidelity In-Place-Safe AES-GCM Top-Level WP & `ModuleOk` (`AesGcm.BoringSslProofs`)

Top-level functional WP (`aes{128,256}_gcm_bssl_{seal,open}`,
`aes{128,256}_gcm_bssl_open_inplace_entry`)
and closed 29-function `aesGcmBsslMod_ok : ModuleOk aesGcmBsslEnv aesGcmBsslMod`.
-/

set_option autoImplicit false
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Crypto.AesGcm

open Std.ExtHashMap LeanQbe.Bedrock2.Test
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.SemExt LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Crypto.AesBitsliced
open LeanQbe.T.Examples.Crypto.CtKit
open scoped LeanQbe.T.FC

private noncomputable def sealStackBody {V : Ty → Type} {L : List Ty → Type} (is256 : Bool)
    (out cfg aad aad_len pt pt_len tag_len : V i64) : Expr V L [i64] :=
  let ivOff : BitVec 64 := if is256 then 32#64 else 16#64
  let rkBytes : BitVec 64 := BitVec.ofNat 64 (if is256 then aes256GcmRkBytes else aes128GcmRkBytes)
  let midRounds : BitVec 64 := if is256 then 13#64 else 9#64
  let workBytesNat : Nat := if is256 then aes256GcmOpenWorkBytes else aes128GcmOpenWorkBytes
  let workBytes : BitVec 64 := BitVec.ofNat 64 workBytesNat
  Expr.stackalloc workBytesNat 16 (ts := [i64])
    (fun ws done =>
      tqbe {
        %rk_buf:l = add %ws, 16
        %iv12:l = add %cfg, imm ⟨ivOff⟩
        %j0_ws:l = add %rk_buf, imm ⟨rkBytes⟩
        %tag_ws:l = add %j0_ws, 144
        use callExpandKeyK(⟨is256⟩, %rk_buf, %cfg)
        use gcmInitWsK(%iv12, %rk_buf, %j0_ws, %tag_ws, ⟨midRounds⟩)
        %mr:l = copy imm ⟨midRounds⟩
        %wb:l = copy imm ⟨workBytes⟩
        call $gcm_gctr_core(%out, %pt, %pt_len, %rk_buf, %j0_ws, %mr)
        call $gcm_tag_core(%ws, %tag_ws, %aad, %aad_len, %out, %pt_len)
        %tag_out:l = add %out, %pt_len
        call $gcm_copy_bytes(%tag_out, %ws, %tag_len)
        call $gcm_memzero(%ws, %wb)
        ⟨Expr.jump done (.imm 1#64, ())⟩
      })
    (fun (rc, ()) => Expr.ret (.var rc, ()))

private noncomputable def openStackBody {V : Ty → Type} {L : List Ty → Type} (is256 : Bool)
    (out cfg aad aad_len ct_tag ct_len tag_len max_out_len : V i64) : Expr V L [i64] :=
  let ivOff : BitVec 64 := if is256 then 32#64 else 16#64
  let rkBytes : BitVec 64 := BitVec.ofNat 64 (if is256 then aes256GcmRkBytes else aes128GcmRkBytes)
  let midRounds : BitVec 64 := if is256 then 13#64 else 9#64
  let workBytesNat : Nat := if is256 then aes256GcmOpenWorkBytes else aes128GcmOpenWorkBytes
  let workBytes : BitVec 64 := BitVec.ofNat 64 workBytesNat
  Expr.stackalloc workBytesNat 16 (ts := [i64])
    (fun ws done =>
      tqbe {
        %tag_in:l = add %ct_tag, %ct_len
        %rk_buf:l = add %ws, 16
        %iv12:l = add %cfg, imm ⟨ivOff⟩
        %j0_ws:l = add %rk_buf, imm ⟨rkBytes⟩
        %tag_ws:l = add %j0_ws, 144
        use callExpandKeyK(⟨is256⟩, %rk_buf, %cfg)
        use gcmInitWsK(%iv12, %rk_buf, %j0_ws, %tag_ws, ⟨midRounds⟩)
        call $gcm_tag_core(%ws, %tag_ws, %aad, %aad_len, %ct_tag, %ct_len)
        %ok:l = call $gcm_ct_eq_n(%tag_in, %ws, %tag_len)
        %mr:l = copy imm ⟨midRounds⟩
        %wb:l = copy imm ⟨workBytes⟩
        call $gcm_gctr_core(%out, %ct_tag, %ct_len, %rk_buf, %j0_ws, %mr)
        %keep:b = ceql %ok, 1
        call $gcm_ct_mask_bytes(%out, %max_out_len, %keep)
        call $gcm_memzero(%ws, %wb)
        ⟨Expr.jump done (.var ok, ())⟩
      })
    (fun (rc, ()) => Expr.ret (.var rc, ()))

private theorem aesGcmBsslSeal_valid_wp (is256 : Bool) (Γ : Env)
    (hExp128 : is256 = false → ∀ args m Q X, aes128ExpandKeySpec args m Q X →
      Γ "aes128_expand_key" [i64, i64] [] args m Q X)
    (hExp256 : is256 = true → ∀ args m Q X, aes256ExpandKeySpec args m Q X →
      Γ "aes256_expand_key" [i64, i64] [] args m Q X)
    (hEnc : ∀ args m Q X, aesEncrypt4BlocksRoundsSpec args m Q X →
      Γ "aes_encrypt_4blocks_rounds" [i64, i64, i64, i64] [] args m Q X)
    (hGctr : ∀ args m Q X, gcmGctrCoreBsslSpec args m Q X →
      Γ "gcm_gctr_core" [i64, i64, i64, i64, i64, i64] [] args m Q X)
    (hTag : ∀ args m Q X, gcmTagCoreSpec args m Q X →
      Γ "gcm_tag_core" [i64, i64, i64, i64, i64, i64] [] args m Q X)
    (hCopy : ∀ args m Q X, gcmCopyBytesSpec args m Q X →
      Γ "gcm_copy_bytes" [i64, i64, i64] [] args m Q X)
    (hZero : ∀ args m Q X, gcmMemzeroSpec args m Q X →
      Γ "gcm_memzero" [i64, i64] [] args m Q X)
    {out cfg aad pt : BitVec 64} {key iv12 aadBs ptBs tagSlotBs : List UInt8}
    {tagLen maxOutLen : Nat} {Rtail : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hk : key.length = if is256 then 32 else 16) (hiv : iv12.length = 12)
    (htagLo : 1 ≤ tagLen) (htagHi : tagLen ≤ 16) (_hmo : maxOutLen < 2 ^ 64)
    (haadMax : aadBs.length ≤ gcmMaxAadBytes) (hptMax : ptBs.length ≤ gcmMaxPtBytes)
    (htagSlotL : tagSlotBs.length = tagLen)
    (hMode :
      (∃ oldCt : List UInt8, oldCt.length = ptBs.length ∧
        (Eq (oldCt.At out) ⋆ Eq (tagSlotBs.At (out + BitVec.ofNat 64 ptBs.length)) ⋆
          Eq (ptBs.At pt) ⋆ Eq (key.At cfg) ⋆
          Eq (iv12.At (cfg + (if is256 then 32#64 else 16#64))) ⋆ Eq (aadBs.At aad) ⋆ Rtail) m ∧
        ∀ m',
          let sealed := aesGcmSealVarTag is256 key iv12 aadBs ptBs tagLen
          (Eq (sealed.At out) ⋆ Eq (ptBs.At pt) ⋆ Eq (key.At cfg) ⋆
            Eq (iv12.At (cfg + (if is256 then 32#64 else 16#64))) ⋆ Eq (aadBs.At aad) ⋆ Rtail) m' →
          Q (1#64, ()) m') ∨
      (out = pt ∧
        (Eq (ptBs.At out) ⋆ Eq (tagSlotBs.At (out + BitVec.ofNat 64 ptBs.length)) ⋆
          Eq (key.At cfg) ⋆ Eq (iv12.At (cfg + (if is256 then 32#64 else 16#64))) ⋆
          Eq (aadBs.At aad) ⋆ Rtail) m ∧
        ∀ m',
          let sealed := aesGcmSealVarTag is256 key iv12 aadBs ptBs tagLen
          (Eq (sealed.At out) ⋆ Eq (key.At cfg) ⋆
            Eq (iv12.At (cfg + (if is256 then 32#64 else 16#64))) ⋆ Eq (aadBs.At aad) ⋆ Rtail) m' →
          Q (1#64, ()) m')) :
    wp Γ Q X
      (sealStackBody is256 out cfg aad (BitVec.ofNat 64 aadBs.length) pt
        (BitVec.ofNat 64 ptBs.length) (BitVec.ofNat 64 tagLen)) m := by
  dsimp only [sealStackBody]
  let ivOff : BitVec 64 := if is256 then 32#64 else 16#64
  let rkN : Nat := if is256 then aes256GcmRkBytes else aes128GcmRkBytes
  let rkBytes : BitVec 64 := BitVec.ofNat 64 rkN
  let workBytesNat : Nat := if is256 then aes256GcmOpenWorkBytes else aes128GcmOpenWorkBytes
  have hptLt : ptBs.length < 2 ^ 64 := by unfold gcmMaxPtBytes at hptMax; omega
  have hwbLt : workBytesNat < 2 ^ 64 := by
    cases is256 <;> simp [workBytesNat, aes128GcmOpenWorkBytes, aes256GcmOpenWorkBytes]
  refine ⟨⟨by cases is256 <;> decide, by decide, by cases is256 <;> decide⟩,
    fun ws bs _ hbs m_all hm_all done hdone => ?_⟩
  obtain ⟨calc0, rk0Bs, j0_0, tag0, hcalc0L, hrk0L, hj0_0L, htag0L, hwsSplit⟩ :=
    stackalloc_ws_split is256 ws hbs
  let rk_buf := ws + 16#64; let iv12_ptr := cfg + ivOff
  let j0_ws := rk_buf + rkBytes; let tag_ws := j0_ws + 144#64
  obtain ⟨rk0, rkFin, mid, hmid1, hmid32, _, hrksEq, hrksLen, hmrEq⟩ :=
    bssl_gcm_rks_parts is256 key
  let rks := rk0 :: (mid ++ [rkFin])
  let h := GhashBlock.ofBytes (aesEncryptWithRks rks AesBlock.zero).toBytes
  let s0Bs := (aesEncryptWithRks rks (inc32Block iv12 1#32)).toBytes
  let ct := gctrWithRks rks iv12 2#32 ptBs
  have hctL : ct.length = ptBs.length := gctrWithRks_length _ _ _ _
  let tag16 := gcmTagWithRks rks iv12 aadBs ct
  have htag16L : tag16.length = 16 := gcmTagWithRks_length _ _ _ _
  have hsealedEq : ct ++ tag16.take tagLen = aesGcmSealVarTag is256 key iv12 aadBs ptBs tagLen := by
    cases is256 <;>
      simp [aesGcmSealVarTag, aes128GcmSeal, aes256GcmSeal, ct, tag16, rks, ← hrksEq]
  rcases hMode with ⟨oldCt, holdCtL, hm, hQ⟩ | ⟨rfl, hm, hQ⟩
  · -- Disjoint seal
    have hmAll := sep_eq_m_elim hm hm_all
    rw [hwsSplit] at hmAll
    t_wp_unfold
    refine bssl_callExpandKeyK_spec is256 hExp128 hExp256 hrk0L hk
      (by framecalc using hmAll : (Eq (rk0Bs.At rk_buf) ⋆ Eq (key.At cfg) ⋆
        (Eq (calc0.At ws) ⋆ Eq (j0_0.At j0_ws) ⋆ Eq (tag0.At tag_ws) ⋆
         Eq (oldCt.At out) ⋆ Eq (tagSlotBs.At (out + BitVec.ofNat 64 ptBs.length)) ⋆
         Eq (ptBs.At pt) ⋆ Eq (iv12.At iv12_ptr) ⋆ Eq (aadBs.At aad) ⋆ Rtail)) m_all)
      fun m1 hm1 => ?_
    rw [hmrEq]
    refine bssl_gcmInitWsK_spec hEnc hmid1 hmid32 hiv hj0_0L htag0L
      (by rw [← hrksEq]; framecalc using hm1)
      fun ws128 scr48 m2 hws128L hscr48L hm2 => ?_
    t_wp_unfold
    refine wp_call6_void (fun m3 => ∃ l : List UInt8, l.length = 128 ∧
        (Eq (ct.At out) ⋆ Eq (ptBs.At pt) ⋆ word8Array rk_buf (encodeRks rks) ⋆
         Eq ((iv12 ++ u32ToBEBytes (2#32).toNat).At j0_ws) ⋆ Eq (l.At (j0_ws + 16)) ⋆
         Eq (calc0.At ws) ⋆ Eq (h.toBytes.At tag_ws) ⋆ Eq (s0Bs.At (tag_ws + 16)) ⋆
         Eq (scr48.At (tag_ws + 32)) ⋆ Eq (tagSlotBs.At (out + BitVec.ofNat 64 ptBs.length)) ⋆
         Eq (key.At cfg) ⋆ Eq (iv12.At iv12_ptr) ⋆ Eq (aadBs.At aad) ⋆ Rtail) m3)
      (hGctr _ m2 _ _ (Or.inl ⟨rk0, rkFin, mid, iv12, oldCt, ptBs, ws128, 2#32, _,
        hmid1, hmid32, rfl, hiv, holdCtL, hptLt, rfl, hws128L,
        by framecalc using hm2,
        fun ws128' m3 hws128'L hm3 => ⟨ws128', hws128'L, by framecalc using hm3⟩⟩))
      fun m3 ⟨ws128', hws128'L, hm3⟩ => ?_
    refine wp_call6_void (fun m4 => ∃ l : List UInt8, l.length = 48 ∧
        (Eq (tag16.At ws) ⋆ Eq (h.toBytes.At tag_ws) ⋆ Eq (s0Bs.At (tag_ws + 16)) ⋆
         Eq (l.At (tag_ws + 32)) ⋆ Eq (aadBs.At aad) ⋆ Eq (ct.At out) ⋆
         word8Array rk_buf (encodeRks rks) ⋆ Eq ((iv12 ++ u32ToBEBytes (2#32).toNat).At j0_ws) ⋆
         Eq (ws128'.At (j0_ws + 16)) ⋆ Eq (tagSlotBs.At (out + BitVec.ofNat 64 ptBs.length)) ⋆
         Eq (ptBs.At pt) ⋆ Eq (key.At cfg) ⋆ Eq (iv12.At iv12_ptr) ⋆ Rtail) m4)
      (hTag _ m3 _ _ ⟨calc0, h, s0Bs, scr48, aadBs, ct, _,
        hcalc0L, AesBlock.toBytes_length _, hscr48L, haadMax, hctL ▸ hptMax, rfl, by rw [hctL],
        by framecalc using hm3,
        fun scr48' m4 hscr48'L hm4 =>
          ⟨scr48', hscr48'L, by dsimp only [tag16, gcmTagWithRks, h, s0Bs]; framecalc using hm4⟩⟩)
      fun m4 ⟨scr48', hscr48'L, hm4⟩ => ?_
    t_wp_unfold
    have htagSp := eq_At_split2 ws (bs := tag16) (k := tagLen) (by omega) (by omega)
    have htagTkL : (tag16.take tagLen).length = tagLen := List.length_take_of_le (by omega)
    rw [htagSp] at hm4
    refine bssl_wp_call3_void (fun m5 =>
        (Eq ((tag16.take tagLen).At (out + BitVec.ofNat 64 ptBs.length)) ⋆
         Eq ((tag16.take tagLen).At ws) ⋆
         Eq ((tag16.drop tagLen).At (ws + BitVec.ofNat 64 tagLen)) ⋆
         Eq (h.toBytes.At tag_ws) ⋆ Eq (s0Bs.At (tag_ws + 16)) ⋆ Eq (scr48'.At (tag_ws + 32)) ⋆
         Eq (aadBs.At aad) ⋆ Eq (ct.At out) ⋆ word8Array rk_buf (encodeRks rks) ⋆
         Eq ((iv12 ++ u32ToBEBytes (2#32).toNat).At j0_ws) ⋆ Eq (ws128'.At (j0_ws + 16)) ⋆
         Eq (ptBs.At pt) ⋆ Eq (key.At cfg) ⋆ Eq (iv12.At iv12_ptr) ⋆ Rtail) m5)
      (hCopy _ m4 _ _ ⟨tagSlotBs, tag16.take tagLen, _, by rw [htagSlotL, htagTkL],
        by omega, by dsimp only [Arg.val]; rw [htagTkL],
        by dsimp only [Arg.val]; framecalc using hm4,
        fun m5 hm5 => by dsimp only [Arg.val] at hm5 ⊢; framecalc using hm5⟩)
      fun m5 hm5 => ?_
    obtain ⟨hwsFullL, hwsRe⟩ := bssl_ws_full_collapse is256 ws htag16L (hrksEq ▸ hrksLen) hiv
      hws128'L (AesBlock.toBytes_length _) hscr48'L
    let wsFull := tag16 ++ bytesN 8 (encodeRks rks) ++
      ((iv12 ++ u32ToBEBytes (2#32).toNat) ++ ws128') ++ (h.toBytes ++ s0Bs ++ scr48')
    have hmZero : (Eq (wsFull.At ws) ⋆
        (Eq (ct.At out) ⋆ Eq ((tag16.take tagLen).At (out + BitVec.ofNat 64 ptBs.length)) ⋆
         Eq (ptBs.At pt) ⋆ Eq (key.At cfg) ⋆ Eq (iv12.At iv12_ptr) ⋆ Eq (aadBs.At aad) ⋆
         Rtail)) m5 := by
      have hm5' : ((Eq ((tag16.take tagLen).At ws) ⋆
          Eq ((tag16.drop tagLen).At (ws + BitVec.ofNat 64 tagLen))) ⋆
          (word8Array rk_buf (encodeRks rks) ⋆
           Eq ((iv12 ++ u32ToBEBytes (2#32).toNat).At j0_ws) ⋆ Eq (ws128'.At (j0_ws + 16)) ⋆
           Eq (h.toBytes.At tag_ws) ⋆ Eq (s0Bs.At (tag_ws + 16)) ⋆ Eq (scr48'.At (tag_ws + 32)) ⋆
           Eq (ct.At out) ⋆ Eq ((tag16.take tagLen).At (out + BitVec.ofNat 64 ptBs.length)) ⋆
           Eq (ptBs.At pt) ⋆ Eq (key.At cfg) ⋆ Eq (iv12.At iv12_ptr) ⋆ Eq (aadBs.At aad) ⋆
           Rtail)) m5 := by framecalc using hm5
      rw [← htagSp] at hm5'
      dsimp only [wsFull, rks]; rw [← hwsRe]; framecalc using hm5'
    refine bssl_wp_call2_void (fun m6 =>
        (Eq ((List.replicate workBytesNat 0).At ws) ⋆
         (Eq (ct.At out) ⋆ Eq ((tag16.take tagLen).At (out + BitVec.ofNat 64 ptBs.length)) ⋆
          Eq (ptBs.At pt) ⋆ Eq (key.At cfg) ⋆ Eq (iv12.At iv12_ptr) ⋆ Eq (aadBs.At aad) ⋆
          Rtail)) m6)
      (hZero _ m5 _ _ ⟨wsFull, _, by rw [hwsFullL]; exact hwbLt,
        by dsimp only [Arg.val]; rw [hwsFullL],
        by dsimp only [Arg.val]; exact hmZero,
        fun m6 hm6 => by dsimp only [Arg.val] at hm6 ⊢; rwa [hwsFullL] at hm6⟩)
      fun m6 hm6 => ?_
    t_wp_unfold
    have hmReg := eq_At_to_region_sep (List.length_replicate (n := workBytesNat)) hm6
    obtain ⟨m', hsep, hm'⟩ := sep_region_reclaim (by framecalc using hmReg :
      ((Eq (ct.At out) ⋆ Eq ((tag16.take tagLen).At (out + BitVec.ofNat 64 ptBs.length)) ⋆
        Eq (ptBs.At pt) ⋆ Eq (key.At cfg) ⋆ Eq (iv12.At iv12_ptr) ⋆ Eq (aadBs.At aad) ⋆ Rtail) ⋆
       region ws workBytesNat) m6)
    have hmergeOut : (Eq (ct.At out) ⋆
        Eq ((tag16.take tagLen).At (out + BitVec.ofNat 64 ptBs.length))) =
        Eq ((ct ++ tag16.take tagLen).At out) := by
      rw [eq_append_At out ct (tag16.take tagLen)
        (by rw [hctL, htagTkL]; unfold gcmMaxPtBytes at hptMax; omega), hctL]
    have hmOut : (Eq ((aesGcmSealVarTag is256 key iv12 aadBs ptBs tagLen).At out) ⋆
        Eq (ptBs.At pt) ⋆ Eq (key.At cfg) ⋆ Eq (iv12.At iv12_ptr) ⋆ Eq (aadBs.At aad) ⋆
        Rtail) m' := by
      rw [← hsealedEq, ← hmergeOut]; framecalc using hm'
    exact hdone (1#64, ()) m6 ⟨m', hsep, hQ m' hmOut⟩
  · -- Exact in-place (out = pt) seal
    have hmAll := sep_eq_m_elim hm hm_all
    rw [hwsSplit] at hmAll
    t_wp_unfold
    refine bssl_callExpandKeyK_spec is256 hExp128 hExp256 hrk0L hk
      (by framecalc using hmAll : (Eq (rk0Bs.At rk_buf) ⋆ Eq (key.At cfg) ⋆
        (Eq (calc0.At ws) ⋆ Eq (j0_0.At j0_ws) ⋆ Eq (tag0.At tag_ws) ⋆
         Eq (ptBs.At out) ⋆ Eq (tagSlotBs.At (out + BitVec.ofNat 64 ptBs.length)) ⋆
         Eq (iv12.At iv12_ptr) ⋆ Eq (aadBs.At aad) ⋆ Rtail)) m_all)
      fun m1 hm1 => ?_
    rw [hmrEq]
    refine bssl_gcmInitWsK_spec hEnc hmid1 hmid32 hiv hj0_0L htag0L
      (by rw [← hrksEq]; framecalc using hm1)
      fun ws128 scr48 m2 hws128L hscr48L hm2 => ?_
    t_wp_unfold
    refine wp_call6_void (fun m3 => ∃ l : List UInt8, l.length = 128 ∧
        (Eq (ct.At out) ⋆ word8Array rk_buf (encodeRks rks) ⋆
         Eq ((iv12 ++ u32ToBEBytes (2#32).toNat).At j0_ws) ⋆ Eq (l.At (j0_ws + 16)) ⋆
         Eq (calc0.At ws) ⋆ Eq (h.toBytes.At tag_ws) ⋆ Eq (s0Bs.At (tag_ws + 16)) ⋆
         Eq (scr48.At (tag_ws + 32)) ⋆ Eq (tagSlotBs.At (out + BitVec.ofNat 64 ptBs.length)) ⋆
         Eq (key.At cfg) ⋆ Eq (iv12.At iv12_ptr) ⋆ Eq (aadBs.At aad) ⋆ Rtail) m3)
      (hGctr _ m2 _ _ (Or.inr ⟨rfl, rk0, rkFin, mid, iv12, ptBs, ws128, 2#32, _,
        hmid1, hmid32, rfl, hiv, hptLt, rfl, hws128L,
        by framecalc using hm2,
        fun ws128' m3 hws128'L hm3 => ⟨ws128', hws128'L, by framecalc using hm3⟩⟩))
      fun m3 ⟨ws128', hws128'L, hm3⟩ => ?_
    refine wp_call6_void (fun m4 => ∃ l : List UInt8, l.length = 48 ∧
        (Eq (tag16.At ws) ⋆ Eq (h.toBytes.At tag_ws) ⋆ Eq (s0Bs.At (tag_ws + 16)) ⋆
         Eq (l.At (tag_ws + 32)) ⋆ Eq (aadBs.At aad) ⋆ Eq (ct.At out) ⋆
         word8Array rk_buf (encodeRks rks) ⋆ Eq ((iv12 ++ u32ToBEBytes (2#32).toNat).At j0_ws) ⋆
         Eq (ws128'.At (j0_ws + 16)) ⋆ Eq (tagSlotBs.At (out + BitVec.ofNat 64 ptBs.length)) ⋆
         Eq (key.At cfg) ⋆ Eq (iv12.At iv12_ptr) ⋆ Rtail) m4)
      (hTag _ m3 _ _ ⟨calc0, h, s0Bs, scr48, aadBs, ct, _,
        hcalc0L, AesBlock.toBytes_length _, hscr48L, haadMax, hctL ▸ hptMax, rfl, by rw [hctL],
        by framecalc using hm3,
        fun scr48' m4 hscr48'L hm4 =>
          ⟨scr48', hscr48'L, by dsimp only [tag16, gcmTagWithRks, h, s0Bs]; framecalc using hm4⟩⟩)
      fun m4 ⟨scr48', hscr48'L, hm4⟩ => ?_
    t_wp_unfold
    have htagSp := eq_At_split2 ws (bs := tag16) (k := tagLen) (by omega) (by omega)
    have htagTkL : (tag16.take tagLen).length = tagLen := List.length_take_of_le (by omega)
    rw [htagSp] at hm4
    refine bssl_wp_call3_void (fun m5 =>
        (Eq ((tag16.take tagLen).At (out + BitVec.ofNat 64 ptBs.length)) ⋆
         Eq ((tag16.take tagLen).At ws) ⋆
         Eq ((tag16.drop tagLen).At (ws + BitVec.ofNat 64 tagLen)) ⋆
         Eq (h.toBytes.At tag_ws) ⋆ Eq (s0Bs.At (tag_ws + 16)) ⋆ Eq (scr48'.At (tag_ws + 32)) ⋆
         Eq (aadBs.At aad) ⋆ Eq (ct.At out) ⋆ word8Array rk_buf (encodeRks rks) ⋆
         Eq ((iv12 ++ u32ToBEBytes (2#32).toNat).At j0_ws) ⋆ Eq (ws128'.At (j0_ws + 16)) ⋆
         Eq (key.At cfg) ⋆ Eq (iv12.At iv12_ptr) ⋆ Rtail) m5)
      (hCopy _ m4 _ _ ⟨tagSlotBs, tag16.take tagLen, _, by rw [htagSlotL, htagTkL],
        by omega, by dsimp only [Arg.val]; rw [htagTkL],
        by dsimp only [Arg.val]; framecalc using hm4,
        fun m5 hm5 => by dsimp only [Arg.val] at hm5 ⊢; framecalc using hm5⟩)
      fun m5 hm5 => ?_
    obtain ⟨hwsFullL, hwsRe⟩ := bssl_ws_full_collapse is256 ws htag16L (hrksEq ▸ hrksLen) hiv
      hws128'L (AesBlock.toBytes_length _) hscr48'L
    let wsFull := tag16 ++ bytesN 8 (encodeRks rks) ++
      ((iv12 ++ u32ToBEBytes (2#32).toNat) ++ ws128') ++ (h.toBytes ++ s0Bs ++ scr48')
    have hmZero : (Eq (wsFull.At ws) ⋆
        (Eq (ct.At out) ⋆ Eq ((tag16.take tagLen).At (out + BitVec.ofNat 64 ptBs.length)) ⋆
         Eq (key.At cfg) ⋆ Eq (iv12.At iv12_ptr) ⋆ Eq (aadBs.At aad) ⋆ Rtail)) m5 := by
      have hm5' : ((Eq ((tag16.take tagLen).At ws) ⋆
          Eq ((tag16.drop tagLen).At (ws + BitVec.ofNat 64 tagLen))) ⋆
          (word8Array rk_buf (encodeRks rks) ⋆
           Eq ((iv12 ++ u32ToBEBytes (2#32).toNat).At j0_ws) ⋆ Eq (ws128'.At (j0_ws + 16)) ⋆
           Eq (h.toBytes.At tag_ws) ⋆ Eq (s0Bs.At (tag_ws + 16)) ⋆ Eq (scr48'.At (tag_ws + 32)) ⋆
           Eq (ct.At out) ⋆ Eq ((tag16.take tagLen).At (out + BitVec.ofNat 64 ptBs.length)) ⋆
           Eq (key.At cfg) ⋆ Eq (iv12.At iv12_ptr) ⋆ Eq (aadBs.At aad) ⋆ Rtail)) m5 := by
        framecalc using hm5
      rw [← htagSp] at hm5'
      dsimp only [wsFull, rks]; rw [← hwsRe]; framecalc using hm5'
    refine bssl_wp_call2_void (fun m6 =>
        (Eq ((List.replicate workBytesNat 0).At ws) ⋆
         (Eq (ct.At out) ⋆ Eq ((tag16.take tagLen).At (out + BitVec.ofNat 64 ptBs.length)) ⋆
          Eq (key.At cfg) ⋆ Eq (iv12.At iv12_ptr) ⋆ Eq (aadBs.At aad) ⋆ Rtail)) m6)
      (hZero _ m5 _ _ ⟨wsFull, _, by rw [hwsFullL]; exact hwbLt,
        by dsimp only [Arg.val]; rw [hwsFullL],
        by dsimp only [Arg.val]; exact hmZero,
        fun m6 hm6 => by dsimp only [Arg.val] at hm6 ⊢; rwa [hwsFullL] at hm6⟩)
      fun m6 hm6 => ?_
    t_wp_unfold
    have hmReg := eq_At_to_region_sep (List.length_replicate (n := workBytesNat)) hm6
    obtain ⟨m', hsep, hm'⟩ := sep_region_reclaim (by framecalc using hmReg :
      ((Eq (ct.At out) ⋆ Eq ((tag16.take tagLen).At (out + BitVec.ofNat 64 ptBs.length)) ⋆
        Eq (key.At cfg) ⋆ Eq (iv12.At iv12_ptr) ⋆ Eq (aadBs.At aad) ⋆ Rtail) ⋆
       region ws workBytesNat) m6)
    have hmergeOut : (Eq (ct.At out) ⋆
        Eq ((tag16.take tagLen).At (out + BitVec.ofNat 64 ptBs.length))) =
        Eq ((ct ++ tag16.take tagLen).At out) := by
      rw [eq_append_At out ct (tag16.take tagLen)
        (by rw [hctL, htagTkL]; unfold gcmMaxPtBytes at hptMax; omega), hctL]
    have hmOut : (Eq ((aesGcmSealVarTag is256 key iv12 aadBs ptBs tagLen).At out) ⋆
        Eq (key.At cfg) ⋆ Eq (iv12.At iv12_ptr) ⋆ Eq (aadBs.At aad) ⋆ Rtail) m' := by
      rw [← hsealedEq, ← hmergeOut]; framecalc using hm'
    exact hdone (1#64, ()) m6 ⟨m', hsep, hQ m' hmOut⟩

/-- 4-case BoringSSL-fidelity functional WP proof for `$aes{128,256}_gcm_bssl_seal`. -/
public theorem aesGcmBsslSeal_wp (is256 : Bool) (Γ : Env)
    (hAlias : ∀ args m Q X, gcmCheckAliasSpec args m Q X →
      Γ "gcm_check_alias" [i64, i64, i64, i64] [i64] args m Q X)
    (hExp128 : is256 = false → ∀ args m Q X, aes128ExpandKeySpec args m Q X →
      Γ "aes128_expand_key" [i64, i64] [] args m Q X)
    (hExp256 : is256 = true → ∀ args m Q X, aes256ExpandKeySpec args m Q X →
      Γ "aes256_expand_key" [i64, i64] [] args m Q X)
    (hEnc : ∀ args m Q X, aesEncrypt4BlocksRoundsSpec args m Q X →
      Γ "aes_encrypt_4blocks_rounds" [i64, i64, i64, i64] [] args m Q X)
    (hGctr : ∀ args m Q X, gcmGctrCoreBsslSpec args m Q X →
      Γ "gcm_gctr_core" [i64, i64, i64, i64, i64, i64] [] args m Q X)
    (hTag : ∀ args m Q X, gcmTagCoreSpec args m Q X →
      Γ "gcm_tag_core" [i64, i64, i64, i64, i64, i64] [] args m Q X)
    (hCopy : ∀ args m Q X, gcmCopyBytesSpec args m Q X →
      Γ "gcm_copy_bytes" [i64, i64, i64] [] args m Q X)
    (hZero : ∀ args m Q X, gcmMemzeroSpec args m Q X →
      Γ "gcm_memzero" [i64, i64] [] args m Q X) :
    ∀ args m Q X, aesGcmBsslSealSpec is256 args m Q X →
      Func.wp Γ (aesGcmBsslSealBody is256) args m Q X := by
  rintro ⟨out, cfg, aad, aad_len, pt, pt_len, ⟨⟩⟩ m Q X
    ⟨key, iv12, nonceLen, tagLen, maxOutLen, Rcfg, hk, hiv, hnl, htl, hmo, hmCfg, hCases⟩
  obtain ⟨l1, l2, l3⟩ := bssl_cfg_load3 is256 cfg hk hiv hnl htl hmo hmCfg
  dsimp only [Func.wp, aesGcmBsslSealBody]; t_wp_unfold
  refine ⟨BitVec.ofNat 64 nonceLen, l1, BitVec.ofNat 64 tagLen, l2,
    BitVec.ofNat 64 maxOutLen, l3, ?_⟩
  let aliasRes : BitVec 64 :=
    if gcmCheckAliasB pt pt_len out (BitVec.ofNat 64 maxOutLen) then 1#64 else 0#64
  refine bssl_wp_call4_ret1 (fun (rc, ()) m' => rc = aliasRes ∧ m' = m)
    (hAlias _ m _ _ ⟨rfl, rfl⟩) fun rc m' ⟨hrc, hm'⟩ => ?_
  subst m'; subst hrc; t_wp_unfold
  rcases hCases with
    ⟨halF, hQ⟩ |
    ⟨halT, hBad, oldOut, R, holdL, hm, hQ⟩ |
    ⟨halT, rfl, htagLo, htagHi, oldOut, aadBs, ptBs, R, holdL, hneedLe, haadMax, hptMax,
      rfl, rfl, hm, hQ⟩ |
    ⟨rfl, rfl, htagLo, htagHi, ptBs, tailOut, aadBs, R, htotL, htagLe, haadMax, hptMax,
      rfl, rfl, hm, hQ⟩
  · -- Case 1: partial overlap -> fail-closed without touching memory
    have ha0 : aliasRes = 0#64 := by simp [aliasRes, halF]
    refine ⟨fun _ => hQ, fun hne => absurd ha0 hne⟩
  · -- Case 2: valid alias + early error -> zeroize out[0..maxOutLen), return 0
    have ha1 : aliasRes = 1#64 := by simp [aliasRes, halT]
    refine ⟨fun h => by rw [ha1] at h; exact absurd h (by decide), fun _ => ?_⟩
    refine wp_join_group (fun () m1 => m1 = m)
      (fun _ () m1 hm1 => by
        subst m1; dsimp only [Blocks.get_here]
        refine bssl_wp_call2_void (fun m2 =>
            (Eq ((List.replicate maxOutLen 0).At out) ⋆
             Eq ((if is256 then aes256GcmBsslCfg key iv12 nonceLen tagLen maxOutLen
                  else aes128GcmBsslCfg key iv12 nonceLen tagLen maxOutLen).At cfg) ⋆ R) m2)
          (hZero _ m _ _ ⟨oldOut, _, by rw [holdL]; exact hmo, by dsimp only [Arg.val]; rw [holdL],
            by dsimp only [Arg.val]; framecalc using hm,
            fun m2 hm2 => by dsimp only [Arg.val] at hm2 ⊢; rw [holdL] at hm2; framecalc using hm2⟩)
          fun m2 hm2 => by t_wp_unfold; exact hQ m2 hm2)
      fun J hJ => by
        t_wp_unfold
        refine ⟨fun _ => hJ () m rfl, fun hn12 =>
          ⟨fun _ => hJ () m rfl, fun htlo =>
            ⟨fun _ => hJ () m rfl, fun hthi =>
              ⟨fun _ => hJ () m rfl, fun haad =>
                ⟨fun _ => hJ () m rfl, fun hpt =>
                  ⟨fun _ => hJ () m rfl, fun hsmall => ?_⟩⟩⟩⟩⟩⟩
        have hnl12 : nonceLen = 12 := by
          have := congrArg BitVec.toNat hn12
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnl] at this; exact this
        have htl1 : 1 ≤ tagLen := Classical.byContradiction fun hlt => by
          have ht : (BitVec.ofNat 64 tagLen).ult 1 = true :=
            (bv64_ofNat_ult_iff htl (by decide)).mpr (by omega : tagLen < 1)
          rw [ht] at htlo; cases htlo
        have htl16 : tagLen ≤ 16 := Classical.byContradiction fun hgt => by
          have ht : (16 : BitVec 64).ult (BitVec.ofNat 64 tagLen) = true :=
            (bv64_ofNat_ult_iff (by decide) htl).mpr (by omega : 16 < tagLen)
          rw [ht] at hthi; cases hthi
        have haadOk : aad_len.toNat ≤ gcmMaxAadBytes := Classical.byContradiction fun hgt => by
          have ht : (BitVec.ofNat 64 gcmMaxAadBytes).ult aad_len = true :=
            BitVec.ult_iff_toNat_lt.mpr (by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold gcmMaxAadBytes; decide)]; omega)
          rw [ht] at haad; cases haad
        have hptOk : pt_len.toNat ≤ gcmMaxPtBytes := Classical.byContradiction fun hgt => by
          have ht : (BitVec.ofNat 64 gcmMaxPtBytes).ult pt_len = true :=
            BitVec.ult_iff_toNat_lt.mpr (by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold gcmMaxPtBytes; decide)]; omega)
          rw [ht] at hpt; cases hpt
        have hneedOk : pt_len.toNat + tagLen ≤ maxOutLen := Classical.byContradiction fun hgt => by
          have haddNat : (pt_len + BitVec.ofNat 64 tagLen).toNat = pt_len.toNat + tagLen := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htl,
              Nat.mod_eq_of_lt (by unfold gcmMaxPtBytes at hptOk; omega)]
          have ht : (BitVec.ofNat 64 maxOutLen).ult (pt_len + BitVec.ofNat 64 tagLen) = true :=
            BitVec.ult_iff_toNat_lt.mpr (by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmo, haddNat]; omega)
          rw [ht] at hsmall; cases hsmall
        dsimp only [gcmBsslSealBadArgs] at hBad; omega
  · -- Case 3: disjoint valid seal
    have ha1 : aliasRes = 1#64 := by simp [aliasRes, halT]
    refine ⟨fun h => by rw [ha1] at h; exact absurd h (by decide), fun _ => ?_⟩
    have hptLt : ptBs.length < 2 ^ 64 := by unfold gcmMaxPtBytes at hptMax; omega
    have haadLt : aadBs.length < 2 ^ 64 := by unfold gcmMaxAadBytes at haadMax; omega
    refine wp_join_group (fun () _ => False) (fun _ () _ hf => False.elim hf) fun _ _ => by
      t_wp_unfold
      have htlF : (BitVec.ofNat 64 tagLen).ult 1#64 = false :=
        bssl_ult_ofNat_false htl (by decide) htagLo
      have hthF : (16#64).ult (BitVec.ofNat 64 tagLen) = false :=
        bssl_ult_ofNat_false (by decide) htl htagHi
      have haF : (BitVec.ofNat 64 gcmMaxAadBytes).ult (BitVec.ofNat 64 aadBs.length) = false :=
        bssl_ult_ofNat_false (by unfold gcmMaxAadBytes; decide) haadLt haadMax
      have hpF : (BitVec.ofNat 64 gcmMaxPtBytes).ult (BitVec.ofNat 64 ptBs.length) = false :=
        bssl_ult_ofNat_false (by unfold gcmMaxPtBytes; decide) hptLt hptMax
      have hsmF : (BitVec.ofNat 64 maxOutLen).ult
          (BitVec.ofNat 64 ptBs.length + BitVec.ofNat 64 tagLen) = false := by
        rw [bv64_add_ofNat_nat]
        exact bssl_ult_ofNat_false hmo (by omega) hneedLe
      refine ⟨fun h => absurd rfl h, fun _ =>
        ⟨fun h => Bool.noConfusion (htlF.symm.trans h), fun _ =>
          ⟨fun h => Bool.noConfusion (hthF.symm.trans h), fun _ =>
            ⟨fun h => Bool.noConfusion (haF.symm.trans h), fun _ =>
              ⟨fun h => Bool.noConfusion (hpF.symm.trans h), fun _ =>
                ⟨fun h => Bool.noConfusion (hsmF.symm.trans h), fun _ => ?_⟩⟩⟩⟩⟩⟩
      have hcfgSp := aesGcmBsslCfg_split is256 cfg hk hiv (nonceLen := 12) (tagLen := tagLen)
        (by decide) htl hmo
      dsimp only at hcfgSp
      have hOutSp1 := eq_At_split2 out (bs := oldOut) (k := ptBs.length) (by omega) (by omega)
      have hOutSp2 := eq_At_split2 (out + BitVec.ofNat 64 ptBs.length)
        (bs := oldOut.drop ptBs.length) (k := tagLen) (by rw [List.length_drop]; omega)
        (by rw [List.length_drop]; omega)
      rw [List.drop_drop] at hOutSp2
      let Rtail := Eq ((oldOut.drop (ptBs.length + tagLen)).At
          (out + BitVec.ofNat 64 ptBs.length + BitVec.ofNat 64 tagLen)) ⋆
        word8Array (cfg + (if is256 then 44#64 else 28#64)) [BitVec.ofNat 64 12] ⋆
        word8Array (cfg + (if is256 then 52#64 else 36#64)) [BitVec.ofNat 64 tagLen] ⋆
        word8Array (cfg + (if is256 then 60#64 else 44#64)) [BitVec.ofNat 64 maxOutLen] ⋆ R
      refine aesGcmBsslSeal_valid_wp is256 Γ hExp128 hExp256 hEnc hGctr hTag hCopy hZero
        hk hiv htagLo htagHi hmo haadMax hptMax
        (List.length_take_of_le (l := oldOut.drop ptBs.length)
          (by rw [List.length_drop, holdL]; omega))
        (Rtail := Rtail)
        (Or.inl ⟨oldOut.take ptBs.length, List.length_take_of_le (by omega),
          by rw [hcfgSp, hOutSp1, hOutSp2] at hm; dsimp only [Rtail]; framecalc using hm,
          fun m' hm' => ?_⟩)
      have hsealedL : (aesGcmSealVarTag is256 key iv12 aadBs ptBs tagLen).length =
          ptBs.length + tagLen := aesGcmSealVarTag_length is256 key iv12 aadBs ptBs tagLen htagHi
      have hOutMerge :
          (Eq ((aesGcmSealVarTag is256 key iv12 aadBs ptBs tagLen).At out) ⋆
           Eq ((oldOut.drop (ptBs.length + tagLen)).At
             (out + BitVec.ofNat 64 ptBs.length + BitVec.ofNat 64 tagLen))) =
          Eq ((aesGcmSealVarTag is256 key iv12 aadBs ptBs tagLen ++
            oldOut.drop (ptBs.length + tagLen)).At out) := by
        rw [eq_append_At out _ _ (by rw [hsealedL, List.length_drop]; omega), hsealedL,
          BitVec.add_assoc, bv64_add_ofNat_nat]
      exact hQ m' (by
        dsimp only [Rtail] at hm'; rw [hcfgSp, ← hOutMerge]; framecalc using hm')
  · -- Case 4: exact in-place (out = pt) valid seal
    have halT : gcmCheckAliasB out (BitVec.ofNat 64 ptBs.length) out
        (BitVec.ofNat 64 maxOutLen) = true := gcmCheckAliasB_same _ _ _
    have ha1 : aliasRes = 1#64 := by simp [aliasRes, halT]
    refine ⟨fun h => by rw [ha1] at h; exact absurd h (by decide), fun _ => ?_⟩
    have hptLt : ptBs.length < 2 ^ 64 := by unfold gcmMaxPtBytes at hptMax; omega
    have haadLt : aadBs.length < 2 ^ 64 := by unfold gcmMaxAadBytes at haadMax; omega
    refine wp_join_group (fun () _ => False) (fun _ () _ hf => False.elim hf) fun _ _ => by
      t_wp_unfold
      have htlF : (BitVec.ofNat 64 tagLen).ult 1#64 = false :=
        bssl_ult_ofNat_false htl (by decide) htagLo
      have hthF : (16#64).ult (BitVec.ofNat 64 tagLen) = false :=
        bssl_ult_ofNat_false (by decide) htl htagHi
      have haF : (BitVec.ofNat 64 gcmMaxAadBytes).ult (BitVec.ofNat 64 aadBs.length) = false :=
        bssl_ult_ofNat_false (by unfold gcmMaxAadBytes; decide) haadLt haadMax
      have hpF : (BitVec.ofNat 64 gcmMaxPtBytes).ult (BitVec.ofNat 64 ptBs.length) = false :=
        bssl_ult_ofNat_false (by unfold gcmMaxPtBytes; decide) hptLt hptMax
      have hsmF : (BitVec.ofNat 64 maxOutLen).ult
          (BitVec.ofNat 64 ptBs.length + BitVec.ofNat 64 tagLen) = false := by
        rw [bv64_add_ofNat_nat]
        exact bssl_ult_ofNat_false hmo (by omega) (by omega)
      refine ⟨fun h => absurd rfl h, fun _ =>
        ⟨fun h => Bool.noConfusion (htlF.symm.trans h), fun _ =>
          ⟨fun h => Bool.noConfusion (hthF.symm.trans h), fun _ =>
            ⟨fun h => Bool.noConfusion (haF.symm.trans h), fun _ =>
              ⟨fun h => Bool.noConfusion (hpF.symm.trans h), fun _ =>
                ⟨fun h => Bool.noConfusion (hsmF.symm.trans h), fun _ => ?_⟩⟩⟩⟩⟩⟩
      have hcfgSp := aesGcmBsslCfg_split is256 cfg hk hiv (nonceLen := 12) (tagLen := tagLen)
        (by decide) htl hmo
      dsimp only at hcfgSp
      have hOutSp1 := eq_append_At out ptBs tailOut (by omega)
      have hOutSp2 := eq_At_split2 (out + BitVec.ofNat 64 ptBs.length)
        (bs := tailOut) (k := tagLen) htagLe (by omega)
      let Rtail := Eq ((tailOut.drop tagLen).At
          (out + BitVec.ofNat 64 ptBs.length + BitVec.ofNat 64 tagLen)) ⋆
        word8Array (cfg + (if is256 then 44#64 else 28#64)) [BitVec.ofNat 64 12] ⋆
        word8Array (cfg + (if is256 then 52#64 else 36#64)) [BitVec.ofNat 64 tagLen] ⋆
        word8Array (cfg + (if is256 then 60#64 else 44#64)) [BitVec.ofNat 64 maxOutLen] ⋆ R
      refine aesGcmBsslSeal_valid_wp is256 Γ hExp128 hExp256 hEnc hGctr hTag hCopy hZero
        hk hiv htagLo htagHi hmo haadMax hptMax
        (List.length_take_of_le htagLe) (Rtail := Rtail)
        (Or.inr ⟨rfl,
          by rw [hcfgSp, hOutSp1, hOutSp2] at hm; dsimp only [Rtail]; framecalc using hm,
          fun m' hm' => ?_⟩)
      have hsealedL : (aesGcmSealVarTag is256 key iv12 aadBs ptBs tagLen).length =
          ptBs.length + tagLen := aesGcmSealVarTag_length is256 key iv12 aadBs ptBs tagLen htagHi
      have hOutMerge :
          (Eq ((aesGcmSealVarTag is256 key iv12 aadBs ptBs tagLen).At out) ⋆
           Eq ((tailOut.drop tagLen).At
             (out + BitVec.ofNat 64 ptBs.length + BitVec.ofNat 64 tagLen))) =
          Eq ((aesGcmSealVarTag is256 key iv12 aadBs ptBs tagLen ++
            tailOut.drop tagLen).At out) := by
        rw [eq_append_At out _ _ (by rw [hsealedL, List.length_drop]; omega), hsealedL,
          BitVec.add_assoc, bv64_add_ofNat_nat]
      exact hQ m' (by
        dsimp only [Rtail] at hm'; rw [hcfgSp, ← hOutMerge]; framecalc using hm')

public theorem aes128GcmBsslSeal_wp (Γ : Env)
    (hAlias : ∀ args m Q X, gcmCheckAliasSpec args m Q X →
      Γ "gcm_check_alias" [i64, i64, i64, i64] [i64] args m Q X)
    (hExp128 : ∀ args m Q X, aes128ExpandKeySpec args m Q X →
      Γ "aes128_expand_key" [i64, i64] [] args m Q X)
    (hEnc : ∀ args m Q X, aesEncrypt4BlocksRoundsSpec args m Q X →
      Γ "aes_encrypt_4blocks_rounds" [i64, i64, i64, i64] [] args m Q X)
    (hGctr : ∀ args m Q X, gcmGctrCoreBsslSpec args m Q X →
      Γ "gcm_gctr_core" [i64, i64, i64, i64, i64, i64] [] args m Q X)
    (hTag : ∀ args m Q X, gcmTagCoreSpec args m Q X →
      Γ "gcm_tag_core" [i64, i64, i64, i64, i64, i64] [] args m Q X)
    (hCopy : ∀ args m Q X, gcmCopyBytesSpec args m Q X →
      Γ "gcm_copy_bytes" [i64, i64, i64] [] args m Q X)
    (hZero : ∀ args m Q X, gcmMemzeroSpec args m Q X →
      Γ "gcm_memzero" [i64, i64] [] args m Q X) :
    ∀ args m Q X, aesGcmBsslSealSpec false args m Q X →
      Func.wp Γ aes128GcmBsslSealFn.body args m Q X :=
  aesGcmBsslSeal_wp false Γ hAlias (fun _ => hExp128) (fun h => Bool.noConfusion h)
    hEnc hGctr hTag hCopy hZero

public theorem aes256GcmBsslSeal_wp (Γ : Env)
    (hAlias : ∀ args m Q X, gcmCheckAliasSpec args m Q X →
      Γ "gcm_check_alias" [i64, i64, i64, i64] [i64] args m Q X)
    (hExp256 : ∀ args m Q X, aes256ExpandKeySpec args m Q X →
      Γ "aes256_expand_key" [i64, i64] [] args m Q X)
    (hEnc : ∀ args m Q X, aesEncrypt4BlocksRoundsSpec args m Q X →
      Γ "aes_encrypt_4blocks_rounds" [i64, i64, i64, i64] [] args m Q X)
    (hGctr : ∀ args m Q X, gcmGctrCoreBsslSpec args m Q X →
      Γ "gcm_gctr_core" [i64, i64, i64, i64, i64, i64] [] args m Q X)
    (hTag : ∀ args m Q X, gcmTagCoreSpec args m Q X →
      Γ "gcm_tag_core" [i64, i64, i64, i64, i64, i64] [] args m Q X)
    (hCopy : ∀ args m Q X, gcmCopyBytesSpec args m Q X →
      Γ "gcm_copy_bytes" [i64, i64, i64] [] args m Q X)
    (hZero : ∀ args m Q X, gcmMemzeroSpec args m Q X →
      Γ "gcm_memzero" [i64, i64] [] args m Q X) :
    ∀ args m Q X, aesGcmBsslSealSpec true args m Q X →
      Func.wp Γ aes256GcmBsslSealFn.body args m Q X :=
  aesGcmBsslSeal_wp true Γ hAlias (fun h => Bool.noConfusion h) (fun _ => hExp256)
    hEnc hGctr hTag hCopy hZero


/-! ## 6. BoringSSL-Fidelity Open & In-Place Entry WP Proofs -/

private theorem aesGcmOpenVarTag_eq_ite (is256 : Bool) (key iv12 aadBs ctBs tagInBs : List UInt8)
    (tagLen : Nat) (htagInL : tagInBs.length = tagLen) :
    let rks := aesGcmExpandKey is256 key
    let expectedTag := gcmTagWithRks rks iv12 aadBs ctBs
    let tagOk : Bool := tagInBs == expectedTag.take tagLen
    aesGcmOpenVarTag is256 key iv12 aadBs ctBs tagInBs tagLen =
      if tagOk then some (gctrWithRks rks iv12 2#32 ctBs) else none := by
  simp only [aesGcmOpenVarTag, htagInL, beq_self_eq_true, Bool.true_and]

private theorem drop_append_eq_of_len_eq {α : Type} {a b c : List α} {n : Nat}
    (hlen : a.length = b.length) (hle : a.length ≤ n) :
    (a ++ c).drop n = (b ++ c).drop n := by
  simp only [List.drop_append, hlen, List.drop_eq_nil_of_le (by omega : a.length ≤ n),
    List.drop_eq_nil_of_le (by omega : b.length ≤ n), List.nil_append]

private theorem aesGcmBsslOpen_disjoint_wp (is256 : Bool) (Γ : Env)
    (hExp128 : is256 = false → ∀ args m Q X, aes128ExpandKeySpec args m Q X →
      Γ "aes128_expand_key" [i64, i64] [] args m Q X)
    (hExp256 : is256 = true → ∀ args m Q X, aes256ExpandKeySpec args m Q X →
      Γ "aes256_expand_key" [i64, i64] [] args m Q X)
    (hEnc : ∀ args m Q X, aesEncrypt4BlocksRoundsSpec args m Q X →
      Γ "aes_encrypt_4blocks_rounds" [i64, i64, i64, i64] [] args m Q X)
    (hTag : ∀ args m Q X, gcmTagCoreSpec args m Q X →
      Γ "gcm_tag_core" [i64, i64, i64, i64, i64, i64] [] args m Q X)
    (hEqN : ∀ args m Q X, gcmCtEqNSpec args m Q X →
      Γ "gcm_ct_eq_n" [i64, i64, i64] [i64] args m Q X)
    (hGctr : ∀ args m Q X, gcmGctrCoreBsslSpec args m Q X →
      Γ "gcm_gctr_core" [i64, i64, i64, i64, i64, i64] [] args m Q X)
    (hMask : ∀ args m Q X, gcmCtMaskBytesSpec args m Q X →
      Γ "gcm_ct_mask_bytes" [i64, i64, .bool] [] args m Q X)
    (hZero : ∀ args m Q X, gcmMemzeroSpec args m Q X →
      Γ "gcm_memzero" [i64, i64] [] args m Q X)
    {out cfg aad ct_tag : BitVec 64} {key iv12 oldOut aadBs ctTagBs : List UInt8}
    {tagLen ctLen maxOutLen : Nat} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hk : key.length = if is256 then 32 else 16) (hiv : iv12.length = 12)
    (htagLo : 1 ≤ tagLen) (htagHi : tagLen ≤ 16) (hmo : maxOutLen < 2 ^ 64)
    (hctTagL : ctTagBs.length = ctLen + tagLen) (holdL : oldOut.length = maxOutLen)
    (hctLeMo : ctLen ≤ maxOutLen) (haadMax : aadBs.length ≤ gcmMaxAadBytes)
    (hctMax : ctLen ≤ gcmMaxPtBytes)
    (hm : (Eq (oldOut.At out) ⋆
      Eq ((if is256 then aes256GcmBsslCfg key iv12 12 tagLen maxOutLen
           else aes128GcmBsslCfg key iv12 12 tagLen maxOutLen).At cfg) ⋆
      Eq (aadBs.At aad) ⋆ Eq (ctTagBs.At ct_tag) ⋆ R) m)
    (hQ : ∀ m',
      let opened := aesGcmOpenVarTag is256 key iv12 aadBs
        (ctTagBs.take ctLen) (ctTagBs.drop ctLen) tagLen
      let rc : BitVec 64 := if opened.isSome then 1#64 else 0#64
      let outBs := match opened with
        | some pt => pt ++ oldOut.drop ctLen
        | none => List.replicate maxOutLen 0
      (Eq (outBs.At out) ⋆
       Eq ((if is256 then aes256GcmBsslCfg key iv12 12 tagLen maxOutLen
            else aes128GcmBsslCfg key iv12 12 tagLen maxOutLen).At cfg) ⋆
       Eq (aadBs.At aad) ⋆ Eq (ctTagBs.At ct_tag) ⋆ R) m' → Q (rc, ()) m') :
    wp Γ Q X
      (openStackBody is256 out cfg aad (BitVec.ofNat 64 aadBs.length) ct_tag
        (BitVec.ofNat 64 ctLen) (BitVec.ofNat 64 tagLen) (BitVec.ofNat 64 maxOutLen)) m := by
  dsimp only [openStackBody]
  let ivOff : BitVec 64 := if is256 then 32#64 else 16#64
  let rkN : Nat := if is256 then aes256GcmRkBytes else aes128GcmRkBytes
  let rkBytes : BitVec 64 := BitVec.ofNat 64 rkN
  let workBytesNat : Nat := if is256 then aes256GcmOpenWorkBytes else aes128GcmOpenWorkBytes
  have hctLt : ctLen < 2 ^ 64 := by unfold gcmMaxPtBytes at hctMax; omega
  have hwbLt : workBytesNat < 2 ^ 64 := by
    cases is256 <;> simp [workBytesNat, aes128GcmOpenWorkBytes, aes256GcmOpenWorkBytes]
  refine ⟨⟨by cases is256 <;> decide, by decide, by cases is256 <;> decide⟩,
    fun ws bs _ hbs m_all hm_all done hdone => ?_⟩
  obtain ⟨calc0, rk0Bs, j0_0, tag0, hcalc0L, hrk0L, hj0_0L, htag0L, hwsSplit⟩ :=
    stackalloc_ws_split is256 ws hbs
  have hcfgSp := aesGcmBsslCfg_split is256 cfg hk hiv (nonceLen := 12) (tagLen := tagLen)
    (by decide) (by omega) hmo
  dsimp only at hcfgSp
  have hctSp := eq_At_split2 ct_tag (bs := ctTagBs) (k := ctLen) (by omega)
    (by rw [hctTagL]; unfold gcmMaxPtBytes at hctMax; omega)
  have houtSp := eq_At_split2 out (bs := oldOut) (k := ctLen) (by omega) (by omega)
  let ctBs := ctTagBs.take ctLen; let tagInBs := ctTagBs.drop ctLen
  have hctBsL : ctBs.length = ctLen := List.length_take_of_le (by omega)
  have htagInL : tagInBs.length = tagLen := by rw [List.length_drop, hctTagL]; omega
  let tag_in := ct_tag + BitVec.ofNat 64 ctLen
  let rk_buf := ws + 16#64; let iv12_ptr := cfg + ivOff
  let j0_ws := rk_buf + rkBytes; let tag_ws := j0_ws + 144#64
  let RcfgTail := word8Array (cfg + (if is256 then 44#64 else 28#64)) [BitVec.ofNat 64 12] ⋆
    word8Array (cfg + (if is256 then 52#64 else 36#64)) [BitVec.ofNat 64 tagLen] ⋆
    word8Array (cfg + (if is256 then 60#64 else 44#64)) [BitVec.ofNat 64 maxOutLen] ⋆ R
  have hmAll := sep_eq_m_elim hm hm_all
  rw [hwsSplit, hcfgSp, hctSp, houtSp] at hmAll
  t_wp_unfold
  refine bssl_callExpandKeyK_spec is256 hExp128 hExp256 hrk0L hk
    (by dsimp only [RcfgTail, ctBs, tagInBs]; framecalc using hmAll :
      (Eq (rk0Bs.At rk_buf) ⋆ Eq (key.At cfg) ⋆
       (Eq (calc0.At ws) ⋆ Eq (j0_0.At j0_ws) ⋆ Eq (tag0.At tag_ws) ⋆
        Eq ((oldOut.take ctLen).At out) ⋆
        Eq ((oldOut.drop ctLen).At (out + BitVec.ofNat 64 ctLen)) ⋆
        Eq (iv12.At iv12_ptr) ⋆ Eq (aadBs.At aad) ⋆ Eq (ctBs.At ct_tag) ⋆ Eq (tagInBs.At tag_in) ⋆
        RcfgTail)) m_all)
    fun m1 hm1 => ?_
  obtain ⟨rk0, rkFin, mid, hmid1, hmid32, _, hrksEq, hrksLen, hmrEq⟩ :=
    bssl_gcm_rks_parts is256 key
  let rks := rk0 :: (mid ++ [rkFin])
  rw [hmrEq]
  refine bssl_gcmInitWsK_spec hEnc hmid1 hmid32 hiv hj0_0L htag0L
    (by rw [← hrksEq]; framecalc using hm1)
    fun ws128 scr48 m2 hws128L hscr48L hm2 => ?_
  let h := GhashBlock.ofBytes (aesEncryptWithRks rks AesBlock.zero).toBytes
  let s0Bs := (aesEncryptWithRks rks (inc32Block iv12 1#32)).toBytes
  let expectedTag := gcmTagWithRks rks iv12 aadBs ctBs
  have hexpL : expectedTag.length = 16 := gcmTagWithRks_length _ _ _ _
  refine wp_call6_void (fun m3 => ∃ l : List UInt8, l.length = 48 ∧
      (Eq (expectedTag.At ws) ⋆ Eq (h.toBytes.At tag_ws) ⋆ Eq (s0Bs.At (tag_ws + 16)) ⋆
       Eq (l.At (tag_ws + 32)) ⋆ Eq (aadBs.At aad) ⋆ Eq (ctBs.At ct_tag) ⋆
       Eq ((oldOut.take ctLen).At out) ⋆ Eq ((oldOut.drop ctLen).At (out + BitVec.ofNat 64 ctLen)) ⋆
       word8Array rk_buf (encodeRks rks) ⋆ Eq ((iv12 ++ u32ToBEBytes (2#32).toNat).At j0_ws) ⋆
       Eq (ws128.At (j0_ws + 16)) ⋆ Eq (key.At cfg) ⋆ Eq (iv12.At iv12_ptr) ⋆
       Eq (tagInBs.At tag_in) ⋆ RcfgTail) m3)
    (hTag _ m2 _ _ ⟨calc0, h, s0Bs, scr48, aadBs, ctBs, _,
      hcalc0L, AesBlock.toBytes_length _, hscr48L, haadMax, hctBsL ▸ hctMax, rfl, by rw [hctBsL],
      by framecalc using hm2,
      fun scr48' m3 hscr48'L hm3 =>
        ⟨scr48', hscr48'L, by
          dsimp only [expectedTag, gcmTagWithRks, h, s0Bs, RcfgTail] at hm3 ⊢
          framecalc using hm3⟩⟩)
    fun m3 ⟨scr48', hscr48'L, hm3⟩ => ?_
  have hexpSp := eq_At_split2 ws (bs := expectedTag) (k := tagLen) (by omega) (by omega)
  let tagOk : Bool := tagInBs == expectedTag.take tagLen
  let okWord : BitVec 64 := if tagOk then 1#64 else 0#64
  rw [hexpSp] at hm3
  refine bssl_wp_call3_ret1 (fun (rc, ()) m4 => rc = okWord ∧
      (Eq (tagInBs.At tag_in) ⋆ Eq ((expectedTag.take tagLen).At ws) ⋆
       Eq ((expectedTag.drop tagLen).At (ws + BitVec.ofNat 64 tagLen)) ⋆
       Eq (h.toBytes.At tag_ws) ⋆ Eq (s0Bs.At (tag_ws + 16)) ⋆ Eq (scr48'.At (tag_ws + 32)) ⋆
       Eq (aadBs.At aad) ⋆ Eq (ctBs.At ct_tag) ⋆ Eq ((oldOut.take ctLen).At out) ⋆
       Eq ((oldOut.drop ctLen).At (out + BitVec.ofNat 64 ctLen)) ⋆
       word8Array rk_buf (encodeRks rks) ⋆ Eq ((iv12 ++ u32ToBEBytes (2#32).toNat).At j0_ws) ⋆
       Eq (ws128.At (j0_ws + 16)) ⋆ Eq (key.At cfg) ⋆ Eq (iv12.At iv12_ptr) ⋆ RcfgTail) m4)
    (hEqN _ m3 _ _ ⟨tagInBs, expectedTag.take tagLen, _,
      by rw [htagInL, List.length_take_of_le (by omega)], by omega,
      by dsimp only [Arg.val]; rw [htagInL],
      by dsimp only [Arg.val]; framecalc using hm3,
      fun m4 hm4 => ⟨rfl, by dsimp only [Arg.val, RcfgTail] at hm4 ⊢; framecalc using hm4⟩⟩)
    fun ok m4 ⟨hokEq, hm4⟩ => ?_
  subst hokEq; t_wp_unfold
  let ptDec := gctrWithRks rks iv12 2#32 ctBs
  have hptDecL : ptDec.length = ctLen := (gctrWithRks_length _ _ _ _).trans hctBsL
  refine wp_call6_void (fun m5 => ∃ l : List UInt8, l.length = 128 ∧
      (Eq (ptDec.At out) ⋆ Eq (ctBs.At ct_tag) ⋆ word8Array rk_buf (encodeRks rks) ⋆
       Eq ((iv12 ++ u32ToBEBytes (2#32).toNat).At j0_ws) ⋆ Eq (l.At (j0_ws + 16)) ⋆
       Eq ((oldOut.drop ctLen).At (out + BitVec.ofNat 64 ctLen)) ⋆
       Eq (tagInBs.At tag_in) ⋆ Eq ((expectedTag.take tagLen).At ws) ⋆
       Eq ((expectedTag.drop tagLen).At (ws + BitVec.ofNat 64 tagLen)) ⋆
       Eq (h.toBytes.At tag_ws) ⋆ Eq (s0Bs.At (tag_ws + 16)) ⋆ Eq (scr48'.At (tag_ws + 32)) ⋆
       Eq (aadBs.At aad) ⋆ Eq (key.At cfg) ⋆ Eq (iv12.At iv12_ptr) ⋆ RcfgTail) m5)
    (hGctr _ m4 _ _ (Or.inl ⟨rk0, rkFin, mid, iv12, oldOut.take ctLen, ctBs, ws128, 2#32, _,
      hmid1, hmid32, rfl, hiv, by rw [List.length_take_of_le (by omega), hctBsL],
      by rw [hctBsL]; exact hctLt, by rw [hctBsL], hws128L,
      by framecalc using hm4,
      fun ws128' m5 hws128'L hm5 =>
        ⟨ws128', hws128'L, by dsimp only [RcfgTail] at hm5 ⊢; framecalc using hm5⟩⟩))
    fun m5 ⟨ws128', hws128'L, hm5⟩ => ?_
  t_wp_unfold
  rw [show (okWord == (1 : BitVec 64)) = tagOk by dsimp only [okWord]; cases tagOk <;> rfl]
  let outPre := ptDec ++ oldOut.drop ctLen
  have houtPreL : outPre.length = maxOutLen := by
    dsimp only [outPre]; rw [List.length_append, hptDecL, List.length_drop, holdL]; omega
  have houtMerge : (Eq (ptDec.At out) ⋆ Eq ((oldOut.drop ctLen).At (out + BitVec.ofNat 64 ctLen))) =
      Eq (outPre.At out) := by
    dsimp only [outPre]
    rw [eq_append_At out _ _ (by rw [hptDecL, List.length_drop]; omega), hptDecL]
  let outMasked := if tagOk then outPre else List.replicate outPre.length 0
  refine ⟨fun () m6 =>
      (Eq (outMasked.At out) ⋆ (Eq (ctBs.At ct_tag) ⋆ word8Array rk_buf (encodeRks rks) ⋆
       Eq ((iv12 ++ u32ToBEBytes (2#32).toNat).At j0_ws) ⋆ Eq (ws128'.At (j0_ws + 16)) ⋆
       Eq (tagInBs.At tag_in) ⋆ Eq ((expectedTag.take tagLen).At ws) ⋆
       Eq ((expectedTag.drop tagLen).At (ws + BitVec.ofNat 64 tagLen)) ⋆
       Eq (h.toBytes.At tag_ws) ⋆ Eq (s0Bs.At (tag_ws + 16)) ⋆ Eq (scr48'.At (tag_ws + 32)) ⋆
       Eq (aadBs.At aad) ⋆ Eq (key.At cfg) ⋆ Eq (iv12.At iv12_ptr) ⋆ RcfgTail)) m6,
    fun _ _ _ _ => False,
    hMask (out, BitVec.ofNat 64 maxOutLen, tagOk, ()) m5 _ _
      ⟨outPre, _, by rw [houtPreL]; exact hmo, by rw [houtPreL],
       by rw [← houtMerge]; framecalc using hm5, fun m6 hm6 => hm6⟩,
    fun () m6 hm6 => ?_, fun _ _ _ _ hf => False.elim hf⟩
  dsimp only at hm6
  obtain ⟨hwsFullL, hwsRe⟩ := bssl_ws_full_collapse is256 ws hexpL (hrksEq ▸ hrksLen) hiv
    hws128'L (AesBlock.toBytes_length _) hscr48'L
  let wsFull := expectedTag ++ bytesN 8 (encodeRks rks) ++
    ((iv12 ++ u32ToBEBytes (2#32).toNat) ++ ws128') ++ (h.toBytes ++ s0Bs ++ scr48')
  have hmZero : (Eq (wsFull.At ws) ⋆
      (Eq (outMasked.At out) ⋆ Eq (key.At cfg) ⋆ Eq (iv12.At iv12_ptr) ⋆
       Eq (aadBs.At aad) ⋆ Eq (ctBs.At ct_tag) ⋆ Eq (tagInBs.At tag_in) ⋆ RcfgTail)) m6 := by
    have hm6' : ((Eq ((expectedTag.take tagLen).At ws) ⋆
        Eq ((expectedTag.drop tagLen).At (ws + BitVec.ofNat 64 tagLen))) ⋆
        (word8Array rk_buf (encodeRks rks) ⋆
         Eq ((iv12 ++ u32ToBEBytes (2#32).toNat).At j0_ws) ⋆ Eq (ws128'.At (j0_ws + 16)) ⋆
         Eq (h.toBytes.At tag_ws) ⋆ Eq (s0Bs.At (tag_ws + 16)) ⋆ Eq (scr48'.At (tag_ws + 32)) ⋆
         Eq (outMasked.At out) ⋆ Eq (key.At cfg) ⋆ Eq (iv12.At iv12_ptr) ⋆
         Eq (aadBs.At aad) ⋆ Eq (ctBs.At ct_tag) ⋆ Eq (tagInBs.At tag_in) ⋆ RcfgTail)) m6 := by
      framecalc using hm6
    rw [← hexpSp] at hm6'
    dsimp only [wsFull, rks]; rw [← hwsRe]; framecalc using hm6'
  refine bssl_wp_call2_void (fun m7 =>
      (Eq ((List.replicate workBytesNat 0).At ws) ⋆
       (Eq (outMasked.At out) ⋆ Eq (key.At cfg) ⋆ Eq (iv12.At iv12_ptr) ⋆
        Eq (aadBs.At aad) ⋆ Eq (ctBs.At ct_tag) ⋆ Eq (tagInBs.At tag_in) ⋆ RcfgTail)) m7)
    (hZero _ m6 _ _ ⟨wsFull, _, by rw [hwsFullL]; exact hwbLt,
      by dsimp only [Arg.val]; rw [hwsFullL],
      by dsimp only [Arg.val]; exact hmZero,
      fun m7 hm7 => by dsimp only [Arg.val] at hm7 ⊢; rwa [hwsFullL] at hm7⟩)
    fun m7 hm7 => ?_
  t_wp_unfold
  have hmReg := eq_At_to_region_sep (List.length_replicate (n := workBytesNat)) hm7
  obtain ⟨m', hsep, hm'⟩ := sep_region_reclaim (by framecalc using hmReg :
    ((Eq (outMasked.At out) ⋆ Eq (key.At cfg) ⋆ Eq (iv12.At iv12_ptr) ⋆
      Eq (aadBs.At aad) ⋆ Eq (ctBs.At ct_tag) ⋆ Eq (tagInBs.At tag_in) ⋆ RcfgTail) ⋆
     region ws workBytesNat) m7)
  have hrksExp : aesGcmExpandKey is256 key = rks := by
    cases is256 <;> simp [aesGcmExpandKey, rks, ← hrksEq]
  have hopened := aesGcmOpenVarTag_eq_ite is256 key iv12 aadBs ctBs tagInBs tagLen htagInL
  rw [hrksExp] at hopened
  have hrcEq : okWord = if (aesGcmOpenVarTag is256 key iv12 aadBs ctBs tagInBs tagLen).isSome
      then 1#64 else 0#64 := by
    rw [hopened]; dsimp only [okWord, tagOk, expectedTag]
    rcases Bool.eq_false_or_eq_true
      (tagInBs == (gcmTagWithRks rks iv12 aadBs ctBs).take tagLen) with hcmp | hcmp <;>
      simp [hcmp]
  have houtEq : outMasked = match aesGcmOpenVarTag is256 key iv12 aadBs ctBs tagInBs tagLen with
      | some pt => pt ++ oldOut.drop ctLen
      | none => List.replicate maxOutLen 0 := by
    rw [hopened]; dsimp only [outMasked, outPre, tagOk, expectedTag, ptDec]
    rw [houtPreL]
    rcases Bool.eq_false_or_eq_true
      (tagInBs == (gcmTagWithRks rks iv12 aadBs ctBs).take tagLen) with hcmp | hcmp <;>
      simp [hcmp]
  rw [hrcEq]
  refine hdone _ m7 ⟨m', hsep, hQ m' ?_⟩
  rw [← houtEq, hcfgSp, hctSp]; dsimp only [RcfgTail] at hm'; framecalc using hm'

private theorem aesGcmBsslOpen_inplace_wp (is256 : Bool) (Γ : Env)
    (hExp128 : is256 = false → ∀ args m Q X, aes128ExpandKeySpec args m Q X →
      Γ "aes128_expand_key" [i64, i64] [] args m Q X)
    (hExp256 : is256 = true → ∀ args m Q X, aes256ExpandKeySpec args m Q X →
      Γ "aes256_expand_key" [i64, i64] [] args m Q X)
    (hEnc : ∀ args m Q X, aesEncrypt4BlocksRoundsSpec args m Q X →
      Γ "aes_encrypt_4blocks_rounds" [i64, i64, i64, i64] [] args m Q X)
    (hTag : ∀ args m Q X, gcmTagCoreSpec args m Q X →
      Γ "gcm_tag_core" [i64, i64, i64, i64, i64, i64] [] args m Q X)
    (hEqN : ∀ args m Q X, gcmCtEqNSpec args m Q X →
      Γ "gcm_ct_eq_n" [i64, i64, i64] [i64] args m Q X)
    (hGctr : ∀ args m Q X, gcmGctrCoreBsslSpec args m Q X →
      Γ "gcm_gctr_core" [i64, i64, i64, i64, i64, i64] [] args m Q X)
    (hMask : ∀ args m Q X, gcmCtMaskBytesSpec args m Q X →
      Γ "gcm_ct_mask_bytes" [i64, i64, .bool] [] args m Q X)
    (hZero : ∀ args m Q X, gcmMemzeroSpec args m Q X →
      Γ "gcm_memzero" [i64, i64] [] args m Q X)
    {out cfg aad : BitVec 64} {key iv12 ctTagBs extraOut aadBs : List UInt8}
    {tagLen ctLen maxOutLen : Nat} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hk : key.length = if is256 then 32 else 16) (hiv : iv12.length = 12)
    (htagLo : 1 ≤ tagLen) (htagHi : tagLen ≤ 16) (hmo : maxOutLen < 2 ^ 64)
    (hctTagL : ctTagBs.length = ctLen + tagLen)
    (hctLeMo : ctLen ≤ maxOutLen) (hmoLeTot : maxOutLen ≤ ctLen + tagLen + extraOut.length)
    (htotLe64 : ctLen + tagLen + extraOut.length ≤ 2 ^ 64)
    (haadMax : aadBs.length ≤ gcmMaxAadBytes) (hctMax : ctLen ≤ gcmMaxPtBytes)
    (hm : (Eq ((ctTagBs ++ extraOut).At out) ⋆
      Eq ((if is256 then aes256GcmBsslCfg key iv12 12 tagLen maxOutLen
           else aes128GcmBsslCfg key iv12 12 tagLen maxOutLen).At cfg) ⋆
      Eq (aadBs.At aad) ⋆ R) m)
    (hQ : ∀ m',
      let opened := aesGcmOpenVarTag is256 key iv12 aadBs
        (ctTagBs.take ctLen) (ctTagBs.drop ctLen) tagLen
      let rc : BitVec 64 := if opened.isSome then 1#64 else 0#64
      let fullAfter := match opened with
        | some pt => pt ++ ctTagBs.drop ctLen ++ extraOut
        | none => List.replicate maxOutLen 0 ++ (ctTagBs ++ extraOut).drop maxOutLen
      (Eq (fullAfter.At out) ⋆
       Eq ((if is256 then aes256GcmBsslCfg key iv12 12 tagLen maxOutLen
            else aes128GcmBsslCfg key iv12 12 tagLen maxOutLen).At cfg) ⋆
       Eq (aadBs.At aad) ⋆ R) m' → Q (rc, ()) m') :
    wp Γ Q X
      (openStackBody is256 out cfg aad (BitVec.ofNat 64 aadBs.length) out
        (BitVec.ofNat 64 ctLen) (BitVec.ofNat 64 tagLen) (BitVec.ofNat 64 maxOutLen)) m := by
  dsimp only [openStackBody]
  let ivOff : BitVec 64 := if is256 then 32#64 else 16#64
  let rkN : Nat := if is256 then aes256GcmRkBytes else aes128GcmRkBytes
  let rkBytes : BitVec 64 := BitVec.ofNat 64 rkN
  let workBytesNat : Nat := if is256 then aes256GcmOpenWorkBytes else aes128GcmOpenWorkBytes
  have hctLt : ctLen < 2 ^ 64 := by unfold gcmMaxPtBytes at hctMax; omega
  have hwbLt : workBytesNat < 2 ^ 64 := by
    cases is256 <;> simp [workBytesNat, aes128GcmOpenWorkBytes, aes256GcmOpenWorkBytes]
  refine ⟨⟨by cases is256 <;> decide, by decide, by cases is256 <;> decide⟩,
    fun ws bs _ hbs m_all hm_all done hdone => ?_⟩
  obtain ⟨calc0, rk0Bs, j0_0, tag0, hcalc0L, hrk0L, hj0_0L, htag0L, hwsSplit⟩ :=
    stackalloc_ws_split is256 ws hbs
  have hcfgSp := aesGcmBsslCfg_split is256 cfg hk hiv (nonceLen := 12) (tagLen := tagLen)
    (by decide) (by omega) hmo
  dsimp only at hcfgSp
  have hbufSp1 := eq_append_At out ctTagBs extraOut (by omega)
  have hctSp := eq_At_split2 out (bs := ctTagBs) (k := ctLen) (by omega) (by omega)
  let ctBs := ctTagBs.take ctLen; let tagInBs := ctTagBs.drop ctLen
  have hctBsL : ctBs.length = ctLen := List.length_take_of_le (by omega)
  have htagInL : tagInBs.length = tagLen := by rw [List.length_drop, hctTagL]; omega
  let tag_in := out + BitVec.ofNat 64 ctLen
  let rk_buf := ws + 16#64; let iv12_ptr := cfg + ivOff
  let j0_ws := rk_buf + rkBytes; let tag_ws := j0_ws + 144#64
  let RcfgTail := Eq (extraOut.At (out + BitVec.ofNat 64 ctTagBs.length)) ⋆
    word8Array (cfg + (if is256 then 44#64 else 28#64)) [BitVec.ofNat 64 12] ⋆
    word8Array (cfg + (if is256 then 52#64 else 36#64)) [BitVec.ofNat 64 tagLen] ⋆
    word8Array (cfg + (if is256 then 60#64 else 44#64)) [BitVec.ofNat 64 maxOutLen] ⋆ R
  have hmAll := sep_eq_m_elim hm hm_all
  rw [hwsSplit, hcfgSp, hbufSp1, hctSp] at hmAll
  t_wp_unfold
  refine bssl_callExpandKeyK_spec is256 hExp128 hExp256 hrk0L hk
    (by dsimp only [RcfgTail, ctBs, tagInBs]; framecalc using hmAll :
      (Eq (rk0Bs.At rk_buf) ⋆ Eq (key.At cfg) ⋆
       (Eq (calc0.At ws) ⋆ Eq (j0_0.At j0_ws) ⋆ Eq (tag0.At tag_ws) ⋆
        Eq (ctBs.At out) ⋆ Eq (tagInBs.At tag_in) ⋆
        Eq (iv12.At iv12_ptr) ⋆ Eq (aadBs.At aad) ⋆ RcfgTail)) m_all)
    fun m1 hm1 => ?_
  obtain ⟨rk0, rkFin, mid, hmid1, hmid32, _, hrksEq, hrksLen, hmrEq⟩ :=
    bssl_gcm_rks_parts is256 key
  let rks := rk0 :: (mid ++ [rkFin])
  rw [hmrEq]
  refine bssl_gcmInitWsK_spec hEnc hmid1 hmid32 hiv hj0_0L htag0L
    (by rw [← hrksEq]; framecalc using hm1)
    fun ws128 scr48 m2 hws128L hscr48L hm2 => ?_
  let h := GhashBlock.ofBytes (aesEncryptWithRks rks AesBlock.zero).toBytes
  let s0Bs := (aesEncryptWithRks rks (inc32Block iv12 1#32)).toBytes
  let expectedTag := gcmTagWithRks rks iv12 aadBs ctBs
  have hexpL : expectedTag.length = 16 := gcmTagWithRks_length _ _ _ _
  refine wp_call6_void (fun m3 => ∃ l : List UInt8, l.length = 48 ∧
      (Eq (expectedTag.At ws) ⋆ Eq (h.toBytes.At tag_ws) ⋆ Eq (s0Bs.At (tag_ws + 16)) ⋆
       Eq (l.At (tag_ws + 32)) ⋆ Eq (aadBs.At aad) ⋆ Eq (ctBs.At out) ⋆
       word8Array rk_buf (encodeRks rks) ⋆ Eq ((iv12 ++ u32ToBEBytes (2#32).toNat).At j0_ws) ⋆
       Eq (ws128.At (j0_ws + 16)) ⋆ Eq (key.At cfg) ⋆ Eq (iv12.At iv12_ptr) ⋆
       Eq (tagInBs.At tag_in) ⋆ RcfgTail) m3)
    (hTag _ m2 _ _ ⟨calc0, h, s0Bs, scr48, aadBs, ctBs, _,
      hcalc0L, AesBlock.toBytes_length _, hscr48L, haadMax, hctBsL ▸ hctMax, rfl, by rw [hctBsL],
      by framecalc using hm2,
      fun scr48' m3 hscr48'L hm3 =>
        ⟨scr48', hscr48'L, by
          dsimp only [expectedTag, gcmTagWithRks, h, s0Bs, RcfgTail] at hm3 ⊢
          framecalc using hm3⟩⟩)
    fun m3 ⟨scr48', hscr48'L, hm3⟩ => ?_
  have hexpSp := eq_At_split2 ws (bs := expectedTag) (k := tagLen) (by omega) (by omega)
  let tagOk : Bool := tagInBs == expectedTag.take tagLen
  let okWord : BitVec 64 := if tagOk then 1#64 else 0#64
  rw [hexpSp] at hm3
  refine bssl_wp_call3_ret1 (fun (rc, ()) m4 => rc = okWord ∧
      (Eq (tagInBs.At tag_in) ⋆ Eq ((expectedTag.take tagLen).At ws) ⋆
       Eq ((expectedTag.drop tagLen).At (ws + BitVec.ofNat 64 tagLen)) ⋆
       Eq (h.toBytes.At tag_ws) ⋆ Eq (s0Bs.At (tag_ws + 16)) ⋆ Eq (scr48'.At (tag_ws + 32)) ⋆
       Eq (aadBs.At aad) ⋆ Eq (ctBs.At out) ⋆
       word8Array rk_buf (encodeRks rks) ⋆ Eq ((iv12 ++ u32ToBEBytes (2#32).toNat).At j0_ws) ⋆
       Eq (ws128.At (j0_ws + 16)) ⋆ Eq (key.At cfg) ⋆ Eq (iv12.At iv12_ptr) ⋆ RcfgTail) m4)
    (hEqN _ m3 _ _ ⟨tagInBs, expectedTag.take tagLen, _,
      by rw [htagInL, List.length_take_of_le (by omega)], by omega,
      by dsimp only [Arg.val]; rw [htagInL],
      by dsimp only [Arg.val]; framecalc using hm3,
      fun m4 hm4 => ⟨rfl, by dsimp only [Arg.val, RcfgTail] at hm4 ⊢; framecalc using hm4⟩⟩)
    fun ok m4 ⟨hokEq, hm4⟩ => ?_
  subst hokEq; t_wp_unfold
  let ptDec := gctrWithRks rks iv12 2#32 ctBs
  have hptDecL : ptDec.length = ctLen := (gctrWithRks_length _ _ _ _).trans hctBsL
  refine wp_call6_void (fun m5 => ∃ l : List UInt8, l.length = 128 ∧
      (Eq (ptDec.At out) ⋆ word8Array rk_buf (encodeRks rks) ⋆
       Eq ((iv12 ++ u32ToBEBytes (2#32).toNat).At j0_ws) ⋆ Eq (l.At (j0_ws + 16)) ⋆
       Eq (tagInBs.At tag_in) ⋆ Eq ((expectedTag.take tagLen).At ws) ⋆
       Eq ((expectedTag.drop tagLen).At (ws + BitVec.ofNat 64 tagLen)) ⋆
       Eq (h.toBytes.At tag_ws) ⋆ Eq (s0Bs.At (tag_ws + 16)) ⋆ Eq (scr48'.At (tag_ws + 32)) ⋆
       Eq (aadBs.At aad) ⋆ Eq (key.At cfg) ⋆ Eq (iv12.At iv12_ptr) ⋆ RcfgTail) m5)
    (hGctr _ m4 _ _ (Or.inr ⟨rfl, rk0, rkFin, mid, iv12, ctBs, ws128, 2#32, _,
      hmid1, hmid32, rfl, hiv, by rw [hctBsL]; exact hctLt, by rw [hctBsL], hws128L,
      by framecalc using hm4,
      fun ws128' m5 hws128'L hm5 =>
        ⟨ws128', hws128'L, by dsimp only [RcfgTail] at hm5 ⊢; framecalc using hm5⟩⟩))
    fun m5 ⟨ws128', hws128'L, hm5⟩ => ?_
  t_wp_unfold
  rw [show (okWord == (1 : BitVec 64)) = tagOk by dsimp only [okWord]; cases tagOk <;> rfl]
  let midFull := ptDec ++ tagInBs ++ extraOut
  have hmidFullL : midFull.length = ctLen + tagLen + extraOut.length := by
    simp [midFull, hptDecL, htagInL]; omega
  have hmidMerge : (Eq (ptDec.At out) ⋆ Eq (tagInBs.At tag_in) ⋆
      Eq (extraOut.At (out + BitVec.ofNat 64 ctTagBs.length))) = Eq (midFull.At out) := by
    dsimp only [midFull, tag_in]
    rw [eq_append_At out (ptDec ++ tagInBs) extraOut (by simp [hptDecL, htagInL]; omega),
      eq_append_At out ptDec tagInBs (by omega), List.length_append, hptDecL, htagInL, hctTagL]
  have hmidSp := eq_At_split2 out (bs := midFull) (k := maxOutLen) (by omega) (by omega)
  let RcfgOnly := word8Array (cfg + (if is256 then 44#64 else 28#64)) [BitVec.ofNat 64 12] ⋆
    word8Array (cfg + (if is256 then 52#64 else 36#64)) [BitVec.ofNat 64 tagLen] ⋆
    word8Array (cfg + (if is256 then 60#64 else 44#64)) [BitVec.ofNat 64 maxOutLen] ⋆ R
  let outMasked :=
    if tagOk then midFull.take maxOutLen else List.replicate (midFull.take maxOutLen).length 0
  refine ⟨fun () m6 =>
      (Eq (outMasked.At out) ⋆
       (Eq ((midFull.drop maxOutLen).At (out + BitVec.ofNat 64 maxOutLen)) ⋆
        word8Array rk_buf (encodeRks rks) ⋆
        Eq ((iv12 ++ u32ToBEBytes (2#32).toNat).At j0_ws) ⋆ Eq (ws128'.At (j0_ws + 16)) ⋆
        Eq ((expectedTag.take tagLen).At ws) ⋆
        Eq ((expectedTag.drop tagLen).At (ws + BitVec.ofNat 64 tagLen)) ⋆
        Eq (h.toBytes.At tag_ws) ⋆ Eq (s0Bs.At (tag_ws + 16)) ⋆ Eq (scr48'.At (tag_ws + 32)) ⋆
        Eq (aadBs.At aad) ⋆ Eq (key.At cfg) ⋆ Eq (iv12.At iv12_ptr) ⋆ RcfgOnly)) m6,
    fun _ _ _ _ => False,
    hMask (out, BitVec.ofNat 64 maxOutLen, tagOk, ()) m5 _ _
      ⟨midFull.take maxOutLen, _, by rw [List.length_take_of_le (by omega)]; exact hmo,
       by rw [List.length_take_of_le (by omega)],
       by have hm5' : ((Eq (ptDec.At out) ⋆ Eq (tagInBs.At tag_in) ⋆
            Eq (extraOut.At (out + BitVec.ofNat 64 ctTagBs.length))) ⋆
            (word8Array rk_buf (encodeRks rks) ⋆
             Eq ((iv12 ++ u32ToBEBytes (2#32).toNat).At j0_ws) ⋆ Eq (ws128'.At (j0_ws + 16)) ⋆
             Eq ((expectedTag.take tagLen).At ws) ⋆
             Eq ((expectedTag.drop tagLen).At (ws + BitVec.ofNat 64 tagLen)) ⋆
             Eq (h.toBytes.At tag_ws) ⋆ Eq (s0Bs.At (tag_ws + 16)) ⋆ Eq (scr48'.At (tag_ws + 32)) ⋆
             Eq (aadBs.At aad) ⋆ Eq (key.At cfg) ⋆ Eq (iv12.At iv12_ptr) ⋆ RcfgOnly)) m5 := by
            dsimp only [RcfgTail, RcfgOnly] at hm5 ⊢; framecalc using hm5
          rw [hmidMerge, hmidSp] at hm5'; framecalc using hm5',
       fun m6 hm6 => hm6⟩,
    fun () m6 hm6 => ?_, fun _ _ _ _ hf => False.elim hf⟩
  dsimp only at hm6
  obtain ⟨hwsFullL, hwsRe⟩ := bssl_ws_full_collapse is256 ws hexpL (hrksEq ▸ hrksLen) hiv
    hws128'L (AesBlock.toBytes_length _) hscr48'L
  let wsFull := expectedTag ++ bytesN 8 (encodeRks rks) ++
    ((iv12 ++ u32ToBEBytes (2#32).toNat) ++ ws128') ++ (h.toBytes ++ s0Bs ++ scr48')
  have hmZero : (Eq (wsFull.At ws) ⋆
      (Eq (outMasked.At out) ⋆
       Eq ((midFull.drop maxOutLen).At (out + BitVec.ofNat 64 maxOutLen)) ⋆
       Eq (key.At cfg) ⋆ Eq (iv12.At iv12_ptr) ⋆ Eq (aadBs.At aad) ⋆ RcfgOnly)) m6 := by
    have hm6' : ((Eq ((expectedTag.take tagLen).At ws) ⋆
        Eq ((expectedTag.drop tagLen).At (ws + BitVec.ofNat 64 tagLen))) ⋆
        (word8Array rk_buf (encodeRks rks) ⋆
         Eq ((iv12 ++ u32ToBEBytes (2#32).toNat).At j0_ws) ⋆ Eq (ws128'.At (j0_ws + 16)) ⋆
         Eq (h.toBytes.At tag_ws) ⋆ Eq (s0Bs.At (tag_ws + 16)) ⋆ Eq (scr48'.At (tag_ws + 32)) ⋆
         Eq (outMasked.At out) ⋆
         Eq ((midFull.drop maxOutLen).At (out + BitVec.ofNat 64 maxOutLen)) ⋆
         Eq (key.At cfg) ⋆ Eq (iv12.At iv12_ptr) ⋆ Eq (aadBs.At aad) ⋆ RcfgOnly)) m6 := by
      framecalc using hm6
    rw [← hexpSp] at hm6'
    dsimp only [wsFull, rks]; rw [← hwsRe]; framecalc using hm6'
  refine bssl_wp_call2_void (fun m7 =>
      (Eq ((List.replicate workBytesNat 0).At ws) ⋆
       (Eq (outMasked.At out) ⋆
        Eq ((midFull.drop maxOutLen).At (out + BitVec.ofNat 64 maxOutLen)) ⋆
        Eq (key.At cfg) ⋆ Eq (iv12.At iv12_ptr) ⋆ Eq (aadBs.At aad) ⋆ RcfgOnly)) m7)
    (hZero _ m6 _ _ ⟨wsFull, _, by rw [hwsFullL]; exact hwbLt,
      by dsimp only [Arg.val]; rw [hwsFullL],
      by dsimp only [Arg.val]; exact hmZero,
      fun m7 hm7 => by dsimp only [Arg.val] at hm7 ⊢; rwa [hwsFullL] at hm7⟩)
    fun m7 hm7 => ?_
  t_wp_unfold
  have hmReg := eq_At_to_region_sep (List.length_replicate (n := workBytesNat)) hm7
  obtain ⟨m', hsep, hm'⟩ := sep_region_reclaim (by framecalc using hmReg :
    ((Eq (outMasked.At out) ⋆
      Eq ((midFull.drop maxOutLen).At (out + BitVec.ofNat 64 maxOutLen)) ⋆
      Eq (key.At cfg) ⋆ Eq (iv12.At iv12_ptr) ⋆ Eq (aadBs.At aad) ⋆ RcfgOnly) ⋆
     region ws workBytesNat) m7)
  have houtMaskedL : outMasked.length = maxOutLen := by
    dsimp only [outMasked]
    cases tagOk <;> simp [List.length_take_of_le (by omega : maxOutLen ≤ midFull.length)]
  have hmergeFull : (Eq (outMasked.At out) ⋆
      Eq ((midFull.drop maxOutLen).At (out + BitVec.ofNat 64 maxOutLen))) =
      Eq ((outMasked ++ midFull.drop maxOutLen).At out) := by
    rw [eq_append_At out _ _ (by rw [houtMaskedL, List.length_drop]; omega), houtMaskedL]
  have hdropEq : midFull.drop maxOutLen = (ctTagBs ++ extraOut).drop maxOutLen := by
    have h1 : midFull = ptDec ++ (tagInBs ++ extraOut) := by simp [midFull, List.append_assoc]
    have h2 : ctTagBs ++ extraOut = ctBs ++ (tagInBs ++ extraOut) := by
      rw [← List.append_assoc, List.take_append_drop]
    rw [h1, h2]
    exact drop_append_eq_of_len_eq (by rw [hptDecL, hctBsL]) (by omega)
  have hrksExp : aesGcmExpandKey is256 key = rks := by
    cases is256 <;> simp [aesGcmExpandKey, rks, ← hrksEq]
  have hopened := aesGcmOpenVarTag_eq_ite is256 key iv12 aadBs ctBs tagInBs tagLen htagInL
  rw [hrksExp] at hopened
  have hrcEq : okWord = if (aesGcmOpenVarTag is256 key iv12 aadBs ctBs tagInBs tagLen).isSome
      then 1#64 else 0#64 := by
    rw [hopened]; dsimp only [okWord, tagOk, expectedTag]
    rcases Bool.eq_false_or_eq_true
      (tagInBs == (gcmTagWithRks rks iv12 aadBs ctBs).take tagLen) with hcmp | hcmp <;>
      simp [hcmp]
  have houtEq : outMasked ++ midFull.drop maxOutLen =
      match aesGcmOpenVarTag is256 key iv12 aadBs ctBs tagInBs tagLen with
      | some pt => pt ++ ctTagBs.drop ctLen ++ extraOut
      | none => List.replicate maxOutLen 0 ++ (ctTagBs ++ extraOut).drop maxOutLen := by
    rw [hopened]
    dsimp only [outMasked, tagOk, expectedTag, ptDec]
    rcases Bool.eq_false_or_eq_true
      (tagInBs == (gcmTagWithRks rks iv12 aadBs ctBs).take tagLen) with hcmp | hcmp
    · simp only [hcmp, ↓reduceIte, List.take_append_drop, midFull, tagInBs, ptDec]
    · simp only [hcmp, Bool.false_eq_true, ↓reduceIte,
        List.length_take_of_le (by omega : maxOutLen ≤ midFull.length), hdropEq]
  rw [hrcEq]
  refine hdone _ m7 ⟨m', hsep, hQ m' ?_⟩
  rw [← houtEq, ← hmergeFull, hcfgSp]; dsimp only [RcfgOnly] at hm'; framecalc using hm'

/-- 4-case BoringSSL-fidelity functional WP proof for `$aes{128,256}_gcm_bssl_open`. -/
public theorem aesGcmBsslOpen_wp (is256 : Bool) (Γ : Env)
    (hAlias : ∀ args m Q X, gcmCheckAliasSpec args m Q X →
      Γ "gcm_check_alias" [i64, i64, i64, i64] [i64] args m Q X)
    (hExp128 : is256 = false → ∀ args m Q X, aes128ExpandKeySpec args m Q X →
      Γ "aes128_expand_key" [i64, i64] [] args m Q X)
    (hExp256 : is256 = true → ∀ args m Q X, aes256ExpandKeySpec args m Q X →
      Γ "aes256_expand_key" [i64, i64] [] args m Q X)
    (hEnc : ∀ args m Q X, aesEncrypt4BlocksRoundsSpec args m Q X →
      Γ "aes_encrypt_4blocks_rounds" [i64, i64, i64, i64] [] args m Q X)
    (hTag : ∀ args m Q X, gcmTagCoreSpec args m Q X →
      Γ "gcm_tag_core" [i64, i64, i64, i64, i64, i64] [] args m Q X)
    (hEqN : ∀ args m Q X, gcmCtEqNSpec args m Q X →
      Γ "gcm_ct_eq_n" [i64, i64, i64] [i64] args m Q X)
    (hGctr : ∀ args m Q X, gcmGctrCoreBsslSpec args m Q X →
      Γ "gcm_gctr_core" [i64, i64, i64, i64, i64, i64] [] args m Q X)
    (hMask : ∀ args m Q X, gcmCtMaskBytesSpec args m Q X →
      Γ "gcm_ct_mask_bytes" [i64, i64, .bool] [] args m Q X)
    (hZero : ∀ args m Q X, gcmMemzeroSpec args m Q X →
      Γ "gcm_memzero" [i64, i64] [] args m Q X) :
    ∀ args m Q X, aesGcmBsslOpenSpec is256 args m Q X →
      Func.wp Γ (aesGcmBsslOpenBody is256) args m Q X := by
  rintro ⟨out, cfg, aad, aad_len, ct_tag, ct_tag_len, ⟨⟩⟩ m Q X
    ⟨key, iv12, nonceLen, tagLen, maxOutLen, Rcfg, hk, hiv, hnl, htl, hmo, hmCfg, hCases⟩
  obtain ⟨l1, l2, l3⟩ := bssl_cfg_load3 is256 cfg hk hiv hnl htl hmo hmCfg
  dsimp only [Func.wp, aesGcmBsslOpenBody]; t_wp_unfold
  refine ⟨BitVec.ofNat 64 nonceLen, l1, BitVec.ofNat 64 tagLen, l2,
    BitVec.ofNat 64 maxOutLen, l3, ?_⟩
  let aliasRes : BitVec 64 :=
    if gcmCheckAliasB ct_tag ct_tag_len out (BitVec.ofNat 64 maxOutLen) then 1#64 else 0#64
  refine bssl_wp_call4_ret1 (fun (rc, ()) m' => rc = aliasRes ∧ m' = m)
    (hAlias _ m _ _ ⟨rfl, rfl⟩) fun rc m' ⟨hrc, hm'⟩ => ?_
  subst m'; subst hrc; t_wp_unfold
  rcases hCases with
    ⟨halF, hQ⟩ |
    ⟨halT, hBad, oldOut, R, holdL, hm, hQ⟩ |
    ⟨halT, rfl, htagLo, htagHi, oldOut, aadBs, ctTagBs, ctLen, R, hctTagL, holdL, hctLeMo,
      haadMax, hctMax, rfl, rfl, hm, hQ⟩ |
    ⟨rfl, rfl, htagLo, htagHi, ctTagBs, extraOut, aadBs, ctLen, R, hctTagL, hctLeMo, hmoLeTot,
      htotLe64, haadMax, hctMax, rfl, rfl, hm, hQ⟩
  · -- Case 1: partial overlap -> fail-closed without touching memory
    have ha0 : aliasRes = 0#64 := by simp [aliasRes, halF]
    refine ⟨fun _ => hQ, fun hne => absurd ha0 hne⟩
  · -- Case 2: valid alias + early error -> zeroize out[0..maxOutLen), return 0
    have ha1 : aliasRes = 1#64 := by simp [aliasRes, halT]
    refine ⟨fun h => by rw [ha1] at h; exact absurd h (by decide), fun _ => ?_⟩
    refine wp_join_group (fun () m1 => m1 = m)
      (fun _ () m1 hm1 => by
        subst m1; dsimp only [Blocks.get_here]
        refine bssl_wp_call2_void (fun m2 =>
            (Eq ((List.replicate maxOutLen 0).At out) ⋆
             Eq ((if is256 then aes256GcmBsslCfg key iv12 nonceLen tagLen maxOutLen
                  else aes128GcmBsslCfg key iv12 nonceLen tagLen maxOutLen).At cfg) ⋆ R) m2)
          (hZero _ m _ _ ⟨oldOut, _, by rw [holdL]; exact hmo, by dsimp only [Arg.val]; rw [holdL],
            by dsimp only [Arg.val]; framecalc using hm,
            fun m2 hm2 => by dsimp only [Arg.val] at hm2 ⊢; rw [holdL] at hm2; framecalc using hm2⟩)
          fun m2 hm2 => by t_wp_unfold; exact hQ m2 hm2)
      fun J hJ => by
        t_wp_unfold
        refine ⟨fun _ => hJ () m rfl, fun hn12 =>
          ⟨fun _ => hJ () m rfl, fun htlo =>
            ⟨fun _ => hJ () m rfl, fun hthi =>
              ⟨fun _ => hJ () m rfl, fun hshort =>
                ⟨fun _ => hJ () m rfl, fun haad =>
                  ⟨fun _ => hJ () m rfl, fun hct =>
                    ⟨fun _ => hJ () m rfl, fun hsmall => ?_⟩⟩⟩⟩⟩⟩⟩
        have hnl12 : nonceLen = 12 := by
          have := congrArg BitVec.toNat hn12
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnl] at this; exact this
        have htl1 : 1 ≤ tagLen := Classical.byContradiction fun hlt => by
          have ht : (BitVec.ofNat 64 tagLen).ult 1 = true :=
            (bv64_ofNat_ult_iff htl (by decide)).mpr (by omega : tagLen < 1)
          rw [ht] at htlo; cases htlo
        have htl16 : tagLen ≤ 16 := Classical.byContradiction fun hgt => by
          have ht : (16 : BitVec 64).ult (BitVec.ofNat 64 tagLen) = true :=
            (bv64_ofNat_ult_iff (by decide) htl).mpr (by omega : 16 < tagLen)
          rw [ht] at hthi; cases hthi
        have hgeTag : tagLen ≤ ct_tag_len.toNat := Classical.byContradiction fun hlt => by
          have ht : ct_tag_len.ult (BitVec.ofNat 64 tagLen) = true :=
            BitVec.ult_iff_toNat_lt.mpr (by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htl]; omega)
          rw [ht] at hshort; cases hshort
        have hsubNat : (ct_tag_len - BitVec.ofNat 64 tagLen).toNat =
            ct_tag_len.toNat - tagLen := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htl]; exact hgeTag)),
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt htl]
        have haadOk : aad_len.toNat ≤ gcmMaxAadBytes := Classical.byContradiction fun hgt => by
          have ht : (BitVec.ofNat 64 gcmMaxAadBytes).ult aad_len = true :=
            BitVec.ult_iff_toNat_lt.mpr (by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold gcmMaxAadBytes; decide)]; omega)
          rw [ht] at haad; cases haad
        have hctOk : ct_tag_len.toNat - tagLen ≤ gcmMaxPtBytes :=
          Classical.byContradiction fun hgt => by
            have ht : (BitVec.ofNat 64 gcmMaxPtBytes).ult
                (ct_tag_len - BitVec.ofNat 64 tagLen) = true :=
              BitVec.ult_iff_toNat_lt.mpr (by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold gcmMaxPtBytes; decide), hsubNat]
                omega)
            rw [ht] at hct; cases hct
        have hmoOk : ct_tag_len.toNat - tagLen ≤ maxOutLen :=
          Classical.byContradiction fun hgt => by
            have ht : (BitVec.ofNat 64 maxOutLen).ult
                (ct_tag_len - BitVec.ofNat 64 tagLen) = true :=
              BitVec.ult_iff_toNat_lt.mpr (by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmo, hsubNat]; omega)
            rw [ht] at hsmall; cases hsmall
        dsimp only [gcmBsslOpenBadArgs] at hBad; omega
  · -- Case 3: disjoint valid open
    have ha1 : aliasRes = 1#64 := by simp [aliasRes, halT]
    refine ⟨fun h => by rw [ha1] at h; exact absurd h (by decide), fun _ => ?_⟩
    have hctLt : ctLen < 2 ^ 64 := by unfold gcmMaxPtBytes at hctMax; omega
    have hctTagLt : ctLen + tagLen < 2 ^ 64 := by unfold gcmMaxPtBytes at hctMax; omega
    have haadLt : aadBs.length < 2 ^ 64 := by unfold gcmMaxAadBytes at haadMax; omega
    refine wp_join_group (fun () _ => False) (fun _ () _ hf => False.elim hf) fun _ _ => by
      t_wp_unfold
      have htlF : (BitVec.ofNat 64 tagLen).ult 1#64 = false :=
        bssl_ult_ofNat_false htl (by decide) htagLo
      have hthF : (16#64).ult (BitVec.ofNat 64 tagLen) = false :=
        bssl_ult_ofNat_false (by decide) htl htagHi
      have hshF : (BitVec.ofNat 64 (ctLen + tagLen)).ult (BitVec.ofNat 64 tagLen) = false :=
        bssl_ult_ofNat_false hctTagLt htl (by omega)
      have hsub : BitVec.ofNat 64 (ctLen + tagLen) - BitVec.ofNat 64 tagLen =
          BitVec.ofNat 64 ctLen := by
        rw [← bv64_add_ofNat_nat, BitVec.add_sub_cancel]
      have haF : (BitVec.ofNat 64 gcmMaxAadBytes).ult (BitVec.ofNat 64 aadBs.length) = false :=
        bssl_ult_ofNat_false (by unfold gcmMaxAadBytes; decide) haadLt haadMax
      have hcF : (BitVec.ofNat 64 gcmMaxPtBytes).ult (BitVec.ofNat 64 ctLen) = false :=
        bssl_ult_ofNat_false (by unfold gcmMaxPtBytes; decide) hctLt hctMax
      have hsmF : (BitVec.ofNat 64 maxOutLen).ult (BitVec.ofNat 64 ctLen) = false :=
        bssl_ult_ofNat_false hmo hctLt hctLeMo
      refine ⟨fun h => absurd rfl h, fun _ =>
        ⟨fun h => Bool.noConfusion (htlF.symm.trans h), fun _ =>
          ⟨fun h => Bool.noConfusion (hthF.symm.trans h), fun _ =>
            ⟨fun h => Bool.noConfusion (hshF.symm.trans h), fun _ => ?_⟩⟩⟩⟩
      rw [hsub]
      refine ⟨fun h => Bool.noConfusion (haF.symm.trans h), fun _ =>
        ⟨fun h => Bool.noConfusion (hcF.symm.trans h), fun _ =>
          ⟨fun h => Bool.noConfusion (hsmF.symm.trans h), fun _ => ?_⟩⟩⟩
      exact aesGcmBsslOpen_disjoint_wp is256 Γ hExp128 hExp256 hEnc hTag hEqN hGctr hMask hZero
        hk hiv htagLo htagHi hmo hctTagL holdL hctLeMo haadMax hctMax hm hQ
  · -- Case 4: exact in-place (out = ct_tag) valid open
    have halT : gcmCheckAliasB out (BitVec.ofNat 64 (ctLen + tagLen)) out
        (BitVec.ofNat 64 maxOutLen) = true := gcmCheckAliasB_same _ _ _
    have ha1 : aliasRes = 1#64 := by simp [aliasRes, halT]
    refine ⟨fun h => by rw [ha1] at h; exact absurd h (by decide), fun _ => ?_⟩
    have hctLt : ctLen < 2 ^ 64 := by unfold gcmMaxPtBytes at hctMax; omega
    have hctTagLt : ctLen + tagLen < 2 ^ 64 := by unfold gcmMaxPtBytes at hctMax; omega
    have haadLt : aadBs.length < 2 ^ 64 := by unfold gcmMaxAadBytes at haadMax; omega
    refine wp_join_group (fun () _ => False) (fun _ () _ hf => False.elim hf) fun _ _ => by
      t_wp_unfold
      have htlF : (BitVec.ofNat 64 tagLen).ult 1#64 = false :=
        bssl_ult_ofNat_false htl (by decide) htagLo
      have hthF : (16#64).ult (BitVec.ofNat 64 tagLen) = false :=
        bssl_ult_ofNat_false (by decide) htl htagHi
      have hshF : (BitVec.ofNat 64 (ctLen + tagLen)).ult (BitVec.ofNat 64 tagLen) = false :=
        bssl_ult_ofNat_false hctTagLt htl (by omega)
      have hsub : BitVec.ofNat 64 (ctLen + tagLen) - BitVec.ofNat 64 tagLen =
          BitVec.ofNat 64 ctLen := by
        rw [← bv64_add_ofNat_nat, BitVec.add_sub_cancel]
      have haF : (BitVec.ofNat 64 gcmMaxAadBytes).ult (BitVec.ofNat 64 aadBs.length) = false :=
        bssl_ult_ofNat_false (by unfold gcmMaxAadBytes; decide) haadLt haadMax
      have hcF : (BitVec.ofNat 64 gcmMaxPtBytes).ult (BitVec.ofNat 64 ctLen) = false :=
        bssl_ult_ofNat_false (by unfold gcmMaxPtBytes; decide) hctLt hctMax
      have hsmF : (BitVec.ofNat 64 maxOutLen).ult (BitVec.ofNat 64 ctLen) = false :=
        bssl_ult_ofNat_false hmo hctLt hctLeMo
      refine ⟨fun h => absurd rfl h, fun _ =>
        ⟨fun h => Bool.noConfusion (htlF.symm.trans h), fun _ =>
          ⟨fun h => Bool.noConfusion (hthF.symm.trans h), fun _ =>
            ⟨fun h => Bool.noConfusion (hshF.symm.trans h), fun _ => ?_⟩⟩⟩⟩
      rw [hsub]
      refine ⟨fun h => Bool.noConfusion (haF.symm.trans h), fun _ =>
        ⟨fun h => Bool.noConfusion (hcF.symm.trans h), fun _ =>
          ⟨fun h => Bool.noConfusion (hsmF.symm.trans h), fun _ => ?_⟩⟩⟩
      exact aesGcmBsslOpen_inplace_wp is256 Γ hExp128 hExp256 hEnc hTag hEqN hGctr hMask hZero
        hk hiv htagLo htagHi hmo hctTagL hctLeMo hmoLeTot htotLe64 haadMax hctMax hm hQ

public theorem aes128GcmBsslOpen_wp (Γ : Env)
    (hAlias : ∀ args m Q X, gcmCheckAliasSpec args m Q X →
      Γ "gcm_check_alias" [i64, i64, i64, i64] [i64] args m Q X)
    (hExp128 : ∀ args m Q X, aes128ExpandKeySpec args m Q X →
      Γ "aes128_expand_key" [i64, i64] [] args m Q X)
    (hEnc : ∀ args m Q X, aesEncrypt4BlocksRoundsSpec args m Q X →
      Γ "aes_encrypt_4blocks_rounds" [i64, i64, i64, i64] [] args m Q X)
    (hTag : ∀ args m Q X, gcmTagCoreSpec args m Q X →
      Γ "gcm_tag_core" [i64, i64, i64, i64, i64, i64] [] args m Q X)
    (hEqN : ∀ args m Q X, gcmCtEqNSpec args m Q X →
      Γ "gcm_ct_eq_n" [i64, i64, i64] [i64] args m Q X)
    (hGctr : ∀ args m Q X, gcmGctrCoreBsslSpec args m Q X →
      Γ "gcm_gctr_core" [i64, i64, i64, i64, i64, i64] [] args m Q X)
    (hMask : ∀ args m Q X, gcmCtMaskBytesSpec args m Q X →
      Γ "gcm_ct_mask_bytes" [i64, i64, .bool] [] args m Q X)
    (hZero : ∀ args m Q X, gcmMemzeroSpec args m Q X →
      Γ "gcm_memzero" [i64, i64] [] args m Q X) :
    ∀ args m Q X, aesGcmBsslOpenSpec false args m Q X →
      Func.wp Γ aes128GcmBsslOpenFn.body args m Q X :=
  aesGcmBsslOpen_wp false Γ hAlias (fun _ => hExp128) (fun h => Bool.noConfusion h)
    hEnc hTag hEqN hGctr hMask hZero

public theorem aes256GcmBsslOpen_wp (Γ : Env)
    (hAlias : ∀ args m Q X, gcmCheckAliasSpec args m Q X →
      Γ "gcm_check_alias" [i64, i64, i64, i64] [i64] args m Q X)
    (hExp256 : ∀ args m Q X, aes256ExpandKeySpec args m Q X →
      Γ "aes256_expand_key" [i64, i64] [] args m Q X)
    (hEnc : ∀ args m Q X, aesEncrypt4BlocksRoundsSpec args m Q X →
      Γ "aes_encrypt_4blocks_rounds" [i64, i64, i64, i64] [] args m Q X)
    (hTag : ∀ args m Q X, gcmTagCoreSpec args m Q X →
      Γ "gcm_tag_core" [i64, i64, i64, i64, i64, i64] [] args m Q X)
    (hEqN : ∀ args m Q X, gcmCtEqNSpec args m Q X →
      Γ "gcm_ct_eq_n" [i64, i64, i64] [i64] args m Q X)
    (hGctr : ∀ args m Q X, gcmGctrCoreBsslSpec args m Q X →
      Γ "gcm_gctr_core" [i64, i64, i64, i64, i64, i64] [] args m Q X)
    (hMask : ∀ args m Q X, gcmCtMaskBytesSpec args m Q X →
      Γ "gcm_ct_mask_bytes" [i64, i64, .bool] [] args m Q X)
    (hZero : ∀ args m Q X, gcmMemzeroSpec args m Q X →
      Γ "gcm_memzero" [i64, i64] [] args m Q X) :
    ∀ args m Q X, aesGcmBsslOpenSpec true args m Q X →
      Func.wp Γ aes256GcmBsslOpenFn.body args m Q X :=
  aesGcmBsslOpen_wp true Γ hAlias (fun h => Bool.noConfusion h) (fun _ => hExp256)
    hEnc hTag hEqN hGctr hMask hZero

/-- Functional WP proof for `$aes{128,256}_gcm_bssl_open_inplace_entry`. -/
public theorem aesGcmInplaceOpenEntry_wp (is256 : Bool) (Γ : Env)
    (hCopy : ∀ args m Q X, gcmCopyBytesSpec args m Q X →
      Γ "gcm_copy_bytes" [i64, i64, i64] [] args m Q X)
    (hOpen : ∀ args m Q X, aesGcmBsslOpenSpec is256 args m Q X →
      Γ (if is256 then "aes256_gcm_bssl_open" else "aes128_gcm_bssl_open")
        [i64, i64, i64, i64, i64, i64] [i64] args m Q X) :
    ∀ args m Q X, aesGcmInplaceOpenEntrySpec is256 args m Q X →
      Func.wp Γ (aesGcmInplaceOpenEntryBody is256) args m Q X := by
  rintro ⟨buf, cfg, aad, aad_len, src_ct_tag, ct_tag_len, ⟨⟩⟩ m Q X
    ⟨oldBuf, key, iv12, aadBs, ctTagBs, tagLen, ctLen, maxOutLen, R,
     hk, hiv, htagLo, htagHi, hctTagL, holdBufL, hctLeMo, hmoLeTot,
     haadMax, hctMax, rfl, rfl, hm, hQ⟩
  have hctTagLt : ctLen + tagLen < 2 ^ 64 := by unfold gcmMaxPtBytes at hctMax; omega
  dsimp only [Func.wp, aesGcmInplaceOpenEntryBody]
  refine bssl_wp_call3_void (fun m1 =>
      (Eq (ctTagBs.At buf) ⋆
       Eq ((if is256 then aes256GcmBsslCfg key iv12 12 tagLen maxOutLen
            else aes128GcmBsslCfg key iv12 12 tagLen maxOutLen).At cfg) ⋆
       Eq (aadBs.At aad) ⋆ Eq (ctTagBs.At src_ct_tag) ⋆ R) m1)
    (hCopy _ m _ _ ⟨oldBuf, ctTagBs, _, by omega, by omega, by dsimp only [Arg.val]; rw [hctTagL],
      by dsimp only [Arg.val]; framecalc using hm,
      fun m1 hm1 => by dsimp only [Arg.val] at hm1 ⊢; framecalc using hm1⟩)
    fun m1 hm1 => ?_
  cases is256 <;> dsimp only [Bool.false_eq_true, ↓reduceIte] at hk hm1 hQ hOpen ⊢
  · refine bssl_wp_call6_ret1 Q
      (hOpen _ m1 Q _ ⟨key, iv12, 12, tagLen, maxOutLen, _, hk, hiv, by decide, by omega,
        by omega, by dsimp only [Arg.val]; framecalc using hm1,
        Or.inr (Or.inr (Or.inr ⟨rfl, rfl, htagLo, htagHi, ctTagBs, [], aadBs, ctLen,
          Eq (ctTagBs.At src_ct_tag) ⋆ R, hctTagL, hctLeMo, by simpa using hmoLeTot,
          by simp; omega, haadMax, hctMax, rfl, rfl,
          by dsimp only [Arg.val]; simp only [List.append_nil]; framecalc using hm1,
          fun m2 hm2 => by
            dsimp only [Arg.val] at hm2; simp only [List.append_nil] at hm2
            exact hQ m2 (by framecalc using hm2)⟩))⟩)
      fun rc m2 h => h
  · refine bssl_wp_call6_ret1 Q
      (hOpen _ m1 Q _ ⟨key, iv12, 12, tagLen, maxOutLen, _, hk, hiv, by decide, by omega,
        by omega, by dsimp only [Arg.val]; framecalc using hm1,
        Or.inr (Or.inr (Or.inr ⟨rfl, rfl, htagLo, htagHi, ctTagBs, [], aadBs, ctLen,
          Eq (ctTagBs.At src_ct_tag) ⋆ R, hctTagL, hctLeMo, by simpa using hmoLeTot,
          by simp; omega, haadMax, hctMax, rfl, rfl,
          by dsimp only [Arg.val]; simp only [List.append_nil]; framecalc using hm1,
          fun m2 hm2 => by
            dsimp only [Arg.val] at hm2; simp only [List.append_nil] at hm2
            exact hQ m2 (by framecalc using hm2)⟩))⟩)
      fun rc m2 h => h

public theorem aes128GcmInplaceOpenEntry_wp (Γ : Env)
    (hCopy : ∀ args m Q X, gcmCopyBytesSpec args m Q X →
      Γ "gcm_copy_bytes" [i64, i64, i64] [] args m Q X)
    (hOpen : ∀ args m Q X, aesGcmBsslOpenSpec false args m Q X →
      Γ "aes128_gcm_bssl_open" [i64, i64, i64, i64, i64, i64] [i64] args m Q X) :
    ∀ args m Q X, aesGcmInplaceOpenEntrySpec false args m Q X →
      Func.wp Γ aes128GcmInplaceOpenEntryFn.body args m Q X :=
  aesGcmInplaceOpenEntry_wp false Γ hCopy hOpen

public theorem aes256GcmInplaceOpenEntry_wp (Γ : Env)
    (hCopy : ∀ args m Q X, gcmCopyBytesSpec args m Q X →
      Γ "gcm_copy_bytes" [i64, i64, i64] [] args m Q X)
    (hOpen : ∀ args m Q X, aesGcmBsslOpenSpec true args m Q X →
      Γ "aes256_gcm_bssl_open" [i64, i64, i64, i64, i64, i64] [i64] args m Q X) :
    ∀ args m Q X, aesGcmInplaceOpenEntrySpec true args m Q X →
      Func.wp Γ aes256GcmInplaceOpenEntryFn.body args m Q X :=
  aesGcmInplaceOpenEntry_wp true Γ hCopy hOpen

/-! ## 7. Complete Topological `ModuleOk` Across All 29 Functions (`aesGcmBsslMod_ok`) -/

private theorem aesGcmEnv_le_bssl :
    ∀ g cs ds xs m P E, aesGcmEnv g cs ds xs m P E → aesGcmBsslEnv g cs ds xs m P E := by
  intro g cs ds xs m P E h
  dsimp only [aesGcmBsslEnv]
  cases h1 : (g == "gcm_gctr_core")
  · cases h2 : (g == "gcm_check_alias")
    · cases h3 : (g == "gcm_ct_eq_n")
      · cases h4 : (g == "gcm_copy_bytes")
        · cases h5 : (g == "aes128_gcm_bssl_seal")
          · cases h6 : (g == "aes128_gcm_bssl_open")
            · cases h7 : (g == "aes256_gcm_bssl_seal")
              · cases h8 : (g == "aes256_gcm_bssl_open")
                · cases h9 : (g == "aes128_gcm_bssl_open_inplace_entry")
                  · cases h10 : (g == "aes256_gcm_bssl_open_inplace_entry")
                    · exact h
                    · rw [eq_of_beq h10] at h; exact False.elim h
                  · rw [eq_of_beq h9] at h; exact False.elim h
                · rw [eq_of_beq h8] at h; exact False.elim h
              · rw [eq_of_beq h7] at h; exact False.elim h
            · rw [eq_of_beq h6] at h; exact False.elim h
          · rw [eq_of_beq h5] at h; exact False.elim h
        · rw [eq_of_beq h4] at h; exact False.elim h
      · rw [eq_of_beq h3] at h; exact False.elim h
    · rw [eq_of_beq h2] at h; exact False.elim h
  · rw [eq_of_beq h1] at h ⊢
    simp only [↓reduceIte]
    split
    · exact Or.inl h
    · exact h

private theorem aesGcmBase_wf {fn : Fn} (hmem : fn ∈ aesGcmFns) : fn.Wf := by
  obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hmem
  exact (aesGcmMod_ok.fnsOk pre fn post hsplit).1

private theorem aesGcmBase_wp_lift {fn : Fn} (hmem : fn ∈ aesGcmFns)
    (hagree : ∀ xs m Q X, aesGcmBsslEnv fn.name fn.as fn.rs xs m Q X →
      aesGcmEnv fn.name fn.as fn.rs xs m Q X) :
    ∀ xs m Q X, aesGcmBsslEnv fn.name fn.as fn.rs xs m Q X →
      Func.wp aesGcmBsslEnv fn.body xs m Q X := by
  obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hmem
  have hwp := (aesGcmMod_ok.fnsOk pre fn post hsplit).2.2
  intro xs m Q X h
  exact wp_env_mono aesGcmEnv_le_bssl (fn.body Val Cont xs) m
    (hwp xs m Q X (hagree xs m Q X h))

/-- Complete topological `ModuleOk` certificate covering all `29/29` functions in
`aesGcmBsslMod`. -/
public theorem aesGcmBsslMod_ok : ModuleOk aesGcmBsslEnv aesGcmBsslMod :=
  Module.moduleOk_of_checkAcyclic aesGcmBsslMod_checkAcyclic
    (fun fn hmem => by
      dsimp only [aesGcmBsslMod, aesGcmBsslFns] at hmem
      rw [List.mem_append] at hmem
      rcases hmem with hBase | hNew
      · exact aesGcmBase_wf hBase
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hNew
        rcases hNew with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
          | exact gcmCheckAliasFn_wf | exact gcmCtEqNFn_wf | exact gcmCopyBytesFn_wf
          | exact aes128GcmBsslSealFn_wf | exact aes128GcmBsslOpenFn_wf
          | exact aes256GcmBsslSealFn_wf | exact aes256GcmBsslOpenFn_wf
          | exact aes128GcmInplaceOpenEntryFn_wf | exact aes256GcmInplaceOpenEntryFn_wf)
    (fun fn hmem => by
      dsimp only [aesGcmBsslMod, aesGcmBsslFns] at hmem
      rw [List.mem_append] at hmem
      rcases hmem with hBase | hNew
      · by_cases hgc : fn = gcmGctrCoreFn
        · subst hgc; exact gcmGctrCoreBssl_wp aesGcmBsslEnv (fun _ _ _ _ h => h)
        · refine aesGcmBase_wp_lift hBase fun xs m Q X h => ?_
          dsimp only [aesGcmFns] at hBase
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hBase
          rcases hBase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | exact h | exact absurd rfl hgc
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hNew
        rcases hNew with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact gcmCheckAlias_wp aesGcmBsslEnv
        · exact gcmCtEqN_wp aesGcmBsslEnv
        · exact gcmCopyBytes_wp aesGcmBsslEnv
        · exact aes128GcmBsslSeal_wp aesGcmBsslEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
            (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
            (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        · exact aes128GcmBsslOpen_wp aesGcmBsslEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
            (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
            (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        · exact aes256GcmBsslSeal_wp aesGcmBsslEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
            (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
            (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        · exact aes256GcmBsslOpen_wp aesGcmBsslEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
            (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
            (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        · exact aes128GcmInplaceOpenEntry_wp aesGcmBsslEnv (fun _ _ _ _ h => h)
            (fun _ _ _ _ h => h)
        · exact aes256GcmInplaceOpenEntry_wp aesGcmBsslEnv (fun _ _ _ _ h => h)
            (fun _ _ _ _ h => h))

end LeanQbe.T.Examples.Crypto.AesGcm
