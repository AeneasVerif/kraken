/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Examples.Crypto.HmacHkdf.Proofs
public import LeanQbe.T.Examples.FastInterp.KitLemmas
public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.Flat
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.FastInterp.LayoutLemmas
import LeanQbe.T.WfLemmas
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.WPGenConjLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.OpsLemmas
/-!
# Arch-Free `ModuleOk`, Constant-Time `ModuleOkG`, `FastInterp`, & Dual-Arch `Cert` (`Cert.lean`)
-/
set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.compactSteps true
namespace LeanQbe.T.Examples.Crypto.HmacHkdf
open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.ProofUtil LeanQbe.T.SemExt LeanQbe.T.Native
open LeanQbe.T.FastInterp LeanQbe.T.Examples.FastInterp
open LeanQbe.T.Examples.Crypto.CtKit
open scoped LeanQbe.T.FC
public theorem split_work680 (ws : BitVec 64) : region ws hkdfExpandWorkBytes =
      (region ws 256 ⋆ region (ws + 256) 160 ⋆ region (ws + 416) 64 ⋆
        region (ws + 480) 64 ⋆ region (ws + 544) 64 ⋆ region (ws + 608) 32 ⋆
        region (ws + 640) 32 ⋆ region (ws + 672) 1 ⋆ region (ws + 673) 7) := by
  rw [show hkdfExpandWorkBytes = 256 + (160 + (64 + (64 + (64 + (32 + (32 + (1 + 7))))))) from rfl,
      region_split (by decide)]
  iterate 7 rw [region_split (by decide)]
  simp only [bv_add_ofNat_add]
  simp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  sep_perm
public theorem collapse_work680 {ws : BitVec 64} {k0 ip op : List UInt8} {R : Mem 64 → Prop}
    {m : Mem 64} (hk : k0.length = 64) (hip : ip.length = 64) (hop : op.length = 64)
    (hm : ((array (t := i32) ws KList ⋆ region (ws + 256) 160 ⋆ Eq (k0.At (ws + 416)) ⋆
      Eq (ip.At (ws + 480)) ⋆ Eq (op.At (ws + 544)) ⋆ region (ws + 608) 32 ⋆
      region (ws + 640) 32 ⋆ region (ws + 672) 1 ⋆ region (ws + 673) 7) ⋆ R) m) :
    (region ws hkdfExpandWorkBytes ⋆ R) m := by
  refine sep_mono (fun f hf => ?_) hm; rw [split_work680 ws]
  have d1 := sep_array_to_region (t := i32) (n := 256) (by rw [KList_length]; rfl) (by decide)
    (by fperm hf : (array (t := i32) ws KList ⋆ (region (ws + 256) 160 ⋆ Eq (k0.At (ws + 416)) ⋆
      Eq (ip.At (ws + 480)) ⋆ Eq (op.At (ws + 544)) ⋆ region (ws + 608) 32 ⋆
      region (ws + 640) 32 ⋆ region (ws + 672) 1 ⋆ region (ws + 673) 7)) f)
  have d2 := sep_bytes_to_region hk (by fperm d1 : (Eq (k0.At (ws + 416)) ⋆ (region ws 256 ⋆
    region (ws + 256) 160 ⋆ Eq (ip.At (ws + 480)) ⋆ Eq (op.At (ws + 544)) ⋆
    region (ws + 608) 32 ⋆ region (ws + 640) 32 ⋆ region (ws + 672) 1 ⋆ region (ws + 673) 7)) f)
  have d3 := sep_bytes_to_region hip (by fperm d2 : (Eq (ip.At (ws + 480)) ⋆ (region ws 256 ⋆
    region (ws + 256) 160 ⋆ region (ws + 416) 64 ⋆ Eq (op.At (ws + 544)) ⋆
    region (ws + 608) 32 ⋆ region (ws + 640) 32 ⋆ region (ws + 672) 1 ⋆ region (ws + 673) 7)) f)
  have d4 := sep_bytes_to_region hop (by fperm d3 : (Eq (op.At (ws + 544)) ⋆ (region ws 256 ⋆
    region (ws + 256) 160 ⋆ region (ws + 416) 64 ⋆ region (ws + 480) 64 ⋆
    region (ws + 608) 32 ⋆ region (ws + 640) 32 ⋆ region (ws + 672) 1 ⋆ region (ws + 673) 7)) f)
  fperm d4

@[expose] public def hkdfExpandCoreExpr {V : Ty → Type} {L : List Ty → Type}
    (out_ws okm_len prk prk_len info info_len : V i64) : Expr V L [i64] :=
  tqbe { %ws:l = add %out_ws, %okm_len
    %zero_okm:b = ceql %okm_len, 0
    jnz %zero_okm, { call $hmac_memzero(%ws, (680:l))
      ret 1
    }, { %ctx:l = add %ws, 256
      %kblk:l = add %ws, 416
      %ipad:l = add %ws, 480
      %opad:l = add %ws, 544
      %idig:l = add %ws, 608
      %tbuf:l = add %ws, 640
      %cbuf:l = add %ws, 672
      %ipad_w:l = copy imm ⟨ipadWord64⟩
      %opad_w:l = copy imm ⟨opadWord64⟩
      call $sha256_init_k(%ws)
      call $hmac_norm_key(%kblk, %prk, %prk_len, %ws, %ctx)
      call $hmac_xor_pad64(%ipad, %kblk, %ipad_w)
      call $hmac_xor_pad64(%opad, %kblk, %opad_w)
      %okm31:l = add %okm_len, 31
      %nblk:l = lshr %okm31, 5
      loop @elp(%idx:l = 0, %plen:l = 0) -> @edone() { %ctr:l = add %idx, 1
        %ctr8:i8 = trunc %ctr
        store %ctr8, %cbuf
        call $sha256_init_iv(%ctx)
        %t1:l = call $sha256_ctx_update(%ctx, (0:l), %ipad, (64:l), %ws)
        %t2:l = call $sha256_ctx_update(%ctx, %t1, %tbuf, %plen, %ws)
        %t3:l = call $sha256_ctx_update(%ctx, %t2, %info, %info_len, %ws)
        %t4:l = call $sha256_ctx_update(%ctx, %t3, %cbuf, (1:l), %ws)
        call $sha256_ctx_final(%idig, %ctx, %t4, %ws)
        call $hmac_outer_hash(%tbuf, %opad, %idig, %ws, %ctx)
        %written:l = shl %idx, 5
        %rem_out:l = sub %okm_len, %written
        %is_part:b = cultl %rem_out, 32
        %take_l:l = select %is_part, %rem_out, 32
        %odst:l = add %out_ws, %written
        call $hmac_copy_bytes(%odst, %tbuf, %take_l)
        %nidx:l = add %idx, 1
        %more:b = cultl %nidx, %nblk
        jnz %more, continue @elp(%nidx, (32:l)), break @edone()
      }
      call $hmac_memzero(%ws, (680:l))
      ret 1
    }
  }

public theorem hkdfExpandCore_wp (Γ : Env)
    (hInitK : ∀ xs m Q X, sha256InitKSpec xs m Q X → Γ "sha256_init_k" [i64] [] xs m Q X)
    (hInitIv : ∀ xs m Q X, sha256InitIvSpec xs m Q X → Γ "sha256_init_iv" [i64] [] xs m Q X)
    (hNormK : ∀ xs m Q X, hmacNormKeySpec xs m Q X →
      Γ "hmac_norm_key" [i64, i64, i64, i64, i64] [] xs m Q X)
    (hXor : ∀ xs m Q X, hmacXorPad64Spec xs m Q X →
      Γ "hmac_xor_pad64" [i64, i64, i64] [] xs m Q X)
    (hUpd : ∀ xs m Q X, sha256CtxUpdateSpec xs m Q X →
      Γ "sha256_ctx_update" [i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hFin : ∀ xs m Q X, sha256CtxFinalSpec xs m Q X →
      Γ "sha256_ctx_final" [i64, i64, i64, i64] [] xs m Q X)
    (hOuter : ∀ xs m Q X, hmacOuterHashSpec xs m Q X →
      Γ "hmac_outer_hash" [i64, i64, i64, i64, i64] [] xs m Q X)
    (hCopy : ∀ xs m Q X, hmacCopyBytesSpec xs m Q X →
      Γ "hmac_copy_bytes" [i64, i64, i64] [] xs m Q X)
    (hZero : ∀ xs m Q X, hmacMemzeroSpec xs m Q X → Γ "hmac_memzero" [i64, i64] [] xs m Q X)
    {out_ws okm_len prk prk_len info info_len : BitVec 64}
    {pbs ibs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (h1 : okm_len.toNat ≤ hkdfMaxOkmBytes)
    (h3 : prk_len.toNat < maxMsgBytes) (h4 : info_len.toNat < maxMsgBytes)
    (hplen : prk_len.toNat = pbs.length) (hilen : info_len.toNat = ibs.length)
    (hm : (region out_ws (okm_len.toNat + hkdfExpandWorkBytes) ⋆
      Eq (pbs.At prk) ⋆ Eq (ibs.At info) ⋆ R) m)
    (hQ : ∀ m', (Eq ((hkdfExpand pbs ibs okm_len.toNat).At out_ws) ⋆
      Eq ((List.replicate hkdfExpandWorkBytes 0).At (out_ws + okm_len)) ⋆
      Eq (pbs.At prk) ⋆ Eq (ibs.At info) ⋆ R) m' → Q (1#64, ()) m') :
    wp Γ Q X (hkdfExpandCoreExpr out_ws okm_len prk prk_len info info_len) m := by
  dsimp only [hkdfExpandCoreExpr]
  rw [wp_let_add_eq, wp_let_cmp_eq, wp_jnz]
  dsimp only [Arg.val, cast_eq, lift2, liftCmp, Ty.hasFloat, Prod.fst, Prod.snd]
  rw [evalBits_eq_beq, beq_iff_eq, beq_eq_false_iff_ne]
  let L := okm_len.toNat; have hLle : L ≤ 8160 := h1
  have hokmBv : BitVec.ofNat 64 L = okm_len := BitVec.eq_of_toNat_eq (by simp [L])
  change (region out_ws (L + hkdfExpandWorkBytes) ⋆ Eq (pbs.At prk) ⋆ Eq (ibs.At info) ⋆ R) m at hm
  rw [region_split (by dsimp [hkdfExpandWorkBytes]; omega), hokmBv] at hm
  by_cases hz : okm_len = 0#64
  · subst hz; refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
    have hL0 : L = 0 := rfl; rw [hL0, region_zero] at hm
    refine stepMemzero_wp hZero (n := hkdfExpandWorkBytes) rfl
      (R := emp ⋆ Eq (pbs.At prk) ⋆ Eq (ibs.At info) ⋆ R) (by fperm hm) fun m1 hm1 => ?_
    rw [wp_ret]
    have hm1' : (emp ⋆ Eq ((List.replicate hkdfExpandWorkBytes 0).At (out_ws + 0#64)) ⋆
        Eq (pbs.At prk) ⋆ Eq (ibs.At info) ⋆ R) m1 := by fperm hm1
    rw [eq_nil_At out_ws] at hm1'; exact hQ m1 hm1'
  · have hLpos : 0 < L := by
      have : L ≠ 0 := fun h0 => hz (BitVec.eq_of_toNat_eq (by simpa [L] using h0)); omega
    refine ⟨fun heq => absurd heq hz, fun _ => ?_⟩
    simp only [wp_let_add_eq, wp_let_copy_eq, Arg.val, lift2]
    let ws := out_ws + okm_len; have hwsEq : out_ws + okm_len = ws := rfl
    rw [hwsEq] at hm ⊢; let nblk := (L + 31) / 32
    have hnblkPos : 0 < nblk := by dsimp [nblk]; omega
    have hnblkLe : nblk ≤ 255 := by dsimp [nblk]; omega
    let k0 := hmacNormalizeKey pbs; let ipadBs := xorPad k0 0x36
    let opadBs := xorPad k0 0x5c
    have hk0Len : k0.length = 64 := hmacNormalizeKey_length pbs
    have hipadLen : ipadBs.length = 64 := by simp [ipadBs, xorPad_length, hk0Len]
    have hopadLen : opadBs.length = 64 := by simp [opadBs, xorPad_length, hk0Len]
    have hpBound : pbs.length < 2 ^ 60 := hplen ▸ h3
    have hiBound : ibs.length < 2 ^ 60 := hilen ▸ h4; rw [split_work680 ws] at hm
    let Rinit := region (ws + 256) 160 ⋆ region (ws + 416) 64 ⋆ region (ws + 480) 64 ⋆
      region (ws + 544) 64 ⋆ region (ws + 608) 32 ⋆ region (ws + 640) 32 ⋆
      region (ws + 672) 1 ⋆ region (ws + 673) 7 ⋆ region out_ws L ⋆
      Eq (pbs.At prk) ⋆ Eq (ibs.At info) ⋆ R
    refine stepCall (fun () m1 => (array (t := i32) ws KList ⋆ Rinit) m1)
      (hInitK _ m _ X ⟨Rinit, by dsimp only [Rinit, Arg.val]; fperm hm,
        fun _ h => h⟩) fun () m1 hm1 => ?_
    dsimp only [Rinit] at hm1
    let Rnorm := region (ws + 480) 64 ⋆ region (ws + 544) 64 ⋆ region (ws + 608) 32 ⋆
      region (ws + 640) 32 ⋆ region (ws + 672) 1 ⋆ region (ws + 673) 7 ⋆
      region out_ws L ⋆ Eq (ibs.At info) ⋆ R
    refine stepCall (fun () m2 => (Eq (k0.At (ws + 416)) ⋆ Eq (pbs.At prk) ⋆
        array (t := i32) ws KList ⋆ region (ws + 256) 160 ⋆ Rnorm) m2)
      (hNormK _ m1 _ X ⟨pbs, Rnorm, hplen,
        Nat.lt_trans hpBound (by decide : 2 ^ 60 < 2 ^ 61),
        by dsimp only [Rnorm, Arg.val]; fperm hm1, fun _ h => h⟩)
      fun () m2 hm2 => ?_
    dsimp only [Rnorm] at hm2
    let Rx1 := Eq (pbs.At prk) ⋆ array (t := i32) ws KList ⋆ region (ws + 256) 160 ⋆
      region (ws + 544) 64 ⋆ region (ws + 608) 32 ⋆ region (ws + 640) 32 ⋆
      region (ws + 672) 1 ⋆ region (ws + 673) 7 ⋆ region out_ws L ⋆ Eq (ibs.At info) ⋆ R
    refine stepCall (fun () m3 =>
        (Eq (ipadBs.At (ws + 480)) ⋆ Eq (k0.At (ws + 416)) ⋆ Rx1) m3)
      (hXor _ m2 _ X ⟨k0, 0x36, Rx1, ipadWord64_eq_rep, hk0Len,
        by dsimp only [Rx1, Arg.val]; fperm hm2, fun _ h => h⟩) fun () m3 hm3 => ?_
    dsimp only [Rx1] at hm3
    let Rx2 := Eq (ipadBs.At (ws + 480)) ⋆ Eq (pbs.At prk) ⋆ array (t := i32) ws KList ⋆
      region (ws + 256) 160 ⋆ region (ws + 608) 32 ⋆ region (ws + 640) 32 ⋆
      region (ws + 672) 1 ⋆ region (ws + 673) 7 ⋆ region out_ws L ⋆ Eq (ibs.At info) ⋆ R
    refine stepCall (fun () m4 =>
        (Eq (opadBs.At (ws + 544)) ⋆ Eq (k0.At (ws + 416)) ⋆ Rx2) m4)
      (hXor _ m3 _ X ⟨k0, 0x5c, Rx2, opadWord64_eq_rep, hk0Len,
        by dsimp only [Rx2, Arg.val]; fperm hm3, fun _ h => h⟩) fun () m4 hm4 => ?_
    dsimp only [Rx2] at hm4
    rw [wp_let_add_eq, wp_let_lshr_eq]; dsimp only [Arg.val, lift2, Prod.fst, Prod.snd]
    have hnblkBv : ((okm_len + 31) >>> ((5 : BitVec 64).toNat % 64)) = BitVec.ofNat 64 nblk := by
      change ((okm_len + 31) >>> (5 : Nat)) = BitVec.ofNat 64 nblk
      rw [← hokmBv, add_u64_nat L (c := 31) 31 (by omega) rfl, bv64_lshr5_nat (L + 31) (by omega)]
    let Rconst := Eq (k0.At (ws + 416)) ⋆ region (ws + 673) 7 ⋆ Eq (pbs.At prk) ⋆ R
    refine wp_loop_break_group (fun () mEnd => (Eq ((hkdfExpand pbs ibs L).At out_ws) ⋆
        array (t := i32) ws KList ⋆ region (ws + 256) 160 ⋆ Eq (ipadBs.At (ws + 480)) ⋆
        Eq (opadBs.At (ws + 544)) ⋆ region (ws + 608) 32 ⋆ region (ws + 640) 32 ⋆
        region (ws + 672) 1 ⋆ Eq (ibs.At info) ⋆ Rconst) mEnd)
      (fun rem (idxv, plenv, ()) mL => ∃ (i : Nat) (tbufBs : List UInt8),
        i < nblk ∧ rem = nblk - i ∧ idxv = BitVec.ofNat 64 i ∧
        let st := hkdfExpandLoopState pbs ibs L i
        plenv = BitVec.ofNat 64 st.2.length ∧
        tbufBs.length = 32 ∧ tbufBs.take st.2.length = st.2 ∧
        (Eq (st.1.At out_ws) ⋆ region (out_ws + BitVec.ofNat 64 (32 * i)) (L - 32 * i) ⋆
          array (t := i32) ws KList ⋆ region (ws + 256) 160 ⋆
          Eq (ipadBs.At (ws + 480)) ⋆ Eq (opadBs.At (ws + 544)) ⋆
          region (ws + 608) 32 ⋆ Eq (tbufBs.At (ws + 640)) ⋆
          region (ws + 672) 1 ⋆ Eq (ibs.At info) ⋆ Rconst) mL) ?_ ?_ ?_
    · intro _ () mEnd hmEnd; dsimp only [Blocks.get_here, Rconst] at hmEnd ⊢
      refine stepMemzero_wp hZero (n := hkdfExpandWorkBytes) rfl
        (collapse_work680 (R := Eq ((hkdfExpand pbs ibs L).At out_ws) ⋆
          Eq (pbs.At prk) ⋆ Eq (ibs.At info) ⋆ R)
          hk0Len hipadLen hopadLen (by fperm hmEnd)) fun mFin hmFin => ?_
      rw [wp_ret]; exact hQ mFin (by fperm hmFin)
    · rintro B Lp rem ⟨idxv, plenv, ⟨⟩⟩ mL hB hLp
        ⟨i, tbufBs, hilt, hrem, rfl, hplenv, htbufLen, htbufTake, hmL⟩
      let st := hkdfExpandLoopState pbs ibs L i; let accOut := st.1; let prevT := st.2
      have hprevLenLe : prevT.length ≤ 32 := by
        have := hkdfExpandLoopState_snd_length pbs ibs L i
        dsimp [prevT, st]; rw [this]; split <;> omega
      have haccLen : accOut.length = 32 * i := by
        have := hkdfExpandLoopState_fst_length pbs ibs L i (by omega)
        dsimp [accOut, st]; rw [this, Nat.min_eq_left (by dsimp [nblk] at hilt; omega)]
      change plenv = BitVec.ofNat 64 prevT.length at hplenv; subst hplenv
      dsimp only [Blocks.get_here]
      rw [wp_let_add_eq, wp_let_trunc_eq, wp_store]; dsimp only [Arg.val, lift2, Prod.fst, Prod.snd]
      rw [add_u64_nat i (c := 1) 1 (by omega) rfl,
          show BitVec.setWidth 8 (BitVec.ofNat 64 (i + 1)) =
            (UInt8.ofNat (i + 1)).toBitVec by
            apply BitVec.eq_of_toNat_eq
            simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : i + 1 < 256)]]
      obtain ⟨hokCtr, hm1⟩ := store_region1_u8 (UInt8.ofNat (i + 1)) (by fperm hmL :
        (region (ws + 672) 1 ⋆ (Eq (st.1.At out_ws) ⋆
          region (out_ws + BitVec.ofNat 64 (32 * i)) (L - 32 * i) ⋆
          array (t := i32) ws KList ⋆ region (ws + 256) 160 ⋆
          Eq (ipadBs.At (ws + 480)) ⋆ Eq (opadBs.At (ws + 544)) ⋆
          region (ws + 608) 32 ⋆ Eq (tbufBs.At (ws + 640)) ⋆
          Eq (ibs.At info) ⋆ Rconst)) mL)
      let Rlp := Eq (st.1.At out_ws) ⋆
        region (out_ws + BitVec.ofNat 64 (32 * i)) (L - 32 * i) ⋆
        Eq (opadBs.At (ws + 544)) ⋆ region (ws + 608) 32 ⋆ Rconst
      refine ⟨hokCtr, stepInitCtx_wp hInitIv
        (Eq (ipadBs.At (ws + 480)) ⋆ Eq (tbufBs.At (ws + 640)) ⋆
          Eq (ibs.At info) ⋆ Eq ([UInt8.ofNat (i + 1)].At (ws + 672)) ⋆
          array (t := i32) ws KList ⋆ Rlp)
        (by dsimp only [Rlp]; fperm hm1) fun m2 hm2 => ?_⟩
      refine stepUpdate_wp hUpd [] ipadBs 64
        (Eq (tbufBs.At (ws + 640)) ⋆ Eq (ibs.At info) ⋆
          Eq ([UInt8.ofNat (i + 1)].At (ws + 672)) ⋆ Rlp)
        rfl rfl (by rw [hipadLen]; exact Nat.le_refl _) (by rw [hipadLen]; decide)
        (by decide) (by fperm hm2) fun m3 hm3 => ?_
      rw [List.nil_append,
          List.take_of_length_le (by rw [hipadLen]; exact Nat.le_refl _)] at hm3
      refine stepUpdate_wp hUpd ipadBs tbufBs prevT.length
        (Eq (ipadBs.At (ws + 480)) ⋆ Eq (ibs.At info) ⋆
          Eq ([UInt8.ofNat (i + 1)].At (ws + 672)) ⋆ Rlp)
        (by dsimp [Arg.val]; rw [hipadLen])
        (by dsimp [Arg.val]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
        (by omega) (by rw [htbufLen]; decide) (by rw [hipadLen]; omega)
        (by fperm hm3) fun m4 hm4 => ?_
      rw [htbufTake] at hm4
      refine stepUpdate_wp hUpd (ipadBs ++ prevT) ibs ibs.length
        (Eq (ipadBs.At (ws + 480)) ⋆ Eq (tbufBs.At (ws + 640)) ⋆
          Eq ([UInt8.ofNat (i + 1)].At (ws + 672)) ⋆ Rlp)
        (by dsimp [Arg.val]; rw [List.length_append, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by rw [hipadLen]; omega)])
        (by dsimp [Arg.val]; exact hilen) (Nat.le_refl _) (by omega)
        (by rw [List.length_append, hipadLen]; omega) (by fperm hm4) fun m5 hm5 => ?_
      rw [List.take_of_length_le (Nat.le_refl _)] at hm5
      refine stepUpdate_wp hUpd (ipadBs ++ prevT ++ ibs) [UInt8.ofNat (i + 1)] 1
        (Eq (ipadBs.At (ws + 480)) ⋆ Eq (tbufBs.At (ws + 640)) ⋆ Eq (ibs.At info) ⋆ Rlp)
        (by dsimp [Arg.val]; rw [List.length_append, List.length_append,
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hipadLen]; omega)]
            simp [hipadLen])
        rfl (Nat.le_refl _) (by simp)
        (by rw [List.length_append, List.length_append, hipadLen]; omega)
        (by fperm hm5) fun m6 hm6 => ?_
      dsimp only [List.take] at hm6
      let innerMsg := ipadBs ++ prevT ++ ibs ++ [UInt8.ofNat (i + 1)]
      change (Sha256CtxMem innerMsg (ws + 256) ⋆ _ ⋆ _ ⋆ _) m6 at hm6
      have hinnerLen : innerMsg.length = 64 + prevT.length + ibs.length + 1 := by
        simp [innerMsg, hipadLen]; omega
      let Rfin := Eq (ipadBs.At (ws + 480)) ⋆ Eq (tbufBs.At (ws + 640)) ⋆
        Eq (ibs.At info) ⋆ Eq ([UInt8.ofNat (i + 1)].At (ws + 672)) ⋆
        Eq (st.1.At out_ws) ⋆ region (out_ws + BitVec.ofNat 64 (32 * i)) (L - 32 * i) ⋆
        Eq (opadBs.At (ws + 544)) ⋆ Rconst
      refine stepFinal_wp hFin innerMsg Rfin
        (by dsimp [Arg.val]; rw [hinnerLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
                (by rw [List.length_append, List.length_append, hipadLen]; omega)]
            simp [hipadLen]; omega)
        (by rw [hinnerLen]; omega)
        (by dsimp only [Rlp, Rfin] at hm6 ⊢; fperm hm6) fun m7 hm7 => ?_
      dsimp only [Rfin] at hm7; let idigBs := sha256Digest innerMsg
      let ti := hmacSha256 pbs (prevT ++ ibs ++ [UInt8.ofNat (i + 1)])
      have htiDef : sha256Digest (opadBs ++ idigBs) = ti := by
        dsimp only [ti, hmacSha256, idigBs, innerMsg, opadBs, ipadBs, k0]
        simp [List.append_assoc]
      have htiLen : ti.length = 32 := hmacSha256_length _ _
      have hm7T := sep_bytes_to_region htbufLen (by fperm hm7 :
        (Eq (tbufBs.At (ws + 640)) ⋆ (Eq (idigBs.At (ws + 608)) ⋆ region (ws + 256) 160 ⋆
          array (t := i32) ws KList ⋆ Eq (opadBs.At (ws + 544)) ⋆
          Eq (ipadBs.At (ws + 480)) ⋆ Eq ([UInt8.ofNat (i + 1)].At (ws + 672)) ⋆
          Eq (st.1.At out_ws) ⋆ region (out_ws + BitVec.ofNat 64 (32 * i)) (L - 32 * i) ⋆
          Eq (ibs.At info) ⋆ Rconst)) m7)
      let Router := Eq (ipadBs.At (ws + 480)) ⋆ Eq ([UInt8.ofNat (i + 1)].At (ws + 672)) ⋆
        Eq (st.1.At out_ws) ⋆ region (out_ws + BitVec.ofNat 64 (32 * i)) (L - 32 * i) ⋆
        Eq (ibs.At info) ⋆ Rconst
      refine stepCall (fun () m8 => (Eq (ti.At (ws + 640)) ⋆ Eq (opadBs.At (ws + 544)) ⋆
          Eq (idigBs.At (ws + 608)) ⋆ array (t := i32) ws KList ⋆
          region (ws + 256) 160 ⋆ Router) m8)
        (hOuter _ m7 _ X ⟨opadBs, idigBs, Router, hopadLen, sha256Digest_length _,
          by dsimp only [Router, Arg.val]; fperm hm7T,
          fun _ h => by rwa [htiDef] at h⟩) fun () m8 hm8 => ?_
      dsimp only [Router] at hm8
      simp only [wp_let_shl_eq, wp_let_sub_eq, wp_let_cmp_eq, wp_let_select_eq, wp_let_add_eq,
        Arg.val, cast_eq, lift2, liftCmp, evalBits_ult_eq]
      let remOut := L - 32 * i; let takeLen := min 32 remOut
      rw [show ((5 : BitVec 64).toNat % 64) = 5 from rfl, bv64_shl5_nat i (by omega), ← hokmBv,
        bv64_sub_nat L (32 * i) (by omega) (by omega), show L - 32 * i = remOut from rfl,
          bv64_ult_const_decide remOut (k := 32) 32 (by omega) rfl, hokmBv]
      have hregRem : region (out_ws + BitVec.ofNat 64 (32 * i)) remOut =
          (region (out_ws + BitVec.ofNat 64 (32 * i)) takeLen ⋆
            region (out_ws + BitVec.ofNat 64 (32 * i + takeLen)) (remOut - takeLen)) := by
        have hs := (region_merge_eq (a := out_ws + BitVec.ofNat 64 (32 * i))
          (n1 := takeLen) (n2 := remOut - takeLen) (n := remOut)
          (by dsimp [takeLen]; omega) (by dsimp [remOut]; omega)).symm
        rwa [bv_add_ofNat_add] at hs
      rw [show st.1 = accOut from rfl, show L - 32 * i = remOut from rfl, hregRem] at hm8
      let Rcp := Eq (opadBs.At (ws + 544)) ⋆ Eq (idigBs.At (ws + 608)) ⋆
        array (t := i32) ws KList ⋆ region (ws + 256) 160 ⋆
        Eq (ipadBs.At (ws + 480)) ⋆ Eq ([UInt8.ofNat (i + 1)].At (ws + 672)) ⋆
        Eq (accOut.At out_ws) ⋆
        region (out_ws + BitVec.ofNat 64 (32 * i + takeLen)) (remOut - takeLen) ⋆
        Eq (ibs.At info) ⋆ Rconst
      refine stepCopy_wp hCopy (n := takeLen) (R := Rcp)
        (by by_cases hlt : remOut < 32 <;>
          simp [hlt, takeLen, Nat.mod_eq_of_lt (by omega : remOut < 2 ^ 64)] <;> omega)
        (by rw [htiLen]; dsimp [takeLen]; omega) (by rw [htiLen]; decide)
        (by dsimp only [Rcp]; fperm hm8) fun m9 hm9 => ?_
      dsimp only [Rcp] at hm9
      have hm9C1 := sep_bytes_to_region (n := 1) rfl (by fperm hm9 :
        (Eq ([UInt8.ofNat (i + 1)].At (ws + 672)) ⋆ (Eq (idigBs.At (ws + 608)) ⋆
            Eq ((ti.take takeLen).At (out_ws + BitVec.ofNat 64 (32 * i))) ⋆
            Eq (accOut.At out_ws) ⋆
            region (out_ws + BitVec.ofNat 64 (32 * i + takeLen)) (remOut - takeLen) ⋆
            array (t := i32) ws KList ⋆ region (ws + 256) 160 ⋆
            Eq (ipadBs.At (ws + 480)) ⋆ Eq (opadBs.At (ws + 544)) ⋆
            Eq (ti.At (ws + 640)) ⋆ Eq (ibs.At info) ⋆ Rconst)) m9)
      have hm9C2 := sep_bytes_to_region (sha256Digest_length innerMsg) (by fperm hm9C1 :
        (Eq (idigBs.At (ws + 608)) ⋆ (region (ws + 672) 1 ⋆
            Eq ((ti.take takeLen).At (out_ws + BitVec.ofNat 64 (32 * i))) ⋆
            Eq (accOut.At out_ws) ⋆
            region (out_ws + BitVec.ofNat 64 (32 * i + takeLen)) (remOut - takeLen) ⋆
            array (t := i32) ws KList ⋆ region (ws + 256) 160 ⋆
            Eq (ipadBs.At (ws + 480)) ⋆ Eq (opadBs.At (ws + 544)) ⋆
            Eq (ti.At (ws + 640)) ⋆ Eq (ibs.At info) ⋆ Rconst)) m9)
      have hEqAccNext : Eq ((hkdfExpandLoopState pbs ibs L (i + 1)).1.At out_ws) =
          (Eq (accOut.At out_ws) ⋆
            Eq ((ti.take takeLen).At (out_ws + BitVec.ofNat 64 (32 * i)))) := by
        change Eq ((accOut ++ ti.take takeLen).At out_ws) = _
        rw [eq_append_At out_ws accOut (ti.take takeLen)
              (by rw [haccLen, List.length_take]; dsimp [takeLen, remOut]; omega), haccLen]
      have hm9M : ((Eq (accOut.At out_ws) ⋆
          Eq ((ti.take takeLen).At (out_ws + BitVec.ofNat 64 (32 * i)))) ⋆
          region (out_ws + BitVec.ofNat 64 (32 * i + takeLen)) (remOut - takeLen) ⋆
          array (t := i32) ws KList ⋆ region (ws + 256) 160 ⋆
          Eq (ipadBs.At (ws + 480)) ⋆ Eq (opadBs.At (ws + 544)) ⋆
          region (ws + 608) 32 ⋆ Eq (ti.At (ws + 640)) ⋆
          region (ws + 672) 1 ⋆ Eq (ibs.At info) ⋆ Rconst) m9 := by fperm hm9C2
      rw [← hEqAccNext] at hm9M
      rw [show ((okm_len + 31) >>> 5) = BitVec.ofNat 64 nblk from hnblkBv]
      sym =>
        fsteps_nogrp
        · tactic =>
            have hc' : i + 1 < nblk := by
              rw [show (1 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : nblk < 2 ^ 64)] at hc
              exact hc
            rw [add_u64_nat i (c := 1) 1 (by omega) rfl]
            rw [show takeLen = 32 by dsimp [takeLen, remOut]; dsimp [nblk] at hc'; omega,
                show 32 * i + 32 = 32 * (i + 1) by omega,
                show remOut - 32 = L - 32 * (i + 1) by dsimp [remOut]; omega] at hm9M
            exact hLp (nblk - (i + 1)) _ m9 (by omega) ⟨i + 1, ti, hc', rfl, rfl,
              by change (32 : BitVec 64) = BitVec.ofNat 64 ti.length; rw [htiLen]; rfl,
              htiLen, by change ti.take ti.length = ti
                         exact List.take_of_length_le (Nat.le_refl _), hm9M⟩
        · tactic =>
            have hi1Eq : i + 1 = nblk := by
              rw [show (1 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : nblk < 2 ^ 64)] at hc
              omega
            rw [show takeLen = remOut by dsimp [takeLen, remOut]; dsimp [nblk] at hi1Eq; omega,
                Nat.sub_self, region_zero, hi1Eq,
                hkdfExpandLoopState_eq_hkdfExpand pbs ibs L] at hm9M
            have hm9End := sep_bytes_to_region htiLen (by fperm hm9M :
              (Eq (ti.At (ws + 640)) ⋆ (Eq ((hkdfExpand pbs ibs L).At out_ws) ⋆ emp ⋆
                array (t := i32) ws KList ⋆ region (ws + 256) 160 ⋆
                Eq (ipadBs.At (ws + 480)) ⋆ Eq (opadBs.At (ws + 544)) ⋆
                region (ws + 608) 32 ⋆ region (ws + 672) 1 ⋆ Eq (ibs.At info) ⋆ Rconst)) m9)
            rw [sep_emp] at hm9End; fperm hm9End
    · intro _ Lp _ hLp; rw [wp_jump]; dsimp only [vals, Arg.val]
      have hm4' : (region (ws + 640) 32 ⋆ (region out_ws L ⋆ array (t := i32) ws KList ⋆
          region (ws + 256) 160 ⋆ Eq (ipadBs.At (ws + 480)) ⋆ Eq (opadBs.At (ws + 544)) ⋆
          region (ws + 608) 32 ⋆ region (ws + 672) 1 ⋆ Eq (ibs.At info) ⋆ Rconst)) m4 := by
        dsimp only [Rconst]; fperm hm4
      obtain ⟨tbuf0, htbuf0Len, hm4T⟩ := region_sep_elim hm4'
      refine hLp nblk (0#64, 0#64, ()) m4
        ⟨0, tbuf0, hnblkPos, by omega, rfl, rfl, htbuf0Len, rfl, ?_⟩
      dsimp only [hkdfExpandLoopState]
      rw [← eq_nil_At out_ws, Nat.mul_zero, Nat.sub_zero,
          show out_ws + BitVec.ofNat 64 0 = out_ws from BitVec.add_zero out_ws]
      fperm hm4T

@[expose] public def hkdfExpandSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (out_ws, okm_len, prk, prk_len, info, info_len, ()) m Q _ =>
    if hkdfExpandValid okm_len prk_len info_len then
      ∃ (pbs ibs : List UInt8) (R : Mem 64 → Prop),
        prk_len.toNat = pbs.length ∧ info_len.toNat = ibs.length ∧
        (region out_ws (okm_len.toNat + hkdfExpandWorkBytes) ⋆
          Eq (pbs.At prk) ⋆ Eq (ibs.At info) ⋆ R) m ∧
        ∀ m', (Eq ((hkdfExpand pbs ibs okm_len.toNat).At out_ws) ⋆
          Eq ((List.replicate hkdfExpandWorkBytes 0).At (out_ws + okm_len)) ⋆
          Eq (pbs.At prk) ⋆ Eq (ibs.At info) ⋆ R) m' → Q (1#64, ()) m'
    else Q (0#64, ()) m
private theorem hkdfExpandBody_eq_core {V : Ty → Type} {L : List Ty → Type}
    (out_ws okm_len prk prk_len info info_len : V i64) :
    hkdfExpandBody V L (out_ws, okm_len, prk, prk_len, info, info_len, ()) =
      tqbe { %bad_okm:b = cugtl %okm_len, 8160
        jnz %bad_okm, { ret 0 }, { %short_prk:b = cultl %prk_len, 32
          jnz %short_prk, { ret 0 }, {
            %big_prk:b = cugel %prk_len, imm ⟨BitVec.ofNat 64 maxMsgBytes⟩
            jnz %big_prk, { ret 0 }, {
              %big_info:b = cugel %info_len, imm ⟨BitVec.ofNat 64 maxMsgBytes⟩
              jnz %big_info, { ret 0 },
              { ⟨hkdfExpandCoreExpr out_ws okm_len prk prk_len info info_len⟩ } } } } } := rfl
public theorem hkdfExpand_wp (Γ : Env)
    (hInitK : ∀ xs m Q X, sha256InitKSpec xs m Q X → Γ "sha256_init_k" [i64] [] xs m Q X)
    (hInitIv : ∀ xs m Q X, sha256InitIvSpec xs m Q X → Γ "sha256_init_iv" [i64] [] xs m Q X)
    (hNormK : ∀ xs m Q X, hmacNormKeySpec xs m Q X →
      Γ "hmac_norm_key" [i64, i64, i64, i64, i64] [] xs m Q X)
    (hXor : ∀ xs m Q X, hmacXorPad64Spec xs m Q X →
      Γ "hmac_xor_pad64" [i64, i64, i64] [] xs m Q X)
    (hUpd : ∀ xs m Q X, sha256CtxUpdateSpec xs m Q X →
      Γ "sha256_ctx_update" [i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hFin : ∀ xs m Q X, sha256CtxFinalSpec xs m Q X →
      Γ "sha256_ctx_final" [i64, i64, i64, i64] [] xs m Q X)
    (hOuter : ∀ xs m Q X, hmacOuterHashSpec xs m Q X →
      Γ "hmac_outer_hash" [i64, i64, i64, i64, i64] [] xs m Q X)
    (hCopy : ∀ xs m Q X, hmacCopyBytesSpec xs m Q X →
      Γ "hmac_copy_bytes" [i64, i64, i64] [] xs m Q X)
    (hZero : ∀ xs m Q X, hmacMemzeroSpec xs m Q X → Γ "hmac_memzero" [i64, i64] [] xs m Q X) :
    ∀ xs m Q X, hkdfExpandSpec xs m Q X → Func.wp Γ hkdfExpandBody xs m Q X := by
  rintro ⟨out_ws, okm_len, prk, prk_len, info, info_len, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, hkdfExpandSpec] at hspec ⊢
  rw [hkdfExpandBody_eq_core, show BitVec.ofNat 64 maxMsgBytes = 0x1000000000000000#64 from rfl]
  generalize hcore : hkdfExpandCoreExpr (V := Val) (L := Cont)
    out_ws okm_len prk prk_len info info_len = core
  by_cases hv : hkdfExpandValid okm_len prk_len info_len
  · rw [ite_eq_left hv] at hspec
    rcases hspec with ⟨pbs, ibs, R, hplen, hilen, hm, hQ⟩
    rcases hv with ⟨h1, h2, h3, h4⟩
    have h1' : okm_len.toNat ≤ 8160 := h1
    have h3' : prk_len.toNat < 1152921504606846976 := h3
    have h4' : info_len.toNat < 1152921504606846976 := h4
    sym =>
      fsteps_nogrp
      tactic =>
        subst hcore
        exact hkdfExpandCore_wp Γ hInitK hInitIv hNormK hXor hUpd hFin hOuter hCopy hZero
          h1 h3 h4 hplen hilen hm hQ
  · rw [ite_eq_right hv] at hspec
    have hnv : ¬ (okm_len.toNat ≤ 8160 ∧ 32 ≤ prk_len.toNat ∧
        prk_len.toNat < 1152921504606846976 ∧ info_len.toNat < 1152921504606846976) := hv
    sym => fsteps_nogrp
@[expose] public def hmacHkdfFiExecSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (p1, len1, p2, len2, po, n, ()) m Q _ =>
    ∃ (mode param : BitVec 64) (in1 in2 : List UInt8) (R : Mem 64 → Prop),
      let hdr : FiHdr := ⟨UInt64.ofBitVec mode, UInt64.ofBitVec param⟩
      len1.toNat = 16 + in1.length ∧ len2.toNat = in2.length ∧ 16 + in1.length < 2 ^ 64 ∧
      fiModeValid mode param in1.length in2.length n.toNat ∧
      (bytes p1 (hdr.encode ++ in1) ⋆ bytes p2 in2 ⋆ region po n.toNat ⋆ R) m ∧
      ∀ m', (bytes po (fiModeOut mode param in1 in2) ⋆
        region (po + BitVec.ofNat 64 (fiModeOut mode param in1 in2).length)
          (n.toNat - (fiModeOut mode param in1 in2).length) ⋆
        bytes p1 (hdr.encode ++ in1) ⋆ bytes p2 in2 ⋆ R) m' → Q (1#64, ()) m'
private theorem fi_split_po (po : BitVec 64) (outL wkL cap : Nat)
    (h1 : outL + wkL ≤ cap) (h2 : cap ≤ 2 ^ 64) :
    region po cap = (region po outL ⋆ region (po + BitVec.ofNat 64 outL) wkL ⋆
      region (po + BitVec.ofNat 64 (outL + wkL)) (cap - outL - wkL)) := by
  have hs1 : region po (outL + (cap - outL)) =
      region po outL ⋆ region (po + BitVec.ofNat 64 outL) (cap - outL) := region_split (by omega)
  have hs2 : region (po + BitVec.ofNat 64 outL) (wkL + (cap - outL - wkL)) =
      region (po + BitVec.ofNat 64 outL) wkL ⋆
        region (po + BitVec.ofNat 64 (outL + wkL)) (cap - outL - wkL) := by
    rw [region_split (by omega), bv_add_ofNat_add]
  rw [show outL + (cap - outL) = cap by omega] at hs1
  rw [show wkL + (cap - outL - wkL) = cap - outL by omega] at hs2; rw [hs1, hs2]; sep_perm
private theorem fi_merge_tail (po : BitVec 64) (outL wkL cap : Nat) {R : Mem 64 → Prop}
    {m : Mem 64} (h1 : outL + wkL ≤ cap) (h2 : cap ≤ 2 ^ 64)
    (hm : (Eq ((List.replicate wkL 0).At (po + BitVec.ofNat 64 outL)) ⋆
      (region (po + BitVec.ofNat 64 (outL + wkL)) (cap - outL - wkL) ⋆ R)) m) :
    (region (po + BitVec.ofNat 64 outL) (cap - outL) ⋆ R) m := by
  have hr := sep_bytes_to_region (n := wkL) List.length_replicate hm
  have hr' : ((region (po + BitVec.ofNat 64 outL) wkL ⋆
      region (po + BitVec.ofNat 64 outL + BitVec.ofNat 64 wkL) (cap - outL - wkL)) ⋆ R) m := by
    rw [bv_add_ofNat_add]; fperm hr
  rwa [region_merge_eq (n := cap - outL) (by omega) (by omega)] at hr'
public theorem hmacHkdfFiExec_wp (Γ : Env) (hHash : ∀ xs m Q X, sha256HashSpec xs m Q X →
      Γ "sha256_hash" [i64, i64, i64, i64] [i64] xs m Q X)
    (hHmac : ∀ xs m Q X, hmacSha256Spec xs m Q X →
      Γ "hmac_sha256" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hExt : ∀ xs m Q X, hkdfExtractSpec xs m Q X →
      Γ "hkdf_extract_sha256" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hExp : ∀ xs m Q X, hkdfExpandSpec xs m Q X →
      Γ "hkdf_expand_sha256" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, hmacHkdfFiExecSpec xs m Q X → Func.wp Γ hmacHkdfFiExecBody xs m Q X := by
  rintro ⟨(p1 : BitVec 64), (len1 : BitVec 64), (p2 : BitVec 64), (len2 : BitVec 64),
    (po : BitVec 64), (n : BitVec 64), ⟨⟩⟩ m Q X
    ⟨mode, param, in1, in2, R, hlen1, hlen2, hlen1Fit, hval, hm, hQ⟩
  let hdr : FiHdr := ⟨UInt64.ofBitVec mode, UInt64.ofBitVec param⟩
  have hHdr : hdr.encode.length = 16 := FiHdr.encode_length hdr
  have h1lt : in1.length < 2 ^ 64 := by omega
  have hcapFit : n.toNat ≤ 2 ^ 64 := Nat.le_of_lt n.isLt
  have hlen1Bytes : (hdr.encode ++ in1).length ≤ 2 ^ 64 := by rw [List.length_append, hHdr]; omega
  have hld0 : loadVal m i64 p1 = some mode := by
    simpa [hdr] using loadVal_fiHdr_p0 (base := p1) (h := hdr) (xs := in1)
      (R := bytes p2 in2 ⋆ region po n.toNat ⋆ R) hlen1Bytes (by fperm hm)
  have hld1 : loadVal m i64 (p1 + 8) = some param := by
    simpa [hdr] using loadVal_fiHdr_p1 (base := p1) (h := hdr) (xs := in1)
      (R := bytes p2 in2 ⋆ region po n.toNat ⋆ R) hlen1Bytes (by fperm hm)
  have hsub1 : len1 - 16 = BitVec.ofNat 64 in1.length := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, hlen1, show (16 : BitVec 64).toNat = 16 from rfl,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1lt]
    omega
  have h1bv : (BitVec.ofNat 64 in1.length).toNat = in1.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1lt]
  dsimp only [Func.wp, hmacHkdfFiExecBody]
  simp only [wp_let_cmp_eq, wp_let_add_eq, wp_let_sub_eq, wp_load, wp_jnz, wp_ret,
    Arg.val, vals, cast_eq, lift2, liftCmp, evalBits_ult_eq, evalBits_ugt_eq,
    evalBits_eq_beq, beq_iff_eq, beq_eq_false_iff_ne]
  rw [show len1.ult 16 = false by simp [BitVec.ult, hlen1]]
  refine ⟨fun hf => Bool.noConfusion hf, fun _ => ⟨mode, hld0, param, hld1, ?_⟩⟩
  rw [hsub1]
  rcases hval with ⟨hin1Ok, hin2Ok, hcases⟩
  have hmSp1 : (Eq ((hdr.encode ++ in1).At p1) ⋆ Eq (in2.At p2) ⋆ region po n.toNat ⋆ R) m := hm
  rw [eq_append_At p1 hdr.encode in1 (by rw [hHdr]; omega), hHdr] at hmSp1
  rcases hcases with ⟨rfl, hnCap⟩ | ⟨rfl, hnCap⟩ | ⟨rfl, hnCap⟩ | ⟨rfl, hpMax, hpMin, hnCap⟩
  · refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
    rw [show n.ult 608 = false by simp [BitVec.ult, fiDigestMinOutBytes] at hnCap ⊢; omega]
    refine ⟨fun hf => Bool.noConfusion hf, fun _ => ?_⟩
    rw [fi_split_po po 32 sha256WorkBytes n.toNat
      (by dsimp [sha256WorkBytes, fiDigestMinOutBytes] at hnCap ⊢; omega) hcapFit] at hmSp1
    let Rf := region (po + BitVec.ofNat 64 (32 + sha256WorkBytes))
      (n.toNat - 32 - sha256WorkBytes) ⋆ Eq (hdr.encode.At p1) ⋆ Eq (in2.At p2) ⋆ R
    refine stepCall (fun (r0, ()) m1 => r0 = 1#64 ∧
        (Eq ((sha256Digest in1).At po) ⋆ Eq (in1.At (p1 + 16#64)) ⋆
          Eq ((List.replicate sha256WorkBytes 0).At (po + 32#64)) ⋆ Rf) m1)
      (hHash _ m _ X (by
        dsimp only [sha256HashSpec, vals, Arg.val]; rw [ite_eq_left (h1bv.symm ▸ hin1Ok)]
        exact ⟨in1, Rf, h1bv, by
          dsimp only [Rf]; simp only [BitVec.ofNat_eq_ofNat] at hmSp1 ⊢; fperm hmSp1,
          fun _ h => ⟨rfl, h⟩⟩))
      fun ⟨r0, ⟨⟩⟩ m1 ⟨hr0, hm1⟩ => ?_
    subst hr0; change Q (1#64, ()) m1; dsimp only [Rf] at hm1
    have hmg := fi_merge_tail po 32 sha256WorkBytes n.toNat
      (by dsimp [sha256WorkBytes, fiDigestMinOutBytes] at hnCap ⊢; omega) hcapFit
      (by fperm hm1 : (Eq ((List.replicate sha256WorkBytes 0).At (po + BitVec.ofNat 64 32)) ⋆
        (region (po + BitVec.ofNat 64 (32 + sha256WorkBytes)) (n.toNat - 32 - sha256WorkBytes) ⋆
        (Eq ((sha256Digest in1).At po) ⋆ (Eq (hdr.encode.At p1) ⋆
          Eq (in1.At (p1 + BitVec.ofNat 64 16))) ⋆ Eq (in2.At p2) ⋆ R))) m1)
    rw [← hHdr, ← eq_append_At p1 hdr.encode in1 (by rw [hHdr]; omega)] at hmg
    refine hQ m1 ?_; dsimp only [fiModeOut, bytes, hdr] at hmg ⊢
    rw [ite_eq_left rfl, sha256Digest_length]; fperm hmg
  · refine ⟨fun h0 => absurd h0 (by decide), fun _ => ⟨fun _ => ?_, fun hne => absurd rfl hne⟩⟩
    rw [show n.ult 608 = false by simp [BitVec.ult, fiDigestMinOutBytes] at hnCap ⊢; omega]
    refine ⟨fun hf => Bool.noConfusion hf, fun _ => ?_⟩
    rw [fi_split_po po 32 hmacWorkBytes n.toNat
      (by dsimp [hmacWorkBytes, fiDigestMinOutBytes] at hnCap ⊢; omega) hcapFit] at hmSp1
    let Rf := region (po + BitVec.ofNat 64 (32 + hmacWorkBytes))
      (n.toNat - 32 - hmacWorkBytes) ⋆ Eq (hdr.encode.At p1) ⋆ R
    refine stepCall (fun (r1, ()) m1 => r1 = 1#64 ∧
        (Eq ((hmacSha256 in1 in2).At po) ⋆ Eq (in1.At (p1 + 16#64)) ⋆ Eq (in2.At p2) ⋆
          Eq ((List.replicate hmacWorkBytes 0).At (po + 32#64)) ⋆ Rf) m1)
      (hHmac _ m _ X (by
        dsimp only [hmacSha256Spec, vals, Arg.val]
        rw [ite_eq_left ⟨h1bv.symm ▸ hin1Ok, hlen2.symm ▸ hin2Ok⟩]
        exact ⟨in1, in2, Rf, h1bv, hlen2, by
          dsimp only [Rf]; simp only [BitVec.ofNat_eq_ofNat] at hmSp1 ⊢; fperm hmSp1,
          fun _ h => ⟨rfl, h⟩⟩))
      fun ⟨r1, ⟨⟩⟩ m1 ⟨hr1, hm1⟩ => ?_
    subst hr1; change Q (1#64, ()) m1; dsimp only [Rf] at hm1
    have hmg := fi_merge_tail po 32 hmacWorkBytes n.toNat
      (by dsimp [hmacWorkBytes, fiDigestMinOutBytes] at hnCap ⊢; omega) hcapFit
      (by fperm hm1 : (Eq ((List.replicate hmacWorkBytes 0).At (po + BitVec.ofNat 64 32)) ⋆
        (region (po + BitVec.ofNat 64 (32 + hmacWorkBytes)) (n.toNat - 32 - hmacWorkBytes) ⋆
        (Eq ((hmacSha256 in1 in2).At po) ⋆ (Eq (hdr.encode.At p1) ⋆
          Eq (in1.At (p1 + BitVec.ofNat 64 16))) ⋆ Eq (in2.At p2) ⋆ R))) m1)
    rw [← hHdr, ← eq_append_At p1 hdr.encode in1 (by rw [hHdr]; omega)] at hmg
    refine hQ m1 ?_; dsimp only [fiModeOut, bytes, hdr] at hmg ⊢
    rw [ite_eq_right (by decide), ite_eq_left rfl, hmacSha256_length]; fperm hmg
  · refine ⟨fun h0 => absurd h0 (by decide), fun _ => ⟨fun h1 => absurd h1 (by decide),
      fun _ => ⟨fun _ => ?_, fun hne => absurd rfl hne⟩⟩⟩
    rw [show n.ult 608 = false by simp [BitVec.ult, fiDigestMinOutBytes] at hnCap ⊢; omega]
    refine ⟨fun hf => Bool.noConfusion hf, fun _ => ?_⟩
    rw [fi_split_po po 32 hmacWorkBytes n.toNat
      (by dsimp [hmacWorkBytes, fiDigestMinOutBytes] at hnCap ⊢; omega) hcapFit] at hmSp1
    let Rf := region (po + BitVec.ofNat 64 (32 + hmacWorkBytes))
      (n.toNat - 32 - hmacWorkBytes) ⋆ Eq (hdr.encode.At p1) ⋆ R
    refine stepCall (fun (r2, ()) m1 => r2 = 1#64 ∧
        (Eq ((hkdfExtract in1 in2).At po) ⋆ Eq (in1.At (p1 + 16#64)) ⋆ Eq (in2.At p2) ⋆
          Eq ((List.replicate hmacWorkBytes 0).At (po + 32#64)) ⋆ Rf) m1)
      (hExt _ m _ X (by
        dsimp only [hkdfExtractSpec, vals, Arg.val]
        rw [ite_eq_left ⟨h1bv.symm ▸ hin1Ok, hlen2.symm ▸ hin2Ok⟩]
        exact ⟨in1, in2, Rf, h1bv, hlen2, by
          dsimp only [Rf]; simp only [BitVec.ofNat_eq_ofNat] at hmSp1 ⊢; fperm hmSp1,
          fun _ h => ⟨rfl, h⟩⟩))
      fun ⟨r2, ⟨⟩⟩ m1 ⟨hr2, hm1⟩ => ?_
    subst hr2; change Q (1#64, ()) m1; dsimp only [Rf] at hm1
    have hmg := fi_merge_tail po 32 hmacWorkBytes n.toNat
      (by dsimp [hmacWorkBytes, fiDigestMinOutBytes] at hnCap ⊢; omega) hcapFit
      (by fperm hm1 : (Eq ((List.replicate hmacWorkBytes 0).At (po + BitVec.ofNat 64 32)) ⋆
        (region (po + BitVec.ofNat 64 (32 + hmacWorkBytes)) (n.toNat - 32 - hmacWorkBytes) ⋆
        (Eq ((hkdfExtract in1 in2).At po) ⋆ (Eq (hdr.encode.At p1) ⋆
          Eq (in1.At (p1 + BitVec.ofNat 64 16))) ⋆ Eq (in2.At p2) ⋆ R))) m1)
    rw [← hHdr, ← eq_append_At p1 hdr.encode in1 (by rw [hHdr]; omega)] at hmg
    refine hQ m1 ?_; dsimp only [fiModeOut, bytes, hdr] at hmg ⊢
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, hkdfExtract_length]
    fperm hmg
  · refine ⟨fun h0 => absurd h0 (by decide), fun _ => ⟨fun h1 => absurd h1 (by decide),
      fun _ => ⟨fun h2 => absurd h2 (by decide),
        fun _ => ⟨fun _ => ?_, fun hne => absurd rfl hne⟩⟩⟩⟩
    have hpMax' : param.toNat ≤ 8160 := hpMax; have hnCap' : param.toNat + 680 ≤ n.toNat := hnCap
    rw [show (8160 : BitVec 64).ult param = false by
      simp only [BitVec.ult, show (8160 : BitVec 64).toNat = 8160 from rfl,
        decide_eq_false_iff_not]; omega]
    refine ⟨fun hf => Bool.noConfusion hf, fun _ => ?_⟩
    have hneedNat : (param + 680).toNat = param.toNat + 680 := by
      rw [BitVec.toNat_add, show (680 : BitVec 64).toNat = 680 from rfl,
          Nat.mod_eq_of_lt (by omega)]
    rw [show n.ult (param + 680) = false by
      simp only [BitVec.ult, hneedNat, decide_eq_false_iff_not]; omega]
    refine ⟨fun hf => Bool.noConfusion hf, fun _ => ?_⟩
    have hpBv : po + param = po + BitVec.ofNat 64 param.toNat :=
      congrArg (po + ·) (BitVec.eq_of_toNat_eq (by simp))
    have hspExp : region po n.toNat = (region po (param.toNat + hkdfExpandWorkBytes) ⋆
          region (po + BitVec.ofNat 64 (param.toNat + hkdfExpandWorkBytes))
            (n.toNat - param.toNat - hkdfExpandWorkBytes)) := by
      have hs := region_split (a := po) (n1 := param.toNat + hkdfExpandWorkBytes)
        (n2 := n.toNat - param.toNat - hkdfExpandWorkBytes)
        (by dsimp only [hkdfExpandWorkBytes]; omega)
      rwa [show param.toNat + hkdfExpandWorkBytes +
        (n.toNat - param.toNat - hkdfExpandWorkBytes) = n.toNat by
        dsimp only [hkdfExpandWorkBytes]; omega] at hs
    rw [hspExp] at hmSp1
    let Rf := region (po + BitVec.ofNat 64 (param.toNat + hkdfExpandWorkBytes))
      (n.toNat - param.toNat - hkdfExpandWorkBytes) ⋆ Eq (hdr.encode.At p1) ⋆ R
    have hvExp : hkdfExpandValid param (BitVec.ofNat 64 in1.length) len2 :=
      ⟨hpMax, h1bv.symm ▸ hpMin, h1bv.symm ▸ hin1Ok, hlen2.symm ▸ hin2Ok⟩
    refine stepCall (fun (r3, ()) m1 => r3 = 1#64 ∧ (Eq ((hkdfExpand in1 in2 param.toNat).At po) ⋆
          Eq ((List.replicate hkdfExpandWorkBytes 0).At (po + param)) ⋆
          Eq (in1.At (p1 + 16#64)) ⋆ Eq (in2.At p2) ⋆ Rf) m1)
      (hExp _ m _ X (by
        dsimp only [hkdfExpandSpec, vals, Arg.val]; rw [ite_eq_left hvExp]
        exact ⟨in1, in2, Rf, h1bv, hlen2, by
          dsimp only [Rf]; simp only [BitVec.ofNat_eq_ofNat] at hmSp1 ⊢; fperm hmSp1,
          fun _ h => ⟨rfl, h⟩⟩))
      fun ⟨r3, ⟨⟩⟩ m1 ⟨hr3, hm1⟩ => ?_
    subst hr3; change Q (1#64, ()) m1; dsimp only [Rf] at hm1; rw [hpBv] at hm1
    have hmg := fi_merge_tail po param.toNat hkdfExpandWorkBytes n.toNat hnCap hcapFit
      (by fperm hm1 : (Eq ((List.replicate hkdfExpandWorkBytes 0).At
          (po + BitVec.ofNat 64 param.toNat)) ⋆
        (region (po + BitVec.ofNat 64 (param.toNat + hkdfExpandWorkBytes))
          (n.toNat - param.toNat - hkdfExpandWorkBytes) ⋆
        (Eq ((hkdfExpand in1 in2 param.toNat).At po) ⋆ (Eq (hdr.encode.At p1) ⋆
          Eq (in1.At (p1 + BitVec.ofNat 64 16))) ⋆ Eq (in2.At p2) ⋆ R))) m1)
    rw [← hHdr, ← eq_append_At p1 hdr.encode in1 (by rw [hHdr]; omega)] at hmg
    refine hQ m1 ?_; dsimp only [fiModeOut, bytes, hdr] at hmg ⊢
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        hkdfExpand_length]
    fperm hmg
@[expose] public def hmacHkdfEnv (f : Sym) (as bs : List Ty) : Spec as bs :=
  if f == "sha256_init_k" then
    match as, bs with | [.bits 64], [] => sha256InitKSpec | _, _ => fun _ _ _ _ => False
  else if f == "sha256_init_iv" then
    match as, bs with | [.bits 64], [] => sha256InitIvSpec | _, _ => fun _ _ _ _ => False
  else if f == "sha256_store_be" then
    match as, bs with
    | [.bits 64, .bits 64], [] => sha256StoreBeSpec | _, _ => fun _ _ _ _ => False
  else if f == "ct_eq32" then
    match as, bs with
    | [.bits 64, .bits 64], [.bits 64] => ctEq32Spec | _, _ => fun _ _ _ _ => False
  else if f == "hmac_memzero" then
    match as, bs with
    | [.bits 64, .bits 64], [] => hmacMemzeroSpec | _, _ => fun _ _ _ _ => False
  else if f == "hmac_copy_bytes" then
    match as, bs with
    | [.bits 64, .bits 64, .bits 64], [] => hmacCopyBytesSpec | _, _ => fun _ _ _ _ => False
  else if f == "hmac_xor_pad64" then
    match as, bs with
    | [.bits 64, .bits 64, .bits 64], [] => hmacXorPad64Spec | _, _ => fun _ _ _ _ => False
  else if f == "sha256_compress_w" then
    match as, bs with
    | [.bits 64, .bits 64, .bits 64, .bits 64], [] => sha256CompressWSpec
    | _, _ => fun _ _ _ _ => False
  else if f == "sha256_compress_blocks" then
    match as, bs with
    | [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [] => sha256CompressBlocksSpec
    | _, _ => fun _ _ _ _ => False
  else if f == "sha256_ctx_update" then
    match as, bs with
    | [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => sha256CtxUpdateSpec
    | _, _ => fun _ _ _ _ => False
  else if f == "sha256_ctx_final" then
    match as, bs with
    | [.bits 64, .bits 64, .bits 64, .bits 64], [] => sha256CtxFinalSpec
    | _, _ => fun _ _ _ _ => False
  else if f == "sha256_hash_k" then
    match as, bs with
    | [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [] => sha256HashKSpec
    | _, _ => fun _ _ _ _ => False
  else if f == "sha256_hash" then
    match as, bs with
    | [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => sha256HashSpec
    | _, _ => fun _ _ _ _ => False
  else if f == "hmac_norm_key" then
    match as, bs with
    | [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [] => hmacNormKeySpec
    | _, _ => fun _ _ _ _ => False
  else if f == "hmac_outer_hash" then
    match as, bs with
    | [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [] => hmacOuterHashSpec
    | _, _ => fun _ _ _ _ => False
  else if f == "hmac_sha256" then
    match as, bs with
    | [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => hmacSha256Spec
    | _, _ => fun _ _ _ _ => False
  else if f == "hmac_sha256_verify" then
    match as, bs with
    | [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        hmacSha256VerifySpec
    | _, _ => fun _ _ _ _ => False
  else if f == "hkdf_extract_sha256" then
    match as, bs with
    | [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => hkdfExtractSpec
    | _, _ => fun _ _ _ _ => False
  else if f == "hkdf_expand_sha256" then
    match as, bs with
    | [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => hkdfExpandSpec
    | _, _ => fun _ _ _ _ => False
  else if f == "hmac_hkdf_fi_exec" then
    match as, bs with
    | [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        hmacHkdfFiExecSpec
    | _, _ => fun _ _ _ _ => False
  else fun _ _ _ _ => False
public theorem hmacHkdfMod_ok : ModuleOk hmacHkdfEnv hmacHkdfMod :=
  Module.moduleOk_of_checkAcyclic hmacHkdfMod_acyclic hmacHkdfMod_fn_wf (fun _ h xs m Q X hc => by
      simp only [hmacHkdfMod, hmacHkdfFns, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact sha256InitK_wp hmacHkdfEnv xs m Q X hc
      · exact sha256InitIv_wp hmacHkdfEnv xs m Q X hc
      · exact sha256StoreBe_wp hmacHkdfEnv xs m Q X hc
      · exact ctEq32_wp hmacHkdfEnv xs m Q X hc
      · exact hmacMemzero_wp hmacHkdfEnv xs m Q X hc
      · exact hmacCopyBytes_wp hmacHkdfEnv xs m Q X hc
      · exact hmacXorPad64_wp hmacHkdfEnv xs m Q X hc
      · exact sha256CompressW_wp hmacHkdfEnv xs m Q X hc
      · exact sha256CompressBlocks_wp hmacHkdfEnv (fun _ _ _ _ h => h) xs m Q X hc
      · exact sha256CtxUpdate_wp hmacHkdfEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) xs m Q X hc
      · exact sha256CtxFinal_wp hmacHkdfEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) xs m Q X hc
      · exact sha256HashK_wp hmacHkdfEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) xs m Q X hc
      · exact sha256Hash_wp hmacHkdfEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) xs m Q X hc
      · exact hmacNormKey_wp hmacHkdfEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) xs m Q X hc
      · exact hmacOuterHash_wp hmacHkdfEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) xs m Q X hc
      · exact hmacSha256_wp hmacHkdfEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) xs m Q X hc
      · exact hmacSha256Verify_wp hmacHkdfEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) xs m Q X hc
      · exact hkdfExtract_wp hmacHkdfEnv (fun _ _ _ _ h => h) xs m Q X hc
      · exact hkdfExpand_wp hmacHkdfEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) xs m Q X hc
      · exact hmacHkdfFiExec_wp hmacHkdfEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) xs m Q X hc)
public theorem hmacSha256_ct : ∀ xs m tr Q X, hmacSha256CtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct hmacHkdfCtEnv hmacSha256Body xs m tr Q X := by
  rintro ⟨(out : BitVec 64), (key : BitVec 64), (klen : BitVec 64), (msg : BitVec 64),
    (mlen : BitVec 64), (work : BitVec 64), ⟨⟩⟩ m tr Q X hpre
  dsimp only [Func.wpGen, hmacSha256Body]; dsimp only [hmacSha256CtSpec, ctSpecCond1] at hpre
  t_ct_unfold; have huk := bv64_ule_maxMsg klen; have hum := bv64_ule_maxMsg mlen
  refine ⟨fun hgk => ?_, fun hlk => ?_⟩
  · have hnk := huk.1.mp hgk; rw [ite_eq_right (fun h => hnk h.1)] at hpre
    simpa [hmacSha256Leak, hnk, hgk] using hpre
  · have hkok := huk.2.mp hlk; rw [hlk]
    refine ⟨fun hgm => ?_, fun hlm => ?_⟩
    · have hnm := hum.1.mp hgm; rw [ite_eq_right (fun h => hnm h.2)] at hpre
      simpa [hmacSha256Leak, hkok, hnm, hgm, List.append_assoc] using hpre
    · have hmok := hum.2.mp hlm; rw [hlm]
      rw [ite_eq_left ⟨hkok, hmok⟩] at hpre; rcases hpre with ⟨R, hm, hQ⟩
      have hspW := split_work576_ct work; have hm0 := hm; rw [hspW] at hm0
      let ctx := work + 256#64; let kblk := work + 416#64
      let pad := work + 480#64; let idig := work + 544#64
      refine ctCall0 (P := region work 256)
        (R := region ctx 160 ⋆ region kblk 64 ⋆ region pad 64 ⋆ region idig 32 ⋆
          region out 32 ⋆ region key klen.toNat ⋆ region msg mlen.toNat ⋆ R)
        (fun _ _ h => h) (by fperm hm0) fun m1 hm1 => ?_
      t_ct_unfold
      refine ctCall0 (P := region kblk 64 ⋆ region key klen.toNat ⋆
          region work 256 ⋆ region ctx 160)
        (R := region pad 64 ⋆ region idig 32 ⋆ region out 32 ⋆ region msg mlen.toNat ⋆ R)
        (fun _ _ h => h) (by fperm hm1) fun m2 hm2 => ?_
      refine ctCall0 (P := region pad 64 ⋆ region kblk 64)
        (R := region work 256 ⋆ region ctx 160 ⋆ region idig 32 ⋆ region out 32 ⋆
          region key klen.toNat ⋆ region msg mlen.toNat ⋆ R)
        (fun _ _ h => h) (by fperm hm2) fun m3 hm3 => ?_
      have hspCtx : region ctx 160 = (region ctx 32 ⋆ region (ctx + 32#64) 128) :=
        region_split (a := ctx) (n1 := 32) (n2 := 128) (by decide)
      have hm3C := hm3; rw [hspCtx] at hm3C
      refine ctCall0 (P := region ctx 32)
        (R := region (ctx + 32#64) 128 ⋆ region work 256 ⋆ region kblk 64 ⋆ region pad 64 ⋆
          region idig 32 ⋆ region out 32 ⋆ region key klen.toNat ⋆ region msg mlen.toNat ⋆ R)
        (fun _ _ h => h) (by fperm hm3C) fun m4 hm4 => ?_
      have hm4U : (region ctx 160 ⋆ region pad 64 ⋆ region work 256 ⋆
          (region kblk 64 ⋆ region idig 32 ⋆ region out 32 ⋆
            region key klen.toNat ⋆ region msg mlen.toNat ⋆ R)) m4 := by
        rw [hspCtx]; fperm hm4
      refine ctCallUpdate (dlen := 64) (R := region kblk 64 ⋆ region idig 32 ⋆ region out 32 ⋆
          region key klen.toNat ⋆ region msg mlen.toNat ⋆ R)
        (by decide) (by decide) (by dsimp only [Arg.val]; exact hm4U) fun m5 hm5 => ?_
      dsimp only [Arg.val] at hm5 ⊢; rw [show (0#64 + 64#64 : BitVec 64) = 64#64 from rfl]
      refine ctCallUpdate (dlen := mlen.toNat)
        (R := region kblk 64 ⋆ region pad 64 ⋆ region idig 32 ⋆
          region out 32 ⋆ region key klen.toNat ⋆ R)
        (by dsimp only [Arg.val]; exact Nat.le_refl _) (Nat.le_of_lt mlen.isLt)
        (by dsimp only [Arg.val, ctx, kblk, pad, idig] at hm5 ⊢; fperm hm5) fun m6 hm6 => ?_
      dsimp only [Arg.val] at hm6 ⊢
      refine ctCall0 (P := region idig 32 ⋆ region ctx 160 ⋆ region work 256)
        (R := region kblk 64 ⋆ region pad 64 ⋆ region out 32 ⋆
          region key klen.toNat ⋆ region msg mlen.toNat ⋆ R)
        (fun _ _ h => h)
        (by dsimp only [ctx, kblk, pad, idig] at hm6 ⊢; fperm hm6) fun m7 hm7 => ?_
      refine ctCall0 (P := region pad 64 ⋆ region kblk 64)
        (R := region work 256 ⋆ region ctx 160 ⋆ region idig 32 ⋆ region out 32 ⋆
          region key klen.toNat ⋆ region msg mlen.toNat ⋆ R)
        (fun _ _ h => h)
        (by dsimp only [ctx, kblk, pad, idig] at hm7 ⊢; fperm hm7) fun m8 hm8 => ?_
      refine ctCall0 (P := region out 32 ⋆ region pad 64 ⋆ region idig 32 ⋆
          region work 256 ⋆ region ctx 160)
        (R := region kblk 64 ⋆ region key klen.toNat ⋆ region msg mlen.toNat ⋆ R)
        (fun _ _ h => h)
        (by dsimp only [ctx, kblk, pad, idig] at hm8 ⊢; fperm hm8) fun m9 hm9 => ?_
      have hm9W : (region work hmacWorkBytes ⋆ (region out 32 ⋆ region key klen.toNat ⋆
          region msg mlen.toNat ⋆ R)) m9 := by
        rw [hspW]; dsimp only [ctx, kblk, pad, idig] at hm9; fperm hm9
      refine ctCallMemzero (blen := hmacWorkBytes)
        (R := region out 32 ⋆ region key klen.toNat ⋆ region msg mlen.toNat ⋆ R)
        (by decide) (by decide) hm9W fun m10 hm10 => ?_
      t_ct_unfold; dsimp only [Arg.val] at hm10
      simpa [hmacSha256Leak, hkok, hmok, ctx, kblk, pad, idig, List.append_assoc,
        BitVec.ofNat_eq_ofNat] using hQ m10 (by fperm hm10)
private theorem ctCallCond1 {rs as : List Ty} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    {f : Sym} {args : Tup (Arg Val) as} {k : Tup Val [i64] → Expr Val (ContG LeakTrace) rs}
    {cond : Prop} [Decidable cond] {P R : Mem 64 → Prop} {l : LeakTrace} {m : Mem 64}
    {tr : LeakTrace} (hcond : cond)
    (hspec : hmacHkdfCtEnv.call f as [i64] (vals args) m (tr ++ [.call f]) =
      fun Q0 _ => ctSpecCond1 cond P l Q0 m (tr ++ [.call f]))
    (hm : (P ⋆ R) m)
    (hk : ∀ m', (P ⋆ R) m' →
      wpGen ObsSem.ct hmacHkdfCtEnv Q X (k (1#64, ())) m' ((tr ++ [.call f]) ++ l)) :
    wpGen ObsSem.ct hmacHkdfCtEnv Q X (.call (as := as) (bs := [i64]) f args k) m tr := by
  refine wpGen_ct_call_has (fun r m1 tr1 => r = (1#64, ()) ∧ (P ⋆ R) m1 ∧
      tr1 = (tr ++ [.call f]) ++ l)
    (by rw [hspec]; dsimp only [ctSpecCond1]; rw [ite_eq_left hcond]
        exact ⟨R, hm, fun _ h => ⟨rfl, h, rfl⟩⟩) ?_
  rintro _ m1 _ ⟨rfl, hm1, rfl⟩; exact hk m1 hm1
public theorem hmacSha256Verify_ct : ∀ xs m tr Q X, hmacSha256VerifyCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct hmacHkdfCtEnv hmacSha256VerifyBody xs m tr Q X := by
  rintro ⟨tag, key, klen, msg, mlen, work, ⟨⟩⟩ m tr Q X hpre
  dsimp only [Func.wpGen, hmacSha256VerifyBody]; dsimp only [hmacSha256VerifyCtSpec] at hpre
  t_ct_unfold
  by_cases hok : klen.toNat < maxMsgBytes ∧ mlen.toNat < maxMsgBytes
  · rw [ite_eq_left hok] at hpre; rcases hpre with ⟨R, hm, hQ⟩
    have hspW : region work hmacVerifyWorkBytes =
        (region work 32 ⋆ region (work + 32#64) hmacWorkBytes) :=
      region_split (a := work) (n1 := 32) (n2 := hmacWorkBytes) (by decide)
    have hm0 := hm; rw [hspW] at hm0
    refine ctCallCond1 (P := region work 32 ⋆ region key klen.toNat ⋆ region msg mlen.toNat ⋆
        region (work + 32#64) hmacWorkBytes) (R := region tag 32 ⋆ R)
      (l := hmacSha256Leak work key klen msg mlen (work + 32#64)) hok rfl (by fperm hm0)
      fun m1 hm1 => ?_
    t_ct_unfold; dsimp only [CmpOp.evalBits]
    rw [show decide (1#64 = 0#64) = false from rfl]
    refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    refine wpGen_ct_call_has (fun r m2 tr2 =>
        (region tag 32 ⋆ region work 32 ⋆ (region key klen.toNat ⋆ region msg mlen.toNat ⋆
          region (work + 32#64) hmacWorkBytes ⋆ R)) m2 ∧
        tr2 = (((tr ++ [.call "hmac_sha256"]) ++
          hmacSha256Leak work key klen msg mlen (work + 32#64) ++ [.branch false]) ++
          [.call "ct_eq32"]) ++ ctEq32Leak tag work)
      (by rw [show hmacHkdfCtEnv.call "ct_eq32" [i64, i64] [i64] = ctEq32CtSpec from rfl]
          dsimp only [ctEq32CtSpec, vals, Arg.val]
          exact ⟨region key klen.toNat ⋆ region msg mlen.toNat ⋆
            region (work + 32#64) hmacWorkBytes ⋆ R, by fperm hm1,
            fun _ _ h => ⟨h, by simp only [List.append_assoc]⟩⟩) ?_
    rintro ⟨eqv, ⟨⟩⟩ m2 _ ⟨hm2, rfl⟩
    refine ctCallMemzero (blen := 32)
      (R := region tag 32 ⋆ region key klen.toNat ⋆ region msg mlen.toNat ⋆
        region (work + 32#64) hmacWorkBytes ⋆ R)
      (by decide) (by decide) (by dsimp only [Arg.val]; fperm hm2) fun m3 hm3 => ?_
    t_ct_unfold; dsimp only [Arg.val] at hm3
    have hm3M : (region tag 32 ⋆ region key klen.toNat ⋆ region msg mlen.toNat ⋆
        (region work 32 ⋆ region (work + 32#64) hmacWorkBytes) ⋆ R) m3 := by fperm hm3
    rw [← hspW] at hm3M
    simpa [hmacSha256VerifyLeak, hok, List.append_assoc, BitVec.ofNat_eq_ofNat]
      using hQ eqv m3 hm3M
  · rw [ite_eq_right hok] at hpre
    refine wpGen_ct_call_has (fun r m1 tr1 => r = (0#64, ()) ∧ m1 = m ∧
        tr1 = (tr ++ [.call "hmac_sha256"]) ++
          hmacSha256Leak work key klen msg mlen (work + 32#64))
      (by rw [show hmacHkdfCtEnv.call "hmac_sha256" [i64, i64, i64, i64, i64, i64] [i64] =
            hmacSha256CtSpec from rfl]
          dsimp only [hmacSha256CtSpec, ctSpecCond1, vals, Arg.val]
          rw [ite_eq_right hok]; exact ⟨rfl, rfl, by simp only [List.append_assoc]⟩) ?_
    rintro _ m1 _ ⟨rfl, rfl, rfl⟩; t_ct_unfold; dsimp only [CmpOp.evalBits]
    rw [show decide (0#64 = 0#64) = true from rfl]
    refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
    simpa [hmacSha256VerifyLeak, hok, List.append_assoc, BitVec.ofNat_eq_ofNat] using hpre
public theorem hkdfExtract_ct : ∀ xs m tr Q X, hkdfExtractCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct hmacHkdfCtEnv hkdfExtractBody xs m tr Q X := by
  rintro ⟨prk, salt, slen, ikm, ilen, work, ⟨⟩⟩ m tr Q X hpre
  dsimp only [Func.wpGen, hkdfExtractBody]
  refine wpGen_ct_call_has (fun r m1 tr1 => Q r m1 tr1) ?_
    (fun ⟨r, ⟨⟩⟩ m1 tr1 h => by t_ct_unfold; exact h)
  rw [show hmacHkdfCtEnv.call "hmac_sha256" [i64, i64, i64, i64, i64, i64] [i64] =
        hmacSha256CtSpec from rfl]
  dsimp only [hmacSha256CtSpec, hkdfExtractCtSpec, ctSpecCond1, hkdfExtractLeak,
    vals, Arg.val] at hpre ⊢
  by_cases hok : slen.toNat < maxMsgBytes ∧ ilen.toNat < maxMsgBytes
  · rw [ite_eq_left hok] at hpre ⊢; rcases hpre with ⟨R, hm, hQ⟩
    exact ⟨R, hm, fun m' hm' => by simpa only [List.append_assoc] using hQ m' hm'⟩
  · rw [ite_eq_right hok] at hpre ⊢; simpa only [List.append_assoc] using hpre
public theorem hkdfExpandCore_ct {out_ws okm_len prk prk_len info info_len : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} {trGuard : LeakTrace} {Q : PostG LeakTrace [i64]}
    {X : XPostG LeakTrace}
    (hLMax : okm_len.toNat ≤ hkdfMaxOkmBytes)
    (hm : (region out_ws (okm_len.toNat + hkdfExpandWorkBytes) ⋆
      region prk prk_len.toNat ⋆ region info info_len.toNat ⋆ R) m)
    (hQ : ∀ m', (region out_ws (okm_len.toNat + hkdfExpandWorkBytes) ⋆
      region prk prk_len.toNat ⋆ region info info_len.toNat ⋆ R) m' →
      Q (1#64, ()) m' (trGuard ++
        if okm_len = 0#64 then
          [.branch true, .call "hmac_memzero"] ++ hmacMemzeroLeak (out_ws + okm_len) 680#64
        else
          let ws := out_ws + okm_len; let nblk := ((okm_len + 31#64) >>> (5 : Nat)).toNat
          [.branch false, .call "sha256_init_k"] ++ sha256InitKLeak ws ++
          [.call "hmac_norm_key"] ++ hmacNormKeyLeak (ws + 416) prk prk_len ws (ws + 256) ++
          [.call "hmac_xor_pad64"] ++ hmacXorPad64Leak (ws + 480) (ws + 416) ++
          [.call "hmac_xor_pad64"] ++ hmacXorPad64Leak (ws + 544) (ws + 416) ++
          doWhileLeak 0 nblk (hkdfExpandIterLeak out_ws okm_len info info_len) ++
          [.call "hmac_memzero"] ++ hmacMemzeroLeak ws 680#64)) :
    wpGen ObsSem.ct hmacHkdfCtEnv Q X
      (hkdfExpandCoreExpr out_ws okm_len prk prk_len info info_len) m trGuard := by
  dsimp only [hkdfExpandCoreExpr]
  t_ct_unfold; dsimp only [CmpOp.evalBits]
  have hokmBv : BitVec.ofNat 64 okm_len.toNat = okm_len := BitVec.eq_of_toNat_eq (by simp)
  have hspOut : region out_ws (okm_len.toNat + hkdfExpandWorkBytes) =
      (region out_ws okm_len.toNat ⋆ region (out_ws + okm_len) hkdfExpandWorkBytes) := by
    have hs := region_split (a := out_ws) (n1 := okm_len.toNat) (n2 := hkdfExpandWorkBytes)
      (by dsimp [hkdfExpandWorkBytes, hkdfMaxOkmBytes] at *; omega)
    rwa [hokmBv] at hs
  have hm0 := hm; rw [hspOut] at hm0
  change (decide (okm_len = 0#64) = true → _) ∧ (decide (okm_len = 0#64) = false → _)
  by_cases hz : okm_len = 0#64
  · rw [decide_eq_true hz]; refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
    refine ctCallMemzero (blen := hkdfExpandWorkBytes)
      (R := region out_ws okm_len.toNat ⋆ region prk prk_len.toNat ⋆
        region info info_len.toNat ⋆ R)
      (by decide) (by decide) (by dsimp only [Arg.val]; fperm hm0) fun m1 hm1 => ?_
    t_ct_unfold; dsimp only [Arg.val] at hm1; have hm1M : ((region out_ws okm_len.toNat ⋆
        region (out_ws + okm_len) hkdfExpandWorkBytes) ⋆
        region prk prk_len.toNat ⋆ region info info_len.toNat ⋆ R) m1 := by fperm hm1
    rw [← hspOut] at hm1M
    simpa [hz, List.append_assoc, BitVec.ofNat_eq_ofNat] using hQ m1 hm1M
  · rw [decide_eq_false hz]; refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    let ws := out_ws + okm_len; let L := okm_len.toNat
    have hLpos : 0 < L := by
      have : L ≠ 0 := fun h0 => hz (BitVec.eq_of_toNat_eq (by simpa [L] using h0)); omega
    have hLle : L ≤ 8160 := hLMax; let nblk := (L + 31) / 32
    have hnblkPos : 0 < nblk := by dsimp [nblk]; omega
    have hnblkBv : ((okm_len + 31#64) >>> ((5#64).toNat % 64)) = BitVec.ofNat 64 nblk := by
      rw [← hokmBv]
      change ((BitVec.ofNat 64 L + 31) >>> (5 : Nat)) = BitVec.ofNat 64 nblk
      rw [add_u64_nat L (c := 31) 31 (by omega) rfl, bv64_lshr5_nat (L + 31) (by omega)]
    have hnblkNat : ((okm_len + 31#64) >>> (5 : Nat)).toNat = nblk := by
      change ((okm_len + 31#64) >>> ((5#64).toNat % 64)).toNat = nblk
      rw [hnblkBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [nblk]; omega)]
    have hspWs := split_work680 ws; simp only [BitVec.ofNat_eq_ofNat] at hspWs
    let pad7 := region (ws + 673#64) 7; have hpad7 : region (ws + 673#64) 7 = pad7 := rfl
    rw [hpad7] at hspWs; have hm1 : (region out_ws L ⋆ (region ws hkdfExpandWorkBytes ⋆
        (region prk prk_len.toNat ⋆ (region info info_len.toNat ⋆ R)))) m := by
      dsimp only [ws, L]; fperm hm0
    rw [hspWs] at hm1
    let ctx := ws + 256#64; let kblk := ws + 416#64; let ipad := ws + 480#64
    let opad := ws + 544#64; let idig := ws + 608#64; let tbuf := ws + 640#64
    let cbuf := ws + 672#64
    refine ctCall0 (P := region ws 256)
      (R := region ctx 160 ⋆ region kblk 64 ⋆ region ipad 64 ⋆ region opad 64 ⋆
        region idig 32 ⋆ region tbuf 32 ⋆ region cbuf 1 ⋆ pad7 ⋆
        region out_ws L ⋆ region prk prk_len.toNat ⋆ region info info_len.toNat ⋆ R)
      (fun _ _ h => h)
      (by dsimp only [ctx, kblk, ipad, opad, idig, tbuf, cbuf]; fperm hm1)
      fun m2 hm2 => ?_
    refine ctCall0 (P := region kblk 64 ⋆ region prk prk_len.toNat ⋆
        region ws 256 ⋆ region ctx 160)
      (R := region ipad 64 ⋆ region opad 64 ⋆ region idig 32 ⋆ region tbuf 32 ⋆
        region cbuf 1 ⋆ pad7 ⋆ region out_ws L ⋆
        region info info_len.toNat ⋆ R)
      (fun _ _ h => h) (by fperm hm2) fun m3 hm3 => ?_
    refine ctCall0 (P := region ipad 64 ⋆ region kblk 64)
      (R := region ws 256 ⋆ region ctx 160 ⋆ region opad 64 ⋆ region idig 32 ⋆
        region tbuf 32 ⋆ region cbuf 1 ⋆ pad7 ⋆ region out_ws L ⋆
        region prk prk_len.toNat ⋆ region info info_len.toNat ⋆ R)
      (fun _ _ h => h) (by fperm hm3) fun m4 hm4 => ?_
    refine ctCall0 (P := region opad 64 ⋆ region kblk 64)
      (R := region ws 256 ⋆ region ctx 160 ⋆ region ipad 64 ⋆ region idig 32 ⋆
        region tbuf 32 ⋆ region cbuf 1 ⋆ pad7 ⋆ region out_ws L ⋆
        region prk prk_len.toNat ⋆ region info info_len.toNat ⋆ R)
      (fun _ _ h => h) (by fperm hm4) fun m5 hm5 => ?_
    t_ct_unfold; let InvM : Mem 64 → Prop :=
      region ws 256 ⋆ region ctx 160 ⋆ region kblk 64 ⋆ region ipad 64 ⋆ region opad 64 ⋆
        region idig 32 ⋆ region tbuf 32 ⋆ region cbuf 1 ⋆ pad7 ⋆
        region out_ws L ⋆ region prk prk_len.toNat ⋆ region info info_len.toNat ⋆ R
    let body := hkdfExpandIterLeak out_ws okm_len info info_len
    let trPfx := ((trGuard ++ [.branch false]) ++ [.call "sha256_init_k"]) ++
      sha256InitKLeak ws ++ [.call "hmac_norm_key"] ++
      hmacNormKeyLeak kblk prk prk_len ws ctx ++ [.call "hmac_xor_pad64"] ++
      hmacXorPad64Leak ipad kblk ++ [.call "hmac_xor_pad64"] ++ hmacXorPad64Leak opad kblk
    refine wpGen_ct_loop_break_group (lpTs := [i64, i64])
      (fun () mEnd trEnd => InvM mEnd ∧ trEnd = trPfx ++ doWhileLeak 0 nblk body)
      (fun n (idxv, plenv, ()) mL trL => 1 ≤ n ∧ n ≤ nblk ∧
        idxv = BitVec.ofNat 64 (nblk - n) ∧
        plenv = (if nblk - n = 0 then 0#64 else 32#64) ∧ InvM mL ∧
        trL = trPfx ++ iterLeak 0 (nblk - n) fun j =>
          body j ++ [.branch (decide (j + 1 < nblk))])
      (fun _ () mEnd trEnd ⟨hmE, htrE⟩ => by
        dsimp only [Blocks.get_here, InvM] at hmE ⊢
        have hmW : (region ws hkdfExpandWorkBytes ⋆ (region out_ws L ⋆
            region prk prk_len.toNat ⋆ region info info_len.toNat ⋆ R)) mEnd := by
          rw [hspWs]; dsimp only [ctx, kblk, ipad, opad, idig, tbuf, cbuf] at hmE
          fperm hmE
        refine ctCallMemzero (blen := hkdfExpandWorkBytes)
          (R := region out_ws L ⋆ region prk prk_len.toNat ⋆
            region info info_len.toNat ⋆ R)
          (by decide) (by decide) hmW fun mFin hmFin => ?_
        t_ct_unfold; dsimp only [Arg.val] at hmFin; rw [htrE]
        have hmFinM : ((region out_ws L ⋆ region ws hkdfExpandWorkBytes) ⋆
            region prk prk_len.toNat ⋆ region info info_len.toNat ⋆ R) mFin := by fperm hmFin
        dsimp only [ws, L] at hmFinM; rw [← hspOut] at hmFinM
        simpa [hz, hnblkNat, trPfx, ws, ctx, kblk, ipad, opad, body, List.append_assoc,
          BitVec.ofNat_eq_ofNat] using hQ mFin hmFinM)
      ?_ (fun _ Lp _ hLp => by
        t_ct_unfold; exact hLp nblk (0#64, 0#64, ()) m5 _ ⟨hnblkPos, Nat.le_refl _,
          by simp [Nat.sub_self], by simp [Nat.sub_self],
          by dsimp only [InvM]; fperm hm5,
          by rw [Nat.sub_self]
             dsimp only [trPfx, ws, ctx, kblk, ipad, opad, iterLeak]
             simp only [List.append_nil, List.append_assoc]⟩)
    rintro B Lp n ⟨idxv, plenv, ⟨⟩⟩ mL trL hB hLp ⟨hn1, hnLe, rfl, rfl, hmL, htrL⟩
    t_ct_unfold; dsimp only [InvM] at hmL; let i := nblk - n
    have hiLt : i < nblk := by omega
    let cv8 := BitVec.setWidth 8 (BitVec.ofNat 64 (nblk - n) + 1#64)
    obtain ⟨hokC, hmC0⟩ := store_region_u8 cv8 (a := cbuf) (len := 1) (off := 0)
      (by decide) (by decide)
      (by fperm hmL : (region cbuf 1 ⋆ (region ws 256 ⋆ region ctx 160 ⋆ region kblk 64 ⋆
        region ipad 64 ⋆ region opad 64 ⋆ region idig 32 ⋆ region tbuf 32 ⋆
        pad7 ⋆ region out_ws L ⋆ region prk prk_len.toNat ⋆
        region info info_len.toNat ⋆ R)) mL)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hokC hmC0
    refine ⟨hokC, ?_⟩
    have hspCtx : region ctx 160 = (region ctx 32 ⋆ region (ctx + 32#64) 128) :=
      region_split (a := ctx) (n1 := 32) (n2 := 128) (by decide)
    have hmC := hmC0; rw [hspCtx] at hmC
    let Rfix := region kblk 64 ⋆ region opad 64 ⋆ pad7 ⋆
      region out_ws L ⋆ region prk prk_len.toNat ⋆ R
    refine ctCall0 (P := region ctx 32)
      (R := region (ctx + 32#64) 128 ⋆ region ws 256 ⋆ region ipad 64 ⋆ region idig 32 ⋆
        region tbuf 32 ⋆ region cbuf 1 ⋆ region info info_len.toNat ⋆ Rfix)
      (fun _ _ h => h)
      (by dsimp only [Rfix]; fperm hmC) fun mA hmA => ?_
    have hmA' : (region ctx 160 ⋆ region ipad 64 ⋆ region ws 256 ⋆
        (region idig 32 ⋆ region tbuf 32 ⋆ region cbuf 1 ⋆
          region info info_len.toNat ⋆ Rfix)) mA := by rw [hspCtx]; fperm hmA
    refine ctCallUpdate (dlen := 64)
      (R := region idig 32 ⋆ region tbuf 32 ⋆ region cbuf 1 ⋆
        region info info_len.toNat ⋆ Rfix)
      (by decide) (by decide) (by dsimp only [Arg.val]; exact hmA') fun mB hmB => ?_
    dsimp only [Arg.val] at hmB ⊢; rw [show (0#64 + 64#64 : BitVec 64) = 64#64 from rfl]
    let plen : BitVec 64 := if i = 0 then 0#64 else 32#64
    have hplenLe : plen.toNat ≤ 32 := by dsimp [plen]; split <;> decide
    refine ctCallUpdate (dlen := 32)
      (R := region ipad 64 ⋆ region idig 32 ⋆ region cbuf 1 ⋆
        region info info_len.toNat ⋆ Rfix)
      (by dsimp only [Arg.val]; exact hplenLe) (by decide)
      (by dsimp only [Arg.val, ws, ctx, ipad, idig, tbuf, cbuf, Rfix] at hmB ⊢
          fperm hmB) fun mC hmC => ?_
    dsimp only [Arg.val] at hmC ⊢
    refine ctCallUpdate (dlen := info_len.toNat)
      (R := region ipad 64 ⋆ region idig 32 ⋆ region tbuf 32 ⋆ region cbuf 1 ⋆ Rfix)
      (by dsimp only [Arg.val]; exact Nat.le_refl _) (Nat.le_of_lt info_len.isLt)
      (by dsimp only [Arg.val, ws, ctx, ipad, idig, tbuf, cbuf, Rfix] at hmC ⊢
          fperm hmC) fun mD hmD => ?_
    dsimp only [Arg.val] at hmD ⊢
    refine ctCallUpdate (dlen := 1)
      (R := region ipad 64 ⋆ region idig 32 ⋆ region tbuf 32 ⋆
        region info info_len.toNat ⋆ Rfix)
      (by decide) (by decide)
      (by dsimp only [Arg.val, ws, ctx, ipad, idig, tbuf, cbuf, Rfix] at hmD ⊢
          fperm hmD) fun mE hmE => ?_
    dsimp only [Arg.val] at hmE ⊢
    refine ctCall0 (P := region idig 32 ⋆ region ctx 160 ⋆ region ws 256)
      (R := region ipad 64 ⋆ region tbuf 32 ⋆ region cbuf 1 ⋆
        region info info_len.toNat ⋆ Rfix)
      (fun _ _ h => h)
      (by dsimp only [ws, ctx, ipad, idig, tbuf, cbuf, Rfix] at hmE ⊢; fperm hmE)
      fun mF hmF => ?_
    dsimp only [Rfix] at hmF
    refine ctCall0 (P := region tbuf 32 ⋆ region opad 64 ⋆ region idig 32 ⋆
        region ws 256 ⋆ region ctx 160)
      (R := region kblk 64 ⋆ region ipad 64 ⋆ region cbuf 1 ⋆ pad7 ⋆
        region out_ws L ⋆ region prk prk_len.toNat ⋆ region info info_len.toNat ⋆ R)
      (fun _ _ h => h)
      (by dsimp only [ws, ctx, kblk, ipad, opad, idig, tbuf, cbuf] at hmF ⊢
          fperm hmF) fun mG hmG => ?_
    t_ct_unfold
    have hwrEq : (BitVec.ofNat 64 i) <<< ((5#64).toNat % 64) = BitVec.ofNat 64 (32 * i) :=
      by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
           Nat.shiftLeft_eq, Nat.mul_comm]
    have h32iLt : 32 * i < L := by dsimp [nblk] at hiLt; omega
    let written := (BitVec.ofNat 64 i) <<< (5 : Nat); let rem_out := okm_len - written
    have hremNat : rem_out.toNat = L - 32 * i := by
      dsimp [rem_out, written]; rw [← hokmBv]; change (BitVec.ofNat 64 L -
        (BitVec.ofNat 64 i <<< ((5#64).toNat % 64))).toNat = _
      rw [hwrEq, bv64_sub_nat L (32 * i) (by omega) (by omega),
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    let take_l := if rem_out.ult 32#64 then rem_out else 32#64
    have htakeLe : take_l.toNat ≤ L - 32 * i ∧ take_l.toNat ≤ 32 := by
      dsimp only [take_l]
      by_cases hp : rem_out.ult 32#64 = true
      · have hlt32 : L - 32 * i < 32 := by
          rw [← hremNat]; simpa [BitVec.ult] using hp
        rw [ite_eq_left hp, hremNat]; omega
      · have hge32 : ¬ L - 32 * i < 32 := by
          rw [← hremNat]; simpa [BitVec.ult] using hp
        rw [ite_eq_right hp, show (32#64).toNat = 32 from rfl]; omega
    have hspOkm : region out_ws L = (region out_ws (32 * i) ⋆
        region (out_ws + written) (L - 32 * i)) := by
      have hs : region out_ws (32 * i + (L - 32 * i)) = region out_ws (32 * i) ⋆
            region (out_ws + BitVec.ofNat 64 (32 * i)) (L - 32 * i) :=
        region_split (by omega)
      rw [show 32 * i + (L - 32 * i) = L by omega, ← hwrEq] at hs; exact hs
    have hmGS := hmG; rw [hspOkm] at hmGS; rw [show nblk - n = i from rfl]
    refine ctCallCopy (dlen := L - 32 * i) (slen := 32)
      (R := region ws 256 ⋆ region ctx 160 ⋆ region kblk 64 ⋆ region ipad 64 ⋆
        region opad 64 ⋆ region idig 32 ⋆ region cbuf 1 ⋆ pad7 ⋆
        region out_ws (32 * i) ⋆ region prk prk_len.toNat ⋆ region info info_len.toNat ⋆ R)
      (by dsimp [Arg.val, take_l, rem_out, written] at htakeLe ⊢; exact htakeLe.1)
      (by dsimp [Arg.val, take_l, rem_out, written] at htakeLe ⊢; exact htakeLe.2)
      (by omega) (by decide)
      (by dsimp only [Arg.val, written, ws, ctx, kblk, ipad, opad, idig, tbuf, cbuf]
            at hmGS ⊢; fperm hmGS)
      fun mH hmH => ?_
    t_ct_unfold; dsimp only [Arg.val] at hmH; have hmHM : InvM mH := by
      dsimp only [InvM, ws, ctx, kblk, ipad, opad, idig, tbuf, cbuf] at hmH hspOkm ⊢
      rw [hspOkm]; dsimp only [written]; fperm hmH
    rw [hnblkBv, bv64_add1_ult (i := i) (by dsimp [nblk] at hiLt; omega)
          (BitVec.ofNat 64 nblk),
        bv64_ofNat_add1 i (by dsimp [nblk] at hiLt; omega),
        show (BitVec.ofNat 64 nblk).toNat = nblk by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [nblk]; omega)]]
    refine ⟨fun hlt => ?_, fun hge => ?_⟩
    · rw [hlt]; have hi1 : i + 1 < nblk := of_decide_eq_true hlt
      have hsub : nblk - (nblk - (i + 1)) = i + 1 := by omega
      refine hLp (nblk - (i + 1)) _ _ _ (by omega) ⟨by omega, by omega, by rw [hsub],
          by rw [hsub, ite_eq_right (by omega : i + 1 ≠ 0)], hmHM, ?_⟩
      rw [hsub, htrL]; have hstep := doWhileLeak_step trPfx 0 i nblk body hi1
      dsimp only [body, hkdfExpandIterLeak, ws, ctx, ipad, opad, idig, tbuf, cbuf, plen,
        written, rem_out, take_l] at hstep ⊢
      simp only [Nat.zero_add, List.append_assoc, BitVec.ofNat_eq_ofNat] at hstep ⊢
      exact hstep
    · rw [hge]; have heq : i + 1 = nblk := by have := of_decide_eq_false hge; omega
      refine hB () _ _ ⟨hmHM, ?_⟩
      rw [htrL]; have hlast := doWhileLeak_last trPfx 0 i nblk body heq
      dsimp only [body, hkdfExpandIterLeak, ws, ctx, ipad, opad, idig, tbuf, cbuf, plen,
        written, rem_out, take_l] at hlast ⊢
      simp only [Nat.zero_add, List.append_assoc, BitVec.ofNat_eq_ofNat] at hlast ⊢
      exact hlast

public theorem hkdfExpand_ct : ∀ xs m tr Q X, hkdfExpandCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct hmacHkdfCtEnv hkdfExpandBody xs m tr Q X := by
  rintro ⟨(out_ws : BitVec 64), (okm_len : BitVec 64), (prk : BitVec 64), (prk_len : BitVec 64),
    (info : BitVec 64), (info_len : BitVec 64), ⟨⟩⟩ m tr Q X hpre
  dsimp only [Func.wpGen]; rw [hkdfExpandBody_eq_core]
  generalize hcore : hkdfExpandCoreExpr (V := Val) (L := ContG LeakTrace)
    out_ws okm_len prk prk_len info info_len = core
  dsimp only [hkdfExpandCtSpec, ctSpecCond1] at hpre
  t_ct_unfold; dsimp only [CmpOp.evalBits]
  change ((8160#64).ult okm_len = true → _) ∧ ((8160#64).ult okm_len = false → _)
  by_cases h1 : (8160#64).ult okm_len = true
  · rw [h1]; have hnv : ¬ hkdfExpandValid okm_len prk_len info_len := fun hv => by
      have : 8160 < okm_len.toNat := by simpa [BitVec.ult] using h1
      dsimp [hkdfExpandValid, hkdfMaxOkmBytes] at hv; omega
    rw [ite_eq_right hnv] at hpre
    exact ⟨fun _ => by simpa [hkdfExpandLeak, h1] using hpre, fun h => Bool.noConfusion h⟩
  · have h1F : (8160#64).ult okm_len = false := Bool.eq_false_iff.mpr h1
    have hLMax : okm_len.toNat ≤ hkdfMaxOkmBytes := by
      have : ¬ 8160 < okm_len.toNat := by simpa [BitVec.ult] using h1
      dsimp [hkdfMaxOkmBytes]; omega
    rw [h1F]; refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    change (prk_len.ult 32#64 = true → _) ∧ (prk_len.ult 32#64 = false → _)
    by_cases h2 : prk_len.ult 32#64 = true
    · rw [h2]; have hnv : ¬ hkdfExpandValid okm_len prk_len info_len := fun hv => by
        have : prk_len.toNat < 32 := by simpa [BitVec.ult] using h2
        dsimp [hkdfExpandValid] at hv; omega
      rw [ite_eq_right hnv] at hpre
      exact ⟨fun _ => by simpa [hkdfExpandLeak, h1F, h2, List.append_assoc] using hpre,
        fun h => Bool.noConfusion h⟩
    · have h2F : prk_len.ult 32#64 = false := Bool.eq_false_iff.mpr h2
      have hPMin : 32 ≤ prk_len.toNat := by
        have : ¬ prk_len.toNat < 32 := by simpa [BitVec.ult] using h2
        omega
      rw [h2F]; refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
      have hup := bv64_ule_maxMsg prk_len
      refine ⟨fun h3 => ?_, fun h3F => ?_⟩
      · have hnp := hup.1.mp h3
        rw [ite_eq_right (fun hv => hnp hv.2.2.1)] at hpre
        simpa [hkdfExpandLeak, h1F, h2F, h3, List.append_assoc] using hpre
      · have hpok := hup.2.mp h3F; rw [h3F]; have hui := bv64_ule_maxMsg info_len
        refine ⟨fun h4 => ?_, fun h4F => ?_⟩
        · have hni := hui.1.mp h4
          rw [ite_eq_right (fun hv => hni hv.2.2.2)] at hpre
          simpa [hkdfExpandLeak, h1F, h2F, h3F, h4, List.append_assoc] using hpre
        · have hiok := hui.2.mp h4F; rw [h4F]
          have hvOk : hkdfExpandValid okm_len prk_len info_len := ⟨hLMax, hPMin, hpok, hiok⟩
          rw [ite_eq_left hvOk] at hpre; rcases hpre with ⟨R, hm, hQ⟩
          subst hcore
          refine hkdfExpandCore_ct hLMax hm fun m' hm' => ?_
          by_cases hz : okm_len = 0#64 <;>
            simpa [hkdfExpandLeak, h1F, h2F, h3F, h4F, hz, List.append_assoc,
              BitVec.ofNat_eq_ofNat] using hQ m' hm'
public theorem hmacHkdfFiExec_ct : ∀ xs m tr Q X, hmacHkdfFiExecCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct hmacHkdfCtEnv hmacHkdfFiExecBody xs m tr Q X := by
  rintro ⟨(p1 : BitVec 64), (len1 : BitVec 64), (p2 : BitVec 64), (len2 : BitVec 64),
    (po : BitVec 64), (n : BitVec 64), ⟨⟩⟩ m tr Q X ⟨mode, param, R, h16, hval, hm, hQ⟩
  let hdr : FiHdr := ⟨UInt64.ofBitVec mode, UInt64.ofBitVec param⟩
  have hHdr : hdr.encode.length = 16 := FiHdr.encode_length hdr
  have hcapFit : n.toNat ≤ 2 ^ 64 := Nat.le_of_lt n.isLt
  have hld0 : loadVal m i64 p1 = some mode := by
    simpa [hdr] using loadVal_fiHdr_p0 (base := p1) (h := hdr) (xs := [])
      (R := region (p1 + 16) (len1.toNat - 16) ⋆ region p2 len2.toNat ⋆ region po n.toNat ⋆ R)
      (by simp [hHdr]) (by rw [List.append_nil]; fperm hm)
  have hld1 : loadVal m i64 (p1 + 8#64) = some param := by
    simpa [hdr, BitVec.ofNat_eq_ofNat] using loadVal_fiHdr_p1 (base := p1) (h := hdr) (xs := [])
      (R := region (p1 + 16) (len1.toNat - 16) ⋆ region p2 len2.toNat ⋆ region po n.toNat ⋆ R)
      (by simp [hHdr]) (by rw [List.append_nil]; fperm hm)
  have hsub1 : (len1 - 16#64).toNat = len1.toNat - 16 := by
    have := len1.isLt; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  dsimp only [Func.wpGen, hmacHkdfFiExecBody]; t_ct_unfold; dsimp only [CmpOp.evalBits]
  rw [show len1.ult 16#64 = false by simp [BitVec.ult]; omega]
  refine ⟨fun h => Bool.noConfusion h, fun _ => ⟨mode, hld0, param, hld1, ?_⟩⟩
  rcases hval with ⟨hin1Ok, hin2Ok, hcases⟩
  have hm0 : (bytes p1 hdr.encode ⋆ region (p1 + 16#64) (len1.toNat - 16) ⋆
      region p2 len2.toNat ⋆ region po n.toNat ⋆ R) m := hm
  have digest2 {f : Sym} {l : LeakTrace} {trB : LeakTrace}
      (hnCap : fiDigestMinOutBytes ≤ n.toNat)
      (hspec : hmacHkdfCtEnv.call f [i64, i64, i64, i64, i64, i64] [i64]
        (po, p1 + 16#64, len1 - 16#64, p2, len2, po + 32#64, ()) m
        ((trB ++ [.branch false]) ++ [.call f]) =
        fun Q0 _ => ctSpecCond1 ((len1 - 16#64).toNat < maxMsgBytes ∧ len2.toNat < maxMsgBytes)
          (region po 32 ⋆ region (p1 + 16#64) (len1 - 16#64).toNat ⋆ region p2 len2.toNat ⋆
            region (po + 32#64) hmacWorkBytes) l Q0 m
          ((trB ++ [.branch false]) ++ [.call f]))
      (hQ1 : ∀ m1, (bytes p1 hdr.encode ⋆ region (p1 + 16#64) (len1.toNat - 16) ⋆
        region p2 len2.toNat ⋆ region po n.toNat ⋆ R) m1 →
        Q (1#64, ()) m1 (((trB ++ [.branch false]) ++ [.call f]) ++ l)) :
      (n.ult 608#64 = true → wpGen ObsSem.ct hmacHkdfCtEnv Q X (.ret (.imm 0, ())) m
        (trB ++ [.branch (n.ult 608#64)])) ∧
      (n.ult 608#64 = false → wpGen ObsSem.ct hmacHkdfCtEnv Q X
        (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) f
          (.var po, .var (p1 + 16#64), .var (len1 - 16#64), .var p2, .var len2,
           .var (po + 32#64), ()) fun (r, ()) => .ret (.var r, ())) m
        (trB ++ [.branch (n.ult 608#64)])) := by
    rw [show n.ult 608#64 = false by simp [BitVec.ult, fiDigestMinOutBytes] at hnCap ⊢; omega]
    refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    have hsp := fi_split_po po 32 hmacWorkBytes n.toNat
      (by dsimp [hmacWorkBytes, fiDigestMinOutBytes] at hnCap ⊢; omega) hcapFit
    have hmS := hm0; rw [hsp] at hmS; let Rf := region (po + BitVec.ofNat 64 (32 + hmacWorkBytes))
      (n.toNat - 32 - hmacWorkBytes) ⋆ bytes p1 hdr.encode ⋆ R
    refine ctCallCond1 (cond := (len1 - 16#64).toNat < maxMsgBytes ∧ len2.toNat < maxMsgBytes)
      (P := region po 32 ⋆ region (p1 + 16#64) (len1 - 16#64).toNat ⋆ region p2 len2.toNat ⋆
        region (po + 32#64) hmacWorkBytes) (R := Rf) (l := l) ⟨hsub1.symm ▸ hin1Ok, hin2Ok⟩ hspec
      (by dsimp only [Rf, hdr] at hmS ⊢; rw [hsub1]; fperm hmS) fun m1 hm1 => ?_
    t_ct_unfold; dsimp only [Rf] at hm1; rw [hsub1] at hm1
    have hm1M : (bytes p1 hdr.encode ⋆ region (p1 + 16#64) (len1.toNat - 16) ⋆
        region p2 len2.toNat ⋆ (region po 32 ⋆ region (po + 32#64) hmacWorkBytes ⋆
          region (po + BitVec.ofNat 64 (32 + hmacWorkBytes)) (n.toNat - 32 - hmacWorkBytes)) ⋆
        R) m1 := by fperm hm1
    rw [← hsp] at hm1M; exact hQ1 m1 hm1M
  rcases hcases with ⟨rfl, hnCap⟩ | ⟨rfl, hnCap⟩ | ⟨rfl, hnCap⟩ | ⟨rfl, hpMax, hpMin, hnCap⟩
  · rw [decide_eq_true rfl]; refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
    rw [show n.ult 608#64 = false by simp [BitVec.ult, fiDigestMinOutBytes] at hnCap ⊢; omega]
    refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    have hsp := fi_split_po po 32 sha256WorkBytes n.toNat
      (by dsimp [sha256WorkBytes, fiDigestMinOutBytes] at hnCap ⊢; omega) hcapFit
    have hmS := hm0; rw [hsp] at hmS
    let Rf := region (po + BitVec.ofNat 64 (32 + sha256WorkBytes))
      (n.toNat - 32 - sha256WorkBytes) ⋆ bytes p1 hdr.encode ⋆ region p2 len2.toNat ⋆ R
    refine ctCallCond1 (P := region po 32 ⋆ region (p1 + 16#64) (len1 - 16#64).toNat ⋆
        region (po + 32#64) sha256WorkBytes) (R := Rf)
      (l := sha256HashLeak po (p1 + 16#64) (len1 - 16#64) (po + 32#64)) (hsub1.symm ▸ hin1Ok) rfl
      (by dsimp only [Rf, hdr] at hmS ⊢; rw [hsub1]; fperm hmS) fun m1 hm1 => ?_
    t_ct_unfold; dsimp only [Rf] at hm1; rw [hsub1] at hm1
    have hm1M : (bytes p1 hdr.encode ⋆ region (p1 + 16#64) (len1.toNat - 16) ⋆
        region p2 len2.toNat ⋆ (region po 32 ⋆ region (po + 32#64) sha256WorkBytes ⋆
          region (po + BitVec.ofNat 64 (32 + sha256WorkBytes)) (n.toNat - 32 - sha256WorkBytes)) ⋆
        R) m1 := by fperm hm1
    rw [← hsp] at hm1M
    simpa [hmacHkdfFiExecLeak, List.append_assoc, BitVec.ofNat_eq_ofNat] using hQ m1 hm1M
  · rw [decide_eq_false (by decide)]; refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    rw [decide_eq_true rfl]; refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
    exact digest2 hnCap rfl fun m1 hm1 => by
      simpa [hmacHkdfFiExecLeak, List.append_assoc, BitVec.ofNat_eq_ofNat] using hQ m1 hm1
  · rw [decide_eq_false (by decide)]; refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    rw [decide_eq_false (by decide)]; refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    rw [decide_eq_true rfl]; refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
    exact digest2 hnCap rfl fun m1 hm1 => by
      simpa [hmacHkdfFiExecLeak, List.append_assoc, BitVec.ofNat_eq_ofNat] using hQ m1 hm1
  · rw [decide_eq_false (by decide)]; refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    rw [decide_eq_false (by decide)]; refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    rw [decide_eq_false (by decide)]; refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    rw [decide_eq_true rfl]; refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
    have hpMax' : param.toNat ≤ 8160 := hpMax; have hnCap' : param.toNat + 680 ≤ n.toNat := hnCap
    rw [show (8160#64).ult param = false by simp [BitVec.ult]; omega]
    refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    have hneedNat : (param + 680#64).toNat = param.toNat + 680 := by
      rw [BitVec.toNat_add, show (680#64).toNat = 680 from rfl, Nat.mod_eq_of_lt (by omega)]
    rw [show n.ult (param + 680#64) = false by simp [BitVec.ult, hneedNat]; omega]
    refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    have hspExp : region po n.toNat = (region po (param.toNat + hkdfExpandWorkBytes) ⋆
          region (po + BitVec.ofNat 64 (param.toNat + hkdfExpandWorkBytes))
            (n.toNat - param.toNat - hkdfExpandWorkBytes)) := by
      have hs := region_split (a := po) (n1 := param.toNat + hkdfExpandWorkBytes)
        (n2 := n.toNat - param.toNat - hkdfExpandWorkBytes)
        (by dsimp [hkdfExpandWorkBytes]; omega)
      rwa [show param.toNat + hkdfExpandWorkBytes +
        (n.toNat - param.toNat - hkdfExpandWorkBytes) = n.toNat by
        dsimp [hkdfExpandWorkBytes]; omega] at hs
    have hmS := hm0; rw [hspExp] at hmS
    let Rf := region (po + BitVec.ofNat 64 (param.toNat + hkdfExpandWorkBytes))
      (n.toNat - param.toNat - hkdfExpandWorkBytes) ⋆ bytes p1 hdr.encode ⋆ R
    have hvExp : hkdfExpandValid param (len1 - 16#64) len2 :=
      ⟨hpMax, hsub1.symm ▸ hpMin, hsub1.symm ▸ hin1Ok, hin2Ok⟩
    refine ctCallCond1 (P := region po (param.toNat + hkdfExpandWorkBytes) ⋆
        region (p1 + 16#64) (len1 - 16#64).toNat ⋆ region p2 len2.toNat) (R := Rf)
      (l := hkdfExpandLeak po param (p1 + 16#64) (len1 - 16#64) p2 len2) hvExp rfl
      (by dsimp only [Rf, hdr] at hmS ⊢; rw [hsub1]; fperm hmS) fun m1 hm1 => ?_
    t_ct_unfold; dsimp only [Rf] at hm1; rw [hsub1] at hm1
    have hm1M : (bytes p1 hdr.encode ⋆ region (p1 + 16#64) (len1.toNat - 16) ⋆
        region p2 len2.toNat ⋆ (region po (param.toNat + hkdfExpandWorkBytes) ⋆
          region (po + BitVec.ofNat 64 (param.toNat + hkdfExpandWorkBytes))
            (n.toNat - param.toNat - hkdfExpandWorkBytes)) ⋆ R) m1 := by fperm hm1
    rw [← hspExp] at hm1M
    simpa [hmacHkdfFiExecLeak, List.append_assoc, BitVec.ofNat_eq_ofNat] using hQ m1 hm1M
public theorem hmacHkdfMod_ct_ok : ModuleOkG ObsSem.ct hmacHkdfCtEnv hmacHkdfMod :=
  moduleOkG_of_checkAcyclic hmacHkdfMod_acyclic hmacHkdfMod_fn_wf (fun _ h xs m tr Q X hc => by
      simp only [hmacHkdfMod, hmacHkdfFns, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact sha256InitK_ct hmacHkdfCtEnv xs m tr Q X hc
      · exact sha256InitIv_ct hmacHkdfCtEnv xs m tr Q X hc
      · exact sha256StoreBe_ct hmacHkdfCtEnv xs m tr Q X hc
      · exact ctEq32_ct hmacHkdfCtEnv xs m tr Q X hc
      · exact hmacMemzero_ct hmacHkdfCtEnv xs m tr Q X hc
      · exact hmacCopyBytes_ct hmacHkdfCtEnv xs m tr Q X hc
      · exact hmacXorPad64_ct hmacHkdfCtEnv xs m tr Q X hc
      · exact sha256CompressW_ct hmacHkdfCtEnv xs m tr Q X hc
      · exact sha256CompressBlocks_ct xs m tr Q X hc
      · exact sha256CtxUpdate_ct xs m tr Q X hc
      · exact sha256CtxFinal_ct xs m tr Q X hc
      · exact sha256HashK_ct xs m tr Q X hc
      · exact sha256Hash_ct xs m tr Q X hc
      · exact hmacNormKey_ct xs m tr Q X hc
      · exact hmacOuterHash_ct xs m tr Q X hc
      · exact hmacSha256_ct xs m tr Q X hc
      · exact hmacSha256Verify_ct xs m tr Q X hc
      · exact hkdfExtract_ct xs m tr Q X hc
      · exact hkdfExpand_ct xs m tr Q X hc
      · exact hmacHkdfFiExec_ct xs m tr Q X hc)
public theorem hmacSha256_isCT : Func.IsCT hmacHkdfCtEnv hmacSha256Body
      (fun (out, key, klen, msg, mlen, work) (_ : Mem 64 × (Mem 64 → Prop)) =>
        (out, key, klen, msg, mlen, work, ()))
      (fun _ (m, _) => m)
      (fun (out, key, klen, msg, mlen, work) (m, R) =>
        klen.toNat < maxMsgBytes ∧ mlen.toNat < maxMsgBytes ∧
        (region out 32 ⋆ region key klen.toNat ⋆ region msg mlen.toNat ⋆
          region work hmacWorkBytes ⋆ R) m)
      (fun (out, key, klen, msg, mlen, work) => hmacSha256Leak out key klen msg mlen work) :=
  fun (out, key, klen, msg, mlen, work) (m, R) tr₀ ⟨hk, hmL, hm⟩ =>
    hmacSha256_ct (out, key, klen, msg, mlen, work, ()) m tr₀ _ _
      (by dsimp [hmacSha256CtSpec, ctSpecCond1]; rw [ite_eq_left ⟨hk, hmL⟩]
          exact ⟨R, hm, fun _ _ => rfl⟩)
public theorem hmacSha256_noninterference {out key klen msg mlen work : BitVec 64}
    {m₁ m₂ : Mem 64} {R₁ R₂ : Mem 64 → Prop}
    (hk : klen.toNat < maxMsgBytes) (hmL : mlen.toNat < maxMsgBytes)
    (h₁ : (region out 32 ⋆ region key klen.toNat ⋆ region msg mlen.toNat ⋆
      region work hmacWorkBytes ⋆ R₁) m₁)
    (h₂ : (region out 32 ⋆ region key klen.toNat ⋆ region msg mlen.toNat ⋆
      region work hmacWorkBytes ⋆ R₂) m₂) :
    ∃ tr, hmacSha256Body.wpGen ObsSem.ct hmacHkdfCtEnv (out, key, klen, msg, mlen, work, ())
        m₁ [] (fun _ _ t => t = tr) (fun _ _ _ _ _ => False) ∧
      hmacSha256Body.wpGen ObsSem.ct hmacHkdfCtEnv (out, key, klen, msg, mlen, work, ())
        m₂ [] (fun _ _ t => t = tr) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference hmacSha256_isCT (pub := (out, key, klen, msg, mlen, work))
    (sec₁ := (m₁, R₁)) (sec₂ := (m₂, R₂)) ⟨hk, hmL, h₁⟩ ⟨hk, hmL, h₂⟩
public theorem hmacSha256Verify_isCT : Func.IsCT hmacHkdfCtEnv hmacSha256VerifyBody
      (fun (tag, key, klen, msg, mlen, work) (_ : Mem 64 × (Mem 64 → Prop)) =>
        (tag, key, klen, msg, mlen, work, ()))
      (fun _ (m, _) => m)
      (fun (tag, key, klen, msg, mlen, work) (m, R) =>
        klen.toNat < maxMsgBytes ∧ mlen.toNat < maxMsgBytes ∧
        (region tag 32 ⋆ region key klen.toNat ⋆ region msg mlen.toNat ⋆
          region work hmacVerifyWorkBytes ⋆ R) m)
      (fun (tag, key, klen, msg, mlen, work) => hmacSha256VerifyLeak tag key klen msg mlen work) :=
  fun (tag, key, klen, msg, mlen, work) (m, R) tr₀ ⟨hk, hmL, hm⟩ =>
    hmacSha256Verify_ct (tag, key, klen, msg, mlen, work, ()) m tr₀ _ _
      (by dsimp [hmacSha256VerifyCtSpec]; rw [ite_eq_left ⟨hk, hmL⟩]
          exact ⟨R, hm, fun _ _ _ => rfl⟩)
public theorem hmacSha256Verify_noninterference {tag key klen msg mlen work : BitVec 64}
    {m₁ m₂ : Mem 64} {R₁ R₂ : Mem 64 → Prop}
    (hk : klen.toNat < maxMsgBytes) (hmL : mlen.toNat < maxMsgBytes)
    (h₁ : (region tag 32 ⋆ region key klen.toNat ⋆ region msg mlen.toNat ⋆
      region work hmacVerifyWorkBytes ⋆ R₁) m₁)
    (h₂ : (region tag 32 ⋆ region key klen.toNat ⋆ region msg mlen.toNat ⋆
      region work hmacVerifyWorkBytes ⋆ R₂) m₂) :
    ∃ tr, hmacSha256VerifyBody.wpGen ObsSem.ct hmacHkdfCtEnv (tag, key, klen, msg, mlen, work, ())
        m₁ [] (fun _ _ t => t = tr) (fun _ _ _ _ _ => False) ∧
      hmacSha256VerifyBody.wpGen ObsSem.ct hmacHkdfCtEnv (tag, key, klen, msg, mlen, work, ())
        m₂ [] (fun _ _ t => t = tr) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference hmacSha256Verify_isCT (pub := (tag, key, klen, msg, mlen, work))
    (sec₁ := (m₁, R₁)) (sec₂ := (m₂, R₂)) ⟨hk, hmL, h₁⟩ ⟨hk, hmL, h₂⟩
public theorem hkdfExpand_isCT : Func.IsCT hmacHkdfCtEnv hkdfExpandBody
      (fun (out_ws, okm_len, prk, prk_len, info, info_len) (_ : Mem 64 × (Mem 64 → Prop)) =>
        (out_ws, okm_len, prk, prk_len, info, info_len, ()))
      (fun _ (m, _) => m)
      (fun (out_ws, okm_len, prk, prk_len, info, info_len) (m, R) =>
        hkdfExpandValid okm_len prk_len info_len ∧
        (region out_ws (okm_len.toNat + hkdfExpandWorkBytes) ⋆
          region prk prk_len.toNat ⋆ region info info_len.toNat ⋆ R) m)
      (fun (out_ws, okm_len, prk, prk_len, info, info_len) =>
        hkdfExpandLeak out_ws okm_len prk prk_len info info_len) :=
  fun (out_ws, okm_len, prk, prk_len, info, info_len) (m, R) tr₀ ⟨hv, hm⟩ =>
    hkdfExpand_ct (out_ws, okm_len, prk, prk_len, info, info_len, ()) m tr₀ _ _
      (by dsimp [hkdfExpandCtSpec, ctSpecCond1]; rw [ite_eq_left hv]
          exact ⟨R, hm, fun _ _ => rfl⟩)
public theorem hkdfExpand_noninterference {out_ws okm_len prk prk_len info info_len : BitVec 64}
    {m₁ m₂ : Mem 64} {R₁ R₂ : Mem 64 → Prop}
    (hv : hkdfExpandValid okm_len prk_len info_len)
    (h₁ : (region out_ws (okm_len.toNat + hkdfExpandWorkBytes) ⋆
      region prk prk_len.toNat ⋆ region info info_len.toNat ⋆ R₁) m₁)
    (h₂ : (region out_ws (okm_len.toNat + hkdfExpandWorkBytes) ⋆
      region prk prk_len.toNat ⋆ region info info_len.toNat ⋆ R₂) m₂) :
    ∃ tr, hkdfExpandBody.wpGen ObsSem.ct hmacHkdfCtEnv
        (out_ws, okm_len, prk, prk_len, info, info_len, ()) m₁ []
        (fun _ _ t => t = tr) (fun _ _ _ _ _ => False) ∧
      hkdfExpandBody.wpGen ObsSem.ct hmacHkdfCtEnv
        (out_ws, okm_len, prk, prk_len, info, info_len, ()) m₂ []
        (fun _ _ t => t = tr) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference hkdfExpand_isCT (pub := (out_ws, okm_len, prk, prk_len, info, info_len))
    (sec₁ := (m₁, R₁)) (sec₂ := (m₂, R₂)) ⟨hv, h₁⟩ ⟨hv, h₂⟩
public theorem hmacSha256_wp_and_ct {out key klen msg mlen work : BitVec 64}
    {kbs mbs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} {tr₀ : LeakTrace}
    (hklen : klen.toNat = kbs.length) (hmlen : mlen.toNat = mbs.length)
    (hkok : klen.toNat < maxMsgBytes) (hmok : mlen.toNat < maxMsgBytes)
    (hm : (region out 32 ⋆ Eq (kbs.At key) ⋆ Eq (mbs.At msg) ⋆ region work hmacWorkBytes ⋆ R) m) :
    hmacSha256Body.wpGen (ObsSem.plain.prod ObsSem.ct)
      ((WpEnvG.ofEnv hmacHkdfEnv).Prod hmacHkdfCtEnv)
      (out, key, klen, msg, mlen, work, ()) m ((), tr₀)
      (fun r m' w => (r = (1#64, ()) ∧ (Eq ((hmacSha256 kbs mbs).At out) ⋆ Eq (kbs.At key) ⋆
          Eq (mbs.At msg) ⋆ Eq ((List.replicate hmacWorkBytes 0).At work) ⋆ R) m') ∧
        w.2 = tr₀ ++ hmacSha256Leak out key klen msg mlen work)
      (fun _ _ _ _ _ => False) := by
  have hr1 := sep_bytes_to_region hklen.symm (by fperm hm :
    (Eq (kbs.At key) ⋆ (region out 32 ⋆ Eq (mbs.At msg) ⋆ region work hmacWorkBytes ⋆ R)) m)
  have hr2 := sep_bytes_to_region hmlen.symm (by fperm hr1 :
    (Eq (mbs.At msg) ⋆ (region out 32 ⋆ region key klen.toNat ⋆ region work hmacWorkBytes ⋆ R)) m)
  exact wp_and_ct_conj_false hmacSha256_wf
    (hmacSha256_wp hmacHkdfEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
      (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
      (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) _ m _ _
      (by dsimp only [hmacSha256Spec]; rw [ite_eq_left ⟨hkok, hmok⟩]
          exact ⟨kbs, mbs, R, hklen, hmlen, hm, fun _ h => ⟨rfl, h⟩⟩))
    (hmacSha256_isCT (out, key, klen, msg, mlen, work) (m, R) tr₀ ⟨hkok, hmok, by fperm hr2⟩)
public theorem hmacSha256Verify_wp_and_ct {tag key klen msg mlen work : BitVec 64}
    {tbs kbs mbs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} {tr₀ : LeakTrace}
    (htlen : tbs.length = 32) (hklen : klen.toNat = kbs.length) (hmlen : mlen.toNat = mbs.length)
    (hkok : klen.toNat < maxMsgBytes) (hmok : mlen.toNat < maxMsgBytes)
    (hm : (Eq (tbs.At tag) ⋆ Eq (kbs.At key) ⋆ Eq (mbs.At msg) ⋆
      region work hmacVerifyWorkBytes ⋆ R) m) :
    hmacSha256VerifyBody.wpGen (ObsSem.plain.prod ObsSem.ct)
      ((WpEnvG.ofEnv hmacHkdfEnv).Prod hmacHkdfCtEnv)
      (tag, key, klen, msg, mlen, work, ()) m ((), tr₀)
      (fun r m' w =>
        (r = ((if hmacSha256Verify tbs kbs mbs then 1#64 else 0#64), ()) ∧
          (Eq (tbs.At tag) ⋆ Eq (kbs.At key) ⋆ Eq (mbs.At msg) ⋆
            Eq ((List.replicate hmacVerifyWorkBytes 0).At work) ⋆ R) m') ∧
        w.2 = tr₀ ++ hmacSha256VerifyLeak tag key klen msg mlen work)
      (fun _ _ _ _ _ => False) := by
  have hr0 := sep_bytes_to_region htlen (by fperm hm :
    (Eq (tbs.At tag) ⋆ (Eq (kbs.At key) ⋆ Eq (mbs.At msg) ⋆
      region work hmacVerifyWorkBytes ⋆ R)) m)
  have hr1 := sep_bytes_to_region hklen.symm (by fperm hr0 :
    (Eq (kbs.At key) ⋆ (region tag 32 ⋆ Eq (mbs.At msg) ⋆ region work hmacVerifyWorkBytes ⋆ R)) m)
  have hr2 := sep_bytes_to_region hmlen.symm (by fperm hr1 :
    (Eq (mbs.At msg) ⋆ (region tag 32 ⋆ region key klen.toNat ⋆
      region work hmacVerifyWorkBytes ⋆ R)) m)
  exact wp_and_ct_conj_false hmacSha256Verify_wf
    (hmacSha256Verify_wp hmacHkdfEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
      (fun _ _ _ _ h => h) _ m _ _
      (by dsimp only [hmacSha256VerifySpec]; rw [ite_eq_left ⟨hkok, hmok⟩]
          exact ⟨tbs, kbs, mbs, R, htlen, hklen, hmlen, hm, fun _ h => ⟨rfl, h⟩⟩))
    (hmacSha256Verify_isCT (tag, key, klen, msg, mlen, work) (m, R) tr₀ ⟨hkok, hmok, by fperm hr2⟩)
public theorem hkdfExpand_wp_and_ct {out_ws okm_len prk prk_len info info_len : BitVec 64}
    {pbs ibs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} {tr₀ : LeakTrace}
    (hv : hkdfExpandValid okm_len prk_len info_len)
    (hplen : prk_len.toNat = pbs.length) (hilen : info_len.toNat = ibs.length)
    (hm : (region out_ws (okm_len.toNat + hkdfExpandWorkBytes) ⋆
      Eq (pbs.At prk) ⋆ Eq (ibs.At info) ⋆ R) m) :
    hkdfExpandBody.wpGen (ObsSem.plain.prod ObsSem.ct)
      ((WpEnvG.ofEnv hmacHkdfEnv).Prod hmacHkdfCtEnv)
      (out_ws, okm_len, prk, prk_len, info, info_len, ()) m ((), tr₀)
      (fun r m' w =>
        (r = (1#64, ()) ∧ (Eq ((hkdfExpand pbs ibs okm_len.toNat).At out_ws) ⋆
          Eq ((List.replicate hkdfExpandWorkBytes 0).At (out_ws + okm_len)) ⋆
          Eq (pbs.At prk) ⋆ Eq (ibs.At info) ⋆ R) m') ∧
        w.2 = tr₀ ++ hkdfExpandLeak out_ws okm_len prk prk_len info info_len)
      (fun _ _ _ _ _ => False) := by
  have hr1 := sep_bytes_to_region hplen.symm (by fperm hm :
    (Eq (pbs.At prk) ⋆ (region out_ws (okm_len.toNat + hkdfExpandWorkBytes) ⋆
      Eq (ibs.At info) ⋆ R)) m)
  have hr2 := sep_bytes_to_region hilen.symm (by fperm hr1 :
    (Eq (ibs.At info) ⋆ (region out_ws (okm_len.toNat + hkdfExpandWorkBytes) ⋆
      region prk prk_len.toNat ⋆ R)) m)
  exact wp_and_ct_conj_false hkdfExpand_wf
    (hkdfExpand_wp hmacHkdfEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
      (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
      (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) _ m _ _
      (by dsimp only [hkdfExpandSpec]; rw [ite_eq_left hv]
          exact ⟨pbs, ibs, R, hplen, hilen, hm, fun _ h => ⟨rfl, h⟩⟩))
    (hkdfExpand_isCT (out_ws, okm_len, prk, prk_len, info, info_len) (m, R) tr₀ ⟨hv, by fperm hr2⟩)
/-! ## 3. Base-0 Fuel-Free `FastInterp.Spec6At` & `Verified6` (`hmac_hkdf_fi_exec`) -/
@[expose] public def hmacHkdfFiPre (bs1 bs2 : List UInt8) (n : Nat) : Prop :=
  ∃ (mode param : BitVec 64) (in1 : List UInt8),
    bs1 = (⟨UInt64.ofBitVec mode, UInt64.ofBitVec param⟩ : FiHdr).encode ++ in1 ∧
    fiModeValid mode param in1.length bs2.length n
@[expose] public def hmacHkdfFiPost
    (bs1 bs2 : List UInt8) (_n : Nat) (rc : BitVec 64) (m' : Mem 64) : Prop :=
  rc = 1#64 ∧ ∃ R, (bytes (FastInterp.po bs1.length bs2.length)
    (fiModeOut (fiDecodeU64LE bs1 0).toBitVec (fiDecodeU64LE bs1 8).toBitVec
      (bs1.drop 16) bs2) ⋆ R) m'
public theorem hmacHkdfFi_spec6At :
    Spec6At hmacHkdfEnv hmacHkdfMod hmacHkdfFiExecFn hmacHkdfFiPre hmacHkdfFiPost := by
  refine ⟨⟨rfl, rfl⟩, fun bs1 bs2 n ⟨mode, param, in1, hbs1, hval⟩ hfit => ?_⟩
  subst hbs1; have hHdr := FiHdr.encode_length ⟨UInt64.ofBitVec mode, UInt64.ofBitVec param⟩
  have h1len_lt : 16 + in1.length < 2 ^ 64 := by
    simp only [List.length_append, hHdr] at hfit; omega
  have h2_lt : bs2.length < 2 ^ 64 := by simp only [List.length_append, hHdr] at hfit; omega
  have hn_lt : n < 2 ^ 64 := by simp only [List.length_append, hHdr] at hfit; omega
  have hlen1 : (BitVec.ofNat 64 ((⟨UInt64.ofBitVec mode, UInt64.ofBitVec param⟩ : FiHdr).encode ++
        in1).length).toNat = 16 + in1.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [List.length_append, hHdr]; exact h1len_lt)]
    simp [hHdr]
  have hlen2 : (BitVec.ofNat 64 bs2.length).toNat = bs2.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2_lt]
  have hn_toNat : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_lt]
  have hm := layout_sep ((⟨UInt64.ofBitVec mode, UInt64.ofBitVec param⟩ : FiHdr).encode ++ in1)
    bs2 n (by simp only [List.length_append, hHdr] at hfit ⊢; omega)
  have hModOf := hmacHkdfMod_ok.ofModule; have hSplit : hmacHkdfMod.fns =
      [sha256InitKFn, sha256InitIvFn, sha256StoreBeFn, ctEq32Fn, hmacMemzeroFn,
       hmacCopyBytesFn, hmacXorPad64Fn, sha256CompressWFn, sha256CompressBlocksFn,
       sha256CtxUpdateFn, sha256CtxFinalFn, sha256HashKFn, sha256HashFn,
       hmacNormKeyFn, hmacOuterHashFn, hmacSha256Fn, hmacSha256VerifyFn,
       hkdfExtractFn, hkdfExpandFn] ++ hmacHkdfFiExecFn :: [] := rfl
  refine (hModOf.fnsOk _ hmacHkdfFiExecFn _ hSplit).2.2 _ _ _ _ ⟨by decide, ?_⟩
  refine ⟨mode, param, in1, bs2, emp, hlen1, hlen2, h1len_lt, hn_toNat.symm ▸ hval,
    by rw [sep_emp, hn_toNat]; exact hm, fun m' hm' => ⟨rfl, ?_⟩⟩
  let hdr : FiHdr := ⟨UInt64.ofBitVec mode, UInt64.ofBitVec param⟩
  have hp0 : fiDecodeU64LE (hdr.encode ++ in1) 0 = hdr.p0 := by
    simpa [FiHdr.encode, List.append_assoc] using
      fiDecodeU64LE_encode hdr.p0 [] (fiEncodeU64LE hdr.p1 ++ in1)
  have hp1 : fiDecodeU64LE (hdr.encode ++ in1) 8 = hdr.p1 := by
    simpa [FiHdr.encode, fiEncodeU64LE_length, List.append_assoc] using
      fiDecodeU64LE_encode hdr.p1 (fiEncodeU64LE hdr.p0) in1
  have hdec0 : (fiDecodeU64LE (hdr.encode ++ in1) 0).toBitVec = mode := by
    simpa [hdr] using congrArg UInt64.toBitVec hp0
  have hdec1 : (fiDecodeU64LE (hdr.encode ++ in1) 8).toBitVec = param := by
    simpa [hdr] using congrArg UInt64.toBitVec hp1
  have hpay : (hdr.encode ++ in1).drop 16 = in1 := FiHdr.payload_encode hdr in1
  rw [hn_toNat, sep_assoc, sep_assoc, sep_assoc] at hm'
  rw [hdec0, hdec1, hpay]; exact ⟨_, hm'⟩
@[expose] public def hmacHkdfFi_verified6 {P : Prog}
    (hc : FastInterp.compile hmacHkdfMod = .ok P) : Verified6 :=
  Verified6.ofSpec hmacHkdfMod_ok rfl (by simp [hmacHkdfMod, hmacHkdfFns]) hmacHkdfFi_spec6At hc
/-! ## 4. Portable `QbeUnit`, 5 `NativeProc`s, `DualArchRealization`, & `#assert_std3` -/
@[expose] public def hmacHkdfUnit : QbeUnit := ⟨hmacHkdfMod, hmacHkdfEnv, hmacHkdfMod_ok⟩
@[expose] public def hmacHkdfExports : List Sym :=
  ["sha256_hash", "hmac_sha256", "hmac_sha256_verify", "hkdf_extract_sha256", "hkdf_expand_sha256"]
private theorem maxArena_lt_maxMsg : maxNativeArenaBytes < maxMsgBytes := by decide
private theorem sep_rep_to_reg {a : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (Eq ((List.replicate n 0).At a) ⋆ R) m) : (region a n ⋆ R) m :=
  sep_bytes_to_region (a := a) (bs := List.replicate n 0) List.length_replicate h
private theorem arenaReadsOuts_two0 {m' : Mem 64} {p0 p1 : BitVec 64}
    {s0 s1 outBs : List UInt8} {R : Mem 64 → Prop} (hout : outBs.length = 32)
    (hm' : (Eq (outBs.At p0) ⋆ R) m') :
    ArenaReadsOuts m' [(p0, s0), (p1, s1)] #[(0, 32)] #[outBs] :=
  ArenaReadsOuts.singleton (by
    simpa [List.getD, hout] using loadBytes_sep_At (by rw [hout]; decide) hm')
private theorem bv_len_of_le_arena {bs : List UInt8} (h : bs.length ≤ maxNativeArenaBytes) :
    (BitVec.ofNat 64 bs.length).toNat = bs.length ∧
    (BitVec.ofNat 64 bs.length).toNat < maxMsgBytes := by
  have hbv : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h CtKit.pow40_lt_pow64)]
  exact ⟨hbv, by rw [hbv]; exact Nat.lt_of_le_of_lt h maxArena_lt_maxMsg⟩
@[expose] public def sha256HashAbi : NativeAbi :=
  NativeAbi.ofArgs #[.scratchPtr 0, .ptr 0, .len 0, .scratchPtr 1]
    #[32, sha256WorkBytes] #[(0, 32)]
@[expose] public def sha256HashDom : NativeDom :=
  nativeArenaDom sha256HashAbi maxNativeArenaBytes
@[expose] public def sha256HashPost : NativePost := fun ins obs =>
  obs.rc = 1#64 ∧ obs.outs.size = 1 ∧ obs.outs[0]!.length = 32 ∧
  obs.outs[0]! = sha256Digest ins[0]!
@[expose] public def hmacSha256Abi : NativeAbi :=
  NativeAbi.ofArgs #[.scratchPtr 0, .ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 1]
    #[32, hmacWorkBytes] #[(0, 32)]
@[expose] public def hmacSha256Dom : NativeDom :=
  nativeArenaDom hmacSha256Abi maxNativeArenaBytes
@[expose] public def hmacLike32Post (fn : List UInt8 → List UInt8 → List UInt8) : NativePost :=
  fun ins obs =>
    obs.rc = 1#64 ∧ obs.outs.size = 1 ∧ obs.outs[0]!.length = 32 ∧
    obs.outs[0]! = fn ins[0]! ins[1]!
@[expose] public def hmacSha256Post : NativePost := hmacLike32Post hmacSha256
@[expose] public def hkdfExtractPost : NativePost := hmacLike32Post hkdfExtract
@[expose] public def hmacSha256VerifyAbi : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .ptr 1, .len 1, .ptr 2, .len 2, .scratchPtr 0]
    #[hmacVerifyWorkBytes] #[]
@[expose] public def hmacSha256VerifyDom : NativeDom :=
  hmacSha256VerifyAbi.guardDom fun ins =>
    decide ((ins.toList.map List.length).sum +
      hmacSha256VerifyAbi.scratch.toList.sum ≤ maxNativeArenaBytes ∧ ins[0]!.length = 32)
@[expose] public def hmacSha256VerifyPost : NativePost := fun ins obs =>
  obs.outs = #[] ∧ obs.rc = (if hmacSha256Verify ins[0]! ins[1]! ins[2]! then 1#64 else 0#64)
@[expose] public def hkdfExpandAbi (okmLen : Nat) : NativeAbi :=
  NativeAbi.ofArgs #[.scratchPtr 0, .imm (UInt64.ofNat okmLen), .ptr 0, .len 0, .ptr 1, .len 1]
    #[okmLen + hkdfExpandWorkBytes] #[(0, okmLen)]
@[expose] public def hkdfExpandDom (okmLen : Nat) : NativeDom :=
  (hkdfExpandAbi okmLen).guardDom fun ins =>
    decide ((ins.toList.map List.length).sum +
      (hkdfExpandAbi okmLen).scratch.toList.sum ≤ maxNativeArenaBytes ∧
      okmLen ≤ hkdfMaxOkmBytes ∧ 32 ≤ ins[0]!.length)
@[expose] public def hkdfExpandPost (okmLen : Nat) : NativePost := fun ins obs =>
  obs.rc = 1#64 ∧ obs.outs.size = 1 ∧ obs.outs[0]!.length = okmLen ∧
  obs.outs[0]! = hkdfExpand ins[0]! ins[1]! okmLen
public theorem sha256Hash_callSpec :
    QbeCallSpec hmacHkdfUnit "sha256_hash" sha256HashAbi sha256HashDom sha256HashPost := by
  refine ⟨sha256HashBody, by simp [hmacHkdfUnit, hmacHkdfMod, hmacHkdfFns, sha256HashFn,
    nativeSig, sha256HashAbi, NativeAbi.ofArgs], rfl, fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  have hdom' : sha256HashAbi.guardDom (fun ins => decide ((ins.toList.map List.length).sum +
      sha256HashAbi.scratch.toList.sum ≤ maxNativeArenaBytes)) ins = true := hdom
  have hsum : (ins.toList.map List.length).sum + (32 + sha256WorkBytes) ≤ maxNativeArenaBytes := by
    simpa [sha256HashAbi, NativeAbi.ofArgs] using
      of_decide_eq_true (NativeAbi.extra_of_guardDom hdom')
  have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom'; have hins1 : 1 ≤ ins.size := by
    simp [NativeAbi.wellFormed, sha256HashAbi, NativeAbi.ofArgs] at hwfAbi; omega
  have htl1 : 1 ≤ ins.toList.length := by rw [Array.length_toList]; omega
  rcases hin with ⟨hinLen, hinEq⟩; rcases hscr with ⟨hscrLen, hscrEq⟩
  have hscr2 : scrBufs.length = 2 := by simpa [sha256HashAbi, NativeAbi.ofArgs] using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, inRest⟩
  · simp at hinLen; omega
  · rcases scrBufs with _ | ⟨⟨pOut, bOut⟩, _ | ⟨⟨pWk, bWk⟩, _ | _⟩⟩
    · simp at hscr2
    · simp at hscr2
    · have hb0 : b0 = ins[0]'(by omega) := hinEq 0 (by omega)
      have hi0 : ins[0]! = b0 := by rw [hb0, getElem!_pos ins 0 (by omega)]
      have hOut : bOut = List.replicate 32 0 := by
        simpa [sha256HashAbi, NativeAbi.ofArgs] using hscrEq 0 (by decide)
      have hWk : bWk = List.replicate sha256WorkBytes 0 := by
        simpa [sha256HashAbi, NativeAbi.ofArgs] using hscrEq 1 (by decide)
      have h1 := list_sum1_le (xs := ins.toList) htl1
      have ⟨hbv0, hok0⟩ := bv_len_of_le_arena (bs := b0)
        (by rw [hb0]; change (ins.toList[0]'htl1).length ≤ _; omega)
      have hm0 : (Eq ((List.replicate 32 0).At pOut) ⋆
          (Eq ((List.replicate sha256WorkBytes 0).At pWk) ⋆
          (Eq (b0.At p0) ⋆ arenaMem inRest))) m := by
        dsimp only [arenaMem] at hm; rw [sep_emp, hOut, hWk] at hm; fperm hm
      have hr2 := sep_rep_to_reg (by fperm (sep_rep_to_reg hm0) :
        (Eq ((List.replicate sha256WorkBytes 0).At pWk) ⋆
        (region pOut 32 ⋆ Eq (b0.At p0) ⋆ arenaMem inRest)) m)
      refine sha256Hash_wp hmacHkdfUnit.env (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) _ m _ _ ?_
      dsimp only [sha256HashAbi, NativeAbi.ofArgs, nativeArgs, evalNativeArg, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, sha256HashSpec]
      rw [ite_eq_left hok0]
      refine ⟨b0, arenaMem inRest, hbv0, by fperm hr2, fun m' hmOut => ?_⟩
      have hlenD : (sha256Digest b0).length = 32 := sha256Digest_length b0
      rw [sep_assoc, sep_assoc] at hmOut
      exact ⟨#[sha256Digest b0], arenaReadsOuts_two0 hlenD hmOut, rfl, rfl, hlenD,
        by rw [hi0]; rfl⟩
    · simp at hscr2
public theorem hmacLike32_callSpec_of (U : QbeUnit) (fnNm : Sym)
    (body : Func [i64, i64, i64, i64, i64, i64] [i64])
    (specFn : List UInt8 → List UInt8 → List UInt8)
    (hspecLen : ∀ k bs, (specFn k bs).length = 32)
    (hmem : (⟨fnNm, [i64, i64, i64, i64, i64, i64], [i64], body⟩ : Fn) ∈ U.mod.fns)
    (hwpFn : ∀ {out key klen msg mlen work : BitVec 64} {kbs mbs : List UInt8}
      {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost},
      klen.toNat = kbs.length → mlen.toNat = mbs.length →
      klen.toNat < maxMsgBytes → mlen.toNat < maxMsgBytes →
      (region out 32 ⋆ Eq (kbs.At key) ⋆ Eq (mbs.At msg) ⋆ region work hmacWorkBytes ⋆ R) m →
      (∀ m', (Eq ((specFn kbs mbs).At out) ⋆ Eq (kbs.At key) ⋆ Eq (mbs.At msg) ⋆
        Eq ((List.replicate hmacWorkBytes 0).At work) ⋆ R) m' → Q (1#64, ()) m') →
      Func.wp U.env body (out, key, klen, msg, mlen, work, ()) m Q X) :
    QbeCallSpec U fnNm hmacSha256Abi hmacSha256Dom (hmacLike32Post specFn) := by
  have hmem' : (⟨fnNm, nativeSig hmacSha256Abi.args.toList, [i64], body⟩ : Fn) ∈ U.mod.fns := hmem
  refine ⟨body, hmem', rfl, fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  have hdom' : hmacSha256Abi.guardDom (fun ins => decide ((ins.toList.map List.length).sum +
      hmacSha256Abi.scratch.toList.sum ≤ maxNativeArenaBytes)) ins = true := hdom
  have hsum : (ins.toList.map List.length).sum + (32 + hmacWorkBytes) ≤ maxNativeArenaBytes := by
    simpa [hmacSha256Abi, NativeAbi.ofArgs] using
      of_decide_eq_true (NativeAbi.extra_of_guardDom hdom')
  have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom'; have hins2 : 2 ≤ ins.size := by
    simp [NativeAbi.wellFormed, hmacSha256Abi, NativeAbi.ofArgs] at hwfAbi; omega
  have htl2 : 2 ≤ ins.toList.length := by rw [Array.length_toList]; omega
  rcases hin with ⟨hinLen, hinEq⟩; rcases hscr with ⟨hscrLen, hscrEq⟩
  have hscr2 : scrBufs.length = 2 := by simpa [hmacSha256Abi, NativeAbi.ofArgs] using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, inRest⟩⟩
  · simp at hinLen; omega
  · simp at hinLen; omega
  · rcases scrBufs with _ | ⟨⟨pOut, bOut⟩, _ | ⟨⟨pWk, bWk⟩, _ | _⟩⟩
    · simp at hscr2
    · simp at hscr2
    · have hb0 : b0 = ins[0]'(by omega) := hinEq 0 (by omega)
      have hb1 : b1 = ins[1]'(by omega) := hinEq 1 (by omega)
      have hi0 : ins[0]! = b0 := by rw [hb0, getElem!_pos ins 0 (by omega)]
      have hi1 : ins[1]! = b1 := by rw [hb1, getElem!_pos ins 1 (by omega)]
      have hOut : bOut = List.replicate 32 0 := by
        simpa [hmacSha256Abi, NativeAbi.ofArgs] using hscrEq 0 (by decide)
      have hWk : bWk = List.replicate hmacWorkBytes 0 := by
        simpa [hmacSha256Abi, NativeAbi.ofArgs] using hscrEq 1 (by decide)
      have h2 := list_sum2_le (xs := ins.toList) htl2
      have ⟨hbv0, hok0⟩ := bv_len_of_le_arena (bs := b0)
        (by rw [hb0]; change (ins.toList[0]'(by omega)).length ≤ _; omega)
      have ⟨hbv1, hok1⟩ := bv_len_of_le_arena (bs := b1)
        (by rw [hb1]; change (ins.toList[1]'htl2).length ≤ _; omega)
      have hm0 : (Eq ((List.replicate 32 0).At pOut) ⋆
          (Eq ((List.replicate hmacWorkBytes 0).At pWk) ⋆
          (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ arenaMem inRest))) m := by
        dsimp only [arenaMem] at hm; rw [sep_emp, hOut, hWk] at hm; fperm hm
      have hr2 := sep_rep_to_reg (by fperm (sep_rep_to_reg hm0) :
        (Eq ((List.replicate hmacWorkBytes 0).At pWk) ⋆
        (region pOut 32 ⋆ Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ arenaMem inRest)) m)
      dsimp only [hmacSha256Abi, NativeAbi.ofArgs, nativeArgs, evalNativeArg,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      refine hwpFn (R := arenaMem inRest) hbv0 hbv1 hok0 hok1 (by fperm hr2) fun m' hmOut => ?_
      have hlenD := hspecLen b0 b1; rw [sep_assoc, sep_assoc, sep_assoc] at hmOut
      exact ⟨#[specFn b0 b1], arenaReadsOuts_two0 hlenD hmOut, rfl, rfl, hlenD,
        by rw [hi0, hi1]; rfl⟩
    · simp at hscr2
public theorem hmacSha256_callSpec :
    QbeCallSpec hmacHkdfUnit "hmac_sha256" hmacSha256Abi hmacSha256Dom hmacSha256Post :=
  hmacLike32_callSpec_of hmacHkdfUnit "hmac_sha256" hmacSha256Body hmacSha256 hmacSha256_length
    (by simp [hmacHkdfUnit, hmacHkdfMod, hmacHkdfFns, hmacSha256Fn])
    (fun hk0 hm0 hok0 hok1 hm hQ =>
      hmacSha256_wp hmacHkdfEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) _ _ _ _
        (by dsimp only [hmacSha256Spec]; rw [ite_eq_left ⟨hok0, hok1⟩]
            exact ⟨_, _, _, hk0, hm0, hm, hQ⟩))
public theorem hkdfExtract_callSpec :
    QbeCallSpec hmacHkdfUnit "hkdf_extract_sha256" hmacSha256Abi hmacSha256Dom hkdfExtractPost :=
  hmacLike32_callSpec_of hmacHkdfUnit "hkdf_extract_sha256" hkdfExtractBody hkdfExtract
    hkdfExtract_length
    (by simp [hmacHkdfUnit, hmacHkdfMod, hmacHkdfFns, hkdfExtractFn])
    (fun hk0 hm0 hok0 hok1 hm hQ =>
      hkdfExtract_wp hmacHkdfEnv (fun _ _ _ _ h => h) _ _ _ _
        (by dsimp only [hkdfExtractSpec]; rw [ite_eq_left ⟨hok0, hok1⟩]
            exact ⟨_, _, _, hk0, hm0, hm, hQ⟩))
public theorem hmacSha256Verify_callSpec :
    QbeCallSpec hmacHkdfUnit "hmac_sha256_verify" hmacSha256VerifyAbi
      hmacSha256VerifyDom hmacSha256VerifyPost := by
  refine ⟨hmacSha256VerifyBody, by simp [hmacHkdfUnit, hmacHkdfMod, hmacHkdfFns,
    hmacSha256VerifyFn, nativeSig, hmacSha256VerifyAbi, NativeAbi.ofArgs], rfl,
    fun ins hdom => ?_, ?_⟩
  · have hwf := NativeAbi.wellFormed_of_guardDom hdom
    have hex := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom)
    simpa [nativeArenaDom, NativeAbi.guardDom, hwf] using hex.1
  · intro ins hdom inBufs scrBufs hin hscr _ _ m hm
    have hex := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom)
    have hsum : (ins.toList.map List.length).sum + hmacVerifyWorkBytes ≤ maxNativeArenaBytes := by
      simpa [hmacSha256VerifyAbi, NativeAbi.ofArgs] using hex.1
    have htagEq : ins[0]!.length = 32 := hex.2
    have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom; have hins3 : 3 ≤ ins.size := by
      simp [NativeAbi.wellFormed, hmacSha256VerifyAbi, NativeAbi.ofArgs] at hwfAbi; omega
    have htl3 : 3 ≤ ins.toList.length := by rw [Array.length_toList]; omega
    rcases hin with ⟨hinLen, hinEq⟩; rcases hscr with ⟨hscrLen, hscrEq⟩
    have hscr1 : scrBufs.length = 1 := by
      simpa [hmacSha256VerifyAbi, NativeAbi.ofArgs] using hscrLen
    rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, _ | ⟨⟨p2, b2⟩, inRest⟩⟩⟩
    · simp at hinLen; omega
    · simp at hinLen; omega
    · simp at hinLen; omega
    · rcases scrBufs with _ | ⟨⟨pWk, bWk⟩, _ | _⟩
      · simp at hscr1
      · have hb0 : b0 = ins[0]'(by omega) := hinEq 0 (by omega)
        have hb1 : b1 = ins[1]'(by omega) := hinEq 1 (by omega)
        have hb2 : b2 = ins[2]'(by omega) := hinEq 2 (by omega)
        have hi0 : ins[0]! = b0 := by rw [hb0, getElem!_pos ins 0 (by omega)]
        have hi1 : ins[1]! = b1 := by rw [hb1, getElem!_pos ins 1 (by omega)]
        have hi2 : ins[2]! = b2 := by rw [hb2, getElem!_pos ins 2 (by omega)]
        have hb0Len : b0.length = 32 := by rwa [hi0] at htagEq
        have hWk : bWk = List.replicate hmacVerifyWorkBytes 0 := by
          simpa [hmacSha256VerifyAbi, NativeAbi.ofArgs] using hscrEq 0 (by decide)
        have h3 := list_sum3_le (xs := ins.toList) htl3
        have ⟨hbv1, hok1⟩ := bv_len_of_le_arena (bs := b1)
          (by rw [hb1]; change (ins.toList[1]'(by omega)).length ≤ _; omega)
        have ⟨hbv2, hok2⟩ := bv_len_of_le_arena (bs := b2)
          (by rw [hb2]; change (ins.toList[2]'htl3).length ≤ _; omega)
        have hm0 : (Eq ((List.replicate hmacVerifyWorkBytes 0).At pWk) ⋆
            (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ Eq (b2.At p2) ⋆ arenaMem inRest)) m := by
          dsimp only [arenaMem] at hm; rw [sep_emp, hWk] at hm; fperm hm
        have hr1 := sep_rep_to_reg hm0
        dsimp only [hmacHkdfUnit, hmacSha256VerifyAbi, NativeAbi.ofArgs, nativeArgs, evalNativeArg,
          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        refine hmacSha256Verify_wp hmacHkdfEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) _ m _ _ ?_
        dsimp only [hmacSha256VerifySpec]; rw [ite_eq_left ⟨hok1, hok2⟩]
        refine ⟨b0, b1, b2, arenaMem inRest, hb0Len, hbv1, hbv2, by fperm hr1, fun m' _ => ?_⟩
        exact ⟨#[], ArenaReadsOuts.empty, rfl, by rw [hi0, hi1, hi2]⟩
      · simp at hscr1
public theorem hkdfExpand_callSpec_of (U : QbeUnit) (fnNm : Sym) (okmLen : Nat)
    (dom : NativeDom) (body : Func [i64, i64, i64, i64, i64, i64] [i64])
    (prkExtra : List UInt8 → Prop)
    (hmem : (⟨fnNm, nativeSig (hkdfExpandAbi okmLen).args.toList, [i64], body⟩ : Fn) ∈ U.mod.fns)
    (hdomUnpack : ∀ ins, dom ins = true →
      (hkdfExpandAbi okmLen).wellFormed ins.size = true ∧
      (ins.toList.map List.length).sum + (okmLen + hkdfExpandWorkBytes) ≤ maxNativeArenaBytes ∧
      okmLen ≤ hkdfMaxOkmBytes ∧ prkExtra ins[0]!)
    (hwpFn : ∀ {out_ws prk info : BitVec 64} {b0 b1 : List UInt8}
      {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost},
      okmLen ≤ hkdfMaxOkmBytes → prkExtra b0 →
      (UInt64.ofNat okmLen).toBitVec.toNat = okmLen →
      (BitVec.ofNat 64 b0.length).toNat = b0.length →
      (BitVec.ofNat 64 b1.length).toNat = b1.length →
      (BitVec.ofNat 64 b0.length).toNat < maxMsgBytes →
      (BitVec.ofNat 64 b1.length).toNat < maxMsgBytes →
      (region out_ws (okmLen + hkdfExpandWorkBytes) ⋆ Eq (b0.At prk) ⋆ Eq (b1.At info) ⋆ R) m →
      (∀ m', (Eq ((hkdfExpand b0 b1 okmLen).At out_ws) ⋆
        Eq ((List.replicate hkdfExpandWorkBytes 0).At (out_ws + (UInt64.ofNat okmLen).toBitVec)) ⋆
        Eq (b0.At prk) ⋆ Eq (b1.At info) ⋆ R) m' → Q (1#64, ()) m') →
      Func.wp U.env body (out_ws, (UInt64.ofNat okmLen).toBitVec, prk, BitVec.ofNat 64 b0.length,
        info, BitVec.ofNat 64 b1.length, ()) m Q X) :
    QbeCallSpec U fnNm (hkdfExpandAbi okmLen) dom (hkdfExpandPost okmLen) := by
  refine ⟨body, hmem, by simp [NativeAbi.scratchWellFormed, NativeAbi.outsWellFormed,
      hkdfExpandAbi, NativeAbi.ofArgs],
    fun ins hdom => ?_, ?_⟩
  · obtain ⟨hwf, hsum, _, _⟩ := hdomUnpack ins hdom
    rw [nativeArenaDom, NativeAbi.guardDom, Bool.and_eq_true]
    exact ⟨hwf, decide_eq_true (by simpa [hkdfExpandAbi, NativeAbi.ofArgs] using hsum)⟩
  · intro ins hdom inBufs scrBufs hin hscr _ _ m hm
    obtain ⟨hwfAbi, hsum, hokmMax, hprkEx⟩ := hdomUnpack ins hdom
    have hins2 : 2 ≤ ins.size := by
      simp [NativeAbi.wellFormed, hkdfExpandAbi, NativeAbi.ofArgs] at hwfAbi; omega
    have htl2 : 2 ≤ ins.toList.length := by rw [Array.length_toList]; omega
    rcases hin with ⟨hinLen, hinEq⟩; rcases hscr with ⟨hscrLen, hscrEq⟩
    have hscr1 : scrBufs.length = 1 := by simpa [hkdfExpandAbi, NativeAbi.ofArgs] using hscrLen
    rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, inRest⟩⟩
    · simp at hinLen; omega
    · simp at hinLen; omega
    · rcases scrBufs with _ | ⟨⟨pOut, bOut⟩, _ | _⟩
      · simp at hscr1
      · have hb0 : b0 = ins[0]'(by omega) := hinEq 0 (by omega)
        have hb1 : b1 = ins[1]'(by omega) := hinEq 1 (by omega)
        have hi0 : ins[0]! = b0 := by rw [hb0, getElem!_pos ins 0 (by omega)]
        have hi1 : ins[1]! = b1 := by rw [hb1, getElem!_pos ins 1 (by omega)]
        have hOut : bOut = List.replicate (okmLen + hkdfExpandWorkBytes) 0 := by
          simpa [hkdfExpandAbi, NativeAbi.ofArgs] using
            hscrEq 0 (by simp [hkdfExpandAbi, NativeAbi.ofArgs])
        have h2 := list_sum2_le (xs := ins.toList) htl2
        have hbvL : (UInt64.ofNat okmLen).toBitVec.toNat = okmLen := by
          change (BitVec.ofNat 64 okmLen).toNat = okmLen
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [hkdfMaxOkmBytes] at hokmMax; omega)]
        have ⟨hbv0, hok0⟩ := bv_len_of_le_arena (bs := b0)
          (by rw [hb0]; change (ins.toList[0]'(by omega)).length ≤ _; omega)
        have ⟨hbv1, hok1⟩ := bv_len_of_le_arena (bs := b1)
          (by rw [hb1]; change (ins.toList[1]'htl2).length ≤ _; omega)
        have hm0 : (Eq ((List.replicate (okmLen + hkdfExpandWorkBytes) 0).At pOut) ⋆
            (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ arenaMem inRest)) m := by
          dsimp only [arenaMem] at hm; rw [sep_emp, hOut] at hm; fperm hm
        have hr1 := sep_rep_to_reg hm0
        dsimp only [hkdfExpandAbi, NativeAbi.ofArgs, nativeArgs, evalNativeArg,
          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        refine hwpFn (R := arenaMem inRest) hokmMax (hi0 ▸ hprkEx) hbvL hbv0 hbv1 hok0 hok1
          (by fperm hr1) fun m' hmOut => ?_
        have hlenO : (hkdfExpand b0 b1 okmLen).length = okmLen := hkdfExpand_length b0 b1 okmLen
        rw [sep_assoc, sep_assoc, sep_assoc] at hmOut
        have hro : ArenaReadsOuts m' [(pOut, bOut)] #[(0, okmLen)] #[hkdfExpand b0 b1 okmLen] :=
          ArenaReadsOuts.singleton (by
            have hle64 : (hkdfExpand b0 b1 okmLen).length ≤ 2 ^ 64 := by
              rw [hlenO]; dsimp [hkdfMaxOkmBytes] at hokmMax; omega
            simpa [List.getD, hlenO] using loadBytes_sep_At hle64 hmOut)
        exact ⟨#[hkdfExpand b0 b1 okmLen], hro, rfl, rfl, hlenO, by rw [hi0, hi1]; rfl⟩
      · simp at hscr1
public theorem hkdfExpand_callSpec (okmLen : Nat) :
    QbeCallSpec hmacHkdfUnit "hkdf_expand_sha256" (hkdfExpandAbi okmLen)
      (hkdfExpandDom okmLen) (hkdfExpandPost okmLen) :=
  hkdfExpand_callSpec_of hmacHkdfUnit "hkdf_expand_sha256" okmLen (hkdfExpandDom okmLen)
    hkdfExpandBody (fun b0 => 32 ≤ b0.length)
    (by simp [hmacHkdfUnit, hmacHkdfMod, hmacHkdfFns, hkdfExpandFn, nativeSig,
          hkdfExpandAbi, NativeAbi.ofArgs])
    (fun ins hdom => by
      have hwf := NativeAbi.wellFormed_of_guardDom hdom
      have hex := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom)
      exact ⟨hwf, by simpa [hkdfExpandAbi, NativeAbi.ofArgs] using hex.1, hex.2.1, hex.2.2⟩)
    (fun hokmMax hb0Min hbvL hbv0 hbv1 hok0 hok1 hm hQ =>
      hkdfExpand_wp hmacHkdfEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) _ _ _ _
        (by dsimp only [hkdfExpandSpec]
            rw [ite_eq_left ⟨hbvL.symm ▸ hokmMax, hbv0.symm ▸ hb0Min, hok0, hok1⟩, hbvL]
            exact ⟨_, _, _, hbv0, hbv1, hm, hQ⟩))
@[expose] public def sha256HashProc : NativeProc :=
  ⟨hmacHkdfUnit, "sha256_hash", sha256HashAbi, sha256HashDom, sha256HashPost, sha256Hash_callSpec⟩
@[expose] public def hmacSha256Proc : NativeProc :=
  ⟨hmacHkdfUnit, "hmac_sha256", hmacSha256Abi, hmacSha256Dom, hmacSha256Post, hmacSha256_callSpec⟩
@[expose] public def hmacSha256VerifyProc : NativeProc :=
  ⟨hmacHkdfUnit, "hmac_sha256_verify", hmacSha256VerifyAbi, hmacSha256VerifyDom,
   hmacSha256VerifyPost, hmacSha256Verify_callSpec⟩
@[expose] public def hkdfExtractProc : NativeProc :=
  ⟨hmacHkdfUnit, "hkdf_extract_sha256", hmacSha256Abi, hmacSha256Dom, hkdfExtractPost,
   hkdfExtract_callSpec⟩
@[expose] public def hkdfExpandProc (okmLen : Nat) : NativeProc :=
  ⟨hmacHkdfUnit, "hkdf_expand_sha256", hkdfExpandAbi okmLen, hkdfExpandDom okmLen,
   hkdfExpandPost okmLen, hkdfExpand_callSpec okmLen⟩
public structure DualArchRealization (U : QbeUnit) where
  x64Sem : NativeSem
  arm64Sem : NativeSem
  x64 : Realization x64Sem U
  arm64 : Realization arm64Sem U
  x64_arch : x64.image.arch = .x86_64
  arm64_arch : arm64.image.arch = .aarch64
  x64_exports : hmacHkdfExports ⊆ x64.exports
  arm64_exports : hmacHkdfExports ⊆ arm64.exports
public theorem DualArchRealization.sha256Hash_specs (R : DualArchRealization hmacHkdfUnit) :
    R.x64.image.Spec R.x64Sem sha256HashDom "sha256_hash" sha256HashAbi sha256HashPost ∧
    R.arm64.image.Spec R.arm64Sem sha256HashDom "sha256_hash" sha256HashAbi sha256HashPost :=
  ⟨R.x64.lift (R.x64_exports (by simp [hmacHkdfExports])) sha256Hash_callSpec,
   R.arm64.lift (R.arm64_exports (by simp [hmacHkdfExports])) sha256Hash_callSpec⟩
public theorem DualArchRealization.hmacSha256_specs (R : DualArchRealization hmacHkdfUnit) :
    R.x64.image.Spec R.x64Sem hmacSha256Dom "hmac_sha256" hmacSha256Abi hmacSha256Post ∧
    R.arm64.image.Spec R.arm64Sem hmacSha256Dom "hmac_sha256" hmacSha256Abi hmacSha256Post :=
  ⟨R.x64.lift (R.x64_exports (by simp [hmacHkdfExports])) hmacSha256_callSpec,
   R.arm64.lift (R.arm64_exports (by simp [hmacHkdfExports])) hmacSha256_callSpec⟩
public theorem DualArchRealization.hmacSha256Verify_specs (R : DualArchRealization hmacHkdfUnit) :
    R.x64.image.Spec R.x64Sem hmacSha256VerifyDom "hmac_sha256_verify"
      hmacSha256VerifyAbi hmacSha256VerifyPost ∧
    R.arm64.image.Spec R.arm64Sem hmacSha256VerifyDom "hmac_sha256_verify"
      hmacSha256VerifyAbi hmacSha256VerifyPost :=
  ⟨R.x64.lift (R.x64_exports (by simp [hmacHkdfExports])) hmacSha256Verify_callSpec,
   R.arm64.lift (R.arm64_exports (by simp [hmacHkdfExports])) hmacSha256Verify_callSpec⟩
public theorem DualArchRealization.hkdfExtract_specs (R : DualArchRealization hmacHkdfUnit) :
    R.x64.image.Spec R.x64Sem hmacSha256Dom "hkdf_extract_sha256" hmacSha256Abi hkdfExtractPost ∧
    R.arm64.image.Spec R.arm64Sem hmacSha256Dom "hkdf_extract_sha256"
      hmacSha256Abi hkdfExtractPost :=
  ⟨R.x64.lift (R.x64_exports (by simp [hmacHkdfExports])) hkdfExtract_callSpec,
   R.arm64.lift (R.arm64_exports (by simp [hmacHkdfExports])) hkdfExtract_callSpec⟩
public theorem DualArchRealization.hkdfExpand_specs (R : DualArchRealization hmacHkdfUnit)
    (okmLen : Nat) :
    R.x64.image.Spec R.x64Sem (hkdfExpandDom okmLen) "hkdf_expand_sha256"
      (hkdfExpandAbi okmLen) (hkdfExpandPost okmLen) ∧
    R.arm64.image.Spec R.arm64Sem (hkdfExpandDom okmLen) "hkdf_expand_sha256"
      (hkdfExpandAbi okmLen) (hkdfExpandPost okmLen) :=
  ⟨R.x64.lift (R.x64_exports (by simp [hmacHkdfExports])) (hkdfExpand_callSpec okmLen),
   R.arm64.lift (R.arm64_exports (by simp [hmacHkdfExports])) (hkdfExpand_callSpec okmLen)⟩
public theorem realization_hkdf_extract_expand {sem₁ sem₂ : NativeSem}
    (R₁ : Realization sem₁ hmacHkdfUnit) (R₂ : Realization sem₂ hmacHkdfUnit)
    (hExp₁ : "hkdf_extract_sha256" ∈ R₁.exports) (hExp₂ : "hkdf_expand_sha256" ∈ R₂.exports)
    {salt ikm info : List UInt8} {okmLen : Nat} {obsExt obsExp : NativeObs}
    (hdomExt : hmacSha256Dom #[salt, ikm] = true)
    (hrunExt : R₁.image.Returns sem₁ "hkdf_extract_sha256" hmacSha256Abi #[salt, ikm] obsExt)
    (hdomExp : hkdfExpandDom okmLen #[obsExt.outs[0]!, info] = true)
    (hrunExp : R₂.image.Returns sem₂ "hkdf_expand_sha256"
      (hkdfExpandAbi okmLen) #[obsExt.outs[0]!, info] obsExp) :
    obsExt.rc = 1#64 ∧ obsExp.rc = 1#64 ∧
    obsExt.outs[0]! = hkdfExtract salt ikm ∧
    obsExp.outs[0]! = hkdfSha256 salt ikm info okmLen := by
  have hpost1 := CodeImage.post_of_returns (R₁.lift hExp₁ hkdfExtract_callSpec) hdomExt hrunExt
  have hpost2 := CodeImage.post_of_returns
    (R₂.lift hExp₂ (hkdfExpand_callSpec okmLen)) hdomExp hrunExp
  dsimp only [hkdfExtractPost, hmacLike32Post] at hpost1; dsimp only [hkdfExpandPost] at hpost2
  have hi0 : (#[salt, ikm] : NativeInputs)[0]! = salt := rfl
  have hi1 : (#[salt, ikm] : NativeInputs)[1]! = ikm := rfl
  have hj0 : (#[obsExt.outs[0]!, info] : NativeInputs)[0]! = obsExt.outs[0]! := rfl
  have hj1 : (#[obsExt.outs[0]!, info] : NativeInputs)[1]! = info := rfl
  rw [hi0, hi1] at hpost1; rw [hj0, hj1, hpost1.2.2.2] at hpost2
  exact ⟨hpost1.1, hpost2.1, hpost1.2.2.2, hpost2.2.2.2⟩
public theorem realization_hmac_verify_roundtrip {sem₁ sem₂ : NativeSem}
    (R₁ : Realization sem₁ hmacHkdfUnit) (R₂ : Realization sem₂ hmacHkdfUnit)
    (hExp₁ : "hmac_sha256" ∈ R₁.exports) (hExp₂ : "hmac_sha256_verify" ∈ R₂.exports)
    {key msg : List UInt8} {obsMac obsVer : NativeObs}
    (hdomMac : hmacSha256Dom #[key, msg] = true)
    (hrunMac : R₁.image.Returns sem₁ "hmac_sha256" hmacSha256Abi #[key, msg] obsMac)
    (hdomVer : hmacSha256VerifyDom #[obsMac.outs[0]!, key, msg] = true)
    (hrunVer : R₂.image.Returns sem₂ "hmac_sha256_verify"
      hmacSha256VerifyAbi #[obsMac.outs[0]!, key, msg] obsVer) :
    obsMac.rc = 1#64 ∧ obsVer.rc = 1#64 := by
  have hpost1 := CodeImage.post_of_returns (R₁.lift hExp₁ hmacSha256_callSpec) hdomMac hrunMac
  have hpost2 := CodeImage.post_of_returns (R₂.lift hExp₂ hmacSha256Verify_callSpec) hdomVer hrunVer
  dsimp only [hmacSha256Post, hmacLike32Post] at hpost1
  dsimp only [hmacSha256VerifyPost] at hpost2
  have hi0 : (#[key, msg] : NativeInputs)[0]! = key := rfl
  have hi1 : (#[key, msg] : NativeInputs)[1]! = msg := rfl
  have hj0 : (#[obsMac.outs[0]!, key, msg] : NativeInputs)[0]! = obsMac.outs[0]! := rfl
  have hj1 : (#[obsMac.outs[0]!, key, msg] : NativeInputs)[1]! = key := rfl
  have hj2 : (#[obsMac.outs[0]!, key, msg] : NativeInputs)[2]! = msg := rfl
  rw [hi0, hi1] at hpost1; rw [hj0, hj1, hj2, hpost1.2.2.2] at hpost2
  have hvTrue : hmacSha256Verify (hmacSha256 key msg) key msg = true := decide_eq_true rfl
  rw [hvTrue] at hpost2; exact ⟨hpost1.1, hpost2.2⟩
public theorem realization_hmac_verify_tamper_reject {sem : NativeSem}
    (R : Realization sem hmacHkdfUnit) (hExp : "hmac_sha256_verify" ∈ R.exports)
    {tag key msg : List UInt8} {obsVer : NativeObs}
    (hdomVer : hmacSha256VerifyDom #[tag, key, msg] = true)
    (htamper : tag ≠ hmacSha256 key msg)
    (hrunVer : R.image.Returns sem "hmac_sha256_verify"
      hmacSha256VerifyAbi #[tag, key, msg] obsVer) :
    obsVer.rc = 0#64 := by
  have hpost := CodeImage.post_of_returns (R.lift hExp hmacSha256Verify_callSpec) hdomVer hrunVer
  dsimp only [hmacSha256VerifyPost] at hpost
  have hj0 : (#[tag, key, msg] : NativeInputs)[0]! = tag := rfl
  have hj1 : (#[tag, key, msg] : NativeInputs)[1]! = key := rfl
  have hj2 : (#[tag, key, msg] : NativeInputs)[2]! = msg := rfl
  have hvFalse : hmacSha256Verify tag key msg = false := decide_eq_false htamper
  rw [hj0, hj1, hj2, hvFalse] at hpost
  exact hpost.2
#assert_std3 hmacHkdfMod_ok
#assert_std3 hmacHkdfMod_ct_ok
#assert_std3 hmacHkdf_all_doitSafe
#assert_std3 hmacSha256_wp_and_ct
#assert_std3 hmacSha256Verify_wp_and_ct
#assert_std3 hkdfExpand_wp_and_ct
#assert_std3 hmacHkdfFi_spec6At
#assert_std3 hmacHkdfUnit
#assert_std3 realization_hkdf_extract_expand
#assert_std3 realization_hmac_verify_tamper_reject
end LeanQbe.T.Examples.Crypto.HmacHkdf
