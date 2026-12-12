/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.AesGcm.CtCoreProofs
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.WPGenConjLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WfLemmas

/-!
# Top-Level Constant-Time AEAD Proofs & Closed `ModuleOkG` (`AesGcm.Proofs`)

Completes dynamic DOIT constant-time noninterference (`<= std3`, `0` ISA imports) over
`ObsSem.ct` for `$gcm_tag_core`, `$aes128_gcm_seal`, `$aes128_gcm_open`, `$aes256_gcm_seal`,
and `$aes256_gcm_open`, and closes `aesGcmMod_ct_ok : ModuleOkG ObsSem.ct aesGcmCtEnv aesGcmMod`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Crypto.AesGcm

open Std.ExtHashMap LeanQbe.Bedrock2.Test
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.SemExt LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Crypto.AesBitsliced
open LeanQbe.T.Examples.Crypto.CtKit
open scoped LeanQbe.T.FC

/-! ## 5. CT Soundness, `Func.IsCT`, Noninterference, & Conjoined Proofs (`16..20`) -/

private theorem region80_split (ws80 : BitVec 64) :
    region ws80 80 =
      (region ws80 16 ⋆ region (ws80 + 16) 16 ⋆
        region (ws80 + 32) 16 ⋆ region (ws80 + 48) 32) := by
  have s1 := region_split (a := ws80) (n1 := 16) (n2 := 64) (by decide)
  have s2 := region_split (a := ws80 + 16) (n1 := 16) (n2 := 48) (by decide)
  have s3 := region_split (a := ws80 + 32) (n1 := 16) (n2 := 32) (by decide)
  rw [show (16 + 64 : Nat) = 80 from rfl] at s1
  rw [show (16 + 48 : Nat) = 64 from rfl, BitVec.add_assoc,
    show (16 : BitVec 64) + 16#64 = 32#64 from rfl] at s2
  rw [show (16 + 32 : Nat) = 48 from rfl, BitVec.add_assoc,
    show (32 : BitVec 64) + 16#64 = 48 from rfl] at s3
  rw [s1, show (16#64 : BitVec 64) = 16 from rfl, s2, show (32#64 : BitVec 64) = 32 from rfl,
    s3, ← sep_assoc, ← sep_assoc]

/-- 16a. CT soundness of `$gcm_tag_core`. -/
theorem gcmTagCore_ct_sound :
    ∀ args m tr Q X, aesGcmCtEnv.call "gcm_tag_core" [i64, i64, i64, i64, i64, i64] []
      args m tr Q X → Func.wpGen ObsSem.ct aesGcmCtEnv gcmTagCoreFn.body args m tr Q X := by
  rintro ⟨tag_out16, ws80, aad, aad_len, ct, ct_len, ⟨⟩⟩ m tr₀ Q X
    ⟨aadLen, ctLen, R, haadMax, hctMax, rfl, rfl, hm, hQ⟩
  have haadLt : aadLen < 2 ^ 64 := by unfold gcmMaxAadBytes at haadMax; omega
  have hctLt : ctLen < 2 ^ 64 := by unfold gcmMaxPtBytes at hctMax; omega
  have h8aad : 8 * aadLen < 2 ^ 64 := by unfold gcmMaxAadBytes at haadMax; omega
  have h8ct : 8 * ctLen < 2 ^ 64 := by unfold gcmMaxPtBytes at hctMax; omega
  have hmS : (region (ws80 + 32) 16 ⋆ (region tag_out16 16 ⋆ region ws80 16 ⋆
      region (ws80 + 16) 16 ⋆ region (ws80 + 48) 32 ⋆ region aad aadLen ⋆
      region ct ctLen ⋆ R)) m := by rw [region80_split] at hm; framecalc using hm
  obtain ⟨s0, s1, hm2⟩ := store2x64_reg 0#64 0#64 (by decide) (by decide) hmS
  dsimp only [Func.wpGen, gcmTagCoreFn, gcmTagCoreBody]; t_ct_unfold
  refine ⟨s0, s1, ?_⟩
  let acc16 := ws80 + 32; let tmp32 := ws80 + 48; let s0_16 := ws80 + 16
  let TagInv := fun m' : Mem 64 =>
    (region tag_out16 16 ⋆ region ws80 16 ⋆ region s0_16 16 ⋆ region acc16 16 ⋆
      region tmp32 32 ⋆ region aad aadLen ⋆ region ct ctLen ⋆ R) m'
  refine ct_call_inv TagInv (gcmGhashFeedLeak acc16 ws80 aad aadLen tmp32)
    ⟨aadLen, _, haadLt, rfl,
      by dsimp only [vals, Arg.val]; framecalc using hm2,
      fun m3 hm3 => ⟨by
        dsimp only [vals, Arg.val] at hm3; dsimp only [TagInv]; framecalc using hm3, rfl⟩⟩
    fun () m3 hm3 => ?_
  refine ct_call_inv TagInv (gcmGhashFeedLeak acc16 ws80 ct ctLen tmp32)
    ⟨ctLen, _, hctLt, rfl,
      by dsimp only [vals, Arg.val, TagInv] at hm3 ⊢; framecalc using hm3,
      fun m4 hm4 => ⟨by
        dsimp only [vals, Arg.val] at hm4; dsimp only [TagInv]; framecalc using hm4, rfl⟩⟩
    fun () m4 hm4 => ?_
  t_ct_unfold; rw [show ((3#64).toNat % 64 : Nat) = 3 from rfl, bv64_shl3 h8aad, bv64_shl3 h8ct]
  dsimp only [TagInv] at hm4
  obtain ⟨st0, st1, hm6⟩ := store2x64_reg (bswapBits (BitVec.ofNat 64 (8 * aadLen)))
    (bswapBits (BitVec.ofNat 64 (8 * ctLen))) (by decide) (by decide) (by
      framecalc using hm4 : (region tmp32 32 ⋆ (region tag_out16 16 ⋆ region ws80 16 ⋆
        region s0_16 16 ⋆ region acc16 16 ⋆ region aad aadLen ⋆ region ct ctLen ⋆ R)) m4)
  refine ⟨st0, st1, ?_⟩
  have hspT := region_split (a := tmp32) (n1 := 16) (n2 := 16) (by decide)
  rw [show (16#64 : BitVec 64) = 16 from rfl] at hspT
  let m6 := storeMem
    (storeMem m4 i64 tmp32 (bswapBits (BitVec.ofNat 64 (8 * aadLen))))
    i64 (tmp32 + 8) (bswapBits (BitVec.ofNat 64 (8 * ctLen)))
  have hmSt : (region acc16 16 ⋆ region ws80 16 ⋆ region tmp32 16 ⋆ region (tmp32 + 16) 16 ⋆
      (region tag_out16 16 ⋆ region s0_16 16 ⋆ region aad aadLen ⋆ region ct ctLen ⋆ R)) m6 := by
    have hm6' : (region tmp32 32 ⋆ (region tag_out16 16 ⋆ region ws80 16 ⋆ region s0_16 16 ⋆
        region acc16 16 ⋆ region aad aadLen ⋆ region ct ctLen ⋆ R)) m6 := hm6
    rw [show (32 : Nat) = 16 + 16 from rfl, hspT] at hm6'; framecalc using hm6'
  refine ct_call_inv TagInv (gcmGhashStepLeak acc16 ws80 tmp32 (tmp32 + 16))
    ⟨_, by dsimp only [vals, Arg.val]; exact hmSt, fun m7 hm7 => ⟨by
      have hm7' : ((region tmp32 16 ⋆ region (tmp32 + 16) 16) ⋆ (region tag_out16 16 ⋆
          region ws80 16 ⋆ region s0_16 16 ⋆ region acc16 16 ⋆ region aad aadLen ⋆
          region ct ctLen ⋆ R)) m7 := by dsimp only [vals, Arg.val] at hm7; framecalc using hm7
      rw [← hspT] at hm7'; dsimp only [TagInv]; framecalc using hm7', rfl⟩⟩
    fun () m7 hm7 => ?_
  dsimp only [TagInv] at hm7
  obtain ⟨y0, y1, hy0, hy1⟩ := load2x64_reg (by decide) (by decide) (by
    framecalc using hm7 : (region acc16 16 ⋆ (region tag_out16 16 ⋆ region ws80 16 ⋆
      region s0_16 16 ⋆ region tmp32 32 ⋆ region aad aadLen ⋆ region ct ctLen ⋆ R)) m7)
  obtain ⟨s0v, s1v, hs0, hs1⟩ := load2x64_reg (by decide) (by decide) (by
    framecalc using hm7 : (region s0_16 16 ⋆ (region tag_out16 16 ⋆ region ws80 16 ⋆
      region acc16 16 ⋆ region tmp32 32 ⋆ region aad aadLen ⋆ region ct ctLen ⋆ R)) m7)
  obtain ⟨so0, so1, hm9⟩ := store2x64_reg (y0 ^^^ s0v) (y1 ^^^ s1v) (by decide) (by decide) (by
    framecalc using hm7 : (region tag_out16 16 ⋆ (region ws80 16 ⋆ region s0_16 16 ⋆
      region acc16 16 ⋆ region tmp32 32 ⋆ region aad aadLen ⋆ region ct ctLen ⋆ R)) m7)
  t_ct_unfold; refine ⟨y0, hy0, y1, hy1, s0v, hs0, s1v, hs1, so0, so1, ?_⟩
  simpa [gcmTagCoreLeak, acc16, tmp32, s0_16, List.append_assoc] using
    hQ _ (by rw [region80_split]; framecalc using hm9)

/-- 16b. SmoothCT `Func.IsCT` for `$gcm_tag_core`. -/
theorem gcmTagCore_isCT :
    Func.IsCT (Pub := BitVec 64 × BitVec 64 × BitVec 64 × Nat × BitVec 64 × Nat) (Sec := Mem 64)
      aesGcmCtEnv gcmTagCoreFn.body
      (fun (t, w, a, al, c, cl) _ => (t, w, a, BitVec.ofNat 64 al, c, BitVec.ofNat 64 cl, ()))
      (fun _ m => m)
      (fun (t, w, a, al, c, cl) m => al ≤ gcmMaxAadBytes ∧ cl ≤ gcmMaxPtBytes ∧
        ∃ R, (region t 16 ⋆ region w 80 ⋆ region a al ⋆ region c cl ⋆ R) m)
      (fun (t, w, a, al, c, cl) => gcmTagCoreLeak t w a al c cl) := by
  rintro ⟨t, w, a, al, c, cl⟩ m tr₀ ⟨hal, hcl, R, hm⟩
  exact gcmTagCore_ct_sound (t, w, a, BitVec.ofNat 64 al, c, BitVec.ofNat 64 cl, ()) m tr₀ _ _
    ⟨al, cl, R, hal, hcl, rfl, rfl, hm, fun _ _ => rfl⟩

/-- 16c. Two-run noninterference for `$gcm_tag_core`. -/
theorem gcmTagCore_noninterference (tag_out16 ws80 aad : BitVec 64) (aadLen : Nat)
    (ct : BitVec 64) (ctLen : Nat) {m₁ m₂ : Mem 64}
    (hv₁ : aadLen ≤ gcmMaxAadBytes ∧ ctLen ≤ gcmMaxPtBytes ∧ ∃ R, (region tag_out16 16 ⋆
      region ws80 80 ⋆ region aad aadLen ⋆ region ct ctLen ⋆ R) m₁)
    (hv₂ : aadLen ≤ gcmMaxAadBytes ∧ ctLen ≤ gcmMaxPtBytes ∧ ∃ R, (region tag_out16 16 ⋆
      region ws80 80 ⋆ region aad aadLen ⋆ region ct ctLen ⋆ R) m₂) :
    ∃ L : LeakTrace,
      gcmTagCoreFn.body.wpGen ObsSem.ct aesGcmCtEnv
        (tag_out16, ws80, aad, BitVec.ofNat 64 aadLen, ct, BitVec.ofNat 64 ctLen, ()) m₁ []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      gcmTagCoreFn.body.wpGen ObsSem.ct aesGcmCtEnv
        (tag_out16, ws80, aad, BitVec.ofNat 64 aadLen, ct, BitVec.ofNat 64 ctLen, ()) m₂ []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference (pub := (tag_out16, ws80, aad, aadLen, ct, ctLen)) gcmTagCore_isCT hv₁ hv₂

/-- 16d. Conjoined functional + DOIT CT theorem for `$gcm_tag_core`. -/
theorem gcmTagCore_wp_and_ct (tag_out16 ws80 aad ct : BitVec 64)
    (oldTag : List UInt8) (h : GhashBlock) (s0Bs scr48 aadBs ctBs : List UInt8)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hold : oldTag.length = 16) (hs0 : s0Bs.length = 16) (hscr : scr48.length = 48)
    (haadMax : aadBs.length ≤ gcmMaxAadBytes) (hctMax : ctBs.length ≤ gcmMaxPtBytes)
    (hm : (Eq (oldTag.At tag_out16) ⋆ Eq (h.toBytes.At ws80) ⋆ Eq (s0Bs.At (ws80 + 16)) ⋆
      Eq (scr48.At (ws80 + 32)) ⋆ Eq (aadBs.At aad) ⋆ Eq (ctBs.At ct) ⋆ R) m) :
    gcmTagCoreFn.body.wpGen (ObsSem.plain.prod ObsSem.ct)
      ((WpEnvG.ofEnv aesGcmEnv).Prod aesGcmCtEnv)
      (tag_out16, ws80, aad, BitVec.ofNat 64 aadBs.length, ct, BitVec.ofNat 64 ctBs.length, ())
      m ((), [])
      (fun _ m' wt =>
        (∃ scr48' : List UInt8, scr48'.length = 48 ∧
          let y1 := ghashPadded h GhashBlock.zero aadBs
          let y2 := ghashPadded h y1 ctBs
          let y3 := gf128Mul (y2.xor (GhashBlock.ofBytes (gcmLenBlock aadBs.length ctBs.length))) h
          (Eq ((xorBytes y3.toBytes s0Bs).At tag_out16) ⋆ Eq (h.toBytes.At ws80) ⋆
            Eq (s0Bs.At (ws80 + 16)) ⋆ Eq (scr48'.At (ws80 + 32)) ⋆
            Eq (aadBs.At aad) ⋆ Eq (ctBs.At ct) ⋆ R) m') ∧
        wt.2 = gcmTagCoreLeak tag_out16 ws80 aad aadBs.length ct ctBs.length)
      (fun _ _ _ _ _ => False) := by
  have hmReg : (region tag_out16 16 ⋆ region ws80 80 ⋆ region aad aadBs.length ⋆
      region ct ctBs.length ⋆ R) m := by
    have h80 : region ws80 80 =
        (region ws80 16 ⋆ region (ws80 + 16) 16 ⋆ region (ws80 + 32) 48) := by
      have s := region_split (a := ws80) (n1 := 16) (n2 := 64) (by decide)
      have s2 := region_split (a := ws80 + 16) (n1 := 16) (n2 := 48) (by decide)
      rw [show (16 + 48 : Nat) = 64 from rfl, BitVec.add_assoc,
        show (16 : BitVec 64) + 16#64 = 32 from rfl] at s2
      rw [show (16 + 64 : Nat) = 80 from rfl] at s
      rw [s, show (16#64 : BitVec 64) = 16 from rfl, s2, ← sep_assoc]
    have hm1 := eq_At_to_region4 hold (ghashBlock_toBytes_length _) hs0 hscr (by
      framecalc using hm : (Eq (oldTag.At tag_out16) ⋆ Eq (h.toBytes.At ws80) ⋆
        Eq (s0Bs.At (ws80 + 16)) ⋆ Eq (scr48.At (ws80 + 32)) ⋆
        (Eq (aadBs.At aad) ⋆ Eq (ctBs.At ct) ⋆ R)) m)
    have hm2 := eq_At_to_region_sep rfl (by
      framecalc using hm1 : (Eq (aadBs.At aad) ⋆ (region tag_out16 16 ⋆ region ws80 16 ⋆
        region (ws80 + 16) 16 ⋆ region (ws80 + 32) 48 ⋆ Eq (ctBs.At ct) ⋆ R)) m)
    have hm3 := eq_At_to_region_sep rfl (by
      framecalc using hm2 : (Eq (ctBs.At ct) ⋆ (region tag_out16 16 ⋆ region ws80 16 ⋆
        region (ws80 + 16) 16 ⋆ region (ws80 + 32) 48 ⋆ region aad aadBs.length ⋆ R)) m)
    rw [h80]; framecalc using hm3
  exact wp_and_ct_of gcmTagCoreFn_wf
    (gcmTagCoreFn_wp aesGcmEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) _ m _
      (fun _ _ _ _ => False) ⟨oldTag, h, s0Bs, scr48, aadBs, ctBs, R, hold, hs0, hscr,
        haadMax, hctMax, rfl, rfl, hm, fun scr48' _ hl hm' => ⟨scr48', hl, hm'⟩⟩)
    (gcmTagCore_isCT (tag_out16, ws80, aad, aadBs.length, ct, ctBs.length) m []
      ⟨haadMax, hctMax, R, hmReg⟩)

/-! ## 5. Top-Level `aes128_gcm` / `aes256_gcm` Seal & Open CT + `ModuleOkG` (`17..20`) -/

private theorem bv64_ugt_const_iff (a : BitVec 64) {k : Nat} (hk : k < 2 ^ 64) :
    CmpOp.ugt.evalBits a (BitVec.ofNat 64 k) = decide (k < a.toNat) := by
  rw [CmpOp.evalBits, Bool.eq_iff_iff, decide_eq_true_eq, BitVec.ult_iff_toNat_lt,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]

private theorem callExpandKeyK_ct {rs : List Ty} (is256 : Bool) (rk_buf key_ptr : BitVec 64)
    {R : Mem 64 → Prop} {m : Mem 64} {tr : LeakTrace} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace}
    (hm : (region rk_buf (if is256 then aes256GcmRkBytes else aes128GcmRkBytes) ⋆
      region key_ptr (if is256 then 32 else 16) ⋆ R) m)
    (k : Expr Val (ContG LeakTrace) rs)
    (hk : ∀ m', (region rk_buf (if is256 then aes256GcmRkBytes else aes128GcmRkBytes) ⋆
        region key_ptr (if is256 then 32 else 16) ⋆ R) m' →
      wpGen ObsSem.ct aesGcmCtEnv Q X k m' (tr ++
        if is256 then [.call "aes256_expand_key"] ++ aes256ExpandKeyLeak rk_buf key_ptr
        else [.call "aes128_expand_key"] ++ aes128ExpandKeyLeak rk_buf key_ptr)) :
    wpGen ObsSem.ct aesGcmCtEnv Q X (callExpandKeyK is256 rk_buf key_ptr k) m tr := by
  cases is256
  · exact wpGen_ct_call_has (fun _ m' tr' =>
        (region rk_buf aes128GcmRkBytes ⋆ region key_ptr 16 ⋆ R) m' ∧
        tr' = (tr ++ [.call "aes128_expand_key"]) ++ aes128ExpandKeyLeak rk_buf key_ptr)
      ⟨R, hm, fun m' hm' => ⟨hm', rfl⟩⟩
      fun () m' _ ⟨hm', htr'⟩ => by simpa [htr', List.append_assoc] using hk m' hm'
  · exact wpGen_ct_call_has (fun _ m' tr' =>
        (region rk_buf aes256GcmRkBytes ⋆ region key_ptr 32 ⋆ R) m' ∧
        tr' = (tr ++ [.call "aes256_expand_key"]) ++ aes256ExpandKeyLeak rk_buf key_ptr)
      ⟨R, hm, fun m' hm' => ⟨hm', rfl⟩⟩
      fun () m' _ ⟨hm', htr'⟩ => by simpa [htr', List.append_assoc] using hk m' hm'

private theorem gcmInitWsK_ct {rs : List Ty} (iv12 rk_buf j0_ws tag_ws : BitVec 64)
    (midN : Nat) (hge1 : 1 ≤ midN) (hle32 : midN ≤ 32) {R : Mem 64 → Prop} {m : Mem 64}
    {tr : LeakTrace} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    (hm : (region iv12 12 ⋆ region rk_buf (64 * (midN + 2)) ⋆ region j0_ws 144 ⋆
      region tag_ws 80 ⋆ R) m)
    (k : Expr Val (ContG LeakTrace) rs)
    (hk : ∀ m', (region iv12 12 ⋆ region rk_buf (64 * (midN + 2)) ⋆ region j0_ws 144 ⋆
        region tag_ws 80 ⋆ R) m' →
      wpGen ObsSem.ct aesGcmCtEnv Q X k m' (tr ++ gcmInitWsLeak iv12 rk_buf j0_ws tag_ws midN)) :
    wpGen ObsSem.ct aesGcmCtEnv Q X
      (gcmInitWsK iv12 rk_buf j0_ws tag_ws (BitVec.ofNat 64 midN) k) m tr := by
  let in64 := j0_ws + 16; let out64 := j0_ws + 80
  have hmIv : (region iv12 12 ⋆ (region rk_buf (64 * (midN + 2)) ⋆ region j0_ws 144 ⋆
      region tag_ws 80 ⋆ R)) m := by framecalc using hm
  obtain ⟨iv0, hiv0⟩ := load_region_bits (b := 8) (by decide) (off := 0) (by decide) (by decide)
    hmIv
  obtain ⟨iv8, hiv8⟩ := load_region_bits (b := 4) (by decide) (off := 8) (by decide) (by decide)
    hmIv
  simp only [BitVec.add_zero] at hiv0
  have stI (b : Nat) {v : BitVec (8 * b)} {off : Nat} {m' : Mem 64}
      (hb : (Ty.bits (8 * b)).bytes ≤ 2 ^ 64) (hoff : 16 + off + b ≤ 144)
      (h' : (region j0_ws 144 ⋆ (region iv12 12 ⋆ region rk_buf (64 * (midN + 2)) ⋆
        region tag_ws 80 ⋆ R)) m') :=
    store_region_bits (b := b) v hb (off := 16 + off) (by omega) (by decide) h'
  have hmJ : (region j0_ws 144 ⋆ (region iv12 12 ⋆ region rk_buf (64 * (midN + 2)) ⋆
      region tag_ws 80 ⋆ R)) m := by framecalc using hm
  obtain ⟨s0, hm1⟩ := stI 8 (v := 0#64) (off := 0) (by decide) (by decide) hmJ
  obtain ⟨s1, hm2⟩ := stI 8 (v := 0#64) (off := 8) (by decide) (by decide) hm1
  obtain ⟨s2, hm3⟩ := stI 8 (v := iv0) (off := 16) (by decide) (by decide) hm2
  obtain ⟨s3, hm4⟩ := stI 4 (v := iv8) (off := 24) (by decide) (by decide) hm3
  obtain ⟨s4, hm5⟩ := stI 4 (v := 0x01000000#32) (off := 28) (by decide) (by decide) hm4
  obtain ⟨s5, hm6⟩ := stI 8 (v := 0#64) (off := 32) (by decide) (by decide) hm5
  obtain ⟨s6, hm7⟩ := stI 8 (v := 0#64) (off := 40) (by decide) (by decide) hm6
  obtain ⟨s7, hm8⟩ := stI 8 (v := 0#64) (off := 48) (by decide) (by decide) hm7
  obtain ⟨s8, hm9⟩ := stI 8 (v := 0#64) (off := 56) (by decide) (by decide) hm8
  simp only [Nat.add_zero] at s0 s1 s2 s3 s4 s5 s6 s7 s8
  simp only [Nat.add_zero] at hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9
  simp only [← bv64_add_assoc_ofNat] at s1 s2 s3 s4 s5 s6 s7 s8
  simp only [← bv64_add_assoc_ofNat] at hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9
  dsimp only [gcmInitWsK]; t_ct_unfold
  refine ⟨iv0, hiv0, iv8, hiv8, s0, s1, s2, s3, s4, s5, s6, s7, s8, ?_⟩
  refine ct_call_inv (fun m2 => (region iv12 12 ⋆ region rk_buf (64 * (midN + 2)) ⋆
      region j0_ws 144 ⋆ region tag_ws 80 ⋆ R) m2) (aesEncrypt4RoundsLeak out64 rk_buf in64 midN)
    ⟨midN, _, hge1, hle32, rfl,
      by dsimp only [vals, Arg.val]; rw [region144_split j0_ws] at hm9; framecalc using hm9,
      fun m2 hm2 => ⟨by
        dsimp only [vals, Arg.val] at hm2
        rw [region144_split j0_ws]; framecalc using hm2, rfl⟩⟩
    fun () m2 hm2 => ?_
  have hmOut : (region out64 64 ⋆ (region j0_ws 16 ⋆ region in64 64 ⋆ region iv12 12 ⋆
      region rk_buf (64 * (midN + 2)) ⋆ region tag_ws 80 ⋆ R)) m2 := by
    rw [region144_split j0_ws] at hm2; framecalc using hm2
  have ldO := fun off (h : off + 8 ≤ 64) =>
    load_region_bits (b := 8) (by decide) (off := off) h (by decide) hmOut
  obtain ⟨l0, hl0⟩ := ldO 0 (by decide); obtain ⟨l1, hl1⟩ := ldO 8 (by decide)
  obtain ⟨l2, hl2⟩ := ldO 16 (by decide); obtain ⟨l3, hl3⟩ := ldO 24 (by decide)
  simp only [BitVec.add_zero] at hl0
  obtain ⟨t0, t1, hm4⟩ := store2x64_reg l0 l1 (by decide) (by decide) (by
    framecalc using hm2 : (region tag_ws 80 ⋆ (region iv12 12 ⋆ region rk_buf (64 * (midN + 2)) ⋆
      region j0_ws 144 ⋆ R)) m2)
  have stT := fun off v {m'} (h : off + 8 ≤ 80) (hm' : (region tag_ws 80 ⋆
      (region iv12 12 ⋆ region rk_buf (64 * (midN + 2)) ⋆ region j0_ws 144 ⋆ R)) m') =>
    store_region_bits (b := 8) v (by decide) (off := off) h (by decide) hm'
  obtain ⟨t2, hm5⟩ := stT 16 l2 (by decide) hm4; obtain ⟨t3, hm6⟩ := stT 24 l3 (by decide) hm5
  have stJ := fun b off v {m'} hb (h : off + b ≤ 144) (hm' : (region j0_ws 144 ⋆
      (region tag_ws 80 ⋆ region iv12 12 ⋆ region rk_buf (64 * (midN + 2)) ⋆ R)) m') =>
    store_region_bits (b := b) v hb (off := off) h (by decide) hm'
  have hm6Perm := (fun {m'} (hm' : (region tag_ws 80 ⋆ (region iv12 12 ⋆
      region rk_buf (64 * (midN + 2)) ⋆ region j0_ws 144 ⋆ R)) m') => by
    change (region j0_ws 144 ⋆ (region tag_ws 80 ⋆ region iv12 12 ⋆
      region rk_buf (64 * (midN + 2)) ⋆ R)) m'
    framecalc using hm') hm6
  obtain ⟨j0, hm7⟩ := stJ 8 0 iv0 (by decide) (by decide) hm6Perm
  simp only [BitVec.add_zero] at j0 hm7
  obtain ⟨j1, hm8⟩ := stJ 4 8 iv8 (by decide) (by decide) hm7
  obtain ⟨j2, hm9⟩ := stJ 4 12 0x02000000#32 (by decide) (by decide) hm8
  t_ct_unfold; refine ⟨l0, hl0, l1, hl1, l2, hl2, l3, hl3, t0, t1, t2, t3, j0, j1, j2, ?_⟩
  simpa [gcmInitWsLeak, in64, out64, List.append_assoc] using hk _ (by framecalc using hm9)

private theorem aesGcmSeal_split_out (is256 : Bool) (out_ws : BitVec 64) (ptLen : Nat)
    (hfit : ptLen + 16 + (if is256 then aes256GcmWorkBytes else aes128GcmWorkBytes) ≤ 2 ^ 64) :
    let rkBytes := if is256 then aes256GcmRkBytes else aes128GcmRkBytes
    let workBytes := if is256 then aes256GcmWorkBytes else aes128GcmWorkBytes
    let j0_ws := out_ws + BitVec.ofNat 64 ptLen + 16 + BitVec.ofNat 64 rkBytes
    region out_ws (ptLen + 16 + workBytes) =
      (region out_ws ptLen ⋆ region (out_ws + BitVec.ofNat 64 ptLen) 16 ⋆
        region (out_ws + BitVec.ofNat 64 ptLen + 16) rkBytes ⋆
        region j0_ws 144 ⋆ region (j0_ws + 144) 80) := by
  dsimp only; cases is256
  · simp only [Bool.false_eq_true, ite_false,
      aes128GcmRkBytes, aes128GcmWorkBytes] at hfit ⊢
    rw [show ptLen + 16 + 928 = ptLen + (16 + 928) by omega,
      region_split (a := out_ws) (n1 := ptLen) (n2 := 16 + 928) (by omega),
      region_split (a := out_ws + BitVec.ofNat 64 ptLen) (n1 := 16) (n2 := 928) (by decide),
      show (928 : Nat) = 704 + (144 + 80) from rfl,
      region_split (a := out_ws + BitVec.ofNat 64 ptLen + 16#64) (n1 := 704)
        (n2 := 144 + 80) (by decide),
      region_split (a := out_ws + BitVec.ofNat 64 ptLen + 16#64 + 704#64) (n1 := 144) (n2 := 80)
        (by decide),
      show (16#64 : BitVec 64) = 16 from rfl, show (704#64 : BitVec 64) = 704 from rfl,
      show (144#64 : BitVec 64) = 144 from rfl]
    ac_rfl
  · simp only [ite_true, aes256GcmRkBytes, aes256GcmWorkBytes] at hfit ⊢
    rw [show ptLen + 16 + 1184 = ptLen + (16 + 1184) by omega,
      region_split (a := out_ws) (n1 := ptLen) (n2 := 16 + 1184) (by omega),
      region_split (a := out_ws + BitVec.ofNat 64 ptLen) (n1 := 16) (n2 := 1184) (by decide),
      show (1184 : Nat) = 960 + (144 + 80) from rfl,
      region_split (a := out_ws + BitVec.ofNat 64 ptLen + 16#64) (n1 := 960)
        (n2 := 144 + 80) (by decide),
      region_split (a := out_ws + BitVec.ofNat 64 ptLen + 16#64 + 960#64) (n1 := 144) (n2 := 80)
        (by decide),
      show (16#64 : BitVec 64) = 16 from rfl, show (960#64 : BitVec 64) = 960 from rfl,
      show (144#64 : BitVec 64) = 144 from rfl]
    ac_rfl

private theorem aesGcmSeal_ws_merge (is256 : Bool) (ws : BitVec 64) :
    let rkBytes := if is256 then aes256GcmRkBytes else aes128GcmRkBytes
    let workBytes := if is256 then aes256GcmWorkBytes else aes128GcmWorkBytes
    (region ws rkBytes ⋆ region (ws + BitVec.ofNat 64 rkBytes) 144 ⋆
      region (ws + BitVec.ofNat 64 rkBytes + 144) 80) = region ws workBytes := by
  dsimp only; cases is256
  · simp only [Bool.false_eq_true, ite_false, aes128GcmRkBytes, aes128GcmWorkBytes]
    rw [show (928 : Nat) = 704 + (144 + 80) from rfl,
      region_split (a := ws) (n1 := 704) (n2 := 144 + 80) (by decide),
      region_split (a := ws + 704#64) (n1 := 144) (n2 := 80) (by decide),
      show (704#64 : BitVec 64) = 704 from rfl, show (144#64 : BitVec 64) = 144 from rfl]
    ac_rfl
  · simp only [ite_true, aes256GcmRkBytes, aes256GcmWorkBytes]
    rw [show (1184 : Nat) = 960 + (144 + 80) from rfl,
      region_split (a := ws) (n1 := 960) (n2 := 144 + 80) (by decide),
      region_split (a := ws + 960#64) (n1 := 144) (n2 := 80) (by decide),
      show (960#64 : BitVec 64) = 960 from rfl, show (144#64 : BitVec 64) = 144 from rfl]
    ac_rfl

private theorem aesGcmSeal_ct_sound_aux (is256 : Bool) :
    ∀ args m tr Q X, aesGcmSealCtSpec is256 args m tr Q X →
      Func.wpGen ObsSem.ct aesGcmCtEnv (aesGcmSealBody is256) args m tr Q X := by
  rintro ⟨out_ws, key_iv, aad, aad_len, pt, pt_len, ⟨⟩⟩ m tr₀ Q X hPre
  dsimp only [Func.wpGen, aesGcmSealBody]; t_ct_unfold
  rw [bv64_ugt_const_iff aad_len (by unfold gcmMaxAadBytes; decide),
    bv64_ugt_const_iff pt_len (by unfold gcmMaxPtBytes; decide)]
  rcases hPre with ⟨hbad, hQ⟩ | ⟨aadLen, ptLen, R, haadMax, hptMax, rfl, rfl, hm, hQ⟩
  · refine ⟨fun ha => ?_, fun ha0 => ?_⟩
    · have hlt : gcmMaxAadBytes < aad_len.toNat := of_decide_eq_true ha
      simpa [aesGcmSealLeakAux, hlt, List.append_assoc] using hQ 0#64
    · have hnlt : ¬ gcmMaxAadBytes < aad_len.toNat := of_decide_eq_false ha0
      have hplt : gcmMaxPtBytes < pt_len.toNat := by omega
      have hdec : decide (gcmMaxPtBytes < pt_len.toNat) = true := decide_eq_true hplt
      rw [hdec]; refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
      simpa [aesGcmSealLeakAux, hnlt, hplt, List.append_assoc] using hQ 0#64
  · have haadLt : aadLen < 2 ^ 64 := by unfold gcmMaxAadBytes at haadMax; omega
    have hptLt : ptLen < 2 ^ 64 := by unfold gcmMaxPtBytes at hptMax; omega
    have haadN : ¬ gcmMaxAadBytes < aadLen := by omega
    have hptN : ¬ gcmMaxPtBytes < ptLen := by omega
    have haadF : decide (gcmMaxAadBytes < (BitVec.ofNat 64 aadLen).toNat) = false := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt haadLt]; exact decide_eq_false haadN
    have hptF : decide (gcmMaxPtBytes < (BitVec.ofNat 64 ptLen).toNat) = false := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hptLt]; exact decide_eq_false hptN
    rw [haadF]; refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    rw [hptF]; refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    let tag_p := out_ws + BitVec.ofNat 64 ptLen
    let ws := tag_p + 16
    let rkBytes := if is256 then aes256GcmRkBytes else aes128GcmRkBytes
    let workBytes := if is256 then aes256GcmWorkBytes else aes128GcmWorkBytes
    let keyBytes := if is256 then 32 else 16
    let midN := if is256 then 13 else 9
    let j0_ws := ws + BitVec.ofNat 64 rkBytes
    let tag_ws := j0_ws + 144
    let iv12 := key_iv + (if is256 then 32#64 else 16#64)
    have hrkEq : 64 * (midN + 2) = rkBytes := by cases is256 <;> rfl
    have hiv12Eq : region key_iv (keyBytes + 12) = (region key_iv keyBytes ⋆ region iv12 12) := by
      cases is256 <;> exact region_split (by decide)
    have hfit :
        ptLen + 16 + (if is256 then aes256GcmWorkBytes else aes128GcmWorkBytes) ≤ 2 ^ 64 := by
      unfold gcmMaxPtBytes at hptMax
      cases is256 <;> simp only [Bool.false_eq_true, ite_true, ite_false,
        aes128GcmWorkBytes, aes256GcmWorkBytes] <;> omega
    have hm1 : (region out_ws ptLen ⋆ region tag_p 16 ⋆ region ws rkBytes ⋆ region j0_ws 144 ⋆
        region tag_ws 80 ⋆ region key_iv keyBytes ⋆ region iv12 12 ⋆ region aad aadLen ⋆
        region pt ptLen ⋆ R) m := by
      rw [aesGcmSeal_split_out is256 out_ws ptLen hfit, hiv12Eq] at hm
      cases is256 <;> framecalc using hm
    refine callExpandKeyK_ct is256 ws key_iv (by framecalc using hm1) _ fun m2 hm2 => ?_
    have hmidEq : (if is256 then (13#64 : BitVec 64) else 9#64) = BitVec.ofNat 64 midN := by
      cases is256 <;> rfl
    rw [hmidEq, show (16#64 : BitVec 64) = 16 from rfl, show (144#64 : BitVec 64) = 144 from rfl]
    refine gcmInitWsK_ct iv12 ws j0_ws tag_ws midN (by cases is256 <;> decide)
      (by cases is256 <;> decide) (by rw [hrkEq]; framecalc using hm2) _ fun m3 hm3 => ?_
    t_ct_unfold
    let trPre := tr₀ ++ [.branch false, .branch false] ++
      (if is256 then [.call "aes256_expand_key"] ++ aes256ExpandKeyLeak ws key_iv
       else [.call "aes128_expand_key"] ++ aes128ExpandKeyLeak ws key_iv) ++
      gcmInitWsLeak iv12 ws j0_ws tag_ws midN
    let SealInv := fun m' : Mem 64 =>
      (region out_ws ptLen ⋆ region tag_p 16 ⋆ region ws rkBytes ⋆ region j0_ws 144 ⋆
        region tag_ws 80 ⋆ region key_iv keyBytes ⋆ region iv12 12 ⋆ region aad aadLen ⋆
        region pt ptLen ⋆ R) m'
    refine ct_call_inv SealInv (gcmGctrCoreLeak out_ws pt ptLen ws j0_ws midN)
      ⟨ptLen, midN, _, hptLt, by cases is256 <;> decide, by cases is256 <;> decide, rfl, rfl,
        by dsimp only [vals, Arg.val]; rw [hrkEq]; framecalc using hm3,
        fun m4 hm4 => ⟨by
          dsimp only [vals, Arg.val] at hm4; rw [hrkEq] at hm4
          dsimp only [SealInv]; framecalc using hm4, rfl⟩⟩
      fun () m4 hm4 => ?_
    refine ct_call_inv SealInv (gcmTagCoreLeak tag_p tag_ws aad aadLen out_ws ptLen)
      ⟨aadLen, ptLen, _, haadMax, hptMax, rfl, rfl,
        by dsimp only [vals, Arg.val, SealInv] at hm4 ⊢; framecalc using hm4,
        fun m5 hm5 => ⟨by
          dsimp only [vals, Arg.val] at hm5; dsimp only [SealInv]; framecalc using hm5, rfl⟩⟩
      fun () m5 hm5 => ?_
    have hwbEq : BitVec.ofNat 64 (if is256 then aes256GcmWorkBytes else aes128GcmWorkBytes) =
        BitVec.ofNat 64 workBytes := by cases is256 <;> rfl
    rw [hwbEq]
    have hmZ5 : (region ws workBytes ⋆ (region out_ws ptLen ⋆ region tag_p 16 ⋆
        region key_iv keyBytes ⋆ region iv12 12 ⋆ region aad aadLen ⋆ region pt ptLen ⋆ R)) m5 := by
      dsimp only [SealInv] at hm5; rw [← aesGcmSeal_ws_merge is256 ws]; framecalc using hm5
    refine ct_call_inv (fun m6 => (region out_ws (ptLen + 16 + workBytes) ⋆
        region key_iv (keyBytes + 12) ⋆ region aad aadLen ⋆ region pt ptLen ⋆ R) m6)
      (gcmMemzeroLeak ws workBytes)
      ⟨workBytes, _, by cases is256 <;> simp [workBytes, aes128GcmWorkBytes, aes256GcmWorkBytes] <;>
          decide, rfl, by dsimp only [vals, Arg.val]; exact hmZ5, fun m6 hm6 => ⟨by
          dsimp only [vals, Arg.val] at hm6
          rw [show (out_ws + BitVec.ofNat 64 ptLen + 16#64) = ws from rfl,
            ← aesGcmSeal_ws_merge is256 ws] at hm6
          rw [aesGcmSeal_split_out is256 out_ws ptLen hfit, hiv12Eq]
          cases is256 <;> framecalc using hm6, rfl⟩⟩
      fun () m6 hm6 => by
        cases is256 <;>
          (have h1 := hQ 1#64 m6 (by simpa [workBytes, keyBytes] using hm6)
           simp [aesGcmSealLeakAux, haadN, hptN, List.append_assoc] at h1
           simp [tag_p, ws, rkBytes, workBytes, midN, j0_ws, tag_ws, iv12, List.append_assoc]
           exact h1)

/-- 17a. CT soundness of `$aes128_gcm_seal`. -/
theorem aes128GcmSeal_ct_sound :
    ∀ args m tr Q X, aesGcmCtEnv.call "aes128_gcm_seal" [i64, i64, i64, i64, i64, i64] [i64]
      args m tr Q X → Func.wpGen ObsSem.ct aesGcmCtEnv aes128GcmSealFn.body args m tr Q X :=
  aesGcmSeal_ct_sound_aux false

/-- 17b. SmoothCT `Func.IsCT` for `$aes128_gcm_seal`. -/
theorem aes128GcmSeal_isCT :
    Func.IsCT (Pub := AesGcmSealPub) (Sec := Mem 64)
      aesGcmCtEnv aes128GcmSealFn.body
      (fun p _ => (p.out_ws, p.key_iv, p.aad, BitVec.ofNat 64 p.aadLen, p.pt,
        BitVec.ofNat 64 p.ptLen, ()))
      (fun _ m => m)
      (fun p m => p.aadLen ≤ gcmMaxAadBytes ∧ p.ptLen ≤ gcmMaxPtBytes ∧
        ∃ R, (region p.out_ws (p.ptLen + 16 + aes128GcmWorkBytes) ⋆ region p.key_iv 28 ⋆
          region p.aad p.aadLen ⋆ region p.pt p.ptLen ⋆ R) m)
      (aesGcmSealLeak false) := fun p m tr₀ ⟨ha, hp, R, hm⟩ =>
  aes128GcmSeal_ct_sound _ m tr₀ _ _
    (Or.inr ⟨p.aadLen, p.ptLen, R, ha, hp, rfl, rfl, hm, fun _ _ _ => rfl⟩)

/-- 17c. Two-run noninterference for `$aes128_gcm_seal`. -/
theorem aes128GcmSeal_noninterference (p : AesGcmSealPub) {m₁ m₂ : Mem 64}
    (hv₁ : p.aadLen ≤ gcmMaxAadBytes ∧ p.ptLen ≤ gcmMaxPtBytes ∧
      ∃ R, (region p.out_ws (p.ptLen + 16 + aes128GcmWorkBytes) ⋆ region p.key_iv 28 ⋆
        region p.aad p.aadLen ⋆ region p.pt p.ptLen ⋆ R) m₁)
    (hv₂ : p.aadLen ≤ gcmMaxAadBytes ∧ p.ptLen ≤ gcmMaxPtBytes ∧
      ∃ R, (region p.out_ws (p.ptLen + 16 + aes128GcmWorkBytes) ⋆ region p.key_iv 28 ⋆
        region p.aad p.aadLen ⋆ region p.pt p.ptLen ⋆ R) m₂) :
    ∃ L, aes128GcmSealFn.body.wpGen ObsSem.ct aesGcmCtEnv (p.out_ws, p.key_iv, p.aad,
        BitVec.ofNat 64 p.aadLen, p.pt, BitVec.ofNat 64 p.ptLen, ()) m₁ []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      aes128GcmSealFn.body.wpGen ObsSem.ct aesGcmCtEnv (p.out_ws, p.key_iv, p.aad,
        BitVec.ofNat 64 p.aadLen, p.pt, BitVec.ofNat 64 p.ptLen, ()) m₂ []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference (pub := p) aes128GcmSeal_isCT hv₁ hv₂

/-- 19a. CT soundness of `$aes256_gcm_seal`. -/
theorem aes256GcmSeal_ct_sound :
    ∀ args m tr Q X, aesGcmCtEnv.call "aes256_gcm_seal" [i64, i64, i64, i64, i64, i64] [i64]
      args m tr Q X → Func.wpGen ObsSem.ct aesGcmCtEnv aes256GcmSealFn.body args m tr Q X :=
  aesGcmSeal_ct_sound_aux true

/-- 19b. SmoothCT `Func.IsCT` for `$aes256_gcm_seal`. -/
theorem aes256GcmSeal_isCT :
    Func.IsCT (Pub := AesGcmSealPub) (Sec := Mem 64)
      aesGcmCtEnv aes256GcmSealFn.body
      (fun p _ => (p.out_ws, p.key_iv, p.aad, BitVec.ofNat 64 p.aadLen, p.pt,
        BitVec.ofNat 64 p.ptLen, ()))
      (fun _ m => m)
      (fun p m => p.aadLen ≤ gcmMaxAadBytes ∧ p.ptLen ≤ gcmMaxPtBytes ∧
        ∃ R, (region p.out_ws (p.ptLen + 16 + aes256GcmWorkBytes) ⋆ region p.key_iv 44 ⋆
          region p.aad p.aadLen ⋆ region p.pt p.ptLen ⋆ R) m)
      (aesGcmSealLeak true) := fun p m tr₀ ⟨ha, hp, R, hm⟩ =>
  aes256GcmSeal_ct_sound _ m tr₀ _ _
    (Or.inr ⟨p.aadLen, p.ptLen, R, ha, hp, rfl, rfl, hm, fun _ _ _ => rfl⟩)

/-- 19c. Two-run noninterference for `$aes256_gcm_seal`. -/
theorem aes256GcmSeal_noninterference (p : AesGcmSealPub) {m₁ m₂ : Mem 64}
    (hv₁ : p.aadLen ≤ gcmMaxAadBytes ∧ p.ptLen ≤ gcmMaxPtBytes ∧
      ∃ R, (region p.out_ws (p.ptLen + 16 + aes256GcmWorkBytes) ⋆ region p.key_iv 44 ⋆
        region p.aad p.aadLen ⋆ region p.pt p.ptLen ⋆ R) m₁)
    (hv₂ : p.aadLen ≤ gcmMaxAadBytes ∧ p.ptLen ≤ gcmMaxPtBytes ∧
      ∃ R, (region p.out_ws (p.ptLen + 16 + aes256GcmWorkBytes) ⋆ region p.key_iv 44 ⋆
        region p.aad p.aadLen ⋆ region p.pt p.ptLen ⋆ R) m₂) :
    ∃ L, aes256GcmSealFn.body.wpGen ObsSem.ct aesGcmCtEnv (p.out_ws, p.key_iv, p.aad,
        BitVec.ofNat 64 p.aadLen, p.pt, BitVec.ofNat 64 p.ptLen, ()) m₁ []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      aes256GcmSealFn.body.wpGen ObsSem.ct aesGcmCtEnv (p.out_ws, p.key_iv, p.aad,
        BitVec.ofNat 64 p.aadLen, p.pt, BitVec.ofNat 64 p.ptLen, ()) m₂ []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference (pub := p) aes256GcmSeal_isCT hv₁ hv₂

private theorem aesGcmOpen_split_out (is256 : Bool) (out_ws : BitVec 64) (ctLen : Nat)
    (hfit : ctLen + (if is256 then aes256GcmOpenWorkBytes else aes128GcmOpenWorkBytes) ≤ 2 ^ 64) :
    let rkBytes := if is256 then aes256GcmRkBytes else aes128GcmRkBytes
    let openWorkBytes := if is256 then aes256GcmOpenWorkBytes else aes128GcmOpenWorkBytes
    let j0_ws := out_ws + BitVec.ofNat 64 ctLen + 16 + BitVec.ofNat 64 rkBytes
    region out_ws (ctLen + openWorkBytes) =
      (region out_ws ctLen ⋆ region (out_ws + BitVec.ofNat 64 ctLen) 16 ⋆
        region (out_ws + BitVec.ofNat 64 ctLen + 16) rkBytes ⋆
        region j0_ws 144 ⋆ region (j0_ws + 144) 80) := by
  dsimp only; cases is256
  · simp only [Bool.false_eq_true, ite_false, aes128GcmOpenWorkBytes] at hfit ⊢
    simpa [aes128GcmWorkBytes] using aesGcmSeal_split_out false out_ws ctLen
      (by simp only [Bool.false_eq_true, ite_false, aes128GcmWorkBytes]; omega)
  · simp only [ite_true, aes256GcmOpenWorkBytes] at hfit ⊢
    simpa [aes256GcmWorkBytes] using aesGcmSeal_split_out true out_ws ctLen
      (by simp only [ite_true, aes256GcmWorkBytes]; omega)

private theorem aesGcmOpen_ws_merge (is256 : Bool) (ws : BitVec 64) :
    let rkBytes := if is256 then aes256GcmRkBytes else aes128GcmRkBytes
    let openWorkBytes := if is256 then aes256GcmOpenWorkBytes else aes128GcmOpenWorkBytes
    (region ws 16 ⋆ region (ws + 16) rkBytes ⋆ region (ws + 16 + BitVec.ofNat 64 rkBytes) 144 ⋆
      region (ws + 16 + BitVec.ofNat 64 rkBytes + 144) 80) = region ws openWorkBytes := by
  dsimp only; cases is256
  · simp only [Bool.false_eq_true, ite_false, aes128GcmRkBytes, aes128GcmOpenWorkBytes]
    have hm := aesGcmSeal_ws_merge false (ws + 16)
    simp only [Bool.false_eq_true, ite_false, aes128GcmRkBytes, aes128GcmWorkBytes] at hm
    rw [show (944 : Nat) = 16 + 928 from rfl,
      region_split (a := ws) (n1 := 16) (n2 := 928) (by decide),
      show (16#64 : BitVec 64) = 16 from rfl, ← hm]
    ac_rfl
  · simp only [ite_true, aes256GcmRkBytes, aes256GcmOpenWorkBytes]
    have hm := aesGcmSeal_ws_merge true (ws + 16)
    simp only [ite_true, aes256GcmRkBytes, aes256GcmWorkBytes] at hm
    rw [show (1200 : Nat) = 16 + 1184 from rfl,
      region_split (a := ws) (n1 := 16) (n2 := 1184) (by decide),
      show (16#64 : BitVec 64) = 16 from rfl, ← hm]
    ac_rfl

private theorem aesGcmOpen_ct_sound_aux (is256 : Bool) :
    ∀ args m tr Q X, aesGcmOpenCtSpec is256 args m tr Q X →
      Func.wpGen ObsSem.ct aesGcmCtEnv (aesGcmOpenBody is256) args m tr Q X := by
  rintro ⟨out_ws, key_iv, aad, aad_len, ct_tag, ct_tag_len, ⟨⟩⟩ m tr₀ Q X hPre
  dsimp only [Func.wpGen, aesGcmOpenBody]; t_ct_unfold
  rw [show CmpOp.ult.evalBits ct_tag_len 16#64 = decide (ct_tag_len.toNat < 16) by
    rw [CmpOp.evalBits, Bool.eq_iff_iff, decide_eq_true_eq, BitVec.ult_iff_toNat_lt]; rfl]
  rcases hPre with ⟨hbad, hQ⟩ | ⟨aadLen, ctLen, R, haadMax, hctMax, rfl, rfl, hm, hQ⟩
  · refine ⟨fun hts => ?_, fun hts0 => ?_⟩
    · have hlt : ct_tag_len.toNat < 16 := of_decide_eq_true hts
      simpa [aesGcmOpenLeakAux, hlt, List.append_assoc] using hQ 0#64
    · have hge16 : 16 ≤ ct_tag_len.toNat := Nat.le_of_not_lt (of_decide_eq_false hts0)
      have hsubNat : (ct_tag_len - 16#64).toNat = ct_tag_len.toNat - 16 := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hge16), BitVec.toNat_ofNat]
      rw [bv64_ugt_const_iff aad_len (by unfold gcmMaxAadBytes; decide),
        bv64_ugt_const_iff (ct_tag_len - 16#64) (by unfold gcmMaxPtBytes; decide), hsubNat]
      refine ⟨fun ha => ?_, fun ha0 => ?_⟩
      · have hltA : gcmMaxAadBytes < aad_len.toNat := of_decide_eq_true ha
        simpa [aesGcmOpenLeakAux, show ¬ct_tag_len.toNat < 16 by omega, hltA, List.append_assoc]
          using hQ 0#64
      · have hnltA : ¬ gcmMaxAadBytes < aad_len.toNat := of_decide_eq_false ha0
        have hltC : gcmMaxPtBytes < ct_tag_len.toNat - 16 := by omega
        rw [decide_eq_true hltC]; refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
        simpa [aesGcmOpenLeakAux, show ¬ct_tag_len.toNat < 16 by omega, hnltA, hltC,
          List.append_assoc] using hQ 0#64
  · have haadLt : aadLen < 2 ^ 64 := by unfold gcmMaxAadBytes at haadMax; omega
    have hctLt : ctLen + 16 < 2 ^ 64 := by unfold gcmMaxPtBytes at hctMax; omega
    have htsF : decide ((BitVec.ofNat 64 (ctLen + 16)).toNat < 16) = false := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hctLt]; exact decide_eq_false (by omega)
    rw [htsF]; refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    rw [show BitVec.ofNat 64 (ctLen + 16) - 16#64 = BitVec.ofNat 64 ctLen by
        simpa using bv64_sub_ofNat (a := ctLen + 16) (b := 16) (by omega) hctLt,
      bv64_ugt_const_iff (BitVec.ofNat 64 aadLen) (by unfold gcmMaxAadBytes; decide),
      bv64_ugt_const_iff (BitVec.ofNat 64 ctLen) (by unfold gcmMaxPtBytes; decide),
      show decide (gcmMaxAadBytes < (BitVec.ofNat 64 aadLen).toNat) = false by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt haadLt]; exact decide_eq_false (by omega)]
    refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    rw [show decide (gcmMaxPtBytes < (BitVec.ofNat 64 ctLen).toNat) = false by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact decide_eq_false (by omega)]
    refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    let tag_in := ct_tag + BitVec.ofNat 64 ctLen
    let ws := out_ws + BitVec.ofNat 64 ctLen
    let rk_buf := ws + 16
    let rkBytes := if is256 then aes256GcmRkBytes else aes128GcmRkBytes
    let openWorkBytes := if is256 then aes256GcmOpenWorkBytes else aes128GcmOpenWorkBytes
    let keyBytes := if is256 then 32 else 16
    let midN := if is256 then 13 else 9
    let j0_ws := rk_buf + BitVec.ofNat 64 rkBytes
    let tag_ws := j0_ws + 144
    let iv12 := key_iv + (if is256 then 32#64 else 16#64)
    have hrkEq : 64 * (midN + 2) = rkBytes := by cases is256 <;> rfl
    have hiv12Eq : region key_iv (keyBytes + 12) = (region key_iv keyBytes ⋆ region iv12 12) := by
      cases is256 <;> exact region_split (by decide)
    have hct16Eq : region ct_tag (ctLen + 16) = (region ct_tag ctLen ⋆ region tag_in 16) :=
      region_split (by omega)
    have hfit :
        ctLen + (if is256 then aes256GcmOpenWorkBytes else aes128GcmOpenWorkBytes) ≤ 2 ^ 64 := by
      unfold gcmMaxPtBytes at hctMax
      cases is256 <;> simp only [Bool.false_eq_true, ite_true, ite_false,
        aes128GcmOpenWorkBytes, aes256GcmOpenWorkBytes] <;> omega
    have hm1 : (region out_ws ctLen ⋆ region ws 16 ⋆ region rk_buf rkBytes ⋆ region j0_ws 144 ⋆
        region tag_ws 80 ⋆ region key_iv keyBytes ⋆ region iv12 12 ⋆ region aad aadLen ⋆
        region ct_tag ctLen ⋆ region tag_in 16 ⋆ R) m := by
      rw [aesGcmOpen_split_out is256 out_ws ctLen hfit, hiv12Eq, hct16Eq] at hm
      cases is256 <;> framecalc using hm
    refine callExpandKeyK_ct is256 rk_buf key_iv (by framecalc using hm1) _ fun m2 hm2 => ?_
    have hmidEq : (if is256 then (13#64 : BitVec 64) else 9#64) = BitVec.ofNat 64 midN := by
      cases is256 <;> rfl
    rw [hmidEq, show (144#64 : BitVec 64) = 144 from rfl]
    refine gcmInitWsK_ct iv12 rk_buf j0_ws tag_ws midN (by cases is256 <;> decide)
      (by cases is256 <;> decide) (by rw [hrkEq]; framecalc using hm2) _ fun m3 hm3 => ?_
    let trPre := tr₀ ++ [.branch false, .branch false, .branch false] ++
      (if is256 then [.call "aes256_expand_key"] ++ aes256ExpandKeyLeak rk_buf key_iv
       else [.call "aes128_expand_key"] ++ aes128ExpandKeyLeak rk_buf key_iv) ++
      gcmInitWsLeak iv12 rk_buf j0_ws tag_ws midN
    let OpenInv := fun m' : Mem 64 =>
      (region out_ws ctLen ⋆ region ws 16 ⋆ region rk_buf rkBytes ⋆ region j0_ws 144 ⋆
        region tag_ws 80 ⋆ region key_iv keyBytes ⋆ region iv12 12 ⋆ region aad aadLen ⋆
        region ct_tag ctLen ⋆ region tag_in 16 ⋆ R) m'
    refine ct_call_inv OpenInv (gcmTagCoreLeak ws tag_ws aad aadLen ct_tag ctLen)
      ⟨aadLen, ctLen, _, haadMax, hctMax, rfl, rfl,
        by dsimp only [vals, Arg.val]; framecalc using hm3,
        fun m4 hm4 => ⟨by
          dsimp only [vals, Arg.val] at hm4; dsimp only [OpenInv]; framecalc using hm4, rfl⟩⟩
      fun () m4 hm4 => ?_
    refine ct_call_inv OpenInv (gcmCtEq16Leak tag_in ws)
      ⟨_, by dsimp only [vals, Arg.val, OpenInv] at hm4 ⊢; framecalc using hm4,
        fun _ m5 hm5 => ⟨by
          dsimp only [vals, Arg.val] at hm5; dsimp only [OpenInv]; framecalc using hm5, rfl⟩⟩
      fun ⟨ok, ⟨⟩⟩ m5 hm5 => ?_
    t_ct_unfold
    refine ct_call_inv OpenInv (gcmGctrCoreLeak out_ws ct_tag ctLen rk_buf j0_ws midN)
      ⟨ctLen, midN, _, by omega, by cases is256 <;> decide, by cases is256 <;> decide, rfl, rfl,
        by dsimp only [vals, Arg.val, OpenInv] at hm5 ⊢; rw [hrkEq]; framecalc using hm5,
        fun m6 hm6 => ⟨by
          dsimp only [vals, Arg.val] at hm6; rw [hrkEq] at hm6
          dsimp only [OpenInv]; framecalc using hm6, rfl⟩⟩
      fun () m6 hm6 => ?_
    t_ct_unfold
    refine ct_call_inv OpenInv (gcmCtMaskBytesLeak out_ws ctLen)
      ⟨ctLen, _, by omega, rfl,
        by dsimp only [vals, Arg.val, OpenInv] at hm6 ⊢; framecalc using hm6,
        fun m7 hm7 => ⟨by
          dsimp only [vals, Arg.val] at hm7; dsimp only [OpenInv]; framecalc using hm7, rfl⟩⟩
      fun () m7 hm7 => ?_
    have howbEq : BitVec.ofNat 64 (if is256 then aes256GcmOpenWorkBytes
        else aes128GcmOpenWorkBytes) = BitVec.ofNat 64 openWorkBytes := by cases is256 <;> rfl
    rw [howbEq]
    have hmZ7 : (region ws openWorkBytes ⋆ (region out_ws ctLen ⋆ region key_iv keyBytes ⋆
        region iv12 12 ⋆ region aad aadLen ⋆ region ct_tag ctLen ⋆ region tag_in 16 ⋆ R)) m7 := by
      dsimp only [OpenInv] at hm7; rw [← aesGcmOpen_ws_merge is256 ws]; framecalc using hm7
    refine ct_call_inv (fun m8 => (region out_ws (ctLen + openWorkBytes) ⋆
        region key_iv (keyBytes + 12) ⋆ region aad aadLen ⋆ region ct_tag (ctLen + 16) ⋆ R) m8)
      (gcmMemzeroLeak ws openWorkBytes)
      ⟨openWorkBytes, _, by cases is256 <;> simp [openWorkBytes, aes128GcmOpenWorkBytes,
          aes256GcmOpenWorkBytes] <;> decide, rfl, by dsimp only [vals, Arg.val]; exact hmZ7,
        fun m8 hm8 => ⟨by
          dsimp only [vals, Arg.val] at hm8
          rw [← aesGcmOpen_ws_merge is256 ws] at hm8
          rw [aesGcmOpen_split_out is256 out_ws ctLen hfit, hiv12Eq, hct16Eq]
          cases is256 <;> framecalc using hm8, rfl⟩⟩
      fun () m8 hm8 => ?_
    have hnot16 : ¬ ctLen + 16 < 16 := by omega
    have haadN : ¬ gcmMaxAadBytes < aadLen := by omega
    have hctN : ¬ gcmMaxPtBytes < ctLen := by omega
    cases is256 <;>
      (have h1 := hQ ok m8 (by simpa [openWorkBytes, keyBytes] using hm8)
       simp [aesGcmOpenLeakAux, hnot16, haadN, hctN, List.append_assoc] at h1
       simp [tag_in, ws, rk_buf, rkBytes, openWorkBytes, midN, j0_ws, tag_ws, iv12,
         List.append_assoc]
       exact h1)

/-- 18a. CT soundness of `$aes128_gcm_open`. -/
theorem aes128GcmOpen_ct_sound :
    ∀ args m tr Q X, aesGcmCtEnv.call "aes128_gcm_open" [i64, i64, i64, i64, i64, i64] [i64]
      args m tr Q X → Func.wpGen ObsSem.ct aesGcmCtEnv aes128GcmOpenFn.body args m tr Q X :=
  aesGcmOpen_ct_sound_aux false

/-- 18b. SmoothCT `Func.IsCT` for `$aes128_gcm_open`: trace independent of key, IV, AAD, CT,
and tag-verification outcome! -/
theorem aes128GcmOpen_isCT :
    Func.IsCT (Pub := AesGcmOpenPub) (Sec := Mem 64)
      aesGcmCtEnv aes128GcmOpenFn.body
      (fun p _ => (p.out_ws, p.key_iv, p.aad, BitVec.ofNat 64 p.aadLen, p.ct_tag,
        BitVec.ofNat 64 (p.ctLen + 16), ()))
      (fun _ m => m)
      (fun p m => p.aadLen ≤ gcmMaxAadBytes ∧ p.ctLen ≤ gcmMaxPtBytes ∧
        ∃ R, (region p.out_ws (p.ctLen + aes128GcmOpenWorkBytes) ⋆ region p.key_iv 28 ⋆
          region p.aad p.aadLen ⋆ region p.ct_tag (p.ctLen + 16) ⋆ R) m)
      (aesGcmOpenLeak false) := fun p m tr₀ ⟨ha, hc, R, hm⟩ =>
  aes128GcmOpen_ct_sound _ m tr₀ _ _
    (Or.inr ⟨p.aadLen, p.ctLen, R, ha, hc, rfl, rfl, hm, fun _ _ _ => rfl⟩)

/-- 18c. Two-run noninterference for `$aes128_gcm_open`. -/
theorem aes128GcmOpen_noninterference (p : AesGcmOpenPub) {m₁ m₂ : Mem 64}
    (hv₁ : p.aadLen ≤ gcmMaxAadBytes ∧ p.ctLen ≤ gcmMaxPtBytes ∧
      ∃ R, (region p.out_ws (p.ctLen + aes128GcmOpenWorkBytes) ⋆ region p.key_iv 28 ⋆
        region p.aad p.aadLen ⋆ region p.ct_tag (p.ctLen + 16) ⋆ R) m₁)
    (hv₂ : p.aadLen ≤ gcmMaxAadBytes ∧ p.ctLen ≤ gcmMaxPtBytes ∧
      ∃ R, (region p.out_ws (p.ctLen + aes128GcmOpenWorkBytes) ⋆ region p.key_iv 28 ⋆
        region p.aad p.aadLen ⋆ region p.ct_tag (p.ctLen + 16) ⋆ R) m₂) :
    ∃ L, aes128GcmOpenFn.body.wpGen ObsSem.ct aesGcmCtEnv (p.out_ws, p.key_iv, p.aad,
        BitVec.ofNat 64 p.aadLen, p.ct_tag, BitVec.ofNat 64 (p.ctLen + 16), ()) m₁ []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      aes128GcmOpenFn.body.wpGen ObsSem.ct aesGcmCtEnv (p.out_ws, p.key_iv, p.aad,
        BitVec.ofNat 64 p.aadLen, p.ct_tag, BitVec.ofNat 64 (p.ctLen + 16), ()) m₂ []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference (pub := p) aes128GcmOpen_isCT hv₁ hv₂

/-- 20a. CT soundness of `$aes256_gcm_open`. -/
theorem aes256GcmOpen_ct_sound :
    ∀ args m tr Q X, aesGcmCtEnv.call "aes256_gcm_open" [i64, i64, i64, i64, i64, i64] [i64]
      args m tr Q X → Func.wpGen ObsSem.ct aesGcmCtEnv aes256GcmOpenFn.body args m tr Q X :=
  aesGcmOpen_ct_sound_aux true

/-- 20b. SmoothCT `Func.IsCT` for `$aes256_gcm_open`: trace independent of key, IV, AAD, CT,
and tag-verification outcome! -/
theorem aes256GcmOpen_isCT :
    Func.IsCT (Pub := AesGcmOpenPub) (Sec := Mem 64)
      aesGcmCtEnv aes256GcmOpenFn.body
      (fun p _ => (p.out_ws, p.key_iv, p.aad, BitVec.ofNat 64 p.aadLen, p.ct_tag,
        BitVec.ofNat 64 (p.ctLen + 16), ()))
      (fun _ m => m)
      (fun p m => p.aadLen ≤ gcmMaxAadBytes ∧ p.ctLen ≤ gcmMaxPtBytes ∧
        ∃ R, (region p.out_ws (p.ctLen + aes256GcmOpenWorkBytes) ⋆ region p.key_iv 44 ⋆
          region p.aad p.aadLen ⋆ region p.ct_tag (p.ctLen + 16) ⋆ R) m)
      (aesGcmOpenLeak true) := fun p m tr₀ ⟨ha, hc, R, hm⟩ =>
  aes256GcmOpen_ct_sound _ m tr₀ _ _
    (Or.inr ⟨p.aadLen, p.ctLen, R, ha, hc, rfl, rfl, hm, fun _ _ _ => rfl⟩)

/-- 20c. Two-run noninterference for `$aes256_gcm_open`. -/
theorem aes256GcmOpen_noninterference (p : AesGcmOpenPub) {m₁ m₂ : Mem 64}
    (hv₁ : p.aadLen ≤ gcmMaxAadBytes ∧ p.ctLen ≤ gcmMaxPtBytes ∧
      ∃ R, (region p.out_ws (p.ctLen + aes256GcmOpenWorkBytes) ⋆ region p.key_iv 44 ⋆
        region p.aad p.aadLen ⋆ region p.ct_tag (p.ctLen + 16) ⋆ R) m₁)
    (hv₂ : p.aadLen ≤ gcmMaxAadBytes ∧ p.ctLen ≤ gcmMaxPtBytes ∧
      ∃ R, (region p.out_ws (p.ctLen + aes256GcmOpenWorkBytes) ⋆ region p.key_iv 44 ⋆
        region p.aad p.aadLen ⋆ region p.ct_tag (p.ctLen + 16) ⋆ R) m₂) :
    ∃ L, aes256GcmOpenFn.body.wpGen ObsSem.ct aesGcmCtEnv (p.out_ws, p.key_iv, p.aad,
        BitVec.ofNat 64 p.aadLen, p.ct_tag, BitVec.ofNat 64 (p.ctLen + 16), ()) m₁ []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      aes256GcmOpenFn.body.wpGen ObsSem.ct aesGcmCtEnv (p.out_ws, p.key_iv, p.aad,
        BitVec.ofNat 64 p.aadLen, p.ct_tag, BitVec.ofNat 64 (p.ctLen + 16), ()) m₂ []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference (pub := p) aes256GcmOpen_isCT hv₁ hv₂

private theorem aesGcmSeal_wp_and_ct_aux (is256 : Bool)
    (hwp : ∀ args m Q X, aesGcmSealSpec is256 args m Q X →
      Func.wp aesGcmEnv (aesGcmSealBody is256) args m Q X)
    (p : AesGcmSealPub) (ws0 keyIvBs aadBs ptBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hws : ws0.length = ptBs.length + 16 +
      (if is256 then aes256GcmWorkBytes else aes128GcmWorkBytes))
    (hkiv : keyIvBs.length = (if is256 then 32 else 16) + 12)
    (haad : aadBs.length = p.aadLen) (hpt : ptBs.length = p.ptLen)
    (haadMax : p.aadLen ≤ gcmMaxAadBytes) (hptMax : p.ptLen ≤ gcmMaxPtBytes)
    (hm : (Eq (ws0.At p.out_ws) ⋆ Eq (keyIvBs.At p.key_iv) ⋆ Eq (aadBs.At p.aad) ⋆
      Eq (ptBs.At p.pt) ⋆ R) m) :
    (aesGcmSealBody is256).wpGen (ObsSem.plain.prod ObsSem.ct)
      ((WpEnvG.ofEnv aesGcmEnv).Prod aesGcmCtEnv)
      (p.out_ws, p.key_iv, p.aad, BitVec.ofNat 64 p.aadLen, p.pt, BitVec.ofNat 64 p.ptLen, ())
      m ((), [])
      (fun (rc, ()) m' wt =>
        let res := if is256 then
            aes256GcmSealBytes (keyIvBs.take 32) (keyIvBs.drop 32) aadBs ptBs
          else aes128GcmSealBytes (keyIvBs.take 16) (keyIvBs.drop 16) aadBs ptBs
        rc = 1#64 ∧
        (Eq ((res ++ List.replicate (if is256 then aes256GcmWorkBytes else aes128GcmWorkBytes)
          0).At p.out_ws) ⋆
          Eq (keyIvBs.At p.key_iv) ⋆ Eq (aadBs.At p.aad) ⋆ Eq (ptBs.At p.pt) ⋆ R) m' ∧
        wt.2 = aesGcmSealLeak is256 p)
      (fun _ _ _ _ _ => False) := by
  have hwf : (aesGcmSealBody is256).Wf := by
    cases is256
    · exact aes128GcmSealFn_wf
    · exact aes256GcmSealFn_wf
  have hmReg : (region p.out_ws (p.ptLen + 16 +
      (if is256 then aes256GcmWorkBytes else aes128GcmWorkBytes)) ⋆
      region p.key_iv ((if is256 then 32 else 16) + 12) ⋆
      region p.aad p.aadLen ⋆ region p.pt p.ptLen ⋆ R) m :=
    eq_At_to_region4 (hpt ▸ hws) hkiv haad hpt hm
  let Qp : Post [i64] := fun (rc, ()) m' =>
    let res := if is256 then
        aes256GcmSealBytes (keyIvBs.take 32) (keyIvBs.drop 32) aadBs ptBs
      else aes128GcmSealBytes (keyIvBs.take 16) (keyIvBs.drop 16) aadBs ptBs
    rc = 1#64 ∧
    (Eq ((res ++ List.replicate (if is256 then aes256GcmWorkBytes else aes128GcmWorkBytes)
      0).At p.out_ws) ⋆
      Eq (keyIvBs.At p.key_iv) ⋆ Eq (aadBs.At p.aad) ⋆ Eq (ptBs.At p.pt) ⋆ R) m'
  refine Func.wpGen_conseq (ObsSem.prod_mono ObsSem.plain_mono ObsSem.ct_mono)
    (fun _ _ _ _ _ _ _ _ h => h) hwf
    (fun ⟨rc, ()⟩ m' wt ⟨⟨hrc, hm'⟩, htr⟩ => ⟨hrc, hm', htr⟩) (fun _ _ _ _ _ h => h)
    (wp_and_ct_of hwf (Q := Qp) (L := aesGcmSealLeak is256 p)
      (hwp (p.out_ws, p.key_iv, p.aad, BitVec.ofNat 64 p.aadLen, p.pt,
          BitVec.ofNat 64 p.ptLen, ()) m Qp (fun _ _ _ _ => False)
        (Or.inr ⟨ws0, keyIvBs, aadBs, ptBs, R, hws, hkiv, haad ▸ haadMax, hpt ▸ hptMax,
          by rw [haad], by rw [hpt], hm, fun m' hm' => ⟨rfl, hm'⟩⟩))
      (aesGcmSeal_ct_sound_aux is256 (p.out_ws, p.key_iv, p.aad, BitVec.ofNat 64 p.aadLen,
          p.pt, BitVec.ofNat 64 p.ptLen, ()) m [] (fun _ _ tr => tr = [] ++ aesGcmSealLeak is256 p)
          (fun _ _ _ _ _ => False)
        (Or.inr ⟨p.aadLen, p.ptLen, R, haadMax, hptMax, rfl, rfl, hmReg, fun _ _ _ => rfl⟩)))

private theorem aesGcmOpen_wp_and_ct_aux (is256 : Bool)
    (hwp : ∀ args m Q X, aesGcmOpenSpec is256 args m Q X →
      Func.wp aesGcmEnv (aesGcmOpenBody is256) args m Q X)
    (p : AesGcmOpenPub) (ws0 keyIvBs aadBs ctTagBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hctTag : ctTagBs.length = p.ctLen + 16)
    (hws : ws0.length = p.ctLen +
      (if is256 then aes256GcmOpenWorkBytes else aes128GcmOpenWorkBytes))
    (hkiv : keyIvBs.length = (if is256 then 32 else 16) + 12) (haad : aadBs.length = p.aadLen)
    (haadMax : p.aadLen ≤ gcmMaxAadBytes) (hctMax : p.ctLen ≤ gcmMaxPtBytes)
    (hm : (Eq (ws0.At p.out_ws) ⋆ Eq (keyIvBs.At p.key_iv) ⋆ Eq (aadBs.At p.aad) ⋆
      Eq (ctTagBs.At p.ct_tag) ⋆ R) m) :
    (aesGcmOpenBody is256).wpGen (ObsSem.plain.prod ObsSem.ct)
      ((WpEnvG.ofEnv aesGcmEnv).Prod aesGcmCtEnv)
      (p.out_ws, p.key_iv, p.aad, BitVec.ofNat 64 p.aadLen, p.ct_tag,
        BitVec.ofNat 64 (p.ctLen + 16), ()) m ((), [])
      (fun (rc, ()) m' wt =>
        let opened := if is256 then
            aes256GcmOpen (keyIvBs.take 32) (keyIvBs.drop 32) aadBs
              (ctTagBs.take p.ctLen) (ctTagBs.drop p.ctLen)
          else aes128GcmOpen (keyIvBs.take 16) (keyIvBs.drop 16) aadBs
              (ctTagBs.take p.ctLen) (ctTagBs.drop p.ctLen)
        rc = (if opened.isSome then 1#64 else 0#64) ∧
        (Eq ((opened.getD (List.replicate p.ctLen 0) ++ List.replicate
          (if is256 then aes256GcmOpenWorkBytes else aes128GcmOpenWorkBytes) 0).At p.out_ws) ⋆
          Eq (keyIvBs.At p.key_iv) ⋆ Eq (aadBs.At p.aad) ⋆ Eq (ctTagBs.At p.ct_tag) ⋆ R) m' ∧
        wt.2 = aesGcmOpenLeak is256 p)
      (fun _ _ _ _ _ => False) := by
  have hwf : (aesGcmOpenBody is256).Wf := by
    cases is256
    · exact aes128GcmOpenFn_wf
    · exact aes256GcmOpenFn_wf
  have hmReg : (region p.out_ws (p.ctLen +
      (if is256 then aes256GcmOpenWorkBytes else aes128GcmOpenWorkBytes)) ⋆
      region p.key_iv ((if is256 then 32 else 16) + 12) ⋆
      region p.aad p.aadLen ⋆ region p.ct_tag (p.ctLen + 16) ⋆ R) m :=
    eq_At_to_region4 hws hkiv haad hctTag hm
  let Qp : Post [i64] := fun (rc, ()) m' =>
    let opened := if is256 then
        aes256GcmOpen (keyIvBs.take 32) (keyIvBs.drop 32) aadBs
          (ctTagBs.take p.ctLen) (ctTagBs.drop p.ctLen)
      else aes128GcmOpen (keyIvBs.take 16) (keyIvBs.drop 16) aadBs
          (ctTagBs.take p.ctLen) (ctTagBs.drop p.ctLen)
    rc = (if opened.isSome then 1#64 else 0#64) ∧
    (Eq ((opened.getD (List.replicate p.ctLen 0) ++ List.replicate
      (if is256 then aes256GcmOpenWorkBytes else aes128GcmOpenWorkBytes) 0).At p.out_ws) ⋆
      Eq (keyIvBs.At p.key_iv) ⋆ Eq (aadBs.At p.aad) ⋆ Eq (ctTagBs.At p.ct_tag) ⋆ R) m'
  refine Func.wpGen_conseq (ObsSem.prod_mono ObsSem.plain_mono ObsSem.ct_mono)
    (fun _ _ _ _ _ _ _ _ h => h) hwf
    (fun ⟨rc, ()⟩ m' wt ⟨⟨hrc, hm'⟩, htr⟩ => ⟨hrc, hm', htr⟩) (fun _ _ _ _ _ h => h)
    (wp_and_ct_of hwf (Q := Qp) (L := aesGcmOpenLeak is256 p)
      (hwp (p.out_ws, p.key_iv, p.aad, BitVec.ofNat 64 p.aadLen, p.ct_tag,
          BitVec.ofNat 64 (p.ctLen + 16), ()) m Qp (fun _ _ _ _ => False)
        (Or.inr ⟨ws0, keyIvBs, aadBs, ctTagBs, p.ctLen, R, hctTag, hws, hkiv,
          haad ▸ haadMax, hctMax, by rw [haad], rfl, hm, fun m' hm' => ⟨rfl, hm'⟩⟩))
      (aesGcmOpen_ct_sound_aux is256 (p.out_ws, p.key_iv, p.aad, BitVec.ofNat 64 p.aadLen,
          p.ct_tag, BitVec.ofNat 64 (p.ctLen + 16), ()) m []
          (fun _ _ tr => tr = [] ++ aesGcmOpenLeak is256 p) (fun _ _ _ _ _ => False)
        (Or.inr ⟨p.aadLen, p.ctLen, R, haadMax, hctMax, rfl, rfl, hmReg, fun _ _ _ => rfl⟩)))

/-- 17d. Conjoined functional + DOIT CT theorem for `$aes128_gcm_seal`. -/
theorem aes128GcmSeal_wp_and_ct (p : AesGcmSealPub)
    (ws0 keyIvBs aadBs ptBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hws : ws0.length = ptBs.length + 16 + aes128GcmWorkBytes) (hkiv : keyIvBs.length = 28)
    (haad : aadBs.length = p.aadLen) (hpt : ptBs.length = p.ptLen)
    (haadMax : p.aadLen ≤ gcmMaxAadBytes) (hptMax : p.ptLen ≤ gcmMaxPtBytes)
    (hm : (Eq (ws0.At p.out_ws) ⋆ Eq (keyIvBs.At p.key_iv) ⋆ Eq (aadBs.At p.aad) ⋆
      Eq (ptBs.At p.pt) ⋆ R) m) :
    aes128GcmSealFn.body.wpGen (ObsSem.plain.prod ObsSem.ct)
      ((WpEnvG.ofEnv aesGcmEnv).Prod aesGcmCtEnv)
      (p.out_ws, p.key_iv, p.aad, BitVec.ofNat 64 p.aadLen, p.pt, BitVec.ofNat 64 p.ptLen, ())
      m ((), [])
      (fun (rc, ()) m' wt => rc = 1#64 ∧
        (Eq ((aes128GcmSealBytes (keyIvBs.take 16) (keyIvBs.drop 16) aadBs ptBs ++
          List.replicate aes128GcmWorkBytes 0).At p.out_ws) ⋆
          Eq (keyIvBs.At p.key_iv) ⋆ Eq (aadBs.At p.aad) ⋆ Eq (ptBs.At p.pt) ⋆ R) m' ∧
        wt.2 = aesGcmSealLeak false p)
      (fun _ _ _ _ _ => False) :=
  aesGcmSeal_wp_and_ct_aux false (aes128GcmSealFn_wp aesGcmEnv (fun _ _ _ _ h => h)
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h))
    p ws0 keyIvBs aadBs ptBs R m hws hkiv haad hpt haadMax hptMax hm

/-- 18d. Conjoined functional + DOIT CT theorem for `$aes128_gcm_open`. -/
theorem aes128GcmOpen_wp_and_ct (p : AesGcmOpenPub)
    (ws0 keyIvBs aadBs ctTagBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hctTag : ctTagBs.length = p.ctLen + 16) (hws : ws0.length = p.ctLen + aes128GcmOpenWorkBytes)
    (hkiv : keyIvBs.length = 28) (haad : aadBs.length = p.aadLen)
    (haadMax : p.aadLen ≤ gcmMaxAadBytes) (hctMax : p.ctLen ≤ gcmMaxPtBytes)
    (hm : (Eq (ws0.At p.out_ws) ⋆ Eq (keyIvBs.At p.key_iv) ⋆ Eq (aadBs.At p.aad) ⋆
      Eq (ctTagBs.At p.ct_tag) ⋆ R) m) :
    aes128GcmOpenFn.body.wpGen (ObsSem.plain.prod ObsSem.ct)
      ((WpEnvG.ofEnv aesGcmEnv).Prod aesGcmCtEnv)
      (p.out_ws, p.key_iv, p.aad, BitVec.ofNat 64 p.aadLen, p.ct_tag,
        BitVec.ofNat 64 (p.ctLen + 16), ()) m ((), [])
      (fun (rc, ()) m' wt =>
        let opened := aes128GcmOpen (keyIvBs.take 16) (keyIvBs.drop 16) aadBs
          (ctTagBs.take p.ctLen) (ctTagBs.drop p.ctLen)
        rc = (if opened.isSome then 1#64 else 0#64) ∧
        (Eq ((opened.getD (List.replicate p.ctLen 0) ++
          List.replicate aes128GcmOpenWorkBytes 0).At p.out_ws) ⋆
          Eq (keyIvBs.At p.key_iv) ⋆ Eq (aadBs.At p.aad) ⋆ Eq (ctTagBs.At p.ct_tag) ⋆ R) m' ∧
        wt.2 = aesGcmOpenLeak false p)
      (fun _ _ _ _ _ => False) :=
  aesGcmOpen_wp_and_ct_aux false (aes128GcmOpenFn_wp aesGcmEnv (fun _ _ _ _ h => h)
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h))
    p ws0 keyIvBs aadBs ctTagBs R m hctTag hws hkiv haad haadMax hctMax hm

/-- 19d. Conjoined functional + DOIT CT theorem for `$aes256_gcm_seal`. -/
theorem aes256GcmSeal_wp_and_ct (p : AesGcmSealPub)
    (ws0 keyIvBs aadBs ptBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hws : ws0.length = ptBs.length + 16 + aes256GcmWorkBytes) (hkiv : keyIvBs.length = 44)
    (haad : aadBs.length = p.aadLen) (hpt : ptBs.length = p.ptLen)
    (haadMax : p.aadLen ≤ gcmMaxAadBytes) (hptMax : p.ptLen ≤ gcmMaxPtBytes)
    (hm : (Eq (ws0.At p.out_ws) ⋆ Eq (keyIvBs.At p.key_iv) ⋆ Eq (aadBs.At p.aad) ⋆
      Eq (ptBs.At p.pt) ⋆ R) m) :
    aes256GcmSealFn.body.wpGen (ObsSem.plain.prod ObsSem.ct)
      ((WpEnvG.ofEnv aesGcmEnv).Prod aesGcmCtEnv)
      (p.out_ws, p.key_iv, p.aad, BitVec.ofNat 64 p.aadLen, p.pt, BitVec.ofNat 64 p.ptLen, ())
      m ((), [])
      (fun (rc, ()) m' wt => rc = 1#64 ∧
        (Eq ((aes256GcmSealBytes (keyIvBs.take 32) (keyIvBs.drop 32) aadBs ptBs ++
          List.replicate aes256GcmWorkBytes 0).At p.out_ws) ⋆
          Eq (keyIvBs.At p.key_iv) ⋆ Eq (aadBs.At p.aad) ⋆ Eq (ptBs.At p.pt) ⋆ R) m' ∧
        wt.2 = aesGcmSealLeak true p)
      (fun _ _ _ _ _ => False) :=
  aesGcmSeal_wp_and_ct_aux true (aes256GcmSealFn_wp aesGcmEnv (fun _ _ _ _ h => h)
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h))
    p ws0 keyIvBs aadBs ptBs R m hws hkiv haad hpt haadMax hptMax hm

/-- 20d. Conjoined functional + DOIT CT theorem for `$aes256_gcm_open`. -/
theorem aes256GcmOpen_wp_and_ct (p : AesGcmOpenPub)
    (ws0 keyIvBs aadBs ctTagBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hctTag : ctTagBs.length = p.ctLen + 16) (hws : ws0.length = p.ctLen + aes256GcmOpenWorkBytes)
    (hkiv : keyIvBs.length = 44) (haad : aadBs.length = p.aadLen)
    (haadMax : p.aadLen ≤ gcmMaxAadBytes) (hctMax : p.ctLen ≤ gcmMaxPtBytes)
    (hm : (Eq (ws0.At p.out_ws) ⋆ Eq (keyIvBs.At p.key_iv) ⋆ Eq (aadBs.At p.aad) ⋆
      Eq (ctTagBs.At p.ct_tag) ⋆ R) m) :
    aes256GcmOpenFn.body.wpGen (ObsSem.plain.prod ObsSem.ct)
      ((WpEnvG.ofEnv aesGcmEnv).Prod aesGcmCtEnv)
      (p.out_ws, p.key_iv, p.aad, BitVec.ofNat 64 p.aadLen, p.ct_tag,
        BitVec.ofNat 64 (p.ctLen + 16), ()) m ((), [])
      (fun (rc, ()) m' wt =>
        let opened := aes256GcmOpen (keyIvBs.take 32) (keyIvBs.drop 32) aadBs
          (ctTagBs.take p.ctLen) (ctTagBs.drop p.ctLen)
        rc = (if opened.isSome then 1#64 else 0#64) ∧
        (Eq ((opened.getD (List.replicate p.ctLen 0) ++
          List.replicate aes256GcmOpenWorkBytes 0).At p.out_ws) ⋆
          Eq (keyIvBs.At p.key_iv) ⋆ Eq (aadBs.At p.aad) ⋆ Eq (ctTagBs.At p.ct_tag) ⋆ R) m' ∧
        wt.2 = aesGcmOpenLeak true p)
      (fun _ _ _ _ _ => False) :=
  aesGcmOpen_wp_and_ct_aux true (aes256GcmOpenFn_wp aesGcmEnv (fun _ _ _ _ h => h)
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h))
    p ws0 keyIvBs aadBs ctTagBs R m hctTag hws hkiv haad haadMax hctMax hm

/-- Complete `ModuleOkG ObsSem.ct aesGcmCtEnv aesGcmMod` certificate covering ALL `20/20`
functions in `aesGcmMod` with real microarchitectural leakage traces (`0` stubs). -/
theorem aesGcmMod_ct_ok : ModuleOkG ObsSem.ct aesGcmCtEnv aesGcmMod :=
  moduleOkG_of_checkAcyclic aesGcmMod_acyclic
    (fun fn hmem => by
      dsimp only [aesGcmMod, aesGcmFns] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact aesSboxBsFn_wf
      · exact aesSubWordCtFn_wf
      · exact aesStoreRkBsFn_wf
      · exact aes128ExpandKeyFn_wf
      · exact aes256ExpandKeyFn_wf
      · exact aesEncrypt4BlocksRoundsFn_wf
      · exact aes128Encrypt4BlocksFn_wf
      · exact aes256Encrypt4BlocksFn_wf
      · exact ghashBlocksFn_wf
      · exact gcmCtEq16Fn_wf
      · exact gcmMemzeroFn_wf
      · exact gcmCtMaskBytesFn_wf
      · exact gcmGhashStepFn_wf
      · exact gcmGhashFeedFn_wf
      · exact gcmGctrCoreFn_wf
      · exact gcmTagCoreFn_wf
      · exact aes128GcmSealFn_wf
      · exact aes128GcmOpenFn_wf
      · exact aes256GcmSealFn_wf
      · exact aes256GcmOpenFn_wf)
    (fun fn hmem xs m tr Q X hc => by
      dsimp only [aesGcmMod, aesGcmFns] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact aesSboxBs_ct_sound aesGcmCtEnv xs m tr Q X hc
      · exact aesSubWordCt_ct_sound aesGcmCtEnv xs m tr Q X hc
      · exact aesStoreRkBs_ct_sound aesGcmCtEnv xs m tr Q X hc
      · exact aes128ExpandKey_ct_sound xs m tr Q X hc
      · exact aes256ExpandKey_ct_sound xs m tr Q X hc
      · exact aesEncrypt4BlocksRounds_ct_sound aesGcmCtEnv xs m tr Q X hc
      · exact aes128Encrypt4Blocks_ct_sound xs m tr Q X hc
      · exact aes256Encrypt4Blocks_ct_sound xs m tr Q X hc
      · exact ghashBlocks_ct_sound aesGcmCtEnv xs m tr Q X hc
      · exact gcmCtEq16_ct_sound aesGcmCtEnv xs m tr Q X hc
      · exact gcmMemzero_ct_sound aesGcmCtEnv xs m tr Q X hc
      · exact gcmCtMaskBytes_ct_sound aesGcmCtEnv xs m tr Q X hc
      · exact gcmGhashStep_ct_sound xs m tr Q X hc
      · exact gcmGhashFeed_ct_sound xs m tr Q X hc
      · exact gcmGctrCore_ct_sound xs m tr Q X hc
      · exact gcmTagCore_ct_sound xs m tr Q X hc
      · exact aes128GcmSeal_ct_sound xs m tr Q X hc
      · exact aes128GcmOpen_ct_sound xs m tr Q X hc
      · exact aes256GcmSeal_ct_sound xs m tr Q X hc
      · exact aes256GcmOpen_ct_sound xs m tr Q X hc)

end LeanQbe.T.Examples.Crypto.AesGcm

end
