/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Digest.Digests
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Digest.Digests
public import LeanQbe.T.Examples.Crypto.HmacHkdf.BoringHkdfProofs
import LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Digest.Digests.Basic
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
# FrameCalc WP Proof of `bssl_md_sha256_update`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Digest.Digests

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Digest.Digests
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Digest.Digests
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

private theorem sep_frame_slice_readable {p : BitVec 64} {bs : List UInt8} {off n : Nat}
    {P : Mem 64 → Prop} (hfit : off + n ≤ bs.length) (hmax : bs.length < 2 ^ 64) :
    ∀ mr, (Eq (bs.At p) ⋆ P) mr →
      ∃ R', (Eq (((bs.drop off).take n).At (p + BitVec.ofNat 64 off)) ⋆ R') mr := by
  intro mr hmr
  exact ⟨_, sep_slice_focus p bs bs.length off n P mr rfl hfit hmax hmr⟩

private theorem sha256_upd_memcpy_slice {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {hint : InlineHint}
    (hCopy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    {dstPtr dataPtr : BitVec 64} {dataBs : List UInt8} {off n : Nat} {P : Mem 64 → Prop}
    {m : Mem 64} {k : Tup Val [] → Expr Val Cont rs}
    (hfit : off + n ≤ dataBs.length) (hmax : dataBs.length < 2 ^ 64)
    (hm : (region dstPtr n ⋆ Eq (dataBs.At dataPtr) ⋆ P) m)
    (hk : ∀ m1, (Eq (((dataBs.drop off).take n).At dstPtr) ⋆ Eq (dataBs.At dataPtr) ⋆ P) m1 →
      wpRoInd ro Γ Ψ Q X (k ()) m1) :
    wpRoInd ro Γ Ψ Q X
      (.call "bssl_memcpy_u8" (as := [i64, i64, i64]) (bs := []) (hint := hint)
        (Arg.var dstPtr, Arg.var (dataPtr + BitVec.ofNat 64 off), Arg.var (BitVec.ofNat 64 n), ())
        k) m := by
  have hnLt : n < 2 ^ 64 := by omega
  have hlen : ((dataBs.drop off).take n).length = n := by simp [List.length_drop]; omega
  refine wpRoInd_call_m hCopy (Or.inr (Or.inr ⟨(dataBs.drop off).take n,
    Eq (dataBs.At dataPtr) ⋆ P, ?_, ?_, Or.inl (sep_frame_slice_readable hfit hmax), ?_⟩))
  · dsimp only [Arg.val]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt]; exact hlen
  · dsimp only [Arg.val]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt]; fperm hm
  · intro m1 hm1; dsimp only [Arg.val] at hm1; exact hk m1 (by fperm hm1)

private theorem bv64_shr6_eq (n : Nat) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n >>> 6 = BitVec.ofNat 64 (n / 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.shiftRight_eq_div_pow, show 2 ^ 6 = 64 from rfl, Nat.mod_eq_of_lt (by omega)]

private theorem bv64_shl6_eq (n : Nat) (hn : 64 * n < 2 ^ 64) :
    BitVec.ofNat 64 n <<< 6 = BitVec.ofNat 64 (64 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.shiftLeft_eq,
    show 2 ^ 6 = 64 from rfl, Nat.mul_comm, Nat.mod_eq_of_lt hn]

private theorem sha256_upd_reclaim {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post []} {X : XPost} {kptr wptr : BitVec 64} {P : Mem 64 → Prop}
    {doneW doneK : Cont []} {m7 : Mem 64}
    (hdoneW : ∀ res m_out, (∃ m', (Eq m' ⋆ region wptr 256) m_out ∧
      wpRoInd ro Γ Ψ Q X (.jump doneK ()) m') → doneW res m_out)
    (hdoneK : ∀ res m_out, (∃ m', (Eq m' ⋆ region kptr 256) m_out ∧
      wpRoInd ro Γ Ψ Q X (Expr.ret (rs := []) PUnit.unit) m') → doneK res m_out)
    (hQ : ∀ m9, P m9 → Q () m9)
    (hm7 : (region wptr 256 ⋆ region kptr 256 ⋆ P) m7) : doneW () m7 := by
  obtain ⟨m8, hm8s, hm8p⟩ := sep_region_reclaim_l (p := wptr) (sz := 256) (by fperm hm7)
  obtain ⟨m9, hm9s, hm9p⟩ := sep_region_reclaim_l (p := kptr) (sz := 256) (by fperm hm8p)
  exact hdoneW () m7 ⟨m8, hm8s, hdoneK () m8 ⟨m9, hm9s, hQ m9 hm9p⟩⟩

private theorem sha256_upd_finish_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post []} {X : XPost} {rawCtx dataPtr len kptr wptr : BitVec 64}
    {acc dataBs acc1 : List UInt8} {pos : Nat} {R : Mem 64 → Prop} {m_rest ml : Mem 64}
    {doneW doneK : Cont []}
    (hCompB : Γ.Has "sha256_compress_blocks" HmacHkdf.sha256CompressBlocksSpec)
    (hCopy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hdoneW : ∀ res m_out, (∃ m', (Eq m' ⋆ region wptr 256) m_out ∧
      wpRoInd ro Γ Ψ Q X (.jump doneK ()) m') → doneW res m_out)
    (hdoneK : ∀ res m_out, (∃ m', (Eq m' ⋆ region kptr 256) m_out ∧
      wpRoInd ro Γ Ψ Q X (Expr.ret (rs := []) PUnit.unit) m') → doneK res m_out)
    (hQ : ∀ m', (BsslSha256CtxMem (acc ++ dataBs) rawCtx ⋆ R) m' → Q () m')
    (hrepack : ∀ (P' : Mem 64 → Prop) m',
      (P' ⋆ Eq (dataBs.At dataPtr) ⋆ Eq m_rest) m' → (P' ⋆ R) m')
    (hdl : dataBs.length = len.toNat) (h64 : (acc.length + dataBs.length) * 8 < 2 ^ 64)
    (hposLe : pos ≤ dataBs.length) (hal1 : acc1.length % 64 = 0)
    (happ : acc ++ dataBs = acc1 ++ dataBs.drop pos)
    (hml : (array (t := i32) rawCtx (HmacHkdf.sha256Chain acc1).toWords ⋆
      cell (t := i32) (rawCtx + 32#64) (BitVec.ofNat 32 ((acc.length + dataBs.length) * 8)) ⋆
      cell (t := i32) (rawCtx + 36#64)
        (BitVec.ofNat 32 ((acc.length + dataBs.length) * 8 / 2 ^ 32)) ⋆
      region (rawCtx + 40#64) 64 ⋆ cell (t := i32) (rawCtx + 104#64) 0#32 ⋆
      cell (t := i32) (rawCtx + 108#64) 32#32 ⋆ array (t := i32) kptr HmacHkdf.KList ⋆
      region wptr 256 ⋆ Eq (dataBs.At dataPtr) ⋆ Eq m_rest) ml)
    (Q' : Post []) (X' : XPost)
    (e : Expr Val Cont [])
    (he : e =
      .let_ { sig := [i64, i64], code := .sub i64,
              args := (.var len, .var (BitVec.ofNat 64 pos), ()) } fun rem0 =>
      .let_ { sig := [i32], code := .sext 32 64, args := (.imm 6#32, ()) } fun s6 =>
      .let_ { sig := [i64, i64], code := .lshr i64, args := (.var rem0.1, .var s6.1, ()) }
        fun nblk =>
      .group (sig := [[i64, i64]])
        (fun _ => .cons (fun xs2 =>
          .group (sig := [[]])
            (fun _ => .cons (fun _ =>
              .call "bssl_memzero_u8" (as := [i64, i64]) (bs := []) (.var kptr, .imm 256#64, ())
                fun _ => .call "bssl_memzero_u8" (as := [i64, i64]) (bs := [])
                  (.var wptr, .imm 256#64, ()) fun _ => .jump doneW ()) .nil)
            (fun Js3 =>
              .let_ { sig := [i64, i64], code := .cmp .ugt i64 .bool rfl,
                      args := (.var xs2.2.1, .imm 0#64, ()) } fun c3 =>
              .jnz (.var c3.1)
                (.let_ { sig := [i64, i64], code := .add i64,
                         args := (.var rawCtx, .imm 40#64, ()) } fun d0 =>
                 .let_ { sig := [i32], code := .sext 32 64, args := (.imm 0#32, ()) } fun z0 =>
                 .let_ { sig := [i64, i64], code := .add i64,
                         args := (.var d0.1, .var z0.1, ()) } fun d00 =>
                 .let_ { sig := [i64, i64], code := .add i64,
                         args := (.var dataPtr, .var xs2.1, ()) } fun dp =>
                 .call "bssl_memcpy_u8" (as := [i64, i64, i64]) (bs := [])
                   (.var d00.1, .var dp.1, .var xs2.2.1, ()) fun _ =>
                 .let_ { sig := [i64], code := .trunc 64 32, args := (.var xs2.2.1, ()) } fun r32 =>
                 .let_ { sig := [i64, i64], code := .add i64,
                         args := (.var rawCtx, .imm 104#64, ()) } fun pnum =>
                 .store (t := i32) (.var r32.1) (.var pnum.1) (.jump Js3.1 ()))
                (.jump Js3.1 ()))) .nil)
        (fun Js2 =>
          .let_ { sig := [i64, i64], code := .cmp .ugt i64 .bool rfl,
                  args := (.var nblk.1, .imm 0#64, ()) } fun c2 =>
          .jnz (.var c2.1)
            (.let_ { sig := [i32], code := .sext 32 64, args := (.imm 0#32, ()) } fun z0 =>
             .let_ { sig := [i64, i64], code := .mul i64, args := (.var z0.1, .imm 4#64, ()) }
               fun z4 =>
             .let_ { sig := [i64, i64], code := .add i64, args := (.var rawCtx, .var z4.1, ()) }
               fun hp =>
             .let_ { sig := [i64, i64], code := .add i64,
                     args := (.var dataPtr, .var (BitVec.ofNat 64 pos), ()) } fun dp =>
             .call "sha256_compress_blocks" (as := [i64, i64, i64, i64, i64]) (bs := [])
               (.var hp.1, .var dp.1, .var nblk.1, .var kptr, .var wptr, ()) fun _ =>
             .let_ { sig := [i32], code := .sext 32 64, args := (.imm 6#32, ()) } fun s6' =>
             .let_ { sig := [i64, i64], code := .shl i64, args := (.var nblk.1, .var s6'.1, ()) }
               fun b64 =>
             .let_ { sig := [i64, i64], code := .add i64,
                     args := (.var (BitVec.ofNat 64 pos), .var b64.1, ()) } fun pos2 =>
             .let_ { sig := [i64, i64], code := .sub i64, args := (.var len, .var pos2.1, ()) }
               fun rem2 =>
             .jump Js2.1 (.var pos2.1, .var rem2.1, ()))
            (.jump Js2.1 (.var (BitVec.ofNat 64 pos), .var rem0.1, ())))) :
    wpRoInd ro Γ Ψ Q' X' e ml := by
  subst he
  have hlenEq : BitVec.ofNat 64 dataBs.length = len := by rw [hdl]; simp
  have hdataLt : dataBs.length < 2 ^ 64 := by omega
  have hw256 : region wptr 256 = (region wptr 64 ⋆ region (wptr + 64#64) 192) := by
    rw [show (256 : Nat) = 64 + 192 from rfl, region_split (by decide)]
  let rest := dataBs.drop pos
  have hrestL : rest.length = dataBs.length - pos := List.length_drop
  have hremSub : len - BitVec.ofNat 64 pos = BitVec.ofNat 64 rest.length := by
    rw [← hlenEq, hrestL]; exact bv64_sub_ofNat hposLe hdataLt
  let q := rest.length / 64
  let tailN := rest.length % 64
  have hsext6 : (BitVec.signExtend 64 6#32).toNat % 64 = 6 := rfl
  have hqEq : (len - BitVec.ofNat 64 pos) >>> ((BitVec.signExtend 64 6#32).toNat % 64) =
      BitVec.ofNat 64 q := by
    rw [hsext6, hremSub]; exact bv64_shr6_eq rest.length (by omega)
  have halign := HmacHkdf.sha256Chain_append_aligned acc1 rest hal1
  have hmodAll : (acc ++ dataBs).length % 64 = tailN := by
    rw [happ, List.length_append]
    dsimp only [tailN, rest]; rw [List.length_drop]; omega
  have htailEq : HmacHkdf.sha256Tail (acc ++ dataBs) =
      (dataBs.drop (pos + 64 * q)).take tailN := by
    rw [happ, halign.2]; dsimp only [tailN, q, rest]; rw [List.drop_drop, Nat.add_comm]
    exact (List.take_of_length_le (by rw [List.length_drop, List.length_drop]; omega)).symm
  let InvPostBlk : Tup Val [i64, i64] → Mem 64 → Prop := fun xs ml2 =>
    xs = (BitVec.ofNat 64 (pos + 64 * q), BitVec.ofNat 64 tailN, ()) ∧
    (array (t := i32) rawCtx (HmacHkdf.sha256Chain (acc ++ dataBs)).toWords ⋆
      cell (t := i32) (rawCtx + 32#64) (BitVec.ofNat 32 ((acc.length + dataBs.length) * 8)) ⋆
      cell (t := i32) (rawCtx + 36#64)
        (BitVec.ofNat 32 ((acc.length + dataBs.length) * 8 / 2 ^ 32)) ⋆
      region (rawCtx + 40#64) 64 ⋆ cell (t := i32) (rawCtx + 104#64) 0#32 ⋆
      cell (t := i32) (rawCtx + 108#64) 32#32 ⋆ array (t := i32) kptr HmacHkdf.KList ⋆
      region wptr 256 ⋆ Eq (dataBs.At dataPtr) ⋆ Eq m_rest) ml2
  sym => fstep; fstep; fstep; tactic =>
    refine wpRoInd_group1 (ts := [i64, i64]) InvPostBlk (fun J2 hJ2 => ?_) (fun _ _ ml2 hInvB => ?_)
    · by_cases hq0 : q = 0
      · have hqZ : (len - BitVec.ofNat 64 pos) >>> ((BitVec.signExtend 64 6#32).toNat % 64) =
            0#64 := by rw [hqEq, hq0]
        sym => fsteps_nogrp; tactic =>
          have htE : tailN = rest.length := by omega
          refine ⟨by rw [hremSub, htE, hq0, Nat.mul_zero, Nat.add_zero], ?_⟩
          have hq0' : rest.length / 64 = 0 := hq0
          rw [happ, halign.1, hq0']; simpa [HmacHkdf.compressBlocks] using hml
      · have hqPos : 0 < q := Nat.pos_of_ne_zero hq0
        have hqNe : (len - BitVec.ofNat 64 pos) >>> ((BitVec.signExtend 64 6#32).toNat % 64) ≠
            0#64 := by
          rw [hqEq]; intro hz
          have := congrArg BitVec.toNat hz
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : q < 2 ^ 64)] at this; exact hq0 this
        sym => fsteps_nogrp; tactic =>
          have hspD := sep_bytes_split (p := dataPtr) (xs := dataBs.take pos) (ys := rest)
            (by simp [rest, List.length_take_of_le hposLe, hrestL]; omega)
            (by rw [List.take_append_drop]; fperm hml)
          rw [List.length_take_of_le hposLe, hw256] at hspD
          refine wpRoInd_call_m hCompB ⟨HmacHkdf.sha256Chain acc1, rest, _,
            (by dsimp only [Arg.val]; rw [hqEq, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : q < 2 ^ 64)]; omega),
            (by omega),
            (by dsimp only [Arg.val]
                rw [show rawCtx + BitVec.signExtend 64 0#32 * 4#64 = rawCtx from by simp]
                fperm hspD),
            fun m2 hm2 => ?_⟩
          dsimp only [Arg.val] at hm2
          rw [show rawCtx + BitVec.signExtend 64 0#32 * 4#64 = rawCtx from by simp,
            hqEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : q < 2 ^ 64)] at hm2
          have hm2w : (region wptr 64 ⋆ region (wptr + 64#64) 192 ⋆
              (array (t := i32) rawCtx
                 (HmacHkdf.compressBlocks q (HmacHkdf.sha256Chain acc1) rest).toWords ⋆
               Eq (rest.At (dataPtr + BitVec.ofNat 64 pos)) ⋆
               Eq ((dataBs.take pos).At dataPtr) ⋆
               array (t := i32) kptr HmacHkdf.KList ⋆
               cell (t := i32) (rawCtx + 32#64)
                 (BitVec.ofNat 32 ((acc.length + dataBs.length) * 8)) ⋆
               cell (t := i32) (rawCtx + 36#64)
                 (BitVec.ofNat 32 ((acc.length + dataBs.length) * 8 / 2 ^ 32)) ⋆
               region (rawCtx + 40#64) 64 ⋆ cell (t := i32) (rawCtx + 104#64) 0#32 ⋆
               cell (t := i32) (rawCtx + 108#64) 32#32 ⋆ Eq m_rest)) m2 := by fperm hm2
          rw [← hw256] at hm2w
          have hm2d := sep_bytes_merge (p := dataPtr) (xs := dataBs.take pos) (ys := rest)
            (by simp [rest, List.length_take_of_le hposLe, hrestL]; omega)
            (by rw [List.length_take_of_le hposLe]; fperm hm2w)
          rw [List.take_append_drop] at hm2d
          sym => fsteps_nogrp; tactic =>
            have hshl : (BitVec.ofNat 64 q) <<< ((BitVec.signExtend 64 6#32).toNat % 64) =
                BitVec.ofNat 64 (64 * q) := by
              rw [hsext6]; exact bv64_shl6_eq q (by omega)
            have hpos2 : BitVec.ofNat 64 pos +
                ((len - BitVec.ofNat 64 pos) >>> ((BitVec.signExtend 64 6#32).toNat % 64) <<<
                  ((BitVec.signExtend 64 6#32).toNat % 64)) = BitVec.ofNat 64 (pos + 64 * q) := by
              rw [hqEq, hshl, bv64_add_ofNat (by omega)]
            have hrem2 : len - (BitVec.ofNat 64 pos +
                ((len - BitVec.ofNat 64 pos) >>> ((BitVec.signExtend 64 6#32).toNat % 64) <<<
                  ((BitVec.signExtend 64 6#32).toNat % 64))) = BitVec.ofNat 64 tailN := by
              rw [hpos2, ← hlenEq, bv64_sub_ofNat (by omega) hdataLt]; congr 1; omega
            refine ⟨by rw [hrem2, hpos2], ?_⟩
            rw [happ, halign.1]; fperm hm2d
    · rcases hInvB with ⟨rfl, hml2⟩
      let InvDone : Tup Val [] → Mem 64 → Prop := fun _ ml3 =>
        (BsslSha256CtxMem (acc ++ dataBs) rawCtx ⋆ array (t := i32) kptr HmacHkdf.KList ⋆
          region wptr 256 ⋆ Eq (dataBs.At dataPtr) ⋆ Eq m_rest) ml3
      refine wpRoInd_group1 InvDone (fun J3 hJ3 => ?_) (fun _ _ ml3 hInvD => ?_)
      · by_cases ht0 : tailN = 0
        · sym => fsteps_nogrp; tactic =>
            dsimp only [InvDone, BsslSha256CtxMem]
            have htn : HmacHkdf.sha256Tail (acc ++ dataBs) = [] :=
              List.eq_nil_of_length_eq_zero (by rw [HmacHkdf.sha256Tail_length, hmodAll, ht0])
            rw [hmodAll, ht0, htn, eq_nil_At_eq_emp, List.length_append,
              show (64 : Nat) - 0 = 64 from rfl, show BitVec.ofNat 64 0 = 0#64 from rfl,
              BitVec.add_zero, show BitVec.ofNat 32 0 = 0#32 from rfl]
            fperm hml2
        · have htPos : 0 < tailN := Nat.pos_of_ne_zero ht0
          have htLt64 : tailN < 64 := Nat.mod_lt _ (by decide)
          sym => fsteps_nogrp; tactic =>
            have hregSp : region (rawCtx + 40#64) 64 =
                (region (rawCtx + 40#64) tailN ⋆
                 region (rawCtx + 40#64 + BitVec.ofNat 64 tailN) (64 - tailN)) := by
              rw [show region (rawCtx + 40#64) 64 =
                region (rawCtx + 40#64) (tailN + (64 - tailN)) from by congr 1; omega]
              exact region_split (by omega)
            rw [hregSp] at hml2
            rw [show rawCtx + 40#64 + BitVec.signExtend 64 0#32 = rawCtx + 40#64 from by simp]
            refine sha256_upd_memcpy_slice hCopy (dstPtr := rawCtx + 40#64)
              (dataPtr := dataPtr) (dataBs := dataBs) (off := pos + 64 * q) (n := tailN)
              (by omega) hdataLt (by fperm hml2) fun m3 hm3 => ?_
            sym => fsteps_nogrp; tactic =>
              rename_i m4 hm4
              dsimp only [InvDone, BsslSha256CtxMem]
              have hnumT : BitVec.setWidth 32 (BitVec.ofNat 64 tailN) =
                  BitVec.ofNat 32 tailN := by
                apply BitVec.eq_of_toNat_eq
                simp [Nat.mod_eq_of_lt (by omega : tailN < 2 ^ 32)]
              rw [hmodAll, htailEq, List.length_append, ← hnumT]; fperm hm4
      · dsimp only [InvDone] at hInvD
        refine sha256_kw_cleanup (P := BsslSha256CtxMem (acc ++ dataBs) rawCtx ⋆
            Eq (dataBs.At dataPtr) ⋆ Eq m_rest) hZero (by fperm hInvD) fun m7 hm7 =>
          sha256_upd_reclaim hdoneW hdoneK (fun m9 hm9 =>
            hQ m9 (hrepack (BsslSha256CtxMem (acc ++ dataBs) rawCtx) m9 hm9)) (by fperm hm7)

private theorem sha256_upd_post_kw_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post []} {X : XPost} {rawCtx dataPtr len kptr wptr : BitVec 64}
    {acc dataBs : List UInt8} {R : Mem 64 → Prop} {m_rest m5 : Mem 64}
    {doneW doneK : Cont []}
    (hCompW : Γ.Has "sha256_compress_w" HmacHkdf.sha256CompressWSpec)
    (hCompB : Γ.Has "sha256_compress_blocks" HmacHkdf.sha256CompressBlocksSpec)
    (hCopy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hdoneW : ∀ res m_out, (∃ m', (Eq m' ⋆ region wptr 256) m_out ∧
      wpRoInd ro Γ Ψ Q X (.jump doneK ()) m') → doneW res m_out)
    (hdoneK : ∀ res m_out, (∃ m', (Eq m' ⋆ region kptr 256) m_out ∧
      wpRoInd ro Γ Ψ Q X (Expr.ret (rs := []) PUnit.unit) m') → doneK res m_out)
    (hQ : ∀ m', (BsslSha256CtxMem (acc ++ dataBs) rawCtx ⋆ R) m' → Q () m')
    (hrepack : ∀ (P' : Mem 64 → Prop) m',
      (P' ⋆ Eq (dataBs.At dataPtr) ⋆ Eq m_rest) m' → (P' ⋆ R) m')
    (hdl : dataBs.length = len.toNat) (h64 : (acc.length + dataBs.length) * 8 < 2 ^ 64)
    (hm5 : (array (t := i32) kptr HmacHkdf.KList ⋆ region wptr 256 ⋆
      BsslSha256CtxMem acc rawCtx ⋆ Eq (dataBs.At dataPtr) ⋆ Eq m_rest) m5)
    (X' : XPost)
    (e : Expr Val Cont [])
    (he : e =
      .let_ { sig := [i32], code := .sext 32 64, args := (.imm 3#32, ()) } fun s3 =>
      .let_ { sig := [i64, i64], code := .shl i64, args := (.var len, .var s3.1, ()) } fun bits =>
      .let_ { sig := [i64, i64], code := .add i64, args := (.var rawCtx, .imm 32#64, ()) } fun p1 =>
      .load i32 (.var p1.1) fun nl =>
      .let_ { sig := [i64, i64], code := .and i64, args := (.var bits.1, .imm 0xffffffff#64, ()) }
        fun lo64 =>
      .let_ { sig := [i64], code := .trunc 64 32, args := (.var lo64.1, ()) } fun lo32 =>
      .let_ { sig := [i32, i32], code := .add i32, args := (.var nl, .var lo32.1, ()) } fun n_nl =>
      .group (sig := [[i32]])
        (fun _ => .cons (fun carry =>
          .let_ { sig := [i64, i64], code := .add i64, args := (.var rawCtx, .imm 32#64, ()) }
            fun p2 =>
          .store (t := i32) (.var n_nl.1) (.var p2.1)
          (.let_ { sig := [i64, i64], code := .add i64, args := (.var rawCtx, .imm 36#64, ()) }
            fun p3 =>
          .load i32 (.var p3.1) fun nh =>
          .let_ { sig := [i32], code := .sext 32 64, args := (.imm 32#32, ()) } fun s32 =>
          .let_ { sig := [i64, i64], code := .lshr i64, args := (.var bits.1, .var s32.1, ()) }
            fun hi64 =>
          .let_ { sig := [i64], code := .trunc 64 32, args := (.var hi64.1, ()) } fun hi32 =>
          .let_ { sig := [i32, i32], code := .add i32, args := (.var nh, .var hi32.1, ()) }
            fun nh1 =>
          .let_ { sig := [i32, i32], code := .add i32, args := (.var nh1.1, .var carry.1, ()) }
            fun nh2 =>
          .let_ { sig := [i64, i64], code := .add i64, args := (.var rawCtx, .imm 36#64, ()) }
            fun p4 =>
          .store (t := i32) (.var nh2.1) (.var p4.1)
          (.let_ { sig := [i64, i64], code := .add i64, args := (.var rawCtx, .imm 104#64, ()) }
            fun p5 =>
          .load i32 (.var p5.1) fun num32 =>
          .let_ { sig := [i32], code := .zext 32 64, args := (.var num32, ()) } fun num64 =>
          .group (sig := [[i64]])
            (fun _ => .cons (fun posA =>
              .let_ { sig := [i64, i64], code := .sub i64,
                      args := (.var len, .var posA.1, ()) } fun rem0 =>
              .let_ { sig := [i32], code := .sext 32 64, args := (.imm 6#32, ()) } fun s6 =>
              .let_ { sig := [i64, i64], code := .lshr i64, args := (.var rem0.1, .var s6.1, ()) }
                fun nblk =>
              .group (sig := [[i64, i64]])
                (fun _ => .cons (fun xs2 =>
                  .group (sig := [[]])
                    (fun _ => .cons (fun _ =>
                      .call "bssl_memzero_u8" (as := [i64, i64]) (bs := [])
                        (.var kptr, .imm 256#64, ()) fun _ =>
                      .call "bssl_memzero_u8" (as := [i64, i64]) (bs := [])
                        (.var wptr, .imm 256#64, ()) fun _ => .jump doneW ()) .nil)
                    (fun Js3 =>
                      .let_ { sig := [i64, i64], code := .cmp .ugt i64 .bool rfl,
                              args := (.var xs2.2.1, .imm 0#64, ()) } fun c3 =>
                      .jnz (.var c3.1)
                        (.let_ { sig := [i64, i64], code := .add i64,
                                 args := (.var rawCtx, .imm 40#64, ()) } fun d0 =>
                         .let_ { sig := [i32], code := .sext 32 64, args := (.imm 0#32, ()) }
                           fun z0 =>
                         .let_ { sig := [i64, i64], code := .add i64,
                                 args := (.var d0.1, .var z0.1, ()) } fun d00 =>
                         .let_ { sig := [i64, i64], code := .add i64,
                                 args := (.var dataPtr, .var xs2.1, ()) } fun dp =>
                         .call "bssl_memcpy_u8" (as := [i64, i64, i64]) (bs := [])
                           (.var d00.1, .var dp.1, .var xs2.2.1, ()) fun _ =>
                         .let_ { sig := [i64], code := .trunc 64 32, args := (.var xs2.2.1, ()) }
                           fun r32 =>
                         .let_ { sig := [i64, i64], code := .add i64,
                                 args := (.var rawCtx, .imm 104#64, ()) } fun pnum =>
                         .store (t := i32) (.var r32.1) (.var pnum.1) (.jump Js3.1 ()))
                        (.jump Js3.1 ()))) .nil)
                (fun Js2 =>
                  .let_ { sig := [i64, i64], code := .cmp .ugt i64 .bool rfl,
                          args := (.var nblk.1, .imm 0#64, ()) } fun c2 =>
                  .jnz (.var c2.1)
                    (.let_ { sig := [i32], code := .sext 32 64, args := (.imm 0#32, ()) } fun z0 =>
                     .let_ { sig := [i64, i64], code := .mul i64,
                             args := (.var z0.1, .imm 4#64, ()) } fun z4 =>
                     .let_ { sig := [i64, i64], code := .add i64,
                             args := (.var rawCtx, .var z4.1, ()) } fun hp =>
                     .let_ { sig := [i64, i64], code := .add i64,
                             args := (.var dataPtr, .var posA.1, ()) } fun dp =>
                     .call "sha256_compress_blocks" (as := [i64, i64, i64, i64, i64]) (bs := [])
                       (.var hp.1, .var dp.1, .var nblk.1, .var kptr, .var wptr, ()) fun _ =>
                     .let_ { sig := [i32], code := .sext 32 64, args := (.imm 6#32, ()) } fun s6' =>
                     .let_ { sig := [i64, i64], code := .shl i64,
                             args := (.var nblk.1, .var s6'.1, ()) } fun b64 =>
                     .let_ { sig := [i64, i64], code := .add i64,
                             args := (.var posA.1, .var b64.1, ()) } fun pos2 =>
                     .let_ { sig := [i64, i64], code := .sub i64,
                             args := (.var len, .var pos2.1, ()) } fun rem2 =>
                     .jump Js2.1 (.var pos2.1, .var rem2.1, ()))
                    (.jump Js2.1 (.var posA.1, .var rem0.1, ())))) .nil)
            (fun JsA =>
              .let_ { sig := [i64, i64], code := .cmp .ne i64 .bool rfl,
                      args := (.var num64.1, .imm 0#64, ()) } fun cnum =>
              .jnz (.var cnum.1)
                (.let_ { sig := [i64, i64], code := .sub i64,
                         args := (.imm 64#64, .var num64.1, ()) } fun need =>
                 .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool rfl,
                         args := (.var len, .var need.1, ()) } fun clt =>
                 .jnz (.var clt.1)
                   (.let_ { sig := [i64, i64], code := .add i64,
                            args := (.var rawCtx, .imm 40#64, ()) } fun d0 =>
                    .let_ { sig := [i64, i64], code := .add i64,
                            args := (.var d0.1, .var num64.1, ()) } fun dn =>
                    .call "bssl_memcpy_u8" (as := [i64, i64, i64]) (bs := [])
                      (.var dn.1, .var dataPtr, .var len, ()) fun _ =>
                    .let_ { sig := [i64, i64], code := .add i64,
                            args := (.var num64.1, .var len, ()) } fun nsum =>
                    .let_ { sig := [i64], code := .trunc 64 32, args := (.var nsum.1, ()) }
                      fun nsum32 =>
                    .let_ { sig := [i64, i64], code := .add i64,
                            args := (.var rawCtx, .imm 104#64, ()) } fun pnum =>
                    .store (t := i32) (.var nsum32.1) (.var pnum.1)
                    (.call "bssl_memzero_u8" (as := [i64, i64]) (bs := [])
                      (.var kptr, .imm 256#64, ()) fun _ =>
                     .call "bssl_memzero_u8" (as := [i64, i64]) (bs := [])
                      (.var wptr, .imm 256#64, ()) fun _ => .ret ()))
                   (.let_ { sig := [i64, i64], code := .add i64,
                            args := (.var rawCtx, .imm 40#64, ()) } fun d0 =>
                    .let_ { sig := [i64, i64], code := .add i64,
                            args := (.var d0.1, .var num64.1, ()) } fun dn =>
                    .call "bssl_memcpy_u8" (as := [i64, i64, i64]) (bs := [])
                      (.var dn.1, .var dataPtr, .var need.1, ()) fun _ =>
                    .let_ { sig := [i32], code := .sext 32 64, args := (.imm 0#32, ()) } fun z0 =>
                    .let_ { sig := [i64, i64], code := .mul i64,
                            args := (.var z0.1, .imm 4#64, ()) } fun z4 =>
                    .let_ { sig := [i64, i64], code := .add i64,
                            args := (.var rawCtx, .var z4.1, ()) } fun hp =>
                    .let_ { sig := [i64, i64], code := .add i64,
                            args := (.var rawCtx, .imm 40#64, ()) } fun d0' =>
                    .let_ { sig := [i32], code := .sext 32 64, args := (.imm 0#32, ()) } fun z0' =>
                    .let_ { sig := [i64, i64], code := .add i64,
                            args := (.var d0'.1, .var z0'.1, ()) } fun d00 =>
                    .call "sha256_compress_w" (as := [i64, i64, i64, i64]) (bs := [])
                      (.var hp.1, .var d00.1, .var kptr, .var wptr, ()) fun _ =>
                    .let_ { sig := [i64, i64], code := .add i64,
                            args := (.var rawCtx, .imm 104#64, ()) } fun pnum =>
                    .store (t := i32) (.imm 0#32) (.var pnum.1)
                      (.jump JsA.1 (.var need.1, ()))))
                (.jump JsA.1 (.imm 0#64, ())))))) .nil)
        (fun JsC =>
          .let_ { sig := [i64, i64], code := .add i64, args := (.var rawCtx, .imm 32#64, ()) }
            fun p2 =>
          .load i32 (.var p2.1) fun nl' =>
          .let_ { sig := [i32, i32], code := .cmp .ult i32 .bool rfl,
                  args := (.var n_nl.1, .var nl', ()) } fun cc =>
          .jnz (.var cc.1) (.jump JsC.1 (.imm 1#32, ())) (.jump JsC.1 (.imm 0#32, ())))) :
    wpRoInd ro Γ Ψ
      (fun r m_out => ∃ m', (Eq m' ⋆ region wptr 256) m_out ∧
        (fun r m_out => ∃ m', (Eq m' ⋆ region kptr 256) m_out ∧ Q r m') r m')
      X' e m5 := by
  subst he; dsimp only [BsslSha256CtxMem] at hm5
  have hlenEq : BitVec.ofNat 64 dataBs.length = len := by rw [hdl]; simp
  have hdataLt : dataBs.length < 2 ^ 64 := by omega
  let r := acc.length % 64
  have hrLt : r < 64 := Nat.mod_lt _ (by decide)
  have htl : (HmacHkdf.sha256Tail acc).length = r := HmacHkdf.sha256Tail_length acc
  have hr64 : BitVec.setWidth 64 (BitVec.ofNat 32 r) = BitVec.ofNat 64 r := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : r < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : r < 2 ^ 64)]
  have hw256 : region wptr 256 = (region wptr 64 ⋆ region (wptr + 64#64) 192) := by
    rw [show (256 : Nat) = 64 + 192 from rfl, region_split (by decide)]
  have hbits := sha256_bits_add_nl_nh acc.length dataBs.length h64
  dsimp only at hbits; rw [hlenEq] at hbits
  sym => fstep; fstep; fstep; fstep; fstep; fstep; fstep; tactic =>
    let InvCarry : Tup Val [i32] → Mem 64 → Prop := fun xs ml =>
      xs = (if (BitVec.ofNat 32 (acc.length * 8) +
          BitVec.setWidth 32 (len <<< 3 &&& 0xffffffff#64)).ult
          (BitVec.ofNat 32 (acc.length * 8)) then 1#32 else 0#32, ()) ∧ ml = m5
    refine wpRoInd_group1 (ts := [i32]) InvCarry
      (fun _ _ => by
        sym =>
          fsteps_nogrp
          · tactic =>
              have ht : (BitVec.ofNat 32 (acc.length * 8) +
                  BitVec.setWidth 32 (len <<< 3 &&& 0xffffffff#64)).ult
                  (BitVec.ofNat 32 (acc.length * 8)) = true := by
                simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_setWidth,
                  decide_eq_true_eq, Nat.add_mod_mod, Nat.mod_add_mod]
                exact hc
              exact ⟨by rw [ht]; simp, rfl⟩
          · tactic =>
              have hf : (BitVec.ofNat 32 (acc.length * 8) +
                  BitVec.setWidth 32 (len <<< 3 &&& 0xffffffff#64)).ult
                  (BitVec.ofNat 32 (acc.length * 8)) = false := by
                simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_setWidth,
                  decide_eq_false_iff_not, Nat.add_mod_mod, Nat.mod_add_mod]
                exact hc
              exact ⟨by rw [hf]; simp, rfl⟩)
      (fun _ _ _ hInvC => ?_)
    rcases hInvC with ⟨rfl, rfl⟩
    sym =>
      fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
      fstep
      tactic =>
      rename_i m_nh hm_nh
      rw [hbits.2, hbits.1] at hm_nh
      let InvAligned : Tup Val [i64] → Mem 64 → Prop := fun xs ml =>
        ∃ (acc1 : List UInt8) (pos : Nat),
          xs = (BitVec.ofNat 64 pos, ()) ∧ pos ≤ dataBs.length ∧ acc1.length % 64 = 0 ∧
          acc ++ dataBs = acc1 ++ dataBs.drop pos ∧
          (array (t := i32) rawCtx (HmacHkdf.sha256Chain acc1).toWords ⋆
            cell (t := i32) (rawCtx + 32#64)
              (BitVec.ofNat 32 ((acc.length + dataBs.length) * 8)) ⋆
            cell (t := i32) (rawCtx + 36#64)
              (BitVec.ofNat 32 ((acc.length + dataBs.length) * 8 / 2 ^ 32)) ⋆
            region (rawCtx + 40#64) 64 ⋆ cell (t := i32) (rawCtx + 104#64) 0#32 ⋆
            cell (t := i32) (rawCtx + 108#64) 32#32 ⋆ array (t := i32) kptr HmacHkdf.KList ⋆
            region wptr 256 ⋆ Eq (dataBs.At dataPtr) ⋆ Eq m_rest) ml
      refine wpRoInd_group1 InvAligned (fun J hJ => ?_) (fun _ _ ml hInvA => ?_)
      · by_cases hr0 : r = 0
        · have hneF : BitVec.setWidth 64 (BitVec.ofNat 32 r) = 0#64 := by rw [hr64, hr0]
          sym => fsteps_nogrp; tactic =>
            refine ⟨acc, 0, rfl, Nat.zero_le _, hr0, by simp, ?_⟩
            have htn : HmacHkdf.sha256Tail acc = [] :=
              List.eq_nil_of_length_eq_zero (by rw [htl, hr0])
            have hr0' : acc.length % 64 = 0 := hr0
            rw [htn, eq_nil_At_eq_emp, hr0', show (64 : Nat) - 0 = 64 from rfl,
              show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
              show BitVec.ofNat 32 0 = 0#32 from rfl] at hm_nh
            fperm hm_nh
        · have hneT : BitVec.setWidth 64 (BitVec.ofNat 32 r) ≠ 0#64 := by
            rw [hr64]; intro hz
            have := congrArg BitVec.toNat hz
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r < 2 ^ 64)] at this
            exact hr0 this
          let need := 64 - r
          have hneedEq : 64#64 - BitVec.setWidth 64 (BitVec.ofNat 32 r) =
              BitVec.ofNat 64 need := by
            rw [hr64]; exact bv64_sub_ofNat (a := 64) (b := r) (by omega) (by decide)
          by_cases hlt : dataBs.length < need
          · sym => fsteps_nogrp; tactic =>
              have hregSp : region (rawCtx + 40#64 + BitVec.ofNat 64 r) (64 - r) =
                  (region (rawCtx + 40#64 + BitVec.ofNat 64 r) dataBs.length ⋆
                   region (rawCtx + 40#64 + BitVec.ofNat 64 (r + dataBs.length))
                     (64 - (r + dataBs.length))) := by
                rw [show 64 - r = dataBs.length + (64 - (r + dataBs.length)) by omega,
                  region_split (by omega),
                  show rawCtx + 40#64 + BitVec.ofNat 64 r + BitVec.ofNat 64 dataBs.length =
                    rawCtx + 40#64 + BitVec.ofNat 64 (r + dataBs.length) from by
                    rw [BitVec.add_assoc, bv64_add_ofNat (by omega)]]
              rw [hregSp] at hm_nh
              rw [show BitVec.setWidth 64 (BitVec.ofNat 32 (acc.length % 64)) =
                    BitVec.ofNat 64 r from hr64,
                show dataPtr = dataPtr + BitVec.ofNat 64 0 from (BitVec.add_zero _).symm,
                ← hlenEq]
              refine sha256_upd_memcpy_slice hCopy
                (dstPtr := rawCtx + 40#64 + BitVec.ofNat 64 r) (dataPtr := dataPtr)
                (dataBs := dataBs) (off := 0) (n := dataBs.length) (by omega) hdataLt
                (by fperm hm_nh) fun m1 hm1 => ?_
              rw [hlenEq]
              simp only [List.drop_zero, List.take_length] at hm1
              have hshort := HmacHkdf.sha256Chain_append_short acc dataBs (by omega)
              have hm1' := sep_bytes_merge (p := rawCtx + 40#64)
                (xs := HmacHkdf.sha256Tail acc) (ys := dataBs) (by omega)
                (by rw [htl]; fperm hm1)
              rw [← hshort.2] at hm1'; clear hm1
              sym => fsteps_nogrp; tactic =>
                rename_i m2 hm2
                have hnumEq : BitVec.setWidth 32
                    (BitVec.ofNat 64 r + len) =
                    BitVec.ofNat 32 ((acc ++ dataBs).length % 64) := by
                  rw [← hlenEq, bv64_add_ofNat (by omega)]
                  apply BitVec.eq_of_toNat_eq
                  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, List.length_append,
                    Nat.mod_eq_of_lt (by omega : r + dataBs.length < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega : r + dataBs.length < 2 ^ 32)]
                  omega
                have hmodEq : (acc ++ dataBs).length % 64 = r + dataBs.length := by
                  simp only [List.length_append]; omega
                have hctx : (BsslSha256CtxMem (acc ++ dataBs) rawCtx ⋆
                    array (t := i32) kptr HmacHkdf.KList ⋆ region wptr 256 ⋆
                    Eq (dataBs.At dataPtr) ⋆ Eq m_rest) m2 := by
                  dsimp only [BsslSha256CtxMem]
                  rw [hshort.1, ← hnumEq, hmodEq, List.length_append]; fperm hm2
                have hmk : (region kptr 256 ⋆ (region wptr 256 ⋆
                    (BsslSha256CtxMem (acc ++ dataBs) rawCtx ⋆ Eq (dataBs.At dataPtr) ⋆
                      Eq m_rest))) m2 :=
                  HmacHkdf.sep_array_to_region (t := i32) (n := 256)
                    (by rw [HmacHkdf.KList_length]; rfl) (by decide) (by fperm hctx)
                refine wpRoInd_call_m hZero ⟨_, by dsimp only [Arg.val]; exact hmk,
                  fun m6 hm6 => ?_⟩
                dsimp only [Arg.val] at hm6
                refine wpRoInd_call_m hZero ⟨_, by dsimp only [Arg.val]; fperm hm6,
                  fun m7 hm7 => ?_⟩
                dsimp only [Arg.val] at hm7
                rw [show (256#64 : BitVec 64).toNat = 256 from rfl] at hm7
                have hrW := eq_At_to_region_sep (p := wptr) (bs := List.replicate 256 0) (n := 256)
                  (List.length_replicate ..) (by fperm hm7)
                have hrK := eq_At_to_region_sep (p := kptr) (bs := List.replicate 256 0) (n := 256)
                  (List.length_replicate ..) (by fperm hrW)
                obtain ⟨m8, hm8s, hm8p⟩ := sep_region_reclaim_l (p := wptr) (sz := 256)
                  (by fperm hrK)
                obtain ⟨m9, hm9s, hm9p⟩ := sep_region_reclaim_l (p := kptr) (sz := 256)
                  (by fperm hm8p)
                exact ⟨m8, hm8s, m9, hm9s,
                  hQ m9 (hrepack (BsslSha256CtxMem (acc ++ dataBs) rawCtx) m9 (by fperm hm9p))⟩
          · sym => fsteps_nogrp; tactic =>
              rw [show BitVec.setWidth 64 (BitVec.ofNat 32 (acc.length % 64)) =
                    BitVec.ofNat 64 r from hr64,
                show dataPtr = dataPtr + BitVec.ofNat 64 0 from (BitVec.add_zero _).symm,
                show 64#64 - BitVec.ofNat 64 r = BitVec.ofNat 64 need from by
                  rw [← hr64]; exact hneedEq]
              refine sha256_upd_memcpy_slice hCopy
                (dstPtr := rawCtx + 40#64 + BitVec.ofNat 64 r) (dataPtr := dataPtr)
                (dataBs := dataBs) (off := 0) (n := need) (by omega) hdataLt (by fperm hm_nh)
                fun m1 hm1 => ?_
              simp only [List.drop_zero] at hm1
              have hfull := sep_bytes_merge (p := rawCtx + 40#64)
                (xs := HmacHkdf.sha256Tail acc) (ys := dataBs.take need)
                (by rw [htl, List.length_take_of_le (by omega)]; omega) (by rw [htl]; fperm hm1)
              rw [hw256] at hfull
              sym => fsteps_nogrp; tactic =>
                refine wpRoInd_call_m hCompW ⟨HmacHkdf.sha256Chain acc,
                  HmacHkdf.sha256Tail acc ++ dataBs.take need, _,
                  by rw [List.length_append, htl, List.length_take_of_le (by omega)]; omega,
                  (by dsimp only [Arg.val]
                      rw [show rawCtx + BitVec.signExtend 64 0#32 * 4#64 = rawCtx from by simp,
                        show rawCtx + 40#64 + BitVec.signExtend 64 0#32 = rawCtx + 40#64 from by
                          simp]
                      fperm hfull),
                  fun m2 hm2 => ?_⟩
                dsimp only [Arg.val] at hm2
                rw [show rawCtx + BitVec.signExtend 64 0#32 * 4#64 = rawCtx from by simp,
                  show rawCtx + 40#64 + BitVec.signExtend 64 0#32 = rawCtx + 40#64 from by
                    simp] at hm2
                have hfill := HmacHkdf.sha256Chain_fill_partial acc dataBs (by omega)
                dsimp only at hfill
                sym => fsteps_nogrp; tactic =>
                  rename_i m3 hm3
                  have hm3w : (region wptr 64 ⋆ region (wptr + 64#64) 192 ⋆
                      (array (t := i32) rawCtx (HmacHkdf.compressBytes (HmacHkdf.sha256Chain acc)
                        (HmacHkdf.sha256Tail acc ++ dataBs.take need)).toWords ⋆
                       Eq ((HmacHkdf.sha256Tail acc ++ dataBs.take need).At (rawCtx + 40#64)) ⋆
                       array (t := i32) kptr HmacHkdf.KList ⋆
                       cell (t := i32) (rawCtx + 32#64)
                         (BitVec.ofNat 32 ((acc.length + dataBs.length) * 8)) ⋆
                       cell (t := i32) (rawCtx + 36#64)
                         (BitVec.ofNat 32 ((acc.length + dataBs.length) * 8 / 2 ^ 32)) ⋆
                       cell (t := i32) (rawCtx + 104#64) 0#32 ⋆
                       cell (t := i32) (rawCtx + 108#64) 32#32 ⋆
                       Eq (dataBs.At dataPtr) ⋆ Eq m_rest)) m3 := by fperm hm3
                  rw [← hw256] at hm3w
                  have hr64' := eq_At_to_region_sep (p := rawCtx + 40#64)
                    (bs := HmacHkdf.sha256Tail acc ++ dataBs.take need) (n := 64)
                    (by rw [List.length_append, htl, List.length_take_of_le (by omega)]; omega)
                    (by fperm hm3w)
                  refine ⟨acc ++ dataBs.take need, need, rfl, by omega,
                    hfill.1, hfill.2.2, ?_⟩
                  rw [hfill.2.1]; fperm hr64'
      · rcases hInvA with ⟨acc1, pos, rfl, hposLe, hal1, happ, hml⟩
        exact sha256_upd_finish_wp hCompB hCopy hZero hdoneW hdoneK hQ hrepack hdl h64 hposLe
          hal1 happ hml _ _ _ rfl

/-- WP soundness proof for `bssl_md_sha256_update` against `bsslMdSha256UpdateSpec`. -/
public theorem bssl_md_sha256_update_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hInitK : Γ.Has "sha256_init_k" HmacHkdf.sha256InitKSpec)
    (hCompW : Γ.Has "sha256_compress_w" HmacHkdf.sha256CompressWSpec)
    (hCompB : Γ.Has "sha256_compress_blocks" HmacHkdf.sha256CompressBlocksSpec)
    (hCopy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ xs m Q X, bsslMdSha256UpdateSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_md_sha256_update_body xs m Q X := by
  rintro ⟨rawCtx, dataPtr, len, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wpRoInd, bssl_md_sha256_update_body, bsslMdSha256UpdateSpec] at hspec ⊢
  by_cases h0 : len = 0#64
  · subst h0; rw [ite_eq_left rfl] at hspec
    sym => fsteps_nogrp
  · rw [ite_eq_right h0] at hspec
    sym => fsteps_nogrp; tactic =>
      rename_i m_w pk_w _ _ hm_w
      rcases hspec with ⟨acc, dataBs, R, hdl, h64, hm, hread, hQ⟩
      obtain ⟨m_rest, hm_ext, hrepack⟩ := digest_frame_ram_extract hm hread
      refine bind_sha256_kw hInitK hm_ext ‹(Eq m ⋆ bytes _ _) _› hm_w (by omega) (by omega)
        fun kptr wptr hkEq hwEq m5 hm5 => ?_
      subst hkEq hwEq
      exact sha256_upd_post_kw_wp hCompW hCompB hCopy hZero ‹_› ‹_› hQ hrepack hdl h64
        (by fperm hm5) _ _ rfl

#assert_std3 bssl_md_sha256_update_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Digest.Digests
