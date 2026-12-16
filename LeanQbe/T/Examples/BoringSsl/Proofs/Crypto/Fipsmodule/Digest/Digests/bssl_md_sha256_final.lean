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
# FrameCalc WP Proof of `bssl_md_sha256_final`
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

/-- WP soundness proof for `bssl_md_sha256_final` against `bsslMdSha256FinalSpec`. -/
public theorem bssl_md_sha256_final_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hInitK : Γ.Has "sha256_init_k" HmacHkdf.sha256InitKSpec)
    (hCompW : Γ.Has "sha256_compress_w" HmacHkdf.sha256CompressWSpec)
    (hStoreBe : Γ.Has "sha256_store_be" HmacHkdf.sha256StoreBeSpec)
    (hU64Be : Γ.Has "bssl_store_u64_be" bsslStoreU64BeSpec)
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ xs m Q X, bsslMdSha256FinalSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_md_sha256_final_body xs m Q X := by
  rintro ⟨out32, rawCtx, ⟨⟩⟩ m Q X ⟨acc, R, h61, hm, hQ⟩
  dsimp only [Func.wpRoInd, bssl_md_sha256_final_body]
  sym => fsteps_nogrp; tactic =>
    rename_i m_w pk_w _ _ hm_w
    refine bind_sha256_kw hInitK hm ‹(Eq m ⋆ bytes _ _) _› hm_w (by omega) (by omega)
      fun kptr wptr hkEq hwEq m5 hm5 => ?_
    subst hkEq hwEq; dsimp only [BsslSha256CtxMem] at hm5
    let r := acc.length % 64; have hrLt : r < 64 := Nat.mod_lt _ (by decide)
    have htl : (HmacHkdf.sha256Tail acc).length = r := HmacHkdf.sha256Tail_length acc
    have hr64 : BitVec.setWidth 64 (BitVec.ofNat 32 r) = BitVec.ofNat 64 r := by
      apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : r < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : r < 2 ^ 64)]
    have hadd1 : BitVec.ofNat 64 r + 1#64 = BitVec.ofNat 64 (r + 1) :=
      bv64_add_ofNat (a := r) (b := 1) (by omega)
    have hw256 : region wptr 256 = (region wptr 64 ⋆ region (wptr + 64#64) 192) := by
      rw [show (256 : Nat) = 64 + 192 from rfl, region_split (by decide)]
    have hsp1 : region (rawCtx + 40#64 + BitVec.ofNat 64 r) (64 - r) =
        (region (rawCtx + 40#64 + BitVec.ofNat 64 r) 1 ⋆
         region (rawCtx + 40#64 + BitVec.ofNat 64 r + 1#64) (63 - r)) := by
      rw [show 64 - r = 1 + (63 - r) by omega, region_split (by omega)]
    rw [hsp1] at hm5
    have hm5c := sep_mono (fun _ hf => region_to_cell_bits (b := 1) hf)
      (by fperm hm5 : (region (rawCtx + 40#64 + BitVec.ofNat 64 r) 1 ⋆ _) m5)
    rw [sep_ex_l] at hm5c; obtain ⟨b80, hm5c⟩ := hm5c
    change (cell (t := i8) (rawCtx + 40#64 + BitVec.ofNat 64 r) b80 ⋆ _) m5 at hm5c; clear hm5
    have hptr : rawCtx + 40 + (BitVec.setWidth 64 (BitVec.ofNat 32 r) + 1) =
        rawCtx + 40#64 + BitVec.ofNat 64 (r + 1) := by
      rw [hr64, show (1 : BitVec 64) = 1#64 from rfl, hadd1]; rfl
    sym =>
      fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
      tactic =>
        rename_i m_x80 hm_x80
        have hblk80 : (Eq ((HmacHkdf.sha256Tail acc ++ [0x80]).At (rawCtx + 40#64)) ⋆
            region (rawCtx + 40#64 + BitVec.ofNat 64 (r + 1)) (63 - r) ⋆
            array (t := i32) rawCtx (HmacHkdf.sha256Chain acc).toWords ⋆
            cell (t := i32) (rawCtx + 32#64) (BitVec.ofNat 32 (acc.length * 8)) ⋆
            cell (t := i32) (rawCtx + 36#64) (BitVec.ofNat 32 (acc.length * 8 / 2 ^ 32)) ⋆
            cell (t := i32) (rawCtx + 104#64) (BitVec.ofNat 32 r) ⋆
            cell (t := i32) (rawCtx + 108#64) 32#32 ⋆
            array (t := i32) kptr HmacHkdf.KList ⋆ region wptr 256 ⋆ region out32 32 ⋆ R)
            m_x80 := by
          have hx : (cell (t := i8) (rawCtx + 40#64 + BitVec.ofNat 64 r) 0x80#8 ⋆
              Eq ((HmacHkdf.sha256Tail acc).At (rawCtx + 40#64)) ⋆
              region (rawCtx + 40#64 + BitVec.ofNat 64 r + 1#64) (63 - r) ⋆
              array (t := i32) rawCtx (HmacHkdf.sha256Chain acc).toWords ⋆
              cell (t := i32) (rawCtx + 32#64) (BitVec.ofNat 32 (acc.length * 8)) ⋆
              cell (t := i32) (rawCtx + 36#64) (BitVec.ofNat 32 (acc.length * 8 / 2 ^ 32)) ⋆
              cell (t := i32) (rawCtx + 104#64) (BitVec.ofNat 32 r) ⋆
              cell (t := i32) (rawCtx + 108#64) 32#32 ⋆
              array (t := i32) kptr HmacHkdf.KList ⋆ region wptr 256 ⋆ region out32 32 ⋆ R)
              m_x80 := by fperm hm_x80
          rw [show cell (t := i8) (rawCtx + 40#64 + BitVec.ofNat 64 r) 0x80#8 =
            Eq ([(0x80 : UInt8)].At (rawCtx + 40#64 + BitVec.ofNat 64 r)) from
            (byte_At_eq_cell_i8 _ 0x80).symm] at hx
          have hm' := sep_bytes_merge (p := rawCtx + 40#64) (xs := HmacHkdf.sha256Tail acc)
            (ys := [0x80]) (by simp [htl]; omega) (by rw [htl]; fperm hx)
          rw [show rawCtx + 40#64 + BitVec.ofNat 64 (r + 1) =
            rawCtx + 40#64 + BitVec.ofNat 64 r + 1#64 from by
              rw [← hadd1, ← BitVec.add_assoc]]; fperm hm'
        let Inv : Tup Val [i64] → Mem 64 → Prop := fun xs ml =>
          ∃ (st : HmacHkdf.State) (pfx : List UInt8),
            xs = (BitVec.ofNat 64 pfx.length, ()) ∧ pfx.length ≤ 56 ∧
            HmacHkdf.sha256 acc = HmacHkdf.compressBytes st
              (pfx ++ List.replicate (56 - pfx.length) (0 : UInt8) ++
                HmacHkdf.u64ToBEBytes (acc.length * 8)) ∧
            (array (t := i32) rawCtx st.toWords ⋆ Eq (pfx.At (rawCtx + 40#64)) ⋆
              region (rawCtx + 40#64 + BitVec.ofNat 64 pfx.length) (56 - pfx.length) ⋆
              region (rawCtx + 96#64) 8 ⋆
              cell (t := i32) (rawCtx + 32#64) (BitVec.ofNat 32 (acc.length * 8)) ⋆
              cell (t := i32) (rawCtx + 36#64) (BitVec.ofNat 32 (acc.length * 8 / 2 ^ 32)) ⋆
              cell (t := i32) (rawCtx + 104#64) (BitVec.ofNat 32 r) ⋆
              cell (t := i32) (rawCtx + 108#64) 32#32 ⋆
              array (t := i32) kptr HmacHkdf.KList ⋆ region wptr 256 ⋆ region out32 32 ⋆ R) ml
        refine wpRoInd_group1 Inv (fun J hJ => ?_) (fun _ _ ml hInv => ?_)
        · sym =>
            fsteps_nogrp
            · tactic =>
                have h56 : ¬ (r < 56) := by
                  simp only [show (56 : BitVec 64).toNat = 56 from rfl,
                    show (1 : BitVec 64).toNat = 1 from rfl] at hc; omega
                have hsub64 : (64 - (BitVec.setWidth 64 (BitVec.ofNat 32 r) + 1)) =
                    BitVec.ofNat 64 (63 - r) := by
                  rw [hr64, show (1 : BitVec 64) = 1#64 from rfl, hadd1,
                    show 63 - r = 64 - (r + 1) by omega]
                  exact bv64_sub_ofNat (a := 64) (b := r + 1) (by omega) (by decide)
                refine wpRoInd_call_m hZero ⟨_,
                  (by dsimp only [Arg.val]; rw [hptr, hsub64, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega : 63 - r < 2 ^ 64)]; fperm hblk80),
                  fun m_z2 hm_z2 => ?_⟩
                dsimp only [Arg.val] at hm_z2
                rw [hptr, hsub64, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : 63 - r < 2 ^ 64)] at hm_z2
                have hm_b1 := sep_bytes_merge (p := rawCtx + 40#64)
                  (xs := HmacHkdf.sha256Tail acc ++ [0x80]) (ys := List.replicate (63 - r) 0)
                  (by simp [htl]; omega)
                  (by simp only [List.length_append, List.length_singleton, htl]; fperm hm_z2)
                rw [hw256] at hm_b1
                sym => fsteps_nogrp; tactic =>
                  have hcw1 : (array (t := i32) rawCtx (HmacHkdf.sha256Chain acc).toWords ⋆
                      Eq ((HmacHkdf.sha256Tail acc ++ [0x80] ++ List.replicate (63 - r) 0).At
                        (rawCtx + 40#64)) ⋆ array (t := i32) kptr HmacHkdf.KList ⋆ region wptr 64 ⋆
                      (region (wptr + 64#64) 192 ⋆
                       cell (t := i32) (rawCtx + 32#64) (BitVec.ofNat 32 (acc.length * 8)) ⋆
                       cell (t := i32) (rawCtx + 36#64)
                         (BitVec.ofNat 32 (acc.length * 8 / 2 ^ 32)) ⋆
                       cell (t := i32) (rawCtx + 104#64) (BitVec.ofNat 32 r) ⋆
                       cell (t := i32) (rawCtx + 108#64) 32#32 ⋆ region out32 32 ⋆ R)) m_z2 := by
                    fperm hm_b1
                  refine wpRoInd_call_m hCompW ⟨HmacHkdf.sha256Chain acc,
                    HmacHkdf.sha256Tail acc ++ [0x80] ++ List.replicate (63 - r) 0, _,
                    by simp [htl]; omega,
                    (by dsimp only [Arg.val]
                        rw [show rawCtx + BitVec.signExtend 64 0 * 4 = rawCtx from by simp,
                          show rawCtx + 40 + BitVec.signExtend 64 0 = rawCtx + 40#64 from by simp]
                        exact hcw1),
                    fun m_cw1 hm_cw1 => ?_⟩
                  dsimp only [Arg.val] at hm_cw1
                  rw [show rawCtx + BitVec.signExtend 64 0 * 4 = rawCtx from by simp,
                    show rawCtx + 40 + BitVec.signExtend 64 0 = rawCtx + 40#64 from by simp]
                    at hm_cw1
                  have hm_cw1w : (region wptr 64 ⋆ region (wptr + 64#64) 192 ⋆
                      (array (t := i32) rawCtx (HmacHkdf.compressBytes (HmacHkdf.sha256Chain acc)
                        (HmacHkdf.sha256Tail acc ++ [0x80] ++ List.replicate (63 - r) 0)).toWords ⋆
                       Eq ((HmacHkdf.sha256Tail acc ++ [0x80] ++ List.replicate (63 - r) 0).At
                         (rawCtx + 40#64)) ⋆ array (t := i32) kptr HmacHkdf.KList ⋆
                       cell (t := i32) (rawCtx + 32#64) (BitVec.ofNat 32 (acc.length * 8)) ⋆
                       cell (t := i32) (rawCtx + 36#64)
                         (BitVec.ofNat 32 (acc.length * 8 / 2 ^ 32)) ⋆
                       cell (t := i32) (rawCtx + 104#64) (BitVec.ofNat 32 r) ⋆
                       cell (t := i32) (rawCtx + 108#64) 32#32 ⋆ region out32 32 ⋆ R)) m_cw1 := by
                    fperm hm_cw1
                  rw [← hw256] at hm_cw1w
                  have hr64' := eq_At_to_region_sep (p := rawCtx + 40#64)
                    (bs := HmacHkdf.sha256Tail acc ++ [0x80] ++ List.replicate (63 - r) 0) (n := 64)
                    (by simp [htl]; omega) (by fperm hm_cw1w)
                  rw [show region (rawCtx + 40#64) 64 =
                    (region (rawCtx + 40#64) 56 ⋆ region (rawCtx + 96#64) 8) from by
                      change region (rawCtx + 40#64) (56 + 8) = _
                      rw [region_split (by decide), BitVec.add_assoc]; rfl] at hr64'
                  have hf : HmacHkdf.sha256 acc = HmacHkdf.compressBytes
                      (HmacHkdf.compressBytes (HmacHkdf.sha256Chain acc)
                        (HmacHkdf.sha256Tail acc ++ [0x80] ++ List.replicate (63 - r) 0))
                      ([] ++ List.replicate (56 - ([] : List UInt8).length) (0 : UInt8) ++
                        HmacHkdf.u64ToBEBytes (acc.length * 8)) := by
                    have h := HmacHkdf.sha256_eq_stream_final acc
                    dsimp only at h; rw [htl, ite_eq_right h56] at h; simpa using h
                  sym => fsteps_nogrp; tactic =>
                    refine ⟨HmacHkdf.compressBytes (HmacHkdf.sha256Chain acc)
                      (HmacHkdf.sha256Tail acc ++ [0x80] ++ List.replicate (63 - r) 0),
                      [], rfl, by decide, hf, ?_⟩
                    simp only [List.length_nil, Nat.sub_zero, eq_nil_At_eq_emp, BitVec.add_zero]
                    fperm hr64'
            · tactic =>
                have h56 : r < 56 := by
                  simp only [show (56 : BitVec 64).toNat = 56 from rfl,
                    show (1 : BitVec 64).toNat = 1 from rfl] at hc; omega
                rw [show region (rawCtx + 40#64 + BitVec.ofNat 64 (r + 1)) (63 - r) =
                  (region (rawCtx + 40#64 + BitVec.ofNat 64 (r + 1)) (55 - r) ⋆
                   region (rawCtx + 96#64) 8) from by
                    rw [show 63 - r = (55 - r) + 8 by omega, region_split (by omega),
                      show rawCtx + 40#64 + BitVec.ofNat 64 (r + 1) + BitVec.ofNat 64 (55 - r) =
                        rawCtx + 96#64 from by
                        rw [BitVec.add_assoc, BitVec.add_assoc, bv64_add_ofNat (by omega),
                          show r + 1 + (55 - r) = 56 by omega]; rfl]] at hblk80
                have hpfxL : (HmacHkdf.sha256Tail acc ++ ([0x80] : List UInt8)).length = r + 1 := by
                  simp [htl]
                have hf : HmacHkdf.sha256 acc = HmacHkdf.compressBytes (HmacHkdf.sha256Chain acc)
                    ((HmacHkdf.sha256Tail acc ++ ([0x80] : List UInt8)) ++
                      List.replicate
                        (56 - (HmacHkdf.sha256Tail acc ++ ([0x80] : List UInt8)).length)
                        (0 : UInt8) ++ HmacHkdf.u64ToBEBytes (acc.length * 8)) := by
                  have h := HmacHkdf.sha256_eq_stream_final acc
                  dsimp only at h; rw [htl, ite_eq_left h56] at h
                  simpa [htl, show 56 - (r + 1) = 55 - r by omega, List.append_assoc] using h
                refine ⟨HmacHkdf.sha256Chain acc, HmacHkdf.sha256Tail acc ++ [0x80], ?_,
                  by omega, hf, ?_⟩
                · dsimp only [lift2]; rw [hpfxL, hr64, show (1 : BitVec 64) = 1#64 from rfl, hadd1]
                · simp only [hpfxL, show 56 - (r + 1) = 55 - r by omega]; fperm hblk80
        · rcases hInv with ⟨st, pfx, rfl, hpfxLe, hf, hst_m⟩
          have hsub56 : (56 : BitVec 64) - BitVec.ofNat 64 pfx.length =
              BitVec.ofNat 64 (56 - pfx.length) :=
            bv64_sub_ofNat (a := 56) (b := pfx.length) hpfxLe (by decide)
          sym => fsteps_nogrp; tactic =>
            refine wpRoInd_call_m hZero ⟨_,
              (by dsimp only [Arg.val]; rw [hsub56, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega)]; fperm hst_m),
              fun m_z1 hm_z1 => ?_⟩
            dsimp only [Arg.val] at hm_z1
            rw [hsub56, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hm_z1
            sym => fsteps_nogrp; tactic =>
              refine wpRoInd_call_m hU64Be ⟨_,
                (by dsimp only [Arg.val]
                    rw [show rawCtx + 40 + BitVec.signExtend 64 56 = rawCtx + 96#64 from by
                      rw [BitVec.add_assoc]; rfl]; fperm hm_z1),
                fun m_be hm_be => ?_⟩
              dsimp only [Arg.val] at hm_be
              rw [show rawCtx + 40 + BitVec.signExtend 64 56 = rawCtx + 96#64 from by
                    rw [BitVec.add_assoc]; rfl,
                show (BitVec.signExtend 64 (32 : BitVec 32)).toNat % 64 = 32 from rfl,
                sha256_bits_join acc.length h61, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h61,
                encodeU64BE_eq_sha256_u64ToBEBytes] at hm_be
              have hm_f1 := sep_bytes_merge (p := rawCtx + 40#64) (xs := pfx)
                (ys := List.replicate (56 - pfx.length) (0 : UInt8))
                (by simp only [List.length_replicate]; omega) (by fperm hm_be)
              have hlen56 : (pfx ++ List.replicate (56 - pfx.length) (0 : UInt8)).length = 56 := by
                simp only [List.length_append, List.length_replicate]; omega
              have hm_f2 := sep_bytes_merge (p := rawCtx + 40#64)
                (xs := pfx ++ List.replicate (56 - pfx.length) (0 : UInt8))
                (ys := HmacHkdf.u64ToBEBytes (acc.length * 8))
                (by rw [hlen56, HmacHkdf.u64ToBEBytes_length]; decide)
                (by rw [hlen56, show rawCtx + 40#64 + BitVec.ofNat 64 56 = rawCtx + 96#64 from by
                      rw [BitVec.add_assoc]; rfl]; fperm hm_f1)
              rw [hw256] at hm_f2
              sym => fsteps_nogrp; tactic =>
                have hcw_in : (array (t := i32) rawCtx st.toWords ⋆
                    Eq ((pfx ++ List.replicate (56 - pfx.length) (0 : UInt8) ++
                      HmacHkdf.u64ToBEBytes (acc.length * 8)).At (rawCtx + 40#64)) ⋆
                    array (t := i32) kptr HmacHkdf.KList ⋆ region wptr 64 ⋆
                    (region (wptr + 64#64) 192 ⋆
                     cell (t := i32) (rawCtx + 32#64) (BitVec.ofNat 32 (acc.length * 8)) ⋆
                     cell (t := i32) (rawCtx + 36#64) (BitVec.ofNat 32 (acc.length * 8 / 2 ^ 32)) ⋆
                     cell (t := i32) (rawCtx + 104#64) (BitVec.ofNat 32 r) ⋆
                     cell (t := i32) (rawCtx + 108#64) 32#32 ⋆ region out32 32 ⋆ R)) m_be := by
                  fperm hm_f2
                refine wpRoInd_call_m hCompW ⟨st,
                  pfx ++ List.replicate (56 - pfx.length) (0 : UInt8) ++
                    HmacHkdf.u64ToBEBytes (acc.length * 8), _,
                  (by rw [List.length_append, hlen56, HmacHkdf.u64ToBEBytes_length]),
                  (by dsimp only [Arg.val]
                      rw [show rawCtx + BitVec.signExtend 64 0 * 4 = rawCtx from by simp,
                        show rawCtx + 40 + BitVec.signExtend 64 0 = rawCtx + 40#64 from by simp]
                      exact hcw_in),
                  fun m_cw hm_cw => ?_⟩
                dsimp only [Arg.val] at hm_cw
                rw [show rawCtx + BitVec.signExtend 64 0 * 4 = rawCtx from by simp,
                  show rawCtx + 40 + BitVec.signExtend 64 0 = rawCtx + 40#64 from by simp,
                  ← hf] at hm_cw
                sym => fsteps_nogrp; tactic =>
                  have hsb_in : (region out32 32 ⋆
                      array (t := i32) rawCtx (HmacHkdf.sha256 acc).toWords ⋆
                      (Eq ((pfx ++ List.replicate (56 - pfx.length) (0 : UInt8) ++
                        HmacHkdf.u64ToBEBytes (acc.length * 8)).At (rawCtx + 40#64)) ⋆
                       array (t := i32) kptr HmacHkdf.KList ⋆ region wptr 64 ⋆
                       region (wptr + 64#64) 192 ⋆
                       cell (t := i32) (rawCtx + 32#64) (BitVec.ofNat 32 (acc.length * 8)) ⋆
                       cell (t := i32) (rawCtx + 36#64)
                         (BitVec.ofNat 32 (acc.length * 8 / 2 ^ 32)) ⋆
                       cell (t := i32) (rawCtx + 104#64) (BitVec.ofNat 32 r) ⋆
                       cell (t := i32) (rawCtx + 108#64) 32#32 ⋆ R)) m_cw := by fperm hm_cw
                  refine wpRoInd_call_m hStoreBe ⟨HmacHkdf.sha256 acc, _,
                    (by dsimp only [Arg.val]
                        rw [show rawCtx + BitVec.signExtend 64 0 * 4 = rawCtx from by simp]
                        exact hsb_in),
                    fun m_sb hm_sb => ?_⟩
                  dsimp only [Arg.val] at hm_sb
                  rw [show rawCtx + BitVec.signExtend 64 0 * 4 = rawCtx from by simp] at hm_sb
                  have hm_sbw : (region wptr 64 ⋆ region (wptr + 64#64) 192 ⋆
                      (Eq ((HmacHkdf.sha256 acc).toBEBytes.At out32) ⋆
                       array (t := i32) rawCtx (HmacHkdf.sha256 acc).toWords ⋆
                       Eq ((pfx ++ List.replicate (56 - pfx.length) (0 : UInt8) ++
                         HmacHkdf.u64ToBEBytes (acc.length * 8)).At (rawCtx + 40#64)) ⋆
                       array (t := i32) kptr HmacHkdf.KList ⋆
                       cell (t := i32) (rawCtx + 32#64) (BitVec.ofNat 32 (acc.length * 8)) ⋆
                       cell (t := i32) (rawCtx + 36#64)
                         (BitVec.ofNat 32 (acc.length * 8 / 2 ^ 32)) ⋆
                       cell (t := i32) (rawCtx + 104#64) (BitVec.ofNat 32 r) ⋆
                       cell (t := i32) (rawCtx + 108#64) 32#32 ⋆ R)) m_sb := by fperm hm_sb
                  rw [← hw256] at hm_sbw
                  obtain ⟨ctxBs, hctxL, hm_ctx⟩ := sha256_ctx_parts_to_bytes rawCtx
                    (HmacHkdf.sha256 acc) _ _ _ _
                    (pfx ++ List.replicate (56 - pfx.length) (0 : UInt8) ++
                      HmacHkdf.u64ToBEBytes (acc.length * 8)) _ m_sb
                    (by rw [List.length_append, hlen56, HmacHkdf.u64ToBEBytes_length])
                    (by fperm hm_sbw)
                  have hm_ctxR := eq_At_to_region_sep hctxL hm_ctx
                  refine wpRoInd_call_m hZero ⟨_, by dsimp only [Arg.val]; exact hm_ctxR,
                    fun m_zc hm_zc => ?_⟩
                  dsimp only [Arg.val] at hm_zc
                  rw [show (112 : BitVec 64).toNat = 112 from rfl] at hm_zc
                  refine sha256_kw_cleanup hZero (by fperm hm_zc) fun m7 hm7 => ?_
                  obtain ⟨m8, hm8s, hm8p⟩ :=
                    sep_region_reclaim_l (p := wptr) (sz := 256) (by fperm hm7)
                  obtain ⟨m9, hm9s, hm9p⟩ :=
                    sep_region_reclaim_l (p := kptr) (sz := 256) (by fperm hm8p)
                  refine ‹∀ res m_out, (∃ m', (Eq m' ⋆ region wptr 256) m_out ∧ _) → _› () m7
                    ⟨m8, hm8s, ?_⟩
                  dsimp only [wpRoInd]
                  refine ‹∀ (res : PUnit) m_out, (∃ m', (Eq m' ⋆ region kptr 256) m_out ∧
                    wpRoInd ro Γ Ψ Q X (Expr.ret (rs := []) PUnit.unit) m') → _› () m8
                    ⟨m9, hm9s, ?_⟩
                  exact hQ m9 (by fperm hm9p)

#assert_std3 bssl_md_sha256_final_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Digest.Digests
