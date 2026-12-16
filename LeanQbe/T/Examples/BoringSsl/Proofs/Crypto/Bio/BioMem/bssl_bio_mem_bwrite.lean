/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Bio.BioMem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bio.BioMem
import LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bio.BioMem.Basic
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
# FrameCalc WP Proof of `bssl_bio_mem_bwrite`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bio.BioMem

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bio.BioMem
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Bio.BioMem
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

private theorem bio_bwrite_copy_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {hint : InlineHint} {Q : Post rs} {X : XPost}
    (hCopy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    {bio : BSSL_BIO_MEM} {buf src : List UInt8} {d : BitVec 64} {rd0 wr0 n : Nat}
    {R_bio R : Mem 64 → Prop} {m m0 : Mem 64} {k : Tup Val [] → Expr Val Cont rs}
    (hbufNe : bio.buf ≠ 0#64) (hcap : bio.cap = BitVec.ofNat 64 buf.length) (hrdLe : rd0 ≤ wr0)
    (hwr0 : wr0 ≤ buf.length) (hnLeRem : wr0 + n ≤ buf.length) (hnLeSrc : n ≤ src.length)
    (hbufLt : buf.length < 2 ^ 64) (hsrcLt : src.length < 2 ^ 64)
    (hdisj : m0.inter ro.mem = ∅ → m.inter ro.mem = ∅)
    (hread : BioFrameBytesReadable ro m0 R d src)
    (hm : (Eq (buf.At bio.buf) ⋆ R_bio ⋆ R) m)
    (hk : ∀ m1, let buf' := buf.take wr0 ++ src.take n ++ buf.drop (wr0 + n)
      BioMemWf { bio with rd := BitVec.ofNat 64 rd0, wr := BitVec.ofNat 64 (wr0 + n) } buf' →
      (Eq (buf'.At bio.buf) ⋆ R_bio ⋆ R) m1 → wpRoInd ro Γ Ψ Q X (k ()) m1) :
    wpRoInd ro Γ Ψ Q X (.call (as := [i64, i64, i64]) (bs := []) "bssl_memcpy_u8" (hint := hint)
      (Arg.var (bio.buf + BitVec.ofNat 64 wr0), Arg.var d, Arg.var (BitVec.ofNat 64 n), ()) k)
      m := by
  have hf := sep_slice_focus bio.buf buf buf.length wr0 n (R_bio ⋆ R) m rfl hnLeRem hbufLt
    (by fperm hm)
  have hreg := eq_At_to_region_sep (bs := (buf.drop wr0).take n) (n := n)
    (List.length_take_of_le (by simp; omega)) hf
  let P_mid := Eq ((buf.drop (wr0 + n)).At (bio.buf + BitVec.ofNat 64 wr0 + BitVec.ofNat 64 n)) ⋆
    Eq ((buf.take wr0).At bio.buf) ⋆ R_bio
  have hread' := bioFrameBytes_take_weaken (P := P_mid) hnLeSrc hsrcLt hdisj hread
  refine wpRoInd_call_m hCopy (Or.inr (Or.inr ⟨src.take n, P_mid ⋆ R,
    by dsimp only [Arg.val]; rw [List.length_take_of_le hnLeSrc, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)],
    by dsimp only [Arg.val]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
       dsimp only [P_mid]; fperm hreg,
    hread', fun m1 hm1 => ?_⟩))
  dsimp only [Arg.val, P_mid] at hm1
  have hbm1 := sep_bytes_merge (p := bio.buf) (xs := buf.take wr0) (ys := src.take n)
    (by simp [List.length_take_of_le hnLeSrc]; omega)
    (by rw [List.length_take_of_le hwr0]; fperm hm1)
  have hbm2 := sep_bytes_merge (p := bio.buf) (xs := buf.take wr0 ++ src.take n)
    (ys := buf.drop (wr0 + n)) (by simp [List.length_take_of_le hnLeSrc]; omega)
    (by rw [show bio.buf + BitVec.ofNat 64 (buf.take wr0 ++ src.take n).length =
          bio.buf + BitVec.ofNat 64 wr0 + BitVec.ofNat 64 n from by
          simp only [List.length_append, List.length_take_of_le hwr0,
            List.length_take_of_le hnLeSrc]
          rw [← bv64_add_ofNat (by omega : wr0 + n < 2 ^ 64), BitVec.add_assoc]]; fperm hbm1)
  have hlen' : (buf.take wr0 ++ src.take n ++ buf.drop (wr0 + n)).length = buf.length := by
    simp [List.length_take_of_le hnLeSrc]; omega
  have hmod : (BitVec.ofNat 64 (wr0 + n)).toNat = wr0 + n := by
    simp [Nat.mod_eq_of_lt (by omega : wr0 + n < 2 ^ 64)]
  exact hk m1 ⟨hbufNe, (by rw [hlen']; exact hcap),
    (by simp [hmod, Nat.mod_eq_of_lt (by omega : rd0 < 2 ^ 64)]; omega),
    (by rw [hlen', hmod]; omega), (by rw [hlen']; exact hbufLt)⟩ (by fperm hbm2)

private theorem store2_inter_ro_empty {b v1 v2 : BitVec 64} {R1 : Mem 64 → Prop} {m ro : Mem 64}
    (hm : (cell64 (b + 16#64) v1 ⋆ cell64 (b + 24#64) v2 ⋆ R1) m) (hdisj : m.inter ro = ∅) :
    (Mem.storeInt (Mem.storeInt m (b + 16#64) 8 (0#64).toInt) (b + 24#64) 8 (0#64).toInt).inter
      ro = ∅ := by
  have hc1 : (cell (t := i64) (b + 16#64) v1 ⋆ (cell (t := i64) (b + 24#64) v2 ⋆ R1)) m := by
    rw [FC.cell_i64_eq, FC.cell_i64_eq]; fperm hm
  obtain ⟨hok1, hm1⟩ := store_cell (t := i64) 0#64 (by decide) hc1
  have hd1 := storeMem_inter_eq_empty_of_disjoint hdisj (v := 0#64) hok1
  have hc2 : (cell (t := i64) (b + 24#64) v2 ⋆
      (cell (t := i64) (b + 16#64) 0#64 ⋆ R1)) (storeMem m i64 (b + 16#64) 0#64) := by
    fperm hm1
  obtain ⟨hok2, _⟩ := store_cell (t := i64) 0#64 (by decide) hc2
  exact storeMem_inter_eq_empty_of_disjoint hd1 (v := 0#64) hok2

/-- WP soundness proof for `bssl_bio_mem_bwrite` against `bsslBioMemBwriteSpec`. -/
public theorem bssl_bio_mem_bwrite_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hCopy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro)) :
    ∀ xs m Q X, bsslBioMemBwriteSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_bio_mem_bwrite_body xs m Q X := by
  rintro ⟨b, d, l, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wpRoInd, bssl_bio_mem_bwrite_body, bsslBioMemBwriteSpec] at hspec ⊢
  by_cases hbad : b = 0#64 ∨ d = 0#64 ∨ l.slt 0#32
  · rw [ite_eq_left hbad] at hspec; rcases hbad with rfl | rfl | hneg
    · sym => fsteps
    · by_cases hb : b = 0#64 <;> ((try subst hb); sym => fsteps)
    · by_cases hb : b = 0#64
      · subst hb; sym => fsteps
      · by_cases hd : d = 0#64 <;> ((try subst hd); sym => fsteps)
  · rw [ite_eq_right hbad] at hspec
    have hb : b ≠ 0#64 := (hbad <| .inl ·); have hd : d ≠ 0#64 := (hbad <| .inr <| .inl ·)
    have hnn : l.slt 0#32 = false := by
      cases h : l.slt 0#32; rfl; exact absurd h (fun hc => hbad (Or.inr (Or.inr hc)))
    by_cases hl0 : l = 0#32
    · subst hl0; rw [ite_eq_left rfl] at hspec; sym => fsteps
    · rw [ite_eq_right hl0] at hspec
      rcases hspec with ⟨bio, R0, hm0, hrest⟩
      by_cases hbuf0 : bio.buf = 0#64
      · rw [ite_eq_left hbuf0] at hrest
        rw [bioMem_At_eq_cells, hbuf0] at hm0; sym => fsteps
      · rw [ite_eq_right hbuf0] at hrest
        have hlLt : l.toNat < 2 ^ 31 := bv32_slt0_false_lt hnn
        have hlPos : 0 < l.toNat := Nat.pos_of_ne_zero fun h => hl0 (BitVec.eq_of_toNat_eq h)
        have hsextN : (BitVec.signExtend 64 l).toNat = l.toNat := by
          rw [bv32_sext64_pos hlLt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        by_cases heq : bio.rd = bio.wr
        · simp only [heq, ↓reduceIte] at hrest
          by_cases hfull : bio.cap.toNat ≤ 0
          · rw [ite_eq_left hfull] at hrest
            rw [bioMem_At_eq_cells] at hm0
            sym => fsteps; tactic => rw [bioMem_At_eq_cells]; fperm
          · rw [ite_eq_right hfull] at hrest
            rcases hrest with ⟨buf, src, R, ⟨hbufNe, hcap, hrdLe, hwrLe, hbufLt⟩, hsrcL, hm,
              hread, hQ⟩
            clear hm0
            dsimp only [BioMemState] at hm; rw [bioMem_At_eq_cells, hcap] at hm
            have hbufPos : 0 < buf.length := by
              rw [hcap, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbufLt] at hfull; omega
            let n := min l.toNat (buf.length - 0); have hnPos : 0 < n := by omega
            have hrc := bv64_trunc32_ofNat (by omega : n < 2 ^ 32)
            sym => fsteps <;> tactic =>
              (try rw [bio_bwrite_sext_eq hlLt (by omega : l.toNat = n)])
              (try rw [bio_bwrite_sub_eq (Nat.zero_le _) hbufLt (by omega : buf.length - 0 = n)])
              refine bio_bwrite_copy_wp (src := src) hCopy hbufNe hcap (Nat.le_refl 0)
                (Nat.zero_le _) (by omega) (by omega) hbufLt (by omega)
                (fun hdm => store2_inter_ro_empty (v1 := bio.rd) (v2 := bio.wr)
                  (R1 := cell64 b bio.buf ⋆ cell64 (b + 8#64) (BitVec.ofNat 64 buf.length) ⋆
                    cell (t := i32) (b + 32#64) bio.flags ⋆ cell (t := i32) (b + 36#64) bio.eof ⋆
                    Eq (buf.At bio.buf) ⋆ R)
                  (by fperm hm) hdm) hread (by fperm)
                fun _ hwf' m1 => ?_
              generalize hbuf' : (buf.take 0 ++ src.take n ++ buf.drop (0 + n)) = buf' at m1
              sym => fsteps; tactic =>
                rw [hrc]; refine hQ _ hwf' ?_; dsimp only [BioMemState]
                rw [bioMem_At_eq_cells, hcap, hbuf', ← bv64_add_ofNat (by omega : 0 + n < 2 ^ 64)]
                fperm
        · simp only [heq, ↓reduceIte] at hrest
          by_cases hfull : bio.cap.toNat ≤ bio.wr.toNat
          · rw [ite_eq_left hfull] at hrest
            rw [bioMem_At_eq_cells] at hm0
            sym => fsteps; tactic =>
              have hbioId : BSSL_BIO_MEM.mk bio.buf bio.cap (BitVec.ofNat 64 bio.rd.toNat)
                  (BitVec.ofNat 64 bio.wr.toNat) bio.flags bio.eof = bio := by
                cases bio; simp
              change (Eq ((BSSL_BIO_MEM.mk bio.buf bio.cap (BitVec.ofNat 64 bio.rd.toNat)
                (BitVec.ofNat 64 bio.wr.toNat) bio.flags bio.eof).At b) ⋆ R0) _
              rw [hbioId, bioMem_At_eq_cells]; fperm
          · rw [ite_eq_right hfull] at hrest
            rcases hrest with ⟨buf, src, R, ⟨hbufNe, hcap, hrdLe, hwrLe, hbufLt⟩, hsrcL, hm,
              hread, hQ⟩
            clear hm0
            dsimp only [BioMemState] at hm; rw [bioMem_At_eq_cells, hcap] at hm
            rw [show bio.rd = BitVec.ofNat 64 bio.rd.toNat by simp,
              show bio.wr = BitVec.ofNat 64 bio.wr.toNat by simp] at hm
            have hwrLt : bio.wr.toNat < buf.length := by
              rw [hcap, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbufLt] at hfull; omega
            let n := min l.toNat (buf.length - bio.wr.toNat); have hnPos : 0 < n := by omega
            have hrc := bv64_trunc32_ofNat (by omega : n < 2 ^ 32)
            sym => fsteps <;> tactic =>
              (try rw [bio_bwrite_sext_eq hlLt (by omega : l.toNat = n)])
              (try rw [bio_bwrite_sub_eq hwrLe hbufLt (by omega : buf.length - bio.wr.toNat = n)])
              refine bio_bwrite_copy_wp (src := src) hCopy hbufNe hcap hrdLe hwrLe (by omega)
                (by omega) hbufLt (by omega) id hread (by fperm) fun _ hwf' m1 => ?_
              generalize hbuf' : (buf.take bio.wr.toNat ++ src.take n ++
                buf.drop (bio.wr.toNat + n)) = buf' at m1
              sym => fsteps; tactic =>
                rw [hrc]; refine hQ _ hwf' ?_; dsimp only [BioMemState]
                rw [bioMem_At_eq_cells, hcap, hbuf',
                  ← bv64_add_ofNat (by omega : bio.wr.toNat + n < 2 ^ 64)]; fperm

#assert_std3 bssl_bio_mem_bwrite_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bio.BioMem
