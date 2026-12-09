/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_cone_dimacs_bytes
public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.bv_dec_len
public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.bv_lit_bytes
public import LeanQbe.T.Examples.Cec.Src.ConeSat
import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
import LeanQbe.T.Examples.Cec.Proofs.Common.ConeGate
import LeanQbe.T.Examples.Cec.Proofs.ConeSat.CnfBridge
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.ListSimp

/-!
# WP Soundness Proof for `cec_cone_dimacs_bytes` (`Cec.Proofs.ConeSat.cec_cone_dimacs_bytes`)

Proves `cec_cone_dimacs_bytes_wp` (`Γ`-parametric `Func.wp` soundness for
`cec_cone_dimacs_bytes`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Proofs.ConeSat

open Std.ExtHashMap
open LeanQbe.T
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Bitblast.Ref.Tseitin
open LeanQbe.T.Examples.Bitblast.Spec.Tseitin
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.ConeSat
open LeanQbe.T.Examples.Cec.Src.ConeSat
open LeanQbe.T.Examples.Cec.Proofs.Common

/-! ## Pure BitVec & Loop-Fold Helpers -/

private theorem range_foldl_append_step {α : Type} (f : α → Nat → α) (n : Nat) (acc : α) :
    (List.range (n + 1)).foldl f acc = f ((List.range n).foldl f acc) n := by
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem lit_bytes_bv_u32 (x : BitVec 32) :
    BitVec.ofNat 64 (encodeDimacsLit (litToDimacs (UInt32.ofBitVec x))).length =
      BitVec.ofNat 64 (litBytesNat x.toNat) := by
  have hx : BitVec.ofNat 32 x.toNat = x := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]
  have h := encodeDimacsLit_length_bv_loc x.toNat x.isLt
  rw [hx] at h
  rw [h]

private theorem cdb_lit_bytes_ofNat {n : Nat} (hn : n < 2 ^ 32) :
    BitVec.ofNat 64 (encodeDimacsLit (litToDimacs (UInt32.ofBitVec (BitVec.ofNat 32 n)))).length =
      BitVec.ofNat 64 (litBytesNat n) := by
  rw [lit_bytes_bv_u32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

private theorem bv32_add1_lt_cdb {i n : BitVec 32} (h : i.toNat < n.toNat) :
    (i + 1).toNat = i.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) n.isLt)

private theorem cdb_sub_succ_lt {i n : Nat} (h : i < n) : n - (i + 1) < n - i := by omega
private theorem cdb_eq_of_le_not_lt {a b : Nat} (h1 : a ≤ b) (h2 : ¬ a < b) : a = b := by omega
private theorem cdb_nv_half {nv newCap : Nat} (h1 : nv ≤ newCap)
    (h2 : newCap ≤ cecMaxNodesNat + 4 * cecMaxOutNat) : nv < 0x80000000 := by
  have : cecMaxNodesNat + 4 * cecMaxOutNat < 0x80000000 := by decide
  omega
private theorem cdb_3nc_lt {nCone newLen newCap : Nat} (h1 : nCone ≤ newLen) (h2 : newLen ≤ newCap)
    (h3 : newCap ≤ cecMaxNodesNat + 4 * cecMaxOutNat) : 3 * nCone + 2 < 2 ^ 32 := by
  have := cecMaxNodes_add_4out_3mul_lt
  have hdb : Kissat.Ref.dimacsBound < 2 ^ 32 := by decide
  omega
private theorem cdb_nc_lt {nCone rhs : Nat} (h : 3 * nCone + 2 < 2 ^ 32) :
    3 * nCone + (if rhs ≤ 1 then 1 else 2) < 2 ^ 32 := by split <;> omega
private theorem cdb_vo_lt_2p31 {v nv : Nat} (h1 : v < nv) (h2 : nv < 0x80000000) :
    v < 2 ^ 31 := by omega
private theorem cdb_vo_mul2_lt {v nv : Nat} (h1 : v < nv) (h2 : nv < 0x80000000) :
    v * 2 < 2 ^ 32 := by omega
private theorem cdb_step_add_assoc (h acc a b c d e f g : Nat) :
    h + acc + a + b + 2 + c + d + 2 + e + f + g + 2 =
      h + (acc + (a + b + 2 + c + d + 2 + e + f + g + 2)) := by omega
private theorem cdb_target2_add_assoc (a b c d e : Nat) :
    a + b + c + 2 + d + e + 2 = a + b + (c + 2) + (d + e + 2) := by omega
private theorem cdb_rhs_le1 {rhs : BitVec 32} (h : rhs.toNat ≤ (1 : BitVec 32).toNat) :
    rhs.toNat ≤ 1 := h
private theorem cdb_rhs_gt1 {rhs : BitVec 32} (h : ¬ rhs.toNat ≤ (1 : BitVec 32).toNat) :
    ¬ rhs.toNat ≤ 1 ∧ 2 ≤ rhs.toNat := by
  change ¬ rhs.toNat ≤ 1 at h; exact ⟨h, by omega⟩
private theorem cdb_mod2_lt_2p32 (x : Nat) : x % 2 < 2 ^ 32 := by omega
private theorem cdb_nc_bv_le1 {nCone rhs : BitVec 32} (hr : rhs.toNat ≤ 1) :
    3#32 * nCone + 1#32 = BitVec.ofNat 32 (3 * nCone.toNat + (if rhs.toNat ≤ 1 then 1 else 2)) := by
  apply BitVec.eq_of_toNat_eq; simp [hr, BitVec.toNat_add, BitVec.toNat_mul]
private theorem cdb_nc_bv_gt1 {nCone rhs : BitVec 32} (hr : ¬ rhs.toNat ≤ 1) :
    3#32 * nCone + 2#32 = BitVec.ofNat 32 (3 * nCone.toNat + (if rhs.toNat ≤ 1 then 1 else 2)) := by
  apply BitVec.eq_of_toNat_eq; simp [hr, BitVec.toNat_add, BitVec.toNat_mul]

/-! ## `cec_cone_dimacs_bytes_wp` -/

/-- WP soundness proof for `cec_cone_dimacs_bytes` against `cecConeDimacsBytesSpec`. -/
public theorem cec_cone_dimacs_bytes_wp (Γ : Env)
    (hDecLen : Γ.Has "bv_dec_len" bvDecLenSpec)
    (hLitBytes : Γ.Has "bv_lit_bytes" bvLitBytesSpec) :
    ∀ xs m Q X, cecConeDimacsBytesSpec xs m Q X →
      Func.wp Γ cec_cone_dimacs_bytes_body xs m Q X := by
  rintro ⟨cxPtr, lhs, rhs, nCone, nv, ⟨⟩⟩ m Q X ⟨s, newW, n2l, l2n, cone, R, hinv, hm, hQ⟩
  have hinv_copy := hinv
  rcases hinv with ⟨hcap_bd, hncone_le, hlhs_ge2, hpm, hgates, hmap, hmap_lhs, hmap_rhs, hnv_pos⟩
  have hnv_le_cap : nv.toNat ≤ s.new_cap.toNat := Nat.le_trans hpm.2.2.1 hpm.2.2.2.1
  have hn2l_len : n2l.length = s.new_cap.toNat := hpm.1
  have hnv_half : nv.toNat < 0x80000000 := cdb_nv_half hnv_le_cap hcap_bd
  have h3nc_lt : 3 * nCone.toNat + 2 < 2 ^ 32 := cdb_3nc_lt hncone_le hpm.2.2.2.1 hcap_bd
  rw [coneMapMem, cecCtxMem_eq_At] at hm
  let ncNat : Nat := 3 * nCone.toNat + (if rhs.toNat ≤ 1 then 1 else 2)
  let hdrNat : Nat := 8 + decLenNat nv.toNat + decLenNat ncNat
  let stepFn : Nat → Nat → Nat := fun acc i =>
    let nd := (cone[i]?.getD 0#32).toNat
    let (l0, l1) := decodeGate64 (newW[nd]?.getD 0#64)
    let oLoc := ((n2l[nd]?.getD 0#32).toNat) * 2
    let aLoc := (mapLocalLit n2l l0).toNat
    let bLoc := (mapLocalLit n2l l1).toNat
    acc +
      litBytesNat (oLoc ^^^ 1) + litBytesNat aLoc + 2 +
      litBytesNat (oLoc ^^^ 1) + litBytesNat bLoc + 2 +
      litBytesNat oLoc + litBytesNat (aLoc ^^^ 1) + litBytesNat (bLoc ^^^ 1) + 2
  unfold Func.wp cec_cone_dimacs_bytes_body
  sym =>
    fsteps_nogrp
    fjoin (fun (nc, ()) ml => nc = BitVec.ofNat 32 ncNat ∧ ml = m)
    · tactic =>
        rename_i nc _ hnc_eq hml_eq
        rw [hnc_eq] at *
        subst hml_eq
        have hnc_to : (BitVec.ofNat 32 ncNat).toNat = ncNat := by
          dsimp only [ncNat] at *
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (cdb_nc_lt h3nc_lt)]
        sym =>
          fsteps
          fcall! hDecLen
          fsteps
          fcall! hDecLen
          fsteps_nogrp
          tactic =>
            rename_i _ m0
            fwhile (proj := fun st : Tup Val [i64, i32] => st)
              (μ := fun st => nCone.toNat - st.2.1.toNat)
              (inv := fun st => st.2.1.toNat ≤ nCone.toNat ∧
                st.1 = BitVec.ofNat 64 (hdrNat + (List.range st.2.1.toNat).foldl stepFn 0))
              (mem := fun _ => Eq m0)
              (R := emp)
            · sym =>
                fsteps_nogrp
                · tactic =>
                    refine ⟨by simp, ?_⟩
                    dsimp only [hdrNat]
                    simp only [show BitVec.toNat (0 : BitVec 32) = 0 from rfl,
                      List.range_zero, List.foldl_nil, Nat.add_zero,
                      ← decLenNat_eq_natToBytes_length, hnc_to,
                      show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
                · tactic => rw [Std.ExtHashMap.sep_emp]
            · rename_i J2 st ml hml _ih hi_le htot
              rw [Std.ExtHashMap.sep_emp] at hml
              subst hml
              rcases st with ⟨tot, i, ⟨⟩⟩
              dsimp only at hi_le htot
              sym =>
                fstep; fstep
                · tactic =>
                    have hi_lt : i.toNat < nCone.toNat := ‹i.toNat < nCone.toNat›
                    obtain ⟨nd, l0, l1, hci, hwg, hl0_ge, hl1_ge, hl0_lt, hl1_lt⟩ :=
                      hgates i.toNat hi_lt
                    obtain ⟨nd', l0', l1', hci', hwg', ⟨vo, hn2l_o, hvo⟩,
                      ⟨va, hn2l_a, hva⟩, ⟨vb, hn2l_b, hvb⟩⟩ := hmap i.toNat hi_lt
                    have hnd_eq : nd = nd' := Option.some.inj (by rw [← hci, hci'])
                    subst hnd_eq
                    rw [hwg] at hwg'; injection hwg' with hw_eq
                    have h01 : l0 = l0' ∧ l1 = l1' := by
                      have hd := congrArg decodeGate64 hw_eq
                      rw [decodeGate64_encodeGate64, decodeGate64_encodeGate64] at hd
                      exact ⟨(Prod.ext_iff.mp hd).1, (Prod.ext_iff.mp hd).2⟩
                    rcases h01 with ⟨rfl, rfl⟩
                    have hi_cone : i.toNat < cone.length := (List.getElem?_eq_some_iff.mp hci).1
                    have hci_get : cone[i.toNat]'hi_cone = nd :=
                      Option.some.inj (by rw [← List.getElem?_eq_getElem hi_cone, hci])
                    have hnd_w : nd.toNat < newW.length := (List.getElem?_eq_some_iff.mp hwg).1
                    have hnd_n : nd.toNat < n2l.length := (List.getElem?_eq_some_iff.mp hn2l_o).1
                    have ha_n : l0.toNat / 2 < n2l.length :=
                      (List.getElem?_eq_some_iff.mp hn2l_a).1
                    have hb_n : l1.toNat / 2 < n2l.length :=
                      (List.getElem?_eq_some_iff.mp hn2l_b).1
                    have hwg_get : newW[nd.toNat]'hnd_w = encodeGate64 l0 l1 :=
                      Option.some.inj (by rw [← List.getElem?_eq_getElem hnd_w, hwg])
                    have hlo_eq : BitVec.setWidth 32
                        (newW[nd.toNat]'hnd_w &&& 4294967295) = l0.toBitVec := by
                      rw [hwg_get]; exact encodeGate64_lo_u32 l0 l1
                    have hlo_eq64 : BitVec.setWidth 32
                        (newW[nd.toNat]'hnd_w &&& 4294967295#64) = l0.toBitVec := hlo_eq
                    have hhi_eq : BitVec.setWidth 32
                        (newW[nd.toNat]'hnd_w >>> 32) = l1.toBitVec := by
                      rw [hwg_get]; exact encodeGate64_hi_u32 l0 l1
                    have hvo31 : vo.toNat < 2 ^ 31 := cdb_vo_lt_2p31 hvo hnv_half
                    have hvo2 : vo.toNat * 2 < 2 ^ 32 := cdb_vo_mul2_lt hvo hnv_half
                    have ho_bv : n2l[nd.toNat]'hnd_n <<< 1 =
                        BitVec.ofNat 32 (vo.toNat * 2) := by
                      have h1 : n2l[nd.toNat]'hnd_n = vo :=
                        Option.some.inj (by rw [← List.getElem?_eq_getElem hnd_n, hn2l_o])
                      rw [h1]; exact bv32_shl1_eq_ofNat hvo31
                    have ha_bv : (n2l[l0.toNat / 2]'ha_n <<< 1) |||
                        (l0.toBitVec &&& (1 : BitVec 32)) =
                        BitVec.ofNat 32 (mapLocalLit n2l l0).toNat :=
                      bv32_shl1_or_and1_raw ha_n
                    have hb_bv : (n2l[l1.toNat / 2]'hb_n <<< 1) |||
                        (l1.toBitVec &&& (1 : BitVec 32)) =
                        BitVec.ofNat 32 (mapLocalLit n2l l1).toNat :=
                      bv32_shl1_or_and1_raw hb_n
                    have hnd_get' : (cone[i.toNat]'hi_cone).toNat = nd.toNat := by rw [hci_get]
                    have hnd_w' : (cone[i.toNat]'hi_cone).toNat < newW.length := by
                      rw [hci_get]; exact hnd_w
                    have hnd_n' : (cone[i.toNat]'hi_cone).toNat < n2l.length := by
                      rw [hci_get]; exact hnd_n
                    have ha_n' : (BitVec.setWidth 32
                        (newW[(cone[i.toNat]'hi_cone).toNat]'hnd_w' &&&
                          4294967295#64) >>> 1).toNat < n2l.length := by
                      simp only [hci_get, hlo_eq64, bv32_ushr1_div2]; exact ha_n
                    have hb_n' : (BitVec.setWidth 32
                        (newW[(cone[i.toNat]'hi_cone).toNat]'hnd_w' >>> 32) >>>
                        1).toNat < n2l.length := by
                      simp only [hci_get, hhi_eq, bv32_ushr1_div2]; exact hb_n
                    have hi1 : (i + 1).toNat = i.toNat + 1 := bv32_add1_lt_cdb hi_lt
                    sym =>
                      fsteps
                      fcall! hLitBytes
                      fsteps
                      fcall! hLitBytes
                      fsteps
                      fcall! hLitBytes
                      fsteps
                      fcall! hLitBytes
                      fsteps
                      fcall! hLitBytes
                      fsteps
                      fcall! hLitBytes
                      fsteps
                      fcall! hLitBytes
                      fsteps
                      · tactic => rw [hi1]; exact cdb_sub_succ_lt hi_lt
                      · tactic =>
                          refine ⟨hi1.symm ▸ Nat.succ_le_of_lt hi_lt, ?_⟩
                          rw [hi1, range_foldl_append_step, htot]
                          have hstep_eq :
                              stepFn ((List.range i.toNat).foldl stepFn 0) i.toNat =
                              ((List.range i.toNat).foldl stepFn 0) +
                                (litBytesNat (vo.toNat * 2 ^^^ 1) +
                                  litBytesNat (mapLocalLit n2l l0).toNat + 2 +
                                  litBytesNat (vo.toNat * 2 ^^^ 1) +
                                  litBytesNat (mapLocalLit n2l l1).toNat + 2 +
                                  litBytesNat (vo.toNat * 2) +
                                  litBytesNat ((mapLocalLit n2l l0).toNat ^^^ 1) +
                                  litBytesNat ((mapLocalLit n2l l1).toNat ^^^ 1) + 2) := by
                            dsimp only [stepFn]
                            rw [hci, Option.getD_some, hwg, Option.getD_some,
                              decodeGate64_encodeGate64, hn2l_o, Option.getD_some]
                            simp only [Nat.mul_comm vo.toNat 2, Nat.add_assoc]
                          simp only [hci_get, hlo_eq, hlo_eq64, hhi_eq, ho_bv, bv32_ushr1_div2,
                            UInt32.toNat_toBitVec, ha_bv, hb_bv,
                            show BitVec.ofNat 32 (vo.toNat * 2) ^^^ (1 : BitVec 32) =
                              BitVec.ofNat 32 (vo.toNat * 2 ^^^ 1) from
                              bv32_xor1_eq_ofNat hvo2,
                            show BitVec.ofNat 32 (mapLocalLit n2l l0).toNat ^^^ (1 : BitVec 32) =
                              BitVec.ofNat 32 ((mapLocalLit n2l l0).toNat ^^^ 1) from
                              bv32_xor1_eq_ofNat (UInt32.toNat_lt _),
                            show BitVec.ofNat 32 (mapLocalLit n2l l1).toNat ^^^ (1 : BitVec 32) =
                              BitVec.ofNat 32 ((mapLocalLit n2l l1).toNat ^^^ 1) from
                              bv32_xor1_eq_ofNat (UInt32.toNat_lt _),
                            cdb_lit_bytes_ofNat (Nat.xor_lt_two_pow hvo2 (by decide : 1 < 2 ^ 32)),
                            cdb_lit_bytes_ofNat (UInt32.toNat_lt _),
                            cdb_lit_bytes_ofNat hvo2,
                            cdb_lit_bytes_ofNat (Nat.xor_lt_two_pow
                              (UInt32.toNat_lt _) (by decide : 1 < 2 ^ 32))]
                          rw [hstep_eq]
                          simp only [show (2 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
                            ← BitVec.ofNat_add]
                          exact congrArg (BitVec.ofNat 64) (cdb_step_add_assoc _ _ _ _ _ _ _ _ _)
                      · tactic => rw [Std.ExtHashMap.sep_emp]
                · tactic =>
                    have hi_eq : i.toNat = nCone.toNat :=
                      cdb_eq_of_le_not_lt hi_le ‹¬ i.toNat < nCone.toNat›
                    rw [hi_eq] at htot
                    have htl_n : lhs.toNat / 2 < n2l.length := by
                      obtain ⟨vt, hn2l_t, _⟩ := hmap_lhs hlhs_ge2
                      exact (List.getElem?_eq_some_iff.mp hn2l_t).1
                    have htl_bv : (n2l[lhs.toNat / 2]'htl_n <<< 1) |||
                        (lhs &&& (1 : BitVec 32)) =
                        BitVec.ofNat 32 (mapLocalLit n2l (UInt32.ofBitVec lhs)).toNat :=
                      bv32_shl1_or_and1_raw htl_n
                    sym =>
                      fsteps
                      · tactic =>
                          have hr1 : rhs.toNat ≤ 1 := cdb_rhs_le1 ‹_›
                          sym =>
                            fcall! hLitBytes
                            fsteps
                            tactic =>
                              have hlen_eq : coneDimacsLenNat newW n2l cone
                                  (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone.toNat nv.toNat =
                                  hdrNat + (List.range nCone.toNat).foldl stepFn 0 +
                                    litBytesNat ((mapLocalLit n2l (UInt32.ofBitVec lhs)).toNat ^^^
                                      (UInt32.ofBitVec rhs).toNat % 2) + 2 := by
                                dsimp only [coneDimacsLenNat, hdrNat, ncNat, stepFn]
                                simp only [hr1, ↓reduceIte, UInt32.toNat_ofBitVec, Nat.add_assoc]
                              rw [hlen_eq] at hQ
                              have htot' : tot =
                                  BitVec.ofNat 64
                                    (hdrNat + (List.range nCone.toNat).foldl stepFn 0) := htot
                              rw [htot']
                              simp only [bv32_ushr1_div2, htl_bv,
                                show BitVec.ofNat 32
                                    (mapLocalLit n2l (UInt32.ofBitVec lhs)).toNat ^^^
                                    (rhs &&& (1 : BitVec 32)) =
                                  BitVec.ofNat 32
                                    ((mapLocalLit n2l (UInt32.ofBitVec lhs)).toNat ^^^
                                      (UInt32.ofBitVec rhs).toNat % 2) from
                                  bv32_xor_rhs_and1 (UInt32.toNat_lt _) (UInt32.ofBitVec rhs),
                                cdb_lit_bytes_ofNat (Nat.xor_lt_two_pow (UInt32.toNat_lt _)
                                  (cdb_mod2_lt_2p32 _)),
                                show (2 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
                                ← BitVec.ofNat_add]
                              exact hQ
                      · tactic =>
                          have ⟨hr2, hr2Ge⟩ := cdb_rhs_gt1 ‹¬ rhs.toNat ≤ (1 : BitVec 32).toNat›
                          obtain ⟨vr, hn2l_r, hvr⟩ := hmap_rhs hr2Ge
                          have hrl_n : rhs.toNat / 2 < n2l.length :=
                            (List.getElem?_eq_some_iff.mp hn2l_r).1
                          have hrl_bv : (n2l[rhs.toNat / 2]'hrl_n <<< 1) |||
                              (rhs &&& (1 : BitVec 32)) =
                              BitVec.ofNat 32 (mapLocalLit n2l (UInt32.ofBitVec rhs)).toNat :=
                            bv32_shl1_or_and1_raw hrl_n
                          sym =>
                            fsteps
                            fcall! hLitBytes
                            fsteps
                            fcall! hLitBytes
                            fsteps
                            fcall! hLitBytes
                            fsteps
                            fcall! hLitBytes
                            fsteps
                            tactic =>
                              have hlen_eq : coneDimacsLenNat newW n2l cone
                                  (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone.toNat nv.toNat =
                                  hdrNat + (List.range nCone.toNat).foldl stepFn 0 +
                                    litBytesNat (mapLocalLit n2l (UInt32.ofBitVec lhs)).toNat +
                                    litBytesNat (mapLocalLit n2l (UInt32.ofBitVec rhs)).toNat + 2 +
                                    litBytesNat ((mapLocalLit n2l (UInt32.ofBitVec lhs)).toNat ^^^
                                      1) +
                                    litBytesNat ((mapLocalLit n2l (UInt32.ofBitVec rhs)).toNat ^^^
                                      1) + 2 := by
                                dsimp only [coneDimacsLenNat, hdrNat, ncNat, stepFn]
                                simp only [hr2, ↓reduceIte, UInt32.toNat_ofBitVec, Nat.add_assoc]
                              rw [hlen_eq] at hQ
                              have htot' : tot =
                                  BitVec.ofNat 64
                                    (hdrNat + (List.range nCone.toNat).foldl stepFn 0) := htot
                              rw [htot']
                              simp only [bv32_ushr1_div2, htl_bv, hrl_bv,
                                show BitVec.ofNat 32
                                      (mapLocalLit n2l (UInt32.ofBitVec lhs)).toNat ^^^
                                      (1 : BitVec 32) =
                                    BitVec.ofNat 32
                                      ((mapLocalLit n2l (UInt32.ofBitVec lhs)).toNat ^^^ 1) from
                                  bv32_xor1_eq_ofNat (UInt32.toNat_lt _),
                                show BitVec.ofNat 32
                                      (mapLocalLit n2l (UInt32.ofBitVec rhs)).toNat ^^^
                                      (1 : BitVec 32) =
                                    BitVec.ofNat 32
                                      ((mapLocalLit n2l (UInt32.ofBitVec rhs)).toNat ^^^ 1) from
                                  bv32_xor1_eq_ofNat (UInt32.toNat_lt _),
                                cdb_lit_bytes_ofNat (UInt32.toNat_lt _),
                                cdb_lit_bytes_ofNat (Nat.xor_lt_two_pow (UInt32.toNat_lt _)
                                  (by decide : 1 < 2 ^ 32)),
                                show (2 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
                                ← BitVec.ofNat_add]
                              simpa only [← cdb_target2_add_assoc] using hQ
    · fsteps
      · tactic => exact ⟨cdb_nc_bv_le1 (cdb_rhs_le1 ‹_›), rfl⟩
      · tactic => exact ⟨cdb_nc_bv_gt1 (cdb_rhs_gt1 ‹_›).1, rfl⟩

end LeanQbe.T.Examples.Cec.Proofs.ConeSat
