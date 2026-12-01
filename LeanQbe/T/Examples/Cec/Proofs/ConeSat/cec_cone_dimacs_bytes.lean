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
import LeanQbe.T.Examples.Cec.Proofs.ConeSat.CnfBridge
import LeanQbe.T.Examples.Cec.Proofs.ConeSat.DimacsBridge
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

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
open LeanQbe.T.ProofKit
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Bitblast.Ref.Tseitin
open LeanQbe.T.Examples.Bitblast.Spec.Tseitin
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.ConeSat
open LeanQbe.T.Examples.Cec.Src.ConeSat
open LeanQbe.T.Examples.Cec.Proofs.Common

/-! ## Pure BitVec & Loop-Fold Helpers -/

private theorem encodeGate64_lo_u32 (l0 l1 : UInt32) :
    BitVec.truncate 32 (encodeGate64 l0 l1 &&& 4294967295#64) = l0.toBitVec := by
  unfold encodeGate64
  have hff : ∀ i < 32, (4294967295#32).getLsbD i = true := by decide
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi, hff i hi]

private theorem encodeGate64_hi_u32 (l0 l1 : UInt32) :
    BitVec.truncate 32 (encodeGate64 l0 l1 >>> 32) = l1.toBitVec := by
  unfold encodeGate64
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hlt : 32 + i < 64 := by omega
  simp [hi, hlt, show i < 64 by omega, show ¬(32 + i < 32) by omega]

private theorem bv32_ushr1_div2 (x : BitVec 32) : (x >>> 1).toNat = x.toNat / 2 := by
  change (x >>> (1 : Nat)).toNat = x.toNat / 2
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]

private theorem bv32_shl1_eq_ofNat {v : BitVec 32} (hv : v.toNat < 0x80000000) :
    v <<< 1 = BitVec.ofNat 32 (v.toNat * 2) := by
  apply BitVec.eq_of_toNat_eq
  change (v <<< (1 : Nat)).toNat = (BitVec.ofNat 32 (v.toNat * 2)).toNat
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]

private theorem bv32_xor1_eq_ofNat {loc : Nat} (hloc : loc < 2 ^ 32) :
    BitVec.ofNat 32 loc ^^^ (1 : BitVec 32) = BitVec.ofNat 32 (loc ^^^ 1) := by
  apply BitVec.eq_of_toNat_eq
  have hx : loc ^^^ 1 < 2 ^ 32 := Nat.xor_lt_two_pow hloc (by decide)
  simp only [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hloc, Nat.mod_eq_of_lt hx]
  rfl

private theorem bv32_shl1_or_and1_raw {n2l : List (BitVec 32)} {l : UInt32}
    (hl : l.toNat / 2 < n2l.length) :
    (n2l[l.toNat / 2]'hl <<< 1) ||| (l.toBitVec &&& (1 : BitVec 32)) =
      BitVec.ofNat 32 (mapLocalLit n2l l).toNat := by
  have hget : n2l[l.toNat / 2]?.getD cecNone32 = n2l[l.toNat / 2]'hl := by
    simp [List.getElem?_eq_getElem hl]
  unfold mapLocalLit
  simp only [hget]
  apply BitVec.eq_of_toNat_eq
  change ((n2l[l.toNat / 2]'hl <<< 1) |||
      (l.toBitVec &&& (1 : BitVec 32))).toNat =
    ((UInt32.ofBitVec (n2l[l.toNat / 2]'hl) <<< 1 ||| l &&& 1).toNat) % 2 ^ 32
  have hlt : (UInt32.ofBitVec (n2l[l.toNat / 2]'hl) <<< 1 ||| l &&& 1).toNat < 2 ^ 32 :=
    UInt32.toNat_lt _
  rw [Nat.mod_eq_of_lt hlt]
  rfl

private theorem bv32_xor_rhs_and1 {tl : Nat} (htl : tl < 2 ^ 32) (rhs : UInt32) :
    BitVec.ofNat 32 tl ^^^ (rhs.toBitVec &&& (1 : BitVec 32)) =
      BitVec.ofNat 32 (tl ^^^ (rhs.toNat % 2)) := by
  apply BitVec.eq_of_toNat_eq
  have hand : (rhs.toBitVec &&& (1 : BitVec 32)).toNat = rhs.toNat % 2 := by
    rw [BitVec.toNat_and, show (1 : BitVec 32).toNat = 1 from rfl, Nat.and_one_is_mod]
    rfl
  have hx : tl ^^^ (rhs.toNat % 2) < 2 ^ 32 :=
    Nat.xor_lt_two_pow htl (by omega : rhs.toNat % 2 < 2 ^ 32)
  rw [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hand,
    Nat.mod_eq_of_lt htl, Nat.mod_eq_of_lt hx]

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

private theorem bv32_ofNat_toNat_lt {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.ofNat 32 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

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
  have hnv_half : nv.toNat < 0x80000000 := by
    have : cecMaxNodesNat + 4 * cecMaxOutNat < 0x80000000 := by decide
    omega
  have h3nc_lt : 3 * nCone.toNat + 2 < 2 ^ 32 := by
    have := cecMaxNodes_add_4out_3mul_lt
    have hnew_len_le : s.new_len.toNat ≤ s.new_cap.toNat := hpm.2.2.2.1
    have hdb : Kissat.Ref.dimacsBound < 2 ^ 32 := by decide
    omega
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
    tactic =>
      refine wp_join_group (ts := [i32])
        (fun (nc, ()) ml => nc = BitVec.ofNat 32 ncNat ∧ m = ml)
        (fun J (nc, ()) ml ⟨hnc_eq, hml_eq⟩ => by
          subst hnc_eq; subst hml_eq
          sym =>
            fsteps
            tactic =>
              c0_call hDecLen
              dsimp only [bvDecLenSpec, vals, Arg.val]
              simp only [← decLenNat_eq_natToBytes_length]
              sym =>
                fsteps
                tactic =>
                  c0_call hDecLen
                  dsimp only [bvDecLenSpec, vals, Arg.val]
                  simp only [← decLenNat_eq_natToBytes_length]
                  sym =>
                    fsteps_nogrp
                    tactic =>
                      refine wp_loop_inv (ts := [i64, i32])
                        (fun (tot, i, ()) ml =>
                          i.toNat ≤ nCone.toNat ∧
                          ml = m ∧
                          tot = BitVec.ofNat 64 (hdrNat + (List.range i.toNat).foldl stepFn 0) ∧
                          (Eq ((toCecCtx s).toBytes.At cxPtr) ⋆ array64 s.new_aig newW ⋆
                            array (t := i32) s.node_to_local n2l ⋆
                            array (t := i32) s.local_to_node l2n ⋆
                            array (t := i32) s.cone_buf cone ⋆ R) ml)
                        (fun (_, i, ()) _ => nCone.toNat - i.toNat)
                        (fun J2 hJ2 => by
                          sym =>
                            fsteps
                            tactic =>
                              refine ⟨(by simp only [show BitVec.toNat (0 : BitVec 32) = 0 from rfl]
                                          exact Nat.zero_le _), rfl, ?_, hm⟩
                              dsimp only [hdrNat]
                              simp only [show BitVec.toNat (0 : BitVec 32) = 0 from rfl,
                                List.range_zero, List.foldl_nil, Nat.add_zero]
                              have hnc_to : (BitVec.ofNat 32 ncNat).toNat = ncNat := by
                                dsimp only [ncNat] at *
                                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by split <;> omega)]
                              rw [hnc_to]
                              simp only [show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
                                ← BitVec.ofNat_add])
                        (fun J2 (tot, i, ()) ml ⟨hi_le, hml_m, htot, hml⟩ ih => by
                  sym =>
                    fsteps
                    · tactic =>
                        have hi_lt : i.toNat < nCone.toNat := by omega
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
                        have hi_cone : i.toNat < cone.length :=
                          (List.getElem?_eq_some_iff.mp hci).1
                        have hci_get : cone[i.toNat]'hi_cone = nd :=
                          Option.some.inj (by rw [← List.getElem?_eq_getElem hi_cone, hci])
                        have hnd_w : nd.toNat < newW.length :=
                          (List.getElem?_eq_some_iff.mp hwg).1
                        have hnd_n : nd.toNat < n2l.length :=
                          (List.getElem?_eq_some_iff.mp hn2l_o).1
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
                        have ho_bv : n2l[nd.toNat]'hnd_n <<< 1 =
                            BitVec.ofNat 32 (vo.toNat * 2) := by
                          have h1 : n2l[nd.toNat]'hnd_n = vo :=
                            Option.some.inj (by rw [← List.getElem?_eq_getElem hnd_n, hn2l_o])
                          rw [h1]; exact bv32_shl1_eq_ofNat (by omega)
                        have ha_bv : (n2l[l0.toNat / 2]'ha_n <<< 1) |||
                            (l0.toBitVec &&& (1 : BitVec 32)) =
                            BitVec.ofNat 32 (mapLocalLit n2l l0).toNat :=
                          bv32_shl1_or_and1_raw ha_n
                        have hb_bv : (n2l[l1.toNat / 2]'hb_n <<< 1) |||
                            (l1.toBitVec &&& (1 : BitVec 32)) =
                            BitVec.ofNat 32 (mapLocalLit n2l l1).toNat :=
                          bv32_shl1_or_and1_raw hb_n
                        have hnd_get' : (cone[i.toNat]'hi_cone).toNat = nd.toNat := by
                          rw [hci_get]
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
                        sym =>
                          fsteps
                          tactic =>
                            dsimp only
                            simp only [hci_get, hlo_eq, hlo_eq64, hhi_eq, ho_bv, bv32_ushr1_div2,
                              UInt32.toNat_toBitVec, ha_bv, hb_bv,
                              bv32_xor1_eq_ofNat (by omega : vo.toNat * 2 < 2 ^ 32)]
                            c0_call hLitBytes
                            dsimp only [bvLitBytesSpec, vals, Arg.val]
                            simp only [lit_bytes_bv_u32,
                              bv32_ofNat_toNat_lt (Nat.xor_lt_two_pow
                                (by omega : vo.toNat * 2 < 2 ^ 32) (by decide : 1 < 2 ^ 32))]
                            sym =>
                              fsteps
                              tactic =>
                                c0_call hLitBytes
                                dsimp only [bvLitBytesSpec, vals, Arg.val]
                                simp only [lit_bytes_bv_u32,
                                  bv32_ofNat_toNat_lt (UInt32.toNat_lt _)]
                                sym =>
                                  fsteps
                                  tactic =>
                                    simp only [bv32_xor1_eq_ofNat
                                      (by omega : vo.toNat * 2 < 2 ^ 32)]
                                    c0_call hLitBytes
                                    dsimp only [bvLitBytesSpec, vals, Arg.val]
                                    simp only [lit_bytes_bv_u32,
                                      bv32_ofNat_toNat_lt (Nat.xor_lt_two_pow
                                        (by omega : vo.toNat * 2 < 2 ^ 32)
                                        (by decide : 1 < 2 ^ 32))]
                                    sym =>
                                      fsteps
                                      tactic =>
                                        c0_call hLitBytes
                                        dsimp only [bvLitBytesSpec, vals, Arg.val]
                                        simp only [lit_bytes_bv_u32,
                                          bv32_ofNat_toNat_lt (UInt32.toNat_lt _)]
                                        sym =>
                                          fsteps
                                          tactic =>
                                            c0_call hLitBytes
                                            dsimp only [bvLitBytesSpec, vals, Arg.val]
                                            simp only [lit_bytes_bv_u32,
                                              bv32_ofNat_toNat_lt
                                                (by omega : vo.toNat * 2 < 2 ^ 32)]
                                            sym =>
                                              fsteps
                                              tactic =>
                                                simp only [bv32_xor1_eq_ofNat (UInt32.toNat_lt _)]
                                                c0_call hLitBytes
                                                dsimp only [bvLitBytesSpec, vals, Arg.val]
                                                simp only [lit_bytes_bv_u32,
                                                  bv32_ofNat_toNat_lt (Nat.xor_lt_two_pow
                                                    (UInt32.toNat_lt _) (by decide : 1 < 2 ^ 32))]
                                                sym =>
                                                  fsteps
                                                  tactic =>
                                                    simp only [bv32_xor1_eq_ofNat
                                                      (UInt32.toNat_lt _)]
                                                    c0_call hLitBytes
                                                    dsimp only [bvLitBytesSpec, vals, Arg.val]
                                                    simp only [lit_bytes_bv_u32,
                                                      bv32_ofNat_toNat_lt (Nat.xor_lt_two_pow
                                                        (UInt32.toNat_lt _)
                                                        (by decide : 1 < 2 ^ 32))]
                                                    sym =>
                                                      fsteps
                                                      · tactic => bv_omega
                                                      · tactic =>
                                                          have hi1 : (i + 1).toNat =
                                                              i.toNat + 1 := by bv_omega
                                                          refine ⟨by rw [hi1]; omega,
                                                            hml_m, ?_, hml⟩
                                                          rw [hi1, range_foldl_append_step, htot]
                                                          have hstep_eq :
                                                              stepFn ((List.range i.toNat).foldl
                                                                stepFn 0) i.toNat =
                                                              ((List.range i.toNat).foldl
                                                                stepFn 0) +
                                                                (litBytesNat (vo.toNat * 2 ^^^ 1) +
                                                                  litBytesNat
                                                                    (mapLocalLit n2l l0).toNat +
                                                                  2 +
                                                                  litBytesNat (vo.toNat * 2 ^^^ 1) +
                                                                  litBytesNat
                                                                    (mapLocalLit n2l l1).toNat +
                                                                  2 +
                                                                  litBytesNat (vo.toNat * 2) +
                                                                  litBytesNat
                                                                    ((mapLocalLit n2l l0).toNat ^^^
                                                                      1) +
                                                                  litBytesNat
                                                                    ((mapLocalLit n2l l1).toNat ^^^
                                                                      1) + 2) := by
                                                            dsimp only [stepFn]
                                                            rw [hci, Option.getD_some, hwg,
                                                              Option.getD_some,
                                                              decodeGate64_encodeGate64,
                                                              hn2l_o, Option.getD_some]
                                                            simp only [Nat.mul_comm vo.toNat 2,
                                                              Nat.add_assoc]
                                                          rw [hstep_eq]
                                                          simp only [show (2 : BitVec 64) =
                                                            BitVec.ofNat 64 2 from rfl,
                                                            ← BitVec.ofNat_add]
                                                          congr 1; omega
                    · tactic =>
                        have hi_eq : i.toNat = nCone.toNat := by omega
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
                              have hr1 : rhs.toNat ≤ 1 := by
                                simp only [show BitVec.toNat (1 : BitVec 32) = 1 from rfl] at *
                                omega
                              dsimp only
                              simp only [bv32_ushr1_div2, htl_bv, bv32_xor_rhs_and1
                                (UInt32.toNat_lt _) (UInt32.ofBitVec rhs)]
                              c0_call hLitBytes
                              dsimp only [bvLitBytesSpec, vals, Arg.val]
                              rw [lit_bytes_bv_u32]
                              rw [bv32_ofNat_toNat_lt (Nat.xor_lt_two_pow
                                (UInt32.toNat_lt _)
                                (by omega : (UInt32.ofBitVec rhs).toNat % 2 < 2 ^ 32))]
                              sym =>
                                fsteps
                                tactic =>
                                  have hlen_eq : coneDimacsLenNat newW n2l cone
                                      (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs)
                                      nCone.toNat nv.toNat =
                                      hdrNat + (List.range nCone.toNat).foldl stepFn 0 +
                                        litBytesNat ((mapLocalLit n2l
                                          (UInt32.ofBitVec lhs)).toNat ^^^
                                          (UInt32.ofBitVec rhs).toNat % 2) + 2 := by
                                    dsimp only [coneDimacsLenNat, hdrNat, ncNat, stepFn]
                                    simp only [hr1, ↓reduceIte, UInt32.toNat_ofBitVec,
                                      Nat.add_assoc]
                                  rw [hlen_eq] at hQ
                                  rw [htot]
                                  simp only [show (2 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
                                    ← BitVec.ofNat_add]
                                  subst hml_m; exact hQ
                          · tactic =>
                              have hr2 : ¬ rhs.toNat ≤ 1 := by
                                simp only [show BitVec.toNat (1 : BitVec 32) = 1 from rfl] at *
                                omega
                              obtain ⟨vr, hn2l_r, hvr⟩ := hmap_rhs (show 2 ≤ rhs.toNat by omega)
                              have hrl_n : rhs.toNat / 2 < n2l.length :=
                                (List.getElem?_eq_some_iff.mp hn2l_r).1
                              have hrl_bv : (n2l[rhs.toNat / 2]'hrl_n <<< 1) |||
                                  (rhs &&& (1 : BitVec 32)) =
                                  BitVec.ofNat 32 (mapLocalLit n2l (UInt32.ofBitVec rhs)).toNat :=
                                bv32_shl1_or_and1_raw hrl_n
                              sym =>
                                fsteps
                                tactic =>
                                  dsimp only
                                  simp only [bv32_ushr1_div2, htl_bv, hrl_bv]
                                  c0_call hLitBytes
                                  dsimp only [bvLitBytesSpec, vals, Arg.val]
                                  simp only [lit_bytes_bv_u32,
                                    bv32_ofNat_toNat_lt (UInt32.toNat_lt _)]
                                  sym =>
                                    fsteps
                                    tactic =>
                                      c0_call hLitBytes
                                      dsimp only [bvLitBytesSpec, vals, Arg.val]
                                      simp only [lit_bytes_bv_u32,
                                        bv32_ofNat_toNat_lt (UInt32.toNat_lt _)]
                                      sym =>
                                        fsteps
                                        tactic =>
                                          simp only [bv32_xor1_eq_ofNat (UInt32.toNat_lt _)]
                                          c0_call hLitBytes
                                          dsimp only [bvLitBytesSpec, vals, Arg.val]
                                          simp only [lit_bytes_bv_u32,
                                            bv32_ofNat_toNat_lt (Nat.xor_lt_two_pow
                                              (UInt32.toNat_lt _) (by decide : 1 < 2 ^ 32))]
                                          sym =>
                                            fsteps
                                            tactic =>
                                              simp only [bv32_xor1_eq_ofNat (UInt32.toNat_lt _)]
                                              c0_call hLitBytes
                                              dsimp only [bvLitBytesSpec, vals, Arg.val]
                                              simp only [lit_bytes_bv_u32,
                                                bv32_ofNat_toNat_lt (Nat.xor_lt_two_pow
                                                  (UInt32.toNat_lt _) (by decide : 1 < 2 ^ 32))]
                                              sym =>
                                                fsteps
                                                tactic =>
                                                  have hlen_eq : coneDimacsLenNat newW n2l cone
                                                      (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs)
                                                      nCone.toNat nv.toNat =
                                                      hdrNat +
                                                        (List.range nCone.toNat).foldl stepFn 0 +
                                                        litBytesNat (mapLocalLit n2l
                                                          (UInt32.ofBitVec lhs)).toNat +
                                                        litBytesNat (mapLocalLit n2l
                                                          (UInt32.ofBitVec rhs)).toNat + 2 +
                                                        litBytesNat ((mapLocalLit n2l
                                                          (UInt32.ofBitVec lhs)).toNat ^^^ 1) +
                                                        litBytesNat ((mapLocalLit n2l
                                                          (UInt32.ofBitVec rhs)).toNat ^^^ 1) +
                                                        2 := by
                                                    dsimp only [coneDimacsLenNat, hdrNat, ncNat,
                                                      stepFn]
                                                    simp only [hr2, ↓reduceIte,
                                                      UInt32.toNat_ofBitVec, Nat.add_assoc]
                                                  rw [hlen_eq] at hQ
                                                  rw [htot]
                                                  simp only [show (2 : BitVec 64) =
                                                    BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add]
                                                  have hnat : hdrNat +
                                                        (List.range nCone.toNat).foldl stepFn 0 +
                                                      litBytesNat (mapLocalLit n2l
                                                        (UInt32.ofBitVec lhs)).toNat +
                                                      litBytesNat (mapLocalLit n2l
                                                        (UInt32.ofBitVec rhs)).toNat + 2 +
                                                      litBytesNat ((mapLocalLit n2l
                                                        (UInt32.ofBitVec lhs)).toNat ^^^ 1) +
                                                      litBytesNat ((mapLocalLit n2l
                                                        (UInt32.ofBitVec rhs)).toNat ^^^ 1) + 2 =
                                                    hdrNat + (List.range nCone.toNat).foldl
                                                        stepFn 0 +
                                                      litBytesNat (mapLocalLit n2l
                                                        (UInt32.ofBitVec lhs)).toNat +
                                                      (litBytesNat (mapLocalLit n2l
                                                        (UInt32.ofBitVec rhs)).toNat + 2) +
                                                      (litBytesNat ((mapLocalLit n2l
                                                        (UInt32.ofBitVec lhs)).toNat ^^^ 1) +
                                                       litBytesNat ((mapLocalLit n2l
                                                        (UInt32.ofBitVec rhs)).toNat ^^^ 1) +
                                                        2) := by
                                                    omega
                                                  subst hml_m
                                                  simpa only [← hnat] using hQ))
        (fun J hJ => by
          sym =>
            fsteps
            · tactic =>
                refine ⟨?_, rfl⟩
                dsimp only [ncNat]; apply BitVec.eq_of_toNat_eq
                have hr1 : rhs.toNat ≤ 1 := by
                  simp only [show BitVec.toNat (1 : BitVec 32) = 1 from rfl] at *; omega
                simp [hr1, BitVec.toNat_add, BitVec.toNat_mul]
            · tactic =>
                refine ⟨?_, rfl⟩
                dsimp only [ncNat]; apply BitVec.eq_of_toNat_eq
                have hr2 : ¬ rhs.toNat ≤ 1 := by
                  simp only [show BitVec.toNat (1 : BitVec 32) = 1 from rfl] at *; omega
                simp [hr2, BitVec.toNat_add, BitVec.toNat_mul])

end LeanQbe.T.Examples.Cec.Proofs.ConeSat
