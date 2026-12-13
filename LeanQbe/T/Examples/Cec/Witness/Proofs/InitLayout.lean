/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Header
public import LeanQbe.T.Examples.Cec.FrontDoor19.Spec.Header
public import LeanQbe.T.Examples.Cec.Witness.Src.ParseAig
public import LeanQbe.T.Examples.Cec.Witness.Spec.Stages
public import LeanQbe.T.Examples.Cec.Witness.Proofs.Common
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.Arith

/-!
# WP Soundness Proofs for `wc_init`, `wc_parse_hdr`, and `wc_layout` (`InitLayout.lean`)

Proves `wc_init_wp`, `wc_parse_hdr_wp`, and `wc_layout_wp`
(`set_option framecalc.check true`, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.Cec.Witness.Proofs

open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.FrontDoor.Spec (align8Nat fdPchSpec fdPnumSpec)
open LeanQbe.T.Examples.Cec.FrontDoor19.Spec (fd19HdrTailSpec)
open LeanQbe.T.Examples.Cec.FrontDoor19.Proofs (fd19_aig_hdr_check_iff)
open LeanQbe.T.Examples.Cec.Witness.Src.ParseAig
open LeanQbe.T.Examples.Cec.Witness.Spec

/-! ## 1. Arithmetic & Header Helpers -/

private theorem parseAigerHdr19_of_parts {bs : List UInt8} {M I L O A : BitVec 32}
    {p13 pEnd : Nat} {fields : List Nat}
    (hPfx : parseAigerHdrPrefix bs = some (M.toNat, I.toNat, L.toNat, O.toNat, A.toNat, p13))
    (hTail : parseHdr19Tail bs p13 4 [] = some (fields, pEnd))
    (hMax : M.toNat ≤ aigerMaxM) (hSum : M.toNat = I.toNat + L.toNat + A.toNat) :
    parseAigerHdr19 bs = some ({
      M := M.toNat, I := I.toNat, L := L.toNat, O := O.toNat, A := A.toNat
      B := fields.getD 0 0, C := fields.getD 1 0
      J := fields.getD 2 0, F := fields.getD 3 0
      nFields := 5 + fields.length
    }, pEnd) := by
  unfold parseAigerHdr19
  simp only [bind, Option.bind]
  rw [hPfx]; dsimp only
  rw [hTail]; dsimp only
  have hCond : (decide (M.toNat ≤ aigerMaxM) && M.toNat == I.toNat + L.toNat + A.toNat) = true := by
    rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨hMax, hSum⟩
  simp [hCond]

private theorem align8Nat_le_add7 (n : Nat) : align8Nat n ≤ n + 7 := by
  unfold align8Nat; omega

private theorem il_cap_of_not_lt {cap : BitVec 64} (hNlt : ¬ cap < 168#64) :
    wcCtxBytesNat ≤ cap.toNat := by
  rw [BitVec.lt_def] at hNlt
  change ¬ cap.toNat < wcCtxBytesNat at hNlt
  omega

private theorem il_u32_lt_u64 (x : BitVec 32) : x.toNat < 2 ^ 64 :=
  Nat.lt_trans x.isLt (by decide)

private theorem il_mul4_eq (x : BitVec 32) :
    4#64 * BitVec.setWidth 64 x = BitVec.ofNat 64 (4 * x.toNat) :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_setWidth,
      show (4#64 : BitVec 64).toNat = 4 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (il_u32_lt_u64 x)])

private theorem il_sw_eq (x : BitVec 32) :
    BitVec.setWidth 64 x = BitVec.ofNat 64 x.toNat :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (il_u32_lt_u64 x)])

private theorem il_4x_add7_lt {a : Nat} (ha : a < 2 ^ 32) : 4 * a + 7 < 2 ^ 64 := by omega

private theorem il_x_add7_lt {a : Nat} (ha : a < 2 ^ 32) : a + 7 < 2 ^ 64 := by omega

private theorem il_x_add1_lt {a : Nat} (ha : a < 2 ^ 32) : a + 1 < 2 ^ 64 := by omega

private theorem il_x_add1_add7_lt {a : Nat} (ha : a < 2 ^ 32) : a + 1 + 7 < 2 ^ 64 := by omega

private theorem il_al4_lt {x y : Nat} (hx : x < 2 ^ 32) (hy : y ≤ 4 * x + 7) :
    y < 2 ^ 64 := by omega

private theorem il_al1_lt {x y : Nat} (hx : x < 2 ^ 32) (hy : y ≤ x + 7) :
    y < 2 ^ 64 := by omega

private theorem il_alM_lt {x y : Nat} (hx : x < 2 ^ 32) (hy : y ≤ x + 1 + 7) :
    y < 2 ^ 64 := by omega

private theorem il_sum64_lt {a1 a2 a3 a4 a5 l nb c a m : Nat}
    (hl : l < 2 ^ 32) (hnb : nb < 2 ^ 32) (hc : c < 2 ^ 32) (ha : a < 2 ^ 32)
    (hm : m < 2 ^ 32) (h1 : a1 ≤ 4 * l + 7) (h2 : a2 ≤ l + 7) (h3 : a3 ≤ 4 * nb + 7)
    (h4 : a4 ≤ 4 * c + 7) (h5 : a5 ≤ m + 1 + 7) :
    168 + a1 + a2 + a3 + a4 + 8 * a + a5 + a2 < 2 ^ 64 := by omega

private theorem il_align4_bv (x : BitVec 32) :
    ((4#64 * BitVec.setWidth 64 x + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64) =
      BitVec.ofNat 64 (align8Nat (4 * x.toNat)) := by
  rw [il_mul4_eq]; exact bv64_align8_eq (il_4x_add7_lt x.isLt)

private theorem il_align1_bv (x : BitVec 32) :
    ((BitVec.setWidth 64 x + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64) =
      BitVec.ofNat 64 (align8Nat x.toNat) := by
  rw [il_sw_eq]; exact bv64_align8_eq (il_x_add7_lt x.isLt)

private theorem il_mul8_bv (x : BitVec 32) :
    8#64 * BitVec.setWidth 64 x = BitVec.ofNat 64 (8 * x.toNat) :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_setWidth,
      show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (il_u32_lt_u64 x)])

private theorem il_alignM_bv (x : BitVec 32) :
    ((BitVec.setWidth 64 x + 8#64) &&& 0xFFFFFFFFFFFFFFF8#64) =
      BitVec.ofNat 64 (align8Nat (x.toNat + 1)) := by
  rw [show BitVec.setWidth 64 x + 8#64 = BitVec.ofNat 64 (x.toNat + 1) + 7#64 from
    BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_setWidth,
        show (8#64 : BitVec 64).toNat = 8 from rfl,
        show (7#64 : BitVec 64).toNat = 7 from rfl, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (il_u32_lt_u64 x),
        Nat.mod_eq_of_lt (il_x_add1_lt x.isLt)])]
  exact bv64_align8_eq (il_x_add1_add7_lt x.isLt)

private theorem wc_layout_need_le (s : WcCtxState)
    (hNgt : ¬ s.work_cap.toNat <
      ((168 : BitVec 64).toNat +
        ((4 * BitVec.setWidth 64 s.L + 7 &&& 18446744073709551608) : BitVec 64).toNat +
        ((BitVec.setWidth 64 s.L + 7 &&& 18446744073709551608) : BitVec 64).toNat +
        ((4 * BitVec.setWidth 64 s.n_bad + 7 &&& 18446744073709551608) : BitVec 64).toNat +
        ((4 * BitVec.setWidth 64 s.C + 7 &&& 18446744073709551608) : BitVec 64).toNat +
        (8 : BitVec 64).toNat * (s.A.toNat % 2 ^ 64) +
        ((BitVec.setWidth 64 s.M + 8 &&& 18446744073709551608) : BitVec 64).toNat +
        ((BitVec.setWidth 64 s.L + 7 &&& 18446744073709551608) : BitVec 64).toNat) % 2 ^ 64) :
    wcNeedBytes s ≤ s.work_cap.toNat := by
  have hAl1 := align8Nat_le_add7 (4 * s.L.toNat)
  have hAl2 := align8Nat_le_add7 s.L.toNat
  have hAl3 := align8Nat_le_add7 (4 * s.n_bad.toNat)
  have hAl4 := align8Nat_le_add7 (4 * s.C.toNat)
  have hAl5 := align8Nat_le_add7 (s.M.toNat + 1)
  rw [show (4 * BitVec.setWidth 64 s.L + 7 &&& 18446744073709551608) =
      BitVec.ofNat 64 (align8Nat (4 * s.L.toNat)) from il_align4_bv s.L,
    show (BitVec.setWidth 64 s.L + 7 &&& 18446744073709551608) =
      BitVec.ofNat 64 (align8Nat s.L.toNat) from il_align1_bv s.L,
    show (4 * BitVec.setWidth 64 s.n_bad + 7 &&& 18446744073709551608) =
      BitVec.ofNat 64 (align8Nat (4 * s.n_bad.toNat)) from il_align4_bv s.n_bad,
    show (4 * BitVec.setWidth 64 s.C + 7 &&& 18446744073709551608) =
      BitVec.ofNat 64 (align8Nat (4 * s.C.toNat)) from il_align4_bv s.C,
    show (BitVec.setWidth 64 s.M + 8 &&& 18446744073709551608) =
      BitVec.ofNat 64 (align8Nat (s.M.toNat + 1)) from il_alignM_bv s.M] at hNgt
  have hA1 : align8Nat (4 * s.L.toNat) < 2 ^ 64 := il_al4_lt s.L.isLt hAl1
  have hA2 : align8Nat s.L.toNat < 2 ^ 64 := il_al1_lt s.L.isLt hAl2
  have hA3 : align8Nat (4 * s.n_bad.toNat) < 2 ^ 64 := il_al4_lt s.n_bad.isLt hAl3
  have hA4 : align8Nat (4 * s.C.toNat) < 2 ^ 64 := il_al4_lt s.C.isLt hAl4
  have hA5 : align8Nat (s.M.toNat + 1) < 2 ^ 64 := il_alM_lt s.M.isLt hAl5
  have hSum64 := il_sum64_lt s.L.isLt s.n_bad.isLt s.C.isLt s.A.isLt s.M.isLt
    hAl1 hAl2 hAl3 hAl4 hAl5
  unfold wcNeedBytes wcCtxBytesNat
  simp only [BitVec.toNat_ofNat] at hNgt
  rw [show (168 : BitVec 64).toNat = 168 from rfl,
    show (8 : BitVec 64).toNat = 8 from rfl,
    Nat.mod_eq_of_lt hA1, Nat.mod_eq_of_lt hA2, Nat.mod_eq_of_lt hA3,
    Nat.mod_eq_of_lt hA4, Nat.mod_eq_of_lt hA5,
    Nat.mod_eq_of_lt (il_u32_lt_u64 s.A), Nat.mod_eq_of_lt hSum64] at hNgt
  exact Nat.le_of_not_lt hNgt

/-! ## 2. `wc_init_wp` -/

/-- FrameCalc V2 WP soundness for `wc_init`. -/
public theorem wc_init_wp (Γ : Env) :
    ∀ xs m Q X, wcInitSpec xs m Q X → Func.wp Γ wc_init_body xs m Q X := by
  rintro ⟨descPtr, ⟨⟩⟩ m Q X ⟨d, workBs, R, hDescNz, hWorkLen, hm, hQ⟩
  simp only [witDescMem_eq_At] at hm hQ
  sym =>
    fsteps_nogrp
    all_goals
      try (ftactic => first
        | (intro _; exact ⟨workBs, hWorkLen, hm⟩)
        | (intro h; exact absurd rfl h))
    tactic =>
      have hANz : d.aig_ptr ≠ 0#64 := ‹_›
      have hWNz : d.wit_ptr ≠ 0#64 := ‹_›
      have hWkNz : d.work_ptr ≠ 0#64 := ‹_›
      have hMod8 : d.work_ptr.toNat % 8 = 0 := bv64_mod8_zero_of_and7 ‹_›
      have hCap : wcCtxBytesNat ≤ d.work_cap.toNat := il_cap_of_not_lt ‹_›
      have hAigNw : d.aig_ptr.toNat + d.aig_len.toNat < 2 ^ 64 :=
        bv64_no_wrap_of_not_lt ‹_›
      have hWitNw : d.wit_ptr.toNat + d.wit_len.toNat < 2 ^ 64 :=
        bv64_no_wrap_of_not_lt ‹_›
      have hWkNw : d.work_ptr.toNat + d.work_cap.toNat < 2 ^ 64 :=
        bv64_no_wrap_of_not_lt ‹_›
      have hmReg := bytesMem_split_prefix_region_frame (wPtr := d.work_ptr) (m := m) hWorkLen hCap
        (Nat.le_of_lt d.work_cap.isLt)
        (R := Eq ((toWitDesc d).At descPtr) ⋆ R) (sep_cast hm (by sep_perm))
      obtain ⟨s0, hm0⟩ := region_to_wcCtxMem_frame hmReg
      rw [wcCtxMem_eq_At] at hm0
      clear hm hmReg
      sym =>
        fsteps_nogrp
        · ftactic => intro h; exact absurd h hWkNz
        · ftactic =>
            intro _
            let s1 : WcCtxState := {
              s0 with
              aig_ptr := d.aig_ptr, aig_len := d.aig_len, aig_pos := 0#64
              wit_ptr := d.wit_ptr, wit_len := d.wit_len, wit_pos := 0#64
              work_ptr := d.work_ptr, work_cap := d.work_cap
            }
            refine ⟨rfl, hANz, hWNz, hWkNz, hMod8, hCap, hAigNw, hWitNw, hWkNw,
              s1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
            rw [wcCtxMem_eq_At]
            have hEq : toWcCtx s1 =
                ((((((((toWcCtx s0).set_aig_ptr d.aig_ptr).set_aig_len d.aig_len).set_aig_pos
                  0#64).set_wit_ptr d.wit_ptr).set_wit_len d.wit_len).set_wit_pos
                    0#64).set_work_ptr d.work_ptr).set_work_cap d.work_cap := rfl
            rw [hEq]
            fperm

/-! ## 3. `wc_parse_hdr_wp` -/

private theorem bv32_ofNat_eq {x : BitVec 32} {n : Nat} (h : x.toNat = n) :
    BitVec.ofNat 32 n = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ← h, Nat.mod_eq_of_lt x.isLt]

private theorem wc_parse_hdr_finish {cx : BitVec 64} {s : WcCtxState} {aigBs : List UInt8}
    {R : Mem 64 → Prop} {Q : Post [.bool]} {mEnd : Mem 64}
    {mV iV lV oV aV bV cV jV fV nbad : BitVec 32} {p13 pEndB pEndF : BitVec 64}
    {fieldsB : List Nat}
    (hQ : ∀ (ok : Bool) (s' : WcCtxState) m',
      (ok = true →
        ∃ (hdr : AigerHdr19) (p1 : Nat),
          parseAigerHdr19 aigBs = some (hdr, p1) ∧
          s' = { s with
            M := BitVec.ofNat 32 hdr.M, I := BitVec.ofNat 32 hdr.I, L := BitVec.ofNat 32 hdr.L
            O := BitVec.ofNat 32 hdr.O, A := BitVec.ofNat 32 hdr.A
            B := BitVec.ofNat 32 hdr.B, C := BitVec.ofNat 32 hdr.C
            J := BitVec.ofNat 32 hdr.J, F := BitVec.ofNat 32 hdr.F
            n_bad := BitVec.ofNat 32 (if hdr.B = 0 then hdr.O else hdr.B)
            aig_pos := BitVec.ofNat 64 p1 } ∧
          WcHdrMatch s' hdr ∧ s'.aig_pos.toNat = p1) →
      (ok = false → s' = s) →
      (Eq ((toWcCtx s').At cx) ⋆ bytesMem s.aig_ptr aigBs ⋆ R) m' → Q (ok, ()) m')
    (hPfx : parseAigerHdrPrefix aigBs =
      some (mV.toNat, iV.toNat, lV.toNat, oV.toNat, aV.toNat, p13.toNat))
    (hTailB : parseHdr19Tail aigBs p13.toNat 4 [] = some (fieldsB, pEndB.toNat))
    (hbEq : bV.toNat = fieldsB.getD 0 0) (hcEq : cV.toNat = fieldsB.getD 1 0)
    (hjEq : jV.toNat = fieldsB.getD 2 0) (hfEq : fV.toNat = fieldsB.getD 3 0)
    (hPEq : pEndB.toNat = pEndF.toNat)
    (hMax : mV.toNat ≤ aigerMaxM) (hSum : mV.toNat = iV.toNat + lV.toNat + aV.toNat)
    (hNbad : nbad = if bV = 0#32 then oV else bV)
    (hmEnd :
      (Eq ((toWcCtx {
        s with
        M := mV, I := iV, L := lV, O := oV, A := aV
        B := bV, C := cV, J := jV, F := fV
        n_bad := nbad, aig_pos := pEndF
      }).At cx) ⋆ bytesMem s.aig_ptr aigBs ⋆ R) mEnd) :
    Q (true, ()) mEnd := by
  have hHdr := parseAigerHdr19_of_parts hPfx hTailB hMax hSum
  let hdr : AigerHdr19 := {
    M := mV.toNat, I := iV.toNat, L := lV.toNat, O := oV.toNat, A := aV.toNat
    B := fieldsB.getD 0 0, C := fieldsB.getD 1 0
    J := fieldsB.getD 2 0, F := fieldsB.getD 3 0
    nFields := 5 + fieldsB.length
  }
  have hBV_M : BitVec.ofNat 32 hdr.M = mV := bv32_ofNat_eq rfl
  have hBV_I : BitVec.ofNat 32 hdr.I = iV := bv32_ofNat_eq rfl
  have hBV_L : BitVec.ofNat 32 hdr.L = lV := bv32_ofNat_eq rfl
  have hBV_O : BitVec.ofNat 32 hdr.O = oV := bv32_ofNat_eq rfl
  have hBV_A : BitVec.ofNat 32 hdr.A = aV := bv32_ofNat_eq rfl
  have hBV_B : BitVec.ofNat 32 hdr.B = bV := bv32_ofNat_eq hbEq
  have hBV_C : BitVec.ofNat 32 hdr.C = cV := bv32_ofNat_eq hcEq
  have hBV_J : BitVec.ofNat 32 hdr.J = jV := bv32_ofNat_eq hjEq
  have hBV_F : BitVec.ofNat 32 hdr.F = fV := bv32_ofNat_eq hfEq
  have hBV_p : BitVec.ofNat 64 pEndB.toNat = pEndF := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, hPEq, Nat.mod_eq_of_lt pEndF.isLt]
  have hNbadBv : nbad = BitVec.ofNat 32 (if hdr.B = 0 then hdr.O else hdr.B) := by
    rw [hNbad]
    by_cases hb0 : bV = 0#32
    · subst hb0
      have hB0 : hdr.B = 0 := by change fieldsB.getD 0 0 = 0; rw [← hbEq]; rfl
      simp [hB0, hBV_O]
    · have hBne : hdr.B ≠ 0 := by
        intro h0; apply hb0; apply BitVec.eq_of_toNat_eq
        change bV.toNat = 0; rw [hbEq]; exact h0
      simp [hb0, hBne, hBV_B]
  have hNbadNat : nbad.toNat = if hdr.B = 0 then hdr.O else hdr.B := by
    rw [hNbad]
    by_cases hb0 : bV = 0#32
    · subst hb0
      have hB0 : hdr.B = 0 := by change fieldsB.getD 0 0 = 0; rw [← hbEq]; rfl
      simp only [↓reduceIte]; rw [hB0]; rfl
    · have hBne : hdr.B ≠ 0 := by
        intro h0; apply hb0; apply BitVec.eq_of_toNat_eq
        change bV.toNat = 0; rw [hbEq]; exact h0
      simp only [hb0, hBne, ↓reduceIte]; exact hbEq
  let s' : WcCtxState := {
    s with
    M := mV, I := iV, L := lV, O := oV, A := aV
    B := bV, C := cV, J := jV, F := fV
    n_bad := nbad, aig_pos := pEndF
  }
  refine hQ true s' mEnd (fun _ => ⟨hdr, pEndB.toNat, hHdr, ?_, ?_, hPEq.symm⟩)
    (fun h => by cases h) hmEnd
  · simp [s', hBV_M, hBV_I, hBV_L, hBV_O, hBV_A, hBV_B, hBV_C, hBV_J, hBV_F, hNbadBv, hBV_p]
  · exact ⟨rfl, rfl, rfl, rfl, rfl, hbEq, hcEq, hjEq, hfEq, hNbadNat, hMax, hSum⟩

private theorem wc_parse_hdr_pfx_and_tail {aigBs : List UInt8}
    {mV iV lV oV aV bV cV jV fV : BitVec 32}
    {p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 pEndB pEndC pEndJ pEndF : BitVec 64}
    {ok0 ok1 ok2 ok3 ok4 ok5 ok6 ok7 ok8 ok9 ok10 ok11 ok12 okB okC okJ okF : Bool}
    {aigLen : BitVec 64} (hTake : aigBs.take aigLen.toNat = aigBs)
    (h0T : ok0 = true → parseCh (aigBs.take aigLen.toNat) (0#64).toNat ⟨97#8⟩ = some p1.toNat)
    (h1T : ok1 = true → parseCh (aigBs.take aigLen.toNat) p1.toNat ⟨105#8⟩ = some p2.toNat)
    (h2T : ok2 = true → parseCh (aigBs.take aigLen.toNat) p2.toNat ⟨103#8⟩ = some p3.toNat)
    (h3T : ok3 = true → parseCh (aigBs.take aigLen.toNat) p3.toNat ⟨32#8⟩ = some p4.toNat)
    (h4T : ok4 = true → parseDec (aigBs.take aigLen.toNat) p4.toNat =
      some (UInt32.ofBitVec mV, p5.toNat))
    (h5T : ok5 = true → parseCh (aigBs.take aigLen.toNat) p5.toNat ⟨32#8⟩ = some p6.toNat)
    (h6T : ok6 = true → parseDec (aigBs.take aigLen.toNat) p6.toNat =
      some (UInt32.ofBitVec iV, p7.toNat))
    (h7T : ok7 = true → parseCh (aigBs.take aigLen.toNat) p7.toNat ⟨32#8⟩ = some p8.toNat)
    (h8T : ok8 = true → parseDec (aigBs.take aigLen.toNat) p8.toNat =
      some (UInt32.ofBitVec lV, p9.toNat))
    (h9T : ok9 = true → parseCh (aigBs.take aigLen.toNat) p9.toNat ⟨32#8⟩ = some p10.toNat)
    (h10T : ok10 = true → parseDec (aigBs.take aigLen.toNat) p10.toNat =
      some (UInt32.ofBitVec oV, p11.toNat))
    (h11T : ok11 = true → parseCh (aigBs.take aigLen.toNat) p11.toNat ⟨32#8⟩ = some p12.toNat)
    (h12T : ok12 = true → parseDec (aigBs.take aigLen.toNat) p12.toNat =
      some (UInt32.ofBitVec aV, p13.toNat))
    (hBT : okB = true → ∃ fs, parseHdr19Tail (aigBs.take aigLen.toNat) p13.toNat 4 [] =
      some (fs, pEndB.toNat) ∧ bV.toNat = fs.getD 0 0)
    (hCT : okC = true → ∃ fs, parseHdr19Tail (aigBs.take aigLen.toNat) p13.toNat 4 [] =
      some (fs, pEndC.toNat) ∧ cV.toNat = fs.getD 1 0)
    (hJT : okJ = true → ∃ fs, parseHdr19Tail (aigBs.take aigLen.toNat) p13.toNat 4 [] =
      some (fs, pEndJ.toNat) ∧ jV.toNat = fs.getD 2 0)
    (hFT : okF = true → ∃ fs, parseHdr19Tail (aigBs.take aigLen.toNat) p13.toNat 4 [] =
      some (fs, pEndF.toNat) ∧ fV.toNat = fs.getD 3 0)
    (hok0 : ok0 = true) (hok1 : ok1 = true) (hok2 : ok2 = true) (hok3 : ok3 = true)
    (hok4 : ok4 = true) (hok5 : ok5 = true) (hok6 : ok6 = true) (hok7 : ok7 = true)
    (hok8 : ok8 = true) (hok9 : ok9 = true) (hok10 : ok10 = true) (hok11 : ok11 = true)
    (hok12 : ok12 = true) (hokB : okB = true) (hokC : okC = true) (hokJ : okJ = true)
    (hokF : okF = true) :
    parseAigerHdrPrefix aigBs =
      some (mV.toNat, iV.toNat, lV.toNat, oV.toNat, aV.toNat, p13.toNat) ∧
    ∃ fieldsB,
      parseHdr19Tail aigBs p13.toNat 4 [] = some (fieldsB, pEndB.toNat) ∧
      bV.toNat = fieldsB.getD 0 0 ∧ cV.toNat = fieldsB.getD 1 0 ∧
      jV.toNat = fieldsB.getD 2 0 ∧ fV.toNat = fieldsB.getD 3 0 ∧
      pEndB.toNat = pEndF.toNat := by
  obtain ⟨fieldsB, hTailB, hbEq⟩ := hBT hokB
  obtain ⟨fieldsC, hTailC, hcEq⟩ := hCT hokC
  obtain ⟨fieldsJ, hTailJ, hjEq⟩ := hJT hokJ
  obtain ⟨fieldsF, hTailF, hfEq⟩ := hFT hokF
  rw [hTake] at hTailB hTailC hTailJ hTailF
  rw [hTailB, Option.some.injEq, Prod.mk.injEq] at hTailC
  rcases hTailC with ⟨rfl, _⟩
  rw [hTailB, Option.some.injEq, Prod.mk.injEq] at hTailJ
  rcases hTailJ with ⟨rfl, _⟩
  rw [hTailB, Option.some.injEq, Prod.mk.injEq] at hTailF
  rcases hTailF with ⟨rfl, hPEq⟩
  have hPfx : parseAigerHdrPrefix aigBs =
      some (mV.toNat, iV.toNat, lV.toNat, oV.toNat, aV.toNat, p13.toNat) := by
    have c0 := parseCh0_bv_some_wc 97 h0T hok0
    have c1 := parseCh_bv_some_wc 105 h1T hok1
    have c2 := parseCh_bv_some_wc 103 h2T hok2
    have c3 := parseCh_bv_some_wc 32 h3T hok3
    have d4 := h4T hok4
    have c5 := parseCh_bv_some_wc 32 h5T hok5
    have d6 := h6T hok6
    have c7 := parseCh_bv_some_wc 32 h7T hok7
    have d8 := h8T hok8
    have c9 := parseCh_bv_some_wc 32 h9T hok9
    have d10 := h10T hok10
    have c11 := parseCh_bv_some_wc 32 h11T hok11
    have d12 := h12T hok12
    rw [hTake] at c0 c1 c2 c3 d4 c5 d6 c7 d8 c9 d10 c11 d12
    unfold parseAigerHdrPrefix
    simp only [bind, Option.bind]
    rw [c0]; dsimp only; rw [c1]; dsimp only
    rw [c2]; dsimp only; rw [c3]; dsimp only
    rw [d4]; dsimp only; rw [c5]; dsimp only
    rw [d6]; dsimp only; rw [c7]; dsimp only
    rw [d8]; dsimp only; rw [c9]; dsimp only
    rw [d10]; dsimp only; rw [c11]; dsimp only
    rw [d12]; rfl
  exact ⟨hPfx, fieldsB, hTailB, hbEq, hcEq, hjEq, hfEq, hPEq⟩

private theorem wc_parse_hdr_branch {cx : BitVec 64} {s : WcCtxState} {aigBs : List UInt8}
    {mV iV lV oV aV bV cV jV fV nbad : BitVec 32} {p13 pEndB pEndF : BitVec 64}
    {fieldsB : List Nat} {R : Mem 64 → Prop} {Q : Post [.bool]} {mEnd : Mem 64}
    (hMS : mV.toNat ≤ aigerMaxM ∧ mV.toNat = iV.toNat + lV.toNat + aV.toNat)
    (hPfx : parseAigerHdrPrefix aigBs =
      some (mV.toNat, iV.toNat, lV.toNat, oV.toNat, aV.toNat, p13.toNat))
    (hTailB : parseHdr19Tail aigBs p13.toNat 4 [] = some (fieldsB, pEndB.toNat))
    (hbEq : bV.toNat = fieldsB.getD 0 0) (hcEq : cV.toNat = fieldsB.getD 1 0)
    (hjEq : jV.toNat = fieldsB.getD 2 0) (hfEq : fV.toNat = fieldsB.getD 3 0)
    (hPEq : pEndB.toNat = pEndF.toNat)
    (hQ : ∀ (ok : Bool) (s' : WcCtxState) m',
      (ok = true →
        ∃ (hdr : AigerHdr19) (p1 : Nat),
          parseAigerHdr19 aigBs = some (hdr, p1) ∧
          s' = { s with
            M := BitVec.ofNat 32 hdr.M, I := BitVec.ofNat 32 hdr.I, L := BitVec.ofNat 32 hdr.L
            O := BitVec.ofNat 32 hdr.O, A := BitVec.ofNat 32 hdr.A
            B := BitVec.ofNat 32 hdr.B, C := BitVec.ofNat 32 hdr.C
            J := BitVec.ofNat 32 hdr.J, F := BitVec.ofNat 32 hdr.F
            n_bad := BitVec.ofNat 32 (if hdr.B = 0 then hdr.O else hdr.B)
            aig_pos := BitVec.ofNat 64 p1 } ∧
          WcHdrMatch s' hdr ∧ s'.aig_pos.toNat = p1) →
      (ok = false → s' = s) →
      (Eq ((toWcCtx s').At cx) ⋆ bytesMem s.aig_ptr aigBs ⋆ R) m' → Q (ok, ()) m')
    (hNb : nbad = if bV = 0#32 then oV else bV)
    (hm : (Eq (((((((((((((toWcCtx s).set_M mV).set_I iV).set_L lV).set_O oV).set_A
      aV).set_B bV).set_C cV).set_J jV).set_F fV).set_n_bad nbad).set_aig_pos pEndF).At cx) ⋆
      bytesMem s.aig_ptr aigBs ⋆ R) mEnd) :
    Q (true, ()) mEnd :=
  wc_parse_hdr_finish hQ hPfx hTailB hbEq hcEq hjEq hfEq hPEq hMS.1 hMS.2 hNb hm

/-- FrameCalc V2 WP soundness for `wc_parse_hdr`. -/
public theorem wc_parse_hdr_wp (Γ : Env)
    (hPch : Γ.Has "fd_pch" fdPchSpec) (hPnum : Γ.Has "fd_pnum" fdPnumSpec)
    (hTail : Γ.Has "fd19_hdr_tail" fd19HdrTailSpec) :
    ∀ xs m Q X, wcParseHdrSpec xs m Q X → Func.wp Γ wc_parse_hdr_body xs m Q X := by
  rintro ⟨cx, ⟨⟩⟩ m Q X ⟨s, aigBs, R, hLen, hNw, hm, hQ⟩
  have hTake : aigBs.take s.aig_len.toNat = aigBs := by rw [hLen]; exact List.take_length
  simp only [wcCtxMem_eq_At] at hm hQ
  have hFailM : Q (false, ()) m := hQ false s m (fun h => by cases h) (fun _ => rfl) hm
  sym =>
    fsteps_nogrp
    fcall hPch; rename_i ok0 p1 h0T _; fsteps_nogrp
    · fcall hPch; rename_i ok1 p2 h1T _; fsteps_nogrp
      · fcall hPch; rename_i ok2 p3 h2T _; fsteps_nogrp
        · fcall hPch; rename_i ok3 p4 h3T _; fsteps_nogrp
          · fcall hPnum; rename_i ok4 p5 mV h4T _; fsteps_nogrp
            · fcall hPch; rename_i ok5 p6 h5T _; fsteps_nogrp
              · fcall hPnum; rename_i ok6 p7 iV h6T _; fsteps_nogrp
                · fcall hPch; rename_i ok7 p8 h7T _; fsteps_nogrp
                  · fcall hPnum; rename_i ok8 p9 lV h8T _; fsteps_nogrp
                    · fcall hPch; rename_i ok9 p10 h9T _; fsteps_nogrp
                      · fcall hPnum; rename_i ok10 p11 oV h10T _; fsteps_nogrp
                        · fcall hPch; rename_i ok11 p12 h11T _; fsteps_nogrp
                          · fcall hPnum; rename_i ok12 p13 aV h12T _; fsteps_nogrp
                            · fcall hTail; rename_i okB pEndB bV mB hBT _; fsteps_nogrp
                              · fcall hTail; rename_i okC pEndC cV mC hCT _; fsteps_nogrp
                                · fcall hTail; rename_i okJ pEndJ jV mJ hJT _; fsteps_nogrp
                                  · fcall hTail; rename_i okF pEndF fV mF hFT _; fsteps_nogrp
                                    · ftactic =>
                                        exact hQ false s mF (fun h => by cases h) (fun _ => rfl)
                                          (by fperm)
                                    · ftactic =>
                                        exact hQ false s mF (fun h => by cases h) (fun _ => rfl)
                                          (by fperm)
                                    · fsteps
                                      · ftactic =>
                                          obtain ⟨hPfx, _, hTailB, hbEq, hcEq, hjEq, hfEq, hPEq⟩ :=
                                            wc_parse_hdr_pfx_and_tail hTake h0T h1T h2T h3T h4T h5T
                                              h6T h7T h8T h9T h10T h11T h12T hBT hCT hJT hFT ‹_›
                                              ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
                                              ‹_› ‹_› ‹_›
                                          exact wc_parse_hdr_branch
                                            ((fd19_aig_hdr_check_iff mV iV lV aV).mp ⟨‹_›, ‹_›⟩)
                                            hPfx hTailB hbEq hcEq hjEq hfEq hPEq
                                            hQ
                                            (by
                                              simp only [show bV = 0#32 from ‹bV = 0›, ↓reduceIte]
                                              rfl)
                                            (by fperm)
                                      · ftactic =>
                                          obtain ⟨hPfx, _, hTailB, hbEq, hcEq, hjEq, hfEq, hPEq⟩ :=
                                            wc_parse_hdr_pfx_and_tail hTake h0T h1T h2T h3T h4T h5T
                                              h6T h7T h8T h9T h10T h11T h12T hBT hCT hJT hFT ‹_›
                                              ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
                                              ‹_› ‹_› ‹_›
                                          exact wc_parse_hdr_branch
                                            ((fd19_aig_hdr_check_iff mV iV lV aV).mp ⟨‹_›, ‹_›⟩)
                                            hPfx hTailB hbEq hcEq hjEq hfEq hPEq
                                            hQ
                                            (by
                                              simp only [show bV ≠ 0#32 from ‹¬bV = 0›, ↓reduceIte]
                                              rfl)
                                            (by fperm)
                                    · ftactic =>
                                        exact hQ false s mF (fun h => by cases h) (fun _ => rfl)
                                          (by fperm)
                                  · ftactic =>
                                      exact hQ false s mJ (fun h => by cases h) (fun _ => rfl)
                                        (by fperm)
                                · ftactic =>
                                    exact hQ false s mC (fun h => by cases h) (fun _ => rfl)
                                      (by fperm)
                              · ftactic =>
                                  exact hQ false s mB (fun h => by cases h) (fun _ => rfl)
                                    (by fperm)
                            · ftactic => exact hFailM
                          · ftactic => exact hFailM
                        · ftactic => exact hFailM
                      · ftactic => exact hFailM
                    · ftactic => exact hFailM
                  · ftactic => exact hFailM
                · ftactic => exact hFailM
              · ftactic => exact hFailM
            · ftactic => exact hFailM
          · ftactic => exact hFailM
        · ftactic => exact hFailM
      · ftactic => exact hFailM
    · ftactic => exact hFailM

/-! ## 4. `wc_layout_wp` -/

private theorem wc_layout_ok_of_mem {s s' : WcCtxState} {R : Mem 64 → Prop} {m' : Mem 64}
    (hPres : WcLayoutPreserves s' s) (hPtrs : WcArenaPtrs s')
    (hm' : (wcCtxMem s'.work_ptr s' ⋆
      region (s'.work_ptr + BitVec.ofNat 64 wcCtxBytesNat)
        (s'.work_cap.toNat - wcCtxBytesNat) ⋆ R) m') :
    ∃ s' lnxt lrst bad cons ands val st,
      WcLayoutPreserves s' s ∧ WcArenaPtrs s' ∧
        lnxt.length = s.L.toNat ∧ lrst.length = s.L.toNat ∧
        bad.length = s.n_bad.toNat ∧ cons.length = s.C.toNat ∧
        ands.length = 2 * s.A.toNat ∧ val.length = s.M.toNat + 1 ∧
        st.length = s.L.toNat ∧ (wcArenaMem s' lnxt lrst bad cons ands val st ⋆ R) m' := by
  obtain ⟨lnxt, lrst, bad, cons, ands, val, st, h1, h2, h3, h4, h5, h6, h7, hArena⟩ :=
    wcArenaMem_of_region hPtrs hm'
  have h8 := hPres.2.2.2.2.2.2.2.2
  have hM := h8.1
  have hL := h8.2.2.1
  have hA := h8.2.2.2.2.1
  have hC := h8.2.2.2.2.2.2.1
  have hNb := h8.2.2.2.2.2.2.2.2.2
  exact ⟨s', lnxt, lrst, bad, cons, ands, val, st, hPres, hPtrs,
    hL ▸ h1, hL ▸ h2, hNb ▸ h3, hC ▸ h4, hA ▸ h5, hM ▸ h6, hL ▸ h7, hArena⟩

private theorem wc_layout_ctx_eq (s : WcCtxState) :
    let s' : WcCtxState := { s with
      lnxt := s.work_ptr + BitVec.ofNat 64 wcCtxBytesNat
      lrst := s.work_ptr + BitVec.ofNat 64 wcCtxBytesNat +
        BitVec.ofNat 64 (align8Nat (4 * s.L.toNat))
      bad := s.work_ptr + BitVec.ofNat 64 wcCtxBytesNat +
        BitVec.ofNat 64 (align8Nat (4 * s.L.toNat)) +
        BitVec.ofNat 64 (align8Nat s.L.toNat)
      cons := s.work_ptr + BitVec.ofNat 64 wcCtxBytesNat +
        BitVec.ofNat 64 (align8Nat (4 * s.L.toNat)) +
        BitVec.ofNat 64 (align8Nat s.L.toNat) + BitVec.ofNat 64 (align8Nat (4 * s.n_bad.toNat))
      ands := s.work_ptr + BitVec.ofNat 64 wcCtxBytesNat +
        BitVec.ofNat 64 (align8Nat (4 * s.L.toNat)) +
        BitVec.ofNat 64 (align8Nat s.L.toNat) + BitVec.ofNat 64 (align8Nat (4 * s.n_bad.toNat)) +
        BitVec.ofNat 64 (align8Nat (4 * s.C.toNat))
      val := s.work_ptr + BitVec.ofNat 64 wcCtxBytesNat +
        BitVec.ofNat 64 (align8Nat (4 * s.L.toNat)) +
        BitVec.ofNat 64 (align8Nat s.L.toNat) + BitVec.ofNat 64 (align8Nat (4 * s.n_bad.toNat)) +
        BitVec.ofNat 64 (align8Nat (4 * s.C.toNat)) + BitVec.ofNat 64 (8 * s.A.toNat)
      state := s.work_ptr + BitVec.ofNat 64 wcCtxBytesNat +
        BitVec.ofNat 64 (align8Nat (4 * s.L.toNat)) + BitVec.ofNat 64 (align8Nat s.L.toNat) +
        BitVec.ofNat 64 (align8Nat (4 * s.n_bad.toNat)) +
        BitVec.ofNat 64 (align8Nat (4 * s.C.toNat)) +
        BitVec.ofNat 64 (8 * s.A.toNat) + BitVec.ofNat 64 (align8Nat (s.M.toNat + 1))
    }
    toWcCtx s' =
      (((((((toWcCtx s).set_lnxt (s.work_ptr + 168#64)).set_lrst
        (s.work_ptr + 168#64 + (4#64 * BitVec.setWidth 64 s.L + 7#64 &&&
          0xFFFFFFFFFFFFFFF8#64))).set_bad
        (s.work_ptr + 168#64 + (4#64 * BitVec.setWidth 64 s.L + 7#64 &&&
          0xFFFFFFFFFFFFFFF8#64) +
          (BitVec.setWidth 64 s.L + 7#64 &&& 0xFFFFFFFFFFFFFFF8#64))).set_cons
        (s.work_ptr + 168#64 + (4#64 * BitVec.setWidth 64 s.L + 7#64 &&&
          0xFFFFFFFFFFFFFFF8#64) +
          (BitVec.setWidth 64 s.L + 7#64 &&& 0xFFFFFFFFFFFFFFF8#64) +
          (4#64 * BitVec.setWidth 64 s.n_bad + 7#64 &&& 0xFFFFFFFFFFFFFFF8#64))).set_ands
        (s.work_ptr + 168#64 + (4#64 * BitVec.setWidth 64 s.L + 7#64 &&&
          0xFFFFFFFFFFFFFFF8#64) +
          (BitVec.setWidth 64 s.L + 7#64 &&& 0xFFFFFFFFFFFFFFF8#64) +
          (4#64 * BitVec.setWidth 64 s.n_bad + 7#64 &&& 0xFFFFFFFFFFFFFFF8#64) +
          (4#64 * BitVec.setWidth 64 s.C + 7#64 &&& 0xFFFFFFFFFFFFFFF8#64))).set_val
        (s.work_ptr + 168#64 + (4#64 * BitVec.setWidth 64 s.L + 7#64 &&&
          0xFFFFFFFFFFFFFFF8#64) +
          (BitVec.setWidth 64 s.L + 7#64 &&& 0xFFFFFFFFFFFFFFF8#64) +
          (4#64 * BitVec.setWidth 64 s.n_bad + 7#64 &&& 0xFFFFFFFFFFFFFFF8#64) +
          (4#64 * BitVec.setWidth 64 s.C + 7#64 &&& 0xFFFFFFFFFFFFFFF8#64) +
          8#64 * BitVec.setWidth 64 s.A)).set_state
        (s.work_ptr + 168#64 + (4#64 * BitVec.setWidth 64 s.L + 7#64 &&&
          0xFFFFFFFFFFFFFFF8#64) +
          (BitVec.setWidth 64 s.L + 7#64 &&& 0xFFFFFFFFFFFFFFF8#64) +
          (4#64 * BitVec.setWidth 64 s.n_bad + 7#64 &&& 0xFFFFFFFFFFFFFFF8#64) +
          (4#64 * BitVec.setWidth 64 s.C + 7#64 &&& 0xFFFFFFFFFFFFFFF8#64) +
          8#64 * BitVec.setWidth 64 s.A +
          (BitVec.setWidth 64 s.M + 8#64 &&& 0xFFFFFFFFFFFFFFF8#64)) := by
  intro s'
  have h0 : toWcCtx s' =
      (((((((toWcCtx s).set_lnxt s'.lnxt).set_lrst s'.lrst).set_bad s'.bad).set_cons
        s'.cons).set_ands s'.ands).set_val s'.val).set_state s'.state := rfl
  rw [h0]; dsimp only [s']
  rw [show BitVec.ofNat 64 wcCtxBytesNat = 168#64 from rfl,
    ← il_align4_bv s.L, ← il_align1_bv s.L, ← il_align4_bv s.n_bad,
    ← il_align4_bv s.C, ← il_mul8_bv s.A, ← il_alignM_bv s.M]

/-- FrameCalc V2 WP soundness for `wc_layout`. -/
public theorem wc_layout_wp (Γ : Env) :
    ∀ xs m Q X, wcLayoutSpec xs m Q X → Func.wp Γ wc_layout_body xs m Q X := by
  rintro ⟨cx, ⟨⟩⟩ m Q X ⟨s, R, hCxEq, hCap, hNw, hMBd, hm, hQ⟩
  subst hCxEq
  simp only [wcCtxMem_eq_At] at hm
  sym =>
    fsteps_nogrp
    · ftactic => intro h; cases h
    · ftactic => intro _; rw [← wcCtxMem_eq_At] at hm; exact hm
    · ftactic =>
        intro _
        have hNeedLe : wcNeedBytes s ≤ s.work_cap.toNat := wc_layout_need_le s hc
        let s' : WcCtxState := {
          s with
          lnxt := s.work_ptr + BitVec.ofNat 64 wcCtxBytesNat
          lrst := s.work_ptr + BitVec.ofNat 64 wcCtxBytesNat +
            BitVec.ofNat 64 (align8Nat (4 * s.L.toNat))
          bad := s.work_ptr + BitVec.ofNat 64 wcCtxBytesNat +
            BitVec.ofNat 64 (align8Nat (4 * s.L.toNat)) +
            BitVec.ofNat 64 (align8Nat s.L.toNat)
          cons := s.work_ptr + BitVec.ofNat 64 wcCtxBytesNat +
            BitVec.ofNat 64 (align8Nat (4 * s.L.toNat)) +
            BitVec.ofNat 64 (align8Nat s.L.toNat) +
            BitVec.ofNat 64 (align8Nat (4 * s.n_bad.toNat))
          ands := s.work_ptr + BitVec.ofNat 64 wcCtxBytesNat +
            BitVec.ofNat 64 (align8Nat (4 * s.L.toNat)) +
            BitVec.ofNat 64 (align8Nat s.L.toNat) +
            BitVec.ofNat 64 (align8Nat (4 * s.n_bad.toNat)) +
            BitVec.ofNat 64 (align8Nat (4 * s.C.toNat))
          val := s.work_ptr + BitVec.ofNat 64 wcCtxBytesNat +
            BitVec.ofNat 64 (align8Nat (4 * s.L.toNat)) +
            BitVec.ofNat 64 (align8Nat s.L.toNat) +
            BitVec.ofNat 64 (align8Nat (4 * s.n_bad.toNat)) +
            BitVec.ofNat 64 (align8Nat (4 * s.C.toNat)) +
            BitVec.ofNat 64 (8 * s.A.toNat)
          state := s.work_ptr + BitVec.ofNat 64 wcCtxBytesNat +
            BitVec.ofNat 64 (align8Nat (4 * s.L.toNat)) +
            BitVec.ofNat 64 (align8Nat s.L.toNat) +
            BitVec.ofNat 64 (align8Nat (4 * s.n_bad.toNat)) +
            BitVec.ofNat 64 (align8Nat (4 * s.C.toNat)) +
            BitVec.ofNat 64 (8 * s.A.toNat) +
            BitVec.ofNat 64 (align8Nat (s.M.toNat + 1))
        }
        have hPtrs : WcArenaPtrs s' :=
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hNeedLe⟩
        have hPres : WcLayoutPreserves s' s :=
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        refine wc_layout_ok_of_mem hPres hPtrs ?_
        rw [wcCtxMem_eq_At, wc_layout_ctx_eq s]
        fperm
    · ftactic => intro h; cases h

end LeanQbe.T.Examples.Cec.Witness.Proofs
