/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Parse.ar_parse_aig
public import LeanQbe.T.Examples.Arisca.Spec.Parse.ar_pnum
public import LeanQbe.T.Examples.Arisca.Spec.Parse.ar_pch
public import LeanQbe.T.Examples.Arisca.Spec.Parse.ar_pvarint
public import LeanQbe.T.Examples.Arisca.Spec.Header.ar_aalloc
public import LeanQbe.T.Examples.Arisca.Src.Parse
import LeanQbe.T.Examples.Arisca.Proofs.Parse.Basic
import LeanQbe.T.Examples.Arisca.Proofs.Lib.Ctx
import LeanQbe.T.Examples.Arisca.Proofs.Lib.Sem
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Examples.Arisca.Proofs.Lib.C0MemTactics
meta import LeanQbe.T.Examples.Arisca.Proofs.Lib.C0MemTactics
import LeanQbe.T.Logic.C0StepAttr
meta import LeanQbe.T.Logic.C0StepAttr
import LeanQbe.T.Logic.Arith
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `ar_parse_aig` (`Arisca.Proofs.Parse.ar_parse_aig`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Arisca.Proofs.Parse

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofKit
open LeanQbe.T.ProofUtil
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Parse
open LeanQbe.T.Examples.Arisca.Src.Parse
open LeanQbe.T.Examples.Arisca.Proofs.Lib

private structure AigLoopSt where
  p : BitVec 64
  ok : Bool
  j : BitVec 32

private theorem bv32_aig_lhs {I M A j : BitVec 32} (hMIA : M.toNat = I.toNat + A.toNat)
    (hM : M.toNat ≤ 0x3FFFFFF0) (hj : j.toNat < A.toNat) :
    (2#32 * (I + 1#32 + j)).toNat = 2 * (I.toNat + 1 + j.toNat) := by
  c0_bv_omega [hMIA, hM, hj]

private theorem bv32_sub_toNat {a b : BitVec 32} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by c0_bv_omega [h]

private theorem nat_sub_succ_eq {a j : Nat} (h : j < a) : a - j = (a - (j + 1)) + 1 := by omega
private theorem nat_aig_lhs_next (a b : Nat) :
    2 * (a + 1 + b) + 2 = 2 * (a + 1 + (b + 1)) := by omega

private theorem bv32_ne_zero_pos {d : BitVec 32} (h : d ≠ 0#32) : 0 < d.toNat :=
  Nat.pos_of_ne_zero fun h0 => h (BitVec.eq_of_toNat_eq (by simpa using h0))

private theorem bv32_aig_d0_le {I M A j d0 : BitVec 32}
    (hMIA : M.toNat = I.toNat + A.toNat) (hM : M.toNat ≤ 0x3FFFFFF0) (hj : j.toNat < A.toNat)
    (hnot : ¬ ((2#32 : BitVec 32).toNat * ((I.toNat + (1#32 : BitVec 32).toNat + j.toNat) %
      2 ^ 32)) % 2 ^ 32 < d0.toNat) : d0.toNat ≤ 2 * (I.toNat + 1 + j.toNat) := by
  rw [show (2#32 : BitVec 32).toNat = 2 from rfl, show (1#32 : BitVec 32).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (by omega : I.toNat + 1 + j.toNat < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : 2 * (I.toNat + 1 + j.toNat) < 2 ^ 32)] at hnot
  omega

private theorem bv32_aig_r0_le {I M A j d0 d1 : BitVec 32}
    (hMIA : M.toNat = I.toNat + A.toNat) (hM : M.toNat ≤ 0x3FFFFFF0) (hj : j.toNat < A.toNat)
    (hd0 : d0.toNat ≤ 2 * (I.toNat + 1 + j.toNat))
    (hnot : ¬ (2 ^ 32 - d0.toNat + (2#32 : BitVec 32).toNat *
      ((I.toNat + (1#32 : BitVec 32).toNat + j.toNat) % 2 ^ 32)) % 2 ^ 32 < d1.toNat) :
    d1.toNat ≤ 2 * (I.toNat + 1 + j.toNat) - d0.toNat := by
  have hd0_lt := d0.isLt
  rw [show (2#32 : BitVec 32).toNat = 2 from rfl, show (1#32 : BitVec 32).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (by omega : I.toNat + 1 + j.toNat < 2 ^ 32),
    show 2 ^ 32 - d0.toNat + 2 * (I.toNat + 1 + j.toNat) =
      2 ^ 32 + (2 * (I.toNat + 1 + j.toNat) - d0.toNat) by omega,
    Nat.add_mod_left,
    Nat.mod_eq_of_lt (by omega : 2 * (I.toNat + 1 + j.toNat) - d0.toNat < 2 ^ 32)] at hnot
  omega

private theorem aigLo32_pack (r1 r0 : BitVec 32) :
    aigLo32 (r1.setWidth 64 ||| (r0.setWidth 64 <<< 32)) = r1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [aigLo32, hi]

private theorem aigHi32_pack (r1 r0 : BitVec 32) :
    aigHi32 (r1.setWidth 64 ||| (r0.setWidth 64 <<< 32)) = r0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [aigHi32, hi, show 32 + i < 64 by omega, show ¬ (32 + i < 32) by omega,
    show i < 64 by omega]

private theorem aig_fail_collapse {cx b w : BitVec 64} {s2 : ArCtxState}
    {aig : List (BitVec 64)} {olit : List (BitVec 32)} {aigBytes : List UInt8}
    {wlen : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : w.toNat + wlen < 2 ^ 64)
    (htop2 : s2.top.toNat = 776 + 8 * aig.length + 4 * olit.length)
    (hle2 : s2.top.toNat ≤ wlen) (haig : s2.aig = w + 776#64)
    (hol : s2.olit = w + BitVec.ofNat 64 (776 + 8 * aig.length))
    (hm : (arCtxMem cx s2 ⋆ array64 s2.aig aig ⋆ array (t := i32) s2.olit olit ⋆
      region (w + s2.top) (wlen - s2.top.toNat) ⋆ bytes b aigBytes ⋆ R) m) :
    (arCtxMem cx s2 ⋆ region (w + 776#64) (wlen - 776) ⋆ bytes b aigBytes ⋆ R) m := by
  have hcol := aigArraysPre_collapse (m := m) (R := arCtxMem cx s2 ⋆ bytes b aigBytes ⋆ R)
    hfit htop2 hle2 haig hol (by framecalc)
  clear hm; framecalc using hcol

private theorem parseAig_header (bs : List UInt8) (M I O A p_hdr : Nat)
    (h4 : 4 ≤ bs.length) (hb0 : bs[0].toNat = 97) (hb1 : bs[1].toNat = 105)
    (hb2 : bs[2].toNat = 103) (hb3 : bs[3].toNat = 32)
    (hparse : ∀ (fail : Option Aig)
        (k : Nat → Nat → Nat → Nat → Nat → List Nat → Option Aig),
      (pnum 32 fail ((toNatBytes bs).drop 4) fun M' bs => pnum 32 fail bs fun I' bs =>
        pnum 32 fail bs fun L' bs => pnum 32 fail bs fun O' bs =>
          pnum 10 fail bs fun A' bs => k M' I' L' O' A' bs) =
      k M I 0 O A ((toNatBytes bs).drop p_hdr)) (hm : M = I + A) :
    parseAig (toNatBytes bs) =
      poutsGo none (fun outs bs' => pandsGo none (fun ands => some ⟨M, I, outs, ands⟩)
        A (Nat.mul 2 (Nat.add I 1)) [] bs') O [] ((toNatBytes bs).drop p_hdr) := by
  unfold parseAig rd
  have hcons : toNatBytes bs = 97 :: 105 :: 103 :: 32 :: (toNatBytes bs).drop 4 := by
    conv => lhs; rw [← List.drop_zero (l := toNatBytes bs)]
    rw [drop_toNatBytes_cons (by omega), drop_toNatBytes_cons (by omega),
      drop_toNatBytes_cons (by omega), drop_toNatBytes_cons (by omega), hb0, hb1, hb2, hb3]
  conv => lhs; rw [hcons]
  have hb : Nat.beq 97 97 = true ∧ Nat.beq 105 105 = true ∧
      Nat.beq 103 103 = true ∧ Nat.beq 32 32 = true := by decide
  simp only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]
  rw [hparse none (fun M' I' L' O' A' bs' => Bool.rec none
    (poutsGo none (fun outs bs => pandsGo none (fun ands => some ⟨M', I', outs, ands⟩)
      A' (Nat.mul 2 (Nat.add I' 1)) [] bs) O' [] bs')
    (Bool.rec false (Nat.beq M' (Nat.add I' A')) (Nat.beq L' 0)))]
  have hm' : Nat.beq M (Nat.add I A) = true := Nat.beq_eq.mpr hm
  simp only [Nat.beq_eq.mpr rfl, hm']

private theorem pch_ok_extract {bs : List UInt8} {n p p' : BitVec 64} {c : BitVec 8}
    (hok : (p.toNat < n.toNat ∧ (bs.getD p.toNat 0).toNat = c.toNat →
        true = true ∧ p' = p + 1 ∧ p'.toNat = p.toNat + 1 ∧ p.toNat + 1 ≤ n.toNat) ∧
      (¬ (p.toNat < n.toNat ∧ (bs.getD p.toNat 0).toNat = c.toNat) → true = false ∧ p' = p)) :
    p.toNat < n.toNat ∧ (bs.getD p.toNat 0).toNat = c.toNat ∧
      p' = p + 1 ∧ p'.toNat = p.toNat + 1 ∧ p.toNat + 1 ≤ n.toNat := by
  by_cases hcond : p.toNat < n.toNat ∧ (bs.getD p.toNat 0).toNat = c.toNat
  · obtain ⟨_, h1, h2, h3⟩ := hok.1 hcond; exact ⟨hcond.1, hcond.2, h1, h2, h3⟩
  · exact absurd (hok.2 hcond).1 (by decide)

private theorem u8_setWidth32_eq_nat {bs : List UInt8} {k c : Nat} (hk : k < bs.length)
    (hc : c < 256)
    (heq : (bs.getD k 0).toBitVec.setWidth 32 = BitVec.ofNat 32 c) :
    (bs[k]'hk).toNat = c := by
  have h := congrArg BitVec.toNat heq
  have hlt := (bs[k]'hk).toNat_lt
  simp only [BitVec.toNat_setWidth, UInt8.toNat_toBitVec, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : c < 2 ^ 32),
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some,
    Nat.mod_eq_of_lt (by omega : (bs[k]'hk).toNat < 2 ^ 32)] at h
  exact h

local macro "aig_hdr_num" del:num hPnum:ident hPch:ident aigBytes:ident s:ident m:ident hm:ident
    hc:ident hm_b:ident hm_f:ident frameB:ident okX:ident pX:ident valX:ident
    okXc:ident pXc:ident hstep:ident : tactic =>
  `(tactic| (
    ar_hsteps_nogrp; c0_hcall $hPnum
    refine ⟨$aigBytes, $frameB, by omega, by omega, $hm_b, ?_⟩
    intro $okX $pX $valX h_num; ar_hsplit; rotate_left
    · ar_hsteps; exact $hm_f $s rfl rfl rfl rfl rfl rfl rfl rfl rfl $m $hm
    obtain ⟨_, _, _, h_fn⟩ := h_num $hc; clear $hc
    ar_hsteps_nogrp; c0_hcall $hPch
    refine ⟨$aigBytes, $frameB, by omega, by omega, $hm_b, ?_⟩
    intro $okXc $pXc ⟨hc_a, hc_b⟩; ar_hsplit; rotate_left
    · ar_hsteps; exact $hm_f $s rfl rfl rfl rfl rfl rfl rfl rfl rfl $m $hm
    obtain ⟨hp_lt, hc_eq, _, hp_nat, _⟩ :=
      pch_ok_extract (by have hc_r := $hc; rw [hc_r] at hc_a hc_b; exact ⟨hc_a, hc_b⟩)
    have $hstep : ∀ {β} (fail : β) k, pnum $del fail ((toNatBytes $aigBytes).drop _) k =
        k (BitVec.toNat $valX) ((toNatBytes $aigBytes).drop (BitVec.toNat $pXc)) := fun fail k => by
      simpa [hp_nat] using h_fn $del fail k hp_lt hc_eq
    clear $hc))

/-- WP soundness proof for `ar_parse_aig` against `arParseAigSpec`. -/
public theorem ar_parse_aig_wp (Γ : LeanQbe.T.Env)
    (hPnum : Γ.Has "ar_pnum" arPnumSpec)
    (hPch : Γ.Has "ar_pch" arPchSpec)
    (hPvar : Γ.Has "ar_pvarint" arPvarintSpec)
    (hAlloc : Γ.Has "ar_aalloc" arAallocSpec) :
    ∀ xs m Q X, arParseAigSpec xs m Q X → Func.wp Γ ar_parse_aig_body xs m Q X := by
  rintro ⟨cx, b, n, ⟨⟩⟩ m Q X ⟨s, aigBytes, R, hwpos, htop0, hw776, hfit, hn, hm, hQ⟩
  have haig_len64 : aigBytes.length ≤ 2 ^ 64 := by have := n.isLt; omega
  have hm_fail : ∀ (s' : ArCtxState), s'.w = s.w → s'.wlen = s.wlen → s'.art = s.art →
      s'.nw = s.nw → s'.pos = s.pos → s'.rs_n = s.rs_n → s'.rs_ptop = s.rs_ptop →
      s'.rs_cap = s.rs_cap → s'.rs_pcap = s.rs_pcap → ∀ m',
      (arCtxMem cx s' ⋆ region (s.w + 776#64) (s.wlen.toNat - 776) ⋆
        bytes b aigBytes ⋆ R) m' → Q (false, ⟨⟩) m' :=
    fun s' hw hwlen hart hnw hpos hrn hrpt hrc hrpc m' hm' =>
      hQ false m' (Or.inl ⟨rfl, s', hw, hwlen, hart, hnw, hpos, hrn, hrpt, hrc, hrpc, hm'⟩)
  unfold Func.wp ar_parse_aig_body
  ar_hsplit
  · ar_hsteps; exact hm_fail s rfl rfl rfl rfl rfl rfl rfl rfl rfl m hm
  have hn4 : 4 ≤ n.toNat := Nat.le_of_not_lt hc
  have haig4 : 4 ≤ aigBytes.length := hn ▸ hn4
  clear hc
  sym =>
    fsteps_nogrp
    · tactic => exact hm_fail s rfl rfl rfl rfl rfl rfl rfl rfl rfl m hm
    · tactic => exact hm_fail s rfl rfl rfl rfl rfl rfl rfl rfl rfl m hm
    · tactic => exact hm_fail s rfl rfl rfl rfl rfl rfl rfl rfl rfl m hm
    · tactic => exact hm_fail s rfl rfl rfl rfl rfl rfl rfl rfl rfl m hm
    · tactic =>
        have hb0 : (aigBytes[0]'(by omega)).toNat = 97 := by
          have h := ‹BitVec.setWidth 32 _ = 97#32›
          simp +zetaDelta only [FC.ofInt_ofBytes_take1_zero_getD] at h
          exact u8_setWidth32_eq_nat (by omega) (by decide) h
        have hb1 : (aigBytes[1]'(by omega)).toNat = 105 := by
          have h := ‹BitVec.setWidth 32 _ = 105#32›
          simp +zetaDelta only [FC.ofInt_ofBytes_take1_getD] at h
          exact u8_setWidth32_eq_nat (by omega) (by decide) h
        have hb2 : (aigBytes[2]'(by omega)).toNat = 103 := by
          have h := ‹BitVec.setWidth 32 _ = 103#32›
          simp +zetaDelta only [FC.ofInt_ofBytes_take1_getD] at h
          exact u8_setWidth32_eq_nat (by omega) (by decide) h
        have hb3 : (aigBytes[3]'(by omega)).toNat = 32 := by
          have h := ‹BitVec.setWidth 32 _ = 32#32›
          simp +zetaDelta only [FC.ofInt_ofBytes_take1_getD] at h
          exact u8_setWidth32_eq_nat (by omega) (by decide) h
        have hm_bytes : (bytes b aigBytes ⋆
            (arCtxMem cx s ⋆ (region (s.w + 776#64) (s.wlen.toNat - 776) ⋆ R))) m := by
          framecalc
        let frameBytes : Mem 64 → Prop :=
          arCtxMem cx s ⋆ (region (s.w + 776#64) (s.wlen.toNat - 776) ⋆ R)
        aig_hdr_num 32 hPnum hPch aigBytes s m hm hc hm_bytes hm_fail frameBytes
          okM pM M okMc pMc hM_step
        aig_hdr_num 32 hPnum hPch aigBytes s m hm hc hm_bytes hm_fail frameBytes
          okI pI I okIc pIc hI_step
        aig_hdr_num 32 hPnum hPch aigBytes s m hm hc hm_bytes hm_fail frameBytes
          okL pL L okLc pLc hL_step
        aig_hdr_num 32 hPnum hPch aigBytes s m hm hc hm_bytes hm_fail frameBytes
          okO pO O okOc pOc hO_step
        aig_hdr_num 10 hPnum hPch aigBytes s m hm hc hm_bytes hm_fail frameBytes
          okA pA A okAc pAc hA_step
        ar_hsplit
        · ar_hsteps; exact hm_fail s rfl rfl rfl rfl rfl rfl rfl rfl rfl m hm
        have hL0 : L = 0#32 := by simpa using hc
        clear hc
        ar_hsplit
        · ar_hsteps; exact hm_fail s rfl rfl rfl rfl rfl rfl rfl rfl rfl m hm
        have hM_le : M.toNat ≤ 0x3FFFFFF0 := Nat.le_of_not_lt hc
        clear hc
        ar_hsplit
        · ar_hsteps; exact hm_fail s rfl rfl rfl rfl rfl rfl rfl rfl rfl m hm
        have hMIA : M.toNat = I.toNat + A.toNat := by
          have h := congrArg BitVec.toNat hc
          have := I.isLt; have := A.isLt; have := M.isLt
          simp only [BitVec.toNat_add, BitVec.toNat_setWidth] at h
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
        clear hc
        have hparse_hdr := parseAig_header aigBytes M.toNat I.toNat O.toNat A.toNat pAc.toNat
          (hn ▸ hn4) hb0 hb1 hb2 hb3 (fun fail k => by
            rw [hM_step fail, hI_step fail, hL_step fail, hO_step fail, hA_step fail, hL0]; rfl)
          hMIA
        clear hm_bytes frameBytes hn4 hb0 hb1 hb2 hb3 hM_step hI_step hL_step hO_step hA_step hL0
        let s0 : ArCtxState := { s with M := M, I := I, A := A, O := O }
        ar_hsteps_nogrp; dsimp only at hm
        have hm0 : (arCtxMem cx s0 ⋆ (region (s0.w + BitVec.ofNat 64 776) (s0.top.toNat - 776) ⋆
            (region (s0.w + s0.top) (s0.wlen.toNat - s0.top.toNat) ⋆
              (bytes b aigBytes ⋆ R)))) m := by
          have : s0.top.toNat = 776 := by simp [s0, htop0]
          framecalc using hm
        c0_hcall (ar_aalloc_seq_step Γ hAlloc (s := s0) (baseTop := 776)
          hwpos hfit (by rw [htop0]; decide) (by rw [htop0]; exact hw776) hm0)
        intro aigPtr top1 _ hbase1 htop1 hstep1 _; ar_hsteps_nogrp; dsimp only at hm
        let s1 : ArCtxState := { s0 with top := top1, aig := aigPtr }
        c0_hcall (ar_aalloc_seq_step Γ hAlloc (s := s1) (baseTop := 776)
          hwpos hfit hbase1 htop1 hm)
        intro olitPtr top2 _ hbase2 htop2 hstep2 _; clear hm; ar_hstraight; dsimp only at hm
        let s2 : ArCtxState :=
          { s with M := M, I := I, A := A, O := O, top := top2, aig := aigPtr, olit := olitPtr }
        dsimp only [s1, s0] at hbase2 htop2
        change (arCtxMem cx s2 ⋆ (region (s.w + 776#64) (top2.toNat - 776) ⋆
          (region (s.w + top2) (s.wlen.toNat - top2.toNat) ⋆ (bytes b aigBytes ⋆ R)))) m at hm
        have hm_fail2 : ∀ m', (arCtxMem cx s2 ⋆ region (s.w + 776#64) (s.wlen.toNat - 776) ⋆
            bytes b aigBytes ⋆ R) m' → Q (false, ⟨⟩) m' :=
          hm_fail s2 rfl rfl rfl rfl rfl rfl rfl rfl rfl
        clear hm_fail hm0
        have hfail2 : Q (false, ⟨⟩) m := hm_fail2 m (by have := s.w.isLt; framecalc using hm)
        ar_hsplit; · ar_hsteps; exact hfail2
        have haig_ne : aigPtr ≠ 0#64 := hc; clear hc
        ar_hsplit; · ar_hsteps; exact hfail2
        have holit_ne : olitPtr ≠ 0#64 := hc; clear hc
        rcases hstep1 with ⟨h0, _⟩ | ⟨_, haig_eq, ht1_eq⟩; · exact absurd h0 haig_ne
        rcases hstep2 with ⟨h0, _⟩ | ⟨_, hol_eq, ht2_eq⟩; · exact absurd h0 holit_ne
        have ha8M : align8 (776 + 8 * (M.toNat + 1)) = 776 + 8 * (M.toNat + 1) := by
          unfold align8; omega
        have hn8M : (8#64 * (M.setWidth 64 + 1#64)).toNat = 8 * (M.toNat + 1) := by
          have := M.isLt
          rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_setWidth,
            show (8#64 : BitVec 64).toNat = 8 from rfl,
            show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        have hn4O : (4 * O.setWidth 64).toNat = 4 * O.toNat := by
          have := O.isLt
          rw [BitVec.toNat_mul, BitVec.toNat_setWidth, show (4 : BitVec 64).toNat = 4 from rfl,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        have htop1_nat : top1.toNat = 776 + 8 * (M.toNat + 1) := by
          rw [ht1_eq, htop0, show (776#64 : BitVec 64).toNat = 776 from rfl,
            show align8 776 = 776 from rfl]; exact congrArg (776 + ·) hn8M
        have htop2_nat : top2.toNat = 776 + 8 * (M.toNat + 1) + 4 * O.toNat := by
          rw [ht2_eq, htop1_nat, ha8M]; exact congrArg (776 + 8 * (M.toNat + 1) + ·) hn4O
        have haig_fin : aigPtr = s.w + 776#64 := by
          rw [haig_eq, htop0, show (776#64 : BitVec 64).toNat = 776 from rfl,
            show align8 776 = 776 from rfl]
        have hol_fin : olitPtr = s.w + BitVec.ofNat 64 (776 + 8 * (M.toNat + 1)) := by
          rw [hol_eq, htop1_nat, ha8M]
        obtain ⟨aig, olit, haig_len, hol_len, hm_pop⟩ :=
          aig_pop_alloc (m := m) (R := arCtxMem cx s2 ⋆ bytes b aigBytes ⋆ R) htop2_nat
            (by framecalc using hm)
        clear hm hfail2 htop1_nat hn4O hn8M ha8M holit_ne haig_ne ht2_eq hol_eq ht1_eq haig_eq
          hbase2 htop1 hbase1 hwpos hw776 htop0 top1 s1 s0
        ar_hstraight
        refine c0_while_state (α := AigLoopSt) (fun st => (st.p, st.ok, st.j, ()))
          (fun st => O.toNat - st.j.toNat)
          (fun st m' => ∃ (olitCur : List (BitVec 32)) (acc : List Nat),
            st.j.toNat ≤ O.toNat ∧ olitCur.length = O.toNat ∧ acc.length = st.j.toNat ∧
            st.p.toNat ≤ aigBytes.length ∧ (arCtxMem cx s2 ⋆ array64 s2.aig aig ⋆
              array (t := i32) s2.olit olitCur ⋆
              region (s.w + s2.top) (s.wlen.toNat - s2.top.toNat) ⋆ bytes b aigBytes ⋆ R) m' ∧
            (∀ k < st.j.toNat,
              (olitCur.getD k 0#32).toNat = acc.reverse.getD k 0 ∧
              acc.reverse.getD k 0 / 2 ≤ M.toNat) ∧
            (∀ (fail : Option Aig) (k : List Nat → List Nat → Option Aig),
              poutsGo fail k O.toNat [] ((toNatBytes aigBytes).drop pAc.toNat) =
                poutsGo fail k (O.toNat - st.j.toNat) acc ((toNatBytes aigBytes).drop st.p.toNat)))
          (fun J hJ => by
            ar_hsteps; exact hJ ⟨pAc, okAc, 0#32⟩ m ⟨olit, [], by simp, hol_len, rfl,
              by dsimp only; omega, by framecalc using hm_pop, fun k hk => by simp at hk,
              fun _ _ => rfl⟩)
          (fun J1 st1 m1 ⟨olitCur, acc1, hj1, hol_cur, hacc1, hp1_le, hm1, hinv1, houts_fn⟩ hJ1 =>
            by
            ar_hsplit
            · have hj1_lt : st1.j.toNat < O.toNat := hc; clear hc
              have hm1_fail : Q (false, ⟨⟩) m1 := hm_fail2 m1 (aig_fail_collapse hfit
                (by change top2.toNat = _; rw [htop2_nat, haig_len, hol_cur]) htop2 haig_fin
                (by change olitPtr = _; rw [hol_fin, haig_len]) hm1)
              let frameO1 : Mem 64 → Prop := arCtxMem cx s2 ⋆ array64 s2.aig aig ⋆
                array (t := i32) s2.olit olitCur ⋆
                region (s.w + s2.top) (s.wlen.toNat - s2.top.toNat) ⋆ R
              have hm1_bytes : (bytes b aigBytes ⋆ frameO1) m1 := by
                clear hm_pop hm_fail2 hparse_hdr hinv1 houts_fn
                dsimp only [frameO1]; framecalc using hm1
              ar_hsteps_nogrp; c0_hcall hPnum
              refine ⟨aigBytes, frameO1, by omega, by omega, hm1_bytes, ?_⟩
              intro okO1 pO1 vO1 hvO1; ar_hsplit; rotate_left
              · ar_hsteps; exact hm1_fail
              obtain ⟨_, _, _, hvO1_fn⟩ := hvO1 hc; clear hc
              ar_hsteps_nogrp; c0_hcall hPch
              refine ⟨aigBytes, frameO1, by omega, by omega, hm1_bytes, ?_⟩
              intro okOc1 pOc1 ⟨hOc1a, hOc1b⟩; ar_hsplit; rotate_left
              · ar_hsteps; exact hm1_fail
              obtain ⟨hpO1_lt, hOc1_eq, _, hpOc1_nat, _⟩ :=
                pch_ok_extract (by rw [hc] at hOc1a hOc1b; exact ⟨hOc1a, hOc1b⟩)
              clear hc; ar_hsplit; · ar_hsteps; exact hm1_fail
              have hvO1_le : vO1.toNat ≤ 2 * M.toNat + 1 := by
                have := M.isLt
                rw [show BitVec.toNat 2 = 2 from rfl, show BitVec.toNat 1 = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega : 2 * M.toNat + 1 < 2 ^ 32)] at hc; omega
              clear hc hm1_fail hm1_bytes hm_fail2 hm_pop hparse_hdr frameO1
              ar_hsteps
              have hj1'_eq : (st1.j + 1#32).toNat = st1.j.toNat + 1 := bv32_add1_toNat_of_lt hj1_lt
              refine hJ1 ⟨pOc1, okOc1, st1.j + 1#32⟩ m
                (by dsimp only; rw [hj1'_eq]; exact Nat.sub_lt_sub_left hj1_lt (Nat.lt_succ_self _))
                ⟨olitCur.set st1.j.toNat vO1, vO1.toNat :: acc1,
                 by dsimp only; rw [hj1'_eq]; exact hj1_lt, by simp [hol_cur],
                 by simp [hj1'_eq, hacc1], by dsimp only; omega,
                 by clear hinv1 houts_fn; framecalc using hm, fun k hk => ?_, fun fail k => ?_⟩
              · dsimp only at hk; rw [hj1'_eq] at hk
                rw [getD_set_nat 0#32 olitCur st1.j.toNat vO1 (by omega),
                  getD_reverse_append 0 acc1 vO1.toNat k, hacc1]
                by_cases hlt : k < st1.j.toNat
                · simp only [hlt, show k ≠ st1.j.toNat by omega, ↓reduceIte]; exact hinv1 k hlt
                · simp only [show k = st1.j.toNat by omega, Nat.lt_irrefl, ↓reduceIte, true_and]
                  omega
              · dsimp only
                rw [hj1'_eq, houts_fn fail k, nat_sub_succ_eq hj1_lt, poutsGo_succ, hpOc1_nat]
                exact hvO1_fn 10 fail _ hpO1_lt hOc1_eq
            · have hj1_eq : st1.j.toNat = O.toNat := by omega
              clear hc hm_pop olit hol_len
              have houts_done : ∀ (fail : Option Aig) (k : List Nat → List Nat → Option Aig),
                  poutsGo fail k O.toNat [] ((toNatBytes aigBytes).drop pAc.toNat) =
                    k acc1.reverse ((toNatBytes aigBytes).drop st1.p.toNat) := fun fail k => by
                rw [houts_fn fail k, hj1_eq, Nat.sub_self]; rfl
              clear houts_fn
              refine c0_while_state (α := AigLoopSt) (fun st => (st.p, st.ok, st.j, ()))
                (fun st => A.toNat - st.j.toNat)
                (fun st m' => ∃ (aigCur : List (BitVec 64)) (acc2 : List (Nat × Nat)),
                  st.j.toNat ≤ A.toNat ∧ aigCur.length = M.toNat + 1 ∧
                  acc2.length = st.j.toNat ∧ st.p.toNat ≤ aigBytes.length ∧
                  (arCtxMem cx s2 ⋆ array64 s2.aig aigCur ⋆
                    array (t := i32) s2.olit olitCur ⋆
                    region (s.w + s2.top) (s.wlen.toNat - s2.top.toNat) ⋆
                    bytes b aigBytes ⋆ R) m' ∧
                  (∀ k < st.j.toNat,
                    let e := aigCur.getD (I.toNat + 1 + k) 0#64
                    let p := acc2.reverse.getD k (0, 0)
                    ((aigLo32 e).toNat = p.1 ∧ (aigHi32 e).toNat = p.2) ∨
                    ((aigLo32 e).toNat = p.2 ∧ (aigHi32 e).toNat = p.1)) ∧
                  (∀ k < st.j.toNat,
                    (acc2.reverse.getD k (0, 0)).1 / 2 < I.toNat + 1 + k ∧
                    (acc2.reverse.getD k (0, 0)).2 / 2 < I.toNat + 1 + k) ∧
                  (∀ (fail : Option Aig) (k : List (Nat × Nat) → Option Aig),
                    pandsGo fail k A.toNat (2 * (I.toNat + 1)) []
                        ((toNatBytes aigBytes).drop st1.p.toNat) =
                      pandsGo fail k (A.toNat - st.j.toNat) (2 * (I.toNat + 1 + st.j.toNat))
                        acc2 ((toNatBytes aigBytes).drop st.p.toNat)))
                (fun J2 hJ2 => by
                  ar_hsteps; exact hJ2 ⟨st1.p, st1.ok, 0#32⟩ m1 ⟨aig, [], by simp, haig_len, rfl,
                    hp1_le, hm1, fun k hk => by simp at hk, fun k hk => by simp at hk,
                    fun _ _ => rfl⟩)
                (fun J2 st2 m2 ⟨aigCur, acc2, hj2, haigc, hacc2, hp2_le, hm2,
                    hinv2_eq, hinv2_wf, hands_fn⟩ hJ2 => by
                  ar_hsplit
                  · have hj2_lt : st2.j.toNat < A.toNat := hc
                    clear hc hm1 hinv1 houts_done hparse_hdr
                    have hm2_fail : Q (false, ⟨⟩) m2 := hm_fail2 m2 (aig_fail_collapse hfit
                      (by change top2.toNat = _; rw [htop2_nat, haigc, hol_cur]) htop2 haig_fin
                      (by change olitPtr = _; rw [hol_fin, haigc]) hm2)
                    clear hm_fail2
                    let frameA2 : Mem 64 → Prop := arCtxMem cx s2 ⋆ array64 s2.aig aigCur ⋆
                      array (t := i32) s2.olit olitCur ⋆
                      region (s.w + s2.top) (s.wlen.toNat - s2.top.toNat) ⋆ R
                    have hm2_bytes : (bytes b aigBytes ⋆ frameA2) m2 := by
                      clear hinv2_eq hinv2_wf hands_fn; dsimp only [frameA2]; framecalc using hm2
                    ar_hsteps_nogrp; c0_hcall hPvar
                    refine ⟨aigBytes, frameA2, by omega, by omega, hm2_bytes, ?_⟩
                    intro okD0 pD0 d0 hd0; ar_hsplit; rotate_left
                    · ar_hsteps; exact hm2_fail
                    obtain ⟨_, hpD0_le, hd0_fn⟩ := hd0 hc; clear hc
                    ar_hsteps_nogrp; c0_hcall hPvar
                    refine ⟨aigBytes, frameA2, by omega, by omega, hm2_bytes, ?_⟩
                    intro okD1 pD1 d1 hd1; ar_hsplit; rotate_left
                    · ar_hsteps; exact hm2_fail
                    obtain ⟨_, hpD1_le, hd1_fn⟩ := hd1 hc; clear hc
                    ar_hsplit; · ar_hsteps; exact hm2_fail
                    have hd0_pos : 0 < d0.toNat := bv32_ne_zero_pos hc; clear hc
                    let nd := I + 1#32 + st2.j
                    have hnd_nat : nd.toNat = I.toNat + 1 + st2.j.toNat := by
                      have := I.isLt; have := st2.j.isLt; dsimp only [nd]
                      rw [BitVec.toNat_add, BitVec.toNat_add,
                        show (1#32 : BitVec 32).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                    let lhs := 2#32 * nd
                    have hlhs_nat : lhs.toNat = 2 * (I.toNat + 1 + st2.j.toNat) :=
                      bv32_aig_lhs hMIA hM_le hj2_lt
                    ar_hsplit; · ar_hsteps; exact hm2_fail
                    have hd0_le : d0.toNat ≤ lhs.toNat := by
                      rw [hlhs_nat]; exact bv32_aig_d0_le hMIA hM_le hj2_lt hc
                    clear hc; let r0 := lhs - d0
                    have hr0_nat : r0.toNat = lhs.toNat - d0.toNat := bv32_sub_toNat hd0_le
                    ar_hsplit; · ar_hsteps; exact hm2_fail
                    have hd1_le : d1.toNat ≤ r0.toNat := by
                      rw [hr0_nat, hlhs_nat]
                      exact bv32_aig_r0_le hMIA hM_le hj2_lt (by rw [← hlhs_nat]; exact hd0_le) hc
                    clear hc hm2_fail hm2_bytes frameA2
                    let r1 := r0 - d1
                    have hr1_nat : r1.toNat = r0.toNat - d1.toNat := bv32_sub_toNat hd1_le
                    ar_hsteps
                    have hj2'_eq : (st2.j + 1#32).toNat = st2.j.toNat + 1 :=
                      bv32_add1_toNat_of_lt hj2_lt
                    let packed : BitVec 64 := r1.setWidth 64 ||| (r0.setWidth 64 <<< 32)
                    refine hJ2 ⟨pD1, okD1, st2.j + 1#32⟩ m
                      (by dsimp only; rw [hj2'_eq]
                          exact Nat.sub_lt_sub_left hj2_lt (Nat.lt_succ_self _))
                      ⟨aigCur.set (I.toNat + 1 + st2.j.toNat) packed,
                        (r0.toNat, r1.toNat) :: acc2,
                        by dsimp only; rw [hj2'_eq]; exact hj2_lt, by simp [haigc],
                        by simp [hj2'_eq, hacc2], Nat.le_trans hpD1_le (hn ▸ Nat.le_refl _),
                        (by clear hinv2_eq hinv2_wf hands_fn
                            rw [show (1 : BitVec 32) = 1#32 from rfl,
                              show I + 1#32 + st2.j = nd from rfl, BitVec.toNat_setWidth, hnd_nat,
                              Nat.mod_eq_of_lt (by omega)] at hm
                            dsimp only [packed, r0, r1, lhs, nd]; framecalc using hm),
                        fun k hk => ?_, fun k hk => ?_, fun fail k => ?_⟩
                    · dsimp only at hk; rw [hj2'_eq] at hk
                      rw [getD_set_nat 0#64 aigCur (I.toNat + 1 + st2.j.toNat) packed (by omega),
                        getD_reverse_append (0, 0) acc2 (r0.toNat, r1.toNat) k, hacc2]
                      by_cases hlt : k < st2.j.toNat
                      · simp only [hlt, show I.toNat + 1 + k ≠ I.toNat + 1 + st2.j.toNat by omega,
                          ↓reduceIte]; exact hinv2_eq k hlt
                      · have heq : k = st2.j.toNat := by omega
                        subst heq; simp only [Nat.lt_irrefl, ↓reduceIte]
                        exact Or.inr ⟨congrArg BitVec.toNat (aigLo32_pack r1 r0),
                          congrArg BitVec.toNat (aigHi32_pack r1 r0)⟩
                    · dsimp only at hk; rw [hj2'_eq] at hk
                      rw [getD_reverse_append (0, 0) acc2 (r0.toNat, r1.toNat) k, hacc2]
                      by_cases hlt : k < st2.j.toNat
                      · simp only [hlt, ↓reduceIte]; exact hinv2_wf k hlt
                      · simp only [show k = st2.j.toNat by omega, Nat.lt_irrefl, ↓reduceIte]
                        constructor <;> omega
                    · dsimp only
                      rw [hj2'_eq, hands_fn fail k, nat_sub_succ_eq hj2_lt, pandsGo_succ,
                        hd0_fn fail, hd1_fn fail]
                      have hbeq0 : Nat.ble d0.toNat lhs.toNat = true := Nat.ble_eq.mpr hd0_le
                      have hne0 : Nat.beq d0.toNat 0 = false := by
                        cases hb : Nat.beq d0.toNat 0; · rfl
                        · exact absurd hd0_pos (by rw [Nat.beq_eq.mp hb]; decide)
                      have hble1 : Nat.ble d1.toNat (lhs.toNat - d0.toNat) = true :=
                        Nat.ble_eq.mpr (by rw [← hr0_nat]; exact hd1_le)
                      rw [← hlhs_nat, hne0, hbeq0, hble1, ← hr0_nat, ← hr1_nat, hlhs_nat,
                        nat_aig_lhs_next]
                  · have hj2_eq : st2.j.toNat = A.toNat :=
                      Nat.le_antisymm hj2 (Nat.le_of_not_lt hc)
                    clear hc hm_fail2
                    ar_hsteps
                    let g : Aig := ⟨M.toNat, I.toNat, acc1.reverse, acc2.reverse⟩
                    have hg_ands : g.ands.length = A.toNat := by
                      dsimp only [g]; simp [hacc2, hj2_eq]
                    have hg_outs : g.outs.length = O.toNat := by
                      dsimp only [g]; simp [hacc1, hj1_eq]
                    have hparse : parseAig (toNatBytes aigBytes) = some g := by
                      rw [hparse_hdr, houts_done, show Nat.mul 2 (Nat.add I.toNat 1) =
                          2 * (I.toNat + 1) from rfl, hands_fn none
                        (fun ands => some ⟨M.toNat, I.toNat, acc1.reverse, ands⟩),
                        hj2_eq, Nat.sub_self]; rfl
                    have hrep : AigRep g aigCur olitCur :=
                      ⟨by dsimp only [g]; rw [hMIA]; exact Nat.le_add_right _ _,
                       by dsimp only [g]; rw [hg_ands, hMIA],
                       by dsimp only [g]; rw [hg_ands, haigc, hMIA]; omega,
                       by rw [hg_outs]; exact hol_cur,
                       fun j hj => hinv2_eq j (by rw [hj2_eq, ← hg_ands]; exact hj),
                       fun j hj => (hinv1 j (by rw [hj1_eq, ← hg_outs]; exact hj)).1,
                       fun j hj => hinv2_wf j (by rw [hj2_eq, ← hg_ands]; exact hj),
                       fun j hj => (hinv1 j (by rw [hj1_eq, ← hg_outs]; exact hj)).2⟩
                    refine hQ true m2 (Or.inr ⟨rfl, g, aigCur, olitCur, s2, hparse, hrep, hM_le,
                      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                      rfl, rfl, hg_ands.symm, hg_outs.symm, haig_fin, ?_, ?_, htop2, by
                        clear hinv1 hinv2_eq hinv2_wf houts_done hands_fn hparse hparse_hdr hrep
                        framecalc using hm2⟩)
                    · change olitPtr = _
                      rw [hol_fin, hg_ands, hMIA]; dsimp only [g]; congr 2; omega
                    · change top2.toNat = _
                      rw [htop2_nat, hg_ands, hg_outs, hMIA]; dsimp only [g]; omega))

end LeanQbe.T.Examples.Arisca.Proofs.Parse
