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
import LeanQbe.T.Examples.Arisca.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.Arith

/-!
# WP Soundness Proof for `ar_parse_aig` (`Arisca.Proofs.Parse.ar_parse_aig`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Arisca.Proofs.Parse

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.FC.Ext
open scoped LeanQbe.T.C0Grind LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Parse
open LeanQbe.T.Examples.Arisca.Src.Parse

private theorem wp_bind_mem {Γ : LeanQbe.T.Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {e : Expr Val Cont rs} {m : Mem 64} (P : Mem 64 → Prop)
    (hP : P m) (hk : ∀ m', P m' → wp Γ Q X e m') : wp Γ Q X e m := hk m hP

private structure AigLoopSt where
  p : BitVec 64
  ok : Bool
  j : BitVec 32

private theorem nat_sub_succ_eq {a j : Nat} (h : j < a) : a - j = (a - (j + 1)) + 1 := by omega
private theorem nat_aig_lhs_next (a b : Nat) :
    2 * (a + 1 + b) + 2 = 2 * (a + 1 + (b + 1)) := by omega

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

local macro "aig_hdr_num" del:num hPnum:ident hPch:ident aigBytes:ident nId:ident hm_b:ident
    hfail:ident frameB:ident okX:ident pX:ident valX:ident okXc:ident pXc:ident hstep:ident :
    grind =>
  `(grind| (
    fsteps
    ftactic =>
      refine wp_call_of_spec _ _ ($hPnum _ _ _ _
        ⟨$aigBytes, $frameB, by dsimp only [vals, Arg.val]; omega, by omega, $hm_b, ?_⟩)
      intro $okX $pX $valX h_num
    fsteps
    all_goals ftactic => try exact $hfail
    ftactic =>
      have hok_num : ($okX : Bool) = true := by c0_grind
      dsimp (config := { failIfUnchanged := false }) only [vals, Arg.val] at h_num
      obtain ⟨_, _, _, h_fn⟩ := h_num hok_num; clear hok_num h_num
      refine wp_call_of_spec _ _ ($hPch _ _ _ _
        ⟨$aigBytes, $frameB,
          by dsimp (config := { failIfUnchanged := false }) only [vals, Arg.val]; omega,
          by omega, $hm_b, ?_⟩)
      intro $okXc $pXc ⟨hc_a, hc_b⟩
    fsteps
    all_goals ftactic => try exact $hfail
    ftactic =>
      have hok_ch : ($okXc : Bool) = true := by c0_grind
      dsimp (config := { failIfUnchanged := false }) only [vals, Arg.val] at hc_a hc_b
      rcases pch_ok_extract (bs := $aigBytes) (n := $nId) (p := $pX) (p' := $pXc)
          (c := BitVec.ofNat 8 $del)
          (by rw [hok_ch] at hc_a hc_b; exact ⟨hc_a, hc_b⟩) with
        ⟨hp_lt, hc_eq, -, hp_nat, hp_le⟩
      have _ : BitVec.toNat $pXc ≤ List.length $aigBytes := by omega
      have $hstep : ∀ {β} (fail : β) k, pnum $del fail ((toNatBytes $aigBytes).drop _) k =
          k (BitVec.toNat $valX) ((toNatBytes $aigBytes).drop (BitVec.toNat $pXc)) :=
        fun fail k => by simpa [hp_nat] using h_fn $del fail k hp_lt hc_eq
      clear hc_a hc_b h_fn))

set_option maxHeartbeats 800000 in
/-- WP soundness proof for `ar_parse_aig` against `arParseAigSpec`. -/
public theorem ar_parse_aig_wp (Γ : LeanQbe.T.Env)
    (hPnum : Γ.Has "ar_pnum" arPnumSpec)
    (hPch : Γ.Has "ar_pch" arPchSpec)
    (hPvar : Γ.Has "ar_pvarint" arPvarintSpec)
    (hAlloc : Γ.Has "ar_aalloc" arAallocSpec) :
    ∀ xs m Q X, arParseAigSpec xs m Q X → Func.wp Γ ar_parse_aig_body xs m Q X := by
  rintro ⟨cx, b, n, ⟨⟩⟩ m Q X ⟨s, aigBytes, R, hwpos, htop0, hw776, hfit, hn, hm, hQ⟩
  have hlen_s : ArCtxLengthsOk s := by ar_ctx_lengths
  have haig_len64 : aigBytes.length ≤ 2 ^ 64 := by have := n.isLt; omega
  have hm_fail : ∀ (s' : ArCtxState), s'.w = s.w → s'.wlen = s.wlen → s'.art = s.art →
      s'.nw = s.nw → s'.pos = s.pos → s'.rs_n = s.rs_n → s'.rs_ptop = s.rs_ptop →
      s'.rs_cap = s.rs_cap → s'.rs_pcap = s.rs_pcap → ∀ m',
      (arCtxMem cx s' ⋆ region (s.w + 776#64) (s.wlen.toNat - 776) ⋆
        bytes b aigBytes ⋆ R) m' → Q (false, ⟨⟩) m' :=
    fun s' hw hwlen hart hnw hpos hrn hrpt hrc hrpc m' hm' =>
      hQ false m' (Or.inl ⟨rfl, s', hw, hwlen, hart, hnw, hpos, hrn, hrpt, hrc, hrpc, hm'⟩)
  have hfail0 : Q (false, ⟨⟩) m := hm_fail s rfl rfl rfl rfl rfl rfl rfl rfl rfl m hm
  sym =>
    fsteps
    all_goals ftactic => try exact hfail0
    ftactic =>
      have hn4 : 4 ≤ n.toNat := by bv_omega
      have haig4 : 4 ≤ aigBytes.length := hn ▸ hn4
    fsteps
    all_goals ftactic => try exact hfail0
    ftactic =>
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
      let frameBytes : Mem 64 → Prop :=
        arCtxMem cx s ⋆ (region (s.w + 776#64) (s.wlen.toNat - 776) ⋆ R)
      have hm_bytes : (bytes b aigBytes ⋆ frameBytes) m := by dsimp only [frameBytes]; framecalc
    aig_hdr_num 32 hPnum hPch aigBytes n hm_bytes hfail0 frameBytes okM pM M okMc pMc hM_step
    aig_hdr_num 32 hPnum hPch aigBytes n hm_bytes hfail0 frameBytes okI pI I okIc pIc hI_step
    aig_hdr_num 32 hPnum hPch aigBytes n hm_bytes hfail0 frameBytes okL pL L okLc pLc hL_step
    aig_hdr_num 32 hPnum hPch aigBytes n hm_bytes hfail0 frameBytes okO pO O okOc pOc hO_step
    aig_hdr_num 10 hPnum hPch aigBytes n hm_bytes hfail0 frameBytes okA pA A okAc pAc hA_step
    fsteps
    all_goals ftactic => try exact hfail0
    ftactic =>
      have hL0 : L = 0#32 := by bv_omega
      have hM_le : M.toNat ≤ 0x3FFFFFF0 := by bv_omega
      have hMIA : M.toNat = I.toNat + A.toNat := by bv_omega
      have hparse_hdr := parseAig_header aigBytes M.toNat I.toNat O.toNat A.toNat pAc.toNat
        haig4 hb0 hb1 hb2 hb3 (fun fail k => by
          rw [hM_step fail, hI_step fail, hL_step fail, hO_step fail, hA_step fail, hL0]; rfl)
        hMIA
      clear hm_bytes frameBytes hfail0 hn4 hb0 hb1 hb2 hb3
        hM_step hI_step hL_step hO_step hA_step hL0
      let s0 : ArCtxState := { s with M := M, I := I, A := A, O := O }
      have hs0_len : ArCtxLengthsOk s0 := by dsimp only [s0]; ar_ctx_lengths
      refine wp_call_of_spec _ _ (ar_aalloc_seq_step Γ hAlloc (s := s0) (baseTop := 776)
        (R := bytes b aigBytes ⋆ R)
        hwpos hfit (by rw [htop0]; decide) (by rw [htop0]; exact hw776)
        (by dsimp only [vals, Arg.val]
            have : s0.top.toNat = 776 := by simp [s0, htop0]
            clear hm; framecalc) ?_)
      intro aigPtr top1 m_a1 hbase1 htop1 hstep1 hm_a1
    fsteps
    ftactic =>
      let s1 : ArCtxState := { s0 with top := top1, aig := aigPtr }
      have hs1_len : ArCtxLengthsOk s1 := by dsimp only [s1, s0]; ar_ctx_lengths
      refine wp_call_of_spec _ _ (ar_aalloc_seq_step Γ hAlloc (s := s1) (baseTop := 776)
        (R := bytes b aigBytes ⋆ R)
        hwpos hfit hbase1 htop1 (by dsimp only [vals, Arg.val]; clear hm hm_a1; framecalc) ?_)
      intro olitPtr top2 m_a2 hbase2 htop2 hstep2 hm_a2
      let s2 : ArCtxState :=
        { s with M := M, I := I, A := A, O := O, top := top2, aig := aigPtr, olit := olitPtr }
      have hs2_len : ArCtxLengthsOk s2 := by dsimp only [s2]; ar_ctx_lengths
      dsimp only [s1, s0] at hbase2 htop2
      have hm_fail2 : ∀ m', (arCtxMem cx s2 ⋆ region (s.w + 776#64) (s.wlen.toNat - 776) ⋆
          bytes b aigBytes ⋆ R) m' → Q (false, ⟨⟩) m' :=
        hm_fail s2 rfl rfl rfl rfl rfl rfl rfl rfl rfl
      clear hm hm_a1 hm_fail
    fsteps
    all_goals ftactic => try (apply hm_fail2; have := s.w.isLt; clear hm_a2; framecalc)
    ftactic =>
      have haig_ne : aigPtr ≠ 0#64 := by bv_omega
      have holit_ne : olitPtr ≠ 0#64 := by bv_omega
      rcases hstep1 with ⟨h0, _⟩ | ⟨_, haig_eq, ht1_eq⟩; · exact absurd h0 haig_ne
      rcases hstep2 with ⟨h0, _⟩ | ⟨_, hol_eq, ht2_eq⟩; · exact absurd h0 holit_ne
      have ha8M : align8 (776 + 8 * (M.toNat + 1)) = 776 + 8 * (M.toNat + 1) := by
        unfold align8; omega
      have hn8M : (8 * (M.setWidth 64 + 1)).toNat = 8 * (M.toNat + 1) := by bv_omega
      have hn4O : (4 * O.setWidth 64).toNat = 4 * O.toNat := by bv_omega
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
      apply wp_bind_mem
        (region (s.w + 776#64) (top2.toNat - 776) ⋆
          region (s.w + top2) (s.wlen.toNat - top2.toNat) ⋆
          (arCtxMem cx s2 ⋆ bytes b aigBytes ⋆ R))
      · clear hm_a2; framecalc
      clear hm_a2 htop1_nat hn4O hn8M ha8M holit_ne haig_ne ht2_eq hol_eq ht1_eq haig_eq
        hbase2 htop1 hbase1 hwpos hw776 htop0
      intro m_init hm_init
      obtain ⟨aig, olit, haig_len, hol_len, hm_pop⟩ :=
        aig_pop_alloc (m := m_init) (R := arCtxMem cx s2 ⋆ bytes b aigBytes ⋆ R) htop2_nat hm_init
      clear hm_init
      refine wp_while_record_mem (α := AigLoopSt) (fun st => (st.p, st.ok, st.j, ()))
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
          sym =>
            fsteps
            ftactic =>
              exact hJ ⟨pAc, okAc, 0#32⟩ m_init ⟨olit, [], by simp, hol_len, rfl,
                by dsimp only; omega, by framecalc using hm_pop, fun k hk => by simp at hk,
                fun _ _ => rfl⟩)
        (fun J1 st1 m1 ⟨olitCur, acc1, hj1, hol_cur, hacc1, hp1_le, hm1, hinv1, houts_fn⟩ hJ1 => by
          sym =>
            fsteps
            · ftactic =>
                have hj1_lt : st1.j.toNat < O.toNat := by bv_omega
                have hm1_fail : Q (false, ⟨⟩) m1 := hm_fail2 m1 (aig_fail_collapse hfit
                  (by change top2.toNat = _; rw [htop2_nat, haig_len, hol_cur]) htop2 haig_fin
                  (by change olitPtr = _; rw [hol_fin, haig_len]) hm1)
                let frameO1 : Mem 64 → Prop := arCtxMem cx s2 ⋆ array64 s2.aig aig ⋆
                  array (t := i32) s2.olit olitCur ⋆
                  region (s.w + s2.top) (s.wlen.toNat - s2.top.toNat) ⋆ R
                have hm1_bytes : (bytes b aigBytes ⋆ frameO1) m1 := by
                  clear hm_pop hm_fail2 hparse_hdr hinv1 houts_fn
                  dsimp only [frameO1]; framecalc using hm1
                refine wp_call_of_spec _ _ (hPnum _ _ _ _
                  ⟨aigBytes, frameO1, by dsimp only [vals, Arg.val]; omega,
                    by omega, hm1_bytes, ?_⟩)
                intro okO1 pO1 vO1 hvO1
              fsteps
              all_goals ftactic => try exact hm1_fail
              ftactic =>
                have hokO1 : okO1 = true := by c0_grind
                dsimp (config := { failIfUnchanged := false }) only [vals, Arg.val] at hvO1
                obtain ⟨_, _, _, hvO1_fn⟩ := hvO1 hokO1; clear hokO1 hvO1
                refine wp_call_of_spec _ _ (hPch _ _ _ _
                  ⟨aigBytes, frameO1,
                    by dsimp (config := { failIfUnchanged := false }) only [vals, Arg.val]; omega,
                    by omega, hm1_bytes, ?_⟩)
                intro okOc1 pOc1 ⟨hOc1a, hOc1b⟩
              fsteps
              all_goals ftactic => try exact hm1_fail
              ftactic =>
                have hokOc1 : okOc1 = true := by c0_grind
                dsimp (config := { failIfUnchanged := false }) only [vals, Arg.val] at hOc1a hOc1b
                rcases pch_ok_extract (bs := aigBytes) (n := n) (p := pO1) (p' := pOc1)
                    (c := 10#8) (by rw [hokOc1] at hOc1a hOc1b; exact ⟨hOc1a, hOc1b⟩) with
                  ⟨hpO1_lt, hOc1_eq, -, hpOc1_nat, hpOc1_le⟩
                have _ : pOc1.toNat ≤ aigBytes.length := by omega
                clear hOc1a hOc1b hm1_bytes frameO1
              fsteps
              all_goals ftactic => try exact hm1_fail
              ftactic =>
                have hvO1_le : vO1.toNat ≤ 2 * M.toNat + 1 := by bv_omega
                clear hm1_fail hm_fail2 hm_pop hparse_hdr
                have hj1'_eq : (st1.j + 1#32).toNat = st1.j.toNat + 1 := by bv_omega
                refine hJ1 ⟨pOc1, okOc1, st1.j + 1#32⟩ _
                  (by dsimp only; rw [hj1'_eq]
                      exact Nat.sub_lt_sub_left hj1_lt (Nat.lt_succ_self _))
                  ⟨olitCur.set st1.j.toNat vO1, vO1.toNat :: acc1,
                   by dsimp only; rw [hj1'_eq]; exact hj1_lt, by simp [hol_cur],
                   by simp [hj1'_eq, hacc1], by dsimp only; omega,
                   by clear hinv1 houts_fn hm1; framecalc, fun k hk => ?_, fun fail k => ?_⟩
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
            · ftactic =>
                have hj1_eq : st1.j.toNat = O.toNat := by bv_omega
                clear hm_pop olit hol_len
                have houts_done : ∀ (fail : Option Aig) (k : List Nat → List Nat → Option Aig),
                    poutsGo fail k O.toNat [] ((toNatBytes aigBytes).drop pAc.toNat) =
                      k acc1.reverse ((toNatBytes aigBytes).drop st1.p.toNat) := fun fail k => by
                  rw [houts_fn fail k, hj1_eq, Nat.sub_self]; rfl
                clear houts_fn
                refine wp_while_record_mem (α := AigLoopSt) (fun st => (st.p, st.ok, st.j, ()))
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
                    sym =>
                      fsteps
                      ftactic =>
                        exact hJ2 ⟨st1.p, st1.ok, 0#32⟩ m1 ⟨aig, [], by simp, haig_len, rfl,
                          hp1_le, hm1, fun k hk => by simp at hk, fun k hk => by simp at hk,
                          fun _ _ => rfl⟩)
                  (fun J2 st2 m2 ⟨aigCur, acc2, hj2, haigc, hacc2, hp2_le, hm2,
                      hinv2_eq, hinv2_wf, hands_fn⟩ hJ2 => by
                    sym =>
                      fsteps
                      · ftactic =>
                          have hj2_lt : st2.j.toNat < A.toNat := by bv_omega
                          clear hm1 hinv1 houts_done hparse_hdr
                          have hm2_fail : Q (false, ⟨⟩) m2 := hm_fail2 m2 (aig_fail_collapse hfit
                            (by change top2.toNat = _; rw [htop2_nat, haigc, hol_cur])
                            htop2 haig_fin
                            (by change olitPtr = _; rw [hol_fin, haigc]) hm2)
                          clear hm_fail2
                          let frameA2 : Mem 64 → Prop := arCtxMem cx s2 ⋆ array64 s2.aig aigCur ⋆
                            array (t := i32) s2.olit olitCur ⋆
                            region (s.w + s2.top) (s.wlen.toNat - s2.top.toNat) ⋆ R
                          have hm2_bytes : (bytes b aigBytes ⋆ frameA2) m2 := by
                            clear hinv2_eq hinv2_wf hands_fn
                            dsimp only [frameA2]; framecalc using hm2
                          refine wp_call_of_spec _ _ (hPvar _ _ _ _
                            ⟨aigBytes, frameA2, by dsimp only [vals, Arg.val]; omega, by omega,
                              hm2_bytes, ?_⟩)
                          intro okD0 pD0 d0 hd0
                        fsteps
                        all_goals ftactic => try exact hm2_fail
                        ftactic =>
                          have hokD0 : okD0 = true := by c0_grind
                          dsimp (config := { failIfUnchanged := false }) only [vals, Arg.val] at hd0
                          obtain ⟨_, hpD0_le, hd0_fn⟩ := hd0 hokD0; clear hokD0 hd0
                          refine wp_call_of_spec _ _ (hPvar _ _ _ _
                            ⟨aigBytes, frameA2,
                              by dsimp (config := { failIfUnchanged := false }) only [vals, Arg.val]
                                 omega,
                              by omega, hm2_bytes, ?_⟩)
                          intro okD1 pD1 d1 hd1
                        fsteps
                        all_goals ftactic => try exact hm2_fail
                        ftactic =>
                          have hokD1 : okD1 = true := by c0_grind
                          dsimp (config := { failIfUnchanged := false }) only [vals, Arg.val] at hd1
                          obtain ⟨_, hpD1_le, hd1_fn⟩ := hd1 hokD1; clear hokD1 hd1
                          let nd := I + 1#32 + st2.j
                          have hnd_nat : nd.toNat = I.toNat + 1 + st2.j.toNat := by
                            dsimp only [nd]; bv_omega
                          have hnd_lt : nd.toNat < aigCur.length := by omega
                          let lhs := 2#32 * nd
                          have hlhs_nat : lhs.toNat = 2 * (I.toNat + 1 + st2.j.toNat) := by
                            dsimp only [lhs, nd]; bv_omega
                          clear hm2_bytes frameA2
                        fsteps
                        all_goals ftactic => try exact hm2_fail
                        ftactic =>
                          have hd0_pos : 0 < d0.toNat := by bv_omega
                          have hd0_le : d0.toNat ≤ lhs.toNat := by dsimp only [lhs, nd]; bv_omega
                          let r0 := lhs - d0
                          have hr0_nat : r0.toNat = lhs.toNat - d0.toNat := by
                            dsimp only [r0]; bv_omega
                          have hd1_le : d1.toNat ≤ r0.toNat := by
                            dsimp only [r0, lhs, nd]; bv_omega
                          clear hm2_fail
                          let r1 := r0 - d1
                          have hr1_nat : r1.toNat = r0.toNat - d1.toNat := by
                            dsimp only [r1]; bv_omega
                          have hj2'_eq : (st2.j + 1#32).toNat = st2.j.toNat + 1 := by bv_omega
                          let packed : BitVec 64 := r1.setWidth 64 ||| (r0.setWidth 64 <<< 32)
                          refine hJ2 ⟨pD1, okD1, st2.j + 1#32⟩ _
                            (by dsimp only; rw [hj2'_eq]
                                exact Nat.sub_lt_sub_left hj2_lt (Nat.lt_succ_self _))
                            ⟨aigCur.set (I.toNat + 1 + st2.j.toNat) packed,
                              (r0.toNat, r1.toNat) :: acc2,
                              by dsimp only; rw [hj2'_eq]; exact hj2_lt, by simp [haigc],
                              by simp [hj2'_eq, hacc2], Nat.le_trans hpD1_le (hn ▸ Nat.le_refl _),
                              (by clear hinv2_eq hinv2_wf hands_fn hm2
                                  have hidx : (BitVec.setWidth 64 (I + 1 + st2.j)).toNat =
                                      I.toNat + 1 + st2.j.toNat := by bv_omega
                                  dsimp only [packed, r0, r1, lhs, nd]; rw [← hidx]; framecalc),
                              fun k hk => ?_, fun k hk => ?_, fun fail k => ?_⟩
                          · dsimp only at hk; rw [hj2'_eq] at hk
                            rw [getD_set_nat 0#64 aigCur (I.toNat + 1 + st2.j.toNat) packed
                                (by omega),
                              getD_reverse_append (0, 0) acc2 (r0.toNat, r1.toNat) k, hacc2]
                            by_cases hlt : k < st2.j.toNat
                            · simp only [hlt,
                                show I.toNat + 1 + k ≠ I.toNat + 1 + st2.j.toNat by omega,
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
                      · fsteps
                        ftactic =>
                          have hj2_eq : st2.j.toNat = A.toNat := by bv_omega
                          clear hm_fail2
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
                          refine hQ true m2 (Or.inr ⟨rfl, g, aigCur, olitCur, s2, hparse, hrep,
                            hM_le, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                            rfl, rfl, rfl, rfl, hg_ands.symm, hg_outs.symm, haig_fin, ?_, ?_,
                            htop2, by
                              clear hinv1 hinv2_eq hinv2_wf houts_done hands_fn hparse hparse_hdr
                                hrep
                              framecalc using hm2⟩)
                          · change olitPtr = _
                            rw [hol_fin, hg_ands, hMIA]; dsimp only [g]; congr 2; omega
                          · change top2.toNat = _
                            rw [htop2_nat, hg_ands, hg_outs, hMIA]; dsimp only [g]; omega))

end LeanQbe.T.Examples.Arisca.Proofs.Parse
