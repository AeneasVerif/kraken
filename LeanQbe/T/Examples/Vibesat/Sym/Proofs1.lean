/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Sym.Program
public import LeanQbe.T.Examples.Vibesat.Sym.TheoryProofs
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# `Vibesat.Sym.Proofs1`: FrameCalc WP Proofs for `VSB1` Leaf & Clause-Check Primitives

Proves `Func.wp` (`set_option framecalc.check true`, `<= std3`, `0` sorry) for:
`vsb1_copy_u32`, `vsb1_zero_u32`, `vsb1_reset_perm`, `vsb1_scan_clauses`, `vsb1_check_ord`,
`vsb1_load_gen_perm`, `vsb1_check_bijective`, `vsb1_check_untouched`, and `vsb1_check_subsumed`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Vibesat.Sym

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Vibesat.Xor

/-! ## 1. Pure Indexing & List Update Helpers -/

public theorem idx32_nat (i : Nat) (h : i < 2 ^ 60) :
    i * (4 % 2 ^ 64) % 2 ^ 64 / 4 = i := Common.idx32_nat i h
public theorem idx32_bv (i : BitVec 64) (h : i.toNat < 2 ^ 60) :
    (i * 4#64).toNat / 4 = i.toNat := Common.idx32_bv i h
public theorem idx32_add_bv (a b : BitVec 64) (h : a.toNat + b.toNat < 2 ^ 60) :
    ((a + b) * 4#64).toNat / 4 = a.toNat + b.toNat := Common.idx32_add_bv a b h
public theorem idx32_add3_bv (a b c : BitVec 64) (h : a.toNat + b.toNat + c.toNat < 2 ^ 60) :
    ((a + b + c) * 4#64).toNat / 4 = a.toNat + b.toNat + c.toNat := Common.idx32_add3_bv a b c h
public theorem getElem_eq_idx {α : Type} (xs : List α) {a b : Nat}
    (ha : a < xs.length) (hb : b < xs.length) (h : a = b) : xs[a] = xs[b] :=
  Common.getElem_eq_idx xs ha hb h
public theorem bv_setWidth64_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 x).toNat = x.toNat := Common.bv_setWidth64_toNat x
public theorem bv32_toNat_mod64 (x : BitVec 32) :
    x.toNat % 2 ^ 64 = x.toNat := Common.bv32_toNat_mod64 x
public theorem take_set_self_snoc {α : Type} (xs : List α) (w : Nat) (v : α) (hw : w < xs.length) :
    (xs.set w v).take (w + 1) = xs.take w ++ [v] := Common.take_set_self_snoc xs w v hw
public theorem drop_set_of_lt {α : Type} (xs : List α) (w i : Nat) (v : α) (hw : w < i) :
    (xs.set w v).drop i = xs.drop i := Common.drop_set_of_lt xs w i v hw
public theorem getD_set_self {α : Type} (xs : List α) (i : Nat) (v d : α) (hi : i < xs.length) :
    (xs.set i v).getD i d = v := Common.getD_set_self xs i v d hi
public theorem getD_set_ne {α : Type} (xs : List α) {i j : Nat} (v d : α) (hne : i ≠ j) :
    (xs.set i v).getD j d = xs.getD j d := Common.getD_set_ne xs v d hne
public theorem getElem_eq_getD_u32 (xs : List (BitVec 32)) (i : Nat) (hi : i < xs.length) :
    xs[i] = xs.getD i 0#32 := Common.getElem_eq_getD_u32 xs i hi
public theorem getElem_idx_eq_getD (xs : List (BitVec 32)) {a b : Nat}
    (ha : a < xs.length) (hb : b < xs.length) (h : a = b) :
    xs[a] = xs.getD b 0#32 := Common.getElem_idx_eq_getD xs ha hb h
public theorem slice32_snoc (xs : List (BitVec 32)) (off i : Nat) (hi : off + i < xs.length) :
    slice32 xs off (i + 1) = slice32 xs off i ++ [xs[off + i]] := Common.slice32_snoc xs off i hi
public theorem slice32_getElem (xs : List (BitVec 32)) (off len j : Nat)
    (hj : j < (slice32 xs off len).length) :
    (slice32 xs off len)[j]'hj = xs[off + j]'(by simp [slice32] at hj; omega) :=
  Common.slice32_getElem xs off len j hj
public theorem bv32_ushr1_toNat (x : BitVec 32) :
    (x >>> (1 : BitVec 32)).toNat = x.toNat / 2 := Common.bv32_ushr1_toNat x
public theorem bv32_ushr1_ofNat_toNat (x : BitVec 32) :
    (x >>> (OfNat.ofNat 1 : BitVec 32)).toNat = x.toNat / 2 := Common.bv32_ushr1_ofNat_toNat x
public theorem bv32_xor1_eq_nat (p : BitVec 32) :
    (p ^^^ 1#32).toNat = p.toNat ^^^ 1 := Common.bv32_xor1_toNat p

/-! ## 2. `vsb1_copy_u32`, `vsb1_zero_u32`, `vsb1_reset_perm`, `vsb1_scan_clauses` -/

public theorem vsb1_copy_u32_wp (Γ : Env) :
    ∀ xs m Q X, vsb1CopySpec xs m Q X → Func.wp Γ vsb1_copy_u32_body xs m Q X :=
  Common.wasm_cnf_copy_u32_wp Γ

public theorem vsb1_zero_u32_wp (Γ : Env) :
    ∀ xs m Q X, vsb1ZeroSpec xs m Q X → Func.wp Γ vsb1_zero_u32_body xs m Q X :=
  Common.wasm_cnf_zero_u32_wp Γ

public theorem vsb1_scan_clauses_wp (Γ : Env) :
    ∀ xs m Q X, vsb1ScanClausesSpec xs m Q X → Func.wp Γ vsb1_scan_clauses_body xs m Q X :=
  Common.wasm_cnf_scan_clauses_wp Γ

public theorem vsb1_reset_perm_wp (Γ : Env) :
    ∀ xs m Q X, vsb1ResetPermSpec xs m Q X → Func.wp Γ vsb1_reset_perm_body xs m Q X := by
  rintro ⟨supp, permVar, nv, ⟨⟩⟩ mem Q X ⟨ss, ps, R, hm, hnv8192, hns, hnp, hfs, hfp, hQ⟩
  unfold Func.wp vsb1_reset_perm_body
  sym =>
    fsteps_nogrp; ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (v, ()) ml => ∃ ss' ps' : List (BitVec 32),
          ss'.length = ss.length ∧ ps'.length = ps.length ∧ v.toNat ≤ nv.toNat ∧
          (∀ u < v.toNat, ss'.getD u 0#32 = 0#32 ∧ (ps'.getD u 0#32).toNat = 2 * u) ∧
          (array (t := i32) supp ss' ⋆ array (t := i32) permVar ps' ⋆ R) ml)
        (fun (v, ()) _ => nv.toNat - v.toNat) (fun J hJ => ?_) (fun J (v, ()) ml hi _ => ?_)
      · sym => fsteps; tactic =>
          exact ⟨ss, ps, rfl, rfl, Nat.zero_le _, fun _ hu => by simp at hu, hm⟩
      · rcases hi with ⟨ss', ps', hsl, hpl, hle, hid, hml⟩
        sym =>
          fsteps
          · tactic => bv_omega
          · tactic =>
              rename_i hc m1 pkS hpkeqS hlenS hsep1 m2 pkP hpkeqP hlenP hmem
              have hv1 : (v + 1).toNat = v.toNat + 1 := by bv_omega
              simp only [idx32_bv _ (by omega : v.toNat < 2 ^ 60)] at hpkeqS hpkeqP
              refine ⟨pkS, pkP, by omega, by omega, by omega, fun u hu => ?_, by framecalc⟩
              rw [hv1] at hu; rw [hpkeqS, hpkeqP]
              by_cases huv : u = v.toNat
              · subst huv; rw [getD_set_self _ _ _ _ (by omega), getD_set_self _ _ _ _ (by omega)]
                exact ⟨rfl, by bv_omega⟩
              · rw [getD_set_ne _ _ _ (Ne.symm huv), getD_set_ne _ _ _ (Ne.symm huv)]
                exact hid u (by omega)
          · tactic => exact hQ ss' ps' ml hsl hpl ((show v.toNat = nv.toNat by omega) ▸ hid) hml

/-! ## 3. `vsb1_check_ord`, `vsb1_load_gen_perm`, `vsb1_check_bijective` -/

public theorem vsb1_check_ord_wp (Γ : Env) (hZero : Γ.Has "vsb1_zero_u32" vsb1ZeroSpec) :
    ∀ xs m Q X, vsb1CheckOrdSpec xs m Q X → Func.wp Γ vsb1_check_ord_body xs m Q X := by
  rintro ⟨cert, nOrd, nv, ordArr, seen, ⟨⟩⟩ mem Q X
    ⟨certs, oa, sn, R, hm, hcertLen, hoaLen, hsnLen, hfCert, hfOa, hfSn, hQ⟩
  unfold Func.wp vsb1_check_ord_body
  sym =>
    fcall hZero using hm
    rename_i sn0 m0 hsn0Len _
    fsteps_nogrp; ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (i, ()) ml => ∃ oa' sn' : List (BitVec 32),
          oa'.length = oa.length ∧ sn'.length = sn.length ∧ i.toNat ≤ nOrd.toNat ∧
          (∀ q < i.toNat, (oa'.getD q 0#32).toNat < nv.toNat) ∧
          (array (t := i32) cert certs ⋆ array (t := i32) ordArr oa' ⋆
            array (t := i32) seen sn' ⋆ R) ml)
        (fun (i, ()) _ => nOrd.toNat - i.toNat) (fun J hJ => ?_) (fun J (i, ()) ml hi _ => ?_)
      · sym => fsteps; tactic =>
          exact ⟨oa, sn0, rfl, hsn0Len, Nat.zero_le _, fun _ hq => by simp at hq, by framecalc⟩
      · rcases hi with ⟨oa', sn', hoal, hsnl, hle, hordBnd, hml⟩
        have ret0 : wp (rs := [i64]) Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "vsb1_zero_u32"
            (Arg.var seen, Arg.var nv, ()) fun _ => .ret (Arg.imm 0, ())) ml := by
          sym =>
            fcall hZero using hml; rename_i snZ mZ hsnZLen _; fsteps; tactic =>
              exact hQ 0#64 oa' snZ mZ hoal (hsnZLen.trans hsnl) (Or.inl rfl)
                (by framecalc) (fun h => absurd h (by decide))
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hidx4 : ((4#64 + i) * 4#64).toNat / 4 = 4 + i.toNat :=
                idx32_add_bv 4#64 i (by change 4 + i.toNat < 2 ^ 60; omega)
              sym =>
                fsteps
                · ftactic => exact ret0
                · ftactic => exact ret0
                · tactic => have : (i + 1).toNat = i.toNat + 1 := by bv_omega
                            omega
                · tactic =>
                    rename_i m1 pkSn hpkeqSn hlenSn hsep1 m2 pkOa hpkeqOa hlenOa hmem2
                    have hvLt : ¬ nv.toNat ≤
                        certs[(4 + i.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat %
                          2 ^ 64 := ‹_›
                    rw [getElem_eq_idx certs (by omega) (by omega) (by omega :
                      (4 + i.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 = 4 + i.toNat),
                      bv32_toNat_mod64] at hvLt
                    have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
                    simp only [idx32_bv i (by omega)] at hpkeqOa
                    refine ⟨pkOa, pkSn, by omega, by omega, by omega, fun q hq => ?_, by framecalc⟩
                    rw [hi1] at hq; rw [hpkeqOa]
                    by_cases hqi : q = i.toNat
                    · subst hqi
                      rw [getD_set_self _ _ _ _ (by omega),
                        getElem_eq_idx certs (by omega) (by omega) hidx4]; omega
                    · rw [getD_set_ne _ _ _ (Ne.symm hqi)]; exact hordBnd q (by omega)
          · ftactic =>
              have hiEq : i.toNat = nOrd.toNat := by omega
              sym =>
                fcall hZero using hml; rename_i snZ mZ hsnZLen _; fsteps; tactic =>
                  exact hQ 1#64 oa' snZ mZ hoal (hsnZLen.trans hsnl) (Or.inr rfl)
                    (by framecalc) (fun _ => hiEq ▸ hordBnd)

public theorem vsb1_load_gen_perm_wp (Γ : Env) :
    ∀ xs m Q X, vsb1LoadGenPermSpec xs m Q X → Func.wp Γ vsb1_load_gen_perm_body xs m Q X := by
  rintro ⟨cert, spos, nSupp, nv, supp, permVar, ⟨⟩⟩ mem Q X
    ⟨certs, ss, ps, R, hm, hcertLen, hnv8192, hssLen, hpsLen, hfCert, hfSs, hfPs, hid0, hQ⟩
  let fail0 : ∀ ss' ps' m', ss'.length = ss.length → ps'.length = ps.length →
      (array (t := i32) cert certs ⋆ array (t := i32) supp ss' ⋆
        array (t := i32) permVar ps' ⋆ R) m' → Q (0#64, ()) m' :=
    fun ss' ps' m' hsl hpl hm' =>
      hQ 0#64 ss' ps' m' hsl hpl (Or.inl rfl) hm' (fun h => absurd h (by decide))
  unfold Func.wp vsb1_load_gen_perm_body
  sym =>
    fsteps_nogrp; ftactic =>
      refine wp_loop_inv (ts := [i32, i64])
        (fun (_, i, ()) ml => ∃ ss' ps' : List (BitVec 32),
          ss'.length = ss.length ∧ ps'.length = ps.length ∧ i.toNat ≤ nSupp.toNat ∧
          (∀ v < nv.toNat, (ps'.getD v 0#32).toNat < 2 * nv.toNat) ∧
          (∀ v < nv.toNat, ss'.getD v 0#32 = 0#32 → (ps'.getD v 0#32).toNat = 2 * v) ∧
          (array (t := i32) cert certs ⋆ array (t := i32) supp ss' ⋆
            array (t := i32) permVar ps' ⋆ R) ml)
        (fun (_, i, ()) _ => nSupp.toNat - i.toNat)
        (fun J hJ => ?_) (fun J (prevV, i, ()) ml hi _ => ?_)
      · sym => fsteps; tactic =>
          exact ⟨ss, ps, rfl, rfl, Nat.zero_le _,
            fun v hv => by rw [(hid0 v hv).2]; omega, fun v hv _ => (hid0 v hv).2, hm⟩
      · rcases hi with ⟨ss', ps', hsl, hpl, hle, hpsBnd, hidInv, hml⟩
        by_cases hiLt : i.toNat < nSupp.toNat
        · have hmul : (i * 2#64).toNat = 2 * i.toNat := by bv_omega
          have hidxV : ((spos + i * 2#64) * 4#64).toNat / 4 = spos.toNat + 2 * i.toNat := by
            rw [idx32_add_bv spos (i * 2#64) (by omega), hmul]
          have hidxImg : ((spos + i * 2#64 + 1#64) * 4#64).toNat / 4 =
              spos.toNat + 2 * i.toNat + 1 := by
            rw [idx32_add3_bv spos (i * 2#64) 1#64
              (by change spos.toNat + (i * 2#64).toNat + 1 < 2 ^ 60; omega), hmul]; rfl
          have hloadV : ((spos + i * 2#64) * 4#64).toNat / 4 < certs.length := by omega
          have hloadImg : ((spos + i * 2#64 + 1#64) * 4#64).toNat / 4 < certs.length := by omega
          have hVN : (spos.toNat + i.toNat * (2 % 2 ^ 64)) % 2 ^ 64 *
              (4 % 2 ^ 64) % 2 ^ 64 / 4 = ((spos + i * 2#64) * 4#64).toNat / 4 := by
            rw [hidxV]; omega
          have hIN : (spos.toNat + i.toNat * (2 % 2 ^ 64) + 1) % 2 ^ 64 *
              (4 % 2 ^ 64) % 2 ^ 64 / 4 = ((spos + i * 2#64 + 1#64) * 4#64).toNat / 4 := by
            rw [hidxImg]; omega
          have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
          have h2nv : (nv * 2#64).toNat = 2 * nv.toNat := by bv_omega
          have hstore_inv : ∀ (pkS pkP : List (BitVec 32)) (m2 : Mem 64),
              ¬ nv.toNat ≤ certs[(spos.toNat + i.toNat * (2 % 2 ^ 64)) % 2 ^ 64 *
                (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat % 2 ^ 64 →
              ¬ (nv * 2#64).toNat ≤ certs[(spos.toNat + i.toNat * (2 % 2 ^ 64) + 1) % 2 ^ 64 *
                (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat % 2 ^ 64 →
              pkS = ss'.set certs[((spos + i * 2#64) * 4#64).toNat / 4].toNat 1#32 →
              pkS.length = ss'.length →
              pkP = ps'.set certs[((spos + i * 2#64) * 4#64).toNat / 4].toNat
                certs[((spos + i * 2#64 + 1#64) * 4#64).toNat / 4] →
              pkP.length = ps'.length →
              (array (t := i32) cert certs ⋆ array (t := i32) supp pkS ⋆
                array (t := i32) permVar pkP ⋆ R) m2 →
              ∃ ss'' ps'' : List (BitVec 32),
                ss''.length = ss.length ∧ ps''.length = ps.length ∧ (i + 1).toNat ≤ nSupp.toNat ∧
                (∀ v < nv.toNat, (ps''.getD v 0#32).toNat < 2 * nv.toNat) ∧
                (∀ v < nv.toNat, ss''.getD v 0#32 = 0#32 → (ps''.getD v 0#32).toNat = 2 * v) ∧
                (array (t := i32) cert certs ⋆ array (t := i32) supp ss'' ⋆
                  array (t := i32) permVar ps'' ⋆ R) m2 := by
            intro pkS pkP m2 hv0 hi0 hpkeqS hlenS hpkeqP hlenP hm2
            rw [getElem_eq_idx certs (by omega) hloadV hVN, bv32_toNat_mod64] at hv0
            rw [getElem_eq_idx certs (by omega) hloadImg hIN, bv32_toNat_mod64] at hi0
            let vCur := certs[((spos + i * 2#64) * 4#64).toNat / 4].toNat
            refine ⟨pkS, pkP, by omega, by omega, by omega, fun v hv => ?_,
              fun v hv hz => ?_, hm2⟩
            · rw [hpkeqP]
              by_cases hvv : v = vCur
              · subst hvv; rw [getD_set_self ps' vCur _ _ (by dsimp only [vCur]; omega)]; omega
              · rw [getD_set_ne _ _ _ (Ne.symm hvv)]; exact hpsBnd v hv
            · rw [hpkeqS] at hz; rw [hpkeqP]
              by_cases hvv : v = vCur
              · subst hvv
                rw [getD_set_self ss' vCur _ _ (by dsimp only [vCur]; omega)] at hz; cases hz
              · rw [getD_set_ne _ _ _ (Ne.symm hvv)] at hz ⊢; exact hidInv v hv hz
          sym =>
            fsteps
            · tactic => exact fail0 ss' ps' ml hsl hpl hml
            · tactic => exact fail0 ss' ps' ml hsl hpl hml
            · tactic => exact fail0 ss' ps' ml hsl hpl hml
            · tactic => exact fail0 ss' ps' ml hsl hpl hml
            · tactic => omega
            · tactic =>
                rename_i m1 pkS hpkeqS hlenS hsep1 m2 pkP hpkeqP hlenP hmem2
                exact hstore_inv pkS pkP m2 ‹_› ‹_› hpkeqS hlenS hpkeqP hlenP (by framecalc)
            · tactic => exact fail0 ss' ps' ml hsl hpl hml
            · tactic => exact fail0 ss' ps' ml hsl hpl hml
            · tactic => omega
            · tactic =>
                rename_i m1 pkS hpkeqS hlenS hsep1 m2 pkP hpkeqP hlenP hmem2
                exact hstore_inv pkS pkP m2 ‹_› ‹_› hpkeqS hlenS hpkeqP hlenP (by framecalc)
        · sym => fsteps; tactic =>
            exact hQ 1#64 ss' ps' ml hsl hpl (Or.inr rfl) hml (fun _ => ⟨hpsBnd, hidInv⟩)

public theorem vsb1_check_bijective_wp (Γ : Env) (hZero : Γ.Has "vsb1_zero_u32" vsb1ZeroSpec) :
    ∀ xs m Q X, vsb1CheckBijectiveSpec xs m Q X → Func.wp Γ vsb1_check_bijective_body xs m Q X := by
  rintro ⟨cert, spos, nSupp, supp, seen, nv, ⟨⟩⟩ mem Q X
    ⟨certs, ss, sn, R, hm, hcertLen, hnv8192, hssLen, hsnLen, hfCert, hfSs, hfSn, hQ⟩
  unfold Func.wp vsb1_check_bijective_body
  sym =>
    fcall hZero using hm; rename_i sn0 m0 hsn0Len _
    fsteps_nogrp; ftactic =>
      refine wp_loop_inv (ts := [i64, i64])
        (fun (ok, i, ()) ml => ∃ sn' : List (BitVec 32),
          sn'.length = sn.length ∧ (ok = 0#64 ∨ ok = 1#64) ∧ i.toNat ≤ nSupp.toNat ∧
          (array (t := i32) cert certs ⋆ array (t := i32) supp ss ⋆
            array (t := i32) seen sn' ⋆ R) ml)
        (fun (_, i, ()) _ => nSupp.toNat - i.toNat)
        (fun J hJ => ?_) (fun J (ok, i, ()) ml hi _ => ?_)
      · sym => fsteps; tactic => exact ⟨sn0, hsn0Len, Or.inr rfl, Nat.zero_le _, by framecalc⟩
      · rcases hi with ⟨sn', hsnl, hok, hle, hml⟩
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hmul : (i * 2#64).toNat = 2 * i.toNat := by bv_omega
              have hloadImg : ((spos + i * 2#64 + 1#64) * 4#64).toNat / 4 < certs.length := by
                rw [idx32_add3_bv spos (i * 2#64) 1#64
                  (by change spos.toNat + (i * 2#64).toNat + 1 < 2 ^ 60; omega), hmul]
                change spos.toNat + 2 * i.toNat + 1 < certs.length; omega
              have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
              sym =>
                fsteps
                · tactic => omega
                · tactic => exact ⟨sn', hsnl, Or.inl rfl, by omega, hml⟩
                · tactic => omega
                · tactic => exact ⟨sn', hsnl, Or.inl rfl, by omega, hml⟩
                · tactic => omega
                · tactic => exact ⟨sn', hsnl, Or.inl rfl, by omega, hml⟩
                · tactic => omega
                · tactic => rename_i m1 pkSn hpkeqSn hlenSn hmem2
                            exact ⟨pkSn, by omega, hok, by omega, by framecalc⟩
          · ftactic =>
              sym =>
                fcall hZero using hml; rename_i snZ mZ hsnZLen _; fsteps; tactic =>
                  exact hQ ok snZ mZ (hsnZLen.trans hsnl) hok (by framecalc)

/-! ## 4. `vsb1_check_untouched` & `vsb1_check_subsumed` -/

public theorem vsb1_check_untouched_wp (Γ : Env) :
    ∀ xs m Q X, vsb1CheckUntouchedSpec xs m Q X → Func.wp Γ vsb1_check_untouched_body xs m Q X := by
  rintro ⟨cnf, cOff, supp, ⟨⟩⟩ mem Q X
    ⟨cs, ss, nv, R, hm, hcLt, hcBnd, hlitsLt, hssLen, hfCs, _, hQ⟩
  let clLen := (cs.getD cOff.toNat 0#32).toNat
  obtain ⟨hcBnd', hjCondIff, hstepC⟩ := Common.clause_lit_step_bounds hcLt hcBnd hfCs hlitsLt
  unfold Func.wp vsb1_check_untouched_body
  sym =>
    fsteps_nogrp; ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (j, ()) ml => ml = mem ∧ j.toNat ≤ clLen ∧
          ∀ l ∈ (slice32 cs (cOff.toNat + 1) j.toNat).map BitVec.toNat,
            ss.getD (l / 2) 0#32 = 0#32)
        (fun (j, ()) _ => clLen - j.toNat) (fun J hJ => ?_) (fun J (j, ()) ml hj _ => ?_)
      · sym => fsteps; tactic => exact ⟨rfl, Nat.zero_le _, fun _ h => by simp [slice32] at h⟩
      · rcases hj with ⟨rfl, hjLe, hjZero⟩
        sym =>
          fsteps
          · ftactic =>
              have hjLt : j.toNat < clLen := (hjCondIff j.toNat).mp hc
              obtain ⟨hjIn, hidxJ, hidxJN, hj1, hlt2⟩ := hstepC j hjLt
              have hshEq : (cs[((cOff + 1#64 + j) * 4#64).toNat / 4] >>> (1 : BitVec 32)).toNat =
                  (cs[cOff.toNat + 1 + j.toNat]'hjIn).toNat / 2 := by
                rw [getElem_eq_idx cs (by omega) hjIn hidxJ]; exact bv32_ushr1_toNat _
              have hloadSs : ((BitVec.setWidth 64
                  (cs[((cOff + 1#64 + j) * 4#64).toNat / 4] >>> (1 : BitVec 32))) *
                    4#64).toNat / 4 < ss.length := by
                rw [idx32_bv _ (by rw [bv_setWidth64_toNat, hshEq]; omega),
                  bv_setWidth64_toNat, hshEq]; omega
              sym =>
                fsteps
                · tactic => exact Or.inl rfl
                · tactic => intro h; exact absurd h (by decide)
                · tactic => dsimp only [clLen]; omega
                · tactic =>
                    have hssZero := hc
                    have hshN :
                        (cs[(cOff.toNat + 1 + j.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4] >>>
                          (1 : BitVec 32)).toNat =
                        (cs[cOff.toNat + 1 + j.toNat]'hjIn).toNat / 2 := by
                      rw [getElem_eq_idx cs (by omega) hjIn hidxJN]; exact bv32_ushr1_toNat _
                    refine ⟨rfl, by omega, fun l hl => ?_⟩
                    rw [hj1, Common.slice32_snoc_mem_iff cs (cOff.toNat + 1) j.toNat hjIn] at hl
                    rcases hl with hl | rfl
                    · exact hjZero l hl
                    · rw [← getElem_idx_eq_getD ss (by rw [hshN]; omega) (by omega) hshN]
                      exact hssZero
          · tactic => exact Or.inr rfl
          · tactic =>
              intro _
              have hjNot : ¬ j.toNat < clLen := mt (hjCondIff j.toNat).mpr hc
              have hjEq : j.toNat = clLen := by dsimp only [clLen] at hjLe hjNot ⊢; omega
              unfold decodeClauseAt; dsimp only [clLen] at hjEq; rwa [← hjEq]

private theorem bv32_evalPerm_eq (ps : List (BitVec 32)) (l : BitVec 32) {nv : Nat}
    (hl : l.toNat < 2 * nv) (hps : ∀ v < nv, (ps.getD v 0#32).toNat < 2 * nv) :
    ((ps.getD (l >>> (1 : BitVec 32)).toNat 0#32) ^^^ (l &&& 1#32)).toNat =
      evalPerm (fun v => (ps.getD v 0#32).toNat) l.toNat ∧
    evalPerm (fun v => (ps.getD v 0#32).toNat) l.toNat < 2 * nv := by
  have hv := bv32_ushr1_toNat l
  refine ⟨?_, evalPerm_lt hl (by omega) (hps (l.toNat / 2) (by omega))⟩
  rw [hv]; unfold evalPerm
  change ((ps.getD (l.toNat / 2) 0#32) ^^^ (l &&& 1#32)).toNat =
    (ps.getD (l.toNat / 2) 0#32).toNat ^^^ (l.toNat % 2)
  rcases (by omega : l.toNat % 2 = 0 ∨ l.toNat % 2 = 1) with h0 | h1
  · have ha : l &&& 1#32 = 0#32 := BitVec.eq_of_toNat_eq
      (by rw [BitVec.toNat_and]; change l.toNat &&& 1 = 0; rw [Nat.and_one_is_mod, h0])
    rw [ha, h0, BitVec.xor_zero, Nat.xor_zero]
  · have ha : l &&& 1#32 = 1#32 := BitVec.eq_of_toNat_eq
      (by rw [BitVec.toNat_and]; change l.toNat &&& 1 = 1; rw [Nat.and_one_is_mod, h1])
    rw [ha, h1, bv32_xor1_eq_nat]

private theorem subsumed_mark_idx_bounds (cs ps : List (BitVec 32)) (cOff idx : BitVec 64)
    (nv lmLen : Nat) (hidx60 : cOff.toNat + 1 + idx.toNat < 2 ^ 60)
    (hin : cOff.toNat + 1 + idx.toNat < cs.length)
    (hlLt : (cs[cOff.toNat + 1 + idx.toNat]'hin).toNat < 2 * nv)
    (hpsLen : nv ≤ ps.length) (hlmLen : 2 * nv ≤ lmLen)
    (hpsBnd : ∀ v < nv, (ps.getD v 0#32).toNat < 2 * nv) :
    ∃ hraw : ((cOff + 1#64 + idx) * 4#64).toNat / 4 < cs.length,
      ((BitVec.setWidth 64
          (cs[((cOff + 1#64 + idx) * 4#64).toNat / 4]'hraw >>> (1 : BitVec 32))) *
        4#64).toNat / 4 < ps.length ∧
      ∃ hps : (cs[((cOff + 1#64 + idx) * 4#64).toNat / 4]'hraw >>> (1 : BitVec 32)).toNat <
          ps.length,
        ((ps[(cs[((cOff + 1#64 + idx) * 4#64).toNat / 4]'hraw >>> (1 : BitVec 32)).toNat]'hps) ^^^
          (cs[((cOff + 1#64 + idx) * 4#64).toNat / 4]'hraw &&& (1 : BitVec 32))).toNat < lmLen ∧
        ((ps.getD ((cs.getD (((cOff + 1#64 + idx) * 4#64).toNat / 4) 0#32) >>>
            (1 : Nat)).toNat 0#32) ^^^
          ((cs.getD (((cOff + 1#64 + idx) * 4#64).toNat / 4) 0#32) &&& 1#32)).toNat =
          evalPerm (fun v => (ps.getD v 0#32).toNat)
            (cs[cOff.toNat + 1 + idx.toNat]'hin).toNat ∧
        evalPerm (fun v => (ps.getD v 0#32).toNat)
          (cs[cOff.toNat + 1 + idx.toNat]'hin).toNat < lmLen := by
  have hrawEq : ((cOff + 1#64 + idx) * 4#64).toNat / 4 = cOff.toNat + 1 + idx.toNat :=
    idx32_add3_bv cOff 1#64 idx
      (by change cOff.toNat + 1 + idx.toNat < 2 ^ 60; exact hidx60)
  have hraw : ((cOff + 1#64 + idx) * 4#64).toNat / 4 < cs.length := by rw [hrawEq]; exact hin
  have hcsEq := getElem_eq_idx cs hraw hin hrawEq
  have hshEq : ((cs[((cOff + 1#64 + idx) * 4#64).toNat / 4]'hraw) >>> (1 : BitVec 32)).toNat =
      (cs[cOff.toNat + 1 + idx.toNat]'hin).toNat / 2 := by rw [hcsEq]; exact bv32_ushr1_toNat _
  have hps : ((cs[((cOff + 1#64 + idx) * 4#64).toNat / 4]'hraw) >>> (1 : BitVec 32)).toNat <
      ps.length := by rw [hshEq]; omega
  have himg := bv32_evalPerm_eq ps (cs[cOff.toNat + 1 + idx.toNat]'hin) hlLt hpsBnd
  have hpGet : ps[((cs[((cOff + 1#64 + idx) * 4#64).toNat / 4]'hraw) >>>
      (1 : BitVec 32)).toNat]'hps =
      ps.getD ((cs[cOff.toNat + 1 + idx.toNat]'hin) >>> (1 : BitVec 32)).toNat 0#32 := by
    rw [getElem_idx_eq_getD ps hps (by omega) hshEq, bv32_ushr1_toNat]
  refine ⟨hraw, ?_, hps, ?_, ?_, Nat.lt_of_lt_of_le himg.2 hlmLen⟩
  · rw [idx32_bv _ (by rw [bv_setWidth64_toNat, hshEq]; omega), bv_setWidth64_toNat, hshEq]; omega
  · have himg1 : ((ps[((cs[((cOff + 1#64 + idx) * 4#64).toNat / 4]'hraw) >>>
          (1 : BitVec 32)).toNat]'hps) ^^^
        ((cs[((cOff + 1#64 + idx) * 4#64).toNat / 4]'hraw) &&& (1 : BitVec 32))).toNat =
        evalPerm (fun v => (ps.getD v 0#32).toNat)
          (cs[cOff.toNat + 1 + idx.toNat]'hin).toNat := by
      rw [hpGet, hcsEq]; exact himg.1
    rw [himg1]; exact Nat.lt_of_lt_of_le himg.2 hlmLen
  · rw [hrawEq, ← getElem_eq_getD_u32 cs _ hin]; exact himg.1

public theorem vsb1_check_subsumed_wp (Γ : Env) :
    ∀ xs m Q X, vsb1CheckSubsumedSpec xs m Q X → Func.wp Γ vsb1_check_subsumed_body xs m Q X := by
  rintro ⟨cnf, cOff, wOff, permVar, litMark, ⟨⟩⟩ mem Q X
    ⟨cs, ps, lm, nv, R, hm, hcLt, hcBnd, hwLt, hwBnd, hcLits, hwLits,
      hpsLen, hlmLen, hfCs, hfPs, hfLm, hpsBnd, hlmZero, hQ⟩
  let clLen := (cs.getD cOff.toNat 0#32).toNat
  let wlLen := (cs.getD wOff.toNat 0#32).toNat
  let permFn : Nat → Nat := fun v => (ps.getD v 0#32).toNat
  obtain ⟨hcBnd', hjCondIff, hstepC⟩ := Common.clause_lit_step_bounds hcLt hcBnd hfCs hcLits
  obtain ⟨hwBnd', hkCondIff, hstepW⟩ := Common.clause_lit_step_bounds hwLt hwBnd hfCs hwLits
  have hcl_in : ∀ j < clLen, cOff.toNat + 1 + j < cs.length := fun j hj =>
    by dsimp only [clLen] at hj; omega
  unfold Func.wp vsb1_check_subsumed_body
  sym =>
    fsteps_nogrp; ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (j, ()) ml1 => ∃ lm1 : List (BitVec 32),
          lm1.length = lm.length ∧ j.toNat ≤ clLen ∧
          (∀ x < 2 * nv, lm1.getD x 0#32 ≠ 0#32 →
            x ∈ ((slice32 cs (cOff.toNat + 1) j.toNat).map BitVec.toNat).map (evalPerm permFn)) ∧
          (array (t := i32) cnf cs ⋆ array (t := i32) permVar ps ⋆
            array (t := i32) litMark lm1 ⋆ R) ml1)
        (fun (j, ()) _ => clLen - j.toNat) (fun J1 hJ1 => ?_) (fun J1 (j, ()) ml1 hj _ => ?_)
      · sym => fsteps; tactic =>
          exact ⟨lm, rfl, Nat.zero_le _, fun x hx hne => absurd (hlmZero x hx) hne, hm⟩
      · rcases hj with ⟨lm1, hlm1Len, hjLe, hmark1, hml1⟩
        sym =>
          fsteps
          · ftactic =>
              have hjLt : j.toNat < clLen := (hjCondIff j.toNat).mp hc
              obtain ⟨hjIn, _, _, hj1, hlt2⟩ := hstepC j hjLt
              obtain ⟨hraw, hloadPs0, hloadPs, hstoreLm, himgGetD, _⟩ :=
                subsumed_mark_idx_bounds cs ps cOff j nv lm1.length (by omega) hjIn hlt2
                  hpsLen (by omega) hpsBnd
              sym =>
                fsteps
                · tactic => dsimp only [clLen]; omega
                · tactic =>
                    rename_i pkLm hpkeqLm hlenLm hmem1
                    simp only [getElem_eq_getD_u32] at hpkeqLm
                    change pkLm = lm1.set _ 1#32 at hpkeqLm; rw [himgGetD] at hpkeqLm
                    refine ⟨pkLm, by omega, by omega, fun x hx hne => ?_, by framecalc⟩
                    rw [hj1, slice32_snoc cs (cOff.toNat + 1) j.toNat hjIn,
                      List.map_append, List.map_append, List.mem_append]
                    rw [hpkeqLm] at hne
                    by_cases hxi : x = evalPerm permFn (cs[cOff.toNat + 1 + j.toNat]'hjIn).toNat
                    · subst hxi; exact Or.inr (List.mem_singleton.mpr rfl)
                    · rw [getD_set_ne _ _ _ (Ne.symm hxi)] at hne; exact Or.inl (hmark1 x hx hne)
          · ftactic =>
              have hjNot : ¬ j.toNat < clLen := mt (hjCondIff j.toNat).mpr hc
              have hjEq : j.toNat = clLen := by dsimp only [clLen] at hjLe hjNot ⊢; omega
              have hmarkFull : ∀ x < 2 * nv, lm1.getD x 0#32 ≠ 0#32 →
                  x ∈ (decodeClauseAt cs cOff.toNat).map (evalPerm permFn) := by
                unfold decodeClauseAt; dsimp only [clLen] at hjEq; rwa [← hjEq]
              refine wp_loop_inv (ts := [i64, i64])
                (fun (ok, k, ()) ml2 => ml2 = ml1 ∧ (ok = 0#64 ∨ ok = 1#64) ∧ k.toNat ≤ wlLen ∧
                  (ok = 1#64 → ∀ q ∈ (slice32 cs (wOff.toNat + 1) k.toNat).map BitVec.toNat,
                    q ∈ (decodeClauseAt cs cOff.toNat).map (evalPerm permFn)))
                (fun (_, k, ()) _ => wlLen - k.toNat)
                (fun J2 hJ2 => ?_) (fun J2 (ok, k, ()) ml2 hk _ => ?_)
              · sym => fsteps; tactic =>
                  exact ⟨rfl, Or.inr rfl, Nat.zero_le _, fun _ _ h => by simp [slice32] at h⟩
              · rcases hk with ⟨rfl, hok01, hkLe, hokInv⟩
                sym =>
                  fsteps
                  · ftactic =>
                      have hkLt : k.toNat < wlLen := (hkCondIff k.toNat).mp hc
                      obtain ⟨hkIn, hidxK, hidxKN, hk1, hqLt⟩ := hstepW k hkLt
                      have hloadLm1 : ((BitVec.setWidth 64
                          cs[((wOff + 1#64 + k) * 4#64).toNat / 4]) * 4#64).toNat / 4 <
                          lm1.length := by
                        have hq60 : (BitVec.setWidth 64
                            cs[((wOff + 1#64 + k) * 4#64).toNat / 4]).toNat < 2 ^ 60 := by
                          rw [bv_setWidth64_toNat, getElem_eq_idx cs (by omega) hkIn hidxK]; omega
                        rw [idx32_bv _ hq60, bv_setWidth64_toNat,
                          getElem_eq_idx cs (by omega) hkIn hidxK]; omega
                      sym =>
                        fsteps
                        · tactic => dsimp only [wlLen]; omega
                        · tactic => exact ⟨rfl, Or.inl rfl, by omega, fun h => absurd h (by decide)⟩
                        · tactic => dsimp only [wlLen]; omega
                        · tactic =>
                            have hlmNz := hc
                            have hcsKN :
                                cs[(wOff.toNat + 1 + k.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 /
                                    4].toNat = (cs[wOff.toNat + 1 + k.toNat]'hkIn).toNat := by
                              rw [getElem_eq_idx cs (by omega) hkIn hidxKN]
                            refine ⟨rfl, hok01, by omega, fun hok1 q hq => ?_⟩
                            rw [hk1,
                              Common.slice32_snoc_mem_iff cs (wOff.toNat + 1) k.toNat hkIn] at hq
                            rcases hq with hq | rfl
                            · exact hokInv hok1 q hq
                            · refine hmarkFull _ hqLt ?_
                              rwa [← getElem_idx_eq_getD lm1 (by rw [hcsKN]; omega)
                                (by omega) hcsKN]
                  · ftactic =>
                      have hkNot : ¬ k.toNat < wlLen := mt (hkCondIff k.toNat).mpr hc
                      have hkEq : k.toNat = wlLen := by dsimp only [wlLen] at hkLe hkNot ⊢; omega
                      have hokFull : ok = 1#64 → ∀ q ∈ decodeClauseAt cs wOff.toNat,
                          q ∈ (decodeClauseAt cs cOff.toNat).map (evalPerm permFn) := by
                        unfold decodeClauseAt; dsimp only [wlLen] at hkEq; rwa [← hkEq]
                      refine wp_loop_inv (ts := [i64])
                        (fun (m, ()) ml3 => ∃ lm2 : List (BitVec 32),
                          lm2.length = lm.length ∧ m.toNat ≤ clLen ∧
                          (∀ x < 2 * nv, lm2.getD x 0#32 ≠ 0#32 →
                            ∃ (r : Nat) (hr : r < clLen), m.toNat ≤ r ∧
                              x = evalPerm permFn (cs[cOff.toNat + 1 + r]'(hcl_in r hr)).toNat) ∧
                          (array (t := i32) cnf cs ⋆ array (t := i32) permVar ps ⋆
                            array (t := i32) litMark lm2 ⋆ R) ml3)
                        (fun (m, ()) _ => clLen - m.toNat)
                        (fun J3 hJ3 => ?_) (fun J3 (m, ()) ml3 hmLoop _ => ?_)
                      · sym => fsteps; tactic =>
                          refine ⟨lm1, hlm1Len, Nat.zero_le _, fun x hx hne => ?_, hml1⟩
                          have hmem := hmarkFull x hx hne
                          unfold decodeClauseAt slice32 at hmem
                          rcases List.mem_map.mp hmem with ⟨l, hl, rfl⟩
                          rcases List.mem_map.mp hl with ⟨bv, hbv, rfl⟩
                          obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp hbv
                          have hrLt : r < clLen := by
                            simp only [List.length_take, List.length_drop] at hr; omega
                          refine ⟨r, hrLt, Nat.zero_le _, ?_⟩
                          rw [← hget]; simp only [List.getElem_take, List.getElem_drop]
                      · rcases hmLoop with ⟨lm2, hlm2Len, hmLe, hrem, hml3⟩
                        sym =>
                          fsteps
                          · ftactic =>
                              have hmLt : m.toNat < clLen := (hjCondIff m.toNat).mp hc
                              obtain ⟨hmIn, _, _, hm1, hlt2⟩ := hstepC m hmLt
                              obtain ⟨hraw, hloadPs0, hloadPs, hstoreLm2, himgGetD, himgLm2⟩ :=
                                subsumed_mark_idx_bounds cs ps cOff m nv lm2.length (by omega) hmIn
                                  hlt2 hpsLen (by omega) hpsBnd
                              sym =>
                                fsteps
                                · tactic => dsimp only [clLen]; omega
                                · tactic =>
                                    rename_i pkLm2 hpkeqLm2 hlenLm2 hmem3
                                    simp only [getElem_eq_getD_u32] at hpkeqLm2
                                    change pkLm2 = lm2.set _ 0#32 at hpkeqLm2
                                    rw [himgGetD] at hpkeqLm2
                                    refine ⟨pkLm2, by omega, by omega, fun x hx hne => ?_,
                                      by framecalc⟩
                                    rw [hm1]; rw [hpkeqLm2] at hne
                                    by_cases hxi :
                                        x = evalPerm permFn
                                          (cs[cOff.toNat + 1 + m.toNat]'hmIn).toNat
                                    · subst hxi; rw [getD_set_self lm2 _ _ _ himgLm2] at hne
                                      exact absurd rfl hne
                                    · rw [getD_set_ne _ _ _ (Ne.symm hxi)] at hne
                                      obtain ⟨r, hrLt, hmr, hxEq⟩ := hrem x hx hne
                                      have hne_rm : r ≠ m.toNat :=
                                        fun h => hxi (by subst h; exact hxEq)
                                      exact ⟨r, hrLt, by omega, hxEq⟩
                          · tactic =>
                              have hmNot : ¬ m.toNat < clLen := mt (hjCondIff m.toNat).mpr hc
                              refine hQ ok lm2 ml3 hlm2Len hok01 (fun x hx => ?_) hml3 hokFull
                              refine Classical.byContradiction fun hne => ?_
                              obtain ⟨r, hrLt, hmr, _⟩ := hrem x hx hne
                              dsimp only [clLen] at hmLe hmNot hrLt; omega

end LeanQbe.T.Examples.Vibesat.Sym
