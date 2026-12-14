/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.CaField
public import LeanQbe.T.Examples.Flint.Spec.CaFull
public import LeanQbe.T.Examples.Flint.Proofs.CaMath
public import LeanQbe.T.Examples.Flint.Proofs.CaHeap
public import LeanQbe.T.Examples.Flint.Proofs.CaFieldCore
import LeanQbe.T.Examples.Flint.Proofs.CaFieldOps
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Flint.Proofs.CaFieldVietaMath
import LeanQbe.T.Examples.Flint.Proofs.CaFieldVietaBody
import LeanQbe.T.Examples.Flint.Proofs.CaFieldVietaLoops

/-!
# FrameCalc WP Soundness Proof for `ca_field_build_ideal_vieta` (`Flint/Proofs/CaFieldVieta.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for `Flint/Src/CaField.lean` (`flintCaField_fns` Fn 20):
* `ca_field_build_ideal_vieta`: builds monic lex Vieta Gröbner basis for scaled roots
  `y_k = D · r_k` of a monic squarefree `fmpq_poly_t` `P` of degree `n` and registers the
  resulting `CA_FIELD_MPOLY` Vieta field in `ctx->fields`.
-/

set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.CaField
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.CaDeps

private theorem vieta_commit_finish {L : CaCtxLayout}
    {ctx fidxOut cpPtr extsPtr nBv eidxs gens qCoeffs hArr tmpPtr unitExp zeroExp wOld cPtr dH :
      BitVec 64}
    {st stL stK : PoolState} {ar arK : ArenaState} {cs : CaCtxState}
    {P : FmpqPoly} {qsL : FmpzPoly} {den : Nat} {rs : List CComplex}
    {eXs qhsL cpHs cpTail : List (BitVec 64)} {hsK gsK : List FmpzMpoly} {usK : List (BitVec 32)}
    {R Rcp : Mem 64 → Prop} {mK : Mem 64}
    (hCtxWf : cs.Wf L) (hRoom : cs.fields.length < L.fieldCap)
    (hn1 : 1 ≤ nBv.toNat) (hnLt : nBv.toNat < 2 ^ 24) (hDenPos : 0 < den)
    (heLen : eXs.length = nBv.toNat) (hrsLen : rs.length = nBv.toNat)
    (hPlen : P.length = nBv.toNat + 1) (hPmon : qPolyIsMonic P)
    (hqsLen : qsL.length = nBv.toNat + 1) (hqhsLen : qhsL.length = nBv.toNat + 1)
    (hhsLen : hsK.length = nBv.toNat + 1) (hgsLen : gsK.length = nBv.toNat)
    (husLen : usK.length = nBv.toNat)
    (hstK : stK.Wf) (hStAll : st.Extends stK) (harK : arK.Wf)
    (hArExtAll : ar.Extends arK) (hDenDen : BigInt.Denotes st dH (den : Int))
    (hRcpDef : Rcp =
      vieta_rcp cpPtr cPtr dH extsPtr nBv.toNat (cpHs.length + cpTail.length)
        (cpHs ++ cpTail) eXs R)
    (hqInv0 : ∀ k, k ≤ nBv.toNat → BigInt.Denotes stL (qhsL.getD k 0#64) (qsL.getD k 0) ∧
      CComplex.ofRat (qsL.getD k 0 : Rat) =
        CComplex.ofRat ((((den : Int) ^ (nBv.toNat - k) : Int) : Rat) * P.getD k 0))
    (hRoots : ∀ (i : Nat), i < nBv.toNat →
      ∃ e : CaExtEntry, cs.exts[(eXs.getD i 0#64).toNat]? = some e ∧
        e.kind.denote = rs.getD i (0, 0) ∧ evalQPolyC P (rs.getD i (0, 0)) = (0, 0))
    (hDist : ∀ i j, i < j → j < nBv.toNat → rs.getD i (0, 0) ≠ rs.getD j (0, 0))
    (hgsInv : ∀ idx, idx < nBv.toNat →
      let g := gsK.getD idx ⟨nBv.toNat, []⟩
      g.nvars = nBv.toNat ∧ mpolyIsCanonical g ∧ mpolyExpsU32 g.terms ∧
      ∀ v, evalMpolyC g v =
        cSum (fun j => CComplex.ofRat (qsL.getD (nBv.toNat - (idx + 1) + j) 0 : Rat) *
          completeHomogEval v nBv.toNat (nBv.toNat - idx) j) (idx + 2))
    (hRepackCp : ∀ (st' : PoolState) (FR' : Mem 64 → Prop) (m' : Mem 64),
      st.Extends st' → (Rcp ⋆ FR') m' → (FmpqPolyAt st' cpPtr P ⋆ array64 extsPtr eXs ⋆ R ⋆ FR') m')
    (hmK : (CaCtxFullAt L ctx stK arK cs ⋆ array64 eidxs eXs ⋆ region gens 0 ⋆
      FmpzMpolyArrayAt stK gens gsK ⋆ array64 qCoeffs qhsL ⋆ FmpzMpolyArrayAt stK hArr hsK ⋆
      FmpzMpolySlot tmpPtr ⋆ array (t := i32) unitExp usK ⋆
      array (t := i32) zeroExp (List.replicate nBv.toNat 0#32) ⋆ cell64 fidxOut wOld ⋆ Rcp) mK) :
    let fp := L.fieldsPtr + BitVec.ofNat 64 cs.fields.length * 96
    let cs' : CaCtxState :=
      { cs with fields := cs.fields ++ [.mpoly (eXs.map BitVec.toNat) gsK true (den : Int) qsL] }
    let m1 := storeMem mK i64 fp 2#64
    let m2 := storeMem m1 i64 (fp + 8#64) nBv
    let m3 := storeMem m2 i64 (fp + 16#64) eidxs
    let m4 := storeMem m3 i64 (fp + 24#64) 0#64
    let m5 := storeMem m4 i64 (fp + 32#64) 3#64
    let m6 := storeMem m5 i64 (fp + 40#64) 0#64
    let m7 := storeMem m6 i64 (fp + 48#64) 0#64
    let m8 := storeMem m7 i64 (fp + 56#64) gens
    let m9 := storeMem m8 i64 (fp + 64#64) nBv
    let m10 := storeMem m9 i64 (fp + 72#64) nBv
    let m11 := storeMem m10 i64 (fp + 80#64) 1#64
    let m12 := storeMem m11 i64 (fp + 88#64) dH
    let m13 := storeMem m12 i64 (ctx + 56#64) (BitVec.ofNat 64 cs.fields.length + 1)
    let m14 := storeMem m13 i64 fidxOut (BitVec.ofNat 64 cs.fields.length)
    ∃ arFin : ArenaState,
      loadVal mK i64 (ctx + 56#64) = some (BitVec.ofNat 64 cs.fields.length) ∧
      loadVal mK i64 (ctx + 48#64) = some L.fieldsPtr ∧
      storeOk mK i64 fp ∧ storeOk m1 i64 (fp + 8#64) ∧ storeOk m2 i64 (fp + 16#64) ∧
      storeOk m3 i64 (fp + 24#64) ∧ storeOk m4 i64 (fp + 32#64) ∧ storeOk m5 i64 (fp + 40#64) ∧
      storeOk m6 i64 (fp + 48#64) ∧ storeOk m7 i64 (fp + 56#64) ∧ storeOk m8 i64 (fp + 64#64) ∧
      storeOk m9 i64 (fp + 72#64) ∧ storeOk m10 i64 (fp + 80#64) ∧ storeOk m11 i64 (fp + 88#64) ∧
      storeOk m12 i64 (ctx + 56#64) ∧ storeOk m13 i64 fidxOut ∧
      CaStep st stK ar arFin cs cs' ∧
      (∀ dH' : BitVec 64,
        loadVal m14 i64 (cpPtr + 8#64) = some dH' → BigInt.Denotes stK dH' (den : Int)) ∧
      (CaCtxFullAt L ctx stK arFin cs' ⋆ cell64 fidxOut (BitVec.ofNat 64 cs.fields.length) ⋆
        FmpqPolyAt stK cpPtr P ⋆ array64 extsPtr eXs ⋆ R) m14 := by
  let n : Nat := nBv.toNat
  dsimp only
  have hmKNoG0 : (CaCtxFullAt L ctx stK arK cs ⋆ array64 eidxs eXs ⋆
      FmpzMpolyArrayAt stK gens gsK ⋆ array64 qCoeffs qhsL ⋆
      FmpzMpolyArrayAt stK hArr hsK ⋆ FmpzMpolySlot tmpPtr ⋆
      array (t := i32) unitExp usK ⋆ array (t := i32) zeroExp (List.replicate n 0#32) ⋆
      cell64 fidxOut wOld ⋆ Rcp) mK := by
    have h0 := sep_mono (P := region gens 0) (P' := emp)
      (fun _ ⟨bs, hbs, hAt⟩ => by
        cases bs with
        | nil => have he := eq_nil_At gens; rw [he]; exact hAt.symm
        | cons _ _ => simp at hbs) (by fperm hmK : (region gens 0 ⋆ _) mK)
    fperm h0
  obtain ⟨arFin, harFin, hEFin, hmFin0⟩ := vieta_retire_scratch5 (m := mK)
    (hPtr := hArr) (hs := hsK) (qhs := qhsL) (us := usK) (zs := List.replicate n 0#32)
    harK (by omega) (by omega) (by simp; omega) (by fperm hmKNoG0)
  have hFlLd :=
    vieta_ctx_load_fieldLen (by fperm hmFin0 : (CaCtxFullAt L ctx stK arFin cs ⋆ _) mK)
  have hFpLd :=
    vieta_ctx_load_fields (by fperm hmFin0 : (CaCtxFullAt L ctx stK arFin cs ⋆ _) mK)
  have hCore :=
    caCtxFullAt_split_field_slot hRoom
      (by fperm hmFin0 : (CaCtxFullAt L ctx stK arFin cs ⋆ _) mK)
  have hFAddr : L.fieldsPtr + BitVec.ofNat 64 cs.fields.length * 96 =
      L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length) := by
    rw [show (96 : BitVec 64) = BitVec.ofNat 64 96 from rfl, BitVec.mul_comm, BitVec.ofNat_mul]
  have hfWf : CaFieldEntry.Wf cs.exts (.mpoly (eXs.map BitVec.toNat) gsK true (den : Int) qsL) :=
    vieta_field_entry_wf hn1 hnLt hDenPos heLen hrsLen hPlen hPmon hqsLen
      (fun d hd => by
          have h0 := (hqInv0 (n - d) (Nat.sub_le n d)).2; rw [Nat.sub_sub_self hd] at h0; exact h0)
      hRoots hDist hgsLen hgsInv
  have hF14 := vieta_commit_field14 (m := mK) (FR := Rcp) (by rw [hgsLen, heLen])
    (by rw [heLen]; exact Nat.lt_trans hnLt (Nat.pow_lt_pow_right (by decide : 1 < 2) (by
        decide : 24 < 30)))
    (BigInt.Denotes.mono hStAll hDenDen) hfWf (by fperm hCore)
  dsimp only at hF14
  have hExLenBv : BitVec.ofNat 64 eXs.length = nBv := BitVec.eq_of_toNat_eq (by simp [heLen])
  rw [hExLenBv] at hF14
  have hFl1 : BitVec.ofNat 64 cs.fields.length + 1 = BitVec.ofNat 64 (cs.fields.length + 1) := by
    rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, BitVec.ofNat_add]
  obtain ⟨ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9, ok10, ok11, ok12, hokFL, hokFO, hmDone⟩ :=
    hF14
  have ⟨_, hCsExt, hCQ, hLN⟩ := caCtxState_append_field hCtxWf hRoom hfWf (fun h => by cases h)
  have hCpDone := hRepackCp stK _ _ hStAll (vieta_sep_rot hmDone)
  refine ⟨arFin, hFlLd, hFpLd, ?_⟩
  rw [hFAddr, hFl1]
  refine ⟨ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9, ok10, ok11, ok12, hokFL, hokFO,
    ⟨hstK, hStAll, harFin, ArenaState.Extends.trans hArExtAll hEFin, hCsExt, hCQ, hLN⟩,
    fun dH' hld => by
      have hld0 := vieta_load_rcp_den (by rw [← hRcpDef]; exact vieta_sep_rot hmDone)
      rw [Option.some.inj (hld.symm.trans hld0)]; exact BigInt.Denotes.mono hStAll hDenDen,
    by fperm hCpDone⟩

private theorem vieta_loop4_init_hs (n : Nat) :
    ∀ j, j ≤ n →
      let z : FmpzMpoly := ⟨n, []⟩
      let o : FmpzMpoly := ⟨n, [⟨1, List.replicate n 0⟩]⟩
      (((o :: List.replicate n z).getD j z).nvars = n ∧
        (j ≤ n → ∀ v,
          evalMpolyC ((o :: List.replicate n z).getD j z)
            v = completeHomogEval v n (n - n) j)) := by
  intro j hj
  cases j with
  | zero =>
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
    refine ⟨trivial, fun _ v => ?_⟩
    rw [Nat.sub_self n]
    simp only [evalMpolyC, List.foldl, vieta_evalMonomial_zero, completeHomogEval]
    exact vieta_c_zero_add_one_mul
  | succ j' =>
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
      List.getElem?_replicate, show j' < n by omega, ↓reduceIte, Option.getD_some]
    exact ⟨trivial, fun _ v => by
      rw [Nat.sub_self n]; simp only [evalMpolyC, List.foldl, completeHomogEval]⟩

private theorem vieta_n_bounds {n : Nat} {nBv : BitVec 64}
    (hnEq : nBv.toNat = n) (hn1 : 1 ≤ n) (hnLt : n < 2 ^ 24) :
    let al4n := (4 * n + 7) / 8 * 8
    n < 2 ^ 25 ∧ 8 * n ≤ 2 ^ 64 ∧ 40 * n ≤ 2 ^ 64 ∧ 8 * (n + 1) ≤ 2 ^ 64 ∧
    al4n ≤ 2 ^ 64 ∧ 4 * n + (al4n - 4 * n) = al4n ∧ 4 * n ≤ 2 ^ 64 ∧ n < 2 ^ 64 ∧
    ((if (nBv * 8).toNat = 0 then 8 else (nBv * 8).toNat) + 7) / 8 * 8 = 8 * n ∧
    ((if (nBv * 40).toNat = 0 then 8 else (nBv * 40).toNat) + 7) / 8 * 8 = 40 * n ∧
    ((if ((nBv + 1) * 8).toNat = 0 then 8 else ((nBv + 1) * 8).toNat) + 7) / 8 * 8 = 8 * (n + 1) ∧
    ((if ((nBv + 1) * 40).toNat = 0 then 8 else ((nBv + 1) * 40).toNat) + 7) / 8 * 8 =
      40 * (n + 1) ∧
    ((if (nBv * 4).toNat = 0 then 8 else (nBv * 4).toNat) + 7) / 8 * 8 = al4n := by
  dsimp only
  have hn25 : nBv.toNat < 2 ^ 25 := by omega
  have h1 : 1 ≤ nBv.toNat := by omega
  have hN1 : (nBv + 1).toNat = n + 1 := by
    rw [show (1 : BitVec 64) = 1#64 from rfl, BitVec.toNat_add, hnEq,
      show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hN1Pos : 1 ≤ (nBv + 1).toNat := by omega
  have hN1Lt25 : (nBv + 1).toNat < 2 ^ 25 := by omega
  have h8 : ∀ (x : BitVec 64) (c : Nat), 1 ≤ x.toNat → x.toNat < 2 ^ 25 → 1 ≤ c → c ≤ 96 →
      ((if (x * BitVec.ofNat 64 c).toNat = 0 then 8 else (x * BitVec.ofNat 64 c).toNat) + 7) / 8 *
        8 = (c * x.toNat + 7) / 8 * 8 := fun x c hx1 hxLt hc1 hc96 => by
    have hlt64 : c * x.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul hc96 (Nat.le_of_lt hxLt)) (by decide)
    have hm : (x * BitVec.ofNat 64 c).toNat = c * x.toNat := by
      rw [vieta_mul_bv x c hc96 hxLt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
    have hpos : c * x.toNat ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    rw [hm]; simp only [hpos, ↓reduceIte]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    (h8 nBv 8 h1 hn25 (by decide) (by decide)).trans (by omega),
    (h8 nBv 40 h1 hn25 (by decide) (by decide)).trans (by omega),
    (h8 (nBv + 1) 8 hN1Pos hN1Lt25 (by decide) (by decide)).trans (by omega),
    (h8 (nBv + 1) 40 hN1Pos hN1Lt25 (by decide) (by decide)).trans (by omega),
    (h8 nBv 4 h1 hn25 (by decide) (by decide)).trans (by rw [hnEq])⟩

public theorem ca_field_build_ideal_vieta_wp (Γ : Env)
    (hBiCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hBiMul : Γ.Has "bi_mul" biMulOomSpec)
    (hMOne : Γ.Has "fmpz_mpoly_one" fmpzMpolyOneSpec)
    (hMMulT : Γ.Has "fmpz_mpoly_mul_term" fmpzMpolyMulTermSpec)
    (hMAdd : Γ.Has "fmpz_mpoly_add" CaDeps.fmpzMpolyAddSpec) :
    ∀ xs m Q X, caFieldBuildIdealVietaFullSpec xs m Q X →
      Func.wp Γ ca_field_build_ideal_vieta.body xs m Q X := by
  rintro ⟨ctx, fidxOut, cpPtr, extsPtr, nBv, ⟨⟩⟩ m Q E hPre
  dsimp only [Func.wp, ca_field_build_ideal_vieta, ca_field_build_ideal_vieta_body]
  obtain ⟨L, st, ar, cs, wOld, P, eXs, rs, R, hst, har, hn1, hnLt, heLen, hrsLen, hPlen, hPmon,
    hRoots, hDist, hm0, hQ⟩ := hPre
  let n : Nat := nBv.toNat
  obtain ⟨cpZ, den, cPtr, dH, cpHs, cpTail, Rcp, hDenPos, hCpLen, hCpHsLen, hCpDenList, hDenDen,
    hCpCoeffEq, hCpLeadEq, hPn1, hRcpDef, hmUnp, hRepackCp⟩ :=
    vieta_entry_unpack hPlen hPmon hm0
  have hLoadCp : ∀ (i : Nat) (hi : i < (cpHs ++ cpTail).length) (FR' : Mem 64 → Prop) (m' : Mem 64),
      (Rcp ⋆ FR') m' → loadVal m' i64 (cPtr + BitVec.ofNat 64 (8 * i)) =
        some ((cpHs ++ cpTail)[i]'hi) :=
    fun i hi FR' m' hm' => vieta_load_rcp_cp hi (by rw [← hRcpDef]; exact hm')
  have hLoadEx : ∀ (i : Nat) (hi : i < eXs.length) (FR' : Mem 64 → Prop) (m' : Mem 64),
      (Rcp ⋆ FR') m' → loadVal m' i64 (extsPtr + BitVec.ofNat 64 (8 * i)) = some (eXs[i]'hi) :=
    fun i hi FR' m' hm' => vieta_load_rcp_ex hi (by rw [← hRcpDef]; exact hm')
  have hCtxWf : cs.Wf L :=
    (caCtxFullAt_unpack (by fperm hmUnp : (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  have ⟨hn25, h8nLe, h40nLe, h8n1Le, hal4nLe, h4nAddAl, h4nLe, hn64,
    hAl1, hAl2, hAl3, hAl4, hAl6⟩ := vieta_n_bounds (nBv := nBv) rfl hn1 hnLt
  -- Entry guard checks (lines 830-838)
  fguard_split hnZero, hnNz =>
    exact absurd (by rw [hnZero]; rfl : nBv.toNat = 0) (Nat.ne_of_gt hn1)
  have hCpLenLoad : loadVal m i64 (cpPtr + 16#64) = some (BitVec.ofNat 64 (n + 1)) := by
    rw [hRcpDef] at hmUnp; exact vieta_load_rcp_len (by fperm hmUnp)
  fsteps_straight; refine ⟨BitVec.ofNat 64 (n + 1), hCpLenLoad, ?_⟩
  have hN1Eq : nBv + 1#64 = BitVec.ofNat 64 (n + 1) := BitVec.eq_of_toNat_eq (by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, n])
  fguard_split hLenBad, _hLenOk => exact absurd hN1Eq.symm hLenBad
  have hFlLoad : loadVal m i64 (ctx + 56#64) = some (BitVec.ofNat 64 cs.fields.length) :=
    vieta_ctx_load_fieldLen hmUnp
  have hFcLoad : loadVal m i64 (ctx + 64#64) = some (BitVec.ofNat 64 L.fieldCap) :=
    vieta_ctx_load_fieldCap hmUnp
  fsteps_straight; refine ⟨BitVec.ofNat 64 cs.fields.length, hFlLoad, ?_⟩
  fsteps_straight; refine ⟨BitVec.ofNat 64 L.fieldCap, hFcLoad, ?_⟩
  fguard_ok ((hQ 0#64 st ar cs 0 0 m (Or.inl rfl) (CaStep.refl cs hst har)).2 rfl
    (by fperm hm0)) => hHasRoom
  have hRoom : cs.fields.length < L.fieldCap := by
    have hCapBnd : L.fieldCap < 2 ^ 56 := by
      have := hCtxWf.1; unfold CaCtxLayout.Wf at this
      clear hQ hRoots hDist hLoadCp hLoadEx hRepackCp; omega
    have hLenBnd : cs.fields.length ≤ L.fieldCap := hCtxWf.2.2.1
    have hlt : ¬(BitVec.ofNat 64 L.fieldCap ≤ BitVec.ofNat 64 cs.fields.length) := by
      simpa [BitVec.ule_iff_le] using hHasRoom
    have hCap64 : L.fieldCap < 2 ^ 64 := Nat.lt_trans hCapBnd (by decide)
    have hLen64 : cs.fields.length < 2 ^ 64 := Nat.lt_of_le_of_lt hLenBnd hCap64
    simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hCap64,
      Nat.mod_eq_of_lt hLen64] at hlt
    exact Nat.lt_of_not_ge hlt
  -- Load pool, arena, D, cp->coeffs[n]
  obtain ⟨FP0, hPolySp0, _, _⟩ := caCtxFullAt_split_poly hmUnp
  have hPolyPtrLoad : loadVal m i64 ctx = some L.polyPtr := vieta_ctx_load_poly hmUnp
  have hPoolPtrLoad : loadVal m i64 L.polyPtr = some L.poolPtr := by
    unfold CaPolyCtxPtrs at hPolySp0; exact loadVal_cell64 (by fperm hPolySp0)
  have hArenaPtrLoad : loadVal m i64 (L.polyPtr + 8#64) = some L.arenaPtr := by
    unfold CaPolyCtxPtrs at hPolySp0; exact loadVal_cell64 (by fperm hPolySp0)
  have hDenLoad : loadVal m i64 (cpPtr + 8#64) = some dH := by
    rw [hRcpDef] at hmUnp; exact vieta_load_rcp_den (by fperm hmUnp)
  have hCpPtrLoad : loadVal m i64 cpPtr = some cPtr := by
    rw [hRcpDef] at hmUnp; exact vieta_load_rcp_ptr (by fperm hmUnp)
  have hMul8n : nBv * 8 = BitVec.ofNat 64 (8 * n) := vieta_mul_bv nBv 8 (by decide) hn25
  have hCpNLoad : loadVal m i64 (cPtr + nBv * 8) = some (cpHs.getD n 0#64) := by
    have hNltHs : n < cpHs.length := by rw [hCpHsLen, hCpLen]; exact Nat.lt_succ_self n
    have hIdx : n < (cpHs ++ cpTail).length := by
      rw [List.length_append]; exact Nat.lt_of_lt_of_le hNltHs (Nat.le_add_right _ _)
    rw [hMul8n]
    have hld :=
      hLoadCp n hIdx (CaCtxFullAt L ctx st ar cs ⋆ cell64 fidxOut wOld) m (by fperm hmUnp)
    rw [List.getElem_append_left hNltHs] at hld
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hNltHs] using hld
  fsteps_straight; refine ⟨L.polyPtr, hPolyPtrLoad, ?_⟩
  fsteps_straight; refine ⟨L.poolPtr, hPoolPtrLoad, ?_⟩
  fsteps_straight; refine ⟨L.polyPtr, hPolyPtrLoad, ?_⟩
  fsteps_straight; refine ⟨L.arenaPtr, hArenaPtrLoad, ?_⟩
  fsteps_straight; refine ⟨dH, hDenLoad, ?_⟩; fsteps_straight; refine ⟨cPtr, hCpPtrLoad, ?_⟩
  fsteps_straight; refine ⟨cpHs.getD n 0#64, hCpNLoad, ?_⟩
  -- Call bi_cmp(pool, cp->coeffs[n], D)
  fsteps_straight; refine wp_call_spec hBiCmp ?_; dsimp only [vals, Arg.val]
  have hCpDenAt : ∀ i, i < cpZ.length → BigInt.Denotes st (cpHs.getD i 0#64) (cpZ.getD i 0) :=
    fun i hi => by
      have hiH : i < cpHs.length := hCpHsLen.symm ▸ hi
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiH,
        List.getElem?_eq_getElem hi] using BigIntListDenotes.getElem hCpDenList i hiH hi
  have hCpNDen : BigInt.Denotes st (cpHs.getD n 0#64) (den : Int) := by
    have h1 := hCpDenAt n (by rw [hCpLen]; exact Nat.lt_succ_self n); rw [hCpLeadEq] at h1; exact h1
  obtain ⟨FPool0, hPoolSp0, _, _⟩ := caCtxFullAt_split_pool hmUnp
  refine ⟨st, (den : Int), (den : Int), FPool0 st ⋆ cell64 fidxOut wOld ⋆ Rcp,
    hst, hCpNDen, hDenDen, by fperm hPoolSp0, ?_⟩
  have hCmp0 : cmpInt64 (den : Int) (den : Int) = 0#64 := by simp [cmpInt64]
  rw [hCmp0]
  fguard_split hCmpNe, _hCmpEq => exact absurd rfl hCmpNe
  -- 7 arena allocations (lines 839-850)
  let al4n : Nat := (4 * n + 7) / 8 * 8
  have hAl5 : ((if (40 : BitVec 64).toNat = 0 then 8 else (40 : BitVec 64).toNat) + 7) / 8 * 8 =
    40 := by decide
  fsteps_straight; refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  apply vieta_alloc_step har hmUnp; intro eidxs ar1 mA1 har1 hE1 hmA1; rw [hAl1] at hmA1
  fsteps_straight; refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  apply vieta_alloc_step har1 (by fperm hmA1); intro gens ar2 mA2 har2 hE2 hmA2; rw [hAl2] at hmA2
  fsteps_straight; refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  apply vieta_alloc_step har2 (by fperm hmA2); intro qCoeffs ar3 mA3 har3 hE3 hmA3
  rw [hAl3] at hmA3
  fsteps_straight; refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  apply vieta_alloc_step har3 (by fperm hmA3); intro hArr ar4 mA4 har4 hE4 hmA4; rw [hAl4] at hmA4
  fsteps_straight; refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  apply vieta_alloc_step har4 (by fperm hmA4); intro tmpPtr ar5 mA5 har5 hE5 hmA5; rw [hAl5] at hmA5
  fsteps_straight; refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  apply vieta_alloc_step har5 (by fperm hmA5); intro unitExp ar6 mA6 har6 hE6 hmA6
  rw [hAl6] at hmA6
  fsteps_straight; refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  apply vieta_alloc_step har6 (by fperm hmA6); intro zeroExp ar7 mA7 har7 hE7 hmA7
  rw [hAl6] at hmA7
  have hArExt7 : ar.Extends ar7 := ArenaState.Extends.trans hE1 (ArenaState.Extends.trans hE2
    (ArenaState.Extends.trans hE3 (ArenaState.Extends.trans hE4
      (ArenaState.Extends.trans hE5 (ArenaState.Extends.trans hE6 hE7)))))
  have hRetA7 : Q (0#64, ()) mA7 := by
    obtain ⟨FA, hSp, hRe⟩ := caCtxFullAt_split_arena (by fperm hmA7 :
      (CaCtxFullAt L ctx st ar7 cs ⋆ _) mA7)
    obtain ⟨arR, harR, hER, hmR⟩ := vieta_retire_opaque (m := mA7) har7
      (FR := FA ⋆ cell64 fidxOut wOld ⋆ Rcp) (by fperm hSp)
    have hC := hRe arR (cell64 fidxOut wOld ⋆ Rcp) mA7 (by fperm hmR)
    have hCp := hRepackCp st (CaCtxFullAt L ctx st arR cs ⋆ cell64 fidxOut wOld) mA7
      (PoolState.Extends.refl st) (by fperm hC)
    exact (hQ 0#64 st arR cs 0 0 mA7 (Or.inl rfl)
      ⟨hst, PoolState.Extends.refl st, harR, ArenaState.Extends.trans hArExt7 hER,
       CaCtxState.Extends.refl cs, id, id⟩).2 rfl (by fperm hCp)
  fguard_ok hRetA7 => hNN0; fguard_ok hRetA7 => hNN1
  fguard_ok hRetA7 => hNN2; fguard_ok hRetA7 => hNN3
  fguard_ok hRetA7 => hNN4; fguard_ok hRetA7 => hNN5
  fguard_ok hRetA7 => hNN6
  rw [vieta_opt_region_ne hNN0, vieta_opt_region_ne hNN1, vieta_opt_region_ne hNN2,
    vieta_opt_region_ne hNN3, vieta_opt_region_ne hNN4, vieta_opt_region_ne hNN5,
    vieta_opt_region_ne hNN6] at hmA7
  have hUnitSp :=
    vieta_region_split (a := unitExp) (n1 := 4 * n) (n2 := al4n - 4 * n) (m := mA7)
      (h4nAddAl ▸ hal4nLe) (by rw [h4nAddAl]; fperm hmA7)
  have hZeroSp :=
    vieta_region_split (a := zeroExp) (n1 := 4 * n) (n2 := al4n - 4 * n) (m := mA7)
      (h4nAddAl ▸ hal4nLe) (by rw [h4nAddAl]; fperm hUnitSp)
  obtain ⟨FAp, hSpp, hRep⟩ := caCtxFullAt_split_arena (by fperm hZeroSp :
    (CaCtxFullAt L ctx st ar7 cs ⋆ _) mA7)
  obtain ⟨ar8, har8, hE8, hm8b⟩ := vieta_retire_opaque (m := mA7) har7
    (P := region (unitExp + BitVec.ofNat 64 (4 * n)) (al4n - 4 * n) ⋆
          region (zeroExp + BitVec.ofNat 64 (4 * n)) (al4n - 4 * n))
    (by fperm hSpp)
  have hArExt8 : ar.Extends ar8 := ArenaState.Extends.trans hArExt7 hE8
  have hm8 : (CaCtxFullAt L ctx st ar8 cs ⋆
      region eidxs (8 * n) ⋆ region gens (40 * n) ⋆ region qCoeffs (8 * (n + 1)) ⋆
      region hArr (40 * (n + 1)) ⋆ region tmpPtr 40 ⋆
      region unitExp (4 * n) ⋆ region zeroExp (4 * n) ⋆
      cell64 fidxOut wOld ⋆ Rcp) mA7 := by
    have h := hRep ar8 _ mA7 (by fperm hm8b); fperm h
  obtain ⟨e0, he0Len, hmE0⟩ := vieta_region_to_array64 h8nLe
    (by fperm hm8 : (region eidxs (8 * n) ⋆ _) mA7)
  obtain ⟨q0, hq0Len, hmQ0⟩ := vieta_region_to_array64 h8n1Le
    (by fperm hmE0 : (region qCoeffs (8 * (n + 1)) ⋆ _) mA7)
  obtain ⟨u0, hu0Len, hmU0⟩ := vieta_region_to_array32 h4nLe
    (by fperm hmQ0 : (region unitExp (4 * n) ⋆ _) mA7)
  obtain ⟨z0, hz0Len, hmZ0⟩ := vieta_region_to_array32 h4nLe
    (by fperm hmU0 : (region zeroExp (4 * n) ⋆ _) mA7)
  clear hm0 hmUnp hPolySp0 hPoolSp0 hCpLenLoad hFlLoad hFcLoad
    hPolyPtrLoad hPoolPtrLoad hArenaPtrLoad hDenLoad hCpPtrLoad hCpNLoad hCpNDen hCmp0
    hAl1 hAl2 hAl3 hAl4 hAl5 hAl6 hRetA7 hNN0 hNN1 hNN2 hNN3 hNN4 hNN5 hNN6
    hmA1 hmA2 hmA3 hmA4 hmA5 hmA6 hmA7
    hUnitSp hZeroSp hSpp hRep FAp hm8b hm8 hmE0 hmQ0 hmU0
    hE1 hE2 hE3 hE4 hE5 hE6 hE7 hE8 hArExt7 har1 har2 har3 har4 har5 har6 har7
    mA1 mA2 mA3 mA4 mA5 mA6 ar1 ar2 ar3 ar4 ar5 ar6 ar7 h4nAddAl
  refine vieta_loop1_wp hnLt heLen he0Len hz0Len hLoadEx
    (by fperm hmZ0) fun mL hmL => ?_
  fsteps_straight
  obtain ⟨okQn, hmQ1⟩ := store_array64 (m := mL) 3#64 (by rw [hq0Len]; exact Nat.lt_succ_self n)
    (by fperm hmL)
  refine ⟨by rw [hMul8n]; exact okQn, ?_⟩
  dsimp only [Arg.val]
  have hRetirePre : ∀ (st' : PoolState) (ar' : ArenaState) (qhs' : List (BitVec 64)) (m' : Mem 64),
      st'.Wf → st.Extends st' → ar'.Wf → ar8.Extends ar' → qhs'.length = n + 1 →
      (CaCtxFullAt L ctx st' ar' cs ⋆ (array64 eidxs eXs ⋆ region gens (40 * n) ⋆
       array64 qCoeffs qhs' ⋆ region hArr (40 * (n + 1)) ⋆ region tmpPtr 40 ⋆
       array (t := i32) unitExp u0 ⋆ array (t := i32) zeroExp (List.replicate n 0#32) ⋆
       cell64 fidxOut wOld ⋆ Rcp)) m' → Q (0#64, ()) m' := by
    intro st' ar' qhs' m' hst' hstExt har' harExt hqL hm'
    obtain ⟨a7, ha7, he7, hm7⟩ :=
      vieta_retire_pre (m := m') har' hnLt heLen hqL hu0Len (by fperm hm')
    have hCp := hRepackCp st' (CaCtxFullAt L ctx st' a7 cs ⋆ cell64 fidxOut wOld) m'
      hstExt (by fperm hm7)
    exact (hQ 0#64 st' a7 cs 0 0 m' (Or.inl rfl)
      ⟨hst', hstExt, ha7, ArenaState.Extends.trans hArExt8 (ArenaState.Extends.trans harExt he7),
       CaCtxState.Extends.refl cs, id, id⟩).2 rfl (by fperm hCp)
  refine vieta_loop2_wp hBiMul hst har8 hnLt hCpLen hCpHsLen hCpCoeffEq
    (fun i hi => hCpDenAt i (hCpLen ▸ hi)) hDenDen hPn1
    hRcpDef hLoadCp hq0Len hRetirePre (by rw [hMul8n]; fperm hmQ1)
    fun stL qhsL qsL mL hstL hstExtL hqhsLen hqsLen hqInv0 hmL => ?_
  refine vieta_loop3_wp (stL := stL) (m0 := mL) hnLt (by fperm hmL)
    fun iv3 m3 hiv3Eq hm3 => ?_
  fsteps_straight
  have hNvEq : BitVec.ofNat 64 n = nBv := BitVec.eq_of_toNat_eq (by simp [n])
  have hZero40 : hArr + (0 : BitVec 64) * 40 = hArr := by simp
  rw [hZero40]
  obtain ⟨FAr, hSpAr, hReAr⟩ := caCtxFullAt_split_arena
    (by fperm hm3 : (CaCtxFullAt L ctx stL ar8 cs ⋆ _) m3)
  obtain ⟨mH0, mRest3, hm3Eq, hd3, hH0Cells, hRest3⟩ := sep_iff.mp
    (by fperm hSpAr :
      ((cell64 hArr 0#64 ⋆ cell64 (hArr + 8#64) 0#64 ⋆ cell64 (hArr + 16#64) 0#64 ⋆
        cell64 (hArr + 24#64) 0#64 ⋆ cell64 (hArr + 32#64) nBv) ⋆ _) m3)
  have hH0Init : (FlintArenaAt L.arenaPtr ar8 ⋆
      (fun m0 => ∃ c e : BitVec 64,
        (cell64 hArr c ⋆ cell64 (hArr + 8#64) e ⋆ cell64 (hArr + 16#64) 0#64 ⋆
         cell64 (hArr + 24#64) 0#64 ⋆ cell64 (hArr + 32#64) (BitVec.ofNat 64 n)) m0) ⋆
      (FAr ⋆ array64 eidxs eXs ⋆ region gens (40 * n) ⋆ array64 qCoeffs qhsL ⋆
       FmpzMpolyArrayAt stL (hArr + 40#64) (List.replicate n ⟨n, []⟩) ⋆ region tmpPtr 40 ⋆
       array (t := i32) unitExp u0 ⋆ array (t := i32) zeroExp (List.replicate n 0#32) ⋆
       cell64 fidxOut wOld ⋆ Rcp)) m3 := by
    have h0 : ((fun m0 => ∃ c e : BitVec 64,
        (cell64 hArr c ⋆ cell64 (hArr + 8#64) e ⋆ cell64 (hArr + 16#64) 0#64 ⋆
         cell64 (hArr + 24#64) 0#64 ⋆ cell64 (hArr + 32#64) (BitVec.ofNat 64 n)) m0) ⋆ _) m3 :=
      sep_iff.mpr ⟨mH0, mRest3, hm3Eq, hd3, ⟨0#64, 0#64, by rw [hNvEq]; exact hH0Cells⟩, hRest3⟩
    fperm h0
  refine wp_call_spec hMOne ?_; dsimp only [vals, Arg.val]
  refine ⟨stL, ar8, n, _, hstL, har8, hnLt, hH0Init, fun rc1 ar9 m4 _ har9 hE9 =>
    ⟨fun _ hm4 => ?_, fun _ hm4 => ?_⟩⟩
  · fguard_split hBadOne, _hOkOne => exact absurd hBadOne vieta_one_ne_zero
    have hm4C := hReAr ar9 _ m4 (by fperm hm4)
    have hTmp5 := vieta_store_zero_mpoly5 (st := stL) (nv := n)
      (by fperm hm4C : (region tmpPtr 40 ⋆ _) m4)
    dsimp only at hTmp5; rw [hNvEq] at hTmp5
    fsteps_straight; refine ⟨hTmp5.1, ?_⟩; fsteps_straight; refine ⟨hTmp5.2.1, ?_⟩
    fsteps_straight; refine ⟨hTmp5.2.2.1, ?_⟩; fsteps_straight; refine ⟨hTmp5.2.2.2.1, ?_⟩
    fsteps_straight; refine ⟨hTmp5.2.2.2.2.1, ?_⟩
    have hm5 := vieta_mpolyAt_to_slot hn64 hTmp5.2.2.2.2.2
    have hRetireL4 : ∀ (st' : PoolState) (ar' : ArenaState) (k : Nat) (gs' hs' : List FmpzMpoly)
        (us' : List (BitVec 32)) (m' : Mem 64),
        st'.Wf → stL.Extends st' → ar'.Wf → ar9.Extends ar' → k ≤ n → us'.length = n →
        (CaCtxFullAt L ctx st' ar' cs ⋆ array64 eidxs eXs ⋆ region gens (40 * k) ⋆
         FmpzMpolyArrayAt st' (gens + BitVec.ofNat 64 (40 * k)) gs' ⋆ array64 qCoeffs qhsL ⋆
         FmpzMpolyArrayAt st' hArr hs' ⋆ FmpzMpolySlot tmpPtr ⋆
         array (t := i32) unitExp us' ⋆ array (t := i32) zeroExp (List.replicate n 0#32) ⋆
         cell64 fidxOut wOld ⋆ Rcp) m' → Q (0#64, ()) m' := by
      intro st' ar' k gs' hs' us' m' hst' hstExt' har' harExt' hkLe husL hm'
      obtain ⟨a4, ha4, he4, hm4'⟩ := vieta_retire_l4 (m := m') har' hnLt hkLe heLen hqhsLen husL
        (by fperm hm')
      have hCp := hRepackCp st' (CaCtxFullAt L ctx st' a4 cs ⋆ cell64 fidxOut wOld) m'
        (PoolState.Extends.trans hstExtL hstExt') (by fperm hm4')
      exact (hQ 0#64 st' a4 cs 0 0 m' (Or.inl rfl)
        ⟨hst', PoolState.Extends.trans hstExtL hstExt', ha4,
         ArenaState.Extends.trans hArExt8
           (ArenaState.Extends.trans hE9 (ArenaState.Extends.trans harExt' he4)),
         CaCtxState.Extends.refl cs, id, id⟩).2 rfl (by fperm hCp)
    refine wp_loop_vars2 (t1 := i64) (t2 := i64) (Inv := fun _iv kv mK =>
      ∃ (stK : PoolState) (arK : ArenaState) (hsK gsK : List FmpzMpoly) (usK : List (BitVec 32)),
        stK.Wf ∧ stL.Extends stK ∧ arK.Wf ∧ ar9.Extends arK ∧ kv.toNat ≤ n ∧
        hsK.length = n + 1 ∧ gsK.length = n - kv.toNat ∧ usK.length = n ∧
        (∀ j, j ≤ n → (hsK.getD j ⟨n, []⟩).nvars = n ∧
          (j ≤ kv.toNat → ∀ v, evalMpolyC (hsK.getD j ⟨n, []⟩) v =
            completeHomogEval v n (n - kv.toNat) j)) ∧
        (∀ idx, idx < n - kv.toNat →
          let g := gsK.getD idx ⟨n, []⟩
          g.nvars = n ∧ mpolyIsCanonical g ∧ mpolyExpsU32 g.terms ∧
          ∀ v, evalMpolyC g v =
            cSum (fun j => CComplex.ofRat (qsL.getD (n - (kv.toNat + idx + 1) + j) 0 : Rat) *
              completeHomogEval v n (n - (kv.toNat + idx)) j) (kv.toNat + idx + 2)) ∧
        (CaCtxFullAt L ctx stK arK cs ⋆ array64 eidxs eXs ⋆ region gens (40 * kv.toNat) ⋆
         FmpzMpolyArrayAt stK (gens + BitVec.ofNat 64 (40 * kv.toNat)) gsK ⋆
         array64 qCoeffs qhsL ⋆ FmpzMpolyArrayAt stK hArr hsK ⋆ FmpzMpolySlot tmpPtr ⋆
         array (t := i32) unitExp usK ⋆ array (t := i32) zeroExp (List.replicate n 0#32) ⋆
         cell64 fidxOut wOld ⋆ Rcp) mK) (μ := fun _ kv => kv.toNat) ?_ ?_
    · intro _JK _iv kv mK hBackK ⟨stK, arK, hsK, gsK, usK, hstK, hstExtK, harK, harExtK,
        hkvLe, hhsLen, hgsLen, husLen, hhsInv, hgsInv, hmK⟩
      fguard => hKGt0 hKEq0
      · fsteps_straight
        have hkvPos : 0 < kv.toNat := by
          have : (0#64 : BitVec 64).toNat < kv.toNat := by simpa [BitVec.ult_iff_lt] using hKGt0
          simpa using this
        let k' : Nat := kv.toNat - 1
        have hk1ToNat : (kv - 1).toNat = k' := vieta_bv_sub1_toNat kv hkvPos
        have hk'LtN : k' < n := Nat.lt_of_lt_of_le (Nat.sub_lt hkvPos Nat.one_pos) hkvLe
        have hk'LeN : k' ≤ n := Nat.le_of_lt hk'LtN
        have hk'Lt25 : k' < 2 ^ 25 := Nat.lt_trans hk'LtN hn25
        dsimp only [Arg.val, lift2]
        refine vieta_loop4a_wp (mK := mK) hnLt (hk1ToNat ▸ hk'LtN) husLen
          (by fperm hmK) fun ivA usA mA husALen hUnitEv hmA => ?_
        rw [hk1ToNat] at hUnitEv
        refine vieta_loop4b_wp (mA := mA) hMMulT hMAdd hnLt hstK harK hkvPos hkvLe hhsLen
          husALen hUnitEv hhsInv
          (fun st' ar' k gs' hs' us' m' h1 h2 h3 h4 h5 h6 hm' =>
            hRetireL4 st' ar' k gs' hs' us' m' h1 (PoolState.Extends.trans hstExtK h2) h3
              (ArenaState.Extends.trans harExtK h4) h5 h6 hm')
          (by fperm hmA)
          fun stB arB hsB mB hstB hstExtB harB harExtB hhsBLen hhsBInv hmB => ?_
        fsteps_straight
        have h40Step := vieta_mul40_step kv.toNat hkvPos
        have hSpG := vieta_region_split (a := gens) (n1 := 40 * k') (n2 := 40) (m := mB)
          (h40Step ▸ Nat.le_trans (Nat.mul_le_mul_left 40 hkvLe) h40nLe)
          (by rw [h40Step]; fperm hmB)
        have hG5 := vieta_store_zero_mpoly5 (st := stB) (nv := n)
          (by fperm hSpG : (region (gens + BitVec.ofNat 64 (40 * k')) 40 ⋆ _) mB)
        dsimp only at hG5; rw [hNvEq] at hG5
        have hAddrGk : gens + (kv - 1) * 40 = gens + BitVec.ofNat 64 (40 * k') := by
          rw [← hk1ToNat, show (40 : BitVec 64) = BitVec.ofNat 64 40 from rfl,
              vieta_mul_bv (kv - 1) 40 (by decide) (hk1ToNat ▸ hk'Lt25)]
        fsteps_straight; refine ⟨by rw [hAddrGk]; exact hG5.1, ?_⟩
        fsteps_straight; refine ⟨by rw [hAddrGk]; exact hG5.2.1, ?_⟩
        fsteps_straight; refine ⟨by rw [hAddrGk]; exact hG5.2.2.1, ?_⟩
        fsteps_straight; refine ⟨by rw [hAddrGk]; exact hG5.2.2.2.1, ?_⟩
        fsteps_straight; refine ⟨by rw [hAddrGk]; exact hG5.2.2.2.2.1, ?_⟩
        dsimp only [Arg.val]
        rw [hAddrGk, show (0 : BitVec 64) = 0#64 from rfl, show (8 : BitVec 64) = 8#64 from rfl,
          show (16 : BitVec 64) = 16#64 from rfl, show (24 : BitVec 64) = 24#64 from rfl,
          show (32 : BitVec 64) = 32#64 from rfl]
        refine vieta_loop4c_wp (m0 := _) hMMulT hMAdd hnLt hstB
          (PoolState.Extends.trans hstExtK hstExtB) harB hkvPos hkvLe hqhsLen hhsBLen hAddrGk
          (fun k hk => (hqInv0 k hk).1) hhsBInv
          (fun st' ar' m' h1 h2 h3 h4 hm' => by
            obtain ⟨a4, ha4, he4, hm4'⟩ := vieta_retire_l4c_oom (m := m') (k := kv.toNat)
              h3 hnLt hkvPos hkvLe heLen hqhsLen husALen (by fperm hm')
            have hStE := PoolState.Extends.trans hstExtL (PoolState.Extends.trans hstExtK
              (PoolState.Extends.trans hstExtB h2))
            have hCp := hRepackCp st' (CaCtxFullAt L ctx st' a4 cs ⋆ cell64 fidxOut wOld) m' hStE
              (by fperm hm4')
            exact (hQ 0#64 st' a4 cs 0 0 m' (Or.inl rfl)
              ⟨h1, hStE, ha4, ArenaState.Extends.trans hArExt8 (ArenaState.Extends.trans hE9
                (ArenaState.Extends.trans harExtK (ArenaState.Extends.trans harExtB
                  (ArenaState.Extends.trans h4 he4)))), CaCtxState.Extends.refl cs, id, id⟩).2
              rfl (by fperm hCp))
          (fun st' ar' gCur m' h1 h2 h3 h4 hm' =>
            hRetireL4 st' ar' k' (gCur :: gsK) hsB usA m' h1
              (PoolState.Extends.trans hstExtK (PoolState.Extends.trans hstExtB h2)) h3
              (ArenaState.Extends.trans harExtK (ArenaState.Extends.trans harExtB h4))
              hk'LeN husALen hm')
          (by have hG5m := hG5.2.2.2.2.2; dsimp only [k'] at hG5m ⊢; fperm hG5m)
          fun stC arC gCur mC hstC hstExtC harC harExtC hgNv hgEv hmC => ?_
        fsteps_straight
        obtain ⟨hgCan, hgU32⟩ := vieta_mpolyAt_wf_info
          (by fperm hmC : (FmpzMpolyAt stC (gens + BitVec.ofNat 64 (40 * k')) gCur ⋆ _) mC)
        have hAddrStep : gens + BitVec.ofNat 64 (40 * k') + 40#64 = gens +
          BitVec.ofNat 64 (40 * kv.toNat) := by
          rw [BitVec.add_assoc, show (40#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl,
              ← BitVec.ofNat_add, h40Step]
        have hCons : (CaCtxFullAt L ctx stC arC cs ⋆ array64 eidxs eXs ⋆ region gens (40 * k') ⋆
            FmpzMpolyArrayAt stC (gens + BitVec.ofNat 64 (40 * k')) (gCur :: gsK) ⋆
            array64 qCoeffs qhsL ⋆ FmpzMpolyArrayAt stC hArr hsB ⋆ FmpzMpolySlot tmpPtr ⋆
            array (t := i32) unitExp usA ⋆ array (t := i32) zeroExp (List.replicate n 0#32) ⋆
            cell64 fidxOut wOld ⋆ Rcp) mC := by
          dsimp only [FmpzMpolyArrayAt]; rw [hAddrStep]; fperm hmC
        refine hBackK ivA (kv - 1) mC (by rw [hk1ToNat]; exact Nat.sub_lt hkvPos Nat.one_pos)
          ⟨stC, arC, hsB, gCur :: gsK, usA, hstC,
           PoolState.Extends.trans hstExtK (PoolState.Extends.trans hstExtB hstExtC),
           harC, ArenaState.Extends.trans harExtK (ArenaState.Extends.trans harExtB harExtC),
           hk1ToNat ▸ hk'LeN, hhsBLen,
           by rw [hk1ToNat]; simp only [List.length_cons, hgsLen]
              exact vieta_sub_succ n kv.toNat hkvPos hkvLe,
           husALen, fun j hj => ⟨(hhsBInv j hj).1, fun hjLe v => by
             rw [hk1ToNat] at hjLe ⊢
             exact (hhsBInv j hj).2 (Nat.lt_succ_of_le (Nat.le_succ_of_le hjLe)) v⟩,
           fun idx hidx => by
             rw [hk1ToNat] at hidx ⊢
             cases idx with
             | zero =>
               simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
                 Nat.add_zero]
               exact ⟨hgNv, hgCan, hgU32, fun v => by
                 rw [show k' + 1 = kv.toNat from Nat.sub_add_cancel hkvPos]
                 simpa only [List.getD_eq_getElem?_getD] using hgEv v⟩
             | succ idx' =>
               simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
               have hIx := vieta_loop4_idx n kv.toNat idx' hkvPos hkvLe hidx
               rw [hIx.2]; exact hgsInv idx' hIx.1,
           by rw [hk1ToNat]; exact hCons⟩
      · clear hBackK
        have hkv0 : kv.toNat = 0 :=
          Nat.eq_zero_of_not_pos (by simpa [BitVec.ult_iff_lt] using hKEq0)
        simp only
          [hkv0, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, Nat.zero_add] at hgsLen hgsInv hmK
        obtain ⟨arFin, hFlLd, hFpLd, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9, ok10, ok11, ok12,
          hokFL, hokFO, hStepFin, hDenFin, hmFin⟩ := vieta_commit_finish
          hCtxWf hRoom hn1 hnLt hDenPos heLen hrsLen hPlen hPmon hqsLen hqhsLen hhsLen hgsLen
          husLen hstK (PoolState.Extends.trans hstExtL hstExtK) harK
          (ArenaState.Extends.trans hArExt8 (ArenaState.Extends.trans hE9 harExtK))
          hDenDen hRcpDef hqInv0 hRoots hDist hgsInv hRepackCp hmK
        fsteps_straight; refine ⟨BitVec.ofNat 64 cs.fields.length, hFlLd, ?_⟩
        fsteps_straight; refine ⟨L.fieldsPtr, hFpLd, ?_⟩
        fsteps_straight; refine ⟨ok1, ?_⟩; fsteps_straight; refine ⟨ok2, ?_⟩
        fsteps_straight; refine ⟨ok3, ?_⟩; fsteps_straight; refine ⟨ok4, ?_⟩
        fsteps_straight; refine ⟨ok5, ?_⟩; fsteps_straight; refine ⟨ok6, ?_⟩
        fsteps_straight; refine ⟨ok7, ?_⟩; fsteps_straight; refine ⟨ok8, ?_⟩
        fsteps_straight; refine ⟨ok9, ?_⟩; fsteps_straight; refine ⟨ok10, ?_⟩
        fsteps_straight; refine ⟨ok11, ?_⟩; fsteps_straight; refine ⟨ok12, ?_⟩
        fsteps_straight; refine ⟨hokFL, ?_⟩; fsteps_straight; refine ⟨hokFO, ?_⟩; fsteps_straight
        exact (hQ 1#64 stK arFin _ cs.fields.length den _ (Or.inr rfl) hStepFin).1
          rfl hDenPos hDenFin ⟨gsK, qsL, by simp⟩ hmFin
    · intro _JK hJK; rw [wp_jump]; dsimp only [vals, Arg.val]
      exact hJK iv3 nBv _ ⟨stL, ar9, ⟨n, [⟨1, List.replicate n 0⟩]⟩ :: List.replicate n ⟨n, []⟩,
        [], u0, hstL, PoolState.Extends.refl stL, har9, ArenaState.Extends.refl ar9,
        Nat.le_refl _, by simp, by simp [n], hu0Len, vieta_loop4_init_hs n,
        fun _ h => by simp [n] at h, by dsimp only [FmpzMpolyArrayAt]; fperm hm5⟩
  · fguard => _h0 hbad0
    fsteps_straight
    have hm4C := hReAr ar9 _ m4 (by fperm hm4)
    obtain ⟨a8, ha8, he8, hm8'⟩ := vieta_retire_one_fail (m := m4) har9 hnLt heLen hqhsLen hu0Len
      (by fperm hm4C)
    have hCp := hRepackCp stL (CaCtxFullAt L ctx stL a8 cs ⋆ cell64 fidxOut wOld) m4
      hstExtL (by fperm hm8')
    exact (hQ 0#64 stL a8 cs 0 0 m4 (Or.inl rfl)
      ⟨hstL, hstExtL, ha8, ArenaState.Extends.trans hArExt8 (ArenaState.Extends.trans hE9 he8),
       CaCtxState.Extends.refl cs, id, id⟩).2 rfl (by fperm hCp)

#assert_std3 ca_field_build_ideal_vieta_wp

end LeanQbe.T.Examples.Flint.Proofs
