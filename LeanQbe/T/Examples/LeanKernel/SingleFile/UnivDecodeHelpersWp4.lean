/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp3
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Universal `∀ bs : List UInt8` SingleFile Binary Decoder WPs — Part 4
(`SingleFile/UnivDecodeHelpersWp4`)

Architecture-free (`0` ISA imports, `XPost := False`, `set_option framecalc.check true`,
`<= std3`, `#assert_std3`, `0` `sorry`, `0` `maxHeartbeats`) universal `∀ bs : List UInt8` WPs for:
1. `lk_sf_dec_expr_one_univ_wp`: ALL 12 `Expr` tags (`0` bvar, `3` sort, `4` const, `5` app,
   `6` lam, `7` forallE, `8` letE, `9` lit nat u64, `10` lit str, `11` proj, `12` nat limbs,
   `13` mdata, plus invalid-tag fail-closed) and ALL cursor-error / bounds / OOM paths!
2. `lk_sf_dec_exprs_univ_wp`: complete bottom-up expression-table decoding loop.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp4

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.SingleFile.Decode
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDecode
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp3
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivDecodeHelpersWp4 leaked arch imports: {arch.toList}"

public section

/-! ## 1. Universal `∀ bs` Single-Expression Decoder (`lk_sf_dec_expr_one`) -/

/-- Universal `∀ bs : List UInt8` soundness contract for `lk_sf_dec_expr_one(rt, c, tbl, cur_i)`:
covers ALL 12 tags (`0, 3..13`) + invalid tags, all index/cursor bounds, and all OOM paths! -/
@[expose] def univDecExprOneSpec (M : DecodeModel) : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, c, tbl, curI, ()) m Q _ =>
    ∃ (buf : BitVec 64) (bs : List UInt8) (pos : Nat) (pad : BitVec 32)
      (st : M.St) (np nn lp nl ep ne : BitVec 64)
      (nps lps eps : List (BitVec 64))
      (nvs : Array LkName) (lvs : Array LkLevel) (evs : Array LkExpr)
      (roots : Bag) (R : Mem 64 → Prop),
      pos ≤ bs.length ∧ bs.length < 2 ^ 64 ∧
      nn.toNat * 8 < 2 ^ 64 ∧ nl.toNat * 8 < 2 ^ 64 ∧ ne.toNat * 8 < 2 ^ 64 ∧
      nps.length = nn.toNat ∧ nvs.size = nn.toNat ∧
      lps.length = nl.toNat ∧ lvs.size = nl.toNat ∧
      eps.length = ne.toNat ∧ evs.size = curI.toNat ∧ curI.toNat ≤ ne.toNat ∧
      TableDen M st nps nvs LkDecVal.name ∧
      TableDen M st lps lvs LkDecVal.level ∧
      TableDen M st eps evs LkDecVal.expr ∧
      (∀ q, 0 < bagOfNzList nps q → 0 < roots q) ∧
      (∀ q, 0 < bagOfNzList lps q → 0 < roots q) ∧
      (∀ q, 0 < bagOfNzList eps q → 0 < roots q) ∧
      (M.inv rt st roots ⋆
        sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos) 0#32 pad ⋆
        bytes buf bs ⋆ lkSfDecTablesMem tbl np nn lp nl ep ne ⋆
        array64 np nps ⋆ array64 lp lps ⋆ array64 ep eps ⋆ R) m ∧
      ∀ (ex : BitVec 64) (pos' : Nat) (err' : BitVec 32) (st' : M.St) (extra : Bag) (m' : Mem 64),
        pos' ≤ bs.length → M.PreservesRoots st st' roots →
        (M.inv rt st' (bagAdd extra roots) ⋆
          sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos') err' pad ⋆
          bytes buf bs ⋆ lkSfDecTablesMem tbl np nn lp nl ep ne ⋆
          array64 np nps ⋆ array64 lp lps ⋆ array64 ep eps ⋆ R) m' →
        (ex ≠ 0#64 → err' = 0#32 ∧ extra = bagSingle ex ∧
          ∃ eM, univDecExprOne nvs lvs evs (bs.drop pos) = some (eM, bs.drop pos') ∧
            M.denExpr st' ex eM) →
        Q (ex, ()) m'

theorem univDecExprOneSpec_mono (M : DecodeModel) : SfSpecMono (univDecExprOneSpec M) := by
  rintro ⟨rt, c, tbl, curI, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨buf, bs, pos, pad, st, np, nn, lp, nl, ep, ne, nps, lps, eps, nvs, lvs, evs, roots, R,
     h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, hm, hk⟩ imp
  exact ⟨buf, bs, pos, pad, st, np, nn, lp, nl, ep, ne, nps, lps, eps, nvs, lvs, evs, roots, R,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, hm,
    fun ex pos' err' st' exB m' a b c d => imp _ _ (hk ex pos' err' st' exB m' a b c d)⟩

end

/-- Internal shared bundle for `lk_sf_dec_expr_one` tag helpers (keeps every decl `< 300` L). -/
private structure ExprOneCtx (M : DecodeModel) (rt c tbl curI : BitVec 64)
    (m : Mem 64) (Q : Post [i64]) where
  buf : BitVec 64
  bs : List UInt8
  pos : Nat
  pad : BitVec 32
  st : M.St
  np : BitVec 64
  nn : BitVec 64
  lp : BitVec 64
  nl : BitVec 64
  ep : BitVec 64
  ne : BitVec 64
  nps : List (BitVec 64)
  lps : List (BitVec 64)
  eps : List (BitVec 64)
  nvs : Array LkName
  lvs : Array LkLevel
  evs : Array LkExpr
  roots : Bag
  R : Mem 64 → Prop
  hpos : pos ≤ bs.length
  hfit : bs.length < 2 ^ 64
  hfitN : nn.toNat * 8 < 2 ^ 64
  hfitL : nl.toNat * 8 < 2 ^ 64
  hfitE : ne.toNat * 8 < 2 ^ 64
  hlenN : nps.length = nn.toNat
  hszN : nvs.size = nn.toNat
  hlenL : lps.length = nl.toNat
  hszL : lvs.size = nl.toNat
  hlenE : eps.length = ne.toNat
  hszE : evs.size = curI.toNat
  hcurLe : curI.toNat ≤ ne.toNat
  htdN : TableDen M st nps nvs LkDecVal.name
  htdL : TableDen M st lps lvs LkDecVal.level
  htdE : TableDen M st eps evs LkDecVal.expr
  hsubN : ∀ q, 0 < bagOfNzList nps q → 0 < roots q
  hsubL : ∀ q, 0 < bagOfNzList lps q → 0 < roots q
  hsubE : ∀ q, 0 < bagOfNzList eps q → 0 < roots q
  hm : (M.inv rt st roots ⋆
    sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos) 0#32 pad ⋆
    bytes buf bs ⋆ lkSfDecTablesMem tbl np nn lp nl ep ne ⋆
    array64 np nps ⋆ array64 lp lps ⋆ array64 ep eps ⋆ R) m
  hk : ∀ (ex : BitVec 64) (pos' : Nat) (err' : BitVec 32) (st' : M.St) (extra : Bag) (m' : Mem 64),
    pos' ≤ bs.length → M.PreservesRoots st st' roots →
    (M.inv rt st' (bagAdd extra roots) ⋆
      sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos') err' pad ⋆
      bytes buf bs ⋆ lkSfDecTablesMem tbl np nn lp nl ep ne ⋆
      array64 np nps ⋆ array64 lp lps ⋆ array64 ep eps ⋆ R) m' →
    (ex ≠ 0#64 → err' = 0#32 ∧ extra = bagSingle ex ∧
      ∃ eM, univDecExprOne nvs lvs evs (bs.drop pos) = some (eM, bs.drop pos') ∧
        M.denExpr st' ex eM) →
    Q (ex, ()) m'

private def ExprOneCtx.Ftbl {M : DecodeModel} {rt c tbl curI m Q}
    (E : ExprOneCtx M rt c tbl curI m Q) : Mem 64 → Prop :=
  lkSfDecTablesMem tbl E.np E.nn E.lp E.nl E.ep E.ne ⋆
    array64 E.np E.nps ⋆ array64 E.lp E.lps ⋆ array64 E.ep E.eps ⋆ E.R

private theorem ExprOneCtx.hfitNp {M : DecodeModel} {rt c tbl curI m Q}
    (E : ExprOneCtx M rt c tbl curI m Q) : E.nps.length * 8 < 2 ^ 64 := by
  rw [E.hlenN]; exact E.hfitN

private theorem ExprOneCtx.hfitLp {M : DecodeModel} {rt c tbl curI m Q}
    (E : ExprOneCtx M rt c tbl curI m Q) : E.lps.length * 8 < 2 ^ 64 := by
  rw [E.hlenL]; exact E.hfitL

private theorem ExprOneCtx.hfitEp {M : DecodeModel} {rt c tbl curI m Q}
    (E : ExprOneCtx M rt c tbl curI m Q) : E.eps.length * 8 < 2 ^ 64 := by
  rw [E.hlenE]; exact E.hfitE

private theorem dec_expr_one_eof_wp {M : DecodeModel} {Γ : Env}
    (hU8 : Γ.Has "lk_sf_cur_u8" univCurU8Spec)
    {rt c tbl curI : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (E : ExprOneCtx M rt c tbl curI m Q) (heof : E.bs.length ≤ E.pos) :
    Func.wp Γ lk_sf_dec_expr_one.body (rt, c, tbl, curI, ()) m Q X := by
  dsimp [lk_sf_dec_expr_one]; unfold Func.wp lk_sf_dec_expr_one_body
  refine sf_wp_call_m hU8 univCurU8Spec_mono ?_ (fun _ _ h => h)
  refine ⟨E.buf, E.bs, E.pos, 0#32, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl,
    E.hpos, E.hfit, by have hm0 := E.hm; dsimp only [ExprOneCtx.Ftbl]; framecalc using hm0,
    fun _ pos1 err1 m1 hpos1 hm1 herr1 _ => ?_⟩
  have he1 : err1 ≠ 0#32 := fun h0 => by have := (herr1.mp h0).2; omega
  unfold sfCursorMem at hm1
  sym => fsteps; ftactic =>
    exact E.hk 0#64 pos1 err1 E.st bagEmpty m1 hpos1 (DecodeModel.PreservesRoots.refl _ _)
      (by rw [bagAdd_empty_left]; dsimp only [ExprOneCtx.Ftbl] at hm1
          unfold sfCursorMem; framecalc using hm1) (fun h => absurd rfl h)

private theorem dec_expr_one_0_3_4_wp {M : DecodeModel} {Γ : Env}
    (hU8 : Γ.Has "lk_sf_cur_u8" univCurU8Spec)
    (hU32 : Γ.Has "lk_sf_cur_u32" univCurU32Spec)
    (hU64 : Γ.Has "lk_sf_cur_u64" univCurU64Spec)
    (hIdx : Γ.Has "lk_sf_dec_idx_list" (univDecIdxListSpec M))
    (hB : DecodeBaseSpecs M Γ)
    {rt c tbl curI : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (E : ExprOneCtx M rt c tbl curI m Q) (hlt : E.pos < E.bs.length)
    (htag : let t := (E.bs[E.pos]'hlt).toBitVec.setWidth 32
      t = 0#32 ∨ t = 3#32 ∨ t = 4#32) :
    Func.wp Γ lk_sf_dec_expr_one.body (rt, c, tbl, curI, ()) m Q X := by
  have hlenN := E.hlenN; have hszN := E.hszN; have hlenL := E.hlenL; have hszL := E.hszL
  have hlenE := E.hlenE; have hszE := E.hszE; have hcurLe := E.hcurLe
  have hfitL := E.hfitL; have hfitE := E.hfitE; have hfitN := E.hfitN
  dsimp [lk_sf_dec_expr_one]; unfold Func.wp lk_sf_dec_expr_one_body
  refine sf_wp_call_m hU8 univCurU8Spec_mono ?_ (fun _ _ h => h)
  refine ⟨E.buf, E.bs, E.pos, 0#32, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl,
    E.hpos, E.hfit, by have hm0 := E.hm; dsimp only [ExprOneCtx.Ftbl]; framecalc using hm0,
    fun tag pos1 err1 m1 hpos1 hm1 herr1 hu8 => ?_⟩
  have he1 : err1 = 0#32 := herr1.mpr ⟨rfl, by omega⟩
  subst he1
  obtain ⟨hpos1Eq, hu8Eq⟩ := hu8 rfl
  have htagEq : tag = (E.bs[E.pos]'hlt).toBitVec.setWidth 32 := by
    have h1 := univDecU8_of_drop hlt; rw [hu8Eq] at h1
    have h2 : tag.toNat = ((E.bs[E.pos]'hlt).toBitVec.setWidth 32).toNat :=
      (Prod.mk.inj (Option.some.inj h1)).1
    exact BitVec.eq_of_toNat_eq h2
  rw [← htagEq] at htag
  unfold sfCursorMem at hm1
  sym => fsteps_nogrp; ftactic =>
    rintro ⟨_Jex, ⟨⟩⟩ ⟨hJex, _⟩; dsimp only [Blocks.get] at hJex
    have hJoinEx (ex : BitVec 64) (posF : Nat) (stF : M.St) (exF : Bag) (mF : Mem 64)
        (hposF : posF ≤ E.bs.length) (hpF : M.PreservesRoots E.st stF E.roots)
        (hmF : (M.inv rt stF (bagAdd exF E.roots) ⋆
          sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 posF) 0#32 E.pad ⋆
          bytes E.buf E.bs ⋆ E.Ftbl) mF)
        (hOk : ex ≠ 0#64 → exF = bagSingle ex ∧
          ∃ eM, univDecExprOne E.nvs E.lvs E.evs (E.bs.drop E.pos) = some (eM, E.bs.drop posF) ∧
            M.denExpr stF ex eM) : _Jex (ex, ()) mF := by
      apply hJex; clear hJex
      by_cases hex0 : ex = 0#64
      · subst hex0; unfold sfCursorMem at hmF
        sym => fsteps; ftactic =>
          exact E.hk 0#64 posF 2#32 stF exF _ hposF hpF
            (by dsimp only [ExprOneCtx.Ftbl] at *; unfold sfCursorMem; framecalc)
            (fun h => absurd rfl h)
      · sym => fsteps; ftactic =>
          refine E.hk ex posF 0#32 stF exF mF hposF hpF
            (by dsimp only [ExprOneCtx.Ftbl] at hmF; framecalc using hmF) fun _ =>
            let ⟨h1, h2⟩ := hOk hex0; ⟨rfl, h1, h2⟩
    clear hJex
    rcases htag with rfl | rfl | rfl
    · -- Tag 0: bvar
      sym => fsteps; ftactic =>
        refine sf_wp_call_m hU64 univCurU64Spec_mono ?_ (fun _ _ h => h)
        refine ⟨E.buf, E.bs, pos1, 0#32, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl, hpos1, E.hfit,
          by unfold sfCursorMem; framecalc using hm1,
          fun bv pos2 err2 m2 hpos2 hm2 herr2 hu64 => ?_⟩
        unfold sfCursorMem at hm2
        by_cases he2 : err2 ≠ 0#32
        · clear hJoinEx
          sym => fsteps; ftactic =>
            exact E.hk 0#64 pos2 err2 E.st bagEmpty m2 hpos2 (DecodeModel.PreservesRoots.refl _ _)
              (by rw [bagAdd_empty_left]; dsimp only [ExprOneCtx.Ftbl] at hm2
                  unfold sfCursorMem; framecalc using hm2) (fun h => absurd rfl h)
        · have he20 : err2 = 0#32 := Classical.not_not.mp he2; subst he20
          obtain ⟨_, hu64Eq⟩ := hu64 rfl
          sym => fsteps; ftactic =>
            refine sf_wp_call_m hB.hNatU64 (lkNatFromU64ObjSpec_mono M) ?_ (fun _ _ h => h)
            refine ⟨E.st, E.roots,
              sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 pos2) 0#32 E.pad ⋆
              bytes E.buf E.bs ⋆ E.Ftbl, by unfold sfCursorMem; framecalc using hm2,
              fun stO exO mO hpO hmO => ?_, fun nv st3 m3 hnvNe hp3 hdenNv hm3 => ?_⟩
            · clear hJoinEx; unfold sfCursorMem at hmO
              sym => fsteps; ftactic =>
                exact E.hk 0#64 pos2 2#32 stO exO _ hpos2 hpO
                  (by dsimp only [ExprOneCtx.Ftbl] at *; unfold sfCursorMem; framecalc)
                  (fun h => absurd rfl h)
            · sym => fsteps; ftactic =>
                refine sf_wp_call_m hB.hExprBvar (lkCtor1ObjSpec_mono M _) ?_ (fun _ _ h => h)
                refine ⟨st3, E.roots, .nat bv.toNat, .expr (.bvar bv.toNat),
                  sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 pos2)
                    0#32 E.pad ⋆ bytes E.buf E.bs ⋆ E.Ftbl, ⟨_, rfl, rfl⟩, hdenNv,
                  by framecalc using hm3,
                  fun stO exO mO hpO hmO => ?_, fun ex st4 m4 hexNe hp4 hdenEx hm4 => ?_⟩
                · have hgo := hJoinEx 0#64 pos2 stO exO mO hpos2 (hp3.trans hpO)
                    (by framecalc using hmO) (fun h => absurd rfl h)
                  clear hJoinEx; sym => fsteps
                · have hdec : univDecExprOne E.nvs E.lvs E.evs (E.bs.drop E.pos) =
                      some (.bvar bv.toNat, E.bs.drop pos2) := by
                    have hltB := M.den_bvar_lt _ _ _ hdenEx
                    dsimp only [univDecExprOne, bind, Option.bind]; rw [hu8Eq]; dsimp only
                    rw [hu64Eq]; dsimp only; rw [ite_eq_left hltB]; rfl
                  have hgo := hJoinEx ex pos2 st4 (bagSingle ex) m4 hpos2 (hp3.trans hp4)
                    (by framecalc using hm4) fun _ => ⟨rfl, .bvar bv.toNat, hdec, hdenEx⟩
                  clear hJoinEx; sym => fsteps
    · -- Tag 3: sort
      sym => fsteps; ftactic =>
        refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
        refine ⟨E.buf, E.bs, pos1, 0#32, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl, hpos1, E.hfit,
          by unfold sfCursorMem; framecalc using hm1,
          fun li32 pos2 err2 m2 hpos2 hm2 herr2 hu32 => ?_⟩
        let li : BitVec 64 := li32.setWidth 64
        have hliNat : li.toNat = li32.toNat := by
          dsimp only [li]; rw [BitVec.toNat_setWidth,
            Nat.mod_eq_of_lt (Nat.lt_trans li32.isLt (by decide))]
        unfold sfCursorMem at hm2
        obtain ⟨Rnl, hm2Nl⟩ : ∃ Rnl, (cell64 (tbl + 24#64) E.nl ⋆ Rnl) m2 := by
          dsimp only [ExprOneCtx.Ftbl] at hm2; unfold lkSfDecTablesMem at hm2
          exact ⟨_, by framecalc using hm2⟩
        by_cases hbad : err2 ≠ 0#32 ∨ E.nl.ule li = true
        · clear hJoinEx
          sym => fsteps_nogrp; ftactic =>
            rintro ⟨_J, ⟨⟩⟩ ⟨hJ, _⟩; dsimp only [Blocks.get] at hJ
            have hFail : _J () m2 := by
              apply hJ; sym => fsteps; ftactic =>
                exact E.hk 0#64 pos2 1#32 E.st bagEmpty _ hpos2
                  (DecodeModel.PreservesRoots.refl _ _)
                  (by rw [bagAdd_empty_left]; dsimp only [ExprOneCtx.Ftbl] at *
                      unfold sfCursorMem; framecalc) (fun h => absurd rfl h)
            clear hJ
            rcases hbad with he2 | hge
            · sym => fsteps
            · by_cases he2 : err2 ≠ 0#32; · sym => fsteps
              have he20 : err2 = 0#32 := Classical.not_not.mp he2; subst he20; sym => fsteps
        · have ⟨he2n, hgen⟩ := not_or.mp hbad
          have he20 : err2 = 0#32 := Classical.not_not.mp he2n; subst he20
          have hgeF : E.nl.ule li = false := Bool.eq_false_iff.mpr hgen
          have hliLt : li.toNat < E.lps.length := by
            have : ¬ E.nl.toNat ≤ li.toNat := by simpa [BitVec.ule, decide_eq_true_eq] using hgeF
            omega
          have ⟨_, hu32Eq⟩ := hu32 rfl
          obtain ⟨Rl, hm2L⟩ := tbl_lvl_cell_at hliLt E.hfitLp (m := m2)
            (by dsimp only [ExprOneCtx.Ftbl] at hm2; framecalc using hm2)
          have hdenL0 := E.htdL.2.1 li.toNat (by omega) hliLt
          have hlPos : 0 < E.roots (E.lps[li.toNat]'hliLt) :=
            E.hsubL _ (bagOfNzList_pos_of_getElem hliLt (M.den_ne_zero E.st _ _ hdenL0))
          obtain ⟨Rchk, hm2Chk⟩ : ∃ Rchk, (cell (t := i32) (c + 24#64) 0#32 ⋆
              cell64 (tbl + 24#64) E.nl ⋆ cell64 (tbl + 16#64) E.lp ⋆
              cell64 (E.lp + li * 8#64) (E.lps[li.toNat]'hliLt) ⋆ Rchk) m2 := by
            have h1 := univ_array64_cell_at hliLt (by omega)
              (R := M.inv rt E.st E.roots ⋆ cell64 c E.buf ⋆
                cell64 (c + 8#64) (BitVec.ofNat 64 E.bs.length) ⋆
                cell64 (c + 16#64) (BitVec.ofNat 64 pos2) ⋆ cell (t := i32) (c + 24#64) 0#32 ⋆
                cell (t := i32) (c + 28#64) E.pad ⋆ bytes E.buf E.bs ⋆
                lkSfDecTablesMem tbl E.np E.nn E.lp E.nl E.ep E.ne ⋆
                array64 E.np E.nps ⋆ array64 E.ep E.eps ⋆ E.R)
              (m := m2) (by dsimp only [ExprOneCtx.Ftbl] at hm2; framecalc using hm2)
            rw [← sfBv64MulEq li 8 (by decide) (by omega)] at h1
            unfold lkSfDecTablesMem at h1; exact ⟨_, by framecalc using h1⟩
          have hKeep2 : ∃ _ : Unit, _ := ⟨(), hm2⟩; clear hm2 hm2L hm2Nl
          sym => fsteps_nogrp; ftactic =>
            rintro ⟨_J0, ⟨⟩⟩ ⟨_, _⟩
            sym => fsteps; ftactic =>
              rcases hKeep2 with ⟨_, hm2⟩; clear hm2Chk
              refine sf_wp_call_m hB.hInc (lkIncObjSpec_mono M) ?_ (fun _ _ h => h)
              refine ⟨rt, E.st, E.roots,
                sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 pos2)
                  0#32 E.pad ⋆ bytes E.buf E.bs ⋆ E.Ftbl, hlPos,
                by unfold sfCursorMem; framecalc using hm2, fun st3 m3 hp3 hm3 => ?_⟩
              obtain ⟨Rl3, hm3L⟩ := tbl_lvl_cell_at hliLt E.hfitLp (m := m3)
                (by dsimp only [ExprOneCtx.Ftbl] at hm3; framecalc using hm3)
              have hKeep3 : ∃ _ : Unit, _ := ⟨(), hm3⟩; clear hm3
              sym => fsteps; ftactic =>
                rcases hKeep3 with ⟨_, hm3⟩; clear hm3L
                refine sf_wp_call_m hB.hExprSort (lkCtor1ObjSpec_mono M _) ?_ (fun _ _ h => h)
                refine ⟨st3, E.roots, .level (E.lvs[li.toNat]'(by omega)),
                  .expr (.sort (E.lvs[li.toNat]'(by omega))),
                  sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 pos2)
                    0#32 E.pad ⋆ bytes E.buf E.bs ⋆ E.Ftbl, ⟨_, rfl, rfl⟩,
                  hp3.1 _ _ hlPos hdenL0, by framecalc using hm3,
                  fun stO exO mO hpO hmO => ?_, fun ex st4 m4 hexNe hp4 hdenEx hm4 => ?_⟩
                · have hgo := hJoinEx 0#64 pos2 stO exO mO hpos2 (hp3.trans hpO)
                    (by framecalc using hmO) (fun h => absurd rfl h)
                  clear hJoinEx; sym => fsteps
                · have hdec : univDecExprOne E.nvs E.lvs E.evs (E.bs.drop E.pos) =
                      some (.sort (E.lvs[li.toNat]'(by omega)), E.bs.drop pos2) := by
                    dsimp only [univDecExprOne, bind, Option.bind]; rw [hu8Eq]; dsimp only
                    rw [hu32Eq]; dsimp only
                    rw [← hliNat]; rw [Array.getElem?_eq_getElem (by omega)]; rfl
                  have hgo := hJoinEx ex pos2 st4 (bagSingle ex) m4 hpos2 (hp3.trans hp4)
                    (by framecalc using hm4) fun _ =>
                    ⟨rfl, .sort (E.lvs[li.toNat]'(by omega)), hdec, hdenEx⟩
                  clear hJoinEx; sym => fsteps
    · -- Tag 4: const
      sym => fsteps; ftactic =>
        refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
        refine ⟨E.buf, E.bs, pos1, 0#32, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl, hpos1, E.hfit,
          by unfold sfCursorMem; framecalc using hm1,
          fun ni32 pos2 err2 m2 hpos2 hm2 herr2 hu32 => ?_⟩
        let ni : BitVec 64 := ni32.setWidth 64
        have hniNat : ni.toNat = ni32.toNat := by
          dsimp only [ni]; rw [BitVec.toNat_setWidth,
            Nat.mod_eq_of_lt (Nat.lt_trans ni32.isLt (by decide))]
        unfold sfCursorMem at hm2
        obtain ⟨Rnn, hm2Nn⟩ : ∃ Rnn, (cell64 (tbl + 8#64) E.nn ⋆ Rnn) m2 := by
          dsimp only [ExprOneCtx.Ftbl] at hm2; unfold lkSfDecTablesMem at hm2
          exact ⟨_, by framecalc using hm2⟩
        by_cases hbad : err2 ≠ 0#32 ∨ E.nn.ule ni = true
        · clear hJoinEx
          sym => fsteps_nogrp; ftactic =>
            rintro ⟨_J, ⟨⟩⟩ ⟨hJ, _⟩; dsimp only [Blocks.get] at hJ
            have hFail : _J () m2 := by
              apply hJ; sym => fsteps; ftactic =>
                exact E.hk 0#64 pos2 1#32 E.st bagEmpty _ hpos2
                  (DecodeModel.PreservesRoots.refl _ _)
                  (by rw [bagAdd_empty_left]; dsimp only [ExprOneCtx.Ftbl] at *
                      unfold sfCursorMem; framecalc) (fun h => absurd rfl h)
            clear hJ
            rcases hbad with he2 | hge
            · sym => fsteps
            · by_cases he2 : err2 ≠ 0#32; · sym => fsteps
              have he20 : err2 = 0#32 := Classical.not_not.mp he2; subst he20; sym => fsteps
        · have ⟨he2n, hgen⟩ := not_or.mp hbad
          have he20 : err2 = 0#32 := Classical.not_not.mp he2n; subst he20
          have hgeF : E.nn.ule ni = false := Bool.eq_false_iff.mpr hgen
          have hniLt : ni.toNat < E.nps.length := by
            have : ¬ E.nn.toNat ≤ ni.toNat := by simpa [BitVec.ule, decide_eq_true_eq] using hgeF
            omega
          have ⟨_, hu32Eq⟩ := hu32 rfl
          obtain ⟨Rlp, hm2Lp⟩ : ∃ Rlp, (cell64 (tbl + 16#64) E.lp ⋆ cell64 (tbl + 24#64) E.nl ⋆
              Rlp) m2 := by
            dsimp only [ExprOneCtx.Ftbl] at hm2; unfold lkSfDecTablesMem at hm2
            exact ⟨_, by framecalc using hm2⟩
          sym => fsteps_nogrp; ftactic =>
            rintro ⟨_J0, ⟨⟩⟩ ⟨_, _⟩
            sym => fsteps; ftactic =>
              refine sf_wp_call_m hIdx (univDecIdxListSpec_mono M) ?_ (fun _ _ h => h)
              refine ⟨LkLevel, LkDecVal.level, LkDecVal.levelList, E.buf, E.bs, pos2, 0#32, E.pad,
                E.st, E.lps, E.lvs, E.roots,
                lkSfDecTablesMem tbl E.np E.nn E.lp E.nl E.ep E.ne ⋆
                  array64 E.np E.nps ⋆ array64 E.ep E.eps ⋆ E.R,
                LkDecScalarVal.levelListNil, LkDecListConsStep.level, hpos2, E.hfit, E.hlenL,
                by omega, E.hfitL, E.htdL, E.hsubL,
                by dsimp only [ExprOneCtx.Ftbl] at hm2; unfold sfCursorMem; framecalc using hm2,
                fun lvsO pos3 err3 st3 ex3 m3 hpos3 hp3 hm3 hlvsOk => ?_⟩
              by_cases hlvs0 : lvsO = 0#64
              · subst hlvs0; clear hJoinEx
                sym => fsteps; ftactic =>
                  exact E.hk 0#64 pos3 err3 st3 ex3 m3 hpos3 hp3 (by framecalc using hm3)
                    (fun h => absurd rfl h)
              · obtain ⟨_, he30, hex3, lsM, hlsDec, hdenLs⟩ := hlvsOk hlvs0
                subst he30; subst hex3
                obtain ⟨Rnm, hm3Nm⟩ := tbl_name_cell_at hniLt E.hfitNp (m := m3)
                  (by framecalc using hm3)
                have hdenN0 := E.htdN.2.1 ni.toNat (by omega) hniLt
                have hnmPosR : 0 < E.roots (E.nps[ni.toNat]'hniLt) :=
                  E.hsubN _ (bagOfNzList_pos_of_getElem hniLt (M.den_ne_zero E.st _ _ hdenN0))
                have hKeep3 : ∃ _ : Unit, _ := ⟨(), hm3⟩; clear hm3
                sym => fsteps; ftactic =>
                  rcases hKeep3 with ⟨_, hm3⟩; clear hm3Nm
                  refine sf_wp_call_m hB.hInc (lkIncObjSpec_mono M) ?_ (fun _ _ h => h)
                  refine ⟨rt, st3, bagAdd (bagSingle lvsO) E.roots,
                    sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 pos3)
                      0#32 E.pad ⋆ bytes E.buf E.bs ⋆ E.Ftbl,
                    bagAdd_pos_right hnmPosR,
                    by dsimp only [ExprOneCtx.Ftbl]; framecalc using hm3,
                    fun st4 m4 hp4 hm4 => ?_⟩
                  obtain ⟨Rnm4, hm4Nm⟩ := tbl_name_cell_at hniLt E.hfitNp (m := m4)
                    (by dsimp only [ExprOneCtx.Ftbl] at hm4; framecalc using hm4)
                  have hp34 : M.PreservesRoots E.st st4 E.roots :=
                    hp3.trans (DecodeModel.PreservesRoots.of_add_right hp4)
                  have hKeep4 : ∃ _ : Unit, _ := ⟨(), hm4⟩; clear hm4
                  sym => fsteps; ftactic =>
                    rcases hKeep4 with ⟨_, hm4⟩; clear hm4Nm
                    refine sf_wp_call_m hB.hExprConst (lkCtor2ObjSpec_mono M _) ?_ (fun _ _ h => h)
                    refine ⟨st4, E.roots, .name (E.nvs[ni.toNat]'(by omega)), .levelList lsM,
                      .expr (.const (E.nvs[ni.toNat]'(by omega)) lsM),
                      sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 pos3)
                        0#32 E.pad ⋆ bytes E.buf E.bs ⋆ E.Ftbl, ⟨_, _, rfl, rfl, rfl⟩,
                      hp4.1 _ _ (bagAdd_pos_right hnmPosR) (hp3.1 _ _ hnmPosR hdenN0),
                      hp4.1 _ _ (bagAdd_pos_left (bagSingle_pos _)) hdenLs,
                      by framecalc using hm4,
                      fun stO exO mO hpO hmO => ?_, fun ex st5 m5 hexNe hp5 hdenEx hm5 => ?_⟩
                    · have hgo := hJoinEx 0#64 pos3 stO exO mO hpos3 (hp34.trans hpO)
                        (by framecalc using hmO) (fun h => absurd rfl h)
                      clear hJoinEx; sym => fsteps
                    · have hdec : univDecExprOne E.nvs E.lvs E.evs (E.bs.drop E.pos) =
                          some (.const (E.nvs[ni.toNat]'(by omega)) lsM, E.bs.drop pos3) := by
                        dsimp only [univDecExprOne, bind, Option.bind]; rw [hu8Eq]; dsimp only
                        rw [hu32Eq]; dsimp only
                        have hniSz : ni.toNat < E.nvs.size := by omega
                        rw [← hniNat, Array.getElem?_eq_getElem hniSz]; dsimp only
                        rw [hlsDec]; rfl
                      have hgo := hJoinEx ex pos3 st5 (bagSingle ex) m5 hpos3 (hp34.trans hp5)
                        (by framecalc using hm5) fun _ =>
                        ⟨rfl, .const (E.nvs[ni.toNat]'(by omega)) lsM, hdec, hdenEx⟩
                      clear hJoinEx; sym => fsteps

private theorem dec_expr_one_5_wp {M : DecodeModel} {Γ : Env}
    (hU8 : Γ.Has "lk_sf_cur_u8" univCurU8Spec)
    (hU32 : Γ.Has "lk_sf_cur_u32" univCurU32Spec)
    (hB : DecodeBaseSpecs M Γ)
    {rt c tbl curI : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (E : ExprOneCtx M rt c tbl curI m Q) (hlt : E.pos < E.bs.length)
    (htag : (E.bs[E.pos]'hlt).toBitVec.setWidth 32 = 5#32) :
    Func.wp Γ lk_sf_dec_expr_one.body (rt, c, tbl, curI, ()) m Q X := by
  have hlenE := E.hlenE; have hszE := E.hszE; have hcurLe := E.hcurLe; have hfitE := E.hfitE
  dsimp [lk_sf_dec_expr_one]; unfold Func.wp lk_sf_dec_expr_one_body
  refine sf_wp_call_m hU8 univCurU8Spec_mono ?_ (fun _ _ h => h)
  refine ⟨E.buf, E.bs, E.pos, 0#32, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl,
    E.hpos, E.hfit, by have hm0 := E.hm; dsimp only [ExprOneCtx.Ftbl]; framecalc using hm0,
    fun tag pos1 err1 m1 hpos1 hm1 herr1 hu8 => ?_⟩
  have he1 : err1 = 0#32 := herr1.mpr ⟨rfl, by omega⟩
  subst he1
  obtain ⟨_, hu8Eq⟩ := hu8 rfl
  have htagEq : tag = 5#32 := by
    have h1 := univDecU8_of_drop hlt; rw [hu8Eq] at h1
    rw [← htag]; exact BitVec.eq_of_toNat_eq (Prod.mk.inj (Option.some.inj h1)).1
  subst htagEq
  unfold sfCursorMem at hm1
  sym => fsteps_nogrp; ftactic =>
    rintro ⟨_Jex, ⟨⟩⟩ ⟨hJex, _⟩; dsimp only [Blocks.get] at hJex
    have hJoinEx (ex : BitVec 64) (posF : Nat) (stF : M.St) (exF : Bag) (mF : Mem 64)
        (hposF : posF ≤ E.bs.length) (hpF : M.PreservesRoots E.st stF E.roots)
        (hmF : (M.inv rt stF (bagAdd exF E.roots) ⋆
          sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 posF) 0#32 E.pad ⋆
          bytes E.buf E.bs ⋆ E.Ftbl) mF)
        (hOk : ex ≠ 0#64 → exF = bagSingle ex ∧
          ∃ eM, univDecExprOne E.nvs E.lvs E.evs (E.bs.drop E.pos) = some (eM, E.bs.drop posF) ∧
            M.denExpr stF ex eM) : _Jex (ex, ()) mF := by
      apply hJex; clear hJex
      by_cases hex0 : ex = 0#64
      · subst hex0; unfold sfCursorMem at hmF
        sym => fsteps; ftactic =>
          exact E.hk 0#64 posF 2#32 stF exF _ hposF hpF
            (by dsimp only [ExprOneCtx.Ftbl] at *; unfold sfCursorMem; framecalc)
            (fun h => absurd rfl h)
      · sym => fsteps; ftactic =>
          refine E.hk ex posF 0#32 stF exF mF hposF hpF
            (by dsimp only [ExprOneCtx.Ftbl] at hmF; framecalc using hmF) fun _ =>
            let ⟨h1, h2⟩ := hOk hex0; ⟨rfl, h1, h2⟩
    clear hJex
    -- Tag 5: app
    sym => fsteps; ftactic =>
      refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
      refine ⟨E.buf, E.bs, pos1, 0#32, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl, hpos1, E.hfit,
        by unfold sfCursorMem; framecalc using hm1,
        fun fi32 pos2 err2 m2 hpos2 hm2 herr2 hu1 => ?_⟩
      sym => fsteps; ftactic =>
        refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
        refine ⟨E.buf, E.bs, pos2, err2, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl, hpos2, E.hfit,
          hm2, fun ai32 pos3 err3 m3 hpos3 hm3 herr3 hu2 => ?_⟩
        let fi : BitVec 64 := fi32.setWidth 64
        let ai : BitVec 64 := ai32.setWidth 64
        have hfiNat : fi.toNat = fi32.toNat := by
          dsimp only [fi]; rw [BitVec.toNat_setWidth,
            Nat.mod_eq_of_lt (Nat.lt_trans fi32.isLt (by decide))]
        have haiNat : ai.toNat = ai32.toNat := by
          dsimp only [ai]; rw [BitVec.toNat_setWidth,
            Nat.mod_eq_of_lt (Nat.lt_trans ai32.isLt (by decide))]
        unfold sfCursorMem at hm3
        obtain ⟨Rchk3, hm3Chk⟩ : ∃ Rchk3, (cell (t := i32) (c + 24#64) err3 ⋆ Rchk3) m3 :=
          ⟨_, by framecalc using hm3⟩
        have hKeep3 : ∃ _ : Unit, _ := ⟨(), hm3⟩; clear hm3
        by_cases hbad : err3 ≠ 0#32 ∨ curI.ule fi = true ∨ curI.ule ai = true
        · clear hJoinEx
          sym => fsteps_nogrp; ftactic =>
            rintro ⟨_J, ⟨⟩⟩ ⟨hJ, _⟩; dsimp only [Blocks.get] at hJ
            have hFail : _J () m3 := by
              rcases hKeep3 with ⟨_, hm3⟩; clear hm3Chk
              apply hJ; sym => fsteps; ftactic =>
                exact E.hk 0#64 pos3 1#32 E.st bagEmpty _ hpos3
                  (DecodeModel.PreservesRoots.refl _ _)
                  (by rw [bagAdd_empty_left]; dsimp only [ExprOneCtx.Ftbl] at *
                      unfold sfCursorMem; framecalc) (fun h => absurd rfl h)
            clear hJ hKeep3
            rcases hbad with he3 | h1 | h2
            · sym => fsteps
            · by_cases he3 : err3 ≠ 0#32; · sym => fsteps
              have he30 : err3 = 0#32 := Classical.not_not.mp he3; subst he30; sym => fsteps
            · by_cases he3 : err3 ≠ 0#32; · sym => fsteps
              have he30 : err3 = 0#32 := Classical.not_not.mp he3; subst he30
              by_cases h1 : curI.ule fi = true; · sym => fsteps
              have h1f : curI.ule fi = false := Bool.eq_false_iff.mpr h1; sym => fsteps
        · have ⟨he3n, hrest⟩ := not_or.mp hbad
          have ⟨h1n, h2n⟩ := not_or.mp hrest
          have he30 : err3 = 0#32 := Classical.not_not.mp he3n; subst he30
          have h1f : curI.ule fi = false := Bool.eq_false_iff.mpr h1n
          have h2f : curI.ule ai = false := Bool.eq_false_iff.mpr h2n
          have ⟨he20, _⟩ := herr3.mp rfl
          have ⟨_, hu1Eq⟩ := hu1 he20
          have ⟨_, hu2Eq⟩ := hu2 rfl
          have hfiLtC : fi.toNat < curI.toNat := by
            have : ¬ curI.toNat ≤ fi.toNat := by simpa [BitVec.ule, decide_eq_true_eq] using h1f
            omega
          have haiLtC : ai.toNat < curI.toNat := by
            have : ¬ curI.toNat ≤ ai.toNat := by simpa [BitVec.ule, decide_eq_true_eq] using h2f
            omega
          have hfiLt : fi.toNat < E.eps.length := by omega
          have haiLt : ai.toNat < E.eps.length := by omega
          have hdenF0 := E.htdE.2.1 fi.toNat (by omega) hfiLt
          have hdenA0 := E.htdE.2.1 ai.toNat (by omega) haiLt
          have hfPos : 0 < E.roots (E.eps[fi.toNat]'hfiLt) :=
            E.hsubE _ (bagOfNzList_pos_of_getElem hfiLt (M.den_ne_zero E.st _ _ hdenF0))
          have haPos : 0 < E.roots (E.eps[ai.toNat]'haiLt) :=
            E.hsubE _ (bagOfNzList_pos_of_getElem haiLt (M.den_ne_zero E.st _ _ hdenA0))
          rcases hKeep3 with ⟨_, hm3⟩; clear hm3Chk
          obtain ⟨Rf3, hmf3⟩ : ∃ Rf3, (cell (t := i32) (c + 24#64) 0#32 ⋆
              cell64 (tbl + 32#64) E.ep ⋆
              cell64 (E.ep + fi * 8#64) (E.eps[fi.toNat]'hfiLt) ⋆ Rf3) m3 := by
            have h1 := univ_array64_cell_at hfiLt (by omega)
              (R := M.inv rt E.st E.roots ⋆ cell64 c E.buf ⋆
                cell64 (c + 8#64) (BitVec.ofNat 64 E.bs.length) ⋆
                cell64 (c + 16#64) (BitVec.ofNat 64 pos3) ⋆ cell (t := i32) (c + 24#64) 0#32 ⋆
                cell (t := i32) (c + 28#64) E.pad ⋆ bytes E.buf E.bs ⋆
                lkSfDecTablesMem tbl E.np E.nn E.lp E.nl E.ep E.ne ⋆
                array64 E.np E.nps ⋆ array64 E.lp E.lps ⋆ E.R)
              (m := m3) (by dsimp only [ExprOneCtx.Ftbl] at hm3; framecalc using hm3)
            rw [← sfBv64MulEq fi 8 (by decide) (by omega)] at h1
            unfold lkSfDecTablesMem at h1; exact ⟨_, by framecalc using h1⟩
          have hKeep3b : ∃ _ : Unit, _ := ⟨(), hm3⟩; clear hm3
          sym => fsteps_nogrp; ftactic =>
            rintro ⟨_J0, ⟨⟩⟩ ⟨_, _⟩
            sym => fsteps; ftactic =>
              rcases hKeep3b with ⟨_, hm3⟩; clear hmf3
              refine sf_wp_call_m hB.hInc (lkIncObjSpec_mono M) ?_ (fun _ _ h => h)
              refine ⟨rt, E.st, E.roots,
                sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 pos3)
                  0#32 E.pad ⋆ bytes E.buf E.bs ⋆ E.Ftbl, hfPos,
                by unfold sfCursorMem; framecalc using hm3, fun st4 m4 hp4 hm4 => ?_⟩
              obtain ⟨Ra4, hma4⟩ := tbl_expr_cell_at haiLt E.hfitEp (m := m4)
                (by dsimp only [ExprOneCtx.Ftbl] at hm4; framecalc using hm4)
              have hKeep4 : ∃ _ : Unit, _ := ⟨(), hm4⟩; clear hm4
              sym => fsteps; ftactic =>
                rcases hKeep4 with ⟨_, hm4⟩; clear hma4
                refine sf_wp_call_m hB.hInc (lkIncObjSpec_mono M) ?_ (fun _ _ h => h)
                refine ⟨rt, st4, bagAdd (bagSingle (E.eps[fi.toNat]'hfiLt)) E.roots,
                  sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 pos3)
                    0#32 E.pad ⋆ bytes E.buf E.bs ⋆ E.Ftbl, bagAdd_pos_right haPos,
                  by framecalc using hm4, fun st5 m5 hp5 hm5 => ?_⟩
                have hp45 : M.PreservesRoots E.st st5 E.roots :=
                  hp4.trans (DecodeModel.PreservesRoots.of_add_right hp5)
                have hbagSwap : bagAdd (bagSingle (E.eps[ai.toNat]'haiLt))
                    (bagAdd (bagSingle (E.eps[fi.toNat]'hfiLt)) E.roots) =
                    bagAdd (bagSingle (E.eps[fi.toNat]'hfiLt))
                      (bagAdd (bagSingle (E.eps[ai.toNat]'haiLt)) E.roots) := by
                  funext q; dsimp only [bagAdd]; omega
                dsimp only [Arg.val] at hm5; rw [hbagSwap] at hm5
                obtain ⟨Rf5, hmf5⟩ := tbl_expr_cell_at hfiLt E.hfitEp (m := m5)
                  (by dsimp only [ExprOneCtx.Ftbl] at hm5; framecalc using hm5)
                obtain ⟨Ra5, hma5⟩ := tbl_expr_cell_at haiLt E.hfitEp (m := m5)
                  (by dsimp only [ExprOneCtx.Ftbl] at hm5; framecalc using hm5)
                have hKeepA5 : ∃ _ : Unit, _ := ⟨(), hma5⟩
                have hKeep5 : ∃ _ : Unit, _ := ⟨(), hm5⟩
                clear hm5 hma5; sym => fsteps; ftactic =>
                  clear hmf5; rcases hKeepA5 with ⟨_, hma5⟩
                  sym => fsteps; ftactic =>
                  rcases hKeep5 with ⟨_, hm5⟩; clear hma5
                  refine sf_wp_call_m hB.hExprApp (lkCtor2ObjSpec_mono M _) ?_ (fun _ _ h => h)
                  refine ⟨st5, E.roots, .expr (E.evs[fi.toNat]'(by omega)),
                    .expr (E.evs[ai.toNat]'(by omega)),
                    .expr (.app (E.evs[fi.toNat]'(by omega)) (E.evs[ai.toNat]'(by omega))),
                    sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 pos3)
                      0#32 E.pad ⋆ bytes E.buf E.bs ⋆ E.Ftbl, ⟨_, _, rfl, rfl, rfl⟩,
                    hp5.1 _ _ (bagAdd_pos_left (bagSingle_pos _)) (hp4.1 _ _ hfPos hdenF0),
                    hp5.1 _ _ (bagAdd_pos_right haPos) (hp4.1 _ _ haPos hdenA0),
                    by framecalc using hm5,
                    fun stO exO mO hpO hmO => ?_, fun ex st6 m6 hexNe hp6 hdenEx hm6 => ?_⟩
                  · have hgo := hJoinEx 0#64 pos3 stO exO mO hpos3 (hp45.trans hpO)
                      (by framecalc using hmO) (fun h => absurd rfl h)
                    clear hJoinEx; sym => fsteps
                  · have hdec : univDecExprOne E.nvs E.lvs E.evs (E.bs.drop E.pos) =
                        some (.app (E.evs[fi.toNat]'(by omega)) (E.evs[ai.toNat]'(by omega)),
                          E.bs.drop pos3) := by
                      dsimp only [univDecExprOne, bind, Option.bind]; rw [hu8Eq]; dsimp only
                      rw [hu1Eq]; dsimp only; rw [hu2Eq]; dsimp only
                      have hfiSz : fi.toNat < E.evs.size := by omega
                      have haiSz : ai.toNat < E.evs.size := by omega
                      rw [← hfiNat, ← haiNat, Array.getElem?_eq_getElem hfiSz]
                      dsimp only; rw [Array.getElem?_eq_getElem haiSz]; rfl
                    have hgo := hJoinEx ex pos3 st6 (bagSingle ex) m6 hpos3 (hp45.trans hp6)
                      (by framecalc using hm6) fun _ =>
                      ⟨rfl, .app (E.evs[fi.toNat]'(by omega)) (E.evs[ai.toNat]'(by omega)),
                        hdec, hdenEx⟩
                    clear hJoinEx; sym => fsteps

private theorem dec_expr_one_6_wp {M : DecodeModel} {Γ : Env}
    (hU8 : Γ.Has "lk_sf_cur_u8" univCurU8Spec)
    (hU32 : Γ.Has "lk_sf_cur_u32" univCurU32Spec)
    (hB : DecodeBaseSpecs M Γ)
    {rt c tbl curI : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (E : ExprOneCtx M rt c tbl curI m Q) (hlt : E.pos < E.bs.length)
    (htag : (E.bs[E.pos]'hlt).toBitVec.setWidth 32 = 6#32) :
    Func.wp Γ lk_sf_dec_expr_one.body (rt, c, tbl, curI, ()) m Q X := by
  have hlenN := E.hlenN; have hszN := E.hszN; have hlenE := E.hlenE
  have hszE := E.hszE; have hcurLe := E.hcurLe
  dsimp [lk_sf_dec_expr_one]; unfold Func.wp lk_sf_dec_expr_one_body
  refine sf_wp_call_m hU8 univCurU8Spec_mono ?_ (fun _ _ h => h)
  refine ⟨E.buf, E.bs, E.pos, 0#32, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl,
    E.hpos, E.hfit, by have hm0 := E.hm; dsimp only [ExprOneCtx.Ftbl]; framecalc using hm0,
    fun tag pos1 err1 m1 hpos1 hm1 herr1 hu8 => ?_⟩
  have he1 : err1 = 0#32 := herr1.mpr ⟨rfl, by omega⟩
  subst he1
  obtain ⟨hpos1Eq, hu8Eq⟩ := hu8 rfl
  have htagEq : tag = (E.bs[E.pos]'hlt).toBitVec.setWidth 32 := by
    have h1 := univDecU8_of_drop hlt; rw [hu8Eq] at h1
    exact BitVec.eq_of_toNat_eq (Prod.mk.inj (Option.some.inj h1)).1
  rw [← htagEq] at htag; subst htag
  unfold sfCursorMem at hm1
  sym => fsteps_nogrp; ftactic =>
    rintro ⟨_Jex, ⟨⟩⟩ ⟨hJex, _⟩; dsimp only [Blocks.get] at hJex
    have hJoinEx (ex : BitVec 64) (posF : Nat) (stF : M.St) (exF : Bag) (mF : Mem 64)
        (hposF : posF ≤ E.bs.length) (hpF : M.PreservesRoots E.st stF E.roots)
        (hmF : (M.inv rt stF (bagAdd exF E.roots) ⋆
          sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 posF) 0#32 E.pad ⋆
          bytes E.buf E.bs ⋆ E.Ftbl) mF)
        (hOk : ex ≠ 0#64 → exF = bagSingle ex ∧
          ∃ eM, univDecExprOne E.nvs E.lvs E.evs (E.bs.drop E.pos) = some (eM, E.bs.drop posF) ∧
            M.denExpr stF ex eM) : _Jex (ex, ()) mF := by
      apply hJex; clear hJex
      by_cases hex0 : ex = 0#64
      · subst hex0; unfold sfCursorMem at hmF
        sym => fsteps; ftactic =>
          exact E.hk 0#64 posF 2#32 stF exF _ hposF hpF
            (by dsimp only [ExprOneCtx.Ftbl] at *; unfold sfCursorMem; framecalc)
            (fun h => absurd rfl h)
      · sym => fsteps; ftactic =>
          refine E.hk ex posF 0#32 stF exF mF hposF hpF
            (by dsimp only [ExprOneCtx.Ftbl] at hmF; framecalc using hmF) fun _ =>
            let ⟨h1, h2⟩ := hOk hex0; ⟨rfl, h1, h2⟩
    clear hJex
    -- Tag 6: lam
    sym => fsteps; ftactic =>
        refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
        refine ⟨E.buf, E.bs, pos1, 0#32, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl, hpos1, E.hfit,
          by unfold sfCursorMem; framecalc using hm1,
          fun ni32 pos2 err2 m2 hpos2 hm2 herr2 hu1 => ?_⟩
        sym => fsteps; ftactic =>
          refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
          refine ⟨E.buf, E.bs, pos2, err2, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl, hpos2, E.hfit,
            hm2, fun ti32 pos3 err3 m3 hpos3 hm3 herr3 hu2 => ?_⟩
          sym => fsteps; ftactic =>
            refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
            refine ⟨E.buf, E.bs, pos3, err3, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl, hpos3, E.hfit,
              hm3, fun bi32 pos4 err4 m4 hpos4 hm4 herr4 hu3 => ?_⟩
            sym => fsteps; ftactic =>
              refine sf_wp_call_m hU8 univCurU8Spec_mono ?_ (fun _ _ h => h)
              refine ⟨E.buf, E.bs, pos4, err4, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl, hpos4, E.hfit,
                hm4, fun binfo pos5 err5 m5 hpos5 hm5 herr5 hu4 => ?_⟩
              let ni : BitVec 64 := ni32.setWidth 64
              let ti : BitVec 64 := ti32.setWidth 64
              let be : BitVec 64 := bi32.setWidth 64
              have hniNat : ni.toNat = ni32.toNat := by
                dsimp only [ni]; rw [BitVec.toNat_setWidth,
                  Nat.mod_eq_of_lt (Nat.lt_trans ni32.isLt (by decide))]
              have htiNat : ti.toNat = ti32.toNat := by
                dsimp only [ti]; rw [BitVec.toNat_setWidth,
                  Nat.mod_eq_of_lt (Nat.lt_trans ti32.isLt (by decide))]
              have hbeNat : be.toNat = bi32.toNat := by
                dsimp only [be]; rw [BitVec.toNat_setWidth,
                  Nat.mod_eq_of_lt (Nat.lt_trans bi32.isLt (by decide))]
              unfold sfCursorMem at hm5
              obtain ⟨Rnn, hm5Nn⟩ : ∃ Rnn, (cell (t := i32) (c + 24#64) err5 ⋆
                  cell64 (tbl + 8#64) E.nn ⋆ Rnn) m5 := by
                dsimp only [ExprOneCtx.Ftbl] at hm5; unfold lkSfDecTablesMem at hm5
                exact ⟨_, by framecalc using hm5⟩
              have hKeep5 : ∃ _ : Unit, _ := ⟨(), hm5⟩; clear hm5
              by_cases hbad : err5 ≠ 0#32 ∨ E.nn.ule ni = true ∨ curI.ule ti = true ∨
                  curI.ule be = true
              · clear hJoinEx
                sym => fsteps_nogrp; ftactic =>
                  rintro ⟨_J, ⟨⟩⟩ ⟨hJ, _⟩; dsimp only [Blocks.get] at hJ
                  have hFail : _J () m5 := by
                    rcases hKeep5 with ⟨_, hm5⟩; clear hm5Nn
                    apply hJ; sym => fsteps; ftactic =>
                      exact E.hk 0#64 pos5 1#32 E.st bagEmpty _ hpos5
                        (DecodeModel.PreservesRoots.refl _ _)
                        (by rw [bagAdd_empty_left]; dsimp only [ExprOneCtx.Ftbl] at *
                            unfold sfCursorMem; framecalc) (fun h => absurd rfl h)
                  clear hJ hKeep5
                  rcases hbad with he5 | h1 | h2 | h3
                  · sym => fsteps
                  · by_cases he5 : err5 ≠ 0#32; · sym => fsteps
                    have he50 : err5 = 0#32 := Classical.not_not.mp he5; subst he50; sym => fsteps
                  · by_cases he5 : err5 ≠ 0#32; · sym => fsteps
                    have he50 : err5 = 0#32 := Classical.not_not.mp he5; subst he50
                    by_cases h1 : E.nn.ule ni = true; · sym => fsteps
                    have h1f : E.nn.ule ni = false := Bool.eq_false_iff.mpr h1; sym => fsteps
                  · by_cases he5 : err5 ≠ 0#32; · sym => fsteps
                    have he50 : err5 = 0#32 := Classical.not_not.mp he5; subst he50
                    by_cases h1 : E.nn.ule ni = true; · sym => fsteps
                    have h1f : E.nn.ule ni = false := Bool.eq_false_iff.mpr h1
                    by_cases h2 : curI.ule ti = true; · sym => fsteps
                    have h2f : curI.ule ti = false := Bool.eq_false_iff.mpr h2; sym => fsteps
              · have ⟨he5n, hr1⟩ := not_or.mp hbad
                have ⟨h1n, hr2⟩ := not_or.mp hr1
                have ⟨h2n, h3n⟩ := not_or.mp hr2
                have he50 : err5 = 0#32 := Classical.not_not.mp he5n; subst he50
                have h1f : E.nn.ule ni = false := Bool.eq_false_iff.mpr h1n
                have h2f : curI.ule ti = false := Bool.eq_false_iff.mpr h2n
                have h3f : curI.ule be = false := Bool.eq_false_iff.mpr h3n
                have ⟨he40, _⟩ := herr5.mp rfl
                have ⟨he30, _⟩ := herr4.mp he40
                have ⟨he20, _⟩ := herr3.mp he30
                have ⟨_, hu1Eq⟩ := hu1 he20; have ⟨_, hu2Eq⟩ := hu2 he30
                have ⟨_, hu3Eq⟩ := hu3 he40; have ⟨_, hu4Eq⟩ := hu4 rfl
                have hniLt : ni.toNat < E.nps.length := by
                  have : ¬ E.nn.toNat ≤ ni.toNat := by
                    simpa [BitVec.ule, decide_eq_true_eq] using h1f
                  omega
                have htiLtC : ti.toNat < curI.toNat := by
                  have : ¬ curI.toNat ≤ ti.toNat := by
                    simpa [BitVec.ule, decide_eq_true_eq] using h2f
                  omega
                have hbeLtC : be.toNat < curI.toNat := by
                  have : ¬ curI.toNat ≤ be.toNat := by
                    simpa [BitVec.ule, decide_eq_true_eq] using h3f
                  omega
                have htiLt : ti.toNat < E.eps.length := by omega
                have hbeLt : be.toNat < E.eps.length := by omega
                have hdenN0 := E.htdN.2.1 ni.toNat (by omega) hniLt
                have hdenT0 := E.htdE.2.1 ti.toNat (by omega) htiLt
                have hdenB0 := E.htdE.2.1 be.toNat (by omega) hbeLt
                have hnPos : 0 < E.roots (E.nps[ni.toNat]'hniLt) :=
                  E.hsubN _ (bagOfNzList_pos_of_getElem hniLt (M.den_ne_zero E.st _ _ hdenN0))
                have htPos : 0 < E.roots (E.eps[ti.toNat]'htiLt) :=
                  E.hsubE _ (bagOfNzList_pos_of_getElem htiLt (M.den_ne_zero E.st _ _ hdenT0))
                have hbPos : 0 < E.roots (E.eps[be.toNat]'hbeLt) :=
                  E.hsubE _ (bagOfNzList_pos_of_getElem hbeLt (M.den_ne_zero E.st _ _ hdenB0))
                rcases hKeep5 with ⟨_, hm5⟩; clear hm5Nn
                obtain ⟨Rn5, hmn5⟩ := tbl_chk_name_cell_at hniLt E.hfitNp (m := m5)
                  (by dsimp only [ExprOneCtx.Ftbl] at hm5; framecalc using hm5)
                have hKeep5b : ∃ _ : Unit, _ := ⟨(), hm5⟩; clear hm5
                sym => fsteps_nogrp; ftactic =>
                  rintro ⟨_J0, ⟨⟩⟩ ⟨_, _⟩
                  sym => fsteps; ftactic =>
                    rcases hKeep5b with ⟨_, hm5⟩; clear hmn5
                    refine sf_wp_call_m hB.hInc (lkIncObjSpec_mono M) ?_ (fun _ _ h => h)
                    refine ⟨rt, E.st, E.roots,
                      sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 pos5)
                        0#32 E.pad ⋆ bytes E.buf E.bs ⋆ E.Ftbl, hnPos,
                      by unfold sfCursorMem; framecalc using hm5, fun st6 m6 hp6 hm6 => ?_⟩
                    obtain ⟨Rt6, hmt6⟩ := tbl_expr_cell_at htiLt E.hfitEp (m := m6)
                      (by dsimp only [ExprOneCtx.Ftbl] at hm6; framecalc using hm6)
                    have hKeep6 : ∃ _ : Unit, _ := ⟨(), hm6⟩; clear hm6
                    sym => fsteps; ftactic =>
                      rcases hKeep6 with ⟨_, hm6⟩; clear hmt6
                      refine sf_wp_call_m hB.hInc (lkIncObjSpec_mono M) ?_ (fun _ _ h => h)
                      refine ⟨rt, st6, bagAdd (bagSingle (E.nps[ni.toNat]'hniLt)) E.roots,
                        sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 pos5)
                          0#32 E.pad ⋆ bytes E.buf E.bs ⋆ E.Ftbl, bagAdd_pos_right htPos,
                        by framecalc using hm6, fun st7 m7 hp7 hm7 => ?_⟩
                      obtain ⟨Rb7, hmb7⟩ := tbl_expr_cell_at hbeLt E.hfitEp (m := m7)
                        (by dsimp only [ExprOneCtx.Ftbl] at hm7; framecalc using hm7)
                      have hKeep7 : ∃ _ : Unit, _ := ⟨(), hm7⟩; clear hm7
                      sym => fsteps; ftactic =>
                        rcases hKeep7 with ⟨_, hm7⟩; clear hmb7
                        refine sf_wp_call_m hB.hInc (lkIncObjSpec_mono M) ?_ (fun _ _ h => h)
                        refine ⟨rt, st7, bagAdd (bagSingle (E.eps[ti.toNat]'htiLt))
                            (bagAdd (bagSingle (E.nps[ni.toNat]'hniLt)) E.roots),
                          sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 pos5)
                            0#32 E.pad ⋆ bytes E.buf E.bs ⋆ E.Ftbl,
                          bagAdd_pos_right (bagAdd_pos_right hbPos),
                          by framecalc using hm7, fun st8 m8 hp8 hm8 => ?_⟩
                        have hp68 : M.PreservesRoots E.st st8 E.roots :=
                          (hp6.trans (DecodeModel.PreservesRoots.of_add_right hp7)).trans
                            (DecodeModel.PreservesRoots.of_add_right
                              (DecodeModel.PreservesRoots.of_add_right hp8))
                        have hbag3 : bagAdd (bagSingle (E.eps[be.toNat]'hbeLt))
                            (bagAdd (bagSingle (E.eps[ti.toNat]'htiLt))
                              (bagAdd (bagSingle (E.nps[ni.toNat]'hniLt)) E.roots)) =
                            bagAdd (bagSingle (E.nps[ni.toNat]'hniLt))
                              (bagAdd (bagSingle (E.eps[ti.toNat]'htiLt))
                                (bagAdd (bagSingle (E.eps[be.toNat]'hbeLt)) E.roots)) := by
                          funext q; dsimp only [bagAdd]; omega
                        dsimp only [Arg.val] at hm8; rw [hbag3] at hm8
                        obtain ⟨Rn8, hmn8⟩ := tbl_name_cell_at hniLt E.hfitNp (m := m8)
                          (by dsimp only [ExprOneCtx.Ftbl] at hm8; framecalc using hm8)
                        obtain ⟨Rt8, hmt8⟩ := tbl_expr_cell_at htiLt E.hfitEp (m := m8)
                          (by dsimp only [ExprOneCtx.Ftbl] at hm8; framecalc using hm8)
                        obtain ⟨Rb8, hmb8⟩ := tbl_expr_cell_at hbeLt E.hfitEp (m := m8)
                          (by dsimp only [ExprOneCtx.Ftbl] at hm8; framecalc using hm8)
                        have hKeepT8 : ∃ _ : Unit, _ := ⟨(), hmt8⟩
                        have hKeepB8 : ∃ _ : Unit, _ := ⟨(), hmb8⟩
                        have hKeep8 : ∃ _ : Unit, _ := ⟨(), hm8⟩
                        clear hm8 hmt8 hmb8
                        sym => fsteps; ftactic =>
                          clear hmn8; rcases hKeepT8 with ⟨_, hmt8⟩
                          sym => fsteps; ftactic =>
                          clear hmt8; rcases hKeepB8 with ⟨_, hmb8⟩
                          sym => fsteps; ftactic =>
                          rcases hKeep8 with ⟨_, hm8⟩; clear hmb8
                          refine sf_wp_call_m hB.hExprLam (lkCtor3U32ObjSpec_mono M _) ?_
                            (fun _ _ h => h)
                          refine ⟨st8, E.roots, .name (E.nvs[ni.toNat]'(by omega)),
                            .expr (E.evs[ti.toNat]'(by omega)), .expr (E.evs[be.toNat]'(by omega)),
                            .expr (.lam (E.nvs[ni.toNat]'(by omega)) (E.evs[ti.toNat]'(by omega))
                              (E.evs[be.toNat]'(by omega)) (univDecBinderInfo (binfo.toNat % 4))),
                            sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 pos5)
                              0#32 E.pad ⋆ bytes E.buf E.bs ⋆ E.Ftbl,
                            ⟨_, _, _, rfl, rfl, rfl, rfl⟩,
                            hp8.1 _ _ (bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _)))
                              (hp7.1 _ _ (bagAdd_pos_left (bagSingle_pos _))
                                (hp6.1 _ _ hnPos hdenN0)),
                            hp8.1 _ _ (bagAdd_pos_left (bagSingle_pos _))
                              (hp7.1 _ _ (bagAdd_pos_right htPos) (hp6.1 _ _ htPos hdenT0)),
                            hp8.1 _ _ (bagAdd_pos_right (bagAdd_pos_right hbPos))
                              (hp7.1 _ _ (bagAdd_pos_right hbPos) (hp6.1 _ _ hbPos hdenB0)),
                            by framecalc using hm8,
                            fun stO exO mO hpO hmO => ?_, fun ex st9 m9 hexNe hp9 hdenEx hm9 => ?_⟩
                          · have hgo := hJoinEx 0#64 pos5 stO exO mO hpos5 (hp68.trans hpO)
                              (by framecalc using hmO) (fun h => absurd rfl h)
                            clear hJoinEx; sym => fsteps
                          · have hdec : univDecExprOne E.nvs E.lvs E.evs (E.bs.drop E.pos) =
                                some (.lam (E.nvs[ni.toNat]'(by omega))
                                  (E.evs[ti.toNat]'(by omega)) (E.evs[be.toNat]'(by omega))
                                  (univDecBinderInfo (binfo.toNat % 4)), E.bs.drop pos5) := by
                              dsimp only [univDecExprOne, bind, Option.bind]; rw [hu8Eq]; dsimp only
                              rw [hu1Eq]; dsimp only; rw [hu2Eq]; dsimp only
                              rw [hu3Eq]; dsimp only; rw [hu4Eq]; dsimp only
                              have hniSz : ni.toNat < E.nvs.size := by omega
                              have htiSz : ti.toNat < E.evs.size := by omega
                              have hbeSz : be.toNat < E.evs.size := by omega
                              rw [← hniNat, ← htiNat, ← hbeNat, Array.getElem?_eq_getElem hniSz]
                              dsimp only; rw [Array.getElem?_eq_getElem htiSz]; dsimp only
                              rw [Array.getElem?_eq_getElem hbeSz]; rfl
                            have hgo := hJoinEx ex pos5 st9 (bagSingle ex) m9 hpos5 (hp68.trans hp9)
                              (by framecalc using hm9) fun _ => ⟨rfl, _, hdec, hdenEx⟩
                            clear hJoinEx; sym => fsteps

private theorem dec_expr_one_7_wp {M : DecodeModel} {Γ : Env}
    (hU8 : Γ.Has "lk_sf_cur_u8" univCurU8Spec)
    (hU32 : Γ.Has "lk_sf_cur_u32" univCurU32Spec)
    (hB : DecodeBaseSpecs M Γ)
    {rt c tbl curI : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (E : ExprOneCtx M rt c tbl curI m Q) (hlt : E.pos < E.bs.length)
    (htag : (E.bs[E.pos]'hlt).toBitVec.setWidth 32 = 7#32) :
    Func.wp Γ lk_sf_dec_expr_one.body (rt, c, tbl, curI, ()) m Q X := by
  have hlenN := E.hlenN; have hszN := E.hszN; have hlenE := E.hlenE
  have hszE := E.hszE; have hcurLe := E.hcurLe
  dsimp [lk_sf_dec_expr_one]; unfold Func.wp lk_sf_dec_expr_one_body
  refine sf_wp_call_m hU8 univCurU8Spec_mono ?_ (fun _ _ h => h)
  refine ⟨E.buf, E.bs, E.pos, 0#32, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl,
    E.hpos, E.hfit, by have hm0 := E.hm; dsimp only [ExprOneCtx.Ftbl]; framecalc using hm0,
    fun tag pos1 err1 m1 hpos1 hm1 herr1 hu8 => ?_⟩
  have he1 : err1 = 0#32 := herr1.mpr ⟨rfl, by omega⟩
  subst he1; obtain ⟨hpos1Eq, hu8Eq⟩ := hu8 rfl
  have htagEq : tag = (E.bs[E.pos]'hlt).toBitVec.setWidth 32 := by
    have h1 := univDecU8_of_drop hlt; rw [hu8Eq] at h1
    exact BitVec.eq_of_toNat_eq (Prod.mk.inj (Option.some.inj h1)).1
  rw [← htagEq] at htag; subst htag; unfold sfCursorMem at hm1
  sym => fsteps_nogrp; ftactic =>
    rintro ⟨_Jex, ⟨⟩⟩ ⟨hJex, _⟩; dsimp only [Blocks.get] at hJex
    have hJoinEx (ex : BitVec 64) (posF : Nat) (stF : M.St) (exF : Bag) (mF : Mem 64)
        (hposF : posF ≤ E.bs.length) (hpF : M.PreservesRoots E.st stF E.roots)
        (hmF : (M.inv rt stF (bagAdd exF E.roots) ⋆
          sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 posF) 0#32 E.pad ⋆
          bytes E.buf E.bs ⋆ E.Ftbl) mF)
        (hOk : ex ≠ 0#64 → exF = bagSingle ex ∧
          ∃ eM, univDecExprOne E.nvs E.lvs E.evs (E.bs.drop E.pos) = some (eM, E.bs.drop posF) ∧
            M.denExpr stF ex eM) : _Jex (ex, ()) mF := by
      apply hJex; clear hJex
      by_cases hex0 : ex = 0#64
      · subst hex0; unfold sfCursorMem at hmF
        sym => fsteps; ftactic =>
          exact E.hk 0#64 posF 2#32 stF exF _ hposF hpF
            (by dsimp only [ExprOneCtx.Ftbl] at *; unfold sfCursorMem; framecalc)
            (fun h => absurd rfl h)
      · sym => fsteps; ftactic =>
          refine E.hk ex posF 0#32 stF exF mF hposF hpF
            (by dsimp only [ExprOneCtx.Ftbl] at hmF; framecalc using hmF) fun _ =>
            let ⟨h1, h2⟩ := hOk hex0; ⟨rfl, h1, h2⟩
    clear hJex
    -- Tag 7: forallE
    sym => fsteps; ftactic =>
        refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
        refine ⟨E.buf, E.bs, pos1, 0#32, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl, hpos1, E.hfit,
          by unfold sfCursorMem; framecalc using hm1,
          fun ni32 pos2 err2 m2 hpos2 hm2 herr2 hu1 => ?_⟩
        sym => fsteps; ftactic =>
          refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
          refine ⟨E.buf, E.bs, pos2, err2, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl, hpos2, E.hfit,
            hm2, fun ti32 pos3 err3 m3 hpos3 hm3 herr3 hu2 => ?_⟩
          sym => fsteps; ftactic =>
            refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
            refine ⟨E.buf, E.bs, pos3, err3, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl, hpos3, E.hfit,
              hm3, fun bi32 pos4 err4 m4 hpos4 hm4 herr4 hu3 => ?_⟩
            sym => fsteps; ftactic =>
              refine sf_wp_call_m hU8 univCurU8Spec_mono ?_ (fun _ _ h => h)
              refine ⟨E.buf, E.bs, pos4, err4, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl, hpos4, E.hfit,
                hm4, fun binfo pos5 err5 m5 hpos5 hm5 herr5 hu4 => ?_⟩
              let ni : BitVec 64 := ni32.setWidth 64
              let ti : BitVec 64 := ti32.setWidth 64
              let be : BitVec 64 := bi32.setWidth 64
              have hniNat : ni.toNat = ni32.toNat := by
                dsimp only [ni]; rw [BitVec.toNat_setWidth,
                  Nat.mod_eq_of_lt (Nat.lt_trans ni32.isLt (by decide))]
              have htiNat : ti.toNat = ti32.toNat := by
                dsimp only [ti]; rw [BitVec.toNat_setWidth,
                  Nat.mod_eq_of_lt (Nat.lt_trans ti32.isLt (by decide))]
              have hbeNat : be.toNat = bi32.toNat := by
                dsimp only [be]; rw [BitVec.toNat_setWidth,
                  Nat.mod_eq_of_lt (Nat.lt_trans bi32.isLt (by decide))]
              unfold sfCursorMem at hm5
              obtain ⟨Rnn, hm5Nn⟩ : ∃ Rnn, (cell (t := i32) (c + 24#64) err5 ⋆
                  cell64 (tbl + 8#64) E.nn ⋆ Rnn) m5 := by
                dsimp only [ExprOneCtx.Ftbl] at hm5; unfold lkSfDecTablesMem at hm5
                exact ⟨_, by framecalc using hm5⟩
              have hKeep5 : ∃ _ : Unit, _ := ⟨(), hm5⟩; clear hm5
              by_cases hbad : err5 ≠ 0#32 ∨ E.nn.ule ni = true ∨ curI.ule ti = true ∨
                  curI.ule be = true
              · clear hJoinEx
                sym => fsteps_nogrp; ftactic =>
                  rintro ⟨_J, ⟨⟩⟩ ⟨hJ, _⟩; dsimp only [Blocks.get] at hJ
                  have hFail : _J () m5 := by
                    rcases hKeep5 with ⟨_, hm5⟩; clear hm5Nn
                    apply hJ; sym => fsteps; ftactic =>
                      exact E.hk 0#64 pos5 1#32 E.st bagEmpty _ hpos5
                        (DecodeModel.PreservesRoots.refl _ _)
                        (by rw [bagAdd_empty_left]; dsimp only [ExprOneCtx.Ftbl] at *
                            unfold sfCursorMem; framecalc) (fun h => absurd rfl h)
                  clear hJ hKeep5
                  rcases hbad with he5 | h1 | h2 | h3
                  · sym => fsteps
                  · by_cases he5 : err5 ≠ 0#32; · sym => fsteps
                    have he50 : err5 = 0#32 := Classical.not_not.mp he5; subst he50; sym => fsteps
                  · by_cases he5 : err5 ≠ 0#32; · sym => fsteps
                    have he50 : err5 = 0#32 := Classical.not_not.mp he5; subst he50
                    by_cases h1 : E.nn.ule ni = true; · sym => fsteps
                    have h1f : E.nn.ule ni = false := Bool.eq_false_iff.mpr h1; sym => fsteps
                  · by_cases he5 : err5 ≠ 0#32; · sym => fsteps
                    have he50 : err5 = 0#32 := Classical.not_not.mp he5; subst he50
                    by_cases h1 : E.nn.ule ni = true; · sym => fsteps
                    have h1f : E.nn.ule ni = false := Bool.eq_false_iff.mpr h1
                    by_cases h2 : curI.ule ti = true; · sym => fsteps
                    have h2f : curI.ule ti = false := Bool.eq_false_iff.mpr h2; sym => fsteps
              · have ⟨he5n, hr1⟩ := not_or.mp hbad
                have ⟨h1n, hr2⟩ := not_or.mp hr1
                have ⟨h2n, h3n⟩ := not_or.mp hr2
                have he50 : err5 = 0#32 := Classical.not_not.mp he5n; subst he50
                have h1f : E.nn.ule ni = false := Bool.eq_false_iff.mpr h1n
                have h2f : curI.ule ti = false := Bool.eq_false_iff.mpr h2n
                have h3f : curI.ule be = false := Bool.eq_false_iff.mpr h3n
                have ⟨he40, _⟩ := herr5.mp rfl
                have ⟨he30, _⟩ := herr4.mp he40
                have ⟨he20, _⟩ := herr3.mp he30
                have ⟨_, hu1Eq⟩ := hu1 he20; have ⟨_, hu2Eq⟩ := hu2 he30
                have ⟨_, hu3Eq⟩ := hu3 he40; have ⟨_, hu4Eq⟩ := hu4 rfl
                have hniLt : ni.toNat < E.nps.length := by
                  have : ¬ E.nn.toNat ≤ ni.toNat := by
                    simpa [BitVec.ule, decide_eq_true_eq] using h1f
                  omega
                have htiLtC : ti.toNat < curI.toNat := by
                  have : ¬ curI.toNat ≤ ti.toNat := by
                    simpa [BitVec.ule, decide_eq_true_eq] using h2f
                  omega
                have hbeLtC : be.toNat < curI.toNat := by
                  have : ¬ curI.toNat ≤ be.toNat := by
                    simpa [BitVec.ule, decide_eq_true_eq] using h3f
                  omega
                have htiLt : ti.toNat < E.eps.length := by omega
                have hbeLt : be.toNat < E.eps.length := by omega
                have hdenN0 := E.htdN.2.1 ni.toNat (by omega) hniLt
                have hdenT0 := E.htdE.2.1 ti.toNat (by omega) htiLt
                have hdenB0 := E.htdE.2.1 be.toNat (by omega) hbeLt
                have hnPos : 0 < E.roots (E.nps[ni.toNat]'hniLt) :=
                  E.hsubN _ (bagOfNzList_pos_of_getElem hniLt (M.den_ne_zero E.st _ _ hdenN0))
                have htPos : 0 < E.roots (E.eps[ti.toNat]'htiLt) :=
                  E.hsubE _ (bagOfNzList_pos_of_getElem htiLt (M.den_ne_zero E.st _ _ hdenT0))
                have hbPos : 0 < E.roots (E.eps[be.toNat]'hbeLt) :=
                  E.hsubE _ (bagOfNzList_pos_of_getElem hbeLt (M.den_ne_zero E.st _ _ hdenB0))
                rcases hKeep5 with ⟨_, hm5⟩; clear hm5Nn
                obtain ⟨Rn5, hmn5⟩ := tbl_chk_name_cell_at hniLt E.hfitNp (m := m5)
                  (by dsimp only [ExprOneCtx.Ftbl] at hm5; framecalc using hm5)
                have hKeep5b : ∃ _ : Unit, _ := ⟨(), hm5⟩; clear hm5
                sym => fsteps_nogrp; ftactic =>
                  rintro ⟨_J0, ⟨⟩⟩ ⟨_, _⟩
                  sym => fsteps; ftactic =>
                    rcases hKeep5b with ⟨_, hm5⟩; clear hmn5
                    refine sf_wp_call_m hB.hInc (lkIncObjSpec_mono M) ?_ (fun _ _ h => h)
                    refine ⟨rt, E.st, E.roots,
                      sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 pos5)
                        0#32 E.pad ⋆ bytes E.buf E.bs ⋆ E.Ftbl, hnPos,
                      by unfold sfCursorMem; framecalc using hm5, fun st6 m6 hp6 hm6 => ?_⟩
                    obtain ⟨Rt6, hmt6⟩ := tbl_expr_cell_at htiLt E.hfitEp (m := m6)
                      (by dsimp only [ExprOneCtx.Ftbl] at hm6; framecalc using hm6)
                    have hKeep6 : ∃ _ : Unit, _ := ⟨(), hm6⟩; clear hm6
                    sym => fsteps; ftactic =>
                      rcases hKeep6 with ⟨_, hm6⟩; clear hmt6
                      refine sf_wp_call_m hB.hInc (lkIncObjSpec_mono M) ?_ (fun _ _ h => h)
                      refine ⟨rt, st6, bagAdd (bagSingle (E.nps[ni.toNat]'hniLt)) E.roots,
                        sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 pos5)
                          0#32 E.pad ⋆ bytes E.buf E.bs ⋆ E.Ftbl, bagAdd_pos_right htPos,
                        by framecalc using hm6, fun st7 m7 hp7 hm7 => ?_⟩
                      obtain ⟨Rb7, hmb7⟩ := tbl_expr_cell_at hbeLt E.hfitEp (m := m7)
                        (by dsimp only [ExprOneCtx.Ftbl] at hm7; framecalc using hm7)
                      have hKeep7 : ∃ _ : Unit, _ := ⟨(), hm7⟩; clear hm7
                      sym => fsteps; ftactic =>
                        rcases hKeep7 with ⟨_, hm7⟩; clear hmb7
                        refine sf_wp_call_m hB.hInc (lkIncObjSpec_mono M) ?_ (fun _ _ h => h)
                        refine ⟨rt, st7, bagAdd (bagSingle (E.eps[ti.toNat]'htiLt))
                            (bagAdd (bagSingle (E.nps[ni.toNat]'hniLt)) E.roots),
                          sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 pos5)
                            0#32 E.pad ⋆ bytes E.buf E.bs ⋆ E.Ftbl,
                          bagAdd_pos_right (bagAdd_pos_right hbPos),
                          by framecalc using hm7, fun st8 m8 hp8 hm8 => ?_⟩
                        have hp68 : M.PreservesRoots E.st st8 E.roots :=
                          (hp6.trans (DecodeModel.PreservesRoots.of_add_right hp7)).trans
                            (DecodeModel.PreservesRoots.of_add_right
                              (DecodeModel.PreservesRoots.of_add_right hp8))
                        have hbag3 : bagAdd (bagSingle (E.eps[be.toNat]'hbeLt))
                            (bagAdd (bagSingle (E.eps[ti.toNat]'htiLt))
                              (bagAdd (bagSingle (E.nps[ni.toNat]'hniLt)) E.roots)) =
                            bagAdd (bagSingle (E.nps[ni.toNat]'hniLt))
                              (bagAdd (bagSingle (E.eps[ti.toNat]'htiLt))
                                (bagAdd (bagSingle (E.eps[be.toNat]'hbeLt)) E.roots)) := by
                          funext q; dsimp only [bagAdd]; omega
                        dsimp only [Arg.val] at hm8; rw [hbag3] at hm8
                        obtain ⟨Rn8, hmn8⟩ := tbl_name_cell_at hniLt E.hfitNp (m := m8)
                          (by dsimp only [ExprOneCtx.Ftbl] at hm8; framecalc using hm8)
                        obtain ⟨Rt8, hmt8⟩ := tbl_expr_cell_at htiLt E.hfitEp (m := m8)
                          (by dsimp only [ExprOneCtx.Ftbl] at hm8; framecalc using hm8)
                        obtain ⟨Rb8, hmb8⟩ := tbl_expr_cell_at hbeLt E.hfitEp (m := m8)
                          (by dsimp only [ExprOneCtx.Ftbl] at hm8; framecalc using hm8)
                        have hKeepT8 : ∃ _ : Unit, _ := ⟨(), hmt8⟩
                        have hKeepB8 : ∃ _ : Unit, _ := ⟨(), hmb8⟩
                        have hKeep8 : ∃ _ : Unit, _ := ⟨(), hm8⟩
                        clear hm8 hmt8 hmb8
                        sym => fsteps; ftactic =>
                          clear hmn8; rcases hKeepT8 with ⟨_, hmt8⟩
                          sym => fsteps; ftactic =>
                          clear hmt8; rcases hKeepB8 with ⟨_, hmb8⟩
                          sym => fsteps; ftactic =>
                          rcases hKeep8 with ⟨_, hm8⟩; clear hmb8
                          refine sf_wp_call_m hB.hExprForall (lkCtor3U32ObjSpec_mono M _) ?_
                            (fun _ _ h => h)
                          refine ⟨st8, E.roots, .name (E.nvs[ni.toNat]'(by omega)),
                            .expr (E.evs[ti.toNat]'(by omega)), .expr (E.evs[be.toNat]'(by omega)),
                            .expr (.forallE (E.nvs[ni.toNat]'(by omega))
                              (E.evs[ti.toNat]'(by omega)) (E.evs[be.toNat]'(by omega))
                              (univDecBinderInfo (binfo.toNat % 4))),
                            sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 pos5)
                              0#32 E.pad ⋆ bytes E.buf E.bs ⋆ E.Ftbl,
                            ⟨_, _, _, rfl, rfl, rfl, rfl⟩,
                            hp8.1 _ _ (bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _)))
                              (hp7.1 _ _ (bagAdd_pos_left (bagSingle_pos _))
                                (hp6.1 _ _ hnPos hdenN0)),
                            hp8.1 _ _ (bagAdd_pos_left (bagSingle_pos _))
                              (hp7.1 _ _ (bagAdd_pos_right htPos) (hp6.1 _ _ htPos hdenT0)),
                            hp8.1 _ _ (bagAdd_pos_right (bagAdd_pos_right hbPos))
                              (hp7.1 _ _ (bagAdd_pos_right hbPos) (hp6.1 _ _ hbPos hdenB0)),
                            by framecalc using hm8,
                            fun stO exO mO hpO hmO => ?_, fun ex st9 m9 hexNe hp9 hdenEx hm9 => ?_⟩
                          · have hgo := hJoinEx 0#64 pos5 stO exO mO hpos5 (hp68.trans hpO)
                              (by framecalc using hmO) (fun h => absurd rfl h)
                            clear hJoinEx; sym => fsteps
                          · have hdec : univDecExprOne E.nvs E.lvs E.evs (E.bs.drop E.pos) =
                                some (.forallE (E.nvs[ni.toNat]'(by omega))
                                  (E.evs[ti.toNat]'(by omega)) (E.evs[be.toNat]'(by omega))
                                  (univDecBinderInfo (binfo.toNat % 4)), E.bs.drop pos5) := by
                              dsimp only [univDecExprOne, bind, Option.bind]; rw [hu8Eq]; dsimp only
                              rw [hu1Eq]; dsimp only; rw [hu2Eq]; dsimp only
                              rw [hu3Eq]; dsimp only; rw [hu4Eq]; dsimp only
                              have hniSz : ni.toNat < E.nvs.size := by omega
                              have htiSz : ti.toNat < E.evs.size := by omega
                              have hbeSz : be.toNat < E.evs.size := by omega
                              rw [← hniNat, ← htiNat, ← hbeNat, Array.getElem?_eq_getElem hniSz]
                              dsimp only; rw [Array.getElem?_eq_getElem htiSz]; dsimp only
                              rw [Array.getElem?_eq_getElem hbeSz]; rfl
                            have hgo := hJoinEx ex pos5 st9 (bagSingle ex) m9 hpos5 (hp68.trans hp9)
                              (by framecalc using hm9) fun _ => ⟨rfl, _, hdec, hdenEx⟩
                            clear hJoinEx; sym => fsteps

private theorem univDecU32_len_ge4 {bs : List UInt8} {n : Nat} {rem : List UInt8}
    (h : univDecU32 bs = some (n, rem)) : 4 ≤ bs.length := by
  rcases bs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> simp [univDecU32] at h ⊢

private theorem univDecU8_len_ge1 {bs : List UInt8} {n : Nat} {rem : List UInt8}
    (h : univDecU8 bs = some (n, rem)) : 1 ≤ bs.length := by
  rcases bs with _ | ⟨_, _⟩ <;> simp [univDecU8] at h ⊢

private def let8HeaderOk (nn curI : Nat) (bs : List UInt8) : Prop :=
  ∃ ni ti vi bdi nd r1 r2 r3 r4 r5,
    univDecU32 bs = some (ni, r1) ∧ univDecU32 r1 = some (ti, r2) ∧
    univDecU32 r2 = some (vi, r3) ∧ univDecU32 r3 = some (bdi, r4) ∧
    univDecU8 r4 = some (nd, r5) ∧ ni < nn ∧ ti < curI ∧ vi < curI ∧ bdi < curI

private theorem let8HeaderOk_len {bs : List UInt8} {pos1 ni ti vi bdi nd : Nat}
    {r1 r2 r3 r4 r5 : List UInt8}
    (h1 : univDecU32 (bs.drop pos1) = some (ni, r1)) (h2 : univDecU32 r1 = some (ti, r2))
    (h3 : univDecU32 r2 = some (vi, r3)) (h4 : univDecU32 r3 = some (bdi, r4))
    (h5 : univDecU8 r4 = some (nd, r5)) : pos1 + 17 ≤ bs.length := by
  have l1 := univDecU32_len_ge4 h1
  have hr1 : r1 = bs.drop (pos1 + 4) := by
    have := univDecU32_of_drop (bs := bs) (pos := pos1) (by simp at l1; omega)
    rw [h1] at this; exact (Prod.mk.inj (Option.some.inj this)).2
  rw [hr1] at h2; have l2 := univDecU32_len_ge4 h2
  have hr2 : r2 = bs.drop (pos1 + 8) := by
    have := univDecU32_of_drop (bs := bs) (pos := pos1 + 4) (by simp at l2; omega)
    rw [h2] at this; exact (Prod.mk.inj (Option.some.inj this)).2
  rw [hr2] at h3; have l3 := univDecU32_len_ge4 h3
  have hr3 : r3 = bs.drop (pos1 + 12) := by
    have := univDecU32_of_drop (bs := bs) (pos := pos1 + 8) (by simp at l3; omega)
    rw [h3] at this; exact (Prod.mk.inj (Option.some.inj this)).2
  rw [hr3] at h4; have l4 := univDecU32_len_ge4 h4
  have hr4 : r4 = bs.drop (pos1 + 16) := by
    have := univDecU32_of_drop (bs := bs) (pos := pos1 + 12) (by simp at l4; omega)
    rw [h4] at this; exact (Prod.mk.inj (Option.some.inj this)).2
  rw [hr4] at h5; have l5 := univDecU8_len_ge1 h5; simp at l5; omega

private theorem dec_expr_one_8_bad_wp {M : DecodeModel} {Γ : Env}
    (hU8 : Γ.Has "lk_sf_cur_u8" univCurU8Spec)
    (hU32 : Γ.Has "lk_sf_cur_u32" univCurU32Spec)
    {rt c tbl curI : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (E : ExprOneCtx M rt c tbl curI m Q) (hlt : E.pos < E.bs.length)
    (htag : (E.bs[E.pos]'hlt).toBitVec.setWidth 32 = 8#32)
    (hnot : ¬ let8HeaderOk E.nn.toNat curI.toNat (E.bs.drop (E.pos + 1))) :
    Func.wp Γ lk_sf_dec_expr_one.body (rt, c, tbl, curI, ()) m Q X := by
  dsimp [lk_sf_dec_expr_one]; unfold Func.wp lk_sf_dec_expr_one_body
  refine sf_wp_call_m hU8 univCurU8Spec_mono ?_ (fun _ _ h => h)
  refine ⟨E.buf, E.bs, E.pos, 0#32, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl,
    E.hpos, E.hfit, by have hm0 := E.hm; dsimp only [ExprOneCtx.Ftbl]; framecalc using hm0,
    fun tag pos1 err1 m1 hpos1 hm1 herr1 hu8 => ?_⟩
  have he1 : err1 = 0#32 := herr1.mpr ⟨rfl, by omega⟩
  subst he1; obtain ⟨hpos1Eq, hu8Eq⟩ := hu8 rfl
  have htagEq : tag = (E.bs[E.pos]'hlt).toBitVec.setWidth 32 := by
    have h1 := univDecU8_of_drop hlt; rw [hu8Eq] at h1
    exact BitVec.eq_of_toNat_eq (Prod.mk.inj (Option.some.inj h1)).1
  rw [← htagEq] at htag; subst htag; unfold sfCursorMem at hm1
  sym => fsteps_nogrp; ftactic =>
    rintro ⟨_Jex, ⟨⟩⟩ ⟨_, _⟩
    sym => fsteps; ftactic =>
      refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
      refine ⟨E.buf, E.bs, pos1, 0#32, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl, hpos1, E.hfit,
        by unfold sfCursorMem; framecalc using hm1, fun ni32 pos2 err2 m2 hpos2 hm2 herr2 hu1 => ?_⟩
      apply FC.Head.head_wp_zext rfl (by decide); dsimp only [Arg.val]
      refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
      refine ⟨E.buf, E.bs, pos2, err2, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl, hpos2, E.hfit,
        hm2, fun ti32 pos3 err3 m3 hpos3 hm3 herr3 hu2 => ?_⟩
      apply FC.Head.head_wp_zext rfl (by decide); dsimp only [Arg.val]
      refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
      refine ⟨E.buf, E.bs, pos3, err3, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl, hpos3, E.hfit,
        hm3, fun vi32 pos4 err4 m4 hpos4 hm4 herr4 hu3 => ?_⟩
      apply FC.Head.head_wp_zext rfl (by decide); dsimp only [Arg.val]
      refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
      refine ⟨E.buf, E.bs, pos4, err4, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl, hpos4, E.hfit,
        hm4, fun bdi32 pos5 err5 m5 hpos5 hm5 herr5 hu4 => ?_⟩
      apply FC.Head.head_wp_zext rfl (by decide); dsimp only [Arg.val]
      refine sf_wp_call_m hU8 univCurU8Spec_mono ?_ (fun _ _ h => h)
      refine ⟨E.buf, E.bs, pos5, err5, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl, hpos5,
        E.hfit, hm5, fun nd pos6 err6 m6 hpos6 hm6 herr6 hu5 => ?_⟩
      let ni : BitVec 64 := ni32.setWidth 64
      let ti : BitVec 64 := ti32.setWidth 64
      let vi : BitVec 64 := vi32.setWidth 64
      let bdi : BitVec 64 := bdi32.setWidth 64
      have hniNat : ni.toNat = ni32.toNat := bv64_setWidth32_toNat ni32
      have htiNat : ti.toNat = ti32.toNat := bv64_setWidth32_toNat ti32
      have hviNat : vi.toNat = vi32.toNat := bv64_setWidth32_toNat vi32
      have hbdiNat : bdi.toNat = bdi32.toNat := bv64_setWidth32_toNat bdi32
      have hbad : err6 ≠ 0#32 ∨ E.nn.ule ni = true ∨ curI.ule ti = true ∨
          curI.ule vi = true ∨ curI.ule bdi = true :=
        Classical.byContradiction fun hok => by
        have ⟨he6n, hr1⟩ := not_or.mp hok; have ⟨h1n, hr2⟩ := not_or.mp hr1
        have ⟨h2n, hr3⟩ := not_or.mp hr2; have ⟨h3n, h4n⟩ := not_or.mp hr3
        have he60 : err6 = 0#32 := Classical.not_not.mp he6n
        have ⟨he50, _⟩ := herr6.mp he60; have ⟨he40, _⟩ := herr5.mp he50
        have ⟨he30, _⟩ := herr4.mp he40; have ⟨he20, _⟩ := herr3.mp he30
        have ⟨_, hu1Eq⟩ := hu1 he20; have ⟨_, hu2Eq⟩ := hu2 he30
        have ⟨_, hu3Eq⟩ := hu3 he40; have ⟨_, hu4Eq⟩ := hu4 he50; have ⟨_, hu5Eq⟩ := hu5 he60
        have h1f := Bool.eq_false_iff.mpr h1n; have h2f := Bool.eq_false_iff.mpr h2n
        have h3f := Bool.eq_false_iff.mpr h3n; have h4f := Bool.eq_false_iff.mpr h4n
        have hn1 : ¬ E.nn.toNat ≤ ni.toNat := by simpa [BitVec.ule, decide_eq_true_eq] using h1f
        have hn2 : ¬ curI.toNat ≤ ti.toNat := by simpa [BitVec.ule, decide_eq_true_eq] using h2f
        have hn3 : ¬ curI.toNat ≤ vi.toNat := by simpa [BitVec.ule, decide_eq_true_eq] using h3f
        have hn4 : ¬ curI.toNat ≤ bdi.toNat := by simpa [BitVec.ule, decide_eq_true_eq] using h4f
        rw [hpos1Eq] at hu1Eq
        exact hnot ⟨ni32.toNat, ti32.toNat, vi32.toNat, bdi32.toNat, nd.toNat,
          _, _, _, _, _, hu1Eq, hu2Eq, hu3Eq, hu4Eq, hu5Eq,
          by omega, by omega, by omega, by omega⟩
      unfold sfCursorMem at hm6
      obtain ⟨Rnn, hm6Nn⟩ : ∃ Rnn, (cell (t := i32) (c + 24#64) err6 ⋆
          cell64 (tbl + 8#64) E.nn ⋆ Rnn) m6 := by
        dsimp only [ExprOneCtx.Ftbl] at hm6; unfold lkSfDecTablesMem at hm6
        exact ⟨_, by framecalc using hm6⟩
      have hKeep6 : ∃ _ : Unit, _ := ⟨(), hm6⟩
      have hKeepNn : ∃ _ : Unit, _ := ⟨(), hm6Nn⟩; clear hm6 hm6Nn
      sym => fsteps_nogrp; ftactic =>
        rintro ⟨_J, ⟨⟩⟩ ⟨hJ, _⟩; dsimp only [Blocks.get] at hJ
        have hFail : _J () m6 := by
          rcases hKeep6 with ⟨_, hm6⟩; clear hKeepNn
          apply hJ; sym => fsteps; ftactic =>
            exact E.hk 0#64 pos6 1#32 E.st bagEmpty _ hpos6
              (DecodeModel.PreservesRoots.refl _ _)
              (by rw [bagAdd_empty_left]; dsimp only [ExprOneCtx.Ftbl] at *
                  unfold sfCursorMem; framecalc) (fun h => absurd rfl h)
        clear hJ hKeep6; rcases hKeepNn with ⟨_, hm6Nn⟩
        by_cases he6 : err6 ≠ 0#32; · sym => fsteps
        have he60 : err6 = 0#32 := Classical.not_not.mp he6; subst he60
        by_cases h1 : E.nn.ule ni = true; · sym => fsteps
        have h1f : E.nn.ule ni = false := Bool.eq_false_iff.mpr h1
        by_cases h2 : curI.ule ti = true; · sym => fsteps
        have h2f : curI.ule ti = false := Bool.eq_false_iff.mpr h2
        by_cases h3 : curI.ule vi = true; · sym => fsteps
        have h3f : curI.ule vi = false := Bool.eq_false_iff.mpr h3
        have h4 : curI.ule bdi = true := by
          rcases hbad with h | h | h | h | h <;> first | exact h | contradiction
        sym => fsteps

private theorem dec_expr_one_8_ok_wp {M : DecodeModel} {Γ : Env}
    (hU8 : Γ.Has "lk_sf_cur_u8" univCurU8Spec)
    (hU32 : Γ.Has "lk_sf_cur_u32" univCurU32Spec)
    (hB : DecodeBaseSpecs M Γ)
    {rt c tbl curI : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (E : ExprOneCtx M rt c tbl curI m Q) (hlt : E.pos < E.bs.length)
    (htag : (E.bs[E.pos]'hlt).toBitVec.setWidth 32 = 8#32)
    (hok : let8HeaderOk E.nn.toNat curI.toNat (E.bs.drop (E.pos + 1))) :
    Func.wp Γ lk_sf_dec_expr_one.body (rt, c, tbl, curI, ()) m Q X := by
  have hlenN := E.hlenN; have hszN := E.hszN; have hlenE := E.hlenE
  have hszE := E.hszE; have hcurLe := E.hcurLe
  rcases hok with ⟨niM, tiM, viM, bdiM, ndM, r1, r2, r3, r4, r5,
    hd1, hd2, hd3, hd4, hd5, hniM, htiM, hviM, hbdiM⟩
  have hlen17 : E.pos + 1 + 17 ≤ E.bs.length := let8HeaderOk_len hd1 hd2 hd3 hd4 hd5
  dsimp [lk_sf_dec_expr_one]; unfold Func.wp lk_sf_dec_expr_one_body
  refine sf_wp_call_m hU8 univCurU8Spec_mono ?_ (fun _ _ h => h)
  refine ⟨E.buf, E.bs, E.pos, 0#32, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl,
    E.hpos, E.hfit, by have hm0 := E.hm; dsimp only [ExprOneCtx.Ftbl]; framecalc using hm0,
    fun tag pos1 err1 m1 hpos1 hm1 herr1 hu8 => ?_⟩
  have he1 : err1 = 0#32 := herr1.mpr ⟨rfl, by omega⟩
  subst he1; obtain ⟨hpos1Eq, hu8Eq⟩ := hu8 rfl
  have htagEq : tag = (E.bs[E.pos]'hlt).toBitVec.setWidth 32 := by
    have h1 := univDecU8_of_drop hlt; rw [hu8Eq] at h1
    exact BitVec.eq_of_toNat_eq (Prod.mk.inj (Option.some.inj h1)).1
  rw [← htagEq] at htag; subst htag; unfold sfCursorMem at hm1
  sym => fsteps_nogrp; ftactic =>
    rintro ⟨_Jex, ⟨⟩⟩ ⟨hJex, _⟩; dsimp only [Blocks.get] at hJex
    have hJoinEx (ex : BitVec 64) (posF : Nat) (stF : M.St) (exF : Bag) (mF : Mem 64)
        (hposF : posF ≤ E.bs.length) (hpF : M.PreservesRoots E.st stF E.roots)
        (hmF : (M.inv rt stF (bagAdd exF E.roots) ⋆
          sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 posF) 0#32 E.pad ⋆
          bytes E.buf E.bs ⋆ E.Ftbl) mF)
        (hOk : ex ≠ 0#64 → exF = bagSingle ex ∧
          ∃ eM, univDecExprOne E.nvs E.lvs E.evs (E.bs.drop E.pos) = some (eM, E.bs.drop posF) ∧
            M.denExpr stF ex eM) : _Jex (ex, ()) mF := by
      apply hJex; clear hJex
      by_cases hex0 : ex = 0#64
      · subst hex0; unfold sfCursorMem at hmF
        sym => fsteps; ftactic =>
          exact E.hk 0#64 posF 2#32 stF exF _ hposF hpF
            (by dsimp only [ExprOneCtx.Ftbl] at *; unfold sfCursorMem; framecalc)
            (fun h => absurd rfl h)
      · sym => fsteps; ftactic =>
          refine E.hk ex posF 0#32 stF exF mF hposF hpF
            (by dsimp only [ExprOneCtx.Ftbl] at hmF; framecalc using hmF) fun _ =>
            let ⟨h1, h2⟩ := hOk hex0; ⟨rfl, h1, h2⟩
    clear hJex
    -- Tag 8: letE (valid header)
    sym => fsteps; ftactic =>
        refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
        refine ⟨E.buf, E.bs, pos1, 0#32, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl, hpos1, E.hfit,
          by unfold sfCursorMem; framecalc using hm1,
          fun ni32 pos2 err2 m2 hpos2 hm2 herr2 hu1 => ?_⟩
        apply FC.Head.head_wp_zext rfl (by decide); dsimp only [Arg.val]
        refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
        refine ⟨E.buf, E.bs, pos2, err2, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl, hpos2, E.hfit,
          hm2, fun ti32 pos3 err3 m3 hpos3 hm3 herr3 hu2 => ?_⟩
        apply FC.Head.head_wp_zext rfl (by decide); dsimp only [Arg.val]
        refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
        refine ⟨E.buf, E.bs, pos3, err3, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl, hpos3, E.hfit,
          hm3, fun vi32 pos4 err4 m4 hpos4 hm4 herr4 hu3 => ?_⟩
        apply FC.Head.head_wp_zext rfl (by decide); dsimp only [Arg.val]
        refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
        refine ⟨E.buf, E.bs, pos4, err4, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl, hpos4, E.hfit,
          hm4, fun bdi32 pos5 err5 m5 hpos5 hm5 herr5 hu4 => ?_⟩
        apply FC.Head.head_wp_zext rfl (by decide); dsimp only [Arg.val]
        refine sf_wp_call_m hU8 univCurU8Spec_mono ?_ (fun _ _ h => h)
        refine ⟨E.buf, E.bs, pos5, err5, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl, hpos5,
          E.hfit, hm5, fun nd pos6 err6 m6 hpos6 hm6 herr6 hu5 => ?_⟩
        have he20 : err2 = 0#32 := herr2.mpr ⟨rfl, by omega⟩; subst he20
        obtain ⟨hpos2Eq, hu1Eq⟩ := hu1 rfl
        have he30 : err3 = 0#32 := herr3.mpr ⟨rfl, by omega⟩; subst he30
        obtain ⟨hpos3Eq, hu2Eq⟩ := hu2 rfl
        have he40 : err4 = 0#32 := herr4.mpr ⟨rfl, by omega⟩; subst he40
        obtain ⟨hpos4Eq, hu3Eq⟩ := hu3 rfl
        have he50 : err5 = 0#32 := herr5.mpr ⟨rfl, by omega⟩; subst he50
        obtain ⟨hpos5Eq, hu4Eq⟩ := hu4 rfl
        have he60 : err6 = 0#32 := herr6.mpr ⟨rfl, by omega⟩; subst he60
        obtain ⟨_, hu5Eq⟩ := hu5 rfl
        rw [hpos1Eq] at hu1Eq; rw [hu1Eq] at hd1
        rcases Prod.mk.inj (Option.some.inj hd1) with ⟨hniEq, hr1Eq⟩
        rw [← hr1Eq, hu2Eq] at hd2
        rcases Prod.mk.inj (Option.some.inj hd2) with ⟨htiEq, hr2Eq⟩
        rw [← hr2Eq, hu3Eq] at hd3
        rcases Prod.mk.inj (Option.some.inj hd3) with ⟨hviEq, hr3Eq⟩
        rw [← hr3Eq, hu4Eq] at hd4
        rcases Prod.mk.inj (Option.some.inj hd4) with ⟨hbdiEq, _⟩
        rw [← hpos1Eq] at hu1Eq
        let ni : BitVec 64 := ni32.setWidth 64
        let ti : BitVec 64 := ti32.setWidth 64
        let vi : BitVec 64 := vi32.setWidth 64
        let bdi : BitVec 64 := bdi32.setWidth 64
        have hniNat : ni.toNat = ni32.toNat := bv64_setWidth32_toNat ni32
        have htiNat : ti.toNat = ti32.toNat := bv64_setWidth32_toNat ti32
        have hviNat : vi.toNat = vi32.toNat := bv64_setWidth32_toNat vi32
        have hbdiNat : bdi.toNat = bdi32.toNat := bv64_setWidth32_toNat bdi32
        have h1f : E.nn.ule ni = false := by unfold BitVec.ule; exact decide_eq_false (by omega)
        have h2f : curI.ule ti = false := by unfold BitVec.ule; exact decide_eq_false (by omega)
        have h3f : curI.ule vi = false := by unfold BitVec.ule; exact decide_eq_false (by omega)
        have h4f : curI.ule bdi = false := by unfold BitVec.ule; exact decide_eq_false (by omega)
        have hniLt : ni.toNat < E.nps.length := by omega
        have htiLt : ti.toNat < E.eps.length := by omega
        have hviLt : vi.toNat < E.eps.length := by omega
        have hbdiLt : bdi.toNat < E.eps.length := by omega
        have hdenN0 := E.htdN.2.1 ni.toNat (by omega) hniLt
        have hdenT0 := E.htdE.2.1 ti.toNat (by omega) htiLt
        have hdenV0 := E.htdE.2.1 vi.toNat (by omega) hviLt
        have hdenB0 := E.htdE.2.1 bdi.toNat (by omega) hbdiLt
        have hnPos : 0 < E.roots (E.nps[ni.toNat]'hniLt) :=
          E.hsubN _ (bagOfNzList_pos_of_getElem hniLt (M.den_ne_zero E.st _ _ hdenN0))
        have htPos : 0 < E.roots (E.eps[ti.toNat]'htiLt) :=
          E.hsubE _ (bagOfNzList_pos_of_getElem htiLt (M.den_ne_zero E.st _ _ hdenT0))
        have hvPos : 0 < E.roots (E.eps[vi.toNat]'hviLt) :=
          E.hsubE _ (bagOfNzList_pos_of_getElem hviLt (M.den_ne_zero E.st _ _ hdenV0))
        have hbPos : 0 < E.roots (E.eps[bdi.toNat]'hbdiLt) :=
          E.hsubE _ (bagOfNzList_pos_of_getElem hbdiLt (M.den_ne_zero E.st _ _ hdenB0))
        unfold sfCursorMem at hm6
        obtain ⟨Rn6, hmn6⟩ := tbl_chk_name_cell_at hniLt E.hfitNp (m := m6)
          (by dsimp only [ExprOneCtx.Ftbl] at hm6; framecalc using hm6)
        have hKeepN6 : ∃ _ : Unit, _ := ⟨(), hmn6⟩
        have hKeep6b : ∃ _ : Unit, _ := ⟨(), hm6⟩; clear hm6 hmn6
        sym => fsteps_nogrp; ftactic =>
            rintro ⟨_J0, ⟨⟩⟩ ⟨_, _⟩; rcases hKeepN6 with ⟨_, hmn6⟩
            sym => fsteps; ftactic =>
              rcases hKeep6b with ⟨_, hm6⟩; clear hmn6
              refine sf_wp_call_m hB.hInc (lkIncObjSpec_mono M) ?_ (fun _ _ h => h)
              refine ⟨rt, E.st, E.roots,
                sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 pos6)
                  0#32 E.pad ⋆ bytes E.buf E.bs ⋆ E.Ftbl, hnPos,
                by unfold sfCursorMem; framecalc using hm6, fun st7 m7 hp7 hm7 => ?_⟩
              obtain ⟨Rt7, hmt7⟩ := tbl_expr_cell_at htiLt E.hfitEp (m := m7)
                (by dsimp only [ExprOneCtx.Ftbl] at hm7; framecalc using hm7)
              have hKeep7 : ∃ _ : Unit, _ := ⟨(), hm7⟩; clear hm7
              sym => fsteps; ftactic =>
                rcases hKeep7 with ⟨_, hm7⟩; clear hmt7
                refine sf_wp_call_m hB.hInc (lkIncObjSpec_mono M) ?_ (fun _ _ h => h)
                refine ⟨rt, st7, bagAdd (bagSingle (E.nps[ni.toNat]'hniLt)) E.roots,
                  sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 pos6)
                    0#32 E.pad ⋆ bytes E.buf E.bs ⋆ E.Ftbl, bagAdd_pos_right htPos,
                  by framecalc using hm7, fun st8 m8 hp8 hm8 => ?_⟩
                obtain ⟨Rv8, hmv8⟩ := tbl_expr_cell_at hviLt E.hfitEp (m := m8)
                  (by dsimp only [ExprOneCtx.Ftbl] at hm8; framecalc using hm8)
                have hKeep8 : ∃ _ : Unit, _ := ⟨(), hm8⟩; clear hm8
                sym => fsteps; ftactic =>
                  rcases hKeep8 with ⟨_, hm8⟩; clear hmv8
                  refine sf_wp_call_m hB.hInc (lkIncObjSpec_mono M) ?_ (fun _ _ h => h)
                  refine ⟨rt, st8, bagAdd (bagSingle (E.eps[ti.toNat]'htiLt))
                      (bagAdd (bagSingle (E.nps[ni.toNat]'hniLt)) E.roots),
                    sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 pos6)
                      0#32 E.pad ⋆ bytes E.buf E.bs ⋆ E.Ftbl,
                    bagAdd_pos_right (bagAdd_pos_right hvPos),
                    by framecalc using hm8, fun st9 m9 hp9 hm9 => ?_⟩
                  obtain ⟨Rb9, hmb9⟩ := tbl_expr_cell_at hbdiLt E.hfitEp (m := m9)
                    (by dsimp only [ExprOneCtx.Ftbl] at hm9; framecalc using hm9)
                  have hKeep9 : ∃ _ : Unit, _ := ⟨(), hm9⟩; clear hm9
                  sym => fsteps; ftactic =>
                    rcases hKeep9 with ⟨_, hm9⟩; clear hmb9
                    refine sf_wp_call_m hB.hInc (lkIncObjSpec_mono M) ?_ (fun _ _ h => h)
                    refine ⟨rt, st9, bagAdd (bagSingle (E.eps[vi.toNat]'hviLt))
                        (bagAdd (bagSingle (E.eps[ti.toNat]'htiLt))
                          (bagAdd (bagSingle (E.nps[ni.toNat]'hniLt)) E.roots)),
                      sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length)
                        (BitVec.ofNat 64 pos6) 0#32 E.pad ⋆ bytes E.buf E.bs ⋆ E.Ftbl,
                      bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hbPos)),
                      by framecalc using hm9, fun st10 m10 hp10 hm10 => ?_⟩
                    have hp710 : M.PreservesRoots E.st st10 E.roots :=
                      ((hp7.trans (DecodeModel.PreservesRoots.of_add_right hp8)).trans
                        (DecodeModel.PreservesRoots.of_add_right
                          (DecodeModel.PreservesRoots.of_add_right hp9))).trans
                        (DecodeModel.PreservesRoots.of_add_right
                          (DecodeModel.PreservesRoots.of_add_right
                            (DecodeModel.PreservesRoots.of_add_right hp10)))
                    have hbag4 : bagAdd (bagSingle (E.eps[bdi.toNat]'hbdiLt))
                        (bagAdd (bagSingle (E.eps[vi.toNat]'hviLt))
                          (bagAdd (bagSingle (E.eps[ti.toNat]'htiLt))
                            (bagAdd (bagSingle (E.nps[ni.toNat]'hniLt)) E.roots))) =
                        bagAdd (bagSingle (E.nps[ni.toNat]'hniLt))
                          (bagAdd (bagSingle (E.eps[ti.toNat]'htiLt))
                            (bagAdd (bagSingle (E.eps[vi.toNat]'hviLt))
                              (bagAdd (bagSingle (E.eps[bdi.toNat]'hbdiLt)) E.roots))) := by
                      funext q; dsimp only [bagAdd]; omega
                    dsimp only [Arg.val] at hm10; rw [hbag4] at hm10
                    obtain ⟨Rn10, hmn10⟩ := tbl_name_cell_at hniLt E.hfitNp (m := m10)
                      (by dsimp only [ExprOneCtx.Ftbl] at hm10; framecalc using hm10)
                    obtain ⟨Rt10, hmt10⟩ := tbl_expr_cell_at htiLt E.hfitEp (m := m10)
                      (by dsimp only [ExprOneCtx.Ftbl] at hm10; framecalc using hm10)
                    obtain ⟨Rv10, hmv10⟩ := tbl_expr_cell_at hviLt E.hfitEp (m := m10)
                      (by dsimp only [ExprOneCtx.Ftbl] at hm10; framecalc using hm10)
                    obtain ⟨Rb10, hmb10⟩ := tbl_expr_cell_at hbdiLt E.hfitEp (m := m10)
                      (by dsimp only [ExprOneCtx.Ftbl] at hm10; framecalc using hm10)
                    have hKeepT10 : ∃ _ : Unit, _ := ⟨(), hmt10⟩
                    have hKeepV10 : ∃ _ : Unit, _ := ⟨(), hmv10⟩
                    have hKeepB10 : ∃ _ : Unit, _ := ⟨(), hmb10⟩
                    have hKeep10 : ∃ _ : Unit, _ := ⟨(), hm10⟩
                    clear hm10 hmt10 hmv10 hmb10
                    sym => fsteps; ftactic =>
                      clear hmn10; rcases hKeepT10 with ⟨_, hmt10⟩
                      sym => fsteps; ftactic =>
                      clear hmt10; rcases hKeepV10 with ⟨_, hmv10⟩
                      sym => fsteps; ftactic =>
                      clear hmv10; rcases hKeepB10 with ⟨_, hmb10⟩
                      sym => fsteps; ftactic =>
                      rcases hKeep10 with ⟨_, hm10⟩; clear hmb10
                      refine sf_wp_call_m hB.hExprLet (lkCtor4U32ObjSpec_mono M _) ?_
                        (fun _ _ h => h)
                      refine ⟨st10, E.roots, .name (E.nvs[ni.toNat]'(by omega)),
                        .expr (E.evs[ti.toNat]'(by omega)),
                        .expr (E.evs[vi.toNat]'(by omega)),
                        .expr (E.evs[bdi.toNat]'(by omega)),
                        .expr (.letE (E.nvs[ni.toNat]'(by omega))
                          (E.evs[ti.toNat]'(by omega)) (E.evs[vi.toNat]'(by omega))
                          (E.evs[bdi.toNat]'(by omega)) (nd ≠ 0#32)),
                        sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length)
                          (BitVec.ofNat 64 pos6) 0#32 E.pad ⋆ bytes E.buf E.bs ⋆ E.Ftbl,
                        ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl⟩,
                        hp10.1 _ _ (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left
                          (bagSingle_pos _)))) (hp9.1 _ _ (bagAdd_pos_right (bagAdd_pos_left
                            (bagSingle_pos _))) (hp8.1 _ _ (bagAdd_pos_left
                              (bagSingle_pos _)) (hp7.1 _ _ hnPos hdenN0))),
                        hp10.1 _ _ (bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _)))
                          (hp9.1 _ _ (bagAdd_pos_left (bagSingle_pos _))
                            (hp8.1 _ _ (bagAdd_pos_right htPos) (hp7.1 _ _ htPos hdenT0))),
                        hp10.1 _ _ (bagAdd_pos_left (bagSingle_pos _))
                          (hp9.1 _ _ (bagAdd_pos_right (bagAdd_pos_right hvPos))
                            (hp8.1 _ _ (bagAdd_pos_right hvPos) (hp7.1 _ _ hvPos hdenV0))),
                        hp10.1 _ _ (bagAdd_pos_right (bagAdd_pos_right
                          (bagAdd_pos_right hbPos))) (hp9.1 _ _ (bagAdd_pos_right
                            (bagAdd_pos_right hbPos)) (hp8.1 _ _ (bagAdd_pos_right hbPos)
                              (hp7.1 _ _ hbPos hdenB0))),
                        by framecalc using hm10,
                        fun stO exO mO hpO hmO => ?_,
                        fun ex st11 m11 hexNe hp11 hdenEx hm11 => ?_⟩
                      · have hgo := hJoinEx 0#64 pos6 stO exO mO hpos6 (hp710.trans hpO)
                          (by framecalc using hmO) (fun h => absurd rfl h)
                        clear hJoinEx; sym => fsteps
                      · have hdec : univDecExprOne E.nvs E.lvs E.evs (E.bs.drop E.pos) =
                            some (.letE (E.nvs[ni.toNat]'(by omega))
                              (E.evs[ti.toNat]'(by omega)) (E.evs[vi.toNat]'(by omega))
                              (E.evs[bdi.toNat]'(by omega)) (nd ≠ 0#32), E.bs.drop pos6) := by
                          dsimp only [univDecExprOne, bind, Option.bind]
                          rw [hu8Eq]; dsimp only; rw [hu1Eq]; dsimp only
                          rw [hu2Eq]; dsimp only; rw [hu3Eq]; dsimp only
                          rw [hu4Eq]; dsimp only; rw [hu5Eq]; dsimp only
                          have hniSz : ni.toNat < E.nvs.size := by omega
                          have htiSz : ti.toNat < E.evs.size := by omega
                          have hviSz : vi.toNat < E.evs.size := by omega
                          have hbdiSz : bdi.toNat < E.evs.size := by omega
                          rw [← hniNat, ← htiNat, ← hviNat, ← hbdiNat,
                            Array.getElem?_eq_getElem hniSz]; dsimp only
                          rw [Array.getElem?_eq_getElem htiSz]; dsimp only
                          rw [Array.getElem?_eq_getElem hviSz]; dsimp only
                          rw [Array.getElem?_eq_getElem hbdiSz]; dsimp only
                          have hndB : (nd.toNat != 0) = decide (nd ≠ 0#32) := by
                            by_cases hnd0 : nd = 0#32
                            · subst hnd0; rfl
                            · have hne0 : nd.toNat ≠ 0 := fun h => hnd0 (BitVec.eq_of_toNat_eq h)
                              simp [bne_iff_ne, hne0, hnd0]
                          rw [hndB]; rfl
                        have hgo := hJoinEx ex pos6 st11 (bagSingle ex) m11 hpos6
                          (hp710.trans hp11) (by framecalc using hm11)
                          fun _ => ⟨rfl, _, hdec, hdenEx⟩
                        clear hJoinEx; sym => fsteps

private theorem dec_expr_one_9_10_wp {M : DecodeModel} {Γ : Env}
    (hU8 : Γ.Has "lk_sf_cur_u8" univCurU8Spec)
    (hU64 : Γ.Has "lk_sf_cur_u64" univCurU64Spec)
    (hDecStr : Γ.Has "lk_sf_dec_string" (univDecStringSpec M))
    (hB : DecodeBaseSpecs M Γ)
    {rt c tbl curI : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (E : ExprOneCtx M rt c tbl curI m Q) (hlt : E.pos < E.bs.length)
    (htag : let t := (E.bs[E.pos]'hlt).toBitVec.setWidth 32; t = 9#32 ∨ t = 10#32) :
    Func.wp Γ lk_sf_dec_expr_one.body (rt, c, tbl, curI, ()) m Q X := by
  dsimp [lk_sf_dec_expr_one]; unfold Func.wp lk_sf_dec_expr_one_body
  refine sf_wp_call_m hU8 univCurU8Spec_mono ?_ (fun _ _ h => h)
  refine ⟨E.buf, E.bs, E.pos, 0#32, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl,
    E.hpos, E.hfit, by have hm0 := E.hm; dsimp only [ExprOneCtx.Ftbl]; framecalc using hm0,
    fun tag pos1 err1 m1 hpos1 hm1 herr1 hu8 => ?_⟩
  have he1 : err1 = 0#32 := herr1.mpr ⟨rfl, by omega⟩
  subst he1
  obtain ⟨_, hu8Eq⟩ := hu8 rfl
  have htagEq : tag = (E.bs[E.pos]'hlt).toBitVec.setWidth 32 := by
    have h1 := univDecU8_of_drop hlt; rw [hu8Eq] at h1
    exact BitVec.eq_of_toNat_eq (Prod.mk.inj (Option.some.inj h1)).1
  rw [← htagEq] at htag
  unfold sfCursorMem at hm1
  sym => fsteps_nogrp; ftactic =>
    rintro ⟨_Jex, ⟨⟩⟩ ⟨hJex, _⟩; dsimp only [Blocks.get] at hJex
    have hJoinEx (ex : BitVec 64) (posF : Nat) (stF : M.St) (exF : Bag) (mF : Mem 64)
        (hposF : posF ≤ E.bs.length) (hpF : M.PreservesRoots E.st stF E.roots)
        (hmF : (M.inv rt stF (bagAdd exF E.roots) ⋆
          sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 posF) 0#32 E.pad ⋆
          bytes E.buf E.bs ⋆ E.Ftbl) mF)
        (hOk : ex ≠ 0#64 → exF = bagSingle ex ∧
          ∃ eM, univDecExprOne E.nvs E.lvs E.evs (E.bs.drop E.pos) = some (eM, E.bs.drop posF) ∧
            M.denExpr stF ex eM) : _Jex (ex, ()) mF := by
      apply hJex; clear hJex
      by_cases hex0 : ex = 0#64
      · subst hex0; unfold sfCursorMem at hmF
        sym => fsteps; ftactic =>
          exact E.hk 0#64 posF 2#32 stF exF _ hposF hpF
            (by dsimp only [ExprOneCtx.Ftbl] at *; unfold sfCursorMem; framecalc)
            (fun h => absurd rfl h)
      · sym => fsteps; ftactic =>
          refine E.hk ex posF 0#32 stF exF mF hposF hpF
            (by dsimp only [ExprOneCtx.Ftbl] at hmF; framecalc using hmF) fun _ =>
            let ⟨h1, h2⟩ := hOk hex0; ⟨rfl, h1, h2⟩
    clear hJex
    rcases htag with rfl | rfl
    · sym => fsteps; ftactic =>
        refine sf_wp_call_m hU64 univCurU64Spec_mono ?_ (fun _ _ h => h)
        refine ⟨E.buf, E.bs, pos1, 0#32, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl, hpos1, E.hfit,
          by unfold sfCursorMem; framecalc using hm1, fun v pos2 err2 m2 hpos2 hm2 herr2 hu64 => ?_⟩
        unfold sfCursorMem at hm2
        by_cases he2 : err2 ≠ 0#32
        · clear hJoinEx
          sym => fsteps; ftactic =>
            exact E.hk 0#64 pos2 err2 E.st bagEmpty m2 hpos2 (DecodeModel.PreservesRoots.refl _ _)
              (by rw [bagAdd_empty_left]; dsimp only [ExprOneCtx.Ftbl] at hm2
                  unfold sfCursorMem; framecalc using hm2) (fun h => absurd rfl h)
        · have he20 : err2 = 0#32 := Classical.not_not.mp he2; subst he20
          obtain ⟨_, hu64Eq⟩ := hu64 rfl
          sym => fsteps; ftactic =>
            refine sf_wp_call_m hB.hNatU64 (lkNatFromU64ObjSpec_mono M) ?_ (fun _ _ h => h)
            refine ⟨E.st, E.roots,
              sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 pos2) 0#32 E.pad ⋆
              bytes E.buf E.bs ⋆ E.Ftbl, by unfold sfCursorMem; framecalc using hm2,
              fun stO exO mO hpO hmO => ?_, fun nv st3 m3 hnvNe hp3 hdenNv hm3 => ?_⟩
            · clear hJoinEx; unfold sfCursorMem at hmO
              sym => fsteps; ftactic =>
                exact E.hk 0#64 pos2 2#32 stO exO _ hpos2 hpO
                  (by dsimp only [ExprOneCtx.Ftbl] at *; unfold sfCursorMem; framecalc)
                  (fun h => absurd rfl h)
            · sym => fsteps; ftactic =>
                refine sf_wp_call_m hB.hLitNat (lkCtor1ObjSpec_mono M _) ?_ (fun _ _ h => h)
                refine ⟨st3, E.roots, .nat v.toNat, .lit (.natVal v.toNat),
                  sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 pos2)
                    0#32 E.pad ⋆ bytes E.buf E.bs ⋆ E.Ftbl, ⟨_, rfl, rfl⟩, hdenNv,
                  by framecalc using hm3,
                  fun stO exO mO hpO hmO => ?_, fun lit st4 m4 hlitNe hp4 hdenLit hm4 => ?_⟩
                · clear hJoinEx; unfold sfCursorMem at hmO
                  sym => fsteps; ftactic =>
                    exact E.hk 0#64 pos2 2#32 stO exO _ hpos2 (hp3.trans hpO)
                      (by dsimp only [ExprOneCtx.Ftbl] at *; unfold sfCursorMem; framecalc)
                      (fun h => absurd rfl h)
                · sym => fsteps; ftactic =>
                    refine sf_wp_call_m hB.hExprLit (lkCtor1ObjSpec_mono M _) ?_ (fun _ _ h => h)
                    refine ⟨st4, E.roots, .lit (.natVal v.toNat), .expr (.lit (.natVal v.toNat)),
                      sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 pos2)
                        0#32 E.pad ⋆ bytes E.buf E.bs ⋆ E.Ftbl, ⟨_, rfl, rfl⟩, hdenLit,
                      by framecalc using hm4,
                      fun stO exO mO hpO hmO => ?_, fun ex st5 m5 hexNe hp5 hdenEx hm5 => ?_⟩
                    · have hgo := hJoinEx 0#64 pos2 stO exO mO hpos2 ((hp3.trans hp4).trans hpO)
                        (by framecalc using hmO) (fun h => absurd rfl h)
                      clear hJoinEx; sym => fsteps
                    · have hdec : univDecExprOne E.nvs E.lvs E.evs (E.bs.drop E.pos) =
                          some (.lit (.natVal v.toNat), E.bs.drop pos2) := by
                        dsimp only [univDecExprOne, bind, Option.bind]; rw [hu8Eq]; dsimp only
                        rw [hu64Eq]; rfl
                      have hgo := hJoinEx ex pos2 st5 (bagSingle ex) m5 hpos2
                        ((hp3.trans hp4).trans hp5) (by framecalc using hm5)
                        fun _ => ⟨rfl, _, hdec, hdenEx⟩
                      clear hJoinEx; sym => fsteps
    · -- Tag 10: lit str
      sym => fsteps; ftactic =>
        refine sf_wp_call_m hDecStr (univDecStringSpec_mono M) ?_ (fun _ _ h => h)
        refine ⟨E.buf, E.bs, pos1, 0#32, E.pad, E.st, E.roots, E.Ftbl, hpos1, E.hfit,
          by unfold sfCursorMem; framecalc using hm1,
          fun s pos2 err2 st2 ex2 m2 hpos2 hp2 hm2 hsOk => ?_⟩
        by_cases hs0 : s = 0#64
        · subst hs0; clear hJoinEx
          sym => fsteps; ftactic =>
            exact E.hk 0#64 pos2 err2 st2 ex2 m2 hpos2 hp2
              (by dsimp only [ExprOneCtx.Ftbl] at hm2; framecalc using hm2) (fun h => absurd rfl h)
        · obtain ⟨_, he20, hex2, strBs, hstrDec, hdenS⟩ := hsOk hs0
          subst he20; subst hex2
          sym => fsteps; ftactic =>
            refine sf_wp_call_m hB.hLitStr (lkCtor1ObjSpec_mono M _) ?_ (fun _ _ h => h)
            refine ⟨st2, E.roots, .str strBs, .lit (.strVal strBs),
              sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 pos2)
                0#32 E.pad ⋆ bytes E.buf E.bs ⋆ E.Ftbl, ⟨_, rfl, rfl⟩, hdenS,
              by framecalc using hm2,
              fun stO exO mO hpO hmO => ?_, fun lit st3 m3 hlitNe hp3 hdenLit hm3 => ?_⟩
            · clear hJoinEx; unfold sfCursorMem at hmO
              sym => fsteps; ftactic =>
                exact E.hk 0#64 pos2 2#32 stO exO _ hpos2 (hp2.trans hpO)
                  (by dsimp only [ExprOneCtx.Ftbl] at *; unfold sfCursorMem; framecalc)
                  (fun h => absurd rfl h)
            · sym => fsteps; ftactic =>
                refine sf_wp_call_m hB.hExprLit (lkCtor1ObjSpec_mono M _) ?_ (fun _ _ h => h)
                refine ⟨st3, E.roots, .lit (.strVal strBs), .expr (.lit (.strVal strBs)),
                  sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 pos2)
                    0#32 E.pad ⋆ bytes E.buf E.bs ⋆ E.Ftbl, ⟨_, rfl, rfl⟩, hdenLit,
                  by framecalc using hm3,
                  fun stO exO mO hpO hmO => ?_, fun ex st4 m4 hexNe hp4 hdenEx hm4 => ?_⟩
                · have hgo := hJoinEx 0#64 pos2 stO exO mO hpos2 ((hp2.trans hp3).trans hpO)
                    (by framecalc using hmO) (fun h => absurd rfl h)
                  clear hJoinEx; sym => fsteps
                · have hdec : univDecExprOne E.nvs E.lvs E.evs (E.bs.drop E.pos) =
                      some (.lit (.strVal strBs), E.bs.drop pos2) := by
                    dsimp only [univDecExprOne, bind, Option.bind]; rw [hu8Eq]; dsimp only
                    rw [hstrDec]; rfl
                  have hgo := hJoinEx ex pos2 st4 (bagSingle ex) m4 hpos2
                    ((hp2.trans hp3).trans hp4) (by framecalc using hm4)
                    fun _ => ⟨rfl, _, hdec, hdenEx⟩
                  clear hJoinEx; sym => fsteps

private theorem dec_expr_one_11_wp {M : DecodeModel} {Γ : Env}
    (hU8 : Γ.Has "lk_sf_cur_u8" univCurU8Spec)
    (hU32 : Γ.Has "lk_sf_cur_u32" univCurU32Spec)
    (hU64 : Γ.Has "lk_sf_cur_u64" univCurU64Spec)
    (hB : DecodeBaseSpecs M Γ)
    {rt c tbl curI : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (E : ExprOneCtx M rt c tbl curI m Q) (hlt : E.pos < E.bs.length)
    (htag : (E.bs[E.pos]'hlt).toBitVec.setWidth 32 = 11#32) :
    Func.wp Γ lk_sf_dec_expr_one.body (rt, c, tbl, curI, ()) m Q X := by
  have hlenN := E.hlenN; have hszN := E.hszN; have hlenE := E.hlenE
  have hszE := E.hszE; have hcurLe := E.hcurLe; have hfitN := E.hfitN; have hfitE := E.hfitE
  dsimp [lk_sf_dec_expr_one]; unfold Func.wp lk_sf_dec_expr_one_body
  refine sf_wp_call_m hU8 univCurU8Spec_mono ?_ (fun _ _ h => h)
  refine ⟨E.buf, E.bs, E.pos, 0#32, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl,
    E.hpos, E.hfit, by have hm0 := E.hm; dsimp only [ExprOneCtx.Ftbl]; framecalc using hm0,
    fun tag pos1 err1 m1 hpos1 hm1 herr1 hu8 => ?_⟩
  have he1 : err1 = 0#32 := herr1.mpr ⟨rfl, by omega⟩
  subst he1
  obtain ⟨_, hu8Eq⟩ := hu8 rfl
  have htagEq : tag = 11#32 := by
    have h1 := univDecU8_of_drop hlt; rw [hu8Eq] at h1
    rw [← htag]; exact BitVec.eq_of_toNat_eq (Prod.mk.inj (Option.some.inj h1)).1
  subst htagEq
  unfold sfCursorMem at hm1
  sym => fsteps_nogrp; ftactic =>
    rintro ⟨_Jex, ⟨⟩⟩ ⟨hJex, _⟩; dsimp only [Blocks.get] at hJex
    have hJoinEx (ex : BitVec 64) (posF : Nat) (stF : M.St) (exF : Bag) (mF : Mem 64)
        (hposF : posF ≤ E.bs.length) (hpF : M.PreservesRoots E.st stF E.roots)
        (hmF : (M.inv rt stF (bagAdd exF E.roots) ⋆
          sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 posF) 0#32 E.pad ⋆
          bytes E.buf E.bs ⋆ E.Ftbl) mF)
        (hOk : ex ≠ 0#64 → exF = bagSingle ex ∧
          ∃ eM, univDecExprOne E.nvs E.lvs E.evs (E.bs.drop E.pos) = some (eM, E.bs.drop posF) ∧
            M.denExpr stF ex eM) : _Jex (ex, ()) mF := by
      apply hJex; clear hJex
      by_cases hex0 : ex = 0#64
      · subst hex0; unfold sfCursorMem at hmF
        sym => fsteps; ftactic =>
          exact E.hk 0#64 posF 2#32 stF exF _ hposF hpF
            (by dsimp only [ExprOneCtx.Ftbl] at *; unfold sfCursorMem; framecalc)
            (fun h => absurd rfl h)
      · sym => fsteps; ftactic =>
          refine E.hk ex posF 0#32 stF exF mF hposF hpF
            (by dsimp only [ExprOneCtx.Ftbl] at hmF; framecalc using hmF) fun _ =>
            let ⟨h1, h2⟩ := hOk hex0; ⟨rfl, h1, h2⟩
    clear hJex
    sym => fsteps; ftactic =>
      refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
      refine ⟨E.buf, E.bs, pos1, 0#32, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl, hpos1, E.hfit,
        by unfold sfCursorMem; framecalc using hm1,
        fun ni32 pos2 err2 m2 hpos2 hm2 herr2 hu1 => ?_⟩
      sym => fsteps; ftactic =>
        refine sf_wp_call_m hU64 univCurU64Spec_mono ?_ (fun _ _ h => h)
        refine ⟨E.buf, E.bs, pos2, err2, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl, hpos2, E.hfit,
          hm2, fun fidx pos3 err3 m3 hpos3 hm3 herr3 hu2 => ?_⟩
        sym => fsteps; ftactic =>
          refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
          refine ⟨E.buf, E.bs, pos3, err3, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl, hpos3,
            E.hfit, hm3, fun si32 pos4 err4 m4 hpos4 hm4 herr4 hu3 => ?_⟩
          let ni : BitVec 64 := ni32.setWidth 64
          let si : BitVec 64 := si32.setWidth 64
          have hniNat : ni.toNat = ni32.toNat := by
            dsimp only [ni]; rw [BitVec.toNat_setWidth,
              Nat.mod_eq_of_lt (Nat.lt_trans ni32.isLt (by decide))]
          have hsiNat : si.toNat = si32.toNat := by
            dsimp only [si]; rw [BitVec.toNat_setWidth,
              Nat.mod_eq_of_lt (Nat.lt_trans si32.isLt (by decide))]
          unfold sfCursorMem at hm4
          obtain ⟨Rnn, hm4Nn⟩ : ∃ Rnn, (cell (t := i32) (c + 24#64) err4 ⋆
              cell64 (tbl + 8#64) E.nn ⋆ Rnn) m4 := by
            dsimp only [ExprOneCtx.Ftbl] at hm4; unfold lkSfDecTablesMem at hm4
            exact ⟨_, by framecalc using hm4⟩
          have hKeep4 : ∃ _ : Unit, _ := ⟨(), hm4⟩; clear hm4
          by_cases hbad : err4 ≠ 0#32 ∨ E.nn.ule ni = true ∨ curI.ule si = true
          · clear hJoinEx
            sym => fsteps_nogrp; ftactic =>
              rintro ⟨_J, ⟨⟩⟩ ⟨hJ, _⟩; dsimp only [Blocks.get] at hJ
              have hFail : _J () m4 := by
                rcases hKeep4 with ⟨_, hm4⟩; clear hm4Nn
                apply hJ; sym => fsteps; ftactic =>
                  exact E.hk 0#64 pos4 1#32 E.st bagEmpty _ hpos4
                    (DecodeModel.PreservesRoots.refl _ _)
                    (by rw [bagAdd_empty_left]; dsimp only [ExprOneCtx.Ftbl] at *
                        unfold sfCursorMem; framecalc) (fun h => absurd rfl h)
              clear hJ hKeep4
              rcases hbad with he4 | h1 | h2
              · sym => fsteps
              · by_cases he4 : err4 ≠ 0#32; · sym => fsteps
                have he40 : err4 = 0#32 := Classical.not_not.mp he4; subst he40; sym => fsteps
              · by_cases he4 : err4 ≠ 0#32; · sym => fsteps
                have he40 : err4 = 0#32 := Classical.not_not.mp he4; subst he40
                by_cases h1 : E.nn.ule ni = true; · sym => fsteps
                have h1f : E.nn.ule ni = false := Bool.eq_false_iff.mpr h1; sym => fsteps
          · have ⟨he4n, hr1⟩ := not_or.mp hbad
            have ⟨h1n, h2n⟩ := not_or.mp hr1
            have he40 : err4 = 0#32 := Classical.not_not.mp he4n; subst he40
            have h1f : E.nn.ule ni = false := Bool.eq_false_iff.mpr h1n
            have h2f : curI.ule si = false := Bool.eq_false_iff.mpr h2n
            have ⟨he30, _⟩ := herr4.mp rfl; have ⟨he20, _⟩ := herr3.mp he30
            have ⟨_, hu1Eq⟩ := hu1 he20; have ⟨_, hu2Eq⟩ := hu2 he30
            have ⟨_, hu3Eq⟩ := hu3 rfl
            have hniLt : ni.toNat < E.nps.length := by
              have : ¬ E.nn.toNat ≤ ni.toNat := by simpa [BitVec.ule, decide_eq_true_eq] using h1f
              omega
            have hsiLtC : si.toNat < curI.toNat := by
              have : ¬ curI.toNat ≤ si.toNat := by simpa [BitVec.ule, decide_eq_true_eq] using h2f
              omega
            have hsiLt : si.toNat < E.eps.length := by omega
            have hdenN0 := E.htdN.2.1 ni.toNat (by omega) hniLt
            have hdenS0 := E.htdE.2.1 si.toNat (by omega) hsiLt
            have hnPos : 0 < E.roots (E.nps[ni.toNat]'hniLt) :=
              E.hsubN _ (bagOfNzList_pos_of_getElem hniLt (M.den_ne_zero E.st _ _ hdenN0))
            have hsPos : 0 < E.roots (E.eps[si.toNat]'hsiLt) :=
              E.hsubE _ (bagOfNzList_pos_of_getElem hsiLt (M.den_ne_zero E.st _ _ hdenS0))
            sym => fsteps_nogrp; ftactic =>
              rintro ⟨_J0, ⟨⟩⟩ ⟨_, _⟩
              sym => fsteps; ftactic =>
                rcases hKeep4 with ⟨_, hm4⟩; clear hm4Nn
                refine sf_wp_call_m hB.hNatU64 (lkNatFromU64ObjSpec_mono M) ?_ (fun _ _ h => h)
                refine ⟨E.st, E.roots,
                  sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 pos4)
                    0#32 E.pad ⋆ bytes E.buf E.bs ⋆ E.Ftbl,
                  by unfold sfCursorMem; framecalc using hm4,
                  fun stO exO mO hpO hmO => ?_, fun nv st5 m5 hnvNe hp5 hdenNv hm5 => ?_⟩
                · clear hJoinEx; unfold sfCursorMem at hmO
                  sym => fsteps; ftactic =>
                    exact E.hk 0#64 pos4 2#32 stO exO _ hpos4 hpO
                      (by dsimp only [ExprOneCtx.Ftbl] at *; unfold sfCursorMem; framecalc)
                      (fun h => absurd rfl h)
                · obtain ⟨Rn5, hmn5⟩ := tbl_name_cell_at hniLt E.hfitNp (m := m5)
                    (by dsimp only [ExprOneCtx.Ftbl] at hm5; framecalc using hm5)
                  have hKeep5 : ∃ _ : Unit, _ := ⟨(), hm5⟩; clear hm5
                  sym => fsteps; ftactic =>
                    rcases hKeep5 with ⟨_, hm5⟩; clear hmn5
                    refine sf_wp_call_m hB.hInc (lkIncObjSpec_mono M) ?_ (fun _ _ h => h)
                    refine ⟨rt, st5, bagAdd (bagSingle nv) E.roots,
                      sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 pos4)
                        0#32 E.pad ⋆ bytes E.buf E.bs ⋆ E.Ftbl, bagAdd_pos_right hnPos,
                      by framecalc using hm5, fun st6 m6 hp6 hm6 => ?_⟩
                    obtain ⟨Rs6, hms6⟩ := tbl_expr_cell_at hsiLt E.hfitEp (m := m6)
                      (by dsimp only [ExprOneCtx.Ftbl] at hm6; framecalc using hm6)
                    have hKeep6 : ∃ _ : Unit, _ := ⟨(), hm6⟩; clear hm6
                    sym => fsteps; ftactic =>
                      rcases hKeep6 with ⟨_, hm6⟩; clear hms6
                      refine sf_wp_call_m hB.hInc (lkIncObjSpec_mono M) ?_ (fun _ _ h => h)
                      refine ⟨rt, st6, bagAdd (bagSingle (E.nps[ni.toNat]'hniLt))
                          (bagAdd (bagSingle nv) E.roots),
                        sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length)
                          (BitVec.ofNat 64 pos4) 0#32 E.pad ⋆ bytes E.buf E.bs ⋆ E.Ftbl,
                        bagAdd_pos_right (bagAdd_pos_right hsPos),
                        by framecalc using hm6, fun st7 m7 hp7 hm7 => ?_⟩
                      have hp57 : M.PreservesRoots E.st st7 E.roots :=
                        (hp5.trans (DecodeModel.PreservesRoots.of_add_right hp6)).trans
                          (DecodeModel.PreservesRoots.of_add_right
                            (DecodeModel.PreservesRoots.of_add_right hp7))
                      have hbag3 : bagAdd (bagSingle (E.eps[si.toNat]'hsiLt))
                          (bagAdd (bagSingle (E.nps[ni.toNat]'hniLt))
                            (bagAdd (bagSingle nv) E.roots)) =
                          bagAdd (bagSingle (E.nps[ni.toNat]'hniLt))
                            (bagAdd (bagSingle nv)
                              (bagAdd (bagSingle (E.eps[si.toNat]'hsiLt)) E.roots)) := by
                        funext q; dsimp only [bagAdd]; omega
                      dsimp only [Arg.val] at hm7; rw [hbag3] at hm7
                      obtain ⟨Rn7, hmn7⟩ := tbl_name_cell_at hniLt E.hfitNp (m := m7)
                        (by dsimp only [ExprOneCtx.Ftbl] at hm7; framecalc using hm7)
                      obtain ⟨Rs7, hms7⟩ := tbl_expr_cell_at hsiLt E.hfitEp (m := m7)
                        (by dsimp only [ExprOneCtx.Ftbl] at hm7; framecalc using hm7)
                      have hKeepS7 : ∃ _ : Unit, _ := ⟨(), hms7⟩
                      have hKeep7 : ∃ _ : Unit, _ := ⟨(), hm7⟩
                      clear hm7 hms7
                      sym => fsteps; ftactic =>
                        clear hmn7; rcases hKeepS7 with ⟨_, hms7⟩
                        sym => fsteps; ftactic =>
                        rcases hKeep7 with ⟨_, hm7⟩; clear hms7
                        refine sf_wp_call_m hB.hExprProj (lkCtor3ObjSpec_mono M _) ?_
                          (fun _ _ h => h)
                        refine ⟨st7, E.roots, .name (E.nvs[ni.toNat]'(by omega)),
                          .nat fidx.toNat, .expr (E.evs[si.toNat]'(by omega)),
                          .expr (.proj (E.nvs[ni.toNat]'(by omega)) fidx.toNat
                            (E.evs[si.toNat]'(by omega))),
                          sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length)
                            (BitVec.ofNat 64 pos4) 0#32 E.pad ⋆ bytes E.buf E.bs ⋆ E.Ftbl,
                          ⟨_, _, _, rfl, rfl, rfl, rfl⟩,
                          hp7.1 _ _ (bagAdd_pos_left (bagSingle_pos _))
                            (hp6.1 _ _ (bagAdd_pos_right hnPos) (hp5.1 _ _ hnPos hdenN0)),
                          hp7.1 _ _ (bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _)))
                            (hp6.1 _ _ (bagAdd_pos_left (bagSingle_pos _)) hdenNv),
                          hp7.1 _ _ (bagAdd_pos_right (bagAdd_pos_right hsPos))
                            (hp6.1 _ _ (bagAdd_pos_right hsPos) (hp5.1 _ _ hsPos hdenS0)),
                          by framecalc using hm7,
                          fun stO exO mO hpO hmO => ?_,
                          fun ex st8 m8 hexNe hp8 hdenEx hm8 => ?_⟩
                        · have hgo := hJoinEx 0#64 pos4 stO exO mO hpos4 (hp57.trans hpO)
                            (by framecalc using hmO) (fun h => absurd rfl h)
                          clear hJoinEx; sym => fsteps
                        · have hdec : univDecExprOne E.nvs E.lvs E.evs (E.bs.drop E.pos) =
                              some (.proj (E.nvs[ni.toNat]'(by omega)) fidx.toNat
                                (E.evs[si.toNat]'(by omega)), E.bs.drop pos4) := by
                            dsimp only [univDecExprOne, bind, Option.bind]
                            rw [hu8Eq]; dsimp only; rw [hu1Eq]; dsimp only
                            rw [hu2Eq]; dsimp only; rw [hu3Eq]; dsimp only
                            have hniSz : ni.toNat < E.nvs.size := by omega
                            have hsiSz : si.toNat < E.evs.size := by omega
                            rw [← hniNat, ← hsiNat, Array.getElem?_eq_getElem hniSz]
                            dsimp only; rw [Array.getElem?_eq_getElem hsiSz]; rfl
                          have hgo := hJoinEx ex pos4 st8 (bagSingle ex) m8 hpos4
                            (hp57.trans hp8) (by framecalc using hm8)
                            fun _ => ⟨rfl, _, hdec, hdenEx⟩
                          clear hJoinEx; sym => fsteps

private theorem dec_expr_one_12_13_inv_wp {M : DecodeModel} {Γ : Env}
    (hU8 : Γ.Has "lk_sf_cur_u8" univCurU8Spec)
    (hU32 : Γ.Has "lk_sf_cur_u32" univCurU32Spec)
    (hNatLimbs : Γ.Has "lk_sf_dec_nat_limbs_expr" (univDecNatLimbsExprSpec M))
    (hB : DecodeBaseSpecs M Γ)
    {rt c tbl curI : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (E : ExprOneCtx M rt c tbl curI m Q) (hlt : E.pos < E.bs.length)
    (htag : let t := (E.bs[E.pos]'hlt).toBitVec.setWidth 32
      t ≠ 0#32 ∧ t ≠ 3#32 ∧ t ≠ 4#32 ∧ t ≠ 5#32 ∧ t ≠ 6#32 ∧ t ≠ 7#32 ∧
      t ≠ 8#32 ∧ t ≠ 9#32 ∧ t ≠ 10#32 ∧ t ≠ 11#32) :
    Func.wp Γ lk_sf_dec_expr_one.body (rt, c, tbl, curI, ()) m Q X := by
  have hlenE := E.hlenE; have hszE := E.hszE; have hcurLe := E.hcurLe; have hfitE := E.hfitE
  dsimp [lk_sf_dec_expr_one]; unfold Func.wp lk_sf_dec_expr_one_body
  refine sf_wp_call_m hU8 univCurU8Spec_mono ?_ (fun _ _ h => h)
  refine ⟨E.buf, E.bs, E.pos, 0#32, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl,
    E.hpos, E.hfit, by have hm0 := E.hm; dsimp only [ExprOneCtx.Ftbl]; framecalc using hm0,
    fun tag pos1 err1 m1 hpos1 hm1 herr1 hu8 => ?_⟩
  have he1 : err1 = 0#32 := herr1.mpr ⟨rfl, by omega⟩
  subst he1
  obtain ⟨_, hu8Eq⟩ := hu8 rfl
  have htagEq : tag = (E.bs[E.pos]'hlt).toBitVec.setWidth 32 := by
    have h1 := univDecU8_of_drop hlt; rw [hu8Eq] at h1
    exact BitVec.eq_of_toNat_eq (Prod.mk.inj (Option.some.inj h1)).1
  rw [← htagEq] at htag
  rcases htag with ⟨hne0, hne3, hne4, hne5, hne6, hne7, hne8, hne9, hne10, hne11⟩
  unfold sfCursorMem at hm1
  sym => fsteps_nogrp; ftactic =>
    rintro ⟨_Jex, ⟨⟩⟩ ⟨hJex, _⟩; dsimp only [Blocks.get] at hJex
    have hJoinEx (ex : BitVec 64) (posF : Nat) (stF : M.St) (exF : Bag) (mF : Mem 64)
        (hposF : posF ≤ E.bs.length) (hpF : M.PreservesRoots E.st stF E.roots)
        (hmF : (M.inv rt stF (bagAdd exF E.roots) ⋆
          sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 posF) 0#32 E.pad ⋆
          bytes E.buf E.bs ⋆ E.Ftbl) mF)
        (hOk : ex ≠ 0#64 → exF = bagSingle ex ∧
          ∃ eM, univDecExprOne E.nvs E.lvs E.evs (E.bs.drop E.pos) = some (eM, E.bs.drop posF) ∧
            M.denExpr stF ex eM) : _Jex (ex, ()) mF := by
      apply hJex; clear hJex
      by_cases hex0 : ex = 0#64
      · subst hex0; unfold sfCursorMem at hmF
        sym => fsteps; ftactic =>
          exact E.hk 0#64 posF 2#32 stF exF _ hposF hpF
            (by dsimp only [ExprOneCtx.Ftbl] at *; unfold sfCursorMem; framecalc)
            (fun h => absurd rfl h)
      · sym => fsteps; ftactic =>
          refine E.hk ex posF 0#32 stF exF mF hposF hpF
            (by dsimp only [ExprOneCtx.Ftbl] at hmF; framecalc using hmF) fun _ =>
            let ⟨h1, h2⟩ := hOk hex0; ⟨rfl, h1, h2⟩
    clear hJex
    by_cases ht12 : tag = 12#32
    · subst ht12; clear hJoinEx
      sym => fsteps; ftactic =>
        refine sf_wp_call_m hNatLimbs (univDecNatLimbsExprSpec_mono M) ?_ (fun _ _ h => h)
        refine ⟨E.buf, E.bs, pos1, E.pad, E.st, E.roots, E.Ftbl, hpos1, E.hfit,
          by unfold sfCursorMem; framecalc using hm1,
          fun ex pos2 err2 st2 ex2 m2 hpos2 hp2 hm2 hexOk => ?_⟩
        sym => fsteps; ftactic =>
          refine E.hk ex pos2 err2 st2 ex2 m2 hpos2 hp2
            (by dsimp only [ExprOneCtx.Ftbl] at hm2; framecalc using hm2) fun hne => ?_
          obtain ⟨he20, hex2, nl, bs1, ls, hnlLe, hu32Eq, hlimbsEq, hdenEx⟩ := hexOk hne
          refine ⟨he20, hex2, .lit (.natVal (univLimbsToNat ls)), ?_, hdenEx⟩
          dsimp only [univDecExprOne, bind, Option.bind]; rw [hu8Eq]; dsimp only
          rw [hu32Eq]; dsimp only
          rw [ite_eq_right (by omega : ¬ nl > 4096), hlimbsEq]; rfl
    · by_cases ht13 : tag = 13#32
      · subst ht13
        sym => fsteps; ftactic =>
          refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
          refine ⟨E.buf, E.bs, pos1, 0#32, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl, hpos1,
            E.hfit, by unfold sfCursorMem; framecalc using hm1,
            fun ei32 pos2 err2 m2 hpos2 hm2 herr2 hu32 => ?_⟩
          let ei : BitVec 64 := ei32.setWidth 64
          have heiNat : ei.toNat = ei32.toNat := by
            dsimp only [ei]; rw [BitVec.toNat_setWidth,
              Nat.mod_eq_of_lt (Nat.lt_trans ei32.isLt (by decide))]
          unfold sfCursorMem at hm2
          by_cases hbad : err2 ≠ 0#32 ∨ curI.ule ei = true
          · clear hJoinEx
            sym => fsteps_nogrp; ftactic =>
              rintro ⟨_J, ⟨⟩⟩ ⟨hJ, _⟩; dsimp only [Blocks.get] at hJ
              have hFail : _J () m2 := by
                apply hJ; sym => fsteps; ftactic =>
                  exact E.hk 0#64 pos2 1#32 E.st bagEmpty _ hpos2
                    (DecodeModel.PreservesRoots.refl _ _)
                    (by rw [bagAdd_empty_left]; dsimp only [ExprOneCtx.Ftbl] at *
                        unfold sfCursorMem; framecalc) (fun h => absurd rfl h)
              clear hJ
              rcases hbad with he2 | hge
              · sym => fsteps
              · by_cases he2 : err2 ≠ 0#32; · sym => fsteps
                have he20 : err2 = 0#32 := Classical.not_not.mp he2; subst he20; sym => fsteps
          · have ⟨he2n, hgen⟩ := not_or.mp hbad
            have he20 : err2 = 0#32 := Classical.not_not.mp he2n; subst he20
            have hgeF : curI.ule ei = false := Bool.eq_false_iff.mpr hgen
            have heiLtC : ei.toNat < curI.toNat := by
              have : ¬ curI.toNat ≤ ei.toNat := by simpa [BitVec.ule, decide_eq_true_eq] using hgeF
              omega
            have heiLt : ei.toNat < E.eps.length := by omega
            have ⟨_, hu32Eq⟩ := hu32 rfl
            have hdenE0 := E.htdE.2.1 ei.toNat (by omega) heiLt
            have hePos : 0 < E.roots (E.eps[ei.toNat]'heiLt) :=
              E.hsubE _ (bagOfNzList_pos_of_getElem heiLt (M.den_ne_zero E.st _ _ hdenE0))
            obtain ⟨Re2, hme2⟩ : ∃ Re2, (cell (t := i32) (c + 24#64) 0#32 ⋆
                cell64 (tbl + 32#64) E.ep ⋆
                cell64 (E.ep + ei * 8#64) (E.eps[ei.toNat]'heiLt) ⋆ Re2) m2 := by
              have h1 := univ_array64_cell_at heiLt (by omega)
                (R := M.inv rt E.st E.roots ⋆ cell64 c E.buf ⋆
                  cell64 (c + 8#64) (BitVec.ofNat 64 E.bs.length) ⋆
                  cell64 (c + 16#64) (BitVec.ofNat 64 pos2) ⋆ cell (t := i32) (c + 24#64) 0#32 ⋆
                  cell (t := i32) (c + 28#64) E.pad ⋆ bytes E.buf E.bs ⋆
                  lkSfDecTablesMem tbl E.np E.nn E.lp E.nl E.ep E.ne ⋆
                  array64 E.np E.nps ⋆ array64 E.lp E.lps ⋆ E.R)
                (m := m2) (by dsimp only [ExprOneCtx.Ftbl] at hm2; framecalc using hm2)
              rw [← sfBv64MulEq ei 8 (by decide) (by omega)] at h1
              unfold lkSfDecTablesMem at h1; exact ⟨_, by framecalc using h1⟩
            have hKeep2 : ∃ _ : Unit, _ := ⟨(), hm2⟩; clear hm2
            sym => fsteps_nogrp; ftactic =>
              rintro ⟨_J0, ⟨⟩⟩ ⟨_, _⟩
              sym => fsteps; ftactic =>
                rcases hKeep2 with ⟨_, hm2⟩; clear hme2
                refine sf_wp_call_m hB.hInc (lkIncObjSpec_mono M) ?_ (fun _ _ h => h)
                refine ⟨rt, E.st, E.roots,
                  sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 pos2)
                    0#32 E.pad ⋆ bytes E.buf E.bs ⋆ E.Ftbl, hePos,
                  by unfold sfCursorMem; framecalc using hm2, fun st3 m3 hp3 hm3 => ?_⟩
                sym => fsteps; ftactic =>
                  refine sf_wp_call_scalar hB.hListNil ?_
                  obtain ⟨st4, hp4, hdenMd, hm4⟩ := M.scalar_intro rt st3
                    (bagAdd (bagSingle (E.eps[ei.toNat]'heiLt)) E.roots) 1#64 .mdataNil
                    (sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 pos2)
                      0#32 E.pad ⋆ bytes E.buf E.bs ⋆ E.Ftbl) m3 LkDecScalarVal.mdataNil
                    (by framecalc using hm3)
                  obtain ⟨Re4, hme4⟩ := tbl_expr_cell_at heiLt E.hfitEp (m := m3)
                    (by dsimp only [ExprOneCtx.Ftbl] at hm4; framecalc using hm4)
                  have hp34 : M.PreservesRoots E.st st4 E.roots :=
                    hp3.trans (DecodeModel.PreservesRoots.of_add_right hp4)
                  have hKeep4 : ∃ _ : Unit, _ := ⟨(), hm4⟩; clear hm4
                  sym => fsteps; ftactic =>
                    rcases hKeep4 with ⟨_, hm4⟩; clear hme4
                    refine sf_wp_call_m hB.hExprMdata (lkCtor2ObjSpec_mono M _) ?_
                      (fun _ _ h => h)
                    refine ⟨st4, E.roots, .mdataNil, .expr (E.evs[ei.toNat]'(by omega)),
                      .expr (.mdata [] (E.evs[ei.toNat]'(by omega))),
                      sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 pos2)
                        0#32 E.pad ⋆ bytes E.buf E.bs ⋆ E.Ftbl, ⟨_, rfl, rfl, rfl⟩,
                      hdenMd, hp4.1 _ _ (bagAdd_pos_left (bagSingle_pos _))
                        (hp3.1 _ _ hePos hdenE0), by framecalc using hm4,
                      fun stO exO mO hpO hmO => ?_, fun ex st5 m5 hexNe hp5 hdenEx hm5 => ?_⟩
                    · have hgo := hJoinEx 0#64 pos2 stO exO mO hpos2 (hp34.trans hpO)
                        (by framecalc using hmO) (fun h => absurd rfl h)
                      clear hJoinEx; sym => fsteps
                    · have hdec : univDecExprOne E.nvs E.lvs E.evs (E.bs.drop E.pos) =
                          some (.mdata [] (E.evs[ei.toNat]'(by omega)), E.bs.drop pos2) := by
                        dsimp only [univDecExprOne, bind, Option.bind]
                        rw [hu8Eq]; dsimp only; rw [hu32Eq]; dsimp only
                        have heiSz : ei.toNat < E.evs.size := by omega
                        rw [← heiNat, Array.getElem?_eq_getElem heiSz]; rfl
                      have hgo := hJoinEx ex pos2 st5 (bagSingle ex) m5 hpos2 (hp34.trans hp5)
                        (by framecalc using hm5) fun _ => ⟨rfl, _, hdec, hdenEx⟩
                      clear hJoinEx; sym => fsteps
      · -- Invalid tag: fail closed
        clear hJoinEx
        sym => fsteps; ftactic =>
          exact E.hk 0#64 pos1 1#32 E.st bagEmpty _ hpos1 (DecodeModel.PreservesRoots.refl _ _)
            (by rw [bagAdd_empty_left]; dsimp only [ExprOneCtx.Ftbl] at *
                unfold sfCursorMem; framecalc) (fun h => absurd rfl h)

public section

theorem lk_sf_dec_expr_one_univ_wp (M : DecodeModel) (Γ : Env)
    (hU8 : Γ.Has "lk_sf_cur_u8" univCurU8Spec)
    (hU32 : Γ.Has "lk_sf_cur_u32" univCurU32Spec)
    (hU64 : Γ.Has "lk_sf_cur_u64" univCurU64Spec)
    (hDecStr : Γ.Has "lk_sf_dec_string" (univDecStringSpec M))
    (hIdx : Γ.Has "lk_sf_dec_idx_list" (univDecIdxListSpec M))
    (hNatLimbs : Γ.Has "lk_sf_dec_nat_limbs_expr" (univDecNatLimbsExprSpec M))
    (hB : DecodeBaseSpecs M Γ) :
    ∀ xs m Q X, univDecExprOneSpec M xs m Q X →
      Func.wp Γ lk_sf_dec_expr_one.body xs m Q X := by
  rintro ⟨rt, c, tbl, curI, ⟨⟩⟩ m Q X
    ⟨buf, bs, pos, pad, st, np, nn, lp, nl, ep, ne, nps, lps, eps, nvs, lvs, evs, roots, R,
     h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, hm, hk⟩
  let E : ExprOneCtx M rt c tbl curI m Q :=
    ⟨buf, bs, pos, pad, st, np, nn, lp, nl, ep, ne, nps, lps, eps, nvs, lvs, evs, roots, R,
     h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, hm, hk⟩
  by_cases hlt : pos < bs.length
  · let t := (bs[pos]'hlt).toBitVec.setWidth 32
    by_cases hlow : t = 0#32 ∨ t = 3#32 ∨ t = 4#32
    · exact dec_expr_one_0_3_4_wp hU8 hU32 hU64 hIdx hB E hlt hlow
    · by_cases ht5 : t = 5#32
      · exact dec_expr_one_5_wp hU8 hU32 hB E hlt ht5
      · by_cases ht6 : t = 6#32
        · exact dec_expr_one_6_wp hU8 hU32 hB E hlt ht6
        · by_cases ht7 : t = 7#32
          · exact dec_expr_one_7_wp hU8 hU32 hB E hlt ht7
          · by_cases ht8 : t = 8#32
            · by_cases h8ok : let8HeaderOk nn.toNat curI.toNat (bs.drop (pos + 1))
              · exact dec_expr_one_8_ok_wp hU8 hU32 hB E hlt ht8 h8ok
              · exact dec_expr_one_8_bad_wp hU8 hU32 E hlt ht8 h8ok
            · by_cases ht910 : t = 9#32 ∨ t = 10#32
              · exact dec_expr_one_9_10_wp hU8 hU64 hDecStr hB E hlt ht910
              · by_cases ht11 : t = 11#32
                · exact dec_expr_one_11_wp hU8 hU32 hU64 hB E hlt ht11
                · have hhi : t ≠ 0#32 ∧ t ≠ 3#32 ∧ t ≠ 4#32 ∧ t ≠ 5#32 ∧ t ≠ 6#32 ∧ t ≠ 7#32 ∧
                      t ≠ 8#32 ∧ t ≠ 9#32 ∧ t ≠ 10#32 ∧ t ≠ 11#32 := by
                    have ⟨a, b⟩ := not_or.mp hlow; have ⟨c1, d⟩ := not_or.mp b
                    have ⟨e1, f⟩ := not_or.mp ht910
                    exact ⟨a, c1, d, ht5, ht6, ht7, ht8, e1, f, ht11⟩
                  exact dec_expr_one_12_13_inv_wp hU8 hU32 hNatLimbs hB E hlt hhi
  · exact dec_expr_one_eof_wp hU8 E (Nat.le_of_not_lt hlt)

/-! ## 2. Universal `∀ bs` Expression-Table Decoder (`lk_sf_dec_exprs`) -/

@[expose] def univDecExprsSpec (M : DecodeModel) : Spec [i64, i64, i64] [i32] :=
  fun (rt, c, tbl, ()) m Q _ =>
    ∃ (buf : BitVec 64) (bs : List UInt8) (pos : Nat) (pad : BitVec 32)
      (st : M.St) (np nn lp nl ep ne : BitVec 64)
      (nps lps : List (BitVec 64)) (nvs : Array LkName) (lvs : Array LkLevel)
      (rest : Bag) (R : Mem 64 → Prop),
      pos ≤ bs.length ∧ bs.length < 2 ^ 64 ∧
      nn.toNat * 8 < 2 ^ 64 ∧ nl.toNat * 8 < 2 ^ 64 ∧ ne.toNat * 8 < 2 ^ 64 ∧
      nps.length = nn.toNat ∧ nvs.size = nn.toNat ∧
      lps.length = nl.toNat ∧ lvs.size = nl.toNat ∧
      TableDen M st nps nvs LkDecVal.name ∧ TableDen M st lps lvs LkDecVal.level ∧
      (∀ q, 0 < bagOfNzList nps q → 0 < rest q) ∧
      (∀ q, 0 < bagOfNzList lps q → 0 < rest q) ∧
      (M.inv rt st rest ⋆
        sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos) 0#32 pad ⋆
        bytes buf bs ⋆ lkSfDecTablesMem tbl np nn lp nl ep ne ⋆
        array64 np nps ⋆ array64 lp lps ⋆ array64 ep (List.replicate ne.toNat 0#64) ⋆ R) m ∧
      ∀ (ok : BitVec 32) (pos' : Nat) (err' : BitVec 32) (st' : M.St)
        (eps' : List (BitVec 64)) (extra : Bag) (m' : Mem 64),
        pos' ≤ bs.length → eps'.length = ne.toNat → M.PreservesRoots st st' rest →
        (M.inv rt st' (bagAdd extra (bagAdd (bagOfNzList eps') rest)) ⋆
          sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos') err' pad ⋆
          bytes buf bs ⋆ lkSfDecTablesMem tbl np nn lp nl ep ne ⋆
          array64 np nps ⋆ array64 lp lps ⋆ array64 ep eps' ⋆ R) m' →
        (ok ≠ 0#32 → err' = 0#32 ∧ extra = bagEmpty ∧
          ∃ (evs : Array LkExpr), evs.size = ne.toNat ∧
            TableDen M st' eps' evs LkDecVal.expr ∧
            univDecExprsAux nvs lvs ne.toNat #[] (bs.drop pos) = some (evs, bs.drop pos')) →
        Q (ok, ()) m'

theorem univDecExprsSpec_mono (M : DecodeModel) : SfSpecMono (univDecExprsSpec M) := by
  rintro ⟨rt, c, tbl, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨buf, bs, pos, pad, st, np, nn, lp, nl, ep, ne, nps, lps, nvs, lvs, rest, R,
     h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hm, hk⟩ imp
  exact ⟨buf, bs, pos, pad, st, np, nn, lp, nl, ep, ne, nps, lps, nvs, lvs, rest, R,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hm,
    fun ok pos' err' st' eps' ex m' a b c d e => imp _ _ (hk ok pos' err' st' eps' ex m' a b c d e)⟩

private theorem univDecExprsAux_concat (names : Array LkName) (levels : Array LkLevel) :
    ∀ (k1 k2 : Nat) (acc : Array LkExpr) (bs0 bs1 bs2 : List UInt8) (a1 a2 : Array LkExpr),
      univDecExprsAux names levels k1 acc bs0 = some (a1, bs1) →
      univDecExprsAux names levels k2 a1 bs1 = some (a2, bs2) →
      univDecExprsAux names levels (k1 + k2) acc bs0 = some (a2, bs2)
  | 0, k2, acc, bs0, bs1, bs2, a1, a2, h1, h2 => by
    simp only [univDecExprsAux, Option.some.injEq, Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl⟩; simpa using h2
  | k1 + 1, k2, acc, bs0, bs1, bs2, a1, a2, h1, h2 => by
    rw [show k1 + 1 + k2 = (k1 + k2) + 1 by omega]
    dsimp only [univDecExprsAux, bind, Option.bind] at h1 ⊢
    cases he : univDecExprOne names levels acc bs0 with
    | none => rw [he] at h1; cases h1
    | some p1 =>
      rw [he] at h1; dsimp only at h1 ⊢
      exact univDecExprsAux_concat names levels k1 k2 (acc.push p1.1) p1.2 bs1 bs2 a1 a2 h1 h2

theorem lk_sf_dec_exprs_univ_wp (M : DecodeModel) (Γ : Env)
    (hOne : Γ.Has "lk_sf_dec_expr_one" (univDecExprOneSpec M)) :
    ∀ xs m Q X, univDecExprsSpec M xs m Q X →
      Func.wp Γ lk_sf_dec_exprs.body xs m Q X := by
  dsimp [lk_sf_dec_exprs]
  rintro ⟨rt, c, tbl, ⟨⟩⟩ m Q X
    ⟨buf, bs, pos, pad, st, np, nn, lp, nl, ep, ne, nps, lps, nvs, lvs, rest, R,
     hpos, hfit, hfitN, hfitL, hfitE, hlenN, hszN, hlenL, hszL, htdN, htdL, hsubN, hsubL, hm, hk⟩
  unfold Func.wp lk_sf_dec_exprs_body
  let Ftbl := lkSfDecTablesMem tbl np nn lp nl ep ne ⋆ array64 np nps ⋆ array64 lp lps ⋆ R
  refine wp_while_record_mem (ts := [i64]) (α := BitVec 64)
    (fun i => (i, ())) (fun i => ne.toNat - i.toNat)
    (fun i ml => ∃ (stL : M.St) (posL : Nat) (epsL : List (BitVec 64)) (evsL : Array LkExpr),
      i.toNat ≤ ne.toNat ∧ posL ≤ bs.length ∧
      epsL.length = ne.toNat ∧ evsL.size = i.toNat ∧
      M.PreservesRoots st stL rest ∧ TableDen M stL epsL evsL LkDecVal.expr ∧
      univDecExprsAux nvs lvs i.toNat #[] (bs.drop pos) = some (evsL, bs.drop posL) ∧
      (M.inv rt stL (bagAdd (bagOfNzList epsL) rest) ⋆
        sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 posL) 0#32 pad ⋆
        bytes buf bs ⋆ array64 ep epsL ⋆ Ftbl) ml)
    (fun _L hL => by
      dsimp only [wp, vals, Arg.val]
      refine hL 0#64 m ⟨st, pos, List.replicate ne.toNat 0#64, #[], Nat.zero_le _, hpos,
        List.length_replicate, rfl, DecodeModel.PreservesRoots.refl _ _,
        TableDen.init M st ne.toNat LkDecVal.expr, rfl, ?_⟩
      rw [bagOfNzList_replicate_zero, bagAdd_empty_left]; dsimp only [Ftbl]; framecalc using hm)
    fun _L i ml ⟨stL, posL, epsL, evsL, hile, hposL, hlenE, hszE, hpL, htdE, hdecL, hml⟩ ih => ?_
  dsimp only [Blocks.get] at hile hposL hlenE hszE hpL htdE hdecL hml ⊢
  obtain ⟨Rne, hmlNe⟩ : ∃ Rne, (cell64 (tbl + 40#64) ne ⋆ Rne) ml := by
    dsimp only [Ftbl] at hml; unfold lkSfDecTablesMem at hml; exact ⟨_, by framecalc using hml⟩
  by_cases hilt : i.toNat < ne.toNat
  · have hult : i.ult ne = true := by simp [BitVec.ult, hilt]
    have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hm8 : i * 8#64 = BitVec.ofNat 64 (i.toNat * 8) := sfBv64MulEq i 8 (by decide) (by omega)
    let curRoots := bagAdd (bagOfNzList epsL) rest
    sym => fsteps; ftactic =>
      refine sf_wp_call_m hOne (univDecExprOneSpec_mono M) ?_ (fun _ _ h => h)
      refine ⟨buf, bs, posL, pad, stL, np, nn, lp, nl, ep, ne, nps, lps, epsL, nvs, lvs, evsL,
        curRoots, R, hposL, hfit, hfitN, hfitL, hfitE, hlenN, hszN, hlenL, hszL, hlenE, hszE,
        hile, htdN.preserve hsubN hpL.1, htdL.preserve hsubL hpL.1, htdE,
        fun _ h => bagAdd_pos_right (hsubN _ h), fun _ h => bagAdd_pos_right (hsubL _ h),
        fun _ h => bagAdd_pos_left h,
        by dsimp only [Ftbl] at hml; framecalc using hml,
        fun ex pos1 err1 st1 ex1 m1 hpos1 hp1 hm1 hexOk => ?_⟩
      by_cases hex0 : ex = 0#64
      · subst hex0; clear ih
        sym => fsteps; ftactic =>
          exact hk 0#32 pos1 err1 st1 epsL ex1 m1 hpos1 hlenE
            (hpL.trans (DecodeModel.PreservesRoots.of_add_right hp1))
            (by framecalc using hm1) (fun h => absurd rfl h)
      · obtain ⟨he10, hex1, eM, hdec1, hdenEx⟩ := hexOk hex0
        subst he10; subst hex1
        have hiLt : i.toNat < epsL.length := by omega
        have hcell := univ_array64_cell_at hiLt (by omega)
          (R := M.inv rt st1 (bagAdd (bagSingle ex) curRoots) ⋆
            sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos1) 0#32 pad ⋆
            bytes buf bs ⋆ Ftbl) (m := m1) (by dsimp only [Ftbl]; framecalc using hm1)
        rw [← hm8] at hcell; dsimp only [Ftbl] at hcell; unfold lkSfDecTablesMem at hcell
        have hNext : ∃ _ : Unit, ∀ y my, ne.toNat - y.toNat < ne.toNat - i.toNat →
            (∃ stY posY epsY evsY, y.toNat ≤ ne.toNat ∧ posY ≤ bs.length ∧
              epsY.length = ne.toNat ∧ evsY.size = y.toNat ∧
              M.PreservesRoots st stY rest ∧ TableDen M stY epsY evsY LkDecVal.expr ∧
              univDecExprsAux nvs lvs y.toNat #[] (bs.drop pos) = some (evsY, bs.drop posY) ∧
              (M.inv rt stY (bagAdd (bagOfNzList epsY) rest) ⋆
                sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 posY) 0#32 pad ⋆
                bytes buf bs ⋆ array64 ep epsY ⋆ Ftbl) my) → _L (y, ()) my := ⟨(), ih⟩
        clear ih hml hm1
        sym => fsteps_nogrp; ftactic =>
          rename_i m2 hm2; rcases hNext with ⟨_, ih⟩
          have hset := univ_array64_set_at hiLt (v := ex) (by omega)
            (R := M.inv rt st1 (bagAdd (bagSingle ex) curRoots) ⋆
              sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos1) 0#32 pad ⋆
              bytes buf bs ⋆ Ftbl) (m := m2)
            (by dsimp only [Ftbl]; unfold lkSfDecTablesMem; rw [← hm8]; framecalc using hm2)
          have hbagEq := bagOfNzList_set_zero hiLt (htdE.2.2 i.toNat hiLt (by omega)) hex0
          have htdNext : TableDen M st1 (epsL.set i.toNat ex) (evsL.push eM) LkDecVal.expr := by
            rw [← hszE]
            exact (htdE.preserve (fun _ hq => bagAdd_pos_left hq) hp1.1).push (by omega) hdenEx
          have hdecStep : univDecExprsAux nvs lvs 1 evsL (bs.drop posL) =
              some (evsL.push eM, bs.drop pos1) := by
            dsimp only [univDecExprsAux, bind, Option.bind]; rw [hdec1]
          exact ih (i + 1#64) m2 (by rw [hi1]; omega)
            ⟨st1, pos1, epsL.set i.toNat ex, evsL.push eM, by rw [hi1]; omega, hpos1,
              by simp [hlenE], by simp [hszE, hi1],
              hpL.trans (DecodeModel.PreservesRoots.of_add_right hp1), htdNext,
              by rw [hi1]; exact univDecExprsAux_concat nvs lvs i.toNat 1 #[] (bs.drop pos)
                  (bs.drop posL) (bs.drop pos1) evsL (evsL.push eM) hdecL hdecStep,
              by rw [hbagEq, bagAdd_assoc]; framecalc using hset⟩
  · have hult : i.ult ne = false := by simp [BitVec.ult, hilt]
    have hiEq : i.toNat = ne.toNat := by omega
    rw [hiEq] at hszE hdecL; clear ih
    sym => fsteps; ftactic =>
      exact hk 1#32 posL 0#32 stL epsL bagEmpty ml hposL hlenE hpL
        (by rw [bagAdd_empty_left]; dsimp only [Ftbl] at hml; framecalc using hml)
        fun _ => ⟨rfl, rfl, evsL, hszE, htdE, hdecL⟩

end

#assert_std3 univDecExprOneSpec
#assert_std3 univDecExprOneSpec_mono
#assert_std3 lk_sf_dec_expr_one_univ_wp
#assert_std3 univDecExprsSpec
#assert_std3 univDecExprsSpec_mono
#assert_std3 lk_sf_dec_exprs_univ_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp4
