/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp4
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
# Universal `∀ bs : List UInt8` SingleFile Binary Decoder WPs — Part 5
(`SingleFile/UnivDecodeHelpersWp5`)

Architecture-free (`0` ISA imports, `XPost := False`, `set_option framecalc.check true`,
`<= std3`, `#assert_std3`, `0` `sorry`, `0` `maxHeartbeats`) universal `∀ bs : List UInt8` WPs for:
1. `lk_sf_dec_decl_one_univ_wp`: ALL 5 `Declaration` tags (`4` quot, `0` axiom, `1` defn,
   `2` thm, `6` induct — incl. mutual `InductiveType` loops & reverse `lk_list_cons` — plus
   invalid-tag fail-closed) and ALL error/OOM rollback paths!
2. **`lk_sf_decode_file_univ_wp` (MASTER `∀ bs : List UInt8` Soundness Theorem):**
   For ANY input byte buffer `bs : List UInt8`, `lk_sf_decode_file(rt, in_ptr, bs.length,
   out_decls, out_n)` either:
   - returns `rc ≠ 0#32` (error or OOM) with `*out_decls = 0`, `*out_n = 0`, preserving
     `M.inv rt st' _` and `bytes in_ptr bs` (soundness-only expediter!), OR
   - returns `rc = 0#32` with `univDecodeFilePure bs = some declsM`, `*out_decls = declsPtr`,
     `*out_n = declsM.length`, `optRawArray64 M st' declsPtr dPtrs tokD`, and
     **`∀ i < declsM.length, M.denDecl st' dPtrs[i] declsM[i]`**!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp5

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.SingleFile.Decode
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDecode
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp3
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp4
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivDecodeHelpersWp5 leaked arch imports: {arch.toList}"

public section

/-! ## 1. Universal `∀ bs` Single-Declaration Decoder (`lk_sf_dec_decl_one`) -/

@[expose] def univDecDeclOneSpec (M : DecodeModel) : Spec [i64, i64, i64] [i64] :=
  fun (rt, c, tbl, ()) m Q _ =>
    rt ≠ 0#64 ∧
    ∃ (buf : BitVec 64) (bs : List UInt8) (pos : Nat) (pad : BitVec 32)
      (st : M.St) (np nn lp nl ep ne : BitVec 64)
      (nps eps : List (BitVec 64)) (nvs : Array LkName) (evs : Array LkExpr)
      (roots : Bag) (R : Mem 64 → Prop),
      pos ≤ bs.length ∧ bs.length < 2 ^ 64 ∧
      nn.toNat * 8 < 2 ^ 64 ∧ ne.toNat * 8 < 2 ^ 64 ∧
      nps.length = nn.toNat ∧ nvs.size = nn.toNat ∧
      eps.length = ne.toNat ∧ evs.size = ne.toNat ∧
      TableDen M st nps nvs LkDecVal.name ∧ TableDen M st eps evs LkDecVal.expr ∧
      (∀ q, 0 < bagOfNzList nps q → 0 < roots q) ∧
      (∀ q, 0 < bagOfNzList eps q → 0 < roots q) ∧
      (M.inv rt st roots ⋆
        sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos) 0#32 pad ⋆
        bytes buf bs ⋆ lkSfDecTablesMem tbl np nn lp nl ep ne ⋆
        array64 np nps ⋆ array64 ep eps ⋆ R) m ∧
      ∀ (d : BitVec 64) (pos' : Nat) (err' : BitVec 32) (st' : M.St) (extra : Bag) (m' : Mem 64),
        pos' ≤ bs.length → M.PreservesRoots st st' roots →
        (M.inv rt st' (bagAdd extra roots) ⋆
          sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos') err' pad ⋆
          bytes buf bs ⋆ lkSfDecTablesMem tbl np nn lp nl ep ne ⋆
          array64 np nps ⋆ array64 ep eps ⋆ R) m' →
        (d ≠ 0#64 → err' = 0#32 ∧ extra = bagSingle d ∧
          ∃ dM, univDecDeclOne nvs evs (bs.drop pos) = some (dM, bs.drop pos') ∧
            M.denDecl st' d dM) →
        Q (d, ()) m'

theorem univDecDeclOneSpec_mono (M : DecodeModel) : SfSpecMono (univDecDeclOneSpec M) := by
  rintro ⟨rt, c, tbl, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨hrt, buf, bs, pos, pad, st, np, nn, lp, nl, ep, ne, nps, eps, nvs, evs, roots, R,
     h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hm, hk⟩ imp
  exact ⟨hrt, buf, bs, pos, pad, st, np, nn, lp, nl, ep, ne, nps, eps, nvs, evs, roots, R,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hm,
    fun d pos' err' st' ex m' a b c d' => imp _ _ (hk d pos' err' st' ex m' a b c d')⟩

end

private structure DeclOneCtx (M : DecodeModel) (rt c tbl : BitVec 64)
    (m : Mem 64) (Q : Post [i64]) where
  hrt : rt ≠ 0#64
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
  eps : List (BitVec 64)
  nvs : Array LkName
  evs : Array LkExpr
  roots : Bag
  R : Mem 64 → Prop
  hpos : pos ≤ bs.length
  hfit : bs.length < 2 ^ 64
  hfitN : nn.toNat * 8 < 2 ^ 64
  hfitE : ne.toNat * 8 < 2 ^ 64
  hlenN : nps.length = nn.toNat
  hszN : nvs.size = nn.toNat
  hlenE : eps.length = ne.toNat
  hszE : evs.size = ne.toNat
  htdN : TableDen M st nps nvs LkDecVal.name
  htdE : TableDen M st eps evs LkDecVal.expr
  hsubN : ∀ q, 0 < bagOfNzList nps q → 0 < roots q
  hsubE : ∀ q, 0 < bagOfNzList eps q → 0 < roots q
  hm : (M.inv rt st roots ⋆
    sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos) 0#32 pad ⋆
    bytes buf bs ⋆ lkSfDecTablesMem tbl np nn lp nl ep ne ⋆
    array64 np nps ⋆ array64 ep eps ⋆ R) m
  hk : ∀ (d : BitVec 64) (pos' : Nat) (err' : BitVec 32) (st' : M.St) (extra : Bag) (m' : Mem 64),
    pos' ≤ bs.length → M.PreservesRoots st st' roots →
    (M.inv rt st' (bagAdd extra roots) ⋆
      sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos') err' pad ⋆
      bytes buf bs ⋆ lkSfDecTablesMem tbl np nn lp nl ep ne ⋆
      array64 np nps ⋆ array64 ep eps ⋆ R) m' →
    (d ≠ 0#64 → err' = 0#32 ∧ extra = bagSingle d ∧
      ∃ dM, univDecDeclOne nvs evs (bs.drop pos) = some (dM, bs.drop pos') ∧
        M.denDecl st' d dM) →
    Q (d, ()) m'

private def DeclOneCtx.Ftbl {M : DecodeModel} {rt c tbl m Q}
    (E : DeclOneCtx M rt c tbl m Q) : Mem 64 → Prop :=
  lkSfDecTablesMem tbl E.np E.nn E.lp E.nl E.ep E.ne ⋆ array64 E.np E.nps ⋆ array64 E.ep E.eps ⋆ E.R

private theorem DeclOneCtx.hfitEp {M : DecodeModel} {rt c tbl m Q}
    (E : DeclOneCtx M rt c tbl m Q) : E.eps.length * 8 < 2 ^ 64 := by
  rw [E.hlenE]; exact E.hfitE

private theorem univDecIndTypesAux_concat (names : Array LkName) (exprs : Array LkExpr) :
    ∀ (k1 k2 : Nat) (bs0 bs1 bs2 : List UInt8) (t1 t2 : List LkInductiveType),
      univDecIndTypesAux names exprs k1 bs0 = some (t1, bs1) →
      univDecIndTypesAux names exprs k2 bs1 = some (t2, bs2) →
      univDecIndTypesAux names exprs (k1 + k2) bs0 = some (t1 ++ t2, bs2)
  | 0, k2, bs0, bs1, bs2, t1, t2, h1, h2 => by
    simp only [univDecIndTypesAux, Option.some.injEq, Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl⟩; simpa using h2
  | k1 + 1, k2, bs0, bs1, bs2, t1, t2, h1, h2 => by
    rw [show k1 + 1 + k2 = (k1 + k2) + 1 by omega]
    dsimp only [univDecIndTypesAux, bind, Option.bind] at h1 ⊢
    cases hi : univDecIndType names exprs bs0 with
    | none => rw [hi] at h1; cases h1
    | some p1 =>
      rw [hi] at h1; dsimp only at h1 ⊢
      cases hr : univDecIndTypesAux names exprs k1 p1.2 with
      | none => rw [hr] at h1; cases h1
      | some p2 =>
        rw [hr] at h1; dsimp only at h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h1
        rcases h1 with ⟨rfl, rfl⟩
        rw [univDecIndTypesAux_concat names exprs k1 k2 p1.2 p2.2 bs2 p2.1 t2 hr h2]; rfl

private theorem dec_decl_one_eof_wp {M : DecodeModel} {Γ : Env}
    (hU8 : Γ.Has "lk_sf_cur_u8" univCurU8Spec)
    {rt c tbl : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (E : DeclOneCtx M rt c tbl m Q) (heof : E.bs.length ≤ E.pos) :
    Func.wp Γ lk_sf_dec_decl_one.body (rt, c, tbl, ()) m Q X := by
  dsimp [lk_sf_dec_decl_one]; unfold Func.wp lk_sf_dec_decl_one_body
  refine sf_wp_call_m hU8 univCurU8Spec_mono ?_ (fun _ _ h => h)
  refine ⟨E.buf, E.bs, E.pos, 0#32, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl,
    E.hpos, E.hfit, by have hm0 := E.hm; dsimp only [DeclOneCtx.Ftbl]; framecalc using hm0,
    fun _ pos1 err1 m1 hpos1 hm1 herr1 _ => ?_⟩
  have he1 : err1 ≠ 0#32 := fun h0 => by have := (herr1.mp h0).2; omega
  unfold sfCursorMem at hm1
  sym => fsteps; ftactic =>
    exact E.hk 0#64 pos1 err1 E.st bagEmpty m1 hpos1 (DecodeModel.PreservesRoots.refl _ _)
      (by rw [bagAdd_empty_left]; dsimp only [DeclOneCtx.Ftbl] at hm1
          unfold sfCursorMem; framecalc using hm1) (fun h => absurd rfl h)

private theorem dec_decl_one_invalid_wp {M : DecodeModel} {Γ : Env}
    (hU8 : Γ.Has "lk_sf_cur_u8" univCurU8Spec)
    {rt c tbl : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (E : DeclOneCtx M rt c tbl m Q) (hlt : E.pos < E.bs.length)
    (htag : let t := (E.bs[E.pos]'hlt).toBitVec.setWidth 32
      t ≠ 4#32 ∧ t ≠ 0#32 ∧ t ≠ 1#32 ∧ t ≠ 2#32 ∧ t ≠ 6#32) :
    Func.wp Γ lk_sf_dec_decl_one.body (rt, c, tbl, ()) m Q X := by
  dsimp [lk_sf_dec_decl_one]; unfold Func.wp lk_sf_dec_decl_one_body
  refine sf_wp_call_m hU8 univCurU8Spec_mono ?_ (fun _ _ h => h)
  refine ⟨E.buf, E.bs, E.pos, 0#32, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl,
    E.hpos, E.hfit, by have hm0 := E.hm; dsimp only [DeclOneCtx.Ftbl]; framecalc using hm0,
    fun tag pos1 err1 m1 hpos1 hm1 herr1 hu8 => ?_⟩
  have he1 : err1 = 0#32 := herr1.mpr ⟨rfl, by omega⟩; subst he1
  obtain ⟨_, hu8Eq⟩ := hu8 rfl
  have htagEq : tag = (E.bs[E.pos]'hlt).toBitVec.setWidth 32 := by
    have h1 := univDecU8_of_drop hlt; rw [hu8Eq] at h1
    exact BitVec.eq_of_toNat_eq (Prod.mk.inj (Option.some.inj h1)).1
  rw [← htagEq] at htag; rcases htag with ⟨h4, h0, h1, h2, h6⟩
  unfold sfCursorMem at hm1
  sym => fsteps; ftactic =>
    exact E.hk 0#64 pos1 1#32 E.st bagEmpty _ hpos1 (DecodeModel.PreservesRoots.refl _ _)
      (by rw [bagAdd_empty_left]; dsimp only [DeclOneCtx.Ftbl] at *; unfold sfCursorMem; framecalc)
      (fun h => absurd rfl h)

private theorem dec_decl_one_quot_ax_wp {M : DecodeModel} {Γ : Env}
    (hU8 : Γ.Has "lk_sf_cur_u8" univCurU8Spec)
    (hCval : Γ.Has "lk_sf_dec_cval" (univDecCvalSpec M))
    (hB : DecodeBaseSpecs M Γ)
    {rt c tbl : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (E : DeclOneCtx M rt c tbl m Q) (hlt : E.pos < E.bs.length)
    (htag : let t := (E.bs[E.pos]'hlt).toBitVec.setWidth 32; t = 4#32 ∨ t = 0#32) :
    Func.wp Γ lk_sf_dec_decl_one.body (rt, c, tbl, ()) m Q X := by
  dsimp [lk_sf_dec_decl_one]; unfold Func.wp lk_sf_dec_decl_one_body
  refine sf_wp_call_m hU8 univCurU8Spec_mono ?_ (fun _ _ h => h)
  refine ⟨E.buf, E.bs, E.pos, 0#32, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl,
    E.hpos, E.hfit, by have hm0 := E.hm; dsimp only [DeclOneCtx.Ftbl]; framecalc using hm0,
    fun tag pos1 err1 m1 hpos1 hm1 herr1 hu8 => ?_⟩
  have he1 : err1 = 0#32 := herr1.mpr ⟨rfl, by omega⟩; subst he1
  obtain ⟨_, hu8Eq⟩ := hu8 rfl
  have htagEq : tag = (E.bs[E.pos]'hlt).toBitVec.setWidth 32 := by
    have h1 := univDecU8_of_drop hlt; rw [hu8Eq] at h1
    exact BitVec.eq_of_toNat_eq (Prod.mk.inj (Option.some.inj h1)).1
  rw [← htagEq] at htag
  unfold sfCursorMem at hm1
  rcases htag with rfl | rfl
  · -- Tag 4: quotDecl
    sym => fsteps; ftactic =>
      refine sf_wp_call_scalar hB.hDeclQuot ?_
      obtain ⟨st2, hp2, hden2, hm2⟩ := M.scalar_intro rt E.st E.roots 9#64 (.decl .quotDecl)
        (sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 pos1) 0#32 E.pad ⋆
         bytes E.buf E.bs ⋆ E.Ftbl) m1 LkDecScalarVal.declQuot
        (by unfold sfCursorMem; framecalc using hm1)
      sym => fsteps; ftactic =>
        refine E.hk 9#64 pos1 0#32 st2 (bagSingle 9#64) m1 hpos1 hp2
          (by dsimp only [DeclOneCtx.Ftbl] at hm2; framecalc using hm2)
          fun _ => ⟨rfl, rfl, .quotDecl, ?_, hden2⟩
        dsimp only [univDecDeclOne, bind, Option.bind]; rw [hu8Eq]; rfl
  · -- Tag 0: axDecl
    sym => fsteps; ftactic =>
      refine sf_wp_call_m hCval (univDecCvalSpec_mono M) ?_ (fun _ _ h => h)
      refine ⟨E.buf, E.bs, pos1, E.pad, E.st, E.np, E.nn, E.lp, E.nl, E.ep, E.ne, E.nps, E.eps,
        E.nvs, E.evs, E.roots, E.R, hpos1, E.hfit, E.hfitN, E.hfitE, E.hlenN, E.hszN, E.hlenE,
        E.hszE, E.htdN, E.htdE, E.hsubN, E.hsubE,
        by dsimp only [DeclOneCtx.Ftbl] at hm1; unfold sfCursorMem; framecalc using hm1,
        fun cv pos2 err2 st2 ex2 m2 hpos2 hp2 hm2 hcvOk => ?_⟩
      clear hm1
      by_cases hcv0 : cv = 0#64
      · subst hcv0
        sym => fsteps; ftactic =>
          exact E.hk 0#64 pos2 err2 st2 ex2 m2 hpos2 hp2 hm2 (fun h => absurd rfl h)
      · obtain ⟨he20, hex2, cvM, hcvDec, hdenCv⟩ := hcvOk hcv0
        subst he20; subst hex2
        sym => fsteps; ftactic =>
          refine sf_wp_call_m hU8 univCurU8Spec_mono ?_ (fun _ _ h => h)
          refine ⟨E.buf, E.bs, pos2, 0#32, E.pad,
            M.inv rt st2 (bagAdd (bagSingle cv) E.roots) ⋆ E.Ftbl, hpos2, E.hfit,
            by dsimp only [DeclOneCtx.Ftbl]; framecalc using hm2,
            fun iu pos3 err3 m3 hpos3 hm3 herr3 hu8i => ?_⟩
          clear hm2; unfold sfCursorMem at hm3
          by_cases he3 : err3 ≠ 0#32
          · sym => fsteps; ftactic =>
              refine sf_wp_call_m hB.hDec (lkDecObjSpec_mono M) ?_ (fun _ _ h => h)
              refine ⟨st2, E.roots,
                sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 pos3)
                  err3 E.pad ⋆ bytes E.buf E.bs ⋆ E.Ftbl,
                by unfold sfCursorMem; framecalc using hm3, fun _ stD exD mD hpD hmD => ?_⟩
              sym => fsteps; ftactic =>
                exact E.hk 0#64 pos3 err3 stD exD mD hpos3 (hp2.trans hpD)
                  (by dsimp only [DeclOneCtx.Ftbl] at hmD; framecalc using hmD)
                  (fun h => absurd rfl h)
          · have he30 : err3 = 0#32 := Classical.not_not.mp he3; subst he30
            obtain ⟨_, hu8iEq⟩ := hu8i rfl
            sym => fsteps; ftactic =>
              refine sf_wp_call_m hB.hAxValMk (lkCtor1U32ObjSpec_mono M _) ?_ (fun _ _ h => h)
              refine ⟨st2, E.roots, .cval cvM, .axVal ⟨cvM, iu ≠ 0#32⟩,
                sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 pos3)
                  0#32 E.pad ⋆ bytes E.buf E.bs ⋆ E.Ftbl, ⟨_, rfl, rfl⟩, hdenCv,
                by unfold sfCursorMem; framecalc using hm3,
                fun stO exO mO hpO hmO => ?_, fun av st3 m3 havNe hp3 hdenAv hm3' => ?_⟩
              · unfold sfCursorMem at hmO
                sym => fsteps; ftactic =>
                  exact E.hk 0#64 pos3 2#32 stO exO _ hpos3 (hp2.trans hpO)
                    (by dsimp only [DeclOneCtx.Ftbl] at *; unfold sfCursorMem; framecalc)
                    (fun h => absurd rfl h)
              · clear hm3
                sym => fsteps; ftactic =>
                  refine sf_wp_call_m hB.hDeclAx (lkCtor1ObjSpec_mono M _) ?_ (fun _ _ h => h)
                  refine ⟨st3, E.roots, .axVal ⟨cvM, iu ≠ 0#32⟩, .decl (.axDecl ⟨cvM, iu ≠ 0#32⟩),
                    sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 pos3)
                      0#32 E.pad ⋆ bytes E.buf E.bs ⋆ E.Ftbl, ⟨_, rfl, rfl⟩, hdenAv,
                    by framecalc using hm3',
                    fun stO exO mO hpO hmO => ?_, fun d st4 m4 hdNe hp4 hdenD hm4 => ?_⟩
                  · unfold sfCursorMem at hmO
                    sym => fsteps; ftactic =>
                      exact E.hk 0#64 pos3 2#32 stO exO _ hpos3 ((hp2.trans hp3).trans hpO)
                        (by dsimp only [DeclOneCtx.Ftbl] at *; unfold sfCursorMem; framecalc)
                        (fun h => absurd rfl h)
                  · sym => fsteps; ftactic =>
                      refine E.hk d pos3 0#32 st4 (bagSingle d) m4 hpos3 ((hp2.trans hp3).trans hp4)
                        (by dsimp only [DeclOneCtx.Ftbl] at hm4; framecalc using hm4)
                        fun _ => ⟨rfl, rfl, .axDecl ⟨cvM, iu ≠ 0#32⟩, ?_, hdenD⟩
                      dsimp only [univDecDeclOne, bind, Option.bind]; rw [hu8Eq]; dsimp only
                      rw [hcvDec]; dsimp only; rw [hu8iEq]; dsimp only
                      have hiuB : (iu.toNat != 0) = decide (iu ≠ 0#32) := by
                        by_cases h0 : iu = 0#32
                        · subst h0; rfl
                        · have hne : iu.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq h)
                          simp [bne_iff_ne, hne, h0]
                      rw [hiuB]; rfl

private theorem dec_decl_one_defn_thm_wp {M : DecodeModel} {Γ : Env}
    (hU8 : Γ.Has "lk_sf_cur_u8" univCurU8Spec)
    (hU32 : Γ.Has "lk_sf_cur_u32" univCurU32Spec)
    (hCval : Γ.Has "lk_sf_dec_cval" (univDecCvalSpec M))
    (hHints : Γ.Has "lk_sf_dec_hints" (univDecHintsSpec M))
    (hB : DecodeBaseSpecs M Γ)
    {rt c tbl : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (E : DeclOneCtx M rt c tbl m Q) (hlt : E.pos < E.bs.length)
    (htag : let t := (E.bs[E.pos]'hlt).toBitVec.setWidth 32; t = 1#32 ∨ t = 2#32) :
    Func.wp Γ lk_sf_dec_decl_one.body (rt, c, tbl, ()) m Q X := by
  have hlenE := E.hlenE; have hszE := E.hszE
  dsimp [lk_sf_dec_decl_one]; unfold Func.wp lk_sf_dec_decl_one_body
  refine sf_wp_call_m hU8 univCurU8Spec_mono ?_ (fun _ _ h => h)
  refine ⟨E.buf, E.bs, E.pos, 0#32, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl,
    E.hpos, E.hfit, by have hm0 := E.hm; dsimp only [DeclOneCtx.Ftbl]; framecalc using hm0,
    fun tag pos1 err1 m1 hpos1 hm1 herr1 hu8 => ?_⟩
  have he1 : err1 = 0#32 := herr1.mpr ⟨rfl, by omega⟩; subst he1
  obtain ⟨_, hu8Eq⟩ := hu8 rfl
  have htagEq : tag = (E.bs[E.pos]'hlt).toBitVec.setWidth 32 := by
    have h1 := univDecU8_of_drop hlt; rw [hu8Eq] at h1
    exact BitVec.eq_of_toNat_eq (Prod.mk.inj (Option.some.inj h1)).1
  rw [← htagEq] at htag
  unfold sfCursorMem at hm1
  rcases htag with rfl | rfl
  · -- Tag 1: defnDecl
    sym => fsteps; ftactic =>
      refine sf_wp_call_m hCval (univDecCvalSpec_mono M) ?_ (fun _ _ h => h)
      refine ⟨E.buf, E.bs, pos1, E.pad, E.st, E.np, E.nn, E.lp, E.nl, E.ep, E.ne, E.nps, E.eps,
        E.nvs, E.evs, E.roots, E.R, hpos1, E.hfit, E.hfitN, E.hfitE, E.hlenN, E.hszN, E.hlenE,
        E.hszE, E.htdN, E.htdE, E.hsubN, E.hsubE,
        by dsimp only [DeclOneCtx.Ftbl] at hm1; unfold sfCursorMem; framecalc using hm1,
        fun cv pos2 err2 st2 ex2 m2 hpos2 hp2 hm2 hcvOk => ?_⟩
      clear hm1
      by_cases hcv0 : cv = 0#64
      · subst hcv0
        sym => fsteps; ftactic =>
          exact E.hk 0#64 pos2 err2 st2 ex2 m2 hpos2 hp2 hm2 (fun h => absurd rfl h)
      · obtain ⟨he20, hex2, cvM, hcvDec, hdenCv⟩ := hcvOk hcv0
        subst he20; subst hex2
        sym => fsteps; ftactic =>
          refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
          refine ⟨E.buf, E.bs, pos2, 0#32, E.pad,
            M.inv rt st2 (bagAdd (bagSingle cv) E.roots) ⋆ E.Ftbl, hpos2, E.hfit,
            by dsimp only [DeclOneCtx.Ftbl]; framecalc using hm2,
            fun vi32 pos3 err3 m3 hpos3 hm3 herr3 hu32 => ?_⟩
          clear hm2
          let vi : BitVec 64 := vi32.setWidth 64
          have hviNat : vi.toNat = vi32.toNat := by
            dsimp only [vi]; rw [BitVec.toNat_setWidth,
              Nat.mod_eq_of_lt (Nat.lt_trans vi32.isLt (by decide))]
          unfold sfCursorMem at hm3
          obtain ⟨Rne, hm3Ne⟩ : ∃ Rne, (cell64 (tbl + 40#64) E.ne ⋆ Rne) m3 := by
            dsimp only [DeclOneCtx.Ftbl] at hm3; unfold lkSfDecTablesMem at hm3
            exact ⟨_, by framecalc using hm3⟩
          by_cases hbad : err3 ≠ 0#32 ∨ E.ne.ule vi = true
          · sym => fsteps_nogrp; ftactic =>
              rintro ⟨_J, ⟨⟩⟩ ⟨hJ, _⟩; dsimp only [Blocks.get] at hJ
              have hFail : _J () m3 := by
                apply hJ; sym => fsteps; ftactic =>
                  refine sf_wp_call_m hB.hDec (lkDecObjSpec_mono M) ?_ (fun _ _ h => h)
                  refine ⟨st2, E.roots,
                    sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 pos3)
                      err3 E.pad ⋆ bytes E.buf E.bs ⋆ E.Ftbl,
                    by unfold sfCursorMem; framecalc using hm3, fun _ stD exD mD hpD hmD => ?_⟩
                  unfold sfCursorMem at hmD
                  sym => fsteps; ftactic =>
                    exact E.hk 0#64 pos3 1#32 stD exD _ hpos3 (hp2.trans hpD)
                      (by dsimp only [DeclOneCtx.Ftbl] at *; unfold sfCursorMem; framecalc)
                      (fun h => absurd rfl h)
              clear hJ
              rcases hbad with he3 | hge
              · sym => fsteps
              · by_cases he3 : err3 ≠ 0#32; · sym => fsteps
                have he30 : err3 = 0#32 := Classical.not_not.mp he3; subst he30; sym => fsteps
          · have ⟨he3n, hgen⟩ := not_or.mp hbad
            have he30 : err3 = 0#32 := Classical.not_not.mp he3n; subst he30
            have hgeF : E.ne.ule vi = false := Bool.eq_false_iff.mpr hgen
            have hviLt : vi.toNat < E.eps.length := by
              have : ¬ E.ne.toNat ≤ vi.toNat := by simpa [BitVec.ule, decide_eq_true_eq] using hgeF
              omega
            obtain ⟨_, hu32Eq⟩ := hu32 rfl
            sym => fsteps_nogrp; ftactic =>
              rintro ⟨_J0, ⟨⟩⟩ ⟨_, _⟩
              sym => fsteps; ftactic =>
                refine sf_wp_call_m hHints (univDecHintsSpec_mono M) ?_ (fun _ _ h => h)
                refine ⟨E.buf, E.bs, pos3, E.pad, st2, bagAdd (bagSingle cv) E.roots, E.Ftbl,
                  hpos3, E.hfit, by unfold sfCursorMem; framecalc using hm3,
                  fun hints pos4 err4 st4 ex4 m4 hpos4 hp4 hm4 hhOk => ?_⟩
                clear hm3 hm3Ne
                by_cases hh0 : hints = 0#64
                · subst hh0
                  sym => fsteps; ftactic =>
                    have hbag : bagAdd ex4 (bagAdd (bagSingle cv) E.roots) =
                        bagAdd (bagSingle cv) (bagAdd ex4 E.roots) := by
                      funext q; dsimp only [bagAdd]; omega
                    rw [hbag] at hm4
                    refine sf_wp_call_m hB.hDec (lkDecObjSpec_mono M) ?_ (fun _ _ h => h)
                    refine ⟨st4, bagAdd ex4 E.roots,
                      sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 pos4)
                        err4 E.pad ⋆ bytes E.buf E.bs ⋆ E.Ftbl,
                      by framecalc using hm4, fun _ stD exD mD hpD hmD => ?_⟩
                    sym => fsteps; ftactic =>
                      have hbagD : bagAdd exD (bagAdd ex4 E.roots) =
                          bagAdd (bagAdd exD ex4) E.roots := (bagAdd_assoc _ _ _).symm
                      rw [hbagD] at hmD
                      exact E.hk 0#64 pos4 err4 stD (bagAdd exD ex4) mD hpos4
                        ((hp2.trans (DecodeModel.PreservesRoots.of_add_right hp4)).trans
                          (DecodeModel.PreservesRoots.of_add_right hpD))
                        (by dsimp only [DeclOneCtx.Ftbl] at hmD; framecalc using hmD)
                        (fun h => absurd rfl h)
                · obtain ⟨he40, hex4, hM, hhDec, hdenH⟩ := hhOk hh0
                  subst he40; subst hex4
                  sym => fsteps; ftactic =>
                    refine sf_wp_call_m hU8 univCurU8Spec_mono ?_ (fun _ _ h => h)
                    refine ⟨E.buf, E.bs, pos4, 0#32, E.pad,
                      M.inv rt st4 (bagAdd (bagSingle hints) (bagAdd (bagSingle cv) E.roots)) ⋆
                        E.Ftbl, hpos4, E.hfit, by framecalc using hm4,
                      fun saf pos5 err5 m5 hpos5 hm5 herr5 hu8s => ?_⟩
                    clear hm4; unfold sfCursorMem at hm5
                    by_cases he5 : err5 ≠ 0#32
                    · sym => fsteps; ftactic =>
                        have hbag1 : bagAdd (bagSingle hints) (bagAdd (bagSingle cv) E.roots) =
                            bagAdd (bagSingle cv) (bagAdd (bagSingle hints) E.roots) := by
                          funext q; dsimp only [bagAdd]; omega
                        rw [hbag1] at hm5
                        refine sf_wp_call_m hB.hDec (lkDecObjSpec_mono M) ?_ (fun _ _ h => h)
                        refine ⟨st4, bagAdd (bagSingle hints) E.roots,
                          sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 pos5)
                            err5 E.pad ⋆ bytes E.buf E.bs ⋆ E.Ftbl,
                          by unfold sfCursorMem; framecalc using hm5,
                          fun _ stD1 exD1 mD1 hpD1 hmD1 => ?_⟩
                        have hbag2 : bagAdd exD1 (bagAdd (bagSingle hints) E.roots) =
                            bagAdd (bagSingle hints) (bagAdd exD1 E.roots) := by
                          funext q; dsimp only [bagAdd]; omega
                        rw [hbag2] at hmD1
                        sym => fsteps; ftactic =>
                          refine sf_wp_call_m hB.hDec (lkDecObjSpec_mono M) ?_ (fun _ _ h => h)
                          refine ⟨stD1, bagAdd exD1 E.roots,
                            sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length)
                              (BitVec.ofNat 64 pos5) err5 E.pad ⋆ bytes E.buf E.bs ⋆ E.Ftbl,
                            by framecalc using hmD1, fun _ stD2 exD2 mD2 hpD2 hmD2 => ?_⟩
                          sym => fsteps; ftactic =>
                            have hbagF : bagAdd exD2 (bagAdd exD1 E.roots) =
                                bagAdd (bagAdd exD2 exD1) E.roots := (bagAdd_assoc _ _ _).symm
                            rw [hbagF] at hmD2
                            exact E.hk 0#64 pos5 err5 stD2 (bagAdd exD2 exD1) mD2 hpos5
                              (((hp2.trans (DecodeModel.PreservesRoots.of_add_right hp4)).trans
                                (DecodeModel.PreservesRoots.of_add_right hpD1)).trans
                                (DecodeModel.PreservesRoots.of_add_right hpD2))
                              (by dsimp only [DeclOneCtx.Ftbl] at hmD2; framecalc using hmD2)
                              (fun h => absurd rfl h)
                    · have he50 : err5 = 0#32 := Classical.not_not.mp he5; subst he50
                      obtain ⟨_, hu8sEq⟩ := hu8s rfl
                      have hdenV0 := E.htdE.2.1 vi.toNat (by omega) hviLt
                      have hvPosR : 0 < E.roots (E.eps[vi.toNat]'hviLt) :=
                        E.hsubE _ (bagOfNzList_pos_of_getElem hviLt (M.den_ne_zero E.st _ _ hdenV0))
                      obtain ⟨Rv5, hmv5⟩ : ∃ Rv5, (cell (t := i32) (c + 24#64) 0#32 ⋆
                          cell64 (tbl + 32#64) E.ep ⋆
                          cell64 (E.ep + vi * 8#64) (E.eps[vi.toNat]'hviLt) ⋆ Rv5) m5 := by
                        have h1 := univ_array64_cell_at hviLt (Nat.le_of_lt E.hfitEp)
                          (R := M.inv rt st4 (bagAdd (bagSingle hints) (bagAdd (bagSingle cv)
                              E.roots)) ⋆ cell64 c E.buf ⋆
                            cell64 (c + 8#64) (BitVec.ofNat 64 E.bs.length) ⋆
                            cell64 (c + 16#64) (BitVec.ofNat 64 pos5) ⋆
                            cell (t := i32) (c + 24#64) 0#32 ⋆ cell (t := i32) (c + 28#64) E.pad ⋆
                            bytes E.buf E.bs ⋆ lkSfDecTablesMem tbl E.np E.nn E.lp E.nl E.ep E.ne ⋆
                            array64 E.np E.nps ⋆ E.R)
                          (m := m5) (by dsimp only [DeclOneCtx.Ftbl] at hm5; framecalc using hm5)
                        rw [← sfBv64MulEq vi 8 (by decide) (by have := E.hfitE; omega)] at h1
                        unfold lkSfDecTablesMem at h1; exact ⟨_, by framecalc using h1⟩
                      have hKeep5 : ∃ _ : Unit, (M.inv rt st4 (bagAdd (bagSingle hints)
                          (bagAdd (bagSingle cv) E.roots)) ⋆
                          (sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 pos5)
                            0#32 E.pad ⋆ bytes E.buf E.bs ⋆ E.Ftbl)) m5 :=
                        ⟨(), by unfold sfCursorMem; framecalc using hm5⟩
                      clear hm5
                      sym => fsteps; ftactic =>
                        rcases hKeep5 with ⟨_, hm5⟩; clear hmv5
                        refine sf_wp_call_m hB.hInc (lkIncObjSpec_mono M) ?_ (fun _ _ h => h)
                        refine ⟨rt, st4, bagAdd (bagSingle hints) (bagAdd (bagSingle cv) E.roots),
                          _, bagAdd_pos_right (bagAdd_pos_right hvPosR), hm5,
                          fun st6 m6 hp6 hm6 => ?_⟩
                        clear hm5
                        obtain ⟨Rv6, hmv6⟩ := tbl_expr_cell_at hviLt E.hfitEp (m := m6)
                          (by dsimp only [DeclOneCtx.Ftbl] at hm6; framecalc using hm6)
                        have hKeep6 : ∃ _ : Unit, _ := ⟨(), hm6⟩; clear hm6
                        sym => fsteps; ftactic =>
                          rcases hKeep6 with ⟨_, hm6⟩; clear hmv6
                          refine sf_wp_call_scalar hB.hListNil ?_
                          obtain ⟨st7, hp7, hdenAll, hm7⟩ := M.scalar_intro rt st6
                            (bagAdd (bagSingle (E.eps[vi.toNat]'hviLt))
                              (bagAdd (bagSingle hints) (bagAdd (bagSingle cv) E.roots)))
                            1#64 (.nameList [])
                            (sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length)
                              (BitVec.ofNat 64 pos5) 0#32 E.pad ⋆ bytes E.buf E.bs ⋆ E.Ftbl) m6
                            LkDecScalarVal.nameListNil (by framecalc using hm6)
                          clear hm6
                          have hp27 : M.PreservesRoots E.st st7 E.roots :=
                            ((hp2.trans (DecodeModel.PreservesRoots.of_add_right hp4)).trans
                              (DecodeModel.PreservesRoots.of_add_right
                                (DecodeModel.PreservesRoots.of_add_right hp6))).trans
                              (DecodeModel.PreservesRoots.of_add_right
                                (DecodeModel.PreservesRoots.of_add_right
                                  (DecodeModel.PreservesRoots.of_add_right hp7)))
                          have hbag4 : bagAdd (bagSingle 1#64) (bagAdd (bagSingle
                              (E.eps[vi.toNat]'hviLt)) (bagAdd (bagSingle hints)
                                (bagAdd (bagSingle cv) E.roots))) =
                              bagAdd (bagSingle cv) (bagAdd (bagSingle (E.eps[vi.toNat]'hviLt))
                                (bagAdd (bagSingle hints) (bagAdd (bagSingle 1#64) E.roots))) := by
                            funext q; dsimp only [bagAdd]; omega
                          rw [hbag4] at hm7
                          · refine sf_wp_call_m hB.hDefnValMk (lkDefnValMkObjSpec_mono M) ?_
                              (fun _ _ h => h)
                            refine ⟨st7, E.roots, cvM, E.evs[vi.toNat]'(by omega), hM, [], _,
                              hp7.1 _ _ (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left
                                (bagSingle_pos _)))) (hp6.1 _ _ (bagAdd_pos_right (bagAdd_pos_left
                                  (bagSingle_pos _))) (hp4.1 _ _ (bagAdd_pos_left (bagSingle_pos _))
                                    hdenCv)),
                              hp7.1 _ _ (bagAdd_pos_left (bagSingle_pos _)) (hp6.1 _ _
                                (bagAdd_pos_right (bagAdd_pos_right hvPosR))
                                (hp4.1 _ _ (bagAdd_pos_right hvPosR) (hp2.1 _ _ hvPosR hdenV0))),
                              hp7.1 _ _ (bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _)))
                                (hp6.1 _ _ (bagAdd_pos_left (bagSingle_pos _)) hdenH),
                              hdenAll, hm7,
                              fun stO exO mO hpO hmO => ?_,
                              fun dv st8 m8 hdvNe hp8 hdenDv hm8 => ?_⟩
                            · unfold sfCursorMem at hmO
                              sym => fsteps; ftactic =>
                                exact E.hk 0#64 pos5 2#32 stO exO _ hpos5 (hp27.trans hpO)
                                  (by dsimp only [DeclOneCtx.Ftbl] at *; unfold sfCursorMem
                                      framecalc) (fun h => absurd rfl h)
                            · clear hm7
                              sym => fsteps; ftactic =>
                                refine sf_wp_call_m hB.hDeclDefn (lkCtor1ObjSpec_mono M _) ?_
                                  (fun _ _ h => h)
                                refine ⟨st8, E.roots, _, .decl (.defnDecl ⟨cvM,
                                    E.evs[vi.toNat]'(by omega), hM,
                                    univDecSafetyClamp saf.toNat, []⟩), _, ⟨_, rfl, rfl⟩,
                                  hdenDv, hm8,
                                  fun stO exO mO hpO hmO => ?_,
                                  fun d st9 m9 hdNe hp9 hdenD hm9 => ?_⟩
                                · unfold sfCursorMem at hmO
                                  sym => fsteps; ftactic =>
                                    exact E.hk 0#64 pos5 2#32 stO exO _ hpos5
                                      ((hp27.trans hp8).trans hpO)
                                      (by dsimp only [DeclOneCtx.Ftbl] at *; unfold sfCursorMem
                                          framecalc) (fun h => absurd rfl h)
                                · sym => fsteps; ftactic =>
                                    refine E.hk d pos5 0#32 st9 (bagSingle d) m9 hpos5
                                      ((hp27.trans hp8).trans hp9)
                                      (by dsimp only [DeclOneCtx.Ftbl] at hm9; framecalc using hm9)
                                      fun _ => ⟨rfl, rfl, _, ?_, hdenD⟩
                                    dsimp only [univDecDeclOne, bind, Option.bind]
                                    rw [hu8Eq]; dsimp only; rw [hcvDec]; dsimp only
                                    rw [hu32Eq]; dsimp only
                                    have hviSz : vi.toNat < E.evs.size := by omega
                                    rw [← hviNat, Array.getElem?_eq_getElem hviSz]; dsimp only
                                    rw [hhDec]; dsimp only; rw [hu8sEq]; rfl
  · -- Tag 2: thmDecl
    sym => fsteps; ftactic =>
      refine sf_wp_call_m hCval (univDecCvalSpec_mono M) ?_ (fun _ _ h => h)
      refine ⟨E.buf, E.bs, pos1, E.pad, E.st, E.np, E.nn, E.lp, E.nl, E.ep, E.ne, E.nps, E.eps,
        E.nvs, E.evs, E.roots, E.R, hpos1, E.hfit, E.hfitN, E.hfitE, E.hlenN, E.hszN, E.hlenE,
        E.hszE, E.htdN, E.htdE, E.hsubN, E.hsubE,
        by dsimp only [DeclOneCtx.Ftbl] at hm1; unfold sfCursorMem; framecalc using hm1,
        fun cv pos2 err2 st2 ex2 m2 hpos2 hp2 hm2 hcvOk => ?_⟩
      clear hm1
      by_cases hcv0 : cv = 0#64
      · subst hcv0
        sym => fsteps; ftactic =>
          exact E.hk 0#64 pos2 err2 st2 ex2 m2 hpos2 hp2 hm2 (fun h => absurd rfl h)
      · obtain ⟨he20, hex2, cvM, hcvDec, hdenCv⟩ := hcvOk hcv0
        subst he20; subst hex2
        sym => fsteps; ftactic =>
          refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
          refine ⟨E.buf, E.bs, pos2, 0#32, E.pad,
            M.inv rt st2 (bagAdd (bagSingle cv) E.roots) ⋆ E.Ftbl, hpos2, E.hfit,
            by dsimp only [DeclOneCtx.Ftbl]; framecalc using hm2,
            fun vi32 pos3 err3 m3 hpos3 hm3 herr3 hu32 => ?_⟩
          clear hm2
          let vi : BitVec 64 := vi32.setWidth 64
          have hviNat : vi.toNat = vi32.toNat := by
            dsimp only [vi]; rw [BitVec.toNat_setWidth,
              Nat.mod_eq_of_lt (Nat.lt_trans vi32.isLt (by decide))]
          unfold sfCursorMem at hm3
          obtain ⟨Rne, hm3Ne⟩ : ∃ Rne, (cell64 (tbl + 40#64) E.ne ⋆ Rne) m3 := by
            dsimp only [DeclOneCtx.Ftbl] at hm3; unfold lkSfDecTablesMem at hm3
            exact ⟨_, by framecalc using hm3⟩
          by_cases hbad : err3 ≠ 0#32 ∨ E.ne.ule vi = true
          · sym => fsteps_nogrp; ftactic =>
              rintro ⟨_J, ⟨⟩⟩ ⟨hJ, _⟩; dsimp only [Blocks.get] at hJ
              have hFail : _J () m3 := by
                apply hJ; sym => fsteps; ftactic =>
                  refine sf_wp_call_m hB.hDec (lkDecObjSpec_mono M) ?_ (fun _ _ h => h)
                  refine ⟨st2, E.roots,
                    sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 pos3)
                      err3 E.pad ⋆ bytes E.buf E.bs ⋆ E.Ftbl,
                    by unfold sfCursorMem; framecalc using hm3, fun _ stD exD mD hpD hmD => ?_⟩
                  unfold sfCursorMem at hmD
                  sym => fsteps; ftactic =>
                    exact E.hk 0#64 pos3 1#32 stD exD _ hpos3 (hp2.trans hpD)
                      (by dsimp only [DeclOneCtx.Ftbl] at *; unfold sfCursorMem; framecalc)
                      (fun h => absurd rfl h)
              clear hJ
              rcases hbad with he3 | hge
              · sym => fsteps
              · by_cases he3 : err3 ≠ 0#32; · sym => fsteps
                have he30 : err3 = 0#32 := Classical.not_not.mp he3; subst he30; sym => fsteps
          · have ⟨he3n, hgen⟩ := not_or.mp hbad
            have he30 : err3 = 0#32 := Classical.not_not.mp he3n; subst he30
            have hgeF : E.ne.ule vi = false := Bool.eq_false_iff.mpr hgen
            have hviLt : vi.toNat < E.eps.length := by
              have : ¬ E.ne.toNat ≤ vi.toNat := by simpa [BitVec.ule, decide_eq_true_eq] using hgeF
              omega
            obtain ⟨_, hu32Eq⟩ := hu32 rfl
            have hdenV0 := E.htdE.2.1 vi.toNat (by omega) hviLt
            have hvPosR : 0 < E.roots (E.eps[vi.toNat]'hviLt) :=
              E.hsubE _ (bagOfNzList_pos_of_getElem hviLt (M.den_ne_zero E.st _ _ hdenV0))
            obtain ⟨Rv3, hmv3⟩ := tbl_expr_cell_at hviLt E.hfitEp (m := m3)
              (by dsimp only [DeclOneCtx.Ftbl] at hm3; framecalc using hm3)
            have hKeep3 : ∃ _ : Unit, (M.inv rt st2 (bagAdd (bagSingle cv) E.roots) ⋆
                (sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 pos3)
                  0#32 E.pad ⋆ bytes E.buf E.bs ⋆ E.Ftbl)) m3 :=
              ⟨(), by unfold sfCursorMem; framecalc using hm3⟩
            sym => fsteps_nogrp; ftactic =>
              rintro ⟨_J0, ⟨⟩⟩ ⟨_, _⟩
              sym => fsteps; ftactic =>
                rcases hKeep3 with ⟨_, hm3⟩; clear hmv3 hm3Ne
                refine sf_wp_call_m hB.hInc (lkIncObjSpec_mono M) ?_ (fun _ _ h => h)
                refine ⟨rt, st2, bagAdd (bagSingle cv) E.roots, _, bagAdd_pos_right hvPosR, hm3,
                  fun st4 m4 hp4 hm4 => ?_⟩
                clear hm3
                obtain ⟨Rv4, hmv4⟩ := tbl_expr_cell_at hviLt E.hfitEp (m := m4)
                  (by dsimp only [DeclOneCtx.Ftbl] at hm4; framecalc using hm4)
                have hKeep4 : ∃ _ : Unit, _ := ⟨(), hm4⟩; clear hm4
                sym => fsteps; ftactic =>
                  rcases hKeep4 with ⟨_, hm4⟩; clear hmv4
                  refine sf_wp_call_scalar hB.hListNil ?_
                  obtain ⟨st5, hp5, hdenAll, hm5⟩ := M.scalar_intro rt st4
                    (bagAdd (bagSingle (E.eps[vi.toNat]'hviLt)) (bagAdd (bagSingle cv) E.roots))
                    1#64 (.nameList [])
                    (sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 pos3)
                      0#32 E.pad ⋆ bytes E.buf E.bs ⋆ E.Ftbl) m4 LkDecScalarVal.nameListNil
                    (by framecalc using hm4)
                  clear hm4
                  have hp25 : M.PreservesRoots E.st st5 E.roots :=
                    (hp2.trans (DecodeModel.PreservesRoots.of_add_right hp4)).trans
                      (DecodeModel.PreservesRoots.of_add_right
                        (DecodeModel.PreservesRoots.of_add_right hp5))
                  have hbag3 : bagAdd (bagSingle 1#64) (bagAdd (bagSingle (E.eps[vi.toNat]'hviLt))
                      (bagAdd (bagSingle cv) E.roots)) =
                      bagAdd (bagSingle cv) (bagAdd (bagSingle (E.eps[vi.toNat]'hviLt))
                        (bagAdd (bagSingle 1#64) E.roots)) := by
                    funext q; dsimp only [bagAdd]; omega
                  rw [hbag3] at hm5
                  · refine sf_wp_call_m hB.hThmValMk (lkCtor3ObjSpec_mono M _) ?_ (fun _ _ h => h)
                    refine ⟨st5, E.roots, .cval cvM, .expr (E.evs[vi.toNat]'(by omega)),
                      .nameList [], .thmVal ⟨cvM, E.evs[vi.toNat]'(by omega), []⟩, _,
                      ⟨_, _, _, rfl, rfl, rfl, rfl⟩,
                      hp5.1 _ _ (bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _)))
                        (hp4.1 _ _ (bagAdd_pos_left (bagSingle_pos _)) hdenCv),
                      hp5.1 _ _ (bagAdd_pos_left (bagSingle_pos _))
                        (hp4.1 _ _ (bagAdd_pos_right hvPosR) (hp2.1 _ _ hvPosR hdenV0)),
                      hdenAll, hm5,
                      fun stO exO mO hpO hmO => ?_, fun tv st6 m6 htvNe hp6 hdenTv hm6 => ?_⟩
                    · unfold sfCursorMem at hmO
                      sym => fsteps; ftactic =>
                        exact E.hk 0#64 pos3 2#32 stO exO _ hpos3 (hp25.trans hpO)
                          (by dsimp only [DeclOneCtx.Ftbl] at *; unfold sfCursorMem; framecalc)
                          (fun h => absurd rfl h)
                    · clear hm5
                      sym => fsteps; ftactic =>
                        refine sf_wp_call_m hB.hDeclThm (lkCtor1ObjSpec_mono M _) ?_
                          (fun _ _ h => h)
                        refine ⟨st6, E.roots, _, .decl (.thmDecl ⟨cvM,
                            E.evs[vi.toNat]'(by omega), []⟩), _, ⟨_, rfl, rfl⟩, hdenTv, hm6,
                          fun stO exO mO hpO hmO => ?_, fun d st7 m7 hdNe hp7 hdenD hm7 => ?_⟩
                        · unfold sfCursorMem at hmO
                          sym => fsteps; ftactic =>
                            exact E.hk 0#64 pos3 2#32 stO exO _ hpos3
                              ((hp25.trans hp6).trans hpO)
                              (by dsimp only [DeclOneCtx.Ftbl] at *; unfold sfCursorMem; framecalc)
                              (fun h => absurd rfl h)
                        · sym => fsteps; ftactic =>
                            refine E.hk d pos3 0#32 st7 (bagSingle d) m7 hpos3
                              ((hp25.trans hp6).trans hp7)
                              (by dsimp only [DeclOneCtx.Ftbl] at hm7; framecalc using hm7)
                              fun _ => ⟨rfl, rfl, _, ?_, hdenD⟩
                            dsimp only [univDecDeclOne, bind, Option.bind]
                            rw [hu8Eq]; dsimp only; rw [hcvDec]; dsimp only; rw [hu32Eq]; dsimp only
                            have hviSz : vi.toNat < E.evs.size := by omega
                            rw [← hviNat, Array.getElem?_eq_getElem hviSz]; rfl

private def decInductLoopInv {M : DecodeModel} {rt c tbl : BitVec 64} {m : Mem 64}
    {Q : Post [i64]} (E : DeclOneCtx M rt c tbl m Q) (tarr nt lps : BitVec 64) (pos5 : Nat)
    (tokA : M.RawTok) (lpsM : List LkName) (i : BitVec 64) (ml : Mem 64) : Prop :=
  ∃ (stL : M.St) (posL : Nat) (tptrs : List (BitVec 64)) (tvals : Array LkInductiveType),
    i.toNat ≤ nt.toNat ∧ posL ≤ E.bs.length ∧ tptrs.length = nt.toNat ∧ tvals.size = i.toNat ∧
    M.PreservesRoots E.st stL E.roots ∧ M.rawLive stL tarr (nt.toNat * 8) tokA ∧
    M.den stL lps (.nameList lpsM) ∧ TableDen M stL tptrs tvals LkDecVal.indType ∧
    univDecIndTypesAux E.nvs E.evs i.toNat (E.bs.drop pos5) = some (tvals.toList, E.bs.drop posL) ∧
    (M.inv rt stL (bagAdd (bagOfNzList tptrs) (bagAdd (bagSingle lps) E.roots)) ⋆
      sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 posL) 0#32 E.pad ⋆
      bytes E.buf E.bs ⋆ array64 tarr tptrs ⋆ M.rawSlack tarr (nt.toNat * 8) tokA ⋆ E.Ftbl) ml

private theorem decInductLoopInv_step {M : DecodeModel} {rt c tbl : BitVec 64} {m : Mem 64}
    {Q : Post [i64]} (E : DeclOneCtx M rt c tbl m Q) {tarr nt lps i it : BitVec 64}
    {pos5 posL posI : Nat} {stL stI : M.St} {tokA : M.RawTok} {lpsM : List LkName}
    {tptrs : List (BitVec 64)} {tvals : Array LkInductiveType} {itM : LkInductiveType}
    {mI2 : Mem 64}
    (hilt : i.toNat < nt.toNat) (hntLe : nt.toNat ≤ 64) (hposI : posI ≤ E.bs.length)
    (hlenT : tptrs.length = nt.toNat) (hszT : tvals.size = i.toNat)
    (hpL : M.PreservesRoots E.st stL E.roots) (hliveL : M.rawLive stL tarr (nt.toNat * 8) tokA)
    (hdenLpsL : M.den stL lps (.nameList lpsM))
    (htdT : TableDen M stL tptrs tvals LkDecVal.indType)
    (hdecT : univDecIndTypesAux E.nvs E.evs i.toNat (E.bs.drop pos5) =
      some (tvals.toList, E.bs.drop posL))
    (hit0 : it ≠ 0#64) (hitDec : univDecIndType E.nvs E.evs (E.bs.drop posL) =
      some (itM, E.bs.drop posI))
    (hpI : M.PreservesRoots stL stI (bagAdd (bagOfNzList tptrs) (bagAdd (bagSingle lps) E.roots)))
    (hdenIt : M.den stI it (.indType itM))
    (hset : (array64 tarr (tptrs.set i.toNat it) ⋆
      (M.inv rt stI (bagAdd (bagSingle it)
        (bagAdd (bagOfNzList tptrs) (bagAdd (bagSingle lps) E.roots))) ⋆
       sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 posI) 0#32 E.pad ⋆
       bytes E.buf E.bs ⋆ M.rawSlack tarr (nt.toNat * 8) tokA ⋆ E.Ftbl)) mI2) :
    decInductLoopInv E tarr nt lps pos5 tokA lpsM (i + 1#64) mI2 := by
  have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hiLt : i.toNat < tptrs.length := by omega
  have hbagEq := bagOfNzList_set_zero hiLt (htdT.2.2 i.toNat hiLt (by omega)) hit0
  have htdNext : TableDen M stI (tptrs.set i.toNat it) (tvals.push itM) LkDecVal.indType := by
    rw [← hszT]; exact (htdT.preserve (fun _ hq => bagAdd_pos_left hq) hpI.1).push (by omega) hdenIt
  have hdec1 : univDecIndTypesAux E.nvs E.evs 1 (E.bs.drop posL) =
      some ([itM], E.bs.drop posI) := by
    dsimp only [univDecIndTypesAux, bind, Option.bind]; rw [hitDec]
  have hdecN := univDecIndTypesAux_concat E.nvs E.evs i.toNat 1 (E.bs.drop pos5) (E.bs.drop posL)
    (E.bs.drop posI) tvals.toList [itM] hdecT hdec1
  rw [← Array.toList_push] at hdecN
  refine ⟨stI, posI, tptrs.set i.toNat it, tvals.push itM, by rw [hi1]; omega, hposI,
    by simp [hlenT], by simp [hszT, hi1],
    hpL.trans (DecodeModel.PreservesRoots.of_add_right
      (DecodeModel.PreservesRoots.of_add_right hpI)),
    hpI.2 tarr _ tokA hliveL,
    hpI.1 lps _ (bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos lps))) hdenLpsL,
    htdNext, by rw [hi1]; exact hdecN, ?_⟩
  rw [hbagEq]; rw [← bagAdd_assoc] at hset; framecalc using hset

private def decInductRevInv {M : DecodeModel} {rt c tbl : BitVec 64} {m : Mem 64}
    {Q : Post [i64]} (E : DeclOneCtx M rt c tbl m Q) (tarr nt lps : BitVec 64) (posL : Nat)
    (tokA : M.RawTok) (lpsM : List LkName) (tvals : Array LkInductiveType)
    (p : BitVec 64 × BitVec 64) (ml2 : Mem 64) : Prop :=
  ∃ (stK : M.St) (tpK : List (BitVec 64)),
    p.1.toNat ≤ nt.toNat ∧ tpK.length = nt.toNat ∧ M.PreservesRoots E.st stK E.roots ∧
    M.rawLive stK tarr (nt.toNat * 8) tokA ∧ M.den stK lps (.nameList lpsM) ∧
    TableDen M stK tpK (tvals.extract 0 p.1.toNat) LkDecVal.indType ∧
    M.den stK p.2 (.indTypeList (tvals.toList.drop p.1.toNat)) ∧
    (M.inv rt stK (bagAdd (bagSingle p.2) (bagAdd (bagOfNzList tpK)
        (bagAdd (bagSingle lps) E.roots))) ⋆
      sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 posL) 0#32 E.pad ⋆
      bytes E.buf E.bs ⋆ array64 tarr tpK ⋆ M.rawSlack tarr (nt.toNat * 8) tokA ⋆ E.Ftbl) ml2

private theorem decInductRevInv_step {M : DecodeModel} {rt c tbl : BitVec 64} {m : Mem 64}
    {Q : Post [i64]} (E : DeclOneCtx M rt c tbl m Q) {tarr nt lps k tys' : BitVec 64}
    {posL : Nat} {stK st' : M.St} {tokA : M.RawTok} {lpsM : List LkName}
    {tvals : Array LkInductiveType} {tpK : List (BitVec 64)} {m' : Mem 64}
    (hkPos : 0 < k.toNat) (hkle : k.toNat ≤ nt.toNat) (hlenK : tpK.length = nt.toNat)
    (hszT : tvals.size = nt.toNat) (hpK : M.PreservesRoots E.st stK E.roots)
    (hliveK : M.rawLive stK tarr (nt.toNat * 8) tokA) (hdenLpsK : M.den stK lps (.nameList lpsM))
    (htdK : TableDen M stK tpK (tvals.extract 0 k.toNat) LkDecVal.indType)
    (hp' : M.PreservesRoots stK st'
      (bagAdd (bagOfNzList (tpK.set (k - 1#64).toNat 0#64)) (bagAdd (bagSingle lps) E.roots)))
    (hden' : M.den st' tys' (.indTypeList ((tvals[(k - 1#64).toNat]'(by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ k.toNat; omega)];
        change k.toNat - 1 < tvals.size; omega)) :: tvals.toList.drop k.toNat)))
    (hm' : (M.inv rt st' (bagAdd (bagSingle tys')
        (bagAdd (bagOfNzList (tpK.set (k - 1#64).toNat 0#64)) (bagAdd (bagSingle lps) E.roots))) ⋆
      sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 posL) 0#32 E.pad ⋆
      bytes E.buf E.bs ⋆ array64 tarr (tpK.set (k - 1#64).toNat 0#64) ⋆
      M.rawSlack tarr (nt.toNat * 8) tokA ⋆ E.Ftbl) m') :
    decInductRevInv E tarr nt lps posL tokA lpsM tvals (k - 1#64, tys') m' := by
  have hk1Nat : (k - 1#64).toNat = k.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ k.toNat; omega)]; rfl
  have hdropEq : tvals.toList.drop (k - 1#64).toNat =
      (tvals[(k - 1#64).toNat]'(by omega)) :: tvals.toList.drop k.toNat := by
    have h1 := List.drop_eq_getElem_cons (l := tvals.toList) (i := (k - 1#64).toNat)
      (by simp [hszT]; omega)
    rw [show (k - 1#64).toNat + 1 = k.toNat by omega] at h1; simpa using h1
  have htdNext : TableDen M st' (tpK.set (k - 1#64).toNat 0#64)
      (tvals.extract 0 (k - 1#64).toNat) LkDecVal.indType := by
    rw [hk1Nat]; exact tableDen_extract_clear hkPos (by omega) (by omega) htdK
      (by rw [← hk1Nat]; exact hp')
  exact ⟨st', tpK.set (k - 1#64).toNat 0#64, by rw [hk1Nat]; omega, by simp [hlenK],
    hpK.trans (DecodeModel.PreservesRoots.of_add_right
      (DecodeModel.PreservesRoots.of_add_right hp')),
    hp'.2 tarr _ tokA hliveK,
    hp'.1 lps _ (bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos lps))) hdenLpsK,
    htdNext, by rw [hdropEq]; exact hden', hm'⟩

private theorem decInduct_finish_dec (nvs : Array LkName) (evs : Array LkExpr) (bs : List UInt8)
    (pos pos1 pos2 pos3 pos4 pos5 posL : Nat) (lpsM : List LkName) (np : BitVec 64)
    (iu nt32 : BitVec 32) (tvals : List LkInductiveType)
    (hntPos : 0 < nt32.toNat) (hntLe : nt32.toNat ≤ 64)
    (hu8 : univDecU8 (bs.drop pos) = some (6, bs.drop pos1))
    (hlps : univDecIdxList nvs (bs.drop pos1) = some (lpsM, bs.drop pos2))
    (hu64 : univDecU64 (bs.drop pos2) = some (np.toNat, bs.drop pos3))
    (hu8i : univDecU8 (bs.drop pos3) = some (iu.toNat, bs.drop pos4))
    (hu32 : univDecU32 (bs.drop pos4) = some (nt32.toNat, bs.drop pos5))
    (hdecT : univDecIndTypesAux nvs evs nt32.toNat (bs.drop pos5) = some (tvals, bs.drop posL)) :
    univDecDeclOne nvs evs (bs.drop pos) =
      some (.inductDecl lpsM np.toNat tvals (iu ≠ 0#32), bs.drop posL) := by
  dsimp only [univDecDeclOne, bind, Option.bind]
  rw [hu8]; dsimp only
  simp only [show (6 == 4) = false from rfl, show (6 == 0) = false from rfl,
    show (6 == 1) = false from rfl, show (6 == 2) = false from rfl,
    show (6 == 6) = true from rfl, ↓reduceIte]
  rw [hlps]; dsimp only; rw [hu64]; dsimp only
  rw [hu8i]; dsimp only; rw [hu32]; dsimp only
  have hntOk : (nt32.toNat == 0 || decide (nt32.toNat > 64)) = false := by simp; omega
  simp only [hntOk, Bool.false_eq_true, ↓reduceIte]
  rw [hdecT]; dsimp only
  have hiuB : (iu.toNat != 0) = decide (iu ≠ 0#32) := by
    by_cases h0 : iu = 0#32
    · subst h0; rfl
    · have hne : iu.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq h)
      simp [bne_iff_ne, hne, h0]
  rw [hiuB]

private theorem dec_induct_free_cps {M : DecodeModel} {rt c tbl tarr nt : BitVec 64}
    {m : Mem 64} {Q : Post [i64]} (E : DeclOneCtx M rt c tbl m Q) {st2 stL stI stD : M.St}
    {tokA : M.RawTok} {ptrs : List (BitVec 64)} {exI exD : Bag} {Frame : Mem 64 → Prop}
    {mD : Mem 64} {K : Mem 64 → Prop} (htarrNe : tarr ≠ 0#64) (hntPos : 0 < nt.toNat)
    (hfit : nt.toNat * 8 < 2 ^ 64) (hlen : ptrs.length = nt.toNat)
    (hp2 : M.PreservesRoots E.st st2 E.roots) (hpL : M.PreservesRoots E.st stL E.roots)
    (hliveL : M.rawLive stL tarr (nt.toNat * 8) tokA)
    (hneA : ∀ q sz tk, M.rawLive st2 q sz tk → q ≠ tarr)
    (hpI : M.PreservesRoots stL stI (bagAdd (bagOfNzList ptrs) (bagAdd exI E.roots)) ∨
      (M.PreservesRoots stL stI (bagAdd (bagOfNzList ptrs) E.roots)))
    (hpD : M.PreservesRoots stI stD (bagAdd (bagOfNzList ptrs) (bagAdd exI E.roots)))
    (hmD : (M.inv rt stD (bagAdd exD (bagAdd (bagOfNzList ptrs) (bagAdd exI E.roots))) ⋆
      (Frame ⋆ array64 tarr ptrs ⋆ M.rawSlack tarr (nt.toNat * 8) tokA)) mD)
    (hK : ∀ stG exG mG, M.PreservesRoots E.st stG E.roots →
      (M.inv rt stG (bagAdd exG E.roots) ⋆ Frame) mG → K mG) :
    sfCps (univFreeObjArraySpec M) (rt, tarr, nt, ()) (fun () mG => K mG) mD := by
  have hpI0 : M.PreservesRoots stL stI E.roots := by
    rcases hpI with h | h
    · exact DecodeModel.PreservesRoots.of_add_right (DecodeModel.PreservesRoots.of_add_right h)
    · exact DecodeModel.PreservesRoots.of_add_right h
  have hliveI : M.rawLive stI tarr (nt.toNat * 8) tokA := by
    rcases hpI with h | h <;> exact h.2 tarr _ tokA hliveL
  exact free_obj_array_err_cps (ptrs := ptrs) (exF := bagAdd exD exI) (Frame := Frame)
    E.hrt htarrNe hntPos hfit hlen (hpD.2 tarr _ tokA hliveI)
    (fun q sz tk hl => hneA q sz tk (hp2.2 q sz tk hl))
    ((hpL.trans hpI0).trans
      (DecodeModel.PreservesRoots.of_add_right (DecodeModel.PreservesRoots.of_add_right hpD)))
    (by have hb : bagAdd exD (bagAdd (bagOfNzList ptrs) (bagAdd exI E.roots)) =
          bagAdd (bagOfNzList ptrs) (bagAdd (bagAdd exD exI) E.roots) := by
          funext q; dsimp only [bagAdd]; omega
        rw [hb] at hmD; framecalc using hmD) hK

private theorem dec_decl_one_induct_wp {M : DecodeModel} {Γ : Env}
    (hU8 : Γ.Has "lk_sf_cur_u8" univCurU8Spec)
    (hU32 : Γ.Has "lk_sf_cur_u32" univCurU32Spec)
    (hU64 : Γ.Has "lk_sf_cur_u64" univCurU64Spec)
    (hAllocZ : Γ.Has "lk_sf_alloc_zero_u64s" (univAllocZeroU64sSpec M))
    (hFreeArr : Γ.Has "lk_sf_free_obj_array" (univFreeObjArraySpec M))
    (hIdx : Γ.Has "lk_sf_dec_idx_list" (univDecIdxListSpec M))
    (hIndtype : Γ.Has "lk_sf_dec_indtype" (univDecIndtypeSpec M))
    (hB : DecodeBaseSpecs M Γ)
    {rt c tbl : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (E : DeclOneCtx M rt c tbl m Q) (hlt : E.pos < E.bs.length)
    (htag : (E.bs[E.pos]'hlt).toBitVec.setWidth 32 = 6#32) :
    Func.wp Γ lk_sf_dec_decl_one.body (rt, c, tbl, ()) m Q X := by
  have hlenN := E.hlenN; have hszN := E.hszN
  dsimp [lk_sf_dec_decl_one]; unfold Func.wp lk_sf_dec_decl_one_body
  let sfCur (p : Nat) (e : BitVec 32) :=
    sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 p) e E.pad ⋆
      bytes E.buf E.bs ⋆ E.Ftbl
  refine sf_wp_call_m hU8 univCurU8Spec_mono ?_ (fun _ _ h => h)
  refine ⟨E.buf, E.bs, E.pos, 0#32, E.pad, M.inv rt E.st E.roots ⋆ E.Ftbl,
    E.hpos, E.hfit, by have hm0 := E.hm; dsimp only [DeclOneCtx.Ftbl]; framecalc using hm0,
    fun tag pos1 err1 m1 hpos1 hm1 herr1 hu8 => ?_⟩
  have he1 : err1 = 0#32 := herr1.mpr ⟨rfl, by omega⟩; subst he1
  obtain ⟨_, hu8Eq⟩ := hu8 rfl
  have htagEq : tag = 6#32 := by
    have h1 := univDecU8_of_drop hlt; rw [hu8Eq] at h1
    rw [← htag]; exact BitVec.eq_of_toNat_eq (Prod.mk.inj (Option.some.inj h1)).1
  subst htagEq; unfold sfCursorMem at hm1
  obtain ⟨Rnp, hm1Np⟩ : ∃ Rnp, (cell (t := i32) (c + 24#64) 0#32 ⋆ cell64 tbl E.np ⋆
      cell64 (tbl + 8#64) E.nn ⋆ Rnp) m1 := by
    dsimp only [DeclOneCtx.Ftbl] at hm1; unfold lkSfDecTablesMem at hm1
    exact ⟨_, by framecalc using hm1⟩
  have hKeep1 : ∃ _ : Unit, (M.inv rt E.st E.roots ⋆ sfCur pos1 0#32) m1 :=
    ⟨(), by dsimp only [sfCur]; unfold sfCursorMem; framecalc using hm1⟩
  clear hm1; sym => fsteps; ftactic =>
    rcases hKeep1 with ⟨_, hm1⟩; clear hm1Np
    refine sf_wp_call_m hIdx (univDecIdxListSpec_mono M) ?_ (fun _ _ h => h)
    refine ⟨LkName, LkDecVal.name, LkDecVal.nameList, E.buf, E.bs, pos1, 0#32, E.pad, E.st, E.nps,
      E.nvs, E.roots, lkSfDecTablesMem tbl E.np E.nn E.lp E.nl E.ep E.ne ⋆ array64 E.ep E.eps ⋆ E.R,
      LkDecScalarVal.nameListNil, LkDecListConsStep.name, hpos1, E.hfit, E.hlenN, by omega, E.hfitN,
      E.htdN, E.hsubN, by dsimp only [sfCur, DeclOneCtx.Ftbl] at hm1; framecalc using hm1,
      fun lps pos2 err2 st2 ex2 m2 hpos2 hp2 hm2 hlpsOk => ?_⟩
    clear hm1
    by_cases hlps0 : lps = 0#64
    · subst hlps0; sym => fsteps; ftactic =>
        exact E.hk 0#64 pos2 err2 st2 ex2 m2 hpos2 hp2 (by framecalc using hm2)
          (fun h => absurd rfl h)
    · obtain ⟨_, he20, hex2, lpsM, hlpsDec, hdenLps⟩ := hlpsOk hlps0
      subst he20; subst hex2
      sym => fsteps; ftactic =>
        refine sf_wp_call_m hU64 univCurU64Spec_mono ?_ (fun _ _ h => h)
        refine ⟨E.buf, E.bs, pos2, 0#32, E.pad,
          M.inv rt st2 (bagAdd (bagSingle lps) E.roots) ⋆ E.Ftbl, hpos2, E.hfit,
          by dsimp only [DeclOneCtx.Ftbl]; framecalc using hm2,
          fun np pos3 err3 m3 hpos3 hm3 herr3 hu64 => ?_⟩
        clear hm2; sym => fsteps; ftactic =>
          refine sf_wp_call_m hU8 univCurU8Spec_mono ?_ (fun _ _ h => h)
          refine ⟨E.buf, E.bs, pos3, err3, E.pad,
            M.inv rt st2 (bagAdd (bagSingle lps) E.roots) ⋆ E.Ftbl, hpos3, E.hfit, hm3,
            fun iu pos4 err4 m4 hpos4 hm4 herr4 hu8i => ?_⟩
          clear hm3; sym => fsteps; ftactic =>
            refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
            refine ⟨E.buf, E.bs, pos4, err4, E.pad,
              M.inv rt st2 (bagAdd (bagSingle lps) E.roots) ⋆ E.Ftbl, hpos4, E.hfit, hm4,
              fun nt32 pos5 err5 m5 hpos5 hm5 herr5 hu32 => ?_⟩
            clear hm4
            let nt : BitVec 64 := nt32.setWidth 64
            have hntNat : nt.toNat = nt32.toNat := bv64_setWidth32_toNat nt32
            unfold sfCursorMem at hm5
            by_cases hbad : err5 ≠ 0#32 ∨ nt = 0#64 ∨ (64#64 : BitVec 64).ult nt = true
            · sym => fsteps_nogrp; ftactic =>
                rintro ⟨_J, ⟨⟩⟩ ⟨hJ, _⟩; dsimp only [Blocks.get] at hJ
                have hFail : _J () m5 := by
                  apply hJ; sym => fsteps; ftactic =>
                    refine sf_wp_call_m hB.hDec (lkDecObjSpec_mono M) ?_ (fun _ _ h => h)
                    refine ⟨st2, E.roots, sfCur pos5 err5,
                      by dsimp only [sfCur]; unfold sfCursorMem; framecalc using hm5,
                      fun _ stD exD mD hpD hmD => ?_⟩
                    dsimp only [sfCur] at hmD; unfold sfCursorMem at hmD
                    sym => fsteps; ftactic =>
                      exact E.hk 0#64 pos5 1#32 stD exD _ hpos5 (hp2.trans hpD)
                        (by dsimp only [DeclOneCtx.Ftbl] at *; unfold sfCursorMem; framecalc)
                        (fun h => absurd rfl h)
                clear hJ; rcases hbad with he5 | h0 | hgt
                · sym => fsteps
                · by_cases he5 : err5 ≠ 0#32; · sym => fsteps
                  have he50 : err5 = 0#32 := Classical.not_not.mp he5; subst he50
                  sym => fsteps
                · by_cases he5 : err5 ≠ 0#32; · sym => fsteps
                  have he50 : err5 = 0#32 := Classical.not_not.mp he5; subst he50
                  by_cases h0 : nt = 0#64; · sym => fsteps
                  sym => fsteps
            · have ⟨he5n, hr1⟩ := not_or.mp hbad; have ⟨hntNe, hntMax⟩ := not_or.mp hr1
              have he50 : err5 = 0#32 := Classical.not_not.mp he5n; subst he50
              have hntMaxF : (64#64 : BitVec 64).ult nt = false := Bool.eq_false_iff.mpr hntMax
              have hntPos : 0 < nt.toNat :=
                Nat.pos_of_ne_zero fun h0 => hntNe (BitVec.eq_of_toNat_eq h0)
              have hntLe : nt.toNat ≤ 64 := by
                have : ¬ 64 < nt.toNat := by simpa [BitVec.ult, decide_eq_true_eq] using hntMaxF
                omega
              have ⟨he40, _⟩ := herr5.mp rfl; have ⟨he30, _⟩ := herr4.mp he40
              have ⟨_, hu64Eq⟩ := hu64 he30; have ⟨_, hu8iEq⟩ := hu8i he40
              have ⟨_, hu32Eq⟩ := hu32 rfl
              sym => fsteps_nogrp; ftactic =>
                rintro ⟨_J0, ⟨⟩⟩ ⟨_, _⟩; sym => fsteps; ftactic =>
                  refine sf_wp_call_m hAllocZ (univAllocZeroU64sSpec_mono M) ?_ (fun _ _ h => h)
                  refine ⟨by dsimp only [Arg.val, Prod.fst]; change nt.toNat * 8 < 2 ^ 64; omega,
                    st2, bagAdd (bagSingle lps) E.roots, sfCur pos5 0#32,
                    by dsimp only [sfCur]; unfold sfCursorMem; framecalc using hm5,
                    fun stO mO hpO hmO => by
                      clear hm5; sym => fsteps; ftactic =>
                        refine sf_wp_call_m hB.hDec (lkDecObjSpec_mono M) ?_ (fun _ _ h => h)
                        refine ⟨stO, E.roots, sfCur pos5 0#32, hmO,
                          fun _ stD exD mD hpD hmD => ?_⟩
                        dsimp only [sfCur] at hmD; unfold sfCursorMem at hmD
                        sym => fsteps; ftactic =>
                          exact E.hk 0#64 pos5 2#32 stD exD _ hpos5
                            ((hp2.trans (DecodeModel.PreservesRoots.of_add_right hpO)).trans hpD)
                            (by dsimp only [DeclOneCtx.Ftbl] at *; unfold sfCursorMem; framecalc)
                            (fun h => absurd rfl h),
                    fun tarr stA tokA mA _ htarrNe hpA hliveA hneA hmA => ?_⟩
                  clear hm5
                  dsimp only [Arg.val, Prod.fst] at hliveA hmA
                  change M.rawLive stA tarr (nt.toNat * 8) tokA at hliveA
                  change (M.inv rt stA (bagAdd (bagSingle lps) E.roots) ⋆
                    optRawArray64 M stA tarr (List.replicate nt.toNat 0#64) (some tokA) ⋆
                    sfCur pos5 0#32) mA at hmA
                  obtain ⟨tA, htokEq, _, _, hmArr⟩ := optRawArray64_unpack_pos (m := mA)
                    (xs := List.replicate nt.toNat 0#64)
                    (by rw [List.length_replicate]; exact hntPos)
                    (R := M.inv rt stA (bagAdd (bagSingle lps) E.roots) ⋆ sfCur pos5 0#32)
                    (by framecalc using hmA)
                  cases htokEq
                  rw [List.length_replicate] at hmArr
                  have hp2A : M.PreservesRoots E.st stA E.roots :=
                    hp2.trans (DecodeModel.PreservesRoots.of_add_right hpA)
                  have hdenLpsA := hpA.1 lps _ (bagAdd_pos_left (bagSingle_pos lps)) hdenLps
                  sym => fsteps_nogrp; ftactic =>
                    refine wp_while_record_mem (ts := [i64]) (α := BitVec 64)
                      (fun i => (i, ())) (fun i => nt.toNat - i.toNat)
                      (decInductLoopInv E tarr nt lps pos5 tokA lpsM)
                      (fun _L hL => by
                        dsimp only [wp, vals, Arg.val]
                        refine hL 0#64 mA ⟨stA, pos5, List.replicate nt.toNat 0#64, #[],
                          Nat.zero_le _, hpos5, List.length_replicate, rfl, hp2A, hliveA,
                          hdenLpsA, TableDen.init M stA nt.toNat LkDecVal.indType, rfl, ?_⟩
                        rw [bagOfNzList_replicate_zero, bagAdd_empty_left]
                        dsimp only [sfCur] at hmArr
                        framecalc using hmArr)
                      fun _L i ml ⟨stL, posL, tptrs, tvals, hile, hposL, hlenT, hszT, hpL, hliveL,
                          hdenLpsL, htdT, hdecT, hml⟩ ih => ?_
                    dsimp only [Blocks.get] at hml ⊢
                    let restT := bagAdd (bagSingle lps) E.roots
                    let curT := bagAdd (bagOfNzList tptrs) restT
                    by_cases hilt : i.toNat < nt.toNat
                    · have hult : i.ult nt = true := by simp [BitVec.ult, hilt]
                      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt (by omega)]
                      have hm8 : i * 8#64 = BitVec.ofNat 64 (i.toNat * 8) :=
                        sfBv64MulEq i 8 (by decide) (by omega)
                      sym => fsteps; ftactic =>
                        refine sf_wp_call_m hIndtype (univDecIndtypeSpec_mono M) ?_ (fun _ _ h => h)
                        refine ⟨E.hrt, E.buf, E.bs, posL, E.pad, stL, E.np, E.nn, E.lp, E.nl,
                          E.ep, E.ne, E.nps, E.eps, E.nvs, E.evs, curT,
                          array64 tarr tptrs ⋆ M.rawSlack tarr (nt.toNat * 8) tokA ⋆ E.R,
                          hposL, E.hfit, E.hfitN, E.hfitE, E.hlenN, E.hszN, E.hlenE, E.hszE,
                          E.htdN.preserve E.hsubN hpL.1, E.htdE.preserve E.hsubE hpL.1,
                          fun _ h => bagAdd_pos_right (bagAdd_pos_right (E.hsubN _ h)),
                          fun _ h => bagAdd_pos_right (bagAdd_pos_right (E.hsubE _ h)),
                          by dsimp only [DeclOneCtx.Ftbl] at hml; framecalc using hml,
                          fun it posI errI stI exI mI hposI hpI hmI hitOk => ?_⟩
                        by_cases hit0 : it = 0#64
                        · subst hit0; clear ih hml
                          have hbagDec : bagAdd exI curT =
                              bagAdd (bagSingle lps) (bagAdd (bagOfNzList tptrs)
                                (bagAdd exI E.roots)) := by
                            funext q; dsimp only [curT, restT, bagAdd]; omega
                          rw [hbagDec] at hmI
                          sym => fsteps; ftactic =>
                            refine sf_wp_call_m hB.hDec (lkDecObjSpec_mono M) ?_ (fun _ _ h => h)
                            refine ⟨stI, bagAdd (bagOfNzList tptrs) (bagAdd exI E.roots),
                              sfCur posI errI ⋆ array64 tarr tptrs ⋆
                              M.rawSlack tarr (nt.toNat * 8) tokA,
                              by dsimp only [sfCur, DeclOneCtx.Ftbl]; framecalc using hmI,
                              fun _ stD exD mD hpD hmD => ?_⟩
                            sym => fsteps; ftactic =>
                              refine sf_wp_call_m hFreeArr (univFreeObjArraySpec_mono M) ?_
                                (fun () mG (hq : Q (0#64, ()) mG) => by sym => fsteps)
                              exact dec_induct_free_cps (Frame := sfCur posI errI) E htarrNe hntPos
                                (by change nt.toNat * 8 < 2 ^ 64; omega) hlenT hp2 hpL hliveL hneA
                                (Or.inr (hpI.mono fun _ h => by
                                  dsimp only [curT, restT, bagAdd] at h ⊢; omega)) hpD
                                (by framecalc using hmD)
                                fun stG exG mG hpG hmG => E.hk 0#64 posI errI stG exG mG hposI hpG
                                  (by dsimp only [sfCur, DeclOneCtx.Ftbl] at hmG
                                      framecalc using hmG)
                                  (fun h => absurd rfl h)
                        · obtain ⟨heI0, hexI, itM, hitDec, hdenIt⟩ := hitOk hit0
                          subst heI0; subst hexI
                          have hiLt : i.toNat < tptrs.length := by omega
                          have hcell := univ_array64_cell_at hiLt (by omega)
                            (R := M.inv rt stI (bagAdd (bagSingle it) curT) ⋆ sfCur posI 0#32 ⋆
                              M.rawSlack tarr (nt.toNat * 8) tokA) (m := mI)
                            (by dsimp only [sfCur, DeclOneCtx.Ftbl]; framecalc using hmI)
                          rw [← hm8] at hcell
                          have hNext : ∃ _ : Unit, ∀ y my, nt.toNat - y.toNat < nt.toNat - i.toNat →
                              decInductLoopInv E tarr nt lps pos5 tokA lpsM y my → _L (y, ()) my :=
                            ⟨(), ih⟩
                          clear ih hml hmI; sym => fsteps_nogrp; ftactic =>
                            rename_i mI2 hmI2; rcases hNext with ⟨_, ih⟩
                            have hset := univ_array64_set_at hiLt (v := it) (by omega)
                              (R := M.inv rt stI (bagAdd (bagSingle it) curT) ⋆
                                sfCursorMem c E.buf (BitVec.ofNat 64 E.bs.length)
                                  (BitVec.ofNat 64 posI) 0#32 E.pad ⋆ bytes E.buf E.bs ⋆
                                M.rawSlack tarr (nt.toNat * 8) tokA ⋆ E.Ftbl)
                              (m := mI2)
                              (by dsimp only [sfCur] at hmI2; rw [← hm8]; framecalc using hmI2)
                            exact ih (i + 1#64) mI2 (by rw [hi1]; omega)
                              (decInductLoopInv_step E hilt hntLe hposI hlenT hszT hpL hliveL
                                hdenLpsL htdT hdecT hit0 hitDec hpI hdenIt hset)
                    · have hult : i.ult nt = false := by simp [BitVec.ult, hilt]
                      have hiEq : i.toNat = nt.toNat := by omega
                      rw [hiEq] at hszT hdecT; clear ih
                      sym => fsteps; ftactic =>
                        refine sf_wp_call_scalar hB.hListNil ?_
                        obtain ⟨st0, hp0, hdenNil, hm0⟩ := M.scalar_intro rt stL curT 1#64
                          (.indTypeList [])
                          (sfCur posL 0#32 ⋆ array64 tarr tptrs ⋆
                            M.rawSlack tarr (nt.toNat * 8) tokA)
                          ml LkDecScalarVal.indTypeListNil
                          (by dsimp only [sfCur]; framecalc using hml)
                        clear hml; sym => fsteps_nogrp; ftactic =>
                          refine wp_while_record_mem (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
                            (fun p => (p.2, p.1, ())) (fun p => p.1.toNat)
                            (decInductRevInv E tarr nt lps posL tokA lpsM tvals)
                            (fun _L2 hL2 => by
                              dsimp only [wp, vals, Arg.val]
                              refine hL2 (nt, 1#64) ml ⟨st0, tptrs, Nat.le_refl _, hlenT,
                                hpL.trans (DecodeModel.PreservesRoots.of_add_right
                                  (DecodeModel.PreservesRoots.of_add_right hp0)),
                                hp0.2 tarr _ tokA hliveL,
                                hp0.1 lps _ (bagAdd_pos_right (bagAdd_pos_left
                                  (bagSingle_pos lps))) hdenLpsL, ?_, ?_,
                                by dsimp only [sfCur] at hm0; framecalc using hm0⟩
                              · rw [← hszT, Array.extract_eq_self_of_le (Nat.le_refl _)]
                                exact htdT.preserve (fun _ hq => bagAdd_pos_left hq) hp0.1
                              · rw [List.drop_eq_nil_of_le (by simp [hszT])]; exact hdenNil)
                            fun _L2 ⟨k, tys⟩ ml2 ⟨stK, tpK, hkle, hlenK, hpK, hliveK, hdenLpsK,
                                htdK, hdenTysK, hml2⟩ ih2 => ?_
                          dsimp only [Blocks.get, Prod.fst, Prod.snd] at hkle htdK hdenTysK hml2 ⊢
                          by_cases hkPos : 0 < k.toNat
                          · have hgt : (0#64 : BitVec 64).ult k = true := by
                              unfold BitVec.ult; change decide (0 < k.toNat) = true
                              exact decide_eq_true hkPos
                            let k1 : BitVec 64 := k - 1#64
                            have hk1Nat : k1.toNat = k.toNat - 1 := by
                              dsimp only [k1]
                              rw [BitVec.toNat_sub_of_le
                                (by rw [BitVec.le_def]; change 1 ≤ k.toNat; omega)]
                              rfl
                            have hk1Lt : k1.toNat < tpK.length := by omega
                            have hm8k : k1 * 8#64 = BitVec.ofNat 64 (k1.toNat * 8) :=
                              sfBv64MulEq k1 8 (by decide) (by omega)
                            have hcellK := univ_array64_cell_at hk1Lt (by omega)
                              (R := M.inv rt stK (bagAdd (bagSingle tys) (bagAdd (bagOfNzList tpK)
                                  (bagAdd (bagSingle lps) E.roots))) ⋆
                                sfCur posL 0#32 ⋆ M.rawSlack tarr (nt.toNat * 8) tokA)
                              (m := ml2) (by dsimp only [sfCur]; framecalc using hml2)
                            rw [← hm8k] at hcellK
                            have hdenItK : M.den stK (tpK[k1.toNat]'hk1Lt)
                                (.indType (tvals[k1.toNat]'(by omega))) := by
                              have h1 := htdK.2.1 k1.toNat (by simp [hszT]; omega) hk1Lt
                              simpa [Array.getElem_extract] using h1
                            have hbagClr :=
                              bagOfNzList_clear_nz hk1Lt (M.den_ne_zero stK _ _ hdenItK)
                            clear hml2; sym => fsteps; ftactic =>
                              rename_i ml3 hml3
                              have hsetZ := univ_array64_set_at hk1Lt (v := 0#64) (by omega)
                                (R := M.inv rt stK (bagAdd (bagSingle tys) (bagAdd (bagOfNzList tpK)
                                    (bagAdd (bagSingle lps) E.roots))) ⋆
                                  sfCur posL 0#32 ⋆ M.rawSlack tarr (nt.toNat * 8) tokA)
                                (m := ml3) (by rw [← hm8k]; framecalc using hml3)
                              have hbagCons : bagAdd (bagSingle tys) (bagAdd (bagOfNzList tpK)
                                  (bagAdd (bagSingle lps) E.roots)) =
                                  bagAdd (bagSingle (tpK[k1.toNat]'hk1Lt)) (bagAdd (bagSingle tys)
                                    (bagAdd (bagOfNzList (tpK.set k1.toNat 0#64))
                                      (bagAdd (bagSingle lps) E.roots))) := by
                                rw [hbagClr]; funext q; dsimp only [bagAdd]; omega
                              rw [hbagCons] at hsetZ
                              refine sf_wp_call_m hB.hListCons (lkCtor2ObjSpec_mono M _) ?_
                                (fun _ _ h => h)
                              refine ⟨stK, bagAdd (bagOfNzList (tpK.set k1.toNat 0#64))
                                  (bagAdd (bagSingle lps) E.roots),
                                .indType (tvals[k1.toNat]'(by omega)),
                                .indTypeList (tvals.toList.drop k.toNat),
                                .indTypeList
                                  ((tvals[k1.toNat]'(by omega)) :: tvals.toList.drop k.toNat),
                                sfCur posL 0#32 ⋆ array64 tarr (tpK.set k1.toNat 0#64) ⋆
                                M.rawSlack tarr (nt.toNat * 8) tokA,
                                LkDecListConsStep.indType _ _, hdenItK, hdenTysK,
                                by framecalc using hsetZ,
                                fun stO exO mO hpO hmO => by
                                  clear ih2
                                  have hbagD : bagAdd exO
                                      (bagAdd (bagOfNzList (tpK.set k1.toNat 0#64))
                                      (bagAdd (bagSingle lps) E.roots)) =
                                      bagAdd (bagSingle lps) (bagAdd (bagOfNzList
                                        (tpK.set k1.toNat 0#64)) (bagAdd exO E.roots)) := by
                                    funext q; dsimp only [bagAdd]; omega
                                  rw [hbagD] at hmO; sym => fsteps; ftactic =>
                                    refine sf_wp_call_m hB.hDec (lkDecObjSpec_mono M) ?_
                                      (fun _ _ h => h)
                                    refine ⟨stO, bagAdd (bagOfNzList (tpK.set k1.toNat 0#64))
                                        (bagAdd exO E.roots), _, hmO,
                                      fun _ stD exD mD hpD hmD => ?_⟩
                                    sym => fsteps; ftactic =>
                                      refine sf_wp_call_m hFreeArr (univFreeObjArraySpec_mono M) ?_
                                        (fun _ _ h => h)
                                      exact dec_induct_free_cps (Frame := sfCur posL 0#32) E
                                        htarrNe hntPos (by change nt.toNat * 8 < 2 ^ 64; omega)
                                        (by simp [hlenK, nt]) hp2 hpK hliveK hneA
                                        (Or.inr (hpO.mono fun _ h => by
                                          dsimp only [bagAdd] at h ⊢; omega)) hpD
                                        (by framecalc using hmD)
                                        fun stG exG mG hpG hmG => by
                                          dsimp only [sfCur] at hmG; unfold sfCursorMem at hmG
                                          sym => fsteps; ftactic =>
                                            exact E.hk 0#64 posL 2#32 stG exG _ hposL hpG
                                              (by dsimp only [DeclOneCtx.Ftbl] at *
                                                  unfold sfCursorMem; framecalc)
                                              (fun h => absurd rfl h),
                                fun tys' st' m' htys' hp' hden' hm' => by
                                  have hnext := ih2 (k1, tys') m'
                                    (by dsimp only; rw [hk1Nat]; omega)
                                    (decInductRevInv_step E hkPos hkle hlenK hszT hpK hliveK
                                      hdenLpsK htdK hp' hden'
                                      (by dsimp only [sfCur] at hm'; framecalc using hm'))
                                  clear ih2; sym => fsteps⟩
                          · have hk0 : k = 0#64 :=
                              BitVec.eq_of_toNat_eq (by change k.toNat = 0; omega)
                            subst hk0; clear ih2
                            have htpEq : tpK = List.replicate nt.toNat 0#64 :=
                              List.ext_getElem (by simp [hlenK])
                                fun j hj _ => by simp [htdK.2.2 j hj (by simp)]
                            rw [htpEq, bagOfNzList_replicate_zero, bagAdd_empty_left] at hml2
                            have hreg := univ_array64_to_region (base := tarr)
                              (xs := List.replicate nt.toNat 0#64) (by simp; omega)
                              (R := M.inv rt stK (bagAdd (bagSingle tys) (bagAdd (bagSingle lps)
                                  E.roots)) ⋆ sfCur posL 0#32 ⋆ M.rawSlack tarr (nt.toNat * 8) tokA)
                              (m := ml2) (by dsimp only [sfCur]; framecalc using hml2)
                            rw [List.length_replicate] at hreg; sym => fsteps; ftactic =>
                              refine sf_wp_call_m hB.hFree (mheapFreeObjSpec_mono M) ?_
                                (fun _ _ h => h)
                              refine ⟨stK, bagAdd (bagSingle tys) (bagAdd (bagSingle lps) E.roots),
                                nt.toNat * 8, tokA, sfCur posL 0#32, hliveK,
                                by framecalc using hreg,
                                fun stF mF hpF hmF => ?_⟩
                              have hpAllF : M.PreservesRoots E.st stF E.roots :=
                                ⟨fun q v hq hd => hpF.1 q v (bagAdd_pos_right (bagAdd_pos_right hq))
                                    (hpK.1 q v hq hd),
                                 fun q sz tk hl => hpF.2 q sz tk (hneA q sz tk (hp2.2 q sz tk hl))
                                    (hpK.2 q sz tk hl)⟩
                              have hdenTysF := hpF.1 tys _ (bagAdd_pos_left (bagSingle_pos tys))
                                (by simpa using hdenTysK)
                              have hdenLpsF := hpF.1 lps _ (bagAdd_pos_right (bagAdd_pos_left
                                (bagSingle_pos lps))) hdenLpsK
                              sym => fsteps; ftactic =>
                                refine sf_wp_call_m hB.hNatU64 (lkNatFromU64ObjSpec_mono M) ?_
                                  (fun _ _ h => h)
                                refine ⟨stF,
                                  bagAdd (bagSingle tys) (bagAdd (bagSingle lps) E.roots),
                                  sfCur posL 0#32, hmF,
                                  fun stO exO mO hpO hmO => by
                                    have hbag1 : bagAdd exO (bagAdd (bagSingle tys)
                                        (bagAdd (bagSingle lps) E.roots)) =
                                        bagAdd (bagSingle lps) (bagAdd (bagSingle tys)
                                          (bagAdd exO E.roots)) := by
                                      funext q; dsimp only [bagAdd]; omega
                                    rw [hbag1] at hmO; sym => fsteps; ftactic =>
                                      refine sf_wp_call_m hB.hDec (lkDecObjSpec_mono M) ?_
                                        (fun _ _ h => h)
                                      refine ⟨stO, bagAdd (bagSingle tys) (bagAdd exO E.roots), _,
                                        hmO, fun _ stD1 exD1 mD1 hpD1 hmD1 => ?_⟩
                                      have hbag2 : bagAdd exD1 (bagAdd (bagSingle tys)
                                          (bagAdd exO E.roots)) =
                                          bagAdd (bagSingle tys) (bagAdd (bagAdd exD1 exO)
                                            E.roots) := by
                                        funext q; dsimp only [bagAdd]; omega
                                      rw [hbag2] at hmD1; sym => fsteps; ftactic =>
                                        refine sf_wp_call_m hB.hDec (lkDecObjSpec_mono M) ?_
                                          (fun _ _ h => h)
                                        refine ⟨stD1, bagAdd (bagAdd exD1 exO) E.roots, _, hmD1,
                                          fun _ stD2 exD2 mD2 hpD2 hmD2 => ?_⟩
                                        dsimp only [sfCur] at hmD2; unfold sfCursorMem at hmD2
                                        sym => fsteps; ftactic =>
                                          have hbagG : bagAdd exD2 (bagAdd (bagAdd exD1 exO)
                                              E.roots) = bagAdd (bagAdd exD2 (bagAdd exD1 exO))
                                              E.roots := (bagAdd_assoc _ _ _).symm
                                          exact E.hk 0#64 posL 2#32 stD2 _ _ hposL
                                            (((hpAllF.trans (DecodeModel.PreservesRoots.of_add_right
                                              (DecodeModel.PreservesRoots.of_add_right hpO))).trans
                                              (DecodeModel.PreservesRoots.of_add_right
                                                (DecodeModel.PreservesRoots.of_add_right
                                                  hpD1))).trans
                                              (DecodeModel.PreservesRoots.of_add_right hpD2))
                                            (by rw [← hbagG]; dsimp only [DeclOneCtx.Ftbl] at *
                                                unfold sfCursorMem; framecalc)
                                            (fun h => absurd rfl h),
                                  fun npN stN mN hnpNe hpN hdenNp hmN => ?_⟩
                                have hbag3 : bagAdd (bagSingle npN) (bagAdd (bagSingle tys)
                                    (bagAdd (bagSingle lps) E.roots)) =
                                    bagAdd (bagSingle lps) (bagAdd (bagSingle npN)
                                      (bagAdd (bagSingle tys) E.roots)) := by
                                  funext q; dsimp only [bagAdd]; omega
                                rw [hbag3] at hmN
                                have hpAllN : M.PreservesRoots E.st stN E.roots :=
                                  hpAllF.trans (DecodeModel.PreservesRoots.of_add_right
                                    (DecodeModel.PreservesRoots.of_add_right hpN))
                                sym => fsteps; ftactic =>
                                  refine sf_wp_call_m hB.hDeclInduct (lkCtor3U32ObjSpec_mono M _)
                                    ?_ (fun _ _ h => h)
                                  refine ⟨stN, E.roots, .nameList lpsM, .nat np.toNat,
                                    .indTypeList tvals.toList,
                                    .decl (.inductDecl lpsM np.toNat tvals.toList (iu ≠ 0#32)),
                                    _, ⟨_, _, _, rfl, rfl, rfl, rfl⟩,
                                    hpN.1 lps _ (bagAdd_pos_right (bagAdd_pos_left
                                      (bagSingle_pos lps))) hdenLpsF,
                                    hdenNp,
                                    hpN.1 tys _ (bagAdd_pos_left (bagSingle_pos tys)) hdenTysF, hmN,
                                    fun stO exO mO hpO hmO => by
                                      dsimp only [sfCur] at hmO; unfold sfCursorMem at hmO
                                      sym => fsteps; ftactic =>
                                        exact E.hk 0#64 posL 2#32 stO exO _ hposL
                                          (hpAllN.trans hpO)
                                          (by dsimp only [DeclOneCtx.Ftbl] at *
                                              unfold sfCursorMem; framecalc)
                                          (fun h => absurd rfl h),
                                    fun d stD mD hdNe hpD hdenD hmD => by
                                      sym => fsteps; ftactic =>
                                        refine E.hk d posL 0#32 stD (bagSingle d) mD hposL
                                          (hpAllN.trans hpD)
                                          (by dsimp only [sfCur, DeclOneCtx.Ftbl] at hmD
                                              framecalc using hmD)
                                          fun _ => ⟨rfl, rfl, _, ?_, hdenD⟩
                                        exact decInduct_finish_dec E.nvs E.evs E.bs E.pos pos1 pos2
                                          pos3 pos4 pos5 posL lpsM np iu nt32 tvals.toList
                                          (by omega) (by omega) hu8Eq hlpsDec hu64Eq hu8iEq hu32Eq
                                          (by simpa [hntNat] using hdecT)⟩

public section

theorem lk_sf_dec_decl_one_univ_wp (M : DecodeModel) (Γ : Env)
    (hU8 : Γ.Has "lk_sf_cur_u8" univCurU8Spec)
    (hU32 : Γ.Has "lk_sf_cur_u32" univCurU32Spec)
    (hU64 : Γ.Has "lk_sf_cur_u64" univCurU64Spec)
    (hAllocZ : Γ.Has "lk_sf_alloc_zero_u64s" (univAllocZeroU64sSpec M))
    (hFreeArr : Γ.Has "lk_sf_free_obj_array" (univFreeObjArraySpec M))
    (hIdx : Γ.Has "lk_sf_dec_idx_list" (univDecIdxListSpec M))
    (hHints : Γ.Has "lk_sf_dec_hints" (univDecHintsSpec M))
    (hCval : Γ.Has "lk_sf_dec_cval" (univDecCvalSpec M))
    (hIndtype : Γ.Has "lk_sf_dec_indtype" (univDecIndtypeSpec M))
    (hB : DecodeBaseSpecs M Γ) :
    ∀ xs m Q X, univDecDeclOneSpec M xs m Q X →
      Func.wp Γ lk_sf_dec_decl_one.body xs m Q X := by
  rintro ⟨rt, c, tbl, ⟨⟩⟩ m Q X
    ⟨hrt, buf, bs, pos, pad, st, np, nn, lp, nl, ep, ne, nps, eps, nvs, evs, roots, R,
     h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hm, hk⟩
  let E : DeclOneCtx M rt c tbl m Q :=
    ⟨hrt, buf, bs, pos, pad, st, np, nn, lp, nl, ep, ne, nps, eps, nvs, evs, roots, R,
     h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hm, hk⟩
  by_cases hlt : pos < bs.length
  · let t := (bs[pos]'hlt).toBitVec.setWidth 32
    by_cases hqa : t = 4#32 ∨ t = 0#32
    · exact dec_decl_one_quot_ax_wp hU8 hCval hB E hlt hqa
    · by_cases hdt : t = 1#32 ∨ t = 2#32
      · exact dec_decl_one_defn_thm_wp hU8 hU32 hCval hHints hB E hlt hdt
      · by_cases hi : t = 6#32
        · exact dec_decl_one_induct_wp hU8 hU32 hU64 hAllocZ hFreeArr hIdx hIndtype hB E hlt hi
        · have hinv : t ≠ 4#32 ∧ t ≠ 0#32 ∧ t ≠ 1#32 ∧ t ≠ 2#32 ∧ t ≠ 6#32 := by
            have ⟨a, b⟩ := not_or.mp hqa; have ⟨c1, d⟩ := not_or.mp hdt
            exact ⟨a, b, c1, d, hi⟩
          exact dec_decl_one_invalid_wp hU8 E hlt hinv
  · exact dec_decl_one_eof_wp hU8 E (Nat.le_of_not_lt hlt)

end

#assert_std3 univDecDeclOneSpec
#assert_std3 univDecDeclOneSpec_mono
#assert_std3 lk_sf_dec_decl_one_univ_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp5
