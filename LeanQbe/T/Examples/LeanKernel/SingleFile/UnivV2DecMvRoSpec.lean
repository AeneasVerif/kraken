/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp8
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DecMvRoGlue
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DecMvRoBlob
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
# RO-Guarded `lk_sf_dec_mode_v_spec` WP on `lkDecodeModelRo` (`SingleFile/UnivV2DecMvRoSpec`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, ZERO new `structure`/`inductive`/`class`/
`abbrev .*Hyp`) RO-disjoint lift of `UnivDecodeHelpersWp8.lk_sf_dec_mode_v_spec_univ_wp`
propagating `drNotInRo roMem` into `lk_sf_cur_u32`, `lk_sf_opt_table_get`, and `lk_sf_dec_pin_one`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DecMvRoSpec

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.SingleFile.Decode
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDecode
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp3
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp4
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp5
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp6
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp7
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp8
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DecMvRoGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DecMvRoBlob
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2DecMvRoSpec leaked arch imports: {arch.toList}"

public section

/-- RO-guarded `lk_sf_opt_table_get` spec requiring `drNotInRo` on table and `err_out`. -/
@[expose] def drSpecOptGetSpec (roMem : Mem 64) : Spec [i64, i64, i32, i64] [i64] :=
  fun (tbl, len, idx, errOut, ()) m Q X =>
    drNotInRo roMem tbl (len.toNat * 8) ∧ drNotInRo roMem errOut 4 ∧
    univOptTableGetSpec (lkDecodeModelRo roMem) (tbl, len, idx, errOut, ()) m Q X

/-- RO-guarded `lk_sf_dec_pin_one` spec requiring `drNotInRo` on cursor and output pin slot. -/
@[expose] def drSpecPinOneSpec (roMem : Mem 64) : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, c, tbl, out, ()) m Q X =>
    drNotInRo roMem c 32 ∧ drNotInRo roMem out 32 ∧
    univDecPinOneSpec (lkDecodeModelRo roMem) (rt, c, tbl, out, ()) m Q X

end

private theorem drBlobCurU32Spec_mono (roMem : Mem 64) : SfSpecMono (drBlobCurU32Spec roMem) :=
  fun _ _ _ _ _ _ ⟨h1, h2⟩ imp => ⟨h1, univCurU32Spec_mono _ _ _ _ _ _ h2 imp⟩

private theorem drSpecOptGetSpec_mono (roMem : Mem 64) : SfSpecMono (drSpecOptGetSpec roMem) :=
  fun _ _ _ _ _ _ ⟨h1, h2, h3⟩ imp =>
    ⟨h1, h2, univOptTableGetSpec_mono (lkDecodeModelRo roMem) _ _ _ _ _ _ h3 imp⟩

private theorem drSpecPinOneSpec_mono (roMem : Mem 64) : SfSpecMono (drSpecPinOneSpec roMem) :=
  fun _ _ _ _ _ _ ⟨h1, h2, h3⟩ imp =>
    ⟨h1, h2, univDecPinOneSpec_mono (lkDecodeModelRo roMem) _ _ _ _ _ _ h3 imp⟩

private abbrev dmRo (roMem : Mem 64) : DecodeModel := lkDecodeModelRo roMem

private theorem addBag_eq_bagOfOpt {res : BitVec 64} {ab : Bag}
    (h : if res = 0#64 then ab = bagEmpty else ab = bagSingle res) : ab = bagOfOpt res := by
  by_cases h0 : res = 0#64
  · rw [ite_eq_left h0] at h; rw [h, h0, bagOfOpt_zero]
  · rw [ite_eq_right h0] at h; rw [h, bagOfOpt_ne_zero h0]

private theorem mv_zero_pins_inv_done {n : Nat} {pes : List PinEntryTuple}
    (hlen : pes.length = n)
    (hz : ∀ j (hj : j < pes.length), j < n → pes[j]'hj = (0#64, 0#64, 0#32, 0#32, 0#64)) :
    pes = List.replicate n (0#64, 0#64, 0#32, 0#32, 0#64) := by
  apply List.ext_getElem (by rw [hlen, List.length_replicate])
  intro j h1 h2; rw [List.getElem_replicate]; exact hz j h1 (by omega)

private def mvZeroPinsLoopInv (praw numPins : BitVec 64) (F : Mem 64 → Prop) :
    BitVec 64 → Mem 64 → Prop := fun z ml =>
  ∃ pes : List PinEntryTuple,
    pes.length = numPins.toNat ∧ z.toNat ≤ numPins.toNat ∧
    (∀ j (hj : j < pes.length), j < z.toNat → pes[j]'hj = (0#64, 0#64, 0#32, 0#32, 0#64)) ∧
    (univPinArrayMem praw pes ⋆ F) ml

private def mvDecPinsLoopInv (M : DecodeModel) (rt c tbl mv buf : BitVec 64)
    (bs : List UInt8) (pos6 : Nat) (pad mvPad : BitVec 32)
    (np nn lp nl ep ne : BitVec 64) (nps eps : List (BitVec 64))
    (nvs : Array LkName) (evs : Array LkExpr)
    (rsl ev ro pm cw cs praw numPins : BitVec 64) (tokP : M.RawTok)
    (stMal : M.St) (b6 roots : Bag) (R : Mem 64 → Prop) : BitVec 64 → Mem 64 → Prop :=
  fun i ml =>
    ∃ (posI : Nat) (stI : M.St) (pes : List PinEntryTuple) (specs : List UnivPinSpec),
      i.toNat ≤ numPins.toNat ∧ posI ≤ bs.length ∧
      pes.length = numPins.toNat ∧ specs.length = i.toNat ∧
      M.PreservesRoots stMal stI (bagAdd b6 roots) ∧
      (∀ j (hj : j < pes.length), i.toNat ≤ j → pes[j]'hj = (0#64, 0#64, 0#32, 0#32, 0#64)) ∧
      PinsDen M stI (pes.take i.toNat) specs ∧
      univDecPinsAux nvs evs i.toNat (bs.drop pos6) = some (specs, bs.drop posI) ∧
      (M.inv rt stI (bagAdd (bagOfPins (pes.map fun e => (e.1, e.2.1))) (bagAdd b6 roots)) ⋆
        sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 posI) 0#32 pad ⋆
        bytes buf bs ⋆ lkSfDecTablesMem tbl np nn lp nl ep ne ⋆
        array64 np nps ⋆ array64 ep eps ⋆
        sfModeVSpecMem mv rsl ev ro pm cw cs praw numPins 0#32 mvPad ⋆
        univPinArrayMem praw pes ⋆ M.rawSlack praw (numPins.toNat * 32) tokP ⋆ R) ml

private theorem dec_mv_opt_get_step {roMem : Mem 64} {Γ : Env} {α : Type}
    (hOpt : Γ.Has "lk_sf_opt_table_get" (drSpecOptGetSpec roMem))
    {rt table len : BitVec 64} {idx err : BitVec 32} {errOut : BitVec 64}
    {st : (lkDecodeModelRo roMem).St} {ptrs : List (BitVec 64)} {valsA : Array α}
    {toVal : α → LkDecVal} {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost} {k : (BitVec 64 × PUnit) → Expr Val Cont [i32]}
    (htRo : drNotInRo roMem table (len.toNat * 8)) (heRo : drNotInRo roMem errOut 4)
    (hlen : ptrs.length = len.toNat) (hsz : valsA.size = ptrs.length)
    (hfit : len.toNat * 8 < 2 ^ 64) (htd : TableDen (lkDecodeModelRo roMem) st ptrs valsA toVal)
    (hsub : ∀ q, 0 < bagOfNzList ptrs q → 0 < roots q)
    (hm : ((lkDecodeModelRo roMem).inv rt st roots ⋆ array64 table ptrs ⋆
      cell (t := i32) errOut err ⋆ F) m)
    (hk : ∀ (res : BitVec 64) (st' : (lkDecodeModelRo roMem).St) (err' : BitVec 32) (m' : Mem 64),
      (lkDecodeModelRo roMem).PreservesRoots st st' roots →
      ((lkDecodeModelRo roMem).inv rt st' (bagAdd (bagOfOpt res) roots) ⋆ array64 table ptrs ⋆
        cell (t := i32) errOut err' ⋆ F) m' →
      (err' = 0#32 → err = 0#32 ∧ ∃ optV, univOptTableGet valsA idx.toNat = some optV ∧
        OptDen (lkDecodeModelRo roMem) st' res optV toVal) →
      wp Γ Q X (k (res, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i32, i64]) (bs := [i64]) "lk_sf_opt_table_get"
      (Arg.var table, Arg.var len, Arg.var idx, Arg.var errOut, ()) k) m := by
  refine sf_wp_call_m hOpt (drSpecOptGetSpec_mono roMem) ?_ (fun _ _ h => h)
  refine ⟨htRo, heRo, α, toVal, rt, st, ptrs, valsA, roots, err, F, hlen, hsz, hfit, htd, hsub, hm,
    fun res st' err' ab m' hp hm' hab hok => ?_⟩
  rw [addBag_eq_bagOfOpt hab] at hm'
  exact hk res st' err' m' hp hm' fun he0 => by
    obtain ⟨he, optV, hg, hmV⟩ := hok he0
    refine ⟨he, optV, hg, ?_⟩
    cases optV <;> exact hmV

private theorem dec_mv_preserves_after_free {M : DecodeModel}
    {st0 st1 st2 stI stF : M.St} {roots : Bag} {praw : BitVec 64}
    (hp01 : M.PreservesRoots st0 st1 roots) (hp12 : M.PreservesRoots st1 st2 roots)
    (hp2I : M.PreservesRoots st2 stI roots) (hpIF : M.PreservesRootsExcept stI stF roots praw)
    (hfresh : ∀ q szq tokq, M.rawLive st1 q szq tokq → q ≠ praw) :
    M.PreservesRoots st0 stF roots :=
  ⟨fun q v hq hd => hpIF.1 q v hq (hp2I.1 q v hq (hp12.1 q v hq (hp01.1 q v hq hd))),
   fun q szq tokq hl =>
     let hl1 := hp01.2 q szq tokq hl
     hpIF.2 q szq tokq (hfresh q szq tokq hl1) (hp2I.2 q szq tokq (hp12.2 q szq tokq hl1))⟩

private theorem pinsDen_step_append {M : DecodeModel} {stI stP : M.St}
    {pesI : List PinEntryTuple} {spI : List UnivPinSpec} {k : Nat}
    {nmP ciP : BitVec 64} {pkP : BitVec 32} {pM : UnivPinSpec} {rest : Bag}
    (hkLt : k < pesI.length) (hspLen : spI.length = k)
    (hdenI : PinsDen M stI (pesI.take k) spI)
    (hpP : M.PreservesRoots stI stP (bagAdd (bagOfPins (pesI.map fun e => (e.1, e.2.1))) rest))
    (hnmNe : nmP ≠ 0#64) (hciNe : ciP ≠ 0#64)
    (hdenNm : M.denName stP nmP pM.name) (hdenCi : M.denCinfo stP ciP pM.expected)
    (hpkP : pkP.toNat = pM.pinKind) :
    PinsDen M stP ((pesI.set k (nmP, ciP, pkP, 0#32, 0#64)).take (k + 1)) (spI ++ [pM]) := by
  have htake : (pesI.set k (nmP, ciP, pkP, 0#32, 0#64)).take (k + 1) =
      pesI.take k ++ [(nmP, ciP, pkP, 0#32, 0#64)] := by
    apply List.ext_getElem (by simp; omega)
    intro j hj1 hj2
    rw [List.getElem_take]
    by_cases hje : j = k
    · subst j
      rw [List.getElem_set_self, List.getElem_append_right (by simp; omega)]
      simp
    · have hjlt : j < k := by simp at hj1; omega
      rw [List.getElem_set_ne (Ne.symm hje),
        List.getElem_append_left (by simp; omega), List.getElem_take]
  rw [htake]
  have hlenT : (pesI.take k).length = spI.length := hdenI.1
  refine ⟨by simp [hlenT], fun j hj1 hj2 => ?_⟩
  by_cases hjl : j < (pesI.take k).length
  · have hjl' : j < spI.length := by omega
    rw [List.getElem_append_left hjl, List.getElem_append_left hjl']
    have ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hdenI.2 j hjl hjl'
    have hjTake : (pesI.take k)[j]'hjl = pesI[j]'(by simp at hjl; omega) := List.getElem_take
    have ⟨hp1, hp2⟩ := bagOfPins_pos_of_getElem (xs := pesI) (i := j) (by simp at hjl; omega)
    rw [← hjTake] at hp1 hp2
    exact ⟨a1, a2, a3, a4,
      hpP.1 _ _ (bagAdd_pos_left (hp1 a1)) a5, hpP.1 _ _ (bagAdd_pos_left (hp2 a2)) a6, a7⟩
  · have hjeq : j = spI.length := by simp at hj2; omega
    rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
    simp only [show j - (pesI.take k).length = 0 by omega,
      show j - spI.length = 0 by omega, List.getElem_cons_zero]
    exact ⟨hnmNe, hciNe, trivial, trivial, hdenNm, hdenCi, hpkP⟩

private theorem optDen6_preserve {M : DecodeModel} {st st' : M.St}
    {rsl ev ro pm cw cs : BitVec 64} {rslM evM : Option LkName}
    {roM pmM cwM csM : Option LkExpr} {roots : Bag}
    (h : OptDen M st rsl rslM LkDecVal.name ∧ OptDen M st ev evM LkDecVal.name ∧
      OptDen M st ro roM LkDecVal.expr ∧ OptDen M st pm pmM LkDecVal.expr ∧
      OptDen M st cw cwM LkDecVal.expr ∧ OptDen M st cs csM LkDecVal.expr)
    (hp : M.PreservesRoots st st' (bagAdd (bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev)
      (bagAdd (bagOfOpt ro) (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw) (bagOfOpt cs)))))) roots)) :
    OptDen M st' rsl rslM LkDecVal.name ∧ OptDen M st' ev evM LkDecVal.name ∧
    OptDen M st' ro roM LkDecVal.expr ∧ OptDen M st' pm pmM LkDecVal.expr ∧
    OptDen M st' cw cwM LkDecVal.expr ∧ OptDen M st' cs csM LkDecVal.expr :=
  ⟨h.1.preserve hp fun hne => by
      rw [bagOfOpt_ne_zero hne]; exact bagAdd_pos_left (bagAdd_pos_left (bagSingle_pos _)),
   h.2.1.preserve hp fun hne => by
      rw [bagOfOpt_ne_zero hne]
      exact bagAdd_pos_left (bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _))),
   h.2.2.1.preserve hp fun hne => by
      rw [bagOfOpt_ne_zero hne]
      exact bagAdd_pos_left (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left
        (bagSingle_pos _)))),
   h.2.2.2.1.preserve hp fun hne => by
      rw [bagOfOpt_ne_zero hne]
      exact bagAdd_pos_left (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
        (bagAdd_pos_left (bagSingle_pos _))))),
   h.2.2.2.2.1.preserve hp fun hne => by
      rw [bagOfOpt_ne_zero hne]
      exact bagAdd_pos_left (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
        (bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _)))))),
   h.2.2.2.2.2.preserve hp fun hne => by
      rw [bagOfOpt_ne_zero hne]
      exact bagAdd_pos_left (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
        (bagAdd_pos_right (bagAdd_pos_right (bagSingle_pos _))))))⟩

private abbrev decMvPinLoopExpr (rt c tbl mv praw numPins : BitVec 64) : Expr Val Cont [i32] :=
  Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun p47 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool (by decide),
        args := (Arg.var p47.fst, Arg.var numPins, ()) } fun p48 =>
      Expr.jnz (Arg.var p48.fst)
        (Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64,
            args := (Arg.var p47.fst, Arg.imm (t := i64) 32, ()) } fun p49 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var praw, Arg.var p49.fst, ()) } fun p50 =>
            Expr.call (as := [i64, i64, i64, i64]) (bs := [i32]) "lk_sf_dec_pin_one"
              (Arg.var rt, Arg.var c, Arg.var tbl, Arg.var p50.fst, ()) fun p51 =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                  args := (Arg.var p51.fst, Arg.imm (t := i32) 0, ()) } fun p52 =>
                Expr.jnz (Arg.var p52.fst)
                  (Expr.call (as := [i64, i64]) (bs := []) "lk_sf_free_mode_v_spec"
                    (Arg.var rt, Arg.var mv, ()) fun _ => Expr.ret (Arg.imm (t := i32) 0, ()))
                  (Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var p47.fst, Arg.imm (t := i64) 1, ()) } fun p =>
                    Expr.jump Js.fst (Arg.var p.fst, ())))
        (Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var mv, Arg.imm (t := i64) 64, ()) } fun p =>
          Expr.store (t := i32) (Arg.imm 1) (Arg.var p.fst)
            (Expr.ret (Arg.imm (t := i32) 1, ())))) Blocks.nil)
    (fun Js => Expr.jump Js.fst (Arg.imm (t := i64) 0, ()))

private theorem dec_mv_spec_pin_loop_wp {roMem : Mem 64} {Γ : Env}
    (hFreeMv : Γ.Has "lk_sf_free_mode_v_spec" (univFreeModeVSpecSpec (dmRo roMem)))
    (hPin : Γ.Has "lk_sf_dec_pin_one" (drSpecPinOneSpec roMem))
    {rt c tbl mv buf np nn lp nl ep ne rsl ev ro pm cw cs praw numPins : BitVec 64}
    {pad mvPad : BitVec 32} {bs : List UInt8} {pos pos1 pos2 pos3 pos4 pos5 pos6 : Nat}
    {rslI evI roI pmI cwI csI : BitVec 32}
    {nps eps : List (BitVec 64)} {nvs : Array LkName} {evs : Array LkExpr}
    {rslM evM : Option LkName} {roM pmM cwM csM : Option LkExpr}
    {tokP : (dmRo roMem).RawTok} {st st6 stM : (dmRo roMem).St}
    {roots : Bag} {R : Mem 64 → Prop}
    {m0 : Mem 64} {Q : Post [i32]} {X : XPost}
    (hcRo : drNotInRo roMem c 32) (hrt : rt ≠ 0#64) (hmv : mv ≠ 0#64) (hprawNe : praw ≠ 0#64)
    (hnpGe1 : 1 ≤ numPins.toNat) (hnpLe256 : numPins.toNat ≤ 256)
    (hpos6 : pos6 ≤ bs.length) (hfit : bs.length < 2 ^ 64)
    (hfitN : nn.toNat * 8 < 2 ^ 64) (hfitE : ne.toNat * 8 < 2 ^ 64)
    (hlenN : nps.length = nn.toNat) (hszN : nvs.size = nn.toNat)
    (hlenE : eps.length = ne.toNat) (hszE : evs.size = ne.toNat)
    (htdN : TableDen (dmRo roMem) st nps nvs LkDecVal.name)
    (htdE : TableDen (dmRo roMem) st eps evs LkDecVal.expr)
    (hsubN : ∀ q, 0 < bagOfNzList nps q → 0 < roots q)
    (hsubE : ∀ q, 0 < bagOfNzList eps q → 0 < roots q)
    (hp06 : (dmRo roMem).PreservesRoots st st6 roots)
    (hpM : (dmRo roMem).PreservesRoots st6 stM
      (bagAdd (bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev)
      (bagAdd (bagOfOpt ro) (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw) (bagOfOpt cs)))))) roots))
    (hliveP : (dmRo roMem).rawLive stM praw (numPins.toNat * 32) tokP)
    (hfresh : ∀ q szq tokq, (dmRo roMem).rawLive st6 q szq tokq → q ≠ praw)
    (hden6 : OptDen (dmRo roMem) st6 rsl rslM LkDecVal.name ∧
      OptDen (dmRo roMem) st6 ev evM LkDecVal.name ∧
      OptDen (dmRo roMem) st6 ro roM LkDecVal.expr ∧
      OptDen (dmRo roMem) st6 pm pmM LkDecVal.expr ∧
      OptDen (dmRo roMem) st6 cw cwM LkDecVal.expr ∧
      OptDen (dmRo roMem) st6 cs csM LkDecVal.expr)
    (hu1Eq : univDecU32 (bs.drop pos) = some (rslI.toNat, bs.drop pos1))
    (hu2Eq : univDecU32 (bs.drop pos1) = some (evI.toNat, bs.drop pos2))
    (hu3Eq : univDecU32 (bs.drop pos2) = some (roI.toNat, bs.drop pos3))
    (hu4Eq : univDecU32 (bs.drop pos3) = some (pmI.toNat, bs.drop pos4))
    (hu5Eq : univDecU32 (bs.drop pos4) = some (cwI.toNat, bs.drop pos5))
    (hu6Eq : univDecU32 (bs.drop pos5) = some (csI.toNat, bs.drop pos6))
    (hrslG : univOptTableGet nvs rslI.toNat = some rslM)
    (hevG : univOptTableGet nvs evI.toNat = some evM)
    (hroG : univOptTableGet evs roI.toNat = some roM)
    (hpmG : univOptTableGet evs pmI.toNat = some pmM)
    (hcwG : univOptTableGet evs cwI.toNat = some cwM)
    (hcsG : univOptTableGet evs csI.toNat = some csM)
    (hm0 : ((dmRo roMem).inv rt stM (bagAdd (bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev)
        (bagAdd (bagOfOpt ro) (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw) (bagOfOpt cs))))))
        roots) ⋆
      sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos6) 0#32 pad ⋆
      bytes buf bs ⋆ lkSfDecTablesMem tbl np nn lp nl ep ne ⋆
      array64 np nps ⋆ array64 ep eps ⋆
      sfModeVSpecMem mv rsl ev ro pm cw cs praw numPins 0#32 mvPad ⋆
      univPinArrayMem praw (List.replicate numPins.toNat (0#64, 0#64, 0#32, 0#32, 0#64)) ⋆
      (dmRo roMem).rawSlack praw (numPins.toNat * 32) tokP ⋆ R) m0)
    (hk : ∀ (ok : BitVec 32) (pos' : Nat) (err' : BitVec 32) (st' : (dmRo roMem).St)
      (rsl' ev' ro' pm' cw' cs' pins' npOut : BitVec 64) (en : BitVec 32)
      (pinEntries : List PinEntryTuple) (tokP' : Option (dmRo roMem).RawTok)
      (extra : Bag) (m' : Mem 64),
      pos' ≤ bs.length → (dmRo roMem).PreservesRoots st st' roots →
      (if ok = 0#32 then
        rsl' = 0#64 ∧ ev' = 0#64 ∧ ro' = 0#64 ∧ pm' = 0#64 ∧ cw' = 0#64 ∧ cs' = 0#64 ∧
        pins' = 0#64 ∧ npOut = 0#64 ∧ en = 0#32 ∧ pinEntries = [] ∧ tokP' = none
       else
        err' = 0#32 ∧ 1 ≤ numPins.toNat ∧ numPins.toNat ≤ 256 ∧
        pins' ≠ 0#64 ∧ npOut = numPins ∧ en = 1#32 ∧ pinEntries.length = numPins.toNat ∧
        (∃ t, tokP' = some t ∧ (dmRo roMem).rawLive st' pins' (numPins.toNat * 32) t ∧
          (∀ q szq tokq, (dmRo roMem).rawLive st q szq tokq → q ≠ pins')) ∧
        extra = bagAdd (bagOfOpt rsl') (bagAdd (bagOfOpt ev') (bagAdd (bagOfOpt ro')
          (bagAdd (bagOfOpt pm') (bagAdd (bagOfOpt cw') (bagAdd (bagOfOpt cs')
            (bagOfPins (pinEntries.map fun e => (e.1, e.2.1)))))))) ∧
        ∃ mvM : UnivModeVBlob,
          univDecModeVSpec nvs evs numPins.toNat (bs.drop pos) = some (mvM, bs.drop pos') ∧
          ModeVBlobDen (dmRo roMem) st' rsl' ev' ro' pm' cw' cs' pinEntries mvM) →
      ((dmRo roMem).inv rt st' (bagAdd extra roots) ⋆
        sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos') err' pad ⋆
        bytes buf bs ⋆ lkSfDecTablesMem tbl np nn lp nl ep ne ⋆
        array64 np nps ⋆ array64 ep eps ⋆
        sfModeVSpecMem mv rsl' ev' ro' pm' cw' cs' pins' npOut en mvPad ⋆
        univPinArrayMem pins' pinEntries ⋆
        tokP'.elim emp (fun t => (dmRo roMem).rawSlack pins' (numPins.toNat * 32) t) ⋆
        R) m' →
      Q (ok, ()) m') :
    wp Γ Q X (decMvPinLoopExpr rt c tbl mv praw numPins) m0 := by
  let M := lkDecodeModelRo roMem
  let b6 := bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev) (bagAdd (bagOfOpt ro)
    (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw) (bagOfOpt cs)))))
  have hhpM0 : M.PreservesRoots st stM roots :=
    hp06.trans (DecodeModel.PreservesRoots.of_add_right hpM)
  refine wp_while_record_mem (ts := [i64]) (α := BitVec 64)
    (fun i => (i, ())) (fun i => numPins.toNat - i.toNat)
    (mvDecPinsLoopInv M rt c tbl mv buf bs pos6 pad mvPad np nn lp
      nl ep ne nps eps nvs evs rsl ev ro pm cw cs praw numPins tokP stM b6 roots R)
    (fun _L2 hL2 => by
      dsimp only [wp, vals, Arg.val]
      refine hL2 0#64 m0 ⟨pos6, stM,
        List.replicate numPins.toNat (0#64, 0#64, 0#32, 0#32, 0#64),
        [], Nat.zero_le _, hpos6, List.length_replicate, rfl,
        DecodeModel.PreservesRoots.refl _ _, fun j hj _ => by simp,
        ⟨by simp, fun i hi1 _ => by simp at hi1⟩, rfl, ?_⟩
      rw [List.map_replicate, bagOfPins_replicate_zero, bagAdd_empty_left]
      dsimp only [b6]; framecalc using hm0)
    fun _L2 i mi ⟨posI, stI, pesI, spI, hile, hposI, hlenI, hspLen, hpMI, htailZ,
      hdenI, hdecI, hmi⟩ ih2 => ?_
  dsimp only [Blocks.get] at hmi ⊢
  by_cases hilt : i.toNat < numPins.toNat
  · have hult2 : i.ult numPins = true := by simp [BitVec.ult, hilt]
    have hiLtP : i.toNat < pesI.length := by omega
    have hm32 : i * (32 : BitVec 64) = BitVec.ofNat 64 (i.toNat * 32) :=
      sfBv64MulEq i 32 (by decide) (by omega)
    have hi1 : (i + (1 : BitVec 64)).toNat = i.toNat + 1 := by
      rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hp0I : M.PreservesRoots st stI roots :=
      hhpM0.trans (DecodeModel.PreservesRoots.of_add_right hpMI)
    have heZero := htailZ i.toNat hiLtP (Nat.le_refl _)
    have hmie := univPinArrayMem_entry_at hiLtP (by omega) (m := mi) (by framecalc using hmi)
    have hprawRo : drNotInRo roMem praw (numPins.toNat * 32) :=
      dr_rawSlack_notInRo (tok := tokP) (m := mi) (by framecalc using hmie)
    sym => fsteps; ftactic =>
      refine sf_wp_call_m hPin (drSpecPinOneSpec_mono roMem) ?_ (fun _ _ h => h)
      refine ⟨hcRo,
        by dsimp only [Arg.val]; rw [hm32]; exact dr_notInRo_shift hprawRo (by omega),
        buf, bs, posI, pad, stI, np, nn, lp, nl, ep, ne, nps, eps, nvs, evs,
        0#64, 0#64, 0#64, 0#32, 0#32,
        bagAdd (bagOfPins (pesI.map fun e => (e.1, e.2.1))) (bagAdd b6 roots),
        sfModeVSpecMem mv rsl ev ro pm cw cs praw numPins 0#32 mvPad ⋆
          univPinArrayMem praw (pesI.take i.toNat) ⋆
          univPinArrayMem (praw + BitVec.ofNat 64 ((i.toNat + 1) * 32))
            (pesI.drop (i.toNat + 1)) ⋆ M.rawSlack praw (numPins.toNat * 32) tokP ⋆ R,
        hposI, hfit, hfitN, hfitE, hlenN, hszN, hlenE, hszE,
        htdN.preserve hsubN hp0I.1, htdE.preserve hsubE hp0I.1,
        fun _ h => bagAdd_pos_right (bagAdd_pos_right (hsubN _ h)),
        fun _ h => bagAdd_pos_right (bagAdd_pos_right (hsubE _ h)),
        by dsimp only [Arg.val]; rw [hm32]; rw [heZero] at hmie; framecalc using hmie,
        fun okP posP errP stP nmP ciP rvP pkP pdP exP mP hposP hpP hmP hfailP hokP => ?_⟩
      clear hmi hmie
      by_cases hok0 : okP = 0#32
      · subst hok0
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hfailP rfl
        have hmP' := univPinArrayMem_set_at (base := praw) (xs := pesI) (i := i.toNat)
          (v := pesI[i.toNat]'hiLtP)
          (R := M.inv rt stP (bagAdd exP (bagAdd (bagOfPins (pesI.map fun e => (e.1, e.2.1)))
            (bagAdd b6 roots))) ⋆
            sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 posP) errP pad ⋆
            bytes buf bs ⋆ lkSfDecTablesMem tbl np nn lp nl ep ne ⋆ array64 np nps ⋆
            array64 ep eps ⋆ sfModeVSpecMem mv rsl ev ro pm cw cs praw numPins 0#32 mvPad ⋆
            M.rawSlack praw (numPins.toNat * 32) tokP ⋆ R)
          hiLtP (by omega) (m := mP)
          (by dsimp only [Arg.val] at hmP; rw [hm32] at hmP; rw [heZero]; framecalc using hmP)
        rw [List.set_getElem_self] at hmP'
        have hbagFail : bagAdd exP (bagAdd (bagOfPins (pesI.map fun e => (e.1, e.2.1)))
            (bagAdd b6 roots)) = bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev) (bagAdd (bagOfOpt ro)
            (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw) (bagAdd (bagOfOpt cs)
              (bagAdd (bagOfPins (pesI.map fun e => (e.1, e.2.1))) (bagAdd exP roots))))))) := by
          funext q; dsimp only [b6, bagAdd]; omega
        sym => fsteps; ftactic =>
          refine sf_wp_call_m hFreeMv (univFreeModeVSpecSpec_mono M) ?_ (fun _ _ h => h)
          dsimp only [sfCps, univFreeModeVSpecSpec, vals, Arg.val]
          rw [ite_eq_right (not_or.mpr ⟨hrt, hmv⟩)]
          refine ⟨stP, rsl, ev, ro, pm, cw, cs, praw, numPins, 0#32, mvPad, pesI, some tokP,
            bagAdd exP roots,
            sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 posP) errP pad ⋆
              bytes buf bs ⋆ lkSfDecTablesMem tbl np nn lp nl ep ne ⋆ array64 np nps ⋆
              array64 ep eps ⋆ R,
            by rw [ite_eq_right hprawNe]
               exact ⟨hlenI, by omega, tokP, rfl, hpP.2 _ _ _ (hpMI.2 _ _ _ hliveP)⟩,
            by rw [← hbagFail]; simp only [Option.elim]; framecalc using hmP',
            fun stF exF mF hpF hmF => ?_⟩
          rw [ite_eq_right hprawNe] at hpF
          have hpIF : M.PreservesRootsExcept stP stF roots praw :=
            ⟨fun q v hq hd => hpF.1 q v (bagAdd_pos_right hq) hd, hpF.2⟩
          sym => fsteps; ftactic =>
            rw [← bagAdd_assoc] at hmF
            exact hk 0#32 posP errP stF 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 [] none
              (bagAdd exF exP) mF hposP
              (dec_mv_preserves_after_free hp06 (DecodeModel.PreservesRoots.of_add_right hpM)
                ((DecodeModel.PreservesRoots.of_add_right hpMI).trans
                  (DecodeModel.PreservesRoots.of_add_right
                    (DecodeModel.PreservesRoots.of_add_right hpP))) hpIF hfresh)
              (by rw [ite_eq_left rfl]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                rfl⟩)
              (by simp only [univPinArrayMem, Option.elim]; framecalc using hmF)
      · obtain ⟨rfl, rfl, hnmNe, hciNe, rfl, rfl, pM, hdecP, hdenNm, hdenCi, hpkP⟩ := hokP hok0
        let pesI' := pesI.set i.toNat (nmP, ciP, pkP, 0#32, 0#64)
        have hmP' := univPinArrayMem_set_at (base := praw) (xs := pesI) (i := i.toNat)
          (v := (nmP, ciP, pkP, 0#32, 0#64))
          (R := M.inv rt stP (bagAdd (bagAdd (bagSingle nmP) (bagSingle ciP))
            (bagAdd (bagOfPins (pesI.map fun e => (e.1, e.2.1))) (bagAdd b6 roots))) ⋆
            sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 posP) 0#32 pad ⋆
            bytes buf bs ⋆ lkSfDecTablesMem tbl np nn lp nl ep ne ⋆ array64 np nps ⋆
            array64 ep eps ⋆ sfModeVSpecMem mv rsl ev ro pm cw cs praw numPins 0#32 mvPad ⋆
            M.rawSlack praw (numPins.toNat * 32) tokP ⋆ R)
          hiLtP (by omega) (m := mP)
          (by dsimp only [Arg.val] at hmP; rw [hm32] at hmP; framecalc using hmP)
        have hbagSet : bagAdd (bagAdd (bagSingle nmP) (bagSingle ciP))
            (bagAdd (bagOfPins (pesI.map fun e => (e.1, e.2.1))) (bagAdd b6 roots)) =
            bagAdd (bagOfPins (pesI'.map fun e => (e.1, e.2.1))) (bagAdd b6 roots) := by
          have h1 := bagOfPins_set_zero (xs := pesI) (v := (nmP, ciP, pkP, 0#32, 0#64)) hiLtP
            (by rw [heZero]) (by rw [heZero])
          dsimp only [pesI']; rw [h1, bagOfOpt_ne_zero hnmNe, bagOfOpt_ne_zero hciNe]
          simp only [bagAdd_assoc]
        have hnext := ih2 (i + (1 : BitVec 64)) mP (by rw [hi1]; omega)
          ⟨posP, stP, pesI', spI ++ [pM], by rw [hi1]; omega, hposP,
            by simp [pesI', hlenI], by simp [hspLen]; omega,
            hpMI.trans (DecodeModel.PreservesRoots.of_add_right hpP),
            fun j hj hge => by
              rw [List.getElem_set_ne (by omega)]
              exact htailZ j (by simp [pesI'] at hj; exact hj) (by omega),
            by rw [hi1]; exact pinsDen_step_append hiLtP hspLen hdenI hpP hnmNe hciNe
                 hdenNm hdenCi hpkP,
            by rw [hi1]; exact univDecPinsAux_append hdecI hdecP,
            by rw [← hbagSet]; framecalc using hmP'⟩
        clear ih2; sym => fsteps
  · have hult2 : i.ult numPins = false := by simp [BitVec.ult, hilt]
    have hieq : i.toNat = numPins.toNat := by omega
    rw [hieq] at hdenI hdecI
    rw [List.take_of_length_le (by omega)] at hdenI
    unfold sfModeVSpecMem at hmi; sym => fsteps; ftactic =>
      have hpM6 : M.PreservesRoots st6 stI (bagAdd b6 roots) := hpM.trans hpMI
      have hden6I := optDen6_preserve hden6 hpM6
      let exF := bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev) (bagAdd (bagOfOpt ro)
        (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw) (bagAdd (bagOfOpt cs)
          (bagOfPins (pesI.map fun e => (e.1, e.2.1))))))))
      have hbagF : bagAdd (bagOfPins (pesI.map fun e => (e.1, e.2.1))) (bagAdd b6 roots) =
          bagAdd exF roots := by funext q; dsimp only [exF, b6, bagAdd]; omega
      refine hk 1#32 posI 0#32 stI rsl ev ro pm cw cs praw numPins 1#32 pesI (some tokP) exF _
        hposI (hp06.trans (DecodeModel.PreservesRoots.of_add_right hpM6)) ?_
        (by rw [← hbagF]; simp only [Option.elim]; unfold sfModeVSpecMem; framecalc)
      rw [ite_eq_right (by decide)]
      refine ⟨rfl, hnpGe1, hnpLe256, hprawNe, rfl, rfl, hlenI,
        ⟨tokP, rfl, hpMI.2 _ _ _ hliveP,
          fun q szq tokq hl => hfresh q szq tokq (hp06.2 _ _ _ hl)⟩,
        rfl, ⟨rslM, evM, roM, pmM, cwM, csM, spI⟩, ?_,
        ⟨hden6I.1, hden6I.2.1, hden6I.2.2.1, hden6I.2.2.2.1,
         hden6I.2.2.2.2.1, hden6I.2.2.2.2.2, hdenI⟩⟩
      unfold univDecModeVSpec
      have hcond : (numPins.toNat == 0 || numPins.toNat > 256) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
      rw [ite_eq_right (by rw [hcond]; decide)]
      dsimp only [bind, Option.bind]
      rw [hu1Eq]; dsimp only; rw [hu2Eq]; dsimp only; rw [hu3Eq]; dsimp only
      rw [hu4Eq]; dsimp only; rw [hu5Eq]; dsimp only; rw [hu6Eq]; dsimp only
      rw [hrslG]; dsimp only; rw [hevG]; dsimp only; rw [hroG]; dsimp only
      rw [hpmG]; dsimp only; rw [hcwG]; dsimp only; rw [hcsG]; dsimp only
      rw [hdecI]

private abbrev decMvZeroAndPinsExpr (rt c tbl mv praw numPins : BitVec 64) : Expr Val Cont [i32] :=
  Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun p43 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool (by decide),
        args := (Arg.var p43.fst, Arg.var numPins, ()) } fun p44 =>
      Expr.jnz (Arg.var p44.fst)
        (Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64,
            args := (Arg.var p43.fst, Arg.imm (t := i64) 32, ()) } fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var praw, Arg.var p.fst, ()) } fun p =>
            Expr.store (t := i64) (Arg.imm 0) (Arg.var p.fst)
              (Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p43.fst, Arg.imm (t := i64) 32, ()) } fun p =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var praw, Arg.var p.fst, ()) } fun p =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var p.fst, Arg.imm (t := i64) 8, ()) } fun p =>
                    Expr.store (t := i64) (Arg.imm 0) (Arg.var p.fst)
                      (Expr.let_
                        { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var p43.fst, Arg.imm (t := i64) 32, ()) } fun p =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var praw, Arg.var p.fst, ()) } fun p =>
                          Expr.let_
                            { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var p.fst, Arg.imm (t := i64) 16, ()) } fun p =>
                            Expr.store (t := i32) (Arg.imm 0) (Arg.var p.fst)
                              (Expr.let_
                                { sig := [i64, i64], code := OpCode.mul i64,
                                  args := (Arg.var p43.fst, Arg.imm (t := i64) 32, ()) } fun p =>
                                Expr.let_
                                  { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var praw, Arg.var p.fst, ()) } fun p =>
                                  Expr.let_
                                    { sig := [i64, i64], code := OpCode.add i64,
                                      args := (Arg.var p.fst, Arg.imm (t := i64) 20, ()) } fun p =>
                                    Expr.store (t := i32) (Arg.imm 0) (Arg.var p.fst)
                                      (Expr.let_
                                        { sig := [i64, i64], code := OpCode.mul i64,
                                          args := (Arg.var p43.fst, Arg.imm (t := i64) 32, ()) }
                                        fun p =>
                                        Expr.let_
                                          { sig := [i64, i64], code := OpCode.add i64,
                                            args := (Arg.var praw, Arg.var p.fst, ()) } fun p =>
                                          Expr.let_
                                            { sig := [i64, i64], code := OpCode.add i64,
                                              args := (Arg.var p.fst, Arg.imm (t := i64) 24, ()) }
                                            fun p =>
                                            Expr.store (t := i64) (Arg.imm 0) (Arg.var p.fst)
                                              (Expr.let_
                                                { sig := [i64, i64], code := OpCode.add i64,
                                                  args := (Arg.var p43.fst, Arg.imm (t := i64) 1,
                                                    ()) } fun p =>
                                                Expr.jump Js.fst (Arg.var p.fst, ())))))))
        (Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var mv, Arg.imm (t := i64) 48, ()) } fun p45 =>
          Expr.store (t := i64) (Arg.var praw) (Arg.var p45.fst)
            (Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var mv, Arg.imm (t := i64) 56, ()) } fun p46 =>
              Expr.store (t := i64) (Arg.var numPins) (Arg.var p46.fst)
                (decMvPinLoopExpr rt c tbl mv praw numPins)))) Blocks.nil)
    (fun Js => Expr.jump Js.fst (Arg.imm (t := i64) 0, ()))

private theorem dec_mv_zero_and_pins_wp {roMem : Mem 64} {Γ : Env}
    (hFreeMv : Γ.Has "lk_sf_free_mode_v_spec" (univFreeModeVSpecSpec (dmRo roMem)))
    (hPin : Γ.Has "lk_sf_dec_pin_one" (drSpecPinOneSpec roMem))
    {rt c tbl mv buf np nn lp nl ep ne rsl ev ro pm cw cs praw numPins : BitVec 64}
    {pad mvPad : BitVec 32} {bs : List UInt8} {pos pos1 pos2 pos3 pos4 pos5 pos6 : Nat}
    {rslI evI roI pmI cwI csI : BitVec 32}
    {nps eps : List (BitVec 64)} {nvs : Array LkName} {evs : Array LkExpr}
    {rslM evM : Option LkName} {roM pmM cwM csM : Option LkExpr}
    {pes0 : List PinEntryTuple} {tokP : (dmRo roMem).RawTok}
    {st st6 stM : (dmRo roMem).St} {roots : Bag}
    {R : Mem 64 → Prop} {mM : Mem 64} {Q : Post [i32]} {X : XPost}
    (hcRo : drNotInRo roMem c 32) (hrt : rt ≠ 0#64) (hmv : mv ≠ 0#64) (hprawNe : praw ≠ 0#64)
    (hnpGe1 : 1 ≤ numPins.toNat) (hnpLe256 : numPins.toNat ≤ 256)
    (hpos6 : pos6 ≤ bs.length) (hfit : bs.length < 2 ^ 64)
    (hfitN : nn.toNat * 8 < 2 ^ 64) (hfitE : ne.toNat * 8 < 2 ^ 64)
    (hlenN : nps.length = nn.toNat) (hszN : nvs.size = nn.toNat)
    (hlenE : eps.length = ne.toNat) (hszE : evs.size = ne.toNat)
    (htdN : TableDen (dmRo roMem) st nps nvs LkDecVal.name)
    (htdE : TableDen (dmRo roMem) st eps evs LkDecVal.expr)
    (hsubN : ∀ q, 0 < bagOfNzList nps q → 0 < roots q)
    (hsubE : ∀ q, 0 < bagOfNzList eps q → 0 < roots q)
    (hp06 : (dmRo roMem).PreservesRoots st st6 roots)
    (hpM : (dmRo roMem).PreservesRoots st6 stM
      (bagAdd (bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev)
      (bagAdd (bagOfOpt ro) (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw) (bagOfOpt cs)))))) roots))
    (hliveP : (dmRo roMem).rawLive stM praw (numPins.toNat * 32) tokP)
    (hfresh : ∀ q szq tokq, (dmRo roMem).rawLive st6 q szq tokq → q ≠ praw)
    (hden6 : OptDen (dmRo roMem) st6 rsl rslM LkDecVal.name ∧
      OptDen (dmRo roMem) st6 ev evM LkDecVal.name ∧
      OptDen (dmRo roMem) st6 ro roM LkDecVal.expr ∧
      OptDen (dmRo roMem) st6 pm pmM LkDecVal.expr ∧
      OptDen (dmRo roMem) st6 cw cwM LkDecVal.expr ∧
      OptDen (dmRo roMem) st6 cs csM LkDecVal.expr)
    (hu1Eq : univDecU32 (bs.drop pos) = some (rslI.toNat, bs.drop pos1))
    (hu2Eq : univDecU32 (bs.drop pos1) = some (evI.toNat, bs.drop pos2))
    (hu3Eq : univDecU32 (bs.drop pos2) = some (roI.toNat, bs.drop pos3))
    (hu4Eq : univDecU32 (bs.drop pos3) = some (pmI.toNat, bs.drop pos4))
    (hu5Eq : univDecU32 (bs.drop pos4) = some (cwI.toNat, bs.drop pos5))
    (hu6Eq : univDecU32 (bs.drop pos5) = some (csI.toNat, bs.drop pos6))
    (hrslG : univOptTableGet nvs rslI.toNat = some rslM)
    (hevG : univOptTableGet nvs evI.toNat = some evM)
    (hroG : univOptTableGet evs roI.toNat = some roM)
    (hpmG : univOptTableGet evs pmI.toNat = some pmM)
    (hcwG : univOptTableGet evs cwI.toNat = some cwM)
    (hcsG : univOptTableGet evs csI.toNat = some csM)
    (hlen0 : pes0.length = numPins.toNat)
    (hmM' : (univPinArrayMem praw pes0 ⋆
      (dmRo roMem).inv rt stM (bagAdd (bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev)
        (bagAdd (bagOfOpt ro) (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw) (bagOfOpt cs))))))
        roots) ⋆
      sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos6) 0#32 pad ⋆
      bytes buf bs ⋆ lkSfDecTablesMem tbl np nn lp nl ep ne ⋆
      array64 np nps ⋆ array64 ep eps ⋆
      sfModeVSpecMem mv rsl ev ro pm cw cs 0#64 0#64 0#32 mvPad ⋆
      (dmRo roMem).rawSlack praw (numPins.toNat * 32) tokP ⋆ R) mM)
    (hk : ∀ (ok : BitVec 32) (pos' : Nat) (err' : BitVec 32) (st' : (dmRo roMem).St)
      (rsl' ev' ro' pm' cw' cs' pins' npOut : BitVec 64) (en : BitVec 32)
      (pinEntries : List PinEntryTuple) (tokP' : Option (dmRo roMem).RawTok)
      (extra : Bag) (m' : Mem 64),
      pos' ≤ bs.length → (dmRo roMem).PreservesRoots st st' roots →
      (if ok = 0#32 then
        rsl' = 0#64 ∧ ev' = 0#64 ∧ ro' = 0#64 ∧ pm' = 0#64 ∧ cw' = 0#64 ∧ cs' = 0#64 ∧
        pins' = 0#64 ∧ npOut = 0#64 ∧ en = 0#32 ∧ pinEntries = [] ∧ tokP' = none
       else
        err' = 0#32 ∧ 1 ≤ numPins.toNat ∧ numPins.toNat ≤ 256 ∧
        pins' ≠ 0#64 ∧ npOut = numPins ∧ en = 1#32 ∧ pinEntries.length = numPins.toNat ∧
        (∃ t, tokP' = some t ∧ (dmRo roMem).rawLive st' pins' (numPins.toNat * 32) t ∧
          (∀ q szq tokq, (dmRo roMem).rawLive st q szq tokq → q ≠ pins')) ∧
        extra = bagAdd (bagOfOpt rsl') (bagAdd (bagOfOpt ev') (bagAdd (bagOfOpt ro')
          (bagAdd (bagOfOpt pm') (bagAdd (bagOfOpt cw') (bagAdd (bagOfOpt cs')
            (bagOfPins (pinEntries.map fun e => (e.1, e.2.1)))))))) ∧
        ∃ mvM : UnivModeVBlob,
          univDecModeVSpec nvs evs numPins.toNat (bs.drop pos) = some (mvM, bs.drop pos') ∧
          ModeVBlobDen (dmRo roMem) st' rsl' ev' ro' pm' cw' cs' pinEntries mvM) →
      ((dmRo roMem).inv rt st' (bagAdd extra roots) ⋆
        sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos') err' pad ⋆
        bytes buf bs ⋆ lkSfDecTablesMem tbl np nn lp nl ep ne ⋆
        array64 np nps ⋆ array64 ep eps ⋆
        sfModeVSpecMem mv rsl' ev' ro' pm' cw' cs' pins' npOut en mvPad ⋆
        univPinArrayMem pins' pinEntries ⋆
        tokP'.elim emp (fun t => (dmRo roMem).rawSlack pins' (numPins.toNat * 32) t) ⋆
        R) m' →
      Q (ok, ()) m') :
    wp Γ Q X (decMvZeroAndPinsExpr rt c tbl mv praw numPins) mM := by
  let M := lkDecodeModelRo roMem
  let Fz := M.inv rt stM (bagAdd (bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev)
      (bagAdd (bagOfOpt ro) (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw) (bagOfOpt cs)))))) roots) ⋆
    sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos6) 0#32 pad ⋆
    bytes buf bs ⋆ lkSfDecTablesMem tbl np nn lp nl ep ne ⋆ array64 np nps ⋆ array64 ep eps ⋆
    sfModeVSpecMem mv rsl ev ro pm cw cs 0#64 0#64 0#32 mvPad ⋆
    M.rawSlack praw (numPins.toNat * 32) tokP ⋆ R
  refine wp_while_record_mem (ts := [i64]) (α := BitVec 64)
    (fun z => (z, ())) (fun z => numPins.toNat - z.toNat) (mvZeroPinsLoopInv praw numPins Fz)
    (fun _L hL => by
      dsimp only [wp, vals, Arg.val]
      exact hL 0#64 mM ⟨pes0, hlen0, Nat.zero_le _, fun _ _ h => by simp at h,
        by dsimp only [Fz]; framecalc using hmM'⟩)
    fun _L z mz ⟨pesZ, hlenZ, hzle, hzeroZ, hmz⟩ ih => ?_
  dsimp only [Blocks.get] at hmz ⊢
  by_cases hzlt : z.toNat < numPins.toNat
  · have hult : z.ult numPins = true := by simp [BitVec.ult, hzlt]
    have hzLtP : z.toNat < pesZ.length := by omega
    have hm32 : z * (32 : BitVec 64) = BitVec.ofNat 64 (z.toNat * 32) :=
      sfBv64MulEq z 32 (by decide) (by omega)
    have hz1 : (z + (1 : BitVec 64)).toNat = z.toNat + 1 := by
      rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hgo : ∀ mZ', (univPinEntryMem (praw + BitVec.ofNat 64 (z.toNat * 32))
        0#64 0#64 0#32 0#32 0#64 ⋆ univPinArrayMem praw (pesZ.take z.toNat) ⋆
        univPinArrayMem (praw + BitVec.ofNat 64 ((z.toNat + 1) * 32)) (pesZ.drop (z.toNat + 1)) ⋆
        Fz) mZ' → _L (z + (1 : BitVec 64), ()) mZ' := fun mZ' hmZ' =>
      ih (z + (1 : BitVec 64)) mZ' (by rw [hz1]; omega)
        ⟨_, by simp [hlenZ], by rw [hz1]; omega,
          fun j hj hjl => by
            by_cases hje : j = z.toNat
            · subst hje; simp [List.getElem_set_self]
            · rw [List.getElem_set_ne (Ne.symm hje)]
              exact hzeroZ j (by simp at hj; exact hj) (by rw [hz1] at hjl; omega),
          univPinArrayMem_set_at (base := praw) (xs := pesZ) (i := z.toNat)
            (v := (0#64, 0#64, 0#32, 0#32, 0#64)) (R := Fz) (m := mZ') hzLtP (by omega)
            (by framecalc using hmZ')⟩
    clear ih
    have hmze := univPinArrayMem_entry_at hzLtP (by omega) hmz
    unfold univPinEntryMem at hmze; sym => fsteps; ftactic =>
      unfold univPinEntryMem; framecalc
  · have hult : z.ult numPins = false := by simp [BitVec.ult, hzlt]
    have hzeq : z.toNat = numPins.toNat := by omega
    have hpesRep := mv_zero_pins_inv_done hlenZ (fun j hj hjl => hzeroZ j hj (by omega))
    subst hpesRep
    dsimp only [Fz] at hmz; unfold sfModeVSpecMem at hmz
    sym => fsteps_nogrp; ftactic =>
      refine dec_mv_spec_pin_loop_wp hFreeMv hPin hcRo hrt hmv hprawNe hnpGe1 hnpLe256 hpos6 hfit
        hfitN hfitE hlenN hszN hlenE hszE htdN htdE hsubN hsubE hp06 hpM hliveP hfresh hden6
        hu1Eq hu2Eq hu3Eq hu4Eq hu5Eq hu6Eq hrslG hevG hroG hpmG hcwG hcsG ?_ hk
      unfold sfModeVSpecMem; framecalc

public section

/-- RO-guarded `lk_sf_dec_mode_v_spec` WP on `lkDecodeModelRo roMem` propagating `drNotInRo`
into `lk_sf_cur_u32`, `lk_sf_opt_table_get`, and `lk_sf_dec_pin_one`. -/
public theorem lk_sf_dec_mode_v_spec_liveRo_wp (roMem : Mem 64) (Γ : Env)
    (hMal : Γ.Has "c0_mheap_malloc" (mheapMallocObjSpec (lkDecodeModelRo roMem)))
    (hU32 : Γ.Has "lk_sf_cur_u32" (drBlobCurU32Spec roMem))
    (hOpt : Γ.Has "lk_sf_opt_table_get" (drSpecOptGetSpec roMem))
    (hFreeMv : Γ.Has "lk_sf_free_mode_v_spec"
      (univFreeModeVSpecSpec (lkDecodeModelRo roMem)))
    (hPin : Γ.Has "lk_sf_dec_pin_one" (drSpecPinOneSpec roMem)) :
    ∀ (rt c tbl mv numPins : BitVec 64) m Q X,
      drNotInRo roMem c 32 →
      (∀ nm nn, loadVal m i64 tbl = some nm → loadVal m i64 (tbl + 8#64) = some nn →
        drNotInRo roMem nm (nn.toNat * 8)) →
      (∀ ex nex, loadVal m i64 (tbl + 32#64) = some ex → loadVal m i64 (tbl + 40#64) = some nex →
        drNotInRo roMem ex (nex.toNat * 8)) →
      univDecModeVSpecSpec (lkDecodeModelRo roMem) (rt, c, tbl, mv, numPins, ()) m Q X →
      Func.wp Γ lk_sf_dec_mode_v_spec.body (rt, c, tbl, mv, numPins, ()) m Q X := by
  let M := lkDecodeModelRo roMem
  dsimp [lk_sf_dec_mode_v_spec]
  intro rt c tbl mv numPins m Q X hcRo hnmPre hexPre
  rintro     ⟨hrt, hmv, buf, bs, pos, pad, st, np, nn, lp, nl, ep, ne, nps, eps, nvs, evs, mvPad,
     roots, R, hpos, hfit, hfitN, hfitE, hlenN, hszN, hlenE, hszE, htdN, htdE, hsubN, hsubE,
     hm, hk⟩
  have hcErrRo : drNotInRo roMem (c + 24#64) 4 := dr_notInRo_shift hcRo (by decide)
  have hnmRo : drNotInRo roMem np (nn.toNat * 8) := hnmPre np nn
    (loadVal_cell64 (by unfold lkSfDecTablesMem at hm; framecalc using hm :
      (cell64 tbl np ⋆ _) m))
    (loadVal_cell64 (by unfold lkSfDecTablesMem at hm; framecalc using hm :
      (cell64 (tbl + 8#64) nn ⋆ _) m))
  have hexRo : drNotInRo roMem ep (ne.toNat * 8) := hexPre ep ne
    (loadVal_cell64 (by unfold lkSfDecTablesMem at hm; framecalc using hm :
      (cell64 (tbl + 32#64) ep ⋆ _) m))
    (loadVal_cell64 (by unfold lkSfDecTablesMem at hm; framecalc using hm :
      (cell64 (tbl + 40#64) ne ⋆ _) m))
  unfold Func.wp lk_sf_dec_mode_v_spec_body
  let Ftbl := lkSfDecTablesMem tbl np nn lp nl ep ne ⋆ array64 np nps ⋆ array64 ep eps ⋆ R
  let Frest := bytes buf bs ⋆ Ftbl
  let FailZero := fun (posF : Nat) (errF : BitVec 32) (stF : M.St) (exF : Bag) (mF : Mem 64)
      (hposF : posF ≤ bs.length) (hpF : M.PreservesRoots st stF roots)
      (hmF : (M.inv rt stF (bagAdd exF roots) ⋆
        sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 posF) errF pad ⋆
        sfModeVSpecMem mv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 mvPad ⋆ Frest) mF) =>
    hk 0#32 posF errF stF 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 [] none exF mF
      hposF hpF
      (by rw [ite_eq_left rfl]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (by simp only [univPinArrayMem, Option.elim]; dsimp only [Frest, Ftbl] at hmF
          framecalc using hmF)
  by_cases hbadNp : numPins = 0#64 ∨ (256#64 : BitVec 64).ult numPins = true
  · sym => fsteps_nogrp; ftactic =>
      rintro ⟨_Jbad, ⟨⟩⟩ ⟨hJbad, _⟩; dsimp only [Blocks.get] at hJbad
      have hGoBad : _Jbad () m := by
        apply hJbad; clear hJbad; unfold sfCursorMem at hm; sym => fsteps; ftactic =>
          exact FailZero pos 1#32 st bagEmpty _ hpos (DecodeModel.PreservesRoots.refl _ _)
            (by rw [bagAdd_empty_left]; unfold sfCursorMem; dsimp only [Frest, Ftbl]; framecalc)
      clear hJbad
      by_cases h0 : numPins = 0#64; · subst h0; sym => fsteps
      have hgt : (256#64 : BitVec 64).ult numPins = true := by
        rcases hbadNp with h | h; exact absurd h h0; exact h
      sym => fsteps
  · have ⟨hnpNe0, hnpLe⟩ := not_or.mp hbadNp
    have hnpGe1 : 1 ≤ numPins.toNat :=
      Nat.pos_of_ne_zero fun h => hnpNe0 (BitVec.eq_of_toNat_eq h)
    have hnpLeF : (256#64 : BitVec 64).ult numPins = false := Bool.eq_false_iff.mpr hnpLe
    have hnpLe256 : numPins.toNat ≤ 256 := by
      have h1 := hnpLeF
      unfold BitVec.ult at h1; simp only [decide_eq_false_iff_not] at h1
      have h2 : (256#64 : BitVec 64).toNat = 256 := rfl; omega
    sym => fsteps_nogrp; ftactic =>
      rintro ⟨_Jbad, ⟨⟩⟩ ⟨_, _⟩; sym => fsteps; ftactic =>
        let F0 := M.inv rt st roots ⋆
          sfModeVSpecMem mv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 mvPad ⋆ Ftbl
        refine sf_wp_call_m hU32 (drBlobCurU32Spec_mono roMem) ?_ (fun _ _ h => h)
        refine ⟨hcRo, buf, bs, pos, 0#32, pad, F0, hpos, hfit,
          by dsimp only [F0, Ftbl]; framecalc using hm,
          fun rslI pos1 err1 m1 hpos1 hm1 herr1 hu1 => ?_⟩
        clear hm
        refine sf_wp_call_m hU32 (drBlobCurU32Spec_mono roMem) ?_ (fun _ _ h => h)
        refine ⟨hcRo, buf, bs, pos1, err1, pad, F0, hpos1, hfit, hm1,
          fun evI pos2 err2 m2 hpos2 hm2 herr2 hu2 => ?_⟩
        clear hm1
        refine sf_wp_call_m hU32 (drBlobCurU32Spec_mono roMem) ?_ (fun _ _ h => h)
        refine ⟨hcRo, buf, bs, pos2, err2, pad, F0, hpos2, hfit, hm2,
          fun roI pos3 err3 m3 hpos3 hm3 herr3 hu3 => ?_⟩
        clear hm2
        refine sf_wp_call_m hU32 (drBlobCurU32Spec_mono roMem) ?_ (fun _ _ h => h)
        refine ⟨hcRo, buf, bs, pos3, err3, pad, F0, hpos3, hfit, hm3,
          fun pmI pos4 err4 m4 hpos4 hm4 herr4 hu4 => ?_⟩
        clear hm3
        refine sf_wp_call_m hU32 (drBlobCurU32Spec_mono roMem) ?_ (fun _ _ h => h)
        refine ⟨hcRo, buf, bs, pos4, err4, pad, F0, hpos4, hfit, hm4,
          fun cwI pos5 err5 m5 hpos5 hm5 herr5 hu5 => ?_⟩
        clear hm4
        refine sf_wp_call_m hU32 (drBlobCurU32Spec_mono roMem) ?_ (fun _ _ h => h)
        refine ⟨hcRo, buf, bs, pos5, err5, pad, F0, hpos5, hfit, hm5,
          fun csI pos6 err6 m6 hpos6 hm6 herr6 hu6 => ?_⟩
        clear hm5; unfold sfCursorMem at hm6
        by_cases he6 : err6 ≠ 0#32
        · sym => fsteps; ftactic =>
            exact FailZero pos6 err6 st bagEmpty m6 hpos6 (DecodeModel.PreservesRoots.refl _ _)
              (by rw [bagAdd_empty_left]; unfold sfCursorMem; dsimp only [F0, Frest] at hm6 ⊢
                  framecalc using hm6)
        · have he60 : err6 = 0#32 := Classical.not_not.mp he6; subst he60
          have ⟨he50, _⟩ := herr6.mp rfl; have ⟨he40, _⟩ := herr5.mp he50
          have ⟨he30, _⟩ := herr4.mp he40; have ⟨he20, _⟩ := herr3.mp he30
          have ⟨he10, _⟩ := herr2.mp he20
          have ⟨_, hu1Eq⟩ := hu1 he10; have ⟨_, hu2Eq⟩ := hu2 he20
          have ⟨_, hu3Eq⟩ := hu3 he30; have ⟨_, hu4Eq⟩ := hu4 he40
          have ⟨_, hu5Eq⟩ := hu5 he50; have ⟨_, hu6Eq⟩ := hu6 rfl
          dsimp only [F0, Ftbl] at hm6
          unfold lkSfDecTablesMem sfModeVSpecMem at hm6
          obtain ⟨Funt, hFunt, hm6'⟩ : ∃ Funt : Mem 64 → Prop,
              Funt = (cell64 c buf ⋆ cell64 (c + 8#64) (BitVec.ofNat 64 bs.length) ⋆
                cell64 (c + 16#64) (BitVec.ofNat 64 pos6) ⋆ cell (t := i32) (c + 28#64) pad ⋆
                bytes buf bs ⋆ cell64 (tbl + 16#64) lp ⋆ cell64 (tbl + 24#64) nl ⋆
                cell64 (mv + 48#64) 0#64 ⋆ cell64 (mv + 56#64) 0#64 ⋆
                cell (t := i32) (mv + 64#64) 0#32 ⋆ cell (t := i32) (mv + 68#64) mvPad ⋆ R) ∧
              (M.inv rt st roots ⋆ array64 np nps ⋆ array64 ep eps ⋆
                cell (t := i32) (c + 24#64) 0#32 ⋆ cell64 tbl np ⋆ cell64 (tbl + 8#64) nn ⋆
                cell64 (tbl + 32#64) ep ⋆ cell64 (tbl + 40#64) ne ⋆ cell64 mv 0#64 ⋆
                cell64 (mv + 8#64) 0#64 ⋆ cell64 (mv + 16#64) 0#64 ⋆ cell64 (mv + 24#64) 0#64 ⋆
                cell64 (mv + 32#64) 0#64 ⋆ cell64 (mv + 40#64) 0#64 ⋆ Funt) m6 :=
            ⟨_, rfl, by framecalc using hm6⟩
          clear hm6
          sym => fsteps; ftactic =>
            refine dec_mv_opt_get_step hOpt hnmRo hcErrRo hlenN (by omega) hfitN htdN hsubN
              (by framecalc using hm6') fun rsl st1 e1 mA1 hp1 hmA1 hok1 => ?_
            clear hm6'; sym => fsteps; ftactic =>
              refine dec_mv_opt_get_step hOpt hnmRo hcErrRo hlenN (by omega) hfitN
                (htdN.preserve hsubN hp1.1) (fun _ h => bagAdd_pos_right (hsubN _ h))
                (by framecalc) fun ev st2 e2 mA2 hp2 hmA2 hok2 => ?_
              clear hmA1; sym => fsteps; ftactic =>
                have hp02 : M.PreservesRoots st st2 roots :=
                  hp1.trans (DecodeModel.PreservesRoots.of_add_right hp2)
                refine dec_mv_opt_get_step hOpt hexRo hcErrRo hlenE (by omega) hfitE
                  (htdE.preserve hsubE hp02.1)
                  (fun _ h => bagAdd_pos_right (bagAdd_pos_right (hsubE _ h)))
                  (by framecalc) fun ro st3 e3 mA3 hp3 hmA3 hok3 => ?_
                clear hmA2; sym => fsteps; ftactic =>
                  have hp03 : M.PreservesRoots st st3 roots := hp02.trans
                    (DecodeModel.PreservesRoots.of_add_right
                      (DecodeModel.PreservesRoots.of_add_right hp3))
                  refine dec_mv_opt_get_step hOpt hexRo hcErrRo hlenE (by omega) hfitE
                    (htdE.preserve hsubE hp03.1)
                    (fun _ h => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (hsubE _ h))))
                    (by framecalc) fun pm st4 e4 mA4 hp4 hmA4 hok4 => ?_
                  clear hmA3; sym => fsteps; ftactic =>
                    have hp04 : M.PreservesRoots st st4 roots := hp03.trans
                      (DecodeModel.PreservesRoots.of_add_right
                        (DecodeModel.PreservesRoots.of_add_right
                          (DecodeModel.PreservesRoots.of_add_right hp4)))
                    refine dec_mv_opt_get_step hOpt hexRo hcErrRo hlenE (by omega) hfitE
                      (htdE.preserve hsubE hp04.1)
                      (fun _ h => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
                        (bagAdd_pos_right (hsubE _ h)))))
                      (by framecalc) fun cw st5 e5 mA5 hp5 hmA5 hok5 => ?_
                    clear hmA4; sym => fsteps; ftactic =>
                      have hp05 : M.PreservesRoots st st5 roots := hp04.trans
                        (DecodeModel.PreservesRoots.of_add_right
                          (DecodeModel.PreservesRoots.of_add_right
                            (DecodeModel.PreservesRoots.of_add_right
                              (DecodeModel.PreservesRoots.of_add_right hp5))))
                      refine dec_mv_opt_get_step hOpt hexRo hcErrRo hlenE (by omega) hfitE
                        (htdE.preserve hsubE hp05.1)
                        (fun _ h => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
                          (bagAdd_pos_right (bagAdd_pos_right (hsubE _ h))))))
                        (by framecalc) fun cs st6 e6 mA6 hp6 hmA6 hok6 => ?_
                      clear hmA5
                      have hp06 : M.PreservesRoots st st6 roots := hp05.trans
                        (DecodeModel.PreservesRoots.of_add_right
                          (DecodeModel.PreservesRoots.of_add_right
                            (DecodeModel.PreservesRoots.of_add_right
                              (DecodeModel.PreservesRoots.of_add_right
                                (DecodeModel.PreservesRoots.of_add_right hp6)))))
                      let b6 := bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev) (bagAdd (bagOfOpt ro)
                        (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw) (bagOfOpt cs)))))
                      have hbag6 : bagAdd (bagOfOpt cs) (bagAdd (bagOfOpt cw) (bagAdd (bagOfOpt pm)
                          (bagAdd (bagOfOpt ro) (bagAdd (bagOfOpt ev)
                            (bagAdd (bagOfOpt rsl) roots))))) = bagAdd b6 roots := by
                        funext q; dsimp only [b6, bagAdd]; omega
                      have hbag6Free : bagAdd b6 roots = bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev)
                          (bagAdd (bagOfOpt ro) (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw)
                            (bagAdd (bagOfOpt cs)
                              (bagAdd (bagOfPins ([] : List _)) roots)))))) := by
                        funext q; dsimp only [b6, bagOfPins, bagAdd, bagEmpty]; omega
                      rw [hbag6] at hmA6
                      by_cases heOpt : e6 ≠ 0#32
                      · sym => fsteps; ftactic =>
                          refine sf_wp_call_m hFreeMv (univFreeModeVSpecSpec_mono M) ?_
                            (fun _ _ h => h)
                          dsimp only [sfCps, univFreeModeVSpecSpec, vals, Arg.val]
                          rw [ite_eq_right (not_or.mpr ⟨hrt, hmv⟩)]
                          refine ⟨st6, rsl, ev, ro, pm, cw, cs, 0#64, 0#64, 0#32, mvPad, [], none,
                            roots, sfCursorMem c buf (BitVec.ofNat 64 bs.length)
                              (BitVec.ofNat 64 pos6) e6 pad ⋆ Frest,
                            by rw [ite_eq_left rfl]; exact ⟨rfl, rfl⟩,
                            by simp only [List.map_nil, univPinArrayMem, Option.elim]
                               rw [← hbag6Free]; subst hFunt; unfold sfCursorMem sfModeVSpecMem
                               dsimp only [Frest, Ftbl]; unfold lkSfDecTablesMem; framecalc,
                            fun stF exF mF hpF hmF => ?_⟩
                          rw [ite_eq_left rfl] at hpF; sym => fsteps; ftactic =>
                            exact FailZero pos6 e6 stF exF mF hpos6 (hp06.trans hpF)
                              (by framecalc using hmF)
                      · have heOpt0 : e6 = 0#32 := Classical.not_not.mp heOpt; subst heOpt0
                        obtain ⟨he5', csM, hcsG, hdenCs⟩ := hok6 rfl
                        obtain ⟨he4', cwM, hcwG, hdenCw⟩ := hok5 he5'
                        obtain ⟨he3', pmM, hpmG, hdenPm⟩ := hok4 he4'
                        obtain ⟨he2', roM, hroG, hdenRo⟩ := hok3 he3'
                        obtain ⟨he1', evM, hevG, hdenEv⟩ := hok2 he2'
                        obtain ⟨_, rslM, hrslG, hdenRsl⟩ := hok1 he1'
                        have hden6 : OptDen M st6 rsl rslM LkDecVal.name ∧
                            OptDen M st6 ev evM LkDecVal.name ∧
                            OptDen M st6 ro roM LkDecVal.expr ∧
                            OptDen M st6 pm pmM LkDecVal.expr ∧
                            OptDen M st6 cw cwM LkDecVal.expr ∧
                            OptDen M st6 cs csM LkDecVal.expr :=
                          ⟨hdenRsl.preserve (hp2.trans (DecodeModel.PreservesRoots.of_add_right
                              (hp3.trans (DecodeModel.PreservesRoots.of_add_right
                                (hp4.trans (DecodeModel.PreservesRoots.of_add_right
                                  (hp5.trans (DecodeModel.PreservesRoots.of_add_right hp6))))))))
                              (fun h => by rw [bagOfOpt_ne_zero h]
                                           exact bagAdd_pos_left (bagSingle_pos _)),
                           hdenEv.preserve (hp3.trans (DecodeModel.PreservesRoots.of_add_right
                              (hp4.trans (DecodeModel.PreservesRoots.of_add_right
                                (hp5.trans (DecodeModel.PreservesRoots.of_add_right hp6))))))
                              (fun h => by rw [bagOfOpt_ne_zero h]
                                           exact bagAdd_pos_left (bagSingle_pos _)),
                           hdenRo.preserve (hp4.trans (DecodeModel.PreservesRoots.of_add_right
                              (hp5.trans (DecodeModel.PreservesRoots.of_add_right hp6))))
                              (fun h => by rw [bagOfOpt_ne_zero h]
                                           exact bagAdd_pos_left (bagSingle_pos _)),
                           hdenPm.preserve (hp5.trans (DecodeModel.PreservesRoots.of_add_right
                              hp6)) (fun h => by rw [bagOfOpt_ne_zero h]
                                                 exact bagAdd_pos_left (bagSingle_pos _)),
                           hdenCw.preserve hp6 (fun h => by
                             rw [bagOfOpt_ne_zero h]; exact bagAdd_pos_left (bagSingle_pos _)),
                           hdenCs⟩
                        have hsh : (numPins <<< (5 : Nat)).toNat = numPins.toNat * 32 := by
                          rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
                            Nat.mod_eq_of_lt (by omega)]
                        sym => fsteps; ftactic =>
                          refine sf_wp_call_m hMal (mheapMallocObjSpec_mono M) ?_ (fun _ _ h => h)
                          refine ⟨by dsimp only [Arg.val]; rw [hsh]; omega, st6, bagAdd b6 roots,
                            sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos6)
                              0#32 pad ⋆ sfModeVSpecMem mv rsl ev ro pm cw cs 0#64 0#64 0#32
                              mvPad ⋆ Frest,
                            by subst hFunt; unfold sfCursorMem sfModeVSpecMem
                               dsimp only [Frest, Ftbl]; unfold lkSfDecTablesMem; framecalc,
                            fun stO mO hpO hmO => by
                              unfold sfCursorMem at hmO; sym => fsteps; ftactic =>
                                refine sf_wp_call_m hFreeMv (univFreeModeVSpecSpec_mono M) ?_
                                  (fun _ _ h => h)
                                dsimp only [sfCps, univFreeModeVSpecSpec, vals, Arg.val]
                                rw [ite_eq_right (not_or.mpr ⟨hrt, hmv⟩)]
                                refine ⟨stO, rsl, ev, ro, pm, cw, cs, 0#64, 0#64, 0#32, mvPad, [],
                                  none, roots, sfCursorMem c buf (BitVec.ofNat 64 bs.length)
                                    (BitVec.ofNat 64 pos6) 2#32 pad ⋆ Frest,
                                  by rw [ite_eq_left rfl]; exact ⟨rfl, rfl⟩,
                                  by simp only [List.map_nil, univPinArrayMem, Option.elim]
                                     rw [← hbag6Free]; unfold sfCursorMem; framecalc,
                                  fun stF exF mF hpF hmF => ?_⟩
                                rw [ite_eq_left rfl] at hpF; sym => fsteps; ftactic =>
                                  exact FailZero pos6 2#32 stF exF mF hpos6
                                    ((hp06.trans (DecodeModel.PreservesRoots.of_add_right
                                      hpO)).trans hpF) (by framecalc using hmF),
                            fun praw stM tokP mM hprawNe hpM hliveP hfresh hmM => ?_⟩
                          clear hmA6; dsimp only [Arg.val] at hliveP hmM; rw [hsh] at hliveP hmM
                          obtain ⟨pes0, hlen0, hmM'⟩ := univ_region_to_pinArrayMem (base := praw)
                            (n := numPins.toNat) (by omega) (m := mM) (by framecalc using hmM)
                          clear hmM
                          sym => fsteps_nogrp; ftactic =>
                            exact dec_mv_zero_and_pins_wp hFreeMv hPin hcRo hrt hmv hprawNe hnpGe1
                              hnpLe256 hpos6 hfit hfitN hfitE hlenN hszN hlenE hszE htdN htdE
                              hsubN hsubE hp06 hpM hliveP hfresh hden6 hu1Eq hu2Eq hu3Eq hu4Eq
                              hu5Eq hu6Eq hrslG hevG hroG hpmG hcwG hcsG hlen0
                              (by framecalc using hmM') hk

#assert_std3 drSpecOptGetSpec
#assert_std3 drSpecPinOneSpec
#assert_std3 lk_sf_dec_mode_v_spec_liveRo_wp

end

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DecMvRoSpec
