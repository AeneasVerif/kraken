/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.RegToAeneasBase

/-!
# Scalar Expression & Statement Simulation (`MiniRustSpec.RegToAeneasStmt`)

Proves `LangDirectWp` simulation for scalar `PlaceExpr`, `ValueExpr`, and `Statement`
transitions between `RegFrameState` and `MiniRust.Thread` (`<= std3`, total correctness).
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.MiniRustSpec

open Specr MiniRust

public section

/-! ## 1. Local Place & Typed Slot Load/Store Lemmas -/

theorem evalPlaceLang_local_snoc_eq
    (pre : List (StackFrame (BasicMem X86_64)))
    (fr : StackFrame (BasicMem X86_64)) (st : ThreadState)
    (up : List (ThinPointer BasicProv))
    (env : GlobalEnv (BasicMem X86_64))
    {nm : LocalName} {ty : Ty} {ptr : ThinPointer BasicProv}
    (hty : fr.func.locals.get nm = some ty)
    (hptr : fr.locals.get nm = some ptr) :
    let th : Thread (BasicMem X86_64) :=
      { stack := pre ++ [fr], state := st, unwind_payloads := up }
    (th.evalPlaceLang env (.Local nm)).run =
      .ret (.ok (({ ptr := ptr.widen none, aligned := true }, ty), th)) := by
  intro th
  rw [evalPlaceLang_local_eq, liftPanic_lang_bind_ret _ (thread_curFrame_snoc pre fr st up),
    liftPanic_lang_bind_ret _ (specMap_indexAtM_of_get hty), hptr]
  rfl

theorem typedLoadLang_wp_of_slot
    {Post : Value BasicProv → SharedMem (BasicMem X86_64) → Prop}
    {Amr : Prop}
    (env : GlobalEnv (BasicMem X86_64))
    {sh : SharedMem (BasicMem X86_64)}
    {ty : Ty} {sz : Size} {slotAl loadAl : Align} {k : Nat}
    (hk : k < sh.mem.memory.allocations.length)
    (hrt : ScalarRoundTrip ty)
    (hlay : ty.layout? X86_64 = some (.Sized sz slotAl))
    (hlive : (sh.mem.memory.allocations[k]'hk).live = true)
    (hlen : (sh.mem.memory.allocations[k]'hk).data.length = sz.raw)
    (hal : loadAl.isAligned (sh.mem.memory.allocations[k]'hk).addr = true)
    {v : Value BasicProv}
    (hdec : (Ty.decode X86_64 (Prov := BasicProv) ty
      (sh.mem.memory.allocations[k]'hk).data).run = .ret (some v))
    (hv : ScalarValOk ty v)
    (hPost : ∀ nextId,
      Post v { sh with mem := { sh.mem with next_access_id := nextId } }) :
    LangDirectWp Post Amr
      (env.typedLoadLang
        ⟨(sh.mem.memory.allocations[k]'hk).addr, some (⟨Int.ofNat k⟩, ())⟩
        ty loadAl .None).run sh := by
  obtain ⟨hlayM, _⟩ := layout_of_scalarRoundTrip hrt hlay
  obtain ⟨hchk, _, hderef⟩ := checkValue_of_scalarValOk env hrt hv
  unfold GlobalEnv.typedLoadLang
  dsimp only [Memory.T]
  rw [liftPanic_lang_bind_ret _ hlayM,
    liftPanic_lang_bind_ret _ (rfl : (LayoutStrategy.Sized sz slotAl).expectSize _ = .ret sz)]
  refine ⟨(sh.mem.memory.allocations[k]'hk).data, sh.mem.memory,
    basicMem_memLoad_at_slot hk hlive hlen hal, fun _ => rfl, ?_⟩
  dsimp only [ITree.bind, ExceptT.bindCont]
  change LangDirectWp Post Amr (ExceptT.run _) _
  rw [liftPanic_lang_bind_ret _ ((ty_decode_beq_congr hrt _ _ _).trans hdec),
    liftResult_lang_bind_ok _ hchk, exceptT_bind_ok _ hderef]
  exact hPost _

theorem typedStoreLang_wp_of_slot
    {Post : Unit → SharedMem (BasicMem X86_64) → Prop}
    {Amr : Prop}
    (env : GlobalEnv (BasicMem X86_64))
    {sh : SharedMem (BasicMem X86_64)}
    {ty : Ty} {sz : Size} {slotAl storeAl : Align} {k : Nat}
    (hk : k < sh.mem.memory.allocations.length)
    (hrt : ScalarRoundTrip ty)
    (hlay : ty.layout? X86_64 = some (.Sized sz slotAl))
    (hlive : (sh.mem.memory.allocations[k]'hk).live = true)
    (hlen : (sh.mem.memory.allocations[k]'hk).data.length = sz.raw)
    (hal : storeAl.isAligned (sh.mem.memory.allocations[k]'hk).addr = true)
    {v : Value BasicProv}
    (hv : ScalarValOk ty v)
    (hPost : ∀ bs nextId,
      Ty.encode X86_64 (Prov := BasicProv) ty v = .ret bs →
      bs.length = sz.raw →
      (Ty.decode X86_64 (Prov := BasicProv) ty bs).run = .ret (some v) →
      Post ()
        { sh with mem := {
            sh.mem with
              memory := ⟨sh.mem.memory.allocations.set k
                { (sh.mem.memory.allocations[k]'hk) with data := bs }⟩
              next_access_id := nextId } }) :
    LangDirectWp Post Amr
      (env.typedStoreLang
        ⟨(sh.mem.memory.allocations[k]'hk).addr, some (⟨Int.ofNat k⟩, ())⟩
        v ty storeAl .None).run sh := by
  obtain ⟨_, hisOk, _⟩ := checkValue_of_scalarValOk env hrt hv
  rcases hrt.2 with ⟨sz', al', hlay', _, _, _, _, _, hencFn, _, _⟩
  rw [hlay] at hlay'; injection hlay' with hls; cases hls
  obtain ⟨bs, henc, hbsLen, hdec⟩ := hencFn v hv
  unfold GlobalEnv.typedStoreLang
  dsimp only [Memory.T]
  rw [liftPanic_lang_bind_ret _ hisOk,
    liftPanic_lang_bind_ret _ (rfl : assertM true _ = .ret ()),
    liftPanic_lang_bind_ret _ henc]
  refine ⟨_, basicMem_memStore_at_slot hk hbsLen hlive hlen hal, fun _ => rfl, ?_⟩
  exact hPost bs _ henc hbsLen hdec

/-! ## 2. Scalar Expression Simulation (`evalValueLang_wp`) -/

private abbrev ValEvalWp
    (fn : Function) (N0 : Nat)
    (rLocs : SpecMap LocalName (Option (Value BasicProv)))
    (pre : List (StackFrame (BasicMem X86_64)))
    (fr : StackFrame (BasicMem X86_64)) (st : ThreadState)
    (up : List (ThinPointer BasicProv))
    (env : GlobalEnv (BasicMem X86_64))
    (e : ValueExpr) (v : Value BasicProv) (ty : Ty) : Prop :=
  ∀ {sh : SharedMem (BasicMem X86_64)},
    LocalSlotSim fn N0 rLocs fr.locals sh.mem.memory →
    ScalarExprValWf ty v ∧
    ∀ {Post : ((Value BasicProv × Ty) × Thread (BasicMem X86_64)) →
        SharedMem (BasicMem X86_64) → Prop} {Amr : Prop},
      (∀ sh1, sh1.mem.memory = sh.mem.memory →
        sh1.mem.active_accesses = sh.mem.active_accesses →
        sh1.intptrcast = sh.intptrcast →
        Post ((v, ty), { stack := pre ++ [fr], state := st, unwind_payloads := up }) sh1) →
      LangDirectWp Post Amr
        (Thread.evalValueLang
          { stack := pre ++ [fr], state := st, unwind_payloads := up } env e).run sh

private theorem evalValueLang_const_wp
    {fn : Function} {N0 : Nat}
    {rLocs : SpecMap LocalName (Option (Value BasicProv))}
    (pre : List (StackFrame (BasicMem X86_64)))
    (fr : StackFrame (BasicMem X86_64)) (st : ThreadState)
    (up : List (ThinPointer BasicProv))
    (env : GlobalEnv (BasicMem X86_64))
    {fuel : Nat} {c : Constant} {cty eTy : Ty} {tv : TypedValue}
    (hinfer : inferCoreExprTy fn (fuel + 1) (.Constant c cty) = some eTy)
    (heval : regEvalVal fn rLocs (.Constant c cty) = some tv) :
    tv.ty = eTy ∧ ValEvalWp fn N0 rLocs pre fr st up env (.Constant c cty) tv.val tv.ty := by
  cases c with
  | Int i =>
      cases cty with
      | Int it =>
          dsimp only [inferCoreExprTy, regEvalVal] at hinfer heval
          cases hof : STy.ofTy (.Int it) <;> rw [hof] at hinfer
          · cases hinfer
          · obtain ⟨hsz, _⟩ := sty_ofTy_int_inv hof
            cases hrep : it.canRepresent i <;> rw [hrep] at hinfer heval
            · cases heval
            · cases hinfer; cases heval
              refine ⟨rfl, fun _ => ⟨ScalarExprValWf.of_int hsz hrep, fun hPost => ?_⟩⟩
              rw [evalValueLang_constant_eq]
              exact hPost _ rfl rfl rfl
      | _ => exact nomatch hinfer
  | Bool b =>
      cases cty with
      | Bool =>
          dsimp only [inferCoreExprTy, regEvalVal] at hinfer heval
          cases hinfer; cases heval
          refine ⟨rfl, fun _ => ⟨ScalarExprValWf.of_bool b, fun hPost => ?_⟩⟩
          rw [evalValueLang_constant_eq]
          exact hPost _ rfl rfl rfl
      | _ => exact nomatch hinfer
  | PointerWithoutProvenance addr =>
      cases cty with
      | Ptr pt =>
          dsimp only [inferCoreExprTy, regEvalVal] at hinfer heval
          cases hcond : (pt == .Raw .None &&
              SpecInt.inBounds addr .Unsigned (Size.fromBytesConst 8)) <;>
            rw [hcond] at hinfer heval
          · cases heval
          · cases hinfer; cases heval
            rw [Bool.and_eq_true] at hcond
            refine ⟨rfl, fun _ =>
              ⟨ScalarExprValWf.of_ptr_eq (ptrType_beq_raw_none hcond.1) rfl hcond.2,
                fun hPost => ?_⟩⟩
            rw [evalValueLang_constant_eq]
            exact hPost _ rfl rfl rfl
      | _ => exact nomatch hinfer
  | _ => exact nomatch hinfer

private theorem evalValueLang_unOp_wp
    {fn : Function} {N0 : Nat}
    {rLocs : SpecMap LocalName (Option (Value BasicProv))}
    (pre : List (StackFrame (BasicMem X86_64)))
    (fr : StackFrame (BasicMem X86_64)) (st : ThreadState)
    (up : List (ThinPointer BasicProv))
    (env : GlobalEnv (BasicMem X86_64))
    {fuel : Nat} {uop : UnOp} {arg : ValueExpr} {eTy : Ty} {tv : TypedValue}
    (ihArg : ∀ (aTy : Ty) (atv : TypedValue),
      inferCoreExprTy fn fuel arg = some aTy →
      regEvalVal fn rLocs arg = some atv →
      atv.ty = aTy ∧ ValEvalWp fn N0 rLocs pre fr st up env arg atv.val atv.ty)
    (hinfer : inferCoreExprTy fn (fuel + 1) (.UnOp uop arg) = some eTy)
    (heval : regEvalVal fn rLocs (.UnOp uop arg) = some tv) :
    tv.ty = eTy ∧ ValEvalWp fn N0 rLocs pre fr st up env (.UnOp uop arg) tv.val tv.ty := by
  cases uop with
  | Int iop =>
      cases iop with
      | Neg =>
          dsimp only [inferCoreExprTy, regEvalVal, Bind.bind, Option.bind] at hinfer heval
          cases hia : inferCoreExprTy fn fuel arg <;> rw [hia] at hinfer
          · cases hinfer
          · rename_i argTy
            cases argTy with
            | Int it =>
                cases hinfer
                cases hea : regEvalVal fn rLocs arg <;> rw [hea] at heval
                · cases heval
                · rename_i atv
                  obtain ⟨haty, hargFn⟩ := ihArg (.Int it) atv hia hea
                  rcases atv with ⟨aval, aty⟩
                  dsimp only at haty; subst haty
                  cases aval with
                  | Int av =>
                      cases heval
                      refine ⟨rfl, fun {sh} hsim => ?_⟩
                      obtain ⟨⟨hsz, _⟩, hwpA⟩ := hargFn hsim
                      obtain ⟨hrepNeg, hunOp⟩ := evalUnOpLang_intNeg_eq env av hsz
                      refine ⟨ScalarExprValWf.of_int hsz hrepNeg, fun hPost => ?_⟩
                      rw [evalValueLang_unOp_eq]
                      apply LangDirectWp.bind
                      refine hwpA fun sh1 hm1 ha1 hi1 => ?_
                      rw [exceptT_bind_ok _ hunOp]
                      exact hPost sh1 hm1 ha1 hi1
                  | _ => exact nomatch heval
            | _ => exact nomatch hinfer
      | _ => exact nomatch hinfer
  | Cast cop =>
      cases cop with
      | Transmute dstTy =>
          cases dstTy with
          | Int dst =>
              dsimp only [inferCoreExprTy, regEvalVal, Bind.bind, Option.bind] at hinfer heval
              cases hia : inferCoreExprTy fn fuel arg <;> rw [hia] at hinfer
              · cases hinfer
              · rename_i argTy
                cases argTy with
                | Bool =>
                    cases hdst1 : (dst.size.raw == 1) <;> rw [hdst1] at hinfer heval
                    · cases hinfer
                    · cases hinfer
                      cases hea : regEvalVal fn rLocs arg <;> rw [hea] at heval
                      · cases heval
                      · rename_i atv
                        obtain ⟨haty, hargFn⟩ := ihArg .Bool atv hia hea
                        rcases atv with ⟨aval, aty⟩
                        dsimp only at haty; subst haty
                        cases aval with
                        | Bool b =>
                            cases heval
                            have hsz1 : dst.size.raw = 1 := beq_iff_eq.mp hdst1
                            obtain ⟨hrepD, htrEq⟩ :=
                              evalUnOpLang_transmute_bool_1byte env b dst hsz1
                            refine ⟨rfl, fun {sh} hsim => ?_⟩
                            obtain ⟨_, hwpA⟩ := hargFn hsim
                            refine ⟨ScalarExprValWf.of_int (Or.inl hsz1) hrepD, fun hPost => ?_⟩
                            rw [evalValueLang_unOp_eq]
                            apply LangDirectWp.bind
                            refine hwpA fun sh1 hm1 ha1 hi1 => ?_
                            rw [exceptT_bind_ok _ htrEq]
                            exact hPost sh1 hm1 ha1 hi1
                        | _ => exact nomatch heval
                | _ => exact nomatch hinfer
          | _ => exact nomatch hinfer
      | _ => exact nomatch hinfer
  | _ => exact nomatch hinfer

private theorem evalValueLang_binOp_int_wp
    {fn : Function} {N0 : Nat}
    {rLocs : SpecMap LocalName (Option (Value BasicProv))}
    (pre : List (StackFrame (BasicMem X86_64)))
    (fr : StackFrame (BasicMem X86_64)) (st : ThreadState)
    (up : List (ThinPointer BasicProv))
    (env : GlobalEnv (BasicMem X86_64))
    {fuel : Nat} {iop : IntBinOp} {lhs rhs : ValueExpr} {eTy : Ty} {tv : TypedValue}
    (ihBoth : ∀ (e : ValueExpr) (t : Ty) (ev : TypedValue),
      inferCoreExprTy fn fuel e = some t →
      regEvalVal fn rLocs e = some ev →
      ev.ty = t ∧ ValEvalWp fn N0 rLocs pre fr st up env e ev.val ev.ty)
    (hinfer : inferCoreExprTy fn (fuel + 1) (.BinOp (.Int iop) lhs rhs) = some eTy)
    (heval : regEvalVal fn rLocs (.BinOp (.Int iop) lhs rhs) = some tv) :
    tv.ty = eTy ∧
    ValEvalWp fn N0 rLocs pre fr st up env (.BinOp (.Int iop) lhs rhs) tv.val tv.ty := by
  dsimp only [inferCoreExprTy, regEvalVal, Bind.bind, Option.bind] at hinfer heval
  cases hil : inferCoreExprTy fn fuel lhs <;> rw [hil] at hinfer
  · cases hinfer
  · rename_i lty
    cases lty with
    | Int it1 =>
        cases hir : inferCoreExprTy fn fuel rhs <;> rw [hir] at hinfer
        · cases hinfer
        · rename_i rty
          cases rty with
          | Int it2 =>
              dsimp only at hinfer
              cases hguard : (it2 == it1 && coreIntBinOpAllowed iop it1) <;>
                rw [hguard] at hinfer
              · cases hinfer
              · cases hinfer
                rw [Bool.and_eq_true] at hguard
                cases hel : regEvalVal fn rLocs lhs <;> rw [hel] at heval
                · cases heval
                · rename_i ltv
                  cases her : regEvalVal fn rLocs rhs <;> rw [her] at heval
                  · cases heval
                  · rename_i rtv
                    obtain ⟨hlty, hlFn⟩ := ihBoth lhs (.Int it1) ltv hil hel
                    obtain ⟨hrty, hrFn⟩ := ihBoth rhs (.Int it2) rtv hir her
                    rcases ltv with ⟨lval, lty'⟩
                    rcases rtv with ⟨rval, rty'⟩
                    dsimp only at hlty hrty; subst hlty hrty
                    cases lval with
                    | Int l =>
                        cases rval with
                        | Int r =>
                            dsimp only at heval
                            rw [hguard.1] at heval
                            cases hp : evalPureIntBinOp iop it1 l r <;> rw [hp] at heval
                            · cases heval
                            · cases heval
                              refine ⟨rfl, fun {sh} hsim => ?_⟩
                              obtain ⟨⟨hsz1, _⟩, hwpL⟩ := hlFn hsim
                              obtain ⟨hrepRes, hbinEq⟩ :=
                                evalBinOpLang_int_eq env (rty := .Int it2) hsz1 hguard.2 hp
                              refine ⟨ScalarExprValWf.of_int hsz1 hrepRes, fun hPost => ?_⟩
                              rw [evalValueLang_binOp_eq]
                              apply LangDirectWp.bind
                              refine hwpL fun sh1 hm1 ha1 hi1 => ?_
                              obtain ⟨_, hwpR⟩ := hrFn (hm1.symm ▸ hsim)
                              apply LangDirectWp.bind
                              refine hwpR fun sh2 hm2 ha2 hi2 => ?_
                              rw [exceptT_bind_ok _ hbinEq]
                              exact hPost sh2 (hm2.trans hm1) (ha2.trans ha1) (hi2.trans hi1)
                        | _ => exact nomatch heval
                    | _ => exact nomatch heval
          | _ => exact nomatch hinfer
    | _ => exact nomatch hinfer

private theorem evalValueLang_rel_wp
    {fn : Function} {N0 : Nat}
    {rLocs : SpecMap LocalName (Option (Value BasicProv))}
    (pre : List (StackFrame (BasicMem X86_64)))
    (fr : StackFrame (BasicMem X86_64)) (st : ThreadState)
    (up : List (ThinPointer BasicProv))
    (env : GlobalEnv (BasicMem X86_64))
    {fuel : Nat} {rop : RelOp} {lhs rhs : ValueExpr} {eTy : Ty} {tv : TypedValue}
    (ihBoth : ∀ (e : ValueExpr) (t : Ty) (ev : TypedValue),
      inferCoreExprTy fn fuel e = some t →
      regEvalVal fn rLocs e = some ev →
      ev.ty = t ∧ ValEvalWp fn N0 rLocs pre fr st up env e ev.val ev.ty)
    (hinfer : inferCoreExprTy fn (fuel + 1) (.BinOp (.Rel rop) lhs rhs) = some eTy)
    (heval : regEvalVal fn rLocs (.BinOp (.Rel rop) lhs rhs) = some tv) :
    tv.ty = eTy ∧
    ValEvalWp fn N0 rLocs pre fr st up env (.BinOp (.Rel rop) lhs rhs) tv.val tv.ty := by
  dsimp only [inferCoreExprTy, regEvalVal, Bind.bind, Option.bind] at hinfer heval
  cases hnotCmp : (rop == .Cmp) <;> rw [hnotCmp] at hinfer
  · cases hil : inferCoreExprTy fn fuel lhs <;> rw [hil] at hinfer
    · cases hinfer
    · rename_i lty
      cases hir : inferCoreExprTy fn fuel rhs <;> rw [hir] at hinfer
      · cases hinfer
      · rename_i rty
        cases hel : regEvalVal fn rLocs lhs <;> rw [hel] at heval
        · cases heval
        · rename_i ltv
          cases her : regEvalVal fn rLocs rhs <;> rw [her] at heval
          · cases heval
          · rename_i rtv
            obtain ⟨hlty, hlFn⟩ := ihBoth lhs lty ltv hil hel
            obtain ⟨hrty, hrFn⟩ := ihBoth rhs rty rtv hir her
            rcases ltv with ⟨lval, lty'⟩
            rcases rtv with ⟨rval, rty'⟩
            dsimp only at hlty hrty; subst hlty hrty
            cases lty' with
            | Int it1 =>
                cases rty' with
                | Int it2 =>
                    dsimp only [Bool.false_eq_true, ↓reduceIte] at hinfer heval
                    cases heqIt : (it2 == it1) <;> rw [heqIt] at hinfer
                    · cases hinfer
                    · cases hinfer
                      cases lval with
                      | Int l =>
                          cases rval with
                          | Int r =>
                              dsimp only [Bind.bind, Option.bind] at heval
                              rw [heqIt] at heval
                              obtain ⟨b, hp, hrelEq⟩ :=
                                evalBinOpLang_rel_int_eq env it1 (.Int it2) l r hnotCmp
                              rw [hp] at heval
                              cases heval
                              refine ⟨rfl, fun {sh} hsim =>
                                ⟨ScalarExprValWf.of_bool b, fun hPost => ?_⟩⟩
                              obtain ⟨_, hwpL⟩ := hlFn hsim
                              rw [evalValueLang_binOp_eq]
                              apply LangDirectWp.bind
                              refine hwpL fun sh1 hm1 ha1 hi1 => ?_
                              obtain ⟨_, hwpR⟩ := hrFn (hm1.symm ▸ hsim)
                              apply LangDirectWp.bind
                              refine hwpR fun sh2 hm2 ha2 hi2 => ?_
                              rw [exceptT_bind_ok _ hrelEq]
                              exact hPost sh2 (hm2.trans hm1) (ha2.trans ha1) (hi2.trans hi1)
                          | _ => exact nomatch heval
                      | _ => exact nomatch heval
                | _ => exact nomatch hinfer
            | Ptr pt1 =>
                cases rty' with
                | Ptr pt2 =>
                    dsimp only [Bool.false_eq_true, ↓reduceIte] at hinfer heval
                    cases hpCond : (pt1 == .Raw .None && pt2 == .Raw .None) <;>
                      rw [hpCond] at hinfer
                    · cases hinfer
                    · cases hinfer
                      cases lval with
                      | Ptr lp =>
                          cases rval with
                          | Ptr rp =>
                              dsimp only [Bind.bind, Option.bind] at heval
                              cases hpCond2 :
                                ((pt1 == .Raw .None && pt2 == .Raw .None) &&
                                  lp.metadata.isNone && rp.metadata.isNone) <;>
                                rw [hpCond2] at heval
                              · cases heval
                              · cases hp : evalPureRelOp rop
                                    lp.thin_pointer.addr rp.thin_pointer.addr <;>
                                  rw [hp] at heval
                                · cases heval
                                · rename_i b; cases heval
                                  refine ⟨rfl, fun {sh} hsim =>
                                    ⟨ScalarExprValWf.of_bool b, fun hPost => ?_⟩⟩
                                  obtain ⟨⟨_, hlm, _⟩, hwpL⟩ := hlFn hsim
                                  rw [evalValueLang_binOp_eq]
                                  apply LangDirectWp.bind
                                  refine hwpL fun sh1 hm1 ha1 hi1 => ?_
                                  obtain ⟨⟨_, hrm, _⟩, hwpR⟩ := hrFn (hm1.symm ▸ hsim)
                                  apply LangDirectWp.bind
                                  refine hwpR fun sh2 hm2 ha2 hi2 => ?_
                                  obtain ⟨b', hp', hrelEq⟩ :=
                                    evalBinOpLang_rel_ptr_eq env pt1 (.Ptr pt2) hnotCmp hlm hrm
                                  rw [hp] at hp'; injection hp' with hbEq; subst hbEq
                                  rw [exceptT_bind_ok _ hrelEq]
                                  exact hPost sh2 (hm2.trans hm1) (ha2.trans ha1) (hi2.trans hi1)
                          | _ => exact nomatch heval
                      | _ => exact nomatch heval
                | _ => exact nomatch hinfer
            | _ => exact nomatch hinfer
  · cases hinfer

theorem evalValueLang_wp
    {fn : Function} {N0 : Nat}
    {rLocs : SpecMap LocalName (Option (Value BasicProv))}
    (pre : List (StackFrame (BasicMem X86_64)))
    (fr : StackFrame (BasicMem X86_64)) (st : ThreadState)
    (up : List (ThinPointer BasicProv))
    (env : GlobalEnv (BasicMem X86_64))
    (hfunc : fr.func = fn) :
    ∀ (fuel : Nat) (e : ValueExpr) (eTy : Ty) (tv : TypedValue),
      inferCoreExprTy fn fuel e = some eTy →
      regEvalVal fn rLocs e = some tv →
      tv.ty = eTy ∧
      (∀ {sh : SharedMem (BasicMem X86_64)},
        LocalSlotSim fn N0 rLocs fr.locals sh.mem.memory →
        ScalarExprValWf tv.ty tv.val ∧
        ∀ {Post : ((Value BasicProv × Ty) × Thread (BasicMem X86_64)) →
            SharedMem (BasicMem X86_64) → Prop}
          {Amr : Prop},
          (∀ sh1,
            sh1.mem.memory = sh.mem.memory →
            sh1.mem.active_accesses = sh.mem.active_accesses →
            sh1.intptrcast = sh.intptrcast →
            Post ((tv.val, tv.ty),
              { stack := pre ++ [fr], state := st, unwind_payloads := up }) sh1) →
          LangDirectWp Post Amr
            (Thread.evalValueLang
              { stack := pre ++ [fr], state := st, unwind_payloads := up } env e).run
            sh) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h _; exact nomatch h
  | succ fuel ih =>
      intro e eTy tv hinfer heval
      cases e with
      | Constant c cty =>
          exact evalValueLang_const_wp pre fr st up env hinfer heval
      | Tuple es tty =>
          cases es with
          | nil =>
              dsimp only [inferCoreExprTy, regEvalVal] at hinfer heval
              cases hu : (tty == MiniRust.unitTy) <;> rw [hu] at hinfer heval
              · cases heval
              · cases hinfer; cases heval
                have htty : eTy = MiniRust.unitTy := (ty_beq_unit_iff eTy).mp hu
                subst htty
                refine ⟨rfl, fun _ => ⟨ScalarExprValWf.of_unit, fun hPost => ?_⟩⟩
                rw [evalValueLang_tuple_nil_eq]
                exact hPost _ rfl rfl rfl
          | cons _ _ => exact nomatch hinfer
      | Load pe =>
          cases pe with
          | Local nm =>
              dsimp only [inferCoreExprTy, regEvalVal, Bind.bind, Option.bind] at hinfer heval
              rw [hinfer] at heval
              cases hloc : rLocs.get nm <;> rw [hloc] at heval
              · cases heval
              · rename_i optV
                cases optV with
                | none => cases heval
                | some v =>
                    cases heval
                    refine ⟨rfl, fun {sh} hsim => ?_⟩
                    obtain ⟨ty', sz, al, k, hk, hty', hlay, _, hfGet,
                            hlive, _, _, _, hlen, hdec, hok⟩ := hsim.slots nm (some v) hloc
                    rw [hinfer] at hty'; cases hty'
                    have hrt := hsim.hScalar nm eTy hinfer
                    have hvOk := hok v rfl
                    refine ⟨ScalarExprValWf.of_scalarValOk hrt hvOk, fun hPost => ?_⟩
                    rw [evalValueLang_load_eq,
                      exceptT_bind_ok _ (evalPlaceLang_local_snoc_eq pre fr st up env
                        (hfunc.symm ▸ hinfer) hfGet)]
                    unfold GlobalEnv.placeLoadLang
                    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    apply LangDirectWp.bind
                    exact typedLoadLang_wp_of_slot env hk hrt hlay hlive hlen
                      (align_one_isAligned _) hdec hvOk
                      (fun _ => hPost _ rfl rfl rfl)
          | _ => exact nomatch hinfer
      | UnOp uop arg =>
          exact evalValueLang_unOp_wp pre fr st up env (fun aTy atv => ih arg aTy atv) hinfer heval
      | BinOp bop lhs rhs =>
          cases bop with
          | Int iop =>
              exact evalValueLang_binOp_int_wp pre fr st up env ih hinfer heval
          | Rel rop =>
              exact evalValueLang_rel_wp pre fr st up env ih hinfer heval
          | _ => exact nomatch hinfer
      | _ => exact nomatch hinfer

/-! ## 3. Statement Simulation (`storageDeadLang_wp`, `evalStatementLang_wp`) -/

theorem storageDeadLang_wp
    {fn : Function} {N0 : Nat} {mm0 : BasicMem X86_64}
    {rLocs : SpecMap LocalName (Option (Value BasicProv))}
    {fr : StackFrame (BasicMem X86_64)}
    {sh : SharedMem (BasicMem X86_64)}
    {Post : StackFrame (BasicMem X86_64) → SharedMem (BasicMem X86_64) → Prop}
    {Amr : Prop}
    (hsim : LocalSlotSim fn N0 rLocs fr.locals sh.mem.memory)
    (hpre : PrefixPreserved N0 mm0 sh.mem.memory)
    (hfunc : fr.func = fn)
    {nm : LocalName} {ty : Ty}
    (hty : fn.locals.get nm = some ty)
    (hPost : ∀ sh1,
      sh1.mem.active_accesses = sh.mem.active_accesses →
      sh1.intptrcast = sh.intptrcast →
      PrefixPreserved N0 mm0 sh1.mem.memory →
      LocalSlotSim fn N0 (rLocs.remove nm).2 (fr.locals.remove nm).2 sh1.mem.memory →
      Post { fr with locals := (fr.locals.remove nm).2 } sh1) :
    LangDirectWp Post Amr (fr.storageDeadLang nm).run sh := by
  have hrt := hsim.hScalar nm ty hty
  rcases hrt.2 with ⟨sz, al, hlay, hlayM, _⟩
  unfold StackFrame.storageDeadLang
  dsimp only [Memory.T]
  rw [liftPanic_lang_bind_ret _ (specMap_indexAtM_of_get (hfunc.symm ▸ hty)),
    liftPanic_lang_bind_ret _ hlayM,
    liftPanic_lang_bind_ret _ (rfl : (LayoutStrategy.Sized sz al).expectSize _ = .ret sz),
    liftPanic_lang_bind_ret _ (rfl : (LayoutStrategy.Sized sz al).expectAlign _ = .ret al)]
  cases hr : rLocs.get nm with
  | none =>
      obtain ⟨hfRm, hsim'⟩ := localSlotSim_remove_none hsim hr
      have hrmEq : fr.locals.remove nm = (none, (fr.locals.remove nm).2) :=
        Prod.ext hfRm rfl
      rw [hrmEq]
      exact hPost sh rfl rfl hpre hsim'
  | some optV =>
      obtain ⟨ty', sz', al', ptr, mm', hty', hlayM', hfRm, hde, hpre', hsim'⟩ :=
        localSlotSim_remove_some hsim hpre hr
      rw [hty] at hty'; cases hty'
      rw [hlayM] at hlayM'; injection hlayM' with heq1; injection heq1 with hszE halE
      subst hszE halE
      have hrmEq : fr.locals.remove nm = (some ptr, (fr.locals.remove nm).2) :=
        Prod.ext hfRm rfl
      rw [hrmEq]
      exact ⟨mm', hde, hPost _ rfl rfl hpre' hsim'⟩

private theorem storageLiveLang_wp
    {fn : Function} {N0 : Nat} {mm0 : BasicMem X86_64}
    {rLocs : SpecMap LocalName (Option (Value BasicProv))}
    {fr : StackFrame (BasicMem X86_64)}
    {sh : SharedMem (BasicMem X86_64)}
    {Post : StackFrame (BasicMem X86_64) → SharedMem (BasicMem X86_64) → Prop}
    {Amr : Prop}
    (hsim : LocalSlotSim fn N0 rLocs fr.locals sh.mem.memory)
    (hpre : PrefixPreserved N0 mm0 sh.mem.memory)
    (hfunc : fr.func = fn)
    {nm : LocalName} {ty : Ty}
    (hty : fn.locals.get nm = some ty)
    (hPost : ∀ fLocs' sh2,
      sh2.mem.active_accesses = sh.mem.active_accesses →
      sh2.intptrcast = sh.intptrcast →
      PrefixPreserved N0 mm0 sh2.mem.memory →
      LocalSlotSim fn N0 (rLocs.insertOnly nm (initLocalVal ty)) fLocs' sh2.mem.memory →
      Post { fr with locals := fLocs' } sh2) :
    LangDirectWp Post Amr (fr.storageLiveLang nm).run sh := by
  have hrt := hsim.hScalar nm ty hty
  rcases hrt.2 with ⟨sz, al, hlay, hlayM, _, _, hvs, _⟩
  unfold StackFrame.storageLiveLang
  apply LangDirectWp.bind
  refine storageDeadLang_wp hsim hpre hfunc hty fun sh1 ha1 hi1 hpre1 hsim1 => ?_
  dsimp only [Memory.T]
  rw [liftPanic_lang_bind_ret _ (specMap_indexAtM_of_get (hfunc.symm ▸ hty)),
    liftPanic_lang_bind_ret _ hlayM,
    liftPanic_lang_bind_ret _ (rfl : (LayoutStrategy.Sized sz al).expectSize _ = .ret sz),
    liftPanic_lang_bind_ret _ (rfl : (LayoutStrategy.Sized sz al).expectAlign _ = .ret al)]
  refine ⟨hvs, fun addr hal => ?_⟩
  obtain ⟨hpre2, hsim2⟩ := localSlotSim_alloc_fresh hsim1 hpre1 hty hlay hal
  have hsim2' := localSlotSim_congr_rLocs hsim2
    (localKeysSorted_insertOnly hsim.rSorted nm (initLocalVal ty))
    (fun nm' => by
      by_cases hne : nm' = nm
      · subst hne; rw [specMap_get_insertOnly_eq, specMap_get_insertOnly_eq]
      · rw [specMap_get_insertOnly_ne _ hne, specMap_get_insertOnly_ne _ hne,
            specMap_get_remove_ne hsim.rSorted hne])
  exact hPost _ _ ha1 hi1 hpre2 hsim2'

private theorem incNextStmt_wp
    {Post : Thread (BasicMem X86_64) → SharedMem (BasicMem X86_64) → Prop}
    {Amr : Prop}
    (pre : List (StackFrame (BasicMem X86_64)))
    (fr : StackFrame (BasicMem X86_64))
    (up : List (ThinPointer BasicProv))
    (sh : SharedMem (BasicMem X86_64))
    (hPost : Post
      { stack := pre ++ [{ fr with next_stmt := fr.next_stmt + 1 }],
        state := .Enabled, unwind_payloads := up } sh) :
    LangDirectWp Post Amr
      ((do
        let ((), self2) ← liftM <|
          ({ stack := pre ++ [fr], state := .Enabled, unwind_payloads := up } :
            Thread (BasicMem X86_64)).mutateCurFrame (m := PanicM) fun fr0 =>
            pure ((), { fr0 with next_stmt := fr0.next_stmt + 1 })
        pure self2 : LangStepM (BasicMem X86_64) (Thread (BasicMem X86_64)))).run
      sh := by
  rw [liftPanic_lang_bind_ret _ (thread_mutateCurFrame_snoc_panic pre fr .Enabled up _ rfl)]
  exact hPost

private abbrev StmtEvalWp
    (fn : Function) (N0 : Nat) (mm0 : BasicMem X86_64)
    (stR stR' : RegFrameState)
    (pre : List (StackFrame (BasicMem X86_64)))
    (calleeFr : StackFrame (BasicMem X86_64))
    (up : List (ThinPointer BasicProv))
    (env : GlobalEnv (BasicMem X86_64))
    (sh : SharedMem (BasicMem X86_64)) (s : Statement) : Prop :=
  stR'.bb = stR.bb ∧
  stR'.stmtIdx = stR.stmtIdx + 1 ∧
  ∀ {Post : Thread (BasicMem X86_64) → SharedMem (BasicMem X86_64) → Prop} {Amr : Prop},
    (∀ calleeFr' sh2,
      sh2.mem.active_accesses = sh.mem.active_accesses →
      sh2.intptrcast = sh.intptrcast →
      calleeFr'.func = fn →
      calleeFr'.stack_pop_action = calleeFr.stack_pop_action →
      calleeFr'.next_block = calleeFr.next_block →
      calleeFr'.next_stmt = calleeFr.next_stmt + 1 →
      PrefixPreserved N0 mm0 sh2.mem.memory →
      LocalSlotSim fn N0 stR'.locals calleeFr'.locals sh2.mem.memory →
      Post { stack := pre ++ [calleeFr'], state := .Enabled, unwind_payloads := up } sh2) →
    LangDirectWp Post Amr
      ((do
        let self1 ←
          Thread.evalStatementLang
            { stack := pre ++ [calleeFr], state := .Enabled, unwind_payloads := up } env s
        let ((), self2) ← liftM <| self1.mutateCurFrame (m := PanicM) fun fr =>
          pure ((), { fr with next_stmt := fr.next_stmt + 1 })
        pure self2 : LangStepM (BasicMem X86_64) (Thread (BasicMem X86_64)))).run
      sh

private theorem evalStmt_validate_wp
    {fn : Function} {N0 : Nat} {mm0 : BasicMem X86_64}
    {stR stR' : RegFrameState}
    (pre : List (StackFrame (BasicMem X86_64)))
    (calleeFr : StackFrame (BasicMem X86_64))
    (up : List (ThinPointer BasicProv))
    (env : GlobalEnv (BasicMem X86_64))
    {sh : SharedMem (BasicMem X86_64)}
    {nm : LocalName} {fn_entry : Bool}
    (hsim : LocalSlotSim fn N0 stR.locals calleeFr.locals sh.mem.memory)
    (hpre : PrefixPreserved N0 mm0 sh.mem.memory)
    (hfunc : calleeFr.func = fn)
    (hreg : regStepStmt fn stR (.Validate (.Local nm) fn_entry) = some stR') :
    StmtEvalWp fn N0 mm0 stR stR' pre calleeFr up env sh (.Validate (.Local nm) fn_entry) := by
  let th : Thread (BasicMem X86_64) :=
    { stack := pre ++ [calleeFr], state := .Enabled, unwind_payloads := up }
  dsimp only [regStepStmt] at hreg
  cases hty : fn.locals.get nm <;> rw [hty] at hreg
  · cases hreg
  · rename_i ty
    cases hr : stR.locals.get nm <;> rw [hr] at hreg
    · cases hreg
    · rename_i optV
      cases optV with
      | none => cases hreg
      | some v =>
          cases hreg
          obtain ⟨ty', sz, al, k, hk, hty', hlay, hkN, hfGet,
                  hlive, _, _, _, hlen, hdec, hok⟩ := hsim.slots nm (some v) hr
          rw [hty] at hty'; cases hty'
          have hrt := hsim.hScalar nm ty hty
          have hvOk := hok v rfl
          refine ⟨rfl, rfl, fun hPost => ?_⟩
          apply LangDirectWp.bind
          unfold Thread.evalStatementLang
          rw [exceptT_bind_ok _ (evalPlaceLang_local_snoc_eq pre calleeFr .Enabled up env
            (hfunc.symm ▸ hty) hfGet)]
          unfold GlobalEnv.placeLoadLang GlobalEnv.placeStoreLang
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          apply LangDirectWp.bind
          refine typedLoadLang_wp_of_slot env hk hrt hlay hlive hlen
            (align_one_isAligned _) hdec hvOk fun nextId1 => ?_
          rw [exceptT_bind_ok _ (retagValLang_of_scalarValOk th env fn_entry hrt hvOk)]
          apply LangDirectWp.bind
          refine typedStoreLang_wp_of_slot env
            (sh := { sh with mem := { sh.mem with next_access_id := nextId1 } })
            hk hrt hlay hlive hlen (align_one_isAligned _) hvOk
            fun bs nextId2 _ hbsLen hdecBs => ?_
          obtain ⟨hpre2, hsimUpd⟩ :=
            localSlotSim_update_bytes hsim hpre hk hr hty hlay hkN hfGet hbsLen hdecBs
              (fun v' hv' => by cases hv'; exact hvOk)
          have hsim2 := localSlotSim_congr_rLocs hsimUpd hsim.rSorted
            (fun nm' => by
              by_cases hne : nm' = nm
              · subst hne; rw [specMap_get_insertOnly_eq, hr]
              · rw [specMap_get_insertOnly_ne _ hne])
          exact incNextStmt_wp pre calleeFr up _
            (hPost _ _ rfl rfl hfunc rfl rfl rfl hpre2 hsim2)

private theorem evalStmt_deinit_wp
    {fn : Function} {N0 : Nat} {mm0 : BasicMem X86_64}
    {stR stR' : RegFrameState}
    (pre : List (StackFrame (BasicMem X86_64)))
    (calleeFr : StackFrame (BasicMem X86_64))
    (up : List (ThinPointer BasicProv))
    (env : GlobalEnv (BasicMem X86_64))
    {sh : SharedMem (BasicMem X86_64)}
    {nm : LocalName}
    (hsim : LocalSlotSim fn N0 stR.locals calleeFr.locals sh.mem.memory)
    (hpre : PrefixPreserved N0 mm0 sh.mem.memory)
    (hfunc : calleeFr.func = fn)
    (hreg : regStepStmt fn stR (.Deinit (.Local nm)) = some stR') :
    StmtEvalWp fn N0 mm0 stR stR' pre calleeFr up env sh (.Deinit (.Local nm)) := by
  unfold regStepStmt SpecMap.containsKey at hreg
  cases hty : fn.locals.get nm <;> simp only [hty] at hreg
  · cases hreg
  · rename_i ty
    cases hr : stR.locals.get nm <;> simp only [hr] at hreg
    · cases hreg
    · rename_i optV
      cases hreg
      obtain ⟨ty', sz, al, k, hk, hty', hlay, hkN, hfGet,
              hlive, _, _, _, hlen, _, _⟩ := hsim.slots nm optV hr
      rw [hty] at hty'; cases hty'
      have hrt := hsim.hScalar nm ty hty
      rcases hrt.2 with ⟨sz', al', hlay', hlayM, _, _, _, _, _, _, hdecU⟩
      rw [hlay] at hlay'; injection hlay' with hls; cases hls
      refine ⟨rfl, rfl, fun hPost => ?_⟩
      apply LangDirectWp.bind
      unfold Thread.evalStatementLang
      rw [exceptT_bind_ok _ (evalPlaceLang_local_snoc_eq pre calleeFr .Enabled up env
        (hfunc.symm ▸ hty) hfGet)]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      dsimp only [Memory.T]
      rw [liftPanic_lang_bind_ret _ hlayM,
        liftPanic_lang_bind_ret _
          (rfl : (LayoutStrategy.Sized sz al).expectSize _ = .ret sz)]
      unfold deinitLang
      have hrepLen :
          (List.replicate sz.bytesNat (AbstractByte.Uninit (Prov := BasicProv))).length =
          sz.raw := List.length_replicate ..
      refine ⟨_, basicMem_memStore_at_slot hk hrepLen hlive hlen (align_one_isAligned _),
        fun _ => rfl, ?_⟩
      obtain ⟨hpre2, hsim2⟩ :=
        localSlotSim_update_bytes hsim hpre hk hr hty hlay hkN hfGet hrepLen hdecU
          (fun _ hv => (ScalarExprValWf.of_initLocalVal hrt hv).to_scalarValOk hrt)
      exact incNextStmt_wp pre calleeFr up _
        (hPost _ _ rfl rfl hfunc rfl rfl rfl hpre2 hsim2)

private theorem evalStmt_assign_wp
    {fn : Function} {N0 : Nat} {mm0 : BasicMem X86_64}
    {stR stR' : RegFrameState}
    (pre : List (StackFrame (BasicMem X86_64)))
    (calleeFr : StackFrame (BasicMem X86_64))
    (up : List (ThinPointer BasicProv))
    (env : GlobalEnv (BasicMem X86_64))
    {sh : SharedMem (BasicMem X86_64)}
    {nm : LocalName} {rhs : ValueExpr}
    (hsim : LocalSlotSim fn N0 stR.locals calleeFr.locals sh.mem.memory)
    (hpre : PrefixPreserved N0 mm0 sh.mem.memory)
    (hfunc : calleeFr.func = fn)
    (hwf : CoreStmtWf fn (.Assign (.Local nm) rhs) = true)
    (hreg : regStepStmt fn stR (.Assign (.Local nm) rhs) = some stR') :
    StmtEvalWp fn N0 mm0 stR stR' pre calleeFr up env sh (.Assign (.Local nm) rhs) := by
  dsimp only [CoreStmtWf] at hwf
  unfold regStepStmt SpecMap.containsKey at hreg
  cases hty : fn.locals.get nm <;> simp only [hty, Bind.bind, Option.bind] at hwf hreg
  · cases hwf
  · rename_i dstTy
    cases hinfer : inferCoreExprTy fn 32 rhs <;> rw [hinfer] at hwf
    · cases hwf
    · rename_i rhsTy
      cases hr : stR.locals.get nm <;>
        simp only [hr, Option.isSome_none, Option.isSome_some,
          Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hreg
      · cases hreg
      · rename_i oldOptV
        cases heval : regEvalVal fn stR.locals rhs <;> rw [heval] at hreg
        · cases hreg
        · rename_i tv
          dsimp only at hreg
          cases hneTy : (tv.ty != dstTy) <;> rw [hneTy] at hreg
          · cases hreg
            obtain ⟨ty', sz, al, k, hk, hty', hlay, hkN, hfGet,
                    hlive, _, _, _, hlen, _, _⟩ := hsim.slots nm oldOptV hr
            rw [hty] at hty'; cases hty'
            have hrt := hsim.hScalar nm dstTy hty
            have htvTyEq : tv.ty = dstTy :=
              ty_beq_right_eq_of_scalarRoundTrip hrt
                (by unfold bne at hneTy; cases h : (tv.ty == dstTy) <;>
                      rw [h] at hneTy <;> first | rfl | cases hneTy)
            obtain ⟨_, hvalFn⟩ :=
              evalValueLang_wp pre calleeFr .Enabled up env hfunc 32 rhs rhsTy tv hinfer heval
            obtain ⟨hwfVal, hwpVal⟩ := hvalFn hsim
            rw [htvTyEq] at hwfVal
            have hvOk : ScalarValOk dstTy tv.val := hwfVal.to_scalarValOk hrt
            refine ⟨rfl, rfl, fun hPost => ?_⟩
            apply LangDirectWp.bind
            unfold Thread.evalStatementLang
            rw [exceptT_bind_ok _ (evalPlaceLang_local_snoc_eq pre calleeFr .Enabled up env
              (hfunc.symm ▸ hty) hfGet)]
            apply LangDirectWp.bind
            refine hwpVal fun sh1 hm1 ha1 hi1 => ?_
            unfold GlobalEnv.placeStoreLang
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            apply LangDirectWp.bind
            have hk1 : k < sh1.mem.memory.allocations.length := hm1.symm ▸ hk
            have hlive1 : (sh1.mem.memory.allocations[k]'hk1).live = true := by
              simp only [hm1]; exact hlive
            have hlen1 : (sh1.mem.memory.allocations[k]'hk1).data.length = sz.raw := by
              simp only [hm1]; exact hlen
            have haddr1 : (sh1.mem.memory.allocations[k]'hk1).addr =
                (sh.mem.memory.allocations[k]'hk).addr := by
              simp only [hm1]
            rw [← haddr1]
            refine typedStoreLang_wp_of_slot env (sh := sh1) hk1 hrt hlay hlive1 hlen1
              (align_one_isAligned _) hvOk fun bs nextId2 _ hbsLen hdecBs => ?_
            have hsim1 : LocalSlotSim fn N0 stR.locals calleeFr.locals sh1.mem.memory :=
              hm1.symm ▸ hsim
            have hpre1 : PrefixPreserved N0 mm0 sh1.mem.memory := hm1.symm ▸ hpre
            have hfGet1 : calleeFr.locals.get nm =
                some ⟨(sh1.mem.memory.allocations[k]'hk1).addr,
                      some (⟨Int.ofNat k⟩, ())⟩ := by
              rw [haddr1]; exact hfGet
            obtain ⟨hpre2, hsim2⟩ :=
              localSlotSim_update_bytes hsim1 hpre1 hk1 hr hty hlay hkN hfGet1
                hbsLen hdecBs (fun v' hv' => by cases hv'; exact hvOk)
            exact incNextStmt_wp pre calleeFr up _
              (hPost _ _ ha1 hi1 hfunc rfl rfl rfl hpre2 hsim2)
          · cases hreg

theorem evalStatementLang_wp
    {fn : Function} {N0 : Nat} {mm0 : BasicMem X86_64}
    {stR stR' : RegFrameState}
    (pre : List (StackFrame (BasicMem X86_64)))
    (calleeFr : StackFrame (BasicMem X86_64))
    (up : List (ThinPointer BasicProv))
    (env : GlobalEnv (BasicMem X86_64))
    {sh : SharedMem (BasicMem X86_64)}
    {s : Statement}
    (hsim : LocalSlotSim fn N0 stR.locals calleeFr.locals sh.mem.memory)
    (hpre : PrefixPreserved N0 mm0 sh.mem.memory)
    (hfunc : calleeFr.func = fn)
    (hwf : CoreStmtWf fn s = true)
    (hreg : regStepStmt fn stR s = some stR') :
    stR'.bb = stR.bb ∧
    stR'.stmtIdx = stR.stmtIdx + 1 ∧
    ∀ {Post : Thread (BasicMem X86_64) → SharedMem (BasicMem X86_64) → Prop}
      {Amr : Prop},
      (∀ calleeFr' sh2,
        sh2.mem.active_accesses = sh.mem.active_accesses →
        sh2.intptrcast = sh.intptrcast →
        calleeFr'.func = fn →
        calleeFr'.stack_pop_action = calleeFr.stack_pop_action →
        calleeFr'.next_block = calleeFr.next_block →
        calleeFr'.next_stmt = calleeFr.next_stmt + 1 →
        PrefixPreserved N0 mm0 sh2.mem.memory →
        LocalSlotSim fn N0 stR'.locals calleeFr'.locals sh2.mem.memory →
        Post { stack := pre ++ [calleeFr'], state := .Enabled, unwind_payloads := up } sh2) →
      LangDirectWp Post Amr
        ((do
          let self1 ←
            Thread.evalStatementLang
              { stack := pre ++ [calleeFr], state := .Enabled, unwind_payloads := up } env s
          let ((), self2) ← liftM <| self1.mutateCurFrame (m := PanicM) fun fr =>
            pure ((), { fr with next_stmt := fr.next_stmt + 1 })
          pure self2 : LangStepM (BasicMem X86_64) (Thread (BasicMem X86_64)))).run
        sh := by
  cases s with
  | StorageLive nm =>
      dsimp only [regStepStmt] at hreg
      cases hty : fn.locals.get nm <;> rw [hty] at hreg
      · cases hreg
      · rename_i ty
        cases hreg
        refine ⟨rfl, rfl, fun hPost => ?_⟩
        apply LangDirectWp.bind
        unfold Thread.evalStatementLang
        apply LangDirectWp.bind
        rw [thread_mutateCurFrame_snoc_lang]
        apply LangDirectWp.bind
        apply LangDirectWp.bind
        refine storageLiveLang_wp hsim hpre hfunc hty fun fLocs' sh2 ha2 hi2 hpre2 hsim2 => ?_
        exact incNextStmt_wp pre _ up sh2 (hPost _ sh2 ha2 hi2 hfunc rfl rfl rfl hpre2 hsim2)
  | StorageDead nm =>
      dsimp only [regStepStmt] at hreg
      cases hty : fn.locals.get nm <;> rw [hty] at hreg
      · cases hreg
      · rename_i ty
        cases hreg
        refine ⟨rfl, rfl, fun hPost => ?_⟩
        apply LangDirectWp.bind
        unfold Thread.evalStatementLang
        apply LangDirectWp.bind
        rw [thread_mutateCurFrame_snoc_lang]
        apply LangDirectWp.bind
        apply LangDirectWp.bind
        refine storageDeadLang_wp hsim hpre hfunc hty fun sh2 ha2 hi2 hpre2 hsim2 => ?_
        exact incNextStmt_wp pre _ up sh2 (hPost _ sh2 ha2 hi2 hfunc rfl rfl rfl hpre2 hsim2)
  | PlaceMention pe =>
      cases pe with
      | Local nm =>
          unfold regStepStmt SpecMap.containsKey at hreg
          cases hty : fn.locals.get nm <;> simp only [hty] at hreg
          · cases hreg
          · rename_i ty
            cases hr : stR.locals.get nm <;> simp only [hr] at hreg
            · cases hreg
            · rename_i optV
              cases hreg
              obtain ⟨_, _, _, _, _, _, _, _, hfGet, _⟩ := hsim.slots nm optV hr
              refine ⟨rfl, rfl, fun hPost => ?_⟩
              apply LangDirectWp.bind
              unfold Thread.evalStatementLang
              rw [exceptT_bind_ok _ (evalPlaceLang_local_snoc_eq pre calleeFr .Enabled up env
                (hfunc.symm ▸ hty) hfGet)]
              exact incNextStmt_wp pre calleeFr up sh
                (hPost _ sh rfl rfl hfunc rfl rfl rfl hpre hsim)
      | _ => exact nomatch hwf
  | Validate pe fn_entry =>
      cases pe with
      | Local nm => exact evalStmt_validate_wp pre calleeFr up env hsim hpre hfunc hreg
      | _ => exact nomatch hwf
  | Deinit pe =>
      cases pe with
      | Local nm => exact evalStmt_deinit_wp pre calleeFr up env hsim hpre hfunc hreg
      | _ => exact nomatch hwf
  | Assign dst rhs =>
      cases dst with
      | Local nm => exact evalStmt_assign_wp pre calleeFr up env hsim hpre hfunc hwf hreg
      | _ => exact nomatch hwf
  | _ => exact nomatch hwf


end

end LeanQbe.T.Frontend.MiniRustSpec
