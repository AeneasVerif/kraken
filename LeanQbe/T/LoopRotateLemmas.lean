module

public import LeanQbe.T.LoopRotate
import LeanQbe.T.LoopRotateLemmas0
import LeanQbe.T.OptUtilLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.PassEnvKit
import LeanQbe.T.PassFlatKit
public import LeanQbe.T.Module

/-! # Correctness Proofs for `LeanQbe.T.LoopRotate`
Proves `*_wf`, `*_spec` / `Func.loopRotate_correct`, and `*_callsOk` for `LoopRotate`
(`rewriteRot_*`, `Func.loopRotateWithPlan_*`, `Func.loopRotate_*`, `Fn.loopRotate_*`), building on
the `flatExpr`/`hdrPeel`/`hdrEmit` helper lemmas in `LeanQbe.T.LoopRotateLemmas0`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

open PassFlatKit (DiagCtx OptDeadCtx SomeValCtx)

namespace RotImpl

open LoopRotate

private theorem wf_group_lhs {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {sig : List (List Ty)}
    {b₁ : Tup L₁ sig → Blocks V₁ L₁ rs sig} {k₁ : Tup L₁ sig → Expr V₁ L₁ rs}
    {e₂ : Expr V₂ L₂ rs} (h : Wf G D (.group (sig := sig) b₁ k₁) e₂) :
    ∃ b₂ k₂, e₂ = .group b₂ k₂ ∧
      (∀ Js₁ Js₂, WfB G (Tup.zip Js₁ Js₂ ++ D) (b₁ Js₁) (b₂ Js₂)) ∧
      (∀ Js₁ Js₂, Wf G (Tup.zip Js₁ Js₂ ++ D) (k₁ Js₁) (k₂ Js₂)) := by
  cases h with | group hb hk => exact ⟨_, _, rfl, hb, hk⟩

private theorem groupRotJoin_wf_case (allowHdr dir : Bool) (hdr : HdrPlan)
    (contMasks : List (List Bool)) (exitMode : ExitMode) (joinMask : List Bool)
    (joinP contP exitP entryP : RotPlan)
    (ih_join : ∀ {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty} {G' : Ctx V₁ V₂}
      {D' : Ctx L₁ L₂} {G : Ctx (OptArg V₁) (OptArg V₂)}
      {D : Ctx (RotL V₁ L₁ rs) (RotL V₂ L₂ rs)} {e₁ : Expr (OptArg V₁) (RotL V₁ L₁ rs) rs}
      {e₂ : Expr (OptArg V₂) (RotL V₂ L₂ rs) rs}, OptWfRel G' G → RotLRel G' D' D →
      Wf G D e₁ e₂ →
      Wf G' D' (rewriteRotWith allowHdr joinP e₁) (rewriteRotWith allowHdr joinP e₂))
    (ih_cont : ∀ (allow' : Bool) {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
      {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂} {G : Ctx (OptArg V₁) (OptArg V₂)}
      {D : Ctx (RotL V₁ L₁ rs) (RotL V₂ L₂ rs)} {e₁ : Expr (OptArg V₁) (RotL V₁ L₁ rs) rs}
      {e₂ : Expr (OptArg V₂) (RotL V₂ L₂ rs) rs}, OptWfRel G' G → RotLRel G' D' D →
      Wf G D e₁ e₂ → Wf G' D' (rewriteRotWith allow' contP e₁) (rewriteRotWith allow' contP e₂))
    (ih_exit : ∀ {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty} {G' : Ctx V₁ V₂}
      {D' : Ctx L₁ L₂} {G : Ctx (OptArg V₁) (OptArg V₂)}
      {D : Ctx (RotL V₁ L₁ rs) (RotL V₂ L₂ rs)} {e₁ : Expr (OptArg V₁) (RotL V₁ L₁ rs) rs}
      {e₂ : Expr (OptArg V₂) (RotL V₂ L₂ rs) rs}, OptWfRel G' G → RotLRel G' D' D →
      Wf G D e₁ e₂ →
      Wf G' D' (rewriteRotWith allowHdr exitP e₁) (rewriteRotWith allowHdr exitP e₂))
    (ih_entry : ∀ {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty} {G' : Ctx V₁ V₂}
      {D' : Ctx L₁ L₂} {G : Ctx (OptArg V₁) (OptArg V₂)}
      {D : Ctx (RotL V₁ L₁ rs) (RotL V₂ L₂ rs)} {e₁ : Expr (OptArg V₁) (RotL V₁ L₁ rs) rs}
      {e₂ : Expr (OptArg V₂) (RotL V₂ L₂ rs) rs}, OptWfRel G' G → RotLRel G' D' D →
      Wf G D e₁ e₂ →
      Wf G' D' (rewriteRotWith allowHdr entryP e₁) (rewriteRotWith allowHdr entryP e₂))
    {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty} {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂}
    {G : Ctx (OptArg V₁) (OptArg V₂)} {D : Ctx (RotL V₁ L₁ rs) (RotL V₂ L₂ rs)}
    {e₁ : Expr (OptArg V₁) (RotL V₁ L₁ rs) rs} {e₂ : Expr (OptArg V₂) (RotL V₂ L₂ rs) rs}
    (hG : OptWfRel G' G) (hD : RotLRel G' D' D) (hwf : Wf G D e₁ e₂) :
    Wf G' D' (rewriteRotWith allowHdr (.groupRotJoin dir hdr contMasks exitMode joinMask joinP
      contP exitP entryP) e₁) (rewriteRotWith allowHdr (.groupRotJoin dir hdr contMasks exitMode
      joinMask joinP contP exitP entryP) e₂) := by
  cases hwf with
  | @group _ _ sig bs₁ bs₂ k₁ k₂ hb hk =>
    cases sig with
    | nil => dsimp only [rewriteRotWith]; exact .hlt
    | cons ts sig' =>
      cases sig' with
      | cons _ _ => dsimp only [rewriteRotWith]; exact .hlt
      | nil =>
        have h0 := (hb (.dead, ()) (.dead, ())).get .here (tupAllNone ts) (tupAllNone ts)
        generalize h0_1 : (bs₁ (.dead, ())).get .here (tupAllNone ts) = e₀₁ at h0
        generalize h0_2 : (bs₂ (.dead, ())).get .here (tupAllNone ts) = e₀₂ at h0
        dsimp only [rewriteRotWith]; rw [h0_1, h0_2]
        cases h0 with
        | @group _ _ jSig _ _ _ _ _ _ =>
          cases jSig with
          | nil => exact .hlt
          | cons tsJoin jSig' =>
            cases jSig' with
            | cons _ _ => exact .hlt
            | nil =>
              refine .group (fun _ _ => WfB.cons (fun jp₁ jp₂ => ?_) .nil)
                (fun (Jj₁, ()) (Jj₂, ()) => ?_)
              · let G_j := Tup.zip jp₁ jp₂ ++ G'
                have hG'sub : ∀ q ∈ G', q ∈ G_j := fun _ h => List.mem_append_right _ h
                have hjpMem : ∀ q ∈ Tup.zip jp₁ jp₂, q ∈ G_j := fun _ h => List.mem_append_left _ h
                let xsOpt₁ := tupWiden ts joinMask (tupSplit (filterTys ts joinMask) jp₁).1
                let xsOpt₂ := tupWiden ts joinMask (tupSplit (filterTys ts joinMask) jp₂).1
                have hGx := CtxPred.append (tupWiden_optWfRel ts joinMask
                  (tupSplit_mem_left _ hjpMem)) (OptWfRel.weaken hG'sub hG)
                have hDx := CtxPred.append (exitLabels_rel ts) (RotLRel.weaken hG'sub
                  (fun _ h => h) hD)
                have hjb := (hb (.dead, ()) (.dead, ())).get .here xsOpt₁ xsOpt₂
                generalize hjb_1 : (bs₁ (.dead, ())).get .here xsOpt₁ = ej₁ at *
                generalize hjb_2 : (bs₂ (.dead, ())).get .here xsOpt₂ = ej₂ at *
                cases hjb with
                | @group _ _ sigJ jbs₁ jbs₂ _ _ hjbs _ =>
                  cases sigJ with
                  | nil => exact .hlt
                  | cons tsJoin' sigJ' =>
                    cases sigJ' with
                    | cons _ _ => exact .hlt
                    | nil =>
                      cases hdec : tysDecEq tsJoin tsJoin' with
                      | isFalse => simp [hdec]; exact .hlt
                      | isTrue heq =>
                        subst heq; simp only [tysDecEq_self_isTrue tsJoin]
                        have hGjv := OptWfRel.append_someVars hGx
                          (tupSplit (filterTys ts joinMask) jp₁).2
                          (tupSplit (filterTys ts joinMask) jp₂).2
                        have hGjv' : OptWfRel G_j _ := OptWfRel.weaken (fun _ hp => by
                          rcases List.mem_append.1 hp with h | h
                          · exact tupSplit_mem_right _ hjpMem _ h
                          · exact h) hGjv
                        refine ih_join hGjv' ?_ ((hjbs (.dead, ()) (.dead, ())).get .here _ _)
                        exact CtxPred.append (exitLabels_rel tsJoin) (RotLRel.weaken
                          (fun _ h => h) (fun _ h => List.mem_append_right _ h) hDx)
                | _ => exact .hlt
              · let D'_j := ⟨filterTys ts joinMask ++ tsJoin, Jj₁, Jj₂⟩ :: D'
                have hDjSub : ∀ q ∈ D', q ∈ D'_j := fun _ h => List.mem_cons_of_mem _ h
                have hDj := RotLRel.weaken (fun _ h => h) hDjSub hD
                let mkJoin {V L} (J : L _) (args : Tup (Arg V) ts) : RotL V L rs tsJoin :=
                  .expand fun ja => .jump J (tupAppend (tupSelectArgs ts joinMask args) ja)
                have mkJoin_rel : ∀ {G'' D''} (hG'' : ∀ q ∈ G', q ∈ G'')
                    (hD'' : ∀ q ∈ D'_j, q ∈ D'') {a₁ a₂}, TRel (ArgRel G'') a₁ a₂ →
                    RotLRelEntry G'' D'' (mkJoin Jj₁ a₁) (mkJoin Jj₂ a₂) := by
                  intro G'' D'' _ hD'' _ _ ha
                  exact .expand fun hG''' hD''' _ _ hja =>
                    .jump (hD''' _ (hD'' _ List.mem_cons_self)) (tupAppend_argRel
                      (tupSelectArgs_argRel ts joinMask (ha.argRel_weaken hG''')) hja)
                have emitLoop : ∀ {D_out : Ctx L₁ L₂}, (∀ q ∈ D'_j, q ∈ D_out) →
                    ∀ (mk₁ : L₁ (rotSig hdr contMasks ts) → Tup (Arg V₁) ts → Expr V₁ L₁ rs)
                      (mk₂ : L₂ (rotSig hdr contMasks ts) → Tup (Arg V₂) ts → Expr V₂ L₂ rs),
                    (∀ {G'' D''} J₁ J₂, (∀ q ∈ G', q ∈ G'') → (∀ q ∈ D_out, q ∈ D'') →
                      ⟨rotSig hdr contMasks ts, J₁, J₂⟩ ∈ D'' →
                      ∀ a₁ a₂, TRel (ArgRel G'') a₁ a₂ → Wf G'' D'' (mk₁ J₁ a₁) (mk₂ J₂ a₂)) →
                    Wf G' D_out
                      (if isPartialMasks hdr contMasks then
                        .group (sig := [rotSig hdr contMasks ts, ts])
                          (fun (Jr, Jh, ()) => .cons (fun rp => rewriteRotWith true contP
                            (hdrPeel dir true hdr contMasks rp (unwrapJoinBody bs₁
                              (.expandOrKeep (mk₁ Jr) Jh)
                              (someVarsToOpt (splitTail hdr contMasks rp))
                              (mkJoin Jj₁ (toArgTup (splitTail hdr contMasks rp))))))
                            (.cons (fun h => mk₁ Jr (toArgTup h)) .nil))
                          (fun (Jr, _, ()) =>
                            rewriteRotWith allowHdr entryP (k₁ (.expand (mk₁ Jr), ())))
                      else .group (sig := [rotSig hdr contMasks ts])
                          (fun (Jr, ()) => .cons (fun rp => rewriteRotWith allowHdr contP
                            (hdrPeel dir true hdr contMasks rp (unwrapJoinBody bs₁
                              (.expand (mk₁ Jr)) (someVarsToOpt (splitTail hdr contMasks rp))
                              (mkJoin Jj₁ (toArgTup (splitTail hdr contMasks rp)))))) .nil)
                          (fun (Jr, ()) =>
                            rewriteRotWith allowHdr entryP (k₁ (.expand (mk₁ Jr), ()))))
                      (if isPartialMasks hdr contMasks then
                        .group (sig := [rotSig hdr contMasks ts, ts])
                          (fun (Jr, Jh, ()) => .cons (fun rp => rewriteRotWith true contP
                            (hdrPeel dir true hdr contMasks rp (unwrapJoinBody bs₂
                              (.expandOrKeep (mk₂ Jr) Jh)
                              (someVarsToOpt (splitTail hdr contMasks rp))
                              (mkJoin Jj₂ (toArgTup (splitTail hdr contMasks rp))))))
                            (.cons (fun h => mk₂ Jr (toArgTup h)) .nil))
                          (fun (Jr, _, ()) =>
                            rewriteRotWith allowHdr entryP (k₂ (.expand (mk₂ Jr), ())))
                      else .group (sig := [rotSig hdr contMasks ts])
                          (fun (Jr, ()) => .cons (fun rp => rewriteRotWith allowHdr contP
                            (hdrPeel dir true hdr contMasks rp (unwrapJoinBody bs₂
                              (.expand (mk₂ Jr)) (someVarsToOpt (splitTail hdr contMasks rp))
                              (mkJoin Jj₂ (toArgTup (splitTail hdr contMasks rp)))))) .nil)
                          (fun (Jr, ()) =>
                            rewriteRotWith allowHdr entryP (k₂ (.expand (mk₂ Jr), ())))) := by
                  intro D_out hDxSub mk₁ mk₂ hmk
                  have hDx := RotLRel.weaken (fun _ h => h) hDxSub hDj
                  have mkK {D''} (J₁ : L₁ _) (J₂ : L₂ _) (hD'sub : ∀ q ∈ D_out, q ∈ D'')
                      (hRotMem : ⟨rotSig hdr contMasks ts, J₁, J₂⟩ ∈ D'') :
                      Wf G' D'' (rewriteRotWith allowHdr entryP (k₁ (.expand (mk₁ J₁), ())))
                        (rewriteRotWith allowHdr entryP (k₂ (.expand (mk₂ J₂), ()))) := by
                    have hDk' : RotLRel G' D''
                        (Tup.zip (as := [ts]) (.expand (mk₁ J₁), ())
                          (.expand (mk₂ J₂), ()) ++ D) := by
                      intro q hq
                      cases hq with
                      | head =>
                        exact .expand fun hG'' hD'' =>
                          hmk J₁ J₂ hG'' (fun _ h => hD'' _ (hD'sub _ h)) (hD'' _ hRotMem)
                      | tail _ hq => exact RotLRel.weaken (fun _ h => h) hD'sub hDx q hq
                    exact ih_entry hG hDk' (hk (.expand (mk₁ J₁), ()) (.expand (mk₂ J₂), ()))
                  have mkB {D''} (allow' : Bool) (j₁ : RotL V₁ L₁ rs ts) (j₂ : RotL V₂ L₂ rs ts)
                      (hD'sub : ∀ q ∈ D_out, q ∈ D'')
                      (hj : ∀ G'' (p₁ : Tup V₁ (rotSig hdr contMasks ts)) p₂, (∀ q ∈ G', q ∈ G'') →
                        (∀ q ∈ Tup.zip p₁ p₂, q ∈ G'') →
                        RotLRel G'' D'' (Tup.zip (as := [ts]) (j₁, ()) (j₂, ()) ++ D)) p₁ p₂ :
                      Wf (Tup.zip p₁ p₂ ++ G') D''
                        (rewriteRotWith allow' contP (hdrPeel dir true hdr contMasks p₁
                          (unwrapJoinBody bs₁ j₁ (someVarsToOpt (splitTail hdr contMasks p₁))
                            (mkJoin Jj₁ (toArgTup (splitTail hdr contMasks p₁))))))
                        (rewriteRotWith allow' contP (hdrPeel dir true hdr contMasks p₂
                          (unwrapJoinBody bs₂ j₂ (someVarsToOpt (splitTail hdr contMasks p₂))
                            (mkJoin Jj₂ (toArgTup (splitTail hdr contMasks p₂)))))) := by
                    let G'' := Tup.zip p₁ p₂ ++ G'
                    have hG'sub : ∀ q ∈ G', q ∈ G'' := fun _ hq => List.mem_append_right _ hq
                    have hpMem : ∀ q ∈ Tup.zip p₁ p₂, q ∈ G'' :=
                      fun _ hq => List.mem_append_left _ hq
                    have hG_opt := CtxPred.append
                      (OptWfRel.weaken (splitTail_mem hdr contMasks hpMem)
                        (someVarsToOpt_optWfRel _ _)) (OptWfRel.weaken hG'sub hG)
                    have hD_join := hj _ p₁ p₂ hG'sub hpMem
                    have hjl := mkJoin_rel hG'sub (fun _ h => hD'sub _ (hDxSub _ h))
                      ((toArgTup_trel _ _).argRel_weaken fun _ hp =>
                        (splitTail_mem hdr contMasks hpMem) _ hp)
                    have hub := unwrapJoinBody_wf (tsJoin := tsJoin)
                      (jl₁ := mkJoin Jj₁ (toArgTup (splitTail hdr contMasks p₁)))
                      (jl₂ := mkJoin Jj₂ (toArgTup (splitTail hdr contMasks p₂)))
                      ((hb (j₁, ()) (j₂, ())).get .here
                        (someVarsToOpt (splitTail hdr contMasks p₁))
                        (someVarsToOpt (splitTail hdr contMasks p₂)))
                    obtain ⟨_, hG_peel, hpeel⟩ := hdrPeel_wf dir true hdr contMasks hpMem hG_opt hub
                    exact ih_cont allow' hG_peel (CtxPred.cons hjl hD_join) hpeel
                  cases isPartialMasks hdr contMasks with
                  | false =>
                    simp only [Bool.false_eq_true, ite_false]
                    exact .group (fun (J₁, ()) (J₂, ()) => WfB.cons (fun p₁ p₂ => mkB allowHdr _ _
                      (fun _ h => List.mem_cons_of_mem _ h) (fun _ _ _ hG' _ q hq => by
                        have hsub : ∀ q ∈ D_out, q ∈ ⟨rotSig hdr contMasks ts, J₁, J₂⟩ :: D_out :=
                          fun _ h => List.mem_cons_of_mem _ h
                        rcases List.mem_cons.1 hq with rfl | hq
                        · exact .expand fun hG'' hD'' => hmk J₁ J₂ (fun _ h => hG'' _ (hG' _ h))
                            (fun _ h => hD'' _ (hsub _ h)) (hD'' _ List.mem_cons_self)
                        · exact RotLRel.weaken hG' hsub hDx q hq) p₁ p₂) .nil)
                      (fun (J₁, ()) (J₂, ()) =>
                        mkK J₁ J₂ (fun _ h => List.mem_cons_of_mem _ h) List.mem_cons_self)
                  | true =>
                    simp only [ite_true]
                    let hsub {J₁ : L₁ (rotSig hdr contMasks ts)} {J₂ : L₂ (rotSig hdr contMasks ts)}
                        {H₁ : L₁ ts} {H₂ : L₂ ts} : ∀ q ∈ D_out,
                        q ∈ ⟨rotSig hdr contMasks ts, J₁, J₂⟩ :: ⟨ts, H₁, H₂⟩ :: D_out :=
                      fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
                    exact .group (fun (J₁, H₁, ()) (J₂, H₂, ()) => WfB.cons
                      (fun p₁ p₂ => mkB true _ _
                        hsub (fun _ _ _ hG' _ q hq => by
                          rcases List.mem_cons.1 hq with rfl | hq
                          · exact .expandOrKeep (List.mem_cons_of_mem _ List.mem_cons_self)
                              fun hG'' hD'' => hmk J₁ J₂ (fun _ h => hG'' _ (hG' _ h))
                                (fun _ h => hD'' _ (hsub _ h)) (hD'' _ List.mem_cons_self)
                          · exact RotLRel.weaken hG' hsub hDx q hq) p₁ p₂)
                      (WfB.cons (fun hp₁ hp₂ => hmk J₁ J₂ (fun _ h => List.mem_append_right _ h)
                        hsub List.mem_cons_self _ _ ((toArgTup_trel hp₁ hp₂).argRel_weaken
                          fun _ h => List.mem_append_left _ h)) .nil))
                      (fun (J₁, _, ()) (J₂, _, ()) => mkK J₁ J₂ hsub List.mem_cons_self)
                cases exitMode with
                | inline =>
                  let mk {V L}
                      (bs : Tup (RotL V L rs) [ts] → Blocks (OptArg V) (RotL V L rs) rs [ts])
                      (J_j : L _) (J : L _) (args : Tup (Arg V) ts) :=
                    hdrEmit (tailC := ts) (tailX := ts) dir args args hdr contMasks []
                      (unwrapJoinBody bs .dead (someArgsToOpt args) (mkJoin J_j args))
                      (fun rotArgs => .jump J rotArgs)
                      (fun ex _ => rewriteRotWith allowHdr exitP ex)
                  refine emitLoop (fun _ h => h) (mk bs₁ Jj₁) (mk bs₂ Jj₂)
                    fun _ _ hGsub hDsub hRotMem _ _ ha => ?_
                  refine hdrEmit_wf dir hdr contMasks []
                    (CtxPred.append (someArgsToOpt_optWfRel ha) (OptWfRel.weaken hGsub hG))
                    (CtxPred.cons (mkJoin_rel hGsub hDsub ha)
                      (CtxPred.append (exitLabels_rel ts) (RotLRel.weaken hGsub hDsub hDj)))
                    (unwrapJoinBody_wf ((hb (exitLabels ts) (exitLabels ts)).get .here _ _)) ha ha
                    (@fun _ _ _ _ hrot => Wf.jump hRotMem hrot)
                    (@fun _ _ _ _ hGx hDx _ _ hex _ _ _ => ih_exit hGx hDx hex)
                | wrap xsMask hMasks =>
                  refine .group (fun (Je₁, ()) (Je₂, ()) => WfB.cons (fun x₁ x₂ => ?_) .nil)
                    (fun (Je₁, ()) (Je₂, ()) => ?_)
                  · let G'' := Tup.zip x₁ x₂ ++ G'
                    have hG'sub : ∀ q ∈ G', q ∈ G'' := fun _ hq => List.mem_append_right _ hq
                    have hxMem : ∀ q ∈ Tup.zip x₁ x₂, q ∈ G'' :=
                      fun _ hq => List.mem_append_left _ hq
                    let xsOpt₁ := tupWiden ts xsMask (splitTail hdr hMasks x₁)
                    let xsOpt₂ := tupWiden ts xsMask (splitTail hdr hMasks x₂)
                    have hGx := CtxPred.append (tupWiden_optWfRel ts xsMask
                      (splitTail_mem hdr hMasks hxMem)) (OptWfRel.weaken hG'sub hG)
                    have hxd := optVarsToArgs_argRel (tupWiden_optWfRel ts xsMask
                      (splitTail_mem hdr hMasks hxMem)) (fun _ h => h)
                    have hjl := mkJoin_rel (D'' := ⟨exitSig hdr hMasks xsMask ts, Je₁, Je₂⟩ :: D'_j)
                      hG'sub (fun _ h => List.mem_cons_of_mem _ h) hxd
                    have hDex := CtxPred.cons hjl (CtxPred.append (exitLabels_rel ts)
                      (RotLRel.weaken hG'sub (fun _ h => List.mem_cons_of_mem _ h) hDj))
                    obtain ⟨_, hG_peel, hpeel⟩ := hdrPeel_wf dir false hdr hMasks hxMem hGx
                      (unwrapJoinBody_wf ((hb (exitLabels ts) (exitLabels ts)).get .here
                        xsOpt₁ xsOpt₂))
                    exact ih_exit hG_peel hDex hpeel
                  · have hDexSub : ∀ q ∈ D'_j,
                        q ∈ ⟨exitSig hdr hMasks xsMask ts, Je₁, Je₂⟩ :: D'_j :=
                      fun _ h => List.mem_cons_of_mem _ h
                    let mk {V L}
                        (bs : Tup (RotL V L rs) [ts] → Blocks (OptArg V) (RotL V L rs) rs [ts])
                        (J_j : L _) (Jx : L _) (J : L _) (args : Tup (Arg V) ts) :=
                      hdrEmit (tailC := ts) (tailX := filterTys ts xsMask) dir args
                        (tupSelectArgs ts xsMask args) hdr contMasks hMasks
                        (unwrapJoinBody bs .dead (someArgsToOpt args) (mkJoin J_j args))
                        (fun rotArgs => .jump J rotArgs) (fun _ exArgs => .jump Jx exArgs)
                    refine emitLoop hDexSub (mk bs₁ Jj₁ Je₁) (mk bs₂ Jj₂ Je₂)
                      fun _ _ hGsub hDsub hRotMem _ _ ha => ?_
                    refine hdrEmit_wf dir hdr contMasks hMasks
                      (CtxPred.append (someArgsToOpt_optWfRel ha) (OptWfRel.weaken hGsub hG))
                      (CtxPred.cons (mkJoin_rel hGsub (fun _ h => hDsub _ (hDexSub _ h)) ha)
                        (CtxPred.append (exitLabels_rel ts)
                          (RotLRel.weaken hGsub (fun _ h => hDsub _ (hDexSub _ h)) hDj)))
                      (unwrapJoinBody_wf ((hb (exitLabels ts) (exitLabels ts)).get .here _ _))
                      ha (tupSelectArgs_argRel ts xsMask ha)
                      (@fun _ _ _ _ hrot => Wf.jump hRotMem hrot)
                      (@fun _ _ _ _ _ _ _ _ _ _ _ _ => Wf.jump (hDsub _ List.mem_cons_self) ‹_›)
        | _ => exact .hlt
  | _ => dsimp only [rewriteRotWith]; exact .hlt

mutual
private theorem rewriteRotWith_wf : (allowHdr : Bool) → (plan : RotPlan) →
    ∀ {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty} {G' : Ctx V₁ V₂}
      {D' : Ctx L₁ L₂} {G : Ctx (OptArg V₁) (OptArg V₂)}
      {D : Ctx (RotL V₁ L₁ rs) (RotL V₂ L₂ rs)} {e₁ : Expr (OptArg V₁) (RotL V₁ L₁ rs) rs}
      {e₂ : Expr (OptArg V₂) (RotL V₂ L₂ rs) rs}, OptWfRel G' G → RotLRel G' D' D →
      Wf G D e₁ e₂ → Wf G' D' (rewriteRotWith allowHdr plan e₁) (rewriteRotWith allowHdr plan e₂)
  | _, .leaf => fun hG hD hwf => by dsimp only [rewriteRotWith]; exact flatExpr_wf hwf hG hD
  | allowHdr, .letP p => fun hG hD hwf => by
    cases hwf with
    | let_ hop hk =>
      dsimp only [rewriteRotWith]; exact .let_ (flatOptOp_opRel hG hop) fun x₁ x₂ =>
        rewriteRotWith_wf allowHdr p (OptWfRel.append_someVars hG x₁ x₂)
          (RotLRel.weaken (fun _ hp => List.mem_append_right _ hp) (fun _ h => h) hD) (hk _ _)
    | _ => dsimp only [rewriteRotWith]; exact .hlt
  | allowHdr, .loadP p => fun hG hD hwf => by
    cases hwf with
    | roAddr sym hk =>
      dsimp only [rewriteRotWith]; exact .roAddr sym fun v₁ v₂ =>
        rewriteRotWith_wf allowHdr p (OptWfRel.cons_var hG v₁ v₂)
          (RotLRel.weaken (fun _ hp => List.mem_cons_of_mem _ hp) (fun _ h => h) hD) (hk _ _)
    | load t ha hk =>
      dsimp only [rewriteRotWith]; exact .load t (flatOptArg_argRel hG ha) fun v₁ v₂ =>
        rewriteRotWith_wf allowHdr p (OptWfRel.cons_var hG v₁ v₂)
          (RotLRel.weaken (fun _ hp => List.mem_cons_of_mem _ hp) (fun _ h => h) hD) (hk _ _)
    | _ => dsimp only [rewriteRotWith]; exact .hlt
  | allowHdr, .storeP p => fun hG hD hwf => by
    cases hwf with
    | store hv ha hk =>
      dsimp only [rewriteRotWith]; exact .store (flatOptArg_argRel hG hv)
        (flatOptArg_argRel hG ha) (rewriteRotWith_wf allowHdr p hG hD hk)
    | _ => dsimp only [rewriteRotWith]; exact .hlt
  | allowHdr, .callP p => fun hG hD hwf => by
    cases hwf with
    | call f hargs hk =>
      dsimp only [rewriteRotWith]; exact .call f (flatOptArgs_trel hG hargs) fun x₁ x₂ =>
        rewriteRotWith_wf allowHdr p (OptWfRel.append_someVars hG x₁ x₂)
          (RotLRel.weaken (fun _ hp => List.mem_append_right _ hp) (fun _ h => h) hD) (hk _ _)
    | callTable tbl hidx hargs hk =>
      dsimp only [rewriteRotWith]
      exact .callTable tbl (flatOptArg_argRel hG hidx) (flatOptArgs_trel hG hargs) fun x₁ x₂ =>
        rewriteRotWith_wf allowHdr p (OptWfRel.append_someVars hG x₁ x₂)
          (RotLRel.weaken (fun _ hp => List.mem_append_right _ hp) (fun _ h => h) hD) (hk _ _)
    | _ => dsimp only [rewriteRotWith]; exact .hlt
  | allowHdr, .jnzP tp ep => fun hG hD hwf => by
    cases hwf with
    | stackalloc size align hbody hk =>
      dsimp only [rewriteRotWith]
      exact .stackalloc size align
        (fun p₁ p₂ d₁ d₂ => rewriteRotWith_wf false tp (OptWfRel.cons_var hG p₁ p₂)
          (CtxPred.cons (.keep List.mem_cons_self) (CtxPred.nil _))
          (hbody (some (.var p₁)) (some (.var p₂)) (.keep d₁) (.keep d₂)))
        (fun x₁ x₂ => rewriteRotWith_wf allowHdr ep (OptWfRel.append_someVars hG x₁ x₂)
          (RotLRel.weaken (fun _ hp => List.mem_append_right _ hp) (fun _ h => h) hD) (hk _ _))
    | jnz hc ht he =>
      dsimp only [rewriteRotWith]; exact .jnz (flatOptArg_argRel hG hc)
        (rewriteRotWith_wf allowHdr tp hG hD ht) (rewriteRotWith_wf allowHdr ep hG hD he)
    | jump hj hargs =>
      cases allowHdr <;> (cases tp <;> cases ep <;> dsimp only [rewriteRotWith])
      all_goals first | exact .hlt | (cases CtxPred.mem hD hj with
        | keep hj' | expandOrKeep hj' _ => exact .jump hj' (flatOptArgs_trel hG hargs)
        | expand hf => exact hf (fun _ h => h) (fun _ h => h) _ _ (flatOptArgs_trel hG hargs)
        | dead => exact .hlt)
    | _ =>
      dsimp only [rewriteRotWith]
      cases allowHdr <;> first | exact .hlt | (cases tp <;> cases ep <;> exact .hlt)
  | allowHdr, .groupKeep bsP kP => fun hG hD hwf => by
    cases hwf with
    | @group _ _ sig b₁ b₂ _ _ hb hk =>
      dsimp only [rewriteRotWith]
      refine .group (fun Js₁ Js₂ => ?_) (fun Js₁ Js₂ => ?_)
      · exact rewriteKeepB_wf allowHdr bsP hG (CtxPred.append (wrapKeepLabels_rel Js₁ Js₂)
          (RotLRel.weaken (fun _ h => h) (fun _ h => List.mem_append_right _ h) hD)) (hb _ _)
      · exact rewriteRotWith_wf allowHdr kP hG (CtxPred.append (wrapKeepLabels_rel Js₁ Js₂)
          (RotLRel.weaken (fun _ h => h) (fun _ h => List.mem_append_right _ h) hD)) (hk _ _)
    | _ => dsimp only [rewriteRotWith]; exact .hlt
  | allowHdr, .groupRot dir hdr contMasks exitMode contP exitP entryP => fun hG hD hwf => by
    suffices H : ∀ {V₁ V₂ L₁ L₂ rs} {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂} {G : Ctx (OptArg V₁)
        (OptArg V₂)} {D : Ctx (RotL V₁ L₁ rs) (RotL V₂ L₂ rs)} {e₁ e₂}, OptWfRel G' G →
        RotLRel G' D' D → Wf G D e₁ e₂ → Wf G' D' (rewriteRotWith allowHdr
          (.groupRot dir hdr contMasks exitMode contP exitP entryP) e₁) (rewriteRotWith allowHdr
          (.groupRot dir hdr contMasks exitMode contP exitP entryP) e₂) from H hG hD hwf
    intro V₁ V₂ L₁ L₂ rs G' D' G D e₁ e₂ hG hD hwf
    cases hwf with
    | @group _ _ sig bs₁ bs₂ k₁ k₂ hb hk =>
      cases sig with
      | nil => dsimp only [rewriteRotWith]; exact .hlt
      | cons ts sig' =>
        cases sig' with
        | cons _ _ => dsimp only [rewriteRotWith]; exact .hlt
        | nil =>
          let rotGrp {V : Ty → Type} {L : List Ty → Type}
              (bs : Tup (RotL V L rs) [ts] → Blocks (OptArg V) (RotL V L rs) rs [ts])
              (k : Tup (RotL V L rs) [ts] → Expr (OptArg V) (RotL V L rs) rs)
              (mk : L (rotSig hdr contMasks ts) → Tup (Arg V) ts → Expr V L rs) : Expr V L rs :=
            if isPartialMasks hdr contMasks then .group (sig := [rotSig hdr contMasks ts, ts])
                (fun (J_rot, J_hdr, ()) => .cons (fun p => rewriteRotWith true contP
                  (rotBodyExpr dir hdr contMasks bs (.expandOrKeep (mk J_rot) J_hdr) p))
                  (.cons (fun h => mk J_rot (toArgTup h)) .nil))
                (fun (J_rot, _, ()) => rewriteRotWith allowHdr entryP (k (.expand (mk J_rot), ())))
            else .group (sig := [rotSig hdr contMasks ts])
                (fun (J_rot, ()) => .cons (fun p => rewriteRotWith allowHdr contP
                  (rotBodyExpr dir hdr contMasks bs (.expand (mk J_rot)) p)) .nil)
                (fun (J_rot, ()) => rewriteRotWith allowHdr entryP (k (.expand (mk J_rot), ())))
          have emitLoop : ∀ {D_out : Ctx L₁ L₂}, (∀ q ∈ D', q ∈ D_out) →
              ∀ (mk₁ : L₁ (rotSig hdr contMasks ts) → Tup (Arg V₁) ts → Expr V₁ L₁ rs)
                (mk₂ : L₂ (rotSig hdr contMasks ts) → Tup (Arg V₂) ts → Expr V₂ L₂ rs),
              (∀ {G'' D''} J₁ J₂, (∀ q ∈ G', q ∈ G'') → (∀ q ∈ D_out, q ∈ D'') →
                ⟨rotSig hdr contMasks ts, J₁, J₂⟩ ∈ D'' →
                ∀ a₁ a₂, TRel (ArgRel G'') a₁ a₂ → Wf G'' D'' (mk₁ J₁ a₁) (mk₂ J₂ a₂)) →
              Wf G' D_out (rotGrp bs₁ k₁ mk₁) (rotGrp bs₂ k₂ mk₂) := by
            intro D_out hDxSub mk₁ mk₂ hmk
            have hDx := RotLRel.weaken (fun _ h => h) hDxSub hD
            have mkK {D''} (J₁ : L₁ _) (J₂ : L₂ _) (hD'sub : ∀ q ∈ D_out, q ∈ D'')
                (hRotMem : ⟨rotSig hdr contMasks ts, J₁, J₂⟩ ∈ D'') :
                Wf G' D'' (rewriteRotWith allowHdr entryP (k₁ (.expand (mk₁ J₁), ())))
                  (rewriteRotWith allowHdr entryP (k₂ (.expand (mk₂ J₂), ()))) := by
              have hDk' : RotLRel G' D''
                  (Tup.zip (as := [ts]) (.expand (mk₁ J₁), ()) (.expand (mk₂ J₂), ()) ++ D) := by
                intro q hq
                cases hq with
                | head =>
                  exact .expand fun hG'' hD'' =>
                    hmk J₁ J₂ hG'' (fun _ h => hD'' _ (hD'sub _ h)) (hD'' _ hRotMem)
                | tail _ hq => exact RotLRel.weaken (fun _ h => h) hD'sub hDx q hq
              exact rewriteRotWith_wf allowHdr entryP hG hDk'
                (hk (.expand (mk₁ J₁), ()) (.expand (mk₂ J₂), ()))
            have mkB {D''} (allow' : Bool) (j₁ : RotL V₁ L₁ rs ts) (j₂ : RotL V₂ L₂ rs ts)
                (hj : ∀ G'' (p₁ : Tup V₁ (rotSig hdr contMasks ts)) p₂, (∀ q ∈ G', q ∈ G'') →
                  (∀ q ∈ Tup.zip p₁ p₂, q ∈ G'') →
                  RotLRel G'' D'' (Tup.zip (as := [ts]) (j₁, ()) (j₂, ()) ++ D)) p₁ p₂ :
                Wf (Tup.zip p₁ p₂ ++ G') D''
                  (rewriteRotWith allow' contP (rotBodyExpr dir hdr contMasks bs₁ j₁ p₁))
                  (rewriteRotWith allow' contP (rotBodyExpr dir hdr contMasks bs₂ j₂ p₂)) := by
              let G'' := Tup.zip p₁ p₂ ++ G'
              have hG'sub : ∀ q ∈ G', q ∈ G'' := fun _ hq => List.mem_append_right _ hq
              have hpMem : ∀ q ∈ Tup.zip p₁ p₂, q ∈ G'' := fun _ hq => List.mem_append_left _ hq
              obtain ⟨_, hG_peel, hpeel⟩ := hdrPeel_wf dir true hdr contMasks hpMem
                (CtxPred.append (OptWfRel.weaken (splitTail_mem hdr contMasks hpMem)
                  (someVarsToOpt_optWfRel _ _)) (OptWfRel.weaken hG'sub hG))
                ((hb (j₁, ()) (j₂, ())).get .here (someVarsToOpt (splitTail hdr contMasks p₁))
                  (someVarsToOpt (splitTail hdr contMasks p₂)))
              exact rewriteRotWith_wf allow' contP hG_peel (hj _ p₁ p₂ hG'sub hpMem) hpeel
            dsimp only [rotGrp]; cases isPartialMasks hdr contMasks with
            | false =>
              simp only [Bool.false_eq_true, ite_false]
              exact .group (fun (J₁, ()) (J₂, ()) => WfB.cons (fun p₁ p₂ => mkB allowHdr _ _
                (fun _ _ _ hG' _ q hq => by
                  have hsub : ∀ q ∈ D_out, q ∈ ⟨rotSig hdr contMasks ts, J₁, J₂⟩ :: D_out :=
                    fun _ h => List.mem_cons_of_mem _ h
                  rcases List.mem_cons.1 hq with rfl | hq
                  · exact .expand fun hG'' hD'' => hmk J₁ J₂ (fun _ h => hG'' _ (hG' _ h))
                      (fun _ h => hD'' _ (hsub _ h)) (hD'' _ List.mem_cons_self)
                  · exact RotLRel.weaken hG' hsub hDx q hq) p₁ p₂) .nil)
                (fun (J₁, ()) (J₂, ()) =>
                  mkK J₁ J₂ (fun _ h => List.mem_cons_of_mem _ h) List.mem_cons_self)
            | true =>
              simp only [ite_true]
              let hsub {J₁ : L₁ (rotSig hdr contMasks ts)} {J₂ : L₂ (rotSig hdr contMasks ts)}
                  {H₁ : L₁ ts} {H₂ : L₂ ts} : ∀ q ∈ D_out,
                  q ∈ ⟨rotSig hdr contMasks ts, J₁, J₂⟩ :: ⟨ts, H₁, H₂⟩ :: D_out :=
                fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
              exact .group (fun (J₁, H₁, ()) (J₂, H₂, ()) => WfB.cons (fun p₁ p₂ => mkB true _ _
                (fun _ _ _ hG' _ q hq => by
                  rcases List.mem_cons.1 hq with rfl | hq
                  · exact .expandOrKeep (List.mem_cons_of_mem _ List.mem_cons_self)
                      fun hG'' hD'' => hmk J₁ J₂ (fun _ h => hG'' _ (hG' _ h))
                        (fun _ h => hD'' _ (hsub _ h)) (hD'' _ List.mem_cons_self)
                  · exact RotLRel.weaken hG' hsub hDx q hq) p₁ p₂)
                (WfB.cons (fun hp₁ hp₂ => hmk J₁ J₂ (fun _ h => List.mem_append_right _ h) hsub
                  List.mem_cons_self _ _ ((toArgTup_trel hp₁ hp₂).argRel_weaken fun _ h =>
                    List.mem_append_left _ h)) .nil))
                (fun (J₁, _, ()) (J₂, _, ()) => mkK J₁ J₂ hsub List.mem_cons_self)
          cases exitMode with
          | inline =>
            dsimp only [rewriteRotWith]
            let mk {V L} (bs : Tup (RotL V L rs) [ts] → Blocks (OptArg V) (RotL V L rs) rs [ts])
                (J : L _) (args : Tup (Arg V) ts) := hdrEmit (tailC := ts) (tailX := ts) dir args
              args hdr contMasks [] ((bs (exitLabels ts)).get .here (someArgsToOpt args))
              (fun rotArgs => .jump J rotArgs) (fun ex _ => rewriteRotWith allowHdr exitP ex)
            refine emitLoop (fun _ h => h) (mk bs₁) (mk bs₂) fun _ _ hGsub hDsub hRotMem _ _ ha =>
              hdrEmit_wf dir hdr contMasks [] (CtxPred.append (someArgsToOpt_optWfRel ha)
                (OptWfRel.weaken hGsub hG)) (CtxPred.append (exitLabels_rel ts) (RotLRel.weaken
                hGsub hDsub hD)) ((hb (exitLabels ts) (exitLabels ts)).get .here _ _) ha ha
                (@fun _ _ _ _ hrot => Wf.jump hRotMem hrot)
                (@fun _ _ _ _ hGx hDx _ _ hex _ _ _ => rewriteRotWith_wf allowHdr exitP hGx hDx hex)
          | wrap xsMask hMasks =>
            dsimp only [rewriteRotWith]
            refine .group (fun (J_exit₁, ()) (J_exit₂, ()) => WfB.cons (fun x₁ x₂ => ?_) .nil)
              (fun (J_exit₁, ()) (J_exit₂, ()) => ?_)
            · let G'' := Tup.zip x₁ x₂ ++ G'
              have hG'sub : ∀ q ∈ G', q ∈ G'' := fun _ hq => List.mem_append_right _ hq
              have hxMem : ∀ q ∈ Tup.zip x₁ x₂, q ∈ G'' := fun _ hq => List.mem_append_left _ hq
              obtain ⟨_, hG_peel, hpeel⟩ := hdrPeel_wf dir false hdr hMasks hxMem (CtxPred.append
                (tupWiden_optWfRel ts xsMask (splitTail_mem hdr hMasks hxMem)) (OptWfRel.weaken
                hG'sub hG)) ((hb (exitLabels ts) (exitLabels ts)).get .here (tupWiden ts xsMask
                (splitTail hdr hMasks x₁)) (tupWiden ts xsMask (splitTail hdr hMasks x₂)))
              exact rewriteRotWith_wf allowHdr exitP hG_peel (CtxPred.append (exitLabels_rel ts)
                (RotLRel.weaken hG'sub (fun _ hq => List.mem_append_right _ hq) hD)) hpeel
            · have hDexSub :
                  ∀ q ∈ D', q ∈ ⟨exitSig hdr hMasks xsMask ts, J_exit₁, J_exit₂⟩ :: D' :=
                fun _ hq => List.mem_cons_of_mem _ hq
              let mk {V L} (bs : Tup (RotL V L rs) [ts] → Blocks (OptArg V) (RotL V L rs) rs [ts])
                  (Jx : L _) (J : L _) (args : Tup (Arg V) ts) := hdrEmit (tailC := ts)
                (tailX := filterTys ts xsMask) dir args (tupSelectArgs ts xsMask args) hdr
                contMasks hMasks ((bs (exitLabels ts)).get .here (someArgsToOpt args))
                (fun rotArgs => .jump J rotArgs) (fun _ exArgs => .jump Jx exArgs)
              refine emitLoop hDexSub (mk bs₁ J_exit₁) (mk bs₂ J_exit₂) fun _ _ hGsub hDsub
                  hRotMem _ _ ha => hdrEmit_wf dir hdr contMasks hMasks (CtxPred.append
                  (someArgsToOpt_optWfRel ha) (OptWfRel.weaken hGsub hG)) (CtxPred.append
                  (exitLabels_rel ts) (RotLRel.weaken hGsub (fun _ h => hDsub _ (hDexSub _ h)) hD))
                ((hb (exitLabels ts) (exitLabels ts)).get .here _ _) ha (tupSelectArgs_argRel ts
                xsMask ha) (@fun _ _ _ _ hrot => Wf.jump hRotMem hrot)
                (@fun _ _ _ _ _ _ _ _ _ _ _ hex => Wf.jump (hDsub _ List.mem_cons_self) hex)
    | _ => dsimp only [rewriteRotWith]; exact .hlt
  | allowHdr, .groupRotJoin dir hdr contMasks exitMode joinMask joinP contP exitP entryP =>
    fun hG hD hwf => groupRotJoin_wf_case allowHdr dir hdr contMasks exitMode joinMask joinP
      contP exitP entryP (rewriteRotWith_wf allowHdr joinP) (fun a => rewriteRotWith_wf a contP)
      (rewriteRotWith_wf allowHdr exitP) (rewriteRotWith_wf allowHdr entryP) hG hD hwf
where
  rewriteKeepB_wf : (allowHdr : Bool) → (ps : List RotPlan) →
      ∀ {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty} {G' : Ctx V₁ V₂}
        {D' : Ctx L₁ L₂} {G : Ctx (OptArg V₁) (OptArg V₂)}
        {D : Ctx (RotL V₁ L₁ rs) (RotL V₂ L₂ rs)} {sig : List (List Ty)}
        {bs₁ : Blocks (OptArg V₁) (RotL V₁ L₁ rs) rs sig}
        {bs₂ : Blocks (OptArg V₂) (RotL V₂ L₂ rs) rs sig}, OptWfRel G' G → RotLRel G' D' D →
        WfB G D bs₁ bs₂ → WfB G' D' (rewriteRotWith.rewriteKeepB allowHdr ps bs₁)
          (rewriteRotWith.rewriteKeepB allowHdr ps bs₂)
    | allowHdr, [] => fun hG hD hbs => by
      cases hbs with
      | nil => dsimp only [rewriteRotWith.rewriteKeepB, flatExpr.flatBlocks]; exact .nil
      | cons hb hbs' =>
        dsimp only [rewriteRotWith.rewriteKeepB, flatExpr.flatBlocks]
        refine .cons (fun xs₁ xs₂ => ?_) (rewriteKeepB_wf allowHdr [] hG hD hbs')
        exact flatExpr_wf (hb (someVarsToOpt xs₁) (someVarsToOpt xs₂))
          (OptWfRel.append_someVars hG xs₁ xs₂)
          (RotLRel.weaken (fun _ hp => List.mem_append_right _ hp) (fun _ h => h) hD)
    | allowHdr, p :: ps => fun hG hD hbs => by
      cases hbs with
      | nil => dsimp only [rewriteRotWith.rewriteKeepB]; exact .nil
      | cons hb hbs' =>
        dsimp only [rewriteRotWith.rewriteKeepB]
        refine .cons (fun xs₁ xs₂ => ?_) (rewriteKeepB_wf allowHdr ps hG hD hbs')
        exact rewriteRotWith_wf allowHdr p (OptWfRel.append_someVars hG xs₁ xs₂)
          (RotLRel.weaken (fun _ hp => List.mem_append_right _ hp) (fun _ h => h) hD)
          (hb (someVarsToOpt xs₁) (someVarsToOpt xs₂))
end

private theorem rewriteRot_wf (plan : RotPlan) {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type}
    {rs : List Ty} {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂} {G : Ctx (OptArg V₁) (OptArg V₂)}
    {D : Ctx (RotL V₁ L₁ rs) (RotL V₂ L₂ rs)} {e₁ : Expr (OptArg V₁) (RotL V₁ L₁ rs) rs}
    {e₂ : Expr (OptArg V₂) (RotL V₂ L₂ rs) rs} (hG : OptWfRel G' G) (hD : RotLRel G' D' D)
    (hwf : Wf G D e₁ e₂) : Wf G' D' (rewriteRot plan e₁) (rewriteRot plan e₂) :=
  rewriteRotWith_wf false plan hG hD hwf

/-! ## `rewriteRot_wp` -/

private abbrev RotWpOk (allowP : Bool) (p : RotPlan) : Prop :=
  ∀ {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {Gk : Ctx K (OptArg Val)}
    {Gk_diag : Ctx K K} {Dk : Ctx BoolL (RotL Val Cont rs)} {Dk_diag : Ctx BoolL BoolL}
    {G : Ctx (OptArg Val) Val} {D : Ctx (RotL Val Cont rs) Cont} {ek : Expr K BoolL rs}
    {e₁ : Expr (OptArg Val) (RotL Val Cont rs) rs} {e₂ : Expr Val Cont rs} {nv : Nat}
    {s : Trie Unit}, Wf Gk Dk ek e₁ → Wf Gk_diag Dk_diag ek ek → Wf G D e₁ e₂ →
    validateRotPlanWith allowP p ek nv = some s → NoneDeadOpt s Gk → SomeValEq G →
    DiagK Gk_diag → ValidDk Dk → RotWpD Γ Q X D → ∀ m, wp Γ Q X e₂ m →
    wp Γ Q X (rewriteRotWith allowP p e₁) m

private theorem groupRotJoin_wp_case (allowHdr dir : Bool) (hdr : HdrPlan)
    (contMasks : List (List Bool)) (exitMode : ExitMode) (joinMask : List Bool)
    (joinP contP exitP entryP : RotPlan)
    (ih_join : RotWpOk allowHdr joinP) (ih_cont : ∀ allow', RotWpOk allow' contP)
    (ih_exit : RotWpOk allowHdr exitP) (ih_entry : RotWpOk allowHdr entryP)
    {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {Gk : Ctx K (OptArg Val)}
    {Gk_diag : Ctx K K} {Dk : Ctx BoolL (RotL Val Cont rs)} {Dk_diag : Ctx BoolL BoolL}
    {G : Ctx (OptArg Val) Val} {D : Ctx (RotL Val Cont rs) Cont} {ek : Expr K BoolL rs}
    {e₁ : Expr (OptArg Val) (RotL Val Cont rs) rs} {e₂ : Expr Val Cont rs} {nv : Nat}
    {s : Trie Unit} (hwk : Wf Gk Dk ek e₁) (hwk_diag : Wf Gk_diag Dk_diag ek ek)
    (hwf : Wf G D e₁ e₂)
    (hval : validateRotPlanWith allowHdr (.groupRotJoin dir hdr contMasks exitMode joinMask joinP
      contP exitP entryP) ek nv = some s)
    (hnd : NoneDeadOpt s Gk) (hG : SomeValEq G) (hdiag : DiagK Gk_diag) (hDk : ValidDk Dk)
    (hD : RotWpD Γ Q X D) (m : Mem 64) (hw2 : wp Γ Q X e₂ m) :
    wp Γ Q X (rewriteRotWith allowHdr (.groupRotJoin dir hdr contMasks exitMode joinMask joinP
      contP exitP entryP) e₁) m := by
  cases hwf with
  | @group _ _ sig b₁ b₂ k₁ k₂ hb hk =>
    cases sig with
    | nil => cases hwk <;> (dsimp only [validateRotPlanWith] at hval; cases hval)
    | cons ts sig' =>
      cases sig' with
      | cons _ _ => cases hwk <;> (dsimp only [validateRotPlanWith] at hval; cases hval)
      | nil =>
        rcases hwk.rhs_group with ⟨bk, kk, rfl, hbk, hkk⟩
        rcases hwk_diag.group_inv with ⟨hbkd, hkkd⟩
        let xsLvls := Tup.levels ts nv
        let nv0 := nv + ts.length
        dsimp only [validateRotPlanWith] at hval
        cases hbt : (bk (true, ())).get .here xsLvls with
        | let_ | roAddr | load | store | call | callTable | stackalloc | jnz | jump | ret
        | exit | hlt =>
          rw [show (bk (true, ())).get .here (Tup.levels ts nv) = _ from hbt] at hval; simp at hval
        | @group sigT joinBsT hdrBodyT =>
          rw [show (bk (true, ())).get .here (Tup.levels ts nv) = _ from hbt] at hval
          cases sigT with
          | nil => simp at hval
          | cons tsJoin sigT' =>
            cases sigT' with
            | cons _ _ => simp at hval
            | nil =>
              cases hbf : (bk (false, ())).get .here xsLvls with
              | let_ | roAddr | load | store | call | callTable | stackalloc | jnz | jump | ret
              | exit
              | hlt =>
                rw [show (bk (false, ())).get .here (Tup.levels ts nv) = _ from hbf] at hval
                simp at hval
              | @group sigF joinBsF hdrBodyF =>
                rw [show (bk (false, ())).get .here (Tup.levels ts nv) = _ from hbf] at hval
                cases sigF with
                | nil => simp at hval
                | cons tsJoin' sigF' =>
                  cases sigF' with
                  | cons _ _ => simp at hval
                  | nil =>
                    cases hdec : tysDecEq tsJoin tsJoin' with
                    | isFalse => simp [hdec] at hval
                    | isTrue heq =>
                      subst heq; simp only [tysDecEq_self_isTrue tsJoin] at hval
                      rcases Option.bind_eq_some_iff.1 hval with ⟨sj, hvJ, hval⟩
                      cases hchkJ : checkDeadMask nv sj ts joinMask with
                      | false => simp [hchkJ] at hval
                      | true =>
                        simp only [hchkJ, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hval
                        rcases Option.bind_eq_some_iff.1 hval with
                          ⟨⟨shF, armTF, armEF, _⟩, hvF, hval⟩
                        rcases Option.bind_eq_some_iff.1 hval with ⟨⟨armT, armE⟩, hpT, hval⟩
                        rcases Option.bind_eq_some_iff.1 hval with ⟨sc, hvC, hval⟩
                        rcases Option.bind_eq_some_iff.1 hval with ⟨sx, hvX, hval⟩
                        rcases Option.bind_eq_some_iff.1 hval with ⟨se, hvE, hval⟩
                        cases hchkC : checkDeadStepMasks (nv + ts.length) sc hdr contMasks with
                        | false => simp [hchkC] at hval
                        | true =>
                          simp only [hchkC, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hval
                          have hdt := (hbkd (true, ()) (true, ())).get .here xsLvls xsLvls
                          rw [hbt] at hdt
                          have hdf := (hbkd (false, ()) (false, ())).get .here xsLvls xsLvls
                          rw [hbf] at hdf
                          cases hdt with | @group _ _ _ _ _ _ _ _ hkdT =>
                          cases hdf with | @group _ _ _ _ _ _ _ hjdF hkdF =>
                          have hDiagT := hkdT (true, ()) (true, ())
                          have hDiagF := hkdF (true, ()) (true, ())
                          have hDiagJ := hjdF (false, ()) (false, ())
                          have hwk0 :=
                            (hbk (false, ()) (.dead, ())).get .here xsLvls (tupAllNone ts)
                          rw [hbf] at hwk0
                          obtain ⟨_, _, he10, _, _⟩ := wf_group_lhs hwk0
                          have mkNds (heq : trieUnion shF
                              (trieUnion sj (trieUnion sc (trieUnion sx se))) = s) :
                              NoneDeadOpt shF Gk ∧ NoneDeadOpt sj Gk ∧ NoneDeadOpt sc Gk ∧
                                NoneDeadOpt sx Gk ∧ NoneDeadOpt se Gk := by
                            subst heq; let ul := TrieSub.union_left; let ur := TrieSub.union_right
                            exact ⟨NoneDeadOpt.sub (ul _ _) hnd,
                              NoneDeadOpt.sub ((ul _ _).trans (ur _ _)) hnd,
                              NoneDeadOpt.sub (((ul _ _).trans (ur _ _)).trans (ur _ _)) hnd,
                              NoneDeadOpt.sub ((((ul _ _).trans (ur _ _)).trans (ur _ _)).trans
                                (ur _ _)) hnd,
                              NoneDeadOpt.sub ((((ur _ _).trans (ur _ _)).trans (ur _ _)).trans
                                (ur _ _)) hnd⟩
                          dsimp only [rewriteRotWith]; rw [he10]; simp only [wp]
                          intro (J_join, ()) hcl_join; simp only [Closed, and_true] at hcl_join
                          let J_join_src (xs : Tup Val ts) : Cont tsJoin :=
                            fun jvs m' => J_join (tupAppend (tupSelectVals ts joinMask xs) jvs) m'
                          let mkJoinLbl (args : Tup (Arg Val) ts) : RotL Val Cont rs tsJoin :=
                            .expand fun ja =>
                              .jump J_join (tupAppend (tupSelectArgs ts joinMask args) ja)
                          have mkJoinWpD (xs : Tup Val ts) (xsArgs : Tup (Arg Val) ts)
                              (heqJ : vals (tupSelectArgs ts joinMask xsArgs) =
                                tupSelectVals ts joinMask xs) (j₁ : RotL Val Cont rs ts)
                              (J_src : Cont ts) (hDR : RotWpD Γ Q X
                                (Tup.zip (as := [ts]) (j₁, ()) (J_src, ()) ++ D)) :
                              RotWpD Γ Q X
                                (Tup.zip (as := [tsJoin]) (mkJoinLbl xsArgs, ())
                                  (J_join_src xs, ()) ++
                                  Tup.zip (as := [ts]) (j₁, ()) (J_src, ()) ++ D) := by
                            intro p hp
                            cases hp with
                            | head =>
                              intro jArgs m' hjm
                              dsimp only [wp]
                              rw [vals_tupAppend, heqJ]; exact hjm
                            | tail _ hp' => exact hDR p hp'
                          have mkClosedJoin (hnd_sj : NoneDeadOpt sj Gk) (xs : Tup Val ts)
                              (J_loop_src : Cont ts)
                              {jbs₂ : Tup Cont [tsJoin] → Blocks Val Cont rs [tsJoin]}
                              {hb₂ : Tup Cont [tsJoin] → Expr Val Cont rs}
                              (he2_g : (b₂ (J_loop_src, ())).get .here xs = .group jbs₂ hb₂) :
                              Closed Γ Q X (jbs₂ (J_join_src xs, ())) (J_join_src xs, ()) := by
                            let xsLive := tupSelectVals ts joinMask xs
                            let xsOpt := tupWiden ts joinMask xsLive
                            have hwk_x := (hbk (false, ()) (.dead, ())).get .here xsLvls xsOpt
                            rw [hbf] at hwk_x
                            obtain ⟨jbs₁_x, hk₁_x, he1_x, hjbsk, _⟩ := wf_group_lhs hwk_x
                            have hwf_x := (hb (.dead, ()) (J_loop_src, ())).get .here xsOpt xs
                            rw [he1_x, he2_g] at hwf_x
                            cases hwf_x with
                            | @group _ _ _ _ _ _ _ hjbs_x _ =>
                              rw [closed_iff]; intro _ i jvs m' hw_j
                              cases i with
                              | there i => exact nomatch i
                              | here =>
                                have hcl_j := hcl_join (tupAppend xsLive jvs) m'
                                rw [tupSplit_tupAppend] at hcl_j
                                rw [he1_x] at hcl_j
                                simp only [tysDecEq_self_isTrue tsJoin] at hcl_j
                                apply hcl_j
                                exact ih_join ((hjbsk (false, ()) (.dead, ())).get .here _ _)
                                  (hDiagJ.get .here _ _)
                                  ((hjbs_x (.dead, ()) (J_join_src xs, ())).get .here _ jvs) hvJ
                                  (NoneDeadOpt.append_someVars
                                    (checkDeadMask_noneDeadOpt ts joinMask hchkJ _ hnd_sj) _ jvs)
                                  (SomeValEq.append_someVars
                                    (SomeValEq.append_tupWiden_tupSelectVals
                                      hG ts joinMask rfl) jvs)
                                  (DiagCtx.append (DiagCtx.zip_self _)
                                    (DiagCtx.append (DiagCtx.zip_self xsLvls) hdiag))
                                  (CtxPred.cons (fun h => by cases h)
                                    (CtxPred.cons (fun h => by cases h) hDk))
                                  (CtxPred.cons trivial (CtxPred.cons trivial hD)) m' hw_j
                          let rotPost (J_rot : Cont (rotSig hdr contMasks ts)) jLbl : Prop :=
                            ∀ p m', wp Γ Q X (rewriteRotWith (if isPartialMasks hdr contMasks then
                              true else allowHdr) contP (hdrPeel dir true hdr contMasks p
                                (unwrapJoinBody b₁ jLbl (someVarsToOpt (splitTail hdr contMasks p))
                                  (mkJoinLbl (toArgTup (splitTail hdr contMasks p)))))) m' →
                              J_rot p m'
                          let mkJSrc (mkFn : Cont (rotSig hdr contMasks ts) → Tup (Arg Val) ts →
                              Expr Val Cont rs) (J_rot : Cont (rotSig hdr contMasks ts)) :
                              Cont ts :=
                            fun vs m₀ => ∀ args, vals args = vs → wp Γ Q X (mkFn J_rot args) m₀
                          have finishGroup (mkFn : Cont (rotSig hdr contMasks ts) →
                                Tup (Arg Val) ts → Expr Val Cont rs)
                              (hnd_se : NoneDeadOpt se Gk)
                              (mkClSrc : ∀ J_rot jLbl,
                                ValidDk (Tup.zip (as := [ts]) (true, ()) (jLbl, ()) ++ Dk) →
                                RotWpD Γ Q X (Tup.zip (as := [ts]) (jLbl, ())
                                  (mkJSrc mkFn J_rot, ()) ++ D) →
                                rotPost J_rot jLbl →
                                Closed Γ Q X (b₂ (mkJSrc mkFn J_rot, ()))
                                  (mkJSrc mkFn J_rot, ())) :
                              wp Γ Q X (if isPartialMasks hdr contMasks then
                                  Expr.group (sig := [rotSig hdr contMasks ts, ts])
                                    (fun (Jr, Jh, ()) => .cons (fun p => rewriteRotWith true contP
                                      (hdrPeel dir true hdr contMasks p (unwrapJoinBody b₁
                                        (.expandOrKeep (mkFn Jr) Jh)
                                        (someVarsToOpt (splitTail hdr contMasks p))
                                        (mkJoinLbl (toArgTup (splitTail hdr contMasks p))))))
                                      (.cons (fun h => mkFn Jr (toArgTup h)) .nil))
                                    (fun (Jr, _, ()) =>
                                      rewriteRotWith allowHdr entryP (k₁ (.expand (mkFn Jr), ())))
                                else Expr.group (sig := [rotSig hdr contMasks ts])
                                    (fun (Jr, ()) => .cons (fun p => rewriteRotWith allowHdr contP
                                      (hdrPeel dir true hdr contMasks p (unwrapJoinBody b₁
                                        (.expand (mkFn Jr))
                                        (someVarsToOpt (splitTail hdr contMasks p))
                                        (mkJoinLbl (toArgTup (splitTail hdr contMasks p)))))) .nil)
                                    (fun (Jr, ()) =>
                                      rewriteRotWith allowHdr entryP
                                        (k₁ (.expand (mkFn Jr), ())))) m := by
                            have mkDk (jLbl : RotL Val Cont rs ts)
                                (hlive : rotLIsLive jLbl = true) :
                                ValidDk (Tup.zip (as := [ts]) (true, ()) (jLbl, ()) ++ Dk) :=
                              fun p hp ht => by
                                cases hp with
                                | head => exact hlive
                                | tail _ hp' => exact hDk p hp' ht
                            have mkDT (J_rot : Cont (rotSig hdr contMasks ts)) :
                                RotWpD Γ Q X (Tup.zip (as := [ts]) (.expand (mkFn J_rot), ())
                                  (mkJSrc mkFn J_rot, ()) ++ D) := fun p hp => by
                              cases hp with
                              | head => exact fun _ _ hj => hj _ rfl
                              | tail _ hp' => exact hD p hp'
                            have mkE (J_rot : Cont (rotSig hdr contMasks ts))
                                (jLbl : RotL Val Cont rs ts)
                                (hDC : RotWpD Γ Q X (Tup.zip (as := [ts]) (jLbl, ())
                                  (mkJSrc mkFn J_rot, ()) ++ D))
                                (hDkT : ValidDk (Tup.zip (as := [ts]) (true, ()) (jLbl, ()) ++ Dk))
                                (hcl : rotPost J_rot jLbl) :=
                              ih_entry (hkk _ _) (hkkd _ _)
                                (hk (.expand (mkFn J_rot), ()) (mkJSrc mkFn J_rot, ())) hvE
                                hnd_se hG hdiag (mkDk _ rfl) (mkDT J_rot) m
                                (hw2 _ (mkClSrc J_rot _ hDkT hDC hcl))
                            cases hpart : isPartialMasks hdr contMasks <;>
                              simp only [Bool.false_eq_true, ↓reduceIte, wp]
                            · intro (Jr, ()) hcl_rot; simp only [Closed, and_true] at hcl_rot
                              exact mkE Jr (.expand (mkFn Jr)) (mkDT Jr) (mkDk _ rfl)
                                fun p m' hp => hcl_rot p m' (by simpa [hpart] using hp)
                            · intro (Jr, Jh, ()) hcl_both; simp only [Closed, and_true] at hcl_both
                              refine mkE Jr (.expandOrKeep (mkFn Jr) Jh) (fun p hp => by
                                cases hp with
                                | head =>
                                  exact ⟨fun _ _ hj => hj _ rfl, fun _ _ hj =>
                                    hcl_both.2 _ _ (hj (toArgTup _) (toArgTup_vals _))⟩
                                | tail _ hp' => exact hD p hp') (mkDk _ rfl)
                                fun p m' hp => hcl_both.1 p m' (by simpa [hpart] using hp)
                          have rotBack (J_rot : Cont (rotSig hdr contMasks ts)) jLbl
                              (J_src : Cont ts) (hnd_sj : NoneDeadOpt sj Gk)
                              (hDkT : ValidDk (Tup.zip (as := [ts]) (true, ()) (jLbl, ()) ++ Dk))
                              (hDT : RotWpD Γ Q X
                                (Tup.zip (as := [ts]) (jLbl, ()) (J_src, ()) ++ D))
                              (hcl_rot : rotPost J_rot jLbl) (xs : Tup Val ts)
                              (hnd_sc : NoneDeadOpt sc Gk)
                              {jbs₂ : Tup Cont [tsJoin] → Blocks Val Cont rs [tsJoin]}
                              {hb₂ : Tup Cont [tsJoin] → Expr Val Cont rs}
                              (he2_g : (b₂ (J_src, ())).get .here xs = .group jbs₂ hb₂)
                              {hv m' armC_src rotArgs}
                              (hbr : hdrSrcBranch dir true hdr hv (hb₂ (J_join_src xs, ())) =
                                some armC_src)
                              (hwC : wp Γ Q X armC_src m')
                              (hrot_eq : vals rotArgs = hdrSelect hdr contMasks hv xs) :
                              J_rot (vals rotArgs) m' := by
                            apply hcl_rot (vals rotArgs) m'
                            have _ := hnd_sj
                            have hwk_b := (hbk (true, ()) (jLbl, ())).get .here xsLvls
                              (someVarsToOpt xs)
                            rw [hbt] at hwk_b
                            obtain ⟨_, b₁_c, he1_b, _, hb₁_k⟩ := wf_group_lhs hwk_b
                            have hwf_b := (hb (jLbl, ()) (J_src, ())).get .here
                              (someVarsToOpt xs) xs
                            rw [he1_b, he2_g] at hwf_b
                            cases hwf_b with
                            | @group _ _ _ _ _ _ _ _ hb₁_2 =>
                              have hDk_c : ValidDk (Tup.zip (as := [tsJoin]) (true, ())
                                  (mkJoinLbl (toArgTup xs), ()) ++
                                  Tup.zip (as := [ts]) (true, ()) (jLbl, ()) ++ Dk) :=
                                CtxPred.cons (fun _ => rfl) hDkT
                              have hDT_c := mkJoinWpD xs (toArgTup xs)
                                (by rw [vals_tupSelectArgs, toArgTup_vals]) jLbl J_src hDT
                              obtain ⟨_, _, _, hnd_o, hG_o, hdiag_o, hwk_o, hwkd_o, hwf_o⟩ :=
                                hdrPeel_wf_src dir true hdr contMasks hpT hchkC
                                  (hb₁_k (true, ()) (mkJoinLbl (toArgTup xs), ())) hDiagT
                                  (hb₁_2 (mkJoinLbl (toArgTup xs), ()) (J_join_src xs, ()))
                                  (NoneDeadOpt.append_someVars hnd_sc xsLvls xs)
                                  (SomeValEq.append_someVars hG xs)
                                  (DiagCtx.append (DiagCtx.zip_self xsLvls) hdiag) hv xs hbr
                              have harm_eq : (if true == dir then armT else armE) =
                                  (if dir then armT else armE) := by cases dir <;> rfl
                              rw [harm_eq] at hwk_o hwkd_o
                              simp only [hrot_eq, splitTail_hdrSelect]
                              dsimp only [unwrapJoinBody, unwrapJoinExpr]; rw [he1_b]
                              simp only [tysDecEq_self_isTrue tsJoin]
                              cases hpart : isPartialMasks hdr contMasks <;>
                                simp only [Bool.false_eq_true, ↓reduceIte]
                              · exact ih_cont allowHdr hwk_o hwkd_o hwf_o
                                  (by simpa [hpart] using hvC) hnd_o hG_o hdiag_o hDk_c hDT_c
                                  m' hwC
                              · exact ih_cont true hwk_o hwkd_o hwf_o (by simpa [hpart] using hvC)
                                  hnd_o hG_o hdiag_o hDk_c hDT_c m' hwC
                          cases exitMode with
                          | inline =>
                            simp only [pure, Option.some.injEq] at hval
                            obtain ⟨hnd_shF, hnd_sj, hnd_sc, hnd_sx, hnd_se⟩ := mkNds hval
                            let mkFn : Cont (rotSig hdr contMasks ts) → Tup (Arg Val) ts →
                                Expr Val Cont rs :=
                              fun J_rot args => hdrEmit (tailC := ts) (tailX := ts) dir args args
                                hdr contMasks [] (unwrapJoinBody b₁ .dead (someArgsToOpt args)
                                  (mkJoinLbl args)) (fun rotArgs => .jump J_rot rotArgs)
                                (fun ex _ => rewriteRotWith allowHdr exitP ex)
                            refine finishGroup mkFn hnd_se fun J_rot jLbl hDkT hDT hcl_rot => ?_
                            rw [closed_iff]; intro _ i xs m₀ hw; cases i with
                            | there i => exact nomatch i
                            | here =>
                              intro args hargs
                              have hwk_e := (hbk (false, ()) (.dead, ())).get .here xsLvls
                                (someArgsToOpt args)
                              rw [hbf] at hwk_e
                              obtain ⟨_, b₁_e, he1_e, _, hb₁_k⟩ := wf_group_lhs hwk_e
                              have hwf_e := (hb (.dead, ()) (mkJSrc mkFn J_rot, ())).get .here
                                (someArgsToOpt args) xs
                              rw [he1_e] at hwf_e
                              obtain ⟨jbs₂_e, hb₂_e, he2_e, _, hb₁_2⟩ := wf_group_lhs hwf_e
                              rw [he2_e] at hw; simp only [wp] at hw
                              have hw_b := hw (J_join_src xs, ()) (mkClosedJoin hnd_sj xs _ he2_e)
                              dsimp only [mkFn, unwrapJoinBody, unwrapJoinExpr]; rw [he1_e]
                              simp only [tysDecEq_self_isTrue tsJoin]
                              have hDk_e : ValidDk (Tup.zip (as := [tsJoin]) (true, ())
                                  (mkJoinLbl args, ()) ++ Tup.zip (as := [ts]) (false, ())
                                  (.dead, ()) ++ Dk) :=
                                CtxPred.cons (fun _ => rfl) (CtxPred.cons (fun h => by cases h) hDk)
                              have hD_e := mkJoinWpD xs args (by rw [vals_tupSelectArgs, hargs])
                                .dead (mkJSrc mkFn J_rot) (CtxPred.cons trivial hD)
                              refine hdrEmit_wp dir hdr contMasks [] hvF
                                (hb₁_k (true, ()) (mkJoinLbl args, ())) hDiagF
                                (hb₁_2 (mkJoinLbl args, ()) (J_join_src xs, ()))
                                (NoneDeadOpt.append_some hnd_shF xsLvls args)
                                (SomeValEq.append_someArgs hG hargs)
                                (DiagCtx.append (DiagCtx.zip_self xsLvls) hdiag) hDk_e hD_e
                                hargs hargs hw_b
                                (fun hv m' _ _ hbr hwC hrot_eq =>
                                  rotBack J_rot jLbl _ hnd_sj hDkT hDT hcl_rot xs hnd_sc he2_e
                                    hbr hwC hrot_eq)
                                fun _ m' _ _ _ _ _ _ hnd_l hG_l hdiag_l
                                    hwk_l hwkd_l hwf_l _ hwX _ =>
                                  ih_exit hwk_l hwkd_l hwf_l hvX
                                    (hnd_l sx (NoneDeadOpt.append_some hnd_sx xsLvls args))
                                    hG_l hdiag_l hDk_e hD_e m' hwX
                          | wrap xsMask hMasks =>
                            cases hchkX : checkDeadMask nv sx ts xsMask &&
                                checkDeadStepMasks (nv + ts.length) sx hdr hMasks &&
                                maskSubset ts joinMask xsMask with
                            | false => simp [hchkX] at hval
                            | true =>
                              simp only [hchkX, ↓reduceIte, pure, Option.some.injEq] at hval
                              obtain ⟨hnd_shF, hnd_sj, hnd_sc, hnd_sx, hnd_se⟩ := mkNds hval
                              simp only [Bool.and_eq_true] at hchkX
                              rcases hchkX with ⟨⟨hchkX_ts, hchkX_hdr⟩, hsub_mask⟩
                              simp only [wp]; intro (J_exit, ()) hcl_exit
                              simp only [Closed, and_true] at hcl_exit
                              let mkFn : Cont (rotSig hdr contMasks ts) → Tup (Arg Val) ts →
                                  Expr Val Cont rs :=
                                fun J_rot args => hdrEmit (tailC := ts)
                                  (tailX := filterTys ts xsMask) dir args
                                  (tupSelectArgs ts xsMask args) hdr contMasks hMasks
                                  (unwrapJoinBody b₁ .dead (someArgsToOpt args) (mkJoinLbl args))
                                  (fun rotArgs => .jump J_rot rotArgs)
                                  (fun _ exArgs => .jump J_exit exArgs)
                              refine finishGroup mkFn hnd_se fun J_rot jLbl hDkT hDT hcl_rot => ?_
                              rw [closed_iff]; intro _ i xs m₀ hw; cases i with
                              | there i => exact nomatch i
                              | here =>
                                intro args hargs
                                have hwk_e := (hbk (false, ()) (.dead, ())).get .here xsLvls
                                  (someArgsToOpt args)
                                rw [hbf] at hwk_e
                                obtain ⟨_, b₁_e, he1_e, _, hb₁_k⟩ := wf_group_lhs hwk_e
                                have hwf_e := (hb (.dead, ()) (mkJSrc mkFn J_rot, ())).get .here
                                  (someArgsToOpt args) xs
                                rw [he1_e] at hwf_e
                                obtain ⟨jbs₂_e, hb₂_e, he2_e, _, hb₁_2⟩ := wf_group_lhs hwf_e
                                rw [he2_e] at hw; simp only [wp] at hw
                                have hw_b := hw (J_join_src xs, ()) (mkClosedJoin hnd_sj xs _ he2_e)
                                dsimp only [mkFn, unwrapJoinBody, unwrapJoinExpr]; rw [he1_e]
                                simp only [tysDecEq_self_isTrue tsJoin]
                                have hDk_e : ValidDk (Tup.zip (as := [tsJoin]) (true, ())
                                    (mkJoinLbl args, ()) ++ Tup.zip (as := [ts]) (false, ())
                                    (.dead, ()) ++ Dk) :=
                                  CtxPred.cons (fun _ => rfl)
                                    (CtxPred.cons (fun h => by cases h) hDk)
                                have hD_e := mkJoinWpD xs args (by rw [vals_tupSelectArgs, hargs])
                                  .dead (mkJSrc mkFn J_rot) (CtxPred.cons trivial hD)
                                refine hdrEmit_wp dir hdr contMasks hMasks hvF
                                  (hb₁_k (true, ()) (mkJoinLbl args, ())) hDiagF
                                  (hb₁_2 (mkJoinLbl args, ()) (J_join_src xs, ()))
                                  (NoneDeadOpt.append_some hnd_shF xsLvls args)
                                  (SomeValEq.append_someArgs hG hargs)
                                  (DiagCtx.append (DiagCtx.zip_self xsLvls) hdiag) hDk_e hD_e
                                  hargs (vals_tupSelectArgs xsMask args) hw_b
                                  (fun hv m' _ _ hbr hwC hrot_eq =>
                                    rotBack J_rot jLbl _ hnd_sj hDkT hDT hcl_rot xs hnd_sc he2_e
                                      hbr hwC hrot_eq) ?_
                                intro hv m' _ _ _ _ _ exitArgs _ _ _ _ _ _ hbr hwX hexit_eq
                                apply hcl_exit (vals exitArgs) m'
                                have hexit_eq' : vals exitArgs = hdrSelect hdr hMasks hv
                                    (tupSelectVals ts xsMask xs) := by rw [hexit_eq, hargs]
                                rw [show splitTail hdr hMasks (vals exitArgs) =
                                    tupSelectVals ts xsMask xs by
                                  rw [hexit_eq', splitTail_hdrSelect], hexit_eq']
                                let xsOpt := tupWiden ts xsMask (tupSelectVals ts xsMask xs)
                                let xsDummy := optVarsToArgs xsOpt
                                have hwk_x := (hbk (false, ()) (.dead, ())).get .here xsLvls xsOpt
                                rw [hbf] at hwk_x
                                obtain ⟨_, b₁_x, he1_x, _, hb₁_xk⟩ := wf_group_lhs hwk_x
                                have hwf_x := (hb (.dead, ()) (mkJSrc mkFn J_rot, ())).get .here
                                  xsOpt xs
                                rw [he1_x, he2_e] at hwf_x
                                cases hwf_x with
                                | @group _ _ _ _ _ _ _ _ hb₁_x2 =>
                                  have hDk_x : ValidDk (Tup.zip (as := [tsJoin]) (true, ())
                                      (mkJoinLbl xsDummy, ()) ++ Tup.zip (as := [ts]) (false, ())
                                      (.dead, ()) ++ Dk) :=
                                    CtxPred.cons (fun _ => rfl)
                                      (CtxPred.cons (fun h => by cases h) hDk)
                                  have hD_x := mkJoinWpD xs xsDummy
                                    (vals_tupSelectArgs_optVarsToArgs_tupWiden ts
                                      joinMask xsMask hsub_mask xs)
                                    .dead (mkJSrc mkFn J_rot) (CtxPred.cons trivial hD)
                                  obtain ⟨_, _, _, hnd_o, hG_o, hdiag_o, hwk_o, hwkd_o, hwf_o⟩ :=
                                    hdrPeel_wf_src dir false hdr hMasks
                                      (peelHdrK_of_validateHdr hdr hvF) hchkX_hdr
                                      (hb₁_xk (true, ()) (mkJoinLbl xsDummy, ())) hDiagF
                                      (hb₁_x2 (mkJoinLbl xsDummy, ()) (J_join_src xs, ()))
                                      (checkDeadMask_noneDeadOpt ts xsMask hchkX_ts _ hnd_sx)
                                      (SomeValEq.append_tupWiden_tupSelectVals hG ts xsMask rfl)
                                      (DiagCtx.append (DiagCtx.zip_self xsLvls) hdiag) hv _ hbr
                                  have harm_eq : (if false == dir then armTF else armEF) =
                                      (if dir then armEF else armTF) := by cases dir <;> rfl
                                  rw [harm_eq] at hwk_o hwkd_o
                                  dsimp only [unwrapJoinBody, unwrapJoinExpr]; rw [he1_x]
                                  simp only [tysDecEq_self_isTrue tsJoin]
                                  exact ih_exit hwk_o hwkd_o hwf_o hvX hnd_o hG_o hdiag_o
                                    hDk_x hD_x m' hwX
  | _ => cases hwk <;> (dsimp only [validateRotPlanWith] at hval; cases hval)

mutual
/-- `rewriteRotWith` refines `wp` whenever `validateRotPlanWith` accepts. -/
private theorem rewriteRotWith_wp : (allowHdr : Bool) → (plan : RotPlan) →
    ∀ {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {Gk : Ctx K (OptArg Val)}
      {Gk_diag : Ctx K K} {Dk : Ctx BoolL (RotL Val Cont rs)} {Dk_diag : Ctx BoolL BoolL}
      {G : Ctx (OptArg Val) Val} {D : Ctx (RotL Val Cont rs) Cont} {ek : Expr K BoolL rs}
      {e₁ : Expr (OptArg Val) (RotL Val Cont rs) rs} {e₂ : Expr Val Cont rs} {nv : Nat}
      {s : Trie Unit}, Wf Gk Dk ek e₁ → Wf Gk_diag Dk_diag ek ek → Wf G D e₁ e₂ →
      validateRotPlanWith allowHdr plan ek nv = some s → NoneDeadOpt s Gk → SomeValEq G →
      DiagK Gk_diag → ValidDk Dk → RotWpD Γ Q X D → ∀ m, wp Γ Q X e₂ m →
      wp Γ Q X (rewriteRotWith allowHdr plan e₁) m
  | _, .leaf => fun hwk _ hwf hval hnd hG _ hDk hD m hw2 => by
    dsimp only [rewriteRotWith]; exact flatExpr_wp hwf hwk hval hnd hG hDk hD m hw2
  | allowHdr, .letP p => fun hwk hwk_diag hwf hval hnd hG hdiag hDk hD m hw2 => by
    cases hwf with
    | @let_ _ _ _ _ _ _ _ hop hk =>
      rcases hwk.rhs_let with ⟨_, _, rfl, hopk, hkk⟩; rcases hwk_diag.let_inv with ⟨_, hkkd⟩
      dsimp only [validateRotPlanWith] at hval
      rcases Option.bind_eq_some_iff.1 hval with ⟨_, hvk, ⟨⟩⟩
      cases hop with | mk code hargs => cases hopk with | mk _ hargsk =>
      dsimp only [rewriteRotWith]; simp only [flatOptOp, wp, Op.wp] at hw2 ⊢
      rw [flatOptArgs_vals_of_inSet hnd hG hargsk hargs (ArgsInSet.addArgKeys _ _)]
      exact OpCode.wp_mono code _ (fun r hr => rewriteRotWith_wp allowHdr p (hkk _ _) (hkkd _ _)
        (hk _ r) hvk (NoneDeadOpt.append_someVars (NoneDeadOpt.sub (TrieSub.addArgKeys _ _) hnd)
          _ _) (SomeValEq.append_someVars hG r) (DiagCtx.append (DiagCtx.zip_self _) hdiag)
        hDk hD m hr) hw2
    | _ => cases hwk <;> (dsimp only [validateRotPlanWith] at hval; cases hval)
  | allowHdr, .loadP p => fun hwk hwk_diag hwf hval hnd hG hdiag hDk hD m hw2 => by
    cases hwf with
    | roAddr _ _ => exact False.elim hw2
    | load _ ha hk =>
      rcases hwk.rhs_load with ⟨_, _, rfl, hak, hkk⟩; rcases hwk_diag.load_inv with ⟨_, hkkd⟩
      dsimp only [validateRotPlanWith] at hval
      rcases Option.bind_eq_some_iff.1 hval with ⟨_, hvk, ⟨⟩⟩
      rcases hw2 with ⟨v, hv_ld, hw2⟩; dsimp only [rewriteRotWith]; simp only [wp]
      rw [flatOptArg_val_of_inSet hnd hG hak ha (Arg.InSet.addArgKey _ _)]
      exact ⟨v, hv_ld, rewriteRotWith_wp allowHdr p (hkk _ _) (hkkd _ _) (hk _ v) hvk
        (NoneDeadOpt.cons_some (NoneDeadOpt.sub (TrieSub.addArgKey _ _) hnd) _ (.var v))
        (SomeValCtx.cons_some (v := v) rfl hG) hdiag.cons hDk hD m hw2⟩
    | _ => cases hwk <;> (dsimp only [validateRotPlanWith] at hval; cases hval)
  | allowHdr, .storeP p => fun hwk hwk_diag hwf hval hnd hG hdiag hDk hD _ hw2 => by
    cases hwf with
    | store hv ha hk =>
      rcases hwk.rhs_store with ⟨vk, ak, _, rfl, hvk, hak, hkk⟩
      rcases hwk_diag.store_inv with ⟨_, _, hkkd⟩; dsimp only [validateRotPlanWith] at hval
      rcases Option.bind_eq_some_iff.1 hval with ⟨sk, hvk', ⟨⟩⟩; rcases hw2 with ⟨hok, hw2⟩
      dsimp only [rewriteRotWith]; simp only [wp]
      rw [flatOptArg_val_of_inSet hnd hG hvk hv (Arg.InSet.addArgKey _ _), flatOptArg_val_of_inSet
        hnd hG hak ha ((Arg.InSet.addArgKey _ _).mono (TrieSub.addArgKey _ _))]
      exact ⟨hok, rewriteRotWith_wp allowHdr p hkk hkkd hk hvk' (NoneDeadOpt.sub
        ((TrieSub.addArgKey ak sk).trans (TrieSub.addArgKey vk _)) hnd) hG hdiag hDk hD _ hw2⟩
    | _ => cases hwk <;> (dsimp only [validateRotPlanWith] at hval; cases hval)
  | allowHdr, .callP p => fun hwk hwk_diag hwf hval hnd hG hdiag hDk hD _ hw2 => by
    cases hwf with
    | @call _ _ _ _ _ _ _ _ _ _ hargs hk =>
      rcases hwk.rhs_call with ⟨argsk, _, rfl, hargsk, hkk⟩
      rcases hwk_diag.call_inv with ⟨_, hkkd⟩; dsimp only [validateRotPlanWith] at hval
      rcases Option.bind_eq_some_iff.1 hval with ⟨sk, hvk, ⟨⟩⟩
      rcases hw2 with ⟨P, E, hΓ, hP, hE⟩; dsimp only [rewriteRotWith]; simp only [wp]
      rw [flatOptArgs_vals_of_inSet hnd hG hargsk hargs (ArgsInSet.addArgKeys _ _)]
      exact ⟨P, E, hΓ, fun r m' hp => rewriteRotWith_wp allowHdr p (hkk _ _) (hkkd _ _) (hk _ r)
        hvk (NoneDeadOpt.append_someVars (NoneDeadOpt.sub (TrieSub.addArgKeys argsk sk) hnd) _ _)
        (SomeValEq.append_someVars hG r) (DiagCtx.append (DiagCtx.zip_self _) hdiag) hDk hD m'
        (hP r m' hp), hE⟩
    | @callTable _ _ _ _ _ _ _ _ _ _ _ hidx hargs hk =>
      rcases hwk.rhs_callTable with ⟨idxk, argsk, _, rfl, hidxk, hargsk, hkk⟩
      rcases hwk_diag.callTable_inv with ⟨_, _, hkkd⟩; dsimp only [validateRotPlanWith] at hval
      rcases Option.bind_eq_some_iff.1 hval with ⟨sk, hvk, ⟨⟩⟩
      rcases hw2 with ⟨f, hf, P, E, hΓ, hP, hE⟩; dsimp only [rewriteRotWith]; simp only [wp]
      rw [flatOptArg_val_of_inSet hnd hG hidxk hidx (Arg.InSet.addArgKey _ _),
        flatOptArgs_vals_of_inSet hnd hG hargsk hargs
          ((ArgsInSet.addArgKeys _ _).mono (TrieSub.addArgKey _ _))]
      exact ⟨f, hf, P, E, hΓ, fun r m' hp => rewriteRotWith_wp allowHdr p (hkk _ _) (hkkd _ _)
        (hk _ r) hvk (NoneDeadOpt.append_someVars
          (NoneDeadOpt.sub ((TrieSub.addArgKeys argsk sk).trans (TrieSub.addArgKey idxk _)) hnd)
          _ _)
        (SomeValEq.append_someVars hG r) (DiagCtx.append (DiagCtx.zip_self _) hdiag) hDk hD m'
        (hP r m' hp), hE⟩
    | _ => cases hwk <;> (dsimp only [validateRotPlanWith] at hval; cases hval)
  | allowHdr, .jnzP tp ep => fun hwk hwk_diag hwf hval hnd hG hdiag hDk hD m hw2 => by
    cases hwf with
    | @stackalloc _ _ size align ts _ _ _ _ hbody hk =>
      rcases hwk.rhs_stackalloc with ⟨bodyk, kk, rfl, hbodyk, hkk⟩
      rcases hwk_diag.stackalloc_inv with ⟨hbodykd, hkkd⟩
      dsimp only [validateRotPlanWith] at hval
      rcases Option.bind_eq_some_iff.1 hval with ⟨sb, hvb, hr⟩
      rcases Option.bind_eq_some_iff.1 hr with ⟨sk, hvk, ⟨⟩⟩
      dsimp only [rewriteRotWith]; simp only [wp] at hw2 ⊢
      refine ⟨hw2.1, fun p bs hal hlen m_all hsep done hd₂ => ?_⟩
      exact rewriteRotWith_wp false tp (hbodyk _ _ true _) (hbodykd _ _ true true)
        (hbody (some (.var p)) p (.keep done) done) hvb
        (NoneDeadOpt.cons_some (NoneDeadOpt.sub (TrieSub.union_left sb sk) hnd) _
          (t := i64) (.var p))
        (SomeValCtx.cons_some (t := i64) (a := .var p) rfl hG)
        (DiagCtx.cons hdiag) (CtxPred.cons (fun _ => rfl) (CtxPred.nil _))
        (CtxPred.cons rfl (CtxPred.nil _)) m_all
        (hw2.2 p bs hal hlen m_all hsep done fun res m_out ⟨m', hm', hk'⟩ =>
          hd₂ res m_out ⟨m', hm',
            rewriteRotWith_wp allowHdr ep (hkk _ _) (hkkd _ _) (hk _ res) hvk
              (NoneDeadOpt.append_someVars (NoneDeadOpt.sub (TrieSub.union_right sb sk) hnd) _ _)
              (SomeValEq.append_someVars hG res) (DiagCtx.append (DiagCtx.zip_self _) hdiag)
              hDk hD m' hk'⟩)
    | jnz hc ht he =>
      rcases hwk.rhs_jnz with ⟨ck, _, _, rfl, hck, htk, hek⟩; rcases hwk_diag.jnz_inv with ⟨_, htkd,
        hekd⟩; dsimp only [validateRotPlanWith] at hval
      rcases Option.bind_eq_some_iff.1 hval with ⟨st, hvt, hr⟩
      rcases Option.bind_eq_some_iff.1 hr with ⟨se, hve, ⟨⟩⟩
      dsimp only [rewriteRotWith]; simp only [wp] at hw2 ⊢
      rw [flatOptArg_val_of_inSet hnd hG hck hc (Arg.InSet.addArgKey _ _)]
      exact ⟨fun h => rewriteRotWith_wp allowHdr tp htk htkd ht hvt (NoneDeadOpt.sub
          ((TrieSub.union_left st se).trans (TrieSub.addArgKey ck _)) hnd) hG hdiag hDk hD m
          (hw2.1 h), fun h => rewriteRotWith_wp allowHdr ep hek hekd he hve (NoneDeadOpt.sub
          ((TrieSub.union_right st se).trans (TrieSub.addArgKey ck _)) hnd) hG hdiag hDk hD m
          (hw2.2 h)⟩
    | @jump _ _ _ j₁ _ _ _ hj hargs =>
      rcases hwk.rhs_jump with ⟨lb, argsk, rfl, hjk, hargsk⟩; cases allowHdr
      · cases tp <;> cases ep <;> (dsimp only [validateRotPlanWith] at hval; cases hval)
      · cases tp <;> cases ep <;> dsimp only [validateRotPlanWith] at hval
        all_goals first | cases hval | (cases hlb : lb with | false => simp [hlb] at hval | true =>
          simp only [hlb, Bool.and_true, ↓reduceIte, pure, Option.some.injEq] at hval; subst hval
          have hlive : rotLIsLive j₁ = true := CtxPred.mem hDk hjk hlb
          have hvals := flatOptArgs_vals_of_inSet hnd hG hargsk hargs (ArgsInSet.addArgKeys _ _)
          have hd := CtxPred.mem hD hj; cases j₁ with
          | keep _ =>
            dsimp only [rewriteRotWith]; simp only [wp] at hw2 ⊢; rw [hvals, hd]; exact hw2
          | dead => simp [rotLIsLive] at hlive
          | expand _ => dsimp only [rewriteRotWith]; exact hd _ m (hvals ▸ hw2)
          | expandOrKeep _ _ =>
            dsimp only [rewriteRotWith]; simp only [wp] at hw2 ⊢; rw [hvals]; exact hd.2 _ m hw2)
    | _ => cases hwk <;> (dsimp only [validateRotPlanWith] at hval; cases hval)
  | allowHdr, .groupKeep bsP kP => fun hwk hwk_diag hwf hval hnd hG hdiag hDk hD m hw2 => by
    cases hwf with
    | @group _ _ sig _ _ _ _ hb hk =>
      rcases hwk.rhs_group with ⟨bk, kk, rfl, hbk, hkk⟩; rcases hwk_diag.group_inv with ⟨hbkd, hkkd⟩
      dsimp only [validateRotPlanWith] at hval
      rcases Option.bind_eq_some_iff.1 hval with ⟨sb, hvb, hr⟩
      rcases Option.bind_eq_some_iff.1 hr with ⟨sk, hvk, ⟨⟩⟩
      dsimp only [rewriteRotWith]; simp only [wp]; intro Js_out hcl_out
      have hDk' := CtxPred.append (validDk_wrapKeepLabels Js_out) hDk
      have hD' := CtxPred.append (rotWpD_wrapKeepLabels _ _ _ Js_out) hD
      have hcl₂ := rewriteKeepB_wp allowHdr bsP (hbk (trueLabels sig) _) (hbkd _ _) (hb _ Js_out)
        hvb (NoneDeadOpt.sub (TrieSub.union_left sb sk) hnd) hG hdiag hDk' hD' hcl_out
      exact rewriteRotWith_wp allowHdr kP (hkk (trueLabels sig) _) (hkkd _ _) (hk _ Js_out) hvk
        (NoneDeadOpt.sub (TrieSub.union_right sb sk) hnd) hG hdiag hDk' hD' m (hw2 Js_out hcl₂)
    | _ => cases hwk <;> (dsimp only [validateRotPlanWith] at hval; cases hval)
  | allowHdr, .groupRot dir hdr contMasks exitMode contP exitP entryP =>
      fun hwk hwk_diag hwf hval hnd hG hdiag hDk hD m hw2 => by
    suffices H : ∀ {Γ rs Q X} {Gk : Ctx K (OptArg Val)} {Gk_diag : Ctx K K}
        {Dk : Ctx BoolL (RotL Val Cont rs)} {Dk_diag : Ctx BoolL BoolL} {G : Ctx (OptArg Val) Val}
        {D : Ctx (RotL Val Cont rs) Cont} {ek e₁ e₂ nv s}, Wf Gk Dk ek e₁ →
        Wf Gk_diag Dk_diag ek ek → Wf G D e₁ e₂ → validateRotPlanWith allowHdr
          (.groupRot dir hdr contMasks exitMode contP exitP entryP) ek nv = some s →
        NoneDeadOpt s Gk → SomeValEq G → DiagK Gk_diag → ValidDk Dk → RotWpD Γ Q X D →
        wp Γ Q X e₂ m → wp Γ Q X (rewriteRotWith allowHdr
          (.groupRot dir hdr contMasks exitMode contP exitP entryP) e₁) m from
      H hwk hwk_diag hwf hval hnd hG hdiag hDk hD hw2
    intro Γ rs Q X Gk Gk_diag Dk Dk_diag G D ek e₁ e₂ nv s
      hwk hwk_diag hwf hval hnd hG hdiag hDk hD hw2
    cases hwf with
    | @group _ _ sig b₁ b₂ k₁ k₂ hb hk =>
      cases sig with
      | nil => cases hwk <;> (dsimp only [validateRotPlanWith] at hval; cases hval)
      | cons ts sig' =>
        cases sig' with
        | cons _ _ => cases hwk <;> (dsimp only [validateRotPlanWith] at hval; cases hval)
        | nil =>
          rcases hwk.rhs_group with ⟨bk, kk, rfl, hbk, hkk⟩; rcases hwk_diag.group_inv with
            ⟨hbkd, hkkd⟩; dsimp only [validateRotPlanWith] at hval
          rcases Option.bind_eq_some_iff.1 hval with ⟨⟨shF, armTF, armEF, _⟩, hvF, hval⟩
          rcases Option.bind_eq_some_iff.1 hval with ⟨⟨armT, armE⟩, hpT, hval⟩
          rcases Option.bind_eq_some_iff.1 hval with ⟨sc, hvC, hval⟩
          rcases Option.bind_eq_some_iff.1 hval with ⟨sx, hvX, hval⟩
          rcases Option.bind_eq_some_iff.1 hval with ⟨se, hvE, hval⟩
          cases hchkC : checkDeadStepMasks (nv + ts.length) sc hdr contMasks with
          | false => simp [hchkC] at hval
          | true =>
            simp only [hchkC, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hval
            let xsLvls := Tup.levels ts nv
            have hDiagT := (hbkd (true, ()) (true, ())).get .here xsLvls xsLvls
            have hDiagF := (hbkd (false, ()) (false, ())).get .here xsLvls xsLvls
            have mkNds (heq : trieUnion shF (trieUnion sc (trieUnion sx se)) = s) :
                NoneDeadOpt shF Gk ∧ NoneDeadOpt sc Gk ∧ NoneDeadOpt sx Gk ∧ NoneDeadOpt se Gk := by
              subst heq; let ul := TrieSub.union_left; let ur := TrieSub.union_right
              exact ⟨NoneDeadOpt.sub (ul _ _) hnd, NoneDeadOpt.sub ((ul _ _).trans
                (ur _ _)) hnd, NoneDeadOpt.sub (((ul _ _).trans (ur _ _)).trans (ur _ _)) hnd,
                NoneDeadOpt.sub (((ur _ _).trans (ur _ _)).trans (ur _ _)) hnd⟩
            let rotPost (J_rot : Cont (rotSig hdr contMasks ts)) jLbl : Prop :=
              ∀ p m', wp Γ Q X (rewriteRotWith (if isPartialMasks hdr contMasks then true
                else allowHdr) contP (rotBodyExpr dir hdr contMasks b₁ jLbl p)) m' → J_rot p m'
            let mkJSrc (mkFn : Cont (rotSig hdr contMasks ts) → Tup (Arg Val) ts →
                Expr Val Cont rs) (J_rot : Cont (rotSig hdr contMasks ts)) : Cont ts :=
              fun vs m₀ => ∀ args, vals args = vs → wp Γ Q X (mkFn J_rot args) m₀
            have finishGroup (mkFn : Cont (rotSig hdr contMasks ts) → Tup (Arg Val) ts →
                  Expr Val Cont rs) (hnd_se : NoneDeadOpt se Gk)
                (mkClSrc : ∀ J_rot jLbl,
                  ValidDk (Tup.zip (as := [ts]) (true, ()) (jLbl, ()) ++ Dk) →
                  RotWpD Γ Q X (Tup.zip (as := [ts]) (jLbl, ()) (mkJSrc mkFn J_rot, ()) ++ D) →
                  rotPost J_rot jLbl →
                  Closed Γ Q X (b₂ (mkJSrc mkFn J_rot, ())) (mkJSrc mkFn J_rot, ())) :
                wp Γ Q X (if isPartialMasks hdr contMasks then
                    Expr.group (sig := [rotSig hdr contMasks ts, ts]) (fun (J_rot, J_hdr, ()) =>
                        .cons (fun p => rewriteRotWith true contP (rotBodyExpr dir hdr contMasks
                          b₁ (.expandOrKeep (mkFn J_rot) J_hdr) p))
                          (.cons (fun h => mkFn J_rot (toArgTup h)) .nil))
                      (fun (J_rot, _, ()) =>
                        rewriteRotWith allowHdr entryP (k₁ (.expand (mkFn J_rot), ())))
                  else Expr.group (sig := [rotSig hdr contMasks ts]) (fun (J_rot, ()) =>
                        .cons (fun p => rewriteRotWith allowHdr contP
                          (rotBodyExpr dir hdr contMasks b₁ (.expand (mkFn J_rot)) p)) .nil)
                      (fun (J_rot, ()) =>
                        rewriteRotWith allowHdr entryP (k₁ (.expand (mkFn J_rot), ())))) m := by
              have mkDk (jLbl : RotL Val Cont rs ts) (hlive : rotLIsLive jLbl = true) :
                  ValidDk (Tup.zip (as := [ts]) (true, ()) (jLbl, ()) ++ Dk) := fun p hp ht => by
                cases hp with | head => exact hlive | tail _ hp' => exact hDk p hp' ht
              have mkDT (J_rot : Cont (rotSig hdr contMasks ts)) :
                  RotWpD Γ Q X (Tup.zip (as := [ts]) (.expand (mkFn J_rot), ())
                    (mkJSrc mkFn J_rot, ()) ++ D) := fun p hp => by
                cases hp with | head => exact fun _ _ hj => hj _ rfl | tail _ hp' => exact hD p hp'
              have mkE (J_rot : Cont (rotSig hdr contMasks ts)) (jLbl : RotL Val Cont rs ts)
                  (hDC : RotWpD Γ Q X (Tup.zip (as := [ts]) (jLbl, ())
                    (mkJSrc mkFn J_rot, ()) ++ D))
                  (hDkT : ValidDk (Tup.zip (as := [ts]) (true, ()) (jLbl, ()) ++ Dk))
                  (hcl : rotPost J_rot jLbl) :=
                rewriteRotWith_wp allowHdr entryP (hkk _ _) (hkkd _ _)
                  (hk (.expand (mkFn J_rot), ()) (mkJSrc mkFn J_rot, ())) hvE hnd_se hG hdiag
                  (mkDk _ rfl) (mkDT J_rot) m (hw2 _ (mkClSrc J_rot _ hDkT hDC hcl))
              cases hpart : isPartialMasks hdr contMasks <;>
                simp only [Bool.false_eq_true, ↓reduceIte, wp]
              · intro (J_rot, ()) hcl_rot; simp only [Closed, and_true] at hcl_rot
                exact mkE J_rot (.expand (mkFn J_rot)) (mkDT J_rot) (mkDk _ rfl)
                  fun p m' hp => hcl_rot p m' (by simpa [hpart] using hp)
              · intro (J_rot, J_hdr, ()) hcl_both; simp only [Closed, and_true] at hcl_both
                refine mkE J_rot (.expandOrKeep (mkFn J_rot) J_hdr) (fun p hp => by
                  cases hp with
                  | head =>
                    exact ⟨fun _ _ hj => hj _ rfl,
                      fun _ _ hj => hcl_both.2 _ _ (hj (toArgTup _) (toArgTup_vals _))⟩
                  | tail _ hp' => exact hD p hp') (mkDk _ rfl)
                  fun p m' hp => hcl_both.1 p m' (by simpa [hpart] using hp)
            have rotBack (J_rot : Cont (rotSig hdr contMasks ts)) jLbl (J_src : Cont ts)
                (hDkT : ValidDk (Tup.zip (as := [ts]) (true, ()) (jLbl, ()) ++ Dk))
                (hDT : RotWpD Γ Q X (Tup.zip (as := [ts]) (jLbl, ()) (J_src, ()) ++ D))
                (hcl_rot : rotPost J_rot jLbl) (xs : Tup Val ts) (hnd_sc : NoneDeadOpt sc Gk)
                {hv m' armC_src rotArgs}
                (hbr : hdrSrcBranch dir true hdr hv ((b₂ (J_src, ())).get .here xs) = some armC_src)
                (hwC : wp Γ Q X armC_src m')
                (hrot_eq : vals rotArgs = hdrSelect hdr contMasks hv xs) :
                J_rot (vals rotArgs) m' := by
              apply hcl_rot (vals rotArgs) m'
              obtain ⟨_, _, _, hnd_o, hG_o, hdiag_o, hwk_o, hwkd_o, hwf_o⟩ := hdrPeel_wf_src dir
                true hdr contMasks hpT hchkC ((hbk (true, ()) (jLbl, ())).get .here xsLvls _)
                hDiagT ((hb (jLbl, ()) (J_src, ())).get .here _ xs) (NoneDeadOpt.append_someVars
                  hnd_sc xsLvls xs) (SomeValEq.append_someVars hG xs)
                (DiagCtx.append (DiagCtx.zip_self xsLvls) hdiag) hv xs hbr
              have harm_eq : (if true == dir then armT else armE) = (if dir then armT else armE) :=
                by cases dir <;> rfl
              rw [harm_eq] at hwk_o hwkd_o
              cases hpart : isPartialMasks hdr contMasks <;> simp only [Bool.false_eq_true,
                ↓reduceIte, rotBodyExpr, hrot_eq, splitTail_hdrSelect]
              · exact rewriteRotWith_wp allowHdr contP hwk_o hwkd_o hwf_o
                  (by simpa [hpart] using hvC) hnd_o hG_o hdiag_o hDkT hDT m' hwC
              · exact rewriteRotWith_wp true contP hwk_o hwkd_o hwf_o
                  (by simpa [hpart] using hvC) hnd_o hG_o hdiag_o hDkT hDT m' hwC
            cases exitMode with
            | inline =>
              simp only [pure, Option.some.injEq] at hval
              obtain ⟨hnd_shF, hnd_sc, hnd_sx, hnd_se⟩ := mkNds hval; dsimp only [rewriteRotWith]
              let mkFn : Cont (rotSig hdr contMasks ts) → Tup (Arg Val) ts → Expr Val Cont rs :=
                fun J_rot args => hdrEmit (tailC := ts) (tailX := ts) dir args args hdr contMasks
                  [] ((b₁ (exitLabels ts)).get .here (someArgsToOpt args))
                  (fun rotArgs => .jump J_rot rotArgs)
                  (fun ex _ => rewriteRotWith allowHdr exitP ex)
              refine finishGroup mkFn hnd_se fun J_rot jLbl hDkT hDT hcl_rot => ?_
              rw [closed_iff]; intro _ i xs _ hw; cases i with
              | there i => exact nomatch i
              | here =>
                intro args hargs
                refine hdrEmit_wp dir hdr contMasks [] hvF ((hbk (false, ()) _).get .here xsLvls _)
                  hDiagF ((hb _ (mkJSrc mkFn J_rot, ())).get .here _ xs)
                  (NoneDeadOpt.append_some hnd_shF xsLvls args) (SomeValEq.append_someArgs hG hargs)
                  (DiagCtx.append (DiagCtx.zip_self xsLvls) hdiag)
                  (CtxPred.append (CtxPred.cons (fun h => by cases h) (CtxPred.nil _)) hDk)
                  (CtxPred.append (CtxPred.cons trivial (CtxPred.nil _)) hD) hargs hargs hw
                  (fun hv m' _ _ hbr hwC hrot_eq =>
                    rotBack J_rot jLbl _ hDkT hDT hcl_rot xs hnd_sc hbr hwC hrot_eq)
                  fun _ m' _ _ _ _ _ _ hnd_l hG_l hdiag_l hwk_l hwkd_l hwf_l _ hwX _ =>
                    rewriteRotWith_wp allowHdr exitP hwk_l hwkd_l hwf_l hvX
                      (hnd_l sx (NoneDeadOpt.append_some hnd_sx xsLvls args)) hG_l hdiag_l
                      (CtxPred.append (CtxPred.cons (fun h => by cases h) (CtxPred.nil _)) hDk)
                      (CtxPred.append (CtxPred.cons trivial (CtxPred.nil _)) hD) m' hwX
            | wrap xsMask hMasks =>
              cases hchkX : checkDeadMask nv sx ts xsMask &&
                  checkDeadStepMasks (nv + ts.length) sx hdr hMasks with
              | false => simp [hchkX] at hval
              | true =>
                simp only [hchkX, ↓reduceIte, pure, Option.some.injEq] at hval
                obtain ⟨hnd_shF, hnd_sc, hnd_sx, hnd_se⟩ := mkNds hval
                simp only [Bool.and_eq_true] at hchkX; dsimp only [rewriteRotWith]; simp only [wp]
                intro (J_exit, ()) hcl_exit; simp only [Closed, and_true] at hcl_exit
                let mkFn : Cont (rotSig hdr contMasks ts) → Tup (Arg Val) ts → Expr Val Cont rs :=
                  fun J_rot args => hdrEmit (tailC := ts) (tailX := filterTys ts xsMask) dir args
                    (tupSelectArgs ts xsMask args) hdr contMasks hMasks
                    ((b₁ (exitLabels ts)).get .here (someArgsToOpt args))
                    (fun rotArgs => .jump J_rot rotArgs) (fun _ exArgs => .jump J_exit exArgs)
                refine finishGroup mkFn hnd_se fun J_rot jLbl hDkT hDT hcl_rot => ?_
                rw [closed_iff]; intro _ i xs _ hw; cases i with
                | there i => exact nomatch i
                | here =>
                  intro args hargs
                  refine hdrEmit_wp dir hdr contMasks hMasks hvF ((hbk (false, ()) _).get .here
                    xsLvls _) hDiagF ((hb _ (mkJSrc mkFn J_rot, ())).get .here _ xs)
                    (NoneDeadOpt.append_some hnd_shF xsLvls args)
                    (SomeValEq.append_someArgs hG hargs)
                    (DiagCtx.append (DiagCtx.zip_self xsLvls) hdiag)
                    (CtxPred.append (CtxPred.cons (fun h => by cases h) (CtxPred.nil _)) hDk)
                    (CtxPred.append (CtxPred.cons trivial (CtxPred.nil _)) hD) hargs
                    (vals_tupSelectArgs xsMask args) hw
                    (fun hv m' _ _ hbr hwC hrot_eq =>
                      rotBack J_rot jLbl _ hDkT hDT hcl_rot xs hnd_sc hbr hwC hrot_eq) ?_
                  intro hv m' _ _ _ _ _ exitArgs _ _ _ _ _ _ hbr hwX hexit_eq
                  apply hcl_exit (vals exitArgs) m'
                  have hexit_eq' : vals exitArgs = hdrSelect hdr hMasks hv
                      (tupSelectVals ts xsMask xs) := by rw [hexit_eq, hargs]
                  rw [show splitTail hdr hMasks (vals exitArgs) = tupSelectVals ts xsMask xs by
                    rw [hexit_eq', splitTail_hdrSelect], hexit_eq']
                  let xsOpt := tupWiden ts xsMask (tupSelectVals ts xsMask xs)
                  obtain ⟨_, _, _, hnd_o, hG_o, hdiag_o, hwk_o, hwkd_o, hwf_o⟩ := hdrPeel_wf_src dir
                    false hdr hMasks (peelHdrK_of_validateHdr hdr hvF) hchkX.2
                    ((hbk (false, ()) _).get .here xsLvls xsOpt) hDiagF
                    ((hb _ (mkJSrc mkFn J_rot, ())).get .here xsOpt xs)
                    (checkDeadMask_noneDeadOpt ts xsMask hchkX.1 _ hnd_sx)
                    (SomeValEq.append_tupWiden_tupSelectVals hG ts xsMask rfl)
                    (DiagCtx.append (DiagCtx.zip_self xsLvls) hdiag) hv _ hbr
                  have harm_eq : (if false == dir then armTF else armEF) =
                      (if dir then armEF else armTF) := by cases dir <;> rfl
                  rw [harm_eq] at hwk_o hwkd_o
                  exact rewriteRotWith_wp allowHdr exitP hwk_o hwkd_o hwf_o hvX hnd_o hG_o hdiag_o
                    (CtxPred.append (CtxPred.cons (fun h => by cases h) (CtxPred.nil _)) hDk)
                    (CtxPred.append (CtxPred.cons trivial (CtxPred.nil _)) hD) m' hwX
    | _ => cases hwk <;> (dsimp only [validateRotPlanWith] at hval; cases hval)
  | allowHdr, .groupRotJoin dir hdr contMasks exitMode joinMask joinP contP exitP entryP =>
    fun hwk hwk_diag hwf hval hnd hG hdiag hDk hD m hw2 =>
      groupRotJoin_wp_case allowHdr dir hdr contMasks exitMode joinMask joinP contP exitP entryP
        (rewriteRotWith_wp allowHdr joinP) (fun a => rewriteRotWith_wp a contP)
        (rewriteRotWith_wp allowHdr exitP) (rewriteRotWith_wp allowHdr entryP)
        hwk hwk_diag hwf hval hnd hG hdiag hDk hD m hw2
where
  rewriteKeepB_wp : (allowHdr : Bool) → (ps : List RotPlan) →
      ∀ {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {Gk : Ctx K (OptArg Val)}
        {Gk_diag : Ctx K K} {Dk : Ctx BoolL (RotL Val Cont rs)} {Dk_diag : Ctx BoolL BoolL}
        {G : Ctx (OptArg Val) Val} {D : Ctx (RotL Val Cont rs) Cont} {sig : List (List Ty)}
        {bsk : Blocks K BoolL rs sig} {bs₁ : Blocks (OptArg Val) (RotL Val Cont rs) rs sig}
        {bs₂ : Blocks Val Cont rs sig} {Js : Tup Cont sig} {nv : Nat} {sb : Trie Unit},
        WfB Gk Dk bsk bs₁ → WfB Gk_diag Dk_diag bsk bsk → WfB G D bs₁ bs₂ →
        validateRotPlanWith.validateKeepB allowHdr ps bsk nv = some sb → NoneDeadOpt sb Gk →
        SomeValEq G → DiagK Gk_diag → ValidDk Dk → RotWpD Γ Q X D →
        Closed Γ Q X (rewriteRotWith.rewriteKeepB allowHdr ps bs₁) Js → Closed Γ Q X bs₂ Js
    | _, [] => fun hbk _ hb hval _ _ _ _ _ _ => by
      cases hbk with
      | nil => cases hb; trivial
      | cons _ _ => dsimp only [validateRotPlanWith.validateKeepB] at hval; cases hval
    | allowHdr, p :: ps => fun hbk hbkd hb hval hnd hG hdiag hDk hD hcl => by
      cases hbk with
      | nil => dsimp only [validateRotPlanWith.validateKeepB] at hval; cases hval
      | cons hbk1 hbk_rest =>
        cases hb with | cons hb1 hb_rest => cases hbkd with | cons hbkd1 hbkd_rest =>
        dsimp only [validateRotPlanWith.validateKeepB] at hval
        rcases Option.bind_eq_some_iff.1 hval with ⟨s₁, hs₁, hr⟩
        rcases Option.bind_eq_some_iff.1 hr with ⟨s₂, hs₂, ⟨⟩⟩
        dsimp only [rewriteRotWith.rewriteKeepB] at hcl ⊢; simp only [Closed] at hcl ⊢
        exact ⟨fun xs m hw => hcl.1 xs m (rewriteRotWith_wp allowHdr p (hbk1 _ _) (hbkd1 _ _)
            (hb1 _ xs) hs₁ (NoneDeadOpt.append_someVars (NoneDeadOpt.sub
              (TrieSub.union_left s₁ s₂) hnd) _ _) (SomeValEq.append_someVars hG xs)
            (DiagCtx.append (DiagCtx.zip_self _) hdiag) hDk hD m hw),
          rewriteKeepB_wp allowHdr ps hbk_rest hbkd_rest hb_rest hs₂
            (NoneDeadOpt.sub (TrieSub.union_right s₁ s₂) hnd) hG hdiag hDk hD hcl.2⟩
end

private theorem rewriteRot_wp (plan : RotPlan) {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {Gk : Ctx K (OptArg Val)} {Gk_diag : Ctx K K} {Dk : Ctx BoolL (RotL Val Cont rs)}
    {Dk_diag : Ctx BoolL BoolL} {G : Ctx (OptArg Val) Val} {D : Ctx (RotL Val Cont rs) Cont}
    {ek : Expr K BoolL rs} {e₁ : Expr (OptArg Val) (RotL Val Cont rs) rs} {e₂ : Expr Val Cont rs}
    {nv : Nat} {s : Trie Unit} (hwk : Wf Gk Dk ek e₁) (hwk_diag : Wf Gk_diag Dk_diag ek ek)
    (hwf : Wf G D e₁ e₂) (hval : validateRotPlan plan ek nv = some s) (hnd : NoneDeadOpt s Gk)
    (hG : SomeValEq G) (hdiag : DiagK Gk_diag) (hDk : ValidDk Dk) (hD : RotWpD Γ Q X D) :
    ∀ m, wp Γ Q X e₂ m → wp Γ Q X (rewriteRot plan e₁) m :=
  rewriteRotWith_wp false plan hwk hwk_diag hwf hval hnd hG hdiag hDk hD

/-! ## Well-scopedness (`callsOk`) preservation -/

private theorem groupRotJoin_callsOk_case {allowed : List SigEntry} {exits : List Sym}
    (allowHdr dir : Bool) (hdr : HdrPlan) (contMasks : List (List Bool)) (exitMode : ExitMode)
    (joinMask : List Bool) (joinP contP exitP entryP : RotPlan)
    (ih_join : ∀ {rs : List Ty} {G : Ctx (OptArg UnitV) UnitV}
      {D : Ctx (RotL UnitV UnitL rs) UnitL} {e₁ : Expr (OptArg UnitV) (RotL UnitV UnitL rs) rs}
      {e₂ : Expr UnitV UnitL rs}, Wf G D e₁ e₂ → RotCallsL allowed exits D →
      e₂.callsOk allowed exits → (rewriteRotWith allowHdr joinP e₁).callsOk allowed exits)
    (ih_cont : ∀ (allow' : Bool) {rs : List Ty} {G : Ctx (OptArg UnitV) UnitV}
      {D : Ctx (RotL UnitV UnitL rs) UnitL} {e₁ : Expr (OptArg UnitV) (RotL UnitV UnitL rs) rs}
      {e₂ : Expr UnitV UnitL rs}, Wf G D e₁ e₂ → RotCallsL allowed exits D →
      e₂.callsOk allowed exits → (rewriteRotWith allow' contP e₁).callsOk allowed exits)
    (ih_exit : ∀ {rs : List Ty} {G : Ctx (OptArg UnitV) UnitV}
      {D : Ctx (RotL UnitV UnitL rs) UnitL} {e₁ : Expr (OptArg UnitV) (RotL UnitV UnitL rs) rs}
      {e₂ : Expr UnitV UnitL rs}, Wf G D e₁ e₂ → RotCallsL allowed exits D →
      e₂.callsOk allowed exits → (rewriteRotWith allowHdr exitP e₁).callsOk allowed exits)
    (ih_entry : ∀ {rs : List Ty} {G : Ctx (OptArg UnitV) UnitV}
      {D : Ctx (RotL UnitV UnitL rs) UnitL} {e₁ : Expr (OptArg UnitV) (RotL UnitV UnitL rs) rs}
      {e₂ : Expr UnitV UnitL rs}, Wf G D e₁ e₂ → RotCallsL allowed exits D →
      e₂.callsOk allowed exits → (rewriteRotWith allowHdr entryP e₁).callsOk allowed exits)
    {rs : List Ty} {G : Ctx (OptArg UnitV) UnitV} {D : Ctx (RotL UnitV UnitL rs) UnitL}
    {e₁ : Expr (OptArg UnitV) (RotL UnitV UnitL rs) rs} {e₂ : Expr UnitV UnitL rs}
    (hwf : Wf G D e₁ e₂) (hD : RotCallsL allowed exits D) (hc : e₂.callsOk allowed exits) :
    (rewriteRotWith allowHdr (.groupRotJoin dir hdr contMasks exitMode joinMask joinP contP
      exitP entryP) e₁).callsOk allowed exits := by
  cases hwf with
  | @group _ _ sig b₁ b₂ k₁ k₂ hb hk =>
    cases sig with
    | nil => dsimp only [rewriteRotWith]; trivial
    | cons ts sig' =>
      cases sig' with
      | cons _ _ => dsimp only [rewriteRotWith]; trivial
      | nil =>
        have hbc : ((b₂ ((), ())).get .here (Tup.units ts)).callsOk allowed exits :=
          Blocks.callsOk_get hc.1 .here
        dsimp only [rewriteRotWith]
        cases h0 : (b₁ (.dead, ())).get .here (tupAllNone ts) with
        | let_ | roAddr | load | store | call | callTable | stackalloc | jnz | jump | ret
        | exit | hlt =>
          trivial
        | @group jSig _ _ =>
          cases jSig with
          | nil => trivial
          | cons tsJoin jSig' =>
            cases jSig' with
            | cons _ _ => trivial
            | nil =>
              dsimp only [Expr.callsOk, Blocks.callsOk]
              refine ⟨⟨?_, trivial⟩, ?_⟩
              · have hwf_j := (hb (.dead, ()) ((), ())).get .here
                  (tupWiden ts joinMask (tupSplit (filterTys ts joinMask)
                    (Tup.units (filterTys ts joinMask ++ tsJoin))).1) (Tup.units ts)
                cases h1 : (b₁ (.dead, ())).get .here (tupWiden ts joinMask
                    (tupSplit (filterTys ts joinMask)
                      (Tup.units (filterTys ts joinMask ++ tsJoin))).1) with
                | let_ | roAddr | load | store | call | callTable | stackalloc | jnz | jump | ret
                | exit
                | hlt => trivial
                | @group sigJ joinBs _ =>
                  cases sigJ with
                  | nil => trivial
                  | cons tsJoin' sigJ' =>
                    cases sigJ' with
                    | cons _ _ => trivial
                    | nil =>
                      cases hdec : tysDecEq tsJoin tsJoin' with
                      | isFalse => dsimp only; simp [hdec]; trivial
                      | isTrue heq =>
                        subst heq; dsimp only; simp only [tysDecEq_self_isTrue tsJoin]
                        rw [h1] at hwf_j
                        obtain ⟨jbs₂, _, he2_j, hjbs, _⟩ := wf_group_lhs hwf_j
                        rw [he2_j] at hbc
                        have hjb_c : ((jbs₂ ((), ())).get .here (Tup.units tsJoin)).callsOk
                            allowed exits := Blocks.callsOk_get hbc.1 .here
                        have hD_j := CtxPred.append (rotCallsL_exitLabels allowed exits tsJoin
                          ((), ())) (CtxPred.append (rotCallsL_exitLabels allowed exits ts
                          ((), ())) hD)
                        exact ih_join ((hjbs (.dead, ()) ((), ())).get .here _ _) hD_j hjb_c
              let mkJoin (args : Tup (Arg UnitV) ts) : RotL UnitV UnitL rs tsJoin :=
                .expand fun ja => .jump () (tupAppend (tupSelectArgs ts joinMask args) ja)
              have hConsJoin {D₀} (args : Tup (Arg UnitV) ts) (hD₀ : RotCallsL allowed exits D₀) :
                  RotCallsL allowed exits
                    (Tup.zip (as := [tsJoin]) (mkJoin args, ()) ((), ()) ++ D₀) :=
                CtxPred.cons (fun _ => trivial) hD₀
              have hDex (args : Tup (Arg UnitV) ts) : RotCallsL allowed exits
                  (Tup.zip (as := [tsJoin]) (mkJoin args, ()) ((), ()) ++
                    Tup.zip (exitLabels ts) ((), ()) ++ D) :=
                hConsJoin args (CtxPred.append (rotCallsL_exitLabels allowed exits ts ((), ())) hD)
              have unwrapC (j : RotL UnitV UnitL rs ts) (xsOpt : Tup (OptArg UnitV) ts)
                  (xsArgs : Tup (Arg UnitV) ts) :
                  ∃ G_u e₂_u, Wf G_u (Tup.zip (as := [tsJoin]) (mkJoin xsArgs, ()) ((), ()) ++
                    Tup.zip (as := [ts]) (j, ()) ((), ()) ++ D)
                    (unwrapJoinBody b₁ j xsOpt (mkJoin xsArgs)) e₂_u ∧
                    e₂_u.callsOk allowed exits := by
                have hwf_u := (hb (j, ()) ((), ())).get .here xsOpt (Tup.units ts)
                cases h1 : (b₁ (j, ())).get .here xsOpt with
                | let_ | roAddr | load | store | call | callTable | stackalloc | jnz | jump | ret
                | exit
                | hlt =>
                  dsimp only [unwrapJoinBody, unwrapJoinExpr]; rw [h1]
                  exact ⟨[], .hlt, .hlt, trivial⟩
                | @group sigU _ b₁_u =>
                  cases sigU with
                  | nil =>
                    dsimp only [unwrapJoinBody, unwrapJoinExpr]; rw [h1]
                    exact ⟨[], .hlt, .hlt, trivial⟩
                  | cons tsJoin' sigU' =>
                    cases sigU' with
                    | cons _ _ =>
                      dsimp only [unwrapJoinBody, unwrapJoinExpr]
                      rw [h1]; exact ⟨[], .hlt, .hlt, trivial⟩
                    | nil =>
                      dsimp only [unwrapJoinBody, unwrapJoinExpr]; rw [h1]
                      cases hdec : tysDecEq tsJoin tsJoin' with
                      | isFalse => dsimp only; rw [hdec]; exact ⟨[], .hlt, .hlt, trivial⟩
                      | isTrue heq =>
                        subst heq; simp only [tysDecEq_self_isTrue tsJoin]
                        rw [h1] at hwf_u
                        obtain ⟨_, hb₂_u, he2_u, _, hb_u⟩ := wf_group_lhs hwf_u
                        have hbc' := hbc
                        rw [he2_u] at hbc'
                        exact ⟨_, hb₂_u ((), ()), hb_u (mkJoin xsArgs, ()) ((), ()), hbc'.2⟩
              have emitLoopCalls (mk : Tup (Arg UnitV) ts → Expr UnitV UnitL _)
                  (hmk : ∀ args, (mk args).callsOk allowed exits) :
                  (if isPartialMasks hdr contMasks then
                    Expr.group (sig := [rotSig hdr contMasks ts, ts])
                      (fun (_, J_hdr, _) => .cons (fun rp => rewriteRotWith true contP
                        (hdrPeel dir true hdr contMasks rp (unwrapJoinBody b₁
                          (.expandOrKeep mk J_hdr) (someVarsToOpt (splitTail hdr contMasks rp))
                          (mkJoin (toArgTup (splitTail hdr contMasks rp))))))
                        (.cons (fun h => mk (toArgTup h)) .nil))
                      (fun _ => rewriteRotWith allowHdr entryP (k₁ (.expand mk, ())))
                  else Expr.group (sig := [rotSig hdr contMasks ts])
                      (fun _ => .cons (fun rp => rewriteRotWith allowHdr contP
                        (hdrPeel dir true hdr contMasks rp (unwrapJoinBody b₁ (.expand mk)
                          (someVarsToOpt (splitTail hdr contMasks rp))
                          (mkJoin (toArgTup (splitTail hdr contMasks rp)))))) .nil)
                      (fun _ => rewriteRotWith allowHdr entryP (k₁ (.expand mk, ())))).callsOk
                    allowed exits := by
                have mkDc {D₀ : Ctx (RotL UnitV UnitL _) UnitL} (hD₀ : RotCallsL allowed exits D₀)
                    (j : RotL UnitV UnitL _ ts) (hj : j = .expand mk ∨ j = .expandOrKeep mk ()) :
                    RotCallsL allowed exits (Tup.zip (as := [ts]) (j, ()) ((), ()) ++ D₀) := by
                  intro p hp
                  cases hp with
                  | head => rcases hj with rfl | rfl <;> exact hmk
                  | tail _ hp' => exact hD₀ p hp'
                let rp : Tup UnitV (rotSig hdr contMasks ts) := Tup.units _
                have mkPeel (j : RotL UnitV UnitL _ ts) :
                    ∃ G' e₂', Wf G' (Tup.zip (as := [tsJoin]) (mkJoin (toArgTup (splitTail hdr
                      contMasks rp)), ()) ((), ()) ++ Tup.zip (as := [ts]) (j, ()) ((), ()) ++ D)
                      (hdrPeel (tail := ts) dir true hdr contMasks rp
                        (unwrapJoinBody b₁ j (someVarsToOpt (splitTail hdr contMasks rp))
                          (mkJoin (toArgTup (splitTail hdr contMasks rp))))) e₂' ∧
                      e₂'.callsOk allowed exits := by
                  obtain ⟨_, _, hwf_u, hc_u⟩ := unwrapC j
                    (someVarsToOpt (splitTail hdr contMasks rp))
                    (toArgTup (splitTail hdr contMasks rp))
                  exact hdrPeel_callsOk (allowed := allowed) (exits := exits) (tail := ts) dir
                    true hdr contMasks rp hwf_u hc_u
                have hK := ih_entry (hk (.expand mk, ()) ((), ()))
                  (mkDc hD (.expand mk) (.inl rfl)) hc.2
                cases isPartialMasks hdr contMasks
                · simp only [Bool.false_eq_true, ↓reduceIte, Expr.callsOk, Blocks.callsOk]
                  rcases mkPeel (.expand mk) with ⟨_, _, hwf_p, hc_p⟩
                  exact ⟨⟨ih_cont allowHdr hwf_p (hConsJoin _ (mkDc hD _ (.inl rfl))) hc_p,
                    trivial⟩, hK⟩
                · simp only [↓reduceIte, Expr.callsOk, Blocks.callsOk]
                  rcases mkPeel (.expandOrKeep mk ()) with ⟨_, _, hwf_p, hc_p⟩
                  exact ⟨⟨ih_cont true hwf_p (hConsJoin _ (mkDc hD _ (.inr rfl))) hc_p,
                    hmk (toArgTup (Tup.units ts)), trivial⟩, hK⟩
              cases exitMode with
              | inline =>
                let mk : Tup (Arg UnitV) ts → Expr UnitV UnitL _ := fun args =>
                  hdrEmit (tailC := ts) (tailX := ts) dir args args hdr contMasks []
                    (unwrapJoinBody b₁ .dead (someArgsToOpt args) (mkJoin args))
                    (fun r => .jump () r) (fun ex _ => rewriteRotWith allowHdr exitP ex)
                exact emitLoopCalls mk fun args => by
                  obtain ⟨_, _, hwf_u, hc_u⟩ := unwrapC .dead (someArgsToOpt args) args
                  exact hdrEmit_callsOk dir args args hdr contMasks [] hwf_u (hDex args) hc_u
                    (fun _ => trivial) (fun _ _ _ hex hcex _ => ih_exit hex (hDex args) hcex)
              | wrap xsMask hMasks =>
                dsimp only [Expr.callsOk, Blocks.callsOk]
                let xOpt0 := tupWiden ts xsMask (splitTail hdr hMasks (Tup.units _))
                let xArgs0 := optVarsToArgs xOpt0
                obtain ⟨_, _, hwf_u0, hc_u0⟩ := unwrapC .dead xOpt0 xArgs0
                rcases hdrPeel_callsOk (allowed := allowed) (exits := exits)
                  (tail := filterTys ts xsMask) dir false hdr hMasks (Tup.units _) hwf_u0 hc_u0
                  with ⟨_, _, hwf_px, hc_px⟩
                let mk : Tup (Arg UnitV) ts → Expr UnitV UnitL _ := fun args =>
                  hdrEmit (tailC := ts) (tailX := filterTys ts xsMask) dir args
                    (tupSelectArgs ts xsMask args) hdr contMasks hMasks
                    (unwrapJoinBody b₁ .dead (someArgsToOpt args) (mkJoin args))
                    (fun r => .jump () r) (fun _ e => .jump () e)
                refine ⟨⟨ih_exit hwf_px (hDex xArgs0) hc_px, trivial⟩,
                  emitLoopCalls mk fun args => ?_⟩
                obtain ⟨_, _, hwf_u, hc_u⟩ := unwrapC .dead (someArgsToOpt args) args
                exact hdrEmit_callsOk dir args (tupSelectArgs ts xsMask args) hdr contMasks hMasks
                  hwf_u (hDex args) hc_u (fun _ => trivial) (fun _ _ _ _ _ _ => trivial)
  | _ => dsimp only [rewriteRotWith]; trivial

mutual
/-- `rewriteRotWith` preserves `Expr.callsOk` unconditionally when `e₁`, `e₂` are `Wf`-related. -/
private theorem rewriteRotWith_callsOk {allowed : List SigEntry} {exits : List Sym} :
    (allowHdr : Bool) → (plan : RotPlan) →
    ∀ {rs : List Ty} {G : Ctx (OptArg UnitV) UnitV} {D : Ctx (RotL UnitV UnitL rs) UnitL}
      {e₁ : Expr (OptArg UnitV) (RotL UnitV UnitL rs) rs} {e₂ : Expr UnitV UnitL rs},
      Wf G D e₁ e₂ → RotCallsL allowed exits D → e₂.callsOk allowed exits →
      (rewriteRotWith allowHdr plan e₁).callsOk allowed exits
  | _, .leaf => fun hwf hD hc => by dsimp only [rewriteRotWith]; exact flatExpr_callsOk hwf hD hc
  | allowHdr, .letP p => fun hwf hD hc => by
    cases hwf with
    | let_ _ hk => dsimp [rewriteRotWith]; exact rewriteRotWith_callsOk allowHdr p (hk _ _) hD hc
    | _ => dsimp only [rewriteRotWith]; trivial
  | allowHdr, .loadP p => fun hwf hD hc => by
    cases hwf with
    | roAddr _ hk =>
      dsimp only [rewriteRotWith]; exact rewriteRotWith_callsOk allowHdr p (hk _ ()) hD hc
    | load _ _ hk =>
      dsimp only [rewriteRotWith]; exact rewriteRotWith_callsOk allowHdr p (hk _ ()) hD hc
    | _ => dsimp only [rewriteRotWith]; trivial
  | allowHdr, .storeP p => fun hwf hD hc => by
    cases hwf with
    | store _ _ hk => dsimp only [rewriteRotWith]; exact rewriteRotWith_callsOk allowHdr p hk hD hc
    | _ => dsimp only [rewriteRotWith]; trivial
  | allowHdr, .callP p => fun hwf hD hc => by
    cases hwf with
    | call _ _ hk =>
      dsimp only [rewriteRotWith]; exact ⟨hc.1, rewriteRotWith_callsOk allowHdr p (hk _ _) hD hc.2⟩
    | callTable _ _ _ hk =>
      dsimp only [rewriteRotWith]; exact ⟨hc.1, rewriteRotWith_callsOk allowHdr p (hk _ _) hD hc.2⟩
    | _ => dsimp only [rewriteRotWith]; trivial
  | allowHdr, .jnzP tp ep => fun hwf hD hc => by
    cases hwf with
    | stackalloc _ _ hbody hk =>
      dsimp only [rewriteRotWith]
      exact ⟨rewriteRotWith_callsOk false tp (hbody (some (.var ())) () (.keep ()) ())
        (CtxPred.cons trivial (CtxPred.nil _)) hc.1,
        rewriteRotWith_callsOk allowHdr ep (hk _ _) hD hc.2⟩
    | jnz _ ht he =>
      dsimp only [rewriteRotWith]; exact ⟨rewriteRotWith_callsOk allowHdr tp ht hD hc.1,
        rewriteRotWith_callsOk allowHdr ep he hD hc.2⟩
    | @jump _ _ _ j₁ _ _ _ hj _ =>
      cases allowHdr <;> (cases tp <;> cases ep <;> dsimp only [rewriteRotWith])
      all_goals first | trivial | (have hdj := CtxPred.mem hD hj; cases j₁ with
        | expandOrKeep _ _ | keep _ | dead => trivial | expand _ => exact hdj _)
    | _ => dsimp only [rewriteRotWith]; cases allowHdr <;> first | trivial |
        (cases tp <;> cases ep <;> trivial)
  | allowHdr, .groupKeep bsP kP => fun hwf hD hc => by
    cases hwf with
    | @group _ _ sig b₁ b₂ _ _ hb hk =>
      dsimp only [rewriteRotWith]
      have hD' := CtxPred.append (rotCallsL_wrapKeepLabels allowed exits (Tup.units sig)) hD
      exact ⟨rewriteKeepB_callsOk allowHdr bsP (b₁ _) (b₂ _) (hb _ (Tup.units sig)) hD' hc.1,
        rewriteRotWith_callsOk allowHdr kP (hk _ (Tup.units sig)) hD' hc.2⟩
    | _ => dsimp only [rewriteRotWith]; trivial
  | allowHdr, .groupRot dir hdr contMasks exitMode contP exitP entryP => fun hwf hD hc => by
    cases hwf with
    | @group _ _ sig b₁ b₂ k₁ k₂ hb hk =>
      cases sig with
      | nil => dsimp only [rewriteRotWith]; trivial
      | cons ts sig' =>
        cases sig' with
        | cons _ _ => dsimp only [rewriteRotWith]; trivial
        | nil =>
          have hbc : ((b₂ ((), ())).get .here (Tup.units ts)).callsOk allowed exits :=
            Blocks.callsOk_get hc.1 .here
          have hDex := CtxPred.append (rotCallsL_exitLabels allowed exits ts ((), ())) hD
          have emitLoopCalls (mk : Tup (Arg UnitV) ts → Expr UnitV UnitL _)
              (hmk : ∀ args, (mk args).callsOk allowed exits) :
              (if isPartialMasks hdr contMasks then
                Expr.group (sig := [rotSig hdr contMasks ts, ts])
                  (fun (_, J_hdr, _) => .cons (fun rotParams => rewriteRotWith true contP
                    (rotBodyExpr dir hdr contMasks b₁ (.expandOrKeep mk J_hdr) rotParams))
                    (.cons (fun hdrParams => mk (toArgTup hdrParams)) .nil))
                  (fun _ => rewriteRotWith allowHdr entryP (k₁ (.expand mk, ())))
              else Expr.group (sig := [rotSig hdr contMasks ts])
                  (fun _ => .cons (fun rotParams => rewriteRotWith allowHdr contP
                    (rotBodyExpr dir hdr contMasks b₁ (.expand mk) rotParams)) .nil)
                  (fun _ => rewriteRotWith allowHdr entryP (k₁ (.expand mk, ())))).callsOk
                allowed exits := by
            have mkDc {D₀ : Ctx (RotL UnitV UnitL _) UnitL} (hD₀ : RotCallsL allowed exits D₀)
                (j : RotL UnitV UnitL _ ts) (hj : j = .expand mk ∨ j = .expandOrKeep mk ()) :
                RotCallsL allowed exits (Tup.zip (as := [ts]) (j, ()) ((), ()) ++ D₀) := by
              intro p hp
              cases hp with
              | head => rcases hj with rfl | rfl <;> exact hmk
              | tail _ hp' => exact hD₀ p hp'
            have mkPeel (j : RotL UnitV UnitL _ ts) := hdrPeel_callsOk (allowed := allowed)
              (exits := exits) (tail := ts) dir true hdr contMasks (Tup.units _) ((hb (j, ())
                ((), ())).get .here (someVarsToOpt (splitTail hdr contMasks (Tup.units _)))
                (Tup.units ts)) hbc
            have hK := rewriteRotWith_callsOk allowHdr entryP (hk (.expand mk, ()) ((), ()))
              (mkDc hD (.expand mk) (.inl rfl)) hc.2
            cases isPartialMasks hdr contMasks
            · simp only [Bool.false_eq_true, ↓reduceIte, Expr.callsOk, Blocks.callsOk]
              rcases mkPeel (.expand mk) with ⟨_, _, hwf_p, hc_p⟩
              exact ⟨⟨rewriteRotWith_callsOk allowHdr contP hwf_p (mkDc hD _ (.inl rfl)) hc_p,
                trivial⟩, hK⟩
            · simp only [↓reduceIte, Expr.callsOk, Blocks.callsOk]
              rcases mkPeel (.expandOrKeep mk ()) with ⟨_, _, hwf_p, hc_p⟩
              exact ⟨⟨rewriteRotWith_callsOk true contP hwf_p (mkDc hD _ (.inr rfl)) hc_p,
                hmk (toArgTup (Tup.units ts)), trivial⟩, hK⟩
          cases exitMode with
          | inline =>
            dsimp only [rewriteRotWith]
            let mk : Tup (Arg UnitV) ts → Expr UnitV UnitL _ := fun args => hdrEmit (tailC := ts)
              (tailX := ts) dir args args hdr contMasks [] ((b₁ (exitLabels ts)).get .here
              (someArgsToOpt args)) (fun r => .jump () r)
              (fun ex _ => rewriteRotWith allowHdr exitP ex)
            exact emitLoopCalls mk fun args => hdrEmit_callsOk dir args args hdr contMasks []
              ((hb (exitLabels ts) ((), ())).get .here _ _) hDex hbc (fun _ => trivial)
              (fun _ _ _ hex hcex _ => rewriteRotWith_callsOk allowHdr exitP hex hDex hcex)
          | wrap xsMask hMasks =>
            dsimp only [rewriteRotWith, Expr.callsOk, Blocks.callsOk]
            rcases hdrPeel_callsOk (allowed := allowed) (exits := exits)
              (tail := filterTys ts xsMask) dir false hdr hMasks (Tup.units _) ((hb (exitLabels ts)
              ((), ())).get .here (tupWiden ts xsMask (splitTail hdr hMasks (Tup.units _)))
              (Tup.units ts)) hbc with ⟨_, _, hwf_px, hc_px⟩
            let mk : Tup (Arg UnitV) ts → Expr UnitV UnitL _ := fun args => hdrEmit (tailC := ts)
              (tailX := filterTys ts xsMask) dir args (tupSelectArgs ts xsMask args) hdr contMasks
              hMasks ((b₁ (exitLabels ts)).get .here (someArgsToOpt args)) (fun r => .jump () r)
              (fun _ e => .jump () e)
            refine ⟨⟨rewriteRotWith_callsOk allowHdr exitP hwf_px hDex hc_px, trivial⟩,
              emitLoopCalls mk fun args => hdrEmit_callsOk dir args (tupSelectArgs ts xsMask args)
                hdr contMasks hMasks ((hb (exitLabels ts) ((), ())).get .here _ _) hDex hbc
                (fun _ => trivial) (fun _ _ _ _ _ _ => trivial)⟩
    | _ => dsimp only [rewriteRotWith]; trivial
  | allowHdr, .groupRotJoin dir hdr contMasks exitMode joinMask joinP contP exitP entryP =>
    fun hwf hD hc => groupRotJoin_callsOk_case allowHdr dir hdr contMasks exitMode joinMask joinP
      contP exitP entryP (rewriteRotWith_callsOk allowHdr joinP)
      (fun a => rewriteRotWith_callsOk a contP) (rewriteRotWith_callsOk allowHdr exitP)
      (rewriteRotWith_callsOk allowHdr entryP) hwf hD hc
where
  rewriteKeepB_callsOk : (allowHdr : Bool) → (ps : List RotPlan) →
      ∀ {rs : List Ty} {G : Ctx (OptArg UnitV) UnitV} {D : Ctx (RotL UnitV UnitL rs) UnitL}
        {sig : List (List Ty)} (bs₁ : Blocks (OptArg UnitV) (RotL UnitV UnitL rs) rs sig)
        (bs₂ : Blocks UnitV UnitL rs sig), WfB G D bs₁ bs₂ → RotCallsL allowed exits D →
        bs₂.callsOk allowed exits →
        (rewriteRotWith.rewriteKeepB allowHdr ps bs₁).callsOk allowed exits
    | allowHdr, [] => fun bs₁ bs₂ hbs hD hcbs => by
      cases hbs with
      | nil => dsimp only [rewriteRotWith.rewriteKeepB, flatExpr.flatBlocks]; simp [Blocks.callsOk]
      | cons hb hbs' =>
        dsimp only [rewriteRotWith.rewriteKeepB, flatExpr.flatBlocks]; simp only [Blocks.callsOk]
        exact ⟨flatExpr_callsOk (hb _ (Tup.units _)) hD hcbs.1,
          rewriteKeepB_callsOk allowHdr [] _ _ hbs' hD hcbs.2⟩
    | allowHdr, p :: ps => fun bs₁ bs₂ hbs hD hcbs => by
      cases hbs with
      | nil => dsimp only [rewriteRotWith.rewriteKeepB]; simp only [Blocks.callsOk]
      | cons hb hbs' =>
        dsimp only [rewriteRotWith.rewriteKeepB]; simp only [Blocks.callsOk]
        exact ⟨rewriteRotWith_callsOk allowHdr p (hb _ (Tup.units _)) hD hcbs.1,
          rewriteKeepB_callsOk allowHdr ps _ _ hbs' hD hcbs.2⟩
end

private theorem rewriteRot_callsOk {allowed : List SigEntry} {exits : List Sym} (plan : RotPlan)
    {rs : List Ty} {G : Ctx (OptArg UnitV) UnitV} {D : Ctx (RotL UnitV UnitL rs) UnitL}
    {e₁ : Expr (OptArg UnitV) (RotL UnitV UnitL rs) rs} {e₂ : Expr UnitV UnitL rs}
    (hwf : Wf G D e₁ e₂) (hD : RotCallsL allowed exits D) (hc : e₂.callsOk allowed exits) :
    (rewriteRot plan e₁).callsOk allowed exits :=
  rewriteRotWith_callsOk false plan hwf hD hc

end RotImpl

open RotImpl LoopRotate

/-! ## Top-level `Func` and `Fn` theorems -/

/-- `Func.loopRotateWithPlan` preserves relational well-formedness `Func.Wf`. -/
theorem Func.loopRotateWithPlan_wf {as rs : List Ty} (plan : RotPlan) {f : Func as rs}
    (hf : f.Wf) : (Func.loopRotateWithPlan plan f).Wf := by
  unfold Func.loopRotateWithPlan; split
  · intro _ _ _ _ xs₁ xs₂
    exact rewriteRot_wf plan (someVarsToOpt_optWfRel xs₁ xs₂) (CtxPred.nil _) (hf _ _ _ _ _ _)
  · exact hf

/-- `Func.loopRotate` preserves `Func.Wf` unconditionally (even without `f.Wf`). -/
theorem Func.loopRotate_wf_uncond {as rs : List Ty} (f : Func as rs)
    (cfg : RotConfig := defaultRotConfig) : (Func.loopRotate f cfg).Wf := by
  unfold Func.loopRotate; dsimp only; split
  · exact Func.loopRotateWithPlan_wf _ (Func.wf_of_denote (reifyFunc f) rfl)
  · exact Func.wf_of_denote (reifyFunc f) rfl

/-- `Func.loopRotate` preserves relational well-formedness `Func.Wf`. -/
theorem Func.loopRotate_wf {as rs : List Ty} {f : Func as rs} (_hf : f.Wf)
    (cfg : RotConfig := defaultRotConfig) : (Func.loopRotate f cfg).Wf :=
  Func.loopRotate_wf_uncond f cfg

/-- `Fn.loopRotate` preserves `Fn.Wf`. -/
theorem Fn.loopRotate_wf (fn : Fn) (cfg : RotConfig := defaultRotConfig) :
    (Fn.loopRotate fn cfg).Wf :=
  Func.loopRotate_wf_uncond fn.body cfg

/-- `Func.loopRotateWithPlan` refines weakest-precondition semantics for any well-formed `f`. -/
theorem Func.loopRotateWithPlan_spec {as rs : List Ty} (plan : RotPlan) {f : Func as rs}
    (hf : f.Wf) {Γ : Env} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.loopRotateWithPlan plan f) xs m Q X := by
  unfold Func.loopRotateWithPlan; split
  · exact rewriteRot_wp plan (hf K (OptArg Val) BoolL _ _ _) (hf K K BoolL BoolL _ _)
      (hf (OptArg Val) Val _ Cont (someVarsToOpt xs) xs) ‹_›
      (by simpa using NoneDeadOpt.append_someVars (CtxPred.nil _) (Tup.levels as 0) xs)
      (by simpa using SomeValEq.append_someVars PassFlatKit.SomeValCtx.nil xs)
      (PassFlatKit.DiagCtx.zip_self _) (fun _ hp => by cases hp) (fun _ hp => by cases hp) m h
  · exact h

/-- `Func.loopRotate` refines `Func.spec` for any well-formed function `f`. -/
theorem Func.loopRotate_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (cfg : RotConfig := defaultRotConfig) {Γ : Env} {xs : Tup Val as} {m : Mem 64}
    {Q : Post rs} {X : XPost} (h : Func.spec Γ f xs m Q X) :
    Func.spec Γ (Func.loopRotate f cfg) xs m Q X := by
  unfold Func.loopRotate; dsimp only; split
  · exact Func.loopRotateWithPlan_spec _ (Func.renorm_wf f) (Func.renorm_spec hf h)
  · exact Func.renorm_spec hf h

/-- `Func.loopRotate` preserves `Func.wp` semantics for any well-formed function `f`. -/
theorem Func.loopRotate_correct {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (cfg : RotConfig := defaultRotConfig) {Γ : Env} {xs : Tup Val as} {m : Mem 64}
    {Q : Post rs} {X : XPost} (h : Func.wp Γ f xs m Q X) :
    Func.wp Γ (Func.loopRotate f cfg) xs m Q X :=
  Func.loopRotate_spec hf cfg h

/-- `Fn.loopRotate` refines `Func.spec` for any well-formed `fn`. -/
theorem Fn.loopRotate_spec {fn : Fn} (hf : fn.Wf) (cfg : RotConfig := defaultRotConfig)
    {Γ : Env} {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (h : Func.spec Γ fn.body xs m Q X) : Func.spec Γ (Fn.loopRotate fn cfg).body xs m Q X :=
  Func.loopRotate_spec hf cfg h

/-- `Func.loopRotateWithPlan` preserves `Expr.callsOk` for any well-formed `f`. -/
theorem Func.loopRotateWithPlan_callsOk {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty} (plan : RotPlan) {f : Func as rs} (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.loopRotateWithPlan plan f) (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk
      allowed exits := by
  unfold Func.loopRotateWithPlan
  cases validateRotPlan plan (f K BoolL (Tup.levels as 0)) as.length with
  | some _ => exact rewriteRot_callsOk plan (hf (OptArg UnitV) UnitV (RotL UnitV UnitL rs) UnitL
      (someVarsToOpt (Tup.units as)) (Tup.units as)) (fun _ hp => by cases hp) hc
  | none => exact hc

/-- `Func.loopRotate` preserves `Expr.callsOk` for any well-formed `f`. -/
theorem Func.loopRotate_callsOk {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf) (cfg : RotConfig := defaultRotConfig)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.loopRotate f cfg) (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk
      allowed exits := by
  unfold Func.loopRotate
  have hRen := (PassFlatKit.Func.renorm_callsOk hf (allowed := allowed) (exits := exits)).2 hc
  split
  · exact Func.loopRotateWithPlan_callsOk _ (Func.wf_of_denote _ rfl) hRen
  · exact hRen

/-- `Fn.loopRotate` preserves `Fn.callsOk` for any well-formed `fn`. -/
theorem Fn.loopRotate_callsOk {allowed : List SigEntry} {exits : List Sym}
    {fn : Fn} (hf : fn.Wf) (cfg : RotConfig := defaultRotConfig)
    (hc : fn.callsOk allowed exits) : (Fn.loopRotate fn cfg).callsOk allowed exits :=
  Func.loopRotate_callsOk hf cfg hc

end LeanQbe.T
