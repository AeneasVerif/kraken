module

public import LeanQbe.T.OptFlatLoop
public import LeanQbe.T.OptFlatLoopLemmas0
import LeanQbe.T.OptFlatLoopLemmas1
import LeanQbe.T.OptFlatLoopLemmas2
import LeanQbe.T.FlatDirectLemmas
import LeanQbe.T.PassFlatKit
import LeanQbe.T.OptFlatSimKit
import LeanQbe.T.LoopRotateLemmas

/-!
# Loop-Rotation Rewriter Equivalence Proofs (`loopRotateFlat_eq`)

Proves exact `=` correspondence (`std3` axioms only) between native `TFlat`
`OptFlatLoop.loopRotateFlat` and `Func.loopRotate`. Re-exports `OptFlatLoopLemmas0` (`licmFlat`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T
namespace OptFlatLoop

open OptFlatPlanKit
open OptFlatSimKit
open LoopRotate

/-! ## 1. Main `rewriteRotWithFlat` Equivalence & `loopRotateFlat_eq` -/

local macro "rot_miss" : tactic =>
  `(tactic| (dsimp only [validateRotPlanWithFlat] at *; contradiction))

mutual
private theorem rewriteRotWithFlat_eq {rs : List Ty} (allowHdr : Bool) :
    (plan : RotPlan) → (tf : TFlat rs) → {Γ : List Ty} → {Δ : List (List Ty)} →
    {vs : List ((t : Ty) × OptArg K t)} → {ls : List ((ts : List Ty) × RotL K KL rs ts)} →
    {inVD inLD outVD outLD : Nat} →
    {inVE : Trie ((t : Ty) × OptArg K t)} →
    {inLE : Trie ((ts : List Ty) × RotLFlat rs ts)} →
    ValEx allowHdr plan tf inVD inLD →
    CtxTypes Γ vs → TrieCtxMatch inVD inVE vs →
    CtxTypes Δ ls → TrieRelMatch (RotLFlatMatch (rs := rs)) inLD inLE ls →
    tf.wfCheck Γ Δ = true →
    toTFlat (rewriteRotWith allowHdr plan (denote (OptArg K) (RotL K KL rs) tf vs ls))
        outVD outLD =
      rewriteRotWithFlat allowHdr plan tf inVD inVE inLD inLE outVD outLD
  | .leaf, tf, Γ, Δ, vs, ls, _, _, _, _, _, _, _, hΓ, hm, hΔ, hrl, hwf => by
    rw [rewriteRotWith.eq_1]
    exact flatExprFlat_both.1 tf () hΓ hΔ hm ⟨hΔ, hrl⟩ hwf
  | .letP p, tf, Γ, Δ, vs, ls, inVD, inLD, outVD, outLD, inVE, inLE,
      hval, hΓ, hm, hΔ, hrl, hwf => by
    rcases hval with ⟨inLEb, hval⟩
    cases tf with
    | let_ op k =>
      rename_i ts
      obtain ⟨ha, hk⟩ := wf_let hwf
      dsimp only [validateRotPlanWithFlat] at hval
      have hval' : ValEx allowHdr p k (inVD + ts.length) inLD := ⟨inLEb, isSome_bind hval⟩
      dsimp only [denote, rewriteRotWithFlat]
      rw [denoteArgs_eq_some_resolveEnvArgs hΓ hm op.args ha, rewriteRotWith.eq_2]
      dsimp only [flatOptOp, toTFlat]
      exact congrArg (TFlat.let_ _) (rewriteRotWithFlat_eq allowHdr p k hval' (CtxTypes.push _ hΓ)
        (trieCtxMatch_insertTupEnv hm (someVarsToOpt (Tup.levels ts outVD))) hΔ hrl hk)
    | _ => rot_miss
  | .loadP p, tf, Γ, Δ, vs, ls, inVD, inLD, outVD, outLD, inVE, inLE,
      hval, hΓ, hm, hΔ, hrl, hwf => by
    rcases hval with ⟨inLEb, hval⟩
    cases tf with
    | load t a k =>
      obtain ⟨ha, hk⟩ := wf_load hwf
      dsimp only [validateRotPlanWithFlat] at hval
      have hval' : ValEx allowHdr p k (inVD + 1) inLD := ⟨inLEb, isSome_bind hval⟩
      dsimp only [denote, rewriteRotWithFlat]
      rw [denoteArg_eq_some_resolveEnvArg hΓ hm a ha, rewriteRotWith.eq_3]; dsimp only [toTFlat]
      exact congrArg (TFlat.load t _) (rewriteRotWithFlat_eq allowHdr p k hval' (.cons hΓ)
        (hm.cons t (some (.var outVD))) hΔ hrl hk)
    | _ => rot_miss
  | .storeP p, tf, Γ, Δ, vs, ls, inVD, inLD, outVD, outLD, inVE, inLE,
      hval, hΓ, hm, hΔ, hrl, hwf => by
    rcases hval with ⟨inLEb, hval⟩
    cases tf with
    | store v a k =>
      obtain ⟨hv, ha, hk⟩ := wf_store hwf
      dsimp only [validateRotPlanWithFlat] at hval
      have hval' : ValEx allowHdr p k inVD inLD := ⟨inLEb, isSome_bind hval⟩
      dsimp only [denote, rewriteRotWithFlat]
      rw [denoteArg_eq_some_resolveEnvArg hΓ hm v hv,
        denoteArg_eq_some_resolveEnvArg hΓ hm a ha, rewriteRotWith.eq_4]
      dsimp only [toTFlat]
      exact congrArg (TFlat.store _ _) (rewriteRotWithFlat_eq allowHdr p k hval' hΓ hm hΔ hrl hk)
    | _ => rot_miss
  | .callP p, tf, Γ, Δ, vs, ls, inVD, inLD, outVD, outLD, inVE, inLE,
      hval, hΓ, hm, hΔ, hrl, hwf => by
    rcases hval with ⟨inLEb, hval⟩
    cases tf with
    | call f bs args k =>
      obtain ⟨ha, hk⟩ := wf_call hwf
      dsimp only [validateRotPlanWithFlat] at hval
      have hval' : ValEx allowHdr p k (inVD + bs.length) inLD := ⟨inLEb, isSome_bind hval⟩
      dsimp only [denote, rewriteRotWithFlat]
      rw [denoteArgs_eq_some_resolveEnvArgs hΓ hm args ha, rewriteRotWith.eq_5]
      dsimp only [toTFlat]
      exact congrArg (TFlat.call f bs _)
        (rewriteRotWithFlat_eq allowHdr p k hval' (CtxTypes.push _ hΓ)
          (trieCtxMatch_insertTupEnv hm (someVarsToOpt (Tup.levels bs outVD))) hΔ hrl hk)
    | _ => rot_miss
  | .jnzP tp ep, tf, Γ, Δ, vs, ls, inVD, inLD, outVD, outLD, inVE, inLE,
      hval, hΓ, hm, hΔ, hrl, hwf => by
    rcases hval with ⟨inLEb, hval⟩
    cases tf with
    | jnz c t e =>
      obtain ⟨hc, ht, he⟩ := wf_jnz hwf
      dsimp only [validateRotPlanWithFlat] at hval
      have htval : ValEx allowHdr tp t inVD inLD := ⟨inLEb, isSome_bind hval⟩
      have heval : ValEx allowHdr ep e inVD inLD := ⟨inLEb, isSome_bind2 hval⟩
      dsimp only [denote, rewriteRotWithFlat]
      rw [denoteArg_eq_some_resolveEnvArg hΓ hm c hc, rewriteRotWith.eq_6]; dsimp only [toTFlat]
      exact congr
        (congrArg (TFlat.jnz _) (rewriteRotWithFlat_eq allowHdr tp t htval hΓ hm hΔ hrl ht))
        (rewriteRotWithFlat_eq allowHdr ep e heval hΓ hm hΔ hrl he)
    | jump j args =>
      cases tp with
      | leaf =>
        cases ep with
        | leaf =>
          obtain ⟨hj, ha⟩ := wf_jump hwf
          obtain ⟨w₁, w₂, hres, hlk, hmrel⟩ := hrl.resolveLabel_rel hΔ hj
          dsimp only [denote, rewriteRotWithFlat]
          rw [hlk, denoteArgs_eq_some_resolveEnvArgs hΓ hm args ha]
          cases allowHdr
          · dsimp only [ite_false]; rw [rewriteRotWith.eq_def]; rfl
          · dsimp only [ite_true]; rw [hres]
            cases w₁ <;> cases w₂ <;> simp only [RotLFlatMatch] at hmrel
            · subst hmrel; rw [rewriteRotWith.eq_9]; rfl
            · rw [rewriteRotWith.eq_8]; exact (hmrel outVD outLD _).symm
            · rcases hmrel with ⟨rfl, _⟩; rw [rewriteRotWith.eq_7]; rfl
            · rw [rewriteRotWith.eq_10]; rfl
        | _ => rot_miss
      | _ => rot_miss
    | _ => rot_miss
  | .groupKeep bsP kP, tf, Γ, Δ, vs, ls, inVD, inLD, outVD, outLD,
      inVE, inLE, hval, hΓ, hm, hΔ, hrl, hwf => by
    rcases hval with ⟨inLEb, hval⟩
    cases tf with
    | group bs k =>
      rename_i sig
      obtain ⟨hb, hk⟩ := wf_group hwf
      dsimp only [validateRotPlanWithFlat] at hval
      have hbsval : ValExB allowHdr bsP bs inVD (inLD + sig.length) := ⟨_, isSome_bind hval⟩
      have hkval : ValEx allowHdr kP k inVD (inLD + sig.length) := ⟨_, isSome_bind2 hval⟩
      dsimp only [denote, rewriteRotWithFlat]; rw [rewriteRotWith.eq_11]; dsimp only [toTFlat]
      have hrl' : TrieRelMatch (RotLFlatMatch (rs := rs)) (inLD + sig.length)
          (insertTupEnv inLD inLE (wrapKeepLabelsFlat (Tup.levels sig outLD)))
          (pushTup (wrapKeepLabels (Tup.levels sig outLD)) ls) :=
        hrl.pushTup (wrapKeepLabelsFlat_rel (Tup.levels sig outLD))
      rw [rewriteKeepBFlat_eq allowHdr bsP bs hbsval hΓ hm (CtxTypes.push _ hΔ) hrl' hb,
        rewriteRotWithFlat_eq allowHdr kP k hkval hΓ hm (CtxTypes.push _ hΔ) hrl' hk]
    | _ => rot_miss
  | .groupRot dir hdr contMasks exitMode contP exitP entryP, tf,
      Γ, Δ, vs, ls, inVD, inLD, outVD, outLD, inVE, inLE, hval, hΓ, hm, hΔ, hrl, hwf => by
    rcases hval with ⟨inLEb, hval⟩
    cases tf with
    | group bs k =>
      rename_i sig
      cases sig with
      | nil => cases bs; dsimp only [validateRotPlanWithFlat] at hval; contradiction
      | cons ts sig' =>
        cases sig' with
        | cons _ _ =>
          cases bs; rename_i bs'; cases bs'
          dsimp only [validateRotPlanWithFlat] at hval; contradiction
        | nil =>
          cases bs with
          | cons b bs' =>
            cases bs'
            obtain ⟨hb0, hk0⟩ := wf_group hwf; obtain ⟨hb1, _⟩ := wf_cons hb0
            cases hvhT : validateHdrFlat hdr b (inVD + ts.length) (inLD + 1)
                (inLEb.insert inLD ⟨ts, true⟩) with
            | none =>
              dsimp only [validateRotPlanWithFlat] at hval; rw [hvhT] at hval; contradiction
            | some valT =>
              rcases valT with ⟨sh, armT, armE, nv'⟩
              have ⟨shF, armTF, armEF, nv'F, hvhF⟩ : ∃ shF armTF armEF nv'F,
                  validateHdrFlat hdr b (inVD + ts.length) (inLD + 1)
                    (inLEb.insert inLD ⟨ts, false⟩) = some (shF, armTF, armEF, nv'F) := by
                cases hF : validateHdrFlat hdr b (inVD + ts.length) (inLD + 1)
                    (inLEb.insert inLD ⟨ts, false⟩) with
                | none =>
                  dsimp only [validateRotPlanWithFlat] at hval
                  rw [hvhT, hF] at hval; contradiction
                | some valF =>
                  rcases valF with ⟨shF, armTF, armEF, nv'F⟩
                  exact ⟨shF, armTF, armEF, nv'F, rfl⟩
              obtain ⟨hsc_val, hsx_val, hse_val⟩ := valEx_groupRot hvhT hvhF hval
              let hrl_dead : TrieRelMatch (RotLFlatMatch (rs := rs)) (inLD + 1)
                  (inLE.insert inLD ⟨ts, .dead⟩) (⟨ts, .dead⟩ :: ls) := hrl.cons trivial
              let hΔ_b : CtxTypes (ts :: Δ) (⟨ts, RotL.dead⟩ :: ls) :=
                CtxTypes.cons (v := RotL.dead) hΔ
              let emitLoopOk (outLD_l : Nat)
                  (mkHdrCont : KL (rotSig hdr contMasks ts) → Tup (Arg K) ts → Expr K KL rs)
                  (mkHdrContFlat : Nat → Nat → Nat → Tup (Arg K) ts → TFlat rs)
                  (hmk : ∀ J_rot curVD curLD args,
                    mkHdrContFlat J_rot curVD curLD args =
                      toTFlat (mkHdrCont J_rot args) curVD curLD) :
                  toTFlat
                    (if isPartialMasks hdr contMasks = true then
                      Expr.group (sig := [rotSig hdr contMasks ts, ts])
                        (fun Js =>
                          Blocks.cons
                            (fun rotParams => rewriteRotWith true contP
                              (rotBodyExpr dir hdr contMasks
                                (fun Js' => Blocks.cons (fun xs => denote _ _ b (pushTup xs vs)
                                  (⟨ts, Js'.1⟩ :: ls)) .nil)
                                (RotL.expandOrKeep (mkHdrCont Js.1) Js.2.1) rotParams))
                            (Blocks.cons
                              (fun hdrParams => mkHdrCont Js.1 (toArgTup hdrParams)) .nil))
                        (fun Js =>
                          rewriteRotWith allowHdr entryP
                            (denote _ _ k vs (⟨ts, RotL.expand (mkHdrCont Js.1)⟩ :: ls)))
                    else
                      Expr.group (sig := [rotSig hdr contMasks ts])
                        (fun Js =>
                          Blocks.cons
                            (fun rotParams => rewriteRotWith allowHdr contP
                              (rotBodyExpr dir hdr contMasks
                                (fun Js' => Blocks.cons (fun xs => denote _ _ b (pushTup xs vs)
                                  (⟨ts, Js'.1⟩ :: ls)) .nil)
                                (RotL.expand (mkHdrCont Js.1)) rotParams))
                            .nil)
                        (fun Js =>
                          rewriteRotWith allowHdr entryP
                            (denote _ _ k vs (⟨ts, RotL.expand (mkHdrCont Js.1)⟩ :: ls))))
                    outVD outLD_l =
                  (if isPartialMasks hdr contMasks then
                    let J_rot := outLD_l
                    let J_hdr := outLD_l + 1
                    let outLD' := outLD_l + 2
                    let rotParams := Tup.levels (rotSig hdr contMasks ts) outVD
                    let outVD_b0 := outVD + (rotSig hdr contMasks ts).length
                    let xs := splitTail hdr contMasks rotParams
                    let b0 := match hdrPeelFlat dir true hdr contMasks rotParams b
                        (inVD + ts.length) (insertTupEnv inVD inVE (someVarsToOpt xs)) with
                      | some (arm, iv', ie') =>
                        rewriteRotWithFlat true contP arm iv' ie'
                          (inLD + 1)
                          (inLE.insert inLD ⟨ts, .expandOrKeep (mkHdrContFlat J_rot) J_hdr⟩)
                          outVD_b0 outLD'
                      | none => .hlt
                    let hdrParams := Tup.levels ts outVD
                    let b1 := mkHdrContFlat J_rot (outVD + ts.length) outLD' (toArgTup hdrParams)
                    .group (sig := [rotSig hdr contMasks ts, ts]) (.cons b0 (.cons b1 .nil))
                      (rewriteRotWithFlat allowHdr entryP k inVD inVE
                        (inLD + 1) (inLE.insert inLD ⟨ts, .expand (mkHdrContFlat J_rot)⟩)
                        outVD outLD')
                  else
                    let J_rot := outLD_l
                    let outLD' := outLD_l + 1
                    let rotParams := Tup.levels (rotSig hdr contMasks ts) outVD
                    let outVD_b0 := outVD + (rotSig hdr contMasks ts).length
                    let xs := splitTail hdr contMasks rotParams
                    let b0 := match hdrPeelFlat dir true hdr contMasks rotParams b
                        (inVD + ts.length) (insertTupEnv inVD inVE (someVarsToOpt xs)) with
                      | some (arm, iv', ie') =>
                        rewriteRotWithFlat allowHdr contP arm iv' ie'
                          (inLD + 1) (inLE.insert inLD ⟨ts, .expand (mkHdrContFlat J_rot)⟩)
                          outVD_b0 outLD'
                      | none => .hlt
                    .group (sig := [rotSig hdr contMasks ts]) (.cons b0 .nil)
                      (rewriteRotWithFlat allowHdr entryP k inVD inVE
                        (inLD + 1) (inLE.insert inLD ⟨ts, .expand (mkHdrContFlat J_rot)⟩)
                        outVD outLD')) := by
                let rotParams := Tup.levels (rotSig hdr contMasks ts) outVD
                let xs := splitTail hdr contMasks rotParams
                have hpeel := hdrPeelFlat_of_validateHdr dir true hdr contMasks rotParams b
                  (Γ := pushTypes ts Γ) (Δ := [ts] ++ Δ)
                  (vs := pushTup (someVarsToOpt xs) vs) (inVD := inVD + ts.length)
                  (inVE := insertTupEnv inVD inVE (someVarsToOpt xs))
                  hvhT (CtxTypes.push _ hΓ) (trieCtxMatch_insertTupEnv hm _) hb1
                rcases hpeel with ⟨iv', ie', Γ', vs', hiv', hpeel_eq, hΓ', hm', hwf', hpeel_den⟩
                subst hiv'
                have htrue_eq : (true == dir) = dir := by cases dir <;> rfl
                simp only [htrue_eq] at hpeel_eq hwf' hpeel_den
                split
                · rename_i hpart
                  dsimp only [toTFlat, toTBlocks, Tup.levels, pushTup]
                  have hlen2 : [rotSig hdr contMasks ts, ts].length = 2 := rfl
                  rw [hlen2, hpeel_eq]; simp only [rotBodyExpr, Blocks.get]
                  let J_rot := outLD_l; let J_hdr := outLD_l + 1; let outLD' := outLD_l + 2
                  have hlbl_ek : TrieRelMatch (RotLFlatMatch (rs := rs)) (inLD + 1)
                      (inLE.insert inLD ⟨ts, .expandOrKeep (mkHdrContFlat J_rot) J_hdr⟩)
                      (⟨ts, RotL.expandOrKeep (mkHdrCont J_rot) J_hdr⟩ :: ls) :=
                    hrl.cons ⟨rfl, hmk J_rot⟩
                  have hlbl_ex : TrieRelMatch (RotLFlatMatch (rs := rs)) (inLD + 1)
                      (inLE.insert inLD ⟨ts, .expand (mkHdrContFlat J_rot)⟩)
                      (⟨ts, RotL.expand (mkHdrCont J_rot)⟩ :: ls) := hrl.cons (hmk J_rot)
                  have hsc_val' : ValEx true contP (if dir then armT else armE)
                      (inVD + ts.length + hdrStepCount hdr) (inLD + 1) := by
                    simpa [hpart] using hsc_val
                  have hb0 := rewriteRotWithFlat_eq true contP _ hsc_val' hΓ' hm'
                    (CtxTypes.cons (v := RotL.expandOrKeep (mkHdrCont J_rot) J_hdr) hΔ)
                    hlbl_ek hwf'
                    (outVD := outVD + (rotSig hdr contMasks ts).length) (outLD := outLD')
                  have hden0 := hpeel_den
                    (⟨ts, RotL.expandOrKeep (mkHdrCont J_rot) J_hdr⟩ :: ls)
                    (CtxTypes.cons (v := RotL.expandOrKeep (mkHdrCont J_rot) J_hdr) hΔ)
                  have hk := rewriteRotWithFlat_eq allowHdr entryP k hse_val hΓ hm
                    (CtxTypes.cons (v := RotL.expand (mkHdrCont J_rot)) hΔ)
                    hlbl_ex hk0 (outVD := outVD) (outLD := outLD')
                  have hb1' : toTFlat (mkHdrCont J_rot (toArgTup (Tup.levels ts outVD)))
                      (outVD + ts.length) outLD' =
                      mkHdrContFlat J_rot (outVD + ts.length) outLD'
                        (toArgTup (Tup.levels ts outVD)) :=
                    (hmk J_rot (outVD + ts.length) outLD' _).symm
                  dsimp only [J_rot, J_hdr, outLD', rotParams, xs] at hden0 hb0 hb1' hk
                  rw [hden0, hb0, hb1', hk]
                · rename_i hpart
                  dsimp only [toTFlat, toTBlocks, Tup.levels, pushTup]
                  have hlen1 : [rotSig hdr contMasks ts].length = 1 := rfl
                  rw [hlen1, hpeel_eq]; simp only [rotBodyExpr, Blocks.get]
                  let J_rot := outLD_l; let outLD' := outLD_l + 1
                  have hlbl_ex : TrieRelMatch (RotLFlatMatch (rs := rs)) (inLD + 1)
                      (inLE.insert inLD ⟨ts, .expand (mkHdrContFlat J_rot)⟩)
                      (⟨ts, RotL.expand (mkHdrCont J_rot)⟩ :: ls) := hrl.cons (hmk J_rot)
                  have hpartF : isPartialMasks hdr contMasks = false := by
                    cases hm0 : isPartialMasks hdr contMasks <;> simp_all
                  have hsc_val' : ValEx allowHdr contP (if dir then armT else armE)
                      (inVD + ts.length + hdrStepCount hdr) (inLD + 1) := by
                    simpa [hpartF, Bool.or_false] using hsc_val
                  have hb0 := rewriteRotWithFlat_eq allowHdr contP _ hsc_val' hΓ' hm'
                    (CtxTypes.cons (v := RotL.expand (mkHdrCont J_rot)) hΔ)
                    hlbl_ex hwf' (outVD := outVD + (rotSig hdr contMasks ts).length)
                    (outLD := outLD')
                  have hden0 := hpeel_den (⟨ts, RotL.expand (mkHdrCont J_rot)⟩ :: ls)
                    (CtxTypes.cons (v := RotL.expand (mkHdrCont J_rot)) hΔ)
                  have hk := rewriteRotWithFlat_eq allowHdr entryP k hse_val hΓ hm
                    (CtxTypes.cons (v := RotL.expand (mkHdrCont J_rot)) hΔ)
                    hlbl_ex hk0 (outVD := outVD) (outLD := outLD')
                  dsimp only [J_rot, outLD', rotParams, xs] at hden0 hb0 hk
                  rw [hden0, hb0, hk]
              cases exitMode with
              | inline =>
                dsimp only [denote, denoteB, rewriteRotWithFlat]
                rw [rewriteRotWith.eq_12]; simp only [Blocks.get, exitLabels, pushTup]
                refine emitLoopOk outLD
                  (fun J_rot args => hdrEmit dir args args hdr contMasks []
                    (denote (OptArg K) (RotL K KL rs) b (pushTup (someArgsToOpt args) vs)
                      (⟨ts, RotL.dead⟩ :: ls))
                    (fun rotArgs => Expr.jump J_rot rotArgs)
                    (fun exitExpr _ => rewriteRotWith allowHdr exitP exitExpr))
                  (fun J_rot curVD curLD args =>
                    hdrEmitFlat dir args args hdr contMasks [] b (inVD + ts.length)
                      (insertTupEnv inVD inVE (someArgsToOpt args))
                      (inLD + 1) (inLE.insert inLD ⟨ts, .dead⟩) curVD curLD
                      (fun od rotArgs => TFlat.jump (idxLabel curLD J_rot) (idxArgs od rotArgs))
                      (fun ex iv ie od _ => rewriteRotWithFlat allowHdr exitP ex iv ie
                        (inLD + 1) (inLE.insert inLD ⟨ts, .dead⟩) od curLD)) ?_
                intro J_rot curVD curLD args
                symm
                refine hdrEmitFlat_eq dir args args hdr contMasks [] b hvhF (CtxTypes.push _ hΓ)
                  (trieCtxMatch_insertTupEnv hm _) hΔ_b hrl_dead hb1 _ _ (fun _ _ => rfl) _ _ ?_
                intro iv' ie' Γ' vs' od _ hiv' hΓ' hm' hwf'; subst hiv'
                exact rewriteRotWithFlat_eq allowHdr exitP _ hsx_val hΓ' hm' hΔ_b hrl_dead hwf'
              | wrap xsMask hMasks =>
                dsimp only [denote, denoteB, rewriteRotWithFlat]
                rw [rewriteRotWith.eq_13]; dsimp only [toTFlat, toTBlocks, Tup.levels]
                let J_exit := outLD
                let exitParams := Tup.levels (exitSig hdr hMasks xsMask ts) outVD
                let xsTail := splitTail hdr hMasks exitParams
                let xsOpt := tupWiden ts xsMask xsTail
                have hpeel := hdrPeelFlat_of_validateHdr dir false hdr hMasks exitParams b
                  (Γ := pushTypes ts Γ) (Δ := [ts] ++ Δ)
                  (vs := pushTup xsOpt vs) (inVD := inVD + ts.length)
                  (inVE := insertTupEnv inVD inVE xsOpt)
                  hvhF (CtxTypes.push _ hΓ) (trieCtxMatch_insertTupEnv hm _) hb1
                rcases hpeel with ⟨iv', ie', Γ', vs', hiv', hpeel_eq, hΓ', hm', hwf', hpeel_den⟩
                subst hiv'
                have hfalse_eq : (false == dir) = !dir := by cases dir <;> rfl
                have hif_eq : (if !dir then armTF else armEF) = (if dir then armEF else armTF) :=
                  by cases dir <;> rfl
                simp only [hfalse_eq, hif_eq] at hpeel_eq hwf' hpeel_den
                rw [hpeel_eq]; simp only [Blocks.get, exitLabels, pushTup]
                have hden_ex := hpeel_den (⟨ts, RotL.dead⟩ :: ls) hΔ_b
                have hex_rw := rewriteRotWithFlat_eq allowHdr exitP _ hsx_val hΓ' hm' hΔ_b
                  hrl_dead hwf' (outVD := outVD + (exitSig hdr hMasks xsMask ts).length)
                  (outLD := outLD + 1)
                have heloop := emitLoopOk (outLD + 1)
                  (fun J_rot args => hdrEmit dir args (tupSelectArgs ts xsMask args) hdr
                    contMasks hMasks
                    (denote (OptArg K) (RotL K KL rs) b (pushTup (someArgsToOpt args) vs)
                      (⟨ts, RotL.dead⟩ :: ls))
                    (fun rotArgs => Expr.jump J_rot rotArgs)
                    (fun _ exArgs => Expr.jump J_exit exArgs))
                  (fun J_rot curVD curLD args =>
                    hdrEmitFlat (tailC := ts) (tailX := filterTys ts xsMask)
                      dir args (tupSelectArgs ts xsMask args) hdr contMasks hMasks b
                      (inVD + ts.length) (insertTupEnv inVD inVE (someArgsToOpt args))
                      (inLD + 1) (inLE.insert inLD ⟨ts, .dead⟩) curVD curLD
                      (fun od rotArgs => TFlat.jump (idxLabel curLD J_rot) (idxArgs od rotArgs))
                      (fun _ _ _ od exArgs =>
                        TFlat.jump (idxLabel curLD J_exit) (idxArgs od exArgs))) ?_
                · exact congr (congrArg TFlat.group
                    (congrArg (TBlocks.cons · .nil) (hden_ex ▸ hex_rw))) heloop
                · intro J_rot curVD curLD args
                  symm
                  exact hdrEmitFlat_eq dir args (tupSelectArgs ts xsMask args) hdr contMasks
                    hMasks b hvhF (CtxTypes.push _ hΓ) (trieCtxMatch_insertTupEnv hm _) hΔ_b
                    hrl_dead hb1 _ _ (fun _ _ => rfl) _ _ (fun _ _ _ _ _ _ _ _ _ _ => rfl)
    | _ => dsimp only [validateRotPlanWithFlat] at hval; contradiction
  | .groupRotJoin dir hdr contMasks exitMode joinMask joinP contP exitP entryP, tf,
      Γ, Δ, vs, ls, inVD, inLD, outVD, outLD, inVE, inLE, hval, hΓ, hm, hΔ, hrl, hwf =>
    groupRotJoinFlat_eq allowHdr dir hdr contMasks exitMode joinMask joinP contP exitP entryP
      (fun tf => rewriteRotWithFlat_eq allowHdr joinP tf)
      (fun allow' => fun tf => rewriteRotWithFlat_eq allow' contP tf)
      (fun tf => rewriteRotWithFlat_eq allowHdr exitP tf)
      (fun tf => rewriteRotWithFlat_eq allowHdr entryP tf)
      tf hval hΓ hm hΔ hrl hwf

private theorem rewriteKeepBFlat_eq {rs : List Ty} (allowHdr : Bool) :
    (ps : List RotPlan) → {sig : List (List Ty)} → (tb : TBlocks rs sig) →
    {Γ : List Ty} → {Δ : List (List Ty)} →
    {vs : List ((t : Ty) × OptArg K t)} → {ls : List ((ts : List Ty) × RotL K KL rs ts)} →
    {inVD inLD outVD outLD : Nat} →
    {inVE : Trie ((t : Ty) × OptArg K t)} →
    {inLE : Trie ((ts : List Ty) × RotLFlat rs ts)} →
    ValExB allowHdr ps tb inVD inLD →
    CtxTypes Γ vs → TrieCtxMatch inVD inVE vs →
    CtxTypes Δ ls → TrieRelMatch (RotLFlatMatch (rs := rs)) inLD inLE ls →
    tb.wfCheck Γ Δ = true →
    toTBlocks (rewriteRotWith.rewriteKeepB allowHdr ps
        (denoteB (OptArg K) (RotL K KL rs) tb vs ls)) outVD outLD =
      rewriteRotWithFlat.rewriteKeepBFlat allowHdr ps tb inVD inVE inLD inLE outVD outLD
  | [], _, tb, _, _, _, _, _, _, _, _, _, _, _, hΓ, hm, hΔ, hrl, hwf => by
    rw [rewriteRotWith.rewriteKeepB.eq_1]
    exact flatExprFlat_both.2 tb () hΓ hΔ hm ⟨hΔ, hrl⟩ hwf
  | _ :: _, _, .nil, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    dsimp only [denoteB, rewriteRotWithFlat.rewriteKeepBFlat]
    rw [rewriteRotWith.rewriteKeepB.eq_3]; rfl
  | p :: ps, _, .cons (ts := ts) b bs, Γ, Δ, vs, ls, inVD, inLD, outVD, outLD, inVE, inLE,
      hval, hΓ, hm, hΔ, hrl, hwf => by
    obtain ⟨hb, hbs⟩ := wf_cons hwf
    rcases hval with ⟨inLEb, hval⟩
    dsimp only [validateRotPlanWithFlat.validateKeepBFlat] at hval
    have hp_val : ValEx allowHdr p b (inVD + ts.length) inLD := ⟨inLEb, isSome_bind hval⟩
    have hps_val : ValExB allowHdr ps bs inVD inLD := ⟨inLEb, isSome_bind2 hval⟩
    dsimp only [denoteB, rewriteRotWithFlat.rewriteKeepBFlat, toTBlocks]
    rw [rewriteRotWith.rewriteKeepB.eq_2]
    exact congr (congrArg TBlocks.cons
      (rewriteRotWithFlat_eq allowHdr p b hp_val (CtxTypes.push _ hΓ)
        (trieCtxMatch_insertTupEnv hm (someVarsToOpt (Tup.levels ts outVD))) hΔ hrl hb))
      (rewriteKeepBFlat_eq allowHdr ps bs hps_val hΓ hm hΔ hrl hbs)
end

/-- `loopRotateFlat as tf cfg = reifyFunc (Func.loopRotate (denoteFunc tf) cfg)`
under `wfCheck = true`. -/
theorem loopRotateFlat_eq {as rs : List Ty} (tf : TFlat rs)
    (cfg : LoopRotate.RotConfig := LoopRotate.defaultRotConfig)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    loopRotateFlat as tf cfg = reifyFunc (Func.loopRotate (denoteFunc (as := as) tf) cfg) := by
  dsimp only [loopRotateFlat, Func.loopRotate]
  have hr : reifyFunc (denoteFunc (as := as) tf) = tf := reifyFunc_denoteFunc_eq tf hwf
  rw [hr]
  split
  · dsimp only [Func.loopRotateWithPlan]
    have hval := validateRotPlanWithFlat_eq false (LoopRotate.buildRotPlan (as := as) cfg tf) tf
      (CtxTypes.push _ .nil) (CtxLevels.pushTup CtxLevels.nil) .nil .empty hwf
    simp only [pushTup_length, List.length_nil, Nat.zero_add] at hval
    change validateRotPlan (LoopRotate.buildRotPlan (as := as) cfg tf)
      (denoteFunc (as := as) tf K BoolL (Tup.levels as 0)) as.length =
      validateRotPlanFlat (LoopRotate.buildRotPlan (as := as) cfg tf) tf as.length at hval
    rw [hval]
    split
    · rename_i _ hsome
      rw [hsome]
      dsimp only [reifyFunc, denoteFunc, rewriteRot]
      have hvalEx : ValEx false (LoopRotate.buildRotPlan (as := as) cfg tf) tf as.length 0 :=
        ⟨.empty, by dsimp only [validateRotPlanFlat] at hsome; rw [hsome]; rfl⟩
      have hm0 :=
        trieCtxMatch_insertTupEnv (W := OptArg K) .empty (someVarsToOpt (Tup.levels as 0))
      rw [Nat.zero_add] at hm0
      have hrw := rewriteRotWithFlat_eq false (LoopRotate.buildRotPlan (as := as) cfg tf) tf
        hvalEx (CtxTypes.push _ .nil) hm0 .nil (.empty _) hwf (outVD := as.length) (outLD := 0)
      simpa using hrw.symm
    · rename_i _ hnone; rw [hnone]; exact hr.symm
  · exact hr.symm

/-- `denoteFunc (loopRotateFlat as tf cfg) = Func.loopRotate (denoteFunc tf) cfg`
under `wfCheck = true`. -/
theorem denoteFunc_loopRotateFlat {as rs : List Ty} (tf : TFlat rs)
    (cfg : LoopRotate.RotConfig := LoopRotate.defaultRotConfig)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    denoteFunc (as := as) (loopRotateFlat as tf cfg) =
      Func.loopRotate (denoteFunc (as := as) tf) cfg :=
  denoteFunc_of_flat_eq (flat := fun tf => loopRotateFlat as tf cfg)
    (phoas := fun f => Func.loopRotate f cfg) (fun hf => Func.loopRotate_wf hf cfg) tf hwf
    (loopRotateFlat_eq tf cfg hwf)

/-- `loopRotateFlat` preserves `wfCheck`. -/
theorem loopRotateFlat_wfCheck {as rs : List Ty} (tf : TFlat rs)
    (cfg : LoopRotate.RotConfig := LoopRotate.defaultRotConfig)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    (loopRotateFlat as tf cfg).wfCheck (pushTypes as []) [] = true :=
  wfCheck_of_flat_eq (flat := fun tf => loopRotateFlat as tf cfg)
    (phoas := fun f => Func.loopRotate f cfg) (fun hf => Func.loopRotate_wf hf cfg) tf hwf
    (loopRotateFlat_eq tf cfg hwf)

/-- `(loopRotateFlatFn f cfg).toFn = ⟨f.name, f.as, f.rs, Func.loopRotate f.toFn.body cfg⟩`
under `wfCheck = true`. -/
theorem loopRotateFlatFn_toFn (f : TFlatFn) (hwf : f.wfCheck = true)
    (cfg : LoopRotate.RotConfig := LoopRotate.defaultRotConfig) :
    (loopRotateFlatFn f cfg).toFn = ⟨f.name, f.as, f.rs, Func.loopRotate f.toFn.body cfg⟩ := by
  dsimp only [TFlatFn.toFn, loopRotateFlatFn]; rw [denoteFunc_loopRotateFlat f.body cfg hwf]

/-- `loopRotateFlatFn` preserves `TFlatFn.wfCheck`. -/
theorem loopRotateFlatFn_wfCheck (f : TFlatFn) (hwf : f.wfCheck = true)
    (cfg : LoopRotate.RotConfig := LoopRotate.defaultRotConfig) :
    (loopRotateFlatFn f cfg).wfCheck = true :=
  loopRotateFlat_wfCheck f.body cfg hwf

end OptFlatLoop
end LeanQbe.T