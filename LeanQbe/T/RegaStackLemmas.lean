/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.RegaStack
public import LeanQbe.T.RegaLabClean
public import LeanQbe.T.RegaStackLemmasBase
import LeanQbe.T.RegaProofKit
import LeanQbe.T.RegaLemmas1
import LeanQbe.T.RegaLemmas2
import LeanQbe.T.RegaLemmas4
import LeanQbe.T.RegaLemmas4Base
import LeanQbe.T.RegaLemmasRemat
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.FcFields
import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.Tactic
/-!
# Soundness & Label-Cleanliness of Stack-Argument Lowering (`LeanQbe.T.RegaStackLemmas`)
Re-exports `LeanQbe.T.RegaStackLemmasBase` (labels & outgoing stack calls) and proves
`Wf.induct` soundness of `lowerExprStack`, `lowerBlocksStack`, and `lowerFnStack_tables_ro_correct`.
-/
set_option autoImplicit false
namespace LeanQbe.T
namespace Rega
open Std Std.ExtHashMap
open StackBase
section StackCore
variable {T : Target} {host : T.mach.Host} {post : T.mach.State → Prop}
  {hints : T.toIsa.Hints} {E : Ext} {tables : List CallTable} {ro : RoState} {usesYmm : Bool}
  {Γ : Env} {fn : Sym} {s₀ : T.mach.MData} {ra : T.mach.Addr} {n nX k_in : Nat}
  {Rf : Mem 64 → Prop} {bound : Sym → Nat} {rs : List Ty} {Q : Post rs} {X : XPost}
/-! ## 6. `Wf.induct` Soundness of `lowerExprStack` & `lowerBlocksStack` -/
private def MotiveStack (T : Target) (host : T.mach.Host) (hints : T.toIsa.Hints) (E : Ext) (tables
    : List CallTable) (ro : RoState) (Γ : Env) (fn : Sym) (s₀ : T.mach.MData) (ra : T.mach.Addr) (n
    nX k_in : Nat) (Rf : Mem 64 → Prop) {rs : List Ty} (Q : Post rs) (X : XPost) (usesYmm : Bool) (G
    : VCtx) (D : Ctx Cont LNat) (e₁ : Expr Val Cont rs) (e₂ : Expr VNat LNat rs) : Prop :=
  let h' := (hL hints); let E' := effExtStack T.toIsa hints E tables k_in
  let zl := isZeroLeafStack T.toIsa hints E tables k_in
  ∀ (nv nl ip : Nat) (st : SymState T.toIsa) (ft : Option Nat) (fwd : Trie Nat)
    (fwdTgts : Trie Bool) (spCur : Nat) (Rest : Mem 64 → Prop) (Q_cur : Post rs) (X_cur : XPost)
    (c : List T.Directive) (nv' nl' ip' k : Nat) (s : T.mach.MData) (σ : List (BitVec 64))
    (m : Mem 64),
  lowerExprStack T.toIsa hints E fn e₂ nv nl ip st ft fwd fwdTgts tables usesYmm spCur k_in =
    .ok (c, nv', nl', ip') →
  c.IsInfixAt (T.mach.prog host) k → FT T host fn ft (k + c.length) →
  FwdBound nl fwd fwdTgts → DScope nl D → SlabRec T h' E' [] s₀ Rf Q X spCur Rest Q_cur X_cur →
  DOk T host h' E' [] fn s₀ ra n nX (Eq ro.mem ⋆ Rf)
    (Eq ro.mem ⋆ RfAt T h' s₀ zl spCur Rest) Q X fwd G D →
  Agree T G nv st s σ → MemDefsOk G (roLoadMem ro.mem m) nv st.memDefs →
  Inv T h' s₀ ra n (Eq ro.mem ⋆ RfAt T h' s₀ zl spCur Rest) m s σ zl → wpRo ro Γ Q_cur X_cur e₁ m →
  T.mach.Run host k s (FnPost T host s₀ ra n nX (Eq ro.mem ⋆ Rf) Q X)
private theorem lowerBlocksStack_labelPos {I : Isa} {h : I.Hints} {E : Ext} {tables : List
    CallTable} {usesYmm : Bool} {k_in : Nat} {fn : Sym} {prog : List I.Directive} : ∀ {sig : List
    (List Ty)} (bs : Blocks VNat LNat rs sig) {lid nv nl ip : Nat} {defs : Trie DefFact} {vw : Trie
    SlotWidth} {ft : Option Nat} {fwd : Trie Nat} {fwdTgts : Trie Bool} {spCur : Nat} {cb : List
    I.Directive} {nv' nl' ip' kb : Nat}, lowerBlocksStack I h E fn bs lid nv nl ip defs vw ft fwd
    fwdTgts tables usesYmm spCur k_in = .ok (cb, nv', nl', ip') → cb.IsInfixAt prog kb → (∀ i, i <
    sig.length → fwd.find? (lid + i) = none → ∃ k : Nat, prog[k]? = some (I.frame.label (lname fn
    (lid + i)))) ∧ ((∀ j, ft = some j → prog[kb + cb.length]? = some (I.frame.label (lname fn j))) →
    ∀ j, firstNonFwd fwd bs lid ft = some j → prog[kb]? = some (I.frame.label (lname fn j))) := by
  intro sig; induction sig with
  | nil =>
    intro bs lid nv nl ip defs vw ft fwd fwdTgts spCur cb nv' nl' ip' kb hl _; cases bs
    dsimp only [lowerBlocksStack] at hl
    simp only [Except.ok.injEq, Prod.mk.injEq] at hl; obtain ⟨rfl, -⟩ := hl
    exact ⟨fun _ hi _ => absurd hi (Nat.not_lt_zero _),
      fun hft j hj => by dsimp only [firstNonFwd] at hj; simpa [Nat.add_zero] using hft j hj⟩
  | cons ts sig ih =>
    intro bs lid nv nl ip defs vw ft fwd fwdTgts spCur cb nv' nl' ip' kb hl hc
    cases bs with
    | cons b bs =>
    cases hfw : fwd.find? lid with
    | some _ =>
      refine lowerBlocksStack_cons_some_elim hfw hl fun _ _ _ hr => ?_; have ih1 := ih bs hr hc
      refine ⟨fun i hi hni => ?_, fun hft j hj => by
        dsimp only [firstNonFwd] at hj; rw [hfw] at hj; exact ih1.2 hft j hj⟩
      cases i with
      | zero => rw [Nat.add_zero, hfw] at hni; cases hni
      | succ i =>
        obtain ⟨k, hk⟩ := ih1.1 i (Nat.lt_of_succ_lt_succ hi) (by rwa [Nat.add_right_comm lid 1 i])
        exact ⟨k, by rwa [Nat.add_right_comm lid 1 i] at hk⟩
    | none =>
      refine lowerBlocksStack_cons_none_elim hfw hl fun _ _ _ _ _ _ _ cr _ _ _ _ _ hr hceq => ?_
      subst hceq; have hhead := (List.IsInfixAt.cons (List.IsInfixAt.append hc).1).1
      have ih1 := ih bs hr (List.IsInfixAt.append hc).2
      refine ⟨fun i hi hni => ?_, fun _ j hj => by
        dsimp only [firstNonFwd] at hj; rw [hfw] at hj; cases hj; exact hhead⟩
      cases i with
      | zero => exact ⟨kb, by simpa using hhead⟩
      | succ i =>
        obtain ⟨k, hk⟩ := ih1.1 i (Nat.lt_of_succ_lt_succ hi) (by rwa [Nat.add_right_comm lid 1 i])
        exact ⟨k, by rwa [Nat.add_right_comm lid 1 i] at hk⟩
private def defaultValTup_s : (ts : List Ty) → Tup Val ts
  | [] => () | _ :: ts => (default, defaultValTup_s ts)
private def RawJumpOk_s (D : Ctx Cont LNat) (lo hi : Nat) (raw : Trie Nat) : Prop :=
  ∀ x y, raw.find? x = some y → lo ≤ x ∧ x < hi ∧ ∃ ts', ∃ (J' : Cont ts'), ⟨ts', J', y⟩ ∈ D
private theorem wf_jump_right_s {G : VCtx} {D : Ctx Cont LNat}
    {e₁ : Expr Val Cont rs} {ts : List Ty} {j₂ : Nat} {args₂ : Tup (Arg VNat) ts}
    (h : Wf G D e₁ (.jump j₂ args₂)) : ∃ (J₁ : Cont ts) (args₁ : Tup (Arg Val) ts),
      e₁ = .jump J₁ args₁ ∧ ⟨ts, J₁, j₂⟩ ∈ D ∧ TRel (ArgRel G) args₁ args₂ := by
  cases h with
  | jump hj hargs => exact ⟨_, _, rfl, hj, hargs⟩
private theorem blockTrampoline_spec {I : Isa} {h : I.Hints} {defs : Trie DefFact}
    {vw : Trie SlotWidth} {lid nv ip : Nat} {ts : List Ty} {b : Tup VNat ts → Expr VNat LNat rs}
    {j' : Nat} {P : Prop} (hbt : blockTrampoline? I h defs vw lid nv ip b = some j')
    (hk : ∀ (ts' : List Ty) en baseSt initSt (args' : Tup (Arg VNat) ts') st1 en' argTgts st2,
      h.entry.find? lid = some en → entryScopeOk nv en = true →
      buildEntryBaseZ I h.nslots vw en.live en.liveZ
        { regs := [], slots := .empty, defs := defs, vecWidths := vw } = some baseSt →
      bindBlockParamsZ I h.nslots ts en.ploc en.plocZ nv baseSt = some initSt →
      b (Tup.levels ts nv) = .jump j' args' → stepPre I h ip initSt = some ([], st1) →
      h.entry.find? j' = some en' → jumpTargets I args' en'.ploc = some argTgts →
      shuffle I h.nslots h.saved st1 (en'.live ++ argTgts) = some ([], st2) →
      entryZOk I st2 en' argTgts = true → P) : P := by
  delta blockTrampoline? at hbt; revert hbt
  cases hen : h.entry.find? lid with | none => exact none_ne_some | some en =>
  dsimp only; cases hsc : entryScopeOk nv en with | false => exact none_ne_some | true =>
  cases hbe : buildEntryBaseZ I h.nslots vw en.live en.liveZ
      { regs := [], slots := .empty, defs := defs, vecWidths := vw } with
  | none => exact none_ne_some | some baseSt =>
  dsimp only; cases hbp : bindBlockParamsZ I h.nslots ts en.ploc en.plocZ nv baseSt with
  | none => exact none_ne_some | some initSt =>
  dsimp only; cases heqb : b (Tup.levels ts nv) with
  | jump j'' args' =>
    dsimp only; cases hpre : stepPre I h ip initSt with | none => exact none_ne_some | some p1 =>
    rcases p1 with ⟨mc, st1⟩
    cases mc with | cons _ _ => exact none_ne_some | nil =>
    cases hen' : h.entry.find? j'' with | none => exact none_ne_some | some en' =>
    dsimp only
    cases hjt : jumpTargets I args' en'.ploc with | none => exact none_ne_some | some argTgts =>
    dsimp only; cases hok : (en'.live ++ argTgts).all (fun p => jumpLocOk I h.nslots p.2) with
    | false => exact none_ne_some | true =>
    cases hsh : shuffle I h.nslots h.saved st1 (en'.live ++ argTgts) with
    | none => exact none_ne_some | some p2 =>
    rcases p2 with ⟨sc, st2⟩
    cases sc with | cons _ _ => exact none_ne_some | nil =>
    intro hbt; obtain ⟨hez, rfl⟩ := ite_some_none_eq_some hbt
    exact hk _ en baseSt initSt args' st1 en' argTgts st2 hen hsc hbe hbp heqb hpre hen' hjt hsh hez
  | _ => exact none_ne_some
private def RawInv (D : Ctx Cont LNat) (lo hi : Nat) (fwd : Trie Nat) (fwdTgts : Trie Bool)
    (raw : Trie Nat) (lids : List Nat) : Prop :=
  RawJumpOk_s D lo hi raw ∧ (∀ x ∈ lids, lo ≤ x ∧ x < hi ∧ (raw.find? x).isSome = true ∧
    (fwd.find? x).isNone = true ∧ fwdTgts.find? x ≠ some true) ∧
  (∀ x, (raw.find? x).isSome = true → x ∈ lids) ∧ lids.Nodup
private theorem collectRawFwds_aux_s {G : VCtx} {D : Ctx Cont LNat}
    {defs : Trie DefFact} {vw : Trie SlotWidth} {fwd : Trie Nat} {fwdTgts : Trie Bool} :
    ∀ {sig : List (List Ty)} {bs₁ : Blocks Val Cont rs sig} {bs₂ : Blocks VNat LNat rs sig}
      (_hbs : WfB G D bs₁ bs₂) (lo lid nv nl ip : Nat) (_hle : lo ≤ lid)
      (raw0 : Trie Nat) (lids0 : List Nat), RawInv D lo lid fwd fwdTgts raw0 lids0 →
    let res := collectRawFwds T.toIsa (hL hints) defs vw fwd fwdTgts bs₂ lid nv nl ip raw0
      lids0
    RawInv D lo (lid + sig.length) fwd fwdTgts res.1 res.2 := by
  intro sig; induction sig with
  | nil =>
    intro bs₁ bs₂ hbs lo lid nv nl ip _ raw0 lids0 h; cases hbs
    dsimp only [collectRawFwds, List.length_nil]; rw [Nat.add_zero]; exact h
  | cons ts0 sig ih =>
    intro bs₁ bs₂ hbs lo lid nv nl ip hle raw0 lids0 hinv
    cases bs₁ with | cons b₁ bs₁ => cases bs₂ with | cons b₂ bs₂ =>
    cases hbs with
    | cons hb0 hbs' =>
    rcases hinv with ⟨hR0, hL0, hM0, hNd⟩; dsimp only [collectRawFwds]
    have hnotin : lid ∉ lids0 := fun hm => absurd (hL0 lid hm).2.1 (Nat.lt_irrefl _)
    let p1 : Trie Nat × List Nat := if (fwd.find? lid).isNone && !(fwdTgts.getD lid false) then
        match blockTrampoline? T.toIsa (hL hints) defs vw lid nv ip b₂ with
        | some j' => (raw0.insert lid j', lid :: lids0) | none => (raw0, lids0)
      else (raw0, lids0)
    have hkeep : RawInv D lo (lid + 1) fwd fwdTgts raw0 lids0 :=
      ⟨fun x y hx => have h := hR0 x y hx; ⟨h.1, Nat.lt_succ_of_lt h.2.1, h.2.2⟩,
       fun x hx => have h := hL0 x hx; ⟨h.1, Nat.lt_succ_of_lt h.2.1, h.2.2⟩, hM0, hNd⟩
    have hR1 : RawInv D lo (lid + 1) fwd fwdTgts p1.1 p1.2 := by
      dsimp only [p1]
      by_cases hgd : ((fwd.find? lid).isNone && !(fwdTgts.getD lid false)) = true
      · rw [ite_eq_left hgd]; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hgd
        have hft : fwdTgts.find? lid ≠ some true := fun h => by simp [Trie.getD, h] at hgd
        cases hbt : blockTrampoline? T.toIsa (hL hints) defs vw lid nv ip b₂ with
        | none => exact hkeep
        | some j' =>
          refine ⟨fun x y hx => ?_, fun x hx => ?_, fun x hx => ?_,
            List.nodup_cons.mpr ⟨hnotin, hNd⟩⟩
          · by_cases hxl : x = lid
            · subst hxl; rw [Trie.find?_insert_self] at hx; cases hx
              refine blockTrampoline_spec hbt fun _ _ _ _ _ _ _ _ _ _ _ _ _ heqb _ _ _ _ _ => ?_
              have hwf := hb0 (defaultValTup_s ts0) (Tup.levels ts0 nv); rw [heqb] at hwf
              obtain ⟨J', _, _, hj, _⟩ := wf_jump_right_s hwf
              exact ⟨hle, Nat.lt_succ_self _, _, J', hj⟩
            · rw [Trie.find?_insert_ne _ _ hxl] at hx; exact hkeep.1 x y hx
          · exact (List.mem_cons.mp hx).elim (fun h => by
              subst h
              exact ⟨hle, Nat.lt_succ_self _, by simp [Trie.find?_insert_self], hgd.1, hft⟩)
              (fun hx' =>
                have h := hL0 x hx'
                ⟨h.1, Nat.lt_succ_of_lt h.2.1,
                  by simpa [Trie.find?_insert_ne _ _ (Nat.ne_of_lt h.2.1)] using h.2.2.1,
                  h.2.2.2.1, h.2.2.2.2⟩)
          · by_cases hxl : x = lid
            · subst hxl; exact List.mem_cons_self
            · rw [Trie.find?_insert_ne _ _ hxl] at hx; exact List.mem_cons_of_mem _ (hM0 x hx)
      · rw [ite_eq_right hgd]; exact hkeep
    rcases exprIpCount (b₂ (Tup.levels ts0 nv)) (nv + ts0.length) nl with ⟨nv1, nl1, d⟩
    have ih1 := ih hbs' lo (lid + 1) nv1 nl1 (ip + d) (Nat.le_succ_of_le hle) p1.1 p1.2 hR1
    rwa [List.length_cons, Nat.add_comm sig.length 1, ← Nat.add_assoc]
private def FoldInv (lo hi : Nat) (raw fwd f : Trie Nat) (ft : Trie Bool) : Prop :=
  FwdBound hi f ft ∧ (∀ x < lo, f.find? x = fwd.find? x) ∧
  (∀ x, lo ≤ x → (f.find? x).isSome = true → x < hi ∧ (raw.find? x).isSome = true) ∧
  (∀ x y, lo ≤ x → f.find? x = some y →
    ∃ fuel, resolveTrampoline raw fwd fuel x = some y ∧ raw.find? y = none ∧
      fwd.find? y = none ∧ y ≠ x)
private theorem foldGroupFwds_inv_s {lo hi : Nat} {raw fwd : Trie Nat} {fwdTgts : Trie Bool}
    (_hFb0 : FwdBound lo fwd fwdTgts) (xs : List Nat) (f : Trie Nat) (ft : Trie Bool)
    (hinv : FoldInv lo hi raw fwd f ft)
    (hXs : ∀ x ∈ xs, lo ≤ x ∧ x < hi ∧ (raw.find? x).isSome = true ∧
      f.find? x = none ∧ ft.find? x ≠ some true) (hNd : xs.Nodup) :
    let res := xs.foldl (fun (p : Trie Nat × Trie Bool) lid =>
      match resolveTrampoline raw fwd (hi - lo + 1) lid with
      | some m => if (raw.find? m).isNone && (fwd.find? m).isNone && m != lid then
          (p.1.insert lid m, p.2.insert m true) else p
      | none => p) (f, ft)
    FoldInv lo hi raw fwd res.1 res.2 := by
  induction xs generalizing f ft with
  | nil => exact hinv
  | cons lid xs ih =>
    obtain ⟨hFb, hEq, hRaw, hRes⟩ := hinv
    obtain ⟨hlo, hhi, hrawL, _, hftL⟩ := hXs lid List.mem_cons_self
    have hNd' := List.nodup_cons.mp hNd; dsimp only [List.foldl]
    have hskip := ih f ft ⟨hFb, hEq, hRaw, hRes⟩
      (fun x hx => hXs x (List.mem_cons_of_mem _ hx)) hNd'.2
    cases hres : resolveTrampoline raw fwd (hi - lo + 1) lid with
    | none => exact hskip
    | some m =>
      dsimp only; by_cases hgd : ((raw.find? m).isNone && (fwd.find? m).isNone && m != lid) = true
      · simp only [hgd, ↓reduceIte]
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, bne_iff_ne] at hgd
        obtain ⟨⟨hrm, hfm⟩, hml⟩ := hgd; have hf_m : f.find? m = none := by
          cases hcm : f.find? m with | none => rfl | some _ =>
          by_cases hmlo : m < lo
          · rw [hEq m hmlo, hfm] at hcm; cases hcm
          · have h1 := (hRaw m (Nat.le_of_not_lt hmlo) (by simp [hcm])).2; rw [hrm] at h1; cases h1
        refine ih _ _ ⟨⟨fun x y hx => ?_, fun x hx => ?_⟩,
          fun x hx => by rw [Trie.find?_insert_ne _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le hx hlo)),
            hEq x hx],
          fun x hx hsm => if hxl : x = lid then hxl ▸ ⟨hhi, hrawL⟩ else
            hRaw x hx (by rwa [Trie.find?_insert_ne _ _ hxl] at hsm),
          fun x y hx hxy => if hxl : x = lid then by
              subst hxl; rw [Trie.find?_insert_self] at hxy; cases hxy
              exact ⟨hi - lo + 1, hres, hrm, hfm, hml⟩
            else hRes x y hx (by rwa [Trie.find?_insert_ne _ _ hxl] at hxy)⟩
          (fun x hx => by
            obtain ⟨h1, h2, h3, h4, h5⟩ := hXs x (List.mem_cons_of_mem _ hx)
            have hxm : x ≠ m := fun he => by subst he; rw [hrm] at h3; cases h3
            have hxl : x ≠ lid := fun he => hNd'.1 (he ▸ hx)
            exact ⟨h1, h2, h3, by rw [Trie.find?_insert_ne _ _ hxl]; exact h4,
              by rw [Trie.find?_insert_ne _ _ hxm]; exact h5⟩) hNd'.2
        · by_cases hxl : x = lid
          · subst hxl; rw [Trie.find?_insert_self] at hx; cases hx
            exact ⟨hhi, by rw [Trie.find?_insert_ne _ _ hml]; exact hf_m, Trie.find?_insert_self ..⟩
          · rw [Trie.find?_insert_ne _ _ hxl] at hx; obtain ⟨hxhi, hfy, hfty⟩ := hFb.1 x y hx
            have hyl : y ≠ lid := fun he => hftL (he ▸ hfty)
            refine ⟨hxhi, by rw [Trie.find?_insert_ne _ _ hyl]; exact hfy,
              if hym : y = m then hym ▸ Trie.find?_insert_self ..
              else by rw [Trie.find?_insert_ne _ _ hym]; exact hfty⟩
        · by_cases hxm : x = m
          · subst hxm; rw [Trie.find?_insert_ne _ _ hml]; exact hf_m
          · rw [Trie.find?_insert_ne _ _ hxm] at hx
            have hxl : x ≠ lid := fun he => hftL (he ▸ hx)
            rw [Trie.find?_insert_ne _ _ hxl]; exact hFb.2 x hx
      · simp only [Bool.eq_false_iff.mpr hgd, Bool.false_eq_true, ↓reduceIte]; exact hskip
private theorem resolveTrampoline_step_mem_s {RfMem : Mem 64 → Prop} {G : VCtx}
    {D D' : Ctx Cont LNat} {raw fwd fwd' : Trie Nat} {lo hi : Nat} (hRaw : RawJumpOk_s D' lo hi raw)
    (hMem : ∀ ts' (J' : Cont ts') y, ⟨ts', J', y⟩ ∈ D' → y < lo →
      ∃ ts'', ∃ (J'' : Cont ts''), ⟨ts'', J'', y⟩ ∈ D) (hSc' : DScope hi D')
    (hD : DOk T host (hL hints) (effExtStack T.toIsa hints E tables k_in) [] fn s₀ ra n nX
      (Eq ro.mem ⋆ Rf) RfMem Q X fwd G D) (hnl : ∀ i, i < hi - lo → fwd'.find? (lo + i) = none →
      ∃ k : Nat, (T.mach.prog host)[k]? = some (T.frame.label (lname fn (lo + i))))
    (hNoNew : ∀ x, lo ≤ x → raw.find? x = none → fwd'.find? x = none)
    (hNoFwd : ∀ x, lo ≤ x → fwd.find? x = none) (fuel cur m : Nat)
    (hcur : ∃ ts', ∃ (J' : Cont ts'), ⟨ts', J', cur⟩ ∈ D')
    (hres : resolveTrampoline raw fwd fuel cur = some m) :
    ∃ k : Nat, (T.mach.prog host)[k]? = some (T.frame.label (lname fn m)) := by
  induction fuel generalizing cur with
  | zero => cases hres
  | succ fuel ih =>
    dsimp only [resolveTrampoline] at hres; revert hres; cases hrc : raw.find? cur with
    | some nxt =>
      intro hres; obtain ⟨_, _, ts', J', hnxt⟩ := hRaw cur nxt hrc
      exact ih nxt ⟨ts', J', hnxt⟩ hres
    | none =>
      intro hres; cases hres; obtain ⟨ts', J', hcd⟩ := hcur
      by_cases hclo : cur < lo
      · obtain ⟨ts'', J'', hcD⟩ := hMem ts' J' cur hcd hclo; exact (hD ts'' J'' cur hcD).1
      · have hge : lo ≤ cur := Nat.le_of_not_lt hclo
        have hmc : fwd.getD cur cur = cur := by simp only [Trie.getD, hNoFwd cur hge]; rfl
        rw [hmc]; have hlt := hSc' ts' J' cur hcd
        obtain ⟨k, hk⟩ := hnl (cur - lo) (Nat.sub_lt_sub_right hge hlt)
          (by rw [Nat.add_sub_cancel' hge]; exact hNoNew cur hge hrc)
        exact ⟨k, by rwa [Nat.add_sub_cancel' hge] at hk⟩
private theorem lowerBlocksStack_closed (hy : StackHyps T host hints E Γ s₀ n nX k_in bound tables
    ro) {G : VCtx} {D' : Ctx Cont LNat} {fwd : Trie Nat} {fwdTgts : Trie Bool} {spCur : Nat} {Rest :
    Mem 64 → Prop} {Q_cur : Post rs} {X_cur : XPost} (hRec : SlabRec T (hL hints)
      (effExtStack T.toIsa hints E tables k_in) [] s₀ Rf Q X spCur Rest
    Q_cur X_cur) (hD' : DOk T host (hL hints) (effExtStack T.toIsa hints E tables k_in) []
      fn s₀ ra n nX (Eq ro.mem ⋆ Rf) (Eq ro.mem ⋆ RfAt T (hL hints) s₀
    (isZeroLeafStack T.toIsa hints E tables k_in) spCur Rest) Q X fwd G D') {nvg : Nat} {stg :
      SymState T.toIsa} {sg : T.mach.MData} {σg :
    List (BitVec 64)} (hAg : Agree T G nvg stg sg σg) {sig : List (List Ty)} {bs₁ : Blocks Val Cont
    rs sig} {bs₂ : Blocks VNat LNat rs sig} (hbs : WfB G D' bs₁ bs₂) (ihb : ∀ {ts} (i : Member ts
    sig) (xs₁ : Tup Val ts) (xs₂ : Tup VNat ts), MotiveStack T host hints E tables ro Γ fn s₀ ra n
      nX k_in Rf Q X usesYmm (Tup.zip xs₁ xs₂ ++ G) D' (bs₁.get i xs₁)
    (bs₂.get i xs₂)) (lid nv nl ip : Nat) (ft : Option Nat) (cb : List T.Directive) (nv' nl' ip' kb
    : Nat) (hle : nvg ≤ nv) (hFb : FwdBound nl fwd fwdTgts) (hSc : DScope nl D') (hpb :
    lowerBlocksStack T.toIsa hints E fn bs₂ lid nv nl ip stg.defs stg.vecWidths ft fwd fwdTgts
    tables usesYmm spCur k_in = .ok (cb, nv', nl', ip')) (hcode : cb.IsInfixAt (T.mach.prog host)
    kb) (hft : FT T host fn ft (kb + cb.length)) : ClosedRo ro Γ Q_cur X_cur bs₁ (makeLabJs T host
    (hL hints) (effExtStack T.toIsa hints E tables k_in) [] fn s₀ ra n nX (Eq ro.mem ⋆ Rf)
      (Eq ro.mem ⋆ RfAt T (hL hints) s₀ (isZeroLeafStack T.toIsa hints E tables k_in) spCur
      Rest) Q X fwd G sig lid) := by
  cases bs₁ with
  | nil => cases hbs; trivial
  | @cons ts sig' b₁ bs₁ =>
    cases hbs with
    | @cons _ _ _ _ _ b₂ _ bs₂ hb0 hbs' =>
    cases hfw : fwd.find? lid with
    | some fwdTgt =>
      refine lowerBlocksStack_cons_some_elim hfw hpb fun j' hbt hgd hpb => ?_
      simp only [Bool.and_eq_true, Nat.beq_eq] at hgd; dsimp only [ClosedRo, makeLabJs]
      refine ⟨fun xs₁ m' hwpb => ?_, lowerBlocksStack_closed hy hRec hD' hAg hbs'
        (fun i => ihb (.there i)) (lid + 1) (nv + ts.length) nl (ip + 1) ft cb nv' nl' ip' kb
        (Nat.le_trans hle (Nat.le_add_right _ _)) hFb hSc hpb hcode hft⟩
      refine blockTrampoline_spec hbt fun _ en baseSt initSt args' st1 en' argTgts st2
        hen hsc hbe hbp heqb hpre hen' hjt hsh hez => ?_
      have hwf := hb0 xs₁ (Tup.levels ts nv); rw [heqb] at hwf
      obtain ⟨J₁, args₁, he1, hj1, hargs1⟩ := wf_jump_right_s hwf; rw [he1] at hwpb
      obtain ⟨⟨kj', hlabj'⟩, G'', hG'', rfl⟩ := hD' _ J₁ j' hj1
      refine ⟨kj', en, by
        rw [show tgtLab fwd lid = fwdTgt by simp [tgtLab, Trie.getD, hfw], ← hgd.1]; exact hlabj',
        hen, fun s σ hlive hparams hliveZ hparamsZ hI => ?_⟩
      have hA0 := buildEntryBaseZ_ok hbe hlive hliveZ
        (by simpa [entryScopeOk, List.all_eq_true] using hsc) hI.1 (hAg.base hle s σ)
      refine stepPre_ok hy.spE hpre List.nil_prefix
        (bindBlockParamsZ_ok hbp hparams hparamsZ hI.1 hA0) hI fun s1 σ1 hA2 hI2 =>
          shuffle_ok hy.spE hsh List.nil_prefix hA2 hI2 fun s2 σ2 hok hA3 hI3 => ?_
      simp only [List.length_nil, Nat.add_zero] at *
      obtain ⟨hlZ, hpZ⟩ := entryZOk_ok hA3 hargs1 hjt hez
      exact enter_labJ hy.toBase (fun p hp => List.mem_append_right _ (hG'' p hp))
        hargs1 hen' hjt hok hlZ hpZ hI3 hlabj' hwpb
    | none =>
      refine lowerBlocksStack_cons_none_elim hfw hpb fun en baseSt initSt cbb nv1 nl1 ip1 cr
        hen hsc hbe hbp hlb hpr hceq => ?_; subst hceq
      obtain ⟨hhead, hrest⟩ := List.IsInfixAt.append hcode
      obtain ⟨hlab, hcbb⟩ := List.IsInfixAt.cons hhead
      obtain ⟨hnv1, hnl1⟩ := lowerExprStack_nv_le hlb; dsimp only [ClosedRo, makeLabJs]
      refine ⟨fun xs₁ m' hwpb => ⟨kb, en, by simpa [tgtLab, Trie.getD, hfw] using hlab, hen,
        fun s σ hlive hparams hliveZ hparamsZ hI => T.frameSpec.label_spec hlab ?_⟩,
        lowerBlocksStack_closed hy hRec hD' hAg hbs' (fun i => ihb (.there i)) (lid + 1) nv1 nl1 ip1
          ft cr nv' nl' ip' (kb + (T.frame.label (lname fn lid) :: cbb).length)
          (Nat.le_trans hle (Nat.le_trans (Nat.le_add_right _ _) hnv1)) (hFb.mono hnl1)
          (hSc.mono hnl1) hpr hrest
          (FT_congr (by rw [List.length_append, Nat.add_assoc]) hft)⟩
      have hA0 := buildEntryBaseZ_ok hbe hlive hliveZ
        (by simpa [entryScopeOk, List.all_eq_true] using hsc) hI.1 (hAg.base hle s σ)
      have hmd : initSt.memDefs = .empty :=
        (bindBlockParamsZ_memDefs hbp).trans (buildEntryBaseZ_memDefs hbe)
      have hlabsR := lowerBlocksStack_labelPos (prog := T.mach.prog host) bs₂ hpr hrest
      rw [isZeroLeaf_effExtStack] at hI
      refine ihb .here xs₁ (Tup.levels ts nv) (nv + ts.length) nl ip initSt _ fwd fwdTgts spCur
        Rest Q_cur X_cur cbb nv1 nl1 ip1 (kb + 1) s σ m' hlb hcbb (fun j hj => ?_) hFb hSc hRec
        (hD'.weaken fun _ hp => List.mem_append_right _ hp)
        (bindBlockParamsZ_ok hbp hparams hparamsZ hI.1 hA0) (hmd ▸ MemDefsOk.empty _ _ _) hI hwpb
      have h1 := hlabsR.2 (fun j' hj' => by
        have hft' := hft j' hj'
        rwa [List.length_append, ← Nat.add_assoc] at hft') j hj
      rwa [List.length_cons, Nat.add_comm cbb.length 1, ← Nat.add_assoc] at h1
private theorem lowerExprStack_group_ok (hy : StackHyps T host hints E Γ s₀ n nX k_in bound tables
    ro) {G : VCtx} {D : Ctx Cont LNat} {sig : List (List Ty)} {b₁ : Tup Cont sig → Blocks Val Cont
    rs sig} {b₂ : Tup LNat sig → Blocks VNat LNat rs sig} {k₁ : Tup Cont sig → Expr Val Cont rs} {k₂
    : Tup LNat sig → Expr VNat LNat rs} (hb : ∀ ls₁ ls₂, WfB G (Tup.zip ls₁ ls₂ ++ D) (b₁ ls₁) (b₂
    ls₂)) (ihb : ∀ ls₁ ls₂ {ts} (i : Member ts sig) xs₁ xs₂, MotiveStack T host hints E tables ro Γ
      fn s₀ ra n nX k_in Rf Q X usesYmm (Tup.zip xs₁ xs₂ ++ G) (Tup.zip ls₁
    ls₂ ++ D) ((b₁ ls₁).get i xs₁) ((b₂ ls₂).get i xs₂)) (ihk : ∀ ls₁ ls₂, MotiveStack T host hints
      E tables ro Γ fn s₀ ra n nX k_in Rf Q X usesYmm G (Tup.zip ls₁ ls₂ ++
    D) (k₁ ls₁) (k₂ ls₂)) : MotiveStack T host hints E tables ro Γ fn s₀ ra n nX k_in Rf Q X usesYmm
      G D (.group (sig := sig) b₁ k₁) (.group b₂ k₂) := by
  intro nv nl ip st ft fwd fwdTgts spCur Rest Q_cur X_cur c nv' nl' ip' k s σ m hl hc hft hFb hSc
    hRec hD hA hM hI hwp
  refine lowerExprStack_group_elim hl fun ck nv1 nl1 ip1 cb hlk hpb hceq => ?_; subst hceq
  let RfCur := Eq ro.mem ⋆ RfAt T (hL hints) s₀ (isZeroLeafStack T.toIsa hints E tables
    k_in) spCur Rest
  let fwdRes := findGroupFwds T.toIsa (hL hints) st (b₂ (Tup.levels sig nl)) (k₂ (Tup.levels
    sig nl)) nv nl ip fwd fwdTgts
  let fwd' := fwdRes.1; let tgts' := fwdRes.2; obtain ⟨hck, hcb⟩ := List.IsInfixAt.append hc
  have hnl1 : nl + sig.length ≤ nl1 := (lowerExprStack_nv_le hlk).2
  have hlabs := lowerBlocksStack_labelPos (prog := T.mach.prog host) (b₂ (Tup.levels sig nl))
    hpb hcb
  let D_pre := Tup.zip (makeLabJs T host (hL hints) (effExtStack T.toIsa hints E tables
    k_in) [] fn s₀ ra n nX (Eq ro.mem ⋆ Rf) RfCur Q X fwd' G sig nl) (Tup.levels sig nl) ++ D
  have hSc' : DScope (nl + sig.length) D_pre := DScope_makeLabJs (RfMem := RfCur) sig nl hSc
  let hcnt := exprIpCount (k₂ (Tup.levels sig nl)) nv (nl + sig.length)
  have hRawLids := collectRawFwds_aux_s (T := T) (hints := hints) (defs := st.defs)
    (vw := st.vecWidths) (fwd := fwd) (fwdTgts := fwdTgts)
    (hb (makeLabJs T host (hL hints) (effExtStack T.toIsa hints E tables k_in) [] fn s₀ ra n
      nX (Eq ro.mem ⋆ Rf) RfCur Q X fwd' G sig nl)
      (Tup.levels sig nl)) nl nl hcnt.1 hcnt.2.1 (ip + hcnt.2.2) (Nat.le_refl _) .empty []
    ⟨fun _ _ h => (by simp at h), fun _ h => (by cases h), fun _ h => (by simp at h),
      List.nodup_nil⟩
  let rawLids := collectRawFwds T.toIsa (hL hints) st.defs st.vecWidths fwd fwdTgts
    (b₂ (Tup.levels sig nl)) nl hcnt.1 hcnt.2.1 (ip + hcnt.2.2) .empty []
  have hNoFwd' : ∀ x, nl ≤ x → fwd.find? x = none := fun x hx => by
    cases h : fwd.find? x with
    | none => rfl | some _ => exact absurd (hFb.1 x _ h).1 (Nat.not_lt.mpr hx)
  have hFold := foldGroupFwds_inv_s (raw := rawLids.1) hFb rawLids.2 fwd fwdTgts
    ⟨hFb.mono (Nat.le_add_right _ _), fun _ _ => rfl,
     fun x hx hsm => (by rw [hNoFwd' x hx] at hsm; cases hsm),
     fun x y hx hxy => absurd (hFb.1 x y hxy).1 (Nat.not_lt.mpr hx)⟩
    (fun x hx => have h := hRawLids.2.1 x hx
      ⟨h.1, by simpa [Nat.add_sub_cancel_left] using h.2.1, h.2.2.1, hNoFwd' x h.1, h.2.2.2.2⟩)
        hRawLids.2.2.2
  have hFold' : FoldInv nl (nl + sig.length) rawLids.1 fwd fwd' tgts' := by
    rwa [Nat.add_sub_cancel_left] at hFold
  obtain ⟨hFb', hEq', hRaw', hRes'⟩ := hFold'
  have hNoNew : ∀ x, nl ≤ x → rawLids.1.find? x = none → fwd'.find? x = none := fun x hx hrx => by
    cases hfx : fwd'.find? x with | none => rfl | some _ =>
    have hsm := (hRaw' x hx (by rw [hfx]; rfl)).2; rw [hrx] at hsm; cases hsm
  have hMem_pre : ∀ ts' (J' : Cont ts') y, ⟨ts', J', y⟩ ∈ D_pre → y < nl →
      ∃ ts'', ∃ (J'' : Cont ts''), ⟨ts'', J'', y⟩ ∈ D := fun ts' J' y hy' hylo =>
    (List.mem_append.mp hy').elim (fun h1 => absurd (by
        have hge : ∀ (sig0 : List (List Ty)) (nl0 : Nat), ⟨ts', J', y⟩ ∈ Tup.zip
            (makeLabJs T host (hL hints) (effExtStack T.toIsa hints E tables k_in) [] fn s₀
              ra n nX (Eq ro.mem ⋆ Rf) RfCur Q X fwd' G sig0 nl0)
            (Tup.levels sig0 nl0) → nl0 ≤ y := by
          intro sig0; induction sig0 with
          | nil => intro _ h0; dsimp only [Tup.zip] at h0; cases h0
          | cons _ _ ih =>
            intro nl0 h0; dsimp only [makeLabJs, Tup.levels, Tup.zip] at h0
            simp only [List.mem_cons] at h0
            exact h0.elim (fun h => by cases h; exact Nat.le_refl _)
              (fun h => Nat.le_trans (Nat.le_succ _) (ih _ h))
        exact hge sig nl h1) (Nat.not_le.mpr hylo)) (fun h2 => ⟨ts', J', h2⟩)
  have hLabSig : ∀ i, i < sig.length → ∃ k : Nat,
      (T.mach.prog host)[k]? = some (T.frame.label (lname fn (tgtLab fwd' (nl + i)))) := by
    intro i hi; cases hfx : fwd'.find? (nl + i) with
    | none => simpa [tgtLab, Trie.getD, hfx] using hlabs.1 i hi hfx
    | some m0 =>
      obtain ⟨fuel, hres, -, -, hne⟩ := hRes' (nl + i) m0 (Nat.le_add_right _ _) hfx
      cases fuel with | zero => simp [resolveTrampoline] at hres | succ fuel' =>
      simp only [resolveTrampoline] at hres; cases hrc : rawLids.1.find? (nl + i) with
      | none =>
        rw [hrc] at hres; exact absurd (show nl + i = m0 by
          simpa [Trie.getD, hNoFwd' (nl + i) (Nat.le_add_right _ _)] using hres).symm hne
      | some nxt =>
        rw [hrc] at hres; obtain ⟨_, _, ts', J', hnxt⟩ := hRawLids.1 (nl + i) nxt hrc
        simpa [tgtLab, Trie.getD, hfx] using resolveTrampoline_step_mem_s (T := T) (host := host)
          (hints := hints) (E := E) (tables := tables) (k_in := k_in) (fn := fn) (s₀ := s₀) (ra :=
          ra) (n := n) (nX := nX) (Rf := Rf) (RfMem := RfCur) (Q := Q) (X := X) (G := G) hRawLids.1
          hMem_pre hSc' hD (fun j hj hfj => hlabs.1 j (Nat.add_sub_cancel_left nl sig.length ▸ hj)
          hfj) hNoNew hNoFwd' fuel' nxt m0 ⟨ts', J', hnxt⟩ hres
  have hD' : DOk T host (hL hints) (effExtStack T.toIsa hints E tables k_in) [] fn s₀ ra n
    nX (Eq ro.mem ⋆ Rf) RfCur Q X fwd' G D_pre :=
    makeLabJs_dok sig nl hLabSig (DOk_fwd_mono hSc hEq' hD)
  dsimp only [wpRo] at hwp
  exact ihk _ (Tup.levels sig nl) nv (nl + sig.length) ip st _ fwd' tgts' spCur Rest Q_cur X_cur
    ck nv1 nl1 ip1 k s σ m hlk hck (fun j hj => hlabs.2 (fun j' hj' => by
      simpa [List.length_append, Nat.add_assoc] using hft j' hj') j hj)
    hFb' hSc' hRec hD' hA hM hI (hwp _ (lowerBlocksStack_closed hy hRec hD' hA
      (hb _ (Tup.levels sig nl)) (fun i => ihb _ (Tup.levels sig nl) i) nl nv1 nl1 ip1 ft cb nv'
      nl' ip' (k + ck.length) (lowerExprStack_nv_le hlk).1 (hFb'.mono hnl1) (hSc'.mono hnl1)
      hpb hcb (FT_congr (by simp [List.length_append, Nat.add_assoc]) hft)))
private theorem lowerExprStack_stackalloc_ok (hy : StackHyps T host hints E Γ s₀ n nX k_in bound
    tables ro) {G : VCtx} {D : Ctx Cont LNat} {size align : Nat} {ts : List Ty} {b₁ : Val i64 → Cont
    ts → Expr Val Cont rs} {b₂ : VNat i64 → LNat ts → Expr VNat LNat rs} {k₁ : Tup Val ts → Expr Val
    Cont rs} {k₂ : Tup VNat ts → Expr VNat LNat rs} (ihb : ∀ p x d₁ d₂, MotiveStack T host hints E
      tables ro Γ fn s₀ ra n nX k_in Rf Q X usesYmm (⟨i64, p, x⟩ :: G) [⟨ts,
    d₁, d₂⟩] (b₁ p d₁) (b₂ x d₂)) (ihk : ∀ xs₁ xs₂, MotiveStack T host hints E tables ro Γ fn s₀ ra
      n nX k_in Rf Q X usesYmm (Tup.zip xs₁ xs₂ ++ G) D (k₁ xs₁) (k₂ xs₂)) :
    MotiveStack T host hints E tables ro Γ fn s₀ ra n nX k_in Rf Q X usesYmm G D (.stackalloc size
      align (ts := ts) b₁ k₁) (.stackalloc size align b₂ k₂) := by
  intro nv nl ip st ft fwd fwdTgts spCur Rest Q_cur X_cur c nv' nl' ip' k s σ m hl hc hft hFb hSc
    hRec hD hA _hM hI hwp
  refine lowerExprStack_stackalloc_elim hl fun mc st1 spOffFn rd en cb nv1 nl1 ip1 baseSt initSt ck
    hp hspOff hokG hbd _ hrd hen hsc hlb hbe hbp hlk hceq => ?_; subst hceq
  simp only [Bool.and_eq_true] at hokG
  have hzl : (isZeroLeafStack T.toIsa hints E tables k_in) = false := by simp [isZeroLeafStack,
    isZeroLeaf, hokG.1.1]
  have hsaOk := checkStackAllocOk_iff.mp hokG.1.2; simp only [Nat.ble_eq] at hbd
  simp only [Bool.and_eq_true, bne_iff_ne] at hrd
  have hrdNscr' : rd ∉ T.frame.scratch := fun h => by
    rw [List.contains_iff_mem.mpr h] at hrd; cases hrd.1.2
  let stBody : SymState T.toIsa := { st1 with
      regs := (.var nv, .gpr rd) ::
        killRegs T.toIsa (rd :: T.frame.scratch) [] FlagMask.none st1.regs
      memDefs := .empty, zeroExt32 := killZeroExt (rd :: T.frame.scratch) st1.zeroExt32
      flags := none, scrConsts := [], scrAddr := none }
  let relOff := stackAlignUp spCur align; let spNext := relOff + size
  let ptrOff := if (hL hints).allocBytes == 0 then 0
    else 8 * (hL hints).slabBaseSlot + relOff
  obtain ⟨hcPre, hck⟩ := List.IsInfixAt.append hc
  obtain ⟨hc123, hcLab⟩ := List.IsInfixAt.append hcPre
  obtain ⟨hc12, hcb⟩ := List.IsInfixAt.append hc123
  obtain ⟨hmc, hspC⟩ := List.IsInfixAt.append hc12
  have hlabExit : (T.mach.prog host)[k + (mc ++ spOffFn rd ptrOff ++ cb).length]? =
      some (T.frame.label (lname fn nl)) := (List.IsInfixAt.cons hcLab).1
  obtain ⟨hnv1, hnl1⟩ := lowerExprStack_nv_le hlb
  refine stepPre_ok hy.spE hp hmc hA hI fun s1 σ1 hA1 hI1 =>
    T.frameSpec.spOff_spec hspOff hrdNscr' hrd.2 hspC fun s2 h2 hfr2 => ?_
  have hrd2 := h2.1; have hm2 := h2.2
  have hsp1 : T.mach.getGpr s1 T.frame.sp = base T (hL hints) s₀ := by
    simpa [hzl, baseZ, frameZ, base] using hI1.2.1
  let p : BitVec 64 := base T (hL hints) s₀ + BitVec.ofNat 64 ptrOff
  have hpEq : T.mach.getGpr s2 rd = p := by rw [hrd2, hsp1]
  have haligned : aligned p align := aligned_add_of_dvd16
    (T.frameSpec.spFrame_aligned (by simp [hspOff]) _ _ hy.spE) hsaOk.2.1 (by
      dsimp only [ptrOff]; by_cases hab : (hL hints).allocBytes = 0
      · simp [hab]
      · simp only [beq_iff_eq, hab, ↓reduceIte]
        have hev := hints_slabBaseSlot_even_of_pos (Nat.pos_of_ne_zero hab)
        rcases hsaOk.2.1 with ⟨q, hq⟩; have h1 : (8 * (hL hints).slabBaseSlot) % align = 0 := by
          have hmod := Nat.mod_mul_right_mod (8 * (hL hints).slabBaseSlot) align q
          have h16 : (8 * (hL hints).slabBaseSlot) % 16 = 0 := by
            have hd := Nat.div_add_mod (hL hints).slabBaseSlot 2
            rw [hev, Nat.add_zero] at hd; rw [← hd, ← Nat.mul_assoc]; exact Nat.mul_mod_right 16 _
          rw [← hq, h16] at hmod; exact hmod.symm
        rw [Nat.add_mod, h1, stackAlignUp_mod spCur align hsaOk.1]; simp)
  let pad : Mem 64 → Prop := if (hL hints).allocBytes = 0 then emp
    else region (slabBase T (hL hints) s₀ + BitVec.ofNat 64 spCur) (relOff - spCur)
  have habLe : (hL hints).allocBytes ≤ 2 ^ 64 := by
    have h1 := hy.frame_le; simp only [effFrameStack, hzl, Bool.false_eq_true, ↓reduceIte] at h1
    have hfrEq : frame T (hL hints) = T.frame.frameSize hints.totalSlots := by
      simp [frame, Hints.toLocalHints_totalSlots]
    have hle1 : (hL hints).allocBytes ≤ 8 * (hL hints).totalSlots :=
      Nat.le_trans (hints_allocBytes_le_8_slabSlots (hL hints))
        (Nat.mul_le_mul_left 8 (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)))
    have hle2 : 8 * (hL hints).totalSlots ≤ n :=
      Nat.le_trans (T.frameSpec.slots_le_frameSize _) (hfrEq.symm ▸ h1)
    exact Nat.le_trans hle1 (Nat.le_trans hle2 (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_add_right _ _) hy.stack_bound)))
  have hcarve : FreeSlab T (hL hints) s₀ spCur = (pad ⋆ (region p size ⋆ FreeSlab T
    (hL hints) s₀ spNext)) := by
    by_cases hab : (hL hints).allocBytes = 0
    · have hge := stackAlignUp_ge spCur align
      have hspN0 : spNext = 0 := Nat.eq_zero_of_le_zero (hab ▸ hbd)
      have hsize0 : size = 0 := Nat.eq_zero_of_le_zero (hspN0 ▸ Nat.le_add_left size relOff)
      have hcur0 : spCur = 0 := Nat.eq_zero_of_le_zero
        (Nat.le_trans hge (hspN0 ▸ Nat.le_add_right relOff size))
      simp only [pad, hab, ↓reduceIte, hspN0, hsize0, hcur0, FreeSlab, region_zero, emp_sep,
        Nat.sub_zero]
    · simp only [pad, hab, ↓reduceIte]
      rw [show p = slabBase T (hL hints) s₀ + BitVec.ofNat 64 relOff by simp only [p,
        ptrOff, beq_iff_eq, hab, ↓reduceIte, slabBase, BitVec.ofNat_add, BitVec.add_assoc]]
      exact freeSlab_carve (stackAlignUp_ge spCur align) hbd habLe
  have hI2 : Inv T (hL hints) s₀ ra n (Eq ro.mem ⋆ RfAt T (hL hints) s₀ false spCur
    Rest) m s2 σ1 false := (by simpa [hzl] using hI1 : Inv T (hL hints) s₀ ra n (Eq ro.mem ⋆ RfAt T
      (hL hints) s₀ false spCur Rest) m s1 σ1 false).keep hm2 fun r hr => hfr2.1 r fun hm => by
        rcases List.mem_cons.mp hm with rfl | hscr
        · rw [isMoveGpr_of_alloc hrd.1.1] at hr; cases hr
        · rw [isMoveGpr_scratch hscr] at hr; cases hr
  obtain ⟨⟨bs, hbs, hdisjRo, m_all, hm_all, hI_body0⟩, hrecomb0⟩ := stackalloc_carve_inv hcarve hI2
  have hABody : Agree T (⟨i64, p, nv⟩ :: G) (nv + 1) stBody s2 σ1 :=
    (((hA1.kill hfr2).clearVolatile).bindNonVec (t := i64) p id).pushRegFresh (rl := .gpr rd)
      (fun _ _ hm => mem_head_cases hA1.ctx_lt hm (fun t v => GprHolds (T.mach.getGpr s2 rd) t v)
        (by rw [hpEq]; exact ⟨Nat.le_refl _, BitVec.setWidth_eq _⟩))
      (Nat.lt_succ_self _) (fun y mw c1 hsf => (hA1.subZext_ok y mw c1 hsf).1)
  have hrecomb : ∀ m' m_out M, (Eq m' ⋆ region p size) m_out → (Eq m_out ⋆ RfAt T (hL hints)
    s₀ (isZeroLeafStack T.toIsa hints E tables k_in) spNext
    (pad ⋆ Rest)) M → (Eq m' ⋆ RfAt T (hL hints) s₀ (isZeroLeafStack T.toIsa hints E tables
      k_in) spCur Rest) M := hzl.symm ▸ hrecomb0
  let done : Cont ts := LabJ T host (hL hints) (effExtStack T.toIsa hints E tables k_in) []
    fn s₀ ra n nX (Eq ro.mem ⋆ Rf)
    (Eq ro.mem ⋆ RfAt T (hL hints) s₀ (isZeroLeafStack T.toIsa hints E tables k_in) spNext
      (pad ⋆ Rest)) Q X G nl nl
  dsimp only [wpRo] at hwp; exact run_congr (by simp only [Nat.add_assoc, ptrOff, relOff])
    (ihb p nv done nl (nv + 1) (nl + 1) (ip + 1) stBody (some nl) .empty .empty spNext (pad ⋆ Rest)
      (fun r m_out => ∃ m', (Eq m' ⋆ region p size) m_out ∧ Q_cur r m')
      (fun g cs xs m_out => (X_cur g cs xs ⋆ region p size) m_out) cb nv1 nl1 ip1
      (k + mc.length + (spOffFn rd ptrOff).length) s2 σ1 m_all hlb
      (by simpa [List.length_append, Nat.add_assoc, ptrOff, relOff] using hcb)
      (fun j hj => by cases hj; simpa [List.length_append, Nat.add_assoc] using hlabExit)
      ⟨fun _ _ h => (by rw [Trie.find?_empty] at h; cases h),
       fun _ h => (by rw [Trie.find?_empty] at h; cases h)⟩
      (fun _ _ _ hm => by cases List.mem_singleton.mp hm; exact Nat.lt_succ_self _)
      { reclaimQ := fun r m_out hq => by
          obtain ⟨m', hsp, hQ⟩ := hq; obtain ⟨m_fn, hQfn, hmap⟩ := hRec.reclaimQ r m' hQ
          exact ⟨m_fn, hQfn, fun M hM => hmap M (by
            rw [isZeroLeaf_effExtStack] at hM ⊢; exact hrecomb m' m_out M hsp hM)⟩
        reclaimX := fun g cs xs m_out hX => by
          obtain ⟨m', hX', hsp⟩ := sep_extract_eq2 hX
          obtain ⟨m_fn, hXfn, hmap⟩ := hRec.reclaimX g cs xs m' hX'
          exact ⟨m_fn, hXfn, fun M hM => hmap M (by
            rw [isZeroLeaf_effExtStack] at hM ⊢; exact hrecomb m' m_out M hsp hM)⟩ }
      (fun _ _ _ hm => by cases List.mem_singleton.mp hm
                          exact ⟨⟨_, by simpa [tgtLab, Trie.getD] using hlabExit⟩, G,
                            fun _ hq => List.mem_cons_of_mem _ hq, rfl⟩)
      hABody
      (MemDefsOk.empty _ _ _)
      (hzl.symm ▸ hI_body0)
      (hwp.2 p bs haligned hbs hdisjRo m_all hm_all done fun res m_out hq => by
        obtain ⟨m', hsp, hwpK⟩ := hq
        exact ⟨k + (mc ++ spOffFn rd ptrOff ++ cb).length, en, hlabExit, hen,
          fun sE σE hlive hparams hliveZ hparamsZ hIE => T.frameSpec.label_spec hlabExit (by
            have hnvLe : nv ≤ nv1 := Nat.le_trans (Nat.le_succ _) hnv1
            have hnlLe : nl ≤ nl1 := Nat.le_trans (Nat.le_succ _) hnl1
            have hA0 := buildEntryBaseZ_ok hbe hlive hliveZ (fun q hq => symArgScopeOk_mono
              (nv' := nv1) hnvLe ((by simpa [entryScopeOk, List.all_eq_true] using hsc :
                ∀ q ∈ en.live, symArgScopeOk nv q.1 = true) q hq)) hIE.1 (hA1.base hnvLe sE σE)
            have hmdK : initSt.memDefs = .empty :=
              (bindBlockParamsZ_memDefs hbp).trans (buildEntryBaseZ_memDefs hbe)
            rw [isZeroLeaf_effExtStack] at hIE
            have hkPos : k + (mc ++ spOffFn rd ptrOff ++ cb).length + 1 =
                k + (mc ++ spOffFn rd ptrOff ++ cb ++ [T.frame.label (lname fn nl)]).length := by
              simp only [List.length_append, List.length_singleton, Nat.add_assoc]
            exact run_congr hkPos.symm (ihk res (Tup.levels ts nv1) (nv1 + ts.length) nl1 ip1 initSt
              ft fwd fwdTgts spCur Rest Q_cur X_cur ck nv' nl' ip' _ sE σE m' hlk hck
              (FT_congr (by simp only [List.length_append, Nat.add_assoc, ptrOff, relOff]) hft)
              (hFb.mono hnlLe) (hSc.mono hnlLe) hRec
              (hD.weaken fun _ hq => List.mem_append_right _ hq)
              (bindBlockParamsZ_ok hbp hparams hparamsZ hIE.1 hA0) (hmdK ▸ MemDefsOk.empty _ _ _)
              (hIE.reframe (reframe_ro fun M hM => hrecomb m' m_out M hsp hM)) hwpK))⟩))
private theorem lowerExprStack_call_ok (hy : StackHyps T host hints E Γ s₀ n nX k_in bound tables
    ro) {G : VCtx} {D : Ctx Cont LNat} {f : Sym} {as bs : List Ty} {ihint : InlineHint} {args₁ : Tup
    (Arg Val) as} {args₂ : Tup (Arg VNat) as} {k₁ : Tup Val bs → Expr Val Cont rs} {k₂ : Tup VNat bs
    → Expr VNat LNat rs} (hargs : TRel (ArgRel G) args₁ args₂) (ih : ∀ xs₁ xs₂, MotiveStack T host
      hints E tables ro Γ fn s₀ ra n nX k_in Rf Q X usesYmm (Tup.zip xs₁ xs₂
    ++ G) D (k₁ xs₁) (k₂ xs₂)) : MotiveStack T host hints E tables ro Γ fn s₀ ra n nX k_in Rf Q X
      usesYmm G D (.call f args₁ k₁ ihint) (.call f args₂ k₂ ihint) := by
  intro nv nl ip st ft fwd fwdTgts spCur Rest Q_cur X_cur c nv' nl' ip' k s σ m hl hc hft hFb hSc
    hRec hD hA _hM hI hwp
  refine lowerExprStack_call_elim hl fun mc st1 argLocs retLocs tgts sc st2 st4 ck
    hp hgd hal hrl htg hsh hb hlk hceq => ?_; subst hceq
  simp only [Bool.and_eq_true, Nat.ble_eq] at hgd; obtain ⟨hcal, hkOut⟩ := hgd
  obtain ⟨hc1, hck⟩ := hc.append; simp only [List.append_assoc] at hc1
  obtain ⟨hmc, hc2⟩ := hc1.append; obtain ⟨hsc, hcc⟩ := hc2.append
  dsimp only [wpRo] at hwp; obtain ⟨P, X', hspec, hk, hX⟩ := hwp
  have hmemE := calleeAllowed_mem hcal
  have hzl : (isZeroLeafStack T.toIsa hints E tables k_in) = false := by
    cases hcE : E.callees with
    | nil => simp [hcE] at hmemE | cons _ _ => simp [isZeroLeafStack, isZeroLeaf, hcE]
  obtain ⟨hf, hbd⟩ := hy.callees f as bs hmemE
  simp only [effFrameStack, hzl, Bool.false_eq_true, ↓reduceIte] at hbd
  have hbd' : frame T (hL hints) + T.frame.raBytes + bound f ≤ n := by
    simpa [frame, Hints.toLocalHints_totalSlots] using hbd
  have hmd4 : st4.memDefs = .empty :=
    (bindAbiParams_memDefs hb).trans (afterCallStateStack_memDefs ..)
  refine filterRegCall_ok hal hargs htg fun as' locs' args₁' args₂' tgts' hal' hargs' htg' hsub
    hcanEq habIff hv128 => ?_
  refine stepPre_ok hy.spE hp hmc hA hI fun s1 σ1 hA1 hI1 =>
    shuffle_ok hy.spE hsh hsc hA1 hI1 fun s2 σ2 hok hA2 hI2 => ?_
  rw [hzl] at hI2; have hsw := callStack_hsw hal hargs htg hok hkOut hI2.1
  obtain ⟨hc1v, hcCall⟩ := (show (_ ++ _ ++ T.frame.call f).IsInfixAt _ _ by
    simpa only [List.append_assoc] using hcc).append
  obtain ⟨hcCan, hcVz⟩ := hc1v.append; simp only [List.length_append, ← Nat.add_assoc] at hcCall
  rw [hcanEq st2.regs st2.zeroExt32] at hcCan hcVz hcCall
  refine callStack_canon_ok hal' hargs' htg' (fun p hp => hok p (hsub p hp)) hA2 hI2 hcCan
    fun s10 hab0 _ hcs10 hI10 => vzero_abi_ok_s hv128 hcVz hab0 fun s3 hab hkg1 hm1' => ?_
  have hI3 := hI10.keep hm1' fun r _ => hkg1 r
  refine T.frameSpec.call_spec hcCall (call_prep_mem hI3 hbd' (Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_trans (Nat.le_add_right _ _) hy.stack_bound))) fun s4 hsp4 hfr4 hra4 hm4 => ?_
  have hsp3' : T.mach.getGpr s3 T.frame.sp = base T (hL hints) s₀ := hI3.2.1
  rw [hsp3'] at hsp4; exact callStack_post_ok hy hal hrl hkOut hb hzl hf hbd' hA2
    (fun r hr => (hkg1 r).trans (hcs10 r hr)) hI3 hsp4
    (fun r hr => hfr4.1 r (cs_not_callClob hr))
    (habIff s4 (trel_keep abiHolds_keep (fun r hr =>
      hfr4.1 r (abi_not_callClob (.inl (abiGprs_sub hal' r hr))))
      (fun v => hfr4.2.1 v List.not_mem_nil) hab))
    hsw hra4 hm4 hspec
    (fun g cs xs m' hX' => by
      simpa [RfTop, isZeroLeaf_effExtStack, hzl] using hRec.reclaimX g cs xs m' (hX g cs xs m' hX'))
    fun rets m' s5 σ5 hP hA5 hI5 => run_congr
      (by rw [hcanEq]; simp only [List.length_append, Nat.add_assoc])
      (ih rets (Tup.levels bs nv) (nv + bs.length) nl (ip + 1) st4 ft fwd fwdTgts spCur Rest
        Q_cur X_cur ck nv' nl' ip' _ s5 σ5 m' hlk hck (FT_congr_app hft) hFb hSc
        hRec (hD.weaken fun _ hp => List.mem_append_right _ hp) hA5
        (hmd4 ▸ MemDefsOk.empty _ _ _) (by simpa only [hzl] using hI5) (hk rets m' hP))
private theorem lowerExprStack_callTable_ok (hy : StackHyps T host hints E Γ s₀ n nX k_in bound
    tables ro) {G : VCtx} {D : Ctx Cont LNat} {tbl : CallTable} {as bs : List Ty} {idx₁ : Arg Val
    i32} {idx₂ : Arg VNat i32} {args₁ : Tup (Arg Val) as} {args₂ : Tup (Arg VNat) as} {k₁ : Tup Val
    bs → Expr Val Cont rs} {k₂ : Tup VNat bs → Expr VNat LNat rs} (hidx : ArgRel G i32 idx₁ idx₂)
    (hargs : TRel (ArgRel G) args₁ args₂) (ih : ∀ xs₁ xs₂, MotiveStack T host hints E tables ro Γ fn
      s₀ ra n nX k_in Rf Q X usesYmm (Tup.zip xs₁ xs₂ ++ G) D (k₁ xs₁) (k₂
    xs₂)) : MotiveStack T host hints E tables ro Γ fn s₀ ra n nX k_in Rf Q X usesYmm G D
      (.callTable tbl idx₁ args₁ k₁) (.callTable tbl idx₂ args₂ k₂) := by
  intro nv nl ip st ft fwd fwdTgts spCur Rest Q_cur X_cur c nv' nl' ip' k s σ m hl hc hft hFb hSc
    hRec hD hA _hM hI hwp
  refine lowerExprStack_callTable_elim hl fun mc st1 idxReg argLocs retLocs idxSa tgts sc st2 st4 ck
    hp hir htbl hal hrl hsa htg hsh hb hlk hceq => ?_; subst hceq
  simp only [Bool.and_eq_true, Nat.ble_eq] at htbl
  obtain ⟨⟨⟨hi32, hmemTB⟩, hallCal⟩, hkOut⟩ := htbl; have hmemT : tbl ∈ tables := by
    obtain ⟨_, ht', heq⟩ := List.any_eq_true.mp hmemTB; exact CallTable.beq_iff_eq.mp heq ▸ ht'
  obtain ⟨hc1, hck⟩ := hc.append; simp only [List.append_assoc] at hc1
  obtain ⟨hmc, hc2⟩ := hc1.append; obtain ⟨hsc, hcc⟩ := hc2.append
  dsimp only [wpRo] at hwp; obtain ⟨f, hget, P, X', hspec, hk, hX⟩ := hwp
  have hcal := List.all_eq_true.mp hallCal f (List.mem_of_getElem? hget)
  have hzl : (isZeroLeafStack T.toIsa hints E tables k_in) = false := by
    cases ht : tables with
    | nil => simp [ht] at hmemT | cons _ _ => simp [isZeroLeafStack, isZeroLeaf]
  obtain ⟨hf, hbd⟩ := hy.callees f as bs (calleeAllowed_mem hcal)
  simp only [effFrameStack, hzl, Bool.false_eq_true, ↓reduceIte] at hbd
  have hbd' : frame T (hL hints) + T.frame.raBytes + bound f ≤ n := by
    simpa [frame, Hints.toLocalHints_totalSlots] using hbd
  obtain ⟨hidx_alloc, hidx_narg, hidx_nscr, hidx_ncs, _, _⟩ := T.frameSpec.callIdxReg_disj hir
  have hmd4 : st4.memDefs = .empty :=
    (bindAbiParams_memDefs hb).trans (afterCallStateStack_memDefs ..)
  refine filterRegCall_ok hal hargs htg fun as' locs' args₁' args₂' tgts' hal' hargs' htg' hsub
    hcanEq habIff hv128 => ?_
  refine stepPre_ok hy.spE hp hmc hA hI fun s1 σ1 hA1 hI1 =>
    shuffle_ok hy.spE hsh hsc hA1 hI1 fun s2 σ2 hok hA2 hI2 => ?_
  rw [hzl] at hI2
  have hsw := callStack_hsw hal hargs htg (fun p hp => hok p (List.mem_cons_of_mem _ hp))
    hkOut hI2.1
  let canonArgs := canonAbiCode T.toIsa locs' (abiSkips T.toIsa st2.regs st2.zeroExt32 args₂' locs')
  let idxCanon := if abiHeld T.toIsa st2.regs st2.zeroExt32 i32 idxReg idxSa then []
    else (T.frame.canonAbi i32 idxReg).1
  let vzCode := T.frame.preCallVzero (usesYmm && abiVecs128Ok as)
  obtain ⟨hc12v, hcTbl⟩ := (show (canonArgs ++ idxCanon ++ vzCode ++
    T.frame.callTable tbl.name idxReg).IsInfixAt _ _ by
      dsimp only [canonArgs, idxCanon, vzCode]; rw [← hcanEq]
      simpa only [List.append_assoc] using hcc).append
  obtain ⟨hc12, hcVz⟩ := hc12v.append; obtain ⟨hcCan, hcIdx⟩ := hc12.append
  have stepCall : ∀ s10, TRel (T.mach.AbiHolds s10) locs' (vals args₁') →
      AbiGprHolds (T.mach.getGpr s10 idxReg) i32 idx₁.val →
      (∀ r ∈ T.frame.calleeSaved, T.mach.getGpr s10 r = T.mach.getGpr s2 r) →
      Inv T (hL hints) s₀ ra n (Eq ro.mem ⋆ RfAt T (hL hints) s₀ false spCur Rest) m
        s10 σ2 false →
      T.mach.Run host (k + mc.length + sc.length + (canonArgs ++ idxCanon).length) s10
        (FnPost T host s₀ ra n nX (Eq ro.mem ⋆ Rf) Q X) := fun s10 hab10 hidx10 hcs10 hI10 =>
    vzero_abi_ok_s hv128 (by simpa only [canonArgs, idxCanon] using hcVz) hab10
      fun s3 hab1 hkg1 hm1'' => by
      have hI3 := hI10.keep hm1'' fun r _ => hkg1 r
      refine T.frameSpec.callTable_spec hir (by simpa only [canonArgs, idxCanon, vzCode,
        List.length_append, ← Nat.add_assoc] using hcTbl) (by rw [hkg1 idxReg]; exact hidx10)
        (call_prep_mem hI3 hbd' (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right
        _ _) hy.stack_bound))) fun s4 hsp4 hfr4 hra4 hm4 => ?_
      have hsp3' : T.mach.getGpr s3 T.frame.sp = base T (hL hints) s₀ := hI3.2.1; rw [hsp3']
        at hsp4
      refine eventually_trans _ _ _ _ (hy.tablesOk tbl hmemT idx₁.val.toNat f hget s4)
        fun stT hT => ?_
      obtain ⟨hpcT, hfrT, hmemT'⟩ := hT
      have hrun := callStack_post_ok hy hal hrl hkOut hb hzl hf hbd' hA2
        (fun r hr => (hkg1 r).trans (hcs10 r hr)) hI3 (by rw [hfrT.1 _ T.frameSpec.sp_disj.1, hsp4])
        (fun r hr => (hfrT.1 r (cs_not_scratch hr)).trans (hfr4.1 r (cs_not_callClob hr)))
        (habIff _ (trel_keep abiHolds_keep (fun r hr =>
          let ha : IsAbi T r := .inl (abiGprs_sub hal' r hr)
          (hfrT.1 r ha.not_scratch).trans (hfr4.1 r (abi_not_callClob ha)))
          (fun v => (hfrT.2.1 v List.not_mem_nil).trans (hfr4.2.1 v List.not_mem_nil)) hab1))
        hsw (T.frameSpec.raReg_of_raRegs _ _ _
          (fun r hr => hfrT.1 r (T.frameSpec.ra_disj r hr).2.1) hra4)
        (by rw [hmemT', hfrT.1 _ T.frameSpec.sp_disj.1]; exact hm4) hspec
        (fun g cs xs m' hX' => by
          simpa [RfTop, isZeroLeaf_effExtStack, hzl] using
            hRec.reclaimX g cs xs m' (hX g cs xs m' hX'))
        fun rets m' s5 σ5 hP hA5 hI5 => run_congr (by
            dsimp only [canonArgs, idxCanon]; rw [← hcanEq]
            simp only [List.length_append, Nat.add_assoc])
          (ih rets (Tup.levels bs nv) (nv + bs.length) nl (ip + 1) st4 ft fwd fwdTgts spCur Rest
            Q_cur X_cur ck nv' nl' ip' _ s5 σ5 m' hlk hck (FT_congr_app hft) hFb hSc
            hRec (hD.weaken fun _ hp => List.mem_append_right _ hp) hA5
            (hmd4 ▸ MemDefsOk.empty _ _ _) (by simpa only [hzl] using hI5) (hk rets m' hP))
      rw [← T.mach.mk_eta stT, hpcT]; exact hrun
  refine callStack_canon_ok hal' hargs' htg' (fun p hp => hok p (List.mem_cons_of_mem _ (hsub p
    hp))) hA2 hI2 hcCan fun s3 hab3 hk3 hcs3 hI3 => ?_
  have hidxKeep : T.mach.getGpr s3 idxReg = T.mach.getGpr s2 idxReg :=
    hk3 idxReg (by simp [hidx_narg, hidx_nscr])
  by_cases hskip : abiHeld T.toIsa st2.regs st2.zeroExt32 i32 idxReg idxSa = true
  · simpa only [canonArgs, idxCanon, hskip, ↓reduceIte, List.append_nil] using
      stepCall s3 hab3 (by rw [hidxKeep]; exact abiHeld_ok hA2 hidx hsa hskip) hcs3 hI3
  · refine T.frameSpec.canonAbi_spec
      (.inr ⟨32, by simpa [Isa.isLegalTy, i32] using hi32, rfl⟩) hidx_nscr
      (by rw [hidxKeep]; exact locVal_of_locOk hidx hsa (hok _ List.mem_cons_self))
      (by simpa only [canonArgs, idxCanon, hskip, Bool.false_eq_true, ↓reduceIte] using hcIdx)
      fun s3' hq3 hfr3 => ?_
    have hrun := stepCall s3'
      (trel_keep abiHolds_keep (fun r hr =>
        let hrA := abiGprs_sub hal' r hr
        hfr3.1 r (by simp [show r ≠ idxReg from fun e => hidx_narg (e ▸ hrA),
          IsAbi.not_scratch (.inl hrA)])) (fun v => hfr3.2.1 v List.not_mem_nil) hab3)
      hq3.1 (fun r hr => by rw [hfr3.1 r (by
        simp [show r ≠ idxReg from fun e => hidx_ncs (e ▸ hr), cs_not_scratch hr]), hcs3 r hr])
      (Inv.keep hI3 hq3.2 fun r hr => hfr3.1 r (by
        simp only [List.mem_cons, not_or]
        exact ⟨fun he => (by subst he; rw [show isMoveGpr T.toIsa (hL hints).saved r = true
            by simp [isMoveGpr, isAllocGpr, hidx_alloc]] at hr; cases hr),
          fun hsc => (by rw [isMoveGpr_scratch hsc] at hr; cases hr)⟩))
    simpa only [canonArgs, idxCanon, hskip, Bool.false_eq_true, ↓reduceIte,
      List.length_append, Nat.add_assoc] using hrun
private theorem lowerExprStack_jnz_ok (hy : StackHyps T host hints E Γ s₀ n nX k_in bound tables ro)
    {G : VCtx} {D : Ctx Cont LNat} {c₁ : Arg Val .bool} {c₂ : Arg VNat .bool} {t₁ e₁ : Expr Val Cont
    rs} {t₂ e₂ : Expr VNat LNat rs} (hcr : ArgRel G .bool c₁ c₂) (ht : Wf G D t₁ t₂) (he : Wf G D e₁
    e₂) (iht : MotiveStack T host hints E tables ro Γ fn s₀ ra n nX k_in Rf Q X usesYmm G D t₁ t₂)
      (ihe : MotiveStack T host hints E tables ro Γ fn s₀ ra n nX k_in Rf Q X usesYmm G D e₁ e₂) :
      MotiveStack T host hints E tables ro Γ fn s₀ ra n nX k_in Rf Q X usesYmm G D (.jnz c₁ t₁ e₁)
        (.jnz c₂ t₂ e₂) := by
  intro nv nl ip st ft fwd fwdTgts spCur Rest Q_cur X_cur c nv' nl' ip' k s σ m hl hc hft hFb hSc
    hRec hD hA hM hI hwp
  cases hcr with
  | imm b =>
    refine lowerExprStack_jnz_imm_elim hl fun mc st1 cb hp hlb hceq => ?_; subst hceq
    obtain ⟨hmc, hcb⟩ := List.IsInfixAt.append hc; dsimp only [wpRo, Arg.val] at hwp
    have hM1 : MemDefsOk G (roLoadMem ro.mem m) nv st1.memDefs := stepPre_memDefs hp ▸ hM
    refine stepPre_ok hy.spE hp hmc hA hI fun s1 σ1 hA1 hI1 => ?_
    have hft' : FT T host fn ft (k + mc.length + cb.length) :=
      FT_congr (by rw [List.length_append, Nat.add_assoc]) hft
    cases b <;> dsimp only [ite, dite] at hlb
    · exact ihe nv nl (ip + 1) st1 ft fwd fwdTgts spCur Rest Q_cur X_cur cb nv' nl' ip' _ s1 σ1 m
        hlb hcb hft' hFb hSc hRec hD hA1 hM1 hI1 (hwp.2 rfl)
    · exact iht nv nl (ip + 1) st1 ft fwd fwdTgts spCur Rest Q_cur X_cur cb nv' nl' ip' _ s1 σ1 m
        hlb hcb hft' hFb hSc hRec hD hA1 hM1 hI1 (hwp.1 rfl)
  | @var cv cx hmem =>
    refine lowerExprStack_jnz_var_elim hl fun mc st1 cond inv tgt br stBr ce nv1 nl1 ip1 ct nv2 nl2
      ip2 cf hp hfc hs hle hlt hfin hceq => ?_; subst hceq
    obtain ⟨hmc, hcf⟩ := List.IsInfixAt.append hc
    dsimp only [wpRo, Arg.val] at hwp; obtain ⟨hnv1, hnl1⟩ := lowerExprStack_nv_le hle
    have hnlLe : nl ≤ nl1 := Nat.le_trans (Nat.le_succ _) hnl1
    have hFb1 := hFb.mono (Nat.le_succ _); have hSc1 := hSc.mono (Nat.le_succ _)
    have hFb2 := hFb.mono hnlLe; have hSc2 := hSc.mono hnlLe
    have hM1 : MemDefsOk G (roLoadMem ro.mem m) nv st1.memDefs := stepPre_memDefs hp ▸ hM
    have hMBr : MemDefsOk G (roLoadMem ro.mem m) nv stBr.memDefs :=
      ((jnzSetup_memDefs hs).trans (stepPre_memDefs hp)) ▸ hM
    have hMBr1 := hMBr.grow hnv1 (fun _ h => Or.inl h) (fun _ h => h)
    refine stepPre_ok hy.spE hp hmc hA hI fun s1 σ1 hA1 hI1 => ?_
    obtain ⟨hdisj, hI1'⟩ := inv_ro_iff.mp hI1
    let runE ftE kE s' hA' hI' hleE hceE hftE hwpE :=
      ihe nv (nl + 1) (ip + 1) stBr ftE fwd fwdTgts spCur Rest Q_cur X_cur ce nv1 nl1 ip1 kE s' σ1 m
        hleE hceE hftE hFb1 hSc1 hRec hD hA' hMBr (inv_ro_iff.mpr ⟨hdisj, hI'⟩) hwpE
    let runT ftT kT s' hA' hI' hltT hctT hftT hwpT :=
      iht nv1 nl1 ip1 stBr ftT fwd fwdTgts spCur Rest Q_cur X_cur ct nv2 nl2 ip2 kT s' σ1 m
        hltT hctT hftT hFb2 hSc2 hRec hD (Agree.mono_nv hA' hnv1) hMBr1
        (inv_ro_iff.mpr ⟨hdisj, hI'⟩) hwpT
    cases tgt with
    | none => cases inv with
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hle hlt hfin
        obtain ⟨hcfe, rfl, rfl, rfl⟩ := finishJnzBranch_none hfin; rw [hcfe] at hcf hft
        obtain ⟨hbr, h2⟩ := hcf.append; obtain ⟨hce, h3⟩ := h2.append; obtain ⟨hlab, hct⟩ := h3.cons
        exact branch_ok (fn := fn) (nl := nl) (fwd := fwd) (tgt := none) hy.toBase hmem hA1 hI1' hM1
          hfc hbr hlab hs fun s' hA' hI' =>
          ⟨fun htk => T.frameSpec.label_spec hlab
            (runT ft _ s' hA' hI' hlt hct (FT_congr_app (FT_congr_app (FT_congr_app (FT_congr_app
              hft)))) (hwp.1 (Bool.bne_false cv ▸ htk))),
           fun hnt => runE none _ s' hA' hI' hle hce (FT_none _) (hwp.2 (Bool.bne_false cv ▸ hnt))⟩
      | true =>
        simp only [ite_true] at hle hlt hfin
        obtain ⟨hcfe, rfl, rfl, rfl⟩ := finishJnzBranch_none hfin; rw [hcfe] at hcf hft
        obtain ⟨hbr, h2⟩ := hcf.append; obtain ⟨hct, h3⟩ := h2.append; obtain ⟨hlab, hce⟩ := h3.cons
        exact branch_ok (fn := fn) (nl := nl) (fwd := fwd) (tgt := none) hy.toBase hmem hA1 hI1' hM1
          hfc hbr hlab hs fun s' hA' hI' =>
          ⟨fun htk => T.frameSpec.label_spec hlab
            (runE ft _ s' hA' hI' hle hce (FT_congr_app (FT_congr_app (FT_congr_app (FT_congr_app
              hft)))) (hwp.2 (Bool.not_eq_true' cv ▸ htk))),
           fun hnt => runT none _ s' hA' hI' hlt hct (FT_none _)
            (hwp.1 (Bool.not_eq_false' cv ▸ hnt))⟩
    | some j =>
      have hth := jnzSetup_thread hs
      cases inv with
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hle hlt hfin
        obtain ⟨rfl, rfl, rfl, rfl⟩ := finishJnzBranch_some hfin; obtain ⟨hbr, hce⟩ := hcf.append
        obtain ⟨_, hlab, hrun⟩ := thread_ok (Ψ := fun _ _ _ _ _ _ _ => False) (Q_cur := Q_cur)
          (X_cur := X_cur) hy.toBase ht hD (hth.1 rfl)
        exact branch_ok (fn := fn) (nl := nl) (fwd := fwd) (tgt := some j) hy.toBase hmem hA1 hI1'
          hM1 hfc hbr hlab hs fun s' hA' hI' =>
          ⟨fun htk => hrun (wpRo_to_wpRoInd _ _ (hwp.1 (Bool.bne_false cv ▸ htk))) nv s' σ1 hA'
            (by rw [isZeroLeaf_effExtStack]; exact inv_ro_iff.mpr ⟨hdisj, hI'⟩),
           fun hnt => runE ft _ s' hA' hI' hle hce (FT_congr_app (FT_congr_app hft))
            (hwp.2 (Bool.bne_false cv ▸ hnt))⟩
      | true =>
        simp only [ite_true] at hle hlt hfin
        obtain ⟨rfl, rfl, rfl, rfl⟩ := finishJnzBranch_some hfin; obtain ⟨hbr, hct⟩ := hcf.append
        obtain ⟨_, hlab, hrun⟩ := thread_ok (Ψ := fun _ _ _ _ _ _ _ => False) (Q_cur := Q_cur)
          (X_cur := X_cur) hy.toBase he hD (hth.2 rfl)
        exact branch_ok (fn := fn) (nl := nl) (fwd := fwd) (tgt := some j) hy.toBase hmem hA1 hI1'
          hM1 hfc hbr hlab hs fun s' hA' hI' =>
          ⟨fun htk => hrun (wpRo_to_wpRoInd _ _ (hwp.2 (Bool.not_eq_true' cv ▸ htk))) nv s' σ1 hA'
            (by rw [isZeroLeaf_effExtStack]; exact inv_ro_iff.mpr ⟨hdisj, hI'⟩),
           fun hnt => runT ft _ s' hA' hI' hlt hct (FT_congr_app (FT_congr_app hft))
            (hwp.1 (Bool.not_eq_false' cv ▸ hnt))⟩
private theorem lowerExprStack_correct (hy : StackHyps T host hints E Γ s₀ n nX k_in bound tables
    ro) {G : VCtx} {D : Ctx Cont LNat} {e₁ : Expr Val Cont rs} {e₂ : Expr VNat LNat rs} (hwf : Wf G
    D e₁ e₂) : MotiveStack T host hints E tables ro Γ fn s₀ ra n nX k_in Rf Q X usesYmm G D e₁ e₂ :=
      by
  refine Wf.induct (motive := fun G D e₁ e₂ _ => MotiveStack T host hints E tables ro Γ fn s₀ ra n
    nX k_in Rf Q X usesYmm G D e₁ e₂) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hwf
  · intro G D ts op₁ op₂ k₁ k₂ hop _ ih nv nl ip st ft fwd fwdTgts spCur Rest Q_cur X_cur c nv' nl'
      ip' k s σ m hl hc hft hFb hSc hRec hD hA hM hI hwp
    refine lowerExprStack_let_elim hl fun mc st1 co st2 ck hp hlop hlk hceq => ?_; subst hceq
    obtain ⟨hc1, hck⟩ := hc.append; obtain ⟨hmc, hco⟩ := hc1.append; dsimp only [wpRo] at hwp
    refine stepPre_ok hy.spE hp hmc hA hI fun s1 σ1 hA1 hI1 => ?_
    obtain ⟨hdisj, hI1'⟩ := inv_ro_iff.mp hI1
    exact lowerOp_ok hy.spE hy.toBase.saved_cs hop hlop hco hA1 (stepPre_memDefs hp ▸ hM) hI1' hwp
      fun rvs s2 hP hA2 hM2 hI2 => run_congr_app (ih rvs (Tup.levels ts nv)
      (nv + ts.length) nl (ip + 1) st2 ft fwd fwdTgts spCur Rest Q_cur X_cur ck nv' nl' ip' _ s2 σ1
      m hlk hck (FT_congr_app hft) hFb hSc hRec (hD.weaken fun _ hp =>
      List.mem_append_right _ hp) hA2 hM2 (inv_ro_iff.mpr ⟨hdisj, hI2⟩) hP)
  · intro G D sym k₁ k₂ _ ih nv nl ip st ft fwd fwdTgts spCur Rest Q_cur X_cur c nv' nl' ip' k s σ m
      hl hc hft hFb hSc hRec hD hA hM hI hwp
    refine lowerExprStack_roAddr_elim hl fun mc st1 co st2 ck hp hlr hlk hceq => ?_; subst hceq
    obtain ⟨hc1, hck⟩ := hc.append; obtain ⟨hmc, hco⟩ := hc1.append
    dsimp only [wpRo] at hwp; obtain ⟨p, hpAddr, hwk⟩ := hwp
    refine stepPre_ok hy.spE hp hmc hA hI fun s1 σ1 hA1 hI1 => ?_
    obtain ⟨hdisj, hI1'⟩ := inv_ro_iff.mp hI1
    exact lowerRoAddr_ok hy.toBase.saved_cs (hy.roAddrOk sym p hpAddr) hlr hco hA1 (stepPre_memDefs
      hp ▸ hM) hI1' fun s2 hA2 hM2 hI2 => run_congr_app (ih p nv (nv + 1) nl
      (ip + 1) st2 ft fwd fwdTgts spCur Rest Q_cur X_cur ck nv' nl' ip' _ s2 σ1 m hlk hck
      (FT_congr_app hft) hFb hSc hRec (hD.weaken fun _ hp => List.mem_cons_of_mem _ hp)
      hA2 hM2 (inv_ro_iff.mpr ⟨hdisj, hI2⟩) hwk)
  · intro _ _ _ _ _ _ _; unfold MotiveStack; intros; rename_i hwp; exact hwp.elim
  · intro G D t a₁ a₂ k₁ k₂ ha _ ih nv nl ip st ft fwd fwdTgts spCur Rest Q_cur X_cur c nv' nl' ip'
      k s σ m hl hc hft hFb hSc hRec hD hA hM hI hwp
    refine lowerExprStack_load_elim hl fun mc st1 co st2 ck hp hll hlk hceq => ?_; subst hceq
    obtain ⟨hc1, hck⟩ := hc.append; obtain ⟨hmc, hco⟩ := hc1.append
    dsimp only [wpRo] at hwp; obtain ⟨v, hv, hwk⟩ := hwp
    refine stepPre_ok hy.spE hp hmc hA hI fun s1 σ1 hA1 hI1 => ?_
    obtain ⟨hdisj, hI1'⟩ := inv_ro_iff.mp hI1
    exact lowerLoad_ok hy.spE hy.toBase.saved_cs ha hll hco hA1 (stepPre_memDefs hp ▸ hM) hI1' hv
      fun s2 hA2 hM2 hI2 => run_congr_app (ih v nv (nv + 1) nl (ip + 1) st2 ft
        fwd fwdTgts spCur Rest Q_cur X_cur ck nv' nl' ip' _ s2 σ1 m hlk hck
        (FT_congr_app hft) hFb hSc hRec
        (hD.weaken fun _ hp => List.mem_cons_of_mem _ hp) hA2 hM2 (inv_ro_iff.mpr ⟨hdisj, hI2⟩) hwk)
  · intro G D t v₁ v₂ a₁ a₂ k₁ k₂ hv ha _ ih nv nl ip st ft fwd fwdTgts spCur Rest Q_cur X_cur c
      nv' nl' ip' k s σ m hl hc hft hFb hSc hRec hD hA hM hI hwp
    refine lowerExprStack_store_elim hl fun mc st1 co st2 ck hp hls hlk hceq => ?_; subst hceq
    obtain ⟨hc1, hck⟩ := hc.append; obtain ⟨hmc, hco⟩ := hc1.append; dsimp only [wpRo] at hwp
    refine stepPre_ok hy.spE hp hmc hA hI fun s1 σ1 hA1 hI1 => ?_
    obtain ⟨hdisj, hI1'⟩ := inv_ro_iff.mp hI1; have hdisjM := Std.ExtHashMap.disjoint_symm hdisj
    have hdisj' : ro.mem.inter (storeMem m t a₁.val v₁.val) = ∅ :=
      Std.ExtHashMap.disjoint_symm (storeMem_inter_eq_empty_of_disjoint hdisjM hwp.1)
    have hsmEq : storeMem (roLoadMem ro.mem m) t a₁.val v₁.val =
        roLoadMem ro.mem (storeMem m t a₁.val v₁.val) := by
      rw [roLoadMem_comm_of_disjoint hdisjM, ← storeMem_union_of_disjoint hdisjM hwp.1,
        roLoadMem_comm_of_disjoint (Std.ExtHashMap.disjoint_symm hdisj')]
    refine lowerStore_ok hy.spE hv ha hls hco hA1 (stepPre_memDefs hp ▸ hM) hI1'
      (by rw [roLoadMem_comm_of_disjoint hdisjM]; exact storeOk_union_of_disjoint hdisjM hwp.1)
      fun s2 hA2 hM2 hI2 => ?_
    rw [hsmEq] at hM2 hI2
    exact run_congr_app (ih nv nl (ip + 1) st2 ft fwd fwdTgts spCur Rest Q_cur
      X_cur ck nv' nl' ip' _ s2 σ1 _ hlk hck (FT_congr_app hft) hFb hSc hRec
      hD hA2 hM2 (inv_ro_iff.mpr ⟨hdisj', hI2⟩) hwp.2)
  · intro _ _ _ _ _ _ _ _ _ _ hargs _ ih; exact lowerExprStack_call_ok hy hargs ih
  · intro _ _ _ _ _ _ _ _ _ _ _ hidx hargs _ ih; exact lowerExprStack_callTable_ok hy hidx hargs ih
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _; unfold MotiveStack; intros; rename_i hwp; exact hwp.elim
  · intro _ _ _ _ _ _ _ _ _ _ _ ihb ihk; exact lowerExprStack_stackalloc_ok hy ihb ihk
  · intro _ _ _ _ _ _ _ _ hcr ht he iht ihe; exact lowerExprStack_jnz_ok hy hcr ht he iht ihe
  · intro G D ts j₁ j₂ args₁ args₂ hj hargs nv nl ip st ft fwd fwdTgts spCur Rest Q_cur X_cur c nv'
      nl' ip' k s σ m hl hc hft _ _ _ hD hA _hM hI hwp
    refine lowerExprStack_jump_elim hl fun mc st1 en argTgts sc st2 hp hen hjt hlocs hsh hez hceq
      hnve hnle hipe => ?_; subst hceq hnve hnle hipe
    obtain ⟨⟨kℓ, hlabℓ⟩, G', hGs, rfl⟩ := hD ts j₁ j₂ hj
    dsimp only [wpRo] at hwp; simp only [List.append_assoc] at hc hft
    obtain ⟨hmc, hc2⟩ := hc.append; obtain ⟨hsc, hc3⟩ := hc2.append
    simp only [List.all_eq_true] at hlocs
    refine stepPre_ok hy.spE hp hmc hA hI fun s1 σ1 hA1 hI1 =>
      shuffle_ok hy.spE hsh hsc hA1 hI1 fun s2 σ2 hok hA2 hI2 => ?_
    obtain ⟨hlZ, hpZ⟩ := entryZOk_ok hA2 hargs hjt hez
    by_cases hfj : (ft == some (tgtLab fwd j₂)) = true
    · simp only [hfj, ite_true, List.append_nil] at hft hc3
      exact enter_labJ hy.toBase hGs hargs hen hjt hok hlZ hpZ
        (by rw [isZeroLeaf_effExtStack]; exact hI2)
        (by simpa [Nat.add_assoc] using hft (tgtLab fwd j₂) (by simpa using hfj)) hwp
    · simp only [hfj, Bool.false_eq_true, ite_false] at hc3
      exact T.gprSpec.jmp_spec hc3 (labelAddr_of_unique hy.unique hlabℓ) fun s3 hfr hm => enter_labJ
        hy.toBase hGs hargs hen hjt (fun p hp => LocOk.frame hfr (hok p hp) (jumpLocOk_spec (hlocs p
        hp)).1 (fun _ _ => List.not_mem_nil) (fun _ _ => FlagMask.disjoint_none _)) (LiveZOk.frame
        hfr (fun _ => Or.inr trivial) (fun p hp r hr => (jumpLocOk_spec (hlocs p
        (List.mem_append_left _ hp))).1 r hr) hlZ) (paramsZOk_frame_jump hfr hjt (fun p hp r hr =>
        (jumpLocOk_spec (hlocs p (List.mem_append_right _ hp))).1 r hr) hpZ)
        (by rw [isZeroLeaf_effExtStack]; exact hI2.keep hm (keep_of_frame_scratch hfr)) hlabℓ hwp
  · intro G D vs₁ vs₂ hvs nv nl ip st ft fwd fwdTgts spCur Rest Q_cur X_cur c nv' nl' ip' k s σ m
      hl hc _ _ _ hRec _ hA _hM hI hwp
    refine lowerExprStack_ret_elim hl fun mc st1 retLocs hp hrl hl =>
      lowerTail_elim hl fun tgts sc st2 htg hsh hceq _ _ _ => ?_
    subst hceq; simp only [List.append_assoc] at hc; obtain ⟨hmc, hc2⟩ := hc.append
    obtain ⟨hsc, hc3⟩ := hc2.append; dsimp only [wpRo] at hwp
    obtain ⟨m_fn, hQfn, hmap⟩ := hRec.reclaimQ _ m hwp
    exact stepPre_ok hy.spE hp hmc hA hI fun s1 σ1 hA1 hI1 => shuffle_ok hy.spE hsh hsc hA1 hI1 fun
      s2 σ2 hok hA2 hI2 => ret_ok hy.toBase hvs hrl htg
        (by simpa only [List.append_assoc] using hc3) hok hA2
        (by rw [← rfTop_ro_comm]; rw [← isZeroLeaf_effExtStack] at hI2
            exact hI2.reframe (reframe_ro hmap)) hQfn
  · intro G D f as args₁ args₂ hargs nv nl ip st ft fwd fwdTgts spCur Rest Q_cur X_cur c nv' nl'
      ip' k s σ m hl hc _ _ _ hRec _ hA _hM hI hwp
    refine lowerExprStack_exit_elim hl fun mc st1 argLocs hp hal hex hl =>
      lowerTail_elim hl fun tgts sc st2 htg hsh hceq _ _ _ => ?_
    subst hceq; simp only [List.append_assoc] at hc; obtain ⟨hmc, hc2⟩ := hc.append
    obtain ⟨hsc, hc3⟩ := hc2.append; dsimp only [wpRo] at hwp
    obtain ⟨m_fn, hXfn, hmap⟩ := hRec.reclaimX f as _ m hwp
    exact stepPre_ok hy.spE hp hmc hA hI fun s1 σ1 hA1 hI1 => shuffle_ok hy.spE hsh hsc hA1 hI1 fun
      s2 σ2 hok hA2 hI2 => exit_ok hy.toBase hargs hex hal htg
        (by simpa only [List.append_assoc] using hc3) hok hA2
        (by rw [← rfTop_ro_comm]; rw [← isZeroLeaf_effExtStack] at hI2
            exact hI2.reframe (reframe_ro hmap)) hXfn
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hwp; exact False.elim hwp
  · intro _ _ _ _ _ _ _ hb _ ihb ihk; exact lowerExprStack_group_ok hy hb ihb ihk
end StackCore
/-! ## 7. Main Function-Level Soundness Theorems -/
/-- **Main theorem (with stack arguments, call tables & SLRO `.rodata`):** a successfully lowered
well-formed function satisfies `Target.FnSpecRoStack`. -/
public theorem lowerFnStack_tables_ro_correct (T : Target) (host : T.mach.Host) (hints :
    T.toIsa.Hints) (E : Ext) (tables : List CallTable) (ro : RoState) (f : Fn) (Γ : Env) (n nX :
    Nat) (bound : Sym → Nat) {code : List T.Directive} {k₀ : Nat} (hfs : FrameStackOk T) (hwf :
    f.Wf) (hl : lowerFnStack T.toIsa hints E f tables = .ok code) (hc : code.IsInfixAt (T.mach.prog
    host) k₀) (hu : T.LabelsUnique host) (hfr : effFrameStack T.toIsa hints E tables
    (T.toIsa.stackArgCount f.as) ≤ n) (hn : n + T.frame.raBytes + 8 * T.toIsa.stackArgCount f.as ≤ 2
    ^ 64) (hcal : ∀ g as bs, (g, as, bs) ∈ E.callees → T.FnSpecRoStack host ro g (Γ g as bs) (bound
    g) nX ∧ effFrameStack T.toIsa hints E tables (T.toIsa.stackArgCount f.as) + T.frame.raBytes +
    bound g ≤ n) (hex : ∀ g, g ∈ E.exits → T.Defined host g ∧ nX ≤ n) (htables : T.TablesOk host
    tables) (hro : T.RoAddrOk host ro) : T.FnSpecRoStack host ro f.name (Func.specRo ro Γ f.body) n
    nX := by
  refine lowerFnStack_elim hl fun argLocs _ unpackCode st0 c nv' nl' ip' hsv hal _ hucSpec hb hle
    hceq => ?_; subst hceq
  intro args m Q X hspec locs s ra R hargs hra hspE hmem
  have : locs = argLocs := Option.some.inj (hargs.1.symm.trans hal); subst locs
  have hy : StackHyps T host hints E Γ s n nX (T.toIsa.stackArgCount f.as) bound tables ro :=
    ⟨hfs, hu, hspE, hfr, hn, fun r hr => by simpa using hsv.2 r hr, listNodup_nodup hsv.1,
     hcal, hex, htables, hro⟩
  have hmd0 : st0.memDefs = .empty := bindAbiParamsStack_memDefs f.as argLocs 0 _ st0 hb
  obtain ⟨hlab, hrest⟩ := List.IsInfixAt.cons hc; rw [labelAddr_of_unique hu hlab]
  refine eventually_trans _ (FnPost T host s ra n nX (Eq ro.mem ⋆
    (region (T.mach.getGpr s T.frame.sp + BitVec.ofNat 64 T.frame.raBytes)
      (8 * T.toIsa.stackArgCount f.as) ⋆ R)) Q X) _ _ ?_ fun _ hp => .done _ (by
    rcases hp with ⟨hpc, rets, m', hQ, hrets, hrest', hmem'⟩ |
      ⟨sym', cs, xs, m', hX, hdef, hpc, hargs', hsp, ra', n', F, hnX, hb', hra', hmem'⟩
    · exact Or.inl ⟨hpc, rets, m', hQ, hrets, hrest', by
        rw [exitStack_split hn]; fperm hmem'⟩
    · exact Or.inr ⟨sym', cs, xs, m', hX, hdef, hpc, hargs', hsp, ra', n',
        F ⋆ region (T.mach.getGpr s T.frame.sp + BitVec.ofNat 64 T.frame.raBytes)
          (8 * T.toIsa.stackArgCount f.as), hnX, hb', hra', by fperm hmem'⟩)
  refine T.frameSpec.label_spec hlab ?_; obtain ⟨hpro, hbody⟩ := List.IsInfixAt.append hrest
  refine fn_entry_stack_ok hy hargs hra hmem hucSpec hb hpro fun s' σ hA hI => ?_
  let RfIn : Mem 64 → Prop := region (T.mach.getGpr s T.frame.sp + BitVec.ofNat 64 T.frame.raBytes)
      (8 * T.toIsa.stackArgCount f.as) ⋆ R
  let Rest0 : Mem 64 → Prop := if isZeroLeafStack T.toIsa hints E tables
    (T.toIsa.stackArgCount f.as) then RfIn else SlabPad T (hL hints) s ⋆ RfIn
  have hRfEq : RfAt T (hL hints) s
      (isZeroLeafStack T.toIsa hints E tables (T.toIsa.stackArgCount f.as)) 0 Rest0 =
      RfTop T (hL hints) s
        (isZeroLeafStack T.toIsa hints E tables (T.toIsa.stackArgCount f.as)) RfIn :=
    rfAt_zero_eq_rfTop fun hzl => by
      have h1 : 8 * (hL hints).totalSlots ≤ frame T (hL hints) := T.frameSpec.slots_le_frameSize _
      have hFn : frame T (hL hints) ≤ n := by
        have hfl := hy.frame_le
        simp only [effFrameStack, hzl, Bool.false_eq_true, ↓reduceIte] at hfl
        simpa [frame, Hints.toLocalHints_totalSlots] using hfl
      have h2 : (hL hints).frameLocalSlots ≤ (hL hints).totalSlots := Nat.le_add_right _ _
      exact Nat.le_trans (Nat.mul_le_mul_left 8 h2) (Nat.le_trans h1 (Nat.le_trans hFn (Nat.le_trans
        (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hy.stack_bound))))
  exact lowerExprStack_correct (usesYmm := fnUsesYmm (hL hints) f)
    (fn := f.name) (Q := Q) (X := X) (Rf := RfIn) (ra := ra) hy
    (hwf Val VNat Cont LNat args (Tup.levels f.as 0))
    f.as.length 0 0 st0 none .empty .empty 0 Rest0 Q X c nv' nl' ip' _ s' σ m hle hbody
    (FT_none _)
    ⟨fun _ _ h => (by rw [Trie.find?_empty] at h; cases h),
     fun _ h => (by rw [Trie.find?_empty] at h; cases h)⟩
    (fun _ _ _ h => by cases h)
    { reclaimQ := fun _ m_out hQ => ⟨m_out, hQ, fun _ hM => by
        rw [isZeroLeaf_effExtStack] at hM ⊢; exact hRfEq ▸ hM⟩
      reclaimX := fun _ _ _ m_out hX => ⟨m_out, hX, fun _ hM => by
        rw [isZeroLeaf_effExtStack] at hM ⊢; exact hRfEq ▸ hM⟩ }
    (fun _ _ _ h => by cases h) hA (hmd0 ▸ MemDefsOk.empty _ _ _)
    (by rwa [hRfEq, rfTop_ro_comm]) hspec
end Rega
end LeanQbe.T
