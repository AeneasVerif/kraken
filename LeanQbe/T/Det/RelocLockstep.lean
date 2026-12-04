/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocOpLemmas
public import LeanQbe.T.Det.RelocExtend
public import LeanQbe.T.Det.FlatInterpDet

/-!
# Lock-Step Relocation Soundness Metatheorem (`relocCheck_sound`, Theorem A + B Composition)

Proves the core Theorem B soundness metatheorem over `LeanQbe.T.FlatInterp`:
- **`RelocEntriesRel` / `RelocFramesRel`:** Frame-stack invariant matching runtime `GroupFrame`s
  across two runs against the checker's `List (List LabelSpec)`.
- **`relocCheckFlatAux_lockstep`:** Single-induction same-fuel lock-step simulation across any
  `GoodPair`: if `relocCheckFlatAux` succeeds, run 1 returns `.ok r₁ m₁'`, and run 2 is UB-free
  (`≠ .ub`), then run 2 returns `.ok r₂ m₂'` at the same fuel preserving `TupValRel` and `MemRel`.
- **`Fn.relocCheck_sound` / `Module.relocCheck_sound`:** Arbitrary-fuel `FnRelocOK` via
  `interpFn_mono` (`FlatInterpDet.lean`).
- **`Fn.detOutcome_reloc_any_valid` / `Module.detOutcome_reloc_moduleOk`:** Theorem A + B
  composition using `GoodPair.exists_mid` (`V_mid` chaining) to prove `detOutcome` is
  relocation-invariant across ANY two valid placements (zero `GoodPair` hypothesis) and depends
  solely on logical input bytes, independent of buffer base addresses.
-/

namespace LeanQbe.T

public section

/-! ## 1. Label-Frame Stack Invariant (`RelocEntriesRel`, `RelocFramesRel`) -/

/-- Per-entry relation linking runtime `GroupFrame.entries` to checker `LabelSpec`s. -/
inductive RelocEntriesRel (cfg : RelocCfg) (sigs : SigLookup) (hints : BlockHints)
    (retKinds : List RKind) {rs : List Ty}
    (ls_chk : List (List LabelSpec)) (nv_f : Nat) (env_f : Trie VarInfo) :
    List ((_ts : List Ty) × TFlat rs) → List LabelSpec → Prop
  | nil : RelocEntriesRel cfg sigs hints retKinds ls_chk nv_f env_f [] []
  | cons {ts : List Ty} (b : TFlat rs) (ks : List RKind)
      {entries : List ((_ts : List Ty) × TFlat rs)} {specs : List LabelSpec} :
      ks.length = ts.length →
      (∃ hid_b hid_b',
        relocCheckFlatAux cfg sigs hints retKinds ls_chk (nv_f + ts.length)
          (insertRKinds env_f nv_f ks) hid_b b = some hid_b') →
      RelocEntriesRel cfg sigs hints retKinds ls_chk nv_f env_f entries specs →
      RelocEntriesRel cfg sigs hints retKinds ls_chk nv_f env_f
        (⟨ts, b⟩ :: entries) ((ts, ks) :: specs)

/-- Frame-stack invariant relating two runtime label stacks `(ls₁, ls₂)` to the checker's
`List (List LabelSpec)` stack `ls_chk`. -/
inductive RelocFramesRel (cfg : RelocCfg) (sigs : SigLookup) (hints : BlockHints)
    (retKinds : List RKind) (ρ₁ ρ₂ : Placement) {rs : List Ty} :
    List (GroupFrame rs) → List (GroupFrame rs) → List (List LabelSpec) → Prop
  | nil : RelocFramesRel cfg sigs hints retKinds ρ₁ ρ₂ [] [] []
  | cons (entries : List ((_ts : List Ty) × TFlat rs))
      (vs₁ vs₂ : List ((t : Ty) × Val t))
      (specs : List LabelSpec)
      (rest₁ rest₂ : List (GroupFrame rs)) (rest_chk : List (List LabelSpec))
      (nv_f : Nat) (env_f : Trie VarInfo) :
      RelocEnvRel cfg ρ₁ ρ₂ nv_f env_f vs₁ vs₂ →
      RelocEntriesRel cfg sigs hints retKinds (specs :: rest_chk) nv_f env_f entries specs →
      RelocFramesRel cfg sigs hints retKinds ρ₁ ρ₂ rest₁ rest₂ rest_chk →
      RelocFramesRel cfg sigs hints retKinds ρ₁ ρ₂
        (⟨entries, vs₁⟩ :: rest₁) (⟨entries, vs₂⟩ :: rest₂) (specs :: rest_chk)

private theorem RelocEntriesRel.length {cfg : RelocCfg} {sigs : SigLookup} {hints : BlockHints}
    {retKinds : List RKind} {rs : List Ty} {ls_chk : List (List LabelSpec)}
    {nv_f : Nat} {env_f : Trie VarInfo}
    {entries : List ((_ts : List Ty) × TFlat rs)} {specs : List LabelSpec}
    (h : RelocEntriesRel cfg sigs hints retKinds ls_chk nv_f env_f entries specs) :
    entries.length = specs.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ ih => simp [ih]

private theorem RelocEntriesRel.append {cfg : RelocCfg} {sigs : SigLookup} {hints : BlockHints}
    {retKinds : List RKind} {rs : List Ty} {ls_chk : List (List LabelSpec)}
    {nv_f : Nat} {env_f : Trie VarInfo}
    {e1 e2 : List ((_ts : List Ty) × TFlat rs)} {s1 s2 : List LabelSpec}
    (h1 : RelocEntriesRel cfg sigs hints retKinds ls_chk nv_f env_f e1 s1)
    (h2 : RelocEntriesRel cfg sigs hints retKinds ls_chk nv_f env_f e2 s2) :
    RelocEntriesRel cfg sigs hints retKinds ls_chk nv_f env_f (e1 ++ e2) (s1 ++ s2) := by
  induction h1 with
  | nil => exact h2
  | cons b ks hlen hchk _ ih =>
    simp only [List.cons_append]
    exact .cons b ks hlen hchk ih

private theorem RelocEntriesRel.listGet? {cfg : RelocCfg} {sigs : SigLookup} {hints : BlockHints}
    {retKinds : List RKind} {rs : List Ty} {ls_chk : List (List LabelSpec)}
    {nv_f : Nat} {env_f : Trie VarInfo}
    {entries : List ((_ts : List Ty) × TFlat rs)} {specs : List LabelSpec}
    (h : RelocEntriesRel cfg sigs hints retKinds ls_chk nv_f env_f entries specs) :
    ∀ {idx : Nat} {ts : List Ty} {ks : List RKind},
      listGet? specs idx = some (ts, ks) →
      ∃ b : TFlat rs, listGet? entries idx = some ⟨ts, b⟩ ∧
        ks.length = ts.length ∧
        ∃ hid_b hid_b',
          relocCheckFlatAux cfg sigs hints retKinds ls_chk (nv_f + ts.length)
            (insertRKinds env_f nv_f ks) hid_b b = some hid_b' := by
  induction h with
  | nil => intro idx _ _ hg; cases idx <;> cases hg
  | cons b ks hlen hchk _ ih =>
    intro idx ts' ks' hg
    cases idx with
    | zero =>
      dsimp only [LeanQbe.T.listGet?, Option.some.injEq, Prod.mk.injEq] at hg
      rcases hg with ⟨rfl, rfl⟩
      exact ⟨b, rfl, hlen, hchk⟩
    | succ j => exact ih hg

private theorem pushLabelSpecs_acc (hints : BlockHints) :
    ∀ (sig : List (List Ty)) (hid : Nat) (acc : List LabelSpec),
      pushLabelSpecs hints sig hid acc = (pushLabelSpecs hints sig hid []).map (· ++ acc)
  | [], _, _ => rfl
  | ts :: rest, hid, acc => by
      dsimp only [pushLabelSpecs]
      cases hints.find? hid with
      | some ks =>
        dsimp only; split
        · rw [pushLabelSpecs_acc hints rest (hid + 1) ((ts, ks) :: acc),
              pushLabelSpecs_acc hints rest (hid + 1) [(ts, ks)]]
          cases pushLabelSpecs hints rest (hid + 1) [] with
          | none => rfl
          | some xs => simp [List.append_assoc]
        · rfl
      | none =>
        dsimp only; split
        · rw [pushLabelSpecs_acc hints rest (hid + 1) ((ts, ts.map fun _ => .scal .any) :: acc),
              pushLabelSpecs_acc hints rest (hid + 1) [(ts, ts.map fun _ => .scal .any)]]
          cases pushLabelSpecs hints rest (hid + 1) [] with
          | none => rfl
          | some xs => simp [List.append_assoc]
        · rfl

private theorem relocCheckBlocksAux_entriesRel {cfg : RelocCfg} {sigs : SigLookup}
    {hints : BlockHints} {retKinds : List RKind} {rs : List Ty}
    {ls_chk : List (List LabelSpec)} {nv : Nat} {env : Trie VarInfo} :
    ∀ {sig : List (List Ty)} {bodies : TBlocks rs sig}
      {frame : List LabelSpec} {hid curHid hid' : Nat},
      pushLabelSpecs hints sig hid [] = some frame →
      relocCheckBlocksAux cfg sigs hints retKinds ls_chk nv env hid curHid bodies = some hid' →
      RelocEntriesRel cfg sigs hints retKinds ls_chk nv env (pushTBlocks bodies []) frame
  | [], .nil, _, _, _, _, hps, _ => by
      dsimp only [pushLabelSpecs] at hps
      cases hps
      exact .nil
  | ts :: rest, .cons b bs, frame, hid, curHid, hid', hps, hb => by
      dsimp only [pushLabelSpecs] at hps
      simp only [relocCheckBlocksAux] at hb
      have hstep : ∀ (ks : List RKind),
          (if (ks.length == ts.length) = true then
            pushLabelSpecs hints rest (hid + 1) [(ts, ks)] else none) = some frame →
          (if (ks.length == ts.length) = true then
            match relocCheckFlatAux cfg sigs hints retKinds ls_chk (nv + ts.length)
                (insertRKinds env nv ks) curHid b with
            | some nextHid =>
                relocCheckBlocksAux cfg sigs hints retKinds ls_chk nv env (hid + 1) nextHid bs
            | none => none
          else none) = some hid' →
          RelocEntriesRel cfg sigs hints retKinds ls_chk nv env
            (pushTBlocks (TBlocks.cons (ts := ts) b bs) []) frame := by
        intro ks hps' hb'
        split at hps'
        · next hlen =>
          simp only [hlen, ↓reduceIte] at hb'
          rw [pushLabelSpecs_acc hints rest (hid + 1) [(ts, ks)]] at hps'
          cases hps0 : pushLabelSpecs hints rest (hid + 1) [] with
          | none => rw [hps0] at hps'; cases hps'
          | some frame0 =>
            rw [hps0] at hps'
            simp only [Option.map_some, Option.some.injEq] at hps'
            subst hps'
            cases hb1 : relocCheckFlatAux cfg sigs hints retKinds ls_chk (nv + ts.length)
                (insertRKinds env nv ks) curHid b with
            | none => rw [hb1] at hb'; cases hb'
            | some nextHid =>
              rw [hb1] at hb'
              have hih := relocCheckBlocksAux_entriesRel hps0 hb'
              change RelocEntriesRel cfg sigs hints retKinds ls_chk nv env
                (pushTBlocks bs [⟨ts, b⟩]) (frame0 ++ [(ts, ks)])
              rw [pushTBlocks_append bs [⟨ts, b⟩]]
              exact hih.append (.cons b ks (beq_iff_eq.mp hlen) ⟨curHid, nextHid, hb1⟩ .nil)
        · cases hps'
      cases hfd : hints.find? hid with
      | some ks => rw [hfd] at hps hb; exact hstep ks hps hb
      | none => rw [hfd] at hps hb; exact hstep (ts.map fun _ => .scal .any) hps hb

private theorem RelocFramesRel.lookup {cfg : RelocCfg} {sigs : SigLookup} {hints : BlockHints}
    {retKinds : List RKind} {ρ₁ ρ₂ : Placement} {rs : List Ty}
    {ls₁ ls₂ : List (GroupFrame rs)} {ls_chk : List (List LabelSpec)}
    (hfr : RelocFramesRel cfg sigs hints retKinds ρ₁ ρ₂ ls₁ ls₂ ls_chk) :
    ∀ {j : Nat} {ts : List Ty} {ks : List RKind},
      lookupLabelSpec ls_chk j = some (ts, ks) →
      ∃ (b : TFlat rs) (vs_tgt₁ vs_tgt₂ : List ((t : Ty) × Val t))
        (ls_tgt₁ ls_tgt₂ : List (GroupFrame rs)) (ls_tgt_chk : List (List LabelSpec))
        (nv_f : Nat) (env_f : Trie VarInfo) (hid_b hid_b' : Nat),
        lookupLabel ls₁ j = some ⟨ts, b, vs_tgt₁, ls_tgt₁⟩ ∧
        lookupLabel ls₂ j = some ⟨ts, b, vs_tgt₂, ls_tgt₂⟩ ∧
        ks.length = ts.length ∧
        RelocEnvRel cfg ρ₁ ρ₂ nv_f env_f vs_tgt₁ vs_tgt₂ ∧
        RelocFramesRel cfg sigs hints retKinds ρ₁ ρ₂ ls_tgt₁ ls_tgt₂ ls_tgt_chk ∧
        relocCheckFlatAux cfg sigs hints retKinds ls_tgt_chk (nv_f + ts.length)
          (insertRKinds env_f nv_f ks) hid_b b = some hid_b' := by
  induction hfr with
  | nil => intro j _ _ hlk; cases hlk
  | cons entries vs₁ vs₂ specs rest₁ rest₂ rest_chk nv_f env_f henv_f hent hrest ih =>
    intro j ts ks hlk
    have hlen := hent.length
    dsimp only [lookupLabelSpec] at hlk
    dsimp only [lookupLabel]
    rw [hlen]
    by_cases hlt : j < specs.length
    · simp only [hlt, ↓reduceIte] at hlk ⊢
      obtain ⟨b, hget, hklen, hid_b, hid_b', hbchk⟩ := hent.listGet? hlk
      rw [hget]
      exact ⟨b, vs₁, vs₂, ⟨entries, vs₁⟩ :: rest₁, ⟨entries, vs₂⟩ :: rest₂, specs :: rest_chk,
        nv_f, env_f, hid_b, hid_b', rfl, rfl, hklen, henv_f,
        .cons entries vs₁ vs₂ specs rest₁ rest₂ rest_chk nv_f env_f henv_f hent hrest, hbchk⟩
    · simp only [hlt, ↓reduceIte] at hlk ⊢
      exact ih hlk

/-! ## 2. Callee Checked Condition & Core Same-Fuel Lock-Step Theorem -/

/-- Every callable function in `M` with a signature in `sigs` passes `Func.relocCheck` for some
untrusted `BlockHints`. -/
@[expose] def CalleeRelocChecked (cfg : RelocCfg) (sigs : SigLookup) (M : Module) : Prop :=
  ∀ (f : Sym) (as bs : List Ty) (body : Func as bs) (sig : RelocSig),
    lookupFn M f as bs = some body →
    sigs f = some sig →
    ∃ hints, body.relocCheck cfg sigs hints sig = true

/-- Check that every function in a shard `fns` passes `Fn.relocCheckTbl` under `cfg`, `tbl`, and
`hintsOf`. -/
@[expose] def fnsRelocChecked (cfg : RelocCfg) (tbl : SigTable)
    (hintsOf : Sym → BlockHints) (fns : List Fn) : Bool :=
  fns.all fun fn => fn.relocCheckTbl cfg tbl (hintsOf fn.name)

theorem fnsRelocChecked_append {cfg : RelocCfg} {tbl : SigTable}
    {hintsOf : Sym → BlockHints} {xs ys : List Fn}
    (hx : fnsRelocChecked cfg tbl hintsOf xs = true)
    (hy : fnsRelocChecked cfg tbl hintsOf ys = true) :
    fnsRelocChecked cfg tbl hintsOf (xs ++ ys) = true := by
  simp only [fnsRelocChecked] at hx hy ⊢
  rw [List.all_append, hx, hy]; rfl

theorem fnsRelocChecked_take_drop {cfg : RelocCfg} {tbl : SigTable}
    {hintsOf : Sym → BlockHints} (n : Nat) {xs : List Fn}
    (h1 : fnsRelocChecked cfg tbl hintsOf (xs.take n) = true)
    (h2 : fnsRelocChecked cfg tbl hintsOf (xs.drop n) = true) :
    fnsRelocChecked cfg tbl hintsOf xs = true := by
  rw [← List.take_append_drop n xs]
  exact fnsRelocChecked_append h1 h2

theorem fnsRelocChecked_drop_split {cfg : RelocCfg} {tbl : SigTable}
    {hintsOf : Sym → BlockHints} (k n : Nat) {xs : List Fn}
    (h1 : fnsRelocChecked cfg tbl hintsOf ((xs.drop k).take n) = true)
    (h2 : fnsRelocChecked cfg tbl hintsOf (xs.drop (k + n)) = true) :
    fnsRelocChecked cfg tbl hintsOf (xs.drop k) = true := by
  refine fnsRelocChecked_take_drop n h1 ?_
  rw [List.drop_drop]
  exact h2

/-- Compose sharded per-subsystem `fnsRelocChecked` certificates into a single module-wide
`CalleeRelocChecked` without re-running `t_kernel_rfl`. -/
theorem CalleeRelocChecked.of_fnSubsets {cfg : RelocCfg} {tbl : SigTable} {M : Module}
    {subsets : List (List Fn)}
    (hcov : ∀ fn ∈ M.fns, (tbl.lookup fn.name).isSome = true → ∃ s ∈ subsets, fn ∈ s)
    (hchk : ∀ s ∈ subsets, ∃ hintsOf, fnsRelocChecked cfg tbl hintsOf s = true) :
    CalleeRelocChecked cfg tbl.lookup M := by
  intro f as bs body sig hlook hsig
  dsimp only [lookupFn] at hlook
  cases hfind : M.fns.find? (fun fn => fn.name == f && Ty.listBeq fn.as as &&
      Ty.listBeq fn.rs bs) with
  | none => rw [hfind] at hlook; cases hlook
  | some fn =>
    rw [hfind] at hlook; dsimp only at hlook
    have hmem : fn ∈ M.fns := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at hpred
    rcases hpred with ⟨⟨hname, _⟩, _⟩
    cases h1 : listTyDecEq fn.as as with
    | isFalse _ => rw [h1] at hlook; cases hlook
    | isTrue heq1 =>
      cases h2 : listTyDecEq fn.rs bs with
      | isFalse _ => rw [h1, h2] at hlook; cases hlook
      | isTrue heq2 =>
        rw [h1, h2] at hlook; cases hlook
        have hsome : (tbl.lookup fn.name).isSome = true := by rw [hname, hsig]; rfl
        obtain ⟨s, hs_mem, hfn_s⟩ := hcov fn hmem hsome
        obtain ⟨hintsOf, hshard⟩ := hchk s hs_mem
        have hall := List.all_eq_true.mp hshard fn hfn_s
        dsimp only [Fn.relocCheckTbl, Fn.relocCheck] at hall
        rw [hname, hsig] at hall
        subst heq1; subst heq2
        exact ⟨hintsOf f, hall⟩

/-- Lift any `CalleeRelocChecked` certificate across appended regions (`⟨cfg.regions ++ extra⟩`). -/
theorem CalleeRelocChecked.extendRegions {cfg : RelocCfg} {extra : List RegionSpec}
    {sigs : SigLookup} {M : Module} (h : CalleeRelocChecked cfg sigs M) :
    CalleeRelocChecked ⟨cfg.regions ++ extra⟩ sigs M := by
  intro f as bs body sig hlook hsig
  obtain ⟨hints, hchk⟩ := h f as bs body sig hlook hsig
  exact ⟨hints, Func.relocCheck_extendRegions hchk⟩

theorem Module.relocCheck_calleeChecked {cfg : RelocCfg} {tbl : SigTable}
    {hintsOf : Sym → BlockHints} {M : Module}
    (h : M.relocCheck cfg tbl hintsOf = true) :
    CalleeRelocChecked cfg tbl.lookup M :=
  CalleeRelocChecked.of_fnSubsets (subsets := [M.fns])
    (fun fn hmem _ => ⟨M.fns, List.mem_cons_self, hmem⟩)
    (fun s hs => by simp only [List.mem_singleton] at hs; subst hs; exact ⟨hintsOf, h⟩)

/-- Core same-fuel lock-step simulation for `relocCheckFlatAux` across any `GoodPair`.
By induction on `fuel`, handles arbitrary loops (`.group`/`.jump`) and recursive `.call`s in one
pass while extracting run-2 non-failure directly from `interpFlat ... ≠ .ub`. -/
theorem relocCheckFlatAux_lockstep {cfg : RelocCfg} {sigs : SigLookup} {M : Module}
    (hcal : CalleeRelocChecked cfg sigs M) {ρ₁ ρ₂ : Placement} (hg : GoodPair cfg ρ₁ ρ₂) :
    ∀ (fuel : Nat) {rs : List Ty} {retKinds : List RKind} {hints : BlockHints}
      {ls_chk : List (List LabelSpec)} {ls₁ ls₂ : List (GroupFrame rs)}
      {nv : Nat} {env : Trie VarInfo} {vs₁ vs₂ : List ((t : Ty) × Val t)}
      {hid hid' : Nat} {tf : TFlat rs} {m₁ m₂ : Mem 64}
      {r₁ : Tup Val rs} {m₁' : Mem 64},
      RelocFramesRel cfg sigs hints retKinds ρ₁ ρ₂ ls₁ ls₂ ls_chk →
      RelocEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂ →
      MemRel cfg ρ₁ ρ₂ m₁ m₂ →
      relocCheckFlatAux cfg sigs hints retKinds ls_chk nv env hid tf = some hid' →
      interpFlat M fuel ls₁ vs₁ tf m₁ = .ok r₁ m₁' →
      interpFlat M fuel ls₂ vs₂ tf m₂ ≠ .ub →
      ∃ r₂ m₂', interpFlat M fuel ls₂ vs₂ tf m₂ = .ok r₂ m₂' ∧
        TupValRel cfg ρ₁ ρ₂ retKinds rs r₁ r₂ ∧
        MemRel cfg ρ₁ ρ₂ m₁' m₂'
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, _ => by cases h1
  | fuel + 1, rs, retKinds, hints, ls_chk, ls₁, ls₂, nv, env, vs₁, vs₂, hid, hid', tf, m₁, m₂,
      r₁, m₁', hfr, henv, hm, hchk, h1, hne2 => by
      cases tf with
      | let_ op k =>
        dsimp only [interpFlat] at h1 hne2 ⊢
        dsimp only [relocCheckFlatAux] at hchk
        cases hop1 : evalOp vs₁ op with
        | none => rw [hop1] at h1; cases h1
        | some opR₁ =>
          rw [hop1] at h1
          cases hop2 : evalOp vs₂ op with
          | none => rw [hop2] at hne2; exact False.elim (hne2 rfl)
          | some opR₂ =>
            rw [hop2] at hne2; dsimp only at hne2 ⊢
            cases hcop : checkOp cfg nv env op with
            | none => rw [hcop] at hchk; cases hchk
            | some vis =>
              rw [hcop] at hchk; dsimp only at hchk
              split at hchk
              · obtain ⟨_, henv'⟩ := checkOp_sound hg henv op hcop hop1 hop2
                exact relocCheckFlatAux_lockstep hcal hg fuel hfr henv' hm hchk h1 hne2
              · cases hchk
      | load t a k =>
        dsimp only [interpFlat] at h1 hne2 ⊢
        dsimp only [relocCheckFlatAux] at hchk
        cases ha1 : evalArg vs₁ a with
        | none => rw [ha1] at h1; cases h1
        | some a₁ =>
          rw [ha1] at h1; dsimp only at h1
          cases hl1 : loadVal m₁ t a₁ with
          | none => rw [hl1] at h1; cases h1
          | some v₁ =>
            rw [hl1] at h1
            cases ha2 : evalArg vs₂ a with
            | none => rw [ha2] at hne2; exact False.elim (hne2 rfl)
            | some a₂ =>
              rw [ha2] at hne2; dsimp only at hne2 ⊢
              cases hl2 : loadVal m₂ t a₂ with
              | none => rw [hl2] at hne2; exact False.elim (hne2 rfl)
              | some v₂ =>
                rw [hl2] at hne2; dsimp only at hne2 ⊢
                cases hai : argInfo nv env i64 a with
                | none => rw [hai] at hchk; cases hchk
                | some ai =>
                  rw [hai] at hchk; dsimp only at hchk
                  cases hld : checkLoadAddr cfg t ai.kind with
                  | none => rw [hld] at hchk; cases hchk
                  | some p =>
                    rcases p with ⟨resK, refK?⟩
                    rw [hld] at hchk
                    have ha_rel := (argInfo_sound henv hai ha1 ha2).1
                    obtain ⟨hv_rel, href⟩ := load_reloc_sound hg hm hld ha_rel hl1 hl2
                    have henv1 := henv.refineAddrRef ha1 ha2 href
                    have henv2 := henv1.push_ofKind hv_rel
                    exact relocCheckFlatAux_lockstep hcal hg fuel hfr henv2 hm hchk h1 hne2
      | store v a k =>
        dsimp only [interpFlat] at h1 hne2 ⊢
        dsimp only [relocCheckFlatAux] at hchk
        cases hv1 : evalArg vs₁ v with
        | none => rw [hv1] at h1; cases h1
        | some v₁ =>
          cases ha1 : evalArg vs₁ a with
          | none => rw [hv1, ha1] at h1; cases h1
          | some a₁ =>
            rw [hv1, ha1] at h1; dsimp only at h1
            cases hs1 : m₁.loadInt a₁ _ with
            | none => rw [hs1] at h1; cases h1
            | some i₁ =>
              rw [hs1] at h1
              cases hv2 : evalArg vs₂ v with
              | none => rw [hv2] at hne2; exact False.elim (hne2 rfl)
              | some v₂ =>
                cases ha2 : evalArg vs₂ a with
                | none => rw [hv2, ha2] at hne2; exact False.elim (hne2 rfl)
                | some a₂ =>
                  rw [hv2, ha2] at hne2; dsimp only at hne2 ⊢
                  cases hs2 : m₂.loadInt a₂ _ with
                  | none => rw [hs2] at hne2; exact False.elim (hne2 rfl)
                  | some i₂ =>
                    rw [hs2] at hne2; dsimp only at hne2 ⊢
                    cases hvi : argInfo nv env _ v with
                    | none => rw [hvi] at hchk; cases hchk
                    | some vi =>
                      cases hai : argInfo nv env i64 a with
                      | none => rw [hvi, hai] at hchk; cases hchk
                      | some ai =>
                        rw [hvi, hai] at hchk; dsimp only at hchk
                        cases hst : checkStoreAddr cfg _ vi.kind ai.kind with
                        | none => rw [hst] at hchk; cases hchk
                        | some refK? =>
                          rw [hst] at hchk
                          have hv_rel := (argInfo_sound henv hvi hv1 hv2).1
                          have ha_rel := (argInfo_sound henv hai ha1 ha2).1
                          obtain ⟨hm', href⟩ :=
                            store_reloc_sound hg hm hst hv_rel ha_rel hs1 hs2
                          have henv' := henv.refineAddrRef ha1 ha2 href
                          exact relocCheckFlatAux_lockstep hcal hg fuel hfr henv' hm' hchk h1 hne2
      | call f bs args k =>
        dsimp only [interpFlat] at h1 hne2 ⊢
        dsimp only [relocCheckFlatAux] at hchk
        cases ha1 : evalArgs vs₁ args with
        | none => rw [ha1] at h1; cases h1
        | some vargs₁ =>
          rw [ha1] at h1; dsimp only at h1
          cases hlook : lookupFn M f _ bs with
          | none => rw [hlook] at h1; cases h1
          | some calleeBody =>
            rw [hlook] at h1; dsimp only at h1
            cases hc1 : interpFlat M fuel [] (pushTup vargs₁ []) (reifyFunc calleeBody) m₁ with
            | outOfFuel => rw [hc1] at h1; cases h1
            | ub => rw [hc1] at h1; cases h1
            | exit _ _ _ => rw [hc1] at h1; cases h1
            | ok rets₁ m_mid₁ =>
              rw [hc1] at h1
              cases ha2 : evalArgs vs₂ args with
              | none => rw [ha2] at hne2; exact False.elim (hne2 rfl)
              | some vargs₂ =>
                rw [ha2] at hne2; dsimp only at hne2 ⊢
                rw [hlook] at hne2; dsimp only at hne2 ⊢
                cases hsig : sigs f with
                | none => rw [hsig] at hchk; cases hchk
                | some sig =>
                  rw [hsig] at hchk; dsimp only at hchk
                  split at hchk
                  · next hcond =>
                    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                    rcases hcond with ⟨⟨_, _⟩, hsub⟩
                    have hargs_rel := checkArgSubtypes_sound henv hsub ha1 ha2
                    obtain ⟨hints_c, hc_chk⟩ := hcal f _ bs calleeBody sig hlook hsig
                    dsimp only [Func.relocCheck, relocCheckFlat] at hc_chk
                    split at hc_chk
                    · obtain ⟨hid_c', hc_aux⟩ := Option.isSome_iff_exists.mp hc_chk
                      have hne_c2 :
                          interpFlat M fuel [] (pushTup vargs₂ [])
                            (reifyFunc calleeBody) m₂ ≠ .ub := by
                        intro hub; rw [hub] at hne2; exact hne2 rfl
                      obtain ⟨rets₂, m_mid₂, hc2, hrets_rel, hm_mid⟩ :=
                        relocCheckFlatAux_lockstep hcal hg fuel .nil (RelocEnvRel.init hargs_rel) hm
                          hc_aux hc1 hne_c2
                      rw [hc2] at hne2 ⊢
                      have henv' := RelocEnvRel.pushRKinds henv hrets_rel
                      exact relocCheckFlatAux_lockstep hcal hg fuel hfr henv' hm_mid hchk h1 hne2
                    · cases hc_chk
                  · cases hchk
      | jnz c t e =>
        dsimp only [interpFlat] at h1 hne2 ⊢
        dsimp only [relocCheckFlatAux] at hchk
        cases hc1 : evalArg vs₁ c with
        | none => rw [hc1] at h1; cases h1
        | some b₁ =>
          rw [hc1] at h1
          cases hc2 : evalArg vs₂ c with
          | none => rw [hc2] at hne2; exact False.elim (hne2 rfl)
          | some b₂ =>
            rw [hc2] at hne2
            cases hci : argInfo nv env .bool c with
            | none => rw [hci] at hchk; cases hchk
            | some ci =>
              rw [hci] at hchk; dsimp only at hchk
              split at hchk
              · next hsc =>
                obtain ⟨hcv, _, hcb⟩ := argInfo_sound henv hci hc1 hc2
                have hb_eq : b₁ = b₂ := by
                  cases hk : ci.kind <;> rw [hk] at hsc hcv <;> simp [RKind.isScal] at hsc
                  exact hcv.1
                subst hb_eq
                obtain ⟨ht_refs, hf_refs, hkb⟩ := hcb rfl
                simp only [cast_eq] at ht_refs hf_refs hkb
                cases hkn : ci.knownBool with
                | some b =>
                  rw [hkn] at hchk
                  have hb_val : b₁ = b := hkb b hkn
                  subst hb_val
                  cases b₁ with
                  | true =>
                    dsimp only at hchk h1 hne2 ⊢
                    split at hchk
                    · exact relocCheckFlatAux_lockstep hcal hg fuel hfr
                        (henv.refineBranchRefs (ht_refs rfl)) hm hchk h1 hne2
                    · cases hchk
                  | false =>
                    dsimp only at hchk h1 hne2 ⊢
                    split at hchk
                    · exact relocCheckFlatAux_lockstep hcal hg fuel hfr
                        (henv.refineBranchRefs (hf_refs rfl)) hm hchk h1 hne2
                    · cases hchk
                | none =>
                  rw [hkn] at hchk; dsimp only at hchk
                  cases ht : relocCheckFlatAux cfg sigs hints retKinds ls_chk nv
                      (applyBranchRefs env ci.trueRefs) hid t with
                  | none => rw [ht] at hchk; cases hchk
                  | some hid1 =>
                    rw [ht] at hchk
                    cases b₁ with
                    | true =>
                      dsimp only at h1 hne2 ⊢
                      exact relocCheckFlatAux_lockstep hcal hg fuel hfr
                        (henv.refineBranchRefs (ht_refs rfl)) hm ht h1 hne2
                    | false =>
                      dsimp only at h1 hne2 ⊢
                      exact relocCheckFlatAux_lockstep hcal hg fuel hfr
                        (henv.refineBranchRefs (hf_refs rfl)) hm hchk h1 hne2
              · cases hchk
      | jump j args =>
        dsimp only [interpFlat] at h1 hne2 ⊢
        dsimp only [relocCheckFlatAux] at hchk
        cases ha1 : evalArgs vs₁ args with
        | none => rw [ha1] at h1; cases h1
        | some vargs₁ =>
          rw [ha1] at h1; dsimp only at h1
          cases ha2 : evalArgs vs₂ args with
          | none => rw [ha2] at hne2; exact False.elim (hne2 rfl)
          | some vargs₂ =>
            rw [ha2] at hne2; dsimp only at hne2 ⊢
            cases hlk : lookupLabelSpec ls_chk j with
            | none => rw [hlk] at hchk; cases hchk
            | some spec =>
              rcases spec with ⟨ts', ks⟩
              rw [hlk] at hchk; dsimp only at hchk
              split at hchk
              · next hcond =>
                simp only [Bool.and_eq_true, Ty.listBeq_iff_eq, beq_iff_eq] at hcond
                rcases hcond with ⟨⟨rfl, _⟩, hsub⟩
                obtain ⟨b, vs_tgt₁, vs_tgt₂, ls_tgt₁, ls_tgt₂, ls_tgt_chk, nv_f, env_f,
                  hid_b, hid_b', hll1, hll2, _, henv_f, hfr_tgt, hbchk⟩ := hfr.lookup hlk
                rw [hll1] at h1; rw [hll2] at hne2 ⊢; dsimp only at h1 hne2 ⊢
                cases hdec : listTyDecEq ts' ts' with
                | isFalse hne => exact False.elim (hne rfl)
                | isTrue heq =>
                  rw [hdec] at h1 hne2; dsimp only at h1 hne2 ⊢
                  have hargs_rel := checkArgSubtypes_sound henv hsub ha1 ha2
                  have henv_tgt := RelocEnvRel.pushRKinds henv_f hargs_rel
                  exact relocCheckFlatAux_lockstep hcal hg fuel hfr_tgt henv_tgt hm hbchk h1 hne2
              · cases hchk
      | ret vs' =>
        dsimp only [interpFlat] at h1 hne2 ⊢
        dsimp only [relocCheckFlatAux] at hchk
        cases ha1 : evalArgs vs₁ vs' with
        | none => rw [ha1] at h1; cases h1
        | some rets₁ =>
          rw [ha1] at h1; cases h1
          cases ha2 : evalArgs vs₂ vs' with
          | none => rw [ha2] at hne2; exact False.elim (hne2 rfl)
          | some rets₂ =>
            dsimp only
            split at hchk
            · next hcond =>
              simp only [Bool.and_eq_true] at hcond
              exact ⟨rets₂, m₂, rfl, checkArgSubtypes_sound henv hcond.2 ha1 ha2, hm⟩
            · cases hchk
      | exit f args =>
        dsimp only [interpFlat] at h1
        cases he : evalArgs vs₁ args <;> rw [he] at h1 <;> cases h1
      | hlt =>
        dsimp only [interpFlat] at h1; cases h1
      | group bodies k =>
        dsimp only [interpFlat] at h1 hne2 ⊢
        dsimp only [relocCheckFlatAux] at hchk
        cases hps : pushLabelSpecs hints _ hid [] with
        | none => rw [hps] at hchk; cases hchk
        | some frame =>
          rw [hps] at hchk; dsimp only at hchk
          cases hb : relocCheckBlocksAux cfg sigs hints retKinds (frame :: ls_chk) nv env
              hid (hid + _) bodies with
          | none => rw [hb] at hchk; cases hchk
          | some hid2 =>
            rw [hb] at hchk
            have hent := relocCheckBlocksAux_entriesRel hps hb
            have hfr' := RelocFramesRel.cons (pushTBlocks bodies []) vs₁ vs₂ frame ls₁ ls₂
              ls_chk nv env henv hent hfr
            exact relocCheckFlatAux_lockstep hcal hg fuel hfr' henv hm hchk h1 hne2

/-! ## 3. Function- & Module-Level Soundness (`FnRelocLockstep`, `FnRelocOK`) -/

/-- Strong same-fuel lock-step relocation property for a function `fn` in `M`: if run 1 terminates
with `.ok r₁ m₁'` at `fuel` and run 2 is UB-free at `fuel`, then run 2 terminates with `.ok r₂ m₂'`
at the SAME `fuel` with related outputs and memories. -/
@[expose] def FnRelocLockstep (cfg : RelocCfg) (M : Module) (fn : Fn) (sig : RelocSig) : Prop :=
  ∀ (ρ₁ ρ₂ : Placement), GoodPair cfg ρ₁ ρ₂ →
    ∀ (fuel : Nat) (args₁ args₂ : Tup Val fn.as) (m₁ m₂ : Mem 64)
      (r₁ : Tup Val fn.rs) (m₁' : Mem 64),
      TupValRel cfg ρ₁ ρ₂ sig.argKinds fn.as args₁ args₂ →
      MemRel cfg ρ₁ ρ₂ m₁ m₂ →
      interpFn M fuel fn args₁ m₁ = .ok r₁ m₁' →
      interpFn M fuel fn args₂ m₂ ≠ .ub →
      ∃ r₂ m₂', interpFn M fuel fn args₂ m₂ = .ok r₂ m₂' ∧
        TupValRel cfg ρ₁ ρ₂ sig.retKinds fn.rs r₁ r₂ ∧
        MemRel cfg ρ₁ ρ₂ m₁' m₂'

theorem Fn.relocCheck_lockstep {cfg : RelocCfg} {sigs : SigLookup} {M : Module}
    (hcal : CalleeRelocChecked cfg sigs M) {fn : Fn} {hints : BlockHints} {sig : RelocSig}
    (hchk : fn.relocCheck cfg sigs hints sig = true) :
    FnRelocLockstep cfg M fn sig := by
  intro ρ₁ ρ₂ hg fuel args₁ args₂ m₁ m₂ r₁ m₁' hargs hm h1 hne2
  dsimp only [Fn.relocCheck, Func.relocCheck, relocCheckFlat] at hchk
  split at hchk
  · obtain ⟨hid', haux⟩ := Option.isSome_iff_exists.mp hchk
    exact relocCheckFlatAux_lockstep hcal hg fuel .nil (RelocEnvRel.init hargs) hm haux h1 hne2
  · cases hchk

/-- Arbitrary-fuel `FnRelocOK` from `FnRelocLockstep` via `interpFn_mono` (`FlatInterpDet.lean`). -/
theorem FnRelocLockstep.toRelocOK {cfg : RelocCfg} {M : Module} {fn : Fn} {sig : RelocSig}
    (hlock : FnRelocLockstep cfg M fn sig) :
    FnRelocOK cfg M fn sig := by
  intro ρ₁ ρ₂ hg fuel₁ fuel₂ args₁ args₂ m₁ m₂ r₁ r₂ m₁' m₂' hargs hm h1 h2
  let F := Nat.max fuel₁ fuel₂
  have h1F : interpFn M F fn args₁ m₁ = .ok r₁ m₁' := by
    rw [interpFn_mono (Nat.le_max_left fuel₁ fuel₂) (by rw [h1]; intro h; cases h), h1]
  have h2F : interpFn M F fn args₂ m₂ = .ok r₂ m₂' := by
    rw [interpFn_mono (Nat.le_max_right fuel₁ fuel₂) (by rw [h2]; intro h; cases h), h2]
  have hne2 : interpFn M F fn args₂ m₂ ≠ .ub := by rw [h2F]; intro h; cases h
  obtain ⟨r₂', m₂'', h2F', hr, hm'⟩ := hlock ρ₁ ρ₂ hg F args₁ args₂ m₁ m₂ r₁ m₁' hargs hm h1F hne2
  rw [h2F] at h2F'; cases h2F'
  exact ⟨hr, hm'⟩

/-- Main single-function soundness theorem: `fn.relocCheck = true` implies `FnRelocOK`. -/
theorem Fn.relocCheck_sound {cfg : RelocCfg} {sigs : SigLookup} {M : Module}
    (hcal : CalleeRelocChecked cfg sigs M) {fn : Fn} {hints : BlockHints} {sig : RelocSig}
    (hchk : fn.relocCheck cfg sigs hints sig = true) :
    FnRelocOK cfg M fn sig :=
  (Fn.relocCheck_lockstep hcal hchk).toRelocOK

/-- Whole-module strong lock-step soundness from `M.relocCheck = true`. -/
theorem Module.relocCheck_lockstep {cfg : RelocCfg} {tbl : SigTable}
    {hintsOf : Sym → BlockHints} {M : Module}
    (hM : M.relocCheck cfg tbl hintsOf = true)
    {fn : Fn} (hfn : fn ∈ M.fns) {sig : RelocSig} (hsig : tbl.lookup fn.name = some sig) :
    FnRelocLockstep cfg M fn sig := by
  have hfn_chk := List.all_eq_true.mp hM fn hfn
  dsimp only [Fn.relocCheckTbl] at hfn_chk
  rw [hsig] at hfn_chk
  exact Fn.relocCheck_lockstep (Module.relocCheck_calleeChecked hM) hfn_chk

/-- Whole-module `FnRelocOK` soundness from `M.relocCheck = true`. -/
theorem Module.relocCheck_sound {cfg : RelocCfg} {tbl : SigTable}
    {hintsOf : Sym → BlockHints} {M : Module}
    (hM : M.relocCheck cfg tbl hintsOf = true)
    {fn : Fn} (hfn : fn ∈ M.fns) {sig : RelocSig} (hsig : tbl.lookup fn.name = some sig) :
    FnRelocOK cfg M fn sig :=
  (Module.relocCheck_lockstep hM hfn hsig).toRelocOK

/-! ## 4. Theorem A + B Composition: `V_mid` Chaining & Relocation-Invariant `detOutcome` -/

theorem TupValRel.eq_of_all_scal {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} :
    ∀ {ks : List RKind} {ts : List Ty} {r₁ r₂ : Tup Val ts},
      ks.all RKind.isScal = true →
      TupValRel cfg ρ₁ ρ₂ ks ts r₁ r₂ →
      r₁ = r₂
  | [], [], (), (), _, _ => rfl
  | k :: ks, t :: ts, (v₁, xs₁), (v₂, xs₂), hsc, ⟨hv, htl⟩ => by
      simp only [List.all_cons, Bool.and_eq_true] at hsc
      have hv_eq : v₁ = v₂ := by
        cases k <;> simp [RKind.isScal] at hsc; exact hv.1
      rw [hv_eq, TupValRel.eq_of_all_scal hsc.2 htl]

/-- `GoodPair` `detOutcome` relocation invariance: relates canonical `detOutcome` outputs and
proves identical-fuel termination in run 2. -/
theorem Fn.detOutcome_reloc_goodPair {cfg : RelocCfg} {M : Module} {fn : Fn} {sig : RelocSig}
    (hlock : FnRelocLockstep cfg M fn sig)
    {ρ₁ ρ₂ : Placement} (hg : GoodPair cfg ρ₁ ρ₂)
    {fuel : Nat} {args₁ args₂ : Tup Val fn.as} {m₁ m₂ : Mem 64}
    {r₁ : Tup Val fn.rs} {m₁' : Mem 64}
    (hargs : TupValRel cfg ρ₁ ρ₂ sig.argKinds fn.as args₁ args₂)
    (hm : MemRel cfg ρ₁ ρ₂ m₁ m₂)
    (h1 : interpFn M fuel fn args₁ m₁ = .ok r₁ m₁')
    (hne2 : interpFn M fuel fn args₂ m₂ ≠ .ub) :
    ∃ r₂ m₂',
      interpFn M fuel fn args₂ m₂ = .ok r₂ m₂' ∧
      detOutcome M fn args₁ m₁ = (r₁, m₁') ∧
      detOutcome M fn args₂ m₂ = (r₂, m₂') ∧
      TupValRel cfg ρ₁ ρ₂ sig.retKinds fn.rs r₁ r₂ ∧
      MemRel cfg ρ₁ ρ₂ m₁' m₂' := by
  obtain ⟨r₂, m₂', h2, hr, hm'⟩ := hlock ρ₁ ρ₂ hg fuel args₁ args₂ m₁ m₂ r₁ m₁' hargs hm h1 hne2
  exact ⟨r₂, m₂', h2, detOutcome_eq_of_interpFn h1, detOutcome_eq_of_interpFn h2, hr, hm'⟩

/-- **Any-Valid-Placement Relocation Invariance (`V_mid` Chaining — zero `GoodPair` hypothesis):**
For ANY two valid placements `ρ₁, ρ₂` of equal region sizes satisfying `RelocMidFit`, if run `ρ₁`
terminates with `.ok r₁ m₁'` at `fuel` and `fn` is UB-free on valid relocated inputs at `fuel`,
then run `ρ₂` terminates at the SAME `fuel` with `detOutcome` preserving `TupValRel` and
`MemRel`. -/
theorem Fn.detOutcome_reloc_any_valid {cfg : RelocCfg} {M : Module} {fn : Fn} {sig : RelocSig}
    (hlock : FnRelocLockstep cfg M fn sig)
    {ρ₁ ρ₂ : Placement} (hV₁ : ValidPlacement cfg ρ₁) (hV₂ : ValidPlacement cfg ρ₂)
    (hsz : ∀ r < cfg.numRegions, ρ₁.size r = ρ₂.size r)
    (hfit : RelocMidFit cfg ρ₁)
    (hfrs : cfg.fieldRangesScalar = true)
    (htr_arg : sig.argKinds.all RKind.isTransitive = true)
    (htr_ret : sig.retKinds.all RKind.isTransitive = true)
    {fuel : Nat} {args₁ args₂ : Tup Val fn.as} {m₁ m₂ : Mem 64}
    {r₁ : Tup Val fn.rs} {m₁' : Mem 64}
    (hargs : TupValRel cfg ρ₁ ρ₂ sig.argKinds fn.as args₁ args₂)
    (hm : MemRel cfg ρ₁ ρ₂ m₁ m₂)
    (h1 : interpFn M fuel fn args₁ m₁ = .ok r₁ m₁')
    (hno_ub : ∀ (ρ : Placement) (args : Tup Val fn.as) (m : Mem 64),
      ValidPlacement cfg ρ →
      (∀ r < cfg.numRegions, ρ₁.size r = ρ.size r) →
      TupValRel cfg ρ₁ ρ sig.argKinds fn.as args₁ args →
      MemRel cfg ρ₁ ρ m₁ m →
      interpFn M fuel fn args m ≠ .ub) :
    ∃ r₂ m₂',
      interpFn M fuel fn args₂ m₂ = .ok r₂ m₂' ∧
      detOutcome M fn args₁ m₁ = (r₁, m₁') ∧
      detOutcome M fn args₂ m₂ = (r₂, m₂') ∧
      TupValRel cfg ρ₁ ρ₂ sig.retKinds fn.rs r₁ r₂ ∧
      MemRel cfg ρ₁ ρ₂ m₁' m₂' := by
  obtain ⟨ρm, hVm, hTotm, hsz_m1, _, _, hG1, hG2⟩ :=
    GoodPair.exists_mid_totalFit hV₁ hV₂ hsz hfit
  have hsz_1m : ∀ r < cfg.numRegions, ρ₁.size r = ρm.size r := fun r hr => (hsz_m1 r hr).symm
  let args_m := relocTup ρ₁ ρm sig.argKinds fn.as args₁
  let m_m := relocMem cfg ρ₁ ρm m₁
  have hargs_1m : TupValRel cfg ρ₁ ρm sig.argKinds fn.as args₁ args_m :=
    relocTup_rel hV₁ hTotm hsz_1m htr_arg hargs
  have hm_1m : MemRel cfg ρ₁ ρm m₁ m_m :=
    relocMem_rel hV₁ hVm hsz_1m hfrs hm
  have hargs_m2 : TupValRel cfg ρm ρ₂ sig.argKinds fn.as args_m args₂ :=
    TupValRel.trans hV₁ hsz_m1 htr_arg (TupValRel.symm hsz_1m hargs_1m) hargs
  have hm_m2 : MemRel cfg ρm ρ₂ m_m m₂ :=
    MemRel.trans hV₁ hsz_m1 (MemRel.symm hsz_1m hm_1m) hm
  have hne_m : interpFn M fuel fn args_m m_m ≠ .ub :=
    hno_ub ρm args_m m_m hVm hsz_1m hargs_1m hm_1m
  have hne_2 : interpFn M fuel fn args₂ m₂ ≠ .ub :=
    hno_ub ρ₂ args₂ m₂ hV₂ hsz hargs hm
  obtain ⟨rm, mm', hrun_m, hr_1m, hm'_1m⟩ :=
    hlock ρ₁ ρm hG1 fuel args₁ args_m m₁ m_m r₁ m₁' hargs_1m hm_1m h1 hne_m
  obtain ⟨r₂, m₂', hrun_2, hr_m2, hm'_m2⟩ :=
    hlock ρm ρ₂ hG2 fuel args_m args₂ m_m m₂ rm mm' hargs_m2 hm_m2 hrun_m hne_2
  exact ⟨r₂, m₂', hrun_2, detOutcome_eq_of_interpFn h1, detOutcome_eq_of_interpFn hrun_2,
    TupValRel.trans hVm hsz_1m htr_ret hr_1m hr_m2,
    MemRel.trans hVm hsz_1m hm'_1m hm'_m2⟩

/-- Logical byte read at region `r`, offset `off` under placement `ρ`. -/
@[expose] def logicalByte (ρ : Placement) (m : Mem 64) (r : RegionId) (off : Nat) : Option UInt8 :=
  m.get? (ρ.base r + BitVec.ofNat 64 off)

/-- Bridge from `ModuleOk Γ M` (`M.externs = []`) to `interpFn ≠ .ub` for all fuels. -/
theorem ModuleOk.interpFn_not_ub {Γ : Env} {M : Module}
    (hM : ModuleOk Γ M) (hext : M.externs = [])
    {fn : Fn} (hfn : fn ∈ M.fns) {args : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs}
    (hspec : Γ fn.name fn.as fn.rs args m Q (fun _ _ _ _ => False)) (fuel : Nat) :
    interpFn M fuel fn args m ≠ .ub := by
  intro hub
  obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hfn
  have ⟨hwf, _, _⟩ := hM.fnsOk pre fn post hsplit
  have hwp := hM.ofModule.wp_mem hfn ⟨List.mem_append_left _ (List.mem_map_of_mem hfn), hspec⟩
  have hok := interpFn_sound M (Env.ofModule M Γ) (hM.env_sound hext) fn args m Q _ hwf hwp fuel
  rw [hub] at hok
  exact hok

/-- **Theorem A + Theorem B Composition (`ModuleOk` + `Module.relocCheck`):**
For any closed acyclic verified module `ModuleOk Γ M` (`M.externs = []`) that passes
`M.relocCheck cfg tbl hintsOf = true`, and any function `fn ∈ M.fns` whose `Γ`-precondition holds
across valid relocated placements, `detOutcome M fn` is completely relocation-invariant across ANY
two valid placements `ρ₁, ρ₂` (no `GoodPair` hypothesis):
- both placements terminate at the same fuel,
- outputs satisfy `TupValRel` and post-memories satisfy `MemRel`,
- when `sig.retKinds` are all scalar, return values are bit-for-bit identical, and
- every scalar output buffer byte is identical as a pure function of logical input bytes,
  independent of buffer base addresses. -/
theorem Module.detOutcome_reloc_moduleOk {cfg : RelocCfg} {tbl : SigTable}
    {hintsOf : Sym → BlockHints} {Γ : Env} {M : Module}
    (hReloc : M.relocCheck cfg tbl hintsOf = true)
    (hM : ModuleOk Γ M) (hext : M.externs = [])
    {fn : Fn} (hfn : fn ∈ M.fns) {sig : RelocSig} (hsig : tbl.lookup fn.name = some sig)
    {ρ₁ ρ₂ : Placement} (hV₁ : ValidPlacement cfg ρ₁) (hV₂ : ValidPlacement cfg ρ₂)
    (hsz : ∀ r < cfg.numRegions, ρ₁.size r = ρ₂.size r)
    (hfit : RelocMidFit cfg ρ₁)
    (hfrs : cfg.fieldRangesScalar = true)
    (htr_arg : sig.argKinds.all RKind.isTransitive = true)
    (htr_ret : sig.retKinds.all RKind.isTransitive = true)
    {args₁ args₂ : Tup Val fn.as} {m₁ m₂ : Mem 64}
    (hargs : TupValRel cfg ρ₁ ρ₂ sig.argKinds fn.as args₁ args₂)
    (hm : MemRel cfg ρ₁ ρ₂ m₁ m₂)
    (hspec₁ : ∃ Q₁, Γ fn.name fn.as fn.rs args₁ m₁ Q₁ (fun _ _ _ _ => False))
    (hspec_reloc : ∀ (ρ : Placement) (args : Tup Val fn.as) (m : Mem 64),
      ValidPlacement cfg ρ →
      (∀ r < cfg.numRegions, ρ₁.size r = ρ.size r) →
      TupValRel cfg ρ₁ ρ sig.argKinds fn.as args₁ args →
      MemRel cfg ρ₁ ρ m₁ m →
      ∃ Q, Γ fn.name fn.as fn.rs args m Q (fun _ _ _ _ => False)) :
    TupValRel cfg ρ₁ ρ₂ sig.retKinds fn.rs
      (detOutcome M fn args₁ m₁).1 (detOutcome M fn args₂ m₂).1 ∧
    MemRel cfg ρ₁ ρ₂ (detOutcome M fn args₁ m₁).2 (detOutcome M fn args₂ m₂).2 ∧
    (sig.retKinds.all RKind.isScal = true →
      (detOutcome M fn args₁ m₁).1 = (detOutcome M fn args₂ m₂).1) ∧
    (∀ r < cfg.numRegions, ∀ off < ρ₁.size r, cfg.isScalarByte r off = true →
      logicalByte ρ₁ (detOutcome M fn args₁ m₁).2 r off =
        logicalByte ρ₂ (detOutcome M fn args₂ m₂).2 r off) := by
  obtain ⟨Q₁, hQ₁⟩ := hspec₁
  obtain ⟨_, fuel, hrun₁⟩ := detOutcome_spec hM hext hfn hQ₁
  have hlock := Module.relocCheck_lockstep hReloc hfn hsig
  obtain ⟨r₂, m₂', _, heq₁, heq₂, hret_rel, hm'_rel⟩ :=
    Fn.detOutcome_reloc_any_valid hlock hV₁ hV₂ hsz hfit hfrs htr_arg htr_ret
      hargs hm hrun₁ (fun ρ args m hV hsz' ha' hm' => by
        obtain ⟨Q, hQ⟩ := hspec_reloc ρ args m hV hsz' ha' hm'
        exact hM.interpFn_not_ub hext hfn hQ fuel)
  rw [heq₁, heq₂]
  refine ⟨hret_rel, hm'_rel,
    fun hsc => TupValRel.eq_of_all_scal hsc hret_rel,
    fun r hr off hoff hsb => hm'_rel.scalarBytes r hr off hoff hsb⟩

end

end LeanQbe.T
