module

public import LeanQbe.T.RegaLemmas4Ccmp
public import LeanQbe.T.RegaLemmas4CallInd
import LeanQbe.T.RegaProofKit

/-!
# `RegaLemmas` Part 4: `Wf.induct` Correctness of `lowerExpr`, `lowerBlocks`, and `lowerFn`

* `LabJ`/`makeLabJs`/`DOk`/`CcmpMotive`/`CcmpJnzMotive` live in
  `RegaLemmas4Base` / `RegaLemmas4Ccmp` and are re-exported here.
* `lowerExpr_correct` by `Wf.induct`, `lowerFn_correct : ... → T.FnSpec ...`.
-/

set_option autoImplicit false

namespace LeanQbe.T
namespace Rega

section Main
variable {T : Target} {host : T.mach.Host} {hints : T.toIsa.Hints} {E : Ext}
  {tables : List CallTable} {ro : RoState} {usesYmm : Bool} {Γ : Env} {Ψ : CodeSpecEnv}
  {fn : Sym}
  {s₀ : T.mach.MData} {ra : T.mach.Addr} {n nX : Nat} {Rf : Mem 64 → Prop} {bound : Sym → Nat}
  {rs : List Ty} {Q : Post rs} {X : XPost}

private noncomputable def defaultValTup : (ts : List Ty) → Tup Val ts
  | [] => ()
  | _ :: ts => (default, defaultValTup ts)

private def RawJumpOk (D : Ctx Cont LNat) (lo hi : Nat) (raw : Trie Nat) : Prop :=
  ∀ x y, raw.find? x = some y → lo ≤ x ∧ x < hi ∧ ∃ ts', ∃ (J' : Cont ts'), ⟨ts', J', y⟩ ∈ D

private theorem wf_jump_mem_D {G : VCtx} {D : Ctx Cont LNat} {e₁ : Expr Val Cont rs}
    {ts : List Ty} {j : Nat} {args : Tup (Arg VNat) ts}
    (h : Wf G D e₁ (.jump j args)) : ∃ ts', ∃ (J' : Cont ts'), ⟨ts', J', j⟩ ∈ D := by
  cases h with
  | jump hj _ => exact ⟨ts, _, hj⟩

private theorem blockTrampoline_target {G : VCtx} {D : Ctx Cont LNat}
    {defs : Trie DefFact} {vw : Trie SlotWidth} {lid nv ip : Nat}
    {ts : List Ty} {b₁ : Tup Val ts → Expr Val Cont rs} {b₂ : Tup VNat ts → Expr VNat LNat rs}
    (hb : ∀ xs₁ xs₂, Wf (Tup.zip xs₁ xs₂ ++ G) D (b₁ xs₁) (b₂ xs₂))
    {j' : Nat} (hbt : blockTrampoline? T.toIsa hints defs vw lid nv ip b₂ = some j') :
    ∃ ts', ∃ (J' : Cont ts'), ⟨ts', J', j'⟩ ∈ D := by
  delta blockTrampoline? at hbt
  cases hen : hints.entry.find? lid with
  | none => rw [hen] at hbt; rega_absurd hbt
  | some en =>
    rw [hen] at hbt; dsimp only at hbt
    rega_peelIf _ at hbt
    cases hbe : buildEntryBaseZ T.toIsa hints.nslots vw en.live en.liveZ
        { regs := [], slots := .empty, defs := defs, vecWidths := vw } with
    | none => rw [hbe] at hbt; rega_absurd hbt
    | some baseSt =>
      rw [hbe] at hbt; dsimp only at hbt
      cases hbp : bindBlockParamsZ T.toIsa hints.nslots ts en.ploc en.plocZ nv baseSt with
      | none => rw [hbp] at hbt; rega_absurd hbt
      | some initSt =>
        rw [hbp] at hbt; dsimp only at hbt
        cases heqb : b₂ (Tup.levels ts nv) with
        | jump j'' args' =>
          rw [heqb] at hbt; dsimp only at hbt
          cases hpre : stepPre T.toIsa hints ip initSt with
          | none => rw [hpre] at hbt; rega_absurd hbt
          | some p1 =>
            rcases p1 with ⟨mc, st1⟩
            rw [hpre] at hbt
            cases mc with
            | cons _ _ => rega_absurd hbt
            | nil =>
              cases hen' : hints.entry.find? j'' with
              | none => rw [hen'] at hbt; rega_absurd hbt
              | some en' =>
                rw [hen'] at hbt; dsimp only at hbt
                cases hjt : jumpTargets T.toIsa args' en'.ploc with
                | none => rw [hjt] at hbt; rega_absurd hbt
                | some argTgts =>
                  rw [hjt] at hbt; dsimp only at hbt
                  rega_peelIf _ at hbt
                  cases hsh : shuffle T.toIsa hints.nslots hints.saved st1
                      (en'.live ++ argTgts) with
                  | none => rw [hsh] at hbt; rega_absurd hbt
                  | some p2 =>
                    rcases p2 with ⟨sc, st2⟩
                    rw [hsh] at hbt
                    cases sc with
                    | cons _ _ => rega_absurd hbt
                    | nil =>
                      dsimp only at hbt
                      rega_peelIf _ at hbt
                      simp only [Option.some.injEq] at hbt; subst hbt
                      have hwf := hb (defaultValTup ts) (Tup.levels ts nv)
                      rw [heqb] at hwf
                      exact wf_jump_mem_D hwf
        | _ => rw [heqb] at hbt; rega_absurd hbt

private theorem collectRawFwds_aux {G : VCtx} {D : Ctx Cont LNat}
    {defs : Trie DefFact} {vw : Trie SlotWidth} {fwd : Trie Nat} {fwdTgts : Trie Bool} :
    ∀ {sig : List (List Ty)} {bs₁ : Blocks Val Cont rs sig} {bs₂ : Blocks VNat LNat rs sig}
      (_hbs : WfB G D bs₁ bs₂) (lo lid nv nl ip : Nat) (_hle : lo ≤ lid)
      (raw0 : Trie Nat) (lids0 : List Nat),
    RawJumpOk D lo lid raw0 →
    (∀ x ∈ lids0, lo ≤ x ∧ x < lid ∧ (raw0.find? x).isSome = true ∧
      (fwd.find? x).isNone = true ∧ fwdTgts.find? x ≠ some true) →
    (∀ x, (raw0.find? x).isSome = true → x ∈ lids0) →
    lids0.Nodup →
    let res := collectRawFwds T.toIsa hints defs vw fwd fwdTgts bs₂ lid nv nl ip raw0 lids0
    RawJumpOk D lo (lid + sig.length) res.1 ∧
    (∀ x ∈ res.2, lo ≤ x ∧ x < lid + sig.length ∧ (res.1.find? x).isSome = true ∧
      (fwd.find? x).isNone = true ∧ fwdTgts.find? x ≠ some true) ∧
    (∀ x, (res.1.find? x).isSome = true → x ∈ res.2) ∧
    res.2.Nodup
  | _, .nil, .nil, _, lo, lid, _, _, _, _, raw0, lids0, hR0, hL0, hM0, hNd => by
    dsimp only [collectRawFwds, List.length_nil, Nat.add_zero]
    exact ⟨hR0, hL0, hM0, hNd⟩
  | ts0 :: sig, .cons b₁ bs₁, .cons b₂ bs₂, .cons hb0 hbs', lo, lid, nv, nl, ip, hle,
      raw0, lids0, hR0, hL0, hM0, hNd => by
    dsimp only [collectRawFwds]
    have hnotin : lid ∉ lids0 := fun hm => absurd (hL0 lid hm).2.1 (Nat.lt_irrefl _)
    let p1 : Trie Nat × List Nat :=
      if (fwd.find? lid).isNone && !(fwdTgts.getD lid false) then
        match blockTrampoline? T.toIsa hints defs vw lid nv ip b₂ with
        | some j' => (raw0.insert lid j', lid :: lids0)
        | none => (raw0, lids0)
      else (raw0, lids0)
    have hR1 : RawJumpOk D lo (lid + 1) p1.1 ∧
        (∀ x ∈ p1.2, lo ≤ x ∧ x < lid + 1 ∧ (p1.1.find? x).isSome = true ∧
          (fwd.find? x).isNone = true ∧ fwdTgts.find? x ≠ some true) ∧
        (∀ x, (p1.1.find? x).isSome = true → x ∈ p1.2) ∧ p1.2.Nodup := by
      dsimp only [p1]
      by_cases hgd : ((fwd.find? lid).isNone && !(fwdTgts.getD lid false)) = true
      · simp only [hgd, ↓reduceIte]
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hgd
        have hft : fwdTgts.find? lid ≠ some true := fun h => by
          simp [Trie.getD, h] at hgd
        cases hbt : blockTrampoline? T.toIsa hints defs vw lid nv ip b₂ with
        | none =>
          refine ⟨fun x y hx => have ⟨h1, h2, h3⟩ := hR0 x y hx; ⟨h1, by omega, h3⟩,
            fun x hx => have ⟨h1, h2, h3⟩ := hL0 x hx; ⟨h1, by omega, h3⟩, hM0, hNd⟩
        | some j' =>
          refine ⟨?_, ?_, ?_, List.nodup_cons.mpr ⟨hnotin, hNd⟩⟩
          · intro x y hx
            by_cases hxl : x = lid
            · subst hxl; rw [Trie.find?_insert_self] at hx; cases hx
              exact ⟨hle, Nat.lt_succ_self _, blockTrampoline_target (T := T) hb0 hbt⟩
            · rw [Trie.find?_insert_ne _ _ hxl] at hx
              have ⟨h1, h2, h3⟩ := hR0 x y hx; exact ⟨h1, by omega, h3⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact ⟨hle, Nat.lt_succ_self _, by simp [Trie.find?_insert_self], hgd.1, hft⟩
            · have ⟨h1, h2, h3, h4, h5⟩ := hL0 x hx'
              have hne : x ≠ lid := Nat.ne_of_lt h2
              exact ⟨h1, by omega, by simpa [Trie.find?_insert_ne _ _ hne] using h3, h4, h5⟩
          · intro x hx
            by_cases hxl : x = lid
            · subst hxl; exact List.mem_cons_self
            · rw [Trie.find?_insert_ne _ _ hxl] at hx
              exact List.mem_cons_of_mem _ (hM0 x hx)
      · simp only [Bool.eq_false_iff.mpr hgd, Bool.false_eq_true, ↓reduceIte]
        exact ⟨fun x y hx => have ⟨h1, h2, h3⟩ := hR0 x y hx; ⟨h1, by omega, h3⟩,
          fun x hx => have ⟨h1, h2, h3⟩ := hL0 x hx; ⟨h1, by omega, h3⟩, hM0, hNd⟩
    rcases hcnt : exprIpCount (b₂ (Tup.levels ts0 nv)) (nv + ts0.length) nl with ⟨nv1, nl1, d⟩
    have ih := collectRawFwds_aux (defs := defs) (vw := vw) (fwd := fwd) (fwdTgts := fwdTgts)
      hbs' lo (lid + 1) nv1 nl1 (ip + d) (by omega) p1.1 p1.2
      hR1.1 hR1.2.1 hR1.2.2.1 hR1.2.2.2
    have hlen : lid + 1 + sig.length = lid + (ts0 :: sig).length := by
      simp [List.length_cons]; omega
    rw [← hlen]
    exact ih

private theorem foldGroupFwds_inv {lo hi : Nat} {raw fwd : Trie Nat} {fwdTgts : Trie Bool}
    (hFb0 : FwdBound lo fwd fwdTgts) :
    ∀ (xs : List Nat) (f : Trie Nat) (ft : Trie Bool),
    FwdBound hi f ft →
    (∀ x < lo, f.find? x = fwd.find? x) →
    (∀ x, lo ≤ x → (f.find? x).isSome = true → x < hi ∧ (raw.find? x).isSome = true) →
    (∀ x y, lo ≤ x → f.find? x = some y →
      ∃ fuel, resolveTrampoline raw fwd fuel x = some y ∧ raw.find? y = none ∧
        fwd.find? y = none ∧ y ≠ x) →
    (∀ x ∈ xs, lo ≤ x ∧ x < hi ∧ (raw.find? x).isSome = true ∧
      f.find? x = none ∧ ft.find? x ≠ some true) →
    xs.Nodup →
    let res := xs.foldl
      (fun (p : Trie Nat × Trie Bool) lid =>
        match resolveTrampoline raw fwd (hi - lo + 1) lid with
        | some m =>
          if (raw.find? m).isNone && (fwd.find? m).isNone && m != lid then
            (p.1.insert lid m, p.2.insert m true)
          else p
        | none => p)
      (f, ft)
    FwdBound hi res.1 res.2 ∧
    (∀ x < lo, res.1.find? x = fwd.find? x) ∧
    (∀ x, lo ≤ x → (res.1.find? x).isSome = true → x < hi ∧ (raw.find? x).isSome = true) ∧
    (∀ x y, lo ≤ x → res.1.find? x = some y →
      ∃ fuel, resolveTrampoline raw fwd fuel x = some y ∧ raw.find? y = none ∧
        fwd.find? y = none ∧ y ≠ x)
  | [], f, ft, hFb, hEq, hRaw, hRes, _, _ => ⟨hFb, hEq, hRaw, hRes⟩
  | lid :: xs, f, ft, hFb, hEq, hRaw, hRes, hXs, hNd => by
    have ⟨hlo, hhi, hrawL, hfL, hftL⟩ := hXs lid List.mem_cons_self
    have hNd' := (List.nodup_cons.mp hNd)
    dsimp only [List.foldl]
    cases hres : resolveTrampoline raw fwd (hi - lo + 1) lid with
    | none =>
      exact foldGroupFwds_inv hFb0 xs f ft hFb hEq hRaw hRes
        (fun x hx => hXs x (List.mem_cons_of_mem _ hx)) hNd'.2
    | some m =>
      dsimp only
      by_cases hgd : ((raw.find? m).isNone && (fwd.find? m).isNone && m != lid) = true
      · simp only [hgd, ↓reduceIte]
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, bne_iff_ne] at hgd
        obtain ⟨⟨hrm, hfm⟩, hml⟩ := hgd
        have hf_m : f.find? m = none := by
          cases hcm : f.find? m with
          | none => rfl
          | some _ =>
            by_cases hmlo : m < lo
            · rw [hEq m hmlo, hfm] at hcm; cases hcm
            · have := (hRaw m (by omega) (by simp [hcm])).2
              rw [hrm] at this; cases this
        have hFb' : FwdBound hi (f.insert lid m) (ft.insert m true) := by
          refine ⟨fun x y hx => ?_, fun x hx => ?_⟩
          · by_cases hxl : x = lid
            · subst hxl; rw [Trie.find?_insert_self] at hx; cases hx
              exact ⟨hhi, by rw [Trie.find?_insert_ne _ _ hml]; exact hf_m,
                Trie.find?_insert_self _ _ _⟩
            · rw [Trie.find?_insert_ne _ _ hxl] at hx
              have ⟨hxhi, hfy, hfty⟩ := hFb.1 x y hx
              have hyl : y ≠ lid := fun he => hftL (he ▸ hfty)
              refine ⟨hxhi, by rw [Trie.find?_insert_ne _ _ hyl]; exact hfy, ?_⟩
              by_cases hym : y = m
              · subst hym; exact Trie.find?_insert_self _ _ _
              · rw [Trie.find?_insert_ne _ _ hym]; exact hfty
          · by_cases hxm : x = m
            · subst hxm; rw [Trie.find?_insert_ne _ _ hml]; exact hf_m
            · rw [Trie.find?_insert_ne _ _ hxm] at hx
              have hfx := hFb.2 x hx
              have hxl : x ≠ lid := fun he => hftL (he ▸ hx)
              rw [Trie.find?_insert_ne _ _ hxl]; exact hfx
        have hEq' : ∀ x < lo, (f.insert lid m).find? x = fwd.find? x := fun x hx => by
          rw [Trie.find?_insert_ne _ _ (by omega), hEq x hx]
        have hRaw' : ∀ x, lo ≤ x → ((f.insert lid m).find? x).isSome = true →
            x < hi ∧ (raw.find? x).isSome = true := fun x hx hsm => by
          by_cases hxl : x = lid
          · subst hxl; exact ⟨hhi, hrawL⟩
          · rw [Trie.find?_insert_ne _ _ hxl] at hsm; exact hRaw x hx hsm
        have hRes' : ∀ x y, lo ≤ x → (f.insert lid m).find? x = some y →
            ∃ fuel, resolveTrampoline raw fwd fuel x = some y ∧ raw.find? y = none ∧
              fwd.find? y = none ∧ y ≠ x := fun x y hx hxy => by
          by_cases hxl : x = lid
          · subst hxl; rw [Trie.find?_insert_self] at hxy; cases hxy
            exact ⟨hi - lo + 1, hres, hrm, hfm, hml⟩
          · rw [Trie.find?_insert_ne _ _ hxl] at hxy; exact hRes x y hx hxy
        have hXs' : ∀ x ∈ xs, lo ≤ x ∧ x < hi ∧ (raw.find? x).isSome = true ∧
            (f.insert lid m).find? x = none ∧ (ft.insert m true).find? x ≠ some true :=
          fun x hx => by
          have ⟨h1, h2, h3, h4, h5⟩ := hXs x (List.mem_cons_of_mem _ hx)
          have hxl : x ≠ lid := fun he => hNd'.1 (he ▸ hx)
          have hxm : x ≠ m := fun he => by subst he; rw [hrm] at h3; cases h3
          exact ⟨h1, h2, h3, by rw [Trie.find?_insert_ne _ _ hxl]; exact h4,
            by rw [Trie.find?_insert_ne _ _ hxm]; exact h5⟩
        exact foldGroupFwds_inv hFb0 xs _ _ hFb' hEq' hRaw' hRes' hXs' hNd'.2
      · have hngd : ((raw.find? m).isNone && (fwd.find? m).isNone && m != lid) = false :=
          Bool.eq_false_iff.mpr hgd
        simp only [hngd, Bool.false_eq_true, ↓reduceIte]
        exact foldGroupFwds_inv hFb0 xs f ft hFb hEq hRaw hRes
          (fun x hx => hXs x (List.mem_cons_of_mem _ hx)) hNd'.2

private theorem resolveTrampoline_step_mem {RfMem : Mem 64 → Prop} {G : VCtx}
    {D D' : Ctx Cont LNat}
    {raw fwd fwd' : Trie Nat}
    {lo hi : Nat} (hRaw : RawJumpOk D' lo hi raw)
    (hMem : ∀ ts' (J' : Cont ts') y, ⟨ts', J', y⟩ ∈ D' → y < lo →
      ∃ ts'', ∃ (J'' : Cont ts''), ⟨ts'', J'', y⟩ ∈ D)
    (hSc' : DScope hi D') (hD : DOk T host hints E tables fn s₀ ra n nX Rf RfMem Q X fwd G D)
    (hnl : ∀ i, i < hi - lo → fwd'.find? (lo + i) = none →
      ∃ k : Nat, (T.mach.prog host)[k]? = some (T.frame.label (lname fn (lo + i))))
    (hNoNew : ∀ x, lo ≤ x → raw.find? x = none → fwd'.find? x = none)
    (hNoFwd : ∀ x, lo ≤ x → fwd.find? x = none) :
    ∀ (fuel : Nat) (cur m : Nat),
      (∃ ts', ∃ (J' : Cont ts'), ⟨ts', J', cur⟩ ∈ D') →
      resolveTrampoline raw fwd fuel cur = some m →
      ∃ k : Nat, (T.mach.prog host)[k]? = some (T.frame.label (lname fn m))
  | 0, _, _, _, hres => by simp [resolveTrampoline] at hres
  | fuel + 1, cur, m, hcur, hres => by
    simp only [resolveTrampoline] at hres
    cases hrc : raw.find? cur with
    | some nxt =>
      rw [hrc] at hres
      obtain ⟨_, _, ts', J', hnxt⟩ := hRaw cur nxt hrc
      exact resolveTrampoline_step_mem hRaw hMem hSc' hD hnl hNoNew hNoFwd fuel nxt m
        ⟨ts', J', hnxt⟩ hres
    | none =>
      rw [hrc] at hres; simp only [Option.some.injEq] at hres
      by_cases hclo : cur < lo
      · obtain ⟨ts', J', hcd⟩ := hcur
        obtain ⟨ts'', J'', hcD⟩ := hMem ts' J' cur hcd hclo
        have hk := (hD ts'' J'' cur hcD).1
        rwa [show tgtLab fwd cur = m from by simpa [tgtLab] using hres] at hk
      · have hfc := hNoFwd cur (by omega)
        have hmc : cur = m := by simpa [Trie.getD, hfc] using hres
        subst hmc
        obtain ⟨ts', J', hcd⟩ := hcur
        have hhi := hSc' ts' J' cur hcd
        have hf'c := hNoNew cur (by omega) hrc
        obtain ⟨k, hk⟩ := hnl (cur - lo) (by omega)
          (by simpa [show lo + (cur - lo) = cur by omega] using hf'c)
        exact ⟨k, by simpa [show lo + (cur - lo) = cur by omega] using hk⟩


private theorem lowerExpr_group_ok (hy : Hyps T host hints E Γ s₀ n nX bound tables ro) {G : VCtx}
    {D : Ctx Cont LNat} {sig : List (List Ty)}
    {b₁ : Tup Cont sig → Blocks Val Cont rs sig}
    {b₂ : Tup LNat sig → Blocks VNat LNat rs sig}
    {k₁ : Tup Cont sig → Expr Val Cont rs}
    {k₂ : Tup LNat sig → Expr VNat LNat rs}
    (hb : ∀ (ls₁ : Tup Cont sig) (ls₂ : Tup LNat sig),
      WfB G (Tup.zip ls₁ ls₂ ++ D) (b₁ ls₁) (b₂ ls₂))
    (ihb : ∀ (ls₁ : Tup Cont sig) (ls₂ : Tup LNat sig) {ts} (i : Member ts sig)
      (xs₁ : Tup Val ts) (xs₂ : Tup VNat ts),
      Motive T host hints E tables ro Γ Ψ fn s₀ ra n nX Rf Q X
        (Tup.zip xs₁ xs₂ ++ G) (Tup.zip ls₁ ls₂ ++ D)
        ((b₁ ls₁).get i xs₁) ((b₂ ls₂).get i xs₂) usesYmm)
    (ihk : ∀ (ls₁ : Tup Cont sig) (ls₂ : Tup LNat sig),
      Motive T host hints E tables ro Γ Ψ fn s₀ ra n nX Rf Q X G (Tup.zip ls₁ ls₂ ++ D)
        (k₁ ls₁) (k₂ ls₂) usesYmm) :
    Motive T host hints E tables ro Γ Ψ fn s₀ ra n nX Rf Q X G D (.group (sig := sig) b₁ k₁)
      (.group b₂ k₂) usesYmm := by
  intro nv nl ip st ft fwd fwdTgts spCur Rest Q_cur X_cur c nv' nl' ip' k s σ m hl hc hft hFb hSc
    hRec hD hA hM hI hwp
  step_lowerExpr hl
  let fwdRes := findGroupFwds T.toIsa hints st (b₂ (Tup.levels sig nl)) (k₂ (Tup.levels sig nl))
    nv nl ip fwd fwdTgts
  let fwd' := fwdRes.1
  let tgts' := fwdRes.2
  rega_peelOk4 hlk : lowerExpr T.toIsa hints E fn (k₂ (Tup.levels sig nl)) nv (nl + sig.length)
    ip st (firstNonFwd fwd' (b₂ (Tup.levels sig nl)) nl ft) fwd' tgts' tables usesYmm spCur =>
    ck nv1 nl1 ip1 at hl
  obtain ⟨cb, hpb, rfl⟩ := prepend_ok hl
  obtain ⟨hck, hcb⟩ := List.IsInfixAt.append hc
  let RfCur := Eq ro.mem ⋆ RfAt T hints s₀ (isZeroLeaf T.toIsa hints E tables) spCur Rest
  have hnl1 : nl + sig.length ≤ nl1 := (lowerExpr_nv_le hlk).2
  have hlabs := lowerBlocks_labelPos (prog := T.mach.prog host) (b₂ (Tup.levels sig nl))
    nl nv1 nl1 ip1 st.defs st.vecWidths ft fwd' tgts' spCur cb nv' nl' ip' _ hpb hcb
  let D_pre :=
    Tup.zip (makeLabJs T host hints E tables fn s₀ ra n nX (Eq ro.mem ⋆ Rf) RfCur Q X fwd' G sig nl)
      (Tup.levels sig nl) ++ D
  have hSc' : DScope (nl + sig.length) D_pre := DScope_makeLabJs (RfMem := RfCur) sig nl hSc
  let hcnt := exprIpCount (k₂ (Tup.levels sig nl)) nv (nl + sig.length)
  have hRawLids := collectRawFwds_aux (T := T) (hints := hints) (defs := st.defs)
    (vw := st.vecWidths) (fwd := fwd) (fwdTgts := fwdTgts)
    (hb (makeLabJs T host hints E tables fn s₀ ra n nX (Eq ro.mem ⋆ Rf) RfCur Q X fwd' G sig nl)
      (Tup.levels sig nl))
    nl nl hcnt.1 hcnt.2.1 (ip + hcnt.2.2) (Nat.le_refl _) .empty []
    (fun _ _ h => by simp at h) (fun _ h => by cases h) (fun _ h => by simp at h) List.nodup_nil
  let rawLids := collectRawFwds T.toIsa hints st.defs st.vecWidths fwd fwdTgts
    (b₂ (Tup.levels sig nl)) nl hcnt.1 hcnt.2.1 (ip + hcnt.2.2) .empty []
  have hFold := foldGroupFwds_inv (raw := rawLids.1) hFb rawLids.2 fwd fwdTgts
    (hFb.mono (Nat.le_add_right _ _)) (fun _ _ => rfl)
    (fun x hx hsm => by
      cases hfx : fwd.find? x with
      | none => simp [hfx] at hsm
      | some _ => exact absurd (hFb.1 x _ hfx).1 (Nat.not_lt.mpr hx))
    (fun x y hx hxy => absurd (hFb.1 x y hxy).1 (Nat.not_lt.mpr hx))
    (fun x hx => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hRawLids.2.1 x hx
      exact ⟨h1, by simpa [Nat.add_sub_cancel_left] using h2, h3,
        by cases hfx : fwd.find? x with
           | none => rfl
           | some _ => exact absurd (hFb.1 x _ hfx).1 (Nat.not_lt.mpr h1), h5⟩)
    hRawLids.2.2.2
  have hFold' : FwdBound (nl + sig.length) fwd' tgts' ∧
      (∀ x < nl, fwd'.find? x = fwd.find? x) ∧
      (∀ x, nl ≤ x → (fwd'.find? x).isSome = true →
        x < nl + sig.length ∧ (rawLids.1.find? x).isSome = true) ∧
      (∀ x y, nl ≤ x → fwd'.find? x = some y →
        ∃ fuel, resolveTrampoline rawLids.1 fwd fuel x = some y ∧ rawLids.1.find? y = none ∧
          fwd.find? y = none ∧ y ≠ x) := by
    have hSub : nl + sig.length - nl = sig.length := Nat.add_sub_cancel_left _ _
    rw [hSub] at hFold
    exact hFold
  have hFb' : FwdBound (nl + sig.length) fwd' tgts' := hFold'.1
  have hEq' : ∀ x < nl, fwd'.find? x = fwd.find? x := hFold'.2.1
  have hRaw' : ∀ x, nl ≤ x → (fwd'.find? x).isSome = true →
      x < nl + sig.length ∧ (rawLids.1.find? x).isSome = true := hFold'.2.2.1
  have hRes' : ∀ x y, nl ≤ x → fwd'.find? x = some y →
      ∃ fuel, resolveTrampoline rawLids.1 fwd fuel x = some y ∧ rawLids.1.find? y = none ∧
        fwd.find? y = none ∧ y ≠ x := hFold'.2.2.2
  have hNoNew : ∀ x, nl ≤ x → rawLids.1.find? x = none → fwd'.find? x = none := fun x hx hrx => by
    cases hfx : fwd'.find? x with
    | none => rfl
    | some _ => have hsm := (hRaw' x hx (by simp [hfx])).2; rw [hrx] at hsm; cases hsm
  have hD_orig_upd :
      DOk T host hints E tables fn s₀ ra n nX (Eq ro.mem ⋆ Rf) RfCur Q X fwd' G D :=
    DOk_fwd_mono hSc hEq' hD
  have hMem_pre : ∀ ts' (J' : Cont ts') y, ⟨ts', J', y⟩ ∈ D_pre → y < nl →
      ∃ ts'', ∃ (J'' : Cont ts''), ⟨ts'', J'', y⟩ ∈ D := fun ts' J' y hy hylo => by
    rcases List.mem_append.mp hy with h1 | h2
    · have hge : ∀ (sig0 : List (List Ty)) (nl0 : Nat),
          ⟨ts', J', y⟩ ∈
            Tup.zip (makeLabJs T host hints E tables fn s₀ ra n nX (Eq ro.mem ⋆ Rf) RfCur Q X fwd' G
              sig0 nl0) (Tup.levels sig0 nl0) → nl0 ≤ y := by
        intro sig0
        induction sig0 with
        | nil => intro nl0 h0; simp [Tup.zip] at h0
        | cons _ sig0 ih =>
          intro nl0 h0
          simp only [makeLabJs, Tup.levels, Tup.zip, List.mem_cons] at h0
          rcases h0 with hhd | htl
          · cases hhd; exact Nat.le_refl _
          · exact Nat.le_trans (Nat.le_succ _) (ih (nl0 + 1) htl)
      exact absurd (hge sig nl h1) (Nat.not_le.mpr hylo)
    · exact ⟨ts', J', h2⟩
  have hLabSig : ∀ i, i < sig.length →
      ∃ k : Nat, (T.mach.prog host)[k]? =
        some (T.frame.label (lname fn (tgtLab fwd' (nl + i)))) := by
    intro i hi
    cases hfx : fwd'.find? (nl + i) with
    | none => simpa [tgtLab, Trie.getD, hfx] using hlabs.1 i hi hfx
    | some m =>
      obtain ⟨fuel, hres, -, -, hne⟩ := hRes' (nl + i) m (Nat.le_add_right _ _) hfx
      have hNoFwd' : ∀ x, nl ≤ x → fwd.find? x = none := fun x hx => by
        cases h : fwd.find? x with
        | none => rfl
        | some _ => exact absurd (hFb.1 x _ h).1 (Nat.not_lt.mpr hx)
      cases fuel with
      | zero => simp [resolveTrampoline] at hres
      | succ fuel' =>
        simp only [resolveTrampoline] at hres
        cases hrc : rawLids.1.find? (nl + i) with
        | none =>
          rw [hrc] at hres
          have hf0 : fwd.find? (nl + i) = none := hNoFwd' (nl + i) (Nat.le_add_right _ _)
          have heqm : nl + i = m := by simpa [Trie.getD, hf0] using hres
          exact absurd heqm.symm hne
        | some nxt =>
          rw [hrc] at hres
          obtain ⟨_, _, ts', J', hnxt⟩ := hRawLids.1 (nl + i) nxt hrc
          have hstep := resolveTrampoline_step_mem (T := T) (host := host) (hints := hints)
            (E := E) (tables := tables) (fn := fn) (s₀ := s₀) (ra := ra) (n := n) (nX := nX)
            (Rf := Eq ro.mem ⋆ Rf) (RfMem := RfCur) (Q := Q) (X := X) (G := G)
            hRawLids.1 hMem_pre hSc' hD
            (fun j hj hfj => hlabs.1 j (by omega) hfj)
            hNoNew hNoFwd' fuel' nxt m ⟨ts', J', hnxt⟩ hres
          simpa [tgtLab, Trie.getD, hfx] using hstep
  have hD' : DOk T host hints E tables fn s₀ ra n nX (Eq ro.mem ⋆ Rf) RfCur Q X fwd' G D_pre :=
    makeLabJs_dok sig nl hLabSig hD_orig_upd
  have hnv1 : nv ≤ nv1 := (lowerExpr_nv_le hlk).1
  have hClosed := lowerBlocks_closed hy hRec hD' hA (hb _ (Tup.levels sig nl))
    (fun i xs₁ xs₂ => ihb _ (Tup.levels sig nl) i xs₁ xs₂) nl nv1 nl1 ip1 ft
    cb nv' nl' ip' (k + ck.length) hnv1 (hFb'.mono hnl1) (hSc'.mono hnl1) hpb hcb
    (FT_congr (by simp [Nat.add_assoc]) hft)
  simp only [wpRoInd] at hwp
  refine ihk _ (Tup.levels sig nl) nv (nl + sig.length) ip st
    (firstNonFwd fwd' (b₂ (Tup.levels sig nl)) nl ft) fwd' tgts' spCur Rest Q_cur X_cur ck nv1 nl1
    ip1 k s σ m hlk hck ?_ hFb' hSc' hRec hD' hA hM hI (hwp _ hClosed)
  exact hlabs.2 (fun j hj => by simpa [Nat.add_assoc] using hft j hj)

/-- `callTable`: ABI arguments + `callIdxReg?` established; canonicalizes args + index, jumps
into the trampoline table `tbl.name` via `callTable`, steps to target `f`, and restores state. -/
private theorem callTable_ok {RfInv : Mem 64 → Prop}
    (hy : Hyps T host hints E Γ s₀ n nX bound tables ro)
    {G : VCtx} {nv : Nat} {tbl : CallTable} {f : Sym} {as bs : List Ty}
    {idx₁ : Arg Val i32} {idx : Arg VNat i32}
    {args₁ : Tup (Arg Val) as} {args : Tup (Arg VNat) as}
    (hidxRel : ArgRel G i32 idx₁ idx) (hrel : TRel (ArgRel G) args₁ args)
    {idxReg : T.Reg} (hidxReg : T.frame.callIdxReg? = some idxReg)
    (hi32 : T.toIsa.isLegalTy i32 = true) (hmemT : tbl ∈ tables)
    (hget : tbl.targets[idx₁.val.toNat]? = some f)
    (hcal : calleeAllowed E f as bs = true)
    {argLocs : Tup (AbiReg T.Reg T.VReg) as} (hal : T.toIsa.assignArgs as = some argLocs)
    {retLocs : Tup (AbiReg T.Reg T.VReg) bs} (hrl : T.toIsa.assignRets bs = some retLocs)
    {idxSa : SymArg} (hsa : toSymArg T.toIsa i32 idx = some idxSa)
    {tgts : List (SymArg × T.toIsa.Loc)} (htg : abiTargets T.toIsa args argLocs = some tgts)
    {st st' : SymState T.toIsa}
    (hb : bindAbiParams T.toIsa retLocs nv (afterCallState T.toIsa hints.saved st) = some st')
    {k : Nat} {s : T.mach.MData} {σ : List (BitVec 64)} {m : Mem 64}
    (hc : (canonAbiCode T.toIsa argLocs (abiSkips T.toIsa st.regs st.zeroExt32 args argLocs) ++
      (if abiHeld T.toIsa st.regs st.zeroExt32 i32 idxReg idxSa then []
       else (T.frame.canonAbi i32 idxReg).1) ++
      T.frame.preCallVzero (usesYmm && abiVecs128Ok as) ++
      T.frame.callTable tbl.name idxReg).IsInfixAt (T.mach.prog host) k)
    (hok : ∀ p ∈ (idxSa, .gpr idxReg) :: tgts, LocOk T.mach G s σ p.1 p.2)
    (hA : Agree T G nv st s σ)
    (hI : Inv T hints s₀ ra n (Eq ro.mem ⋆ RfInv) m s σ (isZeroLeaf T.toIsa hints E tables))
    {P : Post bs} {X' : XPost} (hspec : Γ f as bs (vals args₁) m P X')
    (hX : ∀ g cs xs m', X' g cs xs m' → ∃ m_fn, X g cs xs m_fn ∧
      ∀ M, (Eq m' ⋆ RfInv) M → (Eq m_fn ⋆ (slabRegion T hints s₀ ⋆ Rf)) M)
    (kont : ∀ (rets : Tup Val bs) (m' : Mem 64) s' σ', P rets m' →
      Agree T (Tup.zip rets (Tup.levels bs nv) ++ G) (nv + bs.length) st' s' σ' →
      Inv T hints s₀ ra n (Eq ro.mem ⋆ RfInv) m' s' σ' (isZeroLeaf T.toIsa hints E tables) →
      T.mach.Run host (k +
        (canonAbiCode T.toIsa argLocs (abiSkips T.toIsa st.regs st.zeroExt32 args argLocs) ++
        (if abiHeld T.toIsa st.regs st.zeroExt32 i32 idxReg idxSa then []
         else (T.frame.canonAbi i32 idxReg).1) ++
        T.frame.preCallVzero (usesYmm && abiVecs128Ok as) ++
        T.frame.callTable tbl.name idxReg).length) s'
        (FnPost T host s₀ ra n nX (Eq ro.mem ⋆ Rf) Q X)) :
    T.mach.Run host k s (FnPost T host s₀ ra n nX (Eq ro.mem ⋆ Rf) Q X) := by
  have hmemE : (f, as, bs) ∈ E.callees := by
    simp only [calleeAllowed, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
      listTyEq_iff] at hcal
    obtain ⟨⟨g, gas, gbs⟩, hmem, ⟨rfl, rfl⟩, rfl⟩ := hcal
    exact hmem
  have hzl : isZeroLeaf T.toIsa hints E tables = false := by
    cases ht : tables with
    | nil => simp [ht] at hmemT
    | cons _ _ => simp [isZeroLeaf]
  rw [hzl] at hI
  obtain ⟨hf, hbd⟩ := hy.callees f as bs hmemE
  simp only [effFrame, hzl, Bool.false_eq_true, ↓reduceIte] at hbd
  obtain ⟨hidx_alloc, hidx_narg, hidx_nscr, hidx_ncs, _, _⟩ :=
    T.frameSpec.callIdxReg_disj hidxReg
  have hn := hy.stack_bound
  let canonArgs := canonAbiCode T.toIsa argLocs (abiSkips T.toIsa st.regs st.zeroExt32 args argLocs)
  let idxCanon := if abiHeld T.toIsa st.regs st.zeroExt32 i32 idxReg idxSa then []
    else (T.frame.canonAbi i32 idxReg).1
  let vzCode := T.frame.preCallVzero (usesYmm && abiVecs128Ok as)
  obtain ⟨hc12v, hc3⟩ := hc.append
  obtain ⟨hc12, hcVz⟩ := hc12v.append
  obtain ⟨hc1, hc2⟩ := hc12.append
  have stepCall : ∀ s10,
      TRel (T.mach.AbiHolds s10) argLocs (vals args₁) →
      AbiGprHolds (T.mach.getGpr s10 idxReg) i32 idx₁.val →
      (∀ r ∈ T.frame.calleeSaved, T.mach.getGpr s10 r = T.mach.getGpr s r) →
      Inv T hints s₀ ra n (Eq ro.mem ⋆ RfInv) m s10 σ false →
      T.mach.Run host (k + (canonArgs ++ idxCanon).length) s10
        (FnPost T host s₀ ra n nX (Eq ro.mem ⋆ Rf) Q X) := fun s10 hab10 hidx10 hcs10 hI10 => by
    refine vzero_abi_ok (by simpa only [canonArgs, idxCanon] using hcVz) hab10
      fun s1' hab1 hkg1 hm1'' => ?_
    have hidx1 : AbiGprHolds (T.mach.getGpr s1' idxReg) i32 idx₁.val := by
      rw [hkg1 idxReg]; exact hidx10
    have hcs1 : ∀ r ∈ T.frame.calleeSaved, T.mach.getGpr s1' r = T.mach.getGpr s r :=
      fun r hr => (hkg1 r).trans (hcs10 r hr)
    have hI1 : Inv T hints s₀ ra n (Eq ro.mem ⋆ RfInv) m s1' σ false :=
      hI10.keep hm1'' fun r _ => hkg1 r
    have hsp1' : T.mach.getGpr s1' T.frame.sp = base T hints s₀ := hI1.2.1
    have hmem1' :
        T.mach.mem s1' =⋆
          Eq m ⋆ (array64 (base T hints s₀) σ ⋆ Fr T hints s₀ ra n (Eq ro.mem ⋆ RfInv)) :=
      hI1.2.2.2.1
    delta Fr at hmem1'
    rw [callee_split hbd (by omega)] at hmem1'
    have hm1 : T.mach.mem s1' =⋆
        region (T.mach.getGpr s1' T.frame.sp - BitVec.ofNat 64 T.frame.raBytes) T.frame.raBytes ⋆
        (Eq m ⋆ region (base T hints s₀ - BitVec.ofNat 64 T.frame.raBytes -
            BitVec.ofNat 64 (bound f)) (bound f) ⋆
          ((array64 (base T hints s₀) σ ⋆ csSaved T hints s₀ ra ⋆
            region (T.mach.getGpr s₀ T.frame.sp - BitVec.ofNat 64 n)
              (n - frame T hints - (bound f + T.frame.raBytes))) ⋆ (Eq ro.mem ⋆ RfInv))) := by
      rw [hsp1']; exact sep_cast hmem1' (by ac_rfl)
    have hc3' : (T.frame.callTable tbl.name idxReg).IsInfixAt (T.mach.prog host)
        (k + (canonArgs ++ idxCanon).length + vzCode.length) := by
      simpa only [canonArgs, idxCanon, vzCode, List.length_append, ← Nat.add_assoc] using hc3
    refine T.frameSpec.callTable_spec hidxReg hc3' hidx1 hm1 fun s2 hsp2 hfr2 hra2 hm2 => ?_
    rw [hsp1'] at hsp2
    refine eventually_trans _ _ _ _ (hy.tablesOk tbl hmemT idx₁.val.toNat f hget s2) ?_
    intro stT ⟨hpcT, hfrT, hmemT'⟩
    have hsp3 : T.mach.getGpr (T.mach.data stT) T.frame.sp =
        base T hints s₀ - BitVec.ofNat 64 T.frame.raBytes := by
      rw [hfrT.1 _ T.frameSpec.sp_disj.1, hsp2]
    have hcs3 : ∀ r ∈ T.frame.calleeSaved,
        T.mach.getGpr (T.mach.data stT) r = T.mach.getGpr s1' r := fun r hr => by
      rw [hfrT.1 r (cs_not_scratch hr), hfr2.1 r (by
        simp only [List.mem_cons, List.mem_append, not_or]
        exact ⟨⟨cs_ne_sp hr, cs_not_ra hr⟩, cs_not_scratch hr⟩)]
    have hab3 : TRel (T.mach.AbiHolds (T.mach.data stT)) argLocs (vals args₁) :=
      trel_keep abiHolds_keep (fun r hr => by
        have ha : IsAbi T r := .inl (abiGprs_sub hal r hr)
        rw [hfrT.1 r ha.not_scratch, hfr2.1 r (by
          simp only [List.mem_cons, List.mem_append, not_or]
          exact ⟨⟨ha.ne_sp, ha.not_ra⟩, ha.not_scratch⟩)])
        (fun v => (hfrT.2.1 v List.not_mem_nil).trans (hfr2.2.1 v List.not_mem_nil)) hab1
    have hra3 : T.frameSpec.raReg (T.mach.data stT)
        (T.mach.addrOf host (k + (canonArgs ++ idxCanon).length + vzCode.length +
          (T.frame.callTable tbl.name idxReg).length)) :=
      T.frameSpec.raReg_of_raRegs _ _ _
        (fun r hr => hfrT.1 r (T.frameSpec.ra_disj r hr).2.1) hra2
    have hm3 : T.mach.mem (T.mach.data stT) =⋆
        T.frameSpec.RetAddr (T.mach.getGpr (T.mach.data stT) T.frame.sp)
          (T.mach.addrOf host (k + (canonArgs ++ idxCanon).length + vzCode.length +
            (T.frame.callTable tbl.name idxReg).length)) ⋆
        (Eq m ⋆ region (base T hints s₀ - BitVec.ofNat 64 T.frame.raBytes -
            BitVec.ofNat 64 (bound f)) (bound f) ⋆
          ((array64 (base T hints s₀) σ ⋆ csSaved T hints s₀ ra ⋆
            region (T.mach.getGpr s₀ T.frame.sp - BitVec.ofNat 64 n)
              (n - frame T hints - (bound f + T.frame.raBytes))) ⋆ (Eq ro.mem ⋆ RfInv))) := by
      rw [hmemT', hfrT.1 _ T.frameSpec.sp_disj.1]; exact hm2
    have hrun := call_post_ok hy hal hrl hb hzl hf hbd hA hcs1 hI1 hsp3 hcs3 hab3 hra3 hm3
      hspec hX (fun rets m' s' σ' hP hA' hI' => by
        have h := kont rets m' s' σ' hP hA' hI'
        simpa only [canonArgs, idxCanon, vzCode, List.length_append, ← Nat.add_assoc] using h)
    rw [← T.mach.mk_eta stT, hpcT]
    exact hrun
  refine canon_ok hal T.frameSpec.argRegs_nodup (fun r hr => IsAbi.not_scratch (Or.inl hr))
    (pre_of_targets hrel htg fun p hp => hok p (List.mem_cons_of_mem _ hp))
    (skipOk_of_abiSkips hA hrel) hc1 fun s1 hab1 hk1 hv1 hm1 => ?_
  have hcs1 : ∀ r ∈ T.frame.calleeSaved, T.mach.getGpr s1 r = T.mach.getGpr s r := fun r hr =>
    hk1 r (by
      simp only [List.mem_append, not_or]
      exact ⟨fun h => IsAbi.not_cs (Or.inl h) hr, cs_not_scratch hr⟩)
  have hI1 : Inv T hints s₀ ra n (Eq ro.mem ⋆ RfInv) m s1 σ false :=
    Inv.keep hI hm1 fun r hr =>
      let ⟨h1, h2⟩ := isMoveGpr_abi hr
      hk1 r (by
        simp only [List.mem_append, not_or]
        exact ⟨fun h => h1 (Or.inl h), h2⟩)
  have hidxKeep : T.mach.getGpr s1 idxReg = T.mach.getGpr s idxReg :=
    hk1 idxReg (by simp only [List.mem_append, not_or]; exact ⟨hidx_narg, hidx_nscr⟩)
  by_cases hskip : abiHeld T.toIsa st.regs st.zeroExt32 i32 idxReg idxSa = true
  · have hidxAbi : AbiGprHolds (T.mach.getGpr s1 idxReg) i32 idx₁.val := by
      rw [hidxKeep]; exact abiHeld_ok hA hidxRel hsa hskip
    have hrun := stepCall s1 hab1 hidxAbi hcs1 hI1
    simpa only [canonArgs, idxCanon, hskip, ↓reduceIte, List.append_nil] using hrun
  · have hidxGpr : GprHolds (T.mach.getGpr s1 idxReg) i32 idx₁.val := by
      rw [hidxKeep]
      exact locVal_of_locOk hidxRel hsa (hok _ List.mem_cons_self)
    have hc2' : (T.frame.canonAbi i32 idxReg).1.IsInfixAt (T.mach.prog host)
        (k + canonArgs.length) := by
      simpa only [canonArgs, idxCanon, hskip, Bool.false_eq_true, ↓reduceIte] using hc2
    have hty32 : i32 = Ty.bool ∨ ∃ n, n ∈ T.frame.bitWidths ∧ i32 = Ty.bits n :=
      Or.inr ⟨32, by simpa [Isa.isLegalTy, i32] using hi32, rfl⟩
    refine T.frameSpec.canonAbi_spec hty32 hidx_nscr hidxGpr hc2' fun s1' hq1 hfr1 => ?_
    have hk1' := hfr1.1
    have hab1' : TRel (T.mach.AbiHolds s1') argLocs (vals args₁) :=
      trel_keep abiHolds_keep (fun r hr => by
        have hrA : r ∈ T.frame.argRegs := abiGprs_sub hal r hr
        exact hk1' r (by
          simp only [List.mem_cons, not_or]
          exact ⟨fun he => hidx_narg (he ▸ hrA), IsAbi.not_scratch (Or.inl hrA)⟩))
        (fun v => hfr1.2.1 v List.not_mem_nil) hab1
    have hcs1' : ∀ r ∈ T.frame.calleeSaved, T.mach.getGpr s1' r = T.mach.getGpr s r :=
      fun r hr => by
      rw [hk1' r (by
        simp only [List.mem_cons, not_or]
        exact ⟨fun he => hidx_ncs (he ▸ hr), cs_not_scratch hr⟩), hcs1 r hr]
    have hI1' : Inv T hints s₀ ra n (Eq ro.mem ⋆ RfInv) m s1' σ false :=
      Inv.keep hI1 hq1.2 fun r hr =>
        hk1' r (by
          simp only [List.mem_cons, not_or]
          refine ⟨fun he => ?_, fun hsc => by simp [isMoveGpr, hsc] at hr⟩
          subst he
          have hmv : isMoveGpr T.toIsa hints.saved r = true := by
            simp [isMoveGpr, isAllocGpr, hidx_alloc]
          rw [hmv] at hr; cases hr)
    have hrun := stepCall s1' hab1' hq1.1 hcs1' hI1'
    simpa only [canonArgs, idxCanon, hskip, Bool.false_eq_true, ↓reduceIte,
      List.length_append, Nat.add_assoc] using hrun

private theorem lowerExpr_callTable_ok (hy : Hyps T host hints E Γ s₀ n nX bound tables ro)
    {G : VCtx} {D : Ctx Cont LNat} {tbl : CallTable} {as bs : List Ty}
    {idx₁ : Arg Val i32} {idx₂ : Arg VNat i32}
    {args₁ : Tup (Arg Val) as} {args₂ : Tup (Arg VNat) as}
    {k₁ : Tup Val bs → Expr Val Cont rs} {k₂ : Tup VNat bs → Expr VNat LNat rs}
    (hidx : ArgRel G i32 idx₁ idx₂) (hargs : TRel (ArgRel G) args₁ args₂)
    (ih : ∀ (xs₁ : Tup Val bs) (xs₂ : Tup VNat bs),
      Motive T host hints E tables ro Γ Ψ fn s₀ ra n nX Rf Q X
        (Tup.zip xs₁ xs₂ ++ G) D (k₁ xs₁) (k₂ xs₂) usesYmm) :
    Motive T host hints E tables ro Γ Ψ fn s₀ ra n nX Rf Q X G D
      (.callTable tbl (as := as) (bs := bs) idx₁ args₁ k₁)
      (.callTable tbl idx₂ args₂ k₂) usesYmm := by
  intro nv nl ip st ft fwd fwdTgts spCur Rest Q_cur X_cur c nv' nl' ip' k s σ m hl hc hft hFb hSc
    hRec hD hA _hM hI hwp
  step_lowerExpr hl
  rega_peelO2 hp : stepPre T.toIsa hints ip st => mc st1 at hl
  rega_peelO hir : T.frame.callIdxReg? => idxReg at hl
  rega_peelErr htbl at hl
  simp only [Bool.and_eq_true] at htbl
  obtain ⟨⟨hi32, hmemTB⟩, hallCal⟩ := htbl
  have hmemT : tbl ∈ tables := by
    simp only [List.any_eq_true] at hmemTB
    obtain ⟨t', ht', heq⟩ := hmemTB
    rwa [CallTable.beq_iff_eq.mp heq]
  cases hal : T.toIsa.assignArgs as with
  | none =>
    rw [hal] at hl
    cases hrl : T.toIsa.assignRets bs <;> cases hsa : toSymArg T.toIsa i32 idx₂ <;>
      (rw [hrl, hsa] at hl; rega_absurd hl)
  | some argLocs =>
    cases hrl : T.toIsa.assignRets bs with
    | none =>
      rw [hal, hrl] at hl
      cases hsa : toSymArg T.toIsa i32 idx₂ <;> (rw [hsa] at hl; rega_absurd hl)
    | some retLocs =>
      cases hsa : toSymArg T.toIsa i32 idx₂ with
      | none => rw [hal, hrl, hsa] at hl; rega_absurd hl
      | some idxSa =>
        rw [hal, hrl, hsa] at hl; dsimp only at hl
        rega_peelO htg : abiTargets T.toIsa args₂ argLocs => tgts at hl
        rega_peelO2 hsh : shuffle T.toIsa hints.nslots hints.saved st1
          ((idxSa, .gpr idxReg) :: tgts) (hints.deadFlags.getD ip false) => sc st2 at hl
        rega_peelO hb : bindAbiParams T.toIsa retLocs nv
          (afterCallState T.toIsa hints.saved st2) => st4 at hl
        obtain ⟨ck, hlk, rfl⟩ := prepend_ok hl
        obtain ⟨hc1, hck⟩ := List.IsInfixAt.append hc
        have hsplit : mc ++ sc ++
            canonAbiCode T.toIsa argLocs
              (abiSkips T.toIsa st2.regs st2.zeroExt32 args₂ argLocs) ++
            (if abiHeld T.toIsa st2.regs st2.zeroExt32 i32 idxReg idxSa then []
             else (T.frame.canonAbi i32 idxReg).1) ++
            T.frame.preCallVzero (usesYmm && abiVecs128Ok as) ++
            T.frame.callTable tbl.name idxReg =
            mc ++ (sc ++
              (canonAbiCode T.toIsa argLocs
                (abiSkips T.toIsa st2.regs st2.zeroExt32 args₂ argLocs) ++
              (if abiHeld T.toIsa st2.regs st2.zeroExt32 i32 idxReg idxSa then []
               else (T.frame.canonAbi i32 idxReg).1) ++
              T.frame.preCallVzero (usesYmm && abiVecs128Ok as) ++
              T.frame.callTable tbl.name idxReg)) := by
          simp only [List.append_assoc]
        rw [hsplit] at hc1
        obtain ⟨hmc, hc2⟩ := List.IsInfixAt.append hc1
        obtain ⟨hsc, hcc⟩ := List.IsInfixAt.append hc2
        simp only [wpRoInd] at hwp
        obtain ⟨f, hget, P, X', hspec, hk, hX⟩ := hwp
        have hcal : calleeAllowed E f as bs = true :=
          List.all_eq_true.mp hallCal f (List.mem_of_getElem? hget)
        have hzl : isZeroLeaf T.toIsa hints E tables = false := by
          cases ht : tables with
          | nil => simp [ht] at hmemT
          | cons _ _ => simp [isZeroLeaf]
        have hmd4 : st4.memDefs = .empty := bindAbiParams_memDefs hb
        refine stepPre_ok hy.spE hp hmc hA hI fun s1 σ1 hA1 hI1 => ?_
        refine shuffle_ok hy.spE hsh hsc hA1 hI1 fun s2 σ2 hok hA2 hI2 => ?_
        refine callTable_ok hy hidx hargs hir hi32 hmemT hget hcal hal hrl hsa htg hb
          hcc hok hA2 hI2 hspec
          (fun g cs xs m' hX' => by
            have h := hRec.reclaimX g cs xs m' (hX g cs xs m' hX')
            simpa [RfTop, hzl] using h)
          fun rets m' s3 σ3 hP hA3 hI3 => ?_
        refine run_congr (by simp; omega)
          (ih rets (Tup.levels bs nv) (nv + bs.length) nl (ip + 1) st4 ft fwd fwdTgts
            spCur Rest Q_cur X_cur ck nv' nl' ip' _ s3 σ3 m' hlk hck
            (FT_congr (by simp; omega) hft) hFb hSc hRec
            (hD.weaken fun _ hp => List.mem_append_right _ hp) hA3
            (hmd4 ▸ MemDefsOk.empty _ _ _) hI3 (hk rets m' hP))

private theorem lowerExpr_stackalloc_ok (hy : Hyps T host hints E Γ s₀ n nX bound tables ro)
    {G : VCtx} {D : Ctx Cont LNat} {size align : Nat} {ts : List Ty}
    {b₁ : Val i64 → Cont ts → Expr Val Cont rs}
    {b₂ : VNat i64 → LNat ts → Expr VNat LNat rs}
    {k₁ : Tup Val ts → Expr Val Cont rs}
    {k₂ : Tup VNat ts → Expr VNat LNat rs}
    (ihb : ∀ (p : Val i64) (x : VNat i64) (d₁ : Cont ts) (d₂ : LNat ts),
      Motive T host hints E tables ro Γ Ψ fn s₀ ra n nX Rf Q X
        (⟨i64, p, x⟩ :: G) [⟨ts, d₁, d₂⟩] (b₁ p d₁) (b₂ x d₂) usesYmm)
    (ihk : ∀ (xs₁ : Tup Val ts) (xs₂ : Tup VNat ts),
      Motive T host hints E tables ro Γ Ψ fn s₀ ra n nX Rf Q X
        (Tup.zip xs₁ xs₂ ++ G) D (k₁ xs₁) (k₂ xs₂) usesYmm) :
    Motive T host hints E tables ro Γ Ψ fn s₀ ra n nX Rf Q X G D
      (.stackalloc size align (ts := ts) b₁ k₁) (.stackalloc size align b₂ k₂) usesYmm := by
  intro nv nl ip st ft fwd fwdTgts spCur Rest Q_cur X_cur c nv' nl' ip' k s σ m hl hc hft hFb hSc
    hRec hD hA _hM hI hwp
  step_lowerExpr hl
  rega_peelO2 hp : stepPre T.toIsa hints ip st => mc st1 at hl
  rega_peelO hspOff : T.frame.spOff? => spOffFn at hl
  rega_peelErr hokG at hl
  simp only [Bool.and_eq_true] at hokG
  obtain ⟨⟨hhasSA, hchkOk⟩, _⟩ := hokG
  have hzl : isZeroLeaf T.toIsa hints E tables = false := by
    simp [isZeroLeaf, hhasSA]
  have hsaOk : StackAllocOk size align := checkStackAllocOk_iff.mp hchkOk
  rega_peelErr hbd at hl
  replace hbd := Nat.ble_eq.mp hbd
  cases hdst : hints.dest.find? nv with
  | none => rw [hdst] at hl; rega_absurd hl
  | some loc =>
    rw [hdst] at hl
    cases loc with
    | vec _ | flag _ | slot _ _ => rega_absurd hl
    | gpr rd =>
      dsimp only at hl
      rega_peelErr hrd at hl
      simp only [Bool.and_eq_true, bne_iff_ne] at hrd
      obtain ⟨⟨hrdAlloc, hrdNscr⟩, hrdNsp⟩ := hrd
      have hrdNscr' : rd ∉ T.frame.scratch := fun h => by
        rw [List.contains_iff_mem.mpr h] at hrdNscr; cases hrdNscr
      rega_peelO hen : hints.entry.find? nl => en at hl
      rega_peelErr hsc at hl
      let stBody : SymState T.toIsa :=
        { st1 with
          regs := (.var nv, .gpr rd) ::
            killRegs T.toIsa (rd :: T.frame.scratch) [] FlagMask.none st1.regs
          memDefs := .empty
          zeroExt32 := killZeroExt (rd :: T.frame.scratch) st1.zeroExt32
          flags := none, scrConsts := [], scrAddr := none }
      let relOff := stackAlignUp spCur align
      let spNext := relOff + size
      cases hlb : lowerExpr T.toIsa hints E fn (b₂ nv nl) (nv + 1) (nl + 1) (ip + 1)
          stBody (some nl) .empty .empty tables usesYmm spNext with
      | error _ => simp [stBody, relOff, spNext, hlb] at hl
      | ok pb =>
        obtain ⟨cb, nv1, nl1, ip1⟩ := pb
        simp only [stBody, relOff, spNext, hlb] at hl
        cases hbe : buildEntryBaseZ T.toIsa hints.nslots st1.vecWidths en.live en.liveZ
            { regs := [], slots := .empty, defs := st1.defs, vecWidths := st1.vecWidths } with
        | none => simp [hbe] at hl
        | some baseSt =>
          simp only [hbe] at hl
          cases hbp : bindBlockParamsZ T.toIsa hints.nslots ts en.ploc en.plocZ nv1
              baseSt with
          | none => simp [hbp] at hl
          | some initSt =>
            simp only [hbp] at hl
            obtain ⟨ck, hlk, rfl⟩ := prepend_ok hl
            let ptrOff := if hints.allocBytes == 0 then 0 else 8 * hints.slabBaseSlot + relOff
            obtain ⟨hcPre, hck⟩ := List.IsInfixAt.append hc
            obtain ⟨hc123, hcLab⟩ := List.IsInfixAt.append hcPre
            obtain ⟨hc12, hcb⟩ := List.IsInfixAt.append hc123
            obtain ⟨hmc, hspC⟩ := List.IsInfixAt.append hc12
            have hlabExit : (T.mach.prog host)[k + (mc ++ spOffFn rd ptrOff ++ cb).length]? =
                some (T.frame.label (lname fn nl)) := (List.IsInfixAt.cons hcLab).1
            have hleB := lowerExpr_nv_le hlb
            have hnv1 : nv + 1 ≤ nv1 := hleB.1
            have hnl1 : nl + 1 ≤ nl1 := hleB.2
            refine stepPre_ok hy.spE hp hmc hA hI fun s1 σ1 hA1 hI1 => ?_
            refine T.frameSpec.spOff_spec hspOff hrdNscr' hrdNsp hspC
              fun s2 ⟨hrd2, hm2⟩ hfr2 => ?_
            have hsp1 : T.mach.getGpr s1 T.frame.sp = base T hints s₀ := by
              simpa [hzl, baseZ, frameZ, base] using hI1.2.1
            let p : BitVec 64 := base T hints s₀ + BitVec.ofNat 64 ptrOff
            have hpEq : T.mach.getGpr s2 rd = p := by rw [hrd2, hsp1]
            have hbase16 : (base T hints s₀).toNat % 16 = 0 :=
              T.frameSpec.spFrame_aligned (by simp [hspOff]) _ _ hy.spE
            have hptrMod : ptrOff % align = 0 := by
              dsimp only [ptrOff]
              by_cases hab : hints.allocBytes = 0
              · simp [hab]
              · simp only [beq_iff_eq, hab, ↓reduceIte]
                have hev : hints.slabBaseSlot % 2 = 0 :=
                  hints_slabBaseSlot_even_of_pos (Nat.pos_of_ne_zero hab)
                have h8m : (8 * hints.slabBaseSlot) % 16 = 0 := by omega
                rcases hsaOk.2.1 with ⟨q, hq⟩
                have h1 : (8 * hints.slabBaseSlot) % align = 0 := by
                  have := Nat.mod_mul_right_mod (8 * hints.slabBaseSlot) align q
                  rw [← hq, h8m] at this; exact this.symm
                have h2 : relOff % align = 0 := stackAlignUp_mod spCur align hsaOk.1
                rw [Nat.add_mod, h1, h2]; simp
            have haligned : aligned p align :=
              aligned_add_of_dvd16 hbase16 hsaOk.2.1 hptrMod
            let pad : Mem 64 → Prop :=
              if hints.allocBytes = 0 then Std.ExtHashMap.emp
              else region (slabBase T hints s₀ + BitVec.ofNat 64 spCur) (relOff - spCur)
            have hF : frame T hints + T.frame.raBytes ≤ 2 ^ 64 := by
              have := hy.frame_bound
              simp only [effFrame, hzl, Bool.false_eq_true, ↓reduceIte] at this; exact this
            have h8t : 8 * hints.totalSlots ≤ frame T hints :=
              T.frameSpec.slots_le_frameSize _
            have habLe : hints.allocBytes ≤ 2 ^ 64 := by
              have h1 := hints_allocBytes_le_8_slabSlots hints
              have h2 : hints.slabSlots ≤ hints.frameLocalSlots := Nat.le_add_left _ _
              have h3 : hints.frameLocalSlots ≤ hints.totalSlots := Nat.le_add_right _ _
              omega
            have hcarve : FreeSlab T hints s₀ spCur =
                (pad ⋆ (region p size ⋆ FreeSlab T hints s₀ spNext)) := by
              by_cases hab : hints.allocBytes = 0
              · have hsp0 : spNext = 0 := by omega
                have hsz0 : size = 0 := by omega
                have hro0 : relOff = 0 := by omega
                have hsc0 : spCur = 0 := by
                  have := stackAlignUp_ge spCur align; omega
                simp only [pad, hab, ↓reduceIte, hsp0, hsz0, hsc0, FreeSlab, region_zero,
                  Std.ExtHashMap.emp_sep, Nat.sub_zero]
              · simp only [pad, hab, ↓reduceIte]
                have hp' : p = slabBase T hints s₀ + BitVec.ofNat 64 relOff := by
                  simp only [p, ptrOff, beq_iff_eq, hab, ↓reduceIte, slabBase,
                    BitVec.ofNat_add, BitVec.add_assoc]
                rw [hp']
                exact freeSlab_carve (stackAlignUp_ge spCur align) hbd habLe
            have hI2 : Inv T hints s₀ ra n
                (Eq ro.mem ⋆ RfAt T hints s₀ false spCur Rest) m s2 σ1 false := by
              have hI1' : Inv T hints s₀ ra n
                  (Eq ro.mem ⋆ RfAt T hints s₀ false spCur Rest) m s1 σ1 false := by
                simpa [hzl] using hI1
              refine hI1'.keep hm2 fun r hr => hfr2.1 r fun hm => ?_
              rcases List.mem_cons.mp hm with rfl | hscr
              · rw [isMoveGpr_of_alloc hrdAlloc] at hr; cases hr
              · rw [isMoveGpr_scratch hscr] at hr; cases hr
            have hmem2 : T.mach.mem s2 =⋆
                (Eq m ⋆ region p size) ⋆
                  (array64 (baseZ T hints s₀ false) σ1 ⋆
                  FrZ T hints s₀ ra n
                    (Eq ro.mem ⋆ RfAt T hints s₀ false spNext (pad ⋆ Rest))
                    false) := by
              have hm := hI2.2.2.2.1
              simp only [RfAt, Bool.false_eq_true, ↓reduceIte, hcarve] at hm ⊢
              delta FrZ at hm ⊢
              exact sep_cast hm (by ac_rfl)
            have hregEx : (region p size ⋆
                (Eq m ⋆ (array64 (baseZ T hints s₀ false) σ1 ⋆
                  FrZ T hints s₀ ra n
                    (Eq ro.mem ⋆ RfAt T hints s₀ false spNext (pad ⋆ Rest)) false)))
                (T.mach.mem s2) := sep_cast hmem2 (by ac_rfl)
            obtain ⟨bs, hbs_bytes⟩ := sep_ex_l.mp hregEx
            obtain ⟨hbs, hbytes⟩ := sep_pure_l.mp hbs_bytes
            have hfeq : (fun m => m = bs.At p) = bytes p bs :=
              funext fun _ => propext eq_comm
            rw [hfeq] at hbytes
            have hbytes' : ((Eq m ⋆ bytes p bs) ⋆
                (array64 (baseZ T hints s₀ false) σ1 ⋆
                  FrZ T hints s₀ ra n
                    (Eq ro.mem ⋆ RfAt T hints s₀ false spNext (pad ⋆ Rest)) false))
                (T.mach.mem s2) := sep_cast hbytes (by ac_rfl)
            have hdisjRo : (bs.At p).inter ro.mem = ∅ := by
              have hsepRo : ((bytes p bs ⋆ Eq ro.mem) ⋆
                  (Eq m ⋆ array64 (baseZ T hints s₀ false) σ1 ⋆
                    (if false then T.frameSpec.RetAddr (T.mach.getGpr s₀ T.frame.sp) ra
                     else csSaved T hints s₀ ra) ⋆
                    region (T.mach.getGpr s₀ T.frame.sp - BitVec.ofNat 64 n)
                      (n - frameZ T hints false) ⋆
                    RfAt T hints s₀ false spNext (pad ⋆ Rest)))
                  (T.mach.mem s2) := by
                delta FrZ at hbytes'
                exact sep_cast hbytes' (by ac_rfl)
              obtain ⟨_, _, _, _, hpair, _⟩ := sep_iff.mp hsepRo
              obtain ⟨_, _, _, hd, rfl, rfl⟩ := sep_iff.mp hpair
              exact hd
            obtain ⟨m_all, hm_all, hmem_all⟩ := sep_extract_eq2 hbytes'
            have hI_body : Inv T hints s₀ ra n
                (Eq ro.mem ⋆
                  RfAt T hints s₀ (isZeroLeaf T.toIsa hints E tables) spNext (pad ⋆ Rest))
                m_all s2 σ1 (isZeroLeaf T.toIsa hints E tables) := by
              rw [hzl]
              exact ⟨hI2.1, hI2.2.1, hI2.2.2.1, hmem_all, hI2.2.2.2.2⟩
            have hA_body : Agree T (⟨i64, p, nv⟩ :: G) (nv + 1) stBody s2 σ1 :=
              (((hA1.kill hfr2).clearVolatile).bindNonVec (t := i64) p
                (by simp [IsVecBankTy])).pushRegFresh (rl := .gpr rd)
                (fun _ _ hm' => by
                  cases mem_cons_top hA1.ctx_lt hm'
                  rw [hpEq]; exact ⟨Nat.le_refl _, BitVec.setWidth_eq _⟩)
                (Nat.lt_succ_self nv) fun _ _ _ hsf => (hA1.subZext_ok _ _ _ hsf).1
            let Q_body : Post rs := fun r m_out =>
              ∃ m', (Eq m' ⋆ region p size) m_out ∧ Q_cur r m'
            let X_body : XPost := fun g cs xs m_out => (X_cur g cs xs ⋆ region p size) m_out
            have hrecomb : ∀ m' m_out M, (Eq m' ⋆ region p size) m_out →
                (Eq m_out ⋆ RfAt T hints s₀ (isZeroLeaf T.toIsa hints E tables) spNext
                  (pad ⋆ Rest)) M →
                (Eq m' ⋆ RfAt T hints s₀ (isZeroLeaf T.toIsa hints E tables) spCur Rest) M :=
              fun m' m_out M hsp hM => by
                rw [hzl] at hM ⊢
                simp only [RfAt, Bool.false_eq_true, ↓reduceIte, hcarve] at hM ⊢
                exact sep_cast (sep_eq_subst hsp hM) (by ac_rfl)
            have hRec_body : SlabRec T hints E tables s₀ Rf Q X spNext (pad ⋆ Rest)
                Q_body X_body :=
              { reclaimQ := fun r m_out ⟨m', hsp, hQ⟩ =>
                  let ⟨m_fn, hQfn, hmap⟩ := hRec.reclaimQ r m' hQ
                  ⟨m_fn, hQfn, fun M hM => hmap M (hrecomb m' m_out M hsp hM)⟩
                reclaimX := fun g cs xs m_out hX =>
                  let ⟨m', hX', hsp⟩ := sep_extract_eq2 hX
                  let ⟨m_fn, hXfn, hmap⟩ := hRec.reclaimX g cs xs m' hX'
                  ⟨m_fn, hXfn, fun M hM => hmap M (hrecomb m' m_out M hsp hM)⟩ }
            let done : Cont ts :=
              LabJ T host hints E tables fn s₀ ra n nX (Eq ro.mem ⋆ Rf)
                (Eq ro.mem ⋆
                  RfAt T hints s₀ (isZeroLeaf T.toIsa hints E tables) spNext (pad ⋆ Rest))
                Q X G nl nl
            have hdone : ∀ res m_out,
                (∃ m', (Eq m' ⋆ region p size) m_out ∧
                  wpRoInd ro Γ Ψ Q_cur X_cur (k₁ res) m') →
                done res m_out := by
              rintro res m_out ⟨m', hsp, hwpK⟩
              refine ⟨k + (mc ++ spOffFn rd ptrOff ++ cb).length, en, hlabExit, hen,
                fun sE σE hlive hparams hliveZ hparamsZ hIE => ?_⟩
              refine T.frameSpec.label_spec hlabExit ?_
              have hσE : σE.length = hints.nslots := hIE.1
              have hlt : ∀ q ∈ en.live, symArgScopeOk nv1 q.1 = true := fun q hq =>
                symArgScopeOk_mono (by omega)
                  ((by simpa [entryScopeOk, List.all_eq_true] using hsc :
                    ∀ q ∈ en.live, symArgScopeOk nv q.1 = true) q hq)
              have hA0 := buildEntryBaseZ_ok hbe hlive hliveZ hlt hσE
                (hA1.base (by omega) sE σE)
              have hA_k := bindBlockParamsZ_ok hbp hparams hparamsZ hσE hA0
              have hmdK : initSt.memDefs = .empty :=
                (bindBlockParamsZ_memDefs hbp).trans (buildEntryBaseZ_memDefs hbe)
              have hIK : Inv T hints s₀ ra n
                  (Eq ro.mem ⋆
                    RfAt T hints s₀ (isZeroLeaf T.toIsa hints E tables) spCur Rest)
                  m' sE σE (isZeroLeaf T.toIsa hints E tables) :=
                hIE.reframe (reframe_ro (fun M hM => hrecomb m' m_out M hsp hM))
              have hkPos : k + (mc ++ spOffFn rd ptrOff ++ cb).length + 1 =
                  k + (mc ++ spOffFn rd ptrOff ++ cb ++
                    [T.frame.label (lname fn nl)]).length := by
                simp [List.length_append]; omega
              refine run_congr hkPos.symm
                (ihk res (Tup.levels ts nv1) (nv1 + ts.length) nl1 ip1 initSt ft fwd fwdTgts
                  spCur Rest Q_cur X_cur ck nv' nl' ip' _ sE σE m' hlk hck
                  (FT_congr (by simp [List.length_append, ptrOff, relOff]; omega) hft)
                  (hFb.mono (by omega)) (hSc.mono (by omega)) hRec
                  (hD.weaken fun _ hq => List.mem_append_right _ hq) hA_k
                  (hmdK ▸ MemDefsOk.empty _ _ _) hIK hwpK)
            have hD_body : DOk T host hints E tables fn s₀ ra n nX (Eq ro.mem ⋆ Rf)
                (Eq ro.mem ⋆
                  RfAt T hints s₀ (isZeroLeaf T.toIsa hints E tables) spNext (pad ⋆ Rest))
                Q X .empty (⟨i64, p, nv⟩ :: G) [⟨ts, done, nl⟩] := by
              intro ts' J' ℓ hmem
              cases List.mem_singleton.mp hmem
              exact ⟨⟨_, by simpa [tgtLab, Trie.getD] using hlabExit⟩, G,
                fun _ hq => List.mem_cons_of_mem _ hq, rfl⟩
            have hSc_body : DScope (nl + 1) [⟨ts, done, nl⟩] := by
              intro ts' J' ℓ hmem; cases List.mem_singleton.mp hmem; exact Nat.lt_succ_self _
            have hFb_body : FwdBound (nl + 1) .empty .empty :=
              ⟨fun _ _ h => by simp [Trie.find?] at h, fun _ h => by simp [Trie.find?] at h⟩
            have hft_body : FT T host fn (some nl)
                (k + mc.length + (spOffFn rd ptrOff).length + cb.length) := by
              intro j hj; cases hj
              simpa [List.length_append, Nat.add_assoc] using hlabExit
            simp only [wpRoInd] at hwp
            have hwp_body := hwp.2 p bs haligned hbs hdisjRo m_all hm_all done hdone
            refine run_congr (by simp only [Nat.add_assoc, ptrOff, relOff])
              (ihb p nv done nl (nv + 1) (nl + 1) (ip + 1) stBody (some nl) .empty .empty
                spNext (pad ⋆ Rest) Q_body X_body cb nv1 nl1 ip1
                (k + mc.length + (spOffFn rd ptrOff).length) s2 σ1 m_all hlb
                (by simpa [List.length_append, Nat.add_assoc, ptrOff, relOff] using hcb)
                (by simpa [Nat.add_assoc] using hft_body)
                hFb_body hSc_body hRec_body hD_body hA_body (MemDefsOk.empty _ _ _)
                hI_body hwp_body)

private def isCcmpChainExpr : Expr VNat LNat rs → Bool
  | .let_ _ _ | .jnz _ _ _ => true
  | _ => false

private def isCcmpJnzExpr : Expr VNat LNat rs → Bool
  | .jnz _ _ _ => true
  | _ => false

private theorem ccmpChain_non_head {G : VCtx} {D : Ctx Cont LNat}
    {e₁ : Expr Val Cont rs} {e₂ : Expr VNat LNat rs}
    (hne : isCcmpChainExpr e₂ = false) :
    CcmpMotive T host hints E tables ro Γ Ψ fn s₀ ra n nX Rf Q X G D e₁ e₂ usesYmm :=
  fun nv nl ip st br targetJ ipEx ft fwd tgts spCur _ _ _ c nv' nl' ip' _ _ _ _ _ hl => by
    revert hl; cases e₂ <;> intro hl <;>
      first | exact Bool.noConfusion hne
            | (delta lowerCcmpChain lowerCcmpChain._f at hl; rega_absurd hl)

private theorem ccmpJnz_non_head {G : VCtx} {D : Ctx Cont LNat}
    {e₁ : Expr Val Cont rs} {e₂ : Expr VNat LNat rs}
    (hne : isCcmpJnzExpr e₂ = false) :
    CcmpJnzMotive T host hints E tables ro Γ Ψ fn s₀ ra n nX Rf Q X G D e₁ e₂ usesYmm :=
  fun nv nl ipJnz st br targetJ ipEx ft fwd tgts reqCx co _ _ _ a b spCur _ _ _ c nv' nl' ip'
      _ _ _ _ _ hl => by
    revert hl; cases e₂ <;> intro hl <;>
      first | exact Bool.noConfusion hne
            | (delta lowerCcmpJnz lowerCcmpJnz._f at hl; rega_absurd hl)

private theorem lowerExpr_roAddr_step (hy : Hyps T host hints E Γ s₀ n nX bound tables ro)
    {G : VCtx} {D : Ctx Cont LNat} {sym : Sym}
    {k₁ : Val i64 → Expr Val Cont rs} {k₂ : VNat i64 → Expr VNat LNat rs}
    (ih : ∀ x₁ x₂, Motive T host hints E tables ro Γ Ψ fn s₀ ra n nX Rf Q X
      (⟨i64, x₁, x₂⟩ :: G) D (k₁ x₁) (k₂ x₂) usesYmm) :
    Motive T host hints E tables ro Γ Ψ fn s₀ ra n nX Rf Q X G D
      (.roAddr sym k₁) (.roAddr sym k₂) usesYmm := by
  intro nv nl ip st ft fwd fwdTgts spCur Rest Q_cur X_cur c nv' nl' ip' k s σ m hl hc hft hFb hSc
    hRec hD hA hM hI hwp
  step_lowerExpr hl
  rega_peelO2 hp : stepPre T.toIsa hints ip st => mc st1 at hl
  rega_peelO2 hlr : lowerRoAddr T.toIsa hints nv st1 sym => co st2 at hl
  obtain ⟨ck, hlk, rfl⟩ := prepend_ok hl
  obtain ⟨hc1, hck⟩ := List.IsInfixAt.append hc
  obtain ⟨hmc, hco⟩ := List.IsInfixAt.append hc1
  simp only [wpRoInd] at hwp
  obtain ⟨p, hpAddr, hwk⟩ := hwp
  have hM1 : MemDefsOk G (roLoadMem ro.mem m) nv st1.memDefs := stepPre_memDefs hp ▸ hM
  refine stepPre_ok hy.spE hp hmc hA hI fun s1 σ1 hA1 hI1 => ?_
  obtain ⟨hdisj, hI1'⟩ := inv_ro_iff.mp hI1
  refine lowerRoAddr_ok hy.saved_cs (hy.roAddrOk sym p hpAddr) hlr hco hA1 hM1 hI1'
    fun s2 hA2 hM2 hI2 => ?_
  refine run_congr (by simp [Nat.add_assoc]) ((ih p nv) (nv + 1) nl (ip + 1) st2 ft
    fwd fwdTgts spCur Rest Q_cur X_cur ck nv' nl' ip' _ s2 σ1 m hlk hck
    (FT_congr (by simp [Nat.add_assoc]) hft)
    hFb hSc hRec (hD.weaken fun _ hp => List.mem_cons_of_mem _ hp) hA2 hM2
    (inv_ro_iff.mpr ⟨hdisj, hI2⟩) hwk)

private theorem lowerExpr_store_step (hy : Hyps T host hints E Γ s₀ n nX bound tables ro)
    {G : VCtx} {D : Ctx Cont LNat} {t : Ty}
    {v₁ : Arg Val t} {v₂ : Arg VNat t} {a₁ : Arg Val i64} {a₂ : Arg VNat i64}
    {k₁ : Expr Val Cont rs} {k₂ : Expr VNat LNat rs}
    (hv : ArgRel G t v₁ v₂) (ha : ArgRel G i64 a₁ a₂)
    (ih : Motive T host hints E tables ro Γ Ψ fn s₀ ra n nX Rf Q X G D k₁ k₂ usesYmm) :
    Motive T host hints E tables ro Γ Ψ fn s₀ ra n nX Rf Q X G D
      (.store v₁ a₁ k₁) (.store v₂ a₂ k₂) usesYmm := by
  intro nv nl ip st ft fwd fwdTgts spCur Rest Q_cur X_cur c nv' nl' ip' k s σ m hl hc hft hFb hSc
    hRec hD hA hM hI hwp
  step_lowerExpr hl
  rega_peelO2 hp : stepPre T.toIsa hints ip st => mc st1 at hl
  rega_peelO2 hls : lowerStore T.toIsa st1 (hints.variant.getD ip .default) t v₂ a₂ =>
    co st2 at hl
  obtain ⟨ck, hlk, rfl⟩ := prepend_ok hl
  obtain ⟨hc1, hck⟩ := List.IsInfixAt.append hc
  obtain ⟨hmc, hco⟩ := List.IsInfixAt.append hc1
  simp only [wpRoInd] at hwp
  have hM1 : MemDefsOk G (roLoadMem ro.mem m) nv st1.memDefs := stepPre_memDefs hp ▸ hM
  refine stepPre_ok hy.spE hp hmc hA hI fun s1 σ1 hA1 hI1 => ?_
  obtain ⟨hdisj, hI1'⟩ := inv_ro_iff.mp hI1
  have hdisjM : m.inter ro.mem = ∅ := Std.ExtHashMap.disjoint_symm hdisj
  have hokUnion : storeOk (roLoadMem ro.mem m) t a₁.val := by
    rw [roLoadMem_comm_of_disjoint hdisjM]
    exact storeOk_union_of_disjoint hdisjM hwp.1
  have hdisj' : ro.mem.inter (storeMem m t a₁.val v₁.val) = ∅ :=
    Std.ExtHashMap.disjoint_symm (storeMem_inter_eq_empty_of_disjoint hdisjM hwp.1)
  have hsmEq : storeMem (roLoadMem ro.mem m) t a₁.val v₁.val =
      roLoadMem ro.mem (storeMem m t a₁.val v₁.val) := by
    rw [roLoadMem_comm_of_disjoint hdisjM,
      ← storeMem_union_of_disjoint hdisjM hwp.1,
      roLoadMem_comm_of_disjoint (Std.ExtHashMap.disjoint_symm hdisj')]
  refine lowerStore_ok hy.spE hv ha hls hco hA1 hM1 hI1' hokUnion fun s2 hA2 hM2 hI2 => ?_
  rw [hsmEq] at hM2 hI2
  refine run_congr (by simp [Nat.add_assoc]) (ih nv nl (ip + 1) st2 ft fwd fwdTgts
    spCur Rest Q_cur X_cur ck nv' nl' ip' _ s2 σ1 _ hlk hck
    (FT_congr (by simp [Nat.add_assoc]) hft)
    hFb hSc hRec hD hA2 hM2 (inv_ro_iff.mpr ⟨hdisj', hI2⟩) hwp.2)

private theorem lowerExpr_exit_ok
    (hy : Hyps T host hints E Γ s₀ n nX bound tables ro)
    {G : VCtx} {D : Ctx Cont LNat} {f : Sym} {as : List Ty}
    {args₁ : Tup (Arg Val) as} {args₂ : Tup (Arg VNat) as}
    (hargs : TRel (ArgRel G) args₁ args₂) :
    Motive T host hints E tables ro Γ Ψ fn s₀ ra n nX Rf Q X G D
      (.exit f args₁) (.exit f args₂) usesYmm := by
  intro nv nl ip st ft fwd fwdTgts spCur Rest Q_cur X_cur c nv' nl' ip' k s σ m hl hc hft hFb
    hSc hRec hD hA _hM hI hwp
  step_lowerExpr hl
  rega_peelO2 hp : stepPre T.toIsa hints ip st => mc st1 at hl
  rega_peelO hal : T.toIsa.assignArgs as => argLocs at hl
  rega_peelErr hex at hl
  dsimp only [lowerTail] at hl
  rega_peelO htg : abiTargets T.toIsa args₂ argLocs => tgts at hl
  rega_peelO2 hsh : shuffle T.toIsa hints.nslots hints.saved st1 tgts
    (hints.deadFlags.getD ip false) => sc st2 at hl
  simp only [Except.ok.injEq, Prod.mk.injEq] at hl
  obtain ⟨rfl, -, -, -⟩ := hl
  simp only [List.append_assoc] at hc
  obtain ⟨hmc, hc2⟩ := List.IsInfixAt.append hc
  obtain ⟨hsc, hc3⟩ := List.IsInfixAt.append hc2
  simp only [wpRoInd] at hwp
  obtain ⟨m_fn, hXfn, hmap⟩ := hRec.reclaimX f as _ m hwp
  refine stepPre_ok hy.spE hp hmc hA hI fun s1 σ1 hA1 hI1 => ?_
  refine shuffle_ok hy.spE hsh hsc hA1 hI1 fun s2 σ2 hok hA2 hI2 => ?_
  exact exit_ok hy hargs hex hal htg (by simpa only [List.append_assoc] using hc3) hok hA2
    (by rw [← rfTop_ro_comm]; exact hI2.reframe (reframe_ro hmap)) hXfn

/-- Main theorem: `Wf.induct` correctness of `lowerExpr` (all fifteen `Expr` forms, SLRO +
indirect calls). -/
public theorem lowerExpr_correct {indBound : Nat}
    (hy : Hyps T host hints E Γ s₀ n nX bound tables ro)
    (hca : T.CodeAddrOk host ro)
    (hind : ∀ p as bs args m P X', E.hasCallInd = true → Ψ p as bs args m P X' →
      T.FnSpecGen host (some ro) (T.mach.ofBits p) (Ψ p as bs) indBound nX ∧
        effFrame T.toIsa hints E tables + T.frame.raBytes + indBound ≤ n)
    {G : VCtx} {D : Ctx Cont LNat}
    {e₁ : Expr Val Cont rs} {e₂ : Expr VNat LNat rs} (hwf : Wf G D e₁ e₂) :
    Motive T host hints E tables ro Γ Ψ fn s₀ ra n nX Rf Q X G D e₁ e₂ usesYmm := by
  refine (Wf.induct
    (motive := fun G D e₁ e₂ _ =>
      Motive T host hints E tables ro Γ Ψ fn s₀ ra n nX Rf Q X G D e₁ e₂ usesYmm ∧
      CcmpMotive T host hints E tables ro Γ Ψ fn s₀ ra n nX Rf Q X G D e₁ e₂ usesYmm ∧
      CcmpJnzMotive T host hints E tables ro Γ Ψ fn s₀ ra n nX Rf Q X G D e₁ e₂ usesYmm)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hwf).1
  · -- let_
    intro G D ts op₁ op₂ k₁ k₂ hop _ ih
    refine ⟨?_, ccmpMotive_let hy hop (fun xs₁ xs₂ => (ih xs₁ xs₂).2.2), ccmpJnz_non_head rfl⟩
    intro nv nl ip st ft fwd fwdTgts spCur Rest Q_cur X_cur c nv' nl' ip' k s σ m hl hc hft hFb
      hSc hRec hD hA hM hI hwp
    step_lowerExpr hl
    rega_peelO2 hp : stepPre T.toIsa hints ip st => mc st1 at hl
    rega_peelO2 hlop : lowerOp T.toIsa hints nv ip st1 op₂
      (deferJnzNext T.toIsa hints fn nv nl ip st1 op₂ (k₂ (Tup.levels ts nv)) ||
        deferLeaNext T.toIsa hints nv ip st1 op₂ (k₂ (Tup.levels ts nv)) ||
        deferExtraNext T.toIsa hints fn nv nl ip st1 op₂ (k₂ (Tup.levels ts nv)))
      (hints.mulHiIps.getD ip false) => co st2 at hl
    obtain ⟨ck, hlk, rfl⟩ := prepend_ok hl
    obtain ⟨hc1, hck⟩ := List.IsInfixAt.append hc
    obtain ⟨hmc, hco⟩ := List.IsInfixAt.append hc1
    simp only [wpRoInd] at hwp
    have hM1 : MemDefsOk G (roLoadMem ro.mem m) nv st1.memDefs := stepPre_memDefs hp ▸ hM
    refine stepPre_ok hy.spE hp hmc hA hI fun s1 σ1 hA1 hI1 => ?_
    obtain ⟨hdisj, hI1'⟩ := inv_ro_iff.mp hI1
    refine lowerOp_ok hy.spE hy.saved_cs hop hlop hco hA1 hM1 hI1' hwp
      fun rvs s2 hP hA2 hM2 hI2 => ?_
    refine run_congr (by simp [Nat.add_assoc])
      ((ih rvs (Tup.levels ts nv)).1 (nv + ts.length) nl
      (ip + 1) st2 ft fwd fwdTgts spCur Rest Q_cur X_cur ck nv' nl' ip' _ s2 σ1 m hlk hck
      (FT_congr (by simp [Nat.add_assoc]) hft) hFb hSc hRec
      (hD.weaken fun _ hp => List.mem_append_right _ hp) hA2 hM2
      (inv_ro_iff.mpr ⟨hdisj, hI2⟩) hP)
  · -- roAddr
    intro G D sym k₁ k₂ _ ih
    exact ⟨lowerExpr_roAddr_step hy (fun x₁ x₂ => (ih x₁ x₂).1),
      ccmpChain_non_head rfl, ccmpJnz_non_head rfl⟩
  · -- fnAddr
    intro G D sym k₁ k₂ _ ih
    exact ⟨lowerExpr_fnAddr_step hy hca (fun x₁ x₂ => (ih x₁ x₂).1),
      ccmpChain_non_head rfl, ccmpJnz_non_head rfl⟩
  · -- load
    intro G D t a₁ a₂ k₁ k₂ ha _ ih
    refine ⟨?_, ccmpChain_non_head rfl, ccmpJnz_non_head rfl⟩
    intro nv nl ip st ft fwd fwdTgts spCur Rest Q_cur X_cur c nv' nl' ip' k s σ m hl hc hft hFb
      hSc hRec hD hA hM hI hwp
    step_lowerExpr hl
    rega_peelO2 hp : stepPre T.toIsa hints ip st => mc st1 at hl
    rega_peelO2 hll : lowerLoad T.toIsa hints nv ip st1 t a₂
      (loadSextNext T.toIsa hints nv ip st1 t a₂ (k₂ nv)) => co st2 at hl
    obtain ⟨ck, hlk, rfl⟩ := prepend_ok hl
    obtain ⟨hc1, hck⟩ := List.IsInfixAt.append hc
    obtain ⟨hmc, hco⟩ := List.IsInfixAt.append hc1
    simp only [wpRoInd] at hwp
    obtain ⟨v, hv, hwk⟩ := hwp
    have hM1 : MemDefsOk G (roLoadMem ro.mem m) nv st1.memDefs := stepPre_memDefs hp ▸ hM
    refine stepPre_ok hy.spE hp hmc hA hI fun s1 σ1 hA1 hI1 => ?_
    obtain ⟨hdisj, hI1'⟩ := inv_ro_iff.mp hI1
    refine lowerLoad_ok hy.spE hy.saved_cs ha hll hco hA1 hM1 hI1' hv fun s2 hA2 hM2 hI2 => ?_
    refine run_congr (by simp [Nat.add_assoc]) ((ih v nv).1 (nv + 1) nl (ip + 1) st2 ft
      fwd fwdTgts spCur Rest Q_cur X_cur ck nv' nl' ip' _ s2 σ1 m hlk hck
      (FT_congr (by simp [Nat.add_assoc]) hft)
      hFb hSc hRec (hD.weaken fun _ hp => List.mem_cons_of_mem _ hp) hA2 hM2
      (inv_ro_iff.mpr ⟨hdisj, hI2⟩) hwk)
  · -- store
    intro G D t v₁ v₂ a₁ a₂ k₁ k₂ hv ha _ ih
    exact ⟨lowerExpr_store_step hy hv ha ih.1, ccmpChain_non_head rfl, ccmpJnz_non_head rfl⟩
  · -- call
    intro G D f as bs _ args₁ args₂ k₁ k₂ hargs _ ih
    refine ⟨?_, ccmpChain_non_head rfl, ccmpJnz_non_head rfl⟩
    intro nv nl ip st ft fwd fwdTgts spCur Rest Q_cur X_cur c nv' nl' ip' k s σ m hl hc hft hFb
      hSc hRec hD hA _hM hI hwp
    step_lowerExpr hl
    rega_peelO2 hp : stepPre T.toIsa hints ip st => mc st1 at hl
    rega_peelErr hcal at hl
    cases hal : T.toIsa.assignArgs as with
    | none =>
      rw [hal] at hl; cases hrl : T.toIsa.assignRets bs <;> (rw [hrl] at hl; rega_absurd hl)
    | some argLocs =>
      cases hrl : T.toIsa.assignRets bs with
      | none => rw [hal, hrl] at hl; rega_absurd hl
      | some retLocs =>
        rw [hal, hrl] at hl; dsimp only at hl
        rega_peelO htg : abiTargets T.toIsa args₂ argLocs => tgts at hl
        rega_peelO2 hsh : shuffle T.toIsa hints.nslots hints.saved st1 tgts
          (hints.deadFlags.getD ip false) => sc st2 at hl
        rega_peelO hb : bindAbiParams T.toIsa retLocs nv
          (afterCallState T.toIsa hints.saved st2) => st4 at hl
        obtain ⟨ck, hlk, rfl⟩ := prepend_ok hl
        obtain ⟨hc1, hck⟩ := List.IsInfixAt.append hc
        simp only [List.append_assoc] at hc1
        obtain ⟨hmc, hc2⟩ := List.IsInfixAt.append hc1
        obtain ⟨hsc, hcc⟩ := List.IsInfixAt.append hc2
        simp only [wpRoInd] at hwp
        obtain ⟨P, X', hspec, hk, hX⟩ := hwp
        have hzl : isZeroLeaf T.toIsa hints E tables = false := by
          have hmemE : (f, as, bs) ∈ E.callees := by
            simp only [calleeAllowed, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
              listTyEq_iff] at hcal
            obtain ⟨⟨g, gas, gbs⟩, hmem, ⟨rfl, rfl⟩, rfl⟩ := hcal
            exact hmem
          cases hcE : E.callees with
          | nil => simp [hcE] at hmemE
          | cons _ _ => simp [isZeroLeaf, hcE]
        have hmd4 : st4.memDefs = .empty := bindAbiParams_memDefs hb
        refine stepPre_ok hy.spE hp hmc hA hI fun s1 σ1 hA1 hI1 => ?_
        refine shuffle_ok hy.spE hsh hsc hA1 hI1 fun s2 σ2 hok hA2 hI2 => ?_
        refine call_ok hy hargs hcal hal hrl htg hb
          (by simpa only [List.append_assoc] using hcc) hok hA2 hI2 hspec
          (fun g cs xs m' hX' => by
            have h := hRec.reclaimX g cs xs m' (hX g cs xs m' hX')
            simpa [RfTop, hzl] using h)
          fun rets m' s3 σ3 hP hA3 hI3 => ?_
        refine run_congr (by simp; omega) ((ih rets (Tup.levels bs nv)).1 (nv + bs.length)
          nl (ip + 1) st4 ft fwd fwdTgts spCur Rest Q_cur X_cur ck nv' nl' ip' _ s3 σ3 m'
          hlk hck (FT_congr (by simp; omega) hft) hFb hSc hRec
          (hD.weaken fun _ hp => List.mem_append_right _ hp) hA3
          (hmd4 ▸ MemDefsOk.empty _ _ _) hI3 (hk rets m' hP))
  · -- callTable
    intro G D tbl as bs idx₁ idx₂ args₁ args₂ k₁ k₂ hidx hargs _ ih
    exact ⟨lowerExpr_callTable_ok hy hidx hargs (fun xs₁ xs₂ => (ih xs₁ xs₂).1),
      ccmpChain_non_head rfl, ccmpJnz_non_head rfl⟩
  · -- callInd
    intro G D as bs fn₁ fn₂ args₁ args₂ k₁ k₂ hfn hargs _ ih
    exact ⟨lowerExpr_callInd_ok hy hind hfn hargs (fun xs₁ xs₂ => (ih xs₁ xs₂).1),
      ccmpChain_non_head rfl, ccmpJnz_non_head rfl⟩
  · -- stackalloc
    intro G D size align ts b₁ b₂ k₁ k₂ _ _ ihb ihk
    exact ⟨lowerExpr_stackalloc_ok hy (fun p x d₁ d₂ => (ihb p x d₁ d₂).1)
        (fun xs₁ xs₂ => (ihk xs₁ xs₂).1),
      ccmpChain_non_head rfl, ccmpJnz_non_head rfl⟩
  · -- jnz
    intro G D c₁ c₂ t₁ t₂ e₁ e₂ hcr ht he iht ihe
    refine ⟨?_,
      ccmpMotive_jnz hy hcr ht he ⟨iht.1, iht.2.1⟩ ⟨ihe.1, ihe.2.1⟩,
      ccmpJnzMotive_jnz hy hcr ht he ⟨iht.1, iht.2.1⟩ ⟨ihe.1, ihe.2.1⟩⟩
    intro nv nl ip st ft fwd fwdTgts spCur Rest Q_cur X_cur c nv' nl' ip' k s σ m hl hc hft hFb
      hSc hRec hD hA hM hI hwp
    cases hcr with
    | imm b =>
      step_lowerExpr hl
      rega_peelO2 hp : stepPre T.toIsa hints ip st => mc st1 at hl
      obtain ⟨cb, hlb, rfl⟩ := prepend_ok hl
      obtain ⟨hmc, hcb⟩ := List.IsInfixAt.append hc
      simp only [wpRoInd, Arg.val] at hwp
      have hM1 : MemDefsOk G (roLoadMem ro.mem m) nv st1.memDefs := stepPre_memDefs hp ▸ hM
      refine stepPre_ok hy.spE hp hmc hA hI fun s1 σ1 hA1 hI1 => ?_
      have hft' : FT T host fn ft (k + mc.length + cb.length) :=
        FT_congr (by simp [Nat.add_assoc]) hft
      cases b
      · simp only [Bool.false_eq_true, ite_false] at hlb
        exact ihe.1 nv nl (ip + 1) st1 ft fwd fwdTgts spCur Rest Q_cur X_cur cb nv' nl' ip' _ s1
          σ1 m hlb hcb hft' hFb hSc hRec hD hA1 hM1 hI1 (hwp.2 rfl)
      · simp only [ite_true] at hlb
        exact iht.1 nv nl (ip + 1) st1 ft fwd fwdTgts spCur Rest Q_cur X_cur cb nv' nl' ip' _ s1
          σ1 m hlb hcb hft' hFb hSc hRec hD hA1 hM1 hI1 (hwp.1 rfl)
    | @var cv cx hmem =>
      step_lowerExpr hl
      rega_peelO2 hp : stepPre T.toIsa hints ip st => mc st1 at hl
      rega_peelO hfc : findJnzCond T.toIsa hints.nslots st1 cx => cond at hl
      cases hstC : ccmpStart? T.toIsa hints nv nl ip st1 cond t₂ e₂ with
      | some q =>
        rcases q with ⟨c0, st0, br0, targetJ, wantTrue, ipRest, ipEx0⟩
        rw [hstC] at hl; dsimp only at hl
        obtain ⟨cR, hr, rfl⟩ := prepend_ok hl
        rw [List.append_assoc] at hc hft
        obtain ⟨hmc, hcR⟩ := List.IsInfixAt.append hc
        simp only [wpRoInd, Arg.val] at hwp
        have hM1 : MemDefsOk G (roLoadMem ro.mem m) nv st1.memDefs := stepPre_memDefs hp ▸ hM
        refine stepPre_ok hy.spE hp hmc hA hI fun s1 σ1 hA1 hI1 => ?_
        exact ccmpStart_ok hy ht he iht.2.1 ihe.2.1 hmem hfc hstC hr hcR
          (FT_congr (by simp [List.length_append, Nat.add_assoc]) hft) hFb hSc hRec hD hA1 hM1
          hI1 hwp
      | none =>
        rw [hstC] at hl; dsimp only at hl
        cases hs : jnzSetup T.toIsa hints fn nl
            (jnzIpT nv nl ip t₂ e₂) (ip + 1) st1 t₂ e₂ ft cond fwd with
        | none => rw [hs] at hl; rega_absurd hl
        | some q =>
          rcases q with ⟨inv, tgt, br, stBr⟩
          rw [hs] at hl; dsimp only at hl
          let ft1 := if inv then tgt.elim ft (fun j => some (tgtLab fwd j))
                     else tgt.elim none (fun _ => ft)
          let ft2 := if inv then tgt.elim none (fun _ => ft)
                     else tgt.elim ft (fun j => some (tgtLab fwd j))
          replace hl : (match lowerExpr T.toIsa hints E fn e₂ nv (nl + 1) (ip + 1) stBr
                ft1 fwd fwdTgts tables usesYmm spCur with
              | Except.error err => Except.error err
              | Except.ok (ce, nv1, nl1, ip1) =>
                match lowerExpr T.toIsa hints E fn t₂ nv1 nl1 ip1 stBr
                    ft2 fwd fwdTgts tables usesYmm spCur with
                | Except.error err => Except.error err
                | Except.ok (ct, nv2, nl2, ip2) =>
                  prepend mc
                    (if inv then finishJnzBranch T.toIsa fn nl tgt e₂ br ct ce nv2 nl2 ip2
                     else finishJnzBranch T.toIsa fn nl tgt t₂ br ce ct nv2 nl2 ip2)) =
              Except.ok (c, nv', nl', ip') := by
            dsimp only [ft1, ft2]; revert hl
            cases inv <;> cases tgt <;> (
              dsimp only [Option.elim]; intro hl
              rcases h1 : lowerExpr T.toIsa hints E fn e₂ nv (nl + 1) (ip + 1) stBr _
                fwd fwdTgts tables usesYmm spCur with _ | ⟨_, _, _, _⟩ <;> rw [h1] at hl
              · rega_absurd hl
              dsimp only at hl ⊢
              rcases h2 : lowerExpr T.toIsa hints E fn t₂ _ _ _ stBr _
                fwd fwdTgts tables usesYmm spCur with _ | ⟨_, _, _, _⟩ <;> rw [h2] at hl
              · rega_absurd hl
              dsimp only at hl ⊢; exact hl)
          rega_peelOk4 hle : lowerExpr T.toIsa hints E fn e₂ nv (nl + 1) (ip + 1) stBr
            ft1 fwd fwdTgts tables usesYmm spCur => ce nv1 nl1 ip1 at hl
          rega_peelOk4 hlt : lowerExpr T.toIsa hints E fn t₂ nv1 nl1 ip1 stBr
            ft2 fwd fwdTgts tables usesYmm spCur => ct nv2 nl2 ip2 at hl
          obtain ⟨cf, hfin, rfl⟩ := prepend_ok hl
          obtain ⟨hmc, hcf⟩ := List.IsInfixAt.append hc
          simp only [wpRoInd, Arg.val] at hwp
          have hleE := lowerExpr_nv_le hle
          have hnv1 : nv ≤ nv1 := hleE.1
          have hnl1 : nl + 1 ≤ nl1 := hleE.2
          have hFb1 : FwdBound (nl + 1) fwd fwdTgts := hFb.mono (Nat.le_succ _)
          have hSc1 : DScope (nl + 1) D := hSc.mono (Nat.le_succ _)
          have hFb2 : FwdBound nl1 fwd fwdTgts := hFb.mono (by omega)
          have hSc2 : DScope nl1 D := hSc.mono (by omega)
          have hMBr : MemDefsOk G (roLoadMem ro.mem m) nv stBr.memDefs :=
            ((jnzSetup_memDefs hs).trans (stepPre_memDefs hp)) ▸ hM
          have hMBr1 : MemDefsOk G (roLoadMem ro.mem m) nv1 stBr.memDefs :=
            hMBr.grow hnv1 (fun _ h => Or.inl h) (fun _ h => h)
          have hM1 : MemDefsOk G (roLoadMem ro.mem m) nv st1.memDefs :=
            stepPre_memDefs hp ▸ hM
          refine stepPre_ok hy.spE hp hmc hA hI fun s1 σ1 hA1 hI1 => ?_
          obtain ⟨hdisj, hI1'⟩ := inv_ro_iff.mp hI1
          cases tgt with
          | none =>
            have hcf' := hcf
            cases inv with
            | false =>
              simp only [ft1, ft2, Option.elim, Bool.false_eq_true, ite_false] at hle hlt hfin
              obtain ⟨hcfe, rfl, rfl, rfl⟩ := finishJnzBranch_none hfin
              rw [hcfe] at hcf' hft
              obtain ⟨hbr, h2⟩ := List.IsInfixAt.append hcf'
              obtain ⟨hce, h3⟩ := List.IsInfixAt.append h2
              obtain ⟨hlab, hct⟩ := List.IsInfixAt.cons h3
              refine branch_ok hy hmem hA1 hI1' hM1 hfc hbr hlab hs
                fun s' hA' hI' => ⟨fun htk => ?_, fun hnt => ?_⟩
              · refine T.frameSpec.label_spec hlab ?_
                exact iht.1 nv1 nl1 ip1 stBr ft fwd fwdTgts spCur Rest Q_cur X_cur ct _ _ _ _
                  s' σ1 m hlt hct (FT_congr (by simp; omega) hft) hFb2 hSc2 hRec hD
                  (hA'.mono_nv hnv1) hMBr1 (inv_ro_iff.mpr ⟨hdisj, hI'⟩)
                  (hwp.1 (by simpa using htk))
              · exact ihe.1 nv (nl + 1) (ip + 1) stBr none fwd fwdTgts spCur Rest Q_cur X_cur
                  ce nv1 nl1 ip1 _ s' σ1 m hle hce (FT_none _) hFb1 hSc1 hRec hD hA' hMBr
                  (inv_ro_iff.mpr ⟨hdisj, hI'⟩) (hwp.2 (by simpa using hnt))
            | true =>
              simp only [ft1, ft2, Option.elim, ite_true] at hle hlt hfin
              obtain ⟨hcfe, rfl, rfl, rfl⟩ := finishJnzBranch_none hfin
              rw [hcfe] at hcf' hft
              obtain ⟨hbr, h2⟩ := List.IsInfixAt.append hcf'
              obtain ⟨hct, h3⟩ := List.IsInfixAt.append h2
              obtain ⟨hlab, hce⟩ := List.IsInfixAt.cons h3
              refine branch_ok hy hmem hA1 hI1' hM1 hfc hbr hlab hs
                fun s' hA' hI' => ⟨fun htk => ?_, fun hnt => ?_⟩
              · refine T.frameSpec.label_spec hlab ?_
                exact ihe.1 nv (nl + 1) (ip + 1) stBr ft fwd fwdTgts spCur Rest Q_cur X_cur ce
                  nv1 nl1 ip1 _ s' σ1 m hle hce (FT_congr (by simp; omega) hft) hFb1 hSc1 hRec
                  hD hA' hMBr (inv_ro_iff.mpr ⟨hdisj, hI'⟩) (hwp.2 (by simpa using htk))
              · exact iht.1 nv1 nl1 ip1 stBr none fwd fwdTgts spCur Rest Q_cur X_cur ct _ _ _ _
                  s' σ1 m hlt hct (FT_none _) hFb2 hSc2 hRec hD (hA'.mono_nv hnv1) hMBr1
                  (inv_ro_iff.mpr ⟨hdisj, hI'⟩) (hwp.1 (by simpa using hnt))
          | some j =>
            have hth := jnzSetup_thread hs
            cases inv with
            | false =>
              simp only [ft1, ft2, Option.elim, Bool.false_eq_true, ite_false] at hle hlt hfin
              obtain ⟨rfl, rfl, rfl, rfl⟩ := finishJnzBranch_some hfin
              obtain ⟨hbr, hce⟩ := List.IsInfixAt.append hcf
              obtain ⟨kj, hlab, hrun⟩ := thread_ok (Q_cur := Q_cur) (X_cur := X_cur) hy ht hD
                (hth.1 rfl)
              refine branch_ok hy hmem hA1 hI1' hM1 hfc hbr hlab hs
                fun s' hA' hI' => ⟨fun htk => ?_, fun hnt => ?_⟩
              · exact hrun (hwp.1 (by simpa using htk)) nv s' σ1 hA'
                  (inv_ro_iff.mpr ⟨hdisj, hI'⟩)
              · exact ihe.1 nv (nl + 1) (ip + 1) stBr ft fwd fwdTgts spCur Rest Q_cur X_cur ce
                  nv1 nl1 ip1 _ s' σ1 m hle hce (FT_congr (by simp [Nat.add_assoc]) hft) hFb1
                  hSc1 hRec hD hA' hMBr (inv_ro_iff.mpr ⟨hdisj, hI'⟩)
                  (hwp.2 (by simpa using hnt))
            | true =>
              simp only [ft1, ft2, Option.elim, ite_true] at hle hlt hfin
              obtain ⟨rfl, rfl, rfl, rfl⟩ := finishJnzBranch_some hfin
              obtain ⟨hbr, hct⟩ := List.IsInfixAt.append hcf
              obtain ⟨kj, hlab, hrun⟩ := thread_ok (Q_cur := Q_cur) (X_cur := X_cur) hy he hD
                (hth.2 rfl)
              refine branch_ok hy hmem hA1 hI1' hM1 hfc hbr hlab hs
                fun s' hA' hI' => ⟨fun htk => ?_, fun hnt => ?_⟩
              · exact hrun (hwp.2 (by simpa using htk)) nv s' σ1 hA'
                  (inv_ro_iff.mpr ⟨hdisj, hI'⟩)
              · exact iht.1 nv1 nl1 ip1 stBr ft fwd fwdTgts spCur Rest Q_cur X_cur ct _ _ _ _
                  s' σ1 m hlt hct (FT_congr (by simp [Nat.add_assoc]) hft) hFb2 hSc2 hRec hD
                  (hA'.mono_nv hnv1) hMBr1 (inv_ro_iff.mpr ⟨hdisj, hI'⟩)
                  (hwp.1 (by simpa using hnt))
  · -- jump
    intro G D ts j₁ j₂ args₁ args₂ hj hargs
    refine ⟨?_, ccmpChain_non_head rfl, ccmpJnz_non_head rfl⟩
    intro nv nl ip st ft fwd fwdTgts spCur Rest Q_cur X_cur c nv' nl' ip' k s σ m hl hc hft hFb
      hSc _hRec hD hA _hM hI hwp
    step_lowerExpr hl
    rega_peelO2 hp : stepPre T.toIsa hints ip st => mc st1 at hl
    rega_peelO hen : hints.entry.find? j₂ => en at hl
    rega_peelO hjt : jumpTargets T.toIsa args₂ en.ploc => argTgts at hl
    rega_peelErr hlocs at hl
    replace hlocs := List.all_eq_true.mp hlocs
    rega_peelO2 hsh : shuffle T.toIsa hints.nslots hints.saved st1 (en.live ++ argTgts)
      (hints.deadFlags.getD ip false) => sc st2 at hl
    rega_peelErr hez' at hl
    simp only [Except.ok.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, -, -, -⟩ := hl
    obtain ⟨⟨kℓ, hlabℓ⟩, G', hGs, hJeq⟩ := hD ts j₁ j₂ hj
    subst hJeq
    simp only [wpRoInd] at hwp
    simp only [List.append_assoc] at hc hft
    obtain ⟨hmc, hc2⟩ := List.IsInfixAt.append hc
    obtain ⟨hsc, hc3⟩ := List.IsInfixAt.append hc2
    refine stepPre_ok hy.spE hp hmc hA hI fun s1 σ1 hA1 hI1 => ?_
    refine shuffle_ok hy.spE hsh hsc hA1 hI1 fun s2 σ2 hok hA2 hI2 => ?_
    obtain ⟨hlZ, hpZ⟩ := entryZOk_ok hA2 hargs hjt hez'
    by_cases hfj : (ft == some (tgtLab fwd j₂)) = true
    · simp only [hfj, ite_true, List.append_nil] at hft hc3
      have hl0 := hft (tgtLab fwd j₂) (by simpa using hfj)
      exact enter_labJ hy hGs hargs hen hjt hok hlZ hpZ hI2
        (by simpa [Nat.add_assoc] using hl0) hwp
    · simp only [hfj, Bool.false_eq_true, ite_false] at hc3
      refine T.gprSpec.jmp_spec hc3 (labelAddr_of_unique hy.unique hlabℓ)
        fun s3 hfr hm => ?_
      have hjlLive : ∀ p ∈ en.live, ∀ r, p.2 = .gpr r → r ∉ T.frame.scratch :=
        fun p hp r hr => (jumpLocOk_spec (hlocs p (List.mem_append_left _ hp))).1 r hr
      have hjlArg : ∀ p ∈ argTgts, ∀ r, p.2 = .gpr r → r ∉ T.frame.scratch :=
        fun p hp r hr => (jumpLocOk_spec (hlocs p (List.mem_append_right _ hp))).1 r hr
      refine enter_labJ hy hGs hargs hen hjt (fun p hp => ?_)
        (LiveZOk.frame hfr (fun _ => Or.inr trivial) hjlLive hlZ)
        (paramsZOk_frame_jump hfr hjt hjlArg hpZ)
        (hI2.keep hm (keep_of_frame_scratch hfr))
        hlabℓ hwp
      have hjl := jumpLocOk_spec (hlocs p hp)
      exact LocOk.frame hfr (hok p hp) hjl.1 (fun _ _ => List.not_mem_nil)
        (fun _ _ => FlagMask.disjoint_none _)
  · -- ret
    intro G D vs₁ vs₂ hvs
    refine ⟨?_, ccmpChain_non_head rfl, ccmpJnz_non_head rfl⟩
    intro nv nl ip st ft fwd fwdTgts spCur Rest Q_cur X_cur c nv' nl' ip' k s σ m hl hc hft hFb
      hSc hRec hD hA _hM hI hwp
    step_lowerExpr hl
    rega_peelO2 hp : stepPre T.toIsa hints ip st => mc st1 at hl
    rega_peelO hrl : T.toIsa.assignRets rs => retLocs at hl
    dsimp only [lowerTail] at hl
    rega_peelO htg : abiTargets T.toIsa vs₂ retLocs => tgts at hl
    rega_peelO2 hsh : shuffle T.toIsa hints.nslots hints.saved st1 tgts
      (hints.deadFlags.getD ip false) => sc st2 at hl
    simp only [Except.ok.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, -, -, -⟩ := hl
    simp only [List.append_assoc] at hc
    obtain ⟨hmc, hc2⟩ := List.IsInfixAt.append hc
    obtain ⟨hsc, hc3⟩ := List.IsInfixAt.append hc2
    simp only [wpRoInd] at hwp
    obtain ⟨m_fn, hQfn, hmap⟩ := hRec.reclaimQ _ m hwp
    refine stepPre_ok hy.spE hp hmc hA hI fun s1 σ1 hA1 hI1 => ?_
    refine shuffle_ok hy.spE hsh hsc hA1 hI1 fun s2 σ2 hok hA2 hI2 => ?_
    exact ret_ok hy hvs hrl htg (by simpa only [List.append_assoc] using hc3) hok hA2
      (by rw [← rfTop_ro_comm]; exact hI2.reframe (reframe_ro hmap)) hQfn
  · -- exit
    intro G D f as args₁ args₂ hargs
    exact ⟨lowerExpr_exit_ok hy hargs, ccmpChain_non_head rfl, ccmpJnz_non_head rfl⟩
  · -- hlt
    intro G D
    refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hwp =>
        absurd hwp (by simp [wpRoInd]),
      ccmpChain_non_head rfl, ccmpJnz_non_head rfl⟩
  · -- group
    intro G D sig b₁ b₂ k₁ k₂ hb _ ihb ihk
    exact ⟨lowerExpr_group_ok hy hb (fun ls₁ ls₂ {ts} i xs₁ xs₂ => (ihb ls₁ ls₂ i xs₁ xs₂).1)
        (fun ls₁ ls₂ => (ihk ls₁ ls₂).1),
      ccmpChain_non_head rfl, ccmpJnz_non_head rfl⟩

end Main

/-! ## Function-level correctness -/

/-- **Master generalized function-level theorem (core pointwise indirect-call premise):**
supports `.roAddr`, `.fnAddr`, `.callTable`, `.callInd`, and `.stackalloc` over `wpRoInd` and
`Target.FnSpecGen`. -/
private theorem lowerFn_gen_correct_core (T : Target) (host : T.mach.Host) (hints : T.toIsa.Hints)
    (E : Ext) (tables : List CallTable) (ro : RoState) (f : Fn) (Γ : Env) (Ψ : CodeSpecEnv)
    (n nX indBound : Nat) (bound : Sym → Nat) {code : List T.Directive} {k₀ : Nat}
    (hwf : f.Wf) (hl : lowerFn T.toIsa hints E f tables = .ok code)
    (hc : code.IsInfixAt (T.mach.prog host) k₀) (hu : T.LabelsUnique host)
    (hfr : effFrame T.toIsa hints E tables ≤ n) (hn : n + T.frame.raBytes ≤ 2 ^ 64)
    (hcal : ∀ g as bs, (g, as, bs) ∈ E.callees →
      T.FnSpecRo host ro g (Γ g as bs) (bound g) nX ∧
        effFrame T.toIsa hints E tables + T.frame.raBytes + bound g ≤ n)
    (hex : ∀ g, g ∈ E.exits → T.Defined host g ∧ nX ≤ n)
    (htables : T.TablesOk host tables) (hro : T.RoAddrOk host ro)
    (hca : T.CodeAddrOk host ro)
    (hind : ∀ p as bs args m P X', E.hasCallInd = true → Ψ p as bs args m P X' →
      T.FnSpecGen host (some ro) (T.mach.ofBits p) (Ψ p as bs) indBound nX ∧
        effFrame T.toIsa hints E tables + T.frame.raBytes + indBound ≤ n) :
    T.FnSpecGen host (some ro) (T.mach.labelAddr host f.name)
      (Func.specRoInd ro Γ Ψ f.body) n nX := by
  delta lowerFn at hl
  rega_peelErr hsv at hl
  simp only [Bool.and_eq_true, List.all_eq_true] at hsv
  cases hal : T.toIsa.assignArgs f.as with
  | none =>
    rw [hal] at hl; cases hrl : T.toIsa.assignRets f.rs <;> (rw [hrl] at hl; rega_absurd hl)
  | some argLocs =>
    cases hrl : T.toIsa.assignRets f.rs with
    | none => rw [hal, hrl] at hl; rega_absurd hl
    | some retLocs =>
      rw [hal, hrl] at hl; dsimp only at hl
      rega_peelO hb : bindAbiParams T.toIsa argLocs 0
        { regs := [], slots := .empty, defs := .empty, vecWidths := .empty } => st0 at hl
      rega_peelOk4 hle : lowerExpr T.toIsa hints E f.name
        (f.body VNat LNat (Tup.levels f.as 0)) f.as.length 0 0 st0 none .empty .empty tables
        (fnUsesYmm hints f) => c nv' nl' ip' at hl
      simp only [Except.ok.injEq] at hl
      subst hl
      intro args m Q X hspec s ra R hargs hra hspE hmem
      have hy : Hyps T host hints E Γ s n nX bound tables ro :=
        { unique := hu, spE := hspE, frame_le := hfr, frame_bound := by omega,
          stack_bound := hn,
          saved_cs := fun r hr => by simpa using hsv.2 r hr,
          saved_nodup := listNodup_nodup hsv.1,
          callees := hcal, exits := hex, tablesOk := htables, roAddrOk := hro }
      have hmd0 : st0.memDefs = .empty := bindAbiParams_memDefs hb
      obtain ⟨hlab, hrest⟩ := List.IsInfixAt.cons hc
      rw [labelAddr_of_unique hu hlab]
      refine T.frameSpec.label_spec hlab ?_
      obtain ⟨hpro, hbody⟩ := List.IsInfixAt.append hrest
      refine fn_entry_ok hy hargs hra hmem hal hb hpro fun s' σ hA hI => ?_
      let Rest0 : Mem 64 → Prop :=
        if isZeroLeaf T.toIsa hints E tables then R else SlabPad T hints s ⋆ R
      have hRfEq : RfAt T hints s (isZeroLeaf T.toIsa hints E tables) 0 Rest0 =
          RfTop T hints s (isZeroLeaf T.toIsa hints E tables) R := by
        cases hzl : isZeroLeaf T.toIsa hints E tables with
        | true => simp [Rest0, RfAt, RfTop, hzl]
        | false =>
          have hF : frame T hints + T.frame.raBytes ≤ 2 ^ 64 := by
            have := hy.frame_bound
            simp only [effFrame, hzl, Bool.false_eq_true, ↓reduceIte] at this; exact this
          have h8t : 8 * hints.totalSlots ≤ frame T hints :=
            T.frameSpec.slots_le_frameSize _
          have hfl : hints.frameLocalSlots ≤ hints.totalSlots := Nat.le_add_right _ _
          simp only [Rest0, RfAt, RfTop, hzl, Bool.false_eq_true, ↓reduceIte,
            slabRegion_eq_freeSlab_pad (T := T) (hints := hints) (s₀ := s) (by omega)]
          ac_rfl
      have hRfRoEq :
          (Eq ro.mem ⋆ RfAt T hints s (isZeroLeaf T.toIsa hints E tables) 0 Rest0) =
          RfTop T hints s (isZeroLeaf T.toIsa hints E tables) (Eq ro.mem ⋆ R) := by
        rw [hRfEq, rfTop_ro_comm]
      have hRec0 : SlabRec T hints E tables s R Q X 0 Rest0 Q X :=
        { reclaimQ := fun _ m_out hQ => ⟨m_out, hQ, fun _ hM => hRfEq ▸ hM⟩
          reclaimX := fun _ _ _ m_out hX => ⟨m_out, hX, fun _ hM => hRfEq ▸ hM⟩ }
      exact lowerExpr_correct (usesYmm := fnUsesYmm hints f)
        (fn := f.name) (Q := Q) (X := X) (Rf := R) (ra := ra) hy hca hind
        (hwf Val VNat Cont LNat args (Tup.levels f.as 0)) f.as.length 0 0 st0 none
        .empty .empty 0 Rest0 Q X c nv' nl' ip' _ s' σ m hle hbody (FT_none _)
        ⟨fun _ _ h => by simp [Trie.find?] at h, fun _ h => by simp [Trie.find?] at h⟩
        (fun _ _ _ h => nomatch h) hRec0 (fun _ _ _ h => nomatch h) hA
        (hmd0 ▸ MemDefsOk.empty _ _ _) (hRfRoEq ▸ hI) hspec

/-- **Master generalized function-level theorem:** a successfully lowered well-formed function
(possibly containing `.roAddr`, `.fnAddr`, `.callTable`, `.callInd`, and `.stackalloc`) satisfies
`Target.FnSpecGen` with respect to `Func.specRoInd ro Γ Ψ f.body`. -/
public theorem lowerFn_gen_correct (T : Target) (host : T.mach.Host) (hints : T.toIsa.Hints)
    (E : Ext) (tables : List CallTable) (ro : RoState) (f : Fn) (Γ : Env) (Ψ : CodeSpecEnv)
    (n nX indBound : Nat) (bound : Sym → Nat) {code : List T.Directive} {k₀ : Nat}
    (hwf : f.Wf) (hl : lowerFn T.toIsa hints E f tables = .ok code)
    (hc : code.IsInfixAt (T.mach.prog host) k₀) (hu : T.LabelsUnique host)
    (hfr : effFrame T.toIsa hints E tables ≤ n) (hn : n + T.frame.raBytes ≤ 2 ^ 64)
    (hcal : ∀ g as bs, (g, as, bs) ∈ E.callees →
      T.FnSpecRo host ro g (Γ g as bs) (bound g) nX ∧
        effFrame T.toIsa hints E tables + T.frame.raBytes + bound g ≤ n)
    (hex : ∀ g, g ∈ E.exits → T.Defined host g ∧ nX ≤ n)
    (htables : T.TablesOk host tables) (hro : T.RoAddrOk host ro)
    (hca : T.CodeAddrOk host ro)
    (hcs : E.hasCallInd = true →
      T.CodeSpecOk host ro Ψ indBound nX ∧
        effFrame T.toIsa hints E tables + T.frame.raBytes + indBound ≤ n) :
    T.FnSpecGen host (some ro) (T.mach.labelAddr host f.name)
      (Func.specRoInd ro Γ Ψ f.body) n nX :=
  lowerFn_gen_correct_core T host hints E tables ro f Γ Ψ n nX indBound bound hwf hl hc hu
    hfr hn hcal hex htables hro hca
    fun p as bs _ _ _ _ hci _ => ⟨(hcs hci).1 p as bs, (hcs hci).2⟩

/-- **Main theorem (with call tables & SLRO `.rodata`):** a successfully lowered well-formed
function (possibly containing `.roAddr` and `.callTable`) satisfies `Target.FnSpecRo`. -/
public theorem lowerFn_tables_ro_correct (T : Target) (host : T.mach.Host) (hints : T.toIsa.Hints)
    (E : Ext) (tables : List CallTable) (ro : RoState) (f : Fn) (Γ : Env) (n nX : Nat)
    (bound : Sym → Nat) {code : List T.Directive} {k₀ : Nat}
    (hwf : f.Wf) (hl : lowerFn T.toIsa hints E f tables = .ok code)
    (hc : code.IsInfixAt (T.mach.prog host) k₀) (hu : T.LabelsUnique host)
    (hfr : effFrame T.toIsa hints E tables ≤ n) (hn : n + T.frame.raBytes ≤ 2 ^ 64)
    (hcal : ∀ g as bs, (g, as, bs) ∈ E.callees →
      T.FnSpecRo host ro g (Γ g as bs) (bound g) nX ∧
        effFrame T.toIsa hints E tables + T.frame.raBytes + bound g ≤ n)
    (hex : ∀ g, g ∈ E.exits → T.Defined host g ∧ nX ≤ n)
    (htables : T.TablesOk host tables) (hro : T.RoAddrOk host ro) :
    T.FnSpecRo host ro f.name (Func.specRo ro Γ f.body) n nX := by
  let ro0 : RoState := { addr := ro.addr, mem := ro.mem, codeAddr := fun _ => none }
  have hgen := lowerFn_gen_correct_core T host hints E tables ro0 f Γ
    (fun _ _ _ _ _ _ _ => False) n nX 0 bound hwf hl hc hu hfr hn hcal hex htables hro
    (fun _ _ hp => by cases hp) (fun _ _ _ _ _ _ _ _ h => False.elim h)
  have hgen' : T.FnSpecGen host (some ro) (T.mach.labelAddr host f.name)
      (Func.specRoInd ro0 Γ (fun _ _ _ _ _ _ _ => False) f.body) n nX := hgen
  exact Target.FnSpecGen.of_spec (fun args m Q X hs =>
    wpRo_to_wpRoInd _ m
      (wpRo_mono_ro (ro₁ := ro) (ro₂ := ro0) ⟨fun _ _ h => h, fun _ _ h => h⟩
        (fun _ _ _ _ _ _ _ h => h) _ m hs)) hgen'

/-- **Main theorem (with call tables):** a successfully lowered well-formed function (possibly
containing `.callTable` indirect dispatch via `tables`) satisfies `Target.FnSpec`. -/
public theorem lowerFn_tables_correct (T : Target) (host : T.mach.Host) (hints : T.toIsa.Hints)
    (E : Ext) (tables : List CallTable) (f : Fn) (Γ : Env) (n nX : Nat) (bound : Sym → Nat)
    {code : List T.Directive} {k₀ : Nat}
    (hwf : f.Wf) (hl : lowerFn T.toIsa hints E f tables = .ok code)
    (hc : code.IsInfixAt (T.mach.prog host) k₀) (hu : T.LabelsUnique host)
    (hfr : effFrame T.toIsa hints E tables ≤ n) (hn : n + T.frame.raBytes ≤ 2 ^ 64)
    (hcal : ∀ g as bs, (g, as, bs) ∈ E.callees →
      T.FnSpec host g (Γ g as bs) (bound g) nX ∧
        effFrame T.toIsa hints E tables + T.frame.raBytes + bound g ≤ n)
    (hex : ∀ g, g ∈ E.exits → T.Defined host g ∧ nX ≤ n)
    (htables : T.TablesOk host tables) :
    T.FnSpec host f.name (Func.spec Γ f.body) n nX := by
  have hro := lowerFn_tables_ro_correct T host hints E tables RoState.empty f Γ n nX bound
    hwf hl hc hu hfr hn
    (fun g as bs hg => ⟨(T.FnSpecRo_empty_iff).mpr (hcal g as bs hg).1, (hcal g as bs hg).2⟩)
    hex htables (T.RoAddrOk_empty host)
  have hspecEq : Func.specRo RoState.empty Γ f.body = Func.spec Γ f.body := by
    funext args m Q X
    exact propext (Func.wp_iff_wpRo_empty Γ f.body args m Q X).symm
  rw [hspecEq] at hro
  exact T.FnSpecRo_empty_iff.mp hro

/-- **Main theorem:** a successfully lowered well-formed function satisfies `Target.FnSpec`. -/
public theorem lowerFn_correct (T : Target) (host : T.mach.Host) (hints : T.toIsa.Hints)
    (E : Ext) (f : Fn)
    (Γ : Env) (n nX : Nat) (bound : Sym → Nat) {code : List T.Directive} {k₀ : Nat}
    (hwf : f.Wf) (hl : lowerFn T.toIsa hints E f = .ok code)
    (hc : code.IsInfixAt (T.mach.prog host) k₀) (hu : T.LabelsUnique host)
    (hfr : effFrame T.toIsa hints E ≤ n) (hn : n + T.frame.raBytes ≤ 2 ^ 64)
    (hcal : ∀ g as bs, (g, as, bs) ∈ E.callees →
      T.FnSpec host g (Γ g as bs) (bound g) nX ∧
        effFrame T.toIsa hints E + T.frame.raBytes + bound g ≤ n)
    (hex : ∀ g, g ∈ E.exits → T.Defined host g ∧ nX ≤ n) :
    T.FnSpec host f.name (Func.spec Γ f.body) n nX :=
  lowerFn_tables_correct T host hints E [] f Γ n nX bound hwf hl hc hu hfr hn hcal hex
    (T.TablesOk_nil host)

/-- `vzeroupper`-aware `lowerFn` specification (`SIMD-1`): any emitted `preCallVzero?` transition
snippet preserves all GPRs, all status flags, low 128-bit XMM/vector lanes, and memory, and
`lowerFn` establishes `Target.FnSpec` across both `usesYmm = false` and `usesYmm = true`
functions. -/
public theorem lowerFn_vzeroupper_spec (T : Target) (host : T.mach.Host) (hints : T.toIsa.Hints)
    (E : Ext) (tables : List CallTable) (f : Fn) (Γ : Env) (n nX : Nat) (bound : Sym → Nat)
    {code : List T.Directive} {k₀ : Nat}
    (hwf : f.Wf) (hl : lowerFn T.toIsa hints E f tables = .ok code)
    (hc : code.IsInfixAt (T.mach.prog host) k₀) (hu : T.LabelsUnique host)
    (hfr : effFrame T.toIsa hints E tables ≤ n) (hn : n + T.frame.raBytes ≤ 2 ^ 64)
    (hcal : ∀ g as bs, (g, as, bs) ∈ E.callees →
      T.FnSpec host g (Γ g as bs) (bound g) nX ∧
        effFrame T.toIsa hints E tables + T.frame.raBytes + bound g ≤ n)
    (hex : ∀ g, g ∈ E.exits → T.Defined host g ∧ nX ≤ n)
    (htables : T.TablesOk host tables) :
    (∀ {vz k s post}, T.frame.preCallVzero? = some vz →
      vz.IsInfixAt (T.mach.prog host) k →
      (∀ s', (∀ r, T.mach.getGpr s' r = T.mach.getGpr s r) →
        (∀ c, T.mach.evalCond s' c = T.mach.evalCond s c) →
        (∀ vr, (T.mach.getVec s' vr).setWidth 128 = (T.mach.getVec s vr).setWidth 128) →
        T.mach.mem s' = T.mach.mem s →
        T.mach.Run host (k + vz.length) s' post) →
      T.mach.Run host k s post) ∧
    T.FnSpec host f.name (Func.spec Γ f.body) n nX := by
  refine ⟨fun {vz k s post} hvz hinf hk => ?_,
    lowerFn_tables_correct T host hints E tables f Γ n nX bound hwf hl hc hu hfr hn hcal hex
      htables⟩
  obtain ⟨vClob, hft⟩ := T.frameSpec.spec.preCallVzero_spec hvz
  exact hft hinf fun s' ⟨hlow, hmem⟩ hfr' =>
    hk s' (fun r => hfr'.1 r List.not_mem_nil)
      (fun c => hfr'.2.2 c (FlagMask.disjoint_none _)) hlow hmem

end Rega
end LeanQbe.T
