module

public import LeanQbe.T.RegaFlat
public import LeanQbe.T.FlatDirectLemmas

/-!
# Equivalence of `Rega.lowerFlatFn` and `Rega.lowerFn` (`RegaFlatLemmas`)

Proves `Rega.lowerFlatExpr_eq` and `Rega.lowerFlatFn_eq_lowerFn` by structural induction over
`TFlat` / `TBlocks`, maintaining `CtxTypes Γ vs`, `CtxTypes Δ ls`,
`TrieProjMatch (fun _ x => x) vDepth vEnv vs`, `ListLblMatch lEnv ls`, and `wfCheck = true`.
All proofs live cleanly inside `std3` axioms with zero edits to `RegaLemmas*`.
-/

set_option autoImplicit false

namespace LeanQbe.T
namespace Rega

private theorem ite_congr_else {α : Type} {c : Bool} {a b₁ b₂ : α} (h : b₁ = b₂) :
    (if c then a else b₁) = (if c then a else b₂) := by
  rw [h]

private theorem denote_miss_const {rs : List Ty} {α : Type} (mJump mLet mJnz : Bool)
    (f : Expr VNat LNat rs → α) (v : α)
    (hf : ∀ e, (match e with
      | .jump _ _ => mJump = true | .let_ _ _ => mLet = true
      | .jnz _ _ _ => mJnz = true | _ => True) → f e = v)
    {tf : TFlat rs} {vs : List ((t : Ty) × VNat t)} {ls : List ((ts : List Ty) × LNat ts)}
    (htf : match tf with
      | .jump _ _ => mJump = true | .let_ _ _ => mLet = true
      | .jnz _ _ _ => mJnz = true | _ => True) :
    v = f (denote VNat LNat tf vs ls) := by
  symm
  cases tf with
  | let_ op _ => dsimp only [denote]; cases denoteArgs vs op.args <;> exact hf _ (by simp [htf])
  | roAddr _ _ | fnAddr _ _ => exact hf _ trivial
  | load _ a _ => dsimp only [denote]; cases denoteArg vs a <;> exact hf _ trivial
  | store a₁ a₂ _ =>
    dsimp only [denote]; cases denoteArg vs a₁ <;> cases denoteArg vs a₂ <;> exact hf _ trivial
  | call _ _ args _ => dsimp only [denote]; cases denoteArgs vs args <;> exact hf _ trivial
  | callTable _ _ idx args _ =>
    dsimp only [denote]; cases denoteArg vs idx <;> cases denoteArgs vs args <;> exact hf _ trivial
  | callInd fn _ args _ =>
    dsimp only [denote]; cases denoteArg vs fn <;> cases denoteArgs vs args <;> exact hf _ trivial
  | stackalloc _ _ _ _ _ => exact hf _ trivial
  | jnz c _ _ => dsimp only [denote]; cases denoteArg vs c <;> exact hf _ (by simp [htf])
  | jump j args =>
    dsimp only [denote]; cases lookupL ls _ j <;> cases denoteArgs vs args <;>
      exact hf _ (by simp [htf])
  | ret vs' => dsimp only [denote]; cases denoteArgs vs vs' <;> exact hf _ trivial
  | exit _ args => dsimp only [denote]; cases denoteArgs vs args <;> exact hf _ trivial
  | hlt => exact hf _ trivial
  | group _ _ => exact hf _ trivial

/-- Close non-matching `TFlat` constructors via `denote_miss_const`. -/
local macro "flat_miss" mj:term "," ml:term "," mz:term "," f:term "," v:term : tactic =>
  `(tactic| (
    refine denote_miss_const $mj $ml $mz $f $v
      (fun e he => by cases e <;> first | rfl | cases he) ?_
    first | rfl | trivial))

private theorem denote_miss_branch {rs : List Ty} (mJump mLet mJnz : Bool)
    (tf : TFlat rs) (vs : List ((t : Ty) × VNat t)) (ls : List ((ts : List Ty) × LNat ts))
    (htf : match tf with
      | .jump _ _ => mJump = true | .let_ _ _ => mLet = true
      | .jnz _ _ _ => mJnz = true | _ => True) :
    ∃ e : Expr VNat LNat rs, denote VNat LNat tf vs ls = e ∧
      (match e with
        | .jump _ _ => mJump = true | .let_ _ _ => mLet = true
        | .jnz _ _ _ => mJnz = true | _ => True) := by
  refine ⟨denote VNat LNat tf vs ls, rfl, ?_⟩
  cases tf with
  | let_ op _ => dsimp only [denote]; cases denoteArgs vs op.args <;> simp [htf]
  | roAddr _ _ | fnAddr _ _ => trivial
  | load _ a _ => dsimp only [denote]; cases denoteArg vs a <;> trivial
  | store a₁ a₂ _ =>
    dsimp only [denote]; cases denoteArg vs a₁ <;> cases denoteArg vs a₂ <;> trivial
  | call _ _ args _ => dsimp only [denote]; cases denoteArgs vs args <;> trivial
  | callTable _ _ idx args _ =>
    dsimp only [denote]; cases denoteArg vs idx <;> cases denoteArgs vs args <;> trivial
  | callInd fn _ args _ =>
    dsimp only [denote]; cases denoteArg vs fn <;> cases denoteArgs vs args <;> trivial
  | stackalloc _ _ _ _ _ => trivial
  | jnz c _ _ => dsimp only [denote]; cases denoteArg vs c <;> simp [htf]
  | jump j args =>
    dsimp only [denote]; cases lookupL ls _ j <;> cases denoteArgs vs args <;> simp [htf]
  | ret vs' => dsimp only [denote]; cases denoteArgs vs vs' <;> trivial
  | exit _ args => dsimp only [denote]; cases denoteArgs vs args <;> trivial
  | hlt | group _ _ => trivial

/-- Replace `denote` on a non-matching `cases hvar : tvar` branch with a constrained `Expr`. -/
local macro "flat_miss_var" mj:term "," ml:term "," mz:term ","
    hvar:term "," tvar:term "," vs:term "," ls:term : tactic =>
  `(tactic| (
    first
    | rfl
    | (have h_eq_ := $hvar
       obtain ⟨e_, he_, hm_⟩ := denote_miss_branch $mj $ml $mz $tvar $vs $ls
         (by rw [h_eq_]; try trivial)
       rw [h_eq_] at he_
       rw [he_]
       cases e_ <;> first | rfl | cases hm_)))

/-! ## 1. Variable & Label Environment Lookup Simulation -/

/-- Projecting `insertVLevels` across `pushTup (Tup.levels ts nv) vs` preserves `TrieProjMatch`. -/
private theorem trieProjMatch_insertVLevels :
    {ts : List Ty} → {vs : List ((t : Ty) × VNat t)} →
    {depth nv : Nat} → {env : Trie Nat} →
    TrieProjMatch (fun _ x => x) depth env vs →
    TrieProjMatch (fun _ x => x) (depth + ts.length)
      (insertVLevels ts.length depth nv env) (pushTup (Tup.levels ts nv) vs)
  | [], _, _, _, _, h => h
  | t :: ts, vs, depth, nv, env, h => by
    dsimp only [List.length_cons, insertVLevels, Tup.levels, pushTup]
    have h1 := h.cons t (nv : VNat t)
    have h2 := trieProjMatch_insertVLevels (ts := ts) (nv := nv + 1) h1
    have hadd : depth + (ts.length + 1) = depth + 1 + ts.length := by omega
    rwa [hadd]

/-- De Bruijn label level environment correspondence against `ls`. -/
private def ListLblMatch (lEnv : List Nat) (ls : List ((ts : List Ty) × LNat ts)) : Prop :=
  ∀ idx, listGet? lEnv idx = (listGet? ls idx).map (·.2)

private theorem listLblMatch_empty : ListLblMatch [] [] := by
  intro idx; cases idx <;> rfl

private theorem listLblMatch_cons {lEnv : List Nat} {ls : List ((ts : List Ty) × LNat ts)}
    (h : ListLblMatch lEnv ls) (ts : List Ty) (nl : Nat) :
    ListLblMatch (nl :: lEnv) (⟨ts, nl⟩ :: ls) := by
  intro idx
  cases idx with
  | zero => rfl
  | succ i => exact h i

private theorem listLblMatch_pushLLevels :
    {sig : List (List Ty)} → {ls : List ((ts : List Ty) × LNat ts)} →
    {lEnv : List Nat} → {nl : Nat} →
    ListLblMatch lEnv ls →
    ListLblMatch (pushLLevels sig nl lEnv) (pushTup (Tup.levels sig nl) ls)
  | [], _, _, _, h => h
  | ts :: sig, ls, lEnv, nl, h => by
    dsimp only [pushLLevels, Tup.levels, pushTup]
    exact listLblMatch_pushLLevels (nl := nl + 1) (listLblMatch_cons h ts nl)

private theorem flatLabel_lookupL_eq {Δ : List (List Ty)}
    {ls : List ((ts : List Ty) × LNat ts)} {lEnv : List Nat}
    (hΔ : CtxTypes Δ ls) (hlm : ListLblMatch lEnv ls) {ts : List Ty} {j : Nat}
    (hj : listGet? Δ j = some ts) :
    lookupL ls ts j = some (flatLabel lEnv j) := by
  obtain ⟨lvl, hgetls, _⟩ := ctxTypes_listGet? hΔ hj
  have hle := hlm j
  rw [hgetls] at hle
  have hfl : flatLabel lEnv j = lvl := by
    dsimp only [flatLabel]; rw [hle]; rfl
  rw [hfl]
  dsimp only [lookupL]; rw [hgetls]; dsimp only
  rw [PassFlatKit.castListTy_self]

private theorem denoteArg_eq_flatArg {Γ : List Ty} {vs : List ((t : Ty) × VNat t)}
    {vDepth : Nat} {vEnv : Trie Nat}
    (hΓ : CtxTypes Γ vs) (hm : TrieProjMatch (fun _ x => x) vDepth vEnv vs)
    {t : Ty} (a : Arg K t) (hc : checkArg Γ t a = true) :
    denoteArg vs a = some (flatArg vDepth vEnv a) := by
  cases a with
  | imm c => rfl
  | var idx =>
    have hget := checkArg_eq_true_iff.mp hc
    obtain ⟨x, hgetvs, hfind⟩ := TrieProjMatch.find?_var_eq hΓ hm hget
    have hvar : flatVar vDepth vEnv idx = x := by
      dsimp only [flatVar, Trie.getD]; rw [hfind]; rfl
    dsimp only [flatArg]; rw [hvar]
    dsimp only [denoteArg, lookupV]; rw [hgetvs]; dsimp only
    rw [PassFlatKit.castTy_self]

private theorem denoteArgs_eq_flatArgs {Γ : List Ty} {vs : List ((t : Ty) × VNat t)}
    {vDepth : Nat} {vEnv : Trie Nat}
    (hΓ : CtxTypes Γ vs) (hm : TrieProjMatch (fun _ x => x) vDepth vEnv vs) :
    {ts : List Ty} → (as : Tup (Arg K) ts) → checkArgs Γ as = true →
    denoteArgs vs as = some (flatArgs vDepth vEnv as)
  | [], (), _ => rfl
  | _ :: _, (a, as), hc => by
    dsimp only [checkArgs] at hc; simp only [Bool.and_eq_true] at hc
    dsimp only [denoteArgs, flatArgs]
    rw [denoteArg_eq_flatArg hΓ hm a hc.1, denoteArgs_eq_flatArgs hΓ hm as hc.2]

/-! ## 2. Instruction-Pointer Count & Lookahead Simulation -/

mutual
private theorem exprIpCountFlat_eq {rs : List Ty} :
    (tf : TFlat rs) → {Γ : List Ty} → {Δ : List (List Ty)} →
    {vs : List ((t : Ty) × VNat t)} → {ls : List ((ts : List Ty) × LNat ts)} →
    CtxTypes Γ vs → CtxTypes Δ ls → tf.wfCheck Γ Δ = true →
    ∀ nv nl,
      exprIpCountFlat tf nv nl = exprIpCount (denote VNat LNat tf vs ls) nv nl
  | .let_ (ts := ts) op k, Γ, Δ, vs, ls, hΓ, hΔ, hwf, nv, nl => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    obtain ⟨args', ha⟩ := Option.isSome_iff_exists.1 (denoteArgs_isSome_of_checkArgs hΓ hwf.1)
    dsimp only [exprIpCountFlat, denote]; rw [ha]; dsimp only [exprIpCount]
    have hk := exprIpCountFlat_eq k (CtxTypes.push (Tup.levels ts nv) hΓ) hΔ hwf.2
      (nv + ts.length) nl
    rw [hk]
  | .roAddr _ k, Γ, Δ, vs, ls, hΓ, hΔ, hwf, nv, nl
  | .fnAddr _ k, Γ, Δ, vs, ls, hΓ, hΔ, hwf, nv, nl => by
    dsimp only [TFlat.wfCheck] at hwf
    dsimp only [exprIpCountFlat, denote, exprIpCount]
    have hk := exprIpCountFlat_eq k (CtxTypes.cons (a := i64) (v := (nv : VNat i64)) hΓ) hΔ hwf
      (nv + 1) nl
    rw [hk]
  | .load t a k, Γ, Δ, vs, ls, hΓ, hΔ, hwf, nv, nl => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    obtain ⟨a', ha⟩ := Option.isSome_iff_exists.1 (denoteArg_isSome_of_checkArg hΓ hwf.1)
    dsimp only [exprIpCountFlat, denote]; rw [ha]; dsimp only [exprIpCount]
    have hk := exprIpCountFlat_eq k (CtxTypes.cons (a := t) (v := (nv : VNat t)) hΓ) hΔ hwf.2
      (nv + 1) nl
    rw [hk]
  | .store v a k, Γ, Δ, vs, ls, hΓ, hΔ, hwf, nv, nl => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    obtain ⟨v', hv⟩ := Option.isSome_iff_exists.1 (denoteArg_isSome_of_checkArg hΓ hwf.1.1)
    obtain ⟨a', ha⟩ := Option.isSome_iff_exists.1 (denoteArg_isSome_of_checkArg hΓ hwf.1.2)
    dsimp only [exprIpCountFlat, denote]; rw [hv, ha]; dsimp only [exprIpCount]
    rw [exprIpCountFlat_eq k hΓ hΔ hwf.2 nv nl]
  | .call f bs args k _, Γ, Δ, vs, ls, hΓ, hΔ, hwf, nv, nl => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    obtain ⟨args', ha⟩ := Option.isSome_iff_exists.1 (denoteArgs_isSome_of_checkArgs hΓ hwf.1)
    dsimp only [exprIpCountFlat, denote]; rw [ha]; dsimp only [exprIpCount]
    have hk := exprIpCountFlat_eq k (CtxTypes.push (Tup.levels bs nv) hΓ) hΔ hwf.2
      (nv + bs.length) nl
    rw [hk]
  | .callTable tbl bs idx args k, Γ, Δ, vs, ls, hΓ, hΔ, hwf, nv, nl => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    obtain ⟨idx', hi⟩ := Option.isSome_iff_exists.1 (denoteArg_isSome_of_checkArg hΓ hwf.1.1)
    obtain ⟨args', ha⟩ := Option.isSome_iff_exists.1 (denoteArgs_isSome_of_checkArgs hΓ hwf.1.2)
    dsimp only [exprIpCountFlat, denote]; rw [hi, ha]; dsimp only [exprIpCount]
    have hk := exprIpCountFlat_eq k (CtxTypes.push (Tup.levels bs nv) hΓ) hΔ hwf.2
      (nv + bs.length) nl
    rw [hk]
  | .callInd fn bs args k, Γ, Δ, vs, ls, hΓ, hΔ, hwf, nv, nl => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    obtain ⟨fn', hf⟩ := Option.isSome_iff_exists.1 (denoteArg_isSome_of_checkArg hΓ hwf.1.1)
    obtain ⟨args', ha⟩ := Option.isSome_iff_exists.1 (denoteArgs_isSome_of_checkArgs hΓ hwf.1.2)
    dsimp only [exprIpCountFlat, denote]; rw [hf, ha]; dsimp only [exprIpCount]
    have hk := exprIpCountFlat_eq k (CtxTypes.push (Tup.levels bs nv) hΓ) hΔ hwf.2
      (nv + bs.length) nl
    rw [hk]
  | .stackalloc size align ts body k, Γ, Δ, vs, ls, hΓ, hΔ, hwf, nv, nl => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [exprIpCountFlat, denote, exprIpCount]
    have hb := exprIpCountFlat_eq body (CtxTypes.cons (a := i64) (v := (nv : VNat i64)) hΓ)
      (CtxTypes.cons (a := ts) (v := (nl : LNat ts)) .nil) hwf.1 (nv + 1) (nl + 1)
    have hk := exprIpCountFlat_eq k
      (CtxTypes.push (Tup.levels ts (exprIpCountFlat body (nv + 1) (nl + 1)).1) hΓ) hΔ hwf.2
      ((exprIpCountFlat body (nv + 1) (nl + 1)).1 + ts.length)
      (exprIpCountFlat body (nv + 1) (nl + 1)).2.1
    rw [hb] at hk
    rw [hb, hk]
  | .jnz c t e, Γ, Δ, vs, ls, hΓ, hΔ, hwf, nv, nl => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    cases c with
    | imm b =>
      dsimp only [exprIpCountFlat, denote, denoteArg, exprIpCount]
      cases b with
      | true => simp only [↓reduceIte]; rw [exprIpCountFlat_eq t hΓ hΔ hwf.1.2 nv nl]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]; rw [exprIpCountFlat_eq e hΓ hΔ hwf.2 nv nl]
    | var idx =>
      obtain ⟨v', hv⟩ := Option.isSome_iff_exists.1 (denoteArg_isSome_of_checkArg hΓ hwf.1.1)
      dsimp only [denoteArg] at hv
      cases hlk : lookupV vs .bool idx with
      | none => rw [hlk] at hv; cases hv
      | some cx =>
        rw [hlk] at hv; cases hv
        dsimp only [exprIpCountFlat, denote, denoteArg]; rw [hlk]; dsimp only [exprIpCount]
        rw [exprIpCountFlat_eq e hΓ hΔ hwf.2 nv (nl + 1),
          exprIpCountFlat_eq t hΓ hΔ hwf.1.2 _ _]
  | .jump (ts := ts) j args, Γ, Δ, vs, ls, hΓ, hΔ, hwf, nv, nl => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    obtain ⟨j', hj⟩ := Option.isSome_iff_exists.1 (lookupL_isSome_of_check hΔ hwf.1)
    obtain ⟨args', ha⟩ := Option.isSome_iff_exists.1 (denoteArgs_isSome_of_checkArgs hΓ hwf.2)
    dsimp only [exprIpCountFlat, denote]; rw [hj, ha]; rfl
  | .ret vs', Γ, _, vs, _, hΓ, _, hwf, _, _ => by
    obtain ⟨vs'', hv⟩ := Option.isSome_iff_exists.1 (denoteArgs_isSome_of_checkArgs hΓ hwf)
    dsimp only [exprIpCountFlat, denote]; rw [hv]; rfl
  | .exit f args, Γ, _, vs, _, hΓ, _, hwf, _, _ => by
    obtain ⟨args', ha⟩ := Option.isSome_iff_exists.1 (denoteArgs_isSome_of_checkArgs hΓ hwf)
    dsimp only [exprIpCountFlat, denote]; rw [ha]; rfl
  | .hlt, _, _, _, _, _, _, _, _, _ => rfl
  | .group (sig := sig) bodies k, Γ, Δ, vs, ls, hΓ, hΔ, hwf, nv, nl => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [exprIpCountFlat, denote, exprIpCount]
    have hk := exprIpCountFlat_eq k hΓ (CtxTypes.push (Tup.levels sig nl) hΔ) hwf.2 nv
      (nl + sig.length)
    have hb := blocksIpCountFlat_eq bodies hΓ (CtxTypes.push (Tup.levels sig nl) hΔ) hwf.1
      (exprIpCountFlat k nv (nl + sig.length)).1 (exprIpCountFlat k nv (nl + sig.length)).2.1
    rw [hk] at hb
    rw [hk, hb]

private theorem blocksIpCountFlat_eq {rs : List Ty} :
    {sig : List (List Ty)} → (tb : TBlocks rs sig) → {Γ : List Ty} → {Δ : List (List Ty)} →
    {vs : List ((t : Ty) × VNat t)} → {ls : List ((ts : List Ty) × LNat ts)} →
    CtxTypes Γ vs → CtxTypes Δ ls → tb.wfCheck Γ Δ = true →
    ∀ nv nl,
      blocksIpCountFlat tb nv nl = blocksIpCount (denoteB VNat LNat tb vs ls) nv nl
  | _, .nil, _, _, _, _, _, _, _, _, _ => rfl
  | _, .cons (ts := ts) b bs, Γ, Δ, vs, ls, hΓ, hΔ, hwf, nv, nl => by
    dsimp only [TBlocks.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [blocksIpCountFlat, denoteB, blocksIpCount]
    have hb := exprIpCountFlat_eq b (CtxTypes.push (Tup.levels ts nv) hΓ) hΔ hwf.1
      (nv + ts.length) nl
    rw [hb, blocksIpCountFlat_eq bs hΓ hΔ hwf.2 _ _]
end

private theorem jnzIpTFlat_eq {rs : List Ty} {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((t : Ty) × VNat t)} {ls : List ((ts : List Ty) × LNat ts)}
    (hΓ : CtxTypes Γ vs) (hΔ : CtxTypes Δ ls) (nv nl ip : Nat) (t e : TFlat rs)
    (hwt : t.wfCheck Γ Δ = true) (hwe : e.wfCheck Γ Δ = true) :
    jnzIpTFlat nv nl ip t e =
      jnzIpT nv nl ip (denote VNat LNat t vs ls) (denote VNat LNat e vs ls) := by
  dsimp only [jnzIpTFlat]
  cases t with
  | jump j args =>
    dsimp only [TFlat.wfCheck] at hwt; simp only [Bool.and_eq_true] at hwt
    obtain ⟨j', hj⟩ := Option.isSome_iff_exists.1 (lookupL_isSome_of_check hΔ hwt.1)
    obtain ⟨args', ha⟩ := Option.isSome_iff_exists.1 (denoteArgs_isSome_of_checkArgs hΓ hwt.2)
    dsimp only [denote]; rw [hj, ha]; dsimp only [jnzIpT]
    rw [exprIpCountFlat_eq e hΓ hΔ hwe nv (nl + 1)]
  | _ => flat_miss false, true, true, (jnzIpT nv nl ip · (denote VNat LNat e vs ls)), (ip + 1)

private theorem firstNonFwdFlat_eq {rs : List Ty} (fwd : Trie Nat) :
    {sig : List (List Ty)} → (tb : TBlocks rs sig) →
    (vs : List ((t : Ty) × VNat t)) → (ls : List ((ts : List Ty) × LNat ts)) →
    (lid : Nat) → (ft : Option Nat) →
    firstNonFwdFlat fwd tb lid ft = firstNonFwd fwd (denoteB VNat LNat tb vs ls) lid ft
  | _, .nil, _, _, _, _ => rfl
  | _, .cons b bs, vs, ls, lid, ft => by
    dsimp only [firstNonFwdFlat, denoteB, firstNonFwd]
    cases fwd.find? lid with
    | some _ => exact firstNonFwdFlat_eq fwd bs vs ls (lid + 1) ft
    | none => rfl

private theorem zeroMoveJump?Flat_eq {rs : List Ty} (I : Isa) (h : I.Hints) (ip : Nat)
    (st : SymState I) {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((t : Ty) × VNat t)} {ls : List ((ts : List Ty) × LNat ts)}
    {vDepth : Nat} {vEnv : Trie Nat} {lEnv : List Nat}
    (hΓ : CtxTypes Γ vs) (hΔ : CtxTypes Δ ls)
    (hvm : TrieProjMatch (fun _ x => x) vDepth vEnv vs) (hlm : ListLblMatch lEnv ls)
    (tf : TFlat rs) (hwf : tf.wfCheck Γ Δ = true) :
    zeroMoveJump?Flat I h ip st vDepth vEnv lEnv tf =
      zeroMoveJump? I h ip st (denote VNat LNat tf vs ls) := by
  cases tf with
  | jump j args =>
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    have hj := checkJump_eq_true_iff.mp hwf.1
    dsimp only [zeroMoveJump?Flat, denote]
    rw [flatLabel_lookupL_eq hΔ hlm hj, denoteArgs_eq_flatArgs hΓ hvm args hwf.2]
    rfl
  | _ =>
    dsimp only [zeroMoveJump?Flat]
    flat_miss false, true, true, (zeroMoveJump? I h ip st), none

private theorem jnzModeFlat_eq {rs : List Ty} (I : Isa) (h : I.Hints) (ipT ipE : Nat)
    (st : SymState I) (canInv : Bool) {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((t : Ty) × VNat t)} {ls : List ((ts : List Ty) × LNat ts)}
    {vDepth : Nat} {vEnv : Trie Nat} {lEnv : List Nat}
    (hΓ : CtxTypes Γ vs) (hΔ : CtxTypes Δ ls)
    (hvm : TrieProjMatch (fun _ x => x) vDepth vEnv vs) (hlm : ListLblMatch lEnv ls)
    (t e : TFlat rs) (hwt : t.wfCheck Γ Δ = true) (hwe : e.wfCheck Γ Δ = true)
    (ft : Option Nat) (fwd : Trie Nat) :
    jnzModeFlat I h ipT ipE st canInv vDepth vEnv lEnv t e ft fwd =
      jnzMode I h ipT ipE st canInv (denote VNat LNat t vs ls)
        (denote VNat LNat e vs ls) ft fwd := by
  dsimp only [jnzModeFlat, jnzMode]
  rw [zeroMoveJump?Flat_eq I h ipT st hΓ hΔ hvm hlm t hwt,
    zeroMoveJump?Flat_eq I h ipE st hΓ hΔ hvm hlm e hwe]
  rfl

private theorem gprThread?Flat_eq {rs : List Ty} (I : Isa) (h : I.Hints) (fn : Sym) (ipT : Nat)
    (st1 : SymState I) (r : I.Reg) {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((t : Ty) × VNat t)} {ls : List ((ts : List Ty) × LNat ts)}
    {vDepth : Nat} {vEnv : Trie Nat} {lEnv : List Nat}
    (hΓ : CtxTypes Γ vs) (hΔ : CtxTypes Δ ls)
    (hvm : TrieProjMatch (fun _ x => x) vDepth vEnv vs) (hlm : ListLblMatch lEnv ls)
    (arm : TFlat rs) (hwf : arm.wfCheck Γ Δ = true) (fwd : Trie Nat) :
    gprThread?Flat I h fn ipT st1 r vDepth vEnv lEnv arm fwd =
      gprThread? I h fn ipT st1 r (denote VNat LNat arm vs ls) fwd := by
  cases arm with
  | jump j args =>
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    have hj := checkJump_eq_true_iff.mp hwf.1
    dsimp only [gprThread?Flat, denote]
    rw [flatLabel_lookupL_eq hΔ hlm hj, denoteArgs_eq_flatArgs hΓ hvm args hwf.2]
    dsimp only [gprThread?]
    have hz : ∀ stB,
        zeroMoveJump?Flat (rs := rs) I h ipT stB vDepth vEnv lEnv (.jump j args) =
        zeroMoveJump? (rs := rs) I h ipT stB
          (.jump (flatLabel lEnv j) (flatArgs vDepth vEnv args)) := by
      intro stB
      have h0 := zeroMoveJump?Flat_eq (rs := rs) I h ipT stB hΓ hΔ hvm hlm (.jump j args)
        (by dsimp only [TFlat.wfCheck]; simp [hwf.1, hwf.2])
      dsimp only [denote] at h0
      rw [flatLabel_lookupL_eq hΔ hlm hj, denoteArgs_eq_flatArgs hΓ hvm args hwf.2] at h0
      exact h0
    exact hz _
  | _ =>
    dsimp only [gprThread?Flat]
    flat_miss false, true, true, (gprThread? I h fn ipT st1 r · fwd), none

private theorem threadFusedArmFlat_eq {rs : List Ty} (I : Isa) (h : I.Hints) (fn : Sym) (ipA : Nat)
    (st1 : SymState I) (emit : Sym → Option (List I.Directive × FlagMask))
    {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((t : Ty) × VNat t)} {ls : List ((ts : List Ty) × LNat ts)}
    {vDepth : Nat} {vEnv : Trie Nat} {lEnv : List Nat}
    (hΓ : CtxTypes Γ vs) (hΔ : CtxTypes Δ ls)
    (hvm : TrieProjMatch (fun _ x => x) vDepth vEnv vs) (hlm : ListLblMatch lEnv ls)
    (arm : TFlat rs) (hwf : arm.wfCheck Γ Δ = true) (fwd : Trie Nat)
    (vClob : List I.VReg := []) :
    threadFusedArmFlat I h fn ipA st1 emit vDepth vEnv lEnv arm fwd vClob =
      threadFusedArm I h fn ipA st1 emit (denote VNat LNat arm vs ls) fwd vClob := by
  cases arm with
  | jump j args =>
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    have hj := checkJump_eq_true_iff.mp hwf.1
    have hzm : ∀ stB,
        zeroMoveJump?Flat (rs := rs) I h ipA stB vDepth vEnv lEnv (.jump j args) =
        zeroMoveJump? (rs := rs) I h ipA stB
          (.jump (flatLabel lEnv j) (flatArgs vDepth vEnv args)) := by
      intro stB
      have hz := zeroMoveJump?Flat_eq (rs := rs) I h ipA stB hΓ hΔ hvm hlm (.jump j args)
        (by dsimp only [TFlat.wfCheck]; simp [hwf.1, hwf.2])
      dsimp only [denote] at hz
      rw [flatLabel_lookupL_eq hΔ hlm hj, denoteArgs_eq_flatArgs hΓ hvm args hwf.2] at hz
      exact hz
    dsimp only [threadFusedArmFlat, denote]
    rw [flatLabel_lookupL_eq hΔ hlm hj, denoteArgs_eq_flatArgs hΓ hvm args hwf.2]
    dsimp only [threadFusedArm]
    cases emit (lname fn (tgtLab fwd (flatLabel lEnv j))) with
    | none => rfl
    | some p => dsimp only [Option.bind]; rw [hzm _]
  | _ =>
    dsimp only [threadFusedArmFlat]
    flat_miss false, true, true, (threadFusedArm I h fn ipA st1 emit · fwd vClob), none

private theorem fuseJnzChoiceFlat_eq {rs : List Ty} (I : Isa) (h : I.Hints) (fn : Sym)
    (nl ipT ipE : Nat) (st1 : SymState I) {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((t : Ty) × VNat t)} {ls : List ((ts : List Ty) × LNat ts)}
    {vDepth : Nat} {vEnv : Trie Nat} {lEnv : List Nat}
    (hΓ : CtxTypes Γ vs) (hΔ : CtxTypes Δ ls)
    (hvm : TrieProjMatch (fun _ x => x) vDepth vEnv vs) (hlm : ListLblMatch lEnv ls)
    (t e : TFlat rs) (hwt : t.wfCheck Γ Δ = true) (hwe : e.wfCheck Γ Δ = true)
    (ft : Option Nat) (emit : Bool → Sym → Option (List I.Directive × FlagMask))
    (fwd : Trie Nat) :
    fuseJnzChoiceFlat I h fn nl ipT ipE st1 vDepth vEnv lEnv t e ft emit fwd =
      fuseJnzChoice I h fn nl ipT ipE st1 (denote VNat LNat t vs ls) (denote VNat LNat e vs ls)
        ft emit fwd := by
  dsimp only [fuseJnzChoiceFlat, fuseJnzChoice]
  rw [threadFusedArmFlat_eq I h fn ipT st1 (emit false) hΓ hΔ hvm hlm t hwt fwd,
    threadFusedArmFlat_eq I h fn ipE st1 (emit true) hΓ hΔ hvm hlm e hwe fwd]
  rfl

private theorem finishCmpJnzFlat_eq {rs : List Ty} (I : Isa) (h : I.Hints) (fn : Sym)
    (nl ipT ipE : Nat) (st1 : SymState I) {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((t : Ty) × VNat t)} {ls : List ((ts : List Ty) × LNat ts)}
    {vDepth : Nat} {vEnv : Trie Nat} {lEnv : List Nat}
    (hΓ : CtxTypes Γ vs) (hΔ : CtxTypes Δ ls)
    (hvm : TrieProjMatch (fun _ x => x) vDepth vEnv vs) (hlm : ListLblMatch lEnv ls)
    (t e : TFlat rs) (hwt : t.wfCheck Γ Δ = true) (hwe : e.wfCheck Γ Δ = true)
    (ft : Option Nat) (fwd : Trie Nat) (cc : I.Cond) (cmpCode : List I.Directive)
    (cl : FlagMask) (fl : Option FlagFact) :
    finishCmpJnzFlat I h fn nl ipT ipE st1 vDepth vEnv lEnv t e ft fwd cc cmpCode cl fl =
      finishCmpJnz I h fn nl ipT ipE st1 (denote VNat LNat t vs ls) (denote VNat LNat e vs ls)
        ft fwd cc cmpCode cl fl := by
  dsimp only [finishCmpJnzFlat, finishCmpJnz]
  rw [jnzModeFlat_eq I h ipT ipE _ true hΓ hΔ hvm hlm t e hwt hwe ft fwd]
  rfl

private theorem jnzSetupFlat_eq {rs : List Ty} (I : Isa) (h : I.Hints) (fn : Sym)
    (nl ipT ipE : Nat) (st1 : SymState I) {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((t : Ty) × VNat t)} {ls : List ((ts : List Ty) × LNat ts)}
    {vDepth : Nat} {vEnv : Trie Nat} {lEnv : List Nat}
    (hΓ : CtxTypes Γ vs) (hΔ : CtxTypes Δ ls)
    (hvm : TrieProjMatch (fun _ x => x) vDepth vEnv vs) (hlm : ListLblMatch lEnv ls)
    (t e : TFlat rs) (hwt : t.wfCheck Γ Δ = true) (hwe : e.wfCheck Γ Δ = true)
    (ft : Option Nat) (cond : JnzCond I) (fwd : Trie Nat) :
    jnzSetupFlat I h fn nl ipT ipE st1 vDepth vEnv lEnv t e ft cond fwd =
      jnzSetup I h fn nl ipT ipE st1 (denote VNat LNat t vs ls) (denote VNat LNat e vs ls)
        ft cond fwd := by
  cases cond with
  | flag cc =>
    dsimp only [jnzSetupFlat, jnzSetup]
    rw [jnzModeFlat_eq I h ipT ipE _ true hΓ hΔ hvm hlm t e hwt hwe ft fwd]
    rfl
  | gpr r =>
    dsimp only [jnzSetupFlat, jnzSetup]
    cases I.gpr.jnzGprInv? with
    | some jnzFn =>
      exact fuseJnzChoiceFlat_eq I h fn nl ipT ipE st1 hΓ hΔ hvm hlm t e hwt hwe ft _ fwd
    | none =>
      dsimp only
      rw [gprThread?Flat_eq I h fn ipT st1 r hΓ hΔ hvm hlm t hwt fwd]
      rfl
  | slot idx =>
    dsimp only [jnzSetupFlat, jnzSetup]
    rw [jnzModeFlat_eq I h ipT ipE _ true hΓ hΔ hvm hlm t e hwt hwe ft fwd]
    rfl
  | cmpZero co w r =>
    dsimp only [jnzSetupFlat, jnzSetup]
    exact fuseJnzChoiceFlat_eq I h fn nl ipT ipE st1 hΓ hΔ hvm hlm t e hwt hwe ft _ fwd
  | cmpZeroMem co w x aa cc =>
    dsimp only [jnzSetupFlat, jnzSetup]
    rw [fuseJnzChoiceFlat_eq I h fn nl ipT ipE st1 hΓ hΔ hvm hlm t e hwt hwe ft _ fwd]
    cases I.gpr.cmpMem co w aa (.imm 0#w) (.flag cc) with
    | none => rfl
    | some p =>
      simp only [Option.map,
        finishCmpJnzFlat_eq I h fn nl ipT ipE st1 hΓ hΔ hvm hlm t e hwt hwe ft fwd cc p.1]
  | cmpZeroMemZext co w x rb ri sc d cc =>
    dsimp only [jnzSetupFlat, jnzSetup]
    rw [fuseJnzChoiceFlat_eq I h fn nl ipT ipE st1 hΓ hΔ hvm hlm t e hwt hwe ft _ fwd]
    cases I.gpr.cmpMemZextIdx co w rb ri sc d (.imm 0#w) (.flag cc) with
    | none => rfl
    | some p =>
      simp only [Option.map,
        finishCmpJnzFlat_eq I h fn nl ipT ipE st1 hΓ hΔ hvm hlm t e hwt hwe ft fwd cc p.1]
  | cmpZeroFlag co w x r cc =>
    dsimp only [jnzSetupFlat, jnzSetup]
    cases I.gpr.op (.cmp co (.bits w)) (.gpr r, .imm 0#w, ()) (.flag cc, ()) .default with
    | none => rfl
    | some p =>
      dsimp only [Option.map]
      rw [finishCmpJnzFlat_eq I h fn nl ipT ipE st1 hΓ hΔ hvm hlm t e hwt hwe ft fwd cc p.1]
      rfl
  | testImm neg w r mask =>
    dsimp only [jnzSetupFlat, jnzSetup]
    exact fuseJnzChoiceFlat_eq I h fn nl ipT ipE st1 hΓ hΔ hvm hlm t e hwt hwe ft _ fwd
  | fcmpF64 o pa pb =>
    dsimp only [jnzSetupFlat, jnzSetup]
    rw [threadFusedArmFlat_eq I h fn ipE st1 _ hΓ hΔ hvm hlm e hwe fwd I.vec.vecScratch,
      threadFusedArmFlat_eq I h fn ipT st1 _ hΓ hΔ hvm hlm t hwt fwd I.vec.vecScratch]
    rfl

private theorem finishJnzBranchFlat_eq {rs : List Ty} (I : Isa) (fn : Sym)
    {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((t : Ty) × VNat t)} {ls : List ((ts : List Ty) × LNat ts)}
    {vDepth : Nat} {vEnv : Trie Nat} {lEnv : List Nat}
    (hΓ : CtxTypes Γ vs) (hΔ : CtxTypes Δ ls)
    (hvm : TrieProjMatch (fun _ x => x) vDepth vEnv vs) (hlm : ListLblMatch lEnv ls)
    (nl : Nat) (tgt? : Option Nat) (b_taken : TFlat rs) (hwf : b_taken.wfCheck Γ Δ = true)
    (br c_ft c_taken : List I.Directive) (nv2 nl2 ip2 : Nat) :
    finishJnzBranchFlat I fn lEnv nl tgt? b_taken br c_ft c_taken nv2 nl2 ip2 =
      finishJnzBranch I fn nl tgt? (denote VNat LNat b_taken vs ls)
        br c_ft c_taken nv2 nl2 ip2 := by
  cases tgt? with
  | none => rfl
  | some j =>
    cases b_taken with
    | jump j' args' =>
      dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
      have hj := checkJump_eq_true_iff.mp hwf.1
      dsimp only [finishJnzBranchFlat, denote]
      rw [flatLabel_lookupL_eq hΔ hlm hj, denoteArgs_eq_flatArgs hΓ hvm args' hwf.2]
      rfl
    | _ =>
      dsimp only [finishJnzBranchFlat]
      flat_miss false, true, true,
        (finishJnzBranch I fn nl (some j) · br c_ft c_taken nv2 nl2 ip2),
        (.error "jnz: not jump")

private theorem jumpAvoidsFlat_eq {rs : List Ty} {I : Isa} (h : I.Hints) (x : Nat)
    {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((t : Ty) × VNat t)} {ls : List ((ts : List Ty) × LNat ts)}
    {vDepth : Nat} {vEnv : Trie Nat} {lEnv : List Nat}
    (hΓ : CtxTypes Γ vs) (hΔ : CtxTypes Δ ls)
    (hvm : TrieProjMatch (fun _ x => x) vDepth vEnv vs) (hlm : ListLblMatch lEnv ls)
    (tf : TFlat rs) (hwf : tf.wfCheck Γ Δ = true) :
    jumpAvoidsFlat (I := I) h x vDepth vEnv lEnv tf =
      jumpAvoids (I := I) h x (denote VNat LNat tf vs ls) := by
  cases tf with
  | jump j args =>
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    have hj := checkJump_eq_true_iff.mp hwf.1
    dsimp only [jumpAvoidsFlat, denote]
    rw [flatLabel_lookupL_eq hΔ hlm hj, denoteArgs_eq_flatArgs hΓ hvm args hwf.2]
    rfl
  | _ =>
    dsimp only [jumpAvoidsFlat]
    flat_miss false, true, true, (jumpAvoids (I := I) h x), false

private theorem deferJnzNextFlat_eq {rs : List Ty} (I : Isa) (h : I.Hints) (fn : Sym)
    {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((t : Ty) × VNat t)} {ls : List ((ts : List Ty) × LNat ts)}
    {vd' : Nat} {ve' : Trie Nat}
    (hΓ : CtxTypes Γ vs) (hvm : TrieProjMatch (fun _ x => x) vd' ve' vs)
    (nv nl ip : Nat) (st1 : SymState I) {ts : List Ty} (op : Op VNat ts)
    (k : TFlat rs) (hwf : k.wfCheck Γ Δ = true) :
    deferJnzNextFlat I h fn vd' ve' nv nl ip st1 op k =
      deferJnzNext I h fn nv nl ip st1 op (denote VNat LNat k vs ls) := by
  cases ts with
  | nil => rfl
  | cons t ts' =>
    cases t <;> cases ts'
    case bool.nil =>
      cases k with
      | jnz c t e =>
        cases c with
        | imm _ => dsimp only [deferJnzNextFlat, denote, denoteArg]; rfl
        | var cx =>
          dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
          dsimp only [deferJnzNextFlat, denote]
          rw [denoteArg_eq_flatArg hΓ hvm (.var cx) hwf.1.1]
          rfl
      | _ =>
        dsimp only [deferJnzNextFlat]
        flat_miss true, true, false, (deferJnzNext I h fn nv nl ip st1 op), false
    all_goals rfl

private theorem deferLeaNextFlat_eq {rs : List Ty} (I : Isa) (h : I.Hints)
    {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((t : Ty) × VNat t)} {ls : List ((ts : List Ty) × LNat ts)}
    {vd' : Nat} {ve' : Trie Nat}
    (hΓ : CtxTypes Γ vs) (hvm : TrieProjMatch (fun _ x => x) vd' ve' vs)
    (nv ip : Nat) (st1 : SymState I) {ts : List Ty} (op : Op VNat ts)
    (k : TFlat rs) (hwf : k.wfCheck Γ Δ = true) :
    deferLeaNextFlat I h vd' ve' nv ip st1 op k =
      deferLeaNext I h nv ip st1 op (denote VNat LNat k vs ls) := by
  delta deferLeaNextFlat deferLeaNext
  apply ite_congr_else
  cases ts with
  | nil => cases k <;> rfl
  | cons _ ts' =>
    cases ts' with
    | cons _ _ => cases k <;> rfl
    | nil =>
      cases hk : k with
      | let_ op2 k2 =>
        rw [hk] at hwf
        dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
        dsimp only [denote]
        rw [denoteArgs_eq_flatArgs hΓ hvm op2.args hwf.1]
        rfl
      | _ => flat_miss_var true, false, true, hk, k, vs, ls

mutual
private theorem exprFreeOfVarFlat_eq {I : Isa} (h : I.Hints) (x : Nat) {rs : List Ty} :
    (tf : TFlat rs) → {Γ : List Ty} → {Δ : List (List Ty)} →
    {vs : List ((t : Ty) × VNat t)} → {ls : List ((ts : List Ty) × LNat ts)} →
    {vd : Nat} → {ve : Trie Nat} → {le : List Nat} →
    CtxTypes Γ vs → CtxTypes Δ ls →
    TrieProjMatch (fun _ y => y) vd ve vs → ListLblMatch le ls →
    tf.wfCheck Γ Δ = true →
    ∀ nv nl,
      exprFreeOfVarFlat h x tf vd ve le nv nl =
        exprFreeOfVarL h x (denote VNat LNat tf vs ls) nv nl
  | .let_ (ts := ts) op k, Γ, Δ, vs, ls, vd, ve, le, hΓ, hΔ, hvm, hlm, hwf, nv, nl => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [exprFreeOfVarFlat, denote]
    rw [denoteArgs_eq_flatArgs hΓ hvm op.args hwf.1]
    dsimp only [exprFreeOfVarL]
    rw [exprFreeOfVarFlat_eq h x k (CtxTypes.push (Tup.levels ts nv) hΓ) hΔ
      (trieProjMatch_insertVLevels (ts := ts) (nv := nv) hvm) hlm hwf.2 (nv + ts.length) nl]
  | .roAddr _ k, Γ, Δ, vs, ls, vd, ve, le, hΓ, hΔ, hvm, hlm, hwf, nv, nl
  | .fnAddr _ k, Γ, Δ, vs, ls, vd, ve, le, hΓ, hΔ, hvm, hlm, hwf, nv, nl => by
    dsimp only [TFlat.wfCheck] at hwf
    dsimp only [exprFreeOfVarFlat, denote, exprFreeOfVarL]
    rw [exprFreeOfVarFlat_eq h x k (CtxTypes.cons (a := i64) (v := (nv : VNat i64)) hΓ) hΔ
      (hvm.cons i64 (nv : VNat i64)) hlm hwf (nv + 1) nl]
  | .load t a k, Γ, Δ, vs, ls, vd, ve, le, hΓ, hΔ, hvm, hlm, hwf, nv, nl => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [exprFreeOfVarFlat, denote]
    rw [denoteArg_eq_flatArg hΓ hvm a hwf.1]
    dsimp only [exprFreeOfVarL]
    rw [exprFreeOfVarFlat_eq h x k (CtxTypes.cons (a := t) (v := (nv : VNat t)) hΓ) hΔ
      (hvm.cons t (nv : VNat t)) hlm hwf.2 (nv + 1) nl]
  | .store v a k, Γ, Δ, vs, ls, vd, ve, le, hΓ, hΔ, hvm, hlm, hwf, nv, nl => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [exprFreeOfVarFlat, denote]
    rw [denoteArg_eq_flatArg hΓ hvm v hwf.1.1, denoteArg_eq_flatArg hΓ hvm a hwf.1.2]
    dsimp only [exprFreeOfVarL]
    rw [exprFreeOfVarFlat_eq h x k hΓ hΔ hvm hlm hwf.2 nv nl]
  | .call (bs := bs) f args k _, Γ, Δ, vs, ls, vd, ve, le, hΓ, hΔ, hvm, hlm, hwf, nv, nl => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [exprFreeOfVarFlat, denote]
    rw [denoteArgs_eq_flatArgs hΓ hvm args hwf.1]
    dsimp only [exprFreeOfVarL]
    rw [exprFreeOfVarFlat_eq h x k (CtxTypes.push (Tup.levels bs nv) hΓ) hΔ
      (trieProjMatch_insertVLevels (ts := bs) (nv := nv) hvm) hlm hwf.2 (nv + bs.length) nl]
  | .callTable (bs := bs) _ idx args k, Γ, Δ, vs, ls, vd, ve, le,
      hΓ, hΔ, hvm, hlm, hwf, nv, nl => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [exprFreeOfVarFlat, denote]
    rw [denoteArg_eq_flatArg hΓ hvm idx hwf.1.1, denoteArgs_eq_flatArgs hΓ hvm args hwf.1.2]
    dsimp only [exprFreeOfVarL]
    rw [exprFreeOfVarFlat_eq h x k (CtxTypes.push (Tup.levels bs nv) hΓ) hΔ
      (trieProjMatch_insertVLevels (ts := bs) (nv := nv) hvm) hlm hwf.2 (nv + bs.length) nl]
  | .callInd (bs := bs) fn args k, Γ, Δ, vs, ls, vd, ve, le,
      hΓ, hΔ, hvm, hlm, hwf, nv, nl => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [exprFreeOfVarFlat, denote]
    rw [denoteArg_eq_flatArg hΓ hvm fn hwf.1.1, denoteArgs_eq_flatArgs hΓ hvm args hwf.1.2]
    dsimp only [exprFreeOfVarL]
    rw [exprFreeOfVarFlat_eq h x k (CtxTypes.push (Tup.levels bs nv) hΓ) hΔ
      (trieProjMatch_insertVLevels (ts := bs) (nv := nv) hvm) hlm hwf.2 (nv + bs.length) nl]
  | .stackalloc _ _ _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | .jnz c t e, Γ, Δ, vs, ls, vd, ve, le, hΓ, hΔ, hvm, hlm, hwf, nv, nl => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [exprFreeOfVarFlat, denote]
    rw [denoteArg_eq_flatArg hΓ hvm c hwf.1.1]
    dsimp only [exprFreeOfVarL]
    rw [exprFreeOfVarFlat_eq h x t hΓ hΔ hvm hlm hwf.1.2 nv nl,
      exprFreeOfVarFlat_eq h x e hΓ hΔ hvm hlm hwf.2 nv nl]
  | .jump (ts := ts) j args, Γ, Δ, vs, ls, vd, ve, le, hΓ, hΔ, hvm, hlm, hwf, nv, nl => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [exprFreeOfVarFlat, denote]
    rw [flatLabel_lookupL_eq hΔ hlm (checkJump_eq_true_iff.mp hwf.1),
      denoteArgs_eq_flatArgs hΓ hvm args hwf.2]
    rfl
  | .ret vs', Γ, _, vs, _, vd, ve, _, hΓ, _, hvm, _, hwf, _, _ => by
    dsimp only [exprFreeOfVarFlat, denote]
    rw [denoteArgs_eq_flatArgs hΓ hvm vs' hwf]; rfl
  | .exit f args, Γ, _, vs, _, vd, ve, _, hΓ, _, hvm, _, hwf, _, _ => by
    dsimp only [exprFreeOfVarFlat, denote]
    rw [denoteArgs_eq_flatArgs hΓ hvm args hwf]; rfl
  | .hlt, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | .group (sig := sig) bodies k, Γ, Δ, vs, ls, vd, ve, le, hΓ, hΔ, hvm, hlm, hwf, nv, nl => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [exprFreeOfVarFlat, denote, exprFreeOfVarL]
    have hΔ' := CtxTypes.push (Tup.levels sig nl) hΔ
    have hlm' := listLblMatch_pushLLevels (sig := sig) (nl := nl) hlm
    rw [exprFreeOfVarFlat_eq h x k hΓ hΔ' hvm hlm' hwf.2 nv (nl + sig.length),
      blocksFreeOfVarFlat_eq h x bodies hΓ hΔ' hvm hlm' hwf.1 nv (nl + sig.length)]

private theorem blocksFreeOfVarFlat_eq {I : Isa} (h : I.Hints) (x : Nat) {rs : List Ty} :
    {sig : List (List Ty)} → (tb : TBlocks rs sig) → {Γ : List Ty} → {Δ : List (List Ty)} →
    {vs : List ((t : Ty) × VNat t)} → {ls : List ((ts : List Ty) × LNat ts)} →
    {vd : Nat} → {ve : Trie Nat} → {le : List Nat} →
    CtxTypes Γ vs → CtxTypes Δ ls →
    TrieProjMatch (fun _ y => y) vd ve vs → ListLblMatch le ls →
    tb.wfCheck Γ Δ = true →
    ∀ nv nl,
      blocksFreeOfVarFlat h x tb vd ve le nv nl =
        blocksFreeOfVarL h x (denoteB VNat LNat tb vs ls) nv nl
  | _, .nil, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | _, .cons (ts := ts) b bs, Γ, Δ, vs, ls, vd, ve, le, hΓ, hΔ, hvm, hlm, hwf, nv, nl => by
    dsimp only [TBlocks.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [blocksFreeOfVarFlat, denoteB, blocksFreeOfVarL]
    rw [exprFreeOfVarFlat_eq h x b (CtxTypes.push (Tup.levels ts nv) hΓ) hΔ
      (trieProjMatch_insertVLevels (ts := ts) (nv := nv) hvm) hlm hwf.1 (nv + ts.length) nl,
      blocksFreeOfVarFlat_eq h x bs hΓ hΔ hvm hlm hwf.2 nv nl]
end

private theorem loadSextNextFlat_eq {rs : List Ty} (I : Isa) (h : I.Hints)
    {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((t : Ty) × VNat t)} {ls : List ((ts : List Ty) × LNat ts)}
    {vDepth : Nat} {vEnv : Trie Nat} {lEnv : List Nat}
    (hΓ : CtxTypes Γ vs) (hΔ : CtxTypes Δ ls)
    (hvm : TrieProjMatch (fun _ x => x) vDepth vEnv vs) (hlm : ListLblMatch lEnv ls)
    (nv ip : Nat) (st : SymState I) (t : Ty) (a : Arg VNat i64)
    (k : TFlat rs) (hwf : k.wfCheck (t :: Γ) Δ = true) :
    loadSextNextFlat I h (vDepth + 1) (vEnv.insert vDepth nv) lEnv nv ip st t a k =
      loadSextNext I h nv ip st t a (denote VNat LNat k (⟨t, nv⟩ :: vs) ls) := by
  let vs1 : List ((u : Ty) × VNat u) := ⟨t, nv⟩ :: vs
  have hΓ1 : CtxTypes (t :: Γ) vs1 := CtxTypes.cons (a := t) (v := (nv : VNat t)) hΓ
  have hvm1 : TrieProjMatch (fun _ x => x) (vDepth + 1) (vEnv.insert vDepth nv) vs1 :=
    hvm.cons t (nv : VNat t)
  delta loadSextNextFlat; dsimp only
  cases k with
  | let_ op k2 =>
    rename_i ts
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    delta loadSextNext; dsimp only [denote]
    rw [denoteArgs_eq_flatArgs hΓ1 hvm1 op.args hwf.1]
    dsimp only [flatOp]
    have hΓ2 := CtxTypes.push (Tup.levels ts (nv + 1)) hΓ1
    have hvm2 := trieProjMatch_insertVLevels (ts := ts) (nv := nv + 1) hvm1
    let vs2 := pushTup (Tup.levels ts (nv + 1)) vs1
    refine congr (congrArg (· || ·) ?_) ?_
    · apply congrArg (isGprTy I t && ·)
      apply congrArg (_ || ·)
      apply congrArg (_ && ·)
      cases hk2 : k2 with
      | jnz c tt ee =>
        have hwf2 := hwf.2
        rw [hk2] at hwf2
        dsimp only [TFlat.wfCheck] at hwf2; simp only [Bool.and_eq_true] at hwf2
        cases c with
        | imm _ => dsimp only [denote, denoteArg]; try rfl
        | var cx =>
          dsimp only [denote]
          rw [denoteArg_eq_flatArg hΓ2 hvm2 (.var cx) hwf2.1.1]
          dsimp only [flatArg]
          apply congrArg (_ && ·)
          refine congr (congrArg (· || ·) ?_) ?_
          · rw [jumpAvoidsFlat_eq h nv hΓ2 hΔ hvm2 hlm tt hwf2.1.2]
            apply congrArg (_ && ·)
            have hwe := hwf2.2
            cases hee : ee with
            | let_ op3 _ =>
              rw [hee] at hwe
              dsimp only [TFlat.wfCheck] at hwe; simp only [Bool.and_eq_true] at hwe
              dsimp only [denote]
              rw [denoteArgs_eq_flatArgs hΓ2 hvm2 op3.args hwe.1]
              rfl
            | _ => flat_miss_var true, false, true, hee, ee, vs2, ls
          · rw [jumpAvoidsFlat_eq h nv hΓ2 hΔ hvm2 hlm ee hwf2.2]
            apply congrArg (_ && ·)
            have hwt := hwf2.1.2
            cases htt : tt with
            | let_ op3 _ =>
              rw [htt] at hwt
              dsimp only [TFlat.wfCheck] at hwt; simp only [Bool.and_eq_true] at hwt
              dsimp only [denote]
              rw [denoteArgs_eq_flatArgs hΓ2 hvm2 op3.args hwt.1]
              rfl
            | _ => flat_miss_var true, false, true, htt, tt, vs2, ls
      | _ => flat_miss_var true, true, false, hk2, k2, vs2, ls
    · apply congrArg
        (((vecWidth? I t).isSome && (I.vec.vffmaMem?.isSome || I.vec.vfcvtMem?.isSome)) && ·)
      apply congrArg (_ && ·)
      exact exprFreeOfVarFlat_eq h nv k2 hΓ2 hΔ hvm2 hlm hwf.2 (nv + 1 + ts.length) 0
  | _ =>
    simp only [Bool.or_self, Bool.and_false]
    refine denote_miss_const true false true (loadSextNext I h nv ip st t a) false
      (fun e he => by
        cases e <;>
          first
          | (delta loadSextNext; dsimp only; simp only [Bool.or_self, Bool.and_false]; done)
          | cases he) ?_
    first | rfl | trivial

private theorem deferExtraNextFlat_eq {rs : List Ty} (I : Isa) (h : I.Hints) (fn : Sym)
    {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((t : Ty) × VNat t)} {ls : List ((ts : List Ty) × LNat ts)}
    {vd' : Nat} {ve' : Trie Nat} {le : List Nat}
    (hΓ : CtxTypes Γ vs) (hΔ : CtxTypes Δ ls)
    (hvm : TrieProjMatch (fun _ x => x) vd' ve' vs) (hlm : ListLblMatch le ls)
    (nv nl ip : Nat) (st1 : SymState I) {ts : List Ty} (op : Op VNat ts)
    (k : TFlat rs) (hwf : k.wfCheck Γ Δ = true) :
    deferExtraNextFlat I h fn vd' ve' le nv nl ip st1 op k =
      deferExtraNext I h fn nv nl ip st1 op (denote VNat LNat k vs ls) := by
  delta deferExtraNextFlat deferExtraNext
  apply ite_congr_else
  cases ts with
  | nil => cases k <;> rfl
  | cons t0 ts' =>
    cases ts' with
    | cons _ _ => cases t0 <;> cases k <;> rfl
    | nil =>
      cases t0 with
      | float _ | pair _ _ => cases k <;> rfl
      | bool =>
        cases hk : k with
        | let_ op2 k2 =>
          rename_i ts2
          rw [hk] at hwf
          dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
          dsimp only [denote]
          rw [denoteArgs_eq_flatArgs hΓ hvm op2.args hwf.1]
          have hk2 := exprFreeOfVarFlat_eq h nv k2 (CtxTypes.push (Tup.levels ts2 (nv + 1)) hΓ) hΔ
            (trieProjMatch_insertVLevels (ts := ts2) (nv := nv + 1) hvm) hlm hwf.2
            (nv + 1 + ts2.length) nl
          dsimp only [flatOp]; rw [hk2]; rfl
        | _ => flat_miss_var true, false, true, hk, k, vs, ls
      | bits w0 =>
        cases hk : k with
        | let_ op2 k2 =>
          rename_i ts2
          rw [hk] at hwf
          dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
          dsimp only [denote]
          rw [denoteArgs_eq_flatArgs hΓ hvm op2.args hwf.1]
          dsimp only [flatOp]
          apply ite_congr_else
          have hΓ2 := CtxTypes.push (Tup.levels ts2 (nv + 1)) hΓ
          have hvm2 := trieProjMatch_insertVLevels (ts := ts2) (nv := nv + 1) hvm
          refine congr (congrArg (· || ·) ?_) ?_
          · have hk2 := exprFreeOfVarFlat_eq h nv k2 hΓ2 hΔ hvm2 hlm hwf.2
              (nv + 1 + ts2.length) nl
            rw [hk2]; rfl
          · cases ts2 with
            | nil => rfl
            | cons tb ts2' =>
              cases ts2' with
              | cons _ _ => cases tb <;> rfl
              | nil =>
                cases tb with
                | bits _ | float _ | pair _ _ => rfl
                | bool =>
                  cases signShiftVar? op with
                  | none => rfl
                  | some wx =>
                    rcases wx with ⟨w, x⟩
                    cases hk2 : k2 with
                    | jnz c t e =>
                      cases c with
                      | imm _ => dsimp only [denote, denoteArg]
                      | var cx =>
                        rw [hk2] at hwf
                        dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
                        dsimp only [denote]
                        rw [denoteArg_eq_flatArg hΓ2 hvm2 (.var cx) hwf.2.1.1]
                        dsimp only [flatArg]
                        have ht := exprFreeOfVarFlat_eq h nv t hΓ2 hΔ hvm2 hlm
                          hwf.2.1.2 (nv + 2) (nl + 1)
                        have he := exprFreeOfVarFlat_eq h nv e hΓ2 hΔ hvm2 hlm
                          hwf.2.2 (nv + 2) (nl + 1)
                        simp only [List.length_singleton] at ht he ⊢
                        rw [ht, he]; rfl
                    | _ =>
                      dsimp only
                      flat_miss_var true, true, false, hk2, k2,
                        (pushTup (Tup.levels [.bool] (nv + 1)) vs), ls
        | _ => flat_miss_var true, false, true, hk, k, vs, ls

private theorem blockTrampoline?Flat_eq {rs : List Ty} (I : Isa) (h : I.Hints)
    (defs : Trie DefFact) (vw : Trie SlotWidth) (lid nv ip : Nat)
    {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((t : Ty) × VNat t)} {ls : List ((ts : List Ty) × LNat ts)}
    {vDepth : Nat} {vEnv : Trie Nat} {lEnv : List Nat}
    (hΓ : CtxTypes Γ vs) (hΔ : CtxTypes Δ ls)
    (hvm : TrieProjMatch (fun _ x => x) vDepth vEnv vs) (hlm : ListLblMatch lEnv ls)
    (ts : List Ty) (b : TFlat rs) (hwf : b.wfCheck (pushTypes ts Γ) Δ = true) :
    blockTrampoline?Flat I h defs vw lid vDepth vEnv lEnv nv ip ts b =
      blockTrampoline? I h defs vw lid nv ip (ts := ts)
        (fun xs => denote VNat LNat b (pushTup xs vs) ls) := by
  dsimp only [blockTrampoline?Flat, blockTrampoline?]
  cases h.entry.find? lid with
  | none => rfl
  | some en =>
    dsimp only
    apply ite_congr_else
    cases buildEntryBaseZ I h.nslots vw en.live en.liveZ
        { regs := [], slots := .empty, defs := defs, vecWidths := vw } with
    | none => rfl
    | some baseSt =>
      dsimp only
      cases bindBlockParamsZ I h.nslots ts en.ploc en.plocZ nv baseSt with
      | none => rfl
      | some initSt =>
        dsimp only
        have hΓ' := CtxTypes.push (Tup.levels ts nv) hΓ
        have hvm' := trieProjMatch_insertVLevels (ts := ts) (nv := nv) hvm
        cases hb : b with
        | jump j' args' =>
          rw [hb] at hwf
          dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
          have hj := checkJump_eq_true_iff.mp hwf.1
          dsimp only [denote]
          rw [flatLabel_lookupL_eq hΔ hlm hj, denoteArgs_eq_flatArgs hΓ' hvm' args' hwf.2]
          rfl
        | _ => flat_miss_var false, true, true, hb, b, (pushTup (Tup.levels ts nv) vs), ls

private theorem collectRawFwdsFlat_eq {rs : List Ty} (I : Isa) (h : I.Hints)
    (defs : Trie DefFact) (vw : Trie SlotWidth) (fwd : Trie Nat) (fwdTgts : Trie Bool)
    {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((t : Ty) × VNat t)} {ls : List ((ts : List Ty) × LNat ts)}
    {vDepth : Nat} {vEnv : Trie Nat} {lEnv : List Nat}
    (hΓ : CtxTypes Γ vs) (hΔ : CtxTypes Δ ls)
    (hvm : TrieProjMatch (fun _ x => x) vDepth vEnv vs) (hlm : ListLblMatch lEnv ls) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) → bodies.wfCheck Γ Δ = true →
    ∀ lid nv nl ip raw lids,
      collectRawFwdsFlat I h defs vw fwd fwdTgts vDepth vEnv lEnv bodies
          lid nv nl ip raw lids =
        collectRawFwds I h defs vw fwd fwdTgts (denoteB VNat LNat bodies vs ls)
          lid nv nl ip raw lids
  | _, .nil, _, _, _, _, _, _, _ => rfl
  | _, .cons (ts := ts) b bs, hwf, lid, nv, nl, ip, raw, lids => by
    dsimp only [TBlocks.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [collectRawFwdsFlat, denoteB, collectRawFwds]
    rw [blockTrampoline?Flat_eq I h defs vw lid nv ip hΓ hΔ hvm hlm ts b hwf.1,
      exprIpCountFlat_eq b (CtxTypes.push (Tup.levels ts nv) hΓ) hΔ hwf.1 (nv + ts.length) nl]
    exact collectRawFwdsFlat_eq I h defs vw fwd fwdTgts hΓ hΔ hvm hlm bs hwf.2
      (lid + 1) _ _ _ _ _

private theorem findGroupFwdsFlat_eq {rs : List Ty} (I : Isa) (h : I.Hints) (st : SymState I)
    {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((t : Ty) × VNat t)} {ls : List ((ts : List Ty) × LNat ts)}
    {vDepth : Nat} {vEnv : Trie Nat} {lEnv : List Nat}
    (hΓ : CtxTypes Γ vs) (hΔ : CtxTypes Δ ls)
    (hvm : TrieProjMatch (fun _ x => x) vDepth vEnv vs) (hlm : ListLblMatch lEnv ls)
    {sig : List (List Ty)} (bodies : TBlocks rs sig) (k : TFlat rs)
    (hwb : bodies.wfCheck Γ (pushTypes sig Δ) = true)
    (hwk : k.wfCheck Γ (pushTypes sig Δ) = true)
    (nv nl ip : Nat) (fwd : Trie Nat) (fwdTgts : Trie Bool) :
    findGroupFwdsFlat I h st vDepth vEnv (pushLLevels sig nl lEnv) bodies k nv nl ip fwd fwdTgts =
      findGroupFwds I h st (denoteB VNat LNat bodies vs (pushTup (Tup.levels sig nl) ls))
        (denote VNat LNat k vs (pushTup (Tup.levels sig nl) ls)) nv nl ip fwd fwdTgts := by
  have hΔ' := CtxTypes.push (Tup.levels sig nl) hΔ
  have hlm' := listLblMatch_pushLLevels (sig := sig) (nl := nl) hlm
  dsimp only [findGroupFwdsFlat, findGroupFwds]
  have hk := exprIpCountFlat_eq k hΓ hΔ' hwk nv (nl + sig.length)
  have hc := collectRawFwdsFlat_eq I h st.defs st.vecWidths fwd fwdTgts hΓ hΔ' hvm hlm' bodies hwb
    nl (exprIpCountFlat k nv (nl + sig.length)).1 (exprIpCountFlat k nv (nl + sig.length)).2.1
    (ip + (exprIpCountFlat k nv (nl + sig.length)).2.2) .empty []
  rw [hk] at hc
  rw [hk, hc]
  rfl

private theorem ccmpStepArm?Flat_eq {rs : List Ty} (I : Isa) (h : I.Hints) (ipJump : Nat)
    (st : SymState I) (targetJ : Nat) (brCond : I.Cond) (coStep : CmpOp)
    {w : Nat} (a b : Arg VNat (.bits w))
    {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((t : Ty) × VNat t)} {ls : List ((ts : List Ty) × LNat ts)}
    {vDepth : Nat} {vEnv : Trie Nat} {lEnv : List Nat}
    (hΓ : CtxTypes Γ vs) (hΔ : CtxTypes Δ ls)
    (hvm : TrieProjMatch (fun _ x => x) vDepth vEnv vs) (hlm : ListLblMatch lEnv ls)
    (jumpArm : TFlat rs) (hwf : jumpArm.wfCheck Γ Δ = true) :
    ccmpStepArm?Flat I h ipJump st targetJ brCond coStep a b vDepth vEnv lEnv jumpArm =
      ccmpStepArm? I h ipJump st targetJ brCond coStep a b (denote VNat LNat jumpArm vs ls) := by
  dsimp only [ccmpStepArm?Flat, ccmpStepArm?]
  cases !preEmpty h ipJump with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hpk : ccmpPickStep I st brCond coStep a b with
    | none => rfl
    | some p =>
      dsimp only [Option.bind]
      rw [zeroMoveJump?Flat_eq I h ipJump _ hΓ hΔ hvm hlm jumpArm hwf]
      rfl

private theorem ccmpPickArms?Flat_eq {rs : List Ty} (I : Isa) (h : I.Hints) (nv nl ipJnz : Nat)
    (st : SymState I) (targetJ : Nat) (brCond : I.Cond) (co : CmpOp)
    {w : Nat} (a b : Arg VNat (.bits w))
    {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((t : Ty) × VNat t)} {ls : List ((ts : List Ty) × LNat ts)}
    {vDepth : Nat} {vEnv : Trie Nat} {lEnv : List Nat}
    (hΓ : CtxTypes Γ vs) (hΔ : CtxTypes Δ ls)
    (hvm : TrieProjMatch (fun _ x => x) vDepth vEnv vs) (hlm : ListLblMatch lEnv ls)
    (t e : TFlat rs) (hwt : t.wfCheck Γ Δ = true) (hwe : e.wfCheck Γ Δ = true) :
    ccmpPickArms?Flat I h nv nl ipJnz st targetJ brCond co a b vDepth vEnv lEnv t e =
      ccmpPickArms? I h nv nl ipJnz st targetJ brCond co a b
        (denote VNat LNat t vs ls) (denote VNat LNat e vs ls) := by
  dsimp only [ccmpPickArms?Flat, ccmpPickArms?]
  rw [jnzIpTFlat_eq hΓ hΔ nv nl ipJnz t e hwt hwe,
    ccmpStepArm?Flat_eq I h _ st targetJ brCond co a b hΓ hΔ hvm hlm t hwt,
    ccmpStepArm?Flat_eq I h (ipJnz + 1) st targetJ brCond co.neg a b hΓ hΔ hvm hlm e hwe]

private theorem ccmpCanStep?Flat_eq {rs : List Ty} (I : Isa) (h : I.Hints) (nv nl ip : Nat)
    (st : SymState I) {targetJ : Nat} {brCond : I.Cond} {reqNonCb : Bool}
    {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((t : Ty) × VNat t)} {ls : List ((ts : List Ty) × LNat ts)}
    {vDepth : Nat} {vEnv : Trie Nat} {lEnv : List Nat}
    (hΓ : CtxTypes Γ vs) (hΔ : CtxTypes Δ ls)
    (hvm : TrieProjMatch (fun _ x => x) vDepth vEnv vs) (hlm : ListLblMatch lEnv ls)
    (tf : TFlat rs) (hwf : tf.wfCheck Γ Δ = true) :
    ccmpCanStep?Flat I h nv nl ip st targetJ brCond reqNonCb vDepth vEnv lEnv tf =
      ccmpCanStep? I h nv nl ip st targetJ brCond reqNonCb (denote VNat LNat tf vs ls) := by
  cases tf with
  | let_ op k =>
    rename_i ts
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [denote]
    rw [denoteArgs_eq_flatArgs hΓ hvm op.args hwf.1]
    cases ts with
    | nil => rfl
    | cons t0 ts0 =>
      cases t0 <;> try rfl
      cases ts0 with
      | cons _ _ => rfl
      | nil =>
        have hΓ' := CtxTypes.push (Tup.levels [.bool] nv) hΓ
        have hvm' := trieProjMatch_insertVLevels (ts := [.bool]) (nv := nv) hvm
        dsimp only [List.length_cons, List.length_nil, Nat.zero_add, insertVLevels,
          Tup.levels, pushTup] at hΓ' hvm'
        cases hk : k with
        | jnz c t e =>
          have hwf2 := hwf.2
          rw [hk] at hwf2
          dsimp only [TFlat.wfCheck] at hwf2; simp only [Bool.and_eq_true] at hwf2
          cases c with
          | imm _ =>
            dsimp only [ccmpCanStep?Flat, ccmpCanStep?, denote, denoteArg, Tup.levels, pushTup]
          | var cx =>
            dsimp only [ccmpCanStep?Flat, ccmpCanStep?, flatOp, denote, Tup.levels, pushTup]
            rw [denoteArg_eq_flatArg hΓ' hvm' (.var cx) hwf2.1.1]
            dsimp only [flatArg]
            cases ccmpAsCmp? op.code (flatArgs vDepth vEnv op.args) with
            | none => rfl
            | some p =>
              dsimp only
              rw [ccmpPickArms?Flat_eq I h (nv + 1) nl (ip + 1) st targetJ brCond p.2.1
                p.2.2.1 p.2.2.2 hΓ' hΔ hvm' hlm t e hwf2.1.2 hwf2.2]
              rfl
        | _ =>
          dsimp only [ccmpCanStep?Flat, ccmpCanStep?, Tup.levels, pushTup]
          flat_miss_var true, true, false, hk, k, (⟨.bool, nv⟩ :: vs), ls
  | jnz c t e =>
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    cases c with
    | imm _ => dsimp only [denote, denoteArg]; rfl
    | var cx =>
      dsimp only [ccmpCanStep?Flat, ccmpCanStep?, denote]
      rw [denoteArg_eq_flatArg hΓ hvm (.var cx) hwf.1.1]
      dsimp only [flatArg]
      cases st.defs.find? (flatVar vDepth vEnv cx) with
      | none => rfl
      | some df =>
        cases df with
        | cmpZeroVar co w y =>
          dsimp only
          rw [ccmpPickArms?Flat_eq I h nv nl ip st targetJ brCond co (.var y) (.imm 0#w)
            hΓ hΔ hvm hlm t e hwf.1.2 hwf.2]
          rfl
        | _ => rfl
  | _ =>
    dsimp only [ccmpCanStep?Flat]
    flat_miss true, false, false, (ccmpCanStep? I h nv nl ip st targetJ brCond reqNonCb), false

private theorem ccmpStart?Flat_eq {rs : List Ty} (I : Isa) (h : I.Hints) (nv nl ip : Nat)
    (st1 : SymState I) (cond : JnzCond I)
    {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((t : Ty) × VNat t)} {ls : List ((ts : List Ty) × LNat ts)}
    {vDepth : Nat} {vEnv : Trie Nat} {lEnv : List Nat}
    (hΓ : CtxTypes Γ vs) (hΔ : CtxTypes Δ ls)
    (hvm : TrieProjMatch (fun _ x => x) vDepth vEnv vs) (hlm : ListLblMatch lEnv ls)
    (t e : TFlat rs) (hwt : t.wfCheck Γ Δ = true) (hwe : e.wfCheck Γ Δ = true) :
    ccmpStart?Flat I h nv nl ip st1 cond vDepth vEnv lEnv t e =
      ccmpStart? I h nv nl ip st1 cond (denote VNat LNat t vs ls) (denote VNat LNat e vs ls) := by
  dsimp only [ccmpStart?Flat, ccmpStart?]
  cases I.gpr.ccmp?.isNone with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases ccmpStartCond? I cond with
    | none => rfl
    | some p =>
      dsimp only [Option.bind]
      rw [jnzIpTFlat_eq hΓ hΔ nv nl ip t e hwt hwe]
      simp only [
        zeroMoveJump?Flat_eq I h _ (ccmpKillState I st1 p.2.2.1) hΓ hΔ hvm hlm t hwt,
        ccmpCanStep?Flat_eq I h nv (nl + 1) (ip + 1) (ccmpKillState I st1 p.2.2.1)
          hΓ hΔ hvm hlm e hwe,
        zeroMoveJump?Flat_eq I h (ip + 1) (ccmpKillState I st1 p.2.2.1) hΓ hΔ hvm hlm e hwe,
        ccmpCanStep?Flat_eq I h nv (nl + 1) (ip + 2) (ccmpKillState I st1 p.2.2.1)
          hΓ hΔ hvm hlm t hwt]
      rfl

private theorem ccmpTailJcc?Flat_eq {rs : List Ty} (I : Isa) (h : I.Hints) (fn : Sym)
    (nv nl ip ipEx : Nat) (st1 : SymState I) (br1 : I.Cond) (targetJ : Nat)
    (ft : Option Nat) (fwd : Trie Nat)
    {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((t : Ty) × VNat t)} {ls : List ((ts : List Ty) × LNat ts)}
    {vDepth : Nat} {vEnv : Trie Nat} {lEnv : List Nat}
    (hΓ : CtxTypes Γ vs) (hΔ : CtxTypes Δ ls)
    (hvm : TrieProjMatch (fun _ x => x) vDepth vEnv vs) (hlm : ListLblMatch lEnv ls)
    (rest : TFlat rs) (hwf : rest.wfCheck Γ Δ = true) :
    ccmpTailJcc?Flat I h fn nv nl ip ipEx st1 br1 targetJ ft fwd vDepth vEnv lEnv rest =
      ccmpTailJcc? I h fn nv nl ip ipEx st1 br1 targetJ ft fwd (denote VNat LNat rest vs ls) := by
  dsimp only [ccmpTailJcc?Flat, ccmpTailJcc?]
  rw [zeroMoveJump?Flat_eq I h ip st1 hΓ hΔ hvm hlm rest hwf]

/-! ## 3. Core Mutual Simulation & `Rega.lowerFlatFn_eq_lowerFn` -/

mutual
private theorem flatUsesYmm_eq {rs : List Ty} :
    (tf : TFlat rs) → {Γ : List Ty} → {Δ : List (List Ty)} →
    {vs : List ((t : Ty) × (fun _ => Unit) t)} →
    {ls : List ((ts : List Ty) × (fun _ => Unit) ts)} →
    CtxTypes Γ vs → CtxTypes Δ ls → tf.wfCheck Γ Δ = true →
    flatUsesYmm tf = exprUsesYmm (denote (fun _ => Unit) (fun _ => Unit) tf vs ls)
  | .let_ (ts := ts) op k, _, _, vs, ls, hΓ, hΔ, hwf => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    obtain ⟨args', ha⟩ := Option.isSome_iff_exists.1 (denoteArgs_isSome_of_checkArgs hΓ hwf.1)
    dsimp only [flatUsesYmm, denote]; rw [ha]; dsimp only [exprUsesYmm]
    rw [flatUsesYmm_eq k (CtxTypes.push (Tup.units ts) hΓ) hΔ hwf.2]
  | .roAddr _ k, _, _, _, _, hΓ, hΔ, hwf | .fnAddr _ k, _, _, _, _, hΓ, hΔ, hwf => by
    dsimp only [TFlat.wfCheck] at hwf
    dsimp only [flatUsesYmm, denote, exprUsesYmm]
    rw [flatUsesYmm_eq k (.cons hΓ) hΔ hwf]
  | .load t a k, _, _, vs, ls, hΓ, hΔ, hwf => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    obtain ⟨a', ha⟩ := Option.isSome_iff_exists.1 (denoteArg_isSome_of_checkArg hΓ hwf.1)
    dsimp only [flatUsesYmm, denote]; rw [ha]; dsimp only [exprUsesYmm]
    rw [flatUsesYmm_eq k (.cons hΓ) hΔ hwf.2]
  | .store v a k, _, _, vs, ls, hΓ, hΔ, hwf => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    obtain ⟨v', hv⟩ := Option.isSome_iff_exists.1 (denoteArg_isSome_of_checkArg hΓ hwf.1.1)
    obtain ⟨a', ha⟩ := Option.isSome_iff_exists.1 (denoteArg_isSome_of_checkArg hΓ hwf.1.2)
    dsimp only [flatUsesYmm, denote]; rw [hv, ha]; dsimp only [exprUsesYmm]
    rw [flatUsesYmm_eq k hΓ hΔ hwf.2]
  | .call f bs args k _, _, _, vs, ls, hΓ, hΔ, hwf => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    obtain ⟨args', ha⟩ := Option.isSome_iff_exists.1 (denoteArgs_isSome_of_checkArgs hΓ hwf.1)
    dsimp only [flatUsesYmm, denote]; rw [ha]; dsimp only [exprUsesYmm]
    rw [flatUsesYmm_eq k (CtxTypes.push (Tup.units bs) hΓ) hΔ hwf.2]
  | .callTable tbl bs idx args k, _, _, vs, ls, hΓ, hΔ, hwf => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    obtain ⟨idx', hi⟩ := Option.isSome_iff_exists.1 (denoteArg_isSome_of_checkArg hΓ hwf.1.1)
    obtain ⟨args', ha⟩ := Option.isSome_iff_exists.1 (denoteArgs_isSome_of_checkArgs hΓ hwf.1.2)
    dsimp only [flatUsesYmm, denote]; rw [hi, ha]; dsimp only [exprUsesYmm]
    rw [flatUsesYmm_eq k (CtxTypes.push (Tup.units bs) hΓ) hΔ hwf.2]
  | .callInd fn bs args k, _, _, vs, ls, hΓ, hΔ, hwf => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    obtain ⟨fn', hf⟩ := Option.isSome_iff_exists.1 (denoteArg_isSome_of_checkArg hΓ hwf.1.1)
    obtain ⟨args', ha⟩ := Option.isSome_iff_exists.1 (denoteArgs_isSome_of_checkArgs hΓ hwf.1.2)
    dsimp only [flatUsesYmm, denote]; rw [hf, ha]; dsimp only [exprUsesYmm]
    rw [flatUsesYmm_eq k (CtxTypes.push (Tup.units bs) hΓ) hΔ hwf.2]
  | .stackalloc _ _ ts body k, Γ, _, vs, _, hΓ, hΔ, hwf => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [flatUsesYmm, denote, exprUsesYmm]
    have hΓb : CtxTypes (i64 :: Γ) (⟨i64, (() : (fun _ => Unit) i64)⟩ :: vs) := .cons hΓ
    have hΔb : CtxTypes [ts] ([⟨ts, (() : (fun _ => Unit) ts)⟩] :
        List ((ts' : List Ty) × (fun _ => Unit) ts')) := .cons .nil
    rw [flatUsesYmm_eq body hΓb hΔb hwf.1,
      flatUsesYmm_eq k (CtxTypes.push (Tup.units ts) hΓ) hΔ hwf.2]
  | .jnz c t e, _, _, vs, ls, hΓ, hΔ, hwf => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    obtain ⟨c', hc⟩ := Option.isSome_iff_exists.1 (denoteArg_isSome_of_checkArg hΓ hwf.1.1)
    dsimp only [flatUsesYmm, denote]; rw [hc]; dsimp only [exprUsesYmm]
    rw [flatUsesYmm_eq t hΓ hΔ hwf.1.2, flatUsesYmm_eq e hΓ hΔ hwf.2]
  | .jump j args, _, _, vs, ls, hΓ, hΔ, hwf => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    obtain ⟨j', hj⟩ := Option.isSome_iff_exists.1 (lookupL_isSome_of_check hΔ hwf.1)
    obtain ⟨args', ha⟩ := Option.isSome_iff_exists.1 (denoteArgs_isSome_of_checkArgs hΓ hwf.2)
    dsimp only [flatUsesYmm, denote]; rw [hj, ha]; rfl
  | .ret vs', _, _, vs, _, hΓ, _, hwf => by
    obtain ⟨vs'', hv⟩ := Option.isSome_iff_exists.1 (denoteArgs_isSome_of_checkArgs hΓ hwf)
    dsimp only [flatUsesYmm, denote]; rw [hv]; rfl
  | .exit f args, _, _, vs, _, hΓ, _, hwf => by
    obtain ⟨args', ha⟩ := Option.isSome_iff_exists.1 (denoteArgs_isSome_of_checkArgs hΓ hwf)
    dsimp only [flatUsesYmm, denote]; rw [ha]; rfl
  | .hlt, _, _, _, _, _, _, _ => rfl
  | .group (sig := sig) bodies k, _, _, vs, ls, hΓ, hΔ, hwf => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [flatUsesYmm, denote, exprUsesYmm]
    rw [flatBlocksUsesYmm_eq bodies hΓ (CtxTypes.push (Tup.units sig) hΔ) hwf.1,
      flatUsesYmm_eq k hΓ (CtxTypes.push (Tup.units sig) hΔ) hwf.2]

private theorem flatBlocksUsesYmm_eq {rs : List Ty} :
    {sig : List (List Ty)} → (tb : TBlocks rs sig) →
    {Γ : List Ty} → {Δ : List (List Ty)} →
    {vs : List ((t : Ty) × (fun _ => Unit) t)} →
    {ls : List ((ts : List Ty) × (fun _ => Unit) ts)} →
    CtxTypes Γ vs → CtxTypes Δ ls → tb.wfCheck Γ Δ = true →
    flatBlocksUsesYmm tb = blocksUsesYmm (denoteB (fun _ => Unit) (fun _ => Unit) tb vs ls)
  | _, .nil, _, _, _, _, _, _, _ => rfl
  | _, .cons (ts := ts) b bs, _, _, vs, ls, hΓ, hΔ, hwf => by
    dsimp only [TBlocks.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [flatBlocksUsesYmm, denoteB, blocksUsesYmm]
    rw [flatUsesYmm_eq b (CtxTypes.push (Tup.units ts) hΓ) hΔ hwf.1,
      flatBlocksUsesYmm_eq bs hΓ hΔ hwf.2]
end

private theorem flatFnUsesYmm_eq {R V C : Type} (h : Hints R V C) (f : TFlatFn)
    (hwf : f.wfCheck = true) :
    flatFnUsesYmm h f = fnUsesYmm h f.toFn := by
  dsimp only [flatFnUsesYmm, fnUsesYmm, TFlatFn.toFn, denoteFunc]
  rw [flatUsesYmm_eq f.body (CtxTypes.push (Tup.units f.as) .nil) .nil hwf]

private theorem lowerExpr_let_rfl {I : Isa} {h : I.Hints} {E : Ext} {tables : List CallTable}
    {usesYmm : Bool} {spCur : Nat} {fn : Sym} {rs ts : List Ty}
    (op : Op VNat ts) (k : Tup VNat ts → Expr VNat LNat rs) (nv nl ip : Nat)
    (st : SymState I) (ft : Option Nat) (fwd : Trie Nat) (fwdTgts : Trie Bool) :
    lowerExpr I h E fn (.let_ op k) nv nl ip st ft fwd fwdTgts tables usesYmm spCur =
      (match stepPre I h ip st with
       | none => Except.error "let: pre"
       | some (mc, st1) =>
         let k' := k (Tup.levels ts nv)
         let df := deferJnzNext I h fn nv nl ip st1 op k' || deferLeaNext I h nv ip st1 op k' ||
           deferExtraNext I h fn nv nl ip st1 op k'
         match lowerOp I h nv ip st1 op df (h.mulHiIps.getD ip false) with
         | none => Except.error "let: op"
         | some (c1, st2) => prepend (mc ++ c1)
             (lowerExpr I h E fn k' (nv + ts.length) nl (ip + 1) st2 ft fwd fwdTgts
               tables usesYmm spCur)) := by
  delta lowerExpr lowerExpr._f; rfl

private theorem lowerExpr_stackalloc_rfl {I : Isa} {h : I.Hints} {E : Ext} {tables : List CallTable}
    {usesYmm : Bool} {spCur : Nat} {fn : Sym} {rs ts : List Ty}
    (size align : Nat) (body : VNat i64 → LNat ts → Expr VNat LNat rs)
    (k : Tup VNat ts → Expr VNat LNat rs) (nv nl ip : Nat)
    (st : SymState I) (ft : Option Nat) (fwd : Trie Nat) (fwdTgts : Trie Bool) :
    lowerExpr I h E fn (.stackalloc size align body k) nv nl ip st ft fwd fwdTgts
        tables usesYmm spCur =
      (match stepPre I h ip st with
       | none => Except.error "stackalloc: pre"
       | some (mc, st1) =>
         match I.frame.spOff? with
         | none => Except.error "stackalloc: target"
         | some spOffFn =>
           if !(E.hasStackAlloc && checkStackAllocOk size align && I.isLegalTy i64) then
             Except.error "stackalloc: ok"
           else
             let relOff := stackAlignUp spCur align
             let spNext := relOff + size
             if !Nat.ble spNext h.allocBytes then Except.error "stackalloc: bounds"
             else match h.dest.find? nv with
               | some (.gpr rd) =>
                 if !(isAllocGpr I h.saved rd && !(I.frame.scratch.contains rd) &&
                     rd != I.frame.sp) then Except.error "stackalloc: dst"
                 else
                   match h.entry.find? nl with
                   | none => Except.error "stackalloc: entry"
                   | some en =>
                     if !entryScopeOk nv en then Except.error "stackalloc: scope"
                     else
                       let stBody : SymState I :=
                         { st1 with
                           regs := (.var nv, .gpr rd) ::
                             killRegs I (rd :: I.frame.scratch) [] FlagMask.none st1.regs
                           memDefs := .empty
                           zeroExt32 := killZeroExt (rd :: I.frame.scratch) st1.zeroExt32
                           flags := none, scrConsts := [], scrAddr := none }
                       match lowerExpr I h E fn (body nv nl) (nv + 1) (nl + 1) (ip + 1)
                           stBody (some nl) .empty .empty tables usesYmm spNext with
                       | Except.error err => Except.error err
                       | Except.ok (cb, nv1, nl1, ip1) =>
                         match buildEntryBaseZ I h.nslots st1.vecWidths en.live en.liveZ
                             { regs := [], slots := .empty, defs := st1.defs,
                               vecWidths := st1.vecWidths } with
                         | none => Except.error "stackalloc: live"
                         | some baseSt =>
                           match bindBlockParamsZ I h.nslots ts en.ploc en.plocZ nv1 baseSt with
                           | none => Except.error "stackalloc: plocs"
                           | some initSt =>
                             let ptrOff :=
                               if h.allocBytes == 0 then 0 else 8 * h.slabBaseSlot + relOff
                             prepend (mc ++ spOffFn rd ptrOff ++ cb ++
                                 [I.frame.label (lname fn nl)])
                               (lowerExpr I h E fn (k (Tup.levels ts nv1)) (nv1 + ts.length)
                                 nl1 ip1 initSt ft fwd fwdTgts tables usesYmm spCur)
               | _ => Except.error "stackalloc: dst") := by
  delta lowerExpr lowerExpr._f; rfl

mutual
/-- Structural simulation equating `Rega.lowerFlatExpr` on `tf` with `Rega.lowerExpr` on
`denote VNat LNat tf vs ls` under well-formedness and environment correspondence. -/
private theorem lowerFlatExpr_eq (I : Isa) (h : I.Hints) (E : Ext) (fn : Sym)
    {tables : List CallTable} {usesYmm : Bool} {rs : List Ty} :
    (tf : TFlat rs) → {Γ : List Ty} → {Δ : List (List Ty)} →
    {vs : List ((t : Ty) × VNat t)} → {ls : List ((ts : List Ty) × LNat ts)} →
    {vDepth : Nat} → {vEnv : Trie Nat} → {lEnv : List Nat} →
    CtxTypes Γ vs → CtxTypes Δ ls →
    TrieProjMatch (fun _ x => x) vDepth vEnv vs → ListLblMatch lEnv ls →
    tf.wfCheck Γ Δ = true →
    ∀ nv nl ip st ft fwd fwdTgts spCur,
      lowerFlatExpr I h E fn tf vDepth vEnv lEnv nv nl ip st ft fwd fwdTgts tables usesYmm spCur =
        lowerExpr I h E fn (denote VNat LNat tf vs ls) nv nl ip st ft fwd fwdTgts tables
          usesYmm spCur
  | .let_ (ts := ts) op k, Γ, Δ, vs, ls, vDepth, vEnv, lEnv, hΓ, hΔ, hvm, hlm, hwf,
      nv, nl, ip, st, ft, fwd, fwdTgts, spCur => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [lowerFlatExpr, denote]
    rw [denoteArgs_eq_flatArgs hΓ hvm op.args hwf.1]
    dsimp only [flatOp]; rw [lowerExpr_let_rfl]
    cases stepPre I h ip st with
    | none => rfl
    | some p =>
      dsimp only
      have hΓ' := CtxTypes.push (Tup.levels ts nv) hΓ
      have hvm' := trieProjMatch_insertVLevels (ts := ts) (nv := nv) hvm
      rw [deferJnzNextFlat_eq I h fn (ls := ls) hΓ' hvm' nv nl ip p.2 _ k hwf.2,
        deferLeaNextFlat_eq I h (ls := ls) hΓ' hvm' nv ip p.2 _ k hwf.2,
        deferExtraNextFlat_eq I h fn hΓ' hΔ hvm' hlm nv nl ip p.2 _ k hwf.2]
      cases lowerOp I h nv ip p.2 ⟨op.code, flatArgs vDepth vEnv op.args⟩ _
          (h.mulHiIps.getD ip false) with
      | none => rfl
      | some q =>
        dsimp only
        rw [lowerFlatExpr_eq I h E fn k hΓ' hΔ hvm' hlm hwf.2 (nv + ts.length) nl (ip + 1)
          q.2 ft fwd fwdTgts spCur]
  | .roAddr sym k, Γ, Δ, vs, ls, vDepth, vEnv, lEnv, hΓ, hΔ, hvm, hlm, hwf,
      nv, nl, ip, st, ft, fwd, fwdTgts, spCur => by
    dsimp only [TFlat.wfCheck] at hwf
    dsimp only [lowerFlatExpr, denote, lowerExpr]
    cases stepPre I h ip st with
    | none => rfl
    | some p =>
      dsimp only
      have hΓ' := CtxTypes.cons (a := i64) (v := (nv : VNat i64)) hΓ
      have hvm' := hvm.cons i64 (nv : VNat i64)
      cases lowerRoAddr I h nv p.2 sym with
      | none => rfl
      | some q =>
        dsimp only
        rw [lowerFlatExpr_eq I h E fn k hΓ' hΔ hvm' hlm hwf (nv + 1) nl (ip + 1)
          q.2 ft fwd fwdTgts spCur]
  | .fnAddr sym k, Γ, Δ, vs, ls, vDepth, vEnv, lEnv, hΓ, hΔ, hvm, hlm, hwf,
      nv, nl, ip, st, ft, fwd, fwdTgts, spCur => by
    dsimp only [TFlat.wfCheck] at hwf
    dsimp only [lowerFlatExpr, denote, lowerExpr]
    cases stepPre I h ip st with
    | none => rfl
    | some p =>
      dsimp only
      have hΓ' := CtxTypes.cons (a := i64) (v := (nv : VNat i64)) hΓ
      have hvm' := hvm.cons i64 (nv : VNat i64)
      cases lowerFnAddr I h nv p.2 sym with
      | none => rfl
      | some q =>
        dsimp only
        rw [lowerFlatExpr_eq I h E fn k hΓ' hΔ hvm' hlm hwf (nv + 1) nl (ip + 1)
          q.2 ft fwd fwdTgts spCur]
  | .callInd fnArg bs args k, Γ, Δ, vs, ls, vDepth, vEnv, lEnv, hΓ, hΔ, hvm, hlm, hwf,
      nv, nl, ip, st, ft, fwd, fwdTgts, spCur => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [lowerFlatExpr, denote]
    rw [denoteArg_eq_flatArg hΓ hvm fnArg hwf.1.1, denoteArgs_eq_flatArgs hΓ hvm args hwf.1.2]
    dsimp only [lowerExpr]
    cases stepPre I h ip st with
    | none => rfl
    | some p =>
      dsimp only
      cases lowerCallIndStep (bs := bs) I h E nv ip p.2 (flatArg vDepth vEnv fnArg)
          (flatArgs vDepth vEnv args) usesYmm with
      | error _ => rfl
      | ok q =>
        dsimp only
        have hΓ' := CtxTypes.push (Tup.levels bs nv) hΓ
        have hvm' := trieProjMatch_insertVLevels (ts := bs) (nv := nv) hvm
        rw [lowerFlatExpr_eq I h E fn k hΓ' hΔ hvm' hlm hwf.2 (nv + bs.length) nl (ip + 1)
          q.2 ft fwd fwdTgts spCur]
  | .load t a k, Γ, Δ, vs, ls, vDepth, vEnv, lEnv, hΓ, hΔ, hvm, hlm, hwf,
      nv, nl, ip, st, ft, fwd, fwdTgts, spCur => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [lowerFlatExpr, denote]
    rw [denoteArg_eq_flatArg hΓ hvm a hwf.1]
    dsimp only [lowerExpr]
    cases stepPre I h ip st with
    | none => rfl
    | some p =>
      dsimp only
      have hΓ' := CtxTypes.cons (a := t) (v := (nv : VNat t)) hΓ
      have hvm' := hvm.cons t (nv : VNat t)
      rw [loadSextNextFlat_eq I h hΓ hΔ hvm hlm nv ip p.2 t _ k hwf.2]
      cases lowerLoad I h nv ip p.2 t (flatArg vDepth vEnv a) _ with
      | none => rfl
      | some q =>
        dsimp only
        rw [lowerFlatExpr_eq I h E fn k hΓ' hΔ hvm' hlm hwf.2 (nv + 1) nl (ip + 1)
          q.2 ft fwd fwdTgts spCur]
  | .store (t := t) v a k, Γ, Δ, vs, ls, vDepth, vEnv, lEnv, hΓ, hΔ, hvm, hlm, hwf,
      nv, nl, ip, st, ft, fwd, fwdTgts, spCur => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [lowerFlatExpr, denote]
    rw [denoteArg_eq_flatArg hΓ hvm v hwf.1.1, denoteArg_eq_flatArg hΓ hvm a hwf.1.2]
    dsimp only [lowerExpr]
    cases stepPre I h ip st with
    | none => rfl
    | some p =>
      dsimp only
      cases lowerStore I p.2 (h.variant.getD ip .default) t
          (flatArg vDepth vEnv v) (flatArg vDepth vEnv a) with
      | none => rfl
      | some q =>
        dsimp only
        rw [lowerFlatExpr_eq I h E fn k hΓ hΔ hvm hlm hwf.2 nv nl (ip + 1) q.2 ft fwd fwdTgts
          spCur]
  | .call f (as := as) bs args k _, Γ, Δ, vs, ls, vDepth, vEnv, lEnv, hΓ, hΔ, hvm, hlm, hwf,
      nv, nl, ip, st, ft, fwd, fwdTgts, spCur => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [lowerFlatExpr, denote]
    rw [denoteArgs_eq_flatArgs hΓ hvm args hwf.1]
    dsimp only [lowerExpr]
    cases stepPre I h ip st with
    | none => rfl
    | some p =>
      dsimp only
      apply ite_congr_else
      cases I.assignArgs as <;> cases I.assignRets bs <;> try rfl
      rename_i argLocs retLocs
      dsimp only
      cases abiTargets I (flatArgs vDepth vEnv args) argLocs with
      | none => rfl
      | some tgts =>
        dsimp only
        cases shuffle I h.nslots h.saved p.2 tgts (h.deadFlags.getD ip false) with
        | none => rfl
        | some q =>
          dsimp only
          cases bindAbiParams I retLocs nv (afterCallState I h.saved q.2) with
          | none => rfl
          | some st4 =>
            dsimp only
            have hΓ' := CtxTypes.push (Tup.levels bs nv) hΓ
            have hvm' := trieProjMatch_insertVLevels (ts := bs) (nv := nv) hvm
            rw [lowerFlatExpr_eq I h E fn k hΓ' hΔ hvm' hlm hwf.2 (nv + bs.length) nl (ip + 1)
              st4 ft fwd fwdTgts spCur]
  | .callTable tbl (as := as) bs idx args k, Γ, Δ, vs, ls, vDepth, vEnv, lEnv, hΓ, hΔ, hvm, hlm,
      hwf, nv, nl, ip, st, ft, fwd, fwdTgts, spCur => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [lowerFlatExpr, denote]
    rw [denoteArg_eq_flatArg hΓ hvm idx hwf.1.1, denoteArgs_eq_flatArgs hΓ hvm args hwf.1.2]
    dsimp only [lowerExpr]
    cases stepPre I h ip st with
    | none => rfl
    | some p =>
      dsimp only
      cases I.frame.callIdxReg? with
      | none => rfl
      | some idxReg =>
        dsimp only
        apply ite_congr_else
        cases I.assignArgs as <;> cases I.assignRets bs <;>
          cases toSymArg I i32 (flatArg vDepth vEnv idx) <;> try rfl
        rename_i argLocs retLocs idxSa
        dsimp only
        cases abiTargets I (flatArgs vDepth vEnv args) argLocs with
        | none => rfl
        | some tgts =>
          dsimp only
          cases shuffle I h.nslots h.saved p.2 ((idxSa, .gpr idxReg) :: tgts)
              (h.deadFlags.getD ip false) with
          | none => rfl
          | some q =>
            dsimp only
            cases bindAbiParams I retLocs nv (afterCallState I h.saved q.2) with
            | none => rfl
            | some st4 =>
              dsimp only
              have hΓ' := CtxTypes.push (Tup.levels bs nv) hΓ
              have hvm' := trieProjMatch_insertVLevels (ts := bs) (nv := nv) hvm
              rw [lowerFlatExpr_eq I h E fn k hΓ' hΔ hvm' hlm hwf.2 (nv + bs.length) nl (ip + 1)
                st4 ft fwd fwdTgts spCur]
  | .stackalloc size align ts body k, Γ, Δ, vs, ls, vDepth, vEnv, lEnv, hΓ, hΔ, hvm, hlm,
      hwf, nv, nl, ip, st, ft, fwd, fwdTgts, spCur => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [lowerFlatExpr, denote]; rw [lowerExpr_stackalloc_rfl]
    cases stepPre I h ip st with
    | none => rfl
    | some p =>
      dsimp only
      cases I.frame.spOff? with
      | none => rfl
      | some spOffFn =>
        dsimp only
        apply ite_congr_else; apply ite_congr_else
        cases h.dest.find? nv with
        | none => rfl
        | some loc =>
          cases loc with
          | vec _ | flag _ | slot _ _ => rfl
          | gpr rd =>
            dsimp only
            apply ite_congr_else
            cases h.entry.find? nl with
            | none => rfl
            | some en =>
              dsimp only
              apply ite_congr_else
              have hΓb : CtxTypes (i64 :: Γ) (⟨i64, (nv : VNat i64)⟩ :: vs) := .cons hΓ
              have hΔb : CtxTypes [ts]
                  ([⟨ts, (nl : LNat ts)⟩] : List ((ts' : List Ty) × LNat ts')) := .cons .nil
              have hvmb := hvm.cons i64 (nv : VNat i64)
              have hlmb := listLblMatch_cons listLblMatch_empty ts nl
              rw [lowerFlatExpr_eq I h E fn body hΓb hΔb hvmb hlmb hwf.1
                (nv + 1) (nl + 1) (ip + 1) _ (some nl) .empty .empty
                (stackAlignUp spCur align + size)]
              cases lowerExpr I h E fn (denote VNat LNat body (⟨i64, nv⟩ :: vs) [⟨ts, nl⟩])
                  (nv + 1) (nl + 1) (ip + 1) _ (some nl) .empty .empty tables usesYmm
                  (stackAlignUp spCur align + size) with
              | error _ => rfl
              | ok pb =>
                rcases pb with ⟨cb, nv1, nl1, ip1⟩
                dsimp only
                cases buildEntryBaseZ I h.nslots p.2.vecWidths en.live en.liveZ
                    { regs := [], slots := .empty, defs := p.2.defs,
                      vecWidths := p.2.vecWidths } with
                | none => rfl
                | some baseSt =>
                  dsimp only
                  cases bindBlockParamsZ I h.nslots ts en.ploc en.plocZ nv1 baseSt with
                  | none => rfl
                  | some initSt =>
                    dsimp only
                    have hΓk := CtxTypes.push (Tup.levels ts nv1) hΓ
                    have hvmk := trieProjMatch_insertVLevels (ts := ts) (nv := nv1) hvm
                    rw [lowerFlatExpr_eq I h E fn k hΓk hΔ hvmk hlm hwf.2
                      (nv1 + ts.length) nl1 ip1 initSt ft fwd fwdTgts spCur]
  | .jnz c t e, Γ, Δ, vs, ls, vDepth, vEnv, lEnv, hΓ, hΔ, hvm, hlm, hwf,
      nv, nl, ip, st, ft, fwd, fwdTgts, spCur => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    cases c with
    | imm b =>
      dsimp only [lowerFlatExpr, denote, denoteArg, lowerExpr]
      cases stepPre I h ip st with
      | none => rfl
      | some p =>
        dsimp only
        cases b with
        | true =>
          simp only [↓reduceIte]
          rw [lowerFlatExpr_eq I h E fn t hΓ hΔ hvm hlm hwf.1.2 nv nl (ip + 1) p.2 ft fwd fwdTgts
            spCur]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [lowerFlatExpr_eq I h E fn e hΓ hΔ hvm hlm hwf.2 nv nl (ip + 1) p.2 ft fwd fwdTgts
            spCur]
    | var cx =>
      dsimp only [lowerFlatExpr, denote]
      rw [denoteArg_eq_flatArg hΓ hvm (.var cx) hwf.1.1]
      dsimp only [flatArg, lowerExpr]
      cases stepPre I h ip st with
      | none => rfl
      | some p =>
        dsimp only
        cases findJnzCond I h.nslots p.2 (flatVar vDepth vEnv cx) with
        | none => rfl
        | some cond =>
          dsimp only
          rw [ccmpStart?Flat_eq I h nv nl ip p.2 cond hΓ hΔ hvm hlm t e hwf.1.2 hwf.2]
          cases ccmpStart? I h nv nl ip p.2 cond (denote VNat LNat t vs ls)
              (denote VNat LNat e vs ls) with
          | some q =>
            rcases q with ⟨c0, st0, br0, targetJ, wantTrue, ipRest, ipEx0⟩
            dsimp only
            cases wantTrue
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [lowerCcmpChainFlat_eq I h E fn t hΓ hΔ hvm hlm hwf.1.2 nv (nl + 1) ipRest st0
                br0 targetJ ipEx0 ft fwd fwdTgts spCur]
            · simp only [↓reduceIte]
              rw [lowerCcmpChainFlat_eq I h E fn e hΓ hΔ hvm hlm hwf.2 nv (nl + 1) ipRest st0
                br0 targetJ ipEx0 ft fwd fwdTgts spCur]
          | none =>
            dsimp only
            rw [jnzIpTFlat_eq hΓ hΔ nv nl ip t e hwf.1.2 hwf.2,
              jnzSetupFlat_eq I h fn nl (jnzIpT nv nl ip (denote VNat LNat t vs ls)
                (denote VNat LNat e vs ls)) (ip + 1) p.2 hΓ hΔ hvm hlm t e hwf.1.2 hwf.2
                ft cond fwd]
            cases jnzSetup I h fn nl _ (ip + 1) p.2 _ _ ft cond fwd with
            | none => rfl
            | some s =>
              rcases s with ⟨inv, tgt?, br, stBr⟩
              dsimp only
              rw [lowerFlatExpr_eq I h E fn e hΓ hΔ hvm hlm hwf.2 nv (nl + 1) (ip + 1) stBr _
                fwd fwdTgts spCur]
              cases lowerExpr I h E fn (denote VNat LNat e vs ls) nv (nl + 1) (ip + 1) stBr _
                  fwd fwdTgts tables usesYmm spCur with
              | error err => rfl
              | ok pe =>
                rcases pe with ⟨ce, nv1, nl1, ip1⟩
                dsimp only
                rw [lowerFlatExpr_eq I h E fn t hΓ hΔ hvm hlm hwf.1.2 nv1 nl1 ip1 stBr _
                  fwd fwdTgts spCur]
                cases lowerExpr I h E fn (denote VNat LNat t vs ls) nv1 nl1 ip1 stBr _
                    fwd fwdTgts tables usesYmm spCur with
                | error err => rfl
                | ok pt =>
                  rcases pt with ⟨ct, nv2, nl2, ip2⟩
                  dsimp only
                  cases inv with
                  | true =>
                    simp only [↓reduceIte]
                    rw [finishJnzBranchFlat_eq I fn hΓ hΔ hvm hlm nl tgt? e hwf.2 br ct ce
                      nv2 nl2 ip2]
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    rw [finishJnzBranchFlat_eq I fn hΓ hΔ hvm hlm nl tgt? t hwf.1.2 br ce ct
                      nv2 nl2 ip2]
  | .jump j args, Γ, Δ, vs, ls, vDepth, vEnv, lEnv, hΓ, hΔ, hvm, hlm, hwf,
      nv, nl, ip, st, ft, fwd, fwdTgts, _ => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    have hj := checkJump_eq_true_iff.mp hwf.1
    dsimp only [lowerFlatExpr, denote]
    rw [flatLabel_lookupL_eq hΔ hlm hj, denoteArgs_eq_flatArgs hΓ hvm args hwf.2]
    rfl
  | .ret vs', Γ, _, vs, _, vDepth, vEnv, lEnv, hΓ, _, hvm, _, hwf,
      nv, nl, ip, st, ft, fwd, fwdTgts, _ => by
    dsimp only [TFlat.wfCheck] at hwf
    dsimp only [lowerFlatExpr, denote]
    rw [denoteArgs_eq_flatArgs hΓ hvm vs' hwf]
    rfl
  | .exit f args, Γ, _, vs, _, vDepth, vEnv, lEnv, hΓ, _, hvm, _, hwf,
      nv, nl, ip, st, ft, fwd, fwdTgts, _ => by
    dsimp only [TFlat.wfCheck] at hwf
    dsimp only [lowerFlatExpr, denote]
    rw [denoteArgs_eq_flatArgs hΓ hvm args hwf]
    rfl
  | .hlt, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | .group (sig := sig) bodies k, Γ, Δ, vs, ls, vDepth, vEnv, lEnv, hΓ, hΔ, hvm, hlm, hwf,
      nv, nl, ip, st, ft, fwd, fwdTgts, spCur => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    have hΔ' := CtxTypes.push (Tup.levels sig nl) hΔ
    have hlm' := listLblMatch_pushLLevels (sig := sig) (nl := nl) hlm
    dsimp only [lowerFlatExpr, denote, lowerExpr]
    rw [findGroupFwdsFlat_eq I h st hΓ hΔ hvm hlm bodies k hwf.1 hwf.2 nv nl ip fwd fwdTgts]
    rw [firstNonFwdFlat_eq _ bodies vs (pushTup (Tup.levels sig nl) ls) nl ft]
    rw [lowerFlatExpr_eq I h E fn k hΓ hΔ' hvm hlm' hwf.2 nv (nl + sig.length) ip st _ _ _ spCur]
    cases lowerExpr I h E fn (denote VNat LNat k vs (pushTup (Tup.levels sig nl) ls))
        nv (nl + sig.length) ip st _ _ _ tables usesYmm spCur with
    | error err => rfl
    | ok pk =>
      rcases pk with ⟨ck, nv1, nl1, ip1⟩
      dsimp only
      rw [lowerFlatBlocks_eq I h E fn bodies hΓ hΔ' hvm hlm' hwf.1 nl nv1 nl1 ip1
        st.defs st.vecWidths ft _ _ spCur]

/-- Mutual companion to `lowerFlatExpr_eq` over `TBlocks rs sig`. -/
private theorem lowerFlatBlocks_eq (I : Isa) (h : I.Hints) (E : Ext) (fn : Sym)
    {tables : List CallTable} {usesYmm : Bool} {rs : List Ty} :
    {sig : List (List Ty)} → (tb : TBlocks rs sig) →
    {Γ : List Ty} → {Δ : List (List Ty)} →
    {vs : List ((t : Ty) × VNat t)} → {ls : List ((ts : List Ty) × LNat ts)} →
    {vDepth : Nat} → {vEnv : Trie Nat} → {lEnv : List Nat} →
    CtxTypes Γ vs → CtxTypes Δ ls →
    TrieProjMatch (fun _ x => x) vDepth vEnv vs → ListLblMatch lEnv ls →
    tb.wfCheck Γ Δ = true →
    ∀ lid nv nl ip defs vw ft fwd fwdTgts spCur,
      lowerFlatBlocks I h E fn tb lid vDepth vEnv lEnv nv nl ip defs vw ft fwd fwdTgts tables
          usesYmm spCur =
        lowerBlocks I h E fn (denoteB VNat LNat tb vs ls) lid nv nl ip defs vw ft fwd fwdTgts
          tables usesYmm spCur
  | _, .nil, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | _, .cons (ts := ts) b bs, Γ, Δ, vs, ls, vDepth, vEnv, lEnv, hΓ, hΔ, hvm, hlm, hwf,
      lid, nv, nl, ip, defs, vw, ft, fwd, fwdTgts, spCur => by
    dsimp only [TBlocks.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [lowerFlatBlocks, denoteB, lowerBlocks]
    cases fwd.find? lid with
    | some fwdTgt =>
      dsimp only
      rw [blockTrampoline?Flat_eq I h defs vw lid nv ip hΓ hΔ hvm hlm ts b hwf.1]
      cases blockTrampoline? I h defs vw lid nv ip (ts := ts)
          (fun xs => denote VNat LNat b (pushTup xs vs) ls) with
      | none => rfl
      | some j' =>
        dsimp only
        apply ite_congr_else
        exact lowerFlatBlocks_eq I h E fn bs hΓ hΔ hvm hlm hwf.2
          (lid + 1) (nv + ts.length) nl (ip + 1) defs vw ft fwd fwdTgts spCur
    | none =>
      dsimp only
      cases h.entry.find? lid with
      | none => rfl
      | some en =>
        dsimp only
        apply ite_congr_else
        cases buildEntryBaseZ I h.nslots vw en.live en.liveZ
            { regs := [], slots := .empty, defs := defs, vecWidths := vw } with
        | none => rfl
        | some baseSt =>
          dsimp only
          cases bindBlockParamsZ I h.nslots ts en.ploc en.plocZ nv baseSt with
          | none => rfl
          | some initSt =>
            dsimp only
            have hΓ' := CtxTypes.push (Tup.levels ts nv) hΓ
            have hvm' := trieProjMatch_insertVLevels (ts := ts) (nv := nv) hvm
            rw [firstNonFwdFlat_eq fwd bs vs ls (lid + 1) ft]
            rw [lowerFlatExpr_eq I h E fn b hΓ' hΔ hvm' hlm hwf.1 (nv + ts.length) nl ip
              initSt (firstNonFwd fwd (denoteB VNat LNat bs vs ls) (lid + 1) ft) fwd fwdTgts
              spCur]
            cases lowerExpr I h E fn (denote VNat LNat b (pushTup (Tup.levels ts nv) vs) ls)
                (nv + ts.length) nl ip initSt _ fwd fwdTgts tables usesYmm spCur with
            | error err => rfl
            | ok pb =>
              rcases pb with ⟨cb, nv1, nl1, ip1⟩
              dsimp only
              rw [lowerFlatBlocks_eq I h E fn bs hΓ hΔ hvm hlm hwf.2
                (lid + 1) nv1 nl1 ip1 defs vw ft fwd fwdTgts spCur]

private theorem lowerCcmpChainFlat_eq (I : Isa) (h : I.Hints) (E : Ext) (fn : Sym)
    {tables : List CallTable} {usesYmm : Bool} {rs : List Ty} :
    (tf : TFlat rs) → {Γ : List Ty} → {Δ : List (List Ty)} →
    {vs : List ((t : Ty) × VNat t)} → {ls : List ((ts : List Ty) × LNat ts)} →
    {vDepth : Nat} → {vEnv : Trie Nat} → {lEnv : List Nat} →
    CtxTypes Γ vs → CtxTypes Δ ls →
    TrieProjMatch (fun _ x => x) vDepth vEnv vs → ListLblMatch lEnv ls →
    tf.wfCheck Γ Δ = true →
    ∀ nv nl ip st brCond targetJ ipExtra ft fwd fwdTgts spCur,
      lowerCcmpChainFlat I h E fn tf vDepth vEnv lEnv nv nl ip st brCond targetJ ipExtra ft fwd
          fwdTgts tables usesYmm spCur =
        lowerCcmpChain I h E fn (denote VNat LNat tf vs ls) nv nl ip st brCond targetJ ipExtra
          ft fwd fwdTgts tables usesYmm spCur
  | .let_ (ts := [.bool]) op k, Γ, Δ, vs, ls, vDepth, vEnv, lEnv, hΓ, hΔ, hvm, hlm, hwf,
      nv, nl, ip, st, brCond, targetJ, ipExtra, ft, fwd, fwdTgts, spCur => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [lowerCcmpChainFlat, denote]
    rw [denoteArgs_eq_flatArgs hΓ hvm op.args hwf.1]
    dsimp only [flatOp, lowerCcmpChain]
    cases ccmpAsCmp? op.code (flatArgs vDepth vEnv op.args) with
    | none => rfl
    | some p =>
      rcases p with ⟨w, co, a, b⟩
      dsimp only
      apply ite_congr_else
      have hΓ' := CtxTypes.push (Tup.levels [.bool] nv) hΓ
      have hvm' := trieProjMatch_insertVLevels (ts := [.bool]) (nv := nv) hvm
      dsimp only [List.length_cons, List.length_nil, Nat.zero_add, insertVLevels,
        Tup.levels, pushTup] at hΓ' hvm'
      exact lowerCcmpJnzFlat_eq I h E fn k hΓ' hΔ hvm' hlm hwf.2 (nv + 1) nl (ip + 1) st
        brCond targetJ ipExtra ft fwd fwdTgts nv co a b spCur
  | .let_ (ts := []) (op := op) .., _, _, vs, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _
  | .let_ (ts := .bits _ :: _) (op := op) .., _, _, vs, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _
  | .let_ (ts := .float _ :: _) (op := op) .., _, _, vs, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _
  | .let_ (ts := .pair _ _ :: _) (op := op) .., _, _, vs, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _
  | .let_ (ts := .bool :: _ :: _) (op := op) .., _, _, vs, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _ => by
    dsimp only [lowerCcmpChainFlat, denote]; cases denoteArgs vs op.args <;> rfl
  | .jnz (.var cx) t eArm, Γ, Δ, vs, ls, vDepth, vEnv, lEnv, hΓ, hΔ, hvm, hlm, hwf,
      nv, nl, ip, st, brCond, targetJ, ipExtra, ft, fwd, fwdTgts, spCur => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [lowerCcmpChainFlat, denote]
    rw [denoteArg_eq_flatArg hΓ hvm (.var cx) hwf.1.1]
    dsimp only [flatArg, lowerCcmpChain]
    apply ite_congr_else
    cases hdf : st.defs.find? (flatVar vDepth vEnv cx) with
    | none => rfl
    | some df =>
      cases df with
      | cmpZeroVar co w y =>
        dsimp only
        rw [ccmpPickArms?Flat_eq I h nv nl ip st targetJ brCond co (.var y) (.imm 0#w)
          hΓ hΔ hvm hlm t eArm hwf.1.2 hwf.2]
        cases ccmpPickArms? I h nv nl ip st targetJ brCond co (.var y) (.imm 0#w)
            (denote VNat LNat t vs ls) (denote VNat LNat eArm vs ls) with
        | none => rfl
        | some p =>
          rcases p with ⟨code, st1, br1, _, wantTrue, ipRest, ipEx1⟩
          dsimp only
          cases wantTrue with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [ccmpCanStep?Flat_eq I h nv (nl + 1) ipRest st1 hΓ hΔ hvm hlm t hwf.1.2]
            cases ccmpCanStep? I h nv (nl + 1) ipRest st1 targetJ br1 false
                (denote VNat LNat t vs ls) with
            | true =>
              simp only [↓reduceIte]
              rw [lowerCcmpChainFlat_eq I h E fn t hΓ hΔ hvm hlm hwf.1.2 nv (nl + 1) ipRest st1
                br1 targetJ (ipExtra + ipEx1) ft fwd fwdTgts spCur]
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [ccmpTailJcc?Flat_eq I h fn nv (nl + 1) ipRest (ipExtra + ipEx1) st1 br1
                targetJ ft fwd hΓ hΔ hvm hlm t hwf.1.2]
              cases ccmpTailJcc? I h fn nv (nl + 1) ipRest (ipExtra + ipEx1) st1 br1 targetJ ft
                  fwd (denote VNat LNat t vs ls) with
              | some _ => rfl
              | none =>
                rw [lowerFlatExpr_eq I h E fn t hΓ hΔ hvm hlm hwf.1.2 nv (nl + 1) ipRest st1
                  ft fwd fwdTgts spCur]
          | true =>
            simp only [↓reduceIte]
            rw [ccmpCanStep?Flat_eq I h nv (nl + 1) ipRest st1 hΓ hΔ hvm hlm eArm hwf.2]
            cases ccmpCanStep? I h nv (nl + 1) ipRest st1 targetJ br1 false
                (denote VNat LNat eArm vs ls) with
            | true =>
              simp only [↓reduceIte]
              rw [lowerCcmpChainFlat_eq I h E fn eArm hΓ hΔ hvm hlm hwf.2 nv (nl + 1) ipRest st1
                br1 targetJ (ipExtra + ipEx1) ft fwd fwdTgts spCur]
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [ccmpTailJcc?Flat_eq I h fn nv (nl + 1) ipRest (ipExtra + ipEx1) st1 br1
                targetJ ft fwd hΓ hΔ hvm hlm eArm hwf.2]
              cases ccmpTailJcc? I h fn nv (nl + 1) ipRest (ipExtra + ipEx1) st1 br1 targetJ ft
                  fwd (denote VNat LNat eArm vs ls) with
              | some _ => rfl
              | none =>
                rw [lowerFlatExpr_eq I h E fn eArm hΓ hΔ hvm hlm hwf.2 nv (nl + 1) ipRest st1
                  ft fwd fwdTgts spCur]
      | _ => rfl
  | .jnz (.imm _) _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | .roAddr .., _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _
  | .fnAddr .., _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _
  | .callInd .., _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _
  | .load .., _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _
  | .store .., _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _
  | .call .., _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _
  | .callTable .., _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _
  | .stackalloc .., _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _
  | .jump .., _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _
  | .ret .., _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _
  | .exit .., _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _
  | .hlt, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _
  | .group .., _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    dsimp only [lowerCcmpChainFlat]
    rename_i nv nl ip st brCond targetJ ipExtra ft fwd fwdTgts spCur
    flat_miss true, false, false,
      (lowerCcmpChain I h E fn · nv nl ip st brCond targetJ ipExtra ft fwd fwdTgts tables
        usesYmm spCur),
      (.error "ccmp: step")

private theorem lowerCcmpJnzFlat_eq (I : Isa) (h : I.Hints) (E : Ext) (fn : Sym)
    {tables : List CallTable} {usesYmm : Bool} {rs : List Ty} :
    (tf : TFlat rs) → {Γ : List Ty} → {Δ : List (List Ty)} →
    {vs : List ((t : Ty) × VNat t)} → {ls : List ((ts : List Ty) × LNat ts)} →
    {vDepth : Nat} → {vEnv : Trie Nat} → {lEnv : List Nat} →
    CtxTypes Γ vs → CtxTypes Δ ls →
    TrieProjMatch (fun _ x => x) vDepth vEnv vs → ListLblMatch lEnv ls →
    tf.wfCheck Γ Δ = true →
    ∀ nv nl ipJnz st brCond targetJ ipExtra ft fwd fwdTgts reqCx co {w}
      (a b : Arg VNat (.bits w)) spCur,
      lowerCcmpJnzFlat I h E fn tf vDepth vEnv lEnv nv nl ipJnz st brCond targetJ ipExtra ft fwd
          fwdTgts reqCx co a b tables usesYmm spCur =
        lowerCcmpJnz I h E fn (denote VNat LNat tf vs ls) nv nl ipJnz st brCond targetJ ipExtra
          ft fwd fwdTgts reqCx co a b tables usesYmm spCur
  | .jnz (.var cx) t eArm, Γ, Δ, vs, ls, vDepth, vEnv, lEnv, hΓ, hΔ, hvm, hlm, hwf,
      nv, nl, ipJnz, st, brCond, targetJ, ipExtra, ft, fwd, fwdTgts, reqCx, co, w, a, b, spCur => by
    dsimp only [TFlat.wfCheck] at hwf; simp only [Bool.and_eq_true] at hwf
    dsimp only [lowerCcmpJnzFlat, denote]
    rw [denoteArg_eq_flatArg hΓ hvm (.var cx) hwf.1.1]
    dsimp only [flatArg, lowerCcmpJnz]
    apply ite_congr_else
    rw [ccmpPickArms?Flat_eq I h nv nl ipJnz st targetJ brCond co a b
      hΓ hΔ hvm hlm t eArm hwf.1.2 hwf.2]
    cases ccmpPickArms? I h nv nl ipJnz st targetJ brCond co a b
        (denote VNat LNat t vs ls) (denote VNat LNat eArm vs ls) with
    | none => rfl
    | some p =>
      rcases p with ⟨code, st1, br1, _, wantTrue, ipRest, ipEx1⟩
      dsimp only
      cases wantTrue with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ccmpCanStep?Flat_eq I h nv (nl + 1) ipRest st1 hΓ hΔ hvm hlm t hwf.1.2]
        cases ccmpCanStep? I h nv (nl + 1) ipRest st1 targetJ br1 false
            (denote VNat LNat t vs ls) with
        | true =>
          simp only [↓reduceIte]
          rw [lowerCcmpChainFlat_eq I h E fn t hΓ hΔ hvm hlm hwf.1.2 nv (nl + 1) ipRest st1
            br1 targetJ (ipExtra + ipEx1) ft fwd fwdTgts spCur]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [ccmpTailJcc?Flat_eq I h fn nv (nl + 1) ipRest (ipExtra + ipEx1) st1 br1
            targetJ ft fwd hΓ hΔ hvm hlm t hwf.1.2]
          cases ccmpTailJcc? I h fn nv (nl + 1) ipRest (ipExtra + ipEx1) st1 br1 targetJ ft
              fwd (denote VNat LNat t vs ls) with
          | some _ => rfl
          | none =>
            rw [lowerFlatExpr_eq I h E fn t hΓ hΔ hvm hlm hwf.1.2 nv (nl + 1) ipRest st1
              ft fwd fwdTgts spCur]
      | true =>
        simp only [↓reduceIte]
        rw [ccmpCanStep?Flat_eq I h nv (nl + 1) ipRest st1 hΓ hΔ hvm hlm eArm hwf.2]
        cases ccmpCanStep? I h nv (nl + 1) ipRest st1 targetJ br1 false
            (denote VNat LNat eArm vs ls) with
        | true =>
          simp only [↓reduceIte]
          rw [lowerCcmpChainFlat_eq I h E fn eArm hΓ hΔ hvm hlm hwf.2 nv (nl + 1) ipRest st1
            br1 targetJ (ipExtra + ipEx1) ft fwd fwdTgts spCur]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [ccmpTailJcc?Flat_eq I h fn nv (nl + 1) ipRest (ipExtra + ipEx1) st1 br1
            targetJ ft fwd hΓ hΔ hvm hlm eArm hwf.2]
          cases ccmpTailJcc? I h fn nv (nl + 1) ipRest (ipExtra + ipEx1) st1 br1 targetJ ft
              fwd (denote VNat LNat eArm vs ls) with
          | some _ => rfl
          | none =>
            rw [lowerFlatExpr_eq I h E fn eArm hΓ hΔ hvm hlm hwf.2 nv (nl + 1) ipRest st1
              ft fwd fwdTgts spCur]
  | .jnz (.imm _) _ _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | .let_ .., _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _
  | .roAddr .., _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _
  | .fnAddr .., _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _
  | .callInd .., _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _
  | .load .., _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _
  | .store .., _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _
  | .call .., _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _
  | .callTable .., _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _
  | .stackalloc .., _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _
  | .jump .., _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _
  | .ret .., _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _
  | .exit .., _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _
  | .hlt, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _
  | .group .., _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _ => by
    dsimp only [lowerCcmpJnzFlat]
    rename_i nv nl ipJnz st brCond targetJ ipExtra ft fwd fwdTgts reqCx co w a b spCur
    flat_miss true, true, false,
      (lowerCcmpJnz I h E fn · nv nl ipJnz st brCond targetJ ipExtra ft fwd fwdTgts reqCx co a b
        tables usesYmm spCur),
      (.error "ccmp: step")
end

/-- Table-aware `Rega.lowerFlatFnTables` equivalence matching `Rega.lowerFn`
for arbitrary `tables`. -/
public theorem lowerFlatFnTables_eq_lowerFn (I : Isa) (h : I.Hints) (E : Ext) (f : TFlatFn)
    (tables : List CallTable) (hwf : f.wfCheck = true) :
    lowerFlatFnTables I h E f tables = lowerFn I h E f.toFn tables := by
  have hymm := flatFnUsesYmm_eq h f hwf
  dsimp only [lowerFlatFnTables, lowerFn]
  rw [hymm]
  dsimp only [TFlatFn.toFn, denoteFunc]
  apply ite_congr_else
  cases I.assignArgs f.as <;> cases I.assignRets f.rs <;> try rfl
  rename_i argLocs _
  dsimp only
  cases bindAbiParams I argLocs 0
      { regs := [], slots := .empty, defs := .empty, vecWidths := .empty } with
  | none => rfl
  | some st0 =>
    dsimp only
    have hΓ := CtxTypes.push (Tup.levels f.as 0) (.nil (α := Ty) (f := VNat))
    have hvm := trieProjMatch_insertVLevels (ts := f.as) (nv := 0)
      (TrieProjMatch.empty (α := Ty) (f := VNat) (β := Nat) (fun _ x => x))
    rw [Nat.zero_add] at hvm
    rw [lowerFlatExpr_eq I h E f.name (tables := tables) (usesYmm := _)
      f.body hΓ .nil hvm listLblMatch_empty hwf f.as.length 0 0 st0 none .empty .empty 0]
    rfl

/-- `Rega.lowerFlatFn` produces the exact same machine code (or error) as `Rega.lowerFn f.toFn`
for every closed `TFlatFn` satisfying `f.wfCheck = true`. -/
public theorem lowerFlatFn_eq_lowerFn (I : Isa) (h : I.Hints) (E : Ext) (f : TFlatFn)
    (hwf : f.wfCheck = true) :
    lowerFlatFn I h E f = lowerFn I h E f.toFn :=
  lowerFlatFnTables_eq_lowerFn I h E f [] hwf

end Rega
end LeanQbe.T
