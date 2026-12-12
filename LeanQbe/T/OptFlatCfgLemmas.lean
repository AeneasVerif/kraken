/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanQbe Contributors
-/
module

public import LeanQbe.T.OptFlatCfgLemmas0
public import LeanQbe.T.OptFlatCfg
import LeanQbe.T.OptFlatSimKit
import LeanQbe.T.IfOptLemmas

/-!
# Equivalence Proofs for `OptFlatCfg` `ifOptFlat` (and Re-Exports of `OptFlatCfgLemmas0`)

Proves exact `=` correspondence (`std3` axioms only) between `OptFlatCfg.ifOptFlat` and
`Func.ifOptWith` via `OptFlatSimKit.relSim_mutual`, while re-exporting `OptFlatCfgLemmas0`.
-/

set_option autoImplicit false

namespace LeanQbe.T
namespace OptFlatCfg

open OptFlatPlanKit OptFlatSimKit

/-! ## `ifOptFlat` Simulation Proofs -/

section IfOptProofs
open IfOptImpl

private theorem ival_arg {V : Ty → Type} {Γ : List Ty} {vs : List ((t : Ty) × V t)}
    (hΓ : CtxTypes Γ vs) {t : Ty} {a : Arg K t} (hc : checkArg Γ t a = true) :
    ∃ a', denoteArg vs a = some a' :=
  Option.isSome_iff_exists.1 (denoteArg_isSome_of_checkArg hΓ hc)

private theorem ival_args {V : Ty → Type} {Γ : List Ty} {vs : List ((t : Ty) × V t)}
    (hΓ : CtxTypes Γ vs) {ts : List Ty} {args : Tup (Arg K) ts} (hc : checkArgs Γ args = true) :
    ∃ args', denoteArgs vs args = some args' :=
  Option.isSome_iff_exists.1 (denoteArgs_isSome_of_checkArgs hΓ hc)

private inductive SameHead {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    TFlat rs → Expr V L rs → Prop where
  | let_ {ts op k op' k'} : SameHead (.let_ (ts := ts) op k) (.let_ op' k')
  | roAddr {sym k k'} : SameHead (.roAddr sym k) (.roAddr sym k')
  | fnAddr {sym k k'} : SameHead (.fnAddr sym k) (.fnAddr sym k')
  | load {t a k a' k'} : SameHead (.load t a k) (.load t a' k')
  | store {t v a k v' a' k'} : SameHead (.store (t := t) v a k) (.store v' a' k')
  | call {f bs as hint args k args' k'} :
      SameHead (.call f bs (as := as) (hint := hint) args k) (.call f (hint := hint) args' k')
  | callTable {tbl bs as idx args k idx' args' k'} :
      SameHead (.callTable tbl bs (as := as) idx args k) (.callTable tbl idx' args' k')
  | callInd {bs as fn args k fn' args' k'} :
      SameHead (.callInd fn bs (as := as) args k) (.callInd fn' args' k')
  | stackalloc {size align ts body k body' k'} :
      SameHead (.stackalloc size align ts body k) (.stackalloc size align body' k')
  | jnz {c t e c' t' e'} : SameHead (.jnz c t e) (.jnz c' t' e')
  | jump {ts j args j' args'} : SameHead (.jump (ts := ts) j args) (.jump j' args')
  | ret {vs vs'} : SameHead (.ret vs) (.ret vs')
  | exit {f as args args'} : SameHead (.exit f (as := as) args) (.exit f args')
  | hlt : SameHead .hlt .hlt
  | group {sig bs k bs' k'} : SameHead (.group (sig := sig) bs k) (.group bs' k')

private theorem denote_sameHead {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((t : Ty) × V t)} {ls : List ((ts : List Ty) × L ts)}
    (hΓ : CtxTypes Γ vs) (hΔ : CtxTypes Δ ls) {tf : TFlat rs} (hwf : tf.wfCheck Γ Δ = true) :
    SameHead tf (denote V L tf vs ls) := by
  cases tf with
  | let_ op k =>
    obtain ⟨ha, _⟩ := wf_let hwf; obtain ⟨_, ha'⟩ := ival_args hΓ ha
    dsimp only [denote]; rw [ha']; exact .let_
  | roAddr _ _ => exact .roAddr
  | fnAddr _ _ => exact .fnAddr
  | load t a k =>
    obtain ⟨ha, _⟩ := wf_load hwf; obtain ⟨_, ha'⟩ := ival_arg hΓ ha
    dsimp only [denote]; rw [ha']; exact .load
  | store v a k =>
    obtain ⟨hv, ha, _⟩ := wf_store hwf
    obtain ⟨_, hv'⟩ := ival_arg hΓ hv; obtain ⟨_, ha'⟩ := ival_arg hΓ ha
    dsimp only [denote]; rw [hv', ha']; exact .store
  | call f bs args k _ =>
    obtain ⟨ha, _⟩ := wf_call hwf; obtain ⟨_, ha'⟩ := ival_args hΓ ha
    dsimp only [denote]; rw [ha']; exact .call
  | callTable tbl bs idx args k =>
    obtain ⟨hi, ha, _⟩ := wf_callTable hwf
    obtain ⟨_, hi'⟩ := ival_arg hΓ hi; obtain ⟨_, ha'⟩ := ival_args hΓ ha
    dsimp only [denote]; rw [hi', ha']; exact .callTable
  | callInd fn bs args k =>
    obtain ⟨hf, ha, _⟩ := wf_callInd hwf
    obtain ⟨_, hf'⟩ := ival_arg hΓ hf; obtain ⟨_, ha'⟩ := ival_args hΓ ha
    dsimp only [denote]; rw [hf', ha']; exact .callInd
  | stackalloc _ _ _ _ _ => exact .stackalloc
  | jnz c t e =>
    obtain ⟨hc, _⟩ := wf_jnz hwf; obtain ⟨_, hc'⟩ := ival_arg hΓ hc
    dsimp only [denote]; rw [hc']; exact .jnz
  | jump j args =>
    obtain ⟨hj, ha⟩ := wf_jump hwf
    obtain ⟨_, hj'⟩ := Option.isSome_iff_exists.1 (lookupL_isSome_of_check hΔ hj)
    obtain ⟨_, ha'⟩ := ival_args hΓ ha
    dsimp only [denote]; rw [hj', ha']; exact .jump
  | ret vs' =>
    obtain ⟨_, hv'⟩ := ival_args hΓ hwf
    dsimp only [denote]; rw [hv']; exact .ret
  | exit f args =>
    obtain ⟨_, ha'⟩ := ival_args hΓ hwf
    dsimp only [denote]; rw [ha']; exact .exit
  | hlt => exact .hlt
  | group bs k => exact .group

private theorem findFirstJumpFlat_eq {rs : List Ty} :
    (fuel : Nat) → (tf : TFlat rs) → {Γ : List Ty} → {Δ : List (List Ty)} →
    {vs : List ((t : Ty) × IVal K t)} → {ls : List ((ts : List Ty) × JLabel KL ts)} →
    {inLD : Nat} → {inLE : Trie ((ts : List Ty) × JLabel KL ts)} →
    CtxTypes Γ vs → CtxTypes Δ ls → TrieCtxMatch inLD inLE ls → tf.wfCheck Γ Δ = true →
    findFirstJump fuel (denote (IVal K) (JLabel KL) tf vs ls) =
      findFirstJumpFlat fuel inLD inLE tf
  | 0, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | fuel + 1, tf, Γ, Δ, vs, ls, inLD, inLE, hΓ, hΔ, hmL, hwf => by
    cases tf with
    | jump j args =>
      obtain ⟨hj, ha⟩ := wf_jump hwf
      obtain ⟨jl, hlk, hres⟩ := lookupL_eq_some_resolveLabel hΔ hmL hj
      obtain ⟨_, ha'⟩ := ival_args hΓ ha
      dsimp only [denote]; rw [hlk, ha']
      dsimp only [findFirstJump, findFirstJumpFlat]; rw [hres]; cases jl <;> rfl
    | let_ op k =>
      obtain ⟨ha, hk⟩ := wf_let hwf; obtain ⟨_, ha'⟩ := ival_args hΓ ha
      dsimp only [denote]; rw [ha']
      exact findFirstJumpFlat_eq fuel k (CtxTypes.push _ hΓ) hΔ hmL hk
    | jnz c t e =>
      obtain ⟨hc, ht, _⟩ := wf_jnz hwf; obtain ⟨_, hc'⟩ := ival_arg hΓ hc
      dsimp only [denote]; rw [hc']
      exact findFirstJumpFlat_eq fuel t hΓ hΔ hmL ht
    | _ =>
      have h := denote_sameHead hΓ hΔ hwf; generalize denote _ _ _ _ _ = e at h ⊢
      cases h; rfl

private theorem findFirstJumpStoreFlat_eq {rs : List Ty} :
    (fuel : Nat) → (tf : TFlat rs) → {Γ : List Ty} → {Δ : List (List Ty)} →
    {vs : List ((t : Ty) × IVal K t)} → {ls : List ((ts : List Ty) × JLabel KL ts)} →
    {inLD : Nat} → {inLE : Trie ((ts : List Ty) × JLabel KL ts)} →
    CtxTypes Γ vs → CtxTypes Δ ls → TrieCtxMatch inLD inLE ls → tf.wfCheck Γ Δ = true →
    findFirstJumpStore fuel (denote (IVal K) (JLabel KL) tf vs ls) =
      findFirstJumpStoreFlat fuel inLD inLE tf
  | 0, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | fuel + 1, tf, Γ, Δ, vs, ls, inLD, inLE, hΓ, hΔ, hmL, hwf => by
    cases tf with
    | jump j args =>
      obtain ⟨hj, ha⟩ := wf_jump hwf
      obtain ⟨jl, hlk, hres⟩ := lookupL_eq_some_resolveLabel hΔ hmL hj
      obtain ⟨_, ha'⟩ := ival_args hΓ ha
      dsimp only [denote]; rw [hlk, ha']
      dsimp only [findFirstJumpStore, findFirstJumpStoreFlat]; rw [hres]; cases jl <;> rfl
    | let_ op k =>
      obtain ⟨ha, hk⟩ := wf_let hwf; obtain ⟨_, ha'⟩ := ival_args hΓ ha
      dsimp only [denote]; rw [ha']
      exact findFirstJumpStoreFlat_eq fuel k (CtxTypes.push _ hΓ) hΔ hmL hk
    | load t a k =>
      obtain ⟨ha, hk⟩ := wf_load hwf; obtain ⟨_, ha'⟩ := ival_arg hΓ ha
      dsimp only [denote]; rw [ha']
      exact findFirstJumpStoreFlat_eq fuel k (.cons hΓ) hΔ hmL hk
    | store v a k =>
      obtain ⟨hv, ha, hk⟩ := wf_store hwf
      obtain ⟨_, hv'⟩ := ival_arg hΓ hv; obtain ⟨_, ha'⟩ := ival_arg hΓ ha
      dsimp only [denote]; rw [hv', ha']
      exact findFirstJumpStoreFlat_eq fuel k hΓ hΔ hmL hk
    | _ =>
      have h := denote_sameHead hΓ hΔ hwf; generalize denote _ _ _ _ _ = e at h ⊢
      cases h; rfl

private theorem checkArmFlat_eq {rs : List Ty} (tgt : ArmTarget)
    (tf : TFlat rs) (jnzFuel letFuel next : Nat)
    {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((t : Ty) × IVal K t)} {ls : List ((ts : List Ty) × JLabel KL ts)}
    {inLD : Nat} {inLE : Trie ((ts : List Ty) × JLabel KL ts)}
    (hΓ : CtxTypes Γ vs) (hΔ : CtxTypes Δ ls)
    (hmL : TrieCtxMatch inLD inLE ls) (hwf : tf.wfCheck Γ Δ = true) :
    checkArm tgt jnzFuel letFuel next (denote (IVal K) (JLabel KL) tf vs ls) =
      checkArmFlat tgt jnzFuel letFuel inLD inLE tf := by
  cases tf with
  | let_ op k =>
    obtain ⟨ha, hk⟩ := wf_let hwf; obtain ⟨_, ha'⟩ := ival_args hΓ ha
    dsimp only [denote]; rw [ha']; dsimp only
    cases letFuel with
    | zero => dsimp only [checkArm, checkArmFlat]
    | succ letFuel' =>
      dsimp only [checkArm, checkArmFlat]
      cases isSafeOp op.code with
      | false => rfl
      | true =>
        rw [checkArmFlat_eq tgt k jnzFuel letFuel' (next + _)
          (CtxTypes.push _ hΓ) hΔ hmL hk]
  | jump j args =>
    obtain ⟨hj, ha⟩ := wf_jump hwf
    obtain ⟨jl, hlk, hres⟩ := lookupL_eq_some_resolveLabel hΔ hmL hj
    obtain ⟨_, ha'⟩ := ival_args hΓ ha
    dsimp only [denote]; rw [hlk, ha']; dsimp only [checkArm, checkArmFlat]; rw [hres]
    cases tgt <;> cases jl <;> rfl
  | ret vs' =>
    obtain ⟨_, hv'⟩ := ival_args hΓ hwf
    dsimp only [denote]; rw [hv']; cases tgt <;> rfl
  | jnz c t e =>
    obtain ⟨hc, ht, he⟩ := wf_jnz hwf; obtain ⟨_, hc'⟩ := ival_arg hΓ hc
    dsimp only [denote]; rw [hc']; dsimp only
    cases jnzFuel with
    | zero => rfl
    | succ jnzFuel' =>
      dsimp only [checkArm, checkArmFlat, bind, Option.bind]
      rw [checkArmFlat_eq tgt t jnzFuel' letFuel next hΓ hΔ hmL ht]
      cases checkArmFlat tgt jnzFuel' letFuel inLD inLE t with
      | none => rfl
      | some res => dsimp only; rw [checkArmFlat_eq tgt e jnzFuel' res.2 next hΓ hΔ hmL he]
  | _ =>
    have h := denote_sameHead hΓ hΔ hwf; generalize denote _ _ _ _ _ = e at h ⊢
    cases h; rfl

private theorem blocks_get_here {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty}
    {sig : List (List Ty)} (b : Tup V ts → Expr V L rs) (bs : Blocks V L rs sig) :
    (Blocks.cons b bs).get Member.here = b := rfl

private theorem checkStoreTailFlat_eq {rs : List Ty} (tgt : ArmTarget)
    (tf : TFlat rs) (letFuel : Nat)
    {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((t : Ty) × IVal K t)} {ls : List ((ts : List Ty) × JLabel KL ts)}
    {inLD : Nat} {inLE : Trie ((ts : List Ty) × JLabel KL ts)}
    (hΓ : CtxTypes Γ vs) (hΔ : CtxTypes Δ ls)
    (hmL : TrieCtxMatch inLD inLE ls) (hwf : tf.wfCheck Γ Δ = true) :
    checkStoreTail tgt letFuel (denote (IVal K) (JLabel KL) tf vs ls) =
      checkStoreTailFlat tgt letFuel inLD inLE tf := by
  cases tf with
  | let_ op k =>
    obtain ⟨ha, hk⟩ := wf_let hwf; obtain ⟨_, ha'⟩ := ival_args hΓ ha
    dsimp only [denote]; rw [ha']
    cases letFuel with
    | zero => dsimp only [checkStoreTail, checkStoreTailFlat]
    | succ letFuel' =>
      dsimp only [checkStoreTail, checkStoreTailFlat]
      cases isSafeOp op.code with
      | false => rfl
      | true =>
        rw [checkStoreTailFlat_eq tgt k letFuel' (CtxTypes.push _ hΓ) hΔ hmL hk]
  | jump j args =>
    obtain ⟨hj, ha⟩ := wf_jump hwf
    obtain ⟨jl, hlk, hres⟩ := lookupL_eq_some_resolveLabel hΔ hmL hj
    obtain ⟨_, ha'⟩ := ival_args hΓ ha
    dsimp only [denote]; rw [hlk, ha']
    cases letFuel <;>
      (dsimp only [checkStoreTail, checkStoreTailFlat]; rw [hres]; cases tgt <;> cases jl <;> rfl)
  | ret vs' =>
    obtain ⟨_, hv'⟩ := ival_args hΓ hwf
    dsimp only [denote]; rw [hv']
    cases letFuel <;> (dsimp only [checkStoreTail, checkStoreTailFlat]; cases tgt <;> rfl)
  | _ =>
    have h := denote_sameHead hΓ hΔ hwf; generalize denote _ _ _ _ _ = e at h ⊢
    cases h; cases letFuel <;> rfl

private theorem checkStoreArm_let_false {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty}
    {tgt : ArmTarget} {allowNewLoads : Bool} {letFuel loadFuel : Nat} {tbl : SymTbl}
    {hits : List Nat} {op : Op (IVal V) ts}
    {k : Tup (IVal V) ts → Expr (IVal V) (JLabel L) rs}
    (h : isSafeOp op.code = false) :
    checkStoreArm tgt allowNewLoads letFuel loadFuel tbl hits (.let_ op k) = none := by
  delta checkStoreArm; dsimp only [Expr.brecOn, checkStoreArm._f]; rw [h]; rfl

private theorem checkStoreArm_let_zero {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty}
    {tgt : ArmTarget} {allowNewLoads : Bool} {loadFuel : Nat} {tbl : SymTbl}
    {hits : List Nat} {op : Op (IVal V) ts}
    {k : Tup (IVal V) ts → Expr (IVal V) (JLabel L) rs}
    (h : isSafeOp op.code = true) :
    checkStoreArm tgt allowNewLoads 0 loadFuel tbl hits (.let_ op k) = none := by
  delta checkStoreArm; dsimp only [Expr.brecOn, checkStoreArm._f]; rw [h]; rfl

private theorem checkStoreArm_let_succ {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty}
    {tgt : ArmTarget} {allowNewLoads : Bool} {letFuel loadFuel : Nat} {tbl : SymTbl}
    {hits : List Nat} {op : Op (IVal V) ts}
    {k : Tup (IVal V) ts → Expr (IVal V) (JLabel L) rs}
    (h : isSafeOp op.code = true) :
    checkStoreArm tgt allowNewLoads (letFuel + 1) loadFuel tbl hits (.let_ op k) =
      let r := tbl.internOp op.code (tupIKeys op.args)
      (checkStoreArm tgt allowNewLoads letFuel loadFuel r.2 hits
        (k (dummyKeyIVals ts r.1))).map fun p => ({ p.1 with step := .let_ p.1.step }, p.2) := by
  delta checkStoreArm; dsimp only [Expr.brecOn, checkStoreArm._f]; rw [h]; rfl

private theorem checkStoreArm_load_some {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {tgt : ArmTarget} {allowNewLoads : Bool} {letFuel loadFuel : Nat} {tbl : SymTbl}
    {hits : List Nat} {t : Ty} {a : Arg (IVal V) i64}
    {k : IVal V t → Expr (IVal V) (JLabel L) rs} {entry : SymLoadEntry}
    (h : findSymLoad tbl.loads t (ikey a) = some entry) :
    checkStoreArm tgt allowNewLoads letFuel loadFuel tbl hits (.load t a k) =
      let hits' := if hits.contains entry.slot then hits else entry.slot :: hits
      let lv : IVal V t := (.imm default, .var entry.vn)
      (checkStoreArm tgt allowNewLoads letFuel loadFuel tbl hits' (k lv)).map
        fun p => ({ p.1 with step := .loadReuse entry.slot p.1.step }, p.2) := by
  delta checkStoreArm; dsimp only [Expr.brecOn, checkStoreArm._f]; rw [h]

private theorem checkStoreArm_load_none_false {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {tgt : ArmTarget} {letFuel loadFuel : Nat} {tbl : SymTbl}
    {hits : List Nat} {t : Ty} {a : Arg (IVal V) i64}
    {k : IVal V t → Expr (IVal V) (JLabel L) rs}
    (h : findSymLoad tbl.loads t (ikey a) = none) :
    checkStoreArm tgt false letFuel loadFuel tbl hits (.load t a k) = none := by
  delta checkStoreArm; dsimp only [Expr.brecOn, checkStoreArm._f]; rw [h]; rfl

private theorem checkStoreArm_load_none_zero {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {tgt : ArmTarget} {letFuel : Nat} {tbl : SymTbl}
    {hits : List Nat} {t : Ty} {a : Arg (IVal V) i64}
    {k : IVal V t → Expr (IVal V) (JLabel L) rs}
    (h : findSymLoad tbl.loads t (ikey a) = none) :
    checkStoreArm tgt true letFuel 0 tbl hits (.load t a k) = none := by
  delta checkStoreArm; dsimp only [Expr.brecOn, checkStoreArm._f]; rw [h]; rfl

private theorem checkStoreArm_load_none_succ {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {tgt : ArmTarget} {letFuel loadFuel : Nat} {tbl : SymTbl}
    {hits : List Nat} {t : Ty} {a : Arg (IVal V) i64}
    {k : IVal V t → Expr (IVal V) (JLabel L) rs}
    (h : findSymLoad tbl.loads t (ikey a) = none) :
    checkStoreArm tgt true letFuel (loadFuel + 1) tbl hits (.load t a k) =
      let slot := tbl.loads.length
      let vn := tbl.vnNext
      let entry : SymLoadEntry := ⟨slot, t, ikey a, vn⟩
      let tbl' : SymTbl := { tbl with vnNext := vn + 1, loads := tbl.loads ++ [entry] }
      let hits' := slot :: hits
      let lv : IVal V t := (.imm default, .var vn)
      (checkStoreArm tgt true letFuel loadFuel tbl' hits' (k lv)).map
        fun p => ({ p.1 with step := .loadEmit p.1.step }, p.2) := by
  delta checkStoreArm; dsimp only [Expr.brecOn, checkStoreArm._f]; rw [h]; rfl

private theorem checkStoreArm_store {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {tgt : ArmTarget} {allowNewLoads : Bool} {letFuel loadFuel : Nat} {tbl : SymTbl}
    {hits : List Nat} {t : Ty} {v : Arg (IVal V) t} {a : Arg (IVal V) i64}
    {tail : Expr (IVal V) (JLabel L) rs} :
    checkStoreArm tgt allowNewLoads letFuel loadFuel tbl hits (.store v a tail) =
      (checkStoreTail tgt letFuel tail).map fun st =>
        ({ step := .store st, storeTy := t, storeAddr := ikey a, hitSlots := hits }, tbl) := by
  delta checkStoreArm; dsimp only [Expr.brecOn, checkStoreArm._f]

private theorem checkStoreArmFlat_eq {rs : List Ty} (tgt : ArmTarget) (allowNewLoads : Bool)
    (tf : TFlat rs) (letFuel loadFuel : Nat) (tbl : SymTbl) (hits : List Nat)
    {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((t : Ty) × IVal K t)} {ls : List ((ts : List Ty) × JLabel KL ts)}
    {inVD inLD : Nat}
    {inVE : Trie ((t : Ty) × IVal K t)} {inLE : Trie ((ts : List Ty) × JLabel KL ts)}
    (hΓ : CtxTypes Γ vs) (hΔ : CtxTypes Δ ls)
    (hmV : TrieCtxMatch inVD inVE vs) (hmL : TrieCtxMatch inLD inLE ls)
    (hwf : tf.wfCheck Γ Δ = true) :
    checkStoreArm tgt allowNewLoads letFuel loadFuel tbl hits
        (denote (IVal K) (JLabel KL) tf vs ls) =
      checkStoreArmFlat tgt allowNewLoads letFuel loadFuel tbl hits inVD inVE inLD inLE tf := by
  cases tf with
  | let_ op k =>
    obtain ⟨ha, hk⟩ := wf_let hwf
    dsimp only [denote]; rw [denoteArgs_eq_some_resolveEnvArgs hΓ hmV op.args ha]
    dsimp only [checkStoreArmFlat]
    cases hs : isSafeOp op.code with
    | false => rw [checkStoreArm_let_false hs, ite_eq_right Bool.false_ne_true]
    | true =>
      cases letFuel with
      | zero => rw [checkStoreArm_let_zero hs, ite_eq_left rfl]
      | succ letFuel' =>
        rw [checkStoreArm_let_succ hs, ite_eq_left rfl]
        dsimp only
        rw [checkStoreArmFlat_eq tgt allowNewLoads k letFuel' loadFuel _ hits
          (CtxTypes.push _ hΓ) hΔ (trieCtxMatch_insertTupEnv hmV _) hmL hk]
  | load t a k =>
    obtain ⟨ha, hk⟩ := wf_load hwf
    dsimp only [denote]; rw [denoteArg_eq_some_resolveEnvArg hΓ hmV a ha]
    dsimp only [checkStoreArmFlat]
    cases hf : findSymLoad tbl.loads t (ikey (resolveEnvArg inVD inVE a)) with
    | some entry =>
      rw [checkStoreArm_load_some hf]
      dsimp only
      rw [checkStoreArmFlat_eq tgt allowNewLoads k letFuel loadFuel tbl _
        (.cons hΓ) hΔ (hmV.cons t _) hmL hk]
    | none =>
      cases allowNewLoads with
      | false =>
        rw [checkStoreArm_load_none_false hf]
        dsimp only; rw [ite_eq_right Bool.false_ne_true]
      | true =>
        cases loadFuel with
        | zero =>
          rw [checkStoreArm_load_none_zero hf]
          dsimp only; rw [ite_eq_left rfl]
        | succ loadFuel' =>
          rw [checkStoreArm_load_none_succ hf]
          dsimp only; rw [ite_eq_left rfl]
          rw [checkStoreArmFlat_eq tgt true k letFuel loadFuel' _ _
            (.cons hΓ) hΔ (hmV.cons t _) hmL hk]
  | store v a tail =>
    obtain ⟨hv, ha, hk⟩ := wf_store hwf
    dsimp only [denote]
    rw [denoteArg_eq_some_resolveEnvArg hΓ hmV v hv, denoteArg_eq_some_resolveEnvArg hΓ hmV a ha]
    rw [checkStoreArm_store]; dsimp only [checkStoreArmFlat]
    rw [checkStoreTailFlat_eq tgt tail letFuel hΓ hΔ hmL hk]
  | _ =>
    have h := denote_sameHead hΓ hΔ hwf; generalize denote _ _ _ _ _ = e at h ⊢
    cases h; rfl

private theorem checkStoreArmsBiFlat_eq {rs : List Ty} (bitsOnly : Bool) (tgt : ArmTarget)
    (t e : TFlat rs)
    {ΓT ΓE : List Ty} {Δ : List (List Ty)}
    {vsT vsE : List ((t : Ty) × IVal K t)} {ls : List ((ts : List Ty) × JLabel KL ts)}
    {inVDT inVDE inLD outVD : Nat}
    {inVET inVEE : Trie ((t : Ty) × IVal K t)} {inLE : Trie ((ts : List Ty) × JLabel KL ts)}
    (hΓT : CtxTypes ΓT vsT) (hΓE : CtxTypes ΓE vsE) (hΔ : CtxTypes Δ ls)
    (hmVT : TrieCtxMatch inVDT inVET vsT) (hmVE : TrieCtxMatch inVDE inVEE vsE)
    (hmL : TrieCtxMatch inLD inLE ls)
    (ht : t.wfCheck ΓT Δ = true) (he : e.wfCheck ΓE Δ = true) :
    checkStoreArms bitsOnly tgt outVD
        (denote (IVal K) (JLabel KL) t vsT ls) (denote (IVal K) (JLabel KL) e vsE ls) =
      checkStoreArmsBiFlat bitsOnly tgt inVDT inVET inVDE inVEE inLD inLE outVD t e := by
  dsimp only [checkStoreArms, checkStoreArmsBiFlat, bind, Option.bind]
  rw [checkStoreArmFlat_eq tgt true t 12 2 ⟨outVD, [], []⟩ [] hΓT hΔ hmVT hmL ht]
  cases checkStoreArmFlat tgt true 12 2 ⟨outVD, [], []⟩ [] inVDT inVET inLD inLE t with
  | none => rfl
  | some res1 =>
    rcases res1 with ⟨apT, tbl1⟩
    dsimp only [guard]
    cases isSelectTyWith bitsOnly apT.storeTy with
    | false => rfl
    | true =>
      dsimp only [Pure.pure]
      rw [checkStoreArmFlat_eq tgt false e 12 0 tbl1 [] hΓE hΔ hmVE hmL he]; rfl

private theorem checkStoreArmsFlat_eq {rs : List Ty} (bitsOnly : Bool) (tgt : ArmTarget)
    (t e : TFlat rs)
    {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((t : Ty) × IVal K t)} {ls : List ((ts : List Ty) × JLabel KL ts)}
    {inVD inLD outVD : Nat}
    {inVE : Trie ((t : Ty) × IVal K t)} {inLE : Trie ((ts : List Ty) × JLabel KL ts)}
    (hΓ : CtxTypes Γ vs) (hΔ : CtxTypes Δ ls)
    (hmV : TrieCtxMatch inVD inVE vs) (hmL : TrieCtxMatch inLD inLE ls)
    (ht : t.wfCheck Γ Δ = true) (he : e.wfCheck Γ Δ = true) :
    checkStoreArms bitsOnly tgt outVD
        (denote (IVal K) (JLabel KL) t vs ls) (denote (IVal K) (JLabel KL) e vs ls) =
      checkStoreArmsFlat bitsOnly tgt inVD inVE inLD inLE outVD t e :=
  checkStoreArmsBiFlat_eq bitsOnly tgt t e hΓ hΓ hΔ hmV hmV hmL ht he

private theorem checkDiamondFlat_eq (bitsOnly : Bool) (jId : Nat) (jTs : List Ty) {rs : List Ty}
    (tf : TFlat rs) (outVD : Nat) {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((t : Ty) × IVal K t)} {ls : List ((ts : List Ty) × JLabel KL ts)}
    {inVD inLD : Nat}
    {inVE : Trie ((t : Ty) × IVal K t)} {inLE : Trie ((ts : List Ty) × JLabel KL ts)}
    (hΓ : CtxTypes Γ vs) (hΔ : CtxTypes Δ ls)
    (hmV : TrieCtxMatch inVD inVE vs) (hmL : TrieCtxMatch inLD inLE ls)
    (hwf : tf.wfCheck Γ Δ = true) :
    checkDiamondWith bitsOnly jId jTs outVD (denote (IVal K) (JLabel KL) tf vs ls) =
      checkDiamondFlat bitsOnly jId jTs inVD inVE inLD inLE outVD tf := by
  cases tf with
  | let_ op k =>
    obtain ⟨ha, hk⟩ := wf_let hwf; obtain ⟨_, ha'⟩ := ival_args hΓ ha
    dsimp only [denote]; rw [ha']
    exact congrArg (Option.map DiamondPlan.let_)
      (checkDiamondFlat_eq bitsOnly jId jTs k (outVD + _)
        (CtxTypes.push _ hΓ) hΔ (trieCtxMatch_insertTupEnv hmV _) hmL hk)
  | load t a k =>
    obtain ⟨ha, hk⟩ := wf_load hwf; obtain ⟨_, ha'⟩ := ival_arg hΓ ha
    dsimp only [denote]; rw [ha']
    exact congrArg (Option.map DiamondPlan.load)
      (checkDiamondFlat_eq bitsOnly jId jTs k (outVD + 1) (.cons hΓ) hΔ (hmV.cons t _) hmL hk)
  | store v a k =>
    obtain ⟨hv, ha, hk⟩ := wf_store hwf
    obtain ⟨_, hv'⟩ := ival_arg hΓ hv; obtain ⟨_, ha'⟩ := ival_arg hΓ ha
    dsimp only [denote]; rw [hv', ha']
    exact congrArg (Option.map DiamondPlan.store)
      (checkDiamondFlat_eq bitsOnly jId jTs k outVD hΓ hΔ hmV hmL hk)
  | call _ bs args k =>
    obtain ⟨ha, hk⟩ := wf_call hwf; obtain ⟨_, ha'⟩ := ival_args hΓ ha
    dsimp only [denote]; rw [ha']
    exact congrArg (Option.map DiamondPlan.call)
      (checkDiamondFlat_eq bitsOnly jId jTs k (outVD + bs.length)
        (CtxTypes.push _ hΓ) hΔ (trieCtxMatch_insertTupEnv hmV _) hmL hk)
  | jnz c t e =>
    obtain ⟨hc, ht, he⟩ := wf_jnz hwf; obtain ⟨wc, hc'⟩ := ival_arg hΓ hc
    dsimp only [denote]; rw [hc']; dsimp only
    have ht' := checkArmFlat_eq (.loc jId jTs) t 2 4 outVD hΓ hΔ hmL ht
    have he' := checkArmFlat_eq (.loc jId jTs) e 2 4 outVD hΓ hΔ hmL he
    have hs' := checkStoreArmsFlat_eq bitsOnly (.loc jId jTs) t e (outVD := outVD)
      hΓ hΔ hmV hmL ht he
    cases hsig : isSelectSigWith bitsOnly jTs with
    | false =>
      have h1 : checkDiamondWith bitsOnly jId jTs outVD
          (.jnz wc (denote (IVal K) (JLabel KL) t vs ls)
            (denote (IVal K) (JLabel KL) e vs ls)) = none := by
        change (if isSelectSigWith bitsOnly jTs then _ else none) = none
        rw [hsig]; rfl
      have h2 : checkDiamondFlat bitsOnly jId jTs inVD inVE inLD inLE outVD (.jnz c t e) =
          none := by
        change (if isSelectSigWith bitsOnly jTs then _ else none) = none
        rw [hsig]; rfl
      rw [h1, h2]
    | true =>
      change (if isSelectSigWith bitsOnly jTs then _ else none) =
        (if isSelectSigWith bitsOnly jTs then _ else none)
      rw [hsig, ite_eq_left rfl, ite_eq_left rfl, ht', he', hs']
      cases checkArmFlat (.loc jId jTs) 2 4 inLD inLE t <;>
        cases checkArmFlat (.loc jId jTs) 2 4 inLD inLE e <;> rfl
  | _ =>
    have h := denote_sameHead hΓ hΔ hwf; generalize denote _ _ _ _ _ = e at h ⊢
    cases h; rfl

private theorem mkPairIValArgFlat_eq {rs : List Ty} {a b : Ty}
    (outVD outLD : Nat) (x : Arg (IVal K) a) (y : Arg (IVal K) b)
    {cont_p : Nat → Arg (IVal K) (.pair a b) → Expr K KL rs}
    {cont_f : Nat → Arg (IVal K) (.pair a b) → TFlat rs}
    (hcont : ∀ od p, toTFlat (cont_p od p) od outLD = cont_f od p) :
    toTFlat (mkPairIValArg outVD x y cont_p) outVD outLD =
      mkPairIValArgFlat outVD x y cont_f := by
  dsimp only [mkPairIValArg, mkPairIValArgFlat]
  cases hx : iout x <;> cases hy : iout y <;>
    first
    | exact hcont outVD _
    | (dsimp only [toTFlat, op2, idxArgs, idxArg]
       exact congrArg (TFlat.let_ _) (hcont (outVD + 1) _))

private theorem splitPairIValFlat_eq {rs : List Ty} {a b : Ty}
    (outVD outLD : Nat) (p : Arg (IVal K) (.pair a b))
    {cont_p : Nat → Arg (IVal K) a → Arg (IVal K) b → Expr K KL rs}
    {cont_f : Nat → Arg (IVal K) a → Arg (IVal K) b → TFlat rs}
    (hcont : ∀ od p₁ p₂, toTFlat (cont_p od p₁ p₂) od outLD = cont_f od p₁ p₂) :
    toTFlat (splitPairIVal outVD p cont_p) outVD outLD =
      splitPairIValFlat outVD p cont_f := by
  dsimp only [splitPairIVal, splitPairIValFlat]
  cases hp : iout p with
  | imm c => exact hcont outVD (.imm c.1) (.imm c.2)
  | var _ =>
    dsimp only [toTFlat, op1, idxArgs, idxArg]
    exact congrArg (TFlat.let_ _) (hcont (outVD + 2) _ _)

private theorem emitSelectTyIValFlat_eq {rs : List Ty} (c : Arg K .bool) :
    (t : Ty) → (outVD outLD : Nat) → (aT aE : Arg (IVal K) t) →
    {cont_p : Nat → Arg (IVal K) t → Expr K KL rs} →
    {cont_f : Nat → Arg (IVal K) t → TFlat rs} →
    (∀ od r, toTFlat (cont_p od r) od outLD = cont_f od r) →
    toTFlat (emitSelectTyIVal c t outVD aT aE cont_p) outVD outLD =
      emitSelectTyIValFlat c t outVD aT aE cont_f
  | .bool, outVD, outLD, aT, aE, _, _, hcont
  | .bits _, outVD, outLD, aT, aE, _, _, hcont => by
    dsimp only [emitSelectTyIVal, emitSelectTyIValFlat]
    by_cases hbeq : fKeyBeq (ikey aT) (ikey aE)
    · rw [ite_eq_left hbeq, ite_eq_left hbeq]; exact hcont outVD aT
    · rw [ite_eq_right hbeq, ite_eq_right hbeq]
      dsimp only [toTFlat, op3, idxArgs]
      exact congrArg (TFlat.let_ _) (hcont (outVD + 1) _)
  | .float _, outVD, _, aT, _, _, _, hcont => hcont outVD aT
  | .pair a b, outVD, outLD, aT, aE, _, _, hcont => by
    dsimp only [emitSelectTyIVal, emitSelectTyIValFlat]
    by_cases hbeq : fKeyBeq (ikey aT) (ikey aE)
    · rw [ite_eq_left hbeq, ite_eq_left hbeq]; exact hcont outVD aT
    · rw [ite_eq_right hbeq, ite_eq_right hbeq]
      refine splitPairIValFlat_eq outVD outLD aT fun _ aT₁ aT₂ =>
        splitPairIValFlat_eq _ outLD aE fun _ aE₁ aE₂ =>
        emitSelectTyIValFlat_eq c a _ outLD aT₁ aE₁ fun _ r₁ =>
        emitSelectTyIValFlat_eq c b _ outLD aT₂ aE₂ fun _ r₂ =>
        mkPairIValArgFlat_eq _ outLD r₁ r₂ hcont

private theorem emitSelectTupIValFlat_eq {rs : List Ty} (c : Arg K .bool) :
    (ts : List Ty) → (outVD outLD : Nat) →
    (asT asE : Tup (Arg (IVal K)) ts) →
    {cont_p : Nat → Tup (Arg (IVal K)) ts → Expr K KL rs} →
    {cont_f : Nat → Tup (Arg (IVal K)) ts → TFlat rs} →
    (∀ od sel, toTFlat (cont_p od sel) od outLD = cont_f od sel) →
    toTFlat (emitSelectTupIVal c ts outVD asT asE cont_p) outVD outLD =
      emitSelectTupIValFlat c ts outVD asT asE cont_f
  | [], outVD, _, (), (), _, _, hcont => hcont outVD ()
  | t :: ts, outVD, outLD, (aT, asT), (aE, asE), _, _, hcont => by
    dsimp only [emitSelectTupIVal, emitSelectTupIValFlat]
    refine emitSelectTyIValFlat_eq c t outVD outLD aT aE fun _ r =>
      emitSelectTupIValFlat_eq c ts _ outLD asT asE fun od'' rs' => hcont od'' (r, rs')

private theorem emitSelectTyFlat_eq {rs : List Ty} (c : Arg K .bool)
    (t : Ty) (outVD outLD : Nat) (aT aE : Arg (IVal K) t)
    {cont_p : Nat → Arg K t → Expr K KL rs}
    {cont_f : Nat → Arg K t → TFlat rs}
    (hcont : ∀ od r, toTFlat (cont_p od r) od outLD = cont_f od r) :
    toTFlat (emitSelectTy c t outVD aT aE cont_p) outVD outLD =
      emitSelectTyFlat c t outVD aT aE cont_f :=
  emitSelectTyIValFlat_eq c t outVD outLD aT aE fun od' r => hcont od' (iout r)

private theorem emitSelectTupFlat_eq {rs : List Ty} (c : Arg K .bool)
    (ts : List Ty) (outVD outLD : Nat) (asT asE : Tup (Arg (IVal K)) ts)
    {fin_p : Tup (Arg K) ts → Expr K KL rs}
    {fin_f : Nat → Tup (Arg K) ts → TFlat rs}
    (hfin : ∀ od sel, toTFlat (fin_p sel) od outLD = fin_f od sel) :
    toTFlat (emitSelectTup c ts outVD asT asE fin_p) outVD outLD =
      emitSelectTupFlat c ts outVD asT asE fin_f :=
  emitSelectTupIValFlat_eq c ts outVD outLD asT asE fun od' sel => hfin od' (tupIOut sel)

private theorem hoistArmFlat_eq {rs : List Ty} (jTs : List Ty)
    (tf : TFlat rs) (plan : ArmPlan)
    {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((t : Ty) × IVal K t)} {ls : List ((ts : List Ty) × JLabel KL ts)}
    {inVD outVD outLD : Nat} {inVE : Trie ((t : Ty) × IVal K t)}
    {cont_p : Nat → Tup (Arg (IVal K)) jTs → Expr K KL rs}
    {cont_f : Nat → Tup (Arg (IVal K)) jTs → TFlat rs}
    (hΓ : CtxTypes Γ vs) (hΔ : CtxTypes Δ ls) (hmV : TrieCtxMatch inVD inVE vs)
    (hwf : tf.wfCheck Γ Δ = true)
    (hcont : ∀ od args, toTFlat (cont_p od args) od outLD = cont_f od args) :
    toTFlat (hoistArm jTs plan outVD (denote (IVal K) (JLabel KL) tf vs ls) cont_p)
      outVD outLD = hoistArmFlat jTs plan tf inVD inVE outVD cont_f := by
  cases tf with
  | jump _ _ =>
    obtain ⟨hj, ha⟩ := wf_jump hwf
    obtain ⟨_, hj'⟩ := Option.isSome_iff_exists.1 (lookupL_isSome_of_check hΔ hj)
    dsimp only [denote]; rw [hj', denoteArgs_eq_some_resolveEnvArgs hΓ hmV _ ha]
    cases plan with
    | jump =>
      dsimp only [hoistArm, hoistArmFlat]
      cases listTyDecEq _ jTs with | isFalse _ => rfl | isTrue _ => exact hcont outVD _
    | _ => rfl
  | ret _ =>
    dsimp only [denote]; rw [denoteArgs_eq_some_resolveEnvArgs hΓ hmV _ hwf]
    cases plan with
    | ret =>
      dsimp only [hoistArm, hoistArmFlat]
      cases listTyDecEq _ jTs with | isFalse _ => rfl | isTrue _ => exact hcont outVD _
    | _ => rfl
  | let_ op k =>
    obtain ⟨ha, hk⟩ := wf_let hwf
    dsimp only [denote]; rw [denoteArgs_eq_some_resolveEnvArgs hΓ hmV op.args ha]
    cases plan with
    | let_ rest =>
      dsimp only [hoistArm, hoistArmFlat, toTFlat]
      exact congrArg (TFlat.let_ _) (hoistArmFlat_eq jTs k rest (CtxTypes.push _ hΓ) hΔ
        (trieCtxMatch_insertTupEnv hmV _) hk hcont)
    | _ => rfl
  | jnz c t e =>
    obtain ⟨hc, ht, he⟩ := wf_jnz hwf
    dsimp only [denote]; rw [denoteArg_eq_some_resolveEnvArg hΓ hmV c hc]
    cases plan with
    | jnz pT pE =>
      dsimp only [hoistArm, hoistArmFlat]
      refine hoistArmFlat_eq jTs t pT hΓ hΔ hmV ht fun _ argsT =>
        hoistArmFlat_eq jTs e pE hΓ hΔ hmV he fun od₂ argsE =>
        emitSelectTupIValFlat_eq _ jTs od₂ outLD argsT argsE hcont
    | _ => rfl
  | _ =>
    have h := denote_sameHead hΓ hΔ hwf; generalize denote _ _ _ _ _ = e at h ⊢
    cases h; cases plan <;> rfl

private theorem hoistJnzArmsBiFlat_eq {rs : List Ty} (jTs : List Ty)
    (pT pE : ArmPlan) (c : Arg (IVal K) .bool) (t e : TFlat rs)
    {ΓT ΓE : List Ty} {Δ : List (List Ty)}
    {vsT vsE : List ((t : Ty) × IVal K t)} {ls : List ((ts : List Ty) × JLabel KL ts)}
    {inVDT inVDE outVD outLD : Nat} {inVET inVEE : Trie ((t : Ty) × IVal K t)}
    {fin_p : Tup (Arg K) jTs → Expr K KL rs}
    {fin_f : Nat → Tup (Arg K) jTs → TFlat rs}
    (hΓT : CtxTypes ΓT vsT) (hΓE : CtxTypes ΓE vsE) (hΔ : CtxTypes Δ ls)
    (hmVT : TrieCtxMatch inVDT inVET vsT) (hmVE : TrieCtxMatch inVDE inVEE vsE)
    (ht : t.wfCheck ΓT Δ = true) (he : e.wfCheck ΓE Δ = true)
    (hfin : ∀ od sel, toTFlat (fin_p sel) od outLD = fin_f od sel) :
    toTFlat (hoistJnzArms jTs pT pE outVD c (denote (IVal K) (JLabel KL) t vsT ls)
        (denote (IVal K) (JLabel KL) e vsE ls) fin_p) outVD outLD =
      hoistJnzArmsBiFlat jTs pT pE (iout c) t e inVDT inVET inVDE inVEE outVD fin_f := by
  dsimp only [hoistJnzArms, hoistJnzArmsBiFlat]
  refine hoistArmFlat_eq jTs t pT hΓT hΔ hmVT ht fun _ argsT =>
    hoistArmFlat_eq jTs e pE hΓE hΔ hmVE he fun od₂ argsE =>
    emitSelectTupFlat_eq (iout c) jTs od₂ outLD argsT argsE hfin

private theorem hoistJnzArmsFlat_eq {rs : List Ty} (jTs : List Ty)
    (pT pE : ArmPlan) (c : Arg (IVal K) .bool) (t e : TFlat rs)
    {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((t : Ty) × IVal K t)} {ls : List ((ts : List Ty) × JLabel KL ts)}
    {inVD outVD outLD : Nat} {inVE : Trie ((t : Ty) × IVal K t)}
    {fin_p : Tup (Arg K) jTs → Expr K KL rs}
    {fin_f : Nat → Tup (Arg K) jTs → TFlat rs}
    (hΓ : CtxTypes Γ vs) (hΔ : CtxTypes Δ ls) (hmV : TrieCtxMatch inVD inVE vs)
    (ht : t.wfCheck Γ Δ = true) (he : e.wfCheck Γ Δ = true)
    (hfin : ∀ od sel, toTFlat (fin_p sel) od outLD = fin_f od sel) :
    toTFlat (hoistJnzArms jTs pT pE outVD c (denote (IVal K) (JLabel KL) t vs ls)
        (denote (IVal K) (JLabel KL) e vs ls) fin_p) outVD outLD =
      hoistJnzArmsFlat jTs pT pE (iout c) t e inVD inVE outVD fin_f :=
  hoistJnzArmsBiFlat_eq jTs pT pE c t e hΓ hΓ hΔ hmV hmV ht he hfin

private theorem hoistStoreTailFlat_eq {rs : List Ty} (jTs : List Ty)
    (tf : TFlat rs) (tail : StoreTail)
    {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((t : Ty) × IVal K t)} {ls : List ((ts : List Ty) × JLabel KL ts)}
    {inVD outVD outLD : Nat} {inVE : Trie ((t : Ty) × IVal K t)}
    {cont_p : Nat → Tup (Arg (IVal K)) jTs → Expr K KL rs}
    {cont_f : Nat → Tup (Arg (IVal K)) jTs → TFlat rs}
    (hΓ : CtxTypes Γ vs) (hΔ : CtxTypes Δ ls) (hmV : TrieCtxMatch inVD inVE vs)
    (hwf : tf.wfCheck Γ Δ = true)
    (hcont : ∀ od args, toTFlat (cont_p od args) od outLD = cont_f od args) :
    toTFlat (hoistStoreTail jTs tail outVD (denote (IVal K) (JLabel KL) tf vs ls) cont_p)
      outVD outLD = hoistStoreTailFlat jTs tail tf inVD inVE outVD cont_f := by
  cases tf with
  | jump _ _ =>
    obtain ⟨hj, ha⟩ := wf_jump hwf
    obtain ⟨_, hj'⟩ := Option.isSome_iff_exists.1 (lookupL_isSome_of_check hΔ hj)
    dsimp only [denote]; rw [hj', denoteArgs_eq_some_resolveEnvArgs hΓ hmV _ ha]
    cases tail with
    | jump =>
      dsimp only [hoistStoreTail, hoistStoreTailFlat]
      cases listTyDecEq _ jTs with | isFalse _ => rfl | isTrue _ => exact hcont outVD _
    | _ => rfl
  | ret _ =>
    dsimp only [denote]; rw [denoteArgs_eq_some_resolveEnvArgs hΓ hmV _ hwf]
    cases tail with
    | ret =>
      dsimp only [hoistStoreTail, hoistStoreTailFlat]
      cases listTyDecEq _ jTs with | isFalse _ => rfl | isTrue _ => exact hcont outVD _
    | _ => rfl
  | let_ op k =>
    obtain ⟨ha, hk⟩ := wf_let hwf
    dsimp only [denote]; rw [denoteArgs_eq_some_resolveEnvArgs hΓ hmV op.args ha]
    cases tail with
    | let_ rest =>
      dsimp only [hoistStoreTail, hoistStoreTailFlat, toTFlat]
      exact congrArg (TFlat.let_ _) (hoistStoreTailFlat_eq jTs k rest (CtxTypes.push _ hΓ) hΔ
        (trieCtxMatch_insertTupEnv hmV _) hk hcont)
    | _ => rfl
  | _ =>
    have h := denote_sameHead hΓ hΔ hwf; generalize denote _ _ _ _ _ = e at h ⊢
    cases h; cases tail <;> rfl

private theorem hoistStoreStepFlat_eq {rs : List Ty} (jTs : List Ty) (st : Ty)
    (tf : TFlat rs) (step : StoreStep) (loads : List ((t : Ty) × IVal K t))
    {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((t : Ty) × IVal K t)} {ls : List ((ts : List Ty) × JLabel KL ts)}
    {inVD outVD outLD : Nat} {inVE : Trie ((t : Ty) × IVal K t)}
    {cont_p : Nat → List ((t : Ty) × IVal K t) → Arg (IVal K) st → Arg (IVal K) i64 →
      Tup (Arg (IVal K)) jTs → Expr K KL rs}
    {cont_f : Nat → List ((t : Ty) × IVal K t) → Arg (IVal K) st → Arg (IVal K) i64 →
      Tup (Arg (IVal K)) jTs → TFlat rs}
    (hΓ : CtxTypes Γ vs) (hΔ : CtxTypes Δ ls) (hmV : TrieCtxMatch inVD inVE vs)
    (hwf : tf.wfCheck Γ Δ = true)
    (hcont : ∀ od lds v a args,
      toTFlat (cont_p od lds v a args) od outLD = cont_f od lds v a args) :
    toTFlat (hoistStoreStep jTs st step outVD loads (denote (IVal K) (JLabel KL) tf vs ls) cont_p)
      outVD outLD = hoistStoreStepFlat jTs st step tf inVD inVE outVD loads cont_f := by
  cases tf with
  | let_ op k =>
    obtain ⟨ha, hk⟩ := wf_let hwf
    dsimp only [denote]; rw [denoteArgs_eq_some_resolveEnvArgs hΓ hmV op.args ha]
    cases step with
    | let_ rest =>
      dsimp only [hoistStoreStep, hoistStoreStepFlat, toTFlat]
      exact congrArg (TFlat.let_ _) (hoistStoreStepFlat_eq jTs st k rest loads
        (CtxTypes.push _ hΓ) hΔ (trieCtxMatch_insertTupEnv hmV _) hk hcont)
    | _ => rfl
  | load t a k =>
    obtain ⟨ha, hk⟩ := wf_load hwf
    dsimp only [denote]; rw [denoteArg_eq_some_resolveEnvArg hΓ hmV a ha]
    cases step with
    | loadEmit rest =>
      dsimp only [hoistStoreStep, hoistStoreStepFlat, toTFlat]
      exact congrArg (TFlat.load t _)
        (hoistStoreStepFlat_eq jTs st k rest _ (.cons hΓ) hΔ (hmV.cons t _) hk hcont)
    | loadReuse slot rest =>
      dsimp only [hoistStoreStep, hoistStoreStepFlat]
      rcases loads[slot]? with _ | ⟨t', _⟩
      · rfl
      · dsimp only
        cases tyDecEq t' t with
        | isFalse _ => rfl
        | isTrue _ =>
          exact hoistStoreStepFlat_eq jTs st k rest loads (.cons hΓ) hΔ (hmV.cons t _) hk hcont
    | _ => rfl
  | store v a k =>
    obtain ⟨hv, ha, hk⟩ := wf_store hwf; dsimp only [denote]
    rw [denoteArg_eq_some_resolveEnvArg hΓ hmV v hv, denoteArg_eq_some_resolveEnvArg hΓ hmV a ha]
    cases step with
    | store tail =>
      dsimp only [hoistStoreStep, hoistStoreStepFlat]
      cases tyDecEq _ st with
      | isFalse _ => rfl
      | isTrue _ =>
        exact hoistStoreTailFlat_eq jTs k tail hΓ hΔ hmV hk fun od' exitArgs =>
          hcont od' loads _ _ exitArgs
    | _ => rfl
  | _ =>
    have h := denote_sameHead hΓ hΔ hwf; generalize denote _ _ _ _ _ = e at h ⊢
    cases h; cases step <;> rfl

private theorem hoistStoreArmsBiFlat_eq {rs : List Ty} (jTs : List Ty)
    (sp : StoreDiamondPlan) (c : Arg (IVal K) .bool) (t e : TFlat rs)
    {ΓT ΓE : List Ty} {Δ : List (List Ty)}
    {vsT vsE : List ((t : Ty) × IVal K t)} {ls : List ((ts : List Ty) × JLabel KL ts)}
    {inVDT inVDE outVD outLD : Nat} {inVET inVEE : Trie ((t : Ty) × IVal K t)}
    {fin_p : Tup (Arg K) jTs → Expr K KL rs}
    {fin_f : Nat → Tup (Arg K) jTs → TFlat rs}
    (hΓT : CtxTypes ΓT vsT) (hΓE : CtxTypes ΓE vsE) (hΔ : CtxTypes Δ ls)
    (hmVT : TrieCtxMatch inVDT inVET vsT) (hmVE : TrieCtxMatch inVDE inVEE vsE)
    (ht : t.wfCheck ΓT Δ = true) (he : e.wfCheck ΓE Δ = true)
    (hfin : ∀ od sel, toTFlat (fin_p sel) od outLD = fin_f od sel) :
    toTFlat (hoistStoreArms jTs sp outVD c (denote (IVal K) (JLabel KL) t vsT ls)
        (denote (IVal K) (JLabel KL) e vsE ls) fin_p) outVD outLD =
      hoistStoreArmsBiFlat jTs sp (iout c) t e inVDT inVET inVDE inVEE outVD fin_f := by
  dsimp only [hoistStoreArms, hoistStoreArmsBiFlat]
  refine hoistStoreStepFlat_eq jTs sp.storeTy t sp.armT [] hΓT hΔ hmVT ht fun _ _ vT _ argsT =>
    hoistStoreStepFlat_eq jTs sp.storeTy e sp.armE _ hΓE hΔ hmVE he fun _ _ vE _ argsE =>
    emitSelectTyFlat_eq (iout c) sp.storeTy _ outLD vT vE fun _ _ => by
    dsimp only [toTFlat]
    exact congrArg (TFlat.store _ _) (emitSelectTupFlat_eq (iout c) jTs _ outLD argsT argsE hfin)

private theorem hoistStoreArmsFlat_eq {rs : List Ty} (jTs : List Ty)
    (sp : StoreDiamondPlan) (c : Arg (IVal K) .bool) (t e : TFlat rs)
    {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((t : Ty) × IVal K t)} {ls : List ((ts : List Ty) × JLabel KL ts)}
    {inVD outVD outLD : Nat} {inVE : Trie ((t : Ty) × IVal K t)}
    {fin_p : Tup (Arg K) jTs → Expr K KL rs}
    {fin_f : Nat → Tup (Arg K) jTs → TFlat rs}
    (hΓ : CtxTypes Γ vs) (hΔ : CtxTypes Δ ls) (hmV : TrieCtxMatch inVD inVE vs)
    (ht : t.wfCheck Γ Δ = true) (he : e.wfCheck Γ Δ = true)
    (hfin : ∀ od sel, toTFlat (fin_p sel) od outLD = fin_f od sel) :
    toTFlat (hoistStoreArms jTs sp outVD c (denote (IVal K) (JLabel KL) t vs ls)
        (denote (IVal K) (JLabel KL) e vs ls) fin_p) outVD outLD =
      hoistStoreArmsFlat jTs sp (iout c) t e inVD inVE outVD fin_f :=
  hoistStoreArmsBiFlat_eq jTs sp c t e hΓ hΓ hΔ hmV hmV ht he hfin

private theorem hoistDiamondFlat_eq {rs : List Ty} {jTs : List Ty} (jLbl : KL jTs)
    (tf : TFlat rs) (plan : DiamondPlan)
    {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((t : Ty) × IVal K t)} {ls : List ((ts : List Ty) × JLabel KL ts)}
    {inVD outVD outLD : Nat} {inVE : Trie ((t : Ty) × IVal K t)}
    (hΓ : CtxTypes Γ vs) (hΔ : CtxTypes Δ ls) (hmV : TrieCtxMatch inVD inVE vs)
    (hwf : tf.wfCheck Γ Δ = true) :
    toTFlat (hoistDiamond jLbl plan outVD (denote (IVal K) (JLabel KL) tf vs ls)) outVD outLD =
      hoistDiamondFlat jLbl plan tf inVD inVE outVD outLD := by
  cases tf with
  | jnz c t e =>
    obtain ⟨hc, ht, he⟩ := wf_jnz hwf
    dsimp only [denote]; rw [denoteArg_eq_some_resolveEnvArg hΓ hmV c hc]
    cases plan with
    | jnz pT pE =>
      dsimp only [hoistDiamond, hoistDiamondFlat]
      exact hoistJnzArmsFlat_eq jTs pT pE _ t e hΓ hΔ hmV ht he fun _ _ => rfl
    | jnzStore sp =>
      dsimp only [hoistDiamond, hoistDiamondFlat]
      exact hoistStoreArmsFlat_eq jTs sp _ t e hΓ hΔ hmV ht he fun _ _ => rfl
    | _ => rfl
  | let_ op k =>
    obtain ⟨ha, hk⟩ := wf_let hwf
    dsimp only [denote]; rw [denoteArgs_eq_some_resolveEnvArgs hΓ hmV op.args ha]
    cases plan with
    | let_ rest =>
      dsimp only [hoistDiamond, hoistDiamondFlat, toTFlat]
      exact congrArg (TFlat.let_ _) (hoistDiamondFlat_eq jLbl k rest (CtxTypes.push _ hΓ) hΔ
        (trieCtxMatch_insertTupEnv hmV _) hk)
    | _ => rfl
  | load t a k =>
    obtain ⟨ha, hk⟩ := wf_load hwf
    dsimp only [denote]; rw [denoteArg_eq_some_resolveEnvArg hΓ hmV a ha]
    cases plan with
    | load rest =>
      dsimp only [hoistDiamond, hoistDiamondFlat, toTFlat]
      exact congrArg (TFlat.load t _)
        (hoistDiamondFlat_eq jLbl k rest (.cons hΓ) hΔ (hmV.cons t _) hk)
    | _ => rfl
  | store v a k =>
    obtain ⟨hv, ha, hk⟩ := wf_store hwf; dsimp only [denote]
    rw [denoteArg_eq_some_resolveEnvArg hΓ hmV v hv,
      denoteArg_eq_some_resolveEnvArg hΓ hmV a ha]
    cases plan with
    | store rest =>
      dsimp only [hoistDiamond, hoistDiamondFlat, toTFlat]
      exact congrArg (TFlat.store _ _) (hoistDiamondFlat_eq jLbl k rest hΓ hΔ hmV hk)
    | _ => rfl
  | call f bs args k hint =>
    obtain ⟨ha, hk⟩ := wf_call hwf
    dsimp only [denote]; rw [denoteArgs_eq_some_resolveEnvArgs hΓ hmV args ha]
    cases plan with
    | call rest =>
      dsimp only [hoistDiamond, hoistDiamondFlat, toTFlat]
      exact congrArg (TFlat.call f bs _ · hint)
        (hoistDiamondFlat_eq jLbl k rest (CtxTypes.push _ hΓ) hΔ
          (trieCtxMatch_insertTupEnv hmV _) hk)
    | _ => rfl
  | _ =>
    have h := denote_sameHead hΓ hΔ hwf; generalize denote _ _ _ _ _ = e at h ⊢
    cases h; cases plan <;> rfl

private theorem tryPureJnzDiamondBiFlat_eq {rs : List Ty} (bitsOnly : Bool)
    (c : Arg (IVal K) .bool) (t e : TFlat rs)
    {ΓT ΓE : List Ty} {Δ : List (List Ty)}
    {vsT vsE : List ((t : Ty) × IVal K t)} {ls : List ((ts : List Ty) × JLabel KL ts)}
    {inVDT inVDE inLD outVD outLD : Nat}
    {inVET inVEE : Trie ((t : Ty) × IVal K t)} {inLE : Trie ((ts : List Ty) × JLabel KL ts)}
    (hΓT : CtxTypes ΓT vsT) (hΓE : CtxTypes ΓE vsE) (hΔ : CtxTypes Δ ls)
    (hmVT : TrieCtxMatch inVDT inVET vsT) (hmVE : TrieCtxMatch inVDE inVEE vsE)
    (hmL : TrieCtxMatch inLD inLE ls)
    (ht : t.wfCheck ΓT Δ = true) (he : e.wfCheck ΓE Δ = true) :
    (tryPureJnzDiamond bitsOnly outVD c
        (denote (IVal K) (JLabel KL) t vsT ls)
        (denote (IVal K) (JLabel KL) e vsE ls)).map (fun ex => toTFlat ex outVD outLD) =
      tryPureJnzDiamondBiFlat bitsOnly (iout c) t e
        inVDT inVET inVDE inVEE inLD inLE outVD outLD := by
  have hArm : ∀ (tgt : ArmTarget) (sig : List Ty) (fin_p : Tup (Arg K) sig → Expr K KL rs)
      (fin_f : Nat → Tup (Arg K) sig → TFlat rs),
      (∀ od sel, toTFlat (fin_p sel) od outLD = fin_f od sel) →
      ((if isSelectSigWith bitsOnly sig then
          match checkArm tgt 2 4 outVD (denote (IVal K) (JLabel KL) t vsT ls),
                checkArm tgt 2 4 outVD (denote (IVal K) (JLabel KL) e vsE ls) with
          | some (pT, _), some (pE, _) =>
            some (hoistJnzArms sig pT pE outVD c
              (denote (IVal K) (JLabel KL) t vsT ls) (denote (IVal K) (JLabel KL) e vsE ls) fin_p)
          | _, _ => none
        else none).map (fun ex => toTFlat ex outVD outLD)) =
        (if isSelectSigWith bitsOnly sig then
          match checkArmFlat tgt 2 4 inLD inLE t, checkArmFlat tgt 2 4 inLD inLE e with
          | some (pT, _), some (pE, _) =>
            some (hoistJnzArmsBiFlat sig pT pE (iout c) t e inVDT inVET inVDE inVEE outVD fin_f)
          | _, _ => none
        else none) := by
    intro tgt sig fin_p fin_f hfin
    cases isSelectSigWith bitsOnly sig with
    | false => rfl
    | true =>
      rw [ite_eq_left rfl, ite_eq_left rfl,
        checkArmFlat_eq tgt t 2 4 outVD hΓT hΔ hmL ht,
        checkArmFlat_eq tgt e 2 4 outVD hΓE hΔ hmL he]
      cases checkArmFlat tgt 2 4 inLD inLE t with
      | none => rfl
      | some resT =>
        cases checkArmFlat tgt 2 4 inLD inLE e with
        | none => rfl
        | some resE =>
          exact congrArg some
            (hoistJnzArmsBiFlat_eq sig resT.1 resE.1 c t e hΓT hΓE hΔ hmVT hmVE ht he hfin)
  dsimp only [tryPureJnzDiamond, tryPureJnzDiamondBiFlat]
  rw [findFirstJumpFlat_eq 8 t hΓT hΔ hmL ht]
  cases findFirstJumpFlat 8 inLD inLE t with
  | none => exact hArm .ret rs _ _ fun _ _ => rfl
  | some tgt => rcases tgt with ⟨jTs, jId, _⟩; exact hArm (.tag jId jTs) jTs _ _ fun _ _ => rfl

private theorem tryStoreJnzDiamondBiFlat_eq {rs : List Ty} (bitsOnly : Bool)
    (c : Arg (IVal K) .bool) (t e : TFlat rs)
    {ΓT ΓE : List Ty} {Δ : List (List Ty)}
    {vsT vsE : List ((t : Ty) × IVal K t)} {ls : List ((ts : List Ty) × JLabel KL ts)}
    {inVDT inVDE inLD outVD outLD : Nat}
    {inVET inVEE : Trie ((t : Ty) × IVal K t)} {inLE : Trie ((ts : List Ty) × JLabel KL ts)}
    (hΓT : CtxTypes ΓT vsT) (hΓE : CtxTypes ΓE vsE) (hΔ : CtxTypes Δ ls)
    (hmVT : TrieCtxMatch inVDT inVET vsT) (hmVE : TrieCtxMatch inVDE inVEE vsE)
    (hmL : TrieCtxMatch inLD inLE ls)
    (ht : t.wfCheck ΓT Δ = true) (he : e.wfCheck ΓE Δ = true) :
    (tryStoreJnzDiamond bitsOnly outVD c
        (denote (IVal K) (JLabel KL) t vsT ls)
        (denote (IVal K) (JLabel KL) e vsE ls)).map (fun ex => toTFlat ex outVD outLD) =
      tryStoreJnzDiamondBiFlat bitsOnly (iout c) t e
        inVDT inVET inVDE inVEE inLD inLE outVD outLD := by
  have hArm : ∀ (tgt : ArmTarget) (sig : List Ty) (fin_p : Tup (Arg K) sig → Expr K KL rs)
      (fin_f : Nat → Tup (Arg K) sig → TFlat rs),
      (∀ od sel, toTFlat (fin_p sel) od outLD = fin_f od sel) →
      ((if isSelectSigWith bitsOnly sig then
          (checkStoreArms bitsOnly tgt outVD
              (denote (IVal K) (JLabel KL) t vsT ls)
              (denote (IVal K) (JLabel KL) e vsE ls)).map fun sp =>
            hoistStoreArms sig sp outVD c
              (denote (IVal K) (JLabel KL) t vsT ls) (denote (IVal K) (JLabel KL) e vsE ls) fin_p
        else none).map (fun ex => toTFlat ex outVD outLD)) =
        (if isSelectSigWith bitsOnly sig then
          (checkStoreArmsBiFlat bitsOnly tgt inVDT inVET inVDE inVEE inLD inLE outVD t e).map
            fun sp =>
              hoistStoreArmsBiFlat sig sp (iout c) t e inVDT inVET inVDE inVEE outVD fin_f
        else none) := by
    intro tgt sig fin_p fin_f hfin
    cases isSelectSigWith bitsOnly sig with
    | false => rfl
    | true =>
      rw [ite_eq_left rfl, ite_eq_left rfl,
        checkStoreArmsBiFlat_eq bitsOnly tgt t e hΓT hΓE hΔ hmVT hmVE hmL ht he]
      cases checkStoreArmsBiFlat bitsOnly tgt inVDT inVET inVDE inVEE inLD inLE outVD t e with
      | none => rfl
      | some sp =>
        exact congrArg some
          (hoistStoreArmsBiFlat_eq sig sp c t e hΓT hΓE hΔ hmVT hmVE ht he hfin)
  dsimp only [tryStoreJnzDiamond, tryStoreJnzDiamondBiFlat]
  rw [findFirstJumpStoreFlat_eq 16 t hΓT hΔ hmL ht]
  cases findFirstJumpStoreFlat 16 inLD inLE t with
  | none => dsimp only; exact hArm .ret rs _ _ fun _ _ => rfl
  | some tgt =>
    rcases tgt with ⟨jTs, jId, _⟩; dsimp only; exact hArm (.tag jId jTs) jTs _ _ fun _ _ => rfl

private theorem tryJnzDiamondBiFlat_eq {rs : List Ty} (bitsOnly : Bool)
    (c : Arg (IVal K) .bool) (t e : TFlat rs)
    {ΓT ΓE : List Ty} {Δ : List (List Ty)}
    {vsT vsE : List ((t : Ty) × IVal K t)} {ls : List ((ts : List Ty) × JLabel KL ts)}
    {inVDT inVDE inLD outVD outLD : Nat}
    {inVET inVEE : Trie ((t : Ty) × IVal K t)} {inLE : Trie ((ts : List Ty) × JLabel KL ts)}
    (hΓT : CtxTypes ΓT vsT) (hΓE : CtxTypes ΓE vsE) (hΔ : CtxTypes Δ ls)
    (hmVT : TrieCtxMatch inVDT inVET vsT) (hmVE : TrieCtxMatch inVDE inVEE vsE)
    (hmL : TrieCtxMatch inLD inLE ls)
    (ht : t.wfCheck ΓT Δ = true) (he : e.wfCheck ΓE Δ = true) :
    (tryJnzDiamond bitsOnly outVD c
        (denote (IVal K) (JLabel KL) t vsT ls)
        (denote (IVal K) (JLabel KL) e vsE ls)).map (fun ex => toTFlat ex outVD outLD) =
      tryJnzDiamondBiFlat bitsOnly (iout c) t e
        inVDT inVET inVDE inVEE inLD inLE outVD outLD := by
  dsimp only [tryJnzDiamond, tryJnzDiamondBiFlat]
  have hp := tryPureJnzDiamondBiFlat_eq bitsOnly c t e hΓT hΓE hΔ hmVT hmVE hmL ht he
    (outVD := outVD) (outLD := outLD)
  cases hopt : tryPureJnzDiamond bitsOnly outVD c
      (denote (IVal K) (JLabel KL) t vsT ls) (denote (IVal K) (JLabel KL) e vsE ls) with
  | some ex => rw [hopt, Option.map_some] at hp; rw [← hp]; rfl
  | none =>
    rw [hopt, Option.map_none] at hp; rw [← hp]
    exact tryStoreJnzDiamondBiFlat_eq bitsOnly c t e hΓT hΓE hΔ hmVT hmVE hmL ht he

private theorem tryJnzDiamondFlat_eq {rs : List Ty} (bitsOnly : Bool)
    (c : Arg (IVal K) .bool) (t e : TFlat rs)
    {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((t : Ty) × IVal K t)} {ls : List ((ts : List Ty) × JLabel KL ts)}
    {inVD inLD outVD outLD : Nat}
    {inVE : Trie ((t : Ty) × IVal K t)} {inLE : Trie ((ts : List Ty) × JLabel KL ts)}
    (hΓ : CtxTypes Γ vs) (hΔ : CtxTypes Δ ls)
    (hmV : TrieCtxMatch inVD inVE vs) (hmL : TrieCtxMatch inLD inLE ls)
    (ht : t.wfCheck Γ Δ = true) (he : e.wfCheck Γ Δ = true) :
    (tryJnzDiamond bitsOnly outVD c
        (denote (IVal K) (JLabel KL) t vs ls)
        (denote (IVal K) (JLabel KL) e vs ls)).map (fun ex => toTFlat ex outVD outLD) =
      tryJnzDiamondFlat bitsOnly (iout c) t e inVD inVE inLD inLE outVD outLD :=
  tryJnzDiamondBiFlat_eq bitsOnly c t e hΓ hΓ hΔ hmV hmV hmL ht he

private theorem isJumpTag0Flat_eq {rs : List Ty} (bId : Nat) (tf : TFlat rs)
    {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((t : Ty) × IVal K t)} {ls : List ((ts : List Ty) × JLabel KL ts)}
    {inLD : Nat} {inLE : Trie ((ts : List Ty) × JLabel KL ts)}
    (hΓ : CtxTypes Γ vs) (hΔ : CtxTypes Δ ls)
    (hmL : TrieCtxMatch inLD inLE ls) (hwf : tf.wfCheck Γ Δ = true) :
    isJumpTag0 bId (denote (IVal K) (JLabel KL) tf vs ls) =
      isJumpTag0Flat bId inLD inLE tf := by
  cases tf with
  | @jump ts j args =>
    obtain ⟨hj, ha⟩ := wf_jump hwf
    obtain ⟨jl, hlk, hres⟩ := lookupL_eq_some_resolveLabel hΔ hmL hj
    obtain ⟨_, ha'⟩ := ival_args hΓ ha
    dsimp only [denote]; rw [hlk, ha']; dsimp only [isJumpTag0, isJumpTag0Flat]
    cases ts with
    | cons _ _ => cases jl <;> rfl
    | nil => rw [hres]; cases jl <;> rfl
  | let_ op _ =>
    obtain ⟨ha, _⟩ := wf_let hwf; obtain ⟨_, ha'⟩ := ival_args hΓ ha
    dsimp only [denote]; rw [ha']; rfl
  | exit _ args =>
    obtain ⟨_, ha'⟩ := ival_args hΓ hwf
    dsimp only [denote]; rw [ha']; rfl
  | _ =>
    have h := denote_sameHead hΓ hΔ hwf; generalize denote _ _ _ _ _ = e at h ⊢
    cases h; rfl

private theorem noTagJumpFlat_eq {rs : List Ty} (bId : Nat) :
    (fuel : Nat) → (tf : TFlat rs) → {Γ : List Ty} → {Δ : List (List Ty)} →
    {vs : List ((t : Ty) × IVal K t)} → {ls : List ((ts : List Ty) × JLabel KL ts)} →
    {inLD : Nat} → {inLE : Trie ((ts : List Ty) × JLabel KL ts)} →
    CtxTypes Γ vs → CtxTypes Δ ls → TrieCtxMatch inLD inLE ls → tf.wfCheck Γ Δ = true →
    noTagJump fuel bId (denote (IVal K) (JLabel KL) tf vs ls) =
      noTagJumpFlat fuel bId inLD inLE tf
  | 0, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | fuel + 1, tf, Γ, Δ, vs, ls, inLD, inLE, hΓ, hΔ, hmL, hwf => by
    cases tf with
    | let_ op k =>
      obtain ⟨ha, hk⟩ := wf_let hwf; obtain ⟨_, ha'⟩ := ival_args hΓ ha
      dsimp only [denote]; rw [ha']; dsimp only [noTagJump, noTagJumpFlat]
      exact noTagJumpFlat_eq bId fuel k (CtxTypes.push _ hΓ) hΔ hmL hk
    | roAddr _ k =>
      have hk := wf_roAddr hwf
      dsimp only [denote, noTagJump, noTagJumpFlat]
      exact noTagJumpFlat_eq bId fuel k (.cons hΓ) hΔ hmL hk
    | fnAddr _ k =>
      have hk := wf_fnAddr hwf
      dsimp only [denote, noTagJump, noTagJumpFlat]
      exact noTagJumpFlat_eq bId fuel k (.cons hΓ) hΔ hmL hk
    | load t a k =>
      obtain ⟨ha, hk⟩ := wf_load hwf; obtain ⟨_, ha'⟩ := ival_arg hΓ ha
      dsimp only [denote]; rw [ha']; dsimp only [noTagJump, noTagJumpFlat]
      exact noTagJumpFlat_eq bId fuel k (.cons hΓ) hΔ hmL hk
    | store v a k =>
      obtain ⟨hv, ha, hk⟩ := wf_store hwf
      obtain ⟨_, hv'⟩ := ival_arg hΓ hv; obtain ⟨_, ha'⟩ := ival_arg hΓ ha
      dsimp only [denote]; rw [hv', ha']; dsimp only [noTagJump, noTagJumpFlat]
      exact noTagJumpFlat_eq bId fuel k hΓ hΔ hmL hk
    | call _ _ args k =>
      obtain ⟨ha, hk⟩ := wf_call hwf; obtain ⟨_, ha'⟩ := ival_args hΓ ha
      dsimp only [denote]; rw [ha']; dsimp only [noTagJump, noTagJumpFlat]
      exact noTagJumpFlat_eq bId fuel k (CtxTypes.push _ hΓ) hΔ hmL hk
    | callTable _ _ idx args k =>
      obtain ⟨hi, ha, hk⟩ := wf_callTable hwf
      obtain ⟨_, hi'⟩ := ival_arg hΓ hi; obtain ⟨_, ha'⟩ := ival_args hΓ ha
      dsimp only [denote]; rw [hi', ha']; dsimp only [noTagJump, noTagJumpFlat]
      exact noTagJumpFlat_eq bId fuel k (CtxTypes.push _ hΓ) hΔ hmL hk
    | callInd fn _ args k =>
      obtain ⟨hf, ha, hk⟩ := wf_callInd hwf
      obtain ⟨_, hf'⟩ := ival_arg hΓ hf; obtain ⟨_, ha'⟩ := ival_args hΓ ha
      dsimp only [denote]; rw [hf', ha']; dsimp only [noTagJump, noTagJumpFlat]
      exact noTagJumpFlat_eq bId fuel k (CtxTypes.push _ hΓ) hΔ hmL hk
    | jnz c t e =>
      obtain ⟨hc, ht, he⟩ := wf_jnz hwf; obtain ⟨_, hc'⟩ := ival_arg hΓ hc
      dsimp only [denote]; rw [hc']; dsimp only [noTagJump, noTagJumpFlat]
      rw [noTagJumpFlat_eq bId fuel t hΓ hΔ hmL ht, noTagJumpFlat_eq bId fuel e hΓ hΔ hmL he]
    | jump j args =>
      obtain ⟨hj, ha⟩ := wf_jump hwf
      obtain ⟨jl, hlk, hres⟩ := lookupL_eq_some_resolveLabel hΔ hmL hj
      obtain ⟨_, ha'⟩ := ival_args hΓ ha
      dsimp only [denote]; rw [hlk, ha']; dsimp only [noTagJump, noTagJumpFlat]; rw [hres]
      cases jl <;> rfl
    | exit _ args =>
      obtain ⟨_, ha'⟩ := ival_args hΓ hwf
      dsimp only [denote]; rw [ha']; rfl
    | _ =>
      have h := denote_sameHead hΓ hΔ hwf; generalize denote _ _ _ _ _ = e at h ⊢
      cases h; rfl

private theorem noGroupFlat_eq {rs : List Ty} :
    (fuel : Nat) → (tf : TFlat rs) → {Γ : List Ty} → {Δ : List (List Ty)} →
    {vs : List ((t : Ty) × IVal K t)} → {ls : List ((ts : List Ty) × JLabel KL ts)} →
    CtxTypes Γ vs → CtxTypes Δ ls → tf.wfCheck Γ Δ = true →
    noGroupExpr fuel (denote (IVal K) (JLabel KL) tf vs ls) = noGroupFlat fuel tf
  | 0, _, _, _, _, _, _, _, _ => rfl
  | fuel + 1, tf, Γ, Δ, vs, ls, hΓ, hΔ, hwf => by
    cases tf with
    | let_ op k =>
      obtain ⟨ha, hk⟩ := wf_let hwf; obtain ⟨_, ha'⟩ := ival_args hΓ ha
      dsimp only [denote]; rw [ha']; dsimp only [noGroupExpr, noGroupFlat]
      exact noGroupFlat_eq fuel k (CtxTypes.push _ hΓ) hΔ hk
    | roAddr _ k =>
      have hk := wf_roAddr hwf
      dsimp only [denote, noGroupExpr, noGroupFlat]
      exact noGroupFlat_eq fuel k (.cons hΓ) hΔ hk
    | fnAddr _ k =>
      have hk := wf_fnAddr hwf
      dsimp only [denote, noGroupExpr, noGroupFlat]
      exact noGroupFlat_eq fuel k (.cons hΓ) hΔ hk
    | load t a k =>
      obtain ⟨ha, hk⟩ := wf_load hwf; obtain ⟨_, ha'⟩ := ival_arg hΓ ha
      dsimp only [denote]; rw [ha']; dsimp only [noGroupExpr, noGroupFlat]
      exact noGroupFlat_eq fuel k (.cons hΓ) hΔ hk
    | store v a k =>
      obtain ⟨hv, ha, hk⟩ := wf_store hwf
      obtain ⟨_, hv'⟩ := ival_arg hΓ hv; obtain ⟨_, ha'⟩ := ival_arg hΓ ha
      dsimp only [denote]; rw [hv', ha']; dsimp only [noGroupExpr, noGroupFlat]
      exact noGroupFlat_eq fuel k hΓ hΔ hk
    | call _ _ args k =>
      obtain ⟨ha, hk⟩ := wf_call hwf; obtain ⟨_, ha'⟩ := ival_args hΓ ha
      dsimp only [denote]; rw [ha']; dsimp only [noGroupExpr, noGroupFlat]
      exact noGroupFlat_eq fuel k (CtxTypes.push _ hΓ) hΔ hk
    | callTable _ _ idx args k =>
      obtain ⟨hi, ha, hk⟩ := wf_callTable hwf
      obtain ⟨_, hi'⟩ := ival_arg hΓ hi; obtain ⟨_, ha'⟩ := ival_args hΓ ha
      dsimp only [denote]; rw [hi', ha']; dsimp only [noGroupExpr, noGroupFlat]
      exact noGroupFlat_eq fuel k (CtxTypes.push _ hΓ) hΔ hk
    | callInd fn _ args k =>
      obtain ⟨hf, ha, hk⟩ := wf_callInd hwf
      obtain ⟨_, hf'⟩ := ival_arg hΓ hf; obtain ⟨_, ha'⟩ := ival_args hΓ ha
      dsimp only [denote]; rw [hf', ha']; dsimp only [noGroupExpr, noGroupFlat]
      exact noGroupFlat_eq fuel k (CtxTypes.push _ hΓ) hΔ hk
    | jnz c t e =>
      obtain ⟨hc, ht, he⟩ := wf_jnz hwf; obtain ⟨_, hc'⟩ := ival_arg hΓ hc
      dsimp only [denote]; rw [hc']; dsimp only [noGroupExpr, noGroupFlat]
      rw [noGroupFlat_eq fuel t hΓ hΔ ht, noGroupFlat_eq fuel e hΓ hΔ he]
    | exit _ args =>
      obtain ⟨_, ha'⟩ := ival_args hΓ hwf
      dsimp only [denote]; rw [ha']; rfl
    | _ =>
      have h := denote_sameHead hΓ hΔ hwf; generalize denote _ _ _ _ _ = e at h ⊢
      cases h; rfl

private theorem tryShortJnzFlat_eq {rs : List Ty} (bId : Nat)
    (b0 : TFlat rs) (c : Arg (IVal K) .bool) (t e : TFlat rs)
    {Γ0 Γ : List Ty} {Δ : List (List Ty)}
    {vs0 vs : List ((t : Ty) × IVal K t)} {ls : List ((ts : List Ty) × JLabel KL ts)}
    {inVD0 inVD inLD outVD outLD : Nat}
    {inVE0 inVE : Trie ((t : Ty) × IVal K t)} {inLE : Trie ((ts : List Ty) × JLabel KL ts)}
    (hΓ0 : CtxTypes Γ0 vs0) (hΓ : CtxTypes Γ vs) (hΔ : CtxTypes Δ ls)
    (hmV0 : TrieCtxMatch inVD0 inVE0 vs0) (hmV : TrieCtxMatch inVD inVE vs)
    (hmL : TrieCtxMatch inLD inLE ls)
    (hb0 : b0.wfCheck Γ0 Δ = true) (ht : t.wfCheck Γ Δ = true) (he : e.wfCheck Γ Δ = true) :
    (tryShortJnz bId (denote (IVal K) (JLabel KL) b0 vs0 ls) outVD c
        (denote (IVal K) (JLabel KL) t vs ls)
        (denote (IVal K) (JLabel KL) e vs ls)).map (fun ex => toTFlat ex outVD outLD) =
      tryShortJnzFlat bId b0 inVD0 inVE0 (iout c) t e inVD inVE inLD inLE outVD outLD := by
  dsimp only [tryShortJnz, tryShortJnzFlat]
  rw [noTagJumpFlat_eq bId 32 t hΓ hΔ hmL ht, noTagJumpFlat_eq bId 32 e hΓ hΔ hmL he,
      isJumpTag0Flat_eq bId e hΓ hΔ hmL he, isJumpTag0Flat_eq bId t hΓ hΔ hmL ht]
  by_cases h1 : (noTagJumpFlat 32 bId inLD inLE t && noTagJumpFlat 32 bId inLD inLE e) = true
  · simp only [h1, ↓reduceIte]
    exact tryJnzDiamondFlat_eq true c t e hΓ hΔ hmV hmL ht he
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (isJumpTag0Flat bId inLD inLE e && noTagJumpFlat 32 bId inLD inLE t) = true
    · simp only [h2, ↓reduceIte]
      exact tryJnzDiamondBiFlat_eq true c t b0 hΓ hΓ0 hΔ hmV hmV0 hmL ht hb0
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : (isJumpTag0Flat bId inLD inLE t && noTagJumpFlat 32 bId inLD inLE e) = true
      · simp only [h3, ↓reduceIte]
        exact tryJnzDiamondBiFlat_eq true c b0 e hΓ0 hΓ hΔ hmV0 hmV hmL hb0 he
      · simp only [h3, Bool.false_eq_true, ↓reduceIte, Option.map_none]

private theorem hasShortCandFlat_eq {rs : List Ty} (bId : Nat) (b0 : TFlat rs)
    {Γ0 : List Ty} {Δ : List (List Ty)}
    {vs0 : List ((t : Ty) × IVal K t)} {ls : List ((ts : List Ty) × JLabel KL ts)}
    {inVD0 inLD : Nat}
    {inVE0 : Trie ((t : Ty) × IVal K t)} {inLE : Trie ((ts : List Ty) × JLabel KL ts)}
    (hΓ0 : CtxTypes Γ0 vs0) (hΔ : CtxTypes Δ ls)
    (hmV0 : TrieCtxMatch inVD0 inVE0 vs0) (hmL : TrieCtxMatch inLD inLE ls)
    (hb0 : b0.wfCheck Γ0 Δ = true) :
    ∀ (fuel : Nat) (tf : TFlat rs) {Γ vs inVD inVE} (outVD : Nat),
      CtxTypes Γ vs → TrieCtxMatch inVD inVE vs → tf.wfCheck Γ Δ = true →
      hasShortCand bId (denote (IVal K) (JLabel KL) b0 vs0 ls) fuel outVD
          (denote (IVal K) (JLabel KL) tf vs ls) =
        hasShortCandFlat bId b0 inVD0 inVE0 fuel inVD inVE inLD inLE outVD tf
  | 0, _, _, _, _, _, _, _, _, _ => rfl
  | fuel + 1, tf, Γ, vs, inVD, inVE, outVD, hΓ, hmV, hwf => by
    cases tf with
    | let_ op k =>
      obtain ⟨ha, hk⟩ := wf_let hwf; obtain ⟨_, ha'⟩ := ival_args hΓ ha
      dsimp only [denote]; rw [ha']; dsimp only [hasShortCand, hasShortCandFlat]
      exact hasShortCandFlat_eq bId b0 hΓ0 hΔ hmV0 hmL hb0 fuel k (outVD + _)
        (CtxTypes.push _ hΓ) (trieCtxMatch_insertTupEnv hmV _) hk
    | load t a k =>
      obtain ⟨ha, hk⟩ := wf_load hwf; obtain ⟨_, ha'⟩ := ival_arg hΓ ha
      dsimp only [denote]; rw [ha']; dsimp only [hasShortCand, hasShortCandFlat]
      exact hasShortCandFlat_eq bId b0 hΓ0 hΔ hmV0 hmL hb0 fuel k (outVD + 1)
        (.cons hΓ) (hmV.cons t _) hk
    | store v a k =>
      obtain ⟨hv, ha, hk⟩ := wf_store hwf
      obtain ⟨_, hv'⟩ := ival_arg hΓ hv; obtain ⟨_, ha'⟩ := ival_arg hΓ ha
      dsimp only [denote]; rw [hv', ha']; dsimp only [hasShortCand, hasShortCandFlat]
      exact hasShortCandFlat_eq bId b0 hΓ0 hΔ hmV0 hmL hb0 fuel k outVD hΓ hmV hk
    | call _ bs args k =>
      obtain ⟨ha, hk⟩ := wf_call hwf; obtain ⟨_, ha'⟩ := ival_args hΓ ha
      dsimp only [denote]; rw [ha']; dsimp only [hasShortCand, hasShortCandFlat]
      exact hasShortCandFlat_eq bId b0 hΓ0 hΔ hmV0 hmL hb0 fuel k (outVD + bs.length)
        (CtxTypes.push _ hΓ) (trieCtxMatch_insertTupEnv hmV _) hk
    | callTable _ bs idx args k =>
      obtain ⟨hi, ha, hk⟩ := wf_callTable hwf
      obtain ⟨_, hi'⟩ := ival_arg hΓ hi; obtain ⟨_, ha'⟩ := ival_args hΓ ha
      dsimp only [denote]; rw [hi', ha']; dsimp only [hasShortCand, hasShortCandFlat]
      exact hasShortCandFlat_eq bId b0 hΓ0 hΔ hmV0 hmL hb0 fuel k (outVD + bs.length)
        (CtxTypes.push _ hΓ) (trieCtxMatch_insertTupEnv hmV _) hk
    | callInd fn bs args k =>
      obtain ⟨hf, ha, hk⟩ := wf_callInd hwf
      obtain ⟨_, hf'⟩ := ival_arg hΓ hf; obtain ⟨_, ha'⟩ := ival_args hΓ ha
      dsimp only [denote]; rw [hf', ha']; dsimp only [hasShortCand, hasShortCandFlat]
      exact hasShortCandFlat_eq bId b0 hΓ0 hΔ hmV0 hmL hb0 fuel k (outVD + bs.length)
        (CtxTypes.push _ hΓ) (trieCtxMatch_insertTupEnv hmV _) hk
    | jnz c t e =>
      obtain ⟨hc, ht, he⟩ := wf_jnz hwf
      dsimp only [denote]; rw [denoteArg_eq_some_resolveEnvArg hΓ hmV c hc]
      dsimp only [hasShortCand, hasShortCandFlat]
      rw [noTagJumpFlat_eq bId 32 t hΓ hΔ hmL ht, noTagJumpFlat_eq bId 32 e hΓ hΔ hmL he,
          isJumpTag0Flat_eq bId e hΓ hΔ hmL he, isJumpTag0Flat_eq bId t hΓ hΔ hmL ht,
          hasShortCandFlat_eq bId b0 hΓ0 hΔ hmV0 hmL hb0 fuel t outVD hΓ hmV ht,
          hasShortCandFlat_eq bId b0 hΓ0 hΔ hmV0 hmL hb0 fuel e outVD hΓ hmV he]
      have hd_te : (tryJnzDiamond true outVD (resolveEnvArg inVD inVE c)
          (denote (IVal K) (JLabel KL) t vs ls) (denote (IVal K) (JLabel KL) e vs ls)).isSome =
        (tryJnzDiamondFlat true (iout (resolveEnvArg inVD inVE c))
          t e inVD inVE inLD inLE outVD 0).isSome := by
        rw [← Option.isSome_map (f := fun ex => toTFlat ex outVD 0),
            tryJnzDiamondFlat_eq true (resolveEnvArg inVD inVE c) t e hΓ hΔ hmV hmL ht he]
      have hd_tb : (tryJnzDiamond true outVD (resolveEnvArg inVD inVE c)
          (denote (IVal K) (JLabel KL) t vs ls) (denote (IVal K) (JLabel KL) b0 vs0 ls)).isSome =
        (tryJnzDiamondBiFlat true (iout (resolveEnvArg inVD inVE c))
          t b0 inVD inVE inVD0 inVE0 inLD inLE outVD 0).isSome := by
        rw [← Option.isSome_map (f := fun ex => toTFlat ex outVD 0),
            tryJnzDiamondBiFlat_eq true (resolveEnvArg inVD inVE c)
              t b0 hΓ hΓ0 hΔ hmV hmV0 hmL ht hb0]
      have hd_be : (tryJnzDiamond true outVD (resolveEnvArg inVD inVE c)
          (denote (IVal K) (JLabel KL) b0 vs0 ls) (denote (IVal K) (JLabel KL) e vs ls)).isSome =
        (tryJnzDiamondBiFlat true (iout (resolveEnvArg inVD inVE c))
          b0 e inVD0 inVE0 inVD inVE inLD inLE outVD 0).isSome := by
        rw [← Option.isSome_map (f := fun ex => toTFlat ex outVD 0),
            tryJnzDiamondBiFlat_eq true (resolveEnvArg inVD inVE c)
              b0 e hΓ0 hΓ hΔ hmV0 hmV hmL hb0 he]
      rw [hd_te, hd_tb, hd_be]
    | exit _ args =>
      obtain ⟨_, ha'⟩ := ival_args hΓ hwf
      dsimp only [denote]; rw [ha']; rfl
    | _ =>
      have h := denote_sameHead hΓ hΔ hwf; generalize denote _ _ _ _ _ = e at h ⊢
      cases h; rfl

private theorem ifOptShortFlat_eq {rs : List Ty} (bId : Nat) (b0 : TFlat rs)
    {Γ0 : List Ty} {Δ : List (List Ty)}
    {vs0 : List ((t : Ty) × IVal K t)} {ls : List ((ts : List Ty) × JLabel KL ts)}
    {inVD0 inLD outLD : Nat}
    {inVE0 : Trie ((t : Ty) × IVal K t)} {inLE : Trie ((ts : List Ty) × JLabel KL ts)}
    (hΓ0 : CtxTypes Γ0 vs0) (hΔ : CtxTypes Δ ls)
    (hmV0 : TrieCtxMatch inVD0 inVE0 vs0) (hmL : TrieCtxMatch inLD inLE ls)
    (hb0 : b0.wfCheck Γ0 Δ = true) :
    ∀ (fuel : Nat) (tf : TFlat rs) {Γ vs inVD inVE} (outVD : Nat),
      CtxTypes Γ vs → TrieCtxMatch inVD inVE vs → tf.wfCheck Γ Δ = true →
      toTFlat (ifOptShort bId (denote (IVal K) (JLabel KL) b0 vs0 ls) fuel outVD
          (denote (IVal K) (JLabel KL) tf vs ls)) outVD outLD =
        ifOptShortFlat bId b0 inVD0 inVE0 fuel tf inVD inVE inLD inLE outVD outLD
  | 0, _, _, _, _, _, _, _, _, _ => rfl
  | fuel + 1, tf, Γ, vs, inVD, inVE, outVD, hΓ, hmV, hwf => by
    cases tf with
    | let_ op k =>
      obtain ⟨ha, hk⟩ := wf_let hwf
      dsimp only [denote]; rw [denoteArgs_eq_some_resolveEnvArgs hΓ hmV op.args ha]
      dsimp only [ifOptShort, ifOptShortFlat, toTFlat]
      exact congrArg (TFlat.let_ _) (ifOptShortFlat_eq bId b0 hΓ0 hΔ hmV0 hmL hb0 fuel k
        (outVD + _) (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hmV _) hk)
    | roAddr sym k =>
      have hk := wf_roAddr hwf
      dsimp only [denote, ifOptShort, ifOptShortFlat, toTFlat]
      exact congrArg (TFlat.roAddr sym) (ifOptShortFlat_eq bId b0 hΓ0 hΔ hmV0 hmL hb0 fuel k
        (outVD + 1) (.cons hΓ) (trieCtxMatch_singleton hmV i64 _) hk)
    | fnAddr sym k =>
      have hk := wf_fnAddr hwf
      dsimp only [denote, ifOptShort, ifOptShortFlat, toTFlat]
      exact congrArg (TFlat.fnAddr sym) (ifOptShortFlat_eq bId b0 hΓ0 hΔ hmV0 hmL hb0 fuel k
        (outVD + 1) (.cons hΓ) (trieCtxMatch_singleton hmV i64 _) hk)
    | load t a k =>
      obtain ⟨ha, hk⟩ := wf_load hwf
      dsimp only [denote]; rw [denoteArg_eq_some_resolveEnvArg hΓ hmV a ha]
      dsimp only [ifOptShort, ifOptShortFlat, toTFlat]
      exact congrArg (TFlat.load t _) (ifOptShortFlat_eq bId b0 hΓ0 hΔ hmV0 hmL hb0 fuel k
        (outVD + 1) (.cons hΓ) (trieCtxMatch_singleton hmV t _) hk)
    | store v a k =>
      obtain ⟨hv, ha, hk⟩ := wf_store hwf; dsimp only [denote]
      rw [denoteArg_eq_some_resolveEnvArg hΓ hmV v hv, denoteArg_eq_some_resolveEnvArg hΓ hmV a ha]
      dsimp only [ifOptShort, ifOptShortFlat, toTFlat]
      exact congrArg (TFlat.store _ _)
        (ifOptShortFlat_eq bId b0 hΓ0 hΔ hmV0 hmL hb0 fuel k outVD hΓ hmV hk)
    | call f bs args k hint =>
      obtain ⟨ha, hk⟩ := wf_call hwf
      dsimp only [denote]; rw [denoteArgs_eq_some_resolveEnvArgs hΓ hmV args ha]
      dsimp only [ifOptShort, ifOptShortFlat, toTFlat]
      exact congrArg (TFlat.call f bs _ · hint)
        (ifOptShortFlat_eq bId b0 hΓ0 hΔ hmV0 hmL hb0 fuel k
          (outVD + bs.length) (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hmV _) hk)
    | callTable tbl bs idx args k =>
      obtain ⟨hi, ha, hk⟩ := wf_callTable hwf
      dsimp only [denote]
      rw [denoteArg_eq_some_resolveEnvArg hΓ hmV idx hi,
          denoteArgs_eq_some_resolveEnvArgs hΓ hmV args ha]
      dsimp only [ifOptShort, ifOptShortFlat, toTFlat]
      exact congrArg (TFlat.callTable tbl bs _ _)
        (ifOptShortFlat_eq bId b0 hΓ0 hΔ hmV0 hmL hb0 fuel k
          (outVD + bs.length) (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hmV _) hk)
    | callInd fn bs args k =>
      obtain ⟨hf, ha, hk⟩ := wf_callInd hwf
      dsimp only [denote]
      rw [denoteArg_eq_some_resolveEnvArg hΓ hmV fn hf,
          denoteArgs_eq_some_resolveEnvArgs hΓ hmV args ha]
      dsimp only [ifOptShort, ifOptShortFlat, toTFlat]
      exact congrArg (TFlat.callInd _ bs _)
        (ifOptShortFlat_eq bId b0 hΓ0 hΔ hmV0 hmL hb0 fuel k
          (outVD + bs.length) (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hmV _) hk)
    | jnz c t e =>
      obtain ⟨hc, ht, he⟩ := wf_jnz hwf
      dsimp only [denote]; rw [denoteArg_eq_some_resolveEnvArg hΓ hmV c hc]
      dsimp only [ifOptShort, ifOptShortFlat]
      have htry := tryShortJnzFlat_eq bId b0 (resolveEnvArg inVD inVE c) t e
        hΓ0 hΓ hΔ hmV0 hmV hmL hb0 ht he (outVD := outVD) (outLD := outLD)
      cases hopt : tryShortJnz bId (denote (IVal K) (JLabel KL) b0 vs0 ls) outVD
          (resolveEnvArg inVD inVE c)
          (denote (IVal K) (JLabel KL) t vs ls) (denote (IVal K) (JLabel KL) e vs ls) with
      | some _ => rw [hopt, Option.map_some] at htry; rw [← htry]; rfl
      | none =>
        rw [hopt, Option.map_none] at htry; rw [← htry]
        dsimp only [Option.getD, toTFlat]
        rw [ifOptShortFlat_eq bId b0 hΓ0 hΔ hmV0 hmL hb0 fuel t outVD hΓ hmV ht,
            ifOptShortFlat_eq bId b0 hΓ0 hΔ hmV0 hmL hb0 fuel e outVD hΓ hmV he]
    | jump j args =>
      obtain ⟨hj, ha⟩ := wf_jump hwf
      obtain ⟨jl, hlk, hres⟩ := lookupL_eq_some_resolveLabel hΔ hmL hj
      dsimp only [denote]; rw [hlk, denoteArgs_eq_some_resolveEnvArgs hΓ hmV args ha]
      dsimp only [ifOptShort, ifOptShortFlat]; rw [hres]; dsimp only
      cases unwrapJLabel jl <;> rfl
    | ret vs' =>
      dsimp only [denote]; rw [denoteArgs_eq_some_resolveEnvArgs hΓ hmV vs' hwf]; rfl
    | exit _ args =>
      dsimp only [denote]; rw [denoteArgs_eq_some_resolveEnvArgs hΓ hmV args hwf]; rfl
    | stackalloc _ _ _ _ _ | hlt | group _ _ => rfl

private theorem ifOptWithFlat_both (bitsOnly : Bool) {rs : List Ty} :
    (∀ (tf : TFlat rs) {Γ Δ vs ls inVD outVD inLD outLD inVE inLE} (depth : Nat),
      CtxTypes Γ vs → CtxTypes Δ ls →
      TrieCtxMatch inVD inVE vs → TrieCtxMatch inLD inLE ls → tf.wfCheck Γ Δ = true →
      toTFlat (ifOptWith bitsOnly depth outVD (denote (IVal K) (JLabel KL) tf vs ls))
          outVD outLD =
        ifOptWithFlat bitsOnly depth tf inVD inVE inLD inLE outVD outLD) ∧
    (∀ {sig : List (List Ty)} (tb : TBlocks rs sig)
      {Γ Δ vs ls inVD outVD inLD outLD inVE inLE} (depth : Nat),
      CtxTypes Γ vs → CtxTypes Δ ls →
      TrieCtxMatch inVD inVE vs → TrieCtxMatch inLD inLE ls → tb.wfCheck Γ Δ = true →
      toTBlocks (ifOptBWith bitsOnly depth outVD (denoteB (IVal K) (JLabel KL) tb vs ls))
          outVD outLD =
        ifOptBWithFlat bitsOnly depth tb inVD inVE inLD inLE outVD outLD) := by
  refine relSim_mutual ⟨
    fun depth op k hΓ _ hmV hmL hwf ih => by
      obtain ⟨ha, hk⟩ := wf_let hwf
      dsimp only [denote]; rw [denoteArgs_eq_some_resolveEnvArgs hΓ hmV op.args ha]
      dsimp only [ifOptWith, ifOptWithFlat, toTFlat]
      exact congrArg (TFlat.let_ _)
        (ih depth (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hmV _) hmL hk),
    fun depth sym k hΓ _ hmV hmL hwf ih => by
      have hk := wf_roAddr hwf
      dsimp only [denote, ifOptWith, ifOptWithFlat, toTFlat]
      exact congrArg (TFlat.roAddr sym)
        (ih depth (.cons hΓ) (trieCtxMatch_singleton hmV i64 _) hmL hk),
    fun depth sym k hΓ _ hmV hmL hwf ih => by
      have hk := wf_fnAddr hwf
      dsimp only [denote, ifOptWith, ifOptWithFlat, toTFlat]
      exact congrArg (TFlat.fnAddr sym)
        (ih depth (.cons hΓ) (trieCtxMatch_singleton hmV i64 _) hmL hk),
    fun depth t a k hΓ _ hmV hmL hwf ih => by
      obtain ⟨ha, hk⟩ := wf_load hwf
      dsimp only [denote]; rw [denoteArg_eq_some_resolveEnvArg hΓ hmV a ha]
      dsimp only [ifOptWith, ifOptWithFlat, toTFlat]
      exact congrArg (TFlat.load t _) (ih depth (.cons hΓ) (trieCtxMatch_singleton hmV t _) hmL hk),
    fun depth v a k hΓ _ hmV hmL hwf ih => by
      obtain ⟨hv, ha, hk⟩ := wf_store hwf; dsimp only [denote]
      rw [denoteArg_eq_some_resolveEnvArg hΓ hmV v hv, denoteArg_eq_some_resolveEnvArg hΓ hmV a ha]
      dsimp only [ifOptWith, ifOptWithFlat, toTFlat]
      exact congrArg (TFlat.store _ _) (ih depth hΓ hmV hmL hk),
    @fun _ _ _ _ _ _ _ _ _ _ _ hint depth f bs args k hΓ _ hmV hmL hwf ih => by
      obtain ⟨ha, hk⟩ := wf_call hwf
      dsimp only [denote]; rw [denoteArgs_eq_some_resolveEnvArgs hΓ hmV args ha]
      dsimp only [ifOptWith, ifOptWithFlat, toTFlat]
      exact congrArg (TFlat.call f bs _ · hint)
        (ih depth (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hmV _) hmL hk),
    fun depth tbl bs idx args k hΓ _ hmV hmL hwf ih => by
      obtain ⟨hi, ha, hk⟩ := wf_callTable hwf; dsimp only [denote]
      rw [denoteArg_eq_some_resolveEnvArg hΓ hmV idx hi,
          denoteArgs_eq_some_resolveEnvArgs hΓ hmV args ha]
      dsimp only [ifOptWith, ifOptWithFlat, toTFlat]
      exact congrArg (TFlat.callTable tbl bs _ _)
        (ih depth (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hmV _) hmL hk),
    fun depth fn bs args k hΓ _ hmV hmL hwf ih => by
      obtain ⟨hf, ha, hk⟩ := wf_callInd hwf; dsimp only [denote]
      rw [denoteArg_eq_some_resolveEnvArg hΓ hmV fn hf,
          denoteArgs_eq_some_resolveEnvArgs hΓ hmV args ha]
      dsimp only [ifOptWith, ifOptWithFlat, toTFlat]
      exact congrArg (TFlat.callInd _ bs _)
        (ih depth (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hmV _) hmL hk),
    fun depth size align ts body k hΓ _ hmV hmL hwf ihb ihk => by
      obtain ⟨hb, hk⟩ := wf_stackalloc hwf
      dsimp only [denote, ifOptWith, ifOptWithFlat, toTFlat]
      have hmLb : TrieCtxMatch 1 (Trie.empty.insert 0 ⟨ts, JLabel.outer (0 : KL ts)⟩)
          ([⟨ts, JLabel.outer 0⟩] : List ((ts : List Ty) × JLabel KL ts)) := by
        simpa only [insertTupEnv, pushTup, List.length_singleton, Nat.zero_add] using
          trieCtxMatch_insertTupEnv (TrieCtxMatch.empty (f := JLabel KL))
            (ts := [ts]) (JLabel.outer (0 : KL ts), ())
      exact congr
        (congrArg (TFlat.stackalloc size align ts)
          (ihb depth (.cons hΓ) (.cons .nil) (trieCtxMatch_singleton hmV i64 _) hmLb hb))
        (ihk depth (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hmV _) hmL hk),
    @fun _ _ _ _ inVD outVD inLD outLD inVE inLE depth c t e hΓ hΔ hmV hmL hwf iht ihe => by
      obtain ⟨hc, ht, he⟩ := wf_jnz hwf
      dsimp only [denote]; rw [denoteArg_eq_some_resolveEnvArg hΓ hmV c hc]
      have ht' := iht depth ht; have he' := ihe depth he
      dsimp only [ifOptWith, ifOptWithFlat]
      cases bitsOnly with
      | false =>
        rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
        dsimp only [toTFlat]; rw [ht', he']
      | true =>
        have htry := tryJnzDiamondFlat_eq true (resolveEnvArg inVD inVE c) t e hΓ hΔ hmV hmL
          ht he (outVD := outVD) (outLD := outLD)
        rw [ite_eq_left rfl, ite_eq_left rfl]
        cases hopt : tryJnzDiamond true outVD (resolveEnvArg inVD inVE c)
            (denote (IVal K) (JLabel KL) t _ _) (denote (IVal K) (JLabel KL) e _ _) with
        | none =>
          rw [hopt, Option.map_none] at htry; rw [← htry]
          dsimp only [Option.getD, toTFlat]; rw [ht', he']
        | some _ => rw [hopt, Option.map_some] at htry; rw [← htry]; rfl,
    fun _ j args hΓ hΔ hmV hmL hwf => by
      obtain ⟨hj, ha⟩ := wf_jump hwf
      obtain ⟨jl, hlk, hres⟩ := lookupL_eq_some_resolveLabel hΔ hmL hj
      dsimp only [denote]; rw [hlk, denoteArgs_eq_some_resolveEnvArgs hΓ hmV args ha]
      dsimp only [ifOptWith, ifOptWithFlat]; rw [hres]; dsimp only
      cases unwrapJLabel jl <;> rfl,
    fun _ vs' hΓ _ hmV _ hwf => by
      dsimp only [denote]; rw [denoteArgs_eq_some_resolveEnvArgs hΓ hmV vs' hwf]; rfl,
    fun _ f args hΓ _ hmV _ hwf => by
      dsimp only [denote]; rw [denoteArgs_eq_some_resolveEnvArgs hΓ hmV args hwf]; rfl,
    fun _ _ _ _ _ _ => rfl,
    @fun sig _ Δ vs ls inVD outVD inLD outLD inVE inLE depth bodies k hΓ hΔ hmV hmL hwf ihB ihK =>
      by
      obtain ⟨hb, hk⟩ := wf_group hwf
      cases bitsOnly with
      | true =>
        cases sig with
        | nil =>
          dsimp only [denote, ifOptWith, ifOptWithFlat]
          rw [ite_eq_left rfl, ite_eq_left rfl]
          dsimp only [toTFlat, List.length_nil, Tup.levels, tagLabels, pushTup]
          rw [Nat.add_zero, ihB depth hΔ hmL hb, ihK depth hΔ hmL hk]
        | cons ts rest =>
          cases rest with
          | nil =>
            dsimp only [denote, ifOptWith, ifOptWithFlat]
            rw [ite_eq_left rfl, ite_eq_left rfl]
            dsimp only [toTFlat, List.length_cons, List.length_nil, Tup.levels, tagLabels, pushTup]
            rw [Nat.zero_add]
            have hΔ' := CtxTypes.cons (a := ts) (v := JLabel.tag depth outLD) hΔ
            have hmL' := trieCtxMatch_singleton hmL ts (JLabel.tag depth outLD)
            rw [ihB (outLD' := outLD + 1) (depth + 1) hΔ' hmL' hb]
            cases ts with
            | cons _ _ =>
              dsimp only [tryShortGroup, Option.getD]
              rw [ihK (outLD' := outLD + 1) (depth + 1) hΔ' hmL' hk]
            | nil =>
              cases bodies with
              | cons b0 bs =>
                cases bs with
                | nil =>
                  obtain ⟨hb0, _⟩ := wf_cons hb
                  dsimp only [pushTypes] at hb0 hk
                  dsimp only [denoteB, pushTup, tryShortGroup]
                  rw [blocks_get_here]
                  have hcan : canShortGroup depth
                      (denote (IVal K) (JLabel KL) b0 vs (⟨[], .tag depth outLD⟩ :: ls)) outVD
                      (denote (IVal K) (JLabel KL) k vs (⟨[], .tag depth outLD⟩ :: ls)) =
                    canShortGroupFlat depth b0 inVD inVE (inLD + 1)
                      (inLE.insert inLD ⟨[], .tag depth outLD⟩) outVD k := by
                    dsimp only [canShortGroup, canShortGroupFlat]
                    rw [noTagJumpFlat_eq depth 32 b0 hΓ hΔ' hmL' hb0,
                        noGroupFlat_eq 32 k hΓ hΔ' hk,
                        hasShortCandFlat_eq depth b0 hΓ hΔ' hmV hmL' hb0 32 k outVD hΓ hmV hk]
                  rw [hcan]
                  change TFlat.group _ _ =
                    TFlat.group _ (if canShortGroupFlat _ _ _ _ _ _ _ _ = true then _ else _)
                  by_cases hcond : canShortGroupFlat depth b0 inVD inVE (inLD + 1)
                      (inLE.insert inLD ⟨[], .tag depth outLD⟩) outVD k = true
                  · rw [ite_eq_left hcond, ite_eq_left hcond]
                    exact congrArg (TFlat.group _)
                      (ifOptShortFlat_eq depth b0 hΓ hΔ' hmV hmL' hb0 32 k outVD hΓ hmV hk)
                  · rw [ite_eq_right hcond, ite_eq_right hcond]
                    dsimp only [Option.getD]
                    rw [ihK (outLD' := outLD + 1) (depth + 1) hΔ' hmL' hk]
          | cons ts₂ rest' =>
            dsimp only [denote, ifOptWith, ifOptWithFlat]
            rw [ite_eq_left rfl, ite_eq_left rfl]
            dsimp only [toTFlat]
            let tagged := tagLabels depth (Tup.levels (ts :: ts₂ :: rest') outLD)
            have hΔ' := ctxTypes_pushTup_rev tagged hΔ
            have hm' := trieCtxMatch_insertTupEnv hmL tagged
            rw [ihB (outLD' := outLD + (ts :: ts₂ :: rest').length)
                  (depth + rest'.length + 2) hΔ' hm' hb,
              ihK (outLD' := outLD + (ts :: ts₂ :: rest').length)
                (depth + rest'.length + 2) hΔ' hm' hk]
      | false =>
        cases sig with
        | nil =>
          dsimp only [denote, ifOptWith, ifOptWithFlat]
          rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
          dsimp only [toTFlat, List.length_nil, Tup.levels, Tup.map, pushTup]
          rw [Nat.add_zero, ihB depth hΔ hmL hb, ihK depth hΔ hmL hk]
        | cons ts rest =>
          cases rest with
          | nil =>
            dsimp only [denote, ifOptWith, ifOptWithFlat]
            rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
            dsimp only [toTFlat, List.length_cons, List.length_nil, Tup.levels, Tup.map, pushTup]
            rw [Nat.zero_add]
            rw [checkDiamondFlat_eq false depth ts k outVD
              hΓ (.cons hΔ) hmV (trieCtxMatch_singleton hmL ts (.loc depth)) hk,
              ihB (outLD' := outLD + 1) (depth + 1) (CtxTypes.cons hΔ)
                (trieCtxMatch_singleton hmL ts (.outer outLD)) hb]
            cases checkDiamondFlat false depth ts inVD inVE (inLD + 1)
                (inLE.insert inLD ⟨ts, .loc depth⟩) outVD k with
            | none =>
              rw [ihK (depth + 1) (CtxTypes.cons hΔ)
                (trieCtxMatch_singleton hmL ts (.outer outLD)) hk]
            | some plan =>
              rw [hoistDiamondFlat_eq (jTs := ts) outLD k plan hΓ (.cons hΔ) hmV hk
                (ls := ⟨ts, .outer outLD⟩ :: ls) (outVD := outVD) (outLD := outLD + 1)]
          | cons ts₂ rest' =>
            dsimp only [denote, ifOptWith, ifOptWithFlat]
            rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
            dsimp only [toTFlat]
            let outer := (Tup.levels (ts :: ts₂ :: rest') outLD).map fun _ l => JLabel.outer l
            have hΔ' := ctxTypes_pushTup_rev outer hΔ
            have hm' := trieCtxMatch_insertTupEnv hmL outer
            rw [ihB (outLD' := outLD + (ts :: ts₂ :: rest').length)
                  (depth + rest'.length + 2) hΔ' hm' hb,
              ihK (outLD' := outLD + (ts :: ts₂ :: rest').length)
                (depth + rest'.length + 2) hΔ' hm' hk],
    fun _ _ _ _ _ _ => rfl,
    fun depth b bs hΓ _ hmV hmL hwf ihb ihbs => by
      obtain ⟨hb, hbs⟩ := wf_cons hwf
      dsimp only [denoteB, ifOptBWith, ifOptBWithFlat, toTBlocks]
      rw [ihb depth (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hmV _) hmL hb,
        ihbs depth hbs]⟩

private def SValsIds (vs : List ((t : Ty) × SVal K t)) : Prop :=
  ∀ i p, listGet? vs i = some p → svalId p.2 = vs.length - 1 - i

private theorem SValsIds.nil : SValsIds [] :=
  fun _ _ h => nomatch h

private theorem SValsIds.cons {vs : List ((t : Ty) × SVal K t)} (hIds : SValsIds vs)
    {t : Ty} (s : SVal K t) (hs : svalId s = vs.length) : SValsIds (⟨t, s⟩ :: vs) := by
  intro i p hp
  cases i with
  | zero =>
    dsimp only [listGet?] at hp
    cases hp
    simp only [List.length_cons, Nat.add_sub_cancel, Nat.sub_zero, hs]
  | succ i' =>
    dsimp only [listGet?] at hp
    have hi := hIds i' p hp
    simp only [List.length_cons]
    omega

private theorem SValsIds.freshSVals : {ts : List Ty} → (xs : Tup K ts) →
    {vs : List ((t : Ty) × SVal K t)} → SValsIds vs →
    SValsIds (pushTup (freshSVals ts xs vs.length) vs)
  | [], (), _, hIds => hIds
  | t :: _, (x, xs), vs, hIds => by
    dsimp only [freshSVals, pushTup]
    exact SValsIds.freshSVals xs (hIds.cons (.val (.var x) vs.length) rfl)

private theorem SValsIds.dummySVals : (ts : List Ty) →
    {vs : List ((t : Ty) × SVal K t)} → SValsIds vs →
    SValsIds (pushTup (dummySVals ts vs.length) vs)
  | [], _, hIds => hIds
  | t :: ts, vs, hIds => by
    dsimp only [dummySVals, pushTup]
    exact SValsIds.dummySVals ts (hIds.cons (.val (.imm default) vs.length) rfl)

private theorem flatArgIsLevel_eq {Γ : List Ty} {vs : List ((t : Ty) × SVal K t)}
    (hΓ : CtxTypes Γ vs) (hIds : SValsIds vs) (cid : Nat) {t : Ty}
    (a : Arg K t) (ha : checkArg Γ t a = true) :
    ∃ a', denoteArg vs a = some a' ∧ sargIsId cid a' = flatArgIsLevel cid vs.length a := by
  cases a with
  | imm c => exact ⟨.imm c, rfl, rfl⟩
  | var idx =>
    obtain ⟨s, hget, _⟩ := ctxTypes_listGet? hΓ (checkArg_eq_true_iff.mp ha)
    have hden : denoteArg vs (.var (t := t) idx) = some (.var s) := by
      dsimp only [denoteArg, lookupV]; rw [hget]; dsimp only
      rw [PassFlatKit.castTy_self]
    refine ⟨.var s, hden, ?_⟩
    dsimp only [sargIsId, flatArgIsLevel, levelArg]
    rw [hIds idx ⟨t, s⟩ hget]

private theorem flatArgsHasLevel_eq {Γ : List Ty} {vs : List ((t : Ty) × SVal K t)}
    (hΓ : CtxTypes Γ vs) (hIds : SValsIds vs) (cid : Nat) :
    {ts : List Ty} → (as : Tup (Arg K) ts) → checkArgs Γ as = true →
    ∃ as', denoteArgs vs as = some as' ∧ sargsHasId cid as' = flatArgsHasLevel cid vs.length as
  | [], (), _ => ⟨(), rfl, rfl⟩
  | _ :: _, (a, as), hc => by
    dsimp only [checkArgs] at hc; simp only [Bool.and_eq_true] at hc
    obtain ⟨a', ha', haeq⟩ := flatArgIsLevel_eq hΓ hIds cid a hc.1
    obtain ⟨as', has', haseq⟩ := flatArgsHasLevel_eq hΓ hIds cid as hc.2
    exact ⟨(a', as'), by dsimp only [denoteArgs]; rw [ha', has'],
      by dsimp only [sargsHasId, flatArgsHasLevel]; rw [haeq, haseq]⟩

private theorem shouldDeferCmpFlat_eq :
    ∀ (fuel : Nat) {rs : List Ty} (tf : TFlat rs) (cid : Nat) (saw : Bool)
      {Γ : List Ty} {Δ : List (List Ty)}
      {vs : List ((t : Ty) × SVal K t)} {ls : List ((ts : List Ty) × KL ts)},
    CtxTypes Γ vs → CtxTypes Δ ls → SValsIds vs → tf.wfCheck Γ Δ = true →
    shouldDeferCmp cid fuel saw vs.length (denote (SVal K) KL tf vs ls) =
      shouldDeferCmpFlat cid fuel saw vs.length tf
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | fuel + 1, _, .let_ (ts := ts) ⟨code, args⟩ k, cid, saw, _, _, vs, _, hΓ, hΔ, hIds, hwf => by
    obtain ⟨ha, hk⟩ := wf_let hwf
    cases code with
    | select u =>
      rcases args with ⟨c, aT, aE, ⟨⟩⟩
      simp only [checkArgs, Bool.and_eq_true] at ha
      obtain ⟨c', hc', hce⟩ := flatArgIsLevel_eq hΓ hIds cid c ha.1
      obtain ⟨t', ht', hte⟩ := flatArgIsLevel_eq hΓ hIds cid aT ha.2.1
      obtain ⟨e', he', hee⟩ := flatArgIsLevel_eq hΓ hIds cid aE ha.2.2.1
      dsimp only [denote, denoteArgs]
      rw [hc', ht', he']
      dsimp only [shouldDeferCmp, shouldDeferCmpFlat, shouldDeferCmpStep, shouldDeferCmpFlatStep]
      rw [hce, hte, hee]
      cases (flatArgIsLevel cid vs.length c && !flatArgIsLevel cid vs.length aT &&
          !flatArgIsLevel cid vs.length aE) with
      | true => rfl
      | false =>
        cases (flatArgIsLevel cid vs.length c || flatArgIsLevel cid vs.length aT ||
            flatArgIsLevel cid vs.length aE) with
        | true => rfl
        | false =>
          have hih := shouldDeferCmpFlat_eq fuel k cid true (CtxTypes.push _ hΓ) hΔ
            (hIds.dummySVals [u]) hk
          have hlen : (pushTup (dummySVals [u] vs.length) vs).length = vs.length + 1 := by
            rw [pushTup_length]; simp
          rw [hlen] at hih
          exact hih
    | _ =>
      obtain ⟨args', hda, hhas⟩ := flatArgsHasLevel_eq hΓ hIds cid args ha
      dsimp only [denote]; rw [hda]
      dsimp only [shouldDeferCmp, shouldDeferCmpFlat, shouldDeferCmpStep, shouldDeferCmpFlatStep]
      rw [hhas]
      cases flatArgsHasLevel cid vs.length args with
      | true => rfl
      | false =>
        rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
        rw [← pushTup_length (dummySVals _ vs.length) vs]
        exact shouldDeferCmpFlat_eq fuel k cid _
          (CtxTypes.push _ hΓ) hΔ (hIds.dummySVals _) hk
  | _ + 1, _, .roAddr _ _, _, _, _, _, _, _, _, _, _, _ => rfl
  | _ + 1, _, .fnAddr _ _, _, _, _, _, _, _, _, _, _, _ => rfl
  | _ + 1, _, .load _ _ _, _, _, _, _, _, _, hΓ, hΔ, _, hwf => by
    have h := denote_sameHead hΓ hΔ hwf; generalize denote _ _ _ _ _ = e at h ⊢
    cases h; rfl
  | _ + 1, _, .store _ _ _, _, _, _, _, _, _, hΓ, hΔ, _, hwf => by
    have h := denote_sameHead hΓ hΔ hwf; generalize denote _ _ _ _ _ = e at h ⊢
    cases h; rfl
  | _ + 1, _, .call _ _ _ _ _, _, _, _, _, _, _, hΓ, hΔ, _, hwf => by
    have h := denote_sameHead hΓ hΔ hwf; generalize denote _ _ _ _ _ = e at h ⊢
    cases h; rfl
  | _ + 1, _, .callTable _ _ _ _ _, _, _, _, _, _, _, hΓ, hΔ, _, hwf => by
    have h := denote_sameHead hΓ hΔ hwf; generalize denote _ _ _ _ _ = e at h ⊢
    cases h; rfl
  | _ + 1, _, .callInd _ _ _ _, _, _, _, _, _, _, hΓ, hΔ, _, hwf => by
    have h := denote_sameHead hΓ hΔ hwf; generalize denote _ _ _ _ _ = e at h ⊢
    cases h; rfl
  | _ + 1, _, .stackalloc _ _ _ _ _, _, _, _, _, _, _, _, _, _, _ => rfl
  | _ + 1, _, .jnz _ _ _, _, _, _, _, _, _, hΓ, hΔ, _, hwf => by
    have h := denote_sameHead hΓ hΔ hwf; generalize denote _ _ _ _ _ = e at h ⊢
    cases h; rfl
  | _ + 1, _, .jump _ _, _, _, _, _, _, _, hΓ, hΔ, _, hwf => by
    have h := denote_sameHead hΓ hΔ hwf; generalize denote _ _ _ _ _ = e at h ⊢
    cases h; rfl
  | _ + 1, _, .ret _, _, _, _, _, _, _, hΓ, hΔ, _, hwf => by
    have h := denote_sameHead hΓ hΔ hwf; generalize denote _ _ _ _ _ = e at h ⊢
    cases h; rfl
  | _ + 1, _, .exit _ _, _, _, _, _, _, _, hΓ, hΔ, _, hwf => by
    have h := denote_sameHead hΓ hΔ hwf; generalize denote _ _ _ _ _ = e at h ⊢
    cases h; rfl
  | _ + 1, _, .hlt, _, _, _, _, _, _, _, _, _, _ => rfl
  | _ + 1, _, .group _ _, _, _, _, _, _, _, _, _, _, _ => rfl

private theorem matArgFlat_eq {rs : List Ty} (outVD outLD : Nat) (mat : List (Nat × Nat)) :
    {t : Ty} → (a : Arg (SVal K) t) →
    {cont_p : List (Nat × K .bool) → Arg K t → Expr K KL rs} →
    {cont_f : Nat → List (Nat × Nat) → Arg K t → TFlat rs} →
    (∀ od mat' a', toTFlat (cont_p mat' a') od outLD = cont_f od mat' a') →
    toTFlat (matArg mat a cont_p) outVD outLD = matArgFlat outVD mat a cont_f
  | _, .imm c, _, _, hcont => hcont outVD mat (.imm c)
  | _, .var (.val x _), _, _, hcont => hcont outVD mat x
  | .bool, .var (.defer d), _, _, hcont => by
    dsimp only [matArg, matArgFlat]
    cases lookupMat (V := K) d.id mat with
    | some lvl => exact hcont outVD mat (.var lvl)
    | none =>
      dsimp only [toTFlat, op2, idxArgs]
      exact congrArg (TFlat.let_ _) (hcont (outVD + 1) ((d.id, outVD) :: mat) (.var outVD))

private theorem matArgsFlat_eq {rs : List Ty} (outVD outLD : Nat) (mat : List (Nat × Nat)) :
    {ts : List Ty} → (as : Tup (Arg (SVal K)) ts) →
    {cont_p : List (Nat × K .bool) → Tup (Arg K) ts → Expr K KL rs} →
    {cont_f : Nat → List (Nat × Nat) → Tup (Arg K) ts → TFlat rs} →
    (∀ od mat' as', toTFlat (cont_p mat' as') od outLD = cont_f od mat' as') →
    toTFlat (matArgs mat as cont_p) outVD outLD = matArgsFlat outVD mat as cont_f
  | [], (), _, _, hcont => hcont outVD mat ()
  | _ :: _, (a, as), _, _, hcont => by
    dsimp only [matArgs, matArgsFlat]
    exact matArgFlat_eq outVD outLD mat a fun od' mat' a' =>
      matArgsFlat_eq od' outLD mat' as fun od'' mat'' as' => hcont od'' mat'' (a', as')

/-! ## `cmpSinkFlat` Simulation Proofs -/

private theorem cmpSinkWithFlat_both :
    (∀ {rs : List Ty} (tf : TFlat rs) {Γ Δ vs ls inD} {_outD : Nat} {inE}
      (mat : List (Nat × Nat)),
      CtxTypes Γ vs → CtxTypes Δ ls → CtxLevels ls → TrieCtxMatch inD inE vs →
      tf.wfCheck Γ Δ = true → ∀ (outD : Nat), SValsIds vs →
      toTFlat (cmpSink inD mat (denote (SVal K) KL tf vs ls)) outD ls.length =
        cmpSinkWithFlat tf inD inE outD mat) ∧
    (∀ {rs : List Ty} {sig : List (List Ty)} (tb : TBlocks rs sig)
      {Γ Δ vs ls inD} {_outD : Nat} {inE} (mat : List (Nat × Nat)),
      CtxTypes Γ vs → CtxTypes Δ ls → CtxLevels ls → TrieCtxMatch inD inE vs →
      tb.wfCheck Γ Δ = true → ∀ (outD : Nat), SValsIds vs →
      toTBlocks (cmpSinkB inD mat (denoteB (SVal K) KL tb vs ls)) outD ls.length =
        cmpSinkBWithFlat tb inD inE outD mat) := by
  refine klSim_mutual ⟨
    @fun _ _ _ _ vs ls inD _ _ mat op k hΓ hΔ hll hm hwf ih outD hIds => by
      obtain ⟨ha, hk⟩ := wf_let hwf
      rcases op with ⟨code, args⟩
      have hlen : inD = vs.length := hm.1
      cases code with
      | cmp co t m h =>
        cases t with
        | bits n =>
          subst h
          rcases args with ⟨a, b, ⟨⟩⟩
          simp only [checkArgs, Bool.and_eq_true] at ha
          dsimp only [denote, denoteArgs]
          rw [denoteArg_eq_some_resolveEnvArg hΓ hm a ha.1,
              denoteArg_eq_some_resolveEnvArg hΓ hm b ha.2.1]
          dsimp only [cmpSink, cmpSinkWithFlat]
          have hdef : shouldDeferCmp inD 16 false (inD + 1)
              (denote (SVal K) KL k
                (pushTup (as := [.bool])
                  ((SVal.val (.imm default) inD : SVal K .bool), ()) vs) ls) =
            shouldDeferCmpFlat inD 16 false (inD + 1) k := by
            have hIds' : SValsIds (pushTup (dummySVals [.bool] inD) vs) := by
              rw [hlen]; exact hIds.dummySVals [.bool]
            have h1 := shouldDeferCmpFlat_eq 16 k inD false (CtxTypes.push _ hΓ) hΔ hIds' hk
            dsimp only [dummySVals] at h1
            rw [pushTup_length] at h1
            have hlen1 : vs.length + ([Ty.bool] : List Ty).length = inD + 1 := by
              rw [← hlen, List.length_singleton]
            rw [hlen1] at h1; exact h1
          rw [hdef]
          cases shouldDeferCmpFlat inD 16 false (inD + 1) k with
          | true =>
            exact ih (outD' := 0) mat (CtxTypes.push _ hΓ) (trieCtxMatch_singleton hm _ _) hk outD
              (hIds.cons _ hlen)
          | false =>
            dsimp only [toTFlat, op2, idxArgs]
            exact congrArg (TFlat.let_ _)
              (ih (outD' := 0) mat (CtxTypes.push _ hΓ) (trieCtxMatch_singleton hm _ _) hk
                (outD + 1) (hIds.cons _ hlen))
        | bool | float _ | pair _ _ =>
          dsimp only [denote]
          rw [denoteArgs_eq_some_resolveEnvArgs hΓ hm args ha]
          dsimp only [cmpSink, cmpSinkWithFlat]
          exact matArgsFlat_eq _ _ mat _ fun od' mat' margs => by
            dsimp only [toTFlat]
            refine congrArg (TFlat.let_ ⟨.cmp co _ m h, idxArgs od' margs⟩) ?_
            have hm' := trieCtxMatch_insertTupEnv hm (freshSVals [m] (Tup.levels [m] od') inD)
            have hlen1 : ([m] : List Ty).length = 1 := rfl
            rw [hlen1] at hm'
            exact ih (outD' := 0) mat' (ctxTypes_pushTup_rev _ hΓ) hm' hk (od' + 1)
              (by rw [hlen]; exact hIds.freshSVals (Tup.levels [m] od'))
      | _ =>
        dsimp only [denote]
        rw [denoteArgs_eq_some_resolveEnvArgs hΓ hm args ha]
        dsimp only [cmpSink, cmpSinkWithFlat]
        exact matArgsFlat_eq _ _ mat _ fun od' mat' margs => by
          dsimp only [toTFlat]
          refine congrArg (TFlat.let_ ⟨_, idxArgs od' margs⟩) ?_
          exact ih (outD' := 0) mat' (ctxTypes_pushTup_rev _ hΓ)
            (trieCtxMatch_insertTupEnv hm (freshSVals _ (Tup.levels _ od') inD)) hk
            _ (by rw [hlen]; exact hIds.freshSVals (Tup.levels _ od')),
    @fun _ _ _ vs _ inD _ _ mat sym k hΓ _ _ hm hwf ih outD hIds => by
      have hk := wf_roAddr hwf
      have hlen : inD = vs.length := hm.1
      dsimp only [denote, cmpSink, cmpSinkWithFlat, toTFlat]
      exact congrArg (TFlat.roAddr sym)
        (ih (outD' := 0) mat (.cons hΓ) (trieCtxMatch_singleton hm i64 _) hk (outD + 1)
          (hIds.cons _ hlen)),
    @fun _ _ _ vs _ inD _ _ mat sym k hΓ _ _ hm hwf ih outD hIds => by
      have hk := wf_fnAddr hwf
      have hlen : inD = vs.length := hm.1
      dsimp only [denote, cmpSink, cmpSinkWithFlat, toTFlat]
      exact congrArg (TFlat.fnAddr sym)
        (ih (outD' := 0) mat (.cons hΓ) (trieCtxMatch_singleton hm i64 _) hk (outD + 1)
          (hIds.cons _ hlen)),
    @fun _ _ _ vs _ inD _ _ mat t a k hΓ _ _ hm hwf ih outD hIds => by
      obtain ⟨ha, hk⟩ := wf_load hwf
      have hlen : inD = vs.length := hm.1
      dsimp only [denote]; rw [denoteArg_eq_some_resolveEnvArg hΓ hm a ha]
      dsimp only [cmpSink, cmpSinkWithFlat]
      exact matArgFlat_eq _ _ mat _ fun od' mat' _ => by
        dsimp only [toTFlat]
        exact congrArg (TFlat.load t _)
          (ih (outD' := 0) mat' (.cons hΓ) (trieCtxMatch_singleton hm t _) hk (od' + 1)
            (hIds.cons _ hlen)),
    fun mat v a k hΓ _ _ hm hwf ih outD hIds => by
      obtain ⟨hv, ha, hk⟩ := wf_store hwf
      dsimp only [denote]
      rw [denoteArg_eq_some_resolveEnvArg hΓ hm v hv, denoteArg_eq_some_resolveEnvArg hΓ hm a ha]
      dsimp only [cmpSink, cmpSinkWithFlat]
      exact matArgFlat_eq _ _ mat _ fun od₁ mat₁ _ =>
        matArgFlat_eq od₁ _ mat₁ _ fun od₂ mat₂ _ => by
          dsimp only [toTFlat]
          exact congrArg (TFlat.store _ _) (ih (outD' := 0) mat₂ hΓ hm hk od₂ hIds),
    @fun _ _ _ _ vs _ inD _ _ hint mat f bs args k hΓ _ _ hm hwf ih outD hIds => by
      obtain ⟨ha, hk⟩ := wf_call hwf
      have hlen : inD = vs.length := hm.1
      dsimp only [denote]; rw [denoteArgs_eq_some_resolveEnvArgs hΓ hm args ha]
      dsimp only [cmpSink, cmpSinkWithFlat]
      exact matArgsFlat_eq _ _ mat _ fun od' mat' margs => by
        dsimp only [toTFlat]
        exact congrArg (TFlat.call f bs (idxArgs od' margs) · hint)
          (ih (outD' := 0) mat' (ctxTypes_pushTup_rev _ hΓ)
            (trieCtxMatch_insertTupEnv hm (freshSVals bs (Tup.levels bs od') inD)) hk
            (od' + bs.length) (by rw [hlen]; exact hIds.freshSVals (Tup.levels bs od'))),
    @fun _ _ _ _ vs _ inD _ _ mat tbl bs idx args k hΓ _ _ hm hwf ih outD hIds => by
      obtain ⟨hi, ha, hk⟩ := wf_callTable hwf
      have hlen : inD = vs.length := hm.1
      dsimp only [denote]
      rw [denoteArg_eq_some_resolveEnvArg hΓ hm idx hi,
          denoteArgs_eq_some_resolveEnvArgs hΓ hm args ha]
      dsimp only [cmpSink, cmpSinkWithFlat]
      exact matArgFlat_eq _ _ mat _ fun od₁ mat₁ midx =>
        matArgsFlat_eq od₁ _ mat₁ _ fun od₂ mat₂ margs => by
          dsimp only [toTFlat]
          exact congrArg (TFlat.callTable tbl bs (idxArg od₂ midx) (idxArgs od₂ margs))
            (ih (outD' := 0) mat₂ (ctxTypes_pushTup_rev _ hΓ)
              (trieCtxMatch_insertTupEnv hm (freshSVals bs (Tup.levels bs od₂) inD)) hk
              (od₂ + bs.length) (by rw [hlen]; exact hIds.freshSVals (Tup.levels bs od₂))),
    @fun _ _ _ _ vs _ inD _ _ mat fn bs args k hΓ _ _ hm hwf ih outD hIds => by
      obtain ⟨hf, ha, hk⟩ := wf_callInd hwf
      have hlen : inD = vs.length := hm.1
      dsimp only [denote]
      rw [denoteArg_eq_some_resolveEnvArg hΓ hm fn hf,
          denoteArgs_eq_some_resolveEnvArgs hΓ hm args ha]
      dsimp only [cmpSink, cmpSinkWithFlat]
      exact matArgFlat_eq _ _ mat _ fun od₁ mat₁ mfn =>
        matArgsFlat_eq od₁ _ mat₁ _ fun od₂ mat₂ margs => by
          dsimp only [toTFlat]
          exact congrArg (TFlat.callInd (idxArg od₂ mfn) bs (idxArgs od₂ margs))
            (ih (outD' := 0) mat₂ (ctxTypes_pushTup_rev _ hΓ)
              (trieCtxMatch_insertTupEnv hm (freshSVals bs (Tup.levels bs od₂) inD)) hk
              (od₂ + bs.length) (by rw [hlen]; exact hIds.freshSVals (Tup.levels bs od₂))),
    @fun _ _ _ vs _ inD _ _ mat size align ts body k hΓ _ _ hm hwf ihb ihk outD hIds => by
      obtain ⟨hb, hk⟩ := wf_stackalloc hwf
      have hlen : inD = vs.length := hm.1
      dsimp only [denote, cmpSink, cmpSinkWithFlat, toTFlat]
      have hcl : CtxLevels ([⟨ts, (0 : KL ts)⟩] : List ((ts : List Ty) × KL ts)) :=
        CtxLevels.nil.cons ts
      exact congr
        (congrArg (TFlat.stackalloc size align ts)
          (ihb (ls' := [⟨ts, 0⟩]) (outD' := 0) mat (.cons hΓ) (.cons .nil) hcl
            (trieCtxMatch_singleton hm i64 _) hb (outD + 1)
            (hIds.cons _ hlen)))
        (ihk (outD' := 0) mat (ctxTypes_pushTup_rev _ hΓ)
          (trieCtxMatch_insertTupEnv hm (freshSVals ts (Tup.levels ts outD) inD)) hk
          (outD + ts.length) (by rw [hlen]; exact hIds.freshSVals (Tup.levels ts outD))),
    fun mat c t e hΓ _ _ hm hwf iht ihe outD hIds => by
      obtain ⟨hc, ht, he⟩ := wf_jnz hwf
      dsimp only [denote]; rw [denoteArg_eq_some_resolveEnvArg hΓ hm c hc]
      dsimp only [cmpSink, cmpSinkWithFlat]
      exact matArgFlat_eq _ _ mat _ fun od' mat' _ => by
        dsimp only [toTFlat]
        rw [iht mat' ht od' hIds, ihe mat' he od' hIds],
    fun mat j args hΓ hΔ hll hm hwf outD _ => by
      obtain ⟨hj, ha⟩ := wf_jump hwf
      obtain ⟨lvl, hlk, hidx⟩ := lookupL_jump_eq hΔ hll hj
      dsimp only [denote]; rw [hlk, denoteArgs_eq_some_resolveEnvArgs hΓ hm args ha]
      dsimp only [cmpSink, cmpSinkWithFlat]
      exact matArgsFlat_eq _ _ mat _ fun od' _ _ => by
        dsimp only [toTFlat, idxLabel]
        rw [hidx],
    fun mat vs' hΓ _ _ hm hwf outD _ => by
      dsimp only [denote]; rw [denoteArgs_eq_some_resolveEnvArgs hΓ hm vs' hwf]
      dsimp only [cmpSink, cmpSinkWithFlat]
      exact matArgsFlat_eq _ _ mat _ fun _ _ _ => rfl,
    fun mat f args hΓ _ _ hm hwf outD _ => by
      dsimp only [denote]; rw [denoteArgs_eq_some_resolveEnvArgs hΓ hm args hwf]
      dsimp only [cmpSink, cmpSinkWithFlat]
      exact matArgsFlat_eq _ _ mat _ fun _ _ _ => rfl,
    fun _ _ _ _ _ _ _ _ => rfl,
    fun mat bodies k _ hΔ hll _ hwf ihB ihK outD hIds => by
      obtain ⟨hb, hk⟩ := wf_group hwf
      dsimp only [denote, cmpSink, cmpSinkWithFlat, toTFlat]
      have hb' := ihB mat (CtxTypes.push _ hΔ) hll.pushTup hb outD hIds
      have hk' := ihK mat (CtxTypes.push _ hΔ) hll.pushTup hk outD hIds
      rw [pushTup_length] at hb' hk'
      rw [hb', hk'],
    fun _ _ _ _ _ _ _ _ => rfl,
    @fun _ ts _ _ _ vs _ inD _ _ mat b bs hΓ _ _ hm hwf ihb ihbs outD hIds => by
      obtain ⟨hb, hbs⟩ := wf_cons hwf
      have hlen : inD = vs.length := hm.1
      dsimp only [denoteB, cmpSinkB, cmpSinkBWithFlat, toTBlocks]
      rw [ihb (outD' := 0) mat (ctxTypes_pushTup_rev _ hΓ)
          (trieCtxMatch_insertTupEnv hm (freshSVals ts (Tup.levels ts outD) inD)) hb
          (outD + ts.length) (by rw [hlen]; exact hIds.freshSVals (Tup.levels ts outD)),
        ihbs mat hbs outD hIds]⟩

private theorem tupFreshWith_eq_freshSVals :
    {ts : List Ty} → (xs : Tup K ts) → (k : Nat) →
    tupFreshWith (W := SVal K) (fun x next => .val (.var x) next) ts xs k = freshSVals ts xs k
  | [], (), _ => rfl
  | _ :: _, (_, xs), k => by
    dsimp only [tupFreshWith, freshSVals]
    rw [tupFreshWith_eq_freshSVals xs (k + 1)]

private theorem cmpSinkFlat_eq {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    cmpSinkFlat as tf = reifyFunc (Func.cmpSink (denoteFunc (as := as) tf)) := by
  have hm := trieCtxMatch_initEnv (W := SVal K) (fun x next => .val (.var x) next) as
  rw [tupFreshWith_eq_freshSVals] at hm
  have hIds : SValsIds (pushTup (freshSVals as (Tup.levels as 0) 0) []) :=
    SValsIds.freshSVals (Tup.levels as 0) SValsIds.nil
  have h := cmpSinkWithFlat_both.1 tf [] (CtxTypes.push _ .nil) .nil CtxLevels.nil hm hwf
    (_outD := 0) as.length hIds
  dsimp only [cmpSinkFlat, Func.cmpSink, reifyFunc, denoteFunc] at h ⊢
  exact h.symm

private theorem ifOptCoreFlat_eq (bitsOnly : Bool) {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    ifOptCoreFlat bitsOnly as tf =
      reifyFunc (Func.ifOptCore bitsOnly (denoteFunc (as := as) tf)) := by
  have hm := trieCtxMatch_initEnv (W := IVal K) (fun x next => (.var x, .var next)) as
  have h := (ifOptWithFlat_both bitsOnly).1 tf 0 (CtxTypes.push _ .nil) .nil hm
    TrieCtxMatch.empty hwf (outVD := as.length) (outLD := 0)
  dsimp only [ifOptCoreFlat, Func.ifOptCore, reifyFunc, denoteFunc] at h ⊢
  exact h.symm

public section

theorem ifOptFlat_eq (bitsOnly : Bool) {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    ifOptFlat bitsOnly as tf =
      reifyFunc (Func.ifOptWith bitsOnly (denoteFunc (as := as) tf)) := by
  cases bitsOnly
  · exact ifOptCoreFlat_eq false tf hwf
  · dsimp only [ifOptFlat, Func.ifOptWith]
    let tf1 := ifOptCoreFlat true as tf
    have hwf1 : tf1.wfCheck (pushTypes as []) [] = true :=
      wfCheck_of_flat_eq (Func.ifOptCore_wf true) tf hwf (ifOptCoreFlat_eq true tf hwf)
    have hden1 : denoteFunc (as := as) tf1 = Func.ifOptCore true (denoteFunc (as := as) tf) :=
      denoteFunc_of_flat_eq (Func.ifOptCore_wf true) tf hwf (ifOptCoreFlat_eq true tf hwf)
    let tf2 := ifOptCoreFlat true as tf1
    have hwf2 : tf2.wfCheck (pushTypes as []) [] = true :=
      wfCheck_of_flat_eq (Func.ifOptCore_wf true) tf1 hwf1 (ifOptCoreFlat_eq true tf1 hwf1)
    have hden2 : denoteFunc (as := as) tf2 = Func.ifOptCore true (denoteFunc (as := as) tf1) :=
      denoteFunc_of_flat_eq (Func.ifOptCore_wf true) tf1 hwf1 (ifOptCoreFlat_eq true tf1 hwf1)
    let tf3 := ifOptCoreFlat true as tf2
    have hwf3 : tf3.wfCheck (pushTypes as []) [] = true :=
      wfCheck_of_flat_eq (Func.ifOptCore_wf true) tf2 hwf2 (ifOptCoreFlat_eq true tf2 hwf2)
    have hden3 : denoteFunc (as := as) tf3 = Func.ifOptCore true (denoteFunc (as := as) tf2) :=
      denoteFunc_of_flat_eq (Func.ifOptCore_wf true) tf2 hwf2 (ifOptCoreFlat_eq true tf2 hwf2)
    rw [cmpSinkFlat_eq tf3 hwf3, hden3, hden2, hden1]
    simp only [↓reduceIte]

theorem ifOptFlat_false_eq {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    ifOptFlat false as tf = reifyFunc (Func.ifOpt (denoteFunc (as := as) tf)) :=
  ifOptFlat_eq false tf hwf

theorem ifOptFlat_true_eq {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    ifOptFlat true as tf = reifyFunc (Func.ifOptBits (denoteFunc (as := as) tf)) :=
  ifOptFlat_eq true tf hwf

flat_pass_corollaries_pre_fn bitsOnly : Bool,
  ifOptFlat, Func.ifOptWith, Func.ifOptWith_wf,
  ifOptFlat_eq, denoteFunc_ifOptFlat, ifOptFlat_wfCheck,
  ifOptFlatFn, ifOptFlatFn_toFn, ifOptFlatFn_wfCheck

theorem denoteFunc_ifOptFlat_false {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    denoteFunc (as := as) (ifOptFlat false as tf) = Func.ifOpt (denoteFunc (as := as) tf) :=
  denoteFunc_ifOptFlat false tf hwf

theorem denoteFunc_ifOptFlat_true {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    denoteFunc (as := as) (ifOptFlat true as tf) = Func.ifOptBits (denoteFunc (as := as) tf) :=
  denoteFunc_ifOptFlat true tf hwf

end

end IfOptProofs

end OptFlatCfg
end LeanQbe.T
