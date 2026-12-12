module

public import LeanQbe.T.ZeroPeelAffine
public import LeanQbe.T.ZeroPeel
public import LeanQbe.T.Module
public import LeanQbe.T.Wf
public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.GroupLfpLemmas
public import LeanQbe.T.WPLemmas
public import LeanQbe.T.PassFlatKit
public import LeanQbe.T.ZeroPeelLemmas1
public import LeanQbe.T.ZeroPeelLemmas2
public import LeanQbe.T.ZeroPeelLemmas3
public import Kraken.Mem
import LeanQbe.T.OptUtilLemmas
import LeanQbe.T.OpsLemmas

/-!
# Soundness Helpers for `LeanQbe.T.ZeroPeelAffine` (Part 1: Syntactic WF & `CallsOk`)
-/

set_option autoImplicit false

namespace LeanQbe.T
open Std Std.ExtHashMap
namespace ZeroPeelAffine
open PassFlatKit (pushTup_singleton)

local macro "peel_w64" w:ident : tactic =>
  `(tactic|
    rcases ($w) with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _)

/-! ## Section 1: Syntactic Well-Scopedness (`widenAffine_wf`) & `CallsOk` -/

@[expose] public def SymAffOuterOk (GOuter : List Ty) : SymAff → Prop
  | .loopI | .loopZext64 | .const64 _ | .const32 _ | .other => True
  | .aff32 _ varIdx0? _ => varIdx0?.all (fun idx0 => checkArg GOuter i32 (.var idx0)) = true
  | .outer64 idx0 => checkArg GOuter i64 (.var idx0) = true
  | .outer32 idx0 => checkArg GOuter i32 (.var idx0) = true
  | .add64 a b => SymAffOuterOk GOuter a ∧ SymAffOuterOk GOuter b
  | .shlConst64 a _ => SymAffOuterOk GOuter a
  | .cmpU64 _ bnd => checkArg GOuter i64 bnd = true
  | .cmpU32 _ bnd => checkArg GOuter i32 bnd = true

@[expose] public def SymAffEnvWf (GOuter GLocal : List Ty) (env : Array SymAff) : Prop :=
  env.size = GLocal.length ∧ ∀ s ∈ env.toList, SymAffOuterOk GOuter s

public theorem symToOuterArg64_wf {GOuter : List Ty} {s : SymAff} {a : Arg K i64}
    (hs : SymAffOuterOk GOuter s) (hm : symToOuterArg64 s = some a) :
    checkArg GOuter i64 a = true := by
  cases s <;> dsimp only [symToOuterArg64] at hm <;> cases hm <;> first | exact hs | rfl

public theorem symToOuterArg32_wf {GOuter : List Ty} {s : SymAff} {a : Arg K i32}
    (hs : SymAffOuterOk GOuter s) (hm : symToOuterArg32 s = some a) :
    checkArg GOuter i32 a = true := by
  cases s <;> dsimp only [symToOuterArg32] at hm <;> cases hm <;> first | exact hs | rfl

public theorem asAff32_wf {GOuter : List Ty} {is32 : Bool} {s : SymAff}
    {k : BitVec 32} {v? : Option Nat} {c : BitVec 32}
    (hs : SymAffOuterOk GOuter s) (hm : asAff32 is32 s = some (k, v?, c)) :
    v?.all (fun idx0 => checkArg GOuter i32 (.var idx0)) = true := by
  cases s with
  | loopI =>
    dsimp only [asAff32] at hm
    cases is32
    · cases hm
    · injection hm with hm
      rcases Prod.mk.inj hm with ⟨_, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, _⟩; rfl
  | aff32 _ _ _ =>
    dsimp only [asAff32] at hm; cases hm; exact hs
  | outer32 idx0 =>
    dsimp only [asAff32] at hm; cases hm; exact hs
  | const32 _ =>
    dsimp only [asAff32] at hm; cases hm; rfl
  | _ => dsimp only [asAff32] at hm; cases hm

public theorem matchOffLoop_wf {GOuter : List Ty} {is32 : Bool} {s : SymAff}
    {off? : Option (Arg K i64)} (hs : SymAffOuterOk GOuter s)
    (hm : matchOffLoop is32 s = some off?) :
    off?.all (checkArg GOuter i64) = true := by
  cases s with
  | add64 a b =>
    dsimp only [SymAffOuterOk] at hs; dsimp only [matchOffLoop] at hm
    by_cases ha : isLoopIdx64 is32 a = true
    · rw [ite_eq_left ha] at hm
      rcases Option.map_eq_some_iff.mp hm with ⟨arg, harg, rfl⟩
      rw [Option.all_some]; exact symToOuterArg64_wf hs.2 harg
    · rw [ite_eq_right ha] at hm
      by_cases hb : isLoopIdx64 is32 b = true
      · rw [ite_eq_left hb] at hm
        rcases Option.map_eq_some_iff.mp hm with ⟨arg, harg, rfl⟩
        rw [Option.all_some]; exact symToOuterArg64_wf hs.1 harg
      · rw [ite_eq_right hb] at hm; cases hm
  | loopI | loopZext64 =>
    dsimp only [matchOffLoop] at hm
    cases is32 <;> dsimp only [isLoopIdx64] at hm <;> cases hm; rfl
  | _ => cases hm

public theorem matchAddrU32_wf {GOuter : List Ty} {is32 : Bool} {s : SymAff}
    {res : Arg K i64 × Option (Arg K i64)} (hs : SymAffOuterOk GOuter s)
    (hm : matchAddrU32 is32 s = some res) :
    checkArg GOuter i64 res.1 = true ∧ res.2.all (checkArg GOuter i64) = true := by
  cases s with
  | add64 x y =>
    dsimp only [SymAffOuterOk] at hs; dsimp only [matchAddrU32] at hm
    let chk (p idx : SymAff) : Option (Arg K i64 × Option (Arg K i64)) :=
      match symToOuterArg64 p, idx with
      | some base, .shlConst64 inner 2 => Option.map (base, ·) (matchOffLoop is32 inner)
      | _, _ => none
    have check_wf : ∀ p idx : SymAff, SymAffOuterOk GOuter p → SymAffOuterOk GOuter idx →
        chk p idx = some res →
        checkArg GOuter i64 res.1 = true ∧ res.2.all (checkArg GOuter i64) = true := by
      intro p idx hp hidx hc; dsimp only [chk] at hc
      cases hso : symToOuterArg64 p with
      | none => rw [hso] at hc; cases hc
      | some base =>
        rw [hso] at hc
        cases idx with
        | shlConst64 inner sh =>
          cases sh with
          | zero => cases hc
          | succ sh1 =>
            cases sh1 with
            | zero => cases hc
            | succ sh2 =>
              cases sh2 with
              | zero =>
                rcases Option.map_eq_some_iff.mp hc with ⟨off?, hoff, rfl⟩
                exact ⟨symToOuterArg64_wf hp hso, @matchOffLoop_wf GOuter is32 inner off? hidx hoff⟩
              | succ _ => cases hc
        | _ => cases hc
    change (match chk x y with | some r => some r | none => chk y x) = some res at hm
    cases hxy : chk x y with
    | some r => rw [hxy] at hm; cases hm; exact check_wf x y hs.1 hs.2 hxy
    | none => rw [hxy] at hm; exact check_wf y x hs.2 hs.1 hm
  | _ => dsimp only [matchAddrU32] at hm; cases hm

public theorem argToSymAff_var (is32 : Bool) (env : Array SymAff) {t : Ty} (idx : K t) :
    argToSymAff is32 env (.var idx) =
      if idx < env.size then env[env.size - 1 - idx]!
      else if idx == env.size then
        if (is32 && t == i32) || (!is32 && t == i64) then .loopI else .other
      else if t == i64 then .outer64 (idx - (env.size + 1))
      else if t == i32 then .outer32 (idx - (env.size + 1))
      else .other := by
  cases t with
  | bool | float _ | pair _ _ => rfl
  | bits w => peel_w64 w <;> rfl

public theorem argToSymAff_wf {GOuter GLocal : List Ty} {is32 : Bool} {env : Array SymAff}
    (hwf : SymAffEnvWf GOuter GLocal env) {t : Ty} {a : Arg K t}
    (ha : checkArg (GLocal ++ affIvTy is32 :: GOuter) t a = true) :
    SymAffOuterOk GOuter (argToSymAff is32 env a) := by
  cases a with
  | imm _ =>
    cases t with
    | bool | float _ | pair _ _ => trivial
    | bits w => peel_w64 w <;> trivial
  | var idx =>
    rw [argToSymAff_var]; dsimp only [K] at idx ha
    by_cases hlt : idx < env.size
    · rw [ite_eq_left hlt]
      have hidx : env.size - 1 - idx < env.size := by omega
      rw [getElem!_pos env (env.size - 1 - idx) hidx]
      exact hwf.2 _ (Array.getElem_mem_toList hidx)
    · rw [ite_eq_right hlt]
      by_cases heq : (idx == env.size) = true
      · rw [ite_eq_left heq]
        cases (is32 && t == i32) || (!is32 && t == i64) <;> exact trivial
      · rw [ite_eq_right heq]
        have hlen := hwf.1; simp only [beq_iff_eq] at heq
        have hge' : GLocal.length ≤ idx := by omega
        have hDrop := ZeroPeel.listGet?_append_drop GLocal (affIvTy is32 :: GOuter) idx hge'
        rw [show idx - GLocal.length = (idx - (GLocal.length + 1)) + 1 by omega] at hDrop
        by_cases ht64 : (t == i64) = true
        · rw [ite_eq_left ht64]; rw [beq_iff_eq] at ht64; subst ht64
          dsimp only [checkArg] at ha; rw [hDrop, ZeroPeel.listGet?_cons_succ_eq] at ha
          dsimp only [SymAffOuterOk, checkArg]
          rw [show idx - (env.size + 1) = idx - (GLocal.length + 1) by omega]; exact ha
        · rw [ite_eq_right ht64]
          by_cases ht32 : (t == i32) = true
          · rw [ite_eq_left ht32]; rw [beq_iff_eq] at ht32; subst ht32
            dsimp only [checkArg] at ha; rw [hDrop, ZeroPeel.listGet?_cons_succ_eq] at ha
            dsimp only [SymAffOuterOk, checkArg]
            rw [show idx - (env.size + 1) = idx - (GLocal.length + 1) by omega]; exact ha
          · rw [ite_eq_right ht32]; exact trivial

private theorem symAffEnvWf_push {GOuter GLocal : List Ty} {env : Array SymAff}
    (hwf : SymAffEnvWf GOuter GLocal env) (ts : List Ty) (sy : List SymAff)
    (hlen : sy.length = ts.length) (hok : ∀ s ∈ sy, SymAffOuterOk GOuter s) :
    SymAffEnvWf GOuter (pushTypes ts GLocal) (env ++ sy.toArray) := by
  refine ⟨by rw [Array.size_append, hwf.1, List.size_toArray, hlen, ZeroPeel.pushTypes_length,
    Nat.add_comm], fun s hs => ?_⟩
  rw [Array.toList_append, List.toList_toArray, List.mem_append] at hs
  exact hs.elim (hwf.2 s) (hok s)

private theorem evalSymAff_len (is32 : Bool) (env : Array SymAff) {ts : List Ty}
    (op : Op K ts) : (evalSymAff is32 env op).length = ts.length := by
  dsimp only [evalSymAff]
  cases evalSymAff1 is32 env op <;> cases ts with
  | nil => rfl
  | cons _ ts' => cases ts' <;> simp only [List.length_map] <;> rfl

private theorem symAffOuterOk_cmpU64 {GOuter : List Ty} (isLt : Bool) {s : SymAff}
    (hs : SymAffOuterOk GOuter s) :
    SymAffOuterOk GOuter
      ((Option.map (SymAff.cmpU64 isLt) (symToOuterArg64 s)).getD .other) := by
  cases hso : symToOuterArg64 s with
  | none => exact trivial
  | some _ => exact symToOuterArg64_wf hs hso

private theorem symAffOuterOk_cmpU32 {GOuter : List Ty} (isLt : Bool) {s : SymAff}
    (hs : SymAffOuterOk GOuter s) :
    SymAffOuterOk GOuter
      ((Option.map (SymAff.cmpU32 isLt) (symToOuterArg32 s)).getD .other) := by
  cases hso : symToOuterArg32 s with
  | none => exact trivial
  | some _ => exact symToOuterArg32_wf hs hso

private theorem evalSymAff1_wf {GOuter GLocal : List Ty} {is32 : Bool} {env : Array SymAff}
    (hwf : SymAffEnvWf GOuter GLocal env) {ts : List Ty} {op : Op K ts} {s : SymAff}
    (hargs : checkArgs (GLocal ++ affIvTy is32 :: GOuter) op.args = true)
    (h1 : evalSymAff1 is32 env op = some s) : SymAffOuterOk GOuter s := by
  rcases op with ⟨code, args⟩
  cases code with
  | copy t =>
    dsimp only [evalSymAff1] at h1
    by_cases ht64 : t = i64
    · subst ht64; rw [dite_eq_left rfl] at h1
      dsimp only [checkArgs] at hargs; rw [Bool.and_true] at hargs
      cases h1; exact argToSymAff_wf hwf hargs
    · rw [dite_eq_right ht64] at h1
      by_cases ht32 : t = i32
      · subst ht32; rw [dite_eq_left rfl] at h1
        dsimp only [checkArgs] at hargs; rw [Bool.and_true] at hargs
        cases h1; exact argToSymAff_wf hwf hargs
      · rw [dite_eq_right ht32] at h1; cases h1
  | zext m n =>
    dsimp only [evalSymAff1] at h1
    by_cases hm32 : m = 32
    · subst hm32; rw [dite_eq_left rfl] at h1
      by_cases hn64 : (n == 64) = true
      · rw [ite_eq_left hn64] at h1
        cases hsa : argToSymAff is32 env args.1 with
        | loopI => cases is32 <;> rw [hsa] at h1 <;> cases h1; exact trivial
        | _ => rw [hsa] at h1; cases h1
      · rw [ite_eq_right hn64] at h1; cases h1
    · rw [dite_eq_right hm32] at h1; cases h1
  | trunc m n =>
    dsimp only [evalSymAff1] at h1
    by_cases hm64 : m = 64
    · subst hm64; rw [dite_eq_left rfl] at h1
      by_cases hn32 : (n == 32) = true
      · rw [ite_eq_left hn32] at h1
        cases is32
        · have hNot : (!false) = true := rfl
          rw [ite_eq_left hNot] at h1
          cases hsa : argToSymAff false env args.1 with
          | loopI | const64 _ => rw [hsa] at h1; cases h1; first | exact trivial | rfl
          | add64 sa sb =>
            rw [hsa] at h1
            cases sa <;> cases sb <;> cases h1 <;> rfl
          | _ => rw [hsa] at h1; cases h1
        · cases h1
      · rw [ite_eq_right hn32] at h1; cases h1
    · rw [dite_eq_right hm64] at h1; cases h1
  | add t =>
    dsimp only [evalSymAff1] at h1
    by_cases ht64 : t = i64
    · subst ht64; rw [dite_eq_left rfl] at h1; rcases args with ⟨a, b, ⟨⟩⟩
      rw [ZeroPeel.checkArgs_pair_eq, Bool.and_eq_true] at hargs
      cases h1; exact ⟨argToSymAff_wf hwf hargs.1, argToSymAff_wf hwf hargs.2⟩
    · rw [dite_eq_right ht64] at h1
      by_cases ht32 : t = i32
      · subst ht32; rw [dite_eq_left rfl] at h1; rcases args with ⟨a, b, ⟨⟩⟩
        rw [ZeroPeel.checkArgs_pair_eq, Bool.and_eq_true] at hargs
        have hsa := argToSymAff_wf hwf hargs.1
        have hsb := argToSymAff_wf hwf hargs.2
        cases h2a : asAff32 is32 (argToSymAff is32 env a) with
        | none => rw [h2a] at h1; cases h1
        | some p1 =>
          rcases p1 with ⟨k1, v1?, c1⟩
          cases h2b : asAff32 is32 (argToSymAff is32 env b) with
          | none => cases v1? <;> rw [h2a, h2b] at h1 <;> cases h1
          | some p2 =>
            rcases p2 with ⟨k2, v2?, c2⟩; rw [h2a, h2b] at h1
            cases v1? with
            | none => cases h1; exact asAff32_wf hsb h2b
            | some idx1 =>
              cases v2? with
              | none => cases h1; exact asAff32_wf hsa h2a
              | some _ => cases h1
      · rw [dite_eq_right ht32] at h1; cases h1
  | sub t =>
    dsimp only [evalSymAff1] at h1
    by_cases ht32 : t = i32
    · subst ht32; rw [dite_eq_left rfl] at h1; rcases args with ⟨a, b, ⟨⟩⟩
      rw [ZeroPeel.checkArgs_pair_eq, Bool.and_eq_true] at hargs
      have hsa := argToSymAff_wf hwf hargs.1
      cases h2a : asAff32 is32 (argToSymAff is32 env a) with
      | none => rw [h2a] at h1; cases h1
      | some p1 =>
        rcases p1 with ⟨k1, v1?, c1⟩
        cases h2b : asAff32 is32 (argToSymAff is32 env b) with
        | none => rw [h2a, h2b] at h1; cases h1
        | some p2 =>
          rcases p2 with ⟨k2, v2?, c2⟩; rw [h2a, h2b] at h1
          cases v2? with
          | none => cases h1; exact asAff32_wf hsa h2a
          | some _ => cases h1
    · rw [dite_eq_right ht32] at h1; cases h1
  | mul t =>
    dsimp only [evalSymAff1] at h1
    by_cases ht32 : t = i32
    · subst ht32; rw [dite_eq_left rfl] at h1; rcases args with ⟨a, b, ⟨⟩⟩
      cases h2a : asAff32 is32 (argToSymAff is32 env a) with
      | none => rw [h2a] at h1; cases h1
      | some p1 =>
        rcases p1 with ⟨k1, v1?, c1⟩; rw [h2a] at h1
        cases v1? with
        | some _ => cases h1
        | none =>
          cases h2b : asAff32 is32 (argToSymAff is32 env b) with
          | none => rw [h2b] at h1; rcases k1 with ⟨⟨_ | _, _⟩⟩ <;> cases h1
          | some p2 =>
            rcases p2 with ⟨k2, v2?, c2⟩; rw [h2b] at h1
            rcases k1 with ⟨⟨_ | _, _⟩⟩ <;> rcases k2 with ⟨⟨_ | _, _⟩⟩ <;>
              cases v2? <;> cases h1 <;> rfl
    · rw [dite_eq_right ht32] at h1; cases h1
  | shl t =>
    dsimp only [evalSymAff1] at h1
    by_cases ht64 : t = i64
    · subst ht64; rw [dite_eq_left rfl] at h1; rcases args with ⟨a, b, ⟨⟩⟩
      rw [ZeroPeel.checkArgs_pair_eq, Bool.and_eq_true] at hargs
      cases hsb : argToSymAff is32 env b <;> rw [hsb] at h1 <;> dsimp only at h1 <;> cases h1 <;>
        first | exact trivial | exact argToSymAff_wf hwf hargs.1
    · rw [dite_eq_right ht64] at h1
      by_cases ht32 : t = i32
      · subst ht32; rw [dite_eq_left rfl] at h1; rcases args with ⟨a, b, ⟨⟩⟩
        cases h2a : asAff32 is32 (argToSymAff is32 env a) with
        | none => rw [h2a] at h1; cases h1
        | some p1 =>
          rcases p1 with ⟨k1, v1?, c1⟩; rw [h2a] at h1
          cases v1? with
          | some _ => cases h1
          | none =>
            cases hsb : argToSymAff is32 env b <;> rw [hsb] at h1 <;> cases h1; rfl
      · rw [dite_eq_right ht32] at h1; cases h1
  | cmp o t _ _ =>
    dsimp only [evalSymAff1] at h1
    by_cases ht64 : t = i64
    · subst ht64; rw [dite_eq_left rfl] at h1; rcases args with ⟨a, b, ⟨⟩⟩
      rw [ZeroPeel.checkArgs_pair_eq, Bool.and_eq_true] at hargs
      have hsa := argToSymAff_wf hwf hargs.1; have hsb := argToSymAff_wf hwf hargs.2
      cases is32
      · dsimp only at h1; cases h1
        cases o <;>
          first
          | exact trivial
          | (cases argToSymAff false env a <;>
              first | exact trivial | exact symAffOuterOk_cmpU64 _ hsb)
          | (cases argToSymAff false env b <;>
              first | exact trivial | exact symAffOuterOk_cmpU64 _ hsa)
      · cases h1
    · rw [dite_eq_right ht64] at h1
      by_cases ht32 : t = i32
      · subst ht32; rw [dite_eq_left rfl] at h1; rcases args with ⟨a, b, ⟨⟩⟩
        rw [ZeroPeel.checkArgs_pair_eq, Bool.and_eq_true] at hargs
        have hsa := argToSymAff_wf hwf hargs.1; have hsb := argToSymAff_wf hwf hargs.2
        cases is32
        · cases h1
        · dsimp only at h1; cases h1
          cases o <;>
            first
            | exact trivial
            | (cases argToSymAff true env a <;>
                first | exact trivial | exact symAffOuterOk_cmpU32 _ hsb)
            | (cases argToSymAff true env b <;>
                first | exact trivial | exact symAffOuterOk_cmpU32 _ hsa)
      · rw [dite_eq_right ht32] at h1; cases h1
  | _ => cases h1

public theorem evalSymAff_wf {GOuter GLocal : List Ty} {is32 : Bool} {env : Array SymAff}
    (hwf : SymAffEnvWf GOuter GLocal env) {ts : List Ty} (op : Op K ts)
    (hargs : checkArgs (GLocal ++ affIvTy is32 :: GOuter) op.args = true) :
    SymAffEnvWf GOuter (pushTypes ts GLocal) (env ++ (evalSymAff is32 env op).toArray) := by
  refine symAffEnvWf_push hwf ts (evalSymAff is32 env op) (evalSymAff_len is32 env op) ?_
  intro s hs
  dsimp only [evalSymAff] at hs
  cases h1 : evalSymAff1 is32 env op with
  | none =>
    rw [h1] at hs
    have hs' : s ∈ ts.map fun _ => SymAff.other := by
      cases ts with | nil => exact hs | cons _ tl => cases tl <;> exact hs
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs'; exact trivial
  | some s' =>
    rw [h1] at hs
    cases ts with
    | nil => cases hs
    | cons _ tl =>
      cases tl with
      | nil =>
        simp only [List.mem_singleton] at hs; subst hs
        exact evalSymAff1_wf hwf hargs h1
      | cons _ _ =>
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs; exact trivial

@[expose] public def AffStoreSpecWf (GOuter : List Ty) (st : AffStoreSpec) : Prop :=
  checkArg GOuter i64 st.base = true ∧
  st.off?.all (checkArg GOuter i64) = true ∧
  st.varIdx0?.all (fun idx0 => checkArg GOuter i32 (.var idx0)) = true ∧
  st.k ≠ 0#32

@[expose] public def AffBoundWf (GOuter : List Ty) (is32 : Bool) : AffBound → Prop
  | .b32 _ bnd => is32 = true ∧ checkArg GOuter i32 bnd = true
  | .b64 _ bnd => is32 = false ∧ checkArg GOuter i64 bnd = true

private theorem matchAffineBodyTail_wf {rs : List Ty} {GOuter : List Ty} {D : List (List Ty)}
    {is32 : Bool} {stores : List AffStoreSpec} :
    (tf : TFlat rs) → {GLocal : List Ty} → {env : Array SymAff} → {acc : List AffStoreSpec} →
    (∀ s ∈ acc, checkArg GOuter i64 s.base = true ∧ s.off?.all (checkArg GOuter i64) = true ∧
      s.varIdx0?.all (fun idx0 => checkArg GOuter i32 (.var idx0)) = true) →
    SymAffEnvWf GOuter GLocal env →
    tf.wfCheck (GLocal ++ affIvTy is32 :: GOuter) D = true →
    matchAffineBodyTail is32 env acc tf = some stores →
    ∀ s ∈ stores, checkArg GOuter i64 s.base = true ∧ s.off?.all (checkArg GOuter i64) = true ∧
      s.varIdx0?.all (fun idx0 => checkArg GOuter i32 (.var idx0)) = true
  | .let_ op k, GLocal, env, acc, hacc, hwf, htf, hm => by
    rw [ZeroPeel.wfCheck_let_eq, Bool.and_eq_true] at htf
    dsimp only [matchAffineBodyTail] at hm
    by_cases hp : isTotalPureOp op.code = true
    · rw [ite_eq_left hp] at hm
      have hk := htf.2; rw [ZeroPeel.pushTypes_append] at hk
      exact matchAffineBodyTail_wf k hacc (evalSymAff_wf hwf op htf.1) hk hm
    · rw [ite_eq_right hp] at hm; cases hm
  | .store (t := t) valArg addrArg cont, GLocal, env, acc, hacc, hwf, htf, hm => by
    rw [ZeroPeel.wfCheck_store_eq, Bool.and_eq_true, Bool.and_eq_true] at htf
    dsimp only [matchAffineBodyTail] at hm
    by_cases hlen : acc.length ≥ 8
    · rw [ite_eq_left (by simp [hlen])] at hm; cases hm
    · rw [ite_eq_right (by simp [hlen])] at hm
      by_cases ht : t = i32
      · subst ht; rw [dite_eq_left rfl] at hm
        cases hv : asAff32 is32 (argToSymAff is32 env valArg) with
        | none => rw [hv] at hm; cases hm
        | some kv =>
          rcases kv with ⟨kStep, varIdx0?, cBias⟩; rw [hv] at hm
          cases ha : matchAddrU32 is32 (argToSymAff is32 env addrArg) with
          | none => rw [ha] at hm; cases hm
          | some bp =>
            rcases bp with ⟨base, off?⟩; rw [ha] at hm; dsimp only at hm
            have hvWf := asAff32_wf (argToSymAff_wf hwf htf.1.1) hv
            have haWf := matchAddrU32_wf (argToSymAff_wf hwf htf.1.2) ha
            have hAll : ∀ s ∈ ({ base, off?, k := kStep, varIdx0?, c := cBias } : AffStoreSpec) ::
                acc, checkArg GOuter i64 s.base = true ∧ s.off?.all (checkArg GOuter i64) = true ∧
                s.varIdx0?.all (fun idx0 => checkArg GOuter i32 (.var idx0)) = true := by
              intro s hs; cases hs with
              | head => exact ⟨haWf.1, haWf.2, hvWf⟩
              | tail _ h => exact hacc s h
            by_cases hchk : checkJump0Inc1Aff is32 env cont = true
            · rw [ite_eq_left hchk] at hm; cases hm
              intro s hs; rw [List.mem_reverse] at hs; exact hAll s hs
            · rw [ite_eq_right hchk] at hm
              exact matchAffineBodyTail_wf cont hAll hwf htf.2 hm
      · rw [dite_eq_right ht] at hm; cases hm
  | .roAddr _ _, _, _, _, _, _, _, hm | .fnAddr _ _, _, _, _, _, _, _, hm
  | .load _ _ _, _, _, _, _, _, _, hm | .call _ _ _ _ _, _, _, _, _, _, _, hm
  | .callInd _ _ _ _, _, _, _, _, _, _, hm
  | .jnz _ _ _, _, _, _, _, _, _, hm | .jump _ _, _, _, _, _, _, _, hm
  | .ret _, _, _, _, _, _, _, hm | .exit _ _, _, _, _, _, _, _, hm
  | .hlt, _, _, _, _, _, _, hm | .group _ _, _, _, _, _, _, _, hm => by
    dsimp only [matchAffineBodyTail] at hm; cases hm

public theorem matchAffineBody_wf {rs : List Ty} {GOuter : List Ty} {D : List (List Ty)}
    {is32 : Bool} {fb : AffBound} {stores : List AffStoreSpec} :
    (tf : TFlat rs) → {GLocal : List Ty} → {env : Array SymAff} →
    SymAffEnvWf GOuter GLocal env →
    tf.wfCheck (GLocal ++ affIvTy is32 :: GOuter) D = true →
    matchAffineBody is32 env tf = some (fb, stores) →
    AffBoundWf GOuter is32 fb ∧ ∀ s ∈ stores, AffStoreSpecWf GOuter s
  | .let_ op k, GLocal, env, hwf, htf, hm => by
    rw [ZeroPeel.wfCheck_let_eq, Bool.and_eq_true] at htf
    dsimp only [matchAffineBody] at hm
    by_cases hp : isTotalPureOp op.code = true
    · rw [ite_eq_left hp] at hm
      have hk := htf.2; rw [ZeroPeel.pushTypes_append] at hk
      exact matchAffineBody_wf k (evalSymAff_wf hwf op htf.1) hk hm
    · rw [ite_eq_right hp] at hm; cases hm
  | .jnz c t e, GLocal, env, hwf, htf, hm => by
    rw [ZeroPeel.wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true] at htf
    dsimp only [matchAffineBody] at hm
    have hcb : SymAffOuterOk GOuter (argToSymAff is32 env c) := argToSymAff_wf hwf htf.1.1
    cases hc : argToSymAff is32 env c with
    | cmpU32 isLt bnd =>
      rw [hc] at hm hcb
      cases is32
      · simp at hm
      · dsimp only at hm
        cases ht : matchAffineBodyTail true env [] t with
        | none => rw [ht] at hm; cases hm
        | some sts =>
          rw [ht] at hm; dsimp only at hm
          by_cases hall : sts.all (fun s => s.k != 0#32) = true
          · rw [ite_eq_left hall] at hm; cases hm
            have hBase := matchAffineBodyTail_wf t (fun _ h => by cases h) hwf htf.1.2 ht
            refine ⟨⟨rfl, hcb⟩, fun s hs => ?_⟩
            have hb := hBase s hs
            have hk : s.k ≠ 0#32 := by
              rw [List.all_eq_true] at hall
              exact bne_iff_ne.mp (hall s hs)
            exact ⟨hb.1, hb.2.1, hb.2.2, hk⟩
          · rw [ite_eq_right hall] at hm; cases hm
    | cmpU64 isLt bnd =>
      rw [hc] at hm hcb
      cases is32
      · dsimp only at hm
        cases ht : matchAffineBodyTail false env [] t with
        | none => rw [ht] at hm; cases hm
        | some sts =>
          rw [ht] at hm; dsimp only at hm
          by_cases hall : sts.all (fun s => s.k != 0#32) = true
          · rw [ite_eq_left hall] at hm; cases hm
            have hBase := matchAffineBodyTail_wf t (fun _ h => by cases h) hwf htf.1.2 ht
            refine ⟨⟨rfl, hcb⟩, fun s hs => ?_⟩
            have hb := hBase s hs
            have hk : s.k ≠ 0#32 := by
              rw [List.all_eq_true] at hall
              exact bne_iff_ne.mp (hall s hs)
            exact ⟨hb.1, hb.2.1, hb.2.2, hk⟩
          · rw [ite_eq_right hall] at hm; cases hm
      · simp at hm
    | loopI | loopZext64 | aff32 _ _ _ | outer64 _ | outer32 _ | const64 _ | const32 _
    | add64 _ _ | shlConst64 _ _ | other =>
      rw [hc] at hm; cases hm
  | .roAddr _ _, _, _, _, _, hm | .fnAddr _ _, _, _, _, _, hm
  | .load _ _ _, _, _, _, _, hm | .store _ _ _, _, _, _, _, hm
  | .call _ _ _ _ _, _, _, _, _, hm | .callInd _ _ _ _, _, _, _, _, hm
  | .jump _ _, _, _, _, _, hm
  | .ret _, _, _, _, _, hm | .exit _ _, _, _, _, _, hm
  | .hlt, _, _, _, _, hm | .group _ _, _, _, _, _, hm => by
    dsimp only [matchAffineBody] at hm; cases hm

public theorem listGet?_eq_getElem? {α : Type} (xs : List α) (i : Nat) :
    listGet? xs i = xs[i]? :=
  PassFlatKit.listGet?_eq_getElem? xs i

private theorem pushTypes_singleton (t : Ty) (G : List Ty) : pushTypes [t] G = t :: G := rfl

private def LvlTy (G : List Ty) (lvl : Nat) (t : Ty) : Prop :=
  lvl < G.length ∧ G[G.length - 1 - lvl]? = some t

private theorem lvlTy_push {G : List Ty} {lvl : Nat} {t t' : Ty}
    (h : LvlTy G lvl t) : LvlTy (t' :: G) lvl t := by
  have hlt := h.1
  refine ⟨by rw [List.length_cons]; omega, ?_⟩
  rw [List.length_cons, show G.length + 1 - 1 - lvl = (G.length - 1 - lvl) + 1 by omega,
    List.getElem?_cons_succ]
  exact h.2

private theorem lvlTy_head (G : List Ty) (t : Ty) : LvlTy (t :: G) G.length t :=
  ⟨by simp, by simp⟩

private def LvlMono (G₁ G₂ : List Ty) : Prop :=
  ∀ (lvl : Nat) (t : Ty), LvlTy G₁ lvl t → LvlTy G₂ lvl t

private theorem lvlMono_refl (G : List Ty) : LvlMono G G := fun _ _ h => h

private theorem lvlMono_push (G : List Ty) (t : Ty) : LvlMono G (t :: G) :=
  fun _ _ h => lvlTy_push h

private theorem lvlMono_trans {G₁ G₂ G₃ : List Ty} (h12 : LvlMono G₁ G₂) (h23 : LvlMono G₂ G₃) :
    LvlMono G₁ G₃ := fun lvl t h => h23 lvl t (h12 lvl t h)

private theorem checkArg_of_lvlTy {G GOuter : List Ty} {lvl : Nat} {t : Ty}
    (h : LvlTy G lvl t) : checkArg (G ++ GOuter) t (.var (G.length - 1 - lvl)) = true := by
  have hlt := h.1
  dsimp only [checkArg]; rw [listGet?_eq_getElem?, List.getElem?_append_left (by omega), h.2]
  dsimp only; cases tyDecEq t t with
  | isTrue _ => rfl
  | isFalse hne => exact absurd rfl hne

private theorem checkArg_head (t : Ty) (G : List Ty) :
    checkArg (t :: G) t (.var 0) = true := by
  dsimp only [checkArg, listGet?]; cases tyDecEq t t with
  | isTrue _ => rfl | isFalse h => exact absurd rfl h

private theorem wfCheck_mkAffStoreChain {rs : List Ty} {GOuter : List Ty} {D : List (List Ty)}
    (k : BitVec 32) (ptrLvl : Nat) (cont : Nat → Nat → TFlat rs) :
    ∀ (r n : Nat) (G : List Ty) (curLvl : Nat),
      LvlTy G ptrLvl i64 → LvlTy G curLvl i64 →
      (∀ (GEnd : List Ty) (nextCurLvl : Nat),
        LvlMono G GEnd → LvlTy GEnd nextCurLvl i64 →
        (cont GEnd.length nextCurLvl).wfCheck (GEnd ++ GOuter) D = true) →
      (mkAffStoreChain k ptrLvl r n G.length curLvl cont).wfCheck (G ++ GOuter) D = true
  | _, 0, G, curLvl, _, hCur, hCont => hCont G curLvl (lvlMono_refl G) hCur
  | r, n + 1, G, curLvl, hPtr, hCur, hCont => by
    dsimp only [mkAffStoreChain]
    have afterAddr : ∀ (G1 : List Ty) (addrVar : Arg K i64),
        LvlMono G G1 → LvlTy G1 ptrLvl i64 → LvlTy G1 curLvl i64 →
        checkArg (G1 ++ GOuter) i64 addrVar = true →
        TFlat.wfCheck (G1 ++ GOuter) D
          (.store (t := i64) (.var (G1.length - 1 - curLvl)) addrVar
            (.let_ (op2 (.add i64) (.var (G1.length - 1 - curLvl)) (.imm (affStep64 k)))
              (mkAffStoreChain k ptrLvl (r + 1) n (G1.length + 1) G1.length cont))) = true := by
      intro G1 addrVar hM1 hP1 hC1 hAddr
      rw [ZeroPeel.wfCheck_store_eq, Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨⟨checkArg_of_lvlTy hC1, hAddr⟩, ?_⟩
      rw [ZeroPeel.wfCheck_let_eq, Bool.and_eq_true]
      dsimp only [op2]; rw [ZeroPeel.checkArgs_pair_eq, Bool.and_eq_true]
      refine ⟨⟨checkArg_of_lvlTy hC1, rfl⟩, ?_⟩
      rw [pushTypes_singleton, ← List.cons_append]
      let G2 := i64 :: G1
      have hRec := wfCheck_mkAffStoreChain k ptrLvl cont (r + 1) n G2 G1.length
        (lvlTy_push hP1) (lvlTy_head G1 i64) (fun GEnd nextCurLvl hM2 hNC =>
          hCont GEnd nextCurLvl (lvlMono_trans hM1 (lvlMono_trans (lvlMono_push G1 i64) hM2)) hNC)
      simpa [G2, List.length_cons] using hRec
    cases r with
    | zero =>
      simp only [beq_self_eq_true, ite_true]
      exact afterAddr G (.var (G.length - 1 - ptrLvl)) (lvlMono_refl G) hPtr hCur
        (checkArg_of_lvlTy hPtr)
    | succ r' =>
      simp only [beq_iff_eq, Nat.add_one_ne_zero, ite_false]
      rw [ZeroPeel.wfCheck_let_eq, Bool.and_eq_true]
      dsimp only [op2]; rw [ZeroPeel.checkArgs_pair_eq, Bool.and_eq_true]
      refine ⟨⟨checkArg_of_lvlTy hPtr, rfl⟩, ?_⟩
      rw [pushTypes_singleton, ← List.cons_append]
      have hSub := afterAddr (i64 :: G) (.var 0) (lvlMono_push G i64) (lvlTy_push hPtr)
        (lvlTy_push hCur) (checkArg_head i64 (G ++ GOuter))
      rw [show (i64 :: G).length = G.length + 1 from rfl] at hSub
      exact hSub

private theorem wfCheck_emitAffineStreams {rs : List Ty} {GOuter : List Ty} {D : List (List Ty)}
    (is32 : Bool) (u stepK i64Lvl : Nat) :
    (rem : List AffStoreSpec) → (curIdx : Nat) → (G : List Ty) →
    LvlTy G i64Lvl i64 →
    (∀ st ∈ rem, AffStoreSpecWf GOuter st) →
    (∀ j, j < rem.length → LvlTy G (curIdx + j) i64) →
    (cont : (dEnd : Nat) → Tup (Arg K) (rem.map fun _ => i64) → TFlat rs) →
    (∀ (GEnd : List Ty) (args : Tup (Arg K) (rem.map fun _ => i64)),
      LvlMono G GEnd →
      checkArgs (GEnd ++ GOuter) args = true →
      (cont GEnd.length args).wfCheck (GEnd ++ GOuter) D = true) →
    (emitAffineStreams is32 u stepK i64Lvl rem curIdx G.length cont).wfCheck
      (G ++ GOuter) D = true
  | [], _, G, _, _, _, cont, hCont => hCont G () (lvlMono_refl G) rfl
  | st :: rest, curIdx, G, hI64, hSts, hCurs, cont, hCont => by
    dsimp only [emitAffineStreams]
    have hStWf := hSts st (List.Mem.head _)
    have hRestWf : ∀ s ∈ rest, AffStoreSpecWf GOuter s := fun s hs => hSts s (List.Mem.tail _ hs)
    have hCur0 : LvlTy G curIdx i64 := by simpa using hCurs 0 (Nat.zero_lt_succ _)
    have hRestCurs : ∀ j, j < rest.length → LvlTy G (curIdx + 1 + j) i64 := fun j hj => by
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using hCurs (j + 1) (Nat.succ_lt_succ hj)
    have afterOff : ∀ (G1 : List Ty) (idxVar : Arg K i64),
        LvlMono G G1 → checkArg (G1 ++ GOuter) i64 idxVar = true →
        TFlat.wfCheck (G1 ++ GOuter) D
          (.let_ (op2 (.shl i64) idxVar (.imm 2#64))
            (.let_ (op2 (.add i64) (tArgShift (G1.length + 1) st.base) (.var 0))
              (mkAffStoreChain st.k (G1.length + 1) 0 u (G1.length + 2) curIdx
                fun d2 nextCurLvl =>
                  emitAffineStreams is32 u stepK i64Lvl rest (curIdx + 1) d2 fun dEnd restArgs =>
                    cont dEnd (.var (dEnd - 1 - nextCurLvl), restArgs)))) = true := by
      intro G1 idxVar hMono1 hIdx
      rw [ZeroPeel.wfCheck_let_eq, Bool.and_eq_true]
      dsimp only [op2]; rw [ZeroPeel.checkArgs_pair_eq, Bool.and_eq_true]
      refine ⟨⟨hIdx, rfl⟩, ?_⟩
      rw [pushTypes_singleton, ← List.cons_append]
      let G2 := i64 :: G1
      rw [ZeroPeel.wfCheck_let_eq, Bool.and_eq_true]
      dsimp only [op2]; rw [ZeroPeel.checkArgs_pair_eq, Bool.and_eq_true]
      have hBaseSh : checkArg (G2 ++ GOuter) i64 (tArgShift (G1.length + 1) st.base) = true := by
        simpa [G2] using (ZeroPeel.wfCheck_tArgShift G2 GOuter st.base).trans hStWf.1
      have hVar0 : checkArg (G2 ++ GOuter) i64 (.var 0) = true := checkArg_head i64 (G1 ++ GOuter)
      refine ⟨⟨hBaseSh, hVar0⟩, ?_⟩
      rw [pushTypes_singleton, ← List.cons_append]
      let G3 := i64 :: G2
      have hPtr3 : LvlTy G3 (G1.length + 1) i64 := by simpa [G2] using lvlTy_head G2 i64
      have hCur3 : LvlTy G3 curIdx i64 := lvlTy_push (lvlTy_push (hMono1 curIdx i64 hCur0))
      have hMonoG3 : LvlMono G G3 :=
        lvlMono_trans hMono1 (lvlMono_trans (lvlMono_push G1 i64) (lvlMono_push G2 i64))
      change (mkAffStoreChain st.k (G1.length + 1) 0 u G3.length curIdx _).wfCheck
        (G3 ++ GOuter) D = true
      refine wfCheck_mkAffStoreChain st.k (G1.length + 1) _ 0 u G3 curIdx hPtr3 hCur3 ?_
      intro G4 nextCurLvl hMono34 hNextCur4
      have hMonoG4 : LvlMono G G4 := lvlMono_trans hMonoG3 hMono34
      refine wfCheck_emitAffineStreams is32 u stepK i64Lvl rest (curIdx + 1) G4
        (hMonoG4 i64Lvl i64 hI64) hRestWf (fun j hj => hMonoG4 _ i64 (hRestCurs j hj))
        (fun dEnd restArgs => cont dEnd (.var (dEnd - 1 - nextCurLvl), restArgs)) ?_
      intro GEnd restArgs hMono4E hRestArgs
      refine hCont GEnd (.var (GEnd.length - 1 - nextCurLvl), restArgs)
        (lvlMono_trans hMonoG4 hMono4E) ?_
      change (checkArg (GEnd ++ GOuter) i64 (.var (GEnd.length - 1 - nextCurLvl)) &&
        checkArgs (GEnd ++ GOuter) restArgs) = true
      rw [Bool.and_eq_true]
      exact ⟨checkArg_of_lvlTy (hMono4E nextCurLvl i64 hNextCur4), hRestArgs⟩
    cases hOff : st.off? with
    | none =>
      exact afterOff G (.var (G.length - 1 - i64Lvl)) (lvlMono_refl G) (checkArg_of_lvlTy hI64)
    | some off =>
      dsimp only
      rw [ZeroPeel.wfCheck_let_eq, Bool.and_eq_true]
      dsimp only [op2]; rw [ZeroPeel.checkArgs_pair_eq, Bool.and_eq_true]
      have hOffSh : checkArg (G ++ GOuter) i64 (tArgShift G.length off) = true :=
        (ZeroPeel.wfCheck_tArgShift G GOuter off).trans
          (by simpa [Option.all_some, hOff] using hStWf.2.1)
      refine ⟨⟨checkArg_of_lvlTy hI64, hOffSh⟩, ?_⟩
      rw [pushTypes_singleton, ← List.cons_append]
      have hSub :=
        afterOff (i64 :: G) (.var 0) (lvlMono_push G i64) (checkArg_head i64 (G ++ GOuter))
      rw [show (i64 :: G).length = G.length + 1 from rfl] at hSub
      exact hSub

private theorem map_const_reverse {α : Type} (xs : List α) (t : Ty) :
    (xs.map fun _ => t).reverse = List.replicate xs.length t := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simp [ih, List.replicate_succ']

private theorem pushTypes_eq_reverse_append : (xs acc : List Ty) →
    pushTypes xs acc = xs.reverse ++ acc
  | [], _ => rfl
  | x :: xs, acc => by
    rw [ZeroPeel.pushTypes_cons_eq, pushTypes_eq_reverse_append xs (x :: acc)]
    simp

private theorem wfCheck_jump_of {rs ts : List Ty} (G : List Ty) (D : List (List Ty))
    (j : Nat) (args : Tup (Arg K) ts) (hL : D[j]? = some ts) (hA : checkArgs G args = true) :
    (TFlat.jump (rs := rs) j args).wfCheck G D = true := by
  rw [ZeroPeel.wfCheck_jump_eq, Bool.and_eq_true]
  refine ⟨?_, hA⟩
  rw [listGet?_eq_getElem?, hL]
  dsimp only; cases listTyDecEq ts ts with
  | isTrue _ => rfl | isFalse h => exact absurd rfl h

private theorem wfCheck_mkAffineWideBody {rs : List Ty} {GOuter : List Ty} {DOuter : List (List Ty)}
    (is32 : Bool) {bound : Arg K (affIvTy is32)} {stores : List AffStoreSpec} (u : Nat)
    (hBnd : checkArg GOuter (affIvTy is32) bound = true)
    (hSts : ∀ st ∈ stores, AffStoreSpecWf GOuter st) :
    (mkAffineWideBody (rs := rs) is32 bound stores u).wfCheck
      (pushTypes (affWideSig is32 stores) GOuter)
      (affWideSig is32 stores :: [affIvTy is32] :: DOuter) = true := by
  dsimp only [mkAffineWideBody]
  let D : List (List Ty) := affWideSig is32 stores :: [affIvTy is32] :: DOuter
  have hD0 : D[0]? = some (affWideSig is32 stores) := rfl
  have hD1 : D[1]? = some [affIvTy is32] := rfl
  let G0 : List Ty := List.replicate stores.length i64 ++ [affIvTy is32]
  have hPushEq : pushTypes (affWideSig is32 stores) GOuter = G0 ++ GOuter := by
    dsimp only [affWideSig, G0]
    rw [ZeroPeel.pushTypes_cons_eq, pushTypes_eq_reverse_append, map_const_reverse,
      List.append_assoc, List.singleton_append]
  have hG0Len : G0.length = 1 + stores.length := by
    dsimp only [G0]
    rw [List.length_append, List.length_replicate, List.length_singleton, Nat.add_comm]
  have hG0_0 : LvlTy G0 0 (affIvTy is32) := by
    dsimp only [LvlTy, G0]; rw [List.length_append, List.length_replicate, List.length_singleton]
    refine ⟨by omega, ?_⟩
    rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.add_sub_cancel,
      Nat.sub_zero, Nat.sub_self]
    rfl
  have hG0_curs : ∀ j, j < stores.length → LvlTy G0 (1 + j) i64 := by
    intro j hj
    dsimp only [LvlTy, G0]; rw [List.length_append, List.length_replicate, List.length_singleton]
    refine ⟨by omega, ?_⟩
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate, ite_eq_left (by omega)]
  rw [hPushEq]
  rw [ZeroPeel.wfCheck_let_eq, Bool.and_eq_true]
  dsimp only [op2]; rw [ZeroPeel.checkArgs_pair_eq, Bool.and_eq_true]
  have hBndSh :
      checkArg (G0 ++ GOuter) (affIvTy is32) (tArgShift (1 + stores.length) bound) = true := by
    rw [← hG0Len]; exact (ZeroPeel.wfCheck_tArgShift G0 GOuter bound).trans hBnd
  have hI0 : checkArg (G0 ++ GOuter) (affIvTy is32) (.var (1 + stores.length - 1 - 0)) = true := by
    rw [← hG0Len]; exact checkArg_of_lvlTy hG0_0
  refine ⟨⟨hBndSh, hI0⟩, ?_⟩
  rw [pushTypes_singleton, ← List.cons_append]
  let G1 := affIvTy is32 :: G0
  rw [ZeroPeel.wfCheck_let_eq, Bool.and_eq_true]
  dsimp only [op2]; rw [ZeroPeel.checkArgs_pair_eq, Bool.and_eq_true]
  refine ⟨⟨checkArg_head (affIvTy is32) (G0 ++ GOuter), rfl⟩, ?_⟩
  rw [pushTypes_singleton, ← List.cons_append]
  let G2 := Ty.bool :: G1
  have hG2Len : G2.length = 1 + stores.length + 2 := by simp [G2, G1, hG0Len]
  rw [ZeroPeel.wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
  have hC0 : checkArg (G2 ++ GOuter) .bool (.var 0) = true := checkArg_head .bool (G1 ++ GOuter)
  have hJump1 : TFlat.wfCheck (G2 ++ GOuter) D
      (.jump (rs := rs) (ts := [affIvTy is32]) 1
        (.var (1 + stores.length + 2 - 1 - 0), ())) = true :=
    wfCheck_jump_of (G2 ++ GOuter) D 1 (.var (1 + stores.length + 2 - 1 - 0), ()) hD1
      (by dsimp only [checkArgs]; rw [Bool.and_true, ← hG2Len]
          exact checkArg_of_lvlTy (lvlTy_push (lvlTy_push hG0_0)))
  refine ⟨⟨hC0, ?_⟩, hJump1⟩
  have emitTail_wf : ∀ (G3 : List Ty) (i64Lvl : Nat),
      G3.length = (if is32 then 1 + stores.length + 3 else 1 + stores.length + 2) →
      LvlTy G3 0 (affIvTy is32) → LvlTy G3 i64Lvl i64 →
      (∀ j, j < stores.length → LvlTy G3 (1 + j) i64) →
      TFlat.wfCheck (G3 ++ GOuter) D
        (emitAffineStreams (rs := rs) is32 u (2 * u) i64Lvl stores 1 G3.length fun dEnd nextCurs =>
          .let_ (op2 (.add (affIvTy is32)) (.var (dEnd - 1 - 0)) (.imm (affImm is32 (2 * u))))
            (.jump (ts := affWideSig is32 stores) 0
              (.var 0, TFlatShiftKit.shiftTupAbove 0 1 nextCurs))) = true := by
    intro G3 i64Lvl _ hI3 hI64_3 hCurs3
    refine wfCheck_emitAffineStreams is32 u (2 * u) i64Lvl stores 1 G3 hI64_3 hSts hCurs3 _ ?_
    intro GEnd nextCurs hMono hArgs
    rw [ZeroPeel.wfCheck_let_eq, Bool.and_eq_true]
    dsimp only [op2]; rw [ZeroPeel.checkArgs_pair_eq, Bool.and_eq_true]
    refine ⟨⟨checkArg_of_lvlTy (hMono 0 _ hI3), rfl⟩, ?_⟩
    rw [pushTypes_singleton, ← List.cons_append]
    exact wfCheck_jump_of _ D 0 _ hD0 (by
      dsimp only [affWideSig, checkArgs]; rw [Bool.and_eq_true]
      refine ⟨checkArg_head (affIvTy is32) (GEnd ++ GOuter), ?_⟩
      exact (ZeroPeel.checkArgs_shiftTupAbove [] [affIvTy is32] (GEnd ++ GOuter) nextCurs).trans
        hArgs)
  cases is32 with
  | true =>
    rw [ite_eq_left rfl, ZeroPeel.wfCheck_let_eq, Bool.and_eq_true]
    dsimp only [op1, checkArgs]; rw [Bool.and_true]
    have hV_I : checkArg (G2 ++ GOuter) i32 (.var (1 + stores.length + 2 - 1 - 0)) = true := by
      rw [← hG2Len]; exact checkArg_of_lvlTy (lvlTy_push (lvlTy_push hG0_0))
    refine ⟨hV_I, ?_⟩
    rw [pushTypes_singleton, ← List.cons_append]
    let G3 := i64 :: G2
    have hG3Len : G3.length = 1 + stores.length + 3 := by simp [G3, hG2Len]
    have hT := emitTail_wf G3 (1 + stores.length + 2) hG3Len
      (lvlTy_push (lvlTy_push (lvlTy_push hG0_0)))
      (by simpa [hG2Len] using lvlTy_head G2 i64)
      (fun j hj => lvlTy_push (lvlTy_push (lvlTy_push (hG0_curs j hj))))
    dsimp only [G3, G2, G1, G0, D] at hT
    rw [← hG3Len] at *; exact hT
  | false =>
    rw [ite_eq_right (by decide)]
    have hT := emitTail_wf G2 0 hG2Len
      (lvlTy_push (lvlTy_push hG0_0))
      (lvlTy_push (lvlTy_push hG0_0))
      (fun j hj => lvlTy_push (lvlTy_push (hG0_curs j hj)))
    dsimp only [G2, G1, G0, D] at hT
    rw [← hG2Len]; exact hT

private theorem checkArg_shift_outer {GOuter : List Ty} (G : List Ty) {idx0 : Nat}
    (h : checkArg GOuter i32 (.var idx0) = true) :
    checkArg (G ++ GOuter) i32 (.var (G.length + idx0)) = true := by
  dsimp only [checkArg] at h ⊢
  rw [listGet?_eq_getElem?, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  rw [listGet?_eq_getElem?] at h; exact h

private theorem checkArg_head2 (t t' : Ty) (G : List Ty) :
    checkArg (t' :: t :: G) t (.var 1) = true := by
  dsimp only [checkArg, listGet?]; cases tyDecEq t t with
  | isTrue _ => rfl | isFalse h => exact absurd rfl h

private theorem wfCheck_mkAffPairChecks {rs : List Ty} {GOuter : List Ty} {D : List (List Ty)}
    (is32 : Bool) (initArg : Arg K (affIvTy is32))
    (hInit : checkArg GOuter (affIvTy is32) initArg = true)
    (hLab1 : D[1]? = some [affIvTy is32]) :
    ∀ (pairs : List ((Nat × Nat) × (Nat × Nat))) (G : List Ty) (cont : Nat → TFlat rs),
      (∀ p ∈ pairs, LvlTy G p.1.1 i64 ∧ LvlTy G p.1.2 i64 ∧ LvlTy G p.2.1 i64 ∧ LvlTy G p.2.2 i64) →
      (∀ (GEnd : List Ty), LvlMono G GEnd → (cont GEnd.length).wfCheck (GEnd ++ GOuter) D = true) →
      (mkAffPairChecks is32 initArg pairs G.length cont).wfCheck (G ++ GOuter) D = true
  | [], G, cont, _, hCont => hCont G (lvlMono_refl G)
  | ((loA, hiA), (loB, hiB)) :: rest, G, cont, hPs, hCont => by
    have hP0 := hPs ((loA, hiA), (loB, hiB)) (List.Mem.head _)
    have hPsR := fun p hp => hPs p (List.Mem.tail _ hp)
    dsimp only [mkAffPairChecks]
    rw [ZeroPeel.wfCheck_let_eq, Bool.and_eq_true]; dsimp only [op2]
    rw [ZeroPeel.checkArgs_pair_eq, Bool.and_eq_true]
    refine ⟨⟨checkArg_of_lvlTy hP0.2.1, checkArg_of_lvlTy hP0.2.2.1⟩, ?_⟩
    rw [pushTypes_singleton, ← List.cons_append]
    let G1 := Ty.bool :: G
    rw [ZeroPeel.wfCheck_let_eq, Bool.and_eq_true]; dsimp only [op2]
    rw [ZeroPeel.checkArgs_pair_eq, Bool.and_eq_true]
    have hHiB : checkArg (G1 ++ GOuter) i64 (.var (G.length - hiB)) = true := by
      have h1 := @checkArg_of_lvlTy (Ty.bool :: G) GOuter _ _ (lvlTy_push (t' := .bool) hP0.2.2.2)
      have hlt := hP0.2.2.2.1
      simpa [G1, List.length_cons, show G.length + 1 - 1 - hiB = G.length - hiB by omega] using h1
    have hLoA : checkArg (G1 ++ GOuter) i64 (.var (G.length - loA)) = true := by
      have h1 := @checkArg_of_lvlTy (Ty.bool :: G) GOuter _ _ (lvlTy_push (t' := .bool) hP0.1)
      have hlt := hP0.1.1
      simpa [G1, List.length_cons, show G.length + 1 - 1 - loA = G.length - loA by omega] using h1
    refine ⟨⟨hHiB, hLoA⟩, ?_⟩
    rw [pushTypes_singleton, ← List.cons_append]
    let G2 := Ty.bool :: G1
    rw [ZeroPeel.wfCheck_let_eq, Bool.and_eq_true]; dsimp only [op2]
    rw [ZeroPeel.checkArgs_pair_eq, Bool.and_eq_true]
    refine ⟨⟨checkArg_head2 .bool .bool (G ++ GOuter), checkArg_head .bool (G1 ++ GOuter)⟩, ?_⟩
    rw [pushTypes_singleton, ← List.cons_append]
    let G3 := Ty.bool :: G2
    have hG3Len : G3.length = G.length + 3 := by simp [G3, G2, G1]
    rw [ZeroPeel.wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨checkArg_head .bool (G2 ++ GOuter), ?_⟩, ?_⟩
    · have hMono03 : LvlMono G G3 :=
        lvlMono_trans (lvlMono_push G .bool)
          (lvlMono_trans (lvlMono_push G1 .bool) (lvlMono_push G2 .bool))
      rw [← hG3Len]
      exact wfCheck_mkAffPairChecks is32 initArg hInit hLab1 rest G3 cont
        (fun p hp => let h := hPsR p hp
          ⟨hMono03 _ _ h.1, hMono03 _ _ h.2.1, hMono03 _ _ h.2.2.1, hMono03 _ _ h.2.2.2⟩)
        (fun GEnd hM => hCont GEnd (lvlMono_trans hMono03 hM))
    · rw [← hG3Len]
      exact wfCheck_jump_of (G3 ++ GOuter) D 1 (tArgShift G3.length initArg, ()) hLab1
        (by dsimp only [checkArgs]; rw [Bool.and_true]
            exact (ZeroPeel.wfCheck_tArgShift G3 GOuter initArg).trans hInit)

private theorem wfCheck_mkAffStreamBounds {rs : List Ty} {GOuter : List Ty} {D : List (List Ty)}
    (is32 : Bool) (initArg : Arg K (affIvTy is32))
    (hInit : checkArg GOuter (affIvTy is32) initArg = true)
    (hLab1 : D[1]? = some [affIvTy is32])
    (rem64Lvl init64Lvl : Nat) :
    ∀ (stores : List AffStoreSpec) (G : List Ty) (ivs : List (Nat × Nat)) (cont : Nat → TFlat rs),
      LvlTy G rem64Lvl i64 → LvlTy G init64Lvl i64 →
      (∀ st ∈ stores, AffStoreSpecWf GOuter st) →
      (∀ p ∈ ivs, LvlTy G p.1 i64 ∧ LvlTy G p.2 i64) →
      (∀ (GEnd : List Ty), LvlMono G GEnd → (cont GEnd.length).wfCheck (GEnd ++ GOuter) D = true) →
      (mkAffStreamBounds is32 initArg rem64Lvl init64Lvl stores G.length ivs cont).wfCheck
        (G ++ GOuter) D = true
  | [], G, ivs, cont, _, _, _, hivs, hCont => by
    dsimp only [mkAffStreamBounds]
    refine wfCheck_mkAffPairChecks is32 initArg hInit hLab1 (allIdxPairs ivs) G cont ?_ hCont
    intro p hp; obtain ⟨h1, h2⟩ := ZeroPeel.allIdxPairs_aff_mem hp
    exact ⟨(hivs p.1 h1).1, (hivs p.1 h1).2, (hivs p.2 h2).1, (hivs p.2 h2).2⟩
  | st :: rest, G, ivs, cont, hRem, hIni64, hSts, hivs, hCont => by
    have hSt := hSts st (List.Mem.head _)
    have hRest := fun s hs => hSts s (List.Mem.tail _ hs)
    dsimp only [mkAffStreamBounds]
    have withIdx_wf : ∀ (G1 : List Ty) (idxVar : Arg K i64),
        LvlMono G G1 → checkArg (G1 ++ GOuter) i64 idxVar = true →
        TFlat.wfCheck (G1 ++ GOuter) D
          (.let_ (rs := rs) (op2 (.shl i64) idxVar (.imm 2#64))
            (.let_ (op2 (.add i64) (tArgShift (G1.length + 1) st.base) (.var 0))
              (.let_ (op2 (.shl i64) (.var ((G1.length + 2) - 1 - rem64Lvl)) (.imm 2#64))
                (.let_ (op2 (.add i64) (.var ((G1.length + 2) + 1 - 1 - (G1.length + 1))) (.var 0))
                  (.let_ (op2 (.cmp .ule i64 .bool (rfl : i64.mask = Ty.bool))
                      (.var ((G1.length + 2 + 2) - 1 - (G1.length + 1))) (.var 0))
                    (.jnz (.var 0)
                      (mkAffStreamBounds is32 initArg rem64Lvl init64Lvl rest
                        ((G1.length + 2 + 2) + 1)
                        (((G1.length + 1), (G1.length + 2 + 1)) :: ivs) cont)
                      (.jump (ts := [affIvTy is32]) 1
                        (tArgShift ((G1.length + 2 + 2) + 1) initArg, ())))))))) = true := by
      intro G1 idxVar hM1 hIdx
      rw [ZeroPeel.wfCheck_let_eq, Bool.and_eq_true]; dsimp only [op2]
      rw [ZeroPeel.checkArgs_pair_eq, Bool.and_eq_true]
      refine ⟨⟨hIdx, rfl⟩, ?_⟩
      rw [pushTypes_singleton, ← List.cons_append]
      let G2 := i64 :: G1
      rw [ZeroPeel.wfCheck_let_eq, Bool.and_eq_true]; dsimp only [op2]
      rw [ZeroPeel.checkArgs_pair_eq, Bool.and_eq_true]
      refine ⟨⟨by simpa [G2] using (ZeroPeel.wfCheck_tArgShift G2 GOuter st.base).trans hSt.1,
        checkArg_head i64 (G1 ++ GOuter)⟩, ?_⟩
      rw [pushTypes_singleton, ← List.cons_append]
      let G3 := i64 :: G2
      have hG3Len : G3.length = G1.length + 2 := by simp [G3, G2]
      have hLo3 : LvlTy G3 (G1.length + 1) i64 := by simpa [G2] using lvlTy_head G2 i64
      have hM13 : LvlMono G1 G3 := lvlMono_trans (lvlMono_push G1 i64) (lvlMono_push G2 i64)
      have hRem3 := hM13 rem64Lvl i64 (hM1 rem64Lvl i64 hRem)
      rw [ZeroPeel.wfCheck_let_eq, Bool.and_eq_true]; dsimp only [op2]
      rw [ZeroPeel.checkArgs_pair_eq, Bool.and_eq_true]
      refine ⟨⟨by rw [← hG3Len]; exact checkArg_of_lvlTy hRem3, rfl⟩, ?_⟩
      rw [pushTypes_singleton, ← List.cons_append]
      let G4 := i64 :: G3
      have hLo4 : LvlTy G4 (G1.length + 1) i64 := lvlTy_push hLo3
      have hLo4Arg :
          checkArg (G4 ++ GOuter) i64 (.var (G1.length + 2 + 1 - 1 - (G1.length + 1))) = true := by
        have h := @checkArg_of_lvlTy G4 GOuter _ _ hLo4
        simpa [G4, hG3Len, Nat.add_assoc] using h
      rw [ZeroPeel.wfCheck_let_eq, Bool.and_eq_true]; dsimp only [op2]
      rw [ZeroPeel.checkArgs_pair_eq, Bool.and_eq_true]
      refine ⟨⟨hLo4Arg, checkArg_head i64 (G3 ++ GOuter)⟩, ?_⟩
      rw [pushTypes_singleton, ← List.cons_append]
      let G5 := i64 :: G4
      have hLo5 : LvlTy G5 (G1.length + 1) i64 := lvlTy_push hLo4
      have hHi5 : LvlTy G5 (G1.length + 3) i64 := by
        simpa [G4, hG3Len, Nat.add_assoc] using lvlTy_head G4 i64
      have hLo5Arg :
          checkArg (G5 ++ GOuter) i64 (.var (G1.length + 2 + 2 - 1 - (G1.length + 1))) = true := by
        have h := @checkArg_of_lvlTy G5 GOuter _ _ hLo5
        simpa [G5, G4, hG3Len, Nat.add_assoc] using h
      rw [ZeroPeel.wfCheck_let_eq, Bool.and_eq_true]; dsimp only [op2]
      rw [ZeroPeel.checkArgs_pair_eq, Bool.and_eq_true]
      refine ⟨⟨hLo5Arg, checkArg_head i64 (G4 ++ GOuter)⟩, ?_⟩
      rw [pushTypes_singleton, ← List.cons_append]
      let G6 := Ty.bool :: G5
      have hG6Len : G6.length = G1.length + 2 + 2 + 1 := by simp [G6, G5, G4, hG3Len]
      rw [ZeroPeel.wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨⟨checkArg_head .bool (G5 ++ GOuter), ?_⟩, ?_⟩
      · have hMG6 : LvlMono G G6 :=
          lvlMono_trans hM1 (lvlMono_trans hM13 (lvlMono_trans (lvlMono_push G3 i64)
            (lvlMono_trans (lvlMono_push G4 i64) (lvlMono_push G5 .bool))))
        have hivs6 : ∀ p ∈ (G1.length + 1, G1.length + 2 + 1) :: ivs,
            LvlTy G6 p.1 i64 ∧ LvlTy G6 p.2 i64 := by
          intro p hp; cases hp with
          | head => exact ⟨lvlTy_push hLo5, by simpa [Nat.add_assoc] using lvlTy_push hHi5⟩
          | tail _ h => exact ⟨hMG6 _ _ (hivs p h).1, hMG6 _ _ (hivs p h).2⟩
        rw [show G1.length + 2 + 2 + 1 = G6.length from hG6Len.symm]
        exact wfCheck_mkAffStreamBounds is32 initArg hInit hLab1 rem64Lvl init64Lvl
          rest G6 ((G1.length + 1, G1.length + 2 + 1) :: ivs) cont
          (hMG6 rem64Lvl i64 hRem) (hMG6 init64Lvl i64 hIni64) hRest hivs6
          (fun GEnd hME => hCont GEnd (lvlMono_trans hMG6 hME))
      · rw [← hG6Len]
        exact wfCheck_jump_of (G6 ++ GOuter) D 1
          (tArgShift (G1.length + 2 + 2 + 1) initArg, ()) hLab1
          (by dsimp only [checkArgs]; rw [Bool.and_true]
              rw [← hG6Len]
              exact (ZeroPeel.wfCheck_tArgShift G6 GOuter initArg).trans hInit)
    cases hOff : st.off? with
    | none =>
      exact withIdx_wf G (.var (G.length - 1 - init64Lvl)) (lvlMono_refl G)
        (checkArg_of_lvlTy hIni64)
    | some off =>
      dsimp only
      rw [ZeroPeel.wfCheck_let_eq, Bool.and_eq_true]; dsimp only [op2]
      rw [ZeroPeel.checkArgs_pair_eq, Bool.and_eq_true]
      have hOffSh : checkArg (G ++ GOuter) i64 (tArgShift G.length off) = true :=
        (ZeroPeel.wfCheck_tArgShift G GOuter off).trans
          (by simpa [Option.all_some, hOff] using hSt.2.1)
      refine ⟨⟨checkArg_of_lvlTy hIni64, hOffSh⟩, ?_⟩
      rw [pushTypes_singleton, ← List.cons_append]
      have hSub :=
        withIdx_wf (i64 :: G) (.var 0) (lvlMono_push G i64) (checkArg_head i64 (G ++ GOuter))
      rw [show (i64 :: G).length = G.length + 1 from rfl] at hSub
      exact hSub

private theorem checkArg_shift0_app {t : Ty} (G1 G2 GOuter : List Ty) {a : Arg K t}
    (n : Nat) (hn : n + G2.length = G1.length) (hSub : ∃ P, G1 = P ++ G2)
    (h : checkArg (G2 ++ GOuter) t a = true) :
    checkArg (G1 ++ GOuter) t (shiftArgAbove 0 n a) = true := by
  rcases hSub with ⟨P, rfl⟩
  have hLen : P.length = n := by rw [List.length_append] at hn; omega
  subst hLen; rw [List.append_assoc]
  exact (ZeroPeel.checkArg_shiftArgAbove [] P (G2 ++ GOuter) t a).trans h

private theorem wfCheck_mkAffInitAndChecks {rs : List Ty} {GOuter : List Ty} {D : List (List Ty)}
    (is32 : Bool) (initArg : Arg K (affIvTy is32))
    (hInit : checkArg GOuter (affIvTy is32) initArg = true)
    (hLab1 : D[1]? = some [affIvTy is32])
    (rem64Lvl init32Lvl : Nat) :
    ∀ (rem : List AffStoreSpec) (G : List Ty)
      (cont : (dEnd : Nat) → Tup (Arg K) (rem.map fun _ => i64) → TFlat rs),
      LvlTy G rem64Lvl i64 → LvlTy G init32Lvl i32 →
      (∀ st ∈ rem, AffStoreSpecWf GOuter st) →
      (∀ (GEnd : List Ty) (curs : Tup (Arg K) (rem.map fun _ => i64)),
        LvlMono G GEnd → checkArgs (GEnd ++ GOuter) curs = true →
        (cont GEnd.length curs).wfCheck (GEnd ++ GOuter) D = true) →
      (mkAffInitAndChecks is32 initArg rem64Lvl init32Lvl rem G.length cont).wfCheck
        (G ++ GOuter) D = true
  | [], G, cont, _, _, _, hCont => hCont G () (lvlMono_refl G) rfl
  | st :: rest, G, cont, hRem, hIni32, hSts, hCont => by
    have hSt := hSts st (List.Mem.head _)
    have hRest := fun s hs => hSts s (List.Mem.tail _ hs)
    dsimp only [mkAffInitAndChecks]
    have hBuildCur : ∀ (G3 : List Ty) (v0Arg : Arg K i32),
        LvlMono G G3 → checkArg (G3 ++ GOuter) i32 v0Arg = true →
        TFlat.wfCheck (G3 ++ GOuter) D
          (let afterMaxCheck (d4 : Nat) (v0Sh : Arg K i32) : TFlat rs :=
             .let_ (op1 (.zext 32 64) v0Sh)
               (let v0_64Lvl := d4; let d5 := d4 + 1
                let afterSpan (d6 : Nat) (spanArg : Arg K i64) : TFlat rs :=
                  .let_ (op2 (.add i64) (.var (d6 - 1 - v0_64Lvl)) spanArg)
                    (.let_ (op2 (.cmp .ule i64 .bool (rfl : i64.mask = Ty.bool)) (.var 0)
                        (.imm 0xFFFFFFFF#64))
                      (.jnz (.var 0)
                        (let d7 := d6 + 2
                         .let_ (op2 (.add i32) (shiftArgAbove 0 (d7 - G3.length) v0Arg) (.imm st.k))
                           (.let_ (op1 (.zext 32 64) (.var 0))
                             (.let_ (op2 (.shl i64) (.var 0) (.imm 32#64))
                               (.let_ (op2 (.or i64) (.var (d7 + 3 - 1 - v0_64Lvl)) (.var 0))
                                 (mkAffInitAndChecks is32 initArg rem64Lvl init32Lvl rest (d7 + 4)
                                   fun dEnd restCurs =>
                                     cont dEnd (.var (dEnd - 1 - (d7 + 3)), restCurs))))))
                        (.jump (ts := [affIvTy is32]) 1 (tArgShift (d6 + 2) initArg, ()))))
                if st.k == 1#32 then afterSpan d5 (.var (d5 - 1 - rem64Lvl))
                else .let_ (op2 (.mul i64) (.var (d5 - 1 - rem64Lvl))
                    (.imm (BitVec.ofNat 64 st.k.toNat)))
                  (afterSpan (d5 + 1) (.var 0)))
           if st.k == 1#32 then afterMaxCheck G3.length v0Arg
           else .let_ (op2 (.cmp .ule i64 .bool (rfl : i64.mask = Ty.bool))
               (.var (G3.length - 1 - rem64Lvl))
               (.imm (BitVec.ofNat 64 ((2 ^ 32 - 1) / st.k.toNat))))
             (.jnz (.var 0) (afterMaxCheck (G3.length + 1) (shiftArgAbove 0 1 v0Arg))
               (.jump (ts := [affIvTy is32]) 1
                 (tArgShift (G3.length + 1) initArg, ())))) = true := by
      intro G3 v0Arg hM3 hV0
      have hAfterMax : ∀ (G4 : List Ty) (v0Sh : Arg K i32),
          (∃ P, G4 = P ++ G3) → LvlMono G G4 → checkArg (G4 ++ GOuter) i32 v0Sh = true →
          TFlat.wfCheck (G4 ++ GOuter) D
            (.let_ (rs := rs) (op1 (.zext 32 64) v0Sh)
              (let v0_64Lvl := G4.length; let d5 := G4.length + 1
               let afterSpan (d6 : Nat) (spanArg : Arg K i64) : TFlat rs :=
                 .let_ (op2 (.add i64) (.var (d6 - 1 - v0_64Lvl)) spanArg)
                   (.let_ (op2 (.cmp .ule i64 .bool (rfl : i64.mask = Ty.bool)) (.var 0)
                       (.imm 0xFFFFFFFF#64))
                     (.jnz (.var 0)
                       (let d7 := d6 + 2
                        .let_ (op2 (.add i32) (shiftArgAbove 0 (d7 - G3.length) v0Arg) (.imm st.k))
                          (.let_ (op1 (.zext 32 64) (.var 0))
                            (.let_ (op2 (.shl i64) (.var 0) (.imm 32#64))
                              (.let_ (op2 (.or i64) (.var (d7 + 3 - 1 - v0_64Lvl)) (.var 0))
                                (mkAffInitAndChecks is32 initArg rem64Lvl init32Lvl rest (d7 + 4)
                                  fun dEnd restCurs =>
                                    cont dEnd (.var (dEnd - 1 - (d7 + 3)), restCurs))))))
                       (.jump (ts := [affIvTy is32]) 1 (tArgShift (d6 + 2) initArg, ()))))
               if st.k == 1#32 then afterSpan d5 (.var (d5 - 1 - rem64Lvl))
               else .let_ (op2 (.mul i64) (.var (d5 - 1 - rem64Lvl))
                   (.imm (BitVec.ofNat 64 st.k.toNat)))
                 (afterSpan (d5 + 1) (.var 0)))) = true := by
        intro G4 v0Sh hP4 hM4 hV0Sh
        rw [ZeroPeel.wfCheck_let_eq, Bool.and_eq_true]
        dsimp only [op1, checkArgs]; rw [Bool.and_true]
        refine ⟨hV0Sh, ?_⟩
        rw [pushTypes_singleton, ← List.cons_append]
        let G5 := i64 :: G4
        have hV064_5 : LvlTy G5 G4.length i64 := lvlTy_head G4 i64
        have hRem5 : LvlTy G5 rem64Lvl i64 := lvlTy_push (hM4 rem64Lvl i64 hRem)
        have hAfterSpan : ∀ (G6 : List Ty) (spanArg : Arg K i64),
            (∃ Q, G6 = Q ++ G5) → LvlMono G5 G6 → checkArg (G6 ++ GOuter) i64 spanArg = true →
            TFlat.wfCheck (G6 ++ GOuter) D
              (.let_ (rs := rs) (op2 (.add i64) (.var (G6.length - 1 - G4.length)) spanArg)
                (.let_ (op2 (.cmp .ule i64 .bool (rfl : i64.mask = Ty.bool)) (.var 0)
                    (.imm 0xFFFFFFFF#64))
                  (.jnz (.var 0)
                    (.let_ (op2 (.add i32)
                        (shiftArgAbove 0 ((G6.length + 2) - G3.length) v0Arg) (.imm st.k))
                      (.let_ (op1 (.zext 32 64) (.var 0))
                        (.let_ (op2 (.shl i64) (.var 0) (.imm 32#64))
                          (.let_ (op2 (.or i64)
                              (.var ((G6.length + 2) + 3 - 1 - G4.length)) (.var 0))
                            (mkAffInitAndChecks is32 initArg rem64Lvl init32Lvl rest
                              ((G6.length + 2) + 4)
                              fun dEnd restCurs =>
                                cont dEnd (.var (dEnd - 1 - ((G6.length + 2) + 3)), restCurs))))))
                    (.jump (ts := [affIvTy is32]) 1
                      (tArgShift (G6.length + 2) initArg, ()))))) = true := by
          intro G6 spanArg hQ6 hM56 hSpan
          have hV064_6 := hM56 G4.length i64 hV064_5
          rw [ZeroPeel.wfCheck_let_eq, Bool.and_eq_true]; dsimp only [op2]
          rw [ZeroPeel.checkArgs_pair_eq, Bool.and_eq_true]
          refine ⟨⟨checkArg_of_lvlTy hV064_6, hSpan⟩, ?_⟩
          rw [pushTypes_singleton, ← List.cons_append]
          let G7a := i64 :: G6
          rw [ZeroPeel.wfCheck_let_eq, Bool.and_eq_true]; dsimp only [op2]
          rw [ZeroPeel.checkArgs_pair_eq, Bool.and_eq_true]
          refine ⟨⟨checkArg_head i64 (G6 ++ GOuter), rfl⟩, ?_⟩
          rw [pushTypes_singleton, ← List.cons_append]
          let G7 := Ty.bool :: G7a
          have hG7Len : G7.length = G6.length + 2 := by simp [G7, G7a]
          rw [ZeroPeel.wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
          refine ⟨⟨checkArg_head .bool (G7a ++ GOuter), ?_⟩, ?_⟩
          · have hSub73 : ∃ R, G7 = R ++ G3 := by
              rcases hQ6 with ⟨Q, rfl⟩; rcases hP4 with ⟨P, rfl⟩
              refine ⟨Ty.bool :: i64 :: Q ++ i64 :: P, ?_⟩
              simp [G7, G7a, G5]
            have hG3Le : G3.length ≤ G6.length := by
              rcases hQ6 with ⟨Q, rfl⟩; rcases hP4 with ⟨P, rfl⟩
              simp [G5]; omega
            have hV0_7 : checkArg (G7 ++ GOuter) i32
                (shiftArgAbove 0 ((G6.length + 2) - G3.length) v0Arg) = true :=
              checkArg_shift0_app G7 G3 GOuter ((G6.length + 2) - G3.length) (by omega) hSub73 hV0
            rw [ZeroPeel.wfCheck_let_eq, Bool.and_eq_true]; dsimp only [op2]
            rw [ZeroPeel.checkArgs_pair_eq, Bool.and_eq_true]
            refine ⟨⟨hV0_7, rfl⟩, ?_⟩
            rw [pushTypes_singleton, ← List.cons_append]
            let G8 := i32 :: G7
            rw [ZeroPeel.wfCheck_let_eq, Bool.and_eq_true]
            dsimp only [op1, checkArgs]; rw [Bool.and_true]
            refine ⟨checkArg_head i32 (G7 ++ GOuter), ?_⟩
            rw [pushTypes_singleton, ← List.cons_append]
            let G9 := i64 :: G8
            rw [ZeroPeel.wfCheck_let_eq, Bool.and_eq_true]; dsimp only [op2]
            rw [ZeroPeel.checkArgs_pair_eq, Bool.and_eq_true]
            refine ⟨⟨checkArg_head i64 (G8 ++ GOuter), rfl⟩, ?_⟩
            rw [pushTypes_singleton, ← List.cons_append]
            let G10 := i64 :: G9
            have hV064_10 : LvlTy G10 G4.length i64 :=
              lvlTy_push (lvlTy_push (lvlTy_push (lvlTy_push (lvlTy_push hV064_6))))
            have hV064_10Arg : checkArg (G10 ++ GOuter) i64
                (.var ((G6.length + 2) + 3 - 1 - G4.length)) = true := by
              have h := @checkArg_of_lvlTy G10 GOuter _ _ hV064_10
              have hG10Len : G10.length = G6.length + 2 + 3 := by simp [G10, G9, G8, hG7Len]
              rwa [← hG10Len]
            rw [ZeroPeel.wfCheck_let_eq, Bool.and_eq_true]; dsimp only [op2]
            rw [ZeroPeel.checkArgs_pair_eq, Bool.and_eq_true]
            refine ⟨⟨hV064_10Arg, checkArg_head i64 (G9 ++ GOuter)⟩, ?_⟩
            rw [pushTypes_singleton, ← List.cons_append]
            let G11 := i64 :: G10
            have hG11Len : G11.length = G6.length + 2 + 4 := by simp [G11, G10, G9, G8, hG7Len]
            have hCurLvl : LvlTy G11 (G6.length + 2 + 3) i64 := by
              simpa [G10, G9, G8, hG7Len] using lvlTy_head G10 i64
            have hMG5_11 : LvlMono G5 G11 :=
              lvlMono_trans hM56 (lvlMono_trans (lvlMono_push G6 i64)
                (lvlMono_trans (lvlMono_push G7a .bool) (lvlMono_trans (lvlMono_push G7 i32)
                  (lvlMono_trans (lvlMono_push G8 i64)
                    (lvlMono_trans (lvlMono_push G9 i64) (lvlMono_push G10 i64))))))
            have hMG_11 : LvlMono G G11 :=
              lvlMono_trans hM4 (lvlMono_trans (lvlMono_push G4 i64) hMG5_11)
            rw [← hG11Len]
            refine wfCheck_mkAffInitAndChecks is32 initArg hInit hLab1 rem64Lvl init32Lvl rest G11 _
              (hMG_11 _ _ hRem) (hMG_11 _ _ hIni32) hRest ?_
            intro GEnd restCurs hM11E hRestArgs
            refine hCont GEnd (.var (GEnd.length - 1 - (G6.length + 2 + 3)), restCurs)
              (lvlMono_trans hMG_11 hM11E) ?_
            change (checkArg (GEnd ++ GOuter) i64 (.var (GEnd.length - 1 - (G6.length + 2 + 3))) &&
              checkArgs (GEnd ++ GOuter) restCurs) = true
            rw [Bool.and_eq_true]
            exact ⟨checkArg_of_lvlTy (hM11E _ _ hCurLvl), hRestArgs⟩
          · rw [← hG7Len]
            exact wfCheck_jump_of (G7 ++ GOuter) D 1 (tArgShift G7.length initArg, ()) hLab1
              (by dsimp only [checkArgs]; rw [Bool.and_true]
                  exact (ZeroPeel.wfCheck_tArgShift G7 GOuter initArg).trans hInit)
        by_cases hk1 : (st.k == 1#32) = true
        · rw [ite_eq_left hk1]
          have hRem5Arg :
              checkArg (G5 ++ GOuter) i64 (.var (G4.length + 1 - 1 - rem64Lvl)) = true := by
            have h := @checkArg_of_lvlTy G5 GOuter _ _ hRem5; simpa [G5, List.length_cons] using h
          exact hAfterSpan G5 (.var (G4.length + 1 - 1 - rem64Lvl))
            ⟨[], rfl⟩ (lvlMono_refl G5) hRem5Arg
        · rw [ite_eq_right hk1]
          rw [ZeroPeel.wfCheck_let_eq, Bool.and_eq_true]; dsimp only [op2]
          rw [ZeroPeel.checkArgs_pair_eq, Bool.and_eq_true]
          have hRem5Arg :
              checkArg (G5 ++ GOuter) i64 (.var (G4.length + 1 - 1 - rem64Lvl)) = true := by
            have h := @checkArg_of_lvlTy G5 GOuter _ _ hRem5; simpa [G5, List.length_cons] using h
          refine ⟨⟨hRem5Arg, rfl⟩, ?_⟩
          rw [pushTypes_singleton, ← List.cons_append]
          exact hAfterSpan (i64 :: G5) (.var 0) ⟨[i64], rfl⟩ (lvlMono_push G5 i64)
            (checkArg_head i64 (G5 ++ GOuter))
      dsimp only
      by_cases hk1 : (st.k == 1#32) = true
      · rw [ite_eq_left hk1]; exact hAfterMax G3 v0Arg ⟨[], rfl⟩ hM3 hV0
      · rw [ite_eq_right hk1]
        rw [ZeroPeel.wfCheck_let_eq, Bool.and_eq_true]; dsimp only [op2]
        rw [ZeroPeel.checkArgs_pair_eq, Bool.and_eq_true]
        refine ⟨⟨checkArg_of_lvlTy (hM3 rem64Lvl i64 hRem), rfl⟩, ?_⟩
        rw [pushTypes_singleton, ← List.cons_append]
        let G4 := Ty.bool :: G3
        rw [ZeroPeel.wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
        refine ⟨⟨checkArg_head .bool (G3 ++ GOuter), ?_⟩, ?_⟩
        · have hV04 : checkArg (G4 ++ GOuter) i32 (shiftArgAbove 0 1 v0Arg) = true :=
            (ZeroPeel.checkArg_shiftArgAbove [] [Ty.bool] (G3 ++ GOuter) i32 v0Arg).trans hV0
          exact hAfterMax G4 (shiftArgAbove 0 1 v0Arg) ⟨[Ty.bool], rfl⟩
            (lvlMono_trans hM3 (lvlMono_push G3 .bool)) hV04
        · have hG4Len : G4.length = G3.length + 1 := rfl
          rw [← hG4Len]
          exact wfCheck_jump_of (G4 ++ GOuter) D 1 (tArgShift G4.length initArg, ()) hLab1
            (by dsimp only [checkArgs]; rw [Bool.and_true]
                exact (ZeroPeel.wfCheck_tArgShift G4 GOuter initArg).trans hInit)
    have hStepConst : ∀ (G2 : List Ty) (term2 : Arg K i32) (fNext : Nat → Arg K i32 → TFlat rs),
        (∀ G3 v0, LvlMono G G3 → checkArg (G3 ++ GOuter) i32 v0 = true →
          (fNext G3.length v0).wfCheck (G3 ++ GOuter) D = true) →
        LvlMono G G2 → checkArg (G2 ++ GOuter) i32 term2 = true →
        TFlat.wfCheck (G2 ++ GOuter) D
          (if st.c == 0#32 then fNext G2.length term2
           else .let_ (op2 (.add i32) term2 (.imm st.c))
             (fNext (G2.length + 1) (.var 0))) = true := by
      intro G2 term2 fNext hfN hM2 hT2
      by_cases hc0 : (st.c == 0#32) = true
      · rw [ite_eq_left hc0]; exact hfN G2 term2 hM2 hT2
      · rw [ite_eq_right hc0]
        rw [ZeroPeel.wfCheck_let_eq, Bool.and_eq_true]; dsimp only [op2]
        rw [ZeroPeel.checkArgs_pair_eq, Bool.and_eq_true]
        refine ⟨⟨hT2, rfl⟩, ?_⟩
        rw [pushTypes_singleton, ← List.cons_append]
        exact hfN (i32 :: G2) (.var 0) (lvlMono_trans hM2 (lvlMono_push G2 i32))
          (checkArg_head i32 (G2 ++ GOuter))
    have hStepVar : ∀ (G1 : List Ty) (term1 : Arg K i32) (fNext : Nat → Arg K i32 → TFlat rs),
        (∀ G2 t2, LvlMono G G2 → checkArg (G2 ++ GOuter) i32 t2 = true →
          (fNext G2.length t2).wfCheck (G2 ++ GOuter) D = true) →
        LvlMono G G1 → checkArg (G1 ++ GOuter) i32 term1 = true →
        TFlat.wfCheck (G1 ++ GOuter) D
          (match st.varIdx0? with
           | none => fNext G1.length term1
           | some idx0 => .let_ (op2 (.add i32) term1 (.var (G1.length + idx0)))
             (fNext (G1.length + 1) (.var 0))) = true := by
      intro G1 term1 fNext hfN hM1 hT1
      cases hVar : st.varIdx0? with
      | none => exact hfN G1 term1 hM1 hT1
      | some idx0 =>
        dsimp only
        rw [ZeroPeel.wfCheck_let_eq, Bool.and_eq_true]; dsimp only [op2]
        rw [ZeroPeel.checkArgs_pair_eq, Bool.and_eq_true]
        have hIdxWf : checkArg GOuter i32 (.var idx0) = true := by
          simpa [Option.all_some, hVar] using hSt.2.2.1
        refine ⟨⟨hT1, checkArg_shift_outer G1 hIdxWf⟩, ?_⟩
        rw [pushTypes_singleton, ← List.cons_append]
        exact hfN (i32 :: G1) (.var 0) (lvlMono_trans hM1 (lvlMono_push G1 i32))
          (checkArg_head i32 (G1 ++ GOuter))
    let buildCurTF (d3 : Nat) (v0Arg : Arg K i32) : TFlat rs :=
      let afterMaxCheck (d4 : Nat) (v0Sh : Arg K i32) : TFlat rs :=
        .let_ (op1 (.zext 32 64) v0Sh) (let v0_64Lvl := d4; let d5 := d4 + 1
          let afterSpan (d6 : Nat) (spanArg : Arg K i64) : TFlat rs :=
            .let_ (op2 (.add i64) (.var (d6 - 1 - v0_64Lvl)) spanArg)
              (.let_ (op2 (.cmp .ule i64 .bool (rfl : i64.mask = Ty.bool)) (.var 0)
                  (.imm 0xFFFFFFFF#64))
                (.jnz (.var 0) (let d7 := d6 + 2
                  .let_ (op2 (.add i32) (shiftArgAbove 0 (d7 - d3) v0Arg) (.imm st.k))
                    (.let_ (op1 (.zext 32 64) (.var 0))
                      (.let_ (op2 (.shl i64) (.var 0) (.imm 32#64))
                        (.let_ (op2 (.or i64) (.var (d7 + 3 - 1 - v0_64Lvl)) (.var 0))
                          (mkAffInitAndChecks is32 initArg rem64Lvl init32Lvl rest (d7 + 4)
                            fun dEnd restCurs =>
                              cont dEnd (.var (dEnd - 1 - (d7 + 3)), restCurs))))))
                  (.jump (ts := [affIvTy is32]) 1 (tArgShift (d6 + 2) initArg, ()))))
          if st.k == 1#32 then afterSpan d5 (.var (d5 - 1 - rem64Lvl))
          else .let_ (op2 (.mul i64) (.var (d5 - 1 - rem64Lvl)) (.imm (BitVec.ofNat 64 st.k.toNat)))
            (afterSpan (d5 + 1) (.var 0)))
      if st.k == 1#32 then afterMaxCheck d3 v0Arg
      else .let_ (op2 (.cmp .ule i64 .bool (rfl : i64.mask = Ty.bool)) (.var (d3 - 1 - rem64Lvl))
          (.imm (BitVec.ofNat 64 ((2 ^ 32 - 1) / st.k.toNat))))
        (.jnz (.var 0) (afterMaxCheck (d3 + 1) (shiftArgAbove 0 1 v0Arg))
          (.jump (ts := [affIvTy is32]) 1 (tArgShift (d3 + 1) initArg, ())))
    let stepConstTF (d2 : Nat) (t2 : Arg K i32) : TFlat rs :=
      if st.c == 0#32 then buildCurTF d2 t2
      else .let_ (op2 (.add i32) t2 (.imm st.c)) (buildCurTF (d2 + 1) (.var 0))
    have hStepV : ∀ (G1 : List Ty) (term1 : Arg K i32),
        LvlMono G G1 → checkArg (G1 ++ GOuter) i32 term1 = true →
        TFlat.wfCheck (G1 ++ GOuter) D
          (match st.varIdx0? with
           | none => stepConstTF G1.length term1
           | some idx0 => .let_ (op2 (.add i32) term1 (.var (G1.length + idx0)))
             (stepConstTF (G1.length + 1) (.var 0))) = true := fun G1 term1 hM1 hT1 =>
      hStepVar G1 term1 stepConstTF
        (fun G2 t2 hM2 hT2 => hStepConst G2 t2 buildCurTF hBuildCur hM2 hT2) hM1 hT1
    by_cases hk0 : (st.k == 0#32) = true
    · rw [ite_eq_left hk0]; exact hStepV G (.imm 0#32) (lvlMono_refl G) rfl
    · rw [ite_eq_right hk0]
      by_cases hk1 : (st.k == 1#32) = true
      · rw [ite_eq_left hk1]; exact hStepV G (.var (G.length - 1 - init32Lvl)) (lvlMono_refl G)
          (checkArg_of_lvlTy hIni32)
      · rw [ite_eq_right hk1]
        rw [ZeroPeel.wfCheck_let_eq, Bool.and_eq_true]; dsimp only [op2]
        rw [ZeroPeel.checkArgs_pair_eq, Bool.and_eq_true]
        refine ⟨⟨checkArg_of_lvlTy hIni32, rfl⟩, ?_⟩
        rw [pushTypes_singleton, ← List.cons_append]
        exact hStepV (i32 :: G) (.var 0) (lvlMono_push G i32) (checkArg_head i32 (G ++ GOuter))

private theorem wfCheck_mkAffineEntryCheck {rs : List Ty} {GOuter : List Ty}
    {DOuter : List (List Ty)}
    (is32 : Bool) (isLt : Bool) (initArg bound : Arg K (affIvTy is32))
    (stores : List AffStoreSpec) (u : Nat)
    (hInit : checkArg GOuter (affIvTy is32) initArg = true)
    (hBnd : checkArg GOuter (affIvTy is32) bound = true)
    (hSts : ∀ st ∈ stores, AffStoreSpecWf GOuter st) :
    (mkAffineEntryCheck (rs := rs) is32 isLt initArg bound stores u).wfCheck GOuter
      (affWideSig is32 stores :: [affIvTy is32] :: DOuter) = true := by
  let D : List (List Ty) := affWideSig is32 stores :: [affIvTy is32] :: DOuter
  have hD0 : D[0]? = some (affWideSig is32 stores) := rfl
  have hD1 : D[1]? = some [affIvTy is32] := rfl
  dsimp only [mkAffineEntryCheck]
  have hAfterPre : ∀ (G : List Ty) (rem64Lvl init64Lvl init32Lvl : Nat),
      G.length = 6 → LvlTy G rem64Lvl i64 → LvlTy G init64Lvl i64 → LvlTy G init32Lvl i32 →
      TFlat.wfCheck (G ++ GOuter) D
        (let finish (dEnd : Nat) : TFlat rs :=
           mkAffInitAndChecks is32 initArg rem64Lvl init32Lvl stores dEnd fun dJump curs =>
             .jump (ts := affWideSig is32 stores) 0 (tArgShift dJump initArg, curs)
         if stores.length ≤ 1 then finish G.length
         else mkAffStreamBounds is32 initArg rem64Lvl init64Lvl stores G.length [] finish) =
           true := by
    intro G rem64Lvl init64Lvl init32Lvl _ hRem hI64 hI32
    have hFinish : ∀ (GF : List Ty), LvlMono G GF →
        (mkAffInitAndChecks (rs := rs) is32 initArg rem64Lvl init32Lvl stores GF.length
          fun dJump curs =>
          .jump (ts := affWideSig is32 stores) 0 (tArgShift dJump initArg, curs)).wfCheck
          (GF ++ GOuter) D = true := by
      intro GF hGF
      refine wfCheck_mkAffInitAndChecks is32 initArg hInit hD1 rem64Lvl init32Lvl stores GF _
        (hGF _ _ hRem) (hGF _ _ hI32) hSts ?_
      intro GEnd curs _ hCurs
      exact wfCheck_jump_of (GEnd ++ GOuter) D 0 (tArgShift GEnd.length initArg, curs) hD0 (by
        dsimp only [affWideSig, checkArgs]; rw [Bool.and_eq_true]
        exact ⟨(ZeroPeel.wfCheck_tArgShift GEnd GOuter initArg).trans hInit, hCurs⟩)
    by_cases h1 : stores.length ≤ 1
    · rw [ite_eq_left (by simp [h1])]; exact hFinish G (lvlMono_refl G)
    · rw [ite_eq_right (by simp [h1])]
      exact wfCheck_mkAffStreamBounds is32 initArg hInit hD1 rem64Lvl init64Lvl stores G [] _
        hRem hI64 hSts (fun _ h => by cases h) hFinish
  rw [ZeroPeel.wfCheck_let_eq, Bool.and_eq_true]; dsimp only [op2]
  rw [ZeroPeel.checkArgs_pair_eq, Bool.and_eq_true]
  refine ⟨⟨hInit, hBnd⟩, ?_⟩
  rw [pushTypes_singleton]
  let G1 := [Ty.bool]
  rw [ZeroPeel.wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨checkArg_head .bool GOuter, ?_⟩, ?_⟩
  · rw [ZeroPeel.wfCheck_let_eq, Bool.and_eq_true]; dsimp only [op2]
    rw [ZeroPeel.checkArgs_pair_eq, Bool.and_eq_true]
    have hBnd1 : checkArg (G1 ++ GOuter) (affIvTy is32) (tArgShift 1 bound) = true :=
      (ZeroPeel.wfCheck_tArgShift G1 GOuter bound).trans hBnd
    have hInit1 : checkArg (G1 ++ GOuter) (affIvTy is32) (tArgShift 1 initArg) = true :=
      (ZeroPeel.wfCheck_tArgShift G1 GOuter initArg).trans hInit
    refine ⟨⟨hBnd1, hInit1⟩, ?_⟩
    rw [pushTypes_singleton]
    change TFlat.wfCheck ((affIvTy is32 :: G1) ++ GOuter) D _ = true
    let G2 := affIvTy is32 :: G1
    rw [ZeroPeel.wfCheck_let_eq, Bool.and_eq_true]; dsimp only [op2]
    rw [ZeroPeel.checkArgs_pair_eq, Bool.and_eq_true]
    refine ⟨⟨checkArg_head (affIvTy is32) (G1 ++ GOuter), rfl⟩, ?_⟩
    rw [pushTypes_singleton, ← List.cons_append]
    let G3 := Ty.bool :: G2
    rw [ZeroPeel.wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨checkArg_head .bool (G2 ++ GOuter), ?_⟩, ?_⟩
    · cases is32 with
      | true =>
        rw [ZeroPeel.wfCheck_let_eq, Bool.and_eq_true]
        dsimp only [op1, checkArgs]; rw [Bool.and_true]
        refine ⟨checkArg_head2 .bool i32 (G1 ++ GOuter), ?_⟩
        rw [pushTypes_singleton, ← List.cons_append]
        let G4 := i64 :: G3
        rw [ZeroPeel.wfCheck_let_eq, Bool.and_eq_true]
        dsimp only [op1, checkArgs]; rw [Bool.and_true]
        refine ⟨(ZeroPeel.wfCheck_tArgShift G4 GOuter initArg).trans hInit, ?_⟩
        rw [pushTypes_singleton, ← List.cons_append]
        let G5 := i64 :: G4
        rw [ZeroPeel.wfCheck_let_eq, Bool.and_eq_true]
        dsimp only [op1, checkArgs]; rw [Bool.and_true]
        refine ⟨(ZeroPeel.wfCheck_tArgShift G5 GOuter initArg).trans hInit, ?_⟩
        rw [pushTypes_singleton, ← List.cons_append]
        let G6 := i32 :: G5
        exact hAfterPre G6 3 4 5 rfl (lvlTy_push (lvlTy_push (lvlTy_head G3 i64)))
          (lvlTy_push (lvlTy_head G4 i64)) (lvlTy_head G5 i32)
      | false =>
        rw [ZeroPeel.wfCheck_let_eq, Bool.and_eq_true]; dsimp only [op2]
        rw [ZeroPeel.checkArgs_pair_eq, Bool.and_eq_true]
        refine ⟨⟨checkArg_head2 .bool i64 (G1 ++ GOuter), rfl⟩, ?_⟩
        rw [pushTypes_singleton, ← List.cons_append]
        let G4 := Ty.bool :: G3
        rw [ZeroPeel.wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
        refine ⟨⟨checkArg_head .bool (G3 ++ GOuter), ?_⟩, ?_⟩
        · rw [ZeroPeel.wfCheck_let_eq, Bool.and_eq_true]
          dsimp only [op1, checkArgs]; rw [Bool.and_true]
          refine ⟨(ZeroPeel.wfCheck_tArgShift G4 GOuter initArg).trans hInit, ?_⟩
          rw [pushTypes_singleton, ← List.cons_append]
          let G5 := i64 :: G4
          rw [ZeroPeel.wfCheck_let_eq, Bool.and_eq_true]
          dsimp only [op1, checkArgs]; rw [Bool.and_true]
          refine ⟨checkArg_head i64 (G4 ++ GOuter), ?_⟩
          rw [pushTypes_singleton, ← List.cons_append]
          let G6 := i32 :: G5
          exact hAfterPre G6 1 4 5 rfl
            (lvlTy_push (lvlTy_push (lvlTy_push (lvlTy_push (lvlTy_head G1 i64)))))
            (lvlTy_push (lvlTy_head G4 i64)) (lvlTy_head G5 i32)
        · exact wfCheck_jump_of (G4 ++ GOuter) D 1 (tArgShift 4 initArg, ()) hD1
            (by dsimp only [checkArgs]; rw [Bool.and_true]
                exact (ZeroPeel.wfCheck_tArgShift G4 GOuter initArg).trans hInit)
    · exact wfCheck_jump_of (G3 ++ GOuter) D 1 (tArgShift 3 initArg, ()) hD1
        (by dsimp only [checkArgs]; rw [Bool.and_true]
            exact (ZeroPeel.wfCheck_tArgShift G3 GOuter initArg).trans hInit)
  · exact wfCheck_jump_of (G1 ++ GOuter) D 1 (tArgShift 1 initArg, ()) hD1
      (by dsimp only [checkArgs]; rw [Bool.and_true]
          exact (ZeroPeel.wfCheck_tArgShift G1 GOuter initArg).trans hInit)

@[expose] public def affBoundEq : (is32 : Bool) → Bool → Arg K (affIvTy is32) → AffBound
  | true, isLt, b => .b32 isLt b
  | false, isLt, b => .b64 isLt b

public theorem widenAffine_eq_some {unrollN : Nat} {rs : List Ty} {ts0 : List Ty}
    {body k res : TFlat rs} (hw : widenAffine unrollN ts0 body k = some res) :
    1 ≤ unrollN ∧ unrollN ≤ 64 ∧
    ∃ (is32 : Bool) (isLt : Bool) (initArg bound : Arg K (affIvTy is32))
      (stores : List AffStoreSpec),
      ts0 = [affIvTy is32] ∧
      k = .jump (ts := [affIvTy is32]) 0 (initArg, ()) ∧
      matchAffineBody is32 #[] body = some (affBoundEq is32 isLt bound, stores) ∧
      1 ≤ stores.length ∧ stores.length ≤ 8 ∧
      res = .group (sig := [[affIvTy is32]]) (.cons body .nil)
        (mkAffineWideWrapper is32 isLt initArg bound stores
          (computeAffUnroll unrollN stores.length)) := by
  dsimp only [widenAffine] at hw
  by_cases hu : (unrollN == 0 || unrollN > 64) = true
  · rw [ite_eq_left hu] at hw; cases hw
  · rw [ite_eq_right hu] at hw
    have huB : 1 ≤ unrollN ∧ unrollN ≤ 64 := by simp at hu; omega
    refine ⟨huB.1, huB.2, ?_⟩
    have hw0 := ZeroPeel.singleJump0_elim hw; clear hw
    rcases hw0 with ⟨initArg, rfl, rfl, hw⟩ | ⟨initArg, rfl, rfl, hw⟩
    · cases hm : matchAffineBody true #[] body with
      | none => rw [hm] at hw; cases hw
      | some p =>
        rcases p with ⟨fb, stores⟩; rw [hm] at hw
        cases fb with
        | b64 _ _ => cases hw
        | b32 isLt bnd =>
          dsimp only at hw
          by_cases hlen : (1 ≤ stores.length && stores.length ≤ 8) = true
          · rw [ite_eq_left hlen] at hw; cases hw
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hlen
            exact ⟨true, isLt, initArg, bnd, stores, rfl, rfl, hm, hlen.1, hlen.2, rfl⟩
          · rw [ite_eq_right hlen] at hw; cases hw
    · cases hm : matchAffineBody false #[] body with
      | none => rw [hm] at hw; cases hw
      | some p =>
        rcases p with ⟨fb, stores⟩; rw [hm] at hw
        cases fb with
        | b32 _ _ => cases hw
        | b64 isLt bnd =>
          dsimp only at hw
          by_cases hlen : (1 ≤ stores.length && stores.length ≤ 8) = true
          · rw [ite_eq_left hlen] at hw; cases hw
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hlen
            exact ⟨false, isLt, initArg, bnd, stores, rfl, rfl, hm, hlen.1, hlen.2, rfl⟩
          · rw [ite_eq_right hlen] at hw; cases hw

public theorem widenAffine_wf_core {rs : List Ty} {GOuter : List Ty} {DOuter : List (List Ty)}
    {unrollN : Nat} {ts0 : List Ty} {body k res : TFlat rs}
    (hwf : TFlat.wfCheck GOuter DOuter (.group (.cons (ts := ts0) body .nil) k) = true)
    (hw : widenAffine unrollN ts0 body k = some res) :
    res.wfCheck GOuter DOuter = true := by
  obtain ⟨_, _, is32, isLt, initArg, bnd, stores, rfl, rfl, hm, _, _, rfl⟩ :=
    widenAffine_eq_some hw
  rw [ZeroPeel.wfCheck_group_eq, ZeroPeel.wfCheckB_cons_eq, ZeroPeel.wfCheckB_nil_eq,
    Bool.and_true, Bool.and_eq_true] at hwf
  obtain ⟨hFb, hSts⟩ := @matchAffineBody_wf rs GOuter (pushTypes [[affIvTy is32]] DOuter)
    is32 (affBoundEq is32 isLt bnd) stores body [] #[] ⟨rfl, fun _ h => by cases h⟩ hwf.1 hm
  have hBnd : checkArg GOuter (affIvTy is32) bnd = true := by
    cases is32 <;> exact hFb.2
  have hInit : checkArg GOuter (affIvTy is32) initArg = true := by
    have hkw := hwf.2
    rw [ZeroPeel.wfCheck_jump_eq, Bool.and_eq_true] at hkw
    dsimp only [checkArgs] at hkw; rw [Bool.and_true] at hkw
    exact hkw.2
  rw [ZeroPeel.wfCheck_group_eq, ZeroPeel.wfCheckB_cons_eq, ZeroPeel.wfCheckB_nil_eq,
    Bool.and_true, Bool.and_eq_true]
  refine ⟨hwf.1, ?_⟩
  dsimp only [mkAffineWideWrapper]
  rw [ZeroPeel.wfCheck_group_eq, ZeroPeel.wfCheckB_cons_eq, ZeroPeel.wfCheckB_nil_eq,
    Bool.and_true, Bool.and_eq_true]
  exact ⟨wfCheck_mkAffineWideBody is32 _ hBnd hSts,
    wfCheck_mkAffineEntryCheck is32 isLt initArg bnd stores _ hInit hBnd hSts⟩

/-! ## `CallsOk` (`widenAffine_callsOk`) -/

private def noCallExit {rs : List Ty} : TFlat rs → Bool
  | .let_ _ k | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k => noCallExit k
  | .jnz _ t e => noCallExit t && noCallExit e
  | .jump _ _ | .ret _ | .hlt => true
  | .call _ _ _ _ _ | .callTable _ _ _ _ _ | .callInd _ _ _ _ | .stackalloc _ _ _ _ _
  | .exit _ _ | .group _ _ => false

private theorem callsOk_of_noCallExit {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} : (tf : TFlat rs) → noCallExit tf = true → PassFlatKit.callsOkTF allowed exits tf
  | .let_ _ k, h => by rw [PassFlatKit.callsOkTF_let]; exact callsOk_of_noCallExit k h
  | .roAddr _ k, h | .fnAddr _ k, h => callsOk_of_noCallExit k h
  | .load _ _ k, h => by rw [PassFlatKit.callsOkTF_load]; exact callsOk_of_noCallExit k h
  | .store _ _ k, h => by rw [PassFlatKit.callsOkTF_store]; exact callsOk_of_noCallExit k h
  | .jnz _ t e, h => by
    dsimp only [noCallExit] at h; rw [Bool.and_eq_true] at h
    rw [PassFlatKit.callsOkTF_jnz]
    exact ⟨callsOk_of_noCallExit t h.1, callsOk_of_noCallExit e h.2⟩
  | .jump _ _, _ => by rw [PassFlatKit.callsOkTF_jump]; trivial
  | .ret _, _ => by rw [PassFlatKit.callsOkTF_ret]; trivial
  | .hlt, _ => by rw [PassFlatKit.callsOkTF_hlt]; trivial
  | .call _ _ _ _ _, h | .callTable _ _ _ _ _, h | .callInd _ _ _ _, h | .stackalloc _ _ _ _ _, h
  | .exit _ _, h | .group _ _, h => by cases h

private theorem noCallExit_mkAffStoreChain {rs : List Ty} (k : BitVec 32) (ptrLvl : Nat)
    (cont : Nat → Nat → TFlat rs) (hCont : ∀ d c, noCallExit (cont d c) = true) :
    ∀ r n d curLvl, noCallExit (mkAffStoreChain k ptrLvl r n d curLvl cont) = true
  | _, 0, _, _ => hCont _ _
  | r, n + 1, _, _ => by
    dsimp only [mkAffStoreChain]
    by_cases hr0 : (r == 0) = true
    · rw [ite_eq_left hr0]; exact noCallExit_mkAffStoreChain k ptrLvl cont hCont _ n _ _
    · rw [ite_eq_right hr0]; dsimp only [noCallExit]
      exact noCallExit_mkAffStoreChain k ptrLvl cont hCont _ n _ _

private theorem noCallExit_emitAffineStreams {rs : List Ty} (is32 : Bool) (u stepK i64Lvl : Nat) :
    ∀ rem curIdx d (cont : (dEnd : Nat) → Tup (Arg K) (rem.map fun _ => i64) → TFlat rs),
      (∀ dEnd a, noCallExit (cont dEnd a) = true) →
      noCallExit (emitAffineStreams is32 u stepK i64Lvl rem curIdx d cont) = true
  | [], _, _, cont, hC => hC _ ()
  | st :: rest, curIdx, d, cont, hC => by
    dsimp only [emitAffineStreams]
    cases st.off? <;>
      (dsimp only [noCallExit]
       exact noCallExit_mkAffStoreChain _ _ _ (fun _ _ =>
         noCallExit_emitAffineStreams is32 u stepK i64Lvl rest (curIdx + 1) _ _
           fun _ _ => hC _ _) _ u _ _)

private theorem noCallExit_mkAffPairChecks {rs : List Ty} (is32 : Bool)
    (initArg : Arg K (affIvTy is32)) :
    ∀ pairs d (cont : Nat → TFlat rs), (∀ d', noCallExit (cont d') = true) →
      noCallExit (mkAffPairChecks is32 initArg pairs d cont) = true
  | [], _, cont, hC => hC _
  | _ :: rest, _, cont, hC => by
    dsimp only [noCallExit, mkAffPairChecks]; rw [Bool.and_true]
    exact noCallExit_mkAffPairChecks is32 initArg rest _ cont hC

private theorem noCallExit_mkAffStreamBounds {rs : List Ty} (is32 : Bool)
    (initArg : Arg K (affIvTy is32)) (rem64Lvl init64Lvl : Nat) :
    ∀ stores d ivs (cont : Nat → TFlat rs), (∀ d', noCallExit (cont d') = true) →
      noCallExit (mkAffStreamBounds is32 initArg rem64Lvl init64Lvl stores d ivs cont) = true
  | [], _, _, cont, hC => noCallExit_mkAffPairChecks is32 initArg _ _ cont hC
  | st :: rest, _, _, cont, hC => by
    dsimp only [mkAffStreamBounds]
    cases st.off? <;>
      (dsimp only [noCallExit]; rw [Bool.and_true]
       exact noCallExit_mkAffStreamBounds is32 initArg rem64Lvl init64Lvl rest _ _ cont hC)

private theorem noCallExit_mkAffInitAndChecks {rs : List Ty} (is32 : Bool)
    (initArg : Arg K (affIvTy is32)) (rem64Lvl init32Lvl : Nat) :
    ∀ rem d (cont : (dEnd : Nat) → Tup (Arg K) (rem.map fun _ => i64) → TFlat rs),
      (∀ dEnd a, noCallExit (cont dEnd a) = true) →
      noCallExit (mkAffInitAndChecks is32 initArg rem64Lvl init32Lvl rem d cont) = true
  | [], _, cont, hC => hC _ ()
  | st :: rest, _, cont, hC => by
    dsimp only [mkAffInitAndChecks]
    have hR : ∀ (fCont : (dEnd : Nat) → Tup (Arg K) (rest.map fun _ => i64) → TFlat rs),
        (∀ dEnd a, noCallExit (fCont dEnd a) = true) →
        ∀ d, noCallExit (mkAffInitAndChecks is32 initArg rem64Lvl init32Lvl rest d fCont) = true :=
      fun fC hfC d => noCallExit_mkAffInitAndChecks is32 initArg rem64Lvl init32Lvl rest d fC hfC
    have hFin : ∀ k2 d,
        noCallExit (mkAffInitAndChecks is32 initArg rem64Lvl init32Lvl rest d fun dEnd restCurs =>
          cont dEnd (.var (dEnd - 1 - k2), restCurs)) = true :=
      fun k2 d => hR _ (fun _ _ => hC _ _) d
    let buildCurTF (d3 : Nat) (v0Arg : Arg K i32) : TFlat rs :=
      let afterMaxCheck (d4 : Nat) (v0Sh : Arg K i32) : TFlat rs :=
        .let_ (op1 (.zext 32 64) v0Sh) (let d5 := d4 + 1
          let afterSpan (d6 : Nat) (spanArg : Arg K i64) : TFlat rs :=
            .let_ (op2 (.add i64) (.var (d6 - 1 - d4)) spanArg)
              (.let_ (op2 (.cmp .ule i64 .bool (rfl : i64.mask = Ty.bool)) (.var 0)
                  (.imm 0xFFFFFFFF#64))
                (.jnz (.var 0)
                  (.let_ (op2 (.add i32) (shiftArgAbove 0 ((d6 + 2) - d3) v0Arg) (.imm st.k))
                    (.let_ (op1 (.zext 32 64) (.var 0))
                      (.let_ (op2 (.shl i64) (.var 0) (.imm 32#64))
                        (.let_ (op2 (.or i64) (.var ((d6 + 2) + 3 - 1 - d4)) (.var 0))
                          (mkAffInitAndChecks is32 initArg rem64Lvl init32Lvl rest ((d6 + 2) + 4)
                            fun dEnd restCurs =>
                              cont dEnd (.var (dEnd - 1 - ((d6 + 2) + 3)), restCurs))))))
                  (.jump (ts := [affIvTy is32]) 1 (tArgShift (d6 + 2) initArg, ()))))
          if st.k == 1#32 then afterSpan d5 (.var (d5 - 1 - rem64Lvl))
          else .let_ (op2 (.mul i64) (.var (d5 - 1 - rem64Lvl)) (.imm (BitVec.ofNat 64 st.k.toNat)))
            (afterSpan (d5 + 1) (.var 0)))
      if st.k == 1#32 then afterMaxCheck d3 v0Arg
      else .let_ (op2 (.cmp .ule i64 .bool (rfl : i64.mask = Ty.bool)) (.var (d3 - 1 - rem64Lvl))
          (.imm (BitVec.ofNat 64 ((2 ^ 32 - 1) / st.k.toNat))))
        (.jnz (.var 0) (afterMaxCheck (d3 + 1) (shiftArgAbove 0 1 v0Arg))
          (.jump (ts := [affIvTy is32]) 1 (tArgShift (d3 + 1) initArg, ())))
    have hBC : ∀ d3 v0, noCallExit (buildCurTF d3 v0) = true := by
      intro d3 v0
      by_cases hk1 : (st.k == 1#32) = true
      · dsimp only [buildCurTF]; rw [ite_eq_left hk1]; dsimp only [noCallExit]
        rw [ite_eq_left hk1]; dsimp only [noCallExit]; rw [Bool.and_true]; exact hFin _ _
      · dsimp only [buildCurTF]; rw [ite_eq_right hk1]; dsimp only [noCallExit]; rw [Bool.and_true]
        rw [ite_eq_right hk1]; dsimp only [noCallExit]; rw [Bool.and_true]; exact hFin _ _
    have hSC : ∀ d2 (t2 : Arg K i32), noCallExit (if st.c == 0#32 then buildCurTF d2 t2
        else .let_ (op2 (.add i32) t2 (.imm st.c)) (buildCurTF (d2 + 1) (.var 0))) = true := by
      intro d2 t2; by_cases hc0 : (st.c == 0#32) = true
      · rw [ite_eq_left hc0]; exact hBC _ _
      · rw [ite_eq_right hc0]; dsimp only [noCallExit]; exact hBC _ _
    have hSV : ∀ d1 (t1 : Arg K i32), noCallExit (match st.varIdx0? with
        | none => if st.c == 0#32 then buildCurTF d1 t1
          else .let_ (op2 (.add i32) t1 (.imm st.c)) (buildCurTF (d1 + 1) (.var 0))
        | some idx0 => .let_ (op2 (.add i32) t1 (.var (d1 + idx0)))
          (if st.c == 0#32 then buildCurTF (d1 + 1) (.var 0)
           else .let_ (op2 (.add i32) (.var 0) (.imm st.c))
             (buildCurTF (d1 + 2) (.var 0)))) = true := by
      intro d1 t1; cases st.varIdx0? <;> dsimp only [noCallExit] <;> exact hSC _ _
    by_cases hk0 : (st.k == 0#32) = true
    · rw [ite_eq_left hk0]; exact hSV _ _
    · rw [ite_eq_right hk0]
      by_cases hk1 : (st.k == 1#32) = true
      · rw [ite_eq_left hk1]; exact hSV _ _
      · rw [ite_eq_right hk1]; dsimp only [noCallExit]; exact hSV _ _

public theorem widenAffine_callsOk_core {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} {unrollN : Nat} {ts0 : List Ty} {body k res : TFlat rs}
    (hb : PassFlatKit.callsOkTF allowed exits body)
    (hw : widenAffine unrollN ts0 body k = some res) :
    PassFlatKit.callsOkTF allowed exits res := by
  obtain ⟨_, _, is32, isLt, initArg, bnd, stores, rfl, rfl, _, _, _, rfl⟩ :=
    widenAffine_eq_some hw
  simp only [PassFlatKit.callsOkTF_group, PassFlatKit.callsOkBs_cons, PassFlatKit.callsOkBs_nil]
  refine ⟨⟨hb, trivial⟩, ?_⟩
  dsimp only [mkAffineWideWrapper]
  simp only [PassFlatKit.callsOkTF_group, PassFlatKit.callsOkBs_cons, PassFlatKit.callsOkBs_nil]
  refine ⟨⟨callsOk_of_noCallExit _ ?_, trivial⟩, callsOk_of_noCallExit _ ?_⟩
  · dsimp only [mkAffineWideBody, noCallExit]; rw [Bool.and_true]
    cases is32 <;> exact noCallExit_emitAffineStreams _ _ _ _ _ _ _ _ fun _ _ => rfl
  · dsimp only [mkAffineEntryCheck]
    let finish (dEnd : Nat) : TFlat rs :=
      mkAffInitAndChecks is32 initArg (if is32 then 3 else 1) 5 stores dEnd fun dJump curs =>
        .jump (ts := affWideSig is32 stores) 0 (tArgShift dJump initArg, curs)
    have hAP : ∀ d a b c, noCallExit (if stores.length ≤ 1
        then mkAffInitAndChecks (rs := rs) is32 initArg a c stores d fun dJump curs =>
          .jump (ts := affWideSig is32 stores) 0 (tArgShift dJump initArg, curs)
        else mkAffStreamBounds (rs := rs) is32 initArg a b stores d [] fun dJump =>
          mkAffInitAndChecks (rs := rs) is32 initArg a c stores dJump fun dEnd curs =>
            .jump (ts := affWideSig is32 stores) 0 (tArgShift dEnd initArg, curs)) = true := by
      intro d a b c
      by_cases hsl : stores.length ≤ 1
      · rw [ite_eq_left hsl]
        exact noCallExit_mkAffInitAndChecks _ _ a c _ d _ fun _ _ => rfl
      · rw [ite_eq_right hsl]
        exact noCallExit_mkAffStreamBounds _ _ a b _ d [] _ fun _ =>
          noCallExit_mkAffInitAndChecks _ _ a c _ _ _ fun _ _ => rfl
    cases is32 <;> (dsimp only [noCallExit]; simp only [Bool.and_true]; exact hAP _ _ _ _)

end ZeroPeelAffine

end LeanQbe.T
