/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.MainLinkGen
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Examples.LeanKernel.Env.Decl
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclExtra
public import LeanQbe.T.Examples.LeanKernel.Env.Inductive
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveWp
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveWp2
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveWp3
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveWp6
import LeanQbe.T.InlineLemmas
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
import LeanQbe.T.Examples.LeanKernel.Core.Spec
import LeanQbe.T.Examples.LeanKernel.Core.Cert
import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
import LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
import LeanQbe.T.Examples.LeanKernel.Env.Spec
import LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
import LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Wave 4e `Env/Inductive` DFS Loop-WPs & Closed `69/69` `ModuleOkRoInd` (`Env/InductiveWp7`)

Architecture-isolated (`0` ISA imports, `0` `Accel/` imports, `XPost := False`, `<= std3`, `0`
`sorry`) FrameCalc V2.10 WP proofs completing the final `2` DFS-template functions of
`Env/Inductive.lean`:
1. `lk_ind_has_ind_occ` (`find_tpl` worklist DFS, `Inductive.lean:1242-1251`),
2. `lean__check_uniform_ind_occs` (`for_each_offset_tpl` worklist DFS, `Inductive.lean:943-1029`),
plus (once combined with `InductiveWp5` & `InductiveWp6`) the closed `ModuleOkRoInd` certificate
covering **100% (`69/69`) of `lkInd_fns`** and concrete finite `Mem 64` non-vacuity witnesses!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Env.InductiveWp7

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
open LeanQbe.T.Examples.LeanKernel.Core.Spec LeanQbe.T.Examples.LeanKernel.Core.Cert
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
  LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
  LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
  LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Decl LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclExtra
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Env.Inductive LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp LeanQbe.T.Examples.LeanKernel.Env.InductiveWp2
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp3 LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5
open scoped LeanQbe.T.FC

-- Architecture & Accel isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / Accel imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let bad := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.Examples.LeanKernel.Accel"
  if !bad.isEmpty then
    throwError "Env.InductiveWp7 leaked forbidden imports: {bad.toList}"

private theorem wp_unroll_acyc7 {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {body : Blocks Val Cont rs [ts]} {entry : Tup Cont [ts] → Expr Val Cont rs}
    (h : ∀ (J : Cont ts),
      (∀ xs m', wp Γ Q X (Blocks.get body .here xs) m' → J xs m') →
      wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [ts]) (fun _ => body) entry) m :=
  wp_unroll_group h

private theorem wp_mRd7 {t : Ty} {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {a : Arg Val i64} {a' : BitVec 64} {k : Val t → Mem 64 → Prop} {e : Val t → Expr Val Cont rs}
    {m : Mem 64} (hb : t.bytes ≤ 2 ^ 64) (ha : a' = a.val) (hs : mRd t a' k m)
    (h : ∀ v, k v m → wp Γ Q X (e v) m) :
    wp Γ Q X (.load t a e) m := by
  subst ha; rcases hs with ⟨v, R, hm, hk⟩; exact wp_load_cell hb hm (h v hk)

private theorem wp_mWr7 {t : Ty} {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {v : Arg Val t} {a : Arg Val i64} {a' : BitVec 64} {k : Mem 64 → Prop}
    {e : Expr Val Cont rs} {m : Mem 64} (hb : t.bytes ≤ 2 ^ 64) (ha : a' = a.val)
    (hs : mWr t a' v.val k m) (h : ∀ m', k m' → wp Γ Q X e m') :
    wp Γ Q X (.store v a e) m := by
  subst ha; rcases hs with ⟨old, R, hm, hk⟩
  exact wp_store_cell hb hm fun m' hm' => h m' (hk m' hm')

local macro "mrd7" hs:ident v:ident : tactic =>
  `(tactic| (fsteps_straight; refine wp_mRd7 (by decide) (by first | rfl | simp) $hs ?_;
             clear $hs; rintro $v $hs))

local macro "mwr7" hs:ident : tactic =>
  `(tactic| (fsteps_straight; refine wp_mWr7 (by decide) (by first | rfl | simp) $hs ?_;
             clear $hs; rintro _ $hs))

local macro "cs1_7" hsub:ident hs:ident v:ident : tactic =>
  `(tactic| (fsteps_straight; refine wp_cCall $hsub $hs ?_; clear $hs; rintro ⟨$v, ⟨⟩⟩ _ $hs))

local macro "cs0_7" hsub:ident hs:ident : tactic =>
  `(tactic| (fsteps_straight; refine wp_cCall $hsub $hs ?_; clear $hs; rintro ⟨⟩ _ $hs))

local macro "cdc7" hsub:ident hs:ident : tactic =>
  `(tactic| (fsteps_straight; refine wp_cCall $hsub $hs ?_; clear $hs; rintro _ _ $hs))

local macro "fg7" : tactic =>
  `(tactic| (fsteps_straight;
             repeat (refine wp_unroll_acyc7 ?_; intro _ _; fsteps_straight);
             fguard;
             repeat (first | fsteps_straight! | (refine wp_unroll_acyc7 ?_; intro _ _))))

local macro "fgn7" : tactic =>
  `(tactic| (fsteps_straight;
             try (refine wp_unroll_acyc7 ?_; intro _ _; fsteps_straight);
             fguard; fsteps_straight))

local macro "fga7" : tactic =>
  `(tactic| repeat (first | fsteps_straight! | (refine wp_unroll_acyc7 ?_; intro _ _) | fguard))

local macro "push1" hsub:ident hs:ident : tactic =>
  `(tactic| (cs1_7 $hsub $hs cTmp; mwr7 $hs; mwr7 $hs))

local macro "cb_ret0" j:ident h:ident : tactic =>
  `(tactic| (have := $j () _ $h; fga7; exact this))

local macro "cb_ret" j:ident v:term:max h:ident : tactic =>
  `(tactic| (have := $j $v _ $h; fga7; exact this))

local macro "cb_err" j:ident h:ident : tactic =>
  `(tactic| (fga7; mwr7 $h; have := $j false _ $h; fga7; exact this))

local macro "cnot7" h:ident : tactic =>
  `(tactic| (have := Decidable.of_not_not $h; subst this))

private theorem ne_zero_of_scalar7 {x : BitVec 64} (h : isTaggedScalar x = true) :
    x ≠ 0#64 := fun h0 => by subst h0; simp [isTaggedScalar] at h

private theorem bv64_and1_ne_of_scalar7 {x : BitVec 64} (h : isTaggedScalar x = true) :
    x &&& 1#64 ≠ 0#64 := by
  intro he; simp [isTaggedScalar, he] at h

private theorem bv64_and1_eq_of_not_scalar7 {x : BitVec 64} (h : isTaggedScalar x = false) :
    x &&& 1#64 = 0#64 :=
  Classical.byContradiction fun hne => by simp [isTaggedScalar, hne] at h

/-! ## 1. `lk_ind_has_ind_occ` (`find_tpl` Worklist DFS, `Inductive.lean:1242-1251`) -/

public section

/-- Push 1/2/3 child `(expr, off)` frames onto `stk` at `top1` for `find_tpl`/`for_each_offset`. -/
@[expose] def lkDfsPushChildren (Γc : Env) (cur off : BitVec 64) (tag : BitVec 32)
    (stk top1 : BitVec 64) (K : BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  if tag = 10#32 then
    (cGet Γc cur 1#32 fun c1 =>
    mWr64 (stk + (top1 <<< (1 : Nat)) * 8#64) c1 <|
    mWr64 (stk + ((top1 <<< (1 : Nat)) + 1#64) * 8#64) off <| K (top1 + 1#64)) m
  else if tag = 11#32 then
    (cGet Γc cur 2#32 fun c2 =>
    mWr64 (stk + (top1 <<< (1 : Nat)) * 8#64) c2 <|
    mWr64 (stk + ((top1 <<< (1 : Nat)) + 1#64) * 8#64) off <| K (top1 + 1#64)) m
  else if tag = 5#32 then
    (cGet Γc cur 1#32 fun c1 =>
    mWr64 (stk + (top1 <<< (1 : Nat)) * 8#64) c1 <|
    mWr64 (stk + ((top1 <<< (1 : Nat)) + 1#64) * 8#64) off <|
    let t2 := top1 + 1#64
    cGet Γc cur 0#32 fun c0 =>
    mWr64 (stk + (t2 <<< (1 : Nat)) * 8#64) c0 <|
    mWr64 (stk + ((t2 <<< (1 : Nat)) + 1#64) * 8#64) off <| K (t2 + 1#64)) m
  else if tag = 6#32 ∨ tag = 7#32 then
    (cGet Γc cur 2#32 fun c2 =>
    mWr64 (stk + (top1 <<< (1 : Nat)) * 8#64) c2 <|
    mWr64 (stk + ((top1 <<< (1 : Nat)) + 1#64) * 8#64) (off + 1#64) <|
    let t2 := top1 + 1#64
    cGet Γc cur 1#32 fun c1 =>
    mWr64 (stk + (t2 <<< (1 : Nat)) * 8#64) c1 <|
    mWr64 (stk + ((t2 <<< (1 : Nat)) + 1#64) * 8#64) off <| K (t2 + 1#64)) m
  else if tag = 8#32 then
    (cGet Γc cur 3#32 fun c3 =>
    mWr64 (stk + (top1 <<< (1 : Nat)) * 8#64) c3 <|
    mWr64 (stk + ((top1 <<< (1 : Nat)) + 1#64) * 8#64) (off + 1#64) <|
    let t2 := top1 + 1#64
    cGet Γc cur 2#32 fun c2 =>
    mWr64 (stk + (t2 <<< (1 : Nat)) * 8#64) c2 <|
    mWr64 (stk + ((t2 <<< (1 : Nat)) + 1#64) * 8#64) off <|
    let t3 := t2 + 1#64
    cGet Γc cur 1#32 fun c1 =>
    mWr64 (stk + (t3 <<< (1 : Nat)) * 8#64) c1 <|
    mWr64 (stk + ((t3 <<< (1 : Nat)) + 1#64) * 8#64) off <| K (t3 + 1#64)) m
  else K top1 m

/-- Stack-grow + child-push tail of `find_tpl` / `for_each_offset_tpl`. -/
@[expose] def lkDfsGrowAndPush (Γc : Env) (rt cur off : BitVec 64) (tag : BitVec 32)
    (cap stk top1 : BitVec 64) (Koom : BitVec 64 → Mem 64 → Prop)
    (Knext : BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  if tag.ule 4#32 = true ∨ tag = 9#32 then Knext cap stk top1 m
  else if cap.ult (top1 + 3#64) = true then
    let ncap := (cap <<< (1 : Nat)) + 3#64
    if ncap.ule cap = true ∨ (0x01000000#64 : BitVec 64).ult ncap = true then Koom stk m
    else
      cCall1 Γc "c0_mheap_realloc" t3 i64 (rt, stk, ncap <<< (4 : Nat), ()) (fun np m1 =>
        if np = 0#64 then Koom stk m1
        else lkDfsPushChildren Γc cur off tag np top1 (Knext ncap np) m1) m
  else lkDfsPushChildren Γc cur off tag stk top1 (Knext cap stk) m

/-- Post-loop teardown of `lk_ind_has_ind_occ`'s inlined `find_tpl`. -/
@[expose] def lkHasIndOccExit (Γc : Env) (rt ps stk found : BitVec 64) (oom : BitVec 32)
    (Q : Post [i32]) : Mem 64 → Prop :=
  let r : BitVec 64 := if oom ≠ 0#32 then 2#64 else found
  let res : BitVec 32 := if r = 2#64 then 2#32 else if r ≠ 0#64 then 1#32 else 0#32
  cFree Γc rt stk <| cCall0 Γc "lk_pset_destroy" t2 (rt, ps, ()) <| cFree Γc rt ps fun m =>
    Q (res, ()) m

/-- Post-cache step of `lk_ind_has_ind_occ`'s inlined `find_tpl`. -/
@[expose] def lkHasIndOccAfterCache (Γc : Env) (rt st ps cur off : BitVec 64) (tag : BitVec 32)
    (cap stk top1 : BitVec 64) (Q : Post [i32])
    (Knext : BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop) : Mem 64 → Prop :=
  cCall1 Γc "lk_ind_is_ind_occ" t2 i32 (st, cur, ()) fun occ m1 =>
    if occ ≠ 0#32 then lkHasIndOccExit Γc rt ps stk cur 0#32 Q m1
    else
      lkDfsGrowAndPush Γc rt cur off tag cap stk top1
        (fun stkE => lkHasIndOccExit Γc rt ps stkE 0#64 1#32 Q) Knext m1

/-- Bounded CPS DFS loop of `lk_ind_has_ind_occ` (`find_tpl`). -/
@[expose] def lkHasIndOccLoop (Γc : Env) (rt st ps : BitVec 64) (Q : Post [i32]) :
    Nat → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop
  | fuel, cap, stk, top, m =>
    if top = 0#64 then lkHasIndOccExit Γc rt ps stk 0#64 0#32 Q m
    else match fuel with
      | 0 => False
      | fuel' + 1 =>
        let top1 := top - 1#64
        let Knext c s t := lkHasIndOccLoop Γc rt st ps Q fuel' c s t
        (mRd64 (stk + (top1 <<< (1 : Nat)) * 8#64) fun cur =>
        mRd64 (stk + ((top1 <<< (1 : Nat)) + 1#64) * 8#64) fun off =>
        cTag Γc cur fun tag m1 =>
          if tag = 4#32 ∨ tag = 0#32 ∨ tag = 3#32 then
            cCall1 Γc "lk_ind_is_ind_occ" t2 i32 (st, cur, ()) (fun occ m2 =>
              if occ ≠ 0#32 then lkHasIndOccExit Γc rt ps stk cur 0#32 Q m2
              else Knext cap stk top1 m2) m1
          else
            cCall1 Γc "lk_is_likely_unshared" t1 i32 (cur, ()) (fun unsh m2 =>
              if unsh = 0#32 then
                cCall1 Γc "lk_pset_insert" t4 i32 (rt, ps, cur, off, ()) (fun ins m3 =>
                  if ins = 2#32 then lkHasIndOccExit Γc rt ps stk 0#64 1#32 Q m3
                  else if ins = 0#32 then Knext cap stk top1 m3
                  else lkHasIndOccAfterCache Γc rt st ps cur off tag cap stk top1 Q Knext m3) m2
              else lkHasIndOccAfterCache Γc rt st ps cur off tag cap stk top1 Q Knext m2) m1) m

/-- Exact WP contract for `lk_ind_has_ind_occ(st, t)` (`Inductive.lean:1242`). -/
@[expose] def lkIndHasIndOccSpec (Γc : Env) : Spec t2 [i32] :=
  fun (st, t, ()) m Q _ =>
    mRd64 st (fun rt =>
    cMalloc Γc rt 24#64 fun ps m1 =>
      if ps = 0#64 then Q (2#32, ()) m1
      else
        cCall0 Γc "lk_pset_init" t1 (ps, ())
          (cMalloc Γc rt 512#64 fun stk0 m2 =>
            if stk0 = 0#64 then
              cCall0 Γc "lk_pset_destroy" t2 (rt, ps, ())
                (cFree Γc rt ps fun m3 => Q (2#32, ()) m3) m2
            else
              (mWr64 stk0 t <| mWr64 (stk0 + 8#64) 0#64 <|
                mFuel fun fuel => lkHasIndOccLoop Γc rt st ps Q fuel 32#64 stk0 1#64) m2) m1) m

theorem lk_ind_has_ind_occ_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkIndHasIndOccSpec Γc xs m Q X →
      Func.wp Γ lk_ind_has_ind_occ.body xs m Q X := by
  dsimp [lk_ind_has_ind_occ]; rintro ⟨st, t, ⟨⟩⟩ m Q X hs
  unfold Func.wp lk_ind_has_ind_occ_body; dsimp only [lkIndHasIndOccSpec] at hs
  mrd7 hs rt; fsteps_straight
  refine wp_join_state1 (α := BitVec 64) (t := i64) (fun x => x)
    (fun found m' =>
      Q (if found = 2#64 then 2#32 else if found ≠ 0#64 then 1#32 else 0#32, ()) m')
    (fun _Jf found m' hF => ?_) (fun Jf hJf => ?_)
  · by_cases hf2 : found = 2#64
    · rw [ite_eq_left hf2] at hF; subst hf2; fga7; exact hF
    rw [ite_eq_right hf2] at hF; fgn7
    refine wp_join_state1 (α := BitVec 32) (t := i32) (fun x => x)
      (fun rc m1 => Q (rc, ()) m1) (fun _Jr _ _ hQ => by fsteps_straight; exact hQ)
      (fun Jr hJr => ?_)
    by_cases hf0 : found ≠ 0#64
    · rw [ite_eq_left hf0] at hF; have := hJr 1#32 _ hF; clear hJr; fga7; exact this
    · rw [ite_eq_right hf0] at hF; cnot7 hf0; have := hJr 0#32 _ hF; clear hJr; fga7; exact this
  · cs1_7 hsub hs ps
    by_cases hps0 : ps = 0#64
    · rw [ite_eq_left hps0] at hs; subst hps0
      have := hJf 2#64 _ (by simpa using hs); clear hJf; fga7; exact this
    rw [ite_eq_right hps0] at hs; fg7
    cs0_7 hsub hs; cs1_7 hsub hs stk0
    by_cases hs0 : stk0 = 0#64
    · rw [ite_eq_left hs0] at hs; subst hs0; fg7
      cs0_7 hsub hs; cs0_7 hsub hs
      have := hJf 2#64 _ (by simpa using hs); clear hJf; fsteps_straight; exact this
    rw [ite_eq_right hs0] at hs; fg7; mwr7 hs; mwr7 hs
    rcases hs with ⟨fuel0, hLoop0⟩; fsteps_straight
    refine wp_join_state (ts := [i64, i64, i64, i64, i32])
      (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32)
      (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2, ()))
      (fun s m' => lkHasIndOccExit Γc rt ps s.2.1 s.2.2.2.1 s.2.2.2.2 Q m')
      (fun _Je ⟨_, stkE, _, fndE, oomE⟩ m' hEx => ?_) (fun Je hJe => ?_)
    · dsimp only [lkHasIndOccExit] at hEx
      cs0_7 hsub hEx; cs0_7 hsub hEx; cs0_7 hsub hEx; fsteps_straight
      refine wp_join_state1 (α := BitVec 64) (t := i64) (fun x => x)
        (fun r m1 =>
          Q (if r = 2#64 then 2#32 else if r ≠ 0#64 then 1#32 else 0#32, ()) m1)
        (fun _Jr r m1 hR => hJf r m1 hR) (fun Jr hJr => ?_)
      by_cases hoo : oomE ≠ 0#32
      · rw [ite_eq_left hoo] at hEx
        have := hJr 2#64 _ (by simpa only [↓reduceIte] using hEx)
        clear hJr hJf; fga7; exact this
      · rw [ite_eq_right hoo] at hEx; cnot7 hoo
        have := hJr fndE _ hEx; clear hJr hJf; fga7; exact this
    · refine wp_while_record (ts := [i64, i64, i64])
        (α := BitVec 64 × BitVec 64 × BitVec 64 × Nat)
        (fun s => (s.1, s.2.1, s.2.2.1, ())) (fun s => s.2.2.2) (fun _ => True)
        (fun s m' => lkHasIndOccLoop Γc rt st ps Q s.2.2.2 s.1 s.2.1 s.2.2.1 m')
        emp (fun _L hL => hL (32#64, stk0, 1#64, fuel0) _ trivial
          (by rw [sep_emp]; exact hLoop0))
        fun _L ⟨cap, stk, top, fuel⟩ m1 _ hInv ih => ?_
      rw [sep_emp] at hInv; unfold lkHasIndOccLoop at hInv
      by_cases ht0 : top = 0#64
      · rw [ite_eq_left ht0] at hInv; subst ht0
        have := hJe (cap, stk, 0#64, 0#64, 0#32) _ hInv
        clear ih hJe hJf; fga7; exact this
      rw [ite_eq_right ht0] at hInv
      cases fuel with
      | zero => exact False.elim hInv
      | succ fuel' =>
        have htPos : 0 < top.toNat := by
          cases Nat.eq_zero_or_pos top.toNat with
          | inl hz => exact absurd (BitVec.eq_of_toNat_eq hz) ht0
          | inr hp => exact hp
        let top1 := top - 1#64
        let Knext c s t' := lkHasIndOccLoop Γc rt st ps Q fuel' c s t'
        fgn7; mrd7 hInv cur; mrd7 hInv off; cs1_7 hsub hInv tag; fsteps_straight
        refine wp_join_state0 (α := Unit)
          (fun _ m' =>
            cCall1 Γc "lk_ind_is_ind_occ" t2 i32 (st, cur, ()) (fun occ m2 =>
              if occ ≠ 0#32 then lkHasIndOccExit Γc rt ps stk cur 0#32 Q m2
              else Knext cap stk top1 m2) m')
          (fun _Jlf _ m' hPred => ?_) (fun Jlf hJlf => ?_)
        · cs1_7 hsub hPred occ
          by_cases ho : occ ≠ 0#32
          · rw [ite_eq_left ho] at hPred
            have := hJe (cap, stk, top1, cur, 0#32) _ hPred
            clear ih hJe hJf; fga7; exact this
          · rw [ite_eq_right ho] at hPred; cnot7 ho
            have := ih (cap, stk, top1, fuel') _ (by dsimp only; omega) trivial
              (by rw [sep_emp]; exact hPred)
            clear ih hJe hJf; fga7; exact this
        · by_cases hleaf : tag = 4#32 ∨ tag = 0#32 ∨ tag = 3#32
          · rw [ite_eq_left hleaf] at hInv
            have := hJlf () _ hInv; clear hJlf ih hJe hJf
            rcases hleaf with rfl | rfl | rfl <;> (fga7; exact this)
          rw [ite_eq_right hleaf] at hInv
          have ⟨ht4, ht0', ht3⟩ : tag ≠ 4#32 ∧ tag ≠ 0#32 ∧ tag ≠ 3#32 :=
            ⟨fun h => hleaf (Or.inl h), fun h => hleaf (Or.inr (Or.inl h)),
             fun h => hleaf (Or.inr (Or.inr h))⟩
          fgn7; fgn7; fgn7
          refine wp_join_state1 (α := Unit) (t := i32) (fun _ => 0#32)
            (fun _ m' => lkHasIndOccAfterCache Γc rt st ps cur off tag cap stk top1 Q Knext m')
            (fun _Jc _ m' hAC => ?_) (fun Jc hJc => ?_)
          · dsimp only [lkHasIndOccAfterCache] at hAC
            cs1_7 hsub hAC occ
            by_cases ho : occ ≠ 0#32
            · rw [ite_eq_left ho] at hAC
              have := hJe (cap, stk, top1, cur, 0#32) _ hAC
              clear ih hJe hJf; fga7; exact this
            rw [ite_eq_right ho] at hAC; cnot7 ho; fg7
            dsimp only [lkDfsGrowAndPush] at hAC
            by_cases hskip : tag.ule 4#32 = true ∨ tag = 9#32
            · rw [ite_eq_left hskip] at hAC
              have := ih (cap, stk, top1, fuel') _ (by dsimp only; omega) trivial
                (by rw [sep_emp]; exact hAC)
              clear ih hJe hJf
              rcases hskip with hle4 | rfl
              · have hle4' : tag.toNat ≤ 4 := by simpa [BitVec.ule] using hle4
                fga7; exact this
              · fga7; exact this
            rw [ite_eq_right hskip] at hAC
            have ⟨hgt4, hne9⟩ := not_or.mp hskip
            have hgt4' : ¬ tag.toNat ≤ 4 := by simpa [BitVec.ule] using hgt4
            fgn7; fgn7
            refine wp_join_state (ts := [i64, i64, i32]) (α := BitVec 64 × BitVec 64)
              (fun s => (s.1, s.2, 0#32, ()))
              (fun s m2 => lkDfsPushChildren Γc cur off tag s.2 top1 (Knext s.1 s.2) m2)
              (fun _Jg ⟨cap', stk'⟩ m2 hPush => ?_) (fun Jg hJg => ?_)
            · dsimp only [lkDfsPushChildren] at hPush; fsteps_straight
              let DoneP (xs : Tup Val [i64]) (m' : Mem 64) : Prop := Knext cap' stk' xs.1 m'
              refine wp_join_group DoneP
                (fun _ ⟨nt, ⟨⟩⟩ m' hk =>
                  ih (cap', stk', nt, fuel') m' (by dsimp only; omega) trivial
                    (by rw [sep_emp]; exact hk))
                (fun Jd hJd => ?_)
              by_cases ht10 : tag = 10#32
              · rw [ite_eq_left ht10] at hPush; subst ht10; fgn7
                push1 hsub hPush; fsteps_straight; exact hJd (top1 + 1#64, ()) _ hPush
              rw [ite_eq_right ht10] at hPush; fgn7
              refine wp_join_group DoneP (fun _ xs m' h => hJd xs m' h) fun Jd hJd => ?_
              by_cases ht11 : tag = 11#32
              · rw [ite_eq_left ht11] at hPush; subst ht11; fgn7
                push1 hsub hPush; fsteps_straight; exact hJd (top1 + 1#64, ()) _ hPush
              rw [ite_eq_right ht11] at hPush; fgn7
              refine wp_join_group DoneP (fun _ xs m' h => hJd xs m' h) fun Jd hJd => ?_
              by_cases ht5 : tag = 5#32
              · rw [ite_eq_left ht5] at hPush; subst ht5; fgn7
                push1 hsub hPush; push1 hsub hPush; fsteps_straight
                exact hJd (top1 + 1#64 + 1#64, ()) _ hPush
              rw [ite_eq_right ht5] at hPush; fgn7
              refine wp_join_group DoneP (fun _ xs m' h => hJd xs m' h) fun Jd hJd => ?_
              refine wp_join_state0 (α := Unit)
                (fun _ m3 =>
                  (cGet Γc cur 2#32 fun c2 =>
                  mWr64 (stk' + (top1 <<< (1 : Nat)) * 8#64) c2 <|
                  mWr64 (stk' + ((top1 <<< (1 : Nat)) + 1#64) * 8#64) (off + 1#64) <|
                  let t2 := top1 + 1#64
                  cGet Γc cur 1#32 fun c1 =>
                  mWr64 (stk' + (t2 <<< (1 : Nat)) * 8#64) c1 <|
                  mWr64 (stk' + ((t2 <<< (1 : Nat)) + 1#64) * 8#64) off <|
                  Knext cap' stk' (t2 + 1#64)) m3)
                (fun _Jlp _ m3 hLp => ?_) (fun Jlp hJlp => ?_)
              · push1 hsub hLp; push1 hsub hLp; fsteps_straight
                exact hJd (top1 + 1#64 + 1#64, ()) _ hLp
              · by_cases ht67 : tag = 6#32 ∨ tag = 7#32
                · rw [ite_eq_left ht67] at hPush
                  have := hJlp () _ hPush; clear hJlp hJd ih hJe hJf
                  rcases ht67 with rfl | rfl <;> (fga7; exact this)
                rw [ite_eq_right ht67] at hPush
                have ⟨ht6, ht7⟩ := not_or.mp ht67; fgn7; fgn7
                refine wp_join_group DoneP (fun _ xs m' h => hJd xs m' h) fun Jd hJd => ?_
                by_cases ht8 : tag = 8#32
                · rw [ite_eq_left ht8] at hPush; subst ht8; fgn7
                  push1 hsub hPush; push1 hsub hPush; push1 hsub hPush; fsteps_straight
                  exact hJd (top1 + 1#64 + 1#64 + 1#64, ()) _ hPush
                · rw [ite_eq_right ht8] at hPush
                  have := hJd (top1, ()) _ hPush; clear hJd hJlp ih hJe hJf; fga7; exact this
            · by_cases hgr : cap.ult (top1 + 3#64) = true
              · rw [ite_eq_left hgr] at hAC
                have hgr' : cap.toNat < (top1 + 3#64).toNat := by simpa [BitVec.ult] using hgr
                let ncap := (cap <<< (1 : Nat)) + 3#64
                by_cases hof : ncap.ule cap = true ∨ (0x01000000#64 : BitVec 64).ult ncap = true
                · rw [ite_eq_left hof] at hAC
                  have := hJe (cap, stk, top1, 0#64, 1#32) _ hAC
                  clear ih hJe hJf hJg
                  rcases hof with h1 | h2
                  · have h1' : (cap <<< 1 + 3#64).toNat ≤ cap.toNat := by
                      simpa [BitVec.ule, ncap] using h1
                    fga7; exact this
                  · have h2' : 16777216 < (cap <<< 1 + 3#64).toNat := by
                      simpa [BitVec.ult, BitVec.toNat_ofNat, ncap] using h2
                    by_cases h1 : (cap <<< 1 + 3#64).toNat ≤ cap.toNat <;> (fga7; exact this)
                rw [ite_eq_right hof] at hAC
                have ⟨h1, h2⟩ := not_or.mp hof
                have h1' : ¬ (cap <<< 1 + 3#64).toNat ≤ cap.toNat := by
                  simpa [BitVec.ule, ncap] using h1
                have h2' : ¬ 16777216 < (cap <<< 1 + 3#64).toNat := by
                  simpa [BitVec.ult, BitVec.toNat_ofNat, ncap] using h2
                fga7; cs1_7 hsub hAC np
                by_cases hnp : np = 0#64
                · rw [ite_eq_left hnp] at hAC; subst hnp
                  have := hJe (cap, stk, top1, 0#64, 1#32) _ hAC
                  clear ih hJe hJf hJg; fga7; exact this
                · rw [ite_eq_right hnp] at hAC
                  have := hJg (ncap, np) _ hAC
                  clear ih hJe hJf hJg; fga7; exact this
              · rw [ite_eq_right hgr] at hAC
                have hgr' : ¬ cap.toNat < (top1 + 3#64).toNat := by simpa [BitVec.ult] using hgr
                have := hJg (cap, stk) _ hAC
                clear ih hJe hJf hJg; fga7; exact this
          · cs1_7 hsub hInv unsh
            by_cases hu : unsh = 0#32
            · rw [ite_eq_left hu] at hInv; subst hu; fg7; cs1_7 hsub hInv ins
              by_cases hi2 : ins = 2#32
              · rw [ite_eq_left hi2] at hInv; subst hi2
                have := hJe (cap, stk, top1, 0#64, 1#32) _ hInv
                clear ih hJe hJf hJc; fga7; exact this
              rw [ite_eq_right hi2] at hInv
              by_cases hi0 : ins = 0#32
              · rw [ite_eq_left hi0] at hInv; subst hi0
                have := ih (cap, stk, top1, fuel') _
                  (by dsimp only; omega) trivial (by rw [sep_emp]; exact hInv)
                clear ih hJe hJf hJc; fga7; exact this
              rw [ite_eq_right hi0] at hInv
              have := hJc () _ hInv; clear ih hJe hJf hJc; fga7; exact this
            · rw [ite_eq_right hu] at hInv
              have := hJc () _ hInv; clear ih hJe hJf hJc; fga7; exact this

/-! ## 2. `lean__check_uniform_ind_occs` (`for_each_offset_tpl`, `Inductive.lean:943-1029`) -/

/-- Inner `while (k > 0)` bvar-argument check loop of `check_uniform_ind_occs`'s lambda. -/
@[expose] def lkUnifBVarLoop (Γc : Env) (ctx offset : BitVec 64)
    (K : Bool → Mem 64 → Prop) : Nat → BitVec 64 → BitVec 64 → Mem 64 → Prop
  | n, cur, k, m =>
    if k = 0#64 then K false m
    else match n with
      | 0 => False
      | n' + 1 =>
        (cGet Γc cur 1#32 fun arg =>
        let want := offset - k
        cTag Γc arg fun atg m1 =>
          if atg ≠ 0#32 then mWr32 (ctx + 32#64) 7#32 (K false) m1
          else
            (cGet Γc arg 0#32 fun bidx =>
            cCall1 Γc "lk_is_scalar" t1 i32 (bidx, ()) fun bsc m2 =>
              if bsc = 0#32 then mWr32 (ctx + 32#64) 7#32 (K false) m2
              else
                cCall1 Γc "lk_unbox" t1 i64 (bidx, ()) (fun bu m3 =>
                  if bu ≠ want then mWr32 (ctx + 32#64) 7#32 (K false) m3
                  else
                    cGet Γc cur 0#32 (fun fnCur =>
                      lkUnifBVarLoop Γc ctx offset K n' fnCur (k - 1#64)) m3) m2) m1) m

/-- Lambda callback `[ctx](u64 t, u64 offset) -> bool` of `lean__check_uniform_ind_occs`. -/
@[expose] def lkUnifCallback (Γc : Env) (rt ctx t offset : BitVec 64)
    (K : Bool → Mem 64 → Prop) : Mem 64 → Prop :=
  mRd32 (ctx + 32#64) fun err0 m0 =>
    if err0 ≠ 0#32 then K false m0
    else
      (cCall1 Γc "lk_expr_get_app_fn" t1 i64 (t, ()) fun fn =>
      cTag Γc fn fun ftg m1 =>
        if ftg ≠ 4#32 then K true m1
        else
          (mRd64 ctx fun pool =>
          mRd64 (ctx + 8#64) fun names =>
          cGet Γc fn 0#32 fun fnNm =>
          cCall1 Γc "ind_name_in_vec" t3 i32 (pool, names, fnNm, ()) fun inV m2 =>
            if inV = 0#32 then K true m2
            else
              (cCall1 Γc "lk_expr_get_app_num_args" t1 i64 (t, ()) fun nargs =>
              mRd64 (ctx + 16#64) fun np1 m3 =>
                if np1.ult nargs = true then K true m3
                else
                  (mRd64 (ctx + 16#64) fun np2 m4 =>
                    if nargs ≠ np2 then mWr32 (ctx + 32#64) 7#32 (K false) m4
                    else
                      (mRd64 (ctx + 16#64) fun np3 m5 =>
                        if offset.ult np3 = true then mWr32 (ctx + 32#64) 7#32 (K false) m5
                        else
                          (mRd64 ctx fun pool2 =>
                          cGet Γc fn 1#32 fun fnLvls =>
                          mRd64 (ctx + 24#64) fun cLvls =>
                          cCall1 Γc "lk_level_list_eq" t4 i32 (rt, pool2, fnLvls, cLvls, ())
                            fun leq m6 =>
                            if leq = 2#32 then mWr32 (ctx + 32#64) 1#32 (K false) m6
                            else if leq = 0#32 then mWr32 (ctx + 32#64) 7#32 (K false) m6
                            else
                              mRd64 (ctx + 16#64) (fun k0 =>
                                mFuel fun nb => lkUnifBVarLoop Γc ctx offset K nb t k0) m6)
                        m5) m4) m3) m2) m1) m0

/-- Post-loop teardown of `for_each_offset_tpl` inside `lean__check_uniform_ind_occs`. -/
@[expose] def lkUnifForEachExit (Γc : Env) (rt ps stk : BitVec 64) (oom : BitVec 32)
    (K : BitVec 32 → Mem 64 → Prop) : Mem 64 → Prop :=
  cFree Γc rt stk <| cCall0 Γc "lk_pset_destroy" t2 (rt, ps, ()) <| cFree Γc rt ps fun m =>
    K (if oom ≠ 0#32 then 2#32 else 0#32) m

/-- Post-cache step of `for_each_offset_tpl` inside `lean__check_uniform_ind_occs`. -/
@[expose] def lkUnifForEachAfterCache (Γc : Env) (rt ctx ps cur off : BitVec 64) (tag : BitVec 32)
    (cap stk top1 : BitVec 64) (Kfe : BitVec 32 → Mem 64 → Prop)
    (Knext : BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop) : Mem 64 → Prop :=
  lkUnifCallback Γc rt ctx cur off fun descend m1 =>
    if descend = false then Knext cap stk top1 m1
    else
      lkDfsGrowAndPush Γc rt cur off tag cap stk top1
        (fun stkE => lkUnifForEachExit Γc rt ps stkE 1#32 Kfe) Knext m1

/-- Bounded CPS DFS loop of `for_each_offset_tpl` inside `lean__check_uniform_ind_occs`. -/
@[expose] def lkUnifForEachLoop (Γc : Env) (rt ctx ps : BitVec 64)
    (Kfe : BitVec 32 → Mem 64 → Prop) :
    Nat → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop
  | fuel, cap, stk, top, m =>
    if top = 0#64 then lkUnifForEachExit Γc rt ps stk 0#32 Kfe m
    else match fuel with
      | 0 => False
      | fuel' + 1 =>
        let top1 := top - 1#64
        let Knext c s t' := lkUnifForEachLoop Γc rt ctx ps Kfe fuel' c s t'
        (mRd64 (stk + (top1 <<< (1 : Nat)) * 8#64) fun cur =>
        mRd64 (stk + ((top1 <<< (1 : Nat)) + 1#64) * 8#64) fun off =>
        cTag Γc cur fun tag m1 =>
          if tag = 4#32 ∨ tag = 0#32 ∨ tag = 3#32 then
            lkUnifCallback Γc rt ctx cur off (fun _ => Knext cap stk top1) m1
          else
            cCall1 Γc "lk_is_likely_unshared" t1 i32 (cur, ()) (fun unsh m2 =>
              if unsh = 0#32 then
                cCall1 Γc "lk_pset_insert" t4 i32 (rt, ps, cur, off, ()) (fun ins m3 =>
                  if ins = 2#32 then lkUnifForEachExit Γc rt ps stk 1#32 Kfe m3
                  else if ins = 0#32 then Knext cap stk top1 m3
                  else lkUnifForEachAfterCache Γc rt ctx ps cur off tag cap stk top1 Kfe
                    Knext m3) m2
              else lkUnifForEachAfterCache Γc rt ctx ps cur off tag cap stk top1 Kfe
                Knext m2) m1) m

/-- Full `for_each_offset_tpl(rt, ct, [ctx] ...)` CPS contract. -/
@[expose] def lkUnifForEachSpec (Γc : Env) (rt ctx ct : BitVec 64)
    (Kfe : BitVec 32 → Mem 64 → Prop) : Mem 64 → Prop :=
  cMalloc Γc rt 24#64 fun ps m1 =>
    if ps = 0#64 then Kfe 2#32 m1
    else
      cCall0 Γc "lk_pset_init" t1 (ps, ())
        (cMalloc Γc rt 512#64 fun stk0 m2 =>
          if stk0 = 0#64 then
            cCall0 Γc "lk_pset_destroy" t2 (rt, ps, ())
              (cFree Γc rt ps fun m3 => Kfe 2#32 m3) m2
          else
            (mWr64 stk0 ct <| mWr64 (stk0 + 8#64) 0#64 <|
              mFuel fun fuel => lkUnifForEachLoop Γc rt ctx ps Kfe fuel 32#64 stk0 1#64) m2) m1

/-- Inner ctor loop (`while (cs.is_cons() && ctx->err == 0)`) of `check_uniform_ind_occs`. -/
@[expose] def lkUnifCtorLoop (Γc : Env) (rt ctx : BitVec 64) (K : Mem 64 → Prop) :
    Nat → BitVec 64 → Mem 64 → Prop
  | 0, cs, m =>
    ((cs = 0#64 ∨ isTaggedScalar cs = true) ∧ K m) ∨
    (cs ≠ 0#64 ∧ isTaggedScalar cs = false ∧
      mRd32 (ctx + 32#64) (fun err m1 => err ≠ 0#32 ∧ K m1) m)
  | n + 1, cs, m =>
    cs ≠ 0#64 ∧ isTaggedScalar cs = false ∧
    mRd32 (ctx + 32#64) (fun err m0 =>
      err = 0#32 ∧
      (cCall1 Γc "lk_list_head" t1 i64 (cs, ()) fun cd =>
      cCall1 Γc "lk_ctor_decl_type" t1 i64 (cd, ()) fun ct =>
      lkUnifForEachSpec Γc rt ctx ct fun fe m1 =>
        let kTail := cCall1 Γc "lk_list_tail" t1 i64 (cs, ()) fun nxt =>
          lkUnifCtorLoop Γc rt ctx K n nxt
        if fe = 2#32 then
          mRd32 (ctx + 32#64) (fun e2 m2 =>
            if e2 = 0#32 then mWr32 (ctx + 32#64) 1#32 kTail m2 else kTail m2) m1
        else kTail m1) m0) m

/-- Outer type loop (`while (it_list.is_cons() && ctx->err == 0)`) of `check_uniform_ind_occs`. -/
@[expose] def lkUnifTypesLoop (Γc : Env) (rt ctx : BitVec 64) (K : Mem 64 → Prop) :
    Nat → BitVec 64 → Mem 64 → Prop
  | 0, ts, m =>
    ((ts = 0#64 ∨ isTaggedScalar ts = true) ∧ K m) ∨
    (ts ≠ 0#64 ∧ isTaggedScalar ts = false ∧
      mRd32 (ctx + 32#64) (fun err m1 => err ≠ 0#32 ∧ K m1) m)
  | n + 1, ts, m =>
    ts ≠ 0#64 ∧ isTaggedScalar ts = false ∧
    mRd32 (ctx + 32#64) (fun err m0 =>
      err = 0#32 ∧
      (cCall1 Γc "lk_list_head" t1 i64 (ts, ()) fun it =>
      cCall1 Γc "lk_indtype_ctors" t1 i64 (it, ()) fun cs0 =>
      mFuel fun nc => lkUnifCtorLoop Γc rt ctx
        (cCall1 Γc "lk_list_tail" t1 i64 (ts, ()) fun nxt =>
          lkUnifTypesLoop Γc rt ctx K n nxt) nc cs0) m0) m

/-- Name-collection loop (`while (it_list.is_cons())`) of `check_uniform_ind_occs`. -/
@[expose] def lkUnifCollectNamesLoop (Γc : Env) (rt lvls indNames : BitVec 64)
    (Q : Post tExpV) (K : Mem 64 → Prop) : Nat → BitVec 64 → Mem 64 → Prop
  | 0, ts, m => (ts = 0#64 ∨ isTaggedScalar ts = true) ∧ K m
  | n + 1, ts, m =>
    ts ≠ 0#64 ∧ isTaggedScalar ts = false ∧
    (cCall1 Γc "lk_list_head" t1 i64 (ts, ()) fun it =>
    cCall1 Γc "lk_indtype_name" t1 i64 (it, ()) fun nm =>
    cCall1 Γc "lk_ind_objvec_push_borrowed" t3 i32 (rt, indNames, nm, ()) fun okP m1 =>
      if okP = 0#32 then
        cDelVec Γc rt indNames (cDec Γc rt lvls fun m2 => Q (false, 1#32, ()) m2) m1
      else
        cCall1 Γc "lk_list_tail" t1 i64 (ts, ())
          (fun nxt => lkUnifCollectNamesLoop Γc rt lvls indNames Q K n nxt) m1) m

/-- Post-name-collection body of `lean__check_uniform_ind_occs`. -/
@[expose] def lkUnifAfterNames (Γc : Env) (rt pool decl nparams lvls indNames : BitVec 64)
    (Q : Post tExpV) : Mem 64 → Prop :=
  cMalloc Γc rt 40#64 fun ctx m1 =>
    if ctx = 0#64 then
      cDelVec Γc rt indNames (cDec Γc rt lvls fun m2 => Q (false, 1#32, ()) m2) m1
    else
      (mWr64 ctx pool <| mWr64 (ctx + 8#64) indNames <| mWr64 (ctx + 16#64) nparams <|
      mWr64 (ctx + 24#64) lvls <| mWr32 (ctx + 32#64) 0#32 <| mWr32 (ctx + 36#64) 0#32 <|
      cCall1 Γc "lk_decl_induct_types" t1 i64 (decl, ()) fun ts0 =>
      mFuel fun nt => lkUnifTypesLoop Γc rt ctx
        (mRd32 (ctx + 32#64) fun err =>
          cFree Γc rt ctx <| cDelVec Γc rt indNames <| cDec Γc rt lvls fun m2 =>
            Q (if err ≠ 0#32 then (false, err, ()) else (true, 0#32, ())) m2)
        nt ts0) m1

/-- Exact WP contract for `lean::check_uniform_ind_occs` (`Inductive.lean:943`). -/
@[expose] def lkCheckUniformIndOccsSpec (Γc : Env) : Spec t3 tExpV :=
  fun (rt, pool, decl, ()) m Q _ =>
    cCall1 Γc "lk_decl_kind" t1 i32 (decl, ()) (fun k m0 =>
      if k ≠ 6#32 then Q (false, 2#32, ()) m0
      else
        cCall1 Γc "lk_decl_induct_nparams" t1 i64 (decl, ()) (fun npObj =>
        cCall1 Γc "lk_is_scalar" t1 i32 (npObj, ()) fun sc m1 =>
          if sc = 0#32 then Q (false, 2#32, ()) m1
          else
            cCall1 Γc "lk_unbox" t1 i64 (npObj, ()) (fun nparams =>
            cCall1 Γc "lk_decl_induct_lparams" t1 i64 (decl, ()) fun lps =>
            cCall1 Γc "lk_level_lparams_to_levels" t2 i64 (rt, lps, ()) fun lvls m2 =>
              if lvls = 0#64 then Q (false, 1#32, ()) m2
              else
                cCall1 Γc "lk_ind_objvec_new" t1 i64 (rt, ()) (fun indNames m3 =>
                  if indNames = 0#64 then cDec Γc rt lvls (fun m4 => Q (false, 1#32, ()) m4) m3
                  else
                    cCall1 Γc "lk_decl_induct_types" t1 i64 (decl, ()) (fun ts0 =>
                      mFuel fun n => lkUnifCollectNamesLoop Γc rt lvls indNames Q
                        (lkUnifAfterNames Γc rt pool decl nparams lvls indNames Q) n ts0) m3) m2)
              m1) m0) m

theorem lean__check_uniform_ind_occs_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkCheckUniformIndOccsSpec Γc xs m Q X →
      Func.wp Γ lean__check_uniform_ind_occs.body xs m Q X := by
  dsimp [lean__check_uniform_ind_occs]; rintro ⟨rt, pool, decl, ⟨⟩⟩ m Q X hs
  unfold Func.wp lean__check_uniform_ind_occs_body; dsimp only [lkCheckUniformIndOccsSpec] at hs
  cs1_7 hsub hs k
  by_cases hk : k ≠ 6#32
  · rw [ite_eq_left hk] at hs; fga7; exact hs
  rw [ite_eq_right hk] at hs; cnot7 hk; fg7
  cs1_7 hsub hs npObj; cs1_7 hsub hs sc
  by_cases hsc : sc = 0#32
  · rw [ite_eq_left hsc] at hs; subst hsc; fga7; exact hs
  rw [ite_eq_right hsc] at hs; fg7
  cs1_7 hsub hs nparams; cs1_7 hsub hs lps; cs1_7 hsub hs lvls
  by_cases hlv : lvls = 0#64
  · rw [ite_eq_left hlv] at hs; subst hlv; fga7; exact hs
  rw [ite_eq_right hlv] at hs; fga7
  cs1_7 hsub hs indNames
  by_cases hin : indNames = 0#64
  · rw [ite_eq_left hin] at hs; subst hin; fga7; cdc7 hsub hs; fsteps_straight; exact hs
  rw [ite_eq_right hin] at hs; fga7
  cs1_7 hsub hs ts0; rcases hs with ⟨n0, hN0⟩; fsteps_straight
  refine wp_while_record (ts := [i64]) (α := Nat × BitVec 64)
    (fun s => (s.2, ())) (fun s => s.1) (fun _ => True)
    (fun s m1 => lkUnifCollectNamesLoop Γc rt lvls indNames Q
      (lkUnifAfterNames Γc rt pool decl nparams lvls indNames Q) s.1 s.2 m1)
    emp (fun _LN hLN => hLN (n0, ts0) _ trivial (by rw [sep_emp]; exact hN0))
    fun _LN ⟨n, ts⟩ m1 _ hIN ihN => ?_
  rw [sep_emp] at hIN; unfold lkUnifCollectNamesLoop at hIN
  cases n with
  | succ n' =>
    rcases hIN with ⟨hne, hns, hIN⟩
    have hand0 := bv64_and1_eq_of_not_scalar7 hns; fga7
    cs1_7 hsub hIN it; cs1_7 hsub hIN nm; fga7; cs1_7 hsub hIN okP
    by_cases hok : okP = 0#32
    · rw [ite_eq_left hok] at hIN; subst hok; clear ihN
      fga7; cs0_7 hsub hIN; cdc7 hsub hIN; fsteps_straight; exact hIN
    rw [ite_eq_right hok] at hIN; fga7; cs1_7 hsub hIN nxt
    exact ihN (n', nxt) _ (Nat.lt_succ_self n') trivial (by rw [sep_emp]; exact hIN)
  | zero =>
    clear ihN; rcases hIN with ⟨hnil, hA⟩; fsteps_straight
    refine wp_join_state1 (α := Unit) (t := .bool) (fun _ => false)
      (fun _ m1 => lkUnifAfterNames Γc rt pool decl nparams lvls indNames Q m1)
      (fun _J1 _ m1 hA => ?_)
      (fun J1 hJ1 => by
        rcases hnil with rfl | hsc
        · have := hJ1 () _ hA; clear hJ1; fga7; exact this
        · have hne0 := ne_zero_of_scalar7 hsc; have hand := bv64_and1_ne_of_scalar7 hsc
          have := hJ1 () _ hA; clear hJ1; fga7; exact this)
    dsimp only [lkUnifAfterNames] at hA; fga7
    cs1_7 hsub hA ctx
    by_cases hcx : ctx = 0#64
    · rw [ite_eq_left hcx] at hA; subst hcx; fga7
      cs0_7 hsub hA; cdc7 hsub hA; fsteps_straight; exact hA
    rw [ite_eq_right hcx] at hA; fga7
    mwr7 hA; mwr7 hA; mwr7 hA; mwr7 hA; mwr7 hA; mwr7 hA
    cs1_7 hsub hA ts1; rcases hA with ⟨nt0, hT0⟩; fsteps_straight
    let Kpost : Mem 64 → Prop := mRd32 (ctx + 32#64) fun err =>
      cFree Γc rt ctx <| cDelVec Γc rt indNames <| cDec Γc rt lvls fun m3 =>
        Q (if err ≠ 0#32 then (false, err, ()) else (true, 0#32, ())) m3
    refine wp_while_record (ts := [i64]) (α := Nat × BitVec 64)
      (fun s => (s.2, ())) (fun s => s.1) (fun _ => True)
      (fun s m2 => lkUnifTypesLoop Γc rt ctx Kpost s.1 s.2 m2)
      emp (fun _LT hLT => hLT (nt0, ts1) _ trivial (by rw [sep_emp]; exact hT0))
      fun _LT ⟨nt, ts⟩ m2 _ hIT ihT => ?_
    rw [sep_emp] at hIT; unfold lkUnifTypesLoop at hIT
    cases nt with
    | zero =>
      clear ihT; fsteps_straight
      refine wp_join_state0 (α := Unit) (fun _ m2 => Kpost m2)
        (fun _J2 _ m2 hEx => ?_) (fun J2 hJ2 => ?_)
      · dsimp only [Kpost] at hEx; mrd7 hEx err
        by_cases herr : err ≠ 0#32
        · rw [ite_eq_left herr] at hEx; fga7
          cs0_7 hsub hEx; cs0_7 hsub hEx; cdc7 hsub hEx; fsteps_straight; exact hEx
        · rw [ite_eq_right herr] at hEx; cnot7 herr; fga7
          cs0_7 hsub hEx; cs0_7 hsub hEx; cdc7 hsub hEx; fsteps_straight; exact hEx
      · rcases hIT with ⟨hnilT, hIT⟩ | ⟨hne, hns, hIT⟩
        · rcases hnilT with rfl | hsc
          · cb_ret0 hJ2 hIT
          · have hne0 := ne_zero_of_scalar7 hsc; have hand := bv64_and1_ne_of_scalar7 hsc
            cb_ret0 hJ2 hIT
        · have hand0 := bv64_and1_eq_of_not_scalar7 hns
          fga7; mrd7 hIT err; rcases hIT with ⟨herr, hIT⟩; cb_ret0 hJ2 hIT
    | succ nt' =>
      rcases hIT with ⟨hne, hns, hIT⟩
      have hand0 := bv64_and1_eq_of_not_scalar7 hns
      fga7; mrd7 hIT err; rcases hIT with ⟨rfl, hIT⟩; fga7
      cs1_7 hsub hIT it; cs1_7 hsub hIT cs0; rcases hIT with ⟨nc0, hC0⟩; fsteps_straight
      let Ktl : Mem 64 → Prop :=
        cCall1 Γc "lk_list_tail" t1 i64 (ts, ()) fun nxt => lkUnifTypesLoop Γc rt ctx Kpost nt' nxt
      refine wp_while_record (ts := [i64]) (α := Nat × BitVec 64)
        (fun s => (s.2, ())) (fun s => s.1) (fun _ => True)
        (fun s m3 => lkUnifCtorLoop Γc rt ctx Ktl s.1 s.2 m3)
        emp (fun _LC hLC => hLC (nc0, cs0) _ trivial (by rw [sep_emp]; exact hC0))
        fun _LC ⟨nc, cs⟩ m3 _ hIC ihC => ?_
      rw [sep_emp] at hIC; unfold lkUnifCtorLoop at hIC
      cases nc with
      | zero =>
        clear ihC; fsteps_straight
        refine wp_join_state0 (α := Unit) (fun _ m3 => Ktl m3)
          (fun _JcE _ m3 hTail => by
            dsimp only [Ktl] at hTail; cs1_7 hsub hTail nxt
            exact ihT (nt', nxt) _ (Nat.lt_succ_self nt') trivial (by rw [sep_emp]; exact hTail))
          (fun JcE hJcE => ?_)
        rcases hIC with ⟨hnilC, hIC⟩ | ⟨hneC, hnsC, hIC⟩
        · rcases hnilC with rfl | hsc
          · cb_ret0 hJcE hIC
          · have hne0 := ne_zero_of_scalar7 hsc; have hand := bv64_and1_ne_of_scalar7 hsc
            cb_ret0 hJcE hIC
        · have hand0 := bv64_and1_eq_of_not_scalar7 hnsC
          fga7; mrd7 hIC err; rcases hIC with ⟨herr, hIC⟩; cb_ret0 hJcE hIC
      | succ nc' =>
        rcases hIC with ⟨hneC, hnsC, hIC⟩
        have hand0 := bv64_and1_eq_of_not_scalar7 hnsC
        fga7; mrd7 hIC err; rcases hIC with ⟨rfl, hIC⟩; fga7
        cs1_7 hsub hIC cd; cs1_7 hsub hIC ct; fsteps_straight
        let Ktail := cCall1 Γc "lk_list_tail" t1 i64 (cs, ()) fun nxt =>
          lkUnifCtorLoop Γc rt ctx Ktl nc' nxt
        let Kfe (fe : BitVec 32) (m4 : Mem 64) : Prop :=
          if fe = 2#32 then
            mRd32 (ctx + 32#64) (fun e2 m5 =>
              if e2 = 0#32 then mWr32 (ctx + 32#64) 1#32 Ktail m5 else Ktail m5) m4
          else Ktail m4
        refine wp_join_state1 (α := BitVec 32) (t := i32) (fun x => x) Kfe
          (fun _Jfe fe m4 hFe => ?_) (fun Jfe hJfe => ?_)
        · dsimp only [Kfe] at hFe; fsteps_straight
          refine wp_join_state0 (α := Unit) (fun _ m5 => Ktail m5)
            (fun _Ja _ m5 hKt => by
              dsimp only [Ktail] at hKt; cs1_7 hsub hKt nxtC
              exact ihC (nc', nxtC) _ (Nat.lt_succ_self nc') trivial (by rw [sep_emp]; exact hKt))
            (fun Ja hJa => ?_)
          by_cases hfe2 : fe = 2#32
          · rw [ite_eq_left hfe2] at hFe; subst hfe2; fgn7; mrd7 hFe e2
            by_cases he2 : e2 = 0#32
            · rw [ite_eq_left he2] at hFe; subst he2; fgn7; mwr7 hFe; cb_ret0 hJa hFe
            · rw [ite_eq_right he2] at hFe; cb_ret0 hJa hFe
          · rw [ite_eq_right hfe2] at hFe; cb_ret0 hJa hFe
        · dsimp only [lkUnifForEachSpec] at hIC
          cs1_7 hsub hIC ps
          by_cases hps0 : ps = 0#64
          · rw [ite_eq_left hps0] at hIC; subst hps0; cb_ret hJfe 2#32 hIC
          rw [ite_eq_right hps0] at hIC; fg7; cs0_7 hsub hIC; cs1_7 hsub hIC stk0
          by_cases hs0 : stk0 = 0#64
          · rw [ite_eq_left hs0] at hIC; subst hs0; fg7; cs0_7 hsub hIC; cs0_7 hsub hIC
            have := hJfe 2#32 _ hIC; fsteps_straight; exact this
          rw [ite_eq_right hs0] at hIC; fg7; mwr7 hIC; mwr7 hIC
          rcases hIC with ⟨fuel0, hFL0⟩; fsteps_straight
          refine wp_join_state (ts := [i64, i64, i64, i32])
            (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32)
            (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2, ()))
            (fun s m4 => lkUnifForEachExit Γc rt ps s.2.1 s.2.2.2 Kfe m4)
            (fun _Je ⟨_, stkE, _, oomE⟩ m4 hEx => ?_) (fun Je hJe => ?_)
          · dsimp only [lkUnifForEachExit] at hEx
            cs0_7 hsub hEx; cs0_7 hsub hEx; cs0_7 hsub hEx; fsteps_straight
            refine wp_join_state1 (α := BitVec 32) (t := i32) (fun x => x) Kfe
              (fun _Jr r m5 hR => hJfe r m5 hR) (fun Jr hJr => ?_)
            by_cases hoo : oomE ≠ 0#32
            · rw [ite_eq_left hoo] at hEx; cb_ret hJr 2#32 hEx
            · rw [ite_eq_right hoo] at hEx; cnot7 hoo; cb_ret hJr 0#32 hEx
          · refine wp_while_record (ts := [i64, i64, i64])
              (α := BitVec 64 × BitVec 64 × BitVec 64 × Nat)
              (fun s => (s.1, s.2.1, s.2.2.1, ())) (fun s => s.2.2.2) (fun _ => True)
              (fun s m4 => lkUnifForEachLoop Γc rt ctx ps Kfe s.2.2.2 s.1 s.2.1 s.2.2.1 m4)
              emp (fun _LF hLF => hLF (32#64, stk0, 1#64, fuel0) _ trivial
                (by rw [sep_emp]; exact hFL0))
              fun _LF ⟨cap, stk, top, fuel⟩ m4 _ hIF ihF => ?_
            rw [sep_emp] at hIF; unfold lkUnifForEachLoop at hIF
            by_cases ht0 : top = 0#64
            · rw [ite_eq_left ht0] at hIF; subst ht0; cb_ret hJe (cap, stk, 0#64, 0#32) hIF
            rw [ite_eq_right ht0] at hIF
            cases fuel with | zero => exact False.elim hIF | succ fuel' =>
              have htPos : 0 < top.toNat := Nat.pos_of_ne_zero fun h =>
                ht0 (BitVec.eq_of_toNat_eq h)
              let top1 := top - 1#64
              let Knext c s t' := lkUnifForEachLoop Γc rt ctx ps Kfe fuel' c s t'
              fgn7; mrd7 hIF cur; mrd7 hIF off; cs1_7 hsub hIF tag; fsteps_straight
              refine wp_join_state0 (α := Unit)
                (fun _ m5 => lkUnifCallback Γc rt ctx cur off (fun _ => Knext cap stk top1) m5)
                (fun _Jlf _ m5 hCb => ?_) (fun Jlf hJlf => ?_)
              · refine wp_join_state1 (α := Bool) (t := .bool) (fun b => b)
                  (fun _ m6 => Knext cap stk top1 m6)
                  (fun _Jcr b m6 hK => by
                    have := ihF (cap, stk, top1, fuel') m6 (by dsimp only; omega) trivial
                      (by rw [sep_emp]; exact hK)
                    cases b <;> (fga7; exact this))
                  (fun Jcr hJcr => ?_)
                dsimp only [lkUnifCallback] at hCb; mrd7 hCb err0
                by_cases he0 : err0 ≠ 0#32
                · rw [ite_eq_left he0] at hCb; cb_ret hJcr false hCb
                rw [ite_eq_right he0] at hCb; cnot7 he0; fg7; cs1_7 hsub hCb fn; cs1_7 hsub hCb ftg
                by_cases hfc : ftg ≠ 4#32
                · rw [ite_eq_left hfc] at hCb; cb_ret hJcr true hCb
                rw [ite_eq_right hfc] at hCb; cnot7 hfc; fg7
                mrd7 hCb p1; mrd7 hCb nms; cs1_7 hsub hCb fnNm; cs1_7 hsub hCb inV
                by_cases hiv : inV = 0#32
                · rw [ite_eq_left hiv] at hCb; subst hiv; cb_ret hJcr true hCb
                rw [ite_eq_right hiv] at hCb; fg7; cs1_7 hsub hCb nargs; mrd7 hCb np1
                by_cases hgt : np1.ult nargs = true
                · rw [ite_eq_left hgt] at hCb
                  have : np1.toNat < nargs.toNat := by simpa [BitVec.ult] using hgt
                  cb_ret hJcr true hCb
                rw [ite_eq_right hgt] at hCb
                have : ¬ np1.toNat < nargs.toNat := by simpa [BitVec.ult] using hgt
                fg7; mrd7 hCb np2
                by_cases hne2 : nargs ≠ np2
                · rw [ite_eq_left hne2] at hCb; cb_err hJcr hCb
                rw [ite_eq_right hne2] at hCb; cnot7 hne2; fgn7; mrd7 hCb np3
                by_cases holt : off.ult np3 = true
                · rw [ite_eq_left holt] at hCb
                  have : off.toNat < np3.toNat := by simpa [BitVec.ult] using holt
                  cb_err hJcr hCb
                rw [ite_eq_right holt] at hCb
                have : ¬ off.toNat < np3.toNat := by simpa [BitVec.ult] using holt
                fg7; mrd7 hCb p2; cs1_7 hsub hCb fnLvls; mrd7 hCb cLvls; cs1_7 hsub hCb leq
                by_cases hl2 : leq = 2#32
                · rw [ite_eq_left hl2] at hCb; subst hl2; cb_err hJcr hCb
                rw [ite_eq_right hl2] at hCb
                by_cases hl0 : leq = 0#32
                · rw [ite_eq_left hl0] at hCb; subst hl0; cb_err hJcr hCb
                rw [ite_eq_right hl0] at hCb; fga7; mrd7 hCb k0; rcases hCb with ⟨nb0, hB0⟩
                fsteps_straight
                refine wp_while_record (ts := [i64, i64]) (α := Nat × BitVec 64 × BitVec 64)
                  (fun s => (s.2.1, s.2.2, ())) (fun s => s.1) (fun _ => True)
                  (fun s m6 => lkUnifBVarLoop Γc ctx off (fun _ => Knext cap stk top1)
                    s.1 s.2.1 s.2.2 m6)
                  emp (fun _LB hLB => hLB (nb0, cur, k0) _ trivial (by rw [sep_emp]; exact hB0))
                  fun _LB ⟨nb, curB, kB⟩ m6 _ hIB ihB => ?_
                rw [sep_emp] at hIB; unfold lkUnifBVarLoop at hIB
                by_cases hk0 : kB = 0#64
                · rw [ite_eq_left hk0] at hIB; subst hk0; cb_ret hJcr false hIB
                rw [ite_eq_right hk0] at hIB
                cases nb with | zero => exact False.elim hIB | succ nb' =>
                have hkPos : 0 < kB.toNat := Nat.pos_of_ne_zero fun h =>
                  hk0 (BitVec.eq_of_toNat_eq h)
                fgn7; cs1_7 hsub hIB arg; cs1_7 hsub hIB atg
                by_cases hatg : atg ≠ 0#32
                · rw [ite_eq_left hatg] at hIB; cb_err hJcr hIB
                rw [ite_eq_right hatg] at hIB; cnot7 hatg; fg7
                cs1_7 hsub hIB bidx; fga7; cs1_7 hsub hIB bsc
                by_cases hbsc : bsc = 0#32
                · rw [ite_eq_left hbsc] at hIB; subst hbsc; cb_err hJcr hIB
                rw [ite_eq_right hbsc] at hIB; fgn7; cs1_7 hsub hIB bu
                by_cases hbu : bu ≠ off - kB
                · rw [ite_eq_left hbu] at hIB; cb_err hJcr hIB
                rw [ite_eq_right hbu] at hIB; cnot7 hbu; fg7; cs1_7 hsub hIB fnCur
                exact ihB (nb', fnCur, kB - 1#64) _ (Nat.lt_succ_self nb') trivial
                  (by rw [sep_emp]; exact hIB)
              · by_cases hleaf : tag = 4#32 ∨ tag = 0#32 ∨ tag = 3#32
                · rw [ite_eq_left hleaf] at hIF
                  rcases hleaf with rfl | rfl | rfl <;> cb_ret0 hJlf hIF
                rw [ite_eq_right hleaf] at hIF
                have ⟨ht4, ht0', ht3⟩ : tag ≠ 4#32 ∧ tag ≠ 0#32 ∧ tag ≠ 3#32 :=
                  ⟨fun h => hleaf (Or.inl h), fun h => hleaf (Or.inr (Or.inl h)),
                   fun h => hleaf (Or.inr (Or.inr h))⟩
                fgn7; fgn7; fgn7
                refine wp_join_state1 (α := Unit) (t := i32) (fun _ => 0#32)
                  (fun _ m5 => lkUnifForEachAfterCache Γc rt ctx ps cur off tag cap stk
                    top1 Kfe Knext m5)
                  (fun _Jc _ m5 hAC => ?_) (fun Jc hJc => ?_)
                · dsimp only [lkUnifForEachAfterCache] at hAC
                  let Kdesc (descend : Bool) (m6 : Mem 64) : Prop :=
                    if descend = false then Knext cap stk top1 m6
                    else lkDfsGrowAndPush Γc rt cur off tag cap stk top1
                      (fun stkE => lkUnifForEachExit Γc rt ps stkE 1#32 Kfe) Knext m6
                  refine wp_join_state1 (α := Bool) (t := .bool) (fun b => b) Kdesc
                    (fun _Jcr descend m6 hD => ?_) (fun Jcr hJcr => ?_)
                  · dsimp only [Kdesc] at hD; cases descend
                    · simp only [↓reduceIte] at hD
                      have := ihF (cap, stk, top1, fuel') m6 (by dsimp only; omega) trivial
                        (by rw [sep_emp]; exact hD)
                      fga7; exact this
                    simp only [Bool.true_eq_false, ↓reduceIte] at hD; fg7
                    dsimp only [lkDfsGrowAndPush] at hD
                    by_cases hskip : tag.ule 4#32 = true ∨ tag = 9#32
                    · rw [ite_eq_left hskip] at hD
                      have := ihF (cap, stk, top1, fuel') m6 (by dsimp only; omega) trivial
                        (by rw [sep_emp]; exact hD)
                      rcases hskip with hle4 | rfl
                      · have hle4' : tag.toNat ≤ 4 := by simpa [BitVec.ule] using hle4
                        fga7; exact this
                      · fga7; exact this
                    rw [ite_eq_right hskip] at hD
                    have ⟨hgt4, hne9⟩ := not_or.mp hskip
                    have : ¬ tag.toNat ≤ 4 := by simpa [BitVec.ule] using hgt4
                    fgn7; fgn7
                    refine wp_join_state (ts := [i64, i64, i32]) (α := BitVec 64 × BitVec 64)
                      (fun s => (s.1, s.2, 0#32, ()))
                      (fun s m7 => lkDfsPushChildren Γc cur off tag s.2 top1 (Knext s.1 s.2) m7)
                      (fun _Jg ⟨cap', stk'⟩ m7 hPush => ?_) (fun Jg hJg => ?_)
                    · dsimp only [lkDfsPushChildren] at hPush; fsteps_straight
                      let DoneP (xs : Tup Val [i64]) (m' : Mem 64) : Prop :=
                        Knext cap' stk' xs.1 m'
                      refine wp_join_group DoneP
                        (fun _ ⟨nt, ⟨⟩⟩ m' hk => ihF (cap', stk', nt, fuel') m'
                          (by dsimp only; omega) trivial (by rw [sep_emp]; exact hk))
                        (fun Jd hJd => ?_)
                      by_cases ht10 : tag = 10#32
                      · rw [ite_eq_left ht10] at hPush; subst ht10; fgn7
                        push1 hsub hPush; fsteps_straight; exact hJd (top1 + 1#64, ()) _ hPush
                      rw [ite_eq_right ht10] at hPush; fgn7
                      refine wp_join_group DoneP (fun _ xs m' h => hJd xs m' h) fun Jd hJd => ?_
                      by_cases ht11 : tag = 11#32
                      · rw [ite_eq_left ht11] at hPush; subst ht11; fgn7
                        push1 hsub hPush; fsteps_straight; exact hJd (top1 + 1#64, ()) _ hPush
                      rw [ite_eq_right ht11] at hPush; fgn7
                      refine wp_join_group DoneP (fun _ xs m' h => hJd xs m' h) fun Jd hJd => ?_
                      by_cases ht5 : tag = 5#32
                      · rw [ite_eq_left ht5] at hPush; subst ht5; fgn7
                        push1 hsub hPush; push1 hsub hPush; fsteps_straight
                        exact hJd (top1 + 1#64 + 1#64, ()) _ hPush
                      rw [ite_eq_right ht5] at hPush; fgn7
                      refine wp_join_group DoneP (fun _ xs m' h => hJd xs m' h) fun Jd hJd => ?_
                      refine wp_join_state0 (α := Unit)
                        (fun _ m8 =>
                          (cGet Γc cur 2#32 fun c2 =>
                          mWr64 (stk' + (top1 <<< (1 : Nat)) * 8#64) c2 <|
                          mWr64 (stk' + ((top1 <<< (1 : Nat)) + 1#64) * 8#64) (off + 1#64) <|
                          let t2 := top1 + 1#64
                          cGet Γc cur 1#32 fun c1 =>
                          mWr64 (stk' + (t2 <<< (1 : Nat)) * 8#64) c1 <|
                          mWr64 (stk' + ((t2 <<< (1 : Nat)) + 1#64) * 8#64) off <|
                          Knext cap' stk' (t2 + 1#64)) m8)
                        (fun _Jlp _ m8 hLp => by
                          push1 hsub hLp; push1 hsub hLp; fsteps_straight
                          exact hJd (top1 + 1#64 + 1#64, ()) _ hLp)
                        (fun Jlp hJlp => ?_)
                      by_cases ht67 : tag = 6#32 ∨ tag = 7#32
                      · rw [ite_eq_left ht67] at hPush
                        rcases ht67 with rfl | rfl <;> cb_ret0 hJlp hPush
                      rw [ite_eq_right ht67] at hPush
                      have ⟨ht6, ht7⟩ := not_or.mp ht67; fgn7; fgn7
                      refine wp_join_group DoneP (fun _ xs m' h => hJd xs m' h) fun Jd hJd => ?_
                      by_cases ht8 : tag = 8#32
                      · rw [ite_eq_left ht8] at hPush; subst ht8; fgn7
                        push1 hsub hPush; push1 hsub hPush; push1 hsub hPush; fsteps_straight
                        exact hJd (top1 + 1#64 + 1#64 + 1#64, ()) _ hPush
                      · rw [ite_eq_right ht8] at hPush; cb_ret hJd (top1, ()) hPush
                    · by_cases hgr : cap.ult (top1 + 3#64) = true
                      · rw [ite_eq_left hgr] at hD
                        have : cap.toNat < (top1 + 3#64).toNat := by simpa [BitVec.ult] using hgr
                        let ncap := (cap <<< (1 : Nat)) + 3#64
                        by_cases hof : ncap.ule cap = true ∨
                            (0x01000000#64 : BitVec 64).ult ncap = true
                        · rw [ite_eq_left hof] at hD
                          rcases hof with h1 | h2
                          · have : (cap <<< 1 + 3#64).toNat ≤ cap.toNat := by
                              simpa [BitVec.ule, ncap] using h1
                            cb_ret hJe (cap, stk, top1, 1#32) hD
                          · have : 16777216 < (cap <<< 1 + 3#64).toNat := by
                              simpa [BitVec.ult, BitVec.toNat_ofNat, ncap] using h2
                            by_cases h1 : (cap <<< 1 + 3#64).toNat ≤ cap.toNat <;>
                              cb_ret hJe (cap, stk, top1, 1#32) hD
                        rw [ite_eq_right hof] at hD
                        have ⟨h1, h2⟩ := not_or.mp hof
                        have : ¬ (cap <<< 1 + 3#64).toNat ≤ cap.toNat := by
                          simpa [BitVec.ule, ncap] using h1
                        have : ¬ 16777216 < (cap <<< 1 + 3#64).toNat := by
                          simpa [BitVec.ult, BitVec.toNat_ofNat, ncap] using h2
                        fga7; cs1_7 hsub hD np
                        by_cases hnp : np = 0#64
                        · rw [ite_eq_left hnp] at hD; subst hnp
                          cb_ret hJe (cap, stk, top1, 1#32) hD
                        · rw [ite_eq_right hnp] at hD; cb_ret hJg (ncap, np) hD
                      · rw [ite_eq_right hgr] at hD
                        have : ¬ cap.toNat < (top1 + 3#64).toNat := by simpa [BitVec.ult] using hgr
                        cb_ret hJg (cap, stk) hD
                  · dsimp only [lkUnifCallback] at hAC; mrd7 hAC err0
                    by_cases he0 : err0 ≠ 0#32
                    · rw [ite_eq_left he0] at hAC; cb_ret hJcr false hAC
                    rw [ite_eq_right he0] at hAC; cnot7 he0; fg7
                    cs1_7 hsub hAC fn; cs1_7 hsub hAC ftg
                    by_cases hfc : ftg ≠ 4#32
                    · rw [ite_eq_left hfc] at hAC; cb_ret hJcr true hAC
                    rw [ite_eq_right hfc] at hAC; cnot7 hfc; fg7
                    mrd7 hAC p1; mrd7 hAC nms; cs1_7 hsub hAC fnNm; cs1_7 hsub hAC inV
                    by_cases hiv : inV = 0#32
                    · rw [ite_eq_left hiv] at hAC; subst hiv; cb_ret hJcr true hAC
                    rw [ite_eq_right hiv] at hAC; fg7; cs1_7 hsub hAC nargs; mrd7 hAC np1
                    by_cases hgt : np1.ult nargs = true
                    · rw [ite_eq_left hgt] at hAC
                      have : np1.toNat < nargs.toNat := by simpa [BitVec.ult] using hgt
                      cb_ret hJcr true hAC
                    rw [ite_eq_right hgt] at hAC
                    have : ¬ np1.toNat < nargs.toNat := by simpa [BitVec.ult] using hgt
                    fg7; mrd7 hAC np2
                    by_cases hne2 : nargs ≠ np2
                    · rw [ite_eq_left hne2] at hAC; cb_err hJcr hAC
                    rw [ite_eq_right hne2] at hAC; cnot7 hne2; fgn7; mrd7 hAC np3
                    by_cases holt : off.ult np3 = true
                    · rw [ite_eq_left holt] at hAC
                      have : off.toNat < np3.toNat := by simpa [BitVec.ult] using holt
                      cb_err hJcr hAC
                    rw [ite_eq_right holt] at hAC
                    have : ¬ off.toNat < np3.toNat := by simpa [BitVec.ult] using holt
                    fg7; mrd7 hAC p2; cs1_7 hsub hAC fnLvls; mrd7 hAC cLvls; cs1_7 hsub hAC leq
                    by_cases hl2 : leq = 2#32
                    · rw [ite_eq_left hl2] at hAC; subst hl2; cb_err hJcr hAC
                    rw [ite_eq_right hl2] at hAC
                    by_cases hl0 : leq = 0#32
                    · rw [ite_eq_left hl0] at hAC; subst hl0; cb_err hJcr hAC
                    rw [ite_eq_right hl0] at hAC; fga7; mrd7 hAC k0; rcases hAC with ⟨nb0, hB0⟩
                    fsteps_straight
                    refine wp_while_record (ts := [i64, i64]) (α := Nat × BitVec 64 × BitVec 64)
                      (fun s => (s.2.1, s.2.2, ())) (fun s => s.1) (fun _ => True)
                      (fun s m6 => lkUnifBVarLoop Γc ctx off Kdesc s.1 s.2.1 s.2.2 m6)
                      emp (fun _LB hLB => hLB (nb0, cur, k0) _ trivial (by rw [sep_emp]; exact hB0))
                      fun _LB ⟨nb, curB, kB⟩ m6 _ hIB ihB => ?_
                    rw [sep_emp] at hIB; unfold lkUnifBVarLoop at hIB
                    by_cases hk0 : kB = 0#64
                    · rw [ite_eq_left hk0] at hIB; subst hk0; cb_ret hJcr false hIB
                    rw [ite_eq_right hk0] at hIB
                    cases nb with | zero => exact False.elim hIB | succ nb' =>
                    have hkPos : 0 < kB.toNat := Nat.pos_of_ne_zero fun h =>
                      hk0 (BitVec.eq_of_toNat_eq h)
                    fgn7; cs1_7 hsub hIB arg; cs1_7 hsub hIB atg
                    by_cases hatg : atg ≠ 0#32
                    · rw [ite_eq_left hatg] at hIB; cb_err hJcr hIB
                    rw [ite_eq_right hatg] at hIB; cnot7 hatg; fg7
                    cs1_7 hsub hIB bidx; fga7; cs1_7 hsub hIB bsc
                    by_cases hbsc : bsc = 0#32
                    · rw [ite_eq_left hbsc] at hIB; subst hbsc; cb_err hJcr hIB
                    rw [ite_eq_right hbsc] at hIB; fgn7; cs1_7 hsub hIB bu
                    by_cases hbu : bu ≠ off - kB
                    · rw [ite_eq_left hbu] at hIB; cb_err hJcr hIB
                    rw [ite_eq_right hbu] at hIB; cnot7 hbu; fg7; cs1_7 hsub hIB fnCur
                    exact ihB (nb', fnCur, kB - 1#64) _ (Nat.lt_succ_self nb') trivial
                      (by rw [sep_emp]; exact hIB)
                · cs1_7 hsub hIF unsh
                  by_cases hu : unsh = 0#32
                  · rw [ite_eq_left hu] at hIF; subst hu; fg7; cs1_7 hsub hIF ins
                    by_cases hi2 : ins = 2#32
                    · rw [ite_eq_left hi2] at hIF; subst hi2; cb_ret hJe (cap, stk, top1, 1#32) hIF
                    rw [ite_eq_right hi2] at hIF
                    by_cases hi0 : ins = 0#32
                    · rw [ite_eq_left hi0] at hIF; subst hi0
                      have := ihF (cap, stk, top1, fuel') _
                        (by dsimp only; omega) trivial (by rw [sep_emp]; exact hIF)
                      fga7; exact this
                    rw [ite_eq_right hi0] at hIF; cb_ret0 hJc hIF
                  · rw [ite_eq_right hu] at hIF; cb_ret0 hJc hIF

/-! ## 3. Closed `247`-Fn `ModuleOkRoInd` Covering `100%` (`69/69`) of `lkInd_fns` -/

/-- `6` `Decl` field-getter `Fn`s from `Env/Decl.lean` used by `InductiveWp4` proofs. -/
@[expose] def lkIndDecl6_fns : List Fn :=
  [ lk_decl_kind, lk_decl_induct_nparams, lk_decl_induct_types,
    lk_indtype_type, lk_indtype_has_projections, lk_indtype_has_eta ]

/-- All `37` `lkInd_fns` functions outside `lkIndWp4CertMod` in exact topological order. -/
@[expose] def lkIndRem37_fns : List Fn :=
  [ lk_ind_check_no_nested_aux, lean__check_uniform_ind_occs, lean__precheck_decl,
    lk_ind_check_uniform_ind_occs, lk_ind_precheck_decl,
    lk_ind_mk_local_decl, lk_ind_mk_local_decl_for, lk_ind_state_new,
    lk_ind_has_ind_occ, lean__add_inductive_fn__add_const_tracked,
    lean__add_inductive_fn__whnf, lean__add_inductive_fn__infer_type,
    lean__add_inductive_fn__tc_check, lean__add_inductive_fn__ensure_sort,
    lean__add_inductive_fn__ensure_type, lean__add_inductive_fn__is_def_eq,
    lean__add_inductive_fn__is_valid_ind_app_i, lk_ind_is_valid_ind_app_i,
    lk_ind_is_valid_ind_app, lk_ind_check_positivity,
    lean__add_inductive_fn__get_I_indices, lean__add_inductive_fn__is_rec_argument,
    lean__add_inductive_fn__check_inductive_types, lean__add_inductive_fn__is_rec,
    lean__add_inductive_fn__declare_inductive_types,
    lean__add_inductive_fn__declare_inductive_types_as_axioms,
    lean__add_inductive_fn__check_constructors,
    lean__add_inductive_fn__declare_constructors,
    lk_ind_init_elim_level, lean__add_inductive_fn__init_projs_eta,
    lean__add_inductive_fn__mk_rec_infos, lean__add_inductive_fn__mk_rec_rules,
    lean__add_inductive_fn__declare_recursors, lean__add_inductive_fn__check_recursors,
    lean__add_inductive_fn__run, lean__add_inductive_core, lk_ind_add_core ]

/-- Names of the `43` sequentially bound `EnvStep` functions (`6` `Decl` + `37` `Inductive`). -/
@[expose] def lkIndOwnNames : List Sym :=
  lkIndDecl6_fns.map Fn.name ++ lkIndRem37_fns.map Fn.name

/-- All `247` functions of the closed `lkIndFullMod` (`204` `lkIndWp4CertMod` + `6` + `37`). -/
@[expose] def lkIndFullFns : List Fn :=
  lkIndWp4CertMod.fns ++ lkIndDecl6_fns ++ lkIndRem37_fns

/-- Exact deduplicated list of external callees of `lkIndFullMod` (`57` externs). -/
@[expose] def lkIndFullExterns : List Extern :=
  [ ⟨"lk_ax_val_mk", [i64, i64, i32], t1⟩, ⟨"lk_cinfo_mk_ax", t2, t1⟩
  , ⟨"lk_cinfo_mk_ctor", t2, t1⟩, ⟨"lk_cinfo_mk_induct", t2, t1⟩
  , ⟨"lk_cinfo_mk_rec", t2, t1⟩, ⟨"lk_cinfo_type", t1, t1⟩
  , ⟨"lk_ctor_decl_mk", t3, t1⟩
  , ⟨"lk_ctor_decl_name", t1, t1⟩, ⟨"lk_ctor_val_mk", t6, t1⟩
  , ⟨"lk_ctor_val_set_unsafe", [i64, i32], t1⟩, ⟨"lk_cval_mk", t4, t1⟩
  , ⟨"lk_decl_induct_lparams", t1, t1⟩, ⟨"lk_decl_is_unsafe_induct", t1, [i32]⟩
  , ⟨"lk_decl_mk_induct", [i64, i64, i64, i64, i32], t1⟩, ⟨"lk_env_add_const", t4, [i32]⟩
  , ⟨"lk_env_contains", t3, [i32]⟩, ⟨"lk_env_destroy", t2, []⟩
  , ⟨"lk_env_find_rt", t4, t1⟩, ⟨"lk_env_init", [i64, i32], []⟩
  , ⟨"lk_expr_check_structural", t2, [i32]⟩, ⟨"lk_expr_consume_type_annotations", t1, t1⟩
  , ⟨"lk_expr_equal", t4, [i32]⟩, ⟨"lk_expr_eqv", t4, [i32]⟩
  , ⟨"lk_expr_infer_implicit", [i64, i64, i32], t1⟩, ⟨"lk_expr_instantiate1", t3, t1⟩
  , ⟨"lk_expr_instantiate_lparams_checked", t5, t1⟩, ⟨"lk_expr_instantiate_rev", t4, t1⟩
  , ⟨"lk_indtype_has_large_elim", t1, [i32]⟩, ⟨"lk_indtype_is_impredicative", t1, [i32]⟩
  , ⟨"lk_indtype_mk", t4, t1⟩, ⟨"lk_indtype_mk_flags", [i64, i64, i64, i64, i32], t1⟩
  , ⟨"lk_induct_val_finish", [i64, i64, i64, i32], t1⟩, ⟨"lk_induct_val_mk", t6, t1⟩
  , ⟨"lk_lctx_find_decl", t2, t1⟩, ⟨"lk_lctx_get_type", t2, t1⟩
  , ⟨"lk_lctx_init", t2, []⟩, ⟨"lk_lctx_mk_cdecl_fresh", [i64, i64, i64, i64, i64, i32], t1⟩
  , ⟨"lk_lctx_mk_lambda", [i64, i64, i64, i64, i64, i32], t1⟩
  , ⟨"lk_lctx_mk_pi", [i64, i64, i64, i64, i64, i32], t1⟩
  , ⟨"lk_lctx_validate_fvars", t3, [i32]⟩, ⟨"lk_ldecl_user_name", t1, t1⟩
  , ⟨"lk_level_is_equivalent", t4, [i32]⟩, ⟨"lk_level_is_geq", t4, [i32]⟩
  , ⟨"lk_level_lparams_to_levels", t2, t1⟩, ⟨"lk_mk_rec_name", t2, t1⟩
  , ⟨"lk_name_append", t3, t1⟩, ⟨"lk_name_append_after", t3, t1⟩
  , ⟨"lk_name_append_core", t3, t1⟩, ⟨"lk_name_append_index_after", t3, t1⟩
  , ⟨"lk_name_replace_prefix", t5, t1⟩, ⟨"lk_ngen_init", t2, []⟩
  , ⟨"lk_pset_destroy", t2, []⟩, ⟨"lk_pset_init", t1, []⟩
  , ⟨"lk_pset_insert", t4, [i32]⟩, ⟨"lk_rec_rule_mk", t4, t1⟩
  , ⟨"lk_rec_val_finish", [i64, i64, i64, i64, i32], t1⟩, ⟨"lk_rec_val_mk", t6, t1⟩
  , ⟨"lk_env_update_clean_induct_block", t5, [i32]⟩ ]

/-- Closed acyclic `247`-fn module covering `100%` (`69/69`) of `lkInd_fns`. -/
@[expose] def lkIndFullMod : LeanQbe.T.Module :=
  { fns := lkIndFullFns, externs := lkIndFullExterns, exits := [] }

theorem lkIndFullMod_checkAcyclicTrie : lkIndFullMod.checkAcyclicTrie = true := by t_kernel_rfl

theorem lkIndFullMod_checkAllNamesNodup : lkIndFullMod.checkAllNamesNodup = true := by t_kernel_rfl

theorem lkIndFullMod_callsOk_tail :
    LeanQbe.T.Module.checkFnsCallsOk [] (lkIndFullExterns.map Extern.sig)
      (lkIndWp4CertMod.fns.map Fn.sig) (lkIndDecl6_fns ++ lkIndRem37_fns) = true := by
  t_kernel_rfl

theorem lkIndFullMod_roOk : lkIndFullMod.fns.all (fun fn => fn.checkRoOk []) = true := by
  t_kernel_rfl

theorem lkIndFullMod_fns_length : lkIndFullMod.fns.length = 247 := by
  simp only [lkIndFullMod, lkIndFullFns, lkIndDecl6_fns, lkIndRem37_fns, List.length_append,
    lkIndWp4CertMod_fns_length, List.length_cons, List.length_nil]

theorem lkInd_fns_length : lkInd_fns.length = 69 := by
  simp only [lkInd_fns, lkIndBaseSrc_fns, lkIndPreCheckSrc_fns, lkIndStateSrc_fns,
    lkIndTcPosSrc_fns, lkIndCheckDeclSrc_fns, lkIndElimSrc_fns, lkIndRecDeclSrc_fns,
    lkIndRecCheckSrc_fns, List.length_append, List.length_cons, List.length_nil]

/-- Monotonic closure of an `Env` preserving both `Q` and `X`. -/
@[expose] def envMonoWrapX (Γ : Env) : Env :=
  fun f as bs xs m Q X =>
    ∃ Q' X', Γ f as bs xs m Q' X' ∧
      (∀ r m', Q' r m' → Q r m') ∧ (∀ s a r m', X' s a r m' → X s a r m')

/-- Base environment combining concrete `lkIndWp4CertEnv` (`204` fns) and `envMonoWrap Γext`. -/
@[expose] def lkIndBaseEnv (Γext : Env) : Env :=
  fun f as bs xs m Q X =>
    if f ∈ lkIndOwnNames then False
    else if f ∈ lkIndWp4CertMod.fns.map Fn.name then
      envMonoWrapX lkIndWp4CertEnv f as bs xs m Q X
    else envMonoWrap Γext f as bs xs m Q X

/-- Explicit non-tautological `EnvStep` list for all `43` (`6` `Decl` + `37` `Inductive`) fns. -/
@[expose] def lkIndSteps (Ψ : CodeSpecEnv) : List EnvStep :=
  [ ⟨lk_decl_kind, fun _ => lkObjTagSpec⟩
  , ⟨lk_decl_induct_nparams, fun _ => lkFieldGetSpec 1⟩
  , ⟨lk_decl_induct_types, fun _ => lkFieldGetSpec 2⟩
  , ⟨lk_indtype_type, fun _ => lkFieldGetSpec 1⟩
  , ⟨lk_indtype_has_projections, fun _ => lkScalarU8GetSpec 26⟩
  , ⟨lk_indtype_has_eta, fun _ => lkScalarU8GetSpec 27⟩
  , ⟨lk_ind_check_no_nested_aux, fun Γ =>
      lkIndCheckNoNestedAuxSpec (cSpec Γ "lk_ind_mk_nested_name" t1 t1)
        (cSpec Γ "lk_pset_init" t1 []) (cSpec Γ "lk_pset_insert" t4 [i32])
        (cSpec Γ "lk_pset_destroy" t2 [])⟩
  , ⟨lean__check_uniform_ind_occs, lkCheckUniformIndOccsSpec⟩
  , ⟨lean__precheck_decl, fun Γ =>
      lkPrecheckDeclSpec (cSpec Γ "lk_expr_check_structural" t2 [i32])
        (cSpec Γ "lk_ind_check_no_nested_aux" t3 [i32])
        (cSpec Γ "lean__check_uniform_ind_occs" t3 tExpV)⟩
  , ⟨lk_ind_check_uniform_ind_occs, fun Γ =>
      lkIndCWrapVoid3Spec (cSpec Γ "lean__check_uniform_ind_occs" t3 tExpV)⟩
  , ⟨lk_ind_precheck_decl, fun Γ =>
      lkIndCWrapVoid3Spec (cSpec Γ "lean__precheck_decl" t3 tExpV)⟩
  , ⟨lk_ind_mk_local_decl, fun Γ =>
      lkIndMkLocalDeclSpec (cSpec Γ "lk_expr_consume_type_annotations" t1 t1)
        (cSpec Γ "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] t1)⟩
  , ⟨lk_ind_mk_local_decl_for, fun Γ =>
      lkIndMkLocalDeclForSpec (cSpec Γ "lk_ind_mk_local_decl" [i64, i64, i64, i32] t1)⟩
  , ⟨lk_ind_state_new, lkIndStateNewSpec⟩
  , ⟨lk_ind_has_ind_occ, lkIndHasIndOccSpec⟩
  , ⟨lean__add_inductive_fn__add_const_tracked, fun Γ =>
      lkAddIndAddConstTrackedSpec (cSpec Γ "lk_env_add_const" t4 [i32])⟩
  , ⟨lean__add_inductive_fn__whnf, fun _ => lkIndTcExpr5Spec Ψ 0#64 14#32⟩
  , ⟨lean__add_inductive_fn__infer_type, fun _ => lkIndTcExpr5Spec Ψ 8#64 14#32⟩
  , ⟨lean__add_inductive_fn__tc_check, fun _ => lkIndTcCheckSpec Ψ⟩
  , ⟨lean__add_inductive_fn__ensure_sort, fun _ => lkIndTcExpr5Spec Ψ 24#64 9#32⟩
  , ⟨lean__add_inductive_fn__ensure_type, fun _ => lkIndTcExpr5Spec Ψ 32#64 9#32⟩
  , ⟨lean__add_inductive_fn__is_def_eq, fun _ => lkIndTcIsDefEqSpec Ψ⟩
  , ⟨lean__add_inductive_fn__is_valid_ind_app_i, lkAddIndIsValidIndAppISpec⟩
  , ⟨lk_ind_is_valid_ind_app_i, fun Γ =>
      lkIndIsValidIndAppICWrapSpec (cSpec Γ "lean__add_inductive_fn__is_valid_ind_app_i" t4 tExpB)⟩
  , ⟨lk_ind_is_valid_ind_app, fun Γ =>
      lkIndIsValidIndAppSpec (cSpec Γ "lk_ind_is_valid_ind_app_i" t3 [i32])⟩
  , ⟨lk_ind_check_positivity, fun Γ =>
      lkIndCheckPositivitySpec (cSpec Γ "lean__add_inductive_fn__whnf" t3 tExpE)
        (cSpec Γ "lk_ind_has_ind_occ" t2 [i32])
        (cSpec Γ "lk_ind_mk_local_decl_for" t2 t1)
        (cSpec Γ "lk_expr_instantiate1" t3 t1)
        (cSpec Γ "lk_ind_is_valid_ind_app" t2 t1)⟩
  , ⟨lean__add_inductive_fn__get_I_indices, lkAddIndGetIIndicesSpec⟩
  , ⟨lean__add_inductive_fn__is_rec_argument, lkAddIndIsRecArgSpec⟩
  , ⟨lean__add_inductive_fn__check_inductive_types, lkAddIndCheckTypesSpec⟩
  , ⟨lean__add_inductive_fn__is_rec, fun Γ =>
      lkAddIndIsRecSpec (cSpec Γ "lk_ind_has_ind_occ" t2 [i32])⟩
  , ⟨lean__add_inductive_fn__declare_inductive_types, lkAddIndDeclareTypesSpec⟩
  , ⟨lean__add_inductive_fn__declare_inductive_types_as_axioms, lkAddIndDeclareAxiomsSpec⟩
  , ⟨lean__add_inductive_fn__check_constructors, InductiveWp6.lkAddIndChkCtorsSpec⟩
  , ⟨lean__add_inductive_fn__declare_constructors, lkAddIndDeclareCtorsSpec⟩
  , ⟨lk_ind_init_elim_level, fun Γ =>
      lkIndInitElimLevelSpec (cSpec Γ "lk_ind_mk_u_name" t1 t1)
        (cSpec Γ "lk_name_append_index_after" t3 t1)⟩
  , ⟨lean__add_inductive_fn__init_projs_eta, fun Γ =>
      lkAddIndInitProjsEtaSpec (cSpec Γ "lean__add_inductive_fn__is_rec" t2 tExpB)⟩
  , ⟨lean__add_inductive_fn__mk_rec_infos, InductiveWp6.lkAddIndMkRecInfosSpec⟩
  , ⟨lean__add_inductive_fn__mk_rec_rules, InductiveWp6.lkAddIndMkRecRulesSpec⟩
  , ⟨lean__add_inductive_fn__declare_recursors, InductiveWp6.lkAddIndDeclRecsSpec⟩
  , ⟨lean__add_inductive_fn__check_recursors, InductiveWp6.lkAddIndChkRecsSpec⟩
  , ⟨lean__add_inductive_fn__run, InductiveWp6.lkAddIndRunSpec⟩
  , ⟨lean__add_inductive_core, fun Γ =>
      lkAddInductiveCoreSpec (cSpec Γ "lk_ind_state_new" t6 t1)
        (cSpec Γ "lean__add_inductive_fn__run" t2 tExpV)⟩
  , ⟨lk_ind_add_core, fun Γ =>
      lkIndAddCoreSpec (cSpec Γ "lean__add_inductive_core" t6 tExpV)⟩ ]

/-- Closed `247`-fn `Env` built via `envFold` (zero string-literal `match`, non-tautological). -/
@[expose] def lkIndFullEnv (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState) : Env :=
  envFold (lkIndBaseEnv Γext) (lkIndSteps (Ψ ro))

end

private theorem lkIndFullMod_namesNodup : (lkIndFullMod.fns.map Fn.name).Nodup :=
  (List.nodup_append.mp
    (LeanQbe.T.Module.allNamesNodup_of_checkAllNamesNodup lkIndFullMod_checkAllNamesNodup)).1 |>
    fun h => (List.nodup_append.mp h).1

private theorem lkIndWp4_disj_own :
    ∀ n ∈ lkIndWp4CertMod.fns.map Fn.name, n ∉ lkIndOwnNames := by
  have hnd : (lkIndWp4CertMod.fns.map Fn.name ++ lkIndOwnNames).Nodup := by
    simpa only [lkIndFullMod, lkIndFullFns, lkIndOwnNames, List.map_append,
      List.append_assoc] using lkIndFullMod_namesNodup
  exact fun n hn hown => (List.nodup_append.mp hnd).2.2 n hn n hown rfl

private theorem lkIndOwnNames_nodup : lkIndOwnNames.Nodup := by
  have hnd : (lkIndWp4CertMod.fns.map Fn.name ++ lkIndOwnNames).Nodup := by
    simpa only [lkIndFullMod, lkIndFullFns, lkIndOwnNames, List.map_append,
      List.append_assoc] using lkIndFullMod_namesNodup
  exact (List.nodup_append.mp hnd).2.1

private theorem lkIndBaseEnv_mono (Γext : Env) : EnvMono (lkIndBaseEnv Γext) := by
  intro f as bs xs m Q1 Q2 X1 X2 hQ hX h
  dsimp only [lkIndBaseEnv] at h ⊢
  by_cases h1 : f ∈ lkIndOwnNames
  · rw [ite_eq_left h1] at h; exact False.elim h
  rw [ite_eq_right h1] at h ⊢
  by_cases h2 : f ∈ lkIndWp4CertMod.fns.map Fn.name
  · rw [ite_eq_left h2] at h ⊢
    rcases h with ⟨Q0, X0, h0, h1', h2'⟩
    exact ⟨Q0, X0, h0, fun r m' hr => hQ r m' (h1' r m' hr),
      fun s a r m' hx => hX s a r m' (h2' s a r m' hx)⟩
  · rw [ite_eq_right h2] at h ⊢
    rcases h with ⟨Q0, h0, h1'⟩
    exact ⟨Q0, h0, fun r m' hr => hQ r m' (h1' r m' hr)⟩

private theorem lkIndWp4CertEnv_sat7 : lkIndWp4CertEnv.Sat lkIndWp4CertSpecs :=
  Env.Sat.ofTable_self (nodup_of_checkAcyclicTrie lkIndWp4CertMod_checkAcyclicTrie
    (by have h := congrArg (List.map Prod.fst) lkIndWp4CertSpecs_sigs
        simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h))

private theorem ofTable_mem_names7 :
    ∀ (tbl : List SpecEntry) {f as bs xs m Q X},
      Env.ofTable tbl f as bs xs m Q X → f ∈ tbl.map SpecEntry.name
  | [], _, _, _, _, _, _, _, h => False.elim h
  | e :: es, f, as, bs, xs, m, Q, X, h => by
    dsimp only [Env.ofTable] at h
    rcases h with ⟨heq, _⟩ | ⟨_, h⟩
    · rw [← heq.1]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ofTable_mem_names7 es h)

private theorem lkIndWp4_sub_base (Γext : Env) : EnvSub lkIndWp4CertEnv (lkIndBaseEnv Γext) := by
  intro f as bs xs m Q X h
  have hmem : f ∈ lkIndWp4CertSpecs.map SpecEntry.name := ofTable_mem_names7 lkIndWp4CertSpecs h
  have hfn : f ∈ lkIndWp4CertMod.fns.map Fn.name := by
    have hsig := congrArg (List.map Prod.fst) lkIndWp4CertSpecs_sigs
    simp only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] at hsig
    exact hsig ▸ hmem
  dsimp only [lkIndBaseEnv]
  rw [ite_eq_right (lkIndWp4_disj_own f hfn), ite_eq_left hfn]
  exact ⟨Q, X, h, fun _ _ h0 => h0, fun _ _ _ _ h0 => h0⟩

private theorem base_has_wp4 {Γ Γext : Env} (hsub : EnvSub (lkIndBaseEnv Γext) Γ)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hm : ⟨nm, as, bs, S, false⟩ ∈ lkIndWp4CertSpecs) :
    Γ.Has nm S := by
  intro xs m Q X hS
  have h1 : lkIndWp4CertEnv nm as bs xs m Q X :=
    Env.Sat.has_of_noExit_false lkIndWp4CertEnv_sat7 hm rfl xs m Q X hS
  exact hsub nm as bs xs m Q X (lkIndWp4_sub_base Γext nm as bs xs m Q X h1)

private theorem envBind_has_self7 {Γ Γ' : Env} {f : Sym} {as bs : List Ty} {S : Spec as bs}
    (hsub : EnvSub (envBind Γ f as bs S) Γ')
    (hX : ∀ xs m Q X, S xs m Q X → S xs m Q (fun _ _ _ _ => False)) :
    Γ'.Has f S := by
  intro xs m Q X hS
  apply hsub f as bs xs m Q X
  dsimp only [envBind]; simp only [and_self, ↓reduceDIte]
  exact ⟨Q, hX xs m Q X hS, fun _ _ h0 => h0⟩

local macro "imem7" tbl:ident : tactic =>
  `(tactic| dsimp only [$tbl:ident] <;>
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

private theorem mem_wp4_core {e : SpecEntry} (h : e ∈ lkCoreCertSpecs) : e ∈ lkIndWp4CertSpecs := by
  dsimp only [lkIndWp4CertSpecs, lkIndWpCertSpecs, lkIndCoreCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ h)))

private theorem mem_wp4_mheap {e : SpecEntry} (h : e ∈ mheapSpecs) : e ∈ lkIndWp4CertSpecs :=
  mem_wp4_core (by
    dsimp only [lkCoreCertSpecs, multiHeapSpecs]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ h)))))

private theorem mem_wp4_indCore {e : SpecEntry} (h : e ∈ lkIndCoreOwnSpecs) :
    e ∈ lkIndWp4CertSpecs := by
  dsimp only [lkIndWp4CertSpecs, lkIndWpCertSpecs, lkIndCoreCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ h)))

private theorem mem_wp4_deps3 {e : SpecEntry} (h : e ∈ lkIndWpDepsSpecs) :
    e ∈ lkIndWp4CertSpecs := by
  dsimp only [lkIndWp4CertSpecs, lkIndWpCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))

private theorem mem_wp4_own3 {e : SpecEntry} (h : e ∈ lkIndWpOwnSpecs) :
    e ∈ lkIndWp4CertSpecs := by
  dsimp only [lkIndWp4CertSpecs, lkIndWpCertSpecs]
  exact List.mem_append_left _ (List.mem_append_right _ h)

private theorem mem_core_obj {e : SpecEntry} (h : e ∈ lkCoreLeanObjSpecs) :
    e ∈ lkCoreCertSpecs := by
  dsimp only [lkCoreCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ h)))

private theorem mem_core_nl {e : SpecEntry} (h : e ∈ lkCoreNameLevelSpecs) :
    e ∈ lkCoreCertSpecs := by
  dsimp only [lkCoreCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))

private theorem mem_core_expr {e : SpecEntry} (h : e ∈ lkCoreExprReplaceSpecs) :
    e ∈ lkCoreCertSpecs := by
  dsimp only [lkCoreCertSpecs]
  exact List.mem_append_left _ (List.mem_append_right _ h)

private theorem mem_core_alg {e : SpecEntry} (h : e ∈ lkCoreStrUpdatersSpecs) :
    e ∈ lkCoreCertSpecs := by
  dsimp only [lkCoreCertSpecs]; exact List.mem_append_right _ h

private theorem envStepsOk_step7 {ro : RoState} {Ψ : CodeSpecEnv} {Γ₀ Γbase : Env}
    {s : EnvStep} {ss : List EnvStep}
    (h0 : EnvSub Γbase Γ₀)
    (hemp : ∀ t ∈ (s :: ss), ∀ xs m Q X, Γ₀ t.fn.name t.fn.as t.fn.rs xs m Q X → False)
    (hnd : ((s :: ss).map (·.fn.name)).Nodup)
    (hs : ∀ Γ, EnvSub Γbase Γ → EnvSub Γ₀ Γ → EnvMono Γ →
      ∀ xs m Q X, s.mkSpec Γ₀ xs m Q X → Func.wpRoInd ro Γ Ψ s.fn.body xs m Q X)
    (hrest : EnvSub Γbase (envBind Γ₀ s.fn.name s.fn.as s.fn.rs (s.mkSpec Γ₀)) →
      (∀ t ∈ ss, ∀ xs m Q X,
        envBind Γ₀ s.fn.name s.fn.as s.fn.rs (s.mkSpec Γ₀) t.fn.name t.fn.as t.fn.rs xs m Q X →
        False) →
      (ss.map (·.fn.name)).Nodup →
      EnvStepsOk ro Ψ (envBind Γ₀ s.fn.name s.fn.as s.fn.rs (s.mkSpec Γ₀)) ss) :
    EnvStepsOk ro Ψ Γ₀ (s :: ss) := by
  have hnd' := List.nodup_cons.mp hnd
  have hsub1 : EnvSub Γ₀ (envBind Γ₀ s.fn.name s.fn.as s.fn.rs (s.mkSpec Γ₀)) :=
    envBind_sub (hemp s List.mem_cons_self)
  refine ⟨fun Γ hsub hm => hs Γ (envSub_trans h0 hsub) hsub hm,
    hrest (envSub_trans h0 hsub1) ?_ hnd'.2⟩
  intro t ht xs m Q X h
  dsimp only [envBind] at h
  split at h
  · next heq =>
    have hm := List.mem_map_of_mem (f := fun x : EnvStep => x.fn.name) ht
    rw [heq.1] at hm; exact hnd'.1 hm
  · exact hemp t (List.mem_cons_of_mem _ ht) xs m Q X h

private theorem lkIndSteps_ok (ro : RoState) (Γext : Env) (Ψ : CodeSpecEnv) :
    EnvStepsOk ro Ψ (lkIndBaseEnv Γext) (lkIndSteps Ψ) := by
  have hnd0 : ((lkIndSteps Ψ).map (·.fn.name)).Nodup := lkIndOwnNames_nodup
  have hemp0 : ∀ t ∈ lkIndSteps Ψ, ∀ xs m Q X,
      lkIndBaseEnv Γext t.fn.name t.fn.as t.fn.rs xs m Q X → False := by
    intro t ht xs m Q X h
    have hnm : t.fn.name ∈ lkIndOwnNames :=
      List.mem_map_of_mem (f := fun x : EnvStep => x.fn.name) ht
    dsimp only [lkIndBaseEnv] at h; rw [ite_eq_left hnm] at h; exact h
  have hsub0 : EnvSub (lkIndBaseEnv Γext) (lkIndBaseEnv Γext) := fun _ _ _ _ _ _ _ h => h
  dsimp only [lkIndSteps] at hnd0 hemp0 ⊢
  -- 1-6: Decl6 getters
  refine envStepsOk_step7 hsub0 hemp0 hnd0 (fun Γ hb _ _ xs m Q X h =>
    func_wp_to_wpRoInd4 (lk_decl_kind_wp Γ
      (base_has_wp4 hb (mem_wp4_core (mem_core_obj (by imem7 lkCoreLeanObjSpecs)))) xs m Q X h))
    fun hsub1 hemp1 hnd1 => ?_
  refine envStepsOk_step7 hsub1 hemp1 hnd1 (fun Γ hb _ _ xs m Q X h =>
    func_wp_to_wpRoInd4 (lk_decl_induct_nparams_wp Γ
      (base_has_wp4 hb (mem_wp4_core (mem_core_obj (by imem7 lkCoreLeanObjSpecs)))) xs m Q X h))
    fun hsub2 hemp2 hnd2 => ?_
  refine envStepsOk_step7 hsub2 hemp2 hnd2 (fun Γ hb _ _ xs m Q X h =>
    func_wp_to_wpRoInd4 (lk_decl_induct_types_wp Γ
      (base_has_wp4 hb (mem_wp4_core (mem_core_obj (by imem7 lkCoreLeanObjSpecs)))) xs m Q X h))
    fun hsub3 hemp3 hnd3 => ?_
  refine envStepsOk_step7 hsub3 hemp3 hnd3 (fun Γ hb _ _ xs m Q X h =>
    func_wp_to_wpRoInd4 (lk_indtype_type_wp Γ
      (base_has_wp4 hb (mem_wp4_core (mem_core_obj (by imem7 lkCoreLeanObjSpecs)))) xs m Q X h))
    fun hsub4 hemp4 hnd4 => ?_
  refine envStepsOk_step7 hsub4 hemp4 hnd4 (fun Γ hb _ _ xs m Q X h =>
    func_wp_to_wpRoInd4 (lk_indtype_has_projections_wp Γ
      (base_has_wp4 hb (mem_wp4_core (mem_core_obj (by imem7 lkCoreLeanObjSpecs)))) xs m Q X h))
    fun hsub5 hemp5 hnd5 => ?_
  refine envStepsOk_step7 hsub5 hemp5 hnd5 (fun Γ hb _ _ xs m Q X h =>
    func_wp_to_wpRoInd4 (lk_indtype_has_eta_wp Γ
      (base_has_wp4 hb (mem_wp4_core (mem_core_obj (by imem7 lkCoreLeanObjSpecs)))) xs m Q X h))
    fun hsub6 hemp6 hnd6 => ?_
  -- Thread both `lkIndBaseEnv Γext` AND the 6 Decl getters via `Γ6`!
  have h1to2 := envBind_sub (S := lkFieldGetSpec 1) (hemp1 _ List.mem_cons_self)
  have h2to3 := envBind_sub (S := lkFieldGetSpec 2) (hemp2 _ List.mem_cons_self)
  have h3to4 := envBind_sub (S := lkFieldGetSpec 1) (hemp3 _ List.mem_cons_self)
  have h4to5 := envBind_sub (S := lkScalarU8GetSpec 26) (hemp4 _ List.mem_cons_self)
  have h5to6 := envBind_sub (S := lkScalarU8GetSpec 27) (hemp5 _ List.mem_cons_self)
  have hD6 : ∀ {Γ}, EnvSub _ Γ →
      Γ.Has "lk_decl_kind" lkObjTagSpec ∧
      Γ.Has "lk_decl_induct_nparams" (lkFieldGetSpec 1) ∧
      Γ.Has "lk_decl_induct_types" (lkFieldGetSpec 2) ∧
      Γ.Has "lk_indtype_type" (lkFieldGetSpec 1) ∧
      Γ.Has "lk_indtype_has_projections" (lkScalarU8GetSpec 26) ∧
      Γ.Has "lk_indtype_has_eta" (lkScalarU8GetSpec 27) := fun h =>
    ⟨envBind_has_self7 (envSub_trans h1to2 (envSub_trans h2to3 (envSub_trans h3to4
      (envSub_trans h4to5 (envSub_trans h5to6 h))))) (fun _ _ _ _ hx => hx),
     envBind_has_self7 (envSub_trans h2to3 (envSub_trans h3to4
      (envSub_trans h4to5 (envSub_trans h5to6 h)))) (fun _ _ _ _ hx => hx),
     envBind_has_self7 (envSub_trans h3to4 (envSub_trans h4to5 (envSub_trans h5to6 h)))
      (fun _ _ _ _ hx => hx),
     envBind_has_self7 (envSub_trans h4to5 (envSub_trans h5to6 h)) (fun _ _ _ _ hx => hx),
     envBind_has_self7 (envSub_trans h5to6 h) (fun _ _ _ _ hx => hx),
     envBind_has_self7 h (fun _ _ _ _ hx => hx)⟩
  -- 7: lk_ind_check_no_nested_aux
  refine envStepsOk_step7 (fun _ _ _ _ _ _ _ h => h) hemp6 hnd6 (fun Γ h6 hsub hm xs m Q X h =>
    let hb := envSub_trans hsub6 h6
    func_wp_to_wpRoInd4 (lk_ind_check_no_nested_aux_wp Γ _ (cSpec_mono _ _ _ _)
      _ (cSpec_mono _ _ _ _) _ (cSpec_mono _ _ _ _) _ (cSpec_mono _ _ _ _)
      (cSpec_has hsub hm _ _ _)
      (base_has_wp4 hb (mem_wp4_mheap (by imem7 mheapSpecs)))
      (base_has_wp4 hb (mem_wp4_mheap (by imem7 mheapSpecs)))
      (base_has_wp4 hb (mem_wp4_mheap (by imem7 mheapSpecs)))
      (cSpec_has hsub hm _ _ _) (cSpec_has hsub hm _ _ _) (cSpec_has hsub hm _ _ _)
      (base_has_wp4 hb (mem_wp4_core (mem_core_obj (by imem7 lkCoreLeanObjSpecs))))
      (base_has_wp4 hb (mem_wp4_core (mem_core_obj (by imem7 lkCoreLeanObjSpecs))))
      (base_has_wp4 hb (mem_wp4_core (mem_core_obj (by imem7 lkCoreLeanObjSpecs))))
      (base_has_wp4 hb (mem_wp4_core (mem_core_expr (by imem7 lkCoreExprReplaceSpecs))))
      (base_has_wp4 hb (mem_wp4_core (mem_core_alg (by imem7 lkCoreStrUpdatersSpecs)))) xs m Q X h))
    fun hsubB7 hemp7 hnd7 => ?_
  -- 8: lean__check_uniform_ind_occs
  refine envStepsOk_step7 hsubB7 hemp7 hnd7 (fun Γ _ hsub _ xs m Q X h =>
    func_wp_to_wpRoInd4 (lean__check_uniform_ind_occs_wp Γ _ hsub xs m Q X h))
    fun hsubB8 hemp8 hnd8 => ?_
  -- 9: lean__precheck_decl
  refine envStepsOk_step7 hsubB8 hemp8 hnd8 (fun Γ h6 hsub hm xs m Q X h =>
    let hb := envSub_trans hsub6 h6; let hd := hD6 h6
    func_wp_to_wpRoInd4 (lean__precheck_decl_wp Γ _ (cSpec_mono _ _ _ _)
      _ (cSpec_mono _ _ _ _) _ (cSpec_mono _ _ _ _) hd.1 hd.2.2.1
      (base_has_wp4 hb (mem_wp4_core (mem_core_nl (by imem7 lkCoreNameLevelSpecs))))
      hd.2.2.2.1
      (base_has_wp4 hb (mem_wp4_indCore (by imem7 lkIndCoreOwnSpecs)))
      (cSpec_has hsub hm _ _ _)
      (base_has_wp4 hb (mem_wp4_core (mem_core_expr (by imem7 lkCoreExprReplaceSpecs))))
      (cSpec_has hsub hm _ _ _)
      (base_has_wp4 hb (mem_wp4_deps3 (by imem7 lkIndWpDepsSpecs)))
      (base_has_wp4 hb (mem_wp4_deps3 (by imem7 lkIndWpDepsSpecs)))
      (base_has_wp4 hb (mem_wp4_core (mem_core_nl (by imem7 lkCoreNameLevelSpecs))))
      (cSpec_has hsub hm _ _ _) xs m Q X h))
    fun hsubB9 hemp9 hnd9 => ?_
  -- 10: lk_ind_check_uniform_ind_occs
  refine envStepsOk_step7 hsubB9 hemp9 hnd9 (fun Γ _ hsub hm xs m Q X h =>
    func_wp_to_wpRoInd4 (lk_ind_check_uniform_ind_occs_wp Γ _ (cSpec_mono _ _ _ _)
      (cSpec_has hsub hm _ _ _) xs m Q X h))
    fun hsubB10 hemp10 hnd10 => ?_
  -- 11: lk_ind_precheck_decl
  refine envStepsOk_step7 hsubB10 hemp10 hnd10 (fun Γ _ hsub hm xs m Q X h =>
    func_wp_to_wpRoInd4 (lk_ind_precheck_decl_wp Γ _ (cSpec_mono _ _ _ _)
      (cSpec_has hsub hm _ _ _) xs m Q X h))
    fun hsubB11 hemp11 hnd11 => ?_
  -- 12: lk_ind_mk_local_decl
  refine envStepsOk_step7 hsubB11 hemp11 hnd11 (fun Γ _ hsub hm xs m Q X h =>
    func_wp_to_wpRoInd4 (lk_ind_mk_local_decl_wp Γ _ (cSpec_mono _ _ _ _)
      _ (cSpec_mono _ _ _ _) (cSpec_has hsub hm _ _ _) (cSpec_has hsub hm _ _ _) xs m Q X h))
    fun hsubB12 hemp12 hnd12 => ?_
  -- 13: lk_ind_mk_local_decl_for
  refine envStepsOk_step7 hsubB12 hemp12 hnd12 (fun Γ h6 hsub hm xs m Q X h =>
    let hb := envSub_trans hsub6 h6
    func_wp_to_wpRoInd4 (lk_ind_mk_local_decl_for_wp Γ _ (cSpec_mono _ _ _ _)
      (base_has_wp4 hb (mem_wp4_core (mem_core_obj (by imem7 lkCoreLeanObjSpecs))))
      (base_has_wp4 hb (mem_wp4_core (mem_core_expr (by imem7 lkCoreExprReplaceSpecs))))
      (cSpec_has hsub hm _ _ _) xs m Q X h))
    fun hsubB13 hemp13 hnd13 => ?_
  -- 14: lk_ind_state_new
  refine envStepsOk_step7 hsubB13 hemp13 hnd13 (fun Γ _ hsub _ xs m Q X h =>
    func_wp_to_wpRoInd4 (lk_ind_state_new_wp Γ _ hsub xs m Q X h))
    fun hsubB14 hemp14 hnd14 => ?_
  -- 15: lk_ind_has_ind_occ
  refine envStepsOk_step7 hsubB14 hemp14 hnd14 (fun Γ _ hsub _ xs m Q X h =>
    func_wp_to_wpRoInd4 (lk_ind_has_ind_occ_wp Γ _ hsub xs m Q X h))
    fun hsubB15 hemp15 hnd15 => ?_
  -- 16: lean__add_inductive_fn__add_const_tracked
  refine envStepsOk_step7 hsubB15 hemp15 hnd15 (fun Γ h6 hsub hm xs m Q X h =>
    let hb := envSub_trans hsub6 h6
    func_wp_to_wpRoInd4 (lean__add_inductive_fn__add_const_tracked_wp Γ _ (cSpec_mono _ _ _ _)
      (cSpec_has hsub hm _ _ _)
      (base_has_wp4 hb (mem_wp4_own3 (by imem7 lkIndWpOwnSpecs)))
      (base_has_wp4 hb (mem_wp4_deps3 (by imem7 lkIndWpDepsSpecs))) xs m Q X h))
    fun hsubB16 hemp16 hnd16 => ?_
  -- 17-22: 6 TC indirect-call wrappers (`wpRoInd` directly!)
  refine envStepsOk_step7 hsubB16 hemp16 hnd16 (fun Γ _ _ _ xs m Q X h =>
    lean__add_inductive_fn__whnf_wp ro Γ Ψ xs m Q X h) fun hsubB17 hemp17 hnd17 => ?_
  refine envStepsOk_step7 hsubB17 hemp17 hnd17 (fun Γ _ _ _ xs m Q X h =>
    lean__add_inductive_fn__infer_type_wp ro Γ Ψ xs m Q X h) fun hsubB18 hemp18 hnd18 => ?_
  refine envStepsOk_step7 hsubB18 hemp18 hnd18 (fun Γ _ _ _ xs m Q X h =>
    lean__add_inductive_fn__tc_check_wp ro Γ Ψ xs m Q X h) fun hsubB19 hemp19 hnd19 => ?_
  refine envStepsOk_step7 hsubB19 hemp19 hnd19 (fun Γ _ _ _ xs m Q X h =>
    lean__add_inductive_fn__ensure_sort_wp ro Γ Ψ xs m Q X h) fun hsubB20 hemp20 hnd20 => ?_
  refine envStepsOk_step7 hsubB20 hemp20 hnd20 (fun Γ _ _ _ xs m Q X h =>
    lean__add_inductive_fn__ensure_type_wp ro Γ Ψ xs m Q X h) fun hsubB21 hemp21 hnd21 => ?_
  refine envStepsOk_step7 hsubB21 hemp21 hnd21 (fun Γ _ _ _ xs m Q X h =>
    lean__add_inductive_fn__is_def_eq_wp ro Γ Ψ xs m Q X h) fun hsubB22 hemp22 hnd22 => ?_
  -- 23-25: is_valid_ind_app_i (method, C wrapper, wrapper)
  refine envStepsOk_step7 hsubB22 hemp22 hnd22 (fun Γ _ hsub _ xs m Q X h =>
    func_wp_to_wpRoInd4 (lean__add_inductive_fn__is_valid_ind_app_i_wp Γ _ hsub xs m Q X h))
    fun hsubB23 hemp23 hnd23 => ?_
  refine envStepsOk_step7 hsubB23 hemp23 hnd23 (fun Γ _ hsub hm xs m Q X h =>
    func_wp_to_wpRoInd4 (lk_ind_is_valid_ind_app_i_wp Γ _ (cSpec_mono _ _ _ _)
      (cSpec_has hsub hm _ _ _) xs m Q X h))
    fun hsubB24 hemp24 hnd24 => ?_
  refine envStepsOk_step7 hsubB24 hemp24 hnd24 (fun Γ _ hsub hm xs m Q X h =>
    func_wp_to_wpRoInd4 (lk_ind_is_valid_ind_app_wp Γ _ (cSpec_mono _ _ _ _)
      (cSpec_has hsub hm _ _ _) xs m Q X h))
    fun hsubB25 hemp25 hnd25 => ?_
  -- 26: lk_ind_check_positivity
  refine envStepsOk_step7 hsubB25 hemp25 hnd25 (fun Γ h6 hsub hm xs m Q X h =>
    let hb := envSub_trans hsub6 h6
    func_wp_to_wpRoInd4 (lk_ind_check_positivity_wp Γ _ (cSpec_mono _ _ _ _)
      _ (cSpec_mono _ _ _ _) _ (cSpec_mono _ _ _ _) _ (cSpec_mono _ _ _ _) _ (cSpec_mono _ _ _ _)
      (base_has_wp4 hb (mem_wp4_core (mem_core_obj (by imem7 lkCoreLeanObjSpecs))))
      (base_has_wp4 hb (mem_wp4_core (mem_core_obj (by imem7 lkCoreLeanObjSpecs))))
      (base_has_wp4 hb (mem_wp4_core (mem_core_obj (by imem7 lkCoreLeanObjSpecs))))
      (base_has_wp4 hb (mem_wp4_core (mem_core_obj (by imem7 lkCoreLeanObjSpecs))))
      (cSpec_has hsub hm _ _ _) (cSpec_has hsub hm _ _ _) (cSpec_has hsub hm _ _ _)
      (cSpec_has hsub hm _ _ _) (cSpec_has hsub hm _ _ _) xs m Q X h))
    fun hsubB26 hemp26 hnd26 => ?_
  -- 27-29: get_I_indices, is_rec_argument, check_inductive_types
  refine envStepsOk_step7 hsubB26 hemp26 hnd26 (fun Γ _ hsub _ xs m Q X h =>
    func_wp_to_wpRoInd4 (lean__add_inductive_fn__get_I_indices_wp Γ _ hsub xs m Q X h))
    fun hsubB27 hemp27 hnd27 => ?_
  refine envStepsOk_step7 hsubB27 hemp27 hnd27 (fun Γ _ hsub _ xs m Q X h =>
    func_wp_to_wpRoInd4 (lean__add_inductive_fn__is_rec_argument_wp Γ _ hsub xs m Q X h))
    fun hsubB28 hemp28 hnd28 => ?_
  refine envStepsOk_step7 hsubB28 hemp28 hnd28 (fun Γ _ hsub _ xs m Q X h =>
    func_wp_to_wpRoInd4 (lean__add_inductive_fn__check_inductive_types_wp Γ _ hsub xs m Q X h))
    fun hsubB29 hemp29 hnd29 => ?_
  -- 30: is_rec
  refine envStepsOk_step7 hsubB29 hemp29 hnd29 (fun Γ h6 hsub hm xs m Q X h =>
    let hb := envSub_trans hsub6 h6
    func_wp_to_wpRoInd4 (lean__add_inductive_fn__is_rec_wp Γ _ (cSpec_mono _ _ _ _)
      (base_has_wp4 hb (mem_wp4_deps3 (by imem7 lkIndWpDepsSpecs)))
      (base_has_wp4 hb (mem_wp4_core (mem_core_nl (by imem7 lkCoreNameLevelSpecs))))
      (base_has_wp4 hb (mem_wp4_deps3 (by imem7 lkIndWpDepsSpecs)))
      (base_has_wp4 hb (mem_wp4_core (mem_core_obj (by imem7 lkCoreLeanObjSpecs))))
      (base_has_wp4 hb (mem_wp4_core (mem_core_obj (by imem7 lkCoreLeanObjSpecs))))
      (cSpec_has hsub hm _ _ _)
      (base_has_wp4 hb (mem_wp4_core (mem_core_nl (by imem7 lkCoreNameLevelSpecs)))) xs m Q X h))
    fun hsubB30 hemp30 hnd30 => ?_
  -- 31-34: declare_inductive_types, declare_axioms, check_constructors, declare_constructors
  refine envStepsOk_step7 hsubB30 hemp30 hnd30 (fun Γ _ hsub _ xs m Q X h =>
    func_wp_to_wpRoInd4 (lean__add_inductive_fn__declare_inductive_types_wp Γ _ hsub xs m Q X h))
    fun hsubB31 hemp31 hnd31 => ?_
  refine envStepsOk_step7 hsubB31 hemp31 hnd31 (fun Γ _ hsub _ xs m Q X h =>
    func_wp_to_wpRoInd4
      (lean__add_inductive_fn__declare_inductive_types_as_axioms_wp Γ _ hsub xs m Q X h))
    fun hsubB32 hemp32 hnd32 => ?_
  refine envStepsOk_step7 hsubB32 hemp32 hnd32 (fun Γ _ hsub _ xs m Q X h =>
    func_wp_to_wpRoInd4
      (InductiveWp6.lean__add_inductive_fn__check_constructors_wp Γ _ hsub xs m Q X h))
    fun hsubB33 hemp33 hnd33 => ?_
  refine envStepsOk_step7 hsubB33 hemp33 hnd33 (fun Γ _ hsub _ xs m Q X h =>
    func_wp_to_wpRoInd4 (lean__add_inductive_fn__declare_constructors_wp Γ _ hsub xs m Q X h))
    fun hsubB34 hemp34 hnd34 => ?_
  -- 35: lk_ind_init_elim_level
  refine envStepsOk_step7 hsubB34 hemp34 hnd34 (fun Γ h6 hsub hm xs m Q X h =>
    let hb := envSub_trans hsub6 h6
    func_wp_to_wpRoInd4 (lk_ind_init_elim_level_wp Γ _ (cSpec_mono _ _ _ _)
      _ (cSpec_mono _ _ _ _)
      (base_has_wp4 hb (mem_wp4_core (mem_core_obj (by imem7 lkCoreLeanObjSpecs))))
      (base_has_wp4 hb (mem_wp4_core (mem_core_nl (by imem7 lkCoreNameLevelSpecs))))
      (cSpec_has hsub hm _ _ _)
      (base_has_wp4 hb (mem_wp4_core (mem_core_obj (by imem7 lkCoreLeanObjSpecs))))
      (base_has_wp4 hb (mem_wp4_indCore (by imem7 lkIndCoreOwnSpecs)))
      (cSpec_has hsub hm _ _ _)
      (base_has_wp4 hb (mem_wp4_core (mem_core_nl (by imem7 lkCoreNameLevelSpecs)))) xs m Q X h))
    fun hsubB35 hemp35 hnd35 => ?_
  -- 36: init_projs_eta
  refine envStepsOk_step7 hsubB35 hemp35 hnd35 (fun Γ h6 hsub hm xs m Q X h =>
    let hb := envSub_trans hsub6 h6; let hd := hD6 h6
    func_wp_to_wpRoInd4 (lean__add_inductive_fn__init_projs_eta_wp Γ _ (cSpec_mono _ _ _ _)
      hd.2.2.2.2.1 (base_has_wp4 hb (mem_wp4_deps3 (by imem7 lkIndWpDepsSpecs)))
      (base_has_wp4 hb (mem_wp4_core (mem_core_alg (by imem7 lkCoreStrUpdatersSpecs))))
      hd.2.2.2.2.2 (cSpec_has hsub hm _ _ _) xs m Q X h))
    fun hsubB36 hemp36 hnd36 => ?_
  -- 37-41: mk_rec_infos, mk_rec_rules, declare_recursors, check_recursors, run
  refine envStepsOk_step7 hsubB36 hemp36 hnd36 (fun Γ _ hsub _ xs m Q X h =>
    func_wp_to_wpRoInd4
      (InductiveWp6.lean__add_inductive_fn__mk_rec_infos_wp Γ _ hsub xs m Q X h))
    fun hsubB37 hemp37 hnd37 => ?_
  refine envStepsOk_step7 hsubB37 hemp37 hnd37 (fun Γ _ hsub _ xs m Q X h =>
    func_wp_to_wpRoInd4
      (InductiveWp6.lean__add_inductive_fn__mk_rec_rules_wp Γ _ hsub xs m Q X h))
    fun hsubB38 hemp38 hnd38 => ?_
  refine envStepsOk_step7 hsubB38 hemp38 hnd38 (fun Γ _ hsub _ xs m Q X h =>
    func_wp_to_wpRoInd4
      (InductiveWp6.lean__add_inductive_fn__declare_recursors_wp Γ _ hsub xs m Q X h))
    fun hsubB39 hemp39 hnd39 => ?_
  refine envStepsOk_step7 hsubB39 hemp39 hnd39 (fun Γ _ hsub _ xs m Q X h =>
    func_wp_to_wpRoInd4
      (InductiveWp6.lean__add_inductive_fn__check_recursors_wp Γ _ hsub xs m Q X h))
    fun hsubB40 hemp40 hnd40 => ?_
  refine envStepsOk_step7 hsubB40 hemp40 hnd40 (fun Γ _ hsub _ xs m Q X h =>
    func_wp_to_wpRoInd4 (InductiveWp6.lean__add_inductive_fn__run_wp Γ _ hsub xs m Q X h))
    fun hsubB41 hemp41 hnd41 => ?_
  -- 42: lean__add_inductive_core
  refine envStepsOk_step7 hsubB41 hemp41 hnd41 (fun Γ h6 hsub hm xs m Q X h =>
    let hb := envSub_trans hsub6 h6; let hd := hD6 h6
    func_wp_to_wpRoInd4 (lean__add_inductive_core_wp Γ _ (cSpec_mono _ _ _ _)
      _ (cSpec_mono _ _ _ _) hd.1 hd.2.1
      (base_has_wp4 hb (mem_wp4_core (mem_core_obj (by imem7 lkCoreLeanObjSpecs))))
      (cSpec_has hsub hm _ _ _) (cSpec_has hsub hm _ _ _)
      (base_has_wp4 hb (mem_wp4_own3 (by imem7 lkIndWpOwnSpecs))) xs m Q X h))
    fun hsubB42 hemp42 hnd42 => ?_
  -- 43: lk_ind_add_core
  exact envStepsOk_step7 hsubB42 hemp42 hnd42 (fun Γ _ hsub hm xs m Q X h =>
    func_wp_to_wpRoInd4 (lk_ind_add_core_wp Γ _ (cSpec_mono _ _ _ _)
      (cSpec_has hsub hm _ _ _) xs m Q X h))
    fun _ _ _ => trivial

public section

/-- Every function in `lkInd_fns` (`69/69`, `100%`) is in `lkIndFullMod.fns`. -/
theorem lkInd_fns_sub_lkIndFullMod : ∀ fn ∈ lkInd_fns, fn ∈ lkIndFullMod.fns := by
  have inWp4Core : ∀ f ∈ lkIndCoreOwn_fns, f ∈ lkIndFullMod.fns := fun f hf => by
    dsimp only [lkIndFullMod, lkIndFullFns, lkIndWp4CertMod, lkIndWpCertMod, lkIndCoreCertMod]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hf)))))
  have inWp4Own3 : ∀ f ∈ lkIndWpOwn_fns, f ∈ lkIndFullMod.fns := fun f hf => by
    dsimp only [lkIndFullMod, lkIndFullFns, lkIndWp4CertMod, lkIndWpCertMod]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ hf)))
  have inWp4Own4 : ∀ f ∈ lkIndWp4Own_fns, f ∈ lkIndFullMod.fns := fun f hf => by
    dsimp only [lkIndFullMod, lkIndFullFns, lkIndWp4CertMod]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hf))
  have inRem : ∀ f ∈ lkIndRem37_fns, f ∈ lkIndFullMod.fns := fun f hf => by
    dsimp only [lkIndFullMod, lkIndFullFns]; exact List.mem_append_right _ hf
  dsimp only [lkInd_fns, lkIndBaseSrc_fns, lkIndPreCheckSrc_fns, lkIndStateSrc_fns,
    lkIndTcPosSrc_fns, lkIndCheckDeclSrc_fns, lkIndElimSrc_fns, lkIndRecDeclSrc_fns,
    lkIndRecCheckSrc_fns]
  simp only [List.cons_append, List.nil_append]
  repeat
    refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
    · first
        | (refine inWp4Core _ ?_; imem7 lkIndCoreOwn_fns; done)
        | (refine inWp4Own3 _ ?_; imem7 lkIndWpOwn_fns; done)
        | (refine inWp4Own4 _ ?_; imem7 lkIndWp4Own_fns; done)
        | (refine inRem _ ?_; imem7 lkIndRem37_fns; done)
  exact fun _ h => nomatch h

/-- Every function in `lkIndFullMod.fns` (`247/247`) is well-formed. -/
theorem lkIndFullMod_fns_wf : ∀ fn ∈ lkIndFullMod.fns, fn.Wf := by
  have hRemSub : ∀ fn ∈ lkIndRem37_fns, fn ∈ lkInd_fns := by
    dsimp only [lkIndRem37_fns]
    repeat
      refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
      · simp only [lkInd_fns, lkIndBaseSrc_fns, lkIndPreCheckSrc_fns, lkIndStateSrc_fns,
          lkIndTcPosSrc_fns, lkIndCheckDeclSrc_fns, lkIndElimSrc_fns, lkIndRecDeclSrc_fns,
          lkIndRecCheckSrc_fns, List.mem_append, List.mem_cons, true_or, or_true]
    exact fun _ h => nomatch h
  intro fn hfn
  simp only [lkIndFullMod, lkIndFullFns, List.mem_append] at hfn
  rcases hfn with (h1 | h2) | h3
  · exact lkIndWp4CertMod_allFns_wf.mem fn h1
  · simp only [lkIndDecl6_fns, List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact lk_decl_kind_wf
    · exact lk_decl_induct_nparams_wf
    · exact lk_decl_induct_types_wf
    · exact lk_indtype_type_wf
    · exact lk_indtype_has_projections_wf
    · exact lk_indtype_has_eta_wf
  · exact lkInd_fns_wf fn (hRemSub fn h3)

/-- **Closed `247`-Function `ModuleOkRoInd` Certificate Covering `100%` (`69/69`) of `lkInd_fns`**
(`<= std3`, `XPost := False`, zero string-literal `match`, unconditional on `Γext` & `Ψ`)! -/
theorem lkIndFullMod_moduleOkRoInd (Γext : Env) (Ψ : RoState → CodeSpecEnv) :
    ModuleOkRoInd (lkIndFullEnv Γext Ψ) Ψ lkIndFullMod := by
  have hroOk : ∀ fn ∈ lkIndFullMod.fns, fn.checkRoOk [] = true :=
    List.all_eq_true.mp lkIndFullMod_roOk
  refine ⟨LeanQbe.T.Module.allNamesNodup_of_checkAllNamesNodup lkIndFullMod_checkAllNamesNodup,
    LeanQbe.T.Module.rodataWf_of_checkRodataWf (by rfl), fun ro _ _ pre fn post hsplit => ?_⟩
  have hmem : fn ∈ lkIndFullMod.fns := hsplit ▸ by simp
  refine ⟨lkIndFullMod_fns_wf fn hmem, ?_, Fn.roOk_of_checkRoOk (hroOk fn hmem), ?_⟩
  · have hsp : lkIndWp4CertMod.fns ++ (lkIndDecl6_fns ++ lkIndRem37_fns) = pre ++ fn :: post := by
      simpa only [lkIndFullMod, lkIndFullFns, List.append_assoc] using hsplit
    rcases List.append_eq_append_iff.mp hsp with ⟨as, hpre, htail⟩ | ⟨as, hwp4, hpost⟩
    · cases as with
      | nil =>
        simp only [List.append_nil] at hpre
        have hok := LeanQbe.T.Module.checkFnsCallsOk_ok [] (lkIndFullExterns.map Extern.sig)
          lkIndWp4CertMod.fns (lkIndDecl6_fns ++ lkIndRem37_fns) [] fn post
          lkIndFullMod_callsOk_tail (by simpa using htail)
        exact Fn.callsOk_mono (fun x hx => by
          subst hpre; simpa [lkIndFullMod] using hx) hok
      | cons a as' =>
        have htail' : lkIndDecl6_fns ++ lkIndRem37_fns = (a :: as') ++ fn :: post := by
          simpa [List.cons_append] using htail
        have hok := LeanQbe.T.Module.checkFnsCallsOk_ok [] (lkIndFullExterns.map Extern.sig)
          lkIndWp4CertMod.fns (lkIndDecl6_fns ++ lkIndRem37_fns) (a :: as') fn post
          lkIndFullMod_callsOk_tail htail'
        exact Fn.callsOk_mono (fun x hx => by
          subst hpre; simpa [lkIndFullMod, List.append_assoc] using hx) hok
    · cases as with
      | nil =>
        simp only [List.append_nil] at hwp4
        have hok := LeanQbe.T.Module.checkFnsCallsOk_ok [] (lkIndFullExterns.map Extern.sig)
          lkIndWp4CertMod.fns (lkIndDecl6_fns ++ lkIndRem37_fns) [] fn post
          lkIndFullMod_callsOk_tail (by simpa using hpost.symm)
        exact Fn.callsOk_mono (fun x hx => by
          rw [hwp4] at hx; simpa [lkIndFullMod] using hx) hok
      | cons a as' =>
        have hcons := List.cons.inj hpost
        have hwp4' : lkIndWp4CertMod.fns = pre ++ fn :: as' := by rw [hwp4, hcons.1]
        have hok := (lkIndWp4CertMod_moduleOk.fnsOk pre fn as' hwp4').2.1
        exact Fn.callsOk_mono (fun x hx => by
          simp only [lkIndWp4CertMod, List.map_nil, List.append_nil] at hx
          exact List.mem_append_left _ hx) hok
  · have hemp0 : ∀ t ∈ lkIndSteps (Ψ ro), ∀ xs m Q X,
        lkIndBaseEnv Γext t.fn.name t.fn.as t.fn.rs xs m Q X → False := by
      intro t ht xs m Q X h
      have hnm : t.fn.name ∈ lkIndOwnNames :=
        List.mem_map_of_mem (f := fun x : EnvStep => x.fn.name) ht
      dsimp only [lkIndBaseEnv] at h; rw [ite_eq_left hnm] at h; exact h
    have ⟨hsubBase, hSteps⟩ := envFold_ok ro (Ψ ro) (lkIndSteps (Ψ ro)) (lkIndBaseEnv Γext)
      (lkIndBaseEnv_mono Γext) lkIndOwnNames_nodup hemp0 (lkIndSteps_ok ro Γext (Ψ ro))
    intro xs m Q X hpre
    simp only [lkIndFullMod, lkIndFullFns, List.append_assoc, List.mem_append] at hmem
    rcases hmem with hWp4 | hOwn
    · have hfn : fn.name ∈ lkIndWp4CertMod.fns.map Fn.name :=
        List.mem_map_of_mem (f := Fn.name) hWp4
      have hni0 : fn.name ∉ lkIndOwnNames := lkIndWp4_disj_own fn.name hfn
      have hni : fn.name ∉ (lkIndSteps (Ψ ro)).map (·.fn.name) := hni0
      dsimp only [lkIndFullEnv] at hpre
      rw [envFold_notin _ _ _ _ _ hni] at hpre
      dsimp only [lkIndBaseEnv] at hpre
      rw [ite_eq_right hni0, ite_eq_left hfn] at hpre
      rcases hpre with ⟨Q', X', hCert, hQ, hX⟩
      obtain ⟨pre4, post4, hsp4⟩ := List.append_of_mem hWp4
      have hwp4 : Func.wpRoInd ro lkIndWp4CertEnv (Ψ ro) fn.body xs m Q' X' :=
        func_wp_to_wpRoInd4
          ((lkIndWp4CertMod_moduleOk.fnsOk pre4 fn post4 hsp4).2.2 xs m Q' X' hCert)
      exact wpRoInd_conseq (RoState.CodeExtends.refl ro)
        (envSub_trans (lkIndWp4_sub_base Γext) hsubBase)
        (fun _ _ _ _ _ _ _ h => h) hQ hX _ m hwp4
    · have hm : fn ∈ (lkIndSteps (Ψ ro)).map (·.fn) := by
        simpa only [lkIndSteps, lkIndDecl6_fns, lkIndRem37_fns, List.map_cons, List.map_nil,
          List.cons_append, List.nil_append] using List.mem_append.mpr hOwn
      rcases List.mem_map.mp hm with ⟨s, hsm, rfl⟩
      exact hSteps s hsm xs m Q X hpre

/-! ## 4. Concrete Finite-`Mem 64` Closed-Env Non-Vacuity Witnesses & `LkIndFullWpCert` -/

/-- **Concrete Finite-`Mem 64` Witness 1**: compiled `declare_inductive_types_as_axioms` executes
inside closed `lkIndFullMod_moduleOkRoInd` (`Γext := False`, `Ψ := False`, zero mocks) on a
concrete finite `Mem 64` (`ind_types.size = 0`) to `(true, 0#32)` with `m' = m0`. -/
theorem nv_lk_ind_full_declare_axioms_empty :
    let Γf := lkIndFullEnv (fun _ _ _ _ _ _ _ => False) (fun _ _ _ _ _ _ _ _ => False) RoState.empty
    ∃ m0 : Mem 64,
      Func.wpRoInd RoState.empty Γf (fun _ _ _ _ _ _ _ => False)
        lean__add_inductive_fn__declare_inductive_types_as_axioms.body
        (0x1000#64, 0x2000#64, 0x3000#64, ()) m0
        (fun r m' => r = (true, 0#32, ()) ∧ m' = m0) (fun _ _ _ _ => False) := by
  intro Γf
  let m0 : Mem 64 := (Int.toBytes 8 (0#64 : BitVec 64).toInt).At (0x2000#64 + 176#64)
  have hm0 : (cell64 (0x2000#64 + 176#64) 0#64 ⋆ emp) m0 := by
    rw [sep_emp]; exact cell64_bytes (0x2000#64 + 176#64) 0#64
  exact ⟨m0, func_wp_to_wpRoInd4 (lean__add_inductive_fn__declare_inductive_types_as_axioms_wp Γf Γf
    (fun _ _ _ _ _ _ _ h => h) _ m0 _ _ ⟨0, ⟨0#64, emp, hm0, by decide, ⟨rfl, rfl⟩⟩⟩)⟩

/-- **Concrete Finite-`Mem 64` Witness 2**: compiled `lean__check_uniform_ind_occs` executes inside
closed `lkIndFullMod_moduleOkRoInd` (`Γext := False`, `Ψ := False`, zero mocks) on a concrete 8B
heap `LeanObjHdr` (`tag = 0#8 ≠ 6`, calling real compiled `lk_decl_kind` → `lk_obj_tag`) to
`(false, 2#32)` (`LK_IND_ERR_INVALID`) with `m' = m0`. -/
theorem nv_lk_ind_full_check_uniform_non_induct :
    let Γf := lkIndFullEnv (fun _ _ _ _ _ _ _ => False) (fun _ _ _ _ _ _ _ _ => False) RoState.empty
    ∃ m0 : Mem 64,
      Func.wpRoInd RoState.empty Γf (fun _ _ _ _ _ _ _ => False)
        lean__check_uniform_ind_occs.body
        (0x1000#64, 0x2000#64, 0x4000#64, ()) m0
        (fun r m' => r = (false, 2#32, ()) ∧ m' = m0) (fun _ _ _ _ => False) := by
  intro Γf
  let hdr : LeanObjHdr := ⟨0#32, 0#16, 0#8, 0#8⟩
  let m0 : Mem 64 := (LeanObjHdr.bytesRep.toBytes hdr).At 0x4000#64
  have hAt : (LeanObjHdr.bytesRep.atPtr 0x4000#64 hdr ⋆ emp) m0 := by
    rw [sep_emp, LeanObjHdr.bytesRep.atPtr_eq_bytes]; rfl
  have hDK : Γf.Has "lk_decl_kind" lkObjTagSpec := by
    intro xs m Q X hS
    have hni : "lk_decl_kind" ∉ (lkIndSteps (fun _ _ _ _ _ _ _ => False)).tail.map (·.fn.name) :=
      (List.nodup_cons.mp lkIndOwnNames_nodup).1
    change envFold (envBind (lkIndBaseEnv _) "lk_decl_kind" [i64] [i32] lkObjTagSpec)
      (lkIndSteps (fun _ _ _ _ _ _ _ => False)).tail "lk_decl_kind" [i64] [i32] xs m Q X
    rw [envFold_notin _ _ "lk_decl_kind" [i64] [i32] hni]
    dsimp only [envBind]; simp only [and_self, ↓reduceDIte]
    exact ⟨Q, hS, fun _ _ h => h⟩
  refine ⟨m0, func_wp_to_wpRoInd4 (lean__check_uniform_ind_occs_wp Γf Γf
    (fun _ _ _ _ _ _ _ h => h) _ m0 _ _ ?_)⟩
  refine cCall_intro (hDK _ m0 _ _ ?_)
  dsimp only [lkObjTagSpec]
  have hns : isTaggedScalar 0x4000#64 = false := by decide
  rw [hns]; simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨hdr, emp, hAt, ?_⟩
  dsimp only [hdr]
  rw [ite_eq_left (by decide : (0#8 : BitVec 8).setWidth 32 ≠ 6#32)]
  exact ⟨rfl, trivial⟩

/-- Unified Wave 4e Track E4 `Env/Inductive` `100%` (`69/69`) certificate bundle. -/
structure LkIndFullWpCert : Prop where
  acyclicTrie : lkIndFullMod.checkAcyclicTrie = true
  allNodup    : lkIndFullMod.checkAllNamesNodup = true
  fullCount   : lkIndFullMod.fns.length = 247
  indCount    : lkInd_fns.length = 69
  allCovered  : ∀ fn ∈ lkInd_fns, fn ∈ lkIndFullMod.fns
  moduleOk    : ∀ Γext Ψ, ModuleOkRoInd (lkIndFullEnv Γext Ψ) Ψ lkIndFullMod
  witness1    : ∃ m0 : Mem 64,
    Func.wpRoInd RoState.empty
      (lkIndFullEnv (fun _ _ _ _ _ _ _ => False) (fun _ _ _ _ _ _ _ _ => False) RoState.empty)
      (fun _ _ _ _ _ _ _ => False)
      lean__add_inductive_fn__declare_inductive_types_as_axioms.body
      (0x1000#64, 0x2000#64, 0x3000#64, ()) m0
      (fun r m' => r = (true, 0#32, ()) ∧ m' = m0) (fun _ _ _ _ => False)
  witness2    : ∃ m0 : Mem 64,
    Func.wpRoInd RoState.empty
      (lkIndFullEnv (fun _ _ _ _ _ _ _ => False) (fun _ _ _ _ _ _ _ _ => False) RoState.empty)
      (fun _ _ _ _ _ _ _ => False)
      lean__check_uniform_ind_occs.body
      (0x1000#64, 0x2000#64, 0x4000#64, ()) m0
      (fun r m' => r = (false, 2#32, ()) ∧ m' = m0) (fun _ _ _ _ => False)

theorem lkIndFullWpCert : LkIndFullWpCert :=
  ⟨lkIndFullMod_checkAcyclicTrie, lkIndFullMod_checkAllNamesNodup, lkIndFullMod_fns_length,
   lkInd_fns_length, lkInd_fns_sub_lkIndFullMod, lkIndFullMod_moduleOkRoInd,
   nv_lk_ind_full_declare_axioms_empty, nv_lk_ind_full_check_uniform_non_induct⟩

end

private theorem lkIndWp7_std3_bundle : True := by
  let _ := @lk_ind_has_ind_occ_wp
  let _ := @lean__check_uniform_ind_occs_wp
  let _ := @lkIndFullMod_checkAcyclicTrie
  let _ := @lkIndFullMod_checkAllNamesNodup
  let _ := @lkIndFullMod_callsOk_tail
  let _ := @lkIndFullMod_roOk
  let _ := @lkIndFullMod_fns_length
  let _ := @lkInd_fns_length
  let _ := @lkInd_fns_sub_lkIndFullMod
  let _ := @lkIndFullMod_fns_wf
  let _ := @lkIndFullMod_moduleOkRoInd
  let _ := @nv_lk_ind_full_declare_axioms_empty
  let _ := @nv_lk_ind_full_check_uniform_non_induct
  let _ := @lkIndFullWpCert
  trivial

#assert_std3 lkIndWp7_std3_bundle

end LeanQbe.T.Examples.LeanKernel.Env.InductiveWp7
