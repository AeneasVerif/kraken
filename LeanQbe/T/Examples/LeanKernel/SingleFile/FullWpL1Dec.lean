/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL2Plain
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Decode
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arch-Free Unified Frame-Friendly `lk_dec` (Growth `0 → 16` + Fast `del_cap = 16`)
(`SingleFile/FullWpL1Dec`)

Architecture-free (`0` ISA imports, `0` `Core.Cert` / `0` `Env.Cert` imports,
`set_option framecalc.check true`, `XPost := False`, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`):

Provides ONE unified frame-friendly `lk_dec` contract `sfDecGenSpec` directly over
`MultiHeapInv rt regs live` (allowing arbitrary non-Lean C0 allocations such as `abRaw`, `decls`,
`envRaw`, `stRaw`, and hash-table buffers to remain live in `live` untouched!):

1. **`sfDelPushGenSpec` (`lk_del_push`):** handles BOTH `del_cap = 0` (`¬ MultiMayOom regs 128`,
   allocating 16 slots `128 B` and pushing `o`) AND fast-path `del_len < del_cap = 16` (writing
   `del_stack[del_len] = o`, incrementing `del_len`, zero reallocs!).
2. **`sfDecChildGenSpec` (`lk_dec_child`):** handles scalars/null (`no-op`), shared `1 < rc < 2^31`
   (decrements `rc` in place), and last-ref `rc = 1` (calls `sfDelPushGenSpec`).
3. **`sfDropChildrenGenSpec` (`lk_drop_children`):** handles `LK_TAG_STRING` (`tag = 249`, 0
children)
   and ANY constructor `tag ≤ lkMaxCtorTag` with `other = cs.length` children (`< 256`).
4. **`sfDecGenSpec` (`lk_dec`):** handles scalars/null, shared `1 < rc < 2^31` (`lkDecNonFreeSpec`),
   AND exact zero-leak iterative freeing of ANY finite constructor/string DAG starting from either
   `del_cap = 0` or `del_cap = 16`, decrementing `rm.liveObjs` by exact node count!
5. **Destroy Wrappers over `sfDecGenSpec`:**
   - `sfCanonΓL1_has_ngen_destroy_gen`
   - `sfCanonΓL1_has_expr_map_destroy_gen`
   - `sfCanonΓL1_has_expr_pset_destroy_gen`
   - `sfCanonΓL1_has_free_obj_array_gen`
   - `sfL2_has_tc_state_destroy_gen` (plugs directly into `FullWpL3Plain`'s `S_stDest`!).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Dec

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.RbMap
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Abstract
open LeanQbe.T.Examples.LeanKernel.Core.ExprMap
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.WhnfCore
open LeanQbe.T.Examples.LeanKernel.Env.C0pp1Prelude
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
open LeanQbe.T.Examples.LeanKernel.SingleFile.Decode
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDecode
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpBadHdr
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpEmbed
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL2Api
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Decode
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env2
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Check
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL2Plain
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.FullWpL1Dec leaked arch imports: {arch.toList}"

public section

attribute [local irreducible] sfCanonΓL1

private theorem list_sublist_of_filter_eq {α : Type _} (p : α → Bool) {xs ys : List α}
    (h : ys.filter p = xs) : List.Sublist xs ys :=
  h ▸ List.filter_sublist

private theorem lkCore_sub_rtCoreEnv {fs : List Fn}
    (h : List.Sublist fs lkCoreFullMod.fns) : List.Sublist fs lkSfRtCoreEnv_fns := by
  dsimp only [lkSfRtCoreEnv_fns]
  exact h.trans ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    (List.sublist_append_left _ _)))))))))))))

private theorem lkCore_and_exprMap_sub_rtCoreEnv {fs1 fs2 : List Fn}
    (h1 : List.Sublist fs1 lkCoreFullMod.fns) (h2 : List.Sublist fs2 lkExprMap_fns) :
    List.Sublist (fs1 ++ fs2) lkSfRtCoreEnv_fns := by
  dsimp only [lkSfRtCoreEnv_fns]
  have h1' : List.Sublist fs1
      (lkCoreFullMod.fns ++ lkDecl_fns ++ lkSfEnvLocalCore_fns ++ lkSfEnvLocalRt_fns ++
       Env.Std3CleanCacheC0.lkStd3CleanCache_fns ++
       lkWhnfCore_fns ++ lkC0pp1Util_fns ++ lkRbMap_fns ++ lkSfBufferCore_fns) :=
    h1.trans ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))))))))
  exact (h1'.append h2).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    (List.sublist_append_left _ _))))

private theorem lkCore_and_localCtx_sub_rtCoreEnv {fs1 fs2 : List Fn}
    (h1 : List.Sublist fs1 lkCoreFullMod.fns) (h2 : List.Sublist fs2 lkLocalCtx_fns) :
    List.Sublist (fs1 ++ fs2) lkSfRtCoreEnv_fns := by
  dsimp only [lkSfRtCoreEnv_fns]
  have h1' : List.Sublist fs1
      (lkCoreFullMod.fns ++ lkDecl_fns ++ lkSfEnvLocalCore_fns ++ lkSfEnvLocalRt_fns ++
       Env.Std3CleanCacheC0.lkStd3CleanCache_fns ++
       lkWhnfCore_fns ++ lkC0pp1Util_fns ++ lkRbMap_fns ++ lkSfBufferCore_fns ++ lkExprMap_fns) :=
    h1.trans ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      (List.sublist_append_left _ _)))))))))
  exact (h1'.append h2).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)))

private theorem sfL1_has_of_sub (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {callees : List Fn} {f : Fn} {S : Spec f.as f.rs}
    (hSub : List.Sublist (callees ++ [f]) lkSfRtCoreEnv_fns)
    (hLive : ((callees ++ [f]).map Fn.name).all sfIsLiveName = true)
    (hfWf : f.Wf)
    (hCalls : Module.checkFnsCallsOk [] (callees.map Fn.sig) [] [f] = true)
    (hNoInd : fnNoCallInd f = true) (hxf : S.XFree)
    (hWp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wp (sfCanonΓL1 lkSfRtLiveMod ro) f.body xs m Q (fun _ _ _ _ => False)) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name S := by
  have hSub0 := sublist_rtLive_filter_split hSub
  have hfLive : (callees ++ [f]).filter (fun g => sfIsLiveName g.name) = callees ++ [f] :=
    List.filter_eq_self.mpr fun g hg => List.all_eq_true.mp hLive g.name (List.mem_map_of_mem hg)
  rw [hfLive] at hSub0
  have hcalls : f.callsOk (callees.map Fn.sig ++ []) [] := by
    have hc := Module.checkFnsCallsOk_ok [] (callees.map Fn.sig) [] [f] [] f [] hCalls rfl
    simpa using hc
  unfold sfCanonΓL1 at hWp ⊢
  generalize lkSfRtLiveMod.fns = fnsL at hnd hSub0 hWp ⊢
  exact foldFnEnv_has_of_sublist_prefix (Ψ := sfBotCodeSpec) (extSigs := [])
    (fun _ _ _ _ _ _ _ _ h => False.elim h) hnd hSub0 (fun _ h => nomatch h)
    hfWf hcalls hNoInd hxf hWp

theorem sf_array64_split_idx {base : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    (hi : i < xs.length) (hfit : xs.length * 8 ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 base xs ⋆ R) m) :
    (cell64 (base + BitVec.ofNat 64 (i * 8)) (xs[i]'hi) ⋆
     (array64 base (xs.take i) ⋆
      array64 (base + BitVec.ofNat 64 ((i + 1) * 8)) (xs.drop (i + 1)) ⋆ R)) m := by
  have hAux : ∀ (ys : List (BitVec 64)) (b : BitVec 64) (j : Nat) (hj : j < ys.length),
      ys.length * 8 ≤ 2 ^ 64 →
      array64 b ys =
        (array64 b (ys.take j) ⋆ cell64 (b + BitVec.ofNat 64 (j * 8)) (ys[j]'hj) ⋆
         array64 (b + BitVec.ofNat 64 ((j + 1) * 8)) (ys.drop (j + 1))) := by
    intro ys; induction ys with
    | nil => intro _ _ hj; cases hj
    | cons hd tl ih =>
      intro b j hj hfl
      cases j with
      | zero =>
        simp only [List.take_zero, List.drop_succ_cons, List.drop_zero, Nat.zero_mul,
          BitVec.add_zero, Nat.zero_add, Nat.one_mul, List.getElem_cons_zero, array64, emp_sep]
        rfl
      | succ j' =>
        have hj' : j' < tl.length := Nat.lt_of_succ_lt_succ hj
        have htl := ih (b + 8) j' hj' (by simp at hfl; omega)
        have ha1 : b + 8 + BitVec.ofNat 64 (j' * 8) = b + BitVec.ofNat 64 ((j' + 1) * 8) := by
          rw [BitVec.add_assoc, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
            ← BitVec.ofNat_add]; congr 2; omega
        have ha2 : b + 8 + BitVec.ofNat 64 ((j' + 1) * 8) =
            b + BitVec.ofNat 64 ((j' + 1 + 1) * 8) := by
          rw [BitVec.add_assoc, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
            ← BitVec.ofNat_add]; congr 2; omega
        rw [ha1, ha2] at htl
        simp only [List.take_succ_cons, List.drop_succ_cons, List.getElem_cons_succ, array64]
        rw [htl]; simp only [sep_assoc]
  rw [hAux xs base i hi hfit] at hm
  framecalc using hm

theorem sf_array64_merge_idx {base : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    {v : BitVec 64} (hi : i < xs.length) (hfit : xs.length * 8 ≤ 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 (base + BitVec.ofNat 64 (i * 8)) v ⋆
           (array64 base (xs.take i) ⋆
            array64 (base + BitVec.ofNat 64 ((i + 1) * 8)) (xs.drop (i + 1)) ⋆ R)) m) :
    (array64 base (xs.set i v) ⋆ R) m := by
  have hAux : ∀ (ys : List (BitVec 64)) (b : BitVec 64) (j : Nat) (hj : j < ys.length),
      ys.length * 8 ≤ 2 ^ 64 →
      array64 b (ys.set j v) =
        (array64 b (ys.take j) ⋆ cell64 (b + BitVec.ofNat 64 (j * 8)) v ⋆
         array64 (b + BitVec.ofNat 64 ((j + 1) * 8)) (ys.drop (j + 1))) := by
    intro ys; induction ys with
    | nil => intro _ _ hj; cases hj
    | cons hd tl ih =>
      intro b j hj hfl
      cases j with
      | zero =>
        simp only [List.set_cons_zero, List.take_zero, List.drop_succ_cons, List.drop_zero,
          Nat.zero_mul, BitVec.add_zero, Nat.zero_add, Nat.one_mul, array64, emp_sep]
        rfl
      | succ j' =>
        have hj' : j' < tl.length := Nat.lt_of_succ_lt_succ hj
        have htl := ih (b + 8) j' hj' (by simp at hfl; omega)
        have ha1 : b + 8 + BitVec.ofNat 64 (j' * 8) = b + BitVec.ofNat 64 ((j' + 1) * 8) := by
          rw [BitVec.add_assoc, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
            ← BitVec.ofNat_add]; congr 2; omega
        have ha2 : b + 8 + BitVec.ofNat 64 ((j' + 1) * 8) =
            b + BitVec.ofNat 64 ((j' + 1 + 1) * 8) := by
          rw [BitVec.add_assoc, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
            ← BitVec.ofNat_add]; congr 2; omega
        rw [ha1, ha2] at htl
        simp only [List.set_cons_succ, List.take_succ_cons, List.drop_succ_cons, array64]
        rw [htl]; simp only [sep_assoc]
  rw [hAux xs base i hi hfit]
  framecalc using hm

/-! ## 1. Unified `lk_del_push` (Growth `0 → 16` + Fast Path `del_len < 16`) -/

/-- Fast-path `lk_del_push` spec when `del_len < del_cap = 16` (no realloc!). -/
@[expose] def sfDelPushFast16Spec : Spec [i64, i64] [i64] :=
  fun (rt, o, ()) m Q _ =>
    ∃ (rm : LkRtMeta) (ds : List (BitVec 64)) (R : Mem 64 → Prop),
      rm.delLen < 16 ∧ rm.delCap = 16 ∧ ds.length = 16 ∧
      (lkRtMetaMem rt rm ⋆ array64 rm.delStack ds ⋆ R) m ∧
      ∀ m', (lkRtMetaMem rt { rm with delLen := rm.delLen + 1 } ⋆
             array64 rm.delStack (ds.set rm.delLen o) ⋆ R) m' → Q (1#64, ()) m'

/-- Unified `lk_del_push` spec: `0 → 16` growth OR `del_len < 16` fast push. -/
@[expose] def sfDelPushGenSpec : Spec [i64, i64] [i64] :=
  fun xs m Q X => sfDelPushGrow0Spec xs m Q X ∨ sfDelPushFast16Spec xs m Q X

theorem sfDelPushGenSpec_mono : SfSpecMono sfDelPushGenSpec := by
  rintro ⟨rt, o, ⟨⟩⟩ m Q1 Q2 _ _ h imp
  rcases h with h0 | hF
  · rcases h0 with ⟨regs, live, rm, R, hst, hlen, hcap, hno, hm, hq⟩
    exact Or.inl ⟨regs, live, rm, R, hst, hlen, hcap, hno, hm,
      fun np regs' cap rest m' h1 h2 h3 h4 h5 h6 h7 h8 hm' =>
        imp _ _ (hq np regs' cap rest m' h1 h2 h3 h4 h5 h6 h7 h8 hm')⟩
  · rcases hF with ⟨rm, ds, R, hlt, hcap, hlen, hm, hq⟩
    exact Or.inr ⟨rm, ds, R, hlt, hcap, hlen, hm, fun m' hm' => imp _ _ (hq m' hm')⟩

theorem lk_del_push_gen_wp (Γ : Env)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec) :
    ∀ xs m Q X, sfDelPushGenSpec xs m Q X → Func.wp Γ lk_del_push.body xs m Q X := by
  intro xs m Q X h
  rcases h with h0 | hF
  · exact lk_del_push_grow0_wp Γ hRealloc xs m Q X h0
  · dsimp [lk_del_push]; rcases xs with ⟨rt, o, ⟨⟩⟩
    rcases hF with ⟨rm, ds, R, hlt, hcap, hlen, hm, hq⟩
    unfold Func.wp lk_del_push_body
    have hi : rm.delLen < ds.length := by omega
    have hsp := sf_array64_split_idx hi (by omega) (m := m) (by framecalc using hm)
    have hmul : BitVec.ofNat 64 rm.delLen * 8#64 = BitVec.ofNat 64 (rm.delLen * 8) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), show (8 % 2 ^ 64) = 8 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hadd1 : BitVec.ofNat 64 rm.delLen + 1#64 = BitVec.ofNat 64 (rm.delLen + 1) := by
      rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
    have hult : (BitVec.ofNat 64 rm.delLen).ult (BitVec.ofNat 64 rm.delCap) = true := by
      rw [hcap]; unfold BitVec.ult
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rm.delLen < 2 ^ 64),
        show 16 % 2 ^ 64 = 16 from by decide, decide_eq_true_eq]; omega
    unfold lkRtMetaMem at hsp
    rw [← hmul] at hsp
    sym => fsteps; tactic =>
      rename_i m' hm'
      have hmg := sf_array64_merge_idx (base := rm.delStack) (xs := ds) (i := rm.delLen) (v := o)
        hi (by omega) (R := lkRtMetaMem rt { rm with delLen := rm.delLen + 1 } ⋆ R) (m := m')
        (by unfold lkRtMetaMem; dsimp only; rw [← hadd1, ← hmul]; framecalc using hm')
      framecalc using hmg

theorem sfCanonΓL1_has_del_push_gen (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_del_push" sfDelPushGenSpec := by
  have hRealloc := sfCanonΓL1_has_mheap_realloc ro hnd
  have hSub : List.Sublist ([c0_mheap_realloc] ++ [lk_del_push]) lkSfRtCoreEnv_fns := by
    have h1 : List.Sublist [c0_mheap_realloc] c0MultiHeapMod.fns :=
      list_sublist_of_filter_eq (fun f => f.name == "c0_mheap_realloc") rfl
    have h2 : List.Sublist [lk_del_push] lkObj_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_del_push") rfl
    exact lkCore_sub_rtCoreEnv (lkCore_sub_of_parts h1 h2 (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _))
  exact sfL1_has_of_sub ro hnd hSub (by t_kernel_rfl) lk_del_push_wf (by t_kernel_rfl)
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_del_push_gen_wp _ hRealloc xs m Q _ hs)

/-! ## 2. Unified `lk_dec_child`, `lk_drop_children`, & `lk_dec` (`sfDecGenSpec`) -/

/-- Unified non-OOM `lk_dec_child` spec: scalar/null (`no-op`), shared `1 < rc < 2^31` (in-place
decrement), OR last-ref `rc = 1` (calls `sfDelPushGenSpec`). -/
@[expose] def sfDecChildGenSpec : Spec [i64, i64] [i64] :=
  fun (rt, c, ()) m Q _ =>
    if c = 0#64 ∨ isTaggedScalar c = true then Q (1#64, ()) m
    else
      ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
        (LeanObjHdr.bytesRep.atPtr c hdr ⋆ R) m ∧
        if hdr.rc = 1#32 then
          sfCps sfDelPushGenSpec (rt, c, ()) (fun (ok, ()) m1 => ok = 1#64 ∧ Q (1#64, ()) m1) m
        else
          1 < hdr.rc.toNat ∧ hdr.rc.toNat < 2 ^ 31 ∧
          ∀ m', (LeanObjHdr.bytesRep.atPtr c (lkDecRc1 hdr) ⋆ R) m' → Q (1#64, ()) m'

theorem sfDecChildGenSpec_mono : SfSpecMono sfDecChildGenSpec := by
  rintro ⟨rt, c, ⟨⟩⟩ m Q1 Q2 _ _ h imp
  dsimp only [sfDecChildGenSpec] at h ⊢
  by_cases hsc : c = 0#64 ∨ isTaggedScalar c = true
  · rw [ite_eq_left hsc] at h ⊢; exact imp _ _ h
  · rw [ite_eq_right hsc] at h ⊢
    rcases h with ⟨hdr, R, hm, hbr⟩
    refine ⟨hdr, R, hm, ?_⟩
    by_cases h1 : hdr.rc = 1#32
    · rw [ite_eq_left h1] at hbr ⊢
      exact sfCps_mono sfDelPushGenSpec_mono hbr fun ⟨ok, ⟨⟩⟩ m1 ⟨hok, hq⟩ => ⟨hok, imp _ _ hq⟩
    · rw [ite_eq_right h1] at hbr ⊢
      exact ⟨hbr.1, hbr.2.1, fun m' hm' => imp _ _ (hbr.2.2 m' hm')⟩

theorem lk_dec_child_gen_wp (Γ : Env)
    (hPush : Γ.Has "lk_del_push" sfDelPushGenSpec) :
    ∀ xs m Q X, sfDecChildGenSpec xs m Q X → Func.wp Γ lk_dec_child.body xs m Q X := by
  dsimp [lk_dec_child]; rintro ⟨rt, c, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_dec_child_body; dsimp only [sfDecChildGenSpec] at h
  by_cases hsc : c = 0#64 ∨ isTaggedScalar c = true
  · rw [ite_eq_left hsc] at h
    rcases hsc with rfl | ht
    · sym => fsteps
    · have hand1 : c &&& 1#64 ≠ 0#64 := fun hz => by
        have hfalse := (isTaggedScalar_false_iff_and1_eq c).mpr hz
        rw [ht] at hfalse; cases hfalse
      by_cases hc0 : c = 0#64
      · subst hc0; sym => fsteps
      · sym => fsteps
  · rw [ite_eq_right hsc] at h
    have ⟨hc0, hns⟩ := not_or.mp hsc
    have hnsf : isTaggedScalar c = false := Bool.eq_false_iff.mpr hns
    have hand0 := (isTaggedScalar_false_iff_and1_eq c).mp hnsf
    rcases h with ⟨hdr, R, hm, hbr⟩
    have hmW : (cell64 c hdr.toWord ⋆ R) m := hm
    by_cases hrc1 : hdr.rc = 1#32
    · rw [ite_eq_left hrc1] at hbr
      have hrcW : hdr.toWord &&& 0xFFFFFFFF#64 = 1#64 := by
        rw [leanObjHdr_toWord_low32 hdr, hrc1]; rfl
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hPush; dsimp only [vals, Arg.val]
        exact sfDelPushGenSpec_mono _ _ _ _ _ _ hbr fun ⟨ok, ⟨⟩⟩ m1 ⟨hok, hq⟩ => by
          subst hok; sym => fsteps
    · rw [ite_eq_right hrc1] at hbr
      rcases hbr with ⟨hgt1, hlt31, hk⟩
      have hlow := leanObjHdr_toWord_low32 hdr
      have hrc_tn : (hdr.toWord &&& 0xFFFFFFFF#64).toNat = hdr.rc.toNat := by
        rw [hlow, FC.bv32_setWidth64_toNat]
      have hrcPos : hdr.toWord &&& 0xFFFFFFFF#64 ≠ 0#64 := fun hz => by
        have := congrArg BitVec.toNat hz; rw [hrc_tn] at this; simp at this; omega
      have hrcNe1 : hdr.toWord &&& 0xFFFFFFFF#64 ≠ 1#64 := fun hz => by
        have := congrArg BitVec.toNat hz; rw [hrc_tn] at this; simp at this; omega
      have hrcNeF : hdr.toWord &&& 0xFFFFFFFF#64 ≠ 0xFFFFFFFF#64 := fun hz => by
        have := congrArg BitVec.toNat hz; rw [hrc_tn] at this; simp at this; omega
      have hst' : (hdr.toWord &&& 0xFFFFFFFF#64).toNat ≤ (0x7FFFFFFF#64 : BitVec 64).toNat := by
        rw [hrc_tn]; change _ ≤ 0x7FFFFFFF; omega
      have ⟨hstep, _, hsub⟩ := lkDecRc1_shared_eq hdr hgt1 hlt31
      sym => fsteps; tactic =>
        rename_i hm1; change (cell64 c (lkDecRc1 hdr).toWord ⋆ R) _
        rw [hstep, ← leanObjHdr_withRc_toWord, ← hsub]; framecalc using hm1

theorem sfCanonΓL1_has_dec_child_gen (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_dec_child" sfDecChildGenSpec := by
  have hPush := sfCanonΓL1_has_del_push_gen ro hnd
  have hSub : List.Sublist ([lk_del_push] ++ [lk_dec_child]) lkSfRtCoreEnv_fns := by
    have h2 : List.Sublist [lk_del_push, lk_dec_child] lkObj_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_del_push" || f.name == "lk_dec_child") rfl
    exact lkCore_sub_rtCoreEnv (lkCore_sub_of_parts (List.nil_sublist _) h2 (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _))
  exact sfL1_has_of_sub ro hnd hSub (by t_kernel_rfl) lk_dec_child_wf (by t_kernel_rfl)
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_dec_child_gen_wp _ hPush xs m Q _ hs)

/-- Inductive CPS specification for dropping `cs[idx..n-1]` inside `lk_drop_children` on a ctor. -/
@[expose] def sfDropChildrenLoopSpec (rt cur : BitVec 64) :
    Nat → List (BitVec 64) → Mem 64 → Post [i64] → Prop
  | _, [], m, K => K (1#64, ()) m
  | idx, c :: rest, m, K =>
    (∃ R0, (cell64 (cur + 8#64 + BitVec.ofNat 64 (idx * 8)) c ⋆ R0) m) ∧
    sfCps sfDecChildGenSpec (rt, c, ()) (fun (ok, ()) m1 =>
      ok = 1#64 ∧
      ∃ R1, (cell64 (cur + 8#64 + BitVec.ofNat 64 (idx * 8)) c ⋆ R1) m1 ∧
      ∀ m2, (cell64 (cur + 8#64 + BitVec.ofNat 64 (idx * 8)) 1#64 ⋆ R1) m2 →
        sfDropChildrenLoopSpec rt cur (idx + 1) rest m2 K) m

/-- Unified `lk_drop_children` spec: `LK_TAG_STRING` (`tag = 249`, 0 children) OR any ctor
`tag ≤ lkMaxCtorTag` with `other = cs.length` children (`< 256`). -/
@[expose] def sfDropChildrenGenSpec : Spec [i64, i64] [i64] :=
  fun (rt, cur, ()) m Q _ =>
    ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
      (LeanObjHdr.bytesRep.atPtr cur hdr ⋆ R) m ∧
      if hdr.tag = 249#8 then Q (1#64, ()) m
      else
        hdr.tag.toNat ≤ lkMaxCtorTag ∧
        ∃ cs : List (BitVec 64),
          cs.length = hdr.other.toNat ∧
          sfDropChildrenLoopSpec rt cur 0 cs m Q

theorem sfDropChildrenLoopSpec_mono (rt cur : BitVec 64) :
    ∀ idx cs m Q1 Q2, (∀ r m', Q1 r m' → Q2 r m') →
      sfDropChildrenLoopSpec rt cur idx cs m Q1 → sfDropChildrenLoopSpec rt cur idx cs m Q2
  | _, [], _, _, _, imp, h => imp _ _ h
  | idx, _ :: rest, _, Q1, Q2, imp, ⟨hcell, hstep⟩ =>
    ⟨hcell, sfCps_mono sfDecChildGenSpec_mono hstep fun ⟨_, ⟨⟩⟩ _ ⟨hok, R1, hm1, hk⟩ =>
      ⟨hok, R1, hm1,
        fun m2 hm2 => sfDropChildrenLoopSpec_mono rt cur (idx + 1) rest m2 Q1 Q2 imp (hk m2 hm2)⟩⟩

theorem sfDropChildrenGenSpec_mono : SfSpecMono sfDropChildrenGenSpec := by
  rintro ⟨rt, cur, ⟨⟩⟩ m Q1 Q2 _ _ ⟨hdr, R, hm, hbr⟩ imp
  refine ⟨hdr, R, hm, ?_⟩
  by_cases hs : hdr.tag = 249#8
  · rw [ite_eq_left hs] at hbr ⊢; exact imp _ _ hbr
  · rw [ite_eq_right hs] at hbr ⊢
    rcases hbr with ⟨ht, cs, hlen, hlp⟩
    exact ⟨ht, cs, hlen, sfDropChildrenLoopSpec_mono rt cur 0 cs m Q1 Q2 imp hlp⟩

theorem lk_drop_children_gen_wp (Γ : Env)
    (hDC : Γ.Has "lk_dec_child" sfDecChildGenSpec) :
    ∀ xs m Q X, sfDropChildrenGenSpec xs m Q X → Func.wp Γ lk_drop_children.body xs m Q X := by
  dsimp [lk_drop_children]; rintro ⟨rt, cur, ⟨⟩⟩ m Q X ⟨hdr, R, hm, hbr⟩
  unfold Func.wp lk_drop_children_body
  have hmW : (cell64 cur hdr.toWord ⋆ R) m := hm
  have htag_eq : (hdr.toWord >>> (56 : BitVec 64)) &&& 255#64 = hdr.tag.setWidth 64 := by
    change (hdr.toWord >>> (56 : Nat)) &&& 255#64 = _; exact leanObjHdr_toWord_tag hdr
  have htag_tn : ((hdr.toWord >>> (56 : BitVec 64)) &&& 255#64).toNat = hdr.tag.toNat := by
    rw [htag_eq, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := hdr.tag.isLt; omega)]
  by_cases hstr : hdr.tag = 249#8
  · rw [ite_eq_left hstr] at hbr
    have htagW : (hdr.toWord >>> (56 : BitVec 64)) &&& 255#64 = 249#64 := by
      rw [htag_eq, hstr]; rfl
    sym => fsteps
  · rw [ite_eq_right hstr] at hbr
    rcases hbr with ⟨htle, cs, hlen, hlp⟩
    unfold lkMaxCtorTag at htle
    have hoth_eq : (hdr.toWord >>> (48 : BitVec 64)) &&& 255#64 = BitVec.ofNat 64 cs.length := by
      have h1 : (hdr.toWord >>> (48 : BitVec 64)) &&& 255#64 = hdr.other.setWidth 64 := by
        change (hdr.toWord >>> (48 : Nat)) &&& 255#64 = _; exact leanObjHdr_toWord_other hdr
      rw [h1, hlen]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := hdr.other.isLt; omega)]
    have hoth_tn : ((hdr.toWord >>> (48 : BitVec 64)) &&& 255#64).toNat = cs.length := by
      rw [hoth_eq, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by rw [hlen]; have := hdr.other.isLt; omega)]
    have hcsLt : cs.length < 256 := by rw [hlen]; exact hdr.other.isLt
    sym => fsteps_nogrp; ftactic =>
      refine wp_while_record_mem (ts := [i64]) (α := BitVec 64)
        (fun i => (i, ())) (fun i => cs.length - i.toNat)
        (fun i ml =>
          i.toNat ≤ cs.length ∧ sfDropChildrenLoopSpec rt cur i.toNat (cs.drop i.toNat) ml Q)
        (fun _L hL => by
          dsimp only [wp, vals, Arg.val]
          exact hL 0#64 m ⟨Nat.zero_le _, by simpa using hlp⟩)
        fun _L i ml ⟨hile, hcur⟩ ih => ?_
      dsimp only [Blocks.get] at hile hcur ⊢
      by_cases hilt : i.toNat < cs.length
      · have hult : i.ult ((hdr.toWord >>> (48 : BitVec 64)) &&& 255#64) = true := by
          unfold BitVec.ult; rw [hoth_tn]; exact decide_eq_true hilt
        have hdrop : cs.drop i.toNat = cs[i.toNat] :: cs.drop (i.toNat + 1) :=
          List.drop_eq_getElem_cons hilt
        rw [hdrop] at hcur; rcases hcur with ⟨⟨R0, hc0⟩, hstep⟩
        have hm8 : i * 8#64 = BitVec.ofNat 64 (i.toNat * 8) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_mul, BitVec.toNat_ofNat,
            show (8#64 : BitVec 64).toNat = 8 from rfl]
        have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        rw [← hm8] at hc0
        have hNext : ∃ _ : Unit, ∀ y ml', cs.length - y.toNat < cs.length - i.toNat →
            (y.toNat ≤ cs.length ∧ sfDropChildrenLoopSpec rt cur y.toNat (cs.drop y.toNat) ml' Q) →
            _L (y, ()) ml' := ⟨(), ih⟩
        clear ih hm hmW
        sym => fsteps_nogrp; ftactic =>
          refine sf_wp_call_m hDC sfDecChildGenSpec_mono hstep fun ⟨ok, ⟨⟩⟩ m1 ⟨hok, R1, hm1,
            hk2⟩ => ?_
          subst hok; rw [← hm8] at hm1
          sym => fsteps_nogrp; ftactic =>
            rcases hNext with ⟨_, hNext⟩
            exact hNext (i + 1#64) _ (by rw [hi1]; omega)
              ⟨by rw [hi1]; omega, by rw [hi1]; exact hk2 _ (by rw [← hm8]; framecalc)⟩
      · have hult : i.ult ((hdr.toWord >>> (48 : BitVec 64)) &&& 255#64) = false := by
          unfold BitVec.ult; rw [hoth_tn]; exact decide_eq_false (by omega)
        have hnil : cs.drop i.toNat = [] := List.drop_eq_nil_of_le (by omega)
        rw [hnil] at hcur; dsimp only [sfDropChildrenLoopSpec] at hcur; clear ih
        sym => fsteps

theorem sfCanonΓL1_has_drop_children_gen (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_drop_children" sfDropChildrenGenSpec := by
  have hDC := sfCanonΓL1_has_dec_child_gen ro hnd
  have hSub : List.Sublist ([c0_mheap_free,
    lk_dec_child] ++ [lk_drop_children]) lkSfRtCoreEnv_fns := by
    have h1 : List.Sublist [c0_mheap_free] c0MultiHeapMod.fns :=
      list_sublist_of_filter_eq (fun f => f.name == "c0_mheap_free") rfl
    have h2 : List.Sublist [lk_dec_child, lk_drop_children] lkObj_fns :=
      list_sublist_of_filter_eq (fun f =>
        f.name == "lk_dec_child" || f.name == "lk_drop_children") rfl
    exact lkCore_sub_rtCoreEnv (lkCore_sub_of_parts h1 h2 (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _))
  exact sfL1_has_of_sub ro hnd hSub (by t_kernel_rfl) lk_drop_children_wf (by t_kernel_rfl)
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_drop_children_gen_wp _ hDC xs m Q _ hs)

/-- Inductive fuel-indexed CPS specification for the `while (1)` drain loop inside `lk_dec`!
At step `n + 1`, drops `cur`'s children (`sfDropChildrenGenSpec`), zeros `*(u64*)cur`, frees `cur`
via `c0_mheap_free`, decrements `rm.liveObjs`, and if `rm.delLen = 0` returns `1#32` else pops
`del_stack[delLen - 1]` and continues at step `n`! -/
@[expose] def sfDecDrainLoopSpec (rt : BitVec 64) : Nat → BitVec 64 → Mem 64 → Post [i32] → Prop
  | 0, _, _, _ => False
  | n + 1, cur, m, Q =>
    sfCps sfDropChildrenGenSpec (rt, cur, ()) (fun (ok, ()) m1 =>
      ok = 1#64 ∧
      ∃ (w0 : BitVec 64) (cap : Nat) (regs : List RegionEntry) (live : AllocMap)
        (rm : LkRtMeta) (R : Mem 64 → Prop),
        cur ≠ 0#64 ∧ 8 ≤ cap ∧ cap ≤ 2 ^ 64 ∧ live cur = some cap ∧
        1 ≤ rm.liveObjs ∧ rm.liveObjs < 2 ^ 64 ∧
        (cell64 cur w0 ⋆ region (cur + 8#64) (cap - 8) ⋆
         MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 ∧
        ∀ (regs' : List RegionEntry) (m2 : Mem 64), SameRegionsGeom regs regs' →
          if hd0 : rm.delLen = 0 then
            (MultiHeapInv rt regs' (AllocMap.erase live cur) ⋆
             lkRtMetaMem rt { rm with liveObjs := rm.liveObjs - 1 } ⋆ R) m2 →
            Q (1#32, ()) m2
          else
            rm.delLen < 2 ^ 64 ∧
            ((MultiHeapInv rt regs' (AllocMap.erase live cur) ⋆
              lkRtMetaMem rt { rm with liveObjs := rm.liveObjs - 1, delLen := rm.delLen - 1 } ⋆
                R) m2 →
             ∃ (ds : List (BitVec 64)) (Rd : Mem 64 → Prop) (hle : rm.delLen ≤ ds.length),
               ds.length * 8 ≤ 2 ^ 64 ∧
               (array64 rm.delStack ds ⋆ Rd) m2 ∧
               sfDecDrainLoopSpec rt n (ds[rm.delLen - 1]'(by omega)) m2 Q)) m

/-- Unified frame-friendly `lk_dec` spec supporting BOTH `lkDecNonFreeSpec` (scalars + shared
`rc > 1`) AND exact zero-leak iterative freeing (`sfDecDrainLoopSpec`) starting from either
`del_cap = 0` or `del_cap = 16`! -/
@[expose] def sfDecGenSpec : Spec [i64, i64] [i32] :=
  fun (rt, o, ()) m Q X =>
    lkDecNonFreeSpec (rt, o, ()) m Q X ∨
    (o ≠ 0#64 ∧ isTaggedScalar o = false ∧
     ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop) (n : Nat),
       hdr.rc = 1#32 ∧ (LeanObjHdr.bytesRep.atPtr o hdr ⋆ R) m ∧
       sfDecDrainLoopSpec rt n o m Q)

theorem sfDecDrainLoopSpec_mono (rt : BitVec 64) :
    ∀ n cur m Q1 Q2, (∀ r m', Q1 r m' → Q2 r m') →
      sfDecDrainLoopSpec rt n cur m Q1 → sfDecDrainLoopSpec rt n cur m Q2
  | 0, _, _, _, _, _, h => False.elim h
  | n + 1, cur, m, Q1, Q2, imp, h =>
    sfCps_mono sfDropChildrenGenSpec_mono h fun ⟨ok, ⟨⟩⟩ m1 ⟨hok, w0, cap, regs, live, rm, R,
      hcur, hle8, hfit, hlv, hlo, hloLt, hm1, hk2⟩ =>
      ⟨hok, w0, cap, regs, live, rm, R, hcur, hle8, hfit, hlv, hlo, hloLt, hm1,
        fun regs' m2 hg => by
          have h2 := hk2 regs' m2 hg
          by_cases hd0 : rm.delLen = 0
          · rw [dite_eq_left hd0] at h2 ⊢; exact fun hm2 => imp _ _ (h2 hm2)
          · rw [dite_eq_right hd0] at h2 ⊢
            refine ⟨h2.1, fun hm2 => ?_⟩
            rcases h2.2 hm2 with ⟨ds, Rd, hle, hfd, hmd, hnext⟩
            exact ⟨ds, Rd, hle, hfd, hmd, sfDecDrainLoopSpec_mono rt n _ m2 Q1 Q2 imp hnext⟩⟩

theorem sfDecGenSpec_mono : SfSpecMono sfDecGenSpec := by
  rintro ⟨rt, o, ⟨⟩⟩ m Q1 Q2 _ _ h imp
  rcases h with hnf | ⟨h1, h2, hdr, R, n, hrc, hm, hlp⟩
  · exact Or.inl (by
      dsimp only [lkDecNonFreeSpec] at hnf ⊢
      by_cases hs : o = 0#64 ∨ isTaggedScalar o = true
      · rw [ite_eq_left hs] at hnf ⊢; exact imp _ _ hnf
      · rw [ite_eq_right hs] at hnf ⊢
        rcases hnf with ⟨hdr, R, hl, hm, hk⟩
        exact ⟨hdr, R, hl, hm, fun m' hm' => imp _ _ (hk m' hm')⟩)
  · exact Or.inr ⟨h1, h2, hdr, R, n, hrc, hm, sfDecDrainLoopSpec_mono rt n o m Q1 Q2 imp hlp⟩

theorem lk_dec_gen_wp (Γ : Env)
    (hDrop : Γ.Has "lk_drop_children" sfDropChildrenGenSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Q X, sfDecGenSpec xs m Q X → Func.wp Γ lk_dec.body xs m Q X := by
  rintro ⟨rt, o, ⟨⟩⟩ m Q X h
  rcases h with hnf | ⟨ho0, hns, hdr, R, n, hrc1, hm, hlp⟩
  · -- Non-freeing path: identical to `lk_dec_nonfree_wp` (handles scalar/null & `rc > 1`)!
    exact lk_dec_nonfree_wp Γ (rt, o, ()) m Q X hnf
  · dsimp [lk_dec]; unfold Func.wp lk_dec_body
    have hand0 := (isTaggedScalar_false_iff_and1_eq o).mp hns
    have hmW : (cell64 o hdr.toWord ⋆ R) m := hm
    have hrcW : hdr.toWord &&& 0xFFFFFFFF#64 = 1#64 := by
      rw [leanObjHdr_toWord_low32 hdr, hrc1]; rfl
    have hrcNe0 : hdr.toWord &&& 0xFFFFFFFF#64 ≠ 0#64 := by rw [hrcW]; decide
    sym => fsteps_nogrp; ftactic =>
      refine wp_join_group (fun _ m' => m' = m) ?_ ?_
      · intro _J _ m' rfl
        refine wp_while_record_mem (ts := [i64]) (α := Nat × BitVec 64)
          (fun s => (s.2, ())) (fun s => s.1)
          (fun s ml => sfDecDrainLoopSpec rt s.1 s.2 ml Q)
          (fun _L hL => hL (n, o) m' hlp)
          fun _L ⟨k, cur⟩ ml hcur ih => ?_
        dsimp only [Blocks.get] at hcur ⊢
        cases k with
        | zero => exact False.elim hcur
        | succ k' =>
          clear hm hmW
          sym => fsteps_nogrp; ftactic =>
            refine sf_wp_call_m hDrop sfDropChildrenGenSpec_mono hcur
              fun ⟨ok, ⟨⟩⟩ m1 ⟨hok, w0, cap, regs, live, rm, R1, hcur0, hle8, hfit, hlv,
                hlo, hloLt, hm1, hk2⟩ => ?_
            subst hok
            sym => fsteps_nogrp; ftactic =>
              rename_i m1w hm1w
              have hm1Reg : (region cur cap ⋆ (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
                R1)) m1w := by
                have h8 : (region cur 8 ⋆ (region (cur + 8#64) (cap - 8) ⋆
                    MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R1)) m1w :=
                  sep_mono (P := cell64 cur 0#64) (fun _ h =>
                    cell64_to_region8 h) (by framecalc using hm1w)
                have hmg := sf_region_merge (a := cur) (n₁ := 8) (n₂ := cap - 8) (by omega)
                  (m := m1w) (by framecalc using h8)
                rw [show 8 + (cap - 8) = cap by omega] at hmg
                framecalc using hmg
              apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val, c0MheapFreeSpec]
              refine ⟨regs, live, lkRtMetaMem rt rm ⋆ R1, ?_⟩
              rw [ite_eq_right hcur0]
              refine ⟨cap, hlv, by framecalc using hm1Reg, fun regs' m2 hg hm2 => ?_⟩
              have hsub1 : BitVec.ofNat 64 rm.liveObjs - 1#64 =
                BitVec.ofNat 64 (rm.liveObjs - 1) := by
                apply BitVec.eq_of_toNat_eq
                have hle1 : (1#64 : BitVec 64) ≤ BitVec.ofNat 64 rm.liveObjs := by
                  rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega
                rw [BitVec.toNat_sub_of_le hle1]
                simp only [BitVec.toNat_ofNat]; omega
              unfold lkRtMetaMem at hm2
              by_cases hd0 : rm.delLen = 0
              · have hd0bv : BitVec.ofNat 64 rm.delLen = 0#64 := by rw [hd0]
                clear ih
                sym => fsteps; tactic =>
                  rename_i m' hm2w
                  have h2 := hk2 regs' m' hg
                  rw [dite_eq_left hd0] at h2
                  exact h2 (by unfold lkRtMetaMem; dsimp only; rw [← hsub1]; framecalc using hm2w)
              · have h2raw := hk2 regs' m2 hg
                rw [dite_eq_right hd0] at h2raw
                have hdLt : rm.delLen < 2 ^ 64 := h2raw.1
                have hdPos : 0 < rm.delLen := Nat.pos_of_ne_zero hd0
                have hdNe0 : BitVec.ofNat 64 rm.delLen ≠ 0#64 := fun h => by
                  have := congrArg BitVec.toNat h
                  simp only [BitVec.toNat_ofNat] at this; omega
                have hsubD : BitVec.ofNat 64 rm.delLen - 1#64 = BitVec.ofNat 64 (rm.delLen - 1) :=
                  by
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_sub_of_le (by
                    rw [BitVec.le_def]; simp only
                      [BitVec.toNat_ofNat]; omega)]
                  simp only [BitVec.toNat_ofNat]; omega
                have hmulD : BitVec.ofNat 64 (rm.delLen - 1) * 8#64 =
                    BitVec.ofNat 64 ((rm.delLen - 1) * 8) := by
                  apply BitVec.eq_of_toNat_eq
                  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
                clear hm1 hm1w hm1Reg
                sym => fsteps_nogrp; ftactic =>
                  rename_i m3 hm3
                  have h2 := hk2 regs' m3 hg
                  rw [dite_eq_right hd0] at h2
                  rcases h2.2 (by
                    unfold lkRtMetaMem; dsimp only; rw [← hsub1, ← hsubD]; framecalc using hm3) with
                    ⟨ds, Rd, hle, hfd, hmd, hnext⟩
                  have hi : rm.delLen - 1 < ds.length := by omega
                  have hspD := sf_array64_split_idx hi hfd (m := m3) (by framecalc using hmd)
                  rw [← hmulD] at hspD
                  have hLnext : _L (ds[rm.delLen - 1]'hi, ()) m3 :=
                    ih (k', ds[rm.delLen - 1]'hi) m3 (Nat.lt_succ_self k') hnext
                  clear ih hm2 hm3 hmd
                  sym => fsteps
      · intro J hJ
        sym => fsteps; tactic => rfl

theorem sfCanonΓL1_has_dec_gen (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_dec" sfDecGenSpec := by
  have hDrop := sfCanonΓL1_has_drop_children_gen ro hnd
  have hFree := sfCanonΓL1_has_mheap_free ro hnd
  have hSub : List.Sublist ([c0_mheap_free, lk_drop_children] ++ [lk_dec]) lkSfRtCoreEnv_fns := by
    have h1 : List.Sublist [c0_mheap_free] c0MultiHeapMod.fns :=
      list_sublist_of_filter_eq (fun f => f.name == "c0_mheap_free") rfl
    have h2 : List.Sublist [lk_drop_children, lk_dec] lkObj_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_drop_children" || f.name == "lk_dec") rfl
    exact lkCore_sub_rtCoreEnv (lkCore_sub_of_parts h1 h2 (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _))
  exact sfL1_has_of_sub ro hnd hSub (by t_kernel_rfl) lk_dec_wf (by t_kernel_rfl)
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_dec_gen_wp _ hDrop hFree xs m Q _ hs)

/-! ## 3. Destroy Capabilities Over `sfDecGenSpec` (`ngen`, `ExprMap`, `ExprPset`,
  `free_obj_array`, `tc_state_destroy`) -/

/-- `lk_ngen_destroy(rt, ng)` spec over `sfDecGenSpec` (zero-leak growth `del_stack: 0 → 16`!). -/
@[expose] def sfNgenDestroyGenSpec : Spec [i64, i64] [] :=
  fun (rt, ng, ()) m Q _ =>
    ∃ (pfx next : BitVec 64) (R : Mem 64 → Prop),
      (sfNameGenMem ng pfx next ⋆ R) m ∧
      ∀ m1, (sfNameGenMem ng 1#64 0#64 ⋆ R) m1 →
        sfDecGenSpec (rt, pfx, ()) m1 (fun _ m2 => Q () m2) (fun _ _ _ _ => False)

theorem sfCanonΓL1_has_ngen_destroy_gen (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ngen_destroy" sfNgenDestroyGenSpec := by
  have hDec := sfCanonΓL1_has_dec_gen ro hnd
  have hSub : List.Sublist ([lk_dec] ++ [lk_ngen_destroy]) lkSfRtCoreEnv_fns := by
    have hObj : List.Sublist [lk_dec] lkObj_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_dec") rfl
    have hCore := lkCore_sub_of_parts (List.nil_sublist _) hObj (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    have hLc : List.Sublist [lk_ngen_destroy] lkLocalCtx_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_ngen_destroy") rfl
    exact lkCore_and_localCtx_sub_rtCoreEnv hCore hLc
  refine sfL1_has_of_sub ro hnd hSub (by t_kernel_rfl) lk_ngen_destroy_wf (by t_kernel_rfl)
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h) ?_
  rintro ⟨rt, ng, ⟨⟩⟩ m Q ⟨pfx, next, R, hm, hk⟩
  dsimp [lk_ngen_destroy]; unfold Func.wp lk_ngen_destroy_body
  unfold sfNameGenMem at hm
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
    exact sfDecGenSpec_mono _ _ _ _ _ _ (hk _ (by unfold sfNameGenMem; framecalc))
      fun _ _ hq => by sym => fsteps

/-- Slot-clearing CPS over `sfDecGenSpec` for `lk_expr_map_clear` / `lk_expr_map_destroy`. -/
@[expose] def sfExprMapClearSlotsGenSpec (rt es : BitVec 64) (Fc : Mem 64 → Prop) :
    List LkExprMapEntryVal → List LkExprMapEntryVal → Mem 64 → (Mem 64 → Prop) → Prop
  | _, [], m, K => K m
  | done, e :: rest, m, K =>
    if e.state = 1#32 then
      sfDecGenSpec (rt, e.key, ()) m (fun _ m1 =>
        ∃ F1, (Fc ⋆ lkExprMapEntriesMem es (done ++ e :: rest) ⋆ F1) m1 ∧
        sfDecGenSpec (rt, e.val, ()) m1 (fun _ m2 =>
          ∃ F2, (Fc ⋆ lkExprMapEntriesMem es (done ++ e :: rest) ⋆ F2) m2 ∧
          ∀ m3, (Fc ⋆ lkExprMapEntriesMem es (done ++ LkExprMapEntryVal.empty :: rest) ⋆ F2) m3 →
            sfExprMapClearSlotsGenSpec rt es Fc (done ++ [LkExprMapEntryVal.empty]) rest m3 K)
          (fun _ _ _ _ => False)) (fun _ _ _ _ => False)
    else
      sfExprMapClearSlotsGenSpec rt es Fc (done ++ [e]) rest m K

theorem sfExprMapClearSlotsGenSpec_mono (rt es : BitVec 64) (Fc : Mem 64 → Prop) :
    ∀ done rest m (K1 K2 : Mem 64 → Prop), (∀ m', K1 m' → K2 m') →
      sfExprMapClearSlotsGenSpec rt es Fc done rest m K1 →
      sfExprMapClearSlotsGenSpec rt es Fc done rest m K2
  | _, [], _, _, _, imp, h => imp _ h
  | done, e :: rest, m, K1, K2, imp, h => by
    dsimp only [sfExprMapClearSlotsGenSpec] at h ⊢
    by_cases hu : e.state = 1#32
    · rw [ite_eq_left hu] at h ⊢
      refine sfDecGenSpec_mono _ _ _ _ _ _ h fun _ m1 ⟨F1, hm1, h2⟩ =>
        ⟨F1, hm1, sfDecGenSpec_mono _ _ _ _ _ _ h2 fun _ m2 ⟨F2, hm2, hk3⟩ =>
          ⟨F2, hm2, fun m3 hm3 =>
            sfExprMapClearSlotsGenSpec_mono rt es Fc (done ++ [LkExprMapEntryVal.empty]) rest m3
              K1 K2 imp (hk3 m3 hm3)⟩⟩
    · rw [ite_eq_right hu] at h ⊢
      exact sfExprMapClearSlotsGenSpec_mono rt es Fc (done ++ [e]) rest m K1 K2 imp h

/-- `lk_expr_map_clear(rt, p)` spec over `sfDecGenSpec`. -/
@[expose] def sfExprMapClearGenSpec : Spec [i64, i64] [] :=
  fun (rt, p, ()) m Q _ =>
    ∃ (es cap len : BitVec 64) (R : Mem 64 → Prop),
      let Fc := lkExprMapHdrMem p es cap len
      if es = 0#64 then
        (Fc ⋆ R) m ∧ ∀ m', (lkExprMapHdrMem p es cap 0#64 ⋆ R) m' → Q () m'
      else
        ∃ (slots : List LkExprMapEntryVal),
          cap.toNat = slots.length ∧ slots.length * 24 < 2 ^ 64 ∧
          (lkExprMapEntriesMem es slots ⋆ Fc ⋆ R) m ∧
          sfExprMapClearSlotsGenSpec rt es Fc [] slots m (fun m1 =>
            ∃ R1, (Fc ⋆ R1) m1 ∧
            ∀ m2, (lkExprMapHdrMem p es cap 0#64 ⋆ R1) m2 → Q () m2)

/-- `lk_expr_map_destroy(rt, p)` spec over `sfDecGenSpec`. -/
@[expose] def sfExprMapDestroyGenSpec : Spec [i64, i64] [] :=
  fun (rt, p, ()) m Q _ =>
    ∃ (es cap len : BitVec 64) (R : Mem 64 → Prop),
      let Fc := lkExprMapHdrMem p es cap len
      if es = 0#64 then
        (Fc ⋆ R) m ∧ ∀ m', (lkExprMapHdrMem p 0#64 0#64 0#64 ⋆ R) m' → Q () m'
      else
        ∃ (slots : List LkExprMapEntryVal),
          cap.toNat = slots.length ∧ slots.length * 24 < 2 ^ 64 ∧
          (lkExprMapEntriesMem es slots ⋆ Fc ⋆ R) m ∧
          sfExprMapClearSlotsGenSpec rt es Fc [] slots m (fun m1 =>
            ∃ R1, (Fc ⋆ R1) m1 ∧
            ∀ m2, (lkExprMapHdrMem p es cap 0#64 ⋆ R1) m2 →
              c0MheapFreeSpec (rt, es, ()) m2 (fun _ m3 =>
                ∃ R2, (lkExprMapHdrMem p es cap 0#64 ⋆ R2) m3 ∧
                ∀ m', (lkExprMapHdrMem p 0#64 0#64 0#64 ⋆ R2) m' → Q () m')
                (fun _ _ _ _ => False))

private theorem sf_c0MheapFreeSpec_mono {xs : Tup Val [i64, i64]} {m : Mem 64}
    {Q1 Q2 : Post []} {X1 X2 : XPost}
    (h : c0MheapFreeSpec xs m Q1 X1) (imp : ∀ r m', Q1 r m' → Q2 r m') :
    c0MheapFreeSpec xs m Q2 X2 := by
  rcases xs with ⟨mh, p, ⟨⟩⟩; rcases h with ⟨regs, live, R, hbr⟩; refine ⟨regs, live, R, ?_⟩
  by_cases hp : p = 0#64
  · rw [ite_eq_left hp] at hbr ⊢; exact ⟨hbr.1, fun m' hm' => imp _ _ (hbr.2 m' hm')⟩
  · rw [ite_eq_right hp] at hbr ⊢; rcases hbr with ⟨cap, hl, hm, hk⟩
    exact ⟨cap, hl, hm, fun r' m' hg hm' => imp _ _ (hk r' m' hg hm')⟩

theorem sfExprMapDestroyGenSpec_mono : SfSpecMono sfExprMapDestroyGenSpec := by
  rintro ⟨rt, p, ⟨⟩⟩ m Q1 Q2 _ _ ⟨es, cap, len, R, hbr⟩ imp
  refine ⟨es, cap, len, R, ?_⟩; dsimp only at hbr ⊢
  by_cases hes : es = 0#64
  · rw [ite_eq_left hes] at hbr ⊢; exact ⟨hbr.1, fun m' hm' => imp _ _ (hbr.2 m' hm')⟩
  · rw [ite_eq_right hes] at hbr ⊢; rcases hbr with ⟨slots, hc, hf, hm, hlp⟩
    refine ⟨slots, hc, hf, hm, sfExprMapClearSlotsGenSpec_mono rt es _ [] slots m _ _
      (fun m1 ⟨R1, hm1, hk2⟩ => ⟨R1, hm1, fun m2 hm2 =>
        sf_c0MheapFreeSpec_mono (hk2 m2 hm2) fun () m3 ⟨R2, hm3, hk4⟩ =>
          ⟨R2, hm3, fun m4 hm4 => imp _ _ (hk4 m4 hm4)⟩⟩) hlp⟩

private theorem lkExprMapEntriesMem_split_gen {es : BitVec 64}
    {pref rest : List LkExprMapEntryVal} {ent : LkExprMapEntryVal}
    {idx : BitVec 64} {Fc F : Mem 64 → Prop} {m : Mem 64}
    (hlen : pref.length = idx.toNat) (hmul : idx * 24#64 = BitVec.ofNat 64 (idx.toNat * 24))
    (hm : (lkExprMapEntriesMem es (pref ++ ent :: rest) ⋆ Fc ⋆ F) m) :
    (ent.atPtr (es + idx * 24#64) ⋆
     (lkExprMapEntriesMem es pref ⋆
      lkExprMapEntriesMem (es + BitVec.ofNat 64 ((pref.length + 1) * 24)) rest ⋆ Fc ⋆ F)) m := by
  have hAux : ∀ (a : List LkExprMapEntryVal) (b : BitVec 64),
      lkExprMapEntriesMem b (a ++ ent :: rest) =
        (lkExprMapEntriesMem b a ⋆ ent.atPtr (b + BitVec.ofNat 64 (a.length * 24)) ⋆
         lkExprMapEntriesMem (b + BitVec.ofNat 64 ((a.length + 1) * 24)) rest) := by
    intro a; induction a with
    | nil =>
      intro b; simp only [List.nil_append, List.length_nil, Nat.zero_mul, BitVec.add_zero,
        Nat.zero_add, Nat.one_mul, lkExprMapEntriesMem, emp_sep]
    | cons x xs ih =>
      intro b; simp only [List.cons_append, List.length_cons, lkExprMapEntriesMem]
      rw [ih (b + 24#64)]
      have ha1 : b + 24#64 + BitVec.ofNat 64 (xs.length * 24) =
          b + BitVec.ofNat 64 ((xs.length + 1) * 24) := by
        rw [BitVec.add_assoc, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl,
          ← BitVec.ofNat_add]; congr 2; omega
      have ha2 : b + 24#64 + BitVec.ofNat 64 ((xs.length + 1) * 24) =
          b + BitVec.ofNat 64 ((xs.length + 1 + 1) * 24) := by
        rw [BitVec.add_assoc, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl,
          ← BitVec.ofNat_add]; congr 2; omega
      rw [ha1, ha2]; simp only [sep_assoc]
  rw [hAux pref es, hlen, ← hmul] at hm
  rw [hlen]
  framecalc using hm

private theorem lkExprMapEntriesMem_unsplit_gen {es : BitVec 64}
    {pref rest : List LkExprMapEntryVal} {ent : LkExprMapEntryVal}
    {idx : BitVec 64} {Fc F : Mem 64 → Prop} {m : Mem 64}
    (hlen : pref.length = idx.toNat) (hmul : idx * 24#64 = BitVec.ofNat 64 (idx.toNat * 24))
    (hm : (ent.atPtr (es + idx * 24#64) ⋆
           (lkExprMapEntriesMem es pref ⋆
            lkExprMapEntriesMem (es + BitVec.ofNat 64 ((pref.length + 1) * 24)) rest ⋆ Fc ⋆ F)) m) :
    (Fc ⋆ lkExprMapEntriesMem es (pref ++ ent :: rest) ⋆ F) m := by
  have hAux : ∀ (a : List LkExprMapEntryVal) (b : BitVec 64),
      lkExprMapEntriesMem b (a ++ ent :: rest) =
        (lkExprMapEntriesMem b a ⋆ ent.atPtr (b + BitVec.ofNat 64 (a.length * 24)) ⋆
         lkExprMapEntriesMem (b + BitVec.ofNat 64 ((a.length + 1) * 24)) rest) := by
    intro a; induction a with
    | nil =>
      intro b; simp only [List.nil_append, List.length_nil, Nat.zero_mul, BitVec.add_zero,
        Nat.zero_add, Nat.one_mul, lkExprMapEntriesMem, emp_sep]
    | cons x xs ih =>
      intro b; simp only [List.cons_append, List.length_cons, lkExprMapEntriesMem]
      rw [ih (b + 24#64)]
      have ha1 : b + 24#64 + BitVec.ofNat 64 (xs.length * 24) =
          b + BitVec.ofNat 64 ((xs.length + 1) * 24) := by
        rw [BitVec.add_assoc, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl,
          ← BitVec.ofNat_add]; congr 2; omega
      have ha2 : b + 24#64 + BitVec.ofNat 64 ((xs.length + 1) * 24) =
          b + BitVec.ofNat 64 ((xs.length + 1 + 1) * 24) := by
        rw [BitVec.add_assoc, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl,
          ← BitVec.ofNat_add]; congr 2; omega
      rw [ha1, ha2]; simp only [sep_assoc]
  rw [hAux pref es, hlen, ← hmul]; rw [hlen] at hm; framecalc using hm

theorem lk_expr_map_clear_gen_wp (Γ : Env) (hDec : Γ.Has "lk_dec" sfDecGenSpec) :
    ∀ xs m Q X, sfExprMapClearGenSpec xs m Q X → Func.wp Γ lk_expr_map_clear.body xs m Q X := by
  dsimp [lk_expr_map_clear]; rintro ⟨rt, p, ⟨⟩⟩ m Q X ⟨es, cap, len, R, hbr⟩
  unfold Func.wp lk_expr_map_clear_body; dsimp only at hbr
  let Fc := lkExprMapHdrMem p es cap len
  by_cases hes : es = 0#64
  · rw [ite_eq_left hes] at hbr; rcases hbr with ⟨hm, hq⟩; subst hes
    unfold lkExprMapHdrMem at hm; sym => fsteps; tactic => unfold lkExprMapHdrMem; framecalc
  · rw [ite_eq_right hes] at hbr; rcases hbr with ⟨slots, hcap, hfit, hm, hlp⟩
    have hm' : (lkExprMapHdrMem p es cap len ⋆ lkExprMapEntriesMem es slots ⋆ R) m := by
      framecalc using hm
    unfold lkExprMapHdrMem at hm'
    sym => fsteps_nogrp; ftactic =>
      refine wp_join_state0 (α := Unit)
        (fun _ m1 => ∃ R1 : Mem 64 → Prop,
          (Fc ⋆ R1) m1 ∧ ∀ m2, (lkExprMapHdrMem p es cap 0#64 ⋆ R1) m2 → Q () m2) ?_ ?_
      · rintro _J _ m1 ⟨R1, hFc1, hk2⟩
        dsimp only [Blocks.get]; dsimp only [Fc, lkExprMapHdrMem] at hFc1
        clear hm hm'
        sym => fsteps; tactic => unfold lkExprMapHdrMem; framecalc
      · intro J hJ
        clear hm'
        sym => fsteps_nogrp; ftactic =>
          refine wp_while_record_mem (ts := [i64]) (α := BitVec 64)
            (fun i => (i, ())) (fun i => slots.length - i.toNat)
            (fun i ml => i.toNat ≤ slots.length ∧
              (∃ Fi, (lkExprMapEntriesMem es
                ((slots.take i.toNat).map lkExprMapClearEntry ++ slots.drop i.toNat) ⋆ Fc ⋆
                  Fi) ml) ∧
              sfExprMapClearSlotsGenSpec rt es Fc
                ((slots.take i.toNat).map lkExprMapClearEntry) (slots.drop i.toNat) ml
                (fun m1 => ∃ R1, (Fc ⋆ R1) m1 ∧
                  ∀ m2, (lkExprMapHdrMem p es cap 0#64 ⋆ R1) m2 → Q () m2))
            (fun _L hL => hL 0#64 m ⟨Nat.zero_le _, ⟨R, by simpa using hm⟩, by simpa using hlp⟩)
            fun _L i m1 ⟨hile, ⟨Fi, hm1⟩, hds1⟩ ih => ?_
          dsimp only [Blocks.get] at hile hm1 hds1 ⊢
          by_cases hilt : i.toNat < slots.length
          · have hult : i.ult cap = true := by unfold BitVec.ult; rw [hcap]; simp [hilt]
            have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            have hmul : i * 24#64 = BitVec.ofNat 64 (i.toNat * 24) := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_mul, show (24#64 : BitVec 64).toNat = 24 from rfl,
                BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            let pref := (slots.take i.toNat).map lkExprMapClearEntry
            let ent := slots[i.toNat]
            let rest := slots.drop (i.toNat + 1)
            have hdrop : slots.drop i.toNat = ent :: rest := List.drop_eq_getElem_cons hilt
            have htake1 : (slots.take (i.toNat + 1)).map lkExprMapClearEntry =
                pref ++ [lkExprMapClearEntry ent] := by
              rw [List.take_succ_eq_append_getElem hilt, List.map_append, List.map_singleton]
            have hprefLen : pref.length = i.toNat := by
              simp only [pref, List.length_map,
                List.length_take]; omega
            rw [hdrop] at hm1 hds1
            have hmSp := lkExprMapEntriesMem_split_gen hprefLen hmul hm1
            unfold LkExprMapEntryVal.atPtr at hmSp
            clear hm
            by_cases hu : ent.state = 1#32
            · have hclr : lkExprMapClearEntry ent = LkExprMapEntryVal.empty :=
                by simp [lkExprMapClearEntry, hu]
              dsimp only [sfExprMapClearSlotsGenSpec] at hds1; rw [ite_eq_left hu] at hds1; clear
                hm1
              sym => fsteps_nogrp; ftactic =>
                refine wp_join_state0 (α := Unit) (fun _ m4 => _L (i + 1#64, ()) m4)
                  (fun _J2 _ m4 hm4 => by
                    dsimp only [Blocks.get]; sym => fsteps; tactic =>
                      exact hm4)
                  fun J2 hJ2 => ?_
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                  refine sfDecGenSpec_mono _ _ _ _ _ _ hds1 fun _ m2 ⟨F1, hm2, hdec2⟩ => ?_
                  have hm2Sp := lkExprMapEntriesMem_split_gen (es := es) (pref := pref) (ent := ent)
                    (rest := rest) (Fc := Fc) (F := F1) (m :=
                      m2) hprefLen hmul (by framecalc using hm2)
                  unfold LkExprMapEntryVal.atPtr at hm2Sp; clear hmSp hm2
                  sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                    refine sfDecGenSpec_mono _ _ _ _ _ _ hdec2 fun _ m3 ⟨F2, hm3, hk4⟩ => ?_
                    have hm3Sp := lkExprMapEntriesMem_split_gen (es := es) (pref := pref) (ent :=
                      ent)
                      (rest := rest) (Fc := Fc) (F := F2) (m :=
                        m3) hprefLen hmul (by framecalc using hm3)
                    unfold LkExprMapEntryVal.atPtr at hm3Sp; clear hm3 hm2Sp
                    sym => fsteps; tactic =>
                      rename_i m4 hm4
                      have hm4' := lkExprMapEntriesMem_unsplit_gen (es := es) (rest := rest)
                        (ent := LkExprMapEntryVal.empty) (Fc := Fc) (F := F2) (m :=
                          m4) hprefLen hmul
                        (by
                          unfold LkExprMapEntryVal.atPtr LkExprMapEntryVal.empty; framecalc using
                            hm4)
                      apply hJ2 () m4 (ih (i + 1#64) m4 (by rw [hi1]; omega) ?_)
                      refine ⟨by rw [hi1]; omega, ⟨F2, ?_⟩, ?_⟩
                      · rw [hi1, htake1, hclr,
                          List.append_assoc]; exact (show (lkExprMapEntriesMem es
                          (pref ++ LkExprMapEntryVal.empty :: rest) ⋆ Fc ⋆
                            F2) m4 by framecalc using hm4')
                      · rw [hi1, htake1, hclr]; exact hk4 m4 hm4'
            · have hclr : lkExprMapClearEntry ent = ent := by simp [lkExprMapClearEntry, hu]
              dsimp only [sfExprMapClearSlotsGenSpec] at hds1; rw [ite_eq_right hu] at hds1
              have hnext : _L (i + 1#64, ()) m1 := by
                apply ih (i + 1#64) m1 (by rw [hi1]; omega)
                rw [hi1, htake1, hclr]
                exact ⟨by omega, ⟨Fi, by rw [List.append_assoc]; exact hm1⟩, hds1⟩
              clear ih hm1
              sym => fsteps_nogrp; ftactic =>
                refine wp_join_state0 (α := Unit) (fun _ m4 => _L (i + 1#64, ()) m4)
                  (fun _J2 _ m4 hm4 => by
                    dsimp only [Blocks.get]; sym => fsteps; tactic =>
                      exact hm4)
                  fun J2 hJ2 => ?_
                have hJ' := hJ2 () m1 hnext
                sym => fsteps; tactic => exact hJ'
          · have hult : i.ult cap = false := by unfold BitVec.ult; rw [hcap]; simp [hilt]
            have hnil : slots.drop i.toNat = [] := List.drop_eq_nil_of_le (by omega)
            rw [hnil] at hds1; dsimp only [sfExprMapClearSlotsGenSpec] at hds1
            clear ih hm hm1; have hJ1 := hJ () m1 hds1
            sym => fsteps; tactic => exact hJ1

theorem sfCanonΓL1_has_expr_map_destroy_gen (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_map_destroy" sfExprMapDestroyGenSpec := by
  have hDec := sfCanonΓL1_has_dec_gen ro hnd
  have hFr := sfCanonΓL1_has_mheap_free ro hnd
  have hClr : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_map_clear" sfExprMapClearGenSpec := by
    have h1 : List.Sublist [lk_dec] lkObj_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_dec") rfl
    have hCore := lkCore_sub_of_parts (List.nil_sublist _) h1 (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    have hEm : List.Sublist [lk_expr_map_clear] lkExprMap_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_expr_map_clear") rfl
    have hSub : List.Sublist ([lk_dec] ++ [lk_expr_map_clear]) lkSfRtCoreEnv_fns :=
      lkCore_and_exprMap_sub_rtCoreEnv hCore hEm
    exact sfL1_has_of_sub ro hnd hSub (by t_kernel_rfl) lk_expr_map_clear_wf (by t_kernel_rfl)
      (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_expr_map_clear_gen_wp _ hDec xs m Q _ hs)
  have h1 : List.Sublist [c0_mheap_free] c0MultiHeapMod.fns :=
    list_sublist_of_filter_eq (fun f => f.name == "c0_mheap_free") rfl
  have hCore := lkCore_sub_of_parts h1 (List.nil_sublist _) (List.nil_sublist _)
    (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
  have hEm : List.Sublist [lk_expr_map_clear, lk_expr_map_destroy] lkExprMap_fns :=
    list_sublist_of_filter_eq (fun f =>
      f.name == "lk_expr_map_clear" || f.name == "lk_expr_map_destroy") rfl
  have hSub : List.Sublist ([c0_mheap_free, lk_expr_map_clear] ++ [lk_expr_map_destroy])
      lkSfRtCoreEnv_fns := by
    have hCore' : [c0_mheap_free].Sublist lkCoreFullMod.fns := by
      simpa only [List.append_nil] using hCore
    exact show List.Sublist ([c0_mheap_free] ++ [lk_expr_map_clear, lk_expr_map_destroy])
      lkSfRtCoreEnv_fns from lkCore_and_exprMap_sub_rtCoreEnv hCore' hEm
  refine sfL1_has_of_sub ro hnd hSub (by t_kernel_rfl) lk_expr_map_destroy_wf (by t_kernel_rfl)
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h) ?_
  rintro ⟨rt, p, ⟨⟩⟩ m Q ⟨es, cap, len, R, hbr⟩
  dsimp [lk_expr_map_destroy]; unfold Func.wp lk_expr_map_destroy_body; dsimp only at hbr
  by_cases hes : es = 0#64
  · rw [ite_eq_left hes] at hbr; rcases hbr with ⟨hm, hq⟩; subst hes
    apply wp_call_of_spec; apply hClr; dsimp only [vals, Arg.val, sfExprMapClearGenSpec]
    refine ⟨0#64, cap, len, R, ?_⟩; rw [ite_eq_left rfl]
    refine ⟨hm, fun m1 hm1 => ?_⟩
    unfold lkExprMapHdrMem at hm1; sym => fsteps; tactic => unfold lkExprMapHdrMem; framecalc
  · rw [ite_eq_right hes] at hbr; rcases hbr with ⟨slots, hcap, hfit, hm, hlp⟩
    apply wp_call_of_spec; apply hClr; dsimp only [vals, Arg.val, sfExprMapClearGenSpec]
    refine ⟨es, cap, len, R, ?_⟩; rw [ite_eq_right hes]
    refine ⟨slots, hcap, hfit, hm, sfExprMapClearSlotsGenSpec_mono rt es _ [] slots m _ _
      (fun m1 ⟨R1, hm1, hk2⟩ => ⟨R1, hm1, fun m2 hm2 => ?_⟩) hlp⟩
    have hfr := hk2 m2 hm2
    unfold lkExprMapHdrMem at hm2
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hFr; dsimp only [vals, Arg.val]
      refine sf_c0MheapFreeSpec_mono hfr fun () m3 ⟨R2, hm3, hk4⟩ => ?_
      unfold lkExprMapHdrMem at hm3; sym => fsteps; tactic => unfold lkExprMapHdrMem; framecalc

/-- Slot-clearing CPS over `sfDecGenSpec` for `lk_expr_pset_clear` / `lk_expr_pset_destroy`. -/
@[expose] def sfExprPsetClearSlotsGenSpec (rt es : BitVec 64) (Fc : Mem 64 → Prop) :
    List LkExprPairEntryVal → List LkExprPairEntryVal → Mem 64 → (Mem 64 → Prop) → Prop
  | _, [], m, K => K m
  | done, e :: rest, m, K =>
    if e.state = 1#64 then
      sfDecGenSpec (rt, e.a, ()) m (fun _ m1 =>
        ∃ F1, (Fc ⋆ lkExprPsetEntriesMem es (done ++ e :: rest) ⋆ F1) m1 ∧
        sfDecGenSpec (rt, e.b, ()) m1 (fun _ m2 =>
          ∃ F2, (Fc ⋆ lkExprPsetEntriesMem es (done ++ e :: rest) ⋆ F2) m2 ∧
          ∀ m3, (Fc ⋆ lkExprPsetEntriesMem es (done ++ LkExprPairEntryVal.empty :: rest) ⋆ F2) m3 →
            sfExprPsetClearSlotsGenSpec rt es Fc (done ++ [LkExprPairEntryVal.empty]) rest m3 K)
          (fun _ _ _ _ => False)) (fun _ _ _ _ => False)
    else
      sfExprPsetClearSlotsGenSpec rt es Fc (done ++ [e]) rest m K

theorem sfExprPsetClearSlotsGenSpec_mono (rt es : BitVec 64) (Fc : Mem 64 → Prop) :
    ∀ done rest m (K1 K2 : Mem 64 → Prop), (∀ m', K1 m' → K2 m') →
      sfExprPsetClearSlotsGenSpec rt es Fc done rest m K1 →
      sfExprPsetClearSlotsGenSpec rt es Fc done rest m K2
  | _, [], _, _, _, imp, h => imp _ h
  | done, e :: rest, m, K1, K2, imp, h => by
    dsimp only [sfExprPsetClearSlotsGenSpec] at h ⊢
    by_cases hu : e.state = 1#64
    · rw [ite_eq_left hu] at h ⊢
      refine sfDecGenSpec_mono _ _ _ _ _ _ h fun _ m1 ⟨F1, hm1, h2⟩ =>
        ⟨F1, hm1, sfDecGenSpec_mono _ _ _ _ _ _ h2 fun _ m2 ⟨F2, hm2, hk3⟩ =>
          ⟨F2, hm2, fun m3 hm3 =>
            sfExprPsetClearSlotsGenSpec_mono rt es Fc (done ++ [LkExprPairEntryVal.empty]) rest m3
              K1 K2 imp (hk3 m3 hm3)⟩⟩
    · rw [ite_eq_right hu] at h ⊢
      exact sfExprPsetClearSlotsGenSpec_mono rt es Fc (done ++ [e]) rest m K1 K2 imp h

/-- `lk_expr_pset_clear(rt, p)` spec over `sfDecGenSpec`. -/
@[expose] def sfExprPsetClearGenSpec : Spec [i64, i64] [] :=
  fun (rt, p, ()) m Q _ =>
    ∃ (es cap len : BitVec 64) (R : Mem 64 → Prop),
      let Fc := lkExprPsetHdrMem p es cap len
      if es = 0#64 then
        (Fc ⋆ R) m ∧ ∀ m', (lkExprPsetHdrMem p es cap 0#64 ⋆ R) m' → Q () m'
      else
        ∃ (slots : List LkExprPairEntryVal),
          cap.toNat = slots.length ∧ slots.length * 32 < 2 ^ 64 ∧
          (lkExprPsetEntriesMem es slots ⋆ Fc ⋆ R) m ∧
          sfExprPsetClearSlotsGenSpec rt es Fc [] slots m (fun m1 =>
            ∃ R1, (Fc ⋆ R1) m1 ∧
            ∀ m2, (lkExprPsetHdrMem p es cap 0#64 ⋆ R1) m2 → Q () m2)

/-- `lk_expr_pset_destroy(rt, p)` spec over `sfDecGenSpec`. -/
@[expose] def sfExprPsetDestroyGenSpec : Spec [i64, i64] [] :=
  fun (rt, p, ()) m Q _ =>
    ∃ (es cap len : BitVec 64) (R : Mem 64 → Prop),
      let Fc := lkExprPsetHdrMem p es cap len
      if es = 0#64 then
        (Fc ⋆ R) m ∧ ∀ m', (lkExprPsetHdrMem p 0#64 0#64 0#64 ⋆ R) m' → Q () m'
      else
        ∃ (slots : List LkExprPairEntryVal),
          cap.toNat = slots.length ∧ slots.length * 32 < 2 ^ 64 ∧
          (lkExprPsetEntriesMem es slots ⋆ Fc ⋆ R) m ∧
          sfExprPsetClearSlotsGenSpec rt es Fc [] slots m (fun m1 =>
            ∃ R1, (Fc ⋆ R1) m1 ∧
            ∀ m2, (lkExprPsetHdrMem p es cap 0#64 ⋆ R1) m2 →
              c0MheapFreeSpec (rt, es, ()) m2 (fun _ m3 =>
                ∃ R2, (lkExprPsetHdrMem p es cap 0#64 ⋆ R2) m3 ∧
                ∀ m', (lkExprPsetHdrMem p 0#64 0#64 0#64 ⋆ R2) m' → Q () m')
                (fun _ _ _ _ => False))

theorem sfExprPsetDestroyGenSpec_mono : SfSpecMono sfExprPsetDestroyGenSpec := by
  rintro ⟨rt, p, ⟨⟩⟩ m Q1 Q2 _ _ ⟨es, cap, len, R, hbr⟩ imp
  refine ⟨es, cap, len, R, ?_⟩; dsimp only at hbr ⊢
  by_cases hes : es = 0#64
  · rw [ite_eq_left hes] at hbr ⊢; exact ⟨hbr.1, fun m' hm' => imp _ _ (hbr.2 m' hm')⟩
  · rw [ite_eq_right hes] at hbr ⊢; rcases hbr with ⟨slots, hc, hf, hm, hlp⟩
    refine ⟨slots, hc, hf, hm, sfExprPsetClearSlotsGenSpec_mono rt es _ [] slots m _ _
      (fun m1 ⟨R1, hm1, hk2⟩ => ⟨R1, hm1, fun m2 hm2 =>
        sf_c0MheapFreeSpec_mono (hk2 m2 hm2) fun () m3 ⟨R2, hm3, hk4⟩ =>
          ⟨R2, hm3, fun m4 hm4 => imp _ _ (hk4 m4 hm4)⟩⟩) hlp⟩

private theorem lkExprPsetEntriesMem_split_gen {es : BitVec 64}
    {pref rest : List LkExprPairEntryVal} {ent : LkExprPairEntryVal}
    {idx : BitVec 64} {Fc F : Mem 64 → Prop} {m : Mem 64}
    (hlen : pref.length = idx.toNat) (hmul : idx * 32#64 = BitVec.ofNat 64 (idx.toNat * 32))
    (hm : (lkExprPsetEntriesMem es (pref ++ ent :: rest) ⋆ Fc ⋆ F) m) :
    (ent.atPtr (es + idx * 32#64) ⋆
     (lkExprPsetEntriesMem es pref ⋆
      lkExprPsetEntriesMem (es + BitVec.ofNat 64 ((pref.length + 1) * 32)) rest ⋆ Fc ⋆ F)) m := by
  have hAux : ∀ (a : List LkExprPairEntryVal) (b : BitVec 64),
      lkExprPsetEntriesMem b (a ++ ent :: rest) =
        (lkExprPsetEntriesMem b a ⋆ ent.atPtr (b + BitVec.ofNat 64 (a.length * 32)) ⋆
         lkExprPsetEntriesMem (b + BitVec.ofNat 64 ((a.length + 1) * 32)) rest) := by
    intro a; induction a with
    | nil =>
      intro b; simp only [List.nil_append, List.length_nil, Nat.zero_mul, BitVec.add_zero,
        Nat.zero_add, Nat.one_mul, lkExprPsetEntriesMem, emp_sep]
    | cons x xs ih =>
      intro b; simp only [List.cons_append, List.length_cons, lkExprPsetEntriesMem]
      rw [ih (b + 32#64)]
      have ha1 : b + 32#64 + BitVec.ofNat 64 (xs.length * 32) =
          b + BitVec.ofNat 64 ((xs.length + 1) * 32) := by
        rw [BitVec.add_assoc, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl,
          ← BitVec.ofNat_add]; congr 2; omega
      have ha2 : b + 32#64 + BitVec.ofNat 64 ((xs.length + 1) * 32) =
          b + BitVec.ofNat 64 ((xs.length + 1 + 1) * 32) := by
        rw [BitVec.add_assoc, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl,
          ← BitVec.ofNat_add]; congr 2; omega
      rw [ha1, ha2]; simp only [sep_assoc]
  rw [hAux pref es, hlen, ← hmul] at hm; rw [hlen]; framecalc using hm

private theorem lkExprPsetEntriesMem_unsplit_gen {es : BitVec 64}
    {pref rest : List LkExprPairEntryVal} {ent : LkExprPairEntryVal}
    {idx : BitVec 64} {Fc F : Mem 64 → Prop} {m : Mem 64}
    (hlen : pref.length = idx.toNat) (hmul : idx * 32#64 = BitVec.ofNat 64 (idx.toNat * 32))
    (hm : (ent.atPtr (es + idx * 32#64) ⋆
           (lkExprPsetEntriesMem es pref ⋆
            lkExprPsetEntriesMem (es + BitVec.ofNat 64 ((pref.length + 1) * 32)) rest ⋆ Fc ⋆
              F)) m) :
    (Fc ⋆ lkExprPsetEntriesMem es (pref ++ ent :: rest) ⋆ F) m := by
  have hAux : ∀ (a : List LkExprPairEntryVal) (b : BitVec 64),
      lkExprPsetEntriesMem b (a ++ ent :: rest) =
        (lkExprPsetEntriesMem b a ⋆ ent.atPtr (b + BitVec.ofNat 64 (a.length * 32)) ⋆
         lkExprPsetEntriesMem (b + BitVec.ofNat 64 ((a.length + 1) * 32)) rest) := by
    intro a; induction a with
    | nil =>
      intro b; simp only [List.nil_append, List.length_nil, Nat.zero_mul, BitVec.add_zero,
        Nat.zero_add, Nat.one_mul, lkExprPsetEntriesMem, emp_sep]
    | cons x xs ih =>
      intro b; simp only [List.cons_append, List.length_cons, lkExprPsetEntriesMem]
      rw [ih (b + 32#64)]
      have ha1 : b + 32#64 + BitVec.ofNat 64 (xs.length * 32) =
          b + BitVec.ofNat 64 ((xs.length + 1) * 32) := by
        rw [BitVec.add_assoc, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl,
          ← BitVec.ofNat_add]; congr 2; omega
      have ha2 : b + 32#64 + BitVec.ofNat 64 ((xs.length + 1) * 32) =
          b + BitVec.ofNat 64 ((xs.length + 1 + 1) * 32) := by
        rw [BitVec.add_assoc, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl,
          ← BitVec.ofNat_add]; congr 2; omega
      rw [ha1, ha2]; simp only [sep_assoc]
  rw [hAux pref es, hlen, ← hmul]; rw [hlen] at hm; framecalc using hm

theorem lk_expr_pset_clear_gen_wp (Γ : Env) (hDec : Γ.Has "lk_dec" sfDecGenSpec) :
    ∀ xs m Q X, sfExprPsetClearGenSpec xs m Q X → Func.wp Γ lk_expr_pset_clear.body xs m Q X := by
  dsimp [lk_expr_pset_clear]; rintro ⟨rt, p, ⟨⟩⟩ m Q X ⟨es, cap, len, R, hbr⟩
  unfold Func.wp lk_expr_pset_clear_body; dsimp only at hbr
  let Fc := lkExprPsetHdrMem p es cap len
  by_cases hes : es = 0#64
  · rw [ite_eq_left hes] at hbr; rcases hbr with ⟨hm, hq⟩; subst hes
    unfold lkExprPsetHdrMem at hm; sym => fsteps; tactic => unfold lkExprPsetHdrMem; framecalc
  · rw [ite_eq_right hes] at hbr; rcases hbr with ⟨slots, hcap, hfit, hm, hlp⟩
    have hm' : (lkExprPsetHdrMem p es cap len ⋆ lkExprPsetEntriesMem es slots ⋆ R) m := by
      framecalc using hm
    unfold lkExprPsetHdrMem at hm'
    sym => fsteps_nogrp; ftactic =>
      refine wp_join_state0 (α := Unit)
        (fun _ m1 => ∃ R1 : Mem 64 → Prop,
          (Fc ⋆ R1) m1 ∧ ∀ m2, (lkExprPsetHdrMem p es cap 0#64 ⋆ R1) m2 → Q () m2) ?_ ?_
      · rintro _J _ m1 ⟨R1, hFc1, hk2⟩
        dsimp only [Blocks.get]; dsimp only [Fc, lkExprPsetHdrMem] at hFc1
        clear hm hm'
        sym => fsteps; tactic => unfold lkExprPsetHdrMem; framecalc
      · intro J hJ
        clear hm'
        sym => fsteps_nogrp; ftactic =>
          refine wp_while_record_mem (ts := [i64]) (α := BitVec 64)
            (fun i => (i, ())) (fun i => slots.length - i.toNat)
            (fun i ml => i.toNat ≤ slots.length ∧
              (∃ Fi, (lkExprPsetEntriesMem es
                ((slots.take i.toNat).map lkExprPsetClearEntry ++ slots.drop i.toNat) ⋆ Fc ⋆
                  Fi) ml) ∧
              sfExprPsetClearSlotsGenSpec rt es Fc
                ((slots.take i.toNat).map lkExprPsetClearEntry) (slots.drop i.toNat) ml
                (fun m1 => ∃ R1, (Fc ⋆ R1) m1 ∧
                  ∀ m2, (lkExprPsetHdrMem p es cap 0#64 ⋆ R1) m2 → Q () m2))
            (fun _L hL => hL 0#64 m ⟨Nat.zero_le _, ⟨R, by simpa using hm⟩, by simpa using hlp⟩)
            fun _L i m1 ⟨hile, ⟨Fi, hm1⟩, hds1⟩ ih => ?_
          dsimp only [Blocks.get] at hile hm1 hds1 ⊢
          by_cases hilt : i.toNat < slots.length
          · have hult : i.ult cap = true := by unfold BitVec.ult; rw [hcap]; simp [hilt]
            have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            have hmul : i * 32#64 = BitVec.ofNat 64 (i.toNat * 32) := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_mul, show (32#64 : BitVec 64).toNat = 32 from rfl,
                BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            let pref := (slots.take i.toNat).map lkExprPsetClearEntry
            let ent := slots[i.toNat]
            let rest := slots.drop (i.toNat + 1)
            have hdrop : slots.drop i.toNat = ent :: rest := List.drop_eq_getElem_cons hilt
            have htake1 : (slots.take (i.toNat + 1)).map lkExprPsetClearEntry =
                pref ++ [lkExprPsetClearEntry ent] := by
              rw [List.take_succ_eq_append_getElem hilt, List.map_append, List.map_singleton]
            have hprefLen : pref.length = i.toNat := by
              simp only [pref, List.length_map,
                List.length_take]; omega
            rw [hdrop] at hm1 hds1
            have hmSp := lkExprPsetEntriesMem_split_gen hprefLen hmul hm1
            unfold LkExprPairEntryVal.atPtr at hmSp
            clear hm
            by_cases hu : ent.state = 1#64
            · have hclr : lkExprPsetClearEntry ent = LkExprPairEntryVal.empty :=
                by simp [lkExprPsetClearEntry, hu]
              dsimp only [sfExprPsetClearSlotsGenSpec] at hds1; rw [ite_eq_left hu] at hds1; clear
                hm1
              sym => fsteps_nogrp; ftactic =>
                refine wp_join_state0 (α := Unit) (fun _ m4 => _L (i + 1#64, ()) m4)
                  (fun _J2 _ m4 hm4 => by
                    dsimp only [Blocks.get]; sym => fsteps; tactic =>
                      exact hm4)
                  fun J2 hJ2 => ?_
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                  refine sfDecGenSpec_mono _ _ _ _ _ _ hds1 fun _ m2 ⟨F1, hm2, hdec2⟩ => ?_
                  have hm2Sp := lkExprPsetEntriesMem_split_gen (es := es) (pref := pref) (ent :=
                    ent)
                    (rest := rest) (Fc := Fc) (F := F1) (m :=
                      m2) hprefLen hmul (by framecalc using hm2)
                  unfold LkExprPairEntryVal.atPtr at hm2Sp; clear hmSp hm2
                  sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                    refine sfDecGenSpec_mono _ _ _ _ _ _ hdec2 fun _ m3 ⟨F2, hm3, hk4⟩ => ?_
                    have hm3Sp := lkExprPsetEntriesMem_split_gen (es := es) (pref := pref) (ent :=
                      ent)
                      (rest := rest) (Fc := Fc) (F := F2) (m :=
                        m3) hprefLen hmul (by framecalc using hm3)
                    unfold LkExprPairEntryVal.atPtr at hm3Sp; clear hm3 hm2Sp
                    sym => fsteps; tactic =>
                      rename_i m4 hm4
                      have hm4' := lkExprPsetEntriesMem_unsplit_gen (es := es) (rest := rest)
                        (ent := LkExprPairEntryVal.empty) (Fc := Fc) (F := F2) (m :=
                          m4) hprefLen hmul
                        (by
                          unfold LkExprPairEntryVal.atPtr LkExprPairEntryVal.empty; framecalc
                            using hm4)
                      apply hJ2 () m4 (ih (i + 1#64) m4 (by rw [hi1]; omega) ?_)
                      refine ⟨by rw [hi1]; omega, ⟨F2, ?_⟩, ?_⟩
                      · rw [hi1, htake1, hclr,
                          List.append_assoc]; exact (show (lkExprPsetEntriesMem es
                          (pref ++ LkExprPairEntryVal.empty :: rest) ⋆ Fc ⋆
                            F2) m4 by framecalc using hm4')
                      · rw [hi1, htake1, hclr]; exact hk4 m4 hm4'
            · have hclr : lkExprPsetClearEntry ent = ent := by simp [lkExprPsetClearEntry, hu]
              dsimp only [sfExprPsetClearSlotsGenSpec] at hds1; rw [ite_eq_right hu] at hds1
              have hnext : _L (i + 1#64, ()) m1 := by
                apply ih (i + 1#64) m1 (by rw [hi1]; omega)
                rw [hi1, htake1, hclr]
                exact ⟨by omega, ⟨Fi, by rw [List.append_assoc]; exact hm1⟩, hds1⟩
              clear ih hm1
              sym => fsteps_nogrp; ftactic =>
                refine wp_join_state0 (α := Unit) (fun _ m4 => _L (i + 1#64, ()) m4)
                  (fun _J2 _ m4 hm4 => by
                    dsimp only [Blocks.get]; sym => fsteps; tactic =>
                      exact hm4)
                  fun J2 hJ2 => ?_
                have hJ' := hJ2 () m1 hnext
                sym => fsteps; tactic => exact hJ'
          · have hult : i.ult cap = false := by unfold BitVec.ult; rw [hcap]; simp [hilt]
            have hnil : slots.drop i.toNat = [] := List.drop_eq_nil_of_le (by omega)
            rw [hnil] at hds1; dsimp only [sfExprPsetClearSlotsGenSpec] at hds1
            clear ih hm hm1; have hJ1 := hJ () m1 hds1
            sym => fsteps; tactic => exact hJ1

theorem sfCanonΓL1_has_expr_pset_destroy_gen (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_pset_destroy" sfExprPsetDestroyGenSpec := by
  have hDec := sfCanonΓL1_has_dec_gen ro hnd
  have hFr := sfCanonΓL1_has_mheap_free ro hnd
  have hClr : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_pset_clear" sfExprPsetClearGenSpec := by
    have h1 : List.Sublist [lk_dec] lkObj_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_dec") rfl
    have hCore := lkCore_sub_of_parts (List.nil_sublist _) h1 (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    have hEm : List.Sublist [lk_expr_pset_clear] lkExprMap_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_expr_pset_clear") rfl
    have hSub : List.Sublist ([lk_dec] ++ [lk_expr_pset_clear]) lkSfRtCoreEnv_fns :=
      lkCore_and_exprMap_sub_rtCoreEnv hCore hEm
    exact sfL1_has_of_sub ro hnd hSub (by t_kernel_rfl) lk_expr_pset_clear_wf (by t_kernel_rfl)
      (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_expr_pset_clear_gen_wp _ hDec xs m Q _ hs)
  have h1 : List.Sublist [c0_mheap_free] c0MultiHeapMod.fns :=
    list_sublist_of_filter_eq (fun f => f.name == "c0_mheap_free") rfl
  have hCore := lkCore_sub_of_parts h1 (List.nil_sublist _) (List.nil_sublist _)
    (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
  have hEm : List.Sublist [lk_expr_pset_clear, lk_expr_pset_destroy] lkExprMap_fns :=
    list_sublist_of_filter_eq (fun f =>
      f.name == "lk_expr_pset_clear" || f.name == "lk_expr_pset_destroy") rfl
  have hSub : List.Sublist ([c0_mheap_free, lk_expr_pset_clear] ++ [lk_expr_pset_destroy])
      lkSfRtCoreEnv_fns := by
    have hCore' : [c0_mheap_free].Sublist lkCoreFullMod.fns := by
      simpa only [List.append_nil] using hCore
    exact show List.Sublist ([c0_mheap_free] ++ [lk_expr_pset_clear, lk_expr_pset_destroy])
      lkSfRtCoreEnv_fns from lkCore_and_exprMap_sub_rtCoreEnv hCore' hEm
  refine sfL1_has_of_sub ro hnd hSub (by t_kernel_rfl) lk_expr_pset_destroy_wf (by t_kernel_rfl)
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h) ?_
  rintro ⟨rt, p, ⟨⟩⟩ m Q ⟨es, cap, len, R, hbr⟩
  dsimp [lk_expr_pset_destroy]; unfold Func.wp lk_expr_pset_destroy_body; dsimp only at hbr
  by_cases hes : es = 0#64
  · rw [ite_eq_left hes] at hbr; rcases hbr with ⟨hm, hq⟩; subst hes
    apply wp_call_of_spec; apply hClr; dsimp only [vals, Arg.val, sfExprPsetClearGenSpec]
    refine ⟨0#64, cap, len, R, ?_⟩; rw [ite_eq_left rfl]
    refine ⟨hm, fun m1 hm1 => ?_⟩
    unfold lkExprPsetHdrMem at hm1; sym => fsteps; tactic => unfold lkExprPsetHdrMem; framecalc
  · rw [ite_eq_right hes] at hbr; rcases hbr with ⟨slots, hcap, hfit, hm, hlp⟩
    apply wp_call_of_spec; apply hClr; dsimp only [vals, Arg.val, sfExprPsetClearGenSpec]
    refine ⟨es, cap, len, R, ?_⟩; rw [ite_eq_right hes]
    refine ⟨slots, hcap, hfit, hm, sfExprPsetClearSlotsGenSpec_mono rt es _ [] slots m _ _
      (fun m1 ⟨R1, hm1, hk2⟩ => ⟨R1, hm1, fun m2 hm2 => ?_⟩) hlp⟩
    have hfr := hk2 m2 hm2
    unfold lkExprPsetHdrMem at hm2
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hFr; dsimp only [vals, Arg.val]
      refine sf_c0MheapFreeSpec_mono hfr fun () m3 ⟨R2, hm3, hk4⟩ => ?_
      unfold lkExprPsetHdrMem at hm3; sym => fsteps; tactic => unfold lkExprPsetHdrMem; framecalc

/-- Layer-2 `lk_tc_state_destroy(st)` spec over `sfNgenDestroyGenSpec`, `sfExprMapDestroyGenSpec`,
and `sfExprPsetDestroyGenSpec` (zero-leak growth `del_stack: 0 → 16` + full cache drain!). -/
@[expose] def sfTcStateDestroyGenSpec : Spec [i64] [] :=
  fun (st, ()) m Q _ =>
    ∃ (rt : BitVec 64) (R : Mem 64 → Prop),
      (cell64 st rt ⋆ R) m ∧
      sfNgenDestroyGenSpec (rt, st + 24#64, ()) m (fun () m1 =>
        sfExprMapDestroyGenSpec (rt, st + 40#64, ()) m1 (fun () m2 =>
          sfExprMapDestroyGenSpec (rt, st + 64#64, ()) m2 (fun () m3 =>
            sfExprMapDestroyGenSpec (rt, st + 88#64, ()) m3 (fun () m4 =>
              sfExprMapDestroyGenSpec (rt, st + 112#64, ()) m4 (fun () m5 =>
                sfExprMapDestroyGenSpec (rt, st + 136#64, ()) m5 (fun () m6 =>
                  sfExprPsetDestroyGenSpec (rt, st + 160#64, ()) m6 (fun () m7 =>
                    sfExprPsetDestroyGenSpec (rt, st + 184#64, ()) m7 (fun () m8 =>
                      ∃ (e0 v0 : BitVec 64) (R8 : Mem 64 → Prop),
                        (cell64 (st + 16#64) e0 ⋆ cell64 (st + 208#64) v0 ⋆ R8) m8 ∧
                        ∀ m9, (cell64 (st + 16#64) 0#64 ⋆ cell64 (st + 208#64) 0#64 ⋆ R8) m9 →
                          Q () m9)
                      (fun _ _ _ _ => False)) (fun _ _ _ _ => False))
                (fun _ _ _ _ => False)) (fun _ _ _ _ => False))
            (fun _ _ _ _ => False)) (fun _ _ _ _ => False))
        (fun _ _ _ _ => False)) (fun _ _ _ _ => False)

theorem sfL2_has_tc_state_destroy_gen {semL2 : Env → Env} {stepCost minFloor maxB : Nat}
    {semAt : Env → Nat → Env} {ro : RoState} {Γ₀ : Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ₀)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {k : Nat} (hfl : minFloor ≤ k) (hsc : stepCost ≤ k) (hmb : k ≤ maxB) :
    (semAt Γ₀ k).Has "lk_tc_state_destroy" sfTcStateDestroyGenSpec := by
  have hNgD : (semAt Γ₀ (k - stepCost)).Has "lk_ngen_destroy" sfNgenDestroyGenSpec :=
    api.has_ext (by decide) (by decide) fun xs m Q X hs =>
      hL1 _ _ _ xs m Q X (sfCanonΓL1_has_ngen_destroy_gen ro hnd xs m Q X hs)
  have hMapD : (semAt Γ₀ (k - stepCost)).Has "lk_expr_map_destroy" sfExprMapDestroyGenSpec :=
    api.has_ext (by decide) (by decide) fun xs m Q X hs =>
      hL1 _ _ _ xs m Q X (sfCanonΓL1_has_expr_map_destroy_gen ro hnd xs m Q X hs)
  have hSetD : (semAt Γ₀ (k - stepCost)).Has "lk_expr_pset_destroy" sfExprPsetDestroyGenSpec :=
    api.has_ext (by decide) (by decide) fun xs m Q X hs =>
      hL1 _ _ _ xs m Q X (sfCanonΓL1_has_expr_pset_destroy_gen ro hnd xs m Q X hs)
  have hNgM : SfSpecMono sfNgenDestroyGenSpec := fun ⟨rt, ng, ⟨⟩⟩ _ _ _ _ _ ⟨pfx, n0, R, hm,
    hk⟩ imp =>
    ⟨pfx, n0, R, hm,
      fun m1 hm1 => sfDecGenSpec_mono _ _ _ _ _ _ (hk m1 hm1) fun _ m2 hq => imp () m2 hq⟩
  have hmem : lk_tc_state_destroy ∈ lkSfTcEngineSccMod.fns :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨lk_tc_state_destroy, List.mem_filter.mpr
      ⟨by simp [lkTcEngineOwn_fns, lkTcState_fns, lkTcStateSrc_fns], rfl⟩, rfl⟩)
  rintro ⟨st, ⟨⟩⟩ m Q X ⟨rt, R, hm, hk⟩
  refine api.hstep Γ₀ k lk_tc_state_destroy hmem hfl hsc hmb (st, ()) m Q X ?_
  dsimp [lk_tc_state_destroy]; unfold Func.wp lk_tc_state_destroy_body
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hNgD; dsimp only [vals, Arg.val]
    refine hNgM _ _ _ _ _ _ hk fun () m1 hk1 => ?_
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hMapD; dsimp only [vals, Arg.val]
      refine sfExprMapDestroyGenSpec_mono _ _ _ _ _ _ hk1 fun () m2 hk2 => ?_
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hMapD; dsimp only [vals, Arg.val]
        refine sfExprMapDestroyGenSpec_mono _ _ _ _ _ _ hk2 fun () m3 hk3 => ?_
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hMapD; dsimp only [vals, Arg.val]
          refine sfExprMapDestroyGenSpec_mono _ _ _ _ _ _ hk3 fun () m4 hk4 => ?_
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hMapD; dsimp only [vals, Arg.val]
            refine sfExprMapDestroyGenSpec_mono _ _ _ _ _ _ hk4 fun () m5 hk5 => ?_
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hMapD; dsimp only [vals, Arg.val]
              refine sfExprMapDestroyGenSpec_mono _ _ _ _ _ _ hk5 fun () m6 hk6 => ?_
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hSetD; dsimp only [vals, Arg.val]
                refine sfExprPsetDestroyGenSpec_mono _ _ _ _ _ _ hk6 fun () m7 hk7 => ?_
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hSetD; dsimp only [vals, Arg.val]
                  refine sfExprPsetDestroyGenSpec_mono _ _ _ _ _ _ hk7
                    fun () m8 ⟨e0, v0, R8, hm8, hk9⟩ => ?_
                  sym => fsteps; tactic => framecalc

/-- `lk_sf_free_obj_array` capability over `sfDecGenSpec` (1-line reuse of
`lk_sf_free_obj_array_wp`!). -/
theorem sfCanonΓL1_has_free_obj_array_gen (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_free_obj_array"
      (lkSfFreeObjArraySpec sfDecGenSpec c0MheapFreeSpec) := by
  have hDec := sfCanonΓL1_has_dec_gen ro hnd
  have hFr := sfCanonΓL1_has_mheap_free ro hnd
  have hSub : List.Sublist ([c0_mheap_free,
    lk_dec] ++ [lk_sf_free_obj_array]) lkSfRtCoreEnv_fns := by
    have h1 : List.Sublist [c0_mheap_free] c0MultiHeapMod.fns :=
      list_sublist_of_filter_eq (fun f => f.name == "c0_mheap_free") rfl
    have h2 : List.Sublist [lk_dec] lkObj_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_dec") rfl
    have hC := lkCore_sub_of_parts h1 h2 (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    have hD : List.Sublist [lk_sf_free_obj_array] lkSfDecodeLayer1_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_sf_free_obj_array") rfl
    dsimp only [lkSfRtCoreEnv_fns]
    exact (hC.trans ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))))))))))))).append hD
  have hFrM : SfSpecMono c0MheapFreeSpec := fun _ _ _ _ _ _ h imp => sf_c0MheapFreeSpec_mono h imp
  exact sfL1_has_of_sub ro hnd hSub (by t_kernel_rfl) lk_sf_free_obj_array_wf (by t_kernel_rfl)
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sf_free_obj_array_wp _ sfDecGenSpec_mono hFrM hDec hFr xs m Q _ hs)

end

private theorem lkSfFullWpL1Dec_std3_bundle : True := by
  let _ := @sfCanonΓL1_has_del_push_gen
  let _ := @sfCanonΓL1_has_dec_child_gen
  let _ := @sfCanonΓL1_has_drop_children_gen
  let _ := @sfCanonΓL1_has_dec_gen
  let _ := @sfCanonΓL1_has_ngen_destroy_gen
  let _ := @sfCanonΓL1_has_expr_map_destroy_gen
  let _ := @sfCanonΓL1_has_expr_pset_destroy_gen
  let _ := @sfL2_has_tc_state_destroy_gen
  let _ := @sfCanonΓL1_has_free_obj_array_gen
  trivial

#assert_std3 lkSfFullWpL1Dec_std3_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Dec
