/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FlatLemmas
import LeanQbe.T.Fold
import LeanQbe.T.FoldLemmas
import LeanQbe.T.OptFlatValue
import LeanQbe.T.OptFlatValueLemmas
import LeanQbe.T.Opt
import LeanQbe.T.OptLemmas
import LeanQbe.T.Inline
import LeanQbe.T.InlineLemmas
import LeanQbe.T.Logic.SpecTable
import LeanQbe.T.Scc
import LeanQbe.T.Det.Reloc
import LeanQbe.T.Det.RelocCheck
import LeanQbe.T.Det.RelocExtend
import LeanQbe.T.Det.RelocLockstep
import LeanQbe.T.Det.RelocBoundary
import LeanQbe.T.Det.RelocInfer
import LeanQbe.T.Det.RelocHintInfer
import LeanQbe.T.SemExt.CT
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.Notation
import LeanQbe.T.Native.Std3Guard

/-!
# Mid-End Optimization, Devirtualization, Inlining, Theorem B, & CT Tests (`IC-2a`)

Verifies the `IC-2a` mid-end optimization, analysis, relocation-determinism, and constant-time
support for `Expr.callTable` / `TFlat.callTable` (`<= std3`):
1. Const-index devirtualization in `Func.fold` and `OptFlatValue.foldFlat`:
   - direct immediate index `.callTable tbl (.imm 1#32) args -> .call "fn_dec" args`,
   - constant-folded index `0 + 1 -> .call "fn_dec"` through `Func.earlyOpt` + `Func.earlyOpt_spec`,
   - out-of-bounds immediate index `.callTable tbl (.imm 5#32) -> .hlt`,
   - store-to-load `vtag` forwarding (`MemLoad` + `Fold`) in `Func.lateOpt` + `Func.lateOpt_spec`,
   - dynamic index preservation through `Func.earlyOpt` / `Func.lateOpt`.
2. Post-devirtualization inlining (`Func.earlyOpt` followed by `Module.optInline`) eliminating both
   `.callTable` and `.call`, with `Module.optInline_ok` + `Func.earlyOpt_spec`.
3. `Inline` table target site counting (`fnsCallSites` counting `tbl.targets` in `siteCounts`,
   and `Fn.callees` call-graph extraction).
4. `Det/Reloc*` Theorem B (`CalleeRelocChecked`, `Module.relocCheck`, `Module.relocCheck_sound`,
   `Fn.detOutcome_reloc_any_valid`, `Fn.relocCheck_extendRegions`, `Fn.relocCheckEntry_sound`,
   heterogeneous return-kind join, `RelocInfer` / `RelocHintInfer`, and negative rejection when
   `idx` is non-scalar or target args/returns fail).
5. `SemExt/CT`: `tflatIsDoitSafe` recurses into continuation `k` of `.callTable` (`true` on
   `callDynIdx` and `callConstIdx`, `false` on `callDynWithDiv` with `.udiv 64` in `k`), plus
   `HasTableCt`, `HasUniformTableCt`, `Func.IsCT_of_callTable`, and `Func.wp_and_ct_conj`.
6. `#assert_std3` audit on all exported theorems.
-/

set_option autoImplicit false

open LeanQbe.T

namespace LeanQbeTest.T.CallTableOptTest

/-! ## 1. Helper Functions & Const-Idx Devirtualization (`Fold` / `OptFlatValue` / `Opt`) -/

def arithTbl : CallTable := ⟨"arith_tbl", ["fn_inc", "fn_dec"]⟩

tqbe_def fnInc : Func [i64] [i64] := tqbe(%x:l) {
  %y =l add %x, 1:l
  ret %y
}

tqbe_def fnDec : Func [i64] [i64] := tqbe(%x:l) {
  %y =l sub %x, 1:l
  ret %y
}

tqbe_def callConstIdx : Func [i64] [i64] := tqbe(%x:l) {
  %r =l call_table ⟨arithTbl⟩[1:w](%x)
  ret %r
}

tqbe_def callComputedIdx : Func [i64] [i64] := tqbe(%x:l) {
  %i =w add 0:w, 1:w
  %r =l call_table ⟨arithTbl⟩[%i](%x)
  ret %r
}

tqbe_def callOobIdx : Func [i64] [i64] := tqbe(%x:l) {
  %r =l call_table ⟨arithTbl⟩[5:w](%x)
  ret %r
}

tqbe_def callDynIdx : Func [i32, i64] [i64] := tqbe(%tag:w, %x:l) {
  %r =l call_table ⟨arithTbl⟩[%tag](%x)
  ret %r
}

tqbe_def callStoreLoadTag : Func [i64, i64] [i64] := tqbe(%p:l, %x:l) {
  store w 1:w, %p
  %tag =w load %p
  %r =l call_table ⟨arithTbl⟩[%tag](%x)
  ret %r
}

theorem fnInc_wf : fnInc.Wf := by t_wf_reify
theorem fnDec_wf : fnDec.Wf := by t_wf_reify
theorem callConstIdx_wf : callConstIdx.Wf := by t_wf_reify
theorem callComputedIdx_wf : callComputedIdx.Wf := by t_wf_reify
theorem callOobIdx_wf : callOobIdx.Wf := by t_wf_reify
theorem callDynIdx_wf : callDynIdx.Wf := by t_wf_reify
theorem callStoreLoadTag_wf : callStoreLoadTag.Wf := by t_wf_reify

mutual
/-- Syntactic predicate checking whether a `TFlat` term contains any `.callTable` node. -/
def hasCallTableFlat {rs : List Ty} : TFlat rs → Bool
  | .let_ _ k | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k | .call _ _ _ k _
  | .callInd _ _ _ k => hasCallTableFlat k
  | .callTable _ _ _ _ _ => true
  | .jnz _ t e => hasCallTableFlat t || hasCallTableFlat e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => false
  | .group bodies k => hasCallTableBlocks bodies || hasCallTableFlat k
  | .stackalloc _ _ _ body k => hasCallTableFlat body || hasCallTableFlat k

def hasCallTableBlocks {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Bool
  | _, .nil => false
  | _, .cons b bs => hasCallTableFlat b || hasCallTableBlocks bs
end

/-- Direct const-idx `.callTable` folds to direct `.call "fn_dec"`. -/
example :
    reifyFunc (Func.fold callConstIdx) =
      TFlat.call "fn_dec" (as := [i64]) [i64] (.var 0, ()) (.ret (.var 0, ())) := by
  t_kernel_rfl

/-- `OptFlatValue.foldFlat` matches PHOAS `Func.fold` bit-for-bit on const-idx `.callTable`. -/
theorem foldFlat_callConstIdx_eq :
    OptFlatValue.foldFlat [i64] (reifyFunc callConstIdx) =
      reifyFunc (Func.fold (denoteFunc (as := [i64]) (reifyFunc callConstIdx))) :=
  OptFlatValue.foldFlat_eq (as := [i64]) (reifyFunc callConstIdx) (by t_kernel_rfl)

/-- Computed constant index `0 + 1` devirtualizes to `.call "fn_dec"` under `Func.earlyOpt`. -/
example :
    reifyFunc (Func.earlyOpt callComputedIdx) =
      TFlat.call "fn_dec" (as := [i64]) [i64] (.var 0, ()) (.ret (.var 0, ())) := by
  t_kernel_rfl

/-- Out-of-bounds const-idx `.callTable` folds to `.hlt` in both `Func.fold` and `foldFlat`. -/
example : reifyFunc (Func.fold callOobIdx) = .hlt := by t_kernel_rfl
example : OptFlatValue.foldFlat [i64] (reifyFunc callOobIdx) = .hlt := by t_kernel_rfl

/-- Store-to-load `vtag` forwarding (`MemLoad` + `Fold`) devirtualizes in `Func.lateOpt`. -/
example : hasCallTableFlat (reifyFunc (Func.lateOpt callStoreLoadTag)) = false := by
  t_kernel_rfl

/-- Dynamic index `.callTable` is preserved by `Func.earlyOpt` and `Func.lateOpt`. -/
example : hasCallTableFlat (reifyFunc (Func.earlyOpt callDynIdx)) = true := by t_kernel_rfl
example : hasCallTableFlat (reifyFunc (Func.lateOpt callDynIdx)) = true := by t_kernel_rfl

/-- `Func.earlyOpt_spec` refines WP contracts through const-idx devirtualization. -/
theorem callComputedIdx_earlyOpt_spec (Γ : Env) (x : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (h : Func.wp Γ callComputedIdx (x, ()) m Q X) :
    Func.wp Γ (Func.earlyOpt callComputedIdx) (x, ()) m Q X :=
  Func.earlyOpt_spec callComputedIdx_wf h

/-- `Func.lateOpt_spec` refines WP contracts through store-load-devirt. -/
theorem callStoreLoadTag_lateOpt_spec (Γ : Env) (p x : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (h : Func.wp Γ callStoreLoadTag (p, x, ()) m Q X) :
    Func.wp Γ (Func.lateOpt callStoreLoadTag) (p, x, ()) m Q X :=
  Func.lateOpt_spec callStoreLoadTag_wf h

/-- `Func.lateOpt_spec` refines WP contracts on dynamic `.callTable`. -/
theorem callDynIdx_lateOpt_spec (Γ : Env) (tag : BitVec 32) (x : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (h : Func.wp Γ callDynIdx (tag, x, ()) m Q X) :
    Func.wp Γ (Func.lateOpt callDynIdx) (tag, x, ()) m Q X :=
  Func.lateOpt_spec callDynIdx_wf h

/-! ## 2. Devirtualization + Inlining Composition (`Func.earlyOpt` → `Module.optInline`) -/

noncomputable def fnIncFn : Fn := ⟨"fn_inc", [i64], [i64], fnInc⟩
noncomputable def fnDecFn : Fn := ⟨"fn_dec", [i64], [i64], fnDec⟩
noncomputable def callComputedOptFn : Fn :=
  ⟨"call_computed", [i64], [i64], Func.earlyOpt callComputedIdx⟩

noncomputable def devirtMod : Module :=
  { fns := [fnIncFn, fnDecFn, callComputedOptFn] }

noncomputable def devirtInlinedMod : Module := devirtMod.optInline 40

/-- After `earlyOpt` devirtualizes `call_table` to `.call "fn_dec"`, `optInline` inlines
`fn_dec` completely: `exprNumCalls = 0` and `hasCallTableFlat = false`! -/
example :
    (match devirtInlinedMod.fns.find? (fun f => f.name == "call_computed") with
     | some fn => fn.numCalls == 0 && !hasCallTableFlat (reifyFunc fn.body)
     | none => false) = true := by
  t_kernel_rfl

def arithEnv : Env :=
  Env.ofTable
    [ SpecEntry.ofFn fnIncFn (fun (x, ()) m Q _ => Q (x + 1#64, ()) m)
    , SpecEntry.ofFn fnDecFn (fun (x, ()) m Q _ => Q (x - 1#64, ()) m)
    , SpecEntry.ofFn callComputedOptFn (fun (x, ()) m Q _ => Q (x - 1#64, ()) m)
    ]

theorem devirtMod_ok : ModuleOk arithEnv devirtMod := by
  refine Module.moduleOk_of_checkAcyclic (by t_kernel_rfl) ?_ ?_
  · intro fn hfn
    simp only [devirtMod, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl | rfl
    · exact fnInc_wf
    · exact fnDec_wf
    · exact Func.earlyOpt_wf callComputedIdx_wf
  · intro fn hfn xs m Q X hspec
    simp only [devirtMod, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl | rfl
    · rcases xs with ⟨x, ⟨⟩⟩
      simp only [arithEnv, Env.ofTable, SpecEntry.ofFn, SpecEntry.cast, SpecEntry.eff,
        fnIncFn] at hspec
      rcases hspec with ⟨_, hq⟩ | ⟨hne, _⟩
      · exact hq
      · exact absurd ⟨trivial, trivial, trivial⟩ hne
    · rcases xs with ⟨x, ⟨⟩⟩
      simp only [arithEnv, Env.ofTable, SpecEntry.ofFn, SpecEntry.cast, SpecEntry.eff,
        fnIncFn, fnDecFn] at hspec
      rcases hspec with ⟨h1, _⟩ | ⟨_, ⟨_, hq⟩ | ⟨hne, _⟩⟩
      · exact absurd h1.1 (by decide)
      · exact hq
      · exact absurd ⟨trivial, trivial, trivial⟩ hne
    · rcases xs with ⟨x, ⟨⟩⟩
      simp only [arithEnv, Env.ofTable, SpecEntry.ofFn, SpecEntry.cast, SpecEntry.eff,
        fnIncFn, fnDecFn, callComputedOptFn] at hspec
      rcases hspec with ⟨h1, _⟩ | ⟨_, ⟨h2, _⟩ | ⟨_, ⟨_, hq⟩ | ⟨hne, _⟩⟩⟩
      · exact absurd h1.1 (by decide)
      · exact absurd h2.1 (by decide)
      · refine callComputedIdx_earlyOpt_spec arithEnv x m Q X ?_
        dsimp only [Func.wp, callComputedIdx, wp]
        refine ⟨"fn_dec", rfl, fun (r, ()) m' => r = x - 1#64 ∧ m' = m, X, ?_, ?_, ?_⟩
        · exact Or.inr ⟨fun h => absurd h.1 (by decide), Or.inl ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
        · rintro ⟨r, ⟨⟩⟩ m' ⟨rfl, rfl⟩; exact hq
        · intro _ _ _ _ hx; exact hx
      · exact absurd ⟨trivial, trivial, trivial⟩ hne

/-- `Module.optInline_ok` proves the devirtualized-and-inlined module preserves `ModuleOk`. -/
theorem devirtInlinedMod_ok : ModuleOk arithEnv devirtInlinedMod :=
  Module.optInline_ok 40 devirtMod_ok

/-! ## 3. `Inline` Table Site Counting (`siteCounts`), `TopoSort`, & `Scc` -/

tqbe_def callDirectInc : Func [i64] [i64] := tqbe(%x:l) {
  %r =l call $fn_inc(%x)
  ret %r
}

noncomputable def callDynFn : Fn := ⟨"call_dyn", [i32, i64], [i64], callDynIdx⟩
noncomputable def callDirectIncFn : Fn := ⟨"call_direct_inc", [i64], [i64], callDirectInc⟩

noncomputable def siteCountMod : Module :=
  { fns := [fnIncFn, fnDecFn, callDynFn, callDirectIncFn] }

/-- `fnsCallSites` counts every `f ∈ tbl.targets` alongside direct `.call` sites:
`fn_inc` has 2 sites (1 direct + 1 in `arith_tbl`), `fn_dec` has 1 site (in `arith_tbl`). -/
example : lookupCallSite (fnsCallSites siteCountMod.fns) "fn_inc" = 2 := by t_kernel_rfl
example : lookupCallSite (fnsCallSites siteCountMod.fns) "fn_dec" = 1 := by t_kernel_rfl

/-- `Fn.callees` includes every target in `tbl.targets` (used by SCC & call-graph analysis). -/
example :
    callDynFn.callees.map Prod.fst = ["fn_inc", "fn_dec"] := by
  t_kernel_rfl

/-! ## 4. `Det/Reloc*` Theorem B (`CalleeRelocChecked`, `entryReloc`, `extendRegions`) -/

/-- Region 0: 16-byte header (`slot 0 = ptr 1`, `slot 1 = scalar vtag`).
Region 1: scalar `u32` array buffer (64B aligned). -/
def vhdrDesc : StructDesc where
  size := 16
  ptrCells := Trie.empty.insert 0 (.ptr 1 false)
  fieldRanges := []

def relocTblCfg : RelocCfg where
  regions := [⟨3, some vhdrDesc⟩, ⟨6, none⟩]

theorem relocTblCfg_fieldRangesScalar : relocTblCfg.fieldRangesScalar = true := by t_kernel_rfl

def relocArithTbl : CallTable := ⟨"reloc_arith_tbl", ["arr_inc", "arr_dec"]⟩

def fnArrInc : Fn :=
  ⟨"arr_inc", [i64, i64], [i32], fun _ _ (p, idx, ()) =>
    .let_ ⟨.shl i64, (.var idx, .imm 2#64, ())⟩ fun (off, ()) =>
    .let_ ⟨.add i64, (.var p, .var off, ())⟩ fun (addr, ()) =>
    .load i32 (.var addr) fun v =>
    .let_ ⟨.add i32, (.var v, .imm 1#32, ())⟩ fun (v', ()) =>
    .store (.var v') (.var addr) (.ret (.var v', ()))⟩

def fnArrDec : Fn :=
  ⟨"arr_dec", [i64, i64], [i32], fun _ _ (p, idx, ()) =>
    .let_ ⟨.shl i64, (.var idx, .imm 2#64, ())⟩ fun (off, ()) =>
    .let_ ⟨.add i64, (.var p, .var off, ())⟩ fun (addr, ()) =>
    .load i32 (.var addr) fun v =>
    .let_ ⟨.sub i32, (.var v, .imm 1#32, ())⟩ fun (v', ()) =>
    .store (.var v') (.var addr) (.ret (.var v', ()))⟩

/-- Loads `arr := h[0]` (`ptr 1`) and `vtag := h[8]` (`scal`), dispatches via `.callTable`. -/
def fnVDispatch : Fn :=
  ⟨"v_dispatch", [i64, i64], [i32], fun _ _ (h, idx, ()) =>
    .load i64 (.var h) fun arr =>
    .let_ ⟨.add i64, (.var h, .imm 8#64, ())⟩ fun (tagAddr, ()) =>
    .load i32 (.var tagAddr) fun vtag =>
    .callTable relocArithTbl (as := [i64, i64]) (bs := [i32])
      (.var vtag) (.var arr, .var idx, ()) fun (res, ()) =>
    .ret (.var res, ())⟩

def sigArrOp : RelocSig := ⟨[.ptr 1 .unbnd, .scal .any], [.scal .any]⟩
def sigVDispatch : RelocSig := ⟨[.hdr 0 0 0 0, .scal .any], [.scal .any]⟩

def relocTblSigs : SigTable :=
  [("arr_inc", sigArrOp), ("arr_dec", sigArrOp), ("v_dispatch", sigVDispatch)]

def relocTblMod : Module := { fns := [fnArrInc, fnArrDec, fnVDispatch] }

theorem relocTblMod_checked :
    relocTblMod.relocCheck relocTblCfg relocTblSigs (fun _ => .empty) = true := by
  t_kernel_rfl

theorem relocTblMod_opsDet : relocTblMod.opsDet = true :=
  Module.opsDet_of_relocCheck relocTblMod_checked

/-- `FnRelocOK` (Theorem B over any `GoodPair`) for indirect `.callTable` dispatch. -/
theorem fnVDispatch_reloc_sound :
    FnRelocOK relocTblCfg relocTblMod fnVDispatch sigVDispatch :=
  Module.relocCheck_sound relocTblMod_checked (by simp [relocTblMod]) rfl

/-- End-to-end `V_mid` placement-independence (`Fn.detOutcome_reloc_any_valid`) across ANY two
valid placements `ρ₁, ρ₂` for indirect `.callTable` dispatch. -/
theorem fnVDispatch_detOutcome_any_valid
    {ρ₁ ρ₂ : Placement} (hV₁ : ValidPlacement relocTblCfg ρ₁) (hV₂ : ValidPlacement relocTblCfg ρ₂)
    (hsz : ∀ r < relocTblCfg.numRegions, ρ₁.size r = ρ₂.size r)
    (hfit : RelocMidFit relocTblCfg ρ₁)
    {fuel : Nat} {args₁ args₂ : Tup Val fnVDispatch.as} {m₁ m₂ : Mem 64}
    {r₁ : Tup Val fnVDispatch.rs} {m₁' : Mem 64}
    (hargs : TupValRel relocTblCfg ρ₁ ρ₂ sigVDispatch.argKinds fnVDispatch.as args₁ args₂)
    (hm : MemRel relocTblCfg ρ₁ ρ₂ m₁ m₂)
    (h1 : interpFn relocTblMod fuel fnVDispatch args₁ m₁ = .ok r₁ m₁')
    (hno_ub : ∀ (ρ : Placement) (args : Tup Val fnVDispatch.as) (m : Mem 64),
      ValidPlacement relocTblCfg ρ →
      (∀ r < relocTblCfg.numRegions, ρ₁.size r = ρ.size r) →
      TupValRel relocTblCfg ρ₁ ρ sigVDispatch.argKinds fnVDispatch.as args₁ args →
      MemRel relocTblCfg ρ₁ ρ m₁ m →
      interpFn relocTblMod fuel fnVDispatch args m ≠ .ub) :
    ∃ r₂ m₂',
      interpFn relocTblMod fuel fnVDispatch args₂ m₂ = .ok r₂ m₂' ∧
      detOutcome relocTblMod fnVDispatch args₁ m₁ = (r₁, m₁') ∧
      detOutcome relocTblMod fnVDispatch args₂ m₂ = (r₂, m₂') ∧
      r₁.1 = r₂.1 ∧
      MemRel relocTblCfg ρ₁ ρ₂ m₁' m₂' := by
  have hlock : FnRelocLockstep relocTblCfg relocTblMod fnVDispatch sigVDispatch :=
    Module.relocCheck_lockstep relocTblMod_checked (by simp [relocTblMod]) rfl
  obtain ⟨r₂, m₂', h2, hd1, hd2, hret, hm'⟩ :=
    Fn.detOutcome_reloc_any_valid hlock hV₁ hV₂ hsz hfit relocTblCfg_fieldRangesScalar
      (by t_kernel_rfl) (by t_kernel_rfl) hargs hm h1 hno_ub
  exact ⟨r₂, m₂', h2, hd1, hd2, hret.1.1, hm'⟩

/-- Region extension preserves `.callTable` relocation check without re-checking. -/
theorem fnVDispatch_extendRegions (extra : List RegionSpec) :
    fnVDispatch.relocCheck ⟨relocTblCfg.regions ++ extra⟩ relocTblSigs.lookup .empty
      sigVDispatch = true :=
  Fn.relocCheck_extendRegions (extra := extra) (by t_kernel_rfl)

/-- Entry-mode (`Fn.relocCheckEntry`) also accepts `.callTable` (header-only derefs + scalar
`vtag`), enabling zero-`GoodPair` `Fn.relocCheckEntry_sound`. -/
theorem fnVDispatch_entryChecked :
    fnVDispatch.relocCheckEntry relocTblCfg relocTblSigs.lookup .empty sigVDispatch = true := by
  t_kernel_rfl

/-- Heterogeneous return-kind join: target 0 returns constant null (`range 0 0 0`) and target 1
returns `optPtr 1 false`; the joined return kind `optPtr 1 false` passes `relocCheck`. -/
def hetTbl : CallTable := ⟨"het_tbl", ["ret_null", "ret_ptr"]⟩

def fnHetDispatch : Fn :=
  ⟨"het_dispatch", [i32, i64], [i64], fun _ _ (tag, p, ()) =>
    .callTable hetTbl (as := [i64]) (bs := [i64]) (.var tag) (.var p, ()) fun (q, ()) =>
    .ret (.var q, ())⟩

def hetSigs : SigTable :=
  [ ("ret_null", ⟨[.optPtr 1 false], [.scal (.range 0 0 0)]⟩)
  , ("ret_ptr", ⟨[.optPtr 1 false], [.optPtr 1 false]⟩)
  , ("het_dispatch", ⟨[.scal .any, .optPtr 1 false], [.optPtr 1 false]⟩)
  ]

example :
    fnHetDispatch.relocCheck relocTblCfg hetSigs.lookup .empty
      ⟨[.scal .any, .optPtr 1 false], [.optPtr 1 false]⟩ = true := by
  t_kernel_rfl

/-- `RelocInfer` and `RelocHintInfer` propagate joined `.callTable` return kinds cleanly. -/
example :
    inferCallTableRetKinds hetSigs.lookup [i64] hetTbl.targets = some [.optPtr 1 false] := by
  t_kernel_rfl

/-- Negative test: rejecting non-scalar `.callTable` index (`idx` typed as pointer-derived). -/
def fnBadIdx : Fn :=
  ⟨"bad_idx", [i64, i64], [i32], fun _ _ (p, idx, ()) =>
    .let_ ⟨.trunc 64 32, (.var p, ())⟩ fun (badTag, ()) =>
    .callTable relocArithTbl (as := [i64, i64]) (bs := [i32])
      (.var badTag) (.var p, .var idx, ()) fun (r, ()) =>
    .ret (.var r, ())⟩

example :
    fnBadIdx.relocCheck relocTblCfg relocTblSigs.lookup .empty
      ⟨[.ptr 1 .unbnd, .scal .any], [.scal .any]⟩ = false := by
  t_kernel_rfl

/-- Direct negative test on the `.callTable` `ii.kind.isScal` guard: if `idx` carries a non-scalar
`RKind` (`.ptr 1 .unbnd`), `.callTable` itself rejects it. -/
def fnBadIdxDirect : Fn :=
  ⟨"bad_idx_direct", [i32, i64, i64], [i32], fun _ _ (tag, p, idx, ()) =>
    .callTable relocArithTbl (as := [i64, i64]) (bs := [i32])
      (.var tag) (.var p, .var idx, ()) fun (r, ()) =>
    .ret (.var r, ())⟩

example :
    fnBadIdxDirect.relocCheck relocTblCfg relocTblSigs.lookup .empty
      ⟨[.ptr 1 .unbnd, .ptr 1 .unbnd, .scal .any], [.scal .any]⟩ = false := by
  t_kernel_rfl

example :
    fnBadIdxDirect.relocCheck relocTblCfg relocTblSigs.lookup .empty
      ⟨[.scal .any, .ptr 1 .unbnd, .scal .any], [.scal .any]⟩ = true := by
  t_kernel_rfl

/-- Negative test: rejecting `.callTable` when any target fails argument subtyping. -/
def fnBadArg : Fn :=
  ⟨"bad_arg", [i32, i64, i64], [i32], fun _ _ (tag, scalNotPtr, idx, ()) =>
    .callTable relocArithTbl (as := [i64, i64]) (bs := [i32])
      (.var tag) (.var scalNotPtr, .var idx, ()) fun (r, ()) =>
    .ret (.var r, ())⟩

example :
    fnBadArg.relocCheck relocTblCfg relocTblSigs.lookup .empty
      ⟨[.scal .any, .scal .any, .scal .any], [.scal .any]⟩ = false := by
  t_kernel_rfl

/-! ## 5. `SemExt/CT`: `.callTable` DOIT Alignment, Negative `.udiv`, & `HasTableCt` -/

/-- Indirect `.callTable` lowers exclusively to DOIT/`FEAT_DIT`-safe instructions on both x86-64
and AArch64 (`x64CallTable` and `armCallTable*`); `tflatIsDoitSafe` recurses into continuation `k`,
so pure `.callTable` dispatchers pass `funcIsDoitSafe` / `tflatIsDoitSafe`. -/
example : SemExt.funcIsDoitSafe callDynIdx = true := by t_kernel_rfl
example : SemExt.tflatIsDoitSafe (reifyFunc callConstIdx) = true := by t_kernel_rfl

/-- Devirtualizing a constant-index `.callTable` to direct `.call` also passes `funcIsDoitSafe`. -/
example : SemExt.funcIsDoitSafe (Func.fold callConstIdx) = true := by t_kernel_rfl

/-- Negative DOIT test: `.callTable` followed by variable-latency `.udiv 64` in continuation `k`
is rejected by `funcIsDoitSafe` (`tflatIsDoitSafe` still inspects `k`). -/
def callDynWithDiv : Func [i32, i64, i64] [i64] :=
  fun _ _ (tag, x, y, ()) =>
    .callTable arithTbl (as := [i64]) (bs := [i64]) (.var tag) (.var x, ()) fun (r, ()) =>
    .let_ (op2 (.udiv 64) (.var r) (.var y)) fun (q, ()) =>
    .ret (.var q, ())

example : SemExt.funcIsDoitSafe callDynWithDiv = false := by t_kernel_rfl

private def arithCtEntry (spec : SpecG SemExt.LeakTrace [i64] [i64])
    (as bs : List Ty) : SpecG SemExt.LeakTrace as bs :=
  if h : as = [i64] ∧ bs = [i64] then
    h.1 ▸ h.2 ▸ spec
  else
    fun _ _ _ _ _ => False

def arithCtEnv : WpEnvG SemExt.LeakTrace where
  call
    | "fn_inc", as, bs => arithCtEntry (fun (x, ()) m tr Q _ => Q (x + 1#64, ()) m tr) as bs
    | "fn_dec", as, bs => arithCtEntry (fun (x, ()) m tr Q _ => Q (x - 1#64, ()) m tr) as bs
    | _, _, _ => fun _ _ _ _ _ => False

def arithCtSlotSpec (i : Nat) : SpecG SemExt.LeakTrace [i64] [i64] :=
  fun (x, ()) m tr Q _ => Q ((if i = 0 then x + 1#64 else x - 1#64), ()) m tr

theorem arithCtEnv_hasTableCt :
    SemExt.WpEnvG.HasTableCt arithCtEnv arithTbl [i64] [i64] arithCtSlotSpec := by
  refine SemExt.WpEnvG.HasTableCt.of_lt fun i hi (x, ()) m tr Q X hs => ?_
  have hi2 : i = 0 ∨ i = 1 := by simp [arithTbl] at hi; omega
  rcases hi2 with rfl | rfl
  · change arithCtEnv.call "fn_inc" [i64] [i64] (x, ()) m tr Q X
    simp only [arithCtEnv, arithCtEntry, and_self, ↓reduceDIte]
    change Q (x + 1#64, ()) m tr at hs
    exact hs
  · change arithCtEnv.call "fn_dec" [i64] [i64] (x, ()) m tr Q X
    simp only [arithCtEnv, arithCtEntry, and_self, ↓reduceDIte]
    change Q (x - 1#64, ()) m tr at hs
    exact hs

theorem arithCtEnv_hasUniformTableCt :
    SemExt.WpEnvG.HasUniformTableCt arithCtEnv arithTbl [i64] [i64]
      (fun (x, ()) m tr Q _ => ∀ r, (r = x + 1#64 ∨ r = x - 1#64) → Q (r, ()) m tr) := by
  refine SemExt.WpEnvG.HasTableCt.of_lt fun i hi (x, ()) m tr Q X hs => ?_
  have hi2 : i = 0 ∨ i = 1 := by simp [arithTbl] at hi; omega
  rcases hi2 with rfl | rfl
  · change arithCtEnv.call "fn_inc" [i64] [i64] (x, ()) m tr Q X
    simp only [arithCtEnv, arithCtEntry, and_self, ↓reduceDIte]
    exact hs (x + 1#64) (Or.inl rfl)
  · change arithCtEnv.call "fn_dec" [i64] [i64] (x, ()) m tr Q X
    simp only [arithCtEnv, arithCtEntry, and_self, ↓reduceDIte]
    exact hs (x - 1#64) (Or.inr rfl)

theorem arithEnv_hasTable :
    Env.HasTable arithEnv arithTbl (as := [i64]) (bs := [i64])
      (fun i (x, ()) m Q _ => Q ((if i = 0 then x + 1#64 else x - 1#64), ()) m) := by
  intro i f hf (x, ()) m Q X hs
  by_cases hi : i < arithTbl.targets.length
  · have hi2 : i = 0 ∨ i = 1 := by simp [arithTbl] at hi; omega
    rcases hi2 with rfl | rfl
    · rw [List.getElem?_eq_getElem hi] at hf
      rcases Option.some.inj hf with rfl
      change Q (x + 1#64, ()) m at hs
      exact Or.inl ⟨⟨rfl, rfl, rfl⟩, hs⟩
    · rw [List.getElem?_eq_getElem hi] at hf
      rcases Option.some.inj hf with rfl
      change Q (x - 1#64, ()) m at hs
      exact Or.inr ⟨fun h => absurd h.1 (by simp [fnIncFn, arithTbl]),
        Or.inl ⟨⟨rfl, rfl, rfl⟩, hs⟩⟩
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hi)] at hf
    cases hf

theorem callDynIdx_isCT (m₀ : Mem 64) :
    SemExt.Func.IsCT (Pub := BitVec 32) (Sec := BitVec 64) arithCtEnv callDynIdx
      (fun pub sec => (pub, sec, ()))
      (fun _ _ => m₀)
      (fun pub _ => pub.toNat < arithTbl.targets.length)
      (fun pub => [.callTable arithTbl.name pub, .call arithTbl.targets[pub.toNat]!]) := by
  have h := SemExt.Func.IsCT_of_callTable arithCtEnv_hasTableCt
    (Pub := BitVec 32) (Sec := BitVec 64) (f := callDynIdx)
    (mkArgs := fun pub sec => (pub, sec, ()))
    (mkMem := fun _ _ => m₀)
    (valid := fun pub _ => pub.toNat < arithTbl.targets.length)
    (pubIdx := fun pub => pub)
    (hlt := fun _ _ hv => hv)
    (preLeak := fun _ => [])
    (idx := fun pub _ => .var pub)
    (hidx := fun _ _ _ => rfl)
    (calArgs := fun _ sec => (.var sec, ()))
    (calMem := fun _ _ => m₀)
    (calPost := fun pub sec (r, ()) m' =>
      r = (if pub.toNat = 0 then sec + 1#64 else sec - 1#64) ∧ m' = m₀)
    (calLeak := fun _ _ => [])
    (k := fun _ _ (r, ()) => .ret (.var r, ()))
    (contLeak := fun _ => [])
    (hreduce := fun _ _ _ _ _ _ hstep => by
      simpa [Func.wpGen, callDynIdx, List.append_nil] using hstep)
    (hcal := fun _ _ tr_c _ => ⟨⟨rfl, rfl⟩, (List.append_nil tr_c).symm⟩)
    (hk := fun _ _ _ _ tr_k _ _ => by
      dsimp only [wpGen, SemExt.ObsSem.ct]
      exact (List.append_nil tr_k).symm)
  simpa only [List.nil_append, List.append_nil] using h

theorem callDynIdx_noninterference (m₀ : Mem 64) {tag : BitVec 32}
    (hlt : tag.toNat < arithTbl.targets.length) (sec₁ sec₂ : BitVec 64) :
    ∃ L : SemExt.LeakTrace,
      callDynIdx.wpGen SemExt.ObsSem.ct arithCtEnv (tag, sec₁, ()) m₀ []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      callDynIdx.wpGen SemExt.ObsSem.ct arithCtEnv (tag, sec₂, ()) m₀ []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  SemExt.Func.ct_noninterference (callDynIdx_isCT m₀) hlt hlt

theorem callDynIdx_functional_and_ct (tag : BitVec 32) (sec : BitVec 64) (m : Mem 64)
    (hlt : tag.toNat < arithTbl.targets.length) :
    callDynIdx.wpGen (ObsSem.plain.prod SemExt.ObsSem.ct)
      ((WpEnvG.ofEnv arithEnv).Prod arithCtEnv)
      (tag, sec, ()) m ((), [])
      (fun (r, ()) m' w =>
        r = (if tag.toNat = 0 then sec + 1#64 else sec - 1#64) ∧
        m' = m ∧
        w.2 = [.callTable arithTbl.name tag, .call arithTbl.targets[tag.toNat]!])
      (fun _ _ _ _ _ => False) := by
  have hwp : callDynIdx.wp arithEnv (tag, sec, ()) m
      (fun (r, ()) m' => r = (if tag.toNat = 0 then sec + 1#64 else sec - 1#64) ∧ m' = m)
      (fun _ _ _ _ => False) := by
    dsimp only [Func.wp, callDynIdx]
    exact arithEnv_hasTable.wp_callTable hlt ⟨rfl, rfl⟩
  have hct := callDynIdx_isCT m tag sec [] hlt
  have hcomb := SemExt.Func.wp_and_ct_conj callDynIdx_wf hwp hct
  refine Func.wpGen_conseq (ObsSem.prod_mono ObsSem.plain_mono SemExt.ObsSem.ct_mono)
    (fun _ _ _ _ _ _ _ _ h => h) callDynIdx_wf ?_ (fun _ _ _ _ _ ⟨hf, _⟩ => False.elim hf)
    hcomb
  rintro ⟨r, ⟨⟩⟩ m' w ⟨⟨hr, hm⟩, htr⟩
  exact ⟨hr, hm, by simpa using htr⟩

/-! ## 6. `<= std3` Axiom Audit -/

#assert_std3 LeanQbeTest.T.CallTableOptTest.foldFlat_callConstIdx_eq
#assert_std3 LeanQbeTest.T.CallTableOptTest.callComputedIdx_earlyOpt_spec
#assert_std3 LeanQbeTest.T.CallTableOptTest.callStoreLoadTag_lateOpt_spec
#assert_std3 LeanQbeTest.T.CallTableOptTest.callDynIdx_lateOpt_spec
#assert_std3 LeanQbeTest.T.CallTableOptTest.devirtMod_ok
#assert_std3 LeanQbeTest.T.CallTableOptTest.devirtInlinedMod_ok
#assert_std3 LeanQbeTest.T.CallTableOptTest.relocTblMod_checked
#assert_std3 LeanQbeTest.T.CallTableOptTest.relocTblMod_opsDet
#assert_std3 LeanQbeTest.T.CallTableOptTest.fnVDispatch_reloc_sound
#assert_std3 LeanQbeTest.T.CallTableOptTest.fnVDispatch_detOutcome_any_valid
#assert_std3 LeanQbeTest.T.CallTableOptTest.fnVDispatch_extendRegions
#assert_std3 LeanQbeTest.T.CallTableOptTest.fnVDispatch_entryChecked
#assert_std3 LeanQbe.T.SemExt.WpEnvG.HasTableCt.of_lt
#assert_std3 LeanQbe.T.SemExt.wpGen_ct_callTable
#assert_std3 LeanQbe.T.SemExt.wpGen_ct_callTable_compose
#assert_std3 LeanQbe.T.SemExt.Func.IsCT_of_callTable
#assert_std3 LeanQbeTest.T.CallTableOptTest.arithCtEnv_hasTableCt
#assert_std3 LeanQbeTest.T.CallTableOptTest.arithCtEnv_hasUniformTableCt
#assert_std3 LeanQbeTest.T.CallTableOptTest.callDynIdx_isCT
#assert_std3 LeanQbeTest.T.CallTableOptTest.callDynIdx_noninterference
#assert_std3 LeanQbeTest.T.CallTableOptTest.callDynIdx_functional_and_ct

end LeanQbeTest.T.CallTableOptTest
